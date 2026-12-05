module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixuan He, Quan Gan, David Wipf, Gesine
   Reinert, Junchi Yan, Mihai Cucuringu, "GNNRank: Learning Global Rankings from Pairwise
   Comparisons via Directed Graph Neural Networks", arXiv:2202.00211 (v1),
   https://arxiv.org/abs/2202.00211. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LagrangeMultipliers
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.MetricSpace.Sequences
public import Papers.arxiv_2202_00211.OrthogonalProjection

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.MeanInequalities

/-!
# Sphere-Constrained Quadratic Optimization and Optimality Conditions

This module formalizes the spherical projection operator $\mathcal{P}_{\mathcal{S}^{m-1}}$ on
the unit sphere $\mathcal{S}^{m-1} = \{\mathbf{x} \in \mathbb{R}^m : \|\mathbf{x}\|_2^2 = 1\}$
and the first- and second-order optimality conditions for minimizing a symmetric quadratic form
over $\mathcal{S}^{m-1}$ (Vu et al., 2019, Lemmas 1–2, recalled in Appendix C of
`arXiv:2202.00211v1`). Local linear convergence of Projected Gradient Descent (Theorem 1) is
formalized in `Papers.arxiv_2202_00211.PGDConvergence`.

## Main declarations

- `Papers.arxiv_2202_00211.sphereProj`, `Papers.arxiv_2202_00211.norm_sphereProj`,
  `Papers.arxiv_2202_00211.sphereProj_eq_self_of_norm_eq_one`,
  `Papers.arxiv_2202_00211.sphereProj_smul_pos`,
  `Papers.arxiv_2202_00211.sphereProj_idempotent`: spherical projection onto $\mathcal{S}^{m-1}$.
- `Papers.arxiv_2202_00211.matrixOp`, `Papers.arxiv_2202_00211.sphereQuadObj`,
  `Papers.arxiv_2202_00211.sphereQuadObj_sub_eq_expand`,
  `Papers.arxiv_2202_00211.sphereQuadObj_sub_eq_of_stationary`: quadratic sphere objective
  $\frac{1}{2}\mathbf{x}^\top \mathbf{B}\mathbf{x} - \mathbf{b}^\top \mathbf{x}$ and exact
  second-order expansions.
- `Papers.arxiv_2202_00211.IsSphereStationary`, `Papers.arxiv_2202_00211.vuLemma1`,
  `Papers.arxiv_2202_00211.vuLemma1_of_isLocalExtrOn`: first-order stationarity characterization
  $\mathbf{B}\mathbf{x}_* - \mathbf{b} = \nu(\mathbf{x}_*)\mathbf{x}_*$.
- `Papers.arxiv_2202_00211.tangentProjectedOperator`,
  `Papers.arxiv_2202_00211.tangentEigenvalues`,
  `Papers.arxiv_2202_00211.vuLemma2_strictLocalMin`,
  `Papers.arxiv_2202_00211.vuLemma2_localMin_nec`,
  `Papers.arxiv_2202_00211.vuLemma2_strictLocalMin_iff_of_homogeneous`,
  `Papers.arxiv_2202_00211.vuLemma2_globalMin_iff`: second-order strict local and global
  minimizer characterizations in terms of the tangent-space eigenvalues $\lambda_1 \ge \dots \ge
  \lambda_{m-1}$ of $\mathbf{P}\mathbf{B}\mathbf{P}$.
- `Papers.arxiv_2202_00211.vuEq7_unscaled_not_stationary_counterexample`,
  `Papers.arxiv_2202_00211.vuLemma2_inhomogeneous_boundary_counterexample`: explicit
  two-dimensional counterexamples documenting the omitted $\frac{1}{2}$ factor and boundary
  case in Appendix C.

## Source correspondence

Corresponds to `icml_arxiv.tex` (Section 3.6 and Appendix C):
- Section 3.6 (line 402) and Appendix C (line 836): `sphereProj`
- Appendix C,  (lines 895–899): `sphereQuadObj`
- Appendix C,  (lines 903–908): `IsSphereStationary`, `vuLemma1`,
  `vuLemma1_of_isLocalExtrOn`
- Appendix C,  (lines 913–918): `tangentProjectedOperator`,
  `tangentEigenvalues`, `vuLemma2_strictLocalMin`, `vuLemma2_localMin_nec`,
  `vuLemma2_strictLocalMin_iff_of_homogeneous`, `vuLemma2_globalMin_iff`

## Formalization Notes

1. In Appendix C (, lines 897–899 of `arXiv:2202.00211v1`), the quadratic
   objective is written as $\mathbf{x}^\top \mathbf{B}\mathbf{x} - \mathbf{b}^\top \mathbf{x}$
   without the factor $\frac{1}{2}$, whereas  (line 907, also printing $A$
   for $\mathbf{B}$) states the stationarity condition $\mathbf{B}\mathbf{x}_* - \mathbf{b} =
   \nu(\mathbf{x}_*)\mathbf{x}_*$ corresponding to $\frac{1}{2}\mathbf{x}^\top\mathbf{B}\mathbf{x}
   - \mathbf{b}^\top \mathbf{x}$. For $\mathbf{B} = \mathrm{diag}(1, 2)$ and $\mathbf{b} =
   (1/\sqrt{2}, 3/\sqrt{2})^\top$, the point $\mathbf{x}_* = (1/\sqrt{2}, 1/\sqrt{2})^\top$ is the
   unique global minimizer of $\mathbf{x}^\top \mathbf{B}\mathbf{x} - \mathbf{b}^\top \mathbf{x}$
   on $\mathcal{S}^1$, yet $\mathbf{B}\mathbf{x}_* - \mathbf{b} = (0, -1/\sqrt{2})^\top$ is not a
   scalar multiple of $\mathbf{x}_*$ (`vuEq7_unscaled_not_stationary_counterexample`).
2. In Appendix C (, line 915, and , line 926), the
   second-order necessary condition $\nu(\mathbf{x}_*) \le \lambda_{m-1}(\mathbf{x}_*)$ is
   conflated with the strict sufficient condition $\nu(\mathbf{x}_*) < \lambda_{m-1}(\mathbf{x}_*)$
   when $\mathbf{b} \ne \mathbf{0}$ (and  prints $\alpha$ for $\beta$ in two
   places). For $\mathbf{B} = \mathrm{diag}(0, -1)$ and $\mathbf{b} = (1, 0)^\top$, the stationary
   point $\mathbf{x}_* = (1, 0)^\top$ has $\nu(\mathbf{x}_*) = -1 = \lambda_1(\mathbf{x}_*)$ yet
   is the unique global minimizer on $\mathcal{S}^1$
   (`vuLemma2_inhomogeneous_boundary_counterexample`).
   For $\mathbf{b} = \mathbf{0}$, strict local minimality is equivalent to $\nu(\mathbf{x}_*) <
   \lambda_{m-1}(\mathbf{x}_*)$ (`vuLemma2_strictLocalMin_iff_of_homogeneous`).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2202_00211

section SphericalProjection

/-- Spherical projection $\mathcal{P}_{\mathcal{S}^{m-1}}(\mathbf{x})$, mapping nonzero vectors
to $\mathbf{x} / \|\mathbf{x}\|_2$ and the zero vector to the first standard basis vector. -/
noncomputable def sphereProj {m : ℕ} (hm : 0 < m) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  if x ≠ 0 then (‖x‖)⁻¹ • x else EuclideanSpace.single ⟨0, hm⟩ 1

/-- Definitional unfolding of `sphereProj`. -/
theorem sphereProj_def {m : ℕ} (hm : 0 < m) (x : EuclideanSpace ℝ (Fin m)) :
    sphereProj hm x = if x ≠ 0 then (‖x‖)⁻¹ • x else EuclideanSpace.single ⟨0, hm⟩ 1 := rfl

/-- Evaluation of `sphereProj` on a nonzero vector. -/
@[simp, grind =]
theorem sphereProj_of_ne_zero {m : ℕ} (hm : 0 < m) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    sphereProj hm x = (‖x‖)⁻¹ • x := by
  rw [sphereProj_def, ite_eq_left hx]

/-- Evaluation of `sphereProj` at the zero vector. -/
@[simp, grind =]
theorem sphereProj_zero {m : ℕ} (hm : 0 < m) :
    sphereProj hm 0 = EuclideanSpace.single ⟨0, hm⟩ 1 := by
  rw [sphereProj_def, ite_eq_right (not_not.mpr rfl)]

/-- Every image of `sphereProj` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_sphereProj {m : ℕ} (hm : 0 < m) (x : EuclideanSpace ℝ (Fin m)) :
    ‖sphereProj hm x‖ = 1 := by
  by_cases hx : x = 0
  · subst hx
    have hsq : ‖sphereProj hm 0‖ ^ 2 = 1 := by
      rw [sphereProj_zero, EuclideanSpace.norm_sq_eq]
      simp [EuclideanSpace.single]
    nlinarith [norm_nonneg (sphereProj hm 0)]
  · rw [sphereProj_of_ne_zero hm hx, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Every image of `sphereProj` has squared Euclidean norm equal to `1`. -/
@[grind =]
theorem norm_sq_sphereProj {m : ℕ} (hm : 0 < m) (x : EuclideanSpace ℝ (Fin m)) :
    ‖sphereProj hm x‖ ^ 2 = 1 := by
  rw [norm_sphereProj hm x, one_pow]

/-- `sphereProj` fixes every vector on the unit sphere. -/
theorem sphereProj_eq_self_of_norm_eq_one {m : ℕ} (hm : 0 < m) {x : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ = 1) : sphereProj hm x = x := by
  have hne : x ≠ 0 := by
    intro h0
    subst h0
    simp at hx
  rw [sphereProj_of_ne_zero hm hne, hx, inv_one, one_smul]

/-- Positive scalar multiples have the same spherical projection. -/
theorem sphereProj_smul_pos {m : ℕ} (hm : 0 < m) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin m)) : sphereProj hm (c • x) = sphereProj hm x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
    rw [sphereProj_of_ne_zero hm hcx, sphereProj_of_ne_zero hm hx, norm_smul,
      Real.norm_of_nonneg hc.le, mul_inv, smul_smul, mul_right_comm, inv_mul_cancel₀ hc.ne',
      one_mul]

/-- `sphereProj` is idempotent. -/
@[simp, grind =]
theorem sphereProj_idempotent {m : ℕ} (hm : 0 < m) (x : EuclideanSpace ℝ (Fin m)) :
    sphereProj hm (sphereProj hm x) = sphereProj hm x :=
  sphereProj_eq_self_of_norm_eq_one hm (norm_sphereProj hm x)

end SphericalProjection

section QuadraticObjectiveAndStationarity

variable {m : ℕ}

/-- Linear operator on `EuclideanSpace ℝ (Fin m)` induced by a real `m × m` matrix `B`. -/
noncomputable def matrixOp (B : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin B).toContinuousLinearMap

/-- Definitional unfolding of `matrixOp`. -/
theorem matrixOp_def (B : Matrix (Fin m) (Fin m) ℝ) :
    matrixOp B = (Matrix.toEuclideanLin B).toContinuousLinearMap := rfl

/-- Coordinate evaluation of `matrixOp B x`. -/
@[simp, grind =]
theorem matrixOp_apply (B : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    matrixOp B x i = (B *ᵥ x.ofLp) i := rfl

/-- Inner product with `matrixOp B x` in terms of `dotProduct`. -/
theorem inner_matrixOp_eq_dotProduct (B : Matrix (Fin m) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, matrixOp B y⟫_ℝ = dotProduct x.ofLp (B *ᵥ y.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

/-- Symmetry of `matrixOp B` when `B` is symmetric. -/
theorem isSymmetric_matrixOp {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm) :
    (matrixOp B).toLinearMap.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hB)

/-- Symmetric bilinear identity for `matrixOp B`. -/
theorem inner_matrixOp_comm {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    (x y : EuclideanSpace ℝ (Fin m)) :
    ⟪x, matrixOp B y⟫_ℝ = ⟪matrixOp B x, y⟫_ℝ :=
  (isSymmetric_matrixOp hB x y).symm

/-- The sphere-constrained quadratic objective
$f(\mathbf{x}) = \frac{1}{2}\mathbf{x}^\top \mathbf{B}\mathbf{x} - \mathbf{b}^\top \mathbf{x}$. -/
noncomputable def sphereQuadObj (B : Matrix (Fin m) (Fin m) ℝ) (b x : EuclideanSpace ℝ (Fin m)) :
    ℝ :=
  (1 / 2 : ℝ) * ⟪x, matrixOp B x⟫_ℝ - ⟪b, x⟫_ℝ

/-- Definitional unfolding of `sphereQuadObj`. -/
theorem sphereQuadObj_def (B : Matrix (Fin m) (Fin m) ℝ) (b x : EuclideanSpace ℝ (Fin m)) :
    sphereQuadObj B b x = (1 / 2 : ℝ) * ⟪x, matrixOp B x⟫_ℝ - ⟪b, x⟫_ℝ := rfl

/-- Exact second-order expansion of `sphereQuadObj B b` around any vector `y`. -/
theorem sphereQuadObj_sub_eq_expand {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    (b x y : EuclideanSpace ℝ (Fin m)) :
    sphereQuadObj B b x - sphereQuadObj B b y =
      ⟪matrixOp B y - b, x - y⟫_ℝ + (1 / 2 : ℝ) * ⟪x - y, matrixOp B (x - y)⟫_ℝ := by
  have hx : x = y + (x - y) := (add_sub_cancel y x).symm
  generalize x - y = d at hx ⊢
  rw [hx, sphereQuadObj_def, sphereQuadObj_def]
  have hlin : matrixOp B (y + d) = matrixOp B y + matrixOp B d := map_add _ _ _
  have hsym : ⟪d, matrixOp B y⟫_ℝ = ⟪matrixOp B y, d⟫_ℝ := real_inner_comm (matrixOp B y) d
  rw [hlin, inner_add_left, inner_add_right, inner_add_right, inner_add_right, inner_sub_left,
    inner_matrixOp_comm hB y d, hsym]
  ring

/-- Exact quadratic identity on the unit sphere at any stationary point
`matrixOp B xStar - b = ν • xStar`:
$f(\mathbf{x}) - f(\mathbf{x}_*) =
\frac{1}{2}\langle \mathbf{x} - \mathbf{x}_*,
(\mathbf{B} - \nu \mathbf{I})(\mathbf{x} - \mathbf{x}_*)\rangle$. -/
theorem sphereQuadObj_sub_eq_of_stationary {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {b x xStar : EuclideanSpace ℝ (Fin m)} {ν : ℝ}
    (hx : ‖x‖ ^ 2 = 1) (hxStar : ‖xStar‖ ^ 2 = 1) (hstat : matrixOp B xStar - b = ν • xStar) :
    sphereQuadObj B b x - sphereQuadObj B b xStar =
      (1 / 2 : ℝ) * (⟪x - xStar, matrixOp B (x - xStar)⟫_ℝ - ν * ‖x - xStar‖ ^ 2) := by
  rw [sphereQuadObj_sub_eq_expand hB b x xStar, hstat, inner_smul_left, RCLike.conj_to_real]
  have hinner : ⟪xStar, x - xStar⟫_ℝ = -(1 / 2 : ℝ) * ‖x - xStar‖ ^ 2 := by
    have hnorm : ‖x - xStar‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪xStar, x⟫_ℝ + ‖xStar‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    have hsub : ⟪xStar, x - xStar⟫_ℝ = ⟪xStar, x⟫_ℝ - ‖xStar‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  rw [hinner]
  ring

/-- First-order stationarity of `sphereQuadObj B b` on the unit sphere $\mathcal{S}^{m-1}$:
$\mathbf{x}_*$ lies on $\mathcal{S}^{m-1}$ and the gradient $\mathbf{B}\mathbf{x}_* - \mathbf{b}$
is orthogonal to the tangent space $\{\mathbf{v} : \langle \mathbf{x}_*, \mathbf{v}\rangle = 0\}$.
-/
def IsSphereStationary (B : Matrix (Fin m) (Fin m) ℝ)
    (b xStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  ‖xStar‖ ^ 2 = 1 ∧
    ∀ v : EuclideanSpace ℝ (Fin m), ⟪xStar, v⟫_ℝ = 0 → ⟪matrixOp B xStar - b, v⟫_ℝ = 0

/-- Definitional unfolding of `IsSphereStationary`. -/
theorem isSphereStationary_def (B : Matrix (Fin m) (Fin m) ℝ)
    (b xStar : EuclideanSpace ℝ (Fin m)) :
    IsSphereStationary B b xStar ↔
      ‖xStar‖ ^ 2 = 1 ∧ ∀ v : EuclideanSpace ℝ (Fin m), ⟪xStar, v⟫_ℝ = 0 →
        ⟪matrixOp B xStar - b, v⟫_ℝ = 0 := Iff.rfl

/-- Strict Fréchet differentiability of `sphereQuadObj B b` for symmetric `B`. -/
theorem hasStrictFDerivAt_sphereQuadObj {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    (b xStar : EuclideanSpace ℝ (Fin m)) :
    HasStrictFDerivAt (sphereQuadObj B b) (innerSL ℝ (matrixOp B xStar - b)) xStar := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let C : ℝ := ‖matrixOp B‖ + 1
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := c / (3 * C)
  have hδ_pos : 0 < δ := div_pos hc (by positivity)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun ⟨x, y⟩ hxy ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hxy
  have hdiff : sphereQuadObj B b x - sphereQuadObj B b y -
      (innerSL ℝ (matrixOp B xStar - b)) (x - y) =
      ⟪matrixOp B (y - xStar), x - y⟫_ℝ + (1 / 2 : ℝ) * ⟪x - y, matrixOp B (x - y)⟫_ℝ := by
    rw [sphereQuadObj_sub_eq_expand hB b x y, innerSL_apply_apply]
    have hsub : (matrixOp B y - b) - (matrixOp B xStar - b) = matrixOp B (y - xStar) := by
      rw [map_sub]; abel
    rw [add_sub_right_comm, ← inner_sub_left, hsub]
  rw [Real.norm_eq_abs, hdiff]
  have h1 : |⟪matrixOp B (y - xStar), x - y⟫_ℝ| ≤ ‖matrixOp B‖ * ‖y - xStar‖ * ‖x - y‖ :=
    le_trans (abs_real_inner_le_norm _ _)
      (mul_le_mul_of_nonneg_right ((matrixOp B).le_opNorm _) (norm_nonneg _))
  have h2 : |(1 / 2 : ℝ) * ⟪x - y, matrixOp B (x - y)⟫_ℝ| ≤
      (1 / 2 : ℝ) * ‖matrixOp B‖ * ‖x - y‖ * ‖x - y‖ := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    have hcs : |⟪x - y, matrixOp B (x - y)⟫_ℝ| ≤ ‖x - y‖ * (‖matrixOp B‖ * ‖x - y‖) :=
      le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul_of_nonneg_left ((matrixOp B).le_opNorm _) (norm_nonneg _))
    linarith [show (1 / 2 : ℝ) * (‖x - y‖ * (‖matrixOp B‖ * ‖x - y‖)) =
      (1 / 2 : ℝ) * ‖matrixOp B‖ * ‖x - y‖ * ‖x - y‖ by ring]
  have hsum_norm : ‖y - xStar‖ + ‖x - y‖ < c / C := by
    have htri : ‖x - y‖ ≤ ‖x - xStar‖ + ‖y - xStar‖ := by
      simpa [sub_eq_add_neg, add_assoc] using norm_sub_le (x - xStar) (y - xStar)
    have h3 : ‖y - xStar‖ + ‖x - y‖ < 3 * δ := by linarith [hxy.1, hxy.2]
    have h3δ : 3 * δ = c / C := by
      dsimp [δ]
      have hC_ne : C ≠ 0 := hC_pos.ne'
      field_simp [hC_ne]
    linarith
  have hbound : ‖matrixOp B‖ * ‖y - xStar‖ * ‖x - y‖ +
      (1 / 2 : ℝ) * ‖matrixOp B‖ * ‖x - y‖ * ‖x - y‖ ≤ c * ‖x - y‖ := by
    have hB_le : ‖matrixOp B‖ ≤ C := by dsimp [C]; linarith
    have hprod : C * (‖y - xStar‖ + ‖x - y‖) ≤ c := (le_div_iff₀' hC_pos).mp hsum_norm.le
    have hhalf : (1 / 2 : ℝ) * ‖matrixOp B‖ * ‖x - y‖ * ‖x - y‖ ≤
        ‖matrixOp B‖ * ‖x - y‖ * ‖x - y‖ := by
      have : 0 ≤ ‖matrixOp B‖ * ‖x - y‖ * ‖x - y‖ := by positivity
      linarith
    calc ‖matrixOp B‖ * ‖y - xStar‖ * ‖x - y‖ +
          (1 / 2 : ℝ) * ‖matrixOp B‖ * ‖x - y‖ * ‖x - y‖
        ≤ ‖matrixOp B‖ * ‖y - xStar‖ * ‖x - y‖ + ‖matrixOp B‖ * ‖x - y‖ * ‖x - y‖ :=
          add_le_add_right hhalf _
      _ = ‖matrixOp B‖ * (‖y - xStar‖ + ‖x - y‖) * ‖x - y‖ := by ring
      _ ≤ C * (‖y - xStar‖ + ‖x - y‖) * ‖x - y‖ := by gcongr
      _ ≤ c * ‖x - y‖ := by gcongr
  exact le_trans (abs_add_le _ _) (le_trans (add_le_add h1 h2) hbound)

/-- Every local extremum (and in particular every local minimum) of `sphereQuadObj B b` on the
unit sphere satisfies `IsSphereStationary B b`. -/
theorem isSphereStationary_of_isLocalExtrOn {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {b xStar : EuclideanSpace ℝ (Fin m)} (hxStar : ‖xStar‖ ^ 2 = 1)
    (hextr : IsLocalExtrOn (sphereQuadObj B b) {x | ‖x‖ ^ 2 = 1} xStar) :
    IsSphereStationary B b xStar := by
  refine ⟨hxStar, fun v hv ↦ ?_⟩
  have hset : {x : EuclideanSpace ℝ (Fin m) | ‖x‖ ^ 2 = 1} =
      {x : EuclideanSpace ℝ (Fin m) | ‖x‖ ^ 2 = ‖xStar‖ ^ 2} := by
    rw [hxStar]
  rw [hset] at hextr
  obtain ⟨a, c, hac, hmult⟩ := hextr.exists_multipliers_of_hasStrictFDerivAt_1d
    (hasStrictFDerivAt_norm_sq xStar) (hasStrictFDerivAt_sphereQuadObj hB b xStar)
  rw [two_smul] at hmult
  have hc : c ≠ 0 := by
    intro hc0
    have ha0 : a ≠ 0 := fun ha0 ↦ hac (Prod.ext ha0 hc0)
    have h0 : a * (1 + 1) = 0 := by
      have h := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) ↦ L xStar) hmult
      simpa [hc0, innerSL_apply_apply, real_inner_self_eq_norm_sq, hxStar] using h
    norm_num at h0
    exact ha0 h0
  have hv0 : c * ⟪matrixOp B xStar - b, v⟫_ℝ = 0 := by
    have h := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) ↦ L v) hmult
    rw [add_apply, smul_apply, smul_apply, add_apply,
      innerSL_apply_apply, innerSL_apply_apply, hv] at h
    simpa using h
  exact (mul_eq_zero.mp hv0).resolve_left hc

/-- **Vu et al. (2019), Lemma 1**: A point $\mathbf{x}_*$ is a stationary point of the quadratic
sphere problem if and only if $\|\mathbf{x}_*\|_2^2 = 1$ and there exists $\nu \in \mathbb{R}$
such that $\mathbf{B}\mathbf{x}_* - \mathbf{b} = \nu \mathbf{x}_*$. -/
theorem vuLemma1 (B : Matrix (Fin m) (Fin m) ℝ) (b xStar : EuclideanSpace ℝ (Fin m)) :
    IsSphereStationary B b xStar ↔
      ‖xStar‖ ^ 2 = 1 ∧ ∃ ν : ℝ, matrixOp B xStar - b = ν • xStar := by
  constructor
  · rintro ⟨hxStar, hperp⟩
    set g := matrixOp B xStar - b
    set ν := ⟪xStar, g⟫_ℝ
    refine ⟨hxStar, ν, ?_⟩
    set w := g - ν • xStar
    have hw_perp : ⟪xStar, w⟫_ℝ = 0 := by
      simp [w, ν, inner_sub_right, inner_smul_right, hxStar]
    have hgw : ⟪g, w⟫_ℝ = 0 := hperp w hw_perp
    have hww : ⟪w, w⟫_ℝ = 0 := by
      calc ⟪w, w⟫_ℝ = ⟪g - ν • xStar, w⟫_ℝ := rfl
        _ = ⟪g, w⟫_ℝ - ν * ⟪xStar, w⟫_ℝ := by
            rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
        _ = 0 := by rw [hgw, hw_perp, mul_zero, sub_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hww)
  · rintro ⟨hxStar, ν, hν⟩
    refine ⟨hxStar, fun v hv ↦ ?_⟩
    rw [hν, inner_smul_left, RCLike.conj_to_real, hv, mul_zero]

/-- Corollary of Lemma 1: every local extremum (hence every local minimum) $\mathbf{x}_*$ on
$\mathcal{S}^{m-1}$ admits a Lagrange multiplier $\nu \in \mathbb{R}$ with
$\mathbf{B}\mathbf{x}_* - \mathbf{b} = \nu \mathbf{x}_*$. -/
theorem vuLemma1_of_isLocalExtrOn {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {b xStar : EuclideanSpace ℝ (Fin m)} (hxStar : ‖xStar‖ ^ 2 = 1)
    (hextr : IsLocalExtrOn (sphereQuadObj B b) {x | ‖x‖ ^ 2 = 1} xStar) :
    ∃ ν : ℝ, matrixOp B xStar - b = ν • xStar :=
  ((vuLemma1 B b xStar).mp (isSphereStationary_of_isLocalExtrOn hB hxStar hextr)).2

end QuadraticObjectiveAndStationarity

section TangentSpectrumAndVuLemma2

variable {m : ℕ}

/-- The tangent subspace $W(\mathbf{x}_*) = (\mathbb{R} \cdot \mathbf{x}_*)^\perp$ to
$\mathcal{S}^{m-1}$ at $\mathbf{x}_*$. -/
noncomputable def sphereTangentSubspace (xStar : EuclideanSpace ℝ (Fin m)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  (ℝ ∙ xStar)ᗮ

/-- Membership in `sphereTangentSubspace xStar` is orthogonality to `xStar`. -/
theorem mem_sphereTangentSubspace_iff (xStar v : EuclideanSpace ℝ (Fin m)) :
    v ∈ sphereTangentSubspace xStar ↔ ⟪xStar, v⟫_ℝ = 0 := by
  rw [sphereTangentSubspace, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]

/-- For any unit vector $\mathbf{x}_* \in \mathbb{R}^m$, the tangent subspace
$W(\mathbf{x}_*)$ has dimension $m - 1$. -/
theorem finrank_sphereTangentSubspace {xStar : EuclideanSpace ℝ (Fin m)}
    (hxStar : ‖xStar‖ ^ 2 = 1) :
    Module.finrank ℝ (sphereTangentSubspace xStar) = m - 1 := by
  have hx_ne : xStar ≠ 0 := by
    intro h0
    subst h0
    simp at hxStar
  have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ xStar)
  rw [finrank_span_singleton hx_ne, finrank_euclideanSpace, Fintype.card_fin] at hadd
  change 1 + Module.finrank ℝ (sphereTangentSubspace xStar) = m at hadd
  omega

/-- Orthogonal projection $\mathbf{P} = \mathbf{I} - \mathbf{x}_*\mathbf{x}_*^\top$ onto the
tangent space $W(\mathbf{x}_*)$ for a unit vector $\mathbf{x}_*$. -/
noncomputable def tangentProj (xStar : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) -
    (ContinuousLinearMap.smulRight (innerSL ℝ xStar) xStar)

/-- Evaluation of `tangentProj xStar v = v - ⟪xStar, v⟫ xStar`. -/
@[simp, grind =]
theorem tangentProj_apply (xStar v : EuclideanSpace ℝ (Fin m)) :
    tangentProj xStar v = v - ⟪xStar, v⟫_ℝ • xStar := rfl

/-- `tangentProj xStar` maps into `sphereTangentSubspace xStar` whenever `‖xStar‖ ^ 2 = 1`. -/
theorem tangentProj_mem_tangentSubspace {xStar : EuclideanSpace ℝ (Fin m)}
    (hxStar : ‖xStar‖ ^ 2 = 1) (v : EuclideanSpace ℝ (Fin m)) :
    tangentProj xStar v ∈ sphereTangentSubspace xStar := by
  rw [mem_sphereTangentSubspace_iff, tangentProj_apply, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, hxStar, mul_one, sub_self]

/-- `tangentProj xStar` acts as the identity on `sphereTangentSubspace xStar`. -/
theorem tangentProj_eq_self_of_mem {xStar v : EuclideanSpace ℝ (Fin m)}
    (hv : v ∈ sphereTangentSubspace xStar) :
    tangentProj xStar v = v := by
  rw [mem_sphereTangentSubspace_iff] at hv
  simp [tangentProj_apply, hv]

/-- `tangentProj xStar` annihilates `xStar` when `‖xStar‖ ^ 2 = 1`. -/
@[grind =]
theorem tangentProj_self {xStar : EuclideanSpace ℝ (Fin m)} (hxStar : ‖xStar‖ ^ 2 = 1) :
    tangentProj xStar xStar = 0 := by
  simp [tangentProj_apply, hxStar]

/-- `tangentProj xStar` is symmetric. -/
theorem inner_tangentProj_comm (xStar u v : EuclideanSpace ℝ (Fin m)) :
    ⟪u, tangentProj xStar v⟫_ℝ = ⟪tangentProj xStar u, v⟫_ℝ := by
  simp only [tangentProj_apply, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
    RCLike.conj_to_real, real_inner_comm u xStar]
  ring

/-- `tangentProj xStar` is a norm contraction when `‖xStar‖ ^ 2 = 1`. -/
theorem norm_tangentProj_le {xStar : EuclideanSpace ℝ (Fin m)} (hxStar : ‖xStar‖ ^ 2 = 1)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖tangentProj xStar v‖ ≤ ‖v‖ := by
  have hsq : ‖tangentProj xStar v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have hpyth : ‖v‖ ^ 2 = ‖tangentProj xStar v‖ ^ 2 + ⟪xStar, v⟫_ℝ ^ 2 := by
      have hv : v = tangentProj xStar v + ⟪xStar, v⟫_ℝ • xStar := by simp [tangentProj_apply]
      conv_lhs => rw [hv]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have horth : ⟪tangentProj xStar v, ⟪xStar, v⟫_ℝ • xStar⟫_ℝ = 0 := by
        rw [inner_smul_right, real_inner_comm xStar (tangentProj xStar v)]
        have hm :=
          (mem_sphereTangentSubspace_iff xStar _).mp (tangentProj_mem_tangentSubspace hxStar v)
        rw [hm, mul_zero]
      rw [horth, hxStar]
      ring
    nlinarith [sq_nonneg ⟪xStar, v⟫_ℝ]
  nlinarith [norm_nonneg (tangentProj xStar v), norm_nonneg v]

/-- The restricted symmetric operator $\mathbf{P}\mathbf{B}\mathbf{P}|_{W(\mathbf{x}_*)} :
W(\mathbf{x}_*) \to W(\mathbf{x}_*)$ on the tangent subspace at a unit vector $\mathbf{x}_*$. -/
noncomputable def tangentProjectedOperator (B : Matrix (Fin m) (Fin m) ℝ)
    {xStar : EuclideanSpace ℝ (Fin m)} (hxStar : ‖xStar‖ ^ 2 = 1) :
    sphereTangentSubspace xStar →ₗ[ℝ] sphereTangentSubspace xStar where
  toFun w := ⟨tangentProj xStar (matrixOp B w.1), tangentProj_mem_tangentSubspace hxStar _⟩
  map_add' u v := by
    ext
    simp [map_add]
  map_smul' c u := by
    ext
    simp [map_smul]

/-- Symmetry of `tangentProjectedOperator B hxStar` on `sphereTangentSubspace xStar`. -/
theorem isSymmetric_tangentProjectedOperator {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {xStar : EuclideanSpace ℝ (Fin m)} (hxStar : ‖xStar‖ ^ 2 = 1) :
    (tangentProjectedOperator B hxStar).IsSymmetric := by
  intro u v
  change ⟪tangentProj xStar (matrixOp B u.1), v.1⟫_ℝ = ⟪u.1, tangentProj xStar (matrixOp B v.1)⟫_ℝ
  conv_lhs =>
    rw [← inner_tangentProj_comm, tangentProj_eq_self_of_mem v.2, ← inner_matrixOp_comm hB]
  conv_rhs =>
    rw [inner_tangentProj_comm, tangentProj_eq_self_of_mem u.2]

/-- The $m - 1$ descending eigenvalues $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_{m-1}$
(0-indexed as `Fin (m - 1)`) of the tangent-projected operator $\mathbf{P}\mathbf{B}\mathbf{P}$
on $W(\mathbf{x}_*)$. -/
noncomputable def tangentEigenvalues {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {xStar : EuclideanSpace ℝ (Fin m)} (hxStar : ‖xStar‖ ^ 2 = 1) : Fin (m - 1) → ℝ :=
  (isSymmetric_tangentProjectedOperator hB hxStar).eigenvalues
    (finrank_sphereTangentSubspace hxStar)

/-- The tangent eigenvalues `tangentEigenvalues` are sorted in descending order (`Antitone`). -/
theorem tangentEigenvalues_antitone {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {xStar : EuclideanSpace ℝ (Fin m)} (hxStar : ‖xStar‖ ^ 2 = 1) :
    Antitone (tangentEigenvalues hB hxStar) :=
  (isSymmetric_tangentProjectedOperator hB hxStar).eigenvalues_antitone
    (finrank_sphereTangentSubspace hxStar)

/-- Orthonormal eigenbasis of `sphereTangentSubspace xStar` for `tangentProjectedOperator`. -/
noncomputable def tangentEigenvectorBasis {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {xStar : EuclideanSpace ℝ (Fin m)} (hxStar : ‖xStar‖ ^ 2 = 1) :
    OrthonormalBasis (Fin (m - 1)) ℝ (sphereTangentSubspace xStar) :=
  (isSymmetric_tangentProjectedOperator hB hxStar).eigenvectorBasis
    (finrank_sphereTangentSubspace hxStar)

/-- Rayleigh sandwich on `sphereTangentSubspace xStar` in terms of `tangentEigenvalues`:
when `2 ≤ m`, every tangent vector `w ∈ W(xStar)` satisfies
$\lambda_{m-1} \|w\|^2 \le \langle w, B w \rangle \le \lambda_1 \|w\|^2$. -/
theorem tangent_rayleigh_sandwich {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {xStar : EuclideanSpace ℝ (Fin m)} (hxStar : ‖xStar‖ ^ 2 = 1) (hm : 2 ≤ m)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ sphereTangentSubspace xStar) :
    tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩ * ‖w‖ ^ 2 ≤ ⟪w, matrixOp B w⟫_ℝ ∧
      ⟪w, matrixOp B w⟫_ℝ ≤ tangentEigenvalues hB hxStar ⟨0, by omega⟩ * ‖w‖ ^ 2 := by
  let b := tangentEigenvectorBasis hB hxStar
  let lam := tangentEigenvalues hB hxStar
  let T := tangentProjectedOperator B hxStar
  let wSub : sphereTangentSubspace xStar := ⟨w, hw⟩
  have hnorm : ‖w‖ ^ 2 = ∑ i : Fin (m - 1), (b.repr wSub i) ^ 2 := by
    calc ‖w‖ ^ 2 = ‖wSub‖ ^ 2 := rfl
      _ = ‖b.repr wSub‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ i : Fin (m - 1), (b.repr wSub i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
  have hquad : ⟪w, matrixOp B w⟫_ℝ = ∑ i : Fin (m - 1), lam i * (b.repr wSub i) ^ 2 := by
    have hTw : ⟪wSub, T wSub⟫_ℝ = ⟪w, matrixOp B w⟫_ℝ := by
      change ⟪w, tangentProj xStar (matrixOp B w)⟫_ℝ = ⟪w, matrixOp B w⟫_ℝ
      rw [inner_tangentProj_comm, tangentProj_eq_self_of_mem hw]
    rw [← hTw]
    have hrepr : ∀ i : Fin (m - 1), b.repr (T wSub) i = lam i * b.repr wSub i := fun i ↦ by
      rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm (T wSub) (b i),
        isSymmetric_tangentProjectedOperator hB hxStar wSub (b i)]
      have heig : T (b i) = lam i • b i :=
        (isSymmetric_tangentProjectedOperator hB hxStar).apply_eigenvectorBasis
          (finrank_sphereTangentSubspace hxStar) i
      rw [heig, inner_smul_right, real_inner_comm (b i) wSub]
    calc ⟪wSub, T wSub⟫_ℝ = ⟪b.repr wSub, b.repr (T wSub)⟫_ℝ := (b.repr.inner_map_map _ _).symm
      _ = ∑ i : Fin (m - 1), lam i * (b.repr wSub i) ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        simp only [dotProduct, hrepr]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hnorm, hquad, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun ⟨i, hi⟩ _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact tangentEigenvalues_antitone hB hxStar (by simp only [Fin.le_def]; omega)
  · refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact tangentEigenvalues_antitone hB hxStar (Fin.le_def.mpr (Nat.zero_le _))

/-- Every tangent eigenvalue lies between $\lambda_{\min}(\mathbf{B})$ and
$\lambda_{\max}(\mathbf{B})$. -/
theorem tangentEigenvalues_mem_Icc_matrix_eigenvalues {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsSymm) {xStar : EuclideanSpace ℝ (Fin m)} (hxStar : ‖xStar‖ ^ 2 = 1) (hm : 2 ≤ m)
    (i : Fin (m - 1)) :
    let hBh := Matrix.isHermitian_iff_isSymm.mpr hB
    hBh.eigenvalues₀ ⟨m - 1, by rw [Fintype.card_fin]; omega⟩ ≤ tangentEigenvalues hB hxStar i ∧
      tangentEigenvalues hB hxStar i ≤ hBh.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
  intro hBh
  let b := tangentEigenvectorBasis hB hxStar
  let wi := b i
  have hwi_norm : ‖wi.1‖ ^ 2 = 1 := by
    have h1 : ‖wi‖ ^ 2 = 1 := by
      rw [b.orthonormal.1 i, one_pow]
    exact h1
  have hwi_quad : ⟪wi.1, matrixOp B wi.1⟫_ℝ = tangentEigenvalues hB hxStar i := by
    have h1 : ⟪wi, tangentProjectedOperator B hxStar wi⟫_ℝ = tangentEigenvalues hB hxStar i := by
      have heig : tangentProjectedOperator B hxStar wi = tangentEigenvalues hB hxStar i • wi :=
        (isSymmetric_tangentProjectedOperator hB hxStar).apply_eigenvectorBasis
          (finrank_sphereTangentSubspace hxStar) i
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
      ring
    calc ⟪wi.1, matrixOp B wi.1⟫_ℝ
        = ⟪tangentProj xStar wi.1, matrixOp B wi.1⟫_ℝ := by rw [tangentProj_eq_self_of_mem wi.2]
      _ = ⟪wi.1, tangentProj xStar (matrixOp B wi.1)⟫_ℝ :=
          (inner_tangentProj_comm xStar wi.1 _).symm
      _ = ⟪wi.1, (tangentProjectedOperator B hxStar wi).1⟫_ℝ := rfl
      _ = ⟪wi, tangentProjectedOperator B hxStar wi⟫_ℝ := by rw [Submodule.coe_inner]
      _ = tangentEigenvalues hB hxStar i := h1
  let q := hBh.eigenvectorBasis
  have hqeig : ∀ k : Fin m, matrixOp B (q k) = hBh.eigenvalues k • q k := fun k ↦ by
    ext j
    exact congr_fun (hBh.mulVec_eigenvectorBasis k) j
  have hnorm_q : ∑ k : Fin m, (q.repr wi.1 k) ^ 2 = 1 := by
    rw [← hwi_norm, ← LinearIsometryEquiv.norm_map q.repr, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hquad_q :
      ⟪wi.1, matrixOp B wi.1⟫_ℝ = ∑ k : Fin m, hBh.eigenvalues k * (q.repr wi.1 k) ^ 2 := by
    have hrepr : ∀ k : Fin m, q.repr (matrixOp B wi.1) k = hBh.eigenvalues k * q.repr wi.1 k := by
      intro k
      rw [q.repr_apply_apply, q.repr_apply_apply, inner_matrixOp_comm hB, hqeig k,
        inner_smul_left, RCLike.conj_to_real]
    calc ⟪wi.1, matrixOp B wi.1⟫_ℝ = ⟪q.repr wi.1, q.repr (matrixOp B wi.1)⟫_ℝ :=
          (q.repr.inner_map_map _ _).symm
      _ = ∑ k : Fin m, hBh.eigenvalues k * (q.repr wi.1 k) ^ 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          simp only [dotProduct, hrepr]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← hwi_quad, hquad_q]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  have heig_bounds : ∀ k : Fin m,
      hBh.eigenvalues₀ ⟨m - 1, by rw [Fintype.card_fin]; omega⟩ ≤ hBh.eigenvalues k ∧
        hBh.eigenvalues k ≤ hBh.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ := fun k ↦ by
    have hk_eq : hBh.eigenvalues k = hBh.eigenvalues₀ (e.symm k) := rfl
    have hk_lt : (e.symm k).1 < m := by simpa using (e.symm k).2
    rw [hk_eq]
    exact ⟨hBh.eigenvalues₀_antitone (by simp only [Fin.le_def]; omega),
      hBh.eigenvalues₀_antitone (Fin.le_def.mpr (Nat.zero_le _))⟩
  constructor
  · calc hBh.eigenvalues₀ ⟨m - 1, by rw [Fintype.card_fin]; omega⟩ =
          hBh.eigenvalues₀ ⟨m - 1, by rw [Fintype.card_fin]; omega⟩ *
            ∑ k : Fin m, (q.repr wi.1 k) ^ 2 := by
          rw [hnorm_q, mul_one]
      _ = ∑ k : Fin m, hBh.eigenvalues₀ ⟨m - 1, by rw [Fintype.card_fin]; omega⟩ *
            (q.repr wi.1 k) ^ 2 :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ k : Fin m, hBh.eigenvalues k * (q.repr wi.1 k) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (heig_bounds k).1 (sq_nonneg _)
  · calc ∑ k : Fin m, hBh.eigenvalues k * (q.repr wi.1 k) ^ 2
        ≤ ∑ k : Fin m, hBh.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ *
            (q.repr wi.1 k) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (heig_bounds k).2 (sq_nonneg _)
      _ = hBh.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ *
            ∑ k : Fin m, (q.repr wi.1 k) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = hBh.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ := by rw [hnorm_q, mul_one]

/-- **Vu et al. (2019), Lemma 2 (second-order sufficient condition)**: If $\mathbf{x}_*$ is a
stationary point with $\mathbf{B}\mathbf{x}_* - \mathbf{b} = \nu \mathbf{x}_*$ and
$\nu < \lambda_{m-1}(\mathbf{x}_*)$, then $\mathbf{x}_*$ is a strict local minimizer of
`sphereQuadObj B b` on the unit sphere $\mathcal{S}^{m-1}$. -/
theorem vuLemma2_strictLocalMin {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {b xStar : EuclideanSpace ℝ (Fin m)} {ν : ℝ} (hm : 2 ≤ m)
    (hxStar : ‖xStar‖ ^ 2 = 1) (hstat : matrixOp B xStar - b = ν • xStar)
    (hgap : ν < tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩) :
    Optimization.IsStrictLocalMinOn (sphereQuadObj B b) {x | ‖x‖ ^ 2 = 1} xStar := by
  let gap := tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩ - ν
  have hgap_pos : 0 < gap := sub_pos.mpr hgap
  let C := ‖b‖ + 1
  have hC_pos : 0 < C := by positivity
  let δ := min (1 : ℝ) (gap / (2 * C))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hgap_pos (by positivity))
  rw [Optimization.isStrictLocalMinOn_iff, Metric.eventually_nhds_iff]
  refine ⟨hxStar, δ, hδ_pos, fun x hx_ball hx_sph hx_ne ↦ ?_⟩
  change ‖x‖ ^ 2 = 1 at hx_sph
  rw [dist_eq_norm] at hx_ball
  have hx_lt_one : ‖x - xStar‖ < 1 := lt_of_lt_of_le hx_ball (min_le_left _ _)
  have hx_lt_gap : ‖x - xStar‖ < gap / (2 * C) := lt_of_lt_of_le hx_ball (min_le_right _ _)
  have hx_pos : 0 < ‖x - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
  set w := tangentProj xStar (x - xStar)
  have hw_mem : w ∈ sphereTangentSubspace xStar := tangentProj_mem_tangentSubspace hxStar _
  set α := ⟪xStar, x - xStar⟫_ℝ
  have hdecomp : x - xStar = α • xStar + w := by
    simp [w, α, tangentProj_apply]
  have hα_eq : α = -(1 / 2 : ℝ) * ‖x - xStar‖ ^ 2 := by
    have hnorm : ‖x - xStar‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪xStar, x⟫_ℝ + ‖xStar‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    have hsub : ⟪xStar, x - xStar⟫_ℝ = ⟪xStar, x⟫_ℝ - ‖xStar‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    dsimp [α]; linarith
  have hw_sq : ‖w‖ ^ 2 = ‖x - xStar‖ ^ 2 * (1 - (1 / 4 : ℝ) * ‖x - xStar‖ ^ 2) := by
    have hpyth : ‖x - xStar‖ ^ 2 = α ^ 2 + ‖w‖ ^ 2 := by
      conv_lhs => rw [hdecomp]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hxStar, mul_one]
      have horth : ⟪α • xStar, w⟫_ℝ = 0 := by
        rw [inner_smul_left, RCLike.conj_to_real,
          (mem_sphereTangentSubspace_iff xStar w).mp hw_mem, mul_zero]
      linarith
    rw [hα_eq] at hpyth
    linarith
  have hw_ge : (3 / 4 : ℝ) * ‖x - xStar‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [hw_sq]
    have h1 : (3 / 4 : ℝ) ≤ 1 - (1 / 4 : ℝ) * ‖x - xStar‖ ^ 2 := by
      have hsq1 : ‖x - xStar‖ ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (norm_nonneg _) hx_lt_one.le 2
      linarith
    calc (3 / 4 : ℝ) * ‖x - xStar‖ ^ 2 = ‖x - xStar‖ ^ 2 * (3 / 4) := by ring
      _ ≤ ‖x - xStar‖ ^ 2 * (1 - (1 / 4 : ℝ) * ‖x - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have hw_le : ‖w‖ ≤ ‖x - xStar‖ := norm_tangentProj_le hxStar (x - xStar)
  have hquad_expand : ⟪x - xStar, matrixOp B (x - xStar)⟫_ℝ - ν * ‖x - xStar‖ ^ 2 =
      (⟪w, matrixOp B w⟫_ℝ - ν * ‖w‖ ^ 2) + 2 * α * ⟪b, w⟫_ℝ + α ^ 2 * ⟪xStar, b⟫_ℝ := by
    have hBxStar : matrixOp B xStar = ν • xStar + b := sub_eq_iff_eq_add.mp hstat
    have h1 : ⟪x - xStar, matrixOp B (x - xStar)⟫_ℝ =
        α ^ 2 * ⟪xStar, matrixOp B xStar⟫_ℝ + 2 * α * ⟪xStar, matrixOp B w⟫_ℝ +
          ⟪w, matrixOp B w⟫_ℝ := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, inner_matrixOp_comm hB w xStar, real_inner_comm xStar (matrixOp B w)]
      ring
    have h2 : ⟪xStar, matrixOp B xStar⟫_ℝ = ν + ⟪xStar, b⟫_ℝ := by
      rw [hBxStar, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hxStar, mul_one]
    have h3 : ⟪xStar, matrixOp B w⟫_ℝ = ⟪b, w⟫_ℝ := by
      rw [inner_matrixOp_comm hB xStar w, hBxStar, inner_add_left, inner_smul_left,
        RCLike.conj_to_real, (mem_sphereTangentSubspace_iff xStar w).mp hw_mem, mul_zero, zero_add]
    have h4 : ‖x - xStar‖ ^ 2 = α ^ 2 + ‖w‖ ^ 2 := by
      conv_lhs => rw [hdecomp]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hxStar, mul_one,
        inner_smul_left, RCLike.conj_to_real, (mem_sphereTangentSubspace_iff xStar w).mp hw_mem]
      ring
    rw [h1, h2, h3, h4]
    ring
  have hsand := (tangent_rayleigh_sandwich hB hxStar hm hw_mem).1
  have hterm1 : gap * ‖w‖ ^ 2 ≤ ⟪w, matrixOp B w⟫_ℝ - ν * ‖w‖ ^ 2 := by
    dsimp [gap]; linarith
  have hterm2 : |2 * α * ⟪b, w⟫_ℝ| ≤ ‖b‖ * ‖x - xStar‖ ^ 3 := by
    have hcs : |⟪b, w⟫_ℝ| ≤ ‖b‖ * ‖w‖ := abs_real_inner_le_norm b w
    have hα_abs : |α| = (1 / 2 : ℝ) * ‖x - xStar‖ ^ 2 := by
      rw [hα_eq, abs_mul, abs_neg, abs_of_pos (by norm_num), abs_of_nonneg (sq_nonneg _)]
    calc |2 * α * ⟪b, w⟫_ℝ| = 2 * |α| * |⟪b, w⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * ((1 / 2 : ℝ) * ‖x - xStar‖ ^ 2) * (‖b‖ * ‖w‖) := by
          rw [hα_abs]
          gcongr
      _ ≤ 2 * ((1 / 2 : ℝ) * ‖x - xStar‖ ^ 2) * (‖b‖ * ‖x - xStar‖) := by gcongr
      _ = ‖b‖ * ‖x - xStar‖ ^ 3 := by ring
  have hterm3 : |α ^ 2 * ⟪xStar, b⟫_ℝ| ≤ (1 / 4 : ℝ) * ‖b‖ * ‖x - xStar‖ ^ 3 := by
    have hcs : |⟪xStar, b⟫_ℝ| ≤ ‖xStar‖ * ‖b‖ := abs_real_inner_le_norm xStar b
    have hx1 : ‖xStar‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hxStar)
    rw [hx1, one_mul] at hcs
    have hα2 : α ^ 2 = (1 / 4 : ℝ) * ‖x - xStar‖ ^ 4 := by
      rw [hα_eq]; ring
    calc |α ^ 2 * ⟪xStar, b⟫_ℝ| = α ^ 2 * |⟪xStar, b⟫_ℝ| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg α)]
      _ ≤ ((1 / 4 : ℝ) * ‖x - xStar‖ ^ 4) * ‖b‖ := by
          rw [hα2]; gcongr
      _ ≤ ((1 / 4 : ℝ) * ‖x - xStar‖ ^ 3) * ‖b‖ := by
          have : ‖x - xStar‖ ^ 4 ≤ ‖x - xStar‖ ^ 3 := by
            have : ‖x - xStar‖ ^ 4 = ‖x - xStar‖ ^ 3 * ‖x - xStar‖ := by ring
            rw [this]
            exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) 3) hx_lt_one.le
          gcongr
      _ = (1 / 4 : ℝ) * ‖b‖ * ‖x - xStar‖ ^ 3 := by ring
  have hrem_abs :
      |2 * α * ⟪b, w⟫_ℝ + α ^ 2 * ⟪xStar, b⟫_ℝ| ≤ (5 / 4 : ℝ) * C * ‖x - xStar‖ ^ 3 := by
    calc |2 * α * ⟪b, w⟫_ℝ + α ^ 2 * ⟪xStar, b⟫_ℝ|
        ≤ |2 * α * ⟪b, w⟫_ℝ| + |α ^ 2 * ⟪xStar, b⟫_ℝ| := abs_add_le _ _
      _ ≤ ‖b‖ * ‖x - xStar‖ ^ 3 + (1 / 4 : ℝ) * ‖b‖ * ‖x - xStar‖ ^ 3 := add_le_add hterm2 hterm3
      _ = (5 / 4 : ℝ) * ‖b‖ * ‖x - xStar‖ ^ 3 := by ring
      _ ≤ (5 / 4 : ℝ) * C * ‖x - xStar‖ ^ 3 := by
          have : ‖b‖ ≤ C := by dsimp [C]; linarith
          gcongr
  have hrem_ge : -(5 / 4 : ℝ) * C * ‖x - xStar‖ ^ 3 ≤ 2 * α * ⟪b, w⟫_ℝ + α ^ 2 * ⟪xStar, b⟫_ℝ := by
    linarith [(abs_le.mp hrem_abs).1]
  have hgap_norm : (3 / 4 : ℝ) * gap * ‖x - xStar‖ ^ 2 ≤ gap * ‖w‖ ^ 2 := by
    calc (3 / 4 : ℝ) * gap * ‖x - xStar‖ ^ 2
        = gap * ((3 / 4 : ℝ) * ‖x - xStar‖ ^ 2) := by ring
      _ ≤ gap * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left hw_ge hgap_pos.le
  have hdom : (5 / 4 : ℝ) * C * ‖x - xStar‖ ^ 3 < (3 / 4 : ℝ) * gap * ‖x - xStar‖ ^ 2 := by
    have hmul : C * ‖x - xStar‖ < gap / 2 := by
      have h := (lt_div_iff₀' (by positivity : 0 < 2 * C)).mp hx_lt_gap
      linarith
    have hsq_pos : 0 < ‖x - xStar‖ ^ 2 := sq_pos_of_pos hx_pos
    have : (5 / 4 : ℝ) * (C * ‖x - xStar‖) * ‖x - xStar‖ ^ 2 <
        (3 / 4 : ℝ) * gap * ‖x - xStar‖ ^ 2 :=
      mul_lt_mul_of_pos_right (by linarith) hsq_pos
    have heq_cube : (5 / 4 : ℝ) * C * ‖x - xStar‖ ^ 3 =
        (5 / 4 : ℝ) * (C * ‖x - xStar‖) * ‖x - xStar‖ ^ 2 := by ring
    linarith
  rw [← sub_pos, sphereQuadObj_sub_eq_of_stationary hB hx_sph hxStar hstat, hquad_expand]
  linarith

/-- Along the spherical geodesic $\gamma(t) = (1 + t^2)^{-1/2}(\mathbf{x}_* + t\mathbf{v})$
in a unit tangent direction $\mathbf{v} \perp \mathbf{x}_*$ with
$\langle \mathbf{v}, \mathbf{B}\mathbf{v}\rangle < \nu$, the objective strictly decreases
for all sufficiently small $t > 0$. -/
private lemma exists_geodesic_ray_lt {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {b xStar v : EuclideanSpace ℝ (Fin m)} {ν : ℝ}
    (hxStar : ‖xStar‖ ^ 2 = 1) (hstat : matrixOp B xStar - b = ν • xStar)
    (hv_norm : ‖v‖ ^ 2 = 1) (hv_perp : ⟪xStar, v⟫_ℝ = 0)
    (hv_lt : ⟪v, matrixOp B v⟫_ℝ < ν) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ →
      let γ : EuclideanSpace ℝ (Fin m) := (Real.sqrt (1 + t ^ 2))⁻¹ • (xStar + t • v)
      ‖γ‖ ^ 2 = 1 ∧ sphereQuadObj B b γ < sphereQuadObj B b xStar := by
  let gap := ν - ⟪v, matrixOp B v⟫_ℝ
  have hgap_pos : 0 < gap := sub_pos.mpr hv_lt
  let C := ‖b‖ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨min 1 (gap / (16 * C)), lt_min zero_lt_one (div_pos hgap_pos (by positivity)),
    fun t ht_pos ht_lt ↦ ?_⟩
  intro γ
  have ht_le_one : t ≤ 1 := le_trans ht_lt.le (min_le_left _ _)
  have ht_le_gap : t ≤ gap / (16 * C) := le_trans ht_lt.le (min_le_right _ _)
  have hγ_sph : ‖γ‖ ^ 2 = 1 := by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hinner : ‖xStar + t • v‖ ^ 2 = 1 + t ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hxStar, hv_norm,
        inner_smul_right, hv_perp]
      ring
    dsimp [γ]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt hpos.le, hinner, inv_mul_cancel₀ hpos.ne']
  let c_t := (Real.sqrt (1 + t ^ 2))⁻¹ - 1
  let s_t := t * (Real.sqrt (1 + t ^ 2))⁻¹
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + t ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
  have hsqrt_pos : 0 < Real.sqrt (1 + t ^ 2) := by positivity
  have hc_abs : |c_t| ≤ t ^ 2 := by
    have hc_eq : c_t = -t ^ 2 / (Real.sqrt (1 + t ^ 2) * (1 + Real.sqrt (1 + t ^ 2))) := by
      dsimp [c_t]
      have hne1 : Real.sqrt (1 + t ^ 2) ≠ 0 := hsqrt_pos.ne'
      have hne2 : 1 + Real.sqrt (1 + t ^ 2) ≠ 0 := by linarith
      field_simp [hne1, hne2]
      have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
      linarith
    rw [hc_eq, abs_div, abs_neg, abs_of_nonneg (sq_nonneg t),
      abs_of_pos (mul_pos hsqrt_pos (by linarith))]
    have hdenom : 1 ≤ Real.sqrt (1 + t ^ 2) * (1 + Real.sqrt (1 + t ^ 2)) :=
      one_le_mul_of_one_le_of_one_le hsqrt_ge (by linarith)
    exact div_le_self (sq_nonneg t) hdenom
  have hs_le : s_t ≤ t := div_le_self ht_pos.le hsqrt_ge
  have hs_ge : t / 2 ≤ s_t := by
    have hsqrt_le : Real.sqrt (1 + t ^ 2) ≤ 2 := by
      have htsq : t ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ ht_pos.le ht_le_one 2
      calc Real.sqrt (1 + t ^ 2) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := Real.sqrt_sq (by norm_num)
    dsimp [s_t]; rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hsqrt_pos hsqrt_le) ht_pos.le
  have hcurve_diff : γ - xStar = c_t • xStar + s_t • v := by
    dsimp [γ, c_t, s_t]; rw [smul_add, sub_smul, one_smul, smul_smul, mul_comm t _]; abel
  have hBxStar : matrixOp B xStar = ν • xStar + b := sub_eq_iff_eq_add.mp hstat
  have hquad_t : ⟪γ - xStar, matrixOp B (γ - xStar)⟫_ℝ - ν * ‖γ - xStar‖ ^ 2 =
      -gap * s_t ^ 2 + 2 * c_t * s_t * ⟪b, v⟫_ℝ + c_t ^ 2 * ⟪xStar, b⟫_ℝ := by
    have h1 : ⟪γ - xStar, matrixOp B (γ - xStar)⟫_ℝ =
        c_t ^ 2 * ⟪xStar, matrixOp B xStar⟫_ℝ + 2 * c_t * s_t * ⟪xStar, matrixOp B v⟫_ℝ +
          s_t ^ 2 * ⟪v, matrixOp B v⟫_ℝ := by
      rw [hcurve_diff, map_add, map_smul, map_smul, inner_add_left, inner_add_right,
        inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_matrixOp_comm hB v xStar, real_inner_comm xStar (matrixOp B v)]
      simp only [RCLike.conj_to_real]
      ring
    have h2 : ⟪xStar, matrixOp B xStar⟫_ℝ = ν + ⟪xStar, b⟫_ℝ := by
      rw [hBxStar, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hxStar, mul_one]
    have h3 : ⟪xStar, matrixOp B v⟫_ℝ = ⟪b, v⟫_ℝ := by
      rw [inner_matrixOp_comm hB xStar v, hBxStar, inner_add_left, inner_smul_left,
        RCLike.conj_to_real, hv_perp, mul_zero, zero_add]
    have h4 : ‖γ - xStar‖ ^ 2 = c_t ^ 2 + s_t ^ 2 := by
      rw [hcurve_diff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, hxStar, hv_norm, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hv_perp]
      ring
    rw [h1, h2, h3, h4]; dsimp [gap]; ring
  have hcs1 : |⟪b, v⟫_ℝ| ≤ C := by
    have h1 : |⟪b, v⟫_ℝ| ≤ ‖b‖ * ‖v‖ := abs_real_inner_le_norm b v
    have hv1 : ‖v‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hv_norm)
    have hbC : ‖b‖ ≤ C := by dsimp [C]; linarith
    rw [hv1, mul_one] at h1; exact le_trans h1 hbC
  have hcs2 : |⟪xStar, b⟫_ℝ| ≤ C := by
    have h1 : |⟪xStar, b⟫_ℝ| ≤ ‖xStar‖ * ‖b‖ := abs_real_inner_le_norm xStar b
    have hx1 : ‖xStar‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hxStar)
    have hbC : ‖b‖ ≤ C := by dsimp [C]; linarith
    rw [hx1, one_mul] at h1; exact le_trans h1 hbC
  have hrem1 : |2 * c_t * s_t * ⟪b, v⟫_ℝ| ≤ 2 * C * t ^ 3 := by
    have hs_abs : |s_t| ≤ t := by
      rw [abs_of_nonneg (mul_nonneg ht_pos.le (inv_nonneg.mpr hsqrt_pos.le))]; exact hs_le
    calc |2 * c_t * s_t * ⟪b, v⟫_ℝ| = 2 * |c_t| * |s_t| * |⟪b, v⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * t ^ 2 * t * C := by gcongr
      _ = 2 * C * t ^ 3 := by ring
  have hrem2 : |c_t ^ 2 * ⟪xStar, b⟫_ℝ| ≤ C * t ^ 3 := by
    have ht4 : t ^ 4 ≤ t ^ 3 := by
      have : t ^ 4 = t ^ 3 * t := by ring
      rw [this]
      exact mul_le_of_le_one_right (pow_nonneg ht_pos.le 3) ht_le_one
    calc |c_t ^ 2 * ⟪xStar, b⟫_ℝ| = |c_t| ^ 2 * |⟪xStar, b⟫_ℝ| := by rw [abs_mul, abs_pow]
      _ ≤ (t ^ 2) ^ 2 * C := by gcongr
      _ = t ^ 4 * C := by ring
      _ ≤ t ^ 3 * C := mul_le_mul_of_nonneg_right ht4 hC_pos.le
      _ = C * t ^ 3 := by ring
  have hmain_term : (gap / 4) * t ^ 2 ≤ gap * s_t ^ 2 := by
    have hst : (t / 2) ^ 2 ≤ s_t ^ 2 := pow_le_pow_left₀ (by positivity) hs_ge 2
    calc (gap / 4) * t ^ 2 = gap * (t / 2) ^ 2 := by ring
      _ ≤ gap * s_t ^ 2 := mul_le_mul_of_nonneg_left hst hgap_pos.le
  have hdom : 3 * C * t ^ 3 < (gap / 4) * t ^ 2 := by
    have hmul : 16 * (C * t) ≤ gap := by
      have h0 : 16 * C * t ≤ gap := (le_div_iff₀' (by positivity : 0 < 16 * C)).mp ht_le_gap
      calc 16 * (C * t) = 16 * C * t := by ring
        _ ≤ gap := h0
    have hCt_pos : 0 < C * t := mul_pos hC_pos ht_pos
    have hlt3 : 3 * (C * t) < gap / 4 := by
      have h4 : 4 * (3 * (C * t)) < gap := by
        calc 4 * (3 * (C * t)) = 12 * (C * t) := by ring
          _ < 12 * (C * t) + 4 * (C * t) := lt_add_of_pos_right _ (by positivity)
          _ = 16 * (C * t) := by ring
          _ ≤ gap := hmul
      calc 3 * (C * t) = (1 / 4 : ℝ) * (4 * (3 * (C * t))) := by ring
        _ < (1 / 4 : ℝ) * gap := mul_lt_mul_of_pos_left h4 (by norm_num)
        _ = gap / 4 := by ring
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    calc 3 * C * t ^ 3 = (3 * (C * t)) * t ^ 2 := by ring
      _ < (gap / 4) * t ^ 2 := mul_lt_mul_of_pos_right hlt3 ht2_pos
  have hneg : ⟪γ - xStar, matrixOp B (γ - xStar)⟫_ℝ - ν * ‖γ - xStar‖ ^ 2 < 0 := by
    rw [hquad_t]
    have h1 := (abs_le.mp hrem1).2
    have h2 := (abs_le.mp hrem2).2
    have hsum : -gap * s_t ^ 2 + 2 * c_t * s_t * ⟪b, v⟫_ℝ + c_t ^ 2 * ⟪xStar, b⟫_ℝ ≤
        3 * C * t ^ 3 - (gap / 4) * t ^ 2 := by
      calc -gap * s_t ^ 2 + 2 * c_t * s_t * ⟪b, v⟫_ℝ + c_t ^ 2 * ⟪xStar, b⟫_ℝ
          ≤ -(gap / 4) * t ^ 2 + 2 * C * t ^ 3 + C * t ^ 3 := by
            linarith
        _ = 3 * C * t ^ 3 - (gap / 4) * t ^ 2 := by ring
    exact lt_of_le_of_lt hsum (sub_neg.mpr hdom)
  have hdiff := sphereQuadObj_sub_eq_of_stationary hB hγ_sph hxStar hstat
  exact ⟨hγ_sph, by linarith⟩

/-- **Vu et al. (2019), Lemma 2 (second-order necessary condition)**: If $\mathbf{x}_*$ is a
local minimizer of `sphereQuadObj B b` on $\mathcal{S}^{m-1}$ with multiplier $\nu$, then
$\nu \le \lambda_{m-1}(\mathbf{x}_*)$. -/
theorem vuLemma2_localMin_nec {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {b xStar : EuclideanSpace ℝ (Fin m)} {ν : ℝ} (hm : 2 ≤ m)
    (hxStar : ‖xStar‖ ^ 2 = 1) (hstat : matrixOp B xStar - b = ν • xStar)
    (hmin : IsLocalMinOn (sphereQuadObj B b) {x | ‖x‖ ^ 2 = 1} xStar) :
    ν ≤ tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩ := by
  by_contra hlt
  push Not at hlt
  let wSub := tangentEigenvectorBasis hB hxStar ⟨m - 2, by omega⟩
  let w := wSub.1
  have hw_perp : ⟪xStar, w⟫_ℝ = 0 := (mem_sphereTangentSubspace_iff xStar w).mp wSub.2
  have hw_norm : ‖w‖ ^ 2 = 1 := by
    have h1 : ‖wSub‖ ^ 2 = 1 := by
      rw [(tangentEigenvectorBasis hB hxStar).orthonormal.1 ⟨m - 2, by omega⟩, one_pow]
    exact h1
  have hw_quad : ⟪w, matrixOp B w⟫_ℝ = tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩ := by
    have h1 : ⟪wSub, tangentProjectedOperator B hxStar wSub⟫_ℝ =
        tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩ := by
      have heig : tangentProjectedOperator B hxStar wSub =
          tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩ • wSub :=
        (isSymmetric_tangentProjectedOperator hB hxStar).apply_eigenvectorBasis
          (finrank_sphereTangentSubspace hxStar) ⟨m - 2, by omega⟩
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq,
        (tangentEigenvectorBasis hB hxStar).orthonormal.1 ⟨m - 2, by omega⟩]
      ring
    calc ⟪w, matrixOp B w⟫_ℝ
        = ⟪tangentProj xStar w, matrixOp B w⟫_ℝ := by rw [tangentProj_eq_self_of_mem wSub.2]
      _ = ⟪w, tangentProj xStar (matrixOp B w)⟫_ℝ := (inner_tangentProj_comm xStar w _).symm
      _ = ⟪w, (tangentProjectedOperator B hxStar wSub).1⟫_ℝ := rfl
      _ = ⟪wSub, tangentProjectedOperator B hxStar wSub⟫_ℝ := by rw [Submodule.coe_inner]
      _ = tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩ := h1
  have hw_lt : ⟪w, matrixOp B w⟫_ℝ < ν := by rw [hw_quad]; exact hlt
  obtain ⟨δ₁, hδ₁, hray⟩ := exists_geodesic_ray_lt hB hxStar hstat hw_norm hw_perp hw_lt
  have hcurve_tendsto :
      Tendsto (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2))⁻¹ • (xStar + t • w)) (𝓝 0) (𝓝 xStar) := by
    have h1 : Tendsto (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2))⁻¹) (𝓝 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2))⁻¹) :=
        (continuous_const.add (continuous_pow 2)).sqrt.inv₀
          (fun x ↦ (Real.sqrt_pos.mpr (by positivity : 0 < 1 + x ^ 2)).ne')
      simpa [ContinuousAt] using hc.continuousAt (x := 0)
    have h2 : Tendsto (fun t : ℝ ↦ xStar + t • w) (𝓝 0) (𝓝 xStar) := by
      have hc2 : Continuous (fun t : ℝ ↦ xStar + t • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa [ContinuousAt] using hc2.continuousAt (x := 0)
    have hmul := h1.smul h2
    simp only [one_smul] at hmul
    exact hmul
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmin
  obtain ⟨δ₂, hδ₂, hball⟩ := hmin
  obtain ⟨δ₃, hδ₃, hball3⟩ := Metric.eventually_nhds_iff.mp
    (hcurve_tendsto (Metric.ball_mem_nhds xStar hδ₂))
  let t := min (δ₁ / 2) (δ₃ / 2)
  have ht_pos : 0 < t := lt_min (half_pos hδ₁) (half_pos hδ₃)
  have h1 := hray t ht_pos (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁))
  have h2 : dist ((Real.sqrt (1 + t ^ 2))⁻¹ • (xStar + t • w)) xStar < δ₂ := by
    apply hball3
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₃)
  linarith [hball h2 h1.1, h1.2]

/-- **Vu et al. (2019), Lemma 2 (homogeneous exact equivalence, $\mathbf{b} = \mathbf{0}$)**:
When $\mathbf{b} = \mathbf{0}$, a stationary point $\mathbf{x}_*$ of the quadratic sphere problem
is a strict local minimizer if and only if $\nu(\mathbf{x}_*) < \lambda_{m-1}(\mathbf{x}_*)$. -/
theorem vuLemma2_strictLocalMin_iff_of_homogeneous {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {xStar : EuclideanSpace ℝ (Fin m)} {ν : ℝ} (hm : 2 ≤ m)
    (hxStar : ‖xStar‖ ^ 2 = 1) (hstat : matrixOp B xStar = ν • xStar) :
    Optimization.IsStrictLocalMinOn (sphereQuadObj B 0) {x | ‖x‖ ^ 2 = 1} xStar ↔
      ν < tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩ := by
  have hstat0 : matrixOp B xStar - 0 = ν • xStar := by simpa using hstat
  refine ⟨fun hstrict ↦ ?_, vuLemma2_strictLocalMin hB hm hxStar hstat0⟩
  have hle := vuLemma2_localMin_nec hB hm hxStar hstat0 hstrict.isLocalMinOn
  refine lt_of_le_of_ne hle ?_
  intro heq
  let wSub := tangentEigenvectorBasis hB hxStar ⟨m - 2, by omega⟩
  let w := wSub.1
  have hw_perp : ⟪xStar, w⟫_ℝ = 0 := (mem_sphereTangentSubspace_iff xStar w).mp wSub.2
  have hw_norm : ‖w‖ ^ 2 = 1 := by
    have h1 : ‖wSub‖ ^ 2 = 1 := by
      rw [(tangentEigenvectorBasis hB hxStar).orthonormal.1 ⟨m - 2, by omega⟩, one_pow]
    exact h1
  have hw_quad : ⟪w, matrixOp B w⟫_ℝ = ν := by
    rw [heq]
    have h1 : ⟪wSub, tangentProjectedOperator B hxStar wSub⟫_ℝ =
        tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩ := by
      have heig : tangentProjectedOperator B hxStar wSub =
          tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩ • wSub :=
        (isSymmetric_tangentProjectedOperator hB hxStar).apply_eigenvectorBasis
          (finrank_sphereTangentSubspace hxStar) ⟨m - 2, by omega⟩
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq,
        (tangentEigenvectorBasis hB hxStar).orthonormal.1 ⟨m - 2, by omega⟩]
      ring
    calc ⟪w, matrixOp B w⟫_ℝ
        = ⟪tangentProj xStar w, matrixOp B w⟫_ℝ := by rw [tangentProj_eq_self_of_mem wSub.2]
      _ = ⟪w, tangentProj xStar (matrixOp B w)⟫_ℝ := (inner_tangentProj_comm xStar w _).symm
      _ = ⟪w, (tangentProjectedOperator B hxStar wSub).1⟫_ℝ := rfl
      _ = ⟪wSub, tangentProjectedOperator B hxStar wSub⟫_ℝ := by rw [Submodule.coe_inner]
      _ = tangentEigenvalues hB hxStar ⟨m - 2, by omega⟩ := h1
  let curve : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ (Real.sqrt (1 + t ^ 2))⁻¹ • (xStar + t • w)
  have hcurve_sph : ∀ t : ℝ, ‖curve t‖ ^ 2 = 1 := fun t ↦ by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hinner : ‖xStar + t • w‖ ^ 2 = 1 + t ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hxStar, hw_norm,
        inner_smul_right, hw_perp]
      ring
    dsimp [curve]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt hpos.le, hinner, inv_mul_cancel₀ hpos.ne']
  have hcurve_ne : ∀ t : ℝ, t ≠ 0 → curve t ≠ xStar := fun t ht hxeq ↦ by
    have hinner := congrArg (fun u ↦ ⟪w, u⟫_ℝ) hxeq
    dsimp [curve] at hinner
    rw [inner_smul_right, inner_add_right, inner_smul_right, real_inner_comm xStar w, hw_perp,
      real_inner_self_eq_norm_sq, hw_norm] at hinner
    have hpos : 0 < Real.sqrt (1 + t ^ 2) := by positivity
    have ht0 : t = 0 := by
      have : (Real.sqrt (1 + t ^ 2))⁻¹ * (0 + t * 1) = 0 := hinner
      simp only [zero_add, mul_one] at this
      exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hpos.ne')
    exact ht ht0
  have hcurve_val : ∀ t : ℝ, sphereQuadObj B 0 (curve t) = sphereQuadObj B 0 xStar := fun t ↦ by
    have hdiff := sphereQuadObj_sub_eq_of_stationary hB (hcurve_sph t) hxStar hstat0
    have hval0 :
        ⟪curve t - xStar, matrixOp B (curve t - xStar)⟫_ℝ - ν * ‖curve t - xStar‖ ^ 2 = 0 := by
      let c_t := (Real.sqrt (1 + t ^ 2))⁻¹ - 1
      let s_t := t * (Real.sqrt (1 + t ^ 2))⁻¹
      have hcd : curve t - xStar = c_t • xStar + s_t • w := by
        dsimp [curve, c_t, s_t]
        rw [smul_add, sub_smul, one_smul, smul_smul, mul_comm t _]
        abel
      have h2 : ⟪xStar, matrixOp B xStar⟫_ℝ = ν := by
        rw [hstat, inner_smul_right, real_inner_self_eq_norm_sq, hxStar, mul_one]
      have h3 : ⟪matrixOp B w, xStar⟫_ℝ = 0 := by
        rw [← inner_matrixOp_comm hB w xStar, hstat, inner_smul_right,
          real_inner_comm xStar w, hw_perp, mul_zero]
      have h3' : ⟪xStar, matrixOp B w⟫_ℝ = 0 := by
        rw [real_inner_comm, h3]
      rw [hcd, map_add, map_smul, map_smul, inner_add_left, inner_add_right,
        inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_matrixOp_comm hB w xStar, h2, h3, h3', hw_quad,
        norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, hxStar, hw_norm, inner_smul_left, inner_smul_right,
        hw_perp]
      simp only [RCLike.conj_to_real]
      ring
    linarith
  have hcurve_tendsto : Tendsto curve (𝓝 0) (𝓝 xStar) := by
    have h1 : Tendsto (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2))⁻¹) (𝓝 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2))⁻¹) :=
        (continuous_const.add (continuous_pow 2)).sqrt.inv₀
          (fun x ↦ (Real.sqrt_pos.mpr (by positivity : 0 < 1 + x ^ 2)).ne')
      simpa [ContinuousAt] using hc.continuousAt (x := 0)
    have h2 : Tendsto (fun t : ℝ ↦ xStar + t • w) (𝓝 0) (𝓝 xStar) := by
      have hc2 : Continuous (fun t : ℝ ↦ xStar + t • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa [ContinuousAt] using hc2.continuousAt (x := 0)
    have hmul := h1.smul h2
    simp only [one_smul] at hmul
    exact hmul
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hcurve_tendsto hstrict.2)
  have ht_ball : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  have hlt_val := hδ ht_ball (hcurve_sph (δ / 2)) (hcurve_ne (δ / 2) (half_pos hδ_pos).ne')
  linarith [hcurve_val (δ / 2)]

/-- **Vu et al. (2019), Lemma 2 (global minimizer characterization)**: A stationary point
$\mathbf{x}_*$ with $\mathbf{B}\mathbf{x}_* - \mathbf{b} = \nu \mathbf{x}_*$ is a global
minimizer of `sphereQuadObj B b` on $\mathcal{S}^{m-1}$ if and only if
$\nu \le \lambda_{\min}(\mathbf{B})$. -/
theorem vuLemma2_globalMin_iff {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsSymm)
    {b xStar : EuclideanSpace ℝ (Fin m)} {ν : ℝ} (hm : 1 ≤ m)
    (hxStar : ‖xStar‖ ^ 2 = 1) (hstat : matrixOp B xStar - b = ν • xStar) :
    let hBh := Matrix.isHermitian_iff_isSymm.mpr hB
    IsMinOn (sphereQuadObj B b) {x | ‖x‖ ^ 2 = 1} xStar ↔
      ν ≤ hBh.eigenvalues₀ ⟨m - 1, by rw [Fintype.card_fin]; omega⟩ := by
  intro hBh
  let lamMin := hBh.eigenvalues₀ ⟨m - 1, by rw [Fintype.card_fin]; omega⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  have hmin_rayleigh : ∀ u : EuclideanSpace ℝ (Fin m), lamMin * ‖u‖ ^ 2 ≤ ⟪u, matrixOp B u⟫_ℝ := by
    intro u
    let q := hBh.eigenvectorBasis
    have hqeig : ∀ k : Fin m, matrixOp B (q k) = hBh.eigenvalues k • q k := fun k ↦ by
      ext j
      exact congr_fun (hBh.mulVec_eigenvectorBasis k) j
    have hnorm_q : ‖u‖ ^ 2 = ∑ k : Fin m, (q.repr u k) ^ 2 := by
      rw [← LinearIsometryEquiv.norm_map q.repr, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have hquad_q : ⟪u, matrixOp B u⟫_ℝ = ∑ k : Fin m, hBh.eigenvalues k * (q.repr u k) ^ 2 := by
      have hrepr : ∀ k : Fin m, q.repr (matrixOp B u) k = hBh.eigenvalues k * q.repr u k := by
        intro k
        rw [q.repr_apply_apply, q.repr_apply_apply, inner_matrixOp_comm hB, hqeig k,
          inner_smul_left, RCLike.conj_to_real]
      calc ⟪u, matrixOp B u⟫_ℝ = ⟪q.repr u, q.repr (matrixOp B u)⟫_ℝ :=
            (q.repr.inner_map_map _ _).symm
        _ = ∑ k : Fin m, hBh.eigenvalues k * (q.repr u k) ^ 2 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
            simp only [dotProduct, hrepr]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hnorm_q, hquad_q, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hk_eq : hBh.eigenvalues k = hBh.eigenvalues₀ (e.symm k) := rfl
    have hk_lt : (e.symm k).1 < m := by simpa using (e.symm k).2
    rw [hk_eq]
    exact hBh.eigenvalues₀_antitone (by simp only [Fin.le_def]; omega)
  constructor
  · intro hgmin
    by_contra hlt
    push Not at hlt
    let k₀ : Fin m := e ⟨m - 1, by rw [Fintype.card_fin]; omega⟩
    let v : EuclideanSpace ℝ (Fin m) := hBh.eigenvectorBasis k₀
    have hv_norm : ‖v‖ ^ 2 = 1 := by
      rw [hBh.eigenvectorBasis.orthonormal.1 k₀, one_pow]
    have hv_eig : matrixOp B v = lamMin • v := by
      ext i
      rw [matrixOp_apply]
      have heig := congr_fun (hBh.mulVec_eigenvectorBasis k₀) i
      have hk_eq : hBh.eigenvalues k₀ = lamMin := by
        change hBh.eigenvalues₀ (e.symm k₀) = lamMin
        dsimp [k₀, lamMin]
        rw [e.symm_apply_apply]
      simpa [v, hk_eq] using heig
    by_cases hinner : ⟪xStar, v⟫_ℝ = 0
    · have hv_lt : ⟪v, matrixOp B v⟫_ℝ < ν := by
        rw [hv_eig, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, mul_one]
        exact hlt
      obtain ⟨δ₁, hδ₁, hray⟩ := exists_geodesic_ray_lt hB hxStar hstat hv_norm hinner hv_lt
      obtain ⟨hγ_sph, hγ_lt⟩ := hray (δ₁ / 2) (half_pos hδ₁) (half_lt_self hδ₁)
      have hle : sphereQuadObj B b xStar ≤ sphereQuadObj B b _ := hgmin hγ_sph
      linarith
    · let x_refl := xStar - (2 * ⟪xStar, v⟫_ℝ) • v
      have hrefl_sph : ‖x_refl‖ ^ 2 = 1 := by
        dsimp [x_refl]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hxStar, hv_norm,
          inner_smul_right]
        ring
      have hle : sphereQuadObj B b xStar ≤ sphereQuadObj B b x_refl := hgmin hrefl_sph
      have hdiff := sphereQuadObj_sub_eq_of_stationary hB hrefl_sph hxStar hstat
      have hrefl_sub : x_refl - xStar = -(2 * ⟪xStar, v⟫_ℝ) • v := by
        simp only [x_refl, sub_sub_cancel_left, neg_smul]
      have hquad_refl :
          ⟪x_refl - xStar, matrixOp B (x_refl - xStar)⟫_ℝ - ν * ‖x_refl - xStar‖ ^ 2 =
            4 * ⟪xStar, v⟫_ℝ ^ 2 * (lamMin - ν) := by
        rw [hrefl_sub, map_smul, hv_eig, smul_smul, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, hv_norm,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv_norm]
        ring
      have hpos_sq : 0 < ⟪xStar, v⟫_ℝ ^ 2 := sq_pos_of_ne_zero hinner
      have hneg_prod : 4 * ⟪xStar, v⟫_ℝ ^ 2 * (lamMin - ν) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlt)
      linarith
  · intro hν
    rw [IsMinOn, IsMinFilter, eventually_principal]
    intro x hx
    change ‖x‖ ^ 2 = 1 at hx
    have hdiff := sphereQuadObj_sub_eq_of_stationary hB hx hxStar hstat
    have hr := hmin_rayleigh (x - xStar)
    have hge : ν * ‖x - xStar‖ ^ 2 ≤ ⟪x - xStar, matrixOp B (x - xStar)⟫_ℝ :=
      le_trans (mul_le_mul_of_nonneg_right hν (sq_nonneg _)) hr
    have hnonneg :
        0 ≤ (1 / 2 : ℝ) * (⟪x - xStar, matrixOp B (x - xStar)⟫_ℝ - ν * ‖x - xStar‖ ^ 2) :=
      mul_nonneg (by norm_num) (sub_nonneg.mpr hge)
    linarith

end TangentSpectrumAndVuLemma2

section AppendixCCounterexamples

/-- **Appendix C (, lines 897–899) counterexample**:
For $\mathbf{B} = \mathrm{diag}(1, 2)$ and $\mathbf{b} = (1/\sqrt{2}, 3/\sqrt{2})^\top$, the point
$\mathbf{x}_* = (1/\sqrt{2}, 1/\sqrt{2})^\top$ is the strict global minimizer of the unscaled
objective $\mathbf{x}^\top\mathbf{B}\mathbf{x} - \mathbf{b}^\top\mathbf{x}$ on $\mathcal{S}^1$,
yet $\mathbf{B}\mathbf{x}_* - \mathbf{b} = (0, -1/\sqrt{2})^\top$ is not a scalar multiple of
$\mathbf{x}_*$. The stationarity condition $\mathbf{B}\mathbf{x}_* - \mathbf{b} = \nu\mathbf{x}_*$
in Lemma 1 holds for
$\frac{1}{2}\mathbf{x}^\top\mathbf{B}\mathbf{x} - \mathbf{b}^\top\mathbf{x}$. -/
theorem vuEq7_unscaled_not_stationary_counterexample :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (b xStar : EuclideanSpace ℝ (Fin 2)),
      B.IsSymm ∧ ‖xStar‖ ^ 2 = 1 ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ^ 2 = 1 → u ≠ xStar →
        ⟪xStar, matrixOp B xStar⟫_ℝ - ⟪b, xStar⟫_ℝ <
          ⟪u, matrixOp B u⟫_ℝ - ⟪b, u⟫_ℝ) ∧
      (¬ ∃ ν : ℝ, matrixOp B xStar - b = ν • xStar) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_pos : 0 < s := by positivity
  have hs2 : s ^ 2 = 1 / 2 := by
    dsimp [s]
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, 3 * s]
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, s]
  have hB : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hxStar : ‖xStar‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [xStar, Real.norm_eq_abs, sq_abs]
    linarith
  refine ⟨B, b, xStar, hB, hxStar, ?_, ?_⟩
  · intro u hu hne
    have hu_sq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hu
      simpa [Real.norm_eq_abs, sq_abs] using hu
    have hval_xStar : ⟪xStar, matrixOp B xStar⟫_ℝ - ⟪b, xStar⟫_ℝ = -s ^ 2 := by
      rw [inner_matrixOp_eq_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [dotProduct, Fin.sum_univ_two, B, b, xStar, Matrix.mulVec_diagonal]
      ring
    have hval_u : ⟪u, matrixOp B u⟫_ℝ - ⟪b, u⟫_ℝ =
        (u 0) ^ 2 + 2 * (u 1) ^ 2 - s * u 0 - 3 * s * u 1 := by
      rw [inner_matrixOp_eq_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [dotProduct, Fin.sum_univ_two, B, b, Matrix.mulVec_diagonal]
      ring
    have hnot_both : u 0 ≠ s ∨ u 1 ≠ s := by
      by_contra hboth
      push Not at hboth
      apply hne
      ext i
      fin_cases i <;> simp [xStar, hboth.1, hboth.2]
    rw [hval_xStar, hval_u]
    rcases hnot_both with h0 | h1
    · have hsq0 : 0 < (u 0 - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h0)
      have hsq1 : 0 ≤ (u 1 - s) ^ 2 := sq_nonneg _
      nlinarith
    · have hsq0 : 0 ≤ (u 0 - s) ^ 2 := sq_nonneg _
      have hsq1 : 0 < (u 1 - s) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
      nlinarith
  · rintro ⟨ν, hν⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hν
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hν
    have h0' : (0 : ℝ) = ν * s := by
      simpa [B, b, xStar, matrixOp_apply, Matrix.mulVec_diagonal] using h0
    have h1'' : 2 * s - 3 * s = ν * s := by
      simpa [B, b, xStar, matrixOp_apply, Matrix.mulVec_diagonal] using h1
    have h1' : -s = ν * s := by linarith
    rcases mul_eq_zero.mp h0'.symm with rfl | hs0 <;> linarith

/-- **Appendix C (, line 915) inhomogeneous boundary counterexample**:
When $\mathbf{b} \ne \mathbf{0}$, strict local minimality does not imply strict inequality
$\nu(\mathbf{x}_*) < \lambda_{m-1}(\mathbf{x}_*)$. For $\mathbf{B} = \mathrm{diag}(0, -1)$ and
$\mathbf{b} = (1, 0)^\top$, the stationary point $\mathbf{x}_* = (1, 0)^\top$ satisfies
$\nu(\mathbf{x}_*) = -1 = \lambda_1(\mathbf{x}_*)$ yet is the strict global (hence strict
local) minimizer of `sphereQuadObj B b` on $\mathcal{S}^1$. -/
theorem vuLemma2_inhomogeneous_boundary_counterexample :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (b xStar : EuclideanSpace ℝ (Fin 2)) (ν : ℝ)
      (hB : B.IsSymm) (hxStar : ‖xStar‖ ^ 2 = 1),
      matrixOp B xStar - b = ν • xStar ∧
      ν = tangentEigenvalues hB hxStar ⟨0, by omega⟩ ∧
      Optimization.IsStrictLocalMinOn (sphereQuadObj B b) {x | ‖x‖ ^ 2 = 1} xStar := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, -1]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hB : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hxStar : ‖xStar‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [xStar]
  refine ⟨B, b, xStar, -1, hB, hxStar, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [B, b, xStar, matrixOp_apply, Matrix.mulVec_diagonal]
  · let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hw_mem : w ∈ sphereTangentSubspace xStar := by
      rw [mem_sphereTangentSubspace_iff, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [dotProduct, Fin.sum_univ_two, xStar, w]
    have hw_norm : ‖w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [w]
    have hw_quad : ⟪w, matrixOp B w⟫_ℝ = -1 := by
      rw [inner_matrixOp_eq_dotProduct]
      simp [dotProduct, Fin.sum_univ_two, B, w, Matrix.mulVec_diagonal]
    have hsand := tangent_rayleigh_sandwich hB hxStar (by norm_num : 2 ≤ 2) hw_mem
    simp only [Nat.sub_self, hw_norm, hw_quad, mul_one] at hsand
    linarith [hsand.1, hsand.2]
  · rw [Optimization.isStrictLocalMinOn_iff]
    refine ⟨hxStar, Filter.Eventually.of_forall fun u hu hne ↦ ?_⟩
    change ‖u‖ ^ 2 = 1 at hu
    have hu_sq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hu
      simpa [Real.norm_eq_abs, sq_abs] using hu
    have hval_xStar : sphereQuadObj B b xStar = -1 := by
      rw [sphereQuadObj_def, inner_matrixOp_eq_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [dotProduct, Fin.sum_univ_two, B, b, xStar, Matrix.mulVec_diagonal]
    have hval_u : sphereQuadObj B b u = -(1 / 2 : ℝ) * (u 1) ^ 2 - u 0 := by
      rw [sphereQuadObj_def, inner_matrixOp_eq_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [dotProduct, Fin.sum_univ_two, B, b, Matrix.mulVec_diagonal]
      ring
    have hu0_ne : u 0 ≠ 1 := by
      intro hu0
      have hu1_sq : (u 1) ^ 2 = 0 := by nlinarith
      have hu1 : u 1 = 0 := sq_eq_zero_iff.mp hu1_sq
      apply hne
      ext i
      fin_cases i <;> simp [xStar, hu0, hu1]
    have hsq : 0 < (u 0 - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hu0_ne)
    rw [hval_xStar, hval_u]
    nlinarith

end AppendixCCounterexamples

end Papers.arxiv_2202_00211
