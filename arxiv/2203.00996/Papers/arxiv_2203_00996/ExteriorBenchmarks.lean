module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ebraheem Aldahham, Lehel Banjai, "A
   modified convolution quadrature combined with the method of fundamental solutions and
   Galerkin BEM for acoustic scattering", arXiv:2203.00996, https://arxiv.org/abs/2203.00996.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RetardedLayerPotential.Defs
public import PaperLib.NumericalAnalysis.BoundaryElement.PlanarKernel
public import Papers.arxiv_2203_00996.ConvolutionQuadrature

import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Exterior Acoustic Scattering Benchmark Geometries, Plane Waves, and Discrete CQ Scaling

This module formalizes the exterior transient acoustic wave scattering benchmark configurations,
method of fundamental solutions (MFS) collocation and source point sets, piecewise-smooth
non-convex four-semicircle Galerkin scatterer, Gaussian-modulated plane waves, and discrete
convolution quadrature (CQ) contour frequency bounds from Aldahham and Banjai (`arXiv:2203.00996v1`,
Subsections 7.1 and 7.2). All declarations and theorems in this file are proved in Lean with
standard axioms.

## Main declarations

* **Subsection 7.1 — Unit disk, Joukowsky conformal two-ellipse MFS geometry, and error metric**:
  `unitDisk2D`, `fromComplex2D`, `ellipseConformalMap`, `ellipseConformalMap_eq`,
  `ellipseConformalMap_circle_eq`, `ellipseConformalMap_unitCircle_eq`,
  `ellipseConformalMap_mem_ellipse_on_unitCircle`, `leftEllipseObstacle`, `rightEllipseObstacle`,
  `isBounded_left_right_ellipseObstacle`, `sep_left_right_ellipse_closure`,
  `disjoint_left_right_ellipse_closure`, `ellipseSourceCurve_mem_interior`,
  `ellipseConformalMap_tenth_notMem_leftEllipseObstacle`,
  `exists_norm_lt_one_lt_norm_ellipseConformalMap`,
  `diskCollocPt`, `diskSourcePt`, `norm_diskCollocPt`, `norm_diskSourcePt`,
  `abs_one_sub_le_norm_diskCollocPt_sub_diskSourcePt`, `norm_diskCollocPt_sub_diskSourcePt_ge`,
  `ellipseCollocPtLeft`, `ellipseCollocPtRight`, `ellipseSourcePtLeft`, `ellipseSourcePtRight`,
  `ellipseSourcePt_nine_tenths_mem`, `dist_ellipseColloc_source_pos`,
  `ellipseSourceFormula_collision_of_two_mul`, `injective_ellipseSourcePt`,
  `injective_ellipseSourcePt_nine_tenths`,
  `gaussianWindow71`, `exteriorDirichletData71`, `maxGridError`,
  `maxGridError_nonneg`, `abs_sub_le_maxGridError`, `maxGridError_comm`,
  `maxGridError_triangle`, `maxGridError_eq_zero_iff`.
* **Subsection 7.2 — Non-convex four-semicircle scatterer, plane wave, and discrete CQ scaling**:
  `semicircleArc1`, `semicircleArc2`, `semicircleArc3`, `semicircleArc4`,
  `fourSemicircleBoundary`, `disjoint_semicircleArcs`, `fourSemicircleCurve`,
  `isClosedCurve_fourSemicircleCurve`, `fourSemicircleDomain`,
  `not_convex_fourSemicircleDomain`, `planeWaveInc`, `contDiff_planeWaveInc`,
  `acousticWaveOp_planeWaveInc`, `satisfiesClassicalWaveEq_planeWaveInc`,
  `discreteCQFreq`, `norm_discreteCQFreq_bdf2_le`, `discreteCQFreq_trapezoidal_nyquist`,
  `discreteCQFreq_trapezoidal_nyquist_scaling`.

## Source correspondence

* `template.tex`:
  * Subsection 7.1 (Eq. (7.1), lines 492–613):
    `unitDisk2D`, `ellipseConformalMap`, `leftEllipseObstacle`, `rightEllipseObstacle`,
    `ellipseSourceCurve_mem_interior`, `diskCollocPt`, `diskSourcePt`,
    `norm_diskCollocPt_sub_diskSourcePt_ge`, `ellipseCollocPtLeft`, `ellipseCollocPtRight`,
    `ellipseSourcePtLeft`, `ellipseSourcePtRight`, `dist_ellipseColloc_source_pos`,
    `gaussianWindow71`, `exteriorDirichletData71`, `maxGridError`.
  * Subsection 7.2 (Eqs. (7.2)–(7.3), lines 615–669):
    `semicircleArc1`, `semicircleArc2`, `semicircleArc3`, `semicircleArc4`,
    `fourSemicircleBoundary`, `disjoint_semicircleArcs`, `fourSemicircleCurve`,
    `isClosedCurve_fourSemicircleCurve`, `fourSemicircleDomain`,
    `not_convex_fourSemicircleDomain`, `planeWaveInc`, `acousticWaveOp_planeWaveInc`,
    `satisfiesClassicalWaveEq_planeWaveInc`, `discreteCQFreq`,
    `norm_discreteCQFreq_bdf2_le`, `discreteCQFreq_trapezoidal_nyquist`,
    `discreteCQFreq_trapezoidal_nyquist_scaling`.

## Formalization Notes

* **Subsection 7.1 (lines 496–502 and 528–530 of `arXiv:2203.00996v1`)**:
  1. The Joukowsky-type conformal map $f(z) = \frac{1}{2} e^{i \pi / 2}(z + \frac{1}{5} z^{-1})$
     has a simple pole at $z = 0$, so the literal sets $\{f(z) \mp 2 : |z| < 1\}$ map small
     punctured radii $0 < |z| < 1$ to the unbounded exterior rather than the bounded elliptical
     obstacles (`ellipseConformalMap_tenth_notMem_leftEllipseObstacle`,
     `exists_norm_lt_one_lt_norm_ellipseConformalMap`). The bounded open elliptical obstacles
     depicted in Figure 1 (`leftEllipseObstacle`, `rightEllipseObstacle`,
     `isBounded_left_right_ellipseObstacle`) are enclosed by $\{f(e^{i \theta}) \mp 2\}$ and
     contain the MFS source curves $\{f(R e^{i \theta}) \mp 2\}$ for $1/\sqrt{5} < R < 1$, in
     particular at $R = 9/10$ (`ellipseSourceCurve_mem_interior`,
     `ellipseSourcePt_nine_tenths_mem`).
  2. In line 529, the source-point index range for $y_j^{\mathcal{E}_1} = f(y_j^{\mathcal{D}}) - 2$
     is printed as $j = 0, \dots, M - 1$ instead of $j = 0, \dots, K - 1$ (matching the $K$ disk
     source points $y_j^{\mathcal{D}}$ in line 519). When $M = 2 K$ and $K > 0$ (as in line 569
     with $M = 4000, K = 2000$), evaluating the formula over `Fin M` collides at $j = 0$ and
     $j = K$ (`ellipseSourceFormula_collision_of_two_mul`), whereas indexing over `Fin K` via
     `ellipseSourcePtLeft` and `ellipseSourcePtRight` is injective for $1/\sqrt{5} < R$ and $R > 0$
     (`injective_ellipseSourcePt`, `injective_ellipseSourcePt_nine_tenths`).
-/

public section

noncomputable section

open InnerProductSpace Laplacian Metric Set
open scoped ContDiff Gradient Real RealInnerProductSpace

namespace Papers.arxiv_2203_00996

/-! ### Subsection 7.1: Exterior Disk and Conformal Two-Ellipse MFS Geometries -/

/-- Open unit disk $\mathcal{D} = \{x \in \mathbb{R}^2 : \|x\| < 1\}$. -/
def unitDisk2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  ball 0 1

/-- Definitional unfolding of `unitDisk2D`. -/
theorem unitDisk2D_def : unitDisk2D = ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by rw [unitDisk2D]

@[simp, grind =]
theorem mem_unitDisk2D_iff {x : EuclideanSpace ℝ (Fin 2)} : x ∈ unitDisk2D ↔ ‖x‖ < 1 := by
  simp [unitDisk2D_def]

/-- Real-linear isometric embedding `ℂ → EuclideanSpace ℝ (Fin 2)` mapping `z` to `(z.re, z.im)`,
inverse to `BoundaryElement.toComplex`. -/
def fromComplex2D (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[z.re, z.im]

/-- Definitional unfolding of `fromComplex2D`. -/
theorem fromComplex2D_def (z : ℂ) : fromComplex2D z = !₂[z.re, z.im] := by rw [fromComplex2D]

@[simp, grind =]
theorem toComplex_fromComplex2D (z : ℂ) :
    BoundaryElement.toComplex (fromComplex2D z) = z := by
  apply Complex.ext <;> simp [fromComplex2D]

@[simp, grind =]
theorem norm_fromComplex2D (z : ℂ) : ‖fromComplex2D z‖ = ‖z‖ := by
  rw [← BoundaryElement.norm_toComplex, toComplex_fromComplex2D]

/-- Norm preservation for differences under `fromComplex2D`. -/
theorem norm_fromComplex2D_sub (z w : ℂ) :
    ‖fromComplex2D z - fromComplex2D w‖ = ‖z - w‖ := by
  rw [← BoundaryElement.norm_toComplex_sub, toComplex_fromComplex2D, toComplex_fromComplex2D]

/-- Joukowsky-type conformal map $f(z) = \frac{1}{2} e^{i \pi / 2}(z + \frac{1}{5} z^{-1})$ mapping
the unit circle onto an ellipse with horizontal semi-axis $2/5$ and vertical semi-axis $3/5$. -/
def ellipseConformalMap (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ) / 2) * (z + (1 / 5 : ℂ) * z⁻¹)

/-- Definitional unfolding of `ellipseConformalMap`. -/
theorem ellipseConformalMap_def (z : ℂ) :
    ellipseConformalMap z =
      (1 / 2 : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ) / 2) * (z + (1 / 5 : ℂ) * z⁻¹) := by
  rw [ellipseConformalMap]

/-- Simplified algebraic form $f(z) = \frac{i}{2}(z + \frac{1}{5} z^{-1})$. -/
theorem ellipseConformalMap_eq (z : ℂ) :
    ellipseConformalMap z = (Complex.I / 2) * (z + (1 / 5 : ℂ) * z⁻¹) := by
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ) / 2) = Complex.I := by
    rw [show Complex.I * (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [ellipseConformalMap_def, hexp]; ring

/-- Polar-circle evaluation $f(R e^{i \theta}) = -\frac{1}{2}(R - \frac{1}{5 R})\sin\theta +
i \frac{1}{2}(R + \frac{1}{5 R})\cos\theta$ for $R \ne 0$. -/
theorem ellipseConformalMap_circle_eq {R : ℝ} (hR : R ≠ 0) (θ : ℝ) :
    ellipseConformalMap ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      ((-((R - 1 / (5 * R)) / 2) * Real.sin θ : ℝ) : ℂ) +
        Complex.I * ((((R + 1 / (5 * R)) / 2) * Real.cos θ : ℝ) : ℂ) := by
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hexp1 : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp2 : (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [← Complex.exp_neg, show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [ellipseConformalMap_eq, mul_inv, hexp2, hexp1]
  push_cast
  field_simp [hRC]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Unit-circle evaluation $f(e^{i \theta}) = -\frac{2}{5}\sin\theta + i \frac{3}{5}\cos\theta$. -/
theorem ellipseConformalMap_unitCircle_eq (θ : ℝ) :
    ellipseConformalMap (Complex.exp (Complex.I * (θ : ℂ))) =
      ((-(2 / 5 : ℝ) * Real.sin θ : ℝ) : ℂ) + Complex.I * (((3 / 5 : ℝ) * Real.cos θ : ℝ) : ℂ) := by
  have h := ellipseConformalMap_circle_eq one_ne_zero θ
  simp only [Complex.ofReal_one, one_mul] at h
  rw [h]; norm_num

/-- Every point on the unit circle maps under `ellipseConformalMap` to the Cartesian ellipse
$(x / (2 / 5))^2 + (y / (3 / 5))^2 = 1$. -/
theorem ellipseConformalMap_mem_ellipse_on_unitCircle (θ : ℝ) :
    ((ellipseConformalMap (Complex.exp (Complex.I * (θ : ℂ)))).re / (2 / 5 : ℝ)) ^ 2 +
      ((ellipseConformalMap (Complex.exp (Complex.I * (θ : ℂ)))).im / (3 / 5 : ℝ)) ^ 2 = 1 := by
  rw [ellipseConformalMap_unitCircle_eq]
  have hre : (((-(2 / 5 : ℝ) * Real.sin θ : ℝ) : ℂ) +
      Complex.I * (((3 / 5 : ℝ) * Real.cos θ : ℝ) : ℂ)).re = -(2 / 5 : ℝ) * Real.sin θ := by
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
  have him : (((-(2 / 5 : ℝ) * Real.sin θ : ℝ) : ℂ) +
      Complex.I * (((3 / 5 : ℝ) * Real.cos θ : ℝ) : ℂ)).im = (3 / 5 : ℝ) * Real.cos θ := by
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
  rw [hre, him]
  linear_combination Real.sin_sq_add_cos_sq θ

/-- Left open elliptical obstacle
$\mathcal{E}_1 = \{x \in \mathbb{R}^2 : ((x_0 + 2)/(2/5))^2 + (x_1/(3/5))^2 < 1\}$. -/
def leftEllipseObstacle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ((x 0 + 2) / (2 / 5 : ℝ)) ^ 2 + (x 1 / (3 / 5 : ℝ)) ^ 2 < 1}

/-- Definitional unfolding of `leftEllipseObstacle`. -/
theorem leftEllipseObstacle_def :
    leftEllipseObstacle =
      {x : EuclideanSpace ℝ (Fin 2) |
        ((x 0 + 2) / (2 / 5 : ℝ)) ^ 2 + (x 1 / (3 / 5 : ℝ)) ^ 2 < 1} := by
  rw [leftEllipseObstacle]

/-- Right open elliptical obstacle
$\mathcal{E}_2 = \{x \in \mathbb{R}^2 : ((x_0 - 2)/(2/5))^2 + (x_1/(3/5))^2 < 1\}$. -/
def rightEllipseObstacle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ((x 0 - 2) / (2 / 5 : ℝ)) ^ 2 + (x 1 / (3 / 5 : ℝ)) ^ 2 < 1}

/-- Definitional unfolding of `rightEllipseObstacle`. -/
theorem rightEllipseObstacle_def :
    rightEllipseObstacle =
      {x : EuclideanSpace ℝ (Fin 2) |
        ((x 0 - 2) / (2 / 5 : ℝ)) ^ 2 + (x 1 / (3 / 5 : ℝ)) ^ 2 < 1} := by
  rw [rightEllipseObstacle]

private lemma mem_closedBall_three_of_shifted_ellipse_le {x : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hs : |s| ≤ 2) (h : ((x 0 + s) / (2 / 5 : ℝ)) ^ 2 + (x 1 / (3 / 5 : ℝ)) ^ 2 ≤ 1) :
    x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by
  rw [mem_closedBall_zero_iff]
  have hx0_sq : ((x 0 + s) / (2 / 5 : ℝ)) ^ 2 ≤ 1 := by linarith [sq_nonneg (x 1 / (3 / 5 : ℝ))]
  have hx1_sq : (x 1 / (3 / 5 : ℝ)) ^ 2 ≤ 1 := by linarith [sq_nonneg ((x 0 + s) / (2 / 5 : ℝ))]
  have hx0_abs : |(x 0 + s) / (2 / 5 : ℝ)| ≤ 1 := by rwa [← sq_le_one_iff_abs_le_one]
  have hx1_abs : |x 1 / (3 / 5 : ℝ)| ≤ 1 := by rwa [← sq_le_one_iff_abs_le_one]
  have hs_b := abs_le.mp hs
  have hx0_b := abs_le.mp hx0_abs
  have hx1_b := abs_le.mp hx1_abs
  refine (sq_le_sq₀ (norm_nonneg x) (by norm_num)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

/-- Both open elliptical obstacles `leftEllipseObstacle` and `rightEllipseObstacle` are bounded
subsets of $\mathbb{R}^2$. -/
theorem isBounded_left_right_ellipseObstacle :
    Bornology.IsBounded leftEllipseObstacle ∧ Bornology.IsBounded rightEllipseObstacle :=
  ⟨(isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 3)).subset fun _ hx ↦
      mem_closedBall_three_of_shifted_ellipse_le (by norm_num) (Set.mem_ofPred.mp hx).le,
    (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 3)).subset fun x hx ↦
      mem_closedBall_three_of_shifted_ellipse_le (s := -2) (by norm_num)
        (by simpa [sub_eq_add_neg] using (Set.mem_ofPred.mp hx).le)⟩

/-- Every point of the closed left ellipse has $x_0 \le -8/5$, while every point of the closed
right ellipse has $8/5 \le y_0$, giving a Euclidean separation $\|x - y\| \ge 16/5 > 0$. -/
theorem sep_left_right_ellipse_closure {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : ((x 0 + 2) / (2 / 5 : ℝ)) ^ 2 + (x 1 / (3 / 5 : ℝ)) ^ 2 ≤ 1)
    (hy : ((y 0 - 2) / (2 / 5 : ℝ)) ^ 2 + (y 1 / (3 / 5 : ℝ)) ^ 2 ≤ 1) :
    (16 / 5 : ℝ) ≤ ‖x - y‖ := by
  have hx0 : x 0 ≤ -8 / 5 := by
    have hsq : ((x 0 + 2) / (2 / 5 : ℝ)) ^ 2 ≤ 1 := by linarith [sq_nonneg (x 1 / (3 / 5 : ℝ))]
    have habs : |(x 0 + 2) / (2 / 5 : ℝ)| ≤ 1 := by rwa [← sq_le_one_iff_abs_le_one]
    linarith [(abs_le.mp habs).2]
  have hy0 : 8 / 5 ≤ y 0 := by
    have hsq : ((y 0 - 2) / (2 / 5 : ℝ)) ^ 2 ≤ 1 := by linarith [sq_nonneg (y 1 / (3 / 5 : ℝ))]
    have habs : |(y 0 - 2) / (2 / 5 : ℝ)| ≤ 1 := by rwa [← sq_le_one_iff_abs_le_one]
    linarith [(abs_le.mp habs).1]
  have hcoord : |(x - y) 0| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hdiff : (16 / 5 : ℝ) ≤ |(x - y) 0| := by
    rw [PiLp.sub_apply]
    exact (by linarith : (16 / 5 : ℝ) ≤ -(x 0 - y 0)).trans (neg_le_abs _)
  exact hdiff.trans hcoord

/-- Topological closures of `leftEllipseObstacle` and `rightEllipseObstacle` are disjoint. -/
theorem disjoint_left_right_ellipse_closure :
    Disjoint (closure leftEllipseObstacle) (closure rightEllipseObstacle) := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  have hL : closure leftEllipseObstacle ⊆
      {x : EuclideanSpace ℝ (Fin 2) |
        ((x 0 + 2) / (2 / 5 : ℝ)) ^ 2 + (x 1 / (3 / 5 : ℝ)) ^ 2 ≤ 1} :=
    closure_minimal (fun _ hx ↦ Set.mem_ofPred.mpr (Set.mem_ofPred.mp hx).le)
      (isClosed_le (by fun_prop) continuous_const)
  have hR : closure rightEllipseObstacle ⊆
      {x : EuclideanSpace ℝ (Fin 2) |
        ((x 0 - 2) / (2 / 5 : ℝ)) ^ 2 + (x 1 / (3 / 5 : ℝ)) ^ 2 ≤ 1} :=
    closure_minimal (fun _ hx ↦ Set.mem_ofPred.mpr (Set.mem_ofPred.mp hx).le)
      (isClosed_le (by fun_prop) continuous_const)
  refine disjoint_left.mpr fun x hxL hxR ↦ ?_
  have hsep := sep_left_right_ellipse_closure (Set.mem_ofPred.mp (hL hxL))
    (Set.mem_ofPred.mp (hR hxR))
  rw [sub_self, norm_zero] at hsep
  linarith

/-- For $1 / 5 < R^2$ and $0 < R < 1$ (including $R = 9/10$), the shifted Joukowsky source points
$f(R e^{i \theta}) \mp 2$ lie strictly inside `leftEllipseObstacle` and `rightEllipseObstacle`. -/
theorem ellipseSourceCurve_mem_interior {R : ℝ} (hR_lo : 1 / 5 < R ^ 2) (hR_pos : 0 < R)
    (hR_hi : R < 1) (θ : ℝ) :
    fromComplex2D (ellipseConformalMap ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - 2) ∈
      leftEllipseObstacle ∧
    fromComplex2D (ellipseConformalMap ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) + 2) ∈
      rightEllipseObstacle := by
  have ha_pos : 0 < (R - 1 / (5 * R)) / 2 := by
    have h1 : 1 / (5 * R) < R := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have ha_lt : (R - 1 / (5 * R)) / 2 < 2 / 5 := by
    have h2 : R - 1 / (5 * R) < 4 / 5 := by
      rw [← sub_neg]
      have heq : R - 1 / (5 * R) - 4 / 5 = ((5 * R + 1) * (R - 1)) / (5 * R) := by
        field_simp [hR_pos.ne']; ring
      rw [heq]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith))
        (by positivity)
    linarith
  have hb_pos : 0 < (R + 1 / (5 * R)) / 2 := by positivity
  have hb_lt : (R + 1 / (5 * R)) / 2 < 3 / 5 := by
    have heq : R + 1 / (5 * R) - 6 / 5 = ((5 * R - 1) * (R - 1)) / (5 * R) := by
      field_simp [hR_pos.ne']; ring
    have hneg : R + 1 / (5 * R) - 6 / 5 < 0 := by
      rw [heq]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by nlinarith) (by linarith))
        (by positivity)
    linarith
  have hqa : (((R - 1 / (5 * R)) / 2) / (2 / 5 : ℝ)) ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_of_pos (by positivity)]
    exact (div_lt_one (by norm_num)).mpr ha_lt
  have hqb : (((R + 1 / (5 * R)) / 2) / (3 / 5 : ℝ)) ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_of_pos (by positivity)]
    exact (div_lt_one (by norm_num)).mpr hb_lt
  have hquad : (-((R - 1 / (5 * R)) / 2) * Real.sin θ / (2 / 5 : ℝ)) ^ 2 +
      (((R + 1 / (5 * R)) / 2) * Real.cos θ / (3 / 5 : ℝ)) ^ 2 < 1 := by
    have hrewrite : (-((R - 1 / (5 * R)) / 2) * Real.sin θ / (2 / 5 : ℝ)) ^ 2 +
        (((R + 1 / (5 * R)) / 2) * Real.cos θ / (3 / 5 : ℝ)) ^ 2 =
        (((R - 1 / (5 * R)) / 2) / (2 / 5 : ℝ)) ^ 2 * Real.sin θ ^ 2 +
          (((R + 1 / (5 * R)) / 2) / (3 / 5 : ℝ)) ^ 2 * Real.cos θ ^ 2 := by ring
    rw [hrewrite]
    have hs : (((R - 1 / (5 * R)) / 2) / (2 / 5 : ℝ)) ^ 2 * Real.sin θ ^ 2 ≤ Real.sin θ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hqa.le
    by_cases hcos0 : Real.cos θ = 0
    · have hcos_sq : Real.cos θ ^ 2 = 0 := by rw [hcos0]; norm_num
      have hsin1 : Real.sin θ ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [hcos_sq, hsin1, mul_zero, add_zero, mul_one]; exact hqa
    · have hc_strict :
          (((R + 1 / (5 * R)) / 2) / (3 / 5 : ℝ)) ^ 2 * Real.cos θ ^ 2 < Real.cos θ ^ 2 :=
        (mul_lt_mul_of_pos_right hqb (sq_pos_of_ne_zero hcos0)).trans_eq (one_mul _)
      linarith [Real.sin_sq_add_cos_sq θ]
  have hval := ellipseConformalMap_circle_eq hR_pos.ne' θ
  have hre : (ellipseConformalMap ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re =
      -((R - 1 / (5 * R)) / 2) * Real.sin θ := by
    rw [hval]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
  have him : (ellipseConformalMap ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im =
      ((R + 1 / (5 * R)) / 2) * Real.cos θ := by
    rw [hval]
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
  refine ⟨?_, ?_⟩
  · change (((fromComplex2D _ 0 + 2) / (2 / 5 : ℝ)) ^ 2 +
        (fromComplex2D _ 1 / (3 / 5 : ℝ)) ^ 2 < 1)
    simp only [fromComplex2D, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sub_re,
      Complex.sub_im]
    simpa [hre, him] using hquad
  · change (((fromComplex2D _ 0 - 2) / (2 / 5 : ℝ)) ^ 2 +
        (fromComplex2D _ 1 / (3 / 5 : ℝ)) ^ 2 < 1)
    simp only [fromComplex2D, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
      Complex.add_im]
    simpa [hre, him] using hquad

/-- Explicit exterior witness at $z = 1/10 \in \{z \in \mathbb{C} : 0 < |z| < 1\}$: the image
$f(1/10) - 2 = (-2, 21/20)$ lies outside `leftEllipseObstacle` (since $(21/20)/(3/5) = 7/4 > 1$). -/
theorem ellipseConformalMap_tenth_notMem_leftEllipseObstacle :
    ‖(1 / 10 : ℂ)‖ < 1 ∧ (1 / 10 : ℂ) ≠ 0 ∧
      fromComplex2D (ellipseConformalMap (1 / 10 : ℂ) - 2) ∉ leftEllipseObstacle := by
  refine ⟨by norm_num, by norm_num, fun hmem ↦ ?_⟩
  have hval : ellipseConformalMap (1 / 10 : ℂ) - 2 = -2 + (21 / 20 : ℂ) * Complex.I := by
    rw [ellipseConformalMap_eq]; norm_num; ring
  change (((fromComplex2D _ 0 + 2) / (2 / 5 : ℝ)) ^ 2 +
    (fromComplex2D _ 1 / (3 / 5 : ℝ)) ^ 2 < 1) at hmem
  rw [hval] at hmem
  simp only [fromComplex2D, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im] at hmem
  norm_num at hmem

/-- Unboundedness of the literal sets $\{f(z) \mp 2 : 0 < |z| < 1\}$ near the pole at $z = 0$: for
every real bound $B$, there exists $z \in \mathbb{C}$ with $z \ne 0$ and $\|z\| < 1$ such that both
$\|f(z) - 2\|$ and $\|f(z) + 2\|$ strictly exceed $B$. -/
theorem exists_norm_lt_one_lt_norm_ellipseConformalMap (B : ℝ) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ < 1 ∧
      B < ‖fromComplex2D (ellipseConformalMap z - 2)‖ ∧
      B < ‖fromComplex2D (ellipseConformalMap z + 2)‖ := by
  let M : ℝ := max B 1 + 1
  have hM_ge : 2 ≤ M := by dsimp [M]; linarith [le_max_right B 1]
  have hM_gt : B < M := by dsimp [M]; linarith [le_max_left B 1]
  let r : ℝ := 1 / (10 * M)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt : r < 1 := by dsimp [r]; rw [div_lt_one (by positivity)]; linarith
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hval : ellipseConformalMap (r : ℂ) = (((r + 1 / (5 * r)) / 2 : ℝ) : ℂ) * Complex.I := by
    rw [ellipseConformalMap_eq]
    push_cast
    field_simp [hrC]
  have hgt : B < (r + 1 / (5 * r)) / 2 := by
    have hinv : 1 / (10 * r) = M := by dsimp [r]; field_simp [(by positivity : M ≠ 0)]
    have heq : (r + 1 / (5 * r)) / 2 = r / 2 + 1 / (10 * r) := by ring
    rw [heq, hinv]; linarith
  refine ⟨(r : ℂ), hrC, ?_, ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt
  · rw [norm_fromComplex2D]
    have him : (ellipseConformalMap (r : ℂ) - 2).im = (r + 1 / (5 * r)) / 2 := by rw [hval]; simp
    calc B < (r + 1 / (5 * r)) / 2 := hgt
      _ = (ellipseConformalMap (r : ℂ) - 2).im := him.symm
      _ ≤ |(ellipseConformalMap (r : ℂ) - 2).im| := le_abs_self _
      _ ≤ ‖ellipseConformalMap (r : ℂ) - 2‖ := Complex.abs_im_le_norm _
  · rw [norm_fromComplex2D]
    have him : (ellipseConformalMap (r : ℂ) + 2).im = (r + 1 / (5 * r)) / 2 := by rw [hval]; simp
    calc B < (r + 1 / (5 * r)) / 2 := hgt
      _ = (ellipseConformalMap (r : ℂ) + 2).im := him.symm
      _ ≤ |(ellipseConformalMap (r : ℂ) + 2).im| := le_abs_self _
      _ ≤ ‖ellipseConformalMap (r : ℂ) + 2‖ := Complex.abs_im_le_norm _

/-- Circular MFS collocation point $x_m^{\mathcal{D}} = (\cos(2\pi m/M), \sin(2\pi m/M))$ on the
unit circle $\partial \mathcal{D}$. -/
def diskCollocPt (M : ℕ) (m : Fin M) : EuclideanSpace ℝ (Fin 2) :=
  fromComplex2D (Complex.exp (Complex.I * (((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ)) : ℂ)))

/-- Definitional unfolding of `diskCollocPt`. -/
theorem diskCollocPt_def (M : ℕ) (m : Fin M) :
    diskCollocPt M m =
      fromComplex2D (Complex.exp (Complex.I * (((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ)) : ℂ))) := by
  rw [diskCollocPt]

@[simp]
theorem norm_diskCollocPt (M : ℕ) (m : Fin M) : ‖diskCollocPt M m‖ = 1 := by
  rw [diskCollocPt_def, norm_fromComplex2D, mul_comm Complex.I]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Circular MFS source point $y_j^{\mathcal{D}} = R (\cos(2\pi j/K), \sin(2\pi j/K))$ at radius
$R$. -/
def diskSourcePt (R : ℝ) (K : ℕ) (j : Fin K) : EuclideanSpace ℝ (Fin 2) :=
  fromComplex2D
    ((R : ℂ) * Complex.exp (Complex.I * (((2 * Real.pi * (j : ℝ) / (K : ℝ) : ℝ)) : ℂ)))

/-- Definitional unfolding of `diskSourcePt`. -/
theorem diskSourcePt_def (R : ℝ) (K : ℕ) (j : Fin K) :
    diskSourcePt R K j =
      fromComplex2D
        ((R : ℂ) * Complex.exp (Complex.I * (((2 * Real.pi * (j : ℝ) / (K : ℝ) : ℝ)) : ℂ))) := by
  rw [diskSourcePt]

@[simp]
theorem norm_diskSourcePt (R : ℝ) (K : ℕ) (j : Fin K) : ‖diskSourcePt R K j‖ = |R| := by
  rw [diskSourcePt_def, norm_fromComplex2D, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Uniform radial separation $|1 - |R|| \le \|x_m^{\mathcal{D}} - y_j^{\mathcal{D}}\|$ between unit
circle collocation points and radius-$R$ source points. -/
theorem abs_one_sub_le_norm_diskCollocPt_sub_diskSourcePt (R : ℝ) {M K : ℕ}
    (m : Fin M) (j : Fin K) :
    |1 - (|R|)| ≤ ‖diskCollocPt M m - diskSourcePt R K j‖ := by
  rw [← norm_diskCollocPt M m, ← norm_diskSourcePt R K j]
  exact abs_norm_sub_norm_le _ _

/-- Uniform separation $\|x_m^{\mathcal{D}} - y_j^{\mathcal{D}}\| \ge 1 - R$ for $0 \le R$. -/
theorem norm_diskCollocPt_sub_diskSourcePt_ge {R : ℝ} (hR0 : 0 ≤ R) {M K : ℕ}
    (m : Fin M) (j : Fin K) :
    1 - R ≤ ‖diskCollocPt M m - diskSourcePt R K j‖ := by
  have h := abs_one_sub_le_norm_diskCollocPt_sub_diskSourcePt R m j
  rw [abs_of_nonneg hR0] at h
  exact (le_abs_self (1 - R)).trans h

/-- Collocation points $x_m^{\mathcal{E}_1} = f(x_m^{\mathcal{D}}) - 2$ on the left ellipse
boundary $\partial \mathcal{E}_1$. -/
def ellipseCollocPtLeft (M : ℕ) (m : Fin M) : EuclideanSpace ℝ (Fin 2) :=
  fromComplex2D (ellipseConformalMap (BoundaryElement.toComplex (diskCollocPt M m)) - 2)

/-- Definitional unfolding of `ellipseCollocPtLeft`. -/
theorem ellipseCollocPtLeft_def (M : ℕ) (m : Fin M) :
    ellipseCollocPtLeft M m =
      fromComplex2D (ellipseConformalMap (BoundaryElement.toComplex (diskCollocPt M m)) - 2) := by
  rw [ellipseCollocPtLeft]

/-- Collocation points $x_m^{\mathcal{E}_2} = f(x_m^{\mathcal{D}}) + 2$ on the right ellipse
boundary $\partial \mathcal{E}_2$. -/
def ellipseCollocPtRight (M : ℕ) (m : Fin M) : EuclideanSpace ℝ (Fin 2) :=
  fromComplex2D (ellipseConformalMap (BoundaryElement.toComplex (diskCollocPt M m)) + 2)

/-- Definitional unfolding of `ellipseCollocPtRight`. -/
theorem ellipseCollocPtRight_def (M : ℕ) (m : Fin M) :
    ellipseCollocPtRight M m =
      fromComplex2D (ellipseConformalMap (BoundaryElement.toComplex (diskCollocPt M m)) + 2) := by
  rw [ellipseCollocPtRight]

/-- MFS source points $y_j^{\mathcal{E}_1} = f(y_j^{\mathcal{D}}) - 2$ on the left ellipse
indexed over `j : Fin K`. -/
def ellipseSourcePtLeft (R : ℝ) (K : ℕ) (j : Fin K) : EuclideanSpace ℝ (Fin 2) :=
  fromComplex2D (ellipseConformalMap (BoundaryElement.toComplex (diskSourcePt R K j)) - 2)

/-- Definitional unfolding of `ellipseSourcePtLeft`. -/
theorem ellipseSourcePtLeft_def (R : ℝ) (K : ℕ) (j : Fin K) :
    ellipseSourcePtLeft R K j =
      fromComplex2D (ellipseConformalMap (BoundaryElement.toComplex (diskSourcePt R K j)) - 2) := by
  rw [ellipseSourcePtLeft]

/-- MFS source points $y_j^{\mathcal{E}_2} = f(y_j^{\mathcal{D}}) + 2$ on the right ellipse
indexed over `j : Fin K`. -/
def ellipseSourcePtRight (R : ℝ) (K : ℕ) (j : Fin K) : EuclideanSpace ℝ (Fin 2) :=
  fromComplex2D (ellipseConformalMap (BoundaryElement.toComplex (diskSourcePt R K j)) + 2)

/-- Definitional unfolding of `ellipseSourcePtRight`. -/
theorem ellipseSourcePtRight_def (R : ℝ) (K : ℕ) (j : Fin K) :
    ellipseSourcePtRight R K j =
      fromComplex2D (ellipseConformalMap (BoundaryElement.toComplex (diskSourcePt R K j)) + 2) := by
  rw [ellipseSourcePtRight]

/-- At the benchmark radius $R = 9/10$, every MFS source point `ellipseSourcePtLeft (9 / 10) K j`
lies strictly inside `leftEllipseObstacle` and `ellipseSourcePtRight (9 / 10) K j` lies strictly
inside `rightEllipseObstacle`. -/
theorem ellipseSourcePt_nine_tenths_mem {K : ℕ} (j : Fin K) :
    ellipseSourcePtLeft (9 / 10) K j ∈ leftEllipseObstacle ∧
      ellipseSourcePtRight (9 / 10) K j ∈ rightEllipseObstacle := by
  have h := ellipseSourceCurve_mem_interior (R := 9 / 10) (by norm_num) (by norm_num) (by norm_num)
    (2 * Real.pi * (j : ℝ) / (K : ℝ))
  simpa [ellipseSourcePtLeft_def, ellipseSourcePtRight_def, diskSourcePt_def] using h

/-- Strict positive separation between every collocation point on $\partial \mathcal{E}_1 \cup
\partial \mathcal{E}_2$ and every MFS source point for $1/5 < R^2$ and $0 < R < 1$ (in particular
at $R = 9/10$). -/
theorem dist_ellipseColloc_source_pos {R : ℝ} (hR_lo : 1 / 5 < R ^ 2) (hR_pos : 0 < R)
    (hR_hi : R < 1) {M K : ℕ} (m : Fin M) (j : Fin K) :
    0 < ‖ellipseCollocPtLeft M m - ellipseSourcePtLeft R K j‖ ∧
    0 < ‖ellipseCollocPtLeft M m - ellipseSourcePtRight R K j‖ ∧
    0 < ‖ellipseCollocPtRight M m - ellipseSourcePtLeft R K j‖ ∧
    0 < ‖ellipseCollocPtRight M m - ellipseSourcePtRight R K j‖ := by
  let θm : ℝ := 2 * Real.pi * (m : ℝ) / (M : ℝ)
  let θj : ℝ := 2 * Real.pi * (j : ℝ) / (K : ℝ)
  have hcm : BoundaryElement.toComplex (diskCollocPt M m) =
      Complex.exp (Complex.I * (θm : ℂ)) := by simp [diskCollocPt_def, θm]
  have hsj : BoundaryElement.toComplex (diskSourcePt R K j) =
      (R : ℂ) * Complex.exp (Complex.I * (θj : ℂ)) := by simp [diskSourcePt_def, θj]
  have hbdL : ((ellipseCollocPtLeft M m 0 + 2) / (2 / 5 : ℝ)) ^ 2 +
      (ellipseCollocPtLeft M m 1 / (3 / 5 : ℝ)) ^ 2 = 1 := by
    simp only [ellipseCollocPtLeft_def, hcm, fromComplex2D, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.sub_re, Complex.sub_im]
    simpa using ellipseConformalMap_mem_ellipse_on_unitCircle θm
  have hbdR : ((ellipseCollocPtRight M m 0 - 2) / (2 / 5 : ℝ)) ^ 2 +
      (ellipseCollocPtRight M m 1 / (3 / 5 : ℝ)) ^ 2 = 1 := by
    simp only [ellipseCollocPtRight_def, hcm, fromComplex2D, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.add_re, Complex.add_im]
    simpa using ellipseConformalMap_mem_ellipse_on_unitCircle θm
  obtain ⟨hinL, hinR⟩ := ellipseSourceCurve_mem_interior hR_lo hR_pos hR_hi θj
  have hsrcL : ellipseSourcePtLeft R K j ∈ leftEllipseObstacle := by
    simpa [ellipseSourcePtLeft_def, hsj] using hinL
  have hsrcR : ellipseSourcePtRight R K j ∈ rightEllipseObstacle := by
    simpa [ellipseSourcePtRight_def, hsj] using hinR
  refine ⟨norm_sub_pos_iff.mpr fun heq ↦ ?_, ?_, ?_, norm_sub_pos_iff.mpr fun heq ↦ ?_⟩
  · rw [heq] at hbdL; exact hsrcL.ne hbdL
  · exact (by norm_num : (0 : ℝ) < 16 / 5).trans_le
      (sep_left_right_ellipse_closure hbdL.le hsrcR.le)
  · rw [norm_sub_rev]
    exact (by norm_num : (0 : ℝ) < 16 / 5).trans_le
      (sep_left_right_ellipse_closure hsrcL.le hbdR.le)
  · rw [heq] at hbdR; exact hsrcR.ne hbdR

/-- When $M = 2 K$ and $K > 0$, evaluating the $K$-periodic source formula
$f(R e^{2\pi i j / K}) - 2$ over `j : Fin M` collides at the distinct indices $j = 0$ and $j = K$,
so the `Fin M`-indexed map fails to be injective. -/
theorem ellipseSourceFormula_collision_of_two_mul (R : ℝ) {M K : ℕ} (hM : M = 2 * K)
    (hK : 0 < K) :
    let srcM : Fin M → EuclideanSpace ℝ (Fin 2) := fun j ↦
      fromComplex2D (ellipseConformalMap
        ((R : ℂ) * Complex.exp (Complex.I * (((2 * Real.pi * (j : ℝ) / (K : ℝ) : ℝ)) : ℂ))) - 2)
    let j₀ : Fin M := ⟨0, by omega⟩
    let jK : Fin M := ⟨K, by omega⟩
    j₀ ≠ jK ∧ srcM j₀ = srcM jK ∧ ¬ Function.Injective srcM := by
  intro srcM j₀ jK
  have hj_ne : j₀ ≠ jK := fun h ↦ by have := congrArg Fin.val h; dsimp [j₀, jK] at this; omega
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have heq : srcM j₀ = srcM jK := by
    dsimp [srcM, j₀, jK]
    have hexp0 : Complex.exp (Complex.I * (((2 * Real.pi * ((0 : ℕ) : ℝ) / (K : ℝ) : ℝ)) : ℂ)) =
        1 := by simp
    have hexpK : Complex.exp (Complex.I * (((2 * Real.pi * (K : ℝ) / (K : ℝ) : ℝ)) : ℂ)) = 1 := by
      rw [mul_div_cancel_right₀ (2 * Real.pi) hK_ne,
        show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * Complex.I by
          push_cast; ring]
      exact Complex.exp_two_pi_mul_I
    rw [hexp0, hexpK]
  exact ⟨hj_ne, heq, fun hinj ↦ hj_ne (hinj heq)⟩

private lemma eq_of_sin_eq_of_cos_eq_Ico_two_pi {θ₁ θ₂ : ℝ}
    (hθ₁ : 0 ≤ θ₁ ∧ θ₁ < 2 * Real.pi) (hθ₂ : 0 ≤ θ₂ ∧ θ₂ < 2 * Real.pi)
    (hsin : Real.sin θ₁ = Real.sin θ₂) (hcos : Real.cos θ₁ = Real.cos θ₂) :
    θ₁ = θ₂ := by
  set φ : ℝ := (θ₁ - θ₂) / 2
  have hcos_sub : Real.cos (2 * φ) = 1 := by
    rw [show 2 * φ = θ₁ - θ₂ by dsimp [φ]; ring, Real.cos_sub, hcos, hsin]
    linear_combination Real.cos_sq_add_sin_sq θ₂
  have hsin_half_sq : Real.sin φ ^ 2 = 0 := by
    rw [Real.cos_two_mul] at hcos_sub
    linarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (Real.sin φ)]
  have hsin_half : Real.sin φ = 0 := sq_eq_zero_iff.mp hsin_half_sq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs_pos := Real.sin_pos_of_pos_of_lt_pi (by dsimp [φ]; linarith : 0 < -φ)
      (by dsimp [φ]; linarith [hθ₁.1, hθ₂.2] : -φ < Real.pi)
    rw [Real.sin_neg, hsin_half, neg_zero] at hs_pos
    exact lt_irrefl 0 hs_pos
  · have hs_pos := Real.sin_pos_of_pos_of_lt_pi (by dsimp [φ]; linarith : 0 < φ)
      (by dsimp [φ]; linarith [hθ₂.1, hθ₁.2] : φ < Real.pi)
    linarith

/-- Indexing the ellipse MFS source points over `Fin K` (`ellipseSourcePtLeft R K` and
`ellipseSourcePtRight R K`) is injective whenever $1/5 < R^2$ and $0 < R$. -/
theorem injective_ellipseSourcePt {R : ℝ} (hR_lo : 1 / 5 < R ^ 2) (hR_pos : 0 < R) (K : ℕ) :
    Function.Injective (ellipseSourcePtLeft R K) ∧
      Function.Injective (ellipseSourcePtRight R K) := by
  have ha_ne : (R - 1 / (5 * R)) / 2 ≠ 0 := by
    have h1 : 1 / (5 * R) < R := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have hb_ne : (R + 1 / (5 * R)) / 2 ≠ 0 := by positivity
  have hcoords : ∀ j : Fin K,
      let θ := 2 * Real.pi * (j : ℝ) / (K : ℝ)
      (ellipseConformalMap (BoundaryElement.toComplex (diskSourcePt R K j))).re =
        -((R - 1 / (5 * R)) / 2) * Real.sin θ ∧
      (ellipseConformalMap (BoundaryElement.toComplex (diskSourcePt R K j))).im =
        ((R + 1 / (5 * R)) / 2) * Real.cos θ := fun j ↦ by
    intro θ
    have hsj : BoundaryElement.toComplex (diskSourcePt R K j) =
        (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by simp [diskSourcePt_def, θ]
    rw [hsj, ellipseConformalMap_circle_eq hR_pos.ne' θ]
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
    · simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, one_mul, zero_add]
  have hinj_core : ∀ j₁ j₂ : Fin K,
      Real.sin (2 * Real.pi * (j₁ : ℝ) / (K : ℝ)) = Real.sin (2 * Real.pi * (j₂ : ℝ) / (K : ℝ)) →
      Real.cos (2 * Real.pi * (j₁ : ℝ) / (K : ℝ)) = Real.cos (2 * Real.pi * (j₂ : ℝ) / (K : ℝ)) →
      j₁ = j₂ := fun j₁ j₂ hsin hcos ↦ by
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr j₁.pos
    have hrange : ∀ j : Fin K,
        0 ≤ 2 * Real.pi * (j : ℝ) / (K : ℝ) ∧ 2 * Real.pi * (j : ℝ) / (K : ℝ) < 2 * Real.pi :=
      fun j ↦ ⟨by positivity, (div_lt_iff₀ hK_pos).mpr
        (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr j.isLt) Real.two_pi_pos)⟩
    have hθ := eq_of_sin_eq_of_cos_eq_Ico_two_pi (hrange j₁) (hrange j₂) hsin hcos
    have hmul : 2 * Real.pi * (j₁ : ℝ) = 2 * Real.pi * (j₂ : ℝ) := by
      simpa [div_mul_cancel₀ _ hK_pos.ne'] using congrArg (· * (K : ℝ)) hθ
    exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ Real.two_pi_pos.ne' hmul))
  have hre2 : ((2 : ℂ)).re = 2 ∧ ((2 : ℂ)).im = 0 := by constructor <;> norm_num
  refine ⟨fun j₁ j₂ h ↦ ?_, fun j₁ j₂ h ↦ ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [ellipseSourcePtLeft_def, fromComplex2D, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.sub_re, Complex.sub_im, hre2.1, hre2.2, sub_zero] at h0 h1
    rw [(hcoords j₁).1, (hcoords j₂).1] at h0
    rw [(hcoords j₁).2, (hcoords j₂).2] at h1
    exact hinj_core j₁ j₂ (mul_left_cancel₀ (neg_ne_zero.mpr ha_ne) (by linarith))
      (mul_left_cancel₀ hb_ne h1)
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp only [ellipseSourcePtRight_def, fromComplex2D, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.add_re, Complex.add_im, hre2.1, hre2.2, add_zero] at h0 h1
    rw [(hcoords j₁).1, (hcoords j₂).1] at h0
    rw [(hcoords j₁).2, (hcoords j₂).2] at h1
    exact hinj_core j₁ j₂ (mul_left_cancel₀ (neg_ne_zero.mpr ha_ne) (by linarith))
      (mul_left_cancel₀ hb_ne h1)

/-- Injectivity of `ellipseSourcePtLeft (9 / 10) K` and `ellipseSourcePtRight (9 / 10) K` at the
benchmark source radius $R = 9/10$. -/
theorem injective_ellipseSourcePt_nine_tenths (K : ℕ) :
    Function.Injective (ellipseSourcePtLeft (9 / 10) K) ∧
      Function.Injective (ellipseSourcePtRight (9 / 10) K) :=
  injective_ellipseSourcePt (by norm_num) (by norm_num) K

/-- Gaussian temporal envelope $g(t) = e^{-(t / (7/10))^2}$. -/
def gaussianWindow71 (t : ℝ) : ℝ :=
  Real.exp (-(t / (7 / 10 : ℝ)) ^ 2)

/-- Definitional unfolding of `gaussianWindow71`. -/
theorem gaussianWindow71_def (t : ℝ) :
    gaussianWindow71 t = Real.exp (-(t / (7 / 10 : ℝ)) ^ 2) := by rw [gaussianWindow71]

/-- Exterior Dirichlet boundary datum
$g(x, t) = \sin(\omega (t - x \cdot \alpha)) \, g_0(t - 4 - x \cdot \alpha)$ with downward
propagation vector $\alpha = (0, -1)^T$. -/
def exteriorDirichletData71 (w : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  let α : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
  Real.sin (w * (t - ⟪x, α⟫_ℝ)) * gaussianWindow71 (t - 4 - ⟪x, α⟫_ℝ)

/-- Definitional unfolding of `exteriorDirichletData71`. -/
theorem exteriorDirichletData71_def (w : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    exteriorDirichletData71 w x t =
      Real.sin (w * (t - ⟪x, (!₂[0, -1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ)) *
        gaussianWindow71 (t - 4 - ⟪x, (!₂[0, -1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ) := by
  rw [exteriorDirichletData71]

/-- Maximum space-time grid error $\max_{n, \ell} |u(X_{\ell}, t_n) - v(X_{\ell}, t_n)|$, taking
value `0` on empty grids via `NNReal` supremum. -/
def maxGridError {nPts nSteps : ℕ} (X : Fin nPts → EuclideanSpace ℝ (Fin 2))
    (tGrid : Fin nSteps → ℝ) (u v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : ℝ :=
  NNReal.toReal ((Finset.univ : Finset (Fin nPts × Fin nSteps)).sup
    fun p ↦ ‖u (X p.1) (tGrid p.2) - v (X p.1) (tGrid p.2)‖₊)

/-- Definitional unfolding of `maxGridError`. -/
theorem maxGridError_def {nPts nSteps : ℕ} (X : Fin nPts → EuclideanSpace ℝ (Fin 2))
    (tGrid : Fin nSteps → ℝ) (u v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    maxGridError X tGrid u v =
      NNReal.toReal ((Finset.univ : Finset (Fin nPts × Fin nSteps)).sup
        fun p ↦ ‖u (X p.1) (tGrid p.2) - v (X p.1) (tGrid p.2)‖₊) := by rw [maxGridError]

/-- Nonnegativity of `maxGridError`. -/
theorem maxGridError_nonneg {nPts nSteps : ℕ} (X : Fin nPts → EuclideanSpace ℝ (Fin 2))
    (tGrid : Fin nSteps → ℝ) (u v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    0 ≤ maxGridError X tGrid u v := by
  rw [maxGridError_def]; exact NNReal.coe_nonneg _

/-- Pointwise domination `|u(X_j, t_n) - v(X_j, t_n)| ≤ maxGridError X tGrid u v`. -/
theorem abs_sub_le_maxGridError {nPts nSteps : ℕ} (X : Fin nPts → EuclideanSpace ℝ (Fin 2))
    (tGrid : Fin nSteps → ℝ) (u v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (j : Fin nPts) (n : Fin nSteps) :
    |u (X j) (tGrid n) - v (X j) (tGrid n)| ≤ maxGridError X tGrid u v := by
  rw [maxGridError_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun p : Fin nPts × Fin nSteps ↦ ‖u (X p.1) (tGrid p.2) - v (X p.1) (tGrid p.2)‖₊)
    (Finset.mem_univ (j, n)))

/-- Symmetry `maxGridError X tGrid u v = maxGridError X tGrid v u`. -/
theorem maxGridError_comm {nPts nSteps : ℕ} (X : Fin nPts → EuclideanSpace ℝ (Fin 2))
    (tGrid : Fin nSteps → ℝ) (u v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    maxGridError X tGrid u v = maxGridError X tGrid v u := by
  rw [maxGridError_def, maxGridError_def]
  congr 1
  refine Finset.sup_congr rfl fun p _ ↦ ?_
  ext
  simp only [coe_nnNorm, Real.norm_eq_abs]
  exact abs_sub_comm _ _

/-- Triangle inequality for `maxGridError`. -/
theorem maxGridError_triangle {nPts nSteps : ℕ} (X : Fin nPts → EuclideanSpace ℝ (Fin 2))
    (tGrid : Fin nSteps → ℝ) (u v w : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    maxGridError X tGrid u w ≤ maxGridError X tGrid u v + maxGridError X tGrid v w := by
  rw [maxGridError_def, maxGridError_def, maxGridError_def, ← NNReal.coe_add]
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun p _ ↦ ?_)
  have htri : ‖u (X p.1) (tGrid p.2) - w (X p.1) (tGrid p.2)‖₊ ≤
      ‖u (X p.1) (tGrid p.2) - v (X p.1) (tGrid p.2)‖₊ +
        ‖v (X p.1) (tGrid p.2) - w (X p.1) (tGrid p.2)‖₊ :=
    Subtype.coe_le_coe.mp (abs_sub_le (u (X p.1) (tGrid p.2)) (v (X p.1) (tGrid p.2))
      (w (X p.1) (tGrid p.2)))
  exact htri.trans (add_le_add
    (Finset.le_sup (f := fun q : Fin nPts × Fin nSteps ↦
      ‖u (X q.1) (tGrid q.2) - v (X q.1) (tGrid q.2)‖₊) (Finset.mem_univ p))
    (Finset.le_sup (f := fun q : Fin nPts × Fin nSteps ↦
      ‖v (X q.1) (tGrid q.2) - w (X q.1) (tGrid q.2)‖₊) (Finset.mem_univ p)))

/-- Exact vanishing characterization: `maxGridError X tGrid u v = 0` iff `u` and `v` agree at every
grid point `(X j, tGrid n)`. -/
theorem maxGridError_eq_zero_iff {nPts nSteps : ℕ} (X : Fin nPts → EuclideanSpace ℝ (Fin 2))
    (tGrid : Fin nSteps → ℝ) (u v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    maxGridError X tGrid u v = 0 ↔ ∀ j n, u (X j) (tGrid n) = v (X j) (tGrid n) := by
  rw [maxGridError_def, NNReal.coe_eq_zero, ← bot_eq_zero, Finset.sup_eq_bot_iff]
  simp [Prod.forall, sub_eq_zero]

/-! ### Subsection 7.2: Non-Convex Four-Semicircle Scatterer, Plane Wave, and CQ Scaling -/

/-- Right outer semicircle $\Gamma_1 = \{e^{i \theta} : -\pi/2 \le \theta < \pi/2\}$. -/
def semicircleArc1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ θ ∈ Ico (-Real.pi / 2) (Real.pi / 2),
    x = fromComplex2D (Complex.exp (Complex.I * (θ : ℂ)))}

/-- Top connecting semicircle
$\Gamma_2 = \{\frac{1}{4} e^{i \theta} + \frac{3}{4} i : \pi/2 \le \theta < 3\pi/2\}$. -/
def semicircleArc2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ θ ∈ Ico (Real.pi / 2) (3 * Real.pi / 2),
    x = fromComplex2D ((1 / 4 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + (3 / 4 : ℂ) * Complex.I)}

/-- Right inner semicircle
$\Gamma_3 = \{\frac{1}{2} e^{-i \theta} : -\pi/2 \le \theta < \pi/2\}$. -/
def semicircleArc3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ θ ∈ Ico (-Real.pi / 2) (Real.pi / 2),
    x = fromComplex2D ((1 / 2 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))}

/-- Bottom connecting semicircle
$\Gamma_4 = \{\frac{1}{4} e^{i \theta} - \frac{3}{4} i : \pi/2 \le \theta < 3\pi/2\}$. -/
def semicircleArc4 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ θ ∈ Ico (Real.pi / 2) (3 * Real.pi / 2),
    x = fromComplex2D ((1 / 4 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (3 / 4 : ℂ) * Complex.I)}

/-- Full boundary $\partial\Omega = \Gamma_1 \cup \Gamma_2 \cup \Gamma_3 \cup \Gamma_4$ of the
non-convex crescent-like scatterer. -/
def fourSemicircleBoundary : Set (EuclideanSpace ℝ (Fin 2)) :=
  semicircleArc1 ∪ semicircleArc2 ∪ semicircleArc3 ∪ semicircleArc4

private lemma exp_I_mul_ofReal_eq (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma exp_neg_I_mul_ofReal_eq (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma fromComplex2D_exp_I_mul (θ : ℝ) :
    fromComplex2D (Complex.exp (Complex.I * (θ : ℂ))) 0 = Real.cos θ ∧
    fromComplex2D (Complex.exp (Complex.I * (θ : ℂ))) 1 = Real.sin θ := by
  rw [exp_I_mul_ofReal_eq]
  simp only [fromComplex2D, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  constructor <;> ring

private lemma fromComplex2D_quarter_exp_I_add (c θ : ℝ) :
    fromComplex2D ((1 / 4 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + (c : ℂ) * Complex.I) 0 =
      (1 / 4) * Real.cos θ ∧
    fromComplex2D ((1 / 4 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + (c : ℂ) * Complex.I) 1 =
      (1 / 4) * Real.sin θ + c := by
  rw [exp_I_mul_ofReal_eq, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num]
  simp only [fromComplex2D, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  constructor <;> ring

private lemma fromComplex2D_quarter_exp_I_sub (c θ : ℝ) :
    fromComplex2D ((1 / 4 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (c : ℂ) * Complex.I) 0 =
      (1 / 4) * Real.cos θ ∧
    fromComplex2D ((1 / 4 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (c : ℂ) * Complex.I) 1 =
      (1 / 4) * Real.sin θ - c := by
  have h := fromComplex2D_quarter_exp_I_add (-c) θ
  simpa [sub_eq_add_neg, neg_mul] using h

private lemma fromComplex2D_half_exp_neg_I (θ : ℝ) :
    fromComplex2D ((1 / 2 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) 0 = (1 / 2) * Real.cos θ ∧
    fromComplex2D ((1 / 2 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) 1 = -(1 / 2) * Real.sin θ := by
  rw [exp_neg_I_mul_ofReal_eq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  simp only [fromComplex2D, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  constructor <;> ring

private lemma cos_nonneg_and_sin_lt_one_of_mem_Ico {θ : ℝ}
    (hθ : θ ∈ Ico (-Real.pi / 2) (Real.pi / 2)) :
    0 ≤ Real.cos θ ∧ Real.sin θ < 1 := by
  refine ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2.le⟩, ?_⟩
  rcases (Real.sin_le_one θ).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hcos0 : Real.cos θ = 0 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    rcases eq_or_lt_of_le hθ.1 with rfl | hgt
    · rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two] at heq
      linarith
    · linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith [hgt], hθ.2⟩]

private lemma cos_nonpos_and_eq_pi_div_two_of_mem_Ico {θ : ℝ}
    (hθ : θ ∈ Ico (Real.pi / 2) (3 * Real.pi / 2)) :
    Real.cos θ ≤ 0 ∧ (Real.cos θ = 0 → θ = Real.pi / 2) := by
  have hshift : Real.cos θ = -Real.sin (θ - Real.pi / 2) := by
    rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have hsin_nn : 0 ≤ Real.sin (θ - Real.pi / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨by linarith, fun hc0 ↦ ?_⟩
  by_contra hne
  have hgt : Real.pi / 2 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hne)
  have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ - Real.pi / 2)
    (by linarith [hθ.2] : θ - Real.pi / 2 < Real.pi)
  linarith

private lemma semicircleArc1_coords {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ semicircleArc1) :
    x 0 ^ 2 + x 1 ^ 2 = 1 ∧ 0 ≤ x 0 ∧ x 1 < 1 := by
  rcases hx with ⟨θ, hθ, rfl⟩
  rw [(fromComplex2D_exp_I_mul θ).1, (fromComplex2D_exp_I_mul θ).2]
  exact ⟨Real.cos_sq_add_sin_sq θ, (cos_nonneg_and_sin_lt_one_of_mem_Ico hθ).1,
    (cos_nonneg_and_sin_lt_one_of_mem_Ico hθ).2⟩

private lemma semicircleArc2_coords {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ semicircleArc2) :
    x 0 ^ 2 + (x 1 - 3 / 4) ^ 2 = 1 / 16 ∧ x 0 ≤ 0 ∧ (x 0 = 0 → x 1 = 1) := by
  rcases hx with ⟨θ, hθ, rfl⟩
  have hq := fromComplex2D_quarter_exp_I_add (3 / 4) θ
  push_cast at hq
  rw [hq.1, hq.2]
  obtain ⟨hcos_le, heq⟩ := cos_nonpos_and_eq_pi_div_two_of_mem_Ico hθ
  refine ⟨by linear_combination (1 / 16 : ℝ) * Real.cos_sq_add_sin_sq θ, by linarith, fun h0 ↦ ?_⟩
  rw [heq (by linarith), Real.sin_pi_div_two]; norm_num

private lemma semicircleArc3_coords {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ semicircleArc3) :
    x 0 ^ 2 + x 1 ^ 2 = 1 / 4 ∧ 0 ≤ x 0 ∧ -1 / 2 < x 1 := by
  rcases hx with ⟨θ, hθ, rfl⟩
  rw [(fromComplex2D_half_exp_neg_I θ).1, (fromComplex2D_half_exp_neg_I θ).2]
  obtain ⟨hcos, hsin⟩ := cos_nonneg_and_sin_lt_one_of_mem_Ico hθ
  exact ⟨by linear_combination (1 / 4 : ℝ) * Real.cos_sq_add_sin_sq θ, by linarith, by linarith⟩

private lemma semicircleArc4_coords {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ semicircleArc4) :
    x 0 ^ 2 + (x 1 + 3 / 4) ^ 2 = 1 / 16 ∧ x 0 ≤ 0 ∧ (x 0 = 0 → x 1 = -1 / 2) := by
  rcases hx with ⟨θ, hθ, rfl⟩
  have hq := fromComplex2D_quarter_exp_I_sub (3 / 4) θ
  push_cast at hq
  rw [hq.1, hq.2]
  obtain ⟨hcos_le, heq⟩ := cos_nonpos_and_eq_pi_div_two_of_mem_Ico hθ
  refine ⟨by linear_combination (1 / 16 : ℝ) * Real.cos_sq_add_sin_sq θ, by linarith, fun h0 ↦ ?_⟩
  rw [heq (by linarith), Real.sin_pi_div_two]; norm_num

/-- Pairwise disjointness of the four semicircular arcs $\Gamma_1, \Gamma_2, \Gamma_3, \Gamma_4$. -/
theorem disjoint_semicircleArcs :
    Disjoint semicircleArc1 semicircleArc2 ∧
    Disjoint semicircleArc1 semicircleArc3 ∧
    Disjoint semicircleArc1 semicircleArc4 ∧
    Disjoint semicircleArc2 semicircleArc3 ∧
    Disjoint semicircleArc2 semicircleArc4 ∧
    Disjoint semicircleArc3 semicircleArc4 := by
  refine ⟨disjoint_left.mpr fun x h1 h2 ↦ ?_,
    disjoint_left.mpr fun x h1 h3 ↦ ?_,
    disjoint_left.mpr fun x h1 h4 ↦ ?_,
    disjoint_left.mpr fun x h2 h3 ↦ ?_,
    disjoint_left.mpr fun x h2 h4 ↦ ?_,
    disjoint_left.mpr fun x h3 h4 ↦ ?_⟩
  · obtain ⟨_, hx0_ge, hx1_lt⟩ := semicircleArc1_coords h1
    obtain ⟨_, hx0_le, himp⟩ := semicircleArc2_coords h2
    linarith [himp (le_antisymm hx0_le hx0_ge)]
  · linarith [(semicircleArc1_coords h1).1, (semicircleArc3_coords h3).1]
  · obtain ⟨heq1, hx0_ge, _⟩ := semicircleArc1_coords h1
    obtain ⟨_, hx0_le, himp⟩ := semicircleArc4_coords h4
    have hx0 : x 0 = 0 := le_antisymm hx0_le hx0_ge
    rw [hx0, himp hx0] at heq1; norm_num at heq1
  · obtain ⟨_, hx0_le, himp⟩ := semicircleArc2_coords h2
    obtain ⟨heq3, hx0_ge, _⟩ := semicircleArc3_coords h3
    have hx0 : x 0 = 0 := le_antisymm hx0_le hx0_ge
    rw [hx0, himp hx0] at heq3; norm_num at heq3
  · obtain ⟨heq2, _, _⟩ := semicircleArc2_coords h2
    obtain ⟨heq4, _, _⟩ := semicircleArc4_coords h4
    have hx1 : x 1 = 0 := by linarith [show 3 * x 1 = 0 by linear_combination heq4 - heq2]
    rw [hx1] at heq2; nlinarith [sq_nonneg (x 0)]
  · obtain ⟨_, hx0_ge, hx1_gt⟩ := semicircleArc3_coords h3
    obtain ⟨_, hx0_le, himp⟩ := semicircleArc4_coords h4
    linarith [himp (le_antisymm hx0_le hx0_ge)]

/-- Piecewise smooth 4-arc parametrization $\gamma : [0, 4] \to \mathbb{R}^2$ tracing
$\Gamma_1$ on $[0, 1)$, $\Gamma_2$ on $[1, 2)$, $\Gamma_3$ on $[2, 3)$, and $\Gamma_4$ on
$[3, 4)$. -/
def fourSemicircleCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 1 then
    fromComplex2D (Complex.exp (Complex.I * (((-Real.pi / 2 + Real.pi * t : ℝ)) : ℂ)))
  else if t ≤ 2 then
    fromComplex2D ((1 / 4 : ℂ) *
      Complex.exp (Complex.I * (((Real.pi / 2 + Real.pi * (t - 1) : ℝ)) : ℂ)) +
      (3 / 4 : ℂ) * Complex.I)
  else if t ≤ 3 then
    fromComplex2D ((1 / 2 : ℂ) *
      Complex.exp (-Complex.I * (((-Real.pi / 2 + Real.pi * (t - 2) : ℝ)) : ℂ)))
  else
    fromComplex2D ((1 / 4 : ℂ) *
      Complex.exp (Complex.I * (((Real.pi / 2 + Real.pi * (t - 3) : ℝ)) : ℂ)) -
      (3 / 4 : ℂ) * Complex.I)

private lemma cont_fromComplex2D : Continuous fromComplex2D :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact Complex.continuous_re
    · exact Complex.continuous_im)

private lemma cexp_I_half_pi_identities :
    Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I ∧
    Complex.exp (Complex.I * ((-Real.pi / 2 : ℝ) : ℂ)) = -Complex.I ∧
    Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  · rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  · rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

private lemma continuous_and_closed_fourSemicircleCurve :
    Continuous fourSemicircleCurve ∧ fourSemicircleCurve 0 = fourSemicircleCurve 4 := by
  obtain ⟨hexp_pos, hexp_neg, hexp_three⟩ := cexp_I_half_pi_identities
  refine ⟨?_, ?_⟩
  · unfold fourSemicircleCurve
    refine Continuous.if_le (cont_fromComplex2D.comp (by fun_prop)) ?_
      continuous_id continuous_const fun t ht ↦ ?_
    · refine Continuous.if_le (cont_fromComplex2D.comp (by fun_prop)) ?_
        continuous_id continuous_const fun t ht ↦ ?_
      · refine Continuous.if_le (cont_fromComplex2D.comp (by fun_prop))
          (cont_fromComplex2D.comp (by fun_prop)) continuous_id continuous_const fun t ht ↦ ?_
        subst ht; congr 1
        rw [show (-Real.pi / 2 + Real.pi * (3 - 2) : ℝ) = Real.pi / 2 by ring,
          show (Real.pi / 2 + Real.pi * (3 - 3) : ℝ) = Real.pi / 2 by ring,
          show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) by
            push_cast; ring,
          hexp_neg, hexp_pos]; ring
      · subst ht; simp only [show (2 : ℝ) ≤ 3 by norm_num, ↓reduceIte]; congr 1
        rw [show (Real.pi / 2 + Real.pi * (2 - 1) : ℝ) = 3 * Real.pi / 2 by ring,
          show (-Real.pi / 2 + Real.pi * (2 - 2) : ℝ) = -Real.pi / 2 by ring,
          show -Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) = Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by
            push_cast; ring,
          hexp_three, hexp_pos]; ring
    · subst ht; simp only [show (1 : ℝ) ≤ 2 by norm_num, ↓reduceIte]; congr 1
      rw [show (-Real.pi / 2 + Real.pi * 1 : ℝ) = Real.pi / 2 by ring,
        show (Real.pi / 2 + Real.pi * (1 - 1) : ℝ) = Real.pi / 2 by ring, hexp_pos]; ring
  · simp only [fourSemicircleCurve, show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte,
      show ¬ (4 : ℝ) ≤ 1 by norm_num, show ¬ (4 : ℝ) ≤ 2 by norm_num,
      show ¬ (4 : ℝ) ≤ 3 by norm_num]; congr 1
    rw [show (-Real.pi / 2 + Real.pi * 0 : ℝ) = -Real.pi / 2 by ring,
      show (Real.pi / 2 + Real.pi * (4 - 3) : ℝ) = 3 * Real.pi / 2 by ring,
      hexp_neg, hexp_three]; ring

private lemma fourSemicircleCurve_branch {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 4) :
    (u < 1 ∧ fourSemicircleCurve u ∈ semicircleArc1 ∧
      fourSemicircleCurve u 1 = Real.sin (-Real.pi / 2 + Real.pi * u)) ∨
    (1 ≤ u ∧ u < 2 ∧ fourSemicircleCurve u ∈ semicircleArc2 ∧
      fourSemicircleCurve u 1 = (1 / 4) * Real.sin (Real.pi / 2 + Real.pi * (u - 1)) + 3 / 4) ∨
    (2 ≤ u ∧ u < 3 ∧ fourSemicircleCurve u ∈ semicircleArc3 ∧
      fourSemicircleCurve u 1 = -(1 / 2) * Real.sin (-Real.pi / 2 + Real.pi * (u - 2))) ∨
    (3 ≤ u ∧ fourSemicircleCurve u ∈ semicircleArc4 ∧
      fourSemicircleCurve u 1 =
        (1 / 4) * Real.sin (Real.pi / 2 + Real.pi * (u - 3)) - 3 / 4) := by
  obtain ⟨hexp_pos, hexp_neg, hexp_three⟩ := cexp_I_half_pi_identities
  by_cases hu1 : u < 1
  · left
    have hval : fourSemicircleCurve u =
        fromComplex2D (Complex.exp (Complex.I * (((-Real.pi / 2 + Real.pi * u : ℝ)) : ℂ))) := by
      simp [fourSemicircleCurve, hu1.le]
    exact ⟨hu1, ⟨-Real.pi / 2 + Real.pi * u,
      ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos, hu1]⟩, hval⟩,
      hval ▸ (fromComplex2D_exp_I_mul (-Real.pi / 2 + Real.pi * u)).2⟩
  · push Not at hu1
    by_cases hu2 : u < 2
    · right; left
      have hval : fourSemicircleCurve u =
          fromComplex2D ((1 / 4 : ℂ) *
            Complex.exp (Complex.I * (((Real.pi / 2 + Real.pi * (u - 1) : ℝ)) : ℂ)) +
            (3 / 4 : ℂ) * Complex.I) := by
        rcases hu1.eq_or_lt with rfl | hgt
        · simp only [fourSemicircleCurve, le_refl, ↓reduceIte]; congr 1
          rw [show (-Real.pi / 2 + Real.pi * 1 : ℝ) = Real.pi / 2 by ring,
            show (Real.pi / 2 + Real.pi * (1 - 1) : ℝ) = Real.pi / 2 by ring, hexp_pos]; ring
        · simp [fourSemicircleCurve, not_le.mpr hgt, hu2.le]
      refine ⟨hu1, hu2, ⟨Real.pi / 2 + Real.pi * (u - 1),
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos, hu2]⟩, hval⟩, ?_⟩
      rw [hval]
      have hq := (fromComplex2D_quarter_exp_I_add (3 / 4) (Real.pi / 2 + Real.pi * (u - 1))).2
      rw [show ((3 / 4 : ℝ) : ℂ) = (3 / 4 : ℂ) by norm_num] at hq; exact hq
    · push Not at hu2
      by_cases hu3 : u < 3
      · right; right; left
        have hval : fourSemicircleCurve u =
            fromComplex2D ((1 / 2 : ℂ) *
              Complex.exp (-Complex.I * (((-Real.pi / 2 + Real.pi * (u - 2) : ℝ)) : ℂ))) := by
          rcases hu2.eq_or_lt with rfl | hgt
          · simp only [fourSemicircleCurve, show ¬ (2 : ℝ) ≤ 1 by norm_num, le_refl, ↓reduceIte]
            congr 1
            rw [show (Real.pi / 2 + Real.pi * (2 - 1) : ℝ) = 3 * Real.pi / 2 by ring,
              show (-Real.pi / 2 + Real.pi * (2 - 2) : ℝ) = -Real.pi / 2 by ring,
              show -Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) =
                Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
              hexp_three, hexp_pos]; ring
          · simp [fourSemicircleCurve, not_le.mpr (by linarith : 1 < u), not_le.mpr hgt, hu3.le]
        exact ⟨hu2, hu3, ⟨-Real.pi / 2 + Real.pi * (u - 2),
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos, hu3]⟩, hval⟩,
          hval ▸ (fromComplex2D_half_exp_neg_I (-Real.pi / 2 + Real.pi * (u - 2))).2⟩
      · push Not at hu3
        right; right; right
        have hval : fourSemicircleCurve u =
            fromComplex2D ((1 / 4 : ℂ) *
              Complex.exp (Complex.I * (((Real.pi / 2 + Real.pi * (u - 3) : ℝ)) : ℂ)) -
              (3 / 4 : ℂ) * Complex.I) := by
          rcases hu3.eq_or_lt with rfl | hgt
          · simp only [fourSemicircleCurve, show ¬ (3 : ℝ) ≤ 1 by norm_num,
              show ¬ (3 : ℝ) ≤ 2 by norm_num, le_refl, ↓reduceIte]; congr 1
            rw [show (-Real.pi / 2 + Real.pi * (3 - 2) : ℝ) = Real.pi / 2 by ring,
              show (Real.pi / 2 + Real.pi * (3 - 3) : ℝ) = Real.pi / 2 by ring,
              show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
                Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
              hexp_neg, hexp_pos]; ring
          · simp [fourSemicircleCurve, not_le.mpr (by linarith : 1 < u),
              not_le.mpr (by linarith : 2 < u), not_le.mpr hgt]
        refine ⟨hu3, ⟨Real.pi / 2 + Real.pi * (u - 3),
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos, hu.2]⟩, hval⟩, ?_⟩
        rw [hval]
        have hq := (fromComplex2D_quarter_exp_I_sub (3 / 4) (Real.pi / 2 + Real.pi * (u - 3))).2
        rw [show ((3 / 4 : ℝ) : ℂ) = (3 / 4 : ℂ) by norm_num] at hq; exact hq

/-- `fourSemicircleCurve` is a simple closed curve (`BoundaryElement.IsClosedCurve`) on $[0, 4]$
whose image on $[0, 4)$ is `fourSemicircleBoundary`. -/
theorem isClosedCurve_fourSemicircleCurve :
    BoundaryElement.IsClosedCurve fourSemicircleCurve 0 4 ∧
      fourSemicircleCurve '' Ico (0 : ℝ) 4 = fourSemicircleBoundary := by
  obtain ⟨hexp_pos, hexp_neg, hexp_three⟩ := cexp_I_half_pi_identities
  obtain ⟨hcont, hclosed⟩ := continuous_and_closed_fourSemicircleCurve
  have hinj_sin1 : ∀ {a b : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      Real.sin (-Real.pi / 2 + Real.pi * a) = Real.sin (-Real.pi / 2 + Real.pi * b) → a = b :=
    fun {a b} ha0 ha1 hb0 hb1 h ↦ by
      have heq := Real.injOn_sin ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ h
      linarith [mul_left_cancel₀ Real.pi_ne_zero (by linarith : Real.pi * a = Real.pi * b)]
  have hinj_sin2 : ∀ {a b : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      Real.sin (Real.pi / 2 + Real.pi * a) = Real.sin (Real.pi / 2 + Real.pi * b) → a = b :=
    fun {a b} ha0 ha1 hb0 hb1 h ↦ by
      have hs : ∀ t, Real.sin (Real.pi / 2 + Real.pi * t) =
          Real.sin (Real.pi / 2 - Real.pi * t) := fun t ↦ by
        rw [show Real.pi / 2 + Real.pi * t = Real.pi - (Real.pi / 2 - Real.pi * t) by ring,
          Real.sin_pi_sub]
      rw [hs a, hs b] at h
      have heq := Real.injOn_sin ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ h
      linarith [mul_left_cancel₀ Real.pi_ne_zero (by linarith : Real.pi * a = Real.pi * b)]
  obtain ⟨hd12, hd13, hd14, hd23, hd24, hd34⟩ := disjoint_semicircleArcs
  refine ⟨⟨by norm_num, hcont.continuousOn, hclosed, ?_⟩, ?_⟩
  · intro s hs t ht hst
    rcases fourSemicircleCurve_branch hs with ⟨hs1, hms, hys⟩ | ⟨hs1, hs2, hms, hys⟩ |
        ⟨hs2, hs3, hms, hys⟩ | ⟨hs3, hms, hys⟩ <;>
      rcases fourSemicircleCurve_branch ht with ⟨ht1, hmt, hyt⟩ | ⟨ht1, ht2, hmt, hyt⟩ |
          ⟨ht2, ht3, hmt, hyt⟩ | ⟨ht3, hmt, hyt⟩
    · exact hinj_sin1 hs.1 hs1.le ht.1 ht1.le (by rw [← hys, ← hyt, hst])
    · exact False.elim (hd12.le_bot ⟨hms, hst ▸ hmt⟩)
    · exact False.elim (hd13.le_bot ⟨hms, hst ▸ hmt⟩)
    · exact False.elim (hd14.le_bot ⟨hms, hst ▸ hmt⟩)
    · exact False.elim (hd12.le_bot ⟨hst ▸ hmt, hms⟩)
    · have hy : Real.sin (Real.pi / 2 + Real.pi * (s - 1)) =
          Real.sin (Real.pi / 2 + Real.pi * (t - 1)) := by
        linarith [congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hst, hys, hyt]
      linarith [hinj_sin2 (by linarith) (by linarith) (by linarith) (by linarith) hy]
    · exact False.elim (hd23.le_bot ⟨hms, hst ▸ hmt⟩)
    · exact False.elim (hd24.le_bot ⟨hms, hst ▸ hmt⟩)
    · exact False.elim (hd13.le_bot ⟨hst ▸ hmt, hms⟩)
    · exact False.elim (hd23.le_bot ⟨hst ▸ hmt, hms⟩)
    · have hy : Real.sin (-Real.pi / 2 + Real.pi * (s - 2)) =
          Real.sin (-Real.pi / 2 + Real.pi * (t - 2)) := by
        linarith [congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hst, hys, hyt]
      linarith [hinj_sin1 (by linarith) (by linarith) (by linarith) (by linarith) hy]
    · exact False.elim (hd34.le_bot ⟨hms, hst ▸ hmt⟩)
    · exact False.elim (hd14.le_bot ⟨hst ▸ hmt, hms⟩)
    · exact False.elim (hd24.le_bot ⟨hst ▸ hmt, hms⟩)
    · exact False.elim (hd34.le_bot ⟨hst ▸ hmt, hms⟩)
    · have hy : Real.sin (Real.pi / 2 + Real.pi * (s - 3)) =
          Real.sin (Real.pi / 2 + Real.pi * (t - 3)) := by
        linarith [congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hst, hys, hyt]
      linarith [hinj_sin2 (by linarith) (by linarith [hs.2]) (by linarith) (by linarith [ht.2]) hy]
  · ext x
    simp only [mem_image, fourSemicircleBoundary, mem_union]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rcases fourSemicircleCurve_branch hu with ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro (((⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩) | ⟨θ, hθ, rfl⟩) | ⟨θ, hθ, rfl⟩)
      · have hge : 0 ≤ (θ + Real.pi / 2) / Real.pi := div_nonneg (by linarith [hθ.1]) Real.pi_pos.le
        have hlt : (θ + Real.pi / 2) / Real.pi < 1 :=
          (div_lt_one Real.pi_pos).mpr (by linarith [hθ.2])
        refine ⟨(θ + Real.pi / 2) / Real.pi, ⟨hge, by linarith⟩, ?_⟩
        have hθ_eq : -Real.pi / 2 + Real.pi * ((θ + Real.pi / 2) / Real.pi) = θ := by
          field_simp [Real.pi_ne_zero]; ring
        simp only [fourSemicircleCurve, hlt.le, ↓reduceIte, hθ_eq]
      · let u := 1 + (θ - Real.pi / 2) / Real.pi
        have hu1 : 1 ≤ u := by
          dsimp [u]
          linarith [div_nonneg (by linarith [hθ.1] : 0 ≤ θ - Real.pi / 2) Real.pi_pos.le]
        have hu2 : u < 2 := by
          dsimp [u]
          linarith [(div_lt_one Real.pi_pos).mpr
            (by linarith [hθ.2] : θ - Real.pi / 2 < Real.pi)]
        refine ⟨u, ⟨by linarith, by linarith⟩, ?_⟩
        rcases hu1.eq_or_lt with heq | hgt
        · have hθ0 : θ = Real.pi / 2 := by
            have hdiv : (θ - Real.pi / 2) / Real.pi = 0 := by dsimp [u] at heq; linarith
            linarith [(div_eq_zero_iff.mp hdiv).resolve_right Real.pi_ne_zero]
          rw [← heq, hθ0]
          simp only [fourSemicircleCurve, le_refl, ↓reduceIte,
            show (-Real.pi / 2 + Real.pi * 1 : ℝ) = Real.pi / 2 by ring, hexp_pos]
          congr 1; ring
        · have hθ_eq : Real.pi / 2 + Real.pi * (u - 1) = θ := by
            dsimp [u]; field_simp [Real.pi_ne_zero]; ring
          simp only [fourSemicircleCurve, not_le.mpr hgt, hu2.le, ↓reduceIte, hθ_eq]
      · let u := 2 + (θ + Real.pi / 2) / Real.pi
        have hu2 : 2 ≤ u := by
          dsimp [u]
          linarith [div_nonneg (by linarith [hθ.1] : 0 ≤ θ + Real.pi / 2) Real.pi_pos.le]
        have hu3 : u < 3 := by
          dsimp [u]
          linarith [(div_lt_one Real.pi_pos).mpr
            (by linarith [hθ.2] : θ + Real.pi / 2 < Real.pi)]
        refine ⟨u, ⟨by linarith, by linarith⟩, ?_⟩
        rcases hu2.eq_or_lt with heq | hgt
        · have hθ0 : θ = -Real.pi / 2 := by
            have hdiv : (θ + Real.pi / 2) / Real.pi = 0 := by dsimp [u] at heq; linarith
            linarith [(div_eq_zero_iff.mp hdiv).resolve_right Real.pi_ne_zero]
          rw [← heq, hθ0]
          simp only [fourSemicircleCurve, show ¬ (2 : ℝ) ≤ 1 by norm_num, le_refl, ↓reduceIte,
            show (Real.pi / 2 + Real.pi * (2 - 1) : ℝ) = 3 * Real.pi / 2 by ring,
            show -Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) = Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by
              push_cast; ring,
            hexp_three, hexp_pos]
          congr 1; ring
        · have hθ_eq : -Real.pi / 2 + Real.pi * (u - 2) = θ := by
            dsimp [u]; field_simp [Real.pi_ne_zero]; ring
          simp only [fourSemicircleCurve, not_le.mpr (by linarith : 1 < u), not_le.mpr hgt,
            hu3.le, ↓reduceIte, hθ_eq]
      · let u := 3 + (θ - Real.pi / 2) / Real.pi
        have hu3 : 3 ≤ u := by
          dsimp [u]
          linarith [div_nonneg (by linarith [hθ.1] : 0 ≤ θ - Real.pi / 2) Real.pi_pos.le]
        have hu4 : u < 4 := by
          dsimp [u]
          linarith [(div_lt_one Real.pi_pos).mpr
            (by linarith [hθ.2] : θ - Real.pi / 2 < Real.pi)]
        refine ⟨u, ⟨by linarith, hu4⟩, ?_⟩
        rcases hu3.eq_or_lt with heq | hgt
        · have hθ0 : θ = Real.pi / 2 := by
            have hdiv : (θ - Real.pi / 2) / Real.pi = 0 := by dsimp [u] at heq; linarith
            linarith [(div_eq_zero_iff.mp hdiv).resolve_right Real.pi_ne_zero]
          rw [← heq, hθ0]
          simp only [fourSemicircleCurve, show ¬ (3 : ℝ) ≤ 1 by norm_num,
            show ¬ (3 : ℝ) ≤ 2 by norm_num, le_refl, ↓reduceIte,
            show (-Real.pi / 2 + Real.pi * (3 - 2) : ℝ) = Real.pi / 2 by ring,
            show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = Complex.I * ((-Real.pi / 2 : ℝ) : ℂ) by
              push_cast; ring,
            hexp_neg, hexp_pos]
          congr 1; ring
        · have hθ_eq : Real.pi / 2 + Real.pi * (u - 3) = θ := by
            dsimp [u]; field_simp [Real.pi_ne_zero]; ring
          simp only [fourSemicircleCurve, not_le.mpr (by linarith : 1 < u),
            not_le.mpr (by linarith : 2 < u), not_le.mpr hgt, ↓reduceIte, hθ_eq]

/-- Open crescent-like interior domain $\Omega \subset \mathbb{R}^2$ enclosed by
`fourSemicircleBoundary`: right half-annulus $1/4 < |x|^2 < 1$, $x_0 > 0$ together with the two
semicircular caps centered at $(0, \pm 3/4)$ of radius $1/4$. -/
def fourSemicircleDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x 0 ^ 2 + x 1 ^ 2 < 1 ∧ 1 / 4 < x 0 ^ 2 + x 1 ^ 2 ∧ 0 < x 0) ∨
       (x 0 ^ 2 + (x 1 - 3 / 4) ^ 2 < 1 / 16 ∧ x 0 ≤ 0) ∨
       (x 0 ^ 2 + (x 1 + 3 / 4) ^ 2 < 1 / 16 ∧ x 0 ≤ 0)}

/-- Explicit proof that the four-semicircle scatterer `fourSemicircleDomain` is **non-convex**:
$(0, 3/4)$ and $(0, -3/4)$ both belong to `fourSemicircleDomain`, whereas their midpoint $(0, 0)$
lies outside `fourSemicircleDomain`. -/
theorem not_convex_fourSemicircleDomain : ¬ Convex ℝ fourSemicircleDomain := by
  intro hconv
  let pT : EuclideanSpace ℝ (Fin 2) := !₂[0, 3 / 4]
  let pB : EuclideanSpace ℝ (Fin 2) := !₂[0, -3 / 4]
  have hpT : pT ∈ fourSemicircleDomain := by
    right; left; simp only [pT, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hpB : pB ∈ fourSemicircleDomain := by
    right; right; simp only [pB, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hmid := hconv hpT hpB (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have heq0 : (1 / 2 : ℝ) • pT + (1 / 2 : ℝ) • pB = 0 := by
    ext i; fin_cases i
    · simp [pT, pB]
    · simp [pT, pB]; ring
  rw [heq0] at hmid
  rcases hmid with ⟨_, hgt, _⟩ | ⟨hT, _⟩ | ⟨hB, _⟩
  · simp at hgt; linarith
  · simp at hT; norm_num at hT
  · simp at hB; norm_num at hB

/-- Incident modulated plane wave
$u^{\mathrm{inc}}(x, t) = -\sin(\omega (t - x \cdot \alpha)) \, g(t - 4 - x \cdot \alpha)$. -/
def planeWaveInc (w : ℝ) (α : EuclideanSpace ℝ (Fin 2)) (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  -Real.sin (w * (t - ⟪x, α⟫_ℝ)) * g (t - 4 - ⟪x, α⟫_ℝ)

/-- Definitional unfolding of `planeWaveInc`. -/
theorem planeWaveInc_def (w : ℝ) (α : EuclideanSpace ℝ (Fin 2)) (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planeWaveInc w α g x t = -Real.sin (w * (t - ⟪x, α⟫_ℝ)) * g (t - 4 - ⟪x, α⟫_ℝ) := by
  rw [planeWaveInc]

/-- Joint `C^2` smoothness of `Function.uncurry (planeWaveInc w α g)` whenever `g` is `C^2`. -/
theorem contDiff_planeWaveInc (w : ℝ) (α : EuclideanSpace ℝ (Fin 2)) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (Function.uncurry (planeWaveInc w α g)) := by
  have hinner : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ⟪p.1, α⟫_ℝ) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ⟪p.1, α⟫_ℝ) =
        (innerSL ℝ α).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) := by
      ext p; exact real_inner_comm α p.1
    rw [heq]; exact ContinuousLinearMap.contDiff _
  have harg : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.2 - ⟪p.1, α⟫_ℝ) :=
    contDiff_snd.sub hinner
  have hpsi : ContDiff ℝ 2 (fun s : ℝ ↦ -Real.sin (w * s) * g (s - 4)) :=
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg).mul
      (hg.comp (contDiff_id.sub contDiff_const))
  have hfeq : Function.uncurry (planeWaveInc w α g) =
      (fun s : ℝ ↦ -Real.sin (w * s) * g (s - 4)) ∘
        fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.2 - ⟪p.1, α⟫_ℝ := by
    ext ⟨x, t⟩
    simp only [Function.uncurry_apply_pair, Function.comp_apply, planeWaveInc_def]
    congr 2; ring
  rw [hfeq]; exact hpsi.comp harg

/-- Exact wave equation $\partial_t^2 u^{\mathrm{inc}} - \Delta u^{\mathrm{inc}} = 0$ on
$\mathbb{R}^2 \times \mathbb{R}$ for any `C^2` envelope `g` and unit propagation direction
`‖α‖ = 1` (`TauCeti.acousticWaveOp 1`, e.g. $\alpha = \frac{1}{\sqrt{2}}(1, 1)^T$). -/
theorem acousticWaveOp_planeWaveInc (w : ℝ) {α : EuclideanSpace ℝ (Fin 2)} (hα : ‖α‖ = 1)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    TauCeti.acousticWaveOp 1 (planeWaveInc w α g) x t = 0 := by
  let ψ : ℝ → ℝ := fun s ↦ -Real.sin (w * s) * g (s - 4)
  have hψ : ContDiff ℝ 2 ψ :=
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg).mul
      (hg.comp (contDiff_id.sub contDiff_const))
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ t - ⟪y, α⟫_ℝ
  have hlin_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, α⟫_ℝ) = innerSL ℝ α := by
    ext z; exact real_inner_comm α z
  have hq_fderiv : ∀ y, HasFDerivAt q (-(innerSL ℝ α)) y := fun y ↦ by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪z, α⟫_ℝ) (innerSL ℝ α) y := by
      rw [hlin_eq]; exact (innerSL ℝ α).hasFDerivAt
    exact ((hasFDerivAt_const t y).sub h1).congr_fderiv (zero_sub _)
  have hq_cd : ContDiff ℝ 2 q := by
    change ContDiff ℝ 2 (fun y ↦ t - (fun z ↦ ⟪z, α⟫_ℝ) y)
    rw [hlin_eq]; exact contDiff_const.sub (innerSL ℝ α).contDiff
  have hgrad_q : ∇ q x = -α := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ((hq_fderiv x).congr_fderiv ?_)).gradient
    ext v; simp
  have hΔq : Δ q x = 0 := by
    rw [TauCeti.laplacian_eq_traceL]
    have hf1 : fderiv ℝ q = fun _ ↦ -(innerSL ℝ α) := funext fun y ↦ (hq_fderiv y).fderiv
    rw [hf1]; simp
  have hcomp_x : (fun y ↦ planeWaveInc w α g y t) = ψ ∘ q := by
    ext y; simp only [Function.comp_apply, planeWaveInc_def, ψ, q]; congr 2; ring
  have hlap : Δ (fun y ↦ planeWaveInc w α g y t) x = deriv (deriv ψ) (q x) := by
    rw [hcomp_x, (hψ.contDiffAt).laplacian_comp hq_cd.contDiffAt, hgrad_q, norm_neg, hα, one_pow,
      mul_one, hΔq, mul_zero, add_zero]
  have hcomp_t : planeWaveInc w α g x = fun τ ↦ ψ (τ - ⟪x, α⟫_ℝ) := by
    ext τ; simp only [planeWaveInc_def, ψ]; congr 2; ring
  have htime1 : deriv (planeWaveInc w α g x) = fun τ ↦ deriv ψ (τ - ⟪x, α⟫_ℝ) := by
    rw [hcomp_t]; ext τ; exact deriv_comp_sub_const ψ ⟪x, α⟫_ℝ τ
  have htime2 : iteratedDeriv 2 (planeWaveInc w α g x) t = deriv (deriv ψ) (q x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, htime1, deriv_comp_sub_const]
  rw [TauCeti.acousticWaveOp_def, htime2, hlap, inv_one, one_pow, one_mul, sub_self]

/-- Bundled `TauCeti.SatisfiesClassicalWaveEq 1` certificate for `planeWaveInc` on any spatial
domain `Ω ⊆ ℝ^2` when `‖α‖ = 1` and `g` is `C^2`. -/
theorem satisfiesClassicalWaveEq_planeWaveInc (w : ℝ) {α : EuclideanSpace ℝ (Fin 2)}
    (hα : ‖α‖ = 1) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.SatisfiesClassicalWaveEq 1 (planeWaveInc w α g) Ω := by
  rw [TauCeti.satisfiesClassicalWaveEq_iff]
  exact ⟨zero_lt_one, (contDiff_planeWaveInc w α hg).contDiffOn,
    fun x _ t ↦ acousticWaveOp_planeWaveInc w hα hg x t⟩

/-- Discrete CQ contour frequency $s_{\ell} = \delta(\lambda e^{-2\pi i \ell / (N + 1)}) / \Delta t$
evaluated at the $(N + 1)$-point trapezoidal quadrature nodes on $|\zeta| = \lambda$. -/
def discreteCQFreq (δ : ℂ → ℂ) (dt lam : ℝ) (N l : ℕ) : ℂ :=
  δ ((lam : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) / ((N : ℂ) + 1))) / (dt : ℂ)

/-- Definitional unfolding of `discreteCQFreq`. -/
theorem discreteCQFreq_def (δ : ℂ → ℂ) (dt lam : ℝ) (N l : ℕ) :
    discreteCQFreq δ dt lam N l =
      δ ((lam : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) / ((N : ℂ) + 1))) /
        (dt : ℂ) := by
  rw [discreteCQFreq]

/-- **BDF2 discrete CQ frequency bound $\mathcal{O}(\Delta t^{-1})$**: for every
$0 \le \lambda \le 1$, $\Delta t > 0$, and quadrature node $\ell$,
$\|s_{\ell}^{\mathrm{BDF2}}\| \le 4 / \Delta t$. -/
theorem norm_discreteCQFreq_bdf2_le {dt lam : ℝ} (hdt : 0 < dt) (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) (N l : ℕ) :
    ‖discreteCQFreq bdf2Symbol dt lam N l‖ ≤ 4 / dt := by
  rw [discreteCQFreq_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hdt.le]
  set ζ : ℂ := (lam : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) / ((N : ℂ) + 1))
  have hζ : ‖ζ‖ ≤ 1 := by
    dsimp only [ζ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam0,
      show -2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) / ((N : ℂ) + 1) =
        ((-2 * Real.pi * (l : ℝ) / ((N : ℝ) + 1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hlam1
  have h1ζ : ‖1 - ζ‖ ≤ 2 := (norm_sub_le 1 ζ).trans (by rw [norm_one]; linarith)
  have hnum : ‖bdf2Symbol ζ‖ ≤ 4 := by
    rw [bdf2Symbol_def]
    calc ‖(1 - ζ) + (1 / 2 : ℂ) * (1 - ζ) ^ 2‖
        ≤ ‖1 - ζ‖ + ‖(1 / 2 : ℂ) * (1 - ζ) ^ 2‖ := norm_add_le _ _
      _ = ‖1 - ζ‖ + (1 / 2) * ‖1 - ζ‖ ^ 2 := by
          rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_pow]
      _ ≤ 2 + (1 / 2) * 2 ^ 2 := by nlinarith [norm_nonneg (1 - ζ)]
      _ = 4 := by norm_num
  exact div_le_div_of_nonneg_right hnum hdt.le

/-- **Trapezoidal Nyquist frequency formula** at the $\pi$-phase mode $2 \ell = N + 1$:
$s_{\ell}^{\mathrm{trap}} = \frac{2}{\Delta t} \frac{1 + \lambda}{1 - \lambda}$ (with both sides
evaluating to $0$ at the singular parameters $\Delta t = 0$ or $\lambda = 1$). -/
theorem discreteCQFreq_trapezoidal_nyquist (dt lam : ℝ) {N l : ℕ}
    (hl : 2 * l = N + 1) :
    discreteCQFreq trapezoidalSymbol dt lam N l =
      ((2 * (1 + lam) / (dt * (1 - lam)) : ℝ) : ℂ) := by
  rw [discreteCQFreq_def, trapezoidalSymbol_def]
  have hN1 : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) / ((N : ℂ) + 1)) = -1 := by
    have harg : -2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) / ((N : ℂ) + 1) =
        -(Real.pi : ℂ) * Complex.I := by
      have hlC : (2 : ℂ) * (l : ℂ) = (N : ℂ) + 1 := by exact_mod_cast hl
      rw [show -2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) =
        -(Real.pi : ℂ) * Complex.I * ((2 : ℂ) * (l : ℂ)) by ring, hlC, mul_div_cancel_right₀ _ hN1]
    rw [harg, show -(Real.pi : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hexp, mul_neg_one]
  by_cases hdt : dt = 0
  · subst hdt; simp
  · have hrat : (2 : ℂ) * (1 - -(lam : ℂ)) / (1 + -(lam : ℂ)) =
        (2 * (1 + (lam : ℂ))) / (1 - (lam : ℂ)) := by congr 1; ring
    rw [hrat, div_div, show (1 - (lam : ℂ)) * (dt : ℂ) = (dt : ℂ) * (1 - (lam : ℂ)) by ring]
    push_cast; rfl

/-- **Trapezoidal $\mathcal{O}(\Delta t^{-2})$ Nyquist frequency scaling**: under the standard CQ
contour radius scaling $1 - \lambda = c \, \Delta t$ with $c > 0$, $\Delta t > 0$, and
$\lambda > 0$, the Nyquist frequency satisfies
$\|s_{\ell}^{\mathrm{trap}}\| > \frac{2}{c} \Delta t^{-2}$. -/
theorem discreteCQFreq_trapezoidal_nyquist_scaling {dt lam c : ℝ}
    (hdt : 0 < dt) (hc : 0 < c) (hlam0 : 0 < lam) (hscale : 1 - lam = c * dt)
    {N l : ℕ} (hl : 2 * l = N + 1) :
    2 / (c * dt ^ 2) < ‖discreteCQFreq trapezoidalSymbol dt lam N l‖ := by
  have h1mlam : 0 < 1 - lam := hscale ▸ mul_pos hc hdt
  rw [discreteCQFreq_trapezoidal_nyquist dt lam hl, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (by linarith) (mul_pos hdt h1mlam).le), hscale,
    show dt * (c * dt) = c * dt ^ 2 by ring]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

end Papers.arxiv_2203_00996

end
