module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Torus
public import PaperLib.Geometry.IndexTheory.CharacteristicForm
public import PaperLib.Geometry.IndexTheory.ChernGaussBonnet
public import PaperLib.Geometry.Manifold.PoincareHopf.Theorem
public import PaperLib.Geometry.Manifold.PoincareHopf.NowhereVanishing
public import Papers.arxiv_2202_08643.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2202_08643.CoordCalculus

/-!
# Surface Solid Angle, Gaussian Curvature, Spin Connection, and Manifold Bridges

Formalization of Section 3 (`The Euler characteristic: winding numbers of surfaces`) of
S. A. R. Horsley, *Tutorial: Topology, waves, and the refractive index* (`arXiv:2202.08643v1`),
under standard Lean axioms.

## Main declarations

* Spherical and height-graph normals: `sphericalNormal_dot_self`,
  `solidAngleDensity_sphericalNormal`, `solidAngleDensity_sphericalNormal_comp`,
  `sphere_solidAngle_integral`, `heightGraphNormal`, `heightGraphNormal_dot_self`,
  `solidAngleDensity_heightGraphNormal_origin`.
* Principal curvatures and Hessian diagonalization: `rotMatrix2D`, `rotMatrix2D_transpose_mul`,
  `rotMatrix2D_det`, `symmetric_matrix2_diagonalize_rot`,
  `symmetric_matrix2_det_pos_of_same_sign`, `symmetric_matrix2_det_neg_of_opp_sign`,
  `heightGraphHessian`, `heightGraph_principal_curvatures`.
* Surface spin connection flux chain and vector-field index:
  `surfaceSpinConnection_eq_neg_dot_coordDeriv`, `solidAngleDensity_cross_eq_normal_proj`,
  `solidAngleDensity_cross_eq_coordDeriv_dot`, `solidAngleDensity_cross_eq_spinConnection_curl`,
  `rotatedTangentFrame1`, `rotatedTangentFrame2`, `rotatedTangentFrame_orthonormal`,
  `rotatedTangentFrame_dot_deriv`, `integral_rotatedTangentFrame_dot_deriv`,
  `integral_rotatedTangentFrame_eq_two_pi_mul_int`.
* Canonical manifold bridges and explicit torus/sphere frame: `surface_chernGaussBonnet`,
  `sphere_two_gaussBonnet`, `torus_two_eulerChar`, `surface_poincareHopf`, `sphere_two_hairyBall`,
  `surface_nowhereVanishing_vectorField_iff_eulerChar_zero`, `torusSphereParam`,
  `coordDeriv_zero_torusSphereParam`, `coordDeriv_one_torusSphereParam`,
  `torusSphereParam_pinch_origin`, `torusSphereParam_pinch_origin_three_pi_div_two`,
  `torusSphereParam_zero_eq_sphere`, `torusSphereFrame1`, `torusSphereFrame2`,
  `torusSphereFrame_orthonormal`, `torusSphereFrame_cross_eq_neg_sphericalNormal`,
  `surfaceSpinConnection_torusSphereFrame_zero`, `surfaceSpinConnection_torusSphereFrame_one`,
  `integral_torus_spinConnection_curl`, `sphere_eulerChar_boundary_line_integral`,
  `sphere_eulerChar_curvature_integral_orig_neg`, `torusSphereFramePos1`,
  `torusSphereFramePos2`, `torusSphereFramePos_orthonormal`,
  `torusSphereFramePos_cross_eq_sphericalNormal`,
  `surfaceSpinConnection_torusSphereFramePos_zero`,
  `surfaceSpinConnection_torusSphereFramePos_one`, `sphere_eulerChar_curvature_integral`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`),
Section 3 (, lines 84–225):
* , ,
  : `sphericalNormal_dot_self`, `solidAngleDensity_sphericalNormal_comp`,
  `solidAngleDensity_sphericalNormal`, `sphere_solidAngle_integral`.
* , , ,
  : `heightGraphNormal`, `heightGraphNormal_dot_self`,
  `solidAngleDensity_heightGraphNormal_origin`, `rotMatrix2D`,
  `symmetric_matrix2_diagonalize_rot`, `symmetric_matrix2_det_pos_of_same_sign`,
  `symmetric_matrix2_det_neg_of_opp_sign`, `heightGraphHessian`,
  `heightGraph_principal_curvatures`, `surface_chernGaussBonnet`, `sphere_two_gaussBonnet`.
* , ,
  , , :
  `surfaceSpinConnection_eq_neg_dot_coordDeriv`, `solidAngleDensity_cross_eq_normal_proj`,
  `solidAngleDensity_cross_eq_coordDeriv_dot`, `solidAngleDensity_cross_eq_spinConnection_curl`.
* , : `rotatedTangentFrame1`,
  `rotatedTangentFrame2`, `rotatedTangentFrame_orthonormal`, `rotatedTangentFrame_dot_deriv`,
  `integral_rotatedTangentFrame_dot_deriv`, `integral_rotatedTangentFrame_eq_two_pi_mul_int`,
  `surface_poincareHopf`, `sphere_two_hairyBall`,
  `surface_nowhereVanishing_vectorField_iff_eulerChar_zero`.
* , : `torusSphereParam`,
  `coordDeriv_zero_torusSphereParam`, `coordDeriv_one_torusSphereParam`,
  `torusSphereParam_pinch_origin`, `torusSphereParam_zero_eq_sphere`,
  `torusSphereFrame1`, `torusSphereFrame2`, `torusSphereFrame_orthonormal`,
  `torusSphereFrame_cross_eq_neg_sphericalNormal`,
  `surfaceSpinConnection_torusSphereFrame_zero`, `surfaceSpinConnection_torusSphereFrame_one`,
  `integral_torus_spinConnection_curl`, `sphere_eulerChar_boundary_line_integral`,
  `sphere_eulerChar_curvature_integral_orig_neg`, `torusSphereFramePos1`,
  `torusSphereFramePos2`, `torusSphereFramePos_orthonormal`,
  `torusSphereFramePos_cross_eq_sphericalNormal`,
  `surfaceSpinConnection_torusSphereFramePos_zero`,
  `surfaceSpinConnection_torusSphereFramePos_one`, `sphere_eulerChar_curvature_integral`,
  `torus_two_eulerChar`.

## Orientation note on

In  (lines 206–207), the literal tangent-vector ordering
$e_1 = -\sin x_2\,e_x + \cos x_2\,e_y$,
$e_2 = -\sin x_1\,e_z + \cos x_1(\cos x_2\,e_x + \sin x_2\,e_y)$ satisfies
$e_1 \times e_2 = -n$ (`torusSphereFrame_cross_eq_neg_sphericalNormal`), opposite to the
right-handed convention $n = e_1 \times e_2$ in  (line 151);
consequently, integrating its spin-connection curl with the positive prefactor $+(2\pi)^{-1}$
gives $-2$ (`sphere_eulerChar_curvature_integral_orig_neg`). Swapping the frame order to
`torusSphereFramePos1 := torusSphereFrame2` and `torusSphereFramePos2 := torusSphereFrame1`
restores $e_1' \times e_2' = +n$ (`torusSphereFramePos_cross_eq_sphericalNormal`) and yields
$\chi(S^2) = +2$ (`sphere_eulerChar_curvature_integral`) with the positive prefactor $+(2\pi)^{-1}$.
-/

public section

namespace Papers.arxiv_2202_08643

open Bundle Electromagnetism Filter Matrix MeasureTheory Metric Module PaperLib Topology
open scoped ContDiff Manifold Matrix Real Topology

/-- The spherical normal vector $n(\theta, \phi)$ has unit Euclidean norm. -/
theorem sphericalNormal_dot_self (θ φ : ℝ) :
    sphericalNormal θ φ ⬝ᵥ sphericalNormal θ φ = 1 := by
  simp only [dotProduct, Fin.sum_univ_three, sphericalNormal_zero, sphericalNormal_one,
    sphericalNormal_two]
  linear_combination Real.sin θ ^ 2 * Real.cos_sq_add_sin_sq φ + Real.sin_sq_add_cos_sq θ

private lemma coordDeriv_sphericalNormal_comp {θ φ : Vec2R → ℝ} {x : Vec2R}
    (hθ : DifferentiableAt ℝ θ x) (hφ : DifferentiableAt ℝ φ x) (j : Fin 2) :
    coordDeriv j (fun y ↦ sphericalNormal (θ y) (φ y)) x =
      coordDeriv j θ x • ![Real.cos (θ x) * Real.cos (φ x), Real.cos (θ x) * Real.sin (φ x),
        -Real.sin (θ x)] +
      coordDeriv j φ x • ![-Real.sin (θ x) * Real.sin (φ x), Real.sin (θ x) * Real.cos (φ x),
        0] := by
  have hdiff : DifferentiableAt ℝ (fun y ↦ sphericalNormal (θ y) (φ y)) x :=
    differentiableAt_pi.mpr fun k ↦ by
      fin_cases k
      · exact (hθ.sin.mul hφ.cos).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by simp [sphericalNormal_zero])
      · exact (hθ.sin.mul hφ.sin).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by simp [sphericalNormal_one])
      · exact hθ.cos.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by simp [sphericalNormal_two])
  ext k; rw [← coordDeriv_pi_apply j hdiff k, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  fin_cases k
  · simp only [sphericalNormal_zero, Fin.zero_eta, Matrix.cons_val]
    rw [coordDeriv_mul_real j hθ.sin hφ.cos, coordDeriv_sin j hθ, coordDeriv_cos j hφ]; ring
  · simp only [sphericalNormal_one, Fin.mk_one, Matrix.cons_val]
    rw [coordDeriv_mul_real j hθ.sin hφ.sin, coordDeriv_sin j hθ, coordDeriv_sin j hφ]; ring
  · simp only [sphericalNormal_two, Fin.reduceFinMk, Matrix.cons_val]
    rw [coordDeriv_cos j hθ]; ring

/-- Pullback solid-angle Jacobian formula for a differentiable surface-to-sphere map
$x \mapsto n(\theta(x), \phi(x))$. -/
theorem solidAngleDensity_sphericalNormal_comp {θ φ : Vec2R → ℝ} {x : Vec2R}
    (hθ : DifferentiableAt ℝ θ x) (hφ : DifferentiableAt ℝ φ x) :
    solidAngleDensity (fun y ↦ sphericalNormal (θ y) (φ y)) x =
      Real.sin (θ x) * (coordDeriv 0 θ x * coordDeriv 1 φ x -
        coordDeriv 1 θ x * coordDeriv 0 φ x) := by
  rw [solidAngleDensity_apply, coordDeriv_sphericalNormal_comp hθ hφ 0,
    coordDeriv_sphericalNormal_comp hθ hφ 1]
  simp only [dotProduct, cross_apply, Fin.sum_univ_three, sphericalNormal_zero, sphericalNormal_one,
    sphericalNormal_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  linear_combination
    (coordDeriv 0 θ x * coordDeriv 1 φ x - coordDeriv 1 θ x * coordDeriv 0 φ x) *
      (Real.sin (θ x) ^ 3 * Real.cos_sq_add_sin_sq (φ x) +
        Real.sin (θ x) * Real.cos (θ x) ^ 2 * Real.cos_sq_add_sin_sq (φ x) +
        Real.sin (θ x) * Real.sin_sq_add_cos_sq (θ x))

/-- The solid-angle Jacobian density of the standard spherical parameterization equals
$\sin\theta$. -/
theorem solidAngleDensity_sphericalNormal (θ φ : ℝ) :
    solidAngleDensity (fun p : Vec2R ↦ sphericalNormal (p 0) (p 1)) ![θ, φ] = Real.sin θ := by
  let p (j : Fin 2) : Vec2R →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j
  have hp (i j : Fin 2) : coordDeriv i (fun q : Vec2R ↦ q j) ![θ, φ] = if j = i then 1 else 0 := by
    have hc : (p j : Vec2R → ℝ) = fun q ↦ q j := rfl
    rw [coordDeriv_apply, ← hc, (p j).hasFDerivAt.fderiv]; simp [p, stdBasis_apply]
  simpa [p, hp] using solidAngleDensity_sphericalNormal_comp (x := ![θ, φ])
    (p 0).differentiableAt (p 1).differentiableAt

/-- Normalized upward unit normal of the local height graph $z = h(x_0, x_1)$:
$n(x) = (1 + (\partial_0 h(x))^2 + (\partial_1 h(x))^2)^{-1/2}
(-\partial_0 h(x), -\partial_1 h(x), 1)$. -/
noncomputable def heightGraphNormal (h : Vec2R → ℝ) (x : Vec2R) : Vec3R :=
  (Real.sqrt (1 + coordDeriv 0 h x ^ 2 + coordDeriv 1 h x ^ 2))⁻¹ •
    ![-coordDeriv 0 h x, -coordDeriv 1 h x, 1]

lemma heightGraphNormal_def (h : Vec2R → ℝ) :
    heightGraphNormal h = fun x ↦
      (Real.sqrt (1 + coordDeriv 0 h x ^ 2 + coordDeriv 1 h x ^ 2))⁻¹ •
        ![-coordDeriv 0 h x, -coordDeriv 1 h x, 1] := by rfl

@[simp, grind =]
lemma heightGraphNormal_apply (h : Vec2R → ℝ) (x : Vec2R) :
    heightGraphNormal h x =
      (Real.sqrt (1 + coordDeriv 0 h x ^ 2 + coordDeriv 1 h x ^ 2))⁻¹ •
        ![-coordDeriv 0 h x, -coordDeriv 1 h x, 1] := by rfl

/-- The normalized height-graph normal vector has unit Euclidean norm at every point. -/
theorem heightGraphNormal_dot_self (h : Vec2R → ℝ) (x : Vec2R) :
    heightGraphNormal h x ⬝ᵥ heightGraphNormal h x = 1 := by
  have hpos : 0 < 1 + coordDeriv 0 h x ^ 2 + coordDeriv 1 h x ^ 2 := by positivity
  simp only [heightGraphNormal_apply, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']
  linarith [Real.sq_sqrt hpos.le]

/-- At a tangent-plane point where $\nabla h(x) = 0$, the solid-angle density of the height-graph
normal equals the determinant of the Hessian of $h$ (the local Gaussian curvature). -/
theorem solidAngleDensity_heightGraphNormal_origin {h : Vec2R → ℝ} {x : Vec2R}
    (hh : ContDiffAt ℝ 2 h x) (h0 : coordDeriv 0 h x = 0) (h1 : coordDeriv 1 h x = 0) :
    solidAngleDensity (heightGraphNormal h) x =
      coordDeriv 0 (coordDeriv 0 h) x * coordDeriv 1 (coordDeriv 1 h) x -
        coordDeriv 0 (coordDeriv 1 h) x * coordDeriv 1 (coordDeriv 0 h) x := by
  let g : Vec2R → ℝ := fun y ↦ 1 + coordDeriv 0 h y ^ 2 + coordDeriv 1 h y ^ 2
  let N : Vec2R → ℝ := fun y ↦ (Real.sqrt (g y))⁻¹
  let w : Vec2R → Vec3R := fun y ↦ ![-coordDeriv 0 h y, -coordDeriv 1 h y, 1]
  have hd0 := differentiableAt_coordDeriv_of_contDiffAt 0 hh
  have hd1 := differentiableAt_coordDeriv_of_contDiffAt 1 hh
  have hg_val : g x = 1 := by
    change 1 + coordDeriv 0 h x ^ 2 + coordDeriv 1 h x ^ 2 = 1; rw [h0, h1]; ring
  have hg_diff : DifferentiableAt ℝ g x :=
    ((differentiableAt_const (1 : ℝ)).add (hd0.pow 2)).add (hd1.pow 2)
  have hNj (j : Fin 2) : coordDeriv j N x = 0 := by
    have hd0sq : DifferentiableAt ℝ (fun y ↦ coordDeriv 0 h y ^ 2) x := hd0.pow 2
    have hd1sq : DifferentiableAt ℝ (fun y ↦ coordDeriv 1 h y ^ 2) x := hd1.pow 2
    have hc0 : coordDeriv j (fun y ↦ coordDeriv 0 h y ^ 2) x = 0 := by
      simp_rw [sq]; rw [coordDeriv_mul_real j hd0 hd0, h0]; ring
    have hc1 : coordDeriv j (fun y ↦ coordDeriv 1 h y ^ 2) x = 0 := by
      simp_rw [sq]; rw [coordDeriv_mul_real j hd1 hd1, h1]; ring
    have hadd1 : coordDeriv j (fun y ↦ 1 + coordDeriv 0 h y ^ 2) x = 0 := by
      rw [coordDeriv_add j (differentiableAt_const (1 : ℝ)) hd0sq, coordDeriv_const, hc0, add_zero]
    have hgdj : coordDeriv j g x = 0 := by
      calc coordDeriv j g x
          = coordDeriv j (fun y ↦ (1 + coordDeriv 0 h y ^ 2) + coordDeriv 1 h y ^ 2) x := rfl
        _ = coordDeriv j (fun y ↦ 1 + coordDeriv 0 h y ^ 2) x +
              coordDeriv j (fun y ↦ coordDeriv 1 h y ^ 2) x :=
            coordDeriv_add j ((differentiableAt_const (1 : ℝ)).add hd0sq) hd1sq
        _ = 0 + 0 := by rw [hadd1, hc1]
        _ = 0 := by ring
    have hinv_diff : DifferentiableAt ℝ (fun s : ℝ ↦ (Real.sqrt s)⁻¹) (g x) :=
      ((differentiableAt_id.sqrt (by simp [hg_val])).inv (by simp [hg_val]))
    have hc : ((fun s : ℝ ↦ (Real.sqrt s)⁻¹) ∘ g) = N := rfl
    have hfN := hinv_diff.hasDerivAt.comp_hasFDerivAt x hg_diff.hasFDerivAt
    rw [coordDeriv_apply, ← hc, hfN.fderiv, smul_apply, smul_eq_mul, ← coordDeriv_apply, hgdj,
      mul_zero]
  have hN_diff : DifferentiableAt ℝ N x :=
    (hg_diff.sqrt (by rw [hg_val]; norm_num)).inv (by rw [hg_val]; norm_num)
  have hw_diff : DifferentiableAt ℝ w x :=
    differentiableAt_pi.mpr fun k ↦ by
      fin_cases k <;> [exact hd0.neg; exact hd1.neg; exact differentiableAt_const 1]
  have hcd_n (j : Fin 2) :
      coordDeriv j (heightGraphNormal h) x =
        ![-coordDeriv j (coordDeriv 0 h) x, -coordDeriv j (coordDeriv 1 h) x, 0] := by
    have hfun : heightGraphNormal h = fun y ↦ N y • w y := by
      ext y k; simp [heightGraphNormal_apply, N, g, w]
    rw [hfun, coordDeriv_smul j hN_diff hw_diff]
    have hNx : N x = 1 := by simp [N, hg_val]
    rw [hNj j, zero_smul, zero_add, hNx, one_smul]
    ext k; rw [← coordDeriv_pi_apply j hw_diff k]
    fin_cases k
    · change coordDeriv j (fun y ↦ -coordDeriv 0 h y) x = _
      rw [coordDeriv_neg]; rfl
    · change coordDeriv j (fun y ↦ -coordDeriv 1 h y) x = _
      rw [coordDeriv_neg]; rfl
    · change coordDeriv j (fun _ : Vec2R ↦ (1 : ℝ)) x = _
      rw [coordDeriv_const]; rfl
  rw [solidAngleDensity_apply, hcd_n 0, hcd_n 1]
  simp only [heightGraphNormal_apply, h0, h1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Real.sqrt_one, inv_one, one_smul, neg_zero, dotProduct, cross_apply,
    Fin.sum_univ_three, Matrix.cons_val]; ring

private lemma coordDeriv_unit_self_dot_eq_zero {e : Vec2R → Vec3R} {x : Vec2R}
    (he : DifferentiableAt ℝ e x) (hunit : ∀ᶠ y in 𝓝 x, e y ⬝ᵥ e y = 1) (j : Fin 2) :
    e x ⬝ᵥ coordDeriv j e x = 0 := by
  have h0 : coordDeriv j (fun y ↦ e y ⬝ᵥ e y) x = 0 := by
    rw [coordDeriv_congr_nhds j hunit, coordDeriv_apply]; simp
  rw [coordDeriv_dotProduct3 j he he, dotProduct_comm (coordDeriv j e x) (e x)] at h0; linarith

/-- For a locally orthonormal tangent frame $(e_1, e_2)$, the surface spin connection
$A_j = e_1 \cdot \partial_j e_2$ is antisymmetric: $A_j = -e_2 \cdot \partial_j e_1$. -/
theorem surfaceSpinConnection_eq_neg_dot_coordDeriv {e₁ e₂ : Vec2R → Vec3R} {x : Vec2R}
    (he₁ : DifferentiableAt ℝ e₁ x) (he₂ : DifferentiableAt ℝ e₂ x)
    (horth : ∀ᶠ y in 𝓝 x, e₁ y ⬝ᵥ e₂ y = 0) (j : Fin 2) :
    surfaceSpinConnection e₁ e₂ j x = -(e₂ x ⬝ᵥ coordDeriv j e₁ x) := by
  have h0 : coordDeriv j (fun y ↦ e₁ y ⬝ᵥ e₂ y) x = 0 := by
    rw [coordDeriv_congr_nhds j horth, coordDeriv_apply]; simp
  rw [coordDeriv_dotProduct3 j he₁ he₂, dotProduct_comm (coordDeriv j e₁ x) (e₂ x)] at h0
  rw [surfaceSpinConnection_apply]; linarith

lemma coordDeriv_frame_normal {e₁ e₂ : Vec2R → Vec3R} {x : Vec2R}
    (he₁ : DifferentiableAt ℝ e₁ x) (he₂ : DifferentiableAt ℝ e₂ x)
    (h11 : ∀ᶠ y in 𝓝 x, e₁ y ⬝ᵥ e₁ y = 1) (h22 : ∀ᶠ y in 𝓝 x, e₂ y ⬝ᵥ e₂ y = 1)
    (h12 : ∀ᶠ y in 𝓝 x, e₁ y ⬝ᵥ e₂ y = 0) (j : Fin 2) :
    coordDeriv j (fun y ↦ e₁ y ⨯₃ e₂ y) x =
      -((e₁ x ⨯₃ e₂ x) ⬝ᵥ coordDeriv j e₁ x) • e₁ x -
        ((e₁ x ⨯₃ e₂ x) ⬝ᵥ coordDeriv j e₂ x) • e₂ x := by
  have h11x := h11.self_of_nhds; have h22x := h22.self_of_nhds; have h12x := h12.self_of_nhds
  have hex1 := frame_vec_expand h11x h22x h12x (coordDeriv j e₁ x)
  have hex2 := frame_vec_expand h11x h22x h12x (coordDeriv j e₂ x)
  rw [coordDeriv_unit_self_dot_eq_zero he₁ h11 j, zero_smul, zero_add] at hex1
  rw [coordDeriv_unit_self_dot_eq_zero he₂ h22 j, zero_smul, add_zero] at hex2
  have he1n : e₁ x ⨯₃ (e₁ x ⨯₃ e₂ x) = -e₂ x := by
    rw [← cross_anticomm, frame_cross_n_e1 h11x h12x]
  rw [coordDeriv_crossProduct j he₁ he₂]
  conv_lhs => rw [hex1, hex2]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, cross_self, smul_zero,
    zero_add, frame_cross_n_e2 h22x h12x, he1n, smul_neg, sub_eq_add_neg, neg_smul]

/-- First identity in the spin-connection flux chain: the solid-angle density of
$n = e_1 \times e_2$ equals $(n \cdot \partial_1 e_2)(n \cdot \partial_0 e_1) -
(n \cdot \partial_1 e_1)(n \cdot \partial_0 e_2)$. -/
theorem solidAngleDensity_cross_eq_normal_proj {e₁ e₂ : Vec2R → Vec3R} {x : Vec2R}
    (he₁ : DifferentiableAt ℝ e₁ x) (he₂ : DifferentiableAt ℝ e₂ x)
    (h11 : ∀ᶠ y in 𝓝 x, e₁ y ⬝ᵥ e₁ y = 1) (h22 : ∀ᶠ y in 𝓝 x, e₂ y ⬝ᵥ e₂ y = 1)
    (h12 : ∀ᶠ y in 𝓝 x, e₁ y ⬝ᵥ e₂ y = 0) :
    let n : Vec2R → Vec3R := fun y ↦ e₁ y ⨯₃ e₂ y
    solidAngleDensity n x =
      (n x ⬝ᵥ coordDeriv 1 e₂ x) * (n x ⬝ᵥ coordDeriv 0 e₁ x) -
        (n x ⬝ᵥ coordDeriv 1 e₁ x) * (n x ⬝ᵥ coordDeriv 0 e₂ x) := by
  intro n
  have hnn : n x ⬝ᵥ n x = 1 :=
    frame_cross_dot_self h11.self_of_nhds h22.self_of_nhds h12.self_of_nhds
  have h12c : e₁ x ⨯₃ e₂ x = n x := rfl
  have h21c : e₂ x ⨯₃ e₁ x = -n x := by
    rw [← neg_inj, neg_neg, cross_anticomm]
  rw [solidAngleDensity_apply, coordDeriv_frame_normal he₁ he₂ h11 h22 h12 0,
    coordDeriv_frame_normal he₁ he₂ h11 h22 h12 1]
  simp only [sub_eq_add_neg, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
    map_smul, LinearMap.smul_apply, cross_self, smul_zero, neg_zero, add_zero, zero_add,
    h12c, h21c, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul, hnn]
  ring

/-- Second identity in the spin-connection flux chain: the solid-angle density of
$n = e_1 \times e_2$ equals
$\partial_0 e_1 \cdot \partial_1 e_2 - \partial_1 e_1 \cdot \partial_0 e_2$. -/
theorem solidAngleDensity_cross_eq_coordDeriv_dot {e₁ e₂ : Vec2R → Vec3R} {x : Vec2R}
    (he₁ : DifferentiableAt ℝ e₁ x) (he₂ : DifferentiableAt ℝ e₂ x)
    (h11 : ∀ᶠ y in 𝓝 x, e₁ y ⬝ᵥ e₁ y = 1) (h22 : ∀ᶠ y in 𝓝 x, e₂ y ⬝ᵥ e₂ y = 1)
    (h12 : ∀ᶠ y in 𝓝 x, e₁ y ⬝ᵥ e₂ y = 0) :
    solidAngleDensity (fun y ↦ e₁ y ⨯₃ e₂ y) x =
      coordDeriv 0 e₁ x ⬝ᵥ coordDeriv 1 e₂ x - coordDeriv 1 e₁ x ⬝ᵥ coordDeriv 0 e₂ x := by
  have hdot (i j : Fin 2) : coordDeriv i e₁ x ⬝ᵥ coordDeriv j e₂ x =
      ((e₁ x ⨯₃ e₂ x) ⬝ᵥ coordDeriv i e₁ x) * ((e₁ x ⨯₃ e₂ x) ⬝ᵥ coordDeriv j e₂ x) := by
    rw [frame_dot_expand h11.self_of_nhds h22.self_of_nhds h12.self_of_nhds,
      coordDeriv_unit_self_dot_eq_zero he₁ h11 i, coordDeriv_unit_self_dot_eq_zero he₂ h22 j]
    ring
  rw [solidAngleDensity_cross_eq_normal_proj he₁ he₂ h11 h22 h12, hdot 0 1, hdot 1 0]; ring

/-- Third identity in the spin-connection flux chain: the solid-angle density of
$n = e_1 \times e_2$ equals the curl $\partial_0 A_1 - \partial_1 A_0$ of the surface spin
connection $A_j = e_1 \cdot \partial_j e_2$. -/
theorem solidAngleDensity_cross_eq_spinConnection_curl {e₁ e₂ : Vec2R → Vec3R} {x : Vec2R}
    (he₁ : DifferentiableAt ℝ e₁ x) (he₂ : ContDiffAt ℝ 2 e₂ x)
    (h11 : ∀ᶠ y in 𝓝 x, e₁ y ⬝ᵥ e₁ y = 1) (h22 : ∀ᶠ y in 𝓝 x, e₂ y ⬝ᵥ e₂ y = 1)
    (h12 : ∀ᶠ y in 𝓝 x, e₁ y ⬝ᵥ e₂ y = 0) :
    solidAngleDensity (fun y ↦ e₁ y ⨯₃ e₂ y) x =
      coordDeriv 0 (surfaceSpinConnection e₁ e₂ 1) x -
        coordDeriv 1 (surfaceSpinConnection e₁ e₂ 0) x := by
  rw [solidAngleDensity_cross_eq_coordDeriv_dot he₁ (he₂.differentiableAt two_ne_zero) h11 h22 h12,
    surfaceSpinConnection_def, surfaceSpinConnection_def,
    coordDeriv_dotProduct3 0 he₁ (differentiableAt_coordDeriv_of_contDiffAt 1 he₂),
    coordDeriv_dotProduct3 1 he₁ (differentiableAt_coordDeriv_of_contDiffAt 0 he₂),
    coordDeriv_comm 0 1 he₂]
  ring

/-! #### Canonical Manifold Bridges: Gauss-Bonnet, Poincaré-Hopf, and Hairy Ball -/

/-- Specialization of the Chern-Gauss-Bonnet theorem (`TauCeti.chernGaussBonnet_euclidean`) to
closed orientable smooth Riemannian surfaces ($r = 1$). -/
theorem surface_chernGaussBonnet
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡 2) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M ↦ TangentSpace (𝓡 2) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) (fun x : M ↦ TangentSpace (𝓡 2) x)]
    (o : TauCeti.Manifold.Orientation (𝓡 2) M (Fin 2)) :
    ∫ x, TauCeti.chernGaussBonnetDensity (𝓡 2) M 1
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) x ∂TauCeti.riemannianVolume (𝓡 2) M =
      (TauCeti.deRhamEulerChar (𝓡 2) M : ℝ) :=
  TauCeti.chernGaussBonnet_euclidean (r := 1) le_rfl o
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))

/-- On the unit round $2$-sphere $S^2 \subset \mathbb{R}^3$, the Chern-Gauss-Bonnet density is
identically $(2\pi)^{-1}$ and both the de Rham and cellular Euler characteristics equal $2$. -/
theorem sphere_two_gaussBonnet (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    TauCeti.chernGaussBonnetDensity (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 1
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) x = 1 / (2 * Real.pi) ∧
      TauCeti.deRhamEulerChar (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 2 ∧
      TauCeti.eulerChar (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 2 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 * 1 + 1) :=
    ⟨finrank_euclideanSpace_fin (𝕜 := ℝ)⟩
  refine ⟨TauCeti.chernGaussBonnetDensity_sphere_two x,
    TauCeti.deRhamEulerChar_sphere_even (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (by decide)
      (by decide), ?_⟩
  rw [TauCeti.eulerChar_sphere (n := 2) (finrank_euclideanSpace_fin (𝕜 := ℝ))]; norm_num

/-- The two-dimensional torus $(\mathbb{R} / 2\pi\mathbb{Z})^2$ has Euler characteristic $0$. -/
theorem torus_two_eulerChar :
    have : NeZero (2 * Real.pi) := ⟨mul_ne_zero two_ne_zero Real.pi_ne_zero⟩
    TauCeti.eulerChar (Fin 2 → AddCircle (2 * Real.pi)) = 0 := by
  have : NeZero (2 * Real.pi) := ⟨mul_ne_zero two_ne_zero Real.pi_ne_zero⟩
  exact TauCeti.eulerChar_torus (ι := Fin 2) (fun _ ↦ 2 * Real.pi)

/-- Specialization of the Poincaré-Hopf theorem (`PoincareHopf.sum_vectorFieldIndex_eq_eulerChar`)
to compact smooth boundaryless surfaces ($\dim M = 2$). -/
theorem surface_poincareHopf
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : finrank ℝ E = 2) {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) (hZ : {x | v x = 0}.Finite) :
    have : TauCeti.FiniteCWType M := TauCeti.FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    ∑ z ∈ hZ.toFinset, PoincareHopf.vectorFieldIndex (n := 1) hE hv z = TauCeti.eulerChar M :=
  PoincareHopf.sum_vectorFieldIndex_eq_eulerChar (n := 1) hE hv hZ

/-- Hairy Ball theorem on $S^2$: every continuous tangent vector field on the unit $2$-sphere
vanishes at some point. -/
theorem sphere_two_hairyBall
    {v : (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → TangentSpace (𝓡 2) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) x (v x)) :
    ∃ x, v x = 0 :=
  PoincareHopf.exists_eq_zero_sphere_even 1 le_rfl hv

/-- A compact connected smooth boundaryless surface admits a continuous nowhere-vanishing tangent
vector field if and only if its Euler characteristic is zero. -/
theorem surface_nowhereVanishing_vectorField_iff_eulerChar_zero
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : finrank ℝ E = 2) {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [ConnectedSpace M] :
    (∃ v : (x : M) → TangentSpace 𝓘(ℝ, E) x,
        (Continuous fun x ↦ TotalSpace.mk' E x (v x)) ∧ ∀ x : M, v x ≠ 0) ↔
      have : TauCeti.FiniteCWType M := TauCeti.FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
      TauCeti.eulerChar M = 0 :=
  PoincareHopf.exists_continuous_vectorField_ne_zero_iff_eulerChar_eq_zero hE

/-! #### Explicit Torus and Sphere Surface-Frame Example -/

/-- Parameterization of the torus-to-sphere family
$r(x_1, x_2) = (R + a \sin x_1)(\cos x_2\,e_x + \sin x_2\,e_y) + a \cos x_1\,e_z$. -/
noncomputable def torusSphereParam (R a : ℝ) (x : Vec2R) : Vec3R :=
  ![(R + a * Real.sin (x 0)) * Real.cos (x 1), (R + a * Real.sin (x 0)) * Real.sin (x 1),
    a * Real.cos (x 0)]

lemma torusSphereParam_def (R a : ℝ) : torusSphereParam R a = fun x ↦
    ![(R + a * Real.sin (x 0)) * Real.cos (x 1), (R + a * Real.sin (x 0)) * Real.sin (x 1),
      a * Real.cos (x 0)] := by rfl

@[simp, grind =]
lemma torusSphereParam_apply (R a : ℝ) (x : Vec2R) : torusSphereParam R a x =
    ![(R + a * Real.sin (x 0)) * Real.cos (x 1), (R + a * Real.sin (x 0)) * Real.sin (x 1),
      a * Real.cos (x 0)] := by rfl

/-- First orthonormal tangent vector $e_1(x_1, x_2) = (-\sin x_2, \cos x_2, 0)$ for the
torus/sphere family. -/
noncomputable def torusSphereFrame1 (x : Vec2R) : Vec3R :=
  ![-Real.sin (x 1), Real.cos (x 1), 0]

lemma torusSphereFrame1_def :
    torusSphereFrame1 = fun x : Vec2R ↦ ![-Real.sin (x 1), Real.cos (x 1), 0] := by rfl

@[simp] lemma torusSphereFrame1_zero (x : Vec2R) : torusSphereFrame1 x 0 = -Real.sin (x 1) := by rfl
@[simp] lemma torusSphereFrame1_one (x : Vec2R) : torusSphereFrame1 x 1 = Real.cos (x 1) := by rfl
@[simp] lemma torusSphereFrame1_two (x : Vec2R) : torusSphereFrame1 x 2 = 0 := by rfl

/-- Second orthonormal tangent vector
$e_2(x_1, x_2) = (\cos x_1 \cos x_2, \cos x_1 \sin x_2, -\sin x_1)$ for the torus/sphere
family. -/
noncomputable def torusSphereFrame2 (x : Vec2R) : Vec3R :=
  ![Real.cos (x 0) * Real.cos (x 1), Real.cos (x 0) * Real.sin (x 1), -Real.sin (x 0)]

lemma torusSphereFrame2_def : torusSphereFrame2 = fun x : Vec2R ↦
    ![Real.cos (x 0) * Real.cos (x 1), Real.cos (x 0) * Real.sin (x 1), -Real.sin (x 0)] := by rfl

@[simp]
lemma torusSphereFrame2_zero (x : Vec2R) :
    torusSphereFrame2 x 0 = Real.cos (x 0) * Real.cos (x 1) := by rfl
@[simp]
lemma torusSphereFrame2_one (x : Vec2R) :
    torusSphereFrame2 x 1 = Real.cos (x 0) * Real.sin (x 1) := by rfl
@[simp]
lemma torusSphereFrame2_two (x : Vec2R) : torusSphereFrame2 x 2 = -Real.sin (x 0) := by rfl

/-- The explicit torus/sphere tangent frame `(torusSphereFrame1, torusSphereFrame2)` is
orthonormal everywhere. -/
theorem torusSphereFrame_orthonormal (x : Vec2R) :
    torusSphereFrame1 x ⬝ᵥ torusSphereFrame1 x = 1 ∧
      torusSphereFrame2 x ⬝ᵥ torusSphereFrame2 x = 1 ∧
      torusSphereFrame1 x ⬝ᵥ torusSphereFrame2 x = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_three, torusSphereFrame1_zero, torusSphereFrame1_one,
      torusSphereFrame1_two]
    linear_combination Real.sin_sq_add_cos_sq (x 1)
  · simp only [dotProduct, Fin.sum_univ_three, torusSphereFrame2_zero, torusSphereFrame2_one,
      torusSphereFrame2_two]
    linear_combination
      Real.cos (x 0) ^ 2 * Real.cos_sq_add_sin_sq (x 1) + Real.cos_sq_add_sin_sq (x 0)
  · simp only [dotProduct, Fin.sum_univ_three, torusSphereFrame1_zero, torusSphereFrame1_one,
      torusSphereFrame1_two, torusSphereFrame2_zero, torusSphereFrame2_one, torusSphereFrame2_two]
    ring

private lemma differentiableAt_torusSphereFrame2 (x : Vec2R) :
    DifferentiableAt ℝ torusSphereFrame2 x := by
  let p (j : Fin 2) : Vec2R →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j
  refine differentiableAt_pi.mpr fun k ↦ ?_; fin_cases k
  · exact ((p 0).differentiableAt.cos.mul (p 1).differentiableAt.cos).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [torusSphereFrame2_zero, p])
  · exact ((p 0).differentiableAt.cos.mul (p 1).differentiableAt.sin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [torusSphereFrame2_one, p])
  · exact (p 0).differentiableAt.sin.neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [torusSphereFrame2_two, p])

/-- The $x_1$-component of the spin connection for the explicit torus/sphere frame vanishes
identically: $A_1(x) = 0$. -/
theorem surfaceSpinConnection_torusSphereFrame_zero (x : Vec2R) :
    surfaceSpinConnection torusSphereFrame1 torusSphereFrame2 0 x = 0 := by
  have hd : coordDeriv 0 torusSphereFrame2 x =
      ![-Real.sin (x 0) * Real.cos (x 1), -Real.sin (x 0) * Real.sin (x 1), -Real.cos (x 0)] := by
    have hd_all := differentiableAt_torusSphereFrame2 x
    let p0 : Vec2R →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    let p1 : Vec2R →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    have hp0d : DifferentiableAt ℝ (fun y : Vec2R ↦ y 0) x := p0.differentiableAt
    have hp1d : DifferentiableAt ℝ (fun y : Vec2R ↦ y 1) x := p1.differentiableAt
    have hpx (i j : Fin 2) : coordDeriv i (fun y : Vec2R ↦ y j) x = if j = i then 1 else 0 :=
      coordDeriv_comp_proj i j x (hasDerivAt_id (x j))
    ext k; rw [← coordDeriv_pi_apply 0 hd_all k]; fin_cases k
    · change coordDeriv 0 (fun y ↦ Real.cos (y 0) * Real.cos (y 1)) x = _
      rw [coordDeriv_mul_real 0 hp0d.cos hp1d.cos, coordDeriv_cos 0 hp0d, coordDeriv_cos 0 hp1d,
        hpx 0 0, hpx 0 1]; simp
    · change coordDeriv 0 (fun y ↦ Real.cos (y 0) * Real.sin (y 1)) x = _
      rw [coordDeriv_mul_real 0 hp0d.cos hp1d.sin, coordDeriv_cos 0 hp0d, coordDeriv_sin 0 hp1d,
        hpx 0 0, hpx 0 1]; simp
    · change coordDeriv 0 (fun y ↦ -Real.sin (y 0)) x = _
      rw [coordDeriv_neg, coordDeriv_sin 0 hp0d, hpx 0 0]; simp
  rw [surfaceSpinConnection_apply, hd]
  simp only [dotProduct, Fin.sum_univ_three, torusSphereFrame1_zero, torusSphereFrame1_one,
    torusSphereFrame1_two, Matrix.cons_val]; ring

/-- The $x_2$-component of the spin connection for the explicit torus/sphere frame equals
$A_2(x) = \cos(x_1)$. -/
theorem surfaceSpinConnection_torusSphereFrame_one (x : Vec2R) :
    surfaceSpinConnection torusSphereFrame1 torusSphereFrame2 1 x = Real.cos (x 0) := by
  have hd : coordDeriv 1 torusSphereFrame2 x =
      ![-Real.cos (x 0) * Real.sin (x 1), Real.cos (x 0) * Real.cos (x 1), 0] := by
    have hd_all := differentiableAt_torusSphereFrame2 x
    let p0 : Vec2R →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    let p1 : Vec2R →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    have hp0d : DifferentiableAt ℝ (fun y : Vec2R ↦ y 0) x := p0.differentiableAt
    have hp1d : DifferentiableAt ℝ (fun y : Vec2R ↦ y 1) x := p1.differentiableAt
    have hpx (i j : Fin 2) : coordDeriv i (fun y : Vec2R ↦ y j) x = if j = i then 1 else 0 :=
      coordDeriv_comp_proj i j x (hasDerivAt_id (x j))
    ext k; rw [← coordDeriv_pi_apply 1 hd_all k]; fin_cases k
    · change coordDeriv 1 (fun y ↦ Real.cos (y 0) * Real.cos (y 1)) x = _
      rw [coordDeriv_mul_real 1 hp0d.cos hp1d.cos, coordDeriv_cos 1 hp0d, coordDeriv_cos 1 hp1d,
        hpx 1 0, hpx 1 1]; simp
    · change coordDeriv 1 (fun y ↦ Real.cos (y 0) * Real.sin (y 1)) x = _
      rw [coordDeriv_mul_real 1 hp0d.cos hp1d.sin, coordDeriv_cos 1 hp0d, coordDeriv_sin 1 hp1d,
        hpx 1 0, hpx 1 1]; simp
    · change coordDeriv 1 (fun y ↦ -Real.sin (y 0)) x = _
      rw [coordDeriv_neg, coordDeriv_sin 1 hp0d, hpx 1 0]; simp
  rw [surfaceSpinConnection_apply, hd]
  simp only [dotProduct, Fin.sum_univ_three, torusSphereFrame1_zero, torusSphereFrame1_one,
    torusSphereFrame1_two, Matrix.cons_val]
  linear_combination Real.cos (x 0) * Real.sin_sq_add_cos_sq (x 1)

private lemma torusSphereFrame_spinConnection_curl (x : Vec2R) :
    coordDeriv 0 (surfaceSpinConnection torusSphereFrame1 torusSphereFrame2 1) x -
      coordDeriv 1 (surfaceSpinConnection torusSphereFrame1 torusSphereFrame2 0) x =
        -Real.sin (x 0) := by
  have h0 : surfaceSpinConnection torusSphereFrame1 torusSphereFrame2 0 = fun _ ↦ 0 :=
    funext surfaceSpinConnection_torusSphereFrame_zero
  have h1 : surfaceSpinConnection torusSphereFrame1 torusSphereFrame2 1 = fun y ↦ Real.cos (y 0) :=
    funext surfaceSpinConnection_torusSphereFrame_one
  rw [h0, h1]
  have hd1 : coordDeriv 0 (fun y : Vec2R ↦ Real.cos (y 0)) x = -Real.sin (x 0) := by
    let p0 : Vec2R →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    have hpx : coordDeriv 0 (fun y : Vec2R ↦ y 0) x = 1 := by
      simpa using coordDeriv_comp_proj 0 0 x (hasDerivAt_id (x 0))
    have hp0d : DifferentiableAt ℝ (fun y : Vec2R ↦ y 0) x := p0.differentiableAt
    rw [coordDeriv_cos 0 hp0d, hpx, mul_one]
  have hd0 : coordDeriv 1 (fun _ : Vec2R ↦ (0 : ℝ)) x = 0 := coordDeriv_const 1 0 x
  rw [hd1, hd0, sub_zero]

/-- On the torus parameter rectangle $[0, 2\pi] \times [0, 2\pi]$, the spin-connection curl
integral vanishes identically, yielding Euler characteristic $0$. -/
theorem integral_torus_spinConnection_curl :
    ∫ x₁ in (0 : ℝ)..(2 * Real.pi), ∫ x₂ in (0 : ℝ)..(2 * Real.pi),
      (coordDeriv 0 (surfaceSpinConnection torusSphereFrame1 torusSphereFrame2 1) ![x₁, x₂] -
        coordDeriv 1 (surfaceSpinConnection torusSphereFrame1 torusSphereFrame2 0) ![x₁, x₂]) =
      0 := by
  simp only [torusSphereFrame_spinConnection_curl, Matrix.cons_val_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ 2 * Real.pi * Real.cos t) (-(2 * Real.pi * Real.sin x)) x := fun x _ ↦ by
    simpa [mul_neg] using (Real.hasDerivAt_cos x).const_mul (2 * Real.pi)
  have hint : IntervalIntegrable (fun x : ℝ ↦ -(2 * Real.pi * Real.sin x)) volume 0 (2 * Real.pi) :=
    ((Real.continuous_sin.const_mul (2 * Real.pi)).neg).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; simp

/-- On the sphere ($R = 0$), the two polar boundary-defect line integrals of $A_2 = \cos x_1$
at $x_1 = 0$ and $x_1 = \pi$ sum to $2 \cdot (2\pi)$, giving $\chi(S^2) = 2$. -/
theorem sphere_eulerChar_boundary_line_integral :
    (2 * Real.pi)⁻¹ *
      ((∫ x₂ in (0 : ℝ)..(2 * Real.pi),
          surfaceSpinConnection torusSphereFrame1 torusSphereFrame2 1 ![0, x₂]) +
        (∫ x₂ in (2 * Real.pi)..(0 : ℝ),
          surfaceSpinConnection torusSphereFrame1 torusSphereFrame2 1 ![Real.pi, x₂])) = 2 := by
  simp only [surfaceSpinConnection_torusSphereFrame_one, Matrix.cons_val_zero, Real.cos_zero,
    Real.cos_pi, intervalIntegral.integral_const, sub_zero, zero_sub, smul_eq_mul, mul_one,
    mul_neg, neg_neg]
  field_simp [Real.pi_ne_zero]; ring

/-- The literal tangent-vector order `(torusSphereFrame1, torusSphereFrame2)` from
 ($e_1 = \hat{\phi}, e_2 = \hat{\theta}$) is left-handed relative
to the outward unit normal `sphericalNormal`: $e_1 \times e_2 = -n$. -/
theorem torusSphereFrame_cross_eq_neg_sphericalNormal (x : Vec2R) :
    torusSphereFrame1 x ⨯₃ torusSphereFrame2 x = -sphericalNormal (x 0) (x 1) := by
  ext k
  fin_cases k <;>
    simp only [cross_apply, Pi.neg_apply, torusSphereFrame1_zero, torusSphereFrame1_one,
      torusSphereFrame1_two, torusSphereFrame2_zero, torusSphereFrame2_one,
      torusSphereFrame2_two, sphericalNormal_zero, sphericalNormal_one, sphericalNormal_two,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · ring
  · ring
  · linear_combination -Real.cos (x 0) * Real.sin_sq_add_cos_sq (x 1)

/-- With the positive orientation prefactor $+(2\pi)^{-1}$ of
, the literal left-handed frame
`(torusSphereFrame1, torusSphereFrame2)` from  yields $-2$ rather than
$+2$ over $[0, \pi] \times [0, 2\pi]$. -/
theorem sphere_eulerChar_curvature_integral_orig_neg :
    (2 * Real.pi)⁻¹ *
      (∫ x₁ in (0 : ℝ)..Real.pi, ∫ x₂ in (0 : ℝ)..(2 * Real.pi),
        (coordDeriv 0 (surfaceSpinConnection torusSphereFrame1 torusSphereFrame2 1) ![x₁, x₂] -
          coordDeriv 1 (surfaceSpinConnection torusSphereFrame1 torusSphereFrame2 0) ![x₁, x₂])) =
      -2 := by
  simp only [torusSphereFrame_spinConnection_curl, Matrix.cons_val_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t ↦ 2 * Real.pi * Real.cos t) (-(2 * Real.pi * Real.sin x)) x := fun x _ ↦ by
    simpa [mul_neg] using (Real.hasDerivAt_cos x).const_mul (2 * Real.pi)
  have hint : IntervalIntegrable (fun x : ℝ ↦ -(2 * Real.pi * Real.sin x)) volume 0 Real.pi :=
    ((Real.continuous_sin.const_mul (2 * Real.pi)).neg).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Real.cos_pi, Real.cos_zero, mul_neg, mul_one]
  field_simp [Real.pi_ne_zero]; ring

/-- Right-handed first orthonormal tangent vector
$e_1'(x_1, x_2) = e_2(x_1, x_2) = (\cos x_1 \cos x_2, \cos x_1 \sin x_2, -\sin x_1)$
satisfying $e_1' \times e_2' = +n$. -/
noncomputable def torusSphereFramePos1 (x : Vec2R) : Vec3R := torusSphereFrame2 x

lemma torusSphereFramePos1_def : torusSphereFramePos1 = torusSphereFrame2 := by rfl

@[simp]
lemma torusSphereFramePos1_zero (x : Vec2R) :
    torusSphereFramePos1 x 0 = Real.cos (x 0) * Real.cos (x 1) := by rfl
@[simp]
lemma torusSphereFramePos1_one (x : Vec2R) :
    torusSphereFramePos1 x 1 = Real.cos (x 0) * Real.sin (x 1) := by rfl
@[simp]
lemma torusSphereFramePos1_two (x : Vec2R) :
    torusSphereFramePos1 x 2 = -Real.sin (x 0) := by rfl

/-- Right-handed second orthonormal tangent vector
$e_2'(x_1, x_2) = e_1(x_1, x_2) = (-\sin x_2, \cos x_2, 0)$
satisfying $e_1' \times e_2' = +n$. -/
noncomputable def torusSphereFramePos2 (x : Vec2R) : Vec3R := torusSphereFrame1 x

lemma torusSphereFramePos2_def : torusSphereFramePos2 = torusSphereFrame1 := by rfl

@[simp]
lemma torusSphereFramePos2_zero (x : Vec2R) :
    torusSphereFramePos2 x 0 = -Real.sin (x 1) := by rfl
@[simp]
lemma torusSphereFramePos2_one (x : Vec2R) :
    torusSphereFramePos2 x 1 = Real.cos (x 1) := by rfl
@[simp]
lemma torusSphereFramePos2_two (x : Vec2R) :
    torusSphereFramePos2 x 2 = 0 := by rfl

/-- The right-handed torus/sphere tangent frame `(torusSphereFramePos1, torusSphereFramePos2)` is
orthonormal everywhere. -/
theorem torusSphereFramePos_orthonormal (x : Vec2R) :
    torusSphereFramePos1 x ⬝ᵥ torusSphereFramePos1 x = 1 ∧
      torusSphereFramePos2 x ⬝ᵥ torusSphereFramePos2 x = 1 ∧
      torusSphereFramePos1 x ⬝ᵥ torusSphereFramePos2 x = 0 := by
  obtain ⟨h11, h22, h12⟩ := torusSphereFrame_orthonormal x
  exact ⟨h22, h11, (dotProduct_comm _ _).trans h12⟩

/-- The right-handed torus/sphere tangent frame satisfies :
$e_1' \times e_2' = +n$. -/
theorem torusSphereFramePos_cross_eq_sphericalNormal (x : Vec2R) :
    torusSphereFramePos1 x ⨯₃ torusSphereFramePos2 x = sphericalNormal (x 0) (x 1) := by
  have h : torusSphereFramePos1 x ⨯₃ torusSphereFramePos2 x =
      -(torusSphereFrame1 x ⨯₃ torusSphereFrame2 x) := by
    rw [torusSphereFramePos1_def, torusSphereFramePos2_def, ← cross_anticomm]
  rw [h, torusSphereFrame_cross_eq_neg_sphericalNormal, neg_neg]

private lemma differentiableAt_torusSphereFramePos2 (x : Vec2R) :
    DifferentiableAt ℝ torusSphereFramePos2 x := by
  let p1 : Vec2R →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  refine differentiableAt_pi.mpr fun k ↦ ?_; fin_cases k
  · exact p1.differentiableAt.sin.neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [torusSphereFramePos2_zero, p1])
  · exact p1.differentiableAt.cos.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [torusSphereFramePos2_one, p1])
  · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [torusSphereFramePos2_two])

/-- The $x_1$-component of the spin connection for the right-handed torus/sphere frame vanishes
identically: $A_1'(x) = 0$. -/
theorem surfaceSpinConnection_torusSphereFramePos_zero (x : Vec2R) :
    surfaceSpinConnection torusSphereFramePos1 torusSphereFramePos2 0 x = 0 := by
  have hd : coordDeriv 0 torusSphereFramePos2 x = 0 := by
    have hd_all := differentiableAt_torusSphereFramePos2 x
    let p1 : Vec2R →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    have hp1d : DifferentiableAt ℝ (fun y : Vec2R ↦ y 1) x := p1.differentiableAt
    have hpx : coordDeriv 0 (fun y : Vec2R ↦ y 1) x = 0 := by
      simpa using coordDeriv_comp_proj 0 1 x (hasDerivAt_id (x 1))
    ext k; rw [← coordDeriv_pi_apply 0 hd_all k]; fin_cases k
    · change coordDeriv 0 (fun y ↦ -Real.sin (y 1)) x = 0
      rw [coordDeriv_neg, coordDeriv_sin 0 hp1d, hpx]; simp
    · change coordDeriv 0 (fun y ↦ Real.cos (y 1)) x = 0
      rw [coordDeriv_cos 0 hp1d, hpx]; simp
    · change coordDeriv 0 (fun _ : Vec2R ↦ (0 : ℝ)) x = 0
      exact coordDeriv_const 0 0 x
  rw [surfaceSpinConnection_apply, hd, dotProduct_zero]

/-- The $x_2$-component of the spin connection for the right-handed torus/sphere frame equals
$A_2'(x) = -\cos(x_1)$. -/
theorem surfaceSpinConnection_torusSphereFramePos_one (x : Vec2R) :
    surfaceSpinConnection torusSphereFramePos1 torusSphereFramePos2 1 x = -Real.cos (x 0) := by
  have hd : coordDeriv 1 torusSphereFramePos2 x = ![-Real.cos (x 1), -Real.sin (x 1), 0] := by
    have hd_all := differentiableAt_torusSphereFramePos2 x
    let p1 : Vec2R →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    have hp1d : DifferentiableAt ℝ (fun y : Vec2R ↦ y 1) x := p1.differentiableAt
    have hpx : coordDeriv 1 (fun y : Vec2R ↦ y 1) x = 1 := by
      simpa using coordDeriv_comp_proj 1 1 x (hasDerivAt_id (x 1))
    ext k; rw [← coordDeriv_pi_apply 1 hd_all k]; fin_cases k
    · change coordDeriv 1 (fun y ↦ -Real.sin (y 1)) x = _
      rw [coordDeriv_neg, coordDeriv_sin 1 hp1d, hpx]; simp
    · change coordDeriv 1 (fun y ↦ Real.cos (y 1)) x = _
      rw [coordDeriv_cos 1 hp1d, hpx]; simp
    · change coordDeriv 1 (fun _ : Vec2R ↦ (0 : ℝ)) x = _
      rw [coordDeriv_const]; rfl
  rw [surfaceSpinConnection_apply, hd]
  simp only [dotProduct, Fin.sum_univ_three, torusSphereFramePos1_zero, torusSphereFramePos1_one,
    torusSphereFramePos1_two, Matrix.cons_val]
  linear_combination -Real.cos (x 0) * Real.cos_sq_add_sin_sq (x 1)

private lemma torusSphereFramePos_spinConnection_curl (x : Vec2R) :
    coordDeriv 0 (surfaceSpinConnection torusSphereFramePos1 torusSphereFramePos2 1) x -
      coordDeriv 1 (surfaceSpinConnection torusSphereFramePos1 torusSphereFramePos2 0) x =
        Real.sin (x 0) := by
  have h0 : surfaceSpinConnection torusSphereFramePos1 torusSphereFramePos2 0 = fun _ ↦ 0 :=
    funext surfaceSpinConnection_torusSphereFramePos_zero
  have h1 : surfaceSpinConnection torusSphereFramePos1 torusSphereFramePos2 1 =
      fun y ↦ -Real.cos (y 0) :=
    funext surfaceSpinConnection_torusSphereFramePos_one
  rw [h0, h1]
  have hd1 : coordDeriv 0 (fun y : Vec2R ↦ -Real.cos (y 0)) x = Real.sin (x 0) := by
    let p0 : Vec2R →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    have hpx : coordDeriv 0 (fun y : Vec2R ↦ y 0) x = 1 := by
      simpa using coordDeriv_comp_proj 0 0 x (hasDerivAt_id (x 0))
    have hp0d : DifferentiableAt ℝ (fun y : Vec2R ↦ y 0) x := p0.differentiableAt
    rw [coordDeriv_neg, coordDeriv_cos 0 hp0d, hpx]; ring
  have hd0 : coordDeriv 1 (fun _ : Vec2R ↦ (0 : ℝ)) x = 0 := coordDeriv_const 1 0 x
  rw [hd1, hd0, sub_zero]

/-- On the sphere parameter rectangle $[0, \pi] \times [0, 2\pi]$, the normalized curvature integral
of the right-handed frame `(torusSphereFramePos1, torusSphereFramePos2)` with positive prefactor
$+(2\pi)^{-1}$ equals $+2$. -/
theorem sphere_eulerChar_curvature_integral :
    (2 * Real.pi)⁻¹ *
      (∫ x₁ in (0 : ℝ)..Real.pi, ∫ x₂ in (0 : ℝ)..(2 * Real.pi),
        (coordDeriv 0 (surfaceSpinConnection torusSphereFramePos1 torusSphereFramePos2 1) ![x₁,
          x₂] -
          coordDeriv 1 (surfaceSpinConnection torusSphereFramePos1 torusSphereFramePos2 0)
            ![x₁, x₂])) =
      2 := by
  simp only [torusSphereFramePos_spinConnection_curl, Matrix.cons_val_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t ↦ -(2 * Real.pi) * Real.cos t) (2 * Real.pi * Real.sin x) x := fun x _ ↦ by
    simpa [mul_neg, neg_mul, neg_neg] using (Real.hasDerivAt_cos x).const_mul (-(2 * Real.pi))
  have hint : IntervalIntegrable (fun x : ℝ ↦ 2 * Real.pi * Real.sin x) volume 0 Real.pi :=
    (Real.continuous_sin.const_mul (2 * Real.pi)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Real.cos_pi, Real.cos_zero, mul_neg, mul_one, neg_neg, sub_neg_eq_add]
  field_simp [Real.pi_ne_zero]; ring

private lemma differentiableAt_vec2Coord (j : Fin 2) (x : Vec2R) :
    DifferentiableAt ℝ (fun y : Vec2R ↦ y j) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).differentiableAt

private lemma differentiableAt_torusSphereRad (R a : ℝ) (x : Vec2R) :
    DifferentiableAt ℝ (fun y : Vec2R ↦ R + a * Real.sin (y 0)) x :=
  (differentiableAt_const R).add ((differentiableAt_vec2Coord 0 x).sin.const_mul a)

private lemma differentiableAt_torusSphereParam (R a : ℝ) (x : Vec2R) :
    DifferentiableAt ℝ (torusSphereParam R a) x := by
  have h0 := differentiableAt_vec2Coord 0 x
  have h1 := differentiableAt_vec2Coord 1 x
  have hrad := differentiableAt_torusSphereRad R a x
  refine differentiableAt_pi.mpr fun k ↦ ?_
  fin_cases k
  · exact (hrad.mul h1.cos).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [torusSphereParam_apply])
  · exact (hrad.mul h1.sin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [torusSphereParam_apply])
  · exact (h0.cos.const_mul a).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [torusSphereParam_apply])

/-- Differentiating `torusSphereParam` with respect to $x_1$ yields $a\,e_2(x_1, x_2)$
( $\to$ ). -/
theorem coordDeriv_zero_torusSphereParam (R a : ℝ) (x : Vec2R) :
    coordDeriv 0 (torusSphereParam R a) x = a • torusSphereFrame2 x := by
  have hd := differentiableAt_torusSphereParam R a x
  have h0 := differentiableAt_vec2Coord 0 x
  have h1 := differentiableAt_vec2Coord 1 x
  have hrad := differentiableAt_torusSphereRad R a x
  have hpx (i j : Fin 2) : coordDeriv i (fun y : Vec2R ↦ y j) x = if j = i then 1 else 0 :=
    coordDeriv_comp_proj i j x (hasDerivAt_id (x j))
  have hdrad0 : coordDeriv 0 (fun y : Vec2R ↦ R + a * Real.sin (y 0)) x = a * Real.cos (x 0) := by
    rw [coordDeriv_add 0 (differentiableAt_const R) (h0.sin.const_mul a), coordDeriv_const,
      zero_add, coordDeriv_const_mul 0 a h0.sin, coordDeriv_sin 0 h0, hpx 0 0]
    simp
  ext k
  rw [← coordDeriv_pi_apply 0 hd k, Pi.smul_apply, smul_eq_mul]
  fin_cases k
  · change coordDeriv 0 (fun y : Vec2R ↦ (R + a * Real.sin (y 0)) * Real.cos (y 1)) x =
      a * torusSphereFrame2 x 0
    rw [coordDeriv_mul_real 0 hrad h1.cos, hdrad0, coordDeriv_cos 0 h1, hpx 0 1]
    simp [torusSphereFrame2_zero]; ring
  · change coordDeriv 0 (fun y : Vec2R ↦ (R + a * Real.sin (y 0)) * Real.sin (y 1)) x =
      a * torusSphereFrame2 x 1
    rw [coordDeriv_mul_real 0 hrad h1.sin, hdrad0, coordDeriv_sin 0 h1, hpx 0 1]
    simp [torusSphereFrame2_one]; ring
  · change coordDeriv 0 (fun y : Vec2R ↦ a * Real.cos (y 0)) x = a * torusSphereFrame2 x 2
    rw [coordDeriv_const_mul 0 a h0.cos, coordDeriv_cos 0 h0, hpx 0 0]
    simp [torusSphereFrame2_two]

/-- Differentiating `torusSphereParam` with respect to $x_2$ yields
$(R + a \sin x_1)\,e_1(x_1, x_2)$ ( $\to$
). -/
theorem coordDeriv_one_torusSphereParam (R a : ℝ) (x : Vec2R) :
    coordDeriv 1 (torusSphereParam R a) x = (R + a * Real.sin (x 0)) • torusSphereFrame1 x := by
  have hd := differentiableAt_torusSphereParam R a x
  have h0 := differentiableAt_vec2Coord 0 x
  have h1 := differentiableAt_vec2Coord 1 x
  have hrad := differentiableAt_torusSphereRad R a x
  have hpx (i j : Fin 2) : coordDeriv i (fun y : Vec2R ↦ y j) x = if j = i then 1 else 0 :=
    coordDeriv_comp_proj i j x (hasDerivAt_id (x j))
  have hdrad1 : coordDeriv 1 (fun y : Vec2R ↦ R + a * Real.sin (y 0)) x = 0 := by
    rw [coordDeriv_add 1 (differentiableAt_const R) (h0.sin.const_mul a), coordDeriv_const,
      zero_add, coordDeriv_const_mul 1 a h0.sin, coordDeriv_sin 1 h0, hpx 1 0]
    simp
  ext k
  rw [← coordDeriv_pi_apply 1 hd k, Pi.smul_apply, smul_eq_mul]
  fin_cases k
  · change coordDeriv 1 (fun y : Vec2R ↦ (R + a * Real.sin (y 0)) * Real.cos (y 1)) x =
      (R + a * Real.sin (x 0)) * torusSphereFrame1 x 0
    rw [coordDeriv_mul_real 1 hrad h1.cos, hdrad1, coordDeriv_cos 1 h1, hpx 1 1]
    simp [torusSphereFrame1_zero]
  · change coordDeriv 1 (fun y : Vec2R ↦ (R + a * Real.sin (y 0)) * Real.sin (y 1)) x =
      (R + a * Real.sin (x 0)) * torusSphereFrame1 x 1
    rw [coordDeriv_mul_real 1 hrad h1.sin, hdrad1, coordDeriv_sin 1 h1, hpx 1 1]
    simp [torusSphereFrame1_one]
  · change coordDeriv 1 (fun y : Vec2R ↦ a * Real.cos (y 0)) x =
      (R + a * Real.sin (x 0)) * torusSphereFrame1 x 2
    rw [coordDeriv_const_mul 1 a h0.cos, coordDeriv_cos 1 h0, hpx 1 0]
    simp [torusSphereFrame1_two]

/-- At the topological transition $R = a$, the innermost circle $x_1 = -\pi/2$ collapses to a
single critical point at the origin for every $x_2$. -/
theorem torusSphereParam_pinch_origin (a : ℝ) {x : Vec2R} (hx : x 0 = -(Real.pi / 2)) :
    torusSphereParam a a x = 0 := by
  ext k
  fin_cases k <;> simp [torusSphereParam_apply, hx]

/-- Equivalent $3\pi/2$ form of `torusSphereParam_pinch_origin`: at $R = a$ and $x_1 = 3\pi/2$,
`torusSphereParam a a x = 0` for all $x_2$. -/
theorem torusSphereParam_pinch_origin_three_pi_div_two (a : ℝ) {x : Vec2R}
    (hx : x 0 = 3 * Real.pi / 2) :
    torusSphereParam a a x = 0 := by
  have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring, Real.sin_add]; simp
  have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring, Real.cos_add]; simp
  ext k
  fin_cases k <;> simp [torusSphereParam_apply, hx, hsin, hcos]

/-- When $R = 0$, `torusSphereParam 0 a x` reduces to the sphere of radius $a$ parameterized by
`sphericalNormal`. -/
theorem torusSphereParam_zero_eq_sphere (a : ℝ) (x : Vec2R) :
    torusSphereParam 0 a x = a • sphericalNormal (x 0) (x 1) := by
  ext k
  fin_cases k <;> simp [torusSphereParam_apply, sphericalNormal_zero, sphericalNormal_one,
    sphericalNormal_two] <;> ring

/-! #### Explicit Sphere Solid-Angle Integral -/

/-- Integrating the solid-angle density of `sphericalNormal` over $[0, \pi] \times [0, 2\pi]$
gives total solid angle $4\pi$, so the sphere's normal-map winding number is $\nu = 1$. -/
theorem sphere_solidAngle_integral :
    (4 * Real.pi)⁻¹ *
      (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        solidAngleDensity (fun p : Vec2R ↦ sphericalNormal (p 0) (p 1)) ![θ, φ]) = 1 := by
  simp only [solidAngleDensity_sphericalNormal, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t ↦ -(2 * Real.pi) * Real.cos t) (2 * Real.pi * Real.sin θ) θ := fun θ _ ↦ by
    simpa [mul_neg, neg_mul, neg_neg] using (Real.hasDerivAt_cos θ).const_mul (-(2 * Real.pi))
  have hint : IntervalIntegrable (fun θ : ℝ ↦ 2 * Real.pi * Real.sin θ) volume 0 Real.pi :=
    (Real.continuous_sin.const_mul (2 * Real.pi)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Real.cos_pi, Real.cos_zero, mul_neg, mul_one, neg_neg, sub_neg_eq_add]
  field_simp [Real.pi_ne_zero]; ring

/-! #### Principal Curvatures and Hessian Diagonalization -/

/-- Two-dimensional $\mathrm{SO}(2)$ rotation matrix
$R(\theta) = \begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}$. -/
noncomputable def rotMatrix2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

lemma rotMatrix2D_def (θ : ℝ) :
    rotMatrix2D θ = Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by rfl

@[simp]
lemma rotMatrix2D_apply (θ : ℝ) (i j : Fin 2) :
    rotMatrix2D θ i j = ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] i j := by rfl

/-- The $\mathrm{SO}(2)$ rotation matrix is orthogonal: $R(\theta)^T R(\theta) = I_2$. -/
theorem rotMatrix2D_transpose_mul (θ : ℝ) : (rotMatrix2D θ)ᵀ * rotMatrix2D θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, rotMatrix2D_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq θ

/-- The $\mathrm{SO}(2)$ rotation matrix has unit determinant: $\det R(\theta) = 1$. -/
theorem rotMatrix2D_det (θ : ℝ) : (rotMatrix2D θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rotMatrix2D_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination Real.cos_sq_add_sin_sq θ

/-- Principal-axis diagonalization of any real symmetric $2 \times 2$ matrix $H$
($H_{01} = H_{10}$): there exists an angle $\theta \in \mathbb{R}$ and principal eigenvalues
$\kappa_1, \kappa_2 \in \mathbb{R}$ such that
$R(\theta)^T H R(\theta) = \mathrm{diag}(\kappa_1, \kappa_2)$ and $\det H = \kappa_1 \kappa_2$. -/
theorem symmetric_matrix2_diagonalize_rot {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : H 0 1 = H 1 0) :
    ∃ θ κ₁ κ₂ : ℝ,
      (rotMatrix2D θ)ᵀ * H * rotMatrix2D θ = Matrix.diagonal ![κ₁, κ₂] ∧
        H.det = κ₁ * κ₂ := by
  have hex : ∃ θ : ℝ,
      (H 1 1 - H 0 0) * Real.sin θ * Real.cos θ +
        H 0 1 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) = 0 := by
    by_cases hb : H 0 1 = 0
    · exact ⟨0, by simp [hb]⟩
    · let u : ℝ := (H 0 0 - H 1 1) / (2 * H 0 1)
      let θ : ℝ := (Real.pi / 2 - Real.arctan u) / 2
      refine ⟨θ, ?_⟩
      have h2θ : 2 * θ = Real.pi / 2 - Real.arctan u := by dsimp only [θ]; ring
      have hsin2 : 2 * Real.sin θ * Real.cos θ = 1 / Real.sqrt (1 + u ^ 2) := by
        have hs : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := by
          rw [two_mul, Real.sin_add]; ring
        rw [← hs, h2θ, Real.sin_pi_div_two_sub, Real.cos_arctan]
      have hcos2 : Real.cos θ ^ 2 - Real.sin θ ^ 2 = u / Real.sqrt (1 + u ^ 2) := by
        have hc : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
          rw [two_mul, Real.cos_add]; ring
        rw [← hc, h2θ, Real.cos_pi_div_two_sub, Real.sin_arctan]
      have hcalc :
          (H 1 1 - H 0 0) * Real.sin θ * Real.cos θ +
            H 0 1 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) =
          ((H 1 1 - H 0 0) / 2) * (2 * Real.sin θ * Real.cos θ) +
            H 0 1 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by ring
      rw [hcalc, hsin2, hcos2]
      dsimp only [u]
      have hsqrt : Real.sqrt (1 + ((H 0 0 - H 1 1) / (2 * H 0 1)) ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hb, hsqrt]; ring
  obtain ⟨θ, hoff⟩ := hex
  let κ₁ : ℝ := H 0 0 * Real.cos θ ^ 2 + 2 * H 0 1 * Real.sin θ * Real.cos θ +
    H 1 1 * Real.sin θ ^ 2
  let κ₂ : ℝ := H 0 0 * Real.sin θ ^ 2 - 2 * H 0 1 * Real.sin θ * Real.cos θ +
    H 1 1 * Real.cos θ ^ 2
  have hdiag : (rotMatrix2D θ)ᵀ * H * rotMatrix2D θ = Matrix.diagonal ![κ₁, κ₂] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, rotMatrix2D_apply, Matrix.diagonal_apply,
        Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq, κ₁, κ₂]
    · linear_combination -(Real.sin θ * Real.cos θ * hH)
    · linear_combination Real.sin θ ^ 2 * hH + hoff
    · linear_combination -(Real.cos θ ^ 2 * hH) + hoff
    · linear_combination Real.sin θ * Real.cos θ * hH
  refine ⟨θ, κ₁, κ₂, hdiag, ?_⟩
  have hdet := congrArg Matrix.det hdiag
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, rotMatrix2D_det, one_mul, mul_one,
    Matrix.det_diagonal] at hdet
  simpa [Fin.prod_univ_two] using hdet

/-- Elliptic surface point criterion (, line 134): when the two principal
curvatures $\kappa_1, \kappa_2$ have the same nonzero sign, the Hessian determinant (Gaussian
curvature) is strictly positive ($\det H > 0$). -/
theorem symmetric_matrix2_det_pos_of_same_sign {H : Matrix (Fin 2) (Fin 2) ℝ} {θ κ₁ κ₂ : ℝ}
    (hdiag : (rotMatrix2D θ)ᵀ * H * rotMatrix2D θ = Matrix.diagonal ![κ₁, κ₂])
    (hsgn : (0 < κ₁ ∧ 0 < κ₂) ∨ (κ₁ < 0 ∧ κ₂ < 0)) : 0 < H.det := by
  have hdet := congrArg Matrix.det hdiag
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, rotMatrix2D_det, one_mul, mul_one,
    Matrix.det_diagonal, Fin.prod_univ_two] at hdet
  rw [hdet]
  rcases hsgn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_pos h1 h2
  · exact mul_pos_of_neg_of_neg h1 h2

/-- Hyperbolic surface point criterion (, line 134): when the two principal
curvatures have opposite signs ($\kappa_1 \kappa_2 < 0$), the Hessian determinant (Gaussian
curvature) is strictly negative ($\det H < 0$). -/
theorem symmetric_matrix2_det_neg_of_opp_sign {H : Matrix (Fin 2) (Fin 2) ℝ} {θ κ₁ κ₂ : ℝ}
    (hdiag : (rotMatrix2D θ)ᵀ * H * rotMatrix2D θ = Matrix.diagonal ![κ₁, κ₂])
    (hsgn : κ₁ * κ₂ < 0) : H.det < 0 := by
  have hdet := congrArg Matrix.det hdiag
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, rotMatrix2D_det, one_mul, mul_one,
    Matrix.det_diagonal, Fin.prod_univ_two] at hdet
  rw [hdet]
  exact hsgn

/-- Two-by-two Hessian matrix $H_{ij}(x) = \partial_i \partial_j h(x)$ of a height function
$h : \mathbb{R}^2 \to \mathbb{R}$. -/
noncomputable def heightGraphHessian (h : Vec2R → ℝ) (x : Vec2R) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ coordDeriv i (coordDeriv j h) x

lemma heightGraphHessian_def (h : Vec2R → ℝ) (x : Vec2R) :
    heightGraphHessian h x = Matrix.of fun i j ↦ coordDeriv i (coordDeriv j h) x := by rfl

@[simp]
lemma heightGraphHessian_apply (h : Vec2R → ℝ) (x : Vec2R) (i j : Fin 2) :
    heightGraphHessian h x i j = coordDeriv i (coordDeriv j h) x := by rfl

/-- At a $C^2$ tangent-plane point ($\nabla h(x) = 0$), the Hessian matrix is symmetric,
diagonalizes via an $\mathrm{SO}(2)$ rotation $R(\theta)$ into principal curvatures
$\kappa_1, \kappa_2$, and satisfies $K(x) = \det H(x) = \kappa_1 \kappa_2$. -/
theorem heightGraph_principal_curvatures {h : Vec2R → ℝ} {x : Vec2R}
    (hh : ContDiffAt ℝ 2 h x) (h0 : coordDeriv 0 h x = 0) (h1 : coordDeriv 1 h x = 0) :
    ∃ θ κ₁ κ₂ : ℝ,
      (rotMatrix2D θ)ᵀ * heightGraphHessian h x * rotMatrix2D θ = Matrix.diagonal ![κ₁, κ₂] ∧
        solidAngleDensity (heightGraphNormal h) x = κ₁ * κ₂ := by
  have hsymm : heightGraphHessian h x 0 1 = heightGraphHessian h x 1 0 := by
    simp only [heightGraphHessian_apply]
    exact coordDeriv_comm 0 1 hh
  obtain ⟨θ, κ₁, κ₂, hdiag, hdet⟩ := symmetric_matrix2_diagonalize_rot hsymm
  refine ⟨θ, κ₁, κ₂, hdiag, ?_⟩
  rw [solidAngleDensity_heightGraphNormal_origin hh h0 h1, ← hdet, Matrix.det_fin_two]
  simp only [heightGraphHessian_apply]

/-! #### Vector-Field Index Line Integral -/

/-- First rotated orthonormal tangent vector
$e_1(\theta) = -\sin\theta\,u_1 + \cos\theta\,u_2$ in the tangent plane spanned by $(u_1, u_2)$. -/
noncomputable def rotatedTangentFrame1 (u₁ u₂ : Vec3R) (θ : ℝ) : Vec3R :=
  -Real.sin θ • u₁ + Real.cos θ • u₂

lemma rotatedTangentFrame1_def (u₁ u₂ : Vec3R) (θ : ℝ) :
    rotatedTangentFrame1 u₁ u₂ θ = -Real.sin θ • u₁ + Real.cos θ • u₂ := by rfl

@[simp, grind =]
lemma rotatedTangentFrame1_apply (u₁ u₂ : Vec3R) (θ : ℝ) (k : Fin 3) :
    rotatedTangentFrame1 u₁ u₂ θ k = -Real.sin θ * u₁ k + Real.cos θ * u₂ k := by rfl

/-- Second rotated orthonormal tangent vector
$e_2(\theta) = \cos\theta\,u_1 + \sin\theta\,u_2$ in the tangent plane spanned by $(u_1, u_2)$. -/
noncomputable def rotatedTangentFrame2 (u₁ u₂ : Vec3R) (θ : ℝ) : Vec3R :=
  Real.cos θ • u₁ + Real.sin θ • u₂

lemma rotatedTangentFrame2_def (u₁ u₂ : Vec3R) (θ : ℝ) :
    rotatedTangentFrame2 u₁ u₂ θ = Real.cos θ • u₁ + Real.sin θ • u₂ := by rfl

@[simp, grind =]
lemma rotatedTangentFrame2_apply (u₁ u₂ : Vec3R) (θ : ℝ) (k : Fin 3) :
    rotatedTangentFrame2 u₁ u₂ θ k = Real.cos θ * u₁ k + Real.sin θ * u₂ k := by rfl

/-- For any orthonormal pair $(u_1, u_2)$ and angle $\theta \in \mathbb{R}$, the rotated frame
`(rotatedTangentFrame1 u₁ u₂ θ, rotatedTangentFrame2 u₁ u₂ θ)` is orthonormal. -/
theorem rotatedTangentFrame_orthonormal {u₁ u₂ : Vec3R}
    (h11 : u₁ ⬝ᵥ u₁ = 1) (h22 : u₂ ⬝ᵥ u₂ = 1) (h12 : u₁ ⬝ᵥ u₂ = 0) (θ : ℝ) :
    rotatedTangentFrame1 u₁ u₂ θ ⬝ᵥ rotatedTangentFrame1 u₁ u₂ θ = 1 ∧
      rotatedTangentFrame2 u₁ u₂ θ ⬝ᵥ rotatedTangentFrame2 u₁ u₂ θ = 1 ∧
      rotatedTangentFrame1 u₁ u₂ θ ⬝ᵥ rotatedTangentFrame2 u₁ u₂ θ = 0 := by
  have h21 : u₂ ⬝ᵥ u₁ = 0 := (dotProduct_comm u₂ u₁).trans h12
  refine ⟨?_, ?_, ?_⟩
  · simp only [rotatedTangentFrame1, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, h11, h22, h12, h21]
    linear_combination Real.sin_sq_add_cos_sq θ
  · simp only [rotatedTangentFrame2, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, h11, h22, h12, h21]
    linear_combination Real.cos_sq_add_sin_sq θ
  · simp only [rotatedTangentFrame1, rotatedTangentFrame2, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, h11, h22, h12, h21]
    ring

/-- Infinitesimal rotation identity: for an orthonormal pair
$(u_1, u_2)$ and a differentiable angle $\theta(t)$,
$e_1(\theta(t)) \cdot \frac{\mathrm{d}}{\mathrm{d}t} e_2(\theta(t)) = \theta'(t)$. -/
theorem rotatedTangentFrame_dot_deriv {u₁ u₂ : Vec3R}
    (h11 : u₁ ⬝ᵥ u₁ = 1) (h22 : u₂ ⬝ᵥ u₂ = 1) (h12 : u₁ ⬝ᵥ u₂ = 0)
    {θ : ℝ → ℝ} {t : ℝ} (hθ : DifferentiableAt ℝ θ t) :
    rotatedTangentFrame1 u₁ u₂ (θ t) ⬝ᵥ
        deriv (fun s ↦ rotatedTangentFrame2 u₁ u₂ (θ s)) t =
      deriv θ t := by
  have hhas : HasDerivAt (fun s ↦ rotatedTangentFrame2 u₁ u₂ (θ s))
      (deriv θ t • rotatedTangentFrame1 u₁ u₂ (θ t)) t := by
    have hcos : HasDerivAt (fun s ↦ Real.cos (θ s)) (-Real.sin (θ t) * deriv θ t) t :=
      (Real.hasDerivAt_cos (θ t)).comp t hθ.hasDerivAt
    have hsin : HasDerivAt (fun s ↦ Real.sin (θ s)) (Real.cos (θ t) * deriv θ t) t :=
      (Real.hasDerivAt_sin (θ t)).comp t hθ.hasDerivAt
    have hvec : HasDerivAt (fun s ↦ rotatedTangentFrame2 u₁ u₂ (θ s))
        ((-Real.sin (θ t) * deriv θ t) • u₁ + (Real.cos (θ t) * deriv θ t) • u₂) t :=
      (hcos.smul_const u₁).add (hsin.smul_const u₂)
    refine hvec.congr_deriv ?_
    ext k
    simp only [rotatedTangentFrame1_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hhas.deriv, dotProduct_smul, (rotatedTangentFrame_orthonormal h11 h22 h12 (θ t)).1,
    smul_eq_mul, mul_one]

/-- Integrated vector-field index formula: along a curve
$t \in [a, b]$,
$\int_a^b e_1(\theta(t)) \cdot e_2'(\theta(t))\,\mathrm{d}t = \theta(b) - \theta(a)$. -/
theorem integral_rotatedTangentFrame_dot_deriv {u₁ u₂ : Vec3R}
    (h11 : u₁ ⬝ᵥ u₁ = 1) (h22 : u₂ ⬝ᵥ u₂ = 1) (h12 : u₁ ⬝ᵥ u₂ = 0)
    {θ : ℝ → ℝ} {a b : ℝ} (hθ : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ θ t)
    (hθ_int : IntervalIntegrable (deriv θ) volume a b) :
    (∫ t in a..b, rotatedTangentFrame1 u₁ u₂ (θ t) ⬝ᵥ
        deriv (fun s ↦ rotatedTangentFrame2 u₁ u₂ (θ s)) t) =
      θ b - θ a := by
  have hcongr : Set.EqOn
      (fun t ↦ rotatedTangentFrame1 u₁ u₂ (θ t) ⬝ᵥ
        deriv (fun s ↦ rotatedTangentFrame2 u₁ u₂ (θ s)) t)
      (deriv θ) (Set.uIcc a b) :=
    fun t ht ↦ rotatedTangentFrame_dot_deriv h11 h22 h12 (hθ t ht)
  rw [intervalIntegral.integral_congr hcongr]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ (hθ t ht).hasDerivAt) hθ_int

/-- Quantized integer winding index: whenever a rotated tangent
vector field completes $n \in \mathbb{Z}$ full revolutions ($\theta(b) - \theta(a) = 2\pi n$),
the spin-connection line integral equals $2\pi n$. -/
theorem integral_rotatedTangentFrame_eq_two_pi_mul_int {u₁ u₂ : Vec3R}
    (h11 : u₁ ⬝ᵥ u₁ = 1) (h22 : u₂ ⬝ᵥ u₂ = 1) (h12 : u₁ ⬝ᵥ u₂ = 0)
    {θ : ℝ → ℝ} {a b : ℝ} {n : ℤ} (hθ : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ θ t)
    (hθ_int : IntervalIntegrable (deriv θ) volume a b)
    (hwrap : θ b - θ a = 2 * Real.pi * (n : ℝ)) :
    (∫ t in a..b, rotatedTangentFrame1 u₁ u₂ (θ t) ⬝ᵥ
        deriv (fun s ↦ rotatedTangentFrame2 u₁ u₂ (θ s)) t) =
      2 * Real.pi * (n : ℝ) :=
  (integral_rotatedTangentFrame_dot_deriv h11 h22 h12 hθ hθ_int).trans hwrap

end Papers.arxiv_2202_08643
