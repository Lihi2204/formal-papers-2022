module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Amir Tafrishi, Ankit A. Ravankar,
   Jose Salazar, Yasuhisa Hirata, "A Novel Assistive Controller Based on Differential Geometry
   for Users of the Differential-Drive Wheeled Mobile Robots", arXiv:2202.01969 (v1),
   https://arxiv.org/abs/2202.01969. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01969.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Darboux-Frame Kinematics and Geometric Controller Decomposition

This module formalizes the kinematic and differential-geometric properties of the differential-drive
wheeled mobile robot, the moving Darboux frame with a rolling virtual wheel, the shared-control
blending law, and the geometric controller decomposition.

## Main declarations

* `Papers.arxiv_2202_01969.det_wheelToBodyMatrix`,
  `Papers.arxiv_2202_01969.wheelToBodyMatrix_mul_bodyToWheelMatrix`,
  `Papers.arxiv_2202_01969.bodyToWheelMatrix_mul_wheelToBodyMatrix`,
  `Papers.arxiv_2202_01969.eq_wheelToBodyMatrix_mulVec_iff`: invertibility and explicit
  wheel-to-body velocity conversions.
* `Papers.arxiv_2202_01969.darbouxOrthonormalBasis`,
  `Papers.arxiv_2202_01969.darbouxE3_cross_darbouxE1`,
  `Papers.arxiv_2202_01969.darbouxE2_cross_darbouxE3`,
  `Papers.arxiv_2202_01969.darbouxE1_cross_darbouxE2`,
  `Papers.arxiv_2202_01969.deriv_arcLength_eq_mul_deriv_wheelRotation`: orthonormality,
  right-handed cross-product laws, and rolling arc-length kinematics of the planar Darboux frame.
* `Papers.arxiv_2202_01969.darbouxGeneralAngularVel_cross_virtualWheelRadiusVec`,
  `Papers.arxiv_2202_01969.virtualWheelLinearVel_eq_smul_darbouxE1`,
  `Papers.arxiv_2202_01969.literalCurvatureAngularVel_ne_virtualWheelAngularVel`: rolling
  virtual-wheel angular/linear velocity cross-product identities and sign discrepancy analysis.
* `Papers.arxiv_2202_01969.proposition_darboux_control_input`,
  `Papers.arxiv_2202_01969.norm_sq_geometricController`: equivalence between the no-sliding
  Darboux contact conditions and the two-channel geometric controller vector, plus its squared
  Euclidean norm.
* `Papers.arxiv_2202_01969.sharedControl_eq_convex_comb`,
  `Papers.arxiv_2202_01969.tendsto_sharedControl_atTop`,
  `Papers.arxiv_2202_01969.integral_sharedControl_yaw_eq_sub`,
  `Papers.arxiv_2202_01969.orientationSafety_of_zero_initial_heading`,
  `Papers.arxiv_2202_01969.not_orientationSafety_of_nonzero_initial_heading`: convex-combination
  and asymptotic properties of shared control, coordinate derivatives along vehicle trajectories,
  and initial-heading dependence of the orientation integral bound.

## Source correspondence

* `Motion_Dar_Differential_Arxiv.tex` (`arXiv:2202.01969v1`), Section II,
   (wheel-to-body matrix, lines 175–187),
  , ,
  , and  (lines 193–218).
* Section III,  and safety
  condition (iv) (lines 232–256).
* Section IV,  (,
  , ,
  , lines 264–298).

## Formalization Notes

* In  vs. , literal
  substitution of $k_n = k_n^w - k_n^s - \gamma_s$ gives $(1 / R_v) - \gamma_s$, whereas
   uses $(1 / R_v) + \gamma_s$;
  `literalCurvatureAngularVel_ne_virtualWheelAngularVel` proves they differ whenever $\delta \neq 0$
  and $\gamma_s \neq 0$.
* In Section III safety condition (iv), $|\int_0^t u_\omega(\tau)\,d\tau| \le |\psi(t)|$ omits the
  initial orientation $\psi(0)$ on the right-hand side; it holds unconditionally when $\psi(0) = 0$
  (`orientationSafety_of_zero_initial_heading`) and fails for a trajectory with $\psi(0) = 1$ and
  $\psi(1) = 0$ (`not_orientationSafety_of_nonzero_initial_heading`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_01969

open scoped Matrix

/-! ### Wheel-to-Body Linear Velocity Transformation -/

/-- Determinant of the differential-drive wheel-to-body kinematic matrix is `-(1 / l)`. -/
theorem det_wheelToBodyMatrix (l : ℝ) : (wheelToBodyMatrix l).det = -(1 / l) := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- For nonzero wheel separation `l`, the wheel-to-body kinematic matrix is nonsingular. -/
theorem det_wheelToBodyMatrix_ne_zero {l : ℝ} (hl : l ≠ 0) : (wheelToBodyMatrix l).det ≠ 0 := by
  rw [det_wheelToBodyMatrix]
  exact neg_ne_zero.mpr (one_div_ne_zero hl)

/-- Right-inverse identity `wheelToBodyMatrix l * bodyToWheelMatrix l = 1` for `l ≠ 0`. -/
theorem wheelToBodyMatrix_mul_bodyToWheelMatrix {l : ℝ} (hl : l ≠ 0) :
    wheelToBodyMatrix l * bodyToWheelMatrix l = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hl] <;>
    ring

/-- Left-inverse identity `bodyToWheelMatrix l * wheelToBodyMatrix l = 1` for `l ≠ 0`. -/
theorem bodyToWheelMatrix_mul_wheelToBodyMatrix {l : ℝ} (hl : l ≠ 0) :
    bodyToWheelMatrix l * wheelToBodyMatrix l = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hl] <;>
    ring

/-- Explicit linear and angular velocity components `(u_r + u_l) / 2` and `(u_r - u_l) / l`
produced by applying `wheelToBodyMatrix l` to wheel rates `![u_r, u_l]`. -/
theorem wheelToBodyMatrix_mulVec (l u_r u_l : ℝ) :
    wheelToBodyMatrix l *ᵥ ![u_r, u_l] = ![(u_r + u_l) / 2, (u_r - u_l) / l] := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

/-- Explicit right and left wheel rates `u_v + (l / 2) * u_ω` and `u_v - (l / 2) * u_ω`
produced by applying `bodyToWheelMatrix l` to body velocities `![u_v, u_ω]`. -/
theorem bodyToWheelMatrix_mulVec (l u_v u_ω : ℝ) :
    bodyToWheelMatrix l *ᵥ ![u_v, u_ω] = ![u_v + (l / 2) * u_ω, u_v - (l / 2) * u_ω] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Bijective linear equivalence between wheel angular velocity pairs `w` and body velocity
pairs `u` for nonzero wheel separation `l`. -/
theorem eq_wheelToBodyMatrix_mulVec_iff {l : ℝ} (hl : l ≠ 0) (u w : Fin 2 → ℝ) :
    u = wheelToBodyMatrix l *ᵥ w ↔ w = bodyToWheelMatrix l *ᵥ u := by
  constructor
  · rintro rfl
    rw [Matrix.mulVec_mulVec, bodyToWheelMatrix_mul_wheelToBodyMatrix hl, Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, wheelToBodyMatrix_mul_bodyToWheelMatrix hl, Matrix.one_mulVec]

/-! ### Orthonormality, Cross-Product Laws, and Rolling Kinematics of the Darboux Frame -/

/-- Self inner product of `darbouxE1 ψ` equals `1`. -/
theorem inner_darbouxE1_self (ψ : ℝ) : inner ℝ (darbouxE1 ψ) (darbouxE1 ψ) = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [darbouxE1_apply_zero, darbouxE1_apply_one, darbouxE1_apply_two, RCLike.inner_apply,
    conj_trivial, mul_zero, add_zero]
  nlinarith [Real.cos_sq_add_sin_sq ψ]

/-- Self inner product of `darbouxE2 ψ` equals `1`. -/
theorem inner_darbouxE2_self (ψ : ℝ) : inner ℝ (darbouxE2 ψ) (darbouxE2 ψ) = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [darbouxE2_apply_zero, darbouxE2_apply_one, darbouxE2_apply_two, RCLike.inner_apply,
    conj_trivial, mul_zero, add_zero]
  nlinarith [Real.cos_sq_add_sin_sq ψ]

/-- Self inner product of `darbouxE3` equals `1`. -/
theorem inner_darbouxE3_self : inner ℝ darbouxE3 darbouxE3 = 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp

/-- Unit Euclidean norm `‖darbouxE1 ψ‖ = 1`. -/
theorem norm_darbouxE1 (ψ : ℝ) : ‖darbouxE1 ψ‖ = 1 := by
  have h : ‖darbouxE1 ψ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_darbouxE1_self]
  nlinarith [norm_nonneg (darbouxE1 ψ)]

/-- Unit Euclidean norm `‖darbouxE2 ψ‖ = 1`. -/
theorem norm_darbouxE2 (ψ : ℝ) : ‖darbouxE2 ψ‖ = 1 := by
  have h : ‖darbouxE2 ψ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_darbouxE2_self]
  nlinarith [norm_nonneg (darbouxE2 ψ)]

/-- Unit Euclidean norm `‖darbouxE3‖ = 1`. -/
theorem norm_darbouxE3 : ‖darbouxE3‖ = 1 := by
  have h : ‖darbouxE3‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_darbouxE3_self]
  nlinarith [norm_nonneg darbouxE3]

/-- Non-vanishing of `darbouxE1 ψ`. -/
theorem darbouxE1_ne_zero (ψ : ℝ) : darbouxE1 ψ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_darbouxE1]
  exact one_ne_zero

/-- Non-vanishing of `darbouxE2 ψ`. -/
theorem darbouxE2_ne_zero (ψ : ℝ) : darbouxE2 ψ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_darbouxE2]
  exact one_ne_zero

/-- Non-vanishing of `darbouxE3`. -/
theorem darbouxE3_ne_zero : darbouxE3 ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_darbouxE3]
  exact one_ne_zero

/-- Orthogonality of `darbouxE1 ψ` and `darbouxE2 ψ`. -/
theorem inner_darbouxE1_darbouxE2 (ψ : ℝ) : inner ℝ (darbouxE1 ψ) (darbouxE2 ψ) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

/-- Orthogonality of `darbouxE1 ψ` and `darbouxE3`. -/
theorem inner_darbouxE1_darbouxE3 (ψ : ℝ) : inner ℝ (darbouxE1 ψ) darbouxE3 = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp

/-- Orthogonality of `darbouxE2 ψ` and `darbouxE3`. -/
theorem inner_darbouxE2_darbouxE3 (ψ : ℝ) : inner ℝ (darbouxE2 ψ) darbouxE3 = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp

private lemma inner_darbouxE2_darbouxE1 (ψ : ℝ) : inner ℝ (darbouxE2 ψ) (darbouxE1 ψ) = 0 := by
  rw [real_inner_comm, inner_darbouxE1_darbouxE2]

private lemma inner_darbouxE3_darbouxE1 (ψ : ℝ) : inner ℝ darbouxE3 (darbouxE1 ψ) = 0 := by
  rw [real_inner_comm, inner_darbouxE1_darbouxE3]

private lemma inner_darbouxE3_darbouxE2 (ψ : ℝ) : inner ℝ darbouxE3 (darbouxE2 ψ) = 0 := by
  rw [real_inner_comm, inner_darbouxE2_darbouxE3]

private def darbouxFrameVec (ψ : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => darbouxE1 ψ
  | 1 => darbouxE2 ψ
  | 2 => darbouxE3

private lemma orthonormal_darbouxFrameVec (ψ : ℝ) : Orthonormal ℝ (darbouxFrameVec ψ) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [darbouxFrameVec, norm_darbouxE1, norm_darbouxE2, norm_darbouxE3,
      inner_darbouxE1_darbouxE2, inner_darbouxE1_darbouxE3, inner_darbouxE2_darbouxE3,
      inner_darbouxE2_darbouxE1, inner_darbouxE3_darbouxE1, inner_darbouxE3_darbouxE2]

/-- The planar Darboux frame `(darbouxE1 ψ, darbouxE2 ψ, darbouxE3)` bundled as an
`OrthonormalBasis` of `EuclideanSpace ℝ (Fin 3)`. -/
def darbouxOrthonormalBasis (ψ : ℝ) : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  OrthonormalBasis.mk (orthonormal_darbouxFrameVec ψ)
    (by
      have hli := (orthonormal_darbouxFrameVec ψ).linearIndependent
      have hcard : Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
        simp
      have hsp := (basisOfLinearIndependentOfCardEqFinrank hli hcard).span_eq
      rw [coe_basisOfLinearIndependentOfCardEqFinrank] at hsp
      exact hsp.ge)

@[simp]
theorem darbouxOrthonormalBasis_zero (ψ : ℝ) : darbouxOrthonormalBasis ψ 0 = darbouxE1 ψ := by
  simp [darbouxOrthonormalBasis, darbouxFrameVec]

@[simp]
theorem darbouxOrthonormalBasis_one (ψ : ℝ) : darbouxOrthonormalBasis ψ 1 = darbouxE2 ψ := by
  simp [darbouxOrthonormalBasis, darbouxFrameVec]

@[simp]
theorem darbouxOrthonormalBasis_two (ψ : ℝ) : darbouxOrthonormalBasis ψ 2 = darbouxE3 := by
  simp [darbouxOrthonormalBasis, darbouxFrameVec]

/-- Right-handed cross-product identity
$\mathbf{e}_3 \times \mathbf{e}_1(\psi) = \mathbf{e}_2(\psi)$ of the planar Darboux frame. -/
theorem darbouxE3_cross_darbouxE1 (ψ : ℝ) :
    WithLp.ofLp darbouxE3 ⨯₃ WithLp.ofLp (darbouxE1 ψ) = WithLp.ofLp (darbouxE2 ψ) := by
  ext i
  fin_cases i <;> simp [cross_apply]

/-- Right-handed cross-product identity
$\mathbf{e}_2(\psi) \times \mathbf{e}_3 = \mathbf{e}_1(\psi)$ of the planar Darboux frame. -/
theorem darbouxE2_cross_darbouxE3 (ψ : ℝ) :
    WithLp.ofLp (darbouxE2 ψ) ⨯₃ WithLp.ofLp darbouxE3 = WithLp.ofLp (darbouxE1 ψ) := by
  ext i
  fin_cases i <;> simp [cross_apply]

/-- Right-handed cross-product identity
$\mathbf{e}_1(\psi) \times \mathbf{e}_2(\psi) = \mathbf{e}_3$ of the planar Darboux frame. -/
theorem darbouxE1_cross_darbouxE2 (ψ : ℝ) :
    WithLp.ofLp (darbouxE1 ψ) ⨯₃ WithLp.ofLp (darbouxE2 ψ) = WithLp.ofLp darbouxE3 := by
  ext i
  fin_cases i <;> simp [cross_apply]
  nlinarith [Real.cos_sq_add_sin_sq ψ]

/-- Rolling arc-length derivative `HasDerivAt (fun τ ↦ R_v * θ τ) (R_v * ω) t` induced by wheel
rotation derivative `HasDerivAt θ ω t`. -/
theorem hasDerivAt_arcLength_of_wheelRotation {θ : ℝ → ℝ} {R_v ω t : ℝ} (hθ : HasDerivAt θ ω t) :
    HasDerivAt (fun τ ↦ R_v * θ τ) (R_v * ω) t :=
  hθ.const_mul R_v

/-- Rolling kinematic identity `deriv s t = R_v * deriv θ t` relating arc-length speed $\dot{s}$
and virtual-wheel angular speed $\dot{\theta}$. -/
theorem deriv_arcLength_eq_mul_deriv_wheelRotation {θ s : ℝ → ℝ} {R_v ω t : ℝ}
    (hθ : HasDerivAt θ ω t) (hs : HasDerivAt s (R_v * ω) t) :
    deriv s t = R_v * deriv θ t := by
  rw [hs.deriv, hθ.deriv]

/-! ### Virtual-Wheel Darboux Kinematics and Curvature Sign Analysis -/

/-- General Darboux contact linear velocity cross product
$\boldsymbol{\omega}_p \times \mathbf{r}_w = (\delta R_v k_n)\mathbf{e}_1(\psi) +
(\delta R_v \tau_g)\mathbf{e}_2(\psi)$. -/
theorem darbouxGeneralAngularVel_cross_virtualWheelRadiusVec
    (R_v δ τ_g k_n k_g ψ : ℝ) :
    WithLp.toLp 2
      (WithLp.ofLp (darbouxGeneralAngularVel δ τ_g k_n k_g ψ) ⨯₃
        WithLp.ofLp (virtualWheelRadiusVec R_v)) =
      (δ * R_v * k_n) • darbouxE1 ψ + (δ * R_v * τ_g) • darbouxE2 ψ := by
  ext i
  rw [darbouxGeneralAngularVel_def, virtualWheelRadiusVec_def]
  fin_cases i <;>
    simp [cross_apply] <;>
    ring

/-- Expresses `virtualWheelAngularVel` as `darbouxGeneralAngularVel` with $\tau_g = 0$,
$k_n = (1 / R_v) + \gamma_s$, and $k_g = -\alpha_s$. -/
theorem virtualWheelAngularVel_eq_darbouxGeneralAngularVel (R_v δ γ_s α_s ψ : ℝ) :
    virtualWheelAngularVel R_v δ γ_s α_s ψ =
      darbouxGeneralAngularVel δ 0 (1 / R_v + γ_s) (-α_s) ψ := by
  ext i
  rw [virtualWheelAngularVel_def, darbouxGeneralAngularVel_def]
  fin_cases i <;> simp

/-- Exact rolling virtual-wheel contact velocity formula
$\mathbf{v}_p = \delta(1 + R_v \gamma_s)\mathbf{e}_1(\psi)$ for $R_v \neq 0$. -/
theorem virtualWheelLinearVel_eq_smul_darbouxE1 {R_v : ℝ} (hR : R_v ≠ 0)
    (δ γ_s α_s ψ : ℝ) :
    virtualWheelLinearVel R_v δ γ_s α_s ψ = (δ * (1 + R_v * γ_s)) • darbouxE1 ψ := by
  rw [virtualWheelLinearVel_def, virtualWheelAngularVel_eq_darbouxGeneralAngularVel,
    darbouxGeneralAngularVel_cross_virtualWheelRadiusVec]
  ext i
  fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_zero] <;>
    field_simp [hR] <;>
    ring

/-- Vertical normal component
$\langle \boldsymbol{\omega}_p, \mathbf{e}_3 \rangle = \delta \alpha_s$ of the virtual-wheel
angular velocity. -/
theorem inner_virtualWheelAngularVel_darbouxE3 (R_v δ γ_s α_s ψ : ℝ) :
    inner ℝ (virtualWheelAngularVel R_v δ γ_s α_s ψ) darbouxE3 = δ * α_s := by
  rw [virtualWheelAngularVel_def, PiLp.inner_apply, Fin.sum_univ_three]
  simp

/-- Symmetric form $\langle \mathbf{e}_3, \boldsymbol{\omega}_p \rangle = \delta \alpha_s$ of the
vertical virtual-wheel angular velocity component. -/
theorem inner_darbouxE3_virtualWheelAngularVel (R_v δ γ_s α_s ψ : ℝ) :
    inner ℝ darbouxE3 (virtualWheelAngularVel R_v δ γ_s α_s ψ) = δ * α_s := by
  rw [real_inner_comm, inner_virtualWheelAngularVel_darbouxE3]

/-- Whenever $\delta \neq 0$ and $\gamma_s \neq 0$, the literal curvature-difference angular
velocity using $(1 / R_v) - \gamma_s$ differs from `virtualWheelAngularVel` using
$(1 / R_v) + \gamma_s$. -/
theorem literalCurvatureAngularVel_ne_virtualWheelAngularVel (R_v : ℝ) {δ γ_s : ℝ}
    (hδ : δ ≠ 0) (hγ : γ_s ≠ 0) (α_s ψ : ℝ) :
    literalCurvatureAngularVel R_v δ γ_s α_s ψ ≠ virtualWheelAngularVel R_v δ γ_s α_s ψ := by
  intro heq
  have hin := congr_arg (fun v ↦ inner ℝ v (darbouxE2 ψ)) heq
  rw [literalCurvatureAngularVel_def, darbouxGeneralAngularVel_def, virtualWheelAngularVel_def,
    PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three] at hin
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, darbouxE1_apply_zero,
    darbouxE1_apply_one, darbouxE1_apply_two, darbouxE2_apply_zero, darbouxE2_apply_one,
    darbouxE2_apply_two, darbouxE3_apply_zero, darbouxE3_apply_one, darbouxE3_apply_two,
    smul_eq_mul, RCLike.inner_apply, conj_trivial] at hin
  have hcos : Real.cos ψ ^ 2 + Real.sin ψ ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
  have hprod : δ * γ_s = 0 := by linear_combination (-hin - 2 * δ * γ_s * hcos) / 2
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact hδ h1
  · exact hγ h2

/-- Concrete witness of the curvature sign discrepancy at the Whill wheelchair wheel radius
`R_v = 133 / 1000` (m). -/
theorem literalCurvatureAngularVel_ne_virtualWheelAngularVel_whill :
    literalCurvatureAngularVel (133 / 1000) 1 1 0 0 ≠
      virtualWheelAngularVel (133 / 1000) 1 1 0 0 :=
  literalCurvatureAngularVel_ne_virtualWheelAngularVel (133 / 1000) one_ne_zero one_ne_zero 0 0

/-! ### Darboux-Frame Geometric Controller Decomposition -/

/-- Ambient planar velocity vector `(u_v cos ψ, u_v sin ψ, 0)` equals `u_v • darbouxE1 ψ`. -/
theorem planarVelocityVec_eq_smul_darbouxE1 (ψ u_v : ℝ) :
    planarVelocityVec ψ u_v = u_v • darbouxE1 ψ := by
  ext i
  fin_cases i <;> simp [mul_comm]

/-- No-sliding linear velocity match along `darbouxE1 ψ`: for `R_v ≠ 0`, the ambient planar
velocity `planarVelocityVec ψ u_vc` equals `virtualWheelLinearVel R_v δ γ_s α_s ψ` if and only if
`u_vc = δ * (1 + R_v * γ_s)`. -/
theorem noSliding_linear_iff {R_v : ℝ} (hR : R_v ≠ 0) (δ γ_s α_s ψ u_vc : ℝ) :
    planarVelocityVec ψ u_vc = virtualWheelLinearVel R_v δ γ_s α_s ψ ↔
      u_vc = δ * (1 + R_v * γ_s) := by
  rw [planarVelocityVec_eq_smul_darbouxE1, virtualWheelLinearVel_eq_smul_darbouxE1 hR]
  constructor
  · intro h
    have hin := congr_arg (fun v ↦ inner ℝ v (darbouxE1 ψ)) h
    rw [inner_smul_left, inner_smul_left, inner_darbouxE1_self] at hin
    simpa using hin
  · rintro rfl
    rfl

/-- Vehicle yaw-rate match around `darbouxE3`: `u_ωc` equals the `darbouxE3`-component of
`virtualWheelAngularVel R_v δ γ_s α_s ψ` if and only if `u_ωc = δ * α_s`. -/
theorem spin_angular_iff (R_v δ γ_s α_s ψ u_ωc : ℝ) :
    u_ωc = inner ℝ (virtualWheelAngularVel R_v δ γ_s α_s ψ) darbouxE3 ↔
      u_ωc = δ * α_s := by
  rw [inner_virtualWheelAngularVel_darbouxE3]

/-- Darboux-frame geometric controller equivalence: under `R_v ≠ 0`, a planar control vector
`u_c = (u_vc, u_ωc)` satisfies the no-sliding contact velocity equality along `darbouxE1 ψ` and
the vertical spin angular velocity equality around `darbouxE3` if and only if
`u_c = geometricController R_v δ γ_s α_s`. -/
theorem proposition_darboux_control_input {R_v : ℝ} (hR : R_v ≠ 0)
    (δ γ_s α_s ψ : ℝ) (u_c : EuclideanSpace ℝ (Fin 2)) :
    (planarVelocityVec ψ (u_c 0) = virtualWheelLinearVel R_v δ γ_s α_s ψ ∧
      u_c 1 = inner ℝ (virtualWheelAngularVel R_v δ γ_s α_s ψ) darbouxE3) ↔
      u_c = geometricController R_v δ γ_s α_s := by
  rw [noSliding_linear_iff hR, spin_angular_iff]
  constructor
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  · rintro rfl
    simp

/-- Squared Euclidean norm `‖geometricController R_v δ γ_s α_s‖ ^ 2` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_sq_geometricController (R_v δ γ_s α_s : ℝ) :
    ‖geometricController R_v δ γ_s α_s‖ ^ 2 = δ ^ 2 * ((1 + R_v * γ_s) ^ 2 + α_s ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [geometricController_apply_zero, geometricController_apply_one, RCLike.inner_apply,
    conj_trivial]
  ring

/-! ### Shared Control and Orientation Integral Safety -/

/-- At reliance level `n = 1`, `sharedControl 1 u_u u_c` reduces to the raw user input `u_u`. -/
theorem sharedControl_one (u_u u_c : EuclideanSpace ℝ (Fin 2)) :
    sharedControl 1 u_u u_c = u_u := by
  ext i
  simp

/-- For `n ≠ 0`, `sharedControl n u_u u_c` is the affine combination
`(1 / n) • u_u + (1 - 1 / n) • u_c`. -/
theorem sharedControl_eq_convex_comb {n : ℝ} (hn : n ≠ 0)
    (u_u u_c : EuclideanSpace ℝ (Fin 2)) :
    sharedControl n u_u u_c = (1 / n) • u_u + (1 - 1 / n) • u_c := by
  ext i
  simp
  field_simp [hn]

/-- As the reliance level `n` tends to `+∞`, `sharedControl n u_u u_c` converges to the assistive
controller command `u_c`. -/
theorem tendsto_sharedControl_atTop (u_u u_c : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (fun n : ℝ ↦ sharedControl n u_u u_c) Filter.atTop (nhds u_c) := by
  have hinv : Filter.Tendsto (fun n : ℝ ↦ 1 / n) Filter.atTop (nhds 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hlim :
      Filter.Tendsto (fun n : ℝ ↦ (1 / n) • u_u + (1 - 1 / n) • u_c) Filter.atTop (nhds u_c) := by
    have h1 := hinv.smul_const u_u
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).smul_const u_c
    simpa using h1.add h2
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with n hn
  exact (sharedControl_eq_convex_comb hn u_u u_c).symm

/-- Longitudinal coordinate derivative $\dot{x}(t) = u_v(t)\cos\psi(t)$ along a vehicle
trajectory. -/
theorem hasDerivAt_vehicle_x {q : ℝ → EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → EuclideanSpace ℝ (Fin 2)} (hq : IsVehicleTrajectory q u) (t : ℝ) :
    HasDerivAt (fun τ ↦ q τ 0) (Real.cos (q t 2) * u t 0) t := by
  have h := (PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t
    ((isVehicleTrajectory_iff q u).mp hq t)
  rw [PiLp.proj_apply, vehicleKinematicsRHS_apply_zero] at h
  exact h

/-- Lateral coordinate derivative $\dot{y}(t) = u_v(t)\sin\psi(t)$ along a vehicle trajectory. -/
theorem hasDerivAt_vehicle_y {q : ℝ → EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → EuclideanSpace ℝ (Fin 2)} (hq : IsVehicleTrajectory q u) (t : ℝ) :
    HasDerivAt (fun τ ↦ q τ 1) (Real.sin (q t 2) * u t 0) t := by
  have h := (PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t
    ((isVehicleTrajectory_iff q u).mp hq t)
  rw [PiLp.proj_apply, vehicleKinematicsRHS_apply_one] at h
  exact h

/-- Heading angle derivative $\dot{\psi}(t) = u_\omega(t)$ along a vehicle trajectory. -/
theorem hasDerivAt_vehicle_psi {q : ℝ → EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → EuclideanSpace ℝ (Fin 2)} (hq : IsVehicleTrajectory q u) (t : ℝ) :
    HasDerivAt (fun τ ↦ q τ 2) (u t 1) t := by
  have h := (PiLp.proj (2 : ENNReal) (fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.comp_hasDerivAt t
    ((isVehicleTrajectory_iff q u).mp hq t)
  rw [PiLp.proj_apply, vehicleKinematicsRHS_apply_two] at h
  exact h

/-- Fundamental theorem of calculus identity along a shared-control vehicle trajectory:
$\int_0^t u_\omega(\tau)\,d\tau = \psi(t) - \psi(0)$. -/
theorem integral_sharedControl_yaw_eq_sub {n : ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 3)} {u_u u_c : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hq : IsVehicleTrajectory q (fun τ ↦ sharedControl n (u_u τ) (u_c τ)))
    (hcont : Continuous (fun τ ↦ sharedControl n (u_u τ) (u_c τ) 1)) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, sharedControl n (u_u τ) (u_c τ) 1 = q t 2 - q 0 2 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_vehicle_psi hq τ)
    (hcont.intervalIntegrable 0 t)

/-- When the vehicle starts with zero initial heading `q 0 2 = 0`, `OrientationSafety` holds for
every `t : ℝ` along any continuous-yaw shared-control trajectory. -/
theorem orientationSafety_of_zero_initial_heading {n : ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin 3)} {u_u u_c : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hq : IsVehicleTrajectory q (fun τ ↦ sharedControl n (u_u τ) (u_c τ)))
    (hcont : Continuous (fun τ ↦ sharedControl n (u_u τ) (u_c τ) 1))
    (h0 : q 0 2 = 0) (t : ℝ) :
    OrientationSafety n u_u u_c (fun τ ↦ q τ 2) t := by
  rw [orientationSafety_iff]
  simp_rw [← sharedControl_apply]
  rw [integral_sharedControl_yaw_eq_sub hq hcont t, h0, sub_zero]

/-- Counterexample showing that `OrientationSafety` fails when `q 0 2 = 1` and `q 1 2 = 0` along
a stationary-position pure-rotation trajectory `q τ = (0, 0, 1 - τ)`. -/
theorem not_orientationSafety_of_nonzero_initial_heading :
    let q : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦ WithLp.toLp 2 ![0, 0, 1 - τ]
    let u_u : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0, -1]
    let u_c : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    IsVehicleTrajectory q (fun τ ↦ sharedControl 1 (u_u τ) (u_c τ)) ∧
      q 0 2 = 1 ∧ q 1 2 = 0 ∧ ¬ OrientationSafety 1 u_u u_c (fun τ ↦ q τ 2) 1 := by
  have htraj :
      IsVehicleTrajectory (fun τ : ℝ ↦ WithLp.toLp 2 ![0, 0, 1 - τ])
        (fun τ : ℝ ↦ sharedControl 1 (WithLp.toLp 2 ![0, -1]) 0) := by
    rw [isVehicleTrajectory_iff]
    intro t
    have hd : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      rwa [zero_sub] at h
    have hsmul : HasDerivAt (fun τ : ℝ ↦ (1 - τ) • darbouxE3) ((-1 : ℝ) • darbouxE3) t :=
      hd.smul_const darbouxE3
    have heq1 :
        (fun τ : ℝ ↦ (WithLp.toLp 2 ![0, 0, 1 - τ] : EuclideanSpace ℝ (Fin 3))) =
          fun τ : ℝ ↦ (1 - τ) • darbouxE3 := by
      ext τ i
      fin_cases i <;> simp
    have heq2 :
        ((-1 : ℝ) • darbouxE3) =
          vehicleKinematicsRHS ((WithLp.toLp 2 ![0, 0, 1 - t] : EuclideanSpace ℝ (Fin 3)) 2)
            (sharedControl 1 (WithLp.toLp 2 ![0, -1]) 0) := by
      ext i
      fin_cases i <;> simp
    rwa [heq1, ← heq2]
  have hq0 : (WithLp.toLp 2 ![0, 0, 1 - (0 : ℝ)] : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by simp
  have hq1 : (WithLp.toLp 2 ![0, 0, 1 - (1 : ℝ)] : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by simp
  refine ⟨htraj, hq0, hq1, ?_⟩
  rw [orientationSafety_iff]
  simp

end Papers.arxiv_2202_01969

end
