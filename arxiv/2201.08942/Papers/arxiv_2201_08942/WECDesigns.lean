module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed A. Shabara, Ossama Abdelkhalik,
   "On The Dynamics Of Variable-Shape Wave Energy Converters", arXiv:2201.08942 (v2),
   https://arxiv.org/abs/2201.08942, DOI: https://doi.org/10.48550/arXiv.2201.08942. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_08942.ConstrainedDynamics

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Variable-Shape and Fixed-Shape Spherical WEC Designs and Joint Non-Vacuity

Formalization of Sections 5 and 6 of Mohamed A. Shabara and Ossama Abdelkhalik, *On The Dynamics
Of Variable-Shape Wave Energy Converters* (`arXiv:2201.08942v2`, `bare_jrnl_new_sample4.tex`):
the four spherical WEC designs compared in Section 6 (`FSB`, unconstrained `VSWEC`,
apex-constrained `VSWEC^0` at $\phi_c = 0$, and equatorially constrained `VSWEC^{\pi/2}` at
$\phi_c = \pi/2$), their structural properties on Legendre shell modes, and joint physical
non-vacuity instantiations on both the spherical buoy benchmark parameters and a genuinely rotated
3D two-mode flexible shell.

## Main declarations

- **Unconstrained `VSWEC` design**:
  `vswecUnconstrainedAccel`, `vswecUnconstrainedAccel_solves_forcedEOM`.
- **Apex-constrained `VSWEC^0` design ($\phi_c = 0$)**:
  `IsVSWECApexConstrained`, `vswecApexAccel`, `vswecApexConstraint_rows_zero_one`,
  `vswecApexConstraint_iff_radial_sum_eq_zero`, `vswecApex_coincides_with_fsb_at_top`.
- **Equatorially constrained `VSWEC^{\pi/2}` design ($\phi_c = \pi/2$)**:
  `IsVSWECEquatorialConstrained`, `vswecEquatorialAccel`,
  `vswecEquatorial_coincides_with_fsb_at_equator`,
  `vswecEquatorialConstraint_twoMode_iff_eq_zero`.
- **Fixed-shape spherical buoy (`FSB`) heave model**:
  `IsFSBHeaveEOM`, `fsbHeaveEOM_iff_zeroMode_heave`.
- **Physical intended-domain non-vacuity instantiations**:
  `benchmark_physical_vswec_nonvacuity`, `twoMode_rotated_vswec_nonvacuity`,
  `vswecEquatorialConstraint_nonvacuity`.

## Source correspondence

From `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`):
- Section 6 (four WEC design models): `vswecUnconstrainedAccel`,
  `vswecUnconstrainedAccel_solves_forcedEOM`, `IsVSWECApexConstrained`, `vswecApexAccel`,
  `vswecApexConstraint_rows_zero_one`, `vswecApexConstraint_iff_radial_sum_eq_zero`,
  `vswecApex_coincides_with_fsb_at_top`, `IsVSWECEquatorialConstrained`, `vswecEquatorialAccel`,
  `vswecEquatorial_coincides_with_fsb_at_equator`,
  `vswecEquatorialConstraint_twoMode_iff_eq_zero`, `IsFSBHeaveEOM`,
  `fsbHeaveEOM_iff_zeroMode_heave`.
- Sections 5–6 (Tables I–II): `benchmark_physical_vswec_nonvacuity`,
  `twoMode_rotated_vswec_nonvacuity`, `vswecEquatorialConstraint_nonvacuity`.
-/

public section

namespace Papers.arxiv_2201_08942

open Dynamics Matrix
open scoped Matrix MatrixOrder

/-! ### 1. Unconstrained `VSWEC`, `VSWEC^0`, `VSWEC^{\pi/2}`, and `FSB` Designs -/

section WECDesignModels

/-- Generalized acceleration of the unconstrained variable-shape WEC (`VSWEC`) solving
$\bar{M}(\theta)\ddot{q} + \bar{a} = Q$. -/
noncomputable def vswecUnconstrainedAccel {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) (θ : Fin 3 → ℝ)
    (Q a_bar : GeneralizedCoordIdx N → ℝ) : GeneralizedCoordIdx N → ℝ :=
  unconstrainedAccel (genMassMatrix m J_s M_ee θ) (Q - a_bar)

theorem vswecUnconstrainedAccel_def {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) (θ : Fin 3 → ℝ)
    (Q a_bar : GeneralizedCoordIdx N → ℝ) :
    vswecUnconstrainedAccel m J_s M_ee θ Q a_bar =
      unconstrainedAccel (genMassMatrix m J_s M_ee θ) (Q - a_bar)  := by rfl

/-- Away from gimbal lock ($\cos\theta_2 \neq 0$) with $m > 0, \mathcal{J}_s > 0, M_{ee} > 0$,
`vswecUnconstrainedAccel` solves the unconstrained forced generalized equation of motion
$\bar{M}(\theta)\ddot{q} + \bar{a} = Q$ (corresponding to `IsForcedConstrainedBuoyEOM` with zero
Lagrange multiplier $\lambda = 0$). -/
theorem vswecUnconstrainedAccel_solves_forcedEOM {N : ℕ} {m : ℝ} (g : ℝ)
    {J_s : Matrix (Fin 3) (Fin 3) ℝ} (J_s_dot D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ)
    {M_ee : Matrix (Fin N) (Fin N) ℝ} (D_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
    (hm : 0 < m) (hJ : J_s.PosDef) (hM : M_ee.PosDef)
    (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (φ_c : ℝ) {θ : Fin 3 → ℝ} (hθ : Real.cos (θ 1) ≠ 0)
    (η : Fin N → ℝ) (q_dot Q_pto Q_b Q_g Q_e : GeneralizedCoordIdx N → ℝ) :
    let a_bar := genBiasVec m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee θ η q_dot
    let Q := Q_pto + Q_b + Q_g + Q_e
    let q_ddot := vswecUnconstrainedAccel m J_s M_ee θ Q a_bar
    genMassMatrix m J_s M_ee θ *ᵥ q_ddot + a_bar = Q ∧
      IsForcedConstrainedBuoyEOM m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee
        Ψ_phi Ψ_r φ_c θ η q_dot q_ddot 0 Q_pto Q_b Q_g Q_e := by
  intro a_bar Q q_ddot
  have hMbar : (genMassMatrix m J_s M_ee θ).PosDef := posDef_genMassMatrix hm hJ hM hθ
  have hmul : genMassMatrix m J_s M_ee θ *ᵥ q_ddot = Q - a_bar := by
    rw [show q_ddot = unconstrainedAccel (genMassMatrix m J_s M_ee θ) (Q - a_bar) from
      vswecUnconstrainedAccel_def m J_s M_ee θ Q a_bar]
    exact mulVec_unconstrainedAccel hMbar (Q - a_bar)
  have heq : genMassMatrix m J_s M_ee θ *ᵥ q_ddot + a_bar = Q := by
    rw [hmul]; ext idx; simp only [Pi.add_apply, Pi.sub_apply]; ring
  refine ⟨heq, ?_⟩
  rw [isForcedConstrainedBuoyEOM_iff, Matrix.mulVec_zero, zero_add]
  simpa only [Q, add_assoc] using heq

/-- Apex no-deformation shell constraint (`VSWEC^0`, $\phi_c = 0$). -/
def IsVSWECApexConstrained {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (η : Fin N → ℝ) : Prop :=
  IsHolonomicSurfaceConstrained Ψ_phi Ψ_r 0 η

theorem isVSWECApexConstrained_def {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (η : Fin N → ℝ) :
    IsVSWECApexConstrained Ψ_phi Ψ_r η = IsHolonomicSurfaceConstrained Ψ_phi Ψ_r 0 η  := by rfl

@[simp, grind =]
theorem isVSWECApexConstrained_iff {N : ℕ} {Ψ_phi Ψ_r : Fin N → ℝ → ℝ} {η : Fin N → ℝ} :
    IsVSWECApexConstrained Ψ_phi Ψ_r η ↔ IsHolonomicSurfaceConstrained Ψ_phi Ψ_r 0 η  :=
  by exact Iff.rfl

/-- Constrained generalized acceleration of the apex-constrained `VSWEC^0`
($\phi_c = 0$, $b = 0$). -/
noncomputable def vswecApexAccel {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (θ : Fin 3 → ℝ)
    (Q a_bar : GeneralizedCoordIdx N → ℝ) : GeneralizedCoordIdx N → ℝ :=
  buoyConstrainedAccel m J_s M_ee Ψ_phi Ψ_r 0 θ Q a_bar 0

theorem vswecApexAccel_def {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (θ : Fin 3 → ℝ)
    (Q a_bar : GeneralizedCoordIdx N → ℝ) :
    vswecApexAccel m J_s M_ee Ψ_phi Ψ_r θ Q a_bar =
      buoyConstrainedAccel m J_s M_ee Ψ_phi Ψ_r 0 θ Q a_bar 0  := by rfl

/-- For Legendre meridional trial functions
$\Psi_{\phi,k}(\phi) = A_k \frac{d}{d\phi} P_{n_k}(\cos\phi)$, both the meridional row ($a = 0$)
and the circumferential row ($a = 1$) of the `VSWEC^0` apex constraint matrix $\Phi_c(0)$ vanish
identically. -/
theorem vswecApexConstraint_rows_zero_one {N : ℕ} (A : Fin N → ℝ) (n : Fin N → ℕ)
    (Ψ_r : Fin N → ℝ → ℝ) (k : Fin N) :
    let Ψ_phi : Fin N → ℝ → ℝ := fun j ↦ legendreMeridionalMode (A j) (n j)
    surfaceConstraintModalMatrix Ψ_phi Ψ_r 0 0 k = 0 ∧
      surfaceConstraintModalMatrix Ψ_phi Ψ_r 0 1 k = 0 := by
  intro Ψ_phi
  refine ⟨?_, ?_⟩
  · rw [surfaceConstraintModalMatrix_def, modalShapeMatrix_zero]
    exact (legendreMeridionalMode_poles_eq_zero (A k) (n k)).1
  · rw [surfaceConstraintModalMatrix_def, modalShapeMatrix_one]

/-- For Legendre meridional modes, the 3-vector `VSWEC^0` apex constraint $\Phi_c(0)\eta = 0$ is
identically equivalent to the single scalar radial apex condition
$\sum_k \Psi_{r,k}(0)\eta_k = 0$. -/
theorem vswecApexConstraint_iff_radial_sum_eq_zero {N : ℕ} (A : Fin N → ℝ) (n : Fin N → ℕ)
    (Ψ_r : Fin N → ℝ → ℝ) (η : Fin N → ℝ) :
    let Ψ_phi : Fin N → ℝ → ℝ := fun j ↦ legendreMeridionalMode (A j) (n j)
    IsVSWECApexConstrained Ψ_phi Ψ_r η ↔ modalRadialDisp Ψ_r η 0 = 0 := by
  intro Ψ_phi
  rw [isVSWECApexConstrained_iff, isHolonomicSurfaceConstrained_iff,
    surfaceConstraintModalMatrix_def, modalShapeMatrix_mulVec]
  have hmer : modalMeridionalDisp Ψ_phi η 0 = 0 := by
    rw [modalMeridionalDisp_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [show Ψ_phi k 0 = 0 from (legendreMeridionalMode_poles_eq_zero (A k) (n k)).1, zero_mul]
  rw [hmer]
  constructor
  · intro h
    simpa using congrFun h 2
  · intro h
    rw [h]
    ext a; fin_cases a <;> simp

/-- At the top point ($\phi = 0$), the deformed inertial surface position of `VSWEC^0` coincides
identically with the undeformed fixed-shape spherical buoy (`FSB`). -/
theorem vswecApex_coincides_with_fsb_at_top {N : ℕ} (r : ℝ)
    (r_sa : ℝ → Fin 3 → ℝ) (C_sa : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (η : ℝ → Fin N → ℝ) (θ t : ℝ)
    (hcon : IsVSWECApexConstrained Ψ_phi Ψ_r (η t)) :
    surfaceInertialPos r r_sa C_sa 0 θ
        (fun φ s ↦ modalMeridionalDisp Ψ_phi (η s) φ)
        (fun φ s ↦ modalRadialDisp Ψ_r (η s) φ) t =
      r_sa t + (C_sa t)ᵀ *ᵥ (surfaceToBodyDCM 0 θ *ᵥ undeformedSurfVec r) :=
  surfaceInertialPos_eq_undeformed_of_constrained r r_sa C_sa Ψ_phi Ψ_r η 0 θ t hcon

/-- Equatorial no-deformation shell constraint (`VSWEC^{\pi/2}`, $\phi_c = \pi / 2$). -/
def IsVSWECEquatorialConstrained {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (η : Fin N → ℝ) : Prop :=
  IsHolonomicSurfaceConstrained Ψ_phi Ψ_r (Real.pi / 2) η

theorem isVSWECEquatorialConstrained_def {N : ℕ} (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (η : Fin N → ℝ) :
    IsVSWECEquatorialConstrained Ψ_phi Ψ_r η =
      IsHolonomicSurfaceConstrained Ψ_phi Ψ_r (Real.pi / 2) η  := by rfl

@[simp, grind =]
theorem isVSWECEquatorialConstrained_iff {N : ℕ} {Ψ_phi Ψ_r : Fin N → ℝ → ℝ} {η : Fin N → ℝ} :
    IsVSWECEquatorialConstrained Ψ_phi Ψ_r η ↔
      IsHolonomicSurfaceConstrained Ψ_phi Ψ_r (Real.pi / 2) η  := by exact Iff.rfl

/-- Constrained generalized acceleration of the equatorially constrained `VSWEC^{\pi/2}`
($\phi_c = \pi / 2$, $b = 0$). -/
noncomputable def vswecEquatorialAccel {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (θ : Fin 3 → ℝ)
    (Q a_bar : GeneralizedCoordIdx N → ℝ) : GeneralizedCoordIdx N → ℝ :=
  buoyConstrainedAccel m J_s M_ee Ψ_phi Ψ_r (Real.pi / 2) θ Q a_bar 0

theorem vswecEquatorialAccel_def {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (θ : Fin 3 → ℝ)
    (Q a_bar : GeneralizedCoordIdx N → ℝ) :
    vswecEquatorialAccel m J_s M_ee Ψ_phi Ψ_r θ Q a_bar =
      buoyConstrainedAccel m J_s M_ee Ψ_phi Ψ_r (Real.pi / 2) θ Q a_bar 0  := by rfl

/-- At the horizontal midsection ($\phi = \pi / 2$), the deformed inertial surface position of
`VSWEC^{\pi/2}` coincides identically with the undeformed fixed-shape spherical buoy (`FSB`). -/
theorem vswecEquatorial_coincides_with_fsb_at_equator {N : ℕ} (r : ℝ)
    (r_sa : ℝ → Fin 3 → ℝ) (C_sa : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Ψ_phi Ψ_r : Fin N → ℝ → ℝ) (η : ℝ → Fin N → ℝ) (θ t : ℝ)
    (hcon : IsVSWECEquatorialConstrained Ψ_phi Ψ_r (η t)) :
    surfaceInertialPos r r_sa C_sa (Real.pi / 2) θ
        (fun φ s ↦ modalMeridionalDisp Ψ_phi (η s) φ)
        (fun φ s ↦ modalRadialDisp Ψ_r (η s) φ) t =
      r_sa t + (C_sa t)ᵀ *ᵥ (surfaceToBodyDCM (Real.pi / 2) θ *ᵥ undeformedSurfVec r) :=
  surfaceInertialPos_eq_undeformed_of_constrained r r_sa C_sa Ψ_phi Ψ_r η (Real.pi / 2) θ t hcon

/-- On the two-mode Legendre basis ($n = 0, 1$) with nonzero amplitudes $A_0, A_1 \neq 0$, the
equatorial constraint `IsVSWECEquatorialConstrained` pins the radial breathing mode via row 2 and
the meridional $n = 1$ mode via row 0, forcing $\eta = 0$ (showing that non-trivial equatorial
pivoting requires modes $n \ge 2$). -/
theorem vswecEquatorialConstraint_twoMode_iff_eq_zero {A₀ A₁ ν h r Ω₁_sq : ℝ}
    (hA₀ : A₀ ≠ 0) (hA₁ : A₁ ≠ 0) (hν : |ν| < 1) (η : Fin 2 → ℝ) :
    let Ψ_phi : Fin 2 → ℝ → ℝ := ![legendreMeridionalMode A₀ 0, legendreMeridionalMode A₁ 1]
    let Ψ_r : Fin 2 → ℝ → ℝ :=
      ![legendreRadialMode A₀ ν (soedelOmegaSq ν h r 0) 0, legendreRadialMode A₁ ν Ω₁_sq 1]
    IsVSWECEquatorialConstrained Ψ_phi Ψ_r η ↔ η = 0 := by
  intro Ψ_phi Ψ_r
  obtain ⟨hν_gt, hν_lt⟩ := abs_lt.mp hν
  have h1sub : 1 - ν ≠ 0 := by linarith
  have h1add : 1 + ν ≠ 0 := by linarith
  have hphi0 : Ψ_phi 0 (Real.pi / 2) = 0 := by
    simp only [Ψ_phi, Matrix.cons_val_zero, legendreMeridionalMode_apply]
    rw [funext legendreCos_zero, deriv_const, mul_zero]
  have hphi1 : Ψ_phi 1 (Real.pi / 2) = -A₁ := by
    simp only [Ψ_phi, Matrix.cons_val_one, Matrix.cons_val_zero, legendreMeridionalMode_apply]
    rw [funext legendreCos_one, (Real.hasDerivAt_cos (Real.pi / 2)).deriv, Real.sin_pi_div_two]
    ring
  have hr0 : Ψ_r 0 (Real.pi / 2) = -2 * A₀ * (2 + ν) / (1 + ν) := by
    simp only [Ψ_r, Matrix.cons_val_zero, legendreRadialMode_apply]
    rw [legendreCos_zero, mul_one, soedelOmegaSq_zero_eq_two_div_one_sub hν,
      show 1 - 2 / (1 - ν) = -(1 + ν) / (1 - ν) by field_simp [h1sub]; ring]
    field_simp [h1sub, h1add]; ring
  have hr1 : Ψ_r 1 (Real.pi / 2) = 0 := by
    simp only [Ψ_r, Matrix.cons_val_one, Matrix.cons_val_zero, legendreRadialMode_apply]
    rw [legendreCos_one, Real.cos_pi_div_two, mul_zero]
  have hc0_ne : -2 * A₀ * (2 + ν) / (1 + ν) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA₀) (by linarith)) h1add
  rw [isVSWECEquatorialConstrained_iff, isHolonomicSurfaceConstrained_iff,
    surfaceConstraintModalMatrix_def, modalShapeMatrix_mulVec]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Pi.zero_apply, modalMeridionalDisp_apply, modalRadialDisp_apply, Fin.sum_univ_two,
      hphi0, hphi1, hr0, hr1, zero_mul, zero_add, add_zero] at h0 h2
    have hη1 : η 1 = 0 := by
      have : -A₁ ≠ 0 := neg_ne_zero.mpr hA₁
      exact (mul_eq_zero.mp h0).resolve_left this
    have hη0 : η 0 = 0 := (mul_eq_zero.mp h2).resolve_left hc0_ne
    ext k; fin_cases k <;> assumption
  · rintro rfl
    ext a; fin_cases a <;> simp [modalMeridionalDisp_apply, modalRadialDisp_apply]

/-- Scalar heave equation of motion of a fixed-shape spherical buoy (`FSB`) with mass $m$,
heave viscous/radiation damping $d_z$, PTO damping $c$, and vertical hydrodynamic force
$F_{\mathrm{hydro},z}$: $m \ddot{z} + (d_z + c)\dot{z} + m g = F_{\mathrm{hydro},z}$. -/
def IsFSBHeaveEOM (m g d_z c z_dot z_ddot F_hydro_z : ℝ) : Prop :=
  m * z_ddot + (d_z + c) * z_dot + m * g = F_hydro_z

theorem isFSBHeaveEOM_def (m g d_z c z_dot z_ddot F_hydro_z : ℝ) :
    IsFSBHeaveEOM m g d_z c z_dot z_ddot F_hydro_z =
      (m * z_ddot + (d_z + c) * z_dot + m * g = F_hydro_z)  := by rfl

@[simp, grind =]
theorem isFSBHeaveEOM_iff {m g d_z c z_dot z_ddot F_hydro_z : ℝ} :
    IsFSBHeaveEOM m g d_z c z_dot z_ddot F_hydro_z ↔
      m * z_ddot + (d_z + c) * z_dot + m * g = F_hydro_z  := by exact Iff.rfl

/-- Equivalence between the scalar `FSB` heave ODE `IsFSBHeaveEOM` and the vertical ($i = 2$)
translational component of the zero-mode ($N = 0$), non-rotating ($\dot{\theta} = 0$) generalized
buoy equation of motion with passive PTO force `ptoGenForce c`. -/
theorem fsbHeaveEOM_iff_zeroMode_heave (m g d_x d_y d_z c z_dot z_ddot : ℝ)
    (J_s J_s_dot D_ω : Matrix (Fin 3) (Fin 3) ℝ) (θ : Fin 3 → ℝ)
    (Q_hydro : GeneralizedCoordIdx 0 → ℝ) :
    let v_sa : Fin 3 → ℝ := ![0, 0, z_dot]
    let a_sa : Fin 3 → ℝ := ![0, 0, z_ddot]
    let q_dot : GeneralizedCoordIdx 0 → ℝ := Sum.elim (Sum.elim v_sa 0) Fin.elim0
    let q_ddot : GeneralizedCoordIdx 0 → ℝ := Sum.elim (Sum.elim a_sa 0) Fin.elim0
    let D_x : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![d_x, d_y, d_z]
    (genMassMatrix m J_s (0 : Matrix (Fin 0) (Fin 0) ℝ) θ *ᵥ q_ddot +
        genBiasVec m g J_s J_s_dot D_x D_ω 0 0 0 θ Fin.elim0 q_dot)
          (Sum.inl (Sum.inl (2 : Fin 3))) =
      ((ptoGenForce c v_sa : GeneralizedCoordIdx 0 → ℝ) + Q_hydro)
          (Sum.inl (Sum.inl (2 : Fin 3))) ↔
      IsFSBHeaveEOM m g d_z c z_dot z_ddot (Q_hydro (Sum.inl (Sum.inl (2 : Fin 3)))) := by
  intro v_sa a_sa q_dot q_ddot D_x
  rw [genMassMatrix_eq_fromBlocks, genBiasVec_of_zero_euler_rate, ptoGenForce_eq_sumElim]
  simp only [q_ddot, D_x, v_sa, a_sa, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal, add_zero, zero_add,
    Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, Sum.elim_inl, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, isFSBHeaveEOM_iff]
  constructor <;> intro h <;> linarith

end WECDesignModels

/-! ### 2. Physical Intended-Domain Joint Non-Vacuity Instantiations -/

section NonVacuity

/-- **Physical Benchmark Non-Vacuity**: on the spherical buoy parameters
($r = 2\,\text{m}$, $h = 0.01\,\text{m}$, $E = 10^7$, $\nu = 0.3$, $m = 17170\,\text{kg}$,
$g = 9.81\,\text{m/s}^2$, $c = 8000\,\text{N}\cdot\text{s/m}$, initial heave velocity
$v_{sa}(0) = [0, 0, -0.8]^T$, $\rho_s = 2700\,\text{kg/m}^3$) with $N = 1$ breathing mode, all
positivity, eigenvalue, PTO power, Gram singularity, and Udwadia–Kalaba constrained dynamics
theorems hold simultaneously. -/
theorem benchmark_physical_vswec_nonvacuity :
    let r : ℝ := 2
    let h : ℝ := 1 / 100
    let E : ℝ := 10 ^ 7
    let ν : ℝ := 3 / 10
    let m : ℝ := 17170
    let g : ℝ := 981 / 100
    let c : ℝ := 8000
    let ρ_s : ℝ := 2700
    let v0 : Fin 3 → ℝ := ![0, 0, -4 / 5]
    let J_s : Matrix (Fin 3) (Fin 3) ℝ :=
      ((8 / 3 : ℝ) * Real.pi * ρ_s * h * r ^ 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let Ψ_phi : Fin 1 → ℝ → ℝ := fun _ ↦ legendreMeridionalMode 1 0
    let Ψ_r : Fin 1 → ℝ → ℝ := fun _ ↦ legendreRadialMode 1 ν (soedelOmegaSq ν h r 0) 0
    let M_ee := modalMassMatrix ρ_s h r Ψ_phi Ψ_r
    let K_ee := modalStiffnessMatrix E h ν Ψ_phi Ψ_r
    let M_bar := genMassMatrix m J_s M_ee 0
    let A := holonomicJacobianMatrix Ψ_phi Ψ_r 0 0
    let q_dot : GeneralizedCoordIdx 1 → ℝ := Sum.elim (Sum.elim v0 0) 0
    let a_bar := genBiasVec m g J_s 0 0 0 M_ee 0 K_ee 0 0 q_dot
    let Q := ptoGenForce c v0
    let q_ddot := vswecApexAccel m J_s M_ee Ψ_phi Ψ_r 0 Q a_bar
    M_ee.PosDef ∧
      J_s.PosDef ∧
      M_bar.PosDef ∧
      K_ee 0 0 / M_ee 0 0 = soedelNaturalFreqSq E ρ_s r ν h 0 ∧
      ptoPower c v0 = 5120 ∧
      ¬IsUnit (A * M_bar⁻¹ * Aᵀ) ∧
      M_bar *ᵥ q_ddot + a_bar = buoyConstraintForce m J_s M_ee Ψ_phi Ψ_r 0 0 Q a_bar 0 + Q ∧
      IsLeast (gaussCompulsion M_bar (Q - a_bar) '' {x | A *ᵥ x = 0})
        (gaussCompulsion M_bar (Q - a_bar) q_ddot) := by
  intro r h E ν m g c ρ_s v0 J_s Ψ_phi Ψ_r M_ee K_ee M_bar A q_dot a_bar Q q_ddot
  have hν : |ν| < 1 := by norm_num [ν]
  have hm : 0 < m := by norm_num [m]
  have hMee : M_ee.PosDef :=
    modalMassMatrix_breathing_posDef one_ne_zero (by norm_num [ρ_s]) (by norm_num [h])
      (by norm_num [r]) hν
  have hJs_pos : 0 < (8 / 3 : ℝ) * Real.pi * ρ_s * h * r ^ 4 :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by norm_num [ρ_s]))
      (by norm_num [h])) (by norm_num [r])
  have hJs : J_s.PosDef := Matrix.PosDef.one.smul hJs_pos
  have hθ : Real.cos ((0 : Fin 3 → ℝ) 1) ≠ 0 := by simp
  have hMbar : M_bar.PosDef := posDef_genMassMatrix hm hJs hMee hθ
  have hfreq : K_ee 0 0 / M_ee 0 0 = soedelNaturalFreqSq E ρ_s r ν h 0 :=
    rayleighRitz_breathing_freqSq_eq_soedel one_ne_zero (by norm_num [ρ_s]) (by norm_num [h])
      (by norm_num [r]) hν
  have hpow : ptoPower c v0 = 5120 := by
    rw [ptoPower_eq]; norm_num [c, v0]
  have hgram : ¬IsUnit (A * M_bar⁻¹ * Aᵀ) :=
    (not_isUnit_holonomicConstraintGram Ψ_phi Ψ_r 0 0 M_bar⁻¹).2
  have huk := buoyConstrainedAccel_solves_forcedConstrainedEOM g (0 : Matrix (Fin 3) (Fin 3) ℝ)
    0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ) K_ee hm hJs hMee Ψ_phi Ψ_r 0 hθ 0 q_dot Q 0 0 0
  simp only [add_zero] at huk
  exact ⟨hMee, hJs, hMbar, hfreq, hpow, hgram, huk.1, huk.2.2.2.2⟩

/-- **Multi-Mode 3D Rotated Flexible `VSWEC^0` Non-Vacuity**: on a two-mode ($N = 2$, $n = 0, 1$)
Legendre shell at a genuinely rotated 3D Euler attitude $\theta = [1/4, 1/3, 1/2]^T$ away from
gimbal lock ($\cos(1/3) > 0$), there exists an explicit nonzero modal deformation vector
$\eta \neq 0$ satisfying the apex no-deformation constraint `IsVSWECApexConstrained` ($\phi = 0$)
while exhibiting strictly nonzero radial deformation at the bottom pole ($\phi = \pi$), with
positive-definite $2 \times 2$ modal mass $M_{ee}$ and $8 \times 8$ generalized mass
$\bar{M}(\theta)$, rank-deficient $3 \times 3$ constraint Gram matrix, and exact Udwadia–Kalaba +
Gauss optimality. -/
theorem twoMode_rotated_vswec_nonvacuity :
    let r : ℝ := 2
    let h : ℝ := 1 / 100
    let E : ℝ := 10 ^ 7
    let ν : ℝ := 3 / 10
    let m : ℝ := 17170
    let g : ℝ := 981 / 100
    let c : ℝ := 8000
    let ρ_s : ℝ := 2700
    let Ω₁_sq : ℝ := 2
    let θ : Fin 3 → ℝ := ![1 / 4, 1 / 3, 1 / 2]
    let v0 : Fin 3 → ℝ := ![1 / 5, -1 / 10, -4 / 5]
    let θ_dot : Fin 3 → ℝ := ![1 / 20, -1 / 30, 1 / 25]
    let J_s : Matrix (Fin 3) (Fin 3) ℝ :=
      ((8 / 3 : ℝ) * Real.pi * ρ_s * h * r ^ 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let Ψ_phi : Fin 2 → ℝ → ℝ := ![legendreMeridionalMode 1 0, legendreMeridionalMode 1 1]
    let Ψ_r : Fin 2 → ℝ → ℝ :=
      ![legendreRadialMode 1 ν (soedelOmegaSq ν h r 0) 0, legendreRadialMode 1 ν Ω₁_sq 1]
    let η : Fin 2 → ℝ := ![Ψ_r 1 0, -Ψ_r 0 0]
    let M_ee := modalMassMatrix ρ_s h r Ψ_phi Ψ_r
    let K_ee := modalStiffnessMatrix E h ν Ψ_phi Ψ_r
    let D_ee := rayleighDampingMatrix (1 / 10) (1 / 1000) M_ee K_ee
    let M_bar := genMassMatrix m J_s M_ee θ
    let A := holonomicJacobianMatrix Ψ_phi Ψ_r 0 θ
    let q_dot : GeneralizedCoordIdx 2 → ℝ := Sum.elim (Sum.elim v0 θ_dot) ![1 / 10, -1 / 10]
    let a_bar := genBiasVec m g J_s 0 0 0 M_ee D_ee K_ee θ η q_dot
    let Q := ptoGenForce c v0
    let q_ddot := vswecApexAccel m J_s M_ee Ψ_phi Ψ_r θ Q a_bar
    let lam := udwadiaMultiplier M_bar A (Q - a_bar) 0
    Real.cos (θ 1) ≠ 0 ∧
      M_ee.PosDef ∧
      M_bar.PosDef ∧
      η ≠ 0 ∧
      IsVSWECApexConstrained Ψ_phi Ψ_r η ∧
      modalRadialDisp Ψ_r η Real.pi ≠ 0 ∧
      ¬IsUnit (A * M_bar⁻¹ * Aᵀ) ∧
      IsForcedConstrainedBuoyEOM m g J_s 0 0 0 M_ee D_ee K_ee
        Ψ_phi Ψ_r 0 θ η q_dot q_ddot lam Q 0 0 0 ∧
      surfaceConstraintModalMatrix Ψ_phi Ψ_r 0 *ᵥ (fun k ↦ q_ddot (Sum.inr k)) = 0 ∧
      IsLeast (gaussCompulsion M_bar (Q - a_bar) '' {x | A *ᵥ x = 0})
        (gaussCompulsion M_bar (Q - a_bar) q_ddot) := by
  intro r h E ν m g c ρ_s Ω₁_sq θ v0 θ_dot J_s Ψ_phi Ψ_r η M_ee K_ee D_ee M_bar A q_dot a_bar
    Q q_ddot lam
  have hν : |ν| < 1 := by norm_num [ν]
  have hm : 0 < m := by norm_num [m]
  have hθ_pos : 0 < Real.cos (θ 1) := by
    apply Real.cos_pos_of_mem_Ioo
    simp only [θ, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Ioo]
    constructor <;> linarith [Real.two_le_pi]
  have hθ : Real.cos (θ 1) ≠ 0 := hθ_pos.ne'
  have hMee : M_ee.PosDef :=
    modalMassMatrix_twoMode_posDef one_ne_zero one_ne_zero (by norm_num [ρ_s])
      (by norm_num [h]) (by norm_num [r]) hν
  have hJs_pos : 0 < (8 / 3 : ℝ) * Real.pi * ρ_s * h * r ^ 4 :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by norm_num [ρ_s]))
      (by norm_num [h])) (by norm_num [r])
  have hJs : J_s.PosDef := Matrix.PosDef.one.smul hJs_pos
  have hMbar : M_bar.PosDef := posDef_genMassMatrix hm hJs hMee hθ
  have hr0_0 : Ψ_r 0 0 = -46 / 13 := by
    simp only [Ψ_r, Matrix.cons_val_zero, legendreRadialMode_apply]
    rw [legendreCos_zero, mul_one, soedelOmegaSq_zero_eq_two_div_one_sub hν]
    norm_num [ν]
  have hr0_pi : Ψ_r 0 Real.pi = -46 / 13 := by
    simp only [Ψ_r, Matrix.cons_val_zero, legendreRadialMode_apply]
    rw [legendreCos_zero, mul_one, soedelOmegaSq_zero_eq_two_div_one_sub hν]
    norm_num [ν]
  have hr1_0 : Ψ_r 1 0 = -46 / 10 := by
    simp only [Ψ_r, Matrix.cons_val_one, Matrix.cons_val_zero, legendreRadialMode_apply]
    rw [legendreCos_one, Real.cos_zero]
    norm_num [ν, Ω₁_sq]
  have hr1_pi : Ψ_r 1 Real.pi = 46 / 10 := by
    simp only [Ψ_r, Matrix.cons_val_one, Matrix.cons_val_zero, legendreRadialMode_apply]
    rw [legendreCos_one, Real.cos_pi]
    norm_num [ν, Ω₁_sq]
  have hη_ne : η ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    simp only [η, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply, hr0_0] at h1
    norm_num at h1
  have hcon : IsVSWECApexConstrained Ψ_phi Ψ_r η := by
    have hpsi_eq : Ψ_phi = fun j : Fin 2 ↦ legendreMeridionalMode (![1, 1] j) (![0, 1] j) := by
      ext j φ; fin_cases j <;> rfl
    rw [hpsi_eq]
    apply (vswecApexConstraint_iff_radial_sum_eq_zero ![1, 1] ![0, 1] Ψ_r η).mpr
    simp only [modalRadialDisp_apply, Fin.sum_univ_two, η, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hbot : modalRadialDisp Ψ_r η Real.pi ≠ 0 := by
    simp only [modalRadialDisp_apply, Fin.sum_univ_two, η, Matrix.cons_val_zero,
      Matrix.cons_val_one, hr0_0, hr0_pi, hr1_0, hr1_pi]
    norm_num
  have hgram : ¬IsUnit (A * M_bar⁻¹ * Aᵀ) :=
    (not_isUnit_holonomicConstraintGram Ψ_phi Ψ_r 0 θ M_bar⁻¹).2
  have huk := buoyConstrainedAccel_solves_forcedConstrainedEOM g (0 : Matrix (Fin 3) (Fin 3) ℝ)
    0 0 D_ee K_ee hm hJs hMee Ψ_phi Ψ_r 0 hθ η q_dot Q 0 0 0
  have hQ_eq : Q + 0 + 0 + 0 = Q := by simp
  refine ⟨hθ, hMee, hMbar, hη_ne, hcon, hbot, hgram, ?_, ?_, ?_⟩
  · simpa only [q_ddot, lam, vswecApexAccel_def, hQ_eq] using huk.2.1
  · simpa only [q_ddot, vswecApexAccel_def, hQ_eq] using huk.2.2.1
  · simpa only [q_ddot, vswecApexAccel_def, hQ_eq] using huk.2.2.2.2

/-- **Equatorial Constraint Non-Vacuity**: on the two-mode ($n = 0, 2$) Legendre basis with
$\nu = 0.3, r = 2, h = 0.01$, there exists an explicit nonzero modal deformation vector
$\eta \neq 0$ satisfying `IsVSWECEquatorialConstrained` ($\phi_c = \pi / 2$) while exhibiting
strictly nonzero radial deformation at the apex ($\phi = 0$). -/
theorem vswecEquatorialConstraint_nonvacuity :
    let ν : ℝ := 3 / 10
    let r : ℝ := 2
    let h : ℝ := 1 / 100
    let Ω₂_sq : ℝ := 2
    let Ψ_phi : Fin 2 → ℝ → ℝ := ![legendreMeridionalMode 1 0, legendreMeridionalMode 1 2]
    let Ψ_r : Fin 2 → ℝ → ℝ :=
      ![legendreRadialMode 1 ν (soedelOmegaSq ν h r 0) 0, legendreRadialMode 1 ν Ω₂_sq 2]
    let η : Fin 2 → ℝ := ![Ψ_r 1 (Real.pi / 2), -Ψ_r 0 (Real.pi / 2)]
    η ≠ 0 ∧
      IsVSWECEquatorialConstrained Ψ_phi Ψ_r η ∧
      modalRadialDisp Ψ_r η 0 ≠ 0 := by
  intro ν r h Ω₂_sq Ψ_phi Ψ_r η
  have hν : |ν| < 1 := by norm_num [ν]
  have hphi0 : Ψ_phi 0 (Real.pi / 2) = 0 := by
    simp only [Ψ_phi, Matrix.cons_val_zero, legendreMeridionalMode_apply]
    rw [funext legendreCos_zero, deriv_const, mul_zero]
  have hphi2 : Ψ_phi 1 (Real.pi / 2) = 0 := by
    simp only [Ψ_phi, Matrix.cons_val_one, Matrix.cons_val_zero, legendreMeridionalMode_apply]
    rw [(hasDerivAt_legendreCos 2 (Real.pi / 2)).deriv, legendrePoly_two]
    simp [Real.cos_pi_div_two]
  have hr0_eq : Ψ_r 0 (Real.pi / 2) = -46 / 13 := by
    simp only [Ψ_r, Matrix.cons_val_zero, legendreRadialMode_apply]
    rw [legendreCos_zero, mul_one, soedelOmegaSq_zero_eq_two_div_one_sub hν]
    norm_num [ν]
  have hr0_ap : Ψ_r 0 0 = -46 / 13 := by
    simp only [Ψ_r, Matrix.cons_val_zero, legendreRadialMode_apply]
    rw [legendreCos_zero, mul_one, soedelOmegaSq_zero_eq_two_div_one_sub hν]
    norm_num [ν]
  have hr2_eq : Ψ_r 1 (Real.pi / 2) = 23 / 10 := by
    simp only [Ψ_r, Matrix.cons_val_one, Matrix.cons_val_zero, legendreRadialMode_apply,
      legendreCos_apply, legendrePoly_two]
    simp [Real.cos_pi_div_two]
    norm_num [ν, Ω₂_sq]
  have hr2_ap : Ψ_r 1 0 = -23 / 5 := by
    simp only [Ψ_r, Matrix.cons_val_one, Matrix.cons_val_zero, legendreRadialMode_apply,
      legendreCos_apply, legendrePoly_two]
    simp [Real.cos_zero]
    norm_num [ν, Ω₂_sq]
  have hη_ne : η ≠ 0 := by
    intro h0
    have hval := congrFun h0 0
    simp only [η, Matrix.cons_val_zero, hr2_eq, Pi.zero_apply] at hval
    norm_num at hval
  have hcon : IsVSWECEquatorialConstrained Ψ_phi Ψ_r η := by
    rw [isVSWECEquatorialConstrained_iff, isHolonomicSurfaceConstrained_iff,
      surfaceConstraintModalMatrix_def, modalShapeMatrix_mulVec]
    ext a
    fin_cases a
    · simp [Fin.isValue, modalMeridionalDisp_apply, Fin.sum_univ_two, hphi0, hphi2]
    · simp [Fin.isValue]
    · simp only [Fin.isValue, Pi.zero_apply, modalRadialDisp_apply, Fin.sum_univ_two, η,
        Matrix.cons_val_zero, Matrix.cons_val_one, hr0_eq, hr2_eq]
      norm_num
  have hapex : modalRadialDisp Ψ_r η 0 ≠ 0 := by
    simp only [modalRadialDisp_apply, Fin.sum_univ_two, η, Matrix.cons_val_zero,
      Matrix.cons_val_one, hr0_eq, hr0_ap, hr2_eq, hr2_ap]
    norm_num
  exact ⟨hη_ne, hcon, hapex⟩

end NonVacuity

attribute [nolint defsWithUnderscore]
  vswecUnconstrainedAccel IsVSWECApexConstrained vswecApexAccel
  IsVSWECEquatorialConstrained vswecEquatorialAccel IsFSBHeaveEOM

end Papers.arxiv_2201_08942
