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

public import Papers.arxiv_2201_08942.Kinematics

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Kinetic and Potential Energies of Spherical Shell Buoys

Formalization of Subsections 2.2 and 2.3 of Mohamed A. Shabara and Ossama Abdelkhalik,
*On The Dynamics Of Variable-Shape Wave Energy Converters* (`arXiv:2201.08942v2`,
`bare_jrnl_new_sample4.tex`).

## Main declarations

- **Subsection 2.2 (Kinetic energy & spherical-shell integrals)**:
  `skew_transpose_mul_self_eq_mul_transpose`, `kineticQuadraticIntegrand_eq_repaired_gram`,
  `surfaceInertialPos_speed_sq_eq_repaired_gram`, `printedEq35Quadratic`,
  `printed_eq35_ne_kinetic_norm_sq`, `printed_eq35_surface_integral_ne`, `transKineticEnergy`,
  `rotKineticEnergy`, `shellDeformKineticEnergy`, `decoupledBuoyKineticEnergy`,
  `shellDeformKineticEnergy_eq_double_integral`, `sphericalShell_mass_integral`,
  `undeformedShell_com_lever_integral_eq_zero`, `undeformedShell_inertia_integral_eq_isotropic`.
- **Subsection 2.3 (Gravitational & membrane strain potential energies)**:
  `gravPotentialEnergy`, `gravPotentialEnergy_eq_double_integral`, `meridionalStrain`,
  `circumferentialStrain`, `shellStrainEnergy`, `shellStrainEnergy_eq_double_integral`,
  `shellStrainEnergy_eq_cancelled_radius`, `shellStrainEnergy_nonneg`, `totalBuoyPotentialEnergy`,
  `totalBuoyPotentialEnergy_eq_double_integral`.

## Source correspondence

From `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`):
- Eqs. (12)–(16): `skew_transpose_mul_self_eq_mul_transpose`,
  `kineticQuadraticIntegrand_eq_repaired_gram`, `surfaceInertialPos_speed_sq_eq_repaired_gram`,
  `printedEq35Quadratic`, `printed_eq35_ne_kinetic_norm_sq`,
  `printed_eq35_surface_integral_ne`.
- Eqs. (17)–(19): `transKineticEnergy`, `rotKineticEnergy`, `shellDeformKineticEnergy`,
  `decoupledBuoyKineticEnergy`, `shellDeformKineticEnergy_eq_double_integral`,
  `sphericalShell_mass_integral`, `undeformedShell_com_lever_integral_eq_zero`,
  `undeformedShell_inertia_integral_eq_isotropic`.
- Eq. (20): `gravPotentialEnergy`, `gravPotentialEnergy_eq_double_integral`.
- Eqs. (21)–(25): `meridionalStrain`, `circumferentialStrain`, `shellStrainEnergy`,
  `shellStrainEnergy_eq_double_integral`, `shellStrainEnergy_eq_cancelled_radius`,
  `shellStrainEnergy_nonneg`, `totalBuoyPotentialEnergy`,
  `totalBuoyPotentialEnergy_eq_double_integral`.
-/

public section

namespace Papers.arxiv_2201_08942

open Dynamics Matrix MeasureTheory
open scoped Matrix

section KineticEnergy

/-- Skew-symmetric matrices commute with their transposes: $H^T H = H H^T$ when $H^T = -H$. -/
theorem skew_transpose_mul_self_eq_mul_transpose {n : Type*} [Fintype n]
    {H : Matrix n n ℝ} (hH : Hᵀ = -H) : Hᵀ * H = H * Hᵀ := by
  rw [hH, neg_mul, mul_neg]

private lemma mulVec_dotProduct_mulVec (A B : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 → ℝ) :
    (A *ᵥ x) ⬝ᵥ (B *ᵥ y) = x ⬝ᵥ ((Aᵀ * B) *ᵥ y) := by
  rw [dotProduct_comm (A *ᵥ x), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, dotProduct_comm]

/-- **Repaired block-Gram kinetic energy quadratic form**: for orthogonal matrices
$C_{sa}, C_{se} \in \mathrm{O}(3)$ and skew-symmetric $H^T = -H$, the squared Euclidean speed
$\|C_{sa} v_{sa} - H \omega_{sa} + C_{se} v_{dmc}\|^2$ equals the symmetric $3 \times 3$-block
quadratic form whose lower-triangular blocks $-H^T C_{sa}$, $C_{se}^T C_{sa}$, and $-C_{se}^T H$
are the transposes of $-C_{sa}^T H$, $C_{sa}^T C_{se}$, and $-H^T C_{se}$. -/
theorem kineticQuadraticIntegrand_eq_repaired_gram
    {C_sa C_se H : Matrix (Fin 3) (Fin 3) ℝ}
    (hC_sa : C_sa ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hC_se : C_se ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hH : Hᵀ = -H) (v_sa ω_sa v_dmc : Fin 3 → ℝ) :
    (C_sa *ᵥ v_sa - H *ᵥ ω_sa + C_se *ᵥ v_dmc) ⬝ᵥ
        (C_sa *ᵥ v_sa - H *ᵥ ω_sa + C_se *ᵥ v_dmc) =
      v_sa ⬝ᵥ (v_sa - (C_saᵀ * H) *ᵥ ω_sa + (C_saᵀ * C_se) *ᵥ v_dmc) +
        ω_sa ⬝ᵥ (-(Hᵀ * C_sa) *ᵥ v_sa + (H * Hᵀ) *ᵥ ω_sa - (Hᵀ * C_se) *ᵥ v_dmc) +
        v_dmc ⬝ᵥ ((C_seᵀ * C_sa) *ᵥ v_sa - (C_seᵀ * H) *ᵥ ω_sa + v_dmc) := by
  have h1 : C_saᵀ * C_sa = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hC_sa
  have h2 : C_seᵀ * C_se = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hC_se
  have h3 : H * Hᵀ = Hᵀ * H := (skew_transpose_mul_self_eq_mul_transpose hH).symm
  simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
    Matrix.neg_mulVec, dotProduct_neg]
  simp only [mulVec_dotProduct_mulVec]
  rw [h1, h2, h3]
  simp only [Matrix.one_mulVec]
  ring

/-- **Direct inertial-speed-squared identity**: along any differentiable trajectory satisfying the
hypotheses of `surfaceInertialPos_body_vel_eq`, the inertial squared speed $v_{dma} \cdot v_{dma}$
of the surface element equals the repaired symmetric block-Gram quadratic form. -/
theorem surfaceInertialPos_speed_sq_eq_repaired_gram
    {r φ θ t u_dot v_dot : ℝ} {r_sa : ℝ → Fin 3 → ℝ} {v_sa ω_sa v_dma : Fin 3 → ℝ}
    {C_sa : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {u v : ℝ → ℝ → ℝ}
    (hr_sa : ∀ i, HasDerivAt (fun s ↦ r_sa s i) (v_sa i) t)
    (hC_SO : C_sa t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hC_deriv : ∀ i j, HasDerivAt (fun s ↦ C_sa s i j)
      (-(TauCeti.crossProductMatrix ℝ ω_sa * C_sa t) i j) t)
    (hu : HasDerivAt (fun s ↦ u φ s) u_dot t) (hv : HasDerivAt (fun s ↦ v φ s) v_dot t)
    (hv_dma : ∀ i, HasDerivAt (fun s ↦ surfaceInertialPos r r_sa C_sa φ θ u v s i) (v_dma i) t) :
    let C_se := surfaceToBodyDCM φ θ
    let H := shellLeverSkew C_se (undeformedSurfVec r) (axisymDisp u v φ t)
    let v_dmc : Fin 3 → ℝ := ![u_dot, 0, v_dot]
    v_dma ⬝ᵥ v_dma =
      v_sa ⬝ᵥ (v_sa - ((C_sa t)ᵀ * H) *ᵥ ω_sa + ((C_sa t)ᵀ * C_se) *ᵥ v_dmc) +
        ω_sa ⬝ᵥ (-(Hᵀ * C_sa t) *ᵥ v_sa + (H * Hᵀ) *ᵥ ω_sa - (Hᵀ * C_se) *ᵥ v_dmc) +
        v_dmc ⬝ᵥ ((C_seᵀ * C_sa t) *ᵥ v_sa - (C_seᵀ * H) *ᵥ ω_sa + v_dmc) := by
  intro C_se H v_dmc
  have horth : (C_sa t *ᵥ v_dma) ⬝ᵥ (C_sa t *ᵥ v_dma) = v_dma ⬝ᵥ v_dma := by
    rw [mulVec_dotProduct_mulVec, (Matrix.mem_orthogonalGroup_iff' _ _).mp hC_SO.1,
      Matrix.one_mulVec]
  rw [← horth, surfaceInertialPos_body_vel_eq hr_sa hC_SO hC_deriv hu hv hv_dma,
    shellVelBlockMat_mulVec]
  exact kineticQuadraticIntegrand_eq_repaired_gram hC_SO.1
    (surfaceToBodyDCM_mem_specialOrthogonalGroup φ θ).1 (transpose_shellLeverSkew _ _ _) _ _ _

/-- The literal off-diagonal quadratic form where the `(2,1)`, `(3,1)`, and `(3,2)`
lower-triangular blocks are written as `-C_{sa}^T H`, `C_{sa}^T C_{se}`, and `-H^T C_{se}` without
transposes. -/
def printedEq35Quadratic (C_sa C_se H : Matrix (Fin 3) (Fin 3) ℝ)
    (v_sa ω_sa v_dmc : Fin 3 → ℝ) : ℝ :=
  v_sa ⬝ᵥ (v_sa - (C_saᵀ * H) *ᵥ ω_sa + (C_saᵀ * C_se) *ᵥ v_dmc) +
    ω_sa ⬝ᵥ (-(C_saᵀ * H) *ᵥ v_sa + (H * Hᵀ) *ᵥ ω_sa - (Hᵀ * C_se) *ᵥ v_dmc) +
    v_dmc ⬝ᵥ ((C_saᵀ * C_se) *ᵥ v_sa - (Hᵀ * C_se) *ᵥ ω_sa + v_dmc)

/-- Definitional expansion of `printedEq35Quadratic`. -/
theorem printedEq35Quadratic_def (C_sa C_se H : Matrix (Fin 3) (Fin 3) ℝ)
    (v_sa ω_sa v_dmc : Fin 3 → ℝ) :
    printedEq35Quadratic C_sa C_se H v_sa ω_sa v_dmc =
      v_sa ⬝ᵥ (v_sa - (C_saᵀ * H) *ᵥ ω_sa + (C_saᵀ * C_se) *ᵥ v_dmc) +
        ω_sa ⬝ᵥ (-(C_saᵀ * H) *ᵥ v_sa + (H * Hᵀ) *ᵥ ω_sa - (Hᵀ * C_se) *ᵥ v_dmc) +
        v_dmc ⬝ᵥ ((C_saᵀ * C_se) *ᵥ v_sa - (Hᵀ * C_se) *ᵥ ω_sa + v_dmc)  := by rfl

/-- Evaluation of `printedEq35Quadratic`. -/
@[simp, grind =]
theorem printedEq35Quadratic_apply (C_sa C_se H : Matrix (Fin 3) (Fin 3) ℝ)
    (v_sa ω_sa v_dmc : Fin 3 → ℝ) :
    printedEq35Quadratic C_sa C_se H v_sa ω_sa v_dmc =
      v_sa ⬝ᵥ (v_sa - (C_saᵀ * H) *ᵥ ω_sa + (C_saᵀ * C_se) *ᵥ v_dmc) +
        ω_sa ⬝ᵥ (-(C_saᵀ * H) *ᵥ v_sa + (H * Hᵀ) *ᵥ ω_sa - (Hᵀ * C_se) *ᵥ v_dmc) +
        v_dmc ⬝ᵥ ((C_saᵀ * C_se) *ᵥ v_sa - (Hᵀ * C_se) *ᵥ ω_sa + v_dmc)  := by rfl

/-- **Equatorial axisymmetric counterexample to the asymmetric off-diagonal quadratic form**:
at the non-pole colatitude $\phi = \pi/2, \theta = 0$ with
$C_{sa} = C_1(0) C_2(0) C_3(\pi/2) \in \mathrm{SO}(3)$,
$C_{se} = C_{se}(\pi/2, 0) \in \mathrm{SO}(3)$, $r = 2$, $v_{sa} = [0, -1, 0]^T$,
$\omega_{sa} = 0$, and axisymmetric radial breathing velocity
$v_{dmc} = \mathrm{axisymDisp}\,0\,1\,(\pi/2)\,0 = [0, 0, 1]^T$ ($v_{dmc,2} = 0$), the true
squared inertial speed is $0$ whereas `printedEq35Quadratic` evaluates to $1 \neq 0$. -/
theorem printed_eq35_ne_kinetic_norm_sq :
    let C_sa := euler321DCM 0 0 (Real.pi / 2)
    let C_se := surfaceToBodyDCM (Real.pi / 2) 0
    let H := shellLeverSkew C_se (undeformedSurfVec 2) 0
    let v_sa : Fin 3 → ℝ := ![0, -1, 0]
    let ω_sa : Fin 3 → ℝ := 0
    let v_dmc : Fin 3 → ℝ := axisymDisp (fun _ _ ↦ 0) (fun _ _ ↦ 1) (Real.pi / 2) 0
    C_sa ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      C_se ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      v_dmc 1 = 0 ∧
      (C_sa *ᵥ v_sa - H *ᵥ ω_sa + C_se *ᵥ v_dmc) ⬝ᵥ
          (C_sa *ᵥ v_sa - H *ᵥ ω_sa + C_se *ᵥ v_dmc) = 0 ∧
      printedEq35Quadratic C_sa C_se H v_sa ω_sa v_dmc = 1 ∧
      printedEq35Quadratic C_sa C_se H v_sa ω_sa v_dmc ≠
        (C_sa *ᵥ v_sa - H *ᵥ ω_sa + C_se *ᵥ v_dmc) ⬝ᵥ
          (C_sa *ᵥ v_sa - H *ᵥ ω_sa + C_se *ᵥ v_dmc) := by
  intro C_sa C_se H v_sa ω_sa v_dmc
  have hC_sa : C_sa ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    euler321DCM_mem_specialOrthogonalGroup _ _ _
  have hC_se : C_se ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    surfaceToBodyDCM_mem_specialOrthogonalGroup _ _
  have hv_axisym : v_dmc 1 = 0 := by simp [v_dmc]
  have hC_sa_mul : C_sa *ᵥ v_sa = ![-1, 0, 0] := by
    ext i
    fin_cases i <;>
      simp [C_sa, v_sa, euler321DCM_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hC_se_mul : C_se *ᵥ v_dmc = ![1, 0, 0] := by
    simpa [C_se, v_dmc, axisymDisp_def, Real.sin_pi_div_two, Real.cos_pi_div_two] using
      surfaceToBodyDCM_mulVec_undeformed (Real.pi / 2) 0 1
  have hvel0 : C_sa *ᵥ v_sa - H *ᵥ ω_sa + C_se *ᵥ v_dmc = 0 := by
    rw [hC_sa_mul, hC_se_mul]
    simp only [ω_sa, Matrix.mulVec_zero, sub_zero]
    ext i; fin_cases i <;> simp
  have htrue : (C_sa *ᵥ v_sa - H *ᵥ ω_sa + C_se *ᵥ v_dmc) ⬝ᵥ
      (C_sa *ᵥ v_sa - H *ᵥ ω_sa + C_se *ᵥ v_dmc) = 0 := by
    rw [hvel0, zero_dotProduct]
  have hcross1 : (C_saᵀ * C_se) *ᵥ v_dmc = ![0, 1, 0] := by
    rw [← Matrix.mulVec_mulVec, hC_se_mul]
    ext i
    fin_cases i <;>
      simp [C_sa, euler321DCM_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hC_se_vsa : C_se *ᵥ v_sa = ![0, -1, 0] := by
    ext i
    fin_cases i <;>
      simp [C_se, v_sa, surfaceToBodyDCM_eq_rotMatZ_mul_rotMatY, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hcross2 : (C_saᵀ * C_se) *ᵥ v_sa = ![1, 0, 0] := by
    rw [← Matrix.mulVec_mulVec, hC_se_vsa]
    ext i
    fin_cases i <;>
      simp [C_sa, euler321DCM_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hprinted : printedEq35Quadratic C_sa C_se H v_sa ω_sa v_dmc = 1 := by
    rw [printedEq35Quadratic_apply]
    simp only [ω_sa, Matrix.mulVec_zero, sub_zero, zero_dotProduct, add_zero, hcross1, hcross2]
    simp only [dotProduct, Fin.sum_univ_three, v_sa, v_dmc, axisymDisp_def]
    norm_num
  exact ⟨hC_sa, hC_se, hv_axisym, htrue, hprinted, by rw [hprinted, htrue]; norm_num⟩

/-- Translational rigid-body kinetic energy
$\mathcal{T}_x = \frac{1}{2} v_{sa}^T (m I_3) v_{sa}$. -/
noncomputable def transKineticEnergy (m : ℝ) (v_sa : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct v_sa ((m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v_sa)

/-- Definitional expansion of `transKineticEnergy`. -/
theorem transKineticEnergy_def (m : ℝ) (v_sa : Fin 3 → ℝ) :
    transKineticEnergy m v_sa =
      (1 / 2 : ℝ) * dotProduct v_sa ((m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v_sa)  := by rfl

/-- Evaluation of `transKineticEnergy`. -/
@[simp, grind =]
theorem transKineticEnergy_apply (m : ℝ) (v_sa : Fin 3 → ℝ) :
    transKineticEnergy m v_sa =
      (1 / 2 : ℝ) * dotProduct v_sa ((m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v_sa)  := by rfl

/-- Simplified scalar form $\mathcal{T}_x = \frac{1}{2} m (v_{sa} \cdot v_{sa})$. -/
theorem transKineticEnergy_eq (m : ℝ) (v_sa : Fin 3 → ℝ) :
    transKineticEnergy m v_sa = (1 / 2 : ℝ) * m * dotProduct v_sa v_sa := by
  rw [transKineticEnergy_apply, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, mul_assoc]

/-- Rotational kinetic energy $\mathcal{T}_\omega = \frac{1}{2} \omega_{sa}^T \mathcal{J}_s
\omega_{sa}$. -/
noncomputable def rotKineticEnergy (J_s : Matrix (Fin 3) (Fin 3) ℝ) (ω_sa : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct ω_sa (J_s *ᵥ ω_sa)

/-- Definitional expansion of `rotKineticEnergy`. -/
theorem rotKineticEnergy_def (J_s : Matrix (Fin 3) (Fin 3) ℝ) (ω_sa : Fin 3 → ℝ) :
    rotKineticEnergy J_s ω_sa = (1 / 2 : ℝ) * dotProduct ω_sa (J_s *ᵥ ω_sa)  := by rfl

/-- Evaluation of `rotKineticEnergy`. -/
@[simp, grind =]
theorem rotKineticEnergy_apply (J_s : Matrix (Fin 3) (Fin 3) ℝ) (ω_sa : Fin 3 → ℝ) :
    rotKineticEnergy J_s ω_sa = (1 / 2 : ℝ) * dotProduct ω_sa (J_s *ᵥ ω_sa)  := by rfl

/-- Axisymmetric spherical-shell deformation kinetic energy:
$\mathcal{T}_s = \frac{1}{2}(2\pi\rho h) \int_0^\pi (\dot{u}(\phi)^2 + \dot{v}(\phi)^2)
r^2 \sin\phi\,d\phi$. -/
noncomputable def shellDeformKineticEnergy (ρ h r : ℝ) (u_dot v_dot : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (2 * Real.pi * ρ * h) *
    ∫ φ in (0 : ℝ)..Real.pi, (u_dot φ ^ 2 + v_dot φ ^ 2) * r ^ 2 * Real.sin φ

/-- Definitional expansion of `shellDeformKineticEnergy`. -/
theorem shellDeformKineticEnergy_def (ρ h r : ℝ) (u_dot v_dot : ℝ → ℝ) :
    shellDeformKineticEnergy ρ h r u_dot v_dot =
      (1 / 2 : ℝ) * (2 * Real.pi * ρ * h) *
        ∫ φ in (0 : ℝ)..Real.pi, (u_dot φ ^ 2 + v_dot φ ^ 2) * r ^ 2 * Real.sin φ  := by rfl

/-- Evaluation of `shellDeformKineticEnergy`. -/
@[simp, grind =]
theorem shellDeformKineticEnergy_apply (ρ h r : ℝ) (u_dot v_dot : ℝ → ℝ) :
    shellDeformKineticEnergy ρ h r u_dot v_dot =
      (1 / 2 : ℝ) * (2 * Real.pi * ρ * h) *
        ∫ φ in (0 : ℝ)..Real.pi, (u_dot φ ^ 2 + v_dot φ ^ 2) * r ^ 2 * Real.sin φ  := by rfl

/-- Total decoupled kinetic energy $\mathcal{T} = \mathcal{T}_x + \mathcal{T}_\omega +
\mathcal{T}_s$ of the spherical variable-shape buoy. -/
noncomputable def decoupledBuoyKineticEnergy (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (ρ h r : ℝ) (v_sa ω_sa : Fin 3 → ℝ) (u_dot v_dot : ℝ → ℝ) : ℝ :=
  transKineticEnergy m v_sa + rotKineticEnergy J_s ω_sa + shellDeformKineticEnergy ρ h r u_dot v_dot

/-- Definitional expansion of `decoupledBuoyKineticEnergy`. -/
theorem decoupledBuoyKineticEnergy_def (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (ρ h r : ℝ) (v_sa ω_sa : Fin 3 → ℝ) (u_dot v_dot : ℝ → ℝ) :
    decoupledBuoyKineticEnergy m J_s ρ h r v_sa ω_sa u_dot v_dot =
      transKineticEnergy m v_sa + rotKineticEnergy J_s ω_sa +
        shellDeformKineticEnergy ρ h r u_dot v_dot  := by rfl

/-- Evaluation of `decoupledBuoyKineticEnergy`. -/
@[simp, grind =]
theorem decoupledBuoyKineticEnergy_apply (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (ρ h r : ℝ) (v_sa ω_sa : Fin 3 → ℝ) (u_dot v_dot : ℝ → ℝ) :
    decoupledBuoyKineticEnergy m J_s ρ h r v_sa ω_sa u_dot v_dot =
      transKineticEnergy m v_sa + rotKineticEnergy J_s ω_sa +
        shellDeformKineticEnergy ρ h r u_dot v_dot  := by rfl

/-- Azimuthal reduction for the spherical-shell deformation kinetic energy: integrating
$[\dot{u}(\phi), 0, \dot{v}(\phi)] \cdot [\dot{u}(\phi), 0, \dot{v}(\phi)]\,r^2\sin\phi$ over
$\theta \in [0, 2\pi]$ and $\phi \in [0, \pi]$ gives `shellDeformKineticEnergy`. -/
theorem shellDeformKineticEnergy_eq_double_integral (ρ h r : ℝ) (u_dot v_dot : ℝ → ℝ) :
    (1 / 2 : ℝ) * ρ * h *
        ∫ φ in (0 : ℝ)..Real.pi,
          ∫ _θ in (0 : ℝ)..(2 * Real.pi),
            dotProduct ![u_dot φ, 0, v_dot φ] ![u_dot φ, 0, v_dot φ] * r ^ 2 * Real.sin φ =
      shellDeformKineticEnergy ρ h r u_dot v_dot := by
  have hinner : ∀ φ : ℝ,
      (∫ _θ in (0 : ℝ)..(2 * Real.pi),
        dotProduct ![u_dot φ, 0, v_dot φ] ![u_dot φ, 0, v_dot φ] * r ^ 2 * Real.sin φ) =
      (2 * Real.pi) * ((u_dot φ ^ 2 + v_dot φ ^ 2) * r ^ 2 * Real.sin φ) := fun φ ↦ by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  rw [shellDeformKineticEnergy_apply]
  ring

private lemma integral_cos_two_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 := by
  simp [integral_cos]

private lemma integral_sin_two_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ = 0 := by
  simp [integral_sin]

private lemma integral_cos_mul_sin_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin θ = 0 := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x ↦ Real.sin x ^ 2 / 2) (Real.cos θ * Real.sin θ) θ := fun θ _ ↦ by
    have h := ((Real.hasDerivAt_sin θ).pow 2).div_const 2
    refine h.congr_deriv ?_
    ring
  have hc : Continuous (fun x ↦ Real.cos x * Real.sin x) :=
    Real.continuous_cos.mul Real.continuous_sin
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp [Real.sin_two_pi]

private lemma integral_cos_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x ↦ x / 2 + Real.sin x * Real.cos x / 2) (Real.cos θ ^ 2) θ :=
    fun θ _ ↦ by
      have h := ((hasDerivAt_id θ).div_const 2).add
        (((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)).div_const 2)
      refine h.congr_deriv ?_
      linarith [Real.sin_sq_add_cos_sq θ]
  have hc : Continuous (fun x ↦ Real.cos x ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp [Real.sin_two_pi]

private lemma integral_sin_sq_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 = Real.pi := by
  have hsub : (fun x ↦ Real.sin x ^ 2) = fun x ↦ 1 - Real.cos x ^ 2 := funext fun x ↦ by
    linarith [Real.sin_sq_add_cos_sq x]
  have hc : Continuous (fun x ↦ Real.cos x ^ 2) := by fun_prop
  rw [hsub, intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, integral_cos_sq_two_pi]
  ring

private lemma integral_sin_pi : ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ = 2 := by
  simp [integral_sin]
  norm_num

private lemma integral_cos_mul_sin_pi :
    ∫ φ in (0 : ℝ)..Real.pi, Real.cos φ * Real.sin φ = 0 := by
  have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun x ↦ Real.sin x ^ 2 / 2) (Real.cos φ * Real.sin φ) φ := fun φ _ ↦ by
    have h := ((Real.hasDerivAt_sin φ).pow 2).div_const 2
    refine h.congr_deriv ?_
    ring
  have hc : Continuous (fun x ↦ Real.cos x * Real.sin x) :=
    Real.continuous_cos.mul Real.continuous_sin
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp

private lemma integral_sin_cube_pi :
    ∫ φ in (0 : ℝ)..Real.pi, Real.sin φ ^ 3 = 4 / 3 := by
  have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun x ↦ -Real.cos x + Real.cos x ^ 3 / 3) (Real.sin φ ^ 3) φ :=
    fun φ _ ↦ by
      have h := (Real.hasDerivAt_cos φ).neg.add (((Real.hasDerivAt_cos φ).pow 3).div_const 3)
      refine h.congr_deriv ?_
      simp only [Nat.reduceSub, Nat.cast_ofNat]
      linear_combination -(Real.sin φ) * Real.sin_sq_add_cos_sq φ
  have hc : Continuous (fun x ↦ Real.sin x ^ 3) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp
  norm_num

private lemma integral_cos_sq_mul_sin_pi :
    ∫ φ in (0 : ℝ)..Real.pi, Real.cos φ ^ 2 * Real.sin φ = 2 / 3 := by
  have hsub : (fun x ↦ Real.cos x ^ 2 * Real.sin x) = fun x ↦ Real.sin x - Real.sin x ^ 3 :=
    funext fun x ↦ by linear_combination (Real.sin x) * Real.sin_sq_add_cos_sq x
  have hc : Continuous (fun x ↦ Real.sin x ^ 3) := by fun_prop
  rw [hsub, intervalIntegral.integral_sub (Real.continuous_sin.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),
    integral_sin_pi, integral_sin_cube_pi]
  norm_num

/-- **Full-sphere surface-integral counterexample to `printedEq35Quadratic`**:
for any $\rho, h, r > 0$, on the smooth pole-regular axisymmetric velocity mode
$\dot{u}(\phi) = -\sin\phi$, $\dot{v}(\phi) = \cos\phi$ ($\dot{u}(0) = \dot{u}(\pi) = 0$,
$v_{dmc,2}(\phi) = 0$) with $C_{sa} = C_1(0) C_2(\pi/2) C_3(0) \in \mathrm{SO}(3)$,
$v_{sa} = [-1, 0, 0]^T$, and $\omega_{sa} = 0$, the true surface kinetic energy integral over
$(\phi, \theta) \in [0, \pi] \times [0, 2\pi]$ vanishes identically while the surface integral of
`printedEq35Quadratic` evaluates to $\frac{2}{3}\pi \rho h r^2 > 0$. -/
theorem printed_eq35_surface_integral_ne {ρ h r : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (hr : 0 < r) :
    let C_sa := euler321DCM 0 (Real.pi / 2) 0
    let v_sa : Fin 3 → ℝ := ![-1, 0, 0]
    let ω_sa : Fin 3 → ℝ := 0
    let u_dot : ℝ → ℝ := fun φ ↦ -Real.sin φ
    let v_dot : ℝ → ℝ := fun φ ↦ Real.cos φ
    let v_dmc : ℝ → Fin 3 → ℝ := fun φ ↦
      axisymDisp (fun ψ _ ↦ u_dot ψ) (fun ψ _ ↦ v_dot ψ) φ 0
    let H (φ θ : ℝ) := shellLeverSkew (surfaceToBodyDCM φ θ) (undeformedSurfVec r) 0
    C_sa ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      u_dot 0 = 0 ∧ u_dot Real.pi = 0 ∧ (∀ φ, v_dmc φ 1 = 0) ∧
      (1 / 2 : ℝ) * (∫ φ in (0 : ℝ)..Real.pi, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((C_sa *ᵥ v_sa - H φ θ *ᵥ ω_sa + surfaceToBodyDCM φ θ *ᵥ v_dmc φ) ⬝ᵥ
          (C_sa *ᵥ v_sa - H φ θ *ᵥ ω_sa + surfaceToBodyDCM φ θ *ᵥ v_dmc φ)) *
            (ρ * h * r ^ 2 * Real.sin φ)) = 0 ∧
      (1 / 2 : ℝ) * (∫ φ in (0 : ℝ)..Real.pi, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        printedEq35Quadratic C_sa (surfaceToBodyDCM φ θ) (H φ θ) v_sa ω_sa (v_dmc φ) *
          (ρ * h * r ^ 2 * Real.sin φ)) = (2 / 3 : ℝ) * Real.pi * ρ * h * r ^ 2 ∧
      (1 / 2 : ℝ) * (∫ φ in (0 : ℝ)..Real.pi, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        printedEq35Quadratic C_sa (surfaceToBodyDCM φ θ) (H φ θ) v_sa ω_sa (v_dmc φ) *
          (ρ * h * r ^ 2 * Real.sin φ)) ≠
        (1 / 2 : ℝ) * (∫ φ in (0 : ℝ)..Real.pi, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((C_sa *ᵥ v_sa - H φ θ *ᵥ ω_sa + surfaceToBodyDCM φ θ *ᵥ v_dmc φ) ⬝ᵥ
            (C_sa *ᵥ v_sa - H φ θ *ᵥ ω_sa + surfaceToBodyDCM φ θ *ᵥ v_dmc φ)) *
              (ρ * h * r ^ 2 * Real.sin φ)) := by
  intro C_sa v_sa ω_sa u_dot v_dot v_dmc H
  have hC_sa : C_sa ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    euler321DCM_mem_specialOrthogonalGroup _ _ _
  have hu0 : u_dot 0 = 0 := by simp [u_dot]
  have hupi : u_dot Real.pi = 0 := by simp [u_dot]
  have hv1 : ∀ φ, v_dmc φ 1 = 0 := fun φ ↦ by simp [v_dmc]
  have hC_sa_vsa : C_sa *ᵥ v_sa = ![0, 0, -1] := by
    ext i
    fin_cases i <;>
      simp [C_sa, v_sa, euler321DCM_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hC_se_vdmc : ∀ φ θ, surfaceToBodyDCM φ θ *ᵥ v_dmc φ = ![0, 0, 1] := fun φ θ ↦ by
    ext i
    fin_cases i
    · simp only [surfaceToBodyDCM_eq_rotMatZ_mul_rotMatY, v_dmc, axisymDisp_def, u_dot, v_dot,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, rotMatZ_apply,
        rotMatY_apply, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      ring
    · simp only [surfaceToBodyDCM_eq_rotMatZ_mul_rotMatY, v_dmc, axisymDisp_def, u_dot, v_dot,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, rotMatZ_apply,
        rotMatY_apply, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      ring
    · simp only [surfaceToBodyDCM_eq_rotMatZ_mul_rotMatY, v_dmc, axisymDisp_def, u_dot, v_dot,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply, rotMatZ_apply,
        rotMatY_apply, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      linear_combination Real.sin_sq_add_cos_sq φ
  have hvel0 : ∀ φ θ,
      C_sa *ᵥ v_sa - H φ θ *ᵥ ω_sa + surfaceToBodyDCM φ θ *ᵥ v_dmc φ = 0 := fun φ θ ↦ by
    rw [hC_sa_vsa, hC_se_vdmc φ θ]
    simp only [ω_sa, Matrix.mulVec_zero, sub_zero]
    ext i; fin_cases i <;> simp
  have htrue_int : (1 / 2 : ℝ) * (∫ φ in (0 : ℝ)..Real.pi, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((C_sa *ᵥ v_sa - H φ θ *ᵥ ω_sa + surfaceToBodyDCM φ θ *ᵥ v_dmc φ) ⬝ᵥ
        (C_sa *ᵥ v_sa - H φ θ *ᵥ ω_sa + surfaceToBodyDCM φ θ *ᵥ v_dmc φ)) *
          (ρ * h * r ^ 2 * Real.sin φ)) = 0 := by
    simp_rw [hvel0, zero_dotProduct, zero_mul, intervalIntegral.integral_zero, mul_zero]
  have hcross1 : ∀ φ θ, (C_saᵀ * surfaceToBodyDCM φ θ) *ᵥ v_dmc φ = ![1, 0, 0] := fun φ θ ↦ by
    rw [← Matrix.mulVec_mulVec, hC_se_vdmc φ θ]
    ext i
    fin_cases i <;>
      simp [C_sa, euler321DCM_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hC_se_vsa : ∀ φ θ,
      surfaceToBodyDCM φ θ *ᵥ v_sa =
        ![-Real.cos θ * Real.cos φ, -Real.sin θ * Real.cos φ, Real.sin φ] := fun φ θ ↦ by
    ext i
    fin_cases i <;>
      simp only [surfaceToBodyDCM_eq_rotMatZ_mul_rotMatY, v_sa, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.mul_apply, rotMatZ_apply, rotMatY_apply, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      ring
  have hcross2 : ∀ φ θ,
      (C_saᵀ * surfaceToBodyDCM φ θ) *ᵥ v_sa =
        ![Real.sin φ, -Real.sin θ * Real.cos φ, Real.cos θ * Real.cos φ] := fun φ θ ↦ by
    rw [← Matrix.mulVec_mulVec, hC_se_vsa φ θ]
    ext i
    fin_cases i <;>
      simp [C_sa, euler321DCM_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hquad : ∀ φ θ,
      printedEq35Quadratic C_sa (surfaceToBodyDCM φ θ) (H φ θ) v_sa ω_sa (v_dmc φ) =
        Real.cos φ ^ 2 * Real.cos θ + Real.cos φ ^ 2 := fun φ θ ↦ by
    rw [printedEq35Quadratic_apply, hcross1 φ θ, hcross2 φ θ]
    simp only [ω_sa, Matrix.mulVec_zero, sub_zero, zero_dotProduct, add_zero]
    simp only [dotProduct, Fin.sum_univ_three, v_sa, v_dmc, axisymDisp_def, u_dot, v_dot,
      Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hinner : ∀ φ : ℝ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        printedEq35Quadratic C_sa (surfaceToBodyDCM φ θ) (H φ θ) v_sa ω_sa (v_dmc φ) *
          (ρ * h * r ^ 2 * Real.sin φ)) =
        (2 * Real.pi * ρ * h * r ^ 2) * (Real.cos φ ^ 2 * Real.sin φ) := fun φ ↦ by
    have hrew : (fun θ ↦
        printedEq35Quadratic C_sa (surfaceToBodyDCM φ θ) (H φ θ) v_sa ω_sa (v_dmc φ) *
          (ρ * h * r ^ 2 * Real.sin φ)) =
        fun θ ↦ (ρ * h * r ^ 2 * Real.cos φ ^ 2 * Real.sin φ) * Real.cos θ +
          (ρ * h * r ^ 2 * (Real.cos φ ^ 2 * Real.sin φ)) := funext fun θ ↦ by
      rw [hquad φ θ]; ring
    rw [hrew, intervalIntegral.integral_add
        ((Real.continuous_cos.const_mul _).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_cos_two_pi, mul_zero, zero_add,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hprinted_int : (1 / 2 : ℝ) * (∫ φ in (0 : ℝ)..Real.pi, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      printedEq35Quadratic C_sa (surfaceToBodyDCM φ θ) (H φ θ) v_sa ω_sa (v_dmc φ) *
        (ρ * h * r ^ 2 * Real.sin φ)) = (2 / 3 : ℝ) * Real.pi * ρ * h * r ^ 2 := by
    simp_rw [hinner, intervalIntegral.integral_const_mul, integral_cos_sq_mul_sin_pi]
    ring
  have hpos : 0 < (2 / 3 : ℝ) * Real.pi * ρ * h * r ^ 2 := by positivity
  exact ⟨hC_sa, hu0, hupi, hv1, htrue_int, hprinted_int,
    by rw [hprinted_int, htrue_int]; exact hpos.ne'⟩

private lemma integral_double_mul_cos_eq_zero (f : ℝ → ℝ) :
    ∫ φ in (0 : ℝ)..Real.pi, ∫ θ in (0 : ℝ)..(2 * Real.pi), f φ * Real.cos θ = 0 := by
  simp_rw [intervalIntegral.integral_const_mul, integral_cos_two_pi, mul_zero,
    intervalIntegral.integral_zero]

private lemma integral_double_mul_sin_eq_zero (f : ℝ → ℝ) :
    ∫ φ in (0 : ℝ)..Real.pi, ∫ θ in (0 : ℝ)..(2 * Real.pi), f φ * Real.sin θ = 0 := by
  simp_rw [intervalIntegral.integral_const_mul, integral_sin_two_pi, mul_zero,
    intervalIntegral.integral_zero]

private lemma integral_double_mul_cos_sin_eq_zero (f : ℝ → ℝ) :
    ∫ φ in (0 : ℝ)..Real.pi,
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f φ * (Real.cos θ * Real.sin θ) = 0 := by
  simp_rw [intervalIntegral.integral_const_mul, integral_cos_mul_sin_two_pi, mul_zero,
    intervalIntegral.integral_zero]

private lemma integral_double_const_cos_mul_sin_eq_zero (c : ℝ) :
    ∫ φ in (0 : ℝ)..Real.pi,
        ∫ _θ in (0 : ℝ)..(2 * Real.pi), c * (Real.cos φ * Real.sin φ) = 0 := by
  simp_rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    show ∀ φ : ℝ, (2 * Real.pi) * (c * (Real.cos φ * Real.sin φ)) =
      (2 * Real.pi * c) * (Real.cos φ * Real.sin φ) from fun _ ↦ by ring,
    intervalIntegral.integral_const_mul, integral_cos_mul_sin_pi, mul_zero]

/-- Total mass of a uniform thin spherical shell of radius $r$, thickness $h$, and density
$\rho$: $\int_0^\pi \int_0^{2\pi} \rho h r^2 \sin\phi\,d\theta\,d\phi = 4\pi \rho h r^2$. -/
theorem sphericalShell_mass_integral (ρ h r : ℝ) :
    ∫ φ in (0 : ℝ)..Real.pi,
        ∫ _θ in (0 : ℝ)..(2 * Real.pi), ρ * h * r ^ 2 * Real.sin φ =
      4 * Real.pi * ρ * h * r ^ 2 := by
  have hinner : ∀ φ : ℝ,
      (∫ _θ in (0 : ℝ)..(2 * Real.pi), ρ * h * r ^ 2 * Real.sin φ) =
        (2 * Real.pi * ρ * h * r ^ 2) * Real.sin φ := fun φ ↦ by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  simp_rw [hinner, intervalIntegral.integral_const_mul, integral_sin_pi]
  ring

private lemma shellLeverSkew_undeformed_apply (r φ θ : ℝ) (i j : Fin 3) :
    shellLeverSkew (surfaceToBodyDCM φ θ) (undeformedSurfVec r) 0 i j =
      match i, j with
      | 0, 1 => -(r * Real.cos φ)
      | 0, 2 => r * Real.sin φ * Real.sin θ
      | 1, 0 => r * Real.cos φ
      | 1, 2 => -(r * Real.sin φ * Real.cos θ)
      | 2, 0 => -(r * Real.sin φ * Real.sin θ)
      | 2, 1 => r * Real.sin φ * Real.cos θ
      | _, _ => 0 := by
  rw [shellLeverSkew_apply, undeformedSurfVec_def, add_zero, surfaceToBodyDCM_mulVec_undeformed,
    TauCeti.crossProductMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Vanishing of the undeformed spherical-shell center-of-mass lever coupling integral:
$\int_0^\pi \int_0^{2\pi} \mathcal{H}_0(\phi, \theta)_{ij} \sin\phi\,d\theta\,d\phi = 0$
for all $i, j \in \{0, 1, 2\}$. -/
theorem undeformedShell_com_lever_integral_eq_zero (r : ℝ) (i j : Fin 3) :
    ∫ φ in (0 : ℝ)..Real.pi,
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          shellLeverSkew (surfaceToBodyDCM φ θ) (undeformedSurfVec r) 0 i j * Real.sin φ = 0 := by
  simp_rw [shellLeverSkew_undeformed_apply]
  fin_cases i <;> fin_cases j <;> dsimp
  · simp [intervalIntegral.integral_zero]
  · simp_rw [show ∀ φ : ℝ, -(r * Real.cos φ) * Real.sin φ = (-r) * (Real.cos φ * Real.sin φ)
      from fun _ ↦ by ring]
    exact integral_double_const_cos_mul_sin_eq_zero (-r)
  · simp_rw [show ∀ φ θ : ℝ, r * Real.sin φ * Real.sin θ * Real.sin φ =
      (r * Real.sin φ ^ 2) * Real.sin θ from fun _ _ ↦ by ring]
    exact integral_double_mul_sin_eq_zero _
  · simp_rw [show ∀ φ : ℝ, r * Real.cos φ * Real.sin φ = r * (Real.cos φ * Real.sin φ)
      from fun _ ↦ by ring]
    exact integral_double_const_cos_mul_sin_eq_zero r
  · simp [intervalIntegral.integral_zero]
  · simp_rw [show ∀ φ θ : ℝ, -(r * Real.sin φ * Real.cos θ) * Real.sin φ =
      (-r * Real.sin φ ^ 2) * Real.cos θ from fun _ _ ↦ by ring]
    exact integral_double_mul_cos_eq_zero _
  · simp_rw [show ∀ φ θ : ℝ, -(r * Real.sin φ * Real.sin θ) * Real.sin φ =
      (-r * Real.sin φ ^ 2) * Real.sin θ from fun _ _ ↦ by ring]
    exact integral_double_mul_sin_eq_zero _
  · simp_rw [show ∀ φ θ : ℝ, r * Real.sin φ * Real.cos θ * Real.sin φ =
      (r * Real.sin φ ^ 2) * Real.cos θ from fun _ _ ↦ by ring]
    exact integral_double_mul_cos_eq_zero _
  · simp [intervalIntegral.integral_zero]

private lemma crossProductMatrix_mul_transpose_apply (q : Fin 3 → ℝ) (i j : Fin 3) :
    (TauCeti.crossProductMatrix ℝ q * (TauCeti.crossProductMatrix ℝ q)ᵀ) i j =
      match i, j with
      | 0, 0 => q 1 ^ 2 + q 2 ^ 2
      | 1, 1 => q 0 ^ 2 + q 2 ^ 2
      | 2, 2 => q 0 ^ 2 + q 1 ^ 2
      | 0, 1 => -(q 0 * q 1)
      | 1, 0 => -(q 0 * q 1)
      | 0, 2 => -(q 0 * q 2)
      | 2, 0 => -(q 0 * q 2)
      | 1, 2 => -(q 1 * q 2)
      | 2, 1 => -(q 1 * q 2) := by
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.crossProductMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma undeformedShell_inertia_diag_trig (c : ℝ) {trig : ℝ → ℝ}
    (hcont : Continuous trig)
    (htrig : ∫ θ in (0 : ℝ)..(2 * Real.pi), trig θ ^ 2 = Real.pi) :
    ∫ φ in (0 : ℝ)..Real.pi,
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          c * ((Real.sin φ * trig θ) ^ 2 + Real.cos φ ^ 2) * Real.sin φ =
      (8 / 3 : ℝ) * Real.pi * c := by
  have hinner : ∀ φ : ℝ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        c * ((Real.sin φ * trig θ) ^ 2 + Real.cos φ ^ 2) * Real.sin φ) =
      c * Real.pi * Real.sin φ ^ 3 + 2 * Real.pi * c * (Real.cos φ ^ 2 * Real.sin φ) :=
    fun φ ↦ by
      have hrew : (fun θ : ℝ ↦
          c * ((Real.sin φ * trig θ) ^ 2 + Real.cos φ ^ 2) * Real.sin φ) =
          fun θ ↦ (c * Real.sin φ ^ 3) * trig θ ^ 2 +
            (c * Real.cos φ ^ 2 * Real.sin φ) := funext fun θ ↦ by ring
      have hc : Continuous (fun θ : ℝ ↦ (c * Real.sin φ ^ 3) * trig θ ^ 2) :=
        continuous_const.mul (hcont.pow 2)
      rw [hrew, intervalIntegral.integral_add (hc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, htrig,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
  simp_rw [hinner]
  have hc1 : Continuous (fun φ : ℝ ↦ c * Real.pi * Real.sin φ ^ 3) := by fun_prop
  have hc2 : Continuous (fun φ : ℝ ↦ 2 * Real.pi * c * (Real.cos φ ^ 2 * Real.sin φ)) := by
    fun_prop
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_cube_pi, integral_cos_sq_mul_sin_pi]
  ring

/-- **Isotropic spherical-shell rotational inertia tensor**:
$\int_0^\pi \int_0^{2\pi} \mathcal{H}_0(\phi, \theta) \mathcal{H}_0(\phi, \theta)^T
\rho h r^2 \sin\phi\,d\theta\,d\phi = \frac{2}{3} (4\pi\rho h r^2) r^2 I_3$. -/
theorem undeformedShell_inertia_integral_eq_isotropic (ρ h r : ℝ) (i j : Fin 3) :
    ∫ φ in (0 : ℝ)..Real.pi,
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (shellLeverSkew (surfaceToBodyDCM φ θ) (undeformedSurfVec r) 0 *
            (shellLeverSkew (surfaceToBodyDCM φ θ) (undeformedSurfVec r) 0)ᵀ) i j *
            (ρ * h * r ^ 2 * Real.sin φ) =
      (((2 / 3 : ℝ) * (4 * Real.pi * ρ * h * r ^ 2) * r ^ 2) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j := by
  have hmat : ∀ φ θ : ℝ,
      (shellLeverSkew (surfaceToBodyDCM φ θ) (undeformedSurfVec r) 0 *
        (shellLeverSkew (surfaceToBodyDCM φ θ) (undeformedSurfVec r) 0)ᵀ) i j =
      (TauCeti.crossProductMatrix ℝ
          ![r * Real.sin φ * Real.cos θ, r * Real.sin φ * Real.sin θ, r * Real.cos φ] *
        (TauCeti.crossProductMatrix ℝ
          ![r * Real.sin φ * Real.cos θ, r * Real.sin φ * Real.sin θ, r * Real.cos φ])ᵀ) i j :=
    fun φ θ ↦ by
      rw [shellLeverSkew_def, undeformedSurfVec_def, add_zero, surfaceToBodyDCM_mulVec_undeformed]
  simp_rw [hmat, crossProductMatrix_mul_transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · simp only [↓reduceIte, mul_one]
    simp_rw [show ∀ φ θ : ℝ, ((r * Real.sin φ * Real.sin θ) ^ 2 + (r * Real.cos φ) ^ 2) *
        (ρ * h * r ^ 2 * Real.sin φ) =
        (ρ * h * r ^ 4) * ((Real.sin φ * Real.sin θ) ^ 2 + Real.cos φ ^ 2) * Real.sin φ
      from fun _ _ ↦ by ring]
    rw [undeformedShell_inertia_diag_trig (ρ * h * r ^ 4) Real.continuous_sin
      integral_sin_sq_two_pi]
    ring
  · simp only [ite_eq_right (by decide : ¬((0 : Fin 3) = 1)), mul_zero]
    simp_rw [show ∀ φ θ : ℝ,
        -(r * Real.sin φ * Real.cos θ * (r * Real.sin φ * Real.sin θ)) *
          (ρ * h * r ^ 2 * Real.sin φ) =
        (-(ρ * h * r ^ 4) * Real.sin φ ^ 3) * (Real.cos θ * Real.sin θ)
      from fun _ _ ↦ by ring]
    exact integral_double_mul_cos_sin_eq_zero _
  · simp only [ite_eq_right (by decide : ¬((0 : Fin 3) = 2)), mul_zero]
    simp_rw [show ∀ φ θ : ℝ,
        -(r * Real.sin φ * Real.cos θ * (r * Real.cos φ)) * (ρ * h * r ^ 2 * Real.sin φ) =
        (-(ρ * h * r ^ 4) * Real.sin φ ^ 2 * Real.cos φ) * Real.cos θ
      from fun _ _ ↦ by ring]
    exact integral_double_mul_cos_eq_zero _
  · simp only [ite_eq_right (by decide : ¬((1 : Fin 3) = 0)), mul_zero]
    simp_rw [show ∀ φ θ : ℝ,
        -(r * Real.sin φ * Real.cos θ * (r * Real.sin φ * Real.sin θ)) *
          (ρ * h * r ^ 2 * Real.sin φ) =
        (-(ρ * h * r ^ 4) * Real.sin φ ^ 3) * (Real.cos θ * Real.sin θ)
      from fun _ _ ↦ by ring]
    exact integral_double_mul_cos_sin_eq_zero _
  · simp only [↓reduceIte, mul_one]
    simp_rw [show ∀ φ θ : ℝ, ((r * Real.sin φ * Real.cos θ) ^ 2 + (r * Real.cos φ) ^ 2) *
        (ρ * h * r ^ 2 * Real.sin φ) =
        (ρ * h * r ^ 4) * ((Real.sin φ * Real.cos θ) ^ 2 + Real.cos φ ^ 2) * Real.sin φ
      from fun _ _ ↦ by ring]
    rw [undeformedShell_inertia_diag_trig (ρ * h * r ^ 4) Real.continuous_cos
      integral_cos_sq_two_pi]
    ring
  · simp only [ite_eq_right (by decide : ¬((1 : Fin 3) = 2)), mul_zero]
    simp_rw [show ∀ φ θ : ℝ,
        -(r * Real.sin φ * Real.sin θ * (r * Real.cos φ)) * (ρ * h * r ^ 2 * Real.sin φ) =
        (-(ρ * h * r ^ 4) * Real.sin φ ^ 2 * Real.cos φ) * Real.sin θ
      from fun _ _ ↦ by ring]
    exact integral_double_mul_sin_eq_zero _
  · simp only [ite_eq_right (by decide : ¬((2 : Fin 3) = 0)), mul_zero]
    simp_rw [show ∀ φ θ : ℝ,
        -(r * Real.sin φ * Real.cos θ * (r * Real.cos φ)) * (ρ * h * r ^ 2 * Real.sin φ) =
        (-(ρ * h * r ^ 4) * Real.sin φ ^ 2 * Real.cos φ) * Real.cos θ
      from fun _ _ ↦ by ring]
    exact integral_double_mul_cos_eq_zero _
  · simp only [ite_eq_right (by decide : ¬((2 : Fin 3) = 1)), mul_zero]
    simp_rw [show ∀ φ θ : ℝ,
        -(r * Real.sin φ * Real.sin θ * (r * Real.cos φ)) * (ρ * h * r ^ 2 * Real.sin φ) =
        (-(ρ * h * r ^ 4) * Real.sin φ ^ 2 * Real.cos φ) * Real.sin θ
      from fun _ _ ↦ by ring]
    exact integral_double_mul_sin_eq_zero _
  · simp only [↓reduceIte, mul_one]
    simp_rw [show ∀ φ θ : ℝ, ((r * Real.sin φ * Real.cos θ) ^ 2 +
        (r * Real.sin φ * Real.sin θ) ^ 2) * (ρ * h * r ^ 2 * Real.sin φ) =
        (ρ * h * r ^ 4) * Real.sin φ ^ 3 * (Real.cos θ ^ 2 + Real.sin θ ^ 2)
      from fun _ _ ↦ by ring,
      Real.cos_sq_add_sin_sq, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      show ∀ φ : ℝ, 2 * Real.pi * (ρ * h * r ^ 4 * Real.sin φ ^ 3) =
        (2 * Real.pi * ρ * h * r ^ 4) * Real.sin φ ^ 3 from fun _ ↦ by ring,
      intervalIntegral.integral_const_mul, integral_sin_cube_pi]
    ring

end KineticEnergy

/-! ### 4. Gravitational and Membrane Strain Potential Energies -/

section PotentialEnergy

/-- Gravitational potential energy of the buoy center of mass:
$\mathcal{G} = m g\, \hat{a}_3^T \vec{r}_{sa} = m g\, r_{sa,2}$. -/
def gravPotentialEnergy (m g : ℝ) (r_sa : Fin 3 → ℝ) : ℝ := m * g * r_sa 2
theorem gravPotentialEnergy_def (m g : ℝ) (r_sa : Fin 3 → ℝ) :
    gravPotentialEnergy m g r_sa = m * g * r_sa 2  := by rfl
@[simp, grind =] theorem gravPotentialEnergy_apply (m g : ℝ) (r_sa : Fin 3 → ℝ) :
    gravPotentialEnergy m g r_sa = m * g * r_sa 2  := by rfl

/-- Surface-integral derivation of `gravPotentialEnergy` for a uniform thin spherical
shell of total mass $m = 4\pi \rho h r^2$ in downward gravity $\vec{g} = -g \hat{a}_3$. -/
theorem gravPotentialEnergy_eq_double_integral {ρ h r m : ℝ}
    (hm : m = 4 * Real.pi * ρ * h * r ^ 2) (g : ℝ) (r_sa : Fin 3 → ℝ) :
    ∫ φ in (0 : ℝ)..Real.pi,
        ∫ _θ in (0 : ℝ)..(2 * Real.pi),
          dotProduct (-((-g) • (![0, 0, 1] : Fin 3 → ℝ))) r_sa * (ρ * h * r ^ 2 * Real.sin φ) =
      gravPotentialEnergy m g r_sa := by
  have hdot : dotProduct (-((-g) • (![0, 0, 1] : Fin 3 → ℝ))) r_sa = g * r_sa 2 := by
    simp [dotProduct, Fin.sum_univ_three]
  simp only [hdot]
  simp_rw [intervalIntegral.integral_const_mul (g * r_sa 2)]
  rw [sphericalShell_mass_integral, hm, gravPotentialEnergy_apply]
  ring

/-- Meridional membrane strain $\varepsilon_{\phi\phi}(\phi) =
\frac{1}{r}\bigl(\frac{\partial u}{\partial\phi}(\phi) + v(\phi)\bigr)$. -/
noncomputable def meridionalStrain (r : ℝ) (u v : ℝ → ℝ) (φ : ℝ) : ℝ :=
  (deriv u φ + v φ) / r
theorem meridionalStrain_def (r : ℝ) (u v : ℝ → ℝ) :
    meridionalStrain r u v = fun φ ↦ (deriv u φ + v φ) / r  := by rfl
@[simp, grind =] theorem meridionalStrain_apply (r : ℝ) (u v : ℝ → ℝ) (φ : ℝ) :
    meridionalStrain r u v φ = (deriv u φ + v φ) / r  := by rfl

/-- Circumferential (hoop) membrane strain $\varepsilon_{\theta\theta}(\phi) =
\frac{1}{r}(u(\phi)\cot\phi + v(\phi))$. -/
noncomputable def circumferentialStrain (r : ℝ) (u v : ℝ → ℝ) (φ : ℝ) : ℝ :=
  (u φ * Real.cot φ + v φ) / r
theorem circumferentialStrain_def (r : ℝ) (u v : ℝ → ℝ) :
    circumferentialStrain r u v = fun φ ↦ (u φ * Real.cot φ + v φ) / r  := by rfl
@[simp, grind =] theorem circumferentialStrain_apply (r : ℝ) (u v : ℝ → ℝ) (φ : ℝ) :
    circumferentialStrain r u v φ = (u φ * Real.cot φ + v φ) / r  := by rfl

/-- Elastic membrane strain energy of an axisymmetric spherical shell:
$\mathcal{U}_s = \frac{1}{2}\frac{2\pi E h}{1 - \nu^2} \int_0^\pi (\varepsilon_{\phi\phi}^2 +
\varepsilon_{\theta\theta}^2 + 2\nu \varepsilon_{\phi\phi}\varepsilon_{\theta\theta})\,
r^2\sin\phi\,d\phi$. -/
noncomputable def shellStrainEnergy (E h ν r : ℝ) (u v : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (2 * Real.pi * E * h / (1 - ν ^ 2)) *
    ∫ φ in (0 : ℝ)..Real.pi,
      (meridionalStrain r u v φ ^ 2 + circumferentialStrain r u v φ ^ 2 +
        2 * ν * meridionalStrain r u v φ * circumferentialStrain r u v φ) *
        r ^ 2 * Real.sin φ
theorem shellStrainEnergy_def (E h ν r : ℝ) (u v : ℝ → ℝ) :
    shellStrainEnergy E h ν r u v =
      (1 / 2 : ℝ) * (2 * Real.pi * E * h / (1 - ν ^ 2)) *
        ∫ φ in (0 : ℝ)..Real.pi,
          (meridionalStrain r u v φ ^ 2 + circumferentialStrain r u v φ ^ 2 +
            2 * ν * meridionalStrain r u v φ * circumferentialStrain r u v φ) *
            r ^ 2 * Real.sin φ  := by rfl
@[simp, grind =] theorem shellStrainEnergy_apply (E h ν r : ℝ) (u v : ℝ → ℝ) :
    shellStrainEnergy E h ν r u v =
      (1 / 2 : ℝ) * (2 * Real.pi * E * h / (1 - ν ^ 2)) *
        ∫ φ in (0 : ℝ)..Real.pi,
          (meridionalStrain r u v φ ^ 2 + circumferentialStrain r u v φ ^ 2 +
            2 * ν * meridionalStrain r u v φ * circumferentialStrain r u v φ) *
            r ^ 2 * Real.sin φ  := by rfl

/-- Azimuthal double-integral equivalence for `shellStrainEnergy` over
$\phi \in [0, \pi]$ and $\theta \in [0, 2\pi]$. -/
theorem shellStrainEnergy_eq_double_integral (E h ν r : ℝ) (u v : ℝ → ℝ) :
    (1 / 2 : ℝ) * (E * h / (1 - ν ^ 2)) *
        ∫ φ in (0 : ℝ)..Real.pi,
          ∫ _θ in (0 : ℝ)..(2 * Real.pi),
            (meridionalStrain r u v φ ^ 2 + circumferentialStrain r u v φ ^ 2 +
              2 * ν * meridionalStrain r u v φ * circumferentialStrain r u v φ) *
              r ^ 2 * Real.sin φ =
      shellStrainEnergy E h ν r u v := by
  have hinner : ∀ φ : ℝ,
      (∫ _θ in (0 : ℝ)..(2 * Real.pi),
        (meridionalStrain r u v φ ^ 2 + circumferentialStrain r u v φ ^ 2 +
          2 * ν * meridionalStrain r u v φ * circumferentialStrain r u v φ) *
          r ^ 2 * Real.sin φ) =
      (2 * Real.pi) *
        ((meridionalStrain r u v φ ^ 2 + circumferentialStrain r u v φ ^ 2 +
          2 * ν * meridionalStrain r u v φ * circumferentialStrain r u v φ) *
          r ^ 2 * Real.sin φ) := fun φ ↦ by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  rw [shellStrainEnergy_apply]
  ring

/-- Cancellation of the shell radius factor $r^2$ in `shellStrainEnergy` whenever
$r \neq 0$. -/
theorem shellStrainEnergy_eq_cancelled_radius {E h ν r : ℝ} (hr : r ≠ 0) (u v : ℝ → ℝ) :
    shellStrainEnergy E h ν r u v =
      (1 / 2 : ℝ) * (2 * Real.pi * E * h / (1 - ν ^ 2)) *
        ∫ φ in (0 : ℝ)..Real.pi,
          ((deriv u φ + v φ) ^ 2 + (u φ * Real.cot φ + v φ) ^ 2 +
            2 * ν * (deriv u φ + v φ) * (u φ * Real.cot φ + v φ)) * Real.sin φ := by
  have hint : (fun φ : ℝ ↦
      (meridionalStrain r u v φ ^ 2 + circumferentialStrain r u v φ ^ 2 +
        2 * ν * meridionalStrain r u v φ * circumferentialStrain r u v φ) *
        r ^ 2 * Real.sin φ) =
      fun φ ↦ ((deriv u φ + v φ) ^ 2 + (u φ * Real.cot φ + v φ) ^ 2 +
        2 * ν * (deriv u φ + v φ) * (u φ * Real.cot φ + v φ)) * Real.sin φ :=
    funext fun φ ↦ by
      simp only [meridionalStrain_apply, circumferentialStrain_apply]
      field_simp [hr]
  rw [shellStrainEnergy_apply, hint]

/-- Pointwise and integral nonnegativity of `shellStrainEnergy` for physical Young's
modulus $0 \le E$, thickness $0 \le h$, and Poisson's ratio $|\nu| < 1$. -/
theorem shellStrainEnergy_nonneg {E h ν : ℝ} (hE : 0 ≤ E) (hh : 0 ≤ h) (hν : |ν| < 1)
    (r : ℝ) (u v : ℝ → ℝ) : 0 ≤ shellStrainEnergy E h ν r u v := by
  have hν_sq : ν ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one ν).mpr hν
  have hdenom : 0 < 1 - ν ^ 2 := sub_pos.mpr hν_sq
  have hpref : 0 ≤ (1 / 2 : ℝ) * (2 * Real.pi * E * h / (1 - ν ^ 2)) :=
    mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      Real.pi_pos.le) hE) hh) hdenom.le)
  have hpt : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi,
      0 ≤ (meridionalStrain r u v φ ^ 2 + circumferentialStrain r u v φ ^ 2 +
        2 * ν * meridionalStrain r u v φ * circumferentialStrain r u v φ) *
        r ^ 2 * Real.sin φ := fun φ hφ ↦ by
    have hsin : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2
    have hquad : 0 ≤ meridionalStrain r u v φ ^ 2 + circumferentialStrain r u v φ ^ 2 +
        2 * ν * meridionalStrain r u v φ * circumferentialStrain r u v φ := by
      have hid : meridionalStrain r u v φ ^ 2 + circumferentialStrain r u v φ ^ 2 +
          2 * ν * meridionalStrain r u v φ * circumferentialStrain r u v φ =
          (meridionalStrain r u v φ + ν * circumferentialStrain r u v φ) ^ 2 +
            (1 - ν ^ 2) * circumferentialStrain r u v φ ^ 2 := by ring
      rw [hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hdenom.le (sq_nonneg _))
    exact mul_nonneg (mul_nonneg hquad (sq_nonneg r)) hsin
  rw [shellStrainEnergy_apply]
  exact mul_nonneg hpref (intervalIntegral.integral_nonneg Real.pi_pos.le hpt)

/-- Total potential energy of the spherical shell buoy: $\Pi = \mathcal{U}_s + \mathcal{G}$. -/
noncomputable def totalBuoyPotentialEnergy (E h ν r m g : ℝ) (r_sa : Fin 3 → ℝ)
    (u v : ℝ → ℝ) : ℝ :=
  shellStrainEnergy E h ν r u v + gravPotentialEnergy m g r_sa
theorem totalBuoyPotentialEnergy_def (E h ν r m g : ℝ) (r_sa : Fin 3 → ℝ) (u v : ℝ → ℝ) :
    totalBuoyPotentialEnergy E h ν r m g r_sa u v =
      shellStrainEnergy E h ν r u v + gravPotentialEnergy m g r_sa  := by rfl
@[simp, grind =] theorem totalBuoyPotentialEnergy_apply (E h ν r m g : ℝ) (r_sa : Fin 3 → ℝ)
    (u v : ℝ → ℝ) :
    totalBuoyPotentialEnergy E h ν r m g r_sa u v =
      shellStrainEnergy E h ν r u v + gravPotentialEnergy m g r_sa  := by rfl

/-- Surface double-integral representation of `totalBuoyPotentialEnergy`. -/
theorem totalBuoyPotentialEnergy_eq_double_integral (E h ν r m g : ℝ) (r_sa : Fin 3 → ℝ)
    (u v : ℝ → ℝ) :
    ((1 / 2 : ℝ) * (E * h / (1 - ν ^ 2)) *
        ∫ φ in (0 : ℝ)..Real.pi,
          ∫ _θ in (0 : ℝ)..(2 * Real.pi),
            (meridionalStrain r u v φ ^ 2 + circumferentialStrain r u v φ ^ 2 +
              2 * ν * meridionalStrain r u v φ * circumferentialStrain r u v φ) *
              r ^ 2 * Real.sin φ) +
        m * g * r_sa 2 =
      totalBuoyPotentialEnergy E h ν r m g r_sa u v := by
  rw [shellStrainEnergy_eq_double_integral, totalBuoyPotentialEnergy_apply,
    gravPotentialEnergy_apply]

end PotentialEnergy

attribute [nolint defsWithUnderscore]
  printedEq35Quadratic transKineticEnergy rotKineticEnergy shellDeformKineticEnergy
  decoupledBuoyKineticEnergy gravPotentialEnergy meridionalStrain circumferentialStrain
  shellStrainEnergy totalBuoyPotentialEnergy

end Papers.arxiv_2201_08942
