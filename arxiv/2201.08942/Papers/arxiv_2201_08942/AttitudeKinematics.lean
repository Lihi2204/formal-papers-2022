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

public import PaperLib.Dynamics.Hamiltonian.UdwadiaKalaba
public import Papers.arxiv_2201_08942.Kinematics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Attitude Kinematics and Combined Free-Buoy Equations of Motion

Formalization of the end of Section 3 of Mohamed A. Shabara and Ossama Abdelkhalik,
*On The Dynamics Of Variable-Shape Wave Energy Converters* (`arXiv:2201.08942v2`,
`bare_jrnl_new_sample4.tex`): combined `(6 + N)` block matrices in quasi-velocities, 3-2-1
Euler-angle attitude kinematics and Poisson's differential equation, and the generalized-coordinate
free-buoy equations of motion.

## Main declarations

- **Quasi-velocity block operators**: `systemMassMatrix`, `systemMassDerivMatrix`,
  `systemDampingMatrix`, `systemPotentialVec`, `systemRestoringVec`,
  `systemMassDerivMatrix_mulVec_add_systemPotentialVec`, `quasiVelocityEOM_iff_decoupled`,
  `posDef_systemMassMatrix`.
- **3-2-1 Euler-angle kinematics**: `euler321RateToBodyOmega`, `euler321RateToBodyOmegaDeriv`,
  `euler321RateToBodyOmega_mulVec_eq_axes`, `hasDerivAt_euler321DCM_eq_neg_cross_mul`,
  `det_euler321RateToBodyOmega`, `isUnit_euler321RateToBodyOmega_iff`,
  `not_isUnit_euler321RateToBodyOmega_pi_div_two`, `hasDerivAt_euler321RateToBodyOmega`,
  `hasDerivAt_bodyOmega_euler321`.
- **Generalized free-buoy EOM**: `genVelBlockMap`, `genVelBlockMapDeriv`,
  `genVelBlockMapDeriv_zero_rate`, `det_genVelBlockMap`, `isUnit_genVelBlockMap_iff`,
  `hasDerivAt_genVelBlockMap`, `hasDerivAt_quasiVelocity_eq`, `genMassMatrix`,
  `genMassMatrix_eq_fromBlocks`, `posDef_genMassMatrix`, `not_posDef_genMassMatrix_pi_div_two`,
  `genBiasVec`, `genBiasVec_of_zero_euler_rate`, `quasiVelocityResidual_eq_genCoord`,
  `transpose_genVelBlockMap_mulVec_quasiVelocityResidual`, `genFreeBuoyEOM_iff_quasiVelocityEOM`,
  `genFreeBuoyEOM_trajectory_iff`.

## Source correspondence

From `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`):
- Eqs. (71)–(75): `systemMassMatrix`, `systemMassDerivMatrix`, `systemDampingMatrix`,
  `systemPotentialVec`, `systemRestoringVec`,
  `systemMassDerivMatrix_mulVec_add_systemPotentialVec`, `quasiVelocityEOM_iff_decoupled`,
  `posDef_systemMassMatrix`.
- Eqs. (76)–(79): `euler321RateToBodyOmega`, `euler321RateToBodyOmegaDeriv`,
  `euler321RateToBodyOmega_mulVec_eq_axes`, `hasDerivAt_euler321DCM_eq_neg_cross_mul`,
  `det_euler321RateToBodyOmega`, `isUnit_euler321RateToBodyOmega_iff`,
  `not_isUnit_euler321RateToBodyOmega_pi_div_two`, `hasDerivAt_euler321RateToBodyOmega`,
  `hasDerivAt_bodyOmega_euler321`.
- Eqs. (80)–(85): `genVelBlockMap`, `genVelBlockMapDeriv`, `genVelBlockMapDeriv_zero_rate`,
  `det_genVelBlockMap`, `isUnit_genVelBlockMap_iff`, `hasDerivAt_genVelBlockMap`,
  `hasDerivAt_quasiVelocity_eq`, `genMassMatrix`, `genMassMatrix_eq_fromBlocks`,
  `posDef_genMassMatrix`, `not_posDef_genMassMatrix_pi_div_two`, `genBiasVec`,
  `genBiasVec_of_zero_euler_rate`, `quasiVelocityResidual_eq_genCoord`,
  `transpose_genVelBlockMap_mulVec_quasiVelocityResidual`, `genFreeBuoyEOM_iff_quasiVelocityEOM`,
  `genFreeBuoyEOM_trajectory_iff`.
-/

public section

namespace Papers.arxiv_2201_08942

open Dynamics Matrix
open scoped Matrix MatrixOrder

/-! ### 1. Combined `(6 + N)` System Block Matrices -/

section CombinedSystemMatrices

private lemma sum_elim_eta_coord {N : ℕ} (v : GeneralizedCoordIdx N → ℝ) :
    Sum.elim (Sum.elim (fun i ↦ v (Sum.inl (Sum.inl i))) (fun i ↦ v (Sum.inl (Sum.inr i))))
      (fun k ↦ v (Sum.inr k)) = v := by ext ((i | i) | k) <;> rfl

private lemma sum_elim_add {α β : Type*} (a₁ a₂ : α → ℝ) (b₁ b₂ : β → ℝ) :
    Sum.elim a₁ b₁ + Sum.elim a₂ b₂ = Sum.elim (a₁ + a₂) (b₁ + b₂) := by ext (i | j) <;> rfl

private lemma sum_elim_eq_iff {α β γ : Type*} (a₁ a₂ : α → γ) (b₁ b₂ : β → γ) :
    Sum.elim a₁ b₁ = Sum.elim a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩,
    fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ rfl⟩

private lemma mulVec_injective_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) : Function.Injective A.mulVec := fun x y hxy ↦ by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  calc x = (A⁻¹ * A) *ᵥ x := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
    _ = A⁻¹ *ᵥ (A *ᵥ y) := by rw [← Matrix.mulVec_mulVec, hxy]
    _ = y := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]

/-- Block-diagonal mass matrix $M = \mathrm{diag}(m I_3, \mathcal{J}_s, M_{ee})$. -/
def systemMassMatrix {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) : Matrix (GeneralizedCoordIdx N) (GeneralizedCoordIdx N) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 J_s) 0 0 M_ee
theorem systemMassMatrix_def {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) : systemMassMatrix m J_s M_ee =
      Matrix.fromBlocks (Matrix.fromBlocks (m • 1) 0 0 J_s) 0 0 M_ee  := by rfl
@[simp, grind =] theorem systemMassMatrix_mulVec {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) (v_sa ω_sa : Fin 3 → ℝ) (η_dot : Fin N → ℝ) :
    systemMassMatrix m J_s M_ee *ᵥ Sum.elim (Sum.elim v_sa ω_sa) η_dot =
      Sum.elim (Sum.elim (m • v_sa) (J_s *ᵥ ω_sa)) (M_ee *ᵥ η_dot) := by
  simp only [systemMassMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
@[simp] theorem transpose_systemMassMatrix {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) :
    (systemMassMatrix m J_s M_ee)ᵀ = systemMassMatrix m J_sᵀ M_eeᵀ := by
  simp only [systemMassMatrix_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_smul, Matrix.transpose_one]

/-- Positive definiteness of `systemMassMatrix` for $m > 0$, $\mathcal{J}_s > 0$, $M_{ee} > 0$. -/
theorem posDef_systemMassMatrix {N : ℕ} {m : ℝ} {J_s : Matrix (Fin 3) (Fin 3) ℝ}
    {M_ee : Matrix (Fin N) (Fin N) ℝ} (hm : 0 < m) (hJ : J_s.PosDef) (hM : M_ee.PosDef) :
    (systemMassMatrix m J_s M_ee).PosDef :=
  systemMassMatrix_def m J_s M_ee ▸
    posDef_fromBlocks_diagonal (posDef_fromBlocks_diagonal (Matrix.PosDef.one.smul hm) hJ) hM

/-- Block-diagonal mass-rate matrix $\dot{M} = \mathrm{diag}(0, \dot{\mathcal{J}}_s, 0)$. -/
def systemMassDerivMatrix {N : ℕ} (J_s_dot : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (GeneralizedCoordIdx N) (GeneralizedCoordIdx N) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks 0 0 0 J_s_dot) 0 0 0
theorem systemMassDerivMatrix_def {N : ℕ} (J_s_dot : Matrix (Fin 3) (Fin 3) ℝ) :
    systemMassDerivMatrix (N := N) J_s_dot =
      Matrix.fromBlocks (Matrix.fromBlocks 0 0 0 J_s_dot) 0 0 0  := by rfl
@[simp, grind =] theorem systemMassDerivMatrix_mulVec {N : ℕ} (J_s_dot : Matrix (Fin 3) (Fin 3) ℝ)
    (v_sa ω_sa : Fin 3 → ℝ) (η_dot : Fin N → ℝ) :
    systemMassDerivMatrix J_s_dot *ᵥ Sum.elim (Sum.elim v_sa ω_sa) η_dot =
      Sum.elim (Sum.elim (0 : Fin 3 → ℝ) (J_s_dot *ᵥ ω_sa)) (0 : Fin N → ℝ) := by
  simp only [systemMassDerivMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
    zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
@[simp] theorem systemMassDerivMatrix_zero (N : ℕ) : systemMassDerivMatrix (N := N) 0 = 0 := by
  simp only [systemMassDerivMatrix_def, Matrix.fromBlocks_zero]

/-- Block-diagonal damping matrix $D = \mathrm{diag}(D_x, D_\omega, D_{ee})$. -/
def systemDampingMatrix {N : ℕ} (D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ)
    (D_ee : Matrix (Fin N) (Fin N) ℝ) : Matrix (GeneralizedCoordIdx N) (GeneralizedCoordIdx N) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks D_x 0 0 D_ω) 0 0 D_ee
theorem systemDampingMatrix_def {N : ℕ} (D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ)
    (D_ee : Matrix (Fin N) (Fin N) ℝ) : systemDampingMatrix D_x D_ω D_ee =
      Matrix.fromBlocks (Matrix.fromBlocks D_x 0 0 D_ω) 0 0 D_ee  := by rfl
@[simp, grind =] theorem systemDampingMatrix_mulVec {N : ℕ} (D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ)
    (D_ee : Matrix (Fin N) (Fin N) ℝ) (v_sa ω_sa : Fin 3 → ℝ) (η_dot : Fin N → ℝ) :
    systemDampingMatrix D_x D_ω D_ee *ᵥ Sum.elim (Sum.elim v_sa ω_sa) η_dot =
      Sum.elim (Sum.elim (D_x *ᵥ v_sa) (D_ω *ᵥ ω_sa)) (D_ee *ᵥ η_dot) := by
  simp only [systemDampingMatrix_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
    zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- Combined `(6 + N)` gravitational and modal elastic potential gradient
$[m g \hat{e}_3^\mathsf{T}, 0, (K_{ee}\eta)^\mathsf{T}]^\mathsf{T}$. -/
def systemPotentialVec {N : ℕ} (m g : ℝ) (K_ee : Matrix (Fin N) (Fin N) ℝ)
    (η : Fin N → ℝ) : GeneralizedCoordIdx N → ℝ :=
  Sum.elim (Sum.elim ((m * g) • ![0, 0, 1]) (0 : Fin 3 → ℝ)) (K_ee *ᵥ η)
theorem systemPotentialVec_def {N : ℕ} (m g : ℝ) (K_ee : Matrix (Fin N) (Fin N) ℝ)
    (η : Fin N → ℝ) : systemPotentialVec m g K_ee η =
      Sum.elim (Sum.elim ((m * g) • ![0, 0, 1]) (0 : Fin 3 → ℝ)) (K_ee *ᵥ η)  := by rfl

/-- Combined `(6 + N)` gravitational, rotational inertia-rate, and modal elastic vector
$a = [m g \hat{e}_3^\mathsf{T}, (\dot{\mathcal{J}}_s \omega_{sa})^\mathsf{T},
(K_{ee}\eta)^\mathsf{T}]^\mathsf{T}$. -/
def systemRestoringVec {N : ℕ} (m g : ℝ) (J_s_dot : Matrix (Fin 3) (Fin 3) ℝ)
    (K_ee : Matrix (Fin N) (Fin N) ℝ) (ω_sa : Fin 3 → ℝ) (η : Fin N → ℝ) :
    GeneralizedCoordIdx N → ℝ :=
  Sum.elim (Sum.elim ((m * g) • ![0, 0, 1]) (J_s_dot *ᵥ ω_sa)) (K_ee *ᵥ η)
theorem systemRestoringVec_def {N : ℕ} (m g : ℝ) (J_s_dot : Matrix (Fin 3) (Fin 3) ℝ)
    (K_ee : Matrix (Fin N) (Fin N) ℝ) (ω_sa : Fin 3 → ℝ) (η : Fin N → ℝ) :
    systemRestoringVec m g J_s_dot K_ee ω_sa η =
      Sum.elim (Sum.elim ((m * g) • ![0, 0, 1]) (J_s_dot *ᵥ ω_sa)) (K_ee *ᵥ η)  := by rfl

/-- Combining $\dot{M}\dot{x}$ with `systemPotentialVec` yields `systemRestoringVec`. -/
theorem systemMassDerivMatrix_mulVec_add_systemPotentialVec {N : ℕ} (m g : ℝ)
    (J_s_dot : Matrix (Fin 3) (Fin 3) ℝ) (K_ee : Matrix (Fin N) (Fin N) ℝ)
    (v_sa ω_sa : Fin 3 → ℝ) (η η_dot : Fin N → ℝ) :
    systemMassDerivMatrix J_s_dot *ᵥ Sum.elim (Sum.elim v_sa ω_sa) η_dot +
        systemPotentialVec m g K_ee η = systemRestoringVec m g J_s_dot K_ee ω_sa η := by
  rw [systemMassDerivMatrix_mulVec, systemPotentialVec_def, systemRestoringVec_def,
    sum_elim_add, sum_elim_add, zero_add, add_zero, zero_add]

/-- Equivalence between the combined `(6 + N)` quasi-velocity equation of motion and the three
decoupled translational, rotational, and Rayleigh-damped modal equations of motion. -/
theorem quasiVelocityEOM_iff_decoupled {N : ℕ} (m g : ℝ)
    (J_s J_s_dot D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ) (M_ee D_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
    (v_sa a_sa ω_sa ω_sa_dot : Fin 3 → ℝ) (η η_dot η_ddot : Fin N → ℝ) :
    systemMassMatrix m J_s M_ee *ᵥ Sum.elim (Sum.elim a_sa ω_sa_dot) η_ddot +
        (systemMassDerivMatrix J_s_dot + systemDampingMatrix D_x D_ω D_ee) *ᵥ
          Sum.elim (Sum.elim v_sa ω_sa) η_dot + systemPotentialVec m g K_ee η = 0 ↔
      (m • a_sa + D_x *ᵥ v_sa + (m * g) • ![0, 0, 1] = 0 ∧
        J_s *ᵥ ω_sa_dot + (J_s_dot + D_ω) *ᵥ ω_sa = 0) ∧
        M_ee *ᵥ η_ddot + D_ee *ᵥ η_dot + K_ee *ᵥ η = 0 := by
  have hzero : (0 : GeneralizedCoordIdx N → ℝ) =
      Sum.elim (Sum.elim (0 : Fin 3 → ℝ) (0 : Fin 3 → ℝ)) (0 : Fin N → ℝ) := by
    ext ((i | i) | k) <;> rfl
  rw [Matrix.add_mulVec, systemMassMatrix_mulVec, systemMassDerivMatrix_mulVec,
    systemDampingMatrix_mulVec, systemPotentialVec_def, sum_elim_add, sum_elim_add,
    sum_elim_add, sum_elim_add, sum_elim_add, sum_elim_add, zero_add, zero_add, add_zero,
    ← Matrix.add_mulVec, hzero, sum_elim_eq_iff, sum_elim_eq_iff]

end CombinedSystemMatrices

/-! ### 2. 3-2-1 Euler-Angle Attitude Kinematics -/

section AttitudeKinematics321

private lemma hasDerivAt_matrix_mul {m n p : Type*} [Fintype n]
    {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ} {A' : Matrix m n ℝ} {B' : Matrix n p ℝ}
    {t : ℝ} (hA : ∀ i k, HasDerivAt (fun s ↦ A s i k) (A' i k) t)
    (hB : ∀ k j, HasDerivAt (fun s ↦ B s k j) (B' k j) t) (i : m) (j : p) :
    HasDerivAt (fun s ↦ (A s * B s) i j) ((A' * B t + A t * B') i j) t := by
  simp only [Matrix.mul_apply]
  refine (HasDerivAt.fun_sum fun k _ ↦ (hA i k).mul (hB k j)).congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

private lemma mul_crossProductMatrix_of_mem_specialOrthogonalGroup
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u : Fin 3 → ℝ) :
    R * TauCeti.crossProductMatrix ℝ u = TauCeti.crossProductMatrix ℝ (R *ᵥ u) * R := by
  rw [← crossProductMatrix_conj_of_mem_specialOrthogonalGroup hR u, Matrix.mul_assoc,
    Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1, Matrix.mul_one]

private lemma hasDerivAt_transpose_axisRot {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {u : Fin 3 → ℝ}
    (hR : ∀ x i j, HasDerivAt (fun s ↦ R s i j) ((R x * TauCeti.crossProductMatrix ℝ u) i j) x)
    {φ : ℝ → ℝ} {φ_dot t : ℝ} (hφ : HasDerivAt φ φ_dot t) (i j : Fin 3) :
    HasDerivAt (fun s ↦ (R (φ s))ᵀ i j)
      ((-(TauCeti.crossProductMatrix ℝ (φ_dot • u) * (R (φ t))ᵀ)) i j) t := by
  simp only [Matrix.transpose_apply]
  refine ((hR (φ t) j i).comp t hφ).congr_deriv ?_
  have hmul : -(TauCeti.crossProductMatrix ℝ u * (R (φ t))ᵀ) =
      (R (φ t) * TauCeti.crossProductMatrix ℝ u)ᵀ := by
    rw [Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix, Matrix.neg_mul]
  have hij : -(TauCeti.crossProductMatrix ℝ u * (R (φ t))ᵀ) i j =
      (R (φ t) * TauCeti.crossProductMatrix ℝ u) j i := by
    simpa only [Matrix.neg_apply, Matrix.transpose_apply] using congrFun₂ hmul i j
  rw [LinearMap.map_smul, Matrix.smul_mul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, ← hij]
  ring

/-- Kinematic matrix $[B(\theta)]^{-1}$ mapping 3-2-1 Euler-angle rates
$\dot{\theta} = [\dot{\theta}_1, \dot{\theta}_2, \dot{\theta}_3]^\mathsf{T}$ to $\omega_{sa}$. -/
noncomputable def euler321RateToBodyOmega (θ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-Real.sin (θ 1), 0, 1], ![Real.cos (θ 1) * Real.sin (θ 2), Real.cos (θ 2), 0],
    ![Real.cos (θ 1) * Real.cos (θ 2), -Real.sin (θ 2), 0]]
theorem euler321RateToBodyOmega_def (θ : Fin 3 → ℝ) : euler321RateToBodyOmega θ =
    Matrix.of ![![-Real.sin (θ 1), 0, 1], ![Real.cos (θ 1) * Real.sin (θ 2), Real.cos (θ 2), 0],
      ![Real.cos (θ 1) * Real.cos (θ 2), -Real.sin (θ 2), 0]]  := by rfl
@[simp, grind =] theorem euler321RateToBodyOmega_apply (θ : Fin 3 → ℝ) (i j : Fin 3) :
    euler321RateToBodyOmega θ i j = match i, j with
      | 0, 0 => -Real.sin (θ 1) | 0, 2 => 1
      | 1, 0 => Real.cos (θ 1) * Real.sin (θ 2) | 1, 1 => Real.cos (θ 2)
      | 2, 0 => Real.cos (θ 1) * Real.cos (θ 2) | 2, 1 => -Real.sin (θ 2)
      | _, _ => 0 := by fin_cases i <;> fin_cases j <;> rfl

/-- Time-derivative matrix $[\dot{B}(\theta)]^{-1}$ along $\theta$ and $\dot{\theta}$. -/
noncomputable def euler321RateToBodyOmegaDeriv (θ θ_dot : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -Matrix.of ![![θ_dot 1 * Real.cos (θ 1), 0, 0],
    ![θ_dot 1 * Real.sin (θ 1) * Real.sin (θ 2) - θ_dot 2 * Real.cos (θ 1) * Real.cos (θ 2),
      θ_dot 2 * Real.sin (θ 2), 0],
    ![θ_dot 1 * Real.sin (θ 1) * Real.cos (θ 2) + θ_dot 2 * Real.cos (θ 1) * Real.sin (θ 2),
      θ_dot 2 * Real.cos (θ 2), 0]]
theorem euler321RateToBodyOmegaDeriv_def (θ θ_dot : Fin 3 → ℝ) :
    euler321RateToBodyOmegaDeriv θ θ_dot = -Matrix.of ![![θ_dot 1 * Real.cos (θ 1), 0, 0],
      ![θ_dot 1 * Real.sin (θ 1) * Real.sin (θ 2) - θ_dot 2 * Real.cos (θ 1) * Real.cos (θ 2),
        θ_dot 2 * Real.sin (θ 2), 0],
      ![θ_dot 1 * Real.sin (θ 1) * Real.cos (θ 2) + θ_dot 2 * Real.cos (θ 1) * Real.sin (θ 2),
        θ_dot 2 * Real.cos (θ 2), 0]]  := by rfl
@[simp, grind =] theorem euler321RateToBodyOmegaDeriv_apply (θ θ_dot : Fin 3 → ℝ) (i j : Fin 3) :
    euler321RateToBodyOmegaDeriv θ θ_dot i j = match i, j with
      | 0, 0 => -(θ_dot 1 * Real.cos (θ 1)) | 1, 1 => -(θ_dot 2 * Real.sin (θ 2))
      | 1, 0 => -(θ_dot 1 * Real.sin (θ 1) * Real.sin (θ 2) -
          θ_dot 2 * Real.cos (θ 1) * Real.cos (θ 2))
      | 2, 0 => -(θ_dot 1 * Real.sin (θ 1) * Real.cos (θ 2) +
          θ_dot 2 * Real.cos (θ 1) * Real.sin (θ 2))
      | 2, 1 => -(θ_dot 2 * Real.cos (θ 2)) | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp [euler321RateToBodyOmegaDeriv_def]

/-- Vanishing of `euler321RateToBodyOmegaDeriv` when the Euler-angle rate vector is zero. -/
theorem euler321RateToBodyOmegaDeriv_zero_rate (θ : Fin 3 → ℝ) :
    euler321RateToBodyOmegaDeriv θ 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Decomposition of $[B(\theta)]^{-1}\dot{\theta}$ along the three rotation axes in $\hat{s}$. -/
theorem euler321RateToBodyOmega_mulVec_eq_axes (θ θ_dot : Fin 3 → ℝ) :
    euler321RateToBodyOmega θ *ᵥ θ_dot =
      θ_dot 2 • ![1, 0, 0] + θ_dot 1 • (passiveRot1 (θ 2) *ᵥ ![0, 1, 0]) +
        θ_dot 0 • ((passiveRot1 (θ 2) * passiveRot2 (θ 1)) *ᵥ ![0, 0, 1]) := by
  ext i; fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, euler321RateToBodyOmega_apply,
      Matrix.mul_apply, passiveRot1_apply, passiveRot2_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- **Poisson attitude kinematic theorem for the 3-2-1 Euler-angle sequence**: along any
differentiable trajectory $\theta(s)$ with derivative $\dot{\theta}$ at $t$,
$C_{sa}(s) = C_1(\theta_3(s)) C_2(\theta_2(s)) C_3(\theta_1(s))$ satisfies
$\dot{C}_{sa}(t) = -([B(\theta(t))]^{-1}\dot{\theta})^\times C_{sa}(t)$. -/
theorem hasDerivAt_euler321DCM_eq_neg_cross_mul {θ : ℝ → Fin 3 → ℝ} {θ_dot : Fin 3 → ℝ} {t : ℝ}
    (hθ : ∀ k, HasDerivAt (fun s ↦ θ s k) (θ_dot k) t) (i j : Fin 3) :
    HasDerivAt (fun s ↦ euler321DCM (θ s 2) (θ s 1) (θ s 0) i j)
      (-(TauCeti.crossProductMatrix ℝ (euler321RateToBodyOmega (θ t) *ᵥ θ_dot) *
        euler321DCM (θ t 2) (θ t 1) (θ t 0)) i j) t := by
  simp only [euler321DCM_def]
  have hp1 : ∀ i j, HasDerivAt (fun s ↦ passiveRot1 (θ s 2) i j)
      ((-(TauCeti.crossProductMatrix ℝ (θ_dot 2 • ![1, 0, 0]) * passiveRot1 (θ t 2))) i j) t := by
    simpa only [passiveRot1_def] using hasDerivAt_transpose_axisRot hasDerivAt_rotMatX (hθ 2)
  have hp2 : ∀ i j, HasDerivAt (fun s ↦ passiveRot2 (θ s 1) i j)
      ((-(TauCeti.crossProductMatrix ℝ (θ_dot 1 • ![0, 1, 0]) * passiveRot2 (θ t 1))) i j) t := by
    simpa only [passiveRot2_def] using hasDerivAt_transpose_axisRot hasDerivAt_rotMatY (hθ 1)
  have hp3 : ∀ i j, HasDerivAt (fun s ↦ passiveRot3 (θ s 0) i j)
      ((-(TauCeti.crossProductMatrix ℝ (θ_dot 0 • ![0, 0, 1]) * passiveRot3 (θ t 0))) i j) t := by
    simpa only [passiveRot3_def] using hasDerivAt_transpose_axisRot hasDerivAt_rotMatZ (hθ 0)
  refine (hasDerivAt_matrix_mul (hasDerivAt_matrix_mul hp1 hp2) hp3 i j).congr_deriv ?_
  let P1 := passiveRot1 (θ t 2); let P2 := passiveRot2 (θ t 1); let P3 := passiveRot3 (θ t 0)
  have hP1 := passiveRot1_mem_specialOrthogonalGroup (θ t 2)
  have hP12 := Submonoid.mul_mem _ hP1 (passiveRot2_mem_specialOrthogonalGroup (θ t 1))
  have hconj1 := mul_crossProductMatrix_of_mem_specialOrthogonalGroup hP1 (θ_dot 1 • ![0, 1, 0])
  have hconj12 := mul_crossProductMatrix_of_mem_specialOrthogonalGroup hP12 (θ_dot 0 • ![0, 0, 1])
  have hmat :
      ((-(TauCeti.crossProductMatrix ℝ (θ_dot 2 • ![1, 0, 0]) * P1)) * P2 +
          P1 * (-(TauCeti.crossProductMatrix ℝ (θ_dot 1 • ![0, 1, 0]) * P2))) * P3 +
        (P1 * P2) * (-(TauCeti.crossProductMatrix ℝ (θ_dot 0 • ![0, 0, 1]) * P3)) =
      -(TauCeti.crossProductMatrix ℝ (euler321RateToBodyOmega (θ t) *ᵥ θ_dot) *
        (P1 * P2 * P3)) := by
    simp only [euler321RateToBodyOmega_mulVec_eq_axes, LinearMap.map_add, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.add_mul, ← Matrix.mul_assoc]
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← hconj1,
      show P1 * P2 * TauCeti.crossProductMatrix ℝ (θ_dot 0 • ![0, 0, 1]) =
        TauCeti.crossProductMatrix ℝ ((P1 * P2) *ᵥ (θ_dot 0 • ![0, 0, 1])) * (P1 * P2) from
        hconj12]
    simp only [Matrix.mul_assoc]; abel
  exact congrFun₂ hmat i j

/-- Determinant of `euler321RateToBodyOmega θ`: $\det([B(\theta)]^{-1}) = -\cos\theta_2$. -/
theorem det_euler321RateToBodyOmega (θ : Fin 3 → ℝ) :
    (euler321RateToBodyOmega θ).det = -Real.cos (θ 1) := by
  rw [Matrix.det_fin_three]; simp only [euler321RateToBodyOmega_apply, Fin.isValue]
  linear_combination -Real.cos (θ 1) * Real.sin_sq_add_cos_sq (θ 2)

/-- `euler321RateToBodyOmega θ` is invertible if and only if $\cos\theta_2 \neq 0$. -/
theorem isUnit_euler321RateToBodyOmega_iff (θ : Fin 3 → ℝ) :
    IsUnit (euler321RateToBodyOmega θ) ↔ Real.cos (θ 1) ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_euler321RateToBodyOmega, IsUnit.neg_iff, isUnit_iff_ne_zero]

/-- Gimbal-lock singularity of the 3-2-1 Euler-angle representation at $\theta_2 = \pi / 2$. -/
theorem not_isUnit_euler321RateToBodyOmega_pi_div_two {θ : Fin 3 → ℝ} (hθ : θ 1 = Real.pi / 2) :
    ¬IsUnit (euler321RateToBodyOmega θ) := by
  rw [isUnit_euler321RateToBodyOmega_iff, hθ, Real.cos_pi_div_two]; exact not_not.mpr rfl

/-- Entrywise time derivative of `euler321RateToBodyOmega` along $\theta(s)$. -/
theorem hasDerivAt_euler321RateToBodyOmega {θ : ℝ → Fin 3 → ℝ} {θ_dot : Fin 3 → ℝ} {t : ℝ}
    (hθ : ∀ k, HasDerivAt (fun s ↦ θ s k) (θ_dot k) t) (i j : Fin 3) :
    HasDerivAt (fun s ↦ euler321RateToBodyOmega (θ s) i j)
      (euler321RateToBodyOmegaDeriv (θ t) θ_dot i j) t := by
  have hcos1 := (Real.hasDerivAt_cos (θ t 1)).comp t (hθ 1)
  have hsin1 := (Real.hasDerivAt_sin (θ t 1)).comp t (hθ 1)
  have hcos2 := (Real.hasDerivAt_cos (θ t 2)).comp t (hθ 2)
  have hsin2 := (Real.hasDerivAt_sin (θ t 2)).comp t (hθ 2)
  fin_cases i <;> fin_cases j <;>
    simp only [euler321RateToBodyOmega_apply, euler321RateToBodyOmegaDeriv_apply, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> try exact hasDerivAt_const t _
  · exact hsin1.neg.congr_deriv (by ring)
  · exact (hcos1.mul hsin2).congr_deriv (by simp only [Function.comp_apply]; ring)
  · exact hcos2.congr_deriv (by ring)
  · exact (hcos1.mul hcos2).congr_deriv (by simp only [Function.comp_apply]; ring)
  · exact hsin2.neg.congr_deriv (by ring)

/-- Body-frame angular acceleration identity $\dot{\omega}_{sa}(t) =
[B(\theta(t))]^{-1}\ddot{\theta} + [\dot{B}(\theta(t))]^{-1}\dot{\theta}(t)$. -/
theorem hasDerivAt_bodyOmega_euler321 {θ θ_dot : ℝ → Fin 3 → ℝ} {θ_ddot : Fin 3 → ℝ} {t : ℝ}
    (hθ : ∀ k, HasDerivAt (fun s ↦ θ s k) (θ_dot t k) t)
    (hθ_dot : ∀ k, HasDerivAt (fun s ↦ θ_dot s k) (θ_ddot k) t) (i : Fin 3) :
    HasDerivAt (fun s ↦ (euler321RateToBodyOmega (θ s) *ᵥ θ_dot s) i)
      ((euler321RateToBodyOmega (θ t) *ᵥ θ_ddot +
        euler321RateToBodyOmegaDeriv (θ t) (θ_dot t) *ᵥ θ_dot t) i) t :=
  hasDerivAt_pi.mp
    (hasDerivAt_mulVec_frame (hasDerivAt_euler321RateToBodyOmega hθ) (hasDerivAt_pi.mpr hθ_dot)) i

end AttitudeKinematics321

/-! ### 3. Generalized Coordinate Mapping and Free-Buoy Equations of Motion -/

section GeneralizedFreeBuoyEOM

/-- Block velocity map $\bar{B}(\theta) = \mathrm{diag}(I_3, [B(\theta)]^{-1}, I_N)$. -/
noncomputable def genVelBlockMap (N : ℕ) (θ : Fin 3 → ℝ) :
    Matrix (GeneralizedCoordIdx N) (GeneralizedCoordIdx N) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 (euler321RateToBodyOmega θ)) 0 0 1
theorem genVelBlockMap_def (N : ℕ) (θ : Fin 3 → ℝ) : genVelBlockMap N θ =
    Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 (euler321RateToBodyOmega θ)) 0 0 1  := by rfl
@[simp, grind =] theorem genVelBlockMap_mulVec (N : ℕ) (θ v_sa θ_dot : Fin 3 → ℝ)
    (η_dot : Fin N → ℝ) : genVelBlockMap N θ *ᵥ Sum.elim (Sum.elim v_sa θ_dot) η_dot =
      Sum.elim (Sum.elim v_sa (euler321RateToBodyOmega θ *ᵥ θ_dot)) η_dot := by
  simp only [genVelBlockMap_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
    add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
@[simp, grind =] theorem transpose_genVelBlockMap_mulVec (N : ℕ) (θ f_x τ_s : Fin 3 → ℝ)
    (f_η : Fin N → ℝ) : (genVelBlockMap N θ)ᵀ *ᵥ Sum.elim (Sum.elim f_x τ_s) f_η =
      Sum.elim (Sum.elim f_x ((euler321RateToBodyOmega θ)ᵀ *ᵥ τ_s)) f_η := by
  simp only [genVelBlockMap_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_one, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
    add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- Determinant of `genVelBlockMap`: $\det(\bar{B}(\theta)) = -\cos\theta_2$. -/
theorem det_genVelBlockMap (N : ℕ) (θ : Fin 3 → ℝ) :
    (genVelBlockMap N θ).det = -Real.cos (θ 1) := by
  rw [genVelBlockMap_def, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, Matrix.det_one, one_mul, mul_one, det_euler321RateToBodyOmega]

/-- `genVelBlockMap N θ` is invertible if and only if $\cos\theta_2 \neq 0$. -/
theorem isUnit_genVelBlockMap_iff (N : ℕ) (θ : Fin 3 → ℝ) :
    IsUnit (genVelBlockMap N θ) ↔ Real.cos (θ 1) ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_genVelBlockMap, IsUnit.neg_iff, isUnit_iff_ne_zero]

/-- Block derivative $\dot{\bar{B}}(\theta, \dot{\theta}) = \mathrm{diag}(0, [\dot{B}]^{-1}, 0)$. -/
noncomputable def genVelBlockMapDeriv (N : ℕ) (θ θ_dot : Fin 3 → ℝ) :
    Matrix (GeneralizedCoordIdx N) (GeneralizedCoordIdx N) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks 0 0 0 (euler321RateToBodyOmegaDeriv θ θ_dot)) 0 0 0
theorem genVelBlockMapDeriv_def (N : ℕ) (θ θ_dot : Fin 3 → ℝ) : genVelBlockMapDeriv N θ θ_dot =
    Matrix.fromBlocks (Matrix.fromBlocks 0 0 0 (euler321RateToBodyOmegaDeriv θ θ_dot)) 0 0 0  :=
  by rfl
@[simp, grind =] theorem genVelBlockMapDeriv_mulVec (N : ℕ) (θ θ_dot v_sa θ_dot' : Fin 3 → ℝ)
    (η_dot : Fin N → ℝ) : genVelBlockMapDeriv N θ θ_dot *ᵥ Sum.elim (Sum.elim v_sa θ_dot') η_dot =
      Sum.elim (Sum.elim (0 : Fin 3 → ℝ) (euler321RateToBodyOmegaDeriv θ θ_dot *ᵥ θ_dot'))
        (0 : Fin N → ℝ) := by
  simp only [genVelBlockMapDeriv_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
    zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]

/-- For a non-rotating / heave-only motion ($\dot{\theta} = 0$), $\dot{\bar{B}}$ vanishes. -/
@[simp] theorem genVelBlockMapDeriv_zero_rate (N : ℕ) (θ : Fin 3 → ℝ) :
    genVelBlockMapDeriv N θ 0 = 0 := by
  rw [genVelBlockMapDeriv_def, euler321RateToBodyOmegaDeriv_zero_rate, Matrix.fromBlocks_zero,
    Matrix.fromBlocks_zero]

/-- Entrywise time derivative of `genVelBlockMap` along a differentiable Euler-angle curve. -/
theorem hasDerivAt_genVelBlockMap {N : ℕ} {θ : ℝ → Fin 3 → ℝ} {θ_dot : Fin 3 → ℝ} {t : ℝ}
    (hθ : ∀ k, HasDerivAt (fun s ↦ θ s k) (θ_dot k) t) (u v : GeneralizedCoordIdx N) :
    HasDerivAt (fun s ↦ genVelBlockMap N (θ s) u v)
      (genVelBlockMapDeriv N (θ t) θ_dot u v) t := by
  rcases u with ((i | i) | k) <;> rcases v with ((j | j) | l) <;>
    simp only [genVelBlockMap_def, genVelBlockMapDeriv_def, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply] <;>
    first | exact hasDerivAt_const t _ | exact hasDerivAt_euler321RateToBodyOmega hθ _ _

/-- Time derivative of $\dot{x}(s) = \bar{B}(\theta(s))\dot{q}(s)$:
$\ddot{x}(t) = \bar{B}(\theta(t))\ddot{q} + \dot{\bar{B}}(\theta(t), \dot{\theta}(t))\dot{q}(t)$. -/
theorem hasDerivAt_quasiVelocity_eq {N : ℕ} {θ : ℝ → Fin 3 → ℝ}
    {q_dot : ℝ → GeneralizedCoordIdx N → ℝ} {q_ddot : GeneralizedCoordIdx N → ℝ} {t : ℝ}
    (hθ : ∀ k, HasDerivAt (fun s ↦ θ s k) (q_dot t (Sum.inl (Sum.inr k))) t)
    (hq_dot : ∀ idx, HasDerivAt (fun s ↦ q_dot s idx) (q_ddot idx) t)
    (idx : GeneralizedCoordIdx N) :
    HasDerivAt (fun s ↦ (genVelBlockMap N (θ s) *ᵥ q_dot s) idx)
      ((genVelBlockMap N (θ t) *ᵥ q_ddot +
        genVelBlockMapDeriv N (θ t) (fun k ↦ q_dot t (Sum.inl (Sum.inr k))) *ᵥ q_dot t) idx) t :=
  hasDerivAt_pi.mp
    (hasDerivAt_mulVec_frame (hasDerivAt_genVelBlockMap hθ) (hasDerivAt_pi.mpr hq_dot)) idx

/-- Generalized mass matrix $\bar{M}(\theta) = \bar{B}(\theta)^\mathsf{T} M \bar{B}(\theta)$. -/
noncomputable def genMassMatrix {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) (θ : Fin 3 → ℝ) :
    Matrix (GeneralizedCoordIdx N) (GeneralizedCoordIdx N) ℝ :=
  (genVelBlockMap N θ)ᵀ * systemMassMatrix m J_s M_ee * genVelBlockMap N θ
theorem genMassMatrix_def {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) (θ : Fin 3 → ℝ) : genMassMatrix m J_s M_ee θ =
      (genVelBlockMap N θ)ᵀ * systemMassMatrix m J_s M_ee * genVelBlockMap N θ  := by rfl

/-- Explicit block-diagonal decomposition of `genMassMatrix`. -/
theorem genMassMatrix_eq_fromBlocks {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) (θ : Fin 3 → ℝ) :
    genMassMatrix m J_s M_ee θ =
      Matrix.fromBlocks (Matrix.fromBlocks (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
        ((euler321RateToBodyOmega θ)ᵀ * J_s * euler321RateToBodyOmega θ)) 0 0 M_ee := by
  simp only [genMassMatrix_def, genVelBlockMap_def, systemMassMatrix_def,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_one,
    Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.one_mul, Matrix.mul_one]

/-- Positive definiteness of `genMassMatrix` away from gimbal lock ($\cos\theta_2 \neq 0$). -/
theorem posDef_genMassMatrix {N : ℕ} {m : ℝ} {J_s : Matrix (Fin 3) (Fin 3) ℝ}
    {M_ee : Matrix (Fin N) (Fin N) ℝ} {θ : Fin 3 → ℝ}
    (hm : 0 < m) (hJ : J_s.PosDef) (hM : M_ee.PosDef) (hθ : Real.cos (θ 1) ≠ 0) :
    (genMassMatrix m J_s M_ee θ).PosDef := by
  rw [genMassMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posDef_systemMassMatrix hm hJ hM).conjTranspose_mul_mul_same
    (mulVec_injective_of_isUnit ((isUnit_genVelBlockMap_iff N θ).mpr hθ))

/-- Sharpness of $\cos\theta_2 \neq 0$: `genMassMatrix` is not positive definite at $\pi / 2$. -/
theorem not_posDef_genMassMatrix_pi_div_two {N : ℕ} (m : ℝ) (J_s : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee : Matrix (Fin N) (Fin N) ℝ) {θ : Fin 3 → ℝ} (hθ : θ 1 = Real.pi / 2) :
    ¬(genMassMatrix m J_s M_ee θ).PosDef := fun hpos ↦ by
  let v : GeneralizedCoordIdx N → ℝ :=
    Sum.elim (Sum.elim (0 : Fin 3 → ℝ) ![1, 0, 1]) (0 : Fin N → ℝ)
  have hv_ne : v ≠ 0 := fun hv0 ↦ by simpa [v] using congrFun hv0 (Sum.inl (Sum.inr 0))
  have hω : euler321RateToBodyOmega θ *ᵥ ![1, 0, 1] = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hθ]
  have hBv : genVelBlockMap N θ *ᵥ v = 0 := by
    simp only [v, genVelBlockMap_mulVec, hω]; ext ((i | i) | k) <;> rfl
  have hMv : genMassMatrix m J_s M_ee θ *ᵥ v = 0 := by
    rw [genMassMatrix_def, ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_zero]
  exact hv_ne (hpos.mulVec_injective (hMv.trans (Matrix.mulVec_zero _).symm))

/-- Generalized bias vector $\bar{a} = \bar{B}^T(M\dot{\bar{B}}\dot{q} + D\bar{B}\dot{q} + a)$. -/
noncomputable def genBiasVec {N : ℕ} (m g : ℝ) (J_s J_s_dot D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee D_ee K_ee : Matrix (Fin N) (Fin N) ℝ) (θ : Fin 3 → ℝ) (η : Fin N → ℝ)
    (q_dot : GeneralizedCoordIdx N → ℝ) : GeneralizedCoordIdx N → ℝ :=
  (genVelBlockMap N θ)ᵀ *ᵥ
    (systemMassMatrix m J_s M_ee *ᵥ
        (genVelBlockMapDeriv N θ (fun i ↦ q_dot (Sum.inl (Sum.inr i))) *ᵥ q_dot) +
      systemDampingMatrix D_x D_ω D_ee *ᵥ (genVelBlockMap N θ *ᵥ q_dot) +
      systemRestoringVec m g J_s_dot K_ee
        (euler321RateToBodyOmega θ *ᵥ fun i ↦ q_dot (Sum.inl (Sum.inr i))) η)
theorem genBiasVec_def {N : ℕ} (m g : ℝ) (J_s J_s_dot D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ)
    (M_ee D_ee K_ee : Matrix (Fin N) (Fin N) ℝ) (θ : Fin 3 → ℝ) (η : Fin N → ℝ)
    (q_dot : GeneralizedCoordIdx N → ℝ) :
    genBiasVec m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee θ η q_dot =
      (genVelBlockMap N θ)ᵀ *ᵥ
        (systemMassMatrix m J_s M_ee *ᵥ
            (genVelBlockMapDeriv N θ (fun i ↦ q_dot (Sum.inl (Sum.inr i))) *ᵥ q_dot) +
          systemDampingMatrix D_x D_ω D_ee *ᵥ (genVelBlockMap N θ *ᵥ q_dot) +
          systemRestoringVec m g J_s_dot K_ee
            (euler321RateToBodyOmega θ *ᵥ fun i ↦ q_dot (Sum.inl (Sum.inr i))) η)  := by rfl

/-- Non-rotating / heave-only specialization of `genBiasVec` when $\dot{\theta} = 0$. -/
theorem genBiasVec_of_zero_euler_rate {N : ℕ} (m g : ℝ)
    (J_s J_s_dot D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ) (M_ee D_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
    (θ v_sa : Fin 3 → ℝ) (η η_dot : Fin N → ℝ) :
    genBiasVec m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee θ η
        (Sum.elim (Sum.elim v_sa (0 : Fin 3 → ℝ)) η_dot) =
      Sum.elim (Sum.elim (D_x *ᵥ v_sa + (m * g) • ![0, 0, 1]) (0 : Fin 3 → ℝ))
        (D_ee *ᵥ η_dot + K_ee *ᵥ η) := by
  have hθ0 : (fun i ↦ (Sum.elim (Sum.elim v_sa (0 : Fin 3 → ℝ)) η_dot :
      GeneralizedCoordIdx N → ℝ) (Sum.inl (Sum.inr i))) = 0  := by rfl
  rw [genBiasVec_def, hθ0, genVelBlockMapDeriv_zero_rate, Matrix.zero_mulVec, Matrix.mulVec_zero,
    zero_add, genVelBlockMap_mulVec, Matrix.mulVec_zero, systemDampingMatrix_mulVec,
    Matrix.mulVec_zero, systemRestoringVec_def, Matrix.mulVec_zero, sum_elim_add, sum_elim_add,
    zero_add, transpose_genVelBlockMap_mulVec, Matrix.mulVec_zero]

/-- Substitution of $\dot{x} = \bar{B}\dot{q}$ and $\ddot{x} = \bar{B}\ddot{q} +
\dot{\bar{B}}\dot{q}$ into the quasi-velocity residual. -/
theorem quasiVelocityResidual_eq_genCoord {N : ℕ} (m g : ℝ)
    (J_s J_s_dot D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ) (M_ee D_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
    (θ : Fin 3 → ℝ) (η : Fin N → ℝ) (q_dot q_ddot : GeneralizedCoordIdx N → ℝ) :
    systemMassMatrix m J_s M_ee *ᵥ (genVelBlockMap N θ *ᵥ q_ddot +
        genVelBlockMapDeriv N θ (fun i ↦ q_dot (Sum.inl (Sum.inr i))) *ᵥ q_dot) +
      (systemMassDerivMatrix J_s_dot + systemDampingMatrix D_x D_ω D_ee) *ᵥ
        (genVelBlockMap N θ *ᵥ q_dot) + systemPotentialVec m g K_ee η =
    systemMassMatrix m J_s M_ee *ᵥ (genVelBlockMap N θ *ᵥ q_ddot) +
      (systemMassMatrix m J_s M_ee *ᵥ
          (genVelBlockMapDeriv N θ (fun i ↦ q_dot (Sum.inl (Sum.inr i))) *ᵥ q_dot) +
        systemDampingMatrix D_x D_ω D_ee *ᵥ (genVelBlockMap N θ *ᵥ q_dot) +
        systemRestoringVec m g J_s_dot K_ee
          (euler321RateToBodyOmega θ *ᵥ fun i ↦ q_dot (Sum.inl (Sum.inr i))) η) := by
  have hBq : genVelBlockMap N θ *ᵥ q_dot = Sum.elim (Sum.elim (fun i ↦ q_dot (Sum.inl (Sum.inl i)))
      (euler321RateToBodyOmega θ *ᵥ fun i ↦ q_dot (Sum.inl (Sum.inr i))))
      (fun k ↦ q_dot (Sum.inr k)) := by
    conv_lhs => rw [← sum_elim_eta_coord q_dot, genVelBlockMap_mulVec]
  have hrest := systemMassDerivMatrix_mulVec_add_systemPotentialVec m g J_s_dot K_ee
    (fun i ↦ q_dot (Sum.inl (Sum.inl i)))
    (euler321RateToBodyOmega θ *ᵥ fun i ↦ q_dot (Sum.inl (Sum.inr i))) η (fun k ↦ q_dot (Sum.inr k))
  rw [← hBq] at hrest; rw [Matrix.mulVec_add, Matrix.add_mulVec, ← hrest]; abel

/-- Pre-multiplying the quasi-velocity residual by $\bar{B}(\theta)^\mathsf{T}$ yields
$\bar{M}(\theta)\ddot{q} + \bar{a}$. -/
theorem transpose_genVelBlockMap_mulVec_quasiVelocityResidual {N : ℕ} (m g : ℝ)
    (J_s J_s_dot D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ) (M_ee D_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
    (θ : Fin 3 → ℝ) (η : Fin N → ℝ) (q_dot q_ddot : GeneralizedCoordIdx N → ℝ) :
    (genVelBlockMap N θ)ᵀ *ᵥ (systemMassMatrix m J_s M_ee *ᵥ (genVelBlockMap N θ *ᵥ q_ddot +
        genVelBlockMapDeriv N θ (fun i ↦ q_dot (Sum.inl (Sum.inr i))) *ᵥ q_dot) +
      (systemMassDerivMatrix J_s_dot + systemDampingMatrix D_x D_ω D_ee) *ᵥ
        (genVelBlockMap N θ *ᵥ q_dot) + systemPotentialVec m g K_ee η) =
    genMassMatrix m J_s M_ee θ *ᵥ q_ddot +
      genBiasVec m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee θ η q_dot := by
  rw [quasiVelocityResidual_eq_genCoord, Matrix.mulVec_add, genMassMatrix_def, genBiasVec_def,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Equivalence of the generalized-coordinate and quasi-velocity free-buoy EOM**: whenever
$\cos\theta_2 \neq 0$, $\bar{M}(\theta)\ddot{q} + \bar{a} = 0$ holds iff the quasi-velocity EOM
holds on $\dot{x} = \bar{B}\dot{q}$ and $\ddot{x} = \bar{B}\ddot{q} + \dot{\bar{B}}\dot{q}$. -/
theorem genFreeBuoyEOM_iff_quasiVelocityEOM {N : ℕ} (m g : ℝ)
    (J_s J_s_dot D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ) (M_ee D_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
    {θ : Fin 3 → ℝ} (hθ : Real.cos (θ 1) ≠ 0) (η : Fin N → ℝ)
    (q_dot q_ddot : GeneralizedCoordIdx N → ℝ) :
    genMassMatrix m J_s M_ee θ *ᵥ q_ddot +
        genBiasVec m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee θ η q_dot = 0 ↔
      systemMassMatrix m J_s M_ee *ᵥ (genVelBlockMap N θ *ᵥ q_ddot +
          genVelBlockMapDeriv N θ (fun i ↦ q_dot (Sum.inl (Sum.inr i))) *ᵥ q_dot) +
        (systemMassDerivMatrix J_s_dot + systemDampingMatrix D_x D_ω D_ee) *ᵥ
          (genVelBlockMap N θ *ᵥ q_dot) + systemPotentialVec m g K_ee η = 0 := by
  rw [← transpose_genVelBlockMap_mulVec_quasiVelocityResidual]
  have hUT : IsUnit (genVelBlockMap N θ)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, det_genVelBlockMap, IsUnit.neg_iff,
      isUnit_iff_ne_zero]; exact hθ
  exact ⟨fun h ↦ mulVec_injective_of_isUnit hUT (h.trans (Matrix.mulVec_zero _).symm),
    fun h ↦ by rw [h, Matrix.mulVec_zero]⟩

/-- **Trajectory form of the free-buoy generalized equations of motion**: along any differentiable
trajectory $q(s)$ with velocity $\dot{q}(s)$, acceleration $\ddot{q}$ at $t$, angular acceleration
$\dot{\omega}_{sa}$ at $t$, and $\cos\theta_2(t) \neq 0$, $\bar{M}\ddot{q} + \bar{a} = 0$ at $t$ is
equivalent to the translational, rotational, and modal equations of motion at $t$. -/
theorem genFreeBuoyEOM_trajectory_iff {N : ℕ} (m g : ℝ)
    (J_s J_s_dot D_x D_ω : Matrix (Fin 3) (Fin 3) ℝ) (M_ee D_ee K_ee : Matrix (Fin N) (Fin N) ℝ)
    {q q_dot : ℝ → GeneralizedCoordIdx N → ℝ} {q_ddot : GeneralizedCoordIdx N → ℝ}
    {ω_sa_dot : Fin 3 → ℝ} {t : ℝ} (hq : ∀ idx, HasDerivAt (fun s ↦ q s idx) (q_dot t idx) t)
    (hq_dot : ∀ idx, HasDerivAt (fun s ↦ q_dot s idx) (q_ddot idx) t)
    (hω_dot : ∀ i, HasDerivAt (fun s ↦ (euler321RateToBodyOmega (fun k ↦ q s (Sum.inl (Sum.inr k)))
      *ᵥ fun k ↦ q_dot s (Sum.inl (Sum.inr k))) i) (ω_sa_dot i) t)
    (hθ : Real.cos (q t (Sum.inl (Sum.inr 1))) ≠ 0) :
    let θ_t := fun i ↦ q t (Sum.inl (Sum.inr i)); let η_t := fun k ↦ q t (Sum.inr k)
    let v_sa := fun i ↦ q_dot t (Sum.inl (Sum.inl i))
    let a_sa := fun i ↦ q_ddot (Sum.inl (Sum.inl i))
    let ω_sa := euler321RateToBodyOmega θ_t *ᵥ fun i ↦ q_dot t (Sum.inl (Sum.inr i))
    let η_dot := fun k ↦ q_dot t (Sum.inr k); let η_ddot := fun k ↦ q_ddot (Sum.inr k)
    genMassMatrix m J_s M_ee θ_t *ᵥ q_ddot +
        genBiasVec m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee θ_t η_t (q_dot t) = 0 ↔
      (m • a_sa + D_x *ᵥ v_sa + (m * g) • ![0, 0, 1] = 0 ∧
        J_s *ᵥ ω_sa_dot + (J_s_dot + D_ω) *ᵥ ω_sa = 0) ∧
        M_ee *ᵥ η_ddot + D_ee *ᵥ η_dot + K_ee *ᵥ η_t = 0 := by
  intro θ_t η_t v_sa a_sa ω_sa η_dot η_ddot
  have hω_eq : ω_sa_dot = euler321RateToBodyOmega θ_t *ᵥ (fun i ↦ q_ddot (Sum.inl (Sum.inr i))) +
      euler321RateToBodyOmegaDeriv θ_t (fun i ↦ q_dot t (Sum.inl (Sum.inr i))) *ᵥ
        fun i ↦ q_dot t (Sum.inl (Sum.inr i)) :=
    funext fun i ↦ (hω_dot i).unique (hasDerivAt_bodyOmega_euler321
      (fun k ↦ hq (Sum.inl (Sum.inr k))) (fun k ↦ hq_dot (Sum.inl (Sum.inr k))) i)
  have hxdot : genVelBlockMap N θ_t *ᵥ q_dot t = Sum.elim (Sum.elim v_sa ω_sa) η_dot := by
    conv_lhs => rw [← sum_elim_eta_coord (q_dot t), genVelBlockMap_mulVec]
  have hxddot : genVelBlockMap N θ_t *ᵥ q_ddot +
      genVelBlockMapDeriv N θ_t (fun i ↦ q_dot t (Sum.inl (Sum.inr i))) *ᵥ q_dot t =
      Sum.elim (Sum.elim a_sa ω_sa_dot) η_ddot := by
    conv_lhs => rw [← sum_elim_eta_coord q_ddot, genVelBlockMap_mulVec,
      ← sum_elim_eta_coord (q_dot t), genVelBlockMapDeriv_mulVec]
    simp only [sum_elim_add, add_zero, Sum.elim_inl, Sum.elim_inr, hω_eq]; rfl
  rw [genFreeBuoyEOM_iff_quasiVelocityEOM m g J_s J_s_dot D_x D_ω M_ee D_ee K_ee hθ,
    hxdot, hxddot, quasiVelocityEOM_iff_decoupled]

end GeneralizedFreeBuoyEOM

attribute [nolint defsWithUnderscore]
  systemMassMatrix systemMassDerivMatrix systemDampingMatrix systemPotentialVec
  systemRestoringVec euler321RateToBodyOmega euler321RateToBodyOmegaDeriv
  genVelBlockMap genVelBlockMapDeriv genMassMatrix genBiasVec

end Papers.arxiv_2201_08942
