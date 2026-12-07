module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. Rajagopal, Casey Rodriguez, "On an
   elastic strain-limiting special Cosserat rod model", arXiv:2205.10875 (v2),
   https://arxiv.org/abs/2205.10875. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2205_10875.Constitutive
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Euler Angles and Reduced Equilibrium Equations for Strain-Limiting Cosserat Rods

This module formalizes the opening of Section 4 ("Some explicit equilibrium states") and
Section 4.1 ("Euler angles and reduced equations") of K. R. Rajagopal and Casey Rodriguez,
*"On an elastic strain-limiting special Cosserat rod model"* (`arXiv:2205.10875v2`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_10875.rotateTransverseBasis`: proper rotation of the transverse plane
  spanned by `{g₁, g₂}` preserving `g₃`, together with right-handed orthonormality and the gauge
  reduction `φ ↦ φ - φ(0)` achieving `φ(0) = 0`.
- `Papers.arxiv_2205_10875.eulerE` and `Papers.arxiv_2205_10875.eulerFrame`: the intermediate
  spherical-coordinate orthonormal basis `{e₁, e₂, e₃}` and Euler-angle director frame
  `{d₁, d₂, d₃}`, proved right-handed orthonormal and exhaustive on all right-handed orthonormal
  frames (`exists_eulerAngles_of_frame`).
- `Papers.arxiv_2205_10875.eulerRodConfiguration` and
  `Papers.arxiv_2205_10875.HasEulerParameterization`: differentiable Cosserat rod configurations
  parameterized by Euler angles `(φ, θ, ψ)` relative to an ambient frame `g`.
- `Papers.arxiv_2205_10875.eq_n_of_end_thrust`, `Papers.arxiv_2205_10875.eulerCoupleM`, and
  `Papers.arxiv_2205_10875.eulerForceN`: spatially constant contact force `n(s) = N g₃` under
  zero body force and prescribed end thrust, component transformations between `{d_k}` and `{e_k}`,
  and rotational invariance of `stressQuadForm` and `complianceFactor`.
- `Papers.arxiv_2205_10875.strainU_zero_euler`, `Papers.arxiv_2205_10875.strainU_one_euler`,
  `Papers.arxiv_2205_10875.strainU_two_euler`, `Papers.arxiv_2205_10875.bendingComplianceU`,
  `Papers.arxiv_2205_10875.shearComplianceV`, and
  `Papers.arxiv_2205_10875.reduced_euler_ode_system`: kinematic formulas for `(u₁, u₂, u₃)` in
  terms of `(φ, θ, ψ)` and the reduced six-equation first-order ODE system for
  `(φ, θ, ψ, M₁, M₂, M₃)`.

## Source correspondence

- Section 4 preamble (`Strain_Limited_SCRod.tex`, lines 862–870): constant contact force
  `n(s) = N g₃` under zero body force and end thrust `n(L) = N g₃`.
- Section 4.1 (`Strain_Limited_SCRod.tex`, lines 872–935): spherical and Euler bases
  , , , director expansion ,
  intermediate-basis components – and
  –, strain-Euler relations
  –, bending and shear compliances `u` and `v`, and
  reduced equilibrium system , , ,
  –.
- Transverse-plane rotation achieving `φ(0) = 0` (`Strain_Limited_SCRod.tex`, lines 973 and 1076).

## Formalization Notes

Line 925 of `arXiv:2205.10875v2` prints `\theta' = -u M_2` instead of
`\theta' = u M_2`. Indeed, combining `u₁ = \theta' \sin\psi - \varphi' \sin\theta \cos\psi`, `u₂
= \theta' \cos\psi + \varphi' \sin\theta \sin\psi`, `u_\mu = u m_\mu`, and `M_2 = m_1 \sin\psi +
m_2 \cos\psi` gives `\theta' = u_1 \sin\psi + u_2 \cos\psi = u M_2` (which is also needed
for `\theta' M_1 + \sin\theta \varphi' M_2 = 0` in , `M_3' = 0`). A concrete
zero-load strain-limited equilibrium counterexample refuting the printed minus sign is proved in
`exists_printed_thetaseq_sign_counterexample`.
-/

public section

namespace Papers.arxiv_2205_10875

open Matrix Real InnerProductSpace
open scoped RealInnerProductSpace

/-! ## Transverse Plane Rotation, Euler Basis `{e_k}`, and Director Frame `{d_k}` -/

/-- Proper rotation of the transverse plane `span {g 0, g 1}` by angle `φ₀` leaving `g 2` fixed. -/
noncomputable def rotateTransverseBasis (g : Fin 3 → Vec3) (φ₀ : ℝ) : Fin 3 → Vec3 :=
  ![Real.cos φ₀ • g 0 + Real.sin φ₀ • g 1, -Real.sin φ₀ • g 0 + Real.cos φ₀ • g 1, g 2]

/-- Definitional formula for `rotateTransverseBasis`. -/
theorem rotateTransverseBasis_def (g : Fin 3 → Vec3) (φ₀ : ℝ) :
    rotateTransverseBasis g φ₀ =
      ![Real.cos φ₀ • g 0 + Real.sin φ₀ • g 1, -Real.sin φ₀ • g 0 + Real.cos φ₀ • g 1, g 2] := by
  rfl

@[simp]
theorem rotateTransverseBasis_zero (g : Fin 3 → Vec3) (φ₀ : ℝ) :
    rotateTransverseBasis g φ₀ 0 = Real.cos φ₀ • g 0 + Real.sin φ₀ • g 1 := by rfl

@[simp]
theorem rotateTransverseBasis_one (g : Fin 3 → Vec3) (φ₀ : ℝ) :
    rotateTransverseBasis g φ₀ 1 = -Real.sin φ₀ • g 0 + Real.cos φ₀ • g 1 := by rfl

@[simp]
theorem rotateTransverseBasis_two (g : Fin 3 → Vec3) (φ₀ : ℝ) :
    rotateTransverseBasis g φ₀ 2 = g 2 := by rfl

/-- Rotating the `(0, 1)` plane of a right-handed orthonormal frame preserves right-handed
orthonormality. -/
theorem isRightHandedOrthonormalFrame_rotateTransverseBasis {g : Fin 3 → Vec3}
    (hg : IsRightHandedOrthonormalFrame g) (φ₀ : ℝ) :
    IsRightHandedOrthonormalFrame (rotateTransverseBasis g φ₀) := by
  rw [isRightHandedOrthonormalFrame_iff]
  refine ⟨orthonormal_iff_ite.mpr fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rotateTransverseBasis_zero,
        rotateTransverseBasis_one, rotateTransverseBasis_two, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hg.inner_eq_ite, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
    · linear_combination Real.cos_sq_add_sin_sq φ₀
    · ring
    · ring
    · linear_combination Real.cos_sq_add_sin_sq φ₀
  · simp only [rotateTransverseBasis_zero, rotateTransverseBasis_one, rotateTransverseBasis_two,
      cross3_add_left, cross3_add_right, cross3_smul_left, cross3_smul_right, cross3_self,
      smul_zero, add_zero, zero_add]
    rw [cross3_anticomm (g 1) (g 0), smul_neg, smul_neg, hg.cross3_zero_one]
    ext k
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (g 2 k) * Real.cos_sq_add_sin_sq φ₀

/-- The intermediate spherical-coordinate basis `{e₁, e₂, e₃}` associated with ambient frame `g`
and spherical angles `(φ, θ)`. -/
noncomputable def eulerE (g : Fin 3 → Vec3) (φ θ : ℝ) : Fin 3 → Vec3 :=
  ![Real.cos θ • (Real.cos φ • g 0 + Real.sin φ • g 1) - Real.sin θ • g 2,
    -Real.sin φ • g 0 + Real.cos φ • g 1,
    Real.sin θ • (Real.cos φ • g 0 + Real.sin φ • g 1) + Real.cos θ • g 2]

/-- Definitional formula for `eulerE`. -/
theorem eulerE_def (g : Fin 3 → Vec3) (φ θ : ℝ) :
    eulerE g φ θ =
      ![Real.cos θ • (Real.cos φ • g 0 + Real.sin φ • g 1) - Real.sin θ • g 2,
        -Real.sin φ • g 0 + Real.cos φ • g 1,
        Real.sin θ • (Real.cos φ • g 0 + Real.sin φ • g 1) + Real.cos θ • g 2] := by rfl

@[simp]
theorem eulerE_zero (g : Fin 3 → Vec3) (φ θ : ℝ) :
    eulerE g φ θ 0 = Real.cos θ • (Real.cos φ • g 0 + Real.sin φ • g 1) - Real.sin θ • g 2 := by
  rfl

@[simp]
theorem eulerE_one (g : Fin 3 → Vec3) (φ θ : ℝ) :
    eulerE g φ θ 1 = -Real.sin φ • g 0 + Real.cos φ • g 1 := by rfl

@[simp]
theorem eulerE_two (g : Fin 3 → Vec3) (φ θ : ℝ) :
    eulerE g φ θ 2 = Real.sin θ • (Real.cos φ • g 0 + Real.sin φ • g 1) + Real.cos θ • g 2 := by
  rfl

/-- The intermediate basis `eulerE g φ θ` is a right-handed orthonormal frame whenever `g` is. -/
theorem isRightHandedOrthonormalFrame_eulerE {g : Fin 3 → Vec3}
    (hg : IsRightHandedOrthonormalFrame g) (φ θ : ℝ) :
    IsRightHandedOrthonormalFrame (eulerE g φ θ) := by
  let b := rotateTransverseBasis g φ
  have hb : IsRightHandedOrthonormalFrame b :=
    isRightHandedOrthonormalFrame_rotateTransverseBasis hg φ
  have he0 : eulerE g φ θ 0 = Real.cos θ • b 0 - Real.sin θ • b 2 := by rfl
  have he1 : eulerE g φ θ 1 = b 1 := by rfl
  have he2 : eulerE g φ θ 2 = Real.sin θ • b 0 + Real.cos θ • b 2 := by rfl
  rw [isRightHandedOrthonormalFrame_iff]
  refine ⟨orthonormal_iff_ite.mpr fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, he0, he1, he2, sub_eq_add_neg,
        ← neg_smul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hb.inner_eq_ite, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero,
        zero_add]
    · linear_combination Real.cos_sq_add_sin_sq θ
    · ring
    · ring
    · linear_combination Real.cos_sq_add_sin_sq θ
  · rw [he0, he1, he2, sub_eq_add_neg, ← neg_smul, cross3_add_left, cross3_smul_left,
      cross3_smul_left, hb.cross3_zero_one, cross3_anticomm (b 2) (b 1), hb.cross3_one_two,
      smul_neg, neg_smul, neg_neg, add_comm]

/-- Defining cross-product identity `e₂ × e₃ = e₁` for the spherical basis `eulerE`. -/
theorem cross3_eulerE_one_two {g : Fin 3 → Vec3} (hg : IsRightHandedOrthonormalFrame g)
    (φ θ : ℝ) :
    cross3 (eulerE g φ θ 1) (eulerE g φ θ 2) = eulerE g φ θ 0 :=
  (isRightHandedOrthonormalFrame_eulerE hg φ θ).cross3_one_two

/-- The Euler-angle director frame `{d₁, d₂, d₃}` parameterized by `(φ, θ, ψ)` relative to `g`. -/
noncomputable def eulerFrame (g : Fin 3 → Vec3) (φ θ ψ : ℝ) : Fin 3 → Vec3 :=
  ![Real.cos ψ • eulerE g φ θ 0 + Real.sin ψ • eulerE g φ θ 1,
    -Real.sin ψ • eulerE g φ θ 0 + Real.cos ψ • eulerE g φ θ 1, eulerE g φ θ 2]

/-- Definitional formula for `eulerFrame`. -/
theorem eulerFrame_def (g : Fin 3 → Vec3) (φ θ ψ : ℝ) :
    eulerFrame g φ θ ψ =
      ![Real.cos ψ • eulerE g φ θ 0 + Real.sin ψ • eulerE g φ θ 1,
        -Real.sin ψ • eulerE g φ θ 0 + Real.cos ψ • eulerE g φ θ 1, eulerE g φ θ 2] := by rfl

@[simp]
theorem eulerFrame_zero (g : Fin 3 → Vec3) (φ θ ψ : ℝ) :
    eulerFrame g φ θ ψ 0 = Real.cos ψ • eulerE g φ θ 0 + Real.sin ψ • eulerE g φ θ 1 := by rfl

@[simp]
theorem eulerFrame_one (g : Fin 3 → Vec3) (φ θ ψ : ℝ) :
    eulerFrame g φ θ ψ 1 = -Real.sin ψ • eulerE g φ θ 0 + Real.cos ψ • eulerE g φ θ 1 := by rfl

@[simp]
theorem eulerFrame_two (g : Fin 3 → Vec3) (φ θ ψ : ℝ) :
    eulerFrame g φ θ ψ 2 = eulerE g φ θ 2 := by rfl

/-- `eulerFrame g φ θ ψ` coincides with rotating the transverse plane of `eulerE g φ θ` by `ψ`. -/
theorem eulerFrame_eq_rotateTransverseBasis (g : Fin 3 → Vec3) (φ θ ψ : ℝ) :
    eulerFrame g φ θ ψ = rotateTransverseBasis (eulerE g φ θ) ψ := by rfl

/-- The Euler director frame `eulerFrame g φ θ ψ` is right-handed orthonormal whenever `g` is. -/
theorem isRightHandedOrthonormalFrame_eulerFrame {g : Fin 3 → Vec3}
    (hg : IsRightHandedOrthonormalFrame g) (φ θ ψ : ℝ) :
    IsRightHandedOrthonormalFrame (eulerFrame g φ θ ψ) :=
  isRightHandedOrthonormalFrame_rotateTransverseBasis
    (isRightHandedOrthonormalFrame_eulerE hg φ θ) ψ

/-- Inverse expression for `eulerE g φ θ 0` in terms of `eulerFrame g φ θ ψ`. -/
theorem eulerE_zero_eq_eulerFrame (g : Fin 3 → Vec3) (φ θ ψ : ℝ) :
    eulerE g φ θ 0 =
      Real.cos ψ • eulerFrame g φ θ ψ 0 - Real.sin ψ • eulerFrame g φ θ ψ 1 := by
  ext k
  simp only [eulerFrame_zero, eulerFrame_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  linear_combination (eulerE g φ θ 0 k) * (Real.cos_sq_add_sin_sq ψ).symm

/-- Inverse expression for `eulerE g φ θ 1` in terms of `eulerFrame g φ θ ψ`. -/
theorem eulerE_one_eq_eulerFrame (g : Fin 3 → Vec3) (φ θ ψ : ℝ) :
    eulerE g φ θ 1 =
      Real.sin ψ • eulerFrame g φ θ ψ 0 + Real.cos ψ • eulerFrame g φ θ ψ 1 := by
  ext k
  simp only [eulerFrame_zero, eulerFrame_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (eulerE g φ θ 1 k) * (Real.cos_sq_add_sin_sq ψ).symm

/-- Expansion of `g 2` in the intermediate basis `eulerE g φ θ`. -/
theorem g2_eq_eulerE (g : Fin 3 → Vec3) (φ θ : ℝ) :
    g 2 = -Real.sin θ • eulerE g φ θ 0 + Real.cos θ • eulerE g φ θ 2 := by
  ext k
  simp only [eulerE_zero, eulerE_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (g 2 k) * (Real.cos_sq_add_sin_sq θ).symm

/-- Expansion of `g 2` in the Euler director frame `eulerFrame g φ θ ψ`. -/
theorem g2_eq_eulerFrame (g : Fin 3 → Vec3) (φ θ ψ : ℝ) :
    g 2 =
      (-Real.sin θ * Real.cos ψ) • eulerFrame g φ θ ψ 0 +
        (Real.sin θ * Real.sin ψ) • eulerFrame g φ θ ψ 1 +
        Real.cos θ • eulerFrame g φ θ ψ 2 := by
  conv_lhs => rw [g2_eq_eulerE g φ θ, eulerE_zero_eq_eulerFrame g φ θ ψ, ← eulerFrame_two g φ θ ψ]
  ext k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Expansion of `eulerFrame g φ θ ψ 0` in `{g 0, g 1, g 2}` at `φ = 0`. -/
theorem eulerFrame_zero_phi_zero (g : Fin 3 → Vec3) (θ ψ : ℝ) :
    eulerFrame g 0 θ ψ 0 =
      (Real.cos ψ * Real.cos θ) • g 0 + Real.sin ψ • g 1 - (Real.cos ψ * Real.sin θ) • g 2 := by
  ext k; simp [eulerFrame_zero, eulerE_zero, eulerE_one]; ring

/-- Expansion of `eulerFrame g φ θ ψ 1` in `{g 0, g 1, g 2}` at `φ = 0`. -/
theorem eulerFrame_one_phi_zero (g : Fin 3 → Vec3) (θ ψ : ℝ) :
    eulerFrame g 0 θ ψ 1 =
      -(Real.sin ψ * Real.cos θ) • g 0 + Real.cos ψ • g 1 + (Real.sin ψ * Real.sin θ) • g 2 := by
  ext k; simp [eulerFrame_one, eulerE_zero, eulerE_one]; ring

/-- Expansion of `eulerFrame g φ θ ψ 2` in `{g 0, g 1, g 2}` at `φ = 0`. -/
theorem eulerFrame_two_phi_zero (g : Fin 3 → Vec3) (θ ψ : ℝ) :
    eulerFrame g 0 θ ψ 2 = Real.sin θ • g 0 + Real.cos θ • g 2 := by
  ext k; simp [eulerFrame_two, eulerE_two]

/-- Expansion of `eulerFrame g φ 0 ψ 0` in `{g 0, g 1}` at polar angle `θ = 0`. -/
theorem eulerFrame_zero_theta_zero (g : Fin 3 → Vec3) (φ ψ : ℝ) :
    eulerFrame g φ 0 ψ 0 = Real.cos (ψ + φ) • g 0 + Real.sin (ψ + φ) • g 1 := by
  ext k; simp [eulerFrame_zero, eulerE_zero, eulerE_one, Real.cos_add, Real.sin_add]; ring

/-- Expansion of `eulerFrame g φ 0 ψ 1` in `{g 0, g 1}` at polar angle `θ = 0`. -/
theorem eulerFrame_one_theta_zero (g : Fin 3 → Vec3) (φ ψ : ℝ) :
    eulerFrame g φ 0 ψ 1 = -Real.sin (ψ + φ) • g 0 + Real.cos (ψ + φ) • g 1 := by
  ext k; simp [eulerFrame_one, eulerE_zero, eulerE_one, Real.cos_add, Real.sin_add]; ring

/-- At polar angle `θ = 0`, the third Euler director equals `g 2`. -/
theorem eulerFrame_two_theta_zero (g : Fin 3 → Vec3) (φ ψ : ℝ) :
    eulerFrame g φ 0 ψ 2 = g 2 := by
  simp

/-- Gauge invariance of `eulerE` under a proper rotation of `span {g 0, g 1}` by `φ₀`. -/
theorem eulerE_rotateTransverseBasis (g : Fin 3 → Vec3) (φ₀ φ θ : ℝ) :
    eulerE (rotateTransverseBasis g φ₀) (φ - φ₀) θ = eulerE g φ θ := by
  have h0 :
      Real.cos (φ - φ₀) • rotateTransverseBasis g φ₀ 0 +
          Real.sin (φ - φ₀) • rotateTransverseBasis g φ₀ 1 =
        Real.cos φ • g 0 + Real.sin φ • g 1 := by
    have hφ : (φ - φ₀) + φ₀ = φ := sub_add_cancel φ φ₀
    conv_rhs => rw [← hφ, Real.cos_add, Real.sin_add]
    ext k
    simp only [rotateTransverseBasis_zero, rotateTransverseBasis_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have h1 :
      -Real.sin (φ - φ₀) • rotateTransverseBasis g φ₀ 0 +
          Real.cos (φ - φ₀) • rotateTransverseBasis g φ₀ 1 =
        -Real.sin φ • g 0 + Real.cos φ • g 1 := by
    have hφ : (φ - φ₀) + φ₀ = φ := sub_add_cancel φ φ₀
    conv_rhs => rw [← hφ, Real.cos_add, Real.sin_add]
    ext k
    simp only [rotateTransverseBasis_zero, rotateTransverseBasis_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  funext i
  fin_cases i
  · rw [Fin.zero_eta, eulerE_zero, eulerE_zero, h0, rotateTransverseBasis_two]
  · rw [Fin.mk_one, eulerE_one, eulerE_one, h1]
  · change eulerE (rotateTransverseBasis g φ₀) (φ - φ₀) θ 2 = eulerE g φ θ 2
    rw [eulerE_two, eulerE_two, h0, rotateTransverseBasis_two]

/-- Gauge invariance of `eulerFrame` under a proper rotation of `span {g 0, g 1}` by `φ₀`,
shifting `φ` to `φ - φ₀` while leaving `θ` and `ψ` unchanged. -/
theorem eulerFrame_rotateTransverseBasis (g : Fin 3 → Vec3) (φ₀ φ θ ψ : ℝ) :
    eulerFrame (rotateTransverseBasis g φ₀) (φ - φ₀) θ ψ = eulerFrame g φ θ ψ := by
  simp only [eulerFrame_eq_rotateTransverseBasis, eulerE_rotateTransverseBasis]

/-- Every right-handed orthonormal frame `d` admits an Euler-angle representation
`d = eulerFrame g φ θ ψ` with polar angle `θ ∈ [0, π]` relative to any right-handed orthonormal
basis `g`. -/
theorem exists_eulerAngles_of_frame {g d : Fin 3 → Vec3}
    (hg : IsRightHandedOrthonormalFrame g) (hd : IsRightHandedOrthonormalFrame d) :
    ∃ φ θ ψ : ℝ, θ ∈ Set.Icc 0 Real.pi ∧ d = eulerFrame g φ θ ψ := by
  let x0 : ℝ := ⟪d 2, g 0⟫
  let x1 : ℝ := ⟪d 2, g 1⟫
  let x2 : ℝ := ⟪d 2, g 2⟫
  have hd2_exp : d 2 = x0 • g 0 + x1 • g 1 + x2 • g 2 := by
    simpa [Fin.sum_univ_three, x0, x1, x2, add_assoc] using hg.eq_sum_inner_smul (d 2)
  have hx_sq : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = 1 := by
    have hnorm := hg.norm_sq_eq_sum (d 2)
    rw [hd.norm_eq_one 2, one_pow, Fin.sum_univ_three] at hnorm
    simpa [x0, x1, x2, add_assoc] using hnorm.symm
  have hx2_sq : x2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg x0, sq_nonneg x1]
  have hx2_bounds : -1 ≤ x2 ∧ x2 ≤ 1 := abs_le.mp (by simpa using Real.sqrt_le_one.mpr hx2_sq)
  let θ : ℝ := Real.arccos x2
  have hθ_mem : θ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg x2, Real.arccos_le_pi x2⟩
  have hcosθ : Real.cos θ = x2 := Real.cos_arccos hx2_bounds.1 hx2_bounds.2
  have hsinθ : Real.sin θ = Real.sqrt (x0 ^ 2 + x1 ^ 2) := by
    rw [Real.sin_arccos]
    congr 1
    linarith
  let z : ℂ := (x0 : ℂ) + (x1 : ℂ) * Complex.I
  let φ : ℝ := Complex.arg z
  have hz_re : z.re = x0 := by simp [z]
  have hz_im : z.im = x1 := by simp [z]
  have hz_norm : ‖z‖ = Real.sin θ := by
    rw [hsinθ, Complex.norm_def, Complex.normSq_apply, hz_re, hz_im]
    congr 1
    ring
  have hx0_eq : Real.sin θ * Real.cos φ = x0 := by
    simpa [hz_norm, hz_re] using Complex.norm_mul_cos_arg z
  have hx1_eq : Real.sin θ * Real.sin φ = x1 := by
    simpa [hz_norm, hz_im] using Complex.norm_mul_sin_arg z
  have he2_eq : eulerE g φ θ 2 = d 2 := by
    rw [hd2_exp, eulerE_two]
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (g 0 k) * hx0_eq + (g 1 k) * hx1_eq + (g 2 k) * hcosθ
  have he : IsRightHandedOrthonormalFrame (eulerE g φ θ) :=
    isRightHandedOrthonormalFrame_eulerE hg φ θ
  let y0 : ℝ := ⟪d 0, eulerE g φ θ 0⟫
  let y1 : ℝ := ⟪d 0, eulerE g φ θ 1⟫
  have hy2 : ⟪d 0, eulerE g φ θ 2⟫ = 0 := by
    rw [he2_eq]
    exact hd.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2)
  have hd0_exp : d 0 = y0 • eulerE g φ θ 0 + y1 • eulerE g φ θ 1 := by
    have hexp := he.eq_sum_inner_smul (d 0)
    rw [Fin.sum_univ_three, hy2, zero_smul, add_zero] at hexp
    exact hexp
  have hy_sq : y0 ^ 2 + y1 ^ 2 = 1 := by
    have hnorm := he.norm_sq_eq_sum (d 0)
    rw [hd.norm_eq_one 0, one_pow, Fin.sum_univ_three, hy2] at hnorm
    linarith
  let w : ℂ := (y0 : ℂ) + (y1 : ℂ) * Complex.I
  let ψ : ℝ := Complex.arg w
  have hw_re : w.re = y0 := by simp [w]
  have hw_im : w.im = y1 := by simp [w]
  have hw_norm : ‖w‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, hw_re, hw_im]
    have hmul : y0 * y0 + y1 * y1 = 1 := by linear_combination hy_sq
    rw [hmul, Real.sqrt_one]
  have hy0_eq : Real.cos ψ = y0 := by
    simpa [hw_norm, hw_re] using Complex.norm_mul_cos_arg w
  have hy1_eq : Real.sin ψ = y1 := by
    simpa [hw_norm, hw_im] using Complex.norm_mul_sin_arg w
  have hf0 : eulerFrame g φ θ ψ 0 = d 0 := by
    rw [hd0_exp, eulerFrame_zero, hy0_eq, hy1_eq]
  have hf2 : eulerFrame g φ θ ψ 2 = d 2 := by
    rw [eulerFrame_two, he2_eq]
  have hf1 : eulerFrame g φ θ ψ 1 = d 1 := by
    have hf := isRightHandedOrthonormalFrame_eulerFrame hg φ θ ψ
    rw [← hf.cross3_two_zero, hf2, hf0, hd.cross3_two_zero]
  refine ⟨φ, θ, ψ, hθ_mem, ?_⟩
  funext i
  fin_cases i
  · exact hf0.symm
  · exact hf1.symm
  · exact hf2.symm

/-! ## Differentiable Euler-Parameterized Rod Configurations -/

private theorem hasDerivAt_eulerU (g : Fin 3 → Vec3) {φ : ℝ → ℝ} {φ' s : ℝ}
    (hφ : HasDerivAt φ φ' s) :
    HasDerivAt (fun t ↦ Real.cos (φ t) • g 0 + Real.sin (φ t) • g 1)
      (φ' • eulerE g (φ s) (0 : ℝ) 1) s := by
  refine ((hφ.cos.smul_const (g 0)).add (hφ.sin.smul_const (g 1))).congr_deriv ?_
  ext k
  simp [eulerE_one]
  ring

private theorem hasDerivAt_eulerE_zero (g : Fin 3 → Vec3) {φ θ : ℝ → ℝ} {φ' θ' s : ℝ}
    (hφ : HasDerivAt φ φ' s) (hθ : HasDerivAt θ θ' s) :
    HasDerivAt (fun t ↦ eulerE g (φ t) (θ t) 0)
      ((Real.cos (θ s) * φ') • eulerE g (φ s) (θ s) 1 -
        θ' • eulerE g (φ s) (θ s) 2) s := by
  have hu := hasDerivAt_eulerU g hφ
  refine ((hθ.cos.smul hu).sub (hθ.sin.smul_const (g 2))).congr_deriv ?_
  ext k
  simp [eulerE_one, eulerE_two]
  ring

private theorem hasDerivAt_eulerE_one (g : Fin 3 → Vec3) {φ : ℝ → ℝ} (θ : ℝ → ℝ) {φ' s : ℝ}
    (hφ : HasDerivAt φ φ' s) :
    HasDerivAt (fun t ↦ eulerE g (φ t) (θ t) 1)
      (-(Real.cos (θ s) * φ') • eulerE g (φ s) (θ s) 0 -
        (Real.sin (θ s) * φ') • eulerE g (φ s) (θ s) 2) s := by
  refine (((hφ.sin.neg).smul_const (g 0)).add (hφ.cos.smul_const (g 1))).congr_deriv ?_
  have hcs := Real.cos_sq_add_sin_sq (θ s)
  ext k
  simp only [eulerE_zero, eulerE_two, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination φ' * (Real.cos (φ s) * g 0 k + Real.sin (φ s) * g 1 k) * hcs

private theorem hasDerivAt_eulerE_two (g : Fin 3 → Vec3) {φ θ : ℝ → ℝ} {φ' θ' s : ℝ}
    (hφ : HasDerivAt φ φ' s) (hθ : HasDerivAt θ θ' s) :
    HasDerivAt (fun t ↦ eulerE g (φ t) (θ t) 2)
      (θ' • eulerE g (φ s) (θ s) 0 +
        (Real.sin (θ s) * φ') • eulerE g (φ s) (θ s) 1) s := by
  have hu := hasDerivAt_eulerU g hφ
  refine ((hθ.sin.smul hu).add (hθ.cos.smul_const (g 2))).congr_deriv ?_
  ext k; simp [eulerE_zero, eulerE_one]; ring

/-- Differentiability of `t ↦ eulerE g (φ t) (θ t) k` for differentiable `φ` and `θ`. -/
theorem differentiable_eulerE (g : Fin 3 → Vec3) {φ θ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hθ : Differentiable ℝ θ) (k : Fin 3) :
    Differentiable ℝ (fun t ↦ eulerE g (φ t) (θ t) k) := by
  intro s
  fin_cases k
  · exact (hasDerivAt_eulerE_zero g (hφ s).hasDerivAt (hθ s).hasDerivAt).differentiableAt
  · exact (hasDerivAt_eulerE_one g θ (hφ s).hasDerivAt).differentiableAt
  · exact (hasDerivAt_eulerE_two g (hφ s).hasDerivAt (hθ s).hasDerivAt).differentiableAt

/-- Differentiability of `t ↦ eulerFrame g (φ t) (θ t) (ψ t) k` for differentiable `(φ, θ, ψ)`. -/
theorem differentiable_eulerFrame (g : Fin 3 → Vec3) {φ θ ψ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (hθ : Differentiable ℝ θ) (hψ : Differentiable ℝ ψ) (k : Fin 3) :
    Differentiable ℝ (fun t ↦ eulerFrame g (φ t) (θ t) (ψ t) k) := by
  intro s
  have he0 := (differentiable_eulerE g hφ hθ 0 s).hasDerivAt
  have he1 := (differentiable_eulerE g hφ hθ 1 s).hasDerivAt
  have he2 := (differentiable_eulerE g hφ hθ 2 s).hasDerivAt
  have hψs := (hψ s).hasDerivAt
  fin_cases k
  · exact ((hψs.cos.smul he0).add (hψs.sin.smul he1)).differentiableAt
  · exact ((hψs.sin.neg.smul he0).add (hψs.cos.smul he1)).differentiableAt
  · exact he2.differentiableAt

/-- Canonical `RodConfiguration` of length `L > 0` constructed from a differentiable center line `r`
and differentiable Euler angles `(φ, θ, ψ)` relative to a right-handed orthonormal frame `g`. -/
noncomputable def eulerRodConfiguration (L : ℝ) (hL : 0 < L) (g : Fin 3 → Vec3)
    (hg : IsRightHandedOrthonormalFrame g) (r : ℝ → Vec3) (φ θ ψ : ℝ → ℝ)
    (hr : Differentiable ℝ r) (hφ : Differentiable ℝ φ)
    (hθ : Differentiable ℝ θ) (hψ : Differentiable ℝ ψ) : RodConfiguration where
  L := L
  hL := hL
  r := r
  d1 := fun s ↦ eulerFrame g (φ s) (θ s) (ψ s) 0
  d2 := fun s ↦ eulerFrame g (φ s) (θ s) (ψ s) 1
  differentiable_r := hr
  differentiable_d1 := differentiable_eulerFrame g hφ hθ hψ 0
  differentiable_d2 := differentiable_eulerFrame g hφ hθ hψ 1
  orthonormal_frame := by
    intro s _
    have hfr := isRightHandedOrthonormalFrame_eulerFrame hg (φ s) (θ s) (ψ s)
    have heq :
        ![eulerFrame g (φ s) (θ s) (ψ s) 0, eulerFrame g (φ s) (θ s) (ψ s) 1,
          cross3 (eulerFrame g (φ s) (θ s) (ψ s) 0) (eulerFrame g (φ s) (θ s) (ψ s) 1)] =
          eulerFrame g (φ s) (θ s) (ψ s) := by
      funext k; fin_cases k
      · rfl
      · rfl
      · exact hfr.cross3_zero_one
    rw [heq]; exact hfr

section EulerRodConfig

variable (L : ℝ) (hL : 0 < L) (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g)
  (r : ℝ → Vec3) (φ θ ψ : ℝ → ℝ) (hr : Differentiable ℝ r) (hφ : Differentiable ℝ φ)
  (hθ : Differentiable ℝ θ) (hψ : Differentiable ℝ ψ)

@[simp]
theorem eulerRodConfiguration_L :
    (eulerRodConfiguration L hL g hg r φ θ ψ hr hφ hθ hψ).L = L := by rfl

@[simp]
theorem eulerRodConfiguration_r :
    (eulerRodConfiguration L hL g hg r φ θ ψ hr hφ hθ hψ).r = r := by rfl

@[simp]
theorem eulerRodConfiguration_d1 (s : ℝ) :
    (eulerRodConfiguration L hL g hg r φ θ ψ hr hφ hθ hψ).d1 s =
      eulerFrame g (φ s) (θ s) (ψ s) 0 := by rfl

@[simp]
theorem eulerRodConfiguration_d2 (s : ℝ) :
    (eulerRodConfiguration L hL g hg r φ θ ψ hr hφ hθ hψ).d2 s =
      eulerFrame g (φ s) (θ s) (ψ s) 1 := by rfl

/-- Third director `d₃(s)` of `eulerRodConfiguration`. -/
theorem eulerRodConfiguration_d3 (s : ℝ) :
    (eulerRodConfiguration L hL g hg r φ θ ψ hr hφ hθ hψ).d3 s =
      eulerFrame g (φ s) (θ s) (ψ s) 2 := by
  rw [RodConfiguration.d3_apply, eulerRodConfiguration_d1, eulerRodConfiguration_d2]
  exact (isRightHandedOrthonormalFrame_eulerFrame hg (φ s) (θ s) (ψ s)).cross3_zero_one

@[simp]
theorem eulerRodConfiguration_frame (s : ℝ) :
    (eulerRodConfiguration L hL g hg r φ θ ψ hr hφ hθ hψ).frame s =
      eulerFrame g (φ s) (θ s) (ψ s) := by
  funext k; fin_cases k
  · simp only [Fin.zero_eta, RodConfiguration.frame_zero, eulerRodConfiguration_d1]
  · simp only [Fin.mk_one, RodConfiguration.frame_one, eulerRodConfiguration_d2]
  · simp only [Fin.reduceFinMk, RodConfiguration.frame_two, eulerRodConfiguration_d3]

end EulerRodConfig

/-- Differentiable Euler-angle parameterization `(φ, θ, ψ)` of the director frame `cfg.frame` on
`[0, cfg.L]` relative to a right-handed orthonormal ambient basis `g`. -/
def HasEulerParameterization (cfg : RodConfiguration) (g : Fin 3 → Vec3)
    (φ θ ψ : ℝ → ℝ) : Prop :=
  IsRightHandedOrthonormalFrame g ∧
    Differentiable ℝ φ ∧ Differentiable ℝ θ ∧ Differentiable ℝ ψ ∧
    ∀ s ∈ Set.Icc 0 cfg.L, cfg.frame s = eulerFrame g (φ s) (θ s) (ψ s)

@[simp]
theorem hasEulerParameterization_iff (cfg : RodConfiguration) (g : Fin 3 → Vec3)
    (φ θ ψ : ℝ → ℝ) :
    HasEulerParameterization cfg g φ θ ψ ↔
      IsRightHandedOrthonormalFrame g ∧
        Differentiable ℝ φ ∧ Differentiable ℝ θ ∧ Differentiable ℝ ψ ∧
        ∀ s ∈ Set.Icc 0 cfg.L, cfg.frame s = eulerFrame g (φ s) (θ s) (ψ s) := by rfl

namespace HasEulerParameterization

/-- Ambient right-handed orthonormality projection from `HasEulerParameterization`. -/
theorem hg {cfg : RodConfiguration} {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ}
    (h : HasEulerParameterization cfg g φ θ ψ) : IsRightHandedOrthonormalFrame g := h.1

/-- Differentiability of `φ` from `HasEulerParameterization`. -/
theorem differentiable_φ {cfg : RodConfiguration} {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ}
    (h : HasEulerParameterization cfg g φ θ ψ) : Differentiable ℝ φ := h.2.1

/-- Differentiability of `θ` from `HasEulerParameterization`. -/
theorem differentiable_θ {cfg : RodConfiguration} {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ}
    (h : HasEulerParameterization cfg g φ θ ψ) : Differentiable ℝ θ := h.2.2.1

/-- Differentiability of `ψ` from `HasEulerParameterization`. -/
theorem differentiable_ψ {cfg : RodConfiguration} {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ}
    (h : HasEulerParameterization cfg g φ θ ψ) : Differentiable ℝ ψ := h.2.2.2.1

/-- Agreement of `cfg.frame s` with `eulerFrame g (φ s) (θ s) (ψ s)` on `[0, cfg.L]`. -/
theorem frame_eq {cfg : RodConfiguration} {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ}
    (h : HasEulerParameterization cfg g φ θ ψ) {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    cfg.frame s = eulerFrame g (φ s) (θ s) (ψ s) := h.2.2.2.2 s hs

/-- Proper rotation of `span {g 0, g 1}` by `φ 0` yields an Euler parameterization with initial
azimuthal angle `(fun s ↦ φ s - φ 0) 0 = 0` and unchanged vertical axis `g 2`. -/
theorem rotate_phi_zero_eq_zero {cfg : RodConfiguration} {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ}
    (h : HasEulerParameterization cfg g φ θ ψ) :
    HasEulerParameterization cfg (rotateTransverseBasis g (φ 0)) (fun s ↦ φ s - φ 0) θ ψ ∧
      (fun s ↦ φ s - φ 0) 0 = 0 ∧ rotateTransverseBasis g (φ 0) 2 = g 2 := by
  refine ⟨⟨isRightHandedOrthonormalFrame_rotateTransverseBasis h.hg (φ 0),
    h.differentiable_φ.sub_const (φ 0), h.differentiable_θ, h.differentiable_ψ, ?_⟩,
    sub_self (φ 0), rfl⟩
  intro s hs
  rw [eulerFrame_rotateTransverseBasis, h.frame_eq hs]

end HasEulerParameterization

/-- Every `eulerRodConfiguration` satisfies `HasEulerParameterization` with its defining angles. -/
theorem eulerRodConfiguration_hasEulerParameterization (L : ℝ) (hL : 0 < L)
    (g : Fin 3 → Vec3) (hg : IsRightHandedOrthonormalFrame g) (r : ℝ → Vec3)
    (φ θ ψ : ℝ → ℝ) (hr : Differentiable ℝ r) (hφ : Differentiable ℝ φ)
    (hθ : Differentiable ℝ θ) (hψ : Differentiable ℝ ψ) :
    HasEulerParameterization (eulerRodConfiguration L hL g hg r φ θ ψ hr hφ hθ hψ) g φ θ ψ :=
  ⟨hg, hφ, hθ, hψ, fun s _ ↦ eulerRodConfiguration_frame L hL g hg r φ θ ψ hr hφ hθ hψ s⟩

/-! ## Constant End-Thrust Force and Components in `{d_k}` and `{e_k}` -/

/-- Under zero external body force on `[0, cfg.L]` and prescribed end thrust `eq.n cfg.L = N • g 2`,
the contact force is constant and equal to `N • g 2` throughout `[0, cfg.L]`. -/
theorem eq_n_of_end_thrust {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) {g : Fin 3 → Vec3} {N : ℝ}
    (hnL : eq.n cfg.L = N • g 2) {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    eq.n s = N • g 2 := by
  have hL_mem : cfg.L ∈ Set.Icc 0 cfg.L := ⟨le_of_lt cfg.hL, le_rfl⟩
  have hsub := eq.resultant_force_eq_zero hf hs hL_mem
  rw [← sub_eq_zero.mp hsub, hnL]

/-- Components `M_k(s) = ⟪m(s), e_k(s)⟫` of the contact couple in the Euler basis `eulerE`. -/
noncomputable def eulerCoupleM {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    (g : Fin 3 → Vec3) (φ θ : ℝ → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  fun k ↦ ⟪eq.m s, eulerE g (φ s) (θ s) k⟫

/-- Definitional formula for `eulerCoupleM`. -/
theorem eulerCoupleM_def {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    (g : Fin 3 → Vec3) (φ θ : ℝ → ℝ) (s : ℝ) :
    eulerCoupleM eq g φ θ s = fun k ↦ ⟪eq.m s, eulerE g (φ s) (θ s) k⟫ := by rfl

@[simp]
theorem eulerCoupleM_apply {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    (g : Fin 3 → Vec3) (φ θ : ℝ → ℝ) (s : ℝ) (k : Fin 3) :
    eulerCoupleM eq g φ θ s k = ⟪eq.m s, eulerE g (φ s) (θ s) k⟫ := by rfl

/-- Components `N_k(s) = ⟪n(s), e_k(s)⟫` of the contact force in the Euler basis `eulerE`. -/
noncomputable def eulerForceN {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    (g : Fin 3 → Vec3) (φ θ : ℝ → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  fun k ↦ ⟪eq.n s, eulerE g (φ s) (θ s) k⟫

/-- Definitional formula for `eulerForceN`. -/
theorem eulerForceN_def {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    (g : Fin 3 → Vec3) (φ θ : ℝ → ℝ) (s : ℝ) :
    eulerForceN eq g φ θ s = fun k ↦ ⟪eq.n s, eulerE g (φ s) (θ s) k⟫ := by rfl

@[simp]
theorem eulerForceN_apply {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    (g : Fin 3 → Vec3) (φ θ : ℝ → ℝ) (s : ℝ) (k : Fin 3) :
    eulerForceN eq g φ θ s k = ⟪eq.n s, eulerE g (φ s) (θ s) k⟫ := by rfl

/-- Expansion of `eq.m s` in the intermediate basis `eulerE g (φ s) (θ s)`. -/
theorem m_eq_sum_eulerCoupleM {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {g : Fin 3 → Vec3} (hg : IsRightHandedOrthonormalFrame g) (φ θ : ℝ → ℝ) (s : ℝ) :
    eq.m s = ∑ k : Fin 3, eulerCoupleM eq g φ θ s k • eulerE g (φ s) (θ s) k :=
  (isRightHandedOrthonormalFrame_eulerE hg (φ s) (θ s)).eq_sum_inner_smul (eq.m s)

/-- Expansion of `eq.n s` in the intermediate basis `eulerE g (φ s) (θ s)`. -/
theorem n_eq_sum_eulerForceN {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {g : Fin 3 → Vec3} (hg : IsRightHandedOrthonormalFrame g) (φ θ : ℝ → ℝ) (s : ℝ) :
    eq.n s = ∑ k : Fin 3, eulerForceN eq g φ θ s k • eulerE g (φ s) (θ s) k :=
  (isRightHandedOrthonormalFrame_eulerE hg (φ s) (θ s)).eq_sum_inner_smul (eq.n s)

/-- Director-frame expansion of `n(s) = N • g 2`. -/
theorem n_eq_euler_directors {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {N s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) (hn : eq.n s = N • g 2) :
    eq.n s =
      (-N * Real.sin (θ s) * Real.cos (ψ s)) • cfg.d1 s +
        (N * Real.sin (θ s) * Real.sin (ψ s)) • cfg.d2 s +
        (N * Real.cos (θ s)) • cfg.d3 s := by
  have hd1 : cfg.d1 s = eulerFrame g (φ s) (θ s) (ψ s) 0 := by
    rw [← cfg.frame_zero s, hparam.frame_eq hs]
  have hd2 : cfg.d2 s = eulerFrame g (φ s) (θ s) (ψ s) 1 := by
    rw [← cfg.frame_one s, hparam.frame_eq hs]
  have hd3 : cfg.d3 s = eulerFrame g (φ s) (θ s) (ψ s) 2 := by
    rw [← cfg.frame_two s, hparam.frame_eq hs]
  rw [hn, g2_eq_eulerFrame g (φ s) (θ s) (ψ s), hd1, hd2, hd3]
  ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Director-frame force components `(n₁, n₂, n₃)` when `n(s) = N • g 2`. -/
theorem forceComp_of_eq_smul_g2 {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {N s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) (hn : eq.n s = N • g 2) :
    eq.forceComp s =
      ![-N * Real.sin (θ s) * Real.cos (ψ s),
        N * Real.sin (θ s) * Real.sin (ψ s),
        N * Real.cos (θ s)] := by
  have hfr := cfg.frame_isRightHandedOrthonormal hs
  have hexp := n_eq_euler_directors eq hparam hs hn
  have h_in : ∀ k : Fin 3,
      eq.forceComp s k =
        (-N * Real.sin (θ s) * Real.cos (ψ s)) * ⟪cfg.frame s 0, cfg.frame s k⟫ +
          (N * Real.sin (θ s) * Real.sin (ψ s)) * ⟪cfg.frame s 1, cfg.frame s k⟫ +
          (N * Real.cos (θ s)) * ⟪cfg.frame s 2, cfg.frame s k⟫ := by
    intro k
    rw [eq.forceComp_apply, hexp, ← cfg.frame_zero s, ← cfg.frame_one s, ← cfg.frame_two s,
      inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
  funext k
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, h_in, hfr.inner_eq_ite, Fin.isValue,
      ↓reduceIte] <;>
    simp

/-- Relation `M₁ = m₁ cos ψ - m₂ sin ψ` between couple components in `{e_k}` and `{d_k}`. -/
theorem eulerCoupleM_zero_eq {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    eulerCoupleM eq g φ θ s 0 =
      eq.coupleComp s 0 * Real.cos (ψ s) - eq.coupleComp s 1 * Real.sin (ψ s) := by
  rw [eulerCoupleM_apply, eulerE_zero_eq_eulerFrame g (φ s) (θ s) (ψ s), ← hparam.frame_eq hs,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, ← eq.coupleComp_apply,
    ← eq.coupleComp_apply]
  ring

/-- Relation `M₂ = m₁ sin ψ + m₂ cos ψ` between couple components in `{e_k}` and `{d_k}`. -/
theorem eulerCoupleM_one_eq {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    eulerCoupleM eq g φ θ s 1 =
      eq.coupleComp s 0 * Real.sin (ψ s) + eq.coupleComp s 1 * Real.cos (ψ s) := by
  rw [eulerCoupleM_apply, eulerE_one_eq_eulerFrame g (φ s) (θ s) (ψ s), ← hparam.frame_eq hs,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, ← eq.coupleComp_apply,
    ← eq.coupleComp_apply]
  ring

/-- Relation `M₃ = m₃` between twisting couple components in `{e_k}` and `{d_k}`. -/
theorem eulerCoupleM_two_eq {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    eulerCoupleM eq g φ θ s 2 = eq.coupleComp s 2 := by
  rw [eulerCoupleM_apply, ← eulerFrame_two g (φ s) (θ s) (ψ s), ← hparam.frame_eq hs,
    eq.coupleComp_apply]

/-- Inverse formula `m₁ = M₁ cos ψ + M₂ sin ψ` expressing `coupleComp` in terms of
`eulerCoupleM`. -/
theorem coupleComp_zero_eq_eulerCoupleM {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    eq.coupleComp s 0 =
      eulerCoupleM eq g φ θ s 0 * Real.cos (ψ s) + eulerCoupleM eq g φ θ s 1 * Real.sin (ψ s) := by
  rw [eq.coupleComp_apply, hparam.frame_eq hs, eulerFrame_zero, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, ← eulerCoupleM_apply, ← eulerCoupleM_apply]
  ring

/-- Inverse formula `m₂ = -M₁ sin ψ + M₂ cos ψ` expressing `coupleComp` in terms of
`eulerCoupleM`. -/
theorem coupleComp_one_eq_eulerCoupleM {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    eq.coupleComp s 1 =
      -eulerCoupleM eq g φ θ s 0 * Real.sin (ψ s) + eulerCoupleM eq g φ θ s 1 * Real.cos (ψ s) := by
  rw [eq.coupleComp_apply, hparam.frame_eq hs, eulerFrame_one, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, ← eulerCoupleM_apply, ← eulerCoupleM_apply]
  ring

/-- Inverse formula `m₃ = M₃` expressing `coupleComp` in terms of `eulerCoupleM`. -/
theorem coupleComp_two_eq_eulerCoupleM {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    eq.coupleComp s 2 = eulerCoupleM eq g φ θ s 2 :=
  (eulerCoupleM_two_eq eq hparam hs).symm

/-- Relation `N₁ = n₁ cos ψ - n₂ sin ψ` between force components in `{e_k}` and `{d_k}`. -/
theorem eulerForceN_zero_eq {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    eulerForceN eq g φ θ s 0 =
      eq.forceComp s 0 * Real.cos (ψ s) - eq.forceComp s 1 * Real.sin (ψ s) := by
  rw [eulerForceN_apply, eulerE_zero_eq_eulerFrame g (φ s) (θ s) (ψ s), ← hparam.frame_eq hs,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, ← eq.forceComp_apply,
    ← eq.forceComp_apply]
  ring

/-- Relation `N₂ = n₁ sin ψ + n₂ cos ψ` between force components in `{e_k}` and `{d_k}`. -/
theorem eulerForceN_one_eq {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    eulerForceN eq g φ θ s 1 =
      eq.forceComp s 0 * Real.sin (ψ s) + eq.forceComp s 1 * Real.cos (ψ s) := by
  rw [eulerForceN_apply, eulerE_one_eq_eulerFrame g (φ s) (θ s) (ψ s), ← hparam.frame_eq hs,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, ← eq.forceComp_apply,
    ← eq.forceComp_apply]
  ring

/-- Relation `N₃ = n₃` between tension components in `{e_k}` and `{d_k}`. -/
theorem eulerForceN_two_eq {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    eulerForceN eq g φ θ s 2 = eq.forceComp s 2 := by
  rw [eulerForceN_apply, ← eulerFrame_two g (φ s) (θ s) (ψ s), ← hparam.frame_eq hs,
    eq.forceComp_apply]

/-- First Euler force component `N₁ = -N sin θ` when `n(s) = N • g 2`. -/
theorem eulerForceN_zero_of_eq_smul_g2 {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {g : Fin 3 → Vec3} (hg : IsRightHandedOrthonormalFrame g) (φ θ : ℝ → ℝ)
    {N s : ℝ} (hn : eq.n s = N • g 2) :
    eulerForceN eq g φ θ s 0 = -N * Real.sin (θ s) := by
  have he := isRightHandedOrthonormalFrame_eulerE hg (φ s) (θ s)
  rw [eulerForceN_apply, hn, g2_eq_eulerE g (φ s) (θ s), smul_add, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    he.inner_self 0, he.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0)]
  ring

/-- Second Euler force component `N₂ = 0` when `n(s) = N • g 2`. -/
theorem eulerForceN_one_of_eq_smul_g2 {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {g : Fin 3 → Vec3} (hg : IsRightHandedOrthonormalFrame g) (φ θ : ℝ → ℝ)
    {N s : ℝ} (hn : eq.n s = N • g 2) :
    eulerForceN eq g φ θ s 1 = 0 := by
  have he := isRightHandedOrthonormalFrame_eulerE hg (φ s) (θ s)
  rw [eulerForceN_apply, hn, g2_eq_eulerE g (φ s) (θ s), smul_add, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    he.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1), he.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)]
  ring

/-- Third Euler force component `N₃ = N cos θ` when `n(s) = N • g 2`. -/
theorem eulerForceN_two_of_eq_smul_g2 {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {g : Fin 3 → Vec3} (hg : IsRightHandedOrthonormalFrame g) (φ θ : ℝ → ℝ)
    {N s : ℝ} (hn : eq.n s = N • g 2) :
    eulerForceN eq g φ θ s 2 = N * Real.cos (θ s) := by
  have he := isRightHandedOrthonormalFrame_eulerE hg (φ s) (θ s)
  rw [eulerForceN_apply, hn, g2_eq_eulerE g (φ s) (θ s), smul_add, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    he.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2), he.inner_self 2]
  ring

/-- Full vector formula `eulerForceN = ![-N sin θ, 0, N cos θ]` when `n(s) = N • g 2`. -/
theorem eulerForceN_of_eq_smul_g2 {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    {g : Fin 3 → Vec3} (hg : IsRightHandedOrthonormalFrame g) (φ θ : ℝ → ℝ)
    {N s : ℝ} (hn : eq.n s = N • g 2) :
    eulerForceN eq g φ θ s = ![-N * Real.sin (θ s), 0, N * Real.cos (θ s)] := by
  funext k; fin_cases k
  · exact eulerForceN_zero_of_eq_smul_g2 eq hg φ θ hn
  · exact eulerForceN_one_of_eq_smul_g2 eq hg φ θ hn
  · exact eulerForceN_two_of_eq_smul_g2 eq hg φ θ hn

/-- Rotational invariance of the stress quadratic form `Q*` between `{d_k}` and `{e_k}`
components. -/
theorem stressQuadForm_euler_eq (P : RodMaterialConstants) {cfg : RodConfiguration}
    (eq : RodEquilibrium cfg) {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ}
    (hparam : HasEulerParameterization cfg g φ θ ψ) {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    stressQuadForm P (eq.coupleComp s) (eq.forceComp s) =
      stressQuadForm P (eulerCoupleM eq g φ θ s) (eulerForceN eq g φ θ s) := by
  have hm_sq :
      eq.coupleComp s 0 ^ 2 + eq.coupleComp s 1 ^ 2 =
        eulerCoupleM eq g φ θ s 0 ^ 2 + eulerCoupleM eq g φ θ s 1 ^ 2 := by
    rw [eulerCoupleM_zero_eq eq hparam hs, eulerCoupleM_one_eq eq hparam hs]
    linear_combination (eq.coupleComp s 0 ^ 2 + eq.coupleComp s 1 ^ 2) *
      (Real.cos_sq_add_sin_sq (ψ s)).symm
  have hn_sq :
      eq.forceComp s 0 ^ 2 + eq.forceComp s 1 ^ 2 =
        eulerForceN eq g φ θ s 0 ^ 2 + eulerForceN eq g φ θ s 1 ^ 2 := by
    rw [eulerForceN_zero_eq eq hparam hs, eulerForceN_one_eq eq hparam hs]
    linear_combination (eq.forceComp s 0 ^ 2 + eq.forceComp s 1 ^ 2) *
      (Real.cos_sq_add_sin_sq (ψ s)).symm
  rw [stressQuadForm_def, stressQuadForm_def, hm_sq, hn_sq,
    eulerCoupleM_two_eq eq hparam hs, eulerForceN_two_eq eq hparam hs]

/-- Rotational invariance of `complianceFactor` between `{d_k}` and `{e_k}` components. -/
theorem complianceFactor_euler_eq (P : RodMaterialConstants) {cfg : RodConfiguration}
    (eq : RodEquilibrium cfg) {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ}
    (hparam : HasEulerParameterization cfg g φ θ ψ) {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    complianceFactor P (eq.coupleComp s) (eq.forceComp s) =
      complianceFactor P (eulerCoupleM eq g φ θ s) (eulerForceN eq g φ θ s) := by
  rw [complianceFactor_def, complianceFactor_def, stressQuadForm_euler_eq P eq hparam hs]

/-! ## Strain-Euler Angle Formulas -/

private theorem deriv_eq_of_eqOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b s : ℝ} (hab : a < b) (hs : s ∈ Set.Icc a b) {f₁ f₂ : ℝ → E}
    (hf₁ : DifferentiableAt ℝ f₁ s) (hf₂ : DifferentiableAt ℝ f₂ s)
    (heq : Set.EqOn f₁ f₂ (Set.Icc a b)) :
    deriv f₁ s = deriv f₂ s := by
  have huniq := uniqueDiffOn_Icc hab s hs
  have h1 : derivWithin f₁ (Set.Icc a b) s = deriv f₁ s :=
    hf₁.hasDerivAt.hasDerivWithinAt.derivWithin huniq
  have h2 : derivWithin f₂ (Set.Icc a b) s = deriv f₂ s :=
    hf₂.hasDerivAt.hasDerivWithinAt.derivWithin huniq
  rw [← h1, ← h2, derivWithin_congr heq (heq hs)]

/-- Explicit Darboux vector formula in the Euler basis `eulerE` on `[0, cfg.L]`. -/
theorem darbouxVec_eq_eulerE {cfg : RodConfiguration} {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ}
    (hparam : HasEulerParameterization cfg g φ θ ψ) {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    cfg.darbouxVec s =
      (-Real.sin (θ s) * deriv φ s) • eulerE g (φ s) (θ s) 0 +
        deriv θ s • eulerE g (φ s) (θ s) 1 +
        (deriv ψ s + Real.cos (θ s) * deriv φ s) • eulerE g (φ s) (θ s) 2 := by
  let e := eulerE g (φ s) (θ s)
  have he : IsRightHandedOrthonormalFrame e :=
    isRightHandedOrthonormalFrame_eulerE hparam.hg (φ s) (θ s)
  let u_cand : Vec3 :=
    (-Real.sin (θ s) * deriv φ s) • e 0 + deriv θ s • e 1 +
      (deriv ψ s + Real.cos (θ s) * deriv φ s) • e 2
  have hφs := (hparam.differentiable_φ s).hasDerivAt
  have hθs := (hparam.differentiable_θ s).hasDerivAt
  have hψs := (hparam.differentiable_ψ s).hasDerivAt
  have he0_at := hasDerivAt_eulerE_zero g hφs hθs
  have he1_at := hasDerivAt_eulerE_one g θ hφs
  have he2_at := hasDerivAt_eulerE_two g hφs hθs
  have hcross_e0 :
      cross3 u_cand (e 0) =
        (deriv ψ s + Real.cos (θ s) * deriv φ s) • e 1 - deriv θ s • e 2 := by
    simp only [u_cand, cross3_add_left, cross3_smul_left, cross3_self, smul_zero, zero_add]
    rw [cross3_anticomm (e 1) (e 0), he.cross3_zero_one, he.cross3_two_zero]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hcross_e1 :
      cross3 u_cand (e 1) =
        -(deriv ψ s + Real.cos (θ s) * deriv φ s) • e 0 -
          (Real.sin (θ s) * deriv φ s) • e 2 := by
    simp only [u_cand, cross3_add_left, cross3_smul_left, cross3_self, smul_zero, add_zero]
    rw [he.cross3_zero_one, cross3_anticomm (e 2) (e 1), he.cross3_one_two]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hcross_e2 :
      cross3 u_cand (e 2) =
        deriv θ s • e 0 + (Real.sin (θ s) * deriv φ s) • e 1 := by
    simp only [u_cand, cross3_add_left, cross3_smul_left, cross3_self, smul_zero, add_zero]
    rw [cross3_anticomm (e 0) (e 2), he.cross3_two_zero, he.cross3_one_two]
    ext i; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  symm
  refine cfg.eq_darbouxVec_of_deriv_frame_eq_cross3 hs fun k ↦ ?_
  have hderiv_eq :
      deriv (fun t ↦ cfg.frame t k) s =
        deriv (fun t ↦ eulerFrame g (φ t) (θ t) (ψ t) k) s :=
    deriv_eq_of_eqOn_Icc cfg.hL hs (cfg.differentiable_frame k s)
      (differentiable_eulerFrame g hparam.differentiable_φ hparam.differentiable_θ
        hparam.differentiable_ψ k s)
      (fun t ht ↦ congr_fun (hparam.frame_eq ht) k)
  rw [hderiv_eq, hparam.frame_eq hs]
  fin_cases k
  · have hd0 : HasDerivAt (fun t ↦ eulerFrame g (φ t) (θ t) (ψ t) 0)
        (Real.cos (ψ s) • ((Real.cos (θ s) * deriv φ s) • e 1 - deriv θ s • e 2) +
          (-Real.sin (ψ s) * deriv ψ s) • e 0 +
          (Real.sin (ψ s) • (-(Real.cos (θ s) * deriv φ s) • e 0 -
            (Real.sin (θ s) * deriv φ s) • e 2) +
          (Real.cos (ψ s) * deriv ψ s) • e 1)) s :=
      ((hψs.cos.smul he0_at).add (hψs.sin.smul he1_at)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    change deriv (fun t ↦ eulerFrame g (φ t) (θ t) (ψ t) 0) s =
      cross3 u_cand (eulerFrame g (φ s) (θ s) (ψ s) 0)
    rw [hd0.deriv, eulerFrame_zero, cross3_add_right, cross3_smul_right, cross3_smul_right,
      hcross_e0, hcross_e1]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · have hd1 : HasDerivAt (fun t ↦ eulerFrame g (φ t) (θ t) (ψ t) 1)
        ((-Real.sin (ψ s)) • ((Real.cos (θ s) * deriv φ s) • e 1 - deriv θ s • e 2) +
          (-(Real.cos (ψ s) * deriv ψ s)) • e 0 +
          (Real.cos (ψ s) • (-(Real.cos (θ s) * deriv φ s) • e 0 -
            (Real.sin (θ s) * deriv φ s) • e 2) +
          (-Real.sin (ψ s) * deriv ψ s) • e 1)) s :=
      ((hψs.sin.neg.smul he0_at).add (hψs.cos.smul he1_at)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    change deriv (fun t ↦ eulerFrame g (φ t) (θ t) (ψ t) 1) s =
      cross3 u_cand (eulerFrame g (φ s) (θ s) (ψ s) 1)
    rw [hd1.deriv, eulerFrame_one, cross3_add_right, cross3_smul_right, cross3_smul_right,
      hcross_e0, hcross_e1]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · change deriv (fun t ↦ eulerE g (φ t) (θ t) 2) s = cross3 u_cand (e 2)
    rw [he2_at.deriv, hcross_e2]

/-- First flexural strain formula `u₁ = θ' sin ψ - φ' sin θ cos ψ` in Euler angles. -/
theorem strainU_zero_euler {cfg : RodConfiguration} {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ}
    (hparam : HasEulerParameterization cfg g φ θ ψ) {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    cfg.strainU s 0 =
      deriv θ s * Real.sin (ψ s) - deriv φ s * Real.sin (θ s) * Real.cos (ψ s) := by
  have he := isRightHandedOrthonormalFrame_eulerE hparam.hg (φ s) (θ s)
  rw [cfg.strainU_apply, darbouxVec_eq_eulerE hparam hs, hparam.frame_eq hs, eulerFrame_zero]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    he.inner_self 0, he.inner_self 1, he.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1),
    he.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0),
    he.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0),
    he.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)]
  ring

/-- Second flexural strain formula `u₂ = θ' cos ψ + φ' sin θ sin ψ` in Euler angles. -/
theorem strainU_one_euler {cfg : RodConfiguration} {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ}
    (hparam : HasEulerParameterization cfg g φ θ ψ) {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    cfg.strainU s 1 =
      deriv θ s * Real.cos (ψ s) + deriv φ s * Real.sin (θ s) * Real.sin (ψ s) := by
  have he := isRightHandedOrthonormalFrame_eulerE hparam.hg (φ s) (θ s)
  rw [cfg.strainU_apply, darbouxVec_eq_eulerE hparam hs, hparam.frame_eq hs, eulerFrame_one]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, he.inner_self 0, he.inner_self 1,
    he.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1),
    he.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0),
    he.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0),
    he.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)]
  ring

/-- Torsional strain formula `u₃ = ψ' + φ' cos θ` in Euler angles. -/
theorem strainU_two_euler {cfg : RodConfiguration} {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ}
    (hparam : HasEulerParameterization cfg g φ θ ψ) {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    cfg.strainU s 2 = deriv ψ s + deriv φ s * Real.cos (θ s) := by
  have he := isRightHandedOrthonormalFrame_eulerE hparam.hg (φ s) (θ s)
  rw [cfg.strainU_apply, darbouxVec_eq_eulerE hparam hs, hparam.frame_eq hs, eulerFrame_two]
  simp only [inner_add_left, real_inner_smul_left, he.inner_self 2,
    he.inner_eq_zero (by decide : (0 : Fin 3) ≠ 2),
    he.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2)]
  ring

/-! ## Bending/Shear Compliances and the Reduced Six-Equation ODE System -/

/-- Bending compliance scalar `u = complianceFactor P m n * (1 / α ^ 2)` satisfying
`u_μ = u * m_μ` for `μ = 0, 1`. -/
noncomputable def bendingComplianceU (P : RodMaterialConstants) (m n : Fin 3 → ℝ) : ℝ :=
  complianceFactor P m n * (1 / P.α ^ 2)

/-- Definitional formula for `bendingComplianceU`. -/
theorem bendingComplianceU_def (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    bendingComplianceU P m n = complianceFactor P m n * (1 / P.α ^ 2) := by rfl

/-- Positivity of `bendingComplianceU`. -/
theorem bendingComplianceU_pos (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    0 < bendingComplianceU P m n :=
  mul_pos (complianceFactor_pos P m n) (one_div_pos.mpr (sq_pos_of_pos P.hα))

/-- When `P.γ = 1`, `bendingComplianceU` matches `(1 + Q*(m, n) ^ (p / 2)) ^ (-1 / p) / α ^ 2`. -/
theorem bendingComplianceU_of_gamma_eq_one (P : RodMaterialConstants) (hγ1 : P.γ = 1)
    (m n : Fin 3 → ℝ) :
    bendingComplianceU P m n =
      (1 + (stressQuadForm P m n) ^ (P.p / 2)) ^ (-(1 / P.p)) * (1 / P.α ^ 2) := by
  rw [bendingComplianceU_def, complianceFactor_def, hγ1, one_rpow]

/-- Shear compliance scalar `v = complianceFactor P m n * (1 / ζ ^ 2)` satisfying
`v_μ = v * n_μ` for `μ = 0, 1`. -/
noncomputable def shearComplianceV (P : RodMaterialConstants) (m n : Fin 3 → ℝ) : ℝ :=
  complianceFactor P m n * (1 / P.ζ ^ 2)

/-- Definitional formula for `shearComplianceV`. -/
theorem shearComplianceV_def (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    shearComplianceV P m n = complianceFactor P m n * (1 / P.ζ ^ 2) := by rfl

/-- Positivity of `shearComplianceV`. -/
theorem shearComplianceV_pos (P : RodMaterialConstants) (m n : Fin 3 → ℝ) :
    0 < shearComplianceV P m n :=
  mul_pos (complianceFactor_pos P m n) (one_div_pos.mpr (sq_pos_of_pos P.hζ))

/-- When `P.γ = 1`, `shearComplianceV` matches `(1 + Q*(m, n) ^ (p / 2)) ^ (-1 / p) / ζ ^ 2`. -/
theorem shearComplianceV_of_gamma_eq_one (P : RodMaterialConstants) (hγ1 : P.γ = 1)
    (m n : Fin 3 → ℝ) :
    shearComplianceV P m n =
      (1 + (stressQuadForm P m n) ^ (P.p / 2)) ^ (-(1 / P.p)) * (1 / P.ζ ^ 2) := by
  rw [shearComplianceV_def, complianceFactor_def, hγ1, one_rpow]

/-- Rotational invariance of `bendingComplianceU` between `{d_k}` and `{e_k}` components. -/
theorem bendingComplianceU_euler_eq (P : RodMaterialConstants) {cfg : RodConfiguration}
    (eq : RodEquilibrium cfg) {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ}
    (hparam : HasEulerParameterization cfg g φ θ ψ) {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    bendingComplianceU P (eq.coupleComp s) (eq.forceComp s) =
      bendingComplianceU P (eulerCoupleM eq g φ θ s) (eulerForceN eq g φ θ s) := by
  rw [bendingComplianceU_def, bendingComplianceU_def, complianceFactor_euler_eq P eq hparam hs]

/-- Rotational invariance of `shearComplianceV` between `{d_k}` and `{e_k}` components. -/
theorem shearComplianceV_euler_eq (P : RodMaterialConstants) {cfg : RodConfiguration}
    (eq : RodEquilibrium cfg) {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ}
    (hparam : HasEulerParameterization cfg g φ θ ψ) {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    shearComplianceV P (eq.coupleComp s) (eq.forceComp s) =
      shearComplianceV P (eulerCoupleM eq g φ θ s) (eulerForceN eq g φ θ s) := by
  rw [shearComplianceV_def, shearComplianceV_def, complianceFactor_euler_eq P eq hparam hs]

/-- Reduced azimuthal angle ODE `sin θ * φ' = -u * M₁`. -/
theorem sin_theta_mul_deriv_phi_eq {P : RodMaterialConstants} {cfg : RodConfiguration}
    {eq : RodEquilibrium cfg} (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    Real.sin (θ s) * deriv φ s =
      -bendingComplianceU P (eq.coupleComp s) (eq.forceComp s) * eulerCoupleM eq g φ θ s 0 := by
  rcases (isStrainLimitedEquilibrium_iff P cfg eq).mp hconst s hs with ⟨hu, _⟩
  have hu0 : cfg.strainU s 0 =
      bendingComplianceU P (eq.coupleComp s) (eq.forceComp s) * eq.coupleComp s 0 := by
    simpa [bendingComplianceU_def] using congr_fun hu 0
  have hu1 : cfg.strainU s 1 =
      bendingComplianceU P (eq.coupleComp s) (eq.forceComp s) * eq.coupleComp s 1 := by
    simpa [bendingComplianceU_def] using congr_fun hu 1
  have h0 := (strainU_zero_euler hparam hs).symm.trans hu0
  have h1 := (strainU_one_euler hparam hs).symm.trans hu1
  have hM0 := eulerCoupleM_zero_eq eq hparam hs
  linear_combination
    -Real.cos (ψ s) * h0 + Real.sin (ψ s) * h1 +
      deriv φ s * Real.sin (θ s) * (Real.cos_sq_add_sin_sq (ψ s)).symm +
      bendingComplianceU P (eq.coupleComp s) (eq.forceComp s) * hM0

/-- Repaired polar angle ODE `θ' = u * M₂` (correcting the printed minus sign). -/
theorem deriv_theta_eq {P : RodMaterialConstants} {cfg : RodConfiguration}
    {eq : RodEquilibrium cfg} (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    deriv θ s =
      bendingComplianceU P (eq.coupleComp s) (eq.forceComp s) * eulerCoupleM eq g φ θ s 1 := by
  rcases (isStrainLimitedEquilibrium_iff P cfg eq).mp hconst s hs with ⟨hu, _⟩
  have hu0 : cfg.strainU s 0 =
      bendingComplianceU P (eq.coupleComp s) (eq.forceComp s) * eq.coupleComp s 0 := by
    simpa [bendingComplianceU_def] using congr_fun hu 0
  have hu1 : cfg.strainU s 1 =
      bendingComplianceU P (eq.coupleComp s) (eq.forceComp s) * eq.coupleComp s 1 := by
    simpa [bendingComplianceU_def] using congr_fun hu 1
  have h0 := (strainU_zero_euler hparam hs).symm.trans hu0
  have h1 := (strainU_one_euler hparam hs).symm.trans hu1
  have hM1 := eulerCoupleM_one_eq eq hparam hs
  linear_combination
    Real.sin (ψ s) * h0 + Real.cos (ψ s) * h1 +
      deriv θ s * (Real.cos_sq_add_sin_sq (ψ s)).symm -
      bendingComplianceU P (eq.coupleComp s) (eq.forceComp s) * hM1

/-- Reduced twist-angle ODE `ψ' + cos θ * φ' = u₃`. -/
theorem deriv_psi_add_cos_theta_mul_deriv_phi_eq {cfg : RodConfiguration}
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    deriv ψ s + Real.cos (θ s) * deriv φ s = cfg.strainU s 2 := by
  rw [strainU_two_euler hparam hs, mul_comm (deriv φ s) (Real.cos (θ s))]

/-- Expansion of the center-line tangent `r'(s)` in the Euler basis `eulerE` when `n(s) = N • g 2`
for a strain-limited equilibrium. -/
theorem deriv_r_eq_eulerE_of_eq_smul_g2 {P : RodMaterialConstants} {cfg : RodConfiguration}
    {eq : RodEquilibrium cfg} (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    {N s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) (hn : eq.n s = N • g 2) :
    deriv cfg.r s =
      (-shearComplianceV P (eq.coupleComp s) (eq.forceComp s) * N * Real.sin (θ s)) •
          eulerE g (φ s) (θ s) 0 +
        cfg.strainV s 2 • eulerE g (φ s) (θ s) 2 := by
  rcases (isStrainLimitedEquilibrium_iff P cfg eq).mp hconst s hs with ⟨_, hv⟩
  have hv0 : cfg.strainV s 0 =
      shearComplianceV P (eq.coupleComp s) (eq.forceComp s) * eq.forceComp s 0 := by
    simpa [shearComplianceV_def] using congr_fun hv 0
  have hv1 : cfg.strainV s 1 =
      shearComplianceV P (eq.coupleComp s) (eq.forceComp s) * eq.forceComp s 1 := by
    simpa [shearComplianceV_def] using congr_fun hv 1
  have hfc := forceComp_of_eq_smul_g2 eq hparam hs hn
  have hfc0 : eq.forceComp s 0 = -N * Real.sin (θ s) * Real.cos (ψ s) := by
    simpa using congr_fun hfc 0
  have hfc1 : eq.forceComp s 1 = N * Real.sin (θ s) * Real.sin (ψ s) := by
    simpa using congr_fun hfc 1
  rw [cfg.deriv_r_eq_sum_strainV hs, Fin.sum_univ_three, hparam.frame_eq hs,
    eulerFrame_zero, eulerFrame_one, eulerFrame_two, hv0, hv1, hfc0, hfc1]
  ext k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination
    (-shearComplianceV P (eq.coupleComp s) (eq.forceComp s) * N * Real.sin (θ s) *
      eulerE g (φ s) (θ s) 0 k) * (Real.cos_sq_add_sin_sq (ψ s))

private theorem hasDerivAt_inner_vec3_local {u v : ℝ → Vec3} {u' v' : Vec3} {s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun t ↦ ⟪u t, v t⟫) (⟪u', v s⟫ + ⟪u s, v'⟫) s := by
  let e : Vec3 ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  have hu_pi := hasDerivAt_pi.mp (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hu)
  have hv_pi := hasDerivAt_pi.mp (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hv)
  have hsum :=
    (((hu_pi 0).mul (hv_pi 0)).add ((hu_pi 1).mul (hv_pi 1))).add ((hu_pi 2).mul (hv_pi 2))
  refine hsum.congr_of_eventuallyEq ?_ |>.congr_deriv ?_
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    simp [e, PiLp.inner_apply, Fin.sum_univ_three, mul_comm, add_assoc]
  · simp [e, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
    ring

/-- Differentiability of `t ↦ eulerCoupleM eq g φ θ t k` for differentiable `(φ, θ)`. -/
theorem differentiable_eulerCoupleM {cfg : RodConfiguration} (eq : RodEquilibrium cfg)
    (g : Fin 3 → Vec3) {φ θ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (hθ : Differentiable ℝ θ)
    (k : Fin 3) :
    Differentiable ℝ (fun t ↦ eulerCoupleM eq g φ θ t k) :=
  fun s ↦ (hasDerivAt_inner_vec3_local (eq.differentiable_m s).hasDerivAt
    (differentiable_eulerE g hφ hθ k s).hasDerivAt).differentiableAt

private theorem deriv_m_eq_eulerE_one {P : RodMaterialConstants} {cfg : RodConfiguration}
    {eq : RodEquilibrium cfg} (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0) {N s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L)
    (hn : eq.n s = N • g 2) :
    deriv eq.m s =
      (N * cfg.strainV s 2 * Real.sin (θ s) -
        N ^ 2 * shearComplianceV P (eq.coupleComp s) (eq.forceComp s) *
          Real.cos (θ s) * Real.sin (θ s)) • eulerE g (φ s) (θ s) 1 := by
  have he := isRightHandedOrthonormalFrame_eulerE hparam.hg (φ s) (θ s)
  have hang := eq.angular_momentum s hs
  rw [hl s hs, add_zero] at hang
  have hdm : deriv eq.m s = cross3 (eq.n s) (deriv cfg.r s) := by
    have hneg : deriv eq.m s = -cross3 (deriv cfg.r s) (eq.n s) := eq_neg_of_add_eq_zero_left hang
    rw [hneg, neg_cross3]
  have hn_exp :
      eq.n s = (-N * Real.sin (θ s)) • eulerE g (φ s) (θ s) 0 +
        (N * Real.cos (θ s)) • eulerE g (φ s) (θ s) 2 := by
    rw [hn, g2_eq_eulerE g (φ s) (θ s)]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hdm, hn_exp, deriv_r_eq_eulerE_of_eq_smul_g2 hconst hparam hs hn]
  simp only [cross3_add_left, cross3_add_right, cross3_smul_left, cross3_smul_right, cross3_self,
    smul_zero, zero_add, add_zero]
  rw [cross3_anticomm (eulerE g (φ s) (θ s) 0) (eulerE g (φ s) (θ s) 2), he.cross3_two_zero]
  ext k; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- First reduced couple balance equation `M₁' - M₂ cos θ * φ' + θ' * M₃ = 0`. -/
theorem eulerCoupleM_zero_deriv_eq {P : RodMaterialConstants} {cfg : RodConfiguration}
    {eq : RodEquilibrium cfg} (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0) {N s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L)
    (hn : eq.n s = N • g 2) :
    deriv (fun t ↦ eulerCoupleM eq g φ θ t 0) s -
      eulerCoupleM eq g φ θ s 1 * Real.cos (θ s) * deriv φ s +
      deriv θ s * eulerCoupleM eq g φ θ s 2 = 0 := by
  have he := isRightHandedOrthonormalFrame_eulerE hparam.hg (φ s) (θ s)
  have hdM := (hasDerivAt_inner_vec3_local (eq.differentiable_m s).hasDerivAt
    (hasDerivAt_eulerE_zero g (hparam.differentiable_φ s).hasDerivAt
      (hparam.differentiable_θ s).hasDerivAt)).deriv
  change deriv (fun t ↦ ⟪eq.m t, eulerE g (φ t) (θ t) 0⟫) s -
      eulerCoupleM eq g φ θ s 1 * Real.cos (θ s) * deriv φ s +
      deriv θ s * eulerCoupleM eq g φ θ s 2 = 0
  rw [hdM, deriv_m_eq_eulerE_one hconst hparam hl hs hn, real_inner_smul_left,
    he.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0), mul_zero, zero_add, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, ← eulerCoupleM_apply, ← eulerCoupleM_apply]
  ring

/-- Second reduced couple balance equation
`M₂' + (M₁ cos θ + M₃ sin θ) * φ' = N v₃ sin θ - N ^ 2 v cos θ sin θ`. -/
theorem eulerCoupleM_one_deriv_eq {P : RodMaterialConstants} {cfg : RodConfiguration}
    {eq : RodEquilibrium cfg} (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0) {N s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L)
    (hn : eq.n s = N • g 2) :
    deriv (fun t ↦ eulerCoupleM eq g φ θ t 1) s +
      (eulerCoupleM eq g φ θ s 0 * Real.cos (θ s) +
        eulerCoupleM eq g φ θ s 2 * Real.sin (θ s)) * deriv φ s =
      N * cfg.strainV s 2 * Real.sin (θ s) -
        N ^ 2 * shearComplianceV P (eq.coupleComp s) (eq.forceComp s) *
          Real.cos (θ s) * Real.sin (θ s) := by
  have he := isRightHandedOrthonormalFrame_eulerE hparam.hg (φ s) (θ s)
  have hdM := (hasDerivAt_inner_vec3_local (eq.differentiable_m s).hasDerivAt
    (hasDerivAt_eulerE_one g θ (hparam.differentiable_φ s).hasDerivAt)).deriv
  change deriv (fun t ↦ ⟪eq.m t, eulerE g (φ t) (θ t) 1⟫) s +
      (eulerCoupleM eq g φ θ s 0 * Real.cos (θ s) +
        eulerCoupleM eq g φ θ s 2 * Real.sin (θ s)) * deriv φ s = _
  rw [hdM, deriv_m_eq_eulerE_one hconst hparam hl hs hn, real_inner_smul_left, he.inner_self 1,
    mul_one, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    ← eulerCoupleM_apply, ← eulerCoupleM_apply]
  ring

/-- Third reduced couple balance equation `M₃' = 0`. -/
theorem eulerCoupleM_two_deriv_eq {P : RodMaterialConstants} {cfg : RodConfiguration}
    {eq : RodEquilibrium cfg} (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0) {N s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L)
    (hn : eq.n s = N • g 2) :
    deriv (fun t ↦ eulerCoupleM eq g φ θ t 2) s = 0 := by
  have he := isRightHandedOrthonormalFrame_eulerE hparam.hg (φ s) (θ s)
  have hdM := (hasDerivAt_inner_vec3_local (eq.differentiable_m s).hasDerivAt
    (hasDerivAt_eulerE_two g (hparam.differentiable_φ s).hasDerivAt
      (hparam.differentiable_θ s).hasDerivAt)).deriv
  have hphi := sin_theta_mul_deriv_phi_eq hconst hparam hs
  have htheta := deriv_theta_eq hconst hparam hs
  change deriv (fun t ↦ ⟪eq.m t, eulerE g (φ t) (θ t) 2⟫) s = 0
  rw [hdM, deriv_m_eq_eulerE_one hconst hparam hl hs hn, real_inner_smul_left,
    he.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2), mul_zero, zero_add, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, ← eulerCoupleM_apply, ← eulerCoupleM_apply]
  linear_combination
    eulerCoupleM eq g φ θ s 0 * htheta + eulerCoupleM eq g φ θ s 1 * hphi

/-- Conservation of the twisting couple `M₃(a) = M₃(b)` across `[0, cfg.L]` for any strain-limited
equilibrium with zero body loads and end thrust `n(cfg.L) = N • g 2`. -/
theorem eulerCoupleM_two_eq_const {P : RodMaterialConstants} {cfg : RodConfiguration}
    {eq : RodEquilibrium cfg} (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0)
    {N : ℝ} (hnL : eq.n cfg.L = N • g 2) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 cfg.L) (hb : b ∈ Set.Icc 0 cfg.L) :
    eulerCoupleM eq g φ θ a 2 = eulerCoupleM eq g φ θ b 2 := by
  have hdiff := differentiable_eulerCoupleM eq g hparam.differentiable_φ hparam.differentiable_θ 2
  have hd0 : ∀ s ∈ Set.Icc 0 cfg.L, deriv (fun t ↦ eulerCoupleM eq g φ θ t 2) s = 0 :=
    fun s hs ↦ eulerCoupleM_two_deriv_eq hconst hparam hl hs (eq_n_of_end_thrust eq hf hnL hs)
  have hle := (convex_Icc 0 cfg.L).norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun s _ ↦ hdiff s) (fun s hs ↦ by rw [hd0 s hs, norm_zero]) hb ha
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Complete reduced six-equation first-order ODE system for `(φ, θ, ψ, M₁, M₂, M₃)` on
`[0, cfg.L]` under zero external body loads and prescribed end thrust `n(cfg.L) = N • g 2`. -/
theorem reduced_euler_ode_system {P : RodMaterialConstants} {cfg : RodConfiguration}
    {eq : RodEquilibrium cfg} (hconst : IsStrainLimitedEquilibrium P cfg eq)
    {g : Fin 3 → Vec3} {φ θ ψ : ℝ → ℝ} (hparam : HasEulerParameterization cfg g φ θ ψ)
    (hf : ∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) (hl : ∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0)
    {N : ℝ} (hnL : eq.n cfg.L = N • g 2) {s : ℝ} (hs : s ∈ Set.Icc 0 cfg.L) :
    Real.sin (θ s) * deriv φ s =
        -bendingComplianceU P (eq.coupleComp s) (eq.forceComp s) *
          eulerCoupleM eq g φ θ s 0 ∧
      deriv θ s =
        bendingComplianceU P (eq.coupleComp s) (eq.forceComp s) *
          eulerCoupleM eq g φ θ s 1 ∧
      deriv ψ s + Real.cos (θ s) * deriv φ s = cfg.strainU s 2 ∧
      deriv (fun t ↦ eulerCoupleM eq g φ θ t 0) s -
        eulerCoupleM eq g φ θ s 1 * Real.cos (θ s) * deriv φ s +
        deriv θ s * eulerCoupleM eq g φ θ s 2 = 0 ∧
      deriv (fun t ↦ eulerCoupleM eq g φ θ t 1) s +
        (eulerCoupleM eq g φ θ s 0 * Real.cos (θ s) +
          eulerCoupleM eq g φ θ s 2 * Real.sin (θ s)) * deriv φ s =
        N * cfg.strainV s 2 * Real.sin (θ s) -
          N ^ 2 * shearComplianceV P (eq.coupleComp s) (eq.forceComp s) *
            Real.cos (θ s) * Real.sin (θ s) ∧
      deriv (fun t ↦ eulerCoupleM eq g φ θ t 2) s = 0 := by
  have hn := eq_n_of_end_thrust eq hf hnL hs
  exact ⟨sin_theta_mul_deriv_phi_eq hconst hparam hs,
    deriv_theta_eq hconst hparam hs,
    deriv_psi_add_cos_theta_mul_deriv_phi_eq hparam hs,
    eulerCoupleM_zero_deriv_eq hconst hparam hl hs hn,
    eulerCoupleM_one_deriv_eq hconst hparam hl hs hn,
    eulerCoupleM_two_deriv_eq hconst hparam hl hs hn⟩

/-! ## Counterexample to the Printed Minus Sign in the Polar-Angle ODE -/

/-- Genuine orientation-preserving strain-limited equilibrium state with `L = 1`, `γ = 1`,
zero body loads (`f = 0`, `l = 0`), end thrust `n(L) = 0 • g₃`, and Euler angles `(φ, θ, ψ)` with
`φ(0) = 0` and `θ(s) ∈ [0, π]` on `[0, L]`, for which `\theta'(s) = 1 / 2 > 0` while the printed
right-hand side `-u M₂` equals `-(1 / 2) < 0` at every `s ∈ [0, L]`. -/
theorem exists_printed_thetaseq_sign_counterexample :
    ∃ (P : RodMaterialConstants) (cfg : RodConfiguration) (eq : RodEquilibrium cfg)
      (φ θ ψ : ℝ → ℝ) (N : ℝ),
      cfg.L = 1 ∧ P.γ = 1 ∧ cfg.IsOrientationPreserving ∧
        IsStrainLimitedEquilibrium P cfg eq ∧
        HasEulerParameterization cfg stdBasis3 φ θ ψ ∧
        φ 0 = 0 ∧ (∀ s ∈ Set.Icc 0 cfg.L, θ s ∈ Set.Icc 0 Real.pi) ∧
        (∀ s ∈ Set.Icc 0 cfg.L, eq.f s = 0) ∧
        (∀ s ∈ Set.Icc 0 cfg.L, eq.l s = 0) ∧
        eq.n cfg.L = N • stdBasis3 2 ∧
        ∀ s ∈ Set.Icc 0 cfg.L,
          deriv θ s ≠
            -bendingComplianceU P (eq.coupleComp s) (eq.forceComp s) *
              eulerCoupleM eq stdBasis3 φ θ s 1 := by
  let P : RodMaterialConstants :=
    { p := 2, α := 1, β := 1, γ := 1, ζ := 1, η := 2, ι := 0
      hp := by norm_num, hα := by norm_num, hβ := by norm_num
      hγ := by norm_num, hζ := by norm_num, hη := by norm_num, hΔ := by norm_num }
  let φ : ℝ → ℝ := fun _ ↦ 0
  let θ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s
  let ψ : ℝ → ℝ := fun _ ↦ 0
  let r : ℝ → Vec3 := fun s ↦
    (2 * (1 - Real.cos ((1 / 2 : ℝ) * s))) • stdBasis3 0 +
      (2 * Real.sin ((1 / 2 : ℝ) * s)) • stdBasis3 2
  have hθ_at : ∀ s : ℝ, HasDerivAt θ (1 / 2 : ℝ) s := fun s ↦ by
    simpa [θ] using (hasDerivAt_id s).const_mul (1 / 2 : ℝ)
  have hr_at : ∀ s : ℝ,
      HasDerivAt r (eulerFrame stdBasis3 (φ s) (θ s) (ψ s) 2) s := by
    intro s
    have hc : HasDerivAt (fun t ↦ 2 * (1 - Real.cos ((1 / 2 : ℝ) * t)))
        (Real.sin ((1 / 2 : ℝ) * s)) s := by
      refine (((hasDerivAt_const s (1 : ℝ)).sub (hθ_at s).cos).const_mul 2).congr_deriv ?_
      ring
    have hs_sin : HasDerivAt (fun t ↦ 2 * Real.sin ((1 / 2 : ℝ) * t))
        (Real.cos ((1 / 2 : ℝ) * s)) s := by
      refine ((hθ_at s).sin.const_mul 2).congr_deriv ?_
      ring
    refine ((hc.smul_const (stdBasis3 0)).add (hs_sin.smul_const (stdBasis3 2))).congr_deriv ?_
    simp [φ, θ, ψ]
  have hr_diff : Differentiable ℝ r := fun s ↦ (hr_at s).differentiableAt
  have hφ_diff : Differentiable ℝ φ := differentiable_const 0
  have hθ_diff : Differentiable ℝ θ := fun s ↦ (hθ_at s).differentiableAt
  have hψ_diff : Differentiable ℝ ψ := differentiable_const 0
  let cfg := eulerRodConfiguration 1 one_pos stdBasis3 isRightHandedOrthonormalFrame_stdBasis3
    r φ θ ψ hr_diff hφ_diff hθ_diff hψ_diff
  have hparam : HasEulerParameterization cfg stdBasis3 φ θ ψ :=
    eulerRodConfiguration_hasEulerParameterization 1 one_pos stdBasis3
      isRightHandedOrthonormalFrame_stdBasis3 r φ θ ψ hr_diff hφ_diff hθ_diff hψ_diff
  let u0 : Fin 3 → ℝ := ![0, 1 / 2, 0]
  let v0 : Fin 3 → ℝ := ![0, 0, 1]
  have hQ_lt : strainQuadForm P u0 v0 < 1 := by
    rw [strainQuadForm_def]; simp [P, u0, v0]; norm_num
  let m_val : ℝ := stressFromStrainM P u0 v0 1
  let eq : RodEquilibrium cfg :=
    { n := fun _ ↦ 0
      m := fun _ ↦ m_val • stdBasis3 1
      f := fun _ ↦ 0
      l := fun _ ↦ 0
      differentiable_n := differentiable_const 0
      differentiable_m := differentiable_const _
      linear_momentum := fun _ _ ↦ by simp
      angular_momentum := fun _ _ ↦ by simp }
  have hu_eq : ∀ s ∈ Set.Icc (0 : ℝ) cfg.L, cfg.strainU s = u0 := by
    intro s hs
    have hdφ : deriv φ s = 0 := deriv_const s (0 : ℝ)
    have hdθ : deriv θ s = 1 / 2 := (hθ_at s).deriv
    funext k; fin_cases k
    · rw [Fin.zero_eta, strainU_zero_euler hparam hs, hdφ, hdθ]; simp [ψ, u0]
    · rw [Fin.mk_one, strainU_one_euler hparam hs, hdφ, hdθ]; simp [ψ, u0]
    · change cfg.strainU s 2 = u0 2
      rw [strainU_two_euler hparam hs, hdφ]; simp [u0]
  have hv_eq : ∀ s ∈ Set.Icc (0 : ℝ) cfg.L, cfg.strainV s = v0 := by
    intro s hs
    have hfr := cfg.frame_isRightHandedOrthonormal hs
    have hdr : deriv cfg.r s = cfg.frame s 2 := by
      rw [eulerRodConfiguration_r, (hr_at s).deriv, eulerRodConfiguration_frame]
    funext k; fin_cases k
    · rw [Fin.zero_eta, cfg.strainV_apply, hdr, hfr.inner_eq_zero (by decide : (2 : Fin 3) ≠ 0)]
      simp [v0]
    · rw [Fin.mk_one, cfg.strainV_apply, hdr, hfr.inner_eq_zero (by decide : (2 : Fin 3) ≠ 1)]
      simp [v0]
    · change cfg.strainV s 2 = v0 2
      rw [cfg.strainV_apply, hdr, hfr.inner_self 2]
      simp [v0]
  have hconst : IsStrainLimitedEquilibrium P cfg eq := by
    rw [isStrainLimitedEquilibrium_iff_stressFromStrain]
    intro s hs
    rw [hu_eq s hs, hv_eq s hs]
    have hd1_eq : cfg.frame s 1 = stdBasis3 1 := by
      rw [eulerRodConfiguration_frame]; simp [φ, ψ]
    have hfr := cfg.frame_isRightHandedOrthonormal hs
    refine ⟨hQ_lt, ?_, ?_⟩
    · funext k; fin_cases k
      · rw [Fin.zero_eta, eq.coupleComp_apply]
        change ⟪m_val • stdBasis3 1, cfg.frame s 0⟫ = _
        rw [← hd1_eq, real_inner_smul_left, hfr.inner_eq_zero (by decide : (1 : Fin 3) ≠ 0)]
        simp [u0]
      · rw [Fin.mk_one, eq.coupleComp_apply]
        change ⟪m_val • stdBasis3 1, cfg.frame s 1⟫ = m_val
        rw [← hd1_eq, real_inner_smul_left, hfr.inner_self 1, mul_one]
      · change eq.coupleComp s 2 = stressFromStrainM P u0 v0 2
        rw [eq.coupleComp_apply]
        change ⟪m_val • stdBasis3 1, cfg.frame s 2⟫ = _
        rw [← hd1_eq, real_inner_smul_left, hfr.inner_eq_zero (by decide : (1 : Fin 3) ≠ 2)]
        simp [P, u0, v0]
    · funext k; fin_cases k
      · rw [Fin.zero_eta, eq.forceComp_apply]; simp [eq, P, u0, v0]
      · rw [Fin.mk_one, eq.forceComp_apply]; simp [eq, P, u0, v0]
      · change eq.forceComp s 2 = stressFromStrainN P u0 v0 2
        rw [eq.forceComp_apply]; simp [eq, P, u0, v0]
  refine ⟨P, cfg, eq, φ, θ, ψ, 0, rfl, rfl, ?_, hconst, hparam, rfl, ?_,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, by simp [eq], ?_⟩
  · rw [cfg.isOrientationPreserving_iff]
    intro s hs; rw [hv_eq s hs]; norm_num [v0]
  · intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2
    exact ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith [Real.two_le_pi]⟩
  · intro s hs
    have hdθ : deriv θ s = 1 / 2 := (hθ_at s).deriv
    have hpos_ode := deriv_theta_eq hconst hparam hs
    intro hwrong
    linarith

end Papers.arxiv_2205_10875
