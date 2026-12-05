module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Maciel, Inocencio Ortiz, Christian E.
   Schaerer, "A Herglotz-based integrator for nonholonomic mechanical systems",
   arXiv:2210.07388 (arXiv:2210.07388v1), https://arxiv.org/abs/2210.07388. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2210_07388.ContinuousVariational
public import Papers.arxiv_2210_07388.DiscreteDiscretization
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.CrossProduct
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Falling Rolling Disk Rigid-Body Kinematics and Steady Circular Motion

Three-dimensional rigid-body kinematics on $\mathbb{R}^2 \times \mathrm{SO}(3)$, rolling-without-
slipping constraints, and continuous steady circular motion analysis for the falling rolling disk in
Maciel–Ortiz–Schaerer (`arXiv:2210.07388v1`, Section 4.2 and Section 4.4 Experiment 4) under
standard Lean axioms.

## Main declarations
- Kinematics & Lagrangians: `FallingDiskConfig`, `diskAxisX`, `diskAxisY`, `diskAxisZ`,
  `diskIntermediateFrame`, `diskSpinRotation`, `diskOrientationSO3`, `diskChartToConfig`,
  `diskAngularVelocity`, `diskOmegaInertial`, `pullback_deriv_diskOrientationSO3`, `diskCenter3D`,
  `deriv_diskCenter3D_eq_cross_iff_nonSlipping`, `diskKineticEnergy`, `diskPotentialEnergy`,
  `diskLagrangian`, `diskHerglotzLagrangian`, `diskLagrangian_eq_rigidBody3D`.
- Constraints & kernel basis: `diskConstraintMatrix`, `diskKerPsi`, `diskKerTheta`, `diskKerPhi`,
  `det_diskConstraintMatrix_mul_transpose`, `isUnit_det_diskConstraintMatrix_mul_transpose`,
  `mulVec_diskConstraintMatrix_eq_zero_iff`, `diskKerBasis_iff`.
- Steady circular motion & Experiment 4: `diskSteadyCircularPath`,
  `mulVec_diskConstraintMatrix_deriv_diskSteadyCircularPath`,
  `continuousForcedELResidual_diskSteadyCircularPath`, `isSteadyCircularSolution_disk_iff`,
  `isSteadyCircularLagrangeDAlembert_disk_iff`, `isSteadyCircularSolution_disk_tan_iff`,
  `isSteadyCircularSolution_experiment4_repaired`,
  `not_experiment4_printedEq_at_constantInclination`,
  `not_isSteadyCircularSolution_experiment4_captionPsiDot`.

## Source correspondence
- `Article-NonHolonomic_corrected_ARXIV.tex` (`arXiv:2210.07388v1`):
  Section 4.2 (lines 399–448: $\mathbb{R}^2 \times \mathrm{SO}(3)$ Euler angles, eqs. (4.7)–(4.8),
  `\eqref{eq:Disk-lagrangian-LD-form}`, `\eqref{eq:disco_que_cae_restricciones}`, eq. (4.11)) and
  Section 4.4 Experiment 4 (lines 541–543 parameters and lines 648–696 circular motion).

## Formalization Notes
In Section 4.4 Experiment 4 of `arXiv:2210.07388v1`, two distinct formulas are printed for steady
circular motion at constant inclination $\theta = \theta_0$:
1. Line 650 prints $(I_T - I_A - m R^2)^2 \sin(\theta_0) \dot{\theta}_0^2 -
   (I_A + m R^2) \tan(\theta_0) \dot{\theta}_0 \dot{\psi}_0 - m g R = 0$, writing $\dot{\theta}_0$
   for $\dot{\phi}_0$ and squaring $(I_T - I_A - m R^2)$; along `diskSteadyCircularPath` where
   $\dot{\theta}(t) = 0$, this reduces to $-m g R \neq 0$ for $m, g, R > 0$
   (`not_experiment4_printedEq_at_constantInclination`).
2. Figure 14–17 captions (lines 665, 680, 687, 694) set $\dot{\psi}_0 = ((I_T - I_A - m R^2)
   \sin(\theta_0) \dot{\phi}_0^2 - m g R) / ((I_A + m R^2) \tan(\theta_0) \dot{\phi}_0)$, reversing
   the gyroscopic sign and placing $\tan(\theta_0)$ in the denominator rather than on $-m g R$,
   failing the continuous nonholonomic equations
   (`not_isSteadyCircularSolution_experiment4_captionPsiDot`).
The sharp steady circular balance is $(I_T - I_A - m R^2) \cos(\theta_0) \sin(\theta_0)
\dot{\phi}_0^2 + (I_A + m R^2) \cos(\theta_0) \dot{\phi}_0 \dot{\psi}_0 - m g R \sin(\theta_0) = 0$
(`isSteadyCircularSolution_disk_iff`, `isSteadyCircularLagrangeDAlembert_disk_iff`, and
`isSteadyCircularSolution_disk_tan_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2210_07388

open Matrix VariationalIntegrator
open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Elementwise Topology

private lemma forall_fin3 {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  simp [Fin.forall_fin_succ]
private lemma forall_fin5 {P : Fin 5 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := by simp [Fin.forall_fin_succ]

/-! ### 1. Rigid-Body $\mathrm{SO}(3)$ Kinematics, No-Slip Constraints, and Lagrangians -/

section RigidBodyKinematics

/-- Configuration space $\mathbb{R}^2 \times \mathrm{SO}(3)$ of a rigid disk over a plane. -/
abbrev FallingDiskConfig : Type := (Fin 2 → ℝ) × Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- Unit vector along the intermediate $x$-axis (normal to the disk) in inertial coordinates. -/
noncomputable def diskAxisX (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin φ * Real.cos θ, -Real.cos φ * Real.cos θ, Real.sin θ]
lemma diskAxisX_def (θ φ : ℝ) :
    diskAxisX θ φ = ![Real.sin φ * Real.cos θ, -Real.cos φ * Real.cos θ, Real.sin θ] := rfl
@[simp, grind =] lemma diskAxisX_apply (θ φ : ℝ) (a : Fin 3) :
    diskAxisX θ φ a = ![Real.sin φ * Real.cos θ, -Real.cos φ * Real.cos θ, Real.sin θ] a := rfl

/-- Unit vector along the horizontal intermediate $y$-axis in inertial coordinates. -/
noncomputable def diskAxisY (φ : ℝ) : Fin 3 → ℝ := ![Real.cos φ, Real.sin φ, 0]
lemma diskAxisY_def (φ : ℝ) : diskAxisY φ = ![Real.cos φ, Real.sin φ, 0] := rfl
@[simp, grind =] lemma diskAxisY_apply (φ : ℝ) (a : Fin 3) :
    diskAxisY φ a = ![Real.cos φ, Real.sin φ, 0] a := rfl

/-- Unit vector along the intermediate $z$-axis (from contact point toward center) in inertial
coordinates. -/
noncomputable def diskAxisZ (θ φ : ℝ) : Fin 3 → ℝ :=
  ![-Real.sin θ * Real.sin φ, Real.sin θ * Real.cos φ, Real.cos θ]
lemma diskAxisZ_def (θ φ : ℝ) :
    diskAxisZ θ φ = ![-Real.sin θ * Real.sin φ, Real.sin θ * Real.cos φ, Real.cos θ] := rfl
@[simp, grind =] lemma diskAxisZ_apply (θ φ : ℝ) (a : Fin 3) :
    diskAxisZ θ φ a = ![-Real.sin θ * Real.sin φ, Real.sin θ * Real.cos φ, Real.cos θ] a := rfl

/-- Intermediate right-handed reference frame $(x, y, z) \in \mathrm{SO}(3)$ attached to the disk
center with columns `diskAxisX θ φ`, `diskAxisY φ`, and `diskAxisZ θ φ`. -/
noncomputable def diskIntermediateFrame (θ φ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of fun i j ↦ ![diskAxisX θ φ i, diskAxisY φ i, diskAxisZ θ φ i] j, by
    have hθ := Real.sin_sq_add_cos_sq θ; have hφ := Real.sin_sq_add_cos_sq φ
    refine (Matrix.mem_specialOrthogonalGroup_iff).mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_, ?_⟩
    · rw [← Matrix.ext_iff, forall_fin3]
      simp only [forall_fin3, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.one_apply]; dsimp [diskAxisX_def, diskAxisY_def, diskAxisZ_def]; grind
    · rw [Matrix.det_fin_three]; dsimp [diskAxisX_def, diskAxisY_def, diskAxisZ_def]; grind⟩
lemma diskIntermediateFrame_def (θ φ : ℝ) : (diskIntermediateFrame θ φ).1 =
    Matrix.of fun i j ↦ ![diskAxisX θ φ i, diskAxisY φ i, diskAxisZ θ φ i] j := rfl

/-- Body spin rotation in $\mathrm{SO}(3)$ by $-\psi$ about the first axis. -/
noncomputable def diskSpinRotation (ψ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of fun i j ↦ ![(![1, 0, 0] : Fin 3 → ℝ) j, ![0, Real.cos ψ, Real.sin ψ] j,
      ![0, -Real.sin ψ, Real.cos ψ] j] i, by
    have hψ := Real.sin_sq_add_cos_sq ψ
    refine (Matrix.mem_specialOrthogonalGroup_iff).mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_, ?_⟩
    · rw [← Matrix.ext_iff, forall_fin3]
      simp only [forall_fin3, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.one_apply]; dsimp; grind
    · rw [Matrix.det_fin_three]; dsimp; grind⟩
lemma diskSpinRotation_def (ψ : ℝ) : (diskSpinRotation ψ).1 = Matrix.of fun i j ↦
    ![(![1, 0, 0] : Fin 3 → ℝ) j, ![0, Real.cos ψ, Real.sin ψ] j,
      ![0, -Real.sin ψ, Real.cos ψ] j] i := rfl

/-- Full Euler-angle orientation `diskIntermediateFrame θ φ * diskSpinRotation ψ` in
$\mathrm{SO}(3)$. -/
noncomputable def diskOrientationSO3 (θ φ ψ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  diskIntermediateFrame θ φ * diskSpinRotation ψ
lemma diskOrientationSO3_def (θ φ ψ : ℝ) :
    diskOrientationSO3 θ φ ψ = diskIntermediateFrame θ φ * diskSpinRotation ψ := rfl
@[simp, grind =] lemma coe_diskOrientationSO3 (θ φ ψ : ℝ) :
    (diskOrientationSO3 θ φ ψ : Matrix (Fin 3) (Fin 3) ℝ) =
      (diskIntermediateFrame θ φ).1 * (diskSpinRotation ψ).1 := rfl

/-- Coordinate chart sending `q = (X, Y, θ, φ, ψ)` in `Fin 5 → ℝ` to `FallingDiskConfig`. -/
noncomputable def diskChartToConfig (q : Fin 5 → ℝ) : FallingDiskConfig :=
  (![q 0, q 1], diskOrientationSO3 (q 2) (q 3) (q 4))
lemma diskChartToConfig_def (q : Fin 5 → ℝ) :
    diskChartToConfig q = (![q 0, q 1], diskOrientationSO3 (q 2) (q 3) (q 4)) := rfl
@[simp, grind =] lemma diskChartToConfig_fst (q : Fin 5 → ℝ) :
    (diskChartToConfig q).1 = ![q 0, q 1] := rfl
@[simp, grind =] lemma diskChartToConfig_snd (q : Fin 5 → ℝ) :
    (diskChartToConfig q).2 = diskOrientationSO3 (q 2) (q 3) (q 4) := rfl

/-- Angular velocity vector $(\omega_x, \omega_y, \omega_z)$ in the intermediate $(x, y, z)$
reference frame. -/
noncomputable def diskAngularVelocity (θ θd φd ψd : ℝ) : Fin 3 → ℝ :=
  ![-ψd + φd * Real.sin θ, -θd, φd * Real.cos θ]
lemma diskAngularVelocity_def (θ θd φd ψd : ℝ) :
    diskAngularVelocity θ θd φd ψd = ![-ψd + φd * Real.sin θ, -θd, φd * Real.cos θ] := rfl
@[simp, grind =] lemma diskAngularVelocity_apply (θ θd φd ψd : ℝ) (a : Fin 3) :
    diskAngularVelocity θ θd φd ψd a = ![-ψd + φd * Real.sin θ, -θd, φd * Real.cos θ] a := rfl

/-- Angular velocity vector of the disk in inertial $(X, Y, Z)$ coordinates. -/
noncomputable def diskOmegaInertial (θ φ θd φd ψd : ℝ) : Fin 3 → ℝ :=
  (diskIntermediateFrame θ φ).1.mulVec (diskAngularVelocity θ θd φd ψd)
lemma diskOmegaInertial_def (θ φ θd φd ψd : ℝ) : diskOmegaInertial θ φ θd φd ψd =
    (diskIntermediateFrame θ φ).1.mulVec (diskAngularVelocity θ θd φd ψd) := rfl

private lemma hasDerivAt_matrix_mul {m n p : ℕ} {A : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin p) ℝ} {A' : Matrix (Fin m) (Fin n) ℝ}
    {B' : Matrix (Fin n) (Fin p) ℝ} {t : ℝ} (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun τ ↦ A τ * B τ) (A' * B t + A t * B') t := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun k ↦ ?_
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ ↦ ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j).mul
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hB j) k))

private lemma hasDerivAt_diskIntermediateFrame {θ φ : ℝ → ℝ} {t : ℝ}
    (hθ : DifferentiableAt ℝ θ t) (hφ : DifferentiableAt ℝ φ t) :
    HasDerivAt (fun τ ↦ (diskIntermediateFrame (θ τ) (φ τ)).1)
      (Matrix.of fun i j ↦
        ![![Real.cos (φ t) * deriv φ t * Real.cos (θ t) -
              Real.sin (φ t) * Real.sin (θ t) * deriv θ t, -Real.sin (φ t) * deriv φ t,
            -Real.cos (θ t) * deriv θ t * Real.sin (φ t) -
              Real.sin (θ t) * Real.cos (φ t) * deriv φ t] j,
          ![Real.sin (φ t) * deriv φ t * Real.cos (θ t) +
              Real.cos (φ t) * Real.sin (θ t) * deriv θ t, Real.cos (φ t) * deriv φ t,
            Real.cos (θ t) * deriv θ t * Real.cos (φ t) -
              Real.sin (θ t) * Real.sin (φ t) * deriv φ t] j,
          ![Real.cos (θ t) * deriv θ t, 0, -Real.sin (θ t) * deriv θ t] j] i) t := by
  have hsθ := hθ.hasDerivAt.sin; have hcθ := hθ.hasDerivAt.cos
  have hsφ := hφ.hasDerivAt.sin; have hcφ := hφ.hasDerivAt.cos
  refine hasDerivAt_pi.mpr (forall_fin3.mpr ⟨hasDerivAt_pi.mpr (forall_fin3.mpr ?_),
    hasDerivAt_pi.mpr (forall_fin3.mpr ?_), hasDerivAt_pi.mpr (forall_fin3.mpr ?_)⟩)
  · dsimp [diskIntermediateFrame_def, diskAxisX_def, diskAxisY_def, diskAxisZ_def]
    exact ⟨by convert hsφ.mul hcθ using 1; ring, hcφ, by convert hsθ.fun_neg.mul hsφ using 1; ring⟩
  · dsimp [diskIntermediateFrame_def, diskAxisX_def, diskAxisY_def, diskAxisZ_def]
    exact ⟨by convert hcφ.fun_neg.mul hcθ using 1; ring, hsφ, by convert hsθ.mul hcφ using 1; ring⟩
  · dsimp [diskIntermediateFrame_def, diskAxisX_def, diskAxisY_def, diskAxisZ_def]
    exact ⟨hsθ, hasDerivAt_const t (0 : ℝ), hcθ⟩

private lemma hasDerivAt_diskSpinRotation {ψ : ℝ → ℝ} {t : ℝ} (hψ : DifferentiableAt ℝ ψ t) :
    HasDerivAt (fun τ ↦ (diskSpinRotation (ψ τ)).1)
      (Matrix.of fun i j ↦ ![(![0, 0, 0] : Fin 3 → ℝ) j,
        ![0, -Real.sin (ψ t) * deriv ψ t, Real.cos (ψ t) * deriv ψ t] j,
        ![0, -Real.cos (ψ t) * deriv ψ t, -Real.sin (ψ t) * deriv ψ t] j] i) t := by
  have hsψ := hψ.hasDerivAt.sin; have hcψ := hψ.hasDerivAt.cos
  refine hasDerivAt_pi.mpr (forall_fin3.mpr ⟨hasDerivAt_pi.mpr (forall_fin3.mpr ?_),
    hasDerivAt_pi.mpr (forall_fin3.mpr ?_), hasDerivAt_pi.mpr (forall_fin3.mpr ?_)⟩)
  · dsimp [diskSpinRotation_def]
    exact ⟨hasDerivAt_const t (1 : ℝ), hasDerivAt_const t (0 : ℝ), hasDerivAt_const t (0 : ℝ)⟩
  · dsimp [diskSpinRotation_def]; exact ⟨hasDerivAt_const t (0 : ℝ), hcψ, hsψ⟩
  · dsimp [diskSpinRotation_def]
    exact ⟨hasDerivAt_const t (0 : ℝ), by convert hsψ.fun_neg using 1; ring, hcψ⟩

private lemma orth_mul_deriv_pullback {F F' S S' : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : Fᵀ * F = 1) (hS : S * Sᵀ = 1) : Fᵀ * (F' * S + F * S') * Sᵀ = Fᵀ * F' + S' * Sᵀ := by
  calc Fᵀ * (F' * S + F * S') * Sᵀ
      = (Fᵀ * F') * (S * Sᵀ) + (Fᵀ * F) * (S' * Sᵀ) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = Fᵀ * F' + S' * Sᵀ := by rw [hS, hF, Matrix.mul_one, Matrix.one_mul]

/-- Pulling back the $\mathrm{SO}(3)$ time derivative of `diskOrientationSO3 (θ τ) (φ τ) (ψ τ)`
into the intermediate $(x, y, z)$ frame yields the skew-symmetric cross-product matrix of
`diskAngularVelocity (θ t) (deriv θ t) (deriv φ t) (deriv ψ t)`. -/
theorem pullback_deriv_diskOrientationSO3 {θ φ ψ : ℝ → ℝ} {t : ℝ}
    (hθ : DifferentiableAt ℝ θ t) (hφ : DifferentiableAt ℝ φ t) (hψ : DifferentiableAt ℝ ψ t) :
    ((diskIntermediateFrame (θ t) (φ t)).1)ᵀ *
        deriv (fun τ ↦ (diskOrientationSO3 (θ τ) (φ τ) (ψ τ)).1) t *
        ((diskSpinRotation (ψ t)).1)ᵀ =
      TauCeti.crossProductMatrix ℝ
        (diskAngularVelocity (θ t) (deriv θ t) (deriv φ t) (deriv ψ t)) := by
  have hderiv : deriv (fun τ ↦ (diskOrientationSO3 (θ τ) (φ τ) (ψ τ)).1) t = _ :=
    (hasDerivAt_matrix_mul (hasDerivAt_diskIntermediateFrame hθ hφ)
      (hasDerivAt_diskSpinRotation hψ)).deriv
  have hSorth : (diskSpinRotation (ψ t)).1 * ((diskSpinRotation (ψ t)).1)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (diskSpinRotation (ψ t)).2.1
  have hForth : ((diskIntermediateFrame (θ t) (φ t)).1)ᵀ *
      (diskIntermediateFrame (θ t) (φ t)).1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (diskIntermediateFrame (θ t) (φ t)).2.1
  rw [hderiv, orth_mul_deriv_pullback hForth hSorth]
  have hsθ := Real.sin_sq_add_cos_sq (θ t)
  have hsφ := Real.sin_sq_add_cos_sq (φ t)
  have hsψ := Real.sin_sq_add_cos_sq (ψ t)
  refine Matrix.toLin'.injective (LinearMap.ext fun w ↦ ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, TauCeti.crossProductMatrix_mulVec, funext_iff,
    forall_fin3]
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_three, cross_apply]
  dsimp [diskIntermediateFrame_def, diskSpinRotation_def, diskAxisX_def, diskAxisY_def,
    diskAxisZ_def, diskAngularVelocity_def]; grind

/-- Three-dimensional inertial position $(X, Y, R \cos\theta)$ of the center of the disk. -/
noncomputable def diskCenter3D (R : ℝ) (q : Fin 5 → ℝ) : Fin 3 → ℝ :=
  ![q 0, q 1, R * Real.cos (q 2)]
lemma diskCenter3D_def (R : ℝ) (q : Fin 5 → ℝ) :
    diskCenter3D R q = ![q 0, q 1, R * Real.cos (q 2)] := rfl
@[simp, grind =] lemma diskCenter3D_apply (R : ℝ) (q : Fin 5 → ℝ) (a : Fin 3) :
    diskCenter3D R q a = ![q 0, q 1, R * Real.cos (q 2)] a := rfl

private lemma hasDerivAt_diskCenter3D_comp (R : ℝ) {q : ℝ → Fin 5 → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) :
    HasDerivAt (diskCenter3D R ∘ q) ![deriv (fun τ ↦ q τ 0) t, deriv (fun τ ↦ q τ 1) t,
      -R * Real.sin (q t 2) * deriv (fun τ ↦ q τ 2) t] t := by
  have hqi (i : Fin 5) := ((differentiableAt_pi.mp hq) i).hasDerivAt
  rw [hasDerivAt_pi, forall_fin3]; dsimp [Function.comp_def, diskCenter3D_def]
  exact ⟨hqi 0, hqi 1, by convert (hqi 2).cos.const_mul R using 1; ring⟩

private lemma crossProduct_diskOmegaInertial_radius (R θ φ θd φd ψd : ℝ) :
    crossProduct (diskOmegaInertial θ φ θd φd ψd) (R • diskAxisZ θ φ) =
      ![-R * Real.cos θ * Real.sin φ * θd - R * Real.sin θ * Real.cos φ * φd + R * Real.cos φ * ψd,
        R * Real.cos θ * Real.cos φ * θd - R * Real.sin θ * Real.sin φ * φd + R * Real.sin φ * ψd,
        -R * Real.sin θ * θd] := by
  have hz : R • diskAxisZ θ φ = (diskIntermediateFrame θ φ).1 *ᵥ ![0, 0, R] := by
    rw [funext_iff, forall_fin3]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    dsimp [diskIntermediateFrame_def, diskAxisX_def, diskAxisY_def, diskAxisZ_def]
    exact ⟨by ring, by ring, by ring⟩
  rw [diskOmegaInertial_def, hz, Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup
    (diskIntermediateFrame θ φ).2, funext_iff, forall_fin3]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply]
  dsimp [diskIntermediateFrame_def, diskAxisX_def, diskAxisY_def, diskAxisZ_def,
    diskAngularVelocity_def]; exact ⟨by ring, by ring, by ring⟩

/-- Along any curve `q : ℝ → Fin 5 → ℝ` differentiable at `t`, the 3D no-slip contact condition
`deriv (diskCenter3D R ∘ q) t = ω_inertial × (R • diskAxisZ)` holds if and only if the two
horizontal nonholonomic velocity equations hold. -/
theorem deriv_diskCenter3D_eq_cross_iff_nonSlipping (R : ℝ) {q : ℝ → Fin 5 → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) :
    deriv (diskCenter3D R ∘ q) t =
        crossProduct (diskOmegaInertial (q t 2) (q t 3) (deriv (fun τ ↦ q τ 2) t)
          (deriv (fun τ ↦ q τ 3) t) (deriv (fun τ ↦ q τ 4) t)) (R • diskAxisZ (q t 2) (q t 3)) ↔
      deriv (fun τ ↦ q τ 0) t =
          -R * Real.cos (q t 2) * Real.sin (q t 3) * deriv (fun τ ↦ q τ 2) t -
            R * Real.sin (q t 2) * Real.cos (q t 3) * deriv (fun τ ↦ q τ 3) t +
            R * Real.cos (q t 3) * deriv (fun τ ↦ q τ 4) t ∧
        deriv (fun τ ↦ q τ 1) t =
          R * Real.cos (q t 2) * Real.cos (q t 3) * deriv (fun τ ↦ q τ 2) t -
            R * Real.sin (q t 2) * Real.sin (q t 3) * deriv (fun τ ↦ q τ 3) t +
            R * Real.sin (q t 3) * deriv (fun τ ↦ q τ 4) t := by
  rw [(hasDerivAt_diskCenter3D_comp R hq).deriv, crossProduct_diskOmegaInertial_radius,
    funext_iff, forall_fin3]; dsimp
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, rfl⟩⟩

/-- Kinetic energy of the falling rolling disk in generalized coordinates `(q, qd)`. -/
noncomputable def diskKineticEnergy (m R IA IT : ℝ) (q qd : Fin 5 → ℝ) : ℝ :=
  (1 / 2) * m * (qd 0 ^ 2 + qd 1 ^ 2 + R ^ 2 * Real.sin (q 2) ^ 2 * qd 2 ^ 2) +
    (1 / 2) * (IA * (qd 4 - qd 3 * Real.sin (q 2)) ^ 2 +
      IT * (qd 2 ^ 2 + qd 3 ^ 2 * Real.cos (q 2) ^ 2))
lemma diskKineticEnergy_def (m R IA IT : ℝ) (q qd : Fin 5 → ℝ) : diskKineticEnergy m R IA IT q qd =
    (1 / 2) * m * (qd 0 ^ 2 + qd 1 ^ 2 + R ^ 2 * Real.sin (q 2) ^ 2 * qd 2 ^ 2) +
      (1 / 2) * (IA * (qd 4 - qd 3 * Real.sin (q 2)) ^ 2 +
        IT * (qd 2 ^ 2 + qd 3 ^ 2 * Real.cos (q 2) ^ 2)) := rfl

/-- Gravitational potential energy $V(q) = m g R \cos\theta$ of the falling rolling disk. -/
noncomputable def diskPotentialEnergy (m R g : ℝ) (q : Fin 5 → ℝ) : ℝ :=
  m * g * R * Real.cos (q 2)
lemma diskPotentialEnergy_def (m R g : ℝ) (q : Fin 5 → ℝ) :
    diskPotentialEnergy m R g q = m * g * R * Real.cos (q 2) := rfl

/-- Mechanical Lagrangian $L(q, \dot{q}) = T(q, \dot{q}) - V(q)$ of the falling rolling disk. -/
noncomputable def diskLagrangian (m R IA IT g : ℝ) (q qd : Fin 5 → ℝ) : ℝ :=
  diskKineticEnergy m R IA IT q qd - diskPotentialEnergy m R g q
lemma diskLagrangian_def (m R IA IT g : ℝ) (q qd : Fin 5 → ℝ) :
    diskLagrangian m R IA IT g q qd =
      diskKineticEnergy m R IA IT q qd - diskPotentialEnergy m R g q := rfl
@[simp, grind =] lemma diskLagrangian_apply (m R IA IT g : ℝ) (q qd : Fin 5 → ℝ) :
    diskLagrangian m R IA IT g q qd =
      (1 / 2) * m * (qd 0 ^ 2 + qd 1 ^ 2 + R ^ 2 * Real.sin (q 2) ^ 2 * qd 2 ^ 2) +
        (1 / 2) * (IA * (qd 4 - qd 3 * Real.sin (q 2)) ^ 2 +
          IT * (qd 2 ^ 2 + qd 3 ^ 2 * Real.cos (q 2) ^ 2)) - m * g * R * Real.cos (q 2) := rfl

/-- Contact-type Herglotz Lagrangian incorporating Rayleigh dissipation and generalized forcing. -/
noncomputable def diskHerglotzLagrangian (m R IA IT g α : ℝ) (F : ℝ → Fin 5 → ℝ) (t : ℝ)
    (q qd : Fin 5 → ℝ) (z : ℝ) : ℝ :=
  diskLagrangian m R IA IT g q qd - α * z + ∑ i : Fin 5, F t i * q i
lemma diskHerglotzLagrangian_def (m R IA IT g α : ℝ) (F : ℝ → Fin 5 → ℝ) (t : ℝ)
    (q qd : Fin 5 → ℝ) (z : ℝ) : diskHerglotzLagrangian m R IA IT g α F t q qd z =
      diskLagrangian m R IA IT g q qd - α * z + ∑ i : Fin 5, F t i * q i := rfl
@[simp, grind =] lemma diskHerglotzLagrangian_apply (m R IA IT g α : ℝ) (F : ℝ → Fin 5 → ℝ)
    (t : ℝ) (q qd : Fin 5 → ℝ) (z : ℝ) : diskHerglotzLagrangian m R IA IT g α F t q qd z =
      diskLagrangian m R IA IT g q qd - α * z + ∑ i : Fin 5, F t i * q i := rfl

/-- Three-dimensional rigid-body derivation of `diskLagrangian`: along any differentiable curve
`q : ℝ → Fin 5 → ℝ`, `diskLagrangian` equals translational kinetic energy
$\frac{1}{2} m \|\dot{r}_{\mathrm{cm}}\|_2^2$ plus principal-axis rotational kinetic energy minus
gravitational potential energy $m g Z_{\mathrm{cm}}$. -/
theorem diskLagrangian_eq_rigidBody3D (m R IA IT g : ℝ) {q : ℝ → Fin 5 → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) :
    diskLagrangian m R IA IT g (q t) (deriv q t) =
      (1 / 2) * m * ‖WithLp.toLp 2 (deriv (diskCenter3D R ∘ q) t)‖ ^ 2 + (1 / 2) *
        (IA * diskAngularVelocity (q t 2) (deriv (fun τ ↦ q τ 2) t) (deriv (fun τ ↦ q τ 3) t)
            (deriv (fun τ ↦ q τ 4) t) 0 ^ 2 +
          IT * (diskAngularVelocity (q t 2) (deriv (fun τ ↦ q τ 2) t) (deriv (fun τ ↦ q τ 3) t)
              (deriv (fun τ ↦ q τ 4) t) 1 ^ 2 +
            diskAngularVelocity (q t 2) (deriv (fun τ ↦ q τ 2) t) (deriv (fun τ ↦ q τ 3) t)
              (deriv (fun τ ↦ q τ 4) t) 2 ^ 2)) - m * g * diskCenter3D R (q t) 2 := by
  have hcoord (i : Fin 5) : deriv (fun τ ↦ q τ i) t = deriv q t i :=
    (hasDerivAt_pi.mp hq.hasDerivAt i).deriv
  rw [PiLp.norm_sq_eq_of_L2, (hasDerivAt_diskCenter3D_comp R hq).deriv]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, diskLagrangian_apply,
    diskAngularVelocity_apply, diskCenter3D_apply, hcoord]; dsimp; ring

end RigidBodyKinematics

/-! ### 2. Linear Nonholonomic Constraint Matrix and Global Kernel Basis -/

section ConstraintMatrixAndKernel

/-- Homogeneous linear velocity constraint matrix $A(q) \in \mathbb{R}^{2 \times 5}$ encoding the
rolling-without-slipping conditions $A(q) \dot{q} = 0$. -/
noncomputable def diskConstraintMatrix (R : ℝ) (q : Fin 5 → ℝ) : Matrix (Fin 2) (Fin 5) ℝ :=
  Matrix.of fun r i ↦
    ![![1, 0, R * Real.cos (q 2) * Real.sin (q 3), R * Real.sin (q 2) * Real.cos (q 3),
        -R * Real.cos (q 3)] i,
      ![0, 1, -R * Real.cos (q 2) * Real.cos (q 3), R * Real.sin (q 2) * Real.sin (q 3),
        -R * Real.sin (q 3)] i] r
lemma diskConstraintMatrix_def (R : ℝ) (q : Fin 5 → ℝ) : diskConstraintMatrix R q =
    Matrix.of fun r i ↦
      ![![1, 0, R * Real.cos (q 2) * Real.sin (q 3), R * Real.sin (q 2) * Real.cos (q 3),
          -R * Real.cos (q 3)] i,
        ![0, 1, -R * Real.cos (q 2) * Real.cos (q 3), R * Real.sin (q 2) * Real.sin (q 3),
          -R * Real.sin (q 3)] i] r := rfl
@[simp, grind =] lemma diskConstraintMatrix_zero (R : ℝ) (q : Fin 5 → ℝ) (i : Fin 5) :
    diskConstraintMatrix R q 0 i = ![1, 0, R * Real.cos (q 2) * Real.sin (q 3),
      R * Real.sin (q 2) * Real.cos (q 3), -R * Real.cos (q 3)] i := rfl
@[simp, grind =] lemma diskConstraintMatrix_one (R : ℝ) (q : Fin 5 → ℝ) (i : Fin 5) :
    diskConstraintMatrix R q 1 i = ![0, 1, -R * Real.cos (q 2) * Real.cos (q 3),
      R * Real.sin (q 2) * Real.sin (q 3), -R * Real.sin (q 3)] i := rfl
@[simp, grind =] lemma mulVec_diskConstraintMatrix_zero (R : ℝ) (q v : Fin 5 → ℝ) :
    (diskConstraintMatrix R q).mulVec v 0 = v 0 + R * Real.cos (q 2) * Real.sin (q 3) * v 2 +
      R * Real.sin (q 2) * Real.cos (q 3) * v 3 - R * Real.cos (q 3) * v 4 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, diskConstraintMatrix_zero]; dsimp; ring
@[simp, grind =] lemma mulVec_diskConstraintMatrix_one (R : ℝ) (q v : Fin 5 → ℝ) :
    (diskConstraintMatrix R q).mulVec v 1 = v 1 - R * Real.cos (q 2) * Real.cos (q 3) * v 2 +
      R * Real.sin (q 2) * Real.sin (q 3) * v 3 - R * Real.sin (q 3) * v 4 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, diskConstraintMatrix_one]; dsimp; ring

/-- Pure-spin basis vector of `ker (diskConstraintMatrix R q)`. -/
noncomputable def diskKerPsi (R : ℝ) (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![R * Real.cos (q 3), R * Real.sin (q 3), 0, 0, 1]
lemma diskKerPsi_def (R : ℝ) (q : Fin 5 → ℝ) :
    diskKerPsi R q = ![R * Real.cos (q 3), R * Real.sin (q 3), 0, 0, 1] := rfl
@[simp, grind =] lemma diskKerPsi_apply (R : ℝ) (q : Fin 5 → ℝ) (i : Fin 5) :
    diskKerPsi R q i = ![R * Real.cos (q 3), R * Real.sin (q 3), 0, 0, 1] i := rfl

/-- Pure-inclination basis vector of `ker (diskConstraintMatrix R q)`. -/
noncomputable def diskKerTheta (R : ℝ) (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![-R * Real.cos (q 2) * Real.sin (q 3), R * Real.cos (q 2) * Real.cos (q 3), 1, 0, 0]
lemma diskKerTheta_def (R : ℝ) (q : Fin 5 → ℝ) : diskKerTheta R q =
    ![-R * Real.cos (q 2) * Real.sin (q 3), R * Real.cos (q 2) * Real.cos (q 3), 1, 0, 0] := rfl
@[simp, grind =] lemma diskKerTheta_apply (R : ℝ) (q : Fin 5 → ℝ) (i : Fin 5) :
    diskKerTheta R q i =
      ![-R * Real.cos (q 2) * Real.sin (q 3), R * Real.cos (q 2) * Real.cos (q 3), 1, 0, 0] i := rfl

/-- Pure-precession basis vector of `ker (diskConstraintMatrix R q)`. -/
noncomputable def diskKerPhi (R : ℝ) (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![-R * Real.sin (q 2) * Real.cos (q 3), -R * Real.sin (q 2) * Real.sin (q 3), 0, 1, 0]
lemma diskKerPhi_def (R : ℝ) (q : Fin 5 → ℝ) : diskKerPhi R q =
    ![-R * Real.sin (q 2) * Real.cos (q 3), -R * Real.sin (q 2) * Real.sin (q 3), 0, 1, 0] := rfl
@[simp, grind =] lemma diskKerPhi_apply (R : ℝ) (q : Fin 5 → ℝ) (i : Fin 5) : diskKerPhi R q i =
    ![-R * Real.sin (q 2) * Real.cos (q 3), -R * Real.sin (q 2) * Real.sin (q 3), 0, 1, 0] i := rfl

@[simp, grind =] lemma mulVec_diskConstraintMatrix_diskKerPsi (R : ℝ) (q : Fin 5 → ℝ) :
    (diskConstraintMatrix R q).mulVec (diskKerPsi R q) = 0 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Pi.zero_apply, mulVec_diskConstraintMatrix_zero, mulVec_diskConstraintMatrix_one,
    diskKerPsi_apply]; dsimp; exact ⟨by ring, by ring⟩
@[simp, grind =] lemma mulVec_diskConstraintMatrix_diskKerTheta (R : ℝ) (q : Fin 5 → ℝ) :
    (diskConstraintMatrix R q).mulVec (diskKerTheta R q) = 0 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Pi.zero_apply, mulVec_diskConstraintMatrix_zero, mulVec_diskConstraintMatrix_one,
    diskKerTheta_apply]; dsimp; exact ⟨by ring, by ring⟩
@[simp, grind =] lemma mulVec_diskConstraintMatrix_diskKerPhi (R : ℝ) (q : Fin 5 → ℝ) :
    (diskConstraintMatrix R q).mulVec (diskKerPhi R q) = 0 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Pi.zero_apply, mulVec_diskConstraintMatrix_zero, mulVec_diskConstraintMatrix_one,
    diskKerPhi_apply]; dsimp; exact ⟨by ring, by ring⟩

/-- Closed-form Gram determinant of `diskConstraintMatrix R q`: independent of $\phi = q_3$ and
bounded below by $1$ everywhere. -/
theorem det_diskConstraintMatrix_mul_transpose (R : ℝ) (q : Fin 5 → ℝ) :
    (diskConstraintMatrix R q * (diskConstraintMatrix R q)ᵀ).det =
      (1 + R ^ 2 * Real.cos (q 2) ^ 2) * (1 + R ^ 2 * (1 + Real.sin (q 2) ^ 2)) := by
  have hθ := Real.sin_sq_add_cos_sq (q 2); have hφ := Real.sin_sq_add_cos_sq (q 3)
  rw [Matrix.det_fin_two]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five]
  dsimp [diskConstraintMatrix_def]; grind

/-- Unconditional full row rank of `diskConstraintMatrix R q`. -/
theorem isUnit_det_diskConstraintMatrix_mul_transpose (R : ℝ) (q : Fin 5 → ℝ) :
    IsUnit (diskConstraintMatrix R q * (diskConstraintMatrix R q)ᵀ).det :=
  isUnit_iff_ne_zero.mpr (ne_of_gt (by rw [det_diskConstraintMatrix_mul_transpose]; positivity))

/-- Decomposition of every admissible velocity `v ∈ ker (diskConstraintMatrix R q)` in the basis
`(diskKerPsi R q, diskKerTheta R q, diskKerPhi R q)`. -/
theorem mulVec_diskConstraintMatrix_eq_zero_iff (R : ℝ) (q v : Fin 5 → ℝ) :
    (diskConstraintMatrix R q).mulVec v = 0 ↔
      v = v 4 • diskKerPsi R q + v 2 • diskKerTheta R q + v 3 • diskKerPhi R q := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have h0 := congrFun hv 0; have h1 := congrFun hv 1
    rw [Pi.zero_apply, mulVec_diskConstraintMatrix_zero] at h0
    rw [Pi.zero_apply, mulVec_diskConstraintMatrix_one] at h1
    rw [funext_iff, forall_fin5]; dsimp [diskKerPsi_def, diskKerTheta_def, diskKerPhi_def]
    exact ⟨by linarith, by linarith, by ring, by ring, by ring⟩
  · rw [hv, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, mulVec_diskConstraintMatrix_diskKerPsi,
      mulVec_diskConstraintMatrix_diskKerTheta, mulVec_diskConstraintMatrix_diskKerPhi]; simp

/-- Multiplier elimination for the falling disk: `w` lies in the column space of
`(diskConstraintMatrix R q)ᵀ` if and only if `w` annihilates `diskKerPsi R q`, `diskKerTheta R q`,
and `diskKerPhi R q`. -/
theorem diskKerBasis_iff (R : ℝ) (q w : Fin 5 → ℝ) :
    (∃ lam : Fin 2 → ℝ, w = (diskConstraintMatrix R q)ᵀ.mulVec lam) ↔
      (∑ i : Fin 5, w i * diskKerPsi R q i = 0 ∧
        ∑ i : Fin 5, w i * diskKerTheta R q i = 0 ∧
        ∑ i : Fin 5, w i * diskKerPhi R q i = 0) := by
  rw [exists_transpose_mulVec_iff_forall_mulVec_eq_zero]
  refine ⟨fun hann ↦ ⟨hann _ (mulVec_diskConstraintMatrix_diskKerPsi R q),
    hann _ (mulVec_diskConstraintMatrix_diskKerTheta R q),
    hann _ (mulVec_diskConstraintMatrix_diskKerPhi R q)⟩, fun ⟨hψ, hθ, hφ⟩ v hv ↦ ?_⟩
  rw [mulVec_diskConstraintMatrix_eq_zero_iff] at hv
  have hexpand : ∑ i : Fin 5, w i * v i = v 4 * (∑ i : Fin 5, w i * diskKerPsi R q i) +
      v 2 * (∑ i : Fin 5, w i * diskKerTheta R q i) +
      v 3 * (∑ i : Fin 5, w i * diskKerPhi R q i) := by
    conv_lhs => rw [hv]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexpand, hψ, hθ, hφ]; ring

end ConstraintMatrixAndKernel

/-! ### 3. Steady Circular Motion Characterization and Experiment 4 Discrepancy Analysis -/

section SteadyCircularMotion

private lemma contDiff_diskLagrangian (m R IA IT g : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (diskLagrangian m R IA IT g)) := by
  have hq : ∀ i : Fin 5, ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × (Fin 5 → ℝ) ↦ p.1 i) :=
    fun i ↦ contDiff_pi.mp contDiff_fst i
  have hv : ∀ i : Fin 5, ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × (Fin 5 → ℝ) ↦ p.2 i) :=
    fun i ↦ contDiff_pi.mp contDiff_snd i
  change ContDiff ℝ ∞ (fun p : (Fin 5 → ℝ) × (Fin 5 → ℝ) ↦
    (1 / 2) * m * (p.2 0 ^ 2 + p.2 1 ^ 2 + R ^ 2 * Real.sin (p.1 2) ^ 2 * p.2 2 ^ 2) +
      (1 / 2) * (IA * (p.2 4 - p.2 3 * Real.sin (p.1 2)) ^ 2 +
        IT * (p.2 2 ^ 2 + p.2 3 ^ 2 * Real.cos (p.1 2) ^ 2)) - m * g * R * Real.cos (p.1 2))
  fun_prop

private def mat25Equiv : Matrix (Fin 2) (Fin 5) ℝ ≃ₗᵢ[ℝ] (Fin 2 → Fin 5 → ℝ) :=
  { toFun := fun M i j ↦ M i j, invFun := Matrix.of, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    norm_map' := fun _ ↦ rfl }

private lemma contDiff_diskConstraintMatrix (R : ℝ) :
    ContDiff ℝ 1 (diskConstraintMatrix R) := by
  have hcd : ∀ r i, ContDiff ℝ 1 (fun q : Fin 5 → ℝ ↦ diskConstraintMatrix R q r i) := fun r i ↦ by
    have h2 : ContDiff ℝ 1 (fun q : Fin 5 → ℝ ↦ q 2) := contDiff_pi.mp contDiff_id 2
    have h3 : ContDiff ℝ 1 (fun q : Fin 5 → ℝ ↦ q 3) := contDiff_pi.mp contDiff_id 3
    fin_cases r <;> fin_cases i <;> (dsimp [diskConstraintMatrix_def]; fun_prop)
  exact mat25Equiv.toContinuousLinearEquiv.comp_contDiff_iff.mp
    (contDiff_pi.mpr fun r ↦ contDiff_pi.mpr fun i ↦ hcd r i)

private lemma deriv_quad_update (m R IA IT g : ℝ) (q qd : Fin 5 → ℝ) (i : Fin 5) (a b : ℝ)
    (h : ∀ v, diskLagrangian m R IA IT g q (Function.update qd i v) =
      a * v ^ 2 + b * v + diskLagrangian m R IA IT g q (Function.update qd i 0)) :
    deriv (fun v ↦ diskLagrangian m R IA IT g q (Function.update qd i v)) (qd i) =
      2 * a * qd i + b := by
  have hv : HasDerivAt (fun v : ℝ ↦ v) 1 (qd i) := hasDerivAt_id' (qd i)
  rw [funext h]; refine HasDerivAt.deriv ?_
  convert (((hv.fun_pow 2).const_mul a).add (hv.const_mul b)).add_const _ using 1; ring

private lemma deriv_diskLagrangian_vel (m R IA IT g : ℝ) (q qd : Fin 5 → ℝ) (i : Fin 5) :
    deriv (fun v ↦ diskLagrangian m R IA IT g q (Function.update qd i v)) (qd i) =
      ![m * qd 0, m * qd 1, (m * R ^ 2 * Real.sin (q 2) ^ 2 + IT) * qd 2,
        (IA * Real.sin (q 2) ^ 2 + IT * Real.cos (q 2) ^ 2) * qd 3 - IA * Real.sin (q 2) * qd 4,
        IA * (qd 4 - qd 3 * Real.sin (q 2))] i := by
  revert i; rw [forall_fin5]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (deriv_quad_update m R IA IT g q qd 0 ((1 / 2) * m) 0
      fun v ↦ by dsimp [diskLagrangian_apply, Function.update]; ring).trans (by dsimp; ring)
  · exact (deriv_quad_update m R IA IT g q qd 1 ((1 / 2) * m) 0
      fun v ↦ by dsimp [diskLagrangian_apply, Function.update]; ring).trans (by dsimp; ring)
  · exact (deriv_quad_update m R IA IT g q qd 2 ((1 / 2) * (m * R ^ 2 * Real.sin (q 2) ^ 2 + IT)) 0
      fun v ↦ by dsimp [diskLagrangian_apply, Function.update]; ring).trans (by dsimp; ring)
  · exact (deriv_quad_update m R IA IT g q qd 3
      ((1 / 2) * (IA * Real.sin (q 2) ^ 2 + IT * Real.cos (q 2) ^ 2)) (-IA * Real.sin (q 2) * qd 4)
      fun v ↦ by dsimp [diskLagrangian_apply, Function.update]; ring).trans (by dsimp; ring)
  · exact (deriv_quad_update m R IA IT g q qd 4 ((1 / 2) * IA) (-IA * qd 3 * Real.sin (q 2))
      fun v ↦ by dsimp [diskLagrangian_apply, Function.update]; ring).trans (by dsimp; ring)

private lemma deriv_diskLagrangian_pos_zero {m R IA IT g : ℝ} (q qd : Fin 5 → ℝ) {i : Fin 5}
    (hi : i ≠ 2) :
    deriv (fun x ↦ diskLagrangian m R IA IT g (Function.update q i x) qd) (q i) = 0 := by
  have hc : (fun x ↦ diskLagrangian m R IA IT g (Function.update q i x) qd) =
      fun _ ↦ diskLagrangian m R IA IT g q qd :=
    funext fun x ↦ by simp only [diskLagrangian_apply, Function.update_of_ne hi.symm]
  rw [hc, deriv_const]

private lemma lagrangianDv_diskLagrangian (m R IA IT g : ℝ) (q qd : Fin 5 → ℝ) (i : Fin 5) :
    lagrangianDv (Function.uncurry (diskLagrangian m R IA IT g)) q qd i =
      ![m * qd 0, m * qd 1, (m * R ^ 2 * Real.sin (q 2) ^ 2 + IT) * qd 2,
        (IA * Real.sin (q 2) ^ 2 + IT * Real.cos (q 2) ^ 2) * qd 3 - IA * Real.sin (q 2) * qd 4,
        IA * (qd 4 - qd 3 * Real.sin (q 2))] i := by
  rw [lagrangianDv_eq_deriv_update i
    ((contDiff_diskLagrangian m R IA IT g).differentiable (by simp) (q, qd))]
  exact deriv_diskLagrangian_vel m R IA IT g q qd i

private lemma lagrangianDq_diskLagrangian_of_ne_two {m R IA IT g : ℝ} (q qd : Fin 5 → ℝ)
    {i : Fin 5} (hi : i ≠ 2) :
    lagrangianDq (Function.uncurry (diskLagrangian m R IA IT g)) q qd i = 0 := by
  rw [lagrangianDq_eq_deriv_update i
    ((contDiff_diskLagrangian m R IA IT g).differentiable (by simp) (q, qd))]
  exact deriv_diskLagrangian_pos_zero q qd hi

/-- Steady circular rolling trajectory at constant inclination $\theta_0$, precession rate
$\dot{\phi}_0$, and spin rate $\dot{\psi}_0$. -/
noncomputable def diskSteadyCircularPath (R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀ : ℝ) (t : ℝ) : Fin 5 → ℝ :=
  let v₀ := R * (ψd₀ - φd₀ * Real.sin θ₀)
  ![X₀ + (v₀ / φd₀) * Real.sin (φ₀ + φd₀ * t), Y₀ - (v₀ / φd₀) * Real.cos (φ₀ + φd₀ * t),
    θ₀, φ₀ + φd₀ * t, ψ₀ + ψd₀ * t]
lemma diskSteadyCircularPath_def (R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀ : ℝ) (t : ℝ) :
    diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀ t =
      ![X₀ + (R * (ψd₀ - φd₀ * Real.sin θ₀) / φd₀) * Real.sin (φ₀ + φd₀ * t),
        Y₀ - (R * (ψd₀ - φd₀ * Real.sin θ₀) / φd₀) * Real.cos (φ₀ + φd₀ * t),
        θ₀, φ₀ + φd₀ * t, ψ₀ + ψd₀ * t] := rfl

private lemma contDiff_diskSteadyCircularPath (R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀ : ℝ) :
    ContDiff ℝ 2 (diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀) :=
  contDiff_pi.mpr fun i ↦ by fin_cases i <;> (dsimp [diskSteadyCircularPath_def]; fun_prop)

private lemma hasDerivAt_diskSteadyCircularPath (R X₀ Y₀ θ₀ φ₀ ψ₀ : ℝ) {φd₀ : ℝ}
    (hφd : φd₀ ≠ 0) (ψd₀ t : ℝ) :
    HasDerivAt (diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀)
      ![R * (ψd₀ - φd₀ * Real.sin θ₀) * Real.cos (φ₀ + φd₀ * t),
        R * (ψd₀ - φd₀ * Real.sin θ₀) * Real.sin (φ₀ + φd₀ * t), 0, φd₀, ψd₀] t := by
  have hlinφ : HasDerivAt (fun τ ↦ φ₀ + φd₀ * τ) φd₀ t := by
    simpa using ((hasDerivAt_id t).const_mul φd₀).const_add φ₀
  have hlinψ : HasDerivAt (fun τ ↦ ψ₀ + ψd₀ * τ) ψd₀ t := by
    simpa using ((hasDerivAt_id t).const_mul ψd₀).const_add ψ₀
  rw [hasDerivAt_pi, forall_fin5]; dsimp [diskSteadyCircularPath_def]
  refine ⟨?_, ?_, hasDerivAt_const t θ₀, hlinφ, hlinψ⟩
  · convert (hlinφ.sin.const_mul (R * (ψd₀ - φd₀ * Real.sin θ₀) / φd₀)).const_add X₀ using 1
    field_simp [hφd]
  · convert (hlinφ.cos.const_mul (R * (ψd₀ - φd₀ * Real.sin θ₀) / φd₀)).const_sub Y₀ using 1
    field_simp [hφd]

/-- Velocity vector of `diskSteadyCircularPath` when `φd₀ ≠ 0`. -/
theorem deriv_diskSteadyCircularPath (R X₀ Y₀ θ₀ φ₀ ψ₀ : ℝ) {φd₀ : ℝ}
    (hφd : φd₀ ≠ 0) (ψd₀ t : ℝ) :
    deriv (diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀) t =
      ![R * (ψd₀ - φd₀ * Real.sin θ₀) * Real.cos (φ₀ + φd₀ * t),
        R * (ψd₀ - φd₀ * Real.sin θ₀) * Real.sin (φ₀ + φd₀ * t), 0, φd₀, ψd₀] :=
  (hasDerivAt_diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ hφd ψd₀ t).deriv

/-- Every `diskSteadyCircularPath` with `φd₀ ≠ 0` satisfies the non-slipping velocity constraint
for all `t : ℝ`. -/
theorem mulVec_diskConstraintMatrix_deriv_diskSteadyCircularPath (R X₀ Y₀ θ₀ φ₀ ψ₀ : ℝ)
    {φd₀ : ℝ} (hφd : φd₀ ≠ 0) (ψd₀ t : ℝ) :
    (diskConstraintMatrix R (diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀ t)).mulVec
      (deriv (diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀) t) = 0 := by
  rw [deriv_diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ hφd ψd₀ t, funext_iff, Fin.forall_fin_two]
  simp only [Pi.zero_apply, mulVec_diskConstraintMatrix_zero, mulVec_diskConstraintMatrix_one]
  dsimp [diskSteadyCircularPath_def]; exact ⟨by ring, by ring⟩

/-- Explicit evaluation of `continuousForcedELResidual` of `diskLagrangian` (with zero external
force) along `diskSteadyCircularPath` for `φd₀ ≠ 0`. -/
theorem continuousForcedELResidual_diskSteadyCircularPath
    (m R IA IT g X₀ Y₀ θ₀ φ₀ ψ₀ : ℝ) {φd₀ : ℝ} (hφd : φd₀ ≠ 0) (ψd₀ t : ℝ) :
    continuousForcedELResidual (Function.uncurry (diskLagrangian m R IA IT g)) 0
        (diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀) t =
      ![-m * R * (ψd₀ - φd₀ * Real.sin θ₀) * φd₀ * Real.sin (φ₀ + φd₀ * t),
        m * R * (ψd₀ - φd₀ * Real.sin θ₀) * φd₀ * Real.cos (φ₀ + φd₀ * t),
        IA * Real.cos θ₀ * φd₀ * (ψd₀ - φd₀ * Real.sin θ₀) +
          IT * Real.cos θ₀ * Real.sin θ₀ * φd₀ ^ 2 - m * g * R * Real.sin θ₀, 0, 0] := by
  let q := diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀
  have hqd (τ : ℝ) : deriv q τ = ![R * (ψd₀ - φd₀ * Real.sin θ₀) * Real.cos (φ₀ + φd₀ * τ),
      R * (ψd₀ - φd₀ * Real.sin θ₀) * Real.sin (φ₀ + φd₀ * τ), 0, φd₀, ψd₀] :=
    deriv_diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ hφd ψd₀ τ
  have hq2 (τ : ℝ) : q τ 2 = θ₀ := rfl
  have hlinφ : HasDerivAt (fun τ ↦ φ₀ + φd₀ * τ) φd₀ t := by
    simpa using ((hasDerivAt_id t).const_mul φd₀).const_add φ₀
  change continuousForcedELResidual (Function.uncurry (diskLagrangian m R IA IT g)) 0 q t = _
  rw [funext_iff, forall_fin5]
  simp only [continuousForcedELResidual_def, Pi.zero_apply, sub_zero, lagrangianDv_diskLagrangian,
    hqd, hq2]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [lagrangianDq_diskLagrangian_of_ne_two (q t) _ (by decide), sub_zero]
    refine HasDerivAt.deriv ?_
    convert hlinφ.cos.const_mul (m * (R * (ψd₀ - φd₀ * Real.sin θ₀))) using 1
    · funext τ; ring
    · ring
  · rw [lagrangianDq_diskLagrangian_of_ne_two (q t) _ (by decide), sub_zero]
    refine HasDerivAt.deriv ?_
    convert hlinφ.sin.const_mul (m * (R * (ψd₀ - φd₀ * Real.sin θ₀))) using 1
    · funext τ; ring
    · ring
  · rw [lagrangianDq_eq_deriv_update (2 : Fin 5)
      ((contDiff_diskLagrangian m R IA IT g).differentiable (by simp) _), hq2 t]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Function.uncurry]
    simp only [mul_zero, deriv_const, zero_sub, neg_eq_iff_eq_neg]
    have hsin := Real.hasDerivAt_sin θ₀; have hcos := Real.hasDerivAt_cos θ₀
    have ha := (((hsin.const_mul φd₀).const_sub ψd₀).fun_pow 2).const_mul ((1 / 2) * IA)
    have hb := (hcos.fun_pow 2).const_mul ((1 / 2) * IT * φd₀ ^ 2)
    refine HasDerivAt.deriv ?_
    convert ((ha.add hb).add_const ((1 / 2) * m * ((R * (ψd₀ - φd₀ * Real.sin θ₀) *
        Real.cos (φ₀ + φd₀ * t)) ^ 2 + (R * (ψd₀ - φd₀ * Real.sin θ₀) *
        Real.sin (φ₀ + φd₀ * t)) ^ 2))).sub (hcos.const_mul (m * g * R)) using 1
    · funext x; dsimp [diskLagrangian_apply, Function.update]; ring
    · ring
  · rw [deriv_const, lagrangianDq_diskLagrangian_of_ne_two (q t) _ (by decide), sub_zero]
  · rw [deriv_const, lagrangianDq_diskLagrangian_of_ne_two (q t) _ (by decide), sub_zero]

private lemma exists_diskMultiplier_sum_iff (R : ℝ) (q w : Fin 5 → ℝ) :
    (∃ lam : Fin 2 → ℝ, ∀ i : Fin 5, w i = ∑ j : Fin 2, lam j * diskConstraintMatrix R q j i) ↔
      (∃ lam : Fin 2 → ℝ, w = (diskConstraintMatrix R q)ᵀ.mulVec lam) :=
  exists_congr fun lam ↦ by
    rw [funext_iff]
    exact forall_congr' fun i ↦ by simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Sharp necessary and sufficient condition for `diskSteadyCircularPath` (with `φd₀ ≠ 0`) to solve
`IsContinuousNonholonomicEL` for the conservative falling rolling disk on `[t₀, tf]` (`t₀ ≤ tf`). -/
theorem isSteadyCircularSolution_disk_iff (m R IA IT g X₀ Y₀ θ₀ φ₀ ψ₀ : ℝ) {φd₀ : ℝ}
    (hφd : φd₀ ≠ 0) (ψd₀ : ℝ) {t₀ tf : ℝ} (ht : t₀ ≤ tf) :
    IsContinuousNonholonomicEL (Function.uncurry (diskLagrangian m R IA IT g)) 0
        (diskConstraintMatrix R) 0 t₀ tf
        (diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀) ↔
      (IT - IA - m * R ^ 2) * Real.cos θ₀ * Real.sin θ₀ * φd₀ ^ 2 +
        (IA + m * R ^ 2) * Real.cos θ₀ * φd₀ * ψd₀ - m * g * R * Real.sin θ₀ = 0 := by
  let q := diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀
  let L := Function.uncurry (diskLagrangian m R IA IT g)
  have hpair (t : ℝ) :
      (∑ i : Fin 5, continuousForcedELResidual L 0 q t i * diskKerPsi R (q t) i = 0 ∧
        ∑ i : Fin 5, continuousForcedELResidual L 0 q t i * diskKerTheta R (q t) i = 0 ∧
        ∑ i : Fin 5, continuousForcedELResidual L 0 q t i * diskKerPhi R (q t) i = 0) ↔
      (IT - IA - m * R ^ 2) * Real.cos θ₀ * Real.sin θ₀ * φd₀ ^ 2 +
        (IA + m * R ^ 2) * Real.cos θ₀ * φd₀ * ψd₀ - m * g * R * Real.sin θ₀ = 0 := by
    have hsφ := Real.sin_sq_add_cos_sq (φ₀ + φd₀ * t)
    rw [continuousForcedELResidual_diskSteadyCircularPath m R IA IT g X₀ Y₀ θ₀ φ₀ ψ₀ hφd ψd₀ t]
    simp only [Fin.sum_univ_five]
    dsimp [q, diskSteadyCircularPath_def, diskKerPsi_def, diskKerTheta_def, diskKerPhi_def]; grind
  refine ⟨fun ⟨_, hel⟩ ↦ ?_, fun hbal ↦ ⟨fun t _ ↦ by
      simp [mulVec_diskConstraintMatrix_deriv_diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ hφd ψd₀ t],
    fun t _ ↦ (exists_diskMultiplier_sum_iff R (q t) _).mpr
      ((diskKerBasis_iff R (q t) _).mpr ((hpair t).mpr hbal))⟩⟩
  exact (hpair t₀).mp ((diskKerBasis_iff R (q t₀) _).mp
    ((exists_diskMultiplier_sum_iff R (q t₀) _).mp (hel t₀ ⟨le_rfl, ht⟩)))

/-- Variational characterization of steady circular rolling via
`IsContinuousLagrangeDAlembertStationary` on `[t₀, tf]` (`t₀ < tf`). -/
theorem isSteadyCircularLagrangeDAlembert_disk_iff (m R IA IT g X₀ Y₀ θ₀ φ₀ ψ₀ : ℝ) {φd₀ : ℝ}
    (hφd : φd₀ ≠ 0) (ψd₀ : ℝ) {t₀ tf : ℝ} (ht : t₀ < tf) :
    IsContinuousLagrangeDAlembertStationary (Function.uncurry (diskLagrangian m R IA IT g)) 0
        (diskConstraintMatrix R) 0 t₀ tf
        (diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀) ↔
      (IT - IA - m * R ^ 2) * Real.cos θ₀ * Real.sin θ₀ * φd₀ ^ 2 +
        (IA + m * R ^ 2) * Real.cos θ₀ * φd₀ * ψd₀ - m * g * R * Real.sin θ₀ = 0 := by
  rw [isStationary_lagrangeDAlembert_iff ht ((contDiff_diskLagrangian m R IA IT g).of_le (by simp))
      continuous_zero (contDiff_diskConstraintMatrix R)
      (contDiff_diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀)
      (fun t _ ↦ isUnit_det_diskConstraintMatrix_mul_transpose R _),
    isSteadyCircularSolution_disk_iff m R IA IT g X₀ Y₀ θ₀ φ₀ ψ₀ hφd ψd₀ ht.le]

/-- Tangent-form steady circular motion characterization valid whenever `Real.cos θ₀ ≠ 0`. -/
theorem isSteadyCircularSolution_disk_tan_iff (m R IA IT g X₀ Y₀ : ℝ) {θ₀ : ℝ}
    (hcos : Real.cos θ₀ ≠ 0) (φ₀ ψ₀ : ℝ) {φd₀ : ℝ} (hφd : φd₀ ≠ 0) (ψd₀ : ℝ)
    {t₀ tf : ℝ} (ht : t₀ ≤ tf) :
    IsContinuousNonholonomicEL (Function.uncurry (diskLagrangian m R IA IT g)) 0
        (diskConstraintMatrix R) 0 t₀ tf
        (diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀) ↔
      (IT - IA - m * R ^ 2) * Real.sin θ₀ * φd₀ ^ 2 +
        (IA + m * R ^ 2) * φd₀ * ψd₀ - m * g * R * Real.tan θ₀ = 0 := by
  rw [isSteadyCircularSolution_disk_iff m R IA IT g X₀ Y₀ θ₀ φ₀ ψ₀ hφd ψd₀ ht,
    Real.tan_eq_sin_div_cos]
  constructor <;> intro h
  · have hdiv : ((IT - IA - m * R ^ 2) * Real.cos θ₀ * Real.sin θ₀ * φd₀ ^ 2 +
        (IA + m * R ^ 2) * Real.cos θ₀ * φd₀ * ψd₀ - m * g * R * Real.sin θ₀) /
        Real.cos θ₀ = 0 := by rw [h, zero_div]
    field_simp [hcos] at hdiv ⊢; linarith
  · field_simp [hcos] at h; linarith

private lemma sin_cos_pi_div_nine_pos :
    0 < Real.sin (Real.pi / 9) ∧ 0 < Real.cos (Real.pi / 9) :=
  ⟨Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

/-- Positive instantiation on `m = 5`, `R = 1 / 2`, `IA = (1 / 2) * m * R ^ 2`,
`IT = (1 / 4) * m * R ^ 2`, `g = 981 / 100`, `θ₀ = 20 * Real.pi / 180`, and
`φd₀ = -3 * Real.pi / 10`: setting `ψd₀` via the repaired steady circular balance yields a
trajectory satisfying both `IsContinuousNonholonomicEL` and
`IsContinuousLagrangeDAlembertStationary` on any interval `[t₀, tf]` (`t₀ < tf`). -/
theorem isSteadyCircularSolution_experiment4_repaired (X₀ Y₀ φ₀ ψ₀ : ℝ) {t₀ tf : ℝ}
    (ht : t₀ < tf) :
    let m : ℝ := 5; let R : ℝ := 1 / 2
    let IA : ℝ := (1 / 2) * m * R ^ 2; let IT : ℝ := (1 / 4) * m * R ^ 2
    let g : ℝ := 981 / 100; let θ₀ : ℝ := 20 * Real.pi / 180; let φd₀ : ℝ := -3 * Real.pi / 10
    let ψd₀ : ℝ := (m * g * R * Real.tan θ₀ - (IT - IA - m * R ^ 2) * Real.sin θ₀ * φd₀ ^ 2) /
      ((IA + m * R ^ 2) * φd₀)
    IsContinuousNonholonomicEL (Function.uncurry (diskLagrangian m R IA IT g)) 0
        (diskConstraintMatrix R) 0 t₀ tf (diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀) ∧
      IsContinuousLagrangeDAlembertStationary (Function.uncurry (diskLagrangian m R IA IT g)) 0
        (diskConstraintMatrix R) 0 t₀ tf (diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀) := by
  intro m R IA IT g θ₀ φd₀ ψd₀
  have hcos : Real.cos θ₀ ≠ 0 := by
    rw [show θ₀ = Real.pi / 9 by simp only [θ₀]; ring]; exact ne_of_gt sin_cos_pi_div_nine_pos.2
  have hφd : φd₀ ≠ 0 := by simp only [φd₀]; linarith [Real.pi_pos]
  have hIAm : IA + m * R ^ 2 ≠ 0 := by norm_num [IA, m, R]
  have hel : IsContinuousNonholonomicEL (Function.uncurry (diskLagrangian m R IA IT g)) 0
      (diskConstraintMatrix R) 0 t₀ tf (diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀) := by
    rw [isSteadyCircularSolution_disk_tan_iff m R IA IT g X₀ Y₀ hcos φ₀ ψ₀ hφd ψd₀ ht.le]
    simp only [ψd₀]; field_simp [hIAm, hφd]; ring
  exact ⟨hel, (isStationary_lagrangeDAlembert_iff ht
    ((contDiff_diskLagrangian m R IA IT g).of_le (by simp)) continuous_zero
    (contDiff_diskConstraintMatrix R) (contDiff_diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀)
    (fun t _ ↦ isUnit_det_diskConstraintMatrix_mul_transpose R _)).mpr hel⟩

/-- Counterexample to the literal printed steady-circle display equation along
`diskSteadyCircularPath`: for any `m > 0`, `g > 0`, `R > 0`, evaluating the inclination `q t 2` and
its derivative `deriv (fun τ ↦ q τ 2) t` leaves `-m * g * R ≠ 0`. -/
theorem not_experiment4_printedEq_at_constantInclination
    {m R IA IT g : ℝ} (hm : 0 < m) (hg : 0 < g) (hR : 0 < R)
    (X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀ t : ℝ) :
    let q := diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀
    (IT - IA - m * R ^ 2) ^ 2 * Real.sin (q t 2) * (deriv (fun τ ↦ q τ 2) t) ^ 2 -
      (IA + m * R ^ 2) * Real.tan (q t 2) * (deriv (fun τ ↦ q τ 2) t) *
        (deriv (fun τ ↦ q τ 4) t) - m * g * R ≠ 0 := by
  intro q
  have hq2 : (fun τ ↦ q τ 2) = fun _ ↦ θ₀ := rfl
  rw [hq2, deriv_const]
  have hpos : 0 < m * g * R := by positivity
  linarith

/-- Counterexample on the exact physical parameters `m = 5`, `R = 1 / 2`,
`IA = (1 / 2) * m * R ^ 2`, `IT = (1 / 4) * m * R ^ 2`, `g = 981 / 100`,
`θ₀ = 20 * Real.pi / 180`, and `φd₀ = -3 * Real.pi / 10`: choosing the spin velocity `ψd₀_cap` via
the printed caption formula produces a circular path satisfying neither
`IsContinuousNonholonomicEL` nor `IsContinuousLagrangeDAlembertStationary` on `[t₀, tf]`
(`t₀ < tf`). -/
theorem not_isSteadyCircularSolution_experiment4_captionPsiDot (X₀ Y₀ φ₀ ψ₀ : ℝ) {t₀ tf : ℝ}
    (ht : t₀ < tf) :
    let m : ℝ := 5; let R : ℝ := 1 / 2
    let IA : ℝ := (1 / 2) * m * R ^ 2; let IT : ℝ := (1 / 4) * m * R ^ 2
    let g : ℝ := 981 / 100; let θ₀ : ℝ := 20 * Real.pi / 180; let φd₀ : ℝ := -3 * Real.pi / 10
    let ψd₀_cap : ℝ := ((IT - IA - m * R ^ 2) * Real.sin θ₀ * φd₀ ^ 2 - m * g * R) /
      ((IA + m * R ^ 2) * Real.tan θ₀ * φd₀)
    ¬ IsContinuousNonholonomicEL (Function.uncurry (diskLagrangian m R IA IT g)) 0
        (diskConstraintMatrix R) 0 t₀ tf (diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀_cap) ∧
      ¬ IsContinuousLagrangeDAlembertStationary (Function.uncurry (diskLagrangian m R IA IT g)) 0
        (diskConstraintMatrix R) 0 t₀ tf (diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀_cap) := by
  intro m R IA IT g θ₀ φd₀ ψd₀_cap
  have hθeq : θ₀ = Real.pi / 9 := by simp only [θ₀]; ring
  have hsin : 0 < Real.sin θ₀ := by rw [hθeq]; exact sin_cos_pi_div_nine_pos.1
  have hcos : 0 < Real.cos θ₀ := by rw [hθeq]; exact sin_cos_pi_div_nine_pos.2
  have htan : 0 < Real.tan θ₀ := by rw [Real.tan_eq_sin_div_cos]; positivity
  have hφd_neg : φd₀ < 0 := by simp only [φd₀]; linarith [Real.pi_pos]
  have hφd : φd₀ ≠ 0 := ne_of_lt hφd_neg
  have hnot_el : ¬ IsContinuousNonholonomicEL (Function.uncurry (diskLagrangian m R IA IT g)) 0
      (diskConstraintMatrix R) 0 t₀ tf (diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀_cap) := by
    rw [isSteadyCircularSolution_disk_tan_iff m R IA IT g X₀ Y₀ (ne_of_gt hcos) φ₀ ψ₀ hφd ψd₀_cap
      ht.le]
    have hφd_sq : 0 < φd₀ ^ 2 := sq_pos_of_ne_zero hφd
    have hIdiff : IT - IA - m * R ^ 2 = -25 / 16 := by norm_num [IT, IA, m, R]
    have hIsum : IA + m * R ^ 2 = 15 / 8 := by norm_num [IA, m, R]
    have hmgR : m * g * R = 981 / 40 := by norm_num [m, g, R]
    have hψ_pos : 0 < ψd₀_cap := div_pos_of_neg_of_neg (by rw [hIdiff, hmgR]; nlinarith)
      (by rw [hIsum]; nlinarith)
    have ht1 : (IT - IA - m * R ^ 2) * Real.sin θ₀ * φd₀ ^ 2 < 0 := by rw [hIdiff]; nlinarith
    have ht2 : (IA + m * R ^ 2) * φd₀ * ψd₀_cap < 0 := by rw [hIsum]; nlinarith
    have ht3 : -m * g * R * Real.tan θ₀ < 0 := by
      rw [show -m * g * R * Real.tan θ₀ = -(m * g * R) * Real.tan θ₀ by ring, hmgR]; linarith
    linarith
  exact ⟨hnot_el, fun hstat ↦ hnot_el ((isStationary_lagrangeDAlembert_iff ht
    ((contDiff_diskLagrangian m R IA IT g).of_le (by simp)) continuous_zero
    (contDiff_diskConstraintMatrix R) (contDiff_diskSteadyCircularPath R X₀ Y₀ θ₀ φ₀ ψ₀ φd₀ ψd₀_cap)
    (fun t _ ↦ isUnit_det_diskConstraintMatrix_mul_transpose R _)).mp hstat)⟩

end SteadyCircularMotion

end Papers.arxiv_2210_07388
