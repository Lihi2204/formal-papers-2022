module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Kaszás, Tiemo Pedergnana, George
   Haller, "The Objective Deformation Component of a Velocity Field", arXiv:2212.06617 (v1),
   https://arxiv.org/abs/2212.06617, DOI: https://doi.org/10.1016/j.euromechflu.2022.12.007.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2212_06617.Objectivity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Objectivization of Eulerian and Lagrangian Physical Fields

This module formalizes Section 3.3 of Kaszás, Pedergnana, and Haller (`arXiv:2212.06617v1`) on
canonical `Mathlib`, `TauCeti`, and `Papers.arxiv_2212_06617` carriers under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `velGrad`, `rateOfStrain`, `spinTensor`, `vecCurl`: Spatial velocity gradient
  $\nabla\mathbf{v}$, rate-of-strain tensor $\mathbf{S}$, spin tensor $\mathbf{W}$, and vorticity
  vector $\mathbf{w} = \nabla \times \mathbf{v}$.
- `rateOfStrain_deformationVel`: Preservation of the rate-of-strain tensor
  $\mathbf{S}_d = \mathbf{S}$ under passage to the deformation velocity $\mathbf{v}_d$
  (`eq:rate of strain preserved`).
- `ivd`, `ivd_deformationVel`: Preservation of the instantaneous vorticity deviation
  $\mathrm{IVD}_d = \mathrm{IVD}$.
- `kineticEnergy`, `enstrophy`, `helicity`, `deformationKineticEnergy`, `deformationEnstrophy`,
  `deformationHelicity`, `deformationMomentum`, `deformationAngularMomentum`: Pointwise and
  spatial-integral frame-indifference of Eulerian objectivized scalar, vector, and tensor fields
  (`eq:objectivized scalars`, `line 370`), together with co-moving frame identities
  (`kineticEnergy_comoving`, `enstrophy_comoving`, `helicity_comoving`).
- `turbulentKineticEnergy`, `exists_nonobjective_turbulentKineticEnergy`: Explicit rotating-frame
  counterexample demonstrating non-objectivity of turbulent kinetic energy evaluated on an actual
  deformation velocity field $\mathbf{v}_d$.
- `trajectoryLength`, `trajectoryLength_objective`: Frame-indifference of Lagrangian trajectory
  length evaluated along $\mathbf{v}_d$ (`eq:mfunc`).

## Source correspondence

- Section 3.3 (`eq:objectivized scalars`–`eq:mfunc`, lines 635–733) in
  `main.tex` (`arXiv:2212.06617v1`).

## Formalization Notes

- None in this module.
-/

public section

namespace Papers.arxiv_2212_06617

open MeasureTheory
open scoped Matrix ENNReal

private noncomputable def matToCLM (A : Mat3) : Vec3 →L[ℝ] Vec3 :=
  A.mulVecLin.toContinuousLinearMap

private lemma matToCLM_apply (A : Mat3) (x : Vec3) : matToCLM A x = A *ᵥ x := rfl

private lemma isFiniteMeasure_of_real_univ_pos {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) :
    IsFiniteMeasure μ := ⟨by
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  simp [Measure.real, htop] at hM⟩

/-! ### 1. Spatial Velocity Gradient, Curl, Rate-of-Strain, and Spin Tensors -/

/-- Spatial velocity gradient matrix $(\nabla \mathbf{v})_{ij} = \partial_{x_j} v_i(\mathbf{x})$. -/
@[expose] noncomputable def velGrad (v : Vec3 → Vec3) (x : Vec3) : Mat3 :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ v y i) x (Pi.single j 1)

/-- Unfolding lemma for `velGrad`. -/
lemma velGrad_def (v : Vec3 → Vec3) (x : Vec3) :
    velGrad v x = Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ v y i) x (Pi.single j 1) := rfl

@[simp]
lemma velGrad_apply (v : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    velGrad v x i j = fderiv ℝ (fun y ↦ v y i) x (Pi.single j 1) := rfl

/-- Rate-of-strain tensor $\mathbf{S} = \frac{1}{2}(\nabla \mathbf{v} + (\nabla \mathbf{v})^T)$. -/
@[expose] noncomputable def rateOfStrain (v : Vec3 → Vec3) (x : Vec3) : Mat3 :=
  (1 / 2 : ℝ) • (velGrad v x + (velGrad v x)ᵀ)

/-- Unfolding lemma for `rateOfStrain`. -/
lemma rateOfStrain_def (v : Vec3 → Vec3) (x : Vec3) :
    rateOfStrain v x = (1 / 2 : ℝ) • (velGrad v x + (velGrad v x)ᵀ) := rfl

@[simp]
lemma rateOfStrain_apply (v : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    rateOfStrain v x i j = (1 / 2 : ℝ) * (velGrad v x i j + velGrad v x j i) := rfl

/-- Spin tensor $\mathbf{W} = \frac{1}{2}(\nabla \mathbf{v} - (\nabla \mathbf{v})^T)$. -/
@[expose] noncomputable def spinTensor (v : Vec3 → Vec3) (x : Vec3) : Mat3 :=
  (1 / 2 : ℝ) • (velGrad v x - (velGrad v x)ᵀ)

/-- Unfolding lemma for `spinTensor`. -/
lemma spinTensor_def (v : Vec3 → Vec3) (x : Vec3) :
    spinTensor v x = (1 / 2 : ℝ) • (velGrad v x - (velGrad v x)ᵀ) := rfl

@[simp]
lemma spinTensor_apply (v : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    spinTensor v x i j = (1 / 2 : ℝ) * (velGrad v x i j - velGrad v x j i) := rfl

/-- Three-dimensional vorticity vector $\mathbf{w} = \nabla \times \mathbf{v}$. -/
@[expose] noncomputable def vecCurl (v : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  ![velGrad v x 2 1 - velGrad v x 1 2,
    velGrad v x 0 2 - velGrad v x 2 0,
    velGrad v x 1 0 - velGrad v x 0 1]

/-- Unfolding lemma for `vecCurl`. -/
lemma vecCurl_def (v : Vec3 → Vec3) (x : Vec3) :
    vecCurl v x =
      ![velGrad v x 2 1 - velGrad v x 1 2,
        velGrad v x 0 2 - velGrad v x 2 0,
        velGrad v x 1 0 - velGrad v x 0 1] := rfl

@[simp]
lemma vecCurl_zero (v : Vec3 → Vec3) (x : Vec3) :
    vecCurl v x 0 = velGrad v x 2 1 - velGrad v x 1 2 := rfl

@[simp]
lemma vecCurl_one (v : Vec3 → Vec3) (x : Vec3) :
    vecCurl v x 1 = velGrad v x 0 2 - velGrad v x 2 0 := rfl

@[simp]
lemma vecCurl_two (v : Vec3 → Vec3) (x : Vec3) :
    vecCurl v x 2 = velGrad v x 1 0 - velGrad v x 0 1 := rfl

private lemma rigidBodyVel_eq_const_add_matToCLM (xA uA ω : Vec3) :
    rigidBodyVel xA uA ω =
      fun y ↦ (uA - TauCeti.crossProductMatrix ℝ ω *ᵥ xA) +
        matToCLM (TauCeti.crossProductMatrix ℝ ω) y := by
  ext y i
  rw [rigidBodyVel_eq_crossProductMatrix, matToCLM_apply, Matrix.mulVec_sub]
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Every rigid-body velocity field is smooth of any order. -/
theorem contDiff_rigidBodyVel (xA uA ω : Vec3) {n : WithTop ℕ∞} :
    ContDiff ℝ n (rigidBodyVel xA uA ω) := by
  rw [rigidBodyVel_eq_const_add_matToCLM]
  exact contDiff_const.add (matToCLM (TauCeti.crossProductMatrix ℝ ω)).contDiff

/-- Every rigid-body velocity field is everywhere differentiable. -/
theorem differentiable_rigidBodyVel (xA uA ω : Vec3) :
    Differentiable ℝ (rigidBodyVel xA uA ω) :=
  (contDiff_rigidBodyVel xA uA ω (n := 1)).differentiable (by simp)

/-- Spatial velocity gradient of a rigid-body velocity field equals the skew-symmetric
cross-product matrix $\boldsymbol{\Omega} = \mathrm{crossProductMatrix}(\boldsymbol{\omega})$. -/
theorem velGrad_rigidBodyVel (xA uA ω x : Vec3) :
    velGrad (rigidBodyVel xA uA ω) x = TauCeti.crossProductMatrix ℝ ω := by
  ext i j
  have hcomp : (fun y ↦ rigidBodyVel xA uA ω y i) =
      fun y ↦ (uA - TauCeti.crossProductMatrix ℝ ω *ᵥ xA) i +
        ((ContinuousLinearMap.proj i).comp (matToCLM (TauCeti.crossProductMatrix ℝ ω))) y := by
    ext y
    rw [rigidBodyVel_eq_const_add_matToCLM]
    rfl
  rw [velGrad_apply, hcomp, fderiv_const_add, ContinuousLinearMap.fderiv]
  simp [matToCLM_apply]

/-- Curl of a rigid-body velocity field equals twice the angular velocity:
$\nabla \times \mathbf{v}_{RB} = 2\boldsymbol{\omega}$. -/
theorem vecCurl_rigidBodyVel (xA uA ω x : Vec3) :
    vecCurl (rigidBodyVel xA uA ω) x = (2 : ℝ) • ω := by
  rw [vecCurl_def, velGrad_rigidBodyVel, TauCeti.crossProductMatrix_apply]
  ext i
  fin_cases i <;> simp <;> ring

/-- Spatial velocity gradient distributes over subtraction of differentiable vector fields. -/
theorem velGrad_sub {u w : Vec3 → Vec3} {x : Vec3}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    velGrad (fun y ↦ u y - w y) x = velGrad u x - velGrad w x := by
  ext i j
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x := (differentiableAt_pi.mp hu) i
  have hwi : DifferentiableAt ℝ (fun y ↦ w y i) x := (differentiableAt_pi.mp hw) i
  simp only [velGrad_apply, Matrix.sub_apply]
  change fderiv ℝ ((fun y ↦ u y i) - (fun y ↦ w y i)) x (Pi.single j 1) =
    fderiv ℝ (fun y ↦ u y i) x (Pi.single j 1) - fderiv ℝ (fun y ↦ w y i) x (Pi.single j 1)
  rw [fderiv_sub hui hwi]
  rfl

/-- Curl distributes over subtraction of differentiable vector fields. -/
theorem vecCurl_sub {u w : Vec3 → Vec3} {x : Vec3}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    vecCurl (fun y ↦ u y - w y) x = vecCurl u x - vecCurl w x := by
  rw [vecCurl_def, vecCurl_def, vecCurl_def, velGrad_sub hu hw]
  ext i
  fin_cases i <;> simp <;> ring

/-- Velocity gradient of the deformation velocity:
$\nabla \mathbf{v}_d = \nabla \mathbf{v} - \boldsymbol{\Omega}$. -/
theorem velGrad_deformationVel (μ : Measure Vec3) {v : Vec3 → Vec3} {x : Vec3}
    (hv : DifferentiableAt ℝ v x) :
    velGrad (deformationVel μ v) x =
      velGrad v x - TauCeti.crossProductMatrix ℝ (optimalAngularVel μ v) := by
  have hdef : deformationVel μ v =
      fun y ↦ v y - rigidBodyVel (centerOfMass μ) (meanVel μ v) (optimalAngularVel μ v) y := rfl
  rw [hdef, velGrad_sub hv (differentiable_rigidBodyVel _ _ _ x), velGrad_rigidBodyVel]

/-- Vorticity of the deformation velocity:
$\nabla \times \mathbf{v}_d = \nabla \times \mathbf{v} - 2\boldsymbol{\omega}$. -/
theorem vecCurl_deformationVel (μ : Measure Vec3) {v : Vec3 → Vec3} {x : Vec3}
    (hv : DifferentiableAt ℝ v x) :
    vecCurl (deformationVel μ v) x =
      vecCurl v x - (2 : ℝ) • optimalAngularVel μ v := by
  have hdef : deformationVel μ v =
      fun y ↦ v y - rigidBodyVel (centerOfMass μ) (meanVel μ v) (optimalAngularVel μ v) y := rfl
  rw [hdef, vecCurl_sub hv (differentiable_rigidBodyVel _ _ _ x), vecCurl_rigidBodyVel]

/-- Preservation of the rate-of-strain tensor (`eq:rate of strain preserved`):
$\mathbf{S}_d(\mathbf{x}) = \mathbf{S}(\mathbf{x})$. -/
theorem rateOfStrain_deformationVel (μ : Measure Vec3) {v : Vec3 → Vec3} {x : Vec3}
    (hv : DifferentiableAt ℝ v x) :
    rateOfStrain (deformationVel μ v) x = rateOfStrain v x := by
  rw [rateOfStrain_def, velGrad_deformationVel μ hv, Matrix.transpose_sub,
    TauCeti.transpose_crossProductMatrix, rateOfStrain_def]
  congr 1
  abel

/-- Spin tensor of the deformation velocity:
$\mathbf{W}_d(\mathbf{x}) = \mathbf{W}(\mathbf{x}) - \boldsymbol{\Omega}$. -/
theorem spinTensor_deformationVel (μ : Measure Vec3) {v : Vec3 → Vec3} {x : Vec3}
    (hv : DifferentiableAt ℝ v x) :
    spinTensor (deformationVel μ v) x =
      spinTensor v x - TauCeti.crossProductMatrix ℝ (optimalAngularVel μ v) := by
  rw [spinTensor_def, velGrad_deformationVel μ hv, Matrix.transpose_sub,
    TauCeti.transpose_crossProductMatrix, spinTensor_def]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-! ### 2. Instantaneous Vorticity Deviation (IVD) Preservation -/

/-- Instantaneous vorticity deviation
$\mathrm{IVD}(\mathbf{x}) = \frac{1}{2}|\mathbf{w}(\mathbf{x}) - \overline{\mathbf{w}}|$. -/
@[expose] noncomputable def ivd (μ : Measure Vec3) (v : Vec3 → Vec3) (x : Vec3) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt
    ((vecCurl v x - massAvg μ (vecCurl v)) ⬝ᵥ (vecCurl v x - massAvg μ (vecCurl v)))

/-- Unfolding lemma for `ivd`. -/
lemma ivd_def (μ : Measure Vec3) (v : Vec3 → Vec3) (x : Vec3) :
    ivd μ v x =
      (1 / 2 : ℝ) * Real.sqrt
        ((vecCurl v x - massAvg μ (vecCurl v)) ⬝ᵥ (vecCurl v x - massAvg μ (vecCurl v))) := rfl

@[simp]
lemma ivd_apply (μ : Measure Vec3) (v : Vec3 → Vec3) (x : Vec3) :
    ivd μ v x =
      (1 / 2 : ℝ) * Real.sqrt
        ((vecCurl v x - massAvg μ (vecCurl v)) ⬝ᵥ (vecCurl v x - massAvg μ (vecCurl v))) := rfl

/-- Passage to the deformation velocity preserves the instantaneous vorticity deviation:
$\mathrm{IVD}_d(\mathbf{x}) = \mathrm{IVD}(\mathbf{x})$. -/
theorem ivd_deformationVel {μ : Measure Vec3} (hM : 0 < μ.real Set.univ)
    {v : Vec3 → Vec3} (hv : Differentiable ℝ v) (hCurl : Integrable (vecCurl v) μ) (x : Vec3) :
    ivd μ (deformationVel μ v) x = ivd μ v x := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_real_univ_pos hM
  have hfun : vecCurl (deformationVel μ v) =
      fun y ↦ vecCurl v y - (2 : ℝ) • optimalAngularVel μ v :=
    funext fun y ↦ vecCurl_deformationVel μ (hv y)
  have havg : massAvg μ (vecCurl (deformationVel μ v)) =
      massAvg μ (vecCurl v) - (2 : ℝ) • optimalAngularVel μ v := by
    rw [hfun, massAvg_sub hCurl (integrable_const _), massAvg_const hM]
  simp only [ivd_apply, vecCurl_deformationVel μ (hv x), havg, sub_sub_sub_cancel_right]

/-! ### 3. Eulerian Objectivized Scalar, Vector, and Tensor Fields -/

/-- Pointwise kinetic energy $E(\mathbf{x}) = \frac{1}{2}|\mathbf{v}(\mathbf{x})|^2$. -/
@[expose] noncomputable def kineticEnergy (v : Vec3 → Vec3) (x : Vec3) : ℝ :=
  (1 / 2 : ℝ) * (v x ⬝ᵥ v x)

/-- Unfolding lemma for `kineticEnergy`. -/
lemma kineticEnergy_def (v : Vec3 → Vec3) (x : Vec3) :
    kineticEnergy v x = (1 / 2 : ℝ) * (v x ⬝ᵥ v x) := rfl

@[simp]
lemma kineticEnergy_apply (v : Vec3 → Vec3) (x : Vec3) :
    kineticEnergy v x = (1 / 2 : ℝ) * (v x ⬝ᵥ v x) := rfl

/-- Pointwise enstrophy $\mathcal{E}(\mathbf{x}) = |\nabla \times \mathbf{v}(\mathbf{x})|^2$. -/
@[expose] noncomputable def enstrophy (v : Vec3 → Vec3) (x : Vec3) : ℝ :=
  vecCurl v x ⬝ᵥ vecCurl v x

/-- Unfolding lemma for `enstrophy`. -/
lemma enstrophy_def (v : Vec3 → Vec3) (x : Vec3) :
    enstrophy v x = vecCurl v x ⬝ᵥ vecCurl v x := rfl

@[simp]
lemma enstrophy_apply (v : Vec3 → Vec3) (x : Vec3) :
    enstrophy v x = vecCurl v x ⬝ᵥ vecCurl v x := rfl

/-- Pointwise squared helicity
$H(\mathbf{x}) = |\mathbf{v}(\mathbf{x}) \cdot (\nabla \times \mathbf{v}(\mathbf{x}))|^2$. -/
@[expose] noncomputable def helicity (v : Vec3 → Vec3) (x : Vec3) : ℝ :=
  (v x ⬝ᵥ vecCurl v x) ^ 2

/-- Unfolding lemma for `helicity`. -/
lemma helicity_def (v : Vec3 → Vec3) (x : Vec3) :
    helicity v x = (v x ⬝ᵥ vecCurl v x) ^ 2 := rfl

@[simp]
lemma helicity_apply (v : Vec3 → Vec3) (x : Vec3) :
    helicity v x = (v x ⬝ᵥ vecCurl v x) ^ 2 := rfl

/-- Pointwise deformation kinetic energy
$E_d(\mathbf{x}) = \frac{1}{2}|\mathbf{v}_d(\mathbf{x})|^2$. -/
@[expose] noncomputable def deformationKineticEnergy (μ : Measure Vec3) (v : Vec3 → Vec3)
    (x : Vec3) : ℝ :=
  kineticEnergy (deformationVel μ v) x

/-- Unfolding lemma for `deformationKineticEnergy`. -/
lemma deformationKineticEnergy_def (μ : Measure Vec3) (v : Vec3 → Vec3) (x : Vec3) :
    deformationKineticEnergy μ v x = kineticEnergy (deformationVel μ v) x := rfl

@[simp]
lemma deformationKineticEnergy_apply (μ : Measure Vec3) (v : Vec3 → Vec3) (x : Vec3) :
    deformationKineticEnergy μ v x =
      (1 / 2 : ℝ) * (deformationVel μ v x ⬝ᵥ deformationVel μ v x) := rfl

/-- Pointwise deformation enstrophy
$\mathcal{E}_d(\mathbf{x}) = |\nabla \times \mathbf{v}_d(\mathbf{x})|^2$. -/
@[expose] noncomputable def deformationEnstrophy (μ : Measure Vec3) (v : Vec3 → Vec3)
    (x : Vec3) : ℝ :=
  enstrophy (deformationVel μ v) x

/-- Unfolding lemma for `deformationEnstrophy`. -/
lemma deformationEnstrophy_def (μ : Measure Vec3) (v : Vec3 → Vec3) (x : Vec3) :
    deformationEnstrophy μ v x = enstrophy (deformationVel μ v) x := rfl

@[simp]
lemma deformationEnstrophy_apply (μ : Measure Vec3) (v : Vec3 → Vec3) (x : Vec3) :
    deformationEnstrophy μ v x =
      vecCurl (deformationVel μ v) x ⬝ᵥ vecCurl (deformationVel μ v) x := rfl

/-- Pointwise deformation squared helicity
$H_d(\mathbf{x}) = |\mathbf{v}_d(\mathbf{x}) \cdot (\nabla \times \mathbf{v}_d(\mathbf{x}))|^2$. -/
@[expose] noncomputable def deformationHelicity (μ : Measure Vec3) (v : Vec3 → Vec3)
    (x : Vec3) : ℝ :=
  helicity (deformationVel μ v) x

/-- Unfolding lemma for `deformationHelicity`. -/
lemma deformationHelicity_def (μ : Measure Vec3) (v : Vec3 → Vec3) (x : Vec3) :
    deformationHelicity μ v x = helicity (deformationVel μ v) x := rfl

@[simp]
lemma deformationHelicity_apply (μ : Measure Vec3) (v : Vec3 → Vec3) (x : Vec3) :
    deformationHelicity μ v x =
      (deformationVel μ v x ⬝ᵥ vecCurl (deformationVel μ v) x) ^ 2 := rfl

/-- Deformation momentum vector field
$\mathbf{p}_d(\mathbf{x}) = \rho(\mathbf{x})\mathbf{v}_d(\mathbf{x})$. -/
@[expose] noncomputable def deformationMomentum (ρ : Vec3 → ℝ) (μ : Measure Vec3) (v : Vec3 → Vec3)
    (x : Vec3) : Vec3 :=
  ρ x • deformationVel μ v x

/-- Unfolding lemma for `deformationMomentum`. -/
lemma deformationMomentum_def (ρ : Vec3 → ℝ) (μ : Measure Vec3) (v : Vec3 → Vec3) (x : Vec3) :
    deformationMomentum ρ μ v x = ρ x • deformationVel μ v x := rfl

@[simp]
lemma deformationMomentum_apply (ρ : Vec3 → ℝ) (μ : Measure Vec3) (v : Vec3 → Vec3) (x : Vec3) :
    deformationMomentum ρ μ v x = ρ x • deformationVel μ v x := rfl

/-- Pointwise deformation angular momentum density about the center of mass $\bar{\mathbf{x}}$:
$\mathbf{l}_d(\mathbf{x}) = \rho(\mathbf{x})(\mathbf{x} - \bar{\mathbf{x}}) \times
\mathbf{v}_d(\mathbf{x})$ (`line 370`). -/
@[expose] noncomputable def deformationAngularMomentum (ρ : Vec3 → ℝ) (μ : Measure Vec3)
    (v : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  ρ x • ((x - centerOfMass μ) ⨯₃ deformationVel μ v x)

/-- Unfolding lemma for `deformationAngularMomentum`. -/
lemma deformationAngularMomentum_def (ρ : Vec3 → ℝ) (μ : Measure Vec3) (v : Vec3 → Vec3)
    (x : Vec3) :
    deformationAngularMomentum ρ μ v x =
      ρ x • ((x - centerOfMass μ) ⨯₃ deformationVel μ v x) := rfl

@[simp]
lemma deformationAngularMomentum_apply (ρ : Vec3 → ℝ) (μ : Measure Vec3) (v : Vec3 → Vec3)
    (x : Vec3) :
    deformationAngularMomentum ρ μ v x =
      ρ x • ((x - centerOfMass μ) ⨯₃ deformationVel μ v x) := rfl

private lemma so3_transpose_mulVec_dotProduct {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u w : Vec3) :
    (Qᵀ *ᵥ u) ⬝ᵥ (Qᵀ *ᵥ w) = u ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    mul_transpose_eq_one_of_mem_SO3 hQ, Matrix.one_mulVec]

private lemma so3_adjugate_eq_transpose {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Q.adjugate = Qᵀ := by
  calc
    Q.adjugate = Q.adjugate * (Q * Qᵀ) := by
      rw [mul_transpose_eq_one_of_mem_SO3 hQ, Matrix.mul_one]
    _ = (Q.adjugate * Q) * Qᵀ := by rw [Matrix.mul_assoc]
    _ = (Q.det • (1 : Mat3)) * Qᵀ := by rw [Matrix.adjugate_mul]
    _ = Qᵀ := by rw [det_eq_one_of_mem_SO3 hQ, one_smul, Matrix.one_mul]

private noncomputable def curlOfMat (A : Mat3) : Vec3 :=
  ![A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1]

private lemma curlOfMat_transpose_mul_mul (Q A : Mat3) :
    curlOfMat (Qᵀ * A * Q) = Q.adjugate *ᵥ curlOfMat A := by
  ext i
  fin_cases i <;>
    simp [curlOfMat, Matrix.adjugate_fin_three, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    ring

/-- Spatial velocity gradient of a frame-rotated vector field
$\hat{\mathbf{w}}(\mathbf{y}) = \mathbf{Q}^T \mathbf{w}(\mathbf{Q}\mathbf{y} + \mathbf{b})$
transforms as $\hat{\nabla}\hat{\mathbf{w}}(\mathbf{y}) = \mathbf{Q}^T (\nabla \mathbf{w})
(\mathbf{Q}\mathbf{y} + \mathbf{b}) \mathbf{Q}$. -/
theorem velGrad_observerTransform {Q : Mat3} {b : Vec3} {w : Vec3 → Vec3} {y : Vec3}
    (hw : DifferentiableAt ℝ w (Q *ᵥ y + b)) :
    velGrad (fun z ↦ Qᵀ *ᵥ w (Q *ᵥ z + b)) y = Qᵀ * velGrad w (Q *ᵥ y + b) * Q := by
  let g : Vec3 → Vec3 := fun z ↦ b + matToCLM Q z
  have hg_eq : g = fun z ↦ Q *ᵥ z + b := by
    ext z i
    simp [g, matToCLM_apply, add_comm]
  have hcomp_eq : (fun z ↦ Qᵀ *ᵥ w (Q *ᵥ z + b)) = (matToCLM Qᵀ) ∘ (w ∘ g) := by
    ext z i
    simp [g, matToCLM_apply, add_comm]
  have hg_diff : Differentiable ℝ g := (matToCLM Q).differentiable.const_add b
  have hdg : fderiv ℝ g y = matToCLM Q := by
    simp only [g, fderiv_const_add, ContinuousLinearMap.fderiv]
  have hwg : DifferentiableAt ℝ (w ∘ g) y :=
    (by rw [hg_eq]; exact hw : DifferentiableAt ℝ w (g y)).comp y (hg_diff y)
  have hfd : fderiv ℝ (fun z ↦ Qᵀ *ᵥ w (Q *ᵥ z + b)) y =
      (matToCLM Qᵀ).comp ((fderiv ℝ w (Q *ᵥ y + b)).comp (matToCLM Q)) := by
    rw [hcomp_eq, fderiv_comp y (matToCLM Qᵀ).differentiableAt hwg, ContinuousLinearMap.fderiv,
      fderiv_comp y (by rw [hg_eq]; exact hw) (hg_diff y), hdg, hg_eq]
  have hproj : ∀ {u : Vec3 → Vec3} {x : Vec3}, DifferentiableAt ℝ u x → ∀ (k : Fin 3),
      fderiv ℝ (fun z ↦ u z k) x =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp (fderiv ℝ u x) := by
    intro u x hu k
    have hcomp : (fun z ↦ u z k) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) ∘ u := rfl
    rw [hcomp, fderiv_comp x (ContinuousLinearMap.proj k).differentiableAt hu,
      ContinuousLinearMap.fderiv]
  have hwg_full : DifferentiableAt ℝ (fun z ↦ Qᵀ *ᵥ w (Q *ᵥ z + b)) y := by
    rw [hcomp_eq]
    exact (matToCLM Qᵀ).differentiableAt.comp y hwg
  ext i j
  rw [velGrad_apply, hproj hwg_full, ContinuousLinearMap.comp_apply, hfd]
  have hcol : Q *ᵥ Pi.single j 1 = ∑ k : Fin 3, Q k j • Pi.single k 1 := by
    ext r
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, matToCLM_apply, hcol,
    map_sum, map_smul, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, velGrad_apply,
    hproj hw, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm]

/-- Vorticity of a proper-orthogonally transformed vector field transforms as a frame-indifferent
vector field: $\hat{\nabla} \times \hat{\mathbf{w}}(\mathbf{y}) =
\mathbf{Q}^T (\nabla \times \mathbf{w})(\mathbf{Q}\mathbf{y} + \mathbf{b})$. -/
theorem vecCurl_observerTransform {Q : Mat3} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {b : Vec3} {w : Vec3 → Vec3} {y : Vec3} (hw : DifferentiableAt ℝ w (Q *ᵥ y + b)) :
    vecCurl (fun z ↦ Qᵀ *ᵥ w (Q *ᵥ z + b)) y = Qᵀ *ᵥ vecCurl w (Q *ᵥ y + b) := by
  have h1 : vecCurl (fun z ↦ Qᵀ *ᵥ w (Q *ᵥ z + b)) y =
      curlOfMat (velGrad (fun z ↦ Qᵀ *ᵥ w (Q *ᵥ z + b)) y) := rfl
  have h2 : vecCurl w (Q *ᵥ y + b) = curlOfMat (velGrad w (Q *ᵥ y + b)) := rfl
  rw [h1, h2, velGrad_observerTransform hw, curlOfMat_transpose_mul_mul,
    so3_adjugate_eq_transpose hQ]

/-- Co-moving frame representation (`eq:objectivized scalars`): evaluating classic kinetic energy,
enstrophy, and helicity on $\hat{\mathbf{v}}$ in the co-moving observer frame equals
$E_d$, $\mathcal{E}_d$, and $H_d$ in the original frame. -/
theorem kineticEnergy_comoving {μ : ℝ → Measure Vec3} {v : ℝ → Vec3 → Vec3}
    {QRB : ℝ → Mat3} {bRB : ℝ → Vec3} {t₀ : ℝ}
    (h : IsComovingFrame μ v QRB bRB t₀) (t : ℝ) (y : Vec3) :
    kineticEnergy (transformedVel (QRB t) (deriv QRB t) (bRB t) (deriv bRB t) (v t)) y =
      deformationKineticEnergy (μ t) (v t) (QRB t *ᵥ y + bRB t) := by
  simp only [kineticEnergy_apply, deformationKineticEnergy_apply, transformedVel_comoving h t y,
    so3_transpose_mulVec_dotProduct (h.mem_specialOrthogonalGroup t)]

/-- Co-moving frame representation of deformation enstrophy (`eq:objectivized scalars`). -/
theorem enstrophy_comoving {μ : ℝ → Measure Vec3} {v : ℝ → Vec3 → Vec3}
    {QRB : ℝ → Mat3} {bRB : ℝ → Vec3} {t₀ : ℝ}
    (h : IsComovingFrame μ v QRB bRB t₀) (t : ℝ) {y : Vec3}
    (hd : DifferentiableAt ℝ (deformationVel (μ t) (v t)) (QRB t *ᵥ y + bRB t)) :
    enstrophy (transformedVel (QRB t) (deriv QRB t) (bRB t) (deriv bRB t) (v t)) y =
      deformationEnstrophy (μ t) (v t) (QRB t *ᵥ y + bRB t) := by
  have hfun : transformedVel (QRB t) (deriv QRB t) (bRB t) (deriv bRB t) (v t) =
      fun z ↦ (QRB t)ᵀ *ᵥ deformationVel (μ t) (v t) (QRB t *ᵥ z + bRB t) :=
    funext (transformedVel_comoving h t)
  simp only [enstrophy_apply, deformationEnstrophy_apply, hfun,
    vecCurl_observerTransform (h.mem_specialOrthogonalGroup t) hd,
    so3_transpose_mulVec_dotProduct (h.mem_specialOrthogonalGroup t)]

/-- Co-moving frame representation of deformation helicity (`eq:objectivized scalars`). -/
theorem helicity_comoving {μ : ℝ → Measure Vec3} {v : ℝ → Vec3 → Vec3}
    {QRB : ℝ → Mat3} {bRB : ℝ → Vec3} {t₀ : ℝ}
    (h : IsComovingFrame μ v QRB bRB t₀) (t : ℝ) {y : Vec3}
    (hd : DifferentiableAt ℝ (deformationVel (μ t) (v t)) (QRB t *ᵥ y + bRB t)) :
    helicity (transformedVel (QRB t) (deriv QRB t) (bRB t) (deriv bRB t) (v t)) y =
      deformationHelicity (μ t) (v t) (QRB t *ᵥ y + bRB t) := by
  have hfun : transformedVel (QRB t) (deriv QRB t) (bRB t) (deriv bRB t) (v t) =
      fun z ↦ (QRB t)ᵀ *ᵥ deformationVel (μ t) (v t) (QRB t *ᵥ z + bRB t) :=
    funext (transformedVel_comoving h t)
  simp only [helicity_apply, deformationHelicity_apply, hfun,
    vecCurl_observerTransform (h.mem_specialOrthogonalGroup t) hd,
    so3_transpose_mulVec_dotProduct (h.mem_specialOrthogonalGroup t)]

/-- Pointwise frame-indifference of deformation kinetic energy (`eq:objectivized scalars`). -/
theorem deformationKineticEnergy_objective {Q Qdot : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {qdot : Vec3}
    (hqdot : TauCeti.crossProductMatrix ℝ qdot = Qdot * Qᵀ) (b bdot : Vec3)
    {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ)
    (hInv : IsUnit (inertiaTensor μ)) (y : Vec3) :
    deformationKineticEnergy (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v) y =
      deformationKineticEnergy μ v (Q *ᵥ y + b) := by
  simp only [deformationKineticEnergy_apply,
    deformationVel_objective hQ hqdot b bdot hM hx hv hInt hCrossInt hInv y,
    so3_transpose_mulVec_dotProduct hQ]

/-- Pointwise frame-indifference of deformation enstrophy (`eq:objectivized scalars`). -/
theorem deformationEnstrophy_objective {Q Qdot : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {qdot : Vec3}
    (hqdot : TauCeti.crossProductMatrix ℝ qdot = Qdot * Qᵀ) (b bdot : Vec3)
    {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ)
    (hInv : IsUnit (inertiaTensor μ)) {y : Vec3}
    (hd : DifferentiableAt ℝ (deformationVel μ v) (Q *ᵥ y + b)) :
    deformationEnstrophy (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v) y =
      deformationEnstrophy μ v (Q *ᵥ y + b) := by
  have hfun : deformationVel (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v) =
      fun z ↦ Qᵀ *ᵥ deformationVel μ v (Q *ᵥ z + b) :=
    funext (deformationVel_objective hQ hqdot b bdot hM hx hv hInt hCrossInt hInv)
  simp only [deformationEnstrophy_apply, hfun, vecCurl_observerTransform hQ hd,
    so3_transpose_mulVec_dotProduct hQ]

/-- Pointwise frame-indifference of deformation helicity (`eq:objectivized scalars`). -/
theorem deformationHelicity_objective {Q Qdot : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {qdot : Vec3}
    (hqdot : TauCeti.crossProductMatrix ℝ qdot = Qdot * Qᵀ) (b bdot : Vec3)
    {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ)
    (hInv : IsUnit (inertiaTensor μ)) {y : Vec3}
    (hd : DifferentiableAt ℝ (deformationVel μ v) (Q *ᵥ y + b)) :
    deformationHelicity (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v) y =
      deformationHelicity μ v (Q *ᵥ y + b) := by
  have hfun : deformationVel (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v) =
      fun z ↦ Qᵀ *ᵥ deformationVel μ v (Q *ᵥ z + b) :=
    funext (deformationVel_objective hQ hqdot b bdot hM hx hv hInt hCrossInt hInv)
  simp only [deformationHelicity_apply, hfun, vecCurl_observerTransform hQ hd,
    so3_transpose_mulVec_dotProduct hQ]

/-- Spatial-integral invariance of any frame-indifferent scalar field over the transformed
measure $\hat{\mu} = \mathbf{y}_\# \mu$. -/
theorem integral_observer_scalar_invariant (μ : Measure Vec3) {Q : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (b : Vec3) (f : Vec3 → ℝ) :
    ∫ y, f (Q *ᵥ y + b) ∂(pullbackMeasure Q b μ) = ∫ x, f x ∂μ := by
  rw [integral_pullbackMeasure hQ b μ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hinv := frameChange_frameChangeInv hQ b x
  rw [frameChange_def] at hinv
  exact congrArg f hinv

/-- Spatial-integral invariance of deformation kinetic energy (`eq:objectivized scalars`). -/
theorem integral_deformationKineticEnergy_objective {Q Qdot : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {qdot : Vec3}
    (hqdot : TauCeti.crossProductMatrix ℝ qdot = Qdot * Qᵀ) (b bdot : Vec3)
    {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ)
    (hInv : IsUnit (inertiaTensor μ)) :
    ∫ y, deformationKineticEnergy (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v) y
      ∂(pullbackMeasure Q b μ) =
      ∫ x, deformationKineticEnergy μ v x ∂μ := by
  have hpt :
      (fun y ↦ deformationKineticEnergy (pullbackMeasure Q b μ)
        (transformedVel Q Qdot b bdot v) y) =
      fun y ↦ deformationKineticEnergy μ v (Q *ᵥ y + b) :=
    funext (deformationKineticEnergy_objective hQ hqdot b bdot hM hx hv hInt hCrossInt hInv)
  rw [hpt, integral_observer_scalar_invariant μ hQ b]

/-- Spatial-integral invariance of deformation enstrophy (`eq:objectivized scalars`). -/
theorem integral_deformationEnstrophy_objective {Q Qdot : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {qdot : Vec3}
    (hqdot : TauCeti.crossProductMatrix ℝ qdot = Qdot * Qᵀ) (b bdot : Vec3)
    {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hvDiff : Differentiable ℝ v)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ)
    (hInv : IsUnit (inertiaTensor μ)) :
    ∫ y, deformationEnstrophy (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v) y
      ∂(pullbackMeasure Q b μ) =
      ∫ x, deformationEnstrophy μ v x ∂μ := by
  have hd : Differentiable ℝ (deformationVel μ v) :=
    hvDiff.sub (differentiable_rigidBodyVel _ _ _)
  have hpt :
      (fun y ↦ deformationEnstrophy (pullbackMeasure Q b μ)
        (transformedVel Q Qdot b bdot v) y) =
      fun y ↦ deformationEnstrophy μ v (Q *ᵥ y + b) :=
    funext fun y ↦ deformationEnstrophy_objective hQ hqdot b bdot hM hx hv hInt hCrossInt hInv
      (hd (Q *ᵥ y + b))
  rw [hpt, integral_observer_scalar_invariant μ hQ b]

/-- Spatial-integral invariance of deformation helicity (`eq:objectivized scalars`). -/
theorem integral_deformationHelicity_objective {Q Qdot : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {qdot : Vec3}
    (hqdot : TauCeti.crossProductMatrix ℝ qdot = Qdot * Qᵀ) (b bdot : Vec3)
    {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ) (hvDiff : Differentiable ℝ v)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ)
    (hInv : IsUnit (inertiaTensor μ)) :
    ∫ y, deformationHelicity (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v) y
      ∂(pullbackMeasure Q b μ) =
      ∫ x, deformationHelicity μ v x ∂μ := by
  have hd : Differentiable ℝ (deformationVel μ v) :=
    hvDiff.sub (differentiable_rigidBodyVel _ _ _)
  have hpt :
      (fun y ↦ deformationHelicity (pullbackMeasure Q b μ)
        (transformedVel Q Qdot b bdot v) y) =
      fun y ↦ deformationHelicity μ v (Q *ᵥ y + b) :=
    funext fun y ↦ deformationHelicity_objective hQ hqdot b bdot hM hx hv hInt hCrossInt hInv
      (hd (Q *ᵥ y + b))
  rw [hpt, integral_observer_scalar_invariant μ hQ b]

/-- Frame-indifference of deformation momentum $\hat{\mathbf{p}}_d(\mathbf{y}) =
\mathbf{Q}^T \mathbf{p}_d(\mathbf{Q}\mathbf{y} + \mathbf{b})$. -/
theorem deformationMomentum_objective {ρ ρHat : Vec3 → ℝ} {Q Qdot : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {qdot : Vec3}
    (hqdot : TauCeti.crossProductMatrix ℝ qdot = Qdot * Qᵀ) (b bdot : Vec3)
    {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ)
    (hInv : IsUnit (inertiaTensor μ)) (hρ : ∀ z, ρHat z = ρ (Q *ᵥ z + b)) (y : Vec3) :
    deformationMomentum ρHat (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v) y =
      Qᵀ *ᵥ deformationMomentum ρ μ v (Q *ᵥ y + b) := by
  simp only [deformationMomentum_apply, hρ y,
    deformationVel_objective hQ hqdot b bdot hM hx hv hInt hCrossInt hInv y, Matrix.mulVec_smul]

/-- Frame-indifference of deformation angular momentum density (`line 370`):
$\hat{\mathbf{l}}_d(\mathbf{y}) = \mathbf{Q}^T \mathbf{l}_d(\mathbf{Q}\mathbf{y} + \mathbf{b})$. -/
theorem deformationAngularMomentum_objective {ρ ρHat : Vec3 → ℝ} {Q Qdot : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {qdot : Vec3}
    (hqdot : TauCeti.crossProductMatrix ℝ qdot = Qdot * Qᵀ) (b bdot : Vec3)
    {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ)
    (hInv : IsUnit (inertiaTensor μ)) (hρ : ∀ z, ρHat z = ρ (Q *ᵥ z + b)) (y : Vec3) :
    deformationAngularMomentum ρHat (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v) y =
      Qᵀ *ᵥ deformationAngularMomentum ρ μ v (Q *ᵥ y + b) := by
  have hy_rel : y - centerOfMass (pullbackMeasure Q b μ) =
      Qᵀ *ᵥ (frameChange Q b y - centerOfMass μ) := by
    have h := sub_centerOfMass_pullbackMeasure hQ b hM hx (frameChange Q b y)
    rwa [frameChangeInv_frameChange hQ b y] at h
  simp only [deformationAngularMomentum_apply, hρ y, hy_rel,
    deformationVel_objective hQ hqdot b bdot hM hx hv hInt hCrossInt hInv y,
    ← Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup (transpose_mem_SO3 hQ),
    frameChange_def, Matrix.mulVec_smul]

/-- Frame-indifference of deformation vorticity $\hat{\mathbf{w}}_d(\mathbf{y}) =
\mathbf{Q}^T \mathbf{w}_d(\mathbf{Q}\mathbf{y} + \mathbf{b})$. -/
theorem vecCurl_deformationVel_objective {Q Qdot : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {qdot : Vec3}
    (hqdot : TauCeti.crossProductMatrix ℝ qdot = Qdot * Qᵀ) (b bdot : Vec3)
    {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ)
    (hInv : IsUnit (inertiaTensor μ)) {y : Vec3}
    (hd : DifferentiableAt ℝ (deformationVel μ v) (Q *ᵥ y + b)) :
    vecCurl (deformationVel (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v)) y =
      Qᵀ *ᵥ vecCurl (deformationVel μ v) (Q *ᵥ y + b) := by
  have hfun : deformationVel (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v) =
      fun z ↦ Qᵀ *ᵥ deformationVel μ v (Q *ᵥ z + b) :=
    funext (deformationVel_objective hQ hqdot b bdot hM hx hv hInt hCrossInt hInv)
  rw [hfun, vecCurl_observerTransform hQ hd]

/-- Frame-indifference of deformation velocity gradient $\hat{\nabla}\hat{\mathbf{v}}_d(\mathbf{y})
= \mathbf{Q}^T (\nabla \mathbf{v}_d)(\mathbf{Q}\mathbf{y} + \mathbf{b}) \mathbf{Q}$. -/
theorem velGrad_deformationVel_objective {Q Qdot : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {qdot : Vec3}
    (hqdot : TauCeti.crossProductMatrix ℝ qdot = Qdot * Qᵀ) (b bdot : Vec3)
    {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ)
    (hInv : IsUnit (inertiaTensor μ)) {y : Vec3}
    (hd : DifferentiableAt ℝ (deformationVel μ v) (Q *ᵥ y + b)) :
    velGrad (deformationVel (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v)) y =
      Qᵀ * velGrad (deformationVel μ v) (Q *ᵥ y + b) * Q := by
  have hfun : deformationVel (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v) =
      fun z ↦ Qᵀ *ᵥ deformationVel μ v (Q *ᵥ z + b) :=
    funext (deformationVel_objective hQ hqdot b bdot hM hx hv hInt hCrossInt hInv)
  rw [hfun, velGrad_observerTransform hd]

/-- Frame-indifference of deformation rate-of-strain tensor $\hat{\mathbf{S}}_d(\mathbf{y}) =
\mathbf{Q}^T \mathbf{S}_d(\mathbf{Q}\mathbf{y} + \mathbf{b}) \mathbf{Q}$. -/
theorem rateOfStrain_deformationVel_objective {Q Qdot : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {qdot : Vec3}
    (hqdot : TauCeti.crossProductMatrix ℝ qdot = Qdot * Qᵀ) (b bdot : Vec3)
    {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ)
    (hInv : IsUnit (inertiaTensor μ)) {y : Vec3}
    (hd : DifferentiableAt ℝ (deformationVel μ v) (Q *ᵥ y + b)) :
    rateOfStrain (deformationVel (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v)) y =
      Qᵀ * rateOfStrain (deformationVel μ v) (Q *ᵥ y + b) * Q := by
  rw [rateOfStrain_def,
    velGrad_deformationVel_objective hQ hqdot b bdot hM hx hv hInt hCrossInt hInv hd,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← Matrix.mul_smul,
    rateOfStrain_def]

/-- Frame-indifference of deformation spin tensor $\hat{\mathbf{W}}_d(\mathbf{y}) =
\mathbf{Q}^T \mathbf{W}_d(\mathbf{Q}\mathbf{y} + \mathbf{b}) \mathbf{Q}$. -/
theorem spinTensor_deformationVel_objective {Q Qdot : Mat3}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {qdot : Vec3}
    (hqdot : TauCeti.crossProductMatrix ℝ qdot = Qdot * Qᵀ) (b bdot : Vec3)
    {μ : Measure Vec3} (hM : 0 < μ.real Set.univ) (hx : Integrable (fun x : Vec3 ↦ x) μ)
    {v : Vec3 → Vec3} (hv : Integrable v μ)
    (hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ)
    (hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v x - meanVel μ v)) μ)
    (hInv : IsUnit (inertiaTensor μ)) {y : Vec3}
    (hd : DifferentiableAt ℝ (deformationVel μ v) (Q *ᵥ y + b)) :
    spinTensor (deformationVel (pullbackMeasure Q b μ) (transformedVel Q Qdot b bdot v)) y =
      Qᵀ * spinTensor (deformationVel μ v) (Q *ᵥ y + b) * Q := by
  rw [spinTensor_def,
    velGrad_deformationVel_objective hQ hqdot b bdot hM hx hv hInt hCrossInt hInv hd,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← Matrix.mul_smul,
    spinTensor_def]

/-! ### 4. Non-Objectivity of Turbulent Kinetic Energy -/

/-- Time-windowed turbulent kinetic energy
$k(\mathbf{x}, t) = \frac{1}{T}\int_t^{t+T} \left|\mathbf{v}(\mathbf{x}, \tau) -
\frac{1}{T}\int_\tau^{\tau+T} \mathbf{v}(\mathbf{x}, s)\,ds\right|^2 d\tau$. -/
@[expose] noncomputable def turbulentKineticEnergy (v : ℝ → Vec3 → Vec3) (T : ℝ) (x : Vec3)
    (t : ℝ) : ℝ :=
  T⁻¹ * ∫ τ in t..(t + T),
    let vMean := T⁻¹ • ∫ s in τ..(τ + T), v s x
    (v τ x - vMean) ⬝ᵥ (v τ x - vMean)

/-- Unfolding lemma for `turbulentKineticEnergy`. -/
lemma turbulentKineticEnergy_def (v : ℝ → Vec3 → Vec3) (T : ℝ) (x : Vec3) (t : ℝ) :
    turbulentKineticEnergy v T x t =
      T⁻¹ * ∫ τ in t..(t + T),
        let vMean := T⁻¹ • ∫ s in τ..(τ + T), v s x
        (v τ x - vMean) ⬝ᵥ (v τ x - vMean) := rfl

private noncomputable def rotZ (s : ℝ) : Mat3 :=
  !![Real.cos s, -Real.sin s, 0;
     Real.sin s, Real.cos s, 0;
     0, 0, 1]

private noncomputable def rotZDeriv (s : ℝ) : Mat3 :=
  !![-Real.sin s, -Real.cos s, 0;
     Real.cos s, -Real.sin s, 0;
     0, 0, 0]

private lemma rotZ_mem_specialOrthogonalGroup (s : ℝ) :
    rotZ s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.cos_sq_add_sin_sq s]
  · simp [rotZ, Matrix.det_fin_three]
    nlinarith [Real.cos_sq_add_sin_sq s]

private lemma hasDerivAt_rotZ (s : ℝ) : HasDerivAt rotZ (rotZDeriv s) s := by
  have hrow : ∀ i : Fin 3, HasDerivAt (fun r : ℝ ↦ rotZ r i) (rotZDeriv s i) s := by
    intro i
    refine hasDerivAt_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [rotZ, rotZDeriv] using Real.hasDerivAt_cos s
    · have h01 : HasDerivAt (fun r ↦ -Real.sin r) (-Real.cos s) s := (Real.hasDerivAt_sin s).neg
      simpa [rotZ, rotZDeriv] using h01
    · simpa [rotZ, rotZDeriv] using hasDerivAt_const s (0 : ℝ)
    · simpa [rotZ, rotZDeriv] using Real.hasDerivAt_sin s
    · simpa [rotZ, rotZDeriv] using Real.hasDerivAt_cos s
    · simpa [rotZ, rotZDeriv] using hasDerivAt_const s (0 : ℝ)
    · simpa [rotZ, rotZDeriv] using hasDerivAt_const s (0 : ℝ)
    · simpa [rotZ, rotZDeriv] using hasDerivAt_const s (0 : ℝ)
    · simpa [rotZ, rotZDeriv] using hasDerivAt_const s (1 : ℝ)
  exact hasDerivAt_pi.mpr hrow

private def flipCoord (i : Fin 3) (x : Vec3) : Vec3 :=
  Function.update x i (-x i)

private def flipCoordHomeo (i : Fin 3) : Vec3 ≃ₜ Vec3 where
  toFun := flipCoord i
  invFun := flipCoord i
  left_inv x := by
    ext j
    simp only [flipCoord, Function.update_apply]
    split_ifs with hji
    · subst hji; ring
    · rfl
  right_inv x := by
    ext j
    simp only [flipCoord, Function.update_apply]
    split_ifs with hji
    · subst hji; ring
    · rfl
  continuous_toFun := by
    rw [continuous_pi_iff]
    intro j
    simp only [flipCoord, Function.update_apply]
    split_ifs with hji
    · subst hji; exact (continuous_apply j).neg
    · exact continuous_apply j
  continuous_invFun := by
    rw [continuous_pi_iff]
    intro j
    simp only [flipCoord, Function.update_apply]
    split_ifs with hji
    · subst hji; exact (continuous_apply j).neg
    · exact continuous_apply j

private lemma integral_eq_zero_of_flipCoord_neg {a : ℝ} (i : Fin 3) {f : Vec3 → ℝ}
    (hf : ∀ x, f (flipCoord i x) = -f x) :
    ∫ x in Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-a) a), f x = 0 := by
  let U : Set Vec3 := Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-a) a
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hpre : flipCoord i ⁻¹' U = U := by
    ext x
    simp only [Set.mem_preimage, U, Set.mem_pi, Set.mem_univ, forall_true_left, flipCoord,
      Function.update_apply, Set.mem_Icc]
    constructor
    · intro hx j
      by_cases hji : j = i
      · subst hji
        have h := hx j
        simp only [ite_true] at h
        exact ⟨by linarith [h.2], by linarith [h.1]⟩
      · have h := hx j
        simp only [hji, ite_false] at h
        exact h
    · intro hx j
      split_ifs with hji
      · subst hji
        exact ⟨by linarith [(hx j).2], by linarith [(hx j).1]⟩
      · exact hx j
  have hneg_real : MeasurePreserving Neg.neg (volume : Measure ℝ) volume := by
    refine ⟨measurable_neg, (Measure.ext_of_Ioc _ _ fun c d _ ↦ ?_).symm⟩
    rw [Measure.map_apply measurable_neg measurableSet_Ioc, Real.volume_Ioc]
    have hpre_cd : Neg.neg ⁻¹' Set.Ioc c d = Set.Ico (-d) (-c) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
      constructor <;> intro h <;> constructor <;> linarith
    rw [hpre_cd, Real.volume_Ico]
    ring_nf
  have hmp_vol : MeasurePreserving (flipCoord i) volume volume := by
    have hfun : flipCoord i = fun x : Vec3 ↦ fun j ↦ (if j = i then Neg.neg else id) (x j) := by
      ext x j
      simp only [flipCoord, Function.update_apply]
      split_ifs with hji
      · subst hji; rfl
      · rfl
    rw [hfun]
    refine MeasureTheory.volume_preserving_pi fun j ↦ ?_
    split_ifs
    · exact hneg_real
    · exact MeasurePreserving.id volume
  have hmp : MeasurePreserving (flipCoord i) (volume.restrict U) (volume.restrict U) := by
    have h := hmp_vol.restrict_preimage hU_meas
    rwa [hpre] at h
  have hmap : Measure.map (⇑(flipCoordHomeo i)) (volume.restrict U) = volume.restrict U :=
    hmp.map_eq
  have heq : ∫ x, f (flipCoord i x) ∂(volume.restrict U) = ∫ x, f x ∂(volume.restrict U) :=
    ((flipCoordHomeo i).measurableEmbedding.integral_map f).symm.trans (by rw [hmap])
  simp_rw [hf] at heq
  rw [integral_neg] at heq
  linarith

private lemma integral_rotZ_two_mul_vec (τ : ℝ) :
    (∫ s in τ..(τ + 2 * Real.pi), (![Real.cos (2 * s), -Real.sin (2 * s), 0] : Vec3)) = 0 := by
  have hcont : Continuous (fun s : ℝ ↦ (![Real.cos (2 * s), -Real.sin (2 * s), 0] : Vec3)) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
    · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg
    · exact continuous_const
  ext i
  have hproj := ContinuousLinearMap.intervalIntegral_comp_comm
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)
    (hcont.intervalIntegrable (μ := volume) τ (τ + 2 * Real.pi))
  change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)
    (∫ s in τ..(τ + 2 * Real.pi), (![Real.cos (2 * s), -Real.sin (2 * s), 0] : Vec3)) = 0
  rw [← hproj]
  fin_cases i
  · change ∫ s in τ..(τ + 2 * Real.pi), Real.cos (2 * s) = 0
    have hcomp := intervalIntegral.integral_comp_mul_left Real.cos (show (2 : ℝ) ≠ 0 by norm_num)
      (a := τ) (b := τ + 2 * Real.pi)
    rw [hcomp, integral_cos]
    have harg : 2 * (τ + 2 * Real.pi) = (2 * τ + 2 * Real.pi) + 2 * Real.pi := by ring
    rw [harg, Real.sin_add_two_pi, Real.sin_add_two_pi]
    ring
  · change ∫ s in τ..(τ + 2 * Real.pi), -Real.sin (2 * s) = 0
    rw [intervalIntegral.integral_neg]
    have hcomp := intervalIntegral.integral_comp_mul_left Real.sin (show (2 : ℝ) ≠ 0 by norm_num)
      (a := τ) (b := τ + 2 * Real.pi)
    rw [hcomp, integral_sin]
    have harg : 2 * (τ + 2 * Real.pi) = (2 * τ + 2 * Real.pi) + 2 * Real.pi := by ring
    rw [harg, Real.cos_add_two_pi, Real.cos_add_two_pi]
    ring
  · simp

/-- Explicit counterexample showing that turbulent kinetic energy is not frame-indifferent even
when evaluated on an actual objective deformation velocity field $\mathbf{v}_d$: for the
steady planar extensional flow $\mathbf{v}(\mathbf{x}, s) = (x_1, -x_2, 0)$ on the cube
$[-1, 1]^3$, $\mathbf{v}_d = \mathbf{v}$ gives $k_d = 0$, whereas in the uniformly rotating frame
$\mathbf{Q}(s) = \mathbf{R}_z(s)$, $\mathbf{b}(s) = \mathbf{0}$ with period $T = 2\pi$ the
transformed deformation velocity $\hat{\mathbf{v}}_d$ yields $\hat{k}_d = 1 \neq 0$. -/
theorem exists_nonobjective_turbulentKineticEnergy :
    ∃ (μ : Measure Vec3) (v : ℝ → Vec3 → Vec3) (Q : ℝ → Mat3) (b : ℝ → Vec3)
      (T : ℝ) (y : Vec3) (t : ℝ),
      0 < μ.real Set.univ ∧
      (inertiaTensor μ).PosDef ∧
      (∀ s, Q s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      0 < T ∧
      let vd : ℝ → Vec3 → Vec3 := fun s ↦ deformationVel μ (v s)
      let vHat_d : ℝ → Vec3 → Vec3 := fun s ↦
        deformationVel (pullbackMeasure (Q s) (b s) μ)
          (transformedVel (Q s) (deriv Q s) (b s) (deriv b s) (v s))
      turbulentKineticEnergy vHat_d T y t ≠ turbulentKineticEnergy vd T (Q t *ᵥ y + b t) t := by
  let U : Set Vec3 := Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1
  let μ : Measure Vec3 := massMeasure U (fun _ ↦ 1)
  let v₀ : Vec3 → Vec3 := fun x ↦ ![x 0, -x 1, 0]
  let v : ℝ → Vec3 → Vec3 := fun _ ↦ v₀
  let Q : ℝ → Mat3 := rotZ
  let b : ℝ → Vec3 := fun _ ↦ 0
  have hμ_eq : μ = volume.restrict U := by simp [μ, massMeasure_def]
  have hU_compact : IsCompact U := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hM : 0 < μ.real Set.univ := by
    have hsub : (Set.univ.pi fun _ : Fin 3 ↦ Set.Ioc (-1 : ℝ) 1) ⊆ U :=
      Set.pi_mono fun _ _ ↦ Set.Ioc_subset_Icc_self
    have hlt : volume U < ⊤ := hU_compact.measure_lt_top
    have hvol_pos : (0 : ℝ≥0∞) < volume U := by
      have hprod : (0 : ℝ≥0∞) < volume (Set.univ.pi fun _ : Fin 3 ↦ Set.Ioc (-1 : ℝ) 1) := by
        rw [Real.volume_pi_Ioc]
        norm_num
      exact lt_of_lt_of_le hprod (measure_mono hsub)
    rw [hμ_eq, Measure.real, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos hvol_pos.ne' hlt.ne
  have hx : Integrable (fun x : Vec3 ↦ x) μ := by
    rw [hμ_eq]
    exact continuous_id.continuousOn.integrableOn_compact hU_compact
  have hv₀_cont : Continuous v₀ := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact continuous_apply 0
    · exact (continuous_apply 1).neg
    · exact continuous_const
  have hv₀ : Integrable v₀ μ := by
    rw [hμ_eq]
    exact hv₀_cont.continuousOn.integrableOn_compact hU_compact
  have hInt : ∀ i j, Integrable (fun x ↦ inertiaIntegrand x (centerOfMass μ) i j) μ := by
    intro i j
    rw [hμ_eq]
    have hc : Continuous
        (fun x : Vec3 ↦ inertiaIntegrand x (centerOfMass (volume.restrict U)) i j) := by
      simp only [inertiaIntegrand_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]
      exact (((Continuous.dotProduct (continuous_id.sub continuous_const)
        (continuous_id.sub continuous_const)).mul continuous_const).sub
        (((continuous_apply i).comp (continuous_id.sub continuous_const)).mul
          ((continuous_apply j).comp (continuous_id.sub continuous_const))))
    exact hc.continuousOn.integrableOn_compact hU_compact
  have hPos : (inertiaTensor μ).PosDef := by
    refine inertiaTensor_posDef hM hInt fun ω hω ↦ ?_
    let U₀ : Set Vec3 := Set.univ.pi fun _ : Fin 3 ↦ Set.Ioo (-1 : ℝ) 1
    have hU₀_open : IsOpen U₀ := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    have hU₀_sub : U₀ ⊆ U := Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self
    let S : Set Vec3 := {x | ω ⨯₃ (x - centerOfMass μ) ≠ 0}
    have hS_cont : Continuous (fun x ↦ ω ⨯₃ (x - centerOfMass μ)) := by
      rw [continuous_pi_iff]
      intro i
      fin_cases i <;> simp only [cross_apply]
      · exact (continuous_const.mul ((continuous_apply 2).comp
          (continuous_id.sub continuous_const))).sub
          (continuous_const.mul ((continuous_apply 1).comp (continuous_id.sub continuous_const)))
      · exact (continuous_const.mul ((continuous_apply 0).comp
          (continuous_id.sub continuous_const))).sub
          (continuous_const.mul ((continuous_apply 2).comp (continuous_id.sub continuous_const)))
      · exact (continuous_const.mul ((continuous_apply 1).comp
          (continuous_id.sub continuous_const))).sub
          (continuous_const.mul ((continuous_apply 0).comp (continuous_id.sub continuous_const)))
    have hS_open : IsOpen S := isOpen_ne_fun hS_cont continuous_const
    have hne : (U₀ ∩ S).Nonempty := by
      have hj : ∃ j : Fin 3, ω ⨯₃ Pi.single j 1 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hω
        have h0 := congr_fun (hall 0) 1
        have h1 := congr_fun (hall 0) 2
        have h2 := congr_fun (hall 1) 2
        simp [cross_apply] at h0 h1 h2
        ext i
        fin_cases i <;> simp <;> linarith
      obtain ⟨j, hj⟩ := hj
      let p : Vec3 := (1 / 2 : ℝ) • Pi.single j 1
      have h0_in : (0 : Vec3) ∈ U₀ := fun _ _ ↦ by simp
      have hp_in : p ∈ U₀ := fun i _ ↦ by
        simp only [p, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Set.mem_Ioo]
        split_ifs <;> norm_num
      by_cases h0S : (0 : Vec3) ∈ S
      · exact ⟨0, h0_in, h0S⟩
      · refine ⟨p, hp_in, ?_⟩
        intro hp0
        simp only [S, Set.mem_ofPred_eq, not_not] at h0S hp0
        have hsub : ω ⨯₃ p = 0 := by
          have : p = (p - centerOfMass μ) - (0 - centerOfMass μ) := by abel
          rw [this, map_sub, hp0, h0S, sub_zero]
        apply hj
        have hp_smul : p = (1 / 2 : ℝ) • Pi.single j 1 := rfl
        rw [hp_smul, map_smul, smul_eq_zero] at hsub
        exact hsub.resolve_left (by norm_num)
    have hvol : 0 < volume (U₀ ∩ S) := (hU₀_open.inter hS_open).measure_pos volume hne
    have hsub_meas : volume (U₀ ∩ S) ≤ (volume.restrict U) S := by
      rw [Measure.restrict_apply hS_open.measurableSet, Set.inter_comm]
      exact measure_mono (Set.inter_subset_inter_right S hU₀_sub)
    have hpos_res : 0 < (volume.restrict U) S := lt_of_lt_of_le hvol hsub_meas
    dsimp only [S] at hpos_res
    rw [hμ_eq] at hpos_res ⊢
    exact hpos_res.ne'
  have hxbar : centerOfMass μ = 0 := by
    ext j
    change (μ.real Set.univ)⁻¹ *
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) (∫ x, x ∂μ) = 0
    rw [← ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) hx, hμ_eq]
    simp only [ContinuousLinearMap.proj_apply]
    have hzero : ∫ x in U, x j = 0 :=
      integral_eq_zero_of_flipCoord_neg j fun x ↦ by simp [flipCoord]
    rw [hzero, mul_zero]
  have hvbar : meanVel μ v₀ = 0 := by
    ext j
    change (μ.real Set.univ)⁻¹ *
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) (∫ x, v₀ x ∂μ) = 0
    rw [← ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) hv₀, hμ_eq]
    simp only [ContinuousLinearMap.proj_apply]
    have hzero : ∫ x in U, v₀ x j = 0 :=
      integral_eq_zero_of_flipCoord_neg j fun x ↦ by
        fin_cases j <;> simp [v₀, flipCoord]
    rw [hzero, mul_zero]
  have hCrossInt : Integrable (fun x ↦ (x - centerOfMass μ) ⨯₃ (v₀ x - meanVel μ v₀)) μ := by
    rw [hμ_eq]
    have hc : Continuous (fun x ↦ (x - centerOfMass (volume.restrict U)) ⨯₃
        (v₀ x - meanVel (volume.restrict U) v₀)) := by
      rw [continuous_pi_iff]
      intro i
      fin_cases i <;> simp only [cross_apply, Pi.sub_apply]
      · exact (((continuous_apply 1).sub continuous_const).mul
          ((continuous_apply 2).comp hv₀_cont |>.sub continuous_const)).sub
          (((continuous_apply 2).sub continuous_const).mul
          ((continuous_apply 1).comp hv₀_cont |>.sub continuous_const))
      · exact (((continuous_apply 2).sub continuous_const).mul
          ((continuous_apply 0).comp hv₀_cont |>.sub continuous_const)).sub
          (((continuous_apply 0).sub continuous_const).mul
          ((continuous_apply 2).comp hv₀_cont |>.sub continuous_const))
      · exact (((continuous_apply 0).sub continuous_const).mul
          ((continuous_apply 1).comp hv₀_cont |>.sub continuous_const)).sub
          (((continuous_apply 1).sub continuous_const).mul
          ((continuous_apply 0).comp hv₀_cont |>.sub continuous_const))
    exact hc.continuousOn.integrableOn_compact hU_compact
  have hL : angularMomentum μ v₀ = 0 := by
    ext j
    change μ.real Set.univ * ((μ.real Set.univ)⁻¹ *
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)
        (∫ x, (x - centerOfMass μ) ⨯₃ (v₀ x - meanVel μ v₀) ∂μ)) = 0
    rw [← ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) hCrossInt,
      hxbar, hvbar, hμ_eq]
    simp only [ContinuousLinearMap.proj_apply]
    have hzero : ∫ x in U, ((x - 0) ⨯₃ (v₀ x - 0)) j = 0 := by
      fin_cases j
      · exact integral_eq_zero_of_flipCoord_neg 1 fun x ↦ by
          simp [v₀, flipCoord, cross_apply]
      · exact integral_eq_zero_of_flipCoord_neg 2 fun x ↦ by
          simp [v₀, flipCoord, cross_apply]
      · refine integral_eq_zero_of_flipCoord_neg 0 fun x ↦ ?_
        simp [v₀, flipCoord, cross_apply]
        ring
    rw [hzero, mul_zero, mul_zero]
  have hω : optimalAngularVel μ v₀ = 0 := by
    simp [optimalAngularVel_def, hL]
  have hvd0 : deformationVel μ v₀ = v₀ := by
    ext x i
    simp [deformationVel_apply, hxbar, hvbar, hω]
  refine ⟨μ, v, Q, b, 2 * Real.pi, ![1, 0, 0], 0,
    hM, hPos, rotZ_mem_specialOrthogonalGroup, Real.two_pi_pos, ?_⟩
  dsimp only
  have hObj_y : ∀ s : ℝ,
      deformationVel (pullbackMeasure (Q s) (b s) μ)
        (transformedVel (Q s) (deriv Q s) (b s) (deriv b s) (v s)) ![1, 0, 0] =
      ![Real.cos (2 * s), -Real.sin (2 * s), 0] := by
    intro s
    change deformationVel (pullbackMeasure (Q s) (b s) μ)
      (transformedVel (Q s) (deriv Q s) (b s) (deriv b s) v₀) ![1, 0, 0] = _
    have hOrth : ∀ r, Q r * (Q r)ᵀ = 1 := fun r ↦
      mul_transpose_eq_one_of_mem_SO3 (rotZ_mem_specialOrthogonalGroup r)
    have hQderiv : deriv Q s = rotZDeriv s := by
      rw [deriv, (hasDerivAt_rotZ s).hasFDerivAt.fderiv]
      simp
    obtain ⟨qdot, hqdot, _⟩ :=
      existsUnique_crossProductMatrix_eq_mul_transpose_deriv hOrth (hasDerivAt_rotZ s)
    rw [hQderiv, deformationVel_objective (rotZ_mem_specialOrthogonalGroup s) hqdot (b s)
      (deriv b s) hM hx hv₀ hInt hCrossInt hPos.isUnit ![1, 0, 0]]
    have hrot : Q s *ᵥ (![1, 0, 0] : Vec3) + b s = ![Real.cos s, Real.sin s, 0] := by
      ext i
      fin_cases i <;> simp [Q, b, rotZ]
    have hvd_val : deformationVel μ v₀ (![Real.cos s, Real.sin s, 0]) =
        ![Real.cos s, -Real.sin s, 0] := by
      rw [hvd0]
      ext i
      fin_cases i <;> simp [v₀]
    rw [hrot, hvd_val]
    ext i
    fin_cases i
    · simp [rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_two_mul]
      nlinarith [Real.cos_sq_add_sin_sq s]
    · simp [rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.sin_two_mul]
      ring
    · simp [rotZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrhs :
      turbulentKineticEnergy (fun s ↦ deformationVel μ (v s)) (2 * Real.pi)
        (Q 0 *ᵥ (![1, 0, 0] : Vec3) + b 0) 0 = 0 := by
    have hconst : ∀ s : ℝ, deformationVel μ (v s) (Q 0 *ᵥ (![1, 0, 0] : Vec3) + b 0) =
        ![1, 0, 0] := by
      intro s
      change deformationVel μ v₀ (Q 0 *ᵥ (![1, 0, 0] : Vec3) + b 0) = _
      rw [hvd0]
      ext i
      fin_cases i <;> simp [Q, b, v₀, rotZ]
    simp only [turbulentKineticEnergy_def, hconst, intervalIntegral.integral_const,
      add_sub_cancel_left, smul_smul]
    have hmul : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ Real.two_pi_pos.ne'
    rw [hmul]
    simp
  have hlhs :
      turbulentKineticEnergy
        (fun s ↦ deformationVel (pullbackMeasure (Q s) (b s) μ)
          (transformedVel (Q s) (deriv Q s) (b s) (deriv b s) (v s)))
        (2 * Real.pi) (![1, 0, 0] : Vec3) 0 = 1 := by
    simp only [turbulentKineticEnergy_def, hObj_y, integral_rotZ_two_mul_vec, smul_zero, sub_zero]
    have hdot : ∀ τ : ℝ,
        (![Real.cos (2 * τ), -Real.sin (2 * τ), 0] : Vec3) ⬝ᵥ
          ![Real.cos (2 * τ), -Real.sin (2 * τ), 0] = 1 := by
      intro τ
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val]
      nlinarith [Real.cos_sq_add_sin_sq (2 * τ)]
    simp only [hdot, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_one]
    exact inv_mul_cancel₀ Real.two_pi_pos.ne'
  rw [hlhs, hrhs]
  exact one_ne_zero

/-! ### 5. Lagrangian Trajectory Length Objectivity -/

/-- Lagrangian trajectory length functional (`eq:mfunc`)
$M_{t_0}^{t_1} = \int_{t_0}^{t_1} |\mathbf{v}(\mathbf{x}(s), s)|\,ds$. -/
@[expose] noncomputable def trajectoryLength (v : ℝ → Vec3 → Vec3) (x : ℝ → Vec3)
    (t₀ t₁ : ℝ) : ℝ :=
  ∫ s in t₀..t₁, Real.sqrt (v s (x s) ⬝ᵥ v s (x s))

/-- Unfolding lemma for `trajectoryLength`. -/
lemma trajectoryLength_def (v : ℝ → Vec3 → Vec3) (x : ℝ → Vec3) (t₀ t₁ : ℝ) :
    trajectoryLength v x t₀ t₁ = ∫ s in t₀..t₁, Real.sqrt (v s (x s) ⬝ᵥ v s (x s)) := rfl

@[simp]
lemma trajectoryLength_apply (v : ℝ → Vec3 → Vec3) (x : ℝ → Vec3) (t₀ t₁ : ℝ) :
    trajectoryLength v x t₀ t₁ = ∫ s in t₀..t₁, Real.sqrt (v s (x s) ⬝ᵥ v s (x s)) := rfl

/-- Frame-indifference of the Lagrangian trajectory length evaluated along the objective
deformation velocity $\mathbf{v}_d$ (`eq:mfunc`):
$\hat{M}_{t_0}^{t_1}(\mathbf{y}) = M_{t_0}^{t_1}(\mathbf{x})$. -/
theorem trajectoryLength_objective {μ : ℝ → Measure Vec3} {v : ℝ → Vec3 → Vec3}
    {x y : ℝ → Vec3} {Q : ℝ → Mat3} {Qdot : ℝ → Mat3} {b bdot : ℝ → Vec3} {t₀ t₁ : ℝ}
    (hx : ∀ s, x s = Q s *ᵥ y s + b s)
    (hQ : ∀ s, Q s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hqdot : ∀ s, ∃ qdot : Vec3, TauCeti.crossProductMatrix ℝ qdot = Qdot s * (Q s)ᵀ)
    (hM : ∀ s, 0 < (μ s).real Set.univ)
    (hintX : ∀ s, Integrable (fun z : Vec3 ↦ z) (μ s))
    (hv : ∀ s, Integrable (v s) (μ s))
    (hInt : ∀ s i j, Integrable (fun z ↦ inertiaIntegrand z (centerOfMass (μ s)) i j) (μ s))
    (hCrossInt : ∀ s, Integrable
      (fun z ↦ (z - centerOfMass (μ s)) ⨯₃ (v s z - meanVel (μ s) (v s))) (μ s))
    (hInv : ∀ s, IsUnit (inertiaTensor (μ s))) :
    trajectoryLength
      (fun s ↦ deformationVel (pullbackMeasure (Q s) (b s) (μ s))
        (transformedVel (Q s) (Qdot s) (b s) (bdot s) (v s))) y t₀ t₁ =
      trajectoryLength (fun s ↦ deformationVel (μ s) (v s)) x t₀ t₁ := by
  simp only [trajectoryLength_apply]
  congr 1
  ext s
  obtain ⟨qdot, hq⟩ := hqdot s
  rw [deformationVel_objective (hQ s) hq (b s) (bdot s) (hM s) (hintX s) (hv s)
    (hInt s) (hCrossInt s) (hInv s) (y s), ← hx s, so3_transpose_mulVec_dotProduct (hQ s)]

end Papers.arxiv_2212_06617
