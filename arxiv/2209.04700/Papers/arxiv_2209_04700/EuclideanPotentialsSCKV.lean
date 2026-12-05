module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "Quadratic first integrals of constrained autonomous conservative dynamical systems with
   fixed energy", arXiv:2209.04700 (v1), https://arxiv.org/abs/2209.04700, DOI:
   https://doi.org/10.3390/sym14091870. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2209_04700.EuclideanPotentials

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Euclidean 2D Potentials at Zero Energy: Special Conformal Killing Vector Case

Formalization of Subsection 4.2 of Mitsopoulos and Tsamparlis (`arXiv:2209.04700v1`, Section 4
`sec.example1`, equations `eq.cons.pot12.1`--`eq.cons.pot15`), proved under standard Lean axioms.

## Main declarations
- `sckvOneField`, `sckvOneForm`, `sckvOneFactor`, `sckvTwoField`, `sckvTwoForm`, `sckvTwoFactor`,
  `symmCovDerivOneForm_sckvOneForm`, `symmCovDerivOneForm_sckvTwoForm`,
  `isConformalKillingFieldWith_sckvOneField`, `isConformalKillingFieldWith_sckvTwoField`,
  `hessian_sckvOneFactor`, `hessian_sckvTwoFactor`, `isConformalKillingTensor2With_sckvOneForm`:
  the two special conformal Killing vector fields `B₁`, `B₂` of `E²` and vanishing Hessians of
  their conformal factors `ψ₁ = x`, `ψ₂ = y`.
- `sckvReducedLFI`, `qfiTypeTwo_sckv_eq_sckvReducedLFI`, `isTypeTwoQFICondition_sckv_of_pde`,
  `isConstrainedQFI_sckvReducedLFI`, `sckvPotential`, `sckvPotential_satisfies_pde`,
  `isConstrainedQFI_sckvPotential`, `totalEnergyAt_sckvPotential_zero_iff`: reduced LFI
  `eq.cons.pot12.1`, PDE `eq.cons.pot12.2`, integrable potential `V = M(y/r²)/r⁴`
  (`eq.cons.pot12.3`), zero-time LFI (`eq.cons.pot12.4`), and energy constraint (`eq.cons.pot12.5`).
- `hasDerivWithinAt_radiusSq_div_x_of_sckvReducedLFI`, `circular_orbit_of_sckvReducedLFI_zero`,
  `sckvReducedLFI_polar_eq`, `polar_circular_orbit_of_polar_ode`,
  `sckv_polar_energy_constraint_eq`, `sckv_circular_angular_velocity_sq_eq`,
  `sckv_circular_time_integral_eq`, `sckv_circular_trajectory_time_integral_eq`,
  `nonvacuous_sckv_circular_orbit`: circular orbits `x² + y² = c₁ x` (`r = c₁ cos θ`), angular
  equation `eq.cons.pot14`--`eq.cons.pot15`, `intervalIntegral` time formula, and a concrete
  non-vacuous constrained trajectory witness.

## Source correspondence
`main.tex`, Section 4.2 (lines 421--495):
`eq.cons.pot12.1`--`eq.cons.pot15`.

## Formalization Notes
None.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Set TopologicalSpace
open TauCeti.Manifold VectorField
open scoped ContDiff Interval Manifold Topology

noncomputable section

namespace Papers.arxiv_2209_04700

section SCKVCase

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((1 / g x) • f' - (f x / g x ^ 2) • g') x := by
  have heq : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ := funext fun y ↦ div_eq_mul_inv _ _
  rw [heq]
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x :=
    (hasDerivAt_inv hx).comp_hasFDerivAt x hg
  refine (hf.mul hinv).congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  field_simp; ring

/-! ### 1. The Two Special Conformal Killing Vectors `B₁` and `B₂` of `E²` -/

private def sckvOneVec (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![((q 0 ^ 2 - q 1 ^ 2) / 2), q 0 * q 1]

private def sckvTwoVec (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q 0 * q 1, ((q 1 ^ 2 - q 0 ^ 2) / 2)]

@[simp] private lemma sckvOneVec_apply_zero (q : EuclideanSpace ℝ (Fin 2)) :
    sckvOneVec q 0 = (q 0 ^ 2 - q 1 ^ 2) / 2 := by
  simp [sckvOneVec]

@[simp] private lemma sckvOneVec_apply_one (q : EuclideanSpace ℝ (Fin 2)) :
    sckvOneVec q 1 = q 0 * q 1 := by
  simp [sckvOneVec]

@[simp] private lemma sckvTwoVec_apply_zero (q : EuclideanSpace ℝ (Fin 2)) :
    sckvTwoVec q 0 = q 0 * q 1 := by
  simp [sckvTwoVec]

@[simp] private lemma sckvTwoVec_apply_one (q : EuclideanSpace ℝ (Fin 2)) :
    sckvTwoVec q 1 = (q 1 ^ 2 - q 0 ^ 2) / 2 := by
  simp [sckvTwoVec]

/-- The first special conformal Killing vector field `B₁ = ((x² - y²) / 2, x y)` on
`U : Opens (EuclideanSpace ℝ (Fin 2))`. -/
def sckvOneField (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p :=
  eucVecField U (fun q ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![((q.1 0 ^ 2 - q.1 1 ^ 2) / 2), q.1 0 * q.1 1]) p

theorem sckvOneField_def (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    sckvOneField U p = eucVecField U (fun q ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![((q.1 0 ^ 2 - q.1 1 ^ 2) / 2), q.1 0 * q.1 1]) p := by rfl

/-- The first special conformal Killing 1-form `B_{(1)a} = ((x² - y²) / 2, x y)`. -/
def sckvOneForm (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p →L[ℝ] ℝ :=
  eucOneForm U (fun q ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![((q.1 0 ^ 2 - q.1 1 ^ 2) / 2), q.1 0 * q.1 1]) p

theorem sckvOneForm_def (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    sckvOneForm U p = eucOneForm U (fun q ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![((q.1 0 ^ 2 - q.1 1 ^ 2) / 2), q.1 0 * q.1 1]) p := by rfl

@[simp, grind =] theorem sckvOneForm_apply (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    sckvOneForm U p v =
      ((p.1 0 ^ 2 - p.1 1 ^ 2) / 2) * (eucCoord p v) 0 +
        (p.1 0 * p.1 1) * (eucCoord p v) 1 := by
  rw [sckvOneForm_def, eucOneForm_apply_coord]; simp

/-- Conformal factor `ψ₁(x, y) = x` of `B₁`. -/
def sckvOneFactor (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) : ℝ :=
  p.1 0

theorem sckvOneFactor_def (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    sckvOneFactor U p = p.1 0 := by rfl

@[simp, grind =] theorem sckvOneFactor_apply (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    sckvOneFactor U p = p.1 0 := by rfl

/-- The second special conformal Killing vector field `B₂ = (x y, (y² - x²) / 2)` on
`U : Opens (EuclideanSpace ℝ (Fin 2))`. -/
def sckvTwoField (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p :=
  eucVecField U (fun q ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![q.1 0 * q.1 1, ((q.1 1 ^ 2 - q.1 0 ^ 2) / 2)]) p

theorem sckvTwoField_def (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    sckvTwoField U p = eucVecField U (fun q ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![q.1 0 * q.1 1, ((q.1 1 ^ 2 - q.1 0 ^ 2) / 2)]) p := by rfl

/-- The second special conformal Killing 1-form `B_{(2)a} = (x y, (y² - x²) / 2)`. -/
def sckvTwoForm (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p →L[ℝ] ℝ :=
  eucOneForm U (fun q ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![q.1 0 * q.1 1, ((q.1 1 ^ 2 - q.1 0 ^ 2) / 2)]) p

theorem sckvTwoForm_def (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    sckvTwoForm U p = eucOneForm U (fun q ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![q.1 0 * q.1 1, ((q.1 1 ^ 2 - q.1 0 ^ 2) / 2)]) p := by rfl

@[simp, grind =] theorem sckvTwoForm_apply (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    sckvTwoForm U p v =
      (p.1 0 * p.1 1) * (eucCoord p v) 0 +
        ((p.1 1 ^ 2 - p.1 0 ^ 2) / 2) * (eucCoord p v) 1 := by
  rw [sckvTwoForm_def, eucOneForm_apply_coord]; simp

/-- Conformal factor `ψ₂(x, y) = y` of `B₂`. -/
def sckvTwoFactor (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) : ℝ :=
  p.1 1

theorem sckvTwoFactor_def (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    sckvTwoFactor U p = p.1 1 := by rfl

@[simp, grind =] theorem sckvTwoFactor_apply (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    sckvTwoFactor U p = p.1 1 := by rfl

theorem sharp_sckvOneForm (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    (eucMetric2On U).sharp p (sckvOneForm U p) = sckvOneField U p :=
  sharp_eucOneForm U _ p

theorem sharp_sckvTwoForm (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    (eucMetric2On U).sharp p (sckvTwoForm U p) = sckvTwoField U p :=
  sharp_eucOneForm U _ p

private lemma contDiff_sckvOneVec : ContDiff ℝ ∞ sckvOneVec := by
  have hx : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hy : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hpi : ContDiff ℝ ∞
      (fun (q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦
        ![((q 0 ^ 2 - q 1 ^ 2) / 2), q 0 * q 1] i) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact ((hx.pow 2).sub (hy.pow 2)).div_const 2
    · exact hx.mul hy
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp hpi

private lemma contDiff_sckvTwoVec : ContDiff ℝ ∞ sckvTwoVec := by
  have hx : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hy : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hpi : ContDiff ℝ ∞
      (fun (q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦
        ![q 0 * q 1, ((q 1 ^ 2 - q 0 ^ 2) / 2)] i) := by
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact hx.mul hy
    · exact ((hy.pow 2).sub (hx.pow 2)).div_const 2
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp hpi

theorem contMDiff_sckvOneField (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞
      (T% (sckvOneField U)) :=
  contMDiff_eucVecField_iff.2 (contDiff_sckvOneVec.contMDiff.comp contMDiff_subtype_val)

theorem contMDiff_sckvOneForm (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) ∞
      (fun p : U ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (E := fun q : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q →L[ℝ] ℝ)
        p (sckvOneForm U p)) :=
  contMDiff_eucOneForm_iff.2 (contDiff_sckvOneVec.contMDiff.comp contMDiff_subtype_val)

theorem contMDiff_sckvOneFactor (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ (sckvOneFactor U) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contMDiff.comp contMDiff_subtype_val

theorem contMDiff_sckvTwoField (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).tangent ∞
      (T% (sckvTwoField U)) :=
  contMDiff_eucVecField_iff.2 (contDiff_sckvTwoVec.contMDiff.comp contMDiff_subtype_val)

theorem contMDiff_sckvTwoForm (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) ∞
      (fun p : U ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (E := fun q : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q →L[ℝ] ℝ)
        p (sckvTwoForm U p)) :=
  contMDiff_eucOneForm_iff.2 (contDiff_sckvTwoVec.contMDiff.comp contMDiff_subtype_val)

theorem contMDiff_sckvTwoFactor (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ (sckvTwoFactor U) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contMDiff.comp contMDiff_subtype_val

private lemma hasFDerivAt_sckvOneVec (q : EuclideanSpace ℝ (Fin 2)) :
    let xP := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let yP := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv
    HasFDerivAt sckvOneVec
      (e.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![q 0 • xP - q 1 • yP, q 1 • xP + q 0 • yP])) q := by
  intro xP yP e
  have hx : HasFDerivAt xP (xP : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) q := xP.hasFDerivAt
  have hy : HasFDerivAt yP (yP : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) q := yP.hasFDerivAt
  have h0 : HasFDerivAt (fun z ↦ (xP z ^ 2 - yP z ^ 2) / 2) (q 0 • xP - q 1 • yP) q := by
    refine (hasFDerivAt_div_real ((hx.pow 2).sub (hy.pow 2))
      (hasFDerivAt_const (2 : ℝ) q) two_ne_zero).congr_fderiv ?_
    ext v
    simp only [sub_apply, smul_apply, zero_apply, smul_eq_mul,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    have hx0 : xP v = v 0 := rfl
    have hy0 : yP v = v 1 := rfl
    have hxq : xP q = q 0 := rfl
    have hyq : yP q = q 1 := rfl
    rw [hx0, hy0, hxq, hyq]; ring
  have h1 : HasFDerivAt (fun z ↦ xP z * yP z) (q 1 • xP + q 0 • yP) q := by
    refine (hx.mul hy).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hx0 : xP v = v 0 := rfl
    have hy0 : yP v = v 1 := rfl
    have hxq : xP q = q 0 := rfl
    have hyq : yP q = q 1 := rfl
    rw [hx0, hy0, hxq, hyq]; ring
  have hpi : HasFDerivAt
      (fun (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦ ![((z 0 ^ 2 - z 1 ^ 2) / 2), z 0 * z 1] i)
      (ContinuousLinearMap.pi ![q 0 • xP - q 1 • yP, q 1 • xP + q 0 • yP]) q := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i <;> assumption
  exact e.hasFDerivAt.comp q hpi

private lemma hasFDerivAt_sckvTwoVec (q : EuclideanSpace ℝ (Fin 2)) :
    let xP := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let yP := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv
    HasFDerivAt sckvTwoVec
      (e.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![q 1 • xP + q 0 • yP, q 1 • yP - q 0 • xP])) q := by
  intro xP yP e
  have hx : HasFDerivAt xP (xP : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) q := xP.hasFDerivAt
  have hy : HasFDerivAt yP (yP : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) q := yP.hasFDerivAt
  have h0 : HasFDerivAt (fun z ↦ xP z * yP z) (q 1 • xP + q 0 • yP) q := by
    refine (hx.mul hy).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hx0 : xP v = v 0 := rfl
    have hy0 : yP v = v 1 := rfl
    have hxq : xP q = q 0 := rfl
    have hyq : yP q = q 1 := rfl
    rw [hx0, hy0, hxq, hyq]; ring
  have h1 : HasFDerivAt (fun z ↦ (yP z ^ 2 - xP z ^ 2) / 2) (q 1 • yP - q 0 • xP) q := by
    refine (hasFDerivAt_div_real ((hy.pow 2).sub (hx.pow 2))
      (hasFDerivAt_const (2 : ℝ) q) two_ne_zero).congr_fderiv ?_
    ext v
    simp only [sub_apply, smul_apply, zero_apply, smul_eq_mul,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    have hx0 : xP v = v 0 := rfl
    have hy0 : yP v = v 1 := rfl
    have hxq : xP q = q 0 := rfl
    have hyq : yP q = q 1 := rfl
    rw [hx0, hy0, hxq, hyq]; ring
  have hpi : HasFDerivAt
      (fun (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦ ![z 0 * z 1, ((z 1 ^ 2 - z 0 ^ 2) / 2)] i)
      (ContinuousLinearMap.pi ![q 1 • xP + q 0 • yP, q 1 • yP - q 0 • xP]) q := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i <;> assumption
  exact e.hasFDerivAt.comp q hpi

/-- Symmetrized covariant derivative `B_{(1)(a;b)} = x δ_{ab}`. -/
theorem symmCovDerivOneForm_sckvOneForm (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    (eucMetric2On U).symmCovDerivOneForm (sckvOneForm U) p =
      sckvOneFactor U p • eucMetric2On U p := by
  ext u v
  have hsckv : sckvOneForm U = eucOneForm U (sckvOneVec ∘ Subtype.val) := rfl
  have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (sckvOneVec ∘ Subtype.val : U → EuclideanSpace ℝ (Fin 2)) p :=
    (contDiff_sckvOneVec.contMDiff.comp contMDiff_subtype_val).mdifferentiable (by simp) p
  have hfd := hasFDerivAt_sckvOneVec p.1
  have hmv (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (sckvOneVec ∘ Subtype.val) p w 0 =
        p.1 0 * (eucCoord p w) 0 - p.1 1 * (eucCoord p w) 1 ∧
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (sckvOneVec ∘ Subtype.val) p w 1 =
        p.1 1 * (eucCoord p w) 0 + p.1 0 * (eucCoord p w) 1 := by
    rw [mvfderiv_euc_comp_val hfd.differentiableAt w, hfd.fderiv]
    constructor <;> simp
  rw [hsckv, symmCovDerivOneForm_eucOneForm hd u v, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, (hmv u).1, (hmv u).2, (hmv v).1, (hmv v).2]
  rw [smul_apply, smul_apply, smul_eq_mul, sckvOneFactor_apply, eucMetric2On_apply_coord]
  ring

/-- Symmetrized covariant derivative `B_{(2)(a;b)} = y δ_{ab}`. -/
theorem symmCovDerivOneForm_sckvTwoForm (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    (eucMetric2On U).symmCovDerivOneForm (sckvTwoForm U) p =
      sckvTwoFactor U p • eucMetric2On U p := by
  ext u v
  have hsckv : sckvTwoForm U = eucOneForm U (sckvTwoVec ∘ Subtype.val) := rfl
  have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (sckvTwoVec ∘ Subtype.val : U → EuclideanSpace ℝ (Fin 2)) p :=
    (contDiff_sckvTwoVec.contMDiff.comp contMDiff_subtype_val).mdifferentiable (by simp) p
  have hfd := hasFDerivAt_sckvTwoVec p.1
  have hmv (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (sckvTwoVec ∘ Subtype.val) p w 0 =
        p.1 1 * (eucCoord p w) 0 + p.1 0 * (eucCoord p w) 1 ∧
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (sckvTwoVec ∘ Subtype.val) p w 1 =
        p.1 1 * (eucCoord p w) 1 - p.1 0 * (eucCoord p w) 0 := by
    rw [mvfderiv_euc_comp_val hfd.differentiableAt w, hfd.fderiv]
    constructor <;> simp
  rw [hsckv, symmCovDerivOneForm_eucOneForm hd u v, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, (hmv u).1, (hmv u).2, (hmv v).1, (hmv v).2]
  rw [smul_apply, smul_apply, smul_eq_mul, sckvTwoFactor_apply, eucMetric2On_apply_coord]
  ring

/-- `B₁ = ((x² - y²) / 2, x y)` is a conformal Killing vector field of `E²` with conformal factor
`ψ₁ = x`. -/
theorem isConformalKillingFieldWith_sckvOneField (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    (eucMetric2On U).IsConformalKillingFieldWith (sckvOneFactor U) (sckvOneField U) := by
  have hsh : (fun p : U ↦ (eucMetric2On U).sharp p (sckvOneForm U p)) = sckvOneField U :=
    funext (sharp_sckvOneForm U)
  rw [← hsh]
  exact ((eucMetric2On U).isConformalKillingFieldWith_sharp_iff (contMDiff_sckvOneForm U)
    (sckvOneFactor U)).2 (symmCovDerivOneForm_sckvOneForm U)

/-- `B₂ = (x y, (y² - x²) / 2)` is a conformal Killing vector field of `E²` with conformal factor
`ψ₂ = y`. -/
theorem isConformalKillingFieldWith_sckvTwoField (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    (eucMetric2On U).IsConformalKillingFieldWith (sckvTwoFactor U) (sckvTwoField U) := by
  have hsh : (fun p : U ↦ (eucMetric2On U).sharp p (sckvTwoForm U p)) = sckvTwoField U :=
    funext (sharp_sckvTwoForm U)
  rw [← hsh]
  exact ((eucMetric2On U).isConformalKillingFieldWith_sharp_iff (contMDiff_sckvTwoForm U)
    (sckvTwoFactor U)).2 (symmCovDerivOneForm_sckvTwoForm U)

/-- Exterior derivative `dψ₁ = (1, 0)` of the conformal factor `ψ₁(x, y) = x`. -/
theorem mvfderiv_sckvOneFactor (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (sckvOneFactor U) p =
      eucOneForm U (fun _ ↦ EuclideanSpace.basisFun (Fin 2) ℝ 0) p := by
  ext v
  have hcomp : sckvOneFactor U = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ Subtype.val := rfl
  rw [hcomp, mvfderiv_euc_comp_val (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt,
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv, eucOneForm_apply_coord]
  simp

/-- Exterior derivative `dψ₂ = (0, 1)` of the conformal factor `ψ₂(x, y) = y`. -/
theorem mvfderiv_sckvTwoFactor (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (sckvTwoFactor U) p =
      eucOneForm U (fun _ ↦ EuclideanSpace.basisFun (Fin 2) ℝ 1) p := by
  ext v
  have hcomp : sckvTwoFactor U = (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘ Subtype.val := rfl
  rw [hcomp, mvfderiv_euc_comp_val (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt,
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.fderiv, eucOneForm_apply_coord]
  simp

/-- `ψ₁ = x` has vanishing Hessian (`ψ₁;ab = 0`), confirming `B₁` is a **special** CKV. -/
theorem hessian_sckvOneFactor (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    (eucMetric2On U).hessian (sckvOneFactor U) p = 0 := by
  ext u v
  change (eucMetric2On U).hessian (sckvOneFactor U) p u v = 0
  rw [← (eucMetric2On U).symmCovDerivOneForm_mvfderiv_apply (contMDiff_sckvOneFactor U) p u v,
    funext (mvfderiv_sckvOneFactor U), symmCovDerivOneForm_eucOneForm mdifferentiableAt_const u v,
    mvfderiv_const]
  simp

/-- `ψ₂ = y` has vanishing Hessian (`ψ₂;ab = 0`), confirming `B₂` is a **special** CKV. -/
theorem hessian_sckvTwoFactor (U : Opens (EuclideanSpace ℝ (Fin 2))) (p : U) :
    (eucMetric2On U).hessian (sckvTwoFactor U) p = 0 := by
  ext u v
  change (eucMetric2On U).hessian (sckvTwoFactor U) p u v = 0
  rw [← (eucMetric2On U).symmCovDerivOneForm_mvfderiv_apply (contMDiff_sckvTwoFactor U) p u v,
    funext (mvfderiv_sckvTwoFactor U), symmCovDerivOneForm_eucOneForm mdifferentiableAt_const u v,
    mvfderiv_const]
  simp

/-- `B_{(1)(a;b)} = x δ_{ab}` is a conformal Killing tensor with associated 1-form
`Y_a = ψ₁,a = (1, 0)`. -/
theorem isConformalKillingTensor2With_sckvOneForm (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    (eucMetric2On U).IsConformalKillingTensor2With
      (fun p ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (sckvOneFactor U) p)
      ((eucMetric2On U).symmCovDerivOneForm (sckvOneForm U)) := by
  have heq : (eucMetric2On U).symmCovDerivOneForm (sckvOneForm U) =
      fun p ↦ sckvOneFactor U p • eucMetric2On U p :=
    funext (symmCovDerivOneForm_sckvOneForm U)
  rw [heq]
  exact (eucMetric2On U).isConformalKillingTensor2With_smul_metric (contMDiff_sckvOneFactor U)

/-! ### 2. Reduced LFI `eq.cons.pot12.1`, PDE `eq.cons.pot12.2`, and Potential `eq.cons.pot12.3` -/

/-- The reduced linear first integral
`I_{(0)2} = ((x² - y²) / 2) x' + x y y' + c t` (`eq.cons.pot12.1`; `c = 0` in `eq.cons.pot12.4`).
-/
def sckvReducedLFI (U : Opens (EuclideanSpace ℝ (Fin 2))) (c t : ℝ) (p : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) : ℝ :=
  sckvOneForm U p v + c * t

theorem sckvReducedLFI_def (U : Opens (EuclideanSpace ℝ (Fin 2))) (c t : ℝ) (p : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    sckvReducedLFI U c t p v = sckvOneForm U p v + c * t := by rfl

@[simp, grind =] theorem sckvReducedLFI_apply (U : Opens (EuclideanSpace ℝ (Fin 2))) (c t : ℝ)
    (p : U) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    sckvReducedLFI U c t p v =
      ((p.1 0 ^ 2 - p.1 1 ^ 2) / 2) * (eucCoord p v) 0 +
        (p.1 0 * p.1 1) * (eucCoord p v) 1 + c * t := by
  rw [sckvReducedLFI_def, sckvOneForm_apply]

/-- Under the zero-energy constraint `eq.cons.pot0` and PDE `eq.cons.pot12.2`, `qfiTypeTwo`
reduces to `sckvReducedLFI` (`eq.cons.pot12.1`). -/
theorem qfiTypeTwo_sckv_eq_sckvReducedLFI {U : Opens (EuclideanSpace ℝ (Fin 2))} {V : U → ℝ}
    {c t : ℝ} {p : U} {v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p}
    (hen : totalEnergyAt (eucMetric2On U) V p v = 0)
    (hpde : ((p.1 0 ^ 2 - p.1 1 ^ 2) / 2) * eucPartialDerivX U V p +
      (p.1 0 * p.1 1) * eucPartialDerivY U V p + 2 * p.1 0 * V p = c) :
    qfiTypeTwo (eucMetric2On U) V 0 (fun _ ↦ sckvOneForm U) t p v =
      sckvReducedLFI U c t p v := by
  have hg : eucMetric2On U p v v = -2 * V p := by
    rw [totalEnergyAt_apply] at hen; linarith
  have hgrad := eucCoord_lorentzGrad U V p
  rw [qfiTypeTwo_zero_apply, symmCovDerivOneForm_sckvOneForm, smul_apply, smul_apply, smul_eq_mul,
    sckvOneFactor_apply, hg, sckvReducedLFI_def,
    sckvOneForm_apply U p (lorentzGrad (eucMetric2On U) V p), hgrad.1, hgrad.2]
  linear_combination t * hpde

/-- The PDE `((x² - y²) / 2) V_x + x y V_y + 2 x V = c` (`eq.cons.pot12.2`) implies
`IsTypeTwoQFICondition` at `ℓ = 0, E₀ = 0` (`eq.cons.pot2`) with `L = sckvOneForm U` and
`Y = dψ₁ = (1, 0)`. -/
theorem isTypeTwoQFICondition_sckv_of_pde {U : Opens (EuclideanSpace ℝ (Fin 2))} {V : U → ℝ}
    {c : ℝ} (hV : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ V)
    (hpde : ∀ p : U, ((p.1 0 ^ 2 - p.1 1 ^ 2) / 2) * eucPartialDerivX U V p +
      (p.1 0 * p.1 1) * eucPartialDerivY U V p + 2 * p.1 0 * V p = c) :
    IsTypeTwoQFICondition (eucMetric2On U) V 0 0 (fun _ ↦ sckvOneForm U)
      (fun _ p ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (sckvOneFactor U) p) := by
  refine (isTypeTwoQFICondition_zero_iff (eucMetric2On U) V _ _).2
    ⟨hV, contMDiff_sckvOneForm U, isConformalKillingTensor2With_sckvOneForm U, fun p u ↦ ?_⟩
  have hfun : (fun y : U ↦ sckvOneForm U y (lorentzGrad (eucMetric2On U) V y)) =
      fun y : U ↦ c - 2 * sckvOneFactor U y * V y := by
    funext y
    have hgrad := eucCoord_lorentzGrad U V y
    rw [sckvOneForm_apply, sckvOneFactor_apply, hgrad.1, hgrad.2]
    linarith [hpde y]
  have hV_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) V p :=
    (hV p).mdifferentiableAt (by simp)
  have hψ_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) (sckvOneFactor U) p :=
    (contMDiff_sckvOneFactor U p).mdifferentiableAt (by simp)
  have hmv : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun y ↦ c - 2 * sckvOneFactor U y * V y) p u =
      -2 * sckvOneFactor U p * mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) V p u -
        2 * V p * mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (sckvOneFactor U) p u := by
    have heq : (fun y : U ↦ c - 2 * sckvOneFactor U y * V y) =
        (fun _ ↦ c) - (fun _ : U ↦ (2 : ℝ)) * (sckvOneFactor U * V) := by
      funext y; simp [mul_assoc]
    have hmul := (mdifferentiableAt_const (c := (2 : ℝ))).mul (hψ_diff.mul hV_diff)
    rw [heq, mvfderiv_sub mdifferentiableAt_const hmul, mvfderiv_const,
      mvfderiv_mul mdifferentiableAt_const (hψ_diff.mul hV_diff), mvfderiv_const,
      mvfderiv_mul hψ_diff hV_diff]
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, _root_.zero_apply,
      Pi.mul_apply, smul_eq_mul]
    ring
  rw [hfun, hmv, symmCovDerivOneForm_sckvOneForm, smul_apply, smul_apply, smul_eq_mul,
    apply_apply_lorentzGrad]
  ring

/-- Consequently, `sckvReducedLFI U c` (`eq.cons.pot12.1`) is a constrained first integral at
`E₀ = 0` whenever `V` solves `eq.cons.pot12.2`. -/
theorem isConstrainedQFI_sckvReducedLFI {U : Opens (EuclideanSpace ℝ (Fin 2))} {V : U → ℝ} {c : ℝ}
    (hV : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ V)
    (hpde : ∀ p : U, ((p.1 0 ^ 2 - p.1 1 ^ 2) / 2) * eucPartialDerivX U V p +
      (p.1 0 * p.1 1) * eucPartialDerivY U V p + 2 * p.1 0 * V p = c) :
    IsConstrainedQFI (eucMetric2On U) V 0 (sckvReducedLFI U c) := by
  have hqfi := isConstrainedQFI_qfiTypeTwo_zero (eucMetric2On U)
    (isTypeTwoQFICondition_sckv_of_pde hV hpde)
  rw [isConstrainedQFI_iff] at hqfi ⊢
  intro γ s hconn hγ t₁ t₂ ht₁ ht₂
  have h1 := qfiTypeTwo_sckv_eq_sckvReducedLFI (t := t₁) (hγ.energy_eq t₁ ht₁) (hpde (γ t₁))
  have h2 := qfiTypeTwo_sckv_eq_sckvReducedLFI (t := t₂) (hγ.energy_eq t₂ ht₂) (hpde (γ t₂))
  rw [← h1, ← h2]
  exact hqfi hconn hγ ht₁ ht₂

/-- The potential `V(x, y) = M(y / (x² + y²)) / (x² + y²)²` (`eq.cons.pot12.3`) on
`eucPuncturedOpen = E² \ {0}`. -/
def sckvPotential (M : ℝ → ℝ) (p : eucPuncturedOpen) : ℝ :=
  M (p.1 1 / (p.1 0 ^ 2 + p.1 1 ^ 2)) / (p.1 0 ^ 2 + p.1 1 ^ 2) ^ 2

theorem sckvPotential_def (M : ℝ → ℝ) (p : eucPuncturedOpen) :
    sckvPotential M p = M (p.1 1 / (p.1 0 ^ 2 + p.1 1 ^ 2)) / (p.1 0 ^ 2 + p.1 1 ^ 2) ^ 2 := by
  rfl

@[simp, grind =] theorem sckvPotential_apply (M : ℝ → ℝ) (p : eucPuncturedOpen) :
    sckvPotential M p = M (p.1 1 / (p.1 0 ^ 2 + p.1 1 ^ 2)) / (p.1 0 ^ 2 + p.1 1 ^ 2) ^ 2 := by
  rfl

theorem contMDiff_sckvPotential {M : ℝ → ℝ} (hM : ContDiff ℝ ∞ M) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞ (sckvPotential M) := by
  intro p
  have hx : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hy : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hr2 : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 ^ 2 + q 1 ^ 2) :=
    (hx.pow 2).add (hy.pow 2)
  have hrne : p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0 := (eucPuncturedOpen_sum_sq_pos p).ne'
  have hM_comp : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ M (q 1 / (q 0 ^ 2 + q 1 ^ 2))) p.1 :=
    hM.contDiffAt.comp p.1 (hy.contDiffAt.div hr2.contDiffAt hrne)
  have hc : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ M (q 1 / (q 0 ^ 2 + q 1 ^ 2)) / (q 0 ^ 2 + q 1 ^ 2) ^ 2)
      p.1 :=
    hM_comp.div ((hr2.pow 2).contDiffAt) (pow_ne_zero 2 hrne)
  exact hc.contMDiffAt.comp p (contMDiff_subtype_val p)

private lemma hasFDerivAt_sckvAmbient {M : ℝ → ℝ} (hM : Differentiable ℝ M)
    (p : eucPuncturedOpen) :
    let x := p.1 0
    let y := p.1 1
    let r2 := x ^ 2 + y ^ 2
    let w := y / r2
    let m' := deriv M w
    let m := M w
    let xP := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let yP := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦
        M (q 1 / (q 0 ^ 2 + q 1 ^ 2)) / (q 0 ^ 2 + q 1 ^ 2) ^ 2)
      (((-2 * x * y * m' - 4 * x * r2 * m) / r2 ^ 4) • xP +
        (((x ^ 2 - y ^ 2) * m' - 4 * y * r2 * m) / r2 ^ 4) • yP) p.1 := by
  intro x y r2 w m' m xP yP
  have hx : HasFDerivAt xP (xP : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p.1 := xP.hasFDerivAt
  have hy : HasFDerivAt yP (yP : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p.1 := yP.hasFDerivAt
  have hrne : r2 ≠ 0 := (eucPuncturedOpen_sum_sq_pos p).ne'
  have hr2 : HasFDerivAt (fun q ↦ xP q ^ 2 + yP q ^ 2) ((2 * x) • xP + (2 * y) • yP) p.1 := by
    convert (hx.pow 2).add (hy.pow 2) using 1
    ext v; simp [xP, yP, x, y]
  have hw : HasFDerivAt (fun q ↦ yP q / (xP q ^ 2 + yP q ^ 2))
      ((1 / r2) • yP - (y / r2 ^ 2) • ((2 * x) • xP + (2 * y) • yP)) p.1 :=
    hasFDerivAt_div_real hy hr2 hrne
  have hMc : HasFDerivAt (fun q ↦ M (yP q / (xP q ^ 2 + yP q ^ 2)))
      (m' • ((1 / r2) • yP - (y / r2 ^ 2) • ((2 * x) • xP + (2 * y) • yP))) p.1 :=
    (hM w).hasDerivAt.comp_hasFDerivAt p.1 hw
  have hr4 : HasFDerivAt (fun q ↦ (xP q ^ 2 + yP q ^ 2) ^ 2)
      ((2 * r2) • ((2 * x) • xP + (2 * y) • yP)) p.1 := by
    convert hr2.pow 2 using 1
    ext v
    simp only [smul_apply, add_apply, smul_eq_mul, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    have hxq : xP p.1 = x := rfl
    have hyq : yP p.1 = y := rfl
    rw [hxq, hyq]; dsimp only [r2]; ring
  have hdiv := hasFDerivAt_div_real hMc hr4 (pow_ne_zero 2 hrne)
  refine hdiv.congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  have hx0 : xP v = v 0 := rfl
  have hy0 : yP v = v 1 := rfl
  have hx_val : xP p.1 = x := rfl
  have hy_val : yP p.1 = y := rfl
  rw [hx0, hy0, hx_val, hy_val]
  dsimp only [r2, w, m', m] at hrne ⊢
  field_simp; ring

theorem eucPartialDerivX_sckvPotential {M : ℝ → ℝ} (hM : Differentiable ℝ M)
    (p : eucPuncturedOpen) :
    let x := p.1 0
    let y := p.1 1
    let r2 := x ^ 2 + y ^ 2
    eucPartialDerivX eucPuncturedOpen (sckvPotential M) p =
      (-2 * x * y * deriv M (y / r2) - 4 * x * r2 * M (y / r2)) / r2 ^ 4 := by
  have hcomp : sckvPotential M =
      (fun q : EuclideanSpace ℝ (Fin 2) ↦
        M (q 1 / (q 0 ^ 2 + q 1 ^ 2)) / (q 0 ^ 2 + q 1 ^ 2) ^ 2) ∘ Subtype.val := rfl
  rw [hcomp, eucPartialDerivX_comp_val_of_hasFDerivAt (hasFDerivAt_sckvAmbient hM p)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hb0 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1 := by simp
  have hb1 : EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 0 := by simp
  rw [hb0, hb1]; ring

theorem eucPartialDerivY_sckvPotential {M : ℝ → ℝ} (hM : Differentiable ℝ M)
    (p : eucPuncturedOpen) :
    let x := p.1 0
    let y := p.1 1
    let r2 := x ^ 2 + y ^ 2
    eucPartialDerivY eucPuncturedOpen (sckvPotential M) p =
      ((x ^ 2 - y ^ 2) * deriv M (y / r2) - 4 * y * r2 * M (y / r2)) / r2 ^ 4 := by
  have hcomp : sckvPotential M =
      (fun q : EuclideanSpace ℝ (Fin 2) ↦
        M (q 1 / (q 0 ^ 2 + q 1 ^ 2)) / (q 0 ^ 2 + q 1 ^ 2) ^ 2) ∘ Subtype.val := rfl
  rw [hcomp, eucPartialDerivY_comp_val_of_hasFDerivAt (hasFDerivAt_sckvAmbient hM p)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hb0 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0 := by simp
  have hb1 : EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 1 := by simp
  rw [hb0, hb1]; ring

/-- The potential `sckvPotential M` (`eq.cons.pot12.3`) solves PDE `eq.cons.pot12.2` with `c = 0`.
-/
theorem sckvPotential_satisfies_pde {M : ℝ → ℝ} (hM : Differentiable ℝ M)
    (p : eucPuncturedOpen) :
    ((p.1 0 ^ 2 - p.1 1 ^ 2) / 2) * eucPartialDerivX eucPuncturedOpen (sckvPotential M) p +
      (p.1 0 * p.1 1) * eucPartialDerivY eucPuncturedOpen (sckvPotential M) p +
      2 * p.1 0 * sckvPotential M p = 0 := by
  rw [eucPartialDerivX_sckvPotential hM, eucPartialDerivY_sckvPotential hM, sckvPotential_apply]
  have hrne : p.1 0 ^ 2 + p.1 1 ^ 2 ≠ 0 := (eucPuncturedOpen_sum_sq_pos p).ne'
  field_simp; ring

/-- The zero-time LFI `I_{(0)2} = ((x² - y²) / 2) x' + x y y'` (`eq.cons.pot12.4`) is a
constrained first integral of `sckvPotential M` at `E₀ = 0`. -/
theorem isConstrainedQFI_sckvPotential {M : ℝ → ℝ} (hM : ContDiff ℝ ∞ M) :
    IsConstrainedQFI (eucMetric2On eucPuncturedOpen) (sckvPotential M) 0
      (sckvReducedLFI eucPuncturedOpen 0) :=
  isConstrainedQFI_sckvReducedLFI (contMDiff_sckvPotential hM)
    (sckvPotential_satisfies_pde (hM.differentiable (by simp)))

/-- Zero-energy constraint for `sckvPotential M` (`eq.cons.pot12.5`):
`x'² + y'² + 2 M(y / r²) / r⁴ = 0`. -/
theorem totalEnergyAt_sckvPotential_zero_iff {M : ℝ → ℝ} {γ : ℝ → eucPuncturedOpen} {s : Set ℝ}
    {t : ℝ} (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t)
    (ht : UniqueDiffWithinAt ℝ s t) :
    totalEnergyAt (eucMetric2On eucPuncturedOpen) (sckvPotential M) (γ t)
        (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t) = 0 ↔
      (derivWithin (fun r ↦ (γ r).1 0) s t) ^ 2 +
        (derivWithin (fun r ↦ (γ r).1 1) s t) ^ 2 +
        2 * M ((γ t).1 1 / ((γ t).1 0 ^ 2 + (γ t).1 1 ^ 2)) /
          ((γ t).1 0 ^ 2 + (γ t).1 1 ^ 2) ^ 2 = 0 := by
  rw [totalEnergyAt_eucMetric2On_zero_iff hγ ht, sckvPotential_apply, mul_div_assoc']

/-! ### 3. Circular Orbits `eq.cons.pot12.6`–`eq.cons.pot13` and Time Integral `eq.cons.pot15` -/

/-- Along any curve avoiding `x = 0` where `((x² - y²) / 2) x' + x y y' = 0` (`eq.cons.pot12.6`),
the ratio `r² / x = (x² + y²) / x` has zero derivative. -/
theorem hasDerivWithinAt_radiusSq_div_x_of_sckvReducedLFI {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {γ : ℝ → U} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t)
    (hx : (γ t).1 0 ≠ 0)
    (hI₂ : sckvReducedLFI U 0 t (γ t) (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t) =
      0) :
    HasDerivWithinAt (fun τ ↦ ((γ τ).1 0 ^ 2 + (γ τ).1 1 ^ 2) / (γ τ).1 0) 0 s t := by
  have hval : DifferentiableWithinAt ℝ (fun r ↦ (γ r).1) s t :=
    ((mdifferentiableAt_subtypeVal_euc (γ t)).comp_mdifferentiableWithinAt t
      hγ).differentiableWithinAt
  have hx_d : HasDerivWithinAt (fun r ↦ (γ r).1 0)
      (derivWithin (fun r ↦ (γ r).1 0) s t) s t := by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t
      hval.hasDerivWithinAt
    rwa [show (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (derivWithin (fun r ↦ (γ r).1) s t) =
      derivWithin (fun r ↦ (γ r).1 0) s t from derivWithin_euc_coord hval hs 0] at h0
  have hy_d : HasDerivWithinAt (fun r ↦ (γ r).1 1)
      (derivWithin (fun r ↦ (γ r).1 1) s t) s t := by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t
      hval.hasDerivWithinAt
    rwa [show (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (derivWithin (fun r ↦ (γ r).1) s t) =
      derivWithin (fun r ↦ (γ r).1 1) s t from derivWithin_euc_coord hval hs 1] at h1
  refine (((hx_d.pow 2).add (hy_d.pow 2)).div hx_d hx).congr_deriv ?_
  rw [sckvReducedLFI_apply, eucCoord_curveVelocityWithin_zero hγ hs,
    eucCoord_curveVelocityWithin_one hγ hs, zero_mul, add_zero] at hI₂
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one,
    Pi.add_apply, Pi.pow_apply]
  have hnum : (2 * (γ t).1 0 * derivWithin (fun r ↦ (γ r).1 0) s t +
        2 * (γ t).1 1 * derivWithin (fun r ↦ (γ r).1 1) s t) * (γ t).1 0 -
      ((γ t).1 0 ^ 2 + (γ t).1 1 ^ 2) * derivWithin (fun r ↦ (γ r).1 0) s t = 0 := by
    linear_combination 2 * hI₂
  rw [hnum, zero_div]

/-- Cartesian circular orbit `x² + y² = c₁ x`, equivalently `(x - c₁ / 2)² + y² = (c₁ / 2)²` with
`c₁ ≠ 0` (`eq.cons.pot12.6`--`eq.cons.pot13`), on any preconnected set `s` avoiding `x = 0`. -/
theorem circular_orbit_of_sckvReducedLFI_zero {U : Opens (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → U}
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hconn : IsPreconnected s)
    (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s)
    (hx_ne : ∀ t ∈ s, (γ t).1 0 ≠ 0)
    (hI₂ : ∀ t ∈ s, sckvReducedLFI U 0 t (γ t)
      (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t) = 0) :
    ∃ c₁ : ℝ, c₁ ≠ 0 ∧ ∀ t ∈ s,
      (γ t).1 0 ^ 2 + (γ t).1 1 ^ 2 = c₁ * (γ t).1 0 ∧
      ((γ t).1 0 - c₁ / 2) ^ 2 + (γ t).1 1 ^ 2 = (c₁ / 2) ^ 2 := by
  by_cases hne : s.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    let c₁ := ((γ t₀).1 0 ^ 2 + (γ t₀).1 1 ^ 2) / (γ t₀).1 0
    have hc₁_ne : c₁ ≠ 0 := by
      have hpos : 0 < (γ t₀).1 0 ^ 2 + (γ t₀).1 1 ^ 2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hx_ne t₀ ht₀)) (sq_nonneg _)
      exact div_ne_zero hpos.ne' (hx_ne t₀ ht₀)
    refine ⟨c₁, hc₁_ne, fun t ht ↦ ?_⟩
    have hconst : ((γ t).1 0 ^ 2 + (γ t).1 1 ^ 2) / (γ t).1 0 = c₁ :=
      IsPreconnected.eq_of_hasDerivWithinAt_zero (G := ℝ) hconn
        (f := fun τ ↦ ((γ τ).1 0 ^ 2 + (γ τ).1 1 ^ 2) / (γ τ).1 0)
        (fun τ hτ ↦ hasDerivWithinAt_radiusSq_div_x_of_sckvReducedLFI (hs τ hτ) (hγ τ hτ)
          (hx_ne τ hτ) (hI₂ τ hτ)) ht ht₀
    have hcirc : (γ t).1 0 ^ 2 + (γ t).1 1 ^ 2 = c₁ * (γ t).1 0 :=
      (div_eq_iff (hx_ne t ht)).1 hconst
    refine ⟨hcirc, ?_⟩
    linear_combination hcirc
  · exact ⟨1, one_ne_zero, fun t ht ↦ False.elim (hne ⟨t, ht⟩)⟩

/-- Polar expression of `sckvReducedLFI` (`eq.cons.pot13`):
`((x² - y²) / 2) x' + x y y' = (1 / 2) r² (cos θ r' + r sin θ θ')`. -/
theorem sckvReducedLFI_polar_eq {U : Opens (EuclideanSpace ℝ (Fin 2))} {r θ : ℝ → ℝ}
    {γ : ℝ → U} {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t)
    (hr : DifferentiableWithinAt ℝ r s t) (hθ : DifferentiableWithinAt ℝ θ s t)
    (hx_eq : Set.EqOn (fun τ ↦ (γ τ).1 0) (fun τ ↦ r τ * Real.cos (θ τ)) s)
    (hy_eq : Set.EqOn (fun τ ↦ (γ τ).1 1) (fun τ ↦ r τ * Real.sin (θ τ)) s) :
    sckvReducedLFI U 0 t (γ t) (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t) =
      (1 / 2 : ℝ) * r t ^ 2 *
        (Real.cos (θ t) * derivWithin r s t + r t * Real.sin (θ t) * derivWithin θ s t) := by
  have hxt : (γ t).1 0 = r t * Real.cos (θ t) := hx_eq ht
  have hyt : (γ t).1 1 = r t * Real.sin (θ t) := hy_eq ht
  have hdx : HasDerivWithinAt (fun τ ↦ (γ τ).1 0)
      (derivWithin r s t * Real.cos (θ t) - r t * Real.sin (θ t) * derivWithin θ s t) s t := by
    have h := (hr.hasDerivWithinAt.mul hθ.hasDerivWithinAt.cos).congr_of_eventuallyEq
      (Eventually.mono self_mem_nhdsWithin hx_eq) hxt
    convert h using 1; ring
  have hdy : HasDerivWithinAt (fun τ ↦ (γ τ).1 1)
      (derivWithin r s t * Real.sin (θ t) + r t * Real.cos (θ t) * derivWithin θ s t) s t := by
    have h := (hr.hasDerivWithinAt.mul hθ.hasDerivWithinAt.sin).congr_of_eventuallyEq
      (Eventually.mono self_mem_nhdsWithin hy_eq) hyt
    convert h using 1; ring
  rw [sckvReducedLFI_apply, eucCoord_curveVelocityWithin_zero hγ hs,
    eucCoord_curveVelocityWithin_one hγ hs, hdx.derivWithin hs, hdy.derivWithin hs, hxt, hyt,
    zero_mul, add_zero]
  have hcs := Real.sin_sq_add_cos_sq (θ t)
  linear_combination
    ((1 / 2 : ℝ) * r t ^ 2 * Real.cos (θ t) * derivWithin r s t +
      (1 / 2 : ℝ) * r t ^ 3 * Real.sin (θ t) * derivWithin θ s t) * hcs

/-- Polar integration of `cos θ r' + r sin θ θ' = 0` (`eq.cons.pot13`) on a preconnected set `s`
where `cos θ ≠ 0`: `r = c₁ cos θ`. -/
theorem polar_circular_orbit_of_polar_ode {r θ : ℝ → ℝ} {s : Set ℝ} (hconn : IsPreconnected s)
    (hr : DifferentiableOn ℝ r s) (hθ : DifferentiableOn ℝ θ s)
    (hcos : ∀ t ∈ s, Real.cos (θ t) ≠ 0)
    (hode : ∀ t ∈ s,
      Real.cos (θ t) * derivWithin r s t + r t * Real.sin (θ t) * derivWithin θ s t = 0) :
    ∃ c₁ : ℝ, ∀ t ∈ s, r t = c₁ * Real.cos (θ t) := by
  by_cases hne : s.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    let c₁ := r t₀ / Real.cos (θ t₀)
    refine ⟨c₁, fun t ht ↦ ?_⟩
    have hconst : r t / Real.cos (θ t) = r t₀ / Real.cos (θ t₀) := by
      refine IsPreconnected.eq_of_hasDerivWithinAt_zero (G := ℝ) hconn
        (f := fun τ ↦ r τ / Real.cos (θ τ)) (fun τ hτ ↦ ?_) ht ht₀
      refine ((hr τ hτ).hasDerivWithinAt.div (hθ τ hτ).hasDerivWithinAt.cos
        (hcos τ hτ)).congr_deriv ?_
      have hnum : derivWithin r s τ * Real.cos (θ τ) -
          r τ * (-Real.sin (θ τ) * derivWithin θ s τ) = 0 := by
        linear_combination hode τ hτ
      rw [hnum, zero_div]
    exact (div_eq_iff (hcos t ht)).1 hconst
  · exact ⟨0, fun t ht ↦ False.elim (hne ⟨t, ht⟩)⟩

/-- Zero-energy polar constraint `r'² + r² θ'² + 2 M(sin θ / r) / r⁴ = 0` (`eq.cons.pot14`). -/
theorem sckv_polar_energy_constraint_eq {M : ℝ → ℝ} {r θ : ℝ → ℝ} {γ : ℝ → eucPuncturedOpen}
    {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t)
    (hr : DifferentiableWithinAt ℝ r s t) (hθ : DifferentiableWithinAt ℝ θ s t)
    (hx_eq : Set.EqOn (fun τ ↦ (γ τ).1 0) (fun τ ↦ r τ * Real.cos (θ τ)) s)
    (hy_eq : Set.EqOn (fun τ ↦ (γ τ).1 1) (fun τ ↦ r τ * Real.sin (θ τ)) s)
    (hen : totalEnergyAt (eucMetric2On eucPuncturedOpen) (sckvPotential M) (γ t)
      (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t) = 0) :
    derivWithin r s t ^ 2 + r t ^ 2 * derivWithin θ s t ^ 2 +
      2 * M (Real.sin (θ t) / r t) / r t ^ 4 = 0 := by
  have hxt : (γ t).1 0 = r t * Real.cos (θ t) := hx_eq ht
  have hyt : (γ t).1 1 = r t * Real.sin (θ t) := hy_eq ht
  have hr_ne : r t ≠ 0 := by
    intro hrz
    have hpos := eucPuncturedOpen_sum_sq_pos (γ t)
    rw [hxt, hyt, hrz, zero_mul] at hpos
    linarith
  have hcs := Real.sin_sq_add_cos_sq (θ t)
  have hr2 : (γ t).1 0 ^ 2 + (γ t).1 1 ^ 2 = r t ^ 2 := by
    rw [hxt, hyt]; linear_combination r t ^ 2 * hcs
  have harg : (γ t).1 1 / ((γ t).1 0 ^ 2 + (γ t).1 1 ^ 2) = Real.sin (θ t) / r t := by
    rw [hr2, hyt]; field_simp
  have hdx : HasDerivWithinAt (fun τ ↦ (γ τ).1 0)
      (derivWithin r s t * Real.cos (θ t) - r t * Real.sin (θ t) * derivWithin θ s t) s t := by
    have h := (hr.hasDerivWithinAt.mul hθ.hasDerivWithinAt.cos).congr_of_eventuallyEq
      (Eventually.mono self_mem_nhdsWithin hx_eq) hxt
    convert h using 1; ring
  have hdy : HasDerivWithinAt (fun τ ↦ (γ τ).1 1)
      (derivWithin r s t * Real.sin (θ t) + r t * Real.cos (θ t) * derivWithin θ s t) s t := by
    have h := (hr.hasDerivWithinAt.mul hθ.hasDerivWithinAt.sin).congr_of_eventuallyEq
      (Eventually.mono self_mem_nhdsWithin hy_eq) hyt
    convert h using 1; ring
  rw [totalEnergyAt_sckvPotential_zero_iff hγ hs, hdx.derivWithin hs, hdy.derivWithin hs,
    harg, hr2] at hen
  have hkin : (derivWithin r s t * Real.cos (θ t) - r t * Real.sin (θ t) * derivWithin θ s t) ^ 2 +
        (derivWithin r s t * Real.sin (θ t) + r t * Real.cos (θ t) * derivWithin θ s t) ^ 2 =
      derivWithin r s t ^ 2 + r t ^ 2 * derivWithin θ s t ^ 2 := by
    linear_combination (derivWithin r s t ^ 2 + r t ^ 2 * derivWithin θ s t ^ 2) * hcs
  rw [hkin, show (r t ^ 2) ^ 2 = r t ^ 4 by ring] at hen
  exact hen

/-- Substitution of `r = c₁ cos θ` into `eq.cons.pot14` yields the angular velocity equation
`θ'² = -2 M(tan θ / c₁) / (c₁⁶ cos⁴ θ)` (`eq.cons.pot15`). -/
theorem sckv_circular_angular_velocity_sq_eq {M : ℝ → ℝ} {r θ : ℝ → ℝ} {γ : ℝ → eucPuncturedOpen}
    {s : Set ℝ} {t c₁ : ℝ} (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t)
    (hθ : DifferentiableWithinAt ℝ θ s t)
    (hx_eq : Set.EqOn (fun τ ↦ (γ τ).1 0) (fun τ ↦ r τ * Real.cos (θ τ)) s)
    (hy_eq : Set.EqOn (fun τ ↦ (γ τ).1 1) (fun τ ↦ r τ * Real.sin (θ τ)) s)
    (hr_orbit : Set.EqOn r (fun τ ↦ c₁ * Real.cos (θ τ)) s) (hc₁ : c₁ ≠ 0)
    (hen : totalEnergyAt (eucMetric2On eucPuncturedOpen) (sckvPotential M) (γ t)
      (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t) = 0) :
    derivWithin θ s t ^ 2 =
      -2 * M (Real.tan (θ t) / c₁) / (c₁ ^ 6 * Real.cos (θ t) ^ 4) := by
  have hr_at : HasDerivWithinAt r (-c₁ * Real.sin (θ t) * derivWithin θ s t) s t := by
    have h := (hθ.hasDerivWithinAt.cos.const_mul c₁).congr_of_eventuallyEq
      (Eventually.mono self_mem_nhdsWithin hr_orbit) (hr_orbit ht)
    convert h using 1; ring
  have hen_polar := sckv_polar_energy_constraint_eq ht hs hγ hr_at.differentiableWithinAt hθ
    hx_eq hy_eq hen
  have hrt : r t = c₁ * Real.cos (θ t) := hr_orbit ht
  have hcos_ne : Real.cos (θ t) ≠ 0 := by
    intro hc
    have hpos := eucPuncturedOpen_sum_sq_pos (γ t)
    have hxt : (γ t).1 0 = r t * Real.cos (θ t) := hx_eq ht
    have hyt : (γ t).1 1 = r t * Real.sin (θ t) := hy_eq ht
    rw [hxt, hyt, hrt, hc] at hpos
    linarith
  have harg : Real.sin (θ t) / r t = Real.tan (θ t) / c₁ := by
    rw [hrt, Real.tan_eq_sin_div_cos]; field_simp
  have hdr : derivWithin r s t = -c₁ * Real.sin (θ t) * derivWithin θ s t := hr_at.derivWithin hs
  rw [hdr, harg, hrt] at hen_polar
  have hcs := Real.sin_sq_add_cos_sq (θ t)
  have hkin : (-c₁ * Real.sin (θ t) * derivWithin θ s t) ^ 2 +
        (c₁ * Real.cos (θ t)) ^ 2 * derivWithin θ s t ^ 2 =
      c₁ ^ 2 * derivWithin θ s t ^ 2 := by
    linear_combination (c₁ ^ 2 * derivWithin θ s t ^ 2) * hcs
  rw [hkin] at hen_polar
  have hmul : c₁ ^ 2 * derivWithin θ s t ^ 2 =
      -2 * M (Real.tan (θ t) / c₁) / (c₁ ^ 4 * Real.cos (θ t) ^ 4) := by
    have hpow : (c₁ * Real.cos (θ t)) ^ 4 = c₁ ^ 4 * Real.cos (θ t) ^ 4 := by ring
    rw [hpow] at hen_polar
    calc c₁ ^ 2 * derivWithin θ s t ^ 2
        = -(2 * M (Real.tan (θ t) / c₁) / (c₁ ^ 4 * Real.cos (θ t) ^ 4)) := by linarith
      _ = -2 * M (Real.tan (θ t) / c₁) / (c₁ ^ 4 * Real.cos (θ t) ^ 4) := by ring
  have hden : c₁ ^ 6 * Real.cos (θ t) ^ 4 ≠ 0 := by positivity
  rw [eq_div_iff hden]
  calc derivWithin θ s t ^ 2 * (c₁ ^ 6 * Real.cos (θ t) ^ 4)
      = (c₁ ^ 2 * derivWithin θ s t ^ 2) * (c₁ ^ 4 * Real.cos (θ t) ^ 4) := by ring
    _ = -2 * M (Real.tan (θ t) / c₁) := by
        rw [hmul, div_mul_cancel₀ _ (by positivity)]

/-- Integrated time-angle formula `t - t₀ = c₁³ ∫ θ t₀..θ t, cos² u / √(-2 M(tan u / c₁))`
(`eq.cons.pot15`) on the positive-branch interval `[[t₀, t]]`. -/
theorem sckv_circular_time_integral_eq {M θ θ' : ℝ → ℝ} {c₁ t₀ t : ℝ} (hc₁ : c₁ ≠ 0)
    (hθ : ∀ τ ∈ [[t₀, t]], HasDerivAt θ (θ' τ) τ)
    (hθ'_cont : ContinuousOn θ' [[t₀, t]])
    (hM_cont : ContinuousOn M ((fun u ↦ Real.tan u / c₁) '' (θ '' [[t₀, t]])))
    (hcos_ne : ∀ u ∈ θ '' [[t₀, t]], Real.cos u ≠ 0)
    (hM_pos : ∀ u ∈ θ '' [[t₀, t]], 0 < -2 * M (Real.tan u / c₁))
    (hsq : ∀ τ ∈ [[t₀, t]],
      θ' τ ^ 2 = -2 * M (Real.tan (θ τ) / c₁) / (c₁ ^ 6 * Real.cos (θ τ) ^ 4))
    (hsign : ∀ τ ∈ [[t₀, t]], 0 ≤ c₁ ^ 3 * θ' τ) :
    t - t₀ = c₁ ^ 3 * ∫ u in θ t₀..θ t,
      Real.cos u ^ 2 / Real.sqrt (-2 * M (Real.tan u / c₁)) := by
  let g : ℝ → ℝ := fun u ↦ Real.cos u ^ 2 / Real.sqrt (-2 * M (Real.tan u / c₁))
  have htan_cont : ContinuousOn (fun u ↦ Real.tan u / c₁) (θ '' [[t₀, t]]) := by
    refine ContinuousOn.div ?_ continuousOn_const (fun _ _ ↦ hc₁)
    intro u hu
    exact (Real.continuousAt_tan.2 (hcos_ne u hu)).continuousWithinAt
  have hM_comp : ContinuousOn (fun u ↦ M (Real.tan u / c₁)) (θ '' [[t₀, t]]) :=
    hM_cont.comp htan_cont (mapsTo_image _ _)
  have hsqrt_cont : ContinuousOn (fun u ↦ Real.sqrt (-2 * M (Real.tan u / c₁))) (θ '' [[t₀, t]]) :=
    (continuousOn_const.mul hM_comp).sqrt
  have hg_cont : ContinuousOn g (θ '' [[t₀, t]]) :=
    (Real.continuous_cos.pow 2).continuousOn.div hsqrt_cont fun u hu ↦
      (Real.sqrt_pos.2 (hM_pos u hu)).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv' hθ hθ'_cont hg_cont
  have hintegrand : ∀ τ ∈ [[t₀, t]], c₁ ^ 3 * ((g ∘ θ) τ * θ' τ) = 1 := by
    intro τ hτ
    have hm_pos : 0 < -2 * M (Real.tan (θ τ) / c₁) :=
      hM_pos (θ τ) (mem_image_of_mem θ hτ)
    have hsqrt_pos : 0 < Real.sqrt (-2 * M (Real.tan (θ τ) / c₁)) := Real.sqrt_pos.2 hm_pos
    have hcosτ_ne : Real.cos (θ τ) ≠ 0 := hcos_ne (θ τ) (mem_image_of_mem θ hτ)
    have hprod_sq : (c₁ ^ 3 * Real.cos (θ τ) ^ 2 * θ' τ) ^ 2 =
        -2 * M (Real.tan (θ τ) / c₁) := by
      have hden : c₁ ^ 6 * Real.cos (θ τ) ^ 4 ≠ 0 := by positivity
      calc (c₁ ^ 3 * Real.cos (θ τ) ^ 2 * θ' τ) ^ 2
          = (c₁ ^ 6 * Real.cos (θ τ) ^ 4) * θ' τ ^ 2 := by ring
        _ = (c₁ ^ 6 * Real.cos (θ τ) ^ 4) *
              (-2 * M (Real.tan (θ τ) / c₁) / (c₁ ^ 6 * Real.cos (θ τ) ^ 4)) := by
            rw [hsq τ hτ]
        _ = -2 * M (Real.tan (θ τ) / c₁) := mul_div_cancel₀ _ hden
    have hprod_nonneg : 0 ≤ c₁ ^ 3 * Real.cos (θ τ) ^ 2 * θ' τ := by
      have h1 : 0 ≤ Real.cos (θ τ) ^ 2 := sq_nonneg _
      nlinarith [hsign τ hτ]
    have hprod_eq : c₁ ^ 3 * Real.cos (θ τ) ^ 2 * θ' τ =
        Real.sqrt (-2 * M (Real.tan (θ τ) / c₁)) := by
      rw [← hprod_sq, Real.sqrt_sq hprod_nonneg]
    dsimp only [g, Function.comp_apply]
    calc c₁ ^ 3 * (Real.cos (θ τ) ^ 2 / Real.sqrt (-2 * M (Real.tan (θ τ) / c₁)) * θ' τ)
        = (c₁ ^ 3 * Real.cos (θ τ) ^ 2 * θ' τ) /
            Real.sqrt (-2 * M (Real.tan (θ τ) / c₁)) := by ring
      _ = 1 := by rw [hprod_eq, div_self hsqrt_pos.ne']
  have hint_eq : c₁ ^ 3 * ∫ u in θ t₀..θ t, g u = ∫ τ in t₀..t, (1 : ℝ) := by
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ hτ ↦ hintegrand τ hτ
  rw [hint_eq, intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-- Trajectory-level version of `eq.cons.pot15` on an open interval/domain `s ⊇ [[t₀, t]]`. -/
theorem sckv_circular_trajectory_time_integral_eq {M : ℝ → ℝ} {r θ : ℝ → ℝ}
    {γ : ℝ → eucPuncturedOpen} {s : Set ℝ} {c₁ t₀ t : ℝ} (hs_open : IsOpen s)
    (hsub : [[t₀, t]] ⊆ s) (hγ : IsConstrainedTrajectoryOn (eucMetric2On eucPuncturedOpen)
      (sckvPotential M) 0 γ s)
    (hθ_c1 : ContDiffOn ℝ 1 θ s) (hM : ContDiff ℝ ∞ M)
    (hx_eq : Set.EqOn (fun τ ↦ (γ τ).1 0) (fun τ ↦ r τ * Real.cos (θ τ)) s)
    (hy_eq : Set.EqOn (fun τ ↦ (γ τ).1 1) (fun τ ↦ r τ * Real.sin (θ τ)) s)
    (hr_orbit : Set.EqOn r (fun τ ↦ c₁ * Real.cos (θ τ)) s) (hc₁ : c₁ ≠ 0)
    (hM_pos : ∀ u ∈ θ '' [[t₀, t]], 0 < -2 * M (Real.tan u / c₁))
    (hsign : ∀ τ ∈ [[t₀, t]], 0 ≤ c₁ ^ 3 * derivWithin θ s τ) :
    t - t₀ = c₁ ^ 3 * ∫ u in θ t₀..θ t,
      Real.cos u ^ 2 / Real.sqrt (-2 * M (Real.tan u / c₁)) := by
  let θ' := derivWithin θ s
  have hθ_d : ∀ τ ∈ [[t₀, t]], HasDerivAt θ (θ' τ) τ := fun τ hτ ↦ by
    have hdiff : DifferentiableAt ℝ θ τ :=
      ((hθ_c1.differentiableOn one_ne_zero) τ (hsub hτ)).differentiableAt
        (hs_open.mem_nhds (hsub hτ))
    have hd := hdiff.hasDerivAt
    rwa [← hd.hasDerivWithinAt.derivWithin (hs_open.uniqueDiffOn τ (hsub hτ))] at hd
  have hθ'_cont : ContinuousOn θ' [[t₀, t]] :=
    ((hθ_c1.continuousOn_derivWithin hs_open.uniqueDiffOn le_rfl).mono hsub)
  have hcos_ne : ∀ u ∈ θ '' [[t₀, t]], Real.cos u ≠ 0 := by
    rintro u ⟨τ, hτ, rfl⟩ hc
    have hpos := eucPuncturedOpen_sum_sq_pos (γ τ)
    have hxt : (γ τ).1 0 = r τ * Real.cos (θ τ) := hx_eq (hsub hτ)
    have hyt : (γ τ).1 1 = r τ * Real.sin (θ τ) := hy_eq (hsub hτ)
    have hrτ : r τ = c₁ * Real.cos (θ τ) := hr_orbit (hsub hτ)
    rw [hxt, hyt, hrτ, hc] at hpos
    linarith
  have hsq : ∀ τ ∈ [[t₀, t]],
      θ' τ ^ 2 = -2 * M (Real.tan (θ τ) / c₁) / (c₁ ^ 6 * Real.cos (θ τ) ^ 4) := fun τ hτ ↦
    sckv_circular_angular_velocity_sq_eq (hsub hτ) (hs_open.uniqueDiffOn τ (hsub hτ))
      (hγ.isConservativeTrajectoryOn.mdifferentiableOn τ (hsub hτ))
      ((hθ_c1.differentiableOn one_ne_zero) τ (hsub hτ)) hx_eq hy_eq hr_orbit hc₁
      (hγ.energy_eq τ (hsub hτ))
  exact sckv_circular_time_integral_eq hc₁ hθ_d hθ'_cont hM.continuous.continuousOn hcos_ne
    hM_pos hsq hsign

/-! ### 4. Non-Vacuity Witness for Subsection 4.2 -/

private def sckvWitnessM (u : ℝ) : ℝ := -(1 / 2 : ℝ) / (1 + u ^ 2) ^ 2

private def sckvWitnessDomain : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)

private def sckvWitnessVec (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos t ^ 2, Real.cos t * Real.sin t]

private lemma sckvWitnessVec_ne_zero {t : ℝ} (ht : t ∈ sckvWitnessDomain) :
    sckvWitnessVec t ≠ 0 := by
  intro h0
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ht
  have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  simp only [sckvWitnessVec, PiLp.zero_apply] at h0'
  simp at h0'
  nlinarith

private def sckvWitnessCurve (t : ℝ) : eucPuncturedOpen := by
  classical
  exact if h : t ∈ sckvWitnessDomain then
    ⟨sckvWitnessVec t, (mem_eucPuncturedOpen_iff _).2 (sckvWitnessVec_ne_zero h)⟩
  else ⟨EuclideanSpace.basisFun (Fin 2) ℝ 0, (mem_eucPuncturedOpen_iff _).2 <| by
    intro h0
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp at h0'⟩

/-- Non-vacuous witness of Subsection 4.2: with `M(u) = -(1 / 2) / (1 + u²)²`, the circular
trajectory `γ(t) = (cos² t, cos t sin t)` on `(-π / 2, π / 2)` is a constrained trajectory of
`sckvPotential M` at `E₀ = 0` with `I_{(0)2} = 0`, `x² + y² = x` (`c₁ = 1`), and `eq.cons.pot15`
for `t ∈ [0, π / 4]`. -/
theorem nonvacuous_sckv_circular_orbit :
    ∃ (M : ℝ → ℝ) (γ : ℝ → eucPuncturedOpen) (s : Set ℝ),
      ContDiff ℝ ∞ M ∧ IsOpen s ∧ IsPreconnected s ∧ [[(0 : ℝ), Real.pi / 4]] ⊆ s ∧
      IsConstrainedTrajectoryOn (eucMetric2On eucPuncturedOpen) (sckvPotential M) 0 γ s ∧
      (∀ t ∈ s, sckvReducedLFI eucPuncturedOpen 0 t (γ t)
        (curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ s t) = 0) ∧
      (∀ t ∈ s, (γ t).1 0 ^ 2 + (γ t).1 1 ^ 2 = 1 * (γ t).1 0) ∧
      ((Real.pi / 4 - 0 : ℝ) = (1 : ℝ) ^ 3 * ∫ u in (0 : ℝ)..(Real.pi / 4),
        Real.cos u ^ 2 / Real.sqrt (-2 * M (Real.tan u / 1))) := by
  have hM_c : ContDiff ℝ ∞ sckvWitnessM := by
    have hden : ∀ u : ℝ, (1 + u ^ 2) ^ 2 ≠ 0 := fun u ↦ by positivity
    exact (contDiff_const (c := -(1 / 2 : ℝ))).div
      (((contDiff_const (c := (1 : ℝ))).add (contDiff_id.pow 2)).pow 2) hden
  refine ⟨sckvWitnessM, sckvWitnessCurve, sckvWitnessDomain, hM_c, isOpen_Ioo,
    isPreconnected_Ioo, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [uIcc_of_le (by positivity)] at ht
    exact ⟨by linarith [Real.pi_pos, ht.1], by linarith [Real.pi_pos, ht.2]⟩
  · have hM_diff : Differentiable ℝ sckvWitnessM := hM_c.differentiable (by simp)
    have hM_deriv (u : ℝ) : deriv sckvWitnessM u = 2 * u / (1 + u ^ 2) ^ 3 := by
      have h1 : HasDerivAt (fun z ↦ (1 + z ^ 2) ^ 2) (2 * (1 + u ^ 2) * (2 * u)) u := by
        have hz : HasDerivAt (fun z ↦ 1 + z ^ 2) (2 * u) u := by
          simpa using ((hasDerivAt_id u).pow 2).const_add 1
        convert hz.pow 2 using 1
        simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
      have hd := (hasDerivAt_const u (-(1 / 2 : ℝ))).div h1 (by positivity)
      have heq : sckvWitnessM = (fun _ : ℝ ↦ -(1 / 2 : ℝ)) / fun z : ℝ ↦ (1 + z ^ 2) ^ 2 := rfl
      rw [heq, hd.deriv]
      have hpos : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp; ring
    have hvec_c : ContDiff ℝ ∞ sckvWitnessVec := by
      have heq : sckvWitnessVec =
          (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv ∘
            fun t ↦ ![Real.cos t ^ 2, Real.cos t * Real.sin t] := rfl
      rw [heq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp ?_
      rw [contDiff_pi]
      intro i; fin_cases i
      · exact (Real.contDiff_cos.pow 2)
      · exact Real.contDiff_cos.mul Real.contDiff_sin
    have hγ_val : ContDiffOn ℝ 2 (fun t ↦ (sckvWitnessCurve t).1) sckvWitnessDomain := by
      refine (hvec_c.contDiffOn.of_le (by simp)).congr fun t ht ↦ ?_
      rw [sckvWitnessCurve]; split_ifs; rfl
    have hγ_C2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2
        sckvWitnessCurve sckvWitnessDomain :=
      (TauCeti.ContMDiffOn.subtypeVal_comp_iff eucPuncturedOpen _ sckvWitnessDomain).1
        (contMDiffOn_iff_contDiffOn.2 hγ_val)
    have hγ_md : ∀ t ∈ sckvWitnessDomain,
        MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          sckvWitnessCurve sckvWitnessDomain t :=
      hγ_C2.mdifferentiableOn (by decide)
    have hxy_val (τ : ℝ) (hτ : τ ∈ sckvWitnessDomain) :
        (sckvWitnessCurve τ).1 0 = Real.cos τ ^ 2 ∧
        (sckvWitnessCurve τ).1 1 = Real.cos τ * Real.sin τ := by
      rw [sckvWitnessCurve]; split_ifs
      simp [sckvWitnessVec]
    have hderivs (t : ℝ) (ht : t ∈ sckvWitnessDomain) :
        HasDerivWithinAt (fun τ ↦ (sckvWitnessCurve τ).1 0) (-2 * Real.cos t * Real.sin t)
          sckvWitnessDomain t ∧
        HasDerivWithinAt (fun τ ↦ (sckvWitnessCurve τ).1 1) (Real.cos t ^ 2 - Real.sin t ^ 2)
          sckvWitnessDomain t ∧
        HasDerivWithinAt (derivWithin (fun τ ↦ (sckvWitnessCurve τ).1 0) sckvWitnessDomain)
          (2 * Real.sin t ^ 2 - 2 * Real.cos t ^ 2) sckvWitnessDomain t ∧
        HasDerivWithinAt (derivWithin (fun τ ↦ (sckvWitnessCurve τ).1 1) sckvWitnessDomain)
          (-4 * Real.cos t * Real.sin t) sckvWitnessDomain t := by
      have hx1 (τ : ℝ) (hτ : τ ∈ sckvWitnessDomain) :
          HasDerivWithinAt (fun u ↦ (sckvWitnessCurve u).1 0) (-2 * Real.cos τ * Real.sin τ)
            sckvWitnessDomain τ := by
        have hc := ((Real.hasDerivAt_cos τ).pow 2).hasDerivWithinAt (s := sckvWitnessDomain)
        refine (hc.congr_of_eventuallyEq
          (Eventually.mono self_mem_nhdsWithin fun u hu ↦ (hxy_val u hu).1)
          (hxy_val τ hτ).1).congr_deriv ?_
        simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]; ring
      have hy1 (τ : ℝ) (hτ : τ ∈ sckvWitnessDomain) :
          HasDerivWithinAt (fun u ↦ (sckvWitnessCurve u).1 1) (Real.cos τ ^ 2 - Real.sin τ ^ 2)
            sckvWitnessDomain τ := by
        have hs := ((Real.hasDerivAt_cos τ).mul (Real.hasDerivAt_sin τ)).hasDerivWithinAt
          (s := sckvWitnessDomain)
        refine (hs.congr_of_eventuallyEq
          (Eventually.mono self_mem_nhdsWithin fun u hu ↦ (hxy_val u hu).2)
          (hxy_val τ hτ).2).congr_deriv (by ring)
      refine ⟨hx1 t ht, hy1 t ht, ?_, ?_⟩
      · have h2x := (((Real.hasDerivAt_cos t).mul (Real.hasDerivAt_sin t)).const_mul
          (-2 : ℝ)).hasDerivWithinAt (s := sckvWitnessDomain)
        refine (h2x.congr (fun τ hτ ↦ by
            simp only [Pi.mul_apply]; rw [← mul_assoc]
            exact (hx1 τ hτ).derivWithin (isOpen_Ioo.uniqueDiffOn τ hτ))
          (by
            simp only [Pi.mul_apply]; rw [← mul_assoc]
            exact (hx1 t ht).derivWithin (isOpen_Ioo.uniqueDiffOn t ht))).congr_deriv (by ring)
      · have h2y := (((Real.hasDerivAt_cos t).pow 2).sub
          ((Real.hasDerivAt_sin t).pow 2)).hasDerivWithinAt (s := sckvWitnessDomain)
        refine (h2y.congr (fun τ hτ ↦ by
            simp only [Pi.sub_apply, Pi.pow_apply]
            exact (hy1 τ hτ).derivWithin (isOpen_Ioo.uniqueDiffOn τ hτ))
          (by
            simp only [Pi.sub_apply, Pi.pow_apply]
            exact (hy1 t ht).derivWithin (isOpen_Ioo.uniqueDiffOn t ht))).congr_deriv ?_
        simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]; ring
    refine ⟨?_, ?_⟩
    · refine isConservativeTrajectoryOn_eucMetric2On_iff.2
        ⟨isOpen_Ioo.uniqueDiffOn, hγ_C2, fun t ht ↦ ?_⟩
      obtain ⟨_, _, hx2, hy2⟩ := hderivs t ht
      have hcos_ne : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo ht).ne'
      have hcs := Real.sin_sq_add_cos_sq t
      have hr2 : (sckvWitnessCurve t).1 0 ^ 2 + (sckvWitnessCurve t).1 1 ^ 2 = Real.cos t ^ 2 := by
        rw [(hxy_val t ht).1, (hxy_val t ht).2]
        linear_combination Real.cos t ^ 2 * hcs
      have hw : (sckvWitnessCurve t).1 1 /
          ((sckvWitnessCurve t).1 0 ^ 2 + (sckvWitnessCurve t).1 1 ^ 2) =
          Real.sin t / Real.cos t := by
        rw [hr2, (hxy_val t ht).2]; field_simp
      have h1w : 1 + (Real.sin t / Real.cos t) ^ 2 = 1 / Real.cos t ^ 2 := by
        field_simp; rw [Real.cos_sq_add_sin_sq]
      rw [hx2.derivWithin (isOpen_Ioo.uniqueDiffOn t ht),
        hy2.derivWithin (isOpen_Ioo.uniqueDiffOn t ht),
        eucPartialDerivX_sckvPotential hM_diff, eucPartialDerivY_sckvPotential hM_diff]
      dsimp only
      rw [hw, hr2, hM_deriv, sckvWitnessM, h1w, (hxy_val t ht).1, (hxy_val t ht).2]
      constructor
      · field_simp; linear_combination -4 * hcs
      · field_simp; linear_combination -4 * Real.sin t * hcs
    · intro t ht
      rw [totalEnergyAt_sckvPotential_zero_iff (hγ_md t ht) (isOpen_Ioo.uniqueDiffOn t ht)]
      obtain ⟨hx1, hy1, _, _⟩ := hderivs t ht
      have hcos_ne : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo ht).ne'
      have hcs := Real.sin_sq_add_cos_sq t
      have hr2 : (sckvWitnessCurve t).1 0 ^ 2 + (sckvWitnessCurve t).1 1 ^ 2 = Real.cos t ^ 2 := by
        rw [(hxy_val t ht).1, (hxy_val t ht).2]
        linear_combination Real.cos t ^ 2 * hcs
      have hw : (sckvWitnessCurve t).1 1 /
          ((sckvWitnessCurve t).1 0 ^ 2 + (sckvWitnessCurve t).1 1 ^ 2) =
          Real.sin t / Real.cos t := by
        rw [hr2, (hxy_val t ht).2]; field_simp
      have h1w : 1 + (Real.sin t / Real.cos t) ^ 2 = 1 / Real.cos t ^ 2 := by
        field_simp; rw [Real.cos_sq_add_sin_sq]
      rw [hx1.derivWithin (isOpen_Ioo.uniqueDiffOn t ht),
        hy1.derivWithin (isOpen_Ioo.uniqueDiffOn t ht), hw, hr2, sckvWitnessM, h1w]
      have hkin : (-2 * Real.cos t * Real.sin t) ^ 2 + (Real.cos t ^ 2 - Real.sin t ^ 2) ^ 2 =
          (Real.sin t ^ 2 + Real.cos t ^ 2) ^ 2 := by ring
      rw [hkin, hcs, one_pow]
      field_simp; ring
  · intro t ht
    have hxy : (sckvWitnessCurve t).1 0 = Real.cos t ^ 2 ∧
        (sckvWitnessCurve t).1 1 = Real.cos t * Real.sin t := by
      rw [sckvWitnessCurve]; split_ifs; simp [sckvWitnessVec]
    have hval : ContDiffOn ℝ 2 (fun τ ↦ (sckvWitnessCurve τ).1) sckvWitnessDomain := by
      have heq : sckvWitnessVec =
          (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv ∘
            fun τ ↦ ![Real.cos τ ^ 2, Real.cos τ * Real.sin τ] := rfl
      have hvec_c : ContDiff ℝ ∞ sckvWitnessVec := by
        rw [heq]
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.contDiff.comp ?_
        rw [contDiff_pi]
        intro i; fin_cases i
        · exact Real.contDiff_cos.pow 2
        · exact Real.contDiff_cos.mul Real.contDiff_sin
      refine (hvec_c.contDiffOn.of_le (by simp)).congr fun τ hτ ↦ ?_
      rw [sckvWitnessCurve]; split_ifs; rfl
    have hγ_md : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        sckvWitnessCurve sckvWitnessDomain t :=
      ((TauCeti.ContMDiffOn.subtypeVal_comp_iff eucPuncturedOpen _ sckvWitnessDomain).1
        (contMDiffOn_iff_contDiffOn.2 hval)).mdifferentiableOn (by decide) t ht
    have hx1 : HasDerivWithinAt (fun u ↦ (sckvWitnessCurve u).1 0) (-2 * Real.cos t * Real.sin t)
        sckvWitnessDomain t := by
      have hc := ((Real.hasDerivAt_cos t).pow 2).hasDerivWithinAt (s := sckvWitnessDomain)
      refine (hc.congr_of_eventuallyEq (Eventually.mono self_mem_nhdsWithin fun u hu ↦ by
        rw [sckvWitnessCurve]; split_ifs with hmem
        · simp [sckvWitnessVec]
        · exact False.elim (hmem hu)) hxy.1).congr_deriv ?_
      simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]; ring
    have hy1 : HasDerivWithinAt (fun u ↦ (sckvWitnessCurve u).1 1) (Real.cos t ^ 2 - Real.sin t ^ 2)
        sckvWitnessDomain t := by
      have hs := ((Real.hasDerivAt_cos t).mul (Real.hasDerivAt_sin t)).hasDerivWithinAt
        (s := sckvWitnessDomain)
      refine (hs.congr_of_eventuallyEq (Eventually.mono self_mem_nhdsWithin fun u hu ↦ by
        rw [sckvWitnessCurve]; split_ifs with hmem
        · simp [sckvWitnessVec]
        · exact False.elim (hmem hu)) hxy.2).congr_deriv (by ring)
    rw [sckvReducedLFI_apply,
      eucCoord_curveVelocityWithin_zero hγ_md (isOpen_Ioo.uniqueDiffOn t ht),
      eucCoord_curveVelocityWithin_one hγ_md (isOpen_Ioo.uniqueDiffOn t ht),
      hx1.derivWithin (isOpen_Ioo.uniqueDiffOn t ht),
      hy1.derivWithin (isOpen_Ioo.uniqueDiffOn t ht),
      hxy.1, hxy.2, zero_mul, add_zero]
    ring
  · intro t ht
    have hxy : (sckvWitnessCurve t).1 0 = Real.cos t ^ 2 ∧
        (sckvWitnessCurve t).1 1 = Real.cos t * Real.sin t := by
      rw [sckvWitnessCurve]; split_ifs; simp [sckvWitnessVec]
    rw [hxy.1, hxy.2]
    have hcs := Real.sin_sq_add_cos_sq t
    linear_combination Real.cos t ^ 2 * hcs
  · refine sckv_circular_time_integral_eq one_ne_zero (θ := id) (θ' := fun _ ↦ 1) (c₁ := 1)
      (fun τ _ ↦ hasDerivAt_id τ) continuousOn_const hM_c.continuous.continuousOn ?_ ?_ ?_ ?_
    · rintro u ⟨τ, hτ, rfl⟩
      rw [uIcc_of_le (by positivity)] at hτ
      rw [id_eq]
      exact (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, hτ.1], by linarith [Real.pi_pos, hτ.2]⟩).ne'
    · rintro u ⟨τ, hτ, rfl⟩
      rw [uIcc_of_le (by positivity)] at hτ
      have hpos_cos : 0 < Real.cos τ := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, hτ.1], by linarith [Real.pi_pos, hτ.2]⟩
      have hcne := hpos_cos.ne'
      have h1t : 1 + (Real.tan τ / 1) ^ 2 = 1 / Real.cos τ ^ 2 := by
        rw [div_one, Real.tan_eq_sin_div_cos]
        field_simp; rw [Real.cos_sq_add_sin_sq]
      rw [id_eq, sckvWitnessM, h1t]
      have hval : -2 * (-(1 / 2 : ℝ) / (1 / Real.cos τ ^ 2) ^ 2) = Real.cos τ ^ 4 := by
        field_simp
      rw [hval]
      positivity
    · intro τ hτ
      rw [uIcc_of_le (by positivity)] at hτ
      have hpos_cos : 0 < Real.cos τ := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, hτ.1], by linarith [Real.pi_pos, hτ.2]⟩
      have hcne := hpos_cos.ne'
      have h1t : 1 + (Real.tan τ / 1) ^ 2 = 1 / Real.cos τ ^ 2 := by
        rw [div_one, Real.tan_eq_sin_div_cos]
        field_simp; rw [Real.cos_sq_add_sin_sq]
      rw [id_eq, sckvWitnessM, h1t]
      field_simp
    · intro _ _; norm_num

end SCKVCase

end Papers.arxiv_2209_04700
