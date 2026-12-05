module

/- Source paper attribution (adapted work):
Title: Caustics of light rays and Euler's angle of inclination
Authors: Sergiy Koshkin and Ivan Rocha
Source: arXiv:2206.09510 (v1) (https://arxiv.org/abs/2206.09510; published 2022-06-19;
  PUMP Journal of Undergraduate Research, 3 (2020) 205-225)
Copyright: Copyright © 2020, 2022 Sergiy Koshkin and Ivan Rocha (retained under CC BY 4.0)
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ (legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
Warranty disclaimer: Provided as-is without warranties of any kind (see CC BY 4.0 Section 5).
Modifications: This Lean 4 file is an AI-generated formalization adapted from the source preprint.
Non-endorsement: The authors and licensors do not endorse this adapted work or its maintainers. -/

public import Papers.arxiv_2206_09510.Evolutes

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Conormal Fields and Their Caustics

Formalization of Sections 2.1–2.3 (, , `\ref{CaustInc}`) of
Sergiy Koshkin and Ivan Rocha, *Caustics of light rays and Euler's angle of inclination*
(`arXiv:2206.09510v1`), on `EuclideanSpace ℝ (Fin 2)` using `EuclideanGeometry.planarCross` and
`EuclideanGeometry.rot90` under standard Lean axioms.

## Main declarations

- **Normal envelope**:
  `Papers.arxiv_2206_09510.normalRayFamily`,
  `Papers.arxiv_2206_09510.hasDerivWithinAt_normalRayFamily_theta`,
  `Papers.arxiv_2206_09510.hasDerivAt_normalRayFamily_theta`,
  `Papers.arxiv_2206_09510.hasDerivAt_normalRayFamily_t`,
  `Papers.arxiv_2206_09510.hasDerivAt_normalRayFamily_natural`,
  `Papers.arxiv_2206_09510.planarCross_normalRayFamily_derivs`,
  `Papers.arxiv_2206_09510.planarCross_normalRayFamily_natural`,
  `Papers.arxiv_2206_09510.planarCross_normalRayFamily_frenet`.
- **Moving coframe & tilting angle**:
  `Papers.arxiv_2206_09510.cotangentField`,
  `Papers.arxiv_2206_09510.conormalField`,
  `Papers.arxiv_2206_09510.cotangentField_eq_unitTangent`,
  `Papers.arxiv_2206_09510.conormalField_eq_unitNormal`,
  `Papers.arxiv_2206_09510.conormalField_eq_unitTangent`,
  `Papers.arxiv_2206_09510.conormalField_eq_rot90_cotangentField`,
  `Papers.arxiv_2206_09510.unitTangent_eq_coframe`,
  `Papers.arxiv_2206_09510.unitNormal_eq_coframe`,
  `Papers.arxiv_2206_09510.hasDerivWithinAt_cotangentField`,
  `Papers.arxiv_2206_09510.hasDerivWithinAt_conormalField`,
  `Papers.arxiv_2206_09510.hasDerivAt_cotangentField`,
  `Papers.arxiv_2206_09510.hasDerivAt_conormalField`,
  `Papers.arxiv_2206_09510.coframe_equations_of_frenet`,
  `Papers.arxiv_2206_09510.tiltCurv_eq`,
  `Papers.arxiv_2206_09510.coframe_equations`,
  `Papers.arxiv_2206_09510.coframe_equations_of_signedArcLength`,
  `Papers.arxiv_2206_09510.coframe_equations_of_angle`.
- **Conormal caustic & inclination formula**:
  `Papers.arxiv_2206_09510.causticAngle`,
  `Papers.arxiv_2206_09510.conormalRayFamily`,
  `Papers.arxiv_2206_09510.planarCross_conormalRayFamily_derivs`,
  `Papers.arxiv_2206_09510.conormalCaustic`,
  `Papers.arxiv_2206_09510.causticRadius`,
  `Papers.arxiv_2206_09510.conormalCaustic_zero_tilt`,
  `Papers.arxiv_2206_09510.causticRadius_zero_tilt`,
  `Papers.arxiv_2206_09510.conormalCaustic_natural_velocity_of_coframe`,
  `Papers.arxiv_2206_09510.causticRadius_eq_natural`,
  `Papers.arxiv_2206_09510.hasDerivWithinAt_conormalCaustic`,
  `Papers.arxiv_2206_09510.hasDerivAt_conormalCaustic`,
  `Papers.arxiv_2206_09510.caustic_inclination_paramOn`,
  `Papers.arxiv_2206_09510.caustic_inclination_param`,
  `Papers.arxiv_2206_09510.exists_caustic_inclination_paramOn_Ioo`,
  `Papers.arxiv_2206_09510.causticAngle_const_of_deriv_eq_one`,
  `Papers.arxiv_2206_09510.conormalField_const_of_deriv_eq_one`,
  `Papers.arxiv_2206_09510.planarCross_conormalRayFamily_derivs_of_deriv_eq_one`.

## Source correspondence

- `main.tex` (, ll. 148–219):
  - Normal ray family and envelope condition (`\eqref{NormEnv}`, ll. 152–157):
    `normalRayFamily`, `hasDerivAt_normalRayFamily_theta`, `hasDerivAt_normalRayFamily_t`,
    `hasDerivAt_normalRayFamily_natural`, `planarCross_normalRayFamily_derivs`,
    `planarCross_normalRayFamily_natural`, `planarCross_normalRayFamily_frenet`.
  - Moving coframe, tilting angle, and coframe ODEs (`Def \ref{coframe}`, `\eqref{Coframe}`,
    `\eqref{TiltFram}`, `\eqref{TiltCurv}`, ll. 169–193): `cotangentField`, `conormalField`,
    `cotangentField_eq_unitTangent`, `conormalField_eq_unitNormal`,
    `conormalField_eq_unitTangent`, `conormalField_eq_rot90_cotangentField`,
    `unitTangent_eq_coframe`, `unitNormal_eq_coframe`, `hasDerivAt_cotangentField`,
    `hasDerivAt_conormalField`, `coframe_equations_of_frenet`, `tiltCurv_eq`,
    `coframe_equations`, `coframe_equations_of_angle`.
  - Conormal caustic, natural-parameter velocity, and inclination theorem (`\ref{CaustInc}`,
    `\eqref{CoCaust}`, `\eqref{R1Short}`, `\eqref{R1Gen}`, `\eqref{R1theta}`, ll. 179–208):
    `causticAngle`, `conormalRayFamily`, `planarCross_conormalRayFamily_derivs`,
    `conormalCaustic`, `causticRadius`, `conormalCaustic_zero_tilt`, `causticRadius_zero_tilt`,
    `conormalCaustic_natural_velocity_of_coframe`, `causticRadius_eq_natural`,
    `hasDerivWithinAt_conormalCaustic`, `hasDerivAt_conormalCaustic`,
    `caustic_inclination_paramOn`, `caustic_inclination_param`,
    `exists_caustic_inclination_paramOn_Ioo`, `causticAngle_const_of_deriv_eq_one`,
    `conormalField_const_of_deriv_eq_one`, `planarCross_conormalRayFamily_derivs_of_deriv_eq_one`.

## Formalization Notes

None.
-/

public section

open Filter Topology EuclideanGeometry
open scoped Real InnerProductSpace

namespace Papers.arxiv_2206_09510

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Normal Envelope -/

section NormalEnvelope

/-- Normal ray family `r_t(θ) = r(θ) + t • unitNormal θ` along a plane curve `r`. -/
noncomputable def normalRayFamily (r : ℝ → ℝ²) (t θ : ℝ) : ℝ² :=
  r θ + t • unitNormal θ

/-- Definitional unfolding of `normalRayFamily`. -/
theorem normalRayFamily_def (r : ℝ → ℝ²) (t : ℝ) :
    normalRayFamily r t = fun θ ↦ r θ + t • unitNormal θ := by rfl

/-- Pointwise evaluation of `normalRayFamily`. -/
theorem normalRayFamily_apply (r : ℝ → ℝ²) (t θ : ℝ) :
    normalRayFamily r t θ = r θ + t • unitNormal θ := by rfl

@[simp, grind =]
theorem normalRayFamily_apply_zero (r : ℝ → ℝ²) (t θ : ℝ) :
    normalRayFamily r t θ 0 = r θ 0 - t * Real.sin θ := by
  simp [normalRayFamily_apply, sub_eq_add_neg]

@[simp, grind =]
theorem normalRayFamily_apply_one (r : ℝ → ℝ²) (t θ : ℝ) :
    normalRayFamily r t θ 1 = r θ 1 + t * Real.cos θ := by
  simp [normalRayFamily_apply]

@[simp]
theorem normalRayFamily_zero (r : ℝ → ℝ²) (θ : ℝ) : normalRayFamily r 0 θ = r θ := by
  simp [normalRayFamily_apply]

/-- Evaluating `normalRayFamily` at `t = R θ` recovers `evoluteCurve r R θ`. -/
theorem normalRayFamily_eq_evoluteCurve (r : ℝ → ℝ²) (R : ℝ → ℝ) (θ : ℝ) :
    normalRayFamily r (R θ) θ = evoluteCurve r R θ := by
  rw [normalRayFamily_apply, evoluteCurve_apply]

/-- Derivative within `S` of `normalRayFamily r t` with respect to inclination `θ`. -/
theorem hasDerivWithinAt_normalRayFamily_theta {r : ℝ → ℝ²} {R : ℝ → ℝ} {S : Set ℝ} {t θ : ℝ}
    (hr : HasDerivWithinAt r (R θ • unitTangent θ) S θ) :
    HasDerivWithinAt (normalRayFamily r t) ((R θ - t) • unitTangent θ) S θ := by
  rw [normalRayFamily_def]
  convert hr.add ((hasDerivAt_unitNormal θ).hasDerivWithinAt.const_smul t) using 1
  rw [smul_neg, sub_smul]
  abel

/-- Derivative of `normalRayFamily r t` with respect to inclination `θ`. -/
theorem hasDerivAt_normalRayFamily_theta {r : ℝ → ℝ²} {R : ℝ → ℝ} {t θ : ℝ}
    (hr : HasDerivAt r (R θ • unitTangent θ) θ) :
    HasDerivAt (normalRayFamily r t) ((R θ - t) • unitTangent θ) θ := by
  rw [← hasDerivWithinAt_univ] at hr ⊢
  exact hasDerivWithinAt_normalRayFamily_theta hr

/-- Derivative of `normalRayFamily r · θ` with respect to ray parameter `t`. -/
theorem hasDerivAt_normalRayFamily_t (r : ℝ → ℝ²) (t θ : ℝ) :
    HasDerivAt (fun s ↦ normalRayFamily r s θ) (unitNormal θ) t := by
  have hfun : (fun s ↦ normalRayFamily r s θ) = fun s ↦ r θ + s • unitNormal θ :=
    funext fun s ↦ normalRayFamily_apply r s θ
  rw [hfun]
  convert ((hasDerivAt_id t).smul_const (unitNormal θ)).const_add (r θ) using 1
  · rfl
  · exact (one_smul ℝ (unitNormal θ)).symm

/-- Natural-parameter velocity `(1 - t * κ) • T_s σ` along the normal ray family. -/
theorem hasDerivAt_normalRayFamily_natural {r_s T_s N_s : ℝ → ℝ²} {σ κ t : ℝ}
    (hr_s : HasDerivAt r_s (T_s σ) σ) (hN_s : HasDerivAt N_s (-(κ • T_s σ)) σ) :
    HasDerivAt (fun s ↦ r_s s + t • N_s s) ((1 - t * κ) • T_s σ) σ := by
  convert hr_s.add (hN_s.const_smul t) using 1
  rw [smul_neg, smul_smul, sub_smul, one_smul]
  abel

/-- Planar cross product of the `θ`- and `t`-derivatives of `normalRayFamily`. -/
theorem planarCross_normalRayFamily_derivs (R : ℝ → ℝ) (t θ : ℝ) :
    planarCross ((R θ - t) • unitTangent θ) (unitNormal θ) = R θ - t := by
  rw [planarCross_smul_left, planarCross_unitTangent_unitNormal, mul_one]

/-- Envelope collinearity for the normal ray family in inclination parameter holds iff `t = R θ`.
-/
theorem planarCross_normalRayFamily_derivs_eq_zero_iff (R : ℝ → ℝ) (t θ : ℝ) :
    planarCross ((R θ - t) • unitTangent θ) (unitNormal θ) = 0 ↔ t = R θ := by
  rw [planarCross_normalRayFamily_derivs, sub_eq_zero, eq_comm]

/-- Natural-parameter envelope determinant `κ * planarCross ((R θ - t) • T) N = 1 - t * κ` when
`R θ * κ = 1`. -/
theorem planarCross_normalRayFamily_natural {R : ℝ → ℝ} {t θ κ : ℝ} (hRκ : R θ * κ = 1) :
    κ * planarCross ((R θ - t) • unitTangent θ) (unitNormal θ) = 1 - t * κ := by
  rw [planarCross_normalRayFamily_derivs, mul_sub, mul_comm κ (R θ), hRκ, mul_comm t κ]

/-- When `R θ * κ = 1`, envelope collinearity for `normalRayFamily` holds iff `t = κ⁻¹`. -/
theorem planarCross_normalRayFamily_natural_eq_zero_iff {R : ℝ → ℝ} {t θ κ : ℝ}
    (hRκ : R θ * κ = 1) :
    planarCross ((R θ - t) • unitTangent θ) (unitNormal θ) = 0 ↔ t = κ⁻¹ := by
  rw [planarCross_normalRayFamily_derivs_eq_zero_iff, eq_inv_of_mul_eq_one_left hRκ]

/-- Abstract moving-frame envelope determinant `planarCross ((1 - t * κ) • T) N = 1 - t * κ` when
`planarCross T N = 1`. -/
theorem planarCross_normalRayFamily_frenet {T N : ℝ²} (hTN : planarCross T N = 1) (t κ : ℝ) :
    planarCross ((1 - t * κ) • T) N = 1 - t * κ := by
  rw [planarCross_smul_left, hTN, mul_one]

/-- For nonzero curvature `κ ≠ 0` and `planarCross T N = 1`,
`planarCross ((1 - t * κ) • T) N = 0` iff `t = κ⁻¹`. -/
theorem planarCross_normalRayFamily_frenet_eq_zero_iff {T N : ℝ²}
    (hTN : planarCross T N = 1) {t κ : ℝ} (hκ : κ ≠ 0) :
    planarCross ((1 - t * κ) • T) N = 0 ↔ t = κ⁻¹ := by
  rw [planarCross_normalRayFamily_frenet hTN, sub_eq_zero]
  constructor
  · intro h
    exact eq_inv_of_mul_eq_one_left h.symm
  · rintro rfl
    rw [inv_mul_cancel₀ hκ]

end NormalEnvelope

/-! ### Section 2: Moving Coframe and Tilting Angle -/

section MovingCoframe

/-- Cotangent vector field `τ(θ) = cos(φ θ) • unitTangent θ - sin(φ θ) • unitNormal θ` of the
moving coframe tilted by `φ`. -/
noncomputable def cotangentField (φ : ℝ → ℝ) (θ : ℝ) : ℝ² :=
  Real.cos (φ θ) • unitTangent θ - Real.sin (φ θ) • unitNormal θ

/-- Conormal ray direction field `ν(θ) = sin(φ θ) • unitTangent θ + cos(φ θ) • unitNormal θ`
tilted by angle `φ` from `unitNormal` toward `unitTangent`. -/
noncomputable def conormalField (φ : ℝ → ℝ) (θ : ℝ) : ℝ² :=
  Real.sin (φ θ) • unitTangent θ + Real.cos (φ θ) • unitNormal θ

/-- Definitional unfolding of `cotangentField`. -/
theorem cotangentField_def (φ : ℝ → ℝ) :
    cotangentField φ = fun θ ↦ Real.cos (φ θ) • unitTangent θ - Real.sin (φ θ) • unitNormal θ :=
  by rfl

/-- Pointwise evaluation of `cotangentField`. -/
theorem cotangentField_apply (φ : ℝ → ℝ) (θ : ℝ) :
    cotangentField φ θ = Real.cos (φ θ) • unitTangent θ - Real.sin (φ θ) • unitNormal θ := by
  rfl

/-- Definitional unfolding of `conormalField`. -/
theorem conormalField_def (φ : ℝ → ℝ) :
    conormalField φ = fun θ ↦ Real.sin (φ θ) • unitTangent θ + Real.cos (φ θ) • unitNormal θ :=
  by rfl

/-- Pointwise evaluation of `conormalField`. -/
theorem conormalField_apply (φ : ℝ → ℝ) (θ : ℝ) :
    conormalField φ θ = Real.sin (φ θ) • unitTangent θ + Real.cos (φ θ) • unitNormal θ := by
  rfl

/-- The cotangent vector `cotangentField φ θ` equals `unitTangent (θ - φ θ)`. -/
theorem cotangentField_eq_unitTangent (φ : ℝ → ℝ) (θ : ℝ) :
    cotangentField φ θ = unitTangent (θ - φ θ) := by
  rw [cotangentField_apply]
  ext i; fin_cases i
  · simp [Real.cos_sub]; ring
  · simp [Real.sin_sub]; ring

/-- The conormal vector `conormalField φ θ` equals `unitNormal (θ - φ θ)`. -/
theorem conormalField_eq_unitNormal (φ : ℝ → ℝ) (θ : ℝ) :
    conormalField φ θ = unitNormal (θ - φ θ) := by
  rw [conormalField_apply]
  ext i; fin_cases i
  · simp [Real.sin_sub]; ring
  · simp [Real.cos_sub]; ring

/-- The conormal vector `conormalField φ θ` equals `unitTangent (θ + π / 2 - φ θ)`. -/
theorem conormalField_eq_unitTangent (φ : ℝ → ℝ) (θ : ℝ) :
    conormalField φ θ = unitTangent (θ + π / 2 - φ θ) := by
  rw [conormalField_eq_unitNormal, unitNormal_eq_unitTangent_add_pi_div_two]
  ring_nf

/-- The conormal vector `conormalField φ θ` is the counterclockwise quarter-turn `rot90` of
`cotangentField φ θ`. -/
theorem conormalField_eq_rot90_cotangentField (φ : ℝ → ℝ) (θ : ℝ) :
    conormalField φ θ = rot90 (cotangentField φ θ) := by
  rw [conormalField_eq_unitNormal, cotangentField_eq_unitTangent, unitNormal_def]

@[simp, grind =]
theorem cotangentField_apply_zero (φ : ℝ → ℝ) (θ : ℝ) :
    cotangentField φ θ 0 = Real.cos (θ - φ θ) := by
  rw [cotangentField_eq_unitTangent, unitTangent_apply_zero]

@[simp, grind =]
theorem cotangentField_apply_one (φ : ℝ → ℝ) (θ : ℝ) :
    cotangentField φ θ 1 = Real.sin (θ - φ θ) := by
  rw [cotangentField_eq_unitTangent, unitTangent_apply_one]

@[simp, grind =]
theorem conormalField_apply_zero (φ : ℝ → ℝ) (θ : ℝ) :
    conormalField φ θ 0 = -Real.sin (θ - φ θ) := by
  rw [conormalField_eq_unitNormal, unitNormal_apply_zero]

@[simp, grind =]
theorem conormalField_apply_one (φ : ℝ → ℝ) (θ : ℝ) :
    conormalField φ θ 1 = Real.cos (θ - φ θ) := by
  rw [conormalField_eq_unitNormal, unitNormal_apply_one]

@[simp]
theorem cotangentField_zero_tilt (θ : ℝ) : cotangentField (fun _ ↦ 0) θ = unitTangent θ := by
  simp [cotangentField_eq_unitTangent]

@[simp]
theorem conormalField_zero_tilt (θ : ℝ) : conormalField (fun _ ↦ 0) θ = unitNormal θ := by
  simp [conormalField_eq_unitNormal]

@[simp]
theorem norm_cotangentField (φ : ℝ → ℝ) (θ : ℝ) : ‖cotangentField φ θ‖ = 1 := by
  rw [cotangentField_eq_unitTangent, norm_unitTangent]

@[simp]
theorem norm_conormalField (φ : ℝ → ℝ) (θ : ℝ) : ‖conormalField φ θ‖ = 1 := by
  rw [conormalField_eq_unitNormal, norm_unitNormal]

@[simp]
theorem cotangentField_ne_zero (φ : ℝ → ℝ) (θ : ℝ) : cotangentField φ θ ≠ 0 := by
  rw [cotangentField_eq_unitTangent]
  exact unitTangent_ne_zero (θ - φ θ)

@[simp]
theorem conormalField_ne_zero (φ : ℝ → ℝ) (θ : ℝ) : conormalField φ θ ≠ 0 := by
  rw [conormalField_eq_unitNormal]
  exact unitNormal_ne_zero (θ - φ θ)

/-- Squared norm of `cotangentField φ θ` written as an inner product equals `1`. -/
theorem inner_cotangentField_self (φ : ℝ → ℝ) (θ : ℝ) :
    ⟪cotangentField φ θ, cotangentField φ θ⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_cotangentField, one_pow]

/-- Squared norm of `conormalField φ θ` written as an inner product equals `1`. -/
theorem inner_conormalField_self (φ : ℝ → ℝ) (θ : ℝ) :
    ⟪conormalField φ θ, conormalField φ θ⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_conormalField, one_pow]

@[simp]
theorem inner_cotangentField_conormalField (φ : ℝ → ℝ) (θ : ℝ) :
    ⟪cotangentField φ θ, conormalField φ θ⟫_ℝ = 0 := by
  rw [cotangentField_eq_unitTangent, conormalField_eq_unitNormal, inner_unitTangent_unitNormal]

@[simp]
theorem inner_conormalField_cotangentField (φ : ℝ → ℝ) (θ : ℝ) :
    ⟪conormalField φ θ, cotangentField φ θ⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_cotangentField_conormalField]

@[simp]
theorem planarCross_cotangentField_conormalField (φ : ℝ → ℝ) (θ : ℝ) :
    planarCross (cotangentField φ θ) (conormalField φ θ) = 1 := by
  rw [cotangentField_eq_unitTangent, conormalField_eq_unitNormal,
    planarCross_unitTangent_unitNormal]

@[simp]
theorem planarCross_conormalField_cotangentField (φ : ℝ → ℝ) (θ : ℝ) :
    planarCross (conormalField φ θ) (cotangentField φ θ) = -1 := by
  rw [planarCross_antisymm, planarCross_cotangentField_conormalField]

/-- Expression of `unitTangent θ` in the moving coframe `(cotangentField φ θ, conormalField φ θ)`.
-/
theorem unitTangent_eq_coframe (φ : ℝ → ℝ) (θ : ℝ) :
    unitTangent θ =
      Real.cos (φ θ) • cotangentField φ θ + Real.sin (φ θ) • conormalField φ θ := by
  ext i; fin_cases i
  · simp [Real.cos_sub, Real.sin_sub]
    linear_combination -Real.cos θ * Real.cos_sq_add_sin_sq (φ θ)
  · simp [Real.cos_sub, Real.sin_sub]
    linear_combination -Real.sin θ * Real.cos_sq_add_sin_sq (φ θ)

/-- Expression of `unitNormal θ` in the moving coframe `(cotangentField φ θ, conormalField φ θ)`.
-/
theorem unitNormal_eq_coframe (φ : ℝ → ℝ) (θ : ℝ) :
    unitNormal θ =
      -(Real.sin (φ θ) • cotangentField φ θ) + Real.cos (φ θ) • conormalField φ θ := by
  ext i; fin_cases i
  · simp [Real.cos_sub, Real.sin_sub]
    linear_combination Real.sin θ * Real.cos_sq_add_sin_sq (φ θ)
  · simp [Real.cos_sub, Real.sin_sub]
    linear_combination -Real.cos θ * Real.cos_sq_add_sin_sq (φ θ)

/-- Derivative within `S` of `cotangentField φ` with respect to `θ`. -/
theorem hasDerivWithinAt_cotangentField {φ : ℝ → ℝ} {S : Set ℝ} {θ φ' : ℝ}
    (hφ : HasDerivWithinAt φ φ' S θ) :
    HasDerivWithinAt (cotangentField φ) ((1 - φ') • conormalField φ θ) S θ := by
  have hfun : cotangentField φ = fun s ↦ unitTangent (s - φ s) :=
    funext (cotangentField_eq_unitTangent φ)
  have hsub : HasDerivWithinAt (fun s ↦ s - φ s) (1 - φ') S θ :=
    (hasDerivWithinAt_id θ S).sub hφ
  rw [hfun, conormalField_eq_unitNormal]
  exact (hasDerivAt_unitTangent (θ - φ θ)).hasDerivWithinAt.scomp θ hsub (Set.mapsTo_univ _ _)

/-- Derivative of `cotangentField φ` with respect to `θ`. -/
theorem hasDerivAt_cotangentField {φ : ℝ → ℝ} {θ φ' : ℝ} (hφ : HasDerivAt φ φ' θ) :
    HasDerivAt (cotangentField φ) ((1 - φ') • conormalField φ θ) θ := by
  rw [← hasDerivWithinAt_univ] at hφ ⊢
  exact hasDerivWithinAt_cotangentField hφ

/-- Derivative within `S` of `conormalField φ` with respect to `θ`. -/
theorem hasDerivWithinAt_conormalField {φ : ℝ → ℝ} {S : Set ℝ} {θ φ' : ℝ}
    (hφ : HasDerivWithinAt φ φ' S θ) :
    HasDerivWithinAt (conormalField φ) (-(1 - φ') • cotangentField φ θ) S θ := by
  have hfun : conormalField φ = fun s ↦ unitNormal (s - φ s) :=
    funext (conormalField_eq_unitNormal φ)
  have hsub : HasDerivWithinAt (fun s ↦ s - φ s) (1 - φ') S θ :=
    (hasDerivWithinAt_id θ S).sub hφ
  rw [hfun, cotangentField_eq_unitTangent]
  convert (hasDerivAt_unitNormal (θ - φ θ)).hasDerivWithinAt.scomp θ hsub
    (Set.mapsTo_univ _ _) using 1
  · rfl
  · rw [smul_neg, neg_smul]

/-- Derivative of `conormalField φ` with respect to `θ`. -/
theorem hasDerivAt_conormalField {φ : ℝ → ℝ} {θ φ' : ℝ} (hφ : HasDerivAt φ φ' θ) :
    HasDerivAt (conormalField φ) (-(1 - φ') • cotangentField φ θ) θ := by
  rw [← hasDerivWithinAt_univ] at hφ ⊢
  exact hasDerivWithinAt_conormalField hφ

/-- Natural-parameter coframe ODEs `τ̇ = χ ν`, `ν̇ = -χ τ` with `χ = κ - φ̇` derived directly from
the Frenet–Serret frame relations at natural parameter `σ`. -/
theorem coframe_equations_of_frenet {T_s N_s τ_s ν_s : ℝ → ℝ²} {φ_s : ℝ → ℝ} {σ κ φdot : ℝ}
    (hT_s : HasDerivAt T_s (κ • N_s σ) σ) (hN_s : HasDerivAt N_s (-(κ • T_s σ)) σ)
    (hφ_s : HasDerivAt φ_s φdot σ)
    (hτ_s : ∀ᶠ s in 𝓝 σ, τ_s s = Real.cos (φ_s s) • T_s s - Real.sin (φ_s s) • N_s s)
    (hν_s : ∀ᶠ s in 𝓝 σ, ν_s s = Real.sin (φ_s s) • T_s s + Real.cos (φ_s s) • N_s s) :
    HasDerivAt τ_s ((κ - φdot) • ν_s σ) σ ∧
      HasDerivAt ν_s (-((κ - φdot) • τ_s σ)) σ := by
  have hτ0 : τ_s σ = Real.cos (φ_s σ) • T_s σ - Real.sin (φ_s σ) • N_s σ := hτ_s.self_of_nhds
  have hν0 : ν_s σ = Real.sin (φ_s σ) • T_s σ + Real.cos (φ_s σ) • N_s σ := hν_s.self_of_nhds
  have hcos : HasDerivAt (fun s ↦ Real.cos (φ_s s)) (-Real.sin (φ_s σ) * φdot) σ :=
    (Real.hasDerivAt_cos (φ_s σ)).comp σ hφ_s
  have hsin : HasDerivAt (fun s ↦ Real.sin (φ_s s)) (Real.cos (φ_s σ) * φdot) σ :=
    (Real.hasDerivAt_sin (φ_s σ)).comp σ hφ_s
  refine ⟨?_, ?_⟩
  · have hdiff := ((hcos.smul hT_s).sub (hsin.smul hN_s)).congr_of_eventuallyEq hτ_s
    convert hdiff using 1
    rw [hν0]
    module
  · have hdiff := ((hsin.smul hT_s).add (hcos.smul hN_s)).congr_of_eventuallyEq hν_s
    convert hdiff using 1
    rw [hτ0]
    module

/-- Coframe curvature relation `(1 - φ') / R θ = (R θ)⁻¹ - φ̇` connecting derivatives with
respect to `θ` and natural parameter `s`. -/
theorem tiltCurv_eq {R φ φ_s s : ℝ → ℝ} {θ φ' φdot : ℝ}
    (hs : HasDerivAt s (R θ) θ) (hR : R θ ≠ 0) (hφ : HasDerivAt φ φ' θ)
    (hφ_s : HasDerivAt φ_s φdot (s θ)) (hφ_eq : ∀ᶠ u in 𝓝 θ, φ_s (s u) = φ u) :
    (1 - φ') / R θ = (R θ)⁻¹ - φdot := by
  have hcomp : HasDerivAt (fun u ↦ φ_s (s u)) (φdot * R θ) θ := hφ_s.comp θ hs
  have hchain : φdot * R θ = φ' := (hcomp.congr_of_eventuallyEq (EventuallyEq.symm hφ_eq)).unique hφ
  field_simp [hR]
  linear_combination hchain

/-- Moving-coframe equations along natural parameter `s` given a continuous local right-inverse
`θOfS` of `s` around `s θ`. -/
theorem coframe_equations_of_local_inverse {τ_s ν_s : ℝ → ℝ²} {R φ φ_s s θOfS : ℝ → ℝ}
    {θ φ' φdot : ℝ}
    (hs : HasDerivAt s (R θ) θ) (hR : R θ ≠ 0)
    (hφ : HasDerivAt φ φ' θ) (hφ_s : HasDerivAt φ_s φdot (s θ))
    (hφ_eq : ∀ᶠ u in 𝓝 θ, φ_s (s u) = φ u)
    (hθOfS_at : θOfS (s θ) = θ) (hθOfS_cont : ContinuousAt θOfS (s θ))
    (hinv : ∀ᶠ σ in 𝓝 (s θ), s (θOfS σ) = σ)
    (hτ_s : ∀ᶠ u in 𝓝 θ, τ_s (s u) = cotangentField φ u)
    (hν_s : ∀ᶠ u in 𝓝 θ, ν_s (s u) = conormalField φ u) :
    HasDerivAt τ_s (((1 - φ') / R θ) • ν_s (s θ)) (s θ) ∧
      HasDerivAt ν_s (-((1 - φ') / R θ) • τ_s (s θ)) (s θ) ∧
      (1 - φ') / R θ = (R θ)⁻¹ - φdot := by
  have hs' : HasDerivAt s (R θ) (θOfS (s θ)) := by rwa [hθOfS_at]
  have hθOfS_deriv : HasDerivAt θOfS (R θ)⁻¹ (s θ) :=
    hs'.of_local_left_inverse hθOfS_cont hR hinv
  have hτθ : τ_s (s θ) = cotangentField φ θ := hτ_s.self_of_nhds
  have hνθ : ν_s (s θ) = conormalField φ θ := hν_s.self_of_nhds
  have htend : Tendsto θOfS (𝓝 (s θ)) (𝓝 θ) := by
    have ht := hθOfS_cont.tendsto
    rwa [hθOfS_at] at ht
  have hτ_eq : τ_s =ᶠ[𝓝 (s θ)] (cotangentField φ ∘ θOfS) := by
    filter_upwards [hinv, htend.eventually hτ_s] with σ hσ1 hσ2
    simpa [Function.comp_apply, hσ1] using hσ2
  have hν_eq : ν_s =ᶠ[𝓝 (s θ)] (conormalField φ ∘ θOfS) := by
    filter_upwards [hinv, htend.eventually hν_s] with σ hσ1 hσ2
    simpa [Function.comp_apply, hσ1] using hσ2
  refine ⟨?_, ?_, tiltCurv_eq hs hR hφ hφ_s hφ_eq⟩
  · have hcomp :=
      ((hasDerivAt_cotangentField hφ).scomp_of_eq (s θ) hθOfS_deriv
        hθOfS_at.symm).congr_of_eventuallyEq hτ_eq
    convert hcomp using 1
    rw [hνθ, smul_smul, div_eq_inv_mul]
  · have hcomp :=
      ((hasDerivAt_conormalField hφ).scomp_of_eq (s θ) hθOfS_deriv
        hθOfS_at.symm).congr_of_eventuallyEq hν_eq
    convert hcomp using 1
    rw [hτθ, smul_smul]
    congr 1
    ring

/-- Moving-coframe equations along natural parameter `s` when `s` has nonzero strict derivative
`R θ` at `θ`. -/
theorem coframe_equations {τ_s ν_s : ℝ → ℝ²} {R φ φ_s s : ℝ → ℝ} {θ φ' φdot : ℝ}
    (hs : HasStrictDerivAt s (R θ) θ) (hR : R θ ≠ 0)
    (hφ : HasDerivAt φ φ' θ) (hφ_s : HasDerivAt φ_s φdot (s θ))
    (hφ_eq : ∀ᶠ u in 𝓝 θ, φ_s (s u) = φ u)
    (hτ_s : ∀ᶠ u in 𝓝 θ, τ_s (s u) = cotangentField φ u)
    (hν_s : ∀ᶠ u in 𝓝 θ, ν_s (s u) = conormalField φ u) :
    HasDerivAt τ_s (((1 - φ') / R θ) • ν_s (s θ)) (s θ) ∧
      HasDerivAt ν_s (-((1 - φ') / R θ) • τ_s (s θ)) (s θ) ∧
      (1 - φ') / R θ = (R θ)⁻¹ - φdot :=
  coframe_equations_of_local_inverse hs.hasDerivAt hR hφ hφ_s hφ_eq
    (hs.hasStrictFDerivAt_equiv hR).localInverse_apply_image
    (hs.hasStrictFDerivAt_equiv hR).localInverse_continuousAt
    (hs.eventually_right_inverse hR) hτ_s hν_s

/-- Moving-coframe equations along `signedArcLength R θ₀` for a continuous radius of curvature `R`
with `R θ ≠ 0`. -/
theorem coframe_equations_of_signedArcLength {τ_s ν_s : ℝ → ℝ²} {R φ φ_s : ℝ → ℝ}
    (hR_cont : Continuous R) (θ₀ : ℝ) {θ φ' φdot : ℝ} (hR : R θ ≠ 0)
    (hφ : HasDerivAt φ φ' θ) (hφ_s : HasDerivAt φ_s φdot (signedArcLength R θ₀ θ))
    (hφ_eq : ∀ᶠ u in 𝓝 θ, φ_s (signedArcLength R θ₀ u) = φ u)
    (hτ_s : ∀ᶠ u in 𝓝 θ, τ_s (signedArcLength R θ₀ u) = cotangentField φ u)
    (hν_s : ∀ᶠ u in 𝓝 θ, ν_s (signedArcLength R θ₀ u) = conormalField φ u) :
    HasDerivAt τ_s (((1 - φ') / R θ) • ν_s (signedArcLength R θ₀ θ))
        (signedArcLength R θ₀ θ) ∧
      HasDerivAt ν_s (-((1 - φ') / R θ) • τ_s (signedArcLength R θ₀ θ))
        (signedArcLength R θ₀ θ) ∧
      (1 - φ') / R θ = (R θ)⁻¹ - φdot :=
  coframe_equations (hasStrictDerivAt_signedArcLength hR_cont θ₀ θ) hR hφ hφ_s hφ_eq hτ_s hν_s

/-- Canonical natural-parameter moving-coframe equations constructed directly from `(R, φ, s)`
via `hs.localInverse` when `HasStrictDerivAt s (R θ) θ` with `R θ ≠ 0`. -/
theorem coframe_equations_of_angle {R φ s : ℝ → ℝ} {θ φ' : ℝ}
    (hs : HasStrictDerivAt s (R θ) θ) (hR : R θ ≠ 0) (hφ : HasDerivAt φ φ' θ) :
    let θOfS :=
      HasStrictFDerivAt.localInverse _ _ _ (hs.hasStrictFDerivAt_equiv hR)
    let φ_s := φ ∘ θOfS
    let τ_s := cotangentField φ ∘ θOfS
    let ν_s := conormalField φ ∘ θOfS
    let φdot := φ' / R θ
    let χ := (1 - φ') / R θ
    θOfS (s θ) = θ ∧
      HasDerivAt φ_s φdot (s θ) ∧
      HasDerivAt τ_s (χ • ν_s (s θ)) (s θ) ∧
      HasDerivAt ν_s (-(χ • τ_s (s θ))) (s θ) ∧
      χ = (R θ)⁻¹ - φdot := by
  dsimp only
  set θOfS := (hs.hasStrictFDerivAt_equiv hR).localInverse
  have hθOfS_at : θOfS (s θ) = θ := (hs.hasStrictFDerivAt_equiv hR).localInverse_apply_image
  have hs' : HasDerivAt s (R θ) (θOfS (s θ)) := by
    rw [hθOfS_at]
    exact hs.hasDerivAt
  have hθOfS_deriv : HasDerivAt θOfS (R θ)⁻¹ (s θ) :=
    hs'.of_local_left_inverse (hs.hasStrictFDerivAt_equiv hR).localInverse_continuousAt hR
      (hs.hasStrictFDerivAt_equiv hR).eventually_right_inverse
  have hφ_s : HasDerivAt (φ ∘ θOfS) (φ' / R θ) (s θ) := by
    convert hφ.scomp_of_eq (s θ) hθOfS_deriv hθOfS_at.symm using 1
    rw [smul_eq_mul, div_eq_inv_mul]
  have hleft : ∀ᶠ u in 𝓝 θ, θOfS (s u) = u := hs.eventually_left_inverse hR
  obtain ⟨hτ, hν, hχ⟩ := coframe_equations
    (φ_s := φ ∘ θOfS) (τ_s := cotangentField φ ∘ θOfS) (ν_s := conormalField φ ∘ θOfS)
    hs hR hφ hφ_s
    (hleft.mono fun u hu ↦ by rw [Function.comp_apply, hu])
    (hleft.mono fun u hu ↦ by rw [Function.comp_apply, hu])
    (hleft.mono fun u hu ↦ by rw [Function.comp_apply, hu])
  refine ⟨hθOfS_at, hφ_s, hτ, ?_, hχ⟩
  convert hν using 1
  rw [neg_smul]

end MovingCoframe

/-! ### Section 3: Conormal Caustic and Inclination Parametrization -/

section ConormalCaustic

/-- Angle of inclination `θ₁(θ) = θ + π / 2 - φ(θ)` of the conormal caustic at parameter `θ`. -/
noncomputable def causticAngle (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  θ + π / 2 - φ θ

/-- Definitional unfolding of `causticAngle`. -/
theorem causticAngle_def (φ : ℝ → ℝ) : causticAngle φ = fun θ ↦ θ + π / 2 - φ θ := by rfl

/-- Pointwise evaluation of `causticAngle`. -/
theorem causticAngle_apply (φ : ℝ → ℝ) (θ : ℝ) : causticAngle φ θ = θ + π / 2 - φ θ := by rfl

@[simp]
theorem causticAngle_zero_tilt (θ : ℝ) : causticAngle (fun _ ↦ 0) θ = θ + π / 2 := by
  simp [causticAngle_apply]

/-- Relation between `conormalField` and `unitTangent ∘ causticAngle`. -/
theorem conormalField_eq_unitTangent_causticAngle (φ : ℝ → ℝ) (θ : ℝ) :
    conormalField φ θ = unitTangent (causticAngle φ θ) :=
  conormalField_eq_unitTangent φ θ

/-- Derivative within `S` of `causticAngle φ` at `θ`. -/
theorem hasDerivWithinAt_causticAngle {φ : ℝ → ℝ} {S : Set ℝ} {θ φ' : ℝ}
    (hφ : HasDerivWithinAt φ φ' S θ) :
    HasDerivWithinAt (causticAngle φ) (1 - φ') S θ := by
  rw [causticAngle_def]
  exact ((hasDerivWithinAt_id θ S).add_const (π / 2)).sub hφ

/-- Derivative of `causticAngle φ` at `θ`. -/
theorem hasDerivAt_causticAngle {φ : ℝ → ℝ} {θ φ' : ℝ} (hφ : HasDerivAt φ φ' θ) :
    HasDerivAt (causticAngle φ) (1 - φ') θ := by
  rw [← hasDerivWithinAt_univ] at hφ ⊢
  exact hasDerivWithinAt_causticAngle hφ

/-- Conormal ray family `r(θ) + t • conormalField φ θ` along a plane curve `r`. -/
noncomputable def conormalRayFamily (r : ℝ → ℝ²) (φ : ℝ → ℝ) (t θ : ℝ) : ℝ² :=
  r θ + t • conormalField φ θ

/-- Definitional unfolding of `conormalRayFamily`. -/
theorem conormalRayFamily_def (r : ℝ → ℝ²) (φ : ℝ → ℝ) (t : ℝ) :
    conormalRayFamily r φ t = fun θ ↦ r θ + t • conormalField φ θ := by rfl

/-- Pointwise evaluation of `conormalRayFamily`. -/
theorem conormalRayFamily_apply (r : ℝ → ℝ²) (φ : ℝ → ℝ) (t θ : ℝ) :
    conormalRayFamily r φ t θ = r θ + t • conormalField φ θ := by rfl

@[simp]
theorem conormalRayFamily_zero_tilt (r : ℝ → ℝ²) (t θ : ℝ) :
    conormalRayFamily r (fun _ ↦ 0) t θ = normalRayFamily r t θ := by
  simp [conormalRayFamily_apply, normalRayFamily_apply]

@[simp]
theorem conormalRayFamily_zero (r : ℝ → ℝ²) (φ : ℝ → ℝ) (θ : ℝ) :
    conormalRayFamily r φ 0 θ = r θ := by
  simp [conormalRayFamily_apply]

/-- Derivative within `S` of `conormalRayFamily r φ t` with respect to `θ`. -/
theorem hasDerivWithinAt_conormalRayFamily_theta {r : ℝ → ℝ²} {R φ φ' : ℝ → ℝ}
    {S : Set ℝ} {t θ : ℝ} (hr : HasDerivWithinAt r (R θ • unitTangent θ) S θ)
    (hφ : HasDerivWithinAt φ (φ' θ) S θ) :
    HasDerivWithinAt (conormalRayFamily r φ t)
      (R θ • unitTangent θ - (t * (1 - φ' θ)) • cotangentField φ θ) S θ := by
  rw [conormalRayFamily_def]
  convert hr.add ((hasDerivWithinAt_conormalField hφ).const_smul t) using 1
  rw [smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- Derivative of `conormalRayFamily r φ t` with respect to `θ`. -/
theorem hasDerivAt_conormalRayFamily_theta {r : ℝ → ℝ²} {R φ φ' : ℝ → ℝ} {t θ : ℝ}
    (hr : HasDerivAt r (R θ • unitTangent θ) θ) (hφ : HasDerivAt φ (φ' θ) θ) :
    HasDerivAt (conormalRayFamily r φ t)
      (R θ • unitTangent θ - (t * (1 - φ' θ)) • cotangentField φ θ) θ := by
  rw [← hasDerivWithinAt_univ] at hr hφ ⊢
  exact hasDerivWithinAt_conormalRayFamily_theta hr hφ

/-- Derivative of `conormalRayFamily r φ · θ` with respect to ray parameter `t`. -/
theorem hasDerivAt_conormalRayFamily_t (r : ℝ → ℝ²) (φ : ℝ → ℝ) (t θ : ℝ) :
    HasDerivAt (fun s ↦ conormalRayFamily r φ s θ) (conormalField φ θ) t := by
  have hfun : (fun s ↦ conormalRayFamily r φ s θ) = fun s ↦ r θ + s • conormalField φ θ :=
    funext fun s ↦ conormalRayFamily_apply r φ s θ
  rw [hfun]
  convert ((hasDerivAt_id t).smul_const (conormalField φ θ)).const_add (r θ) using 1
  · rfl
  · exact (one_smul ℝ (conormalField φ θ)).symm

/-- Planar cross product of the `θ`- and `t`-derivatives of `conormalRayFamily`. -/
theorem planarCross_conormalRayFamily_derivs (R φ φ' : ℝ → ℝ) (t θ : ℝ) :
    planarCross (R θ • unitTangent θ - (t * (1 - φ' θ)) • cotangentField φ θ)
        (conormalField φ θ) =
      R θ * Real.cos (φ θ) - t * (1 - φ' θ) := by
  rw [planarCross_sub_left, planarCross_smul_left, planarCross_smul_left,
    planarCross_cotangentField_conormalField, mul_one, unitTangent_eq_coframe φ θ,
    planarCross_add_left, planarCross_smul_left, planarCross_smul_left,
    planarCross_cotangentField_conormalField, planarCross_self, mul_one, mul_zero, add_zero]

/-- Envelope collinearity for the conormal ray family holds iff `t = R θ * cos (φ θ) / (1 - φ' θ)`
whenever `1 - φ' θ ≠ 0`. -/
theorem planarCross_conormalRayFamily_derivs_eq_zero_iff {R φ φ' : ℝ → ℝ} {t θ : ℝ}
    (hφ' : 1 - φ' θ ≠ 0) :
    planarCross (R θ • unitTangent θ - (t * (1 - φ' θ)) • cotangentField φ θ)
        (conormalField φ θ) = 0 ↔
      t = R θ * Real.cos (φ θ) / (1 - φ' θ) := by
  rw [planarCross_conormalRayFamily_derivs, sub_eq_zero, eq_comm, eq_div_iff hφ']

/-- Conormal caustic `c(θ) = r(θ) + (R θ * cos (φ θ) / (1 - φ' θ)) • conormalField φ θ`. -/
noncomputable def conormalCaustic (r : ℝ → ℝ²) (R φ φ' : ℝ → ℝ) (θ : ℝ) : ℝ² :=
  r θ + (R θ * Real.cos (φ θ) / (1 - φ' θ)) • conormalField φ θ

/-- Definitional unfolding of `conormalCaustic`. -/
theorem conormalCaustic_def (r : ℝ → ℝ²) (R φ φ' : ℝ → ℝ) :
    conormalCaustic r R φ φ' =
      fun θ ↦ r θ + (R θ * Real.cos (φ θ) / (1 - φ' θ)) • conormalField φ θ := by
  rfl

/-- Pointwise evaluation of `conormalCaustic`. -/
theorem conormalCaustic_apply (r : ℝ → ℝ²) (R φ φ' : ℝ → ℝ) (θ : ℝ) :
    conormalCaustic r R φ φ' θ =
      r θ + (R θ * Real.cos (φ θ) / (1 - φ' θ)) • conormalField φ θ := by
  rfl

/-- `conormalCaustic` equals `conormalRayFamily` evaluated at the envelope parameter
`R θ * cos (φ θ) / (1 - φ' θ)`. -/
theorem conormalCaustic_eq_conormalRayFamily (r : ℝ → ℝ²) (R φ φ' : ℝ → ℝ) (θ : ℝ) :
    conormalCaustic r R φ φ' θ =
      conormalRayFamily r φ (R θ * Real.cos (φ θ) / (1 - φ' θ)) θ := by
  rw [conormalCaustic_apply, conormalRayFamily_apply]

/-- At zero tilt (`φ θ = 0` and `φ' θ = 0`), `conormalCaustic` reduces to `evoluteCurve`. -/
theorem conormalCaustic_zero_tilt_at {r : ℝ → ℝ²} {R φ φ' : ℝ → ℝ} {θ : ℝ}
    (hφ : φ θ = 0) (hφ' : φ' θ = 0) :
    conormalCaustic r R φ φ' θ = evoluteCurve r R θ := by
  rw [conormalCaustic_apply, evoluteCurve_apply, conormalField_apply, hφ, hφ']
  simp

/-- For zero tilting field `φ = 0, φ' = 0`, `conormalCaustic` equals `evoluteCurve`. -/
theorem conormalCaustic_zero_tilt (r : ℝ → ℝ²) (R : ℝ → ℝ) :
    conormalCaustic r R (fun _ ↦ 0) (fun _ ↦ 0) = evoluteCurve r R :=
  funext fun _ ↦ conormalCaustic_zero_tilt_at rfl rfl

/-- Signed radius of curvature of the conormal caustic as a function of `θ`. -/
noncomputable def causticRadius (R R' φ φ' φ'' : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (1 / (1 - φ' θ) ^ 2) *
    (((1 - 2 * φ' θ) * Real.sin (φ θ) + (φ'' θ / (1 - φ' θ)) * Real.cos (φ θ)) * R θ +
      Real.cos (φ θ) * R' θ)

/-- Definitional unfolding of `causticRadius`. -/
theorem causticRadius_def (R R' φ φ' φ'' : ℝ → ℝ) :
    causticRadius R R' φ φ' φ'' = fun θ ↦
      (1 / (1 - φ' θ) ^ 2) *
        (((1 - 2 * φ' θ) * Real.sin (φ θ) + (φ'' θ / (1 - φ' θ)) * Real.cos (φ θ)) * R θ +
          Real.cos (φ θ) * R' θ) := by
  rfl

/-- Pointwise evaluation of `causticRadius`. -/
theorem causticRadius_apply (R R' φ φ' φ'' : ℝ → ℝ) (θ : ℝ) :
    causticRadius R R' φ φ' φ'' θ =
      (1 / (1 - φ' θ) ^ 2) *
        (((1 - 2 * φ' θ) * Real.sin (φ θ) + (φ'' θ / (1 - φ' θ)) * Real.cos (φ θ)) * R θ +
          Real.cos (φ θ) * R' θ) := by
  rfl

/-- At zero tilt (`φ θ = 0`, `φ' θ = 0`, `φ'' θ = 0`), `causticRadius` reduces to `R' θ`. -/
theorem causticRadius_zero_tilt_at {R R' φ φ' φ'' : ℝ → ℝ} {θ : ℝ}
    (hφ : φ θ = 0) (hφ' : φ' θ = 0) (hφ'' : φ'' θ = 0) :
    causticRadius R R' φ φ' φ'' θ = R' θ := by
  rw [causticRadius_apply, hφ, hφ', hφ'']
  simp

/-- For zero tilting field `φ = 0, φ' = 0, φ'' = 0`, `causticRadius` equals `R'`. -/
theorem causticRadius_zero_tilt (R R' : ℝ → ℝ) :
    causticRadius R R' (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) = R' :=
  funext fun _ ↦ causticRadius_zero_tilt_at rfl rfl rfl

/-- Natural-parameter caustic velocity formula in the moving coframe:
`ċ = ((1 - φ̇ / χ) * sin φ - (χ̇ / χ²) * cos φ) • ν`. -/
theorem conormalCaustic_natural_velocity_of_coframe {r_s τ_s ν_s c_s : ℝ → ℝ²}
    {φ_s χ_s : ℝ → ℝ} {σ φdot χdot : ℝ}
    (hr_s : HasDerivAt r_s (Real.cos (φ_s σ) • τ_s σ + Real.sin (φ_s σ) • ν_s σ) σ)
    (hν_s : HasDerivAt ν_s (-(χ_s σ • τ_s σ)) σ)
    (hφ_s : HasDerivAt φ_s φdot σ) (hχ_s : HasDerivAt χ_s χdot σ) (hχ0 : χ_s σ ≠ 0)
    (hc_s : ∀ᶠ s in 𝓝 σ, c_s s = r_s s + (Real.cos (φ_s s) / χ_s s) • ν_s s) :
    HasDerivAt c_s
      (((1 - φdot / χ_s σ) * Real.sin (φ_s σ) - (χdot / χ_s σ ^ 2) * Real.cos (φ_s σ)) •
        ν_s σ) σ := by
  have hcos : HasDerivAt (fun s ↦ Real.cos (φ_s s)) (-Real.sin (φ_s σ) * φdot) σ :=
    (Real.hasDerivAt_cos (φ_s σ)).comp σ hφ_s
  have hcoeff : HasDerivAt (fun s ↦ Real.cos (φ_s s) / χ_s s)
      ((-Real.sin (φ_s σ) * φdot * χ_s σ - Real.cos (φ_s σ) * χdot) / χ_s σ ^ 2) σ :=
    hcos.div hχ_s hχ0
  have hdiff := (hr_s.add (hcoeff.smul hν_s)).congr_of_eventuallyEq hc_s
  convert hdiff using 1
  have hcancel : (Real.cos (φ_s σ) / χ_s σ) • (-(χ_s σ • τ_s σ)) =
      (-Real.cos (φ_s σ)) • τ_s σ := by
    rw [smul_neg, smul_smul, div_mul_cancel₀ _ hχ0, neg_smul]
  rw [hcancel]
  have hcoeff_eq :
      ((-Real.sin (φ_s σ) * φdot) * χ_s σ - Real.cos (φ_s σ) * χdot) / χ_s σ ^ 2 =
        -((φdot / χ_s σ) * Real.sin (φ_s σ) + (χdot / χ_s σ ^ 2) * Real.cos (φ_s σ)) := by
    field_simp [hχ0]
    ring
  rw [hcoeff_eq]
  module

/-- Equivalence between the natural-parameter caustic radius formula and `causticRadius` in `θ`.
-/
theorem causticRadius_eq_natural {R R' φ φ' φ'' : ℝ → ℝ} {θ χ φdot χdot : ℝ}
    (hR0 : R θ ≠ 0) (hφ' : 1 - φ' θ ≠ 0)
    (hχ : χ = (1 - φ' θ) / R θ) (hφdot : φdot = φ' θ / R θ)
    (hχdot : χdot = (-φ'' θ * R θ - (1 - φ' θ) * R' θ) / R θ ^ 3) :
    (R θ / (1 - φ' θ)) * ((1 - φdot / χ) * Real.sin (φ θ) - (χdot / χ ^ 2) * Real.cos (φ θ)) =
      causticRadius R R' φ φ' φ'' θ := by
  rw [causticRadius_apply, hχ, hφdot, hχdot]
  field_simp [hR0, hφ']
  ring

/-- Derivative within `S` of `conormalCaustic r R φ φ'` at `θ` (`φ' θ ≠ 1`):
`d/dθ c(θ) = ((1 - φ' θ) * causticRadius R R' φ φ' φ'' θ) • unitTangent (causticAngle φ θ)`. -/
theorem hasDerivWithinAt_conormalCaustic {r : ℝ → ℝ²} {R R' φ φ' φ'' : ℝ → ℝ}
    {S : Set ℝ} {θ : ℝ} (hφ'_ne : φ' θ ≠ 1)
    (hr : HasDerivWithinAt r (R θ • unitTangent θ) S θ)
    (hR : HasDerivWithinAt R (R' θ) S θ)
    (hφ : HasDerivWithinAt φ (φ' θ) S θ)
    (hφ' : HasDerivWithinAt φ' (φ'' θ) S θ) :
    HasDerivWithinAt (conormalCaustic r R φ φ')
      (((1 - φ' θ) * causticRadius R R' φ φ' φ'' θ) • unitTangent (causticAngle φ θ)) S θ := by
  have h1m : 1 - φ' θ ≠ 0 := sub_ne_zero.mpr hφ'_ne.symm
  have hcos : HasDerivWithinAt (fun s ↦ Real.cos (φ s)) (-Real.sin (φ θ) * φ' θ) S θ :=
    (Real.hasDerivAt_cos (φ θ)).comp_hasDerivWithinAt θ hφ
  have hnum : HasDerivWithinAt (fun s ↦ R s * Real.cos (φ s))
      (R' θ * Real.cos (φ θ) + R θ * (-Real.sin (φ θ) * φ' θ)) S θ :=
    hR.mul hcos
  have hden : HasDerivWithinAt (fun s ↦ 1 - φ' s) (-φ'' θ) S θ := by
    convert (hasDerivWithinAt_const θ S (1 : ℝ)).sub hφ' using 1
    ring
  have hquot : HasDerivWithinAt (fun s ↦ R s * Real.cos (φ s) / (1 - φ' s))
      (((R' θ * Real.cos (φ θ) + R θ * (-Real.sin (φ θ) * φ' θ)) * (1 - φ' θ) -
        (R θ * Real.cos (φ θ)) * (-φ'' θ)) / (1 - φ' θ) ^ 2) S θ :=
    hnum.div hden h1m
  have hnu := hasDerivWithinAt_conormalField hφ
  have hsum := hr.add (hquot.smul hnu)
  have hfun : conormalCaustic r R φ φ' =
      fun s ↦ r s + (R s * Real.cos (φ s) / (1 - φ' s)) • conormalField φ s :=
    funext (conormalCaustic_apply r R φ φ')
  rw [hfun]
  convert hsum using 1
  rw [unitTangent_eq_coframe φ θ, ← conormalField_eq_unitTangent_causticAngle, causticRadius_apply]
  have hcancel : (R θ * Real.cos (φ θ) / (1 - φ' θ)) • (-(1 - φ' θ) • cotangentField φ θ) =
      -(R θ * Real.cos (φ θ)) • cotangentField φ θ := by
    rw [smul_smul]
    congr 1
    field_simp [h1m]
  rw [hcancel]
  have hcoeff :
      (1 - φ' θ) *
          ((1 / (1 - φ' θ) ^ 2) *
            (((1 - 2 * φ' θ) * Real.sin (φ θ) + (φ'' θ / (1 - φ' θ)) * Real.cos (φ θ)) * R θ +
              Real.cos (φ θ) * R' θ)) =
        R θ * Real.sin (φ θ) +
          ((R' θ * Real.cos (φ θ) + R θ * (-Real.sin (φ θ) * φ' θ)) * (1 - φ' θ) -
            (R θ * Real.cos (φ θ)) * (-φ'' θ)) / (1 - φ' θ) ^ 2 := by
    field_simp [h1m]
    ring
  rw [hcoeff]
  module

/-- Derivative of `conormalCaustic r R φ φ'` at `θ` (`φ' θ ≠ 1`):
`d/dθ c(θ) = ((1 - φ' θ) * causticRadius R R' φ φ' φ'' θ) • unitTangent (causticAngle φ θ)`. -/
theorem hasDerivAt_conormalCaustic {r : ℝ → ℝ²} {R R' φ φ' φ'' : ℝ → ℝ} {θ : ℝ}
    (hφ'_ne : φ' θ ≠ 1)
    (hr : HasDerivAt r (R θ • unitTangent θ) θ)
    (hR : HasDerivAt R (R' θ) θ)
    (hφ : HasDerivAt φ (φ' θ) θ)
    (hφ' : HasDerivAt φ' (φ'' θ) θ) :
    HasDerivAt (conormalCaustic r R φ φ')
      (((1 - φ' θ) * causticRadius R R' φ φ' φ'' θ) • unitTangent (causticAngle φ θ)) θ := by
  rw [← hasDerivWithinAt_univ] at hr hR hφ hφ' ⊢
  exact hasDerivWithinAt_conormalCaustic hφ'_ne hr hR hφ hφ'

/-- Reparametrizing `conormalCaustic r R φ φ'` by a differentiable inverse `θOfθ₁` to
`causticAngle φ` on `S₁ → S` yields an inclination parametrization with signed radius of curvature
`causticRadius R R' φ φ' φ'' ∘ θOfθ₁`. -/
theorem caustic_inclination_paramOn {r : ℝ → ℝ²} {R R' φ φ' φ'' θOfθ₁ : ℝ → ℝ}
    {S S₁ : Set ℝ}
    (hr : IsInclinationParamOn S r R)
    (hR : ∀ θ ∈ S, HasDerivWithinAt R (R' θ) S θ)
    (hφ : ∀ θ ∈ S, HasDerivWithinAt φ (φ' θ) S θ)
    (hφ' : ∀ θ ∈ S, HasDerivWithinAt φ' (φ'' θ) S θ)
    (hφ'_ne : ∀ θ ∈ S, φ' θ ≠ 1)
    (hmap : Set.MapsTo θOfθ₁ S₁ S)
    (hinv : ∀ θ₁ ∈ S₁, causticAngle φ (θOfθ₁ θ₁) = θ₁)
    (hθOfθ₁ : ∀ θ₁ ∈ S₁, DifferentiableWithinAt ℝ θOfθ₁ S₁ θ₁) :
    IsInclinationParamOn S₁ (conormalCaustic r R φ φ' ∘ θOfθ₁)
      (causticRadius R R' φ φ' φ'' ∘ θOfθ₁) := by
  rw [isInclinationParamOn_iff]
  intro θ₁ hθ₁
  by_cases hacc : AccPt θ₁ (𝓟 S₁)
  · have hθ : θOfθ₁ θ₁ ∈ S := hmap hθ₁
    have hθ_deriv : HasDerivWithinAt θOfθ₁ (derivWithin θOfθ₁ S₁ θ₁) S₁ θ₁ :=
      (hθOfθ₁ θ₁ hθ₁).hasDerivWithinAt
    have hcaust_ang : HasDerivWithinAt (causticAngle φ) (1 - φ' (θOfθ₁ θ₁)) S (θOfθ₁ θ₁) :=
      hasDerivWithinAt_causticAngle (hφ (θOfθ₁ θ₁) hθ)
    have hchain : HasDerivWithinAt (causticAngle φ ∘ θOfθ₁)
        ((1 - φ' (θOfθ₁ θ₁)) * derivWithin θOfθ₁ S₁ θ₁) S₁ θ₁ :=
      hcaust_ang.comp θ₁ hθ_deriv hmap
    have hid : HasDerivWithinAt (causticAngle φ ∘ θOfθ₁) 1 S₁ θ₁ :=
      (hasDerivWithinAt_id θ₁ S₁).congr (fun x hx ↦ hinv x hx) (hinv θ₁ hθ₁)
    have hmul : (1 - φ' (θOfθ₁ θ₁)) * derivWithin θOfθ₁ S₁ θ₁ = 1 :=
      hacc.uniqueDiffWithinAt.eq_deriv S₁ hchain hid
    have hc_deriv := hasDerivWithinAt_conormalCaustic (hφ'_ne (θOfθ₁ θ₁) hθ)
      ((isInclinationParamOn_iff.mp hr) (θOfθ₁ θ₁) hθ) (hR (θOfθ₁ θ₁) hθ)
      (hφ (θOfθ₁ θ₁) hθ) (hφ' (θOfθ₁ θ₁) hθ)
    have hcomp := hc_deriv.scomp θ₁ hθ_deriv hmap
    convert hcomp using 1
    simp only [Function.comp_apply, hinv θ₁ hθ₁, smul_smul]
    congr 1
    calc
      causticRadius R R' φ φ' φ'' (θOfθ₁ θ₁)
        = ((1 - φ' (θOfθ₁ θ₁)) * derivWithin θOfθ₁ S₁ θ₁) *
            causticRadius R R' φ φ' φ'' (θOfθ₁ θ₁) := by rw [hmul, one_mul]
      _ = derivWithin θOfθ₁ S₁ θ₁ *
            ((1 - φ' (θOfθ₁ θ₁)) * causticRadius R R' φ φ' φ'' (θOfθ₁ θ₁)) := by ring
  · exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr (.of_not_accPt hacc)

/-- Global inclination parametrization of `conormalCaustic r R φ φ' ∘ θOfθ₁` when `θOfθ₁` is a
differentiable global right-inverse of `causticAngle φ`. -/
theorem caustic_inclination_param {r : ℝ → ℝ²} {R R' φ φ' φ'' θOfθ₁ : ℝ → ℝ}
    (hr : IsInclinationParam r R)
    (hR : ∀ θ, HasDerivAt R (R' θ) θ)
    (hφ : ∀ θ, HasDerivAt φ (φ' θ) θ)
    (hφ' : ∀ θ, HasDerivAt φ' (φ'' θ) θ)
    (hφ'_ne : ∀ θ, φ' θ ≠ 1)
    (hinv : ∀ θ₁, causticAngle φ (θOfθ₁ θ₁) = θ₁)
    (hθOfθ₁ : Differentiable ℝ θOfθ₁) :
    IsInclinationParam (conormalCaustic r R φ φ' ∘ θOfθ₁)
      (causticRadius R R' φ φ' φ'' ∘ θOfθ₁) := by
  rw [← isInclinationParamOn_univ_iff]
  exact caustic_inclination_paramOn (hr.on Set.univ)
    (fun θ _ ↦ (hR θ).hasDerivWithinAt) (fun θ _ ↦ (hφ θ).hasDerivWithinAt)
    (fun θ _ ↦ (hφ' θ).hasDerivWithinAt) (fun θ _ ↦ hφ'_ne θ)
    (Set.mapsTo_univ _ _) (fun θ₁ _ ↦ hinv θ₁)
    (fun θ₁ _ ↦ (hθOfθ₁ θ₁).differentiableWithinAt)

/-- Canonical inverse function theorem construction on an open interval `I = Set.Ioo a b`: when
`φ' θ ≠ 1` and `φ'` is continuous on `I`, `θOfθ₁ := Function.invFunOn (causticAngle φ) I` maps
`I₁ := causticAngle φ '' I` into `I`, is a differentiable right-inverse of `causticAngle φ` on `I₁`,
and reparametrizes `conormalCaustic r R φ φ'` by inclination with signed radius of curvature
`causticRadius R R' φ φ' φ'' ∘ θOfθ₁`. -/
theorem exists_caustic_inclination_paramOn_Ioo {a b : ℝ} {r : ℝ → ℝ²}
    {R R' φ φ' φ'' : ℝ → ℝ}
    (hr : IsInclinationParamOn (Set.Ioo a b) r R)
    (hR : ∀ θ ∈ Set.Ioo a b, HasDerivWithinAt R (R' θ) (Set.Ioo a b) θ)
    (hφ : ∀ θ ∈ Set.Ioo a b, HasDerivWithinAt φ (φ' θ) (Set.Ioo a b) θ)
    (hφ'_cont : ContinuousOn φ' (Set.Ioo a b))
    (hφ' : ∀ θ ∈ Set.Ioo a b, HasDerivWithinAt φ' (φ'' θ) (Set.Ioo a b) θ)
    (hφ'_ne : ∀ θ ∈ Set.Ioo a b, φ' θ ≠ 1) :
    let I := Set.Ioo a b
    let I₁ := causticAngle φ '' I
    let θOfθ₁ := Function.invFunOn (causticAngle φ) I
    Set.MapsTo θOfθ₁ I₁ I ∧
      (∀ θ₁ ∈ I₁, causticAngle φ (θOfθ₁ θ₁) = θ₁) ∧
      (∀ θ₁ ∈ I₁, DifferentiableWithinAt ℝ θOfθ₁ I₁ θ₁) ∧
      IsInclinationParamOn I₁ (conormalCaustic r R φ φ' ∘ θOfθ₁)
        (causticRadius R R' φ φ' φ'' ∘ θOfθ₁) := by
  dsimp only
  set I := Set.Ioo a b
  set I₁ := causticAngle φ '' I
  set θOfθ₁ := Function.invFunOn (causticAngle φ) I
  have hcaust_at : ∀ θ ∈ I, HasDerivAt (causticAngle φ) (1 - φ' θ) θ := fun θ hθ ↦
    hasDerivAt_causticAngle ((hφ θ hθ).hasDerivAt (isOpen_Ioo.mem_nhds hθ))
  have hinj : Set.InjOn (causticAngle φ) I := by
    intro u hu v hv huv
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · have hsub : Set.Icc u v ⊆ I := Set.ordConnected_Ioo.out hu hv
      have hcont : ContinuousOn (causticAngle φ) (Set.Icc u v) :=
        fun x hx ↦ (hcaust_at x (hsub hx)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hzero⟩ := exists_hasDerivAt_eq_zero hlt hcont huv
        (fun x hx ↦ hcaust_at x (hsub (Set.Ioo_subset_Icc_self hx)))
      exact absurd (sub_eq_zero.mp hzero).symm (hφ'_ne c (hsub (Set.Ioo_subset_Icc_self hc)))
    · rfl
    · have hsub : Set.Icc v u ⊆ I := Set.ordConnected_Ioo.out hv hu
      have hcont : ContinuousOn (causticAngle φ) (Set.Icc v u) :=
        fun x hx ↦ (hcaust_at x (hsub hx)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hzero⟩ := exists_hasDerivAt_eq_zero hgt hcont huv.symm
        (fun x hx ↦ hcaust_at x (hsub (Set.Ioo_subset_Icc_self hx)))
      exact absurd (sub_eq_zero.mp hzero).symm (hφ'_ne c (hsub (Set.Ioo_subset_Icc_self hc)))
  have hmap : Set.MapsTo θOfθ₁ I₁ I := fun _ hθ₁ ↦ Function.invFunOn_mem hθ₁
  have hinv : ∀ θ₁ ∈ I₁, causticAngle φ (θOfθ₁ θ₁) = θ₁ := fun _ hθ₁ ↦ Function.invFunOn_eq hθ₁
  have hleft : ∀ θ ∈ I, θOfθ₁ (causticAngle φ θ) = θ := fun θ hθ ↦
    hinj (hmap ⟨θ, hθ, rfl⟩) hθ (hinv (causticAngle φ θ) ⟨θ, hθ, rfl⟩)
  have hθOfθ₁_diff : ∀ θ₁ ∈ I₁, DifferentiableWithinAt ℝ θOfθ₁ I₁ θ₁ := by
    intro θ₁ hθ₁
    set θ := θOfθ₁ θ₁
    have hθ : θ ∈ I := hmap hθ₁
    have hθ_eq : causticAngle φ θ = θ₁ := hinv θ₁ hθ₁
    have h1m : 1 - φ' θ ≠ 0 := sub_ne_zero.mpr (hφ'_ne θ hθ).symm
    have hstrict : HasStrictDerivAt (causticAngle φ) (1 - φ' θ) θ :=
      hasStrictDerivAt_of_hasDerivAt_of_continuousAt
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hθ) fun u hu ↦ hcaust_at u hu)
        ((continuousOn_const.sub hφ'_cont).continuousAt (isOpen_Ioo.mem_nhds hθ))
    set g := (hstrict.hasStrictFDerivAt_equiv h1m).localInverse
    have hg_at : g θ₁ = θ := by
      rw [← hθ_eq]
      exact (hstrict.hasStrictFDerivAt_equiv h1m).localInverse_apply_image
    have hg_cont : ContinuousAt g θ₁ := by
      rw [← hθ_eq]
      exact (hstrict.hasStrictFDerivAt_equiv h1m).localInverse_continuousAt
    have hg_right : ∀ᶠ y in 𝓝 θ₁, causticAngle φ (g y) = y := by
      rw [← hθ_eq]
      exact hstrict.eventually_right_inverse h1m
    have hg_in_I : ∀ᶠ y in 𝓝 θ₁, g y ∈ I := by
      have ht : Tendsto g (𝓝 θ₁) (𝓝 θ) := by
        have ht0 := hg_cont.tendsto
        rwa [hg_at] at ht0
      exact ht.eventually (isOpen_Ioo.mem_nhds hθ)
    have hcaust_g : HasDerivAt (causticAngle φ) (1 - φ' θ) (g θ₁) := by
      rw [hg_at]
      exact hcaust_at θ hθ
    have hg_deriv : HasDerivAt g (1 - φ' θ)⁻¹ θ₁ :=
      hcaust_g.of_local_left_inverse hg_cont h1m hg_right
    have hθ_eq_g : θOfθ₁ =ᶠ[𝓝 θ₁] g := by
      filter_upwards [hg_right, hg_in_I] with y hy_eq hy_I
      conv_lhs => rw [← hy_eq]
      exact hleft (g y) hy_I
    exact (hg_deriv.differentiableAt.congr_of_eventuallyEq hθ_eq_g).differentiableWithinAt
  exact ⟨hmap, hinv, hθOfθ₁_diff,
    caustic_inclination_paramOn hr hR hφ hφ' hφ'_ne hmap hinv hθOfθ₁_diff⟩

/-- If `φ' = 1` throughout an open interval `Set.Ioo a b`, then `causticAngle φ` is constant on
`Set.Ioo a b` (parallel rays). -/
theorem causticAngle_const_of_deriv_eq_one {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : ∀ θ ∈ Set.Ioo a b, HasDerivWithinAt φ 1 (Set.Ioo a b) θ) :
    ∀ θ₁ ∈ Set.Ioo a b, ∀ θ₂ ∈ Set.Ioo a b, causticAngle φ θ₁ = causticAngle φ θ₂ := by
  intro θ₁ hθ₁ θ₂ hθ₂
  have hdiff : DifferentiableOn ℝ (causticAngle φ) (Set.Ioo a b) :=
    fun θ hθ ↦ (hasDerivWithinAt_causticAngle (hφ θ hθ)).differentiableWithinAt
  have hzero : Set.EqOn (deriv (causticAngle φ)) (fun _ ↦ 0) (Set.Ioo a b) := fun θ hθ ↦ by
    have hd := (hasDerivWithinAt_causticAngle (hφ θ hθ)).hasDerivAt (isOpen_Ioo.mem_nhds hθ)
    rw [hd.deriv, sub_self]
  exact IsOpen.eqOn_of_deriv_eq isOpen_Ioo isPreconnected_Ioo hdiff
    (differentiableOn_const (causticAngle φ θ₂))
    (fun θ hθ ↦ by rw [hzero hθ, deriv_const]) hθ₂ rfl hθ₁

/-- If `φ' = 1` throughout an open interval `Set.Ioo a b`, then `conormalField φ` is constant on
`Set.Ioo a b` (all rays are parallel). -/
theorem conormalField_const_of_deriv_eq_one {φ : ℝ → ℝ} {a b : ℝ}
    (hφ : ∀ θ ∈ Set.Ioo a b, HasDerivWithinAt φ 1 (Set.Ioo a b) θ) :
    ∀ θ₁ ∈ Set.Ioo a b, ∀ θ₂ ∈ Set.Ioo a b, conormalField φ θ₁ = conormalField φ θ₂ := by
  intro θ₁ hθ₁ θ₂ hθ₂
  rw [conormalField_eq_unitTangent_causticAngle, conormalField_eq_unitTangent_causticAngle,
    causticAngle_const_of_deriv_eq_one hφ θ₁ hθ₁ θ₂ hθ₂]

/-- Parallel-ray degeneracy of the conormal ray envelope determinant when `φ' θ = 1`:
`planarCross (∂_θ conormalRayFamily) (∂_t conormalRayFamily) = R θ * cos (φ θ)`,
independent of the ray parameter `t`. -/
theorem planarCross_conormalRayFamily_derivs_of_deriv_eq_one {R φ φ' : ℝ → ℝ} {θ : ℝ}
    (hφ' : φ' θ = 1) (t : ℝ) :
    planarCross (R θ • unitTangent θ - (t * (1 - φ' θ)) • cotangentField φ θ)
        (conormalField φ θ) =
      R θ * Real.cos (φ θ) := by
  rw [planarCross_conormalRayFamily_derivs, hφ', sub_self, mul_zero, sub_zero]

end ConormalCaustic

end Papers.arxiv_2206_09510
