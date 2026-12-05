module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T Curtright, H Alshal, "Newtonian Gravity
   on an N-Sphere", arXiv:2211.08236 (v1), https://arxiv.org/abs/2211.08236. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08236.TwoSphere

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Antipodal Dipole Green Functions and Multi-Particle Charge Neutrality on S₂(R) and S_N(R)

Formalizes Subsection "Miscellaneous Additional Notes for the 2-Sphere" of Curtright and Alshal,
*Newtonian Gravity on an N-Sphere* (`arXiv:2211.08236v1`, lines 435–536, Eqs. (23)–(34)) under
standard Lean axioms:

1. **Inhomogeneous background-cancelling logarithmic potential** (Eqs. (23)–(25)):
   `∇² ((R² / (4π)) ln(sin θ)) = -1 / (4π)` on `(0, π)`, and
   `(1 / (4π)) ln(1 - cos θ) - (1 / (4π)) ln(sin θ) = (1 / (4π)) ln(tan(θ/2))`.
2. **Half-strength antipodal dipole Green function** (Eqs. (26)–(30)):
   `G_{1/2}(R, θ) = (R² / (4π)) ln(tan(θ/2))` is harmonic on `(0, π)` (`∇² G_{1/2} = 0`)
   with opposite north and south polar cap fluxes `+1/2` and `-1/2`, and two-point version
   `halfDipoleGreenS2Point R r s`.
3. **Logarithmic decompositions and unit-strength antipodal dipole Green function**
   (Eqs. (31)–(34)): `ln(sin θ) = (1/2) (ln(1 - cos θ) + ln(1 + cos θ))`,
   `ln((1 - cos θ) / (1 + cos θ)) = 2 ln(tan(θ/2))`, and
   `G_{\mathrm{dipole}}(R, r⃗, s⃗) = G_{\mathrm{Laplace}}(r⃗, s⃗) - G_{\mathrm{Laplace}}(r⃗, -s⃗)`
   with cap fluxes `+1` and `-1`.
4. **2-sphere Laplace-Beltrami operator and multi-particle neutrality on `S₂(R)` and `S_N(R)`**
   (lines 533–536): `sphereLaplacianS2` on `S₂(R)` and ambient 0-homogeneous `nsphereLaplacian`
   on `S_N(R)` (`1 ≤ N`), showing that a finite superposition of point charges `q : Fin n → ℝ`
   has uniform background density `-(1 / (4π)) ∑ i, q i` on `S₂(R)` (respectively
   `-(R⁻² / A_N) ∑ i, q i` on `S_N(R)`), vanishing if and only if `∑ i, q i = 0`.

## Source correspondence

* `NewtonianGravityNSphere.tex` (`arXiv:2211.08236v1`):
  - Eqs. (23)–(25) (lines 437–452): `nsphereRadialLaplacian_log_sin_unit`,
    `nsphereRadialLaplacian_log_sin`, `one_sub_cos_div_sin_eq_tan_half`,
    `log_one_sub_cos_sub_log_sin`.
  - Eqs. (26)–(30) (lines 453–501): `deriv_log_tan_half_mul_sin`,
    `nsphereRadialLaplacian_log_tan_half`, `northCapFlux_log_tan_half`,
    `southCapFlux_log_tan_half`, `halfDipoleGreenS2`, `halfDipoleGreenS2_def`,
    `halfDipoleGreenS2_capFluxes`, `halfDipoleGreenS2Point`, `halfDipoleGreenS2Point_def`.
  - Eqs. (31)–(34) & multi-particle neutrality (lines 502–536): `log_sin_eq_half_log_add`,
    `log_one_sub_cos_div_one_add_cos`, `dipoleGreenS2`, `dipoleGreenS2_def`,
    `dipoleGreenS2_capFluxes`, `dipoleGreenS2Point`, `dipoleGreenS2Point_def`,
    `dipoleGreenS2Point_eq_sub`, `multiPointGreenS2`, `multiPointGreenS2_def`,
    `multiPointBackgroundDensityS2`, `multiPointBackgroundDensityS2_def`,
    `multiPointBackgroundDensityS2_eq_zero_iff`, `sphereLaplacianS2`, `sphereLaplacianS2_def`,
    `sphereLaplacianS2_greenLaplaceS2`, `sphereLaplacianS2_multiPointGreenS2`,
    `sphereLaplacianS2_multiPointGreenS2_eq_zero_iff`, `nsphereMultiPointGreen`,
    `nsphereMultiPointGreen_def`, `nsphereGreenUnit`, `nsphereGreenUnit_def`,
    `nsphereLaplacian`, `nsphereLaplacian_def`, `nsphereLaplacian_nsphereGreen`,
    `nsphereLaplacian_nsphereMultiPointGreen`,
    `nsphereLaplacian_nsphereMultiPointGreen_eq_zero_iff`.

## Formalization Notes

None for this module.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2211_08236

private lemma one_sub_cos_pos {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) : 0 < 1 - Real.cos θ := by
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
  rwa [Real.cos_zero, ← sub_pos] at hlt

private lemma one_add_cos_pos {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) : 0 < 1 + Real.cos θ := by
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2
  rw [Real.cos_pi] at hlt; linarith

private lemma tan_half_pos {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) : 0 < Real.tan (θ / 2) :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hθ.1]) (by linarith [hθ.2])

private lemma cos_half_ne_zero {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    Real.cos (θ / 2) ≠ 0 :=
  (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩).ne'

private lemma sin_half_ne_zero {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    Real.sin (θ / 2) ≠ 0 :=
  (Real.sin_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩).ne'

private lemma hasDerivAt_linear (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a + b * t) b x :=
  ((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).congr_deriv (by ring)

private lemma hasDerivAt_quad (a b c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a + b * t + c * t ^ 2) (b + 2 * c * x) x :=
  (((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).add
    (((hasDerivAt_id x).pow 2).const_mul c)).congr_deriv (by simp only [id_eq]; ring)

private lemma hasDerivAt_trig (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * Real.cos t + b * Real.sin t)
      (-a * Real.sin x + b * Real.cos x) x :=
  (((Real.hasDerivAt_cos x).const_mul a).add ((Real.hasDerivAt_sin x).const_mul b)).congr_deriv
    (by ring)

/-! ### Inhomogeneous Logarithmic Potential and Tangent Half-Angle Identities -/

/-- Eqs. (23)–(24) at general radius `R ≠ 0`: away from the poles `θ = 0` and `θ = π`,
`∇² ((R² / (4π)) ln(sin θ)) = -1 / (4π)`. -/
theorem nsphereRadialLaplacian_log_sin {R θ : ℝ} (hR : R ≠ 0)
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereRadialLaplacian R 2
        (fun t ↦ (R ^ 2 / (4 * Real.pi)) * Real.log (Real.sin t)) θ =
      -(1 / (4 * Real.pi)) := by
  rw [nsphereRadialLaplacian_def]; simp only [show 2 - 1 = 1 by omega, pow_one]
  have hev : (fun t ↦ Real.sin t *
      deriv (fun s ↦ (R ^ 2 / (4 * Real.pi)) * Real.log (Real.sin s)) t) =ᶠ[𝓝 θ]
      fun t ↦ (R ^ 2 / (4 * Real.pi)) * Real.cos t := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    have hsin : 0 < Real.sin t := Real.sin_pos_of_mem_Ioo ht
    rw [(((Real.hasDerivAt_sin t).log hsin.ne').const_mul (R ^ 2 / (4 * Real.pi))).deriv]
    field_simp [Real.pi_ne_zero, hsin.ne']
  rw [hev.deriv_eq, ((Real.hasDerivAt_cos θ).const_mul (R ^ 2 / (4 * Real.pi))).deriv]
  field_simp [hR, Real.pi_ne_zero, (Real.sin_pos_of_mem_Ioo hθ).ne']

/-- Eqs. (23)–(24) on the unit 2-sphere (`R = 1`):
`∇² ((1 / (4π)) ln(sin θ)) = -1 / (4π)` on `(0, π)`. -/
theorem nsphereRadialLaplacian_log_sin_unit {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereRadialLaplacian 1 2
        (fun t ↦ (1 / (4 * Real.pi)) * Real.log (Real.sin t)) θ =
      -(1 / (4 * Real.pi)) := by
  simpa using nsphereRadialLaplacian_log_sin one_ne_zero hθ

/-- Trigonometric half-angle identity `(1 - cos θ) / sin θ = tan(θ / 2)` for `θ ∈ (0, π)`. -/
theorem one_sub_cos_div_sin_eq_tan_half {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    (1 - Real.cos θ) / Real.sin θ = Real.tan (θ / 2) := by
  have hcos_eq : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h; linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin_eq : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at h
  have hsc : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
  rw [Real.tan_eq_sin_div_cos, hcos_eq, hsin_eq]
  field_simp [sin_half_ne_zero hθ, cos_half_ne_zero hθ]; nlinarith

/-- Eq. (25): `(1 / (4π)) ln(1 - cos θ) - (1 / (4π)) ln(sin θ) = (1 / (4π)) ln(tan(θ / 2))`
for `θ ∈ (0, π)`. -/
theorem log_one_sub_cos_sub_log_sin {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    (1 / (4 * Real.pi)) * Real.log (1 - Real.cos θ) -
        (1 / (4 * Real.pi)) * Real.log (Real.sin θ) =
      (1 / (4 * Real.pi)) * Real.log (Real.tan (θ / 2)) := by
  rw [← mul_sub, ← Real.log_div (one_sub_cos_pos hθ).ne'
    (Real.sin_pos_of_mem_Ioo hθ).ne', one_sub_cos_div_sin_eq_tan_half hθ]

/-! ### Half-Strength Antipodal Dipole Green Function -/

private lemma hasDerivAt_log_tan_half {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    HasDerivAt (fun t ↦ Real.log (Real.tan (t / 2))) ((Real.sin θ)⁻¹) θ := by
  have htan : HasDerivAt (fun t ↦ Real.tan (t / 2)) ((1 / 2) / Real.cos (θ / 2) ^ 2) θ := by
    convert (Real.hasDerivAt_tan (cos_half_ne_zero hθ)).comp θ
      (by simpa using (hasDerivAt_id θ).div_const 2) using 1
    · rfl
    · ring
  refine (htan.log (tan_half_pos hθ).ne').congr_deriv ?_
  have hsin_eq : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at h
  rw [Real.tan_eq_sin_div_cos, hsin_eq]; field_simp [sin_half_ne_zero hθ, cos_half_ne_zero hθ]

/-- Derivative identity (line 464): `(∂_θ ln(tan(θ / 2))) sin θ = 1` for `θ ∈ (0, π)`. -/
theorem deriv_log_tan_half_mul_sin {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    deriv (fun t ↦ Real.log (Real.tan (t / 2))) θ * Real.sin θ = 1 := by
  rw [(hasDerivAt_log_tan_half hθ).deriv, inv_mul_cancel₀ (Real.sin_pos_of_mem_Ioo hθ).ne']

/-- Harmonicity away from the poles (lines 453–456, 521–524):
`∇² ln(tan(θ / 2)) = 0` for `R : ℝ` and `θ ∈ (0, π)`. -/
theorem nsphereRadialLaplacian_log_tan_half (R : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereRadialLaplacian R 2 (fun t ↦ Real.log (Real.tan (t / 2))) θ = 0 := by
  rw [nsphereRadialLaplacian_def]; simp only [show 2 - 1 = 1 by omega, pow_one]
  have hev : (fun t ↦ Real.sin t * deriv (fun s ↦ Real.log (Real.tan (s / 2))) t) =ᶠ[𝓝 θ]
      fun _ ↦ (1 : ℝ) :=
    Filter.Eventually.mono (Ioo_mem_nhds hθ.1 hθ.2) fun t ht ↦ by
      dsimp only; rw [mul_comm, deriv_log_tan_half_mul_sin ht]
  rw [hev.deriv_eq, deriv_const, mul_zero]

/-- Eq. (26): Gauss's law flux of `ln(tan(θ / 2))` out of a north polar cap:
`(1 / R²) ∫_0^{2π} (∂_θ ln(tan(θ / 2))) sin θ dφ = 2π / R²` for `θ ∈ (0, π)`. -/
theorem northCapFlux_log_tan_half (R : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    (1 / R ^ 2) *
        ∫ _φ in (0 : ℝ)..(2 * Real.pi),
          deriv (fun t ↦ Real.log (Real.tan (t / 2))) θ * Real.sin θ =
      2 * Real.pi / R ^ 2 := by
  rw [deriv_log_tan_half_mul_sin hθ, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Eq. (27): Gauss's law flux of `ln(tan(θ / 2))` out of a south polar cap:
`-(1 / R²) ∫_0^{2π} (∂_θ ln(tan(θ / 2))) sin θ dφ = -2π / R²` for `θ ∈ (0, π)`. -/
theorem southCapFlux_log_tan_half (R : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    -(1 / R ^ 2) *
        ∫ _φ in (0 : ℝ)..(2 * Real.pi),
          deriv (fun t ↦ Real.log (Real.tan (t / 2))) θ * Real.sin θ =
      -(2 * Real.pi / R ^ 2) := by
  rw [deriv_log_tan_half_mul_sin hθ, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Eq. (29): Half-strength antipodal dipole Green function on `S₂(R)`:
`G_{1/2}(R, θ) = (R² / (4π)) ln(tan(θ / 2))`. -/
@[expose] def halfDipoleGreenS2 (R θ : ℝ) : ℝ :=
  (R ^ 2 / (4 * Real.pi)) * Real.log (Real.tan (θ / 2))

/-- Definitional unfolding of `halfDipoleGreenS2`. -/
theorem halfDipoleGreenS2_def (R θ : ℝ) :
    halfDipoleGreenS2 R θ = (R ^ 2 / (4 * Real.pi)) * Real.log (Real.tan (θ / 2)) := rfl

private lemma capFluxes_const_mul_log_tan_half {R c θ : ℝ} (hR : R ≠ 0)
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereRadialLaplacian R 2 (fun t ↦ c * Real.log (Real.tan (t / 2))) θ = 0 ∧
      (1 / R ^ 2) * ∫ _φ in (0 : ℝ)..(2 * Real.pi),
        deriv (fun t ↦ c * Real.log (Real.tan (t / 2))) θ * Real.sin θ = 2 * Real.pi * c / R ^ 2 ∧
      -(1 / R ^ 2) * ∫ _φ in (0 : ℝ)..(2 * Real.pi),
        deriv (fun t ↦ c * Real.log (Real.tan (t / 2))) θ * Real.sin θ =
        -(2 * Real.pi * c / R ^ 2) := by
  have hd : ∀ t ∈ Ioo (0 : ℝ) Real.pi,
      deriv (fun s ↦ c * Real.log (Real.tan (s / 2))) t * Real.sin t = c := fun t ht ↦ by
    rw [((hasDerivAt_log_tan_half ht).const_mul c).deriv, mul_assoc,
      inv_mul_cancel₀ (Real.sin_pos_of_mem_Ioo ht).ne', mul_one]
  refine ⟨?_, by rw [hd θ hθ, intervalIntegral.integral_const, smul_eq_mul]; field_simp [hR]; ring,
    by rw [hd θ hθ, intervalIntegral.integral_const, smul_eq_mul]; field_simp [hR]; ring⟩
  rw [nsphereRadialLaplacian_def]; simp only [show 2 - 1 = 1 by omega, pow_one]
  have hev : (fun t ↦ Real.sin t * deriv (fun s ↦ c * Real.log (Real.tan (s / 2))) t) =ᶠ[𝓝 θ]
      fun _ ↦ c :=
    Filter.Eventually.mono (Ioo_mem_nhds hθ.1 hθ.2) fun t ht ↦ by
      dsimp only; rw [mul_comm, hd t ht]
  rw [hev.deriv_eq, deriv_const, mul_zero]

/-- Eq. (30): For `R ≠ 0` and `θ ∈ (0, π)`, `halfDipoleGreenS2 R` satisfies `∇² G_{1/2} = 0`
away from the poles and carries north-cap charge `+1/2` and south-cap charge `-1/2`. -/
theorem halfDipoleGreenS2_capFluxes {R θ : ℝ} (hR : R ≠ 0) (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereRadialLaplacian R 2 (halfDipoleGreenS2 R) θ = 0 ∧
      (1 / R ^ 2) *
        ∫ _φ in (0 : ℝ)..(2 * Real.pi), deriv (halfDipoleGreenS2 R) θ * Real.sin θ = 1 / 2 ∧
      -(1 / R ^ 2) *
        ∫ _φ in (0 : ℝ)..(2 * Real.pi), deriv (halfDipoleGreenS2 R) θ * Real.sin θ = -(1 / 2) := by
  obtain ⟨h1, h2, h3⟩ := capFluxes_const_mul_log_tan_half (c := R ^ 2 / (4 * Real.pi)) hR hθ
  have hfn : halfDipoleGreenS2 R = fun t ↦ (R ^ 2 / (4 * Real.pi)) * Real.log (Real.tan (t / 2)) :=
    rfl
  rw [hfn]
  exact ⟨h1, by rw [h2]; field_simp [hR, Real.pi_ne_zero]; ring,
    by rw [h3]; field_simp [hR, Real.pi_ne_zero]; ring⟩

/-! ### Logarithmic Decompositions and Unit-Strength Dipole Green Function -/

/-- Eq. (31): `ln(sin θ) = (1 / 2) (ln(1 - cos θ) + ln(1 + cos θ))` for `θ ∈ (0, π)`. -/
theorem log_sin_eq_half_log_add {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    Real.log (Real.sin θ) = (1 / 2) * (Real.log (1 - Real.cos θ) + Real.log (1 + Real.cos θ)) := by
  have hlog : Real.log (Real.sin θ ^ 2) =
      Real.log (1 - Real.cos θ) + Real.log (1 + Real.cos θ) := by
    rw [show Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) by
      nlinarith [Real.sin_sq_add_cos_sq θ],
      Real.log_mul (one_sub_cos_pos hθ).ne' (one_add_cos_pos hθ).ne']
  rw [Real.log_pow] at hlog; push_cast at hlog; linarith

/-- Eq. (32): `ln((1 - cos θ) / (1 + cos θ)) = 2 ln(tan(θ / 2))` for `θ ∈ (0, π)`. -/
theorem log_one_sub_cos_div_one_add_cos {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    Real.log ((1 - Real.cos θ) / (1 + Real.cos θ)) = 2 * Real.log (Real.tan (θ / 2)) := by
  have hcos_eq : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hquot : (1 - Real.cos θ) / (1 + Real.cos θ) = Real.tan (θ / 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow, hcos_eq]
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 1 - (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) = 2 * Real.sin (θ / 2) ^ 2 by
        linarith,
      show 1 + (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) = 2 * Real.cos (θ / 2) ^ 2 by
        linarith]
    field_simp [cos_half_ne_zero hθ]
  rw [hquot, Real.log_pow]; norm_num

/-- Eq. (33): Unit-strength antipodal dipole Green function on `S₂(R)`:
`G_{\mathrm{dipole}}(R, θ) = (R² / (2π)) ln(tan(θ / 2))`. -/
@[expose] def dipoleGreenS2 (R θ : ℝ) : ℝ :=
  (R ^ 2 / (2 * Real.pi)) * Real.log (Real.tan (θ / 2))

/-- Definitional unfolding of `dipoleGreenS2`. -/
theorem dipoleGreenS2_def (R θ : ℝ) :
    dipoleGreenS2 R θ = (R ^ 2 / (2 * Real.pi)) * Real.log (Real.tan (θ / 2)) := rfl

/-- Eq. (34): For `R ≠ 0` and `θ ∈ (0, π)`, `dipoleGreenS2 R` satisfies
`∇² G_{\mathrm{dipole}} = 0` away from the poles and carries north-cap charge `+1` and
south-cap charge `-1`. -/
theorem dipoleGreenS2_capFluxes {R θ : ℝ} (hR : R ≠ 0) (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereRadialLaplacian R 2 (dipoleGreenS2 R) θ = 0 ∧
      (1 / R ^ 2) *
        ∫ _φ in (0 : ℝ)..(2 * Real.pi), deriv (dipoleGreenS2 R) θ * Real.sin θ = 1 ∧
      -(1 / R ^ 2) *
        ∫ _φ in (0 : ℝ)..(2 * Real.pi), deriv (dipoleGreenS2 R) θ * Real.sin θ = -1 := by
  obtain ⟨h1, h2, h3⟩ := capFluxes_const_mul_log_tan_half (c := R ^ 2 / (2 * Real.pi)) hR hθ
  have hfn : dipoleGreenS2 R = fun t ↦ (R ^ 2 / (2 * Real.pi)) * Real.log (Real.tan (t / 2)) := rfl
  rw [hfn]
  exact ⟨h1, by rw [h2]; field_simp [hR, Real.pi_ne_zero],
    by rw [h3]; field_simp [hR, Real.pi_ne_zero]⟩

/-! ### Multi-Particle Charge Neutrality on S₂(R) -/

/-- Superposition of 2-sphere Laplacian Green functions for `n` point charges `q : Fin n → ℝ`
at positions `s : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R`. -/
@[expose] def multiPointGreenS2 {n : ℕ} (R : ℝ) (q : Fin n → ℝ)
    (s : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R)
    (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R) : ℝ :=
  ∑ i, q i * greenLaplaceS2 R r (s i)

/-- Definitional unfolding of `multiPointGreenS2`. -/
theorem multiPointGreenS2_def {n : ℕ} (R : ℝ) (q : Fin n → ℝ)
    (s : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R)
    (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R) :
    multiPointGreenS2 R q s r = ∑ i, q i * greenLaplaceS2 R r (s i) := rfl

/-- Total uniform compensating background density `-(1 / (4π)) ∑ i, q i` generated by a finite
system of point charges `q : Fin n → ℝ` on `S₂`. -/
@[expose] def multiPointBackgroundDensityS2 {n : ℕ} (q : Fin n → ℝ) : ℝ :=
  -(1 / (4 * Real.pi)) * ∑ i, q i

/-- Definitional unfolding of `multiPointBackgroundDensityS2`. -/
theorem multiPointBackgroundDensityS2_def {n : ℕ} (q : Fin n → ℝ) :
    multiPointBackgroundDensityS2 q = -(1 / (4 * Real.pi)) * ∑ i, q i := rfl

/-- Lines 533–536: The uniform background charge density `-(1 / (4π)) ∑ i, q i` of a finite
collection of point particles on `S₂` vanishes if and only if the total charge `∑ i, q i`
vanishes. -/
theorem multiPointBackgroundDensityS2_eq_zero_iff {n : ℕ} (q : Fin n → ℝ) :
    multiPointBackgroundDensityS2 q = 0 ↔ ∑ i, q i = 0 := by
  rw [multiPointBackgroundDensityS2_def, mul_eq_zero]
  exact or_iff_right (neg_ne_zero.mpr (by positivity))

/-! ### Two-Point Antipodal Dipole Green Functions on S₂(R) -/

private lemma norm_smul_sphere_inv {N : ℕ} {R : ℝ} (hR : 0 < R)
    (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
    ‖(R⁻¹) • (r : EuclideanSpace ℝ (Fin (N + 1)))‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    mem_sphere_zero_iff_norm.mp r.2, inv_mul_cancel₀ hR.ne']

private lemma unit_inner_lt_one_of_ne {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) : inner ℝ u v < 1 := by
  have hpos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  rw [norm_sub_sq_real, hu, hv] at hpos; linarith

private lemma unit_inner_gt_neg_one_of_ne {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ -v) : -1 < inner ℝ u v := by
  have h := unit_inner_lt_one_of_ne hu (by simpa using hv : ‖-v‖ = 1) hne
  rw [inner_neg_right] at h; linarith

private lemma inner_unit_sphere_mem_Ioo {N : ℕ} {R : ℝ} (hR : 0 < R)
    (x s : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R)
    (hxs : x ≠ s) (hxns : x ≠ -s) :
    inner ℝ ((R⁻¹) • (x : EuclideanSpace ℝ (Fin (N + 1))))
      ((R⁻¹) • (s : EuclideanSpace ℝ (Fin (N + 1)))) ∈ Ioo (-1 : ℝ) 1 := by
  refine ⟨unit_inner_gt_neg_one_of_ne (norm_smul_sphere_inv hR x) (norm_smul_sphere_inv hR s)
    (fun h ↦ hxns (Subtype.ext ?_)), unit_inner_lt_one_of_ne (norm_smul_sphere_inv hR x)
    (norm_smul_sphere_inv hR s) (fun h ↦ hxs (Subtype.ext ?_))⟩
  · simpa [smul_smul, mul_inv_cancel₀ hR.ne'] using
      congr_arg (fun v : EuclideanSpace ℝ (Fin (N + 1)) ↦ R • v) h
  · simpa [smul_smul, mul_inv_cancel₀ hR.ne'] using
      congr_arg (fun v : EuclideanSpace ℝ (Fin (N + 1)) ↦ R • v) h

/-- Eq. (29) two-point half-strength antipodal dipole Green function on `S₂(R)`:
`G_{1/2}(r⃗, s⃗) = (R² / (4π)) ln(tan(arccos(r̂ · ŝ) / 2))`. -/
@[expose] def halfDipoleGreenS2Point (R : ℝ)
    (r s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R) : ℝ :=
  halfDipoleGreenS2 R
    (Real.arccos (inner ℝ ((R⁻¹) • (r : EuclideanSpace ℝ (Fin 3)))
      ((R⁻¹) • (s : EuclideanSpace ℝ (Fin 3)))))

/-- Definitional unfolding of `halfDipoleGreenS2Point`. -/
theorem halfDipoleGreenS2Point_def (R : ℝ)
    (r s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R) :
    halfDipoleGreenS2Point R r s =
      halfDipoleGreenS2 R
        (Real.arccos (inner ℝ ((R⁻¹) • (r : EuclideanSpace ℝ (Fin 3)))
          ((R⁻¹) • (s : EuclideanSpace ℝ (Fin 3))))) := rfl

/-- Eq. (34) two-point unit-strength antipodal dipole Green function on `S₂(R)`:
`G_{\mathrm{dipole}}(r⃗, s⃗) = (R² / (2π)) ln(tan(arccos(r̂ · ŝ) / 2))`. -/
@[expose] def dipoleGreenS2Point (R : ℝ)
    (r s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R) : ℝ :=
  dipoleGreenS2 R
    (Real.arccos (inner ℝ ((R⁻¹) • (r : EuclideanSpace ℝ (Fin 3)))
      ((R⁻¹) • (s : EuclideanSpace ℝ (Fin 3)))))

/-- Definitional unfolding of `dipoleGreenS2Point`. -/
theorem dipoleGreenS2Point_def (R : ℝ)
    (r s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R) :
    dipoleGreenS2Point R r s =
      dipoleGreenS2 R
        (Real.arccos (inner ℝ ((R⁻¹) • (r : EuclideanSpace ℝ (Fin 3)))
          ((R⁻¹) • (s : EuclideanSpace ℝ (Fin 3))))) := rfl

/-- Eqs. (32)–(34) (lines 511–532): Away from `r = s` and `r = -s` (`0 < R`),
`G_{\mathrm{dipole}}(r⃗, s⃗) = G_{\mathrm{Laplace}}(r⃗, s⃗) - G_{\mathrm{Laplace}}(r⃗, -s⃗)`. -/
theorem dipoleGreenS2Point_eq_sub {R : ℝ} (hR : 0 < R)
    (r s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hrs : r ≠ s) (hrns : r ≠ -s) :
    dipoleGreenS2Point R r s = greenLaplaceS2 R r s - greenLaplaceS2 R r (-s) := by
  have hu := inner_unit_sphere_mem_Ioo hR r s hrs hrns
  set u : ℝ := inner ℝ ((R⁻¹) • (r : EuclideanSpace ℝ (Fin 3)))
    ((R⁻¹) • (s : EuclideanSpace ℝ (Fin 3)))
  set θ : ℝ := Real.arccos u
  have hθ : θ ∈ Ioo (0 : ℝ) Real.pi := ⟨Real.arccos_pos.mpr hu.2, Real.arccos_lt_pi.mpr hu.1⟩
  have hcos : Real.cos θ = u := Real.cos_arccos hu.1.le hu.2.le
  have hu_eq : inner ℝ ((R⁻¹) • (r : EuclideanSpace ℝ (Fin 3)))
      ((R⁻¹) • (s : EuclideanSpace ℝ (Fin 3))) = u := rfl
  have hneg : inner ℝ ((R⁻¹) • (r : EuclideanSpace ℝ (Fin 3)))
      ((R⁻¹) • ((-s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R) :
        EuclideanSpace ℝ (Fin 3))) = -Real.cos θ := by
    change inner ℝ ((R⁻¹) • (r : EuclideanSpace ℝ (Fin 3)))
      ((R⁻¹) • (-(s : EuclideanSpace ℝ (Fin 3)))) = -Real.cos θ
    rw [smul_neg, inner_neg_right, hcos]
  rw [dipoleGreenS2Point_def, dipoleGreenS2_def, greenLaplaceS2_def, greenLaplaceS2_def,
    hu_eq, hneg, ← hcos, Real.arccos_cos hθ.1.le hθ.2.le, sub_neg_eq_add, ← mul_sub,
    ← Real.log_div (one_sub_cos_pos hθ).ne' (one_add_cos_pos hθ).ne',
    log_one_sub_cos_div_one_add_cos hθ]
  ring

/-! ### 2-Sphere Laplace-Beltrami Operator and Multi-Point Neutrality -/

private lemma deriv_sum_const_mul {n : ℕ} (c : Fin n → ℝ) (f : Fin n → ℝ → ℝ) {x : ℝ}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    deriv (fun y ↦ ∑ i, c i * f i y) x = ∑ i, c i * deriv (f i) x := by
  have h : (fun y ↦ ∑ i, c i * f i y) = ∑ i : Fin n, fun y ↦ c i * f i y := by ext y; simp
  rw [h, deriv_sum fun i _ ↦ (hf i).const_mul (c i)]
  exact Finset.sum_congr rfl fun i _ ↦ deriv_const_mul (c i) (hf i)

/-- Full 2-sphere Laplace-Beltrami operator in spherical coordinates `(θ, φ)` on `S₂(R)`:
`Δ_{S₂} f(θ, φ) = R⁻² ((sin θ)⁻¹ ∂_θ (sin θ ∂_θ f(θ, φ)) + (sin θ)⁻² ∂_φ² f(θ, φ))`. -/
@[expose] def sphereLaplacianS2 (R : ℝ) (f : ℝ → ℝ → ℝ) (θ φ : ℝ) : ℝ :=
  R ^ (-2 : ℤ) *
    ((Real.sin θ)⁻¹ * deriv (fun t ↦ Real.sin t * deriv (fun s ↦ f s φ) t) θ +
      ((Real.sin θ) ^ 2)⁻¹ * deriv (fun p ↦ deriv (fun q ↦ f θ q) p) φ)

/-- Definitional unfolding of `sphereLaplacianS2`. -/
theorem sphereLaplacianS2_def (R : ℝ) (f : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    sphereLaplacianS2 R f θ φ =
      R ^ (-2 : ℤ) *
        ((Real.sin θ)⁻¹ * deriv (fun t ↦ Real.sin t * deriv (fun s ↦ f s φ) t) θ +
          ((Real.sin θ) ^ 2)⁻¹ * deriv (fun p ↦ deriv (fun q ↦ f θ q) p) φ) := rfl

private lemma sphereLaplacianS2_sum {n : ℕ} (R : ℝ) (c : Fin n → ℝ)
    (F : Fin n → ℝ → ℝ → ℝ) {θ φ : ℝ}
    (h1 : ∀ i, ∀ᶠ t in 𝓝 θ, DifferentiableAt ℝ (fun s ↦ F i s φ) t)
    (h2 : ∀ i, DifferentiableAt ℝ (fun t ↦ Real.sin t * deriv (fun s ↦ F i s φ) t) θ)
    (h3 : ∀ i, ∀ᶠ p in 𝓝 φ, DifferentiableAt ℝ (fun q ↦ F i θ q) p)
    (h4 : ∀ i, DifferentiableAt ℝ (fun p ↦ deriv (fun q ↦ F i θ q) p) φ) :
    sphereLaplacianS2 R (fun t p ↦ ∑ i, c i * F i t p) θ φ =
      ∑ i, c i * sphereLaplacianS2 R (F i) θ φ := by
  have hev_t : (fun t ↦ Real.sin t * deriv (fun s ↦ ∑ i, c i * F i s φ) t) =ᶠ[𝓝 θ]
      fun t ↦ ∑ i, c i * (Real.sin t * deriv (fun s ↦ F i s φ) t) :=
    (Filter.eventually_all.mpr h1).mono fun t ht ↦ by
      dsimp only; rw [deriv_sum_const_mul c (fun i s ↦ F i s φ) ht, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdt : deriv (fun t ↦ Real.sin t * deriv (fun s ↦ ∑ i, c i * F i s φ) t) θ =
      ∑ i, c i * deriv (fun t ↦ Real.sin t * deriv (fun s ↦ F i s φ) t) θ := by
    rw [hev_t.deriv_eq]
    exact deriv_sum_const_mul c (fun i t ↦ Real.sin t * deriv (fun s ↦ F i s φ) t) h2
  have hev_p : (fun p ↦ deriv (fun q ↦ ∑ i, c i * F i θ q) p) =ᶠ[𝓝 φ]
      fun p ↦ ∑ i, c i * deriv (fun q ↦ F i θ q) p :=
    (Filter.eventually_all.mpr h3).mono fun p hp ↦ deriv_sum_const_mul c (fun i q ↦ F i θ q) hp
  have hdp : deriv (fun p ↦ deriv (fun q ↦ ∑ i, c i * F i θ q) p) φ =
      ∑ i, c i * deriv (fun p ↦ deriv (fun q ↦ F i θ q) p) φ := by
    rw [hev_p.deriv_eq]; exact deriv_sum_const_mul c (fun i p ↦ deriv (fun q ↦ F i θ q) p) h4
  have hterm : ∀ i, c i * sphereLaplacianS2 R (F i) θ φ =
      R ^ (-2 : ℤ) *
        ((Real.sin θ)⁻¹ * (c i * deriv (fun t ↦ Real.sin t * deriv (fun s ↦ F i s φ) t) θ) +
          ((Real.sin θ) ^ 2)⁻¹ * (c i * deriv (fun p ↦ deriv (fun q ↦ F i θ q) p) φ)) :=
    fun i ↦ by rw [sphereLaplacianS2_def]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sphereLaplacianS2_def, hdt, hdp]

private lemma hasDerivAt_log_one_sub {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hx : 0 < 1 - f x) :
    HasDerivAt (fun s ↦ Real.log (1 - f s)) (-f' / (1 - f x)) x :=
  ((hf.const_sub 1).log hx.ne').congr_deriv (by ring)

private lemma sphereLaplacianS2_log_one_sub_inner (R : ℝ)
    (w : EuclideanSpace ℝ (Fin 3)) (hw : ‖w‖ = 1)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) (φ : ℝ)
    (h1mu : 0 < 1 - inner ℝ (unitVecS2 θ φ) w) :
    (∀ᶠ t in 𝓝 θ,
      DifferentiableAt ℝ (fun s ↦ Real.log (1 - inner ℝ (unitVecS2 s φ) w)) t) ∧
    DifferentiableAt ℝ
      (fun t ↦ Real.sin t * deriv (fun s ↦ Real.log (1 - inner ℝ (unitVecS2 s φ) w)) t) θ ∧
    (∀ᶠ p in 𝓝 φ,
      DifferentiableAt ℝ (fun q ↦ Real.log (1 - inner ℝ (unitVecS2 θ q) w)) p) ∧
    DifferentiableAt ℝ
      (fun p ↦ deriv (fun q ↦ Real.log (1 - inner ℝ (unitVecS2 θ q) w)) p) φ ∧
    sphereLaplacianS2 R (fun t p ↦ Real.log (1 - inner ℝ (unitVecS2 t p) w)) θ φ =
      -(R ^ (-2 : ℤ)) := by
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq w
    rw [hw, one_pow, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h.symm
  let A (p : ℝ) := w 0 * Real.cos p + w 1 * Real.sin p
  let B (p : ℝ) := -w 0 * Real.sin p + w 1 * Real.cos p
  let u (t p : ℝ) := w 2 * Real.cos t + A p * Real.sin t
  let ut (t p : ℝ) := -w 2 * Real.sin t + A p * Real.cos t
  have hu_eq : ∀ t p : ℝ, inner ℝ (unitVecS2 t p) w = u t p := fun t p ↦ by
    rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, unitVecS2_def, u, A]; ring
  have h1mu' : 0 < 1 - u θ φ := by rwa [← hu_eq θ φ]
  have hu_dt : ∀ t : ℝ, HasDerivAt (fun s ↦ u s φ) (ut t φ) t :=
    fun t ↦ hasDerivAt_trig (w 2) (A φ) t
  have hut_dt : HasDerivAt (fun s ↦ ut s φ) (-u θ φ) θ := by
    convert hasDerivAt_trig (A φ) (-w 2) θ using 1
    · ext s; dsimp only [ut]; ring
    · dsimp only [u]; ring
  have ht_nhds : ∀ᶠ t in 𝓝 θ, 0 < 1 - u t φ :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds h1mu'
  have hd_t : ∀ t : ℝ, 0 < 1 - u t φ → HasDerivAt
      (fun s ↦ Real.log (1 - inner ℝ (unitVecS2 s φ) w)) (-(ut t φ) / (1 - u t φ)) t :=
    fun t ht ↦ by simp_rw [hu_eq]; exact hasDerivAt_log_one_sub (hu_dt t) ht
  have hd_sin_dt : HasDerivAt
      (fun t ↦ Real.sin t * deriv (fun s ↦ Real.log (1 - inner ℝ (unitVecS2 s φ) w)) t)
      ((-(Real.cos θ * ut θ φ + Real.sin θ * (-u θ φ)) * (1 - u θ φ) -
        -(Real.sin θ * ut θ φ) * -ut θ φ) / (1 - u θ φ) ^ 2) θ :=
    (((Real.hasDerivAt_sin θ).mul hut_dt).neg.div
      ((hu_dt θ).const_sub 1) h1mu'.ne').congr_of_eventuallyEq
      (ht_nhds.mono fun t ht ↦ by
        simp only [Pi.div_apply, Pi.neg_apply, Pi.mul_apply, (hd_t t ht).deriv]; ring)
  have hp_nhds : ∀ᶠ p in 𝓝 φ, 0 < 1 - u θ p :=
    (isOpen_lt continuous_const (by fun_prop)).mem_nhds h1mu'
  have hu_dp : ∀ p : ℝ, HasDerivAt (fun q ↦ u θ q) (Real.sin θ * B p) p := fun p ↦ by
    convert ((hasDerivAt_trig (w 0) (w 1) p).const_mul (Real.sin θ)).const_add
      (w 2 * Real.cos θ) using 1
    ext q; dsimp only [u, A]; ring
  have hd_p : ∀ p : ℝ, 0 < 1 - u θ p → HasDerivAt
      (fun q ↦ Real.log (1 - inner ℝ (unitVecS2 θ q) w)) (-(Real.sin θ * B p) / (1 - u θ p)) p :=
    fun p hp ↦ by simp_rw [hu_eq]; exact hasDerivAt_log_one_sub (hu_dp p) hp
  have hB_dp : HasDerivAt B (-A φ) φ := by
    convert hasDerivAt_trig (w 1) (-w 0) φ using 1
    · ext p; dsimp only [B]; ring
    · dsimp only [A]; ring
  have hd_dp : HasDerivAt
      (fun p ↦ deriv (fun q ↦ Real.log (1 - inner ℝ (unitVecS2 θ q) w)) p)
      ((-(Real.sin θ * -A φ) * (1 - u θ φ) -
        -(Real.sin θ * B φ) * -(Real.sin θ * B φ)) / (1 - u θ φ) ^ 2) φ :=
    (((hB_dp.const_mul (Real.sin θ)).neg).div
      ((hu_dp φ).const_sub 1) h1mu'.ne').congr_of_eventuallyEq
      (hp_nhds.mono fun p hp ↦ by simp only [Pi.div_apply, Pi.neg_apply, (hd_p p hp).deriv])
  refine ⟨ht_nhds.mono fun t ht ↦ (hd_t t ht).differentiableAt, hd_sin_dt.differentiableAt,
    hp_nhds.mono fun p hp ↦ (hd_p p hp).differentiableAt, hd_dp.differentiableAt, ?_⟩
  rw [sphereLaplacianS2_def, hd_sin_dt.deriv, hd_dp.deriv, ← mul_neg_one (R ^ (-2 : ℤ))]
  congr 1
  have h1 : A φ ^ 2 + B φ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    dsimp only [A, B]; linear_combination (w 0 ^ 2 + w 1 ^ 2) * Real.sin_sq_add_cos_sq φ
  have h3 : ut θ φ ^ 2 + B φ ^ 2 = 1 - u θ φ ^ 2 := by
    have h2 : u θ φ ^ 2 + ut θ φ ^ 2 = A φ ^ 2 + w 2 ^ 2 := by
      dsimp only [u, ut]; linear_combination (A φ ^ 2 + w 2 ^ 2) * Real.sin_sq_add_cos_sq θ
    linarith
  have h4 : Real.cos θ * ut θ φ - A φ = -Real.sin θ * u θ φ := by
    dsimp only [u, ut]; linear_combination A φ * Real.sin_sq_add_cos_sq θ
  generalize u θ φ = u₀, ut θ φ = ut₀, A φ = A₀, B φ = B₀ at h1mu' h3 h4 ⊢
  field_simp [(Real.sin_pos_of_mem_Ioo hθ).ne', h1mu'.ne']
  rw [show Real.cos θ * ut₀ = A₀ - Real.sin θ * u₀ from by linarith,
    show -((A₀ - Real.sin θ * u₀ + -(Real.sin θ * u₀)) * (1 - u₀)) - Real.sin θ * ut₀ ^ 2 +
      ((1 - u₀) * A₀ - Real.sin θ * B₀ ^ 2) =
      2 * Real.sin θ * u₀ * (1 - u₀) - Real.sin θ * (ut₀ ^ 2 + B₀ ^ 2) from by ring, h3]
  ring

private lemma inner_unitVecS2_lt_one {R : ℝ} (hR : 0 < R)
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R) (θ φ : ℝ)
    (hne : sphereVecS2 R θ φ ≠ (s : EuclideanSpace ℝ (Fin 3))) :
    inner ℝ (unitVecS2 θ φ) ((R⁻¹) • (s : EuclideanSpace ℝ (Fin 3))) < 1 := by
  refine unit_inner_lt_one_of_ne (norm_unitVecS2 θ φ) (norm_smul_sphere_inv hR s) (fun h ↦ hne ?_)
  simpa [sphereVecS2_def, smul_smul, mul_inv_cancel₀ hR.ne'] using
    congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ R • v) h

private lemma greenLaplaceS2_sphereVecS2_eq {R : ℝ} (hR : 0 < R)
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R) (t p : ℝ) :
    greenLaplaceS2 R
        ⟨sphereVecS2 R t p, by rw [mem_sphere_zero_iff_norm]; exact norm_sphereVecS2 hR.le t p⟩
        s =
      (R ^ 2 / (4 * Real.pi)) *
        Real.log (1 - inner ℝ (unitVecS2 t p) ((R⁻¹) • (s : EuclideanSpace ℝ (Fin 3)))) := by
  rw [greenLaplaceS2_def]
  have hunit : (R⁻¹) •
      ((⟨sphereVecS2 R t p, by rw [mem_sphere_zero_iff_norm]; exact norm_sphereVecS2 hR.le t p⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R) : EuclideanSpace ℝ (Fin 3)) =
      unitVecS2 t p :=
    (smul_smul R⁻¹ R (unitVecS2 t p)).trans (by rw [inv_mul_cancel₀ hR.ne', one_smul])
  rw [hunit]

/-- Away from all point sources `s i` (`0 < R`, `θ ∈ (0, π)`), the 2-sphere Laplace-Beltrami
operator applied to `multiPointGreenS2 R q s` equals `-(1 / (4π)) ∑ i, q i`. -/
theorem sphereLaplacianS2_multiPointGreenS2 {n : ℕ} {R : ℝ} (hR : 0 < R)
    (q : Fin n → ℝ) (s : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) (φ : ℝ)
    (hne : ∀ i, sphereVecS2 R θ φ ≠ (s i : EuclideanSpace ℝ (Fin 3))) :
    sphereLaplacianS2 R
        (fun t p ↦ multiPointGreenS2 R q s
          ⟨sphereVecS2 R t p,
            by rw [mem_sphere_zero_iff_norm]; exact norm_sphereVecS2 hR.le t p⟩)
        θ φ =
      -(1 / (4 * Real.pi)) * ∑ i, q i := by
  let F (i : Fin n) (t p : ℝ) : ℝ :=
    Real.log (1 - inner ℝ (unitVecS2 t p) ((R⁻¹) • (s i : EuclideanSpace ℝ (Fin 3))))
  have hF := fun i : Fin n ↦
    sphereLaplacianS2_log_one_sub_inner R ((R⁻¹) • (s i : EuclideanSpace ℝ (Fin 3)))
      (norm_smul_sphere_inv hR (s i)) hθ φ
      (sub_pos.mpr (inner_unitVecS2_lt_one hR (s i) θ φ (hne i)))
  have hcongr : (fun t p ↦ multiPointGreenS2 R q s
      ⟨sphereVecS2 R t p, by rw [mem_sphere_zero_iff_norm]; exact norm_sphereVecS2 hR.le t p⟩) =
      fun t p ↦ ∑ i, (q i * (R ^ 2 / (4 * Real.pi))) * F i t p := by
    ext t p; simp only [multiPointGreenS2_def, greenLaplaceS2_sphereVecS2_eq hR]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [F]; ring
  rw [hcongr, sphereLaplacianS2_sum R (fun i ↦ q i * (R ^ 2 / (4 * Real.pi))) F
    (fun i ↦ (hF i).1) (fun i ↦ (hF i).2.1) (fun i ↦ (hF i).2.2.1) (fun i ↦ (hF i).2.2.2.1)]
  have hR2 : (R ^ 2 / (4 * Real.pi)) * -(R ^ (-2 : ℤ)) = -(1 / (4 * Real.pi)) := by
    rw [← zpow_natCast]; field_simp [hR.ne', Real.pi_ne_zero]; rw [zpow_natCast]
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [(hF i).2.2.2.2, mul_assoc, hR2, mul_comm],
    ← Finset.mul_sum]

/-- Away from the source `s` (`0 < R`, `θ ∈ (0, π)`), the 2-sphere Laplace-Beltrami operator
applied to `greenLaplaceS2 R · s` equals the constant background density `-1 / (4π)`. -/
theorem sphereLaplacianS2_greenLaplaceS2 {R : ℝ} (hR : 0 < R)
    (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) (φ : ℝ)
    (hne : sphereVecS2 R θ φ ≠ (s : EuclideanSpace ℝ (Fin 3))) :
    sphereLaplacianS2 R
        (fun t p ↦ greenLaplaceS2 R
          ⟨sphereVecS2 R t p,
            by rw [mem_sphere_zero_iff_norm]; exact norm_sphereVecS2 hR.le t p⟩
          s)
        θ φ =
      -(1 / (4 * Real.pi)) := by
  simpa [multiPointGreenS2_def] using
    sphereLaplacianS2_multiPointGreenS2 hR (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ s) hθ φ
      (fun _ ↦ hne)

/-- Lines 533–536: The 2-sphere Laplace-Beltrami background density of `multiPointGreenS2 R q s`
vanishes away from the sources if and only if the total charge `∑ i, q i` vanishes. -/
theorem sphereLaplacianS2_multiPointGreenS2_eq_zero_iff {n : ℕ} {R : ℝ} (hR : 0 < R)
    (q : Fin n → ℝ) (s : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) (φ : ℝ)
    (hne : ∀ i, sphereVecS2 R θ φ ≠ (s i : EuclideanSpace ℝ (Fin 3))) :
    sphereLaplacianS2 R
        (fun t p ↦ multiPointGreenS2 R q s
          ⟨sphereVecS2 R t p,
            by rw [mem_sphere_zero_iff_norm]; exact norm_sphereVecS2 hR.le t p⟩)
        θ φ = 0 ↔
      ∑ i, q i = 0 := by
  rw [sphereLaplacianS2_multiPointGreenS2 hR q s hθ φ hne, mul_eq_zero]
  exact or_iff_right (neg_ne_zero.mpr (by positivity))

/-! ### General N-Sphere Spherical Laplacian and Multi-Point Neutrality -/

/-- Superposition of `N`-sphere Laplacian Green functions for `n` point charges `q : Fin n → ℝ`
at positions `s : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R`. -/
@[expose] def nsphereMultiPointGreen {n : ℕ} (R : ℝ) (N : ℕ) (q : Fin n → ℝ)
    (s : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R)
    (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) : ℝ :=
  ∑ i, q i * nsphereGreen R N r (s i)

/-- Definitional unfolding of `nsphereMultiPointGreen`. -/
theorem nsphereMultiPointGreen_def {n : ℕ} (R : ℝ) (N : ℕ) (q : Fin n → ℝ)
    (s : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R)
    (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R) :
    nsphereMultiPointGreen R N q s r = ∑ i, q i * nsphereGreen R N r (s i) := rfl

/-- Unit-sphere Green kernel `nsphereGreenRadial (arccos ⟨y, w⟩) N` on `ℝ^{N+1}`. -/
@[expose] def nsphereGreenUnit (N : ℕ) (y w : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  nsphereGreenRadial (Real.arccos (inner ℝ y w)) N

/-- Definitional unfolding of `nsphereGreenUnit`. -/
theorem nsphereGreenUnit_def (N : ℕ) (y w : EuclideanSpace ℝ (Fin (N + 1))) :
    nsphereGreenUnit N y w = nsphereGreenRadial (Real.arccos (inner ℝ y w)) N := rfl

/-- Ambient 0-homogeneous spherical Laplace-Beltrami operator on `S_N(R)`:
`Δ_{S_N} f(x) = R⁻² ∑_{k=0}^N (d²/dt²)|_{t=0} f((x + t e_k) / ‖x + t e_k‖)`. -/
@[expose] def nsphereLaplacian (R : ℝ) (N : ℕ)
    (f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  R ^ (-2 : ℤ) * ∑ k : Fin (N + 1),
    deriv (deriv (fun t : ℝ ↦
      f ((‖x + t • EuclideanSpace.single k (1 : ℝ)‖)⁻¹ •
        (x + t • EuclideanSpace.single k (1 : ℝ))))) 0

/-- Definitional unfolding of `nsphereLaplacian`. -/
theorem nsphereLaplacian_def (R : ℝ) (N : ℕ)
    (f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    nsphereLaplacian R N f x =
      R ^ (-2 : ℤ) * ∑ k : Fin (N + 1),
        deriv (deriv (fun t : ℝ ↦
          f ((‖x + t • EuclideanSpace.single k (1 : ℝ)‖)⁻¹ •
            (x + t • EuclideanSpace.single k (1 : ℝ))))) 0 := rfl

private lemma nsphereLaplacian_sum {n N : ℕ} (R : ℝ) (c : Fin n → ℝ)
    (F : Fin n → EuclideanSpace ℝ (Fin (N + 1)) → ℝ)
    {x : EuclideanSpace ℝ (Fin (N + 1))}
    (h1 : ∀ i (k : Fin (N + 1)), ∀ᶠ t in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (fun s : ℝ ↦ F i ((‖x + s • EuclideanSpace.single k (1 : ℝ)‖)⁻¹ •
        (x + s • EuclideanSpace.single k (1 : ℝ)))) t)
    (h2 : ∀ i (k : Fin (N + 1)),
      DifferentiableAt ℝ (fun t : ℝ ↦ deriv (fun s : ℝ ↦
        F i ((‖x + s • EuclideanSpace.single k (1 : ℝ)‖)⁻¹ •
          (x + s • EuclideanSpace.single k (1 : ℝ)))) t) 0) :
    nsphereLaplacian R N (fun y ↦ ∑ i, c i * F i y) x =
      ∑ i, c i * nsphereLaplacian R N (F i) x := by
  have hcoord : ∀ k : Fin (N + 1),
      deriv (deriv (fun t : ℝ ↦ ∑ i, c i * F i ((‖x + t • EuclideanSpace.single k (1 : ℝ)‖)⁻¹ •
        (x + t • EuclideanSpace.single k (1 : ℝ))))) 0 =
        ∑ i, c i * deriv (deriv (fun t : ℝ ↦
          F i ((‖x + t • EuclideanSpace.single k (1 : ℝ)‖)⁻¹ •
            (x + t • EuclideanSpace.single k (1 : ℝ))))) 0 := fun k ↦ by
    let v : ℝ → EuclideanSpace ℝ (Fin (N + 1)) := fun s ↦
      (‖x + s • EuclideanSpace.single k (1 : ℝ)‖)⁻¹ • (x + s • EuclideanSpace.single k (1 : ℝ))
    have hev : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ ∑ i, c i * F i (v s)) t) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ ∑ i, c i * deriv (fun s : ℝ ↦ F i (v s)) t :=
      (Filter.eventually_all.mpr fun i ↦ h1 i k).mono fun t ht ↦
        deriv_sum_const_mul c (fun i s ↦ F i (v s)) ht
    rw [hev.deriv_eq]
    exact deriv_sum_const_mul c (fun i t ↦ deriv (fun s : ℝ ↦ F i (v s)) t) (fun i ↦ h2 i k)
  simp_rw [nsphereLaplacian_def, hcoord, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma nsphereLaplacian_comp_inner_coord {N : ℕ}
    (x w : EuclideanSpace ℝ (Fin (N + 1))) (hx : ‖x‖ = 1)
    (hu₀ : inner ℝ x w ∈ Ioo (-1 : ℝ) 1)
    {g g' : ℝ → ℝ} {g''₀ : ℝ}
    (hg1 : ∀ u ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (g' u) u)
    (hg2 : HasDerivAt g' g''₀ (inner ℝ x w)) (k : Fin (N + 1)) :
    (∀ᶠ t in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (fun s : ℝ ↦ g (inner ℝ ((‖x + s • EuclideanSpace.single k (1 : ℝ)‖)⁻¹ •
        (x + s • EuclideanSpace.single k (1 : ℝ))) w)) t) ∧
    DifferentiableAt ℝ (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      g (inner ℝ ((‖x + s • EuclideanSpace.single k (1 : ℝ)‖)⁻¹ •
        (x + s • EuclideanSpace.single k (1 : ℝ))) w)) t) 0 ∧
    deriv (deriv (fun s : ℝ ↦ g (inner ℝ ((‖x + s • EuclideanSpace.single k (1 : ℝ)‖)⁻¹ •
      (x + s • EuclideanSpace.single k (1 : ℝ))) w))) 0 =
      g''₀ * (w k - x k * inner ℝ x w) ^ 2 +
        g' (inner ℝ x w) * (-2 * x k * w k - inner ℝ x w + 3 * x k ^ 2 * inner ℝ x w) := by
  set u₀ : ℝ := inner ℝ x w; set a : ℝ := x k; set b : ℝ := w k
  let q (t : ℝ) : ℝ := 1 + 2 * a * t + t ^ 2
  let uk (t : ℝ) : ℝ := (u₀ + b * t) / Real.sqrt (q t)
  have hnorm : ∀ t : ℝ, ‖x + t • EuclideanSpace.single k (1 : ℝ)‖ = Real.sqrt (q t) := fun t ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, hx, one_pow, inner_smul_right,
      norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (N + 1))).norm_eq_one k,
      Real.norm_eq_abs, mul_one,
      show inner ℝ x (EuclideanSpace.single k (1 : ℝ)) = a from by
        simpa [a] using EuclideanSpace.inner_single_right k 1 x, sq_abs]
    dsimp only [q]; ring_nf
  have huk_eq : ∀ t : ℝ, inner ℝ ((‖x + t • EuclideanSpace.single k (1 : ℝ)‖)⁻¹ •
      (x + t • EuclideanSpace.single k (1 : ℝ))) w = uk t := fun t ↦ by
    rw [inner_smul_left, conj_trivial, inner_add_left, inner_smul_left, conj_trivial, hnorm t,
      show inner ℝ (EuclideanSpace.single k (1 : ℝ)) w = b from by
        simpa [b] using EuclideanSpace.inner_single_left k 1 w]
    dsimp only [uk, u₀]; ring
  have ha_sq : a ^ 2 ≤ 1 := by
    have hle := Finset.single_le_sum (fun (j : Fin (N + 1)) _ ↦ sq_nonneg ‖x j‖)
      (Finset.mem_univ k)
    have hnsq := EuclideanSpace.norm_sq_eq x
    rw [hx, one_pow] at hnsq; simpa [a, Real.norm_eq_abs, sq_abs] using hle.trans hnsq.symm.le
  have hq_pos : ∀ t ∈ Metric.ball (0 : ℝ) 1, 0 < q t := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
    have h1at : 0 < 1 + a * t := by
      rcases eq_or_lt_of_le (by nlinarith : -1 ≤ a) with h | _
      · rw [← h]; linarith
      · nlinarith [mul_pos (by linarith : 0 < 1 + a) (by linarith : 0 < 1 + t)]
    rw [show q t = (1 + a * t) ^ 2 + (1 - a ^ 2) * t ^ 2 from by dsimp only [q]; ring]; positivity
  have hq0 : q 0 = 1 := by simp [q]
  have huk0 : uk 0 = u₀ := by simp [uk, hq0]
  have huk_cont : ContinuousAt uk 0 :=
    ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).div
      (Continuous.continuousAt (by fun_prop : Continuous fun t ↦ Real.sqrt (q t)))
      (by rw [hq0, Real.sqrt_one]; exact one_ne_zero))
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Metric.ball (0 : ℝ) 1 ∧ uk t ∈ Ioo (-1 : ℝ) 1 :=
    Filter.Eventually.and (Metric.ball_mem_nhds 0 zero_lt_one)
      (huk_cont.eventually_mem (isOpen_Ioo.mem_nhds (by rw [huk0]; exact hu₀)))
  let uk' (t : ℝ) : ℝ := ((b - a * u₀) + (a * b - u₀) * t) / (q t * Real.sqrt (q t))
  have hq_d : ∀ t : ℝ, HasDerivAt q (2 * a + 2 * t) t := fun t ↦ by
    convert hasDerivAt_quad 1 (2 * a) 1 t using 1
    · ext s; dsimp only [q]; ring
    · ring
  have huk_d : ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt uk (uk' t) t := fun t ht ↦ by
    have hpos := hq_pos t ht; have hsq_pos := Real.sqrt_pos.mpr hpos
    refine ((hasDerivAt_linear u₀ b t).div ((hq_d t).sqrt hpos.ne') hsq_pos.ne').congr_deriv ?_
    dsimp only [uk']; field_simp [hpos.ne', hsq_pos.ne']; rw [Real.sq_sqrt hpos.le]; ring
  have huk''_d : HasDerivAt uk' (-2 * a * b - u₀ + 3 * a ^ 2 * u₀) 0 := by
    have hden_d : HasDerivAt (fun s ↦ q s * Real.sqrt (q s)) (3 * a) 0 := by
      convert (hq_d 0).mul ((hq_d 0).sqrt (by rw [hq0]; exact one_ne_zero)) using 1
      rw [hq0, Real.sqrt_one]; ring
    refine ((hasDerivAt_linear (b - a * u₀) (a * b - u₀) 0).div hden_d
      (by rw [hq0, Real.sqrt_one, mul_one]; exact one_ne_zero)).congr_deriv ?_
    rw [hq0, Real.sqrt_one]; ring
  have hd_comp : ∀ t, t ∈ Metric.ball (0 : ℝ) 1 ∧ uk t ∈ Ioo (-1 : ℝ) 1 →
      HasDerivAt (fun s ↦ g (uk s)) (g' (uk t) * uk' t) t :=
    fun t ht ↦ (hg1 (uk t) ht.2).comp t (huk_d t ht.1)
  have hprod_d : HasDerivAt (fun t ↦ deriv (fun s ↦ g (uk s)) t)
      (g''₀ * uk' 0 * uk' 0 + g' (uk 0) * (-2 * a * b - u₀ + 3 * a ^ 2 * u₀)) 0 :=
    (((by rwa [huk0] : HasDerivAt g' g''₀ (uk 0)).comp 0
      (huk_d 0 (Metric.mem_ball_self zero_lt_one))).mul huk''_d).congr_of_eventuallyEq
      (hnhds.mono fun t ht ↦ (hd_comp t ht).deriv)
  simp_rw [huk_eq]
  refine ⟨hnhds.mono fun t ht ↦ (hd_comp t ht).differentiableAt, hprod_d.differentiableAt, ?_⟩
  rw [hprod_d.deriv, huk0,
    show uk' 0 = b - a * u₀ from by dsimp only [uk']; rw [hq0, Real.sqrt_one]; ring]
  ring

private lemma nsphereLaplacian_comp_inner {N : ℕ} (R : ℝ)
    (x w : EuclideanSpace ℝ (Fin (N + 1))) (hx : ‖x‖ = 1) (hw : ‖w‖ = 1)
    (hu₀ : inner ℝ x w ∈ Ioo (-1 : ℝ) 1)
    {g g' : ℝ → ℝ} {g''₀ : ℝ}
    (hg1 : ∀ u ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (g' u) u)
    (hg2 : HasDerivAt g' g''₀ (inner ℝ x w)) :
    (∀ k : Fin (N + 1), ∀ᶠ t in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (fun s : ℝ ↦ g (inner ℝ ((‖x + s • EuclideanSpace.single k (1 : ℝ)‖)⁻¹ •
        (x + s • EuclideanSpace.single k (1 : ℝ))) w)) t) ∧
    (∀ k : Fin (N + 1), DifferentiableAt ℝ (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      g (inner ℝ ((‖x + s • EuclideanSpace.single k (1 : ℝ)‖)⁻¹ •
        (x + s • EuclideanSpace.single k (1 : ℝ))) w)) t) 0) ∧
    nsphereLaplacian R N (fun y ↦ g (inner ℝ y w)) x =
      R ^ (-2 : ℤ) * ((1 - (inner ℝ x w) ^ 2) * g''₀ -
        (N : ℝ) * (inner ℝ x w) * g' (inner ℝ x w)) := by
  have hcoord := fun k : Fin (N + 1) ↦ nsphereLaplacian_comp_inner_coord x w hx hu₀ hg1 hg2 k
  refine ⟨fun k ↦ (hcoord k).1, fun k ↦ (hcoord k).2.1, ?_⟩
  rw [nsphereLaplacian_def]; set u₀ : ℝ := inner ℝ x w
  have hsq : ∀ v : EuclideanSpace ℝ (Fin (N + 1)), ‖v‖ = 1 → (∑ k, v k ^ 2) = 1 := fun v hv ↦ by
    have h := EuclideanSpace.norm_sq_eq v; rw [hv, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hxw : (∑ k : Fin (N + 1), x k * w k) = u₀ := by
    have h := PiLp.inner_apply (𝕜 := ℝ) x w
    simp only [RCLike.inner_apply, conj_trivial] at h; simpa [u₀, mul_comm] using h.symm
  have hquad : (∑ k : Fin (N + 1), (w k - x k * u₀) ^ 2) = 1 - u₀ ^ 2 := by
    simp_rw [show ∀ k, (w k - x k * u₀) ^ 2 = w k ^ 2 - 2 * u₀ * (x k * w k) + u₀ ^ 2 * x k ^ 2
      from fun k ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsq w hw, hxw, hsq x hx]; ring
  have hlin : (∑ k : Fin (N + 1), (-2 * x k * w k - u₀ + 3 * x k ^ 2 * u₀)) = -(N : ℝ) * u₀ := by
    simp_rw [show ∀ k, -2 * x k * w k - u₀ + 3 * x k ^ 2 * u₀ =
      -2 * (x k * w k) - u₀ * (1 : ℝ) + 3 * u₀ * x k ^ 2 from fun k ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hxw, hsq x hx]; simp [Nat.cast_add]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ (hcoord k).2.2]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hquad, hlin]; ring

private lemma nsphereLaplacian_nsphereGreenUnit (R : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (x w : EuclideanSpace ℝ (Fin (N + 1))) (hx : ‖x‖ = 1) (hw : ‖w‖ = 1)
    (hu₀ : inner ℝ x w ∈ Ioo (-1 : ℝ) 1) :
    (∀ k : Fin (N + 1), ∀ᶠ t in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (fun s : ℝ ↦ nsphereGreenUnit N
        ((‖x + s • EuclideanSpace.single k (1 : ℝ)‖)⁻¹ •
          (x + s • EuclideanSpace.single k (1 : ℝ))) w) t) ∧
    (∀ k : Fin (N + 1), DifferentiableAt ℝ (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      nsphereGreenUnit N ((‖x + s • EuclideanSpace.single k (1 : ℝ)‖)⁻¹ •
        (x + s • EuclideanSpace.single k (1 : ℝ))) w) t) 0) ∧
    nsphereLaplacian R N (fun y ↦ nsphereGreenUnit N y w) x =
      -(R ^ (-2 : ℤ) / Metric.unitSphereArea (N + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  set A₀ : ℝ := Metric.unitSphereArea (m + 1); set A₁ : ℝ := Metric.unitSphereArea (m + 2)
  let s (u : ℝ) : ℝ := Real.sqrt (1 - u ^ 2)
  let H (u : ℝ) : ℝ := (2 * A₀)⁻¹ - A₁⁻¹ * sinPowIntegral (Real.arccos u) (m + 1)
  let g' (u : ℝ) : ℝ := -H u * ((s u)⁻¹) ^ (m + 1)
  have hg1 : ∀ u ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun v ↦ nsphereGreenRadial (Real.arccos v) (m + 1)) (g' u) u := fun u hu ↦ by
    refine ((hasDerivAt_nsphereGreenRadial ⟨Real.arccos_pos.mpr hu.2, Real.arccos_lt_pi.mpr hu.1⟩
      (m + 1)).comp u (Real.hasDerivAt_arccos hu.1.ne' hu.2.ne)).congr_deriv ?_
    rw [nsphereRepulsiveForce_def, Real.sin_arccos u]
    dsimp only [g', H, s]; simp only [Nat.add_sub_cancel, inv_pow]; ring
  set u₀ : ℝ := inner ℝ x w; have h1mu0 : 0 < 1 - u₀ ^ 2 := by nlinarith [hu₀.1, hu₀.2]
  set s₀ : ℝ := Real.sqrt (1 - u₀ ^ 2); have hs0_pos : 0 < s₀ := Real.sqrt_pos.mpr h1mu0
  have hs_d : HasDerivAt s (-u₀ / s₀) u₀ := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * u₀) u₀ := by
      convert hasDerivAt_quad 1 0 (-1) u₀ using 1
      · ext u; ring
      · ring
    refine (h1.sqrt h1mu0.ne').congr_deriv ?_; field_simp [hs0_pos.ne']; rfl
  have hH_d : HasDerivAt H (A₁⁻¹ * s₀ ^ m * s₀⁻¹) u₀ := by
    have hK := (hasDerivAt_sinPowIntegral (Real.arccos u₀) (m + 1)).comp u₀
      (Real.hasDerivAt_arccos hu₀.1.ne' hu₀.2.ne)
    convert (hK.const_mul A₁⁻¹).const_sub (2 * A₀)⁻¹ using 1
    · rfl
    · rw [Real.sin_arccos u₀]; simp only [Nat.add_sub_cancel]; ring
  have hpow_d : HasDerivAt (fun u ↦ ((s u)⁻¹) ^ (m + 1))
      (((m : ℝ) + 1) * (s₀⁻¹) ^ m * (u₀ / s₀ ^ 3)) u₀ := by
    have hinv_d : HasDerivAt (fun u ↦ (s u)⁻¹) (u₀ / s₀ ^ 3) u₀ := by
      convert hs_d.inv hs0_pos.ne' using 1; dsimp only [s]; field_simp [hs0_pos.ne']; ring
    convert hinv_d.pow (m + 1) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rfl
  have hg2 : HasDerivAt g' (-(A₁⁻¹ * s₀ ^ m * s₀⁻¹) * (s₀⁻¹) ^ (m + 1) +
      -H u₀ * (((m : ℝ) + 1) * (s₀⁻¹) ^ m * (u₀ / s₀ ^ 3))) u₀ := (hH_d.neg).mul hpow_d
  obtain ⟨h1, h2, hlap⟩ := nsphereLaplacian_comp_inner R x w hx hw hu₀ hg1 hg2
  refine ⟨h1, h2, ?_⟩; dsimp only [nsphereGreenUnit]
  rw [hlap, show inner ℝ x w = u₀ from rfl, show g' u₀ = -H u₀ * (s₀⁻¹) ^ (m + 1) from rfl,
    show (1 - u₀ ^ 2 : ℝ) = s₀ ^ 2 from (Real.sq_sqrt h1mu0.le).symm]
  have hm_ne : s₀ ^ m ≠ 0 := pow_ne_zero m hs0_pos.ne'
  simp only [inv_pow, pow_succ, Nat.cast_add, Nat.cast_one]; field_simp [hs0_pos.ne', hm_ne]; ring

/-- Line 536: Away from all point sources `s i` and their antipodes `-s i` (`0 < R`, `1 ≤ N`),
the ambient 0-homogeneous spherical Laplacian `nsphereLaplacian R N` applied to the multi-point
superposition `∑ i, q i * G(y, ŝ_i)` equals `-(R⁻² / A_N) ∑ i, q i`. -/
theorem nsphereLaplacian_nsphereMultiPointGreen {n : ℕ} {R : ℝ} (hR : 0 < R) {N : ℕ}
    (hN : 1 ≤ N) (q : Fin n → ℝ)
    (s : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R)
    (hne : ∀ i, x ≠ s i ∧ x ≠ -s i) :
    nsphereLaplacian R N
        (fun y ↦ ∑ i, q i * nsphereGreenRadial
          (Real.arccos (inner ℝ y ((R⁻¹) • (s i : EuclideanSpace ℝ (Fin (N + 1)))))) N)
        ((R⁻¹) • (x : EuclideanSpace ℝ (Fin (N + 1)))) =
      -(R ^ (-2 : ℤ) / Metric.unitSphereArea (N + 1)) * ∑ i, q i := by
  let ux : EuclideanSpace ℝ (Fin (N + 1)) := (R⁻¹) • (x : EuclideanSpace ℝ (Fin (N + 1)))
  let F (i : Fin n) (y : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
    nsphereGreenUnit N y ((R⁻¹) • (s i : EuclideanSpace ℝ (Fin (N + 1))))
  have hF := fun i : Fin n ↦ nsphereLaplacian_nsphereGreenUnit R hN ux
    ((R⁻¹) • (s i : EuclideanSpace ℝ (Fin (N + 1))))
    (norm_smul_sphere_inv hR x) (norm_smul_sphere_inv hR (s i))
    (inner_unit_sphere_mem_Ioo hR x (s i) (hne i).1 (hne i).2)
  change nsphereLaplacian R N (fun y ↦ ∑ i, q i * F i y) ux = _
  rw [nsphereLaplacian_sum R q F (fun i ↦ (hF i).1) (fun i ↦ (hF i).2.1)]
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [(hF i).2.2, mul_comm], ← Finset.mul_sum]

/-- Line 536: Away from `x = s` and `x = -s` (`0 < R`, `1 ≤ N`), the ambient 0-homogeneous
spherical Laplacian `nsphereLaplacian R N` applied to the unit-sphere Green kernel
`y ↦ nsphereGreenUnit N y ((R⁻¹) • s)` equals `-(R⁻² / A_N)`. -/
theorem nsphereLaplacian_nsphereGreen {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N)
    (x s : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R)
    (hxs : x ≠ s) (hxns : x ≠ -s) :
    nsphereLaplacian R N
        (fun y ↦ nsphereGreenUnit N y ((R⁻¹) • (s : EuclideanSpace ℝ (Fin (N + 1)))))
        ((R⁻¹) • (x : EuclideanSpace ℝ (Fin (N + 1)))) =
      -(R ^ (-2 : ℤ) / Metric.unitSphereArea (N + 1)) := by
  simpa [nsphereGreenUnit_def] using
    nsphereLaplacian_nsphereMultiPointGreen hR hN (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ s) x
      (fun _ ↦ ⟨hxs, hxns⟩)

/-- Line 536: On `S_N(R)` (`0 < R`, `1 ≤ N`), the uniform background charge density generated by a
finite system of point charges `q : Fin n → ℝ` vanishes away from the sources and their antipodes
if and only if the total charge `∑ i, q i` vanishes. -/
theorem nsphereLaplacian_nsphereMultiPointGreen_eq_zero_iff {n : ℕ} {R : ℝ} (hR : 0 < R)
    {N : ℕ} (hN : 1 ≤ N) (q : Fin n → ℝ)
    (s : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) R)
    (hne : ∀ i, x ≠ s i ∧ x ≠ -s i) :
    nsphereLaplacian R N
        (fun y ↦ ∑ i, q i * nsphereGreenRadial
          (Real.arccos (inner ℝ y ((R⁻¹) • (s i : EuclideanSpace ℝ (Fin (N + 1)))))) N)
        ((R⁻¹) • (x : EuclideanSpace ℝ (Fin (N + 1)))) = 0 ↔
      ∑ i, q i = 0 := by
  rw [nsphereLaplacian_nsphereMultiPointGreen hR hN q s x hne, mul_eq_zero]
  have hA : 0 < Metric.unitSphereArea (N + 1) := Metric.unitSphereArea_pos (by omega)
  have hR2 : 0 < R ^ (-2 : ℤ) := zpow_pos hR (-2)
  exact or_iff_right (neg_ne_zero.mpr (by positivity))

end Papers.arxiv_2211_08236
