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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 2-Sphere Shell Theorem for a Uniform Ring of Latitude

Formalizes Subsection "2-Sphere Shell theorem" of Curtright and Alshal,
*Newtonian Gravity on an N-Sphere* (`arXiv:2211.08236v1`, lines 366–434, Eqs. (21)–(22), and
Figures 2–3 `testfig2.pdf`, `testfig3.pdf`) under standard Lean axioms:

1. **Ring mass element and vanishing azimuthal force** (lines 374–387): uniform linear mass
   density `λ = M / (2π R sin ϑ)` with `λ R sin ϑ = M / (2π)`, and vanishing azimuthal force
   integral `∫_0^{2π} ∂_φ ln(1 - r̂(θ, φ) · ŝ(ϑ, varphi)) dvarphi = 0`.
2. **Exact ring logarithmic potential integral** (lines 381–395):
   `(1 / (2π)) ∫_0^{2π} ln(1 - r̂(θ, 0) · ŝ(ϑ, varphi)) dvarphi` equals
   `ln((1 + cos θ)(1 - cos ϑ) / 2)` for `θ ≤ ϑ` and `ln((1 - cos θ)(1 + cos ϑ) / 2)` for `θ > ϑ`.
3. **Dimensionless polar force `f(θ, ϑ)` and Faraday pole superposition** (Eqs. (21)–(22),
   Figures 2–3): `f(θ, ϑ) = 2π (Heaviside(ϑ - θ)/(1 + cos θ) - Heaviside(θ - ϑ)/(1 - cos θ)) sin θ`,
   matching `-∂_θ` of the ring potential away from `θ = ϑ`, decomposing as the superposition
   `f(θ, π) Heaviside(ϑ - θ) + f(θ, 0) Heaviside(θ - ϑ)` of south- and north-pole point forces,
   with jump discontinuity `4π / sin ϑ` across `θ = ϑ`, and specializations to the equator
   `ϑ = π / 2` and Tropic of Cancer `ϑ_Cancer`.

## Source correspondence

* `NewtonianGravityNSphere.tex` (`arXiv:2211.08236v1`):
  - Ring density & azimuthal force (lines 374–387): `ringLinearDensityS2`,
    `ringLinearDensityS2_def`, `ringMassElementS2_eq`, `ringAzimuthalForceIntegral_eq_zero`.
  - Ring potential & Eq. (21) (lines 388–395): `ringPotentialIntegralS2`,
    `ringPotentialIntegralS2_azimuth`, `heaviside`, `heaviside_def`, `ringPolarForceS2`,
    `ringPolarForceS2_def`, `ringPolarForceS2_eq_neg_deriv`,
    `ringPolarForceS2_eq_neg_integral_deriv`.
  - Eq. (22) & Figures 2–3 (lines 396–429): `ringPolarForceS2_zero`, `ringPolarForceS2_pi`,
    `ringPolarForceS2_eq_pole_superposition`, `tendsto_ringPolarForceS2_nhdsLT`,
    `tendsto_ringPolarForceS2_nhdsGT`, `ringPolarForceS2_jump`, `ringPolarForceS2_equator`,
    `tropicOfCancerColatitude`, `tropicOfCancerColatitude_def`,
    `tropicOfCancerColatitude_mem_Ioo`, `ringPolarForceS2_tropicOfCancer`.

## Formalization Notes

* Eq. (22) (line 403 of `NewtonianGravityNSphere.tex`) contains a sign typo writing
  `- f(\theta, 0)\,\mathrm{Heaviside}(\theta - \vartheta)` instead of
  `+ f(\theta, 0)\,\mathrm{Heaviside}(\theta - \vartheta)`; `ringPolarForceS2_eq_pole_superposition`
  formalizes the mathematically true formula with `+`, matching Figures 2–3 (`testfig2.pdf`,
  `testfig3.pdf`).
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2211_08236

private lemma neg_one_lt_cos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    -1 < Real.cos θ := by
  simpa [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le le_rfl hθ.2

private lemma cos_lt_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    Real.cos θ < 1 := by
  simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1

private lemma abs_mul_le_one_of_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * b| ≤ 1 := by
  rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]

/-! ### Uniform Ring Mass Element and Vanishing Azimuthal Force -/

/-- Uniform linear mass density `λ = M / (2π R sin ϑ)` of a ring of total mass `M` along the
circle of colatitude `ϑ` on `S₂(R)`. -/
@[expose] def ringLinearDensityS2 (M R ϑ : ℝ) : ℝ :=
  M / (2 * Real.pi * R * Real.sin ϑ)

/-- Definitional unfolding of `ringLinearDensityS2`. -/
theorem ringLinearDensityS2_def (M R ϑ : ℝ) :
    ringLinearDensityS2 M R ϑ = M / (2 * Real.pi * R * Real.sin ϑ) := rfl

/-- Mass element `λ R sin ϑ = M / (2π)` for `R ≠ 0` and `ϑ ∈ (0, π)`. -/
theorem ringMassElementS2_eq (M : ℝ) {R ϑ : ℝ} (hR : R ≠ 0) (hϑ : ϑ ∈ Ioo (0 : ℝ) Real.pi) :
    ringLinearDensityS2 M R ϑ * (R * Real.sin ϑ) = M / (2 * Real.pi) := by
  rw [ringLinearDensityS2_def]
  have hsin : Real.sin ϑ ≠ 0 := (Real.sin_pos_of_mem_Ioo hϑ).ne'
  field_simp [hR, Real.pi_ne_zero, hsin]

private lemma one_sub_cos_mul_cos_sub_sin_mul_sin_pos {θ ϑ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (hϑ : ϑ ∈ Ioo (0 : ℝ) Real.pi) (hne : θ ≠ ϑ) (α : ℝ) :
    0 < 1 - Real.cos θ * Real.cos ϑ - Real.sin θ * Real.sin ϑ * Real.cos α := by
  have hsin_prod : 0 ≤ Real.sin θ * Real.sin ϑ :=
    mul_nonneg (Real.sin_pos_of_mem_Ioo hθ).le (Real.sin_pos_of_mem_Ioo hϑ).le
  have hle : Real.sin θ * Real.sin ϑ * Real.cos α ≤ Real.sin θ * Real.sin ϑ :=
    mul_le_of_le_one_right hsin_prod (Real.cos_le_one α)
  have hsub_abs : |θ - ϑ| ∈ Ioc (0 : ℝ) Real.pi :=
    ⟨abs_pos.mpr (sub_ne_zero.mpr hne),
      abs_le.mpr ⟨by linarith [hθ.1, hθ.2, hϑ.1, hϑ.2], by linarith [hθ.1, hθ.2, hϑ.1, hϑ.2]⟩⟩
  have hcos_lt : Real.cos (θ - ϑ) < 1 := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hsub_abs.2 hsub_abs.1
    rwa [Real.cos_zero, Real.cos_abs] at hlt
  have hcos_sub := Real.cos_sub θ ϑ; linarith

/-- Vanishing azimuthal force component on a test particle at `(θ, φ)` due to a uniform ring at
colatitude `ϑ` (`θ, ϑ ∈ (0, π)`, `θ ≠ ϑ`). -/
theorem ringAzimuthalForceIntegral_eq_zero {θ ϑ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (hϑ : ϑ ∈ Ioo (0 : ℝ) Real.pi) (hne : θ ≠ ϑ) (φ : ℝ) :
    (∫ varphi in (0 : ℝ)..(2 * Real.pi),
      deriv (fun ϕ ↦ Real.log (1 - inner ℝ (unitVecS2 θ ϕ) (unitVecS2 ϑ varphi))) φ) = 0 := by
  let g (ϕ varphi : ℝ) : ℝ :=
    Real.log (1 - Real.cos θ * Real.cos ϑ - Real.sin θ * Real.sin ϑ * Real.cos (ϕ - varphi))
  have hpos : ∀ ϕ varphi : ℝ,
      0 < 1 - Real.cos θ * Real.cos ϑ - Real.sin θ * Real.sin ϑ * Real.cos (ϕ - varphi) :=
    fun ϕ varphi ↦ one_sub_cos_mul_cos_sub_sin_mul_sin_pos hθ hϑ hne (ϕ - varphi)
  have hderiv_phi : ∀ varphi : ℝ,
      deriv (fun ϕ ↦ Real.log (1 - inner ℝ (unitVecS2 θ ϕ) (unitVecS2 ϑ varphi))) φ =
        (Real.sin θ * Real.sin ϑ * Real.sin (φ - varphi)) /
          (1 - Real.cos θ * Real.cos ϑ - Real.sin θ * Real.sin ϑ * Real.cos (φ - varphi)) := by
    intro varphi
    have hcongr : (fun ϕ ↦ Real.log (1 - inner ℝ (unitVecS2 θ ϕ) (unitVecS2 ϑ varphi))) =
        fun ϕ ↦ g ϕ varphi := by
      ext ϕ; dsimp only [g]
      rw [inner_unitVecS2_eq_sphericalCos, SphericalHarmonic.sphericalCos_def]; ring_nf
    rw [hcongr]
    have hinner : HasDerivAt
        (fun ϕ ↦ 1 - Real.cos θ * Real.cos ϑ - Real.sin θ * Real.sin ϑ * Real.cos (ϕ - varphi))
        (Real.sin θ * Real.sin ϑ * Real.sin (φ - varphi)) φ := by
      have h1 := ((Real.hasDerivAt_cos (φ - varphi)).comp φ
        ((hasDerivAt_id φ).sub_const varphi)).const_mul (Real.sin θ * Real.sin ϑ)
      convert h1.const_sub (1 - Real.cos θ * Real.cos ϑ) using 1
      · ext u; simp
      · simp
    exact (hinner.log (hpos φ varphi).ne').deriv
  have hderiv_varphi : ∀ varphi ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun u ↦ -g φ u)
        ((Real.sin θ * Real.sin ϑ * Real.sin (φ - varphi)) /
          (1 - Real.cos θ * Real.cos ϑ - Real.sin θ * Real.sin ϑ * Real.cos (φ - varphi)))
        varphi := by
    intro varphi _
    have hinner : HasDerivAt
        (fun u ↦ 1 - Real.cos θ * Real.cos ϑ - Real.sin θ * Real.sin ϑ * Real.cos (φ - u))
        (-(Real.sin θ * Real.sin ϑ * Real.sin (φ - varphi))) varphi := by
      have h1 := ((Real.hasDerivAt_cos (φ - varphi)).comp varphi
        ((hasDerivAt_id varphi).const_sub φ)).const_mul (Real.sin θ * Real.sin ϑ)
      convert h1.const_sub (1 - Real.cos θ * Real.cos ϑ) using 1
      · ext u; simp
      · simp
    convert (hinner.log (hpos φ varphi).ne').neg using 1; ring
  have hint : IntervalIntegrable
      (fun varphi ↦ (Real.sin θ * Real.sin ϑ * Real.sin (φ - varphi)) /
        (1 - Real.cos θ * Real.cos ϑ - Real.sin θ * Real.sin ϑ * Real.cos (φ - varphi)))
      volume 0 (2 * Real.pi) :=
    (Continuous.div (by fun_prop) (by fun_prop) fun u ↦ (hpos φ u).ne').intervalIntegrable _ _
  simp_rw [hderiv_phi]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_varphi hint]
  simp [g, Real.cos_sub_two_pi]

/-! ### Exact Ring Logarithmic Potential Integral -/

private lemma intervalIntegrable_inv_sub_mul_cos {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A) (a b : ℝ) :
    IntervalIntegrable (fun φ : ℝ ↦ (A - B * Real.cos φ)⁻¹) volume a b :=
  (Continuous.inv₀ (by fun_prop) fun φ ↦ by
    have : B * Real.cos φ ≤ B := mul_le_of_le_one_right hB (Real.cos_le_one φ); linarith
  ).intervalIntegrable a b

private lemma integral_inv_sub_mul_cos_pi {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A) :
    (∫ φ in (0 : ℝ)..Real.pi, (A - B * Real.cos φ)⁻¹) =
      Real.pi / Real.sqrt (A ^ 2 - B ^ 2) := by
  have hAmB : 0 < A - B := sub_pos.mpr hBA
  have hApB : 0 < A + B := by linarith
  have hsq_pos : 0 < A ^ 2 - B ^ 2 := by nlinarith
  have hsq_ne : Real.sqrt (A ^ 2 - B ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
  set c : ℝ := Real.sqrt ((A + B) / (A - B))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hApB hAmB)
  have hc_sq : c ^ 2 = (A + B) / (A - B) := Real.sq_sqrt (div_pos hApB hAmB).le
  have hc_mul : (A - B) * c = Real.sqrt (A ^ 2 - B ^ 2) := by
    rw [← Real.sqrt_sq hAmB.le, ← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp [hAmB.ne']; ring
  let F (φ : ℝ) : ℝ := (2 / Real.sqrt (A ^ 2 - B ^ 2)) * Real.arctan (c * Real.tan (φ / 2))
  let G (φ : ℝ) : ℝ := (2 / Real.sqrt (A ^ 2 - B ^ 2)) *
    (Real.pi / 2 - Real.arctan (Real.cos (φ / 2) / (c * Real.sin (φ / 2))))
  have hF_deriv : ∀ φ ∈ Ioo (0 : ℝ) Real.pi, HasDerivAt F ((A - B * Real.cos φ)⁻¹) φ := by
    intro φ hφ
    have hhalf : φ / 2 ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    have hcos_ne : Real.cos (φ / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hhalf.1, Real.pi_pos], hhalf.2⟩).ne'
    have htan : HasDerivAt (fun t : ℝ ↦ c * Real.tan (t / 2))
        (c * ((1 / 2) / Real.cos (φ / 2) ^ 2)) φ := by
      have h1 := ((Real.hasDerivAt_tan hcos_ne).comp φ ((hasDerivAt_id φ).div_const 2)).const_mul c
      convert h1 using 1
      · ext t; simp
      · ring
    refine ((htan.arctan).const_mul (2 / Real.sqrt (A ^ 2 - B ^ 2))).congr_deriv ?_
    have hcos_phi : Real.cos φ = Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 := by
      have := Real.cos_two_mul (φ / 2); have := Real.sin_sq_add_cos_sq (φ / 2)
      rw [show 2 * (φ / 2) = φ by ring] at *; linarith
    have hsc : Real.sin (φ / 2) ^ 2 + Real.cos (φ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (φ / 2)
    have hden_pos : 0 < A - B * Real.cos φ := by
      have : B * Real.cos φ ≤ B := mul_le_of_le_one_right hB (Real.cos_le_one φ); linarith
    rw [Real.tan_eq_sin_div_cos, ← hc_mul]; field_simp [hAmB.ne', hc_pos.ne', hcos_ne, hden_pos.ne']
    rw [hc_sq]; field_simp [hAmB.ne']; rw [hcos_phi]; nlinarith
  have hF_zero : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hcos0 : Real.cos ((0 : ℝ) / 2) ≠ 0 := by simp
    have htan0 : ContinuousAt (fun t : ℝ ↦ Real.tan (t / 2)) 0 :=
      ContinuousAt.comp (g := Real.tan) (f := fun t : ℝ ↦ t / 2)
        (Real.continuousAt_tan.mpr hcos0) (Continuous.continuousAt (by fun_prop))
    have hcont : ContinuousAt F 0 :=
      (Real.continuous_arctan.continuousAt.comp (htan0.const_mul c)).const_mul _
    simpa [F] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hF_pi : Tendsto F (𝓝[<] Real.pi) (𝓝 (Real.pi / Real.sqrt (A ^ 2 - B ^ 2))) := by
    have hev : F =ᶠ[𝓝[<] Real.pi] G := by
      filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with φ hφ
      have hhalf : φ / 2 ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
      have hsin_pos : 0 < Real.sin (φ / 2) :=
        Real.sin_pos_of_mem_Ioo ⟨hhalf.1, by linarith [hhalf.2, Real.pi_pos]⟩
      have hcos_pos : 0 < Real.cos (φ / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hhalf.1, Real.pi_pos], hhalf.2⟩
      have htan_pos : 0 < c * Real.tan (φ / 2) :=
        mul_pos hc_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hhalf.1 hhalf.2)
      dsimp only [F, G]
      rw [← inv_inv (c * Real.tan (φ / 2)), Real.arctan_inv_of_pos (inv_pos.mpr htan_pos),
        Real.tan_eq_sin_div_cos]
      congr 2; field_simp [hc_pos.ne', hsin_pos.ne', hcos_pos.ne']
    have hsin_pi : Real.sin (Real.pi / 2) ≠ 0 := by simp
    have h1 : ContinuousAt (fun t : ℝ ↦ Real.cos (t / 2) / (c * Real.sin (t / 2))) Real.pi :=
      ((Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt).div
        (((Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt).const_mul c)
        (mul_ne_zero hc_pos.ne' hsin_pi)
    have hcont : ContinuousAt G Real.pi :=
      ((Real.continuous_arctan.continuousAt.comp h1).const_sub (Real.pi / 2)).const_mul _
    have hG_pi : G Real.pi = Real.pi / Real.sqrt (A ^ 2 - B ^ 2) := by
      dsimp only [G]; simp [Real.cos_pi_div_two]
    refine (Filter.tendsto_congr' hev).mpr ?_
    rw [← hG_pi]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto Real.pi_pos
    hF_deriv (intervalIntegrable_inv_sub_mul_cos hB hBA 0 Real.pi) hF_zero hF_pi

private lemma integral_inv_sub_mul_cos_two_pi {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), (A - B * Real.cos φ)⁻¹) =
      2 * Real.pi / Real.sqrt (A ^ 2 - B ^ 2) := by
  have hint := intervalIntegrable_inv_sub_mul_cos hB hBA 0 (2 * Real.pi)
  have hpi_mem : Real.pi ∈ uIcc (0 : ℝ) (2 * Real.pi) :=
    Set.mem_uIcc.mpr (Or.inl ⟨by positivity, by linarith [Real.pi_pos]⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc_left hpi_mem))
    (hint.mono_set (uIcc_subset_uIcc_right hpi_mem))]
  have hrefl : (∫ φ in Real.pi..(2 * Real.pi), (A - B * Real.cos φ)⁻¹) =
      ∫ φ in (0 : ℝ)..Real.pi, (A - B * Real.cos φ)⁻¹ := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ (A - B * Real.cos u)⁻¹) (2 * Real.pi) (a := 0) (b := Real.pi)
    rw [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
    simpa [Real.cos_two_pi_sub] using hcomp.symm
  rw [hrefl, integral_inv_sub_mul_cos_pi hB hBA]; ring

private lemma abs_trig_comb_le_two {a b c d e : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hd : |d| ≤ 1) (he : |e| ≤ 1) : |a * b - c * d * e| ≤ 2 := by
  have h1 := abs_mul_le_one_of_le_one ha hb
  have h2 := abs_mul_le_one_of_le_one (abs_mul_le_one_of_le_one hc hd) he
  have htri := abs_sub_le (a * b) 0 (c * d * e)
  simp only [sub_zero, zero_sub, abs_neg] at htri; linarith

private lemma integral_polarForce_integrand {θ ϑ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (hϑ : ϑ ∈ Ioo (0 : ℝ) Real.pi) (hne : θ ≠ ϑ) :
    (1 / (2 * Real.pi)) *
      (∫ varphi in (0 : ℝ)..(2 * Real.pi),
        (Real.sin θ * Real.cos ϑ - Real.cos θ * Real.sin ϑ * Real.cos varphi) /
          (1 - Real.cos θ * Real.cos ϑ - Real.sin θ * Real.sin ϑ * Real.cos varphi)) =
      if θ < ϑ then -Real.sin θ / (1 + Real.cos θ)
      else Real.sin θ / (1 - Real.cos θ) := by
  set A : ℝ := 1 - Real.cos θ * Real.cos ϑ
  set B : ℝ := Real.sin θ * Real.sin ϑ
  have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  have hsin_ϑ : 0 < Real.sin ϑ := Real.sin_pos_of_mem_Ioo hϑ
  have hB : 0 ≤ B := mul_nonneg hsin_θ.le hsin_ϑ.le
  have hBA : B < A := by
    have hpos := one_sub_cos_mul_cos_sub_sin_mul_sin_pos hθ hϑ hne 0
    simp only [Real.cos_zero, mul_one] at hpos
    dsimp only [A, B]
    linarith
  have hAB_sq : A ^ 2 - B ^ 2 = (Real.cos θ - Real.cos ϑ) ^ 2 := by
    dsimp only [A, B]
    rw [mul_pow, Real.sin_sq θ, Real.sin_sq ϑ]
    ring
  have hsplit : ∀ varphi : ℝ,
      (Real.sin θ * Real.cos ϑ - Real.cos θ * Real.sin ϑ * Real.cos varphi) /
          (1 - Real.cos θ * Real.cos ϑ - Real.sin θ * Real.sin ϑ * Real.cos varphi) =
        (Real.cos θ / Real.sin θ) +
          ((Real.cos ϑ - Real.cos θ) / Real.sin θ) * (A - B * Real.cos varphi)⁻¹ := by
    intro varphi
    dsimp only [A, B]
    set D : ℝ := 1 - Real.cos θ * Real.cos ϑ - Real.sin θ * Real.sin ϑ * Real.cos varphi
    have hD : D ≠ 0 := (one_sub_cos_mul_cos_sub_sin_mul_sin_pos hθ hϑ hne varphi).ne'
    field_simp [hsin_θ.ne', hD]
    dsimp only [D]
    linear_combination (Real.cos ϑ) * Real.sin_sq_add_cos_sq θ
  have hcongr : (∫ varphi in (0 : ℝ)..(2 * Real.pi),
      (Real.sin θ * Real.cos ϑ - Real.cos θ * Real.sin ϑ * Real.cos varphi) /
        (1 - Real.cos θ * Real.cos ϑ - Real.sin θ * Real.sin ϑ * Real.cos varphi)) =
      ∫ varphi in (0 : ℝ)..(2 * Real.pi),
        ((Real.cos θ / Real.sin θ) +
          ((Real.cos ϑ - Real.cos θ) / Real.sin θ) * (A - B * Real.cos varphi)⁻¹) := by
    congr 1; funext varphi; exact hsplit varphi
  rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const
    ((intervalIntegrable_inv_sub_mul_cos hB hBA 0 (2 * Real.pi)).const_mul
      ((Real.cos ϑ - Real.cos θ) / Real.sin θ)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_inv_sub_mul_cos_two_pi hB hBA, hAB_sq, Real.sqrt_sq_eq_abs]
  simp only [sub_zero, smul_eq_mul]
  split_ifs with hlt
  · have hcos_lt : Real.cos ϑ < Real.cos θ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi hθ.1.le hϑ.2.le hlt
    have h1pc : 1 + Real.cos θ ≠ 0 := by linarith [neg_one_lt_cos_of_mem_Ioo hθ]
    rw [abs_of_pos (sub_pos.mpr hcos_lt)]
    field_simp [Real.pi_ne_zero, hsin_θ.ne', (sub_pos.mpr hcos_lt).ne', h1pc]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · have hgt : ϑ < θ := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    have hcos_lt : Real.cos θ < Real.cos ϑ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi hϑ.1.le hθ.2.le hgt
    have h1mc : 1 - Real.cos θ ≠ 0 := by linarith [cos_lt_one_of_mem_Ioo hθ]
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hcos_lt)]
    field_simp [Real.pi_ne_zero, hsin_θ.ne', (sub_pos.mpr hcos_lt).ne', h1mc]
    nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma hasDerivAt_ringPotential_of_ne {θ ϑ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (hϑ : ϑ ∈ Ioo (0 : ℝ) Real.pi) (hne : θ ≠ ϑ) :
    HasDerivAt
      (fun t : ℝ ↦ (1 / (2 * Real.pi)) *
        ∫ varphi in (0 : ℝ)..(2 * Real.pi),
          Real.log (1 - inner ℝ (unitVecS2 t 0) (unitVecS2 ϑ varphi)))
      (if θ < ϑ then -Real.sin θ / (1 + Real.cos θ)
        else Real.sin θ / (1 - Real.cos θ)) θ := by
  set δ : ℝ := min (min θ (Real.pi - θ)) |θ - ϑ| / 2
  have hδ_pos : 0 < δ := by
    have := hθ.1; have : 0 < Real.pi - θ := sub_pos.mpr hθ.2
    have : 0 < |θ - ϑ| := abs_pos.mpr (sub_ne_zero.mpr hne); positivity
  have hball_sub : ∀ t ∈ Metric.ball θ δ, t ∈ Ioo (0 : ℝ) Real.pi ∧ t ≠ ϑ := by
    intro t ht; rw [Metric.mem_ball, Real.dist_eq] at ht
    have hθ1 : 0 < θ := hθ.1; have hθ2 : θ < Real.pi := hθ.2
    have h1 : |t - θ| < θ / 2 := lt_of_lt_of_le ht
      (div_le_div_of_nonneg_right (le_trans (min_le_left _ _) (min_le_left _ _)) zero_le_two)
    have h2 : |t - θ| < (Real.pi - θ) / 2 := lt_of_lt_of_le ht
      (div_le_div_of_nonneg_right (le_trans (min_le_left _ _) (min_le_right _ _)) zero_le_two)
    have h3 : |t - θ| < |θ - ϑ| / 2 := lt_of_lt_of_le ht
      (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
    refine ⟨⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩, ?_⟩
    intro hteq; subst hteq; rw [abs_sub_comm] at h3; linarith [abs_pos.mpr (sub_ne_zero.mpr hne)]
  set d₀ : ℝ := |θ - ϑ| / 2
  have hd₀_pos : 0 < d₀ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hd₀_le : d₀ ≤ Real.pi := by
    have : |θ - ϑ| ≤ Real.pi := abs_le.mpr
      ⟨by linarith [hθ.1, hθ.2, hϑ.1, hϑ.2], by linarith [hθ.1, hθ.2, hϑ.1, hϑ.2]⟩
    dsimp only [d₀]; linarith [Real.pi_pos]
  set c₀ : ℝ := 1 - Real.cos d₀
  have hc₀_pos : 0 < c₀ := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hd₀_le hd₀_pos
    rwa [Real.cos_zero, ← sub_pos] at hlt
  have hlower : ∀ t ∈ Metric.ball θ δ, ∀ varphi : ℝ,
      c₀ ≤ 1 - Real.cos t * Real.cos ϑ - Real.sin t * Real.sin ϑ * Real.cos varphi := by
    intro t ht varphi; obtain ⟨ht_ioo, _⟩ := hball_sub t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have h3 : |t - θ| < |θ - ϑ| / 2 := lt_of_lt_of_le ht
      (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
    have hdiff_ge : d₀ ≤ |t - ϑ| := by
      have htri := abs_sub_le θ t ϑ; rw [abs_sub_comm θ t] at htri; dsimp only [d₀]; linarith
    have hdiff_le : |t - ϑ| ≤ Real.pi := abs_le.mpr
      ⟨by linarith [ht_ioo.1, ht_ioo.2, hϑ.1, hϑ.2], by linarith [ht_ioo.1, ht_ioo.2, hϑ.1, hϑ.2]⟩
    have hcos_le : Real.cos (t - ϑ) ≤ Real.cos d₀ := by
      rw [← Real.cos_abs (t - ϑ)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hd₀_pos.le hdiff_le hdiff_ge
    have hcos_alpha : Real.sin t * Real.sin ϑ * Real.cos varphi ≤ Real.sin t * Real.sin ϑ :=
      mul_le_of_le_one_right
        (mul_nonneg (Real.sin_pos_of_mem_Ioo ht_ioo).le (Real.sin_pos_of_mem_Ioo hϑ).le)
        (Real.cos_le_one varphi)
    have hcos_sub := Real.cos_sub t ϑ; dsimp only [c₀]; linarith
  let F (t varphi : ℝ) : ℝ :=
    Real.log (1 - Real.cos t * Real.cos ϑ - Real.sin t * Real.sin ϑ * Real.cos varphi)
  let F' (t varphi : ℝ) : ℝ :=
    (Real.sin t * Real.cos ϑ - Real.cos t * Real.sin ϑ * Real.cos varphi) /
      (1 - Real.cos t * Real.cos ϑ - Real.sin t * Real.sin ϑ * Real.cos varphi)
  have hF_cont : ∀ t ∈ Metric.ball θ δ, Continuous (F t) := fun t ht ↦
    Continuous.log (by fun_prop) fun varphi ↦
      (one_sub_cos_mul_cos_sub_sin_mul_sin_pos (hball_sub t ht).1 hϑ (hball_sub t ht).2 varphi).ne'
  have hF'_cont : Continuous (F' θ) := Continuous.div (by fun_prop) (by fun_prop) fun varphi ↦
    (one_sub_cos_mul_cos_sub_sin_mul_sin_pos hθ hϑ hne varphi).ne'
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) (Metric.ball_mem_nhds θ hδ_pos)
    (Filter.Eventually.mono (Metric.ball_mem_nhds θ hδ_pos) fun t ht ↦
      (hF_cont t ht).aestronglyMeasurable)
    (hF_cont θ (Metric.mem_ball_self hδ_pos)).integrableOn_Ioc hF'_cont.aestronglyMeasurable
    (ae_of_all _ fun varphi t ht ↦ by
      have hpos : 0 < 1 - Real.cos t * Real.cos ϑ - Real.sin t * Real.sin ϑ * Real.cos varphi :=
        lt_of_lt_of_le hc₀_pos (hlower t ht varphi)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
      exact div_le_div₀ zero_le_two
        (abs_trig_comb_le_two (Real.abs_sin_le_one t) (Real.abs_cos_le_one ϑ)
          (Real.abs_cos_le_one t) (Real.abs_sin_le_one ϑ) (Real.abs_cos_le_one varphi))
        hc₀_pos (hlower t ht varphi))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (ae_of_all _ fun varphi t ht ↦ by
      have hpos : 0 < 1 - Real.cos t * Real.cos ϑ - Real.sin t * Real.sin ϑ * Real.cos varphi :=
        lt_of_lt_of_le hc₀_pos (hlower t ht varphi)
      have hinner : HasDerivAt
          (fun s : ℝ ↦ 1 - Real.cos s * Real.cos ϑ - Real.sin s * Real.sin ϑ * Real.cos varphi)
          (Real.sin t * Real.cos ϑ - Real.cos t * Real.sin ϑ * Real.cos varphi) t := by
        have h1 := ((Real.hasDerivAt_cos t).mul_const (Real.cos ϑ)).const_sub (1 : ℝ)
        have h2 := ((Real.hasDerivAt_sin t).mul_const (Real.sin ϑ)).mul_const (Real.cos varphi)
        convert h1.sub h2 using 1; simp
      exact hinner.log hpos.ne')
  have hcongr : (fun t : ℝ ↦ (1 / (2 * Real.pi)) *
      ∫ varphi in (0 : ℝ)..(2 * Real.pi),
        Real.log (1 - inner ℝ (unitVecS2 t 0) (unitVecS2 ϑ varphi))) =
      fun t : ℝ ↦ (1 / (2 * Real.pi)) * ∫ varphi in Ioc (0 : ℝ) (2 * Real.pi), F t varphi := by
    ext t; rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    congr 2; funext varphi; dsimp only [F]
    rw [inner_unitVecS2_eq_sphericalCos, SphericalHarmonic.sphericalCos_def, zero_sub,
      Real.cos_neg]; ring_nf
  rw [hcongr]
  refine (hparam.2.const_mul (1 / (2 * Real.pi))).congr_deriv ?_
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  exact integral_polarForce_integrand hθ hϑ hne

private lemma continuousAt_ringPotential_of_sin_zero {ϑ t₀ : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) Real.pi)
    (hsin0 : Real.sin t₀ = 0) :
    ContinuousAt (fun t : ℝ ↦ (1 / (2 * Real.pi)) *
      ∫ varphi in (0 : ℝ)..(2 * Real.pi),
        Real.log (1 - Real.cos t * Real.cos ϑ - Real.sin t * Real.sin ϑ * Real.cos varphi)) t₀ := by
  set c : ℝ := |Real.cos ϑ|
  have hc_lt : c < 1 := abs_lt.mpr
    ⟨by linarith [neg_one_lt_cos_of_mem_Ioo hϑ], by linarith [cos_lt_one_of_mem_Ioo hϑ]⟩
  set δ : ℝ := (1 - c) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hc_lt)
  have hpos_ball : ∀ t ∈ Metric.ball t₀ δ, ∀ varphi : ℝ,
      δ ≤ 1 - Real.cos t * Real.cos ϑ - Real.sin t * Real.sin ϑ * Real.cos varphi := by
    intro t ht varphi; rw [Metric.mem_ball, Real.dist_eq] at ht
    have hsin_lt : |Real.sin t| < δ := by
      have hsub : |Real.sin t - Real.sin t₀| ≤ |t - t₀| := Real.abs_sin_sub_sin_le t t₀
      rw [hsin0, sub_zero] at hsub; exact lt_of_le_of_lt hsub ht
    have h1 : |Real.cos t * Real.cos ϑ| ≤ c := by
      rw [abs_mul]
      simpa [c] using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one t) (abs_nonneg _)
    have h2 : |Real.sin t * Real.sin ϑ * Real.cos varphi| ≤ δ := by
      rw [abs_mul, abs_mul]
      have hle1 :=
        abs_mul_le_one_of_le_one (Real.abs_sin_le_one ϑ) (Real.abs_cos_le_one varphi)
      rw [abs_mul] at hle1; nlinarith [abs_nonneg (Real.sin t)]
    have h1' := (abs_le.mp h1).2; have h2' := (abs_le.mp h2).2
    dsimp only [δ] at h2' ⊢; linarith
  have hparam := intervalIntegral.continuousAt_of_dominated_interval
    (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := volume)
    (F := fun t varphi : ℝ ↦
      Real.log (1 - Real.cos t * Real.cos ϑ - Real.sin t * Real.sin ϑ * Real.cos varphi))
    (bound := fun _ : ℝ ↦ |Real.log δ| + |Real.log 3|)
    (Filter.Eventually.mono (Metric.ball_mem_nhds t₀ hδ_pos) fun t ht ↦
      (Continuous.log (by fun_prop) fun varphi ↦
        (lt_of_lt_of_le hδ_pos (hpos_ball t ht varphi)).ne').aestronglyMeasurable)
    (Filter.Eventually.mono (Metric.ball_mem_nhds t₀ hδ_pos) fun t ht ↦
      ae_of_all _ fun varphi _ ↦ by
        have hlow := hpos_ball t ht varphi; have hpos := lt_of_lt_of_le hδ_pos hlow
        have hcomb := abs_trig_comb_le_two (Real.abs_cos_le_one t) (Real.abs_cos_le_one ϑ)
          (by simpa using Real.abs_sin_le_one t : |-Real.sin t| ≤ 1)
          (Real.abs_sin_le_one ϑ) (Real.abs_cos_le_one varphi)
        have hhigh : 1 - Real.cos t * Real.cos ϑ - Real.sin t * Real.sin ϑ * Real.cos varphi ≤ 3 :=
          by linarith [(abs_le.mp hcomb).1]
        rw [Real.norm_eq_abs]; refine abs_le.mpr ⟨?_, ?_⟩
        · linarith [Real.log_le_log hδ_pos hlow, neg_abs_le (Real.log δ), abs_nonneg (Real.log 3)]
        · linarith [Real.log_le_log hpos hhigh, le_abs_self (Real.log 3), abs_nonneg (Real.log δ)])
    (intervalIntegrable_const (μ := volume))
    (ae_of_all _ fun varphi _ ↦
      (Continuous.continuousAt (by fun_prop)).log
        (lt_of_lt_of_le hδ_pos (hpos_ball t₀ (Metric.mem_ball_self hδ_pos) varphi)).ne')
  exact hparam.const_mul (1 / (2 * Real.pi))

/-- Exact ring logarithmic potential integral on `S₂`: for `θ, ϑ ∈ (0, π)`,
`(1 / (2π)) ∫_0^{2π} ln(1 - r̂(θ, 0) · ŝ(ϑ, varphi)) dvarphi` equals
`ln((1 + cos θ)(1 - cos ϑ) / 2)` for `θ ≤ ϑ` and `ln((1 - cos θ)(1 + cos ϑ) / 2)` for `θ > ϑ`. -/
theorem ringPotentialIntegralS2 {θ ϑ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (hϑ : ϑ ∈ Ioo (0 : ℝ) Real.pi) :
    (1 / (2 * Real.pi)) *
        ∫ varphi in (0 : ℝ)..(2 * Real.pi),
          Real.log (1 - inner ℝ (unitVecS2 θ 0) (unitVecS2 ϑ varphi)) =
      if θ ≤ ϑ then Real.log ((1 + Real.cos θ) * (1 - Real.cos ϑ) / 2)
      else Real.log ((1 - Real.cos θ) * (1 + Real.cos ϑ) / 2) := by
  let Φ (t : ℝ) : ℝ :=
    (1 / (2 * Real.pi)) *
      ∫ varphi in (0 : ℝ)..(2 * Real.pi),
        Real.log (1 - Real.cos t * Real.cos ϑ - Real.sin t * Real.sin ϑ * Real.cos varphi)
  let G₁ (t : ℝ) : ℝ := Real.log ((1 + Real.cos t) * (1 - Real.cos ϑ) / 2)
  let G₂ (t : ℝ) : ℝ := Real.log ((1 - Real.cos t) * (1 + Real.cos ϑ) / 2)
  have hΦ_eq : ∀ t : ℝ,
      (1 / (2 * Real.pi)) *
        ∫ varphi in (0 : ℝ)..(2 * Real.pi),
          Real.log (1 - inner ℝ (unitVecS2 t 0) (unitVecS2 ϑ varphi)) = Φ t := by
    intro t; dsimp only [Φ]; congr 2; funext varphi
    rw [inner_unitVecS2_eq_sphericalCos, SphericalHarmonic.sphericalCos_def, zero_sub,
      Real.cos_neg]; ring_nf
  rw [hΦ_eq θ]
  have h1mc_ϑ : 0 < 1 - Real.cos ϑ := by linarith [cos_lt_one_of_mem_Ioo hϑ]
  have h1pc_ϑ : 0 < 1 + Real.cos ϑ := by linarith [neg_one_lt_cos_of_mem_Ioo hϑ]
  split_ifs with hle
  · rcases lt_or_eq_of_le hle with hlt | heq
    · have hdiff1 : ∀ s ∈ Ioo (0 : ℝ) ϑ, HasDerivAt (fun u ↦ Φ u - G₁ u) 0 s := by
        intro s hs
        have hs_ioo : s ∈ Ioo (0 : ℝ) Real.pi := ⟨hs.1, lt_trans hs.2 hϑ.2⟩
        have h1pc_s : 0 < 1 + Real.cos s := by linarith [neg_one_lt_cos_of_mem_Ioo hs_ioo]
        have hdΦ : HasDerivAt Φ (-Real.sin s / (1 + Real.cos s)) s := by
          have hd := hasDerivAt_ringPotential_of_ne hs_ioo hϑ hs.2.ne
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs.2 h)] at hd
          convert hd using 1; funext u; exact (hΦ_eq u).symm
        have hdG : HasDerivAt G₁ (-Real.sin s / (1 + Real.cos s)) s := by
          have hposG : 0 < (1 + Real.cos s) * (1 - Real.cos ϑ) / 2 := by positivity
          have hlin : HasDerivAt (fun u : ℝ ↦ (1 + Real.cos u) * (1 - Real.cos ϑ) / 2)
              ((-Real.sin s) * (1 - Real.cos ϑ) / 2) s :=
            (((Real.hasDerivAt_cos s).const_add 1).mul_const (1 - Real.cos ϑ)).div_const 2
          refine (hlin.log hposG.ne').congr_deriv ?_; field_simp [h1pc_s.ne', h1mc_ϑ.ne']
        exact (hdΦ.sub hdG).congr_deriv (by ring)
      have hconst : ∀ t ∈ Ioo (0 : ℝ) ϑ, Φ t - G₁ t = Φ (ϑ / 2) - G₁ (ϑ / 2) := fun t ht ↦
        isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (f := fun u ↦ Φ u - G₁ u)
          (fun s hs ↦ (hdiff1 s hs).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ (hdiff1 s hs).deriv) ht ⟨half_pos hϑ.1, half_lt_self hϑ.1⟩
      have hG₁_cont : ContinuousAt G₁ 0 :=
        (Continuous.continuousAt (by fun_prop)).log (by simp only [Real.cos_zero]; positivity)
      have heq0 : Φ 0 - G₁ 0 = Φ (ϑ / 2) - G₁ (ϑ / 2) := tendsto_nhds_unique
        (((continuousAt_ringPotential_of_sin_zero hϑ Real.sin_zero).sub hG₁_cont).tendsto.mono_left
          nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT hϑ.1)
          fun t ht ↦ (hconst t ht).symm))
      have hΦ0 : Φ 0 = Real.log (1 - Real.cos ϑ) := by
        dsimp only [Φ]; simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, sub_zero,
          intervalIntegral.integral_const, smul_eq_mul]; field_simp [Real.pi_ne_zero]
      have hG₁0 : G₁ 0 = Real.log (1 - Real.cos ϑ) := by
        dsimp only [G₁]; simp only [Real.cos_zero]; congr 1; ring
      linarith [hconst θ ⟨hθ.1, hlt⟩]
    · subst heq; dsimp only [Φ, G₁]
      have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
      have hae : ∀ᵐ varphi ∂volume, varphi ∈ uIoc 0 (2 * Real.pi) →
          Real.log (1 - Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ * Real.cos varphi) =
            Real.log (2 * Real.sin θ ^ 2) + 2 * Real.log (Real.sin (varphi / 2)) := by
        rw [ae_iff]; refine measure_mono_null (t := {2 * Real.pi}) ?_ volume_singleton
        intro varphi hnot; simp only [Set.mem_ofPred_eq, Classical.not_imp] at hnot
        rcases hnot with ⟨hmem, hneq⟩; rw [uIoc_of_le (by positivity)] at hmem
        by_contra hne2pi
        have hhalf : varphi / 2 ∈ Ioo (0 : ℝ) Real.pi :=
          ⟨by linarith [hmem.1], by have := lt_of_le_of_ne hmem.2 hne2pi; linarith⟩
        have hsin_half : 0 < Real.sin (varphi / 2) := Real.sin_pos_of_mem_Ioo hhalf
        have hcos_eq : Real.cos varphi = 1 - 2 * Real.sin (varphi / 2) ^ 2 := by
          have := Real.cos_two_mul (varphi / 2); have := Real.sin_sq_add_cos_sq (varphi / 2)
          rw [show 2 * (varphi / 2) = varphi by ring] at *; linarith
        have hid : 1 - Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ * Real.cos varphi =
            (2 * Real.sin θ ^ 2) * Real.sin (varphi / 2) ^ 2 := by
          rw [hcos_eq]; nlinarith [Real.sin_sq_add_cos_sq θ]
        apply hneq; rw [hid, Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
      rw [intervalIntegral.integral_congr_ae hae]
      have hint_half : IntervalIntegrable (fun varphi : ℝ ↦ Real.log (Real.sin (varphi / 2)))
          volume 0 (2 * Real.pi) := by
        have h1 := (intervalIntegrable_log_sin (a := 0) (b := Real.pi)).comp_mul_left
          (c := (1 : ℝ) / 2)
        rw [show (0 : ℝ) / ((1 : ℝ) / 2) = 0 by norm_num,
          show Real.pi / ((1 : ℝ) / 2) = 2 * Real.pi by ring] at h1
        simpa [div_eq_inv_mul] using h1
      rw [intervalIntegral.integral_add intervalIntegrable_const (hint_half.const_mul 2),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div (f := fun u ↦ Real.log (Real.sin u))
          (a := 0) (b := 2 * Real.pi) two_ne_zero,
        show (0 : ℝ) / 2 = 0 by norm_num, show 2 * Real.pi / 2 = Real.pi by ring,
        integral_log_sin_zero_pi]
      simp only [sub_zero, smul_eq_mul]
      have hprod_eq : (1 + Real.cos θ) * (1 - Real.cos θ) / 2 =
          (2 * Real.sin θ ^ 2) / 4 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      rw [hprod_eq, Real.log_div (by positivity) (by norm_num),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; field_simp [Real.pi_ne_zero]; ring
  · have hmid : (ϑ + Real.pi) / 2 ∈ Ioo ϑ Real.pi := ⟨by linarith [hϑ.2], by linarith [hϑ.2]⟩
    have hdiff2 : ∀ s ∈ Ioo ϑ Real.pi, HasDerivAt (fun u ↦ Φ u - G₂ u) 0 s := by
      intro s hs
      have hs_ioo : s ∈ Ioo (0 : ℝ) Real.pi := ⟨lt_trans hϑ.1 hs.1, hs.2⟩
      have h1mc_s : 0 < 1 - Real.cos s := by linarith [cos_lt_one_of_mem_Ioo hs_ioo]
      have hdΦ : HasDerivAt Φ (Real.sin s / (1 - Real.cos s)) s := by
        have hd := hasDerivAt_ringPotential_of_ne hs_ioo hϑ hs.1.ne'
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hs.1.le))] at hd
        convert hd using 1; funext u; exact (hΦ_eq u).symm
      have hdG : HasDerivAt G₂ (Real.sin s / (1 - Real.cos s)) s := by
        have hposG : 0 < (1 - Real.cos s) * (1 + Real.cos ϑ) / 2 := by positivity
        have hlin : HasDerivAt (fun u : ℝ ↦ (1 - Real.cos u) * (1 + Real.cos ϑ) / 2)
            (Real.sin s * (1 + Real.cos ϑ) / 2) s := by
          have h1 := (((Real.hasDerivAt_cos s).const_sub (1 : ℝ)).mul_const
            (1 + Real.cos ϑ)).div_const 2
          convert h1 using 1; simp
        refine (hlin.log hposG.ne').congr_deriv ?_; field_simp [h1mc_s.ne', h1pc_ϑ.ne']
      exact (hdΦ.sub hdG).congr_deriv (by ring)
    have hconst : ∀ t ∈ Ioo ϑ Real.pi,
        Φ t - G₂ t = Φ ((ϑ + Real.pi) / 2) - G₂ ((ϑ + Real.pi) / 2) := fun t ht ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (f := fun u ↦ Φ u - G₂ u)
        (fun s hs ↦ (hdiff2 s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hdiff2 s hs).deriv) ht hmid
    have hG₂_cont : ContinuousAt G₂ Real.pi :=
      (Continuous.continuousAt (by fun_prop)).log
        (by simp only [Real.cos_pi, sub_neg_eq_add]; positivity)
    have heqpi : Φ Real.pi - G₂ Real.pi = Φ ((ϑ + Real.pi) / 2) - G₂ ((ϑ + Real.pi) / 2) :=
      tendsto_nhds_unique
        (((continuousAt_ringPotential_of_sin_zero hϑ Real.sin_pi).sub hG₂_cont).tendsto.mono_left
          nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (Filter.Eventually.mono (Ioo_mem_nhdsLT hϑ.2)
          fun t ht ↦ (hconst t ht).symm))
    have hΦpi : Φ Real.pi = Real.log (1 + Real.cos ϑ) := by
      dsimp only [Φ]; simp only [Real.cos_pi, neg_one_mul, sub_neg_eq_add, Real.sin_pi, zero_mul,
        sub_zero, intervalIntegral.integral_const, smul_eq_mul]; field_simp [Real.pi_ne_zero]
    have hG₂pi : G₂ Real.pi = Real.log (1 + Real.cos ϑ) := by
      dsimp only [G₂]; simp only [Real.cos_pi, sub_neg_eq_add]; congr 1; ring
    linarith [hconst θ ⟨not_le.mp hle, hθ.2⟩]

/-- Exact ring logarithmic potential integral on `S₂` for arbitrary test-particle azimuth
`φ : ℝ` (`θ, ϑ ∈ (0, π)`):
`(1 / (2π)) ∫_0^{2π} ln(1 - r̂(θ, φ) · ŝ(ϑ, varphi)) dvarphi` equals
`ln((1 + cos θ)(1 - cos ϑ) / 2)` for `θ ≤ ϑ` and `ln((1 - cos θ)(1 + cos ϑ) / 2)` for `θ > ϑ`. -/
theorem ringPotentialIntegralS2_azimuth {θ ϑ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (hϑ : ϑ ∈ Ioo (0 : ℝ) Real.pi) (φ : ℝ) :
    (1 / (2 * Real.pi)) *
        ∫ varphi in (0 : ℝ)..(2 * Real.pi),
          Real.log (1 - inner ℝ (unitVecS2 θ φ) (unitVecS2 ϑ varphi)) =
      if θ ≤ ϑ then Real.log ((1 + Real.cos θ) * (1 - Real.cos ϑ) / 2)
      else Real.log ((1 - Real.cos θ) * (1 + Real.cos ϑ) / 2) := by
  let g (u : ℝ) : ℝ :=
    Real.log (1 - Real.cos θ * Real.cos ϑ - Real.sin θ * Real.sin ϑ * Real.cos u)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun u ↦ by
    simp [g, Real.cos_add_two_pi]
  have h1 : (∫ varphi in (0 : ℝ)..(2 * Real.pi),
      Real.log (1 - inner ℝ (unitVecS2 θ φ) (unitVecS2 ϑ varphi))) =
      ∫ varphi in (0 : ℝ)..(2 * Real.pi), g (varphi - φ) := by
    congr 1
    funext varphi
    dsimp only [g]
    rw [inner_unitVecS2_eq_sphericalCos, SphericalHarmonic.sphericalCos_def,
      ← Real.cos_neg (φ - varphi), neg_sub]
    ring_nf
  have h2 : (∫ varphi in (0 : ℝ)..(2 * Real.pi), g (varphi - φ)) =
      ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by
    rw [intervalIntegral.integral_comp_sub_right g φ (a := 0) (b := 2 * Real.pi),
      show (0 : ℝ) - φ = -φ by ring, show 2 * Real.pi - φ = -φ + 2 * Real.pi by ring,
      hg_per.intervalIntegral_add_eq (-φ) 0, zero_add]
  have h3 : (∫ u in (0 : ℝ)..(2 * Real.pi), g u) =
      ∫ varphi in (0 : ℝ)..(2 * Real.pi),
        Real.log (1 - inner ℝ (unitVecS2 θ 0) (unitVecS2 ϑ varphi)) := by
    congr 1
    funext varphi
    dsimp only [g]
    rw [inner_unitVecS2_eq_sphericalCos, SphericalHarmonic.sphericalCos_def, zero_sub, Real.cos_neg]
    ring_nf
  rw [h1, h2, h3]
  exact ringPotentialIntegralS2 hθ hϑ

/-! ### Dimensionless Polar Force and Faraday Pole Superposition -/

/-- Heaviside step function `Heaviside(x) = 1` for `0 < x` and `0` for `x ≤ 0`. -/
@[expose] def heaviside (x : ℝ) : ℝ := if 0 < x then 1 else 0

/-- Definitional unfolding of `heaviside`. -/
theorem heaviside_def (x : ℝ) : heaviside x = if 0 < x then 1 else 0 := rfl

@[simp, grind =] theorem heaviside_of_pos {x : ℝ} (hx : 0 < x) : heaviside x = 1 :=
  ite_eq_left_iff.mpr (fun h ↦ absurd hx h)

@[simp, grind =] theorem heaviside_of_nonpos {x : ℝ} (hx : x ≤ 0) : heaviside x = 0 :=
  ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hx))

/-- Eq. (21): Dimensionless polar force `f(θ, ϑ) = 2π R F_θ / (κ m M)` exerted on a test mass at
colatitude `θ` by a uniform ring of mass at colatitude `ϑ` on `S₂(R)`:
`f(θ, ϑ) = 2π (Heaviside(ϑ - θ) / (1 + cos θ) - Heaviside(θ - ϑ) / (1 - cos θ)) sin θ`. -/
@[expose] def ringPolarForceS2 (θ ϑ : ℝ) : ℝ :=
  2 * Real.pi * ((1 / (1 + Real.cos θ)) * heaviside (ϑ - θ) -
    (1 / (1 - Real.cos θ)) * heaviside (θ - ϑ)) * Real.sin θ

/-- Definitional unfolding of `ringPolarForceS2`. -/
theorem ringPolarForceS2_def (θ ϑ : ℝ) :
    ringPolarForceS2 θ ϑ = 2 * Real.pi * ((1 / (1 + Real.cos θ)) * heaviside (ϑ - θ) -
      (1 / (1 - Real.cos θ)) * heaviside (θ - ϑ)) * Real.sin θ := rfl

/-- Eq. (21) derivation from the ring logarithmic potential: for `θ, ϑ ∈ (0, π)` with `θ ≠ ϑ`,
`f(θ, ϑ) = -∂_θ (∫_0^{2π} ln(1 - r̂(θ, 0) · ŝ(ϑ, varphi)) dvarphi)`. -/
theorem ringPolarForceS2_eq_neg_deriv {θ ϑ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (hϑ : ϑ ∈ Ioo (0 : ℝ) Real.pi) (hne : θ ≠ ϑ) :
    ringPolarForceS2 θ ϑ =
      -deriv (fun t ↦ ∫ varphi in (0 : ℝ)..(2 * Real.pi),
        Real.log (1 - inner ℝ (unitVecS2 t 0) (unitVecS2 ϑ varphi))) θ := by
  have hd := (hasDerivAt_ringPotential_of_ne hθ hϑ hne).const_mul (2 * Real.pi)
  have hcongr : (fun t ↦ (2 * Real.pi) * ((1 / (2 * Real.pi)) *
      ∫ varphi in (0 : ℝ)..(2 * Real.pi),
        Real.log (1 - inner ℝ (unitVecS2 t 0) (unitVecS2 ϑ varphi)))) =
      fun t ↦ ∫ varphi in (0 : ℝ)..(2 * Real.pi),
        Real.log (1 - inner ℝ (unitVecS2 t 0) (unitVecS2 ϑ varphi)) := by
    ext t; field_simp [Real.pi_ne_zero]
  rw [hcongr] at hd; rw [ringPolarForceS2_def, hd.deriv]
  by_cases hlt : θ < ϑ
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), heaviside_of_pos (sub_pos.mpr hlt),
      heaviside_of_nonpos (sub_nonpos.mpr hlt.le)]; ring
  · have hgt : ϑ < θ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
      heaviside_of_nonpos (sub_nonpos.mpr hgt.le), heaviside_of_pos (sub_pos.mpr hgt)]; ring

/-- Eq. (20)–(21) direct integral-of-derivative identity for arbitrary azimuth `φ : ℝ`:
for `θ, ϑ ∈ (0, π)` with `θ ≠ ϑ`,
`f(θ, ϑ) = -∫_0^{2π} ∂_θ ln(1 - r̂(θ, φ) · ŝ(ϑ, varphi)) dvarphi`. -/
theorem ringPolarForceS2_eq_neg_integral_deriv {θ ϑ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (hϑ : ϑ ∈ Ioo (0 : ℝ) Real.pi) (hne : θ ≠ ϑ) (φ : ℝ) :
    ringPolarForceS2 θ ϑ =
      -(∫ varphi in (0 : ℝ)..(2 * Real.pi),
        deriv (fun t ↦ Real.log (1 - inner ℝ (unitVecS2 t φ) (unitVecS2 ϑ varphi))) θ) := by
  let F' (u : ℝ) : ℝ :=
    (Real.sin θ * Real.cos ϑ - Real.cos θ * Real.sin ϑ * Real.cos u) /
      (1 - Real.cos θ * Real.cos ϑ - Real.sin θ * Real.sin ϑ * Real.cos u)
  have hF'_per : Function.Periodic F' (2 * Real.pi) := fun u ↦ by
    simp [F', Real.cos_add_two_pi]
  have hderiv : ∀ varphi : ℝ,
      deriv (fun t ↦ Real.log (1 - inner ℝ (unitVecS2 t φ) (unitVecS2 ϑ varphi))) θ =
        F' (varphi - φ) := by
    intro varphi
    have hcongr : (fun t ↦ Real.log (1 - inner ℝ (unitVecS2 t φ) (unitVecS2 ϑ varphi))) =
        fun t ↦ Real.log
          (1 - Real.cos t * Real.cos ϑ - Real.sin t * Real.sin ϑ * Real.cos (varphi - φ)) := by
      ext t
      rw [inner_unitVecS2_eq_sphericalCos, SphericalHarmonic.sphericalCos_def,
      ← Real.cos_neg (φ - varphi), neg_sub]
      ring_nf
    rw [hcongr]
    have hpos := one_sub_cos_mul_cos_sub_sin_mul_sin_pos hθ hϑ hne (varphi - φ)
    have hinner : HasDerivAt
        (fun t : ℝ ↦ 1 - Real.cos t * Real.cos ϑ - Real.sin t * Real.sin ϑ * Real.cos (varphi - φ))
        (Real.sin θ * Real.cos ϑ - Real.cos θ * Real.sin ϑ * Real.cos (varphi - φ)) θ := by
      have h1 := ((Real.hasDerivAt_cos θ).mul_const (Real.cos ϑ)).const_sub (1 : ℝ)
      have h2 := ((Real.hasDerivAt_sin θ).mul_const (Real.sin ϑ)).mul_const (Real.cos (varphi - φ))
      convert h1.sub h2 using 1
      simp
    exact (hinner.log hpos.ne').deriv
  simp_rw [hderiv]
  have hint_shift : (∫ varphi in (0 : ℝ)..(2 * Real.pi), F' (varphi - φ)) =
      ∫ u in (0 : ℝ)..(2 * Real.pi), F' u := by
    rw [intervalIntegral.integral_comp_sub_right F' φ (a := 0) (b := 2 * Real.pi),
      show (0 : ℝ) - φ = -φ by ring, show 2 * Real.pi - φ = -φ + 2 * Real.pi by ring,
      hF'_per.intervalIntegral_add_eq (-φ) 0, zero_add]
  have hint_val : (∫ u in (0 : ℝ)..(2 * Real.pi), F' u) =
      2 * Real.pi * (if θ < ϑ then -Real.sin θ / (1 + Real.cos θ)
        else Real.sin θ / (1 - Real.cos θ)) := by
    have h1 := congr_arg (fun y : ℝ ↦ (2 * Real.pi) * y) (integral_polarForce_integrand hθ hϑ hne)
    dsimp only [F']
    have hpi : (2 * Real.pi) * ((1 / (2 * Real.pi)) *
        ∫ varphi in (0 : ℝ)..(2 * Real.pi), F' varphi) =
        ∫ varphi in (0 : ℝ)..(2 * Real.pi), F' varphi := by
      field_simp [Real.pi_ne_zero]
    rw [← hpi]
    exact h1
  rw [hint_shift, hint_val, ringPolarForceS2_def]
  by_cases hlt : θ < ϑ
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), heaviside_of_pos (sub_pos.mpr hlt),
      heaviside_of_nonpos (sub_nonpos.mpr hlt.le)]
    ring
  · have hgt : ϑ < θ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
      heaviside_of_nonpos (sub_nonpos.mpr hgt.le), heaviside_of_pos (sub_pos.mpr hgt)]
    ring

/-- Point-mass limit at the north pole (`ϑ = 0`): for `θ ∈ (0, π)`,
`f(θ, 0) = 2π sin θ / (cos θ - 1)`. -/
theorem ringPolarForceS2_zero {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    ringPolarForceS2 θ 0 = 2 * Real.pi * (Real.sin θ / (Real.cos θ - 1)) := by
  have h1mc : 1 - Real.cos θ ≠ 0 := by linarith [cos_lt_one_of_mem_Ioo hθ]
  have hcm1 : Real.cos θ - 1 ≠ 0 := by linarith [cos_lt_one_of_mem_Ioo hθ]
  rw [ringPolarForceS2_def, heaviside_of_nonpos (by linarith [hθ.1]),
    heaviside_of_pos (by linarith [hθ.1])]; field_simp [h1mc, hcm1]; ring

/-- Point-mass limit at the south pole (`ϑ = π`): for `θ ∈ (0, π)`,
`f(θ, π) = 2π sin θ / (cos θ + 1)`. -/
theorem ringPolarForceS2_pi {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    ringPolarForceS2 θ Real.pi = 2 * Real.pi * (Real.sin θ / (Real.cos θ + 1)) := by
  rw [ringPolarForceS2_def, heaviside_of_pos (by linarith [hθ.2]),
    heaviside_of_nonpos (by linarith [hθ.2])]; ring

/-- Repaired Eq. (22) (matching Figures 2–3): for `θ ∈ (0, π)` and `θ ≠ ϑ`,
`f(θ, ϑ) = f(θ, π) Heaviside(ϑ - θ) + f(θ, 0) Heaviside(θ - ϑ)`. -/
theorem ringPolarForceS2_eq_pole_superposition {θ ϑ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (hne : θ ≠ ϑ) :
    ringPolarForceS2 θ ϑ = ringPolarForceS2 θ Real.pi * heaviside (ϑ - θ) +
      ringPolarForceS2 θ 0 * heaviside (θ - ϑ) := by
  have h1mc : 1 - Real.cos θ ≠ 0 := by linarith [cos_lt_one_of_mem_Ioo hθ]
  have hcm1 : Real.cos θ - 1 ≠ 0 := by linarith [cos_lt_one_of_mem_Ioo hθ]
  rw [ringPolarForceS2_def, ringPolarForceS2_pi hθ, ringPolarForceS2_zero hθ]
  by_cases hlt : θ < ϑ
  · rw [heaviside_of_pos (sub_pos.mpr hlt), heaviside_of_nonpos (sub_nonpos.mpr hlt.le)]; ring
  · have hgt : ϑ < θ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    rw [heaviside_of_nonpos (sub_nonpos.mpr hgt.le), heaviside_of_pos (sub_pos.mpr hgt)]
    field_simp [h1mc, hcm1]; ring

/-- Left-hand limit of `f(θ, ϑ)` as `θ → ϑ⁻` (`ϑ ∈ (0, π)`):
`lim_{θ → ϑ⁻} f(θ, ϑ) = 2π sin ϑ / (1 + cos ϑ)`. -/
theorem tendsto_ringPolarForceS2_nhdsLT {ϑ : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) Real.pi) :
    Tendsto (fun θ ↦ ringPolarForceS2 θ ϑ) (𝓝[<] ϑ)
      (𝓝 (2 * Real.pi * Real.sin ϑ / (1 + Real.cos ϑ))) := by
  have hev : (fun θ ↦ ringPolarForceS2 θ ϑ) =ᶠ[𝓝[<] ϑ]
      fun θ ↦ 2 * Real.pi * Real.sin θ / (1 + Real.cos θ) := by
    filter_upwards [Ioo_mem_nhdsLT hϑ.1] with θ hθ
    rw [ringPolarForceS2_def, heaviside_of_pos (sub_pos.mpr hθ.2),
      heaviside_of_nonpos (sub_nonpos.mpr hθ.2.le)]; ring
  have h1pc : 1 + Real.cos ϑ ≠ 0 := by linarith [neg_one_lt_cos_of_mem_Ioo hϑ]
  exact (Filter.tendsto_congr' hev).mpr (((Real.continuous_sin.continuousAt.const_mul _).div
    (Real.continuous_cos.continuousAt.const_add 1) h1pc).tendsto.mono_left nhdsWithin_le_nhds)

/-- Right-hand limit of `f(θ, ϑ)` as `θ → ϑ⁺` (`ϑ ∈ (0, π)`):
`lim_{θ → ϑ⁺} f(θ, ϑ) = -2π sin ϑ / (1 - cos ϑ)`. -/
theorem tendsto_ringPolarForceS2_nhdsGT {ϑ : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) Real.pi) :
    Tendsto (fun θ ↦ ringPolarForceS2 θ ϑ) (𝓝[>] ϑ)
      (𝓝 (-(2 * Real.pi * Real.sin ϑ / (1 - Real.cos ϑ)))) := by
  have hev : (fun θ ↦ ringPolarForceS2 θ ϑ) =ᶠ[𝓝[>] ϑ]
      fun θ ↦ -(2 * Real.pi * Real.sin θ / (1 - Real.cos θ)) := by
    filter_upwards [Ioo_mem_nhdsGT hϑ.2] with θ hθ
    rw [ringPolarForceS2_def, heaviside_of_nonpos (sub_nonpos.mpr hθ.1.le),
      heaviside_of_pos (sub_pos.mpr hθ.1)]; ring
  have h1mc : 1 - Real.cos ϑ ≠ 0 := by linarith [cos_lt_one_of_mem_Ioo hϑ]
  have hcont : ContinuousAt (fun θ ↦ -(2 * Real.pi * Real.sin θ / (1 - Real.cos θ))) ϑ :=
    ((Real.continuous_sin.continuousAt.const_mul _).div
      (Real.continuous_cos.continuousAt.const_sub 1) h1mc).neg
  exact (Filter.tendsto_congr' hev).mpr (hcont.tendsto.mono_left nhdsWithin_le_nhds)

/-- Jump discontinuity (line 427) of `f(θ, ϑ)` across the ring colatitude `ϑ ∈ (0, π)`:
there exist left- and right-hand limits `L_minus` and `L_plus` of `θ ↦ f(θ, ϑ)` at `ϑ` with
`L_minus - L_plus = 4π / sin ϑ`. -/
theorem ringPolarForceS2_jump {ϑ : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) Real.pi) :
    ∃ L_minus L_plus : ℝ,
      Tendsto (fun θ ↦ ringPolarForceS2 θ ϑ) (𝓝[<] ϑ) (𝓝 L_minus) ∧
      Tendsto (fun θ ↦ ringPolarForceS2 θ ϑ) (𝓝[>] ϑ) (𝓝 L_plus) ∧
      L_minus - L_plus = 4 * Real.pi / Real.sin ϑ := by
  refine ⟨2 * Real.pi * Real.sin ϑ / (1 + Real.cos ϑ),
    -(2 * Real.pi * Real.sin ϑ / (1 - Real.cos ϑ)),
    tendsto_ringPolarForceS2_nhdsLT hϑ, tendsto_ringPolarForceS2_nhdsGT hϑ, ?_⟩
  have hsin : Real.sin ϑ ≠ 0 := (Real.sin_pos_of_mem_Ioo hϑ).ne'
  have h1pc : 1 + Real.cos ϑ ≠ 0 := by linarith [neg_one_lt_cos_of_mem_Ioo hϑ]
  have h1mc : 1 - Real.cos ϑ ≠ 0 := by linarith [cos_lt_one_of_mem_Ioo hϑ]
  field_simp [Real.pi_ne_zero, hsin, h1pc, h1mc]
  nlinarith [Real.sin_sq_add_cos_sq ϑ]

/-- Figure 2 (`testfig2.pdf`): equatorial ring (`ϑ = π / 2`) pole superposition
`f(θ, π / 2) = f(θ, π) Heaviside(π / 2 - θ) + f(θ, 0) Heaviside(θ - π / 2)` (`θ ∈ (0, π)`). -/
theorem ringPolarForceS2_equator {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) (hne : θ ≠ Real.pi / 2) :
    ringPolarForceS2 θ (Real.pi / 2) = ringPolarForceS2 θ Real.pi * heaviside (Real.pi / 2 - θ) +
      ringPolarForceS2 θ 0 * heaviside (θ - Real.pi / 2) :=
  ringPolarForceS2_eq_pole_superposition hθ hne

/-- Colatitude `ϑ_Cancer = π / 2 - (23° 26' 10.8'')` of the Tropic of Cancer (`23.43633...° N`,
lines 420–425 and Figure 3 `testfig3.pdf`). -/
@[expose] def tropicOfCancerColatitude : ℝ :=
  Real.pi / 2 - (23 + 26 / 60 + 10.8 / 3600) * (Real.pi / 180)

/-- Definitional unfolding of `tropicOfCancerColatitude`. -/
theorem tropicOfCancerColatitude_def :
    tropicOfCancerColatitude = Real.pi / 2 - (23 + 26 / 60 + 10.8 / 3600) * (Real.pi / 180) := rfl

/-- The Tropic of Cancer colatitude lies strictly in `(0, π)`. -/
theorem tropicOfCancerColatitude_mem_Ioo : tropicOfCancerColatitude ∈ Ioo (0 : ℝ) Real.pi := by
  rw [tropicOfCancerColatitude_def]; constructor <;> nlinarith [Real.pi_pos]

/-- Figure 3 (`testfig3.pdf`): Tropic of Cancer ring pole superposition
`f(θ, ϑ_Cancer) = f(θ, π) Heaviside(ϑ_Cancer - θ) + f(θ, 0) Heaviside(θ - ϑ_Cancer)`. -/
theorem ringPolarForceS2_tropicOfCancer {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (hne : θ ≠ tropicOfCancerColatitude) :
    ringPolarForceS2 θ tropicOfCancerColatitude =
      ringPolarForceS2 θ Real.pi * heaviside (tropicOfCancerColatitude - θ) +
        ringPolarForceS2 θ 0 * heaviside (θ - tropicOfCancerColatitude) :=
  ringPolarForceS2_eq_pole_superposition hθ hne

end Papers.arxiv_2211_08236
