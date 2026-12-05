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

public import Papers.arxiv_2206_09510.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Evolutes in Inclination Coordinates and Concrete Curve Witnesses

Formalization of Section 1.4 (, `\eqref{cdot}`, `\eqref{EvoRad}`) and Section 1.5
concrete curve witnesses of Sergiy Koshkin and Ivan Rocha, *Caustics of light rays and Euler's
angle of inclination* (`arXiv:2206.09510v1`), together with bridges to the canonical Euclidean
invariants `EuclideanGeometry.planarUnitTangent`, `EuclideanGeometry.planarUnitNormal`,
`EuclideanGeometry.planarSignedCurvature`, and `EuclideanGeometry.planarEvolute` under standard
Lean axioms.

## Main declarations

- **Evolute in inclination coordinates (, `\eqref{cdot}`, `\eqref{EvoRad}`)**:
  `Papers.arxiv_2206_09510.evoluteCurve`,
  `Papers.arxiv_2206_09510.hasDerivWithinAt_evoluteCurve`,
  `Papers.arxiv_2206_09510.hasDerivAt_evoluteCurve_at`,
  `Papers.arxiv_2206_09510.hasDerivAt_evoluteCurve`,
  `Papers.arxiv_2206_09510.evolute_natural_velocity_of_frenet`,
  `Papers.arxiv_2206_09510.evolute_natural_velocity`,
  `Papers.arxiv_2206_09510.evolute_natural_velocity_of_signedArcLength`,
  `Papers.arxiv_2206_09510.hasDerivAt_evoluteCurve_unitTangent`,
  `Papers.arxiv_2206_09510.evolute_inclination_param_of_hasDerivAt`,
  `Papers.arxiv_2206_09510.evolute_inclination_param`,
  `Papers.arxiv_2206_09510.evolute_inclination_paramOn`,
  `Papers.arxiv_2206_09510.signedArcLength_evolute`,
  `Papers.arxiv_2206_09510.signedArcLength_evolute_on_Ioo`,
  `Papers.arxiv_2206_09510.evoluteRadius_eq_mul_natural`,
  `Papers.arxiv_2206_09510.evoluteCurve_similarityIsometry`,
  `Papers.arxiv_2206_09510.evoluteCurve_planarRot`.
- **Bridges to `EuclideanGeometry` planar curve invariants**:
  `Papers.arxiv_2206_09510.planarUnitTangent_eq_of_pos`,
  `Papers.arxiv_2206_09510.planarUnitNormal_eq_of_pos`,
  `Papers.arxiv_2206_09510.planarSignedCurvature_eq_of_pos`,
  `Papers.arxiv_2206_09510.planarUnitTangent_eq_of_neg`,
  `Papers.arxiv_2206_09510.planarUnitNormal_eq_of_neg`,
  `Papers.arxiv_2206_09510.planarSignedCurvature_eq_of_neg`,
  `Papers.arxiv_2206_09510.planarEvolute_eq_evoluteCurve`,
  `Papers.arxiv_2206_09510.planarEvolute_eq_evoluteCurve_of_isInclinationParam`.
- **Concrete curve witnesses (circle and cycloid)**:
  `Papers.arxiv_2206_09510.circleCurve`,
  `Papers.arxiv_2206_09510.isInclinationParam_circleCurve`,
  `Papers.arxiv_2206_09510.signedArcLength_circleCurve`,
  `Papers.arxiv_2206_09510.reconstructCurve_circleCurve`,
  `Papers.arxiv_2206_09510.evoluteCurve_circleCurve`,
  `Papers.arxiv_2206_09510.planarEvolute_circleCurve`,
  `Papers.arxiv_2206_09510.cycloidCurve`,
  `Papers.arxiv_2206_09510.isInclinationParam_cycloidCurve`,
  `Papers.arxiv_2206_09510.signedArcLength_cycloidCurve`,
  `Papers.arxiv_2206_09510.reconstructCurve_cycloidCurve`,
  `Papers.arxiv_2206_09510.evoluteCurve_cycloidCurve`,
  `Papers.arxiv_2206_09510.isInclinationParam_evoluteCurve_cycloidCurve`,
  `Papers.arxiv_2206_09510.planarEvolute_cycloidCurve`.

## Source correspondence

- `main.tex` (, ll. 107–147):
  - Center of curvature and evolute `c = r + R N` (, l. 107): `evoluteCurve`.
  - Natural velocity `\dot{c} = \dot{R} N` (`\eqref{cdot}`, ll. 111–114):
    `evolute_natural_velocity_of_frenet`, `evolute_natural_velocity`,
    `evolute_natural_velocity_of_signedArcLength`.
  - Evolute inclination radius `R_1(\theta_1) = R'(\theta_1 - \pi / 2)` (`\eqref{EvoRad}`,
    ll. 125–129): `hasDerivAt_evoluteCurve_unitTangent`, `evolute_inclination_param`,
    `evolute_inclination_paramOn`, `signedArcLength_evolute`, `signedArcLength_evolute_on_Ioo`,
    `evoluteRadius_eq_mul_natural`.
  - Concrete circle and cycloid examples (`\eqref{Inc-Par}`, ll. 84, 141–147):
    `circleCurve`, `cycloidCurve`, `evoluteCurve_circleCurve`, `evoluteCurve_cycloidCurve`,
    `isInclinationParam_evoluteCurve_cycloidCurve`.

## Formalization Notes

None.
-/

public section

open Filter Topology EuclideanGeometry
open scoped Real InnerProductSpace

namespace Papers.arxiv_2206_09510

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Evolutes in Inclination Coordinates -/

section Evolutes

private lemma hasDerivAt_toLp_fin2 {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f s, g s]) (WithLp.toLp 2 ![f', g']) t := by
  have hfun : (fun s ↦ WithLp.toLp 2 ![f s, g s]) =
      fun s ↦ f s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hval : WithLp.toLp 2 ![f', g'] =
      f' • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        g' • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun, hval]; exact (hf.smul_const _).add (hg.smul_const _)

/-- The evolute (locus of centers of curvature) `c(θ) = r(θ) + R(θ) N(θ)` of a plane curve `r`
with signed radius of curvature `R` in inclination coordinates. -/
noncomputable def evoluteCurve (r : ℝ → ℝ²) (R : ℝ → ℝ) (θ : ℝ) : ℝ² :=
  r θ + R θ • unitNormal θ

/-- Definitional unfolding of `evoluteCurve`. -/
theorem evoluteCurve_def (r : ℝ → ℝ²) (R : ℝ → ℝ) (θ : ℝ) :
    evoluteCurve r R θ = r θ + R θ • unitNormal θ := by rfl

/-- Pointwise evaluation formula for `evoluteCurve`. -/
theorem evoluteCurve_apply (r : ℝ → ℝ²) (R : ℝ → ℝ) (θ : ℝ) :
    evoluteCurve r R θ = r θ + R θ • unitNormal θ := by rfl

@[simp, grind =]
theorem evoluteCurve_apply_zero (r : ℝ → ℝ²) (R : ℝ → ℝ) (θ : ℝ) :
    evoluteCurve r R θ 0 = r θ 0 - R θ * Real.sin θ := by
  simp [evoluteCurve_def, sub_eq_add_neg]

@[simp, grind =]
theorem evoluteCurve_apply_one (r : ℝ → ℝ²) (R : ℝ → ℝ) (θ : ℝ) :
    evoluteCurve r R θ 1 = r θ 1 + R θ * Real.cos θ := by
  simp [evoluteCurve_def]

/-- Derivative of `evoluteCurve r R` within a set `S` at `θ`: `c'(θ) = R'(θ) N(θ)`. -/
theorem hasDerivWithinAt_evoluteCurve {r : ℝ → ℝ²} {R : ℝ → ℝ} {S : Set ℝ} {θ R' : ℝ}
    (hr : HasDerivWithinAt r (R θ • unitTangent θ) S θ)
    (hR : HasDerivWithinAt R R' S θ) :
    HasDerivWithinAt (evoluteCurve r R) (R' • unitNormal θ) S θ := by
  have hfun : evoluteCurve r R = fun t ↦ r t + R t • unitNormal t :=
    funext (evoluteCurve_def r R)
  rw [hfun]
  have hprod : HasDerivWithinAt (fun t ↦ R t • unitNormal t)
      (R θ • (-unitTangent θ) + R' • unitNormal θ) S θ :=
    hR.smul (hasDerivAt_unitNormal θ).hasDerivWithinAt
  convert hr.add hprod using 1
  rw [smul_neg, ← neg_smul, ← add_assoc, ← add_smul, add_neg_cancel, zero_smul, zero_add]

/-- Pointwise derivative of `evoluteCurve r R` at `θ`: `c'(θ) = R'(θ) N(θ)`. -/
theorem hasDerivAt_evoluteCurve_at {r : ℝ → ℝ²} {R : ℝ → ℝ} {θ R' : ℝ}
    (hr : HasDerivAt r (R θ • unitTangent θ) θ) (hR : HasDerivAt R R' θ) :
    HasDerivAt (evoluteCurve r R) (R' • unitNormal θ) θ := by
  rw [← hasDerivWithinAt_univ] at hr hR ⊢
  exact hasDerivWithinAt_evoluteCurve hr hR

/-- Derivative of `evoluteCurve r R` at `θ` for a global inclination parametrization `r`. -/
theorem hasDerivAt_evoluteCurve {r : ℝ → ℝ²} {R : ℝ → ℝ} {θ R' : ℝ}
    (hr : IsInclinationParam r R) (hR : HasDerivAt R R' θ) :
    HasDerivAt (evoluteCurve r R) (R' • unitNormal θ) θ :=
  hasDerivAt_evoluteCurve_at (isInclinationParam_iff.mp hr θ) hR

/-- Natural-parameter velocity of the evolute from Frenet–Serret equations (`\eqref{cdot}`):
`dc/ds = (dR/ds) N`. -/
theorem evolute_natural_velocity_of_frenet {r_s N_s c_s : ℝ → ℝ²} {R_s : ℝ → ℝ}
    {T₀ : ℝ²} {s₀ R₀ Rdot : ℝ}
    (hr_s : HasDerivAt r_s T₀ s₀)
    (hN_s : HasDerivAt N_s (-(R₀⁻¹ • T₀)) s₀)
    (hR_s : HasDerivAt R_s Rdot s₀)
    (hR_s_eq : R_s s₀ = R₀)
    (hR₀ : R₀ ≠ 0)
    (hc_s : ∀ᶠ σ in 𝓝 s₀, c_s σ = r_s σ + R_s σ • N_s σ) :
    HasDerivAt c_s (Rdot • N_s s₀) s₀ := by
  have hd : HasDerivAt (fun σ ↦ r_s σ + R_s σ • N_s σ)
      (T₀ + (R_s s₀ • (-(R₀⁻¹ • T₀)) + Rdot • N_s s₀)) s₀ :=
    hr_s.add (hR_s.smul hN_s)
  refine (hd.congr_of_eventuallyEq hc_s).congr_deriv ?_
  rw [hR_s_eq, smul_neg, smul_smul, mul_inv_cancel₀ hR₀, one_smul, ← add_assoc, add_neg_cancel,
    zero_add]

/-- Natural-parameter velocity of the evolute along any regular natural parameter `s` with
`ds/dθ = R(θ) ≠ 0`. -/
theorem evolute_natural_velocity {r r_s T_s N_s c_s : ℝ → ℝ²} {R R_s s : ℝ → ℝ} {θ Rdot : ℝ}
    (hs : HasStrictDerivAt s (R θ) θ) (hR : R θ ≠ 0)
    (hr : HasDerivAt r (R θ • unitTangent θ) θ)
    (hR_s : HasDerivAt R_s Rdot (s θ))
    (hR_s_eq : R_s (s θ) = R θ)
    (hr_s : ∀ᶠ u in 𝓝 θ, r_s (s u) = r u)
    (hT_s : ∀ᶠ u in 𝓝 θ, T_s (s u) = unitTangent u)
    (hN_s : ∀ᶠ u in 𝓝 θ, N_s (s u) = unitNormal u)
    (hc_s : ∀ᶠ σ in 𝓝 (s θ), c_s σ = r_s σ + R_s σ • N_s σ) :
    HasDerivAt c_s (Rdot • N_s (s θ)) (s θ) := by
  obtain ⟨h1, _, h3⟩ := frenet_serret_equations hs hR hr hr_s hT_s hN_s
  exact evolute_natural_velocity_of_frenet h1 h3 hR_s hR_s_eq hR hc_s

/-- Canonical natural-parameter velocity of the evolute along the local inverse `g` of
`signedArcLength R θ₀` at `θ` where `R θ ≠ 0`: `d(evoluteCurve r R ∘ g)/ds =
  (R'(θ)/R(θ)) N_s(s)`. -/
theorem evolute_natural_velocity_of_signedArcLength {r : ℝ → ℝ²} {R : ℝ → ℝ}
    (hr : IsInclinationParam r R) (hR_cont : Continuous R) (θ₀ : ℝ)
    {θ R' : ℝ} (hR : R θ ≠ 0) (hR' : HasDerivAt R R' θ) :
    let s := signedArcLength R θ₀
    let g := HasStrictFDerivAt.localInverse _ _ _
      (HasStrictDerivAt.hasStrictFDerivAt_equiv
        (hasStrictDerivAt_signedArcLength hR_cont θ₀ θ) hR)
    let c_s := evoluteCurve r R ∘ g
    let N_s := unitNormal ∘ g
    HasDerivAt c_s ((R' / R θ) • N_s (s θ)) (s θ) := by
  dsimp only
  have hs : HasStrictDerivAt (signedArcLength R θ₀) (R θ) θ :=
    hasStrictDerivAt_signedArcLength hR_cont θ₀ θ
  set g := (hs.hasStrictFDerivAt_equiv hR).localInverse
  set s₀ := signedArcLength R θ₀ θ
  have hg_at : g s₀ = θ := (hs.hasStrictFDerivAt_equiv hR).localInverse_apply_image
  have hs' : HasDerivAt (signedArcLength R θ₀) (R θ) (g s₀) := by
    rw [hg_at]
    exact hs.hasDerivAt
  have hg_deriv : HasDerivAt g (R θ)⁻¹ s₀ :=
    hs'.of_local_left_inverse (hs.hasStrictFDerivAt_equiv hR).localInverse_continuousAt hR
      (hs.hasStrictFDerivAt_equiv hR).eventually_right_inverse
  have hc : HasDerivAt (evoluteCurve r R) (R' • unitNormal θ) θ :=
    hasDerivAt_evoluteCurve hr hR'
  have hcomp := hc.scomp_of_eq s₀ hg_deriv hg_at.symm
  refine hcomp.congr_deriv ?_
  rw [Function.comp_apply, hg_at, smul_smul, div_eq_mul_inv, mul_comm]

/-- Derivative of `evoluteCurve r R` expressed in terms of the shifted unit tangent
`unitTangent (θ + π / 2)`. -/
theorem hasDerivAt_evoluteCurve_unitTangent {r : ℝ → ℝ²} {R : ℝ → ℝ} {θ R' : ℝ}
    (hr : IsInclinationParam r R) (hR : HasDerivAt R R' θ) :
    HasDerivAt (evoluteCurve r R) (R' • unitTangent (θ + π / 2)) θ := by
  rw [← unitNormal_eq_unitTangent_add_pi_div_two]
  exact hasDerivAt_evoluteCurve hr hR

/-- Pointwise inclination derivative of the angle-shifted evolute
`θ₁ ↦ evoluteCurve r R (θ₁ - π / 2)` at `θ₁`. -/
theorem evolute_inclination_param_of_hasDerivAt {r : ℝ → ℝ²} {R : ℝ → ℝ} {θ₁ R' : ℝ}
    (hr : HasDerivAt r (R (θ₁ - π / 2) • unitTangent (θ₁ - π / 2)) (θ₁ - π / 2))
    (hR : HasDerivAt R R' (θ₁ - π / 2)) :
    HasDerivAt (fun t ↦ evoluteCurve r R (t - π / 2)) (R' • unitTangent θ₁) θ₁ := by
  have hshift : HasDerivAt (fun t : ℝ ↦ t - π / 2) 1 θ₁ := by
    simpa using (hasDerivAt_id θ₁).sub_const (π / 2)
  have hc : HasDerivAt (evoluteCurve r R) (R' • unitNormal (θ₁ - π / 2)) (θ₁ - π / 2) :=
    hasDerivAt_evoluteCurve_at hr hR
  refine (hc.scomp θ₁ hshift).congr_deriv ?_
  rw [one_smul, unitNormal_eq_unitTangent_add_pi_div_two, sub_add_cancel]

/-- Euler's evolute inclination theorem (`\eqref{EvoRad}`): if `r` is globally parametrized by
inclination with differentiable radius of curvature `R`, then `θ₁ ↦ evoluteCurve r R (θ₁ - π / 2)`
is parametrized by inclination with signed radius of curvature `R₁(θ₁) = R'(θ₁ - π / 2)`. -/
theorem evolute_inclination_param {r : ℝ → ℝ²} {R R' : ℝ → ℝ}
    (hr : IsInclinationParam r R) (hR : ∀ θ, HasDerivAt R (R' θ) θ) :
    IsInclinationParam (fun θ₁ ↦ evoluteCurve r R (θ₁ - π / 2))
      (fun θ₁ ↦ R' (θ₁ - π / 2)) :=
  isInclinationParam_iff.mpr fun θ₁ ↦
    evolute_inclination_param_of_hasDerivAt (isInclinationParam_iff.mp hr (θ₁ - π / 2))
      (hR (θ₁ - π / 2))

/-- Restricted evolute inclination parametrization on `{θ₁ | θ₁ - π / 2 ∈ S}` from an inclination
parametrization on `S`. -/
theorem evolute_inclination_paramOn {S : Set ℝ} {r : ℝ → ℝ²} {R R' : ℝ → ℝ}
    (hr : IsInclinationParamOn S r R) (hR : ∀ θ ∈ S, HasDerivWithinAt R (R' θ) S θ) :
    IsInclinationParamOn {θ₁ | θ₁ - π / 2 ∈ S}
      (fun θ₁ ↦ evoluteCurve r R (θ₁ - π / 2)) (fun θ₁ ↦ R' (θ₁ - π / 2)) := by
  refine isInclinationParamOn_iff.mpr fun θ₁ hθ₁ ↦ ?_
  have hmaps : Set.MapsTo (fun t : ℝ ↦ t - π / 2) {t | t - π / 2 ∈ S} S :=
    fun _ ht ↦ ht
  have hshift : HasDerivWithinAt (fun t : ℝ ↦ t - π / 2) 1 {t | t - π / 2 ∈ S} θ₁ := by
    simpa using ((hasDerivAt_id θ₁).sub_const (π / 2)).hasDerivWithinAt
  have hc := hasDerivWithinAt_evoluteCurve
    (isInclinationParamOn_iff.mp hr (θ₁ - π / 2) hθ₁) (hR (θ₁ - π / 2) hθ₁)
  refine (hc.scomp θ₁ hshift hmaps).congr_deriv ?_
  rw [one_smul, unitNormal_eq_unitTangent_add_pi_div_two, sub_add_cancel]

/-- Global signed arc length of the evolute equals the increment of the radius of curvature:
`s₁(θ + π / 2) = R(θ) - R(θ₀)`. -/
theorem signedArcLength_evolute {R R' : ℝ → ℝ}
    (hR : ∀ u, HasDerivAt R (R' u) u) (hR'_cont : Continuous R') (θ₀ θ : ℝ) :
    signedArcLength (fun θ₁ ↦ R' (θ₁ - π / 2)) (θ₀ + π / 2) (θ + π / 2) = R θ - R θ₀ := by
  rw [signedArcLength_def, intervalIntegral.integral_comp_sub_right R' (π / 2),
    add_sub_cancel_right, add_sub_cancel_right]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hR u)
    (hR'_cont.intervalIntegrable θ₀ θ)

/-- Local signed arc length of the evolute on an open interval `Ioo a b` equals `R(θ) - R(θ₀)`. -/
theorem signedArcLength_evolute_on_Ioo {R R' : ℝ → ℝ} {a b θ₀ θ : ℝ}
    (hθ₀ : θ₀ ∈ Set.Ioo a b) (hθ : θ ∈ Set.Ioo a b)
    (hR : ∀ t ∈ Set.Ioo a b, HasDerivAt R (R' t) t) (hR'_cont : ContinuousOn R' (Set.Ioo a b)) :
    signedArcLength (fun θ₁ ↦ R' (θ₁ - π / 2)) (θ₀ + π / 2) (θ + π / 2) = R θ - R θ₀ := by
  have hsub : Set.uIcc θ₀ θ ⊆ Set.Ioo a b := Set.ordConnected_Ioo.uIcc_subset hθ₀ hθ
  rw [signedArcLength_def, intervalIntegral.integral_comp_sub_right R' (π / 2),
    add_sub_cancel_right, add_sub_cancel_right]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ hR u (hsub hu))
    (hR'_cont.mono hsub).intervalIntegrable

/-- Middle equality of `\eqref{EvoRad}`: `R(θ) * (dR_s/ds)(s(θ)) = R'(θ)`. -/
theorem evoluteRadius_eq_mul_natural {R R' R_s s : ℝ → ℝ} {θ Rdot : ℝ}
    (hs : HasDerivAt s (R θ) θ) (hR : HasDerivAt R (R' θ) θ)
    (hR_s : HasDerivAt R_s Rdot (s θ)) (hR_comp : ∀ᶠ u in 𝓝 θ, R_s (s u) = R u) :
    R θ * Rdot = R' θ := by
  have hcomp : HasDerivAt R (Rdot * R θ) θ :=
    (hR_s.comp θ hs).congr_of_eventuallyEq (Filter.EventuallyEq.symm hR_comp)
  rw [mul_comm]
  exact hcomp.unique hR

/-- Equivariance of `evoluteCurve` under `similarityIsometry s β` (`s ∈ {1, -1}`) and
reparametrization `θ ↦ s * (θ - β)`. -/
theorem evoluteCurve_similarityIsometry (r : ℝ → ℝ²) (R : ℝ → ℝ)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (β θ₁ : ℝ) :
    evoluteCurve (fun θ ↦ similarityIsometry s β (r ((s : ℝ) * (θ - β))))
      (fun θ ↦ R ((s : ℝ) * (θ - β))) θ₁ =
      similarityIsometry s β (evoluteCurve r R ((s : ℝ) * (θ₁ - β))) := by
  have hN : unitNormal θ₁ = similarityIsometry s β (unitNormal ((s : ℝ) * (θ₁ - β))) := by
    simpa [sub_add_cancel] using (similarityIsometry_unitNormal hs β (θ₁ - β)).symm
  rw [evoluteCurve_def, evoluteCurve_def, map_add, map_smul, hN]

/-- Equivariance of `evoluteCurve` under counterclockwise planar rotation `planarRot β`. -/
theorem evoluteCurve_planarRot (r : ℝ → ℝ²) (R : ℝ → ℝ) (β θ₁ : ℝ) :
    evoluteCurve (fun θ ↦ planarRot β (r (θ - β))) (fun θ ↦ R (θ - β)) θ₁ =
      planarRot β (evoluteCurve r R (θ₁ - β)) := by
  simpa only [similarityIsometry_one, Int.cast_one, one_mul] using
    evoluteCurve_similarityIsometry r R (Or.inl rfl) β θ₁

end Evolutes

/-! ### Section 2: Bridges to Canonical Euclidean Planar Curve Invariants -/

section PlanarCurveBridges

private lemma norm_deriv_eq_abs_of_vel {r : ℝ → ℝ²} {R : ℝ → ℝ} {θ : ℝ}
    (hvel : deriv r =ᶠ[𝓝 θ] fun t ↦ R t • unitTangent t) :
    ‖deriv r θ‖ = |R θ| := by
  rw [hvel.self_of_nhds, norm_smul, Real.norm_eq_abs, norm_unitTangent, mul_one]

private lemma planarCross_deriv_eq_sq {r : ℝ → ℝ²} {R : ℝ → ℝ} {θ R' : ℝ}
    (hvel : deriv r =ᶠ[𝓝 θ] fun t ↦ R t • unitTangent t) (hR' : HasDerivAt R R' θ) :
    planarCross (deriv r θ) (deriv (deriv r) θ) = R θ ^ 2 := by
  have hd1 : deriv r θ = R θ • unitTangent θ := hvel.self_of_nhds
  have hprod : HasDerivAt (fun t ↦ R t • unitTangent t)
      (R θ • unitNormal θ + R' • unitTangent θ) θ :=
    hR'.smul (hasDerivAt_unitTangent θ)
  have hd2 : deriv (deriv r) θ = R θ • unitNormal θ + R' • unitTangent θ := by
    rw [hvel.deriv_eq, hprod.deriv]
  rw [hd1, hd2, planarCross_add_right, planarCross_smul_left, planarCross_smul_right,
    planarCross_smul_left, planarCross_smul_right, planarCross_unitTangent_unitNormal,
    planarCross_self, mul_one, mul_zero, mul_zero, add_zero, sq]

/-- Where `R θ > 0`, `EuclideanGeometry.planarUnitTangent r θ` coincides with `unitTangent θ`. -/
theorem planarUnitTangent_eq_of_pos {r : ℝ → ℝ²} {R : ℝ → ℝ} {θ : ℝ}
    (hvel : deriv r =ᶠ[𝓝 θ] fun t ↦ R t • unitTangent t) (hR_pos : 0 < R θ) :
    planarUnitTangent r θ = unitTangent θ := by
  rw [planarUnitTangent_def, norm_deriv_eq_abs_of_vel hvel, abs_of_pos hR_pos,
    hvel.self_of_nhds, smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]

/-- Where `R θ > 0`, `EuclideanGeometry.planarUnitNormal r θ` coincides with `unitNormal θ`. -/
theorem planarUnitNormal_eq_of_pos {r : ℝ → ℝ²} {R : ℝ → ℝ} {θ : ℝ}
    (hvel : deriv r =ᶠ[𝓝 θ] fun t ↦ R t • unitTangent t) (hR_pos : 0 < R θ) :
    planarUnitNormal r θ = unitNormal θ := by
  rw [planarUnitNormal_def, planarUnitTangent_eq_of_pos hvel hR_pos, unitNormal_def]

/-- Where `R θ > 0`, `EuclideanGeometry.planarSignedCurvature r θ` equals `(R θ)⁻¹`. -/
theorem planarSignedCurvature_eq_of_pos {r : ℝ → ℝ²} {R R' : ℝ → ℝ} {θ : ℝ}
    (hvel : deriv r =ᶠ[𝓝 θ] fun t ↦ R t • unitTangent t)
    (hR' : HasDerivAt R (R' θ) θ) (hR_pos : 0 < R θ) :
    planarSignedCurvature r θ = (R θ)⁻¹ := by
  rw [planarSignedCurvature_def, planarCross_deriv_eq_sq hvel hR',
    norm_deriv_eq_abs_of_vel hvel, abs_of_pos hR_pos]
  field_simp [hR_pos.ne']

/-- Where `R θ < 0` (past a cusp), `EuclideanGeometry.planarUnitTangent r θ` reverses sign to
`-unitTangent θ`. -/
theorem planarUnitTangent_eq_of_neg {r : ℝ → ℝ²} {R : ℝ → ℝ} {θ : ℝ}
    (hvel : deriv r =ᶠ[𝓝 θ] fun t ↦ R t • unitTangent t) (hR_neg : R θ < 0) :
    planarUnitTangent r θ = -unitTangent θ := by
  rw [planarUnitTangent_def, norm_deriv_eq_abs_of_vel hvel, abs_of_neg hR_neg,
    hvel.self_of_nhds, smul_smul]
  have hmul : (-R θ)⁻¹ * R θ = -1 := by field_simp [hR_neg.ne]
  rw [hmul, neg_one_smul]

/-- Where `R θ < 0` (past a cusp), `EuclideanGeometry.planarUnitNormal r θ` reverses sign to
`-unitNormal θ`. -/
theorem planarUnitNormal_eq_of_neg {r : ℝ → ℝ²} {R : ℝ → ℝ} {θ : ℝ}
    (hvel : deriv r =ᶠ[𝓝 θ] fun t ↦ R t • unitTangent t) (hR_neg : R θ < 0) :
    planarUnitNormal r θ = -unitNormal θ := by
  rw [planarUnitNormal_def, planarUnitTangent_eq_of_neg hvel hR_neg, rot90_neg, unitNormal_def]

/-- Where `R θ < 0` (past a cusp), `EuclideanGeometry.planarSignedCurvature r θ` equals
`-(R θ)⁻¹`. -/
theorem planarSignedCurvature_eq_of_neg {r : ℝ → ℝ²} {R R' : ℝ → ℝ} {θ : ℝ}
    (hvel : deriv r =ᶠ[𝓝 θ] fun t ↦ R t • unitTangent t)
    (hR' : HasDerivAt R (R' θ) θ) (hR_neg : R θ < 0) :
    planarSignedCurvature r θ = -(R θ)⁻¹ := by
  rw [planarSignedCurvature_def, planarCross_deriv_eq_sq hvel hR',
    norm_deriv_eq_abs_of_vel hvel, abs_of_neg hR_neg]
  field_simp [hR_neg.ne]

/-- Universal bridge between `EuclideanGeometry.planarEvolute r θ` and `evoluteCurve r R θ`:
holds for all `θ : ℝ` regardless of the sign of `R θ` (including at cusps `R θ = 0`). -/
theorem planarEvolute_eq_evoluteCurve {r : ℝ → ℝ²} {R : ℝ → ℝ} {θ : ℝ}
    (hvel : deriv r =ᶠ[𝓝 θ] fun t ↦ R t • unitTangent t)
    (hR_diff : DifferentiableAt ℝ R θ) :
    planarEvolute r θ = evoluteCurve r R θ := by
  rcases lt_trichotomy (R θ) 0 with hneg | hzero | hpos
  · rw [planarEvolute_def, evoluteCurve_def,
      planarSignedCurvature_eq_of_neg hvel hR_diff.hasDerivAt hneg,
      planarUnitNormal_eq_of_neg hvel hneg, inv_neg, inv_inv, neg_smul, smul_neg, neg_neg]
  · rw [planarEvolute_def, evoluteCurve_def, planarSignedCurvature_def,
      norm_deriv_eq_abs_of_vel hvel, hzero, abs_zero]
    simp
  · rw [planarEvolute_def, evoluteCurve_def,
      planarSignedCurvature_eq_of_pos hvel hR_diff.hasDerivAt hpos,
      planarUnitNormal_eq_of_pos hvel hpos, inv_inv]

/-- Global inclination-parametrization bridge: `EuclideanGeometry.planarEvolute r θ` equals
`evoluteCurve r R θ` everywhere `R` is differentiable. -/
theorem planarEvolute_eq_evoluteCurve_of_isInclinationParam {r : ℝ → ℝ²} {R : ℝ → ℝ} {θ : ℝ}
    (hr : IsInclinationParam r R) (hR_diff : DifferentiableAt ℝ R θ) :
    planarEvolute r θ = evoluteCurve r R θ :=
  planarEvolute_eq_evoluteCurve
    (Filter.Eventually.of_forall fun t ↦ (isInclinationParam_iff.mp hr t).deriv) hR_diff

end PlanarCurveBridges

/-! ### Section 3: Concrete Curve Witnesses (Circle and Cycloid) -/

section ConcreteWitnesses

/-- Circle of signed radius of curvature `R₀` parametrized by inclination angle `θ`:
`θ ↦ (R₀ sin θ, -R₀ cos θ)`. -/
noncomputable def circleCurve (R₀ θ : ℝ) : ℝ² :=
  WithLp.toLp 2 ![R₀ * Real.sin θ, -(R₀ * Real.cos θ)]

/-- Definitional unfolding of `circleCurve`. -/
theorem circleCurve_def (R₀ θ : ℝ) :
    circleCurve R₀ θ = WithLp.toLp 2 ![R₀ * Real.sin θ, -(R₀ * Real.cos θ)] := by rfl

@[simp, grind =]
theorem circleCurve_apply_zero (R₀ θ : ℝ) : circleCurve R₀ θ 0 = R₀ * Real.sin θ := by
  simp [circleCurve_def]

@[simp, grind =]
theorem circleCurve_apply_one (R₀ θ : ℝ) : circleCurve R₀ θ 1 = -(R₀ * Real.cos θ) := by
  simp [circleCurve_def]

/-- `circleCurve R₀` is globally parametrized by inclination with constant radius `R₀`. -/
theorem isInclinationParam_circleCurve (R₀ : ℝ) :
    IsInclinationParam (circleCurve R₀) (fun _ ↦ R₀) := by
  refine isInclinationParam_iff.mpr fun θ ↦ ?_
  have hd0 : HasDerivAt (fun t ↦ R₀ * Real.sin t) (R₀ * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul R₀
  have hd1 : HasDerivAt (fun t ↦ -(R₀ * Real.cos t)) (R₀ * Real.sin θ) θ := by
    convert ((Real.hasDerivAt_cos θ).const_mul R₀).neg using 1
    ring
  have hfun : circleCurve R₀ = fun t ↦ WithLp.toLp 2 ![R₀ * Real.sin t, -(R₀ * Real.cos t)] :=
    funext (circleCurve_def R₀)
  rw [hfun]
  convert hasDerivAt_toLp_fin2 hd0 hd1 using 1
  ext i; fin_cases i <;> simp

/-- Signed arc length of `circleCurve R₀` from `θ₀` to `θ` is `R₀ * (θ - θ₀)`. -/
theorem signedArcLength_circleCurve (R₀ θ₀ θ : ℝ) :
    signedArcLength (fun _ ↦ R₀) θ₀ θ = R₀ * (θ - θ₀) := by
  rw [signedArcLength_def, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Reconstructing `circleCurve R₀` from its constant radius of curvature `R₀`. -/
theorem reconstructCurve_circleCurve (R₀ θ₀ θ : ℝ) :
    reconstructCurve (fun _ ↦ R₀) θ₀ (circleCurve R₀ θ₀) θ = circleCurve R₀ θ :=
  (eq_reconstructCurve_of_isInclinationParam (isInclinationParam_circleCurve R₀)
    continuous_const θ₀ θ).symm

/-- The evolute of `circleCurve R₀` degenerates identically to the origin `0`. -/
theorem evoluteCurve_circleCurve (R₀ θ : ℝ) :
    evoluteCurve (circleCurve R₀) (fun _ ↦ R₀) θ = 0 := by
  ext i; fin_cases i <;> simp

/-- `EuclideanGeometry.planarEvolute` of `circleCurve R₀` is identically `0` for every `R₀ : ℝ`. -/
theorem planarEvolute_circleCurve (R₀ θ : ℝ) :
    planarEvolute (circleCurve R₀) θ = 0 := by
  rw [planarEvolute_eq_evoluteCurve_of_isInclinationParam (isInclinationParam_circleCurve R₀)
    (differentiableAt_const R₀), evoluteCurve_circleCurve]

/-- Cycloid of amplitude `a` parametrized by inclination angle `θ`:
`θ ↦ ((a / 2) (θ + sin θ cos θ), (a / 2) sin² θ)`, having inclination equation `R(θ) = a cos θ`. -/
noncomputable def cycloidCurve (a θ : ℝ) : ℝ² :=
  WithLp.toLp 2 ![(a / 2) * (θ + Real.sin θ * Real.cos θ), (a / 2) * Real.sin θ ^ 2]

/-- Definitional unfolding of `cycloidCurve`. -/
theorem cycloidCurve_def (a θ : ℝ) :
    cycloidCurve a θ =
      WithLp.toLp 2 ![(a / 2) * (θ + Real.sin θ * Real.cos θ), (a / 2) * Real.sin θ ^ 2] := by
  rfl

@[simp, grind =]
theorem cycloidCurve_apply_zero (a θ : ℝ) :
    cycloidCurve a θ 0 = (a / 2) * (θ + Real.sin θ * Real.cos θ) := by
  simp [cycloidCurve_def]

@[simp, grind =]
theorem cycloidCurve_apply_one (a θ : ℝ) :
    cycloidCurve a θ 1 = (a / 2) * Real.sin θ ^ 2 := by
  simp [cycloidCurve_def]

/-- `cycloidCurve a` is globally parametrized by inclination with signed radius of curvature
`R(θ) = a * Real.cos θ`. -/
theorem isInclinationParam_cycloidCurve (a : ℝ) :
    IsInclinationParam (cycloidCurve a) (fun θ ↦ a * Real.cos θ) := by
  refine isInclinationParam_iff.mpr fun θ ↦ ?_
  have hd0 : HasDerivAt (fun t ↦ (a / 2) * (t + Real.sin t * Real.cos t))
      ((a * Real.cos θ) * Real.cos θ) θ := by
    have h1 := (hasDerivAt_id θ).add ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ))
    convert h1.const_mul (a / 2) using 1
    · rfl
    · linear_combination (a / 2) * Real.sin_sq_add_cos_sq θ
  have hd1 : HasDerivAt (fun t ↦ (a / 2) * Real.sin t ^ 2)
      ((a * Real.cos θ) * Real.sin θ) θ := by
    have h1 := HasDerivAt.const_mul (a / 2)
      ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ))
    convert h1 using 1
    · ext t; simp [Pi.mul_apply, sq]
    · ring
  have hfun : cycloidCurve a = fun t ↦
      WithLp.toLp 2 ![(a / 2) * (t + Real.sin t * Real.cos t), (a / 2) * Real.sin t ^ 2] :=
    funext (cycloidCurve_def a)
  rw [hfun]
  convert hasDerivAt_toLp_fin2 hd0 hd1 using 1
  ext i; fin_cases i <;> simp

/-- Signed arc length of `cycloidCurve a` from `θ₀` to `θ` is `a * (Real.sin θ - Real.sin θ₀)`. -/
theorem signedArcLength_cycloidCurve (a θ₀ θ : ℝ) :
    signedArcLength (fun u ↦ a * Real.cos u) θ₀ θ = a * (Real.sin θ - Real.sin θ₀) := by
  rw [signedArcLength_def, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ (Real.hasDerivAt_sin u).const_mul a)
    ((continuous_const.mul Real.continuous_cos).intervalIntegrable θ₀ θ)]
  ring

/-- Reconstructing `cycloidCurve a` from its inclination equation `R(θ) = a * Real.cos θ`. -/
theorem reconstructCurve_cycloidCurve (a θ₀ θ : ℝ) :
    reconstructCurve (fun u ↦ a * Real.cos u) θ₀ (cycloidCurve a θ₀) θ = cycloidCurve a θ :=
  (eq_reconstructCurve_of_isInclinationParam (isInclinationParam_cycloidCurve a)
    (continuous_const.mul Real.continuous_cos) θ₀ θ).symm

/-- Huygens's theorem: the evolute of `cycloidCurve a` is a translated copy of `cycloidCurve a`
shifted in inclination angle by `-π / 2`. -/
theorem evoluteCurve_cycloidCurve (a θ : ℝ) :
    evoluteCurve (cycloidCurve a) (fun u ↦ a * Real.cos u) θ =
      WithLp.toLp 2 ![a * π / 4, a / 2] + cycloidCurve a (θ - π / 2) := by
  ext i; fin_cases i
  · simp [Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]; ring
  · simp [Real.sin_sub_pi_div_two]
    linear_combination (a / 2) * Real.sin_sq_add_cos_sq θ

/-- The angle-shifted evolute of `cycloidCurve a` satisfies the exact same inclination equation
`R₁(θ₁) = a * Real.cos θ₁`. -/
theorem isInclinationParam_evoluteCurve_cycloidCurve (a : ℝ) :
    IsInclinationParam
      (fun θ₁ ↦ evoluteCurve (cycloidCurve a) (fun u ↦ a * Real.cos u) (θ₁ - π / 2))
      (fun θ₁ ↦ a * Real.cos θ₁) := by
  have hR : ∀ θ, HasDerivAt (fun u ↦ a * Real.cos u) (-a * Real.sin θ) θ := fun θ ↦ by
    simpa [neg_mul] using ((Real.hasDerivAt_cos θ).const_mul a)
  have hinc := evolute_inclination_param (isInclinationParam_cycloidCurve a) hR
  have hR1 : (fun θ₁ ↦ -a * Real.sin (θ₁ - π / 2)) = fun θ₁ ↦ a * Real.cos θ₁ :=
    funext fun θ₁ ↦ by simp [Real.sin_sub_pi_div_two]
  rwa [hR1] at hinc

/-- `EuclideanGeometry.planarEvolute` of `cycloidCurve a` coincides with the translated
angle-shifted cycloid everywhere. -/
theorem planarEvolute_cycloidCurve (a θ : ℝ) :
    planarEvolute (cycloidCurve a) θ =
      WithLp.toLp 2 ![a * π / 4, a / 2] + cycloidCurve a (θ - π / 2) := by
  rw [planarEvolute_eq_evoluteCurve_of_isInclinationParam (isInclinationParam_cycloidCurve a)
    ((differentiableAt_const a).mul (Real.differentiableAt_cos)), evoluteCurve_cycloidCurve]

end ConcreteWitnesses

end Papers.arxiv_2206_09510
