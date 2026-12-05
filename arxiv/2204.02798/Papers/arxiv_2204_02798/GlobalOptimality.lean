module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Vanderbei, "Flat Map of a Sphere via
   Stress Minimization", arXiv:2204.02798 (v1), https://arxiv.org/abs/2204.02798. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2204_02798.DifferentialEquation
public import Papers.arxiv_2204_02798.FirstVariation
public import Papers.arxiv_2204_02798.StressFunctional

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Global Optimality and Geometric Properties of the Minimal-Stress Profile

This module formalizes the second-variation global optimality proof and qualitative properties of
the unique critical radial profile `optimalProfile` for Vanderbei's axisymmetric sphere-flattening
problem (`arXiv:2204.02798v1`, Section 4.2 and Figure 1).

## Main declarations

* `Papers.arxiv_2204_02798.secondCentralDifference_eq`,
  `Papers.arxiv_2204_02798.tendsto_secondCentralDifference`, and
  `Papers.arxiv_2204_02798.secondVariation_limit_nonneg`: exact independence from step size `ε`
  and nonnegativity of the second central difference quotient
  `(S(f + ε Δf) - 2 S(f) + S(f - ε Δf)) / ε²`.
* `Papers.arxiv_2204_02798.firstVariation_optimalProfile_eq_zero`: vanishing of the first
  variation at `optimalProfile` for all admissible perturbations.
* `Papers.arxiv_2204_02798.flatStress_eq_optimalProfile_add`,
  `Papers.arxiv_2204_02798.flatStress_optimalProfile_le`,
  `Papers.arxiv_2204_02798.flatStress_eq_optimalProfile_iff`, and
  `Papers.arxiv_2204_02798.flatStress_optimalProfile_lt_ggvProfile`: exact quadratic excess
  identity `S(f) = S(f*) + (1 / 2) δ²S[f - f*]`, global minimality of `optimalProfile`, strict
  uniqueness on `[0, π / 2]`, and strict improvement over `ggvProfile`.
* `Papers.arxiv_2204_02798.stress2D_optimalProfile_le`,
  `Papers.arxiv_2204_02798.stress2D_optimalProfile_iff`, and
  `Papers.arxiv_2204_02798.stress2D_optimalProfile_lt_ggvProfile`: global minimality, strict
  uniqueness, and GGV comparison for the two-component stress functional `stress2D f 0` among
  nondecreasing admissible profiles (`0 ≤ f'`).
* `Papers.arxiv_2204_02798.optimalProfile_pos`,
  `Papers.arxiv_2204_02798.derivWithin_optimalProfile_pos`,
  `Papers.arxiv_2204_02798.stress2D_optimalProfile_zero`,
  `Papers.arxiv_2204_02798.rescaledOptimalProfile_half_pi`,
  `Papers.arxiv_2204_02798.two_mul_log_two_bounds`,
  `Papers.arxiv_2204_02798.two_mul_log_two_ne_erratum`,
  `Papers.arxiv_2204_02798.optimalProfile_half_pi_ne_erratum`, and
  `Papers.arxiv_2204_02798.optimalProfile_lt_ggvProfile`: positivity, strict monotonicity,
  consistency with the two-component stress functional, equator radius bounds and rounding erratum
  certificate, and strict domination by the GGV linear profile on `(0, π / 2]`.
* `Papers.arxiv_2204_02798.rescaledGGVProfile`,
  `Papers.arxiv_2204_02798.secondDeriv_optimalProfile_pos`,
  `Papers.arxiv_2204_02798.strictConvexOn_optimalProfile`,
  `Papers.arxiv_2204_02798.optimalProfile_lt_rescaledGGVProfile`,
  `Papers.arxiv_2204_02798.flatStress_optimalProfile_lt_rescaledGGVProfile`, and
  `Papers.arxiv_2204_02798.stress2D_optimalProfile_lt_rescaledGGVProfile`: strict positivity of
  the second derivative, strict convexity of `optimalProfile` on `[0, π / 2]`, and pointwise and
  stress comparison with the equator-radius-matched linear secant profile.

## Source correspondence

* `MinStressFlatMap.tex` (Section 4.2, lines 796–886, Figure `\ref{fig1}`).
-/

public section

namespace Papers.arxiv_2204_02798

open Set Filter MeasureTheory

/-! ### 1. Second Central Difference Quotient and Nonnegativity -/

/-- For any admissible profile `f`, admissible variation `df`, and `ε ≠ 0`, the second central
difference quotient `(S(f + ε df) - 2 S(f) + S(f - ε df)) / ε²` equals `secondVariationForm df`
independently of `ε`. -/
theorem secondCentralDifference_eq {f df : ℝ → ℝ}
    (hf : IsAdmissibleProfile f) (hdf : IsAdmissibleProfile df) {ε : ℝ} (hε : ε ≠ 0) :
    (flatStress (f + ε • df) - 2 * flatStress f + flatStress (f - ε • df)) / ε ^ 2 =
      secondVariationForm df := by
  have hsub : f - ε • df = f + (-ε) • df := by
    rw [sub_eq_add_neg, neg_smul]
  rw [hsub, flatStress_add_smul hf hdf ε, flatStress_add_smul hf hdf (-ε)]
  have hnum :
      (flatStress f + ε * firstVariation f df + ε ^ 2 / 2 * secondVariationForm df) -
          2 * flatStress f +
          (flatStress f + -ε * firstVariation f df + (-ε) ^ 2 / 2 * secondVariationForm df) =
        ε ^ 2 * secondVariationForm df := by
    ring
  rw [hnum]
  field_simp [hε]

/-- As `ε → 0`, the second central difference quotient converges to `secondVariationForm df`. -/
theorem tendsto_secondCentralDifference {f df : ℝ → ℝ}
    (hf : IsAdmissibleProfile f) (hdf : IsAdmissibleProfile df) :
    Tendsto
      (fun ε ↦ (flatStress (f + ε • df) - 2 * flatStress f + flatStress (f - ε • df)) / ε ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (secondVariationForm df)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  exact (secondCentralDifference_eq hf hdf hε).symm

/-- Nonnegativity of the second variation limit
`lim_{ε → 0} (S(f + ε df) - 2 S(f) + S(f - ε df)) / ε²` for all admissible profiles `f` and
variations `df`. -/
theorem secondVariation_limit_nonneg {f df : ℝ → ℝ}
    (hf : IsAdmissibleProfile f) (hdf : IsAdmissibleProfile df) :
    0 ≤ secondVariationForm df := by
  refine ge_of_tendsto (tendsto_secondCentralDifference hf hdf) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
  rw [secondCentralDifference_eq hf hdf hε]
  exact secondVariationForm_nonneg df

/-! ### 2. Global Minimality and Strict Uniqueness of `optimalProfile` -/

/-- `optimalProfile` satisfies the Euler–Lagrange boundary value problem
`SatisfiesEulerLagrangeBVP`. -/
theorem satisfiesEulerLagrangeBVP_optimalProfile :
    SatisfiesEulerLagrangeBVP optimalProfile :=
  (satisfiesEulerLagrangeBVP_def optimalProfile).mpr optimalProfile_satisfies_ode

/-- The first variation of `flatStress` at `optimalProfile` vanishes in every admissible
perturbation direction `df`. -/
theorem firstVariation_optimalProfile_eq_zero {df : ℝ → ℝ} (hdf : IsAdmissibleProfile df) :
    firstVariation optimalProfile df = 0 :=
  (firstVariation_eq_zero_iff_satisfiesEulerLagrangeBVP isAdmissibleProfile_optimalProfile).mpr
    satisfiesEulerLagrangeBVP_optimalProfile df hdf

/-- Uniqueness of the critical point: any admissible profile `f` whose first variation vanishes in
every admissible perturbation direction `df` agrees identically with `optimalProfile` on
`[0, π / 2]`. -/
theorem eq_optimalProfile_of_firstVariation_eq_zero {f : ℝ → ℝ}
    (hf : IsAdmissibleProfile f)
    (hstat : ∀ df, IsAdmissibleProfile df → firstVariation f df = 0) :
    EqOn f optimalProfile northernInterval := by
  rcases (satisfiesEulerLagrangeBVP_def f).mp
    ((firstVariation_eq_zero_iff_satisfiesEulerLagrangeBVP hf).mp hstat) with
    ⟨hode, _, hbc⟩
  exact eq_optimalProfile_of_satisfies_ode hf hode hbc

/-- Exact quadratic excess identity around `optimalProfile`:
`S(f) = S(f*) + (1 / 2) δ²S[f - f*]` for every admissible profile `f`. -/
theorem flatStress_eq_optimalProfile_add {f : ℝ → ℝ} (hf : IsAdmissibleProfile f) :
    flatStress f =
      flatStress optimalProfile + (1 / 2) * secondVariationForm (f - optimalProfile) := by
  have hf_eq : f = optimalProfile + (1 : ℝ) • (f - optimalProfile) := by
    rw [one_smul, add_sub_cancel]
  have hdf : IsAdmissibleProfile (f - optimalProfile) :=
    hf.sub isAdmissibleProfile_optimalProfile
  calc
    flatStress f = flatStress (optimalProfile + (1 : ℝ) • (f - optimalProfile)) :=
      congrArg flatStress hf_eq
    _ = flatStress optimalProfile +
          (1 : ℝ) * firstVariation optimalProfile (f - optimalProfile) +
          ((1 : ℝ) ^ 2 / 2) * secondVariationForm (f - optimalProfile) :=
      flatStress_add_smul isAdmissibleProfile_optimalProfile hdf 1
    _ = flatStress optimalProfile + (1 / 2) * secondVariationForm (f - optimalProfile) := by
      rw [firstVariation_optimalProfile_eq_zero hdf]
      ring

/-- Global optimality: `optimalProfile` minimizes `flatStress` over all admissible `C^2`
profiles `f` with `f(0) = 0`. -/
theorem flatStress_optimalProfile_le {f : ℝ → ℝ} (hf : IsAdmissibleProfile f) :
    flatStress optimalProfile ≤ flatStress f := by
  rw [flatStress_eq_optimalProfile_add hf]
  have h2 : 0 ≤ secondVariationForm (f - optimalProfile) :=
    secondVariationForm_nonneg (f - optimalProfile)
  linarith

/-- Strict uniqueness of the global minimizer: an admissible profile `f` achieves the minimal
stress `flatStress optimalProfile` if and only if `f` agrees with `optimalProfile` identically on
`[0, π / 2]`. -/
theorem flatStress_eq_optimalProfile_iff {f : ℝ → ℝ} (hf : IsAdmissibleProfile f) :
    flatStress f = flatStress optimalProfile ↔ EqOn f optimalProfile northernInterval := by
  have hdf : IsAdmissibleProfile (f - optimalProfile) :=
    hf.sub isAdmissibleProfile_optimalProfile
  rw [flatStress_eq_optimalProfile_add hf, add_eq_left, mul_eq_zero,
    or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0), secondVariationForm_eq_zero_iff hdf]
  refine ⟨fun h θ hθ ↦ sub_eq_zero.mp (h hθ), fun h θ hθ ↦ ?_⟩
  change f θ - optimalProfile θ = 0
  rw [h hθ, sub_self]

/-- Numerical bounds `1.3862 < 2 log 2 < 1.3864` on the equator disk radius
`f*(π / 2) = 2 log 2`. -/
theorem two_mul_log_two_bounds :
    (13862 : ℝ) / 10000 < 2 * Real.log 2 ∧ 2 * Real.log 2 < (13864 : ℝ) / 10000 := by
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- Strict suboptimality of the Gott–Goldberg–Vanderbei profile:
`flatStress optimalProfile < flatStress ggvProfile`. -/
theorem flatStress_optimalProfile_lt_ggvProfile :
    flatStress optimalProfile < flatStress ggvProfile := by
  refine lt_of_le_of_ne (flatStress_optimalProfile_le isAdmissibleProfile_ggvProfile) ?_
  intro heq
  have h_eqon := (flatStress_eq_optimalProfile_iff isAdmissibleProfile_ggvProfile).mp heq.symm
  have hpi2 := h_eqon half_pi_mem_northernInterval
  rw [ggvProfile_apply, optimalProfile_half_pi] at hpi2
  linarith [Real.pi_gt_three, two_mul_log_two_bounds.2]

/-! ### 3. Geometric, Monotonicity and Numerical Properties of `optimalProfile` -/

/-- Strict positivity of `optimalProfile` away from the north pole: `f*(θ) > 0` for all
`θ ∈ (0, π / 2]`. -/
theorem optimalProfile_pos {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    0 < optimalProfile θ := by
  have hmem : θ ∈ northernInterval := mem_northernInterval.mpr ⟨le_of_lt hθ.1, hθ.2⟩
  have h0 : θ ≠ 0 := ne_of_gt hθ.1
  rw [optimalProfile_of_ne_zero h0]
  refine div_pos ?_ (sin_pos_of_mem_northernInterval_of_ne_zero hmem h0)
  rw [optimalAuxG_def]
  have hcos_nonneg : 0 ≤ Real.cos θ := cos_nonneg_of_mem_northernInterval hmem
  have hcos_lt_one : Real.cos θ < 1 := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos, hθ.2]) hθ.1
    simpa using hlt
  set u : ℝ := Real.cos θ + 1
  have hu1 : 1 ≤ u := by linarith
  have hu2 : u < 2 := by linarith
  have hu_pos : 0 < u := by linarith
  have hlog_nonneg : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hlog_lt : Real.log u < Real.log 2 := Real.log_lt_log hu_pos hu2
  have h1 : u * Real.log u ≤ 2 * Real.log u :=
    mul_le_mul_of_nonneg_right (le_of_lt hu2) hlog_nonneg
  have h2 : 2 * Real.log u < 2 * Real.log 2 :=
    mul_lt_mul_of_pos_left hlog_lt zero_lt_two
  linarith

private noncomputable def auxPsi (u : ℝ) : ℝ :=
  u * Real.log u - 2 * (u - 1) * Real.log 2

private noncomputable def auxPhi (u : ℝ) : ℝ :=
  u * (2 - u) + auxPsi u

private theorem hasDerivAt_auxPsi {u : ℝ} (hu : 0 < u) :
    HasDerivAt auxPsi (1 + Real.log u - 2 * Real.log 2) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (1 * Real.log u + u * u⁻¹) u :=
    (hasDerivAt_id' u).mul (Real.hasDerivAt_log hu.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * (x - 1) * Real.log 2) ((2 * 1) * Real.log 2) u :=
    (((hasDerivAt_id' u).sub_const 1).const_mul 2).mul_const (Real.log 2)
  refine (h1.sub h2).congr_deriv ?_
  have hinv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu.ne'
  linarith

private theorem hasDerivAt_auxPhi {u : ℝ} (hu : 0 < u) :
    HasDerivAt auxPhi (3 - 2 * u + Real.log u - 2 * Real.log 2) u := by
  have hquad : HasDerivAt (fun x : ℝ ↦ x * (2 - x)) (1 * (2 - u) + u * (0 - 1)) u :=
    (hasDerivAt_id' u).mul ((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id' u))
  refine (hquad.add (hasDerivAt_auxPsi hu)).congr_deriv ?_
  ring

private theorem auxPsi_neg_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (1 : ℝ) 2) :
    auxPsi u < 0 := by
  by_contra hnot
  have hge : 0 ≤ auxPsi u := not_lt.mp hnot
  have hpsi1 : auxPsi 1 = 0 := by simp [auxPsi]
  have hpsi2 : auxPsi 2 = 0 := by
    simp only [auxPsi]
    ring
  have hcont1 : ContinuousOn auxPsi (Icc 1 u) := fun x hx ↦
    (hasDerivAt_auxPsi (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt
  have hderiv1 : ∀ x ∈ Ioo (1 : ℝ) u, HasDerivAt auxPsi (1 + Real.log x - 2 * Real.log 2) x :=
    fun x hx ↦ hasDerivAt_auxPsi (lt_trans zero_lt_one hx.1)
  rcases exists_hasDerivAt_eq_slope auxPsi (fun x ↦ 1 + Real.log x - 2 * Real.log 2)
    hu.1 hcont1 hderiv1 with ⟨c₁, hc₁, hslope1⟩
  have hcont2 : ContinuousOn auxPsi (Icc u 2) := fun x hx ↦
    (hasDerivAt_auxPsi (lt_trans zero_lt_one (lt_of_lt_of_le hu.1 hx.1))).continuousAt
      |>.continuousWithinAt
  have hderiv2 : ∀ x ∈ Ioo u 2, HasDerivAt auxPsi (1 + Real.log x - 2 * Real.log 2) x :=
    fun x hx ↦ hasDerivAt_auxPsi (lt_trans zero_lt_one (lt_trans hu.1 hx.1))
  rcases exists_hasDerivAt_eq_slope auxPsi (fun x ↦ 1 + Real.log x - 2 * Real.log 2)
    hu.2 hcont2 hderiv2 with ⟨c₂, hc₂, hslope2⟩
  have hpos1 : 0 ≤ 1 + Real.log c₁ - 2 * Real.log 2 := by
    rw [hslope1, hpsi1, sub_zero]
    exact div_nonneg hge (sub_nonneg.mpr (le_of_lt hu.1))
  have hneg2 : 1 + Real.log c₂ - 2 * Real.log 2 ≤ 0 := by
    rw [hslope2, hpsi2, zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hge) (sub_nonneg.mpr (le_of_lt hu.2))
  have hc1_pos : 0 < c₁ := lt_trans zero_lt_one hc₁.1
  have hc1_lt_c2 : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
  have hlog_lt : Real.log c₁ < Real.log c₂ := Real.log_lt_log hc1_pos hc1_lt_c2
  linarith

private theorem auxPhi_pos_of_mem_Ico {u : ℝ} (hu : u ∈ Ico (1 : ℝ) 2) :
    0 < auxPhi u := by
  have hphi1 : auxPhi 1 = 1 := by
    simp only [auxPhi, auxPsi]
    norm_num
  rcases eq_or_lt_of_le hu.1 with rfl | hu1
  · linarith
  by_contra hnot
  have hle : auxPhi u ≤ 0 := not_lt.mp hnot
  have hphi2 : auxPhi 2 = 0 := by
    simp only [auxPhi, auxPsi]
    ring
  have hcont1 : ContinuousOn auxPhi (Icc 1 u) := fun x hx ↦
    (hasDerivAt_auxPhi (lt_of_lt_of_le zero_lt_one hx.1)).continuousAt.continuousWithinAt
  have hderiv1 :
      ∀ x ∈ Ioo (1 : ℝ) u, HasDerivAt auxPhi (3 - 2 * x + Real.log x - 2 * Real.log 2) x :=
    fun x hx ↦ hasDerivAt_auxPhi (lt_trans zero_lt_one hx.1)
  rcases exists_hasDerivAt_eq_slope auxPhi (fun x ↦ 3 - 2 * x + Real.log x - 2 * Real.log 2)
    hu1 hcont1 hderiv1 with ⟨c₁, hc₁, hslope1⟩
  have hcont2 : ContinuousOn auxPhi (Icc u 2) := fun x hx ↦
    (hasDerivAt_auxPhi (lt_trans zero_lt_one (lt_of_lt_of_le hu1 hx.1))).continuousAt
      |>.continuousWithinAt
  have hderiv2 :
      ∀ x ∈ Ioo u 2, HasDerivAt auxPhi (3 - 2 * x + Real.log x - 2 * Real.log 2) x :=
    fun x hx ↦ hasDerivAt_auxPhi (lt_trans zero_lt_one (lt_trans hu1 hx.1))
  rcases exists_hasDerivAt_eq_slope auxPhi (fun x ↦ 3 - 2 * x + Real.log x - 2 * Real.log 2)
    hu.2 hcont2 hderiv2 with ⟨c₂, hc₂, hslope2⟩
  have hneg1 : 3 - 2 * c₁ + Real.log c₁ - 2 * Real.log 2 < 0 := by
    rw [hslope1, hphi1]
    exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hu1)
  have hpos2 : 0 ≤ 3 - 2 * c₂ + Real.log c₂ - 2 * Real.log 2 := by
    rw [hslope2, hphi2, zero_sub]
    exact div_nonneg (neg_nonneg.mpr hle) (sub_nonneg.mpr (le_of_lt hu.2))
  have hc1_pos : 0 < c₁ := lt_trans zero_lt_one hc₁.1
  have hc1_lt_c2 : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
  have hlog_div : Real.log c₂ - Real.log c₁ ≤ c₂ / c₁ - 1 := by
    rw [← Real.log_div (ne_of_gt (lt_trans hc1_pos hc1_lt_c2)) (ne_of_gt hc1_pos)]
    exact Real.log_le_sub_one_of_pos (div_pos (lt_trans hc1_pos hc1_lt_c2) hc1_pos)
  have hdiv_le : c₂ / c₁ - 1 ≤ c₂ - c₁ := by
    have h1 : (c₂ - c₁) / c₁ ≤ (c₂ - c₁) / 1 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr (le_of_lt hc1_lt_c2)) zero_lt_one (le_of_lt hc₁.1)
    have h2 : c₂ / c₁ - 1 = (c₂ - c₁) / c₁ := by
      field_simp [hc1_pos.ne']
    linarith
  linarith

private theorem hasDerivAt_optimalProfile_of_pos {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    HasDerivAt optimalProfile (auxPhi (Real.cos θ + 1) / Real.sin θ ^ 2) θ := by
  have hmem : θ ∈ northernInterval := mem_northernInterval.mpr ⟨le_of_lt hθ.1, hθ.2⟩
  have h0 : θ ≠ 0 := ne_of_gt hθ.1
  have hsin : Real.sin θ ≠ 0 := sin_ne_zero_of_mem_northernInterval_of_ne_zero hmem h0
  have hcos : Real.cos θ + 1 ≠ 0 := by linarith [cos_nonneg_of_mem_northernInterval hmem]
  have hdiv := (hasDerivAt_optimalAuxG θ hcos).div (Real.hasDerivAt_sin θ) hsin
  have hev : optimalProfile =ᶠ[nhds θ] fun t ↦ optimalAuxG t / Real.sin t := by
    filter_upwards [isOpen_Ioi.mem_nhds hθ.1] with t ht
    exact optimalProfile_of_ne_zero (ne_of_gt ht)
  refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [optimalFirstDeriv_def, optimalAuxG_def]
  set u : ℝ := Real.cos θ + 1
  have hcos_eq : Real.cos θ = u - 1 := by simp [u]
  have hsin2 : Real.sin θ ^ 2 = u * (2 - u) := by
    have hcs := Real.sin_sq_add_cos_sq θ
    rw [hcos_eq] at hcs
    linarith
  rw [auxPhi, auxPsi]
  calc
    (Real.sin θ * (1 + Real.log u) * Real.sin θ -
          (2 * Real.log 2 - u * Real.log u) * Real.cos θ) / Real.sin θ ^ 2 =
        (Real.sin θ ^ 2 * (1 + Real.log u) -
          (2 * Real.log 2 - u * Real.log u) * Real.cos θ) / Real.sin θ ^ 2 := by
      ring
    _ = (u * (2 - u) * (1 + Real.log u) -
          (2 * Real.log 2 - u * Real.log u) * (u - 1)) / Real.sin θ ^ 2 := by
      rw [hsin2, hcos_eq]
    _ = (u * (2 - u) + (u * Real.log u - 2 * (u - 1) * Real.log 2)) / Real.sin θ ^ 2 := by
      ring

/-- Strict monotonicity derivative bound: `derivWithin optimalProfile northernInterval θ > 0`
for every `θ ∈ [0, π / 2]`. -/
theorem derivWithin_optimalProfile_pos {θ : ℝ} (hθ : θ ∈ northernInterval) :
    0 < derivWithin optimalProfile northernInterval θ := by
  by_cases h0 : θ = 0
  · subst h0
    rw [derivWithin_optimalProfile_zero]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    linarith
  · rcases mem_northernInterval.mp hθ with ⟨hlo, hhi⟩
    have hpos : 0 < θ := lt_of_le_of_ne hlo (Ne.symm h0)
    have hhd := hasDerivAt_optimalProfile_of_pos ⟨hpos, hhi⟩
    rw [hhd.hasDerivWithinAt.derivWithin (uniqueDiffOn_northernInterval θ hθ)]
    have hcos_nonneg : 0 ≤ Real.cos θ := cos_nonneg_of_mem_northernInterval hθ
    have hcos_lt_one : Real.cos θ < 1 := by
      have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos, hhi]) hpos
      simpa using hlt
    have hu : Real.cos θ + 1 ∈ Ico (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
    have hsin_pos : 0 < Real.sin θ := sin_pos_of_mem_northernInterval_of_ne_zero hθ h0
    exact div_pos (auxPhi_pos_of_mem_Ico hu) (sq_pos_of_pos hsin_pos)

/-- Slope bound `derivWithin optimalProfile northernInterval θ < 1` on `[0, π / 2)`. -/
theorem derivWithin_optimalProfile_lt_one {θ : ℝ} (hθ : θ ∈ Ico 0 (Real.pi / 2)) :
    derivWithin optimalProfile northernInterval θ < 1 := by
  have hmem : θ ∈ northernInterval := mem_northernInterval.mpr ⟨hθ.1, le_of_lt hθ.2⟩
  by_cases h0 : θ = 0
  · subst h0
    rw [derivWithin_optimalProfile_zero]
    linarith [two_mul_log_two_bounds.2]
  · have hpos : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm h0)
    have hhd := hasDerivAt_optimalProfile_of_pos ⟨hpos, le_of_lt hθ.2⟩
    rw [hhd.hasDerivWithinAt.derivWithin (uniqueDiffOn_northernInterval θ hmem)]
    have hcos_pos : 0 < Real.cos θ := cos_pos_of_mem_northernInterval_of_lt hmem hθ.2
    have hcos_lt_one : Real.cos θ < 1 := by
      have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos, hθ.2]) hpos
      simpa using hlt
    have hu : Real.cos θ + 1 ∈ Ioo (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
    have hsin_pos : 0 < Real.sin θ := sin_pos_of_mem_northernInterval_of_ne_zero hmem h0
    have hsin2 : Real.sin θ ^ 2 = (Real.cos θ + 1) * (2 - (Real.cos θ + 1)) := by
      have hcs := Real.sin_sq_add_cos_sq θ
      linarith
    rw [div_lt_one (sq_pos_of_pos hsin_pos), auxPhi, hsin2]
    linarith [auxPsi_neg_of_mem_Ioo hu]

/-- Consistency with the general two-component stress functional: since `(f*)' ≥ 0` on
`[0, π / 2]`, `stress2D optimalProfile 0 = flatStress optimalProfile`. -/
theorem stress2D_optimalProfile_zero :
    stress2D optimalProfile 0 = flatStress optimalProfile :=
  stress2D_zero_eq_flatStress fun _ hθ ↦ le_of_lt (derivWithin_optimalProfile_pos hθ)

/-- Rescaling invariance at the equator: starting with a sphere of radius `1 / (2 log 2)` maps
the equator `θ = π / 2` to a disk of unit radius `1`. -/
theorem rescaledOptimalProfile_half_pi :
    (1 / (2 * Real.log 2)) * optimalProfile (Real.pi / 2) = 1 := by
  rw [optimalProfile_half_pi]
  have hlog : (2 : ℝ) * Real.log 2 ≠ 0 :=
    mul_ne_zero two_ne_zero (ne_of_gt (Real.log_pos one_lt_two))
  field_simp [hlog]

/-- Unit-disk rescaled optimal profile `θ ↦ (1 / (2 log 2)) f*(θ)`, corresponding to flattening
a sphere of initial radius `1 / (2 log 2)` onto the unit disk. -/
noncomputable def rescaledOptimalProfile (θ : ℝ) : ℝ :=
  (1 / (2 * Real.log 2)) * optimalProfile θ

theorem rescaledOptimalProfile_def (θ : ℝ) :
    rescaledOptimalProfile θ = (1 / (2 * Real.log 2)) * optimalProfile θ := by
  unfold rescaledOptimalProfile; rfl

@[simp, grind =]
theorem rescaledOptimalProfile_apply (θ : ℝ) :
    rescaledOptimalProfile θ = (1 / (2 * Real.log 2)) * optimalProfile θ :=
  rescaledOptimalProfile_def θ

/-- The unit-disk rescaled optimal profile maps the north pole `θ = 0` to `0`. -/
theorem rescaledOptimalProfile_zero : rescaledOptimalProfile 0 = 0 := by
  simp

/-- The unit-disk rescaled optimal profile maps the equator `θ = π / 2` to `1`. -/
theorem rescaledOptimalProfile_eq_one_at_half_pi :
    rescaledOptimalProfile (Real.pi / 2) = 1 := by
  rw [rescaledOptimalProfile_apply]
  exact rescaledOptimalProfile_half_pi

/-- The unit-disk profile `rescaledOptimalProfile` equals `(1 / (2 log 2)) • optimalProfile`. -/
theorem rescaledOptimalProfile_eq_smul :
    rescaledOptimalProfile = (1 / (2 * Real.log 2)) • optimalProfile := by
  ext θ
  simp [rescaledOptimalProfile_apply]

/-- The unit-disk rescaled optimal profile is `C^2` on `[0, π / 2]` and vanishes at `0`. -/
theorem isAdmissibleProfile_rescaledOptimalProfile :
    IsAdmissibleProfile rescaledOptimalProfile := by
  rw [rescaledOptimalProfile_eq_smul]
  exact isAdmissibleProfile_optimalProfile.smul (1 / (2 * Real.log 2))

/-- Scale invariance of total stress for the unit-disk profile `rescaledOptimalProfile`:
starting from a sphere of radius `R = 1 / (2 log 2) > 0`,
`rescaledOptimalProfile = R • optimalProfile` is admissible and its radius-`R` sphere stress
equals `R ^ 2 * flatStress optimalProfile`. -/
theorem flatStress_rescaled_sphere_optimalProfile :
    let R : ℝ := 1 / (2 * Real.log 2)
    0 < R ∧
      rescaledOptimalProfile = R • optimalProfile ∧
      IsAdmissibleProfile rescaledOptimalProfile ∧
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((derivWithin rescaledOptimalProfile northernInterval θ / R - 1) ^ 2 +
          (radialRatio rescaledOptimalProfile θ / R - 1) ^ 2) *
          (2 * Real.pi * (R * Real.sin θ)) * R) =
        R ^ 2 * flatStress optimalProfile := by
  intro R
  have hR : 0 < R := one_div_pos.mpr (mul_pos two_pos (Real.log_pos one_lt_two))
  refine ⟨hR, rescaledOptimalProfile_eq_smul, isAdmissibleProfile_rescaledOptimalProfile, ?_⟩
  rw [rescaledOptimalProfile_eq_smul]
  exact flatStress_rescaled_sphere_of_admissible isAdmissibleProfile_optimalProfile hR

/-- Strict pointwise domination by the GGV linear profile: `f*(θ) < θ` for all `θ ∈ (0, π / 2]`. -/
theorem optimalProfile_lt_ggvProfile {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi / 2)) :
    optimalProfile θ < ggvProfile θ := by
  let h : ℝ → ℝ := fun t ↦ optimalProfile t - t
  have hh0 : h 0 = 0 := by simp [h]
  have hsub_ni : Icc 0 θ ⊆ northernInterval := by
    intro t ht
    exact mem_northernInterval.mpr ⟨ht.1, le_trans ht.2 hθ.2⟩
  have hcont : ContinuousOn h (Icc 0 θ) :=
    (isAdmissibleProfile_optimalProfile.continuousOn.mono hsub_ni).sub continuousOn_id
  have hderiv :
      ∀ t ∈ Ioo 0 θ, HasDerivAt h (derivWithin optimalProfile northernInterval t - 1) t := by
    intro t ht
    have ht_ioc : t ∈ Ioc 0 (Real.pi / 2) := ⟨ht.1, le_trans (le_of_lt ht.2) hθ.2⟩
    have ht_mem : t ∈ northernInterval := hsub_ni (Ioo_subset_Icc_self ht)
    have hhd := hasDerivAt_optimalProfile_of_pos ht_ioc
    have hd_eq : auxPhi (Real.cos t + 1) / Real.sin t ^ 2 =
        derivWithin optimalProfile northernInterval t :=
      (hhd.hasDerivWithinAt.derivWithin (uniqueDiffOn_northernInterval t ht_mem)).symm
    rw [← hd_eq]
    exact hhd.sub (hasDerivAt_id t)
  rcases exists_hasDerivAt_eq_slope h (fun t ↦ derivWithin optimalProfile northernInterval t - 1)
    hθ.1 hcont hderiv with ⟨c, hc, hslope⟩
  have hc_ico : c ∈ Ico 0 (Real.pi / 2) :=
    ⟨le_of_lt hc.1, lt_of_lt_of_le hc.2 hθ.2⟩
  have hd_neg : derivWithin optimalProfile northernInterval c - 1 < 0 := by
    linarith [derivWithin_optimalProfile_lt_one hc_ico]
  have hnum_neg : h θ - h 0 < 0 := by
    have hprod := mul_neg_of_neg_of_pos hd_neg (sub_pos.mpr hθ.1)
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hθ.1))] at hprod
    exact hprod
  rw [hh0, sub_zero] at hnum_neg
  simpa [h, ggvProfile_apply] using hnum_neg

/-! ### 4. Two-Component Stress Optimality and Rounding Erratum Certificate -/

/-- Global optimality for the two-component flattened stress functional `stress2D f 0` over all
nondecreasing admissible profiles `f` (`0 ≤ f'` on `[0, π / 2]`). -/
theorem stress2D_optimalProfile_le {f : ℝ → ℝ} (hf : IsAdmissibleProfile f)
    (hmono : ∀ θ ∈ northernInterval, 0 ≤ derivWithin f northernInterval θ) :
    stress2D optimalProfile 0 ≤ stress2D f 0 := by
  rw [stress2D_optimalProfile_zero, stress2D_zero_eq_flatStress hmono]
  exact flatStress_optimalProfile_le hf

/-- Strict uniqueness of `optimalProfile` for the two-component flattened stress functional
`stress2D f 0` among nondecreasing admissible profiles `f` (`0 ≤ f'` on `[0, π / 2]`). -/
theorem stress2D_optimalProfile_iff {f : ℝ → ℝ} (hf : IsAdmissibleProfile f)
    (hmono : ∀ θ ∈ northernInterval, 0 ≤ derivWithin f northernInterval θ) :
    stress2D f 0 = stress2D optimalProfile 0 ↔ EqOn f optimalProfile northernInterval := by
  rw [stress2D_optimalProfile_zero, stress2D_zero_eq_flatStress hmono]
  exact flatStress_eq_optimalProfile_iff hf

private theorem derivWithin_ggvProfile_eq_one {θ : ℝ} (hθ : θ ∈ northernInterval) :
    derivWithin ggvProfile northernInterval θ = 1 := by
  have hd : HasDerivAt ggvProfile 1 θ :=
    (hasDerivAt_id' θ).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ggvProfile_def t)
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_northernInterval θ hθ)

/-- Strict suboptimality of the GGV linear profile for the two-component stress functional:
`stress2D optimalProfile 0 < stress2D ggvProfile 0`. -/
theorem stress2D_optimalProfile_lt_ggvProfile :
    stress2D optimalProfile 0 < stress2D ggvProfile 0 := by
  have hmono : ∀ θ ∈ northernInterval, 0 ≤ derivWithin ggvProfile northernInterval θ := by
    intro θ hθ
    rw [derivWithin_ggvProfile_eq_one hθ]
    norm_num
  rw [stress2D_optimalProfile_zero, stress2D_zero_eq_flatStress hmono]
  exact flatStress_optimalProfile_lt_ggvProfile

/-- Numerical rounding certificate refuting the approximation `1.3868` for `2 log 2`:
`2 log 2 < 1.3864 < 1.3868`, so `2 log 2 ≠ 13868 / 10000`. -/
theorem two_mul_log_two_ne_erratum : 2 * Real.log 2 ≠ (13868 : ℝ) / 10000 := by
  linarith [two_mul_log_two_bounds.2]

/-- Numerical rounding certificate at the equator: `optimalProfile (π / 2) ≠ 13868 / 10000`. -/
theorem optimalProfile_half_pi_ne_erratum :
    optimalProfile (Real.pi / 2) ≠ (13868 : ℝ) / 10000 := by
  rw [optimalProfile_half_pi]
  exact two_mul_log_two_ne_erratum

/-! ### 5. Strict Convexity and Equator-Matched Linear Secant Comparison -/

/-- The equator-radius-matched linear GGV profile `θ ↦ (4 log 2 / π) θ`, representing the straight
secant line connecting `(0, 0)` and `(π / 2, 2 log 2)`. -/
noncomputable def rescaledGGVProfile (θ : ℝ) : ℝ :=
  (4 * Real.log 2 / Real.pi) * θ

theorem rescaledGGVProfile_def (θ : ℝ) :
    rescaledGGVProfile θ = (4 * Real.log 2 / Real.pi) * θ := by
  unfold rescaledGGVProfile; rfl

@[simp, grind =]
theorem rescaledGGVProfile_apply (θ : ℝ) :
    rescaledGGVProfile θ = (4 * Real.log 2 / Real.pi) * θ :=
  rescaledGGVProfile_def θ

/-- The rescaled GGV profile maps the north pole `θ = 0` to `0`. -/
theorem rescaledGGVProfile_zero : rescaledGGVProfile 0 = 0 := by
  simp

/-- The rescaled GGV profile matches the equator radius `2 log 2` of `optimalProfile`. -/
theorem rescaledGGVProfile_half_pi :
    rescaledGGVProfile (Real.pi / 2) = 2 * Real.log 2 := by
  rw [rescaledGGVProfile_apply]
  field_simp [Real.pi_ne_zero]
  ring

/-- The rescaled GGV linear profile is `C^2` on `[0, π / 2]` and vanishes at `0`. -/
theorem isAdmissibleProfile_rescaledGGVProfile : IsAdmissibleProfile rescaledGGVProfile := by
  have heq : rescaledGGVProfile = (4 * Real.log 2 / Real.pi) • ggvProfile := by
    ext θ
    simp [rescaledGGVProfile_apply, ggvProfile_apply]
  rw [heq]
  exact isAdmissibleProfile_ggvProfile.smul (4 * Real.log 2 / Real.pi)

private noncomputable def auxP (u : ℝ) : ℝ :=
  u * (u - 2) + 2 * (u - 1) ^ 2 * Real.log 2 - u ^ 2 * Real.log u + 2 * Real.log 2

private noncomputable def auxP' (u : ℝ) : ℝ :=
  u - 2 + 4 * (u - 1) * Real.log 2 - 2 * u * Real.log u

private noncomputable def auxP'' (u : ℝ) : ℝ :=
  4 * Real.log 2 - 2 * Real.log u - 1

private theorem hasDerivAt_auxP {u : ℝ} (hu : 0 < u) :
    HasDerivAt auxP (auxP' u) u := by
  have h1 := (hasDerivAt_id' u).mul ((hasDerivAt_id' u).sub_const (2 : ℝ))
  have h2 := ((((hasDerivAt_id' u).sub_const (1 : ℝ)).pow 2).const_mul (2 : ℝ)).mul_const
    (Real.log 2)
  have h3 := ((hasDerivAt_id' u).pow 2).mul (Real.hasDerivAt_log hu.ne')
  have h4 := hasDerivAt_const u (2 * Real.log 2)
  refine (((h1.add h2).sub h3).add h4).congr_deriv ?_
  have hsq : u ^ 2 * u⁻¹ = u := by
    calc
      u ^ 2 * u⁻¹ = u * (u * u⁻¹) := by ring
      _ = u := by rw [mul_inv_cancel₀ hu.ne', mul_one]
  rw [auxP']
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, one_mul]
  linarith

private theorem hasDerivAt_auxP' {u : ℝ} (hu : 0 < u) :
    HasDerivAt auxP' (auxP'' u) u := by
  have h1 := (hasDerivAt_id' u).sub_const (2 : ℝ)
  have h2 := (((hasDerivAt_id' u).sub_const (1 : ℝ)).const_mul (4 : ℝ)).mul_const (Real.log 2)
  have h3 := ((hasDerivAt_id' u).const_mul (2 : ℝ)).mul (Real.hasDerivAt_log hu.ne')
  refine ((h1.add h2).sub h3).congr_deriv ?_
  have hinv : 2 * u * u⁻¹ = 2 := by
    calc
      2 * u * u⁻¹ = 2 * (u * u⁻¹) := by ring
      _ = 2 := by rw [mul_inv_cancel₀ hu.ne', mul_one]
  rw [auxP'']
  linarith

private theorem auxP''_pos_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (1 : ℝ) 2) :
    0 < auxP'' u := by
  have hu_pos : 0 < u := lt_trans zero_lt_one hu.1
  have hlog_lt : Real.log u < Real.log 2 := Real.log_lt_log hu_pos hu.2
  rw [auxP'']
  linarith [two_mul_log_two_bounds.1]

private theorem auxP'_neg_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (1 : ℝ) 2) :
    auxP' u < 0 := by
  have hp2 : auxP' 2 = 0 := by
    simp only [auxP']
    ring
  have hcont : ContinuousOn auxP' (Icc u 2) := fun x hx ↦
    (hasDerivAt_auxP' (lt_trans zero_lt_one (lt_of_lt_of_le hu.1 hx.1))).continuousAt
      |>.continuousWithinAt
  have hderiv : ∀ x ∈ Ioo u 2, HasDerivAt auxP' (auxP'' x) x := fun x hx ↦
    hasDerivAt_auxP' (lt_trans zero_lt_one (lt_trans hu.1 hx.1))
  rcases exists_hasDerivAt_eq_slope auxP' auxP'' hu.2 hcont hderiv with ⟨c, hc, hslope⟩
  have hc_pos : 0 < auxP'' c := auxP''_pos_of_mem_Ioo ⟨lt_trans hu.1 hc.1, hc.2⟩
  have hdiff_pos : 0 < auxP' 2 - auxP' u := by
    have hprod := mul_pos hc_pos (sub_pos.mpr hu.2)
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hu.2))] at hprod
    exact hprod
  linarith

private theorem auxP_pos_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (1 : ℝ) 2) :
    0 < auxP u := by
  have hp2 : auxP 2 = 0 := by
    simp only [auxP]
    ring
  have hcont : ContinuousOn auxP (Icc u 2) := fun x hx ↦
    (hasDerivAt_auxP (lt_trans zero_lt_one (lt_of_lt_of_le hu.1 hx.1))).continuousAt
      |>.continuousWithinAt
  have hderiv : ∀ x ∈ Ioo u 2, HasDerivAt auxP (auxP' x) x := fun x hx ↦
    hasDerivAt_auxP (lt_trans zero_lt_one (lt_trans hu.1 hx.1))
  rcases exists_hasDerivAt_eq_slope auxP auxP' hu.2 hcont hderiv with ⟨c, hc, hslope⟩
  have hc_neg : auxP' c < 0 := auxP'_neg_of_mem_Ioo ⟨lt_trans hu.1 hc.1, hc.2⟩
  have hdiff_neg : auxP 2 - auxP u < 0 := by
    have hprod := mul_neg_of_neg_of_pos hc_neg (sub_pos.mpr hu.2)
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hu.2))] at hprod
    exact hprod
  linarith

private theorem hasDerivAt_deriv_optimalProfile_of_mem_Ioo {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    HasDerivAt (deriv optimalProfile) (auxP (Real.cos θ + 1) / Real.sin θ ^ 3) θ := by
  have hmem : θ ∈ northernInterval := mem_northernInterval.mpr ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩
  have hsin_ne : Real.sin θ ≠ 0 :=
    sin_ne_zero_of_mem_northernInterval_of_ne_zero hmem (ne_of_gt hθ.1)
  have hu_pos : 0 < Real.cos θ + 1 := by linarith [cos_nonneg_of_mem_northernInterval hmem]
  have hnum := (hasDerivAt_auxPhi hu_pos).comp θ ((Real.hasDerivAt_cos θ).add_const (1 : ℝ))
  have hden := (Real.hasDerivAt_sin θ).pow 2
  have hdiv := hnum.div hden (pow_ne_zero 2 hsin_ne)
  have hev : deriv optimalProfile =ᶠ[nhds θ]
      (auxPhi ∘ fun t ↦ Real.cos t + 1) / Real.sin ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    exact (hasDerivAt_optimalProfile_of_pos ⟨ht.1, le_of_lt ht.2⟩).deriv
  refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
  set u : ℝ := Real.cos θ + 1
  have hcos_eq : Real.cos θ = u - 1 := by simp [u]
  have hsin2 : Real.sin θ ^ 2 = u * (2 - u) := by
    have hcs := Real.sin_sq_add_cos_sq θ
    rw [hcos_eq] at hcs
    linarith
  simp only [Pi.pow_apply, Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  rw [auxP, auxPhi, auxPsi]
  field_simp [hsin_ne]
  have hu_def : Real.cos θ + 1 = u := rfl
  rw [hu_def, hsin2, hcos_eq]
  ring

/-- Strict positivity of the second derivative of `optimalProfile` on `(0, π / 2)`:
`f*''(θ) > 0` for all `θ ∈ (0, π / 2)`. -/
theorem secondDeriv_optimalProfile_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    0 < deriv (deriv optimalProfile) θ := by
  have hmem : θ ∈ northernInterval := mem_northernInterval.mpr ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩
  rw [(hasDerivAt_deriv_optimalProfile_of_mem_Ioo hθ).deriv]
  have hcos_pos : 0 < Real.cos θ := cos_pos_of_mem_northernInterval_of_lt hmem hθ.2
  have hcos_lt_one : Real.cos θ < 1 := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by linarith [Real.pi_pos, hθ.2]) hθ.1
    simpa using hlt
  have hu : Real.cos θ + 1 ∈ Ioo (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hsin_pos : 0 < Real.sin θ :=
    sin_pos_of_mem_northernInterval_of_ne_zero hmem (ne_of_gt hθ.1)
  exact div_pos (auxP_pos_of_mem_Ioo hu) (pow_pos hsin_pos 3)

/-- Strict convexity of the minimal-stress radial profile `optimalProfile` on `[0, π / 2]`. -/
theorem strictConvexOn_optimalProfile :
    StrictConvexOn ℝ northernInterval optimalProfile := by
  refine strictConvexOn_of_deriv2_pos ?_ isAdmissibleProfile_optimalProfile.continuousOn ?_
  · rw [northernInterval_def]
    exact convex_Icc 0 (Real.pi / 2)
  · intro θ hθ
    rw [northernInterval_def, interior_Icc] at hθ
    exact secondDeriv_optimalProfile_pos hθ

/-- Strict secant domination on the interior `(0, π / 2)`: the optimal profile lies strictly below
the equator-radius-matched linear GGV secant line connecting `(0, 0)` and `(π / 2, 2 log 2)`. -/
theorem optimalProfile_lt_rescaledGGVProfile {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    optimalProfile θ < rescaledGGVProfile θ := by
  let b : ℝ := θ / (Real.pi / 2)
  let a : ℝ := 1 - b
  have hb_pos : 0 < b := div_pos hθ.1 zero_lt_half_pi
  have hb_lt_one : b < 1 := (div_lt_one zero_lt_half_pi).mpr hθ.2
  have ha_pos : 0 < a := sub_pos.mpr hb_lt_one
  have hab : a + b = 1 := sub_add_cancel 1 b
  have hconv := strictConvexOn_optimalProfile.2 zero_mem_northernInterval
    half_pi_mem_northernInterval (ne_of_lt zero_lt_half_pi) ha_pos hb_pos hab
  have hcomb : a • (0 : ℝ) + b • (Real.pi / 2) = θ := by
    simp only [smul_eq_mul, mul_zero, zero_add, b]
    exact div_mul_cancel₀ θ (ne_of_gt zero_lt_half_pi)
  have hrhs : a • optimalProfile 0 + b • optimalProfile (Real.pi / 2) = rescaledGGVProfile θ := by
    rw [optimalProfile_zero, optimalProfile_half_pi, rescaledGGVProfile_apply]
    simp only [smul_eq_mul, mul_zero, zero_add, b]
    field_simp [Real.pi_ne_zero]
    ring
  rwa [hcomb, hrhs] at hconv

/-- Strict suboptimality of the equator-radius-matched linear GGV profile for `flatStress`:
`flatStress optimalProfile < flatStress rescaledGGVProfile`. -/
theorem flatStress_optimalProfile_lt_rescaledGGVProfile :
    flatStress optimalProfile < flatStress rescaledGGVProfile := by
  refine lt_of_le_of_ne (flatStress_optimalProfile_le isAdmissibleProfile_rescaledGGVProfile) ?_
  intro heq
  have h_eqon :=
    (flatStress_eq_optimalProfile_iff isAdmissibleProfile_rescaledGGVProfile).mp heq.symm
  have hmid_ioo : Real.pi / 4 ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmid_mem : Real.pi / 4 ∈ northernInterval :=
    mem_northernInterval.mpr ⟨le_of_lt hmid_ioo.1, le_of_lt hmid_ioo.2⟩
  have hlt := optimalProfile_lt_rescaledGGVProfile hmid_ioo
  linarith [h_eqon hmid_mem]

/-- Strict suboptimality of the equator-radius-matched linear GGV profile for the two-component
stress functional: `stress2D optimalProfile 0 < stress2D rescaledGGVProfile 0`. -/
theorem stress2D_optimalProfile_lt_rescaledGGVProfile :
    stress2D optimalProfile 0 < stress2D rescaledGGVProfile 0 := by
  have hmono : ∀ θ ∈ northernInterval, 0 ≤ derivWithin rescaledGGVProfile northernInterval θ := by
    intro θ hθ
    have hd : HasDerivAt rescaledGGVProfile (4 * Real.log 2 / Real.pi) θ := by
      have hlin := (hasDerivAt_id' θ).const_mul (4 * Real.log 2 / Real.pi)
      refine (hlin.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ (rescaledGGVProfile_def t).symm)).congr_deriv ?_
      ring
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_northernInterval θ hθ)]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  rw [stress2D_optimalProfile_zero, stress2D_zero_eq_flatStress hmono]
  exact flatStress_optimalProfile_lt_rescaledGGVProfile

end Papers.arxiv_2204_02798
