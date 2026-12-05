module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav V. Saenko, "The calculation of
   the probability density and distribution function of a strictly stable law in the vicinity of
   zero", arXiv:2210.06920 (v1), https://arxiv.org/abs/2210.06920, DOI:
   https://doi.org/10.3390/math10203861. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06920.Defs
public import Papers.arxiv_2210_06920.DensityExpansion
public import Papers.arxiv_2210_06920.DistributionExpansion
public import Papers.arxiv_2210_06920.GammaStirling
public import Papers.arxiv_2210_06920.InversionAndZeroCDF

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Cauchy
import TauCeti.Probability.Distributions.Dirac

/-!
# Intended-Domain Non-Vacuity Witnesses and Formal Counterexamples

Provides:
1. Joint non-vacuity witnesses confirming that `IsAdmissibleParam α θ ∧ ¬(α = 1 ∧ |θ| = 1)` is
   inhabited on concrete non-degenerate parameter pairs across all regimes (`0 < α < 1`, `α = 1`,
   `1 < α < 2`, and `α = 2`).
2. Formal counterexamples on the genuine carriers `strictlyStableMeasure`, `strictlyStablePDF`,
   `strictlyStableCDF`, `densityRemainder`, `cdfRemainder`, `densityThreshold`, and `cdfThreshold`
   demonstrating each statement discrepancy documented in `## Formalization Notes` of
   `Papers/arxiv_2210_06920/README.md`.

## Main declarations

* `Papers.arxiv_2210_06920.exists_nondeg_admissible_lt_one`,
  `Papers.arxiv_2210_06920.exists_nondeg_admissible_eq_one`,
  `Papers.arxiv_2210_06920.exists_nondeg_admissible_gt_one`,
  `Papers.arxiv_2210_06920.exists_nondeg_admissible_gaussian`: joint non-vacuity witnesses.
* `Papers.arxiv_2210_06920.strictlyStableMeasure_one_one`,
  `Papers.arxiv_2210_06920.strictlyStableMeasure_one_neg_one`,
  `Papers.arxiv_2210_06920.strictlyStableCDF_one_one`,
  `Papers.arxiv_2210_06920.strictlyStableCDF_one_neg_one`,
  `Papers.arxiv_2210_06920.not_integrableOn_halfline_one_one`,
  `Papers.arxiv_2210_06920.strictlyStableCDF_one_one_ne_expansion`,
  `Papers.arxiv_2210_06920.cauchy_cdf_denom_eq_zero_at_boundary`,
  `Papers.arxiv_2210_06920.tendsto_strictlyStableCDF_one_nhdsLT_one_of_ne`,
  `Papers.arxiv_2210_06920.tendsto_strictlyStableCDF_one_nhdsLT_one_at_one`: degenerate boundary
  counterexamples and `θ → 1⁻` limit analysis at `α = 1, θ = ±1`.
* `Papers.arxiv_2210_06920.counterexample_densityRemainder_unadjusted_bound`,
  `Papers.arxiv_2210_06920.counterexample_densityRemainder_unadjusted_bound_for_all_small`,
  `Papers.arxiv_2210_06920.counterexample_densityThreshold_unadjusted`,
  `Papers.arxiv_2210_06920.counterexample_densityThreshold_unadjusted_for_all_small`:
  pointwise and asymptotic (`x → 0`, `ε → 0`) refutations of `\label{eq:absRN}` and
  `\label{eq:x_eps}` when `θ ≠ 0`.
* `Papers.arxiv_2210_06920.counterexample_cdfRemainder_and_threshold_unadjusted`,
  `Papers.arxiv_2210_06920.counterexample_cdfRemainder_unadjusted_bound_for_all_small`,
  `Papers.arxiv_2210_06920.counterexample_cdfThreshold_unadjusted_for_all_small`:
  pointwise and asymptotic (`x → 0`, `ε → 0`) refutations of `\label{eq:RGN0}` and
  `\label{eq:x_eps_cdf}` when `θ ≠ 0`.
* `Papers.arxiv_2210_06920.counterexample_sin_na_lower_limit`: refutation at `n = 1, φ = π / 2`
  of `\label{eq:sin_na}` with lower summation index `k = 1`.
* `Papers.arxiv_2210_06920.counterexample_corollary_lt_one_boundary`,
  `Papers.arxiv_2210_06920.counterexample_corollary1_zero_x`,
  `Papers.arxiv_2210_06920.counterexample_corollary1_lt_one_zero_x`,
  `Papers.arxiv_2210_06920.counterexample_corollary2_one_boundary`: boundary and `x = 0`
  convergence exceptions for Corollaries 1 and 2.

## Source correspondence

* `SLAsymptotics_v3_eng.tex` (`arXiv:2210.06920v1`):
  - Lemma `\label{eq:InverseFormula}` (lines 41–50) and Eq. `\label{eq:Gx_a1}` (lines 77–80).
  - Theorem 1 `\label{th:gx0_expan}`, `\label{eq:x_eps}` (lines 101–111 & 375).
  - Corollary 1 `\label{corol:gN0_a><1}` (lines 192–207).
  - Eq. `\label{eq:sin_na}` (line 352).
  - Theorem 2 `\label{th:Gx0_expan}`, `\label{eq:x_eps_cdf}`
    (lines 415–425 & 613).
  - Corollary 2 `\label{corol:GN0_a><1}` (lines 473–488).
  - Section 6 Eq. `\label{eq:RN_zlt}` equality remark (lines 688–696).

## Formalization notes

* Formalizes every counterexample catalogued in `## Formalization Notes` of
  `Papers/arxiv_2210_06920/README.md`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2210_06920

/-! ### Joint Non-Vacuity Witnesses Across Parameter Regimes -/

/-- Non-vacuity witness in the sub-Gaussian skewed regime `0 < α < 1`, `θ ≠ 0`
(`α = 1 / 2`, `θ = 1 / 2`). -/
theorem exists_nondeg_admissible_lt_one :
    ∃ α θ : ℝ, 0 < α ∧ α < 1 ∧ θ ≠ 0 ∧ IsAdmissibleParam α θ ∧ ¬(α = 1 ∧ |θ| = 1) := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  rw [isAdmissibleParam_iff]
  norm_num

/-- Non-vacuity witness in the asymmetric Cauchy regime `α = 1`, `-1 < θ < 1`, `θ ≠ 0`
(`α = 1`, `θ = 1 / 2`). -/
theorem exists_nondeg_admissible_eq_one :
    ∃ α θ : ℝ, α = 1 ∧ θ ≠ 0 ∧ IsAdmissibleParam α θ ∧ ¬(α = 1 ∧ |θ| = 1) := by
  refine ⟨1, 1 / 2, rfl, by norm_num, ?_, by norm_num⟩
  rw [isAdmissibleParam_iff]
  norm_num

/-- Non-vacuity witness in the super-Cauchy skewed regime `1 < α < 2`, `θ ≠ 0`
(`α = 3 / 2`, `θ = 1 / 6`). -/
theorem exists_nondeg_admissible_gt_one :
    ∃ α θ : ℝ, 1 < α ∧ α < 2 ∧ θ ≠ 0 ∧ IsAdmissibleParam α θ ∧ ¬(α = 1 ∧ |θ| = 1) := by
  refine ⟨3 / 2, 1 / 6, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  rw [isAdmissibleParam_iff]
  norm_num

/-- Non-vacuity witness at the Gaussian endpoint `α = 2`, `θ = 0`. -/
theorem exists_nondeg_admissible_gaussian :
    ∃ α θ : ℝ, α = 2 ∧ IsAdmissibleParam α θ ∧ ¬(α = 1 ∧ |θ| = 1) := by
  refine ⟨2, 0, rfl, ?_, by norm_num⟩
  rw [isAdmissibleParam_iff]
  norm_num

/-! ### Counterexamples at the Degenerate Boundary `α = 1, θ = ±1` -/

/-- Admissibility of the degenerate boundary parameters `α = 1, θ = 1`. -/
theorem admissible_one_one : IsAdmissibleParam 1 1 := by
  rw [isAdmissibleParam_iff]
  norm_num

/-- Admissibility of the degenerate boundary parameters `α = 1, θ = -1`. -/
theorem admissible_one_neg_one : IsAdmissibleParam 1 (-1) := by
  rw [isAdmissibleParam_iff]
  norm_num

/-- At `α = 1, θ = 1`, `strictlyStableMeasure 1 1 1` is the point mass `Measure.dirac 1`. -/
theorem strictlyStableMeasure_one_one :
    strictlyStableMeasure 1 1 1 = Measure.dirac 1 := by
  rw [strictlyStableMeasure_one, one_mul, mul_one, Real.sin_pi_div_two, Real.cos_pi_div_two,
    mul_zero, Real.toNNReal_zero, ProbabilityTheory.cauchyMeasure_zero_scale]

/-- At `α = 1, θ = -1`, `strictlyStableMeasure 1 (-1) 1` is the point mass `Measure.dirac (-1)`. -/
theorem strictlyStableMeasure_one_neg_one :
    strictlyStableMeasure 1 (-1) 1 = Measure.dirac (-1) := by
  rw [strictlyStableMeasure_one, one_mul, mul_neg_one, Real.sin_neg, Real.sin_pi_div_two,
    Real.cos_neg, Real.cos_pi_div_two, mul_zero, Real.toNNReal_zero,
    ProbabilityTheory.cauchyMeasure_zero_scale]

/-- At `α = 1, θ = 1`, `strictlyStableCDF 1 1` is the unit step function at `1`. -/
theorem strictlyStableCDF_one_one (x : ℝ) :
    strictlyStableCDF 1 1 x = if 1 ≤ x then 1 else 0 := by
  rw [strictlyStableCDF_def, strictlyStableMeasure_one_one, TauCeti.Probability.cdf_dirac]

/-- At `α = 1, θ = -1`, `strictlyStableCDF 1 (-1)` is the unit step function at `-1`. -/
theorem strictlyStableCDF_one_neg_one (x : ℝ) :
    strictlyStableCDF 1 (-1) x = if -1 ≤ x then 1 else 0 := by
  rw [strictlyStableCDF_def, strictlyStableMeasure_one_neg_one, TauCeti.Probability.cdf_dirac]

/-- At `α = 1, θ = 1`, the half-line inversion integrand in `\label{eq:InverseFormula}` has
constant modulus `1` on `(0, ∞)` and is therefore not Lebesgue integrable. -/
theorem not_integrableOn_halfline_one_one (x : ℝ) :
    ¬ IntegrableOn
      (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * strictlyStableCF t 1 (-1) 1)
      (Ioi (0 : ℝ)) := by
  intro hint
  have hnorm :
      (fun t : ℝ ↦ ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * strictlyStableCF t 1 (-1) 1‖) =
        fun _ : ℝ ↦ (1 : ℝ) := by
    funext t
    rw [norm_mul, show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_strictlyStableCF]
    simp
  have hint1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (0 : ℝ)) := by
    rw [← hnorm]
    exact hint.norm
  have hlt := (integrableOn_const_iff (C := (1 : ℝ)) (s := Ioi (0 : ℝ))).mp hint1
  rcases hlt with h0 | hfin
  · norm_num at h0
  · simp [Real.volume_Ioi] at hfin

/-- At `α = 1, θ = 1`, `strictlyStableMeasure 1 1 1` is `Measure.dirac 1`, so
`G(1, 1, 1) = 1 ≠ (1 - 1) / 2 + G_N^0(1, 1, 1) = 0` for every `N : ℕ`. -/
theorem strictlyStableCDF_one_one_ne_expansion (N : ℕ) :
    strictlyStableCDF 1 1 1 ≠ (1 - 1) / 2 + cdfPartialSum N 1 1 1 := by
  rw [strictlyStableCDF_one_one, cdfPartialSum_eq_zero_of_abs_theta_eq_one (by norm_num) N 1 1]
  simp

/-- At the admissible boundary parameters `α = 1, θ = ±1`, the denominator
`cos (π / 2 * θ)` in Eq. `\label{eq:Gx_a1}` vanishes. -/
theorem cauchy_cdf_denom_eq_zero_at_boundary :
    Real.cos (π / 2 * 1) = 0 ∧ Real.cos (π / 2 * (-1)) = 0 := by
  simp

private lemma tendsto_cos_pi_half_mul_nhdsLT_one :
    Tendsto (fun θ : ℝ ↦ Real.cos (π / 2 * θ)) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous (fun θ : ℝ ↦ Real.cos (π / 2 * θ)) := by fun_prop
    simpa [Real.cos_pi_div_two] using ((hcont.tendsto 1).mono_left nhdsWithin_le_nhds)
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with θ hθ
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos, hθ.1], by nlinarith [pi_pos, hθ.2]⟩

private lemma cauchy_cdf_formula_eventuallyEq_nhdsLT_one (x : ℝ) :
    (fun θ : ℝ ↦
        1 / 2 + π⁻¹ * Real.arctan ((x - Real.sin (π / 2 * θ)) / Real.cos (π / 2 * θ))) =ᶠ[𝓝[<] 1]
      fun θ : ℝ ↦ strictlyStableCDF 1 θ x := by
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with θ hθ
  exact (strictlyStableCDF_one hθ.1 hθ.2 x).symm

/-- As `θ → 1⁻`, Eq. `\label{eq:Gx_a1}` (`strictlyStableCDF 1 θ x` for `-1 < θ < 1`) converges
to `strictlyStableCDF 1 1 x` for every `x ≠ 1`. -/
theorem tendsto_strictlyStableCDF_one_nhdsLT_one_of_ne {x : ℝ} (hx : x ≠ 1) :
    Tendsto (fun θ : ℝ ↦
        1 / 2 + π⁻¹ * Real.arctan ((x - Real.sin (π / 2 * θ)) / Real.cos (π / 2 * θ)))
      (𝓝[<] 1) (𝓝 (strictlyStableCDF 1 1 x)) ∧
      Tendsto (fun θ : ℝ ↦ strictlyStableCDF 1 θ x) (𝓝[<] 1) (𝓝 (strictlyStableCDF 1 1 x)) := by
  have hnum : Tendsto (fun θ : ℝ ↦ x - Real.sin (π / 2 * θ)) (𝓝[<] 1) (𝓝 (x - 1)) := by
    have hcont : Continuous (fun θ : ℝ ↦ x - Real.sin (π / 2 * θ)) := by fun_prop
    simpa [Real.sin_pi_div_two] using ((hcont.tendsto 1).mono_left nhdsWithin_le_nhds)
  have hinv : Tendsto (fun θ : ℝ ↦ (Real.cos (π / 2 * θ))⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_cos_pi_half_mul_nhdsLT_one
  have hform :
      Tendsto (fun θ : ℝ ↦
          1 / 2 + π⁻¹ * Real.arctan ((x - Real.sin (π / 2 * θ)) / Real.cos (π / 2 * θ)))
        (𝓝[<] 1) (𝓝 (strictlyStableCDF 1 1 x)) := by
    rw [strictlyStableCDF_one_one]
    rcases lt_or_gt_of_ne hx with hxlt | hxgt
    · have hdiv : Tendsto (fun θ : ℝ ↦ (x - Real.sin (π / 2 * θ)) / Real.cos (π / 2 * θ))
          (𝓝[<] 1) atBot := by
        simpa [div_eq_mul_inv] using Filter.Tendsto.neg_mul_atTop (sub_neg.mpr hxlt) hnum hinv
      have harctan :
          Tendsto (fun θ : ℝ ↦ Real.arctan ((x - Real.sin (π / 2 * θ)) / Real.cos (π / 2 * θ)))
            (𝓝[<] 1) (𝓝 (-(π / 2))) :=
        (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hdiv
      have hlim :
          Tendsto (fun θ : ℝ ↦
              1 / 2 + π⁻¹ * Real.arctan ((x - Real.sin (π / 2 * θ)) / Real.cos (π / 2 * θ)))
            (𝓝[<] 1) (𝓝 (1 / 2 + π⁻¹ * (-(π / 2)))) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul harctan)
      rw [show (1 / 2 : ℝ) + π⁻¹ * (-(π / 2)) = 0 by field_simp [Real.pi_ne_zero]; ring] at hlim
      simpa [hxlt.not_ge] using hlim
    · have hdiv : Tendsto (fun θ : ℝ ↦ (x - Real.sin (π / 2 * θ)) / Real.cos (π / 2 * θ))
          (𝓝[<] 1) atTop := by
        simpa [div_eq_mul_inv] using Filter.Tendsto.pos_mul_atTop (sub_pos.mpr hxgt) hnum hinv
      have harctan :
          Tendsto (fun θ : ℝ ↦ Real.arctan ((x - Real.sin (π / 2 * θ)) / Real.cos (π / 2 * θ)))
            (𝓝[<] 1) (𝓝 (π / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hdiv
      have hlim :
          Tendsto (fun θ : ℝ ↦
              1 / 2 + π⁻¹ * Real.arctan ((x - Real.sin (π / 2 * θ)) / Real.cos (π / 2 * θ)))
            (𝓝[<] 1) (𝓝 (1 / 2 + π⁻¹ * (π / 2))) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul harctan)
      rw [show (1 / 2 : ℝ) + π⁻¹ * (π / 2) = 1 by field_simp [Real.pi_ne_zero]; ring] at hlim
      simpa [hxgt.le] using hlim
  exact ⟨hform, hform.congr' (cauchy_cdf_formula_eventuallyEq_nhdsLT_one x)⟩

/-- At `x = 1`, as `θ → 1⁻`, Eq. `\label{eq:Gx_a1}` (`strictlyStableCDF 1 θ 1` for `-1 < θ < 1`)
converges to `1 / 2 ≠ 1 = strictlyStableCDF 1 1 1`. -/
theorem tendsto_strictlyStableCDF_one_nhdsLT_one_at_one :
    Tendsto (fun θ : ℝ ↦
        1 / 2 + π⁻¹ * Real.arctan ((1 - Real.sin (π / 2 * θ)) / Real.cos (π / 2 * θ)))
      (𝓝[<] 1) (𝓝 (1 / 2)) ∧
      Tendsto (fun θ : ℝ ↦ strictlyStableCDF 1 θ 1) (𝓝[<] 1) (𝓝 (1 / 2)) ∧
      (1 / 2 : ℝ) ≠ strictlyStableCDF 1 1 1 := by
  have heq :
      (fun θ : ℝ ↦ (1 - Real.sin (π / 2 * θ)) / Real.cos (π / 2 * θ)) =ᶠ[𝓝[<] 1]
        fun θ : ℝ ↦ Real.cos (π / 2 * θ) / (1 + Real.sin (π / 2 * θ)) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with θ hθ
    have harg_pos : 0 < π / 2 * θ := mul_pos (by positivity) hθ.1
    have harg_lt : π / 2 * θ < π / 2 := mul_lt_of_lt_one_right (by positivity) hθ.2
    have hcos_pos : 0 < Real.cos (π / 2 * θ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], harg_lt⟩
    have hsin_pos : 0 < Real.sin (π / 2 * θ) :=
      Real.sin_pos_of_pos_of_lt_pi harg_pos (by linarith [pi_pos])
    have hadd_pos : 0 < 1 + Real.sin (π / 2 * θ) := by positivity
    rw [div_eq_div_iff hcos_pos.ne' hadd_pos.ne']
    have hsq := Real.sin_sq_add_cos_sq (π / 2 * θ)
    linarith
  have hcos0 : Tendsto (fun θ : ℝ ↦ Real.cos (π / 2 * θ)) (𝓝[<] 1) (𝓝 0) :=
    tendsto_cos_pi_half_mul_nhdsLT_one.mono_right nhdsWithin_le_nhds
  have hden : Tendsto (fun θ : ℝ ↦ 1 + Real.sin (π / 2 * θ)) (𝓝[<] 1) (𝓝 2) := by
    have hcont : Continuous (fun θ : ℝ ↦ 1 + Real.sin (π / 2 * θ)) := by fun_prop
    have h1 : Tendsto (fun θ : ℝ ↦ 1 + Real.sin (π / 2 * θ)) (𝓝[<] 1) (𝓝 (1 + 1)) := by
      simpa [Real.sin_pi_div_two] using ((hcont.tendsto 1).mono_left nhdsWithin_le_nhds)
    simpa [show (1 + 1 : ℝ) = 2 by norm_num] using h1
  have hdiv : Tendsto (fun θ : ℝ ↦ (1 - Real.sin (π / 2 * θ)) / Real.cos (π / 2 * θ))
      (𝓝[<] 1) (𝓝 0) := by
    refine Tendsto.congr' heq.symm ?_
    have hq : Tendsto (fun θ : ℝ ↦ Real.cos (π / 2 * θ) / (1 + Real.sin (π / 2 * θ)))
        (𝓝[<] 1) (𝓝 (0 / 2)) := by
      simpa [Pi.div_def] using hcos0.div hden (by norm_num)
    simpa using hq
  have hform :
      Tendsto (fun θ : ℝ ↦
          1 / 2 + π⁻¹ * Real.arctan ((1 - Real.sin (π / 2 * θ)) / Real.cos (π / 2 * θ)))
        (𝓝[<] 1) (𝓝 (1 / 2)) := by
    have harctan :
        Tendsto (fun θ : ℝ ↦ Real.arctan ((1 - Real.sin (π / 2 * θ)) / Real.cos (π / 2 * θ)))
          (𝓝[<] 1) (𝓝 (Real.arctan 0)) :=
      (Real.continuous_arctan.tendsto 0).comp hdiv
    rw [Real.arctan_zero] at harctan
    have hlim :
        Tendsto (fun θ : ℝ ↦
            1 / 2 + π⁻¹ * Real.arctan ((1 - Real.sin (π / 2 * θ)) / Real.cos (π / 2 * θ)))
          (𝓝[<] 1) (𝓝 (1 / 2 + π⁻¹ * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul harctan)
    simpa using hlim
  refine ⟨hform, hform.congr' (cauchy_cdf_formula_eventuallyEq_nhdsLT_one 1), ?_⟩
  rw [strictlyStableCDF_one_one]
  norm_num

/-! ### Counterexamples to Unadjusted Remainder Bounds & Thresholds (`θ ≠ 0`) -/

/-- Counterexample to the unadjusted remainder bound `\label{eq:absRN}` when `θ ≠ 0`:
at `α = 1, θ = 1 / 2, N = 0, x = sin(π / 4)`, `|R_0^0(x, 1, 1/2)| = (π cos(π / 4))⁻¹ > π⁻¹`. -/
theorem counterexample_densityRemainder_unadjusted_bound :
    IsAdmissibleParam 1 (1 / 2) ∧ ¬((1 : ℝ) = 1 ∧ |(1 / 2 : ℝ)| = 1) ∧
      (1 * π)⁻¹ * (|Real.sin (π / 4)| ^ 0 / ((0 : ℕ).factorial : ℝ)) *
          Real.Gamma ((0 + 1 : ℝ) / 1) <
        |densityRemainder 0 (Real.sin (π / 4)) 1 (1 / 2)| := by
  refine ⟨?_, by norm_num, ?_⟩
  · rw [isAdmissibleParam_iff]
    norm_num
  · have hrhs :
        (1 * π)⁻¹ * (|Real.sin (π / 4)| ^ 0 / ((0 : ℕ).factorial : ℝ)) *
          Real.Gamma ((0 + 1 : ℝ) / 1) = π⁻¹ := by
      simp
    rw [hrhs, densityRemainder_def, densityPartialSum_zero, sub_zero,
      strictlyStablePDF_one (by norm_num) (by norm_num)]
    have harg : π * (1 / 2 : ℝ) / 2 = π / 4 := by ring
    rw [harg]
    have hcos_pos : 0 < Real.cos (π / 4) := by
      rw [Real.cos_pi_div_four]
      positivity
    have hcos_lt : Real.cos (π / 4) < 1 := by
      rw [Real.cos_pi_div_four]
      have hsq : Real.sqrt 2 < 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hden :
        Real.sin (π / 4) ^ 2 - 2 * Real.sin (π / 4) * Real.sin (π / 4) + 1 =
          Real.cos (π / 4) ^ 2 := by
      have hid := Real.sin_sq_add_cos_sq (π / 4)
      linarith
    rw [hden]
    have hval : Real.cos (π / 4) / (π * Real.cos (π / 4) ^ 2) = (π * Real.cos (π / 4))⁻¹ := by
      field_simp [Real.pi_ne_zero, hcos_pos.ne']
    rw [hval, abs_of_pos (inv_pos.mpr (mul_pos Real.pi_pos hcos_pos))]
    exact inv_strictAnti₀ (mul_pos Real.pi_pos hcos_pos)
      (mul_lt_of_lt_one_right Real.pi_pos hcos_lt)

/-- Counterexample to the unadjusted threshold `\label{eq:x_eps}` when `θ ≠ 0`:
at `α = 1, θ = 3 / 4, N = 1, ε = sin(3π / 8) / π`, `x = x_ε^1 = sin(3π / 8)` satisfies
`|x| ≤ x_ε^1`, yet `|R_1^0(x, 1, 3/4)| > ε`. -/
theorem counterexample_densityThreshold_unadjusted :
    let eps : ℝ := Real.sin (3 * π / 8) / π
    let x : ℝ := densityThreshold 1 1 eps
    IsAdmissibleParam 1 (3 / 4) ∧ ¬((1 : ℝ) = 1 ∧ |(3 / 4 : ℝ)| = 1) ∧ 0 < eps ∧
      |x| ≤ densityThreshold 1 1 eps ∧ eps < |densityRemainder 1 x 1 (3 / 4)| := by
  intro eps x
  have h38_pos : 0 < 3 * π / 8 := by positivity
  have h38_lt : 3 * π / 8 < π := by nlinarith [pi_pos]
  have hsin38_pos : 0 < Real.sin (3 * π / 8) := Real.sin_pos_of_pos_of_lt_pi h38_pos h38_lt
  have heps : 0 < eps := div_pos hsin38_pos Real.pi_pos
  have hx_eq : x = Real.sin (3 * π / 8) := by
    dsimp only [x, eps]
    rw [densityThreshold_def]
    simp only [one_mul, Nat.factorial_one, Nat.cast_one, mul_one, div_one, Real.rpow_one]
    rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.Gamma_two, div_one]
    field_simp [Real.pi_ne_zero]
  refine ⟨?_, by norm_num, heps, (abs_of_pos (hx_eq ▸ hsin38_pos)).le, ?_⟩
  · rw [isAdmissibleParam_iff]
    norm_num
  · rw [hx_eq, densityRemainder_def, densityPartialSum_def, strictlyStablePDF_one
      (by norm_num) (by norm_num)]
    have harg1 : π * (3 / 4 : ℝ) / 2 = 3 * π / 8 := by ring
    rw [harg1]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_zero, zero_add, Nat.cast_one, div_one, Real.Gamma_one, mul_one, one_mul]
    rw [show π / 2 * (1 - 3 / 4 : ℝ) = π / 8 by ring]
    have hcos_eq : Real.cos (3 * π / 8) = Real.sin (π / 8) := by
      rw [show 3 * π / 8 = π / 2 - π / 8 by ring, Real.cos_pi_div_two_sub]
    have hsin18_pos : 0 < Real.sin (π / 8) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
    have hden :
        Real.sin (3 * π / 8) ^ 2 - 2 * Real.sin (3 * π / 8) * Real.sin (3 * π / 8) + 1 =
          Real.sin (π / 8) ^ 2 := by
      rw [← hcos_eq]
      have hid := Real.sin_sq_add_cos_sq (3 * π / 8)
      linarith
    rw [hden, hcos_eq]
    have hpdf_val : Real.sin (π / 8) / (π * Real.sin (π / 8) ^ 2) =
        (π * Real.sin (π / 8))⁻¹ := by
      field_simp [Real.pi_ne_zero, hsin18_pos.ne']
    rw [hpdf_val]
    have hsin18_lt_half : Real.sin (π / 8) < 1 / 2 := by
      have h1 : Real.sin (π / 8) < π / 8 := Real.sin_lt (by positivity)
      linarith [Real.pi_lt_four]
    have hsin38_le_one : Real.sin (3 * π / 8) ≤ 1 := Real.sin_le_one _
    have hdiff_pos :
        0 < (π * Real.sin (π / 8))⁻¹ - π⁻¹ * Real.sin (π / 8) := by
      have h1 : 2 * π⁻¹ < (π * Real.sin (π / 8))⁻¹ := by
        rw [mul_inv]
        have hinv_gt : 2 < (Real.sin (π / 8))⁻¹ := by
          rw [← one_div, lt_div_iff₀ hsin18_pos]
          linarith
        nlinarith [inv_pos.mpr Real.pi_pos]
      have h2 : π⁻¹ * Real.sin (π / 8) < π⁻¹ :=
        mul_lt_of_lt_one_right (inv_pos.mpr Real.pi_pos) (by linarith)
      linarith [inv_pos.mpr Real.pi_pos]
    rw [abs_of_pos hdiff_pos]
    have h1 : 2 * π⁻¹ < (π * Real.sin (π / 8))⁻¹ := by
      rw [mul_inv]
      have hinv_gt : 2 < (Real.sin (π / 8))⁻¹ := by
        rw [← one_div, lt_div_iff₀ hsin18_pos]
        linarith
      nlinarith [inv_pos.mpr Real.pi_pos]
    have h2 : π⁻¹ * Real.sin (π / 8) < (1 / 2) * π⁻¹ := by
      nlinarith [inv_pos.mpr Real.pi_pos]
    have heps_le : eps ≤ π⁻¹ := by
      dsimp only [eps]
      rw [div_eq_mul_inv]
      nlinarith [inv_pos.mpr Real.pi_pos]
    linarith [inv_pos.mpr Real.pi_pos]

/-- Counterexample to the unadjusted CDF remainder bound `\label{eq:RGN0}` and threshold
`\label{eq:x_eps_cdf}` when `θ ≠ 0`: at `α = 1, θ = 3 / 4, N = 0, x = 1, ε = π⁻¹`,
`|1| ≤ cdfThreshold 0 1 π⁻¹`, yet `|ℛ_0^0(1, 1, 3/4)| > 3 / 8 > π⁻¹`. -/
theorem counterexample_cdfRemainder_and_threshold_unadjusted :
    IsAdmissibleParam 1 (3 / 4) ∧ ¬((1 : ℝ) = 1 ∧ |(3 / 4 : ℝ)| = 1) ∧
      |(1 : ℝ)| ≤ cdfThreshold 0 1 π⁻¹ ∧
      |(1 : ℝ)| ^ (0 + 1) / (1 * π * ((0 + 1).factorial : ℝ)) *
          Real.Gamma ((0 + 1 : ℝ) / 1) <
        |cdfRemainder 0 1 1 (3 / 4)| := by
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · rw [isAdmissibleParam_iff]
    norm_num
  · rw [cdfThreshold_def]
    simp [Real.pi_ne_zero]
  · have hrhs :
        |(1 : ℝ)| ^ (0 + 1) / (1 * π * ((0 + 1).factorial : ℝ)) *
          Real.Gamma ((0 + 1 : ℝ) / 1) = π⁻¹ := by
      simp
    rw [hrhs, cdfRemainder_def, cdfPartialSum_zero, sub_zero,
      strictlyStableCDF_one (by norm_num) (by norm_num)]
    have harg : π / 2 * (3 / 4 : ℝ) = 3 * π / 8 := by ring
    rw [harg]
    have hcos_pos : 0 < Real.cos (3 * π / 8) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    have hsin_lt : Real.sin (3 * π / 8) < 1 := by
      have h1 : Real.sin (3 * π / 8) < Real.sin (π / 2) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (by nlinarith [pi_pos]) le_rfl (by nlinarith [pi_pos])
      simpa using h1
    have harctan_pos :
        0 < Real.arctan ((1 - Real.sin (3 * π / 8)) / Real.cos (3 * π / 8)) :=
      Real.arctan_pos.mpr (div_pos (sub_pos.mpr hsin_lt) hcos_pos)
    have hpi_inv : π⁻¹ < 3 / 8 := by
      have h1 : π⁻¹ < 3⁻¹ := inv_strictAnti₀ (by norm_num) Real.pi_gt_three
      linarith
    have hrem_pos :
        0 < 1 / 2 + π⁻¹ * Real.arctan ((1 - Real.sin (3 * π / 8)) / Real.cos (3 * π / 8)) -
          (1 - 3 / 4) / 2 := by
      have hprod : 0 < π⁻¹ * Real.arctan ((1 - Real.sin (3 * π / 8)) / Real.cos (3 * π / 8)) :=
        mul_pos (inv_pos.mpr Real.pi_pos) harctan_pos
      linarith
    rw [abs_of_pos hrem_pos]
    have hprod : 0 < π⁻¹ * Real.arctan ((1 - Real.sin (3 * π / 8)) / Real.cos (3 * π / 8)) :=
      mul_pos (inv_pos.mpr Real.pi_pos) harctan_pos
    linarith

private lemma densityRemainder_one_half_one_eq (x : ℝ) :
    densityRemainder 1 x 1 (1 / 2) - x / π =
      x ^ 2 * (Real.sqrt 2 / 2 - x) / (π * ((x - Real.sqrt 2 / 2) ^ 2 + 1 / 2)) := by
  rw [densityRemainder_def, densityPartialSum_def,
    strictlyStablePDF_one (by norm_num) (by norm_num)]
  have harg1 : π * (1 / 2 : ℝ) / 2 = π / 4 := by ring
  rw [one_mul, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, Nat.cast_zero, zero_add, div_one, Real.Gamma_one, mul_one, harg1,
    show π / 2 * 1 * (1 - 1 / 2 : ℝ) = π / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  set s : ℝ := Real.sqrt 2 / 2
  have hs2 : s ^ 2 = 1 / 2 := by
    dsimp only [s]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hden_eq : x ^ 2 - 2 * x * s + 1 = (x - s) ^ 2 + 1 / 2 := by
    have h1 : (1 : ℝ) - s ^ 2 = 1 / 2 := by linarith [hs2]
    calc
      x ^ 2 - 2 * x * s + 1 = (x - s) ^ 2 + (1 - s ^ 2) := by ring
      _ = (x - s) ^ 2 + 1 / 2 := by rw [h1]
  have hden_pos : 0 < π * ((x - s) ^ 2 + 1 / 2) := by positivity
  rw [hden_eq]
  field_simp [Real.pi_ne_zero, hden_pos.ne']
  have h2s : 2 * s ^ 2 = 1 := by linarith [hs2]
  calc
    s * (2 - ((x - s) ^ 2 * 2 + 1)) - x * ((x - s) ^ 2 * 2 + 1)
        = s - x + (x - s) * (2 * s ^ 2) + 2 * s * x ^ 2 - 2 * x ^ 3 := by ring
    _ = s - x + (x - s) * 1 + 2 * s * x ^ 2 - 2 * x ^ 3 := by rw [h2s]
    _ = x ^ 2 * 2 * (s - x) := by ring

/-- Asymptotic (`x → 0`) counterexample to the unadjusted density remainder bound
`\label{eq:absRN}` when `θ ≠ 0`: at `N = 1, α = 1, θ = 1 / 2`, the unadjusted bound is
strictly violated for every `x ∈ (0, √2 / 2)`. -/
theorem counterexample_densityRemainder_unadjusted_bound_for_all_small {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < Real.sqrt 2 / 2) :
    IsAdmissibleParam 1 (1 / 2) ∧ ¬((1 : ℝ) = 1 ∧ |(1 / 2 : ℝ)| = 1) ∧
      (1 * π)⁻¹ * (|x| ^ 1 / ((1 : ℕ).factorial : ℝ)) * Real.Gamma ((1 + 1 : ℝ) / 1) <
        |densityRemainder 1 x 1 (1 / 2)| := by
  refine ⟨by rw [isAdmissibleParam_iff]; norm_num, by norm_num, ?_⟩
  have hgam2 : Real.Gamma ((1 + 1 : ℝ) / 1) = 1 := by
    rw [div_one, show (1 + 1 : ℝ) = 2 by norm_num, Real.Gamma_two]
  have hbound :
      (1 * π)⁻¹ * (|x| ^ 1 / ((1 : ℕ).factorial : ℝ)) * Real.Gamma ((1 + 1 : ℝ) / 1) =
        x / π := by
    rw [abs_of_pos hx0, hgam2]
    norm_num
    ring
  have hdiff_pos : 0 < densityRemainder 1 x 1 (1 / 2) - x / π := by
    rw [densityRemainder_one_half_one_eq]
    have hnum : 0 < x ^ 2 * (Real.sqrt 2 / 2 - x) := mul_pos (sq_pos_of_pos hx0) (sub_pos.mpr hx1)
    have hden : 0 < π * ((x - Real.sqrt 2 / 2) ^ 2 + 1 / 2) := by positivity
    exact div_pos hnum hden
  have hxpi_pos : 0 < x / π := div_pos hx0 Real.pi_pos
  have hrem_pos : 0 < densityRemainder 1 x 1 (1 / 2) := by linarith
  rw [hbound, abs_of_pos hrem_pos]
  linarith

/-- Asymptotic (`ε → 0`) counterexample to the unadjusted density threshold `\label{eq:x_eps}`
when `θ ≠ 0`: at `N = 1, α = 1, θ = 1 / 2`, for every `0 < ε < √2 / (2π)`, the point
`x = densityThreshold 1 1 ε = π ε` satisfies `|x| ≤ densityThreshold 1 1 ε` yet
`|R_1^0(x, 1, 1/2)| > ε`. -/
theorem counterexample_densityThreshold_unadjusted_for_all_small {eps : ℝ}
    (heps0 : 0 < eps) (heps1 : eps < Real.sqrt 2 / (2 * π)) :
    let x : ℝ := densityThreshold 1 1 eps
    IsAdmissibleParam 1 (1 / 2) ∧ ¬((1 : ℝ) = 1 ∧ |(1 / 2 : ℝ)| = 1) ∧
      |x| ≤ densityThreshold 1 1 eps ∧ eps < |densityRemainder 1 x 1 (1 / 2)| := by
  intro x
  have hgam2 : Real.Gamma ((1 + 1 : ℝ) / 1) = 1 := by
    rw [div_one, show (1 + 1 : ℝ) = 2 by norm_num, Real.Gamma_two]
  have hx_eq : x = π * eps := by
    dsimp only [x]
    rw [densityThreshold_def]
    simp only [one_mul, Nat.factorial_one, Nat.cast_one, div_one, Real.rpow_one, mul_one]
    rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.Gamma_two, div_one]
  have hx0 : 0 < x := by rw [hx_eq]; positivity
  have hx1 : x < Real.sqrt 2 / 2 := by
    rw [hx_eq]
    calc
      π * eps < π * (Real.sqrt 2 / (2 * π)) := mul_lt_mul_of_pos_left heps1 Real.pi_pos
      _ = Real.sqrt 2 / 2 := by field_simp [Real.pi_ne_zero]
  have hpt := (counterexample_densityRemainder_unadjusted_bound_for_all_small hx0 hx1).2.2
  have heps_eq :
      (1 * π)⁻¹ * (|x| ^ 1 / ((1 : ℕ).factorial : ℝ)) * Real.Gamma ((1 + 1 : ℝ) / 1) = eps := by
    rw [abs_of_pos hx0, hx_eq, hgam2]
    norm_num
  refine ⟨by rw [isAdmissibleParam_iff]; norm_num, by norm_num, (abs_of_pos hx0).le, ?_⟩
  rwa [heps_eq] at hpt

/-- Asymptotic (`x → 0`) counterexample to the unadjusted CDF remainder bound `\label{eq:RGN0}`
when `θ ≠ 0`: at `N = 1, α = 1, θ = 1 / 2`, the unadjusted bound is strictly violated for
every `x ∈ (0, √2 / 2)`. -/
theorem counterexample_cdfRemainder_unadjusted_bound_for_all_small {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < Real.sqrt 2 / 2) :
    IsAdmissibleParam 1 (1 / 2) ∧ ¬((1 : ℝ) = 1 ∧ |(1 / 2 : ℝ)| = 1) ∧
      |x| ^ (1 + 1) / (1 * π * ((1 + 1).factorial : ℝ)) * Real.Gamma ((1 + 1 : ℝ) / 1) <
        |cdfRemainder 1 x 1 (1 / 2)| := by
  have hadm : IsAdmissibleParam 1 (1 / 2) := by rw [isAdmissibleParam_iff]; norm_num
  have hdeg : ¬((1 : ℝ) = 1 ∧ |(1 / 2 : ℝ)| = 1) := by norm_num
  refine ⟨hadm, hdeg, ?_⟩
  have hgam2 : Real.Gamma ((1 + 1 : ℝ) / 1) = 1 := by
    rw [div_one, show (1 + 1 : ℝ) = 2 by norm_num, Real.Gamma_two]
  have hbound :
      |x| ^ (1 + 1) / (1 * π * ((1 + 1).factorial : ℝ)) * Real.Gamma ((1 + 1 : ℝ) / 1) =
        x ^ 2 / (2 * π) := by
    rw [abs_of_pos hx0, hgam2]
    norm_num [Nat.factorial_two]
    ring
  have hint_line : (∫ ξ in (0 : ℝ)..x, ξ / π) = x ^ 2 / (2 * π) := by
    rw [intervalIntegral.integral_div, integral_id]
    ring
  let g : ℝ → ℝ := fun ξ ↦ ξ ^ 2 * (Real.sqrt 2 / 2 - ξ) / (π * ((ξ - Real.sqrt 2 / 2) ^ 2 + 1 / 2))
  have hg_eq : (fun ξ : ℝ ↦ densityRemainder 1 ξ 1 (1 / 2) - ξ / π) = g :=
    funext densityRemainder_one_half_one_eq
  have hg_cont : Continuous g := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun ξ ↦ ?_
    have hpos : 0 < π * ((ξ - Real.sqrt 2 / 2) ^ 2 + 1 / 2) := by positivity
    exact hpos.ne'
  have hint_g : 0 < ∫ ξ in (0 : ℝ)..x, g ξ := by
    refine intervalIntegral.integral_pos hx0 hg_cont.continuousOn (fun ξ hξ ↦ ?_)
      ⟨x, ⟨hx0.le, le_rfl⟩, ?_⟩
    · have hnum : 0 ≤ ξ ^ 2 * (Real.sqrt 2 / 2 - ξ) :=
        mul_nonneg (sq_nonneg ξ) (sub_nonneg.mpr (hξ.2.trans hx1.le))
      have hden : 0 ≤ π * ((ξ - Real.sqrt 2 / 2) ^ 2 + 1 / 2) := by positivity
      exact div_nonneg hnum hden
    · have hnum : 0 < x ^ 2 * (Real.sqrt 2 / 2 - x) := mul_pos (sq_pos_of_pos hx0) (sub_pos.mpr hx1)
      have hden : 0 < π * ((x - Real.sqrt 2 / 2) ^ 2 + 1 / 2) := by positivity
      exact div_pos hnum hden
  have hint_rem : IntervalIntegrable (fun ξ : ℝ ↦ densityRemainder 1 ξ 1 (1 / 2)) volume 0 x := by
    have hcont : Continuous (fun ξ : ℝ ↦ densityRemainder 1 ξ 1 (1 / 2)) := by
      have heq : (fun ξ : ℝ ↦ densityRemainder 1 ξ 1 (1 / 2)) = fun ξ : ℝ ↦ g ξ + ξ / π := by
        funext ξ
        rw [← hg_eq]
        ring
      rw [heq]
      exact hg_cont.add (continuous_id.div_const π)
    exact hcont.intervalIntegrable 0 x
  have hint_lin : IntervalIntegrable (fun ξ : ℝ ↦ ξ / π) volume 0 x :=
    (continuous_id.div_const π).intervalIntegrable 0 x
  have hdiff_pos : 0 < cdfRemainder 1 x 1 (1 / 2) - x ^ 2 / (2 * π) := by
    rw [cdfRemainder_eq_integral hadm hdeg 1 x, ← hint_line,
      ← intervalIntegral.integral_sub hint_rem hint_lin, hg_eq]
    exact hint_g
  have hpos_rhs : 0 < x ^ 2 / (2 * π) := by positivity
  have hcdf_pos : 0 < cdfRemainder 1 x 1 (1 / 2) := by linarith
  rw [hbound, abs_of_pos hcdf_pos]
  linarith

/-- Asymptotic (`ε → 0`) counterexample to the unadjusted CDF threshold `\label{eq:x_eps_cdf}`
when `θ ≠ 0`: at `N = 1, α = 1, θ = 1 / 2`, for every `0 < ε < 1 / (4π)`, the point
`x = cdfThreshold 1 1 ε = √(2π ε)` satisfies `|x| ≤ cdfThreshold 1 1 ε` yet
`|ℛ_1^0(x, 1, 1/2)| > ε`. -/
theorem counterexample_cdfThreshold_unadjusted_for_all_small {eps : ℝ}
    (heps0 : 0 < eps) (heps1 : eps < 1 / (4 * π)) :
    let x : ℝ := cdfThreshold 1 1 eps
    IsAdmissibleParam 1 (1 / 2) ∧ ¬((1 : ℝ) = 1 ∧ |(1 / 2 : ℝ)| = 1) ∧
      |x| ≤ cdfThreshold 1 1 eps ∧ eps < |cdfRemainder 1 x 1 (1 / 2)| := by
  intro x
  have hgam2 : Real.Gamma ((1 + 1 : ℝ) / 1) = 1 := by
    rw [div_one, show (1 + 1 : ℝ) = 2 by norm_num, Real.Gamma_two]
  have hx_eq : x = (2 * π * eps) ^ (1 / 2 : ℝ) := by
    dsimp only [x]
    rw [cdfThreshold_def]
    simp only [Nat.cast_add, Nat.cast_one, hgam2]
    norm_num [Nat.factorial_two]
    ring_nf
  have hx0 : 0 < x := by
    rw [hx_eq]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hx_sq : x ^ 2 = 2 * π * eps := by
    rw [hx_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have hx1 : x < Real.sqrt 2 / 2 := by
    have hsq : x ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by
      have hs2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hx_sq, hs2]
      calc
        2 * π * eps < 2 * π * (1 / (4 * π)) := mul_lt_mul_of_pos_left heps1 (by positivity)
        _ = 1 / 2 := by field_simp [Real.pi_ne_zero]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hpt := (counterexample_cdfRemainder_unadjusted_bound_for_all_small hx0 hx1).2.2
  have heps_eq :
      |x| ^ (1 + 1) / (1 * π * ((1 + 1).factorial : ℝ)) * Real.Gamma ((1 + 1 : ℝ) / 1) = eps := by
    rw [abs_of_pos hx0, hgam2]
    norm_num [Nat.factorial_two]
    rw [show x ^ 2 = 2 * π * eps from hx_sq]
    field_simp [Real.pi_ne_zero]
  refine ⟨by rw [isAdmissibleParam_iff]; norm_num, by norm_num, (abs_of_pos hx0).le, ?_⟩
  rwa [heps_eq] at hpt

/-! ### Counterexamples to `\label{eq:sin_na}`, Corollary Boundaries, and Section 6 -/

/-- Counterexample at `n = 1, φ = π / 2` to Eq. `\label{eq:sin_na}` when the summation begins
at `k = 1` instead of `k = 0`: the printed sum is empty (`0`) while `sin(1 · π / 2) = 1`. -/
theorem counterexample_sin_na_lower_limit :
    Real.sin ((1 : ℝ) * (π / 2)) ≠
      Real.sin (π / 2) *
        ∑ k ∈ Finset.Icc 1 ((1 - 1) / 2),
          (-1 : ℝ) ^ k *
            (((1 - k - 1).factorial : ℝ) /
              ((k.factorial : ℝ) * ((1 - 2 * k - 1).factorial : ℝ))) *
            (2 * Real.cos (π / 2)) ^ (1 - 2 * k - 1) := by
  simp

/-- Boundary counterexample to unconditional divergence at `α < 1` in Corollaries 1 and 2: at `α
= 1 / 2, θ = 1`, both partial-sum
sequences vanish identically and hence converge to `0` for every `x : ℝ`. -/
theorem counterexample_corollary_lt_one_boundary (x : ℝ) :
    IsAdmissibleParam (1 / 2) 1 ∧
      Tendsto (fun N : ℕ ↦ densityPartialSum N x (1 / 2) 1) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ cdfPartialSum N x (1 / 2) 1) atTop (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isAdmissibleParam_iff]
    norm_num
  · simp_rw [densityPartialSum_eq_zero_of_abs_theta_eq_one (by norm_num : |(1 : ℝ)| = 1)]
    exact tendsto_const_nhds
  · simp_rw [cdfPartialSum_eq_zero_of_abs_theta_eq_one (by norm_num : |(1 : ℝ)| = 1)]
    exact tendsto_const_nhds

/-- Convergence exception at `x = 0` for Corollary 1: for every
nondegenerate admissible `(α, θ)`, `g_{N + 1}^0(0, α, θ) = g(0, α, θ)` for all `N : ℕ`, so the
density partial sums at `x = 0` are eventually constant and converge to `g(0, α, θ)`. -/
theorem counterexample_corollary1_zero_x {α θ : ℝ} (h : IsAdmissibleParam α θ)
    (hdeg : ¬(α = 1 ∧ |θ| = 1)) :
    (∀ N : ℕ, densityPartialSum (N + 1) 0 α θ = strictlyStablePDF α θ 0) ∧
      Tendsto (fun N : ℕ ↦ densityPartialSum N 0 α θ) atTop (𝓝 (strictlyStablePDF α θ 0)) := by
  have heq : ∀ N : ℕ, densityPartialSum (N + 1) 0 α θ = strictlyStablePDF α θ 0 := by
    intro N
    rw [densityPartialSum_def, Finset.sum_range_succ']
    have hrest :
        (∑ k ∈ Finset.range N,
          ((0 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
            Real.Gamma (((k + 1 : ℕ) + 1 : ℝ) / α) *
            Real.sin (π / 2 * ((k + 1 : ℕ) + 1 : ℝ) * (1 - θ))) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [zero_pow (Nat.succ_ne_zero k)]
    rw [hrest, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.cast_zero,
      zero_add, one_mul, mul_one, strictlyStablePDF_zero h hdeg]
    have hsin : Real.sin (π / 2 * (1 - θ)) = Real.cos (π * θ / 2) := by
      rw [show π / 2 * (1 - θ) = π / 2 - π * θ / 2 by ring, Real.sin_pi_div_two_sub]
    have hgam : α⁻¹ * Real.Gamma (1 / α) = Real.Gamma (1 / α + 1) := by
      rw [one_div, Real.Gamma_add_one (inv_ne_zero h.alpha_ne_zero)]
    rw [hsin, mul_inv]
    calc
      α⁻¹ * π⁻¹ * (Real.Gamma (1 / α) * Real.cos (π * θ / 2))
          = π⁻¹ * Real.cos (π * θ / 2) * (α⁻¹ * Real.Gamma (1 / α)) := by ring
      _ = π⁻¹ * Real.cos (π * θ / 2) * Real.Gamma (1 / α + 1) := by rw [hgam]
  refine ⟨heq, ?_⟩
  have h1 : Tendsto (fun N : ℕ ↦ densityPartialSum (N + 1) 0 α θ) atTop
      (𝓝 (strictlyStablePDF α θ 0)) := by
    simp_rw [heq]
    exact tendsto_const_nhds
  exact (tendsto_add_atTop_iff_nat 1).mp h1

/-- Concrete `0 < α < 1`, `-1 < θ < 1`, `x = 0` convergence counterexample to Corollary 1: at `α
= 1 / 2, θ = 0, x = 0`, `g_N^0(0, 1/2, 0)` converges to the
nonzero value `g(0, 1/2, 0) = 2 / π`. -/
theorem counterexample_corollary1_lt_one_zero_x :
    IsAdmissibleParam (1 / 2) 0 ∧ (1 / 2 : ℝ) < 1 ∧ (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧
      strictlyStablePDF (1 / 2) 0 0 = 2 / π ∧
      Tendsto (fun N : ℕ ↦ densityPartialSum N 0 (1 / 2) 0) atTop
        (𝓝 (strictlyStablePDF (1 / 2) 0 0)) := by
  have hadm : IsAdmissibleParam (1 / 2) 0 := by rw [isAdmissibleParam_iff]; norm_num
  have hdeg : ¬((1 / 2 : ℝ) = 1 ∧ |(0 : ℝ)| = 1) := by norm_num
  have hpdf : strictlyStablePDF (1 / 2) 0 0 = 2 / π := by
    rw [strictlyStablePDF_zero hadm hdeg]
    have hgam3 : Real.Gamma (1 / (1 / 2 : ℝ) + 1) = 2 := by
      rw [show (1 / (1 / 2 : ℝ) : ℝ) = 2 by norm_num,
        Real.Gamma_add_one (by norm_num : (2 : ℝ) ≠ 0), Real.Gamma_two]
      norm_num
    rw [hgam3]
    norm_num
    ring
  exact ⟨hadm, by norm_num, by norm_num, by norm_num, hpdf,
    (counterexample_corollary1_zero_x hadm hdeg).2⟩

/-- Boundary convergence witness at `α = 1, θ = 0, x = 1` for Corollary 2: although `|x| = 1`,
`(1 - θ) / 2 + cdfPartialSum N 1 1 0` converges
to `strictlyStableCDF 1 0 1 = 3 / 4`. -/
theorem counterexample_corollary2_one_boundary :
    |(1 : ℝ)| = 1 ∧
      Tendsto (fun N : ℕ ↦ (1 - 0) / 2 + cdfPartialSum N 1 1 0) atTop
        (𝓝 (strictlyStableCDF 1 0 1)) :=
  ⟨by norm_num, tendsto_cdfPartialSum_one_of_abs_eq_one (by norm_num) (by norm_num) (by norm_num)⟩

/-- Refutation at `α = 1 / 2, β = θ = 1 / 2 ≠ 0` of the Section 6 claim (line 696) that equality
between the remainder bound `\label{eq:absRN}` and Zolotarev's `"B"` bound `\label{eq:RN_zlt}`
holds only for `β = 0`: once the missing `(cos (π / 2 * α * θ))^(-(N + 1) / α)` and `|x|^N`
factors are restored, both bounds are identically equal for every `0 < α < 1` and admissible `θ`. -/
theorem counterexample_zolotarev_equality_nonzero_beta (N : ℕ) (x : ℝ) :
    IsAdmissibleParam (1 / 2) (1 / 2) ∧ (1 / 2 : ℝ) < 1 ∧ (1 / 2 : ℝ) ≠ 0 ∧
      ((1 / 2 : ℝ) * π)⁻¹ * (|x| ^ N / (N.factorial : ℝ)) *
          Real.Gamma ((N + 1 : ℝ) / (1 / 2)) *
          (Real.cos (π / 2 * (1 / 2) * (1 / 2))) ^ (-((N + 1 : ℝ) / (1 / 2))) =
        (π * (1 / 2))⁻¹ * (Real.Gamma ((N + 1 : ℝ) / (1 / 2)) / (N.factorial : ℝ)) *
          (Real.cos (π / 2 * (1 / 2) *
            ((1 / 2) * ((1 / 2 : ℝ) - 1 + Real.sign (1 - (1 / 2))) / (1 / 2)))) ^
            (-((N + 1 : ℝ) / (1 / 2))) * |x| ^ N := by
  have hadm : IsAdmissibleParam (1 / 2) (1 / 2) := by rw [isAdmissibleParam_iff]; norm_num
  exact ⟨hadm, by norm_num, by norm_num,
    densityRemainder_repaired_eq_zolotarev hadm (by norm_num) N x⟩

end Papers.arxiv_2210_06920
