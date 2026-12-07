module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhishek Das, "Explicit structure of the vanishing viscosity limits with initial data consisting
of delta-distributions starting from two point sources", arXiv:2209.07142 (v2),
https://arxiv.org/abs/2209.07142. Original paper copyright (c) 2022 Abhishek Das, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spacetime Distributional Limits for Two-Delta Density Potentials

This module develops the distributional framework on `ℝ × (0, ∞)` used to pass to the vanishing
viscosity limit `ρ = lim_{ε → 0⁺} Rε_x` for two-delta wave interactions in zero-pressure gas
dynamics.

## Main declarations

* `Papers.arxiv_2209_07142.spacetimeDiracPairing`,
  `Papers.arxiv_2209_07142.twoDeltaDensityPairing`,
  `Papers.arxiv_2209_07142.spatialDerivPairing`: spacetime Dirac, two-delta density, and
  distributional spatial-derivative pairings on `ℝ × (0, ∞)`, with `_def` unfolding lemmas and
  `@[simp, grind =]` evaluation lemmas.
* `Papers.arxiv_2209_07142.ae_of_finite_exceptions`: Lebesgue a.e. holding from a finite
  excluded set.
* `Papers.arxiv_2209_07142.contDiff_slice`, `Papers.arxiv_2209_07142.hasCompactSupport_slice`:
  `C¹` regularity and compact support of fixed-time spatial slices of `φ : ℝ → ℝ → ℝ`.
* `Papers.arxiv_2209_07142.neg_integral_twoJump_mul_deriv_eq`: spatial slice FTC identity
  evaluating `-∫ x, g x * deriv ψ x` for a two-jump potential `g` with jumps at `c₁ ≤ c₂`.
* `Papers.arxiv_2209_07142.spatialDerivPairing_eq_twoDeltaDensityPairing`: identification of
  the distributional spatial derivative `spatialDerivPairing R φ` of a two-jump potential `R`
  along measurable curves `γc ≤ γd` with `twoDeltaDensityPairing ρc ρd γc γd φ`.
* `Papers.arxiv_2209_07142.integral_deriv_mul_eq_neg_integral_mul_deriv`,
  `Papers.arxiv_2209_07142.integral_deriv_mul_eq_spatialDerivPairing`: spatial integration by
  parts for `C¹` functions on `ℝ` and its spacetime corollary on `ℝ × (0, ∞)`.
* `Papers.arxiv_2209_07142.tendsto_spatialDerivPairing_of_tendsto_potential`,
  `Papers.arxiv_2209_07142.tendsto_twoDeltaDensity_of_tendsto_potential`: dominated convergence
  theorems for vanishing viscosity distributional limits of bounded potentials `Rε` converging
  a.e. to a two-jump potential `R`.

## Source correspondence

* `Interaction_between_two_delta_waves.tex`
  (`arXiv:2209.07142v2`): distributional calculations
  `⟨R_x, ϕ⟩ = -⟨R, ϕ_x⟩ = ⟨ρ_c δ_{x=γ_c(t)} + ρ_d δ_{x=γ_d(t)}, ϕ⟩` across Cases 1–6
  (following eqs. `(intro-1)`–`(intro-2)`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2209_07142

/-! ### 1. Spacetime Distributional Pairings -/

section Pairings

/-- Pairing of the spacetime Dirac distribution `δ_{x = γ t}` on `ℝ × (0, ∞)` against a test
function `φ : ℝ → ℝ → ℝ`, given by `∫ t in Ioi 0, φ (γ t) t`. -/
def spacetimeDiracPairing (γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), φ (γ t) t

/-- Unfolding lemma for `spacetimeDiracPairing`. -/
theorem spacetimeDiracPairing_def (γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) :
    spacetimeDiracPairing γ φ = ∫ t in Ioi (0 : ℝ), φ (γ t) t := by
  rfl

/-- Evaluating `spacetimeDiracPairing` against the zero test function gives `0`. -/
@[simp, grind =]
theorem spacetimeDiracPairing_zero_test (γ : ℝ → ℝ) :
    spacetimeDiracPairing γ (fun _ _ ↦ 0) = 0 := by
  simp [spacetimeDiracPairing_def]

/-- Pairing of the two-delta density distribution `ρc δ_{x = γc t} + ρd δ_{x = γd t}` on
`ℝ × (0, ∞)` against a test function `φ : ℝ → ℝ → ℝ`. -/
def twoDeltaDensityPairing (ρc ρd : ℝ) (γc γd : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) : ℝ :=
  ρc * spacetimeDiracPairing γc φ + ρd * spacetimeDiracPairing γd φ

/-- Unfolding lemma for `twoDeltaDensityPairing`. -/
theorem twoDeltaDensityPairing_def (ρc ρd : ℝ) (γc γd : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) :
    twoDeltaDensityPairing ρc ρd γc γd φ =
      ρc * spacetimeDiracPairing γc φ + ρd * spacetimeDiracPairing γd φ := by
  rfl

/-- When `ρc = 0`, `twoDeltaDensityPairing` reduces to the second Dirac term. -/
@[simp, grind =]
theorem twoDeltaDensityPairing_zero_left (ρd : ℝ) (γc γd : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) :
    twoDeltaDensityPairing 0 ρd γc γd φ = ρd * spacetimeDiracPairing γd φ := by
  simp [twoDeltaDensityPairing_def]

/-- When `ρd = 0`, `twoDeltaDensityPairing` reduces to the first Dirac term. -/
@[simp, grind =]
theorem twoDeltaDensityPairing_zero_right (ρc : ℝ) (γc γd : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) :
    twoDeltaDensityPairing ρc 0 γc γd φ = ρc * spacetimeDiracPairing γc φ := by
  simp [twoDeltaDensityPairing_def]

/-- When both curves coincide, `twoDeltaDensityPairing` sums the weights. -/
@[simp, grind =]
theorem twoDeltaDensityPairing_same (ρc ρd : ℝ) (γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) :
    twoDeltaDensityPairing ρc ρd γ γ φ = (ρc + ρd) * spacetimeDiracPairing γ φ := by
  rw [twoDeltaDensityPairing_def, add_mul]

/-- Distributional spatial derivative pairing `⟨F_x, φ⟩ := -⟨F, φ_x⟩` on `ℝ × (0, ∞)`. -/
def spatialDerivPairing (F : ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) : ℝ :=
  -∫ t in Ioi (0 : ℝ), ∫ x : ℝ, F x t * deriv (fun y ↦ φ y t) x

/-- Unfolding lemma for `spatialDerivPairing`. -/
theorem spatialDerivPairing_def (F : ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) :
    spatialDerivPairing F φ =
      -∫ t in Ioi (0 : ℝ), ∫ x : ℝ, F x t * deriv (fun y ↦ φ y t) x := by
  rfl

/-- Distributional spatial derivative pairing of the zero potential vanishes. -/
@[simp, grind =]
theorem spatialDerivPairing_zero (φ : ℝ → ℝ → ℝ) :
    spatialDerivPairing (fun _ _ ↦ 0) φ = 0 := by
  simp [spatialDerivPairing_def]

/-- Distributional spatial derivative pairing against the zero test function vanishes. -/
@[simp, grind =]
theorem spatialDerivPairing_zero_test (F : ℝ → ℝ → ℝ) :
    spatialDerivPairing F (fun _ _ ↦ 0) = 0 := by
  simp [spatialDerivPairing_def]

end Pairings

/-! ### 2. Measure-Theoretic and Regularity Helpers -/

section Helpers

/-- A property holding off a finite subset `S : Set ℝ` holds almost everywhere with respect to
Lebesgue measure. -/
theorem ae_of_finite_exceptions {S : Set ℝ} {P : ℝ → Prop}
    (hS : S.Finite) (hP : ∀ x ∉ S, P x) :
    ∀ᵐ x : ℝ, P x :=
  (ae_iff.mpr (by simpa using hS.measure_zero volume)).mono hP

private lemma not_mem_Icc_abs_gt {R x : ℝ} (hR : 0 ≤ R) (hx : x ∉ Icc (-R) R) : R < |x| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · rw [abs_of_neg (lt_of_lt_of_le h (neg_nonpos.mpr hR))]; linarith
  · exact lt_of_lt_of_le h (le_abs_self x)

private lemma exists_support_radius_prod {φ : ℝ → ℝ → ℝ}
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ x t : ℝ, (R < |x| ∨ R < |t|) → φ x t = 0 := by
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x t hxt ↦ ?_⟩
  by_contra hne
  have hmem : (x, t) ∈ tsupport (Function.uncurry φ) :=
    subset_tsupport _ (Function.mem_support.mpr hne)
  have hle : dist (x, t) (0 : ℝ × ℝ) ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hmem)
  rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hle
  have hle' : max |x| |t| ≤ max R₀ 1 := le_trans hle (le_max_left _ _)
  rcases hxt with hx | ht
  · exact not_lt_of_ge (le_trans (le_max_left _ _) hle') hx
  · exact not_lt_of_ge (le_trans (le_max_right _ _) hle') ht

/-- Every fixed-time spatial slice `y ↦ φ y t` of a `C¹` function `φ : ℝ → ℝ → ℝ` is `C¹`. -/
theorem contDiff_slice {φ : ℝ → ℝ → ℝ}
    (hφ_cd : ContDiff ℝ 1 (Function.uncurry φ)) (t : ℝ) :
    ContDiff ℝ 1 (fun y ↦ φ y t) :=
  hφ_cd.comp (contDiff_id.prodMk contDiff_const)

/-- Every fixed-time spatial slice `y ↦ φ y t` of a compactly supported function
`φ : ℝ → ℝ → ℝ` has compact support. -/
theorem hasCompactSupport_slice {φ : ℝ → ℝ → ℝ}
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) (t : ℝ) :
    HasCompactSupport (fun y ↦ φ y t) := by
  obtain ⟨R, hR_pos, hR⟩ := exists_support_radius_prod hφ_supp
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    fun y hy ↦ ?_
  by_contra hnot
  exact hy (hR y t (Or.inl (not_mem_Icc_abs_gt hR_pos.le hnot)))

private lemma integrableOn_comp_curve_of_compactSupport {γ : ℝ → ℝ} (hγ : Measurable γ)
    {φ : ℝ → ℝ → ℝ} (hφ_cont : Continuous (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    IntegrableOn (fun t : ℝ ↦ φ (γ t) t) (Ioi 0) := by
  obtain ⟨M, hM⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
  obtain ⟨B, _, hB⟩ := exists_support_radius_prod hφ_supp
  have hmeas : Measurable (fun t : ℝ ↦ φ (γ t) t) :=
    hφ_cont.measurable.comp (hγ.prodMk measurable_id)
  have hdom : IntegrableOn (fun t : ℝ ↦ (Ioc 0 B).indicator (fun _ ↦ max M 0) t) (Ioi 0) :=
    ((integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator
      measurableSet_Ioc).integrableOn
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs]
  by_cases htB : t ≤ B
  · rw [indicator_of_mem (⟨ht, htB⟩ : t ∈ Ioc 0 B)]
    exact le_trans (by simpa [Real.norm_eq_abs] using hM (γ t, t)) (le_max_left _ _)
  · rw [indicator_of_notMem (fun h : t ∈ Ioc 0 B ↦ htB h.2)]
    have hgt : B < |t| := by rw [abs_of_pos ht]; exact not_le.mp htB
    rw [hB (γ t) t (Or.inr hgt), abs_zero]

private lemma continuous_spatialDeriv {φ : ℝ → ℝ → ℝ}
    (hφ_cd : ContDiff ℝ 1 (Function.uncurry φ)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ y p.2) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ y p.2) p.1) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry φ) p (1, 0) := by
    ext ⟨x, t⟩
    have hdiff : HasFDerivAt (Function.uncurry φ) (fderiv ℝ (Function.uncurry φ) (x, t)) (x, t) :=
      ((hφ_cd.differentiable one_ne_zero) (x, t)).hasFDerivAt
    have hline : HasFDerivAt (fun y : ℝ ↦ (y, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have hcomp : HasDerivAt (fun y ↦ φ y t)
        ((fderiv ℝ (Function.uncurry φ) (x, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) 1) x := by
      change HasDerivAt (Function.uncurry φ ∘ fun y : ℝ ↦ (y, t)) _ x
      exact (hdiff.comp x hline).hasDerivAt
    simpa [ContinuousLinearMap.inl_apply] using hcomp.deriv
  rw [heq]
  exact (hφ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma deriv_slice_eq_zero_of_radius {φ : ℝ → ℝ → ℝ} {B : ℝ}
    (hB : ∀ x t : ℝ, (B < |x| ∨ B < |t|) → φ x t = 0) {x t : ℝ}
    (hxt : B < |x| ∨ B < |t|) :
    deriv (fun y ↦ φ y t) x = 0 := by
  have hev : (fun y ↦ φ y t) =ᶠ[𝓝 x] 0 := by
    rcases hxt with hx | ht
    · obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ y, |y - x| < δ → B < |y| := by
        refine ⟨|x| - B, sub_pos.mpr hx, fun y hy ↦ ?_⟩
        have htri : |x| - |y| ≤ |x - y| := abs_sub_abs_le_abs_sub x y
        rw [abs_sub_comm] at htri
        linarith
      filter_upwards [Metric.ball_mem_nhds x hδ_pos] with y hy
      exact hB y t (Or.inl (hδ y (by simpa [Real.dist_eq] using hy)))
    · exact Eventually.of_forall fun y ↦ hB y t (Or.inr ht)
  simpa using hev.deriv_eq

private lemma bounded_abs_spatialDeriv {φ : ℝ → ℝ → ℝ}
    (hφ_cd : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x t : ℝ, |deriv (fun y ↦ φ y t) x| ≤ M := by
  obtain ⟨B, hB_pos, hB⟩ := exists_support_radius_prod hφ_supp
  let g : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ φ y p.2) p.1
  have hg_cont : Continuous g := continuous_spatialDeriv hφ_cd
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -B) (b := B) |>.prod (isCompact_Icc (a := -B) (b := B)))
      fun p hp ↦ ?_
    by_contra hnot
    rw [mem_prod, not_and_or] at hnot
    rcases hnot with hx | ht
    · exact hp (deriv_slice_eq_zero_of_radius hB (Or.inl (not_mem_Icc_abs_gt hB_pos.le hx)))
    · exact hp (deriv_slice_eq_zero_of_radius hB (Or.inr (not_mem_Icc_abs_gt hB_pos.le ht)))
  obtain ⟨M, hM⟩ := hg_cont.bounded_above_of_compact_support hg_supp
  exact ⟨max M 0, le_max_right _ _, fun x t ↦
    le_trans (by simpa [g, Real.norm_eq_abs] using hM (x, t)) (le_max_left _ _)⟩

end Helpers

/-! ### 3. Spatial Slice FTC Identity and Distributional Two-Jump Derivative -/

section SliceFTC

/-- Spatial slice fundamental theorem of calculus identity for a two-jump potential: if `g`
agrees almost everywhere with the step function taking values `0` on `(-∞, c₁)`, `ρc` on
`[c₁, c₂)`, and `ρc + ρd` on `[c₂, ∞)` (with `c₁ ≤ c₂`), then `-∫ x, g x * deriv ψ x` equals
`ρc * ψ c₁ + ρd * ψ c₂` for every compactly supported `C¹` test function `ψ : ℝ → ℝ`. -/
theorem neg_integral_twoJump_mul_deriv_eq {ρc ρd c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    {g ψ : ℝ → ℝ}
    (hg : ∀ᵐ x : ℝ, g x = if x < c₁ then 0 else if x < c₂ then ρc else ρc + ρd)
    (hψ_cd : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ) :
    -∫ x : ℝ, g x * deriv ψ x = ρc * ψ c₁ + ρd * ψ c₂ := by
  let step : ℝ → ℝ := fun x ↦ if x < c₁ then 0 else if x < c₂ then ρc else ρc + ρd
  let f : ℝ → ℝ := fun x ↦ step x * deriv ψ x
  have hcongr : ∫ x : ℝ, g x * deriv ψ x = ∫ x : ℝ, f x :=
    integral_congr_ae (hg.mono fun x hx ↦ by dsimp only [f]; rw [hx])
  obtain ⟨R₀, hR₀⟩ := hψ_supp.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max (R₀ + 1) c₂
  have hc₂R : c₂ ≤ R := le_max_right _ _
  have hnot : ∀ x : ℝ, R₀ < x → x ∉ tsupport ψ := fun x hx hmem ↦ by
    have hle : |x| ≤ R₀ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR₀ hmem
    exact not_lt_of_ge (le_trans (le_abs_self x) hle) hx
  have hR_lt : R₀ < R := lt_of_lt_of_le (lt_add_one R₀) (le_max_left _ _)
  have hψR : ψ R = 0 := image_eq_zero_of_notMem_tsupport (hnot R hR_lt)
  have hf_left_ae : f =ᵐ[volume.restrict (Iic c₁)] 0 := by
    rw [← Measure.restrict_congr_set Iio_ae_eq_Iic]
    refine (ae_restrict_iff' measurableSet_Iio).mpr (ae_of_all _ fun x (hx : x < c₁) ↦ ?_)
    simp [f, step, hx]
  have hf_left_int : IntegrableOn f (Iic c₁) :=
    integrableOn_zero.congr_fun_ae hf_left_ae.symm
  have hI₁ : ∫ x in Iic c₁, f x = 0 := by
    simp [integral_congr_ae hf_left_ae]
  have hf_mid_ae : f =ᵐ[volume.restrict (Ioc c₁ c₂)] fun x ↦ ρc * deriv ψ x := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx ↦ ?_)
    have h1 : ¬ x < c₁ := not_lt.mpr hx.1.le
    have h2 : x < c₂ := hx.2
    simp [f, step, h1, h2]
  have hf_mid_int : IntegrableOn f (Ioc c₁ c₂) := by
    have hcont : ContinuousOn (fun x ↦ ρc * deriv ψ x) (Icc c₁ c₂) :=
      (continuous_const.mul hψ_cd.continuous_deriv_one).continuousOn
    exact (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun_ae hf_mid_ae.symm
  have hI₂ : ∫ x in Ioc c₁ c₂, f x = ρc * (ψ c₂ - ψ c₁) := by
    rw [integral_congr_ae hf_mid_ae,
      ← intervalIntegral.integral_of_le hc, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_deriv_of_contDiffOn_Icc hψ_cd.contDiffOn hc]
  have hf_tail_eq : EqOn f (fun x ↦ (ρc + ρd) * deriv ψ x) (Ioc c₂ R) := fun x hx ↦ by
    have h1 : ¬ x < c₁ := not_lt.mpr (le_trans hc hx.1.le)
    have h2 : ¬ x < c₂ := not_lt.mpr hx.1.le
    simp [f, step, h1, h2]
  have hf_tail_int : IntegrableOn f (Ioc c₂ R) := by
    have hcont : ContinuousOn (fun x ↦ (ρc + ρd) * deriv ψ x) (Icc c₂ R) :=
      (continuous_const.mul hψ_cd.continuous_deriv_one).continuousOn
    exact (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun x hx ↦ (hf_tail_eq hx).symm) measurableSet_Ioc
  have hI₃ : ∫ x in Ioc c₂ R, f x = (ρc + ρd) * (ψ R - ψ c₂) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hf_tail_eq,
      ← intervalIntegral.integral_of_le hc₂R, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_deriv_of_contDiffOn_Icc hψ_cd.contDiffOn hc₂R]
  have hf_right_eq : EqOn f 0 (Ioi R) := fun x (hx : R < x) ↦ by
    have hd : deriv ψ x = 0 := deriv_of_notMem_tsupport (hnot x (lt_trans hR_lt hx))
    simp [f, hd]
  have hf_right_int : IntegrableOn f (Ioi R) :=
    integrableOn_zero.congr_fun (fun x hx ↦ (hf_right_eq hx).symm) measurableSet_Ioi
  have hI₄ : ∫ x in Ioi R, f x = 0 := by
    simp [setIntegral_congr_fun measurableSet_Ioi hf_right_eq]
  have hIic2_int : IntegrableOn f (Iic c₂) := by
    rw [← Iic_union_Ioc_eq_Iic hc]; exact hf_left_int.union hf_mid_int
  have hIicR_int : IntegrableOn f (Iic R) := by
    rw [← Iic_union_Ioc_eq_Iic hc₂R]; exact hIic2_int.union hf_tail_int
  have htot_int : Integrable f := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := R)]; exact hIicR_int.union hf_right_int
  have hsplit1 : ∫ x : ℝ, f x = (∫ x in Iic R, f x) + ∫ x in Ioi R, f x := by
    rw [← compl_Iic]; exact (integral_add_compl measurableSet_Iic htot_int).symm
  have hsplit2 : ∫ x in Iic R, f x = (∫ x in Iic c₂, f x) + ∫ x in Ioc c₂ R, f x := by
    rw [← Iic_union_Ioc_eq_Iic hc₂R,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hIic2_int hf_tail_int]
  have hsplit3 : ∫ x in Iic c₂, f x = (∫ x in Iic c₁, f x) + ∫ x in Ioc c₁ c₂, f x := by
    rw [← Iic_union_Ioc_eq_Iic hc,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hf_left_int hf_mid_int]
  rw [hcongr, hsplit1, hsplit2, hsplit3, hI₁, hI₂, hI₃, hI₄, hψR]
  ring

/-- Distributional spatial derivative of a two-jump potential `R` along measurable curves
`γc ≤ γd` on `(0, ∞)` equals `twoDeltaDensityPairing ρc ρd γc γd φ`. -/
theorem spatialDerivPairing_eq_twoDeltaDensityPairing {ρc ρd : ℝ} {γc γd : ℝ → ℝ}
    (hγc_meas : Measurable γc) (hγd_meas : Measurable γd) (hγ_le : ∀ t > 0, γc t ≤ γd t)
    {R : ℝ → ℝ → ℝ}
    (hR : ∀ t > 0,
      ∀ᵐ x : ℝ, R x t = if x < γc t then 0 else if x < γd t then ρc else ρc + ρd)
    {φ : ℝ → ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    spatialDerivPairing R φ = twoDeltaDensityPairing ρc ρd γc γd φ := by
  have hslice : ∀ t > 0,
      ∫ x : ℝ, R x t * deriv (fun y ↦ φ y t) x = -(ρc * φ (γc t) t + ρd * φ (γd t) t) := by
    intro t ht
    have hftc := neg_integral_twoJump_mul_deriv_eq (hγ_le t ht) (hR t ht)
      (contDiff_slice hφ_cd t) (hasCompactSupport_slice hφ_supp t)
    linarith
  have hc_int : IntegrableOn (fun t : ℝ ↦ φ (γc t) t) (Ioi 0) :=
    integrableOn_comp_curve_of_compactSupport hγc_meas hφ_cd.continuous hφ_supp
  have hd_int : IntegrableOn (fun t : ℝ ↦ φ (γd t) t) (Ioi 0) :=
    integrableOn_comp_curve_of_compactSupport hγd_meas hφ_cd.continuous hφ_supp
  rw [spatialDerivPairing_def, twoDeltaDensityPairing_def,
    spacetimeDiracPairing_def, spacetimeDiracPairing_def,
    setIntegral_congr_fun measurableSet_Ioi hslice, integral_neg, neg_neg,
    integral_add (hc_int.const_mul ρc) (hd_int.const_mul ρd),
    integral_const_mul, integral_const_mul]

end SliceFTC

/-! ### 4. Spatial Integration by Parts -/

section IntegrationByParts

/-- Spatial integration by parts on `ℝ`: for `F : ℝ → ℝ` of class `C¹` and `ψ : ℝ → ℝ` of class
`C¹` with compact support, `∫ x, deriv F x * ψ x = -∫ x, F x * deriv ψ x`. -/
theorem integral_deriv_mul_eq_neg_integral_mul_deriv {F ψ : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hψ : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ) :
    ∫ x : ℝ, deriv F x * ψ x = -∫ x : ℝ, F x * deriv ψ x := by
  have hu : ∀ x ∈ tsupport ψ, HasDerivAt F (deriv F x) x := fun x _ ↦
    ((hF.differentiable one_ne_zero) x).hasDerivAt
  have hv : ∀ x ∈ tsupport F, HasDerivAt ψ (deriv ψ x) x := fun x _ ↦
    ((hψ.differentiable one_ne_zero) x).hasDerivAt
  have huv' : Integrable (F * deriv ψ) :=
    (hF.continuous.mul hψ.continuous_deriv_one).integrable_of_hasCompactSupport
      hψ_supp.deriv.mul_left
  have hu'v : Integrable (deriv F * ψ) :=
    (hF.continuous_deriv_one.mul hψ.continuous).integrable_of_hasCompactSupport
      hψ_supp.mul_left
  have huv : Integrable (F * ψ) :=
    (hF.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hψ_supp.mul_left
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv huv' hu'v huv
  linarith

/-- Spacetime spatial integration by parts on `ℝ × (0, ∞)`: if `x ↦ Rε x t` is `C¹` for every
`t > 0`, then `∫ t in Ioi 0, ∫ x, deriv (fun y ↦ Rε y t) x * φ x t = spatialDerivPairing Rε φ`
for every compactly supported `C¹` spacetime test function `φ`. -/
theorem integral_deriv_mul_eq_spatialDerivPairing {Rε : ℝ → ℝ → ℝ}
    (hRε : ∀ t > 0, ContDiff ℝ 1 (fun x ↦ Rε x t))
    {φ : ℝ → ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, deriv (fun y ↦ Rε y t) x * φ x t =
      spatialDerivPairing Rε φ := by
  have hslice : ∀ t > 0,
      ∫ x : ℝ, deriv (fun y ↦ Rε y t) x * φ x t =
        -∫ x : ℝ, Rε x t * deriv (fun y ↦ φ y t) x := fun t ht ↦
    integral_deriv_mul_eq_neg_integral_mul_deriv (hRε t ht)
      (contDiff_slice hφ_cd t) (hasCompactSupport_slice hφ_supp t)
  rw [spatialDerivPairing_def, setIntegral_congr_fun measurableSet_Ioi hslice, integral_neg]

end IntegrationByParts

/-! ### 5. Dominated Convergence for Distributional Vanishing Viscosity Limits -/

section DominatedConvergence

private lemma aestronglyMeasurable_spatial_integral {f : ℝ → ℝ → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (volume.restrict (univ ×ˢ Ioi (0 : ℝ))))
    {φ : ℝ → ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 (Function.uncurry φ)) :
    AEStronglyMeasurable (fun t : ℝ ↦ ∫ x : ℝ, f x t * deriv (fun y ↦ φ y t) x)
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hprod_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ f p.1 p.2 * deriv (fun y ↦ φ y p.2) p.1)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hvol : (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) =
        (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioi (0 : ℝ)) := by
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hvol]
    exact hf.mul (continuous_spatialDeriv hφ_cd).aestronglyMeasurable
  exact hprod_meas.prod_swap.integral_prod_right'

private lemma ae_slice_aestronglyMeasurable {f : ℝ → ℝ → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f) (volume.restrict (univ ×ˢ Ioi (0 : ℝ)))) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), AEStronglyMeasurable (fun x : ℝ ↦ f x t) volume := by
  have hvol : (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) =
      (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Ioi (0 : ℝ)) := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [← hvol] at hf
  exact hf.prodMk_right

private lemma abs_spatial_integral_le {f : ℝ → ℝ → ℝ} {M B Mφ' t : ℝ}
    (hf_meas : AEStronglyMeasurable (fun x : ℝ ↦ f x t) volume)
    (hf_bdd : ∀ x : ℝ, |f x t| ≤ M)
    {φ : ℝ → ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 (Function.uncurry φ))
    (hB_pos : 0 < B) (hB : ∀ x t : ℝ, (B < |x| ∨ B < |t|) → φ x t = 0)
    (hMφ' : ∀ x t : ℝ, |deriv (fun y ↦ φ y t) x| ≤ Mφ') (ht : 0 < t) :
    |∫ x : ℝ, f x t * deriv (fun y ↦ φ y t) x| ≤
      (Ioc 0 B).indicator (fun _ ↦ max M 0 * max Mφ' 0 * (2 * B)) t := by
  by_cases htB : t ≤ B
  · rw [indicator_of_mem (⟨ht, htB⟩ : t ∈ Ioc 0 B)]
    have hcont_d : Continuous (fun y ↦ deriv (fun z ↦ φ z t) y) :=
      (continuous_spatialDeriv hφ_cd).comp (continuous_id.prodMk continuous_const)
    have hbind :
        Integrable (fun x : ℝ ↦ (Icc (-B) B).indicator (fun _ ↦ max M 0 * max Mφ' 0) x) :=
      (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
    have hnorm_le : ∀ x : ℝ, |f x t * deriv (fun y ↦ φ y t) x| ≤
        (Icc (-B) B).indicator (fun _ ↦ max M 0 * max Mφ' 0) x := fun x ↦ by
      by_cases hx : x ∈ Icc (-B) B
      · rw [indicator_of_mem hx, abs_mul]
        exact mul_le_mul (le_trans (hf_bdd x) (le_max_left _ _))
          (le_trans (hMφ' x t) (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
      · rw [indicator_of_notMem hx,
          deriv_slice_eq_zero_of_radius hB (Or.inl (not_mem_Icc_abs_gt hB_pos.le hx)),
          mul_zero, abs_zero]
    have hint_f : Integrable (fun x : ℝ ↦ |f x t * deriv (fun y ↦ φ y t) x|) :=
      hbind.mono' (hf_meas.mul hcont_d.aestronglyMeasurable).norm
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hnorm_le x)
    calc
      |∫ x : ℝ, f x t * deriv (fun y ↦ φ y t) x|
          ≤ ∫ x : ℝ, |f x t * deriv (fun y ↦ φ y t) x| := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (f := fun x : ℝ ↦ f x t * deriv (fun y ↦ φ y t) x) (μ := volume)
      _ ≤ ∫ x : ℝ, (Icc (-B) B).indicator (fun _ ↦ max M 0 * max Mφ' 0) x :=
            integral_mono hint_f hbind hnorm_le
      _ = max M 0 * max Mφ' 0 * (2 * B) := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              Measure.real_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith : 0 ≤ B - -B)]
            ring
  · rw [indicator_of_notMem (fun h : t ∈ Ioc 0 B ↦ htB h.2)]
    have hgt : B < |t| := by rw [abs_of_pos ht]; exact not_le.mp htB
    have hzero : ∀ x : ℝ, f x t * deriv (fun y ↦ φ y t) x = 0 := fun x ↦ by
      rw [deriv_slice_eq_zero_of_radius hB (Or.inr hgt), mul_zero]
    simp [hzero]

/-- Dominated convergence theorem for distributional spatial derivatives on `ℝ × (0, ∞)`: if
`Rε ε` is jointly a.e.-strongly measurable on `ℝ × (0, ∞)` and uniformly bounded by `M` for
`ε > 0, t > 0`, and converges a.e. in `x` as `ε → 0⁺` for each `t > 0` to a two-jump potential
`R` with jumps across measurable curves `γc ≤ γd`, then `spatialDerivPairing (Rε ε) φ` converges
as `ε → 0⁺` to `twoDeltaDensityPairing ρc ρd γc γd φ`. -/
theorem tendsto_spatialDerivPairing_of_tendsto_potential
    {ρc ρd : ℝ} {γc γd : ℝ → ℝ}
    (hγc_meas : Measurable γc) (hγd_meas : Measurable γd) (hγ_le : ∀ t > 0, γc t ≤ γd t)
    {Rε : ℝ → ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ} {M : ℝ}
    (hRε_meas : ∀ ε > 0,
      AEStronglyMeasurable (Function.uncurry (Rε ε)) (volume.restrict (univ ×ˢ Ioi (0 : ℝ))))
    (hRε_bdd : ∀ ε > 0, ∀ x t, 0 < t → |Rε ε x t| ≤ M)
    (hRε_lim : ∀ t > 0, ∀ᵐ x : ℝ, Tendsto (fun ε ↦ Rε ε x t) (𝓝[>] 0) (𝓝 (R x t)))
    (hR_eq : ∀ t > 0,
      ∀ᵐ x : ℝ, R x t = if x < γc t then 0 else if x < γd t then ρc else ρc + ρd)
    {φ : ℝ → ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    Tendsto (fun ε ↦ spatialDerivPairing (Rε ε) φ) (𝓝[>] 0)
      (𝓝 (twoDeltaDensityPairing ρc ρd γc γd φ)) := by
  have hlim_eq : twoDeltaDensityPairing ρc ρd γc γd φ = spatialDerivPairing R φ :=
    (spatialDerivPairing_eq_twoDeltaDensityPairing
      hγc_meas hγd_meas hγ_le hR_eq hφ_cd hφ_supp).symm
  rw [hlim_eq]
  simp_rw [spatialDerivPairing_def]
  refine Tendsto.neg (tendsto_of_seq_tendsto fun u hu ↦ ?_)
  obtain ⟨B, hB_pos, hB⟩ := exists_support_radius_prod hφ_supp
  obtain ⟨Mφ', _, hMφ'⟩ := bounded_abs_spatialDeriv hφ_cd hφ_supp
  have hu_pos : ∀ᶠ n : ℕ in atTop, 0 < u n := hu self_mem_nhdsWithin
  have hmeas_outer : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable
      (fun t : ℝ ↦ ∫ x : ℝ, Rε (u n) x t * deriv (fun y ↦ φ y t) x)
      (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [hu_pos] with n hn
    exact aestronglyMeasurable_spatial_integral (hRε_meas (u n) hn) hφ_cd
  have hbound_outer : ∀ᶠ n : ℕ in atTop, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖∫ x : ℝ, Rε (u n) x t * deriv (fun y ↦ φ y t) x‖ ≤
        (Ioc 0 B).indicator (fun _ ↦ max M 0 * max Mφ' 0 * (2 * B)) t := by
    filter_upwards [hu_pos] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_slice_aestronglyMeasurable (hRε_meas (u n) hn)] with t ht ht_meas
    simpa [Real.norm_eq_abs] using abs_spatial_integral_le ht_meas
      (fun x ↦ hRε_bdd (u n) hn x t ht) hφ_cd hB_pos hB hMφ' ht
  have hdom_outer : Integrable
      (fun t : ℝ ↦ (Ioc 0 B).indicator (fun _ ↦ max M 0 * max Mφ' 0 * (2 * B)) t)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator
      measurableSet_Ioc).integrableOn
  have hslice_all : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ n : ℕ, 0 < u n → AEStronglyMeasurable (fun x : ℝ ↦ Rε (u n) x t) volume := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 0 < u n
    · filter_upwards [ae_slice_aestronglyMeasurable (hRε_meas (u n) hn)] with t ht _
      exact ht
    · exact ae_of_all _ fun _ hbad ↦ (hn hbad).elim
  have hlim_outer : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun n : ℕ ↦ ∫ x : ℝ, Rε (u n) x t * deriv (fun y ↦ φ y t) x) atTop
        (𝓝 (∫ x : ℝ, R x t * deriv (fun y ↦ φ y t) x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hslice_all] with t ht ht_meas
    have hmeas_in : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable
        (fun x : ℝ ↦ Rε (u n) x t * deriv (fun y ↦ φ y t) x) volume := by
      filter_upwards [hu_pos] with n hn
      have hcont_d : Continuous (fun y ↦ deriv (fun z ↦ φ z t) y) :=
        (continuous_spatialDeriv hφ_cd).comp (continuous_id.prodMk continuous_const)
      exact (ht_meas n hn).mul hcont_d.aestronglyMeasurable
    have hbound_in : ∀ᶠ n : ℕ in atTop, ∀ᵐ x : ℝ,
        ‖Rε (u n) x t * deriv (fun y ↦ φ y t) x‖ ≤ max M 0 * |deriv (fun y ↦ φ y t) x| := by
      filter_upwards [hu_pos] with n hn
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (le_trans (hRε_bdd (u n) hn x t ht) (le_max_left _ _))
        (abs_nonneg _)
    have hdom_in : Integrable (fun x : ℝ ↦ max M 0 * |deriv (fun y ↦ φ y t) x|) :=
      ((contDiff_slice hφ_cd t).continuous_deriv_one.integrable_of_hasCompactSupport
        (hasCompactSupport_slice hφ_supp t).deriv).norm.const_mul (max M 0)
    have hlim_in : ∀ᵐ x : ℝ, Tendsto (fun n : ℕ ↦ Rε (u n) x t * deriv (fun y ↦ φ y t) x)
        atTop (𝓝 (R x t * deriv (fun y ↦ φ y t) x)) := by
      filter_upwards [hRε_lim t ht] with x hx
      exact (hx.comp hu).mul_const (deriv (fun y ↦ φ y t) x)
    exact tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ max M 0 * |deriv (fun y ↦ φ y t) x|) hmeas_in hbound_in hdom_in hlim_in
  exact tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ ↦ (Ioc 0 B).indicator (fun _ ↦ max M 0 * max Mφ' 0 * (2 * B)) t)
    hmeas_outer hbound_outer hdom_outer hlim_outer

/-- Vanishing viscosity distributional limit for the approximate density `∂_x Rε`: under the
hypotheses of `tendsto_spatialDerivPairing_of_tendsto_potential` together with `C¹` spatial
regularity `ContDiff ℝ 1 (fun x ↦ Rε ε x t)` for `ε > 0, t > 0`, the pairing of `∂_x Rε` against
any compactly supported `C¹` test function `φ` converges as `ε → 0⁺` to
`twoDeltaDensityPairing ρc ρd γc γd φ`. -/
theorem tendsto_twoDeltaDensity_of_tendsto_potential
    {ρc ρd : ℝ} {γc γd : ℝ → ℝ}
    (hγc_meas : Measurable γc) (hγd_meas : Measurable γd) (hγ_le : ∀ t > 0, γc t ≤ γd t)
    {Rε : ℝ → ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ} {M : ℝ}
    (hRε_meas : ∀ ε > 0,
      AEStronglyMeasurable (Function.uncurry (Rε ε)) (volume.restrict (univ ×ˢ Ioi (0 : ℝ))))
    (hRε_cd : ∀ ε > 0, ∀ t > 0, ContDiff ℝ 1 (fun x ↦ Rε ε x t))
    (hRε_bdd : ∀ ε > 0, ∀ x t, 0 < t → |Rε ε x t| ≤ M)
    (hRε_lim : ∀ t > 0, ∀ᵐ x : ℝ, Tendsto (fun ε ↦ Rε ε x t) (𝓝[>] 0) (𝓝 (R x t)))
    (hR_eq : ∀ t > 0,
      ∀ᵐ x : ℝ, R x t = if x < γc t then 0 else if x < γd t then ρc else ρc + ρd)
    {φ : ℝ → ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    Tendsto (fun ε ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, deriv (fun y ↦ Rε ε y t) x * φ x t)
      (𝓝[>] 0) (𝓝 (twoDeltaDensityPairing ρc ρd γc γd φ)) := by
  have hbase := tendsto_spatialDerivPairing_of_tendsto_potential hγc_meas hγd_meas hγ_le
    hRε_meas hRε_bdd hRε_lim hR_eq hφ_cd hφ_supp
  refine hbase.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (integral_deriv_mul_eq_spatialDerivPairing (hRε_cd ε hε) hφ_cd hφ_supp).symm

end DominatedConvergence

end Papers.arxiv_2209_07142

end
