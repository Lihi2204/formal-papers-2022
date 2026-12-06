module

/- Source paper attribution (adapted work):
   Adapted from: Jacques Peyrière, "Explicit fixed points of the smoothing
   transformation", arXiv:2209.08872 (v1), https://arxiv.org/abs/2209.08872.
   Copyright (c) 2022 Jacques Peyrière, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.GeneratingFunction

import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.ProbabilityMassFunction.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Beta-Power Weights, Offspring Laws, and Laplace Kernels

This module constructs and analyzes the concrete probability measures, generating functions,
moments, and Laplace-transform kernels underlying explicit fixed points of the smoothing
transformation:

1. The beta-power weight measure `betaPowerWeightMeasure b α γ` supported on `[0, b]`, its total
   mass, atom at zero, continuous-function integral expansion, first and second moments, and the
   parameter equivalences characterizing unit mean and second moment strictly below `b`.
2. Two-point (`twoPointOffspringMeasure`) and shifted geometric (`shiftedGeomOffspringMeasure`)
   discrete offspring laws on `ℕ`, together with their probability-generating functions and first
   two factorial moments.
3. Explicit real probability measures on `[0, ∞)` and their Laplace transforms on `[0, ∞)`:
   Mathlib's `gammaMeasure`, affine-exponential mixtures (`affineExpMeasure`),
   inverse-square-root exponential mixtures (`invSqrtExpMeasure`), the Laplace transform of
   `s ↦ erfc (√(lam * s))`, and complementary-error-function mixtures (`invSqrtErfcMeasure`).

## Main declarations

* `Papers.arxiv_2209_08872.betaPowerWeightMeasure`,
  `Papers.arxiv_2209_08872.isProbabilityMeasure_betaPowerWeightMeasure`,
  `Papers.arxiv_2209_08872.integral_betaPowerWeightMeasure`,
  `Papers.arxiv_2209_08872.integral_id_betaPowerWeightMeasure`,
  `Papers.arxiv_2209_08872.integral_sq_betaPowerWeightMeasure`,
  `Papers.arxiv_2209_08872.integral_id_betaPowerWeightMeasure_eq_one_iff`,
  `Papers.arxiv_2209_08872.integral_sq_betaPowerWeightMeasure_lt_iff`,
  `Papers.arxiv_2209_08872.integral_sq_betaPowerWeightMeasure_lt_of_gamma_eq`.
* `Papers.arxiv_2209_08872.pgf_dirac`,
  `Papers.arxiv_2209_08872.twoPointOffspringMeasure`,
  `Papers.arxiv_2209_08872.pgf_twoPointOffspringMeasure`,
  `Papers.arxiv_2209_08872.shiftedGeomOffspringMeasure`,
  `Papers.arxiv_2209_08872.pgf_shiftedGeomOffspringMeasure`.
* `Papers.arxiv_2209_08872.gammaMeasure_Iio_zero`,
  `Papers.arxiv_2209_08872.integrable_exp_neg_mul_gammaMeasure`,
  `Papers.arxiv_2209_08872.integral_exp_neg_mul_gammaMeasure`.
* `Papers.arxiv_2209_08872.affineExpMeasure`,
  `Papers.arxiv_2209_08872.isProbabilityMeasure_affineExpMeasure`,
  `Papers.arxiv_2209_08872.integral_exp_neg_mul_affineExpMeasure`.
* `Papers.arxiv_2209_08872.invSqrtExpMeasure`,
  `Papers.arxiv_2209_08872.isProbabilityMeasure_invSqrtExpMeasure`,
  `Papers.arxiv_2209_08872.integral_exp_neg_mul_invSqrtExpMeasure`.
* `Papers.arxiv_2209_08872.integrableOn_exp_neg_mul_erfc_sqrt_Ioi`,
  `Papers.arxiv_2209_08872.integral_exp_neg_mul_erfc_sqrt_Ioi`,
  `Papers.arxiv_2209_08872.invSqrtErfcMeasure`,
  `Papers.arxiv_2209_08872.isProbabilityMeasure_invSqrtErfcMeasure`,
  `Papers.arxiv_2209_08872.integral_exp_neg_mul_invSqrtErfcMeasure`.

## Source correspondence

* `main.tex`, "A particular case" (lines 160–179):
  `betaPowerWeightMeasure`, `isProbabilityMeasure_betaPowerWeightMeasure`,
  `betaPowerWeightMeasure_real_singleton_zero`, `betaPowerWeightMeasure_real_compl_zero`,
  `integral_id_betaPowerWeightMeasure`, `integral_sq_betaPowerWeightMeasure`,
  `integral_id_betaPowerWeightMeasure_eq_one_iff`, `integral_sq_betaPowerWeightMeasure_lt_iff`,
  `integral_sq_betaPowerWeightMeasure_lt_of_gamma_eq`, `integral_betaPowerWeightMeasure`.
* `main.tex`, "Examples", Examples 1–3 (lines 230–283):
  `pgf_dirac`, `twoPointOffspringMeasure`, `pgf_twoPointOffspringMeasure`,
  `integral_natCast_twoPointOffspringMeasure`, `integral_mul_sub_one_twoPointOffspringMeasure`,
  `gammaMeasure_Iio_zero`, `integral_exp_neg_mul_gammaMeasure`, `affineExpMeasure`,
  `isProbabilityMeasure_affineExpMeasure`, `integral_exp_neg_mul_affineExpMeasure`.
* `main.tex`, "Examples", Examples 4–6 (lines 284–346):
  `shiftedGeomOffspringMeasure`, `pgf_shiftedGeomOffspringMeasure`,
  `integral_natCast_shiftedGeomOffspringMeasure`,
  `integral_mul_sub_one_shiftedGeomOffspringMeasure`, `invSqrtExpMeasure`,
  `isProbabilityMeasure_invSqrtExpMeasure`, `integral_exp_neg_mul_invSqrtExpMeasure`,
  `integrableOn_exp_neg_mul_erfc_sqrt_Ioi`, `integral_exp_neg_mul_erfc_sqrt_Ioi`,
  `invSqrtErfcMeasure`, `isProbabilityMeasure_invSqrtErfcMeasure`,
  `integral_exp_neg_mul_invSqrtErfcMeasure`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08872

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Private helpers for zero-atom plus density mixtures -/

private lemma dirac_zero_add_withDensity_Iio_zero {c₀ : ℝ} {S : Set ℝ}
    (hS : Disjoint (Set.Iio (0 : ℝ)) S) (w : ℝ → ℝ≥0∞) :
    (ENNReal.ofReal c₀ • Measure.dirac (0 : ℝ) + (volume.restrict S).withDensity w)
      (Set.Iio 0) = 0 := by
  have h0 : (0 : ℝ) ∉ Set.Iio (0 : ℝ) := by simp
  have hrestrict : (volume.restrict S) (Set.Iio 0) = 0 := by
    rw [Measure.restrict_apply measurableSet_Iio, hS.inter_eq, measure_empty]
  rw [add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Iio,
    Set.indicator_of_notMem h0, smul_zero, zero_add,
    withDensity_apply _ measurableSet_Iio,
    Measure.restrict_eq_zero.mpr hrestrict, lintegral_zero_measure]

private lemma isProbabilityMeasure_dirac_zero_add_withDensity {c₀ : ℝ} {S : Set ℝ}
    {ρ : ℝ → ℝ} (hc₀ : 0 ≤ c₀) (hS : MeasurableSet S)
    (hnn : ∀ x ∈ S, 0 ≤ ρ x) (hint : IntegrableOn ρ S)
    (hmass : c₀ + ∫ x in S, ρ x = 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal c₀ • Measure.dirac (0 : ℝ) +
        (volume.restrict S).withDensity (fun x ↦ ENNReal.ofReal (ρ x))) where
  measure_univ := by
    have hae : 0 ≤ᵐ[volume.restrict S] ρ :=
      (ae_restrict_iff' hS).mpr (ae_of_all _ hnn)
    rw [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint hae,
      ← ENNReal.ofReal_add hc₀ (integral_nonneg_of_ae hae), hmass, ENNReal.ofReal_one]

private lemma integrable_dirac_zero_add_withDensity {c₀ : ℝ} {S : Set ℝ} {ρ f : ℝ → ℝ}
    (hS : MeasurableSet S) (hρ : AEMeasurable ρ (volume.restrict S))
    (hnn : ∀ x ∈ S, 0 ≤ ρ x) (hint : IntegrableOn (fun x ↦ ρ x * f x) S) :
    Integrable f
      (ENNReal.ofReal c₀ • Measure.dirac (0 : ℝ) +
        (volume.restrict S).withDensity (fun x ↦ ENNReal.ofReal (ρ x))) := by
  have hae : 0 ≤ᵐ[volume.restrict S] ρ := (ae_restrict_iff' hS).mpr (ae_of_all _ hnn)
  rw [integrable_add_measure]
  refine ⟨(integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, ?_⟩
  rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hρ hae]
  exact hint

private lemma integral_dirac_zero_add_withDensity {c₀ : ℝ} {S : Set ℝ} {ρ f : ℝ → ℝ}
    (hc₀ : 0 ≤ c₀) (hS : MeasurableSet S) (hρ : AEMeasurable ρ (volume.restrict S))
    (hnn : ∀ x ∈ S, 0 ≤ ρ x) (hint : IntegrableOn (fun x ↦ ρ x * f x) S) :
    ∫ x, f x ∂(ENNReal.ofReal c₀ • Measure.dirac (0 : ℝ) +
      (volume.restrict S).withDensity (fun x ↦ ENNReal.ofReal (ρ x))) =
        c₀ * f 0 + ∫ x in S, f x * ρ x := by
  have hae : 0 ≤ᵐ[volume.restrict S] ρ := (ae_restrict_iff' hS).mpr (ae_of_all _ hnn)
  have hd : Integrable f (ENNReal.ofReal c₀ • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hw : Integrable f ((volume.restrict S).withDensity (fun x ↦ ENNReal.ofReal (ρ x))) :=
    (TauCeti.Probability.integrable_withDensity_ofReal_iff hρ hae).mpr hint
  rw [integral_add_measure hd hw, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hc₀, smul_eq_mul,
    TauCeti.Probability.integral_withDensity_ofReal hρ hae]
  congr 1
  exact setIntegral_congr_fun hS fun x _ ↦ mul_comm (ρ x) (f x)

/-! ### 1. Beta-power weight measure -/

/-- The beta-power weight measure `(1 - α) δ₀ + α (1 - γ) b^(γ - 1) x^(-γ) 1_{(0, b)}(x) dx`
on `ℝ`. For `0 < b`, `0 < α ≤ 1`, and `γ < 1`, this is a probability measure supported on
`[0, b]`. -/
noncomputable def betaPowerWeightMeasure (b α γ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - α) • Measure.dirac 0 +
    (volume.restrict (Set.Ioo 0 b)).withDensity
      (fun x ↦ ENNReal.ofReal (α * (1 - γ) * b ^ (γ - 1) * x ^ (-γ)))

/-- Defining formula for `betaPowerWeightMeasure`. -/
theorem betaPowerWeightMeasure_def (b α γ : ℝ) :
    betaPowerWeightMeasure b α γ =
      ENNReal.ofReal (1 - α) • Measure.dirac 0 +
        (volume.restrict (Set.Ioo 0 b)).withDensity
          (fun x ↦ ENNReal.ofReal (α * (1 - γ) * b ^ (γ - 1) * x ^ (-γ))) :=
  (rfl)

private lemma integrableOn_Ioo_rpow {b s : ℝ} (hb : 0 < b) (hs : -1 < s) :
    IntegrableOn (fun x : ℝ ↦ x ^ s) (Set.Ioo 0 b) :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff hb).mpr hs

private lemma integral_Ioo_rpow {b s : ℝ} (hb : 0 < b) (hs : -1 < s) :
    ∫ x in Set.Ioo (0 : ℝ) b, x ^ s = b ^ (s + 1) / (s + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le,
    integral_rpow (Or.inl hs), Real.zero_rpow (by linarith : s + 1 ≠ 0), sub_zero]

private lemma aemeasurable_betaPowerDensity (b α γ : ℝ) :
    AEMeasurable (fun x : ℝ ↦ α * (1 - γ) * b ^ (γ - 1) * x ^ (-γ))
      (volume.restrict (Set.Ioo 0 b)) := by
  refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo).aemeasurable
  refine continuousOn_const.mul ?_
  intro x hx
  exact (Real.continuousAt_rpow_const x (-γ) (Or.inl hx.1.ne')).continuousWithinAt

private lemma nonneg_betaPowerDensity {b α γ : ℝ} (hb : 0 < b) (hα0 : 0 < α) (hγ : γ < 1) :
    ∀ x ∈ Set.Ioo (0 : ℝ) b, 0 ≤ α * (1 - γ) * b ^ (γ - 1) * x ^ (-γ) := fun x hx ↦ by
  have h1 : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.le
  have h2 : 0 ≤ b ^ (γ - 1) := Real.rpow_nonneg hb.le _
  have h3 : 0 ≤ x ^ (-γ) := Real.rpow_nonneg hx.1.le _
  positivity

private lemma integrableOn_betaPowerDensity {b α γ : ℝ} (hb : 0 < b) (hγ : γ < 1) :
    IntegrableOn (fun x : ℝ ↦ α * (1 - γ) * b ^ (γ - 1) * x ^ (-γ)) (Set.Ioo 0 b) :=
  (integrableOn_Ioo_rpow hb (by linarith : -1 < -γ)).const_mul _

private lemma integral_betaPowerDensity {b α γ : ℝ} (hb : 0 < b) (hγ : γ < 1) :
    ∫ x in Set.Ioo (0 : ℝ) b, α * (1 - γ) * b ^ (γ - 1) * x ^ (-γ) = α := by
  have hγ1 : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.ne'
  rw [MeasureTheory.integral_const_mul, integral_Ioo_rpow hb (by linarith : -1 < -γ),
    show -γ + 1 = 1 - γ by ring]
  have hbpow : b ^ (γ - 1) * b ^ (1 - γ) = 1 := by
    rw [← Real.rpow_add hb, show γ - 1 + (1 - γ) = 0 by ring, Real.rpow_zero]
  calc α * (1 - γ) * b ^ (γ - 1) * (b ^ (1 - γ) / (1 - γ))
      = α * (b ^ (γ - 1) * b ^ (1 - γ)) * ((1 - γ) / (1 - γ)) := by ring
    _ = α := by rw [hbpow, div_self hγ1, mul_one, mul_one]

/-- `betaPowerWeightMeasure b α γ` assigns zero measure to `(-∞, 0)`. -/
@[simp]
theorem betaPowerWeightMeasure_Iio_zero (b α γ : ℝ) :
    betaPowerWeightMeasure b α γ (Set.Iio 0) = 0 := by
  rw [betaPowerWeightMeasure_def]
  refine dirac_zero_add_withDensity_Iio_zero ?_ _
  exact Set.disjoint_left.mpr fun x hx hxb ↦ hx.out.not_gt hxb.1

/-- For `0 < b`, `0 < α ≤ 1`, and `γ < 1`, `betaPowerWeightMeasure b α γ` is a probability
measure. -/
theorem isProbabilityMeasure_betaPowerWeightMeasure {b α γ : ℝ}
    (hb : 0 < b) (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : γ < 1) :
    IsProbabilityMeasure (betaPowerWeightMeasure b α γ) := by
  rw [betaPowerWeightMeasure_def]
  refine isProbabilityMeasure_dirac_zero_add_withDensity (sub_nonneg.mpr hα1) measurableSet_Ioo
    (nonneg_betaPowerDensity hb hα0 hγ) (integrableOn_betaPowerDensity hb hγ) ?_
  rw [integral_betaPowerDensity hb hγ]
  ring

/-- For `α ≤ 1`, the atom at `0` of `betaPowerWeightMeasure b α γ` has real mass `1 - α`. -/
theorem betaPowerWeightMeasure_real_singleton_zero {b α γ : ℝ} (hα1 : α ≤ 1) :
    (betaPowerWeightMeasure b α γ).real {0} = 1 - α := by
  have h0 : (volume.restrict (Set.Ioo 0 b)) {(0 : ℝ)} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton 0),
      Set.singleton_inter_eq_empty.mpr (by simp), measure_empty]
  rw [betaPowerWeightMeasure_def, measureReal_def, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_singleton 0), smul_eq_mul, mul_one,
    withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_eq_zero.mpr h0,
    lintegral_zero_measure, add_zero, ENNReal.toReal_ofReal (sub_nonneg.mpr hα1)]

/-- For `0 < b`, `0 < α ≤ 1`, and `γ < 1`, `betaPowerWeightMeasure b α γ` assigns mass `α` to
`{0}ᶜ`. -/
theorem betaPowerWeightMeasure_real_compl_zero {b α γ : ℝ}
    (hb : 0 < b) (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : γ < 1) :
    (betaPowerWeightMeasure b α γ).real ({0}ᶜ) = α := by
  have _ := isProbabilityMeasure_betaPowerWeightMeasure hb hα0 hα1 hγ
  rw [probReal_compl_eq_one_sub (measurableSet_singleton 0),
    betaPowerWeightMeasure_real_singleton_zero hα1]
  ring

private lemma integrableOn_continuousOn_mul_rpow_neg {b γ : ℝ} (hb : 0 < b) (hγ : γ < 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 b)) :
    IntegrableOn (fun x ↦ f x * x ^ (-γ)) (Set.Ioo 0 b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0 ⟨le_rfl, hb.le⟩)
  refine ((integrableOn_Ioo_rpow hb (by linarith : -1 < -γ)).const_mul C).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine (hf.mono Set.Ioo_subset_Icc_self).mul ?_
    intro x hx
    exact (Real.continuousAt_rpow_const x (-γ) (Or.inl hx.1.ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    exact mul_le_mul_of_nonneg_right (hC x (Set.Ioo_subset_Icc_self hx))
      (Real.rpow_nonneg hx.1.le _)

/-- Any function continuous on `[0, b]` is integrable under `betaPowerWeightMeasure b α γ`
for `0 < b`, `0 < α ≤ 1`, and `γ < 1`. -/
theorem integrable_betaPowerWeightMeasure {b α γ : ℝ}
    (hb : 0 < b) (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : γ < 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 b)) :
    Integrable f (betaPowerWeightMeasure b α γ) := by
  have _ := isProbabilityMeasure_betaPowerWeightMeasure hb hα0 hα1 hγ
  rw [betaPowerWeightMeasure_def]
  refine integrable_dirac_zero_add_withDensity measurableSet_Ioo
    (aemeasurable_betaPowerDensity b α γ) (nonneg_betaPowerDensity hb hα0 hγ) ?_
  have hint : IntegrableOn
      (fun x ↦ α * (1 - γ) * b ^ (γ - 1) * (f x * x ^ (-γ))) (Set.Ioo 0 b) :=
    (integrableOn_continuousOn_mul_rpow_neg hb hγ hf).const_mul (α * (1 - γ) * b ^ (γ - 1))
  exact hint.congr_fun (fun x _ ↦ by ring) measurableSet_Ioo

/-- Integral expansion against `betaPowerWeightMeasure b α γ` for a function continuous on
`[0, b]`, when `0 < b`, `0 < α ≤ 1`, and `γ < 1`. -/
theorem integral_betaPowerWeightMeasure {b α γ : ℝ}
    (hb : 0 < b) (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : γ < 1)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 b)) :
    ∫ x, f x ∂(betaPowerWeightMeasure b α γ) =
      (1 - α) * f 0 + α * (1 - γ) * b ^ (γ - 1) * ∫ x in Set.Ioo 0 b, f x * x ^ (-γ) := by
  have hmul : IntegrableOn
      (fun x ↦ α * (1 - γ) * b ^ (γ - 1) * (f x * x ^ (-γ))) (Set.Ioo 0 b) :=
    (integrableOn_continuousOn_mul_rpow_neg hb hγ hf).const_mul (α * (1 - γ) * b ^ (γ - 1))
  have hint : IntegrableOn
      (fun x ↦ (α * (1 - γ) * b ^ (γ - 1) * x ^ (-γ)) * f x) (Set.Ioo 0 b) :=
    hmul.congr_fun (fun x _ ↦ by ring) measurableSet_Ioo
  rw [betaPowerWeightMeasure_def,
    integral_dirac_zero_add_withDensity (sub_nonneg.mpr hα1) measurableSet_Ioo
      (aemeasurable_betaPowerDensity b α γ) (nonneg_betaPowerDensity hb hα0 hγ) hint]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring

/-- The identity function is integrable under `betaPowerWeightMeasure b α γ` for `0 < b`,
`0 < α ≤ 1`, and `γ < 1`. -/
theorem integrable_id_betaPowerWeightMeasure {b α γ : ℝ}
    (hb : 0 < b) (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : γ < 1) :
    Integrable id (betaPowerWeightMeasure b α γ) :=
  integrable_betaPowerWeightMeasure hb hα0 hα1 hγ continuousOn_id

/-- The first moment of `betaPowerWeightMeasure b α γ` is `α * b * (1 - γ) / (2 - γ)` for
`0 < b`, `0 < α ≤ 1`, and `γ < 1`. -/
theorem integral_id_betaPowerWeightMeasure {b α γ : ℝ}
    (hb : 0 < b) (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : γ < 1) :
    ∫ x, x ∂(betaPowerWeightMeasure b α γ) = α * b * (1 - γ) / (2 - γ) := by
  rw [show (∫ x, x ∂betaPowerWeightMeasure b α γ) = ∫ x, id x ∂betaPowerWeightMeasure b α γ from
    rfl, integral_betaPowerWeightMeasure hb hα0 hα1 hγ continuousOn_id]
  simp only [id_eq]
  have hcongr : ∀ x ∈ Set.Ioo (0 : ℝ) b, x * x ^ (-γ) = x ^ (1 - γ) := fun x hx ↦ by
    nth_rw 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx.1, sub_eq_add_neg]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    integral_Ioo_rpow hb (by linarith : -1 < 1 - γ), show 1 - γ + 1 = 2 - γ by ring]
  have hbpow : b ^ (γ - 1) * b ^ (2 - γ) = b := by
    rw [← Real.rpow_add hb, show γ - 1 + (2 - γ) = 1 by ring, Real.rpow_one]
  calc (1 - α) * 0 + α * (1 - γ) * b ^ (γ - 1) * (b ^ (2 - γ) / (2 - γ))
      = α * (b ^ (γ - 1) * b ^ (2 - γ)) * (1 - γ) / (2 - γ) := by ring
    _ = α * b * (1 - γ) / (2 - γ) := by rw [hbpow]

/-- The square function is integrable under `betaPowerWeightMeasure b α γ` for `0 < b`,
`0 < α ≤ 1`, and `γ < 1`. -/
theorem integrable_sq_betaPowerWeightMeasure {b α γ : ℝ}
    (hb : 0 < b) (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : γ < 1) :
    Integrable (fun x : ℝ ↦ x ^ 2) (betaPowerWeightMeasure b α γ) :=
  integrable_betaPowerWeightMeasure hb hα0 hα1 hγ (continuous_pow 2).continuousOn

/-- The second moment of `betaPowerWeightMeasure b α γ` is `α * b ^ 2 * (1 - γ) / (3 - γ)` for
`0 < b`, `0 < α ≤ 1`, and `γ < 1`. -/
theorem integral_sq_betaPowerWeightMeasure {b α γ : ℝ}
    (hb : 0 < b) (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : γ < 1) :
    ∫ x, x ^ 2 ∂(betaPowerWeightMeasure b α γ) = α * b ^ 2 * (1 - γ) / (3 - γ) := by
  rw [integral_betaPowerWeightMeasure hb hα0 hα1 hγ (continuous_pow 2).continuousOn]
  have hcongr : ∀ x ∈ Set.Ioo (0 : ℝ) b, x ^ 2 * x ^ (-γ) = x ^ (2 - γ) := fun x hx ↦ by
    rw [← Real.rpow_natCast x 2, Nat.cast_ofNat, ← Real.rpow_add hx.1, sub_eq_add_neg]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    integral_Ioo_rpow hb (by linarith : -1 < 2 - γ), show 2 - γ + 1 = 3 - γ by ring]
  have hbpow : b ^ (γ - 1) * b ^ (3 - γ) = b ^ 2 := by
    rw [← Real.rpow_add hb, show γ - 1 + (3 - γ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  calc (1 - α) * 0 ^ 2 + α * (1 - γ) * b ^ (γ - 1) * (b ^ (3 - γ) / (3 - γ))
      = α * (b ^ (γ - 1) * b ^ (3 - γ)) * (1 - γ) / (3 - γ) := by ring
    _ = α * b ^ 2 * (1 - γ) / (3 - γ) := by rw [hbpow]

/-- For `0 < b`, `0 < α ≤ 1`, and `γ < 1`, `betaPowerWeightMeasure b α γ` has mean `1` if and
only if `1 / b < α` and `γ = 1 - 1 / (α * b - 1)`. -/
theorem integral_id_betaPowerWeightMeasure_eq_one_iff {b α γ : ℝ}
    (hb : 0 < b) (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ : γ < 1) :
    ∫ x, x ∂(betaPowerWeightMeasure b α γ) = 1 ↔ 1 / b < α ∧ γ = 1 - 1 / (α * b - 1) := by
  rw [integral_id_betaPowerWeightMeasure hb hα0 hα1 hγ,
    div_eq_iff (by linarith : 2 - γ ≠ 0), one_mul]
  constructor
  · intro h
    have hprod : (α * b - 1) * (1 - γ) = 1 := by linarith
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
    have hab1 : 0 < α * b - 1 := by
      by_contra hle
      push Not at hle
      nlinarith
    refine ⟨(div_lt_iff₀ hb).mpr (by linarith), ?_⟩
    have hdiv : 1 - γ = 1 / (α * b - 1) := by
      rw [eq_div_iff hab1.ne']
      linarith
    linarith
  · rintro ⟨hαb, rfl⟩
    have hab1 : 0 < α * b - 1 := sub_pos.mpr ((div_lt_iff₀ hb).mp hαb)
    field_simp [hab1.ne']
    ring

/-- For `0 < b`, `1 / b < α ≤ 1`, and `γ < 1`, the second moment of `betaPowerWeightMeasure b α γ`
is strictly less than `b` if and only if `1 - 2 / (α * b - 1) < γ`. -/
theorem integral_sq_betaPowerWeightMeasure_lt_iff {b α γ : ℝ}
    (hb : 0 < b) (hαb : 1 / b < α) (hα1 : α ≤ 1) (hγ : γ < 1) :
    ∫ x, x ^ 2 ∂(betaPowerWeightMeasure b α γ) < b ↔ 1 - 2 / (α * b - 1) < γ := by
  have hα0 : 0 < α := (div_pos one_pos hb).trans hαb
  have hab1 : 0 < α * b - 1 := sub_pos.mpr ((div_lt_iff₀ hb).mp hαb)
  rw [integral_sq_betaPowerWeightMeasure hb hα0 hα1 hγ,
    div_lt_iff₀ (by linarith : 0 < 3 - γ)]
  constructor
  · intro h
    have h1 : α * b * (1 - γ) < 3 - γ := by nlinarith
    have h2 : (1 - γ) * (α * b - 1) < 2 := by linarith
    have h3 : 1 - γ < 2 / (α * b - 1) := (lt_div_iff₀ hab1).mpr h2
    linarith
  · intro h
    have h3 : 1 - γ < 2 / (α * b - 1) := by linarith
    have h2 : (1 - γ) * (α * b - 1) < 2 := (lt_div_iff₀ hab1).mp h3
    have h1 : α * b * (1 - γ) < 3 - γ := by linarith
    nlinarith

/-- When `1 < b`, `1 / b < α ≤ 1`, and `γ = 1 - 1 / (α * b - 1)`, the parameter `γ` lies below `1`,
`betaPowerWeightMeasure b α γ` is a probability measure of mean `1`, and its second moment is
strictly less than `b`. -/
theorem betaPowerWeightMeasure_moments_of_gamma_eq {b α γ : ℝ}
    (hb1 : 1 < b) (hαb : 1 / b < α) (hα1 : α ≤ 1) (hγ : γ = 1 - 1 / (α * b - 1)) :
    γ < 1 ∧ IsProbabilityMeasure (betaPowerWeightMeasure b α γ) ∧
      ∫ x, x ∂(betaPowerWeightMeasure b α γ) = 1 ∧
      ∫ x, x ^ 2 ∂(betaPowerWeightMeasure b α γ) < b := by
  have hb : 0 < b := zero_lt_one.trans hb1
  have hα0 : 0 < α := (div_pos one_pos hb).trans hαb
  have hab1 : 0 < α * b - 1 := sub_pos.mpr ((div_lt_iff₀ hb).mp hαb)
  have hγ_lt : γ < 1 := by
    rw [hγ]
    linarith [div_pos one_pos hab1]
  refine ⟨hγ_lt, isProbabilityMeasure_betaPowerWeightMeasure hb hα0 hα1 hγ_lt,
    (integral_id_betaPowerWeightMeasure_eq_one_iff hb hα0 hα1 hγ_lt).mpr ⟨hαb, hγ⟩,
    (integral_sq_betaPowerWeightMeasure_lt_iff hb hαb hα1 hγ_lt).mpr ?_⟩
  rw [hγ]
  linarith [div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2) hab1]

/-- When `1 < b`, `1 / b < α ≤ 1`, and `γ = 1 - 1 / (α * b - 1)`, the second moment of
`betaPowerWeightMeasure b α γ` is strictly less than `b`. -/
theorem integral_sq_betaPowerWeightMeasure_lt_of_gamma_eq {b α γ : ℝ}
    (hb1 : 1 < b) (hαb : 1 / b < α) (hα1 : α ≤ 1) (hγ : γ = 1 - 1 / (α * b - 1)) :
    ∫ x, x ^ 2 ∂(betaPowerWeightMeasure b α γ) < b :=
  (betaPowerWeightMeasure_moments_of_gamma_eq hb1 hαb hα1 hγ).2.2.2

/-- When `1 < b`, `1 / b < α ≤ 1`, and `γ = 1 - 1 / (α * b - 1)`, the first moment of
`betaPowerWeightMeasure b α γ` equals `1`. -/
theorem integral_id_betaPowerWeightMeasure_eq_one_of_gamma_eq {b α γ : ℝ}
    (hb1 : 1 < b) (hαb : 1 / b < α) (hα1 : α ≤ 1) (hγ : γ = 1 - 1 / (α * b - 1)) :
    ∫ x, x ∂(betaPowerWeightMeasure b α γ) = 1 :=
  (betaPowerWeightMeasure_moments_of_gamma_eq hb1 hαb hα1 hγ).2.2.1

/-! ### 2. Discrete offspring measures on `ℕ` -/

/-- The probability-generating function of the Dirac measure at `m : ℕ` is `x ↦ x ^ m`. -/
theorem pgf_dirac (m : ℕ) (x : ℝ) :
    TauCeti.Probability.pgf id (Measure.dirac m) x = x ^ m := by
  simp [TauCeti.Probability.pgf_def]

/-- Two-point offspring measure `(1 - ρ) δ_m + ρ δ_k` on `ℕ`. -/
noncomputable def twoPointOffspringMeasure (m k : ℕ) (ρ : ℝ) : Measure ℕ :=
  ENNReal.ofReal (1 - ρ) • Measure.dirac m + ENNReal.ofReal ρ • Measure.dirac k

/-- Defining formula for `twoPointOffspringMeasure`. -/
theorem twoPointOffspringMeasure_def (m k : ℕ) (ρ : ℝ) :
    twoPointOffspringMeasure m k ρ =
      ENNReal.ofReal (1 - ρ) • Measure.dirac m + ENNReal.ofReal ρ • Measure.dirac k :=
  (rfl)

/-- For `0 ≤ ρ ≤ 1`, `twoPointOffspringMeasure m k ρ` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_twoPointOffspringMeasure {m k : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsProbabilityMeasure (twoPointOffspringMeasure m k ρ) where
  measure_univ := by
    rw [twoPointOffspringMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hρ1) hρ0, sub_add_cancel, ENNReal.ofReal_one]

private lemma integral_twoPointOffspringMeasure {m k : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (f : ℕ → ℝ) :
    ∫ n, f n ∂(twoPointOffspringMeasure m k ρ) = (1 - ρ) * f m + ρ * f k := by
  have hm : Integrable f (ENNReal.ofReal (1 - ρ) • Measure.dirac m) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hk : Integrable f (ENNReal.ofReal ρ • Measure.dirac k) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [twoPointOffspringMeasure_def, integral_add_measure hm hk, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hρ1), ENNReal.toReal_ofReal hρ0,
    smul_eq_mul, smul_eq_mul]

/-- For `0 ≤ ρ ≤ 1`, the probability-generating function of `twoPointOffspringMeasure m k ρ` is
`(1 - ρ) * x ^ m + ρ * x ^ k`. -/
theorem pgf_twoPointOffspringMeasure {m k : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x : ℝ) :
    TauCeti.Probability.pgf id (twoPointOffspringMeasure m k ρ) x =
      (1 - ρ) * x ^ m + ρ * x ^ k := by
  rw [TauCeti.Probability.pgf_def]
  exact integral_twoPointOffspringMeasure hρ0 hρ1 (fun n ↦ x ^ n)

/-- Every real-valued function on `ℕ` is integrable under `twoPointOffspringMeasure m k ρ`; in
particular, `n ↦ (n : ℝ)` is integrable. -/
@[simp]
theorem integrable_natCast_twoPointOffspringMeasure (m k : ℕ) (ρ : ℝ) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (twoPointOffspringMeasure m k ρ) := by
  rw [twoPointOffspringMeasure_def, integrable_add_measure]
  exact ⟨(integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top,
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top⟩

/-- The second moment integrand `n ↦ (n : ℝ) ^ 2` is integrable under
`twoPointOffspringMeasure m k ρ`. -/
@[simp]
theorem integrable_sq_twoPointOffspringMeasure (m k : ℕ) (ρ : ℝ) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (twoPointOffspringMeasure m k ρ) := by
  rw [twoPointOffspringMeasure_def, integrable_add_measure]
  exact ⟨(integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top,
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top⟩

/-- For `0 ≤ ρ ≤ 1`, the expectation of `twoPointOffspringMeasure m k ρ` is
`(1 - ρ) * m + ρ * k`. -/
theorem integral_natCast_twoPointOffspringMeasure {m k : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∫ n : ℕ, (n : ℝ) ∂(twoPointOffspringMeasure m k ρ) = (1 - ρ) * (m : ℝ) + ρ * (k : ℝ) :=
  integral_twoPointOffspringMeasure hρ0 hρ1 (fun n ↦ (n : ℝ))

/-- For `0 ≤ ρ ≤ 1`, the second factorial moment of `twoPointOffspringMeasure m k ρ` is
`(1 - ρ) * (m * (m - 1)) + ρ * (k * (k - 1))`. -/
theorem integral_mul_sub_one_twoPointOffspringMeasure {m k : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) ∂(twoPointOffspringMeasure m k ρ) =
      (1 - ρ) * ((m : ℝ) * ((m : ℝ) - 1)) + ρ * ((k : ℝ) * ((k : ℝ) - 1)) :=
  integral_twoPointOffspringMeasure hρ0 hρ1 (fun n ↦ (n : ℝ) * ((n : ℝ) - 1))

/-- Shifted geometric offspring measure `∑_{k ≥ 0} (1 - p) p^k δ_{k + s}` on `ℕ`. -/
noncomputable def shiftedGeomOffspringMeasure (s : ℕ) (p : ℝ) : Measure ℕ :=
  Measure.sum (fun k : ℕ ↦ ENNReal.ofReal ((1 - p) * p ^ k) • Measure.dirac (k + s))

/-- Defining formula for `shiftedGeomOffspringMeasure`. -/
theorem shiftedGeomOffspringMeasure_def (s : ℕ) (p : ℝ) :
    shiftedGeomOffspringMeasure s p =
      Measure.sum (fun k : ℕ ↦ ENNReal.ofReal ((1 - p) * p ^ k) • Measure.dirac (k + s)) :=
  (rfl)

private lemma shiftedGeomWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (k : ℕ) :
    0 ≤ (1 - p) * p ^ k :=
  mul_nonneg (sub_nonneg.mpr hp1.le) (pow_nonneg hp0 k)

private lemma hasSum_shiftedGeomWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    HasSum (fun k : ℕ ↦ (1 - p) * p ^ k) 1 := by
  have hp_norm : ‖p‖ < 1 := by rwa [Real.norm_of_nonneg hp0]
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  simpa [mul_inv_cancel₀ h1p] using (hasSum_geometric_of_norm_lt_one hp_norm).mul_left (1 - p)

private lemma hasSum_coe_shiftedGeomWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    HasSum (fun k : ℕ ↦ (1 - p) * p ^ k * (k : ℝ)) (p / (1 - p)) := by
  have hp_norm : ‖p‖ < 1 := by rwa [Real.norm_of_nonneg hp0]
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hp_norm).mul_left (1 - p)
  convert h using 1
  · ext k; ring
  · field_simp [h1p]

private lemma hasSum_sq_shiftedGeomWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    HasSum (fun k : ℕ ↦ (1 - p) * p ^ k * (k : ℝ) ^ 2) (p * (1 + p) / (1 - p) ^ 2) := by
  have hp_norm : ‖p‖ < 1 := by rwa [Real.norm_of_nonneg hp0]
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have h := (hasSum_sq_mul_geometric_of_norm_lt_one hp_norm).mul_left (1 - p)
  convert h using 1
  · ext k; ring
  · field_simp [h1p]

/-- For `0 ≤ p < 1`, `shiftedGeomOffspringMeasure s p` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_shiftedGeomOffspringMeasure {s : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    IsProbabilityMeasure (shiftedGeomOffspringMeasure s p) := by
  rw [shiftedGeomOffspringMeasure_def]
  exact (hasSum_shiftedGeomWeight hp0 hp1).isProbabilityMeasure_sum_dirac
    (shiftedGeomWeight_nonneg hp0 hp1)

/-- For `0 ≤ p < 1` and `|p * x| < 1`, the monomial `n ↦ x ^ n` is integrable under
`shiftedGeomOffspringMeasure s p`. -/
theorem integrable_pow_shiftedGeomOffspringMeasure {s : ℕ} {p x : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hx : |p * x| < 1) :
    Integrable (fun n : ℕ ↦ x ^ n) (shiftedGeomOffspringMeasure s p) := by
  rw [shiftedGeomOffspringMeasure_def, integrable_sum_dirac_iff (by simp)]
  have hnorm : ‖|p * x|‖ < 1 := by simpa using hx
  have hsum := (summable_geometric_of_norm_lt_one hnorm).mul_left ((1 - p) * |x| ^ s)
  refine hsum.congr fun k ↦ ?_
  rw [ENNReal.toReal_ofReal (shiftedGeomWeight_nonneg hp0 hp1 k), Real.norm_eq_abs,
    abs_pow, pow_add, abs_mul, abs_of_nonneg hp0, mul_pow]
  ring

/-- For `0 ≤ p < 1` and `|p * x| < 1`, the probability-generating function of
`shiftedGeomOffspringMeasure s p` at `x` equals `(1 - p) * x ^ s / (1 - p * x)`. -/
theorem pgf_shiftedGeomOffspringMeasure {s : ℕ} {p x : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hx : |p * x| < 1) :
    TauCeti.Probability.pgf id (shiftedGeomOffspringMeasure s p) x =
      (1 - p) * x ^ s / (1 - p * x) := by
  have hpx : ‖p * x‖ < 1 := by rwa [Real.norm_eq_abs]
  have hgeom := (hasSum_geometric_of_norm_lt_one hpx).mul_left ((1 - p) * x ^ s)
  rw [TauCeti.Probability.pgf_def, shiftedGeomOffspringMeasure_def,
    integral_sum_dirac (by simp)]
  have heq : (fun k : ℕ ↦ (ENNReal.ofReal ((1 - p) * p ^ k)).toReal • x ^ (id (k + s))) =
      fun k : ℕ ↦ (1 - p) * x ^ s * (p * x) ^ k := by
    ext k
    rw [ENNReal.toReal_ofReal (shiftedGeomWeight_nonneg hp0 hp1 k), id_eq, smul_eq_mul,
      pow_add, mul_pow]
    ring
  rw [heq, hgeom.tsum_eq, div_eq_mul_inv]

/-- On `[0, 1]`, for `0 ≤ p < 1`, the probability-generating function of
`shiftedGeomOffspringMeasure s p` equals `(1 - p) * x ^ s / (1 - p * x)`. -/
theorem pgf_shiftedGeomOffspringMeasure_of_mem_Icc {s : ℕ} {p x : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hx : x ∈ Set.Icc 0 1) :
    TauCeti.Probability.pgf id (shiftedGeomOffspringMeasure s p) x =
      (1 - p) * x ^ s / (1 - p * x) := by
  apply pgf_shiftedGeomOffspringMeasure hp0 hp1
  rw [abs_of_nonneg (mul_nonneg hp0 hx.1)]
  nlinarith [hx.2]

/-- For `0 ≤ p < 1`, `n ↦ (n : ℝ)` is integrable under `shiftedGeomOffspringMeasure s p`. -/
theorem integrable_natCast_shiftedGeomOffspringMeasure {s : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (shiftedGeomOffspringMeasure s p) := by
  rw [shiftedGeomOffspringMeasure_def, integrable_sum_dirac_iff (by simp)]
  have hsum := (hasSum_coe_shiftedGeomWeight hp0 hp1).add
    ((hasSum_shiftedGeomWeight hp0 hp1).mul_right (s : ℝ))
  refine hsum.summable.congr fun k ↦ ?_
  rw [ENNReal.toReal_ofReal (shiftedGeomWeight_nonneg hp0 hp1 k), Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_add]
  ring

/-- For `0 ≤ p < 1`, `n ↦ (n : ℝ) ^ 2` is integrable under `shiftedGeomOffspringMeasure s p`. -/
theorem integrable_sq_shiftedGeomOffspringMeasure {s : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (shiftedGeomOffspringMeasure s p) := by
  rw [shiftedGeomOffspringMeasure_def, integrable_sum_dirac_iff (by simp)]
  have hsum := ((hasSum_sq_shiftedGeomWeight hp0 hp1).add
    ((hasSum_coe_shiftedGeomWeight hp0 hp1).mul_right (2 * (s : ℝ)))).add
    ((hasSum_shiftedGeomWeight hp0 hp1).mul_right ((s : ℝ) ^ 2))
  refine hsum.summable.congr fun k ↦ ?_
  rw [ENNReal.toReal_ofReal (shiftedGeomWeight_nonneg hp0 hp1 k), Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _), Nat.cast_add]
  ring

/-- For `0 ≤ p < 1`, the expectation of `shiftedGeomOffspringMeasure s p` is
`s + p / (1 - p)`. -/
theorem integral_natCast_shiftedGeomOffspringMeasure {s : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∫ n : ℕ, (n : ℝ) ∂(shiftedGeomOffspringMeasure s p) = (s : ℝ) + p / (1 - p) := by
  have hsum := ((hasSum_shiftedGeomWeight hp0 hp1).mul_right (s : ℝ)).add
    (hasSum_coe_shiftedGeomWeight hp0 hp1)
  rw [shiftedGeomOffspringMeasure_def, integral_sum_dirac (by simp)]
  have heq : (fun k : ℕ ↦ (ENNReal.ofReal ((1 - p) * p ^ k)).toReal • ((k + s : ℕ) : ℝ)) =
      fun k : ℕ ↦ (1 - p) * p ^ k * (s : ℝ) + (1 - p) * p ^ k * (k : ℝ) := by
    ext k
    rw [ENNReal.toReal_ofReal (shiftedGeomWeight_nonneg hp0 hp1 k), smul_eq_mul, Nat.cast_add]
    ring
  rw [heq, hsum.tsum_eq, one_mul]

/-- For `0 ≤ p < 1`, the second factorial moment of `shiftedGeomOffspringMeasure s p` is
`s * (s - 1) + 2 * s * (p / (1 - p)) + 2 * (p / (1 - p)) ^ 2`. -/
theorem integral_mul_sub_one_shiftedGeomOffspringMeasure {s : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) ∂(shiftedGeomOffspringMeasure s p) =
      (s : ℝ) * ((s : ℝ) - 1) + 2 * (s : ℝ) * (p / (1 - p)) + 2 * (p / (1 - p)) ^ 2 := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have hsum := (((hasSum_shiftedGeomWeight hp0 hp1).mul_right ((s : ℝ) * ((s : ℝ) - 1))).add
    ((hasSum_coe_shiftedGeomWeight hp0 hp1).mul_right (2 * (s : ℝ) - 1))).add
    (hasSum_sq_shiftedGeomWeight hp0 hp1)
  rw [shiftedGeomOffspringMeasure_def, integral_sum_dirac (by simp)]
  have heq : (fun k : ℕ ↦ (ENNReal.ofReal ((1 - p) * p ^ k)).toReal •
        (((k + s : ℕ) : ℝ) * (((k + s : ℕ) : ℝ) - 1))) =
      fun k : ℕ ↦ (1 - p) * p ^ k * ((s : ℝ) * ((s : ℝ) - 1)) +
        (1 - p) * p ^ k * (k : ℝ) * (2 * (s : ℝ) - 1) +
        (1 - p) * p ^ k * (k : ℝ) ^ 2 := by
    ext k
    rw [ENNReal.toReal_ofReal (shiftedGeomWeight_nonneg hp0 hp1 k), smul_eq_mul, Nat.cast_add]
    ring
  rw [heq, hsum.tsum_eq]
  field_simp [h1p]
  ring

/-! ### 3. Explicit Laplace-transform kernels and probability measures on `ℝ` -/

/-! #### 3a. Gamma distribution -/

/-- `gammaMeasure a r` assigns zero mass to `(-∞, 0)`. -/
theorem gammaMeasure_Iio_zero (a r : ℝ) :
    gammaMeasure a r (Set.Iio 0) = 0 := by
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

/-- For `0 < a`, `0 < r`, and `0 ≤ t`, `s ↦ exp (-(t * s))` is integrable under
`gammaMeasure a r`. -/
theorem integrable_exp_neg_mul_gammaMeasure {a r t : ℝ}
    (ha : 0 < a) (hr : 0 < r) (ht : 0 ≤ t) :
    Integrable (fun s : ℝ ↦ Real.exp (-(t * s))) (gammaMeasure a r) := by
  have h := TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha hr (by linarith : -t < r)
  exact h.congr (ae_of_all _ fun s ↦ by dsimp; rw [neg_mul])

/-- For `0 < a`, `0 < r`, and `0 ≤ t`, the Laplace transform of `gammaMeasure a r` at `t` is
`(1 + t / r) ^ (-a)`. -/
theorem integral_exp_neg_mul_gammaMeasure {a r t : ℝ}
    (ha : 0 < a) (hr : 0 < r) (ht : 0 ≤ t) :
    ∫ s, Real.exp (-(t * s)) ∂(gammaMeasure a r) = (1 + t / r) ^ (-a) := by
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure ha hr (by linarith : -t < r)
  rw [mgf] at hmgf
  simp only [id_eq, neg_mul, neg_div, sub_neg_eq_add] at hmgf
  exact hmgf

private lemma exp_neg_add_mul (t lam s : ℝ) :
    Real.exp (-((t + lam) * s)) = Real.exp (-(lam * s)) * Real.exp (-(t * s)) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-! #### 3b. Affine-exponential mixture -/

/-- Affine-exponential mixture measure `c₀ δ₀ + (c₁ + c₂ s) e^{-lam s} 1_{(0, ∞)}(s) ds` on `ℝ`. -/
noncomputable def affineExpMeasure (c₀ c₁ c₂ lam : ℝ) : Measure ℝ :=
  ENNReal.ofReal c₀ • Measure.dirac 0 +
    (volume.restrict (Set.Ioi 0)).withDensity
      (fun s ↦ ENNReal.ofReal ((c₁ + c₂ * s) * Real.exp (-(lam * s))))

/-- Defining formula for `affineExpMeasure`. -/
theorem affineExpMeasure_def (c₀ c₁ c₂ lam : ℝ) :
    affineExpMeasure c₀ c₁ c₂ lam =
      ENNReal.ofReal c₀ • Measure.dirac 0 +
        (volume.restrict (Set.Ioi 0)).withDensity
          (fun s ↦ ENNReal.ofReal ((c₁ + c₂ * s) * Real.exp (-(lam * s)))) :=
  (rfl)

/-- `affineExpMeasure c₀ c₁ c₂ lam` assigns zero mass to `(-∞, 0)`. -/
@[simp]
theorem affineExpMeasure_Iio_zero (c₀ c₁ c₂ lam : ℝ) :
    affineExpMeasure c₀ c₁ c₂ lam (Set.Iio 0) = 0 := by
  rw [affineExpMeasure_def]
  exact dirac_zero_add_withDensity_Iio_zero
    (Set.disjoint_left.mpr fun _ hx hxs ↦ hx.out.not_gt hxs.out) _

private lemma integrableOn_affineExpKernel {c₁ c₂ r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ (c₁ + c₂ * s) * Real.exp (-(r * s))) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun s : ℝ ↦ c₁ * Real.exp (-(r * s))) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi one_pos hr).const_mul c₁)
      (fun s _ ↦ by simp) measurableSet_Ioi
  have h2 : IntegrableOn (fun s : ℝ ↦ c₂ * (s * Real.exp (-(r * s)))) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi two_pos hr).const_mul c₂)
      (fun s _ ↦ by rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]) measurableSet_Ioi
  exact (h1.add h2).congr_fun (fun s _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi

private lemma integral_affineExpKernel {c₁ c₂ r : ℝ} (hr : 0 < r) :
    ∫ s in Set.Ioi (0 : ℝ), (c₁ + c₂ * s) * Real.exp (-(r * s)) =
      c₁ / r + c₂ / r ^ 2 := by
  have h1 : IntegrableOn (fun s : ℝ ↦ c₁ * Real.exp (-(r * s))) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi one_pos hr).const_mul c₁)
      (fun s _ ↦ by simp) measurableSet_Ioi
  have h2 : IntegrableOn (fun s : ℝ ↦ c₂ * (s * Real.exp (-(r * s)))) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi two_pos hr).const_mul c₂)
      (fun s _ ↦ by rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]) measurableSet_Ioi
  have heq1 : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(r * s)) = 1 / r := by
    simpa [Real.Gamma_one] using Real.integral_rpow_mul_exp_neg_mul_Ioi one_pos hr
  have heq2 : ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(r * s)) = 1 / r ^ 2 := by
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi two_pos hr
    rw [show (2 : ℝ) - 1 = 1 by ring, hG2, mul_one,
      show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, one_div_pow] at h
    simpa [Real.rpow_one] using h
  calc ∫ s in Set.Ioi (0 : ℝ), (c₁ + c₂ * s) * Real.exp (-(r * s))
      = ∫ s in Set.Ioi (0 : ℝ),
          (c₁ * Real.exp (-(r * s)) + c₂ * (s * Real.exp (-(r * s)))) :=
        setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
    _ = c₁ * (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(r * s))) +
          c₂ * (∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(r * s))) := by
        rw [MeasureTheory.integral_add h1 h2, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul]
    _ = c₁ / r + c₂ / r ^ 2 := by
        rw [heq1, heq2]
        ring

/-- When `0 ≤ c₀`, `0 < lam`, `0 ≤ c₁ + c₂ * s` for all `s > 0`, and
`c₀ + c₁ / lam + c₂ / lam ^ 2 = 1`, `affineExpMeasure c₀ c₁ c₂ lam` is a probability measure. -/
theorem isProbabilityMeasure_affineExpMeasure {c₀ c₁ c₂ lam : ℝ}
    (hc₀ : 0 ≤ c₀) (hlam : 0 < lam) (hpos : ∀ s > 0, 0 ≤ c₁ + c₂ * s)
    (hmass : c₀ + c₁ / lam + c₂ / lam ^ 2 = 1) :
    IsProbabilityMeasure (affineExpMeasure c₀ c₁ c₂ lam) := by
  rw [affineExpMeasure_def]
  refine isProbabilityMeasure_dirac_zero_add_withDensity hc₀ measurableSet_Ioi
    (fun s hs ↦ mul_nonneg (hpos s hs) (Real.exp_pos _).le)
    (integrableOn_affineExpKernel hlam) ?_
  rw [integral_affineExpKernel hlam]
  linarith

/-- For `0 < lam`, `0 ≤ c₁ + c₂ * s` on `(0, ∞)`, and `0 ≤ t`, `s ↦ exp (-(t * s))` is integrable
under `affineExpMeasure c₀ c₁ c₂ lam`. -/
theorem integrable_exp_neg_mul_affineExpMeasure {c₀ c₁ c₂ lam t : ℝ}
    (hlam : 0 < lam) (hpos : ∀ s > 0, 0 ≤ c₁ + c₂ * s) (ht : 0 ≤ t) :
    Integrable (fun s : ℝ ↦ Real.exp (-(t * s))) (affineExpMeasure c₀ c₁ c₂ lam) := by
  rw [affineExpMeasure_def]
  refine integrable_dirac_zero_add_withDensity measurableSet_Ioi
    (Measurable.aemeasurable (by fun_prop))
    (fun s hs ↦ mul_nonneg (hpos s hs) (Real.exp_pos _).le) ?_
  refine (integrableOn_affineExpKernel (c₁ := c₁) (c₂ := c₂) (by linarith : 0 < t + lam)).congr_fun
    (fun s _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [exp_neg_add_mul]
  ring

/-- For `0 ≤ c₀`, `0 < lam`, `0 ≤ c₁ + c₂ * s` on `(0, ∞)`, and `0 ≤ t`, the Laplace transform of
`affineExpMeasure c₀ c₁ c₂ lam` at `t` is `c₀ + c₁ / (t + lam) + c₂ / (t + lam) ^ 2`. -/
theorem integral_exp_neg_mul_affineExpMeasure {c₀ c₁ c₂ lam t : ℝ}
    (hc₀ : 0 ≤ c₀) (hlam : 0 < lam) (hpos : ∀ s > 0, 0 ≤ c₁ + c₂ * s) (ht : 0 ≤ t) :
    ∫ s, Real.exp (-(t * s)) ∂(affineExpMeasure c₀ c₁ c₂ lam) =
      c₀ + c₁ / (t + lam) + c₂ / (t + lam) ^ 2 := by
  have hint : IntegrableOn
      (fun s : ℝ ↦ (c₁ + c₂ * s) * Real.exp (-(lam * s)) * Real.exp (-(t * s))) (Set.Ioi 0) := by
    refine (integrableOn_affineExpKernel (c₁ := c₁) (c₂ := c₂)
      (by linarith : 0 < t + lam)).congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [exp_neg_add_mul]
    ring
  rw [affineExpMeasure_def,
    integral_dirac_zero_add_withDensity hc₀ measurableSet_Ioi
      (Measurable.aemeasurable (by fun_prop))
      (fun s hs ↦ mul_nonneg (hpos s hs) (Real.exp_pos _).le) hint]
  have hcongr : ∀ s ∈ Set.Ioi (0 : ℝ),
      Real.exp (-(t * s)) * ((c₁ + c₂ * s) * Real.exp (-(lam * s))) =
        (c₁ + c₂ * s) * Real.exp (-((t + lam) * s)) := fun s _ ↦ by
    rw [exp_neg_add_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_affineExpKernel (by linarith : 0 < t + lam), mul_zero, neg_zero, Real.exp_zero,
    mul_one, add_assoc]

/-! #### 3c. Inverse-square-root exponential mixture -/

/-- Inverse-square-root exponential mixture measure
`c₀ δ₀ + (c₁ / √(π s)) e^{-lam s} 1_{(0, ∞)}(s) ds` on `ℝ`. -/
noncomputable def invSqrtExpMeasure (c₀ c₁ lam : ℝ) : Measure ℝ :=
  ENNReal.ofReal c₀ • Measure.dirac 0 +
    (volume.restrict (Set.Ioi 0)).withDensity
      (fun s ↦ ENNReal.ofReal (c₁ / Real.sqrt (Real.pi * s) * Real.exp (-(lam * s))))

/-- Defining formula for `invSqrtExpMeasure`. -/
theorem invSqrtExpMeasure_def (c₀ c₁ lam : ℝ) :
    invSqrtExpMeasure c₀ c₁ lam =
      ENNReal.ofReal c₀ • Measure.dirac 0 +
        (volume.restrict (Set.Ioi 0)).withDensity
          (fun s ↦ ENNReal.ofReal (c₁ / Real.sqrt (Real.pi * s) * Real.exp (-(lam * s)))) :=
  (rfl)

/-- `invSqrtExpMeasure c₀ c₁ lam` assigns zero mass to `(-∞, 0)`. -/
@[simp]
theorem invSqrtExpMeasure_Iio_zero (c₀ c₁ lam : ℝ) :
    invSqrtExpMeasure c₀ c₁ lam (Set.Iio 0) = 0 := by
  rw [invSqrtExpMeasure_def]
  exact dirac_zero_add_withDensity_Iio_zero
    (Set.disjoint_left.mpr fun _ hx hxs ↦ hx.out.not_gt hxs.out) _

private lemma inv_sqrt_pi_mul_eq_rpow {s : ℝ} (hs : 0 < s) :
    1 / Real.sqrt (Real.pi * s) = (Real.sqrt Real.pi)⁻¹ * s ^ ((1 / 2 : ℝ) - 1) := by
  rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow s,
    show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hs.le, one_div, mul_inv]

private lemma integrableOn_invSqrtExpKernel {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ 1 / Real.sqrt (Real.pi * s) * Real.exp (-(r * s))) (Set.Ioi 0) :=
  IntegrableOn.congr_fun
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
      (by norm_num : (0 : ℝ) < 1 / 2) hr).const_mul (Real.sqrt Real.pi)⁻¹)
    (fun s hs ↦ by rw [inv_sqrt_pi_mul_eq_rpow hs, mul_assoc]) measurableSet_Ioi

private lemma integral_invSqrtExpKernel {r : ℝ} (hr : 0 < r) :
    ∫ s in Set.Ioi (0 : ℝ), 1 / Real.sqrt (Real.pi * s) * Real.exp (-(r * s)) =
      1 / Real.sqrt r := by
  have hcongr : ∀ s ∈ Set.Ioi (0 : ℝ),
      1 / Real.sqrt (Real.pi * s) * Real.exp (-(r * s)) =
        (Real.sqrt Real.pi)⁻¹ * (s ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(r * s))) := fun s hs ↦ by
    rw [inv_sqrt_pi_mul_eq_rpow hs, mul_assoc]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) hr,
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hr).ne']

/-- When `0 ≤ c₀`, `0 ≤ c₁`, `0 < lam`, and `c₀ + c₁ / √lam = 1`,
`invSqrtExpMeasure c₀ c₁ lam` is a probability measure. -/
theorem isProbabilityMeasure_invSqrtExpMeasure {c₀ c₁ lam : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hlam : 0 < lam) (hmass : c₀ + c₁ / Real.sqrt lam = 1) :
    IsProbabilityMeasure (invSqrtExpMeasure c₀ c₁ lam) := by
  rw [invSqrtExpMeasure_def]
  have hint : IntegrableOn
      (fun s : ℝ ↦ c₁ / Real.sqrt (Real.pi * s) * Real.exp (-(lam * s))) (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_invSqrtExpKernel hlam).const_mul c₁)
      (fun s _ ↦ by ring) measurableSet_Ioi
  refine isProbabilityMeasure_dirac_zero_add_withDensity hc₀ measurableSet_Ioi
    (fun s _ ↦ by positivity) hint ?_
  have heq : ∫ s in Set.Ioi (0 : ℝ), c₁ / Real.sqrt (Real.pi * s) * Real.exp (-(lam * s)) =
      c₁ * ∫ s in Set.Ioi (0 : ℝ), 1 / Real.sqrt (Real.pi * s) * Real.exp (-(lam * s)) := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  rw [heq, integral_invSqrtExpKernel hlam, mul_one_div, hmass]

/-- For `0 ≤ c₁`, `0 < lam`, and `0 ≤ t`, `s ↦ exp (-(t * s))` is integrable under
`invSqrtExpMeasure c₀ c₁ lam`. -/
theorem integrable_exp_neg_mul_invSqrtExpMeasure {c₀ c₁ lam t : ℝ}
    (hc₁ : 0 ≤ c₁) (hlam : 0 < lam) (ht : 0 ≤ t) :
    Integrable (fun s : ℝ ↦ Real.exp (-(t * s))) (invSqrtExpMeasure c₀ c₁ lam) := by
  rw [invSqrtExpMeasure_def]
  refine integrable_dirac_zero_add_withDensity measurableSet_Ioi
    (Measurable.aemeasurable (by fun_prop)) (fun s _ ↦ by positivity) ?_
  refine IntegrableOn.congr_fun
    ((integrableOn_invSqrtExpKernel (by linarith : 0 < t + lam)).const_mul c₁)
    (fun s _ ↦ ?_) measurableSet_Ioi
  have hexp : Real.exp (-((t + lam) * s)) = Real.exp (-(lam * s)) * Real.exp (-(t * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  ring

/-- For `0 ≤ c₀`, `0 ≤ c₁`, `0 < lam`, and `0 ≤ t`, the Laplace transform of
`invSqrtExpMeasure c₀ c₁ lam` at `t` is `c₀ + c₁ / √(t + lam)`. -/
theorem integral_exp_neg_mul_invSqrtExpMeasure {c₀ c₁ lam t : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hlam : 0 < lam) (ht : 0 ≤ t) :
    ∫ s, Real.exp (-(t * s)) ∂(invSqrtExpMeasure c₀ c₁ lam) =
      c₀ + c₁ / Real.sqrt (t + lam) := by
  have hint : IntegrableOn
      (fun s : ℝ ↦ c₁ / Real.sqrt (Real.pi * s) * Real.exp (-(lam * s)) * Real.exp (-(t * s)))
      (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun
      ((integrableOn_invSqrtExpKernel (by linarith : 0 < t + lam)).const_mul c₁)
      (fun s _ ↦ ?_) measurableSet_Ioi
    have hexp : Real.exp (-((t + lam) * s)) = Real.exp (-(lam * s)) * Real.exp (-(t * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    ring
  rw [invSqrtExpMeasure_def,
    integral_dirac_zero_add_withDensity hc₀ measurableSet_Ioi
      (Measurable.aemeasurable (by fun_prop)) (fun s _ ↦ by positivity) hint]
  have hcongr : ∀ s ∈ Set.Ioi (0 : ℝ),
      Real.exp (-(t * s)) * (c₁ / Real.sqrt (Real.pi * s) * Real.exp (-(lam * s))) =
        c₁ * (1 / Real.sqrt (Real.pi * s) * Real.exp (-((t + lam) * s))) := fun s _ ↦ by
    have hexp : Real.exp (-((t + lam) * s)) = Real.exp (-(lam * s)) * Real.exp (-(t * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const_mul,
    integral_invSqrtExpKernel (by linarith : 0 < t + lam), mul_zero, neg_zero, Real.exp_zero,
    mul_one, mul_one_div]

/-! #### 3d. Complementary error function Laplace integral and mixture -/

private lemma hasDerivAt_exp_neg_mul (a s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-(a * x))) (-a * Real.exp (-(a * s))) s := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -a * x) (-a) s := by
    simpa using (hasDerivAt_id s).const_mul (-a)
  simpa only [neg_mul, mul_comm (Real.exp _)] using hlin.exp

private lemma hasDerivAt_erfc_sqrt_mul {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    HasDerivAt (fun x : ℝ ↦ TauCeti.Real.erfc (Real.sqrt (a * x)))
      (-Real.sqrt a / (Real.sqrt Real.pi * Real.sqrt s) * Real.exp (-(a * s))) s := by
  have has : 0 < a * s := mul_pos ha hs
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (a * x))
      (a / (2 * Real.sqrt (a * s))) s :=
    ((hasDerivAt_id s).const_mul a |>.congr_deriv (mul_one a)).sqrt has.ne'
  have herfc := (TauCeti.Real.hasDerivAt_erfc (Real.sqrt (a * s))).comp s hsqrt
  refine herfc.congr_deriv ?_
  rw [Real.sq_sqrt has.le, Real.sqrt_mul ha.le]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hss : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hsqa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  field_simp [hpi, hsa, hss]
  nlinarith [hsqa]

private lemma tendsto_erfc_sqrt_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ ↦ TauCeti.Real.erfc (Real.sqrt (a * s))) atTop (𝓝 0) :=
  TauCeti.Real.tendsto_erfc_atTop.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop ha))

private lemma tendsto_pow_one_mul_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ ↦ s * Real.exp (-(a * s))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop ha)
  have hscaled := h.const_mul a⁻¹
  rw [mul_zero] at hscaled
  refine hscaled.congr fun s ↦ ?_
  simp only [Function.comp_apply, id_eq, pow_one, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

private def erfcLaplacePrimPos (t lam s : ℝ) : ℝ :=
  -(1 / t) * Real.exp (-(t * s)) * TauCeti.Real.erfc (Real.sqrt (lam * s)) +
    Real.sqrt lam / (t * Real.sqrt (t + lam)) * TauCeti.Real.erfc (Real.sqrt ((t + lam) * s))

private lemma hasDerivAt_erfcLaplacePrimPos {t lam s : ℝ}
    (ht : 0 < t) (hlam : 0 < lam) (hs : 0 < s) :
    HasDerivAt (erfcLaplacePrimPos t lam)
      (Real.exp (-(t * s)) * TauCeti.Real.erfc (Real.sqrt (lam * s))) s := by
  have htl : 0 < t + lam := add_pos ht hlam
  have h1 := ((hasDerivAt_exp_neg_mul t s).mul (hasDerivAt_erfc_sqrt_mul hlam hs)).const_mul
    (-(1 / t))
  have h2 := (hasDerivAt_erfc_sqrt_mul htl hs).const_mul
    (Real.sqrt lam / (t * Real.sqrt (t + lam)))
  refine ((h1.add h2).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by
      dsimp only [erfcLaplacePrimPos, Pi.add_apply, Pi.mul_apply]; ring)).congr_deriv ?_
  have hexp_add : Real.exp (-(t * s)) * Real.exp (-(lam * s)) = Real.exp (-((t + lam) * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have ht_ne : t ≠ 0 := ht.ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hss : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hstl : Real.sqrt (t + lam) ≠ 0 := (Real.sqrt_pos.mpr htl).ne'
  calc -(1 / t) * (-t * Real.exp (-(t * s)) * TauCeti.Real.erfc (Real.sqrt (lam * s)) +
        Real.exp (-(t * s)) * (-Real.sqrt lam / (Real.sqrt Real.pi * Real.sqrt s) *
          Real.exp (-(lam * s)))) +
      Real.sqrt lam / (t * Real.sqrt (t + lam)) *
        (-Real.sqrt (t + lam) / (Real.sqrt Real.pi * Real.sqrt s) *
          Real.exp (-((t + lam) * s)))
      = Real.exp (-(t * s)) * TauCeti.Real.erfc (Real.sqrt (lam * s)) +
        Real.sqrt lam / (t * Real.sqrt Real.pi * Real.sqrt s) *
          (Real.exp (-(t * s)) * Real.exp (-(lam * s))) -
        Real.sqrt lam / (t * Real.sqrt Real.pi * Real.sqrt s) *
          Real.exp (-((t + lam) * s)) := by
        field_simp [ht_ne, hpi, hss, hstl]
        ring
    _ = Real.exp (-(t * s)) * TauCeti.Real.erfc (Real.sqrt (lam * s)) := by
        rw [hexp_add]
        ring

private lemma tendsto_erfcLaplacePrimPos_atTop {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam) :
    Tendsto (erfcLaplacePrimPos t lam) atTop (𝓝 0) := by
  have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-(t * s))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ht))
  have h1 : Tendsto (fun s : ℝ ↦ -(1 / t) * Real.exp (-(t * s)) *
      TauCeti.Real.erfc (Real.sqrt (lam * s))) atTop (𝓝 0) := by
    have hp := (hexp.const_mul (-(1 / t))).mul (tendsto_erfc_sqrt_mul_atTop hlam)
    rw [mul_zero] at hp
    exact hp
  have h2 : Tendsto (fun s : ℝ ↦ Real.sqrt lam / (t * Real.sqrt (t + lam)) *
      TauCeti.Real.erfc (Real.sqrt ((t + lam) * s))) atTop (𝓝 0) := by
    simpa using (tendsto_erfc_sqrt_mul_atTop (add_pos ht hlam)).const_mul _
  have hsum := h1.add h2
  rw [add_zero] at hsum
  exact hsum.congr fun x ↦ rfl

private def erfcLaplacePrimZero (lam s : ℝ) : ℝ :=
  (s - 1 / (2 * lam)) * TauCeti.Real.erfc (Real.sqrt (lam * s)) -
    Real.sqrt s / Real.sqrt (Real.pi * lam) * Real.exp (-(lam * s))

private lemma hasDerivAt_erfcLaplacePrimZero {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    HasDerivAt (erfcLaplacePrimZero lam) (TauCeti.Real.erfc (Real.sqrt (lam * s))) s := by
  have hlin : HasDerivAt (fun x : ℝ ↦ x - 1 / (2 * lam)) 1 s :=
    (hasDerivAt_id s).sub_const _
  have h1 := hlin.mul (hasDerivAt_erfc_sqrt_mul hlam hs)
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt x / Real.sqrt (Real.pi * lam))
      (1 / (2 * Real.sqrt s) / Real.sqrt (Real.pi * lam)) s :=
    (Real.hasDerivAt_sqrt hs.ne').div_const _
  have h2 := hsqrt.mul (hasDerivAt_exp_neg_mul lam s)
  refine ((h1.sub h2).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ rfl)).congr_deriv ?_
  rw [Real.sqrt_mul Real.pi_pos.le]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hslam : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hss : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  field_simp [hpi, hslam, hss, hlam.ne']
  ring_nf
  rw [Real.sq_sqrt hlam.le, Real.sq_sqrt hs.le]
  ring

private lemma tendsto_erfcLaplacePrimZero_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (erfcLaplacePrimZero lam) atTop (𝓝 0) := by
  have hdecay := tendsto_pow_one_mul_exp_neg_mul_atTop hlam
  have h1 : Tendsto (fun s : ℝ ↦ (s - 1 / (2 * lam)) *
      TauCeti.Real.erfc (Real.sqrt (lam * s))) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun s : ℝ ↦ (1 / Real.sqrt (Real.pi * lam)) *
        (s * Real.exp (-(lam * s)))) atTop (𝓝 0) := by
      simpa using hdecay.const_mul (1 / Real.sqrt (Real.pi * lam))
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (max 1 (1 / (2 * lam)))] with s hs
    have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs
    have hs_pos : 0 < s := zero_lt_one.trans_le hs1
    have hsl : 1 / (2 * lam) ≤ s := le_trans (le_max_right _ _) hs
    have hx : 0 < Real.sqrt (lam * s) := Real.sqrt_pos.mpr (mul_pos hlam hs_pos)
    have hub := TauCeti.Real.erfc_lt_erfcAsympSum_odd 0 hx
    rw [show 2 * 0 + 1 = 1 by rfl, TauCeti.Real.erfcAsympSum_def] at hub
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, TauCeti.Real.erfcAsympCoeff_zero,
      mul_zero, div_one, mul_one, Real.sq_sqrt (mul_pos hlam hs_pos).le] at hub
    have herfc_pos : 0 ≤ TauCeti.Real.erfc (Real.sqrt (lam * s)) := (TauCeti.Real.erfc_pos _).le
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hsl) herfc_pos)]
    have hsub_le : s - 1 / (2 * lam) ≤ s := by linarith [div_pos one_pos (mul_pos two_pos hlam)]
    have hsqrt_le : Real.sqrt s ≤ s := by
      nlinarith [Real.mul_self_sqrt hs_pos.le, Real.sqrt_nonneg s]
    calc (s - 1 / (2 * lam)) * TauCeti.Real.erfc (Real.sqrt (lam * s))
        ≤ s * (Real.exp (-(lam * s)) / (Real.sqrt Real.pi * Real.sqrt (lam * s))) :=
          mul_le_mul hsub_le hub.le herfc_pos hs_pos.le
      _ = 1 / Real.sqrt (Real.pi * lam) * (Real.sqrt s * Real.exp (-(lam * s))) := by
          rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul hlam.le]
          have hss : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
          have hsqs : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs_pos.le
          field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr hlam).ne', hss]
          nlinarith [hsqs, Real.exp_pos (-(lam * s))]
      _ ≤ 1 / Real.sqrt (Real.pi * lam) * (s * Real.exp (-(lam * s))) := by
          gcongr
  have h2 : Tendsto (fun s : ℝ ↦ Real.sqrt s / Real.sqrt (Real.pi * lam) *
      Real.exp (-(lam * s))) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun s : ℝ ↦ (1 / Real.sqrt (Real.pi * lam)) *
        (s * Real.exp (-(lam * s)))) atTop (𝓝 0) := by
      simpa using hdecay.const_mul (1 / Real.sqrt (Real.pi * lam))
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs1
    have hs_pos : 0 < s := zero_lt_one.trans_le hs1
    have hsqrt_le : Real.sqrt s ≤ s := by
      nlinarith [Real.mul_self_sqrt hs_pos.le, Real.sqrt_nonneg s]
    rw [Real.norm_of_nonneg (by positivity)]
    calc Real.sqrt s / Real.sqrt (Real.pi * lam) * Real.exp (-(lam * s))
        = 1 / Real.sqrt (Real.pi * lam) * (Real.sqrt s * Real.exp (-(lam * s))) := by ring
      _ ≤ 1 / Real.sqrt (Real.pi * lam) * (s * Real.exp (-(lam * s))) := by gcongr
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  exact hsub.congr fun x ↦ rfl

/-- For `0 < lam` and `0 ≤ t`, `s ↦ exp (-(t * s)) * erfc (√(lam * s))` is integrable on
`(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_erfc_sqrt_Ioi {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-(t * s)) * TauCeti.Real.erfc (Real.sqrt (lam * s)))
      (Set.Ioi 0) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hcont : ContinuousWithinAt (erfcLaplacePrimZero lam) (Set.Ici 0) 0 :=
      (Continuous.continuousWithinAt (by unfold erfcLaplacePrimZero; fun_prop))
    have hint := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont
      (fun s hs ↦ hasDerivAt_erfcLaplacePrimZero hlam hs)
      (fun s _ ↦ (TauCeti.Real.erfc_pos _).le)
      (tendsto_erfcLaplacePrimZero_atTop hlam)
    exact hint.congr_fun (fun s _ ↦ by simp) measurableSet_Ioi
  · have hcont : ContinuousWithinAt (erfcLaplacePrimPos t lam) (Set.Ici 0) 0 :=
      (Continuous.continuousWithinAt (by unfold erfcLaplacePrimPos; fun_prop))
    exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont
      (fun s hs ↦ hasDerivAt_erfcLaplacePrimPos ht_pos hlam hs)
      (fun s _ ↦ mul_nonneg (Real.exp_pos _).le (TauCeti.Real.erfc_pos _).le)
      (tendsto_erfcLaplacePrimPos_atTop ht_pos hlam)

/-- For `0 < lam` and `0 ≤ t`, the Laplace transform of `s ↦ erfc (√(lam * s))` on `(0, ∞)` is
`1 / (√(t + lam) * (√(t + lam) + √lam))`. -/
theorem integral_exp_neg_mul_erfc_sqrt_Ioi {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(t * s)) * TauCeti.Real.erfc (Real.sqrt (lam * s)) =
      1 / (Real.sqrt (t + lam) * (Real.sqrt (t + lam) + Real.sqrt lam)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hcont : ContinuousWithinAt (erfcLaplacePrimZero lam) (Set.Ici 0) 0 :=
      (Continuous.continuousWithinAt (by unfold erfcLaplacePrimZero; fun_prop))
    have heq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont
      (fun s hs ↦ hasDerivAt_erfcLaplacePrimZero hlam hs)
      (fun s _ ↦ (TauCeti.Real.erfc_pos _).le)
      (tendsto_erfcLaplacePrimZero_atTop hlam)
    have hcongr : ∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-(0 * s)) * TauCeti.Real.erfc (Real.sqrt (lam * s)) =
          ∫ s in Set.Ioi (0 : ℝ), TauCeti.Real.erfc (Real.sqrt (lam * s)) :=
      setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp
    rw [hcongr, heq]
    simp only [erfcLaplacePrimZero, mul_zero, Real.sqrt_zero, TauCeti.Real.erfc_zero, zero_div,
      zero_sub, neg_zero, Real.exp_zero, mul_one, sub_zero, neg_neg, zero_add]
    have hsqlam : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
    have hslam : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    field_simp [hlam.ne', hslam]
    nlinarith [hsqlam]
  · have hcont : ContinuousWithinAt (erfcLaplacePrimPos t lam) (Set.Ici 0) 0 :=
      (Continuous.continuousWithinAt (by unfold erfcLaplacePrimPos; fun_prop))
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont
      (fun s hs ↦ hasDerivAt_erfcLaplacePrimPos ht_pos hlam hs)
      (fun s _ ↦ mul_nonneg (Real.exp_pos _).le (TauCeti.Real.erfc_pos _).le)
      (tendsto_erfcLaplacePrimPos_atTop ht_pos hlam)]
    simp only [erfcLaplacePrimPos, mul_zero, neg_zero, Real.exp_zero, Real.sqrt_zero,
      TauCeti.Real.erfc_zero, mul_one]
    have htl : 0 < t + lam := add_pos ht_pos hlam
    have hstl : Real.sqrt (t + lam) ≠ 0 := (Real.sqrt_pos.mpr htl).ne'
    have hsum : Real.sqrt (t + lam) + Real.sqrt lam ≠ 0 := by positivity
    field_simp [ht_pos.ne', hstl, hsum]
    nlinarith [Real.mul_self_sqrt htl.le, Real.mul_self_sqrt hlam.le]

/-- Mixture measure
`c₀ δ₀ + (c₁ √(lam / (π s)) e^{-lam s} + c₂ erfc(√(lam s))) 1_{(0, ∞)}(s) ds` on `ℝ`. -/
noncomputable def invSqrtErfcMeasure (c₀ c₁ c₂ lam : ℝ) : Measure ℝ :=
  ENNReal.ofReal c₀ • Measure.dirac 0 +
    (volume.restrict (Set.Ioi 0)).withDensity
      (fun s ↦ ENNReal.ofReal
        (c₁ * Real.sqrt (lam / (Real.pi * s)) * Real.exp (-(lam * s)) +
          c₂ * TauCeti.Real.erfc (Real.sqrt (lam * s))))

/-- Defining formula for `invSqrtErfcMeasure`. -/
theorem invSqrtErfcMeasure_def (c₀ c₁ c₂ lam : ℝ) :
    invSqrtErfcMeasure c₀ c₁ c₂ lam =
      ENNReal.ofReal c₀ • Measure.dirac 0 +
        (volume.restrict (Set.Ioi 0)).withDensity
          (fun s ↦ ENNReal.ofReal
            (c₁ * Real.sqrt (lam / (Real.pi * s)) * Real.exp (-(lam * s)) +
              c₂ * TauCeti.Real.erfc (Real.sqrt (lam * s)))) :=
  (rfl)

/-- `invSqrtErfcMeasure c₀ c₁ c₂ lam` assigns zero mass to `(-∞, 0)`. -/
@[simp]
theorem invSqrtErfcMeasure_Iio_zero (c₀ c₁ c₂ lam : ℝ) :
    invSqrtErfcMeasure c₀ c₁ c₂ lam (Set.Iio 0) = 0 := by
  rw [invSqrtErfcMeasure_def]
  exact dirac_zero_add_withDensity_Iio_zero
    (Set.disjoint_left.mpr fun _ hx hxs ↦ hx.out.not_gt hxs.out) _

private lemma integrableOn_invSqrtErfcKernel {c₁ c₂ lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦
      (c₁ * Real.sqrt (lam / (Real.pi * s)) * Real.exp (-(lam * s)) +
        c₂ * TauCeti.Real.erfc (Real.sqrt (lam * s))) * Real.exp (-(t * s))) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun s : ℝ ↦
      c₁ * Real.sqrt lam *
        (1 / Real.sqrt (Real.pi * s) * Real.exp (-((t + lam) * s)))) (Set.Ioi 0) :=
    (integrableOn_invSqrtExpKernel (by linarith : 0 < t + lam)).const_mul _
  have h2 : IntegrableOn (fun s : ℝ ↦
      c₂ * (Real.exp (-(t * s)) * TauCeti.Real.erfc (Real.sqrt (lam * s)))) (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_erfc_sqrt_Ioi hlam ht).const_mul _
  refine (h1.add h2).congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  dsimp only [Pi.add_apply]
  rw [Real.sqrt_div hlam.le]
  have hexp : Real.exp (-((t + lam) * s)) = Real.exp (-(lam * s)) * Real.exp (-(t * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  ring

private lemma integral_invSqrtErfcKernel {c₁ c₂ lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(t * s)) *
      (c₁ * Real.sqrt (lam / (Real.pi * s)) * Real.exp (-(lam * s)) +
        c₂ * TauCeti.Real.erfc (Real.sqrt (lam * s))) =
      c₁ / Real.sqrt (t / lam + 1) +
        c₂ / (lam * Real.sqrt (t / lam + 1) * (1 + Real.sqrt (t / lam + 1))) := by
  have htl : 0 < t + lam := by linarith
  have hratio : 0 < t / lam + 1 := by positivity
  have h1 : IntegrableOn (fun s : ℝ ↦
      c₁ * Real.sqrt lam *
        (1 / Real.sqrt (Real.pi * s) * Real.exp (-((t + lam) * s)))) (Set.Ioi 0) :=
    (integrableOn_invSqrtExpKernel htl).const_mul _
  have h2 : IntegrableOn (fun s : ℝ ↦
      c₂ * (Real.exp (-(t * s)) * TauCeti.Real.erfc (Real.sqrt (lam * s)))) (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_erfc_sqrt_Ioi hlam ht).const_mul _
  have hcongr : ∀ s ∈ Set.Ioi (0 : ℝ),
      Real.exp (-(t * s)) *
        (c₁ * Real.sqrt (lam / (Real.pi * s)) * Real.exp (-(lam * s)) +
          c₂ * TauCeti.Real.erfc (Real.sqrt (lam * s))) =
      c₁ * Real.sqrt lam * (1 / Real.sqrt (Real.pi * s) * Real.exp (-((t + lam) * s))) +
        c₂ * (Real.exp (-(t * s)) * TauCeti.Real.erfc (Real.sqrt (lam * s))) := fun s _ ↦ by
    rw [Real.sqrt_div hlam.le]
    have hexp : Real.exp (-((t + lam) * s)) = Real.exp (-(lam * s)) * Real.exp (-(t * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    ring
  have hsqrt_tl : Real.sqrt (t + lam) = Real.sqrt lam * Real.sqrt (t / lam + 1) := by
    have hsplit : t + lam = lam * (t / lam + 1) := by field_simp [hlam.ne']
    rw [hsplit, Real.sqrt_mul hlam.le]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_add h1 h2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_invSqrtExpKernel htl, integral_exp_neg_mul_erfc_sqrt_Ioi hlam ht, hsqrt_tl]
  have hslam : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hsrat : Real.sqrt (t / lam + 1) ≠ 0 := (Real.sqrt_pos.mpr hratio).ne'
  have h1rat : 1 + Real.sqrt (t / lam + 1) ≠ 0 := by positivity
  have hsum : Real.sqrt lam * Real.sqrt (t / lam + 1) + Real.sqrt lam ≠ 0 := by positivity
  congr 1
  · field_simp [hslam, hsrat]
  · field_simp [hlam.ne', hslam, hsrat, h1rat, hsum]
    rw [Real.sq_sqrt hlam.le]
    ring

/-- When `0 ≤ c₀`, `0 < lam`, the density is nonnegative on `(0, ∞)`, and
`c₀ + c₁ + c₂ / (2 * lam) = 1`, `invSqrtErfcMeasure c₀ c₁ c₂ lam` is a probability measure. -/
theorem isProbabilityMeasure_invSqrtErfcMeasure {c₀ c₁ c₂ lam : ℝ}
    (hc₀ : 0 ≤ c₀) (hlam : 0 < lam)
    (hpos : ∀ s > 0, 0 ≤ c₁ * Real.sqrt (lam / (Real.pi * s)) * Real.exp (-(lam * s)) +
      c₂ * TauCeti.Real.erfc (Real.sqrt (lam * s)))
    (hmass : c₀ + c₁ + c₂ / (2 * lam) = 1) :
    IsProbabilityMeasure (invSqrtErfcMeasure c₀ c₁ c₂ lam) := by
  rw [invSqrtErfcMeasure_def]
  have hint0 := integrableOn_invSqrtErfcKernel (c₁ := c₁) (c₂ := c₂) hlam le_rfl
  have hint : IntegrableOn (fun s : ℝ ↦
      c₁ * Real.sqrt (lam / (Real.pi * s)) * Real.exp (-(lam * s)) +
        c₂ * TauCeti.Real.erfc (Real.sqrt (lam * s))) (Set.Ioi 0) :=
    hint0.congr_fun (fun s _ ↦ by simp) measurableSet_Ioi
  refine isProbabilityMeasure_dirac_zero_add_withDensity hc₀ measurableSet_Ioi hpos hint ?_
  have heq := integral_invSqrtErfcKernel (c₁ := c₁) (c₂ := c₂) hlam le_rfl
  have hcongr : ∫ s in Set.Ioi (0 : ℝ),
      c₁ * Real.sqrt (lam / (Real.pi * s)) * Real.exp (-(lam * s)) +
        c₂ * TauCeti.Real.erfc (Real.sqrt (lam * s)) =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(0 * s)) *
        (c₁ * Real.sqrt (lam / (Real.pi * s)) * Real.exp (-(lam * s)) +
          c₂ * TauCeti.Real.erfc (Real.sqrt (lam * s))) :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp
  rw [hcongr, heq, zero_div, zero_add, Real.sqrt_one, div_one]
  field_simp [hlam.ne'] at hmass ⊢
  linarith

/-- For `0 < lam`, nonnegative density on `(0, ∞)`, and `0 ≤ t`, `s ↦ exp (-(t * s))` is
integrable under `invSqrtErfcMeasure c₀ c₁ c₂ lam`. -/
theorem integrable_exp_neg_mul_invSqrtErfcMeasure {c₀ c₁ c₂ lam t : ℝ}
    (hlam : 0 < lam)
    (hpos : ∀ s > 0, 0 ≤ c₁ * Real.sqrt (lam / (Real.pi * s)) * Real.exp (-(lam * s)) +
      c₂ * TauCeti.Real.erfc (Real.sqrt (lam * s)))
    (ht : 0 ≤ t) :
    Integrable (fun s : ℝ ↦ Real.exp (-(t * s))) (invSqrtErfcMeasure c₀ c₁ c₂ lam) := by
  rw [invSqrtErfcMeasure_def]
  exact integrable_dirac_zero_add_withDensity measurableSet_Ioi
    (Measurable.aemeasurable (by fun_prop)) hpos (integrableOn_invSqrtErfcKernel hlam ht)

/-- For `0 ≤ c₀`, `0 < lam`, nonnegative density on `(0, ∞)`, and `0 ≤ t`, the Laplace transform
of `invSqrtErfcMeasure c₀ c₁ c₂ lam` at `t` is
`c₀ + c₁ / √(t / lam + 1) + c₂ / (lam * √(t / lam + 1) * (1 + √(t / lam + 1)))`. -/
theorem integral_exp_neg_mul_invSqrtErfcMeasure {c₀ c₁ c₂ lam t : ℝ}
    (hc₀ : 0 ≤ c₀) (hlam : 0 < lam)
    (hpos : ∀ s > 0, 0 ≤ c₁ * Real.sqrt (lam / (Real.pi * s)) * Real.exp (-(lam * s)) +
      c₂ * TauCeti.Real.erfc (Real.sqrt (lam * s)))
    (ht : 0 ≤ t) :
    ∫ s, Real.exp (-(t * s)) ∂(invSqrtErfcMeasure c₀ c₁ c₂ lam) =
      c₀ + c₁ / Real.sqrt (t / lam + 1) +
        c₂ / (lam * Real.sqrt (t / lam + 1) * (1 + Real.sqrt (t / lam + 1))) := by
  rw [invSqrtErfcMeasure_def,
    integral_dirac_zero_add_withDensity hc₀ measurableSet_Ioi
      (Measurable.aemeasurable (by fun_prop)) hpos (integrableOn_invSqrtErfcKernel hlam ht),
    integral_invSqrtErfcKernel hlam ht, mul_zero, neg_zero, Real.exp_zero, mul_one, add_assoc]

end Papers.arxiv_2209_08872
