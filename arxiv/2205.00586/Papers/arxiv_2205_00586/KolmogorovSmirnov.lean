module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Nzokem, V. T. Montshiwa, "Fitting
   Generalized Tempered Stable distribution: Fractional Fourier Transform (FRFT) Approach",
   arXiv:2205.00586 (v2), https://arxiv.org/abs/2205.00586. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00586.CharacteristicFunction
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import PaperLib.Probability.Moments.FourierTailMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density

/-!
# Generalized Tempered Stable Cumulative Distribution, Gil-Pelaez Inversion, and KS Analysis

Formalization under standard Lean axioms of the Generalized Tempered Stable (GTS) cumulative
distribution function, density integral representation, differentiability, Fourier transform of the
shifted cumulative distribution function, Gil-Pelaez Fourier inversion formula, and two-sided
Kolmogorov--Smirnov goodness-of-fit statistic with grid/order-statistic approximation bounds and
exact sample-resolving grid evaluation from Section 5 of A. H. Nzokem and V. T. Montshiwa,
*Fitting Generalized Tempered Stable distribution: Fractional Fourier Transform (FRFT) Approach*
(`arXiv:2205.00586v2`).

## Main declarations

- **GTS cumulative distribution function**: `gtsCdf`, `gtsCdf_def`, `GTSParams.cdf`,
  `GTSParams.cdf_def`, `GTSParams.cdf_eq_gtsCdf`, `gtsCdf_nonneg`, `gtsCdf_le_one`,
  `monotone_gtsCdf`, `tendsto_gtsCdf_atBot`, `tendsto_gtsCdf_atTop`, `gtsCdf_eq_integral_density`,
  `GTSParams.cdf_eq_integral_density`, `noAtoms_gtsMeasure`, `GTSParams.noAtoms`,
  `continuous_gtsCdf`, `GTSParams.continuous_cdf`, `hasDerivAt_gtsCdf`, `GTSParams.hasDerivAt_cdf`.
- **First-moment integrability, CDF Fourier transform, and Gil-Pelaez inversion**:
  `integrable_id_gtsMeasure`, `GTSParams.integrable_id_measure`, `integrable_cdf_sub_indicator`,
  `fourier_cdf_sub_indicator_eq`, `fourier_gtsCdf_sub_indicator_eq`, `gilPelaezIntegrand`,
  `gilPelaezIntegrand_def`, `gilPelaezIntegrand_zero`, `gilPelaezIntegrand_neg`,
  `gilPelaezIntegrand_eq_integral_sinc`, `tendsto_gilPelaez_cdf`,
  `cdf_eq_pi_inv_mul_integral_Ioi_of_integrableOn`, `gtsCdf_eq_gilPelaez`,
  `GTSParams.cdf_eq_gilPelaez`, `integrableOn_Ioi_gilPelaezIntegrand_gtsMeasure`,
  `gtsCdf_eq_pi_inv_mul_integral_Ioi`, `GTSParams.cdf_eq_pi_inv_mul_integral_Ioi`.
- **Two-sided Kolmogorov--Smirnov statistic and grid approximation**: `ksStatistic`,
  `ksStatistic_def`, `gtsKsStatistic`, `gtsKsStatistic_def`, `GTSParams.ksStatistic`,
  `GTSParams.ksStatistic_def`, `ksStatistic_cdf_eq_kolmogorovSmirnovDist`,
  `gtsKsStatistic_eq_kolmogorovSmirnovDist`, `ksStatistic_nonneg`, `ksStatistic_le_one`,
  `gtsKsStatistic_nonneg`, `gtsKsStatistic_le_one`, `ksStatistic_eq_sSup_rat`,
  `gtsKsStatistic_eq_sSup_rat`, `ksGridApprox`, `ksGridApprox_def`, `ksGridMesh`, `ksGridMesh_def`,
  `ksGridApprox_nonneg`, `ksGridMesh_nonneg`, `abs_ksStatistic_sub_ksGridApprox_le`,
  `gtsKsStatistic_sub_ksGridApprox_le`, `ksStatistic_eq_ksGridApprox`,
  `gtsKsStatistic_eq_ksGridApprox`, `GTSParams.ksStatistic_eq_ksGridApprox`.
- **Joint intended-domain non-vacuity witnesses**: `witness_gts_full_pipeline`.

## Source correspondence

- `arXiv:2205.00586v2`, Section 5:
  - Eq. 5.1: `gtsCdf`, `GTSParams.cdf`.
  - Eq. 5.2: `gtsCdf_eq_integral_density`, `GTSParams.cdf_eq_integral_density`,
    `noAtoms_gtsMeasure`, `continuous_gtsCdf`, `hasDerivAt_gtsCdf`.
  - Eq. 5.3: `integrable_id_gtsMeasure`, `integrable_cdf_sub_indicator`,
    `fourier_cdf_sub_indicator_eq`, `fourier_gtsCdf_sub_indicator_eq`.
  - Eq. 5.4: `gilPelaezIntegrand`, `gilPelaezIntegrand_neg`,
    `gilPelaezIntegrand_eq_integral_sinc`, `tendsto_gilPelaez_cdf`,
    `cdf_eq_pi_inv_mul_integral_Ioi_of_integrableOn`, `gtsCdf_eq_gilPelaez`,
    `gtsCdf_eq_pi_inv_mul_integral_Ioi`.
  - Eq. 5.5: `ksStatistic`, `gtsKsStatistic`, `GTSParams.ksStatistic`,
    `ksStatistic_cdf_eq_kolmogorovSmirnovDist`, `gtsKsStatistic_eq_kolmogorovSmirnovDist`,
    `gtsKsStatistic_eq_sSup_rat`.
  - Eq. 5.6: `ksGridApprox`, `ksGridMesh`,
    `abs_ksStatistic_sub_ksGridApprox_le`, `gtsKsStatistic_sub_ksGridApprox_le`,
    `ksStatistic_eq_ksGridApprox`, `gtsKsStatistic_eq_ksGridApprox`,
    `GTSParams.ksStatistic_eq_ksGridApprox`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2205_00586

/-! ### GTS Cumulative Distribution Function and Regularity -/

section GTSCdf

/-- Cumulative distribution function $F(x) = \mathbb{P}(Y \le x)$ of the Generalized Tempered
Stable distribution `gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg`. -/
def gtsCdf (μ βPos βNeg αPos αNeg lamPos lamNeg x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) x

/-- Definitional unfolding of `gtsCdf`. -/
theorem gtsCdf_def (μ βPos βNeg αPos αNeg lamPos lamNeg x : ℝ) :
    gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg x =
      ProbabilityTheory.cdf (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) x := by rfl

/-- Cumulative distribution function associated with a parameter vector `p : GTSParams`. -/
def GTSParams.cdf (p : GTSParams) (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf p.measure x

/-- Definitional unfolding of `GTSParams.cdf`. -/
theorem GTSParams.cdf_def (p : GTSParams) (x : ℝ) :
    p.cdf x = ProbabilityTheory.cdf p.measure x := by rfl

/-- Identification of `GTSParams.cdf` with `gtsCdf`. -/
theorem GTSParams.cdf_eq_gtsCdf (p : GTSParams) (x : ℝ) :
    p.cdf x = gtsCdf p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg x := by
  rw [p.cdf_def, gtsCdf_def, p.measure_def]

/-- Nonnegativity of `gtsCdf`. -/
theorem gtsCdf_nonneg (μ βPos βNeg αPos αNeg lamPos lamNeg x : ℝ) :
    0 ≤ gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg x :=
  cdf_nonneg _ x

/-- Upper bound `gtsCdf ≤ 1`. -/
theorem gtsCdf_le_one (μ βPos βNeg αPos αNeg lamPos lamNeg x : ℝ) :
    gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg x ≤ 1 :=
  cdf_le_one _ x

/-- Monotonicity of `gtsCdf` on `ℝ`. -/
theorem monotone_gtsCdf (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) :
    Monotone (gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg) :=
  monotone_cdf _

/-- Lower tail limit `lim_{x → -∞} gtsCdf ... x = 0` in the finite-variation regime. -/
theorem tendsto_gtsCdf_atBot (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    Tendsto (gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg) atBot (𝓝 0) := by
  have : IsProbabilityMeasure (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  exact tendsto_cdf_atBot _

/-- Upper tail limit `lim_{x → +∞} gtsCdf ... x = 1` in the finite-variation regime. -/
theorem tendsto_gtsCdf_atTop (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    Tendsto (gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg) atTop (𝓝 1) := by
  have : IsProbabilityMeasure (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  exact tendsto_cdf_atTop _

private lemma integrable_gtsDensity (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg)) :
    Integrable (gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg) volume := by
  have : IsProbabilityMeasure (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  obtain ⟨_, hwith, hcont, _, hbound⟩ :=
    hasPDF_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact
  exact TauCeti.Probability.integrable_of_eq_withDensity hwith hcont.aemeasurable
    (ae_of_all _ fun t ↦ (hbound t).1)

/-- **Density integral representation of the GTS CDF**: whenever `(0 < β₊ ∧ 0 < α₊) ∨
(0 < β₋ ∧ 0 < α₋)` in the finite-variation regime, `gtsCdf` equals the Lebesgue integral of
`gtsDensity` over `(-∞, x]`. -/
theorem gtsCdf_eq_integral_density (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg)) (x : ℝ) :
    gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg x =
      ∫ t in Set.Iic x, gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg t := by
  have : IsProbabilityMeasure (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  obtain ⟨_, hwith, _, _, hbound⟩ :=
    hasPDF_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact
  have hint := integrable_gtsDensity μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact
  rw [gtsCdf_def, cdf_eq_real, hwith]
  exact TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ fun t ↦ (hbound t).1) measurableSet_Iic hint.integrableOn.aemeasurable

/-- Density integral representation of `p.cdf` for any `p : GTSParams` with at least one
infinite-activity side. -/
theorem GTSParams.cdf_eq_integral_density (p : GTSParams)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg)) (x : ℝ) :
    p.cdf x = ∫ t in Set.Iic x, p.density t := by
  rw [p.cdf_eq_gtsCdf, GTSParams.density_def]
  exact gtsCdf_eq_integral_density p.μ p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
    p.lamPos_pos p.lamNeg_pos hact x

/-- **Atomlessness of the GTS probability law**: whenever `(0 < β₊ ∧ 0 < α₊) ∨
(0 < β₋ ∧ 0 < α₋)` in the finite-variation regime, `gtsMeasure` assigns zero mass to every
singleton `{x}`. -/
theorem noAtoms_gtsMeasure (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg)) :
    NullSingletonClass (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) := by
  obtain ⟨_, hwith, _, _⟩ := hasPDF_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact
  refine ⟨fun x ↦ ?_⟩
  rw [hwith, withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero _ _ Real.volume_singleton

/-- Atomlessness of `p.measure` for any `p : GTSParams` with at least one infinite-activity
side. -/
theorem GTSParams.noAtoms (p : GTSParams)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg)) :
    NullSingletonClass p.measure := by
  rw [GTSParams.measure_def]
  exact noAtoms_gtsMeasure p.μ p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
    p.lamPos_pos p.lamNeg_pos hact

/-- **Global continuity of the GTS CDF**: whenever `(0 < β₊ ∧ 0 < α₊) ∨ (0 < β₋ ∧ 0 < α₋)`
in the finite-variation regime, `gtsCdf` is continuous everywhere on `ℝ`. -/
theorem continuous_gtsCdf (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg)) :
    Continuous (gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg) :=
  @Measure.continuous_cdf_of_noAtoms _
    (isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg)
    (noAtoms_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact)

/-- Global continuity of `p.cdf` for any `p : GTSParams` with at least one infinite-activity
side. -/
theorem GTSParams.continuous_cdf (p : GTSParams)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg)) : Continuous p.cdf := by
  have heq : p.cdf = gtsCdf p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg :=
    funext p.cdf_eq_gtsCdf
  rw [heq]
  exact continuous_gtsCdf p.μ p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
    p.lamPos_pos p.lamNeg_pos hact

/-- **Differentiability of the GTS CDF**: whenever `(0 < β₊ ∧ 0 < α₊) ∨ (0 < β₋ ∧ 0 < α₋)` in
the finite-variation regime, `gtsCdf` is differentiable at every `x : ℝ` with derivative
`gtsDensity ... x`. -/
theorem hasDerivAt_gtsCdf (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg)) (x : ℝ) :
    HasDerivAt (gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg)
      (gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg x) x := by
  obtain ⟨_, _, hcont, _⟩ := hasPDF_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact
  let f := gtsDensity μ βPos βNeg αPos αNeg lamPos lamNeg
  have hint := integrable_gtsDensity μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact
  have hfun : gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg = fun y : ℝ ↦ ∫ t in Set.Iic y, f t :=
    funext (gtsCdf_eq_integral_density μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact)
  have hsplit : ∀ y : ℝ, (∫ t in Set.Iic y, f t) = (∫ t in Set.Iic x, f t) + ∫ t in x..y, f t := by
    intro y
    rcases le_total x y with hxy | hyx
    · have hdisj : Disjoint (Set.Iic x) (Set.Ioc x y) :=
        disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht1 ht2.1
      rw [(Set.Iic_union_Ioc_eq_Iic hxy).symm,
        setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn,
        intervalIntegral.integral_of_le hxy]
    · have hdisj : Disjoint (Set.Iic y) (Set.Ioc y x) :=
        disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht1 ht2.1
      have hsub := setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn
      rw [Set.Iic_union_Ioc_eq_Iic hyx] at hsub
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hyx, hsub]
      ring
  have hftc : HasDerivAt (fun y : ℝ ↦ (∫ t in Set.Iic x, f t) + ∫ t in x..y, f t) (f x) x := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable x x)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt).const_add
      (∫ t in Set.Iic x, f t)
  rw [hfun]
  exact hftc.congr_of_eventuallyEq (Eventually.of_forall hsplit)

/-- Differentiability of `p.cdf` with derivative `p.density x` for any `p : GTSParams` with at
least one infinite-activity side. -/
theorem GTSParams.hasDerivAt_cdf (p : GTSParams)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg)) (x : ℝ) :
    HasDerivAt p.cdf (p.density x) x := by
  have heq : p.cdf = gtsCdf p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg :=
    funext p.cdf_eq_gtsCdf
  rw [heq, GTSParams.density_def]
  exact hasDerivAt_gtsCdf p.μ p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
    p.lamPos_pos p.lamNeg_pos hact x

end GTSCdf

/-! ### First-Moment Integrability, CDF Fourier Transform, and Gil-Pelaez Inversion -/

section FourierAndGilPelaez

private lemma integrable_id_oneSidedGTSMeasure {β α lam : ℝ} (hβ : β < 1) (hα : 0 ≤ α)
    (hlam : 0 < lam) :
    Integrable id (oneSidedGTSMeasure β α lam) := by
  have hfv := (isSubordinatorLevyMeasure_iff_finiteVariation.mp
    (isSubordinatorLevyMeasure_oneSidedGTSMeasure hβ hα hlam)).2
  exact (integrable_id_iff_hasLevyTailMoment_one hfv).mpr
    (hasLevyTailMoment_oneSidedGTSMeasure hα hlam 1)

private lemma integrable_prmSubordinator_oneSidedGTS {t β α lam : ℝ} (ht : 0 ≤ t) (hβ : β < 1)
    (hα : 0 ≤ α) (hlam : 0 < lam) :
    Integrable (prmSubordinator (oneSidedGTSMeasure β α lam) t)
      (((volume.restrict (Ioi (0 : ℝ))).prod (oneSidedGTSMeasure β α lam)).poissonLaw) := by
  let Q := oneSidedGTSMeasure β α lam
  have hQ := isSubordinatorLevyMeasure_oneSidedGTSMeasure hβ hα hlam
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod Q).poissonLaw
  let X := prmSubordinator Q t
  have hX_meas : Measurable X := (isSubordinator_prmSubordinator hQ).1.measurable_eval ht
  have hX_nn : ∀ ω, 0 ≤ X ω := prmSubordinator_nonneg Q t
  have hint_id : Integrable id Q := integrable_id_oneSidedGTSMeasure hβ hα hlam
  let M : ℝ := t * ∫ x in Ioi (0 : ℝ), x ∂Q
  let c (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hc_pos (n : ℕ) : 0 < c n := by positivity
  let f (n : ℕ) (ω : Measure (ℝ × ℝ)) : ℝ≥0∞ :=
    ENNReal.ofReal ((1 - Real.exp (-c n * X ω)) / c n)
  have hf_meas (n : ℕ) : Measurable (f n) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_const.sub (Real.continuous_exp.measurable.comp
        (hX_meas.const_mul (-c n)))).div_const (c n))
  have hf_lim (ω : Measure (ℝ × ℝ)) : liminf (fun n : ℕ ↦ f n ω) atTop = ENNReal.ofReal (X ω) := by
    let x := X ω
    have hx : 0 ≤ x := hX_nn ω
    have hc_lim : Tendsto c atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hden : Tendsto (fun n : ℕ ↦ 1 + c n * x) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hc_lim.mul_const x)
    have hnum : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 x) := tendsto_const_nhds
    have hlow_lim : Tendsto (fun n : ℕ ↦ x / (1 + c n * x)) atTop (𝓝 x) := by
      have hdiv : Tendsto (fun n : ℕ ↦ x / (1 + c n * x)) atTop (𝓝 (x / 1)) :=
        hnum.div hden one_ne_zero
      rwa [div_one] at hdiv
    have hg_lim : Tendsto (fun n : ℕ ↦ (1 - Real.exp (-c n * x)) / c n) atTop (𝓝 x) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds
        (fun n ↦ ?_) (fun n ↦ ?_)
      · have hpos1 : 0 < 1 + c n * x := by positivity
        have hexp_inv : Real.exp (-c n * x) ≤ (1 + c n * x)⁻¹ := by
          rw [neg_mul, Real.exp_neg]
          exact inv_anti₀ hpos1 (by linarith [Real.add_one_le_exp (c n * x)])
        rw [div_le_div_iff₀ hpos1 (hc_pos n)]
        have h1 : x * c n ≤ (1 - (1 + c n * x)⁻¹) * (1 + c n * x) := by
          rw [sub_mul, inv_mul_cancel₀ hpos1.ne']; ring_nf; exact le_rfl
        nlinarith [hc_pos n]
      · rw [div_le_iff₀ (hc_pos n)]
        linarith [Real.add_one_le_exp (-c n * x)]
    exact ((ENNReal.continuous_ofReal.continuousAt.tendsto).comp hg_lim).liminf_eq
  have hf_bound (n : ℕ) : ∫⁻ ω, f n ω ∂P ≤ ENNReal.ofReal M := by
    have hint_exp : Integrable (fun ω ↦ Real.exp (-c n * X ω)) P :=
      Integrable.of_bound
        (Real.continuous_exp.measurable.comp (hX_meas.const_mul (-c n))).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [hc_pos n, hX_nn ω]))
    have hint_g : Integrable (fun ω ↦ (1 - Real.exp (-c n * X ω)) / c n) P :=
      ((integrable_const (1 : ℝ)).sub hint_exp).div_const (c n)
    have hnn_g : ∀ ω, 0 ≤ (1 - Real.exp (-c n * X ω)) / c n := fun ω ↦
      div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hc_pos n, hX_nn ω])))
        (hc_pos n).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ hnn_g)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_div, integral_sub (integrable_const (1 : ℝ)) hint_exp,
      integral_const, probReal_univ, one_smul, laplace_prmSubordinator hQ ht (hc_pos n).le]
    let ψ := ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-c n * x)) ∂Q
    have hψ_le : ψ ≤ c n * ∫ x in Ioi (0 : ℝ), x ∂Q := by
      have hint_Ioi : IntegrableOn (fun x : ℝ ↦ x) (Ioi (0 : ℝ)) Q := hint_id.integrableOn
      have hmono := setIntegral_mono_on
        (integrableOn_one_sub_exp_neg_mul_real_aux hQ (hc_pos n).le)
        (hint_Ioi.const_mul (c n)) measurableSet_Ioi
        (fun x _ ↦ by linarith [Real.add_one_le_exp (-c n * x)])
      dsimp only [ψ]
      rw [integral_const_mul (μ := Q.restrict (Ioi (0 : ℝ))) (c n) (fun x : ℝ ↦ x)] at hmono
      exact hmono
    rw [div_le_iff₀ (hc_pos n)]
    calc 1 - Real.exp (-t * ψ) ≤ t * ψ := by linarith [Real.add_one_le_exp (-t * ψ)]
      _ ≤ t * (c n * ∫ x in Ioi (0 : ℝ), x ∂Q) := mul_le_mul_of_nonneg_left hψ_le ht
      _ = M * c n := by dsimp [M]; ring
  have hfatou : ∫⁻ ω, ENNReal.ofReal (X ω) ∂P < ⊤ := by
    have hle : ∫⁻ ω, liminf (fun n ↦ f n ω) atTop ∂P ≤
        liminf (fun n ↦ ∫⁻ ω, f n ω ∂P) atTop := lintegral_liminf_le hf_meas
    simp_rw [hf_lim] at hle
    have hlim_le : liminf (fun n ↦ ∫⁻ ω, f n ω ∂P) atTop ≤ ENNReal.ofReal M :=
      liminf_le_of_le (h := fun b hb ↦
        let ⟨_, h1, h2⟩ := (hb.and (Eventually.of_forall hf_bound)).exists; h1.trans h2)
    exact (le_trans hle hlim_le).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hX_meas.aestronglyMeasurable, ?_⟩
  exact (lintegral_congr fun ω ↦ by rw [Real.eNorm_eq_ofReal (hX_nn ω)]).trans_lt hfatou
where
  integrableOn_one_sub_exp_neg_mul_real_aux {Q : Measure ℝ}
      (hQ : IsSubordinatorLevyMeasure Q) {lam : ℝ} (hlam : 0 ≤ lam) :
      IntegrableOn (fun x : ℝ ↦ 1 - Real.exp (-lam * x)) (Ioi (0 : ℝ)) Q :=
    ((hQ.integrableOn_min_one).const_mul (max 1 lam)).mono' (by fun_prop) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.le])))]
      rcases le_total 1 x with hx1 | hx1
      · rw [min_eq_left hx1, mul_one]; linarith [Real.exp_pos (-lam * x), le_max_left (1 : ℝ) lam]
      · rw [min_eq_right hx1]
        nlinarith [Real.add_one_le_exp (-lam * x), le_max_right (1 : ℝ) lam, hx.le])

/-- **First-moment integrability of `gtsMeasure`**: in the finite-variation regime
`β₊ < 1, β₋ < 1` with `α₊, α₋ ≥ 0` and `λ₊, λ₋ > 0`, the identity map `id : ℝ → ℝ` is
Bochner integrable against `gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg`. -/
theorem integrable_id_gtsMeasure (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    Integrable id (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) := by
  let P₁ := ((volume.restrict (Ioi (0 : ℝ))).prod (oneSidedGTSMeasure βPos αPos lamPos)).poissonLaw
  let P₂ := ((volume.restrict (Ioi (0 : ℝ))).prod (oneSidedGTSMeasure βNeg αNeg lamNeg)).poissonLaw
  have hm_eval : Measurable (gtsProcess μ βPos βNeg αPos αNeg lamPos lamNeg 1) :=
    (isLevyProcess_gtsProcess μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg).measurable_eval zero_le_one
  rw [gtsMeasure_def, gtsTimeMeasure_def,
    integrable_map_measure measurable_id.aestronglyMeasurable hm_eval.aemeasurable]
  have h1 : Integrable (fun p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
      prmSubordinator (oneSidedGTSMeasure βPos αPos lamPos) 1 p.1) (P₁.prod P₂) :=
    (integrable_prmSubordinator_oneSidedGTS zero_le_one hβPos hαPos hlamPos).comp_fst P₂
  have h2 : Integrable (fun p : Measure (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
      prmSubordinator (oneSidedGTSMeasure βNeg αNeg lamNeg) 1 p.2) (P₁.prod P₂) :=
    (integrable_prmSubordinator_oneSidedGTS zero_le_one hβNeg hαNeg hlamNeg).comp_snd P₁
  have hproc : Integrable (gtsProcess μ βPos βNeg αPos αNeg lamPos lamNeg 1) (P₁.prod P₂) := by
    rw [show gtsProcess μ βPos βNeg αPos αNeg lamPos lamNeg 1 =
        fun p ↦ (1 * μ + prmSubordinator (oneSidedGTSMeasure βPos αPos lamPos) 1 p.1) -
          prmSubordinator (oneSidedGTSMeasure βNeg αNeg lamNeg) 1 p.2 from
      funext (gtsProcess_def μ βPos βNeg αPos αNeg lamPos lamNeg 1)]
    exact ((integrable_const (1 * μ)).add h1).sub h2
  simpa [gtsSampleMeasure_def] using hproc

/-- First-moment integrability of `p.measure` for any `p : GTSParams`. -/
theorem GTSParams.integrable_id_measure (p : GTSParams) : Integrable id p.measure := by
  rw [GTSParams.measure_def]
  exact integrable_id_gtsMeasure p.μ p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
    p.lamPos_pos p.lamNeg_pos

private def heavisideDiffKernel (t s : ℝ) : ℝ :=
  (Set.Ici t).indicator (1 : ℝ → ℝ) s - (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) s

private lemma measurable_heavisideDiffKernel :
    Measurable (Function.uncurry heavisideDiffKernel) := by
  have hs1 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    isClosed_le continuous_fst continuous_snd |>.measurableSet
  have hs2 : MeasurableSet {p : ℝ × ℝ | (0 : ℝ) ≤ p.2} :=
    isClosed_le continuous_const continuous_snd |>.measurableSet
  have hfun : Function.uncurry heavisideDiffKernel =
      fun p : ℝ × ℝ ↦ Set.indicator {q : ℝ × ℝ | q.1 ≤ q.2} (1 : ℝ × ℝ → ℝ) p -
        Set.indicator {q : ℝ × ℝ | (0 : ℝ) ≤ q.2} (1 : ℝ × ℝ → ℝ) p := by
    ext ⟨t, s⟩; simp [heavisideDiffKernel, Set.indicator_apply]
  rw [hfun]
  exact (measurable_const.indicator hs1).sub (measurable_const.indicator hs2)

private lemma heavisideDiffKernel_eq_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    heavisideDiffKernel t = -(Set.Ico 0 t).indicator (1 : ℝ → ℝ) := by
  ext s
  simp only [heavisideDiffKernel, Pi.neg_apply, Set.indicator_apply, Set.mem_Ici, Set.mem_Ico,
    Pi.one_apply]
  by_cases hs0 : 0 ≤ s <;> by_cases hst : t ≤ s <;> by_cases hslt : s < t <;>
    simp [hs0, hst, hslt] <;> linarith

private lemma heavisideDiffKernel_eq_of_neg {t : ℝ} (ht : t < 0) :
    heavisideDiffKernel t = (Set.Ico t 0).indicator (1 : ℝ → ℝ) := by
  ext s
  simp only [heavisideDiffKernel, Set.indicator_apply, Set.mem_Ici, Set.mem_Ico, Pi.one_apply]
  by_cases hs0 : 0 ≤ s <;> by_cases hst : t ≤ s <;> by_cases hslt : s < 0 <;>
    simp [hs0, hst, hslt] <;> linarith

private lemma integrable_heavisideDiffKernel (t : ℝ) :
    Integrable (heavisideDiffKernel t) volume := by
  rcases le_or_gt 0 t with ht | ht
  · rw [heavisideDiffKernel_eq_of_nonneg ht]
    exact ((integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (hs := measure_Ico_lt_top.ne))).neg
  · rw [heavisideDiffKernel_eq_of_neg ht]
    exact (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (hs := measure_Ico_lt_top.ne))

private lemma integral_norm_indicator_Ico_one {a b : ℝ} (hab : a ≤ b) :
    ∫ s : ℝ, ‖(Set.Ico a b).indicator (1 : ℝ → ℝ) s‖ = b - a := by
  have hfun : (fun s : ℝ ↦ ‖(Set.Ico a b).indicator (1 : ℝ → ℝ) s‖) =
      (Set.Ico a b).indicator (1 : ℝ → ℝ) := by
    ext s; by_cases hs : s ∈ Set.Ico a b <;> simp [hs]
  rw [hfun, integral_indicator_one measurableSet_Ico, measureReal_def, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma integral_norm_heavisideDiffKernel (t : ℝ) :
    ∫ s : ℝ, ‖heavisideDiffKernel t s‖ = |t| := by
  rcases le_or_gt 0 t with ht | ht
  · rw [heavisideDiffKernel_eq_of_nonneg ht, abs_of_nonneg ht]
    simpa [Pi.neg_apply, norm_neg] using integral_norm_indicator_Ico_one ht
  · rw [heavisideDiffKernel_eq_of_neg ht, abs_of_neg ht]
    simpa using integral_norm_indicator_Ico_one ht.le

private lemma integral_heavisideDiffKernel_measure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : ℝ) :
    ∫ t : ℝ, heavisideDiffKernel t s ∂μ =
      ProbabilityTheory.cdf μ s - (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) s := by
  have h1 : (fun t : ℝ ↦ (Set.Ici t).indicator (1 : ℝ → ℝ) s) =
      (Set.Iic s).indicator (1 : ℝ → ℝ) := by
    ext t; simp [Set.indicator_apply]
  have hint1 : Integrable (fun t : ℝ ↦ (Set.Ici t).indicator (1 : ℝ → ℝ) s) μ := by
    rw [h1]; exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  simp only [heavisideDiffKernel]
  rw [integral_sub hint1 (integrable_const _), h1, integral_indicator_one measurableSet_Iic,
    ← cdf_eq_real, integral_const, probReal_univ, one_smul]

private lemma integral_cexp_indicator_Ico {a b y : ℝ} (hab : a ≤ b) (hy : y ≠ 0) :
    ∫ s : ℝ, (Set.Ico a b).indicator (fun s : ℝ ↦ Complex.exp (-Complex.I * y * s)) s =
      (Complex.exp (-Complex.I * y * b) - Complex.exp (-Complex.I * y * a)) / (-Complex.I * y) := by
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun w : ℝ ↦ Complex.exp (-Complex.I * y * w) / (-Complex.I * y))
        (Complex.exp (-Complex.I * y * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun w : ℝ ↦ -Complex.I * (y : ℂ) * (w : ℂ)) (-Complex.I * y) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-Complex.I * (y : ℂ))
    convert h1.cexp.div_const (-Complex.I * (y : ℂ)) using 1
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hy]
  rw [integral_indicator measurableSet_Ico, setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun w : ℝ ↦ Complex.exp (-Complex.I * y * w)).intervalIntegrable
        a b)]
  ring

private lemma integral_cexp_heavisideDiffKernel {t y : ℝ} (hy : y ≠ 0) :
    ∫ s : ℝ, Complex.exp (-Complex.I * y * s) * (heavisideDiffKernel t s : ℂ) =
      (Complex.exp (-Complex.I * y * t) - 1) / (Complex.I * y) := by
  rcases le_or_gt 0 t with ht | ht
  · have hfun : (fun s : ℝ ↦ Complex.exp (-Complex.I * y * s) * (heavisideDiffKernel t s : ℂ)) =
        fun s : ℝ ↦ -((Set.Ico 0 t).indicator
          (fun s : ℝ ↦ Complex.exp (-Complex.I * y * s)) s) := by
      ext s
      rw [heavisideDiffKernel_eq_of_nonneg ht]
      by_cases hs : s ∈ Set.Ico 0 t <;> simp [hs]
    rw [hfun, integral_neg, integral_cexp_indicator_Ico ht hy]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; ring
  · have hfun : (fun s : ℝ ↦ Complex.exp (-Complex.I * y * s) * (heavisideDiffKernel t s : ℂ)) =
        (Set.Ico t 0).indicator (fun s : ℝ ↦ Complex.exp (-Complex.I * y * s)) := by
      ext s
      rw [heavisideDiffKernel_eq_of_neg ht]
      by_cases hs : s ∈ Set.Ico t 0 <;> simp [hs]
    rw [hfun, integral_cexp_indicator_Ico ht.le hy]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; ring

/-- **Bochner integrability of `cdf μ - 1_{[0, ∞)}`**: for any Borel probability measure `μ` on
`ℝ` with finite first moment `Integrable id μ`, the shifted CDF difference `s ↦ cdf μ s -
(Set.Ici 0).indicator 1 s` is Bochner integrable on `ℝ`. -/
theorem integrable_cdf_sub_indicator (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) :
    Integrable (fun s : ℝ ↦
      ProbabilityTheory.cdf μ s - (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) s) := by
  have hprod : Integrable (Function.uncurry heavisideDiffKernel) (μ.prod volume) := by
    rw [integrable_prod_iff measurable_heavisideDiffKernel.aestronglyMeasurable]
    refine ⟨ae_of_all _ integrable_heavisideDiffKernel, ?_⟩
    have hnorm : (fun t : ℝ ↦ ∫ s : ℝ, ‖Function.uncurry heavisideDiffKernel (t, s)‖) =
        fun t : ℝ ↦ |t| := funext integral_norm_heavisideDiffKernel
    rw [hnorm]
    exact hint.norm
  exact hprod.integral_prod_right.congr
    (ae_of_all _ fun s ↦ integral_heavisideDiffKernel_measure μ s)

/-- **Fourier transform of the shifted CDF**: for any Borel probability measure `μ` on `ℝ` with
finite first moment `Integrable id μ` and any nonzero frequency `y ≠ 0`,
`∫ s, exp (-i y s) * (cdf μ s - 1_{[0, ∞)}(s)) ds = (charFun μ (-y) - 1) / (i y)`. -/
theorem fourier_cdf_sub_indicator_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {y : ℝ} (hy : y ≠ 0) :
    ∫ s : ℝ, Complex.exp (-Complex.I * y * s) *
      ((ProbabilityTheory.cdf μ s - (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) s : ℝ) : ℂ) =
      (charFun μ (-y) - 1) / (Complex.I * y) := by
  let G : ℝ → ℝ → ℂ := fun t s ↦ Complex.exp (-Complex.I * y * s) * (heavisideDiffKernel t s : ℂ)
  have hG_meas : Measurable (Function.uncurry G) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      Complex.exp (-Complex.I * (y : ℂ) * (p.2 : ℂ))).mul
      (Complex.measurable_ofReal.comp measurable_heavisideDiffKernel)
  have hnorm_G : ∀ t s : ℝ, ‖G t s‖ = ‖heavisideDiffKernel t s‖ := fun t s ↦ by
    dsimp only [G]
    rw [norm_mul, show -Complex.I * (y : ℂ) * (s : ℂ) = ((-y * s : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hG_prod : Integrable (Function.uncurry G) (μ.prod volume) := by
    rw [integrable_prod_iff hG_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun t ↦ (integrable_heavisideDiffKernel t).norm.mono'
      (by fun_prop : Measurable (G t)).aestronglyMeasurable
      (ae_of_all _ fun s ↦ (hnorm_G t s).le), ?_⟩
    have hnorm : (fun t : ℝ ↦ ∫ s : ℝ, ‖Function.uncurry G (t, s)‖) = fun t : ℝ ↦ |t| := by
      ext t; simp_rw [Function.uncurry, hnorm_G]; exact integral_norm_heavisideDiffKernel t
    rw [hnorm]; exact hint.norm
  have hswap := integral_integral_swap hG_prod
  have hinner_s : ∀ s : ℝ, ∫ t : ℝ, G t s ∂μ = Complex.exp (-Complex.I * y * s) *
      ((ProbabilityTheory.cdf μ s - (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) s : ℝ) : ℂ) := by
    intro s
    have hK_int : Integrable (fun t : ℝ ↦ heavisideDiffKernel t s) μ := by
      have h1 : (fun t : ℝ ↦ (Set.Ici t).indicator (1 : ℝ → ℝ) s) =
          (Set.Iic s).indicator (1 : ℝ → ℝ) := by ext t; simp [Set.indicator_apply]
      simp only [heavisideDiffKernel]
      exact ((h1 ▸ (integrable_const (1 : ℝ)).indicator measurableSet_Iic)).sub
        (integrable_const _)
    have hre_comm : (∫ t : ℝ, (heavisideDiffKernel t s : ℂ) ∂μ) =
        ((∫ t : ℝ, heavisideDiffKernel t s ∂μ : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hK_int
    dsimp only [G]
    rw [integral_const_mul, hre_comm, integral_heavisideDiffKernel_measure μ s]
    rfl
  simp_rw [hinner_s] at hswap
  dsimp only [G] at hswap
  simp_rw [integral_cexp_heavisideDiffKernel hy] at hswap
  rw [← hswap, integral_div,
    integral_sub
      (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun t ↦ by
        rw [show -Complex.I * (y : ℂ) * (t : ℂ) = ((-y * t : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]))
      (integrable_const (1 : ℂ)),
    integral_const, probReal_univ, one_smul, charFun_apply_real]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun t ↦ congrArg Complex.exp ?_)
  push_cast; ring

/-- Fourier transform of the shifted GTS CDF in the finite-variation regime `β₊ < 1, β₋ < 1`. -/
theorem fourier_gtsCdf_sub_indicator_eq (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) {y : ℝ} (hy : y ≠ 0) :
    ∫ s : ℝ, Complex.exp (-Complex.I * y * s) *
      ((gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg s -
        (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) s : ℝ) : ℂ) =
      (charFun (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) (-y) - 1) / (Complex.I * y) := by
  have : IsProbabilityMeasure (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  exact fourier_cdf_sub_indicator_eq _
    (integrable_id_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg) hy

/-- Gil-Pelaez Fourier inversion integrand
`y ↦ Re (φ(-y) / (i y) * exp(i x y))` associated with a characteristic function `φ : ℝ → ℂ`. -/
def gilPelaezIntegrand (φ : ℝ → ℂ) (x y : ℝ) : ℝ :=
  (φ (-y) / (Complex.I * y) * Complex.exp (Complex.I * x * y)).re

/-- Definitional unfolding of `gilPelaezIntegrand`. -/
theorem gilPelaezIntegrand_def (φ : ℝ → ℂ) (x y : ℝ) :
    gilPelaezIntegrand φ x y =
      (φ (-y) / (Complex.I * y) * Complex.exp (Complex.I * x * y)).re := by rfl

/-- Totalized value of `gilPelaezIntegrand` at the origin `y = 0`. -/
@[simp]
theorem gilPelaezIntegrand_zero (φ : ℝ → ℂ) (x : ℝ) :
    gilPelaezIntegrand φ x 0 = 0 := by
  simp [gilPelaezIntegrand_def]

/-- Evenness of `gilPelaezIntegrand (charFun μ) x` in the frequency variable `y`. -/
theorem gilPelaezIntegrand_neg (μ : Measure ℝ) (x y : ℝ) :
    gilPelaezIntegrand (charFun μ) x (-y) = gilPelaezIntegrand (charFun μ) x y := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [gilPelaezIntegrand_def, gilPelaezIntegrand_def]
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
    have hconj : charFun μ (- -y) / (Complex.I * ((-y : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (x : ℂ) * ((-y : ℝ) : ℂ)) =
        starRingEnd ℂ (charFun μ (-y) / (Complex.I * (y : ℂ)) *
          Complex.exp (Complex.I * (x : ℂ) * (y : ℂ))) := by
      rw [neg_neg, map_mul, map_div₀, ← charFun_neg]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg,
        ← Complex.exp_conj]
      field_simp [Complex.I_ne_zero, hyC]
    rw [hconj, Complex.conj_re]

private lemma re_cexp_mul_div_I_mul (u y : ℝ) (hy : y ≠ 0) :
    (Complex.exp (Complex.I * (u : ℂ)) / (Complex.I * (y : ℂ))).re = Real.sin u / y := by
  have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  have hsplit : Complex.exp (Complex.I * (u : ℂ)) / (Complex.I * (y : ℂ)) =
      ((Real.sin u / y : ℝ) : ℂ) + ((-Real.cos u / y : ℝ) : ℂ) * Complex.I := by
    rw [div_eq_iff (mul_ne_zero Complex.I_ne_zero hyC), mul_comm Complex.I (u : ℂ),
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.ofReal_div, Complex.ofReal_neg, neg_div]
    have h1 : ((Real.sin u : ℂ) / (y : ℂ)) * (y : ℂ) = Real.sin u := div_mul_cancel₀ _ hyC
    have h2 : ((Real.cos u : ℂ) / (y : ℂ)) * (y : ℂ) = Real.cos u := div_mul_cancel₀ _ hyC
    calc (Real.cos u : ℂ) + (Real.sin u : ℂ) * Complex.I
        = -(((Real.cos u : ℂ) / (y : ℂ)) * (y : ℂ)) * (Complex.I * Complex.I) +
            (((Real.sin u : ℂ) / (y : ℂ)) * (y : ℂ)) * Complex.I := by
          rw [Complex.I_mul_I, h1, h2]; ring
      _ = (((Real.sin u : ℂ) / (y : ℂ)) + (-((Real.cos u : ℂ) / (y : ℂ))) * Complex.I) *
            (Complex.I * (y : ℂ)) := by ring
  rw [hsplit, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Sinc-integral representation of `gilPelaezIntegrand (charFun μ) x y` for nonzero `y ≠ 0`
and any Borel probability measure `μ` on `ℝ`. -/
theorem gilPelaezIntegrand_eq_integral_sinc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    gilPelaezIntegrand (charFun μ) x y = ∫ t : ℝ, (x - t) * Real.sinc (y * (x - t)) ∂μ := by
  let c : ℂ := Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) / (Complex.I * (y : ℂ))
  have hint_exp : Integrable (fun t : ℝ ↦
      c * Complex.exp (((-y : ℝ) : ℂ) * (t : ℂ) * Complex.I)) μ := by
    refine Integrable.of_bound (by fun_prop) ‖c‖ (ae_of_all _ fun t ↦ ?_)
    rw [norm_mul, show ((-y : ℝ) : ℂ) * (t : ℂ) * Complex.I = ((-y * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcf : gilPelaezIntegrand (charFun μ) x y =
      (∫ t : ℝ, c * Complex.exp (((-y : ℝ) : ℂ) * (t : ℂ) * Complex.I) ∂μ).re := by
    rw [gilPelaezIntegrand_def,
      show charFun μ (-y) / (Complex.I * (y : ℂ)) * Complex.exp (Complex.I * (x : ℂ) * (y : ℂ)) =
        c * charFun μ (-y) by dsimp [c]; ring,
      charFun_apply_real, ← integral_const_mul]
  rw [hcf, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_exp]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have hexp_eq : c * Complex.exp (((-y : ℝ) : ℂ) * (t : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((y * (x - t) : ℝ) : ℂ)) / (Complex.I * (y : ℂ)) := by
    dsimp only [c]
    rw [div_mul_eq_mul_div, ← Complex.exp_add]
    congr 2; push_cast; ring
  dsimp only
  rw [Complex.reCLM_apply, hexp_eq, re_cexp_mul_div_I_mul (y * (x - t)) y hy]
  by_cases hxt : x - t = 0
  · simp [hxt]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hy hxt)]
    field_simp [hy, hxt]

private lemma intervalIntegral_neg_self_sinc (A : ℝ) :
    ∫ u in (-A)..A, Real.sinc u = 2 * ∫ u in (0 : ℝ)..A, Real.sinc u := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Real.continuous_sinc.intervalIntegrable (-A) 0)
    (Real.continuous_sinc.intervalIntegrable 0 A)]
  have hcomp := intervalIntegral.integral_comp_neg (f := Real.sinc) (a := (0 : ℝ)) (b := A)
  simp only [Real.sinc_neg, neg_zero] at hcomp
  rw [← hcomp]; ring

private lemma exists_uniform_bound_intervalIntegral_sinc :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, |∫ u in (0 : ℝ)..T, Real.sinc u| ≤ M := by
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp tendsto_intervalIntegral_sinc_atTop) 1 zero_lt_one
  have hcont : Continuous (fun T : ℝ ↦ |∫ u in (0 : ℝ)..T, Real.sinc u|) :=
    (intervalIntegral.continuous_primitive
      (fun a b ↦ Real.continuous_sinc.intervalIntegrable a b) 0).abs
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (le_max_left 0 T₀)) hcont.continuousOn
  let M₁ := |∫ u in (0 : ℝ)..t_max, Real.sinc u|
  have hnonneg : ∀ T : ℝ, 0 ≤ T → |∫ u in (0 : ℝ)..T, Real.sinc u| ≤ max M₁ (Real.pi / 2 + 1) := by
    intro T hT
    by_cases hle : T ≤ max 0 T₀
    · exact (ht_max ⟨hT, hle⟩).trans (le_max_left _ _)
    · push Not at hle
      have hdist := hT₀ T ((le_max_right 0 T₀).trans hle.le)
      rw [Real.dist_eq, abs_sub_lt_iff] at hdist
      exact (abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith⟩).trans (le_max_right _ _)
  refine ⟨max M₁ (Real.pi / 2 + 1), le_trans (abs_nonneg _) (le_max_left _ _), fun T ↦ ?_⟩
  rcases le_or_gt 0 T with hT | hT
  · exact hnonneg T hT
  · have hcomp := intervalIntegral.integral_comp_neg (f := Real.sinc) (a := (0 : ℝ)) (b := -T)
    simp only [Real.sinc_neg, neg_zero, neg_neg] at hcomp
    rw [intervalIntegral.integral_symm T 0, ← hcomp, abs_neg]
    exact hnonneg (-T) (by linarith)

/-- **Gil-Pelaez Fourier CDF inversion theorem**: for any Borel probability measure `μ` on `ℝ`
with finite first moment `Integrable id μ` and any threshold `x : ℝ`, the symmetric truncated
Gil-Pelaez integral converges as `R → +∞` to `μ((-∞, x)) + (1 / 2) μ({x})`. -/
theorem tendsto_gilPelaez_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable id μ) (x : ℝ) :
    Tendsto (fun R : ℝ ↦
        (2 * Real.pi)⁻¹ * (∫ y in (-R)..R, gilPelaezIntegrand (charFun μ) x y) + 1 / 2)
      atTop (𝓝 ((μ (Set.Iio x)).toReal + (1 / 2) * (μ {x}).toReal)) := by
  obtain ⟨M, _, hM⟩ := exists_uniform_bound_intervalIntegral_sinc
  have hcont : ∀ R : ℝ, Continuous (fun t : ℝ ↦ ∫ u in (0 : ℝ)..(R * (x - t)), Real.sinc u) :=
    fun R ↦ (intervalIntegral.continuous_primitive
      (fun a b ↦ Real.continuous_sinc.intervalIntegrable a b) 0).comp
      (continuous_const.mul (continuous_const.sub continuous_id))
  have heq : ∀ R : ℝ,
      (2 * Real.pi)⁻¹ * (∫ y in (-R)..R, gilPelaezIntegrand (charFun μ) x y) + 1 / 2 =
        ∫ t : ℝ, (Real.pi⁻¹ * (∫ u in (0 : ℝ)..(R * (x - t)), Real.sinc u) + 1 / 2) ∂μ := by
    intro R
    have hae : (fun y : ℝ ↦ gilPelaezIntegrand (charFun μ) x y) =ᵐ[volume]
        fun y : ℝ ↦ ∫ t : ℝ, (x - t) * Real.sinc (y * (x - t)) ∂μ := by
      have hne : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne] with y hy
      exact gilPelaezIntegrand_eq_integral_sinc μ x hy
    have hprod : Integrable
        (Function.uncurry fun y t : ℝ ↦ (x - t) * Real.sinc (y * (x - t)))
        ((volume.restrict (Set.uIoc (-R) R)).prod μ) := by
      have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc (-R) R)) := ⟨by simp⟩
      have hdom : Integrable (fun p : ℝ × ℝ ↦ |x| + |p.2|)
          ((volume.restrict (Set.uIoc (-R) R)).prod μ) :=
        @Integrable.comp_snd _ _ _ _ _ _ _ _ _ ((integrable_const |x|).add hint.norm) _ hfin
      refine hdom.mono' (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          (x - p.2) * Real.sinc (p.1 * (x - p.2))).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (abs_nonneg _)).trans
        ((mul_one _).trans_le (by simpa using abs_sub_le x 0 p.2))
    have hswap := intervalIntegral_integral_swap hprod
    have hinner : ∀ t : ℝ,
        (∫ y in (-R)..R, (x - t) * Real.sinc (y * (x - t))) =
          2 * ∫ u in (0 : ℝ)..(R * (x - t)), Real.sinc u := by
      intro t
      rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
        intervalIntegral.smul_integral_comp_mul_right Real.sinc (x - t),
        neg_mul, intervalIntegral_neg_self_sinc]
    rw [intervalIntegral.integral_congr_ae (hae.mono fun y hy _ ↦ hy), hswap]
    simp_rw [hinner]
    have hint_t : Integrable (fun t : ℝ ↦ ∫ u in (0 : ℝ)..(R * (x - t)), Real.sinc u) μ :=
      Integrable.of_bound (hcont R).aestronglyMeasurable M (ae_of_all _ fun t ↦ hM _)
    rw [integral_add (hint_t.const_mul Real.pi⁻¹) (integrable_const (1 / 2 : ℝ)),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    have hpi : (2 * Real.pi)⁻¹ * 2 = Real.pi⁻¹ := by field_simp [Real.pi_ne_zero]
    rw [← mul_assoc, hpi]
  simp_rw [heq]
  let g : ℝ → ℝ := fun t ↦
    (Set.Iio x).indicator (1 : ℝ → ℝ) t + (1 / 2 : ℝ) * ({x} : Set ℝ).indicator (1 : ℝ → ℝ) t
  have hg_int : ∫ t : ℝ, g t ∂μ = (μ (Set.Iio x)).toReal + (1 / 2) * (μ {x}).toReal := by
    have h1 : Integrable ((Set.Iio x).indicator (1 : ℝ → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Iio
    have h2 : Integrable (fun t : ℝ ↦ (1 / 2 : ℝ) * ({x} : Set ℝ).indicator (1 : ℝ → ℝ) t) μ :=
      ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton x)).const_mul (1 / 2)
    dsimp only [g]
    rw [integral_add h1 h2, integral_const_mul, integral_indicator_one measurableSet_Iio,
      integral_indicator_one (measurableSet_singleton x), measureReal_def, measureReal_def]
  rw [← hg_int]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ ↦ Real.pi⁻¹ * M + 1 / 2)
    (Eventually.of_forall fun R ↦
      (((hcont R).const_mul Real.pi⁻¹).add continuous_const).aestronglyMeasurable)
    (Eventually.of_forall fun R ↦ ae_of_all _ fun t ↦ ?_)
    (integrable_const _)
    (ae_of_all _ fun t ↦ ?_)
  · rw [Real.norm_eq_abs]
    calc |Real.pi⁻¹ * (∫ u in (0 : ℝ)..(R * (x - t)), Real.sinc u) + 1 / 2|
        ≤ |Real.pi⁻¹ * (∫ u in (0 : ℝ)..(R * (x - t)), Real.sinc u)| + |(1 / 2 : ℝ)| :=
          abs_add_le _ _
      _ = Real.pi⁻¹ * |∫ u in (0 : ℝ)..(R * (x - t)), Real.sinc u| + 1 / 2 := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ Real.pi⁻¹ * M + 1 / 2 := by gcongr; exact hM _
  · rcases lt_trichotomy t x with hlt | rfl | hgt
    · have hsinc := tendsto_intervalIntegral_sinc_atTop.comp
        (tendsto_id.atTop_mul_const (sub_pos.mpr hlt))
      have hlim := (hsinc.const_mul Real.pi⁻¹).add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
      have hval : Real.pi⁻¹ * (Real.pi / 2) + 1 / 2 = g t := by
        simp only [g, Set.indicator_of_mem (Set.mem_Iio.mpr hlt),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hlt.ne), Pi.one_apply,
          mul_zero, add_zero]
        field_simp [Real.pi_ne_zero]; ring
      rwa [hval] at hlim
    · have hval : (1 / 2 : ℝ) = g t := by simp [g]
      rw [← hval]
      simp
    · have hsinc := (tendsto_intervalIntegral_sinc_atTop.comp
        (tendsto_id.atTop_mul_const (sub_pos.mpr hgt))).neg
      have hcongr : (fun R : ℝ ↦ Real.pi⁻¹ * (∫ u in (0 : ℝ)..(R * (x - t)), Real.sinc u) + 1 / 2) =
          fun R : ℝ ↦ Real.pi⁻¹ * (-(∫ u in (0 : ℝ)..(R * (t - x)), Real.sinc u)) + 1 / 2 := by
        ext R
        have hcomp := intervalIntegral.integral_comp_neg (f := Real.sinc)
          (a := (0 : ℝ)) (b := R * (t - x))
        simp only [Real.sinc_neg, neg_zero] at hcomp
        rw [show R * (x - t) = -(R * (t - x)) by ring,
          intervalIntegral.integral_symm (-(R * (t - x))) 0, ← hcomp]
      rw [hcongr]
      have hlim := (hsinc.const_mul Real.pi⁻¹).add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
      have hval : Real.pi⁻¹ * (-(Real.pi / 2)) + 1 / 2 = g t := by
        simp only [g, Set.indicator_of_notMem (Set.mem_Iio.not.mpr (not_lt.mpr hgt.le)),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hgt.ne'), mul_zero, add_zero]
        field_simp [Real.pi_ne_zero]; ring
      rwa [hval] at hlim

/-- **Half-line Lebesgue integral Gil-Pelaez inversion**: for an atomless Borel probability
measure `μ` on `ℝ` with `Integrable id μ`, whenever the Gil-Pelaez integrand is integrable on
`(0, ∞)`, `cdf μ x = π⁻¹ ∫_{(0, ∞)} Re(charFun μ (-y) / (i y) * exp(i x y)) dy + 1 / 2`. -/
theorem cdf_eq_pi_inv_mul_integral_Ioi_of_integrableOn (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hint : Integrable id μ) (x : ℝ)
    (hint_Ioi : IntegrableOn (fun y : ℝ ↦ gilPelaezIntegrand (charFun μ) x y) (Set.Ioi 0)) :
    ProbabilityTheory.cdf μ x =
      Real.pi⁻¹ * (∫ y in Set.Ioi (0 : ℝ), gilPelaezIntegrand (charFun μ) x y) + 1 / 2 := by
  let g : ℝ → ℝ := fun y ↦ gilPelaezIntegrand (charFun μ) x y
  have hcdf_eq : (μ (Set.Iio x)).toReal + (1 / 2) * (μ {x}).toReal = ProbabilityTheory.cdf μ x := by
    rw [measure_singleton x, ENNReal.toReal_zero, mul_zero, add_zero, cdf_eq_real, measureReal_def,
      measure_congr Iio_ae_eq_Iic]
  have hlim1 := tendsto_gilPelaez_cdf μ hint x
  rw [hcdf_eq] at hlim1
  have hlim2 : Tendsto (fun R : ℝ ↦ Real.pi⁻¹ * (∫ y in (0 : ℝ)..R, g y) + 1 / 2) atTop
      (𝓝 (Real.pi⁻¹ * (∫ y in Set.Ioi (0 : ℝ), g y) + 1 / 2)) :=
    ((intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_id).const_mul Real.pi⁻¹).add
      tendsto_const_nhds
  have hev : ∀ᶠ R : ℝ in atTop,
      (2 * Real.pi)⁻¹ * (∫ y in (-R)..R, g y) + 1 / 2 =
        Real.pi⁻¹ * (∫ y in (0 : ℝ)..R, g y) + 1 / 2 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hint_pos : IntervalIntegrable g volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        (hint_Ioi.mono_set Ioc_subset_Ioi_self)
    have hint_neg : IntervalIntegrable g volume (-R) 0 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      have hpre : Neg.neg ⁻¹' Set.Ioo 0 R = Set.Ioo (-R) 0 := by ext y; simp
      have hIoo : IntegrableOn (fun y : ℝ ↦ g (-y)) (Set.Ioo (-R) 0) volume := by
        rw [← hpre]
        exact (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg volume)
          (Homeomorph.neg ℝ).measurableEmbedding).2 (hint_Ioi.mono_set Ioo_subset_Ioi_self)
      have hIoo' : IntegrableOn g (Set.Ioo (-R) 0) volume := by
        simpa [g, gilPelaezIntegrand_neg μ x] using hIoo
      exact hIoo'.congr_set_ae Ioo_ae_eq_Ioc.symm
    have hsym : ∫ y in (-R)..(0 : ℝ), g y = ∫ y in (0 : ℝ)..R, g y := by
      have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := (0 : ℝ)) (b := R)
      simpa [g, gilPelaezIntegrand_neg μ x] using hcomp.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos, hsym,
      show ∫ y in (0 : ℝ)..R, g y = 2 * (1 / 2 * ∫ y in (0 : ℝ)..R, g y) by ring]
    field_simp [Real.pi_ne_zero]; ring
  exact tendsto_nhds_unique (hlim1.congr' hev) hlim2

/-- **Gil-Pelaez Fourier inversion for the GTS CDF**: whenever `(0 < β₊ ∧ 0 < α₊) ∨
(0 < β₋ ∧ 0 < α₋)` in the finite-variation regime, the symmetric truncated Gil-Pelaez integral
converges to `gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg x`. -/
theorem gtsCdf_eq_gilPelaez (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg)) (x : ℝ) :
    Tendsto (fun R : ℝ ↦
        (2 * Real.pi)⁻¹ * (∫ y in (-R)..R,
          gilPelaezIntegrand (charFun (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg)) x y) +
          1 / 2)
      atTop (𝓝 (gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg x)) := by
  have : IsProbabilityMeasure (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  have : NullSingletonClass (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    noAtoms_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact
  have hlim := tendsto_gilPelaez_cdf (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg)
    (integrable_id_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg) x
  have hcdf_eq : (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg (Set.Iio x)).toReal +
      (1 / 2) * (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg {x}).toReal =
      gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg x := by
    rw [measure_singleton x, ENNReal.toReal_zero, mul_zero, add_zero, gtsCdf_def, cdf_eq_real,
      measureReal_def, measure_congr Iio_ae_eq_Iic]
  rwa [hcdf_eq] at hlim

/-- Gil-Pelaez Fourier inversion for `p.cdf` on any `p : GTSParams` with at least one
infinite-activity side. -/
theorem GTSParams.cdf_eq_gilPelaez (p : GTSParams)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg)) (x : ℝ) :
    Tendsto (fun R : ℝ ↦
        (2 * Real.pi)⁻¹ * (∫ y in (-R)..R, gilPelaezIntegrand (charFun p.measure) x y) + 1 / 2)
      atTop (𝓝 (p.cdf x)) := by
  rw [GTSParams.measure_def, p.cdf_eq_gtsCdf]
  exact gtsCdf_eq_gilPelaez p.μ p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
    p.lamPos_pos p.lamNeg_pos hact x

/-- Half-line Lebesgue integrability of `gilPelaezIntegrand (charFun (gtsMeasure ...)) x` on
`(0, ∞)` whenever `(0 < β₊ ∧ 0 < α₊) ∨ (0 < β₋ ∧ 0 < α₋)` in the finite-variation regime. -/
theorem integrableOn_Ioi_gilPelaezIntegrand_gtsMeasure (μ : ℝ)
    {βPos βNeg αPos αNeg lamPos lamNeg : ℝ} (hβPos : βPos < 1) (hβNeg : βNeg < 1)
    (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg) (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg)) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦
        gilPelaezIntegrand (charFun (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg)) x y)
      (Set.Ioi 0) := by
  let ν := gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  have hint_id : Integrable id ν :=
    integrable_id_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  obtain ⟨hint_cf, _⟩ := hasPDF_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ gilPelaezIntegrand (charFun ν) x y) volume := by
    have h1 : Continuous (fun y : ℝ ↦ charFun ν (-y)) :=
      (continuous_charFun (μ := ν)).comp continuous_neg
    have h2 : Measurable (fun y : ℝ ↦ Complex.I * (y : ℂ)) := by fun_prop
    have h3 : Continuous (fun y : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (y : ℂ))) := by fun_prop
    exact (Complex.continuous_re.measurable.comp
      ((h1.measurable.div h2).mul h3.measurable)).aestronglyMeasurable
  have hint1 : IntegrableOn (fun y : ℝ ↦ gilPelaezIntegrand (charFun ν) x y) (Set.Ioc 0 1) := by
    let C : ℝ := ∫ t : ℝ, (|x| + |t|) ∂ν
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C)).mono'
      hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [gilPelaezIntegrand_eq_integral_sinc ν x hy.1.ne']
    have hdom_t : Integrable (fun t : ℝ ↦ |x| + |t|) ν :=
      (integrable_const |x|).add hint_id.norm
    have hpt : ∀ t : ℝ, ‖(x - t) * Real.sinc (y * (x - t))‖ ≤ |x| + |t| := fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (abs_nonneg _)).trans
        ((mul_one _).trans_le (by simpa using abs_sub_le x 0 t))
    have hint_t : Integrable (fun t : ℝ ↦ (x - t) * Real.sinc (y * (x - t))) ν :=
      hdom_t.mono' (by fun_prop : Continuous fun t : ℝ ↦
        (x - t) * Real.sinc (y * (x - t))).aestronglyMeasurable (ae_of_all _ hpt)
    calc ‖∫ t : ℝ, (x - t) * Real.sinc (y * (x - t)) ∂ν‖
        ≤ ∫ t : ℝ, ‖(x - t) * Real.sinc (y * (x - t))‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, (|x| + |t|) ∂ν := integral_mono hint_t.norm hdom_t hpt
  have hint2 : IntegrableOn (fun y : ℝ ↦ gilPelaezIntegrand (charFun ν) x y) (Set.Ioi 1) := by
    refine hint_cf.norm.comp_neg.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
    rw [Real.norm_eq_abs, gilPelaezIntegrand_def]
    calc |(charFun ν (-y) / (Complex.I * y) * Complex.exp (Complex.I * x * y)).re|
        ≤ ‖charFun ν (-y) / (Complex.I * y) * Complex.exp (Complex.I * x * y)‖ :=
          Complex.abs_re_le_norm _
      _ = ‖charFun ν (-y)‖ / |y| := by
          rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs,
            show Complex.I * (x : ℂ) * (y : ℂ) = ((x * y : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      _ ≤ ‖charFun ν (-y)‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one
          (by rw [abs_of_pos (zero_lt_one.trans hy)]; exact hy.le)
      _ = ‖charFun ν (-y)‖ := div_one _
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  exact hint1.union hint2

/-- **Half-line improper integral representation of the GTS CDF**: whenever `(0 < β₊ ∧ 0 < α₊) ∨
(0 < β₋ ∧ 0 < α₋)` in the finite-variation regime,
`gtsCdf μ ... x = π⁻¹ ∫_{(0, ∞)} Re(charFun (gtsMeasure ...) (-y) / (i y) * exp(i x y)) dy + 1 / 2`.
-/
theorem gtsCdf_eq_pi_inv_mul_integral_Ioi (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg)) (x : ℝ) :
    gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg x =
      Real.pi⁻¹ * (∫ y in Set.Ioi (0 : ℝ),
        gilPelaezIntegrand (charFun (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg)) x y) +
        1 / 2 := by
  have : IsProbabilityMeasure (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  have : NullSingletonClass (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) :=
    noAtoms_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact
  exact cdf_eq_pi_inv_mul_integral_Ioi_of_integrableOn _
    (integrable_id_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg) x
    (integrableOn_Ioi_gilPelaezIntegrand_gtsMeasure
      μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact x)

/-- Half-line improper integral representation of `p.cdf` for any `p : GTSParams` with at least
one infinite-activity side. -/
theorem GTSParams.cdf_eq_pi_inv_mul_integral_Ioi (p : GTSParams)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg)) (x : ℝ) :
    p.cdf x =
      Real.pi⁻¹ * (∫ y in Set.Ioi (0 : ℝ), gilPelaezIntegrand (charFun p.measure) x y) + 1 / 2 := by
  rw [GTSParams.measure_def, p.cdf_eq_gtsCdf]
  exact gtsCdf_eq_pi_inv_mul_integral_Ioi p.μ p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg
    p.αNeg_nonneg p.lamPos_pos p.lamNeg_pos hact x

end FourierAndGilPelaez

/-! ### Two-Sided Kolmogorov--Smirnov Statistic and Grid/Order-Statistic Evaluation -/

section KolmogorovSmirnov

/-- Two-sided Kolmogorov--Smirnov goodness-of-fit statistic
$D_m = \sup_{x \in \mathbb{R}} |F(x) - F_m(x)|$ comparing a theoretical cumulative distribution
function $F : \mathbb{R} \to \mathbb{R}$ with the empirical distribution function $F_m$ of a
nonempty finite sample $y : \mathrm{Fin}\,m \to \mathbb{R}$. -/
def ksStatistic (F : ℝ → ℝ) {m : ℕ} [NeZero m] (y : Fin m → ℝ) : ℝ :=
  sSup (Set.range fun x : ℝ ↦ |F x - empiricalCdfOfFintype y x|)

/-- Definitional unfolding of `ksStatistic`. -/
theorem ksStatistic_def (F : ℝ → ℝ) {m : ℕ} [NeZero m] (y : Fin m → ℝ) :
    ksStatistic F y = sSup (Set.range fun x : ℝ ↦ |F x - empiricalCdfOfFintype y x|) := by rfl

/-- Two-sided Kolmogorov--Smirnov statistic comparing `gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg`
with the empirical CDF of `y : Fin m → ℝ`. -/
def gtsKsStatistic (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) {m : ℕ} [NeZero m]
    (y : Fin m → ℝ) : ℝ :=
  ksStatistic (gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg) y

/-- Definitional unfolding of `gtsKsStatistic`. -/
theorem gtsKsStatistic_def (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ) {m : ℕ} [NeZero m]
    (y : Fin m → ℝ) :
    gtsKsStatistic μ βPos βNeg αPos αNeg lamPos lamNeg y =
      ksStatistic (gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg) y := by rfl

/-- Two-sided Kolmogorov--Smirnov statistic associated with a parameter vector `p : GTSParams`. -/
def GTSParams.ksStatistic (p : GTSParams) {m : ℕ} [NeZero m] (y : Fin m → ℝ) : ℝ :=
  gtsKsStatistic p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg y

/-- Definitional unfolding of `GTSParams.ksStatistic`. -/
theorem GTSParams.ksStatistic_def (p : GTSParams) {m : ℕ} [NeZero m] (y : Fin m → ℝ) :
    p.ksStatistic y = gtsKsStatistic p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg y := by rfl

/-- Identification of `ksStatistic (ProbabilityTheory.cdf ν) y` with `kolmogorovSmirnovDist`
between `ν` and `TauCeti.Probability.empiricalMeasureOfFintype y`. -/
theorem ksStatistic_cdf_eq_kolmogorovSmirnovDist (ν : Measure ℝ) {m : ℕ} [NeZero m]
    (y : Fin m → ℝ) :
    ksStatistic (ProbabilityTheory.cdf ν) y =
      kolmogorovSmirnovDist ν (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) := by
  rfl

/-- Identification of `gtsKsStatistic` with `kolmogorovSmirnovDist` between `gtsMeasure` and
`TauCeti.Probability.empiricalMeasureOfFintype y`. -/
theorem gtsKsStatistic_eq_kolmogorovSmirnovDist (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ)
    {m : ℕ} [NeZero m] (y : Fin m → ℝ) :
    gtsKsStatistic μ βPos βNeg αPos αNeg lamPos lamNeg y =
      kolmogorovSmirnovDist (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg)
        (TauCeti.Probability.empiricalMeasureOfFintype y : Measure ℝ) := by rfl

/-- Nonnegativity of `ksStatistic F y` for any real function `F`. -/
theorem ksStatistic_nonneg (F : ℝ → ℝ) {m : ℕ} [NeZero m] (y : Fin m → ℝ) :
    0 ≤ ksStatistic F y := by
  by_cases hbdd : BddAbove (Set.range fun x : ℝ ↦ |F x - empiricalCdfOfFintype y x|)
  · exact (abs_nonneg _).trans (le_csSup hbdd ⟨0, rfl⟩)
  · rw [ksStatistic_def, Real.sSup_of_not_bddAbove hbdd]

private lemma abs_cdf_sub_le_one {F : ℝ → ℝ} (hF : ∀ x : ℝ, 0 ≤ F x ∧ F x ≤ 1)
    {m : ℕ} [NeZero m] (y : Fin m → ℝ) (x : ℝ) : |F x - empiricalCdfOfFintype y x| ≤ 1 :=
  abs_sub_le_iff.mpr
    ⟨by linarith [(hF x).2, empiricalCdfOfFintype_nonneg y x],
     by linarith [(hF x).1, empiricalCdfOfFintype_le_one y x]⟩

/-- Upper bound `ksStatistic F y ≤ 1` whenever `F` takes values in `[0, 1]`. -/
theorem ksStatistic_le_one {F : ℝ → ℝ} (hF : ∀ x : ℝ, 0 ≤ F x ∧ F x ≤ 1)
    {m : ℕ} [NeZero m] (y : Fin m → ℝ) : ksStatistic F y ≤ 1 :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact abs_cdf_sub_le_one hF y x)

/-- Nonnegativity of `gtsKsStatistic`. -/
theorem gtsKsStatistic_nonneg (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ)
    {m : ℕ} [NeZero m] (y : Fin m → ℝ) : 0 ≤ gtsKsStatistic μ βPos βNeg αPos αNeg lamPos lamNeg y :=
  ksStatistic_nonneg _ y

/-- Upper bound `gtsKsStatistic ≤ 1`. -/
theorem gtsKsStatistic_le_one (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ)
    {m : ℕ} [NeZero m] (y : Fin m → ℝ) : gtsKsStatistic μ βPos βNeg αPos αNeg lamPos lamNeg y ≤ 1 :=
  ksStatistic_le_one (fun x ↦ ⟨gtsCdf_nonneg _ _ _ _ _ _ _ x, gtsCdf_le_one _ _ _ _ _ _ _ x⟩) y

/-- Countable rational supremum reduction for `ksStatistic F y` whenever `F` is right-continuous
and takes values in `[0, 1]`. -/
theorem ksStatistic_eq_sSup_rat {F : ℝ → ℝ}
    (hF_rc : ∀ x : ℝ, ContinuousWithinAt F (Set.Ici x) x)
    (hF_bounds : ∀ x : ℝ, 0 ≤ F x ∧ F x ≤ 1) {m : ℕ} [NeZero m] (y : Fin m → ℝ) :
    ksStatistic F y = sSup (Set.range fun q : ℚ ↦ |F q - empiricalCdfOfFintype y q|) := by
  have hbddR : BddAbove (Set.range fun x : ℝ ↦ |F x - empiricalCdfOfFintype y x|) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; exact abs_cdf_sub_le_one hF_bounds y x⟩
  have hbddQ : BddAbove (Set.range fun q : ℚ ↦ |F q - empiricalCdfOfFintype y q|) :=
    ⟨1, by rintro _ ⟨q, rfl⟩; exact abs_cdf_sub_le_one hF_bounds y q⟩
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨u, _, hu_gt, hu_lim⟩ := exists_seq_strictAnti_tendsto x
    choose q hq1 hq2 using fun k ↦ exists_rat_btwn (hu_gt k)
    have hq_lim : Tendsto (fun k ↦ (q k : ℝ)) atTop (𝓝[≥] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim
          (fun k ↦ (hq1 k).le) (fun k ↦ (hq2 k).le))
        (Eventually.of_forall fun k ↦ (hq1 k).le)
    exact le_of_tendsto
      (((hF_rc x).tendsto.comp hq_lim).sub
        ((continuousWithinAt_empiricalCdfOfFintype_Ici y x).tendsto.comp hq_lim)).abs
      (Eventually.of_forall fun k ↦ le_csSup hbddQ ⟨q k, rfl⟩)
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    exact le_csSup hbddR ⟨(q : ℝ), rfl⟩

/-- Countable rational supremum reduction for `gtsKsStatistic`: by right-continuity of `cdf` and
density of `ℚ` in `ℝ`, `gtsKsStatistic` equals the supremum over `q : ℚ`. -/
theorem gtsKsStatistic_eq_sSup_rat (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ)
    {m : ℕ} [NeZero m] (y : Fin m → ℝ) :
    gtsKsStatistic μ βPos βNeg αPos αNeg lamPos lamNeg y =
      sSup (Set.range fun q : ℚ ↦
        |gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg q - empiricalCdfOfFintype y q|) := by
  rw [gtsKsStatistic_eq_kolmogorovSmirnovDist, kolmogorovSmirnovDist_eq_sSup_rat]
  rfl

/-- Grid/order-statistic approximation $d_m$ to the two-sided Kolmogorov--Smirnov statistic on a
grid $x_0, \dots, x_P$:
$$d_m = \max\Bigl(\sup_{0 \le j \le P} |F(x_j) - F_m(x_j)|,\;
\sup_{1 \le j \le P} |F(x_j) - F_m(x_{j-1})|\Bigr).$$ -/
def ksGridApprox (F : ℝ → ℝ) {m P : ℕ} [NeZero m] (y : Fin m → ℝ)
    (xGrid : Fin (P + 1) → ℝ) : ℝ :=
  max (sSup (Set.range fun j : Fin (P + 1) ↦ |F (xGrid j) - empiricalCdfOfFintype y (xGrid j)|))
    (if 0 < P then
      sSup (Set.range fun j : Fin P ↦
        |F (xGrid ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩) -
          empiricalCdfOfFintype y (xGrid ⟨j.1, Nat.lt_succ_of_lt j.2⟩)|)
    else 0)

/-- Definitional unfolding of `ksGridApprox`. -/
theorem ksGridApprox_def (F : ℝ → ℝ) {m P : ℕ} [NeZero m] (y : Fin m → ℝ)
    (xGrid : Fin (P + 1) → ℝ) :
    ksGridApprox F y xGrid =
      max (sSup (Set.range fun j : Fin (P + 1) ↦ |F (xGrid j) - empiricalCdfOfFintype y (xGrid j)|))
        (if 0 < P then
          sSup (Set.range fun j : Fin P ↦
            |F (xGrid ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩) -
              empiricalCdfOfFintype y (xGrid ⟨j.1, Nat.lt_succ_of_lt j.2⟩)|)
        else 0) := by rfl

/-- Cumulative probability mesh of a grid `xGrid : Fin (P + 1) → ℝ` with respect to `F : ℝ → ℝ`,
combining the left-tail mass `F(x_0)`, right-tail mass `1 - F(x_P)`, and maximum step increment
`sup_{0 ≤ j < P} (F(x_{j+1}) - F(x_j))`. -/
def ksGridMesh (F : ℝ → ℝ) {P : ℕ} (xGrid : Fin (P + 1) → ℝ) : ℝ :=
  max (max (F (xGrid 0)) (1 - F (xGrid (Fin.last P))))
    (if 0 < P then
      sSup (Set.range fun j : Fin P ↦
        F (xGrid ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩) -
          F (xGrid ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
    else 0)

/-- Definitional unfolding of `ksGridMesh`. -/
theorem ksGridMesh_def (F : ℝ → ℝ) {P : ℕ} (xGrid : Fin (P + 1) → ℝ) :
    ksGridMesh F xGrid =
      max (max (F (xGrid 0)) (1 - F (xGrid (Fin.last P))))
        (if 0 < P then
          sSup (Set.range fun j : Fin P ↦
            F (xGrid ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩) -
              F (xGrid ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
        else 0) := by rfl

private lemma le_sSup_finRange {ι : Type*} [Finite ι] (f : ι → ℝ) (i : ι) :
    f i ≤ sSup (Set.range f) :=
  le_csSup (Set.finite_range f).bddAbove ⟨i, rfl⟩

/-- Nonnegativity of `ksGridApprox`. -/
theorem ksGridApprox_nonneg (F : ℝ → ℝ) {m P : ℕ} [NeZero m] (y : Fin m → ℝ)
    (xGrid : Fin (P + 1) → ℝ) :
    0 ≤ ksGridApprox F y xGrid := by
  rw [ksGridApprox_def]
  exact ((abs_nonneg _).trans
    (le_sSup_finRange (fun j : Fin (P + 1) ↦ |F (xGrid j) - empiricalCdfOfFintype y (xGrid j)|)
      0)).trans (le_max_left _ _)

/-- Nonnegativity of `ksGridMesh` whenever `F` takes values in `[0, 1]`. -/
theorem ksGridMesh_nonneg {F : ℝ → ℝ} (hF_bounds : ∀ x : ℝ, 0 ≤ F x ∧ F x ≤ 1)
    {P : ℕ} (xGrid : Fin (P + 1) → ℝ) :
    0 ≤ ksGridMesh F xGrid := by
  rw [ksGridMesh_def]
  exact ((hF_bounds (xGrid 0)).1.trans (le_max_left _ _)).trans (le_max_left _ _)

private lemma ksGridApprox_diag_le {F : ℝ → ℝ} {m P : ℕ} [NeZero m] {y : Fin m → ℝ}
    {xGrid : Fin (P + 1) → ℝ} (j : Fin (P + 1)) :
    |F (xGrid j) - empiricalCdfOfFintype y (xGrid j)| ≤ ksGridApprox F y xGrid := by
  rw [ksGridApprox_def]
  exact (le_sSup_finRange
    (fun k : Fin (P + 1) ↦ |F (xGrid k) - empiricalCdfOfFintype y (xGrid k)|) j).trans
    (le_max_left _ _)

private lemma ksGridApprox_step_le {F : ℝ → ℝ} {m P : ℕ} [NeZero m] {y : Fin m → ℝ}
    {xGrid : Fin (P + 1) → ℝ} (j : Fin P) :
    |F (xGrid ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩) -
      empiricalCdfOfFintype y (xGrid ⟨j.1, Nat.lt_succ_of_lt j.2⟩)| ≤ ksGridApprox F y xGrid := by
  have hP : 0 < P := Nat.zero_lt_of_lt j.2
  rw [ksGridApprox_def]
  split_ifs
  exact (le_sSup_finRange (fun k : Fin P ↦
    |F (xGrid ⟨k.1 + 1, Nat.add_lt_add_right k.2 1⟩) -
      empiricalCdfOfFintype y (xGrid ⟨k.1, Nat.lt_succ_of_lt k.2⟩)|) j).trans (le_max_right _ _)

private lemma ksGridMesh_step_le {F : ℝ → ℝ} {P : ℕ} {xGrid : Fin (P + 1) → ℝ} (j : Fin P) :
    F (xGrid ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩) -
      F (xGrid ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ≤ ksGridMesh F xGrid := by
  have hP : 0 < P := Nat.zero_lt_of_lt j.2
  rw [ksGridMesh_def]
  split_ifs
  exact (le_sSup_finRange (fun k : Fin P ↦
    F (xGrid ⟨k.1 + 1, Nat.add_lt_add_right k.2 1⟩) -
      F (xGrid ⟨k.1, Nat.lt_succ_of_lt k.2⟩)) j).trans (le_max_right _ _)

private lemma exists_grid_bracket {P : ℕ} {xGrid : Fin (P + 1) → ℝ} {x : ℝ}
    (hx_lo : xGrid 0 ≤ x) (hx_hi : x < xGrid (Fin.last P)) :
    ∃ j : Fin P, xGrid ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ≤ x ∧
      x < xGrid ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩ := by
  classical
  let S : Finset (Fin (P + 1)) := Finset.univ.filter fun k : Fin (P + 1) ↦ xGrid k ≤ x
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hx_lo⟩⟩
  let k := S.max' hS_ne
  have hk_le_x : xGrid k ≤ x := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hk_lt_last : k ≠ Fin.last P := fun heq ↦ not_lt_of_ge (heq ▸ hk_le_x) hx_hi
  have hk_lt : k.1 < P :=
    lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) fun h ↦ hk_lt_last (Fin.ext (by simpa using h))
  refine ⟨⟨k.1, hk_lt⟩, hk_le_x, ?_⟩
  by_contra hnot
  push Not at hnot
  have hle : ⟨k.1 + 1, Nat.add_lt_add_right hk_lt 1⟩ ≤ k :=
    Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
  change k.1 + 1 ≤ k.1 at hle
  omega

/-- **General grid approximation bound for the Kolmogorov--Smirnov statistic**: for any monotone
`F : ℝ → ℝ` with values in `[0, 1]`, any nonempty sample `y : Fin m → ℝ`, and any monotone grid
`xGrid : Fin (P + 1) → ℝ`, the grid approximation `ksGridApprox F y xGrid` differs from
`ksStatistic F y` by at most `ksGridMesh F xGrid`. -/
theorem abs_ksStatistic_sub_ksGridApprox_le {F : ℝ → ℝ} (hF_mono : Monotone F)
    (hF_bounds : ∀ x : ℝ, 0 ≤ F x ∧ F x ≤ 1) {m P : ℕ} [NeZero m] (y : Fin m → ℝ)
    {xGrid : Fin (P + 1) → ℝ} (hGrid : Monotone xGrid) :
    |ksStatistic F y - ksGridApprox F y xGrid| ≤ ksGridMesh F xGrid := by
  let Fm : ℝ → ℝ := empiricalCdfOfFintype y
  have hFm_mono : Monotone Fm := monotone_empiricalCdfOfFintype y
  have hmesh_nn : 0 ≤ ksGridMesh F xGrid := ksGridMesh_nonneg hF_bounds xGrid
  have hleft_mesh : F (xGrid 0) ≤ ksGridMesh F xGrid := (le_max_left _ _).trans (le_max_left _ _)
  have hright_mesh : 1 - F (xGrid (Fin.last P)) ≤ ksGridMesh F xGrid :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ |F x - Fm x|) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; exact abs_cdf_sub_le_one hF_bounds y x⟩
  have h_le_stat : ksGridApprox F y xGrid ≤ ksStatistic F y + ksGridMesh F xGrid := by
    rw [ksGridApprox_def]
    refine max_le (csSup_le (Set.range_nonempty _) ?_) ?_
    · rintro _ ⟨j, rfl⟩
      exact (le_csSup hbdd ⟨xGrid j, rfl⟩).trans (le_add_of_nonneg_right hmesh_nn)
    · split_ifs with hP
      · refine csSup_le ⟨|F (xGrid ⟨1, Nat.add_lt_add_right hP 1⟩) -
            Fm (xGrid ⟨0, Nat.lt_succ_of_lt hP⟩)|, ⟨⟨0, hP⟩, rfl⟩⟩ ?_
        rintro _ ⟨j, rfl⟩
        let a := xGrid ⟨j.1, Nat.lt_succ_of_lt j.2⟩
        let b := xGrid ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩
        change |F b - Fm a| ≤ ksStatistic F y + ksGridMesh F xGrid
        have hstep_nn : 0 ≤ F b - F a :=
          sub_nonneg.mpr (hF_mono (hGrid (Fin.mk_le_mk.mpr (Nat.le_succ j.1))))
        have htri : |F b - Fm a| ≤ F b - F a + |F a - Fm a| := by
          simpa [abs_of_nonneg hstep_nn] using abs_add_le (F b - F a) (F a - Fm a)
        have hmesh_j : F b - F a ≤ ksGridMesh F xGrid :=
          ksGridMesh_step_le (F := F) (xGrid := xGrid) j
        have hdiag_a : |F a - Fm a| ≤ ksStatistic F y := le_csSup hbdd ⟨a, rfl⟩
        linarith
      · linarith [ksStatistic_nonneg F y]
  have h_stat_le : ksStatistic F y ≤ ksGridApprox F y xGrid + ksGridMesh F xGrid := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    rcases le_or_gt x (xGrid 0) with hx0 | hx0
    · have hdiff := (abs_le.mp (ksGridApprox_diag_le (F := F) (y := y) (xGrid := xGrid) 0)).1
      exact abs_le.mpr
        ⟨by linarith [hFm_mono hx0, (hF_bounds x).1, hdiff, hleft_mesh],
         by linarith [(hF_mono hx0).trans hleft_mesh, empiricalCdfOfFintype_nonneg y x,
           ksGridApprox_nonneg F y xGrid]⟩
    · rcases le_or_gt (xGrid (Fin.last P)) x with hxp | hxp
      · have hdiff := (abs_le.mp
          (ksGridApprox_diag_le (F := F) (y := y) (xGrid := xGrid) (Fin.last P))).2
        exact abs_le.mpr
          ⟨by linarith [empiricalCdfOfFintype_le_one y x, hF_mono hxp, hright_mesh,
             ksGridApprox_nonneg F y xGrid],
           by linarith [(hF_bounds x).2, hFm_mono hxp, hdiff, hright_mesh]⟩
      · obtain ⟨j, hja, hxb⟩ := exists_grid_bracket hx0.le hxp
        have hstep := (abs_le.mp (ksGridApprox_step_le (F := F) (y := y) (xGrid := xGrid) j)).2
        have hdiag := (abs_le.mp (ksGridApprox_diag_le (F := F) (y := y) (xGrid := xGrid)
          ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩)).1
        exact abs_le.mpr
          ⟨by linarith [hFm_mono hxb.le, hF_mono hja, hdiag,
             ksGridMesh_step_le (F := F) (xGrid := xGrid) j],
           by linarith [hF_mono hxb.le, hFm_mono hja, hstep, hmesh_nn]⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Grid approximation bound specialized to `gtsKsStatistic` and `gtsCdf`. -/
theorem gtsKsStatistic_sub_ksGridApprox_le (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ)
    {m P : ℕ} [NeZero m] (y : Fin m → ℝ) {xGrid : Fin (P + 1) → ℝ} (hGrid : Monotone xGrid) :
    |gtsKsStatistic μ βPos βNeg αPos αNeg lamPos lamNeg y -
      ksGridApprox (gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg) y xGrid| ≤
      ksGridMesh (gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg) xGrid :=
  abs_ksStatistic_sub_ksGridApprox_le (monotone_gtsCdf _ _ _ _ _ _ _)
    (fun x ↦ ⟨gtsCdf_nonneg _ _ _ _ _ _ _ x, gtsCdf_le_one _ _ _ _ _ _ _ x⟩) y hGrid

private lemma empiricalCdfOfFintype_eq_on_grid_interval {m P : ℕ} [NeZero m]
    {y : Fin m → ℝ} {xGrid : Fin (P + 1) → ℝ} (hGrid : Monotone xGrid)
    (hres : ∀ i : Fin m, ∃ k : Fin (P + 1), xGrid k = y i)
    (j : Fin P) {x : ℝ} (hxa : xGrid ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ≤ x)
    (hxb : x < xGrid ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩) :
    empiricalCdfOfFintype y x =
      empiricalCdfOfFintype y (xGrid ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
  let a := xGrid ⟨j.1, Nat.lt_succ_of_lt j.2⟩
  let b := xGrid ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩
  simp_rw [empiricalCdfOfFintype_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiff : y i ≤ x ↔ y i ≤ a := by
    refine ⟨fun hyx ↦ ?_, fun hya ↦ hya.trans hxa⟩
    obtain ⟨k, hk⟩ := hres i
    have hlt_b : xGrid k < b := hk.symm ▸ hyx.trans_lt hxb
    have hk_lt : k < ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩ := by
      by_contra hnot; push Not at hnot; exact not_le_of_gt hlt_b (hGrid hnot)
    have hk_le : k ≤ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
      change k.1 ≤ j.1; change k.1 < j.1 + 1 at hk_lt; omega
    rw [← hk]; exact hGrid hk_le
  by_cases hya : y i ≤ a
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr (hiff.mpr hya)),
      Set.indicator_of_mem (Set.mem_Iic.mpr hya)]
  · rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr fun h ↦ hya (hiff.mp h)),
      Set.indicator_of_notMem (Set.mem_Iic.not.mpr hya)]

/-- **Exact sample-resolving grid identity for the Kolmogorov--Smirnov statistic**: whenever `F` is
continuous, monotone, and `[0, 1]`-valued, `xGrid : Fin (P + 1) → ℝ` is monotone, all sample
points lie in `(xGrid 0, xGrid (Fin.last P)]`, and every sample point belongs to the grid,
`ksStatistic F y` equals `ksGridApprox F y xGrid` identically. -/
theorem ksStatistic_eq_ksGridApprox {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF_mono : Monotone F) (hF_bounds : ∀ x : ℝ, 0 ≤ F x ∧ F x ≤ 1)
    {m P : ℕ} [NeZero m] (y : Fin m → ℝ) {xGrid : Fin (P + 1) → ℝ} (hGrid : Monotone xGrid)
    (hmin : ∀ i : Fin m, xGrid 0 < y i) (hmax : ∀ i : Fin m, y i ≤ xGrid (Fin.last P))
    (hres : ∀ i : Fin m, ∃ j : Fin (P + 1), xGrid j = y i) :
    ksStatistic F y = ksGridApprox F y xGrid := by
  let Fm : ℝ → ℝ := empiricalCdfOfFintype y
  have hbdd : BddAbove (Set.range fun x : ℝ ↦ |F x - Fm x|) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; exact abs_cdf_sub_le_one hF_bounds y x⟩
  have hFm_min : ∀ x : ℝ, x ≤ xGrid 0 → Fm x = 0 := fun x hx ↦ by
    simp only [Fm, empiricalCdfOfFintype_apply]
    rw [Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem
      (Set.mem_Iic.not.mpr (not_le.mpr (hx.trans_lt (hmin i)))) _, mul_zero]
  have hFm_max : ∀ x : ℝ, xGrid (Fin.last P) ≤ x → Fm x = 1 := fun x hx ↦ by
    simp only [Fm, empiricalCdfOfFintype_apply]
    rw [Finset.sum_congr rfl fun i _ ↦ by
        rw [Set.indicator_of_mem (Set.mem_Iic.mpr ((hmax i).trans hx)), Pi.one_apply],
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have h_le : ksGridApprox F y xGrid ≤ ksStatistic F y := by
    rw [ksGridApprox_def]
    refine max_le (csSup_le (Set.range_nonempty _) ?_) ?_
    · rintro _ ⟨j, rfl⟩; exact le_csSup hbdd ⟨xGrid j, rfl⟩
    · split_ifs with hP
      · refine csSup_le ⟨|F (xGrid ⟨1, Nat.add_lt_add_right hP 1⟩) -
            Fm (xGrid ⟨0, Nat.lt_succ_of_lt hP⟩)|, ⟨⟨0, hP⟩, rfl⟩⟩ ?_
        rintro _ ⟨j, rfl⟩
        dsimp only
        let a := xGrid ⟨j.1, Nat.lt_succ_of_lt j.2⟩
        let b := xGrid ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩
        rcases eq_or_lt_of_le (hGrid (Fin.mk_le_mk.mpr (Nat.le_succ j.1))) with hab | hab
        · have hab' : a = b := hab
          change |F b - Fm a| ≤ ksStatistic F y
          rw [← hab']
          exact le_csSup hbdd ⟨a, rfl⟩
        · have hlim : Tendsto (fun x : ℝ ↦ |F x - Fm a|) (𝓝[<] b) (𝓝 |F b - Fm a|) :=
            ((hF_cont.tendsto b).mono_left nhdsWithin_le_nhds |>.sub tendsto_const_nhds).abs
          have hev : ∀ᶠ x : ℝ in 𝓝[<] b, |F x - Fm a| ≤ ksStatistic F y := by
            filter_upwards [Ico_mem_nhdsLT hab] with x hx
            simp only [Fm, a]
            rw [(empiricalCdfOfFintype_eq_on_grid_interval hGrid hres j hx.1 hx.2).symm]
            exact le_csSup hbdd ⟨x, rfl⟩
          exact le_of_tendsto hlim hev
      · exact ksStatistic_nonneg F y
  have h_ge : ksStatistic F y ≤ ksGridApprox F y xGrid := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    change |F x - Fm x| ≤ ksGridApprox F y xGrid
    rcases lt_or_ge x (xGrid 0) with hx0 | hx0
    · have h0 : F (xGrid 0) - Fm (xGrid 0) ≤ ksGridApprox F y xGrid :=
        (abs_le.mp (ksGridApprox_diag_le (F := F) (y := y) (xGrid := xGrid) 0)).2
      rw [hFm_min x hx0.le, sub_zero, abs_of_nonneg (hF_bounds x).1]
      rw [hFm_min (xGrid 0) le_rfl, sub_zero] at h0
      exact (hF_mono hx0.le).trans h0
    · rcases le_or_gt (xGrid (Fin.last P)) x with hxp | hxp
      · have hp : -ksGridApprox F y xGrid ≤ F (xGrid (Fin.last P)) - Fm (xGrid (Fin.last P)) :=
          (abs_le.mp (ksGridApprox_diag_le (F := F) (y := y) (xGrid := xGrid) (Fin.last P))).1
        rw [hFm_max x hxp, abs_sub_comm, abs_of_nonneg (by linarith [(hF_bounds x).2])]
        rw [hFm_max (xGrid (Fin.last P)) le_rfl] at hp
        linarith [hF_mono hxp]
      · obtain ⟨j, hja, hxb⟩ := exists_grid_bracket hx0 hxp
        simp only [Fm]
        rw [empiricalCdfOfFintype_eq_on_grid_interval hGrid hres j hja hxb]
        have hstep := (abs_le.mp (ksGridApprox_step_le (F := F) (y := y) (xGrid := xGrid) j)).2
        have hdiag := (abs_le.mp (ksGridApprox_diag_le (F := F) (y := y) (xGrid := xGrid)
          ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).1
        exact abs_le.mpr ⟨by linarith [hF_mono hja], by linarith [hF_mono hxb.le]⟩
  exact le_antisymm h_ge h_le

/-- Exact sample-resolving grid identity for `gtsKsStatistic` whenever `(0 < β₊ ∧ 0 < α₊) ∨
(0 < β₋ ∧ 0 < α₋)` in the finite-variation regime. -/
theorem gtsKsStatistic_eq_ksGridApprox (μ : ℝ) {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hact : (0 < βPos ∧ 0 < αPos) ∨ (0 < βNeg ∧ 0 < αNeg))
    {m P : ℕ} [NeZero m] (y : Fin m → ℝ) {xGrid : Fin (P + 1) → ℝ} (hGrid : Monotone xGrid)
    (hmin : ∀ i : Fin m, xGrid 0 < y i) (hmax : ∀ i : Fin m, y i ≤ xGrid (Fin.last P))
    (hres : ∀ i : Fin m, ∃ j : Fin (P + 1), xGrid j = y i) :
    gtsKsStatistic μ βPos βNeg αPos αNeg lamPos lamNeg y =
      ksGridApprox (gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg) y xGrid :=
  ksStatistic_eq_ksGridApprox
    (continuous_gtsCdf μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hact)
    (monotone_gtsCdf μ βPos βNeg αPos αNeg lamPos lamNeg)
    (fun x ↦ ⟨gtsCdf_nonneg _ _ _ _ _ _ _ x, gtsCdf_le_one _ _ _ _ _ _ _ x⟩)
    y hGrid hmin hmax hres

/-- Exact sample-resolving grid identity for `p.ksStatistic` on any `p : GTSParams` with at
least one infinite-activity side. -/
theorem GTSParams.ksStatistic_eq_ksGridApprox (p : GTSParams)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg))
    {m P : ℕ} [NeZero m] (y : Fin m → ℝ) {xGrid : Fin (P + 1) → ℝ} (hGrid : Monotone xGrid)
    (hmin : ∀ i : Fin m, xGrid 0 < y i) (hmax : ∀ i : Fin m, y i ≤ xGrid (Fin.last P))
    (hres : ∀ i : Fin m, ∃ j : Fin (P + 1), xGrid j = y i) :
    p.ksStatistic y = ksGridApprox p.cdf y xGrid := by
  rw [GTSParams.ksStatistic_def, show p.cdf = _ from funext p.cdf_eq_gtsCdf]
  exact gtsKsStatistic_eq_ksGridApprox p.μ p.βPos_lt_one p.βNeg_lt_one p.αPos_nonneg p.αNeg_nonneg
    p.lamPos_pos p.lamNeg_pos hact y hGrid hmin hmax hres
end KolmogorovSmirnov

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/
section Witnesses
private def sampleWitness : Fin 4 → ℝ := ![-1.2, -0.3, 0.2, 0.9]
private def gridWitness : Fin 5 → ℝ := ![-2.0, -1.2, -0.3, 0.2, 0.9]

private lemma gts_full_pipeline_of_act (p : GTSParams)
    (hact : (0 < p.βPos ∧ 0 < p.αPos) ∨ (0 < p.βNeg ∧ 0 < p.αNeg)) :
    IsProbabilityMeasure p.measure ∧
      p.measure = volume.withDensity (fun x ↦ ENNReal.ofReal (p.density x)) ∧
      Continuous p.density ∧ (∃ M : ℝ, ∀ x : ℝ, 0 ≤ p.density x ∧ p.density x ≤ M) ∧
      Continuous p.cdf ∧ (∀ x : ℝ, HasDerivAt p.cdf (p.density x) x) ∧
      (∀ x : ℝ, Tendsto (fun R : ℝ ↦ (2 * Real.pi)⁻¹ *
          (∫ u in (-R)..R, gilPelaezIntegrand (charFun p.measure) x u) + 1 / 2)
        atTop (𝓝 (p.cdf x))) ∧
      p.ksStatistic sampleWitness = ksGridApprox p.cdf sampleWitness gridWitness := by
  obtain ⟨_, hwith, hcont, hbd⟩ := p.hasPDF hact
  exact ⟨inferInstance, hwith, hcont, hbd, p.continuous_cdf hact, p.hasDerivAt_cdf hact,
    p.cdf_eq_gilPelaez hact, p.ksStatistic_eq_ksGridApprox hact sampleWitness
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [gridWitness] <;> norm_num)
      (fun i ↦ by fin_cases i <;> simp [gridWitness, sampleWitness] <;> norm_num)
      (fun i ↦ by fin_cases i <;> simp [gridWitness, sampleWitness] <;> norm_num)
      (fun i ↦ ⟨⟨i.1 + 1, by omega⟩, by fin_cases i <;> simp [gridWitness, sampleWitness]⟩)⟩

/-- **Joint intended-domain non-vacuity witness** on `GTSParams.symmetricHalf` and
`GTSParams.spyFit`: simultaneously establishes probability-measure normalization, continuous
bounded Fourier-inversion density (`gtsDensity`), continuous differentiable CDF (`gtsCdf`),
Gil-Pelaez Fourier CDF inversion convergence, and exact Kolmogorov--Smirnov grid evaluation on a
non-degenerate sample. -/
theorem witness_gts_full_pipeline :
    let y : Fin 4 → ℝ := ![-1.2, -0.3, 0.2, 0.9]
    let xGrid : Fin 5 → ℝ := ![-2.0, -1.2, -0.3, 0.2, 0.9]
    let P_prop (p : GTSParams) : Prop :=
      IsProbabilityMeasure p.measure ∧
        p.measure = volume.withDensity (fun x ↦ ENNReal.ofReal (p.density x)) ∧
        Continuous p.density ∧ (∃ M : ℝ, ∀ x : ℝ, 0 ≤ p.density x ∧ p.density x ≤ M) ∧
        Continuous p.cdf ∧ (∀ x : ℝ, HasDerivAt p.cdf (p.density x) x) ∧
        (∀ x : ℝ, Tendsto (fun R : ℝ ↦ (2 * Real.pi)⁻¹ *
            (∫ u in (-R)..R, gilPelaezIntegrand (charFun p.measure) x u) + 1 / 2)
          atTop (𝓝 (p.cdf x))) ∧
        p.ksStatistic y = ksGridApprox p.cdf y xGrid
    P_prop GTSParams.symmetricHalf ∧ P_prop GTSParams.spyFit :=
  ⟨gts_full_pipeline_of_act GTSParams.symmetricHalf (Or.inl ⟨by norm_num, by norm_num⟩),
   gts_full_pipeline_of_act GTSParams.spyFit
     (Or.inl ⟨(by norm_num : (0 : ℝ) < 0.5235145), (by norm_num : (0 : ℝ) < 0.6365290)⟩)⟩
end Witnesses
end Papers.arxiv_2205_00586
