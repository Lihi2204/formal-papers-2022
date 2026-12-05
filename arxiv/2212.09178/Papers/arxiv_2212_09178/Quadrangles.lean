module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Support
   Vector Regression: Risk Quadrangle Framework", arXiv:2212.09178 (v1),
   https://arxiv.org/abs/2212.09178v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2212_09178.Defs

import PaperLib.Data.EReal.Lattice
import PaperLib.Optimization.Minimax.SionMinimax
import PaperLib.Probability.Decision.DisutilityRisk
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Order.Compact
import TauCeti.Data.EReal.Operations
import TauCeti.Probability.Quantile.Map

/-!
# Risk Quadrangles, CVaR Norm Quadrangle, and Quantile Symmetric Average Quadrangle

Formalizes Section 3 and Appendices A.1–A.2 of Anton Malandii and Stan Uryasev, *Support Vector
Regression: Risk Quadrangle Framework* (`arXiv:2212.09178v1`), under standard Lean axioms.

## Main declarations

* `rvLowerQuantileEReal_of_Ioo`, `rvQuantileInterval_eq_Icc`, `quantileSetAdd_Icc`,
  `quantileSetScale_Icc_of_nonneg`, `tendsto_rvSuperquantileEReal_nhdsGT_zero`,
  `isLeast_range_rvRockafellarUryasev`, `argmin_rvRockafellarUryasev_eq_rvQuantileInterval`,
  `isGreatest_dual_rvExpectedShortfall`, `argmax_dual_rvExpectedShortfall`: quantiles, CVaR, and
  duality formulas (Section 3.1).
* `quadrangleTheorem_partA`–`quadrangleTheorem_partE`, `errata1_regret_aversity_counterexample`:
  Quadrangle Theorem and regret-aversity counterexample (Appendix A.1).
* `cvarNormDeviationReal_le_cvarNorm_sub`, `cvarNorm_sub_eq_cvarNormDeviationReal_iff`,
  `isRegularErrorMeasure_cvarNormError`, `isRegularRiskQuadrangle_cvarNorm`: CVaR Norm
  Quadrangle (Proposition 3.3).
* `vapnikErrorReal_sub_const_eq_of_nonneg`, `vapnikDeviation_sion_minimax`,
  `vapnikAlphaSet_nonempty`, `vapnikQuadrangle_of_mem_alphaSet`, `vapnikStatistic_eq_iUnion`,
  `errata2_vapnik_statistic_counterexample`, `not_isRegularErrorMeasure_vapnikError_of_pos`,
  `vapnikAlphaSet_eq_singleton_and_statistic_eq`: Quantile Symmetric Average Quadrangle and Sion
  minimax formula (Proposition 3.4, Remarks 1–3, Appendix A.2).

## Source correspondence & formalization notes

Corresponds to `main.tex` (`arXiv:2212.09178v1`): Section 3.1
(`\label{regular risk measure}`–`\label{dual superquantile remark}`), Section 3.2
(`\label{reg error measure}`–`\label{singleton remark}`), and Appendices A.1–A.2
(`\label{appendix1}`–`\label{proof of prop 3.4}`). See `Papers/arxiv_2212_09178/README.md`
(`## Formalization Notes`) for the discrepancies verified in
`errata1_regret_aversity_counterexample` and `errata2_vapnik_statistic_counterexample`.
-/

public section

namespace Papers.arxiv_2212_09178

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

section InternalHelpers
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma ereal_eq_of_coe_le_iff {a b : EReal}
    (h : ∀ z : ℝ, (z : EReal) ≤ a ↔ (z : EReal) ≤ b) : a = b := by
  have hle : ∀ u v : EReal, (∀ z : ℝ, (z : EReal) ≤ u → (z : EReal) ≤ v) → u ≤ v := by
    intro u v huv; induction u using EReal.rec with
    | bot => exact bot_le
    | coe r => exact huv r le_rfl
    | top => induction v using EReal.rec with
      | bot => exact absurd (huv 0 le_top) (by simp)
      | coe s => linarith [EReal.coe_le_coe_iff.mp (huv (s + 1) le_top)]
      | top => exact le_rfl
  exact le_antisymm (hle a b fun z hz ↦ (h z).mp hz) (hle b a fun z hz ↦ (h z).mpr hz)

private lemma ereal_eq_of_le_coe_iff {a b : EReal}
    (h : ∀ z : ℝ, a ≤ (z : EReal) ↔ b ≤ (z : EReal)) : a = b := by
  rw [← neg_inj]; refine ereal_eq_of_coe_le_iff fun z ↦ ?_
  have hz : ∀ x : EReal, (z : EReal) ≤ -x ↔ x ≤ ((-z : ℝ) : EReal) := fun x ↦ by
    rw [← neg_neg (z : EReal), EReal.neg_le_neg_iff, EReal.coe_neg]
  simpa only [hz] using h (-z)

private lemma coe_le_essInf_iff {P : Measure Ω} {X : Ω → ℝ} {z : ℝ} :
    (z : EReal) ≤ essInf (fun ω ↦ (X ω : EReal)) P ↔ ∀ᵐ ω ∂P, z ≤ X ω :=
  ⟨fun hz ↦ (ae_essInf_le (f := fun ω ↦ (X ω : EReal)) (μ := P)).mono fun _ hω ↦
      EReal.coe_le_coe_iff.mp (hz.trans hω),
   fun hz ↦ by rw [essInf_eq_sSup]; exact le_sSup (measure_mono_null
      (fun ω (hω : (X ω : EReal) < (z : EReal)) ↦ (EReal.coe_lt_coe_iff.mp hω).not_ge)
      (ae_iff.mp hz))⟩

private lemma essSup_le_coe_iff {P : Measure Ω} {X : Ω → ℝ} {z : ℝ} :
    essSup (fun ω ↦ (X ω : EReal)) P ≤ (z : EReal) ↔ ∀ᵐ ω ∂P, X ω ≤ z :=
  ⟨fun hz ↦ (ae_le_essSup (f := fun ω ↦ (X ω : EReal)) (μ := P)).mono fun _ hω ↦
      EReal.coe_le_coe_iff.mp (hω.trans hz),
   fun hz ↦ by rw [essSup_eq_sInf]; exact sInf_le (measure_mono_null
      (fun ω (hω : (z : EReal) < (X ω : EReal)) ↦ (EReal.coe_lt_coe_iff.mp hω).not_ge)
      (ae_iff.mp hz))⟩

private lemma essInf_map_eq {P : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X P) :
    essInf (fun x : ℝ ↦ (x : EReal)) (P.map X) = essInf (fun ω ↦ (X ω : EReal)) P :=
  ereal_eq_of_coe_le_iff fun _ ↦ by
    rw [coe_le_essInf_iff, coe_le_essInf_iff]; exact ae_map_iff hX measurableSet_Ici

private lemma essSup_map_eq {P : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X P) :
    essSup (fun x : ℝ ↦ (x : EReal)) (P.map X) = essSup (fun ω ↦ (X ω : EReal)) P :=
  ereal_eq_of_le_coe_iff fun _ ↦ by
    rw [essSup_le_coe_iff, essSup_le_coe_iff]; exact ae_map_iff hX measurableSet_Iic

private lemma isProb_map {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) : IsProbabilityMeasure (P.map X) :=
  (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›

private lemma integrable_id_map {P : Measure Ω} {X : Ω → ℝ} (hX : Integrable X P) :
    Integrable id (P.map X) :=
  (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX

private lemma lp_integrable {P : Measure Ω} [IsProbabilityMeasure P] (X : Lp ℝ 2 P) :
    Integrable (X : Ω → ℝ) P :=
  (Lp.memLp X).integrable one_le_two

private lemma norm_const_lp_two {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ) :
    ‖Lp.const 2 P c‖ = |c| := by
  have h := Lp.norm_const (p := (2 : ℝ≥0∞)) (μ := P) (c := c) (by norm_num)
  rwa [probReal_univ, Real.one_rpow, mul_one, Real.norm_eq_abs] at h

end InternalHelpers

section Section31QuantileAndCVaR
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Lower extended-real quantile never exceeds the upper extended-real quantile. -/
theorem rvLowerQuantileEReal_le_rvUpperQuantileEReal (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    rvLowerQuantileEReal P α X ≤ rvUpperQuantileEReal P α X := by
  rw [rvLowerQuantileEReal_apply, rvUpperQuantileEReal_apply]
  exact lowerQuantileEReal_le_upperQuantileEReal (P.map X) α

/-- For `α ∈ (0, 1)`, `rvLowerQuantileEReal P α X` equals `sSup {x | F_X(x) < α}` in `EReal`. -/
theorem rvLowerQuantileEReal_of_Ioo (P : Measure Ω) {α : ℝ} (hα : α ∈ Ioo 0 1) (X : Ω → ℝ) :
    rvLowerQuantileEReal P α X = ((sSup {x : ℝ | cdf (P.map X) x < α} : ℝ) : EReal) := by
  rw [rvLowerQuantileEReal_apply, lowerQuantileEReal_apply]
  split_ifs with h0 h1 <;> [exact absurd h0 (not_le_of_gt hα.1);
    rw [quantile_eq_sSup_lt_cdf (P.map X) hα]; exact absurd hα.2 h1]

/-- At `α = 0`, `rvLowerQuantileEReal P 0 X` equals the essential infimum of `X`. -/
theorem rvLowerQuantileEReal_zero_eq_essInf (P : Measure Ω) {X : Ω → ℝ} (hX : AEMeasurable X P) :
    rvLowerQuantileEReal P 0 X = essInf (fun ω ↦ (X ω : EReal)) P := by
  rw [rvLowerQuantileEReal_apply, lowerQuantileEReal_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; exact essInf_map_eq hX

/-- At `α = 1`, `rvUpperQuantileEReal P 1 X` equals the essential supremum of `X`. -/
theorem rvUpperQuantileEReal_one_eq_essSup (P : Measure Ω) {X : Ω → ℝ} (hX : AEMeasurable X P) :
    rvUpperQuantileEReal P 1 X = essSup (fun ω ↦ (X ω : EReal)) P := by
  rw [rvUpperQuantileEReal_apply, upperQuantileEReal_apply]
  split_ifs with h0 h1 <;> [exact absurd h0 (not_le_of_gt zero_lt_one);
    exact absurd h1 (lt_irrefl 1); exact essSup_map_eq hX]

/-- For `α ∈ (0, 1)`, `rvQuantileInterval P α X` is `[q_α^-(X), q_α^+(X)]`. -/
theorem rvQuantileInterval_eq_Icc (P : Measure Ω) {α : ℝ} (hα : α ∈ Ioo 0 1) (X : Ω → ℝ) :
    rvQuantileInterval P α X = Icc (rvValueAtRisk P α X) ((P.map X).upperQuantile α) := by
  rw [rvQuantileInterval_def, erealQuantileInterval_eq_Icc (P.map X) hα, rvValueAtRisk_apply,
    valueAtRisk_apply]

/-- When lower and upper finite quantiles coincide, `rvQuantileInterval` collapses to `{q}`. -/
theorem rvQuantileInterval_eq_singleton_of_eq (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) {q : ℝ}
    (hlo : rvLowerQuantileEReal P α X = (q : EReal))
    (hhi : rvUpperQuantileEReal P α X = (q : EReal)) :
    rvQuantileInterval P α X = {q} := by
  ext x
  rw [mem_rvQuantileInterval_iff, mem_erealQuantileInterval_iff, ← rvLowerQuantileEReal_apply,
    ← rvUpperQuantileEReal_apply, hlo, hhi, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff,
    mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Minkowski sum of two nonempty closed intervals `[a₁, b₁] + [a₂, b₂] = [a₁ + a₂, b₁ + b₂]`. -/
theorem quantileSetAdd_Icc {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    quantileSetAdd (Icc a₁ b₁) (Icc a₂ b₂) = Icc (a₁ + a₂) (b₁ + b₂) := by
  ext z; rw [mem_quantileSetAdd_iff, mem_Icc]
  refine ⟨fun ⟨_, ⟨_, _⟩, _, ⟨_, _⟩, _⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨_, _⟩ ↦ ⟨min b₁ (z - a₂), ⟨le_min h₁ (by linarith), min_le_left _ _⟩,
      z - min b₁ (z - a₂), ⟨by linarith [min_le_right b₁ (z - a₂)], ?_⟩, add_sub_cancel _ _⟩⟩
  rcases le_total b₁ (z - a₂) with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;> linarith

/-- Scaling a closed interval `[a, b]` by `c ≥ 0` yields `[c * a, c * b]`. -/
theorem quantileSetScale_Icc_of_nonneg {c a b : ℝ} (hc : 0 ≤ c) (hab : a ≤ b) :
    quantileSetScale c (Icc a b) = Icc (c * a) (c * b) := by
  ext z; rw [mem_quantileSetScale_iff, mem_Icc]
  rcases hc.eq_or_lt with rfl | hpos
  · simp only [zero_mul]
    exact ⟨fun ⟨w, _, hw⟩ ↦ ⟨hw.le, hw.ge⟩, fun _ ↦ ⟨a, ⟨le_rfl, hab⟩, by linarith⟩⟩
  · exact ⟨fun ⟨w, ⟨h1, h2⟩, hw⟩ ↦ hw ▸ ⟨mul_le_mul_of_nonneg_left h1 hpos.le,
        mul_le_mul_of_nonneg_left h2 hpos.le⟩,
      fun ⟨h1, h2⟩ ↦ ⟨z / c, ⟨(le_div_iff₀' hpos).mpr h1, (div_le_iff₀' hpos).mpr h2⟩,
        mul_div_cancel₀ z hpos.ne'⟩⟩

/-- Scaling a closed interval `[a, b]` by `c ≤ 0` yields `[c * b, c * a]`. -/
theorem quantileSetScale_Icc_of_nonpos {c a b : ℝ} (hc : c ≤ 0) (hab : a ≤ b) :
    quantileSetScale c (Icc a b) = Icc (c * b) (c * a) := by
  ext z; rw [mem_quantileSetScale_iff, mem_Icc]
  rcases hc.eq_or_lt with rfl | hneg
  · simp only [zero_mul]
    exact ⟨fun ⟨w, _, hw⟩ ↦ ⟨hw.le, hw.ge⟩, fun _ ↦ ⟨a, ⟨le_rfl, hab⟩, by linarith⟩⟩
  · have hpos : 0 < -c := neg_pos.mpr hneg
    refine ⟨fun ⟨w, ⟨h1, h2⟩, hw⟩ ↦ hw ▸ ⟨mul_le_mul_of_nonpos_left h2 hneg.le,
        mul_le_mul_of_nonpos_left h1 hneg.le⟩,
      fun ⟨h1, h2⟩ ↦ ⟨z / c, ⟨?_, ?_⟩, mul_div_cancel₀ z hneg.ne⟩⟩ <;>
    · rw [show z / c = (-z) / (-c) by ring]
      first | (rw [le_div_iff₀' hpos]; linarith) | (rw [div_le_iff₀' hpos]; linarith)

/-- Minkowski sum of two interior quantile intervals `q_{α₁}(X) + q_{α₂}(X)`. -/
theorem quantileSetAdd_rvQuantileInterval (P : Measure Ω) {α₁ α₂ : ℝ}
    (h₁ : α₁ ∈ Ioo 0 1) (h₂ : α₂ ∈ Ioo 0 1) (X : Ω → ℝ) :
    quantileSetAdd (rvQuantileInterval P α₁ X) (rvQuantileInterval P α₂ X) =
      Icc (rvValueAtRisk P α₁ X + rvValueAtRisk P α₂ X)
        ((P.map X).upperQuantile α₁ + (P.map X).upperQuantile α₂) := by
  rw [rvQuantileInterval_eq_Icc P h₁ X, rvQuantileInterval_eq_Icc P h₂ X]
  refine quantileSetAdd_Icc ?_ ?_ <;> rw [rvValueAtRisk_apply, valueAtRisk_apply]
  exacts [Measure.quantile_le_upperQuantile _ h₁.1 h₁.2,
    Measure.quantile_le_upperQuantile _ h₂.1 h₂.2]

/-- Scaling an interior quantile interval `q_α(X)` by `c ≥ 0`. -/
theorem quantileSetScale_rvQuantileInterval_of_nonneg (P : Measure Ω) {c α : ℝ}
    (hc : 0 ≤ c) (hα : α ∈ Ioo 0 1) (X : Ω → ℝ) :
    quantileSetScale c (rvQuantileInterval P α X) =
      Icc (c * rvValueAtRisk P α X) (c * (P.map X).upperQuantile α) := by
  rw [rvQuantileInterval_eq_Icc P hα X, rvValueAtRisk_apply, valueAtRisk_apply]
  exact quantileSetScale_Icc_of_nonneg hc (Measure.quantile_le_upperQuantile _ hα.1 hα.2)

/-- Scaling an interior quantile interval `q_α(X)` by `c ≤ 0`. -/
theorem quantileSetScale_rvQuantileInterval_of_nonpos (P : Measure Ω) {c α : ℝ}
    (hc : c ≤ 0) (hα : α ∈ Ioo 0 1) (X : Ω → ℝ) :
    quantileSetScale c (rvQuantileInterval P α X) =
      Icc (c * (P.map X).upperQuantile α) (c * rvValueAtRisk P α X) := by
  rw [rvQuantileInterval_eq_Icc P hα X, rvValueAtRisk_apply, valueAtRisk_apply]
  exact quantileSetScale_Icc_of_nonpos hc (Measure.quantile_le_upperQuantile _ hα.1 hα.2)

/-- For `α ∈ (0, 1)`, `rvSuperquantileEReal P α X` equals `(1 - α)⁻¹ ∫_α^1 q_β(X) dβ`. -/
theorem rvSuperquantileEReal_of_Ioo (P : Measure Ω) {α : ℝ} (hα : α ∈ Ioo 0 1) (X : Ω → ℝ) :
    rvSuperquantileEReal P α X =
      (((1 - α)⁻¹ * ∫ u in Ioo α 1, (P.map X).quantile u : ℝ) : EReal) := by
  rw [rvSuperquantileEReal_of_lt_one P hα.2 X, rvExpectedShortfall_apply, expectedShortfall_apply]

/-- At `α = 0`, `rvSuperquantileEReal P 0 X` equals the expectation `E[X]` for `X ∈ L¹(P)`. -/
theorem rvSuperquantileEReal_zero (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) :
    rvSuperquantileEReal P 0 X = ((∫ ω, X ω ∂P : ℝ) : EReal) := by
  have _ := isProb_map hX.aemeasurable
  rw [rvSuperquantileEReal_of_lt_one P zero_lt_one X, rvExpectedShortfall_apply,
    expectedShortfall_zero,
    integral_map hX.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id]

/-- Right-limit of `rvSuperquantileEReal P ε X` as `ε → 0⁺` equals `E[X]`. -/
theorem tendsto_rvSuperquantileEReal_nhdsGT_zero (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) :
    Tendsto (fun ε ↦ rvSuperquantileEReal P ε X) (𝓝[>] 0) (𝓝 ((∫ ω, X ω ∂P : ℝ) : EReal)) := by
  have _ := isProb_map hX.aemeasurable
  have htend : Tendsto (fun ε ↦ (rvExpectedShortfall P ε X : EReal)) (𝓝[>] 0)
      (𝓝 ((∫ ω, X ω ∂P : ℝ) : EReal)) := by
    simp_rw [rvExpectedShortfall_apply]
    rw [← integral_map hX.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id]
    exact ((EReal.continuous_coe_iff.mpr continuous_id).tendsto _).comp
      (tendsto_expectedShortfall_nhdsGT_zero (integrable_id_map hX))
  refine htend.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with ε hε
  exact (rvSuperquantileEReal_of_lt_one P hε X).symm

/-- At `α = 1`, `rvSuperquantileEReal P 1 X` equals `essSup X`. -/
theorem rvSuperquantileEReal_one (P : Measure Ω) (X : Ω → ℝ) :
    rvSuperquantileEReal P 1 X = essSup (fun ω ↦ (X ω : EReal)) P :=
  rvSuperquantileEReal_of_one_le P le_rfl X

private lemma rockafellarUryasevObj_map_eq {P : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X P) (α : ℝ) :
    rockafellarUryasevObj (P.map X) α =
      fun t : ℝ ↦ t + (1 - α)⁻¹ * ∫ ω, max (X ω - t) 0 ∂P := funext fun t ↦ by
  rw [rockafellarUryasevObj_apply,
    integral_map hX (Continuous.aestronglyMeasurable (by fun_prop))]

/-- **Theorem 3.1 (CVaR Optimization Formula, value)**: for `α ∈ (0, 1)` and integrable `X`,
`rvExpectedShortfall P α X` is the least value of `C ↦ C + (1 - α)⁻¹ E[(X - C)_+]`. -/
theorem isLeast_range_rvRockafellarUryasev (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    IsLeast (range (fun t : ℝ ↦ t + (1 - α)⁻¹ * ∫ ω, max (X ω - t) 0 ∂P))
      (rvExpectedShortfall P α X) := by
  have _ := isProb_map hX.aemeasurable
  simpa only [rockafellarUryasevObj_map_eq hX.aemeasurable α, rvExpectedShortfall_apply] using
    isLeast_range_rockafellarUryasevObj (integrable_id_map hX) hα

/-- **Theorem 3.1 (CVaR Optimization Formula, minimizer set)**: for `α ∈ (0, 1)` and integrable
`X`, the minimizer set of `C ↦ C + (1 - α)⁻¹ E[(X - C)_+]` equals `rvQuantileInterval P α X`. -/
theorem argmin_rvRockafellarUryasev_eq_rvQuantileInterval (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) {α : ℝ} (hα : α ∈ Ioo 0 1) :
    {c : ℝ | IsMinOn (fun t ↦ t + (1 - α)⁻¹ * ∫ ω, max (X ω - t) 0 ∂P) univ c} =
      rvQuantileInterval P α X := by
  have _ := isProb_map hX.aemeasurable
  rw [← rockafellarUryasevObj_map_eq hX.aemeasurable α, rvQuantileInterval_def]
  exact argmin_rockafellarUryasevObj_eq_erealQuantileInterval (integrable_id_map hX) hα

/-- **Remark (`\label{dual superquantile remark}`, concavity of `(1 - α) q̄_α(X)`)**:
`α ↦ (1 - α) * rvExpectedShortfall P α X` is concave on `[0, 1]`. -/
theorem concaveOn_one_sub_mul_rvExpectedShortfall (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) :
    ConcaveOn ℝ (Icc 0 1) (fun α ↦ (1 - α) * rvExpectedShortfall P α X) := by
  have _ := isProb_map hX.aemeasurable; simp_rw [rvExpectedShortfall_apply]
  exact concaveOn_one_sub_mul_expectedShortfall (integrable_id_map hX)

/-- **Theorem 3.2 (Dual CVaR Optimization Formula, value)**: for integrable `X` and `x : ℝ`,
`E[(X - x)_+]` is the greatest value of `α ↦ (1 - α) * (rvExpectedShortfall P α X - x)` over
`α ∈ [0, 1]`. -/
theorem isGreatest_dual_rvExpectedShortfall (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (x : ℝ) :
    IsGreatest ((fun α ↦ (1 - α) * (rvExpectedShortfall P α X - x)) '' Icc 0 1)
      (∫ ω, max (X ω - x) 0 ∂P) := by
  have _ := isProb_map hX.aemeasurable
  simpa only [rvExpectedShortfall_apply, integral_map hX.aemeasurable
      (f := fun y : ℝ ↦ max (y - x) 0) (Continuous.aestronglyMeasurable (by fun_prop))] using
    isGreatest_dual_expectedShortfall (integrable_id_map hX) x

/-- **Theorem 3.2 (Dual CVaR Optimization Formula, maximizer set)**: for integrable `X` and
`x : ℝ`, the maximizer set over `α ∈ [0, 1]` equals `[P(X < x), P(X ≤ x)]`. -/
theorem argmax_dual_rvExpectedShortfall (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (x : ℝ) :
    {α ∈ Icc 0 1 |
      IsMaxOn (fun β ↦ (1 - β) * (rvExpectedShortfall P β X - x)) (Icc 0 1) α} =
      Icc (P.real {ω | X ω < x}) (P.real {ω | X ω ≤ x}) := by
  have _ := isProb_map hX.aemeasurable
  have hlt : (P.map X).real (Iio x) = P.real {ω | X ω < x} := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Iio]; rfl
  have hle : cdf (P.map X) x = P.real {ω | X ω ≤ x} := by
    rw [cdf_eq_real, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Iic]; rfl
  simpa only [rvExpectedShortfall_apply, hlt, hle] using
    argmax_dual_expectedShortfall (integrable_id_map hX) x

end Section31QuantileAndCVaR

section AppendixA1QuadrangleTheory
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- **Quadrangle Theorem (Part (a))**: one-to-one expectation-shift correspondence between
regular risk measures `R` and regular deviation measures `D`. -/
theorem quadrangleTheorem_partA :
    (∀ R : Lp ℝ 2 P → EReal,
      IsRegularDeviationMeasure P (fun X ↦ R X - (l2Expectation P X : EReal)) ↔
        IsRegularRiskMeasure P R) ∧
      (∀ D : Lp ℝ 2 P → EReal,
        IsRegularRiskMeasure P (fun X ↦ (l2Expectation P X : EReal) + D X) ↔
          IsRegularDeviationMeasure P D) ∧
      (∀ R : Lp ℝ 2 P → EReal,
        IsPosHomogeneousLp (fun X ↦ R X - (l2Expectation P X : EReal)) ↔
          IsPosHomogeneousLp R) ∧
      (∀ R : Lp ℝ 2 P → EReal, IsRegularRiskMeasure P R →
        (Monotone R ↔ ∀ X : Lp ℝ 2 P, R X - (l2Expectation P X : EReal) ≤
          essSup (fun ω ↦ ((X : Ω → ℝ) ω : EReal)) P - (l2Expectation P X : EReal))) :=
  ⟨fun _ ↦ isRegularDeviationMeasure_sub_l2Expectation_iff P,
   fun _ ↦ isRegularRiskMeasure_add_l2Expectation_iff P,
   fun _ ↦ isPosHomogeneousLp_sub_l2Expectation_iff P,
   fun _ hR ↦ hR.monotone_iff_deviation_le_essSup_sub⟩

/-- **Quadrangle Theorem (Part (b))**: one-to-one expectation-shift correspondence between
regular regret measures `V` and regular error measures `E`. -/
theorem quadrangleTheorem_partB :
    (∀ V : Lp ℝ 2 P → EReal,
      IsRegularErrorMeasure P (fun X ↦ V X - (l2Expectation P X : EReal)) ↔
        IsRegularRegretMeasure P V) ∧
      (∀ E : Lp ℝ 2 P → EReal,
        IsRegularRegretMeasure P (fun X ↦ (l2Expectation P X : EReal) + E X) ↔
          IsRegularErrorMeasure P E) ∧
      (∀ V : Lp ℝ 2 P → EReal,
        IsPosHomogeneousLp (fun X ↦ V X - (l2Expectation P X : EReal)) ↔
          IsPosHomogeneousLp V) ∧
      (∀ V : Lp ℝ 2 P → EReal, IsRegularRegretMeasure P V →
        (Monotone V ↔ ∀ X : Lp ℝ 2 P, X ≤ 0 →
          V X - (l2Expectation P X : EReal) ≤ ((|l2Expectation P X| : ℝ) : EReal))) :=
  ⟨fun _ ↦ isRegularErrorMeasure_sub_l2Expectation_iff P,
   fun _ ↦ isRegularRegretMeasure_add_l2Expectation_iff P,
   fun _ ↦ isPosHomogeneousLp_sub_l2Expectation_iff P,
   fun _ hV ↦ hV.monotone_iff_error_le_abs_l2Expectation⟩

/-- **Quadrangle Theorem (Part (c))**: infimal projection `R(X) = ⨅ C, (C + V(X - C))` maps any
regular regret measure `V` to a regular risk measure. -/
theorem quadrangleTheorem_partC {V : Lp ℝ 2 P → EReal} (hV : IsRegularRegretMeasure P V) :
    IsRegularRiskMeasure P (quadrangleRiskOfRegret P V) ∧
      (IsPosHomogeneousLp V → IsPosHomogeneousLp (quadrangleRiskOfRegret P V)) ∧
      (Monotone V → Monotone (quadrangleRiskOfRegret P V)) :=
  ⟨hV.isRegularRiskMeasure_quadrangleRiskOfRegret, fun h ↦ h.quadrangleRiskOfRegret,
    hV.monotone_quadrangleRiskOfRegret⟩

/-- **Quadrangle Theorem (Part (d))**: infimal projection `D(X) = ⨅ C, E(X - C)` maps any
regular error measure `E` to a regular deviation measure. -/
theorem quadrangleTheorem_partD {E : Lp ℝ 2 P → EReal} (hE : IsRegularErrorMeasure P E) :
    IsRegularDeviationMeasure P (quadrangleDeviationOfError P E) ∧
      (IsPosHomogeneousLp E → IsPosHomogeneousLp (quadrangleDeviationOfError P E)) ∧
      ((∀ Z : Lp ℝ 2 P, Z ≤ 0 → E Z ≤ ((|l2Expectation P Z| : ℝ) : EReal)) →
        ∀ X : Lp ℝ 2 P, quadrangleDeviationOfError P E X ≤
          essSup (fun ω ↦ ((X : Ω → ℝ) ω : EReal)) P - (l2Expectation P X : EReal)) :=
  ⟨hE.isRegularDeviationMeasure_quadrangleDeviationOfError, fun h ↦ h.quadrangleDeviationOfError,
    hE.quadrangleDeviationOfError_le_essSup_sub⟩

/-- **Quadrangle Theorem (Part (e))**: every regular error measure `E` generates a complete
regular risk quadrangle `(R, D, V, E, S)` with interval statistic. -/
theorem quadrangleTheorem_partE {E : Lp ℝ 2 P → EReal} (hE : IsRegularErrorMeasure P E) :
    IsRegularRiskQuadrangle P
        (quadrangleRiskOfRegret P (fun X ↦ (l2Expectation P X : EReal) + E X))
        (quadrangleDeviationOfError P E)
        (fun X ↦ (l2Expectation P X : EReal) + E X) E (quadrangleStatistic P E) ∧
      (∀ X : Lp ℝ 2 P, (∃ c₀ : ℝ, E (X - Lp.const 2 P c₀) < ⊤) →
        ∃ a b : ℝ, a ≤ b ∧ quadrangleStatistic P E X = Icc a b) ∧
      (∀ X : Lp ℝ 2 P,
        quadrangleRegretStatistic P (fun Z ↦ (l2Expectation P Z : EReal) + E Z) X =
          quadrangleStatistic P E X) ∧
      (∀ (X : Lp ℝ 2 P) (c : ℝ),
        quadrangleStatistic P E (X + Lp.const 2 P c) =
          (· + c) '' quadrangleStatistic P E X) :=
  ⟨hE.isRegularRiskQuadrangle, fun _ h ↦ hE.exists_Icc_eq_quadrangleStatistic h,
    fun X ↦ quadrangleRegretStatistic_eq_quadrangleStatistic (fun _ ↦ rfl) X,
    fun X c ↦ quadrangleStatistic_add_const E X c⟩

/-- **Errata 1 Counterexample (`main.tex:1344`, Definition A.1 `(V4)`)**: on `Bool` under the
uniform probability measure, `V(X) = E[X] + ‖X - E[X]‖_{L^2}` satisfies `V(0) = 0`, convexity,
closed real sublevel sets, and strict aversity `E[X] < V(X)` for all non-constant `X`, yet
`E(X) = V(X) - E[X]` fails `IsRegularErrorMeasure` because `E(1) = 0` for `1 ≠ 0`. -/
theorem errata1_regret_aversity_counterexample :
    let P : Measure Bool := uniformOn (univ : Set Bool)
    let _ : IsProbabilityMeasure P := isProbabilityMeasure_uniformOn finite_univ univ_nonempty
    let V : Lp ℝ 2 P → EReal := fun X ↦
      ((l2Expectation P X + ‖X - Lp.const 2 P (l2Expectation P X)‖ : ℝ) : EReal)
    let E : Lp ℝ 2 P → EReal := fun X ↦ V X - (l2Expectation P X : EReal)
    V 0 = 0 ∧
      (∀ (X Y : Lp ℝ 2 P) {t : ℝ}, t ∈ Icc 0 1 →
        V (t • X + (1 - t) • Y) ≤ (t : EReal) * V X + ((1 - t : ℝ) : EReal) * V Y) ∧
      (∀ c : ℝ, IsClosed {X : Lp ℝ 2 P | V X ≤ (c : EReal)}) ∧
      (∀ X : Lp ℝ 2 P, (∀ c : ℝ, X ≠ Lp.const 2 P c) → (l2Expectation P X : EReal) < V X) ∧
      Lp.const 2 P (1 : ℝ) ≠ 0 ∧ E (Lp.const 2 P (1 : ℝ)) = 0 ∧ ¬ IsRegularErrorMeasure P E := by
  let P : Measure Bool := uniformOn (univ : Set Bool)
  let hP : IsProbabilityMeasure P := isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  let V : Lp ℝ 2 P → EReal := fun X ↦
    ((l2Expectation P X + ‖X - Lp.const 2 P (l2Expectation P X)‖ : ℝ) : EReal)
  let E : Lp ℝ 2 P → EReal := fun X ↦ V X - (l2Expectation P X : EReal)
  have hV0 : V 0 = 0 := by simp [V, (Lp.const 2 P).map_zero]
  have hVconv : ∀ (X Y : Lp ℝ 2 P) {t : ℝ}, t ∈ Icc 0 1 →
      V (t • X + (1 - t) • Y) ≤ (t : EReal) * V X + ((1 - t : ℝ) : EReal) * V Y := by
    intro X Y t ht; dsimp only [V]; norm_cast
    have hsplit : (t • X + (1 - t) • Y) - Lp.const 2 P (l2Expectation P (t • X + (1 - t) • Y)) =
        t • (X - Lp.const 2 P (l2Expectation P X)) +
          (1 - t) • (Y - Lp.const 2 P (l2Expectation P Y)) := by
      rw [l2Expectation_add, l2Expectation_smul, l2Expectation_smul]
      simp_rw [← smul_eq_mul, ← Lp.constₗ_apply (p := 2) (μ := P) ℝ]
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub]; abel
    have hnorm : ‖(t • X + (1 - t) • Y) - Lp.const 2 P (l2Expectation P (t • X + (1 - t) • Y))‖ ≤
        t * ‖X - Lp.const 2 P (l2Expectation P X)‖ +
          (1 - t) * ‖Y - Lp.const 2 P (l2Expectation P Y)‖ := by
      rw [hsplit]; exact (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
          Real.norm_of_nonneg (sub_nonneg.mpr ht.2)])
    rw [l2Expectation_add, l2Expectation_smul, l2Expectation_smul] at hnorm ⊢; linarith
  have h1ne : Lp.const 2 P (1 : ℝ) ≠ 0 := fun h0 ↦ by
    have hn : ‖Lp.const 2 P (1 : ℝ)‖ = 0 := by rw [h0, norm_zero]
    rw [norm_const_lp_two, abs_one] at hn; exact one_ne_zero hn
  have hE1 : E (Lp.const 2 P (1 : ℝ)) = 0 := by
    dsimp only [E, V]; rw [l2Expectation_const, sub_self, norm_zero, add_zero,
      EReal.sub_self (EReal.coe_ne_top _) (EReal.coe_ne_bot _)]
  refine ⟨hV0, hVconv, fun c ↦
      isClosed_le (EReal.continuous_coe_iff.mpr ((continuous_l2Expectation P).add
        ((continuous_id.sub ((Lp.constL 2 P ℝ).continuous.comp
          (continuous_l2Expectation P))).norm))) continuous_const,
    fun X hX ↦ by dsimp only [V]; rw [EReal.coe_lt_coe_iff]; linarith
      [norm_pos_iff.mpr (sub_ne_zero.mpr (hX (l2Expectation P X)))],
    h1ne, hE1, fun hreg ↦ ?_⟩
  have hpos := (isRegularErrorMeasure_iff.mp hreg).2.2.2 (Lp.const 2 P (1 : ℝ)) h1ne
  change 0 < E (Lp.const 2 P (1 : ℝ)) at hpos; rw [hE1] at hpos; exact lt_irrefl 0 hpos

end AppendixA1QuadrangleTheory

section Section32CVaRNormQuadrangle
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma coeFn_sub_lp_const (P : Measure Ω) [IsProbabilityMeasure P] (X : Lp ℝ 2 P)
    (c : ℝ) : ((X - Lp.const 2 P c : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω ↦ X ω - c := by
  filter_upwards [Lp.coeFn_sub X (Lp.const 2 P c), Lp.coeFn_const 2 P c] with ω hsub hc
  rw [hsub, Pi.sub_apply, hc, Function.const_apply]

private lemma rvQuantileInterval_congr_ae {P : Measure Ω} {α : ℝ} {X Y : Ω → ℝ}
    (hXY : X =ᵐ[P] Y) : rvQuantileInterval P α X = rvQuantileInterval P α Y := by
  rw [rvQuantileInterval_def, rvQuantileInterval_def, Measure.map_congr hXY]

private lemma cvarNorm_congr_ae {P : Measure Ω} {α : ℝ} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    cvarNorm P α X = cvarNorm P α Y := by
  rw [cvarNorm_apply, cvarNorm_apply, rvExpectedShortfall_congr_ae (hXY.mono fun _ ↦ congrArg abs)]

private lemma cvarNormStatistic_congr_ae {P : Measure Ω} {α : ℝ} {X Y : Ω → ℝ}
    (hXY : X =ᵐ[P] Y) : cvarNormStatistic P α X = cvarNormStatistic P α Y := by
  rw [cvarNormStatistic_def, cvarNormStatistic_def, rvQuantileInterval_congr_ae hXY,
    rvQuantileInterval_congr_ae hXY]

private lemma vapnikErrorReal_congr_ae {P : Measure Ω} {ε : ℝ} {X Y : Ω → ℝ}
    (hXY : X =ᵐ[P] Y) : vapnikErrorReal P ε X = vapnikErrorReal P ε Y := by
  rw [vapnikErrorReal_apply, vapnikErrorReal_apply]
  exact integral_congr_ae (hXY.mono fun _ hω ↦ by dsimp only; rw [hω])

private lemma vapnikAlphaSet_congr_ae {P : Measure Ω} {ε : ℝ} {X Y : Ω → ℝ}
    (hXY : X =ᵐ[P] Y) : vapnikAlphaSet P ε X = vapnikAlphaSet P ε Y := by
  ext α; simp only [mem_vapnikAlphaSet_iff, rvQuantileInterval_congr_ae hXY]

private lemma vapnikError_sub_lp_const (P : Measure Ω) [IsProbabilityMeasure P] (ε : ℝ)
    (X : Lp ℝ 2 P) (c : ℝ) :
    vapnikError P ε (X - Lp.const 2 P c) =
      ((vapnikErrorReal P ε (fun ω ↦ (X : Ω → ℝ) ω - c) : ℝ) : EReal) := by
  rw [vapnikError_apply, vapnikErrorReal_congr_ae (coeFn_sub_lp_const P X c)]

private lemma cvarNormError_sub_lp_const (P : Measure Ω) [IsProbabilityMeasure P] (α : ℝ)
    (X : Lp ℝ 2 P) (c : ℝ) :
    cvarNormError P α (X - Lp.const 2 P c) =
      ((cvarNorm P α (fun ω ↦ (X : Ω → ℝ) ω - c) : ℝ) : EReal) := by
  rw [cvarNormError_apply, cvarNorm_congr_ae (coeFn_sub_lp_const P X c)]

private lemma symm_level_mem_Ioo {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) :
    (1 - α) / 2 ∈ Ioo (0 : ℝ) 1 ∧ (1 + α) / 2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨⟨by linarith [hα.2], by linarith [hα.1]⟩, ⟨by linarith [hα.1], by linarith [hα.2]⟩⟩

private lemma map_neg_eq {P : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X P) :
    P.map (fun ω ↦ -X ω) = (P.map X).neg := by
  rw [Measure.neg_def]
  exact (AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hX).symm

private lemma rvExpectedShortfall_zero_eq_integral {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) : rvExpectedShortfall P 0 X = ∫ ω, X ω ∂P := by
  have _ := isProb_map hX; rw [rvExpectedShortfall_apply, expectedShortfall_zero]
  exact integral_map hX (f := fun x : ℝ ↦ x) aestronglyMeasurable_id

private lemma cvarNorm_le_integral_abs {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {Z : Ω → ℝ} (hZ : Integrable Z P) :
    cvarNorm P α Z ≤ ∫ ω, |Z ω| ∂P := by
  rw [cvarNorm_apply]; rcases hα.1.eq_or_lt with rfl | h0
  · rw [sub_zero, one_mul, rvExpectedShortfall_zero_eq_integral hZ.abs.aemeasurable]
  · have hle := (isLeast_range_rvRockafellarUryasev P hZ.abs ⟨h0, hα.2⟩).2 ⟨0, rfl⟩
    dsimp only at hle
    rw [zero_add, show (fun ω ↦ max (|Z ω| - 0) 0) = fun ω ↦ |Z ω| from
      funext fun _ ↦ by rw [sub_zero, max_eq_left (abs_nonneg _)]] at hle
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    simpa only [← mul_assoc, mul_inv_cancel₀ h1α.ne', one_mul] using
      mul_le_mul_of_nonneg_left hle h1α.le

private lemma cvarNorm_convex_comb {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cvarNorm P α (fun ω ↦ s * X ω + t * Y ω) ≤ s * cvarNorm P α X + t * cvarNorm P α Y := by
  have hpt : (fun ω ↦ |s * X ω + t * Y ω|) ≤ᵐ[P] fun ω ↦ s * |X ω| + t * |Y ω| :=
    Eventually.of_forall fun ω ↦ (abs_add_le _ _).trans_eq
      (by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht])
  have hXY : Integrable (fun ω ↦ |s * X ω + t * Y ω|) P :=
    ((hX.const_mul s).add (hY.const_mul t)).abs
  have hXY' : Integrable (fun ω ↦ s * |X ω| + t * |Y ω|) P :=
    (hX.abs.const_mul s).add (hY.abs.const_mul t)
  have htot : rvExpectedShortfall P α (fun ω ↦ |s * X ω + t * Y ω|) ≤
      s * rvExpectedShortfall P α (fun ω ↦ |X ω|) +
        t * rvExpectedShortfall P α (fun ω ↦ |Y ω|) := by
    rcases hα.1.eq_or_lt with rfl | h0
    · rw [rvExpectedShortfall_zero_eq_integral hXY.aemeasurable,
        rvExpectedShortfall_zero_eq_integral hX.abs.aemeasurable,
        rvExpectedShortfall_zero_eq_integral hY.abs.aemeasurable,
        ← integral_const_mul, ← integral_const_mul]
      have hadd := integral_add (hX.abs.const_mul s) (hY.abs.const_mul t)
      change ∫ ω, s * |X ω| + t * |Y ω| ∂P = _ at hadd
      rw [← hadd]; exact integral_mono_ae hXY hXY' hpt
    · have ha := rvExpectedShortfall_add_le ⟨h0, hα.2⟩ (hX.abs.const_mul s) (hY.abs.const_mul t)
      rw [rvExpectedShortfall_const_mul_of_nonneg ⟨h0, hα.2⟩ hX.abs hs,
        rvExpectedShortfall_const_mul_of_nonneg ⟨h0, hα.2⟩ hY.abs ht] at ha
      exact (rvExpectedShortfall_mono_ae ⟨h0, hα.2⟩ hXY hXY' hpt).trans ha
  rw [cvarNorm_apply, cvarNorm_apply, cvarNorm_apply]; nlinarith [sub_nonneg.mpr hα.2.le]

private lemma cvarNorm_sub_le_integral {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    |cvarNorm P α X - cvarNorm P α Y| ≤ ∫ ω, |X ω - Y ω| ∂P := by
  have htri : ∀ {A B : Ω → ℝ}, Integrable A P → Integrable B P →
      cvarNorm P α A ≤ cvarNorm P α B + cvarNorm P α (A - B) := fun {A B} hA hB ↦ by
    rw [cvarNorm_congr_ae (Eventually.of_forall fun ω ↦ by simp [Pi.sub_apply] :
      A =ᵐ[P] fun ω ↦ 1 * B ω + 1 * (A - B) ω)]
    exact (cvarNorm_convex_comb hα hB (hA.sub hB) zero_le_one zero_le_one).trans_eq
      (by simp only [one_mul])
  have h1 := htri hX hY; have h2 := htri hY hX
  have heq : cvarNorm P α (Y - X) = cvarNorm P α (X - Y) := by
    simp only [cvarNorm_apply, Pi.sub_apply, abs_sub_comm]
  have hdiff := cvarNorm_le_integral_abs hα (hX.sub hY); simp only [Pi.sub_apply] at hdiff
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma integral_abs_sub_le_norm_lp {P : Measure Ω} [IsProbabilityMeasure P]
    (X Y : Lp ℝ 2 P) : ∫ ω, |X ω - Y ω| ∂P ≤ ‖X - Y‖ := by
  have hmem : MemLp (fun ω ↦ |(X - Y : Lp ℝ 2 P) ω|) 2 P := by
    simpa only [Real.norm_eq_abs] using (Lp.memLp (X - Y)).norm
  have hint : ∫ ω, |X ω - Y ω| ∂P = l2Expectation P (hmem.toLp _) := by
    rw [l2Expectation_apply]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub X Y, hmem.coeFn_toLp] with ω hsub hto
    rw [hto, hsub, Pi.sub_apply]
  have hnorm : ‖hmem.toLp (fun ω ↦ |(X - Y : Lp ℝ 2 P) ω|)‖ = ‖X - Y‖ := by
    simp only [Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp]; congr 1
    simpa only [Real.norm_eq_abs] using eLpNorm_norm (X - Y : Lp ℝ 2 P) (Lp.aestronglyMeasurable _)
  rw [hint]
  exact (le_abs_self _).trans ((abs_l2Expectation_le_norm P (hmem.toLp _)).trans_eq hnorm)

private lemma vapnikLoss_eq_max_add_max {ε : ℝ} (hε : 0 ≤ ε) (a : ℝ) :
    vapnikLoss ε a = max (a - ε) 0 + max (-a - ε) 0 := by
  rw [vapnikLoss_apply]; rcases le_total a (-ε) with h1 | h1
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith : a - ε ≤ 0), zero_add]
  · rcases le_total ε a with h2 | h2
    · rw [abs_of_nonneg (hε.trans h2), max_eq_right (by linarith : -a - ε ≤ 0), add_zero]
    · rw [max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨h1, h2⟩)), max_eq_right (by linarith),
        max_eq_right (by linarith), add_zero]

private lemma cvarNormRiskReal_add_const {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {X : Ω → ℝ} (hX : Integrable X P) (c : ℝ) :
    cvarNormRiskReal P α (fun ω ↦ X ω + c) = cvarNormRiskReal P α X + c := by
  obtain ⟨h1, h2⟩ := symm_level_mem_Ioo hα
  rw [cvarNormRiskReal_apply, cvarNormRiskReal_apply, rvExpectedShortfall_add_const h1 hX c,
    rvExpectedShortfall_add_const h2 hX c]; ring

private lemma cvarNormDeviationReal_eq_cvarNormRiskReal_sub (P : Measure Ω)
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {X : Ω → ℝ}
    (hX : Integrable X P) :
    cvarNormDeviationReal P α X = cvarNormRiskReal P α X - ∫ ω, X ω ∂P := by
  rw [cvarNormDeviationReal_apply, show (fun ω ↦ X ω - ∫ ω', X ω' ∂P) =
      fun ω ↦ X ω + (-∫ ω', X ω' ∂P) from funext fun _ ↦ sub_eq_add_neg _ _,
    cvarNormRiskReal_add_const hα hX (-∫ ω', X ω' ∂P), sub_eq_add_neg]

private lemma setIntegral_Ioo_split {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Ioo a c)) :
    ∫ u in Ioo a c, f u = (∫ u in Ioo a b, f u) + ∫ u in Ioo b c, f u := by
  rw [← setIntegral_union
    (Set.disjoint_left.mpr fun _ (h₁ : _ ∈ Ioo a b) (h₂ : _ ∈ Ioo b c) ↦ h₁.2.not_gt h₂.1)
    measurableSet_Ioo (hf.mono_set (Ioo_subset_Ioo le_rfl hbc))
    (hf.mono_set (Ioo_subset_Ioo hab le_rfl))]
  refine setIntegral_congr_set (ae_eq_set.mpr ⟨measure_mono_null (fun u hu ↦ by
    rcases lt_trichotomy u b with h | rfl | h
    exacts [absurd (Or.inl ⟨hu.1.1, h⟩) hu.2, rfl, absurd (Or.inr ⟨h, hu.1.2⟩) hu.2] :
      Ioo a c \ (Ioo a b ∪ Ioo b c) ⊆ {b}) (measure_singleton b),
    by rw [Set.sdiff_eq_empty.mpr (union_subset (Ioo_subset_Ioo le_rfl hbc)
      (Ioo_subset_Ioo hab le_rfl)), measure_empty (μ := volume)]⟩)

private lemma one_sub_mul_rvExpectedShortfall_neg {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) :
    ((1 - α) / 2) * rvExpectedShortfall P ((1 + α) / 2) (fun ω ↦ -X ω) =
      ((1 + α) / 2) * rvExpectedShortfall P ((1 - α) / 2) X - ∫ ω, X ω ∂P := by
  have _ := isProb_map hX.aemeasurable; have _ := isProb_map hX.neg.aemeasurable
  obtain ⟨hβ₁, hβ₂⟩ := symm_level_mem_Ioo hα
  let β₁ := (1 - α) / 2; let β₂ := (1 + α) / 2
  have h1β₂ : 1 - β₂ = β₁ := by dsimp [β₁, β₂]; ring
  have h1β₁ : 1 - β₁ = β₂ := by dsimp [β₁, β₂]; ring
  have h_es_neg : β₁ * rvExpectedShortfall P β₂ (fun ω ↦ -X ω) =
      ∫ u in Ioo β₂ 1, (P.map (fun ω ↦ -X ω)).quantile u := by
    rw [rvExpectedShortfall_apply, expectedShortfall_apply, ← h1β₂,
      mul_inv_cancel_left₀ (sub_ne_zero.mpr hβ₂.2.ne')]
  have h_congr : ∫ u in Ioo β₂ 1, (P.map (fun ω ↦ -X ω)).quantile u =
      -∫ v in Ioo 0 β₁, (P.map X).upperQuantile v := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [map_neg_eq hX.aemeasurable, Measure.quantile_neg (hβ₂.1.trans hu.1) hu.2],
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hβ₂.2.le,
      intervalIntegral.integral_comp_sub_left (fun t ↦ -(P.map X).upperQuantile t) 1,
      sub_self, h1β₂, intervalIntegral.integral_of_le hβ₁.1.le, integral_Ioc_eq_integral_Ioo,
      integral_neg]
  have h_uq_eq : ∫ v in Ioo 0 β₁, (P.map X).upperQuantile v =
      ∫ v in Ioo 0 β₁, (P.map X).quantile v := (setIntegral_congr_ae measurableSet_Ioo
    (((ae_restrict_iff' measurableSet_Ioo).mp (quantile_ae_eq_upperQuantile (P.map X))).mono
      fun _ hu hm ↦ hu ⟨hm.1, hm.2.trans hβ₁.2⟩)).symm
  have hsplit := setIntegral_Ioo_split hβ₁.1.le hβ₁.2.le
    ((Measure.integrableOn_quantile_iff (P.map X)).mpr (integrable_id_map hX))
  have hmean : ∫ u in Ioo 0 1, (P.map X).quantile u = ∫ ω, X ω ∂P := by
    rw [Measure.setIntegral_quantile_eq_integral (P.map X),
      ← integral_map hX.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id]
  have h_es_pos : ∫ u in Ioo β₁ 1, (P.map X).quantile u = β₂ * rvExpectedShortfall P β₁ X := by
    rw [← h1β₁, rvExpectedShortfall_apply, expectedShortfall_apply,
      mul_inv_cancel_left₀ (sub_ne_zero.mpr hβ₁.2.ne')]
  dsimp only [β₁, β₂] at h_es_neg h_congr h_uq_eq h_es_pos
  rw [h_es_neg, h_congr, h_uq_eq]; linarith

private lemma mem_rvQuantileInterval_neg_iff {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) {y : ℝ} :
    y ∈ rvQuantileInterval P β (fun ω ↦ -X ω) ↔ -y ∈ rvQuantileInterval P (1 - β) X := by
  have _ := isProb_map hX
  have h1β : 1 - β ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
  rw [rvQuantileInterval_eq_Icc P hβ, rvQuantileInterval_eq_Icc P h1β, rvValueAtRisk_apply,
    rvValueAtRisk_apply, valueAtRisk_apply, valueAtRisk_apply, map_neg_eq hX,
    Measure.quantile_neg hβ.1 hβ.2, Measure.upperQuantile_neg hβ.1 hβ.2, mem_Icc, mem_Icc]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma vapnikErrorReal_sub_const_decomp (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) {X : Ω → ℝ} (hX : Integrable X P)
    (c : ℝ) :
    (1 - (1 + α) / 2) * (expectedShortfall (P.map X) ((1 + α) / 2) - (c + ε)) ≤
        (∫ y, max (y - (c + ε)) 0 ∂(P.map X)) ∧
      ((1 - α) / 2) * (expectedShortfall (P.map (fun ω ↦ -X ω)) ((1 + α) / 2) - (ε - c)) ≤
        (∫ y, max (y - (ε - c)) 0 ∂(P.map (fun ω ↦ -X ω))) ∧
      vapnikErrorReal P ε (fun ω ↦ X ω - c) =
        (∫ y, max (y - (c + ε)) 0 ∂(P.map X)) +
          ∫ y, max (y - (ε - c)) 0 ∂(P.map (fun ω ↦ -X ω)) ∧
      cvarNormDeviationReal P α X - (1 - α) * ε =
        (1 - (1 + α) / 2) * (expectedShortfall (P.map X) ((1 + α) / 2) - (c + ε)) +
          ((1 - α) / 2) *
            (expectedShortfall (P.map (fun ω ↦ -X ω)) ((1 + α) / 2) - (ε - c)) := by
  have _ := isProb_map hX.aemeasurable; have _ := isProb_map hX.neg.aemeasurable
  obtain ⟨_, hβ₂⟩ := symm_level_mem_Ioo hα
  have hle2 := one_sub_mul_expectedShortfall_sub_le (integrable_id_map hX.neg)
    ⟨hβ₂.1.le, hβ₂.2.le⟩ (ε - c)
  change (1 - (1 + α) / 2) *
      (expectedShortfall (P.map (fun ω ↦ -X ω)) ((1 + α) / 2) - (ε - c)) ≤
    ∫ y, max (y - (ε - c)) 0 ∂(P.map (fun ω ↦ -X ω)) at hle2
  rw [show (1 - (1 + α) / 2 : ℝ) = (1 - α) / 2 by ring] at hle2
  refine ⟨one_sub_mul_expectedShortfall_sub_le (integrable_id_map hX) ⟨hβ₂.1.le, hβ₂.2.le⟩ (c + ε),
    hle2, ?_, ?_⟩
  · have hint1 : ∫ y, max (y - (c + ε)) 0 ∂(P.map X) = ∫ ω, max (X ω - (c + ε)) 0 ∂P :=
      integral_map hX.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))
    have hint2 : ∫ y, max (y - (ε - c)) 0 ∂(P.map (fun ω ↦ -X ω)) =
        ∫ ω, max (-X ω - (ε - c)) 0 ∂P :=
      integral_map hX.neg.aemeasurable (f := fun y : ℝ ↦ max (y - (ε - c)) 0)
        (Continuous.aestronglyMeasurable (by fun_prop))
    have hi1 : Integrable (fun ω ↦ max (X ω - (c + ε)) 0) P :=
      (hX.sub (integrable_const (c + ε))).sup (integrable_const 0)
    have hi2 : Integrable (fun ω ↦ max (-X ω - (ε - c)) 0) P :=
      (hX.neg.sub (integrable_const (ε - c))).sup (integrable_const 0)
    rw [hint1, hint2, vapnikErrorReal_apply, ← integral_add hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [vapnikLoss_eq_max_add_max hε (X ω - c)]; congr 1 <;> congr 1 <;> ring)
  · have hneg := one_sub_mul_rvExpectedShortfall_neg hX hα
    have hdev := cvarNormDeviationReal_eq_cvarNormRiskReal_sub P hα hX
    rw [cvarNormRiskReal_apply] at hdev; simp only [← rvExpectedShortfall_apply]
    rw [show (1 - (1 + α) / 2 : ℝ) = (1 - α) / 2 by ring, hdev]; linarith [hneg]

/-- **Lower bound for Vapnik `ε`-error**: for `α ∈ [0, 1)`, `ε ≥ 0`, `X ∈ L¹(P)`, and `c : ℝ`,
`D_α(X) - (1 - α) ε ≤ E_ε(X - c)`. -/
theorem cvarNormDeviationReal_sub_mul_le_vapnikErrorReal (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) {X : Ω → ℝ} (hX : Integrable X P)
    (c : ℝ) :
    cvarNormDeviationReal P α X - (1 - α) * ε ≤ vapnikErrorReal P ε (fun ω ↦ X ω - c) := by
  obtain ⟨h1, h2, hvap, hcomb⟩ := vapnikErrorReal_sub_const_decomp P hα hε hX c; linarith

/-- **Equality characterization for Vapnik `ε`-error**: for `α ∈ [0, 1)`, `ε ≥ 0`, `X ∈ L¹(P)`,
and `c : ℝ`, `E_ε(X - c) = D_α(X) - (1 - α) ε` iff
`c ∈ (q_{(1-α)/2}(X) + ε) ∩ (q_{(1+α)/2}(X) - ε)`. -/
theorem vapnikErrorReal_sub_const_eq_of_nonneg (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) {X : Ω → ℝ} (hX : Integrable X P)
    {c : ℝ} :
    vapnikErrorReal P ε (fun ω ↦ X ω - c) = cvarNormDeviationReal P α X - (1 - α) * ε ↔
      c ∈ vapnikShiftedQuantileStatistic P ε α X := by
  have _ := isProb_map hX.aemeasurable; have _ := isProb_map hX.neg.aemeasurable
  obtain ⟨_, hβ₂⟩ := symm_level_mem_Ioo hα
  obtain ⟨h1, h2, hvap, hcomb⟩ := vapnikErrorReal_sub_const_decomp P hα hε hX c
  have heq1 := one_sub_mul_expectedShortfall_sub_eq_iff (integrable_id_map hX)
    ⟨hβ₂.1.le, hβ₂.2.le⟩ (x := c + ε)
  have heq2 := one_sub_mul_expectedShortfall_sub_eq_iff (integrable_id_map hX.neg)
    ⟨hβ₂.1.le, hβ₂.2.le⟩ (x := ε - c)
  rw [mem_Icc, ← mem_erealQuantileInterval_iff_measureReal hβ₂,
    ← rvQuantileInterval_def] at heq1 heq2
  rw [show (-X : Ω → ℝ) = fun ω ↦ -X ω from rfl,
    mem_rvQuantileInterval_neg_iff hX.aemeasurable hβ₂, show -(ε - c) = c - ε by ring,
    show (1 - (1 + α) / 2 : ℝ) = (1 - α) / 2 by ring] at heq2
  rw [mem_vapnikShiftedQuantileStatistic_iff, ← heq1, ← heq2, hvap, hcomb]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨ha, hb⟩ ↦ by linarith⟩

private lemma cvarNorm_le_vapnikErrorReal_add_mul_aux (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {Z : Ω → ℝ} (hZ : Integrable Z P) (t : ℝ) :
    cvarNorm P α Z ≤ vapnikErrorReal P t Z + (1 - α) * t := by
  have _ := isProb_map hZ.abs.aemeasurable
  have hle := one_sub_mul_expectedShortfall_sub_le (integrable_id_map hZ.abs) ⟨hα.1, hα.2.le⟩ t
  rw [show ∫ y, max (y - t) 0 ∂(P.map (fun ω ↦ |Z ω|)) = vapnikErrorReal P t Z by
      rw [vapnikErrorReal_apply]; simp_rw [vapnikLoss_apply]
      exact integral_map hZ.abs.aemeasurable (f := fun y : ℝ ↦ max (y - t) 0)
        (Continuous.aestronglyMeasurable (by fun_prop)),
    ← rvExpectedShortfall_apply] at hle
  rw [cvarNorm_apply]; linarith

private lemma isLeast_vapnikErrorReal_add_mul_Ici (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {Z : Ω → ℝ} (hZ : Integrable Z P) :
    IsLeast ((fun t : ℝ ↦ vapnikErrorReal P t Z + (1 - α) * t) '' Ici 0) (cvarNorm P α Z) := by
  have _ := isProb_map hZ.abs.aemeasurable
  refine ⟨?_, fun _ ⟨t, _, ht⟩ ↦ ht ▸ cvarNorm_le_vapnikErrorReal_add_mul_aux P hα hZ t⟩
  rcases hα.1.eq_or_lt with rfl | h0
  · refine ⟨0, le_rfl, ?_⟩; dsimp only
    simp only [cvarNorm_apply, sub_zero, one_mul, mul_zero, add_zero,
      rvExpectedShortfall_zero_eq_integral hZ.abs.aemeasurable, vapnikErrorReal_apply]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [vapnikLoss_apply, sub_zero, max_eq_left (abs_nonneg _)])
  · let t₀ : ℝ := rvValueAtRisk P α (fun ω ↦ |Z ω|)
    have ht₀ : 0 ≤ t₀ := by
      dsimp only [t₀]; rw [rvValueAtRisk_apply, valueAtRisk_apply]
      exact ordConnected_Ici.quantile_mem ((ae_map_iff hZ.abs.aemeasurable measurableSet_Ici).mpr
        (Eventually.of_forall fun ω ↦ abs_nonneg (Z ω))) h0 hα.2
    refine ⟨t₀, ht₀, ?_⟩
    have hru := rockafellarUryasevObj_valueAtRisk (integrable_id_map hZ.abs) ⟨h0, hα.2⟩
    rw [rockafellarUryasevObj_apply, integral_map hZ.abs.aemeasurable
      (f := fun y : ℝ ↦ max (y - valueAtRisk (P.map (fun a ↦ |Z a|)) α) 0)
      (Continuous.aestronglyMeasurable (by fun_prop))] at hru
    simp_rw [← vapnikLoss_apply, ← vapnikErrorReal_apply] at hru
    rw [← rvValueAtRisk_apply, ← rvExpectedShortfall_apply] at hru
    have hmul := congrArg ((1 - α) * ·) hru
    rw [mul_add, mul_inv_cancel_left₀ (sub_ne_zero.mpr hα.2.ne'), ← cvarNorm_apply] at hmul
    dsimp only [t₀]; linarith

private lemma exists_mem_cvarNormStatistic (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {X : Ω → ℝ} (hX : AEMeasurable X P) :
    (cvarNormStatistic P α X).Nonempty := by
  obtain ⟨hβ₁, hβ₂⟩ := symm_level_mem_Ioo hα; have _ := isProb_map hX
  obtain ⟨u, hu⟩ := erealQuantileInterval_nonempty (P.map X) hβ₁
  obtain ⟨v, hv⟩ := erealQuantileInterval_nonempty (P.map X) hβ₂
  rw [← rvQuantileInterval_def] at hu hv
  exact ⟨(u + v) / 2, mem_cvarNormStatistic_iff.mpr ⟨u, hu, v, hv, rfl⟩⟩

/-- **Deviation lower bound for the CVaR norm**: for `α ∈ [0, 1)`, `X ∈ L¹(P)`, and `c : ℝ`,
`D_α(X) ≤ ⟪X - c⟫_α`. -/
theorem cvarNormDeviationReal_le_cvarNorm_sub (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {X : Ω → ℝ} (hX : Integrable X P) (c : ℝ) :
    cvarNormDeviationReal P α X ≤ cvarNorm P α (fun ω ↦ X ω - c) := by
  have hXc : Integrable (fun ω ↦ X ω - c) P := hX.sub (integrable_const c)
  obtain ⟨⟨t₀, ht₀, heq⟩, _⟩ := isLeast_vapnikErrorReal_add_mul_Ici P hα hXc
  dsimp only at heq; linarith [cvarNormDeviationReal_sub_mul_le_vapnikErrorReal P hα ht₀ hX c]

/-- **Minimizer characterization for the CVaR norm**: for `α ∈ [0, 1)`, `X ∈ L¹(P)`, and `c : ℝ`,
`⟪X - c⟫_α = D_α(X)` iff `c ∈ S_α(X) = (1/2)(q_{(1-α)/2}(X) + q_{(1+α)/2}(X))`. -/
theorem cvarNorm_sub_eq_cvarNormDeviationReal_iff (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) {X : Ω → ℝ} (hX : Integrable X P) {c : ℝ} :
    cvarNorm P α (fun ω ↦ X ω - c) = cvarNormDeviationReal P α X ↔
      c ∈ cvarNormStatistic P α X := by
  have _ := isProb_map hX.aemeasurable
  have hXc : Integrable (fun ω ↦ X ω - c) P := hX.sub (integrable_const c)
  obtain ⟨hβ₁, hβ₂⟩ := symm_level_mem_Ioo hα
  constructor
  · intro heq
    obtain ⟨⟨t₀, ht₀, hval⟩, _⟩ := isLeast_vapnikErrorReal_add_mul_Ici P hα hXc; dsimp only at hval
    have hle := cvarNormDeviationReal_sub_mul_le_vapnikErrorReal P hα ht₀ hX c
    have hmem := (vapnikErrorReal_sub_const_eq_of_nonneg P hα ht₀ hX).mp (by linarith)
    rw [mem_vapnikShiftedQuantileStatistic_iff] at hmem
    exact mem_cvarNormStatistic_iff.mpr ⟨c - t₀, hmem.1, c + t₀, hmem.2, by ring⟩
  · intro hc; rw [mem_cvarNormStatistic_iff] at hc; rcases hc with ⟨u, hu, v, hv, huv⟩
    have hex : ∃ u' ∈ rvQuantileInterval P ((1 - α) / 2) X,
        ∃ v' ∈ rvQuantileInterval P ((1 + α) / 2) X, (u' + v') / 2 = c ∧ u' ≤ v' := by
      rcases hα.1.eq_or_lt with rfl | h0
      · have hhalf : (1 - (0 : ℝ)) / 2 = (1 + 0) / 2 := by ring
        have hmem_c : c ∈ rvQuantileInterval P ((1 + 0) / 2) X := by
          rw [rvQuantileInterval_def] at hu hv ⊢; rw [hhalf] at hu
          rw [show c = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v by simp only [smul_eq_mul]; linarith]
          exact convex_erealQuantileInterval (P.map X) ((1 + 0) / 2) hu hv
            (by norm_num) (by norm_num) (by norm_num)
        exact ⟨c, hhalf.symm ▸ hmem_c, c, hmem_c, by ring, le_rfl⟩
      · refine ⟨u, hu, v, hv, huv, ?_⟩
        rw [rvQuantileInterval_eq_Icc P hβ₁, rvValueAtRisk_apply, valueAtRisk_apply] at hu
        rw [rvQuantileInterval_eq_Icc P hβ₂, rvValueAtRisk_apply, valueAtRisk_apply] at hv
        exact hu.2.trans
          ((Measure.upperQuantile_le_quantile (P.map X) hβ₁.1 (by linarith) hβ₂.2).trans hv.1)
    rcases hex with ⟨u', hu', v', hv', huv', hle⟩
    let t := (v' - u') / 2; have ht : 0 ≤ t := by dsimp [t]; linarith
    have hvap := (vapnikErrorReal_sub_const_eq_of_nonneg P hα ht hX).mpr
      (mem_vapnikShiftedQuantileStatistic_iff.mpr
        ⟨(show c - t = u' by dsimp [t]; linarith) ▸ hu',
         (show c + t = v' by dsimp [t]; linarith) ▸ hv'⟩)
    linarith [cvarNorm_le_vapnikErrorReal_add_mul_aux P hα hXc t,
      cvarNormDeviationReal_le_cvarNorm_sub P hα hX c]

/-- Positive homogeneity of `cvarNormError P α` on `Lp ℝ 2 P` for `α ∈ [0, 1)`. -/
theorem isPosHomogeneousLp_cvarNormError (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) : IsPosHomogeneousLp (cvarNormError P α) := by
  rw [isPosHomogeneousLp_iff]; intro t ht X
  have hsmul : (fun ω ↦ |(t • X : Lp ℝ 2 P) ω|) =ᵐ[P] fun ω ↦ t * |X ω| :=
    (Lp.coeFn_smul t X).mono fun _ hω ↦ by
      dsimp only; rw [hω, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
  have hXabs : Integrable (fun ω ↦ |X ω|) P := (lp_integrable X).abs
  have hmul : rvExpectedShortfall P α (fun ω ↦ t * |X ω|) =
      t * rvExpectedShortfall P α (fun ω ↦ |X ω|) := by
    rcases hα.1.eq_or_lt with rfl | h0
    · rw [rvExpectedShortfall_zero_eq_integral (hXabs.const_mul t).aemeasurable,
        rvExpectedShortfall_zero_eq_integral hXabs.aemeasurable, integral_const_mul]
    · exact rvExpectedShortfall_const_mul_of_nonneg ⟨h0, hα.2⟩ hXabs ht.le
  rw [cvarNormError_apply, cvarNormError_apply, cvarNorm_apply, cvarNorm_apply,
    rvExpectedShortfall_congr_ae hsmul, hmul, ← EReal.coe_mul]; congr 1; ring

/-- **CVaR Norm Quadrangle (regularity of the non-scaled CVaR norm error)**: for `α ∈ [0, 1)`,
`E_α(X) = ⟪X⟫_α` is a regular error measure on `Lp ℝ 2 P`. -/
theorem isRegularErrorMeasure_cvarNormError (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) : IsRegularErrorMeasure P (cvarNormError P α) := by
  rw [isRegularErrorMeasure_iff]; refine ⟨?_, fun X Y t ht ↦ ?_, fun c ↦ ?_, fun X hX ↦ ?_⟩
  · have h0abs : (fun ω ↦ |(0 : Lp ℝ 2 P) ω|) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      (Lp.coeFn_zero ℝ 2 P).mono fun _ hω ↦ by dsimp only; rw [hω, Pi.zero_apply, abs_zero]
    rw [cvarNormError_apply, cvarNorm_apply, rvExpectedShortfall_congr_ae h0abs]
    rcases hα.1.eq_or_lt with rfl | h0_lt
    · rw [rvExpectedShortfall_zero_eq_integral aemeasurable_const]; simp
    · rw [show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl, rvExpectedShortfall_zero ⟨h0_lt, hα.2⟩,
        mul_zero, EReal.coe_zero]
  · simp only [cvarNormError_apply]; norm_cast
    have hcomb : (fun ω ↦ (t • X + (1 - t) • Y : Lp ℝ 2 P) ω) =ᵐ[P]
        fun ω ↦ t * X ω + (1 - t) * Y ω := by
      filter_upwards [Lp.coeFn_add (t • X) ((1 - t) • Y), Lp.coeFn_smul t X,
        Lp.coeFn_smul (1 - t) Y] with ω hadd hs1 hs2
      rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [cvarNorm_congr_ae hcomb]
    exact cvarNorm_convex_comb hα (lp_integrable X) (lp_integrable Y) ht.1 (sub_nonneg.mpr ht.2)
  · rw [cvarNormError_def P α]
    exact isClosed_le (EReal.continuous_coe_iff.mpr (Metric.continuous_iff.mpr fun X δ hδ ↦
      ⟨δ, hδ, fun {Y} hY ↦ ((cvarNorm_sub_le_integral hα (lp_integrable Y)
        (lp_integrable X)).trans (integral_abs_sub_le_norm_lp Y X)).trans_lt
          (by simpa [Real.dist_eq, dist_eq_norm] using hY)⟩)) continuous_const
  · rw [cvarNormError_apply, EReal.coe_pos, cvarNorm_apply]
    have hX_abs : Integrable (fun ω ↦ |X ω|) P := (lp_integrable X).abs
    have _ := isProb_map hX_abs.aemeasurable
    have hint_pos : 0 < ∫ ω, |X ω| ∂P := lt_of_le_of_ne (integral_nonneg fun _ ↦ abs_nonneg _)
      fun h0 ↦ hX (Lp.ext (by
        filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ abs_nonneg _) hX_abs).mp h0.symm,
          Lp.coeFn_zero ℝ 2 P] with ω hω hz; rw [hz]; exact abs_eq_zero.mp hω))
    have hle_es : ∫ ω, |X ω| ∂P ≤ rvExpectedShortfall P α (fun ω ↦ |X ω|) := by
      rw [← integral_map hX_abs.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id,
        rvExpectedShortfall_apply]
      exact integral_le_expectedShortfall (integrable_id_map hX_abs) hα
    exact mul_pos (sub_pos.mpr hα.2) (hint_pos.trans_le hle_es)

/-- The quadrangle deviation induced by `cvarNormError P α` equals `cvarNormDeviation P α`. -/
theorem quadrangleDeviationOfError_cvarNormError (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (X : Lp ℝ 2 P) :
    quadrangleDeviationOfError P (cvarNormError P α) X = cvarNormDeviation P α X := by
  have hX := lp_integrable X
  obtain ⟨c₀, hc₀⟩ := exists_mem_cvarNormStatistic P hα hX.aemeasurable
  rw [quadrangleDeviationOfError_apply, cvarNormDeviation_apply]
  refine le_antisymm ((iInf_le _ c₀).trans_eq ?_) (le_iInf fun c ↦ ?_)
  · rw [cvarNormError_sub_lp_const, (cvarNorm_sub_eq_cvarNormDeviationReal_iff P hα hX).mpr hc₀]
  · rw [cvarNormError_sub_lp_const, EReal.coe_le_coe_iff]
    exact cvarNormDeviationReal_le_cvarNorm_sub P hα hX c

/-- The quadrangle statistic induced by `cvarNormError P α` equals `cvarNormStatistic P α`. -/
theorem quadrangleStatistic_cvarNormError_eq (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (X : Lp ℝ 2 P) :
    quadrangleStatistic P (cvarNormError P α) X = cvarNormStatistic P α X := by
  ext c; rw [mem_quadrangleStatistic_iff, quadrangleDeviationOfError_cvarNormError P hα X,
    cvarNormError_sub_lp_const, cvarNormDeviation_apply, EReal.coe_eq_coe_iff]
  exact cvarNorm_sub_eq_cvarNormDeviationReal_iff P hα (lp_integrable X)

/-- **CVaR Norm Quadrangle**: for `α ∈ [0, 1)`, the quartet
`(cvarNormRisk P α, cvarNormDeviation P α, cvarNormRegret P α, cvarNormError P α)` with
statistic `cvarNormStatistic P α` forms a complete `IsRegularRiskQuadrangle` on `Lp ℝ 2 P`. -/
theorem isRegularRiskQuadrangle_cvarNorm (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) :
    IsRegularRiskQuadrangle P (cvarNormRisk P α) (cvarNormDeviation P α)
      (cvarNormRegret P α) (cvarNormError P α) (fun X : Lp ℝ 2 P ↦ cvarNormStatistic P α X) := by
  have hgen := (isRegularErrorMeasure_cvarNormError P hα).isRegularRiskQuadrangle
  have hD_eq : quadrangleDeviationOfError P (cvarNormError P α) = cvarNormDeviation P α :=
    funext (quadrangleDeviationOfError_cvarNormError P hα)
  have hR_eq : quadrangleRiskOfRegret P
        (fun X : Lp ℝ 2 P ↦ (l2Expectation P X : EReal) + cvarNormError P α X) =
      cvarNormRisk P α := funext fun X ↦ by
    rw [quadrangleRiskOfRegret_eq_add_quadrangleDeviationOfError (fun _ ↦ rfl) X, hD_eq,
      cvarNormDeviation_apply, cvarNormRisk_apply,
      cvarNormDeviationReal_eq_cvarNormRiskReal_sub P hα (lp_integrable X), l2Expectation_apply,
      ← EReal.coe_add, add_sub_cancel]
  have hV_eq : (fun X : Lp ℝ 2 P ↦ (l2Expectation P X : EReal) + cvarNormError P α X) =
      cvarNormRegret P α := funext fun X ↦ by
    rw [cvarNormError_apply, cvarNormRegret_apply, cvarNormRegretReal_apply, l2Expectation_apply,
      ← EReal.coe_add, add_comm]
  dsimp only at hgen
  rwa [hR_eq, hV_eq, hD_eq, show quadrangleStatistic P (cvarNormError P α) =
    fun X : Lp ℝ 2 P ↦ cvarNormStatistic P α X from
    funext (quadrangleStatistic_cvarNormError_eq P hα)] at hgen

end Section32CVaRNormQuadrangle

section Section32QuantileSymmAvgQuadrangle
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_vapnikLoss_sub (P : Measure Ω) [IsFiniteMeasure P] (ε : ℝ)
    {X : Ω → ℝ} (hX : Integrable X P) (c : ℝ) :
    Integrable (fun ω ↦ vapnikLoss ε (X ω - c)) P :=
  (((hX.sub (integrable_const c)).abs.sub (integrable_const ε)).sup (integrable_const 0)).congr
    (Eventually.of_forall fun ω ↦ by simp [vapnikLoss_apply])

private lemma vapnikErrorReal_sub_sion_aux (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℝ) (X : Lp ℝ 2 P) :
    ((⨆ α ∈ Icc (0 : ℝ) 1, ⨅ c : ℝ,
      ((cvarNorm P α (fun ω ↦ (X : Ω → ℝ) ω - c) - (1 - α) * ε : ℝ) : EReal)) =
        vapnikDeviation P ε X) ∧
      ∃ αStar ∈ Icc (0 : ℝ) 1,
        (⨅ c : ℝ, ((cvarNorm P αStar (fun ω ↦ (X : Ω → ℝ) ω - c) -
          (1 - αStar) * ε : ℝ) : EReal)) = vapnikDeviation P ε X := by
  have hX := lp_integrable X
  have hInt : ∀ c : ℝ, Integrable (fun ω ↦ (X : Ω → ℝ) ω - c) P :=
    fun c ↦ hX.sub (integrable_const c)
  let L : ℝ → ℝ → ℝ := fun c α ↦ cvarNorm P α (fun ω ↦ (X : Ω → ℝ) ω - c) - (1 - α) * ε
  have hL_tes : ∀ c : ℝ, ∀ α ∈ Icc (0 : ℝ) 1, cvarNorm P α (fun ω ↦ (X : Ω → ℝ) ω - c) =
      tailExpectedShortfall (P.map (fun ω ↦ |(X : Ω → ℝ) ω - c|)) α := fun c α hα ↦ by
    rw [cvarNorm_apply, rvExpectedShortfall_apply, tailExpectedShortfall_eq_one_sub_mul _ hα]
  have hcont_c : ∀ α ∈ Icc (0 : ℝ) 1, ContinuousOn (fun c ↦ L c α) univ := fun α hα ↦ by
    rcases hα.2.eq_or_lt with rfl | hlt
    · rw [show (fun c ↦ L c 1) = fun _ ↦ 0 from funext fun c ↦ by simp [L, cvarNorm_apply]]
      exact continuousOn_const
    · refine Continuous.continuousOn
        (Metric.continuous_iff.mpr fun c₁ δ hδ ↦ ⟨δ, hδ, fun {c₂} hc ↦ ?_⟩)
      rw [Real.dist_eq] at hc ⊢
      have hsub : |L c₂ α - L c₁ α| ≤ |c₂ - c₁| := by
        dsimp only [L]
        rw [show (cvarNorm P α (fun ω ↦ X ω - c₂) - (1 - α) * ε) -
            (cvarNorm P α (fun ω ↦ X ω - c₁) - (1 - α) * ε) =
            cvarNorm P α (fun ω ↦ X ω - c₂) - cvarNorm P α (fun ω ↦ X ω - c₁) by ring]
        refine (cvarNorm_sub_le_integral ⟨hα.1, hlt⟩ (hInt c₂) (hInt c₁)).trans_eq ?_
        rw [show (fun ω ↦ |(X ω - c₂) - (X ω - c₁)|) = fun _ ↦ |c₂ - c₁| from funext fun ω ↦ by
          rw [show (X ω - c₂) - (X ω - c₁) = -(c₂ - c₁) by ring, abs_neg],
          integral_const, probReal_univ, smul_eq_mul, one_mul]
      exact hsub.trans_lt hc
  have hconv_c : ∀ α ∈ Icc (0 : ℝ) 1, ConvexOn ℝ univ (fun c ↦ L c α) := fun α hα ↦ by
    rcases hα.2.eq_or_lt with rfl | hlt
    · rw [show (fun c ↦ L c 1) = fun _ ↦ 0 from funext fun c ↦ by simp [L, cvarNorm_apply]]
      exact convexOn_const 0 convex_univ
    · refine ⟨convex_univ, fun c₁ _ c₂ _ s t hs ht hst ↦ ?_⟩; simp only [smul_eq_mul, L]
      have haff : (fun ω ↦ (X : Ω → ℝ) ω - (s * c₁ + t * c₂)) =
          fun ω ↦ s * ((X : Ω → ℝ) ω - c₁) + t * ((X : Ω → ℝ) ω - c₂) := funext fun ω ↦ by
        have hXω : (X : Ω → ℝ) ω = (s + t) * (X : Ω → ℝ) ω := by rw [hst, one_mul]
        linarith
      have hcv := cvarNorm_convex_comb ⟨hα.1, hlt⟩ (hInt c₁) (hInt c₂) hs ht
      have hεeq : (1 - α) * ε = s * ((1 - α) * ε) + t * ((1 - α) * ε) := by
        rw [← add_mul, hst, one_mul]
      rw [haff]; linarith
  have hcont_α : ∀ c ∈ (univ : Set ℝ), ContinuousOn (fun α ↦ L c α) (Icc 0 1) := fun c _ ↦ by
    have hZc := (hInt c).abs; have _ := isProb_map hZc.aemeasurable
    have hfn : ContinuousOn (fun α : ℝ ↦
        tailExpectedShortfall (P.map (fun ω ↦ |(X : Ω → ℝ) ω - c|)) α - (1 - α) * ε)
        (Icc 0 1) :=
      (continuousOn_tailExpectedShortfall (integrable_id_map hZc)).sub
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
    exact hfn.congr fun α hα ↦ by dsimp only [L]; rw [hL_tes c α hα]
  have hconc_α : ∀ c ∈ (univ : Set ℝ), ConcaveOn ℝ (Icc 0 1) (fun α ↦ L c α) := fun c _ ↦ by
    have hZc := (hInt c).abs; have _ := isProb_map hZc.aemeasurable
    have haff : ConcaveOn ℝ (Icc 0 1) (fun α : ℝ ↦ ε * α + (-ε)) :=
      ((LinearMap.mul ℝ ℝ ε).concaveOn (convex_Icc 0 1)).add
        (concaveOn_const (-ε) (convex_Icc 0 1))
    refine ((concaveOn_tailExpectedShortfall (integrable_id_map hZc)).add haff).congr
      fun α hα ↦ ?_
    dsimp only [L]; rw [Pi.add_apply]; linarith [hL_tes c α hα]
  have hsup_eq : ∀ c : ℝ, (⨆ α ∈ Icc (0 : ℝ) 1, (L c α : EReal)) =
      (vapnikErrorReal P ε (fun ω ↦ (X : Ω → ℝ) ω - c) : EReal) := fun c ↦ by
    have hZc := (hInt c).abs; have _ := isProb_map hZc.aemeasurable
    have hgr := isGreatest_dual_expectedShortfall (integrable_id_map hZc) ε
    have hint : ∫ y, max (y - ε) 0 ∂(P.map (fun ω ↦ |(X : Ω → ℝ) ω - c|)) =
        vapnikErrorReal P ε (fun ω ↦ (X : Ω → ℝ) ω - c) := by
      rw [vapnikErrorReal_apply]; simp_rw [vapnikLoss_apply]
      exact integral_map hZc.aemeasurable (f := fun y : ℝ ↦ max (y - ε) 0)
        (Continuous.aestronglyMeasurable (by fun_prop))
    have hL_es : ∀ α ∈ Icc (0 : ℝ) 1,
        L c α = (1 - α) * (expectedShortfall (P.map (fun ω ↦ |(X : Ω → ℝ) ω - c|)) α - ε) :=
      fun α hα ↦ by
        dsimp only [L]; rw [hL_tes c α hα, tailExpectedShortfall_eq_one_sub_mul _ hα]; ring
    refine le_antisymm (iSup₂_le fun α hα ↦ EReal.coe_le_coe_iff.mpr
      (by rw [hL_es α hα, ← hint]; exact hgr.2 ⟨α, hα, rfl⟩)) ?_
    rcases hgr.1 with ⟨α₀, hα₀, hα₀_eq⟩; dsimp only at hα₀_eq
    exact (show L c α₀ = vapnikErrorReal P ε (fun ω ↦ (X : Ω → ℝ) ω - c) by
      rw [hL_es α₀ hα₀, hα₀_eq, hint]) ▸ le_iSup₂_of_le α₀ hα₀ le_rfl
  have hdev_eq : vapnikDeviation P ε X =
      ⨅ c ∈ (univ : Set ℝ), ⨆ α ∈ Icc (0 : ℝ) 1, (L c α : EReal) := by
    rw [vapnikDeviation_apply, quadrangleDeviationOfError_apply]
    refine le_antisymm (le_iInf₂ fun c _ ↦ ?_) (le_iInf fun c ↦ ?_)
    · rw [hsup_eq c]; exact (iInf_le _ c).trans_eq (vapnikError_sub_lp_const P ε X c)
    · exact (iInf₂_le c (mem_univ c)).trans_eq (by rw [hsup_eq c, vapnikError_sub_lp_const])
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  have hsion := Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    hne (convex_Icc 0 1) isCompact_Icc hcont_c hconv_c hcont_α hconc_α
  obtain ⟨αStar, hαStar, hα_eq⟩ := Optimization.exists_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    hne (convex_Icc 0 1) isCompact_Icc hcont_c hconv_c hcont_α hconc_α
  have huniv : ∀ α : ℝ, (⨅ c ∈ (univ : Set ℝ), (L c α : EReal)) = ⨅ c : ℝ, (L c α : EReal) :=
    fun α ↦ iInf_congr fun c ↦ iInf_pos (mem_univ c)
  simp_rw [huniv] at hsion hα_eq
  exact ⟨hsion.trans hdev_eq.symm, αStar, hαStar, hα_eq.trans hdev_eq.symm⟩

/-- **Minimax representation of Vapnik deviation**: for `ε : ℝ` and `X ∈ L²(P)`,
`D_ε(X) = ⨆ α ∈ [0, 1], ⨅ c, (⟪X - c⟫_α - (1 - α) ε)`. -/
theorem vapnikDeviation_sion_minimax (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℝ) (X : Lp ℝ 2 P) :
    (⨆ α ∈ Icc (0 : ℝ) 1, ⨅ c : ℝ,
      ((cvarNorm P α (fun ω ↦ (X : Ω → ℝ) ω - c) - (1 - α) * ε : ℝ) : EReal)) =
      vapnikDeviation P ε X :=
  (vapnikErrorReal_sub_sion_aux P ε X).1

private lemma exists_isMinOn_vapnikErrorReal_sub (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℝ) {X : Ω → ℝ} (hX : Integrable X P) :
    ∃ cStar : ℝ, IsMinOn (fun c : ℝ ↦ vapnikErrorReal P ε (fun ω ↦ X ω - c)) univ cStar := by
  let f : ℝ → ℝ := fun c ↦ vapnikErrorReal P ε (fun ω ↦ X ω - c)
  have hf_cont : Continuous f := Metric.continuous_iff.mpr fun c₁ δ hδ ↦ ⟨δ, hδ, fun {c₂} hc ↦ by
    rw [Real.dist_eq] at hc ⊢
    have hi1 := integrable_vapnikLoss_sub P ε hX c₂
    have hi2 := integrable_vapnikLoss_sub P ε hX c₁
    have hpt : ∀ ω, |vapnikLoss ε (X ω - c₂) - vapnikLoss ε (X ω - c₁)| ≤ |c₂ - c₁| := fun ω ↦ by
      rw [vapnikLoss_apply, vapnikLoss_apply]
      refine (abs_max_sub_max_le_abs _ _ 0).trans ?_
      simpa only [sub_sub_sub_cancel_right] using
        (abs_abs_sub_abs_le_abs_sub (X ω - c₂) (X ω - c₁)).trans_eq
          (by rw [show (X ω - c₂) - (X ω - c₁) = -(c₂ - c₁) by ring, abs_neg])
    have hnorm : |∫ ω, (vapnikLoss ε (X ω - c₂) - vapnikLoss ε (X ω - c₁)) ∂P| ≤
        ∫ ω, |vapnikLoss ε (X ω - c₂) - vapnikLoss ε (X ω - c₁)| ∂P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun ω ↦ vapnikLoss ε (X ω - c₂) - vapnikLoss ε (X ω - c₁))
    refine lt_of_le_of_lt ?_ hc
    dsimp only [f]; rw [vapnikErrorReal_apply, vapnikErrorReal_apply, ← integral_sub hi1 hi2]
    exact hnorm.trans ((integral_mono (hi1.sub hi2).abs (integrable_const _) hpt).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))⟩
  have hcoerc : ∀ c : ℝ, |c| - ∫ ω, |X ω| ∂P - ε ≤ f c := fun c ↦ by
    have hpt : ∀ ω, |c| - |X ω| - ε ≤ vapnikLoss ε (X ω - c) := fun ω ↦ by
      have h := abs_add_le (c - X ω) (X ω); rw [sub_add_cancel, abs_sub_comm c (X ω)] at h
      rw [vapnikLoss_apply]; exact le_max_of_le_left (by linarith)
    have h1 : Integrable (fun ω ↦ |c| - |X ω|) P := (integrable_const |c|).sub hX.abs
    have hint := integral_mono (h1.sub (integrable_const ε))
      (integrable_vapnikLoss_sub P ε hX c) hpt
    change ∫ ω, (|c| - |X ω|) - ε ∂P ≤ _ at hint
    rw [integral_sub h1 (integrable_const ε), integral_sub (integrable_const |c|) hX.abs,
      integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul,
      one_mul] at hint
    dsimp only [f]; rw [vapnikErrorReal_apply]; exact hint
  let R : ℝ := max 0 (f 0 + ∫ ω, |X ω| ∂P + ε)
  have hnegR : -R ≤ R := by linarith [le_max_left (0 : ℝ) (f 0 + ∫ ω, |X ω| ∂P + ε)]
  obtain ⟨cStar, _, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hnegR)
    hf_cont.continuousOn
  refine ⟨cStar, fun c _ ↦ ?_⟩
  by_cases hc : c ∈ Icc (-R) R
  · exact hmin hc
  · have hlt : R < |c| := lt_of_not_ge fun hle ↦ hc (abs_le.mp hle)
    have hfc : f 0 < f c := by linarith [le_max_right 0 (f 0 + ∫ ω, |X ω| ∂P + ε), hcoerc c]
    exact (hmin ⟨by linarith [le_max_left 0 (f 0 + ∫ ω, |X ω| ∂P + ε)],
      le_max_left _ _⟩).trans hfc.le

private lemma iInf_cvarNorm_sub_eq (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1) (ε : ℝ) {X : Ω → ℝ} (hX : Integrable X P) :
    (⨅ c : ℝ, ((cvarNorm P α (fun ω ↦ X ω - c) - (1 - α) * ε : ℝ) : EReal)) =
      ((cvarNormDeviationReal P α X - (1 - α) * ε : ℝ) : EReal) := by
  obtain ⟨c₀, hc₀⟩ := exists_mem_cvarNormStatistic P hα hX.aemeasurable
  exact le_antisymm ((iInf_le _ c₀).trans_eq (by
      rw [(cvarNorm_sub_eq_cvarNormDeviationReal_iff P hα hX).mpr hc₀]))
    (le_iInf fun c ↦ EReal.coe_le_coe_iff.mpr
      (by linarith [cvarNormDeviationReal_le_cvarNorm_sub P hα hX c]))

/-- **Nonemptiness of `vapnikAlphaSet`**: for `X ∈ L²(P)` and `0 ≤ ε < (1/2)(essSup X - essInf X)`,
the confidence-level matching set `A_ε(X)` is nonempty. -/
theorem vapnikAlphaSet_nonempty (P : Measure Ω) [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 ≤ ε) (X : Lp ℝ 2 P)
    (hspan : ((2 * ε : ℝ) : EReal) <
      essSup (fun ω ↦ ((X : Ω → ℝ) ω : EReal)) P -
        essInf (fun ω ↦ ((X : Ω → ℝ) ω : EReal)) P) :
    (vapnikAlphaSet P ε (X : Ω → ℝ)).Nonempty := by
  have hX := lp_integrable X
  obtain ⟨αStar, hαStar, hα_eq⟩ := (vapnikErrorReal_sub_sion_aux P ε X).2
  obtain ⟨cStar, hcStar⟩ := exists_isMinOn_vapnikErrorReal_sub P ε hX
  have hdev_c : vapnikDeviation P ε X =
      ((vapnikErrorReal P ε (fun ω ↦ (X : Ω → ℝ) ω - cStar) : ℝ) : EReal) := by
    rw [vapnikDeviation_apply, quadrangleDeviationOfError_apply]
    refine le_antisymm ((iInf_le _ cStar).trans_eq (vapnikError_sub_lp_const P ε X cStar))
      (le_iInf fun c ↦ by
        rw [vapnikError_sub_lp_const, EReal.coe_le_coe_iff]; exact hcStar (mem_univ c))
  have hα_lt : αStar < 1 := by
    by_contra hge
    have hdev0 : vapnikDeviation P ε X = 0 := by
      rw [← hα_eq, le_antisymm hαStar.2 (not_lt.mp hge)]; simp [cvarNorm_apply]
    have hae0 : ∀ᵐ ω ∂P, vapnikLoss ε ((X : Ω → ℝ) ω - cStar) = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun ω ↦ by rw [vapnikLoss_apply]; exact le_max_right _ _)
        (integrable_vapnikLoss_sub P ε hX cStar)).mp
          (by rw [← vapnikErrorReal_apply]; exact EReal.coe_eq_zero.mp (hdev_c.symm.trans hdev0))
    have hae_le : ∀ᵐ ω ∂P, |(X : Ω → ℝ) ω - cStar| ≤ ε := hae0.mono fun ω hω ↦ by
      rw [vapnikLoss_apply] at hω; linarith [le_max_left (|(X : Ω → ℝ) ω - cStar| - ε) 0]
    have hsup : essSup (fun ω ↦ ((X : Ω → ℝ) ω : EReal)) P ≤ ((cStar + ε : ℝ) : EReal) :=
      essSup_le_coe_iff.mpr (hae_le.mono fun ω hω ↦ by linarith [(abs_le.mp hω).2])
    have hinf : ((cStar - ε : ℝ) : EReal) ≤ essInf (fun ω ↦ ((X : Ω → ℝ) ω : EReal)) P :=
      coe_le_essInf_iff.mpr (hae_le.mono fun ω hω ↦ by linarith [(abs_le.mp hω).1])
    exact (hspan.not_ge ((add_le_add hsup (EReal.neg_le_neg_iff.mpr hinf)).trans_eq
      (by rw [← EReal.coe_neg, ← EReal.coe_add]; congr 1; ring))).elim
  have hα_Ico : αStar ∈ Ico (0 : ℝ) 1 := ⟨hαStar.1, hα_lt⟩
  have hval : vapnikErrorReal P ε (fun ω ↦ (X : Ω → ℝ) ω - cStar) =
      cvarNormDeviationReal P αStar (X : Ω → ℝ) - (1 - αStar) * ε := by
    have heq := hα_eq.trans hdev_c
    rw [iInf_cvarNorm_sub_eq P hα_Ico ε hX, EReal.coe_eq_coe_iff] at heq; exact heq.symm
  have hmem := (vapnikErrorReal_sub_const_eq_of_nonneg P hα_Ico hε hX).mp hval
  rw [mem_vapnikShiftedQuantileStatistic_iff] at hmem
  exact ⟨αStar, mem_vapnikAlphaSet_iff.mpr ⟨hα_Ico, cStar + ε, hmem.2, cStar - ε, hmem.1, by ring⟩⟩

/-- **Quantile Symmetric Average Quadrangle (explicit formula at any `α ∈ A_ε(X)`)**:
for `0 ≤ ε`, `X ∈ L²(P)`, and every `α ∈ vapnikAlphaSet P ε X`, `vapnikDeviation`,
`vapnikRisk`, and `vapnikStatistic` satisfy the exact CVaR-norm relations. -/
theorem vapnikQuadrangle_of_mem_alphaSet (P : Measure Ω) [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 ≤ ε) (X : Lp ℝ 2 P) {α : ℝ}
    (hα : α ∈ vapnikAlphaSet P ε (X : Ω → ℝ)) :
    vapnikDeviation P ε X =
        ((cvarNormDeviationReal P α (X : Ω → ℝ) - (1 - α) * ε : ℝ) : EReal) ∧
      vapnikRisk P ε X =
        ((cvarNormRiskReal P α (X : Ω → ℝ) - (1 - α) * ε : ℝ) : EReal) ∧
      vapnikStatistic P ε X = vapnikShiftedQuantileStatistic P ε α (X : Ω → ℝ) := by
  have hX := lp_integrable X
  rcases mem_vapnikAlphaSet_iff.mp hα with ⟨hα_Ico, u, hu, v, hv, huv⟩
  let c₀ := (u + v) / 2
  have hc₀ : c₀ ∈ vapnikShiftedQuantileStatistic P ε α (X : Ω → ℝ) :=
    mem_vapnikShiftedQuantileStatistic_iff.mpr
      ⟨(show c₀ - ε = v by dsimp [c₀]; linarith) ▸ hv,
       (show c₀ + ε = u by dsimp [c₀]; linarith) ▸ hu⟩
  have hdev : vapnikDeviation P ε X =
      ((cvarNormDeviationReal P α (X : Ω → ℝ) - (1 - α) * ε : ℝ) : EReal) := by
    rw [vapnikDeviation_apply, quadrangleDeviationOfError_apply]
    refine le_antisymm ((iInf_le _ c₀).trans_eq (by
        rw [vapnikError_sub_lp_const, (vapnikErrorReal_sub_const_eq_of_nonneg P hα_Ico hε hX).mpr
          hc₀]))
      (le_iInf fun c ↦ by
        rw [vapnikError_sub_lp_const, EReal.coe_le_coe_iff]
        exact cvarNormDeviationReal_sub_mul_le_vapnikErrorReal P hα_Ico hε hX c)
  have hV_eq : ∀ Z : Lp ℝ 2 P, vapnikRegret P ε Z =
      (l2Expectation P Z : EReal) + vapnikError P ε Z := fun Z ↦ by
    rw [vapnikRegret_apply, vapnikError_apply, ← EReal.coe_add, add_comm]
  have hrisk : vapnikRisk P ε X =
      ((cvarNormRiskReal P α (X : Ω → ℝ) - (1 - α) * ε : ℝ) : EReal) := by
    rw [vapnikRisk_apply, quadrangleRiskOfRegret_eq_add_quadrangleDeviationOfError hV_eq X,
      ← vapnikDeviation_apply, hdev, l2Expectation_apply, ← EReal.coe_add,
      cvarNormDeviationReal_eq_cvarNormRiskReal_sub P hα_Ico hX]; congr 1; ring
  have hstat : vapnikStatistic P ε X = vapnikShiftedQuantileStatistic P ε α (X : Ω → ℝ) := by
    ext c; rw [mem_vapnikStatistic_iff, mem_quadrangleStatistic_iff, ← vapnikDeviation_apply, hdev,
      vapnikError_sub_lp_const, EReal.coe_eq_coe_iff]
    exact vapnikErrorReal_sub_const_eq_of_nonneg P hα_Ico hε hX
  exact ⟨hdev, hrisk, hstat⟩

/-- **Single-valuedness of `D_α(X) - (1 - α) ε` across `A_ε(X)`**:
`cvarNormDeviationReal P α₁ X - (1 - α₁) ε = cvarNormDeviationReal P α₂ X - (1 - α₂) ε` for all
`α₁, α₂ ∈ A_ε(X)`. -/
theorem cvarNormDeviationReal_sub_eq_of_mem_vapnikAlphaSet (P : Measure Ω) [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 ≤ ε) (X : Lp ℝ 2 P) {α₁ α₂ : ℝ}
    (h₁ : α₁ ∈ vapnikAlphaSet P ε (X : Ω → ℝ)) (h₂ : α₂ ∈ vapnikAlphaSet P ε (X : Ω → ℝ)) :
    cvarNormDeviationReal P α₁ (X : Ω → ℝ) - (1 - α₁) * ε =
      cvarNormDeviationReal P α₂ (X : Ω → ℝ) - (1 - α₂) * ε :=
  EReal.coe_eq_coe_iff.mp ((vapnikQuadrangle_of_mem_alphaSet P hε X h₁).1.symm.trans
    (vapnikQuadrangle_of_mem_alphaSet P hε X h₂).1)

/-- **Single-valuedness of `R_α(X) - (1 - α) ε` across `A_ε(X)`**:
`cvarNormRiskReal P α₁ X - (1 - α₁) ε = cvarNormRiskReal P α₂ X - (1 - α₂) ε` for all
`α₁, α₂ ∈ A_ε(X)`. -/
theorem cvarNormRiskReal_sub_eq_of_mem_vapnikAlphaSet (P : Measure Ω) [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 ≤ ε) (X : Lp ℝ 2 P) {α₁ α₂ : ℝ}
    (h₁ : α₁ ∈ vapnikAlphaSet P ε (X : Ω → ℝ)) (h₂ : α₂ ∈ vapnikAlphaSet P ε (X : Ω → ℝ)) :
    cvarNormRiskReal P α₁ (X : Ω → ℝ) - (1 - α₁) * ε =
      cvarNormRiskReal P α₂ (X : Ω → ℝ) - (1 - α₂) * ε :=
  EReal.coe_eq_coe_iff.mp ((vapnikQuadrangle_of_mem_alphaSet P hε X h₁).2.1.symm.trans
    (vapnikQuadrangle_of_mem_alphaSet P hε X h₂).2.1)

/-- **Quantile Symmetric Average Quadrangle (union statistic)**: under `0 ≤ ε` and
`2 ε < essSup X - essInf X`, `S_ε(X)` equals
`⋃ α ∈ A_ε(X), ((q_{(1-α)/2}(X) + ε) ∩ (q_{(1+α)/2}(X) - ε))`. -/
theorem vapnikStatistic_eq_iUnion (P : Measure Ω) [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 ≤ ε) (X : Lp ℝ 2 P)
    (hspan : ((2 * ε : ℝ) : EReal) <
      essSup (fun ω ↦ ((X : Ω → ℝ) ω : EReal)) P -
        essInf (fun ω ↦ ((X : Ω → ℝ) ω : EReal)) P) :
    vapnikStatistic P ε X =
      ⋃ α ∈ vapnikAlphaSet P ε (X : Ω → ℝ),
        vapnikShiftedQuantileStatistic P ε α (X : Ω → ℝ) := by
  obtain ⟨α₀, hα₀⟩ := vapnikAlphaSet_nonempty P hε X hspan
  ext c; rw [mem_iUnion₂]
  exact ⟨fun hc ↦ ⟨α₀, hα₀, (vapnikQuadrangle_of_mem_alphaSet P hε X hα₀).2.2 ▸ hc⟩,
    fun ⟨α, hα, hc⟩ ↦ (vapnikQuadrangle_of_mem_alphaSet P hε X hα).2.2.symm ▸ hc⟩

/-- At `ε = 0`, the Vapnik error functional coincides with the non-scaled CVaR norm error
`cvarNormError P 0`. -/
theorem vapnikError_zero_eq_cvarNormError (P : Measure Ω) [IsProbabilityMeasure P] :
    vapnikError P 0 = cvarNormError P 0 := by
  ext X
  rw [vapnikError_apply, cvarNormError_apply, vapnikErrorReal_apply, cvarNorm_apply, sub_zero,
    one_mul, rvExpectedShortfall_zero_eq_integral (lp_integrable X).abs.aemeasurable]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    dsimp only; rw [vapnikLoss_apply, sub_zero, max_eq_left (abs_nonneg _)])

/-- At `ε = 0`, `vapnikError P 0` is a regular error measure. -/
theorem isRegularErrorMeasure_vapnikError_zero (P : Measure Ω) [IsProbabilityMeasure P] :
    IsRegularErrorMeasure P (vapnikError P 0) :=
  vapnikError_zero_eq_cvarNormError P ▸ isRegularErrorMeasure_cvarNormError P ⟨le_rfl, zero_lt_one⟩

/-- For `ε ≥ 0` and any `X ∈ L²(P)` satisfying `|X| ≤ ε` almost surely, `vapnikError P ε X = 0`. -/
theorem vapnikError_eq_zero_of_ae_abs_le (P : Measure Ω) {ε : ℝ}
    {X : Lp ℝ 2 P} (hX : ∀ᵐ ω ∂P, |(X : Ω → ℝ) ω| ≤ ε) :
    vapnikError P ε X = 0 := by
  rw [vapnikError_apply, vapnikErrorReal_apply, EReal.coe_eq_zero]
  exact integral_eq_zero_of_ae (hX.mono fun _ hω ↦ by
    dsimp only; rw [vapnikLoss_apply, max_eq_right (sub_nonpos.mpr hω), Pi.zero_apply])

/-- **Non-regularity of Vapnik error for `ε > 0`**: when `0 < ε`, `vapnikError P ε` vanishes on
the nonzero constant `Lp.const 2 P ε`, hence fails axiom `(E4)`. -/
theorem not_isRegularErrorMeasure_vapnikError_of_pos (P : Measure Ω) [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 < ε) : ¬ IsRegularErrorMeasure P (vapnikError P ε) := by
  intro hreg; let X : Lp ℝ 2 P := Lp.const 2 P ε
  have hX_ne : X ≠ 0 := fun h0 ↦
    hε.ne' (by simpa [X, norm_const_lp_two, abs_of_pos hε] using congrArg norm h0)
  have hae : ∀ᵐ ω ∂P, |(X : Ω → ℝ) ω| ≤ ε :=
    (Lp.coeFn_const 2 P ε).mono fun _ hω ↦ by rw [hω, Function.const_apply, abs_of_pos hε]
  have hpos := (isRegularErrorMeasure_iff.mp hreg).2.2.2 X hX_ne
  change 0 < vapnikError P ε X at hpos; rw [vapnikError_eq_zero_of_ae_abs_le P hae] at hpos
  exact lt_irrefl 0 hpos

/-- **Uniqueness of `A_ε(X)` and collapse to `S_α(X)` under continuous strictly increasing CDF**:
when `F_X` is continuous and strictly increasing on `F_X ⁻¹' (0, 1)` and
`0 ≤ ε < (essSup - essInf)/2`, `vapnikAlphaSet P ε X` is a singleton `{α}`,
`vapnikStatistic P ε X = cvarNormStatistic P α X`, and `vapnikStatistic P ε X` is a subsingleton. -/
theorem vapnikAlphaSet_eq_singleton_and_statistic_eq (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Lp ℝ 2 P) (hcont : Continuous (cdf (P.map (X : Ω → ℝ))))
    (hmono : StrictMonoOn (cdf (P.map (X : Ω → ℝ))) (cdf (P.map (X : Ω → ℝ)) ⁻¹' Ioo 0 1))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hspan : ((2 * ε : ℝ) : EReal) <
      essSup (fun ω ↦ ((X : Ω → ℝ) ω : EReal)) P -
        essInf (fun ω ↦ ((X : Ω → ℝ) ω : EReal)) P) :
    ∃ α : ℝ, vapnikAlphaSet P ε (X : Ω → ℝ) = {α} ∧
      vapnikStatistic P ε X = cvarNormStatistic P α (X : Ω → ℝ) ∧
      (vapnikStatistic P ε X).Subsingleton := by
  have _ := isProb_map (lp_integrable X).aemeasurable
  let μ := P.map (X : Ω → ℝ)
  let φ : ℝ → ℝ := fun α ↦ (μ.quantile ((1 + α) / 2) - μ.quantile ((1 - α) / 2)) / 2
  have hq_eq : ∀ {β : ℝ}, β ∈ Ioo (0 : ℝ) 1 →
      rvQuantileInterval P β (X : Ω → ℝ) = {μ.quantile β} := fun hβ ↦ by
    rw [rvQuantileInterval_def]
    exact erealQuantileInterval_eq_singleton_of_continuous_of_strictMonoOn μ hcont hmono hβ
  have hφ_mono : StrictMonoOn φ (Ico 0 1) := fun α₁ h₁ α₂ h₂ hlt ↦ by
    obtain ⟨h1₁, h2₁⟩ := symm_level_mem_Ioo h₁; obtain ⟨h1₂, h2₂⟩ := symm_level_mem_Ioo h₂
    have hq_mono := Measure.strictMonoOn_quantile μ hcont
    dsimp only [φ]; linarith [hq_mono h1₂ h1₁ (by linarith), hq_mono h2₁ h2₂ (by linarith)]
  have hφ_eq : ∀ α ∈ vapnikAlphaSet P ε (X : Ω → ℝ), φ α = ε := fun α hα ↦ by
    rcases mem_vapnikAlphaSet_iff.mp hα with ⟨hα_Ico, u, hu, v, hv, huv⟩
    obtain ⟨hβ₁, hβ₂⟩ := symm_level_mem_Ioo hα_Ico
    rw [hq_eq hβ₂, mem_singleton_iff] at hu; rw [hq_eq hβ₁, mem_singleton_iff] at hv
    dsimp only [φ]; rw [← hu, ← hv, huv]
  obtain ⟨α₀, hα₀⟩ := vapnikAlphaSet_nonempty P hε X hspan
  have hset : vapnikAlphaSet P ε (X : Ω → ℝ) = {α₀} := by
    ext α; refine ⟨fun hα ↦ mem_singleton_iff.mpr ?_, fun hα ↦ mem_singleton_iff.mp hα ▸ hα₀⟩
    rcases lt_trichotomy α α₀ with hlt | rfl | hgt
    · exact absurd ((hφ_eq α hα).trans (hφ_eq α₀ hα₀).symm)
        (hφ_mono (mem_vapnikAlphaSet_iff.mp hα).1 (mem_vapnikAlphaSet_iff.mp hα₀).1 hlt).ne
    · rfl
    · exact absurd ((hφ_eq α₀ hα₀).trans (hφ_eq α hα).symm)
        (hφ_mono (mem_vapnikAlphaSet_iff.mp hα₀).1 (mem_vapnikAlphaSet_iff.mp hα).1 hgt).ne
  obtain ⟨hβ₁, hβ₂⟩ := symm_level_mem_Ioo (mem_vapnikAlphaSet_iff.mp hα₀).1
  have hmid : vapnikStatistic P ε X =
      {(μ.quantile ((1 - α₀) / 2) + μ.quantile ((1 + α₀) / 2)) / 2} := by
    rw [(vapnikQuadrangle_of_mem_alphaSet P hε X hα₀).2.2]; ext c
    rw [mem_vapnikShiftedQuantileStatistic_iff, hq_eq hβ₁, hq_eq hβ₂, mem_singleton_iff,
      mem_singleton_iff, mem_singleton_iff]
    have hdiff := hφ_eq α₀ hα₀; dsimp only [φ] at hdiff
    exact ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩
  have hcvar : cvarNormStatistic P α₀ (X : Ω → ℝ) =
      {(μ.quantile ((1 - α₀) / 2) + μ.quantile ((1 + α₀) / 2)) / 2} := by
    ext c; rw [mem_cvarNormStatistic_iff, hq_eq hβ₁, hq_eq hβ₂, mem_singleton_iff]
    simp only [mem_singleton_iff, exists_eq_left]; exact eq_comm
  exact ⟨α₀, hset, hmid.trans hcvar.symm, hmid ▸ Set.subsingleton_singleton⟩

/-- **Errata 2 Counterexample (`main.tex:681`)**: on `Fin 10` under the uniform probability
measure with `X i = 0` for `i < 7` and `X i = 2` for `i ≥ 7`, at `ε = 1 / 2`, we have
`2 / 5 ∈ vapnikAlphaSet P (1 / 2) X` and `0 ∈ cvarNormStatistic P (2 / 5) X` (hence
`0 ∈ ⋃ α ∈ vapnikAlphaSet P (1 / 2) X, cvarNormStatistic P α X`), yet
`0 ∉ vapnikStatistic P (1 / 2) X` while `1 / 2 ∈ vapnikStatistic P (1 / 2) X`. -/
theorem errata2_vapnik_statistic_counterexample :
    let P : Measure (Fin 10) := uniformOn (univ : Set (Fin 10))
    let _ : IsProbabilityMeasure P := isProbabilityMeasure_uniformOn finite_univ univ_nonempty
    let Xfun : Fin 10 → ℝ := fun i ↦ if i.val < 7 then 0 else 2
    let X : Lp ℝ 2 P := (MemLp.of_discrete).toLp Xfun
    ((2 * (1 / 2 : ℝ) : ℝ) : EReal) <
        essSup (fun i ↦ ((X : Fin 10 → ℝ) i : EReal)) P -
          essInf (fun i ↦ ((X : Fin 10 → ℝ) i : EReal)) P ∧
      (2 / 5 : ℝ) ∈ vapnikAlphaSet P (1 / 2) (X : Fin 10 → ℝ) ∧
      (0 : ℝ) ∈ cvarNormStatistic P (2 / 5) (X : Fin 10 → ℝ) ∧
      (0 : ℝ) ∈ (⋃ α ∈ vapnikAlphaSet P (1 / 2) (X : Fin 10 → ℝ),
        cvarNormStatistic P α (X : Fin 10 → ℝ)) ∧
      (0 : ℝ) ∉ vapnikStatistic P (1 / 2) X ∧
      (1 / 2 : ℝ) ∈ vapnikStatistic P (1 / 2) X := by
  let P : Measure (Fin 10) := uniformOn (univ : Set (Fin 10))
  let hP : IsProbabilityMeasure P := isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  let Xfun : Fin 10 → ℝ := fun i ↦ if i.val < 7 then 0 else 2
  let X : Lp ℝ 2 P := (MemLp.of_discrete).toLp Xfun
  have hae_eval : ∀ (i : Fin 10) (p : Fin 10 → Prop), (∀ᵐ j ∂P, p j) → p i := fun i p hp ↦ by
    by_contra hpi
    have h0 : P {i} = 0 := measure_mono_null (fun j (hj : j = i) ↦ hj ▸ hpi) (ae_iff.mp hp)
    have hcard : P.real {i} = 1 / 10 := by
      rw [measureReal_def, ProbabilityTheory.uniformOn_univ, Fintype.card_fin,
        Measure.count_singleton, ENNReal.toReal_div]; norm_num
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hcard; norm_num at hcard
  have hXeq : (X : Fin 10 → ℝ) = Xfun :=
    funext fun i ↦ hae_eval i _ (MemLp.coeFn_toLp (MemLp.of_discrete : MemLp Xfun 2 P))
  have hXae : (X : Fin 10 → ℝ) =ᵐ[P] Xfun := Eventually.of_forall (congrFun hXeq)
  have hinf_le : essInf (fun i ↦ ((X : Fin 10 → ℝ) i : EReal)) P ≤ ((0 : ℝ) : EReal) := by
    simpa only [show (X : Fin 10 → ℝ) 0 = 0 by rw [hXeq]; simp [Xfun]] using
      hae_eval 0 _ (ae_essInf_le (f := fun i ↦ ((X : Fin 10 → ℝ) i : EReal)) (μ := P))
  have hle_sup : ((2 : ℝ) : EReal) ≤ essSup (fun i ↦ ((X : Fin 10 → ℝ) i : EReal)) P := by
    simpa only [show (X : Fin 10 → ℝ) 9 = 2 by rw [hXeq]; simp [Xfun]] using
      hae_eval 9 _ (ae_le_essSup (f := fun i ↦ ((X : Fin 10 → ℝ) i : EReal)) (μ := P))
  have hspan : ((2 * (1 / 2 : ℝ) : ℝ) : EReal) <
      essSup (fun i ↦ ((X : Fin 10 → ℝ) i : EReal)) P -
        essInf (fun i ↦ ((X : Fin 10 → ℝ) i : EReal)) P :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num))
      ((by simp : ((2 : ℝ) : EReal) = ((2 : ℝ) : EReal) + (-((0 : ℝ) : EReal))) ▸
        add_le_add hle_sup (EReal.neg_le_neg_iff.mpr hinf_le))
  have hmeas : Measurable Xfun := measurable_of_finite _
  have _ := isProb_map (P := P) hmeas.aemeasurable
  have hpre_empty : ∀ s : Set ℝ, (0 : ℝ) ∉ s → (2 : ℝ) ∉ s → P.real (Xfun ⁻¹' s) = 0 :=
    fun s h0 h2 ↦ by
      rw [show Xfun ⁻¹' s = ∅ from Set.eq_empty_of_forall_notMem fun i hi ↦ by
        simp only [mem_preimage, Xfun] at hi; split_ifs at hi <;> contradiction, measureReal_empty]
  have hcard7 : (Finset.univ.filter fun i : Fin 10 ↦ i.val < 7).card = 7 := by decide
  have hpre_lt7 : ∀ s : Set ℝ, (0 : ℝ) ∈ s → (2 : ℝ) ∉ s → P.real (Xfun ⁻¹' s) = 7 / 10 :=
    fun s h0 h2 ↦ by
      rw [show Xfun ⁻¹' s =
          ((Finset.univ.filter fun i : Fin 10 ↦ i.val < 7 : Finset (Fin 10)) : Set (Fin 10)) from
          by ext i; simp only [mem_preimage, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
            true_and, Xfun]; split_ifs with h <;> simp [h, h0, h2],
        measureReal_def, ProbabilityTheory.uniformOn_univ, Fintype.card_fin,
        Measure.count_apply_finset, hcard7, ENNReal.toReal_div]; norm_num
  have hq_mem : ∀ {β x : ℝ}, β ∈ Ioo (0 : ℝ) 1 → P.real (Xfun ⁻¹' Iio x) ≤ β →
      β ≤ P.real (Xfun ⁻¹' Iic x) → x ∈ rvQuantileInterval P β Xfun := fun hβ h1 h2 ↦ by
    rw [rvQuantileInterval_def, mem_erealQuantileInterval_iff_measureReal hβ, cdf_eq_real,
      map_measureReal_apply_of_aemeasurable hmeas.aemeasurable measurableSet_Iio,
      map_measureReal_apply_of_aemeasurable hmeas.aemeasurable measurableSet_Iic]
    exact ⟨h1, h2⟩
  have h310 : (3 / 10 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h710 : (7 / 10 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hq0_lo : (0 : ℝ) ∈ rvQuantileInterval P (3 / 10) Xfun := hq_mem h310
    (by rw [hpre_empty (Iio 0) (by norm_num) (by norm_num)]; norm_num)
    (by rw [hpre_lt7 (Iic 0) (by norm_num) (by norm_num)]; norm_num)
  have hq0_hi : (0 : ℝ) ∈ rvQuantileInterval P (7 / 10) Xfun := hq_mem h710
    (by rw [hpre_empty (Iio 0) (by norm_num) (by norm_num)]; norm_num)
    (by rw [hpre_lt7 (Iic 0) (by norm_num) (by norm_num)])
  have hq1_hi : (1 : ℝ) ∈ rvQuantileInterval P (7 / 10) Xfun := hq_mem h710
    (by rw [hpre_lt7 (Iio 1) (by norm_num) (by norm_num)])
    (by rw [hpre_lt7 (Iic 1) (by norm_num) (by norm_num)])
  have hα_mem : (2 / 5 : ℝ) ∈ vapnikAlphaSet P (1 / 2) (X : Fin 10 → ℝ) := by
    rw [vapnikAlphaSet_congr_ae hXae, mem_vapnikAlphaSet_iff]
    exact ⟨⟨by norm_num, by norm_num⟩, 1,
      by simpa only [show (1 + 2 / 5 : ℝ) / 2 = 7 / 10 by norm_num] using hq1_hi, 0,
      by simpa only [show (1 - 2 / 5 : ℝ) / 2 = 3 / 10 by norm_num] using hq0_lo, by norm_num⟩
  have hcvar_mem : (0 : ℝ) ∈ cvarNormStatistic P (2 / 5) (X : Fin 10 → ℝ) := by
    rw [cvarNormStatistic_congr_ae hXae, mem_cvarNormStatistic_iff]
    exact ⟨0, by simpa only [show (1 - 2 / 5 : ℝ) / 2 = 3 / 10 by norm_num] using hq0_lo, 0,
      by simpa only [show (1 + 2 / 5 : ℝ) / 2 = 7 / 10 by norm_num] using hq0_hi, by norm_num⟩
  have hstat_eq := (vapnikQuadrangle_of_mem_alphaSet P (by norm_num : (0 : ℝ) ≤ 1 / 2) X hα_mem).2.2
  refine ⟨hspan, hα_mem, hcvar_mem, mem_iUnion₂.mpr ⟨2 / 5, hα_mem, hcvar_mem⟩, ?_, ?_⟩
  · rw [hstat_eq, mem_vapnikShiftedQuantileStatistic_iff, rvQuantileInterval_congr_ae hXae]
    rintro ⟨hneg, _⟩
    rw [show (0 : ℝ) - 1 / 2 = -1 / 2 by norm_num, show (1 - 2 / 5 : ℝ) / 2 = 3 / 10 by norm_num,
      rvQuantileInterval_def, mem_erealQuantileInterval_iff_measureReal h310, cdf_eq_real,
      map_measureReal_apply_of_aemeasurable hmeas.aemeasurable measurableSet_Iic,
      hpre_empty (Iic (-1 / 2 : ℝ)) (by norm_num) (by norm_num)] at hneg
    norm_num at hneg
  · rw [hstat_eq, mem_vapnikShiftedQuantileStatistic_iff, rvQuantileInterval_congr_ae hXae,
      rvQuantileInterval_congr_ae hXae]
    exact ⟨by simpa only [show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
        show (1 - 2 / 5 : ℝ) / 2 = 3 / 10 by norm_num] using hq0_lo,
      by simpa only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
        show (1 + 2 / 5 : ℝ) / 2 = 7 / 10 by norm_num] using hq1_hi⟩

end Section32QuantileSymmAvgQuadrangle

end Papers.arxiv_2212_09178
