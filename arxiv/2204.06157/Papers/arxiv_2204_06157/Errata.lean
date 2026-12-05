module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwu Liu, Zhiquan Bai, Hongjiang Lei,
   Gaofeng Pan, Kyeong Jin Kim, Theodoros A. Tsiftsis, "A New Rate Splitting Strategy for Uplink
   CR-NOMA Systems", arXiv:2204.06157 (v1), https://arxiv.org/abs/2204.06157. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.Defs
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import Papers.arxiv_2204_06157.BenchmarkComparison

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verified Source Discrepancies and Counterexamples for `arXiv:2204.06157v1`

This module formalizes disproofs and counterexamples under standard Lean axioms for the four
repairable formula slips in Liu et al., `arXiv:2204.06157v1` (`RS_CR_NOMA-arxiv.tex`):

1. **Theorem 1 (`RS_CR_NOMA-arxiv.tex:254`, Eq. (8), defining `μ(ν)` as used in Eq. (7))**: the
   printed branch condition `ν = 0` in `muLiteral` leaves `ν = -1` in the `otherwise` branch,
   hitting an unguarded `0 / 0` singularity (totalized to `0` in Lean instead of `η₀ * ε₁`) and
   refuting `pOutIILiteralExpr` and `pOutLiteralExpr` whenever `P₀ = P₁`.
2. **Remark 1 (`RS_CR_NOMA-arxiv.tex:290`)**: the printed quadratic asymptotics
   `pOutIIRemark1Printed` and `pOutIIIRemark1Printed` fail asymptotic equivalence against both
   `pOutIIExpr`/`pOutIIIExpr` and the true `P.real (outageEventII/III)` probabilities.
3. **QoS-SIC Benchmark (`RS_CR_NOMA-arxiv.tex:302-312`, Eq. (12) and line 312)**:
   * For `ε₀ ε₁ < 1`, the printed region `g₀ > B` has empty inner slice and the printed RHS
     `pOutIIQoSSICLiteralExpr` is strictly negative at every parameter choice.
   * For `ε₀ ε₁ ≥ 1`, line 312 prints the high-SNR limit `pOutIIQoSSICAsympExpr` as exact,
     which equals `0` at `ε₀ ε₁ = 1` whereas the finite-SNR outage probability is positive.
4. **Example 2 (`RS_CR_NOMA-arxiv.tex:344`)**: `R̃^(II)` prints `log₂(1 + 200 / 201) ≈ 1.575`,
   which is strictly less than `1`, instead of `log₂(1 + 200 / 101) ≈ 1.575`.

All repaired formulas and downstream results are proved unconditionally in `OutageProbability`,
`HighSNRAsymptotics`, and `BenchmarkComparison`; see
`README.md#formalization-notes` for full prose citations.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace Papers.arxiv_2204_06157

/-! ### Printed Expressions From `RS_CR_NOMA-arxiv.tex` Used in Disproofs -/

/-- Literal printed Remark 1 Case II quadratic approximation (`RS_CR_NOMA-arxiv.tex:290`):
`ε₀ ε₁ (1 + ε₀) (1 + ε₁) / P²` (true leading term is `ε₀ ε₁² (1 + ε₀) / (2 P²)`). -/
def pOutIIRemark1Printed (P ε₀ ε₁ : ℝ) : ℝ :=
  ε₀ * ε₁ * (1 + ε₀) * (1 + ε₁) / P ^ 2

theorem pOutIIRemark1Printed_def (P ε₀ ε₁ : ℝ) :
    pOutIIRemark1Printed P ε₀ ε₁ = ε₀ * ε₁ * (1 + ε₀) * (1 + ε₁) / P ^ 2 := by rfl

/-- Literal printed Remark 1 Case III quadratic approximation (`RS_CR_NOMA-arxiv.tex:290`):
`ε₀ ε₁ (1 + ε₀) / P²` (true leading term is `ε₀ ε₁ (1 + ε₀ / 2) / P²`). -/
def pOutIIIRemark1Printed (P ε₀ ε₁ : ℝ) : ℝ :=
  ε₀ * ε₁ * (1 + ε₀) / P ^ 2

theorem pOutIIIRemark1Printed_def (P ε₀ ε₁ : ℝ) :
    pOutIIIRemark1Printed P ε₀ ε₁ = ε₀ * ε₁ * (1 + ε₀) / P ^ 2 := by rfl

/-- Literal printed QoS-SIC rate `log₂(1 + 200 / 201)` in Example 2
(`RS_CR_NOMA-arxiv.tex:344`). -/
def example2PrintedQoSRate : ℝ := Real.logb 2 (1 + 200 / 201)

theorem example2PrintedQoSRate_def :
    example2PrintedQoSRate = Real.logb 2 (1 + 200 / 201) := by rfl

/-! ### Private Helpers -/

private lemma ratio_ne_one_not_isEquivalent {u v : ℝ → ℝ} {c : ℝ}
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hdiv : ∀ᶠ P in atTop, u P / v P = c) : ¬ (u ~[atTop] v) := by
  intro heq
  have hv_ne : ∀ᶠ P in atTop, v P ≠ 0 := hdiv.mono fun P hP h0 ↦ by
    rw [h0, div_zero] at hP
    exact hc0 hP.symm
  have hlim1 : Tendsto (fun P ↦ u P / v P) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hv_ne).mp heq
  have hlimc : Tendsto (fun P ↦ u P / v P) atTop (𝓝 c) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ c) atTop (𝓝 c)).congr'
      (hdiv.mono fun _ h ↦ h.symm)
  exact hc1 (tendsto_nhds_unique hlimc hlim1)

/-! ### Erratum 1: Theorem 1 / Corollary 1 `μ(ν)` Singular Branch at `ν = -1` -/

/-- At `(η₀, ε₁, ν) = (1, 1, 0)`, `muLiteral` returns `1`, whereas the integral
`∫_{1}^{2} exp(-(0 + 1)y) dy` equals `exp (-1) - exp (-2) < 1`. -/
theorem muLiteral_zero_ne_integral :
    muLiteral 1 1 0 ≠ ∫ y in (1 : ℝ)..2, Real.exp (-((0 + 1) * y)) := by
  rw [show (2 : ℝ) = 1 * (1 + 1) by norm_num, ← muRepaired_eq_intervalIntegral,
    muLiteral_zero, muRepaired_def, ite_eq_right (by norm_num)]
  simp only [mul_one, zero_add, div_one]
  have hexp1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp2 : 0 < Real.exp (-1 * (1 + 1)) := Real.exp_pos _
  linarith

/-- At `(η₀, ε₁, ν) = (1, 1, -1)`, `muLiteral` enters the `otherwise` branch and hits the
unguarded `0 / 0` singularity `(exp 0 - exp 0) / (-1 + 1)`, which evaluates to `0` under Lean's
totalized division convention, whereas `∫_{1}^{2} exp(-(-1 + 1)y) dy` equals
`muRepaired 1 1 (-1) = 1`. -/
theorem muLiteral_neg_one_ne_integral :
    muLiteral 1 1 (-1) ≠ ∫ y in (1 : ℝ)..2, Real.exp (-((-1 + 1) * y)) := by
  rw [show (2 : ℝ) = 1 * (1 + 1) by norm_num, ← muRepaired_eq_intervalIntegral,
    muLiteral_neg_one, muRepaired_neg_one]
  norm_num

/-- Whenever `P₀ = P₁ > 0` and `Rhat₀, Rhat₁ > 0`, `μ(-P₀ / P₁) = μ(-1)` in the printed
formula `pOutIILiteralExpr` enters the `otherwise` branch with zero denominator `-1 + 1 = 0`.
Evaluating this unguarded `0 / 0` expression to `0` under Lean's totalized division convention
(instead of `η₀ * ε₁`), `pOutIILiteralExpr` strictly exceeds the true Case II outage probability
`P.real (outageEventII ...)` by `exp(-(ε₀ + ε₁ + ε₀ ε₁) / P₀) * η₀ * ε₁ > 0`. -/
theorem pOutIILiteralExpr_ne_outageProbII {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    pOutIILiteralExpr P₀ P₀ Rhat₀ Rhat₁ ≠
      P.real (outageEventII P₀ P₀ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) := by
  rw [outageProbII_eq_pOutIIExpr hP₀ hP₀ hR₀ hR₁ hh, pOutIILiteralExpr_def, pOutIIExpr_def]
  have hε₀ := targetSnr_pos hR₀
  have hε₁ := targetSnr_pos hR₁
  have hη₀ := etaParam_pos hε₀ hP₀
  have h1 : 0 < 1 / (P₀ * etaParam (targetSnr Rhat₀) P₀) := by positivity
  rw [muRepaired_eq_muLiteral_of_pos h1, neg_div_self hP₀.ne',
    muLiteral_neg_one, muRepaired_neg_one]
  have hgap : 0 < Real.exp (-(targetSnr Rhat₀ + targetSnr Rhat₁ +
      targetSnr Rhat₀ * targetSnr Rhat₁) / P₀) *
      (etaParam (targetSnr Rhat₀) P₀ * targetSnr Rhat₁) := by positivity
  linarith

/-- Whenever `P₀ = P₁ > 0` and `Rhat₀, Rhat₁ > 0`, `μ(-P₀ / P₁) = μ(-1)` in `pOutLiteralExpr`
hits the unguarded `0 / 0` denominator `-1 + 1 = 0` (totalized to `0` in Lean instead of
`η₀ * ε₁`), so `pOutLiteralExpr` disagrees with the true total RS outage probability
`P.real (outageEventRS ...)`. -/
theorem pOutLiteralExpr_ne_outageProbRS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    pOutLiteralExpr P₀ P₀ Rhat₀ Rhat₁ ≠
      P.real (outageEventRS P₀ P₀ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) := by
  rw [outageProbRS_eq_pOutExpr hP₀ hP₀ hR₀ hR₁ hh, pOutLiteralExpr_def, pOutExpr_def]
  have hε₀ := targetSnr_pos hR₀
  have hε₁ := targetSnr_pos hR₁
  have hη₀ := etaParam_pos hε₀ hP₀
  rw [neg_div_self hP₀.ne', muLiteral_neg_one, muRepaired_neg_one]
  have hgap : 0 < Real.exp (-(targetSnr Rhat₀ + targetSnr Rhat₁ +
      targetSnr Rhat₀ * targetSnr Rhat₁) / P₀) *
      (etaParam (targetSnr Rhat₀) P₀ * targetSnr Rhat₁) := by positivity
  linarith

/-- When `P₀ ≠ P₁` (with `0 < P₀, 0 < P₁, 0 < Rhat₀`), `pOutIILiteralExpr` agrees with
`pOutIIExpr`. -/
theorem pOutIILiteralExpr_eq_pOutIIExpr_of_ne {P₀ P₁ Rhat₀ Rhat₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hne : P₀ ≠ P₁) :
    pOutIILiteralExpr P₀ P₁ Rhat₀ Rhat₁ = pOutIIExpr P₀ P₁ Rhat₀ Rhat₁ := by
  have hε₀ := targetSnr_pos hR₀
  have hη₀ := etaParam_pos hε₀ hP₀
  have hpos₁ : 0 < 1 / (P₁ * etaParam (targetSnr Rhat₀) P₀) := by positivity
  have hne0 : -P₀ / P₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hP₀.ne') hP₁.ne'
  have hne_neg1 : -P₀ / P₁ ≠ -1 := by
    intro h
    apply hne
    have h1 := congrArg (· * P₁) h
    rw [div_mul_cancel₀ _ hP₁.ne'] at h1
    linarith
  rw [pOutIILiteralExpr_def, pOutIIExpr_def, ← muRepaired_eq_muLiteral_of_pos hpos₁]
  congr 2
  rw [muLiteral_def, muRepaired_def, ite_eq_right hne0, ite_eq_right hne_neg1]

/-! ### Erratum 2: Remark 1 Quadratic Asymptotics -/

/-- Remark 1 Case II disproof (`RS_CR_NOMA-arxiv.tex:290`): the true Case II outage expression
`pOutIIExpr P P Rhat₀ Rhat₁` is NOT asymptotically equivalent to the printed quadratic term
`ε₀ ε₁ (1 + ε₀)(1 + ε₁) / P²` (their ratio converges to `ε₁ / (2 (1 + ε₁)) < 1`). -/
theorem not_isEquivalent_pOutII_remark1Printed {Rhat₀ Rhat₁ : ℝ}
    (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    ¬ ((fun P ↦ pOutIIExpr P P Rhat₀ Rhat₁) ~[atTop]
        (fun P ↦ pOutIIRemark1Printed P (targetSnr Rhat₀) (targetSnr Rhat₁))) := by
  let ε₀ := targetSnr Rhat₀
  let ε₁ := targetSnr Rhat₁
  have hε₀ : 0 < ε₀ := targetSnr_pos hR₀
  have hε₁ : 0 < ε₁ := targetSnr_pos hR₁
  intro heq
  have htrue := pOutIIExpr_diag_isEquivalent hR₀ hR₁
  have hratio : (fun P ↦ (ε₀ * ε₁ ^ 2 * (1 + ε₀) / (2 * P ^ 2))) ~[atTop]
      (fun P ↦ pOutIIRemark1Printed P ε₀ ε₁) := htrue.symm.trans heq
  refine ratio_ne_one_not_isEquivalent (c := ε₁ / (2 * (1 + ε₁)))
      (by positivity) ?_ ?_ hratio
  · rw [ne_eq, div_eq_one_iff_eq (by positivity)]; linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    rw [pOutIIRemark1Printed_def]
    field_simp [hε₀.ne', hε₁.ne', hP.ne']

/-- Probability-level Remark 1 Case II disproof for proper complex Gaussian fading. -/
theorem not_isEquivalent_outageProbII_remark1Printed {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h : Ω → Fin 2 → ℂ} {Rhat₀ Rhat₁ : ℝ}
    (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) μ) :
    ¬ ((fun P ↦ μ.real (outageEventII P P Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)))) ~[atTop]
        (fun P ↦ pOutIIRemark1Printed P (targetSnr Rhat₀) (targetSnr Rhat₁))) := by
  intro heq
  refine not_isEquivalent_pOutII_remark1Printed hR₀ hR₁ (heq.congr_left ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
  exact outageProbII_eq_pOutIIExpr hP hP hR₀ hR₁ hh

/-- Remark 1 Case III disproof (`RS_CR_NOMA-arxiv.tex:290`): the true Case III outage
expression `pOutIIIExpr P P Rhat₀ Rhat₁` is NOT asymptotically equivalent to the printed
quadratic term `ε₀ ε₁ (1 + ε₀) / P²` (ratio converges to `(1 + ε₀ / 2) / (1 + ε₀) < 1`). -/
theorem not_isEquivalent_pOutIII_remark1Printed {Rhat₀ Rhat₁ : ℝ}
    (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁) :
    ¬ ((fun P ↦ pOutIIIExpr P P Rhat₀ Rhat₁) ~[atTop]
        (fun P ↦ pOutIIIRemark1Printed P (targetSnr Rhat₀) (targetSnr Rhat₁))) := by
  let ε₀ := targetSnr Rhat₀
  let ε₁ := targetSnr Rhat₁
  have hε₀ : 0 < ε₀ := targetSnr_pos hR₀
  have hε₁ : 0 < ε₁ := targetSnr_pos hR₁
  intro heq
  have htrue := pOutIIIExpr_diag_isEquivalent hR₀ hR₁
  have hratio : (fun P ↦ (ε₀ * ε₁ * (1 + ε₀ / 2) / P ^ 2)) ~[atTop]
      (fun P ↦ pOutIIIRemark1Printed P ε₀ ε₁) := htrue.symm.trans heq
  refine ratio_ne_one_not_isEquivalent (c := (1 + ε₀ / 2) / (1 + ε₀))
      (by positivity) ?_ ?_ hratio
  · rw [ne_eq, div_eq_one_iff_eq (by positivity)]; linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    rw [pOutIIIRemark1Printed_def]
    field_simp [hε₀.ne', hε₁.ne', hP.ne']

/-- Probability-level Remark 1 Case III disproof for proper complex Gaussian fading. -/
theorem not_isEquivalent_outageProbIII_remark1Printed {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h : Ω → Fin 2 → ℂ} {Rhat₀ Rhat₁ : ℝ}
    (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) μ) :
    ¬ ((fun P ↦ μ.real (outageEventIII P P Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1)))) ~[atTop]
        (fun P ↦ pOutIIIRemark1Printed P (targetSnr Rhat₀) (targetSnr Rhat₁))) := by
  intro heq
  refine not_isEquivalent_pOutIII_remark1Printed hR₀ hR₁ (heq.congr_left ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
  exact outageProbIII_eq_pOutIIIExpr hP hP hR₀ hR₁ hh

/-! ### Erratum 3: QoS-SIC Case II Benchmark (Eq. (12) & Line 312) -/

/-- Eq. (12) region defect (`RS_CR_NOMA-arxiv.tex:303`): when `ε₀ ε₁ < 1` and `g₀ > B`
(`B = η₀ (1 + ε₁) / (1 - ε₀ ε₁)`), the inner QoS-SIC slice `{g₁ | L g₀ < g₁ < U g₀}`
is empty. -/
theorem qosSIC_above_B_empty {P₀ P₁ Rhat₀ Rhat₁ g₀ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀)
    (hprod : targetSnr Rhat₀ * targetSnr Rhat₁ < 1)
    (hg₀ : etaParam (targetSnr Rhat₀) P₀ * (1 + targetSnr Rhat₁) /
      (1 - targetSnr Rhat₀ * targetSnr Rhat₁) < g₀) :
    ¬ ∃ g₁ : ℝ, (P₀ / targetSnr Rhat₀ * g₀ - 1) / P₁ < g₁ ∧
      g₁ < targetSnr Rhat₁ * (1 + P₀ * g₀) / P₁ := by
  rintro ⟨g₁, h1, h2⟩
  have hlt := (qosSIC_bounds_lt_iff_below hP₀ hP₁ (targetSnr_pos hR₀) hprod).mp (h1.trans h2)
  exact (not_lt.mpr hg₀.le) hlt

/-- Eq. (12) sign disproof (`RS_CR_NOMA-arxiv.tex:305`): for all positive powers and target rates
with `ε₀ ε₁ < 1`, the printed expression `pOutIIQoSSICLiteralExpr` is strictly negative. -/
theorem pOutIIQoSSICLiteralExpr_neg {P₀ P₁ Rhat₀ Rhat₁ : ℝ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hprod : targetSnr Rhat₀ * targetSnr Rhat₁ < 1) :
    pOutIIQoSSICLiteralExpr P₀ P₁ Rhat₀ Rhat₁ < 0 := by
  set ε₀ := targetSnr Rhat₀; set ε₁ := targetSnr Rhat₁
  set η₀ := etaParam ε₀ P₀; set η₁ := etaParam ε₁ P₁
  set B := η₀ * (1 + ε₁) / (1 - ε₀ * ε₁)
  have hε₀ := targetSnr_pos hR₀; have hε₁ := targetSnr_pos hR₁
  have hη₀ := etaParam_pos hε₀ hP₀; have hη₁ := etaParam_pos hε₁ hP₁
  have h1m : 0 < 1 - targetSnr Rhat₀ * targetSnr Rhat₁ := sub_pos.mpr hprod
  have hexp_eq : 1 / P₁ - (1 / (P₁ * η₀) + 1) * B = -η₁ - (P₀ * η₁ + 1) * B := by
    dsimp only [B, η₀, η₁, ε₀, ε₁]; rw [etaParam_def, etaParam_def]
    field_simp [hP₀.ne', hP₁.ne', hε₀.ne', h1m.ne']; ring
  have hd_lt : P₀ * η₁ + 1 < 1 / (P₁ * η₀) + 1 := by
    dsimp only [η₀, η₁, ε₀, ε₁]; rw [etaParam_def, etaParam_def]
    have hmul : P₀ * (targetSnr Rhat₁ / P₁) < P₀ / (P₁ * targetSnr Rhat₀) := by
      rw [show P₀ * (targetSnr Rhat₁ / P₁) = P₀ * targetSnr Rhat₁ / P₁ by ring,
        show P₀ / (P₁ * targetSnr Rhat₀) = (P₀ / targetSnr Rhat₀) / P₁ by ring,
        div_lt_div_iff_of_pos_right hP₁, lt_div_iff₀ hε₀]
      nlinarith [mul_lt_mul_of_pos_left hprod hP₀]
    have hrew : 1 / (P₁ * (targetSnr Rhat₀ / P₀)) = P₀ / (P₁ * targetSnr Rhat₀) := by
      field_simp [hP₀.ne', hP₁.ne', hε₀.ne']
    linarith [hrew]
  have hd_pos₁ : 0 < 1 / (P₁ * η₀) + 1 := by positivity
  have hd_pos₂ : 0 < P₀ * η₁ + 1 := by positivity
  rw [pOutIIQoSSICLiteralExpr_def]
  change Real.exp (1 / P₁ - (1 / (P₁ * η₀) + 1) * B) / (1 / (P₁ * η₀) + 1) -
      Real.exp (-η₁ - (P₀ * η₁ + 1) * B) / (P₀ * η₁ + 1) < 0
  rw [hexp_eq, sub_neg]
  exact div_lt_div_of_pos_left (Real.exp_pos _) hd_pos₂ hd_lt

/-- Eq. (12) disproof against the true QoS-SIC Case II outage probability when `ε₀ ε₁ < 1`. -/
theorem pOutIIQoSSICLiteralExpr_ne_outageProbIIQoSSIC {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hprod : targetSnr Rhat₀ * targetSnr Rhat₁ < 1)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    pOutIIQoSSICLiteralExpr P₀ P₁ Rhat₀ Rhat₁ ≠
      P.real (outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) := by
  have hneg := pOutIIQoSSICLiteralExpr_neg hP₀ hP₁ hR₀ hR₁ hprod
  have hpos : 0 < P.real (outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁
      (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) :=
    (outageProbII_eq_pOutIIExpr hP₀ hP₁ hR₀ hR₁ hh ▸ pOutIIExpr_pos hP₀ hP₁ hR₀ hR₁).trans
      (outageProbII_lt_outageProbIIQoSSIC hP₀ hP₁ hR₀ hR₁ hh)
  linarith

/-- Line 312 disproof (`RS_CR_NOMA-arxiv.tex:312`): when `ε₀ ε₁ = 1` (e.g. `Rhat₀ = Rhat₁ = 1`),
the printed formula `pOutIIQoSSICAsympExpr` evaluates to `0`, whereas the actual finite-SNR
QoS-SIC Case II outage probability is strictly positive. -/
theorem pOutIIQoSSICAsympExpr_ne_outageProbIIQoSSIC_of_prod_eq_one {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {P₀ P₁ Rhat₀ Rhat₁ : ℝ} {h : Ω → Fin 2 → ℂ}
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hR₀ : 0 < Rhat₀) (hR₁ : 0 < Rhat₁)
    (hprod : targetSnr Rhat₀ * targetSnr Rhat₁ = 1)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P) :
    pOutIIQoSSICAsympExpr P₀ P₁ Rhat₀ Rhat₁ = 0 ∧
      0 < P.real (outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁
        (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) ∧
      pOutIIQoSSICAsympExpr P₀ P₁ Rhat₀ Rhat₁ ≠
        P.real (outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁
          (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) := by
  have hzero : pOutIIQoSSICAsympExpr P₀ P₁ Rhat₀ Rhat₁ = 0 := by
    rw [pOutIIQoSSICAsympExpr_def, hprod]; simp
  have hpos : 0 < P.real (outageEventIIQoSSIC P₀ P₁ Rhat₀ Rhat₁
      (fun ω ↦ channelGain (h ω 0)) (fun ω ↦ channelGain (h ω 1))) :=
    (outageProbII_eq_pOutIIExpr hP₀ hP₁ hR₀ hR₁ hh ▸ pOutIIExpr_pos hP₀ hP₁ hR₀ hR₁).trans
      (outageProbII_lt_outageProbIIQoSSIC hP₀ hP₁ hR₀ hR₁ hh)
  exact ⟨hzero, hpos, by linarith⟩

/-! ### Erratum 4: Example 2 `200 / 201` Typo -/

/-- Example 2 disproof (`RS_CR_NOMA-arxiv.tex:344`): the printed expression
`log₂(1 + 200 / 201)` is strictly less than `1` (hence inconsistent with `≈ 1.575`), whereas
the true QoS-SIC rate `rateIIQoSSIC 10 20 10 10 = log₂(1 + 200 / 101)` lies in `(1.575, 1.576)`. -/
theorem example2_printed_rate_lt_one_and_ne :
    example2PrintedQoSRate < 1 ∧
      example2PrintedQoSRate ≠ rateIIQoSSIC 10 20 10 10 ∧
      (1.575 : ℝ) < rateIIQoSSIC 10 20 10 10 := by
  have hlt1 : example2PrintedQoSRate < 1 := by
    rw [example2PrintedQoSRate_def, Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    norm_num
  have h2 := example2_rates
  exact ⟨hlt1, by linarith [h2.2.2.1], h2.2.2.1⟩

/-! ### Joint Standing-Hypothesis Non-Vacuity Witness -/

/-- Concrete intended-domain non-vacuity witness: `exists_crNomaChannel_witness` together with
positive powers and target rates realizes every Erratum hypothesis simultaneously in both the
`ε₀ ε₁ < 1` and `ε₀ ε₁ = 1` regimes. -/
theorem exists_nondegenerate_errata_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (h : Ω → Fin 2 → ℂ),
      HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0 1) P ∧
      let P₀ : ℝ := 1; let P₁ : ℝ := 1
      let R₀_eq : ℝ := 1; let R₁_eq : ℝ := 1
      let R₀_lt : ℝ := Real.logb 2 (3 / 2); let R₁_lt : ℝ := Real.logb 2 (3 / 2)
      0 < P₀ ∧ 0 < P₁ ∧ 0 < R₀_eq ∧ 0 < R₁_eq ∧ 0 < R₀_lt ∧ 0 < R₁_lt ∧
        targetSnr R₀_eq * targetSnr R₁_eq = 1 ∧
        targetSnr R₀_lt * targetSnr R₁_lt < 1 := by
  obtain ⟨Ω, instM, P, instP, h, hh⟩ := exists_crNomaChannel_witness
  refine ⟨Ω, instM, P, instP, h, hh, ?_⟩
  have hrlt : 0 < Real.logb 2 (3 / 2 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
  have hts : targetSnr (Real.logb 2 (3 / 2 : ℝ)) = 1 / 2 := by
    rw [targetSnr_def, Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hts1 : targetSnr 1 = 1 := by rw [targetSnr_def]; norm_num
  refine ⟨one_pos, one_pos, one_pos, one_pos, hrlt, hrlt, ?_, ?_⟩ <;>
    simp only [hts1, hts] <;> norm_num

end Papers.arxiv_2204_06157

end

end
