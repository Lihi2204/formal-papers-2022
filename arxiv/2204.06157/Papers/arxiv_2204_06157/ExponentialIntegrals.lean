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

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2204_06157.OutageExpressions

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Exponential Integration for Uplink CR-NOMA Outage Analysis

This module provides reusable Fubini disintegration lemmas for independent unit-rate
exponential random variables `g₀, g₁ ~ expMeasure 1`, slice probability formulas, improper
and interval exponential integrals, and the integral characterization of `muRepaired`.

## Main declarations

* `Papers.arxiv_2204_06157.intervalIntegral_exp_neg_mul`,
  `Papers.arxiv_2204_06157.muRepaired_eq_intervalIntegral`,
  `Papers.arxiv_2204_06157.integral_exp_add_neg_mul_Ioi`,
  `Papers.arxiv_2204_06157.integrableOn_exp_add_neg_mul_Ioi`: closed-form interval and
  half-line exponential integrals.
* `Papers.arxiv_2204_06157.measureReal_Ioo_expMeasure_one`,
  `Papers.arxiv_2204_06157.measureReal_Ico_expMeasure_one`,
  `Papers.arxiv_2204_06157.measureReal_Iio_expMeasure_one`,
  `Papers.arxiv_2204_06157.measureReal_Iic_expMeasure_one`,
  `Papers.arxiv_2204_06157.measureReal_Ioi_expMeasure_one`: exact slice probabilities for
  `expMeasure 1`.
* `Papers.arxiv_2204_06157.measureReal_prod_expMeasure_one`,
  `Papers.arxiv_2204_06157.measureReal_strip_Ioo`,
  `Papers.arxiv_2204_06157.measureReal_strip_Ioo_left_le`,
  `Papers.arxiv_2204_06157.measureReal_strip_Iio_Ioc`,
  `Papers.arxiv_2204_06157.measureReal_strip_Ioi_bounded`,
  `Papers.arxiv_2204_06157.measureReal_strip_Ioi_gt`: bivariate Fubini formulas for
  independent `expMeasure 1` channel gains.

## Source correspondence

* `RS_CR_NOMA-arxiv.tex`, `arXiv:2204.06157v1`:
  * Appendix (`RS_CR_NOMA-arxiv.tex:384-409`): Fubini double-integral reduction and closed-form
    exponential evaluation.
  * Section III (`RS_CR_NOMA-arxiv.tex:246-288`): integral representation of `μ(ν)`.
  * Section IV (`RS_CR_NOMA-arxiv.tex:301-322`): benchmark and conditional outage integrals.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2204_06157

/-! ### Interval and Half-Line Exponential Integrals -/

/-- Closed-form exponential integral over `a..b`:
`∫ y in a..b, exp (-(c * y))` equals `b - a` when `c = 0`, and
`(exp (-(c * a)) - exp (-(c * b))) / c` otherwise. -/
theorem intervalIntegral_exp_neg_mul (c a b : ℝ) :
    ∫ y in a..b, Real.exp (-(c * y)) =
      if c = 0 then b - a else (Real.exp (-(c * a)) - Real.exp (-(c * b))) / c := by
  by_cases hc : c = 0
  · rw [ite_eq_left hc]
    simp [hc]
  · rw [ite_eq_right hc]
    let F : ℝ → ℝ := fun y ↦ -(Real.exp (-(c * y)) / c)
    have hderiv : ∀ y ∈ Set.uIcc a b, HasDerivAt F (Real.exp (-(c * y))) y := by
      intro y _
      have h1 : HasDerivAt (fun t : ℝ ↦ -(c * t)) (-c) y := by
        simpa [neg_mul] using (hasDerivAt_id y).const_mul (-c)
      have h2 := (h1.exp.div_const c).neg
      convert h2 using 1
      field_simp [hc]
    have hint : IntervalIntegrable (fun y : ℝ ↦ Real.exp (-(c * y))) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F]
    ring

/-- Integral representation of the repaired auxiliary function `μ(ν)` for all `ν : ℝ`. -/
theorem muRepaired_eq_intervalIntegral (η₀ ε₁ ν : ℝ) :
    muRepaired η₀ ε₁ ν = ∫ y in η₀..(η₀ * (1 + ε₁)), Real.exp (-((ν + 1) * y)) := by
  rw [intervalIntegral_exp_neg_mul, muRepaired_def]
  by_cases hν : ν = -1
  · have hc : ν + 1 = 0 := by linarith
    rw [ite_eq_left hν, ite_eq_left hc]
    ring
  · have hc : ν + 1 ≠ 0 := by intro h; apply hν; linarith
    rw [ite_eq_right hν, ite_eq_right hc]
    congr 1
    ring_nf

/-- For `0 < c`, `y ↦ exp (d - c * y)` is integrable on `Set.Ioi a`. -/
theorem integrableOn_exp_add_neg_mul_Ioi (d : ℝ) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (d - c * y)) (Set.Ioi a) := by
  have h1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-c * y)) (Set.Ioi a) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) a
  have h2 : IntegrableOn (fun y : ℝ ↦ Real.exp d * Real.exp (-c * y)) (Set.Ioi a) :=
    h1.const_mul (Real.exp d)
  refine h2.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [sub_eq_add_neg, Real.exp_add, neg_mul]

/-- Closed-form exponential integral on `(a, ∞)`: for `0 < c`,
`∫ y in Set.Ioi a, exp (d - c * y) = exp (d - c * a) / c`. -/
theorem integral_exp_add_neg_mul_Ioi (d : ℝ) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫ y in Set.Ioi a, Real.exp (d - c * y) = Real.exp (d - c * a) / c := by
  have h_eq : Set.EqOn (fun y : ℝ ↦ Real.exp (d - c * y))
      (fun y : ℝ ↦ Real.exp d * Real.exp (-c * y)) (Set.Ioi a) := by
    intro y _
    dsimp only
    rw [sub_eq_add_neg, Real.exp_add, neg_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq, integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hc) a]
  rw [sub_eq_add_neg, Real.exp_add, neg_mul]
  field_simp [hc.ne']

/-! ### Slice Probabilities for `expMeasure 1` -/

private lemma expMeasure_one_isProb : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private lemma expMeasure_one_nullSingleton : NullSingletonClass (expMeasure (1 : ℝ)) :=
  TauCeti.Probability.nullSingletonClass_expMeasure 1

/-- `(expMeasure 1).real (Set.Ioi a) = exp (-a)` for `0 ≤ a`. -/
theorem measureReal_Ioi_expMeasure_one {a : ℝ} (ha : 0 ≤ a) :
    (expMeasure 1).real (Set.Ioi a) = Real.exp (-a) := by
  rw [TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one a, ite_eq_left ha]
  simp

/-- `(expMeasure 1).real (Set.Ici a) = exp (-a)` for `0 ≤ a`. -/
theorem measureReal_Ici_expMeasure_one {a : ℝ} (ha : 0 ≤ a) :
    (expMeasure 1).real (Set.Ici a) = Real.exp (-a) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := expMeasure_one_isProb
  have _ : NullSingletonClass (expMeasure (1 : ℝ)) := expMeasure_one_nullSingleton
  rw [← Set.Ioi_union_left,
    measureReal_union (Set.disjoint_singleton_right.2 (Set.notMem_Ioi.2 le_rfl))
      (measurableSet_singleton a),
    measureReal_Ioi_expMeasure_one ha]
  simp [measureReal_def]

/-- `(expMeasure 1).real (Set.Iio u) = 1 - exp (-u)` for `0 ≤ u`. -/
theorem measureReal_Iio_expMeasure_one {u : ℝ} (hu : 0 ≤ u) :
    (expMeasure 1).real (Set.Iio u) = 1 - Real.exp (-u) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := expMeasure_one_isProb
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ,
    measureReal_Ici_expMeasure_one hu]

/-- `(expMeasure 1).real (Set.Iic u) = 1 - exp (-u)` for `0 ≤ u`. -/
theorem measureReal_Iic_expMeasure_one {u : ℝ} (hu : 0 ≤ u) :
    (expMeasure 1).real (Set.Iic u) = 1 - Real.exp (-u) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := expMeasure_one_isProb
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
    measureReal_Ioi_expMeasure_one hu]

/-- `(expMeasure 1).real (Set.Ioo l u) = exp (-l) - exp (-u)` for `0 ≤ l ≤ u`. -/
theorem measureReal_Ioo_expMeasure_one {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) :
    (expMeasure 1).real (Set.Ioo l u) = Real.exp (-l) - Real.exp (-u) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := expMeasure_one_isProb
  rcases eq_or_lt_of_le hlu with rfl | hlt
  · simp
  · have hdiff : Set.Ioo l u = Set.Ioi l \ Set.Ici u := by
      ext x; simp
    rw [hdiff, measureReal_sdiff (fun x hx ↦ lt_of_lt_of_le hlt hx) measurableSet_Ici
        (measure_ne_top _ _),
      measureReal_Ioi_expMeasure_one hl, measureReal_Ici_expMeasure_one (hl.trans hlu)]

/-- `(expMeasure 1).real (Set.Ico l u) = exp (-l) - exp (-u)` for `0 ≤ l ≤ u`. -/
theorem measureReal_Ico_expMeasure_one {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) :
    (expMeasure 1).real (Set.Ico l u) = Real.exp (-l) - Real.exp (-u) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := expMeasure_one_isProb
  have hdiff : Set.Ico l u = Set.Ici l \ Set.Ici u := by
    ext x
    simp only [mem_Ico, mem_sdiff, mem_Ici, not_le]
  rw [hdiff, measureReal_sdiff (fun x hx ↦ le_trans hlu hx) measurableSet_Ici
      (measure_ne_top _ _),
    measureReal_Ici_expMeasure_one hl, measureReal_Ici_expMeasure_one (hl.trans hlu)]

/-! ### Master Bivariate Fubini Disintegration Lemmas -/

/-- Master bivariate Fubini formula for independent unit-rate exponential variables
`g₀, g₁ ~ expMeasure 1`: for any measurable `S : Set (ℝ × ℝ)`,
`P.real {ω | (g₀ ω, g₁ ω) ∈ S} = ∫ y in Ioi 0, (expMeasure 1).real {x | (y, x) ∈ S} * exp (-y)`. -/
theorem measureReal_prod_expMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g₀ g₁ : Ω → ℝ}
    (hind : IndepFun g₀ g₁ P) (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    P.real {ω | (g₀ ω, g₁ ω) ∈ S} =
      ∫ y in Set.Ioi (0 : ℝ), (expMeasure 1).real {x : ℝ | (y, x) ∈ S} * Real.exp (-y) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := expMeasure_one_isProb
  have _ : IsProbabilityMeasure P := hg₀.isProbabilityMeasure
  have hpair := hind.hasLaw_prod hg₀ hg₁
  have hpre : P.real {ω | (g₀ ω, g₁ ω) ∈ S} = ((expMeasure 1).prod (expMeasure 1)).real S := by
    rw [measureReal_def, measureReal_def, ← hpair.map_eq,
      Measure.map_apply_of_aemeasurable hpair.aemeasurable hS]
    rfl
  rw [hpre, ← integral_indicator_one hS]
  have hint_ind : Integrable (S.indicator (1 : ℝ × ℝ → ℝ))
      ((expMeasure 1).prod (expMeasure 1)) :=
    (integrable_const (1 : ℝ)).indicator hS
  rw [integral_prod _ hint_ind]
  have hinner : ∀ y : ℝ,
      (∫ x : ℝ, S.indicator (1 : ℝ × ℝ → ℝ) (y, x) ∂expMeasure 1) =
        (expMeasure 1).real {x : ℝ | (y, x) ∈ S} := by
    intro y
    have hslice : MeasurableSet {x : ℝ | (y, x) ∈ S} :=
      hS.preimage (measurable_const.prodMk measurable_id)
    have hind_eq : (fun x : ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ) (y, x)) =
        {x : ℝ | (y, x) ∈ S}.indicator 1 := by
      funext x
      by_cases hx : (y, x) ∈ S
      · simp [Set.indicator_of_mem, hx]
      · simp [Set.indicator_of_notMem, hx]
    rw [hind_eq, integral_indicator_one hslice]
  simp_rw [hinner]
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  simp only [smul_eq_mul, one_mul]
  ring

private lemma measureReal_strip_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g₀ g₁ : Ω → ℝ}
    (hind : IndepFun g₀ g₁ P) (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) {A : Set ℝ} (hA : MeasurableSet A)
    (hA_pos : A ⊆ Set.Ioi (0 : ℝ)) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {f : ℝ → ℝ}
    (hf_in : ∀ y ∈ A, (expMeasure 1).real {x : ℝ | (y, x) ∈ S} = f y)
    (hf_out : ∀ y ∉ A, {x : ℝ | (y, x) ∈ S} = ∅) :
    P.real {ω | (g₀ ω, g₁ ω) ∈ S} = ∫ y in A, f y * Real.exp (-y) := by
  rw [measureReal_prod_expMeasure_one hind hg₀ hg₁ hS]
  have h_eq : Set.EqOn
      (fun y : ℝ ↦ (expMeasure 1).real {x : ℝ | (y, x) ∈ S} * Real.exp (-y))
      (A.indicator (fun y : ℝ ↦ f y * Real.exp (-y)))
      (Set.Ioi (0 : ℝ)) := by
    intro y _
    dsimp only
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy, hf_in y hy]
    · rw [Set.indicator_of_notMem hy, hf_out y hy]
      simp
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq, setIntegral_indicator hA,
    Set.inter_eq_right.mpr hA_pos]

/-- Bounded Fubini strip formula with open inner bounds `L y < g₁ < U y`:
when `0 ≤ a ≤ b` and `0 ≤ L y ≤ U y` for `y ∈ (a, b)`,
`P.real {ω | a < g₀ ω ∧ g₀ ω < b ∧ L (g₀ ω) < g₁ ω ∧ g₁ ω < U (g₀ ω)} =
 ∫ y in a..b, (exp (-(L y)) - exp (-(U y))) * exp (-y)`. -/
theorem measureReal_strip_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g₀ g₁ : Ω → ℝ}
    (hind : IndepFun g₀ g₁ P) (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {L U : ℝ → ℝ} (hL : Measurable L) (hU : Measurable U)
    (hL_nn : ∀ y ∈ Set.Ioo a b, 0 ≤ L y) (hLU : ∀ y ∈ Set.Ioo a b, L y ≤ U y) :
    P.real {ω | a < g₀ ω ∧ g₀ ω < b ∧ L (g₀ ω) < g₁ ω ∧ g₁ ω < U (g₀ ω)} =
      ∫ y in a..b, (Real.exp (-(L y)) - Real.exp (-(U y))) * Real.exp (-y) := by
  let S : Set (ℝ × ℝ) :=
    {z : ℝ × ℝ | a < z.1 ∧ z.1 < b ∧ L z.1 < z.2 ∧ z.2 < U z.1}
  have hS : MeasurableSet S := by
    change MeasurableSet {z : ℝ × ℝ | a < z.1 ∧ z.1 < b ∧ L z.1 < z.2 ∧ z.2 < U z.1}
    simp only [Set.ofPred_and]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        ((measurableSet_lt (hL.comp measurable_fst) measurable_snd).inter
          (measurableSet_lt measurable_snd (hU.comp measurable_fst))))
  change P.real {ω | (g₀ ω, g₁ ω) ∈ S} = _
  rw [measureReal_strip_aux hind hg₀ hg₁ (A := Set.Ioo a b) measurableSet_Ioo
      (fun y hy ↦ lt_of_le_of_lt ha hy.1) hS
      (f := fun y ↦ Real.exp (-(L y)) - Real.exp (-(U y)))
      (fun y hy ↦ by
        have hslice : {x : ℝ | (y, x) ∈ S} = Set.Ioo (L y) (U y) := by
          ext x; simp [S, hy.1, hy.2, Set.mem_Ioo]
        rw [hslice, measureReal_Ioo_expMeasure_one (hL_nn y hy) (hLU y hy)])
      (fun y hy ↦ by
        ext x; simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h; exact hy ⟨h.1, h.2.1⟩),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hab]

/-- Bounded Fubini strip formula with half-closed lower inner bound `L y ≤ g₁ < U y`:
when `0 ≤ a ≤ b` and `0 ≤ L y ≤ U y` for `y ∈ (a, b)`,
`P.real {ω | a < g₀ ω ∧ g₀ ω < b ∧ L (g₀ ω) ≤ g₁ ω ∧ g₁ ω < U (g₀ ω)} =
 ∫ y in a..b, (exp (-(L y)) - exp (-(U y))) * exp (-y)`. -/
theorem measureReal_strip_Ioo_left_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g₀ g₁ : Ω → ℝ}
    (hind : IndepFun g₀ g₁ P) (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {L U : ℝ → ℝ} (hL : Measurable L) (hU : Measurable U)
    (hL_nn : ∀ y ∈ Set.Ioo a b, 0 ≤ L y) (hLU : ∀ y ∈ Set.Ioo a b, L y ≤ U y) :
    P.real {ω | a < g₀ ω ∧ g₀ ω < b ∧ L (g₀ ω) ≤ g₁ ω ∧ g₁ ω < U (g₀ ω)} =
      ∫ y in a..b, (Real.exp (-(L y)) - Real.exp (-(U y))) * Real.exp (-y) := by
  let S : Set (ℝ × ℝ) :=
    {z : ℝ × ℝ | a < z.1 ∧ z.1 < b ∧ L z.1 ≤ z.2 ∧ z.2 < U z.1}
  have hS : MeasurableSet S := by
    change MeasurableSet {z : ℝ × ℝ | a < z.1 ∧ z.1 < b ∧ L z.1 ≤ z.2 ∧ z.2 < U z.1}
    simp only [Set.ofPred_and]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        ((measurableSet_le (hL.comp measurable_fst) measurable_snd).inter
          (measurableSet_lt measurable_snd (hU.comp measurable_fst))))
  change P.real {ω | (g₀ ω, g₁ ω) ∈ S} = _
  rw [measureReal_strip_aux hind hg₀ hg₁ (A := Set.Ioo a b) measurableSet_Ioo
      (fun y hy ↦ lt_of_le_of_lt ha hy.1) hS
      (f := fun y ↦ Real.exp (-(L y)) - Real.exp (-(U y)))
      (fun y hy ↦ by
        have hslice : {x : ℝ | (y, x) ∈ S} = Set.Ico (L y) (U y) := by
          ext x; simp [S, hy.1, hy.2, Set.mem_Ico]
        rw [hslice, measureReal_Ico_expMeasure_one (hL_nn y hy) (hLU y hy)])
      (fun y hy ↦ by
        ext x; simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h; exact hy ⟨h.1, h.2.1⟩),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hab]

/-- Bounded upper-only Fubini strip formula on `a < g₀ ≤ b` (or `a ≤ g₀ ≤ b` when `a = 0` via
`0 < g₀` a.e.): when `0 ≤ a ≤ b` and `0 ≤ U y` for `y ∈ (a, b]`,
`P.real {ω | a < g₀ ω ∧ g₀ ω ≤ b ∧ g₁ ω < U (g₀ ω)} =
 ∫ y in a..b, (1 - exp (-(U y))) * exp (-y)`. -/
theorem measureReal_strip_Ioc_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g₀ g₁ : Ω → ℝ}
    (hind : IndepFun g₀ g₁ P) (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {U : ℝ → ℝ} (hU : Measurable U) (hU_nn : ∀ y ∈ Set.Ioc a b, 0 ≤ U y) :
    P.real {ω | a < g₀ ω ∧ g₀ ω ≤ b ∧ g₁ ω < U (g₀ ω)} =
      ∫ y in a..b, (1 - Real.exp (-(U y))) * Real.exp (-y) := by
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | a < z.1 ∧ z.1 ≤ b ∧ z.2 < U z.1}
  have hS : MeasurableSet S := by
    change MeasurableSet {z : ℝ × ℝ | a < z.1 ∧ z.1 ≤ b ∧ z.2 < U z.1}
    simp only [Set.ofPred_and]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_lt measurable_snd (hU.comp measurable_fst)))
  change P.real {ω | (g₀ ω, g₁ ω) ∈ S} = _
  rw [measureReal_strip_aux hind hg₀ hg₁ (A := Set.Ioc a b) measurableSet_Ioc
      (fun y hy ↦ lt_of_le_of_lt ha hy.1) hS
      (f := fun y ↦ 1 - Real.exp (-(U y)))
      (fun y hy ↦ by
        have hslice : {x : ℝ | (y, x) ∈ S} = Set.Iio (U y) := by
          ext x; simp [S, hy.1, hy.2, Set.mem_Iio]
        rw [hslice, measureReal_Iio_expMeasure_one (hU_nn y hy)])
      (fun y hy ↦ by
        ext x; simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h; exact hy ⟨h.1, h.2.1⟩),
    intervalIntegral.integral_of_le hab]

/-- Bounded Fubini formula for `a < g₀ ≤ b` and `g₁ ≤ U (g₀)` (with `≤` on `g₁`). -/
theorem measureReal_strip_Ioc_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g₀ g₁ : Ω → ℝ}
    (hind : IndepFun g₀ g₁ P) (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {U : ℝ → ℝ} (hU : Measurable U) (hU_nn : ∀ y ∈ Set.Ioc a b, 0 ≤ U y) :
    P.real {ω | a < g₀ ω ∧ g₀ ω ≤ b ∧ g₁ ω ≤ U (g₀ ω)} =
      ∫ y in a..b, (1 - Real.exp (-(U y))) * Real.exp (-y) := by
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | a < z.1 ∧ z.1 ≤ b ∧ z.2 ≤ U z.1}
  have hS : MeasurableSet S := by
    change MeasurableSet {z : ℝ × ℝ | a < z.1 ∧ z.1 ≤ b ∧ z.2 ≤ U z.1}
    simp only [Set.ofPred_and]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le measurable_snd (hU.comp measurable_fst)))
  change P.real {ω | (g₀ ω, g₁ ω) ∈ S} = _
  rw [measureReal_strip_aux hind hg₀ hg₁ (A := Set.Ioc a b) measurableSet_Ioc
      (fun y hy ↦ lt_of_le_of_lt ha hy.1) hS
      (f := fun y ↦ 1 - Real.exp (-(U y)))
      (fun y hy ↦ by
        have hslice : {x : ℝ | (y, x) ∈ S} = Set.Iic (U y) := by
          ext x; simp [S, hy.1, hy.2, Set.mem_Iic]
        rw [hslice, measureReal_Iic_expMeasure_one (hU_nn y hy)])
      (fun y hy ↦ by
        ext x; simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h; exact hy ⟨h.1, h.2.1⟩),
    intervalIntegral.integral_of_le hab]

/-- Unbounded half-line Fubini strip formula on `a < g₀` with `L g₀ < g₁ < U g₀`:
when `0 ≤ a` and `0 ≤ L y ≤ U y` for `y > a`,
`P.real {ω | a < g₀ ω ∧ L (g₀ ω) < g₁ ω ∧ g₁ ω < U (g₀ ω)} =
 ∫ y in Set.Ioi a, (exp (-(L y)) - exp (-(U y))) * exp (-y)`. -/
theorem measureReal_strip_Ioi_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g₀ g₁ : Ω → ℝ}
    (hind : IndepFun g₀ g₁ P) (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) {a : ℝ} (ha : 0 ≤ a)
    {L U : ℝ → ℝ} (hL : Measurable L) (hU : Measurable U)
    (hL_nn : ∀ y ∈ Set.Ioi a, 0 ≤ L y) (hLU : ∀ y ∈ Set.Ioi a, L y ≤ U y) :
    P.real {ω | a < g₀ ω ∧ L (g₀ ω) < g₁ ω ∧ g₁ ω < U (g₀ ω)} =
      ∫ y in Set.Ioi a, (Real.exp (-(L y)) - Real.exp (-(U y))) * Real.exp (-y) := by
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | a < z.1 ∧ L z.1 < z.2 ∧ z.2 < U z.1}
  have hS : MeasurableSet S := by
    change MeasurableSet {z : ℝ × ℝ | a < z.1 ∧ L z.1 < z.2 ∧ z.2 < U z.1}
    simp only [Set.ofPred_and]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt (hL.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd (hU.comp measurable_fst)))
  change P.real {ω | (g₀ ω, g₁ ω) ∈ S} = _
  exact measureReal_strip_aux hind hg₀ hg₁ measurableSet_Ioi
    (fun y hy ↦ lt_of_le_of_lt ha (mem_Ioi.mp hy)) hS
    (f := fun y ↦ Real.exp (-(L y)) - Real.exp (-(U y)))
    (fun y hy ↦ by
      have hslice : {x : ℝ | (y, x) ∈ S} = Set.Ioo (L y) (U y) := by
        ext x; simp [S, mem_Ioi.mp hy, Set.mem_Ioo]
      rw [hslice, measureReal_Ioo_expMeasure_one (hL_nn y hy) (hLU y hy)])
    (fun y hy ↦ by
      ext x; simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; exact hy (mem_Ioi.mpr h.1))

/-- Unbounded half-line upper-tail Fubini formula on `a < g₀` and `L g₀ < g₁`:
when `0 ≤ a` and `0 ≤ L y` for `y > a`,
`P.real {ω | a < g₀ ω ∧ L (g₀ ω) < g₁ ω} = ∫ y in Set.Ioi a, exp (-(L y)) * exp (-y)`. -/
theorem measureReal_strip_Ioi_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g₀ g₁ : Ω → ℝ}
    (hind : IndepFun g₀ g₁ P) (hg₀ : HasLaw g₀ (expMeasure 1) P)
    (hg₁ : HasLaw g₁ (expMeasure 1) P) {a : ℝ} (ha : 0 ≤ a)
    {L : ℝ → ℝ} (hL : Measurable L) (hL_nn : ∀ y ∈ Set.Ioi a, 0 ≤ L y) :
    P.real {ω | a < g₀ ω ∧ L (g₀ ω) < g₁ ω} =
      ∫ y in Set.Ioi a, Real.exp (-(L y)) * Real.exp (-y) := by
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | a < z.1 ∧ L z.1 < z.2}
  have hS : MeasurableSet S := by
    change MeasurableSet {z : ℝ × ℝ | a < z.1 ∧ L z.1 < z.2}
    simp only [Set.ofPred_and]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt (hL.comp measurable_fst) measurable_snd)
  change P.real {ω | (g₀ ω, g₁ ω) ∈ S} = _
  exact measureReal_strip_aux hind hg₀ hg₁ measurableSet_Ioi
    (fun y hy ↦ lt_of_le_of_lt ha (mem_Ioi.mp hy)) hS
    (f := fun y ↦ Real.exp (-(L y)))
    (fun y hy ↦ by
      have hslice : {x : ℝ | (y, x) ∈ S} = Set.Ioi (L y) := by
        ext x; simp [S, mem_Ioi.mp hy, Set.mem_Ioi]
      rw [hslice, measureReal_Ioi_expMeasure_one (hL_nn y hy)])
    (fun y hy ↦ by
      ext x; simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; exact hy (mem_Ioi.mpr h.1))

end Papers.arxiv_2204_06157

end

end
