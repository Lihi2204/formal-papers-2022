module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Jurečková, Jan Kalina, Jan Večeř,
   "Estimation of Expected Shortfall under Various Experimental Conditions", arXiv:2212.12419
   (v1), https://arxiv.org/abs/2212.12419. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.SublinearExpectation.Capacity
public import PaperLib.Statistics.Robust.Contamination
public import Papers.arxiv_2212_12419.ChoquetShortfall
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Expected Shortfall under Heavy-Tailed Pareto Contamination (Sections 5 & 5.1)

This module formalizes Section 5 and Subsection 5.1 of Jurečková, Kalina, and Večeř
(`arXiv:2212.12419v1`):

1. **Section 5 — Huber contamination neighborhoods and the Huber–Strassen pseudo-capacity**:
   * `le_huberStrassenCapacity_of_nonempty` and `isPseudoCapacity_huberStrassenCapacity`: the set
     function `huberStrassenCapacity` (equation (5.3) `\label{huber}`) satisfies
     `IsPseudoCapacity` and obeys `v(A) ≥ ε` for every nonempty event `A`.
   * `huberStrassenCapacity_eq_upperProb_contaminationNeighborhood`: exact representation of
     `huberStrassenCapacity P₀ ε` as `ProbabilityTheory.upperProb` over
     `ProbabilityTheory.contaminationNeighborhood ε P₀` (equations (5.1) `\label{C1}` and (5.3)).

2. **Section 5.1 — Pareto tail splicing and Theorem 5.1**:
   * `paretoThreshold_pos`, `paretoThreshold_lt_genInvCdf`, `paretoTailCdf_eq_cdf_paretoMeasure`,
     `isCdf_paretoTailCdf`, `continuous_paretoTailCdf`, `paretoTailCdf_genInvCdf`,
     `one_sub_splicedParetoCdf`, `genInvCdf_pos_of_apply_zero_lt`, `continuous_splicedParetoCdf`,
     and `isCdf_splicedParetoCdf` for equations (5.4)–(5.7).
   * **Theorem 5.1** (`\label{th:pareto}`, equation (5.8) `\label{w1}`): explicit quantiles
     `genInvCdf_splicedParetoCdf_of_mem_Ioc` and `genInvCdf_splicedParetoCdf_of_mem_Ioo`, tail
     integral `setIntegral_genInvCdf_splicedParetoCdf_Ioo`, repaired Expected Shortfall formula
     `cvar_splicedParetoCdf`, integrability `integrable_id_splicedParetoCdf`, bridges
     `expectedShortfall_splicedParetoCdf` and `choquetDistortedLoss_splicedParetoCdf`,
     unconditional mean `setIntegral_genInvCdf_splicedParetoCdf_unit`, strict anti-monotonicity
     `strictAntiOn_cvar_splicedParetoCdf_gamma` (disproving the increasing-in-`γ` claim at
     `main.tex` lines 416 and 438), and concrete counterexamples `printed_thm_pareto_counterexample`
     and `printed_thm_pareto_mono_counterexample`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_12419

/-! ### Section 5: Huber contamination model and Huber–Strassen pseudo-capacity -/

section Section5

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Lower bound noted after equation (5.3) (`main.tex` line 372): for every nonempty set `A` and
`ε ≤ 1`, `ε ≤ huberStrassenCapacity P₀ ε A`. -/
theorem le_huberStrassenCapacity_of_nonempty (P₀ : Measure Ω) {ε : ℝ} (hε : ε ≤ 1) {A : Set Ω}
    (hA : A.Nonempty) :
    ε ≤ huberStrassenCapacity P₀ ε A := by
  rw [huberStrassenCapacity_of_nonempty P₀ ε hA]
  linarith [mul_nonneg (sub_nonneg.mpr hε) (measureReal_nonneg (μ := P₀) (s := A))]

/-- For any probability measure `P₀` and contamination level `ε ∈ [0, 1]`, the Huber–Strassen set
function `huberStrassenCapacity P₀ ε` is a pseudo-capacity (`IsPseudoCapacity`, equation (2.1)
`\label{capacity}` and equation (5.3) `\label{huber}`). -/
theorem isPseudoCapacity_huberStrassenCapacity (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    IsPseudoCapacity (huberStrassenCapacity P₀ ε) where
  map_empty := huberStrassenCapacity_empty P₀ ε
  map_univ := huberStrassenCapacity_univ P₀ ε
  mono A B _ _ hAB := by
    have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
    by_cases hA : A.Nonempty
    · rw [huberStrassenCapacity_of_nonempty P₀ ε hA,
        huberStrassenCapacity_of_nonempty P₀ ε (hA.mono hAB)]
      linarith [mul_le_mul_of_nonneg_left (measureReal_mono hAB (measure_ne_top P₀ _)) h1ε]
    · rw [not_nonempty_iff_eq_empty.mp hA, huberStrassenCapacity_empty]
      by_cases hB : B.Nonempty
      · rw [huberStrassenCapacity_of_nonempty P₀ ε hB]
        exact add_nonneg (mul_nonneg h1ε measureReal_nonneg) hε.1
      · rw [not_nonempty_iff_eq_empty.mp hB, huberStrassenCapacity_empty]
  tendsto_iUnion A hA hmono := by
    by_cases hne : (⋃ n, A n).Nonempty
    · obtain ⟨ω, hω⟩ := hne
      obtain ⟨N, hN⟩ := mem_iUnion.mp hω
      have hbase : Tendsto (fun n ↦ (1 - ε) * P₀.real (A n) + ε) atTop
          (𝓝 ((1 - ε) * P₀.real (⋃ n, A n) + ε)) :=
        (tendsto_const_nhds.mul
          ((isPseudoCapacity_measureReal P₀).tendsto_iUnion hA hmono)).add tendsto_const_nhds
      rw [huberStrassenCapacity_of_nonempty P₀ ε ⟨ω, hω⟩]
      refine hbase.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      exact (huberStrassenCapacity_of_nonempty P₀ ε ⟨ω, hmono hn hN⟩).symm
    · have hemp : (⋃ n, A n) = ∅ := not_nonempty_iff_eq_empty.mp hne
      have hAn : ∀ n, A n = ∅ := fun n ↦
        eq_empty_of_subset (subset_iUnion A n) hemp
      rw [hemp, huberStrassenCapacity_empty]
      simp only [hAn, huberStrassenCapacity_empty]
      exact tendsto_const_nhds
  tendsto_iInter_of_nonempty A hA hanti hne := by
    have hAn : ∀ n, (A n).Nonempty := fun n ↦ hne.mono (iInter_subset A n)
    simp only [huberStrassenCapacity_of_nonempty P₀ ε hne,
      fun n ↦ huberStrassenCapacity_of_nonempty P₀ ε (hAn n)]
    exact (tendsto_const_nhds.mul
      ((isPseudoCapacity_measureReal P₀).tendsto_iInter_of_nonempty hA hanti hne)).add
      tendsto_const_nhds
  union_add_inter_le A B _ hB_meas := by
    have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
    by_cases hA : A.Nonempty
    · by_cases hB : B.Nonempty
      · have hunion : (A ∪ B).Nonempty := hA.inl
        rw [huberStrassenCapacity_of_nonempty P₀ ε hunion,
          huberStrassenCapacity_of_nonempty P₀ ε hA,
          huberStrassenCapacity_of_nonempty P₀ ε hB]
        have hinter : huberStrassenCapacity P₀ ε (A ∩ B) ≤ (1 - ε) * P₀.real (A ∩ B) + ε := by
          by_cases hAB : (A ∩ B).Nonempty
          · rw [huberStrassenCapacity_of_nonempty P₀ ε hAB]
          · rw [not_nonempty_iff_eq_empty.mp hAB, huberStrassenCapacity_empty]
            exact add_nonneg (mul_nonneg h1ε measureReal_nonneg) hε.1
        have hmod := measureReal_union_add_inter (μ := P₀) (s := A) hB_meas
          (measure_ne_top P₀ _) (measure_ne_top P₀ _)
        linarith [congrArg ((1 - ε) * ·) hmod]
      · simp [not_nonempty_iff_eq_empty.mp hB]
    · simp [not_nonempty_iff_eq_empty.mp hA]

/-- **Huber–Strassen envelope representation** (equations (5.1) `\label{C1}` and (5.3)
`\label{huber}`): for any probability measure `P₀` and `ε ∈ [0, 1]`, the credal upper probability
`upperProb (contaminationNeighborhood ε P₀)` over Huber's `ε`-contamination neighborhood equals
`huberStrassenCapacity P₀ ε`. -/
theorem huberStrassenCapacity_eq_upperProb_contaminationNeighborhood (P₀ : Measure Ω)
    [IsProbabilityMeasure P₀] {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) (A : Set Ω) :
    upperProb (contaminationNeighborhood ε P₀) A = huberStrassenCapacity P₀ ε A := by
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
  have hne_credal : (contaminationNeighborhood ε P₀).Nonempty :=
    ⟨P₀, self_mem_contaminationNeighborhood hε P₀⟩
  have hprob_credal : ∀ P ∈ contaminationNeighborhood ε P₀, IsProbabilityMeasure P :=
    fun _ hP ↦ isProbabilityMeasure_of_mem_contaminationNeighborhood hP
  have h_eval : ∀ (Q : Measure Ω) [IsProbabilityMeasure Q],
      (ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Q).real A =
        (1 - ε) * P₀.real A + ε * Q.real A := fun Q _ ↦ by
    simp only [Measure.real, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₀ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1ε,
      ENNReal.toReal_ofReal hε.1]
  by_cases hA : A.Nonempty
  · rw [huberStrassenCapacity_of_nonempty P₀ ε hA]
    refine le_antisymm ?_ ?_
    · rw [upperProb_apply]
      refine csSup_le (hne_credal.image _) ?_
      rintro _ ⟨P, hP_mem, rfl⟩
      dsimp only
      rcases mem_contaminationNeighborhood_iff.mp hP_mem with ⟨_, Q, hQ, rfl⟩
      have : IsProbabilityMeasure Q := hQ
      rw [h_eval Q]
      have hQ1 : Q.real A ≤ 1 :=
        (measureReal_mono (subset_univ A) (measure_ne_top Q _)).trans_eq probReal_univ
      linarith [mul_le_of_le_one_right hε.1 hQ1]
    · obtain ⟨ω, hω⟩ := hA
      let P : Measure Ω :=
        ENNReal.ofReal (1 - ε) • P₀ + ENNReal.ofReal ε • Measure.dirac ω
      have hP_prob : IsProbabilityMeasure P := by
        refine ⟨?_⟩
        simp only [P, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
        rw [← ENNReal.ofReal_add h1ε hε.1, sub_add_cancel, ENNReal.ofReal_one]
      have hP_mem : P ∈ contaminationNeighborhood ε P₀ :=
        mem_contaminationNeighborhood_iff.mpr ⟨hP_prob, Measure.dirac ω, inferInstance, rfl⟩
      have hP_val : P.real A = (1 - ε) * P₀.real A + ε := by
        rw [h_eval (Measure.dirac ω), Measure.dirac_real_apply_of_mem hω, mul_one]
      rw [← hP_val]
      exact le_upperProb_of_mem hprob_credal hP_mem A
  · rw [not_nonempty_iff_eq_empty.mp hA, upperProb_empty, huberStrassenCapacity_empty]

end Section5

/-! ### Section 5.1: Contamination by the heavy tail of the Pareto distribution -/

section Section5_1

/-- Positivity of `paretoThreshold F₀ γ α` when `α < 1` and `0 < genInvCdf F₀ α`
(equation (5.5) `\label{Pareto1}`). -/
theorem paretoThreshold_pos {F₀ : ℝ → ℝ} {γ α : ℝ} (hα : α < 1) (hq : 0 < genInvCdf F₀ α) :
    0 < paretoThreshold F₀ γ α := by
  rw [paretoThreshold_def]
  exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hα) _) hq

/-- For `0 < γ`, `α ∈ (0, 1)`, and `0 < genInvCdf F₀ α`, the Pareto threshold lies strictly below
the splice point: `paretoThreshold F₀ γ α < genInvCdf F₀ α`. -/
theorem paretoThreshold_lt_genInvCdf {F₀ : ℝ → ℝ} {γ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < genInvCdf F₀ α) :
    paretoThreshold F₀ γ α < genInvCdf F₀ α := by
  rw [paretoThreshold_def]
  have hrpow : (1 - α) ^ (1 / γ) < 1 :=
    Real.rpow_lt_one (sub_pos.mpr hα.2).le (sub_lt_self 1 hα.1) (one_div_pos.mpr hγ)
  exact (mul_lt_mul_of_pos_right hrpow hq).trans_eq (one_mul _)

/-- Strict positivity of the quantile `genInvCdf F₀ α` whenever `F₀ 0 < α` and `α < 1`
(`main.tex` lines 400 and 439). -/
theorem genInvCdf_pos_of_apply_zero_lt {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀) {α : ℝ}
    (hα : α < 1) (h0 : F₀ 0 < α) :
    0 < genInvCdf F₀ α := by
  have hev : ∀ᶠ x in 𝓝[≥] (0 : ℝ), F₀ x < α :=
    (hF₀.continuousWithinAt_Ici 0).eventually (Iio_mem_nhds h0)
  obtain ⟨δ, hδ, hlt⟩ := Metric.mem_nhdsWithin_iff.mp hev
  have hx_pos : 0 < δ / 2 := half_pos hδ
  have hx_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ici 0 := by
    refine ⟨?_, hx_pos.le⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    linarith
  exact hx_pos.trans_le (hF₀.le_genInvCdf_of_lt hα (hlt hx_mem))

/-- Bridge between `paretoTailCdf F₀ γ α` and `ProbabilityTheory.paretoMeasure`: for `0 < γ`,
`α ∈ (0, 1)`, and `0 < genInvCdf F₀ α`, `paretoTailCdf F₀ γ α` is the cumulative distribution
function of `paretoMeasure (paretoThreshold F₀ γ α) γ`. -/
theorem paretoTailCdf_eq_cdf_paretoMeasure {F₀ : ℝ → ℝ} {γ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < genInvCdf F₀ α) (x : ℝ) :
    paretoTailCdf F₀ γ α x =
      cdf (paretoMeasure (paretoThreshold F₀ γ α) γ) x := by
  have hA : 0 < paretoThreshold F₀ γ α := paretoThreshold_pos hα.2 hq
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  rw [TauCeti.Probability.cdf_paretoMeasure_eq hA hγ x]
  rcases lt_trichotomy x (paretoThreshold F₀ γ α) with hlt | rfl | hgt
  · rw [paretoTailCdf_of_le F₀ γ α hlt.le, ite_eq_left hlt]
  · rw [paretoTailCdf_of_le F₀ γ α le_rfl, ite_eq_right (lt_irrefl _), div_self hA.ne',
      Real.one_rpow, sub_self]
  · have hx0 : 0 < x := hA.trans hgt
    rw [paretoTailCdf_of_gt F₀ γ α hgt, ite_eq_right hgt.not_gt]
    have hdiv : paretoThreshold F₀ γ α / x =
        (1 - α) ^ (1 / γ) * (genInvCdf F₀ α / x) := by
      rw [paretoThreshold_def, mul_div_assoc]
    rw [hdiv, Real.mul_rpow (Real.rpow_nonneg h1α.le _) (div_nonneg hq.le hx0.le),
      ← Real.rpow_mul h1α.le, one_div_mul_cancel hγ.ne', Real.rpow_one]

/-- `paretoTailCdf F₀ γ α` is a cumulative distribution function (`IsCdf`) whenever `0 < γ`,
`α ∈ (0, 1)`, and `0 < genInvCdf F₀ α`. -/
theorem isCdf_paretoTailCdf {F₀ : ℝ → ℝ} {γ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < genInvCdf F₀ α) :
    IsCdf (paretoTailCdf F₀ γ α) := by
  have heq : paretoTailCdf F₀ γ α =
      (cdf (paretoMeasure (paretoThreshold F₀ γ α) γ) : ℝ → ℝ) :=
    funext (paretoTailCdf_eq_cdf_paretoMeasure hγ hα hq)
  rw [heq]
  exact isCdf_cdf _

/-- Global continuity of `paretoTailCdf F₀ γ α` on `ℝ` for `0 < γ`, `α ∈ (0, 1)`, and
`0 < genInvCdf F₀ α`. -/
theorem continuous_paretoTailCdf {F₀ : ℝ → ℝ} {γ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < genInvCdf F₀ α) :
    Continuous (paretoTailCdf F₀ γ α) := by
  set A := paretoThreshold F₀ γ α
  have hA : 0 < A := paretoThreshold_pos hα.2 hq
  have heq : paretoTailCdf F₀ γ α = fun x ↦ 1 - (A / max x A) ^ γ := by
    ext x
    rw [paretoTailCdf_eq_cdf_paretoMeasure hγ hα hq x,
      TauCeti.Probability.cdf_paretoMeasure_eq hA hγ x]
    by_cases hx : x < A
    · rw [ite_eq_left hx, max_eq_right hx.le, div_self hA.ne', Real.one_rpow, sub_self]
    · rw [ite_eq_right hx, max_eq_left (not_lt.mp hx)]
  rw [heq]
  have hdiv_cont : Continuous (fun x : ℝ ↦ A / max x A) :=
    continuous_const.div (continuous_id.max continuous_const)
      fun x ↦ (hA.trans_le (le_max_right x A)).ne'
  exact continuous_const.sub (hdiv_cont.rpow_const fun _ ↦ Or.inr hγ.le)

/-- **Equation (5.6)**: at the splice point `F₀⁻¹(α)`, the Pareto tail distribution function takes
value `α`: `G_{γ, α}(F₀⁻¹(α)) = α`. -/
theorem paretoTailCdf_genInvCdf {F₀ : ℝ → ℝ} {γ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < genInvCdf F₀ α) :
    paretoTailCdf F₀ γ α (genInvCdf F₀ α) = α := by
  rw [paretoTailCdf_of_gt F₀ γ α (paretoThreshold_lt_genInvCdf hγ hα hq),
    div_self hq.ne', Real.one_rpow, mul_one, sub_sub_cancel]

/-- Survival function formula from the proof of Theorem 5.1 (`main.tex` lines 420–423):
`1 - F_{γ, α}(x) = 1 - F₀(x)` for `x ≤ F₀⁻¹(α)` and `(1 - α) (F₀⁻¹(α) / x) ^ γ` for
`x > F₀⁻¹(α)`. -/
theorem one_sub_splicedParetoCdf {F₀ : ℝ → ℝ} {γ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < genInvCdf F₀ α) (x : ℝ) :
    1 - splicedParetoCdf F₀ γ α x =
      if x ≤ genInvCdf F₀ α then 1 - F₀ x else (1 - α) * (genInvCdf F₀ α / x) ^ γ := by
  by_cases hx : x ≤ genInvCdf F₀ α
  · rw [splicedParetoCdf_of_le F₀ γ α hx, ite_eq_left hx]
  · have hgt : genInvCdf F₀ α < x := not_le.mp hx
    rw [splicedParetoCdf_of_gt F₀ γ α hgt, ite_eq_right hx,
      paretoTailCdf_of_gt F₀ γ α ((paretoThreshold_lt_genInvCdf hγ hα hq).trans hgt),
      sub_sub_cancel]

private lemma splicedParetoCdf_eq_add_sub {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀) (hcont : Continuous F₀)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < genInvCdf F₀ α) (x : ℝ) :
    splicedParetoCdf F₀ γ α x =
      F₀ (min x (genInvCdf F₀ α)) + paretoTailCdf F₀ γ α (max x (genInvCdf F₀ α)) - α := by
  have hF₀q : F₀ (genInvCdf F₀ α) = α := hF₀.apply_genInvCdf hcont hα.1 hα.2
  have hGq : paretoTailCdf F₀ γ α (genInvCdf F₀ α) = α := paretoTailCdf_genInvCdf hγ hα hq
  by_cases hx : x ≤ genInvCdf F₀ α
  · rw [splicedParetoCdf_of_le F₀ γ α hx, min_eq_left hx, max_eq_right hx, hGq,
      add_sub_cancel_right]
  · have hgt : genInvCdf F₀ α < x := not_le.mp hx
    rw [splicedParetoCdf_of_gt F₀ γ α hgt, min_eq_right hgt.le, max_eq_left hgt.le, hF₀q,
      add_sub_cancel_left]

/-- For a continuous cumulative distribution function `F₀` with `0 < γ`, `α ∈ (0, 1)`, and
`0 < genInvCdf F₀ α`, the Pareto-spliced distribution function `splicedParetoCdf F₀ γ α` is
globally continuous on `ℝ`. -/
theorem continuous_splicedParetoCdf {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀) (hcont : Continuous F₀)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < genInvCdf F₀ α) :
    Continuous (splicedParetoCdf F₀ γ α) := by
  rw [funext (splicedParetoCdf_eq_add_sub hF₀ hcont hγ hα hq)]
  exact ((hcont.comp (continuous_id.min continuous_const)).add
    ((continuous_paretoTailCdf hγ hα hq).comp (continuous_id.max continuous_const))).sub
    continuous_const

/-- For a continuous cumulative distribution function `F₀` with `0 < γ`, `α ∈ (0, 1)`, and
`0 < genInvCdf F₀ α`, `splicedParetoCdf F₀ γ α` satisfies `IsCdf`. -/
theorem isCdf_splicedParetoCdf {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀) (hcont : Continuous F₀)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < genInvCdf F₀ α) :
    IsCdf (splicedParetoCdf F₀ γ α) where
  monotone x y hxy := by
    rw [splicedParetoCdf_eq_add_sub hF₀ hcont hγ hα hq x,
      splicedParetoCdf_eq_add_sub hF₀ hcont hγ hα hq y]
    exact sub_le_sub_right (add_le_add (hF₀.monotone (min_le_min_right _ hxy))
      ((isCdf_paretoTailCdf hγ hα hq).monotone (max_le_max_right _ hxy))) α
  continuousWithinAt_Ici _ :=
    (continuous_splicedParetoCdf hF₀ hcont hγ hα hq).continuousWithinAt
  tendsto_atBot :=
    hF₀.tendsto_atBot.congr' (eventually_atBot.mpr
      ⟨genInvCdf F₀ α, fun _ hx ↦ (splicedParetoCdf_of_le F₀ γ α hx).symm⟩)
  tendsto_atTop :=
    (isCdf_paretoTailCdf hγ hα hq).tendsto_atTop.congr' (eventually_atTop.mpr
      ⟨genInvCdf F₀ α + 1, fun _ hx ↦ (splicedParetoCdf_of_gt F₀ γ α (by linarith)).symm⟩)

/-- For `t ∈ (0, α]`, the quantile function of `splicedParetoCdf F₀ γ α` agrees with the quantile
function of `F₀`. -/
theorem genInvCdf_splicedParetoCdf_of_mem_Ioc {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀)
    (hcont : Continuous F₀) {γ α t : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hq : 0 < genInvCdf F₀ α) (ht : t ∈ Set.Ioc (0 : ℝ) α) :
    genInvCdf (splicedParetoCdf F₀ γ α) t = genInvCdf F₀ t := by
  have hF := isCdf_splicedParetoCdf hF₀ hcont hγ hα hq
  have ht1 : t < 1 := ht.2.trans_lt hα.2
  have hF₀q : F₀ (genInvCdf F₀ α) = α := hF₀.apply_genInvCdf hcont hα.1 hα.2
  refine eq_of_forall_ge_iff fun x ↦ ?_
  rw [hF.genInvCdf_le_iff ht.1 ht1, hF₀.genInvCdf_le_iff ht.1 ht1]
  by_cases hx : x ≤ genInvCdf F₀ α
  · rw [splicedParetoCdf_of_le F₀ γ α hx]
  · have hgt : genInvCdf F₀ α < x := not_le.mp hx
    have h1 : t ≤ F₀ x := ht.2.trans (hF₀q.symm.trans_le (hF₀.monotone hgt.le))
    have h2 : t ≤ splicedParetoCdf F₀ γ α x := by
      have hFq : splicedParetoCdf F₀ γ α (genInvCdf F₀ α) = α := by
        rw [splicedParetoCdf_of_le F₀ γ α le_rfl, hF₀q]
      exact ht.2.trans (hFq.symm.trans_le (hF.monotone hgt.le))
    exact ⟨fun _ ↦ h1, fun _ ↦ h2⟩

/-- Quantile formula for `splicedParetoCdf F₀ γ α` in the Pareto tail `t ∈ (α, 1)`:
`F_{γ, α}⁻¹(t) = F₀⁻¹(α) * ((1 - α) / (1 - t)) ^ (1 / γ)`. -/
theorem genInvCdf_splicedParetoCdf_of_mem_Ioo {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀)
    (hcont : Continuous F₀) {γ α t : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hq : 0 < genInvCdf F₀ α) (ht : t ∈ Set.Ioo α 1) :
    genInvCdf (splicedParetoCdf F₀ γ α) t =
      genInvCdf F₀ α * ((1 - α) / (1 - t)) ^ (1 / γ) := by
  have hF := isCdf_splicedParetoCdf hF₀ hcont hγ hα hq
  have hF_cont := continuous_splicedParetoCdf hF₀ hcont hγ hα hq
  have ht0 : 0 < t := hα.1.trans ht.1
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  set x := genInvCdf (splicedParetoCdf F₀ γ α) t
  have hFx : splicedParetoCdf F₀ γ α x = t := hF.apply_genInvCdf hF_cont ht0 ht.2
  have hqx : genInvCdf F₀ α < x := by
    by_contra! hle
    have hle_α : splicedParetoCdf F₀ γ α x ≤ α := by
      rw [splicedParetoCdf_of_le F₀ γ α hle, ← hF₀.apply_genInvCdf hcont hα.1 hα.2]
      exact hF₀.monotone hle
    exact ht.1.not_ge (hFx ▸ hle_α)
  have hx0 : 0 < x := hq.trans hqx
  have hsurv := one_sub_splicedParetoCdf hγ hα hq x
  rw [hFx, ite_eq_right hqx.not_ge] at hsurv
  have hpow : (genInvCdf F₀ α / x) ^ γ = (1 - t) / (1 - α) := by
    rw [hsurv, mul_div_cancel_left₀ _ h1α.ne']
  have hinv_pow : (x / genInvCdf F₀ α) ^ γ = (1 - α) / (1 - t) := by
    rw [← inv_div (genInvCdf F₀ α) x, Real.inv_rpow (div_nonneg hq.le hx0.le), hpow, inv_div]
  have hratio : x / genInvCdf F₀ α = ((1 - α) / (1 - t)) ^ (1 / γ) := by
    rw [← hinv_pow, ← Real.rpow_mul (div_nonneg hx0.le hq.le), mul_one_div_cancel hγ.ne',
      Real.rpow_one]
  calc
    x = genInvCdf F₀ α * (x / genInvCdf F₀ α) := (mul_div_cancel₀ x hq.ne').symm
    _ = genInvCdf F₀ α * ((1 - α) / (1 - t)) ^ (1 / γ) := by rw [hratio]

/-- Exact Pareto tail quantile integral for `splicedParetoCdf F₀ γ α` when `1 < γ` (Theorem 5.1
`\label{th:pareto}`):
`∫ t in Ioo α 1, F_{γ, α}⁻¹(t) = (1 - α) * (γ / (γ - 1)) * F₀⁻¹(α)`. -/
theorem setIntegral_genInvCdf_splicedParetoCdf_Ioo {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀)
    (hcont : Continuous F₀) {γ α : ℝ} (hγ : 1 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hq : 0 < genInvCdf F₀ α) :
    ∫ t in Set.Ioo α 1, genInvCdf (splicedParetoCdf F₀ γ α) t =
      (1 - α) * (γ / (γ - 1)) * genInvCdf F₀ α := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hcongr : ∫ t in Set.Ioo α 1, genInvCdf (splicedParetoCdf F₀ γ α) t =
      ∫ t in Set.Ioo α 1,
        (genInvCdf F₀ α * (1 - α) ^ (1 / γ)) * (1 - t) ^ (-(1 / γ)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    rw [genInvCdf_splicedParetoCdf_of_mem_Ioo hF₀ hcont hγ0 hα hq ht,
      Real.div_rpow h1α.le h1t.le, div_eq_mul_inv, ← Real.rpow_neg h1t.le, mul_assoc]
  rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hα.2.le,
    intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(1 / γ))) 1, sub_self]
  have h_inv_lt : 1 / γ < 1 := (div_lt_one hγ0).mpr hγ
  have h_exp : -1 < -(1 / γ) := neg_lt_neg h_inv_lt
  have h_exp_pos : 0 < -(1 / γ) + 1 := by linarith
  rw [integral_rpow (Or.inl h_exp), Real.zero_rpow h_exp_pos.ne', sub_zero]
  have hrpow_mul : (1 - α) ^ (1 / γ) * (1 - α) ^ (-(1 / γ) + 1) = 1 - α := by
    rw [← Real.rpow_add h1α, add_neg_cancel_left, Real.rpow_one]
  have hdenom : -(1 / γ) + 1 = (γ - 1) / γ := by
    field_simp [hγ0.ne']
    ring
  calc
    genInvCdf F₀ α * (1 - α) ^ (1 / γ) * ((1 - α) ^ (-(1 / γ) + 1) / (-(1 / γ) + 1)) =
        genInvCdf F₀ α * ((1 - α) ^ (1 / γ) * (1 - α) ^ (-(1 / γ) + 1)) / (-(1 / γ) + 1) := by
      ring
    _ = genInvCdf F₀ α * (1 - α) / ((γ - 1) / γ) := by rw [hrpow_mul, hdenom]
    _ = (1 - α) * (γ / (γ - 1)) * genInvCdf F₀ α := by
      rw [div_div_eq_mul_div]
      ring

/-- **Theorem 5.1 (`\label{th:pareto}`, equation (5.8) `\label{w1}`, repaired Expected Shortfall
formula)**: for a continuous cumulative distribution function `F₀`, `1 < γ`, `α ∈ (0, 1)`, and
`0 < genInvCdf F₀ α`, the Expected Shortfall of the Pareto-spliced model `splicedParetoCdf F₀ γ α`
equals `(γ / (γ - 1)) * genInvCdf F₀ α = genInvCdf F₀ α + (γ - 1)⁻¹ * genInvCdf F₀ α`. -/
theorem cvar_splicedParetoCdf {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀) (hcont : Continuous F₀)
    {γ α : ℝ} (hγ : 1 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < genInvCdf F₀ α) :
    (1 - α)⁻¹ * (∫ t in Set.Ioo α 1, genInvCdf (splicedParetoCdf F₀ γ α) t) =
        (γ / (γ - 1)) * genInvCdf F₀ α ∧
      (γ / (γ - 1)) * genInvCdf F₀ α = genInvCdf F₀ α + (γ - 1)⁻¹ * genInvCdf F₀ α := by
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα.2).ne'
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  refine ⟨?_, ?_⟩
  · rw [setIntegral_genInvCdf_splicedParetoCdf_Ioo hF₀ hcont hγ hα hq]
    field_simp [h1α]
  · field_simp [hγ1]
    ring

/-- Integrability of the identity under the Lebesgue–Stieltjes measure of
`splicedParetoCdf F₀ γ α` when `Integrable id hF₀.toStieltjesFunction.measure` and `1 < γ`. -/
theorem integrable_id_splicedParetoCdf {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀) (hcont : Continuous F₀)
    (hF₀_int : Integrable id hF₀.toStieltjesFunction.measure) {γ α : ℝ} (hγ : 1 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < genInvCdf F₀ α) :
    Integrable id
      (isCdf_splicedParetoCdf hF₀ hcont (zero_lt_one.trans hγ) hα
        hq).toStieltjesFunction.measure := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hF := isCdf_splicedParetoCdf hF₀ hcont hγ0 hα hq
  have hF_cont := continuous_splicedParetoCdf hF₀ hcont hγ0 hα hq
  let μ : Measure ℝ := hF.toStieltjesFunction.measure
  let μ₀ : Measure ℝ := hF₀.toStieltjesFunction.measure
  let ν : Measure ℝ := paretoMeasure (paretoThreshold F₀ γ α) γ
  let _ : IsProbabilityMeasure μ := hF.isProbabilityMeasure_measure
  let _ : IsProbabilityMeasure μ₀ := hF₀.isProbabilityMeasure_measure
  let _ : IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure (paretoThreshold_pos hα.2 hq) hγ0
  have hpos_int : Integrable (fun x : ℝ ↦ max x 0) μ := by
    refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun x ↦ le_max_right x 0)).mp ?_
    rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun x ↦ le_max_right x 0) (by fun_prop)]
    have hν_int : Integrable id ν :=
      (TauCeti.Probability.integrable_id_paretoMeasure_iff (paretoThreshold_pos hα.2 hq) hγ0).mpr
        hγ
    have hν_pos : ∫⁻ t in Set.Ioi (0 : ℝ), ν {x | t < max x 0} ≠ ∞ := by
      rw [← lintegral_eq_lintegral_meas_lt ν
        (ae_of_all _ fun x ↦ le_max_right x 0) (by fun_prop)]
      exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
        (ae_of_all _ fun x ↦ le_max_right x 0)).mpr (hν_int.sup (integrable_zero _ _ _))
    have hle : (∫⁻ t in Set.Ioi (0 : ℝ), μ {x | t < max x 0}) ≤
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ((Set.Ioc 0 (genInvCdf F₀ α)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t +
            ν {x | t < max x 0}) := by
      refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t (ht : 0 < t) ↦ ?_)
      have hset : {x : ℝ | t < max x 0} = Set.Ioi t := by
        ext x; simp [lt_max_iff, ht.not_gt]
      by_cases hqt : t ≤ genInvCdf F₀ α
      · exact le_trans (measure_mono (subset_univ _) |>.trans_eq measure_univ)
          (by simp [Set.mem_Ioc, ht, hqt])
      · have hgt : genInvCdf F₀ α < t := not_le.mp hqt
        have hμ_real : μ.real (Set.Ioi t) = ν.real (Set.Ioi t) := by
          rw [Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf,
            hF.cdf_measure, splicedParetoCdf_of_gt F₀ γ α hgt,
            paretoTailCdf_eq_cdf_paretoMeasure hγ0 hα hq t]
        have hμ_eq : μ (Set.Ioi t) = ν (Set.Ioi t) := by
          have h1 : μ (Set.Ioi t) = ENNReal.ofReal (μ.real (Set.Ioi t)) := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
          have h2 : ν (Set.Ioi t) = ENNReal.ofReal (ν.real (Set.Ioi t)) := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
          rw [h1, h2, hμ_real]
        rw [hset, hμ_eq]
        exact le_add_self
    have hbound_lt : (∫⁻ t in Set.Ioi (0 : ℝ),
        ((Set.Ioc 0 (genInvCdf F₀ α)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t +
          ν {x | t < max x 0})) < ∞ := by
      rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc)]
      refine ENNReal.add_lt_top.mpr ⟨?_, hν_pos.lt_top⟩
      have hIoc_lt : (∫⁻ t in Set.Ioi (0 : ℝ),
          (Set.Ioc 0 (genInvCdf F₀ α)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t) ≤
          ENNReal.ofReal (genInvCdf F₀ α) := by
        calc
          ∫⁻ t in Set.Ioi (0 : ℝ),
              (Set.Ioc 0 (genInvCdf F₀ α)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t
              ≤ ∫⁻ t, (Set.Ioc 0 (genInvCdf F₀ α)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t :=
            setLIntegral_le_lintegral _ _
          _ = volume (Set.Ioc 0 (genInvCdf F₀ α)) := by
            rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, one_mul]
          _ = ENNReal.ofReal (genInvCdf F₀ α) := by rw [Real.volume_Ioc, sub_zero]
      exact hIoc_lt.trans_lt ENNReal.ofReal_lt_top
    exact (hle.trans_lt hbound_lt).ne
  have hneg_int : Integrable (fun x : ℝ ↦ max (-x) 0) μ := by
    refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun x ↦ le_max_right (-x) 0)).mp ?_
    rw [lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun x ↦ le_max_right (-x) 0) (by fun_prop)]
    have hμ₀_neg : ∫⁻ t in Set.Ioi (0 : ℝ), μ₀ {x | t < max (-x) 0} ≠ ∞ := by
      rw [← lintegral_eq_lintegral_meas_lt μ₀ (ae_of_all _ fun x ↦ le_max_right (-x) 0)
        (by fun_prop)]
      exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
        (ae_of_all _ fun x ↦ le_max_right (-x) 0)).mpr
        (hF₀_int.neg.sup (integrable_zero _ _ _))
    have hcongr : ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | t < max (-x) 0} =
        ∫⁻ t in Set.Ioi (0 : ℝ), μ₀ {x | t < max (-x) 0} := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hset : {x : ℝ | t < max (-x) 0} = Set.Iio (-t) := by
        ext x; simp [lt_max_iff, ht.not_gt, lt_neg]
      have hIic_eq : Set.Iic (-t) = Set.Iio (-t) ∪ {-t} := by
        ext x; simp [le_iff_lt_or_eq]
      have hμ_sing : μ {-t} = 0 :=
        (Measure.continuousAt_cdf_iff μ (-t)).mp
          (by rw [hF.cdf_measure]; exact hF_cont.continuousAt)
      have hμ₀_sing : μ₀ {-t} = 0 :=
        (Measure.continuousAt_cdf_iff μ₀ (-t)).mp
          (by rw [hF₀.cdf_measure]; exact hcont.continuousAt)
      have hμ_Iio : μ (Set.Iio (-t)) = μ (Set.Iic (-t)) := by
        rw [hIic_eq]
        exact le_antisymm (measure_mono Set.subset_union_left)
          ((measure_union_le _ _).trans (by rw [hμ_sing, add_zero]))
      have hμ₀_Iio : μ₀ (Set.Iio (-t)) = μ₀ (Set.Iic (-t)) := by
        rw [hIic_eq]
        exact le_antisymm (measure_mono Set.subset_union_left)
          ((measure_union_le _ _).trans (by rw [hμ₀_sing, add_zero]))
      have hμ_Iic : μ.real (Set.Iic (-t)) = μ₀.real (Set.Iic (-t)) := by
        rw [← cdf_eq_real, ← cdf_eq_real, hF.cdf_measure, hF₀.cdf_measure,
          splicedParetoCdf_of_le F₀ γ α (by linarith : -t ≤ genInvCdf F₀ α)]
      have h1 : μ (Set.Iic (-t)) = ENNReal.ofReal (μ.real (Set.Iic (-t))) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      have h2 : μ₀ (Set.Iic (-t)) = ENNReal.ofReal (μ₀.real (Set.Iic (-t))) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ₀ _)]
      rw [hset, hμ_Iio, hμ₀_Iio, h1, h2, hμ_Iic]
    rwa [hcongr]
  have hid : (id : ℝ → ℝ) = fun x ↦ max x 0 - max (-x) 0 := by
    ext x
    rcases le_total x 0 with hx | hx
    · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
  rw [hid]
  exact hpos_int.sub hneg_int

/-- Probability-measure specialization of `integrable_id_splicedParetoCdf` for `F₀ = cdf μ₀`. -/
theorem integrable_id_splicedParetoCdf_cdf {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : Integrable id μ₀) (hcont : Continuous (cdf μ₀)) {γ α : ℝ} (hγ : 1 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < μ₀.quantile α) :
    Integrable id
      (isCdf_splicedParetoCdf (isCdf_cdf μ₀) hcont (zero_lt_one.trans hγ) hα
        (by rwa [genInvCdf_cdf])).toStieltjesFunction.measure := by
  have hmeas : (isCdf_cdf μ₀).toStieltjesFunction.measure = μ₀ := by
    let _ : IsProbabilityMeasure (isCdf_cdf μ₀).toStieltjesFunction.measure :=
      (isCdf_cdf μ₀).isProbabilityMeasure_measure
    exact Measure.eq_of_cdf _ _ (by ext x; rw [(isCdf_cdf μ₀).cdf_measure])
  exact integrable_id_splicedParetoCdf (isCdf_cdf μ₀) hcont (by rwa [hmeas]) hγ hα
    (by rwa [genInvCdf_cdf])

/-- Bridge from Theorem 5.1 (`cvar_splicedParetoCdf`) to `ProbabilityTheory.expectedShortfall`
for the Lebesgue–Stieltjes probability measure induced by `splicedParetoCdf F₀ γ α`. -/
theorem expectedShortfall_splicedParetoCdf {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀) (hcont : Continuous F₀)
    {γ α : ℝ} (hγ : 1 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < genInvCdf F₀ α) :
    expectedShortfall
        (isCdf_splicedParetoCdf hF₀ hcont (zero_lt_one.trans hγ) hα
          hq).toStieltjesFunction.measure
        α =
      (γ / (γ - 1)) * genInvCdf F₀ α := by
  rw [expectedShortfall_apply]
  simp_rw [(isCdf_splicedParetoCdf hF₀ hcont (zero_lt_one.trans hγ) hα hq).quantile_measure]
  exact (cvar_splicedParetoCdf hF₀ hcont hγ hα hq).1

/-- Bridge from Theorem 5.1 (`cvar_splicedParetoCdf`) to `choquetDistortedLoss` with
`shortfallDistortion α`: when `Integrable id hF₀.toStieltjesFunction.measure` and `1 < γ`,
`choquetDistortedLoss (shortfallDistortion α) (splicedParetoCdf F₀ γ α)` equals
`(γ / (γ - 1)) * genInvCdf F₀ α`. -/
theorem choquetDistortedLoss_splicedParetoCdf {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀)
    (hcont : Continuous F₀) (hF₀_int : Integrable id hF₀.toStieltjesFunction.measure)
    {γ α : ℝ} (hγ : 1 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < genInvCdf F₀ α) :
    choquetDistortedLoss (shortfallDistortion α) (splicedParetoCdf F₀ γ α) =
      (γ / (γ - 1)) * genInvCdf F₀ α := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  rw [choquetDistortedLoss_shortfallDistortion_eq_inv_mul_setIntegral_genInvCdf
    (isCdf_splicedParetoCdf hF₀ hcont hγ0 hα hq)
    (integrable_id_splicedParetoCdf hF₀ hcont hF₀_int hγ hα hq) hα]
  exact (cvar_splicedParetoCdf hF₀ hcont hγ hα hq).1

/-- Direct equivalence between `choquetDistortedLoss (shortfallDistortion α)` and
`expectedShortfall` for `splicedParetoCdf F₀ γ α`. -/
theorem choquetDistortedLoss_splicedParetoCdf_eq_expectedShortfall {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀)
    (hcont : Continuous F₀) (hF₀_int : Integrable id hF₀.toStieltjesFunction.measure)
    {γ α : ℝ} (hγ : 1 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < genInvCdf F₀ α) :
    choquetDistortedLoss (shortfallDistortion α) (splicedParetoCdf F₀ γ α) =
      expectedShortfall
        (isCdf_splicedParetoCdf hF₀ hcont (zero_lt_one.trans hγ) hα
          hq).toStieltjesFunction.measure
        α :=
  (choquetDistortedLoss_splicedParetoCdf hF₀ hcont hF₀_int hγ hα hq).trans
    (expectedShortfall_splicedParetoCdf hF₀ hcont hγ hα hq).symm

/-- **Unconditional mean decomposition from the proof of Theorem 5.1** (`main.tex` lines 425–430):
when `genInvCdf F₀` is integrable on `(0, α)`, the full quantile integral over `(0, 1)` of
`splicedParetoCdf F₀ γ α` decomposes into the lower-tail integral `∫ t in Ioo 0 α, F₀⁻¹(t)` plus
the Pareto upper-tail contribution `(1 - α) * (γ / (γ - 1)) * F₀⁻¹(α)`. -/
theorem setIntegral_genInvCdf_splicedParetoCdf_unit {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀)
    (hcont : Continuous F₀) {γ α : ℝ} (hγ : 1 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hq : 0 < genInvCdf F₀ α) (hint : IntegrableOn (genInvCdf F₀) (Set.Ioo 0 α)) :
    ∫ t in Set.Ioo (0 : ℝ) 1, genInvCdf (splicedParetoCdf F₀ γ α) t =
      (∫ t in Set.Ioo 0 α, genInvCdf F₀ t) + (1 - α) * (γ / (γ - 1)) * genInvCdf F₀ α := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hunion : Set.Ioo (0 : ℝ) 1 = Set.Ioc 0 α ∪ Set.Ioo α 1 :=
    (Ioc_union_Ioo_eq_Ioo hα.1.le hα.2).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) α) (Set.Ioo α 1) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2.not_gt hx₂.1
  have hcongr_Ioc :
      EqOn (genInvCdf (splicedParetoCdf F₀ γ α)) (genInvCdf F₀) (Set.Ioc 0 α) :=
    fun _ ht ↦ genInvCdf_splicedParetoCdf_of_mem_Ioc hF₀ hcont hγ0 hα hq ht
  have hint_F₀_Ioc : IntegrableOn (genInvCdf F₀) (Set.Ioc 0 α) := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hint_Ioc : IntegrableOn (genInvCdf (splicedParetoCdf F₀ γ α)) (Set.Ioc 0 α) :=
    hint_F₀_Ioc.congr_fun hcongr_Ioc.symm measurableSet_Ioc
  have h_tail_eq := setIntegral_genInvCdf_splicedParetoCdf_Ioo hF₀ hcont hγ hα hq
  have h_tail_pos : 0 < (1 - α) * (γ / (γ - 1)) * genInvCdf F₀ α :=
    mul_pos (mul_pos (sub_pos.mpr hα.2) (div_pos hγ0 (sub_pos.mpr hγ))) hq
  have hint_Ioo : IntegrableOn (genInvCdf (splicedParetoCdf F₀ γ α)) (Set.Ioo α 1) := by
    by_contra hnot
    exact h_tail_pos.ne' (h_tail_eq.symm.trans (integral_undef hnot))
  rw [hunion, setIntegral_union hdisj measurableSet_Ioo hint_Ioc hint_Ioo,
    setIntegral_congr_fun measurableSet_Ioc hcongr_Ioc, integral_Ioc_eq_integral_Ioo, h_tail_eq]

/-- **Strict anti-monotonicity in `γ` of Expected Shortfall in Theorem 5.1** (refuting the
comment `"hence it is increasing with γ"` at `main.tex` lines 416 and 438): whenever
`0 < genInvCdf F₀ α`, `γ ↦ (1 - α)⁻¹ * ∫ t in Ioo α 1, genInvCdf (splicedParetoCdf F₀ γ α) t`
is strictly decreasing on `(1, ∞)`. -/
theorem strictAntiOn_cvar_splicedParetoCdf_gamma {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀)
    (hcont : Continuous F₀) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hq : 0 < genInvCdf F₀ α) :
    StrictAntiOn
      (fun γ ↦ (1 - α)⁻¹ * ∫ t in Set.Ioo α 1, genInvCdf (splicedParetoCdf F₀ γ α) t)
      (Set.Ioi 1) := by
  intro γ₁ (hγ₁ : 1 < γ₁) γ₂ (hγ₂ : 1 < γ₂) hlt
  dsimp only
  rw [(cvar_splicedParetoCdf hF₀ hcont hγ₁ hα hq).1,
    (cvar_splicedParetoCdf hF₀ hcont hγ₂ hα hq).1]
  have h1 : 0 < γ₁ - 1 := sub_pos.mpr hγ₁
  have h2 : 0 < γ₂ - 1 := sub_pos.mpr hγ₂
  have hratio : γ₂ / (γ₂ - 1) < γ₁ / (γ₁ - 1) := by
    rw [div_lt_div_iff₀ h2 h1]
    nlinarith
  exact mul_lt_mul_of_pos_right hratio hq

private lemma paretoMeasure_one_two_props :
    let F₀ : ℝ → ℝ := cdf (paretoMeasure 1 2)
    let α : ℝ := 3 / 4
    IsCdf F₀ ∧ Continuous F₀ ∧ F₀ 0 < α ∧ genInvCdf F₀ α = 2 := by
  dsimp only
  set F₀ : ℝ → ℝ := (cdf (paretoMeasure 1 2) : ℝ → ℝ)
  have hF₀ : IsCdf F₀ := isCdf_cdf _
  have hα : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hF₀_eq : ∀ x : ℝ, F₀ x = if x < 1 then 0 else 1 - (1 / x) ^ (2 : ℝ) :=
    TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_two
  have hF₀_zero : F₀ 0 < 3 / 4 := by
    rw [hF₀_eq 0, ite_eq_left zero_lt_one]
    norm_num
  have hq : genInvCdf F₀ (3 / 4) = 2 := by
    refine le_antisymm ?_ ?_
    · refine hF₀.genInvCdf_le_of_le hα.1 ?_
      rw [hF₀_eq 2, ite_eq_right (by norm_num), Real.rpow_two]
      norm_num
    · refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ hF₀.le_genInvCdf_of_lt hα.2 ?_
      rw [hF₀_eq x]
      by_cases hx1 : x < 1
      · rw [ite_eq_left hx1]; norm_num
      · rw [ite_eq_right hx1, Real.rpow_two]
        have hxpos : 0 < x := zero_lt_one.trans_le (not_lt.mp hx1)
        have hdiv : (1 / 2 : ℝ) < 1 / x := one_div_lt_one_div_of_lt hxpos hx
        nlinarith
  have hq_pos : 0 < genInvCdf F₀ (3 / 4) := by rw [hq]; norm_num
  have hthresh : paretoThreshold F₀ 2 (3 / 4) = 1 := by
    rw [paretoThreshold_def, hq]
    have h14 : (1 - (3 / 4 : ℝ)) = (1 / 2 : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; norm_num
    rw [h14, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have htail : paretoTailCdf F₀ 2 (3 / 4) = F₀ := by
    ext x
    rw [paretoTailCdf_eq_cdf_paretoMeasure zero_lt_two hα hq_pos x, hthresh]
  have hcont : Continuous F₀ := by
    rw [← htail]
    exact continuous_paretoTailCdf zero_lt_two hα hq_pos
  exact ⟨hF₀, hcont, hF₀_zero, hq⟩

/-- **Counterexample to the printed right-hand side of equation (5.8) `\label{w1}` in Theorem 5.1**
(see `README.md#formalization-notes` Item 4):
Let `F₀ = cdf (paretoMeasure 1 2)` with shape `γ = 2 > 1` and level `α = 3 / 4 ∈ (0, 1)`. Then
`F₀` is a continuous CDF with `F₀ 0 = 0 < α`, quantile `genInvCdf F₀ (3 / 4) = 2 > 0`, and
`splicedParetoCdf F₀ 2 (3 / 4) = F₀`. The true Expected Shortfall of
`splicedParetoCdf F₀ 2 (3 / 4)` and of `F₀` at `α = 3 / 4` are both `4`, whereas the printed
right-hand side `CVaR_{F₀, α} + (1 - γ)⁻¹ * F₀⁻¹(α)` of equation (5.8) evaluates to
`4 + (1 - 2)⁻¹ * 2 = 2 ≠ 4`. -/
theorem printed_thm_pareto_counterexample :
    let F₀ : ℝ → ℝ := cdf (paretoMeasure 1 2)
    let γ : ℝ := 2
    let α : ℝ := 3 / 4
    IsCdf F₀ ∧ Continuous F₀ ∧ F₀ 0 < α ∧ genInvCdf F₀ α = 2 ∧
      splicedParetoCdf F₀ γ α = F₀ ∧
      (1 - α)⁻¹ * (∫ t in Set.Ioo α 1, genInvCdf (splicedParetoCdf F₀ γ α) t) = 4 ∧
      (1 - α)⁻¹ * (∫ t in Set.Ioo α 1, genInvCdf F₀ t) + (1 - γ)⁻¹ * genInvCdf F₀ α = 2 ∧
      (1 - α)⁻¹ * (∫ t in Set.Ioo α 1, genInvCdf (splicedParetoCdf F₀ γ α) t) ≠
        (1 - α)⁻¹ * (∫ t in Set.Ioo α 1, genInvCdf F₀ t) + (1 - γ)⁻¹ * genInvCdf F₀ α := by
  dsimp only
  obtain ⟨hF₀, hcont, hF₀_zero, hq⟩ := paretoMeasure_one_two_props
  set F₀ : ℝ → ℝ := (cdf (paretoMeasure 1 2) : ℝ → ℝ)
  have hα : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hγ : (1 : ℝ) < 2 := by norm_num
  have hq_pos : 0 < genInvCdf F₀ (3 / 4) := by rw [hq]; norm_num
  have hthresh : paretoThreshold F₀ 2 (3 / 4) = 1 := by
    rw [paretoThreshold_def, hq]
    have h14 : (1 - (3 / 4 : ℝ)) = (1 / 2 : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; norm_num
    rw [h14, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have htail : paretoTailCdf F₀ 2 (3 / 4) = F₀ := by
    ext x
    rw [paretoTailCdf_eq_cdf_paretoMeasure zero_lt_two hα hq_pos x, hthresh]
  have hsplice : splicedParetoCdf F₀ 2 (3 / 4) = F₀ := by
    ext x
    rw [splicedParetoCdf_def, htail, ite_id]
  have hcvar :
      (1 - (3 / 4 : ℝ))⁻¹ *
        (∫ t in Set.Ioo (3 / 4 : ℝ) 1, genInvCdf (splicedParetoCdf F₀ 2 (3 / 4)) t) = 4 := by
    rw [(cvar_splicedParetoCdf hF₀ hcont hγ hα hq_pos).1, hq]
    norm_num
  have hcvar₀ :
      (1 - (3 / 4 : ℝ))⁻¹ * (∫ t in Set.Ioo (3 / 4 : ℝ) 1, genInvCdf F₀ t) = 4 := by
    rw [← hsplice, hcvar]
  refine ⟨hF₀, hcont, hF₀_zero, hq, hsplice, hcvar, ?_, ?_⟩
  · rw [hcvar₀, hq]; norm_num
  · rw [hcvar, hcvar₀, hq]; norm_num

/-- **Counterexample to the monotonicity claim in Theorem 5.1 (`main.tex` line 416)**: for
`F₀ = cdf (paretoMeasure 1 2)`, `α = 3 / 4`, and `γ₁ = 2 < γ₂ = 3`, the spliced Expected Shortfall
satisfies `CVaR_{3, 3/4} = 3 < 4 = CVaR_{2, 3/4}`. -/
theorem printed_thm_pareto_mono_counterexample :
    let F₀ : ℝ → ℝ := cdf (paretoMeasure 1 2)
    let α : ℝ := 3 / 4
    let γ₁ : ℝ := 2
    let γ₂ : ℝ := 3
    IsCdf F₀ ∧ Continuous F₀ ∧ F₀ 0 < α ∧ genInvCdf F₀ α = 2 ∧
      γ₁ < γ₂ ∧
      (1 - α)⁻¹ * (∫ t in Set.Ioo α 1, genInvCdf (splicedParetoCdf F₀ γ₂ α) t) = 3 ∧
      (1 - α)⁻¹ * (∫ t in Set.Ioo α 1, genInvCdf (splicedParetoCdf F₀ γ₁ α) t) = 4 ∧
      (1 - α)⁻¹ * (∫ t in Set.Ioo α 1, genInvCdf (splicedParetoCdf F₀ γ₂ α) t) <
        (1 - α)⁻¹ * (∫ t in Set.Ioo α 1, genInvCdf (splicedParetoCdf F₀ γ₁ α) t) := by
  dsimp only
  obtain ⟨hF₀, hcont, hF₀_zero, hq⟩ := paretoMeasure_one_two_props
  set F₀ : ℝ → ℝ := (cdf (paretoMeasure 1 2) : ℝ → ℝ)
  have hα : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hq_pos : 0 < genInvCdf F₀ (3 / 4) := by rw [hq]; norm_num
  have hcvar₁ :
      (1 - (3 / 4 : ℝ))⁻¹ *
        (∫ t in Set.Ioo (3 / 4 : ℝ) 1, genInvCdf (splicedParetoCdf F₀ 2 (3 / 4)) t) = 4 := by
    rw [(cvar_splicedParetoCdf hF₀ hcont (by norm_num) hα hq_pos).1, hq]
    norm_num
  have hcvar₂ :
      (1 - (3 / 4 : ℝ))⁻¹ *
        (∫ t in Set.Ioo (3 / 4 : ℝ) 1, genInvCdf (splicedParetoCdf F₀ 3 (3 / 4)) t) = 3 := by
    rw [(cvar_splicedParetoCdf hF₀ hcont (by norm_num) hα hq_pos).1, hq]
    norm_num
  refine ⟨hF₀, hcont, hF₀_zero, hq, by norm_num, hcvar₂, hcvar₁, ?_⟩
  linarith

end Section5_1

end Papers.arxiv_2212_12419
