module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Huber, "Tight relative estimation in
   the mean of Bernoulli random variables", arXiv:2210.12861 (v1),
   https://arxiv.org/abs/2210.12861. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12861.GeoExpGamma
public import Papers.arxiv_2210_12861.ShiftedGridUnbiased

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Source Discrepancy Counterexamples for `arXiv:2210.12861v1`

Provides compiling counterexamples on genuine probability carriers (verified under standard Lean
axioms `propext`, `Classical.choice`, `Quot.sound`) for formula and monotonicity slips in
Mark Huber, *Tight relative estimation in the mean of Bernoulli random variables*
(`arXiv:2210.12861v1`), alongside cross-references to the repaired statements proved in
`TwoStageDKLR.lean` and `ShiftedGridUnbiased.lean`.

## Main declarations

* `Papers.arxiv_2210_12861.counterexample_twoStage_step1_lower_bound` and
  `Papers.arxiv_2210_12861.counterexample_twoStage_step1_lower_bound_gbas`: setting
  `a = p̂₁ / (1 + ε)` in Step 1 of `two_stage_dklr` (`arXiv:2210.12861v1`, §2) violates
  `ℙ(p < a) ≤ δ / 2`, both on a Dirac `(√ε, δ / 2)`-ras for every `0 < ε < 1, 0 < δ < 1` and on
  the actual `GBAS` estimator (`k = gbasSampleSize (√ε) (δ / 2) = 2`) at `ε = 81 / 100`,
  `δ = 1 / 5` for every `0 < p ≤ 1`; the sharp bound `a = p̂₁ / (1 + √ε)` is formalized in
  `twoStageLowerBound` and `twoStageDklr_isRas`.
* `Papers.arxiv_2210_12861.counterexample_findKError_not_antitone`: increasing `k` above
  `findK` (`arXiv:2210.12861v1`, §2) does not preserve `findKError ≤ δ`, as witnessed at
  `ε = 1 / 10`, `δ = 4 / 5`, `[a, b] = [1 / 2, 13 / 25]`, where `findK = 2` (`findKError = 3 / 4`)
  but `findKError` at `k = 3` equals `207027 / 250000 > 4 / 5`.
* `Papers.arxiv_2210_12861.counterexample_twoStage_step_width`: the literal Stage-2 uniform
  subinterval step width `ε * (1 - a) / 10` (`arXiv:2210.12861v1`, §2, `two_stage_dklr`) yields
  `(1 + ε) * a < b` whenever `0 < a < 1 / 11`, causing `findKError ε a b k` to stay strictly
  above `1 / 2` for all sufficiently large `k` (repaired by `twoStagePartitionSteps` using
  `min (ε * (1 - a) / 10) (ε * a / 2)`).
* `Papers.arxiv_2210_12861.counterexample_shiftedGridPoint_not_uniform`,
  `Papers.arxiv_2210_12861.counterexample_shiftedGridPoint_individual_biased`, and
  `Papers.arxiv_2210_12861.counterexample_shiftedGridPoint_unconditional_biased`: for `n = 2` and
  `U ~ Unif([0, 1])`, the first shifted-grid coordinate `U₀ = U / 2` (`arXiv:2210.12861v1`, §3,
  eq. (18)) has law `Unif([0, 1 / 2])` rather than `Unif([0, 1])`, and the individual estimator
  `(k - 1) / F⁻¹_{[G | M]}(U₀)` is strictly biased upward both conditionally at `M = 2, k = 2` and
  unconditionally over `M ~ NegBin(2, p)` for every `0 < p ≤ 1`, whereas the grid average
  `p̂_unb` is strictly unbiased (`unbiased_shiftedGridUnbiasedEstimator`).

## Source correspondence

* Section 2, Step 1 of `two_stage_dklr` (`arXiv:2210.12861v1`):
  `counterexample_twoStage_step1_lower_bound`, `counterexample_twoStage_step1_lower_bound_gbas`.
* Section 2, `find_k` monotonicity & Stage-2 grid width (`arXiv:2210.12861v1`):
  `counterexample_findKError_not_antitone`, `counterexample_twoStage_step_width`.
* Section 3, eq. (18) and individual coordinate claim (`arXiv:2210.12861v1`):
  `counterexample_shiftedGridPoint_not_uniform`,
  `counterexample_shiftedGridPoint_individual_biased`,
  `counterexample_shiftedGridPoint_unconditional_biased`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full bibliographic details and discussion.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12861

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal BigOperators Interval

/-! ### Discrepancy 1: Step 1 Lower Bound in `two_stage_dklr` -/

/-- **Counterexample to `a = p̂₁ / (1 + ε)` in Step 1 of `two_stage_dklr` (`arXiv:2210.12861v1`,
§2)**: For any `0 < ε < 1` and `0 < δ < 1`, let `p = 1 / (1 + √ε) ∈ (0, 1)` and take
`P = Measure.dirac (1 : ℝ)` with Stage-1 estimator `p̂₁(ω) = ω`. Then `p̂₁` is a valid
`(√ε, δ / 2)`-ras for `p`, yet `ℙ(p < p̂₁ / (1 + ε)) = 1 > δ / 2`. -/
theorem counterexample_twoStage_step1_lower_bound {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let p : ℝ := 1 / (1 + Real.sqrt ε)
    let P : Measure ℝ := Measure.dirac 1
    let pHat₁ : ℝ → ℝ := id
    0 < p ∧ p < 1 ∧
      IsRas p (Real.sqrt ε) (δ / 2) P pHat₁ ∧
      δ / 2 < P.real {ω : ℝ | p < pHat₁ ω / (1 + ε)} := by
  intro p P pHat₁
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  have hsq_lt1 : Real.sqrt ε < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hε0.le hε1
  have heps_lt_sq : ε < Real.sqrt ε := by
    calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε0.le).symm
      _ < 1 * Real.sqrt ε := mul_lt_mul_of_pos_right hsq_lt1 hsq_pos
      _ = Real.sqrt ε := one_mul _
  have hp_pos : 0 < p := div_pos zero_lt_one (by linarith)
  have hp_lt1 : p < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨hp_pos, hp_lt1, ?_, ?_⟩
  · rw [isRas_iff]
    have hemp : {ω : ℝ | |pHat₁ ω / p - 1| > Real.sqrt ε} ⊆ ({1} : Set ℝ)ᶜ := by
      intro ω hω h1
      simp only [mem_singleton_iff] at h1
      subst h1
      simp only [pHat₁, id_eq, p, mem_ofPred_eq, gt_iff_lt] at hω
      have hval : 1 / (1 / (1 + Real.sqrt ε)) - 1 = Real.sqrt ε := by
        field_simp [(by linarith : 1 + Real.sqrt ε ≠ 0)]
        ring
      rw [hval, abs_of_pos hsq_pos] at hω
      exact lt_irrefl _ hω
    have hnull : P {ω : ℝ | |pHat₁ ω / p - 1| > Real.sqrt ε} = 0 :=
      measure_mono_null hemp (by simp [P])
    rw [Measure.real, hnull]
    simp only [ENNReal.toReal_zero]
    linarith
  · have hmem : (1 : ℝ) ∈ {ω : ℝ | p < pHat₁ ω / (1 + ε)} := by
      simp only [p, pHat₁, id_eq, mem_ofPred_eq]
      exact div_lt_div_of_pos_left zero_lt_one (by linarith) (by linarith)
    have hprob1 : P.real {ω : ℝ | p < pHat₁ ω / (1 + ε)} = 1 := by
      rw [Measure.real, Measure.dirac_apply' _ (measurableSet_lt measurable_const (by fun_prop)),
        Set.indicator_of_mem hmem]
      simp
    linarith

private lemma exp_neg_ten_le : Real.exp (-10) ≤ 1 / 10000 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 10
  have hlow : (10000 : ℝ) ≤ Real.exp 10 := by
    calc (10000 : ℝ) ≤ ∑ i ∈ Finset.range 10, (10 : ℝ) ^ i / i.factorial := by
          norm_num [Finset.sum_range_succ]
      _ ≤ Real.exp 10 := hsum
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hlow)

private lemma exp_neg_ten_div_nineteen_bounds :
    1000 / 1693 ≤ Real.exp (-(10 / 19)) ∧ Real.exp (-(100 / 181)) < 1629 / 2810 := by
  refine ⟨?_, ?_⟩
  · have hb := Real.exp_bound (x := 10 / 19) (n := 5)
      (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
    have habs := (abs_le.mp hb).2
    have hup : Real.exp (10 / 19) ≤ 1693 / 1000 := by
      have hterm : (∑ m ∈ Finset.range 5, (10 / 19 : ℝ) ^ m / m.factorial) +
          |(10 / 19 : ℝ)| ^ 5 * (5 + 1) / ((Nat.factorial 5 : ℝ) * 5) ≤ 1693 / 1000 := by
        rw [abs_of_nonneg (by norm_num)]
        norm_num [Finset.sum_range_succ]
      linarith
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (Real.exp_pos (10 / 19)) hup
    norm_num at hinv
    exact hinv
  · have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 100 / 181) 4
    have hlow : (2810 / 1629 : ℝ) < Real.exp (100 / 181) := by
      calc (2810 / 1629 : ℝ) < ∑ i ∈ Finset.range 4, (100 / 181 : ℝ) ^ i / i.factorial := by
            norm_num [Finset.sum_range_succ]
        _ ≤ Real.exp (100 / 181) := hsum
    rw [Real.exp_neg]
    have hinv := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2810 / 1629) hlow
    norm_num at hinv
    exact hinv

/-- **Counterexample to `a = p̂₁ / (1 + ε)` on the actual `GBAS` estimator (`arXiv:2210.12861v1`,
§2)**: At `ε = 81 / 100` (`√ε = 9 / 10`), `δ = 1 / 5` (`δ / 2 = 1 / 10`), and every `0 < p`,
the `GBAS` sample size is `gbasSampleSize (√ε) (δ / 2) = 2`, so `p̂₁(M) = (2 - 1) / M` with
`M ~ Gamma(2, p)` is a valid `(√ε, δ / 2)`-ras for `p`, yet
`ℙ(p < p̂₁ / (1 + ε)) = regularizedGamma 2 (100 / 181) > 1 / 10 = δ / 2`. -/
theorem counterexample_twoStage_step1_lower_bound_gbas {p : ℝ} (hp0 : 0 < p) :
    let ε : ℝ := 81 / 100
    let δ : ℝ := 1 / 5
    let P : Measure ℝ := ProbabilityTheory.gammaMeasure 2 p
    let pHat₁ : ℝ → ℝ := fun x ↦ gbasEstimator 2 x
    gbasSampleSize (Real.sqrt ε) (δ / 2) = 2 ∧
      IsRas p (Real.sqrt ε) (δ / 2) P pHat₁ ∧
      δ / 2 < P.real {x : ℝ | p < pHat₁ x / (1 + ε)} := by
  intro ε δ P pHat₁
  have hsq : Real.sqrt ε = 9 / 10 := by
    dsimp only [ε]
    rw [show (81 / 100 : ℝ) = (9 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hδ2 : δ / 2 = 1 / 10 := by norm_num [δ]
  have herr_le : gbasRelativeErrorProb 2 (9 / 10) ≤ 1 / 10 := by
    rw [gbasRelativeErrorProb_eq_compl_Icc le_rfl (by norm_num : (0 : ℝ) < 9 / 10)
      (by norm_num : (9 / 10 : ℝ) < 1)]
    set μ := ProbabilityTheory.gammaMeasure ((2 : ℕ) : ℝ) (((2 : ℕ) : ℝ) - 1)
    have : IsProbabilityMeasure μ :=
      ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
    have hsub : (Icc (1 / (1 + (9 / 10 : ℝ))) (1 / (1 - 9 / 10)))ᶜ ⊆
        (Ioc (1 / (1 + (9 / 10 : ℝ))) (1 / (1 - 9 / 10)))ᶜ :=
      compl_subset_compl.mpr Ioc_subset_Icc_self
    have hmono : μ.real (Icc (1 / (1 + (9 / 10 : ℝ))) (1 / (1 - 9 / 10)))ᶜ ≤
        μ.real (Ioc (1 / (1 + (9 / 10 : ℝ))) (1 / (1 - 9 / 10)))ᶜ :=
      measureReal_mono hsub
    rw [measureReal_compl measurableSet_Ioc, probReal_univ] at hmono
    have hrate : (((2 : ℕ) : ℝ) - 1) = 1 := by norm_num
    have hioc : μ.real (Ioc (1 / (1 + (9 / 10 : ℝ))) (1 / (1 - 9 / 10))) =
        TauCeti.regularizedGamma ((2 : ℕ) : ℝ) 10 -
          TauCeti.regularizedGamma ((2 : ℕ) : ℝ) (10 / 19) := by
      dsimp only [μ]
      rw [hrate, TauCeti.Probability.measureReal_Ioc_gammaMeasure (by norm_num) one_pos
        (by norm_num)]
      norm_num
    have hg10 : TauCeti.regularizedGamma ((2 : ℕ) : ℝ) 10 = 1 - 11 * Real.exp (-10) := by
      rw [TauCeti.regularizedGamma_natCast (by decide : 2 ≠ 0) (by norm_num)]
      norm_num [Finset.sum_range_succ]
      ring
    have hg19 : TauCeti.regularizedGamma ((2 : ℕ) : ℝ) (10 / 19) =
        1 - (29 / 19) * Real.exp (-(10 / 19)) := by
      rw [TauCeti.regularizedGamma_natCast (by decide : 2 ≠ 0) (by norm_num)]
      norm_num [Finset.sum_range_succ]
      ring
    rw [hioc, hg10, hg19] at hmono
    have h10 := exp_neg_ten_le
    have h19 := exp_neg_ten_div_nineteen_bounds.1
    linarith
  have hk_eq : gbasSampleSize (Real.sqrt ε) (δ / 2) = 2 := by
    rw [hsq, hδ2]
    refine le_antisymm ?_
      (gbasSampleSize_spec (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num : (0 : ℝ) < 1 / 10)).1
    rw [gbasSampleSize_def]
    exact Nat.sInf_le ⟨le_rfl, herr_le⟩
  refine ⟨hk_eq, ?_, ?_⟩
  · rw [hsq, hδ2]
    exact gbas_isRas le_rfl hp0 ⟨aemeasurable_id, Measure.map_id⟩ herr_le
  · have : IsProbabilityMeasure P := ProbabilityTheory.isProbabilityMeasure_gammaMeasure two_pos hp0
    set c : ℝ := (100 / 181) / p
    have hc_pos : 0 < c := div_pos (by norm_num) hp0
    have hset_eq : {x : ℝ | p < pHat₁ x / (1 + ε)} = Ioo 0 c := by
      ext x
      simp only [pHat₁, gbasEstimator_def, ε, c, mem_ofPred_eq, mem_Ioo]
      rcases le_or_gt x 0 with hx | hx
      · have hle : (((2 : ℕ) : ℝ) - 1) / x / (1 + 81 / 100) ≤ 0 := by
          have h1 : (((2 : ℕ) : ℝ) - 1) / x ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num) hx
          exact div_nonpos_of_nonpos_of_nonneg h1 (by norm_num)
        exact ⟨fun h ↦ absurd (lt_trans hp0 h) (not_lt.mpr hle), fun h ↦ absurd hx (not_le.mpr h.1)⟩
      · constructor
        · intro h
          refine ⟨hx, ?_⟩
          rw [div_div, lt_div_iff₀ (by positivity)] at h
          rw [lt_div_iff₀ hp0]
          linarith
        · intro h
          rw [lt_div_iff₀ hp0] at h
          rw [div_div, lt_div_iff₀ (by positivity)]
          linarith
    have hsing : P {c} = 0 := by
      dsimp only [P]
      rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
        withDensity_apply _ (measurableSet_singleton c),
        Measure.restrict_singleton, volume_singleton, zero_smul, lintegral_zero_measure]
    have hprob_ioo : P.real (Ioo 0 c) = P.real (Ioc 0 c) := by
      have hunion : Ioc 0 c = Ioo 0 c ∪ {c} := (Ioo_union_right hc_pos).symm
      rw [hunion, measureReal_union (by simp) (measurableSet_singleton c), measureReal_def,
        measureReal_def, hsing, ENNReal.toReal_zero, add_zero]
    have hprob_val : P.real (Ioc 0 c) = TauCeti.regularizedGamma 2 (100 / 181) := by
      dsimp only [P]
      rw [TauCeti.Probability.measureReal_Ioc_gammaMeasure two_pos hp0 hc_pos.le]
      have hpc : p * c = 100 / 181 := by
        dsimp only [c]
        field_simp [hp0.ne']
      have hp0' : p * 0 = 0 := mul_zero p
      rw [hpc, hp0', TauCeti.regularizedGamma_eq_zero_of_nonpos_right 2 le_rfl, sub_zero]
    have hg181 : TauCeti.regularizedGamma ((2 : ℕ) : ℝ) (100 / 181) =
        1 - (281 / 181) * Real.exp (-(100 / 181)) := by
      rw [TauCeti.regularizedGamma_natCast (by decide : 2 ≠ 0) (by norm_num)]
      norm_num [Finset.sum_range_succ]
      ring
    have h181 := exp_neg_ten_div_nineteen_bounds.2
    rw [hδ2, hset_eq, hprob_ioo, hprob_val]
    change 1 / 10 < TauCeti.regularizedGamma ((2 : ℕ) : ℝ) (100 / 181)
    linarith

/-! ### Discrepancy 2: Non-Antitonicity of `findKError` in `k` -/

private lemma shiftedNegBinMeasure_real_finset {k : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (s : Finset ℕ) :
    (shiftedNegBinMeasure k p).real (s : Set ℕ) =
      ∑ t ∈ s, (shiftedNegBinMeasure k p).real {t} := by
  have : IsProbabilityMeasure (shiftedNegBinMeasure k p) :=
    isProbabilityMeasure_shiftedNegBinMeasure hp hp1
  have hset : (s : Set ℕ) = ⋃ t ∈ s, ({t} : Set ℕ) := by ext t; simp
  rw [hset, measureReal_biUnion_finset (fun a _ b _ hab ↦ by simp [hab])
    (fun _ _ ↦ measurableSet_singleton _)]

/-- **Counterexample to antitonicity of `findKError` (`arXiv:2210.12861v1`, §2)**: At
`ε = 1 / 10`, `δ = 4 / 5`, and `[a, b] = [1 / 2, 13 / 25]`, `findK` returns `2` with
`findKError = 3 / 4 ≤ 4 / 5`, whereas increasing `k` to `3` yields
`findKError (1 / 10) (1 / 2) (13 / 25) 3 = 207027 / 250000 > 4 / 5`. -/
theorem counterexample_findKError_not_antitone :
    findK (1 / 10) (4 / 5) (1 / 2) (13 / 25) = 2 ∧
      findKError (1 / 10) (1 / 2) (13 / 25) 2 = 3 / 4 ∧
      4 / 5 < findKError (1 / 10) (1 / 2) (13 / 25) 3 := by
  have hp1_0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1_1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hp2_0 : (0 : ℝ) < 13 / 25 := by norm_num
  have hp2_1 : (13 / 25 : ℝ) ≤ 1 := by norm_num
  have : IsProbabilityMeasure (shiftedNegBinMeasure 2 (1 / 2)) :=
    isProbabilityMeasure_shiftedNegBinMeasure hp1_0 hp1_1
  have : IsProbabilityMeasure (shiftedNegBinMeasure 2 (13 / 25)) :=
    isProbabilityMeasure_shiftedNegBinMeasure hp2_0 hp2_1
  have : IsProbabilityMeasure (shiftedNegBinMeasure 3 (1 / 2)) :=
    isProbabilityMeasure_shiftedNegBinMeasure hp1_0 hp1_1
  have : IsProbabilityMeasure (shiftedNegBinMeasure 3 (13 / 25)) :=
    isProbabilityMeasure_shiftedNegBinMeasure hp2_0 hp2_1
  have herr2 : findKError (1 / 10) (1 / 2) (13 / 25) 2 = 3 / 4 := by
    rw [findKError_def]
    have hs1 : {t : ℕ | (((2 : ℕ) : ℝ) - 1) / ((1 - 1 / 10) * (13 / 25)) < (t : ℝ)} =
        (({0, 1, 2} : Finset ℕ) : Set ℕ)ᶜ := by
      ext t
      simp only [mem_ofPred_eq, mem_compl_iff, Finset.coe_insert, Finset.coe_singleton,
        mem_insert_iff, mem_singleton_iff]
      rcases eq_or_ne t 0 with rfl | h0
      · norm_num
      · rcases eq_or_ne t 1 with rfl | h1
        · norm_num
        · rcases eq_or_ne t 2 with rfl | h2
          · norm_num
          · have hge3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 3 ≤ t by omega)
            simp only [h0, h1, h2, or_self, not_false_eq_true, iff_true]
            linarith
    have hs2 : {t : ℕ | (t : ℝ) < (((2 : ℕ) : ℝ) - 1) / ((1 + 1 / 10) * (1 / 2))} =
        (({0, 1} : Finset ℕ) : Set ℕ) := by
      ext t
      simp only [mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff]
      rcases eq_or_ne t 0 with rfl | h0
      · norm_num
      · rcases eq_or_ne t 1 with rfl | h1
        · norm_num
        · have hge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 2 ≤ t by omega)
          simp only [h0, h1, or_self, iff_false, not_lt]
          linarith
    rw [hs1, hs2, measureReal_compl (Finset.measurableSet _), probReal_univ,
      shiftedNegBinMeasure_real_finset hp1_0 hp1_1, shiftedNegBinMeasure_real_finset hp2_0 hp2_1]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
      Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)),
      Finset.sum_singleton]
    rw [shiftedNegBinMeasure_real_singleton_of_lt (by decide : 0 < 2),
      shiftedNegBinMeasure_real_singleton_of_lt (by decide : 1 < 2),
      shiftedNegBinMeasure_real_singleton_of_lt (by decide : 0 < 2),
      shiftedNegBinMeasure_real_singleton_of_lt (by decide : 1 < 2)]
    have hm2 := shiftedNegBinMeasure_real_singleton_add (k := 2) (n := 0) hp1_0 hp1_1
    norm_num at hm2
    linarith
  have hfind : findK (1 / 10) (4 / 5) (1 / 2) (13 / 25) = 2 := by
    rw [findK_def]
    have hmem : 2 ∈ {k : ℕ | 2 ≤ k ∧ findKError (1 / 10) (1 / 2) (13 / 25) k ≤ 4 / 5} :=
      ⟨le_rfl, by linarith⟩
    exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨2, hmem⟩ fun k hk ↦ hk.1)
  have herr3 : 4 / 5 < findKError (1 / 10) (1 / 2) (13 / 25) 3 := by
    rw [findKError_def]
    have hs1 : {t : ℕ | (((3 : ℕ) : ℝ) - 1) / ((1 - 1 / 10) * (13 / 25)) < (t : ℝ)} =
        (({0, 1, 2, 3, 4} : Finset ℕ) : Set ℕ)ᶜ := by
      ext t
      simp only [mem_ofPred_eq, mem_compl_iff, Finset.coe_insert, Finset.coe_singleton,
        mem_insert_iff, mem_singleton_iff]
      rcases lt_or_ge t 5 with hlt | hge
      · interval_cases t <;> norm_num
      · have hge5 : (5 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hge
        have hne : ¬ (t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) := by omega
        simp only [hne, not_false_eq_true, iff_true]
        linarith
    have hs2 : {t : ℕ | (t : ℝ) < (((3 : ℕ) : ℝ) - 1) / ((1 + 1 / 10) * (1 / 2))} =
        (({0, 1, 2, 3} : Finset ℕ) : Set ℕ) := by
      ext t
      simp only [mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff]
      rcases lt_or_ge t 4 with hlt | hge
      · interval_cases t <;> norm_num
      · have hge4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hge
        have hne : ¬ (t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) := by omega
        simp only [hne, iff_false, not_lt]
        linarith
    rw [hs1, hs2, measureReal_compl (Finset.measurableSet _), probReal_univ,
      shiftedNegBinMeasure_real_finset hp1_0 hp1_1, shiftedNegBinMeasure_real_finset hp2_0 hp2_1]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
      Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
      Finset.sum_singleton]
    rw [shiftedNegBinMeasure_real_singleton_of_lt (by decide : 0 < 3),
      shiftedNegBinMeasure_real_singleton_of_lt (by decide : 1 < 3),
      shiftedNegBinMeasure_real_singleton_of_lt (by decide : 2 < 3),
      shiftedNegBinMeasure_real_singleton_of_lt (by decide : 0 < 3),
      shiftedNegBinMeasure_real_singleton_of_lt (by decide : 1 < 3),
      shiftedNegBinMeasure_real_singleton_of_lt (by decide : 2 < 3)]
    have hm3 := shiftedNegBinMeasure_real_singleton_add (k := 3) (n := 0) hp1_0 hp1_1
    have hm4 := shiftedNegBinMeasure_real_singleton_add (k := 3) (n := 1) hp1_0 hp1_1
    have hn3 := shiftedNegBinMeasure_real_singleton_add (k := 3) (n := 0) hp2_0 hp2_1
    norm_num at hm3 hm4 hn3
    linarith
  exact ⟨hfind, herr2, herr3⟩

/-- **Counterexample to uniform Stage-2 step width `ε * (1 - a) / 10` (`arXiv:2210.12861v1`,
§2, `two_stage_dklr`)**: For any `0 < a < 1 / 11` and `0 < ε < 1`, setting
`b := a + ε * (1 - a) / 10` gives `a < b ≤ 1` and `(1 + ε) * a < b`, yet `findKError ε a b k`
remains strictly above `1 / 2` for all sufficiently large `k` (so `find_k` fails to terminate
when `δ ≤ 1 / 2`). -/
theorem counterexample_twoStage_step_width {a ε : ℝ} (ha0 : 0 < a) (ha11 : a < 1 / 11)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let b : ℝ := a + ε * (1 - a) / 10
    a < b ∧ b ≤ 1 ∧ (1 + ε) * a < b ∧
      ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k → 1 / 2 < findKError ε a b k := by
  intro b
  have ha1 : a < 1 := by linarith
  have hab : a < b := by
    dsimp only [b]
    linarith [mul_pos hε0 (sub_pos.mpr ha1)]
  have hb0 : 0 < b := lt_trans ha0 hab
  have hb1 : b ≤ 1 := by
    dsimp only [b]
    nlinarith
  have hgap : (1 + ε) * a < b := by
    dsimp only [b]
    nlinarith
  set c : ℝ := (1 / ((1 + ε) * a) - 1 / b) / 2
  have hc : 0 < c := by
    have := one_div_lt_one_div_of_lt (mul_pos (by linarith) ha0) hgap
    dsimp only [c]
    linarith
  set K₀ : ℕ := max 2 (max ⌈1 / (c * ((1 + ε) * a))⌉₊ ⌈4 * (1 - b) / (b ^ 2 * c ^ 2)⌉₊)
  refine ⟨hab, hb1, hgap, K₀, le_max_left _ _, fun k hk ↦ ?_⟩
  have hk2 : 2 ≤ k := (le_max_left _ _).trans hk
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_b1 : 1 / (c * ((1 + ε) * a)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans
      ((le_max_right _ _).trans hk)))
  have hk_b2 : 4 * (1 - b) / (b ^ 2 * c ^ 2) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans
      ((le_max_right _ _).trans hk)))
  have hshift : c * (k : ℝ) ≤ ((k : ℝ) - 1) / ((1 + ε) * a) - (k : ℝ) / b := by
    have hmul : 1 ≤ (k : ℝ) * (c * ((1 + ε) * a)) :=
      (div_le_iff₀ (mul_pos hc (mul_pos (by linarith) ha0))).mp hk_b1
    have h1 : 1 / ((1 + ε) * a) ≤ c * (k : ℝ) := by
      rw [div_le_iff₀ (mul_pos (by linarith) ha0)]
      linarith
    have hid : ((k : ℝ) - 1) / ((1 + ε) * a) - (k : ℝ) / b =
        2 * c * (k : ℝ) - 1 / ((1 + ε) * a) := by
      simp only [c]
      ring
    linarith
  have : IsProbabilityMeasure (shiftedNegBinMeasure k b) :=
    isProbabilityMeasure_shiftedNegBinMeasure hb0 hb1
  set μ := (shiftedNegBinMeasure k b).map (Nat.cast : ℕ → ℝ)
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_nat
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hcast.aemeasurable).mpr inferInstance
  have hmem : MemLp id 2 μ := memLp_id_map_cast_shiftedNegBinMeasure hb0 hb1
  have hmean : ∫ x, x ∂μ = (k : ℝ) / b := integral_id_map_cast_shiftedNegBinMeasure hb0 hb1
  have hvar : variance id μ = (k : ℝ) * (1 - b) / b ^ 2 :=
    variance_id_map_cast_shiftedNegBinMeasure hb0 hb1
  set S : Set ℕ := {t : ℕ | ((k : ℝ) - 1) / ((1 + ε) * a) ≤ (t : ℝ)}
  have hsub' : S ⊆ (Nat.cast : ℕ → ℝ) ⁻¹' {x : ℝ | c * (k : ℝ) ≤ |x - ∫ z, z ∂μ|} := by
    intro t ht
    simp only [mem_ofPred_eq, mem_preimage, hmean]
    have hle : c * (k : ℝ) ≤ (t : ℝ) - (k : ℝ) / b := by
      have : ((k : ℝ) - 1) / ((1 + ε) * a) ≤ (t : ℝ) := ht
      linarith
    exact hle.trans (le_abs_self _)
  have hmeas_S : MeasurableSet S := measurableSet_le measurable_const measurable_from_nat
  have hmeas_dev : MeasurableSet {x : ℝ | c * (k : ℝ) ≤ |x - ∫ z, z ∂μ|} :=
    measurableSet_le measurable_const (by fun_prop)
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem (mul_pos hc hk_pos)
  have hcheb_real : μ.real {x : ℝ | c * (k : ℝ) ≤ |x - ∫ z, z ∂μ|} ≤
      variance id μ / (c * (k : ℝ)) ^ 2 := by
    rw [Measure.real,
      ← ENNReal.toReal_ofReal (div_nonneg (variance_nonneg id μ) (sq_nonneg _))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  have hvar_eq : variance id μ / (c * (k : ℝ)) ^ 2 = (1 - b) / (b ^ 2 * c ^ 2 * (k : ℝ)) := by
    rw [hvar]
    field_simp [hb0.ne', hc.ne', hk_pos.ne']
  have hbound_le : (1 - b) / (b ^ 2 * c ^ 2 * (k : ℝ)) ≤ 1 / 4 := by
    have hmul : 4 * (1 - b) ≤ (k : ℝ) * (b ^ 2 * c ^ 2) :=
      (div_le_iff₀ (by positivity)).mp hk_b2
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hS_le : (shiftedNegBinMeasure k b).real S ≤ 1 / 4 := by
    calc (shiftedNegBinMeasure k b).real S
        ≤ (shiftedNegBinMeasure k b).real
            ((Nat.cast : ℕ → ℝ) ⁻¹' {x : ℝ | c * (k : ℝ) ≤ |x - ∫ z, z ∂μ|}) :=
          measureReal_mono hsub'
      _ = μ.real {x : ℝ | c * (k : ℝ) ≤ |x - ∫ z, z ∂μ|} := by
          rw [Measure.real, Measure.real, Measure.map_apply hcast hmeas_dev]
      _ ≤ variance id μ / (c * (k : ℝ)) ^ 2 := hcheb_real
      _ = (1 - b) / (b ^ 2 * c ^ 2 * (k : ℝ)) := hvar_eq
      _ ≤ 1 / 4 := hbound_le
  have hcompl : {t : ℕ | (t : ℝ) < ((k : ℝ) - 1) / ((1 + ε) * a)} = Sᶜ := by
    ext t
    simp [S, not_le]
  have hlow_ge : 3 / 4 ≤ (shiftedNegBinMeasure k b).real
      {t : ℕ | (t : ℝ) < ((k : ℝ) - 1) / ((1 + ε) * a)} := by
    rw [hcompl, measureReal_compl hmeas_S, probReal_univ]
    linarith
  rw [findKError_def]
  have hfirst : 0 ≤ (shiftedNegBinMeasure k a).real
      {t : ℕ | ((k : ℝ) - 1) / ((1 - ε) * b) < (t : ℝ)} := measureReal_nonneg
  linarith

/-! ### Discrepancy 3: Individual Shifted-Grid Coordinate Law and Bias -/

/-- **Counterexample to individual coordinate uniformity (`arXiv:2210.12861v1`, §3, eq. (18))**:
For `n = 2` and `U ~ Unif([0, 1])`, the first shifted-grid coordinate `U₀ = U / 2` satisfies
`ℙ(U₀ ≤ 1 / 2) = 1 ≠ 1 / 2 = ℙ(U ≤ 1 / 2)`, so `U₀` does not have law `Unif([0, 1])`. -/
theorem counterexample_shiftedGridPoint_not_uniform :
    let μ₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    μ₀.real {u : ℝ | shiftedGridPoint 2 0 u ≤ 1 / 2} = 1 ∧
      μ₀.real {u : ℝ | u ≤ 1 / 2} = 1 / 2 := by
  intro μ₀
  have : IsProbabilityMeasure μ₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  let hU_id : HasLaw id μ₀ μ₀ := ⟨aemeasurable_id, Measure.map_id⟩
  have hlaw0 := hasLaw_shiftedGridPoint hU_id (by norm_num : 1 ≤ 2) (by norm_num : 0 < 2)
  have hprob1 : μ₀.real {u : ℝ | shiftedGridPoint 2 0 u ≤ 1 / 2} = 1 := by
    have : IsProbabilityMeasure
        (TauCeti.Probability.uniformMeasure (((0 : ℕ) : ℝ) / 2) (((0 + 1 : ℕ) : ℝ) / 2)) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
    have hset : {u : ℝ | shiftedGridPoint 2 0 u ≤ 1 / 2} =
        (fun ω ↦ shiftedGridPoint 2 0 (id ω)) ⁻¹' Iic (1 / 2) := rfl
    rw [hset, Measure.real,
      ← Measure.map_apply_of_aemeasurable hlaw0.aemeasurable measurableSet_Iic,
      hlaw0.map_eq, ← Measure.real, ← ProbabilityTheory.cdf_eq_real]
    norm_num
    rw [TauCeti.Probability.cdf_uniformMeasure (by norm_num)]
    norm_num
  have hprob2 : μ₀.real {u : ℝ | u ≤ 1 / 2} = 1 / 2 := by
    have hset : {u : ℝ | u ≤ 1 / 2} = Iic (1 / 2) := rfl
    rw [hset, ← ProbabilityTheory.cdf_eq_real,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
    norm_num
  exact ⟨hprob1, hprob2⟩

private lemma integrable_inv_inverseRegularizedGamma_shiftedGridPoint {m n i : ℕ} (hm : 2 ≤ m)
    (hn : 1 ≤ n) (hi : i < n) :
    Integrable (fun u ↦ (TauCeti.inverseRegularizedGamma (m : ℝ) (shiftedGridPoint n i u))⁻¹)
      (TauCeti.Probability.uniformMeasure 0 1) := by
  set μ₀ := TauCeti.Probability.uniformMeasure 0 1
  have : IsProbabilityMeasure μ₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (m : ℝ) 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hm_pos one_pos
  have hlaw_q := hasLaw_inverseRegularizedGamma_uniform hm_pos ⟨aemeasurable_id, Measure.map_id⟩
  have hint_gamma : Integrable (fun x : ℝ ↦ x⁻¹) (ProbabilityTheory.gammaMeasure (m : ℝ) 1) := by
    have h1 := (TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff hm_pos one_pos 1).mpr
      (by simpa using hm1)
    simpa using h1
  have hg_int : IntegrableOn (fun u ↦ (TauCeti.inverseRegularizedGamma (m : ℝ) u)⁻¹) (Ioc 0 1) := by
    have h := hlaw_q.integrable_comp hint_gamma
    rwa [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one,
      one_smul] at h
  have hlaw_i := hasLaw_shiftedGridPoint ⟨aemeasurable_id, Measure.map_id⟩ hn hi
  refine hlaw_i.integrable_comp (f := fun u ↦ (TauCeti.inverseRegularizedGamma (m : ℝ) u)⁻¹) ?_
  rw [TauCeti.Probability.uniformMeasure_eq_smul]
  have hsub_pos : 0 < ((i + 1 : ℕ) : ℝ) / (n : ℝ) - (i : ℝ) / (n : ℝ) := by
    rw [div_sub_div_same]
    refine div_pos ?_ hn_pos
    push_cast
    linarith
  have hne_top :
      (ENNReal.ofReal (((i + 1 : ℕ) : ℝ) / (n : ℝ) - (i : ℝ) / (n : ℝ)))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hsub_pos).ne'
  refine Integrable.smul_measure ?_ hne_top
  refine hg_int.mono_set (Ioc_subset_Ioc (div_nonneg (Nat.cast_nonneg i) hn_pos.le) ?_)
  rw [div_le_one hn_pos]
  exact_mod_cast hi

private lemma integral_shiftedGridPoint_zero_gt {m : ℕ} (hm : 2 ≤ m) :
    ((2 : ℝ) - 1) / ((m : ℝ) - 1) <
      ∫ u, ((2 : ℝ) - 1) /
        TauCeti.inverseRegularizedGamma (m : ℝ) (shiftedGridPoint 2 0 u)
        ∂(TauCeti.Probability.uniformMeasure 0 1) := by
  set μ₀ := TauCeti.Probability.uniformMeasure 0 1
  have : IsProbabilityMeasure μ₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hμ₀_eq : μ₀ = volume.restrict (Ioc (0 : ℝ) 1) := by
    dsimp only [μ₀]
    rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one,
      one_smul]
  have hae_Ioo : ∀ᵐ u ∂μ₀, u ∈ Ioo (0 : ℝ) 1 := by
    have h1 : ∀ᵐ u ∂μ₀, u ∈ Ioc (0 : ℝ) 1 := TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    have h2 : ∀ᵐ u ∂μ₀, u ≠ (1 : ℝ) := by
      rw [ae_iff]
      simp only [ne_eq, Decidable.not_not]
      rw [TauCeti.Probability.uniformMeasure_apply]
      simp
    filter_upwards [h1, h2] with u hu1 hu2
    exact ⟨hu1.1, lt_of_le_of_ne hu1.2 hu2⟩
  let g : ℝ → ℝ := fun u ↦ (TauCeti.inverseRegularizedGamma (m : ℝ) u)⁻¹
  have hg0_int : Integrable (fun u ↦ g (shiftedGridPoint 2 0 u)) μ₀ :=
    integrable_inv_inverseRegularizedGamma_shiftedGridPoint hm (n := 2) (i := 0) (by norm_num)
      (by norm_num)
  have hg1_int : Integrable (fun u ↦ g (shiftedGridPoint 2 1 u)) μ₀ :=
    integrable_inv_inverseRegularizedGamma_shiftedGridPoint hm (n := 2) (i := 1) (by norm_num)
      (by norm_num)
  have hcond := integral_shiftedGridUnbiasedEstimator_given_M (k := 2) (n := 2) (M := (m : ℝ))
    (by norm_num) hm2
  have hsplit_eq : (1 / (2 : ℝ)) *
      (∫ u, g (shiftedGridPoint 2 0 u) ∂μ₀ + ∫ u, g (shiftedGridPoint 2 1 u) ∂μ₀) =
      ((2 : ℝ) - 1) / ((m : ℝ) - 1) := by
    have heq_f : (fun u ↦ shiftedGridUnbiasedEstimator 2 2 (m : ℝ) u) =
        fun u ↦ (1 / (2 : ℝ)) * (g (shiftedGridPoint 2 0 u) + g (shiftedGridPoint 2 1 u)) := by
      ext u
      simp only [shiftedGridUnbiasedEstimator_def, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, g]
      ring
    rw [heq_f, MeasureTheory.integral_const_mul, MeasureTheory.integral_add hg0_int hg1_int]
      at hcond
    exact hcond
  have hgt_ae : ∀ᵐ u ∂μ₀, g (shiftedGridPoint 2 1 u) < g (shiftedGridPoint 2 0 u) := by
    filter_upwards [hae_Ioo] with u hu
    rw [shiftedGridPoint_eq_div (by norm_num) (by norm_num : 0 < 2) hu.1.le hu.2,
      shiftedGridPoint_eq_div (by norm_num) (by norm_num : 1 < 2) hu.1.le hu.2]
    have hm0 : ((0 : ℕ) + u) / (2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hm1 : ((1 : ℕ) + u) / (2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hlt : ((0 : ℕ) + u) / (2 : ℝ) < ((1 : ℕ) + u) / (2 : ℝ) := by
      simp only [Nat.cast_zero, zero_add, Nat.cast_one]
      linarith
    exact inv_strictAnti₀ (TauCeti.inverseRegularizedGamma_pos hm_pos hm0)
      (TauCeti.strictMonoOn_inverseRegularizedGamma hm_pos hm0 hm1 hlt)
  have hint_lt : ∫ u, g (shiftedGridPoint 2 1 u) ∂μ₀ < ∫ u, g (shiftedGridPoint 2 0 u) ∂μ₀ := by
    have hg0_int' : IntegrableOn (fun u ↦ g (shiftedGridPoint 2 0 u)) (Ioc 0 1) := by
      rwa [IntegrableOn, ← hμ₀_eq]
    have hg1_int' : IntegrableOn (fun u ↦ g (shiftedGridPoint 2 1 u)) (Ioc 0 1) := by
      rwa [IntegrableOn, ← hμ₀_eq]
    have hgt_ae' : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        g (shiftedGridPoint 2 1 u) < g (shiftedGridPoint 2 0 u) :=
      hμ₀_eq ▸ hgt_ae
    rw [hμ₀_eq, ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hset_ne : (volume.restrict (Ioc (0 : ℝ) 1))
        {u : ℝ | g (shiftedGridPoint 2 1 u) < g (shiftedGridPoint 2 0 u)} ≠ 0 := by
      intro hzero
      have hnull_compl : (volume.restrict (Ioc (0 : ℝ) 1))
          {u : ℝ | g (shiftedGridPoint 2 1 u) < g (shiftedGridPoint 2 0 u)}ᶜ = 0 := by
        rw [ae_iff] at hgt_ae'
        exact hgt_ae'
      have huniv_le := measure_union_le
        (μ := volume.restrict (Ioc (0 : ℝ) 1))
        {u : ℝ | g (shiftedGridPoint 2 1 u) < g (shiftedGridPoint 2 0 u)}
        {u : ℝ | g (shiftedGridPoint 2 1 u) < g (shiftedGridPoint 2 0 u)}ᶜ
      rw [Set.union_compl_self, ← hμ₀_eq, measure_univ, hμ₀_eq, hzero, hnull_compl, add_zero]
        at huniv_le
      exact not_le_of_gt zero_lt_one huniv_le
    exact intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
      zero_le_one ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hg1_int')
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hg0_int')
      (hgt_ae'.mono fun u hu ↦ hu.le) hset_ne
  have heq_target : (∫ u, ((2 : ℝ) - 1) /
      TauCeti.inverseRegularizedGamma (m : ℝ) (shiftedGridPoint 2 0 u) ∂μ₀) =
      ∫ u, g (shiftedGridPoint 2 0 u) ∂μ₀ := by
    congr 1 with u
    norm_num [g]
  rw [heq_target]
  linarith

/-- **Counterexample to individual coordinate unbiasedness (`arXiv:2210.12861v1`, §3)**:
At `k = 2, M = 2, n = 2`, the conditional expectation `(k - 1) / (M - 1)` equals `1`, whereas
the first shifted-grid coordinate estimator `(2 - 1) / F⁻¹_{[G | 2]}(U₀)` has conditional
expectation strictly greater than `1` (because `u ↦ 1 / F⁻¹_{[G | 2]}(u)` is strictly
decreasing on `(0, 1)`). -/
theorem counterexample_shiftedGridPoint_individual_biased :
    let μ₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    (1 : ℝ) < ∫ u, ((2 : ℝ) - 1) /
      TauCeti.inverseRegularizedGamma 2 (shiftedGridPoint 2 0 u) ∂μ₀ := by
  intro μ₀
  have h := integral_shiftedGridPoint_zero_gt (m := 2) le_rfl
  norm_num at h ⊢
  exact h

/-- **Counterexample to unconditional individual coordinate unbiasedness (`arXiv:2210.12861v1`,
§3)**: Averaging the first shifted-grid coordinate estimator `(2 - 1) / F⁻¹_{[G | M]}(U₀)` (`n = 2`)
over `M ~ NegBin(2, p)` and `U ~ Unif([0, 1])` yields an unconditional expectation strictly greater
than `p` for every `0 < p ≤ 1`. -/
theorem counterexample_shiftedGridPoint_unconditional_biased {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) :
    let μ₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    p < ∑' m : ℕ, (shiftedNegBinMeasure 2 p).real {m} *
      ∫ u, ((2 : ℝ) - 1) /
        TauCeti.inverseRegularizedGamma (m : ℝ) (shiftedGridPoint 2 0 u) ∂μ₀ := by
  intro μ₀
  set a : ℕ → ℝ := fun m ↦ (shiftedNegBinMeasure 2 p).real {m} *
    ∫ u, ((2 : ℝ) - 1) /
      TauCeti.inverseRegularizedGamma (m : ℝ) (shiftedGridPoint 2 0 u) ∂μ₀
  set b : ℕ → ℝ := fun m ↦ (shiftedNegBinMeasure 2 p).real {m} *
    ∫ u, shiftedGridUnbiasedEstimator 2 2 (m : ℝ) u ∂μ₀
  have hlt_m {m : ℕ} (hm : 2 ≤ m) :
      ∫ u, shiftedGridUnbiasedEstimator 2 2 (m : ℝ) u ∂μ₀ <
        ∫ u, ((2 : ℝ) - 1) /
          TauCeti.inverseRegularizedGamma (m : ℝ) (shiftedGridPoint 2 0 u) ∂μ₀ := by
    rw [integral_shiftedGridUnbiasedEstimator_given_M (by norm_num) (by exact_mod_cast hm)]
    exact integral_shiftedGridPoint_zero_gt hm
  have hle_2m {m : ℕ} (hm : 2 ≤ m) :
      ∫ u, ((2 : ℝ) - 1) /
        TauCeti.inverseRegularizedGamma (m : ℝ) (shiftedGridPoint 2 0 u) ∂μ₀ ≤
        2 * ∫ u, shiftedGridUnbiasedEstimator 2 2 (m : ℝ) u ∂μ₀ := by
    have hg0 := integrable_inv_inverseRegularizedGamma_shiftedGridPoint hm (n := 2) (i := 0)
      (by norm_num) (by norm_num)
    have hg1 := integrable_inv_inverseRegularizedGamma_shiftedGridPoint hm (n := 2) (i := 1)
      (by norm_num) (by norm_num)
    have hint1 : Integrable (fun u ↦ ((2 : ℝ) - 1) /
        TauCeti.inverseRegularizedGamma (m : ℝ) (shiftedGridPoint 2 0 u)) μ₀ := by
      simpa [div_eq_mul_inv] using hg0.const_mul ((2 : ℝ) - 1)
    have hint2 : Integrable (fun u ↦ 2 * shiftedGridUnbiasedEstimator 2 2 (m : ℝ) u) μ₀ := by
      have heq : (fun u ↦ 2 * shiftedGridUnbiasedEstimator 2 2 (m : ℝ) u) =
          fun u ↦ (TauCeti.inverseRegularizedGamma (m : ℝ) (shiftedGridPoint 2 0 u))⁻¹ +
            (TauCeti.inverseRegularizedGamma (m : ℝ) (shiftedGridPoint 2 1 u))⁻¹ := by
        ext u
        simp only [shiftedGridUnbiasedEstimator_def, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add]
        ring
      rw [heq]
      exact hg0.add hg1
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono hint1 hint2 fun u ↦ ?_
    have hnonneg : 0 ≤ (TauCeti.inverseRegularizedGamma (m : ℝ) (shiftedGridPoint 2 1 u))⁻¹ :=
      inv_nonneg.mpr (TauCeti.inverseRegularizedGamma_nonneg _ _)
    simp only [shiftedGridUnbiasedEstimator_def, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, div_eq_mul_inv]
    linarith
  have hnonneg_a : ∀ m : ℕ, 0 ≤ a m := by
    intro m
    refine mul_nonneg MeasureTheory.measureReal_nonneg (integral_nonneg fun u ↦ ?_)
    exact div_nonneg (by norm_num) (TauCeti.inverseRegularizedGamma_nonneg _ _)
  have hle_ab : ∀ m : ℕ, b m ≤ a m := by
    intro m
    rcases lt_or_ge m 2 with hm | hm
    · simp [a, b, shiftedNegBinMeasure_real_singleton_of_lt hm p]
    · exact mul_le_mul_of_nonneg_left (hlt_m hm).le MeasureTheory.measureReal_nonneg
  have hle_a2b : ∀ m : ℕ, a m ≤ 2 * b m := by
    intro m
    rcases lt_or_ge m 2 with hm | hm
    · simp [a, b, shiftedNegBinMeasure_real_singleton_of_lt hm p]
    · dsimp only [a, b]
      have h := mul_le_mul_of_nonneg_left (hle_2m hm)
        (MeasureTheory.measureReal_nonneg (μ := shiftedNegBinMeasure 2 p) (s := {m}))
      linarith
  have hb_summ : Summable b := by
    refine (summable_nat_add_iff 2).mp ?_
    have heq : (fun r : ℕ ↦ b (r + 2)) = fun r : ℕ ↦ p ^ 2 * (1 - p) ^ r := by
      ext r
      dsimp only [b]
      have hm2 : (2 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r + 2 by omega)
      rw [integral_shiftedGridUnbiasedEstimator_given_M (by norm_num) hm2,
        shiftedNegBinMeasure_real_singleton_add (k := 2) (n := r) hp hp1]
      have hch : (Nat.choose (r + 2 - 1) r : ℝ) = (r : ℝ) + 1 := by
        have hnat : Nat.choose (r + 1) r = r + 1 := Nat.choose_succ_self_right r
        have hsub : r + 2 - 1 = r + 1 := by omega
        rw [hsub]
        exact_mod_cast hnat
      have hden : ((r + 2 : ℕ) : ℝ) - 1 = (r : ℝ) + 1 := by
        push_cast
        ring
      have hne : (r : ℝ) + 1 ≠ 0 := by positivity
      rw [hch, hden]
      field_simp [hne]
      ring
    rw [heq]
    exact (summable_geometric_of_lt_one (sub_nonneg.mpr hp1) (sub_lt_self 1 hp)).mul_left (p ^ 2)
  have ha_summ : Summable a := Summable.of_nonneg_of_le hnonneg_a hle_a2b (hb_summ.mul_left 2)
  have hstrict2 : b 2 < a 2 := by
    dsimp only [a, b]
    have hm2 := shiftedNegBinMeasure_real_singleton_add (k := 2) (n := 0) hp hp1
    norm_num at hm2
    rw [hm2]
    exact mul_lt_mul_of_pos_left (hlt_m le_rfl) (pow_pos hp 2)
  have hb_sum : ∑' m : ℕ, b m = p :=
    unbiased_shiftedGridUnbiasedEstimator (k := 2) (n := 2) le_rfl (by norm_num) hp hp1
  rw [← hb_sum]
  exact hb_summ.tsum_lt_tsum hle_ab hstrict2 ha_summ

end Papers.arxiv_2210_12861

end
