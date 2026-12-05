module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Krinsman, "Statistics of
   High-Throughput Characterization of Microbial Interactions", arXiv:2210.09080 (v1),
   https://arxiv.org/abs/2210.09080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2210_09080.Defs
public import Papers.arxiv_2210_09080.LogRatioIdentifiability
public import Papers.arxiv_2210_09080.NetworkDissimilarities

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Papers.arxiv_2210_09080.MarkovProjections

/-!
# Closed-Form `hPoMu` Expectations, Arithmetic Log-Ratio ATEs, and Multi-Batch Aggregation

This module completes Chapter 7 (`log_ratios/{hPoMu,arithmetic,heuristic,multi_batch}.tex`) of
`arXiv:2210.09080v1` under standard Lean axioms: closed-form conditional distributions and series
expectations (`modifiedEin`) under `hPoMu`, arithmetic log-ratio ATEs with two-way Jensen
non-comparability and conditional-uncorrelatedness identifiability / consistency, heuristic
log-ratio identities, and multi-batch convex aggregation with entrywise `L_1` normalization,
dividing-out-time cancellation, and missing-data entrywise averaging (`fig:entrywise_average`).

## Main declarations

* `Papers.«arxiv-2210.09080».modifiedEin`, `Papers.«arxiv-2210.09080».hPoMu_cond_prob_eq`,
  `Papers.«arxiv-2210.09080».hPoMu_cond_expectation_eq`,
  `Papers.«arxiv-2210.09080».hPoMu_cond_expectation_id`,
  `Papers.«arxiv-2210.09080».hPoMu_cond_expectation_inv`: closed-form `hPoMu` laws and moments.
* `Papers.«arxiv-2210.09080».fullArithATE`, `Papers.«arxiv-2210.09080».obsArithATE`,
  `Papers.«arxiv-2210.09080».sampleArithATE`,
  `Papers.«arxiv-2210.09080».exists_obsGeomATE_lt_and_gt_obsArithATE`,
  `Papers.«arxiv-2210.09080».fullArithATE_eq_obsArithATE`,
  `Papers.«arxiv-2210.09080».tendstoInMeasure_sampleArithATE`: arithmetic ATEs, Jensen
  non-comparability, identifiability, and consistency.
* `Papers.«arxiv-2210.09080».heuristicLogRatio`, `Papers.«arxiv-2210.09080».multiBatchAggregate`,
  `Papers.«arxiv-2210.09080».l1NormalizedLink`,
  `Papers.«arxiv-2210.09080».expGrowth_normalized_batch_avg`,
  `Papers.«arxiv-2210.09080».expGrowth_perturbation_batch_avg`,
  `Papers.«arxiv-2210.09080».zeroImputeBatch`,
  `Papers.«arxiv-2210.09080».entrywiseObservedBatchAvg`,
  `Papers.«arxiv-2210.09080».entrywiseObservedBatchAvg_singleton_and_deflation`: heuristic
  log-ratios and multi-batch aggregation.

## Source correspondence

* `log_ratios/hPoMu.tex:7–66`, `log_ratios/arithmetic.tex:53–257`,
  `log_ratios/heuristic.tex:6–23`, `log_ratios/multi_batch.tex:34–111` (`fig:entrywise_average`).
-/

public section

namespace Papers.arxiv_2210_09080

open Convexity Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

noncomputable section

/-! ### 1. Conditional Distributions and Expectations for `hPoMu` (`modifiedEin`) -/

section HPoMuCalculations

/-- Modified exponential integral series `Ein(x) = ∑_{n ≥ 1} x^n / (n · n!)`
(`log_ratios/hPoMu.tex:63`, `eq:26`). -/
def modifiedEin (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))
theorem modifiedEin_def (x : ℝ) :
    modifiedEin x = ∑' n : ℕ, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) :=
  (rfl)

/-- Absolute convergence of the `modifiedEin` series for every `x : ℝ` (`hPoMu.tex:63–66`). -/
theorem summable_modifiedEin_term (x : ℝ) :
    Summable (fun n : ℕ ↦ x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) := by
  refine Summable.of_norm_bounded
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial |x|)) fun n ↦ ?_
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
  have hfac : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
  have hden : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) :=
    mul_pos (by linarith) hfac
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hden]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg x) _) hfac
    (le_mul_of_one_le_left hfac.le h1)

@[simp]
theorem modifiedEin_zero : modifiedEin 0 = 0 := by simp [modifiedEin]

variable {ι : Type*} [Fintype ι]

private lemma hPoMuMeasure_strainSupport_ne_zero {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι}
    (hlam : 0 < lam) {Ω : Finset ι} (hf : ∀ i ∈ Ω, 0 < f.weights i) :
    hPoMuMeasure lam f {k | strainSupport k = Ω} ≠ 0 := by
  classical
  let k₀ : ι → ℕ := fun i ↦ if i ∈ Ω then 1 else 0
  have hk₀_mem : k₀ ∈ {k : ι → ℕ | strainSupport k = Ω} := by
    ext i; by_cases hi : i ∈ Ω <;> simp [k₀, hi]
  have hpos : 0 < (hPoMuMeasure lam f).real {k₀} := by
    rw [hPoMuMeasure_real_singleton_prod]
    refine Finset.prod_pos fun i _ ↦ ?_
    by_cases hi : i ∈ Ω
    · have hfi : 0 < (lam * f.weights i : ℝ≥0) := mul_pos hlam (hf i hi)
      simp only [k₀, hi, ↓reduceIte, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      exact mul_pos (Real.exp_pos _) (NNReal.coe_pos.mpr hfi)
    · simp [k₀, hi, Real.exp_pos]
  have hk₀_ne : hPoMuMeasure lam f {k₀} ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hpos
  exact fun h0 ↦ hk₀_ne (measure_mono_null (Set.singleton_subset_iff.mpr hk₀_mem) h0)

/-- Closed-form zero-truncated Poisson conditional distribution of `k s` (`n ≥ 1`) under
`hPoMuMeasure lam f` given `strainSupport k = Ω₁`, and equality with `Ω₂`
(`hPoMu.tex:7–18`, `cor:probability`, `eq:prob_corollary`). -/
theorem hPoMu_cond_prob_eq [DecidableEq ι] {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι} (hlam : 0 < lam)
    {Ω₁ Ω₂ : Finset ι} (hf : ∀ i ∈ Ω₁ ∪ Ω₂, 0 < f.weights i)
    {s : ι} (hs : s ∈ Ω₁ ∩ Ω₂) {n : ℕ} (hn : 1 ≤ n) :
    ((hPoMuMeasure lam f)[|{k | strainSupport k = Ω₁}]).real {k | k s = n} =
      (((f.weights s : ℝ) * (lam : ℝ)) ^ n / (n.factorial : ℝ)) /
        (Real.exp ((f.weights s : ℝ) * (lam : ℝ)) - 1) ∧
    ((hPoMuMeasure lam f)[|{k | strainSupport k = Ω₁}]).real {k | k s = n} =
      ((hPoMuMeasure lam f)[|{k | strainSupport k = Ω₂}]).real {k | k s = n} := by
  have hs₁ : s ∈ Ω₁ := (Finset.mem_inter.mp hs).1
  have hs₂ : s ∈ Ω₂ := (Finset.mem_inter.mp hs).2
  have hΩ₁ := hPoMuMeasure_strainSupport_ne_zero hlam fun i hi ↦ hf i (Finset.mem_union_left _ hi)
  have hΩ₂ := hPoMuMeasure_strainSupport_ne_zero hlam fun i hi ↦ hf i (Finset.mem_union_right _ hi)
  have hfs_pos : 0 < f.weights s := hf s (Finset.mem_union_left _ hs₁)
  set r : ℝ≥0 := lam * f.weights s
  have hr_eq : (r : ℝ) = (f.weights s : ℝ) * (lam : ℝ) := by simp [r, NNReal.coe_mul, mul_comm]
  have hm_eval : (hPoMuMeasure lam f).map (fun k ↦ k s) = poissonMeasure r := by
    rw [hPoMuMeasure_eq_hPoMuIndepMeasure, hPoMuIndepMeasure_def]
    exact (measurePreserving_eval (fun i ↦ poissonMeasure (lam * f.weights i)) s).map_eq
  have hp_n : (hPoMuMeasure lam f).real {k | k s = n} =
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ) := by
    rw [show {k : ι → ℕ | k s = n} = (fun k : ι → ℕ ↦ k s) ⁻¹' {n} from rfl,
      ← map_measureReal_apply (measurable_pi_apply s) (.of_discrete), hm_eval,
      poissonMeasure_real_singleton]
  have hp_pos : (hPoMuMeasure lam f).real {k | 1 ≤ k s} = 1 - Real.exp (-(r : ℝ)) := by
    rw [show {k : ι → ℕ | 1 ≤ k s} = (fun k : ι → ℕ ↦ k s) ⁻¹' {0}ᶜ by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
          Set.mem_singleton_iff]; omega,
      ← map_measureReal_apply (measurable_pi_apply s) (.of_discrete), hm_eval,
      probReal_compl_eq_one_sub (.of_discrete), poissonMeasure_real_singleton]; simp
  have hcalc : (hPoMuMeasure lam f).real {k | k s = n} /
      (hPoMuMeasure lam f).real {k | 1 ≤ k s} =
      (((f.weights s : ℝ) * (lam : ℝ)) ^ n / (n.factorial : ℝ)) /
        (Real.exp ((f.weights s : ℝ) * (lam : ℝ)) - 1) := by
    rw [hp_n, hp_pos, hr_eq]
    set x : ℝ := (f.weights s : ℝ) * (lam : ℝ)
    have hx_pos : 0 < x := by positivity
    have hden1 : 1 - Real.exp (-x) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith)).ne'
    have hden2 : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hx_pos).ne'
    have hexp_mul : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [div_eq_div_iff hden1 hden2]
    calc (Real.exp (-x) * x ^ n / (n.factorial : ℝ)) * (Real.exp x - 1)
        = (x ^ n / (n.factorial : ℝ)) * (Real.exp x * Real.exp (-x) - Real.exp (-x)) := by ring
      _ = (x ^ n / (n.factorial : ℝ)) * (1 - Real.exp (-x)) := by rw [hexp_mul]
  have h₁ := (cond_strainSupport_eq_div_posProb (hPoMuMeasure_iIndepFun lam f) hs₁ hΩ₁ hn).trans
    hcalc
  have h₂ := (cond_strainSupport_eq_div_posProb (hPoMuMeasure_iIndepFun lam f) hs₂ hΩ₂ hn).trans
    hcalc
  exact ⟨h₁, h₁.trans h₂.symm⟩

/-- Power-series formula for `𝔼[φ(k s) | strainSupport k = Ω₁]` under `hPoMuMeasure lam f` and
equality with `Ω₂` (`hPoMu.tex:29–40`, `cor:expectation`, `eq:expectation_corollary`). -/
theorem hPoMu_cond_expectation_eq [DecidableEq ι] {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι}
    (hlam : 0 < lam) {Ω₁ Ω₂ : Finset ι} (hf : ∀ i ∈ Ω₁ ∪ Ω₂, 0 < f.weights i)
    {s : ι} (hs : s ∈ Ω₁ ∩ Ω₂) {φ : ℕ → ℝ}
    (hsum : Summable (fun n : ℕ ↦ φ (n + 1) *
      (((f.weights s : ℝ) * (lam : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ)))) :
    ∫ k, φ (k s) ∂((hPoMuMeasure lam f)[|{k | strainSupport k = Ω₁}]) =
      (∑' n : ℕ, φ (n + 1) *
        (((f.weights s : ℝ) * (lam : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ))) /
        (Real.exp ((f.weights s : ℝ) * (lam : ℝ)) - 1) ∧
    ∫ k, φ (k s) ∂((hPoMuMeasure lam f)[|{k | strainSupport k = Ω₁}]) =
      ∫ k, φ (k s) ∂((hPoMuMeasure lam f)[|{k | strainSupport k = Ω₂}]) := by
  have hs₁ : s ∈ Ω₁ := (Finset.mem_inter.mp hs).1
  have hs₂ : s ∈ Ω₂ := (Finset.mem_inter.mp hs).2
  have hΩ₁ := hPoMuMeasure_strainSupport_ne_zero hlam fun i hi ↦ hf i (Finset.mem_union_left _ hi)
  have hΩ₂ := hPoMuMeasure_strainSupport_ne_zero hlam fun i hi ↦ hf i (Finset.mem_union_right _ hi)
  have hs_only := hPoMuMeasure_strainSupport_ne_zero (Ω := {s}) hlam fun i hi ↦ by
    rw [Finset.mem_singleton.mp hi]; exact hf s (Finset.mem_union_left _ hs₁)
  refine ⟨?_, (integral_comp_eval_cond_strainSupport_eq (hPoMuMeasure_iIndepFun lam f) hs₁ hΩ₁
    hs_only φ).trans (integral_comp_eval_cond_strainSupport_eq (hPoMuMeasure_iIndepFun lam f)
      hs₂ hΩ₂ hs_only φ).symm⟩
  let ν : Measure ℕ := ((hPoMuMeasure lam f)[|{k | strainSupport k = Ω₁}]).map (fun k ↦ k s)
  have hprob_P : IsProbabilityMeasure (hPoMuMeasure lam f) :=
    (hPoMuMeasure_iIndepFun lam f).isProbabilityMeasure
  have hprob_cond : IsProbabilityMeasure ((hPoMuMeasure lam f)[|{k | strainSupport k = Ω₁}]) :=
    cond_isProbabilityMeasure hΩ₁
  have hprob_ν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply s).aemeasurable).mpr hprob_cond
  have hν0 : (ν {0}).toReal = 0 := by
    rw [← measureReal_def, map_measureReal_apply (measurable_pi_apply s) (.of_discrete),
      measureReal_def, ProbabilityTheory.cond_apply (.of_discrete)]
    have h0 : {k : ι → ℕ | strainSupport k = Ω₁} ∩ ((fun k : ι → ℕ ↦ k s) ⁻¹' {0}) = ∅ := by
      ext k; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hk; exact (mem_strainSupport.mp (hk ▸ hs₁)).ne'
    simp [h0]
  set x : ℝ := (f.weights s : ℝ) * (lam : ℝ)
  have hν_succ (n : ℕ) : (ν {n + 1}).toReal =
      (x ^ (n + 1) / ((n + 1).factorial : ℝ)) / (Real.exp x - 1) := by
    rw [← measureReal_def, map_measureReal_apply (measurable_pi_apply s) (.of_discrete)]
    exact (hPoMu_cond_prob_eq (Ω₂ := Ω₁) hlam
      (fun i hi ↦ hf i (Finset.mem_union_left _ (by simpa using hi)))
      (by simpa using hs₁) (Nat.succ_pos n)).1
  have hsum_ν : Summable (fun n : ℕ ↦ (ν {n}).toReal * ‖φ n‖) := by
    rw [← summable_nat_add_iff 1]
    refine ((hsum.div_const (Real.exp x - 1)).norm).congr fun n ↦ ?_
    have hfs_pos : 0 < f.weights s := hf s (Finset.mem_union_left _ hs₁)
    have hnn : 0 ≤ (x ^ (n + 1) / ((n + 1).factorial : ℝ)) / (Real.exp x - 1) :=
      div_nonneg (by positivity) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).le
    rw [hν_succ, Real.norm_eq_abs, Real.norm_eq_abs,
      show φ (n + 1) * (x ^ (n + 1) / ((n + 1).factorial : ℝ)) / (Real.exp x - 1) =
        φ (n + 1) * ((x ^ (n + 1) / ((n + 1).factorial : ℝ)) / (Real.exp x - 1)) by ring,
      abs_mul, abs_of_nonneg hnn, mul_comm]
  have hhas := hasSum_integral_sum_dirac (f := φ) (x := fun n ↦ n) (c := fun n ↦ ν {n})
    (fun n ↦ measure_ne_top ν {n}) hsum_ν
  rw [← integral_map (measurable_pi_apply s).aemeasurable
      (measurable_of_countable φ).aestronglyMeasurable]
  change ∫ y, φ y ∂ν = _
  rw [← Measure.sum_smul_dirac ν, hhas.tsum_eq.symm, hhas.summable.tsum_eq_zero_add]
  simp only [hν0, smul_eq_mul, zero_mul, zero_add, hν_succ]
  rw [show (fun n : ℕ ↦
      ((x ^ (n + 1) / ((n + 1).factorial : ℝ)) / (Real.exp x - 1)) * φ (n + 1)) =
      fun n : ℕ ↦ (φ (n + 1) * (x ^ (n + 1) / ((n + 1).factorial : ℝ))) / (Real.exp x - 1) by
        ext n; ring, tsum_div_const]

/-- First moment `𝔼[k s | strainSupport k = Ω] = (f_s λ) exp(f_s λ) / (exp(f_s λ) - 1)` under
`hPoMuMeasure lam f` (`hPoMu.tex:53`, `eq:34`). -/
theorem hPoMu_cond_expectation_id {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι} (hlam : 0 < lam)
    {Ω : Finset ι} (hf : ∀ i ∈ Ω, 0 < f.weights i) {s : ι} (hs : s ∈ Ω) :
    ∫ k, (k s : ℝ) ∂((hPoMuMeasure lam f)[|{k | strainSupport k = Ω}]) =
      ((f.weights s : ℝ) * (lam : ℝ)) * Real.exp ((f.weights s : ℝ) * (lam : ℝ)) /
        (Real.exp ((f.weights s : ℝ) * (lam : ℝ)) - 1) := by
  classical
  set x : ℝ := (f.weights s : ℝ) * (lam : ℝ)
  have hterm : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (x ^ (n + 1) / ((n + 1).factorial : ℝ))) =
      fun n : ℕ ↦ x * (x ^ n / (n.factorial : ℝ)) := by
    ext n; have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']; field_simp [hn1]
  have hsum : Summable (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) * (x ^ (n + 1) / ((n + 1).factorial : ℝ))) :=
    hterm ▸ (Real.summable_pow_div_factorial x).mul_left x
  refine (hPoMu_cond_expectation_eq (Ω₂ := Ω) (φ := fun n : ℕ ↦ (n : ℝ)) hlam
    (fun i hi ↦ hf i (by simpa using hi)) (by simpa using hs) hsum).1.trans ?_
  rw [hterm, tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Inverse-count expectation `𝔼[1 / k s | strainSupport k = Ω]` in terms of `modifiedEin`
under `hPoMuMeasure lam f` (`hPoMu.tex:58`, `eq:37`). -/
theorem hPoMu_cond_expectation_inv {lam : ℝ≥0} {f : StdSimplex ℝ≥0 ι} (hlam : 0 < lam)
    {Ω : Finset ι} (hf : ∀ i ∈ Ω, 0 < f.weights i) {s : ι} (hs : s ∈ Ω) :
    ∫ k, (1 / (k s : ℝ)) ∂((hPoMuMeasure lam f)[|{k | strainSupport k = Ω}]) =
      modifiedEin ((f.weights s : ℝ) * (lam : ℝ)) /
        (Real.exp ((f.weights s : ℝ) * (lam : ℝ)) - 1) := by
  classical
  set x : ℝ := (f.weights s : ℝ) * (lam : ℝ)
  have hterm : (fun n : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ)) * (x ^ (n + 1) / ((n + 1).factorial : ℝ))) =
      fun n : ℕ ↦ x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) := by ext n; ring
  have hsum : Summable (fun n : ℕ ↦
      (1 / ((n + 1 : ℕ) : ℝ)) * (x ^ (n + 1) / ((n + 1).factorial : ℝ))) :=
    hterm ▸ summable_modifiedEin_term x
  refine (hPoMu_cond_expectation_eq (Ω₂ := Ω) (φ := fun n : ℕ ↦ 1 / (n : ℝ)) hlam
    (fun i hi ↦ hf i (by simpa using hi)) (by simpa using hs) hsum).1.trans ?_
  rw [hterm, ← modifiedEin_def]

end HPoMuCalculations

/-! ### 2. Arithmetic ATEs, Jensen Non-Comparability, and Conditional Uncorrelatedness -/

section ArithmeticATEs

variable {ι : Type*} [Fintype ι]

/-- Full-data arithmetic log-ratio estimand (`arithmetic.tex:163`, `eq:lrestimand_arith`). -/
def fullArithATE (s₂ : ι) (OT OC : Set (Finset ι)) (PF : Measure ((ι → ℕ) × (ι → ℝ))) : ℝ :=
  Real.log (∫ ω, ω.2 s₂ / (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OT}])) -
    Real.log (∫ ω, ω.2 s₂ / (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OC}]))
theorem fullArithATE_def (s₂ : ι) (OT OC : Set (Finset ι)) (PF : Measure ((ι → ℕ) × (ι → ℝ))) :
    fullArithATE s₂ OT OC PF =
      Real.log (∫ ω, ω.2 s₂ / (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OT}])) -
        Real.log (∫ ω, ω.2 s₂ / (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OC}])) := (rfl)

/-- Observed-data arithmetic log-ratio estimand (`eq:arith_simplification_result`). -/
def obsArithATE (s₂ : ι) (OT OC : Set (Finset ι)) (PO : Measure (ι → ℝ)) : ℝ :=
  Real.log (∫ y, y s₂ ∂(PO[|{y | realSupport y ∈ OT}])) -
    Real.log (∫ y, y s₂ ∂(PO[|{y | realSupport y ∈ OC}]))
theorem obsArithATE_def (s₂ : ι) (OT OC : Set (Finset ι)) (PO : Measure (ι → ℝ)) :
    obsArithATE s₂ OT OC PO =
      Real.log (∫ y, y s₂ ∂(PO[|{y | realSupport y ∈ OT}])) -
        Real.log (∫ y, y s₂ ∂(PO[|{y | realSupport y ∈ OC}])) := (rfl)

/-- Observed-data plugin estimator for the arithmetic ATE (`eq:lrestimator_arith`). -/
def sampleArithATE {δ : Type*} (s₂ : ι) (OT OC : Set (Finset ι)) (S : Finset δ)
    (y : δ → ι → ℝ) : ℝ :=
  have := Classical.propDecidable
  Real.log (condSampleMean (fun d ↦ y d s₂) (S.filter fun d ↦ realSupport (y d) ∈ OT)) -
    Real.log (condSampleMean (fun d ↦ y d s₂) (S.filter fun d ↦ realSupport (y d) ∈ OC))

theorem sampleArithATE_def {δ : Type*} (s₂ : ι) (OT OC : Set (Finset ι))
    [DecidablePred (· ∈ OT)] [DecidablePred (· ∈ OC)] (S : Finset δ) (y : δ → ι → ℝ) :
    sampleArithATE s₂ OT OC S y =
      Real.log (condSampleMean (fun d ↦ y d s₂) (S.filter fun d ↦ realSupport (y d) ∈ OT)) -
        Real.log (condSampleMean (fun d ↦ y d s₂)
          (S.filter fun d ↦ realSupport (y d) ∈ OC)) := by
  dsimp only [sampleArithATE]
  refine congrArg₂ (· - ·) (congrArg Real.log (congrArg _ ?_))
    (congrArg Real.log (congrArg _ ?_)) <;>
    exact Finset.filter_congr_decidable _ _ _

/-- Full-data picky/picky arithmetic ATE (`eq:lr_estimand_picky_defns_arith_picky_picky`). -/
def fullArithATEPickyPicky [DecidableEq ι] (s₁ s₂ : ι) (PF : Measure ((ι → ℕ) × (ι → ℝ))) : ℝ :=
  fullArithATE s₂ (pickyTreatmentSet s₁ s₂) (pickyControlSet s₂) PF
/-- Full-data picky/gluttonous arithmetic ATE. -/
def fullArithATEPickyGluttonous [DecidableEq ι] (s₁ s₂ : ι)
    (PF : Measure ((ι → ℕ) × (ι → ℝ))) : ℝ :=
  fullArithATE s₂ (pickyTreatmentSet s₁ s₂) (gluttonousControlSet s₁ s₂) PF
/-- Full-data gluttonous/picky arithmetic ATE. -/
def fullArithATEGluttonousPicky (s₁ s₂ : ι) (PF : Measure ((ι → ℕ) × (ι → ℝ))) : ℝ :=
  fullArithATE s₂ (gluttonousTreatmentSet s₁ s₂) (pickyControlSet s₂) PF
/-- Full-data gluttonous/gluttonous arithmetic ATE. -/
def fullArithATEGluttonousGluttonous (s₁ s₂ : ι) (PF : Measure ((ι → ℕ) × (ι → ℝ))) : ℝ :=
  fullArithATE s₂ (gluttonousTreatmentSet s₁ s₂) (gluttonousControlSet s₁ s₂) PF
/-- Observed picky/picky arithmetic ATE. -/
def obsArithATEPickyPicky [DecidableEq ι] (s₁ s₂ : ι) (PO : Measure (ι → ℝ)) : ℝ :=
  obsArithATE s₂ (pickyTreatmentSet s₁ s₂) (pickyControlSet s₂) PO
/-- Observed picky/gluttonous arithmetic ATE. -/
def obsArithATEPickyGluttonous [DecidableEq ι] (s₁ s₂ : ι) (PO : Measure (ι → ℝ)) : ℝ :=
  obsArithATE s₂ (pickyTreatmentSet s₁ s₂) (gluttonousControlSet s₁ s₂) PO
/-- Observed gluttonous/picky arithmetic ATE. -/
def obsArithATEGluttonousPicky (s₁ s₂ : ι) (PO : Measure (ι → ℝ)) : ℝ :=
  obsArithATE s₂ (gluttonousTreatmentSet s₁ s₂) (pickyControlSet s₂) PO
/-- Observed gluttonous/gluttonous arithmetic ATE. -/
def obsArithATEGluttonousGluttonous (s₁ s₂ : ι) (PO : Measure (ι → ℝ)) : ℝ :=
  obsArithATE s₂ (gluttonousTreatmentSet s₁ s₂) (gluttonousControlSet s₁ s₂) PO
/-- Sample picky/picky arithmetic ATE (`eq:lr_estimator_picky_defns_arith_picky_picky`). -/
def sampleArithATEPickyPicky [DecidableEq ι] {δ : Type*} (s₁ s₂ : ι) (S : Finset δ)
    (y : δ → ι → ℝ) : ℝ := sampleArithATE s₂ (pickyTreatmentSet s₁ s₂) (pickyControlSet s₂) S y
/-- Sample picky/gluttonous arithmetic ATE. -/
def sampleArithATEPickyGluttonous [DecidableEq ι] {δ : Type*} (s₁ s₂ : ι) (S : Finset δ)
    (y : δ → ι → ℝ) : ℝ :=
  sampleArithATE s₂ (pickyTreatmentSet s₁ s₂) (gluttonousControlSet s₁ s₂) S y
/-- Sample gluttonous/picky arithmetic ATE. -/
def sampleArithATEGluttonousPicky {δ : Type*} (s₁ s₂ : ι) (S : Finset δ) (y : δ → ι → ℝ) : ℝ :=
  sampleArithATE s₂ (gluttonousTreatmentSet s₁ s₂) (pickyControlSet s₂) S y
/-- Sample gluttonous/gluttonous arithmetic ATE. -/
def sampleArithATEGluttonousGluttonous {δ : Type*} (s₁ s₂ : ι) (S : Finset δ)
    (y : δ → ι → ℝ) : ℝ :=
  sampleArithATE s₂ (gluttonousTreatmentSet s₁ s₂) (gluttonousControlSet s₁ s₂) S y

private lemma cond_two_one_mix {α : Type*} [MeasurableSpace α] (u v w : α) :
    let μ := (2⁻¹ : ℝ≥0∞) • ((2⁻¹ : ℝ≥0∞) • Measure.dirac u + (2⁻¹ : ℝ≥0∞) • Measure.dirac v) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac w
    IsProbabilityMeasure μ ∧
    (∀ {E : Set α}, MeasurableSet E → u ∈ E → v ∈ E → w ∉ E →
      μ[|E] = (2⁻¹ : ℝ≥0∞) • Measure.dirac u + (2⁻¹ : ℝ≥0∞) • Measure.dirac v) ∧
    (∀ {E : Set α}, MeasurableSet E → u ∉ E → v ∉ E → w ∈ E → μ[|E] = Measure.dirac w) := by
  classical
  set μ : Measure α := (2⁻¹ : ℝ≥0∞) •
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac u + (2⁻¹ : ℝ≥0∞) • Measure.dirac v) +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac w
  have h2ne0 : (2⁻¹ : ℝ≥0∞) ≠ 0 := ENNReal.inv_ne_zero.mpr (by norm_num)
  have h2netop : (2⁻¹ : ℝ≥0∞) ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  refine ⟨⟨?_⟩, fun {E} hE hu hv hw ↦ ?_, fun {E} hE hu hv hw ↦ ?_⟩
  · simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [ENNReal.inv_two_add_inv_two, mul_one, ENNReal.inv_two_add_inv_two]
  · have hμE : μ E = 2⁻¹ := by
      simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ hE, Set.indicator_of_mem hu,
        Set.indicator_of_mem hv, Set.indicator_of_notMem hw, Pi.one_apply, smul_eq_mul, mul_one,
        mul_zero, add_zero]
      rw [ENNReal.inv_two_add_inv_two, mul_one]
    have hrest : μ.restrict E =
        (2⁻¹ : ℝ≥0∞) • ((2⁻¹ : ℝ≥0∞) • Measure.dirac u + (2⁻¹ : ℝ≥0∞) • Measure.dirac v) := by
      simp only [μ, Measure.restrict_add, Measure.restrict_smul, restrict_dirac' hE, hu, hv, hw,
        ↓reduceIte, smul_zero, add_zero]
    change (μ E)⁻¹ • μ.restrict E = _
    rw [hμE, hrest, smul_smul, ENNReal.inv_mul_cancel h2ne0 h2netop, one_smul]
  · have hμE : μ E = 2⁻¹ := by
      simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ hE, Set.indicator_of_notMem hu,
        Set.indicator_of_notMem hv, Set.indicator_of_mem hw, Pi.one_apply, smul_eq_mul, mul_one,
        mul_zero, add_zero, zero_add]
    have hrest : μ.restrict E = (2⁻¹ : ℝ≥0∞) • Measure.dirac w := by
      simp only [μ, Measure.restrict_add, Measure.restrict_smul, restrict_dirac' hE, hu, hv, hw,
        ↓reduceIte, smul_zero, add_zero, zero_add]
    change (μ E)⁻¹ • μ.restrict E = _
    rw [hμE, hrest, smul_smul, ENNReal.inv_mul_cancel h2ne0 h2netop, one_smul]

/-- Two-way Jensen non-comparability between geometric and arithmetic ATEs (`arithmetic.tex:53`). -/
theorem exists_obsGeomATE_lt_and_gt_obsArithATE :
    ∃ PO₁ PO₂ : Measure (Fin 2 → ℝ),
      IsProbabilityMeasure PO₁ ∧ IsProbabilityMeasure PO₂ ∧
      obsGeomATE (1 : Fin 2) (pickyTreatmentSet 0 1) (pickyControlSet 1) PO₁ <
        obsArithATE (1 : Fin 2) (pickyTreatmentSet 0 1) (pickyControlSet 1) PO₁ ∧
      obsArithATE (1 : Fin 2) (pickyTreatmentSet 0 1) (pickyControlSet 1) PO₂ <
        obsGeomATE (1 : Fin 2) (pickyTreatmentSet 0 1) (pickyControlSet 1) PO₂ := by
  let yT₁ : Fin 2 → ℝ := ![1, 1]
  let yT₂ : Fin 2 → ℝ := ![1, Real.exp 2]
  let yC₁ : Fin 2 → ℝ := ![0, 1]
  let yC₂ : Fin 2 → ℝ := ![0, Real.exp 2]
  obtain ⟨hp₁, h₁a, h₁b⟩ := cond_two_one_mix yT₁ yT₂ yC₁
  obtain ⟨hp₂, h₂a, h₂b⟩ := cond_two_one_mix yC₁ yC₂ yT₁
  have hsT₁ : realSupport yT₁ = {0, 1} := by ext s; fin_cases s <;> simp [yT₁]
  have hsT₂ : realSupport yT₂ = {0, 1} := by ext s; fin_cases s <;> simp [yT₂, Real.exp_pos]
  have hsC₁ : realSupport yC₁ = {1} := by ext s; fin_cases s <;> simp [yC₁]
  have hsC₂ : realSupport yC₂ = {1} := by ext s; fin_cases s <;> simp [yC₂, Real.exp_pos]
  have he_lt : Real.exp 1 < (1 + Real.exp 2) / 2 := by
    have hsq : 0 < (Real.exp 1 - 1) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one))
    have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hlog_gt : 1 < Real.log ((1 + Real.exp 2) / 2) := by
    have h := Real.log_lt_log (Real.exp_pos 1) he_lt; rwa [Real.log_exp] at h
  have hmET := measurableSet_realSupport_mem (pickyTreatmentSet (0 : Fin 2) 1)
  have hmEC := measurableSet_realSupport_mem (pickyControlSet (1 : Fin 2))
  have hne1 : ({1} : Finset (Fin 2)) ≠ {0, 1} := by decide
  refine ⟨_, _, hp₁, hp₂, ?_, ?_⟩
  · rw [obsGeomATE_def, obsArithATE_def,
      h₁a hmET (by simp [hsT₁]) (by simp [hsT₂]) (by simp [hsC₁, hne1]),
      h₁b hmEC (by simp [hsT₁, hne1.symm]) (by simp [hsT₂, hne1.symm]) (by simp [hsC₁]),
      integral_add_measure (integrable_dirac (by simp) |>.smul_measure (by simp))
        (integrable_dirac (by simp) |>.smul_measure (by simp)),
      integral_add_measure (integrable_dirac (by simp) |>.smul_measure (by simp))
        (integrable_dirac (by simp) |>.smul_measure (by simp))]
    simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      smul_eq_mul, yT₁, yT₂, yC₁, Matrix.cons_val_one, Matrix.cons_val_zero, Real.log_one,
      Real.log_exp]
    rw [show (2 : ℝ)⁻¹ * 1 + (2 : ℝ)⁻¹ * Real.exp 2 = (1 + Real.exp 2) / 2 by ring]; linarith
  · rw [obsGeomATE_def, obsArithATE_def,
      h₂b hmET (by simp [hsC₁, hne1]) (by simp [hsC₂, hne1]) (by simp [hsT₁]),
      h₂a hmEC (by simp [hsC₁]) (by simp [hsC₂]) (by simp [hsT₁, hne1.symm]),
      integral_add_measure (integrable_dirac (by simp) |>.smul_measure (by simp))
        (integrable_dirac (by simp) |>.smul_measure (by simp)),
      integral_add_measure (integrable_dirac (by simp) |>.smul_measure (by simp))
        (integrable_dirac (by simp) |>.smul_measure (by simp))]
    simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      smul_eq_mul, yT₁, yC₁, yC₂, Matrix.cons_val_one, Matrix.cons_val_zero, Real.log_one,
      Real.log_exp]
    rw [show (2 : ℝ)⁻¹ * 1 + (2 : ℝ)⁻¹ * Real.exp 2 = (1 + Real.exp 2) / 2 by ring]; linarith

/-- Equivalence between inverse-count expectation factorization and conditional uncorrelatedness
`cov[N_{s₂}(t), N_{s₂}(0)⁻¹ | supp ∈ O] = 0` (`arithmetic.tex:201–206, 225`). -/
theorem cond_integral_div_eq_mul_inv_iff_covariance_eq_zero
    {PF : Measure ((ι → ℕ) × (ι → ℝ))} [IsFiniteMeasure PF]
    {O : Set (Finset ι)} {s₂ : ι} (hPO : PF {ω | strainSupport ω.1 ∈ O} ≠ 0)
    (hy : MemLp (fun ω ↦ ω.2 s₂) 2 (PF[|{ω | strainSupport ω.1 ∈ O}]))
    (hinv : MemLp (fun ω ↦ ((ω.1 s₂ : ℝ))⁻¹) 2 (PF[|{ω | strainSupport ω.1 ∈ O}])) :
    (∫ ω, ω.2 s₂ / (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ O}]) =
      (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ O}])) *
        ∫ ω, ((ω.1 s₂ : ℝ))⁻¹ ∂(PF[|{ω | strainSupport ω.1 ∈ O}])) ↔
    covariance (fun ω ↦ ω.2 s₂) (fun ω ↦ ((ω.1 s₂ : ℝ))⁻¹)
      (PF[|{ω | strainSupport ω.1 ∈ O}]) = 0 := by
  have hprob : IsProbabilityMeasure (PF[|{ω | strainSupport ω.1 ∈ O}]) :=
    cond_isProbabilityMeasure hPO
  rw [covariance_eq_sub hy hinv, sub_eq_zero]; simp only [Pi.mul_apply, ← div_eq_mul_inv]

/-- First arithmetic simplification (`lem:arith_simplification1`,
`eq:arith_simplification1_result`). -/
theorem fullArithATE_eq_under_inv_uncorrelated {PF : Measure ((ι → ℕ) × (ι → ℝ))}
    (hindep : iIndepFun (fun s (k : ι → ℕ) ↦ k s) (PF.map Prod.fst))
    {OT OC : Set (Finset ι)} {s₂ : ι}
    (hOT : ∀ Ω ∈ OT, s₂ ∈ Ω) (hOC : ∀ Ω ∈ OC, s₂ ∈ Ω)
    (hPT : PF {ω | strainSupport ω.1 ∈ OT} ≠ 0) (hPC : PF {ω | strainSupport ω.1 ∈ OC} ≠ 0)
    (hposT : 0 < ∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OT}]))
    (hposC : 0 < ∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OC}]))
    (hfactT : ∫ ω, ω.2 s₂ / (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OT}]) =
      (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OT}])) *
        ∫ ω, ((ω.1 s₂ : ℝ))⁻¹ ∂(PF[|{ω | strainSupport ω.1 ∈ OT}]))
    (hfactC : ∫ ω, ω.2 s₂ / (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OC}]) =
      (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OC}])) *
        ∫ ω, ((ω.1 s₂ : ℝ))⁻¹ ∂(PF[|{ω | strainSupport ω.1 ∈ OC}])) :
    fullArithATE s₂ OT OC PF =
      Real.log (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OT}])) -
        Real.log (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OC}])) := by
  have hprob_PF : IsProbabilityMeasure PF :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
      hindep.isProbabilityMeasure
  have hinv_pos : ∀ {O : Set (Finset ι)}, (∀ Ω ∈ O, s₂ ∈ Ω) →
      PF {ω | strainSupport ω.1 ∈ O} ≠ 0 →
      0 < ∫ ω, ((ω.1 s₂ : ℝ))⁻¹ ∂(PF[|{ω | strainSupport ω.1 ∈ O}]) := fun {O} hO hPO ↦ by
    have hprob_cond : IsProbabilityMeasure (PF[|{ω | strainSupport ω.1 ∈ O}]) :=
      cond_isProbabilityMeasure hPO
    have hae := ae_cond_mem (μ := PF) (measurableSet_fst_strainSupport_mem O)
    refine integral_pos_of_ae_pos (Integrable.mono' (integrable_const (1 : ℝ))
      (((measurable_of_countable fun k : ι → ℕ ↦ (k s₂ : ℝ)).comp
        measurable_fst).inv.aestronglyMeasurable) ?_) ?_
    · filter_upwards [hae] with ω hω
      have h1 : (1 : ℝ) ≤ (ω.1 s₂ : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (mem_strainSupport.mp (hO _ hω))
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
      exact inv_le_one_of_one_le₀ h1
    · filter_upwards [hae] with ω hω
      exact inv_pos.mpr (Nat.cast_pos.mpr (mem_strainSupport.mp (hO _ hω)))
  rw [fullArithATE_def, hfactT, hfactC,
    Real.log_mul hposT.ne' (hinv_pos hOT hPT).ne',
    Real.log_mul hposC.ne' (hinv_pos hOC hPC).ne',
    fst_cond_eq hindep hOT hOC hPT hPC (fun n ↦ ((n : ℝ))⁻¹)]; ring

/-- Equivalence between growth-ratio expectation factorization and conditional uncorrelatedness
`cov[N_{s₂}(t) / N_{s₂}(0), N_{s₂}(0) | supp ∈ O] = 0` (`arithmetic.tex:234–238, 257`). -/
theorem cond_integral_div_eq_div_iff_covariance_eq_zero
    {PF : Measure ((ι → ℕ) × (ι → ℝ))} [IsFiniteMeasure PF]
    {O : Set (Finset ι)} {s₂ : ι} (hO : ∀ Ω ∈ O, s₂ ∈ Ω)
    (hPO : PF {ω | strainSupport ω.1 ∈ O} ≠ 0)
    (hratio : MemLp (fun ω ↦ ω.2 s₂ / (ω.1 s₂ : ℝ)) 2 (PF[|{ω | strainSupport ω.1 ∈ O}]))
    (hk : MemLp (fun ω ↦ (ω.1 s₂ : ℝ)) 2 (PF[|{ω | strainSupport ω.1 ∈ O}])) :
    (∫ ω, ω.2 s₂ / (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ O}]) =
      (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ O}])) /
        ∫ ω, (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ O}])) ↔
    covariance (fun ω ↦ ω.2 s₂ / (ω.1 s₂ : ℝ)) (fun ω ↦ (ω.1 s₂ : ℝ))
      (PF[|{ω | strainSupport ω.1 ∈ O}]) = 0 := by
  have hprob : IsProbabilityMeasure (PF[|{ω | strainSupport ω.1 ∈ O}]) :=
    cond_isProbabilityMeasure hPO
  have hae := ae_cond_mem (μ := PF) (measurableSet_fst_strainSupport_mem O)
  have hk_pos : 0 < ∫ ω, (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ O}]) :=
    integral_pos_of_ae_pos (hk.integrable one_le_two)
      (hae.mono fun _ hω ↦ Nat.cast_pos.mpr (mem_strainSupport.mp (hO _ hω)))
  have hprod_eq : ∫ ω, (ω.2 s₂ / (ω.1 s₂ : ℝ)) * (ω.1 s₂ : ℝ)
      ∂(PF[|{ω | strainSupport ω.1 ∈ O}]) =
      ∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ O}]) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    exact div_mul_cancel₀ _ (Nat.cast_pos.mpr (mem_strainSupport.mp (hO _ hω))).ne'
  rw [covariance_eq_sub hratio hk, Pi.mul_def, hprod_eq, eq_div_iff hk_pos.ne', sub_eq_zero,
    eq_comm]

/-- Second arithmetic simplification (`lem:arith_simplification2`,
`eq:arith_simplification2_result`). -/
theorem fullArithATE_eq_under_ratio_uncorrelated {PF : Measure ((ι → ℕ) × (ι → ℝ))}
    (hindep : iIndepFun (fun s (k : ι → ℕ) ↦ k s) (PF.map Prod.fst))
    {OT OC : Set (Finset ι)} {s₂ : ι}
    (hOT : ∀ Ω ∈ OT, s₂ ∈ Ω) (hOC : ∀ Ω ∈ OC, s₂ ∈ Ω)
    (hPT : PF {ω | strainSupport ω.1 ∈ OT} ≠ 0) (hPC : PF {ω | strainSupport ω.1 ∈ OC} ≠ 0)
    (hposT : 0 < ∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OT}]))
    (hposC : 0 < ∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OC}]))
    (hkT : Integrable (fun ω ↦ (ω.1 s₂ : ℝ)) (PF[|{ω | strainSupport ω.1 ∈ OT}]))
    (hkC : Integrable (fun ω ↦ (ω.1 s₂ : ℝ)) (PF[|{ω | strainSupport ω.1 ∈ OC}]))
    (hfactT : ∫ ω, ω.2 s₂ / (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OT}]) =
      (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OT}])) /
        ∫ ω, (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OT}]))
    (hfactC : ∫ ω, ω.2 s₂ / (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OC}]) =
      (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OC}])) /
        ∫ ω, (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OC}])) :
    fullArithATE s₂ OT OC PF =
      Real.log (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OT}])) -
        Real.log (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OC}])) := by
  have hprob_PF : IsProbabilityMeasure PF :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
      hindep.isProbabilityMeasure
  have hk_pos : ∀ {O : Set (Finset ι)}, (∀ Ω ∈ O, s₂ ∈ Ω) →
      PF {ω | strainSupport ω.1 ∈ O} ≠ 0 →
      Integrable (fun ω ↦ (ω.1 s₂ : ℝ)) (PF[|{ω | strainSupport ω.1 ∈ O}]) →
      0 < ∫ ω, (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ O}]) := fun {O} hO hPO hk_int ↦ by
    have hprob_cond : IsProbabilityMeasure (PF[|{ω | strainSupport ω.1 ∈ O}]) :=
      cond_isProbabilityMeasure hPO
    exact integral_pos_of_ae_pos hk_int
      ((ae_cond_mem (μ := PF) (measurableSet_fst_strainSupport_mem O)).mono
        fun _ hω ↦ Nat.cast_pos.mpr (mem_strainSupport.mp (hO _ hω)))
  rw [fullArithATE_def, hfactT, hfactC,
    Real.log_div hposT.ne' (hk_pos hOT hPT hkT).ne',
    Real.log_div hposC.ne' (hk_pos hOC hPC hkC).ne',
    fst_cond_eq hindep hOT hOC hPT hPC (fun n ↦ (n : ℝ))]; ring

private lemma cond_obs_pos_of_support {PF : Measure ((ι → ℕ) × (ι → ℝ))} [IsProbabilityMeasure PF]
    (hsupp : ∀ᵐ ω ∂PF, realSupport ω.2 = strainSupport ω.1) {O : Set (Finset ι)} {s₂ : ι}
    (hO : ∀ Ω ∈ O, s₂ ∈ Ω) (hPO : PF {ω | strainSupport ω.1 ∈ O} ≠ 0)
    (hy_int : Integrable (fun ω ↦ ω.2 s₂) (PF[|{ω | strainSupport ω.1 ∈ O}])) :
    0 < ∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ O}]) := by
  have hprob : IsProbabilityMeasure (PF[|{ω | strainSupport ω.1 ∈ O}]) :=
    cond_isProbabilityMeasure hPO
  refine integral_pos_of_ae_pos hy_int ?_
  filter_upwards [ae_cond_mem (μ := PF) (measurableSet_fst_strainSupport_mem O),
    cond_absolutelyContinuous hsupp] with ω hω hsup
  exact mem_realSupport.mp (hsup.symm ▸ hO _ hω)

/-- Identifiability of `fullArithATE` from `obsMarginal PF` under mutually independent initial
marginals, a.s. support invariance, and either factorization (`lem:arith_simplify`). -/
theorem fullArithATE_eq_obsArithATE {PF : Measure ((ι → ℕ) × (ι → ℝ))}
    (hindep : iIndepFun (fun s (k : ι → ℕ) ↦ k s) (PF.map Prod.fst))
    (hsupp : ∀ᵐ ω ∂PF, realSupport ω.2 = strainSupport ω.1)
    {OT OC : Set (Finset ι)} {s₂ : ι}
    (hOT : ∀ Ω ∈ OT, s₂ ∈ Ω) (hOC : ∀ Ω ∈ OC, s₂ ∈ Ω)
    (hPT : PF {ω | strainSupport ω.1 ∈ OT} ≠ 0) (hPC : PF {ω | strainSupport ω.1 ∈ OC} ≠ 0)
    (hintT_y : Integrable (fun ω ↦ ω.2 s₂) (PF[|{ω | strainSupport ω.1 ∈ OT}]))
    (hintC_y : Integrable (fun ω ↦ ω.2 s₂) (PF[|{ω | strainSupport ω.1 ∈ OC}]))
    (hfact :
      ((∫ ω, ω.2 s₂ / (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OT}]) =
          (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OT}])) *
            ∫ ω, ((ω.1 s₂ : ℝ))⁻¹ ∂(PF[|{ω | strainSupport ω.1 ∈ OT}])) ∧
        (∫ ω, ω.2 s₂ / (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OC}]) =
          (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OC}])) *
            ∫ ω, ((ω.1 s₂ : ℝ))⁻¹ ∂(PF[|{ω | strainSupport ω.1 ∈ OC}]))) ∨
      (Integrable (fun ω ↦ (ω.1 s₂ : ℝ)) (PF[|{ω | strainSupport ω.1 ∈ OT}]) ∧
        Integrable (fun ω ↦ (ω.1 s₂ : ℝ)) (PF[|{ω | strainSupport ω.1 ∈ OC}]) ∧
        (∫ ω, ω.2 s₂ / (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OT}]) =
          (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OT}])) /
            ∫ ω, (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OT}])) ∧
        (∫ ω, ω.2 s₂ / (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OC}]) =
          (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OC}])) /
            ∫ ω, (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OC}])))) :
    fullArithATE s₂ OT OC PF = obsArithATE s₂ OT OC (obsMarginal PF) := by
  have hprob_PF : IsProbabilityMeasure PF :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
      hindep.isProbabilityMeasure
  have hposT := cond_obs_pos_of_support hsupp hOT hPT hintT_y
  have hposC := cond_obs_pos_of_support hsupp hOC hPC hintC_y
  have hmid : fullArithATE s₂ OT OC PF =
      Real.log (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OT}])) -
        Real.log (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OC}])) := by
    rcases hfact with ⟨hfT, hfC⟩ | ⟨hkT, hkC, hfT, hfC⟩
    · exact fullArithATE_eq_under_inv_uncorrelated hindep hOT hOC hPT hPC hposT hposC hfT hfC
    · exact fullArithATE_eq_under_ratio_uncorrelated hindep hOT hOC hPT hPC hposT hposC hkT hkC
        hfT hfC
  obtain ⟨_, _, heqT⟩ := obs_cond_bridge hsupp hPT (measurable_pi_apply s₂) hintT_y
  obtain ⟨_, _, heqC⟩ := obs_cond_bridge hsupp hPC (measurable_pi_apply s₂) hintC_y
  rw [hmid, obsArithATE_def, heqT, heqC]

/-- Almost-sure and in-probability (`TendstoInMeasure`) consistency of `sampleArithATE` for
`fullArithATE` across i.i.d. droplets (`arithmetic.tex:144–193`, `lem:arith_simplify`). -/
theorem tendstoInMeasure_sampleArithATE {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {PF : Measure ((ι → ℕ) × (ι → ℝ))}
    (hindep : iIndepFun (fun s (k : ι → ℕ) ↦ k s) (PF.map Prod.fst))
    (hsupp : ∀ᵐ ω ∂PF, realSupport ω.2 = strainSupport ω.1)
    {OT OC : Set (Finset ι)} {s₂ : ι}
    (hOT : ∀ Ω' ∈ OT, s₂ ∈ Ω') (hOC : ∀ Ω' ∈ OC, s₂ ∈ Ω')
    (hPT : PF {ω | strainSupport ω.1 ∈ OT} ≠ 0) (hPC : PF {ω | strainSupport ω.1 ∈ OC} ≠ 0)
    (hintT_y : Integrable (fun ω ↦ ω.2 s₂) (PF[|{ω | strainSupport ω.1 ∈ OT}]))
    (hintC_y : Integrable (fun ω ↦ ω.2 s₂) (PF[|{ω | strainSupport ω.1 ∈ OC}]))
    (hfact :
      ((∫ ω, ω.2 s₂ / (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OT}]) =
          (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OT}])) *
            ∫ ω, ((ω.1 s₂ : ℝ))⁻¹ ∂(PF[|{ω | strainSupport ω.1 ∈ OT}])) ∧
        (∫ ω, ω.2 s₂ / (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OC}]) =
          (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OC}])) *
            ∫ ω, ((ω.1 s₂ : ℝ))⁻¹ ∂(PF[|{ω | strainSupport ω.1 ∈ OC}]))) ∨
      (Integrable (fun ω ↦ (ω.1 s₂ : ℝ)) (PF[|{ω | strainSupport ω.1 ∈ OT}]) ∧
        Integrable (fun ω ↦ (ω.1 s₂ : ℝ)) (PF[|{ω | strainSupport ω.1 ∈ OC}]) ∧
        (∫ ω, ω.2 s₂ / (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OT}]) =
          (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OT}])) /
            ∫ ω, (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OT}])) ∧
        (∫ ω, ω.2 s₂ / (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OC}]) =
          (∫ ω, ω.2 s₂ ∂(PF[|{ω | strainSupport ω.1 ∈ OC}])) /
            ∫ ω, (ω.1 s₂ : ℝ) ∂(PF[|{ω | strainSupport ω.1 ∈ OC}]))))
    {w : ℕ → Ω → (ι → ℕ) × (ι → ℝ)} (hw_meas : ∀ d, Measurable (w d))
    (hw_law : ∀ d, HasLaw (w d) PF μ) (hw_indep : iIndepFun w μ) :
    (∀ᵐ x ∂μ, Tendsto
      (fun D ↦ sampleArithATE s₂ OT OC (Finset.range D) (fun d ↦ (w d x).2))
      atTop (𝓝 (fullArithATE s₂ OT OC PF))) ∧
    TendstoInMeasure μ
      (fun D x ↦ sampleArithATE s₂ OT OC (Finset.range D) (fun d ↦ (w d x).2))
      atTop (fun _ ↦ fullArithATE s₂ OT OC PF) := by
  classical
  have hprob_PF : IsProbabilityMeasure PF :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
      hindep.isProbabilityMeasure
  have hprob_PO : IsProbabilityMeasure (obsMarginal PF) := by
    rw [obsMarginal_def]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hprob_PF
  have hprob_μ : IsProbabilityMeasure μ := (hw_law 0).isProbabilityMeasure
  have hy_law : ∀ d, HasLaw (fun x ↦ (w d x).2) (obsMarginal PF) μ := fun d ↦ by
    rw [obsMarginal_def]
    exact (hasLaw_map measurable_snd.aemeasurable).fun_comp (hw_law d)
  have hy_indep : iIndepFun (fun d x ↦ (w d x).2) μ :=
    hw_indep.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  obtain ⟨hPOT, hintOT, heqT⟩ := obs_cond_bridge hsupp hPT (measurable_pi_apply s₂) hintT_y
  obtain ⟨hPOC, hintOC, heqC⟩ := obs_cond_bridge hsupp hPC (measurable_pi_apply s₂) hintC_y
  have hposT : 0 < ∫ y, y s₂ ∂((obsMarginal PF)[|{y | realSupport y ∈ OT}]) := by
    rw [heqT]; exact cond_obs_pos_of_support hsupp hOT hPT hintT_y
  have hposC : 0 < ∫ y, y s₂ ∂((obsMarginal PF)[|{y | realSupport y ∈ OC}]) := by
    rw [heqC]; exact cond_obs_pos_of_support hsupp hOC hPC hintC_y
  have hsT := tendsto_condSampleMean_filter_range_ae hy_law hy_indep
    (measurableSet_realSupport_mem OT) hPOT (measurable_pi_apply s₂) hintOT
  have hsC := tendsto_condSampleMean_filter_range_ae hy_law hy_indep
    (measurableSet_realSupport_mem OC) hPOC (measurable_pi_apply s₂) hintOC
  have hid := fullArithATE_eq_obsArithATE hindep hsupp hOT hOC hPT hPC hintT_y hintC_y hfact
  have hae : ∀ᵐ x ∂μ, Tendsto
      (fun D ↦ sampleArithATE s₂ OT OC (Finset.range D) (fun d ↦ (w d x).2))
      atTop (𝓝 (fullArithATE s₂ OT OC PF)) := by
    filter_upwards [hsT, hsC] with x hxT hxC
    simp_rw [sampleArithATE_def]
    rw [hid, obsArithATE_def]
    exact ((Real.continuousAt_log hposT.ne').tendsto.comp hxT).sub
      ((Real.continuousAt_log hposC.ne').tendsto.comp hxC)
  have hm (D : ℕ) : Measurable
      (fun x ↦ sampleArithATE s₂ OT OC (Finset.range D) (fun d ↦ (w d x).2)) := by
    simp_rw [sampleArithATE_def]
    exact (Real.measurable_log.comp (measurable_condSampleMean_filter (Finset.range D)
        (fun d ↦ measurable_snd.comp (hw_meas d)) (measurableSet_realSupport_mem OT)
        (measurable_pi_apply s₂))).sub
      (Real.measurable_log.comp (measurable_condSampleMean_filter (Finset.range D)
        (fun d ↦ measurable_snd.comp (hw_meas d)) (measurableSet_realSupport_mem OC)
        (measurable_pi_apply s₂)))
  exact ⟨hae, tendstoInMeasure_of_tendsto_ae (fun D ↦ (hm D).aestronglyMeasurable) hae⟩

end ArithmeticATEs

/-! ### 3. Heuristic Log-Ratio Properties and Multi-Batch Aggregation -/

section MultiBatchAndHeuristic

/-- Heuristic multiplicative growth-factor comparison `gTreat / gGen`
(`log_ratios/heuristic.tex:8`, `eq:heuristic_ratio`). -/
def heuristicGrowthRatio (gTreat gGen : ℝ) : ℝ := gTreat / gGen
theorem heuristicGrowthRatio_def (gTreat gGen : ℝ) :
    heuristicGrowthRatio gTreat gGen = gTreat / gGen := (rfl)

/-- Heuristic log-ratio `log (gTreat / gGen)` comparing typical growth in the presence of `s₁` to
typical growth in general (`log_ratios/heuristic.tex:17–22`, `eq:heuristic_log_ratio`). -/
def heuristicLogRatio (gTreat gGen : ℝ) : ℝ := Real.log (gTreat / gGen)
theorem heuristicLogRatio_def (gTreat gGen : ℝ) :
    heuristicLogRatio gTreat gGen = Real.log (gTreat / gGen) := (rfl)

/-- Reciprocal antisymmetry `heuristicLogRatio 1 x = Real.log (1 / x) = -Real.log x` and swap
antisymmetry `heuristicLogRatio b a = -heuristicLogRatio a b` (`log_ratios/heuristic.tex:15`). -/
theorem heuristicLogRatio_reciprocal_and_swap (a b x : ℝ) :
    heuristicLogRatio 1 x = -Real.log x ∧
      Real.log (1 / x) = -Real.log x ∧
      heuristicLogRatio b a = -heuristicLogRatio a b := by
  refine ⟨?_, by rw [one_div, Real.log_inv], ?_⟩
  · rw [heuristicLogRatio_def, one_div, Real.log_inv]
  · rw [heuristicLogRatio_def, heuristicLogRatio_def, ← Real.log_inv, inv_div]

/-- Strict order preservation of `Real.log` and `heuristicLogRatio · b` on `(0, ∞)`
(`log_ratios/heuristic.tex:15`). -/
theorem heuristicLogRatio_lt_iff_of_pos {x y b : ℝ} (hx : 0 < x) (hy : 0 < y) (hb : 0 < b) :
    (Real.log x < Real.log y ↔ x < y) ∧
      (heuristicLogRatio x b < heuristicLogRatio y b ↔ x < y) := by
  refine ⟨Real.log_lt_log_iff hx hy, ?_⟩
  rw [heuristicLogRatio_def, heuristicLogRatio_def,
    Real.log_lt_log_iff (div_pos hx hb) (div_pos hy hb), div_lt_div_iff_of_pos_right hb]

/-- Multiplicative-to-additive reduction `log (a / b) = log a - log b` for `0 < a, b`
(`log_ratios/heuristic.tex:15–22`, `eq:heuristic_ratio` to `eq:heuristic_log_ratio`). -/
theorem heuristicLogRatio_eq_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    heuristicLogRatio a b = Real.log a - Real.log b :=
  Real.log_div ha.ne' hb.ne'

/-- Sign characterization of promoting (`> 0`), inhibiting (`< 0`), and null (`= 0`) heuristic
log-ratio interactions for `0 < a, b` (`log_ratios/heuristic.tex:23`). -/
theorem heuristicLogRatio_sign_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (0 < heuristicLogRatio a b ↔ b < a) ∧
      (heuristicLogRatio a b < 0 ↔ a < b) ∧
      (heuristicLogRatio a b = 0 ↔ a = b) := by
  rw [heuristicLogRatio_eq_sub ha hb, sub_pos, sub_neg, sub_eq_zero,
    Real.log_lt_log_iff hb ha, Real.log_lt_log_iff ha hb, Real.log_injOn_pos.eq_iff ha hb]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Multi-batch convex-combination aggregator `∑ b, c b • link (Ψ b)` combining transformed batch
interaction matrices (`log_ratios/multi_batch.tex:34–37`, `eq:cvx_combo`). -/
def multiBatchAggregate {β ι : Type*} [Fintype β] (c : β → ℝ)
    (link : Matrix ι ι ℝ → Matrix ι ι ℝ) (Ψ : β → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ b, c b • link (Ψ b)

theorem multiBatchAggregate_def {β ι : Type*} [Fintype β] (c : β → ℝ)
    (link : Matrix ι ι ℝ → Matrix ι ι ℝ) (Ψ : β → Matrix ι ι ℝ) :
    multiBatchAggregate c link Ψ = ∑ b, c b • link (Ψ b) := (rfl)
@[simp] theorem multiBatchAggregate_apply {β ι : Type*} [Fintype β] (c : β → ℝ)
    (link : Matrix ι ι ℝ → Matrix ι ι ℝ) (Ψ : β → Matrix ι ι ℝ) (i j : ι) :
    multiBatchAggregate c link Ψ i j = ∑ b, c b * link (Ψ b) i j := by
  simp [multiBatchAggregate_def, Matrix.sum_apply]

/-- Equal batch weights `c b = (Fintype.card β)⁻¹` are non-negative, sum to `1` on non-empty `β`,
and reduce `multiBatchAggregate` to the arithmetic mean of `link (Ψ b)`
(`log_ratios/multi_batch.tex:42`). -/
theorem multiBatchAggregate_uniform {β ι : Type*} [Fintype β] [Nonempty β]
    (link : Matrix ι ι ℝ → Matrix ι ι ℝ) (Ψ : β → Matrix ι ι ℝ) :
    (∀ _ : β, 0 ≤ ((Fintype.card β : ℝ))⁻¹) ∧
      (∑ _ : β, ((Fintype.card β : ℝ))⁻¹ = 1) ∧
      multiBatchAggregate (fun _ ↦ ((Fintype.card β : ℝ))⁻¹) link Ψ =
        ((Fintype.card β : ℝ))⁻¹ • ∑ b, link (Ψ b) := by
  refine ⟨fun _ ↦ by positivity, ?_, ?_⟩
  · simp [Finset.sum_const, nsmul_eq_mul]
  · rw [multiBatchAggregate_def, Finset.smul_sum]

/-- Entrywise-`L_1`-normalized link function `f₂(M) = ‖M‖_1⁻¹ • M`
(`log_ratios/multi_batch.tex:51–54`, `eq:link_function_choices`). -/
def l1NormalizedLink {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (entrywiseL1Norm M)⁻¹ • M
theorem l1NormalizedLink_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    l1NormalizedLink M = (entrywiseL1Norm M)⁻¹ • M := (rfl)
@[simp] theorem l1NormalizedLink_zero {ι : Type*} [Fintype ι] :
    l1NormalizedLink (0 : Matrix ι ι ℝ) = 0 := by simp [l1NormalizedLink_def]

/-- Every nonzero matrix `M ≠ 0` is mapped by `l1NormalizedLink` to unit entrywise `L_1` norm
(`log_ratios/multi_batch.tex:52–56`). -/
theorem entrywiseL1Norm_l1NormalizedLink {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M ≠ 0) : entrywiseL1Norm (l1NormalizedLink M) = 1 := by
  have hpos : 0 < entrywiseL1Norm M := entrywiseL1Norm_pos_iff.mpr hM
  rw [l1NormalizedLink_def, entrywiseL1Norm_smul, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

/-- Positive scale invariance `l1NormalizedLink (t • M) = l1NormalizedLink M` for `0 < t`
(`log_ratios/multi_batch.tex:56`). -/
theorem l1NormalizedLink_smul_pos {ι : Type*} [Fintype ι] {t : ℝ} (ht : 0 < t)
    (M : Matrix ι ι ℝ) : l1NormalizedLink (t • M) = l1NormalizedLink M := by
  rw [l1NormalizedLink_def, l1NormalizedLink_def, entrywiseL1Norm_smul, abs_of_pos ht,
    mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

/-- Exact additivity of `entrywiseL1Norm` on entrywise non-negative matrices
(`log_ratios/multi_batch.tex:58`). -/
theorem entrywiseL1Norm_add_of_nonneg {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    entrywiseL1Norm (A + B) = entrywiseL1Norm A + entrywiseL1Norm B := by
  simp only [entrywiseL1Norm_def, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abs_of_nonneg (add_nonneg (hA i j) (hB i j)), abs_of_nonneg (hA i j), abs_of_nonneg (hB i j)]

/-- Single-droplet exponential growth log-abundance `log (N b s) = r s * t b` and unnormalized
batch average `r s * ((1 / |β|) ∑ b, t b)` (`multi_batch.tex:68–75`,
`eq:exp_growth_result_single_droplets`, `eq:exp_growth_result_unnormalized_average`). -/
theorem expGrowth_unnormalized_batch_avg {β ι : Type*} [Fintype β] {N : β → ι → ℝ}
    {r : ι → ℝ} {t : β → ℝ} (hN : ∀ b s, N b s = Real.exp (r s * t b)) (s : ι) :
    (∀ b, Real.log (N b s) = r s * t b) ∧
      ((Fintype.card β : ℝ))⁻¹ * (∑ b, Real.log (N b s)) =
        r s * (((Fintype.card β : ℝ))⁻¹ * ∑ b, t b) := by
  have hlog : ∀ b, Real.log (N b s) = r s * t b := fun b ↦ by rw [hN b s, Real.log_exp]
  refine ⟨hlog, ?_⟩
  simp_rw [hlog, ← Finset.mul_sum]; ring

/-- Dividing-out-time exact cancellation: normalizing each batch's log-abundances before equal
batch averaging eliminates nonzero batch incubation times `t b` (`multi_batch.tex:78–83`,
`eq: exp_growth_result_normalized_average`). -/
theorem expGrowth_normalized_batch_avg {β ι : Type*} [Fintype β] [Nonempty β] [Fintype ι]
    {N : β → ι → ℝ} {r : ι → ℝ} {t : β → ℝ}
    (hN : ∀ b s, N b s = Real.exp (r s * t b)) (ht : ∀ b, t b ≠ 0) (s : ι) :
    (∀ b, Real.log (N b s) / (∑ σ, Real.log (N b σ)) = r s / (∑ σ, r σ)) ∧
      ((Fintype.card β : ℝ))⁻¹ * (∑ b, Real.log (N b s) / (∑ σ, Real.log (N b σ))) =
        r s / (∑ σ, r σ) := by
  have hper : ∀ b, Real.log (N b s) / (∑ σ, Real.log (N b σ)) = r s / (∑ σ, r σ) := fun b ↦ by
    simp_rw [hN b, Real.log_exp, ← Finset.sum_mul]
    exact mul_div_mul_right (r s) (∑ σ, r σ) (ht b)
  have hc : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨hper, ?_⟩
  simp_rw [hper]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Zeroth-order perturbed exponential growth decomposition `log (N b s) = r s * t b + δ b s`
and linear batch-average separation (`log_ratios/multi_batch.tex:87–90`,
`eq:perturbation_of_exp_growth`). -/
theorem expGrowth_perturbation_batch_avg {β ι : Type*} [Fintype β] {N : β → ι → ℝ}
    {r : ι → ℝ} {t : β → ℝ} {δ : β → ι → ℝ}
    (hN : ∀ b s, N b s = Real.exp (r s * t b + δ b s)) (s : ι) :
    (∀ b, Real.log (N b s) = r s * t b + δ b s) ∧
      ((Fintype.card β : ℝ))⁻¹ * (∑ b, Real.log (N b s)) =
        r s * (((Fintype.card β : ℝ))⁻¹ * ∑ b, t b) +
          ((Fintype.card β : ℝ))⁻¹ * ∑ b, δ b s := by
  have hlog : ∀ b, Real.log (N b s) = r s * t b + δ b s := fun b ↦ by rw [hN b s, Real.log_exp]
  refine ⟨hlog, ?_⟩
  simp_rw [hlog, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Zero-imputation of missing (`none`) interaction entries in a batch matrix
(`log_ratios/multi_batch.tex:99`). -/
def zeroImputeBatch {ι : Type*} (M : ι → ι → Option ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (M i j).getD 0
theorem zeroImputeBatch_def {ι : Type*} (M : ι → ι → Option ℝ) :
    zeroImputeBatch M = Matrix.of fun i j ↦ (M i j).getD 0 := (rfl)
@[simp] theorem zeroImputeBatch_apply {ι : Type*} (M : ι → ι → Option ℝ) (i j : ι) :
    zeroImputeBatch M i j = (M i j).getD 0 := (rfl)

/-- Entrywise observed-batch average dividing the sum of non-missing batch values at `(i, j)` by
the number of batches where `(i, j)` is observed (`multi_batch.tex:101–108`,
`fig:entrywise_average`). -/
def entrywiseObservedBatchAvg {β ι : Type*} [Fintype β] (F : β → Matrix ι ι ℝ)
    (valid : β → ι → ι → Bool) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    (∑ b ∈ Finset.univ.filter (fun b ↦ valid b i j), F b i j) /
      ((Finset.univ.filter (fun b ↦ valid b i j)).card : ℝ)
theorem entrywiseObservedBatchAvg_def {β ι : Type*} [Fintype β] (F : β → Matrix ι ι ℝ)
    (valid : β → ι → ι → Bool) :
    entrywiseObservedBatchAvg F valid = Matrix.of fun i j ↦
      (∑ b ∈ Finset.univ.filter (fun b ↦ valid b i j), F b i j) /
        ((Finset.univ.filter (fun b ↦ valid b i j)).card : ℝ) := (rfl)
@[simp] theorem entrywiseObservedBatchAvg_apply {β ι : Type*} [Fintype β] (F : β → Matrix ι ι ℝ)
    (valid : β → ι → ι → Bool) (i j : ι) :
    entrywiseObservedBatchAvg F valid i j =
      (∑ b ∈ Finset.univ.filter (fun b ↦ valid b i j), F b i j) /
        ((Finset.univ.filter (fun b ↦ valid b i j)).card : ℝ) := (rfl)

/-- Summing zero-imputed batch entries over all batches equals summing over non-missing batches
(`log_ratios/multi_batch.tex:101`). -/
theorem sum_zeroImputeBatch_eq_sum_filter {β ι : Type*} [Fintype β]
    (Ψopt : β → ι → ι → Option ℝ) (i j : ι) :
    (∑ b : β, zeroImputeBatch (Ψopt b) i j) =
      ∑ b ∈ Finset.univ.filter (fun b ↦ (Ψopt b i j).isSome),
        zeroImputeBatch (Ψopt b) i j := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true,
    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hb
  simp [hb]

/-- The observed batch count at `(i, j)` is strictly less than `Fintype.card β` iff at least one
batch is missing `(i, j)` (`log_ratios/multi_batch.tex:101`). -/
theorem card_observedBatches_lt_iff {β ι : Type*} [Fintype β] (valid : β → ι → ι → Bool)
    (i j : ι) :
    (Finset.univ.filter (fun b ↦ valid b i j)).card < Fintype.card β ↔
      ∃ b, valid b i j = false := by
  refine ⟨fun hlt ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · by_contra! hall
    have heq : Finset.univ.filter (fun b ↦ valid b i j) = Finset.univ := by
      ext x; simp [Bool.eq_true_of_not_eq_false (hall x)]
    rw [heq, Finset.card_univ] at hlt
    exact lt_irrefl _ hlt
  · rw [← Finset.card_univ]
    exact Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub ↦ by
      have := hsub (Finset.mem_univ b); simp [hb] at this⟩

/-- When all entries are observed (`valid = true`), `entrywiseObservedBatchAvg` coincides with the
ordinary arithmetic mean of the batch matrices (`multi_batch.tex:101`). -/
theorem entrywiseObservedBatchAvg_eq_uniform_of_all_valid {β ι : Type*} [Fintype β]
    (F : β → Matrix ι ι ℝ) :
    entrywiseObservedBatchAvg F (fun _ _ _ ↦ true) =
      ((Fintype.card β : ℝ))⁻¹ • ∑ b, F b := by
  ext i j
  simp [entrywiseObservedBatchAvg_apply, Matrix.sum_apply, div_eq_inv_mul]

/-- Single-observed-batch preservation vs. full-batch `1 / |β|` deflation: when `(i, j)` is
observed only in batch `b₀` (and zero-imputed elsewhere), `entrywiseObservedBatchAvg` preserves
`F b₀ i j` unchanged, whereas dividing by `Fintype.card β` strictly deflates nonzero magnitudes
whenever `2 ≤ Fintype.card β` (`log_ratios/multi_batch.tex:110`). -/
theorem entrywiseObservedBatchAvg_singleton_and_deflation {β ι : Type*} [Fintype β]
    {F : β → Matrix ι ι ℝ} {valid : β → ι → ι → Bool} {i j : ι} {b₀ : β}
    (hobs : Finset.univ.filter (fun b ↦ valid b i j) = {b₀})
    (hzero : ∀ b, valid b i j = false → F b i j = 0) :
    entrywiseObservedBatchAvg F valid i j = F b₀ i j ∧
      ((Fintype.card β : ℝ))⁻¹ * (∑ b, F b i j) = ((Fintype.card β : ℝ))⁻¹ * F b₀ i j ∧
      (2 ≤ Fintype.card β → F b₀ i j ≠ 0 →
        |((Fintype.card β : ℝ))⁻¹ * (∑ b, F b i j)| <
          |entrywiseObservedBatchAvg F valid i j|) := by
  have hew : entrywiseObservedBatchAvg F valid i j = F b₀ i j := by
    simp [entrywiseObservedBatchAvg_apply, hobs]
  have hsum : (∑ b, F b i j) = F b₀ i j := by
    rw [← Finset.sum_singleton (f := fun b ↦ F b i j) (a := b₀), ← hobs]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hb
    exact hzero b hb
  refine ⟨hew, by rw [hsum], fun hcard hne ↦ ?_⟩
  rw [hew, hsum, abs_mul]
  have hB : (2 : ℝ) ≤ (Fintype.card β : ℝ) := by exact_mod_cast hcard
  have hinv_lt : |((Fintype.card β : ℝ))⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr (by linarith))]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  simpa using mul_lt_mul_of_pos_right hinv_lt (abs_pos.mpr hne)

/-- Verification of the `4`-batch `2 × 2` comparison in Figure `fig:entrywise_average`
(`log_ratios/multi_batch.tex:103–108`): full-batch zero-imputed matrix averaging yields
`!![3, 3; 3, 9 / 4]`, whereas `entrywiseObservedBatchAvg` yields `!![3, 6; 4, 3]`. -/
theorem entrywise_average_figure_example :
    let Ψopt : Fin 4 → Fin 2 → Fin 2 → Option ℝ := fun b i j ↦
      match b, i, j with
      | 0, 0, 0 => some 3 | 0, 0, 1 => none   | 0, 1, 0 => some 4 | 0, 1, 1 => some 2
      | 1, 0, 0 => some 6 | 1, 0, 1 => some 5 | 1, 1, 0 => none   | 1, 1, 1 => some 3
      | 2, 0, 0 => some 2 | 2, 0, 1 => none   | 2, 1, 0 => some 2 | 2, 1, 1 => none
      | 3, 0, 0 => some 1 | 3, 0, 1 => some 7 | 3, 1, 0 => some 6 | 3, 1, 1 => some 4
    let F : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun b ↦ zeroImputeBatch (Ψopt b)
    let valid : Fin 4 → Fin 2 → Fin 2 → Bool := fun b i j ↦ (Ψopt b i j).isSome
    ((4 : ℝ)⁻¹ • ∑ b, F b) = !![(3 : ℝ), 3; 3, 9 / 4] ∧
      entrywiseObservedBatchAvg F valid = !![(3 : ℝ), 6; 4, 3] := by
  dsimp only
  refine ⟨?_, ?_⟩
  · ext i j
    rw [Matrix.smul_apply, Matrix.sum_apply, Fin.sum_univ_four, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      dsimp [zeroImputeBatch_apply, Option.getD, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> norm_num
  · ext i j
    simp only [entrywiseObservedBatchAvg_apply, zeroImputeBatch_apply, Finset.sum_filter,
      Finset.card_filter, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      dsimp [Option.isSome, Option.getD, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      norm_num

end MultiBatchAndHeuristic

end

end Papers.arxiv_2210_09080
