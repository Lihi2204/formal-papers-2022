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

public import Papers.arxiv_2210_12861.GammaMixture

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CDF
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Shifted-Grid Unbiased Estimator and Quantile Concentration

Formalizes the shifted-grid unbiased estimator `p̂_unb`, stratified integration over the shifted
grid, conditional and unconditional unbiasedness `𝔼[p̂_unb] = p`, and quantile concentration bounds
on `r = p̂_unb / p̂_b` in Section 3 of Mark Huber, *Tight relative estimation in the mean of
Bernoulli random variables* (`arXiv:2210.12861v1`).

## Main declarations

* `Papers.«arxiv-2210.12861».shiftedGridPoint_eq_div` and
  `Papers.«arxiv-2210.12861».hasLaw_shiftedGridPoint`: exact evaluation and stratified subinterval
  law `Unif([i/n, (i+1)/n])` of the `i`-th shifted-grid point `U_i = ((i + U) / n) mod 1`.
* `Papers.«arxiv-2210.12861».integral_shiftedGrid_average`: exact stratified Riemann-sum identity
  `𝔼[(1 / n) ∑_{i < n} g(U_i)] = 𝔼[g(U)]` for `U ~ Unif([0, 1])`.
* `Papers.«arxiv-2210.12861».integral_shiftedGridUnbiasedEstimator_given_M`,
  `Papers.«arxiv-2210.12861».unbiased_shiftedGridUnbiasedEstimator`,
  `Papers.«arxiv-2210.12861».integral_shiftedGridUnbiasedEstimator_eq`, and
  `Papers.«arxiv-2210.12861».exists_shiftedGridUnbiasedEstimator_witness`: conditional expectation
  `(k - 1) / (M - 1)` given `M ≥ 2`, exact unconditional unbiasedness `𝔼[p̂_unb] = p` both as a
  mixture sum and as an expectation over independent `M ~ NegBin(k, p)` and `U ~ Unif([0, 1])`,
  and a joint probability-space witness.
* `Papers.«arxiv-2210.12861».shiftedGridUnbiasedEstimator_div_gbasEstimator`,
  `Papers.«arxiv-2210.12861».strictAntiOn_unbiasedToBiasedRatio`,
  `Papers.«arxiv-2210.12861».unbiasedToBiasedRatio_rel_error_le_endpoints`, and
  `Papers.«arxiv-2210.12861».prob_unbiasedToBiasedRatio_rel_error_le`: ratio formula
  `r = p̂_unb / p̂_b`, strict anti-monotonicity in `U`, and `1 - δ₁` relative error bound.

## Source correspondence

* Section 3 (`arXiv:2210.12861v1`, eqs. (21)–(24)): `shiftedGridPoint_eq_div`,
  `hasLaw_shiftedGridPoint`, `integral_shiftedGrid_average`,
  `integral_shiftedGridUnbiasedEstimator_given_M`, `unbiased_shiftedGridUnbiasedEstimator`,
  `integral_shiftedGridUnbiasedEstimator_eq`, `exists_shiftedGridUnbiasedEstimator_witness`.
* Section 3.1 (`arXiv:2210.12861v1`, eq. (25) & Table 2):
  `shiftedGridUnbiasedEstimator_div_gbasEstimator`, `strictAntiOn_unbiasedToBiasedRatio`,
  `unbiasedToBiasedRatio_rel_error_le_endpoints`, `prob_unbiasedToBiasedRatio_rel_error_le`.

## Formalization notes

In `arXiv:2210.12861v1`, §3 states that each individual shifted-grid point
`U_i = ((i - 1 + U)/n) mod 1` is `Unif([0, 1])` (and each `p̂_i` is individually unbiased), whereas
`U_i ~ Unif([(i-1)/n, i/n])`; as proved in `integral_shiftedGrid_average` and
`integral_shiftedGridUnbiasedEstimator_eq`, the sample average `p̂_unb = (1 / n) ∑_{i=1}^n p̂_i` is
nevertheless strictly unbiased (see `Papers/arxiv-2210.12861/README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12861

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal BigOperators Interval

/-! ### Shifted Grid Properties and Stratified Integration -/

/-- For `1 ≤ n`, `i < n`, and `u ∈ [0, 1)`, the `i`-th shifted-grid point equals `(i + u) / n`. -/
theorem shiftedGridPoint_eq_div {n i : ℕ} (hn : 1 ≤ n) (hi : i < n) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    shiftedGridPoint n i u = ((i : ℝ) + u) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h0 : 0 ≤ ((i : ℝ) + u) / (n : ℝ) := div_nonneg (by positivity) hn_pos.le
  have h1 : ((i : ℝ) + u) / (n : ℝ) < 1 := by
    rw [div_lt_one hn_pos]
    have hi_le : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi
    linarith
  rw [shiftedGridPoint_def]
  exact Int.fract_eq_self.mpr ⟨h0, h1⟩

/-- If `U ~ Unif([0, 1])` and `i < n`, then the `i`-th shifted-grid point `U_i = ((i + U)/n) mod 1`
has the stratified uniform distribution `Unif([i / n, (i + 1) / n])`. -/
theorem hasLaw_shiftedGridPoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    {n i : ℕ} (hn : 1 ≤ n) (hi : i < n) :
    HasLaw (fun ω ↦ shiftedGridPoint n i (U ω))
      (TauCeti.Probability.uniformMeasure ((i : ℝ) / (n : ℝ)) (((i + 1 : ℕ) : ℝ) / (n : ℝ))) P := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hab : (i : ℝ) / (n : ℝ) < ((i + 1 : ℕ) : ℝ) / (n : ℝ) := by
    rw [div_lt_div_iff_of_pos_right hn_pos]
    push_cast
    linarith
  set μ₀ := TauCeti.Probability.uniformMeasure 0 1
  set μᵢ := TauCeti.Probability.uniformMeasure ((i : ℝ) / (n : ℝ)) (((i + 1 : ℕ) : ℝ) / (n : ℝ))
  have : IsProbabilityMeasure μ₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have : IsProbabilityMeasure μᵢ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  let f : ℝ → ℝ := fun u ↦ (i : ℝ) / (n : ℝ) + (1 / (n : ℝ)) * u
  have hf_meas : Measurable f := by
    dsimp only [f]
    fun_prop
  have hmap_eq : μ₀.map f = μᵢ := by
    have : IsProbabilityMeasure (μ₀.map f) :=
      (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance
    refine (MeasureTheory.Measure.cdf_eq_iff (μ₀.map f) μᵢ).mp ?_
    ext x
    rw [ProbabilityTheory.cdf_eq_real, Measure.real,
      Measure.map_apply hf_meas measurableSet_Iic, ← Measure.real,
      TauCeti.Probability.cdf_uniformMeasure hab x]
    have hpre : f ⁻¹' Iic x = Iic ((x - (i : ℝ) / (n : ℝ)) * (n : ℝ)) := by
      ext u
      simp only [f, mem_preimage, mem_Iic]
      constructor
      · intro h
        have h1 : (1 / (n : ℝ)) * u ≤ x - (i : ℝ) / (n : ℝ) := by linarith
        rwa [one_div_mul_eq_div, div_le_iff₀ hn_pos] at h1
      · intro h
        have h1 : (1 / (n : ℝ)) * u ≤ x - (i : ℝ) / (n : ℝ) := by
          rw [one_div_mul_eq_div, div_le_iff₀ hn_pos]
          exact h
        linarith
    rw [hpre, ← ProbabilityTheory.cdf_eq_real,
      TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
    have hsub_len : ((i + 1 : ℕ) : ℝ) / (n : ℝ) - (i : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
      push_cast
      ring
    rcases le_or_gt x ((i : ℝ) / (n : ℝ)) with hx_lo | hx_lo
    · have hmul_le : (x - (i : ℝ) / (n : ℝ)) * (n : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx_lo) hn_pos.le
      simp [hx_lo, hmul_le]
    · rcases le_or_gt (((i + 1 : ℕ) : ℝ) / (n : ℝ)) x with hx_hi | hx_hi
      · have hnot_lo : ¬ x ≤ (i : ℝ) / (n : ℝ) := not_le_of_gt hx_lo
        have hge_one : 1 ≤ (x - (i : ℝ) / (n : ℝ)) * (n : ℝ) := by
          have : 1 / (n : ℝ) ≤ x - (i : ℝ) / (n : ℝ) := by linarith
          calc 1 = (1 / (n : ℝ)) * (n : ℝ) := (one_div_mul_cancel hn_pos.ne').symm
            _ ≤ (x - (i : ℝ) / (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right this hn_pos.le
        have hnot_le0 : ¬ (x - (i : ℝ) / (n : ℝ)) * (n : ℝ) ≤ 0 := by linarith
        simp only [hnot_lo, ↓reduceIte, hx_hi, hnot_le0, hge_one]
      · have hnot_lo : ¬ x ≤ (i : ℝ) / (n : ℝ) := not_le_of_gt hx_lo
        have hnot_hi : ¬ (((i + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ x := not_le_of_gt hx_hi
        have hpos_mul : 0 < (x - (i : ℝ) / (n : ℝ)) * (n : ℝ) :=
          mul_pos (sub_pos.mpr hx_lo) hn_pos
        have hnot_le0 : ¬ (x - (i : ℝ) / (n : ℝ)) * (n : ℝ) ≤ 0 := not_le_of_gt hpos_mul
        have hlt_one : (x - (i : ℝ) / (n : ℝ)) * (n : ℝ) < 1 := by
          have : x - (i : ℝ) / (n : ℝ) < 1 / (n : ℝ) := by linarith
          calc (x - (i : ℝ) / (n : ℝ)) * (n : ℝ) < (1 / (n : ℝ)) * (n : ℝ) :=
                mul_lt_mul_of_pos_right this hn_pos
            _ = 1 := one_div_mul_cancel hn_pos.ne'
        have hnot_ge1 : ¬ 1 ≤ (x - (i : ℝ) / (n : ℝ)) * (n : ℝ) := not_le_of_gt hlt_one
        simp only [hnot_lo, ↓reduceIte, hnot_hi, hnot_le0, hnot_ge1, hsub_len, sub_zero]
        field_simp [hn_pos.ne']
  have hlaw_f : HasLaw (fun ω ↦ f (U ω)) μᵢ P := by
    have hmp : MeasurePreserving f μ₀ μᵢ := ⟨hf_meas, hmap_eq⟩
    exact hmp.fun_comp_hasLaw hU
  refine (ProbabilityTheory.hasLaw_congr ?_).mp hlaw_f
  have hae_Ioo : ∀ᵐ u ∂μ₀, u ∈ Ioo (0 : ℝ) 1 := by
    have h1 : ∀ᵐ u ∂μ₀, u ∈ Ioc (0 : ℝ) 1 := TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    have h2 : ∀ᵐ u ∂μ₀, u ≠ (1 : ℝ) := by
      rw [ae_iff]
      simp only [ne_eq, Decidable.not_not]
      have hsing : μ₀ {1} = 0 := by
        rw [TauCeti.Probability.uniformMeasure_apply]
        simp
      exact hsing
    filter_upwards [h1, h2] with u hu1 hu2
    exact ⟨hu1.1, lt_of_le_of_ne hu1.2 hu2⟩
  filter_upwards [ae_of_ae_map hU.aemeasurable (hU.map_eq.symm ▸ hae_Ioo)] with ω hω
  have hω_mem : U ω ∈ Ioo (0 : ℝ) 1 := hω
  rw [shiftedGridPoint_eq_div hn hi hω_mem.1.le hω_mem.2]
  dsimp only [f]
  ring

/-- **Stratified integration identity (`arXiv:2210.12861v1`, §3)**: For `n ≥ 1` and any function `g`
integrable on `[0, 1]`, the average of `g` over the randomly shifted grid equals the uniform
expectation of `g`:
`𝔼[(1 / n) ∑_{i=0}^{n-1} g(U_i)] = 𝔼[g(U)]`. -/
theorem integral_shiftedGrid_average {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc 0 1)) :
    ∫ u, (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, g (shiftedGridPoint n i u)
      ∂(TauCeti.Probability.uniformMeasure 0 1) =
    ∫ u, g u ∂(TauCeti.Probability.uniformMeasure 0 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [TauCeti.Probability.integral_uniformMeasure zero_le_one,
    TauCeti.Probability.integral_uniformMeasure zero_le_one,
    sub_zero, inv_one, one_smul, one_smul]
  have hint_term (i : ℕ) (hi : i < n) :
      IntervalIntegrable (fun u ↦ g ((1 / (n : ℝ)) * u + (i : ℝ) / (n : ℝ))) volume 0 1 := by
    have hsub : Ioc ((i : ℝ) / (n : ℝ)) (((i + 1 : ℕ) : ℝ) / (n : ℝ)) ⊆ Ioc 0 1 := by
      refine Ioc_subset_Ioc (div_nonneg (Nat.cast_nonneg i) hn_pos.le) ?_
      rw [div_le_one hn_pos]
      exact_mod_cast hi
    have hsub_int : IntervalIntegrable g volume ((i : ℝ) / (n : ℝ)) (((i + 1 : ℕ) : ℝ) / (n : ℝ)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by
        rw [div_le_div_iff_of_pos_right hn_pos]
        push_cast
        linarith)).mpr (hg.mono_set hsub)
    have haff := (hsub_int.comp_add_right ((i : ℝ) / (n : ℝ))).comp_mul_left (c := 1 / (n : ℝ))
    have h0 : ((i : ℝ) / (n : ℝ) - (i : ℝ) / (n : ℝ)) / (1 / (n : ℝ)) = 0 := by ring
    have h1 : (((i + 1 : ℕ) : ℝ) / (n : ℝ) - (i : ℝ) / (n : ℝ)) / (1 / (n : ℝ)) = 1 := by
      push_cast
      field_simp [hn_pos.ne']
      ring
    rwa [h0, h1] at haff
  have h_eq_grid : ∫ u in (0 : ℝ)..1,
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, g (shiftedGridPoint n i u) =
      ∫ u in Ioc (0 : ℝ) 1,
        (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, g ((1 / (n : ℝ)) * u + (i : ℝ) / (n : ℝ)) := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [shiftedGridPoint_eq_div hn (Finset.mem_range.mp hi) hu.1.le hu.2]
    congr 1
    ring
  have hsum_int : ∫ u in Ioc (0 : ℝ) 1,
      ∑ i ∈ Finset.range n, g ((1 / (n : ℝ)) * u + (i : ℝ) / (n : ℝ)) =
      ∑ i ∈ Finset.range n,
        ∫ u in Ioc (0 : ℝ) 1, g ((1 / (n : ℝ)) * u + (i : ℝ) / (n : ℝ)) := by
    have hint_all (s : Finset ℕ) (hs : ∀ i ∈ s, i < n) :
        IntegrableOn (fun u ↦ ∑ i ∈ s, g ((1 / (n : ℝ)) * u + (i : ℝ) / (n : ℝ))) (Ioc 0 1) ∧
        ∫ u in Ioc (0 : ℝ) 1, ∑ i ∈ s, g ((1 / (n : ℝ)) * u + (i : ℝ) / (n : ℝ)) =
          ∑ i ∈ s, ∫ u in Ioc (0 : ℝ) 1, g ((1 / (n : ℝ)) * u + (i : ℝ) / (n : ℝ)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have ha_lt : a < n := hs a (Finset.mem_insert_self a s)
        have ih' := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
        have ha_int :
            IntegrableOn (fun u ↦ g ((1 / (n : ℝ)) * u + (a : ℝ) / (n : ℝ))) (Ioc 0 1) :=
          (hint_term a ha_lt).1
        simp only [Finset.sum_insert ha]
        exact ⟨ha_int.add ih'.1,
          (MeasureTheory.integral_add ha_int ih'.1).trans (by rw [ih'.2])⟩
    exact (hint_all (Finset.range n) fun i hi ↦ Finset.mem_range.mp hi).2
  rw [h_eq_grid, MeasureTheory.integral_const_mul, hsum_int, Finset.mul_sum]
  have hterm_val (i : ℕ) (hi : i ∈ Finset.range n) :
      (1 / (n : ℝ)) * ∫ u in Ioc (0 : ℝ) 1, g ((1 / (n : ℝ)) * u + (i : ℝ) / (n : ℝ)) =
      ∫ x in ((i : ℝ) / (n : ℝ))..(((i + 1 : ℕ) : ℝ) / (n : ℝ)), g x := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have haff := intervalIntegral.integral_comp_mul_add (f := g) (a := (0 : ℝ)) (b := 1)
      (one_div_ne_zero hn_pos.ne') ((i : ℝ) / (n : ℝ))
    have h0 : (1 / (n : ℝ)) * 0 + (i : ℝ) / (n : ℝ) = (i : ℝ) / (n : ℝ) := by ring
    have h1 : (1 / (n : ℝ)) * 1 + (i : ℝ) / (n : ℝ) = ((i + 1 : ℕ) : ℝ) / (n : ℝ) := by
      push_cast
      ring
    rw [h0, h1, one_div, inv_inv] at haff
    calc (1 / (n : ℝ)) * ∫ u in (0 : ℝ)..1, g ((1 / (n : ℝ)) * u + (i : ℝ) / (n : ℝ))
        = (n : ℝ)⁻¹ * ((n : ℝ) *
            ∫ x in ((i : ℝ) / (n : ℝ))..(((i + 1 : ℕ) : ℝ) / (n : ℝ)), g x) := by
          rw [one_div, haff]
          simp [smul_eq_mul]
      _ = ∫ x in ((i : ℝ) / (n : ℝ))..(((i + 1 : ℕ) : ℝ) / (n : ℝ)), g x :=
          inv_mul_cancel_left₀ hn_pos.ne' _
  rw [Finset.sum_congr rfl hterm_val]
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (f := g) (a := fun i : ℕ ↦ (i : ℝ) / (n : ℝ)) (n := n) fun i hi ↦ by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by
        rw [div_le_div_iff_of_pos_right hn_pos]
        push_cast
        linarith)).mpr (hg.mono_set (Ioc_subset_Ioc (div_nonneg (Nat.cast_nonneg i) hn_pos.le) ?_))
      rw [div_le_one hn_pos]
      exact_mod_cast hi
  simpa [hn_pos.ne'] using hadj

/-! ### Conditional and Unconditional Unbiasedness of `p̂_unb` -/

private lemma integrableOn_inv_inverseRegularizedGamma {M : ℝ} (hM : 2 ≤ M) :
    IntegrableOn (fun u ↦ (TauCeti.inverseRegularizedGamma M u)⁻¹) (Ioc 0 1) := by
  have hM_pos : 0 < M := by linarith
  have hM1 : 1 < M := by linarith
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure M 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hM_pos one_pos
  have hlaw_q := hasLaw_inverseRegularizedGamma_uniform hM_pos ⟨aemeasurable_id, Measure.map_id⟩
  have hint_gamma : Integrable (fun x : ℝ ↦ x⁻¹) (ProbabilityTheory.gammaMeasure M 1) := by
    have h1 := (TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff hM_pos one_pos 1).mpr
      (by simpa using hM1)
    simpa using h1
  have hint_unif : Integrable (fun u ↦ (TauCeti.inverseRegularizedGamma M u)⁻¹)
      (TauCeti.Probability.uniformMeasure 0 1) :=
    hlaw_q.integrable_comp hint_gamma
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one,
    one_smul] at hint_unif
  exact hint_unif

private lemma integrable_shiftedGridUnbiasedEstimator_given_M {k n : ℕ} {M : ℝ}
    (hn : 1 ≤ n) (hM : 2 ≤ M) :
    Integrable (fun u ↦ shiftedGridUnbiasedEstimator k n M u)
      (TauCeti.Probability.uniformMeasure 0 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq_integrable := integrableOn_inv_inverseRegularizedGamma hM
  let g : ℝ → ℝ := fun x ↦ (TauCeti.inverseRegularizedGamma M x)⁻¹
  have hterm_int : ∀ i ∈ Finset.range n,
      Integrable (fun u ↦ g (shiftedGridPoint n i u))
        (TauCeti.Probability.uniformMeasure 0 1) := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hlaw_i := hasLaw_shiftedGridPoint ⟨aemeasurable_id, Measure.map_id⟩ hn hi_lt
    refine hlaw_i.integrable_comp (f := g) ?_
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
    refine hq_integrable.mono_set (Ioc_subset_Ioc (div_nonneg (Nat.cast_nonneg i) hn_pos.le) ?_)
    rw [div_le_one hn_pos]
    exact_mod_cast hi_lt
  have hsum_int : Integrable (fun u ↦ ∑ i ∈ Finset.range n, g (shiftedGridPoint n i u))
      (TauCeti.Probability.uniformMeasure 0 1) :=
    MeasureTheory.integrable_finsetSum (Finset.range n) hterm_int
  have heq : (fun u ↦ shiftedGridUnbiasedEstimator k n M u) =
      fun u ↦ ((k : ℝ) - 1) * (1 / (n : ℝ)) *
        ∑ i ∈ Finset.range n, g (shiftedGridPoint n i u) := by
    ext u
    simp only [shiftedGridUnbiasedEstimator_def, g]
  rw [heq]
  exact hsum_int.const_mul (((k : ℝ) - 1) * (1 / (n : ℝ)))

/-- Conditional expectation of the shifted-grid unbiased estimator given `M ≥ 2` (`n ≥ 1`):
`𝔼[p̂_unb | M] = (k - 1) / (M - 1)`. -/
theorem integral_shiftedGridUnbiasedEstimator_given_M {k n : ℕ} {M : ℝ} (hn : 1 ≤ n)
    (hM : 2 ≤ M) :
    ∫ u, shiftedGridUnbiasedEstimator k n M u ∂(TauCeti.Probability.uniformMeasure 0 1) =
      ((k : ℝ) - 1) / (M - 1) := by
  have hM_pos : 0 < M := by linarith
  have hM1 : 1 < M := by linarith
  have hM_sub_pos : 0 < M - 1 := sub_pos.mpr hM1
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure M 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hM_pos one_pos
  have hinv_int : ∫ x, x⁻¹ ∂ProbabilityTheory.gammaMeasure M 1 = (M - 1)⁻¹ := by
    have h1 := TauCeti.Probability.integral_inv_pow_gammaMeasure one_pos 1 (by simpa using hM1)
    simp only [pow_one, one_mul, Nat.cast_one] at h1
    have hgamma : Real.Gamma M = (M - 1) * Real.Gamma (M - 1) := by
      conv_lhs => rw [← sub_add_cancel M 1]
      exact Real.Gamma_add_one hM_sub_pos.ne'
    rw [h1, hgamma]
    have hgamma_ne : Real.Gamma (M - 1) ≠ 0 := (Real.Gamma_pos_of_pos hM_sub_pos).ne'
    field_simp [hM_sub_pos.ne', hgamma_ne]
  have hlaw_q := hasLaw_inverseRegularizedGamma_uniform hM_pos
    ⟨aemeasurable_id, Measure.map_id⟩
  have hmeas_inv : Measurable fun x : ℝ ↦ x⁻¹ := measurable_inv
  have hq_int_eq : ∫ u, (TauCeti.inverseRegularizedGamma M u)⁻¹
      ∂(TauCeti.Probability.uniformMeasure 0 1) =
      ∫ x, x⁻¹ ∂ProbabilityTheory.gammaMeasure M 1 :=
    hlaw_q.integral_comp hmeas_inv.aestronglyMeasurable
  have hq_integrable := integrableOn_inv_inverseRegularizedGamma hM
  have hgrid := integral_shiftedGrid_average hn hq_integrable
  have hconst : ∫ u, shiftedGridUnbiasedEstimator k n M u
      ∂(TauCeti.Probability.uniformMeasure 0 1) =
      ((k : ℝ) - 1) * ∫ u, (1 / (n : ℝ)) *
        ∑ i ∈ Finset.range n,
          (TauCeti.inverseRegularizedGamma M (shiftedGridPoint n i u))⁻¹
        ∂(TauCeti.Probability.uniformMeasure 0 1) := by
    have heq : (fun u ↦ shiftedGridUnbiasedEstimator k n M u) =
        fun u ↦ ((k : ℝ) - 1) * ((1 / (n : ℝ)) *
          ∑ i ∈ Finset.range n,
            (TauCeti.inverseRegularizedGamma M (shiftedGridPoint n i u))⁻¹) := by
      ext u
      simp only [shiftedGridUnbiasedEstimator_def, mul_assoc]
    rw [heq, MeasureTheory.integral_const_mul]
  rw [hconst, hgrid, hq_int_eq, hinv_int, div_eq_mul_inv]

/-- **Exact Unbiasedness of `p̂_unb` (`arXiv:2210.12861v1`, eq. (24))**: For `k ≥ 2`, `n ≥ 1`, and
`0 < p ≤ 1`, averaging the conditional expectation `𝔼[p̂_unb | M = m]` against `M ~ NegBin(k, p)`
yields `p`:
`∑_{m=0}^∞ ℙ(M = m) 𝔼[p̂_unb | M = m] = p`. -/
theorem unbiased_shiftedGridUnbiasedEstimator {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∑' m : ℕ, (shiftedNegBinMeasure k p).real {m} *
      (∫ u, shiftedGridUnbiasedEstimator k n m u
        ∂(TauCeti.Probability.uniformMeasure 0 1)) = p := by
  have : IsProbabilityMeasure (shiftedNegBinMeasure k p) :=
    isProbabilityMeasure_shiftedNegBinMeasure hp hp1
  have hzero_lt (m : ℕ) (hm : m < k) :
      (shiftedNegBinMeasure k p).real {m} *
        (∫ u, shiftedGridUnbiasedEstimator k n m u
          ∂(TauCeti.Probability.uniformMeasure 0 1)) = 0 := by
    rw [shiftedNegBinMeasure_real_singleton_of_lt hm p, zero_mul]
  have hbinom_term (r : ℕ) :
      (shiftedNegBinMeasure k p).real {r + k} *
        (∫ u, shiftedGridUnbiasedEstimator k n (r + k) u
          ∂(TauCeti.Probability.uniformMeasure 0 1)) =
      p * (shiftedNegBinMeasure (k - 1) p).real {r + (k - 1)} := by
    have hm2 : (2 : ℝ) ≤ ((r + k : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r + k by omega)
    rw [← Nat.cast_add, integral_shiftedGridUnbiasedEstimator_given_M hn hm2,
      shiftedNegBinMeasure_real_singleton_add hp hp1,
      shiftedNegBinMeasure_real_singleton_add hp hp1]
    have hsub_rk : (((r + k : ℕ) : ℝ) - 1) = ((r + k - 1 : ℕ) : ℝ) := by
      have : 1 ≤ r + k := by omega
      rw [Nat.cast_sub this]
      ring
    have hk_sub : ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      ring
    have hsub_idx : r + (k - 1) - 1 = r + k - 2 := by omega
    rw [hsub_rk, hk_sub, hsub_idx]
    have hid : (Nat.choose (r + k - 1) r : ℝ) * ((k - 1 : ℕ) : ℝ) =
        ((r + k - 1 : ℕ) : ℝ) * (Nat.choose (r + k - 2) r : ℝ) := by
      have hnat : (r + k - 1).choose r * (k - 1) = (r + k - 1) * (r + k - 2).choose r := by
        have hch1 := Nat.choose_mul_factorial_mul_factorial (show r ≤ r + k - 1 by omega)
        have hch2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ r + k - 2 by omega)
        have hs1 : r + k - 1 - r = k - 1 := by omega
        have hs2 : r + k - 2 - r = k - 2 := by omega
        rw [hs1] at hch1
        rw [hs2] at hch2
        have hfac_k : (k - 1).factorial = (k - 1) * (k - 2).factorial := by
          cases hkm : k - 1 with
          | zero => omega
          | succ m =>
            have hm_eq : m = k - 2 := by omega
            subst hm_eq
            simp [Nat.factorial_succ]
        have hfac_rk : (r + k - 1).factorial = (r + k - 1) * (r + k - 2).factorial := by
          cases hrkm : r + k - 1 with
          | zero => omega
          | succ m =>
            have hm_eq : m = r + k - 2 := by omega
            subst hm_eq
            simp [Nat.factorial_succ]
        have hpos_cancel : 0 < r.factorial * (k - 2).factorial :=
          Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (k - 2))
        refine Nat.mul_right_cancel hpos_cancel ?_
        calc (r + k - 1).choose r * (k - 1) * (r.factorial * (k - 2).factorial)
            = (r + k - 1).choose r * r.factorial * ((k - 1) * (k - 2).factorial) := by ring
          _ = (r + k - 1).choose r * r.factorial * (k - 1).factorial := by rw [← hfac_k]
          _ = (r + k - 1).factorial := hch1
          _ = (r + k - 1) * (r + k - 2).factorial := hfac_rk
          _ = (r + k - 1) * ((r + k - 2).choose r * r.factorial * (k - 2).factorial) := by
              rw [← hch2]
          _ = (r + k - 1) * (r + k - 2).choose r * (r.factorial * (k - 2).factorial) := by ring
      exact_mod_cast hnat
    have hden_ne : ((r + k - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < r + k - 1 := by omega
      exact Nat.cast_ne_zero.mpr this.ne'
    have hp_pow : p ^ k = p * p ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    calc (Nat.choose (r + k - 1) r : ℝ) * p ^ k * (1 - p) ^ r *
          (((k - 1 : ℕ) : ℝ) / ((r + k - 1 : ℕ) : ℝ))
        = ((Nat.choose (r + k - 1) r : ℝ) * ((k - 1 : ℕ) : ℝ)) *
            p ^ k * (1 - p) ^ r / ((r + k - 1 : ℕ) : ℝ) := by ring
      _ = (((r + k - 1 : ℕ) : ℝ) * (Nat.choose (r + k - 2) r : ℝ)) *
            p ^ k * (1 - p) ^ r / ((r + k - 1 : ℕ) : ℝ) := by rw [hid]
      _ = (Nat.choose (r + k - 2) r : ℝ) * p ^ k * (1 - p) ^ r := by
          field_simp [hden_ne]
      _ = p * ((Nat.choose (r + k - 2) r : ℝ) * p ^ (k - 1) * (1 - p) ^ r) := by
          rw [hp_pow]
          ring
  have : IsProbabilityMeasure (shiftedNegBinMeasure (k - 1) p) :=
    isProbabilityMeasure_shiftedNegBinMeasure hp hp1
  have hsum_all_k1_enn : (∑' m : ℕ, (shiftedNegBinMeasure (k - 1) p) {m}) = 1 := by
    rw [← measure_iUnion (fun m₁ m₂ hne ↦ by simp [hne]) fun _ ↦ measurableSet_singleton _,
      (by ext m; simp : (⋃ m : ℕ, ({m} : Set ℕ)) = univ), measure_univ]
  have hsumm_all_k1 : Summable fun m : ℕ ↦ (shiftedNegBinMeasure (k - 1) p).real {m} :=
    ENNReal.summable_toReal (hsum_all_k1_enn ▸ ENNReal.one_ne_top)
  have hsum_all_k1 : (∑' m : ℕ, (shiftedNegBinMeasure (k - 1) p).real {m}) = 1 := by
    change (∑' m : ℕ, ((shiftedNegBinMeasure (k - 1) p) {m}).toReal) = 1
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _), hsum_all_k1_enn,
      ENNReal.toReal_one]
  have hsum_k1 : (∑' r : ℕ, (shiftedNegBinMeasure (k - 1) p).real {r + (k - 1)}) = 1 := by
    have hsplit_k1 := Summable.sum_add_tsum_nat_add (k - 1) hsumm_all_k1
    rw [Finset.sum_eq_zero fun m hm ↦
        shiftedNegBinMeasure_real_singleton_of_lt (Finset.mem_range.mp hm) p,
      zero_add, hsum_all_k1] at hsplit_k1
    exact hsplit_k1
  have hsumm_k1 : Summable fun r : ℕ ↦ (shiftedNegBinMeasure (k - 1) p).real {r + (k - 1)} :=
    (summable_nat_add_iff (k - 1)).mpr hsumm_all_k1
  have hsplit : (∑' m : ℕ, (shiftedNegBinMeasure k p).real {m} *
      (∫ u, shiftedGridUnbiasedEstimator k n m u ∂(TauCeti.Probability.uniformMeasure 0 1))) =
      ∑' r : ℕ, (shiftedNegBinMeasure k p).real {r + k} *
        (∫ u, shiftedGridUnbiasedEstimator k n (r + k) u
          ∂(TauCeti.Probability.uniformMeasure 0 1)) := by
    have hsumm : Summable fun m : ℕ ↦ (shiftedNegBinMeasure k p).real {m} *
        (∫ u, shiftedGridUnbiasedEstimator k n m u
          ∂(TauCeti.Probability.uniformMeasure 0 1)) := by
      have heq_f : (fun m : ℕ ↦ (shiftedNegBinMeasure k p).real {m} *
          (∫ u, shiftedGridUnbiasedEstimator k n m u
            ∂(TauCeti.Probability.uniformMeasure 0 1))) =
          fun m : ℕ ↦ if m < k then 0 else
            p * (shiftedNegBinMeasure (k - 1) p).real {m - k + (k - 1)} := by
        ext m
        split_ifs with hm
        · exact hzero_lt m hm
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hm)
          simpa [Nat.cast_add] using hbinom_term r
      rw [heq_f]
      refine Summable.of_nonneg_of_le (fun m ↦ by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg hp.le MeasureTheory.measureReal_nonneg)
        (fun m ↦ ?_)
        ((summable_nat_add_iff k (f := fun m ↦
          p * (shiftedNegBinMeasure (k - 1) p).real {m - k + (k - 1)})).mp
          (by simpa using hsumm_k1.mul_left p))
      split_ifs with hm
      · exact mul_nonneg hp.le MeasureTheory.measureReal_nonneg
      · exact le_rfl
    rw [← Summable.sum_add_tsum_nat_add k hsumm,
      Finset.sum_eq_zero fun m hm ↦ hzero_lt m (Finset.mem_range.mp hm), zero_add]
    congr 1 with r
    simp [Nat.cast_add]
  rw [hsplit]
  simp_rw [hbinom_term]
  rw [tsum_mul_left, hsum_k1, mul_one]

/-- **Random-variable unbiasedness of `p̂_unb` (`arXiv:2210.12861v1`, eq. (24))**: For `k ≥ 2`,
`n ≥ 1`, `0 < p ≤ 1`, and independent random variables `M ~ NegBin(k, p)` and
`U ~ Unif([0, 1])` on a probability space `(Ω, P)`,
`𝔼[shiftedGridUnbiasedEstimator k n M U] = p`. -/
theorem integral_shiftedGridUnbiasedEstimator_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℕ} {U : Ω → ℝ}
    {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hM : HasLaw M (shiftedNegBinMeasure k p) P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hMU : IndepFun M U P) :
    ∫ ω, shiftedGridUnbiasedEstimator k n (M ω) (U ω) ∂P = p := by
  set μ : Measure ℕ := shiftedNegBinMeasure k p
  set ν : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have : IsProbabilityMeasure μ := isProbabilityMeasure_shiftedNegBinMeasure hp hp1
  have : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hjoint : HasLaw (fun ω ↦ (M ω, U ω)) (μ.prod ν) P :=
    (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hM hU).mp hMU
  let f : ℕ × ℝ → ℝ := fun q ↦ shiftedGridUnbiasedEstimator k n (q.1 : ℝ) q.2
  have hf_meas : Measurable f := by
    have heq : f = fun q : ℕ × ℝ ↦ ((k : ℝ) - 1) * (1 / (n : ℝ)) *
        ∑ i ∈ Finset.range n,
          (TauCeti.inverseRegularizedGamma (q.1 : ℝ)
            (Int.fract (((i : ℝ) + q.2) / (n : ℝ))))⁻¹ := by
      ext q
      simp only [f, shiftedGridUnbiasedEstimator_def, shiftedGridPoint_def]
    rw [heq]
    refine Measurable.mul measurable_const (Finset.measurable_sum _ fun i _ ↦ ?_)
    let g : ℕ × ℝ → ℝ × ℝ := fun q ↦ ((q.1 : ℝ), Int.fract (((i : ℝ) + q.2) / (n : ℝ)))
    have hg : Measurable g := Measurable.prodMk
      ((measurable_of_countable (fun m : ℕ ↦ (m : ℝ))).comp measurable_fst)
      (Measurable.fract ((measurable_const.add measurable_snd).div_const _))
    exact (TauCeti.measurable_inverseRegularizedGamma.comp hg).inv
  have hf_nonneg : ∀ q : ℕ × ℝ, 0 ≤ f q := by
    intro q
    simp only [f, shiftedGridUnbiasedEstimator_def]
    have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    refine mul_nonneg (mul_nonneg hk1 (by positivity))
      (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (TauCeti.inverseRegularizedGamma_nonneg _ _))
  have hae_ge : ∀ᵐ m ∂μ, k ≤ m := by
    rw [ae_iff, show {m : ℕ | ¬ k ≤ m} = ⋃ m ∈ Finset.range k, ({m} : Set ℕ) by ext m; simp]
    rw [measure_biUnion_finset (fun m₁ _ m₂ _ hne ↦ by simp [hne])
      fun _ _ ↦ measurableSet_singleton _]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hreal := shiftedNegBinMeasure_real_singleton_of_lt (Finset.mem_range.mp hm) p
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
    exact hreal.resolve_right (measure_ne_top μ _)
  have hf_prod : Integrable f (μ.prod ν) := by
    rw [MeasureTheory.integrable_prod_iff hf_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae_ge] with m hm
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans hk hm)
      exact integrable_shiftedGridUnbiasedEstimator_given_M hn hm2
    · have hG_meas : AEStronglyMeasurable (fun m : ℕ ↦ ∫ u, ‖f (m, u)‖ ∂ν) μ :=
        (measurable_of_countable _).aestronglyMeasurable
      refine Integrable.of_bound hG_meas 1 ?_
      filter_upwards [hae_ge] with m hm
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans hk hm)
      have hnorm_eq : (fun u ↦ ‖f (m, u)‖) = fun u ↦ f (m, u) := by
        ext u
        exact Real.norm_of_nonneg (hf_nonneg (m, u))
      rw [hnorm_eq, integral_shiftedGridUnbiasedEstimator_given_M hn hm2]
      have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      rw [Real.norm_of_nonneg (div_nonneg hk1 (by linarith)), div_le_one (by linarith)]
      have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
  have hcomp : ∫ ω, shiftedGridUnbiasedEstimator k n (M ω) (U ω) ∂P = ∫ q, f q ∂(μ.prod ν) :=
    hjoint.integral_comp hf_meas.aestronglyMeasurable
  rw [hcomp, MeasureTheory.integral_prod f hf_prod,
    MeasureTheory.integral_countable hf_prod.integral_prod_left]
  simp only [smul_eq_mul]
  exact unbiased_shiftedGridUnbiasedEstimator hk hn hp hp1

/-- Non-vacuity witness for `integral_shiftedGridUnbiasedEstimator_eq` on the canonical product
probability space `(shiftedNegBinMeasure k p).prod (TauCeti.Probability.uniformMeasure 0 1)`. -/
theorem exists_shiftedGridUnbiasedEstimator_witness {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (M : Ω → ℕ) (U : Ω → ℝ),
      HasLaw M (shiftedNegBinMeasure k p) P ∧
      HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P ∧
      IndepFun M U P ∧
      ∫ ω, shiftedGridUnbiasedEstimator k n (M ω) (U ω) ∂P = p := by
  have : IsProbabilityMeasure (shiftedNegBinMeasure k p) :=
    isProbabilityMeasure_shiftedNegBinMeasure hp hp1
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  let P : Measure (ℕ × ℝ) :=
    (shiftedNegBinMeasure k p).prod (TauCeti.Probability.uniformMeasure 0 1)
  have hfst : HasLaw Prod.fst (shiftedNegBinMeasure k p) P :=
    MeasureTheory.measurePreserving_fst.hasLaw
  have hsnd : HasLaw Prod.snd (TauCeti.Probability.uniformMeasure 0 1) P :=
    MeasureTheory.measurePreserving_snd.hasLaw
  have hindep : IndepFun Prod.fst Prod.snd P :=
    (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
  exact ⟨ℕ × ℝ, inferInstance, P, inferInstance, Prod.fst, Prod.snd, hfst, hsnd, hindep,
    integral_shiftedGridUnbiasedEstimator_eq hk hn hp hp1 hfst hsnd hindep⟩

/-! ### Ratio `r = p̂_unb / p̂_b` and Quantile Concentration Bound -/

/-- Exact ratio identity (`arXiv:2210.12861v1`, eq. (25)): for `k ≥ 2`,
`p̂_unb / p̂_b = M * (1 / n) * ∑_{i=0}^{n-1} 1 / F⁻¹_{[G | M]}(U_i)`. -/
theorem shiftedGridUnbiasedEstimator_div_gbasEstimator {k n : ℕ} (hk : 2 ≤ k) {M : ℝ}
    (hM : 0 < M) (u : ℝ) :
    shiftedGridUnbiasedEstimator k n M u / gbasEstimator k M =
      unbiasedToBiasedRatio n M u := by
  have hk_ne : ((k : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  simp only [shiftedGridUnbiasedEstimator_def, gbasEstimator_def, unbiasedToBiasedRatio_def]
  field_simp [hk_ne, hM.ne']

/-- For `M > 0` and `n ≥ 1`, the ratio `u ↦ r(u) = p̂_unb(u) / p̂_b` is strictly decreasing on
`(0, 1)`. -/
theorem strictAntiOn_unbiasedToBiasedRatio {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : 0 < M) :
    StrictAntiOn (unbiasedToBiasedRatio n M) (Ioo 0 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  intro u₁ hu₁ u₂ hu₂ hlt
  simp only [unbiasedToBiasedRatio_def]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos hM (one_div_pos.mpr hn_pos))
  refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun i hi ↦ ?_
  have hi_lt : i < n := Finset.mem_range.mp hi
  rw [shiftedGridPoint_eq_div hn hi_lt hu₁.1.le hu₁.2,
    shiftedGridPoint_eq_div hn hi_lt hu₂.1.le hu₂.2]
  have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hp₁_mem : ((i : ℝ) + u₁) / (n : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by linarith [hu₁.1]) hn_pos, ?_⟩
    rw [div_lt_one hn_pos]
    have : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi_lt
    linarith [hu₁.2]
  have hp₂_mem : ((i : ℝ) + u₂) / (n : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by linarith [hu₂.1]) hn_pos, ?_⟩
    rw [div_lt_one hn_pos]
    have : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi_lt
    linarith [hu₂.2]
  have hp_lt : ((i : ℝ) + u₁) / (n : ℝ) < ((i : ℝ) + u₂) / (n : ℝ) :=
    div_lt_div_of_pos_right (by linarith) hn_pos
  have hq_pos := TauCeti.inverseRegularizedGamma_pos hM hp₁_mem
  have hq_lt := TauCeti.strictMonoOn_inverseRegularizedGamma hM hp₁_mem hp₂_mem hp_lt
  exact inv_strictAnti₀ hq_pos hq_lt

/-- Endpoint relative error bound (`arXiv:2210.12861v1`, §3.1): for `u ∈ [δ₁ / 2, 1 - δ₁ / 2]`,
`|r(u) - 1| ≤ max |r(δ₁ / 2) - 1| |r(1 - δ₁ / 2) - 1|`. -/
theorem unbiasedToBiasedRatio_rel_error_le_endpoints {n : ℕ} (hn : 1 ≤ n) {M δ₁ u : ℝ}
    (hM : 0 < M) (hδ0 : 0 < δ₁) (hδ1 : δ₁ < 1)
    (hu_lo : δ₁ / 2 ≤ u) (hu_hi : u ≤ 1 - δ₁ / 2) :
    |unbiasedToBiasedRatio n M u - 1| ≤
      max |unbiasedToBiasedRatio n M (δ₁ / 2) - 1|
        |unbiasedToBiasedRatio n M (1 - δ₁ / 2) - 1| := by
  have hanti := strictAntiOn_unbiasedToBiasedRatio hn hM
  have h_lo_mem : δ₁ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h_hi_mem : 1 - δ₁ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu_mem : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h_le_lo : unbiasedToBiasedRatio n M u ≤ unbiasedToBiasedRatio n M (δ₁ / 2) :=
    hanti.antitoneOn h_lo_mem hu_mem hu_lo
  have h_ge_hi : unbiasedToBiasedRatio n M (1 - δ₁ / 2) ≤ unbiasedToBiasedRatio n M u :=
    hanti.antitoneOn hu_mem h_hi_mem hu_hi
  rw [abs_le]
  constructor
  · have h1 := (abs_le.mp (le_max_right
      |unbiasedToBiasedRatio n M (δ₁ / 2) - 1|
      |unbiasedToBiasedRatio n M (1 - δ₁ / 2) - 1|)).1
    linarith
  · have h2 := (abs_le.mp (le_max_left
      |unbiasedToBiasedRatio n M (δ₁ / 2) - 1|
      |unbiasedToBiasedRatio n M (1 - δ₁ / 2) - 1|)).2
    linarith

/-- Quantile concentration guarantee for `r = p̂_unb / p̂_b` (`arXiv:2210.12861v1`, §3.1 &
Table 2): for `U ~ Unif([0, 1])` and `δ₁ ∈ (0, 1)`,
`ℙ(|r(U) - 1| ≤ max(|r(δ₁ / 2) - 1|, |r(1 - δ₁ / 2) - 1|)) ≥ 1 - δ₁`. -/
theorem prob_unbiasedToBiasedRatio_rel_error_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ}
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    {n : ℕ} (hn : 1 ≤ n) {M δ₁ : ℝ} (hM : 0 < M) (hδ0 : 0 < δ₁) (hδ1 : δ₁ < 1) :
    1 - δ₁ ≤ P.real {ω | |unbiasedToBiasedRatio n M (U ω) - 1| ≤
      max |unbiasedToBiasedRatio n M (δ₁ / 2) - 1|
        |unbiasedToBiasedRatio n M (1 - δ₁ / 2) - 1|} := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hsub : (U ⁻¹' Icc (δ₁ / 2) (1 - δ₁ / 2)) ⊆
      {ω | |unbiasedToBiasedRatio n M (U ω) - 1| ≤
        max |unbiasedToBiasedRatio n M (δ₁ / 2) - 1|
          |unbiasedToBiasedRatio n M (1 - δ₁ / 2) - 1|} := by
    intro ω hω
    simp only [mem_preimage, mem_Icc, mem_ofPred_eq] at hω ⊢
    exact unbiasedToBiasedRatio_rel_error_le_endpoints hn hM hδ0 hδ1 hω.1 hω.2
  have hmeas_icc : MeasurableSet (Icc (δ₁ / 2) (1 - δ₁ / 2)) := measurableSet_Icc
  have hprob_icc : P.real (U ⁻¹' Icc (δ₁ / 2) (1 - δ₁ / 2)) = 1 - δ₁ := by
    rw [Measure.real, ← Measure.map_apply_of_aemeasurable hU.aemeasurable hmeas_icc, hU.map_eq,
      TauCeti.Probability.uniformMeasure_apply]
    have hinter : Icc (δ₁ / 2) (1 - δ₁ / 2) ∩ Ioc (0 : ℝ) 1 = Icc (δ₁ / 2) (1 - δ₁ / 2) := by
      ext x
      simp only [mem_inter_iff, mem_Icc, mem_Ioc]
      constructor
      · exact fun h ↦ h.1
      · intro hx
        exact ⟨hx, ⟨by linarith, by linarith⟩⟩
    rw [hinter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  calc 1 - δ₁ = P.real (U ⁻¹' Icc (δ₁ / 2) (1 - δ₁ / 2)) := hprob_icc.symm
    _ ≤ P.real {ω | |unbiasedToBiasedRatio n M (U ω) - 1| ≤
          max |unbiasedToBiasedRatio n M (δ₁ / 2) - 1|
            |unbiasedToBiasedRatio n M (1 - δ₁ / 2) - 1|} := measureReal_mono hsub

end Papers.arxiv_2210_12861

end
