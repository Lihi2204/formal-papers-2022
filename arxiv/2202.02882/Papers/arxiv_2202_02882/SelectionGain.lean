module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Seifi, Amir K. Khandani, "Diversity
   Multiplexing Trade-off and Selection Gain in Media-Based Modulation", arXiv:2202.02882 (v1),
   https://arxiv.org/abs/2202.02882. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2202_02882.Defs
public import TauCeti.Probability.Distributions.ChiSquared.Basic
import Mathlib.Probability.Moments.Basic
import Papers.arxiv_2202_02882.CodedDMT
import Papers.arxiv_2202_02882.HypergeomPEP
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Moments.Determinacy
import TauCeti.Probability.Moments.Pi

/-!
# Selection Gain and Constellation Pruning in Media-Based Modulation

This module formalizes the constellation pruning probabilities, expected pruned and surviving
constellation counts, additional RF mirror overhead, non-central chi-squared mixture expansion
of the conditional pairwise error probability, exact and approximate truncated high-SNR
conditional error integrals, and the asymptotic derivation of the selection coding gain $\gamma_c$
for SIMO Media-Based Modulation (MBM) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_02882.chiSquaredTailProb` and
  `Papers.arxiv_2202_02882.chiSquaredTailProb_eq_regularizedUpperGamma`: survival function
  $1 - F(x; n) = Q(n/2, x/2)$ of the chi-squared distribution with $n$ degrees of freedom.
- `Papers.arxiv_2202_02882.hasLaw_norm_sq_div_snr_mbmPoint`,
  `Papers.arxiv_2202_02882.prob_mbmPoint_energy_lt`, and
  `Papers.arxiv_2202_02882.prob_mbmPoint_energy_ge`: chi-squared law of normalized MBM vector
  energy and exact pruning/survival probabilities.
- `Papers.arxiv_2202_02882.expectedRemovedPoints`,
  `Papers.arxiv_2202_02882.expectedRemainingPoints`,
  `Papers.arxiv_2202_02882.expected_card_removed_eq`, and
  `Papers.arxiv_2202_02882.expected_card_remaining_eq`: expected pruned and surviving
  constellation sizes under `mbmEnsembleMeasure`.
- `Papers.arxiv_2202_02882.additionalRFMirrors`,
  `Papers.arxiv_2202_02882.two_rpow_additionalRFMirrors_mul_remaining`, and
  `Papers.arxiv_2202_02882.additionalRFMirrors_pos`: average additional RF mirrors
  $\delta = -\log_2(1 - F(nE; n))$ required to preserve transmission rate.
- `Papers.arxiv_2202_02882.errata_item2_and_eq421_counterexample` and
  `Papers.arxiv_2202_02882.errata_eq425_counterexample`: explicit counterexamples refuting the
  swapped CDF/tail formulas in Item (2) / equation `(421)` and the sign omission in `(425)`.
- `Papers.arxiv_2202_02882.noncentralChiSquaredMixturePEP`,
  `Papers.arxiv_2202_02882.noncentralChiSquaredMixturePEP_eq_hypergeom_series`, and
  `Papers.arxiv_2202_02882.conditional_awgn_pe_given_vector_eq_mixture`: Poisson-mixture
  representation of the conditional pairwise error probability given a constellation vector of
  normalized energy $\lambda$.
- `Papers.arxiv_2202_02882.highSNRConditionalPEApprox`,
  `Papers.arxiv_2202_02882.truncatedConditionalPEApprox_eq`,
  `Papers.arxiv_2202_02882.selectionCodingGain`, and
  `Papers.arxiv_2202_02882.selectionCodingGain_snr_scaling`: truncated high-SNR conditional
  error approximation and selection coding gain $\gamma_c$.
- `Papers.arxiv_2202_02882.truncatedConditionalPE`,
  `Papers.arxiv_2202_02882.truncatedConditionalPE_eq_inv_tailProb_mul`,
  `Papers.arxiv_2202_02882.tendsto_rpow_mul_noncentralChiSquaredMixturePEP`,
  `Papers.arxiv_2202_02882.tendsto_rpow_mul_truncatedConditionalPE`,
  `Papers.arxiv_2202_02882.tendsto_truncatedConditionalPE_div_zero`, and
  `Papers.arxiv_2202_02882.tendsto_truncatedConditionalPE_div_selectionCodingGain`: exact
  truncated conditional pairwise error probability $P_e(E)$ and its rigorous high-SNR asymptotic
  connection to `selectionCodingGain`.

## Source correspondence

- `DMT_arxiv.tex` (`arXiv:2202.02882v1`):
  - Section 1.2 (`Selection Gain`, lines 70–75) and Section 6 (,
    lines 338–368, Figures , ):
    - `\eqref{eq:coding_gain}` (line 361): `selectionCodingGain`, `selectionCodingGain_gt_one`,
      `tendsto_truncatedConditionalPE_div_zero`,
      `tendsto_truncatedConditionalPE_div_selectionCodingGain`.
    - Item (2) and $\delta$ (lines 364–368): `expectedRemovedPoints`, `expectedRemainingPoints`,
      `additionalRFMirrors`.
  - Appendix A (, lines 371–426):
    - `\eqref{eq:x_given}` and `(384)` (lines 377–384): `noncentralChiSquaredMixturePEP`,
      `conditional_awgn_pe_given_vector_eq_mixture`.
    - Equations `(389)`–`(398)` (lines 389–398):
      `noncentralChiSquaredMixturePEP_eq_hypergeom_series`, `highSNRConditionalPEApprox`,
      `tendsto_rpow_mul_noncentralChiSquaredMixturePEP`.
    - Equations `(403)`–`(411)` (lines 403–411): `truncatedConditionalPE`,
      `truncatedConditionalPE_eq_inv_tailProb_mul`, `truncatedConditionalPEApprox_eq`,
      `tendsto_rpow_mul_truncatedConditionalPE`.
    - Equations `(412)`–`(416)` (lines 412–416): `selectionCodingGain_snr_scaling`,
      `tendsto_truncatedConditionalPE_div_zero`,
      `tendsto_truncatedConditionalPE_div_selectionCodingGain`.
    - Equations `(421)` and `(425)` (lines 421–425): `expected_card_remaining_eq`,
      `two_rpow_additionalRFMirrors_mul_remaining`.

## Formalization Notes

See `README.md#formalization-notes` for full details on two discrepancies in Section 6 and
Appendix A:
1. Item (2) (line 364) writes $M(1 - F(nE; n))$ for the expected number of *removed* points
   (where points with energy $< nE$ are removed), and equation `(421)` (line 421) writes
   $M' = M F(nE; n)$ for the expected number of *remaining* points; the two expressions are
   swapped (`errata_item2_and_eq421_counterexample`).
2. Line 368 and equation `(425)` (line 425) write $\delta = \log_2(1 - F(nE; n)) \le 0$ instead
   of $\delta = -\log_2(1 - F(nE; n)) \ge 0$ (`errata_eq425_counterexample`).
-/

public section

namespace Papers.arxiv_2202_02882

open scoped NNReal ENNReal Nat Topology
open Filter Finset MeasureTheory ProbabilityTheory Set

/-! ### Chi-Squared Tail Probability and Constellation Pruning Counts -/

/-- Survival (complementary cumulative distribution) function $1 - F(x; n)$ of a chi-squared
random variable with $n$ degrees of freedom. -/
noncomputable def chiSquaredTailProb (n : ℕ) (x : ℝ) : ℝ :=
  1 - cdf (TauCeti.Probability.chiSquaredMeasure n) x

theorem chiSquaredTailProb_def (n : ℕ) (x : ℝ) :
    chiSquaredTailProb n x = 1 - cdf (TauCeti.Probability.chiSquaredMeasure n) x := by
  unfold chiSquaredTailProb; rfl

/-- For $n \ge 1$, the chi-squared tail probability equals the regularized upper incomplete
Gamma function $Q(n/2, x/2) = \Gamma(n/2, x/2) / \Gamma(n/2)$. -/
theorem chiSquaredTailProb_eq_regularizedUpperGamma {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    chiSquaredTailProb n x = Real.regularizedUpperGamma ((n : ℝ) / 2) (x / 2) := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [chiSquaredTailProb_def, TauCeti.Probability.cdf_chiSquaredMeasure_eq hk x,
    Real.regularizedUpperGamma_eq_one_sub (half_pos hk) (x / 2)]

theorem chiSquaredTailProb_pos {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    0 < chiSquaredTailProb n x := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [chiSquaredTailProb_eq_regularizedUpperGamma hn x]
  exact Real.regularizedUpperGamma_pos (half_pos hk) (x / 2)

theorem chiSquaredTailProb_nonneg (n : ℕ) (x : ℝ) :
    0 ≤ chiSquaredTailProb n x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [chiSquaredTailProb_def, Nat.cast_zero, TauCeti.Probability.cdf_chiSquaredMeasure_zero]
    split_ifs <;> norm_num
  · exact (chiSquaredTailProb_pos hn x).le

theorem chiSquaredTailProb_lt_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    chiSquaredTailProb n x < 1 := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [chiSquaredTailProb_eq_regularizedUpperGamma hn x]
  exact Real.regularizedUpperGamma_lt_one (half_pos hk) (half_pos hx)

private lemma measurable_norm_sq_div_snr (n : ℕ) (snr : ℝ≥0) :
    Measurable (fun h : Fin n → ℝ ↦ ‖WithLp.toLp 2 h‖ ^ 2 / (snr : ℝ)) := by
  have hnorm_eq : (fun h : Fin n → ℝ ↦ ‖WithLp.toLp 2 h‖ ^ 2 / (snr : ℝ)) =
      fun h : Fin n → ℝ ↦ (∑ d : Fin n, h d ^ 2) / (snr : ℝ) := by
    ext h
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq]
  fun_prop

/-- Under `mbmPointMeasure n snr` with $\mathsf{snr} > 0$, the normalized vector energy
$\lVert \mathbf{h} \rVert^2 / \mathsf{snr}$ follows the chi-squared distribution with $n$ degrees of
freedom. -/
theorem hasLaw_norm_sq_div_snr_mbmPoint {n : ℕ} {snr : ℝ≥0} (hsnr : 0 < snr) :
    HasLaw (fun h : Fin n → ℝ ↦ ‖WithLp.toLp 2 h‖ ^ 2 / (snr : ℝ))
      (TauCeti.Probability.chiSquaredMeasure n) (mbmPointMeasure n snr) := by
  have hsnr_pos : (0 : ℝ) < (snr : ℝ) := NNReal.coe_pos.mpr hsnr
  have hmeas_sum : Measurable (fun h : Fin n → ℝ ↦ ∑ d : Fin n, h d ^ 2) := by
    fun_prop
  have hdiv_meas : Measurable (fun y : ℝ ↦ y / (snr : ℝ)) := measurable_id.div_const (snr : ℝ)
  have hmul_meas : Measurable (fun y : ℝ ↦ (snr : ℝ) * y) := measurable_const.mul measurable_id
  have hnorm_eq : (fun h : Fin n → ℝ ↦ ‖WithLp.toLp 2 h‖ ^ 2 / (snr : ℝ)) =
      (fun y : ℝ ↦ y / (snr : ℝ)) ∘ (fun h : Fin n → ℝ ↦ ∑ d : Fin n, h d ^ 2) := by
    ext h
    simp only [Function.comp_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  refine ⟨(measurable_norm_sq_div_snr n snr).aemeasurable, ?_⟩
  rw [hnorm_eq, ← Measure.map_map hdiv_meas hmeas_sum, mbmPointMeasure_def,
    TauCeti.Probability.map_sum_sq_pi_gaussianReal snr, Fintype.card_fin,
    Measure.map_map hdiv_meas hmul_meas]
  have hid : ((fun y : ℝ ↦ y / (snr : ℝ)) ∘ fun y : ℝ ↦ (snr : ℝ) * y) = id := by
    ext y
    simp only [Function.comp_apply, id_eq]
    exact mul_div_cancel_left₀ y hsnr_pos.ne'
  rw [hid, Measure.map_id]

/-- Probability that an MBM constellation vector has normalized energy strictly less than $nE$. -/
theorem prob_mbmPoint_energy_lt {n : ℕ} (hn : 1 ≤ n) {snr : ℝ≥0} (hsnr : 0 < snr) (E : ℝ) :
    (mbmPointMeasure n snr).real
      {h : Fin n → ℝ | ‖WithLp.toLp 2 h‖ ^ 2 / (snr : ℝ) < (n : ℝ) * E} =
      cdf (TauCeti.Probability.chiSquaredMeasure n) ((n : ℝ) * E) := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlaw := hasLaw_norm_sq_div_snr_mbmPoint (n := n) hsnr
  have hpre : {h : Fin n → ℝ | ‖WithLp.toLp 2 h‖ ^ 2 / (snr : ℝ) < (n : ℝ) * E} =
      (fun h : Fin n → ℝ ↦ ‖WithLp.toLp 2 h‖ ^ 2 / (snr : ℝ)) ⁻¹' Iio ((n : ℝ) * E) := rfl
  rw [hpre, Measure.real_def,
    ← Measure.map_apply (measurable_norm_sq_div_snr n snr) measurableSet_Iio, hlaw.map_eq]
  have hsing : TauCeti.Probability.chiSquaredMeasure n {((n : ℝ) * E)} = 0 :=
    TauCeti.Probability.chiSquaredMeasure_singleton hk ((n : ℝ) * E)
  have hiic : TauCeti.Probability.chiSquaredMeasure n (Iio ((n : ℝ) * E)) =
      TauCeti.Probability.chiSquaredMeasure n (Iic ((n : ℝ) * E)) := by
    have hunion : Iio ((n : ℝ) * E) ∪ {((n : ℝ) * E)} = Iic ((n : ℝ) * E) := Iio_union_right
    rw [← hunion,
      measure_union (Set.disjoint_singleton_right.mpr (Set.notMem_Iio.mpr le_rfl))
        (measurableSet_singleton _),
      hsing, add_zero]
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure n) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
  rw [hiic, cdf_eq_real, Measure.real_def]

/-- Probability that an MBM constellation vector survives pruning (normalized energy $\ge nE$). -/
theorem prob_mbmPoint_energy_ge {n : ℕ} (hn : 1 ≤ n) {snr : ℝ≥0} (hsnr : 0 < snr) (E : ℝ) :
    (mbmPointMeasure n snr).real
      {h : Fin n → ℝ | (n : ℝ) * E ≤ ‖WithLp.toLp 2 h‖ ^ 2 / (snr : ℝ)} =
      chiSquaredTailProb n ((n : ℝ) * E) := by
  let A : Set (Fin n → ℝ) := {h : Fin n → ℝ | ‖WithLp.toLp 2 h‖ ^ 2 / (snr : ℝ) < (n : ℝ) * E}
  have hmeas : MeasurableSet A :=
    measurableSet_lt (measurable_norm_sq_div_snr n snr) measurable_const
  have hcompl : {h : Fin n → ℝ | (n : ℝ) * E ≤ ‖WithLp.toLp 2 h‖ ^ 2 / (snr : ℝ)} = Aᶜ := by
    ext h; simp [A, not_lt]
  have hprob_compl : (mbmPointMeasure n snr).real Aᶜ = 1 - (mbmPointMeasure n snr).real A := by
    rw [Measure.real_def, Measure.real_def, measure_compl hmeas (measure_ne_top _ A), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [hcompl, hprob_compl, prob_mbmPoint_energy_lt hn hsnr E, chiSquaredTailProb_def]

/-- Expected number of low-energy points removed from an $M$-point constellation at normalized
threshold $nE$. -/
noncomputable def expectedRemovedPoints (M n : ℕ) (E : ℝ) : ℝ :=
  (M : ℝ) * cdf (TauCeti.Probability.chiSquaredMeasure n) ((n : ℝ) * E)

theorem expectedRemovedPoints_def (M n : ℕ) (E : ℝ) :
    expectedRemovedPoints M n E =
      (M : ℝ) * cdf (TauCeti.Probability.chiSquaredMeasure n) ((n : ℝ) * E) := by
  unfold expectedRemovedPoints; rfl

/-- Expected number of surviving points remaining in an $M$-point constellation at normalized
threshold $nE$. -/
noncomputable def expectedRemainingPoints (M n : ℕ) (E : ℝ) : ℝ :=
  (M : ℝ) * chiSquaredTailProb n ((n : ℝ) * E)

theorem expectedRemainingPoints_def (M n : ℕ) (E : ℝ) :
    expectedRemainingPoints M n E = (M : ℝ) * chiSquaredTailProb n ((n : ℝ) * E) := by
  unfold expectedRemainingPoints; rfl

theorem expectedRemovedPoints_add_expectedRemainingPoints (M n : ℕ) (E : ℝ) :
    expectedRemovedPoints M n E + expectedRemainingPoints M n E = (M : ℝ) := by
  rw [expectedRemovedPoints_def, expectedRemainingPoints_def, chiSquaredTailProb_def]
  ring

private lemma integrable_and_integral_sum_fin {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {M : ℕ} (f : Fin M → α → ℝ) (hf : ∀ m : Fin M, Integrable (f m) μ) :
    Integrable (fun x ↦ ∑ m : Fin M, f m x) μ ∧
      ∫ x, (∑ m : Fin M, f m x) ∂μ = ∑ m : Fin M, ∫ x, f m x ∂μ := by
  induction M with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun m ↦ f m.succ) (fun m ↦ hf m.succ)
    simp_rw [Fin.sum_univ_succ]
    exact ⟨(hf 0).add ih'.1, by rw [integral_add (hf 0) ih'.1, ih'.2]⟩

private lemma integral_sum_indicator_mbmEnsemble {M n : ℕ} (snr : ℝ≥0) {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) :
    ∫ h : Fin M → Fin n → ℝ,
      (∑ m : Fin M, (Function.eval m ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) h)
        ∂mbmEnsembleMeasure M n snr =
      (M : ℝ) * (mbmPointMeasure n snr).real S := by
  have hint : ∀ m : Fin M,
      Integrable ((Function.eval m ⁻¹' S).indicator fun _ : Fin M → Fin n → ℝ ↦ (1 : ℝ))
        (mbmEnsembleMeasure M n snr) := fun m ↦
    (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
      (hS.preimage (measurable_pi_apply m))
  rw [(integrable_and_integral_sum_fin (mbmEnsembleMeasure M n snr) _ hint).2]
  have heach : ∀ m : Fin M,
      ∫ h : Fin M → Fin n → ℝ,
        (Function.eval m ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) h ∂mbmEnsembleMeasure M n snr =
        (mbmPointMeasure n snr).real S := by
    intro m
    have hmp : MeasurePreserving (Function.eval m) (mbmEnsembleMeasure M n snr)
        (mbmPointMeasure n snr) := by
      rw [mbmEnsembleMeasure_def]
      exact measurePreserving_eval (fun _ : Fin M ↦ mbmPointMeasure n snr) m
    rw [integral_indicator (hS.preimage (measurable_pi_apply m)), setIntegral_const,
      smul_eq_mul, mul_one, hmp.measureReal_preimage hS.nullMeasurableSet]
  simp [heach]

/-- Under `mbmEnsembleMeasure M n snr`, the expected number of constellation points removed
for having normalized energy $< nE$ equals `expectedRemovedPoints M n E`. -/
theorem expected_card_removed_eq {M n : ℕ} (hn : 1 ≤ n) {snr : ℝ≥0} (hsnr : 0 < snr) (E : ℝ) :
    ∫ h : Fin M → Fin n → ℝ,
      ((@Finset.filter (Fin M)
        (fun m : Fin M ↦ ‖WithLp.toLp 2 (h m)‖ ^ 2 / (snr : ℝ) < (n : ℝ) * E)
        (Classical.decPred _) Finset.univ).card : ℝ)
        ∂mbmEnsembleMeasure M n snr =
      expectedRemovedPoints M n E := by
  classical
  let S : Set (Fin n → ℝ) := {v : Fin n → ℝ | ‖WithLp.toLp 2 v‖ ^ 2 / (snr : ℝ) < (n : ℝ) * E}
  have hS : MeasurableSet S :=
    measurableSet_lt (measurable_norm_sq_div_snr n snr) measurable_const
  have hcard : ∀ h : Fin M → Fin n → ℝ,
      ((@Finset.filter (Fin M)
        (fun m : Fin M ↦ ‖WithLp.toLp 2 (h m)‖ ^ 2 / (snr : ℝ) < (n : ℝ) * E)
        (Classical.decPred _) Finset.univ).card : ℝ) =
        ∑ m : Fin M, (Function.eval m ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) h := by
    intro h
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : ‖WithLp.toLp 2 (h m)‖ ^ 2 / (snr : ℝ) < (n : ℝ) * E <;> simp [S, hm]
  simp_rw [hcard]
  rw [integral_sum_indicator_mbmEnsemble snr hS, prob_mbmPoint_energy_lt hn hsnr E,
    expectedRemovedPoints_def]

/-- Under `mbmEnsembleMeasure M n snr`, the expected number of constellation points remaining
with normalized energy $\ge nE$ equals `expectedRemainingPoints M n E`. -/
theorem expected_card_remaining_eq {M n : ℕ} (hn : 1 ≤ n) {snr : ℝ≥0} (hsnr : 0 < snr) (E : ℝ) :
    ∫ h : Fin M → Fin n → ℝ,
      ((@Finset.filter (Fin M)
        (fun m : Fin M ↦ (n : ℝ) * E ≤ ‖WithLp.toLp 2 (h m)‖ ^ 2 / (snr : ℝ))
        (Classical.decPred _) Finset.univ).card : ℝ)
        ∂mbmEnsembleMeasure M n snr =
      expectedRemainingPoints M n E := by
  classical
  let S : Set (Fin n → ℝ) := {v : Fin n → ℝ | (n : ℝ) * E ≤ ‖WithLp.toLp 2 v‖ ^ 2 / (snr : ℝ)}
  have hS : MeasurableSet S :=
    measurableSet_le measurable_const (measurable_norm_sq_div_snr n snr)
  have hcard : ∀ h : Fin M → Fin n → ℝ,
      ((@Finset.filter (Fin M)
        (fun m : Fin M ↦ (n : ℝ) * E ≤ ‖WithLp.toLp 2 (h m)‖ ^ 2 / (snr : ℝ))
        (Classical.decPred _) Finset.univ).card : ℝ) =
        ∑ m : Fin M, (Function.eval m ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) h := by
    intro h
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : (n : ℝ) * E ≤ ‖WithLp.toLp 2 (h m)‖ ^ 2 / (snr : ℝ) <;> simp [S, hm]
  simp_rw [hcard]
  rw [integral_sum_indicator_mbmEnsemble snr hS, prob_mbmPoint_energy_ge hn hsnr E,
    expectedRemainingPoints_def]

/-! ### Additional RF Mirrors and Counterexamples to Swapped Formulas -/

/-- Average number of additional RF mirrors $\delta = -\log_2(1 - F(nE; n))$ required so that
expanding the pre-pruning constellation by $2^\delta$ leaves $M$ surviving points on average. -/
noncomputable def additionalRFMirrors (n : ℕ) (E : ℝ) : ℝ :=
  -Real.logb 2 (chiSquaredTailProb n ((n : ℝ) * E))

theorem additionalRFMirrors_def (n : ℕ) (E : ℝ) :
    additionalRFMirrors n E = -Real.logb 2 (chiSquaredTailProb n ((n : ℝ) * E)) := by
  unfold additionalRFMirrors; rfl

/-- Scaling the pre-pruning constellation size by $2^{\delta}$ restores the target average
surviving constellation size $M$. -/
theorem two_rpow_additionalRFMirrors_mul_remaining (M : ℕ) {n : ℕ} (hn : 1 ≤ n) (E : ℝ) :
    (2 : ℝ) ^ additionalRFMirrors n E * expectedRemainingPoints M n E = (M : ℝ) := by
  have hp : 0 < chiSquaredTailProb n ((n : ℝ) * E) := chiSquaredTailProb_pos hn _
  rw [additionalRFMirrors_def, expectedRemainingPoints_def, Real.rpow_neg zero_le_two,
    Real.rpow_logb zero_lt_two (by norm_num) hp]
  field_simp [hp.ne']

/-- For $n \ge 1$ and $E > 0$, pruning requires strictly positive additional RF mirrors
$\delta > 0$. -/
theorem additionalRFMirrors_pos {n : ℕ} (hn : 1 ≤ n) {E : ℝ} (hE : 0 < E) :
    0 < additionalRFMirrors n E := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp0 : 0 < chiSquaredTailProb n ((n : ℝ) * E) := chiSquaredTailProb_pos hn _
  have hp1 : chiSquaredTailProb n ((n : ℝ) * E) < 1 :=
    chiSquaredTailProb_lt_one hn (mul_pos hk hE)
  rw [additionalRFMirrors_def, neg_pos]
  exact Real.logb_neg (by norm_num : (1 : ℝ) < 2) hp0 hp1

private lemma cdf_chiSquaredTwo_four_log_two :
    cdf (TauCeti.Probability.chiSquaredMeasure 2) ((2 : ℕ) * (2 * Real.log 2)) = 3 / 4 := by
  have hk : (0 : ℝ) < 2 := by norm_num
  rw [TauCeti.Probability.cdf_chiSquaredMeasure_eq hk]
  have hcomp := Real.regularizedGamma_add_regularizedUpperGamma (half_pos hk)
    (((2 : ℕ) : ℝ) * (2 * Real.log 2) / 2)
  have hhalf : (2 : ℝ) / 2 = 1 := by norm_num
  have harg : ((2 : ℕ) : ℝ) * (2 * Real.log 2) / 2 = 2 * Real.log 2 := by norm_num
  rw [hhalf, harg, Real.regularizedUpperGamma_one_left (by positivity)] at hcomp
  have hexp : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by
    have h1 : -(2 * Real.log 2) = -Real.log 2 + -Real.log 2 := by ring
    rw [h1, Real.exp_add, Real.exp_neg, Real.exp_log zero_lt_two]
    norm_num
  rw [hhalf, harg]
  linarith

/-- **Counterexample to Item (2) and equation `(421)`**: for $n = 2$, $M = 8$, and $E = 2 \ln 2$,
$F(nE; n) = 3/4$, so on average $6$ points are removed and $2$ remain, refuting the paper's
swapped formulas $M(1 - F(nE; n)) = 2$ removed and $M F(nE; n) = 6$ remaining. -/
theorem errata_item2_and_eq421_counterexample :
    expectedRemovedPoints 8 2 (2 * Real.log 2) = 6 ∧
      (8 : ℝ) * (1 - cdf (TauCeti.Probability.chiSquaredMeasure 2) ((2 : ℕ) * (2 * Real.log 2))) =
        2 ∧
      expectedRemainingPoints 8 2 (2 * Real.log 2) = 2 ∧
      (8 : ℝ) * cdf (TauCeti.Probability.chiSquaredMeasure 2) ((2 : ℕ) * (2 * Real.log 2)) = 6 := by
  have hcdf_nat :
      cdf (TauCeti.Probability.chiSquaredMeasure ((2 : ℕ) : ℝ))
        (((2 : ℕ) : ℝ) * (2 * Real.log 2)) = 3 / 4 :=
    cdf_chiSquaredTwo_four_log_two
  have hcdf_real :
      cdf (TauCeti.Probability.chiSquaredMeasure (2 : ℝ))
        (((2 : ℕ) : ℝ) * (2 * Real.log 2)) = 3 / 4 :=
    cdf_chiSquaredTwo_four_log_two
  rw [expectedRemovedPoints_def, expectedRemainingPoints_def, chiSquaredTailProb_def,
    hcdf_nat, hcdf_real]
  norm_num

/-- **Counterexample to equation `(425)`**: for $n = 2$ and $E = 2 \ln 2$, the required
additional RF mirrors is $\delta = -\log_2(1 - F(nE; n)) = 2 > 0$, whereas equation `(425)` gives
$\log_2(1 - F(nE; n)) = -2 < 0$. -/
theorem errata_eq425_counterexample :
    additionalRFMirrors 2 (2 * Real.log 2) = 2 ∧
      Real.logb 2 (1 - cdf (TauCeti.Probability.chiSquaredMeasure 2) ((2 : ℕ) * (2 * Real.log 2))) =
        -2 := by
  have hcdf_nat :
      cdf (TauCeti.Probability.chiSquaredMeasure ((2 : ℕ) : ℝ))
        (((2 : ℕ) : ℝ) * (2 * Real.log 2)) = 3 / 4 :=
    cdf_chiSquaredTwo_four_log_two
  have hcdf_real :
      cdf (TauCeti.Probability.chiSquaredMeasure (2 : ℝ))
        (((2 : ℕ) : ℝ) * (2 * Real.log 2)) = 3 / 4 :=
    cdf_chiSquaredTwo_four_log_two
  have htail : chiSquaredTailProb 2 ((2 : ℕ) * (2 * Real.log 2)) = (2 : ℝ) ^ (-2 : ℝ) := by
    rw [chiSquaredTailProb_def, hcdf_nat]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [additionalRFMirrors_def, htail, Real.logb_rpow zero_lt_two (by norm_num)]
    norm_num
  · rw [hcdf_real]
    have h14 : (1 : ℝ) - 3 / 4 = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
    rw [h14, Real.logb_rpow zero_lt_two (by norm_num)]

/-! ### Conditional Pairwise Error Probability via Non-Central Chi-Squared Mixture -/

/-- Poisson-mixture representation (equation `(384)`) of the conditional pairwise error
probability $P_e(\lambda)$ given a transmitted constellation vector of normalized energy
$\lambda = \lVert \mathbf{x} \rVert^2$:
$$P_e(\lambda) = \sum_{i=0}^\infty \frac{(\lambda/2)^i}{i!} e^{-\lambda/2}
\int_0^\infty Q\!\left(\sqrt{\frac{\mathsf{snr}\, z}{4}}\right) f(z; n + 2i)\, \mathrm{d}z.$$ -/
noncomputable def noncentralChiSquaredMixturePEP (n : ℕ) (lam snr : ℝ) : ℝ :=
  ∑' i : ℕ, ((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2) *
    exactPEPIntegral (n + 2 * i) (snr / 2)

theorem noncentralChiSquaredMixturePEP_def (n : ℕ) (lam snr : ℝ) :
    noncentralChiSquaredMixturePEP n lam snr =
      ∑' i : ℕ, ((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2) *
        exactPEPIntegral (n + 2 * i) (snr / 2) := by
  unfold noncentralChiSquaredMixturePEP; rfl

theorem summable_noncentralChiSquaredMixturePEP (n : ℕ) (lam snr : ℝ) :
    Summable fun i : ℕ ↦
      ((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2) *
        exactPEPIntegral (n + 2 * i) (snr / 2) := by
  have hbase : Summable fun i : ℕ ↦
      (|lam / 2| ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2) :=
    (Real.summable_pow_div_factorial |lam / 2|).mul_right (Real.exp (-lam / 2))
  refine Summable.of_norm_bounded_eventually_nat hbase ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with i hi
  have hn1 : 1 ≤ n + 2 * i := by omega
  have hpep_nn : 0 ≤ exactPEPIntegral (n + 2 * i) (snr / 2) := exactPEPIntegral_nonneg _ _
  have hpep_le : exactPEPIntegral (n + 2 * i) (snr / 2) ≤ 1 := exactPEPIntegral_le_one hn1 _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, Nat.abs_cast,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg hpep_nn]
  have hw_nn : 0 ≤ (|lam / 2| ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2) := by positivity
  simpa using mul_le_mul_of_nonneg_left hpep_le hw_nn

theorem noncentralChiSquaredMixturePEP_nonneg {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (snr : ℝ) :
    0 ≤ noncentralChiSquaredMixturePEP n lam snr := by
  rw [noncentralChiSquaredMixturePEP_def]
  refine tsum_nonneg fun i ↦ ?_
  have hw : 0 ≤ ((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2) := by positivity
  exact mul_nonneg hw (exactPEPIntegral_nonneg _ _)

private lemma exactPEPIntegral_eq_hypergeom_closed {m : ℕ} (hm : 1 ≤ m) {snr : ℝ} (hsnr : 0 < snr) :
    exactPEPIntegral m snr =
      (Real.sqrt ((snr / 2) / Real.pi) /
          (2 * (1 + snr / 2) ^ (((m : ℝ) + 1) / 2))) *
        (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 2) / 2)) *
        ordinaryHypergeometric (1 : ℝ) (((m : ℝ) + 1) / 2) (((m : ℝ) + 2) / 2)
          (1 / (1 + snr / 2)) := by
  rw [exactPEPIntegral_eq_exactPEPHypergeom hm hsnr, exactPEPHypergeom_def, halfSnr_def]
  ring

/-- Gauss hypergeometric series expansion (equation `(389)`) of the conditional pairwise error
probability $P_e(\lambda)$. -/
theorem noncentralChiSquaredMixturePEP_eq_hypergeom_series {n : ℕ} (hn : 1 ≤ n)
    (lam : ℝ) {snr : ℝ} (hsnr : 0 < snr) :
    noncentralChiSquaredMixturePEP n lam snr =
      Real.exp (-lam / 2) *
        ∑' i : ℕ, ((lam / 2) ^ i / (i.factorial : ℝ)) *
          ((Real.sqrt (snr / (4 * Real.pi)) /
              (2 * (1 + snr / 4) ^ (((n : ℝ) + 2 * (i : ℝ) + 1) / 2))) *
            (Real.Gamma (((n : ℝ) + 2 * (i : ℝ) + 1) / 2) /
              Real.Gamma (((n : ℝ) + 2 * (i : ℝ) + 2) / 2)) *
            ordinaryHypergeometric (1 : ℝ) (((n : ℝ) + 2 * (i : ℝ) + 1) / 2)
              (((n : ℝ) + 2 * (i : ℝ) + 2) / 2) (1 / (1 + snr / 4))) := by
  rw [noncentralChiSquaredMixturePEP_def, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  have hn1 : 1 ≤ n + 2 * i := by omega
  rw [exactPEPIntegral_eq_hypergeom_closed hn1 (half_pos hsnr)]
  have hcast : ((n + 2 * i : ℕ) : ℝ) = (n : ℝ) + 2 * (i : ℝ) := by push_cast; ring
  have hsnr_pi : (snr / 2) / 2 / Real.pi = snr / (4 * Real.pi) := by ring
  have hsnr_4 : (snr / 2) / 2 = snr / 4 := by ring
  rw [hcast, hsnr_pi, hsnr_4]
  ring

private noncomputable def noncentralChiSquaredMixtureMeasure (n : ℕ) (lam : ℝ) : Measure ℝ :=
  Measure.sum fun i : ℕ ↦
    ENNReal.ofReal (((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2)) •
      TauCeti.Probability.chiSquaredMeasure (n + 2 * i)

private lemma isProbabilityMeasure_noncentralChiSquaredMixtureMeasure (n : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (noncentralChiSquaredMixtureMeasure n lam) := by
  refine ⟨?_⟩
  rw [noncentralChiSquaredMixtureMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have heach : ∀ i : ℕ,
      (ENNReal.ofReal (((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2)) •
        TauCeti.Probability.chiSquaredMeasure (n + 2 * i)) univ =
        ENNReal.ofReal (((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2)) := by
    intro i
    have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (n + 2 * i)) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by positivity)
    simp
  simp_rw [heach]
  have hsum : HasSum
      (fun i : ℕ ↦ ((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2)) 1 := by
    have h0 : HasSum (fun i : ℕ ↦ (lam / 2) ^ i / (i.factorial : ℝ)) (Real.exp (lam / 2)) := by
      have hs := (Real.summable_pow_div_factorial (lam / 2)).hasSum
      rwa [← congr_fun NormedSpace.exp_eq_tsum_div (lam / 2), ← Real.exp_eq_exp_ℝ] at hs
    have h1 := h0.mul_right (Real.exp (-lam / 2))
    have h2 : Real.exp (lam / 2) * Real.exp (-lam / 2) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 2
      ring
    rwa [h2] at h1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity) hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_one]

private lemma integrable_exp_noncentralChiSquaredMixtureMeasure {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun y : ℝ ↦ Real.exp (t * y)) (noncentralChiSquaredMixtureMeasure n lam) := by
  have ht2 : t < 2⁻¹ := by linarith
  have hb_pos : 0 < 1 - 2 * t := by linarith
  have hsum_terms : Summable fun i : ℕ ↦
      ((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2) *
        (1 - 2 * t) ^ (-(((n + 2 * i : ℕ) : ℝ) / 2)) := by
    have hrewrite : (fun i : ℕ ↦
        ((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2) *
          (1 - 2 * t) ^ (-(((n + 2 * i : ℕ) : ℝ) / 2))) =
        fun i : ℕ ↦
          ((1 - 2 * t) ^ (-(n : ℝ) / 2) * Real.exp (-lam / 2)) *
            (((lam / 2) / (1 - 2 * t)) ^ i / (i.factorial : ℝ)) := by
      ext i
      have hexp : -(((n + 2 * i : ℕ) : ℝ) / 2) = -(n : ℝ) / 2 + -(i : ℝ) := by
        push_cast; ring
      rw [hexp, Real.rpow_add hb_pos, Real.rpow_neg hb_pos.le, Real.rpow_natCast,
        div_pow (lam / 2) (1 - 2 * t) i, div_eq_mul_inv]
      ring
    rw [hrewrite]
    exact (Real.summable_pow_div_factorial ((lam / 2) / (1 - 2 * t))).mul_left _
  rw [noncentralChiSquaredMixtureMeasure]
  refine integrable_sum_measure (fun i ↦ ?_) ?_
  · have hk : (0 : ℝ) < (n + 2 * i : ℕ) := Nat.cast_pos.mpr (by omega)
    have hcast : ((n + 2 * i : ℕ) : ℝ) = (n : ℝ) + 2 * (i : ℝ) := by push_cast; ring
    have hint : Integrable (fun y : ℝ ↦ Real.exp (t * y))
        (TauCeti.Probability.chiSquaredMeasure (n + 2 * i)) := by
      change t ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure (n + 2 * i))
      rw [← hcast, TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hk]
      exact ht
    exact hint.smul_measure ENNReal.ofReal_lt_top.ne
  · have hnorm_eq : (fun i : ℕ ↦
        ∫ y : ℝ, ‖Real.exp (t * y)‖
          ∂(ENNReal.ofReal (((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2)) •
            TauCeti.Probability.chiSquaredMeasure (n + 2 * i))) =
        fun i : ℕ ↦
          ((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2) *
            (1 - 2 * t) ^ (-(((n + 2 * i : ℕ) : ℝ) / 2)) := by
      ext i
      simp_rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      have hmgf := TauCeti.Probability.mgf_id_chiSquaredMeasure
        (by positivity : (0 : ℝ) ≤ ((n + 2 * i : ℕ) : ℝ)) ht2
      have hcast : ((n + 2 * i : ℕ) : ℝ) = (n : ℝ) + 2 * (i : ℝ) := by push_cast; ring
      rw [mgf, hcast] at hmgf
      simp only [id_eq] at hmgf
      rw [hmgf, ← hcast]
    rw [hnorm_eq]
    exact hsum_terms

private lemma mgf_noncentralChiSquaredMixtureMeasure {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : t < 1 / 2) :
    mgf id (noncentralChiSquaredMixtureMeasure n lam) t =
      (1 - 2 * t) ^ (-(n : ℝ) / 2) * Real.exp (lam * t / (1 - 2 * t)) := by
  have ht2 : t < 2⁻¹ := by linarith
  have hb_pos : 0 < 1 - 2 * t := by linarith
  have hint : Integrable (fun y : ℝ ↦ Real.exp (t * id y))
      (noncentralChiSquaredMixtureMeasure n lam) :=
    integrable_exp_noncentralChiSquaredMixtureMeasure hn hlam ht
  rw [noncentralChiSquaredMixtureMeasure] at hint ⊢
  rw [mgf_sum_measure hint]
  have heach : ∀ i : ℕ,
      mgf id (ENNReal.ofReal (((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2)) •
        TauCeti.Probability.chiSquaredMeasure (n + 2 * i)) t =
        ((1 - 2 * t) ^ (-(n : ℝ) / 2) * Real.exp (-lam / 2)) *
          (((lam / 2) / (1 - 2 * t)) ^ i / (i.factorial : ℝ)) := by
    intro i
    rw [mgf, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have hmgf := TauCeti.Probability.mgf_id_chiSquaredMeasure
      (by positivity : (0 : ℝ) ≤ ((n + 2 * i : ℕ) : ℝ)) ht2
    have hcast : ((n + 2 * i : ℕ) : ℝ) = (n : ℝ) + 2 * (i : ℝ) := by push_cast; ring
    rw [mgf, hcast] at hmgf
    rw [hmgf, ← hcast]
    have hexp : -(((n + 2 * i : ℕ) : ℝ) / 2) = -(n : ℝ) / 2 + -(i : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_add hb_pos, Real.rpow_neg hb_pos.le, Real.rpow_natCast,
      div_pow (lam / 2) (1 - 2 * t) i, div_eq_mul_inv]
    ring
  simp_rw [heach]
  rw [tsum_mul_left, ← congr_fun NormedSpace.exp_eq_tsum_div ((lam / 2) / (1 - 2 * t)),
    ← Real.exp_eq_exp_ℝ]
  have hexp_comb : Real.exp (-lam / 2) * Real.exp ((lam / 2) / (1 - 2 * t)) =
      Real.exp (lam * t / (1 - 2 * t)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hb_pos.ne']
    ring
  calc (1 - 2 * t) ^ (-(n : ℝ) / 2) * Real.exp (-lam / 2) *
        Real.exp ((lam / 2) / (1 - 2 * t))
      = (1 - 2 * t) ^ (-(n : ℝ) / 2) *
          (Real.exp (-lam / 2) * Real.exp ((lam / 2) / (1 - 2 * t))) := by ring
    _ = (1 - 2 * t) ^ (-(n : ℝ) / 2) * Real.exp (lam * t / (1 - 2 * t)) := by rw [hexp_comb]

private lemma awgn_map_dist_sq_eq_mixture {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    (awgnMeasure n).map (fun z : Fin n → ℝ ↦ ∑ d : Fin n, (x.ofLp d - z d) ^ 2) =
      noncentralChiSquaredMixtureMeasure n (‖x‖ ^ 2) := by
  set lam : ℝ := ‖x‖ ^ 2
  have hlam : 0 ≤ lam := sq_nonneg _
  have : IsProbabilityMeasure (noncentralChiSquaredMixtureMeasure n lam) :=
    isProbabilityMeasure_noncentralChiSquaredMixtureMeasure n hlam
  have hmeas_sum : Measurable (fun z : Fin n → ℝ ↦ ∑ d : Fin n, (x.ofLp d - z d) ^ 2) := by
    fun_prop
  have h0_int :
      (0 : ℝ) ∈ interior (integrableExpSet id (noncentralChiSquaredMixtureMeasure n lam)) :=
    mem_interior.mpr ⟨Iio (1 / 2 : ℝ),
      fun t ht ↦ integrable_exp_noncentralChiSquaredMixtureMeasure hn hlam ht,
      isOpen_Iio, by norm_num⟩
  symm
  refine TauCeti.Measure.ext_of_mgf h0_int ?_
  filter_upwards [isOpen_Iio.mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with t (ht : t < 1 / 2)
  have ht2 : t < 2⁻¹ := by linarith
  have hb_pos : 0 < 1 - 2 * t := by linarith
  have haes_id : AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (t * id y))
      ((awgnMeasure n).map (fun z : Fin n → ℝ ↦ ∑ d : Fin n, (x.ofLp d - z d) ^ 2)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  rw [mgf_noncentralChiSquaredMixtureMeasure hn hlam ht, mgf_map hmeas_sum.aemeasurable haes_id]
  simp only [Function.id_comp]
  rw [awgnMeasure_def, TauCeti.mgf_sum_pi (fun d u ↦ (x.ofLp d - u) ^ 2) t]
  have hcoord : ∀ d : Fin n,
      mgf (fun u : ℝ ↦ (x.ofLp d - u) ^ 2) (gaussianReal 0 1) t =
        (1 - 2 * t) ^ (-(1 : ℝ) / 2) * Real.exp ((x.ofLp d) ^ 2 * t / (1 - 2 * t)) := by
    intro d
    have hshift : (gaussianReal 0 1).map (fun u : ℝ ↦ x.ofLp d - u) =
        gaussianReal (x.ofLp d) 1 := by
      simpa using gaussianReal_map_const_sub (μ := (0 : ℝ)) (v := 1) (x.ofLp d)
    have hsub_meas : Measurable (fun u : ℝ ↦ x.ofLp d - u) := measurable_const.sub measurable_id
    have haes_sq : AEStronglyMeasurable (fun v : ℝ ↦ Real.exp (t * v ^ 2))
        ((gaussianReal 0 1).map (fun u : ℝ ↦ x.ofLp d - u)) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).aestronglyMeasurable
    have hmgf_shift := mgf_map hsub_meas.aemeasurable haes_sq
    rw [hshift, TauCeti.Probability.mgf_sq_gaussianReal_one (x.ofLp d) ht2] at hmgf_shift
    simpa [Function.comp_def, neg_div] using hmgf_shift.symm
  simp_rw [hcoord, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hprod_pow : (∏ _d : Fin n, (1 - 2 * t) ^ (-(1 : ℝ) / 2)) =
      (1 - 2 * t) ^ (-(n : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]
    congr 1; ring
  have hsum_lam : (∑ d : Fin n, (x.ofLp d) ^ 2 * t / (1 - 2 * t)) = lam * t / (1 - 2 * t) := by
    rw [← Finset.sum_div, ← Finset.sum_mul]
    have hnorm_sq : ∑ d : Fin n, (x.ofLp d) ^ 2 = lam := by
      simp [lam, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq]
  rw [hprod_pow, hsum_lam]

/-- **Conditional pairwise error probability given a fixed constellation vector** (equations
`(377)` and `(384)`): for $n \ge 1$, $\mathsf{snr} > 0$, and $\mathbf{x} \in \mathbb{R}^n$ with
$\lambda = \lVert \mathbf{x} \rVert^2$,
$$\mathbb{E}_{\mathbf{z} \sim \mathcal{N}(0, I_n)}\!\left[
Q\!\left(\sqrt{\frac{\mathsf{snr}}{4}}\, \lVert \mathbf{x} - \mathbf{z} \rVert\right)\right] =
P_e(\lambda).$$ -/
theorem conditional_awgn_pe_given_vector_eq_mixture {n : ℕ} (hn : 1 ≤ n)
    {snr : ℝ} (hsnr : 0 < snr) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ z : Fin n → ℝ, gaussianQ (Real.sqrt (snr / 4) * ‖x - WithLp.toLp 2 z‖) ∂awgnMeasure n =
      noncentralChiSquaredMixturePEP n (‖x‖ ^ 2) snr := by
  set lam : ℝ := ‖x‖ ^ 2
  have hlam : 0 ≤ lam := sq_nonneg _
  have : IsProbabilityMeasure (noncentralChiSquaredMixtureMeasure n lam) :=
    isProbabilityMeasure_noncentralChiSquaredMixtureMeasure n hlam
  have hrew : (fun z : Fin n → ℝ ↦ gaussianQ (Real.sqrt (snr / 4) * ‖x - WithLp.toLp 2 z‖)) =
      fun z : Fin n → ℝ ↦
        gaussianQ (Real.sqrt ((snr / 2) * (∑ d : Fin n, (x.ofLp d - z d) ^ 2) / 2)) := by
    ext z
    congr 1
    have hnorm_eq : ‖x - WithLp.toLp 2 z‖ =
        Real.sqrt (∑ d : Fin n, (x.ofLp d - z d) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
    have hsnr_eq : (snr / 2) * (∑ d : Fin n, (x.ofLp d - z d) ^ 2) / 2 =
        (snr / 4) * (∑ d : Fin n, (x.ofLp d - z d) ^ 2) := by ring
    rw [hnorm_eq, hsnr_eq, Real.sqrt_mul (by positivity)]
  have hmeas_sum : Measurable (fun z : Fin n → ℝ ↦ ∑ d : Fin n, (x.ofLp d - z d) ^ 2) := by
    fun_prop
  have hcont_q : Continuous (fun y : ℝ ↦ gaussianQ (Real.sqrt ((snr / 2) * y / 2))) :=
    continuous_gaussianQ.comp
      (Real.continuous_sqrt.comp ((continuous_const.mul continuous_id).div_const 2))
  rw [hrew, ← integral_map hmeas_sum.aemeasurable hcont_q.aestronglyMeasurable,
    awgn_map_dist_sq_eq_mixture hn x, noncentralChiSquaredMixtureMeasure]
  have hint_mix : Integrable (fun y : ℝ ↦ gaussianQ (Real.sqrt ((snr / 2) * y / 2)))
      (Measure.sum fun i : ℕ ↦
        ENNReal.ofReal (((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2)) •
          TauCeti.Probability.chiSquaredMeasure (n + 2 * i)) := by
    rw [← noncentralChiSquaredMixtureMeasure]
    refine Integrable.of_bound hcont_q.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (gaussianQ_nonneg _)]
    exact (gaussianQ_lt_one _).le
  rw [integral_sum_measure hint_mix, noncentralChiSquaredMixturePEP_def]
  refine tsum_congr fun i ↦ ?_
  have hcast : ((n + 2 * i : ℕ) : ℝ) = (n : ℝ) + 2 * (i : ℝ) := by push_cast; ring
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, ← hcast,
    exactPEPIntegral_eq_integral_chiSquaredMeasure (by omega : 1 ≤ n + 2 * i) (snr / 2)]

/-! ### High-SNR Conditional Error Approximation and Selection Coding Gain $\gamma_c$ -/

/-- High-SNR asymptotic approximation (equation `(398)`) of the conditional pairwise error
probability given normalized constellation point energy $\lambda$:
$$P_e(\lambda) \approx \frac{1}{\sqrt{2 \pi n}} e^{-\lambda / 2}
\left(1 + \frac{\mathsf{snr}}{4}\right)^{-n / 2}.$$ -/
noncomputable def highSNRConditionalPEApprox (n : ℕ) (lam snr : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * (n : ℝ))) * Real.exp (-lam / 2) *
    (1 + snr / 4) ^ (-(n : ℝ) / 2)

theorem highSNRConditionalPEApprox_def (n : ℕ) (lam snr : ℝ) :
    highSNRConditionalPEApprox n lam snr =
      (1 / Real.sqrt (2 * Real.pi * (n : ℝ))) * Real.exp (-lam / 2) *
        (1 + snr / 4) ^ (-(n : ℝ) / 2) := by
  unfold highSNRConditionalPEApprox; rfl

/-- Exact evaluation (equations `(404)`–`(411)`) of the truncated conditional expectation
$\mathbb{E}[P_e^{\mathrm{approx}}(\lambda) \mid \lambda \ge nE]$ over the chi-squared energy
distribution. -/
theorem truncatedConditionalPEApprox_eq {n : ℕ} (hn : 1 ≤ n) {E : ℝ}
    (hE : 0 < E) (snr : ℝ) :
    (Real.Gamma ((n : ℝ) / 2) / Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2)) *
      ∫ lam in Ioi ((n : ℝ) * E),
        highSNRConditionalPEApprox n lam snr * TauCeti.Probability.chiSquaredPDFReal n lam =
      (Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E) /
        ((2 : ℝ) ^ ((n : ℝ) / 2) *
          Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2))) *
        (1 / Real.sqrt (2 * Real.pi * (n : ℝ))) * (1 + snr / 4) ^ (-(n : ℝ) / 2) := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnE_pos : 0 < (n : ℝ) * E := mul_pos hk hE
  have hgamma_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hk)).ne'
  have h2pow_ne : (2 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  set C : ℝ := (1 / Real.sqrt (2 * Real.pi * (n : ℝ))) * (1 + snr / 4) ^ (-(n : ℝ) / 2) /
    ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2))
  have hcongr : EqOn
      (fun lam : ℝ ↦
        highSNRConditionalPEApprox n lam snr * TauCeti.Probability.chiSquaredPDFReal n lam)
      (fun lam : ℝ ↦ C * (lam ^ ((n : ℝ) / 2 - 1) * Real.exp (-(1 * lam))))
      (Ioi ((n : ℝ) * E)) := by
    intro lam hlam
    dsimp only
    have hlam_pos : 0 < lam := hnE_pos.trans (Set.mem_Ioi.mp hlam)
    rw [highSNRConditionalPEApprox_def, TauCeti.Probability.chiSquaredPDFReal_of_nonneg hlam_pos.le]
    have hexp : Real.exp (-lam / 2) * Real.exp (-lam / 2) = Real.exp (-(1 * lam)) := by
      rw [← Real.exp_add]
      congr 1; ring
    simp only [C]
    calc (1 / Real.sqrt (2 * Real.pi * (n : ℝ))) * Real.exp (-lam / 2) *
          (1 + snr / 4) ^ (-(n : ℝ) / 2) *
          (lam ^ ((n : ℝ) / 2 - 1) * Real.exp (-lam / 2) /
            ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)))
        = ((1 / Real.sqrt (2 * Real.pi * (n : ℝ))) * (1 + snr / 4) ^ (-(n : ℝ) / 2) /
            ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2))) *
            (lam ^ ((n : ℝ) / 2 - 1) * (Real.exp (-lam / 2) * Real.exp (-lam / 2))) := by ring
      _ = ((1 / Real.sqrt (2 * Real.pi * (n : ℝ))) * (1 + snr / 4) ^ (-(n : ℝ) / 2) /
            ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2))) *
            (lam ^ ((n : ℝ) / 2 - 1) * Real.exp (-(1 * lam))) := by rw [hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_Ioi_rpow_mul_exp_neg_mul ((n : ℝ) / 2) zero_lt_one hnE_pos.le,
    Real.one_rpow, one_mul, one_mul]
  simp only [C]
  field_simp [hgamma_ne, h2pow_ne]

/-- Selection coding gain $\gamma_c$ (equations `(361)` and `(416)`) achieved by pruning MBM
constellation points with normalized energy below $nE$:
$$\gamma_c = \left(\frac{\Gamma\!\left(\frac{n}{2}, \frac{n}{2} E\right)}
{\Gamma\!\left(\frac{n}{2}, n E\right)}\right)^{2 / n}.$$ -/
noncomputable def selectionCodingGain (n : ℕ) (E : ℝ) : ℝ :=
  (Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2) /
    Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E)) ^ ((2 : ℝ) / (n : ℝ))

theorem selectionCodingGain_def (n : ℕ) (E : ℝ) :
    selectionCodingGain n E =
      (Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2) /
        Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E)) ^ ((2 : ℝ) / (n : ℝ)) := by
  unfold selectionCodingGain; rfl

@[simp]
theorem selectionCodingGain_zero (n : ℕ) : selectionCodingGain n 0 = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [selectionCodingGain_def]
  · have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hg : 0 < Real.upperIncompleteGamma ((n : ℝ) / 2) 0 :=
      Real.upperIncompleteGamma_pos (half_pos hk) 0
    rw [selectionCodingGain_def, mul_zero, zero_div, div_self hg.ne', Real.one_rpow]

/-- Whenever $n \ge 1$ and $E > 0$, the selection coding gain satisfies $\gamma_c > 1$. -/
theorem selectionCodingGain_gt_one {n : ℕ} (hn : 1 ≤ n) {E : ℝ} (hE : 0 < E) :
    1 < selectionCodingGain n E := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlt : (n : ℝ) * E / 2 < (n : ℝ) * E := half_lt_self (mul_pos hk hE)
  have hnum_gt : Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E) <
      Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2) :=
    Real.strictAntiOn_upperIncompleteGamma (half_pos hk)
      (by positivity : 0 ≤ (n : ℝ) * E / 2) (by positivity : 0 ≤ (n : ℝ) * E) hlt
  have hden_pos : 0 < Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E) :=
    Real.upperIncompleteGamma_pos (half_pos hk) _
  rw [selectionCodingGain_def]
  exact Real.one_lt_rpow ((one_lt_div hden_pos).mpr hnum_gt) (by positivity)

/-- Raising the selection coding gain $\gamma_c$ to the power $n/2$ yields the incomplete Gamma
ratio $\Gamma(n/2, nE/2) / \Gamma(n/2, nE)$. -/
theorem selectionCodingGain_rpow_half_dim {n : ℕ} (hn : 1 ≤ n) (E : ℝ) :
    selectionCodingGain n E ^ ((n : ℝ) / 2) =
      Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2) /
        Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E) := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hratio_nn : 0 ≤ Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2) /
      Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E) :=
    div_nonneg (Real.upperIncompleteGamma_nonneg _ _) (Real.upperIncompleteGamma_nonneg _ _)
  rw [selectionCodingGain_def, ← Real.rpow_mul hratio_nn]
  have hexp : (2 : ℝ) / (n : ℝ) * ((n : ℝ) / 2) = 1 := by
    field_simp [hk.ne']
  rw [hexp, Real.rpow_one]

/-- **SNR reduction identity for the selection coding gain** (equations `(412)`–`(416)`):
reducing the operating SNR from $\mathsf{snr}$ to $\mathsf{snr} / \gamma_c$ leaves the
high-SNR truncated conditional pairwise error expression invariant. -/
theorem selectionCodingGain_snr_scaling {n : ℕ} (hn : 1 ≤ n) (E : ℝ) {snr : ℝ}
    (hsnr : 0 < snr) :
    (Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E) /
      Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2)) *
      (1 / Real.sqrt (2 * Real.pi * (n : ℝ))) *
      ((snr / selectionCodingGain n E) / 2) ^ (-(n : ℝ) / 2) =
      (1 / Real.sqrt (2 * Real.pi * (n : ℝ))) * (snr / 2) ^ (-(n : ℝ) / 2) := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnum_pos : 0 < Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2) :=
    Real.upperIncompleteGamma_pos (half_pos hk) _
  have hden_pos : 0 < Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E) :=
    Real.upperIncompleteGamma_pos (half_pos hk) _
  have hgc_pos : 0 < selectionCodingGain n E := by
    rw [selectionCodingGain_def]
    exact Real.rpow_pos_of_pos (div_pos hnum_pos hden_pos) _
  have hdiv_eq : (snr / selectionCodingGain n E) / 2 =
      (snr / 2) * (selectionCodingGain n E)⁻¹ := by ring
  have hpow_eq : ((snr / 2) * (selectionCodingGain n E)⁻¹) ^ (-(n : ℝ) / 2) =
      (snr / 2) ^ (-(n : ℝ) / 2) * selectionCodingGain n E ^ ((n : ℝ) / 2) := by
    rw [Real.mul_rpow (half_pos hsnr).le (inv_nonneg.mpr hgc_pos.le),
      Real.inv_rpow hgc_pos.le, neg_div, Real.rpow_neg hgc_pos.le, inv_inv]
  rw [hdiv_eq, hpow_eq, selectionCodingGain_rpow_half_dim hn E]
  have hcancel :
      (Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E) /
        Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2)) *
      (Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2) /
        Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E)) = 1 := by
    field_simp [hnum_pos.ne', hden_pos.ne']
  calc (Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E) /
          Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2)) *
        (1 / Real.sqrt (2 * Real.pi * (n : ℝ))) *
        ((snr / 2) ^ (-(n : ℝ) / 2) *
          (Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2) /
            Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E)))
      = ((Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E) /
            Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2)) *
          (Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2) /
            Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E))) *
          ((1 / Real.sqrt (2 * Real.pi * (n : ℝ))) * (snr / 2) ^ (-(n : ℝ) / 2)) := by ring
    _ = (1 / Real.sqrt (2 * Real.pi * (n : ℝ))) * (snr / 2) ^ (-(n : ℝ) / 2) := by
        rw [hcancel, one_mul]

/-! ### Exact Truncated Conditional Error Probability and High-SNR Selection Coding Gain -/

/-- Exact truncated conditional pairwise error probability obtained by averaging the
non-central chi-squared mixture PEP `noncentralChiSquaredMixturePEP` over surviving constellation
energies $\lambda > nE$ conditioned on the survival event $\lambda \ge nE$. -/
noncomputable def truncatedConditionalPE (n : ℕ) (E snr : ℝ) : ℝ :=
  (Real.Gamma ((n : ℝ) / 2) / Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2)) *
    ∫ lam in Ioi ((n : ℝ) * E),
      noncentralChiSquaredMixturePEP n lam snr * TauCeti.Probability.chiSquaredPDFReal n lam

theorem truncatedConditionalPE_def (n : ℕ) (E snr : ℝ) :
    truncatedConditionalPE n E snr =
      (Real.Gamma ((n : ℝ) / 2) / Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2)) *
        ∫ lam in Ioi ((n : ℝ) * E),
          noncentralChiSquaredMixturePEP n lam snr *
            TauCeti.Probability.chiSquaredPDFReal n lam := by
  unfold truncatedConditionalPE; rfl

/-- For $n \ge 1$, the normalizing prefactor in `truncatedConditionalPE` equals the reciprocal of
the chi-squared survival probability `chiSquaredTailProb n (n * E)`. -/
theorem truncatedConditionalPE_eq_inv_tailProb_mul {n : ℕ} (hn : 1 ≤ n) (E snr : ℝ) :
    truncatedConditionalPE n E snr =
      (chiSquaredTailProb n ((n : ℝ) * E))⁻¹ *
        ∫ lam in Ioi ((n : ℝ) * E),
          noncentralChiSquaredMixturePEP n lam snr *
            TauCeti.Probability.chiSquaredPDFReal n lam := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [truncatedConditionalPE_def, chiSquaredTailProb_eq_regularizedUpperGamma hn,
    Real.regularizedUpperGamma_of_pos_left (half_pos hk), inv_div]

private lemma tendsto_rpow_mul_exactPEPIntegral {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun snr : ℝ ↦ (1 + snr / 4) ^ ((n : ℝ) / 2) * exactPEPIntegral n (snr / 2))
      atTop
      (𝓝 (Real.Gamma (((n : ℝ) + 1) / 2) /
        (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 2) / 2)))) := by
  set A : ℝ := Real.Gamma (((n : ℝ) + 1) / 2) /
    (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 2) / 2))
  have hlo : Tendsto (fun snr : ℝ ↦ A * Real.sqrt ((snr / 4) / (1 + snr / 4))) atTop (𝓝 A) := by
    have hinv : Tendsto (fun snr : ℝ ↦ (4 : ℝ) / snr) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hfrac : Tendsto (fun snr : ℝ ↦ (snr / 4) / (1 + snr / 4)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun snr : ℝ ↦ ((4 : ℝ) / snr + 1)⁻¹) atTop (𝓝 1) := by
        simpa using (hinv.add_const (1 : ℝ)).inv₀ (by norm_num)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
      have h1s : 1 + snr / 4 ≠ 0 := by positivity
      field_simp [hsnr.ne', h1s]
    simpa [Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1 |>.comp hfrac).const_mul A
  have hhi : Tendsto (fun snr : ℝ ↦
      A * (1 + ((n : ℝ) + 1) / (((n : ℝ) + 2) * (snr / 4)))) atTop (𝓝 A) := by
    have hden : Tendsto (fun snr : ℝ ↦ ((n : ℝ) + 2) * (snr / 4)) atTop atTop :=
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)).const_mul_atTop (by positivity)
    simpa using ((tendsto_const_nhds.div_atTop hden).const_add (1 : ℝ)).const_mul A
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
    have hc : 0 < snr / 4 := by linarith
    have h1c : 0 < 1 + snr / 4 := by linarith
    have hhalf : halfSnr (snr / 2) = snr / 4 := by rw [halfSnr_def]; ring
    have hlb := lowerBound_le_exactPEPHypergeom n hc
    rw [← hhalf, ← exactPEPIntegral_eq_exactPEPHypergeom hn (half_pos hsnr)] at hlb
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlb (Real.rpow_pos_of_pos h1c _).le)
    have hrpow_split : (1 + snr / 4) ^ (((n : ℝ) + 1) / 2) =
        (1 + snr / 4) ^ ((1 : ℝ) / 2) * (1 + snr / 4) ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_add h1c]; congr 1; ring
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hg2_ne : Real.Gamma (((n : ℝ) + 2) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have h1c_half_ne : Real.sqrt (1 + snr / 4) ≠ 0 := (Real.sqrt_pos.mpr h1c).ne'
    have h1c_n_ne : (1 + snr / 4) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1c _).ne'
    rw [hhalf, hrpow_split, ← Real.sqrt_eq_rpow, Real.sqrt_div hc.le, Real.sqrt_div hc.le]
    apply le_of_eq; simp only [A]; field_simp [hpi_ne, hg2_ne, h1c_half_ne, h1c_n_ne]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
    have h1c : 0 < 1 + snr / 4 := by linarith
    have hub := exactPEPIntegral_le_pepTightUpperBound hn (half_pos hsnr)
    rw [pepTightUpperBound_def, halfSnr_def, show snr / 2 / 2 = snr / 4 by ring] at hub
    refine le_trans (mul_le_mul_of_nonneg_left hub (Real.rpow_pos_of_pos h1c _).le) (le_of_eq ?_)
    have hcancel : (1 + snr / 4) ^ ((n : ℝ) / 2) * (1 + snr / 4) ^ (-(n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add h1c, show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    simp only [A]
    linear_combination
      (A * (1 + ((n : ℝ) + 1) / (((n : ℝ) + 2) * (snr / 4)))) * hcancel

private lemma mixtureTerm_mul_rpow_le {n : ℕ} (hn : 1 ≤ n) (i : ℕ) {lam snr : ℝ}
    (hlam : 0 ≤ lam) (hsnr : 4 ≤ snr) :
    (1 + snr / 4) ^ ((n : ℝ) / 2) *
        (((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2) *
          exactPEPIntegral (n + 2 * i) (snr / 2)) ≤
      2 * Real.exp (-lam / 2) * ((lam / (2 * (1 + snr / 4))) ^ i / (i.factorial : ℝ)) := by
  set m : ℕ := n + 2 * i
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hc1 : 1 ≤ snr / 4 := by linarith
  have h1c : 0 < 1 + snr / 4 := by linarith
  have hub := exactPEPIntegral_le_pepTightUpperBound hm (by linarith : 0 < snr / 2)
  rw [pepTightUpperBound_def, halfSnr_def, show snr / 2 / 2 = snr / 4 by ring] at hub
  have hAm_le : Real.Gamma (((m : ℝ) + 1) / 2) /
      (2 * Real.sqrt Real.pi * Real.Gamma (((m : ℝ) + 2) / 2)) ≤ 1 := by
    have hgam := gamma_add_half_div_gamma_add_one_le (half_pos hm_pos)
    rw [show (m : ℝ) / 2 + 1 / 2 = ((m : ℝ) + 1) / 2 by ring,
      show (m : ℝ) / 2 + 1 = ((m : ℝ) + 2) / 2 by ring] at hgam
    have hpi_pos : 0 < 2 * Real.sqrt Real.pi := by positivity
    have hsq : 1 ≤ (2 * Real.sqrt Real.pi * Real.sqrt ((m : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (half_pos hm_pos).le]
      have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      nlinarith [Real.two_le_pi]
    have hprod_ge : 1 ≤ 2 * Real.sqrt Real.pi * Real.sqrt ((m : ℝ) / 2) := by
      nlinarith [mul_nonneg hpi_pos.le (Real.sqrt_nonneg ((m : ℝ) / 2))]
    calc Real.Gamma (((m : ℝ) + 1) / 2) /
          (2 * Real.sqrt Real.pi * Real.Gamma (((m : ℝ) + 2) / 2))
        = (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 2) / 2)) /
            (2 * Real.sqrt Real.pi) := by ring
      _ ≤ (1 / Real.sqrt ((m : ℝ) / 2)) / (2 * Real.sqrt Real.pi) :=
          div_le_div_of_nonneg_right hgam hpi_pos.le
      _ = 1 / (2 * Real.sqrt Real.pi * Real.sqrt ((m : ℝ) / 2)) := by ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr hprod_ge
  have hfac_le : 1 + ((m : ℝ) + 1) / (((m : ℝ) + 2) * (snr / 4)) ≤ 2 := by
    have hdiv : ((m : ℝ) + 1) / (((m : ℝ) + 2) * (snr / 4)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by nlinarith)
    linarith
  have hpep_le : (1 + snr / 4) ^ ((n : ℝ) / 2) * exactPEPIntegral m (snr / 2) ≤
      2 * ((1 + snr / 4)⁻¹) ^ i := by
    have hstep : exactPEPIntegral m (snr / 2) ≤ 2 * (1 + snr / 4) ^ (-(m : ℝ) / 2) := by
      have hpow_nn : 0 ≤ (1 + snr / 4) ^ (-(m : ℝ) / 2) := (Real.rpow_pos_of_pos h1c _).le
      calc exactPEPIntegral m (snr / 2)
          ≤ 1 * (1 + snr / 4) ^ (-(m : ℝ) / 2) * 2 :=
            hub.trans (mul_le_mul (mul_le_mul_of_nonneg_right hAm_le hpow_nn) hfac_le
              (by positivity) (by positivity))
        _ = 2 * (1 + snr / 4) ^ (-(m : ℝ) / 2) := by ring
    refine (mul_le_mul_of_nonneg_left hstep (Real.rpow_pos_of_pos h1c _).le).trans (le_of_eq ?_)
    have hexp : (n : ℝ) / 2 + -(m : ℝ) / 2 = -(i : ℝ) := by simp only [m]; push_cast; ring
    rw [mul_left_comm, ← Real.rpow_add h1c, hexp, Real.rpow_neg h1c.le, Real.rpow_natCast, inv_pow]
  have hw : 0 ≤ ((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2) := by positivity
  have hr : (lam / 2) ^ i * ((1 + snr / 4)⁻¹) ^ i = (lam / (2 * (1 + snr / 4))) ^ i := by
    rw [← mul_pow]; congr 1; field_simp [h1c.ne']
  calc (1 + snr / 4) ^ ((n : ℝ) / 2) *
        (((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2) *
          exactPEPIntegral m (snr / 2))
      = (((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2)) *
          ((1 + snr / 4) ^ ((n : ℝ) / 2) * exactPEPIntegral m (snr / 2)) := by ring
    _ ≤ (((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2)) *
          (2 * ((1 + snr / 4)⁻¹) ^ i) := mul_le_mul_of_nonneg_left hpep_le hw
    _ = 2 * Real.exp (-lam / 2) *
          (((lam / 2) ^ i * ((1 + snr / 4)⁻¹) ^ i) / (i.factorial : ℝ)) := by ring
    _ = 2 * Real.exp (-lam / 2) * ((lam / (2 * (1 + snr / 4))) ^ i / (i.factorial : ℝ)) := by
        rw [hr]

private lemma rpow_mul_noncentralChiSquaredMixturePEP_le_two {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 ≤ lam) {snr : ℝ} (hsnr : 4 ≤ snr) :
    (1 + snr / 4) ^ ((n : ℝ) / 2) * noncentralChiSquaredMixturePEP n lam snr ≤ 2 := by
  have h1c : 0 < 1 + snr / 4 := by linarith
  rw [noncentralChiSquaredMixturePEP_def, ← tsum_mul_left]
  set r : ℝ := lam / (2 * (1 + snr / 4))
  have hsum_rhs : HasSum
      (fun i : ℕ ↦ 2 * Real.exp (-lam / 2) * (r ^ i / (i.factorial : ℝ)))
      (2 * Real.exp (-lam / 2) * Real.exp r) := by
    have h0 := (Real.summable_pow_div_factorial r).hasSum
    rw [← congr_fun NormedSpace.exp_eq_tsum_div r, ← Real.exp_eq_exp_ℝ] at h0
    exact h0.mul_left (2 * Real.exp (-lam / 2))
  have hsum_lhs := (summable_noncentralChiSquaredMixturePEP n lam snr).mul_left
    ((1 + snr / 4) ^ ((n : ℝ) / 2))
  calc ∑' i : ℕ, (1 + snr / 4) ^ ((n : ℝ) / 2) *
        (((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2) *
          exactPEPIntegral (n + 2 * i) (snr / 2))
      ≤ ∑' i : ℕ, 2 * Real.exp (-lam / 2) * (r ^ i / (i.factorial : ℝ)) :=
        hsum_lhs.tsum_le_tsum (fun i ↦ mixtureTerm_mul_rpow_le hn i hlam hsnr) hsum_rhs.summable
    _ = 2 * Real.exp (-lam / 2 + r) := by rw [hsum_rhs.tsum_eq, mul_assoc, ← Real.exp_add]
    _ ≤ 2 * Real.exp 0 := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two
        have hr_le : r ≤ lam / 2 :=
          (div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by nlinarith)
        linarith
    _ = 2 := by rw [Real.exp_zero, mul_one]

private lemma measurable_noncentralChiSquaredMixturePEP (n : ℕ) (snr : ℝ) :
    Measurable (fun lam : ℝ ↦ noncentralChiSquaredMixturePEP n lam snr) := by
  let S : ℕ → ℝ → ℝ := fun N lam ↦
    ∑ i ∈ Finset.range N, ((lam / 2) ^ i / (i.factorial : ℝ)) * Real.exp (-lam / 2) *
      exactPEPIntegral (n + 2 * i) (snr / 2)
  refine measurable_of_tendsto_metrizable (f := S)
    (fun N ↦ Finset.measurable_sum _ fun i _ ↦ by fun_prop) ?_
  rw [tendsto_pi_nhds]
  intro lam
  rw [noncentralChiSquaredMixturePEP_def]
  exact (summable_noncentralChiSquaredMixturePEP n lam snr).hasSum.tendsto_sum_nat

/-- **Exact pointwise high-SNR asymptotic limit of the conditional mixture PEP**: for every
dimension $n \ge 1$ and normalized constellation energy $\lambda \ge 0$, the $i = 0$ term of the
Poisson mixture dominates as $\mathsf{snr} \to \infty$, giving
$$\lim_{\mathsf{snr} \to \infty} \left(1 + \frac{\mathsf{snr}}{4}\right)^{n/2}
P_e(\lambda) = \frac{\Gamma\!\left(\frac{n+1}{2}\right)}
{2 \sqrt{\pi}\, \Gamma\!\left(\frac{n+2}{2}\right)}\, e^{-\lambda / 2}.$$ -/
theorem tendsto_rpow_mul_noncentralChiSquaredMixturePEP {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun snr : ℝ ↦
        (1 + snr / 4) ^ ((n : ℝ) / 2) * noncentralChiSquaredMixturePEP n lam snr)
      atTop
      (𝓝 ((Real.Gamma (((n : ℝ) + 1) / 2) /
          (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 2) / 2))) *
        Real.exp (-lam / 2))) := by
  let tail : ℝ → ℝ := fun snr ↦
    ∑' i : ℕ, (1 + snr / 4) ^ ((n : ℝ) / 2) *
      (((lam / 2) ^ (i + 1) / ((i + 1).factorial : ℝ)) * Real.exp (-lam / 2) *
        exactPEPIntegral (n + 2 * (i + 1)) (snr / 2))
  have hsplit : ∀ snr : ℝ,
      (1 + snr / 4) ^ ((n : ℝ) / 2) * noncentralChiSquaredMixturePEP n lam snr =
        ((1 + snr / 4) ^ ((n : ℝ) / 2) * exactPEPIntegral n (snr / 2)) * Real.exp (-lam / 2) +
          tail snr := by
    intro snr
    rw [noncentralChiSquaredMixturePEP_def, ← tsum_mul_left,
      ((summable_noncentralChiSquaredMixturePEP n lam snr).mul_left _).tsum_eq_zero_add]
    simp only [tail, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, mul_zero,
      add_zero]
    ring
  have hhead := (tendsto_rpow_mul_exactPEPIntegral hn).mul_const (Real.exp (-lam / 2))
  have htail_hi_lim : Tendsto (fun snr : ℝ ↦
      2 * Real.exp (-lam / 2) * (Real.exp (lam / (2 * (1 + snr / 4))) - 1)) atTop (𝓝 0) := by
    have hden : Tendsto (fun snr : ℝ ↦ 2 * (1 + snr / 4)) atTop atTop :=
      (tendsto_atTop_add_const_left atTop (1 : ℝ)
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))).const_mul_atTop zero_lt_two
    have hexp : Tendsto (fun snr : ℝ ↦ Real.exp (lam / (2 * (1 + snr / 4))) - 1) atTop (𝓝 0) := by
      simpa [Real.exp_zero] using
        (Real.continuous_exp.tendsto 0 |>.comp (tendsto_const_nhds.div_atTop hden)).sub_const 1
    simpa using hexp.const_mul (2 * Real.exp (-lam / 2))
  have htail : Tendsto tail atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail_hi_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with snr hsnr
      refine tsum_nonneg fun i ↦ mul_nonneg (Real.rpow_pos_of_pos (by linarith) _).le
        (mul_nonneg (by positivity) (exactPEPIntegral_nonneg _ _))
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with snr hsnr
      set r : ℝ := lam / (2 * (1 + snr / 4))
      have hsum_all : HasSum (fun i : ℕ ↦ r ^ i / (i.factorial : ℝ)) (Real.exp r) := by
        have h0 := (Real.summable_pow_div_factorial r).hasSum
        rwa [← congr_fun NormedSpace.exp_eq_tsum_div r, ← Real.exp_eq_exp_ℝ] at h0
      have hsum_shift : HasSum (fun i : ℕ ↦ r ^ (i + 1) / ((i + 1).factorial : ℝ))
          (Real.exp r - 1) := by
        have hsp := hsum_all.summable.tsum_eq_zero_add
        rw [hsum_all.tsum_eq] at hsp
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsp
        have htsum_eq : ∑' i : ℕ, r ^ (i + 1) / ((i + 1).factorial : ℝ) = Real.exp r - 1 := by
          linarith
        rw [← htsum_eq]
        exact ((summable_nat_add_iff 1).mpr hsum_all.summable).hasSum
      have hsum_rhs := hsum_shift.mul_left (2 * Real.exp (-lam / 2))
      have hsum_lhs := (summable_nat_add_iff 1).mpr
        ((summable_noncentralChiSquaredMixturePEP n lam snr).mul_left
          ((1 + snr / 4) ^ ((n : ℝ) / 2)))
      calc tail snr
          ≤ ∑' i : ℕ, 2 * Real.exp (-lam / 2) * (r ^ (i + 1) / ((i + 1).factorial : ℝ)) :=
            hsum_lhs.tsum_le_tsum (fun i ↦ mixtureTerm_mul_rpow_le hn (i + 1) hlam hsnr)
              hsum_rhs.summable
        _ = 2 * Real.exp (-lam / 2) * (Real.exp r - 1) := hsum_rhs.tsum_eq
  simp_rw [hsplit]
  simpa using hhead.add htail

/-- **High-SNR asymptotic evaluation of the exact truncated conditional pairwise error
probability**: for every dimension $n \ge 1$ and threshold $E \ge 0$, dominated convergence on
`truncatedConditionalPE n E snr` yields
$$\lim_{\mathsf{snr} \to \infty} \left(\frac{\mathsf{snr}}{2}\right)^{n/2}
P_e(E; \mathsf{snr}) =
\frac{\Gamma\!\left(\frac{n}{2}, n E\right)}{\Gamma\!\left(\frac{n}{2}, \frac{n}{2} E\right)}
\cdot \frac{\Gamma\!\left(\frac{n+1}{2}\right)}
{2 \sqrt{\pi}\, \Gamma\!\left(\frac{n+2}{2}\right)}.$$ -/
theorem tendsto_rpow_mul_truncatedConditionalPE {n : ℕ} (hn : 1 ≤ n) {E : ℝ} (hE : 0 ≤ E) :
    Tendsto (fun snr : ℝ ↦ (snr / 2) ^ ((n : ℝ) / 2) * truncatedConditionalPE n E snr)
      atTop
      (𝓝 ((Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E) /
          Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2)) *
        (Real.Gamma (((n : ℝ) + 1) / 2) /
          (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 2) / 2))))) := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnE : 0 ≤ (n : ℝ) * E := mul_nonneg hk.le hE
  have hgamma_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hk)).ne'
  have h2pow_ne : (2 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  set A : ℝ := Real.Gamma (((n : ℝ) + 1) / 2) /
    (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 2) / 2))
  have hbound_int : IntegrableOn (fun lam : ℝ ↦ 2 * TauCeti.Probability.chiSquaredPDFReal n lam)
      (Ioi ((n : ℝ) * E)) := by
    have hbase : IntegrableOn
        (fun lam : ℝ ↦ (2 / ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2))) *
          (lam ^ ((n : ℝ) / 2 - 1) * Real.exp (-((1 / 2 : ℝ) * lam))))
        (Ioi ((n : ℝ) * E)) :=
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (half_pos hk)
        (by norm_num : (0 : ℝ) < 1 / 2) hnE).const_mul _
    refine MeasureTheory.IntegrableOn.congr_fun hbase (fun lam hlam ↦ ?_) measurableSet_Ioi
    have hlam_pos : 0 < lam := lt_of_le_of_lt hnE (Set.mem_Ioi.mp hlam)
    rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hlam_pos.le,
      show -(1 / 2 * lam) = -lam / 2 by ring]
    ring
  have hdom : Tendsto (fun snr : ℝ ↦
      ∫ lam in Ioi ((n : ℝ) * E),
        ((1 + snr / 4) ^ ((n : ℝ) / 2) * noncentralChiSquaredMixturePEP n lam snr) *
          TauCeti.Probability.chiSquaredPDFReal n lam)
      atTop
      (𝓝 (∫ lam in Ioi ((n : ℝ) * E),
        (A * Real.exp (-lam / 2)) * TauCeti.Probability.chiSquaredPDFReal n lam)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun lam : ℝ ↦ 2 * TauCeti.Probability.chiSquaredPDFReal n lam) ?_ ?_ hbound_int ?_
    · exact Eventually.of_forall fun snr ↦
        ((measurable_const.mul (measurable_noncentralChiSquaredMixturePEP n snr)).mul
          (TauCeti.Probability.measurable_chiSquaredPDFReal n)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with snr hsnr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      have hlam_pos : 0 < lam := lt_of_le_of_lt hnE (Set.mem_Ioi.mp hlam)
      have hpdf_nn := TauCeti.Probability.chiSquaredPDFReal_nonneg hk.le lam
      have hpep_nn : 0 ≤ (1 + snr / 4) ^ ((n : ℝ) / 2) *
          noncentralChiSquaredMixturePEP n lam snr :=
        mul_nonneg (Real.rpow_pos_of_pos (by linarith) _).le
          (noncentralChiSquaredMixturePEP_nonneg hlam_pos.le snr)
      rw [Real.norm_of_nonneg (mul_nonneg hpep_nn hpdf_nn)]
      exact mul_le_mul_of_nonneg_right
        (rpow_mul_noncentralChiSquaredMixturePEP_le_two hn hlam_pos.le hsnr) hpdf_nn
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      have hlam_pos : 0 < lam := lt_of_le_of_lt hnE (Set.mem_Ioi.mp hlam)
      exact (tendsto_rpow_mul_noncentralChiSquaredMixturePEP hn hlam_pos.le).mul_const _
  have hlim_eval :
      ∫ lam in Ioi ((n : ℝ) * E),
        (A * Real.exp (-lam / 2)) * TauCeti.Probability.chiSquaredPDFReal n lam =
      (A / ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2))) *
        Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E) := by
    have hcongr : EqOn
        (fun lam : ℝ ↦ (A * Real.exp (-lam / 2)) * TauCeti.Probability.chiSquaredPDFReal n lam)
        (fun lam : ℝ ↦ (A / ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2))) *
          (lam ^ ((n : ℝ) / 2 - 1) * Real.exp (-(1 * lam))))
        (Ioi ((n : ℝ) * E)) := by
      intro lam hlam
      dsimp only
      have hlam_pos : 0 < lam := lt_of_le_of_lt hnE (Set.mem_Ioi.mp hlam)
      rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hlam_pos.le]
      have hexp : Real.exp (-lam / 2) * Real.exp (-lam / 2) = Real.exp (-(1 * lam)) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination
        (A / ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)) *
          lam ^ ((n : ℝ) / 2 - 1)) * hexp
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      Real.integral_Ioi_rpow_mul_exp_neg_mul ((n : ℝ) / 2) zero_lt_one hnE,
      Real.one_rpow, one_mul, one_mul]
  rw [hlim_eval] at hdom
  have hscaled : Tendsto (fun snr : ℝ ↦
      (1 + snr / 4) ^ ((n : ℝ) / 2) * truncatedConditionalPE n E snr)
      atTop
      (𝓝 ((Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E) /
          ((2 : ℝ) ^ ((n : ℝ) / 2) *
            Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2))) * A)) := by
    have hmul := hdom.const_mul
      (Real.Gamma ((n : ℝ) / 2) / Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2))
    rw [show (Real.Gamma ((n : ℝ) / 2) /
          Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2)) *
          ((A / ((2 : ℝ) ^ ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2))) *
            Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E)) =
        (Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E) /
          ((2 : ℝ) ^ ((n : ℝ) / 2) *
            Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2))) * A by
        field_simp [hgamma_ne, h2pow_ne]] at hmul
    refine hmul.congr fun snr ↦ ?_
    rw [truncatedConditionalPE_def]
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    ring
  have hratio : Tendsto (fun snr : ℝ ↦ ((snr / 2) / (1 + snr / 4)) ^ ((n : ℝ) / 2))
      atTop (𝓝 ((2 : ℝ) ^ ((n : ℝ) / 2))) := by
    have hinv : Tendsto (fun snr : ℝ ↦ (4 : ℝ) / snr) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hbase : Tendsto (fun snr : ℝ ↦ (snr / 2) / (1 + snr / 4)) atTop (𝓝 2) := by
      have h1 : Tendsto (fun snr : ℝ ↦ (2 : ℝ) * ((4 : ℝ) / snr + 1)⁻¹) atTop (𝓝 2) := by
        simpa using ((hinv.add_const (1 : ℝ)).inv₀ (by norm_num)).const_mul (2 : ℝ)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
      have h1s : 1 + snr / 4 ≠ 0 := by positivity
      field_simp [hsnr.ne', h1s]
      ring
    exact hbase.rpow_const (Or.inl two_ne_zero)
  have hcomb := hratio.mul hscaled
  rw [show (2 : ℝ) ^ ((n : ℝ) / 2) *
        ((Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E) /
          ((2 : ℝ) ^ ((n : ℝ) / 2) *
            Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2))) * A) =
      (Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E) /
        Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2)) * A by
      field_simp [h2pow_ne]] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
  have h1c : 0 < 1 + snr / 4 := by linarith
  rw [Real.div_rpow (half_pos hsnr).le h1c.le]
  field_simp [(Real.rpow_pos_of_pos h1c ((n : ℝ) / 2)).ne']

private lemma tendsto_rpow_mul_truncatedConditionalPE_zero {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun snr : ℝ ↦ (snr / 2) ^ ((n : ℝ) / 2) * truncatedConditionalPE n 0 snr)
      atTop
      (𝓝 (Real.Gamma (((n : ℝ) + 1) / 2) /
        (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 2) / 2)))) := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hg0 : Real.upperIncompleteGamma ((n : ℝ) / 2) 0 ≠ 0 :=
    (Real.upperIncompleteGamma_pos (half_pos hk) 0).ne'
  simpa [mul_zero, zero_div, div_self hg0] using
    tendsto_rpow_mul_truncatedConditionalPE hn le_rfl

/-- **High-SNR error-probability ratio from constellation pruning**: for $n \ge 1$ and $E \ge 0$,
the ratio of the pruned truncated conditional PEP $P_e(E; \mathsf{snr})$ to the unpruned PEP
$P_e(0; \mathsf{snr})$ converges as $\mathsf{snr} \to \infty$ to $\gamma_c^{-n/2}$. -/
theorem tendsto_truncatedConditionalPE_div_zero {n : ℕ} (hn : 1 ≤ n) {E : ℝ} (hE : 0 ≤ E) :
    Tendsto (fun snr : ℝ ↦ truncatedConditionalPE n E snr / truncatedConditionalPE n 0 snr)
      atTop (𝓝 (selectionCodingGain n E ^ (-(n : ℝ) / 2))) := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set A : ℝ := Real.Gamma (((n : ℝ) + 1) / 2) /
    (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 2) / 2))
  have hA_ne : A ≠ 0 := by
    have hg1 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / 2)
    have hg2 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 2) / 2)
    have hpi := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  have hdiv := (tendsto_rpow_mul_truncatedConditionalPE hn hE).div
    (tendsto_rpow_mul_truncatedConditionalPE_zero hn) hA_ne
  have hgc_pos : 0 < selectionCodingGain n E := by
    rw [selectionCodingGain_def]
    exact Real.rpow_pos_of_pos
      (div_pos (Real.upperIncompleteGamma_pos (half_pos hk) _)
        (Real.upperIncompleteGamma_pos (half_pos hk) _)) _
  have hlim :
      ((Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E) /
          Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2)) * A) / A =
      selectionCodingGain n E ^ (-(n : ℝ) / 2) := by
    rw [mul_div_cancel_right₀ _ hA_ne, neg_div, Real.rpow_neg hgc_pos.le,
      selectionCodingGain_rpow_half_dim hn E, inv_div]
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos (half_pos hsnr) _).ne'

/-- **Asymptotic SNR-reduction theorem for the selection coding gain**: for $n \ge 1$ and $E \ge 0$,
evaluating the pruned truncated conditional PEP at reduced SNR $\mathsf{snr} / \gamma_c$ matches
the unpruned conditional PEP at $\mathsf{snr}$ asymptotically, i.e.
$$\lim_{\mathsf{snr} \to \infty}
\frac{P_e(E; \mathsf{snr} / \gamma_c)}{P_e(0; \mathsf{snr})} = 1.$$ -/
theorem tendsto_truncatedConditionalPE_div_selectionCodingGain {n : ℕ} (hn : 1 ≤ n)
    {E : ℝ} (hE : 0 ≤ E) :
    Tendsto (fun snr : ℝ ↦
        truncatedConditionalPE n E (snr / selectionCodingGain n E) /
          truncatedConditionalPE n 0 snr)
      atTop (𝓝 1) := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set A : ℝ := Real.Gamma (((n : ℝ) + 1) / 2) /
    (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 2) / 2))
  have hA_ne : A ≠ 0 := by
    have hg1 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) / 2)
    have hg2 := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 2) / 2)
    have hpi := Real.sqrt_pos.mpr Real.pi_pos
    positivity
  have hnum_pos := Real.upperIncompleteGamma_pos (half_pos hk) ((n : ℝ) * E / 2)
  have hden_pos := Real.upperIncompleteGamma_pos (half_pos hk) ((n : ℝ) * E)
  have hgc_pos : 0 < selectionCodingGain n E := by
    rw [selectionCodingGain_def]
    exact Real.rpow_pos_of_pos (div_pos hnum_pos hden_pos) _
  have hnum : Tendsto (fun snr : ℝ ↦
      (snr / 2) ^ ((n : ℝ) / 2) * truncatedConditionalPE n E (snr / selectionCodingGain n E))
      atTop (𝓝 A) := by
    have hmul := ((tendsto_rpow_mul_truncatedConditionalPE hn hE).comp
      (tendsto_id.atTop_div_const hgc_pos)).const_mul (selectionCodingGain n E ^ ((n : ℝ) / 2))
    rw [show selectionCodingGain n E ^ ((n : ℝ) / 2) *
        ((Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E) /
          Real.upperIncompleteGamma ((n : ℝ) / 2) ((n : ℝ) * E / 2)) * A) = A by
        rw [selectionCodingGain_rpow_half_dim hn E]
        field_simp [hnum_pos.ne', hden_pos.ne']] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
    simp only [Function.comp_apply, id_eq]
    rw [← mul_assoc, ← Real.mul_rpow hgc_pos.le (by positivity)]
    congr 2
    field_simp [hgc_pos.ne']
  have hdiv := hnum.div (tendsto_rpow_mul_truncatedConditionalPE_zero hn) hA_ne
  rw [div_self hA_ne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos (half_pos hsnr) _).ne'

end Papers.arxiv_2202_02882

end
