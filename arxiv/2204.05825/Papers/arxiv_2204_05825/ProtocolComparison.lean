module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Yue, Sotiris A. Tegos, Panagiotis D.
   Diamantoulakis, Zheng Ma, George K. Karagiannidis, "On the Ergodic Rate of Cognitive Radio
   Inspired Uplink Multiple Access", arXiv:2204.05825 (v3), https://arxiv.org/abs/2204.05825.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05825.RSMAAnalysis
public import Papers.arxiv_2204_05825.SICAnalysis

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Protocol Comparison, Transmit Power Analysis, and Baseline Asymptotics

Formalizes the full four-term CR-SIC Gauss–Laguerre approximations (`eq. (21)`, ),
Section III-C (`eq. (27)`, , and Proposition 1, ), and the
Section IV baseline hierarchy, high-PU-SNR asymptotics, and concrete benchmark instantiation of
Yue, Tegos, Diamantoulakis, Ma, and Karagiannidis (`arXiv:2204.05825v3`):

* Full four-term unscaled (`crSicApprox`) and rate-scaled (`crSicScaledApprox`) Gauss–Laguerre
  approximations for `ergodicRateSIC`, combining `crRsmaJ1Quad` / `crRsmaJ1ScaledQuad`,
  `crSicJ2Quad` / `crSicJ2ScaledQuad`, `crSicJ3Quad` / `crSicJ3ScaledQuad`, and the closed-form
  `Real.cauchyExpIntegral` evaluation of `crSicJ4`.
* Algebraic equivalence `sicOmega = sicTau` between the switching threshold `Ω(θP, γS)` and
  `τ(γS)`, together with the ergodic-rate difference identities `ergodicRateDiff_eq_j2_sub` and
  `ergodicRateDiff_eq_truncated_expectations`.
* Algebraic log-argument comparisons, strict ergodic-rate dominance `ergodicRateSIC <
  ergodicRateRSMA` (`0 < ergodicRateDiff`), event-restricted comparisons on `{c < 1}` and subsets
  of `{c = 1}`, and secondary-user transmit-power comparisons (`expectedSuPowerSIC < pS`).
* Strict ergodic-rate dominance of both `CR-SIC` and `CR-RSMA` over the conventional `CSI` and
  `QoS` NOMA baselines, strict monotonicity in `rP` (`1 / γ_{0P}`), high-PU-SNR (`rP → 0⁺`)
  limits, and joint instantiation at the concrete Section IV benchmark parameters.

## Main declarations

* `Papers.arxiv_2204_05825.crSicApprox`, `Papers.arxiv_2204_05825.crSicScaledApprox`,
  `Papers.arxiv_2204_05825.tendsto_crSicApprox`,
  `Papers.arxiv_2204_05825.tendsto_crSicScaledApprox`.
* `Papers.arxiv_2204_05825.sicOmega`, `Papers.arxiv_2204_05825.sicOmega_eq_sicTau`,
  `Papers.arxiv_2204_05825.ergodicRateDiff`,
  `Papers.arxiv_2204_05825.ergodicRateDiff_eq_j2_sub`,
  `Papers.arxiv_2204_05825.ergodicRateDiff_eq_truncated_expectations`.
* `Papers.arxiv_2204_05825.rsma_arg_gt_sic_suFirst_arg`,
  `Papers.arxiv_2204_05825.rsma_arg_gt_sic_puFirst_arg`,
  `Papers.arxiv_2204_05825.ergodicRateSIC_lt_ergodicRateRSMA`,
  `Papers.arxiv_2204_05825.ergodicRateDiff_pos`,
  `Papers.arxiv_2204_05825.setIntegral_suRateSIC_lt_suRateRSMA_c_lt_one`,
  `Papers.arxiv_2204_05825.setIntegral_suRateRSMA_eq_suRateSIC_of_subset_c_eq_one`.
* `Papers.arxiv_2204_05825.suTransmitPowerRSMA`, `Papers.arxiv_2204_05825.suTransmitPowerSIC`,
  `Papers.arxiv_2204_05825.expectedSuPowerSIC`,
  `Papers.arxiv_2204_05825.expectedSuPowerSIC_lt_pS`.
* `Papers.arxiv_2204_05825.ergodicRateCSI_lt_ergodicRateSIC`,
  `Papers.arxiv_2204_05825.ergodicRateQoS_lt_ergodicRateSIC`,
  `Papers.arxiv_2204_05825.ergodicRateCSI_strictMono_rP`,
  `Papers.arxiv_2204_05825.ergodicRateQoS_strictAnti_rP`,
  `Papers.arxiv_2204_05825.tendsto_ergodicRateCSI_nhdsGT_zero`,
  `Papers.arxiv_2204_05825.tendsto_ergodicRateQoS_nhdsGT_zero`,
  `Papers.arxiv_2204_05825.tendsto_ergodicRateSIC_nhdsGT_zero`,
  `Papers.arxiv_2204_05825.tendsto_ergodicRateRSMA_nhdsGT_zero`,
  `Papers.arxiv_2204_05825.sectionIV_benchmark_instantiation`,
  `Papers.arxiv_2204_05825.sectionIV_benchmark_unscaled_convergence`.

## Source correspondence

* `ergodic.tex` (`arXiv:2204.05825v3`):
  - Section III-B (`eq. (21)`, ): `crSicApprox`, `crSicScaledApprox`,
    `tendsto_crSicApprox`, `tendsto_crSicScaledApprox`.
  - Section III-C (`eq. (27)`, ): `sicOmega`, `sicOmega_eq_sicTau`,
    `ergodicRateDiff`, `ergodicRateDiff_eq_j2_sub`, `ergodicRateDiff_eq_truncated_expectations`.
  - Section III-C (Proposition 1, , and transmit-power discussion):
    `rsma_arg_gt_sic_suFirst_arg`, `rsma_arg_gt_sic_puFirst_arg`,
    `ergodicRateSIC_lt_ergodicRateRSMA`, `ergodicRateDiff_pos`,
    `setIntegral_suRateSIC_lt_suRateRSMA_c_lt_one`,
    `setIntegral_suRateRSMA_eq_suRateSIC_of_subset_c_eq_one`, `suTransmitPowerRSMA`,
    `suTransmitPowerSIC`, `suTransmitPowerSIC_lt_rsma_of_c_lt_one`, `expectedSuPowerSIC`,
    `expectedSuPowerSIC_lt_pS`.
  - Section IV (conventional `CSI` and `QoS` baselines, `Fig. 2`, `Fig. 3`, and high-`γ_{0P}`
    behavior): `ergodicRateCSI_lt_ergodicRateSIC`, `ergodicRateQoS_lt_ergodicRateSIC`,
    `ergodicRateCSI_lt_ergodicRateRSMA`, `ergodicRateQoS_lt_ergodicRateRSMA`,
    `ergodicRateCSI_strictMono_rP`, `ergodicRateQoS_strictAnti_rP`,
    `tendsto_ergodicRateCSI_nhdsGT_zero`, `tendsto_ergodicRateQoS_nhdsGT_zero`,
    `tendsto_ergodicRateSIC_nhdsGT_zero`, `tendsto_ergodicRateRSMA_nhdsGT_zero`,
    `sectionIV_benchmark_rates`, `sectionIV_benchmark_instantiation`,
    `sectionIV_benchmark_unscaled_convergence`.

## Formalization notes

* By `PaperLib.NumericalAnalysis.Quadrature.LaguerreUspensky`, both unscaled (`crSicApprox`)
  and rate-scaled (`crSicScaledApprox`) Gauss–Laguerre approximations converge for all `0 < B`,
  `0 < θP`, `0 < rS`, `0 < rP`.
* In Proposition 1, at the left boundary `γP = θP` (where `c = 0 < 1`), the
  pointwise SU rates of `CR-RSMA` and `CR-SIC` coincide (`B log₂(1 + γS / (1 + θP))`), whereas
  strict pointwise inequality holds on the open interval `γP ∈ (θP, θP(1 + γS))`. Under the
  continuous joint exponential SNR distribution, `{γP = θP}` has measure zero, so the unconditional
  ergodic rate inequality `ergodicRateSIC < ergodicRateRSMA` and the `{c < 1}` truncated
  expectation inequality hold strictly for all `0 < B`, `0 < θP`, `0 < rS`, `0 < rP`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_05825

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Private Measure-Theoretic Helpers -/

private lemma expMeasure_singleton_zero {r : ℝ} (a : ℝ) :
    ProbabilityTheory.expMeasure r {a} = 0 := by
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure]
  exact withDensity_absolutelyContinuous volume _ Real.volume_singleton

private lemma ae_snd_ne_fn_jointSnrMeasure {rS rP : ℝ} (hrS : 0 < rS) (hrP : 0 < rP)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∀ᵐ p ∂(jointSnrMeasure rS rP), p.2 ≠ f p.1 := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure rS) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrS
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure rP) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrP
  rw [jointSnrMeasure_def, ae_iff]
  have hmeas : MeasurableSet {p : ℝ × ℝ | ¬ p.2 ≠ f p.1} := by
    simpa [not_not] using measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
  rw [Measure.prod_apply hmeas]
  have hzero : (fun x : ℝ ↦ ProbabilityTheory.expMeasure rP
      (Prod.mk x ⁻¹' {p : ℝ × ℝ | ¬ p.2 ≠ f p.1})) = fun _ ↦ 0 := by
    ext x
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | ¬ p.2 ≠ f p.1} = {f x} := by
      ext y; simp
    rw [hpre, expMeasure_singleton_zero]
  rw [hzero, lintegral_zero]

private lemma expMeasure_Ioo_pos {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hab : a < b) :
    0 < ProbabilityTheory.expMeasure r (Set.Ioo a b) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have hb : 0 ≤ b := ha.trans hab.le
  have hsub : Set.Iic a ⊆ Set.Iic b := Set.Iic_subset_Iic.mpr hab.le
  have hdiff : Set.Ioc a b = Set.Iic b \ Set.Iic a := by
    ext x; simp [Set.mem_Ioc, and_comm]
  have hIoc_real : (ProbabilityTheory.expMeasure r).real (Set.Ioc a b) =
      Real.exp (-(r * a)) - Real.exp (-(r * b)) := by
    rw [hdiff, measureReal_sdiff hsub measurableSet_Iic,
      ← ProbabilityTheory.cdf_eq_real, ← ProbabilityTheory.cdf_eq_real,
      ProbabilityTheory.cdf_expMeasure_eq hr b, ProbabilityTheory.cdf_expMeasure_eq hr a]
    simp only [hb, ha, ↓reduceIte]
    ring
  have hIoc_pos : 0 < (ProbabilityTheory.expMeasure r).real (Set.Ioc a b) := by
    rw [hIoc_real, sub_pos, Real.exp_lt_exp]
    nlinarith
  have hIoob : Set.Ioo a b ∪ {b} = Set.Ioc a b := Set.Ioo_union_right hab
  have hmeas_eq : ProbabilityTheory.expMeasure r (Set.Ioc a b) =
      ProbabilityTheory.expMeasure r (Set.Ioo a b) := by
    rw [← hIoob]
    have hle := measure_union_le (μ := ProbabilityTheory.expMeasure r) (Set.Ioo a b) {b}
    rw [expMeasure_singleton_zero, add_zero] at hle
    exact le_antisymm hle (measure_mono Set.subset_union_left)
  rw [← hmeas_eq]
  exact pos_iff_ne_zero.mpr fun h0 ↦ hIoc_pos.ne' (by simp [measureReal_def, h0])

private lemma jointSnrMeasure_Ioo_prod_pos {rS rP a b c d : ℝ} (hrS : 0 < rS) (hrP : 0 < rP)
    (ha : 0 ≤ a) (hab : a < b) (hc : 0 ≤ c) (hcd : c < d) :
    0 < jointSnrMeasure rS rP (Set.Ioo a b ×ˢ Set.Ioo c d) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure rP) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrP
  rw [jointSnrMeasure_def, Measure.prod_prod]
  exact ENNReal.mul_pos (expMeasure_Ioo_pos hrS ha hab).ne' (expMeasure_Ioo_pos hrP hc hcd).ne'

private lemma integral_jointSnrMeasure_pos_of_pos_on_Ioo {rS rP a b c d : ℝ}
    (hrS : 0 < rS) (hrP : 0 < rP) {g : ℝ × ℝ → ℝ}
    (hg_int : Integrable g (jointSnrMeasure rS rP))
    (hg_nn : ∀ᵐ p ∂jointSnrMeasure rS rP, 0 ≤ g p)
    (ha : 0 ≤ a) (hab : a < b) (hc : 0 ≤ c) (hcd : c < d)
    (hpos : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo c d, 0 < g (x, y)) :
    0 < ∫ p, g p ∂jointSnrMeasure rS rP := by
  rw [integral_pos_iff_support_of_nonneg_ae hg_nn hg_int]
  refine (jointSnrMeasure_Ioo_prod_pos hrS hrP ha hab hc hcd).trans_le (measure_mono ?_)
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact (hpos x hx y hy).ne'

private lemma measurable_sicPowerFactor (θP : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ sicPowerFactor θP p.1 p.2) := by
  simp_rw [sicPowerFactor_def]
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_const.mul (measurable_fst.add measurable_const)))

/-! ### Full Four-Term Gauss–Laguerre Approximations for CR-SIC -/

section FullCrSicApproximations

/-- Full four-term unscaled `(n, m)`-point Gauss–Laguerre quadrature approximation for the CR-SIC
ergodic rate, combining `crRsmaJ1Quad`, `crSicJ2Quad`, `crSicJ3Quad`, and the closed-form
exponential-integral term for `crSicJ4`. -/
@[nolint defsWithUnderscore]
def crSicApprox (n m : ℕ) (B θP rS rP : ℝ) : ℝ :=
  crRsmaJ1Quad n B θP rS rP + crSicJ2Quad n B θP rS rP + crSicJ3Quad n m B θP rS rP -
    (B / Real.log 2) * (rS * Real.exp (-(rP * θP)) / (rS + rP * θP)) *
      Real.exp (rS + rP * θP) * Real.cauchyExpIntegral (-(rS + rP * θP))

/-- Definitional unfolding lemma for `crSicApprox`. -/
lemma crSicApprox_def (n m : ℕ) (B θP rS rP : ℝ) :
    crSicApprox n m B θP rS rP =
      crRsmaJ1Quad n B θP rS rP + crSicJ2Quad n B θP rS rP + crSicJ3Quad n m B θP rS rP -
        (B / Real.log 2) * (rS * Real.exp (-(rP * θP)) / (rS + rP * θP)) *
          Real.exp (rS + rP * θP) * Real.cauchyExpIntegral (-(rS + rP * θP)) :=
  crSicApprox.eq_1 n m B θP rS rP

/-- Full four-term rate-scaled `(n, m)`-point Gauss–Laguerre quadrature approximation for the
CR-SIC ergodic rate with scaling parameters `r₁` and `r₂`. -/
@[nolint defsWithUnderscore]
def crSicScaledApprox (r₁ r₂ : ℝ) (n m : ℕ) (B θP rS rP : ℝ) : ℝ :=
  crRsmaJ1ScaledQuad n B θP rS rP + crSicJ2ScaledQuad n B θP rS rP +
    crSicJ3ScaledQuad r₁ r₂ n m B θP rS rP -
    (B / Real.log 2) * (rS * Real.exp (-(rP * θP)) / (rS + rP * θP)) *
      Real.exp (rS + rP * θP) * Real.cauchyExpIntegral (-(rS + rP * θP))

/-- Definitional unfolding lemma for `crSicScaledApprox`. -/
lemma crSicScaledApprox_def (r₁ r₂ : ℝ) (n m : ℕ) (B θP rS rP : ℝ) :
    crSicScaledApprox r₁ r₂ n m B θP rS rP =
      crRsmaJ1ScaledQuad n B θP rS rP + crSicJ2ScaledQuad n B θP rS rP +
        crSicJ3ScaledQuad r₁ r₂ n m B θP rS rP -
        (B / Real.log 2) * (rS * Real.exp (-(rP * θP)) / (rS + rP * θP)) *
          Real.exp (rS + rP * θP) * Real.cauchyExpIntegral (-(rS + rP * θP)) :=
  crSicScaledApprox.eq_1 r₁ r₂ n m B θP rS rP

/-- Convergence of the full four-term unscaled Gauss–Laguerre approximation `crSicApprox` to
`ergodicRateSIC` along `Filter.atTop ×ˢ Filter.atTop` whenever `0 < B`, `0 < θP`, `0 < rS`, and
`0 < rP`. -/
theorem tendsto_crSicApprox {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ crSicApprox p.1 p.2 B θP rS rP)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (ergodicRateSIC B θP rS rP)) := by
  set c4 := (B / Real.log 2) * (rS * Real.exp (-(rP * θP)) / (rS + rP * θP)) *
    Real.exp (rS + rP * θP) * Real.cauchyExpIntegral (-(rS + rP * θP))
  have heq : ergodicRateSIC B θP rS rP =
      crSicJ1 B θP rS rP + crSicJ2 B θP rS rP + crSicJ3 B θP rS rP - c4 := by
    rw [ergodicRateSIC_eq_add hB hθP hrS hrP, crSicJ4_eq_cauchyExpIntegral hB hθP hrS hrP]
    dsimp only [c4]; ring
  rw [heq]
  have h1_1d : Filter.Tendsto (fun n : ℕ ↦ crRsmaJ1Quad n B θP rS rP) Filter.atTop
      (𝓝 (crSicJ1 B θP rS rP)) := by
    rw [crSicJ1_eq_crRsmaJ1]
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp (tendsto_crRsmaJ1Quad hB hθP hrS hrP)
  have h1 : Filter.Tendsto (fun p : ℕ × ℕ ↦ crRsmaJ1Quad p.1 B θP rS rP)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (crSicJ1 B θP rS rP)) :=
    h1_1d.comp tendsto_fst
  have h2 : Filter.Tendsto (fun p : ℕ × ℕ ↦ crSicJ2Quad p.1 B θP rS rP)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (crSicJ2 B θP rS rP)) :=
    (tendsto_crSicJ2Quad hB hθP hrS hrP).comp tendsto_fst
  have h3 := tendsto_crSicJ3Quad hB hθP hrS hrP
  simpa only [crSicApprox_def] using
    (((h1.add h2).add h3).sub (tendsto_const_nhds (x := c4)))

/-- Convergence of the full four-term rate-scaled Gauss–Laguerre approximation `crSicScaledApprox`
to `ergodicRateSIC` along `Filter.atTop ×ˢ Filter.atTop` for all `0 < B`, `0 < θP`, `0 < r₁ < rS`,
and `0 < r₂ ≤ rP`. -/
theorem tendsto_crSicScaledApprox {B θP rS rP r₁ r₂ : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hr₁ : 0 < r₁) (hr₁S : r₁ < rS) (hr₂ : 0 < r₂) (hr₂P : r₂ ≤ rP) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ crSicScaledApprox r₁ r₂ p.1 p.2 B θP rS rP)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (ergodicRateSIC B θP rS rP)) := by
  have hrS : 0 < rS := hr₁.trans hr₁S
  have hrP : 0 < rP := hr₂.trans_le hr₂P
  set c4 := (B / Real.log 2) * (rS * Real.exp (-(rP * θP)) / (rS + rP * θP)) *
    Real.exp (rS + rP * θP) * Real.cauchyExpIntegral (-(rS + rP * θP))
  have heq : ergodicRateSIC B θP rS rP =
      crSicJ1 B θP rS rP + crSicJ2 B θP rS rP + crSicJ3 B θP rS rP - c4 := by
    rw [ergodicRateSIC_eq_add hB hθP hrS hrP, crSicJ4_eq_cauchyExpIntegral hB hθP hrS hrP]
    dsimp only [c4]; ring
  rw [heq]
  have h1_1d : Filter.Tendsto (fun n : ℕ ↦ crRsmaJ1ScaledQuad n B θP rS rP) Filter.atTop
      (𝓝 (crSicJ1 B θP rS rP)) := by
    rw [crSicJ1_eq_crRsmaJ1]
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp (tendsto_crRsmaJ1ScaledQuad hB hθP hrS hrP)
  have h1 : Filter.Tendsto (fun p : ℕ × ℕ ↦ crRsmaJ1ScaledQuad p.1 B θP rS rP)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (crSicJ1 B θP rS rP)) :=
    h1_1d.comp tendsto_fst
  have h2 : Filter.Tendsto (fun p : ℕ × ℕ ↦ crSicJ2ScaledQuad p.1 B θP rS rP)
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 (crSicJ2 B θP rS rP)) :=
    (tendsto_crSicJ2ScaledQuad hB hθP hrS hrP).comp tendsto_fst
  have h3 := tendsto_crSicJ3ScaledQuad hB hθP hr₁ hr₁S hr₂ hr₂P
  simpa only [crSicScaledApprox_def] using
    (((h1.add h2).add h3).sub (tendsto_const_nhds (x := c4)))

end FullCrSicApproximations

/-! ### Ergodic Rate Difference Decomposition -/

section ErgodicRateDifference

/-- Decoding-order threshold curve `Ω(θP, γS) = (θP - 1 + √((θP - 1)² + 4 θP (1 + γS))) / 2`
partitioning the intermediate PU SNR interval `[θP, θP(1 + γS))` in the ergodic-rate difference
between `CR-RSMA` and `CR-SIC`. -/
@[nolint defsWithUnderscore]
def sicOmega (θP γS : ℝ) : ℝ :=
  (θP - 1 + √((θP - 1) ^ 2 + 4 * θP * (1 + γS))) / 2

/-- Definitional unfolding lemma for `sicOmega`. -/
lemma sicOmega_def (θP γS : ℝ) :
    sicOmega θP γS = (θP - 1 + √((θP - 1) ^ 2 + 4 * θP * (1 + γS))) / 2 :=
  sicOmega.eq_1 θP γS

/-- Exact algebraic identity `sicOmega θP γS = sicTau θP γS`. -/
theorem sicOmega_eq_sicTau (θP γS : ℝ) : sicOmega θP γS = sicTau θP γS := by
  rw [sicOmega_def, sicTau_def]
  congr 3
  ring

/-- Ergodic SU rate difference `Δ_{C̄} = C̄_R - C̄_S` between `CR-RSMA` and `CR-SIC`. -/
@[nolint defsWithUnderscore]
def ergodicRateDiff (B θP rS rP : ℝ) : ℝ :=
  ergodicRateRSMA B θP rS rP - ergodicRateSIC B θP rS rP

/-- Definitional unfolding lemma for `ergodicRateDiff`. -/
lemma ergodicRateDiff_def (B θP rS rP : ℝ) :
    ergodicRateDiff B θP rS rP = ergodicRateRSMA B θP rS rP - ergodicRateSIC B θP rS rP :=
  ergodicRateDiff.eq_1 B θP rS rP

/-- Cancellation of the outer SNR regimes (`J₁` and `J₃`/`J₄`) in `ergodicRateDiff`, leaving
`crRsmaJ2 - crSicJ2 - crSicJ3`. -/
theorem ergodicRateDiff_eq_j2_sub {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    ergodicRateDiff B θP rS rP =
      crRsmaJ2 B θP rS rP - crSicJ2 B θP rS rP - crSicJ3 B θP rS rP := by
  rw [ergodicRateDiff_def, ergodicRateRSMA_eq_add hB hθP hrS hrP,
    ergodicRateSIC_eq_add hB hθP hrS hrP, crSicJ1_eq_crRsmaJ1, crSicJ4_eq_crRsmaJ3]
  ring

/-- Decomposition of `ergodicRateDiff` into three truncated expectations partitioned by
`sicOmega θP γS` across `[θP, θP(1 + γS))`. -/
theorem ergodicRateDiff_eq_truncated_expectations {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    ergodicRateDiff B θP rS rP =
      (∫ p in {p : ℝ × ℝ | θP ≤ p.2 ∧ p.2 < θP * (1 + p.1)},
        B * Real.logb 2 ((1 + p.1 + p.2) / (1 + θP)) ∂jointSnrMeasure rS rP) -
      (∫ p in {p : ℝ × ℝ | sicOmega θP p.1 < p.2 ∧ p.2 < θP * (1 + p.1)},
        B * Real.logb 2 (p.2 / θP) ∂jointSnrMeasure rS rP) -
      (∫ p in {p : ℝ × ℝ | θP ≤ p.2 ∧ p.2 ≤ sicOmega θP p.1},
        B * Real.logb 2 (1 + p.1 / (1 + p.2)) ∂jointSnrMeasure rS rP) := by
  rw [ergodicRateDiff_eq_j2_sub hB hθP hrS hrP, crRsmaJ2_def, crSicJ2_def, crSicJ3_def]
  have hmeas_tau : Measurable (fun x : ℝ ↦ sicTau θP x) := by
    simp_rw [sicTau_def]; fun_prop
  have hae_tau := ae_snd_ne_fn_jointSnrMeasure hrS hrP hmeas_tau
  have hae_θ := ae_snd_ne_jointSnrMeasure hrS hrP θP
  have hset2 : {p : ℝ × ℝ | θP ≤ p.2 ∧ p.2 < θP * (1 + p.1) ∧ p.1 / (1 + p.2) ≤ p.2 / θP - 1}
      =ᵐ[jointSnrMeasure rS rP]
      {p : ℝ × ℝ | sicOmega θP p.1 < p.2 ∧ p.2 < θP * (1 + p.1)} := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [ae_pos_jointSnrMeasure hrS hrP, hae_tau] with p hp hne
    rw [sicOmega_eq_sicTau, div_le_iff_sicTau_le hθP hp.1.le hp.2.le]
    constructor
    · rintro ⟨_, hhi, hlo⟩
      exact ⟨lt_of_le_of_ne hlo hne.symm, hhi⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨(θP_le_sicTau hθP hp.1.le).trans hlo.le, hhi, hlo.le⟩
  have hset3 : {p : ℝ × ℝ | θP < p.2 ∧ p.1 / (1 + p.2) > p.2 / θP - 1}
      =ᵐ[jointSnrMeasure rS rP]
      {p : ℝ × ℝ | θP ≤ p.2 ∧ p.2 ≤ sicOmega θP p.1} := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [ae_pos_jointSnrMeasure hrS hrP, hae_tau, hae_θ] with p hp hne_tau hne_θ
    rw [sicOmega_eq_sicTau, gt_iff_lt, lt_div_iff_lt_sicTau hθP hp.1.le hp.2.le]
    constructor
    · rintro ⟨hlo, hhi⟩
      exact ⟨hlo.le, hhi.le⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨lt_of_le_of_ne hlo (Ne.symm hne_θ), lt_of_le_of_ne hhi hne_tau⟩
  rw [setIntegral_congr_set hset2, setIntegral_congr_set hset3]

end ErgodicRateDifference

/-! ### Strict Ergodic Rate Dominance and Transmit Power Comparison -/

section DominanceAndTransmitPower

/-- Strict log-argument inequality `(1 + γS + γP) / (1 + γP) < (1 + γS + γP) / (1 + θP)` for the
SU-first decoding branch when `0 < θP < γP` and `0 ≤ γS`. -/
theorem rsma_arg_gt_sic_suFirst_arg {θP γS γP : ℝ} (hθP : 0 < θP) (hγS : 0 ≤ γS)
    (hgt : θP < γP) :
    (1 + γS + γP) / (1 + γP) < (1 + γS + γP) / (1 + θP) :=
  div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)

/-- Strict log-argument inequality `γP / θP < (1 + γS + γP) / (1 + θP)` for the PU-first decoding
branch when `0 < θP` and `γP < θP * (1 + γS)`. -/
theorem rsma_arg_gt_sic_puFirst_arg {θP γS γP : ℝ} (hθP : 0 < θP)
    (hlt : γP < θP * (1 + γS)) :
    γP / θP < (1 + γS + γP) / (1 + θP) := by
  rw [div_lt_div_iff₀ hθP (by linarith)]
  nlinarith

/-- Strict unconditional ergodic-rate dominance `ergodicRateSIC B θP rS rP <
ergodicRateRSMA B θP rS rP` for all `0 < B`, `0 < θP`, `0 < rS`, and `0 < rP`. -/
theorem ergodicRateSIC_lt_ergodicRateRSMA {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    ergodicRateSIC B θP rS rP < ergodicRateRSMA B θP rS rP := by
  rw [ergodicRateSIC_def, ergodicRateRSMA_def, ← sub_pos,
    ← integral_sub (integrable_suRateRSMA_jointSnrMeasure hB hθP hrS hrP)
      (integrable_suRateSIC_jointSnrMeasure hB hθP hrS hrP)]
  refine integral_jointSnrMeasure_pos_of_pos_on_Ioo hrS hrP
    ((integrable_suRateRSMA_jointSnrMeasure hB hθP hrS hrP).sub
      (integrable_suRateSIC_jointSnrMeasure hB hθP hrS hrP)) ?_
    (a := 1) (b := 2) (c := θP) (d := 2 * θP) zero_le_one (by norm_num) hθP.le (by linarith)
    fun x hx y hy ↦ ?_
  · filter_upwards [ae_pos_jointSnrMeasure hrS hrP] with p hp
    exact sub_nonneg.mpr (suRateSIC_le_suRateRSMA hB hθP hp.1.le hp.2.le)
  · rw [sub_pos, suRateSIC_lt_suRateRSMA_iff hB hθP (by linarith [hx.1]) (by linarith [hy.1])]
    exact ⟨hy.1, by nlinarith [hx.1, hy.2]⟩

/-- Strict positivity `0 < ergodicRateDiff B θP rS rP` for all `0 < B`, `0 < θP`, `0 < rS`, and
`0 < rP`. -/
theorem ergodicRateDiff_pos {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    0 < ergodicRateDiff B θP rS rP := by
  rw [ergodicRateDiff_def, sub_pos]
  exact ergodicRateSIC_lt_ergodicRateRSMA hB hθP hrS hrP

/-- Equality of truncated ergodic SU rates of `CR-RSMA` and `CR-SIC` over any event `E` on whose
positive-SNR locus the `CR-SIC` power factor satisfies `c = 1`. -/
theorem setIntegral_suRateRSMA_eq_suRateSIC_of_subset_c_eq_one {B θP rS rP : ℝ}
    (hB : 0 < B) (hθP : 0 < θP) (hrS : 0 < rS) (hrP : 0 < rP) {E : Set (ℝ × ℝ)}
    (hsub : ∀ p ∈ E, 0 < p.1 → 0 < p.2 → sicPowerFactor θP p.1 p.2 = 1) :
    ∫ p in E, suRateRSMA B θP p.1 p.2 ∂jointSnrMeasure rS rP =
      ∫ p in E, suRateSIC B θP p.1 p.2 ∂jointSnrMeasure rS rP := by
  refine integral_congr_ae ?_
  rw [Filter.EventuallyEq, ae_iff]
  let S : Set (ℝ × ℝ) := {p | ¬ suRateRSMA B θP p.1 p.2 = suRateSIC B θP p.1 p.2}
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun (measurable_suRateRSMA B θP) (measurable_suRateSIC B θP)).compl
  change (jointSnrMeasure rS rP).restrict E S = 0
  rw [Measure.restrict_apply hS]
  have hnull : jointSnrMeasure rS rP {p : ℝ × ℝ | ¬ (0 < p.1 ∧ 0 < p.2)} = 0 := by
    rw [← ae_iff]; exact ae_pos_jointSnrMeasure hrS hrP
  refine measure_mono_null (fun p ⟨hpS, hpE⟩ ↦ ?_) hnull
  rintro ⟨hp1, hp2⟩
  have hc1 : sicPowerFactor θP p.1 p.2 = 1 := hsub p hpE hp1 hp2
  have hnot_lt : ¬ sicPowerFactor θP p.1 p.2 < 1 := by rw [hc1]; exact lt_irrefl 1
  rw [sicPowerFactor_lt_one_iff hθP hp1] at hnot_lt
  exact hpS (suRateRSMA_eq_suRateSIC_of_not_mem_Ioo hB hθP hp1.le hp2.le
    fun ⟨hlo, hhi⟩ ↦ hnot_lt ⟨hlo.le, by linarith⟩)

/-- Strict truncated ergodic-rate dominance of `CR-RSMA` over `CR-SIC` on the power-reduction
event `{sicPowerFactor θP γS γP < 1}`. -/
theorem setIntegral_suRateSIC_lt_suRateRSMA_c_lt_one {B θP rS rP : ℝ}
    (hB : 0 < B) (hθP : 0 < θP) (hrS : 0 < rS) (hrP : 0 < rP) :
    ∫ p in {p : ℝ × ℝ | sicPowerFactor θP p.1 p.2 < 1},
        suRateSIC B θP p.1 p.2 ∂jointSnrMeasure rS rP <
      ∫ p in {p : ℝ × ℝ | sicPowerFactor θP p.1 p.2 < 1},
        suRateRSMA B θP p.1 p.2 ∂jointSnrMeasure rS rP := by
  let E : Set (ℝ × ℝ) := {p | sicPowerFactor θP p.1 p.2 < 1}
  have hE : MeasurableSet E := measurableSet_lt (measurable_sicPowerFactor θP) measurable_const
  have hcompl : ∫ p in Eᶜ, suRateRSMA B θP p.1 p.2 ∂jointSnrMeasure rS rP =
      ∫ p in Eᶜ, suRateSIC B θP p.1 p.2 ∂jointSnrMeasure rS rP := by
    refine setIntegral_suRateRSMA_eq_suRateSIC_of_subset_c_eq_one hB hθP hrS hrP
      fun p (hp : ¬ sicPowerFactor θP p.1 p.2 < 1) hp1 _ ↦ ?_
    exact le_antisymm (sicPowerFactor_mem_Icc hθP hp1.le).2 (not_lt.mp hp)
  have hsum_rsma := integral_add_compl hE
    (integrable_suRateRSMA_jointSnrMeasure hB hθP hrS hrP)
  have hsum_sic := integral_add_compl hE
    (integrable_suRateSIC_jointSnrMeasure hB hθP hrS hrP)
  have hlt := ergodicRateSIC_lt_ergodicRateRSMA hB hθP hrS hrP
  rw [ergodicRateSIC_def, ergodicRateRSMA_def, ← hsum_sic, ← hsum_rsma, hcompl] at hlt
  exact lt_of_add_lt_add_right hlt

/-- Instantaneous secondary-user transmit power `α * pS + (1 - α) * pS` in `CR-RSMA`. -/
@[nolint defsWithUnderscore]
def suTransmitPowerRSMA (θP γS γP pS : ℝ) : ℝ :=
  rsmaAlpha θP γS γP * pS + (1 - rsmaAlpha θP γS γP) * pS

/-- Definitional unfolding lemma for `suTransmitPowerRSMA`. -/
lemma suTransmitPowerRSMA_def (θP γS γP pS : ℝ) :
    suTransmitPowerRSMA θP γS γP pS =
      rsmaAlpha θP γS γP * pS + (1 - rsmaAlpha θP γS γP) * pS :=
  suTransmitPowerRSMA.eq_1 θP γS γP pS

/-- Total instantaneous secondary-user transmit power in `CR-RSMA` equals the full power budget
`pS` identically. -/
@[simp, grind =]
theorem suTransmitPowerRSMA_eq (θP γS γP pS : ℝ) :
    suTransmitPowerRSMA θP γS γP pS = pS := by
  rw [suTransmitPowerRSMA_def]; ring

/-- Instantaneous secondary-user transmit power `c * pS` in `CR-SIC`. -/
@[nolint defsWithUnderscore]
def suTransmitPowerSIC (θP γS γP pS : ℝ) : ℝ :=
  sicPowerFactor θP γS γP * pS

/-- Definitional unfolding lemma for `suTransmitPowerSIC`. -/
lemma suTransmitPowerSIC_def (θP γS γP pS : ℝ) :
    suTransmitPowerSIC θP γS γP pS = sicPowerFactor θP γS γP * pS :=
  suTransmitPowerSIC.eq_1 θP γS γP pS

/-- Whenever `sicPowerFactor θP γS γP < 1` and `0 < pS`, `CR-SIC` transmits strictly less power
than `CR-RSMA`. -/
theorem suTransmitPowerSIC_lt_rsma_of_c_lt_one {θP γS γP pS : ℝ} (hpS : 0 < pS)
    (hc : sicPowerFactor θP γS γP < 1) :
    suTransmitPowerSIC θP γS γP pS < suTransmitPowerRSMA θP γS γP pS := by
  rw [suTransmitPowerSIC_def, suTransmitPowerRSMA_eq]
  nlinarith

/-- Expected secondary-user transmit power `E[c * pS]` in `CR-SIC` under
`jointSnrMeasure rS rP`. -/
@[nolint defsWithUnderscore]
def expectedSuPowerSIC (θP rS rP pS : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, suTransmitPowerSIC θP p.1 p.2 pS ∂jointSnrMeasure rS rP

/-- Definitional unfolding lemma for `expectedSuPowerSIC`. -/
lemma expectedSuPowerSIC_def (θP rS rP pS : ℝ) :
    expectedSuPowerSIC θP rS rP pS =
      ∫ p : ℝ × ℝ, suTransmitPowerSIC θP p.1 p.2 pS ∂jointSnrMeasure rS rP :=
  expectedSuPowerSIC.eq_1 θP rS rP pS

/-- Strict average transmit-power reduction `expectedSuPowerSIC θP rS rP pS < pS` in `CR-SIC` for
all `0 < θP`, `0 < rS`, `0 < rP`, and `0 < pS`. -/
theorem expectedSuPowerSIC_lt_pS {θP rS rP pS : ℝ} (hθP : 0 < θP) (hrS : 0 < rS)
    (hrP : 0 < rP) (hpS : 0 < pS) :
    expectedSuPowerSIC θP rS rP pS < pS := by
  have _ : IsProbabilityMeasure (jointSnrMeasure rS rP) :=
    isProbabilityMeasure_jointSnrMeasure hrS hrP
  have hint_sic : Integrable (fun p : ℝ × ℝ ↦ suTransmitPowerSIC θP p.1 p.2 pS)
      (jointSnrMeasure rS rP) := by
    refine (integrable_const pS).mono'
      (by simp_rw [suTransmitPowerSIC_def]
          exact ((measurable_sicPowerFactor θP).mul measurable_const).aestronglyMeasurable) ?_
    filter_upwards [ae_pos_jointSnrMeasure hrS hrP] with p hp
    have hc := sicPowerFactor_mem_Icc hθP hp.1.le (γP := p.2)
    rw [suTransmitPowerSIC_def, Real.norm_of_nonneg (mul_nonneg hc.1 hpS.le)]
    nlinarith [hc.2]
  have hpS_eq : pS = ∫ _ : ℝ × ℝ, pS ∂jointSnrMeasure rS rP := by simp
  have hsub_eq : pS - expectedSuPowerSIC θP rS rP pS =
      ∫ p : ℝ × ℝ, (pS - suTransmitPowerSIC θP p.1 p.2 pS) ∂jointSnrMeasure rS rP := by
    rw [expectedSuPowerSIC_def, integral_sub (integrable_const pS) hint_sic, ← hpS_eq]
  rw [← sub_pos, hsub_eq]
  refine integral_jointSnrMeasure_pos_of_pos_on_Ioo hrS hrP
    ((integrable_const pS).sub hint_sic) ?_
    (a := 1) (b := 2) (c := θP) (d := 2 * θP) zero_le_one (by norm_num) hθP.le (by linarith)
    fun x hx y hy ↦ ?_
  · filter_upwards [ae_pos_jointSnrMeasure hrS hrP] with p hp
    rw [suTransmitPowerSIC_def]
    have hc := sicPowerFactor_mem_Icc hθP hp.1.le (γP := p.2)
    nlinarith [hc.2]
  · have hc_lt : sicPowerFactor θP x y < 1 :=
      (sicPowerFactor_lt_one_iff hθP (zero_lt_one.trans hx.1)).mpr
        ⟨hy.1.le, by nlinarith [hx.1, hy.2]⟩
    rw [suTransmitPowerSIC_def]
    nlinarith

end DominanceAndTransmitPower

/-! ### Baseline Dominance, High-PU-SNR Asymptotics, and Benchmark Instantiation -/

section BaselinesAndAsymptotics

/-- Strict ergodic-rate dominance of `CR-SIC` over the conventional `CSI` baseline. -/
theorem ergodicRateCSI_lt_ergodicRateSIC {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    ergodicRateCSI B rS rP < ergodicRateSIC B θP rS rP := by
  rw [ergodicRateCSI_def, ergodicRateSIC_def, ← sub_pos,
    ← integral_sub (integrable_suRateSIC_jointSnrMeasure hB hθP hrS hrP)
      (integrable_suRateCSI_jointSnrMeasure hB hrS hrP)]
  refine integral_jointSnrMeasure_pos_of_pos_on_Ioo hrS hrP
    ((integrable_suRateSIC_jointSnrMeasure hB hθP hrS hrP).sub
      (integrable_suRateCSI_jointSnrMeasure hB hrS hrP)) ?_
    (a := 1) (b := 2) (c := 3 * θP) (d := 4 * θP) zero_le_one (by norm_num) (by positivity)
    (by linarith) fun x hx y hy ↦ ?_
  · filter_upwards [ae_pos_jointSnrMeasure hrS hrP] with p hp
    exact sub_nonneg.mpr (suRateCSI_le_suRateSIC hB hθP hp.1.le)
  · have hy_pos : 0 < y := (mul_pos (by norm_num) hθP).trans hy.1
    have hnot1 : ¬ y ≤ θP := not_le.mpr (by linarith [hy.1])
    have hnot2 : ¬ y < θP * (1 + x) := not_lt.mpr (by nlinarith [hx.2, hy.1])
    rw [sub_pos, suRateCSI_def, suRateSIC_eq_piecewise hθP (by linarith [hx.1])]
    simp only [hnot1, hnot2, ↓reduceIte]
    refine mul_lt_mul_of_pos_left (Real.logb_lt_logb (by norm_num) ?_ ?_) hB
    · have : 0 ≤ x / (1 + y) := div_nonneg (by linarith [hx.1]) (by linarith)
      linarith
    · linarith [div_lt_self (zero_lt_one.trans hx.1) (show 1 < 1 + y by linarith)]

/-- Strict ergodic-rate dominance of `CR-SIC` over the conventional `QoS` baseline. -/
theorem ergodicRateQoS_lt_ergodicRateSIC {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    ergodicRateQoS B θP rS rP < ergodicRateSIC B θP rS rP := by
  rw [ergodicRateQoS_def, ergodicRateSIC_def, ← sub_pos,
    ← integral_sub (integrable_suRateSIC_jointSnrMeasure hB hθP hrS hrP)
      (integrable_suRateQoS_jointSnrMeasure hB hθP hrS hrP)]
  refine integral_jointSnrMeasure_pos_of_pos_on_Ioo hrS hrP
    ((integrable_suRateSIC_jointSnrMeasure hB hθP hrS hrP).sub
      (integrable_suRateQoS_jointSnrMeasure hB hθP hrS hrP)) ?_
    (a := 1) (b := 2) (c := 0) (d := θP) zero_le_one (by norm_num) le_rfl hθP
    fun x hx y hy ↦ ?_
  · filter_upwards [ae_pos_jointSnrMeasure hrS hrP] with p hp
    exact sub_nonneg.mpr (suRateQoS_le_suRateSIC hB hθP hp.1.le hp.2.le)
  · have hnot_qos : ¬ θP * (x + 1) < y := not_lt.mpr (by nlinarith [hx.1, hy.2])
    rw [sub_pos, suRateQoS_def, suRateSIC_eq_piecewise hθP (by linarith [hx.1])]
    simp only [hnot_qos, hy.2.le, ↓reduceIte]
    refine mul_pos hB (Real.logb_pos (by norm_num) ?_)
    have : 0 < x / (1 + y) := div_pos (zero_lt_one.trans hx.1) (by linarith [hy.1])
    linarith

/-- Strict ergodic-rate dominance of `CR-RSMA` over the conventional `CSI` baseline. -/
theorem ergodicRateCSI_lt_ergodicRateRSMA {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    ergodicRateCSI B rS rP < ergodicRateRSMA B θP rS rP :=
  (ergodicRateCSI_lt_ergodicRateSIC hB hθP hrS hrP).trans
    (ergodicRateSIC_lt_ergodicRateRSMA hB hθP hrS hrP)

/-- Strict ergodic-rate dominance of `CR-RSMA` over the conventional `QoS` baseline. -/
theorem ergodicRateQoS_lt_ergodicRateRSMA {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    ergodicRateQoS B θP rS rP < ergodicRateRSMA B θP rS rP :=
  (ergodicRateQoS_lt_ergodicRateSIC hB hθP hrS hrP).trans
    (ergodicRateSIC_lt_ergodicRateRSMA hB hθP hrS hrP)

private lemma jointSnrMeasure_eq_map_unit {rS rP : ℝ} (hrP : 0 < rP) :
    jointSnrMeasure rS rP =
      Measure.map (fun p : ℝ × ℝ ↦ (p.1, p.2 / rP)) (jointSnrMeasure rS 1) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hmap_snd : ProbabilityTheory.expMeasure rP =
      Measure.map (fun u : ℝ ↦ rP⁻¹ * u) (ProbabilityTheory.expMeasure 1) := by
    simpa [inv_inv] using (map_mul_expMeasure_one (inv_pos.mpr hrP)).symm
  rw [jointSnrMeasure_def, jointSnrMeasure_def, hmap_snd]
  conv_lhs => rw [← Measure.map_id (μ := ProbabilityTheory.expMeasure rS)]
  rw [Measure.map_prod_map _ _ measurable_id (measurable_const_mul rP⁻¹)]
  congr 1
  ext ⟨x, u⟩ <;> simp [div_eq_inv_mul]

private lemma integral_jointSnrMeasure_eq_couple {rS rP : ℝ} (hrP : 0 < rP)
    {F : ℝ × ℝ → ℝ} (hF : Measurable F) :
    ∫ p : ℝ × ℝ, F p ∂jointSnrMeasure rS rP =
      ∫ p : ℝ × ℝ, F (p.1, p.2 / rP) ∂jointSnrMeasure rS 1 := by
  rw [jointSnrMeasure_eq_map_unit hrP,
    integral_map (measurable_fst.prodMk (measurable_snd.div_const rP)).aemeasurable
      hF.aestronglyMeasurable]

private lemma integrable_couple_unit {rS rP : ℝ} (hrP : 0 < rP)
    {F : ℝ × ℝ → ℝ} (hF : Measurable F) (hint : Integrable F (jointSnrMeasure rS rP)) :
    Integrable (fun p : ℝ × ℝ ↦ F (p.1, p.2 / rP)) (jointSnrMeasure rS 1) := by
  rw [jointSnrMeasure_eq_map_unit hrP] at hint
  exact (integrable_map_measure hF.aestronglyMeasurable
    (measurable_fst.prodMk (measurable_snd.div_const rP)).aemeasurable).mp hint

private lemma integral_fst_logb_jointSnrMeasure {B rS rP : ℝ} (hB : 0 < B)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    (∫ p : ℝ × ℝ, B * Real.logb 2 (1 + p.1) ∂jointSnrMeasure rS rP) =
      ∫ x, B * Real.logb 2 (1 + x) ∂ProbabilityTheory.expMeasure rS := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure rS) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrS
  have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure rP) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrP
  have hint : Integrable (fun p : ℝ × ℝ ↦ B * Real.logb 2 (1 + p.1))
      (jointSnrMeasure rS rP) := by
    have hmeas : Measurable (fun p : ℝ × ℝ ↦ B * Real.logb 2 (1 + p.1)) := by
      have hrew : (fun p : ℝ × ℝ ↦ B * Real.logb 2 (1 + p.1)) =
          fun p ↦ B * (Real.log (1 + p.1) / Real.log 2) := by ext p; rw [Real.logb]
      rw [hrew]; fun_prop
    refine integrable_of_bound_fst_jointSnrMeasure hrS hrP hmeas.aestronglyMeasurable
      (C := B / Real.log 2) ?_
    filter_upwards [ae_pos_jointSnrMeasure hrS hrP] with p hp
    have h0 : 0 ≤ B * Real.logb 2 (1 + p.1) :=
      mul_nonneg hB.le (Real.logb_nonneg (by norm_num) (by linarith [hp.1]))
    rw [abs_of_nonneg h0, max_eq_left hp.1.le]
    exact mul_logb_one_add_le hB.le hp.1.le
  rw [jointSnrMeasure_def] at hint ⊢
  rw [integral_prod _ hint]
  simp

/-- Strict monotonicity of `ergodicRateCSI B rS rP` in `rP > 0` (the `CSI` ergodic rate decreases
strictly as average PU SNR `1 / rP` increases). -/
theorem ergodicRateCSI_strictMono_rP {B rS rP₁ rP₂ : ℝ} (hB : 0 < B) (hrS : 0 < rS)
    (hr₁ : 0 < rP₁) (hlt : rP₁ < rP₂) :
    ergodicRateCSI B rS rP₁ < ergodicRateCSI B rS rP₂ := by
  have hr₂ : 0 < rP₂ := hr₁.trans hlt
  have hint₁ := integrable_couple_unit hr₁ (measurable_suRateCSI B)
    (integrable_suRateCSI_jointSnrMeasure hB hrS hr₁)
  have hint₂ := integrable_couple_unit hr₂ (measurable_suRateCSI B)
    (integrable_suRateCSI_jointSnrMeasure hB hrS hr₂)
  rw [ergodicRateCSI_def, ergodicRateCSI_def,
    integral_jointSnrMeasure_eq_couple hr₁ (measurable_suRateCSI B),
    integral_jointSnrMeasure_eq_couple hr₂ (measurable_suRateCSI B),
    ← sub_pos, ← integral_sub hint₂ hint₁]
  refine integral_jointSnrMeasure_pos_of_pos_on_Ioo hrS one_pos (hint₂.sub hint₁) ?_
    (a := 1) (b := 2) (c := 1) (d := 2) zero_le_one (by norm_num) zero_le_one (by norm_num)
    fun x hx u hu ↦ ?_
  · filter_upwards [ae_pos_jointSnrMeasure hrS one_pos] with p ⟨hp1, hp2⟩
    rw [sub_nonneg, suRateCSI_def, suRateCSI_def]
    have hdiv : p.2 / rP₂ < p.2 / rP₁ := div_lt_div_of_pos_left hp2 hr₁ hlt
    have h1 : 0 < 1 + p.2 / rP₂ := by positivity
    refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) ?_ ?_) hB.le
    · positivity
    · exact add_le_add_right (div_le_div_of_nonneg_left hp1.le h1 (by linarith)) 1
  · have hx_pos : 0 < x := zero_lt_one.trans hx.1
    have hu_pos : 0 < u := zero_lt_one.trans hu.1
    have hdiv : u / rP₂ < u / rP₁ := div_lt_div_of_pos_left hu_pos hr₁ hlt
    rw [sub_pos, suRateCSI_def, suRateCSI_def]
    refine mul_lt_mul_of_pos_left (Real.logb_lt_logb (by norm_num) (by positivity) ?_) hB
    exact add_lt_add_right (div_lt_div_of_pos_left hx_pos (by positivity) (by linarith)) 1

/-- Strict antitonicity of `ergodicRateQoS B θP rS rP` in `rP > 0` (the `QoS` ergodic rate
increases strictly as average PU SNR `1 / rP` increases). -/
theorem ergodicRateQoS_strictAnti_rP {B θP rS rP₁ rP₂ : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hr₁ : 0 < rP₁) (hlt : rP₁ < rP₂) :
    ergodicRateQoS B θP rS rP₂ < ergodicRateQoS B θP rS rP₁ := by
  have hr₂ : 0 < rP₂ := hr₁.trans hlt
  have hint₁ := integrable_couple_unit hr₁ (measurable_suRateQoS B θP)
    (integrable_suRateQoS_jointSnrMeasure hB hθP hrS hr₁)
  have hint₂ := integrable_couple_unit hr₂ (measurable_suRateQoS B θP)
    (integrable_suRateQoS_jointSnrMeasure hB hθP hrS hr₂)
  rw [ergodicRateQoS_def, ergodicRateQoS_def,
    integral_jointSnrMeasure_eq_couple hr₁ (measurable_suRateQoS B θP),
    integral_jointSnrMeasure_eq_couple hr₂ (measurable_suRateQoS B θP),
    ← sub_pos, ← integral_sub hint₁ hint₂]
  set ε := (rP₂ - rP₁) / (2 * rP₁)
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  have hgap : θP * rP₁ * (2 + ε) < 2 * θP * rP₂ := by
    have hr_id : rP₁ * (2 + ε) = (3 * rP₁ + rP₂) / 2 := by
      dsimp only [ε]; field_simp [hr₁.ne']; ring
    have hlt_r : (3 * rP₁ + rP₂) / 2 < 2 * rP₂ := by linarith
    nlinarith
  refine integral_jointSnrMeasure_pos_of_pos_on_Ioo hrS one_pos (hint₁.sub hint₂) ?_
    (a := 1) (b := 1 + ε) (c := θP * rP₁ * (2 + ε)) (d := 2 * θP * rP₂)
    zero_le_one (by linarith) (by positivity) hgap fun x hx u hu ↦ ?_
  · filter_upwards [ae_pos_jointSnrMeasure hrS one_pos] with p ⟨hp1, hp2⟩
    rw [sub_nonneg, suRateQoS_def, suRateQoS_def]
    have hdiv : p.2 / rP₂ < p.2 / rP₁ := div_lt_div_of_pos_left hp2 hr₁ hlt
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; linarith
    · exact mul_nonneg hB.le (Real.logb_nonneg (by norm_num) (by linarith))
    · exact le_rfl
  · have hc1 : θP * (x + 1) < u / rP₁ := by
      rw [lt_div_iff₀ hr₁]
      have hlt_x : θP * rP₁ * (x + 1) < θP * rP₁ * (2 + ε) :=
        mul_lt_mul_of_pos_left (by linarith [hx.2]) (mul_pos hθP hr₁)
      linarith [hu.1]
    have hc2 : ¬ θP * (x + 1) < u / rP₂ := by
      rw [not_lt, div_le_iff₀ hr₂]
      have hlt_x : θP * rP₂ * 2 < θP * rP₂ * (x + 1) :=
        mul_lt_mul_of_pos_left (by linarith [hx.1]) (mul_pos hθP hr₂)
      linarith [hu.2]
    rw [sub_pos, suRateQoS_def, suRateQoS_def]
    simp only [hc1, hc2, ↓reduceIte]
    exact mul_pos hB (Real.logb_pos (by norm_num) (by linarith [hx.1]))

/-- High-PU-SNR asymptotic limit `ergodicRateCSI B rS rP → 0` as `rP → 0⁺` (`γ_{0P} → ∞`). -/
theorem tendsto_ergodicRateCSI_nhdsGT_zero {B rS : ℝ} (hB : 0 < B) (hrS : 0 < rS) :
    Filter.Tendsto (fun rP ↦ ergodicRateCSI B rS rP) (𝓝[>] 0) (𝓝 0) := by
  have hcongr : (fun rP ↦ ergodicRateCSI B rS rP) =ᶠ[𝓝[>] (0 : ℝ)]
      fun rP ↦ ∫ p : ℝ × ℝ, suRateCSI B p.1 (p.2 / rP) ∂jointSnrMeasure rS 1 := by
    filter_upwards [self_mem_nhdsWithin] with rP (hrP : 0 < rP)
    rw [ergodicRateCSI_def, integral_jointSnrMeasure_eq_couple hrP (measurable_suRateCSI B)]
  refine (Filter.tendsto_congr' hcongr).mpr ?_
  have hzero : (0 : ℝ) = ∫ _ : ℝ × ℝ, (0 : ℝ) ∂jointSnrMeasure rS 1 := by simp
  conv_rhs => rw [hzero]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ × ℝ ↦ (B / Real.log 2) * max p.1 0) ?_ ?_
    ((integrable_max_fst_jointSnrMeasure hrS one_pos).const_mul (B / Real.log 2)) ?_
  · filter_upwards [self_mem_nhdsWithin] with rP _
    exact ((measurable_suRateCSI B).comp
      (measurable_fst.prodMk (measurable_snd.div_const rP))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with rP (hrP : 0 < rP)
    filter_upwards [ae_pos_jointSnrMeasure hrS one_pos] with p ⟨hp1, hp2⟩
    have hpos_y : 0 < p.2 / rP := div_pos hp2 hrP
    have h0 : 0 ≤ suRateCSI B p.1 (p.2 / rP) := by
      rw [suRateCSI_def]
      exact mul_nonneg hB.le (Real.logb_nonneg (by norm_num)
        (by linarith [div_nonneg hp1.le (show 0 ≤ 1 + p.2 / rP by linarith)]))
    have hle : suRateCSI B p.1 (p.2 / rP) ≤ B * Real.logb 2 (1 + p.1) := by
      rw [suRateCSI_def]
      refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_)
        hB.le
      linarith [div_le_self hp1.le (show 1 ≤ 1 + p.2 / rP by linarith)]
    rw [Real.norm_of_nonneg h0, max_eq_left hp1.le]
    exact hle.trans (mul_logb_one_add_le hB.le hp1.le)
  · filter_upwards [ae_pos_jointSnrMeasure hrS one_pos] with p hp
    have hdiv_top : Filter.Tendsto (fun rP : ℝ ↦ 1 + p.2 / rP) (𝓝[>] 0) Filter.atTop := by
      have hmul : Filter.Tendsto (fun rP : ℝ ↦ p.2 * rP⁻¹) (𝓝[>] 0) Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hp.2 tendsto_inv_nhdsGT_zero
      exact tendsto_const_nhds.add_atTop (hmul.congr fun rP ↦ by rw [div_eq_mul_inv])
    have hq_zero : Filter.Tendsto (fun rP : ℝ ↦ p.1 / (1 + p.2 / rP)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hdiv_top
    have harg_one : Filter.Tendsto (fun rP : ℝ ↦ 1 + p.1 / (1 + p.2 / rP)) (𝓝[>] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.add hq_zero
    have hcont : ContinuousAt (fun t : ℝ ↦ B * Real.logb 2 t) 1 := by
      have hrew : (fun t : ℝ ↦ B * Real.logb 2 t) = fun t ↦ B * (Real.log t / Real.log 2) := by
        ext t; rw [Real.logb]
      rw [hrew]
      exact continuousAt_const.mul ((Real.continuousAt_log one_ne_zero).div_const _)
    have hlim := hcont.tendsto.comp harg_one
    rw [Real.logb_one, mul_zero] at hlim
    exact hlim.congr fun rP ↦ by
      dsimp only [Function.comp_apply]
      rw [suRateCSI_def]

/-- High-PU-SNR asymptotic limit `ergodicRateQoS B θP rS rP → ∫ x, B log₂(1 + x) d(expMeasure rS)`
as `rP → 0⁺` (`γ_{0P} → ∞`). -/
theorem tendsto_ergodicRateQoS_nhdsGT_zero {B θP rS : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) :
    Filter.Tendsto (fun rP ↦ ergodicRateQoS B θP rS rP) (𝓝[>] 0)
      (𝓝 (∫ x, B * Real.logb 2 (1 + x) ∂ProbabilityTheory.expMeasure rS)) := by
  rw [← integral_fst_logb_jointSnrMeasure hB hrS one_pos]
  have hcongr : (fun rP ↦ ergodicRateQoS B θP rS rP) =ᶠ[𝓝[>] (0 : ℝ)]
      fun rP ↦ ∫ p : ℝ × ℝ, suRateQoS B θP p.1 (p.2 / rP) ∂jointSnrMeasure rS 1 := by
    filter_upwards [self_mem_nhdsWithin] with rP (hrP : 0 < rP)
    rw [ergodicRateQoS_def, integral_jointSnrMeasure_eq_couple hrP (measurable_suRateQoS B θP)]
  refine (Filter.tendsto_congr' hcongr).mpr ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p : ℝ × ℝ ↦ (B / Real.log 2) * max p.1 0) ?_ ?_
    ((integrable_max_fst_jointSnrMeasure hrS one_pos).const_mul (B / Real.log 2)) ?_
  · filter_upwards [self_mem_nhdsWithin] with rP _
    exact ((measurable_suRateQoS B θP).comp
      (measurable_fst.prodMk (measurable_snd.div_const rP))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with rP _
    filter_upwards [ae_pos_jointSnrMeasure hrS one_pos] with p ⟨hp1, _⟩
    rw [suRateQoS_def, max_eq_left hp1.le]
    split_ifs
    · rw [Real.norm_of_nonneg (mul_nonneg hB.le (Real.logb_nonneg (by norm_num) (by linarith)))]
      exact mul_logb_one_add_le hB.le hp1.le
    · rw [norm_zero]
      exact mul_nonneg (div_nonneg hB.le (Real.log_pos (by norm_num)).le) hp1.le
  · filter_upwards [ae_pos_jointSnrMeasure hrS one_pos] with p ⟨hp1, hp2⟩
    set r0 := p.2 / (θP * (p.1 + 1))
    have hr0 : 0 < r0 := div_pos hp2 (mul_pos hθP (by linarith))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr0] with rP ⟨hrP_pos, hrP_lt⟩
    have hgt : θP * (p.1 + 1) < p.2 / rP := by
      rw [lt_div_iff₀ hrP_pos]
      have hlt_mul : θP * (p.1 + 1) * rP < θP * (p.1 + 1) * r0 :=
        mul_lt_mul_of_pos_left hrP_lt (mul_pos hθP (by linarith))
      have hr0_mul : θP * (p.1 + 1) * r0 = p.2 :=
        mul_div_cancel₀ p.2 (mul_pos hθP (by linarith)).ne'
      linarith
    rw [suRateQoS_def]
    simp only [hgt, ↓reduceIte]

private lemma ergodicRateRSMA_le_singleUser {B θP rS rP : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) (hrP : 0 < rP) :
    ergodicRateRSMA B θP rS rP ≤
      ∫ x, B * Real.logb 2 (1 + x) ∂ProbabilityTheory.expMeasure rS := by
  rw [ergodicRateRSMA_def, ← integral_fst_logb_jointSnrMeasure hB hrS hrP]
  have hint_top : Integrable (fun p : ℝ × ℝ ↦ B * Real.logb 2 (1 + p.1))
      (jointSnrMeasure rS rP) := by
    have hmeas : Measurable (fun p : ℝ × ℝ ↦ B * Real.logb 2 (1 + p.1)) := by
      have hrew : (fun p : ℝ × ℝ ↦ B * Real.logb 2 (1 + p.1)) =
          fun p ↦ B * (Real.log (1 + p.1) / Real.log 2) := by ext p; rw [Real.logb]
      rw [hrew]; fun_prop
    refine integrable_of_bound_fst_jointSnrMeasure hrS hrP hmeas.aestronglyMeasurable
      (C := B / Real.log 2) ?_
    filter_upwards [ae_pos_jointSnrMeasure hrS hrP] with p hp
    rw [abs_of_nonneg (mul_nonneg hB.le (Real.logb_nonneg (by norm_num) (by linarith [hp.1]))),
      max_eq_left hp.1.le]
    exact mul_logb_one_add_le hB.le hp.1.le
  refine integral_mono_ae (integrable_suRateRSMA_jointSnrMeasure hB hθP hrS hrP) hint_top ?_
  filter_upwards [ae_pos_jointSnrMeasure hrS hrP] with p ⟨hp1, hp2⟩
  rw [suRateRSMA_eq_piecewise hθP hp1.le hp2.le]
  split_ifs with hlt hmid
  · refine mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_)
      hB.le
    linarith [div_le_self hp1.le (show 1 ≤ 1 + p.2 by linarith)]
  · have hlo : 0 < (1 + p.1 + p.2) / (1 + θP) := by positivity
    have hhi : (1 + p.1 + p.2) / (1 + θP) ≤ 1 + p.1 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num) hlo hhi) hB.le
  · exact le_rfl

/-- High-PU-SNR asymptotic limit `ergodicRateRSMA B θP rS rP →
∫ x, B log₂(1 + x) d(expMeasure rS)` as `rP → 0⁺` (`γ_{0P} → ∞`). -/
theorem tendsto_ergodicRateRSMA_nhdsGT_zero {B θP rS : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) :
    Filter.Tendsto (fun rP ↦ ergodicRateRSMA B θP rS rP) (𝓝[>] 0)
      (𝓝 (∫ x, B * Real.logb 2 (1 + x) ∂ProbabilityTheory.expMeasure rS)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_ergodicRateQoS_nhdsGT_zero hB hθP hrS) tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with rP (hrP : 0 < rP)
    exact (ergodicRateQoS_lt_ergodicRateRSMA hB hθP hrS hrP).le
  · filter_upwards [self_mem_nhdsWithin] with rP (hrP : 0 < rP)
    exact ergodicRateRSMA_le_singleUser hB hθP hrS hrP

/-- High-PU-SNR asymptotic limit `ergodicRateSIC B θP rS rP →
∫ x, B log₂(1 + x) d(expMeasure rS)` as `rP → 0⁺` (`γ_{0P} → ∞`). -/
theorem tendsto_ergodicRateSIC_nhdsGT_zero {B θP rS : ℝ} (hB : 0 < B) (hθP : 0 < θP)
    (hrS : 0 < rS) :
    Filter.Tendsto (fun rP ↦ ergodicRateSIC B θP rS rP) (𝓝[>] 0)
      (𝓝 (∫ x, B * Real.logb 2 (1 + x) ∂ProbabilityTheory.expMeasure rS)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_ergodicRateQoS_nhdsGT_zero hB hθP hrS)
    (tendsto_ergodicRateRSMA_nhdsGT_zero hB hθP hrS) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with rP (hrP : 0 < rP)
    exact (ergodicRateQoS_lt_ergodicRateSIC hB hθP hrS hrP).le
  · filter_upwards [self_mem_nhdsWithin] with rP (hrP : 0 < rP)
    exact (ergodicRateSIC_lt_ergodicRateRSMA hB hθP hrS hrP).le

/-- Exact evaluation of the path-loss coefficients and exponential SNR rates at the concrete
benchmark parameters `d0 = 1`, `u = 2`, `dP = 1`, `dS = 2`, `γ0P = 100`, `γ0S = 100`. -/
lemma sectionIV_benchmark_rates :
    pathLoss 1 2 1 = 1 ∧ pathLoss 1 2 2 = 1 / 4 ∧
      1 / (100 * pathLoss 1 2 1) = (1 / 100 : ℝ) ∧
      1 / (100 * pathLoss 1 2 2) = (1 / 25 : ℝ) := by
  have hlP : pathLoss 1 2 1 = 1 := by
    rw [pathLoss_def]; norm_num
  have hlS : pathLoss 1 2 2 = 1 / 4 := by
    rw [pathLoss_def, div_one, Real.rpow_neg (by norm_num)]
    norm_num
  refine ⟨hlP, hlS, ?_, ?_⟩
  · rw [hlP]; norm_num
  · rw [hlS]; norm_num

/-- Joint instantiation of the protocol ergodic-rate hierarchy, expected secondary-user
transmit-power reduction, and rate-scaled Gauss–Laguerre quadrature convergence at the concrete
benchmark parameters `d0 = 1`, `dP = 1`, `dS = 2`, `u = 2`, `B = 1`, `Rth = 5 / 2`, `γ0S = 100`,
`γ0P = 100`, and `pS = 1`. -/
theorem sectionIV_benchmark_instantiation :
    let lP := pathLoss 1 2 1
    let lS := pathLoss 1 2 2
    let θP := sinrThreshold 1 (5 / 2)
    let rP := 1 / (100 * lP)
    let rS := 1 / (100 * lS)
    ergodicRateCSI 1 rS rP < ergodicRateSIC 1 θP rS rP ∧
      ergodicRateQoS 1 θP rS rP < ergodicRateSIC 1 θP rS rP ∧
      ergodicRateSIC 1 θP rS rP < ergodicRateRSMA 1 θP rS rP ∧
      expectedSuPowerSIC θP rS rP 1 < 1 ∧
      Filter.Tendsto (fun n : ℕ ↦ crRsmaScaledApprox (n + 1) 1 θP rS rP)
        Filter.atTop (𝓝 (ergodicRateRSMA 1 θP rS rP)) ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦ crSicScaledApprox (rS / 2) rP p.1 p.2 1 θP rS rP)
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 (ergodicRateSIC 1 θP rS rP)) := by
  intro lP lS θP rP rS
  have ⟨hlP, hlS, hrP_eq, hrS_eq⟩ := sectionIV_benchmark_rates
  have hθP : 0 < θP := sinrThreshold_pos one_pos (by norm_num)
  have hrP : 0 < rP := by dsimp only [rP, lP]; rw [hrP_eq]; norm_num
  have hrS : 0 < rS := by dsimp only [rS, lS]; rw [hrS_eq]; norm_num
  refine ⟨ergodicRateCSI_lt_ergodicRateSIC one_pos hθP hrS hrP,
    ergodicRateQoS_lt_ergodicRateSIC one_pos hθP hrS hrP,
    ergodicRateSIC_lt_ergodicRateRSMA one_pos hθP hrS hrP,
    expectedSuPowerSIC_lt_pS hθP hrS hrP one_pos,
    tendsto_crRsmaScaledApprox one_pos hθP hrS hrP,
    tendsto_crSicScaledApprox one_pos hθP (half_pos hrS) (half_lt_self hrS) hrP le_rfl⟩

/-- Unscaled Gauss–Laguerre quadrature convergence for both `CR-RSMA` (`crRsmaApprox`) and
`CR-SIC` (`crSicApprox`) at the concrete Section IV benchmark parameters `d0 = 1`, `dP = 1`,
`dS = 2`, `u = 2`, `B = 1`, `Rth = 5 / 2`, `γ0S = 100`, `γ0P = 100` (where `rS = 1 / 25 < 1` and
`rP = 1 / 100 < 1`). -/
theorem sectionIV_benchmark_unscaled_convergence :
    let lP := pathLoss 1 2 1
    let lS := pathLoss 1 2 2
    let θP := sinrThreshold 1 (5 / 2)
    let rP := 1 / (100 * lP)
    let rS := 1 / (100 * lS)
    Filter.Tendsto (fun n : ℕ ↦ crRsmaApprox (n + 1) 1 θP rS rP)
        Filter.atTop (𝓝 (ergodicRateRSMA 1 θP rS rP)) ∧
      Filter.Tendsto (fun p : ℕ × ℕ ↦ crSicApprox p.1 p.2 1 θP rS rP)
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 (ergodicRateSIC 1 θP rS rP)) := by
  intro lP lS θP rP rS
  have ⟨_, _, hrP_eq, hrS_eq⟩ := sectionIV_benchmark_rates
  have hθP : 0 < θP := sinrThreshold_pos one_pos (by norm_num)
  have hrP : 0 < rP := by dsimp only [rP, lP]; rw [hrP_eq]; norm_num
  have hrS : 0 < rS := by dsimp only [rS, lS]; rw [hrS_eq]; norm_num
  exact ⟨tendsto_crRsmaApprox one_pos hθP hrS hrP, tendsto_crSicApprox one_pos hθP hrS hrP⟩

end BaselinesAndAsymptotics

end Papers.arxiv_2204_05825
