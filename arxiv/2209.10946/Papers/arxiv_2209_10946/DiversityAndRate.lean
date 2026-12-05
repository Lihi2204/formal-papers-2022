module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Haichuan Ding, Shaodan Ma,
   Kam-Weng Tam, Su Pan, "Inverse Moment Matching Based Analysis of Cooperative HARQ-IR over
   Time-Correlated Nakagami Fading Channels", arXiv:2209.10946 (v1),
   https://arxiv.org/abs/2209.10946. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10946.ChannelModel
public import Papers.arxiv_2209_10946.OutageRepresentation
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.LauricellaConfluent
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Diversity Order and Optimal Rate Selection for Cooperative HARQ-IR

Formalizes the equal transmit SNR model, outage probability bounds via the sum of cooperative link
SNRs, the exact confluent Lauricella $\Phi_2^{(M)}$ CDF representation for correlated Gamma sums
(Theorem 3), the full diversity order $d = Mm$ under time-correlated Nakagami-$m$ fading, the
reduced quasi-static diversity orders ($m$ for $M = 1$ and $2m$ for $M > 1$), and the long-term
average throughput (LTAT) rate-selection optimization problem (`arXiv:2209.10946v1`).

## Main declarations

* `Papers.«arxiv-2209.10946».equalSNROutageProb`,
  `Papers.«arxiv-2209.10946».equalSNRCondOutageProb`,
  `Papers.«arxiv-2209.10946».equalSNROutageProb_bounds`, `Papers.«arxiv-2209.10946».coopSNRSum`,
  `Papers.«arxiv-2209.10946».coopShiftedSNRProd_bounds`,
  `Papers.«arxiv-2209.10946».coopSNRSumMeasure`,
  `Papers.«arxiv-2209.10946».equalSNRCondOutageProb_bounds`: equal transmit SNR model and
  sum-SNR sandwich bounds.
* `Papers.«arxiv-2209.10946».coopCorrMatrix`, `Papers.«arxiv-2209.10946».coopScaleMatrix`,
  `Papers.«arxiv-2209.10946».coopChannelMatrix`, `Papers.«arxiv-2209.10946».coopSymMatrix`,
  `Papers.«arxiv-2209.10946».coopEigenvalues`,
  `Papers.«arxiv-2209.10946».cdf_coopSNRSum_eq_lauricellaPhi2`: block-diagonal correlation
  matrices, spectral factorization, and exact confluent Lauricella CDF (Theorem 3).
* `Papers.«arxiv-2209.10946».tendsto_lauricellaPhi2_div_gammaT`,
  `Papers.«arxiv-2209.10946».tendsto_neg_log_cdf_coopSNRSum_div_log`,
  `Papers.«arxiv-2209.10946».tendsto_diversityOrder_eq_mul`,
  `Papers.«arxiv-2209.10946».quasiStaticOutageProb`,
  `Papers.«arxiv-2209.10946».tendsto_quasiStaticDiversity_one`,
  `Papers.«arxiv-2209.10946».tendsto_quasiStaticDiversity_gt_one`: diversity order $d = Mm$ under
  time-correlated fading and $m$ / $2m$ under quasi-static fading.
* `Papers.«arxiv-2209.10946».ltat`, `Papers.«arxiv-2209.10946».ltat_continuous`,
  `Papers.«arxiv-2209.10946».exists_max_ltat_of_outage_constraint`,
  `Papers.«arxiv-2209.10946».optimalLTAT`, `Papers.«arxiv-2209.10946».optimalLTAT_mono`: LTAT,
  continuity, existence of an outage-constrained optimal rate, and threshold monotonicity.

## Source correspondence

* `TVT_round2.tex` (`arXiv:2209.10946v1`):
  - Section IV (`\label{sec:div_ord}`), `\label{eqn:diver_def}`–`\label{eqn:inf_gamm_conf}`,
    Theorem 3 (`\label{theorem:CDF}`), footnote 3:
    `equalSNROutageProb`, `equalSNRCondOutageProb`, `equalSNROutageProb_bounds`, `coopSNRSum`,
    `coopShiftedSNRProd_bounds`, `coopSNRSumMeasure`, `equalSNRCondOutageProb_bounds`,
    `coopCorrMatrix`, `coopScaleMatrix`, `coopChannelMatrix`, `coopEigenvalues`,
    `cdf_coopSNRSum_eq_lauricellaPhi2`, `tendsto_lauricellaPhi2_div_gammaT`,
    `tendsto_neg_log_cdf_coopSNRSum_div_log`, `tendsto_diversityOrder_eq_mul`,
    `quasiStaticOutageProb`, `tendsto_quasiStaticDiversity_one`,
    `tendsto_quasiStaticDiversity_gt_one`.
  - Section V-B (`\label{eqn_LTAT_def}`–`\label{eqn_op}`):
    `ltat`, `ltat_nonneg`, `ltat_le_rate`, `ltat_zero`, `ltat_continuous`,
    `exists_max_ltat_of_outage_constraint`, `optimalLTAT`, `optimalLTAT_mono`.

## Formalization notes

* None in this module.
-/

public section
noncomputable section
namespace Papers.arxiv_2209_10946

open Filter Function MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators Topology Matrix

/-! ### Section 1: Equal Transmit SNR Model and Outage Bounds -/

/-- Overall cooperative HARQ-IR outage probability under equal transmit SNR `γ_T`. -/
def equalSNROutageProb {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ)
    (R γ_T : ℝ) : ℝ :=
  outageProb m (fun l ↦ γ_T * Ω_SD l) lam_SD (fun l ↦ γ_T * Ω_SR l) lam_SR
    (fun l ↦ γ_T * Ω_RD l) lam_RD M R
/-- Unfolding formula for `equalSNROutageProb`. -/
theorem equalSNROutageProb_def {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ)
    (R γ_T : ℝ) : equalSNROutageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD R γ_T =
    outageProb m (fun l ↦ γ_T * Ω_SD l) lam_SD (fun l ↦ γ_T * Ω_SR l) lam_SR
      (fun l ↦ γ_T * Ω_RD l) lam_RD M R := (rfl)
/-- Conditional cooperative HARQ-IR outage probability given `BC = r` under equal transmit SNR. -/
def equalSNRCondOutageProb {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ)
    (r : ℕ) (R γ_T : ℝ) : ℝ :=
  condOutageProb m (fun l ↦ γ_T * Ω_SD l) lam_SD (fun l ↦ γ_T * Ω_RD l) lam_RD M r R
/-- Unfolding formula for `equalSNRCondOutageProb`. -/
theorem equalSNRCondOutageProb_def {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ)
    (r : ℕ) (R γ_T : ℝ) : equalSNRCondOutageProb m Ω_SD lam_SD Ω_RD lam_RD r R γ_T =
    condOutageProb m (fun l ↦ γ_T * Ω_SD l) lam_SD (fun l ↦ γ_T * Ω_RD l) lam_RD M r R := (rfl)

/-- Sandwich bounds on `equalSNROutageProb` by the min and max of `equalSNRCondOutageProb`
over `r ∈ [1, M]`. -/
theorem equalSNROutageProb_bounds {M : ℕ} (hM : 1 ≤ M) {m : ℝ}
    {Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ} {R γ_T : ℝ} (hR : 0 < R) (hm : 0 < m)
    (hΩ_SR : ∀ l, 0 < Ω_SR l) (hlam_SR : ∀ l, |lam_SR l| < 1) (hγT : 0 < γ_T) :
    (Finset.Icc 1 M).inf' (Finset.nonempty_Icc.mpr hM)
        (fun r ↦ equalSNRCondOutageProb m Ω_SD lam_SD Ω_RD lam_RD r R γ_T) ≤
      equalSNROutageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD R γ_T ∧
    equalSNROutageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD R γ_T ≤
      (Finset.Icc 1 M).sup' (Finset.nonempty_Icc.mpr hM)
        (fun r ↦ equalSNRCondOutageProb m Ω_SD lam_SD Ω_RD lam_RD r R γ_T) := by
  have hne := Finset.nonempty_Icc.mpr hM
  have hsum := sum_broadcastProb_eq_one hM hR hm (fun l ↦ mul_pos hγT (hΩ_SR l)) hlam_SR
  rw [equalSNROutageProb_def, outageProb_eq_sum]
  constructor
  · calc _ = ∑ r ∈ Finset.Icc 1 M, (Finset.Icc 1 M).inf' hne
            (fun r ↦ equalSNRCondOutageProb m Ω_SD lam_SD Ω_RD lam_RD r R γ_T) *
              broadcastProb m (fun l ↦ γ_T * Ω_SR l) lam_SR M r R := by
            rw [← Finset.mul_sum, hsum, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right
            (Finset.inf'_le _ hr) (broadcastProb_nonneg _ _ _ _ _ _)
  · calc _ ≤ ∑ r ∈ Finset.Icc 1 M, (Finset.Icc 1 M).sup' hne
            (fun r ↦ equalSNRCondOutageProb m Ω_SD lam_SD Ω_RD lam_RD r R γ_T) *
              broadcastProb m (fun l ↦ γ_T * Ω_SR l) lam_SR M r R :=
            Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right
              (Finset.le_sup' (f := fun r ↦
                equalSNRCondOutageProb m Ω_SD lam_SD Ω_RD lam_RD r R γ_T) hr)
              (broadcastProb_nonneg _ _ _ _ _ _)
      _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]

/-- Combined cooperative link SNR sum `∑_{l < r} γ_SD l + ∑_{l ≥ r} γ_RD l`. -/
def coopSNRSum {M : ℕ} (r : ℕ) (γ_SD γ_RD : Fin M → ℝ) : ℝ :=
  (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < r), γ_SD l) +
    (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ r ≤ (l : ℕ)), γ_RD l)
/-- Unfolding formula for `coopSNRSum`. -/
theorem coopSNRSum_def {M : ℕ} (r : ℕ) (γ_SD γ_RD : Fin M → ℝ) :
    coopSNRSum r γ_SD γ_RD =
      (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < r), γ_SD l) +
        (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ r ≤ (l : ℕ)), γ_RD l) := (rfl)
/-- `coopSNRSum r` is jointly Borel measurable on `(Fin M → ℝ) × (Fin M → ℝ)`. -/
@[fun_prop] theorem measurable_coopSNRSum {M : ℕ} (r : ℕ) :
    Measurable (fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ coopSNRSum r p.1 p.2) := by
  simp_rw [coopSNRSum_def]; fun_prop

private lemma coopSNRSum_eq_sum_ite {M : ℕ} (r : ℕ) (γ_SD γ_RD : Fin M → ℝ) :
    coopSNRSum r γ_SD γ_RD = ∑ l : Fin M, if (l : ℕ) < r then γ_SD l else γ_RD l := by
  rw [coopSNRSum_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun l : Fin M ↦ (l : ℕ) < r)]
  congr 1
  · exact Finset.sum_congr rfl fun l hl ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hl).2 h).symm
  · exact Finset.sum_congr (by ext l; simp [not_lt]) fun l hl ↦
      (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hl).2).symm

private lemma coopShiftedSNRProd_eq_prod_ite {M : ℕ} (r : ℕ) (γ_SD γ_RD : Fin M → ℝ) :
    coopShiftedSNRProd M r γ_SD γ_RD =
      ∏ l : Fin M, (1 + if (l : ℕ) < r then γ_SD l else γ_RD l) := by
  rw [coopShiftedSNRProd_def, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun l : Fin M ↦ (l : ℕ) < r)]
  congr 1
  · exact Finset.prod_congr rfl fun l hl ↦
      congrArg (1 + ·) (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hl).2 h).symm
  · exact Finset.prod_congr (by ext l; simp [not_lt]) fun l hl ↦
      congrArg (1 + ·) (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hl).2).symm

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) : 1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    nlinarith [hx a (Finset.mem_cons_self a s),
      Finset.sum_nonneg fun i hi ↦ hx i (Finset.mem_cons.mpr (.inr hi)),
      ih fun i hi ↦ hx i (Finset.mem_cons.mpr (.inr hi))]

/-- Linear lower bound and AM--GM upper bound relating `coopShiftedSNRProd` and `coopSNRSum`. -/
theorem coopShiftedSNRProd_bounds {M : ℕ} (hM : 0 < M) (r : ℕ) {γ_SD γ_RD : Fin M → ℝ}
    (hSD : ∀ l, 0 ≤ γ_SD l) (hRD : ∀ l, 0 ≤ γ_RD l) :
    1 + coopSNRSum r γ_SD γ_RD ≤ coopShiftedSNRProd M r γ_SD γ_RD ∧
      coopShiftedSNRProd M r γ_SD γ_RD ≤ (1 + (M : ℝ)⁻¹ * coopSNRSum r γ_SD γ_RD) ^ M := by
  let x : Fin M → ℝ := fun l ↦ if (l : ℕ) < r then γ_SD l else γ_RD l
  have hx : ∀ l, 0 ≤ x l := fun l ↦ by dsimp only [x]; split_ifs <;> [exact hSD l; exact hRD l]
  rw [coopSNRSum_eq_sum_ite, coopShiftedSNRProd_eq_prod_ite]
  refine ⟨one_add_sum_le_prod_one_add Finset.univ fun l _ ↦ hx l, ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin M ↦ (M : ℝ)⁻¹)
    (fun l ↦ 1 + x l) (fun _ _ ↦ by positivity) (by simp [Finset.sum_const, hM_pos.ne'])
    (fun l _ ↦ by linarith [hx l])
  have hprod_nn : 0 ≤ ∏ l : Fin M, (1 + x l) := Finset.prod_nonneg fun l _ ↦ by linarith [hx l]
  have hrpow : ∏ i : Fin M, (1 + x i) ^ (M : ℝ)⁻¹ = (∏ i : Fin M, (1 + x i)) ^ (M : ℝ)⁻¹ :=
    Real.finsetProd_rpow Finset.univ (fun l ↦ 1 + x l) (fun l _ ↦ by linarith [hx l]) (M : ℝ)⁻¹
  rw [hrpow, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_one, mul_add, inv_mul_cancel₀ hM_pos.ne'] at ham
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nn _) ham M
  rwa [← Real.rpow_natCast ((∏ l : Fin M, (1 + x l)) ^ (M : ℝ)⁻¹),
    ← Real.rpow_mul hprod_nn, inv_mul_cancel₀ hM_pos.ne', Real.rpow_one] at hpow

/-- Probability distribution of the combined cooperative SNR sum `coopSNRSum r` under equal
transmit SNR `γ_T`. -/
def coopSNRSumMeasure {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ)
    (r : ℕ) (γ_T : ℝ) : Measure ℝ :=
  ((bealieuGammaMeasure m (fun l ↦ γ_T * Ω_SD l) lam_SD).prod
    (bealieuGammaMeasure m (fun l ↦ γ_T * Ω_RD l) lam_RD)).map (fun p ↦ coopSNRSum r p.1 p.2)
/-- Unfolding formula for `coopSNRSumMeasure`. -/
theorem coopSNRSumMeasure_def {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ)
    (r : ℕ) (γ_T : ℝ) : coopSNRSumMeasure m Ω_SD lam_SD Ω_RD lam_RD r γ_T =
    ((bealieuGammaMeasure m (fun l ↦ γ_T * Ω_SD l) lam_SD).prod
      (bealieuGammaMeasure m (fun l ↦ γ_T * Ω_RD l) lam_RD)).map
        (fun p ↦ coopSNRSum r p.1 p.2) := (rfl)

private lemma ae_pos_prod_bealieuGamma_aux {M : ℕ} (m : ℝ) (Ω₁ lam₁ Ω₂ lam₂ : Fin M → ℝ) :
    ∀ᵐ p ∂((bealieuGammaMeasure m Ω₁ lam₁).prod (bealieuGammaMeasure m Ω₂ lam₂)),
      (∀ l, 0 < p.1 l) ∧ (∀ l, 0 < p.2 l) := by
  rw [ae_iff]; refine measure_mono_null (t := ({γ | ¬ ∀ l, 0 < γ l} ×ˢ Set.univ) ∪
      (Set.univ ×ˢ {γ | ¬ ∀ l, 0 < γ l})) (fun p hp ↦ (not_and_or.mp hp).imp (⟨·, trivial⟩)
        (⟨trivial, ·⟩)) (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, ae_iff.mp (bealieuGammaMeasure_ae_pos m Ω₁ lam₁), zero_mul]
  · rw [Measure.prod_prod, ae_iff.mp (bealieuGammaMeasure_ae_pos m Ω₂ lam₂), mul_zero]

/-- Conditional outage probability sandwich bounds in terms of the CDF of `coopSNRSumMeasure`. -/
theorem equalSNRCondOutageProb_bounds {M : ℕ} (hM : 0 < M) {m : ℝ}
    {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ} (r : ℕ) (R : ℝ) {γ_T : ℝ}
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) (hγT : 0 < γ_T) :
    cdf (coopSNRSumMeasure m Ω_SD lam_SD Ω_RD lam_RD r γ_T)
        ((M : ℝ) * ((2 : ℝ) ^ (R / (M : ℝ)) - 1)) ≤
      equalSNRCondOutageProb m Ω_SD lam_SD Ω_RD lam_RD r R γ_T ∧
    equalSNRCondOutageProb m Ω_SD lam_SD Ω_RD lam_RD r R γ_T ≤
      cdf (coopSNRSumMeasure m Ω_SD lam_SD Ω_RD lam_RD r γ_T) ((2 : ℝ) ^ R - 1) := by
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm (fun l ↦ mul_pos hγT (hΩ_SD l)) hlam_SD
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm (fun l ↦ mul_pos hγT (hΩ_RD l)) hlam_RD
  let μ := (bealieuGammaMeasure m (fun l ↦ γ_T * Ω_SD l) lam_SD).prod
    (bealieuGammaMeasure m (fun l ↦ γ_T * Ω_RD l) lam_RD)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hcdf (y : ℝ) : cdf (coopSNRSumMeasure m Ω_SD lam_SD Ω_RD lam_RD r γ_T) y =
      μ.real {p | coopSNRSum r p.1 p.2 ≤ y} := by
    rw [coopSNRSumMeasure_def, Measure.cdf_map _ _ (measurable_coopSNRSum r).aemeasurable]; rfl
  rw [hcdf, hcdf, equalSNRCondOutageProb_def, condOutageProb_eq_coopShiftedSNRProd_le]
  constructor <;> refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
  · filter_upwards [ae_pos_prod_bealieuGamma_aux m (fun l ↦ γ_T * Ω_SD l) lam_SD
      (fun l ↦ γ_T * Ω_RD l) lam_RD] with p ⟨h1, h2⟩ hp
    have hupper := (coopShiftedSNRProd_bounds hM r (fun l ↦ (h1 l).le) (fun l ↦ (h2 l).le)).2
    have hmul := mul_le_mul_of_nonneg_left hp (inv_pos.mpr hM_pos).le
    rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul] at hmul
    have hsum_nn : 0 ≤ coopSNRSum r p.1 p.2 := by
      rw [coopSNRSum_eq_sum_ite]
      exact Finset.sum_nonneg fun l _ ↦ by split_ifs <;> [exact (h1 l).le; exact (h2 l).le]
    have hbase : 1 + (M : ℝ)⁻¹ * coopSNRSum r p.1 p.2 ≤ (2 : ℝ) ^ (R / (M : ℝ)) := by linarith
    exact hupper.trans ((pow_le_pow_left₀ (by positivity) hbase M).trans_eq (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, div_mul_cancel₀ _ hM_pos.ne']))
  · filter_upwards [ae_pos_prod_bealieuGamma_aux m (fun l ↦ γ_T * Ω_SD l) lam_SD
      (fun l ↦ γ_T * Ω_RD l) lam_RD] with p ⟨h1, h2⟩ hp
    have hlower := (coopShiftedSNRProd_bounds hM r (fun l ↦ (h1 l).le) (fun l ↦ (h2 l).le)).1
    change coopShiftedSNRProd M r p.1 p.2 ≤ (2 : ℝ) ^ R at hp
    change coopSNRSum r p.1 p.2 ≤ (2 : ℝ) ^ R - 1; linarith

/-! ### Section 2: Block-Diagonal Correlation Matrix, Eigenvalues, and Theorem 3 -/

/-- Block-diagonal correlation matrix `E` of the cooperative SNR vector. -/
def coopCorrMatrix {M : ℕ} (lam_SD lam_RD : Fin M → ℝ) (r : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j : Fin M ↦
    if i = j then 1
    else if (i : ℕ) < r ∧ (j : ℕ) < r then |lam_SD i| * |lam_SD j|
    else if r ≤ (i : ℕ) ∧ r ≤ (j : ℕ) then |lam_RD i| * |lam_RD j|
    else 0
/-- Unfolding formula for `coopCorrMatrix`. -/
theorem coopCorrMatrix_def {M : ℕ} (lam_SD lam_RD : Fin M → ℝ) (r : ℕ) :
    coopCorrMatrix lam_SD lam_RD r = Matrix.of fun i j : Fin M ↦
      if i = j then 1
      else if (i : ℕ) < r ∧ (j : ℕ) < r then |lam_SD i| * |lam_SD j|
      else if r ≤ (i : ℕ) ∧ r ≤ (j : ℕ) then |lam_RD i| * |lam_RD j|
      else 0 := (rfl)
/-- Entrywise evaluation of `coopCorrMatrix`. -/
@[simp, grind =] theorem coopCorrMatrix_apply {M : ℕ} (lam_SD lam_RD : Fin M → ℝ) (r : ℕ)
    (i j : Fin M) : coopCorrMatrix lam_SD lam_RD r i j =
      if i = j then 1
      else if (i : ℕ) < r ∧ (j : ℕ) < r then |lam_SD i| * |lam_SD j|
      else if r ≤ (i : ℕ) ∧ r ≤ (j : ℕ) then |lam_RD i| * |lam_RD j|
      else 0 := (rfl)
/-- Diagonal channel-scale matrix `F` with entries `Ω_SD i / m` (`i < r`) and `Ω_RD i / m`
(`i ≥ r`). -/
def coopScaleMatrix {M : ℕ} (m : ℝ) (Ω_SD Ω_RD : Fin M → ℝ) (r : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal fun i : Fin M ↦ if (i : ℕ) < r then Ω_SD i / m else Ω_RD i / m
/-- Unfolding formula for `coopScaleMatrix`. -/
theorem coopScaleMatrix_def {M : ℕ} (m : ℝ) (Ω_SD Ω_RD : Fin M → ℝ) (r : ℕ) :
    coopScaleMatrix m Ω_SD Ω_RD r =
      Matrix.diagonal fun i : Fin M ↦ if (i : ℕ) < r then Ω_SD i / m else Ω_RD i / m := (rfl)
/-- Cooperative channel matrix `B = F * E`. -/
def coopChannelMatrix {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ) (r : ℕ) :
    Matrix (Fin M) (Fin M) ℝ :=
  coopScaleMatrix m Ω_SD Ω_RD r * coopCorrMatrix lam_SD lam_RD r
/-- Unfolding formula for `coopChannelMatrix`. -/
theorem coopChannelMatrix_def {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ) (r : ℕ) :
    coopChannelMatrix m Ω_SD lam_SD Ω_RD lam_RD r =
      coopScaleMatrix m Ω_SD Ω_RD r * coopCorrMatrix lam_SD lam_RD r := (rfl)
/-- `coopCorrMatrix` is symmetric. -/
theorem coopCorrMatrix_isSymm {M : ℕ} (lam_SD lam_RD : Fin M → ℝ) (r : ℕ) :
    (coopCorrMatrix lam_SD lam_RD r).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, coopCorrMatrix_apply, eq_comm, and_comm, mul_comm]

private lemma coopCorrMatrix_eq_diag_add_rank2 {M : ℕ} (lam_SD lam_RD : Fin M → ℝ) (r : ℕ) :
    coopCorrMatrix lam_SD lam_RD r =
      Matrix.diagonal (fun i : Fin M ↦ if (i : ℕ) < r then 1 - lam_SD i ^ 2 else 1 - lam_RD i ^ 2) +
        Matrix.vecMulVec (fun i : Fin M ↦ if (i : ℕ) < r then |lam_SD i| else 0)
          (fun i : Fin M ↦ if (i : ℕ) < r then |lam_SD i| else 0) +
        Matrix.vecMulVec (fun i : Fin M ↦ if r ≤ (i : ℕ) then |lam_RD i| else 0)
          (fun i : Fin M ↦ if r ≤ (i : ℕ) then |lam_RD i| else 0) := by
  ext i j
  simp only [coopCorrMatrix_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply]
  by_cases hij : i = j
  · subst hij; by_cases hi : (i : ℕ) < r
    · simp only [↓reduceIte, hi, hi.not_ge, ← sq, sq_abs]; ring
    · simp only [↓reduceIte, hi, not_lt.mp hi, ← sq, sq_abs]; ring
  · simp only [hij, ↓reduceIte, zero_add]
    by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r <;>
      simp [hi, hj, not_lt.mp]

/-- Whenever `|lam_SD l| < 1` and `|lam_RD l| < 1`, `coopCorrMatrix` is positive definite. -/
theorem coopCorrMatrix_posDef {M : ℕ} {lam_SD lam_RD : Fin M → ℝ} (r : ℕ)
    (hlam_SD : ∀ l, |lam_SD l| < 1) (hlam_RD : ∀ l, |lam_RD l| < 1) :
    (coopCorrMatrix lam_SD lam_RD r).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact coopCorrMatrix_isSymm lam_SD lam_RD r) fun v hv ↦ ?_
  let d : Fin M → ℝ := fun i ↦ if (i : ℕ) < r then 1 - lam_SD i ^ 2 else 1 - lam_RD i ^ 2
  let u₁ : Fin M → ℝ := fun i ↦ if (i : ℕ) < r then |lam_SD i| else 0
  let u₂ : Fin M → ℝ := fun i ↦ if r ≤ (i : ℕ) then |lam_RD i| else 0
  have hd_pos : ∀ i, 0 < d i := fun i ↦ by
    dsimp only [d]; split_ifs
    · nlinarith [sq_abs (lam_SD i), hlam_SD i, abs_nonneg (lam_SD i)]
    · nlinarith [sq_abs (lam_RD i), hlam_RD i, abs_nonneg (lam_RD i)]
  have hquad : star v ⬝ᵥ (coopCorrMatrix lam_SD lam_RD r *ᵥ v) =
      (∑ i, d i * v i ^ 2) + (∑ i, u₁ i * v i) ^ 2 + (∑ i, u₂ i * v i) ^ 2 := by
    rw [coopCorrMatrix_eq_diag_add_rank2]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.vecMulVec_apply, add_mul, Finset.sum_add_distrib, mul_add]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [d, ite_mul, zero_mul]; ring
      · rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [u₁]; ring
    · rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [u₂]; ring
  rw [hquad]; obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hv
  have hsum_pos : 0 < ∑ i, d i * v i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd_pos i).le (sq_nonneg _))
      ⟨l₀, Finset.mem_univ l₀, mul_pos (hd_pos l₀) (sq_pos_iff.mpr hl₀)⟩
  nlinarith [sq_nonneg (∑ i, u₁ i * v i), sq_nonneg (∑ i, u₂ i * v i)]

/-- Symmetric matrix `F^{1/2} * E * F^{1/2}` similar to `coopChannelMatrix`. -/
def coopSymMatrix {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ) (r : ℕ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (fun i : Fin M ↦ Real.sqrt (if (i : ℕ) < r then Ω_SD i / m else Ω_RD i / m)) *
    coopCorrMatrix lam_SD lam_RD r *
    Matrix.diagonal (fun i : Fin M ↦ Real.sqrt (if (i : ℕ) < r then Ω_SD i / m else Ω_RD i / m))
/-- Unfolding formula for `coopSymMatrix`. -/
theorem coopSymMatrix_def {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ) (r : ℕ) :
    coopSymMatrix m Ω_SD lam_SD Ω_RD lam_RD r =
      Matrix.diagonal (fun i : Fin M ↦ Real.sqrt (if (i : ℕ) < r then Ω_SD i / m else Ω_RD i / m)) *
        coopCorrMatrix lam_SD lam_RD r *
        Matrix.diagonal (fun i : Fin M ↦
          Real.sqrt (if (i : ℕ) < r then Ω_SD i / m else Ω_RD i / m)) := (rfl)
/-- `coopSymMatrix` is Hermitian (real symmetric). -/
theorem coopSymMatrix_isHermitian {M : ℕ} (m : ℝ)
    (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ) (r : ℕ) :
    (coopSymMatrix m Ω_SD lam_SD Ω_RD lam_RD r).IsHermitian := by
  rw [coopSymMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hE : (coopCorrMatrix lam_SD lam_RD r)ᴴ = coopCorrMatrix lam_SD lam_RD r := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact coopCorrMatrix_isSymm lam_SD lam_RD r
  rw [hE, show (star fun i : Fin M ↦ Real.sqrt (if (i : ℕ) < r then Ω_SD i / m else Ω_RD i / m)) =
    fun i : Fin M ↦ Real.sqrt (if (i : ℕ) < r then Ω_SD i / m else Ω_RD i / m) from
    funext fun _ ↦ star_trivial _]
/-- Eigenvalues of `coopChannelMatrix`, realized via the spectral theorem on `coopSymMatrix`. -/
def coopEigenvalues {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ) (r : ℕ) : Fin M → ℝ :=
  Matrix.IsHermitian.eigenvalues (coopSymMatrix_isHermitian m Ω_SD lam_SD Ω_RD lam_RD r)
/-- Unfolding formula for `coopEigenvalues`. -/
theorem coopEigenvalues_def {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ) (r : ℕ) :
    coopEigenvalues m Ω_SD lam_SD Ω_RD lam_RD r =
      Matrix.IsHermitian.eigenvalues (coopSymMatrix_isHermitian m Ω_SD lam_SD Ω_RD lam_RD r) :=
  (rfl)

private lemma coopSymMatrix_posDef {M : ℕ} {m : ℝ} {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ} (r : ℕ)
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) :
    (coopSymMatrix m Ω_SD lam_SD Ω_RD lam_RD r).PosDef := by
  let g : Fin M → ℝ := fun i ↦ Real.sqrt (if (i : ℕ) < r then Ω_SD i / m else Ω_RD i / m)
  have hg_pos : ∀ i, 0 < g i := fun i ↦ Real.sqrt_pos.mpr (by
    split_ifs <;> [exact div_pos (hΩ_SD i) hm; exact div_pos (hΩ_RD i) hm])
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (coopSymMatrix_isHermitian m Ω_SD lam_SD Ω_RD lam_RD r) fun v hv ↦ ?_
  have hDv_ne : Matrix.diagonal g *ᵥ v ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by
    have hi := congrFun h0 i
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at hi
    exact hi.resolve_left (hg_pos i).ne')
  have hquad : star v ⬝ᵥ (coopSymMatrix m Ω_SD lam_SD Ω_RD lam_RD r *ᵥ v) =
      star (Matrix.diagonal g *ᵥ v) ⬝ᵥ
        (coopCorrMatrix lam_SD lam_RD r *ᵥ (Matrix.diagonal g *ᵥ v)) := by
    rw [coopSymMatrix_def]
    simp only [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct,
      Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hquad]; exact (coopCorrMatrix_posDef r hlam_SD hlam_RD).dotProduct_mulVec_pos hDv_ne

/-- All eigenvalues of `coopChannelMatrix` are strictly positive. -/
theorem coopEigenvalues_pos {M : ℕ} {m : ℝ} {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ} (r : ℕ)
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) (k : Fin M) :
    0 < coopEigenvalues m Ω_SD lam_SD Ω_RD lam_RD r k :=
  (coopSymMatrix_posDef r hm hΩ_SD hlam_SD hΩ_RD hlam_RD).eigenvalues_pos k

private lemma coopChannelMatrix_similarity {M : ℕ} {m : ℝ} {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ}
    (r : ℕ) (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hΩ_RD : ∀ l, 0 < Ω_RD l) :
    let g : Fin M → ℝ := fun i ↦ Real.sqrt (if (i : ℕ) < r then Ω_SD i / m else Ω_RD i / m)
    Matrix.diagonal g * Matrix.diagonal (fun i ↦ (g i)⁻¹) = 1 ∧
      coopChannelMatrix m Ω_SD lam_SD Ω_RD lam_RD r =
        Matrix.diagonal g * coopSymMatrix m Ω_SD lam_SD Ω_RD lam_RD r *
          Matrix.diagonal (fun i ↦ (g i)⁻¹) := by
  intro g
  have hg_pos : ∀ i, 0 < g i := fun i ↦ Real.sqrt_pos.mpr (by
    split_ifs <;> [exact div_pos (hΩ_SD i) hm; exact div_pos (hΩ_RD i) hm])
  have hDDinv : Matrix.diagonal g * Matrix.diagonal (fun i ↦ (g i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal,
      show (fun i ↦ g i * (g i)⁻¹) = fun _ ↦ (1 : ℝ) from funext fun i ↦ mul_inv_cancel₀
        (hg_pos i).ne', Matrix.diagonal_one]
  have hDD : Matrix.diagonal g * Matrix.diagonal g = coopScaleMatrix m Ω_SD Ω_RD r := by
    rw [Matrix.diagonal_mul_diagonal, coopScaleMatrix_def]
    refine congrArg Matrix.diagonal (funext fun i ↦ Real.mul_self_sqrt ?_)
    split_ifs <;> [exact (div_pos (hΩ_SD i) hm).le; exact (div_pos (hΩ_RD i) hm).le]
  refine ⟨hDDinv, ?_⟩
  rw [coopChannelMatrix_def, coopSymMatrix_def, ← hDD, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc, hDDinv, Matrix.mul_one]

/-- Product of `coopEigenvalues` equals `(coopChannelMatrix ...).det`. -/
theorem prod_coopEigenvalues_eq_det {M : ℕ} {m : ℝ} {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ} (r : ℕ)
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hΩ_RD : ∀ l, 0 < Ω_RD l) :
    ∏ k : Fin M, coopEigenvalues m Ω_SD lam_SD Ω_RD lam_RD r k =
      (coopChannelMatrix m Ω_SD lam_SD Ω_RD lam_RD r).det := by
  obtain ⟨hDDinv, hsim⟩ := coopChannelMatrix_similarity (lam_SD := lam_SD) (lam_RD := lam_RD)
    r hm hΩ_SD hΩ_RD
  rw [hsim, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hDDinv,
    Matrix.det_one, one_mul, coopEigenvalues_def]
  exact ((coopSymMatrix_isHermitian m Ω_SD lam_SD Ω_RD lam_RD r).det_eq_prod_eigenvalues).symm

/-- `coopChannelMatrix` has strictly positive determinant. -/
theorem coopChannelMatrix_det_pos {M : ℕ} {m : ℝ} {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ} (r : ℕ)
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) :
    0 < (coopChannelMatrix m Ω_SD lam_SD Ω_RD lam_RD r).det := by
  rw [← prod_coopEigenvalues_eq_det r hm hΩ_SD hΩ_RD]
  exact Finset.prod_pos fun k _ ↦ coopEigenvalues_pos r hm hΩ_SD hlam_SD hΩ_RD hlam_RD k

/-- Determinantal characteristic identity `(1 + s • (γ_T • B)).det = ∏ k, (1 + s * (γ_T * δ k))`. -/
theorem det_one_add_smul_coopChannelMatrix {M : ℕ} {m : ℝ}
    {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ} (r : ℕ) (hm : 0 < m)
    (hΩ_SD : ∀ l, 0 < Ω_SD l) (hΩ_RD : ∀ l, 0 < Ω_RD l) (s γ_T : ℝ) :
    ((1 : Matrix (Fin M) (Fin M) ℝ) +
        s • (γ_T • coopChannelMatrix m Ω_SD lam_SD Ω_RD lam_RD r)).det =
      ∏ k : Fin M, (1 + s * (γ_T * coopEigenvalues m Ω_SD lam_SD Ω_RD lam_RD r k)) := by
  obtain ⟨hDDinv, hsim⟩ := coopChannelMatrix_similarity (lam_SD := lam_SD) (lam_RD := lam_RD)
    r hm hΩ_SD hΩ_RD
  let S := coopSymMatrix m Ω_SD lam_SD Ω_RD lam_RD r
  let hS := coopSymMatrix_isHermitian m Ω_SD lam_SD Ω_RD lam_RD r
  let U : Matrix (Fin M) (Fin M) ℝ := (hS.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)
  have hUU : U * star U = 1 := by simp [U]
  have hS_spec : S =
    U * Matrix.diagonal (coopEigenvalues m Ω_SD lam_SD Ω_RD lam_RD r) * star U := by
    simpa [S, U, coopEigenvalues_def, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hS.spectral_theorem
  set D := Matrix.diagonal (fun i : Fin M ↦
    Real.sqrt (if (i : ℕ) < r then Ω_SD i / m else Ω_RD i / m))
  set Dinv := Matrix.diagonal (fun i : Fin M ↦
    (Real.sqrt (if (i : ℕ) < r then Ω_SD i / m else Ω_RD i / m))⁻¹)
  have h1 : (1 : Matrix (Fin M) (Fin M) ℝ) +
      s • (γ_T • coopChannelMatrix m Ω_SD lam_SD Ω_RD lam_RD r) =
      D * (1 + (s * γ_T) • S) * Dinv := by
    rw [hsim, smul_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hDDinv,
      Matrix.mul_smul, Matrix.smul_mul]
  have h2 : (1 : Matrix (Fin M) (Fin M) ℝ) + (s * γ_T) • S =
      U * (1 + (s * γ_T) • Matrix.diagonal (coopEigenvalues m Ω_SD lam_SD Ω_RD lam_RD r)) *
        star U := by
    rw [hS_spec, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU,
      Matrix.mul_smul, Matrix.smul_mul]
  have h3 : (1 : Matrix (Fin M) (Fin M) ℝ) +
      (s * γ_T) • Matrix.diagonal (coopEigenvalues m Ω_SD lam_SD Ω_RD lam_RD r) =
      Matrix.diagonal (fun k ↦ 1 + s * (γ_T * coopEigenvalues m Ω_SD lam_SD Ω_RD lam_RD r k)) := by
    ext i j; simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    by_cases h : i = j <;> simp [h]; ring
  rw [h1, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hDDinv,
    Matrix.det_one, one_mul, h2, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, hUU, Matrix.det_one, one_mul, h3, Matrix.det_diagonal]

private def finSplitEquiv {M r : ℕ} (hr : r ≤ M) : Fin r ⊕ Fin (M - r) ≃ Fin M :=
  (finSumFinEquiv (m := r) (n := M - r)).trans (finCongr (Nat.add_sub_cancel' hr))

/-- Laplace transform of `coopSNRSumMeasure` in terms of `coopEigenvalues`. -/
theorem laplace_coopSNRSumMeasure {M r : ℕ} (hr : r ≤ M) {m : ℝ}
    {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ} {γ_T s : ℝ}
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) (hγT : 0 < γ_T) (hs : 0 ≤ s) :
    ∫ x : ℝ, Real.exp (-(s * x)) ∂coopSNRSumMeasure m Ω_SD lam_SD Ω_RD lam_RD r γ_T =
      ∏ k : Fin M, (1 + s * (γ_T * coopEigenvalues m Ω_SD lam_SD Ω_RD lam_RD r k)) ^ (-m) := by
  let e := finSplitEquiv hr
  let e₁ : Fin r ↪ Fin M := ⟨fun i ↦ e (Sum.inl i), fun _ _ h ↦ Sum.inl.inj (e.injective h)⟩
  let e₂ : Fin (M - r) ↪ Fin M := ⟨fun j ↦ e (Sum.inr j), fun _ _ h ↦ Sum.inr.inj (e.injective h)⟩
  have hinl (i : Fin r) : ((e₁ i : Fin M) : ℕ) = (i : ℕ) := by simp [e₁, e, finSplitEquiv]
  have hinr (j : Fin (M - r)) : ((e₂ j : Fin M) : ℕ) = r + (j : ℕ) := by
    simp [e₂, e, finSplitEquiv]
  have hsum_eq : ∀ p : (Fin M → ℝ) × (Fin M → ℝ),
      coopSNRSum r p.1 p.2 = (∑ i : Fin r, p.1 (e₁ i)) + (∑ j : Fin (M - r), p.2 (e₂ j)) := by
    intro p; rw [coopSNRSum_def]; congr 1
    · exact (Finset.sum_bij (fun (i : Fin r) _ ↦ e₁ i)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hinl]; exact i.2⟩)
        (fun _ _ _ _ h ↦ e₁.injective h)
        (fun l hl ↦ ⟨⟨l.1, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _,
          Fin.ext (by rw [hinl])⟩)
        fun _ _ ↦ rfl).symm
    · exact (Finset.sum_bij (fun (j : Fin (M - r)) _ ↦ e₂ j)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hinr]; omega⟩)
        (fun _ _ _ _ h ↦ e₂.injective h)
        (fun l hl ↦ ⟨⟨l.1 - r, by have := (Finset.mem_filter.mp hl).2; omega⟩, Finset.mem_univ _,
          Fin.ext (by have := (Finset.mem_filter.mp hl).2; rw [hinr]; dsimp only; omega)⟩)
        fun _ _ ↦ rfl).symm
  let f1 : (Fin M → ℝ) → (Fin r → ℝ) := fun γ ↦ γ ∘ e₁
  let f2 : (Fin M → ℝ) → (Fin (M - r) → ℝ) := fun γ ↦ γ ∘ e₂
  have hf1 : Measurable f1 := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e₁ i)
  have hf2 : Measurable f2 := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e₂ j)
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm (fun l ↦ mul_pos hγT (hΩ_SD l)) hlam_SD
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm (fun l ↦ mul_pos hγT (hΩ_RD l)) hlam_RD
  have hmap_prod : ((bealieuGammaMeasure m (fun l ↦ γ_T * Ω_SD l) lam_SD).prod
        (bealieuGammaMeasure m (fun l ↦ γ_T * Ω_RD l) lam_RD)).map (Prod.map f1 f2) =
      (bealieuGammaMeasure m ((fun l ↦ γ_T * Ω_SD l) ∘ e₁) (lam_SD ∘ e₁)).prod
        (bealieuGammaMeasure m ((fun l ↦ γ_T * Ω_RD l) ∘ e₂) (lam_RD ∘ e₂)) := by
    rw [← Measure.map_prod_map _ _ hf1 hf2,
      bealieuGammaMeasure_map_precomp hm (fun l ↦ mul_pos hγT (hΩ_SD l)) hlam_SD e₁,
      bealieuGammaMeasure_map_precomp hm (fun l ↦ mul_pos hγT (hΩ_RD l)) hlam_RD e₂]
  have hmeas_sum : Measurable (fun q : (Fin r → ℝ) × (Fin (M - r) → ℝ) ↦
      (∑ i : Fin r, q.1 i) + (∑ j : Fin (M - r), q.2 j)) := by fun_prop
  rw [coopSNRSumMeasure_def, show (fun p : (Fin M → ℝ) × (Fin M → ℝ) ↦ coopSNRSum r p.1 p.2) =
      (fun q : (Fin r → ℝ) × (Fin (M - r) → ℝ) ↦ (∑ i, q.1 i) + (∑ j, q.2 j)) ∘ Prod.map f1 f2
      from funext hsum_eq, ← Measure.map_map hmeas_sum (hf1.prodMap hf2), hmap_prod,
    integral_map hmeas_sum.aemeasurable (by fun_prop),
    laplace_block_sum_bealieuGammaMeasure (Ω₁ := (fun l ↦ γ_T * Ω_SD l) ∘ e₁)
      (lam₁ := lam_SD ∘ e₁) (Ω₂ := (fun l ↦ γ_T * Ω_RD l) ∘ e₂) (lam₂ := lam_RD ∘ e₂)
      hm (fun i ↦ mul_pos hγT (hΩ_SD (e₁ i))) (fun i ↦ hlam_SD (e₁ i))
      (fun j ↦ mul_pos hγT (hΩ_RD (e₂ j))) (fun j ↦ hlam_RD (e₂ j)) hs]
  have hreindex : Matrix.reindex e e
      ((1 : Matrix (Fin r ⊕ Fin (M - r)) (Fin r ⊕ Fin (M - r)) ℝ) +
        s • (Matrix.fromBlocks (Matrix.diagonal fun i ↦ ((fun l ↦ γ_T * Ω_SD l) ∘ e₁) i / m) 0 0
          (Matrix.diagonal fun j ↦ ((fun l ↦ γ_T * Ω_RD l) ∘ e₂) j / m) *
          Matrix.fromBlocks (bealieuCorrMatrix (lam_SD ∘ e₁)) 0 0
            (bealieuCorrMatrix (lam_RD ∘ e₂)))) =
      (1 : Matrix (Fin M) (Fin M) ℝ) +
        s • (γ_T • coopChannelMatrix m Ω_SD lam_SD Ω_RD lam_RD r) := by
    rw [Matrix.reindex_apply]; ext a b
    obtain ⟨u, rfl⟩ := e.surjective a; obtain ⟨v, rfl⟩ := e.surjective b
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, coopChannelMatrix_def, coopScaleMatrix_def,
      Matrix.diagonal_mul, coopCorrMatrix_apply, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        have hi : ((e (Sum.inl i) : Fin M) : ℕ) < r := (hinl i).symm ▸ i.isLt
        have hj : ((e (Sum.inl j) : Fin M) : ℕ) < r := (hinl j).symm ▸ j.isLt
        have he1 : (e₁ : Fin r → Fin M) = fun k ↦ e (Sum.inl k) := rfl
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_mul, bealieuCorrMatrix_apply,
          e.injective.eq_iff, Sum.inl.injEq, hi, hj, and_self, ↓reduceIte, Function.comp_apply,
          he1]
        by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> ring
      | inr j =>
        have hi : ((e (Sum.inl i) : Fin M) : ℕ) < r := (hinl i).symm ▸ i.isLt
        have hj : r ≤ ((e (Sum.inr j) : Fin M) : ℕ) := (hinr j).symm ▸ Nat.le_add_right r j
        simp [Matrix.fromBlocks_apply₁₂, e.injective.eq_iff, hi, hj, hi.not_ge, hj.not_gt]
    | inr i =>
      cases v with
      | inl j =>
        have hi : r ≤ ((e (Sum.inr i) : Fin M) : ℕ) := (hinr i).symm ▸ Nat.le_add_right r i
        have hj : ((e (Sum.inl j) : Fin M) : ℕ) < r := (hinl j).symm ▸ j.isLt
        simp [Matrix.fromBlocks_apply₂₁, e.injective.eq_iff, hi, hj, hi.not_gt, hj.not_ge]
      | inr j =>
        have hi : r ≤ ((e (Sum.inr i) : Fin M) : ℕ) := (hinr i).symm ▸ Nat.le_add_right r i
        have hj : r ≤ ((e (Sum.inr j) : Fin M) : ℕ) := (hinr j).symm ▸ Nat.le_add_right r j
        have he2 : (e₂ : Fin (M - r) → Fin M) = fun k ↦ e (Sum.inr k) := rfl
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_mul, bealieuCorrMatrix_apply,
          e.injective.eq_iff, Sum.inr.injEq, hi, hj, hi.not_gt, hj.not_gt, and_self, ↓reduceIte,
          Function.comp_apply, he2]
        by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> ring
  rw [← Matrix.det_reindex_self e, hreindex,
    det_one_add_smul_coopChannelMatrix r hm hΩ_SD hΩ_RD s γ_T,
    Real.finsetProd_rpow Finset.univ _ (fun k _ ↦ by
      have := coopEigenvalues_pos r hm hΩ_SD hlam_SD hΩ_RD hlam_RD k; positivity)]

private lemma measure_eq_of_laplace_eq_nonneg {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (hlap : ∀ n : ℕ, ∫ x, Real.exp (-((n : ℝ) * x)) ∂μ = ∫ x, Real.exp (-((n : ℝ) * x)) ∂ν) :
    μ = ν := by
  have _ : IsProbabilityMeasure (μ.map Real.toNNReal) :=
    (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (ν.map Real.toNNReal) :=
    (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr inferInstance
  have hback (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, 0 ≤ x) :
      (ρ.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = ρ := by
    rw [Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
    exact (Measure.map_congr (hρ.mono fun x hx ↦ Real.coe_toNNReal x hx)).trans Measure.map_id
  have hlap' (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, 0 ≤ x) (n : ℕ) :
      TauCeti.laplaceTransform (ρ.map Real.toNNReal) n = ∫ x, Real.exp (-((n : ℝ) * x)) ∂ρ := by
    rw [TauCeti.laplaceTransform_apply, integral_map measurable_real_toNNReal.aemeasurable
      (by fun_prop)]
    exact integral_congr_ae (hρ.mono fun x hx ↦ by simp [Real.coe_toNNReal x hx])
  have heq' : μ.map Real.toNNReal = ν.map Real.toNNReal :=
    TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq fun n ↦ by
      rw [hlap' μ hμ n, hlap' ν hν n, hlap n]
  rw [← hback μ hμ, ← hback ν hν, heq']

private lemma coopSNRSumMeasure_eq_finiteGammaConv {M r : ℕ} (hM : 1 ≤ M) (hr : r ≤ M) {m : ℝ}
    {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ} {γ_T : ℝ}
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) (hγT : 0 < γ_T) :
    let δ := coopEigenvalues m Ω_SD lam_SD Ω_RD lam_RD r
    coopSNRSumMeasure m Ω_SD lam_SD Ω_RD lam_RD r γ_T =
      finiteGammaConv M (fun k ↦ if k < M then m else 1)
        (fun k ↦ if h : k < M then γ_T * δ ⟨k, h⟩ else 1) := by
  intro δ
  let bExt : ℕ → ℝ := fun k ↦ if k < M then m else 1
  let θExt : ℕ → ℝ := fun k ↦ if h : k < M then γ_T * δ ⟨k, h⟩ else 1
  have hδ := coopEigenvalues_pos r hm hΩ_SD hlam_SD hΩ_RD hlam_RD
  have hb : ∀ k, 0 < bExt k := fun k ↦ by dsimp only [bExt]; split_ifs <;> [exact hm; exact one_pos]
  have hθ : ∀ k, 0 < θExt k := fun k ↦ by
    dsimp only [θExt]; split_ifs with h <;> [exact mul_pos hγT (hδ ⟨k, h⟩); exact one_pos]
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm (fun l ↦ mul_pos hγT (hΩ_SD l)) hlam_SD
  have _ := isProbabilityMeasure_bealieuGammaMeasure hm (fun l ↦ mul_pos hγT (hΩ_RD l)) hlam_RD
  have _ : IsProbabilityMeasure (coopSNRSumMeasure m Ω_SD lam_SD Ω_RD lam_RD r γ_T) := by
    rw [coopSNRSumMeasure_def]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_coopSNRSum r).aemeasurable).mpr
      inferInstance
  have _ := isProbabilityMeasure_finiteGammaConv M hb hθ
  have hnn1 : ∀ᵐ x ∂coopSNRSumMeasure m Ω_SD lam_SD Ω_RD lam_RD r γ_T, 0 ≤ x := by
    rw [coopSNRSumMeasure_def, ae_map_iff (measurable_coopSNRSum r).aemeasurable measurableSet_Ici]
    filter_upwards [ae_pos_prod_bealieuGamma_aux m (fun l ↦ γ_T * Ω_SD l) lam_SD
      (fun l ↦ γ_T * Ω_RD l) lam_RD] with p ⟨h1, h2⟩
    rw [coopSNRSum_eq_sum_ite]
    exact Finset.sum_nonneg fun l _ ↦ by split_ifs <;> [exact (h1 l).le; exact (h2 l).le]
  have hnn2 : ∀ᵐ x ∂finiteGammaConv M bExt θExt, 0 ≤ x := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ (not_le.mp hx).le)
      (finiteGammaConv_Iic_zero (by omega : 0 < M) bExt θExt)
  refine measure_eq_of_laplace_eq_nonneg hnn1 hnn2 fun n ↦ ?_
  rw [laplace_coopSNRSumMeasure hr hm hΩ_SD hlam_SD hΩ_RD hlam_RD hγT (Nat.cast_nonneg n),
    laplace_finiteGammaConv M hb hθ (fun k _ ↦ by
      have := inv_pos.mpr (hθ k); linarith [Nat.cast_nonneg (α := ℝ) n]),
    ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun k _ ↦ by simp only [bExt, θExt, k.isLt, ↓reduceDIte, ↓reduceIte,
    δ]

/-- **Theorem 3 (CDF of the Cooperative SNR Sum)**: exact representation of the CDF of
`coopSNRSumMeasure` in terms of `Hypergeometric.lauricellaPhi2` and `coopEigenvalues`. -/
theorem cdf_coopSNRSum_eq_lauricellaPhi2 {M r : ℕ} (hM : 1 ≤ M) (hr : r ≤ M) {m : ℝ}
    {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ} {γ_T y : ℝ}
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) (hγT : 0 < γ_T) (hy : 0 ≤ y) :
    cdf (coopSNRSumMeasure m Ω_SD lam_SD Ω_RD lam_RD r γ_T) y =
      y ^ ((M : ℝ) * m) /
        (γ_T ^ ((M : ℝ) * m) * (coopChannelMatrix m Ω_SD lam_SD Ω_RD lam_RD r).det ^ m *
          Real.Gamma ((M : ℝ) * m + 1)) *
      Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ m) ((M : ℝ) * m + 1)
        (fun k ↦ -(y / (γ_T * coopEigenvalues m Ω_SD lam_SD Ω_RD lam_RD r k))) := by
  let δ := coopEigenvalues m Ω_SD lam_SD Ω_RD lam_RD r
  have hδ := coopEigenvalues_pos r hm hΩ_SD hlam_SD hΩ_RD hlam_RD
  rw [coopSNRSumMeasure_eq_finiteGammaConv hM hr hm hΩ_SD hlam_SD hΩ_RD hlam_RD hγT]
  have hcdf := cdf_finGammaConv_eq_lauricellaPhi2 (n := M) (by omega)
    (fun _ : Fin M ↦ m) (fun k ↦ γ_T * δ k) (fun _ ↦ hm) (fun k ↦ mul_pos hγT (hδ k)) hy
  dsimp only at hcdf; rw [show ∑ _ : Fin M, m = (M : ℝ) * m by simp] at hcdf
  rw [show (fun k : ℕ ↦ if k < M then m else (1 : ℝ)) = fun k ↦ if h : k < M then m else 1 by
    ext k; simp, hcdf]
  have hprod : ∏ k : Fin M, (γ_T * δ k) ^ (-m) =
      (γ_T ^ ((M : ℝ) * m) * (coopChannelMatrix m Ω_SD lam_SD Ω_RD lam_RD r).det ^ m)⁻¹ := by
    have hrpow : ∏ k : Fin M, (γ_T * δ k) ^ (-m) = (∏ k : Fin M, γ_T * δ k) ^ (-m) :=
      Real.finsetProd_rpow Finset.univ (fun k : Fin M ↦ γ_T * δ k)
        (fun k _ ↦ (mul_pos hγT (hδ k)).le) (-m)
    rw [hrpow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      prod_coopEigenvalues_eq_det r hm hΩ_SD hΩ_RD,
      Real.rpow_neg (mul_nonneg (pow_nonneg hγT.le M)
        (coopChannelMatrix_det_pos r hm hΩ_SD hlam_SD hΩ_RD hlam_RD).le),
      Real.mul_rpow (pow_nonneg hγT.le M)
        (coopChannelMatrix_det_pos r hm hΩ_SD hlam_SD hΩ_RD hlam_RD).le,
      ← Real.rpow_natCast γ_T M, ← Real.rpow_mul hγT.le]
  rw [hprod]; congr 1
  · ring
  · congr 1; ext k; ring

/-! ### Section 3: Diversity Order under Time-Correlated and Quasi-Static Fading -/

/-- High-SNR limit `Φ₂^{(M)}(m, …, m; Mm + 1; -y / (γ_T δ)) → 1` as `γ_T → ∞`. -/
theorem tendsto_lauricellaPhi2_div_gammaT {M : ℕ} (m y : ℝ) {δ : Fin M → ℝ}
    (hδ : ∀ k, 0 < δ k) :
    Tendsto (fun γ_T : ℝ ↦
      Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ m) ((M : ℝ) * m + 1)
        (fun k ↦ -(y / (γ_T * δ k)))) atTop (𝓝 1) := by
  refine (Hypergeometric.tendsto_lauricellaPhi2_zero (fun _ : Fin M ↦ m)
    ((M : ℝ) * m + 1)).comp (tendsto_pi_nhds.mpr fun k ↦ ?_)
  simpa only [Pi.zero_apply, neg_zero, id_eq] using
    (tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const (hδ k))).neg

/-- Logarithmic high-SNR decay rate of `cdf (coopSNRSumMeasure ... r γ_T) y` equals `M * m`. -/
theorem tendsto_neg_log_cdf_coopSNRSum_div_log {M r : ℕ} (hM : 1 ≤ M) (hr : r ≤ M) {m : ℝ}
    {Ω_SD lam_SD Ω_RD lam_RD : Fin M → ℝ} {y : ℝ}
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) (hy : 0 < y) :
    Tendsto (fun γ_T : ℝ ↦
      -(Real.log (cdf (coopSNRSumMeasure m Ω_SD lam_SD Ω_RD lam_RD r γ_T) y) / Real.log γ_T))
      atTop (𝓝 ((M : ℝ) * m)) := by
  let δ := coopEigenvalues m Ω_SD lam_SD Ω_RD lam_RD r
  let C : ℝ := y ^ ((M : ℝ) * m) /
    ((coopChannelMatrix m Ω_SD lam_SD Ω_RD lam_RD r).det ^ m * Real.Gamma ((M : ℝ) * m + 1))
  have hC_pos : 0 < C := by
    have := coopChannelMatrix_det_pos r hm hΩ_SD hlam_SD hΩ_RD hlam_RD
    have := Real.Gamma_pos_of_pos (show 0 < (M : ℝ) * m + 1 by positivity); positivity
  have hphi := tendsto_lauricellaPhi2_div_gammaT m y
    (coopEigenvalues_pos r hm hΩ_SD hlam_SD hΩ_RD hlam_RD)
  have hlog_phi : Tendsto (fun γ_T : ℝ ↦ Real.log (Hypergeometric.lauricellaPhi2
      (fun _ : Fin M ↦ m) ((M : ℝ) * m + 1) (fun k ↦ -(y / (γ_T * δ k))))) atTop (𝓝 0) := by
    simpa only [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hphi
  have hlim : Tendsto (fun γ_T : ℝ ↦ (M : ℝ) * m - (Real.log C +
      Real.log (Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ m) ((M : ℝ) * m + 1)
        (fun k ↦ -(y / (γ_T * δ k))))) / Real.log γ_T) atTop (𝓝 ((M : ℝ) * m)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      ((tendsto_const_nhds.add hlog_phi).div_atTop Real.tendsto_log_atTop)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), hphi.eventually (Ioi_mem_nhds zero_lt_one)]
    with γ_T hγ1 hphi_pos
  have hγ0 : 0 < γ_T := zero_lt_one.trans hγ1
  have hlog_pos : 0 < Real.log γ_T := Real.log_pos hγ1
  rw [cdf_coopSNRSum_eq_lauricellaPhi2 hM hr hm hΩ_SD hlam_SD hΩ_RD hlam_RD hγ0 hy.le,
    show y ^ ((M : ℝ) * m) / (γ_T ^ ((M : ℝ) * m) *
      (coopChannelMatrix m Ω_SD lam_SD Ω_RD lam_RD r).det ^ m * Real.Gamma ((M : ℝ) * m + 1)) *
      Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ m) ((M : ℝ) * m + 1)
        (fun k ↦ -(y / (γ_T * δ k))) =
      C * γ_T ^ (-((M : ℝ) * m)) *
        Hypergeometric.lauricellaPhi2 (fun _ : Fin M ↦ m) ((M : ℝ) * m + 1)
          (fun k ↦ -(y / (γ_T * δ k))) by rw [Real.rpow_neg hγ0.le]; dsimp only [C]; ring,
    Real.log_mul (mul_pos hC_pos (Real.rpow_pos_of_pos hγ0 _)).ne' hphi_pos.ne',
    Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos hγ0 _).ne', Real.log_rpow hγ0]
  field_simp [hlog_pos.ne']; ring

private lemma tendsto_finset_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} {L : ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 L)) :
    Tendsto (fun x ↦ s.inf' hs (fun i ↦ f i x)) atTop (𝓝 L) := by
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a s ha ih =>
    by_cases hs' : s.Nonempty
    · have hcongr : (fun x ↦ (Finset.cons a s ha).inf' hs (fun i ↦ f i x)) =
          fun x ↦ min (f a x) (s.inf' hs' (fun i ↦ f i x)) :=
        funext fun x ↦ Finset.inf'_cons hs' (fun i ↦ f i x)
      rw [hcongr]
      simpa only [min_self] using (hf a (Finset.mem_cons_self a s)).min
        (ih hs' fun i hi ↦ hf i (Finset.mem_cons.mpr (.inr hi)))
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs'
      simpa using hf a (Finset.mem_cons_self a _)

private lemma tendsto_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} {L : ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 L)) :
    Tendsto (fun x ↦ s.sup' hs (fun i ↦ f i x)) atTop (𝓝 L) := by
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a s ha ih =>
    by_cases hs' : s.Nonempty
    · have hcongr : (fun x ↦ (Finset.cons a s ha).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (s.sup' hs' (fun i ↦ f i x)) :=
        funext fun x ↦ Finset.sup'_cons hs' (fun i ↦ f i x)
      rw [hcongr]
      simpa only [max_self] using (hf a (Finset.mem_cons_self a s)).max
        (ih hs' fun i hi ↦ hf i (Finset.mem_cons.mpr (.inr hi)))
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs'
      simpa using hf a (Finset.mem_cons_self a _)

/-- **Full Diversity Order Theorem**: under time-correlated Nakagami-$m$ fading with
`|lam_ab l| < 1`, cooperative HARQ-IR achieves full diversity order `d = M * m`. -/
theorem tendsto_diversityOrder_eq_mul {M : ℕ} (hM : 1 ≤ M) {m : ℝ}
    {Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ} {R : ℝ}
    (hR : 0 < R) (hm : 0 < m)
    (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_SR : ∀ l, 0 < Ω_SR l) (hlam_SR : ∀ l, |lam_SR l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1) :
    Tendsto (fun γ_T : ℝ ↦
      -(Real.log (equalSNROutageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD R γ_T) /
        Real.log γ_T)) atTop (𝓝 ((M : ℝ) * m)) := by
  have hne := Finset.nonempty_Icc.mpr hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let ι : ℝ := (2 : ℝ) ^ R - 1; let ψ : ℝ := (M : ℝ) * ((2 : ℝ) ^ (R / (M : ℝ)) - 1)
  have hι : 0 < ι := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
  have hψ : 0 < ψ := mul_pos hM_pos (sub_pos.mpr (Real.one_lt_rpow one_lt_two (div_pos hR hM_pos)))
  have hlo_lim := tendsto_finset_inf' (Finset.Icc 1 M) hne
    (f := fun r γ_T ↦ -(Real.log (cdf (coopSNRSumMeasure m Ω_SD lam_SD Ω_RD lam_RD r γ_T) ι) /
      Real.log γ_T)) fun r hr ↦ tendsto_neg_log_cdf_coopSNRSum_div_log hM
        (Finset.mem_Icc.mp hr).2 hm hΩ_SD hlam_SD hΩ_RD hlam_RD hι
  have hhi_lim := tendsto_finset_sup' (Finset.Icc 1 M) hne
    (f := fun r γ_T ↦ -(Real.log (cdf (coopSNRSumMeasure m Ω_SD lam_SD Ω_RD lam_RD r γ_T) ψ) /
      Real.log γ_T)) fun r hr ↦ tendsto_neg_log_cdf_coopSNRSum_div_log hM
        (Finset.mem_Icc.mp hr).2 hm hΩ_SD hlam_SD hΩ_RD hlam_RD hψ
  have hpos_all : ∀ᶠ γ_T : ℝ in atTop, ∀ r ∈ Finset.Icc 1 M,
      0 < cdf (coopSNRSumMeasure m Ω_SD lam_SD Ω_RD lam_RD r γ_T) ψ := by
    rw [eventually_all_finset]; intro r hr
    have hphi := tendsto_lauricellaPhi2_div_gammaT m ψ
      (coopEigenvalues_pos r hm hΩ_SD hlam_SD hΩ_RD hlam_RD)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hphi.eventually (Ioi_mem_nhds zero_lt_one)]
      with γ_T hγ0 hphi_pos
    rw [cdf_coopSNRSum_eq_lauricellaPhi2 hM (Finset.mem_Icc.mp hr).2 hm hΩ_SD hlam_SD
      hΩ_RD hlam_RD hγ0 hψ.le]
    have := coopChannelMatrix_det_pos r hm hΩ_SD hlam_SD hΩ_RD hlam_RD
    have := Real.Gamma_pos_of_pos (show 0 < (M : ℝ) * m + 1 by positivity); positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ), hpos_all] with γ_T hγ1 hpos
    have hγ0 : 0 < γ_T := zero_lt_one.trans hγ1; have hlog := Real.log_pos hγ1
    obtain ⟨hmin_le, hle_max⟩ := equalSNROutageProb_bounds hM hR hm hΩ_SR hlam_SR hγ0
    obtain ⟨r_max, hr_max, hmax_eq⟩ := Finset.exists_mem_eq_sup' hne
      (fun r ↦ equalSNRCondOutageProb m Ω_SD lam_SD Ω_RD lam_RD r R γ_T)
    obtain ⟨r_min, hr_min, hmin_eq⟩ := Finset.exists_mem_eq_inf' hne
      (fun r ↦ equalSNRCondOutageProb m Ω_SD lam_SD Ω_RD lam_RD r R γ_T)
    have hP_pos := lt_of_lt_of_le (hpos r_min hr_min) ((equalSNRCondOutageProb_bounds (by omega)
      r_min R hm hΩ_SD hlam_SD hΩ_RD hlam_RD hγ0).1.trans (hmin_eq ▸ hmin_le))
    have hP_le := (hle_max.trans_eq hmax_eq).trans
      (equalSNRCondOutageProb_bounds (by omega) r_max R hm hΩ_SD hlam_SD hΩ_RD hlam_RD hγ0).2
    exact (Finset.inf'_le (f := fun r ↦ -(Real.log (cdf (coopSNRSumMeasure m Ω_SD lam_SD Ω_RD
        lam_RD r γ_T) ι) / Real.log γ_T)) hr_max).trans
      (neg_le_neg (div_le_div_of_nonneg_right (Real.log_le_log hP_pos hP_le) hlog.le))
  · filter_upwards [eventually_gt_atTop (1 : ℝ), hpos_all] with γ_T hγ1 hpos
    have hγ0 : 0 < γ_T := zero_lt_one.trans hγ1; have hlog := Real.log_pos hγ1
    obtain ⟨hmin_le, _⟩ := equalSNROutageProb_bounds hM hR hm hΩ_SR hlam_SR hγ0
    obtain ⟨r_min, hr_min, hmin_eq⟩ := Finset.exists_mem_eq_inf' hne
      (fun r ↦ equalSNRCondOutageProb m Ω_SD lam_SD Ω_RD lam_RD r R γ_T)
    have hψ_le := (equalSNRCondOutageProb_bounds (by omega) r_min R hm hΩ_SD hlam_SD hΩ_RD
      hlam_RD hγ0).1.trans (hmin_eq ▸ hmin_le)
    exact (neg_le_neg (div_le_div_of_nonneg_right
        (Real.log_le_log (hpos r_min hr_min) hψ_le) hlog.le)).trans
      (Finset.le_sup' (f := fun r ↦ -(Real.log (cdf (coopSNRSumMeasure m Ω_SD lam_SD Ω_RD
        lam_RD r γ_T) ψ) / Real.log γ_T)) hr_min)

/-! ### Quasi-Static Fading Diversity Order -/

/-- Joint probability measure of the three independent Gamma link SNRs `(g_SD, g_SR, g_RD)` under
quasi-static fading (`ρ = 1`, constant link SNRs across all HARQ rounds). -/
def quasiStaticChannelMeasure (m Ω_SD Ω_SR Ω_RD γ_T : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  (gammaMeasure m (m / (γ_T * Ω_SD))).prod
    ((gammaMeasure m (m / (γ_T * Ω_SR))).prod (gammaMeasure m (m / (γ_T * Ω_RD))))
/-- Unfolding formula for `quasiStaticChannelMeasure`. -/
theorem quasiStaticChannelMeasure_def (m Ω_SD Ω_SR Ω_RD γ_T : ℝ) :
    quasiStaticChannelMeasure m Ω_SD Ω_SR Ω_RD γ_T =
      (gammaMeasure m (m / (γ_T * Ω_SD))).prod
        ((gammaMeasure m (m / (γ_T * Ω_SR))).prod (gammaMeasure m (m / (γ_T * Ω_RD)))) := (rfl)
/-- Cooperative HARQ-IR outage probability under quasi-static fading (`ρ = 1`). -/
def quasiStaticOutageProb (m Ω_SD Ω_SR Ω_RD : ℝ) (M : ℕ) (R γ_T : ℝ) : ℝ :=
  (quasiStaticChannelMeasure m Ω_SD Ω_SR Ω_RD γ_T).real
    {ω | ((fun _ : Fin M ↦ ω.1), (fun _ : Fin M ↦ ω.2.1), (fun _ : Fin M ↦ ω.2.2)) ∈
      coopOutageEvent M R}
/-- Unfolding formula for `quasiStaticOutageProb`. -/
theorem quasiStaticOutageProb_def (m Ω_SD Ω_SR Ω_RD : ℝ) (M : ℕ) (R γ_T : ℝ) :
    quasiStaticOutageProb m Ω_SD Ω_SR Ω_RD M R γ_T =
      (quasiStaticChannelMeasure m Ω_SD Ω_SR Ω_RD γ_T).real
        {ω | ((fun _ : Fin M ↦ ω.1), (fun _ : Fin M ↦ ω.2.1), (fun _ : Fin M ↦ ω.2.2)) ∈
          coopOutageEvent M R} := (rfl)

private lemma cdf_gammaMeasure_bounds {m r y : ℝ} (hm : 0 < m) (hr : 0 < r) (hy : 0 < y) :
    Real.exp (-(r * y)) * ((r * y) ^ m / (m * Real.Gamma m)) ≤ cdf (gammaMeasure m r) y ∧
      cdf (gammaMeasure m r) y ≤ (r * y) ^ m / (m * Real.Gamma m) := by
  have hint : IntegrableOn (gammaPDFReal m r) (Set.Ioc 0 y) :=
    (TauCeti.Probability.integrable_gammaPDFReal hm hr).integrableOn
  have hzero : ∫ t in Set.Iic (0 : ℝ), gammaPDFReal m r t = 0 := by
    rw [integral_Iic_eq_integral_Iio]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [gammaPDFReal, ite_eq_right_iff.mpr fun h ↦ absurd ht h.not_gt]
  have hcdf_eq : cdf (gammaMeasure m r) y = ∫ t in Set.Ioc 0 y, gammaPDFReal m r t := by
    rw [cdf_gammaMeasure_eq_integral hm hr, ← Set.Iic_union_Ioc_eq_Iic hy.le,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (TauCeti.Probability.integrable_gammaPDFReal hm hr).integrableOn hint, hzero, zero_add]
  have hpow_int : ∫ t in Set.Ioc 0 y, t ^ (m - 1) = y ^ m / m := by
    rw [← intervalIntegral.integral_of_le hy.le, integral_rpow (Or.inl (by linarith)),
      sub_add_cancel, Real.zero_rpow hm.ne', sub_zero]
  have hpow_ig : IntegrableOn (fun t : ℝ ↦ t ^ (m - 1)) (Set.Ioc 0 y) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hconst : r ^ m / Real.Gamma m * (y ^ m / m) = (r * y) ^ m / (m * Real.Gamma m) := by
    rw [Real.mul_rpow hr.le hy.le]; ring
  rw [hcdf_eq]; constructor
  · have hle := setIntegral_mono_on (hpow_ig.const_mul (r ^ m / Real.Gamma m * Real.exp (-(r * y))))
      hint measurableSet_Ioc fun t ht ↦ by
      rw [TauCeti.Probability.gammaPDFReal_of_nonneg ht.1.le]
      have hexp := Real.exp_le_exp.mpr (show -(r * y) ≤ -(r * t) by nlinarith [ht.2])
      have hfac : 0 ≤ r ^ m / Real.Gamma m * t ^ (m - 1) := by
        have := Real.Gamma_pos_of_pos hm; have := ht.1; positivity
      nlinarith
    rw [integral_const_mul, hpow_int] at hle; exact hle.trans_eq' (by rw [← hconst]; ring)
  · have hle := setIntegral_mono_on hint (hpow_ig.const_mul (r ^ m / Real.Gamma m))
      measurableSet_Ioc fun t ht ↦ by
      rw [TauCeti.Probability.gammaPDFReal_of_nonneg ht.1.le]
      have hexp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le ht.1.le))
      have hfac : 0 ≤ r ^ m / Real.Gamma m * t ^ (m - 1) := by
        have := Real.Gamma_pos_of_pos hm; have := ht.1; positivity
      nlinarith
    rw [integral_const_mul, hpow_int, hconst] at hle; exact hle

private lemma tendsto_neg_log_cdf_gammaMeasure_div_log {m Ω y : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) (hy : 0 < y) :
    Tendsto (fun γ_T : ℝ ↦ -(Real.log (cdf (gammaMeasure m (m / (γ_T * Ω))) y) / Real.log γ_T))
      atTop (𝓝 m) := by
  let C : ℝ := (m * y / Ω) ^ m / (m * Real.Gamma m)
  have hC : 0 < C := by have := Real.Gamma_pos_of_pos hm; positivity
  have hhi : Tendsto (fun γ_T : ℝ ↦
      m + (m * y / Ω) / (γ_T * Real.log γ_T) - Real.log C / Real.log γ_T) atTop (𝓝 m) := by
    simpa only [add_zero, sub_zero, id_eq] using (tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop))).sub
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  have hlo : Tendsto (fun γ_T : ℝ ↦ m - Real.log C / Real.log γ_T) atTop (𝓝 m) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  have heq (γ_T : ℝ) (hγ0 : 0 < γ_T) :
      (m / (γ_T * Ω) * y) ^ m / (m * Real.Gamma m) = C * γ_T ^ (-m) := by
    rw [show m / (γ_T * Ω) * y = (m * y / Ω) * γ_T⁻¹ by field_simp [hγ0.ne', hΩ.ne'],
      Real.mul_rpow (by positivity) (inv_pos.mpr hγ0).le, Real.inv_rpow hγ0.le,
      Real.rpow_neg hγ0.le]; dsimp only [C]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ_T hγ1
    have hγ0 : 0 < γ_T := zero_lt_one.trans hγ1; have hlog := Real.log_pos hγ1
    have hr : 0 < m / (γ_T * Ω) := by positivity
    obtain ⟨hlb, hub⟩ := cdf_gammaMeasure_bounds hm hr hy
    rw [heq γ_T hγ0] at hlb hub
    have hlog_le := Real.log_le_log (lt_of_lt_of_le (mul_pos (Real.exp_pos _)
      (mul_pos hC (Real.rpow_pos_of_pos hγ0 _))) hlb) hub
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hγ0 _).ne', Real.log_rpow hγ0] at hlog_le
    have := div_le_div_of_nonneg_right hlog_le hlog.le
    rw [add_div, neg_mul, neg_div, mul_div_cancel_right₀ _ hlog.ne'] at this; linarith
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ_T hγ1
    have hγ0 : 0 < γ_T := zero_lt_one.trans hγ1; have hlog := Real.log_pos hγ1
    have hr : 0 < m / (γ_T * Ω) := by positivity
    obtain ⟨hlb, _⟩ := cdf_gammaMeasure_bounds hm hr hy
    rw [heq γ_T hγ0] at hlb
    have hlog_le := Real.log_le_log (mul_pos (Real.exp_pos _)
      (mul_pos hC (Real.rpow_pos_of_pos hγ0 _))) hlb
    rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos hC (Real.rpow_pos_of_pos hγ0 _)).ne',
      Real.log_exp, Real.log_mul hC.ne' (Real.rpow_pos_of_pos hγ0 _).ne',
      Real.log_rpow hγ0] at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le hlog.le
    rw [add_div, add_div] at hdiv
    have h1 : -m * Real.log γ_T / Real.log γ_T = -m := by
      rw [neg_mul, neg_div, mul_div_cancel_right₀ _ hlog.ne']
    have h2 : -(m / (γ_T * Ω) * y) / Real.log γ_T = -((m * y / Ω) / (γ_T * Real.log γ_T)) := by
      field_simp [hγ0.ne', hΩ.ne', hlog.ne']
    rw [h1, h2] at hdiv; linarith

private lemma ae_pos_quasiStaticChannelMeasure (m Ω_SD Ω_SR Ω_RD γ_T : ℝ) :
    ∀ᵐ ω ∂quasiStaticChannelMeasure m Ω_SD Ω_SR Ω_RD γ_T, 0 < ω.1 ∧ 0 < ω.2.1 ∧ 0 < ω.2.2 := by
  rw [quasiStaticChannelMeasure_def, ae_iff]
  refine measure_mono_null (t := ({x | ¬ 0 < x} ×ˢ Set.univ) ∪
      (Set.univ ×ˢ (({x | ¬ 0 < x} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {x | ¬ 0 < x}))))
    (fun ω hω ↦ by simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, Set.mem_ofPred_eq,
      and_true, true_and] at hω ⊢; tauto) (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure _ _), zero_mul]
  · rw [Measure.prod_prod, measure_union_null
      (by rw [Measure.prod_prod, ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure _ _), zero_mul])
      (by rw [Measure.prod_prod, ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure _ _),
        mul_zero]),
      mul_zero]

private lemma card_fin_lt {M r : ℕ} (hr : r ≤ M) :
    (Finset.univ.filter (fun l : Fin M ↦ (l : ℕ) < r)).card = r :=
  Finset.card_eq_of_bijective (fun i (hi : i < r) ↦ (⟨i, lt_of_lt_of_le hi hr⟩ : Fin M))
    (fun (l : Fin M) hl ↦ ⟨(l : ℕ), (Finset.mem_filter.mp hl).2, rfl⟩)
    (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    fun _ _ _ _ h ↦ congrArg Fin.val h

private lemma relayMutualInfo_const {M r : ℕ} (hr : r ≤ M) (g : ℝ) :
    relayMutualInfo r (fun _ : Fin M ↦ g) = (r : ℝ) * Real.logb 2 (1 + g) := by
  rw [relayMutualInfo_def, Finset.sum_const, nsmul_eq_mul, card_fin_lt hr]

private lemma accMutualInfo_const {M r : ℕ} (hr : r ≤ M) (g_SD g_RD : ℝ) :
    accMutualInfo M r (fun _ : Fin M ↦ g_SD) (fun _ : Fin M ↦ g_RD) =
      (r : ℝ) * Real.logb 2 (1 + g_SD) + ((M - r : ℕ) : ℝ) * Real.logb 2 (1 + g_RD) := by
  rw [accMutualInfo_def, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_fin_lt hr]
  congr 2
  exact_mod_cast (Finset.card_eq_of_bijective
    (fun i (hi : i < M - r) ↦ (⟨r + i, by omega⟩ : Fin M))
    (fun (l : Fin M) hl ↦ ⟨(l : ℕ) - r, by have := (Finset.mem_filter.mp hl).2; omega,
      Fin.ext (by have := (Finset.mem_filter.mp hl).2; dsimp only; omega)⟩)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
    fun _ _ _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)

/-- **Quasi-static fading diversity order for `M = 1`**: equals `m`. -/
theorem tendsto_quasiStaticDiversity_one {m Ω_SD Ω_SR Ω_RD R : ℝ}
    (hR : 0 < R) (hm : 0 < m) (hΩ_SD : 0 < Ω_SD) (hΩ_SR : 0 < Ω_SR) (hΩ_RD : 0 < Ω_RD) :
    Tendsto (fun γ_T : ℝ ↦
      -(Real.log (quasiStaticOutageProb m Ω_SD Ω_SR Ω_RD 1 R γ_T) / Real.log γ_T))
      atTop (𝓝 m) := by
  have hι : 0 < (2 : ℝ) ^ R - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
  refine (tendsto_neg_log_cdf_gammaMeasure_div_log hm hΩ_SD hι).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ_T hγ0
  have _ := isProbabilityMeasure_gammaMeasure hm (show 0 < m / (γ_T * Ω_SD) by positivity)
  have _ := isProbabilityMeasure_gammaMeasure hm (show 0 < m / (γ_T * Ω_SR) by positivity)
  have _ := isProbabilityMeasure_gammaMeasure hm (show 0 < m / (γ_T * Ω_RD) by positivity)
  congr 2; rw [quasiStaticOutageProb_def, cdf_eq_real, MeasureTheory.measureReal_def,
    MeasureTheory.measureReal_def]; congr 1
  have hae : {ω : ℝ × ℝ × ℝ | ((fun _ : Fin 1 ↦ ω.1), (fun _ : Fin 1 ↦ ω.2.1),
      (fun _ : Fin 1 ↦ ω.2.2)) ∈ coopOutageEvent 1 R} =ᵐ[
        quasiStaticChannelMeasure m Ω_SD Ω_SR Ω_RD γ_T]
      Set.Iic ((2 : ℝ) ^ R - 1) ×ˢ Set.univ := by
    filter_upwards [ae_pos_quasiStaticChannelMeasure m Ω_SD Ω_SR Ω_RD γ_T] with ω ⟨h1, _, _⟩
    simp only [mem_coopOutageEvent_iff, Finset.Icc_self, Finset.mem_singleton, exists_eq_left,
      mem_broadcastEvent_iff, lt_self_iff_false, ↓reduceIte, tsub_self, relayMutualInfo_zero,
      accMutualInfo_const le_rfl, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero,
      Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true]
    rw [Real.logb_le_iff_le_rpow one_lt_two (by linarith)]
    exact ⟨fun ⟨_, hle⟩ ↦ by linarith, fun hle ↦ ⟨hR, by linarith⟩⟩
  rw [measure_congr hae, quasiStaticChannelMeasure_def, Measure.prod_prod, measure_univ, mul_one]

/-- **Quasi-static fading diversity order for `1 < M`**: equals `2 * m` due to spatial diversity
between the source and relay links. -/
theorem tendsto_quasiStaticDiversity_gt_one {M : ℕ} (hM : 1 < M) {m Ω_SD Ω_SR Ω_RD R : ℝ}
    (hR : 0 < R) (hm : 0 < m) (hΩ_SD : 0 < Ω_SD) (hΩ_SR : 0 < Ω_SR) (hΩ_RD : 0 < Ω_RD) :
    Tendsto (fun γ_T : ℝ ↦
      -(Real.log (quasiStaticOutageProb m Ω_SD Ω_SR Ω_RD M R γ_T) / Real.log γ_T))
      atTop (𝓝 (2 * m)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  let c₁ : ℝ := (2 : ℝ) ^ (R / (M : ℝ)) - 1; let c₂ : ℝ := (2 : ℝ) ^ R - 1
  have hc₁ : 0 < c₁ := sub_pos.mpr (Real.one_lt_rpow one_lt_two (div_pos hR hM_pos))
  have hc₂ : 0 < c₂ := sub_pos.mpr (Real.one_lt_rpow one_lt_two hR)
  let fSD (c γ_T : ℝ) := cdf (gammaMeasure m (m / (γ_T * Ω_SD))) c
  let fSR (c γ_T : ℝ) := cdf (gammaMeasure m (m / (γ_T * Ω_SR))) c
  let fRD (c γ_T : ℝ) := cdf (gammaMeasure m (m / (γ_T * Ω_RD))) c
  have hhi_lim : Tendsto (fun γ_T : ℝ ↦
      -(Real.log (fSD c₁ γ_T) / Real.log γ_T) + -(Real.log (fRD c₁ γ_T) / Real.log γ_T))
      atTop (𝓝 (2 * m)) := by
    rw [two_mul]
    exact (tendsto_neg_log_cdf_gammaMeasure_div_log hm hΩ_SD hc₁).add
      (tendsto_neg_log_cdf_gammaMeasure_div_log hm hΩ_RD hc₁)
  have hlo_lim : Tendsto (fun γ_T : ℝ ↦ -(Real.log 2 / Real.log γ_T) +
      -(Real.log (fSD c₂ γ_T) / Real.log γ_T) +
      min (-(Real.log (fRD c₂ γ_T) / Real.log γ_T)) (-(Real.log (fSR c₂ γ_T) / Real.log γ_T)))
      atTop (𝓝 (2 * m)) := by
    have h0 : Tendsto (fun γ_T : ℝ ↦ -(Real.log 2 / Real.log γ_T)) atTop (𝓝 0) := by
      simpa only [neg_zero] using (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).neg
    have hmin : Tendsto (fun γ_T : ℝ ↦
        min (-(Real.log (fRD c₂ γ_T) / Real.log γ_T)) (-(Real.log (fSR c₂ γ_T) / Real.log γ_T)))
        atTop (𝓝 m) := by
      simpa only [min_self] using (tendsto_neg_log_cdf_gammaMeasure_div_log hm hΩ_RD hc₂).min
        (tendsto_neg_log_cdf_gammaMeasure_div_log hm hΩ_SR hc₂)
    simpa only [zero_add, ← two_mul] using
      (h0.add (tendsto_neg_log_cdf_gammaMeasure_div_log hm hΩ_SD hc₂)).add hmin
  have hbounds (γ_T : ℝ) (hγ0 : 0 < γ_T) :
      fSD c₁ γ_T * fRD c₁ γ_T ≤ quasiStaticOutageProb m Ω_SD Ω_SR Ω_RD M R γ_T ∧
        quasiStaticOutageProb m Ω_SD Ω_SR Ω_RD M R γ_T ≤
          2 * fSD c₂ γ_T * max (fRD c₂ γ_T) (fSR c₂ γ_T) := by
    have _ := isProbabilityMeasure_gammaMeasure hm (show 0 < m / (γ_T * Ω_SD) by positivity)
    have _ := isProbabilityMeasure_gammaMeasure hm (show 0 < m / (γ_T * Ω_SR) by positivity)
    have _ := isProbabilityMeasure_gammaMeasure hm (show 0 < m / (γ_T * Ω_RD) by positivity)
    let μ := quasiStaticChannelMeasure m Ω_SD Ω_SR Ω_RD γ_T
    have _ : IsProbabilityMeasure μ := by
      dsimp only [μ]; rw [quasiStaticChannelMeasure_def]; infer_instance
    let E : Set (ℝ × ℝ × ℝ) :=
      {ω | ((fun _ : Fin M ↦ ω.1), (fun _ : Fin M ↦ ω.2.1), (fun _ : Fin M ↦ ω.2.2)) ∈
        coopOutageEvent M R}
    have hprod_eq (A B C : Set ℝ) : μ (A ×ˢ (B ×ˢ C)) =
        gammaMeasure m (m / (γ_T * Ω_SD)) A *
          (gammaMeasure m (m / (γ_T * Ω_SR)) B * gammaMeasure m (m / (γ_T * Ω_RD)) C) := by
      simp only [μ, quasiStaticChannelMeasure_def, Measure.prod_prod]
    constructor
    · have hsub : (Set.Iic c₁ ×ˢ (Set.univ ×ˢ Set.Iic c₁)) ≤ᵐ[μ] E := by
        filter_upwards [ae_pos_quasiStaticChannelMeasure m Ω_SD Ω_SR Ω_RD γ_T]
          with ω ⟨h1, _, h3⟩ ⟨hSD_le, _, hRD_le⟩
        change ω ∈ E; simp only [E, Set.mem_ofPred_eq, mem_coopOutageEvent_iff]
        have hmem := mem_biUnion_broadcastEvent (M := M) (K := M) (by omega) hR (fun _ ↦ ω.2.1)
        rw [Set.mem_iUnion₂] at hmem; obtain ⟨r, hr, hbc⟩ := hmem
        refine ⟨r, hr, hbc, ?_⟩
        have hrM : r ≤ M := (Finset.mem_Icc.mp hr).2; rw [accMutualInfo_const hrM]
        have hSD_le' : ω.1 ≤ (2 : ℝ) ^ (R / (M : ℝ)) - 1 := hSD_le
        have hRD_le' : ω.2.2 ≤ (2 : ℝ) ^ (R / (M : ℝ)) - 1 := hRD_le
        have hSD_log := (Real.logb_le_iff_le_rpow one_lt_two (by linarith)).mpr
          (show 1 + ω.1 ≤ (2 : ℝ) ^ (R / (M : ℝ)) by linarith)
        have hRD_log := (Real.logb_le_iff_le_rpow one_lt_two (by linarith)).mpr
          (show 1 + ω.2.2 ≤ (2 : ℝ) ^ (R / (M : ℝ)) by linarith)
        have hsum_cast : (r : ℝ) + ((M - r : ℕ) : ℝ) = (M : ℝ) := by
          exact_mod_cast Nat.add_sub_of_le hrM
        calc (r : ℝ) * Real.logb 2 (1 + ω.1) + ((M - r : ℕ) : ℝ) * Real.logb 2 (1 + ω.2.2)
            ≤ (r : ℝ) * (R / (M : ℝ)) + ((M - r : ℕ) : ℝ) * (R / (M : ℝ)) :=
              add_le_add (mul_le_mul_of_nonneg_left hSD_log (Nat.cast_nonneg r))
                (mul_le_mul_of_nonneg_left hRD_log (Nat.cast_nonneg _))
          _ = R := by rw [← add_mul, hsum_cast, mul_div_cancel₀ _ hM_pos.ne']
      have hmeas := ENNReal.toReal_mono (measure_ne_top μ E) (measure_mono_ae hsub)
      rw [hprod_eq, measure_univ, one_mul, ENNReal.toReal_mul] at hmeas
      simpa only [fSD, fRD, cdf_eq_real, MeasureTheory.measureReal_def, quasiStaticOutageProb_def]
        using hmeas
    · have hsub : E ≤ᵐ[μ]
          (Set.Iic c₂ ×ˢ (Set.univ ×ˢ Set.Iic c₂)) ∪ (Set.Iic c₂ ×ˢ (Set.Iic c₂ ×ˢ Set.univ)) := by
        filter_upwards [ae_pos_quasiStaticChannelMeasure m Ω_SD Ω_SR Ω_RD γ_T]
          with ω ⟨h1, h2, h3⟩ hE
        simp only [E, Set.mem_ofPred_eq, mem_coopOutageEvent_iff] at hE
        obtain ⟨r, hr, hbc, hacc⟩ := hE; obtain ⟨hr1, hrM⟩ := Finset.mem_Icc.mp hr
        rw [accMutualInfo_const hrM] at hacc
        have hl1 := Real.logb_nonneg one_lt_two (by linarith : (1 : ℝ) ≤ 1 + ω.1)
        have hl2 := Real.logb_nonneg one_lt_two (by linarith : (1 : ℝ) ≤ 1 + ω.2.1)
        have hl3 := Real.logb_nonneg one_lt_two (by linarith : (1 : ℝ) ≤ 1 + ω.2.2)
        have hSD_le : ω.1 ≤ c₂ := by
          have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
          have hlog : Real.logb 2 (1 + ω.1) ≤ R := by nlinarith [Nat.cast_nonneg (α := ℝ) (M - r)]
          dsimp only [c₂]; linarith [(Real.logb_le_iff_le_rpow one_lt_two (by linarith)).mp hlog]
        rcases lt_or_eq_of_le hrM with hr_lt | hr_eq
        · left; refine ⟨hSD_le, trivial, ?_⟩
          have hmr1 : (1 : ℝ) ≤ ((M - r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ M - r by omega)
          have hlog : Real.logb 2 (1 + ω.2.2) ≤ R := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
          change ω.2.2 ≤ c₂; dsimp only [c₂]
          linarith [(Real.logb_le_iff_le_rpow one_lt_two (by linarith)).mp hlog]
        · right; refine ⟨hSD_le, ?_, trivial⟩
          rw [hr_eq, mem_broadcastEvent_iff,
            ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl M),
            relayMutualInfo_const (Nat.sub_le M 1)] at hbc
          have hm1 : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ M - 1 by omega)
          have hlog : Real.logb 2 (1 + ω.2.1) ≤ R := by nlinarith
          change ω.2.1 ≤ c₂; dsimp only [c₂]
          linarith [(Real.logb_le_iff_le_rpow one_lt_two (by linarith)).mp hlog]
      have hmeas := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _,
        measure_ne_top μ _⟩) ((measure_mono_ae hsub).trans (measure_union_le _ _))).trans_eq
        (ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _))
      rw [hprod_eq, hprod_eq, measure_univ, measure_univ, one_mul, mul_one, ENNReal.toReal_mul,
        ENNReal.toReal_mul] at hmeas
      have hle_sum : quasiStaticOutageProb m Ω_SD Ω_SR Ω_RD M R γ_T ≤
          fSD c₂ γ_T * fRD c₂ γ_T + fSD c₂ γ_T * fSR c₂ γ_T := by
        simpa only [fSD, fSR, fRD, cdf_eq_real, MeasureTheory.measureReal_def,
          quasiStaticOutageProb_def] using hmeas
      have hfSD_nn : 0 ≤ fSD c₂ γ_T := cdf_nonneg _ _
      nlinarith [le_max_left (fRD c₂ γ_T) (fSR c₂ γ_T), le_max_right (fRD c₂ γ_T) (fSR c₂ γ_T)]
  have hcdf_pos (Ω c γ_T : ℝ) (hΩ : 0 < Ω) (hc : 0 < c) (hγ0 : 0 < γ_T) :
      0 < cdf (gammaMeasure m (m / (γ_T * Ω))) c :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (div_pos
      (Real.rpow_pos_of_pos (mul_pos (by positivity) hc) m)
      (mul_pos hm (Real.Gamma_pos_of_pos hm)))) (cdf_gammaMeasure_bounds hm (by positivity) hc).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ_T hγ1
    have hγ0 : 0 < γ_T := zero_lt_one.trans hγ1; have hlog := Real.log_pos hγ1
    obtain ⟨hlb, hub⟩ := hbounds γ_T hγ0
    have hSD2 := hcdf_pos Ω_SD c₂ γ_T hΩ_SD hc₂ hγ0
    have hRD2 := hcdf_pos Ω_RD c₂ γ_T hΩ_RD hc₂ hγ0
    have hSR2 := hcdf_pos Ω_SR c₂ γ_T hΩ_SR hc₂ hγ0
    have hP_pos := lt_of_lt_of_le (mul_pos (hcdf_pos Ω_SD c₁ γ_T hΩ_SD hc₁ hγ0)
      (hcdf_pos Ω_RD c₁ γ_T hΩ_RD hc₁ hγ0)) hlb
    have hmax_pos : 0 < max (fRD c₂ γ_T) (fSR c₂ γ_T) := lt_of_lt_of_le hRD2 (le_max_left _ _)
    have hlog_le := Real.log_le_log hP_pos hub
    rw [Real.log_mul (mul_pos two_pos hSD2).ne' hmax_pos.ne',
      Real.log_mul two_pos.ne' hSD2.ne'] at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le hlog.le
    have hmax_log : Real.log (max (fRD c₂ γ_T) (fSR c₂ γ_T)) =
        max (Real.log (fRD c₂ γ_T)) (Real.log (fSR c₂ γ_T)) := by
      rcases le_total (fRD c₂ γ_T) (fSR c₂ γ_T) with h | h
      · rw [max_eq_right h, max_eq_right (Real.log_le_log hRD2 h)]
      · rw [max_eq_left h, max_eq_left (Real.log_le_log hSR2 h)]
    rw [hmax_log, add_div, add_div] at hdiv
    have hmin_eq : min (-(Real.log (fRD c₂ γ_T) / Real.log γ_T))
        (-(Real.log (fSR c₂ γ_T) / Real.log γ_T)) =
        -(max (Real.log (fRD c₂ γ_T)) (Real.log (fSR c₂ γ_T)) / Real.log γ_T) := by
      rcases le_total (Real.log (fRD c₂ γ_T)) (Real.log (fSR c₂ γ_T)) with h | h
      · rw [max_eq_right h, min_eq_right (neg_le_neg (div_le_div_of_nonneg_right h hlog.le))]
      · rw [max_eq_left h, min_eq_left (neg_le_neg (div_le_div_of_nonneg_right h hlog.le))]
    rw [hmin_eq]; linarith
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ_T hγ1
    have hγ0 : 0 < γ_T := zero_lt_one.trans hγ1; have hlog := Real.log_pos hγ1
    have hSD1 := hcdf_pos Ω_SD c₁ γ_T hΩ_SD hc₁ hγ0
    have hRD1 := hcdf_pos Ω_RD c₁ γ_T hΩ_RD hc₁ hγ0
    have hlog_le := Real.log_le_log (mul_pos hSD1 hRD1) (hbounds γ_T hγ0).1
    rw [Real.log_mul hSD1.ne' hRD1.ne'] at hlog_le
    have hdiv := div_le_div_of_nonneg_right hlog_le hlog.le; rw [add_div] at hdiv; linarith

/-! ### Section 4: Long-Term Average Throughput (LTAT) and Optimal Rate Selection -/

/-- Long-term average throughput (LTAT) of cooperative HARQ-IR at transmission rate `R`. -/
def ltat {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ) (R : ℝ) : ℝ :=
  R * (1 - outageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD M R) /
    (1 + ∑ l ∈ Finset.Icc 1 (M - 1), outageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD l R)
/-- Unfolding formula for `ltat`. -/
theorem ltat_def {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ) (R : ℝ) :
    ltat m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD R =
      R * (1 - outageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD M R) /
        (1 + ∑ l ∈ Finset.Icc 1 (M - 1), outageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD l R) :=
  (rfl)

private lemma one_le_ltat_denom {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ)
    (R : ℝ) : 1 ≤ 1 + ∑ l ∈ Finset.Icc 1 (M - 1),
      outageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD l R :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ outageProb_nonneg _ _ _ _ _ _ _ _ _)

/-- `ltat` is nonnegative for every nonnegative transmission rate `R ≥ 0`. -/
theorem ltat_nonneg {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ)
    {R : ℝ} (hR : 0 ≤ R) : 0 ≤ ltat m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD R := by
  rw [ltat_def]
  exact div_nonneg (mul_nonneg hR (sub_nonneg.mpr (outageProb_le_one _ _ _ _ _ _ _ _ _)))
    (zero_le_one.trans (one_le_ltat_denom m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD R))

/-- `ltat` never exceeds the transmission rate `R` for `R ≥ 0`. -/
theorem ltat_le_rate {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ)
    {R : ℝ} (hR : 0 ≤ R) : ltat m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD R ≤ R := by
  rw [ltat_def]
  exact (div_le_self (mul_nonneg hR (sub_nonneg.mpr (outageProb_le_one _ _ _ _ _ _ _ _ _)))
    (one_le_ltat_denom m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD R)).trans
    (mul_le_of_le_one_right hR (sub_le_self 1 (outageProb_nonneg _ _ _ _ _ _ _ _ _)))

/-- `ltat` vanishes at `R = 0`. -/
@[simp, grind =] theorem ltat_zero {M : ℕ} (m : ℝ)
    (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ) :
    ltat m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD 0 = 0 := by rw [ltat_def, zero_mul, zero_div]

private lemma continuous_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simp [continuous_const]
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦
      hf i (Finset.mem_cons.mpr (.inr hi)))

/-- `ltat` is continuous as a function of the transmission rate `R`. -/
theorem ltat_continuous {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ) :
    Continuous (ltat m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD) := by
  rw [show ltat m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD = fun R ↦
      R * (1 - outageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD M R) /
        (1 + ∑ l ∈ Finset.Icc 1 (M - 1), outageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD l R)
      from funext (ltat_def m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD)]
  refine (continuous_id.mul (continuous_const.sub
    (outageProb_continuous m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD le_rfl))).div
    (continuous_const.add (continuous_sum_real _ fun l hl ↦
      outageProb_continuous m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD
        (Nat.le_trans (Finset.mem_Icc.mp hl).2 (Nat.sub_le M 1))))
    fun R ↦ (lt_of_lt_of_le zero_lt_one
      (one_le_ltat_denom m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD R)).ne'

/-- Optimal outage-constrained LTAT value for maximum allowable outage probability `ϑ`. -/
def optimalLTAT {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ) (ϑ : ℝ) : ℝ :=
  sSup (ltat m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD ''
    {R : ℝ | 0 ≤ R ∧ outageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD M R ≤ ϑ})
/-- Unfolding formula for `optimalLTAT`. -/
theorem optimalLTAT_def {M : ℕ} (m : ℝ) (Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ)
    (ϑ : ℝ) : optimalLTAT m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD ϑ =
    sSup (ltat m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD ''
      {R : ℝ | 0 ≤ R ∧ outageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD M R ≤ ϑ}) := (rfl)

/-- **Existence of an Optimal Rate under Outage Constraint**: for `1 ≤ M`, valid parameters, and
`0 < ϑ < 1`, the feasible rate set `{R ≥ 0 | P_out(M, R) ≤ ϑ}` is compact and nonempty, and `ltat`
attains its maximum on it. -/
theorem exists_max_ltat_of_outage_constraint {M : ℕ} (hM : 1 ≤ M) {m : ℝ}
    {Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ} {ϑ : ℝ}
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_SR : ∀ l, 0 < Ω_SR l) (hlam_SR : ∀ l, |lam_SR l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) :
    let S := {R : ℝ | 0 ≤ R ∧ outageProb m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD M R ≤ ϑ}
    IsCompact S ∧ S.Nonempty ∧
      ∃ R_opt ∈ S, ∀ R ∈ S, ltat m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD R ≤
        ltat m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD R_opt := by
  intro S
  have hne : S.Nonempty := ⟨0, le_rfl, by
    rw [outageProb_of_nonpos m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD le_rfl le_rfl]; exact hϑ0.le⟩
  have hclosed : IsClosed S := isClosed_Ici.inter (isClosed_Iic.preimage
    (outageProb_continuous m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD le_rfl))
  obtain ⟨R_max, hR_max⟩ := eventually_atTop.mp
    ((tendsto_outageProb_atTop hM hm hΩ_SD hlam_SD hΩ_SR hlam_SR hΩ_RD hlam_RD).eventually
      (Ioi_mem_nhds hϑ1))
  have hsub : S ⊆ Set.Icc 0 (max 0 R_max) := fun R ⟨hR0, hRout⟩ ↦ ⟨hR0, by
    by_contra hgt; push Not at hgt
    exact absurd hRout (not_le.mpr (hR_max R ((le_max_right 0 R_max).trans hgt.le)))⟩
  have hcompact : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed hsub
  obtain ⟨R_opt, hR_opt, hmax⟩ := hcompact.exists_isMaxOn hne
    (ltat_continuous m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD).continuousOn
  exact ⟨hcompact, hne, R_opt, hR_opt, fun R hR ↦ hmax hR⟩

/-- Monotonicity of `optimalLTAT` in the outage threshold `ϑ` (`0 < ϑ₁ ≤ ϑ₂ < 1`). -/
theorem optimalLTAT_mono {M : ℕ} (hM : 1 ≤ M) {m : ℝ}
    {Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD : Fin M → ℝ} {ϑ₁ ϑ₂ : ℝ}
    (hm : 0 < m) (hΩ_SD : ∀ l, 0 < Ω_SD l) (hlam_SD : ∀ l, |lam_SD l| < 1)
    (hΩ_SR : ∀ l, 0 < Ω_SR l) (hlam_SR : ∀ l, |lam_SR l| < 1)
    (hΩ_RD : ∀ l, 0 < Ω_RD l) (hlam_RD : ∀ l, |lam_RD l| < 1)
    (hϑ₁ : 0 < ϑ₁) (hϑ₁₂ : ϑ₁ ≤ ϑ₂) (hϑ₂ : ϑ₂ < 1) :
    optimalLTAT m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD ϑ₁ ≤
      optimalLTAT m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD ϑ₂ := by
  obtain ⟨_, hne₁, _, _, _⟩ := exists_max_ltat_of_outage_constraint hM hm hΩ_SD hlam_SD
    hΩ_SR hlam_SR hΩ_RD hlam_RD hϑ₁ (lt_of_le_of_lt hϑ₁₂ hϑ₂)
  obtain ⟨_, _, R₂, _, hmax₂⟩ := exists_max_ltat_of_outage_constraint hM hm hΩ_SD hlam_SD
    hΩ_SR hlam_SR hΩ_RD hlam_RD (lt_of_lt_of_le hϑ₁ hϑ₁₂) hϑ₂
  rw [optimalLTAT_def, optimalLTAT_def]
  refine csSup_le_csSup ⟨ltat m Ω_SD lam_SD Ω_SR lam_SR Ω_RD lam_RD R₂, ?_⟩
    (hne₁.image _) (Set.image_mono fun R ⟨hR0, hRout⟩ ↦ ⟨hR0, hRout.trans hϑ₁₂⟩)
  rintro _ ⟨R, hR, rfl⟩; exact hmax₂ R hR

end Papers.arxiv_2209_10946
end
