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

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.ChiSquared.Basic
import PaperLib.Probability.GenericChaining.HalfSpaceCover

/-!
# Media-Based Modulation System Model and Diversity-Multiplexing Definitions

This module formalizes the system model, diversity and spatial multiplexing gain asymptotics, and
maximum-likelihood (ML) conditional pairwise error probability for a $1 \times N_r$ Single-Input
Multiple-Output Media-Based Modulation (SIMO-MBM) system over a static Rayleigh-fading additive
white Gaussian noise (AWGN) channel, reusing the canonical Gaussian tail function
`ProbabilityTheory.gaussianQ`.

## Main declarations

- `Papers.arxiv_2202_02882.AchievesMultiplexingGain`,
  `Papers.arxiv_2202_02882.AchievesDiversityGain`, and
  `Papers.arxiv_2202_02882.AchievesDMT`: asymptotic spatial multiplexing gain $r$ and diversity
  gain $d$ definitions.
- `Papers.arxiv_2202_02882.realDim`, `Papers.arxiv_2202_02882.halfSnr`,
  `Papers.arxiv_2202_02882.awgnMeasure`, `Papers.arxiv_2202_02882.mbmPointMeasure`, and
  `Papers.arxiv_2202_02882.mbmEnsembleMeasure`: canonical probability measures for the
  $n = 2 N_r$ real-dimensional SIMO-MBM constellation and unit-variance AWGN vector.
- `Papers.arxiv_2202_02882.mlPairwiseErrorEvent` and
  `Papers.arxiv_2202_02882.mlDecodingErrorEvent`: ML decoding pairwise and union error events.
- `Papers.arxiv_2202_02882.awgn_mlPairwiseError_prob`: exact conditional pairwise error
  probability $\mathbb{P}(\lVert \mathbf{h}_0 + \mathbf{z} - \mathbf{h}_i \rVert^2 \le
  \lVert \mathbf{z} \rVert^2) = Q(\lVert \mathbf{h}_0 - \mathbf{h}_i \rVert / 2)$.

## Source correspondence

- `DMT_arxiv.tex` (`arXiv:2202.02882v1`):
  - Section 1.1 (`Diversity and Multiplexing`, lines 53–61): `AchievesMultiplexingGain`,
    `AchievesDiversityGain`, `AchievesDMT`.
  - Section 2 (, lines 77–105, Figure ):
    `realDim`, `awgnMeasure`, `mbmPointMeasure`, `mbmEnsembleMeasure`.
  - Section 3 (, lines 108–124, ):
    `mlPairwiseErrorEvent`, `mlDecodingErrorEvent`, `awgn_mlPairwiseError_prob`,
    `exactPEPIntegral`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in later sections.
-/

public section

namespace Papers.arxiv_2202_02882

open scoped NNReal ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

/-! ### Gaussian Tail $Q$-Function Bridge -/

private lemma gaussianQ_eq_measureReal_Ici (x : ℝ) :
    gaussianQ x = (gaussianReal 0 1).real (Ici x) := by
  rw [gaussianQ_eq_measureReal_Ioi]
  have h0 : gaussianReal 0 1 {x} = 0 := by
    rw [gaussianReal_apply 0 one_ne_zero]
    simp
  refine congrArg ENNReal.toReal (le_antisymm (measure_mono Ioi_subset_Ici_self) ?_)
  calc gaussianReal 0 1 (Ici x)
      = gaussianReal 0 1 ({x} ∪ Ioi x) := by rw [← Ioi_union_left, union_comm]
    _ ≤ gaussianReal 0 1 {x} + gaussianReal 0 1 (Ioi x) := measure_union_le _ _
    _ = gaussianReal 0 1 (Ioi x) := by rw [h0, zero_add]

/-! ### Diversity and Spatial Multiplexing Gains -/

/-- A coding/modulation family with rate function $R(\mathsf{snr})$ achieves spatial
multiplexing gain $r$ if $\lim_{\mathsf{snr} \to \infty} R(\mathsf{snr}) / \log \mathsf{snr} = r$.
-/
def AchievesMultiplexingGain (R : ℝ → ℝ) (r : ℝ) : Prop :=
  Tendsto (fun snr ↦ R snr / Real.log snr) atTop (𝓝 r)

theorem achievesMultiplexingGain_def (R : ℝ → ℝ) (r : ℝ) :
    AchievesMultiplexingGain R r ↔
      Tendsto (fun snr ↦ R snr / Real.log snr) atTop (𝓝 r) := by
  unfold AchievesMultiplexingGain; rfl

/-- A coding/modulation family with positive average error probability $P_e(\mathsf{snr})$ achieves
diversity gain $d$ if $P_e(\mathsf{snr}) > 0$ eventually and
$\lim_{\mathsf{snr} \to \infty} \log P_e(\mathsf{snr}) / \log \mathsf{snr} = -d$. -/
def AchievesDiversityGain (Pe : ℝ → ℝ) (d : ℝ) : Prop :=
  (∀ᶠ snr in atTop, 0 < Pe snr) ∧
    Tendsto (fun snr ↦ Real.log (Pe snr) / Real.log snr) atTop (𝓝 (-d))

theorem achievesDiversityGain_def (Pe : ℝ → ℝ) (d : ℝ) :
    AchievesDiversityGain Pe d ↔
      (∀ᶠ snr in atTop, 0 < Pe snr) ∧
        Tendsto (fun snr ↦ Real.log (Pe snr) / Real.log snr) atTop (𝓝 (-d)) := by
  unfold AchievesDiversityGain; rfl

/-- A coding/modulation family achieves diversity-multiplexing trade-off pair $(r, d)$ if it
simultaneously achieves spatial multiplexing gain $r$ and diversity gain $d$. -/
def AchievesDMT (R Pe : ℝ → ℝ) (r d : ℝ) : Prop :=
  AchievesMultiplexingGain R r ∧ AchievesDiversityGain Pe d

theorem achievesDMT_def (R Pe : ℝ → ℝ) (r d : ℝ) :
    AchievesDMT R Pe r d ↔ AchievesMultiplexingGain R r ∧ AchievesDiversityGain Pe d := by
  unfold AchievesDMT; rfl

/-- Squeeze criterion for diversity gain: if $P_e(\mathsf{snr})$ is sandwiched asymptotically
between $C_1 \mathsf{snr}^{-d}$ and $C_2 \mathsf{snr}^{-d}$ with $0 < C_1 \le C_2$, then
$P_e$ achieves diversity gain $d$. -/
theorem achievesDiversityGain_of_sandwich {Pe : ℝ → ℝ} {d C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁)
    (hbound : ∀ᶠ snr in atTop,
      C₁ * snr ^ (-d) ≤ Pe snr ∧ Pe snr ≤ C₂ * snr ^ (-d)) :
    AchievesDiversityGain Pe d := by
  rw [achievesDiversityGain_def]
  refine ⟨?_, ?_⟩
  · filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with snr ⟨hlo, _⟩ hsnr_pos
    exact lt_of_lt_of_le (mul_pos hC₁ (Real.rpow_pos_of_pos hsnr_pos _)) hlo
  · have hlim_lo : Tendsto (fun snr : ℝ ↦ Real.log C₁ / Real.log snr - d) atTop (𝓝 (-d)) := by
      have h0 : Tendsto (fun snr : ℝ ↦ Real.log C₁ / Real.log snr) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      simpa using h0.sub tendsto_const_nhds
    have hlim_hi : Tendsto (fun snr : ℝ ↦ Real.log C₂ / Real.log snr - d) atTop (𝓝 (-d)) := by
      have h0 : Tendsto (fun snr : ℝ ↦ Real.log C₂ / Real.log snr) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
      simpa using h0.sub tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
    · filter_upwards [hbound, eventually_gt_atTop (1 : ℝ)] with snr ⟨hlo, _⟩ hsnr1
      have hlog_pos : 0 < Real.log snr := Real.log_pos hsnr1
      have hsnr_pos : 0 < snr := zero_lt_one.trans hsnr1
      have hpos1 : 0 < C₁ * snr ^ (-d) := mul_pos hC₁ (Real.rpow_pos_of_pos hsnr_pos _)
      have hlog_le := Real.log_le_log hpos1 hlo
      rw [Real.log_mul hC₁.ne' (Real.rpow_pos_of_pos hsnr_pos _).ne',
        Real.log_rpow hsnr_pos] at hlog_le
      calc Real.log C₁ / Real.log snr - d
          = (Real.log C₁ + (-d) * Real.log snr) / Real.log snr := by
            field_simp [hlog_pos.ne']
            ring
        _ ≤ Real.log (Pe snr) / Real.log snr :=
            div_le_div_of_nonneg_right hlog_le hlog_pos.le
    · filter_upwards [hbound, eventually_gt_atTop (1 : ℝ)] with snr ⟨hlo, hhi⟩ hsnr1
      have hlog_pos : 0 < Real.log snr := Real.log_pos hsnr1
      have hsnr_pos : 0 < snr := zero_lt_one.trans hsnr1
      have hPe_pos : 0 < Pe snr :=
        lt_of_lt_of_le (mul_pos hC₁ (Real.rpow_pos_of_pos hsnr_pos _)) hlo
      have hC₂ : 0 < C₂ := by
        have hpos2 : 0 < C₂ * snr ^ (-d) := lt_of_lt_of_le hPe_pos hhi
        exact pos_of_mul_pos_left hpos2 (Real.rpow_nonneg hsnr_pos.le _)
      have hlog_le := Real.log_le_log hPe_pos hhi
      rw [Real.log_mul hC₂.ne' (Real.rpow_pos_of_pos hsnr_pos _).ne',
        Real.log_rpow hsnr_pos] at hlog_le
      calc Real.log (Pe snr) / Real.log snr
          ≤ (Real.log C₂ + (-d) * Real.log snr) / Real.log snr :=
            div_le_div_of_nonneg_right hlog_le hlog_pos.le
        _ = Real.log C₂ / Real.log snr - d := by
            field_simp [hlog_pos.ne']
            ring

/-! ### SIMO-MBM System Model and ML Pairwise Error Probability -/

/-- Number of real dimensions $n = 2 N_r$ corresponding to $N_r$ complex receive antennas. -/
def realDim (Nr : ℕ) : ℕ := 2 * Nr

@[simp]
theorem realDim_eq (Nr : ℕ) : realDim Nr = 2 * Nr := by
  unfold realDim; rfl

/-- Half-SNR parameter $c := \mathsf{snr} / 2$ used throughout the paper. -/
noncomputable def halfSnr (snr : ℝ) : ℝ := snr / 2

theorem halfSnr_def (snr : ℝ) : halfSnr snr = snr / 2 := by
  unfold halfSnr; rfl

/-- Standard unit-variance AWGN noise distribution $\mathcal{N}(0, I_n)$ on $\mathbb{R}^n$. -/
noncomputable def awgnMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 1

theorem awgnMeasure_def (n : ℕ) :
    awgnMeasure n = Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
  unfold awgnMeasure; rfl

/-- Distribution $\mathcal{N}(0, \mathsf{snr}\, I_n)$ of a single MBM constellation vector
$\mathbf{h}_m \in \mathbb{R}^n$ under static Rayleigh fading with average per-dimension energy
$\mathsf{snr} \ge 0$. -/
noncomputable def mbmPointMeasure (n : ℕ) (snr : ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 snr

theorem mbmPointMeasure_def (n : ℕ) (snr : ℝ≥0) :
    mbmPointMeasure n snr = Measure.pi fun _ : Fin n ↦ gaussianReal 0 snr := by
  unfold mbmPointMeasure; rfl

/-- Joint ensemble distribution of $M$ i.i.d. MBM constellation vectors
$(\mathbf{h}_0, \dots, \mathbf{h}_{M-1}) \in (\mathbb{R}^n)^M$. -/
noncomputable def mbmEnsembleMeasure (M n : ℕ) (snr : ℝ≥0) : Measure (Fin M → Fin n → ℝ) :=
  Measure.pi fun _ : Fin M ↦ mbmPointMeasure n snr

theorem mbmEnsembleMeasure_def (M n : ℕ) (snr : ℝ≥0) :
    mbmEnsembleMeasure M n snr = Measure.pi fun _ : Fin M ↦ mbmPointMeasure n snr := by
  unfold mbmEnsembleMeasure; rfl

instance instIsProbabilityMeasure_awgnMeasure (n : ℕ) :
    IsProbabilityMeasure (awgnMeasure n) := by
  unfold awgnMeasure
  infer_instance

instance instIsProbabilityMeasure_mbmPointMeasure (n : ℕ) (snr : ℝ≥0) :
    IsProbabilityMeasure (mbmPointMeasure n snr) := by
  unfold mbmPointMeasure
  infer_instance

instance instIsProbabilityMeasure_mbmEnsembleMeasure (M n : ℕ) (snr : ℝ≥0) :
    IsProbabilityMeasure (mbmEnsembleMeasure M n snr) := by
  unfold mbmEnsembleMeasure
  infer_instance

/-- Maximum-likelihood (ML) pairwise decoding error event $\{\mathbf{h}_0 \to \mathbf{h}_i \mid
\mathbf{h}_0\} = \{\lVert \mathbf{y} - \mathbf{h}_i \rVert^2 \le \lVert \mathbf{y} -
\mathbf{h}_0 \rVert^2\}$ at received signal $\mathbf{y} \in \mathbb{R}^n$. -/
def mlPairwiseErrorEvent {n : ℕ} (h₀ hᵢ y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖y - hᵢ‖ ^ 2 ≤ ‖y - h₀‖ ^ 2

theorem mlPairwiseErrorEvent_def {n : ℕ} (h₀ hᵢ y : EuclideanSpace ℝ (Fin n)) :
    mlPairwiseErrorEvent h₀ hᵢ y ↔ ‖y - hᵢ‖ ^ 2 ≤ ‖y - h₀‖ ^ 2 := by
  unfold mlPairwiseErrorEvent; rfl

/-- Maximum-likelihood decoding error event when message $m_0$ is transmitted over an $M$-point
MBM constellation $\mathbf{h} = (\mathbf{h}_0, \dots, \mathbf{h}_{M-1})$. -/
def mlDecodingErrorEvent {M n : ℕ} (h : Fin M → EuclideanSpace ℝ (Fin n))
    (m₀ : Fin M) (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ i : Fin M, i ≠ m₀ ∧ mlPairwiseErrorEvent (h m₀) (h i) y

theorem mlDecodingErrorEvent_def {M n : ℕ} (h : Fin M → EuclideanSpace ℝ (Fin n))
    (m₀ : Fin M) (y : EuclideanSpace ℝ (Fin n)) :
    mlDecodingErrorEvent h m₀ y ↔
      ∃ i : Fin M, i ≠ m₀ ∧ mlPairwiseErrorEvent (h m₀) (h i) y := by
  unfold mlDecodingErrorEvent; rfl

/-- Algebraic characterization of the ML pairwise error event for $\mathbf{y} = \mathbf{h}_0 +
\mathbf{z}$: $\lVert \mathbf{h}_0 + \mathbf{z} - \mathbf{h}_i \rVert^2 \le \lVert \mathbf{z}
\rVert^2$ holds if and only if $\lVert \mathbf{h}_0 - \mathbf{h}_i \rVert^2 \le 2 \langle
\mathbf{h}_i - \mathbf{h}_0, \mathbf{z} \rangle$. -/
lemma mlPairwiseErrorEvent_add_iff {n : ℕ} (h₀ hᵢ z : EuclideanSpace ℝ (Fin n)) :
    mlPairwiseErrorEvent h₀ hᵢ (h₀ + z) ↔
      ‖h₀ - hᵢ‖ ^ 2 ≤ 2 * ∑ d : Fin n, (hᵢ.ofLp d - h₀.ofLp d) * z.ofLp d := by
  rw [mlPairwiseErrorEvent_def]
  have hy₀ : h₀ + z - h₀ = z := add_sub_cancel_left h₀ z
  have hyᵢ : h₀ + z - hᵢ = z + (h₀ - hᵢ) := by abel
  rw [hy₀, hyᵢ, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.add_apply, PiLp.sub_apply]
  have hsum : ∑ d : Fin n, (z.ofLp d + (h₀.ofLp d - hᵢ.ofLp d)) ^ 2 =
      ∑ d : Fin n, z.ofLp d ^ 2 + ∑ d : Fin n, (h₀.ofLp d - hᵢ.ofLp d) ^ 2 -
        2 * ∑ d : Fin n, (hᵢ.ofLp d - h₀.ofLp d) * z.ofLp d := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [hsum]
  constructor <;> intro h <;> linarith

/-- Exact conditional pairwise error probability given distinct constellation vectors
$\mathbf{h}_0 \ne \mathbf{h}_i$ under standard AWGN $\mathbf{z} \sim \mathcal{N}(0, I_n)$:
$$\mathbb{P}\big(\lVert \mathbf{h}_0 + \mathbf{z} - \mathbf{h}_i \rVert^2 \le
\lVert \mathbf{z} \rVert^2\big) = Q\!\left(\frac{\lVert \mathbf{h}_0 - \mathbf{h}_i
\rVert}{2}\right).$$ -/
theorem awgn_mlPairwiseError_prob {n : ℕ} {h₀ hᵢ : EuclideanSpace ℝ (Fin n)} (hne : h₀ ≠ hᵢ) :
    (awgnMeasure n).real
      {z : Fin n → ℝ | mlPairwiseErrorEvent h₀ hᵢ (h₀ + WithLp.toLp 2 z)} =
      gaussianQ (‖h₀ - hᵢ‖ / 2) := by
  have hdist_pos : 0 < ‖h₀ - hᵢ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let u : Fin n → ℝ := fun d ↦ (hᵢ.ofLp d - h₀.ofLp d) / ‖h₀ - hᵢ‖
  have hu_sq : ∑ d : Fin n, u d ^ 2 = 1 := by
    have hnorm_sq : ∑ d : Fin n, (hᵢ.ofLp d - h₀.ofLp d) ^ 2 = ‖h₀ - hᵢ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      ring
    simp only [u, div_pow, ← Finset.sum_div, hnorm_sq]
    exact div_self (pow_ne_zero 2 hdist_pos.ne')
  have hset : {z : Fin n → ℝ | mlPairwiseErrorEvent h₀ hᵢ (h₀ + WithLp.toLp 2 z)} =
      {z : Fin n → ℝ | ‖h₀ - hᵢ‖ / 2 ≤ ∑ d : Fin n, u d * z d} := by
    ext z
    simp only [mem_ofPred_eq, mlPairwiseErrorEvent_add_iff, u]
    have hsum : ∑ d : Fin n, (hᵢ.ofLp d - h₀.ofLp d) / ‖h₀ - hᵢ‖ * z d =
        (∑ d : Fin n, (hᵢ.ofLp d - h₀.ofLp d) * z d) / ‖h₀ - hᵢ‖ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      ring
    rw [hsum, div_le_div_iff₀ two_pos hdist_pos]
    constructor <;> intro h <;> nlinarith
  rw [hset, awgnMeasure,
    ProbabilityTheory.measureReal_halfSpace_pi_gaussianReal_of_sum_sq_eq_one hu_sq,
    gaussianQ_eq_measureReal_Ici]

/-! ### Exact Ensemble Pairwise Error Probability Integral -/

/-- Exact pairwise error probability averaged over the Rayleigh-fading MBM ensemble
(equation `(122)`):
$$\overline{\phi(\mathbf{h}_0, \mathbf{h}_i)} = \int_0^\infty
Q\!\left(\sqrt{\frac{\mathsf{snr}\, x}{2}}\right) f(x; n)\, \mathrm{d}x,$$
where $f(x; n)$ is the probability density function of the chi-squared distribution with $n$
degrees of freedom. -/
noncomputable def exactPEPIntegral (n : ℕ) (snr : ℝ) : ℝ :=
  ∫ x in Ioi 0, gaussianQ (Real.sqrt (snr * x / 2)) * TauCeti.Probability.chiSquaredPDFReal n x

theorem exactPEPIntegral_def (n : ℕ) (snr : ℝ) :
    exactPEPIntegral n snr =
      ∫ x in Ioi 0,
        gaussianQ (Real.sqrt (snr * x / 2)) * TauCeti.Probability.chiSquaredPDFReal n x := by
  unfold exactPEPIntegral; rfl

theorem integrable_gaussianQ_chiSquaredMeasure {n : ℕ} (hn : 1 ≤ n) (snr : ℝ) :
    Integrable (fun x : ℝ ↦ gaussianQ (Real.sqrt (snr * x / 2)))
      (TauCeti.Probability.chiSquaredMeasure n) := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure n) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
  have hcont : Continuous (fun x : ℝ ↦ gaussianQ (Real.sqrt (snr * x / 2))) :=
    continuous_gaussianQ.comp
      (Real.continuous_sqrt.comp ((continuous_id.const_mul snr).div_const 2))
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianQ_nonneg _)]
  exact (gaussianQ_lt_one _).le

theorem integrable_gaussianQ_mul_chiSquaredPDFReal {n : ℕ} (hn : 1 ≤ n) (snr : ℝ) :
    Integrable (fun x : ℝ ↦
      gaussianQ (Real.sqrt (snr * x / 2)) * TauCeti.Probability.chiSquaredPDFReal n x) volume := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hint_meas := integrable_gaussianQ_chiSquaredMeasure hn snr
  rw [TauCeti.Probability.chiSquaredMeasure_eq_withDensity hk] at hint_meas
  have h1 := (integrable_withDensity_iff (TauCeti.Probability.measurable_chiSquaredPDF n)
    (ae_of_all _ fun x ↦ by
      rw [TauCeti.Probability.chiSquaredPDF_eq_ofReal]
      exact ENNReal.ofReal_lt_top)).mp hint_meas
  refine h1.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.chiSquaredPDF_eq_ofReal,
    ENNReal.toReal_ofReal (TauCeti.Probability.chiSquaredPDFReal_nonneg hk.le x)]

theorem exactPEPIntegral_eq_integral_chiSquaredMeasure {n : ℕ} (hn : 1 ≤ n) (snr : ℝ) :
    exactPEPIntegral n snr =
      ∫ x, gaussianQ (Real.sqrt (snr * x / 2)) ∂TauCeti.Probability.chiSquaredMeasure n := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hint_vol := integrable_gaussianQ_mul_chiSquaredPDFReal hn snr
  rw [exactPEPIntegral_def, TauCeti.Probability.chiSquaredMeasure_eq_withDensity hk]
  rw [integral_withDensity_eq_integral_toReal_smul
    (TauCeti.Probability.measurable_chiSquaredPDF n)
    (ae_of_all _ fun x ↦ by
      rw [TauCeti.Probability.chiSquaredPDF_eq_ofReal]
      exact ENNReal.ofReal_lt_top)]
  have hae_zero : ∀ᵐ x ∂volume, x ∉ Ioi (0 : ℝ) →
      gaussianQ (Real.sqrt (snr * x / 2)) * TauCeti.Probability.chiSquaredPDFReal n x = 0 := by
    have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [h0] with x hx0 hx
    have hlt : x < 0 := lt_of_le_of_ne (not_lt.mp hx) hx0
    simp [TauCeti.Probability.chiSquaredPDFReal_of_neg hlt]
  have hae_eq : (fun x : ℝ ↦
      (TauCeti.Probability.chiSquaredPDF n x).toReal • gaussianQ (Real.sqrt (snr * x / 2))) =
      fun x : ℝ ↦
        gaussianQ (Real.sqrt (snr * x / 2)) * TauCeti.Probability.chiSquaredPDFReal n x := by
    ext x
    rw [TauCeti.Probability.chiSquaredPDF_eq_ofReal,
      ENNReal.toReal_ofReal (TauCeti.Probability.chiSquaredPDFReal_nonneg hk.le x),
      smul_eq_mul, mul_comm]
  rw [hae_eq, ← integral_add_compl measurableSet_Ioi hint_vol,
    integral_eq_zero_of_ae ((ae_restrict_iff' measurableSet_Ioi.compl).mpr hae_zero), add_zero]

theorem exactPEPIntegral_nonneg (n : ℕ) (snr : ℝ) :
    0 ≤ exactPEPIntegral n snr := by
  rw [exactPEPIntegral_def]
  refine setIntegral_nonneg measurableSet_Ioi fun x _ ↦ ?_
  exact mul_nonneg (gaussianQ_nonneg _)
    (TauCeti.Probability.chiSquaredPDFReal_nonneg (Nat.cast_nonneg n) x)

theorem exactPEPIntegral_pos {n : ℕ} (hn : 1 ≤ n) (snr : ℝ) :
    0 < exactPEPIntegral n snr := by
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hint_ioi : IntegrableOn (fun x : ℝ ↦
      gaussianQ (Real.sqrt (snr * x / 2)) * TauCeti.Probability.chiSquaredPDFReal n x) (Ioi 0) :=
    (integrable_gaussianQ_mul_chiSquaredPDFReal hn snr).integrableOn
  rw [exactPEPIntegral_def,
    setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_ae (ae_of_all _ fun x ↦ mul_nonneg (gaussianQ_nonneg _)
        (TauCeti.Probability.chiSquaredPDFReal_nonneg hk.le x)))
      hint_ioi]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun x : ℝ ↦
      gaussianQ (Real.sqrt (snr * x / 2)) * TauCeti.Probability.chiSquaredPDFReal n x) ∩ Ioi 0 := by
    intro x hx
    refine ⟨?_, hx⟩
    rw [Function.mem_support]
    have hpdf_pos : 0 < TauCeti.Probability.chiSquaredPDFReal n x := by
      rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg (le_of_lt hx)]
      have hrp : 0 < x ^ ((n : ℝ) / 2 - 1) := Real.rpow_pos_of_pos hx _
      have hg : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    exact (mul_pos (gaussianQ_pos _) hpdf_pos).ne'
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

theorem exactPEPIntegral_le_one {n : ℕ} (hn : 1 ≤ n) (snr : ℝ) :
    exactPEPIntegral n snr ≤ 1 := by
  rw [exactPEPIntegral_eq_integral_chiSquaredMeasure hn]
  have hk : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure n) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
  calc ∫ x, gaussianQ (Real.sqrt (snr * x / 2)) ∂TauCeti.Probability.chiSquaredMeasure n
      ≤ ∫ _, (1 : ℝ) ∂TauCeti.Probability.chiSquaredMeasure n := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ gaussianQ_nonneg _)
          (integrable_const 1) (ae_of_all _ fun _ ↦ (gaussianQ_lt_one _).le)
    _ = 1 := by simp

end Papers.arxiv_2202_02882

end
