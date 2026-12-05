module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Ibrahim
   Hemadeh, Arman Shojaeifard, Alain A. M. Mourad, Bruno Clerckx, Lajos Hanzo, "Reconfigurable
   Intelligent Surfaces Relying on Non-Diagonal Phase Shift Matrices", arXiv:2203.08184 (v1),
   https://arxiv.org/abs/2203.08184. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Probability.Distributions.GammaProduct
public import PaperLib.Probability.Distributions.Rayleigh
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2203_08184.Defs
public import Papers.arxiv_2203_08184.SISOBeamforming
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Cdf

import PaperLib.Probability.Distributions.GammaProductCDF
import PaperLib.Probability.Distributions.OrderStatistic.QuantileApproximation
import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Renyi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Outage Probability and Average BER Performance Analysis (`arXiv:2203.08184v1`)

This module formalizes Section IV-D ("Outage Probability and BER Performance Analysis") of Qingchao
Li, Mohammed El-Hajjar, Ibrahim Hemadeh, Arman Shojaeifard, Alain A. M. Mourad, Bruno Clerckx, and
Lajos Hanzo, *Reconfigurable Intelligent Surfaces Relying on Non-Diagonal Phase Shift Matrices*
(`arXiv:2203.08184v1`).

## Main declarations

* `Papers.arxiv_2203_08184.snrScaleFactor`,
  `Papers.arxiv_2203_08184.instDiagSNR`,
  `Papers.arxiv_2203_08184.instNonDiagSNR`,
  `Papers.arxiv_2203_08184.instSNRUpperBound`: instantaneous received SNR expressions for
  conventional diagonal RIS, proposed non-diagonal RIS, and the Cauchy-Schwarz upper bound $\Omega$,
  together with the dominance chain $\gamma_{\mathrm{diag}} \le \gamma_{\mathrm{nond}} \le \Omega$.
* `Papers.arxiv_2203_08184.rayleighAmplitudeMeasure`,
  `Papers.arxiv_2203_08184.rayleighAmplitudePairMeasure`,
  `Papers.arxiv_2203_08184.hasLaw_sum_sq_rayleighAmplitudeMeasure`,
  `Papers.arxiv_2203_08184.hasLaw_prod_sum_sq_rayleighAmplitudePairMeasure`,
  `Papers.arxiv_2203_08184.hasLaw_instSNRUpperBound`,
  `Papers.arxiv_2203_08184.cdf_map_instSNRUpperBound`,
  `Papers.arxiv_2203_08184.integral_instSNRUpperBound`: exact Rayleigh-fading Gamma and
  product-Gamma laws for $Y_a, Y_b, Z = Y_a Y_b$, and $\Omega = \rho Z$, matching eqs. (41)--(43)
  (`Receiver_SNR_1`, `Receiver_SNR_2`, `Receiver_SNR_5`), and the exact mean $\mathbb{E}[\Omega] =
  \rho N^2$.
* `Papers.arxiv_2203_08184.outageProbLowerBound`,
  `Papers.arxiv_2203_08184.measureReal_instSNRUpperBound_le`,
  `Papers.arxiv_2203_08184.outageProbLowerBound_le_measureReal_instNonDiagSNR`: closed-form
  outage probability of $\Omega$ (eq. (44), `Receiver_SNR_6`), analytical lower bound on the
  outage probability of the proposed non-diagonal RIS, monotonicity, $[0, 1]$ bounds, and limits
  as $\omega_{\mathrm{th}} \to 0^+$ and $\omega_{\mathrm{th}} \to \infty$.
* `Papers.arxiv_2203_08184.averageBEROfCDF`,
  `Papers.arxiv_2203_08184.averageBERLowerBound`,
  `Papers.arxiv_2203_08184.averageBEROfCDF_instSNRUpperBound`,
  `Papers.arxiv_2203_08184.averageBERLowerBound_le_averageBEROfCDF_instNonDiagSNR`,
  `Papers.arxiv_2203_08184.averageBERLowerBound_bpsk`: CDF-based average BER functional,
  closed-form average BER of $\Omega$ (eq. (45), `Receiver_SNR_7`), analytical lower bound on the
  average BER of the proposed non-diagonal RIS, and BPSK specialization ($p = 1/2$, $q = 1$).
* `Papers.arxiv_2203_08184.outageAndBER_nonVacuity_witness`: unconditional non-degenerate witness
  for $N = 2$, $\rho = 1$, $\omega_{\mathrm{th}} = 1$, $p = 1/2$, $q = 1$.

## Source correspondence

* Section IV-D (`TAMS.tex:816–848`):
  * Instantaneous SNR upper bound (`Receiver_SNR_1`) → `snrScaleFactor`, `instDiagSNR`,
    `instNonDiagSNR`, `instSNRUpperBound`, `instDiagSNR_le_instNonDiagSNR`,
    `instNonDiagSNR_le_instSNRUpperBound`.
  * Product-Gamma PDF and CDF (`Receiver_SNR_2`, `Receiver_SNR_5`) →
    `rayleighAmplitudeMeasure`, `rayleighAmplitudePairMeasure`,
    `hasLaw_prod_sum_sq_rayleighAmplitudePairMeasure`, `gammaProductPDFReal_pair_eq`,
    `hasLaw_instSNRUpperBound`, `cdf_map_instSNRUpperBound`, `integral_instSNRUpperBound`.
  * Outage probability and lower bound (`Receiver_SNR_6`) → `outageProbLowerBound`,
    `measureReal_instSNRUpperBound_le`,
    `outageProbLowerBound_le_measureReal_instNonDiagSNR`, `monotone_outageProbLowerBound`,
    `tendsto_outageProbLowerBound_nhdsWithin_zero`, `tendsto_outageProbLowerBound_atTop`.
  * Average BER, lower bound, and BPSK parameters (`Receiver_SNR_7`) → `averageBEROfCDF`,
    `averageBERLowerBound`, `averageBEROfCDF_instSNRUpperBound`,
    `averageBERLowerBound_le_averageBEROfCDF_instNonDiagSNR`, `averageBEROfCDF_bpsk`,
    `averageBERLowerBound_bpsk`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_08184

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-! ### 1. Instantaneous SNR & Cauchy-Schwarz Upper Bound (`Receiver_SNR_1`) -/

/-- Effective SNR scale factor $\rho = \frac{P_t}{\sigma_n^2}\varrho_t\varrho_r$ combining
transmit power $P_t$, noise variance $\sigma_n^2$, and cascaded path losses $\varrho_t, \varrho_r$.
-/
noncomputable def snrScaleFactor (P_t σ_n ϱ_t ϱ_r : ℝ) : ℝ :=
  (P_t / σ_n ^ 2) * ϱ_t * ϱ_r

theorem snrScaleFactor_def (P_t σ_n ϱ_t ϱ_r : ℝ) :
    snrScaleFactor P_t σ_n ϱ_t ϱ_r = (P_t / σ_n ^ 2) * ϱ_t * ϱ_r := by
  rfl

theorem snrScaleFactor_nonneg {P_t ϱ_t ϱ_r : ℝ} (hPt : 0 ≤ P_t) (hϱt : 0 ≤ ϱ_t)
    (hϱr : 0 ≤ ϱ_r) (σ_n : ℝ) :
    0 ≤ snrScaleFactor P_t σ_n ϱ_t ϱ_r := by
  rw [snrScaleFactor_def]
  exact mul_nonneg (mul_nonneg (div_nonneg hPt (sq_nonneg σ_n)) hϱt) hϱr

theorem snrScaleFactor_pos {P_t σ_n ϱ_t ϱ_r : ℝ} (hPt : 0 < P_t) (hσ : σ_n ≠ 0)
    (hϱt : 0 < ϱ_t) (hϱr : 0 < ϱ_r) :
    0 < snrScaleFactor P_t σ_n ϱ_t ϱ_r := by
  rw [snrScaleFactor_def]
  exact mul_pos (mul_pos (div_pos hPt (sq_pos_iff.mpr hσ)) hϱt) hϱr

/-- Instantaneous received SNR $\gamma_{\mathrm{diag}} = \rho (\sum_{i=1}^N a_i b_i)^2$ of the
conventional diagonal RIS under coherent phase alignment. -/
noncomputable def instDiagSNR {N : ℕ} (ρ : ℝ) (a b : Fin N → ℝ) : ℝ :=
  ρ * (∑ i : Fin N, a i * b i) ^ 2

theorem instDiagSNR_def {N : ℕ} (ρ : ℝ) (a b : Fin N → ℝ) :
    instDiagSNR ρ a b = ρ * (∑ i : Fin N, a i * b i) ^ 2 := by
  rfl

theorem instDiagSNR_nonneg {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (a b : Fin N → ℝ) :
    0 ≤ instDiagSNR ρ a b := by
  rw [instDiagSNR_def]
  exact mul_nonneg hρ (sq_nonneg _)

/-- Instantaneous received SNR
$\gamma_{\mathrm{nond}} = \rho (\sum_{i=1}^N a_{(i)} b_{(i)})^2$ of the proposed non-diagonal
RIS under optimal permutation routing and coherent phase alignment. -/
noncomputable def instNonDiagSNR {N : ℕ} (ρ : ℝ) (a b : Fin N → ℝ) : ℝ :=
  ρ * (∑ i : Fin N, TauCeti.orderStatistic i a * TauCeti.orderStatistic i b) ^ 2

theorem instNonDiagSNR_def {N : ℕ} (ρ : ℝ) (a b : Fin N → ℝ) :
    instNonDiagSNR ρ a b =
      ρ * (∑ i : Fin N, TauCeti.orderStatistic i a * TauCeti.orderStatistic i b) ^ 2 := by
  rfl

theorem instNonDiagSNR_nonneg {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (a b : Fin N → ℝ) :
    0 ≤ instNonDiagSNR ρ a b := by
  rw [instNonDiagSNR_def]
  exact mul_nonneg hρ (sq_nonneg _)

/-- Relating the conventional diagonal RIS coherent SNR to `instDiagSNR` in terms of normalized
fading amplitudes $a_i = |[\mathbf{g}]_i|/\sqrt{\varrho_t}$ and
$b_i = |[\mathbf{h}^{\mathrm{H}}]_i|/\sqrt{\varrho_r}$. -/
theorem snr_diagPhaseMatrix_coherentDiagPhase_eq {N : ℕ} (P_t σ_n : ℝ) {ϱ_t ϱ_r : ℝ}
    (hϱt : 0 < ϱ_t) (hϱr : 0 < ϱ_r) (h_row g_col : Fin N → ℂ) :
    (P_t / σ_n ^ 2) *
        sisoChannelGain h_row (diagPhaseMatrix (coherentDiagPhase h_row g_col)) g_col =
      instDiagSNR (snrScaleFactor P_t σ_n ϱ_t ϱ_r)
        (fun i ↦ ‖g_col i‖ / Real.sqrt ϱ_t) (fun i ↦ ‖h_row i‖ / Real.sqrt ϱ_r) := by
  rw [sisoChannelGain_diagPhaseMatrix_coherentDiagPhase_pathLoss hϱt hϱr,
    instDiagSNR_def, snrScaleFactor_def]
  ring

/-- Relating the proposed non-diagonal RIS optimal SNR to `instNonDiagSNR` in terms of normalized
fading amplitudes $a_i = |[\mathbf{g}]_i|/\sqrt{\varrho_t}$ and
$b_i = |[\mathbf{h}^{\mathrm{H}}]_i|/\sqrt{\varrho_r}$. -/
theorem snr_optimalNonDiagPhaseMatrix_eq {N : ℕ} (P_t σ_n : ℝ) {ϱ_t ϱ_r : ℝ}
    (hϱt : 0 < ϱ_t) (hϱr : 0 < ϱ_r) (h_row g_col : Fin N → ℂ) :
    (P_t / σ_n ^ 2) *
        sisoChannelGain h_row (optimalNonDiagPhaseMatrix h_row g_col) g_col =
      instNonDiagSNR (snrScaleFactor P_t σ_n ϱ_t ϱ_r)
        (fun i ↦ ‖g_col i‖ / Real.sqrt ϱ_t) (fun i ↦ ‖h_row i‖ / Real.sqrt ϱ_r) := by
  rw [sisoChannelGain_optimalNonDiagPhaseMatrix_pathLoss hϱt hϱr,
    instNonDiagSNR_def, snrScaleFactor_def]
  ring

/-- Cauchy-Schwarz upper bound
$\Omega = \rho \left(\sum_{i=1}^N a_i^2\right)\left(\sum_{i=1}^N b_i^2\right)$ on the
instantaneous received SNR (`Receiver_SNR_1`). -/
noncomputable def instSNRUpperBound {N : ℕ} (ρ : ℝ) (a b : Fin N → ℝ) : ℝ :=
  ρ * (∑ i : Fin N, a i ^ 2) * (∑ i : Fin N, b i ^ 2)

theorem instSNRUpperBound_def {N : ℕ} (ρ : ℝ) (a b : Fin N → ℝ) :
    instSNRUpperBound ρ a b = ρ * (∑ i : Fin N, a i ^ 2) * (∑ i : Fin N, b i ^ 2) := by
  rfl

theorem instSNRUpperBound_nonneg {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (a b : Fin N → ℝ) :
    0 ≤ instSNRUpperBound ρ a b := by
  rw [instSNRUpperBound_def]
  exact mul_nonneg (mul_nonneg hρ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- By the rearrangement inequality, the optimal non-diagonal RIS instantaneous SNR dominates the
conventional diagonal RIS instantaneous SNR for nonnegative fading amplitudes. -/
theorem instDiagSNR_le_instNonDiagSNR {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : Fin N → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    instDiagSNR ρ a b ≤ instNonDiagSNR ρ a b := by
  rw [instDiagSNR_def, instNonDiagSNR_def]
  refine mul_le_mul_of_nonneg_left ?_ hρ
  have h0 : 0 ≤ ∑ i : Fin N, a i * b i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (hb i)
  exact pow_le_pow_left₀ h0 (ProbabilityTheory.sum_mul_le_sum_orderStatistic_mul N a b) 2

/-- Pointwise Cauchy-Schwarz dominance: for `0 ≤ ρ`, the instantaneous SNR of the proposed
non-diagonal RIS is bounded above by $\Omega = \rho (\sum_i a_i^2)(\sum_i b_i^2)$. -/
theorem instNonDiagSNR_le_instSNRUpperBound {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (a b : Fin N → ℝ) :
    instNonDiagSNR ρ a b ≤ instSNRUpperBound ρ a b := by
  rw [instNonDiagSNR_def, instSNRUpperBound_def, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hρ
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun i ↦ TauCeti.orderStatistic i a) (fun i ↦ TauCeti.orderStatistic i b)
  rwa [ProbabilityTheory.sum_comp_orderStatistic N (fun x ↦ x ^ 2) a,
    ProbabilityTheory.sum_comp_orderStatistic N (fun x ↦ x ^ 2) b] at hcs

/-- Combined instantaneous SNR ordering $\gamma_{\mathrm{diag}} \le \gamma_{\mathrm{nond}} \le
\Omega$ for nonnegative amplitudes and `0 ≤ ρ`. -/
theorem instDiagSNR_le_instSNRUpperBound {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : Fin N → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    instDiagSNR ρ a b ≤ instSNRUpperBound ρ a b :=
  (instDiagSNR_le_instNonDiagSNR hρ ha hb).trans (instNonDiagSNR_le_instSNRUpperBound hρ a b)

/-! ### 2. Exact Rayleigh-Fading Distributions of $Y_a, Y_b, Z, \Omega$ (`Receiver_SNR_2`,
  `Receiver_SNR_5`) -/

/-- Product measure of $N$ i.i.d. Rayleigh-distributed normalized link amplitudes with scale
parameter $\sigma = \sqrt{2} / 2$ (so $\mathbb{E}[a_i^2] = 2\sigma^2 = 1$). -/
noncomputable def rayleighAmplitudeMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ↦ ProbabilityTheory.rayleighMeasure (Real.sqrt 2 / 2)

theorem rayleighAmplitudeMeasure_def (N : ℕ) :
    rayleighAmplitudeMeasure N =
      Measure.pi fun _ : Fin N ↦ ProbabilityTheory.rayleighMeasure (Real.sqrt 2 / 2) := by
  rfl

/-- Joint product law of two independent $N$-element Rayleigh fading amplitude vectors
$(\mathbf{a}, \mathbf{b})$. -/
noncomputable def rayleighAmplitudePairMeasure (N : ℕ) :
    Measure ((Fin N → ℝ) × (Fin N → ℝ)) :=
  (rayleighAmplitudeMeasure N).prod (rayleighAmplitudeMeasure N)

theorem rayleighAmplitudePairMeasure_def (N : ℕ) :
    rayleighAmplitudePairMeasure N =
      (rayleighAmplitudeMeasure N).prod (rayleighAmplitudeMeasure N) := by
  rfl

private lemma rayleigh_scale_pos : (0 : ℝ) < Real.sqrt 2 / 2 := by
  positivity

private lemma two_mul_rayleigh_scale_sq : 2 * (Real.sqrt 2 / 2) ^ 2 = 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    2 * (Real.sqrt 2 / 2) ^ 2 = 2 * (Real.sqrt 2 ^ 2 / 4) := by ring
    _ = 2 * (2 / 4) := by rw [hsq]
    _ = 1 := by norm_num

private instance instIsProbabilityMeasureRayleighHalfSqrtTwo :
    IsProbabilityMeasure (ProbabilityTheory.rayleighMeasure (Real.sqrt 2 / 2)) :=
  ProbabilityTheory.isProbabilityMeasure_rayleighMeasure rayleigh_scale_pos

instance instIsProbabilityMeasureRayleighAmplitudeMeasure (N : ℕ) :
    IsProbabilityMeasure (rayleighAmplitudeMeasure N) := by
  rw [rayleighAmplitudeMeasure_def]
  infer_instance

instance instIsProbabilityMeasureRayleighAmplitudePairMeasure (N : ℕ) :
    IsProbabilityMeasure (rayleighAmplitudePairMeasure N) := by
  rw [rayleighAmplitudePairMeasure_def]
  infer_instance

/-- The square of a Rayleigh$(\sqrt{2}/2)$ random variable follows the unit-rate exponential
distribution $\mathrm{Exp}(1) = \mathrm{Gamma}(1, 1)$. -/
theorem rayleighMeasure_half_sqrt_two_map_sq :
    (ProbabilityTheory.rayleighMeasure (Real.sqrt 2 / 2)).map (fun x : ℝ ↦ x ^ 2) =
      expMeasure 1 := by
  rw [ProbabilityTheory.rayleighMeasure_map_sq rayleigh_scale_pos, two_mul_rayleigh_scale_sq,
    inv_one]

/-- Each squared fading amplitude $a_i^2$ has law $\mathrm{Exp}(1) = \mathrm{Gamma}(1, 1)$ under
`rayleighAmplitudeMeasure N`. -/
theorem hasLaw_sq_eval_rayleighAmplitudeMeasure (N : ℕ) (i : Fin N) :
    HasLaw (fun a : Fin N → ℝ ↦ a i ^ 2) (expMeasure 1) (rayleighAmplitudeMeasure N) where
  aemeasurable := ((measurable_pi_apply i).pow_const 2).aemeasurable
  map_eq := by
    have heval :
        (rayleighAmplitudeMeasure N).map (fun a : Fin N → ℝ ↦ a i) =
          ProbabilityTheory.rayleighMeasure (Real.sqrt 2 / 2) := by
      rw [rayleighAmplitudeMeasure_def]
      exact (measurePreserving_eval
        (fun _ : Fin N ↦ ProbabilityTheory.rayleighMeasure (Real.sqrt 2 / 2)) i).map_eq
    have hsq : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
    have hcomp :
        (fun a : Fin N → ℝ ↦ a i ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ (fun a : Fin N → ℝ ↦ a i) := by
      rfl
    rw [hcomp, ← Measure.map_map hsq (measurable_pi_apply i), heval,
      rayleighMeasure_half_sqrt_two_map_sq]

private lemma measurable_sum_sq (N : ℕ) :
    Measurable (fun a : Fin N → ℝ ↦ ∑ i : Fin N, a i ^ 2) :=
  Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2

private lemma measurable_instSNRUpperBound {N : ℕ} (ρ : ℝ) :
    Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ instSNRUpperBound ρ p.1 p.2) := by
  simp only [instSNRUpperBound_def]
  exact (measurable_const.mul ((measurable_sum_sq N).comp measurable_fst)).mul
    ((measurable_sum_sq N).comp measurable_snd)

private lemma measurable_instNonDiagSNR {N : ℕ} (ρ : ℝ) :
    Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ instNonDiagSNR ρ p.1 p.2) := by
  simp only [instNonDiagSNR_def]
  refine measurable_const.mul ((Finset.measurable_sum Finset.univ fun i _ ↦ ?_).pow_const 2)
  exact ((TauCeti.measurable_orderStatistic i).comp measurable_fst).mul
    ((TauCeti.measurable_orderStatistic i).comp measurable_snd)

/-- Exact law of $Y_a = \sum_{i=1}^N a_i^2$: for $N \ge 1$, $Y_a \sim \mathrm{Gamma}(N, 1)$. -/
theorem hasLaw_sum_sq_rayleighAmplitudeMeasure {N : ℕ} (hN : 1 ≤ N) :
    HasLaw (fun a : Fin N → ℝ ↦ ∑ i : Fin N, a i ^ 2) (gammaMeasure (N : ℝ) 1)
      (rayleighAmplitudeMeasure N) where
  aemeasurable := (measurable_sum_sq N).aemeasurable
  map_eq := by
    have hsq : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
    have hpi :
        (rayleighAmplitudeMeasure N).map (fun a : Fin N → ℝ ↦ fun i : Fin N ↦ a i ^ 2) =
          Measure.pi fun _ : Fin N ↦ expMeasure 1 := by
      rw [rayleighAmplitudeMeasure_def,
        Measure.pi_map_pi (f := fun (_ : Fin N) (x : ℝ) ↦ x ^ 2) fun _ ↦ hsq.aemeasurable]
      simp only [rayleighMeasure_half_sqrt_two_map_sq]
    have hsum_meas : Measurable (fun z : Fin N → ℝ ↦ ∑ i : Fin N, z i) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
    have hsq_meas : Measurable (fun a : Fin N → ℝ ↦ fun i : Fin N ↦ a i ^ 2) :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply i).pow_const 2
    change (rayleighAmplitudeMeasure N).map
      ((fun z : Fin N → ℝ ↦ ∑ i : Fin N, z i) ∘ (fun a : Fin N → ℝ ↦ fun i : Fin N ↦ a i ^ 2)) = _
    rw [← Measure.map_map hsum_meas hsq_meas, hpi]
    exact ProbabilityTheory.map_sum_pi_expMeasure_eq_gammaMeasure hN zero_lt_one

/-- Exact product-Gamma law of $Z = Y_a Y_b = \left(\sum_{i=1}^N a_i^2\right)\left(\sum_{i=1}^N
b_i^2\right)$ under `rayleighAmplitudePairMeasure N` (`Receiver_SNR_2`). -/
theorem hasLaw_prod_sum_sq_rayleighAmplitudePairMeasure {N : ℕ} (hN : 1 ≤ N) :
    HasLaw (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        (∑ i : Fin N, p.1 i ^ 2) * (∑ i : Fin N, p.2 i ^ 2))
      (gammaProductMeasure (N : ℝ) (N : ℝ)) (rayleighAmplitudePairMeasure N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_meas : Measurable (fun a : Fin N → ℝ ↦ ∑ i : Fin N, a i ^ 2) :=
    measurable_sum_sq N
  refine ⟨((hsum_meas.comp measurable_fst).mul (hsum_meas.comp measurable_snd)).aemeasurable, ?_⟩
  have hcomp :
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
          (∑ i : Fin N, p.1 i ^ 2) * (∑ i : Fin N, p.2 i ^ 2)) =
        (fun z : ℝ × ℝ ↦ z.1 * z.2) ∘
          Prod.map (fun a : Fin N → ℝ ↦ ∑ i : Fin N, a i ^ 2)
            (fun b : Fin N → ℝ ↦ ∑ i : Fin N, b i ^ 2) := by
    rfl
  rw [rayleighAmplitudePairMeasure_def, hcomp,
    ← Measure.map_map measurable_mul (hsum_meas.prodMap hsum_meas),
    ← Measure.map_prod_map _ _ hsum_meas hsum_meas,
    (hasLaw_sum_sq_rayleighAmplitudeMeasure hN).map_eq,
    ProbabilityTheory.gammaProductMeasure_def, ite_eq_left ⟨hNpos, hNpos⟩]

/-- Closed-form PDF of $Z = Y_a Y_b$ at $z > 0$ (`Receiver_SNR_2`):
$f_Z(z) = \frac{2}{\Gamma^2(N)} z^{N-1} K_0(2\sqrt{z})$. -/
theorem gammaProductPDFReal_pair_eq {N : ℕ} (hN : 1 ≤ N) {z : ℝ} (hz : 0 < z) :
    gammaProductPDFReal (N : ℝ) (N : ℝ) z =
      2 / Real.Gamma (N : ℝ) ^ 2 * z ^ ((N : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt z) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [ProbabilityTheory.gammaProductPDFReal_of_pos hNpos hNpos hz,
    show ((N : ℝ) + (N : ℝ)) / 2 = (N : ℝ) by ring, sub_self, ← sq]
  ring

/-- Exact scaled product-Gamma law of the instantaneous SNR upper bound $\Omega = \rho Z$ for
$N \ge 1$ and $\rho \in \mathbb{R}$. -/
theorem hasLaw_instSNRUpperBound {N : ℕ} (hN : 1 ≤ N) (ρ : ℝ) :
    HasLaw (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ instSNRUpperBound ρ p.1 p.2)
      ((gammaProductMeasure (N : ℝ) (N : ℝ)).map (ρ * ·)) (rayleighAmplitudePairMeasure N) := by
  have hZ := hasLaw_prod_sum_sq_rayleighAmplitudePairMeasure hN
  refine ⟨(measurable_instSNRUpperBound ρ).aemeasurable, ?_⟩
  have hprod_meas :
      Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        (∑ i : Fin N, p.1 i ^ 2) * (∑ i : Fin N, p.2 i ^ 2)) :=
    ((measurable_sum_sq N).comp measurable_fst).mul ((measurable_sum_sq N).comp measurable_snd)
  have hcomp :
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ instSNRUpperBound ρ p.1 p.2) =
        (ρ * ·) ∘ (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
          (∑ i : Fin N, p.1 i ^ 2) * (∑ i : Fin N, p.2 i ^ 2)) := by
    ext p
    simp [instSNRUpperBound_def, mul_assoc]
  rw [hcomp, ← Measure.map_map (measurable_const_mul ρ) hprod_meas, hZ.map_eq]

private lemma cdf_map_const_mul {μ : Measure ℝ} [IsProbabilityMeasure μ] {ρ : ℝ} (hρ : 0 < ρ)
    (ω : ℝ) :
    cdf (μ.map (ρ * ·)) ω = cdf μ (ω / ρ) := by
  have : IsProbabilityMeasure (μ.map (ρ * ·)) :=
    ⟨by rw [Measure.map_apply (measurable_const_mul ρ) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
  have hpre : (ρ * ·) ⁻¹' Set.Iic ω = Set.Iic (ω / ρ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, le_div_iff₀' hρ]
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_const_mul ρ) measurableSet_Iic, hpre]

/-- Exact mean of the SNR upper bound $\Omega$ in Rayleigh fading:
$\mathbb{E}[\Omega] = \rho N^2$. -/
theorem integral_instSNRUpperBound {N : ℕ} (hN : 1 ≤ N) (ρ : ℝ) :
    ∫ p : (Fin N → ℝ) × (Fin N → ℝ), instSNRUpperBound ρ p.1 p.2
      ∂rayleighAmplitudePairMeasure N = ρ * (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hZ := hasLaw_prod_sum_sq_rayleighAmplitudePairMeasure hN
  have hq : -min (N : ℝ) (N : ℝ) < (1 : ℝ) := by
    rw [min_self]
    linarith
  have hint_id : Integrable (fun z : ℝ ↦ z) (gammaProductMeasure (N : ℝ) (N : ℝ)) := by
    have h1 := (ProbabilityTheory.integrable_rpow_gammaProductMeasure_iff hNpos hNpos 1).mpr hq
    simpa [Real.rpow_one] using h1
  have hmul :
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ instSNRUpperBound ρ p.1 p.2) =
        fun p ↦ ρ * ((∑ i : Fin N, p.1 i ^ 2) * (∑ i : Fin N, p.2 i ^ 2)) := by
    ext p
    simp [instSNRUpperBound_def, mul_assoc]
  have hae :
      AEStronglyMeasurable (fun z : ℝ ↦ z)
        ((rayleighAmplitudePairMeasure N).map
          (fun p ↦ (∑ i : Fin N, p.1 i ^ 2) * (∑ i : Fin N, p.2 i ^ 2))) := by
    rw [hZ.map_eq]
    exact hint_id.aestronglyMeasurable
  rw [hmul, integral_const_mul, ← integral_map hZ.aemeasurable hae, hZ.map_eq]
  have hrpow := ProbabilityTheory.integral_rpow_gammaProductMeasure hNpos hNpos hq
  simp only [Real.rpow_one] at hrpow
  rw [hrpow, Real.Gamma_add_one hNpos.ne']
  have hGne : Real.Gamma (N : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hNpos).ne'
  field_simp [hGne]

/-! ### 3. Outage Probability & Analytical Lower Bound (`Receiver_SNR_6`) -/

/-- Analytical lower bound on the outage probability of the proposed non-diagonal RIS at SNR
threshold $\omega_{\mathrm{th}}$ (`Receiver_SNR_6`), given by the CDF
$F_\Omega(\omega_{\mathrm{th}})$ of the instantaneous SNR upper bound $\Omega$. -/
noncomputable def outageProbLowerBound (N : ℕ) (ρ ω_th : ℝ) : ℝ :=
  if ω_th ≤ 0 then 0
  else ∫ t in Set.Ioc 0 (ω_th / ρ),
    2 / Real.Gamma (N : ℝ) ^ 2 * t ^ ((N : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt t)

theorem outageProbLowerBound_def (N : ℕ) (ρ ω_th : ℝ) :
    outageProbLowerBound N ρ ω_th =
      if ω_th ≤ 0 then 0
      else ∫ t in Set.Ioc 0 (ω_th / ρ),
        2 / Real.Gamma (N : ℝ) ^ 2 * t ^ ((N : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt t) := by
  rfl

@[simp]
theorem outageProbLowerBound_of_nonpos (N : ℕ) (ρ : ℝ) {ω_th : ℝ} (hω : ω_th ≤ 0) :
    outageProbLowerBound N ρ ω_th = 0 := by
  rw [outageProbLowerBound_def, ite_eq_left_iff.mpr fun h ↦ absurd hω h]

theorem outageProbLowerBound_of_pos (N : ℕ) (ρ : ℝ) {ω_th : ℝ} (hω : 0 < ω_th) :
    outageProbLowerBound N ρ ω_th =
      ∫ t in Set.Ioc 0 (ω_th / ρ),
        2 / Real.Gamma (N : ℝ) ^ 2 * t ^ ((N : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt t) := by
  rw [outageProbLowerBound_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hω)]

/-- Closed-form CDF of $\Omega$ (`Receiver_SNR_5`): for $N \ge 1$ and $\rho > 0$,
$F_\Omega(\omega) = \mathrm{outageProbLowerBound}(N, \rho, \omega)$ for all $\omega \in \mathbb{R}$.
-/
theorem cdf_map_instSNRUpperBound {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) (ω : ℝ) :
    cdf ((rayleighAmplitudePairMeasure N).map (fun p ↦ instSNRUpperBound ρ p.1 p.2)) ω =
      outageProbLowerBound N ρ ω := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have : IsProbabilityMeasure (gammaProductMeasure (N : ℝ) (N : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_gammaProductMeasure hNpos hNpos
  rw [(hasLaw_instSNRUpperBound hN ρ).map_eq, cdf_map_const_mul hρ ω,
    ProbabilityTheory.cdf_gammaProductMeasure_eq_integral hNpos hNpos (ω / ρ),
    outageProbLowerBound_def]
  rcases le_or_gt ω 0 with hω | hω
  · have hdiv : ω / ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hω hρ.le
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hdiv h, ite_eq_left_iff.mpr fun h ↦ absurd hω h]
  · have hdiv : 0 < ω / ρ := div_pos hω hρ
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hdiv),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hω)]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    exact gammaProductPDFReal_pair_eq hN ht.1

/-- Exact outage probability $\mathbb{P}(\Omega \le \omega_{\mathrm{th}})$ of the SNR upper bound
$\Omega$ (`Receiver_SNR_6`). -/
theorem measureReal_instSNRUpperBound_le {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) (ω_th : ℝ) :
    (rayleighAmplitudePairMeasure N).real {p | instSNRUpperBound ρ p.1 p.2 ≤ ω_th} =
      outageProbLowerBound N ρ ω_th := by
  have hmeas : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ instSNRUpperBound ρ p.1 p.2) :=
    measurable_instSNRUpperBound ρ
  have hpre :
      {p : (Fin N → ℝ) × (Fin N → ℝ) | instSNRUpperBound ρ p.1 p.2 ≤ ω_th} =
        (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ instSNRUpperBound ρ p.1 p.2) ⁻¹' Set.Iic ω_th := by
    rfl
  rw [← cdf_map_instSNRUpperBound hN hρ ω_th, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply hmeas measurableSet_Iic, hpre]

/-- **Outage probability lower bound**: for $N \ge 1$, $\rho > 0$, and any threshold
$\omega_{\mathrm{th}} \in \mathbb{R}$, the analytical expression `outageProbLowerBound N ρ ω_th`
is a lower bound on the exact outage probability $\mathbb{P}(\gamma_{\mathrm{nond}} \le
\omega_{\mathrm{th}})$ of the proposed non-diagonal RIS. -/
theorem outageProbLowerBound_le_measureReal_instNonDiagSNR {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ}
    (hρ : 0 < ρ) (ω_th : ℝ) :
    outageProbLowerBound N ρ ω_th ≤
      (rayleighAmplitudePairMeasure N).real {p | instNonDiagSNR ρ p.1 p.2 ≤ ω_th} := by
  rw [← measureReal_instSNRUpperBound_le hN hρ ω_th]
  refine measureReal_mono fun p hp ↦ ?_
  exact (instNonDiagSNR_le_instSNRUpperBound hρ.le p.1 p.2).trans hp

/-- Monotonicity of `outageProbLowerBound` with respect to the SNR threshold $\omega_{\mathrm{th}}$.
-/
theorem monotone_outageProbLowerBound {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) :
    Monotone (outageProbLowerBound N ρ) := by
  have hfun :
      outageProbLowerBound N ρ =
        cdf ((rayleighAmplitudePairMeasure N).map (fun p ↦ instSNRUpperBound ρ p.1 p.2)) := by
    ext ω
    exact (cdf_map_instSNRUpperBound hN hρ ω).symm
  rw [hfun]
  exact ProbabilityTheory.monotone_cdf _

theorem outageProbLowerBound_nonneg {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) (ω_th : ℝ) :
    0 ≤ outageProbLowerBound N ρ ω_th := by
  rw [← cdf_map_instSNRUpperBound hN hρ ω_th]
  exact ProbabilityTheory.cdf_nonneg _ _

theorem outageProbLowerBound_le_one {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) (ω_th : ℝ) :
    outageProbLowerBound N ρ ω_th ≤ 1 := by
  rw [← cdf_map_instSNRUpperBound hN hρ ω_th]
  exact ProbabilityTheory.cdf_le_one _ _

/-- Right-hand limit $\lim_{\omega_{\mathrm{th}} \to 0^+} P_{\mathrm{out}}^{\mathrm{LB}}
(\omega_{\mathrm{th}}) = 0$. -/
theorem tendsto_outageProbLowerBound_nhdsWithin_zero {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (outageProbLowerBound N ρ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hint := ProbabilityTheory.integrable_gammaProductPDFReal hNpos hNpos
  have hcont_prim :
      Continuous fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, gammaProductPDFReal (N : ℝ) (N : ℝ) t :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hint.intervalIntegrable) 0
  have hcont :
      Continuous fun ω : ℝ ↦ ∫ t in (0 : ℝ)..(ω / ρ), gammaProductPDFReal (N : ℝ) (N : ℝ) t :=
    hcont_prim.comp (continuous_id.div_const ρ)
  have htend :
      Tendsto (fun ω : ℝ ↦ ∫ t in (0 : ℝ)..(ω / ρ), gammaProductPDFReal (N : ℝ) (N : ℝ) t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [zero_div, intervalIntegral.integral_same] using h0
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  have hωpos : 0 < ω := hω
  rw [intervalIntegral.integral_of_le (div_nonneg hωpos.le hρ.le),
    outageProbLowerBound_of_pos N ρ hωpos]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  exact gammaProductPDFReal_pair_eq hN ht.1

/-- High-threshold limit $\lim_{\omega_{\mathrm{th}} \to \infty} P_{\mathrm{out}}^{\mathrm{LB}}
(\omega_{\mathrm{th}}) = 1$. -/
theorem tendsto_outageProbLowerBound_atTop {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (outageProbLowerBound N ρ) atTop (nhds 1) := by
  have hfun :
      outageProbLowerBound N ρ =
        cdf ((rayleighAmplitudePairMeasure N).map (fun p ↦ instSNRUpperBound ρ p.1 p.2)) := by
    ext ω
    exact (cdf_map_instSNRUpperBound hN hρ ω).symm
  rw [hfun]
  exact ProbabilityTheory.tendsto_cdf_atTop _

/-! ### 4. Average BER Formula, BPSK Specialization & Lower Bound (`Receiver_SNR_7`) -/

/-- CDF-based average bit error rate (BER) functional
$P_e = \frac{q^p}{2\Gamma(p)} \int_0^\infty e^{-q\omega}\omega^{p-1} F(\omega)\,\mathrm{d}\omega$
(`Receiver_SNR_7`), where $(p, q)$ are modulation-dependent parameters. -/
noncomputable def averageBEROfCDF (p q : ℝ) (F : ℝ → ℝ) : ℝ :=
  q ^ p / (2 * Real.Gamma p) *
    ∫ ω in Set.Ioi (0 : ℝ), Real.exp (-q * ω) * ω ^ (p - 1) * F ω

theorem averageBEROfCDF_def (p q : ℝ) (F : ℝ → ℝ) :
    averageBEROfCDF p q F =
      q ^ p / (2 * Real.Gamma p) *
        ∫ ω in Set.Ioi (0 : ℝ), Real.exp (-q * ω) * ω ^ (p - 1) * F ω := by
  rfl

/-- Closed-form analytical lower bound on the average BER of the proposed non-diagonal RIS
(`Receiver_SNR_7`):
$P_e^{\mathrm{LB}} = \frac{q^p}{\Gamma(p)\Gamma^2(N)} \int_0^\infty e^{-q\omega}\omega^{p-1}
\left(\int_0^{\omega/\rho} t^{N-1} K_0(2\sqrt{t})\,\mathrm{d}t\right)\mathrm{d}\omega$. -/
noncomputable def averageBERLowerBound (N : ℕ) (ρ p q : ℝ) : ℝ :=
  q ^ p / (Real.Gamma p * Real.Gamma (N : ℝ) ^ 2) *
    ∫ ω in Set.Ioi (0 : ℝ), Real.exp (-q * ω) * ω ^ (p - 1) *
      ∫ t in Set.Ioc 0 (ω / ρ), t ^ ((N : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt t)

theorem averageBERLowerBound_def (N : ℕ) (ρ p q : ℝ) :
    averageBERLowerBound N ρ p q =
      q ^ p / (Real.Gamma p * Real.Gamma (N : ℝ) ^ 2) *
        ∫ ω in Set.Ioi (0 : ℝ), Real.exp (-q * ω) * ω ^ (p - 1) *
          ∫ t in Set.Ioc 0 (ω / ρ), t ^ ((N : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt t) := by
  rfl

private lemma integrableOn_exp_rpow_Ioi {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun ω : ℝ ↦ Real.exp (-q * ω) * ω ^ (p - 1)) (Set.Ioi 0) := by
  have h := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hp hq
  refine h.congr_fun (fun ω _ ↦ ?_) measurableSet_Ioi
  ring

/-- Integrability on $(0, \infty)$ of the BER integrand
$\omega \mapsto e^{-q\omega}\omega^{p-1} F(\omega)$ for any measurable function $F$ satisfying
$0 \le F(\omega) \le 1$ on $(0, \infty)$ whenever $p > 0$ and $q > 0$. -/
theorem integrableOn_averageBER_integrand {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {F : ℝ → ℝ}
    (hF_meas : Measurable F) (hF_bounds : ∀ ω ∈ Set.Ioi (0 : ℝ), 0 ≤ F ω ∧ F ω ≤ 1) :
    IntegrableOn (fun ω : ℝ ↦ Real.exp (-q * ω) * ω ^ (p - 1) * F ω) (Set.Ioi 0) := by
  refine (integrableOn_exp_rpow_Ioi hp hq).mono' ?_ ?_
  · exact (((measurable_const.mul measurable_id).exp.mul
      (measurable_id.pow_const (p - 1))).mul hF_meas).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
    obtain ⟨h0, h1⟩ := hF_bounds ω hω
    have hweight : 0 ≤ Real.exp (-q * ω) * ω ^ (p - 1) :=
      mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hω.le _)
    rw [Real.norm_of_nonneg (mul_nonneg hweight h0)]
    exact mul_le_of_le_one_right hweight h1

/-- Bounds $0 \le \mathrm{averageBEROfCDF}(p, q, F) \le 1 / 2$ for any measurable $F$ bounded
between $0$ and $1$ on $(0, \infty)$ when $p > 0$ and $q > 0$. -/
theorem averageBEROfCDF_nonneg_and_le_half {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {F : ℝ → ℝ}
    (hF_meas : Measurable F) (hF_bounds : ∀ ω ∈ Set.Ioi (0 : ℝ), 0 ≤ F ω ∧ F ω ≤ 1) :
    0 ≤ averageBEROfCDF p q F ∧ averageBEROfCDF p q F ≤ 1 / 2 := by
  have hGp : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  have hqp : 0 < q ^ p := Real.rpow_pos_of_pos hq p
  have hpref : 0 ≤ q ^ p / (2 * Real.Gamma p) := by positivity
  have hint_F := integrableOn_averageBER_integrand hp hq hF_meas hF_bounds
  have hint_w := integrableOn_exp_rpow_Ioi hp hq
  refine ⟨?_, ?_⟩
  · rw [averageBEROfCDF_def]
    refine mul_nonneg hpref (setIntegral_nonneg measurableSet_Ioi fun ω hω ↦ ?_)
    exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hω.le _))
      (hF_bounds ω hω).1
  · rw [averageBEROfCDF_def]
    have hmono :
        ∫ ω in Set.Ioi (0 : ℝ), Real.exp (-q * ω) * ω ^ (p - 1) * F ω ≤
          ∫ ω in Set.Ioi (0 : ℝ), Real.exp (-q * ω) * ω ^ (p - 1) := by
      refine setIntegral_mono_on hint_F hint_w measurableSet_Ioi fun ω hω ↦ ?_
      have hweight : 0 ≤ Real.exp (-q * ω) * ω ^ (p - 1) :=
        mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hω.le _)
      exact mul_le_of_le_one_right hweight (hF_bounds ω hω).2
    have heval :
        ∫ ω in Set.Ioi (0 : ℝ), Real.exp (-q * ω) * ω ^ (p - 1) =
          (1 / q) ^ p * Real.Gamma p := by
      have hcongr :
          ∫ ω in Set.Ioi (0 : ℝ), Real.exp (-q * ω) * ω ^ (p - 1) =
            ∫ ω in Set.Ioi (0 : ℝ), ω ^ (p - 1) * Real.exp (-(q * ω)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ ?_
        ring
      rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi hp hq]
    calc
      q ^ p / (2 * Real.Gamma p) *
          ∫ ω in Set.Ioi (0 : ℝ), Real.exp (-q * ω) * ω ^ (p - 1) * F ω ≤
        q ^ p / (2 * Real.Gamma p) * ((1 / q) ^ p * Real.Gamma p) := by
        exact mul_le_mul_of_nonneg_left (hmono.trans_eq heval) hpref
      _ = 1 / 2 := by
        rw [one_div, Real.inv_rpow hq.le]
        field_simp [hqp.ne', hGp.ne']

/-- Exact closed-form average BER of the SNR upper bound $\Omega$ (`Receiver_SNR_7`): for
$N \ge 1$ and $\rho, p, q > 0$,
`averageBEROfCDF p q (cdf (map Ω)) = averageBERLowerBound N ρ p q`. -/
theorem averageBEROfCDF_instSNRUpperBound {N : ℕ} (hN : 1 ≤ N) {ρ p q : ℝ} (hρ : 0 < ρ) :
    averageBEROfCDF p q
        (cdf ((rayleighAmplitudePairMeasure N).map (fun x ↦ instSNRUpperBound ρ x.1 x.2))) =
      averageBERLowerBound N ρ p q := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hGN : Real.Gamma (N : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hNpos).ne'
  rw [averageBEROfCDF_def, averageBERLowerBound_def]
  have hcongr :
      ∫ ω in Set.Ioi (0 : ℝ), Real.exp (-q * ω) * ω ^ (p - 1) *
          cdf ((rayleighAmplitudePairMeasure N).map (fun x ↦ instSNRUpperBound ρ x.1 x.2)) ω =
        ∫ ω in Set.Ioi (0 : ℝ), (2 / Real.Gamma (N : ℝ) ^ 2) *
          (Real.exp (-q * ω) * ω ^ (p - 1) *
            ∫ t in Set.Ioc 0 (ω / ρ), t ^ ((N : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun ω hω ↦ ?_
    rw [cdf_map_instSNRUpperBound hN hρ ω, outageProbLowerBound_of_pos N ρ hω]
    have hpull :
        ∫ t in Set.Ioc 0 (ω / ρ),
            2 / Real.Gamma (N : ℝ) ^ 2 * t ^ ((N : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt t) =
          (2 / Real.Gamma (N : ℝ) ^ 2) *
            ∫ t in Set.Ioc 0 (ω / ρ), t ^ ((N : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt t) := by
      have hmul_assoc :
          (fun t : ℝ ↦
              2 / Real.Gamma (N : ℝ) ^ 2 * t ^ ((N : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt t)) =
            fun t : ℝ ↦ (2 / Real.Gamma (N : ℝ) ^ 2) *
              (t ^ ((N : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt t)) := by
        ext t
        ring
      rw [hmul_assoc, integral_const_mul]
    rw [hpull]
    ring
  rw [hcongr, integral_const_mul, ← mul_assoc]
  congr 1
  field_simp [hGN]

/-- Bounds $0 \le \mathrm{averageBERLowerBound}(N, \rho, p, q) \le 1 / 2$ for $N \ge 1$ and
$\rho, p, q > 0$. -/
theorem averageBERLowerBound_nonneg_and_le_half {N : ℕ} (hN : 1 ≤ N) {ρ p q : ℝ} (hρ : 0 < ρ)
    (hp : 0 < p) (hq : 0 < q) :
    0 ≤ averageBERLowerBound N ρ p q ∧ averageBERLowerBound N ρ p q ≤ 1 / 2 := by
  rw [← averageBEROfCDF_instSNRUpperBound hN hρ]
  exact averageBEROfCDF_nonneg_and_le_half hp hq
    (ProbabilityTheory.monotone_cdf _).measurable
    (fun ω _ ↦ ⟨ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩)

/-- **Average BER lower bound**: for $N \ge 1$ and $\rho, p, q > 0$, the analytical formula
`averageBERLowerBound N ρ p q` is a lower bound on the average BER of the proposed non-diagonal
RIS. -/
theorem averageBERLowerBound_le_averageBEROfCDF_instNonDiagSNR {N : ℕ} (hN : 1 ≤ N) {ρ p q : ℝ}
    (hρ : 0 < ρ) (hp : 0 < p) (hq : 0 < q) :
    averageBERLowerBound N ρ p q ≤
      averageBEROfCDF p q
        (cdf ((rayleighAmplitudePairMeasure N).map (fun x ↦ instNonDiagSNR ρ x.1 x.2))) := by
  rw [← averageBEROfCDF_instSNRUpperBound hN hρ, averageBEROfCDF_def, averageBEROfCDF_def]
  have hGp : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  have hqp : 0 < q ^ p := Real.rpow_pos_of_pos hq p
  have hpref : 0 ≤ q ^ p / (2 * Real.Gamma p) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hpref
  set μ₁ : Measure ℝ :=
    (rayleighAmplitudePairMeasure N).map (fun x ↦ instSNRUpperBound ρ x.1 x.2)
  set μ₂ : Measure ℝ :=
    (rayleighAmplitudePairMeasure N).map (fun x ↦ instNonDiagSNR ρ x.1 x.2)
  have hint_upper :
      IntegrableOn (fun ω : ℝ ↦ Real.exp (-q * ω) * ω ^ (p - 1) * cdf μ₁ ω) (Set.Ioi 0) :=
    integrableOn_averageBER_integrand hp hq
      (ProbabilityTheory.monotone_cdf μ₁).measurable
      (fun ω _ ↦ ⟨ProbabilityTheory.cdf_nonneg μ₁ ω, ProbabilityTheory.cdf_le_one μ₁ ω⟩)
  have hint_nond :
      IntegrableOn (fun ω : ℝ ↦ Real.exp (-q * ω) * ω ^ (p - 1) * cdf μ₂ ω) (Set.Ioi 0) :=
    integrableOn_averageBER_integrand hp hq
      (ProbabilityTheory.monotone_cdf μ₂).measurable
      (fun ω _ ↦ ⟨ProbabilityTheory.cdf_nonneg μ₂ ω, ProbabilityTheory.cdf_le_one μ₂ ω⟩)
  refine setIntegral_mono_on hint_upper hint_nond measurableSet_Ioi fun ω hω ↦ ?_
  have hweight : 0 ≤ Real.exp (-q * ω) * ω ^ (p - 1) :=
    mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hω.le _)
  refine mul_le_mul_of_nonneg_left ?_ hweight
  dsimp only [μ₁, μ₂]
  rw [cdf_map_instSNRUpperBound hN hρ ω, cdf_eq_real, measureReal_def,
    Measure.map_apply (measurable_instNonDiagSNR ρ) measurableSet_Iic]
  exact outageProbLowerBound_le_measureReal_instNonDiagSNR hN hρ ω

/-- BPSK specialization ($p = 1/2$, $q = 1$, `TAMS.tex:845`) of the CDF-based average BER
functional using $\Gamma(1/2) = \sqrt{\pi}$. -/
theorem averageBEROfCDF_bpsk (F : ℝ → ℝ) :
    averageBEROfCDF (1 / 2) 1 F =
      1 / (2 * Real.sqrt Real.pi) *
        ∫ ω in Set.Ioi (0 : ℝ), Real.exp (-ω) * ω ^ (-(1 / 2 : ℝ)) * F ω := by
  rw [averageBEROfCDF_def, Real.one_rpow, Real.Gamma_one_half_eq]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ ?_
  have hexp : (-1 : ℝ) * ω = -ω := by ring
  have hpow : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hexp, hpow]

/-- BPSK specialization ($p = 1/2$, $q = 1$, `TAMS.tex:845`) of the closed-form average BER lower
bound using $\Gamma(1/2) = \sqrt{\pi}$. -/
theorem averageBERLowerBound_bpsk (N : ℕ) (ρ : ℝ) :
    averageBERLowerBound N ρ (1 / 2) 1 =
      1 / (Real.sqrt Real.pi * Real.Gamma (N : ℝ) ^ 2) *
        ∫ ω in Set.Ioi (0 : ℝ), Real.exp (-ω) * ω ^ (-(1 / 2 : ℝ)) *
          ∫ t in Set.Ioc 0 (ω / ρ), t ^ ((N : ℝ) - 1) * Real.besselK 0 (2 * Real.sqrt t) := by
  rw [averageBERLowerBound_def, Real.one_rpow, Real.Gamma_one_half_eq]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ω _ ↦ ?_
  have hexp : (-1 : ℝ) * ω = -ω := by ring
  have hpow : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hexp, hpow]

/-- BPSK average BER lower bound ($p = 1/2$, $q = 1$) for the proposed non-diagonal RIS. -/
theorem averageBERLowerBound_bpsk_le_instNonDiagSNR {N : ℕ} (hN : 1 ≤ N) {ρ : ℝ} (hρ : 0 < ρ) :
    averageBERLowerBound N ρ (1 / 2) 1 ≤
      averageBEROfCDF (1 / 2) 1
        (cdf ((rayleighAmplitudePairMeasure N).map (fun x ↦ instNonDiagSNR ρ x.1 x.2))) :=
  averageBERLowerBound_le_averageBEROfCDF_instNonDiagSNR hN hρ (by norm_num) zero_lt_one

/-! ### 5. Unconditional Non-Vacuity Witness -/

private lemma gammaProductPDFReal_pos {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    0 < gammaProductPDFReal a b x := by
  rw [ProbabilityTheory.gammaProductPDFReal_of_pos ha hb hx]
  have hsqrt : 0 < 2 * Real.sqrt x := mul_pos two_pos (Real.sqrt_pos.mpr hx)
  have hK : 0 < Real.besselK (a - b) (2 * Real.sqrt x) := Real.besselK_pos _ hsqrt
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hGb : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hrpow : 0 < x ^ ((a + b) / 2 - 1) := Real.rpow_pos_of_pos hx _
  positivity

private lemma outageProbLowerBound_two_one_pos {ω : ℝ} (hω : 0 < ω) :
    0 < outageProbLowerBound 2 1 ω := by
  have h2 : (1 : ℕ) ≤ 2 := by norm_num
  have h2pos : (0 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num
  have : IsProbabilityMeasure (gammaProductMeasure ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_gammaProductMeasure h2pos h2pos
  rw [← cdf_map_instSNRUpperBound h2 zero_lt_one ω,
    (hasLaw_instSNRUpperBound h2 1).map_eq, cdf_map_const_mul zero_lt_one ω, div_one,
    ProbabilityTheory.cdf_gammaProductMeasure_eq_integral h2pos h2pos ω,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hω)]
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun t ↦ ProbabilityTheory.gammaProductPDFReal_nonneg _ _ t)
    (ProbabilityTheory.integrable_gammaProductPDFReal h2pos h2pos).integrableOn]
  have hsub : Set.Ioo (0 : ℝ) ω ⊆
      Function.support (ProbabilityTheory.gammaProductPDFReal ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ))
        ∩ Set.Ioc 0 ω := by
    intro t ht
    refine ⟨?_, ht.1, ht.2.le⟩
    rw [Function.mem_support]
    exact (gammaProductPDFReal_pos h2pos h2pos ht.1).ne'
  exact lt_of_lt_of_le (by simp [Real.volume_Ioo, hω]) (measure_mono hsub)

private lemma outageProbLowerBound_two_one_one_lt_one :
    outageProbLowerBound 2 1 1 < 1 := by
  have h2 : (1 : ℕ) ≤ 2 := by norm_num
  have h2pos : (0 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num
  have : IsProbabilityMeasure (gammaProductMeasure ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_gammaProductMeasure h2pos h2pos
  have hint := ProbabilityTheory.integrable_gammaProductPDFReal h2pos h2pos
  have htot :
      ∫ t : ℝ, ProbabilityTheory.gammaProductPDFReal ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ) t = 1 :=
    ProbabilityTheory.integral_gammaProductPDFReal h2pos h2pos
  have hiic0 :
      ∫ t in Set.Iic (0 : ℝ),
        ProbabilityTheory.gammaProductPDFReal ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ) t = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    exact ProbabilityTheory.gammaProductPDFReal_of_nonpos ht
  have hiic1 :
      ∫ t in Set.Iic (1 : ℝ),
        ProbabilityTheory.gammaProductPDFReal ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ) t =
      outageProbLowerBound 2 1 1 := by
    rw [← Set.Iic_union_Ioc_eq_Iic zero_le_one,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint.integrableOn hint.integrableOn,
      hiic0, zero_add]
    have hcdf1 := ProbabilityTheory.cdf_gammaProductMeasure_eq_integral h2pos h2pos 1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)] at hcdf1
    have hcm :
        cdf ((gammaProductMeasure ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ)).map ((1 : ℝ) * ·)) 1 =
          cdf (gammaProductMeasure ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ)) 1 := by
      simp
    rw [← hcdf1, ← hcm, ← (hasLaw_instSNRUpperBound h2 1).map_eq,
      cdf_map_instSNRUpperBound h2 zero_lt_one 1]
  have hsplit := integral_add_compl (measurableSet_Iic (a := (1 : ℝ))) hint
  rw [hiic1, htot, Set.compl_Iic] at hsplit
  have hioi :
      0 < ∫ t in Set.Ioi (1 : ℝ),
        ProbabilityTheory.gammaProductPDFReal ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ) t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun t ↦ ProbabilityTheory.gammaProductPDFReal_nonneg _ _ t)
      hint.integrableOn]
    have hsub : Set.Ioi (1 : ℝ) ⊆
        Function.support
          (ProbabilityTheory.gammaProductPDFReal ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ)) ∩
          Set.Ioi 1 := by
      intro t ht
      refine ⟨?_, ht⟩
      rw [Function.mem_support]
      exact (gammaProductPDFReal_pos h2pos h2pos (zero_lt_one.trans ht)).ne'
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  linarith

/-- Unconditional non-vacuity witness for $N = 2$, $\rho = 1$, $\omega_{\mathrm{th}} = 1$,
$p = 1/2$, $q = 1$: the Rayleigh fading pair measure is a probability measure with mean
$\mathbb{E}[\Omega] = 4$, the outage lower bound lies strictly in $(0, 1)$, and the BPSK average
BER lower bound lies strictly in $(0, 1/2]$. -/
theorem outageAndBER_nonVacuity_witness :
    IsProbabilityMeasure (rayleighAmplitudePairMeasure 2) ∧
      (∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), instSNRUpperBound 1 p.1 p.2
        ∂rayleighAmplitudePairMeasure 2 = 4) ∧
      (0 < outageProbLowerBound 2 1 1 ∧ outageProbLowerBound 2 1 1 < 1) ∧
      (0 < averageBERLowerBound 2 1 (1 / 2) 1 ∧ averageBERLowerBound 2 1 (1 / 2) 1 ≤ 1 / 2) := by
  have h2 : (1 : ℕ) ≤ 2 := by norm_num
  refine ⟨inferInstance, ?_, ⟨outageProbLowerBound_two_one_pos zero_lt_one,
    outageProbLowerBound_two_one_one_lt_one⟩, ?_,
    (averageBERLowerBound_nonneg_and_le_half h2 zero_lt_one (by norm_num) zero_lt_one).2⟩
  · rw [integral_instSNRUpperBound h2 1]
    norm_num
  · rw [← averageBEROfCDF_instSNRUpperBound h2 zero_lt_one, averageBEROfCDF_def]
    have hG : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    refine mul_pos (by positivity) ?_
    have hint :
        IntegrableOn
          (fun ω : ℝ ↦ Real.exp (-1 * ω) * ω ^ ((1 / 2 : ℝ) - 1) *
            cdf ((rayleighAmplitudePairMeasure 2).map (fun x ↦ instSNRUpperBound 1 x.1 x.2)) ω)
          (Set.Ioi 0) :=
      integrableOn_averageBER_integrand (by norm_num) zero_lt_one
        (ProbabilityTheory.monotone_cdf _).measurable
        (fun ω _ ↦ ⟨ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩)
    rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ hint]
    · have hsub : Set.Ioi (0 : ℝ) ⊆
          Function.support
            (fun ω : ℝ ↦ Real.exp (-1 * ω) * ω ^ ((1 / 2 : ℝ) - 1) *
              cdf ((rayleighAmplitudePairMeasure 2).map (fun x ↦ instSNRUpperBound 1 x.1 x.2)) ω)
            ∩ Set.Ioi 0 := by
        intro ω hω
        refine ⟨?_, hω⟩
        rw [Function.mem_support, cdf_map_instSNRUpperBound h2 zero_lt_one ω]
        have hpos1 : 0 < Real.exp (-1 * ω) := Real.exp_pos _
        have hpos2 : 0 < ω ^ ((1 / 2 : ℝ) - 1) := Real.rpow_pos_of_pos hω _
        have hpos3 : 0 < outageProbLowerBound 2 1 ω := outageProbLowerBound_two_one_pos hω
        exact (mul_pos (mul_pos hpos1 hpos2) hpos3).ne'
      exact lt_of_lt_of_le (by simp) (measure_mono hsub)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
      exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hω.le _))
        (ProbabilityTheory.cdf_nonneg _ _)

end Papers.arxiv_2203_08184
