module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Menghuai Xu, Jiang Zhu, Jun Fang, Ning
   Zhang, Zhiwei Xu, "CFAR based NOMP for Line Spectral Estimation and Detection",
   arXiv:2210.10302 (v1), https://arxiv.org/abs/2210.10302. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10302.DetectionAnalysis
public import Papers.arxiv_2210_10302.FalseAlarmAnalysis
public import Papers.arxiv_2210_10302.NOMPCFARAlgorithm
public import TauCeti.Probability.Distributions.ChiSquared.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gamma.Sum

/-!
# MMV, Compressive, Performance Metrics, and 3D FMCW Radar Extensions (`arXiv:2210.10302v1`)

This module formalizes the multiple measurement vector (MMV) extension, the compressive line
spectral estimation extension, the frequency detection and reconstruction performance metrics, the
3D FMCW MIMO radar signal model and algebraic parameter recovery, and the Appendix A MMV false
alarm probability derivation from Sections III-C, IV, V, and Appendix A of Menghuai Xu, Jiang Zhu,
Jun Fang, Ning Zhang, and Zhiwei Xu, *CFAR based NOMP for Line Spectral Estimation and Detection*
(`arXiv:2210.10302v1`), proved in Lean with standard Lean axioms.

## Main declarations

- **MMV Model & Detector**: `Papers.arxiv_2210_10302.mmvLineSpectralTensor`,
  `Papers.arxiv_2210_10302.mmvAvgSpectrumPower`, `Papers.arxiv_2210_10302.mmvPeakCell`,
  `Papers.arxiv_2210_10302.mmvCANoiseVarEst`, `Papers.arxiv_2210_10302.mmvCFARTestStat`,
  `Papers.arxiv_2210_10302.mmvSoftCFARScore`, and deterministic scale invariance
  (`mmvPeakCell_smul_eq_of_unique`, `mmvCANoiseVarEst_smul`, `mmvCFARTestStat_smul`,
  `mmvSoftCFARScore_smul`).
- **MMV False Alarm Analysis**: `Papers.arxiv_2210_10302.mmvNormalizedStat`,
  `Papers.arxiv_2210_10302.mmvNormalizedRefSum`,
  `Papers.arxiv_2210_10302.mmvCFARTestStat_ge_iff`,
  `Papers.arxiv_2210_10302.cdf_chiSquaredMeasure_two_mul`,
  `Papers.arxiv_2210_10302.hasLaw_mmvNormalizedBinPower_of_awgn`,
  `Papers.arxiv_2210_10302.hasLaw_mmvNormalizedRefSum_of_exp`,
  `Papers.arxiv_2210_10302.mmvFalseAlarmIntegral`,
  `Papers.arxiv_2210_10302.mmvFalseAlarmIntegral_eq_expectation`,
  `Papers.arxiv_2210_10302.mmvFalseAlarmProb_eq_mmvFalseAlarmIntegral`,
  `Papers.arxiv_2210_10302.mmvFalseAlarmIntegral_one_snapshot`,
  `Papers.arxiv_2210_10302.mmvFalseAlarmIntegral_nonneg`, and
  `Papers.arxiv_2210_10302.mmvFalseAlarmIntegral_le_one`.
- **Compressive Line Spectral Setting**: `Papers.arxiv_2210_10302.compressiveLineSpectralVec`,
  `Papers.arxiv_2210_10302.generalizedAtom`, `Papers.arxiv_2210_10302.generalizedAmp`,
  `Papers.arxiv_2210_10302.compressiveResidual`, `Papers.arxiv_2210_10302.generalizedSpectrum`,
  with unit-norm and exact decomposition/recovery identities (`norm_generalizedAtom_eq_one`,
  `norm_generalizedAtom_le_one`, `compressiveLineSpectralVec_eq_sum_generalizedAtom`,
  `compressiveResidual_exact_recovery`, `generalizedSpectrum_smul`).
- **Performance Metrics & 3D FMCW MIMO Radar**: `Papers.arxiv_2210_10302.dftGridSpacing`,
  `Papers.arxiv_2210_10302.isWellSeparatedFreqs`, `Papers.arxiv_2210_10302.isDetectedFreq`,
  `Papers.arxiv_2210_10302.isFalseAlarmFreq`, `Papers.arxiv_2210_10302.freqMSE`,
  `Papers.arxiv_2210_10302.reconstructionNMSE`, `Papers.arxiv_2210_10302.RadarParams`,
  `Papers.arxiv_2210_10302.TargetState`, `Papers.arxiv_2210_10302.radarAngularFreqs`,
  `Papers.arxiv_2210_10302.fmcwBasebandSignal`,
  `Papers.arxiv_2210_10302.recoverVelocityFromOmegaY`,
  `Papers.arxiv_2210_10302.recoverRangeFromOmegaXY`,
  `Papers.arxiv_2210_10302.recoverSinAzimuthFromOmegaZ`,
  `Papers.arxiv_2210_10302.recoverTargetState_leftInverse`, and
  `Papers.arxiv_2210_10302.intendedDomain_mmv_compressive_radar_witness`.

## Source correspondence

- `single12.tex` (`arXiv:2210.10302v1`):
  - Section III-C1 (`\label{sth snapshot Y}`, `\label{detector_noiseunknownmmv}`,
    `\label{simple type of Poe}`): MMV signal tensor, snapshot-averaged spectrum power, MMV CA-CFAR
    detector, scale invariance, and single-snapshot reduction.
  - Appendix A (`\label{MMVscenario}`, `\label{GLRT_noiseunknownmmv}`–`\label{PbarFAmmv}`):
    chi-squared normalization, even-degree Erlang/chi-squared CDF, expectation representation, and
    exact false alarm probability.
  - Section III-C2 (`\label{compressive scene model}`, `\label{CompressiveSceneModel}`):
    compressive measurement model, generalized atoms and amplitudes, residual, and generalized
    spectrum.
  - Section IV (`\label{Numerical Simulation}`): frequency separation, detection/false-alarm
    criteria, frequency MSE, and normalized reconstruction NMSE.
  - Section V (`\label{Real Experiment}`, `\label{MultipleTargetModel}`, `\label{FreqToState}`,
    Table `\label{tab:Radar_parameters}`): 3D FMCW MIMO baseband signal model, exact algebraic
    range/velocity/azimuth recovery, and IWR1642 radar configuration.
-/

@[expose] public section

namespace Papers.arxiv_2210_10302

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped Matrix ComplexOrder ENNReal Nat Topology

section MMVModelAndDetector

/-- Noiseless $S$-snapshot multiple measurement vector (MMV) $D$-dimensional line spectral tensor
$\mathcal{Z}(s) = \sum_{k=0}^{K-1} x_k(s) \mathcal{A}(\boldsymbol{\omega}_k)$ for
$s \in \mathrm{Fin}\ S$. -/
noncomputable def mmvLineSpectralTensor (D : ℕ) (N : Fin D → ℕ) (S K : ℕ)
    (x : Fin S → Fin K → ℂ) (ω : Fin K → Fin D → ℝ) : Fin S → SignalTensor D N :=
  fun s ↦ lineSpectralTensor D N K (x s) ω
theorem mmvLineSpectralTensor_def (D : ℕ) (N : Fin D → ℕ) (S K : ℕ)
    (x : Fin S → Fin K → ℂ) (ω : Fin K → Fin D → ℝ) :
    mmvLineSpectralTensor D N S K x ω = fun s ↦ lineSpectralTensor D N K (x s) ω := rfl

@[simp, grind =]
theorem mmvLineSpectralTensor_apply (D : ℕ) (N : Fin D → ℕ) (S K : ℕ)
    (x : Fin S → Fin K → ℂ) (ω : Fin K → Fin D → ℝ) (s : Fin S) :
    mmvLineSpectralTensor D N S K x ω s = lineSpectralTensor D N K (x s) ω := rfl

/-- Snapshot-averaged normalized DFT spectrum power
$\frac{1}{S} \sum_{s=0}^{S-1} |\tilde{\mathcal{Y}}_{\tilde{\mathbf{n}}}(s)|^2$ at frequency bin
$\tilde{\mathbf{n}}$. -/
noncomputable def mmvAvgSpectrumPower {D : ℕ} (N : Fin D → ℕ) (S : ℕ)
    (Y : Fin S → SignalTensor D N) (n : ∀ d : Fin D, Fin (N d)) : ℝ :=
  (∑ s : Fin S, ‖normalizedDFT N (Y s) n‖ ^ 2) / (S : ℝ)
theorem mmvAvgSpectrumPower_def {D : ℕ} (N : Fin D → ℕ) (S : ℕ)
    (Y : Fin S → SignalTensor D N) (n : ∀ d : Fin D, Fin (N d)) :
    mmvAvgSpectrumPower N S Y n = (∑ s : Fin S, ‖normalizedDFT N (Y s) n‖ ^ 2) / (S : ℝ) := rfl

theorem mmvAvgSpectrumPower_nonneg {D : ℕ} (N : Fin D → ℕ) (S : ℕ)
    (Y : Fin S → SignalTensor D N) (n : ∀ d : Fin D, Fin (N d)) :
    0 ≤ mmvAvgSpectrumPower N S Y n :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

theorem mmvAvgSpectrumPower_smul {D : ℕ} (N : Fin D → ℕ) (S : ℕ) (c : ℂ)
    (Y : Fin S → SignalTensor D N) (n : ∀ d : Fin D, Fin (N d)) :
    mmvAvgSpectrumPower N S (fun s ↦ c • Y s) n = ‖c‖ ^ 2 * mmvAvgSpectrumPower N S Y n := by
  rw [mmvAvgSpectrumPower_def, mmvAvgSpectrumPower_def, ← mul_div_assoc]; congr 1
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by
    rw [normalizedDFT_smul, PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow]

/-- Peak frequency bin $\tilde{\mathbf{n}}_{\mathrm{peak}}$ maximizing the snapshot-averaged DFT
power `mmvAvgSpectrumPower N S Y` across all DFT frequency cells. -/
noncomputable def mmvPeakCell {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (S : ℕ) (Y : Fin S → SignalTensor D N) : ∀ d : Fin D, Fin (N d) :=
  Classical.choose
    (Finset.univ.exists_max_image (fun n ↦ mmvAvgSpectrumPower N S Y n) Finset.univ_nonempty)

/-- Every DFT bin's snapshot-averaged power is bounded above by the peak bin power at
`mmvPeakCell N S Y`. -/
theorem mmvAvgSpectrumPower_le_mmvPeakCell {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (S : ℕ) (Y : Fin S → SignalTensor D N) (n : ∀ d : Fin D, Fin (N d)) :
    mmvAvgSpectrumPower N S Y n ≤ mmvAvgSpectrumPower N S Y (mmvPeakCell N S Y) :=
  (Classical.choose_spec
    (Finset.univ.exists_max_image
      (fun k ↦ mmvAvgSpectrumPower N S Y k) Finset.univ_nonempty)).2 n (Finset.mem_univ n)

/-- The peak snapshot-averaged DFT power equals the supremum of `mmvAvgSpectrumPower N S Y` over
all frequency bins. -/
theorem mmvAvgSpectrumPower_mmvPeakCell_eq {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (S : ℕ) (Y : Fin S → SignalTensor D N) :
    mmvAvgSpectrumPower N S Y (mmvPeakCell N S Y) =
      Finset.univ.sup' Finset.univ_nonempty (fun n ↦ mmvAvgSpectrumPower N S Y n) :=
  le_antisymm
    (Finset.le_sup' (fun n ↦ mmvAvgSpectrumPower N S Y n) (Finset.mem_univ (mmvPeakCell N S Y)))
    (Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦ mmvAvgSpectrumPower_le_mmvPeakCell N S Y n)

/-- MMV cell-averaging CFAR noise variance estimate
$\hat{\sigma}_{\mathrm{mmv}}^2 = \frac{1}{S N_r} \sum_{s=0}^{S-1}
\sum_{\tilde{\mathbf{n}} \in \mathcal{T}_{\tilde{\mathbf{n}}_{\mathrm{peak}}}}
|\tilde{\mathcal{Y}}_{\tilde{\mathbf{n}}}(s)|^2$. -/
noncomputable def mmvCANoiseVarEst {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (S : ℕ) (Y : Fin S → SignalTensor D N) : ℝ :=
  (∑ s : Fin S, ∑ n ∈ refCells (mmvPeakCell N S Y), ‖normalizedDFT N (Y s) n‖ ^ 2) /
    ((S : ℝ) * ((refCells (mmvPeakCell N S Y)).card : ℝ))
theorem mmvCANoiseVarEst_def {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (S : ℕ) (Y : Fin S → SignalTensor D N) :
    mmvCANoiseVarEst N refCells S Y =
      (∑ s : Fin S, ∑ n ∈ refCells (mmvPeakCell N S Y), ‖normalizedDFT N (Y s) n‖ ^ 2) /
        ((S : ℝ) * ((refCells (mmvPeakCell N S Y)).card : ℝ)) := rfl

theorem mmvCANoiseVarEst_nonneg {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (S : ℕ) (Y : Fin S → SignalTensor D N) :
    0 ≤ mmvCANoiseVarEst N refCells S Y :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Expressing `mmvCANoiseVarEst` as the reference-cell average of `mmvAvgSpectrumPower`. -/
theorem mmvCANoiseVarEst_eq_avg {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (S : ℕ) (Y : Fin S → SignalTensor D N) :
    mmvCANoiseVarEst N refCells S Y =
      (∑ n ∈ refCells (mmvPeakCell N S Y), mmvAvgSpectrumPower N S Y n) /
        ((refCells (mmvPeakCell N S Y)).card : ℝ) := by
  rw [mmvCANoiseVarEst_def]; simp_rw [mmvAvgSpectrumPower_def, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm]

/-- MMV CA-CFAR detector test statistic
$T(\mathcal{Y}) = \frac{\frac{1}{S} \sum_{s=0}^{S-1}
|\tilde{\mathcal{Y}}_{\tilde{\mathbf{n}}_{\mathrm{peak}}}(s)|^2}{\hat{\sigma}_{\mathrm{mmv}}^2}$. -/
noncomputable def mmvCFARTestStat {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (S : ℕ) (Y : Fin S → SignalTensor D N) : ℝ :=
  mmvAvgSpectrumPower N S Y (mmvPeakCell N S Y) / mmvCANoiseVarEst N refCells S Y
theorem mmvCFARTestStat_def {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (S : ℕ) (Y : Fin S → SignalTensor D N) :
    mmvCFARTestStat N refCells S Y =
      mmvAvgSpectrumPower N S Y (mmvPeakCell N S Y) / mmvCANoiseVarEst N refCells S Y := rfl

theorem mmvCFARTestStat_nonneg {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (S : ℕ) (Y : Fin S → SignalTensor D N) :
    0 ≤ mmvCFARTestStat N refCells S Y :=
  div_nonneg (mmvAvgSpectrumPower_nonneg N S Y _) (mmvCANoiseVarEst_nonneg N refCells S Y)

/-- MMV soft CFAR detector score in decibels:
$\Delta_{\mathrm{mmv}} = 10 \log_{10}\!\left(\frac{\frac{1}{S} \sum_{s=0}^{S-1}
|\tilde{\mathcal{Y}}_{\tilde{\mathbf{n}}_{\mathrm{peak}}}(s)|^2}
{\alpha_{\mathrm{mmv}} \hat{\sigma}_{\mathrm{mmv}}^2}\right)$. -/
noncomputable def mmvSoftCFARScore {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (S : ℕ) (Y : Fin S → SignalTensor D N) (α : ℝ) : ℝ :=
  10 * Real.logb 10
    (mmvAvgSpectrumPower N S Y (mmvPeakCell N S Y) / (α * mmvCANoiseVarEst N refCells S Y))
theorem mmvSoftCFARScore_def {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (S : ℕ) (Y : Fin S → SignalTensor D N) (α : ℝ) :
    mmvSoftCFARScore N refCells S Y α = 10 * Real.logb 10
      (mmvAvgSpectrumPower N S Y (mmvPeakCell N S Y) / (α * mmvCANoiseVarEst N refCells S Y)) := rfl

theorem mmvSoftCFARScore_eq_logb_mmvCFARTestStat {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (S : ℕ) (Y : Fin S → SignalTensor D N) (α : ℝ) :
    mmvSoftCFARScore N refCells S Y α = 10 * Real.logb 10 (mmvCFARTestStat N refCells S Y / α) := by
  rw [mmvSoftCFARScore_def, mmvCFARTestStat_def, div_div,
    mul_comm (mmvCANoiseVarEst N refCells S Y) α]

/-- Positivity of the MMV soft CFAR score $\Delta_{\mathrm{mmv}} > 0$ is equivalent to
$\alpha < T(\mathcal{Y})$ whenever $\alpha > 0$. -/
theorem mmvSoftCFARScore_pos_iff {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (S : ℕ) (Y : Fin S → SignalTensor D N) {α : ℝ} (hα : 0 < α) :
    0 < mmvSoftCFARScore N refCells S Y α ↔ α < mmvCFARTestStat N refCells S Y := by
  rw [mmvSoftCFARScore_eq_logb_mmvCFARTestStat, mul_pos_iff_of_pos_left (by norm_num), Real.logb,
    div_pos_iff_of_pos_right (Real.log_pos (by norm_num))]
  constructor
  · intro hlog
    by_cases hzero : mmvCFARTestStat N refCells S Y / α = 0
    · simp [hzero] at hlog
    · exact (one_lt_div hα).mp ((Real.log_pos_iff
        (div_nonneg (mmvCFARTestStat_nonneg N refCells S Y) hα.le)).mp hlog)
  · intro hlt; exact Real.log_pos ((one_lt_div hα).mpr hlt)

/-- Nonzero common complex scaling across all snapshots preserves `mmvPeakCell` whenever the peak
bin is strictly unique. -/
theorem mmvPeakCell_smul_eq_of_unique {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (S : ℕ) {c : ℂ} (hc : c ≠ 0) (Y : Fin S → SignalTensor D N)
    (huniq : ∀ k, k ≠ mmvPeakCell N S Y →
      mmvAvgSpectrumPower N S Y k < mmvAvgSpectrumPower N S Y (mmvPeakCell N S Y)) :
    mmvPeakCell N S (fun s ↦ c • Y s) = mmvPeakCell N S Y := by
  have hpeak_pow : mmvAvgSpectrumPower N S (fun s ↦ c • Y s) (mmvPeakCell N S (fun s ↦ c • Y s)) =
      ‖c‖ ^ 2 * mmvAvgSpectrumPower N S Y (mmvPeakCell N S Y) := by
    refine le_antisymm ?_ ?_
    · rw [mmvAvgSpectrumPower_smul]
      exact mul_le_mul_of_nonneg_left (mmvAvgSpectrumPower_le_mmvPeakCell N S Y _) (sq_nonneg _)
    · rw [← mmvAvgSpectrumPower_smul N S c Y (mmvPeakCell N S Y)]
      exact mmvAvgSpectrumPower_le_mmvPeakCell N S (fun s ↦ c • Y s) (mmvPeakCell N S Y)
  by_contra hne
  have hlt := mul_lt_mul_of_pos_left (huniq _ hne) (sq_pos_of_pos (norm_pos_iff.mpr hc))
  rw [← mmvAvgSpectrumPower_smul, ← hpeak_pow] at hlt; exact lt_irrefl _ hlt

/-- Scaling all MMV snapshots by $c \in \mathbb{C}$ scales `mmvCANoiseVarEst` by $\|c\|^2$
whenever the peak cell location is unchanged. -/
theorem mmvCANoiseVarEst_smul {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (S : ℕ) (c : ℂ) (Y : Fin S → SignalTensor D N)
    (hpeak : mmvPeakCell N S (fun s ↦ c • Y s) = mmvPeakCell N S Y) :
    mmvCANoiseVarEst N refCells S (fun s ↦ c • Y s) =
      ‖c‖ ^ 2 * mmvCANoiseVarEst N refCells S Y := by
  rw [mmvCANoiseVarEst_eq_avg, mmvCANoiseVarEst_eq_avg, hpeak, ← mul_div_assoc]; congr 1
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ mmvAvgSpectrumPower_smul N S c Y n

/-- Exact scale invariance of the MMV CA-CFAR test statistic $T(c \mathcal{Y}) = T(\mathcal{Y})$
for any nonzero complex scalar $c \neq 0$ when the peak cell is preserved. -/
theorem mmvCFARTestStat_smul {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (S : ℕ) {c : ℂ} (hc : c ≠ 0) (Y : Fin S → SignalTensor D N)
    (hpeak : mmvPeakCell N S (fun s ↦ c • Y s) = mmvPeakCell N S Y) :
    mmvCFARTestStat N refCells S (fun s ↦ c • Y s) = mmvCFARTestStat N refCells S Y := by
  rw [mmvCFARTestStat_def, mmvCFARTestStat_def, hpeak, mmvAvgSpectrumPower_smul,
    mmvCANoiseVarEst_smul N refCells S c Y hpeak,
    mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))]

/-- Exact scale invariance of the MMV soft CFAR score
$\Delta_{\mathrm{mmv}}(c \mathcal{Y}, \alpha) = \Delta_{\mathrm{mmv}}(\mathcal{Y}, \alpha)$ for
any nonzero complex scalar $c \neq 0$ when the peak cell is preserved. -/
theorem mmvSoftCFARScore_smul {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (S : ℕ) {c : ℂ} (hc : c ≠ 0) (Y : Fin S → SignalTensor D N) (α : ℝ)
    (hpeak : mmvPeakCell N S (fun s ↦ c • Y s) = mmvPeakCell N S Y) :
    mmvSoftCFARScore N refCells S (fun s ↦ c • Y s) α = mmvSoftCFARScore N refCells S Y α := by
  rw [mmvSoftCFARScore_eq_logb_mmvCFARTestStat, mmvSoftCFARScore_eq_logb_mmvCFARTestStat,
    mmvCFARTestStat_smul N refCells S hc Y hpeak]

end MMVModelAndDetector

section MMVFalseAlarmAnalysis

/-- Chi-squared normalized snapshot sum at DFT cell $\tilde{\mathbf{n}}$:
$\frac{\sum_{s=0}^{S-1} |\tilde{\mathcal{Y}}_{\tilde{\mathbf{n}}}(s)|^2}{\sigma^2 / 2}$. -/
noncomputable def mmvNormalizedBinPower {D : ℕ} (N : Fin D → ℕ) (S : ℕ)
    (Y : Fin S → SignalTensor D N) (σSq : ℝ) (n : ∀ d : Fin D, Fin (N d)) : ℝ :=
  (∑ s : Fin S, ‖normalizedDFT N (Y s) n‖ ^ 2) / (σSq / 2)
theorem mmvNormalizedBinPower_def {D : ℕ} (N : Fin D → ℕ) (S : ℕ)
    (Y : Fin S → SignalTensor D N) (σSq : ℝ) (n : ∀ d : Fin D, Fin (N d)) :
    mmvNormalizedBinPower N S Y σSq n =
      (∑ s : Fin S, ‖normalizedDFT N (Y s) n‖ ^ 2) / (σSq / 2) := rfl

/-- Chi-squared normalized peak statistic
$\frac{\sum_{s=0}^{S-1} |\tilde{\mathcal{Y}}_{\tilde{\mathbf{n}}_{\mathrm{peak}}}(s)|^2}
{\sigma^2 / 2}$. -/
noncomputable def mmvNormalizedStat {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (S : ℕ) (Y : Fin S → SignalTensor D N) (σSq : ℝ) : ℝ :=
  mmvNormalizedBinPower N S Y σSq (mmvPeakCell N S Y)
theorem mmvNormalizedStat_def {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (S : ℕ) (Y : Fin S → SignalTensor D N) (σSq : ℝ) :
    mmvNormalizedStat N S Y σSq =
      (∑ s : Fin S, ‖normalizedDFT N (Y s) (mmvPeakCell N S Y)‖ ^ 2) / (σSq / 2) := rfl

/-- Chi-squared normalized reference-window sum
$\bar{T} = \frac{\sum_{s=0}^{S-1} \sum_{\tilde{\mathbf{n}} \in
\mathcal{T}_{\tilde{\mathbf{n}}_{\mathrm{peak}}}} |\tilde{\mathcal{Y}}_{\tilde{\mathbf{n}}}(s)|^2}
{\sigma^2 / 2}$. -/
noncomputable def mmvNormalizedRefSum {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (S : ℕ) (Y : Fin S → SignalTensor D N) (σSq : ℝ) : ℝ :=
  (∑ s : Fin S, ∑ n ∈ refCells (mmvPeakCell N S Y), ‖normalizedDFT N (Y s) n‖ ^ 2) / (σSq / 2)
theorem mmvNormalizedRefSum_def {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (S : ℕ) (Y : Fin S → SignalTensor D N) (σSq : ℝ) :
    mmvNormalizedRefSum N refCells S Y σSq =
      (∑ s : Fin S, ∑ n ∈ refCells (mmvPeakCell N S Y), ‖normalizedDFT N (Y s) n‖ ^ 2) /
        (σSq / 2) := rfl

/-- Exact algebraic equivalence between the MMV CA-CFAR threshold test $T(\mathcal{Y}) \ge \alpha$
and the $\chi^2$-normalized inequality
$\frac{\sum_{s=0}^{S-1} |\tilde{\mathcal{Y}}_{\tilde{\mathbf{n}}_{\mathrm{peak}}}(s)|^2}
{\sigma^2 / 2} \ge \bar{T} \frac{\alpha}{N_r}$ whenever $\sigma^2 > 0$ and
$\hat{\sigma}_{\mathrm{mmv}}^2 > 0$. -/
theorem mmvCFARTestStat_ge_iff {D : ℕ} (N : Fin D → ℕ) [∀ d, NeZero (N d)]
    (refCells : (∀ d : Fin D, Fin (N d)) → Finset (∀ d : Fin D, Fin (N d)))
    (S : ℕ) (Y : Fin S → SignalTensor D N) {σSq : ℝ} (hσ : 0 < σSq)
    (hvar : 0 < mmvCANoiseVarEst N refCells S Y) (α : ℝ) :
    α ≤ mmvCFARTestStat N refCells S Y ↔
      mmvNormalizedRefSum N refCells S Y σSq *
          (α / ((refCells (mmvPeakCell N S Y)).card : ℝ)) ≤
        mmvNormalizedStat N S Y σSq := by
  let peak := mmvPeakCell N S Y
  let A : ℝ := ∑ s : Fin S, ‖normalizedDFT N (Y s) peak‖ ^ 2
  let B : ℝ := ∑ s : Fin S, ∑ n ∈ refCells peak, ‖normalizedDFT N (Y s) n‖ ^ 2
  let Nr : ℕ := (refCells peak).card
  change 0 < B / ((S : ℝ) * (Nr : ℝ)) at hvar; rw [div_pos_iff] at hvar
  rcases hvar with ⟨hB_pos, hden_pos⟩ | ⟨hB_neg, _⟩
  · have hS_pos : (0 : ℝ) < S := by
      by_contra! hle; simp [le_antisymm hle (Nat.cast_nonneg _)] at hden_pos
    have hNr_pos : (0 : ℝ) < Nr := by
      by_contra! hle; simp [le_antisymm hle (Nat.cast_nonneg _)] at hden_pos
    have hstat_eq : mmvCFARTestStat N refCells S Y = (A * (Nr : ℝ)) / B := by
      rw [mmvCFARTestStat_def, mmvAvgSpectrumPower_def, mmvCANoiseVarEst_def]
      change (A / (S : ℝ)) / (B / ((S : ℝ) * (Nr : ℝ))) = (A * (Nr : ℝ)) / B
      field_simp [hS_pos.ne', hNr_pos.ne', hB_pos.ne']
    have hnorm_lhs : mmvNormalizedRefSum N refCells S Y σSq * (α / (Nr : ℝ)) =
        (B * α) / ((σSq / 2) * (Nr : ℝ)) := by
      rw [mmvNormalizedRefSum_def]
      change (B / (σSq / 2)) * (α / (Nr : ℝ)) = (B * α) / ((σSq / 2) * (Nr : ℝ)); ring
    have hhalf_pos : 0 < σSq / 2 := half_pos hσ
    change α ≤ mmvCFARTestStat N refCells S Y ↔
      mmvNormalizedRefSum N refCells S Y σSq * (α / (Nr : ℝ)) ≤ A / (σSq / 2)
    rw [hstat_eq, hnorm_lhs, le_div_iff₀ hB_pos, div_le_iff₀ (mul_pos hhalf_pos hNr_pos),
      show A / (σSq / 2) * ((σSq / 2) * (Nr : ℝ)) = A * (Nr : ℝ) by field_simp [hhalf_pos.ne'],
      mul_comm α B]
  · have : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

/-- Closed-form cumulative distribution function of the chi-squared law with $2S$ degrees of
freedom for $S > 0$: $F_{2S}(x) = 1 - \mathrm{e}^{-x/2} \sum_{s=0}^{S-1} \frac{(x/2)^s}{s!}$ for
$x > 0$, and $0$ otherwise. -/
theorem cdf_chiSquaredMeasure_two_mul {S : ℕ} (hS : 0 < S) (x : ℝ) :
    cdf (chiSquaredMeasure ((2 * S : ℕ) : ℝ)) x =
      if 0 < x then
        1 - Real.exp (-(x / 2)) * ∑ s ∈ Finset.range S, (x / 2) ^ s / (s.factorial : ℝ)
      else 0 := by
  have hk_pos : (0 : ℝ) < ((2 * S : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_div : ((2 * S : ℕ) : ℝ) / 2 = (S : ℝ) := by push_cast; ring
  rw [cdf_chiSquaredMeasure_eq hk_pos x, hk_div]
  split_ifs with hx
  · exact TauCeti.regularizedGamma_natCast hS.ne' (div_pos hx zero_lt_two).le
  · exact TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ (div_nonpos_of_nonpos_of_nonneg
      (not_lt.mp hx) zero_le_two)

theorem cdf_chiSquaredMeasure_two_mul_of_nonneg {S : ℕ} (hS : 0 < S) {x : ℝ} (hx : 0 ≤ x) :
    cdf (chiSquaredMeasure ((2 * S : ℕ) : ℝ)) x =
      1 - Real.exp (-(x / 2)) * ∑ s ∈ Finset.range S, (x / 2) ^ s / (s.factorial : ℝ) := by
  have hk_pos : (0 : ℝ) < ((2 * S : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_div : ((2 * S : ℕ) : ℝ) / 2 = (S : ℝ) := by push_cast; ring
  rw [cdf_chiSquaredMeasure_eq hk_pos x, hk_div]
  exact TauCeti.regularizedGamma_natCast hS.ne' (div_nonneg hx zero_le_two)

private lemma measurable_normSq_normalizedDFT_fun {D : ℕ} (N : Fin D → ℕ)
    (n : ∀ d : Fin D, Fin (N d)) :
    Measurable (fun y : (∀ d : Fin D, Fin (N d)) → ℂ ↦
      ‖normalizedDFT N (WithLp.toLp 2 y) n‖ ^ 2) := by
  have hlin : (fun y : (∀ d : Fin D, Fin (N d)) → ℂ ↦
      ‖normalizedDFT N (WithLp.toLp 2 y) n‖ ^ 2) =
      fun y ↦ ‖∑ m : ∀ d : Fin D, Fin (N d), normalizedDFTMatrix N n m * y m‖ ^ 2 := by
    ext y; refine congrArg (· ^ 2) (congrArg norm ?_)
    rw [normalizedDFT_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [normalizedDFTMatrix_apply, mul_assoc]
  rw [hlin]; fun_prop

private lemma hasLaw_sum_two_div_sigma_of_exp
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {σSq : ℝ} (hσ : 0 < σSq)
    {E : ι → Ω → ℝ} (hE_indep : iIndepFun E P)
    (hE_law : ∀ i ∈ s, HasLaw (E i) (expMeasure (1 / σSq)) P) :
    HasLaw (fun ω ↦ (∑ i ∈ s, E i ω) / (σSq / 2))
      (chiSquaredMeasure ((2 * s.card : ℕ) : ℝ)) P := by
  have hc : (0 : ℝ) < 2 / σSq := div_pos zero_lt_two hσ
  have hscaled_law : ∀ i ∈ s, HasLaw (fun ω ↦ (2 / σSq) * E i ω) (gammaMeasure 1 (1 / 2)) P := by
    intro i hi
    have h := (hasLaw_map (measurable_const_mul (2 / σSq)).aemeasurable).comp (hE_law i hi)
    rw [expMeasure_map_const_mul hc] at h
    have hrate : (1 / σSq) / (2 / σSq) = 1 / 2 := by field_simp [hσ.ne']
    rwa [hrate, expMeasure] at h
  have hscaled_indep : iIndepFun (fun i ω ↦ (2 / σSq) * E i ω) P :=
    hE_indep.comp (fun _ x ↦ (2 / σSq) * x) (fun _ ↦ by fun_prop)
  have hsum := hscaled_indep.hasLaw_sum_gammaMeasure one_half_pos hs (fun _ _ ↦ one_pos) hscaled_law
  have heq_fun : (fun ω ↦ ∑ i ∈ s, (2 / σSq) * E i ω) =
      fun ω ↦ (∑ i ∈ s, E i ω) / (σSq / 2) := by ext ω; rw [← Finset.mul_sum]; ring
  have hcard_pos : (0 : ℝ) < ((2 * s.card : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos zero_lt_two hs.card_pos)
  have hshape : (∑ _i ∈ s, (1 : ℝ)) = ((2 * s.card : ℕ) : ℝ) / 2 := by simp [Finset.sum_const]
  rw [heq_fun, hshape, ← chiSquaredMeasure_eq_gammaMeasure hcard_pos] at hsum; exact hsum

/-- Under $S > 0$ independent complex AWGN snapshots $\mathcal{Y}(s) \sim \mathcal{CN}(\mathbf{0},
\sigma^2 \mathbf{I})$ with $\sigma^2 > 0$, the normalized snapshot power sum
$\frac{\sum_{s=0}^{S-1} |\tilde{\mathcal{Y}}_{\tilde{\mathbf{n}}}(s)|^2}{\sigma^2 / 2}$ at any
frequency bin $\tilde{\mathbf{n}}$ follows the chi-squared law $\chi^2(2S)$. -/
theorem hasLaw_mmvNormalizedBinPower_of_awgn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℕ} {N : Fin D → ℕ}
    {S : ℕ} (hS : 0 < S) {σSq : ℝ} (hσ : 0 < σSq)
    {Y : Fin S → Ω → (∀ d : Fin D, Fin (N d)) → ℂ}
    (hY_indep : iIndepFun Y P)
    (hY_law : ∀ s, HasLaw (Y s) (awgnTensorMeasure D N σSq) P)
    (n : ∀ d : Fin D, Fin (N d)) :
    HasLaw (fun ω ↦ mmvNormalizedBinPower N S (fun s ↦ WithLp.toLp 2 (Y s ω)) σSq n)
      (chiSquaredMeasure ((2 * S : ℕ) : ℝ)) P := by
  let _ : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
  let g : ((∀ d : Fin D, Fin (N d)) → ℂ) → ℝ :=
    fun y ↦ ‖normalizedDFT N (WithLp.toLp 2 y) n‖ ^ 2
  have hE_law : ∀ s ∈ (Finset.univ : Finset (Fin S)),
      HasLaw (fun ω ↦ g (Y s ω)) (expMeasure (1 / σSq)) P := by
    intro s _; have h := hasLaw_normSq_normalizedDFT_of_awgn hσ.le (hY_law s) n
    have hexp_eq : (expMeasure 1).map (fun x ↦ σSq * x) = expMeasure (1 / σSq) := by
      rw [show (fun x : ℝ ↦ σSq * x) = (σSq * ·) from rfl, expMeasure_map_const_mul hσ]
    rwa [hexp_eq] at h
  have hE_indep : iIndepFun (fun s ω ↦ g (Y s ω)) P :=
    hY_indep.comp (fun _ ↦ g) (fun _ ↦ measurable_normSq_normalizedDFT_fun N n)
  simpa [mmvNormalizedBinPower_def, g] using
    hasLaw_sum_two_div_sigma_of_exp Finset.univ_nonempty hσ hE_indep hE_law

/-- Under $S N_r > 0$ independent $\mathrm{Exp}(1/\sigma^2)$ reference-cell powers across $S$
snapshots and $N_r$ reference cells, the normalized reference sum
$\bar{T} = \frac{\sum_{p} W_p}{\sigma^2 / 2}$ follows $\chi^2(2 S N_r)$. -/
theorem hasLaw_mmvNormalizedRefSum_of_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S Nr : ℕ} (hS : 0 < S) (hNr : 0 < Nr) {σSq : ℝ} (hσ : 0 < σSq)
    {W : Fin S × Fin Nr → Ω → ℝ} (hW_indep : iIndepFun W P)
    (hW_law : ∀ p, HasLaw (W p) (expMeasure (1 / σSq)) P) :
    HasLaw (fun ω ↦ (∑ p : Fin S × Fin Nr, W p ω) / (σSq / 2))
      (chiSquaredMeasure ((2 * (S * Nr) : ℕ) : ℝ)) P := by
  let _ : Nonempty (Fin S × Fin Nr) := ⟨⟨⟨0, hS⟩, ⟨0, hNr⟩⟩⟩
  simpa [Fintype.card_prod] using
    hasLaw_sum_two_div_sigma_of_exp Finset.univ_nonempty hσ hW_indep (fun p _ ↦ hW_law p)

/-- Closed-form integral representation of the MMV CA-CFAR false alarm probability
$\bar{\mathrm{P}}_{\mathrm{FA}} = 1 - \frac{N_r}{\alpha (S N_r - 1)!} \int_0^{+\infty}
\left(1 - \mathrm{e}^{-T} \sum_{s=0}^{S-1} \frac{T^s}{s!}\right)^N
\mathrm{e}^{-\frac{N_r T}{\alpha}} \left(\frac{N_r T}{\alpha}\right)^{S N_r - 1}\,\mathrm{d}T$. -/
noncomputable def mmvFalseAlarmIntegral (N Nr S : ℕ) (α : ℝ) : ℝ :=
  1 - (Nr : ℝ) / (α * ((S * Nr - 1)! : ℝ)) * ∫ T in Set.Ioi (0 : ℝ),
    (1 - Real.exp (-T) * ∑ s ∈ Finset.range S, T ^ s / (s ! : ℝ)) ^ N *
      Real.exp (-((Nr : ℝ) * T / α)) * ((Nr : ℝ) * T / α) ^ (S * Nr - 1)
theorem mmvFalseAlarmIntegral_def (N Nr S : ℕ) (α : ℝ) :
    mmvFalseAlarmIntegral N Nr S α =
      1 - (Nr : ℝ) / (α * ((S * Nr - 1)! : ℝ)) * ∫ T in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-T) * ∑ s ∈ Finset.range S, T ^ s / (s ! : ℝ)) ^ N *
          Real.exp (-((Nr : ℝ) * T / α)) * ((Nr : ℝ) * T / α) ^ (S * Nr - 1) := rfl

/-- Equivalence between the MMV false alarm integral and the $\chi^2(2 S N_r)$ expectation
$\bar{\mathrm{P}}_{\mathrm{FA}} = 1 - \mathbb{E}_{\bar{T} \sim \chi^2(2 S N_r)}
\bigl[F_{2S}^N(\bar{T} \alpha / N_r)\bigr]$. -/
theorem mmvFalseAlarmIntegral_eq_expectation {N Nr S : ℕ} (hNr : 0 < Nr) (hS : 0 < S)
    {α : ℝ} (hα : 0 < α) :
    mmvFalseAlarmIntegral N Nr S α =
      1 - ∫ x : ℝ, (cdf (chiSquaredMeasure ((2 * S : ℕ) : ℝ)) (x * (α / Nr))) ^ N
        ∂chiSquaredMeasure ((2 * (S * Nr) : ℕ) : ℝ) := by
  have hM_pos : 0 < S * Nr := Nat.mul_pos hS hNr
  have h2M_pos : (0 : ℝ) < ((2 * (S * Nr) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2M_div : ((2 * (S * Nr) : ℕ) : ℝ) / 2 = ((S * Nr : ℕ) : ℝ) := by push_cast; ring
  have hchi : chiSquaredMeasure ((2 * (S * Nr) : ℕ) : ℝ) =
      gammaMeasure ((S * Nr : ℕ) : ℝ) (1 / 2) := by
    rw [chiSquaredMeasure_eq_gammaMeasure h2M_pos, h2M_div]
  rw [hchi, integral_gammaMeasure_eq_integral_Ioi (Nat.cast_pos.mpr hM_pos) one_half_pos]
  simp only [smul_eq_mul]
  let f : ℝ → ℝ := fun x ↦
    (1 / 2 : ℝ) ^ ((S * Nr : ℕ) : ℝ) / Real.Gamma ((S * Nr : ℕ) : ℝ) *
        x ^ (((S * Nr : ℕ) : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * x)) *
      (cdf (chiSquaredMeasure ((2 * S : ℕ) : ℝ)) (x * (α / Nr))) ^ N
  have hNr_pos : (0 : ℝ) < Nr := Nat.cast_pos.mpr hNr
  let c : ℝ := 2 * (Nr : ℝ) / α
  have hc_pos : 0 < c := div_pos (mul_pos zero_lt_two hNr_pos) hα
  have hint_x : (∫ x in Set.Ioi (0 : ℝ), f x) = c * ∫ T in Set.Ioi (0 : ℝ), f (c * T) := by
    have hchg := integral_comp_mul_left_Ioi' f 0 hc_pos
    rw [mul_zero, smul_eq_mul] at hchg; exact hchg.symm
  have hGamma : Real.Gamma ((S * Nr : ℕ) : ℝ) = ((S * Nr - 1)! : ℝ) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hM_pos.ne'
    rw [hm]; simp [Real.Gamma_nat_eq_factorial]
  have hcongr : (∫ T in Set.Ioi (0 : ℝ), f (c * T)) =
      ∫ T in Set.Ioi (0 : ℝ),
        ((1 / 2 : ℝ) ^ (S * Nr) / ((S * Nr - 1)! : ℝ) * (2 : ℝ) ^ (S * Nr - 1)) *
          ((1 - Real.exp (-T) * ∑ s ∈ Finset.range S, T ^ s / (s ! : ℝ)) ^ N *
            Real.exp (-((Nr : ℝ) * T / α)) * ((Nr : ℝ) * T / α) ^ (S * Nr - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun T (hT : 0 < T) ↦ ?_; dsimp [f]
    have harg_pos : 0 < c * T * (α / (Nr : ℝ)) := by
      have h2T : c * T * (α / (Nr : ℝ)) = 2 * T := by dsimp [c]; field_simp [hα.ne', hNr_pos.ne']
      rw [h2T]; exact mul_pos zero_lt_two hT
    rw [cdf_chiSquaredMeasure_two_mul hS, ite_eq_left harg_pos]
    have hhalfT : c * T * (α / (Nr : ℝ)) / 2 = T := by
      dsimp [c]; field_simp [hα.ne', hNr_pos.ne']
    have hexpT : -((1 / 2 : ℝ) * (c * T)) = -((Nr : ℝ) * T / α) := by
      dsimp [c]; field_simp [hα.ne']
    have hpow_cast : (((S * Nr : ℕ) : ℝ) - 1) = ((S * Nr - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hM_pos, Nat.cast_one]
    have hcT_eq : c * T = 2 * ((Nr : ℝ) * T / α) := by dsimp [c]; ring
    rw [hhalfT, hexpT, hGamma, Real.rpow_natCast, hpow_cast, Real.rpow_natCast, hcT_eq, mul_pow]
    ring
  change mmvFalseAlarmIntegral N Nr S α = 1 - ∫ x in Set.Ioi (0 : ℝ), f x
  rw [hint_x, hcongr, integral_const_mul, ← mul_assoc, mmvFalseAlarmIntegral_def]; congr 2
  have h2M_pow : (2 : ℝ) ^ (S * Nr) = 2 * (2 : ℝ) ^ (S * Nr - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hM_pos, pow_succ']
  have hfac_ne : (((S * Nr - 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2pow_ne : (2 : ℝ) ^ (S * Nr - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  dsimp [c]; rw [one_div, inv_pow, h2M_pow]; field_simp [hα.ne', hNr_pos.ne', hfac_ne, h2pow_ne]

/-- Probabilistic derivation of the MMV false alarm probability: under $N > 0$ independent
$\chi^2(2S)$ test-cell sums and an independent $\chi^2(2 S N_r)$ reference-window sum $\bar{T}$,
the probability $\mathbb{P}(\bar{T} \frac{\alpha}{N_r} \le \max_i Z_i)$ equals
`mmvFalseAlarmIntegral N Nr S α`. -/
theorem mmvFalseAlarmProb_eq_mmvFalseAlarmIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N Nr S : ℕ} (hN : 0 < N) (hNr : 0 < Nr) (hS : 0 < S) {α : ℝ} (hα : 0 < α)
    {Z : Fin N → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ i, HasLaw (Z i) (chiSquaredMeasure ((2 * S : ℕ) : ℝ)) P)
    {TBar : Ω → ℝ} (hT_law : HasLaw TBar (chiSquaredMeasure ((2 * (S * Nr) : ℕ) : ℝ)) P)
    (hZT : IndepFun (fun ω i ↦ Z i ω) TBar P) :
    P.real {ω | TBar ω * (α / Nr) ≤
        Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ Z i ω)} =
      mmvFalseAlarmIntegral N Nr S α := by
  have _ : IsProbabilityMeasure P := hZ_indep.isProbabilityMeasure
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let μZ : Measure ℝ := chiSquaredMeasure ((2 * S : ℕ) : ℝ)
  let μT : Measure ℝ := chiSquaredMeasure ((2 * (S * Nr) : ℕ) : ℝ)
  have h2S_pos : (0 : ℝ) < ((2 * S : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have _ : IsProbabilityMeasure μZ := isProbabilityMeasure_chiSquaredMeasure h2S_pos.le
  have _ : IsProbabilityMeasure μT := isProbabilityMeasure_chiSquaredMeasure
    (Nat.cast_pos.mpr (Nat.mul_pos zero_lt_two (Nat.mul_pos hS hNr))).le
  have _ : NullSingletonClass μZ := nullSingletonClass_chiSquaredMeasure h2S_pos
  let fZ : (Fin N → ℝ) → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ z i)
  have hfZ : Measurable fZ := by
    have h := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin N)))
      Finset.univ_nonempty fun i _ ↦ (measurable_pi_apply i : Measurable (fun z : Fin N → ℝ ↦ z i))
    convert h using 1; ext z; simp [fZ]
  let M : Ω → ℝ := fun ω ↦ fZ (fun i ↦ Z i ω)
  let μM : Measure ℝ := (Measure.pi (α := fun _ : Fin N ↦ ℝ) fun _ ↦ μZ).map fZ
  have hM_law : HasLaw M μM P := (hasLaw_map (hfZ.aemeasurable
    (μ := Measure.pi (α := fun _ : Fin N ↦ ℝ) fun _ ↦ μZ))).comp (hZ_indep.hasLaw_pi hZ_law)
  have _ : IsProbabilityMeasure μM := hM_law.isProbabilityMeasure_iff.mp ‹_›
  have hprod := (hZT.symm.comp measurable_id hfZ).hasLaw_prod hT_law hM_law
  have hs_meas : MeasurableSet {p : ℝ × ℝ | p.1 * (α / Nr) ≤ p.2} :=
    measurableSet_le (measurable_fst.mul_const _) measurable_snd
  change P.real {ω | (TBar ω, M ω).1 * (α / Nr) ≤ (TBar ω, M ω).2} = _
  rw [hprod.measureReal_eq hs_meas, measureReal_def, Measure.prod_apply hs_meas]
  have hμM_Ici : ∀ u : ℝ, μM (Set.Ici u) = ENNReal.ofReal (1 - (cdf μZ u) ^ N) := by
    intro u
    have hpre_lt : fZ ⁻¹' Set.Iio u = Set.pi Set.univ (fun _ : Fin N ↦ Set.Iio u) := by
      ext z; simp [fZ, Finset.sup'_lt_iff]
    have hIio : μM (Set.Iio u) = (μZ (Set.Iio u)) ^ N := by
      rw [Measure.map_apply hfZ measurableSet_Iio, hpre_lt, Measure.pi_pi]; simp
    have hnull : μZ (Set.Iio u) = μZ (Set.Iic u) := by
      rw [← Set.Iic_sdiff_right, measure_sdiff_null (measure_singleton u)]
    have hcdf : μZ (Set.Iic u) = ENNReal.ofReal (cdf μZ u) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, ← cdf_eq_real]
    rw [← Set.compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ,
      hIio, hnull, hcdf, ← ENNReal.ofReal_pow (cdf_nonneg μZ u), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (pow_nonneg (cdf_nonneg μZ u) N)]
  have hcdf_int : Integrable (fun t ↦ (cdf μZ (t * (α / Nr))) ^ N) μT :=
    Integrable.of_bound (((cdf μZ).mono.measurable.comp
      (measurable_id.mul_const _)).pow_const N).aestronglyMeasurable 1 (ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (cdf_nonneg μZ _) N)]
      exact pow_le_one₀ (cdf_nonneg μZ _) (cdf_le_one μZ _))
  let g : ℝ → ℝ := fun t ↦ 1 - (cdf μZ (t * (α / Nr))) ^ N
  have hg_nn : ∀ t, 0 ≤ g t := fun t ↦
    sub_nonneg.mpr (pow_le_one₀ (cdf_nonneg μZ _) (cdf_le_one μZ _))
  have hg_int : Integrable g μT := (integrable_const (1 : ℝ)).sub hcdf_int
  have hlint : ∫⁻ t, μM (Prod.mk t ⁻¹' {p : ℝ × ℝ | p.1 * (α / Nr) ≤ p.2}) ∂μT =
      ∫⁻ t, ENNReal.ofReal (g t) ∂μT := lintegral_congr fun t ↦ by
    have hmk : Prod.mk t ⁻¹' {p : ℝ × ℝ | p.1 * (α / Nr) ≤ p.2} = Set.Ici (t * (α / Nr)) := rfl
    rw [hmk, hμM_Ici]
  rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn),
    ENNReal.toReal_ofReal (integral_nonneg hg_nn)]
  dsimp [g]; rw [integral_sub (integrable_const (1 : ℝ)) hcdf_int, integral_const, smul_eq_mul,
    probReal_univ, one_mul]
  exact (mmvFalseAlarmIntegral_eq_expectation hNr hS hα).symm

private lemma iIndepFun_uncurry_of_rows
    {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Finite ι] [Finite κ]
    {α : ι → Type*} {mα : ∀ i, MeasurableSpace (α i)}
    {Y : ∀ i, Ω → α i} (hY_indep : iIndepFun Y P)
    {g : ∀ i, α i → κ → ℝ} (hg_meas : ∀ i k, Measurable (fun a ↦ g i a k))
    (hg_indep : ∀ i, iIndepFun (fun k ω ↦ g i (Y i ω) k) P) :
    iIndepFun (fun (p : ι × κ) ω ↦ g p.1 (Y p.1 ω) p.2) P := by
  have _ := Fintype.ofFinite ι; have _ := Fintype.ofFinite κ
  have _ : IsProbabilityMeasure P := hY_indep.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro T sets hsets; classical
  let sets' : ι → κ → Set ℝ := fun i k ↦ if (i, k) ∈ T then sets (i, k) else Set.univ
  have hsets'_meas : ∀ i k, MeasurableSet (sets' i k) := fun i k ↦ by
    dsimp [sets']; split_ifs with h
    · exact hsets (i, k) h
    · exact MeasurableSet.univ
  let B : (i : ι) → Set (α i) := fun i ↦ ⋂ k : κ, (fun a ↦ g i a k) ⁻¹' sets' i k
  have hB_meas : ∀ i ∈ (Finset.univ : Finset ι), MeasurableSet (B i) := fun i _ ↦
    MeasurableSet.iInter fun k ↦ hg_meas i k (hsets'_meas i k)
  have hinter_eq : (⋂ p ∈ T, (fun ω ↦ g p.1 (Y p.1 ω) p.2) ⁻¹' sets p) =
      ⋂ i ∈ (Finset.univ : Finset ι), Y i ⁻¹' B i := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Finset.mem_univ, true_implies, B, sets']
    refine ⟨fun h i k ↦ ?_, fun h ⟨i, k⟩ hik ↦ by simpa [hik] using h i k⟩
    split_ifs with hik
    · exact h (i, k) hik
    · exact Set.mem_univ _
  rw [hinter_eq, hY_indep.measure_inter_preimage_eq_mul Finset.univ hB_meas]
  have hrow_eq (i : ι) :
      P (Y i ⁻¹' B i) = ∏ k : κ, P ((fun ω ↦ g i (Y i ω) k) ⁻¹' sets' i k) := by
    have hpre : Y i ⁻¹' B i =
        ⋂ k ∈ (Finset.univ : Finset κ), (fun ω ↦ g i (Y i ω) k) ⁻¹' sets' i k := by ext ω; simp [B]
    rw [hpre, (hg_indep i).measure_inter_preimage_eq_mul Finset.univ (fun k _ ↦ hsets'_meas i k)]
  simp_rw [hrow_eq]; rw [← Fintype.prod_prod_type (f := fun p : ι × κ ↦
    P ((fun ω ↦ g p.1 (Y p.1 ω) p.2) ⁻¹' sets' p.1 p.2))]
  have hprod_eq : (∏ p : ι × κ, P ((fun ω ↦ g p.1 (Y p.1 ω) p.2) ⁻¹' sets' p.1 p.2)) =
      ∏ p : ι × κ, if p ∈ T then P ((fun ω ↦ g p.1 (Y p.1 ω) p.2) ⁻¹' sets p) else 1 :=
    Finset.prod_congr rfl fun p _ ↦ by dsimp [sets']; split_ifs <;> simp
  rw [hprod_eq, Finset.prod_ite_mem, Finset.univ_inter]

private lemma iIndepFun_finset_sum_of_pairwiseDisjoint
    {Ω κ η : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : κ → Ω → ℝ} (hX_indep : iIndepFun X P) (hX_meas : ∀ k, Measurable (X k))
    {F : η → Finset κ} (hF : Pairwise fun i j ↦ Disjoint (F i) (F j)) :
    iIndepFun (fun j ω ↦ ∑ k ∈ F j, X k ω) P := by
  classical
  have _ : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro J
  induction J using Finset.induction_on with
  | empty => simp
  | insert j₀ J hj₀ ih =>
      intro sets hsets; rw [Finset.set_biInter_insert, Finset.prod_insert hj₀]
      have hdisj : Disjoint (F j₀) (J.biUnion F) := by
        rw [Finset.disjoint_biUnion_right]; intro j hj; exact hF (ne_of_mem_of_not_mem hj hj₀).symm
      have hind := hX_indep.indepFun_finset (F j₀) (J.biUnion F) hdisj hX_meas
      let f₁ : (F j₀ → ℝ) → ℝ := fun u ↦ ∑ k : F j₀, u k
      let f₂ : (J.biUnion F → ℝ) → (J → ℝ) := fun v j ↦
        ∑ k : F j, v ⟨k.1, Finset.mem_biUnion.mpr ⟨j, j.2, k.2⟩⟩
      have hind_comp := hind.comp (by fun_prop : Measurable f₁) (by fun_prop : Measurable f₂)
      have hf₁_eq : f₁ ∘ (fun ω (k : F j₀) ↦ X k ω) = fun ω ↦ ∑ k ∈ F j₀, X k ω := by
        ext ω; exact Finset.sum_attach (F j₀) (fun k ↦ X k ω)
      have hf₂_eq : f₂ ∘ (fun ω (k : J.biUnion F) ↦ X k ω) =
          fun ω (j : J) ↦ ∑ k ∈ F j, X k ω := by
        ext ω j; exact Finset.sum_attach (F j.1) (fun k ↦ X k ω)
      rw [hf₁_eq, hf₂_eq] at hind_comp
      let Tset : Set (J → ℝ) := {v | ∀ j : J, v j ∈ sets j.1}
      have hTset_meas : MeasurableSet Tset := by
        rw [show Tset = ⋂ j : J, (fun v : J → ℝ ↦ v j) ⁻¹' sets j.1 by ext v; simp [Tset]]
        exact MeasurableSet.iInter fun j ↦
          (measurable_pi_apply j) (hsets j.1 (Finset.mem_insert_of_mem j.2))
      have hpre_T : (fun ω (j : J) ↦ ∑ k ∈ F j, X k ω) ⁻¹' Tset =
          ⋂ j ∈ J, (fun ω ↦ ∑ k ∈ F j, X k ω) ⁻¹' sets j := by ext ω; simp [Tset]
      have hmul := hind_comp.measure_inter_preimage_eq_mul (sets j₀) Tset
        (hsets j₀ (Finset.mem_insert_self j₀ J)) hTset_meas
      rw [hpre_T] at hmul; rw [hmul, ih (fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj))]

private lemma iIndepFun_mmvGrid_of_awgn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℕ} {N : Fin D → ℕ}
    {S : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    {Y : Fin S → Ω → (∀ d : Fin D, Fin (N d)) → ℂ}
    (hY_indep : iIndepFun Y P)
    (hY_law : ∀ s, HasLaw (Y s) (awgnTensorMeasure D N σSq) P) :
    let Y' : Fin S → Ω → (∀ d : Fin D, Fin (N d)) → ℂ :=
      fun s ↦ (hY_law s).aemeasurable.mk (Y s)
    (∀ s, Y s =ᵐ[P] Y' s) ∧
      iIndepFun (fun (p : Fin S × (∀ d : Fin D, Fin (N d))) ω ↦
        (2 / σSq) * ‖normalizedDFT N (WithLp.toLp 2 (Y' p.1 ω)) p.2‖ ^ 2) P := by
  intro Y'
  have hY'_ae : ∀ s, Y s =ᵐ[P] Y' s := fun s ↦ (hY_law s).aemeasurable.ae_eq_mk
  have hY'_indep : iIndepFun Y' P := (iIndepFun_congr hY'_ae).mp hY_indep
  have hY'_law : ∀ s, HasLaw (Y' s) (awgnTensorMeasure D N σSq) P := fun s ↦
    (hY_law s).congr (hY'_ae s).symm
  refine ⟨hY'_ae, iIndepFun_uncurry_of_rows hY'_indep
    (fun _ n ↦ (measurable_normSq_normalizedDFT_fun N n).const_mul (2 / σSq))
    (fun s ↦ (iIndepFun_normSq_normalizedDFT_of_awgn hσ.le (hY'_law s)).comp
      (fun _ x ↦ (2 / σSq) * x) (fun _ ↦ by fun_prop))⟩

private lemma mmvFalseAlarmProb_awgn_subset
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℕ} {N : Fin D → ℕ}
    {S Nr : ℕ} (hS : 0 < S) (hNr : 0 < Nr)
    {testSet : Finset (∀ d : Fin D, Fin (N d))} (htest : testSet.Nonempty)
    {σSq α : ℝ} (hσ : 0 < σSq) (hα : 0 < α)
    {Y : Fin S → Ω → (∀ d : Fin D, Fin (N d)) → ℂ}
    (hY_indep : iIndepFun Y P)
    (hY_law : ∀ s, HasLaw (Y s) (awgnTensorMeasure D N σSq) P)
    {TBar : Ω → ℝ} (hT_law : HasLaw TBar (chiSquaredMeasure ((2 * (S * Nr) : ℕ) : ℝ)) P)
    (hZT : IndepFun (fun ω (n : testSet) ↦
      mmvNormalizedBinPower N S (fun s ↦ WithLp.toLp 2 (Y s ω)) σSq n.1) TBar P) :
    P.real {ω | TBar ω * (α / Nr) ≤
        testSet.sup' htest
          (fun n ↦ mmvNormalizedBinPower N S (fun s ↦ WithLp.toLp 2 (Y s ω)) σSq n)} =
      mmvFalseAlarmIntegral testSet.card Nr S α := by
  classical
  let ι := ∀ d : Fin D, Fin (N d); let Ntest : ℕ := testSet.card
  have hNtest_pos : 0 < Ntest := Finset.Nonempty.card_pos htest
  let eTest : testSet ≃ Fin Ntest :=
    (Fintype.equivFin testSet).trans (finCongr (Fintype.card_coe _))
  let Y' : Fin S → Ω → ι → ℂ := fun s ↦ (hY_law s).aemeasurable.mk (Y s)
  obtain ⟨hY'_ae, hgrid_indep⟩ := iIndepFun_mmvGrid_of_awgn hσ hY_indep hY_law
  have hY'_meas : ∀ s, Measurable (Y' s) := fun s ↦ (hY_law s).aemeasurable.measurable_mk
  have hY'_indep : iIndepFun Y' P := (iIndepFun_congr hY'_ae).mp hY_indep
  have hY'_law : ∀ s, HasLaw (Y' s) (awgnTensorMeasure D N σSq) P := fun s ↦
    (hY_law s).congr (hY'_ae s).symm
  let g : (ι → ℂ) → ι → ℝ := fun y n ↦ (2 / σSq) * ‖normalizedDFT N (WithLp.toLp 2 y) n‖ ^ 2
  let F : Fin Ntest → Finset (Fin S × ι) := fun i ↦ Finset.univ ×ˢ {(eTest.symm i).1}
  have hgrid_meas : ∀ p : Fin S × ι, Measurable (fun ω ↦ g (Y' p.1 ω) p.2) := fun p ↦
    ((measurable_normSq_normalizedDFT_fun N p.2).const_mul (2 / σSq)).comp
      ((hY_law p.1).aemeasurable.measurable_mk)
  let Z' : Fin Ntest → Ω → ℝ := fun i ω ↦ ∑ p ∈ F i, g (Y' p.1 ω) p.2
  have hZ'_indep : iIndepFun Z' P :=
    iIndepFun_finset_sum_of_pairwiseDisjoint hgrid_indep hgrid_meas fun i j hij ↦ by
      simp only [F, Finset.disjoint_product, Finset.disjoint_singleton]
      exact Or.inr (Subtype.val_injective.ne (eTest.symm.injective.ne hij))
  have hZ'_eq : ∀ i ω, Z' i ω =
      mmvNormalizedBinPower N S (fun s ↦ WithLp.toLp 2 (Y' s ω)) σSq (eTest.symm i).1 := by
    intro i ω; dsimp [Z', F]
    rw [Finset.sum_product_right, Finset.sum_singleton, mmvNormalizedBinPower_def, ← Finset.mul_sum]
    dsimp [g]; ring
  have hZ'_law : ∀ i : Fin Ntest, HasLaw (Z' i) (chiSquaredMeasure ((2 * S : ℕ) : ℝ)) P := fun i ↦
    (hasLaw_mmvNormalizedBinPower_of_awgn hS hσ hY'_indep hY'_law (eTest.symm i).1).congr
      (ae_of_all _ fun ω ↦ hZ'_eq i ω)
  have hZT' : IndepFun (fun ω i ↦ Z' i ω) TBar P := by
    let ψ : (testSet → ℝ) → (Fin Ntest → ℝ) := fun f i ↦ f (eTest.symm i)
    refine (hZT.comp (by fun_prop : Measurable ψ) measurable_id).congr
      ?_ Filter.EventuallyEq.rfl
    filter_upwards [ae_all_iff.mpr hY'_ae] with ω hω
    ext i; rw [Function.comp_apply, hZ'_eq]; dsimp [ψ]
    congr 1; exact funext fun s ↦ congrArg (WithLp.toLp 2) (hω s)
  have hae_set :
      {ω | TBar ω * (α / Nr) ≤
        testSet.sup' htest
          (fun n ↦ mmvNormalizedBinPower N S (fun s ↦ WithLp.toLp 2 (Y s ω)) σSq n)} =ᵐ[P]
      {ω | TBar ω * (α / Nr) ≤
        Finset.univ.sup' ⟨⟨0, hNtest_pos⟩, Finset.mem_univ _⟩ (fun i ↦ Z' i ω)} := by
    filter_upwards [ae_all_iff.mpr hY'_ae] with ω hω
    have hsup_eq : testSet.sup' htest
          (fun n ↦ mmvNormalizedBinPower N S (fun s ↦ WithLp.toLp 2 (Y s ω)) σSq n) =
        Finset.univ.sup' ⟨⟨0, hNtest_pos⟩, Finset.mem_univ _⟩ (fun i ↦ Z' i ω) := by
      rw [show (fun s ↦ WithLp.toLp 2 (Y s ω)) = fun s ↦ WithLp.toLp 2 (Y' s ω) from
        funext fun s ↦ congrArg (WithLp.toLp 2) (hω s)]
      refine le_antisymm (Finset.sup'_le htest _ fun n hn ↦ ?_)
        (Finset.sup'_le ⟨⟨0, hNtest_pos⟩, Finset.mem_univ _⟩ _ fun i _ ↦ ?_)
      · simpa [hZ'_eq] using Finset.le_sup' (fun i ↦ Z' i ω) (Finset.mem_univ (eTest ⟨n, hn⟩))
      · rw [hZ'_eq]; exact Finset.le_sup'
          (fun n ↦ mmvNormalizedBinPower N S (fun s ↦ WithLp.toLp 2 (Y' s ω)) σSq n)
          (eTest.symm i).2
    simp only [hsup_eq]
  rw [measureReal_congr hae_set]
  exact mmvFalseAlarmProb_eq_mmvFalseAlarmIntegral hNtest_pos hNr hS hα
    hZ'_indep hZ'_law hT_law hZT'

/-- Snapshot-level MMV false alarm probability identity: under $S > 0$ independent complex AWGN
snapshots $\mathcal{Y}(s) \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$ and $S N_r > 0$
independent $\mathrm{Exp}(1/\sigma^2)$ reference-cell powers $W$, the false alarm probability over
all $N = \prod_{d=0}^{D-1} N_d$ DFT cells equals `mmvFalseAlarmIntegral (∏ d, N d) Nr S α`. -/
theorem mmvFalseAlarmProb_awgn_eq_mmvFalseAlarmIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℕ} {N : Fin D → ℕ} [∀ d, NeZero (N d)]
    {S Nr : ℕ} (hS : 0 < S) (hNr : 0 < Nr) {σSq α : ℝ} (hσ : 0 < σSq) (hα : 0 < α)
    {Y : Fin S → Ω → (∀ d : Fin D, Fin (N d)) → ℂ}
    (hY_indep : iIndepFun Y P)
    (hY_law : ∀ s, HasLaw (Y s) (awgnTensorMeasure D N σSq) P)
    {W : Fin S × Fin Nr → Ω → ℝ}
    (hW_indep : iIndepFun W P)
    (hW_law : ∀ p, HasLaw (W p) (expMeasure (1 / σSq)) P)
    (hYW : IndepFun (fun ω s ↦ Y s ω) (fun ω p ↦ W p ω) P) :
    P.real {ω | ((∑ p : Fin S × Fin Nr, W p ω) / (σSq / 2)) * (α / Nr) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun n ↦ mmvNormalizedBinPower N S (fun s ↦ WithLp.toLp 2 (Y s ω)) σSq n)} =
      mmvFalseAlarmIntegral (∏ d : Fin D, N d) Nr S α := by
  let ι := ∀ d : Fin D, Fin (N d); let U_univ : Finset ι := Finset.univ
  let TBar : Ω → ℝ := fun ω ↦ (∑ p : Fin S × Fin Nr, W p ω) / (σSq / 2)
  have hT_law : HasLaw TBar (chiSquaredMeasure ((2 * (S * Nr) : ℕ) : ℝ)) P :=
    hasLaw_mmvNormalizedRefSum_of_exp hS hNr hσ hW_indep hW_law
  let fY : (Fin S → ι → ℂ) → (U_univ → ℝ) := fun y n ↦
    (∑ s : Fin S, ‖normalizedDFT N (WithLp.toLp 2 (y s)) n.1‖ ^ 2) / (σSq / 2)
  let fW : (Fin S × Fin Nr → ℝ) → ℝ := fun w ↦ (∑ p : Fin S × Fin Nr, w p) / (σSq / 2)
  have hfY : Measurable fY := measurable_pi_iff.mpr fun n ↦
    (Finset.measurable_sum Finset.univ fun s _ ↦
      (measurable_normSq_normalizedDFT_fun N n.1).comp (measurable_pi_apply s)).div_const _
  have hZT : IndepFun (fun ω (n : U_univ) ↦
      mmvNormalizedBinPower N S (fun s ↦ WithLp.toLp 2 (Y s ω)) σSq n.1) TBar P :=
    hYW.comp hfY (by fun_prop : Measurable fW)
  simpa [U_univ, Finset.card_univ, Fintype.card_pi] using
    mmvFalseAlarmProb_awgn_subset hS hNr Finset.univ_nonempty hσ hα hY_indep hY_law hT_law hZT

/-- Pure-AWGN snapshot-level MMV false alarm probability identity on disjoint test-cell and
reference-cell subsets `testSet` and `refSet` across $S > 0$ independent complex AWGN snapshots. -/
theorem mmvFalseAlarmProb_awgn_disjoint_eq_mmvFalseAlarmIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : ℕ} {N : Fin D → ℕ}
    {S : ℕ} (hS : 0 < S)
    {testSet refSet : Finset (∀ d : Fin D, Fin (N d))}
    (htest : testSet.Nonempty) (href : refSet.Nonempty) (hdisj : Disjoint testSet refSet)
    {σSq α : ℝ} (hσ : 0 < σSq) (hα : 0 < α)
    {Y : Fin S → Ω → (∀ d : Fin D, Fin (N d)) → ℂ}
    (hY_indep : iIndepFun Y P)
    (hY_law : ∀ s, HasLaw (Y s) (awgnTensorMeasure D N σSq) P) :
    P.real {ω | ((∑ s : Fin S, ∑ n ∈ refSet,
          ‖normalizedDFT N (WithLp.toLp 2 (Y s ω)) n‖ ^ 2) / (σSq / 2)) *
          (α / (refSet.card : ℝ)) ≤
        testSet.sup' htest
          (fun n ↦ mmvNormalizedBinPower N S (fun s ↦ WithLp.toLp 2 (Y s ω)) σSq n)} =
      mmvFalseAlarmIntegral testSet.card refSet.card S α := by
  classical
  let ι := ∀ d : Fin D, Fin (N d); let Nr : ℕ := refSet.card
  have hNr_pos : 0 < Nr := Finset.Nonempty.card_pos href
  let Y' : Fin S → Ω → ι → ℂ := fun s ↦ (hY_law s).aemeasurable.mk (Y s)
  obtain ⟨hY'_ae, hgrid_indep⟩ := iIndepFun_mmvGrid_of_awgn hσ hY_indep hY_law
  have hY'_meas : ∀ s, Measurable (Y' s) := fun s ↦ (hY_law s).aemeasurable.measurable_mk
  have hY'_law : ∀ s, HasLaw (Y' s) (awgnTensorMeasure D N σSq) P := fun s ↦
    (hY_law s).congr (hY'_ae s).symm
  let g : (ι → ℂ) → ι → ℝ := fun y n ↦ (2 / σSq) * ‖normalizedDFT N (WithLp.toLp 2 y) n‖ ^ 2
  have hgrid_meas : ∀ p : Fin S × ι, Measurable (fun ω ↦ g (Y' p.1 ω) p.2) :=
    fun p ↦ ((measurable_normSq_normalizedDFT_fun N p.2).const_mul (2 / σSq)).comp (hY'_meas p.1)
  let F : (testSet ⊕ Unit) → Finset (Fin S × ι) := fun
    | Sum.inl n => Finset.univ ×ˢ {n.1}
    | Sum.inr () => Finset.univ ×ˢ refSet
  have hF_disj : Pairwise fun a b ↦ Disjoint (F a) (F b) := by
    intro a b hab; rcases a with n₁ | ⟨⟩ <;> rcases b with n₂ | ⟨⟩
    · simp only [F, Finset.disjoint_product, Finset.disjoint_singleton]
      exact Or.inr (Subtype.val_injective.ne (by simpa using hab))
    · simp only [F, Finset.disjoint_product, Finset.disjoint_singleton_left]
      exact Or.inr (Finset.disjoint_left.mp hdisj n₁.2)
    · simp only [F, Finset.disjoint_product, Finset.disjoint_singleton_right]
      exact Or.inr (Finset.disjoint_left.mp hdisj n₂.2)
    · exact absurd rfl hab
  let U : (testSet ⊕ Unit) → Ω → ℝ := fun k ω ↦ ∑ p ∈ F k, g (Y' p.1 ω) p.2
  have hU_meas : ∀ k, Measurable (U k) := fun k ↦ Finset.measurable_sum (F k) fun p _ ↦ hgrid_meas p
  have hU_indep : iIndepFun U P :=
    iIndepFun_finset_sum_of_pairwiseDisjoint hgrid_indep hgrid_meas hF_disj
  let TBar' : Ω → ℝ := U (Sum.inr ())
  have hT'_law : HasLaw TBar' (chiSquaredMeasure ((2 * (S * Nr) : ℕ) : ℝ)) P := by
    let _ : Nonempty (Fin S) := ⟨⟨0, hS⟩⟩
    let E : (Fin S × ι) → Ω → ℝ := fun p ω ↦ ‖normalizedDFT N (WithLp.toLp 2 (Y' p.1 ω)) p.2‖ ^ 2
    have hE_indep : iIndepFun E P := iIndepFun_uncurry_of_rows
      ((iIndepFun_congr hY'_ae).mp hY_indep) (fun _ n ↦ measurable_normSq_normalizedDFT_fun N n)
      (fun s ↦ iIndepFun_normSq_normalizedDFT_of_awgn hσ.le (hY'_law s))
    have hE_law : ∀ p ∈ (Finset.univ ×ˢ refSet : Finset (Fin S × ι)),
        HasLaw (E p) (expMeasure (1 / σSq)) P := fun p _ ↦ by
      have h := hasLaw_normSq_normalizedDFT_of_awgn hσ.le (hY'_law p.1) p.2
      rwa [show (expMeasure 1).map (fun x ↦ σSq * x) = expMeasure (1 / σSq) from
        expMeasure_map_const_mul hσ] at h
    have hsum := hasLaw_sum_two_div_sigma_of_exp (Finset.univ_nonempty.product href)
      hσ hE_indep hE_law
    have hfun : (fun ω ↦ (∑ p ∈ Finset.univ ×ˢ refSet, E p ω) / (σSq / 2)) = TBar' := by
      ext ω; dsimp [TBar', U, F]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; dsimp [E, g]; ring
    rw [hfun, show (Finset.univ ×ˢ refSet : Finset (Fin S × ι)).card = S * Nr by
      simp [Finset.card_product, Nr]] at hsum; exact hsum
  have hZT' : IndepFun (fun ω (n : testSet) ↦
      mmvNormalizedBinPower N S (fun s ↦ WithLp.toLp 2 (Y s ω)) σSq n.1) TBar' P := by
    let S₁ : Finset (testSet ⊕ Unit) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let S₂ : Finset (testSet ⊕ Unit) := {Sum.inr ()}
    let g₁ : Ω → (S₁ → ℝ) := fun ω k ↦ U k.1 ω; let g₂ : Ω → (S₂ → ℝ) := fun ω k ↦ U k.1 ω
    have hind : IndepFun g₁ g₂ P := hU_indep.indepFun_finset S₁ S₂ (by simp [S₁, S₂]) hU_meas
    let f₁ : (S₁ → ℝ) → (testSet → ℝ) := fun f n ↦ f ⟨Sum.inl n, by simp [S₁]⟩
    let f₂ : (S₂ → ℝ) → ℝ := fun f ↦ f ⟨Sum.inr (), by simp [S₂]⟩
    refine (hind.comp (by fun_prop : Measurable f₁) (by fun_prop : Measurable f₂)).congr
      ?_ Filter.EventuallyEq.rfl
    filter_upwards [ae_all_iff.mpr hY'_ae] with ω hω
    ext n; dsimp [f₁, g₁, U, F]
    rw [Finset.sum_product_right, Finset.sum_singleton, mmvNormalizedBinPower_def, ← Finset.mul_sum]
    simp_rw [hω]; dsimp [g]; ring
  have hae_set :
      {ω | ((∑ s : Fin S, ∑ n ∈ refSet,
          ‖normalizedDFT N (WithLp.toLp 2 (Y s ω)) n‖ ^ 2) / (σSq / 2)) *
          (α / (refSet.card : ℝ)) ≤
        testSet.sup' htest
          (fun n ↦ mmvNormalizedBinPower N S (fun s ↦ WithLp.toLp 2 (Y s ω)) σSq n)} =ᵐ[P]
      {ω | TBar' ω * (α / Nr) ≤
        testSet.sup' htest
          (fun n ↦ mmvNormalizedBinPower N S (fun s ↦ WithLp.toLp 2 (Y s ω)) σSq n)} := by
    filter_upwards [ae_all_iff.mpr hY'_ae] with ω hω
    have hT_val : ((∑ s : Fin S, ∑ n ∈ refSet,
        ‖normalizedDFT N (WithLp.toLp 2 (Y s ω)) n‖ ^ 2) / (σSq / 2)) = TBar' ω := by
      simp_rw [hω]; dsimp [TBar', U, F]; rw [Finset.sum_product, Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ ↦ ?_; dsimp [g]; ring
    simp only [hT_val, Nr]
  rw [measureReal_congr hae_set]
  exact mmvFalseAlarmProb_awgn_subset hS hNr_pos htest hσ hα hY_indep hY_law hT'_law hZT'

/-- Single-snapshot reduction ($S = 1$): `mmvFalseAlarmIntegral N Nr 1 α` equals the SMV
CA-CFAR false alarm integral `caFalseAlarmIntegral N Nr α` whenever $N_r > 0$ and $\alpha > 0$. -/
theorem mmvFalseAlarmIntegral_one_snapshot (N : ℕ) {Nr : ℕ} (hNr : 0 < Nr)
    {α : ℝ} (hα : 0 < α) :
    mmvFalseAlarmIntegral N Nr 1 α = caFalseAlarmIntegral N Nr α := by
  rw [mmvFalseAlarmIntegral_def, caFalseAlarmIntegral_def]; congr 1
  have hNr_pos : (0 : ℝ) < Nr := Nat.cast_pos.mpr hNr
  let c : ℝ := α / Nr
  have hc_pos : 0 < c := div_pos hα hNr_pos
  let f : ℝ → ℝ := fun T ↦
    (1 - Real.exp (-T) * ∑ s ∈ Finset.range 1, T ^ s / (s ! : ℝ)) ^ N *
      Real.exp (-((Nr : ℝ) * T / α)) * ((Nr : ℝ) * T / α) ^ (1 * Nr - 1)
  have hint_eq : (∫ T in Set.Ioi (0 : ℝ), f T) = (α / Nr) * ∫ x in Set.Ioi (0 : ℝ), f (c * x) := by
    have hchg := integral_comp_mul_left_Ioi' f 0 hc_pos
    rw [mul_zero, smul_eq_mul] at hchg; exact hchg.symm
  have hcongr : (∫ x in Set.Ioi (0 : ℝ), f (c * x)) =
      ∫ x in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-(α / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_; dsimp [f, c]
    have hx_eq : (Nr : ℝ) * (α / (Nr : ℝ) * x) / α = x := by
      field_simp [hNr_pos.ne', hα.ne']
    have hexp_eq : -(α / (Nr : ℝ) * x) = -(α / (Nr : ℝ)) * x := by ring
    rw [Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
      one_mul, hx_eq, hexp_eq]; ring
  change (Nr : ℝ) / (α * ((1 * Nr - 1)! : ℝ)) * ∫ T in Set.Ioi (0 : ℝ), f T =
    ((Nr - 1)! : ℝ)⁻¹ * ∫ x in Set.Ioi (0 : ℝ),
      (1 - Real.exp (-(α / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x)
  rw [hint_eq, hcongr, one_mul, ← mul_assoc]; congr 1
  field_simp [hNr_pos.ne', hα.ne',
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : (((Nr - 1)! : ℕ) : ℝ) ≠ 0)]

/-- Nonnegativity of `mmvFalseAlarmIntegral N Nr S α` for $N_r > 0$, $S > 0$, and $\alpha \ge 0$. -/
theorem mmvFalseAlarmIntegral_nonneg (N : ℕ) {Nr S : ℕ} (hNr : 0 < Nr) (hS : 0 < S)
    {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ mmvFalseAlarmIntegral N Nr S α := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp [mmvFalseAlarmIntegral_def]
  · rw [mmvFalseAlarmIntegral_eq_expectation hNr hS hα_pos, sub_nonneg]
    have _ : IsProbabilityMeasure (chiSquaredMeasure ((2 * (S * Nr) : ℕ) : ℝ)) :=
      isProbabilityMeasure_chiSquaredMeasure
        (Nat.cast_pos.mpr (Nat.mul_pos zero_lt_two (Nat.mul_pos hS hNr))).le
    have hle : (∫ x : ℝ, (cdf (chiSquaredMeasure ((2 * S : ℕ) : ℝ)) (x * (α / Nr))) ^ N
          ∂chiSquaredMeasure ((2 * (S * Nr) : ℕ) : ℝ)) ≤
        ∫ _x : ℝ, (1 : ℝ) ∂chiSquaredMeasure ((2 * (S * Nr) : ℕ) : ℝ) :=
      integral_mono_of_nonneg
        (ae_of_all _ fun x ↦ pow_nonneg (cdf_nonneg _ _) N) (integrable_const 1)
        (ae_of_all _ fun x ↦ pow_le_one₀ (cdf_nonneg _ _) (cdf_le_one _ _))
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ,
      ENNReal.toReal_one] at hle; exact hle

/-- Unit upper bound `mmvFalseAlarmIntegral N Nr S α ≤ 1` for $N_r > 0$, $S > 0$, and
$\alpha \ge 0$. -/
theorem mmvFalseAlarmIntegral_le_one (N : ℕ) {Nr S : ℕ} (hNr : 0 < Nr) (hS : 0 < S)
    {α : ℝ} (hα : 0 ≤ α) :
    mmvFalseAlarmIntegral N Nr S α ≤ 1 := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp [mmvFalseAlarmIntegral_def]
  · rw [mmvFalseAlarmIntegral_eq_expectation hNr hS hα_pos, sub_le_self_iff]
    exact integral_nonneg fun x ↦ pow_nonneg (cdf_nonneg _ _) N

end MMVFalseAlarmAnalysis

section CompressiveSetting

/-- Noiseless 1D compressive line spectral measurement vector
$\mathbf{y} = \boldsymbol{\Phi} \left(\sum_{k=0}^{K-1} x_k \mathbf{a}_N(\omega_k)\right) \in
\mathbb{C}^M$ for a compression matrix $\boldsymbol{\Phi} \in \mathbb{C}^{M \times N}$. -/
noncomputable def compressiveLineSpectralVec (M N K : ℕ) (Φ : Matrix (Fin M) (Fin N) ℂ)
    (x : Fin K → ℂ) (ω : Fin K → ℝ) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 (Φ *ᵥ (∑ k : Fin K, x k • steeringVec N (ω k)).ofLp)
theorem compressiveLineSpectralVec_def (M N K : ℕ) (Φ : Matrix (Fin M) (Fin N) ℂ) (x : Fin K → ℂ)
    (ω : Fin K → ℝ) : compressiveLineSpectralVec M N K Φ x ω =
      WithLp.toLp 2 (Φ *ᵥ (∑ k : Fin K, x k • steeringVec N (ω k)).ofLp) := rfl

/-- Generalized compressive steering atom
$\breve{\mathbf{a}}(\omega) = \frac{\boldsymbol{\Phi}\mathbf{a}_N(\omega)}
{\|\boldsymbol{\Phi}\mathbf{a}_N(\omega)\|_2} \in \mathbb{C}^M$ (with totalized value $0$ when
$\boldsymbol{\Phi}\mathbf{a}_N(\omega) = 0$). -/
noncomputable def generalizedAtom (M N : ℕ) (Φ : Matrix (Fin M) (Fin N) ℂ) (ω : ℝ) :
    EuclideanSpace ℂ (Fin M) :=
  ((‖WithLp.toLp 2 (Φ *ᵥ (steeringVec N ω).ofLp)‖⁻¹ : ℝ) : ℂ) •
    WithLp.toLp 2 (Φ *ᵥ (steeringVec N ω).ofLp)
theorem generalizedAtom_def (M N : ℕ) (Φ : Matrix (Fin M) (Fin N) ℂ) (ω : ℝ) :
    generalizedAtom M N Φ ω = ((‖WithLp.toLp 2 (Φ *ᵥ (steeringVec N ω).ofLp)‖⁻¹ : ℝ) : ℂ) •
      WithLp.toLp 2 (Φ *ᵥ (steeringVec N ω).ofLp) := rfl

/-- Generalized compressive amplitude
$\breve{x} = \|\boldsymbol{\Phi}\mathbf{a}_N(\omega)\|_2 x$. -/
noncomputable def generalizedAmp (M N : ℕ) (Φ : Matrix (Fin M) (Fin N) ℂ) (x : ℂ) (ω : ℝ) : ℂ :=
  (‖WithLp.toLp 2 (Φ *ᵥ (steeringVec N ω).ofLp)‖ : ℂ) * x
theorem generalizedAmp_def (M N : ℕ) (Φ : Matrix (Fin M) (Fin N) ℂ) (x : ℂ) (ω : ℝ) :
    generalizedAmp M N Φ x ω = (‖WithLp.toLp 2 (Φ *ᵥ (steeringVec N ω).ofLp)‖ : ℂ) * x := rfl

/-- Every nonvanishing generalized compressive atom has unit Euclidean norm:
$\|\breve{\mathbf{a}}(\omega)\|_2 = 1$. -/
theorem norm_generalizedAtom_eq_one {M N : ℕ} (Φ : Matrix (Fin M) (Fin N) ℂ) (ω : ℝ)
    (hne : WithLp.toLp 2 (Φ *ᵥ (steeringVec N ω).ofLp) ≠ 0) :
    ‖generalizedAtom M N Φ ω‖ = 1 := by
  let v := WithLp.toLp 2 (Φ *ᵥ (steeringVec N ω).ofLp)
  rw [generalizedAtom_def]; change ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

/-- Unconditional unit-ball bound $\|\breve{\mathbf{a}}(\omega)\|_2 \le 1$ on generalized
compressive atoms. -/
theorem norm_generalizedAtom_le_one (M N : ℕ) (Φ : Matrix (Fin M) (Fin N) ℂ) (ω : ℝ) :
    ‖generalizedAtom M N Φ ω‖ ≤ 1 := by
  by_cases hne : WithLp.toLp 2 (Φ *ᵥ (steeringVec N ω).ofLp) = 0
  · simp [generalizedAtom_def, hne]
  · exact (norm_generalizedAtom_eq_one Φ ω hne).le

/-- Exact reparameterization of the compressive line spectral model in terms of generalized atoms
and generalized amplitudes:
$\boldsymbol{\Phi} \left(\sum_{k=0}^{K-1} x_k \mathbf{a}_N(\omega_k)\right) =
\sum_{k=0}^{K-1} \breve{x}_k \breve{\mathbf{a}}(\omega_k)$. -/
theorem compressiveLineSpectralVec_eq_sum_generalizedAtom
    (M N K : ℕ) (Φ : Matrix (Fin M) (Fin N) ℂ) (x : Fin K → ℂ) (ω : Fin K → ℝ) :
    compressiveLineSpectralVec M N K Φ x ω =
      ∑ k : Fin K, generalizedAmp M N Φ (x k) (ω k) • generalizedAtom M N Φ (ω k) := by
  have hofLp : (∑ k : Fin K, x k • steeringVec N (ω k)).ofLp =
      ∑ k : Fin K, x k • (steeringVec N (ω k)).ofLp := by ext n; simp [Finset.sum_apply]
  have hlin : compressiveLineSpectralVec M N K Φ x ω =
      ∑ k : Fin K, x k • WithLp.toLp 2 (Φ *ᵥ (steeringVec N (ω k)).ofLp) := by
    rw [compressiveLineSpectralVec_def, hofLp, Matrix.mulVec_sum]
    ext m; simp [Matrix.mulVec_smul, Finset.sum_apply]
  rw [hlin]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  let v := WithLp.toLp 2 (Φ *ᵥ (steeringVec N (ω k)).ofLp)
  change x k • v = (((‖v‖ : ℝ) : ℂ) * x k) • (((‖v‖⁻¹ : ℝ) : ℂ) • v)
  by_cases hv : v = 0
  · simp [hv]
  · rw [smul_smul]; congr 1; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)]

/-- Compressive residual vector $\mathbf{y}(\mathcal{K}) =
\mathbf{y} - \sum_{(\hat{\breve{x}}, \hat{\omega}) \in \mathcal{K}}
\hat{\breve{x}} \breve{\mathbf{a}}(\hat{\omega})$. -/
noncomputable def compressiveResidual (M N : ℕ) (Φ : Matrix (Fin M) (Fin N) ℂ)
    (y : EuclideanSpace ℂ (Fin M)) (K : List (ℂ × ℝ)) : EuclideanSpace ℂ (Fin M) :=
  y - (K.map fun c ↦ c.1 • generalizedAtom M N Φ c.2).sum
theorem compressiveResidual_def (M N : ℕ) (Φ : Matrix (Fin M) (Fin N) ℂ)
    (y : EuclideanSpace ℂ (Fin M)) (K : List (ℂ × ℝ)) : compressiveResidual M N Φ y K =
      y - (K.map fun c ↦ c.1 • generalizedAtom M N Φ c.2).sum := rfl

/-- Generalized spectrum $\tilde{\mathbf{y}}(\mathcal{K}) \in \mathbb{C}^N$ evaluated on the
1D DFT frequency grid via $\tilde{y}_n(\mathcal{K}) =
\langle \breve{\mathbf{a}}(\bar{\omega}_n), \mathbf{y}(\mathcal{K}) \rangle$. -/
noncomputable def generalizedSpectrum (M N : ℕ) (Φ : Matrix (Fin M) (Fin N) ℂ)
    (y : EuclideanSpace ℂ (Fin M)) (K : List (ℂ × ℝ)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n : Fin N ↦
    inner ℂ (generalizedAtom M N Φ (dftGridFreq N n)) (compressiveResidual M N Φ y K)
theorem generalizedSpectrum_def (M N : ℕ) (Φ : Matrix (Fin M) (Fin N) ℂ)
    (y : EuclideanSpace ℂ (Fin M)) (K : List (ℂ × ℝ)) : generalizedSpectrum M N Φ y K =
      WithLp.toLp 2 fun n : Fin N ↦
        inner ℂ (generalizedAtom M N Φ (dftGridFreq N n)) (compressiveResidual M N Φ y K) := rfl

@[simp, grind =]
theorem generalizedSpectrum_apply (M N : ℕ) (Φ : Matrix (Fin M) (Fin N) ℂ)
    (y : EuclideanSpace ℂ (Fin M)) (K : List (ℂ × ℝ)) (n : Fin N) :
    generalizedSpectrum M N Φ y K n =
      inner ℂ (generalizedAtom M N Φ (dftGridFreq N n)) (compressiveResidual M N Φ y K) := rfl

private lemma list_ofFn_sum {E : Type*} [AddCommMonoid E] {K : ℕ} (f : Fin K → E) :
    (List.ofFn f).sum = ∑ k : Fin K, f k := by
  induction K with
  | zero => simp
  | succ K ih => rw [List.ofFn_succ, List.sum_cons, ih, Fin.sum_univ_succ]

/-- Exact noise recovery of `compressiveResidual` when subtracting the exact generalized
amplitude-frequency components from a noisy compressive measurement. -/
theorem compressiveResidual_exact_recovery (M N K : ℕ) (Φ : Matrix (Fin M) (Fin N) ℂ)
    (x : Fin K → ℂ) (ω : Fin K → ℝ) (ε : EuclideanSpace ℂ (Fin M)) :
    compressiveResidual M N Φ (compressiveLineSpectralVec M N K Φ x ω + ε)
      (List.ofFn fun k : Fin K ↦ (generalizedAmp M N Φ (x k) (ω k), ω k)) = ε := by
  rw [compressiveResidual_def, compressiveLineSpectralVec_eq_sum_generalizedAtom,
    List.map_ofFn, Function.comp_def, list_ofFn_sum]
  abel

/-- Complex linearity of the generalized spectrum under simultaneous scaling of the observation
vector and candidate component amplitudes. -/
theorem generalizedSpectrum_smul (M N : ℕ) (Φ : Matrix (Fin M) (Fin N) ℂ) (c : ℂ)
    (y : EuclideanSpace ℂ (Fin M)) (K : List (ℂ × ℝ)) :
    generalizedSpectrum M N Φ (c • y) (K.map fun p ↦ (c * p.1, p.2)) =
      c • generalizedSpectrum M N Φ y K := by
  have hres : compressiveResidual M N Φ (c • y) (K.map fun p ↦ (c * p.1, p.2)) =
      c • compressiveResidual M N Φ y K := by
    rw [compressiveResidual_def, compressiveResidual_def, List.map_map]
    have hsum : (K.map fun p ↦ (c * p.1) • generalizedAtom M N Φ p.2).sum =
        c • (K.map fun p ↦ p.1 • generalizedAtom M N Φ p.2).sum := by
      induction K with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, smul_add, smul_smul]
    rw [Function.comp_def]; simp only; rw [hsum, smul_sub]
  ext n; rw [generalizedSpectrum_apply, hres, inner_smul_right, PiLp.smul_apply, smul_eq_mul,
    generalizedSpectrum_apply]

end CompressiveSetting

section PerformanceMetricsAndRadar

/-- DFT frequency grid spacing $\Delta_{\mathrm{DFT}} = 2\pi / N$. -/
noncomputable def dftGridSpacing (N : ℕ) : ℝ := 2 * Real.pi / (N : ℝ)
theorem dftGridSpacing_def (N : ℕ) : dftGridSpacing N = 2 * Real.pi / (N : ℝ) := rfl
theorem dftGridSpacing_pos {N : ℕ} (hN : 0 < N) : 0 < dftGridSpacing N :=
  div_pos (mul_pos zero_lt_two Real.pi_pos) (Nat.cast_pos.mpr hN)

/-- Minimum wrap-around frequency separation criterion: all distinct pairs of frequencies are
separated by strictly more than $2.5 \Delta_{\mathrm{DFT}}$. -/
def isWellSeparatedFreqs {K : ℕ} (N : ℕ) (ω : Fin K → ℝ) : Prop :=
  ∀ i j : Fin K, i ≠ j → (5 / 2 : ℝ) * dftGridSpacing N < wrapAroundDist (ω i) (ω j)

/-- Frequency detection criterion: $\omega$ is detected by `ωHat` if some estimated frequency lies
within wrap-around distance at most $0.5 \Delta_{\mathrm{DFT}}$ of $\omega$. -/
def isDetectedFreq {KHat : ℕ} (N : ℕ) (ωHat : Fin KHat → ℝ) (ω : ℝ) : Prop :=
  ∃ k : Fin KHat, wrapAroundDist (ωHat k) ω ≤ (1 / 2 : ℝ) * dftGridSpacing N

/-- False-alarm criterion: an estimated frequency $\hat{\omega}$ is a false alarm relative to true
frequencies `ω` if its wrap-around distance to every true frequency is at least
$0.5 \Delta_{\mathrm{DFT}}$. -/
def isFalseAlarmFreq {K : ℕ} (N : ℕ) (ω : Fin K → ℝ) (ωHat : ℝ) : Prop :=
  ∀ k : Fin K, (1 / 2 : ℝ) * dftGridSpacing N ≤ wrapAroundDist ωHat (ω k)

/-- Mean squared frequency estimation error $\frac{1}{K} \sum_{k=0}^{K-1} (\hat{\omega}_k -
\omega_k)^2$. -/
noncomputable def freqMSE {K : ℕ} (ωHat ω : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, (ωHat k - ω k) ^ 2) / (K : ℝ)
theorem freqMSE_def {K : ℕ} (ωHat ω : Fin K → ℝ) :
    freqMSE ωHat ω = (∑ k : Fin K, (ωHat k - ω k) ^ 2) / (K : ℝ) := rfl

/-- Normalized mean squared signal reconstruction error
$\mathrm{NMSE}(\hat{\mathbf{z}}) = \|\hat{\mathbf{z}} - \mathbf{z}\|_2^2 / \|\mathbf{z}\|_2^2$. -/
noncomputable def reconstructionNMSE {E : Type*} [NormedAddCommGroup E] (zHat z : E) : ℝ :=
  ‖zHat - z‖ ^ 2 / ‖z‖ ^ 2
theorem reconstructionNMSE_def {E : Type*} [NormedAddCommGroup E] (zHat z : E) :
    reconstructionNMSE zHat z = ‖zHat - z‖ ^ 2 / ‖z‖ ^ 2 := rfl

theorem freqMSE_nonneg {K : ℕ} (ωHat ω : Fin K → ℝ) : 0 ≤ freqMSE ωHat ω :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

theorem reconstructionNMSE_nonneg {E : Type*} [NormedAddCommGroup E] (zHat z : E) :
    0 ≤ reconstructionNMSE zHat z := div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Exact reconstruction characterization: when $\mathbf{z} \neq 0$,
$\mathrm{NMSE}(\hat{\mathbf{z}}) = 0 \iff \hat{\mathbf{z}} = \mathbf{z}$. -/
theorem reconstructionNMSE_eq_zero_iff {E : Type*} [NormedAddCommGroup E] (zHat : E) {z : E}
    (hz : z ≠ 0) : reconstructionNMSE zHat z = 0 ↔ zHat = z := by
  rw [reconstructionNMSE_def, div_eq_zero_iff]
  simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hz), sub_eq_zero]

/-- Uniqueness of the detecting estimate when estimated frequencies are well-separated: if
`ωHat` satisfies `isWellSeparatedFreqs N ωHat` and detects $\omega$, then there is a unique
index $k \in \mathrm{Fin}\ \hat{K}$ within $0.5 \Delta_{\mathrm{DFT}}$ of $\omega$. -/
theorem isDetectedFreq_unique_of_wellSeparated {KHat : ℕ} (N : ℕ) {ωHat : Fin KHat → ℝ}
    (hsep : isWellSeparatedFreqs N ωHat) {ω : ℝ} (hdet : isDetectedFreq N ωHat ω) :
    ∃! k : Fin KHat, wrapAroundDist (ωHat k) ω ≤ (1 / 2 : ℝ) * dftGridSpacing N := by
  obtain ⟨k₀, hk₀⟩ := hdet; refine ⟨k₀, hk₀, fun k₁ hk₁ ↦ ?_⟩; by_contra hne
  have htri : wrapAroundDist (ωHat k₁) (ωHat k₀) ≤
      wrapAroundDist (ωHat k₁) ω + wrapAroundDist ω (ωHat k₀) := wrapAroundDist_triangle _ _ _
  rw [wrapAroundDist_symm ω (ωHat k₀)] at htri
  have hgt := hsep k₁ k₀ hne
  have hΔ : 0 ≤ dftGridSpacing N :=
    div_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (Nat.cast_nonneg _)
  linarith

/-- Physical and waveform parameters of a 3D FMCW SIMO/MIMO radar system. -/
@[ext]
structure RadarParams where
  /-- Number of fast-time samples per chirp ($N$). -/
  N : ℕ
  /-- Number of slow-time chirps per coherent processing interval ($M$). -/
  M : ℕ
  /-- Number of spatial receiver channels ($L$). -/
  L : ℕ
  /-- Speed of electromagnetic wave propagation ($c$). -/
  c : ℝ
  /-- Radar carrier frequency ($f_c$). -/
  fc : ℝ
  /-- Frequency modulation slope ($\mu$). -/
  mu : ℝ
  /-- Fast-time sampling interval ($T_s$). -/
  Ts : ℝ
  /-- Pulse repetition interval ($T_r$). -/
  Tr : ℝ
  /-- Uniform linear receiver array spacing ($d$). -/
  d : ℝ

/-- Physical target state $(r, v, \theta)$ consisting of radial range $r$, radial velocity $v$,
and azimuth angle $\theta$. -/
@[ext]
structure TargetState where
  /-- Target radial distance $r$. -/
  range : ℝ
  /-- Target radial velocity $v$. -/
  velocity : ℝ
  /-- Target azimuth angle $\theta$. -/
  azimuth : ℝ

/-- Mapping from physical target state $(r, v, \theta)$ to fast-time, slow-time, and spatial
angular frequencies $(\omega_x, \omega_y, \omega_z)$:
$\omega_x = \frac{4\pi}{c}(f_c v + \mu r) T_s$,
$\omega_y = \frac{4\pi}{c} f_c v T_r$, and
$\omega_z = \frac{2\pi}{c} f_c d \sin \theta$. -/
noncomputable def radarAngularFreqs (params : RadarParams) (target : TargetState) : Fin 3 → ℝ :=
  ![(4 * Real.pi / params.c) * (params.fc * target.velocity + params.mu * target.range) * params.Ts,
    (4 * Real.pi / params.c) * params.fc * target.velocity * params.Tr,
    (2 * Real.pi / params.c) * params.fc * params.d * Real.sin target.azimuth]
theorem radarAngularFreqs_def (params : RadarParams) (target : TargetState) :
    radarAngularFreqs params target =
      ![(4 * Real.pi / params.c) * (params.fc * target.velocity + params.mu * target.range) *
          params.Ts,
        (4 * Real.pi / params.c) * params.fc * target.velocity * params.Tr,
        (2 * Real.pi / params.c) * params.fc * params.d * Real.sin target.azimuth] := rfl

@[simp] theorem radarAngularFreqs_zero (params : RadarParams) (target : TargetState) :
    radarAngularFreqs params target 0 = (4 * Real.pi / params.c) *
      (params.fc * target.velocity + params.mu * target.range) * params.Ts := rfl

@[simp] theorem radarAngularFreqs_one (params : RadarParams) (target : TargetState) :
    radarAngularFreqs params target 1 =
      (4 * Real.pi / params.c) * params.fc * target.velocity * params.Tr := rfl

@[simp] theorem radarAngularFreqs_two (params : RadarParams) (target : TargetState) :
    radarAngularFreqs params target 2 =
      (2 * Real.pi / params.c) * params.fc * params.d * Real.sin target.azimuth := rfl

/-- Noiseless 3D FMCW radar baseband signal tensor across fast-time ($N$), slow-time ($M$), and
spatial receiver ($L$) dimensions for $K$ targets with complex amplitudes `x` and states
`targets`. -/
noncomputable def fmcwBasebandSignal (params : RadarParams) (K : ℕ)
    (x : Fin K → ℂ) (targets : Fin K → TargetState) :
    SignalTensor 3 ![params.N, params.M, params.L] :=
  lineSpectralTensor 3 ![params.N, params.M, params.L] K x
    (fun k ↦ radarAngularFreqs params (targets k))
theorem fmcwBasebandSignal_def (params : RadarParams) (K : ℕ)
    (x : Fin K → ℂ) (targets : Fin K → TargetState) :
    fmcwBasebandSignal params K x targets = lineSpectralTensor 3 ![params.N, params.M, params.L]
      K x (fun k ↦ radarAngularFreqs params (targets k)) := rfl

/-- Explicit entrywise exponential-sum representation of `fmcwBasebandSignal` at fast-time index
`n`, slow-time index `m`, and receiver index `l`. -/
theorem fmcwBasebandSignal_apply (params : RadarParams) (K : ℕ)
    (x : Fin K → ℂ) (targets : Fin K → TargetState)
    (idx : ∀ d : Fin 3, Fin (![params.N, params.M, params.L] d)) :
    fmcwBasebandSignal params K x targets idx =
      ∑ k : Fin K, x k * Complex.exp (Complex.I *
        ((idx 0 : ℂ) * (radarAngularFreqs params (targets k) 0 : ℂ) +
         (idx 1 : ℂ) * (radarAngularFreqs params (targets k) 1 : ℂ) +
         (idx 2 : ℂ) * (radarAngularFreqs params (targets k) 2 : ℂ))) := by
  rw [fmcwBasebandSignal_def, lineSpectralTensor_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  rw [steeringTensor_apply, Fin.prod_univ_three]
  simp only [steeringVec_apply, ← Complex.exp_add]; congr 1; ring

/-- Exact multi-frequency least-squares amplitude recovery on noiseless 3D FMCW radar baseband
signals via `multiFreqLSSolution`. -/
theorem fmcwBasebandSignal_multiFreqLSSolution_exact
    (params : RadarParams) (K : ℕ) (x : Fin K → ℂ) (targets : Fin K → TargetState) :
    let N : Fin 3 → ℕ := ![params.N, params.M, params.L]
    let ω : Fin K → Fin 3 → ℝ := fun k ↦ radarAngularFreqs params (targets k)
    let Y := fmcwBasebandSignal params K x targets
    lineSpectralTensor 3 N K (multiFreqLSSolution N K Y ω) ω = Y ∧
      multiFreqLSObjective N K Y ω (multiFreqLSSolution N K Y ω) = 0 := by
  intro N ω Y
  have hproj : lineSpectralTensor 3 N K (multiFreqLSSolution N K Y ω) ω = Y := by
    rw [lineSpectralTensor_multiFreqLSSolution]; exact Submodule.starProjection_eq_self_iff.mpr
      (show lineSpectralTensor 3 N K x ω ∈ Submodule.span ℂ
        (Set.range fun k : Fin K ↦ steeringTensor 3 N (ω k)) from Submodule.sum_mem _ fun k _ ↦
          Submodule.smul_mem _ (x k) (Submodule.subset_span ⟨k, rfl⟩))
  refine ⟨hproj, ?_⟩
  change ‖Y - lineSpectralTensor 3 N K (multiFreqLSSolution N K Y ω) ω‖ ^ 2 = 0
  rw [hproj, sub_self, norm_zero, sq, mul_zero]

/-- Algebraic recovery of radial velocity $v$ from slow-time angular frequency $\omega_y$:
$v = \frac{c \, \omega_y}{4\pi f_c T_r}$. -/
noncomputable def recoverVelocityFromOmegaY (params : RadarParams) (ωy : ℝ) : ℝ :=
  params.c * ωy / (4 * Real.pi * params.fc * params.Tr)

/-- Algebraic recovery of radial range $r$ from fast-time and slow-time angular frequencies
$(\omega_x, \omega_y)$: $r = \frac{1}{\mu}\left(\frac{c \, \omega_x}{4\pi T_s} -
f_c \, v(\omega_y)\right)$. -/
noncomputable def recoverRangeFromOmegaXY (params : RadarParams) (ωx ωy : ℝ) : ℝ :=
  (params.c * ωx / (4 * Real.pi * params.Ts) - params.fc * recoverVelocityFromOmegaY params ωy) /
    params.mu

/-- Algebraic recovery of $\sin \theta$ from spatial angular frequency $\omega_z$:
$\sin \theta = \frac{c \, \omega_z}{2\pi f_c d}$. -/
noncomputable def recoverSinAzimuthFromOmegaZ (params : RadarParams) (ωz : ℝ) : ℝ :=
  params.c * ωz / (2 * Real.pi * params.fc * params.d)

/-- Full algebraic state recovery $(r, v, \theta)$ from 3D angular frequencies
$(\omega_x, \omega_y, \omega_z)$. -/
noncomputable def recoverTargetState (params : RadarParams) (ω : Fin 3 → ℝ) : TargetState :=
  ⟨recoverRangeFromOmegaXY params (ω 0) (ω 1), recoverVelocityFromOmegaY params (ω 1),
    Real.arcsin (recoverSinAzimuthFromOmegaZ params (ω 2))⟩

/-- Exact left-inverse theorem: for nonzero radar waveform/array parameters and azimuth angle
$\theta \in [-\pi/2, \pi/2]$, `recoverTargetState params` is an exact left inverse to
`radarAngularFreqs params`. -/
theorem recoverTargetState_leftInverse (params : RadarParams) (target : TargetState)
    (hc : params.c ≠ 0) (hfc : params.fc ≠ 0) (hmu : params.mu ≠ 0)
    (hTs : params.Ts ≠ 0) (hTr : params.Tr ≠ 0) (hd : params.d ≠ 0)
    (hθ₁ : -(Real.pi / 2) ≤ target.azimuth) (hθ₂ : target.azimuth ≤ Real.pi / 2) :
    recoverTargetState params (radarAngularFreqs params target) = target := by
  have hv : recoverVelocityFromOmegaY params (radarAngularFreqs params target 1) =
      target.velocity := by
    rw [recoverVelocityFromOmegaY, radarAngularFreqs_one]
    field_simp [Real.pi_ne_zero, hc, hfc, hTr]
  have hr : recoverRangeFromOmegaXY params
      (radarAngularFreqs params target 0) (radarAngularFreqs params target 1) = target.range := by
    rw [recoverRangeFromOmegaXY, hv, radarAngularFreqs_zero]
    field_simp [Real.pi_ne_zero, hc, hmu, hTs]; ring
  have hsin : recoverSinAzimuthFromOmegaZ params (radarAngularFreqs params target 2) =
      Real.sin target.azimuth := by
    rw [recoverSinAzimuthFromOmegaZ, radarAngularFreqs_two]
    field_simp [Real.pi_ne_zero, hc, hfc, hd]
  ext
  · exact hr
  · exact hv
  · simp only [recoverTargetState, hsin]; exact Real.arcsin_sin hθ₁ hθ₂

/-- TI IWR1642 77 GHz FMCW MIMO radar parameters in SI units:
$N = 256$ fast-time samples, $M = 128$ slow-time chirps per CPI, $L = 4$ receivers,
$c = 3 \times 10^8\ \mathrm{m/s}$, $f_c = 77\ \mathrm{GHz}$,
$\mu = 29.982\ \mathrm{MHz}/\mu\mathrm{s}$, $T_s = 0.1\ \mu\mathrm{s}$ ($f_s = 10\ \mathrm{MHz}$),
$T_r = 160\ \mu\mathrm{s}$, and half-wavelength antenna spacing $d = c / (2 f_c)$. -/
noncomputable def iwr1642RadarParams : RadarParams :=
  ⟨256, 128, 4, 3e8, 77e9, 29.982e12, 1e-7, 160e-6, 3e8 / (2 * 77e9)⟩

private lemma normSq_subsampledDFT_steeringVec (ω : ℝ) :
    ‖WithLp.toLp 2 ((Matrix.of fun (m : Fin 4) (n : Fin 8) ↦
      if (n : ℕ) = 2 * (m : ℕ) then (1 : ℂ) else 0) *ᵥ (steeringVec 8 ω).ofLp)‖ ^ 2 = 4 := by
  let Φ : Matrix (Fin 4) (Fin 8) ℂ :=
    Matrix.of fun m n ↦ if (n : ℕ) = 2 * (m : ℕ) then 1 else 0
  change ‖WithLp.toLp 2 (Φ *ᵥ (steeringVec 8 ω).ofLp)‖ ^ 2 = 4; rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ m : Fin 4, ‖(WithLp.toLp 2 (Φ *ᵥ (steeringVec 8 ω).ofLp)) m‖ ^ 2 = 1 := by
    intro m; let n₀ : Fin 8 := ⟨2 * (m : ℕ), by omega⟩
    have hmul : (Φ *ᵥ (steeringVec 8 ω).ofLp) m = steeringVec 8 ω n₀ := by
      simp only [Matrix.mulVec, dotProduct, Φ, Matrix.of_apply]; rw [Finset.sum_eq_single n₀]
      · simp [n₀]
      · intro n _ hn; simp [show (n : ℕ) ≠ 2 * (m : ℕ) from fun h ↦ hn (Fin.ext h)]
      · exact fun h ↦ absurd (Finset.mem_univ n₀) h
    change ‖(Φ *ᵥ (steeringVec 8 ω).ofLp) m‖ ^ 2 = 1; rw [hmul, norm_steeringVec_apply, one_pow]
  simp [hterm]

private lemma steer16_dft_one_eq_zero {ω : ℝ} (hω : ω = 0 ∨ ω = Real.pi / 2) :
    dirichletAttenuation1D 16 (ω - dftGridFreq 16 1) = 0 := by
  have hzero : ∀ {θ : ℝ}, Real.sin (θ / 2) ≠ 0 → Real.sin (((16 : ℕ) : ℝ) * θ / 2) = 0 →
      dirichletAttenuation1D 16 θ = 0 := fun hs0 hs1 ↦ by
    rw [dirichletAttenuation1D_eq_sin_div (by norm_num) hs0, hs1, zero_div,
      Complex.ofReal_zero, mul_zero]
  rcases hω with rfl | rfl <;> refine hzero ?_ ?_
  · rw [show ((0 : ℝ) - dftGridFreq 16 1) / 2 = -(Real.pi / 16) by simp [dftGridFreq_def]; ring,
      Real.sin_neg, neg_ne_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  · rw [show (((16 : ℕ) : ℝ) * (0 - dftGridFreq 16 1) / 2) = -Real.pi by
      simp [dftGridFreq_def]; ring, Real.sin_neg, Real.sin_pi, neg_zero]
  · rw [show (Real.pi / 2 - dftGridFreq 16 1) / 2 = 3 * Real.pi / 16 by
      simp [dftGridFreq_def]; ring]
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  · rw [show (((16 : ℕ) : ℝ) * (Real.pi / 2 - dftGridFreq 16 1) / 2) = 3 * Real.pi by
      simp [dftGridFreq_def]; ring]
    simpa using Real.sin_nat_mul_pi 3

/-- Joint intended-domain non-vacuity witness verifying:
1. $D = 2$ well-separated multi-target angular frequencies with nonvanishing synthesized tensor,
2. $S = 2$ MMV signal tensors with positive snapshot-averaged peak power, positive CA-CFAR noise
   variance estimate, and positive MMV test statistic,
3. $M = 4$ compressive sensing atoms of exact unit $\ell^2$ norm under a $4 \times 8$ subsampling
   operator with exact compressive residual recovery, and
4. Table I IWR1642 3D FMCW MIMO radar parameters with exact multi-target state recovery. -/
theorem intendedDomain_mmv_compressive_radar_witness :
    let N2 : Fin 2 → ℕ := fun _ ↦ 16
    let ω2 : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![Real.pi / 2, Real.pi / 2]]
    let xMMV : Fin 2 → Fin 2 → ℂ :=
      ![![2 + Complex.I, -1 + 2 * Complex.I], ![1 - Complex.I, 3 + Complex.I]]
    let c1 : ∀ d : Fin 2, Fin (N2 d) := fun _ ↦ 1
    let c2 : ∀ d : Fin 2, Fin (N2 d) := fun _ ↦ 2
    let refCells2 : (∀ d : Fin 2, Fin (N2 d)) → Finset (∀ d : Fin 2, Fin (N2 d)) :=
      fun _ ↦ {c1, c2}
    let bg2 : SignalTensor 2 N2 := normalizedIDFT N2 (WithLp.toLp 2 fun k ↦
      if k = c1 ∨ k = c2 then (1 : ℂ) else 0)
    let YMMV : Fin 2 → SignalTensor 2 N2 :=
      fun s ↦ mmvLineSpectralTensor 2 N2 2 2 xMMV ω2 s + bg2
    let Φ : Matrix (Fin 4) (Fin 8) ℂ :=
      Matrix.of fun m n ↦ if (n : ℕ) = 2 * (m : ℕ) then 1 else 0
    let ωCS : Fin 4 → ℝ := ![0, Real.pi / 4, Real.pi / 2, 3 * Real.pi / 4]
    let xCS : Fin 2 → ℂ := ![2 + Complex.I, -1 + 3 * Complex.I]
    let targets : Fin 2 → TargetState := ![⟨4.92, 0, 0⟩, ⟨5.61, 1.2, -(Real.pi / 6)⟩]
    (∀ d : Fin 2, isWellSeparatedFreqs (N2 d) (fun k ↦ ω2 k d)) ∧
      lineSpectralTensor 2 N2 2 (xMMV 0) ω2 ≠ 0 ∧
      (0 < mmvCANoiseVarEst N2 refCells2 2 YMMV ∧
        0 < mmvCFARTestStat N2 refCells2 2 YMMV) ∧
      (∀ m : Fin 4, ‖generalizedAtom 4 8 Φ (ωCS m)‖ = 1) ∧
      compressiveResidual 4 8 Φ
        (compressiveLineSpectralVec 4 8 2 Φ xCS (fun k : Fin 2 ↦ ωCS k.castSucc.castSucc))
        (List.ofFn fun k : Fin 2 ↦ (generalizedAmp 4 8 Φ (xCS k) (ωCS k.castSucc.castSucc),
          ωCS k.castSucc.castSucc)) = 0 ∧
      (∀ k : Fin 2, recoverTargetState iwr1642RadarParams
        (radarAngularFreqs iwr1642RadarParams (targets k)) = targets k) := by
  intro N2 ω2 xMMV c1 c2 refCells2 bg2 YMMV Φ ωCS xCS targets
  have hsep : ∀ d : Fin 2, isWellSeparatedFreqs (N2 d) (fun k ↦ ω2 k d) := by
    intro d i j hij
    have hdist01 : wrapAroundDist 0 (Real.pi / 2) = Real.pi / 2 := by
      rw [wrapAroundDist_eq_abs_of_abs_le_pi
        (by rw [sub_zero, abs_of_pos (by positivity)]; linarith [Real.pi_pos]),
        sub_zero, abs_of_pos (by positivity)]
    fin_cases d <;> fin_cases i <;> fin_cases j <;>
      simp_all [N2, ω2, dftGridSpacing_def, wrapAroundDist_symm 0 (Real.pi / 2)] <;>
      linarith [Real.pi_pos]
  have hline_ne : lineSpectralTensor 2 N2 2 (xMMV 0) ω2 ≠ 0 := fun hzero ↦ by
    have hre : ((lineSpectralTensor 2 N2 2 (xMMV 0) ω2) (fun _ ↦ 0)).re = 1 := by
      simp [lineSpectralTensor_apply, steeringTensor_apply, steeringVec_apply, xMMV]; norm_num
    rw [hzero] at hre; simp at hre
  have hc12 : c1 ≠ c2 := fun h ↦ by
    have h0 := congrArg (fun f : ∀ d : Fin 2, Fin (N2 d) ↦ f 0) h; simp [c1, c2] at h0
  have hsteer_c1 : ∀ k : Fin 2, normalizedDFT N2 (steeringTensor 2 N2 (ω2 k)) c1 = 0 := by
    intro k; have hsig := normalizedDFT_singleSinusoid_apply N2 1 (ω2 k) 0 c1
    simp only [one_smul, add_zero, mul_one] at hsig
    rw [hsig, dirichletAttenuation_def]; simp only [Fin.prod_univ_two]
    fin_cases k <;> dsimp [N2, ω2, c1]
    · rw [steer16_dft_one_eq_zero (Or.inl rfl)]; simp
    · rw [steer16_dft_one_eq_zero (Or.inr rfl)]; simp
  have hc1_pos : 0 < mmvAvgSpectrumPower N2 2 YMMV c1 := by
    have hdft0 : normalizedDFT N2 (YMMV 0) c1 = 1 := by
      change normalizedDFT N2 (mmvLineSpectralTensor 2 N2 2 2 xMMV ω2 0 + bg2) c1 = 1
      rw [normalizedDFT_add, mmvLineSpectralTensor_apply, PiLp.add_apply,
        show normalizedDFT N2 bg2 c1 = 1 by simp [bg2], lineSpectralTensor_def, Fin.sum_univ_two,
        normalizedDFT_add, normalizedDFT_smul, normalizedDFT_smul, PiLp.add_apply, PiLp.smul_apply,
        PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hsteer_c1 0, hsteer_c1 1]; simp
    rw [mmvAvgSpectrumPower_def, Fin.sum_univ_two, hdft0]; norm_num; positivity
  have hmmv_var : 0 < mmvCANoiseVarEst N2 refCells2 2 YMMV := by
    rw [mmvCANoiseVarEst_eq_avg, show (refCells2 (mmvPeakCell N2 2 YMMV)).card = 2 from
      Finset.card_pair hc12]
    exact div_pos (lt_of_lt_of_le hc1_pos (Finset.single_le_sum
      (fun n _ ↦ mmvAvgSpectrumPower_nonneg N2 2 YMMV n) (by simp [refCells2]))) (by norm_num)
  have hmmv_stat : 0 < mmvCFARTestStat N2 refCells2 2 YMMV :=
    div_pos (lt_of_lt_of_le hc1_pos (mmvAvgSpectrumPower_le_mmvPeakCell N2 2 YMMV c1)) hmmv_var
  have hcs_atoms : ∀ m : Fin 4, ‖generalizedAtom 4 8 Φ (ωCS m)‖ = 1 := fun m ↦
    norm_generalizedAtom_eq_one Φ (ωCS m) fun h0 ↦ by
      have hsq := normSq_subsampledDFT_steeringVec (ωCS m)
      change ‖WithLp.toLp 2 (Φ *ᵥ (steeringVec 8 (ωCS m)).ofLp)‖ ^ 2 = 4 at hsq
      rw [h0, norm_zero] at hsq; norm_num at hsq
  have hcs_rec : compressiveResidual 4 8 Φ
      (compressiveLineSpectralVec 4 8 2 Φ xCS (fun k : Fin 2 ↦ ωCS k.castSucc.castSucc))
      (List.ofFn fun k : Fin 2 ↦ (generalizedAmp 4 8 Φ (xCS k) (ωCS k.castSucc.castSucc),
        ωCS k.castSucc.castSucc)) = 0 := by
    simpa using compressiveResidual_exact_recovery 4 8 2 Φ xCS
      (fun k : Fin 2 ↦ ωCS k.castSucc.castSucc) 0
  have hradar : ∀ k : Fin 2, recoverTargetState iwr1642RadarParams
      (radarAngularFreqs iwr1642RadarParams (targets k)) = targets k := fun k ↦ by
    refine recoverTargetState_leftInverse _ _ ?_ ?_ ?_ ?_ ?_ ?_
      (by fin_cases k <;> simp [targets] <;> linarith [Real.pi_pos])
      (by fin_cases k <;> simp [targets] <;> linarith [Real.pi_pos]) <;>
      norm_num [iwr1642RadarParams]
  exact ⟨hsep, hline_ne, ⟨hmmv_var, hmmv_stat⟩, hcs_atoms, hcs_rec, hradar⟩

end PerformanceMetricsAndRadar

end Papers.arxiv_2210_10302
