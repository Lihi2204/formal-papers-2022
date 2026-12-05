module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chelsea L. Miller, Peter J. Smith, Pawel A.
   Dmochowski, "Optimal Phase Design for RIS Channel Estimation", arXiv:2210.09605 (v1),
   https://arxiv.org/abs/2210.09605. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2210_09605.SimplifiedSnrAnalysis

/-!
# Uplink MRC Performance, Asymptotic NMSE Factors, and Benchmark Scenarios

This module formalizes the maximum-ratio combining (MRC) signal-to-noise ratio and spectral
efficiency, normalized mean-squared error (NMSE) asymptotic factors $A_1$ and $A_2$, mean-square
RIS phase error, and concrete Section VII propagation scenarios from Chelsea L. Miller, Peter J.
Smith, and Pawel A. Dmochowski, *Optimal Phase Design for RIS Channel Estimation*
(`arXiv:2210.09605v1`), building on `OptimalRisTransmission` and `SimplifiedSnrAnalysis`. All
declarations and proofs hold under standard Lean axioms.

## Main declarations

* `mrcFilterOutput_decomp`, `mrcSnr`, `mrcSnr_nonneg`, `mrcSnr_perfect_csi`, `spectralEfficiency`,
  `spectralEfficiency_nonneg`, and `spectralEfficiency_mono_snr`: MRC filter decomposition, uplink
  SNR under channel estimation error, and frame-scaled uplink spectral efficiency.
* `channelNmse`, `nmseFactorA1`, `norm_sq_los_ris_error_eq_nmseFactorA1`,
  `channelNmse_stage1_los_eq`, `integral_channelNmse_stage1_los_eq`, `nmseFactorA2`,
  `integral_norm_sq_scattered_ris_error_eq_nmseFactorA2`, `nmseFactorA2_le_coherent_max`, and
  `risPhaseErrorMS`: Stage 1 total-channel NMSE, exact pointwise and expectation-level derivations
  of the high-$K$ ($A_1$) and moderate-$K$ ($A_2$) NMSE factors, alignment upper bound on $A_2$,
  and mean-square RIS phase error.
* `PropagationScenario`, `scenario1Benchmark`, `scenario2Benchmark`,
  `scenario1Benchmark_meanSnr_identity`, `scenario1Benchmark_joint_meanSnr_clustered_ge_lowerBound`,
  and `scenario2Benchmark_a2_coherent_bound`: Table I physical propagation scenarios,
  pilot-overhead acceleration theorems, and intended-domain non-vacuity instantiations for both
  Scenario 1 and Scenario 2.

## Source correspondence

* Section VII, Eqs. (40)–(44) and Table I:
  `mrcFilterOutput_decomp`, `mrcSnr`, `spectralEfficiency`, `channelNmse`, `nmseFactorA1`,
  `norm_sq_los_ris_error_eq_nmseFactorA1`, `channelNmse_stage1_los_eq`,
  `integral_channelNmse_stage1_los_eq`, `nmseFactorA2`,
  `integral_norm_sq_scattered_ris_error_eq_nmseFactorA2`, `nmseFactorA2_le_coherent_max`,
  `risPhaseErrorMS`, `PropagationScenario`, `scenario1Benchmark`, `scenario2Benchmark`,
  `scenario1Benchmark_meanSnr_identity`, `scenario1Benchmark_joint_meanSnr_clustered_ge_lowerBound`,
  `scenario2Benchmark_a2_coherent_bound`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

namespace Papers.arxiv_2210_09605

open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate

/-! ### Section VII: MRC SNR, Spectral Efficiency, Asymptotic NMSE, and Phase Error -/

/-- Exact signal, channel-estimation interference, and processed-noise decomposition of the
maximum-ratio combining (MRC) filter output $\hat{\mathbf{h}}^{\mathrm{TOT}\dagger}
(\sqrt{\rho^{\mathrm{D}}} \mathbf{h}^{\mathrm{TOT}} s + \mathbf{n})$. -/
theorem mrcFilterOutput_decomp {M : ℕ} (rhoD : ℝ) (hTOT hTOTHat n : Fin M → ℂ) (s : ℂ) :
    (∑ m : Fin M, star (hTOTHat m) * (↑(Real.sqrt rhoD) * hTOT m * s + n m)) =
      ↑(Real.sqrt rhoD) * (∑ m : Fin M, star (hTOTHat m) * hTOTHat m) * s -
        ↑(Real.sqrt rhoD) * (∑ m : Fin M, star (hTOTHat m) * (hTOTHat m - hTOT m)) * s +
        ∑ m : Fin M, star (hTOTHat m) * n m := by
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-- Uplink signal-to-noise ratio achieved with MRC receive beamforming using total-channel estimate
$\hat{\mathbf{h}}^{\mathrm{TOT}}_\tau$ and true total channel $\mathbf{h}^{\mathrm{TOT}}$:
$\mathrm{SNR} = \frac{\rho^{\mathrm{D}} |\hat{\mathbf{h}}^{\mathrm{TOT}\dagger}_\tau
\hat{\mathbf{h}}^{\mathrm{TOT}}_\tau|^2}{\rho^{\mathrm{D}}
|\hat{\mathbf{h}}^{\mathrm{TOT}\dagger}_\tau
(\hat{\mathbf{h}}^{\mathrm{TOT}}_\tau - \mathbf{h}^{\mathrm{TOT}})|^2 +
\|\hat{\mathbf{h}}^{\mathrm{TOT}}_\tau\|_2^2}$. -/
noncomputable def mrcSnr {M : ℕ} (rhoD : ℝ) (hTOT hTOTHat : Fin M → ℂ) : ℝ :=
  (rhoD * ‖∑ m : Fin M, star (hTOTHat m) * hTOTHat m‖ ^ 2) /
    (rhoD * ‖∑ m : Fin M, star (hTOTHat m) * (hTOTHat m - hTOT m)‖ ^ 2 +
      ∑ m : Fin M, ‖hTOTHat m‖ ^ 2)

/-- Definitional unfolding of `mrcSnr`. -/
theorem mrcSnr_def {M : ℕ} (rhoD : ℝ) (hTOT hTOTHat : Fin M → ℂ) :
    mrcSnr rhoD hTOT hTOTHat =
      (rhoD * ‖∑ m : Fin M, star (hTOTHat m) * hTOTHat m‖ ^ 2) /
        (rhoD * ‖∑ m : Fin M, star (hTOTHat m) * (hTOTHat m - hTOT m)‖ ^ 2 +
          ∑ m : Fin M, ‖hTOTHat m‖ ^ 2) := by rfl

/-- The MRC signal-to-noise ratio is nonnegative whenever $\rho^{\mathrm{D}} \ge 0$. -/
theorem mrcSnr_nonneg {M : ℕ} {rhoD : ℝ} (hrho : 0 ≤ rhoD) (hTOT hTOTHat : Fin M → ℂ) :
    0 ≤ mrcSnr rhoD hTOT hTOTHat := by
  rw [mrcSnr_def]
  exact div_nonneg (mul_nonneg hrho (sq_nonneg _))
    (add_nonneg (mul_nonneg hrho (sq_nonneg _)) (Finset.sum_nonneg fun m _ ↦ sq_nonneg _))

/-- Under perfect total-channel CSI ($\hat{\mathbf{h}}^{\mathrm{TOT}}_\tau =
\mathbf{h}^{\mathrm{TOT}}$) with nonzero channel $\mathbf{h}^{\mathrm{TOT}} \ne 0$, the MRC SNR
simplifies to $\rho^{\mathrm{D}} \|\mathbf{h}^{\mathrm{TOT}}\|_2^2$. -/
theorem mrcSnr_perfect_csi {M : ℕ} (rhoD : ℝ) {hTOT : Fin M → ℂ} (hhTOT : hTOT ≠ 0) :
    mrcSnr rhoD hTOT hTOT = rhoD * ∑ m : Fin M, ‖hTOT m‖ ^ 2 := by
  have hm0 : ∃ m : Fin M, hTOT m ≠ 0 := by
    by_contra hnone
    apply hhTOT; ext m
    by_contra hm; exact hnone ⟨m, hm⟩
  rcases hm0 with ⟨m0, hm0⟩
  have hsum_pos : 0 < ∑ m : Fin M, ‖hTOT m‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hm0))
      (Finset.single_le_sum (fun m _ ↦ sq_nonneg (‖hTOT m‖)) (Finset.mem_univ m0))
  rw [mrcSnr_def]
  have hinner : (∑ m : Fin M, star (hTOT m) * hTOT m) =
      (↑(∑ m : Fin M, ‖hTOT m‖ ^ 2) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  have hnorm_sum : ‖∑ m : Fin M, star (hTOT m) * hTOT m‖ = ∑ m : Fin M, ‖hTOT m‖ ^ 2 := by
    rw [hinner, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun m _ ↦ sq_nonneg _)]
  simp only [sub_self, mul_zero, Finset.sum_const_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add, hnorm_sum]
  rw [sq, ← mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt hsum_pos)]

/-- Uplink spectral efficiency (Section VII, Eq. ):
$\mathrm{SE} = \frac{T - \tau}{T} \log_2(1 + \mathrm{SNR})$ for coherence interval $T$, pilot
overhead $\tau$, and uplink signal-to-noise ratio $\mathrm{SNR}$. -/
noncomputable def spectralEfficiency (T tau : ℕ) (snr : ℝ) : ℝ :=
  (((T : ℝ) - (tau : ℝ)) / (T : ℝ)) * Real.logb 2 (1 + snr)

/-- Definitional unfolding of `spectralEfficiency`. -/
theorem spectralEfficiency_def (T tau : ℕ) (snr : ℝ) :
    spectralEfficiency T tau snr =
      (((T : ℝ) - (tau : ℝ)) / (T : ℝ)) * Real.logb 2 (1 + snr) := by rfl

/-- When training consumes the entire coherence block ($\tau = T$), the spectral efficiency is
zero. -/
@[simp] theorem spectralEfficiency_full_training (T : ℕ) (snr : ℝ) :
    spectralEfficiency T T snr = 0 := by simp [spectralEfficiency_def]

/-- At zero SNR, the spectral efficiency vanishes. -/
@[simp] theorem spectralEfficiency_zero_snr (T tau : ℕ) :
    spectralEfficiency T tau 0 = 0 := by simp [spectralEfficiency_def]

/-- The spectral efficiency is nonnegative whenever $0 < T$, $\tau \le T$, and
$\mathrm{SNR} \ge 0$. -/
theorem spectralEfficiency_nonneg {T tau : ℕ} (hT : 0 < T) (htau : tau ≤ T) {snr : ℝ}
    (hsnr : 0 ≤ snr) :
    0 ≤ spectralEfficiency T tau snr := by
  rw [spectralEfficiency_def]
  exact mul_nonneg
    (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr htau)) (le_of_lt (Nat.cast_pos.mpr hT)))
    (Real.logb_nonneg (by norm_num) (by linarith))

/-- Uplink spectral efficiency is monotone nondecreasing in $\mathrm{SNR} \ge 0$ when $0 < T$ and
$\tau \le T$. -/
theorem spectralEfficiency_mono_snr {T tau : ℕ} (hT : 0 < T) (htau : tau ≤ T) {snr1 snr2 : ℝ}
    (h1 : 0 ≤ snr1) (hle : snr1 ≤ snr2) :
    spectralEfficiency T tau snr1 ≤ spectralEfficiency T tau snr2 := by
  rw [spectralEfficiency_def, spectralEfficiency_def]
  refine mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)) ?_
  exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr htau)) (le_of_lt (Nat.cast_pos.mpr hT))

/-- Normalized mean-squared error (NMSE) ratio $\mathrm{errPow} / \mathrm{sigPow}$ between total
channel estimation error power and true total channel power. -/
noncomputable def channelNmse (errPow sigPow : ℝ) : ℝ :=
  errPow / sigPow

/-- Definitional unfolding of `channelNmse`. -/
theorem channelNmse_def (errPow sigPow : ℝ) :
    channelNmse errPow sigPow = errPow / sigPow := by rfl

/-- High-$K$ pure-LoS NMSE factor $A_1$ (Section VII, Eq. ):
$A_1 = \frac{|\exp(j \angle \hat{\mathbf{h}}^{\mathrm{RU}\dagger})
(\mathbf{h}^{\mathrm{RU}} - \hat{\mathbf{h}}^{\mathrm{RU}})|^2}{\|\mathbf{h}^{\mathrm{TOT}}\|^2}$
evaluated with real denominator `normSqTOT`. -/
noncomputable def nmseFactorA1 {N : ℕ} (hRU hRUHat : Fin N → ℂ) (normSqTOT : ℝ) : ℝ :=
  ‖∑ n : Fin N, star (ProbabilityTheory.unitPhase (hRUHat n)) * (hRU n - hRUHat n)‖ ^ 2 /
    normSqTOT

/-- Definitional unfolding of `nmseFactorA1`. -/
theorem nmseFactorA1_def {N : ℕ} (hRU hRUHat : Fin N → ℂ) (normSqTOT : ℝ) :
    nmseFactorA1 hRU hRUHat normSqTOT =
      ‖∑ n : Fin N, star (ProbabilityTheory.unitPhase (hRUHat n)) * (hRU n - hRUHat n)‖ ^ 2 /
        normSqTOT := by rfl

/-- The NMSE factor $A_1$ is nonnegative whenever `normSqTOT` $\ge 0$. -/
theorem nmseFactorA1_nonneg {N : ℕ} (hRU hRUHat : Fin N → ℂ) {normSqTOT : ℝ}
    (hnorm : 0 ≤ normSqTOT) :
    0 ≤ nmseFactorA1 hRU hRUHat normSqTOT :=
  div_nonneg (sq_nonneg _) hnorm

/-- Under exact UE-RIS estimation ($\hat{\mathbf{h}}^{\mathrm{RU}} = \mathbf{h}^{\mathrm{RU}}$),
the factor $A_1$ vanishes identically. -/
@[simp] theorem nmseFactorA1_self {N : ℕ} (hRU : Fin N → ℂ) (normSqTOT : ℝ) :
    nmseFactorA1 hRU hRU normSqTOT = 0 := by simp [nmseFactorA1_def]

/-- Exact derivation of the high-$K$ NMSE factor $A_1$ (Section VII, Eq. ): under the
estimated optimal RIS phase design $\bar{\boldsymbol{\Phi}} =
\hat{\nu}\,\mathrm{diag}(\mathbf{a}^{\mathrm{R}})
\mathrm{diag}(\exp(j \angle \hat{\mathbf{h}}^{\mathrm{RU}\dagger}))$, the normalized squared norm
of the LoS RIS estimation error
$\bar{\mathbf{H}}^{\mathrm{BR}} \bar{\boldsymbol{\Phi}}
(\mathbf{h}^{\mathrm{RU}} - \hat{\mathbf{h}}^{\mathrm{RU}})$ equals
$M \bar{\beta}^{\mathrm{BR}} A_1$. -/
theorem norm_sq_los_ris_error_eq_nmseFactorA1 {M N : ℕ} {betaBarBR : ℝ}
    (hbeta : 0 ≤ betaBarBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) (hBUHat : Fin M → ℂ)
    (hRU hRUHat : Fin N → ℂ) {normSqTOT : ℝ} (hnorm : normSqTOT ≠ 0) :
    (∑ m : Fin M,
        ‖(losChannelBR betaBarBR aB aR *
            optimalRisPhaseDiag aB hBUHat aR hRUHat).mulVec (hRU - hRUHat) m‖ ^ 2) /
        normSqTOT =
      (M : ℝ) * betaBarBR * nmseFactorA1 hRU hRUHat normSqTOT := by
  have hvec : ∀ m : Fin M,
      (losChannelBR betaBarBR aB aR *
        optimalRisPhaseDiag aB hBUHat aR hRUHat).mulVec (hRU - hRUHat) m =
      ↑(Real.sqrt betaBarBR) * alignmentNu aB hBUHat * aB m *
        ∑ n : Fin N, star (ProbabilityTheory.unitPhase (hRUHat n)) * (hRU n - hRUHat n) := by
    intro m
    have hdiag : (optimalRisPhaseDiag aB hBUHat aR hRUHat).mulVec (hRU - hRUHat) =
        fun r ↦ (alignmentNu aB hBUHat * aR r *
            star (ProbabilityTheory.unitPhase (hRUHat r))) * (hRU r - hRUHat r) := by
      ext r; rw [optimalRisPhaseDiag_def, Matrix.mulVec_diagonal, Pi.sub_apply]
    rw [← Matrix.mulVec_mulVec, hdiag]
    simp only [Matrix.mulVec, dotProduct, losChannelBR_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    calc
      ↑(Real.sqrt betaBarBR) * aB m * star (aR n) *
          (alignmentNu aB hBUHat * aR n * star (ProbabilityTheory.unitPhase (hRUHat n)) *
            (hRU n - hRUHat n))
        = ↑(Real.sqrt betaBarBR) * alignmentNu aB hBUHat * aB m *
            (star (aR n) * aR n) *
            (star (ProbabilityTheory.unitPhase (hRUHat n)) * (hRU n - hRUHat n)) := by ring
      _ = ↑(Real.sqrt betaBarBR) * alignmentNu aB hBUHat * aB m *
            (star (ProbabilityTheory.unitPhase (hRUHat n)) * (hRU n - hRUHat n)) := by
            rw [star_mul_self_of_isUnitModulusVec haR n, mul_one]
  have hnorm_term : ∀ m : Fin M,
      ‖(losChannelBR betaBarBR aB aR *
        optimalRisPhaseDiag aB hBUHat aR hRUHat).mulVec (hRU - hRUHat) m‖ ^ 2 =
      betaBarBR *
        ‖∑ n : Fin N, star (ProbabilityTheory.unitPhase (hRUHat n)) * (hRU n - hRUHat n)‖ ^ 2 :=
    fun m ↦ by
      rw [hvec m, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg betaBarBR), norm_alignmentNu,
        norm_eq_one_of_isUnitModulusVec haB m, mul_one, mul_one, mul_pow, Real.sq_sqrt hbeta]
  simp_rw [hnorm_term]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nmseFactorA1_def]
  field_simp [hnorm]

/-- Exact Stage 1 pure-LoS total-channel NMSE bridge: when the RIS-BS channel is purely specular
($\tilde{\mathbf{H}}^{\mathrm{BR}} = 0$) and the direct UE-BS estimate matches $\mathbf{h}^{
\mathrm{BU}}$, the Stage 1 total-channel NMSE equals $M \bar{\beta}^{\mathrm{BR}} A_1$. -/
theorem channelNmse_stage1_los_eq {M N : ℕ} {betaBarBR : ℝ} (hbeta : 0 ≤ betaBarBR)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    (hRU hRUHat : Fin N → ℂ) (hBU : Fin M → ℂ) {normSqTOT : ℝ} (hnorm : normSqTOT ≠ 0) :
    let Hbar := losChannelBR betaBarBR aB aR
    let PhiBar := optimalRisPhaseDiag aB hBU aR hRUHat
    channelNmse
        (∑ m : Fin M,
          ‖(totalChannel (channelBR 0 Hbar) PhiBar hRU hBU -
            stage1TotalChannelEst Hbar PhiBar hRUHat hBU) m‖ ^ 2)
        normSqTOT =
      (M : ℝ) * betaBarBR * nmseFactorA1 hRU hRUHat normSqTOT := by
  intro Hbar PhiBar
  have hsub : totalChannel (channelBR 0 Hbar) PhiBar hRU hBU -
      stage1TotalChannelEst Hbar PhiBar hRUHat hBU =
      (Hbar * PhiBar).mulVec (hRU - hRUHat) := by
    rw [totalChannel_sub_stage1TotalChannelEst, Matrix.zero_mul, Matrix.zero_mulVec,
      zero_add, sub_self, add_zero]
  rw [channelNmse_def, hsub]
  exact norm_sq_los_ris_error_eq_nmseFactorA1 hbeta haB haR hBU hRU hRUHat hnorm

/-- Expectation-level Stage 1 pure-LoS total-channel NMSE identity: for arbitrary random channels
$(\mathbf{h}^{\mathrm{RU}}, \hat{\mathbf{h}}^{\mathrm{RU}}, \mathbf{h}^{\mathrm{BU}})$ on
$(\Omega, \mu)$ under purely specular RIS-BS propagation ($\tilde{\mathbf{H}}^{\mathrm{BR}} = 0$)
and exact direct UE-BS estimation, the ratio
$\mathbb{E}[\|\mathbf{h}^{\mathrm{TOT}} - \hat{\mathbf{h}}^{\mathrm{TOT}}_{\tau_1}\|_2^2] /
\mathbb{E}[\|\mathbf{h}^{\mathrm{TOT}}\|_2^2]$ equals
$M \bar{\beta}^{\mathrm{BR}} \cdot
\mathbb{E}[|\exp(j \angle \hat{\mathbf{h}}^{\mathrm{RU}\dagger})
(\mathbf{h}^{\mathrm{RU}} - \hat{\mathbf{h}}^{\mathrm{RU}})|^2] /
\mathbb{E}[\|\mathbf{h}^{\mathrm{TOT}}\|_2^2]$. -/
theorem integral_channelNmse_stage1_los_eq {M N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) {betaBarBR : ℝ} (hbeta : 0 ≤ betaBarBR)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    (hRU hRUHat : Ω → Fin N → ℂ) (hBU : Ω → Fin M → ℂ) :
    let Hbar := losChannelBR betaBarBR aB aR
    let PhiBar : Ω → Matrix (Fin N) (Fin N) ℂ := fun w ↦
      optimalRisPhaseDiag aB (hBU w) aR (hRUHat w)
    let expNormSqTOT : ℝ :=
      ∫ w, (∑ m : Fin M,
        ‖totalChannel (channelBR 0 Hbar) (PhiBar w) (hRU w) (hBU w) m‖ ^ 2) ∂mu
    channelNmse
        (∫ w, (∑ m : Fin M,
          ‖(totalChannel (channelBR 0 Hbar) (PhiBar w) (hRU w) (hBU w) -
            stage1TotalChannelEst Hbar (PhiBar w) (hRUHat w) (hBU w)) m‖ ^ 2) ∂mu)
        expNormSqTOT =
      (M : ℝ) * betaBarBR *
        ((∫ w, ‖∑ n : Fin N, star (ProbabilityTheory.unitPhase (hRUHat w n)) *
            (hRU w n - hRUHat w n)‖ ^ 2 ∂mu) / expNormSqTOT) := by
  intro Hbar PhiBar expNormSqTOT
  have hpt : ∀ w : Ω,
      (∑ m : Fin M,
        ‖(totalChannel (channelBR 0 Hbar) (PhiBar w) (hRU w) (hBU w) -
          stage1TotalChannelEst Hbar (PhiBar w) (hRUHat w) (hBU w)) m‖ ^ 2) =
      ((M : ℝ) * betaBarBR) *
        ‖∑ n : Fin N, star (ProbabilityTheory.unitPhase (hRUHat w n)) *
          (hRU w n - hRUHat w n)‖ ^ 2 := fun w ↦ by
    have h := channelNmse_stage1_los_eq hbeta haB haR (hRU w) (hRUHat w) (hBU w) one_ne_zero
    simpa only [channelNmse_def, nmseFactorA1_def, div_one] using h
  rw [channelNmse_def]
  simp_rw [hpt]
  rw [integral_const_mul, mul_div_assoc]

/-- Moderate-$K$ scattered RIS-BS NMSE factor $A_2$ (Section VII, Eq. ):
$A_2 = M \sum_{c=1}^C \sum_{s=1}^S \beta^{\mathrm{BR}}_{c,s}
|\mathbf{a}^{\mathrm{R}\dagger}(\phi^{\mathrm{R}}_{c,s}, \theta^{\mathrm{R}}_{c,s})
\mathrm{diag}(\mathbf{a}^{\mathrm{R}}(\bar{\phi}^{\mathrm{R}}, \bar{\theta}^{\mathrm{R}}))
|\hat{\mathbf{h}}^{\mathrm{RU}}||^2$. -/
noncomputable def nmseFactorA2 {C S N : ℕ} (M : ℕ) (betaBR_cs : Fin C → Fin S → ℝ)
    (aRScatter : Fin C → Fin S → Fin N → ℂ) (aRLos hRUHat : Fin N → ℂ) : ℝ :=
  (M : ℝ) * ∑ c : Fin C, ∑ s : Fin S,
    betaBR_cs c s * ‖∑ n : Fin N, star (aRScatter c s n) * aRLos n * (↑‖hRUHat n‖ : ℂ)‖ ^ 2

/-- Definitional unfolding of `nmseFactorA2`. -/
theorem nmseFactorA2_def {C S N : ℕ} (M : ℕ) (betaBR_cs : Fin C → Fin S → ℝ)
    (aRScatter : Fin C → Fin S → Fin N → ℂ) (aRLos hRUHat : Fin N → ℂ) :
    nmseFactorA2 M betaBR_cs aRScatter aRLos hRUHat =
      (M : ℝ) * ∑ c : Fin C, ∑ s : Fin S,
        betaBR_cs c s *
          ‖∑ n : Fin N, star (aRScatter c s n) * aRLos n * (↑‖hRUHat n‖ : ℂ)‖ ^ 2 := by rfl

/-- The scattered NMSE factor $A_2$ is nonnegative whenever all subray powers
$\beta^{\mathrm{BR}}_{c,s} \ge 0$. -/
theorem nmseFactorA2_nonneg {C S N : ℕ} (M : ℕ) {betaBR_cs : Fin C → Fin S → ℝ}
    (hbeta : ∀ c s, 0 ≤ betaBR_cs c s) (aRScatter : Fin C → Fin S → Fin N → ℂ)
    (aRLos hRUHat : Fin N → ℂ) :
    0 ≤ nmseFactorA2 M betaBR_cs aRScatter aRLos hRUHat := by
  rw [nmseFactorA2_def]
  exact mul_nonneg (Nat.cast_nonneg M) (Finset.sum_nonneg fun c _ ↦
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (hbeta c s) (sq_nonneg _))

/-- Coherent alignment upper bound on $A_2$: for any unit-modulus scattered and LoS RIS steering
vectors, $A_2$ is bounded above by $M (\sum_{c,s} \beta^{\mathrm{BR}}_{c,s})
(\sum_n \|\hat{h}^{\mathrm{RU}}_n\|)^2$, with equality when all scattered rays align with the
LoS direction (`aRScatter c s = aRLos`). -/
theorem nmseFactorA2_le_coherent_max {C S N : ℕ} (M : ℕ) {betaBR_cs : Fin C → Fin S → ℝ}
    (hbeta : ∀ c s, 0 ≤ betaBR_cs c s) {aRScatter : Fin C → Fin S → Fin N → ℂ}
    (haRS : ∀ c s, IsUnitModulusVec (aRScatter c s)) {aRLos : Fin N → ℂ}
    (haRL : IsUnitModulusVec aRLos) (hRUHat : Fin N → ℂ) :
    nmseFactorA2 M betaBR_cs aRScatter aRLos hRUHat ≤
      (M : ℝ) * (∑ c : Fin C, ∑ s : Fin S, betaBR_cs c s) * (∑ n : Fin N, ‖hRUHat n‖) ^ 2 := by
  rw [nmseFactorA2_def]
  have hinner : ∀ c s,
      ‖∑ n : Fin N, star (aRScatter c s n) * aRLos n * (↑‖hRUHat n‖ : ℂ)‖ ≤
        ∑ n : Fin N, ‖hRUHat n‖ := fun c s ↦ by
    calc
      ‖∑ n : Fin N, star (aRScatter c s n) * aRLos n * (↑‖hRUHat n‖ : ℂ)‖ ≤
          ∑ n : Fin N, ‖star (aRScatter c s n) * aRLos n * (↑‖hRUHat n‖ : ℂ)‖ := norm_sum_le _ _
      _ = ∑ n : Fin N, ‖hRUHat n‖ := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_mul, norm_mul, norm_star, norm_eq_one_of_isUnitModulusVec (haRS c s) n,
            norm_eq_one_of_isUnitModulusVec haRL n, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _), one_mul, one_mul]
  have hsq : ∀ c s,
      ‖∑ n : Fin N, star (aRScatter c s n) * aRLos n * (↑‖hRUHat n‖ : ℂ)‖ ^ 2 ≤
        (∑ n : Fin N, ‖hRUHat n‖) ^ 2 := fun c s ↦
    pow_le_pow_left₀ (norm_nonneg _) (hinner c s) 2
  have hsum :
      (∑ c : Fin C, ∑ s : Fin S,
          betaBR_cs c s *
            ‖∑ n : Fin N, star (aRScatter c s n) * aRLos n * (↑‖hRUHat n‖ : ℂ)‖ ^ 2) ≤
        (∑ c : Fin C, ∑ s : Fin S, betaBR_cs c s) * (∑ n : Fin N, ‖hRUHat n‖) ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hsq c s) (hbeta c s)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg M)

/-- At zero angular spread (`aRScatter c s = aRLos`), $A_2$ attains its coherent maximum. -/
theorem nmseFactorA2_eq_coherent_max_of_aligned {C S N : ℕ} (M : ℕ)
    (betaBR_cs : Fin C → Fin S → ℝ) {aRLos : Fin N → ℂ} (haRL : IsUnitModulusVec aRLos)
    (hRUHat : Fin N → ℂ) :
    nmseFactorA2 M betaBR_cs (fun _ _ ↦ aRLos) aRLos hRUHat =
      (M : ℝ) * (∑ c : Fin C, ∑ s : Fin S, betaBR_cs c s) * (∑ n : Fin N, ‖hRUHat n‖) ^ 2 := by
  rw [nmseFactorA2_def]
  have hterm : ∀ n : Fin N,
      star (aRLos n) * aRLos n * (↑‖hRUHat n‖ : ℂ) = (↑‖hRUHat n‖ : ℂ) := fun n ↦ by
    rw [star_mul_self_of_isUnitModulusVec haRL n, one_mul]
  have hnorm :
      ‖∑ n : Fin N, star (aRLos n) * aRLos n * (↑‖hRUHat n‖ : ℂ)‖ = ∑ n : Fin N, ‖hRUHat n‖ := by
    simp_rw [hterm, ← Complex.ofReal_sum]
    rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  simp_rw [hnorm, ← Finset.sum_mul]
  ring

/-- Exact uniform-phase expectation derivation of Eq. : averaging the squared norm
of the unmodeled scattered RIS-BS contribution
$\tilde{\mathbf{H}}^{\mathrm{BR}} \bar{\boldsymbol{\Phi}} \hat{\mathbf{h}}^{\mathrm{RU}}$ over
independent uniform ray phases $\Theta_{c,s} \sim \mathcal{U}[0, 2\pi]$ yields
`nmseFactorA2 M betaBR_cs aRScatter aRLos hRUHat`. -/
theorem integral_norm_sq_scattered_ris_error_eq_nmseFactorA2 {C S M N : ℕ}
    {betaBR_cs : Fin C → Fin S → ℝ} (hbeta : ∀ c s, 0 ≤ betaBR_cs c s)
    {aBScatter : Fin C → Fin S → Fin M → ℂ}
    (haB : ∀ c s, IsUnitModulusVec (aBScatter c s))
    (aRScatter : Fin C → Fin S → Fin N → ℂ) (aBLos hBUHat : Fin M → ℂ)
    (aRLos hRUHat : Fin N → ℂ) :
    (∫ Theta : (Fin C × Fin S) → ℝ,
        (∑ m : Fin M,
          ‖(scatteredChannelBR (fun c s ↦ rayGain (betaBR_cs c s) (Theta (c, s)))
              aBScatter aRScatter *
            optimalRisPhaseDiag aBLos hBUHat aRLos hRUHat).mulVec hRUHat m‖ ^ 2)
        ∂uniformRayPhaseMeasure C S) =
      nmseFactorA2 M betaBR_cs aRScatter aRLos hRUHat := by
  let coeff : Fin C → Fin S → ℂ := fun c s ↦
    alignmentNu aBLos hBUHat *
      ∑ n : Fin N, star (aRScatter c s n) * aRLos n * (↑‖hRUHat n‖ : ℂ)
  let effBeta : Fin C → Fin S → ℝ := fun c s ↦
    betaBR_cs c s * ‖∑ n : Fin N, star (aRScatter c s n) * aRLos n * (↑‖hRUHat n‖ : ℂ)‖ ^ 2
  let effSteer : Fin C → Fin S → Fin M → ℂ := fun c s m ↦
    ProbabilityTheory.unitPhase (coeff c s) * aBScatter c s m
  have hnorm_coeff : ∀ c s,
      ‖coeff c s‖ = ‖∑ n : Fin N, star (aRScatter c s n) * aRLos n * (↑‖hRUHat n‖ : ℂ)‖ := by
    intro c s; dsimp [coeff]; rw [norm_mul, norm_alignmentNu, one_mul]
  have hcoeff_eq : ∀ c s,
      (↑‖coeff c s‖ : ℂ) * ProbabilityTheory.unitPhase (coeff c s) = coeff c s := by
    intro c s
    by_cases hc : coeff c s = 0
    · simp [hc]
    · simp only [ProbabilityTheory.unitPhase_def, hc, ↓reduceIte]
      have hnorm : (↑‖coeff c s‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
      change (↑‖coeff c s‖ : ℂ) * ((↑‖coeff c s‖ : ℂ)⁻¹ * coeff c s) = coeff c s
      field_simp [hnorm]
  have hvec_eq : ∀ (Theta : (Fin C × Fin S) → ℝ) (m : Fin M),
      (scatteredChannelBR (fun c s ↦ rayGain (betaBR_cs c s) (Theta (c, s)))
          aBScatter aRScatter *
        optimalRisPhaseDiag aBLos hBUHat aRLos hRUHat).mulVec hRUHat m =
      clusteredChannelVec (fun c s ↦ rayGain (effBeta c s) (Theta (c, s))) effSteer m := by
    intro Theta m
    have hdiag : (optimalRisPhaseDiag aBLos hBUHat aRLos hRUHat).mulVec hRUHat =
        fun r ↦ (alignmentNu aBLos hBUHat * aRLos r *
            star (ProbabilityTheory.unitPhase (hRUHat r))) * hRUHat r := by
      ext r; rw [optimalRisPhaseDiag_def, Matrix.mulVec_diagonal]
    rw [← Matrix.mulVec_mulVec, hdiag, clusteredChannelVec_apply]
    simp only [Matrix.mulVec, dotProduct, scatteredChannelBR_apply]
    have hswap :
        (∑ n : Fin N,
          (∑ c : Fin C, ∑ s : Fin S,
            rayGain (betaBR_cs c s) (Theta (c, s)) * aBScatter c s m * star (aRScatter c s n)) *
            (alignmentNu aBLos hBUHat * aRLos n *
              star (ProbabilityTheory.unitPhase (hRUHat n)) * hRUHat n)) =
        ∑ c : Fin C, ∑ s : Fin S,
          rayGain (betaBR_cs c s) (Theta (c, s)) * aBScatter c s m * coeff c s := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp [coeff]; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      calc
        rayGain (betaBR_cs c s) (Theta (c, s)) * aBScatter c s m * star (aRScatter c s n) *
            (alignmentNu aBLos hBUHat * aRLos n *
              star (ProbabilityTheory.unitPhase (hRUHat n)) * hRUHat n)
          = rayGain (betaBR_cs c s) (Theta (c, s)) * aBScatter c s m * alignmentNu aBLos hBUHat *
              star (aRScatter c s n) * aRLos n *
              (star (ProbabilityTheory.unitPhase (hRUHat n)) * hRUHat n) := by
              ring
        _ = rayGain (betaBR_cs c s) (Theta (c, s)) * aBScatter c s m *
              (alignmentNu aBLos hBUHat *
                (star (aRScatter c s n) * aRLos n * (↑‖hRUHat n‖ : ℂ))) := by
              rw [ProbabilityTheory.star_unitPhase_mul_self]; ring_nf; rfl
    rw [hswap]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have hsqrt : Real.sqrt (effBeta c s) = Real.sqrt (betaBR_cs c s) * ‖coeff c s‖ := by
      dsimp only [effBeta]
      rw [Real.sqrt_mul (hbeta c s), Real.sqrt_sq (norm_nonneg _), hnorm_coeff]
    dsimp [effSteer]; rw [rayGain_def, rayGain_def, hsqrt, Complex.ofReal_mul]
    calc
      ↑(Real.sqrt (betaBR_cs c s)) * Complex.exp (-Complex.I * ↑(Theta (c, s))) *
          aBScatter c s m * coeff c s
        = ↑(Real.sqrt (betaBR_cs c s)) * Complex.exp (-Complex.I * ↑(Theta (c, s))) *
            aBScatter c s m * ((↑‖coeff c s‖ : ℂ) * ProbabilityTheory.unitPhase (coeff c s)) := by
            rw [hcoeff_eq]
      _ = ↑(Real.sqrt (betaBR_cs c s)) * ↑‖coeff c s‖ *
            Complex.exp (-Complex.I * ↑(Theta (c, s))) *
            (ProbabilityTheory.unitPhase (coeff c s) * aBScatter c s m) := by ring
  have heffSteer_unit : ∀ c s, IsUnitModulusVec (effSteer c s) := fun c s ↦ by
    rw [isUnitModulusVec_iff]; intro m; dsimp [effSteer]
    have hu : ‖ProbabilityTheory.unitPhase (coeff c s)‖ = 1 := by
      have hsq : ‖ProbabilityTheory.unitPhase (coeff c s)‖ ^ 2 = 1 := by
        have hc := congrArg Complex.re (ProbabilityTheory.star_unitPhase_mul (coeff c s))
        rwa [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow,
          Complex.ofReal_re, Complex.one_re] at hc
      nlinarith [norm_nonneg (ProbabilityTheory.unitPhase (coeff c s))]
    rw [norm_mul, hu, one_mul, norm_eq_one_of_isUnitModulusVec (haB c s) m]
  simp_rw [hvec_eq]
  rw [integral_norm_sq_clusteredChannelVec (fun c s ↦ mul_nonneg (hbeta c s) (sq_nonneg _))
    heffSteer_unit, nmseFactorA2_def]

/-- Mean-square (MS) RIS phase error $\frac{1}{N} \sum_{i=1}^N
(\angle \bar{\Phi}_{i,i} - \angle \Phi^*_{i,i})^2$ between configured RIS transmission phases
$\bar{\boldsymbol{\Phi}}$ and ideal perfect-CSI phases $\boldsymbol{\Phi}^*$. -/
noncomputable def risPhaseErrorMS {N : ℕ} (PhiBar PhiOpt : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (Complex.arg (PhiBar i i) - Complex.arg (PhiOpt i i)) ^ 2

/-- Definitional unfolding of `risPhaseErrorMS`. -/
theorem risPhaseErrorMS_def {N : ℕ} (PhiBar PhiOpt : Matrix (Fin N) (Fin N) ℂ) :
    risPhaseErrorMS PhiBar PhiOpt =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (Complex.arg (PhiBar i i) - Complex.arg (PhiOpt i i)) ^ 2 := by
  rfl

/-- The mean-square RIS phase error is always nonnegative. -/
theorem risPhaseErrorMS_nonneg {N : ℕ} (PhiBar PhiOpt : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ risPhaseErrorMS PhiBar PhiOpt :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Ideal RIS phase alignment ($\bar{\boldsymbol{\Phi}} = \boldsymbol{\Phi}^*$) produces zero
mean-square phase error. -/
@[simp] theorem risPhaseErrorMS_self {N : ℕ} (Phi : Matrix (Fin N) (Fin N) ℂ) :
    risPhaseErrorMS Phi Phi = 0 := by simp [risPhaseErrorMS_def]

/-! ### Section VII: Table I Benchmark Propagation Scenarios and Non-Vacuity -/

/-- Physical wireless propagation scenario capturing the array dimensions, inter-element spacings,
coherence block length, angular spread parameters (in degrees), and Rician $K$-factor (in dB) from
Section VII and Table I. -/
@[ext]
structure PropagationScenario where
  /-- Number of base station ULA antennas $M$. -/
  M : ℕ
  /-- Number of horizontal VURA RIS columns $N_y$. -/
  Ny : ℕ
  /-- Number of vertical VURA RIS elements per column $N_z$. -/
  Nz : ℕ
  /-- Coherence interval length $T$ in symbols. -/
  T : ℕ
  /-- BS inter-antenna spacing $d^{\mathrm{B}}$ in wavelengths. -/
  dB : ℝ
  /-- RIS inter-element spacing $d^{\mathrm{R}}$ in wavelengths. -/
  dR : ℝ
  /-- Azimuth cluster central-angle standard deviation $\sigma_\phi$ (degrees). -/
  sigmaPhiDeg : ℝ
  /-- Azimuth subray offset Laplacian scale parameter $\sigma_\Delta$ (degrees). -/
  sigmaDeltaDeg : ℝ
  /-- Elevation cluster central-angle Laplacian scale parameter $\sigma_\theta$ (degrees). -/
  sigmaThetaDeg : ℝ
  /-- Elevation subray offset Laplacian scale parameter $\sigma_\delta$ (degrees). -/
  sigmaSmallDeltaDeg : ℝ
  /-- Rician $K$-factor of the RIS-BS channel in decibels. -/
  kFactorDB : ℝ

/-- Total number of RIS elements $N = N_y N_z$ in a propagation scenario. -/
def PropagationScenario.totalRisElements (sc : PropagationScenario) : ℕ :=
  sc.Ny * sc.Nz

/-- Definitional unfolding of `PropagationScenario.totalRisElements`. -/
theorem PropagationScenario.totalRisElements_def (sc : PropagationScenario) :
    sc.totalRisElements = sc.Ny * sc.Nz := by rfl

/-- Stage 1 pilot length $\tau_1 = N' + 1 = p N_y + 1$ for $p$ active elements per VURA column. -/
def PropagationScenario.stage1Pilots (sc : PropagationScenario) (ptsPerCol : ℕ) : ℕ :=
  activeElementCount sc.Ny ptsPerCol + 1

/-- Definitional unfolding of `PropagationScenario.stage1Pilots`. -/
theorem PropagationScenario.stage1Pilots_def (sc : PropagationScenario) (ptsPerCol : ℕ) :
    sc.stage1Pilots ptsPerCol = activeElementCount sc.Ny ptsPerCol + 1 := by rfl

/-- Table I Scenario 1 (narrow angular spread from $2.53\text{ GHz}$ measurements):
$M = 32$, $N_y = 12$, $N_z = 8$, $T = 400$, $d^{\mathrm{B}} = 0.5$, $d^{\mathrm{R}} = 0.25$,
$(\sigma_\phi, \sigma_\Delta) = (14.4^\circ, 1.9^\circ)$,
$(\sigma_\theta, \sigma_\delta) = (6.24^\circ, 1.37^\circ)$, $K = 10^3\text{ dB}$. -/
noncomputable def scenario1Benchmark : PropagationScenario where
  M := 32
  Ny := 12
  Nz := 8
  T := 400
  dB := 1 / 2
  dR := 1 / 4
  sigmaPhiDeg := 72 / 5
  sigmaDeltaDeg := 19 / 10
  sigmaThetaDeg := 156 / 25
  sigmaSmallDeltaDeg := 137 / 100
  kFactorDB := 1000

/-- Table I Scenario 2 (wide 3GPP angular spread):
$M = 32$, $N_y = 12$, $N_z = 16$, $T = 400$, $d^{\mathrm{B}} = 0.5$, $d^{\mathrm{R}} = 0.5$,
$(\sigma_\phi, \sigma_\Delta) = (31.64^\circ, 6.12^\circ)$,
$(\sigma_\theta, \sigma_\delta) = (24.25^\circ, 1.84^\circ)$, $K = 12\text{ dB}$. -/
noncomputable def scenario2Benchmark : PropagationScenario where
  M := 32
  Ny := 12
  Nz := 16
  T := 400
  dB := 1 / 2
  dR := 1 / 2
  sigmaPhiDeg := 791 / 25
  sigmaDeltaDeg := 153 / 25
  sigmaThetaDeg := 97 / 4
  sigmaSmallDeltaDeg := 46 / 25
  kFactorDB := 12

/-- Scenario 1 has $N = 12 \times 8 = 96$ total RIS elements. -/
theorem scenario1Benchmark_totalRisElements :
    scenario1Benchmark.totalRisElements = 96 := by rfl

/-- Scenario 2 has $N = 12 \times 16 = 192$ total RIS elements. -/
theorem scenario2Benchmark_totalRisElements :
    scenario2Benchmark.totalRisElements = 192 := by rfl

/-- In Scenario 1, Stage 1 pilot counts are $\tau_1 = 13$ ($1$-pt), $25$ ($2$-pt), $37$ ($3$-pt),
and $97$ ($N_z$-pt), all strictly below the coherence block length $T = 400$. -/
theorem scenario1Benchmark_stage1Pilots :
    scenario1Benchmark.stage1Pilots 1 = 13 ∧
    scenario1Benchmark.stage1Pilots 2 = 25 ∧
    scenario1Benchmark.stage1Pilots 3 = 37 ∧
    scenario1Benchmark.stage1Pilots scenario1Benchmark.Nz = 97 := by
  simp only [PropagationScenario.stage1Pilots_def, activeElementCount_def]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- In Scenario 2, Stage 1 pilot counts are $\tau_1 = 13$ ($1$-pt), $25$ ($2$-pt), $37$ ($3$-pt),
and $193$ ($N_z$-pt). -/
theorem scenario2Benchmark_stage1Pilots :
    scenario2Benchmark.stage1Pilots 1 = 13 ∧
    scenario2Benchmark.stage1Pilots 2 = 25 ∧
    scenario2Benchmark.stage1Pilots 3 = 37 ∧
    scenario2Benchmark.stage1Pilots scenario2Benchmark.Nz = 193 := by
  simp only [PropagationScenario.stage1Pilots_def, activeElementCount_def]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Active-element acceleration factor for Scenario 2 under $1$-pt interpolation: estimating
$N' = N_y = 12$ active elements instead of all $N = 192$ elements reduces active RIS estimation
dimension by an exact factor of $16 = 192 / 12$. -/
theorem scenario2Benchmark_onePt_acceleration :
    scenario2Benchmark.totalRisElements / activeElementCount scenario2Benchmark.Ny 1 = 16 ∧
    scenario2Benchmark.totalRisElements = 16 * activeElementCount scenario2Benchmark.Ny 1 := by
  simp only [PropagationScenario.totalRisElements_def, activeElementCount_def]
  exact ⟨rfl, rfl⟩

/-- Intended-domain non-vacuity instantiation on `scenario1Benchmark` and
`benchmarkCellGeometry 50`: concrete BS ULA and RIS VURA steering vectors, specular LoS pathloss
from the cell geometry, and the exact Gaussian phase-error mean SNR identity hold jointly with
strictly positive cell-zone validity and pathloss. -/
theorem scenario1Benchmark_meanSnr_identity (rhoD sigmaE : ℝ)
    (hBU : Fin scenario1Benchmark.M → ℂ)
    (hRU : Fin (scenario1Benchmark.Ny * scenario1Benchmark.Nz) → ℂ) :
    let geom := benchmarkCellGeometry 50
    let betaBR := pathloss 1 1 geom.dBR 1 2
    let aB := bsSteeringVec scenario1Benchmark.M scenario1Benchmark.dB (Real.pi / 6) (Real.pi / 2)
    let aR := risSteeringVecFlat scenario1Benchmark.Ny scenario1Benchmark.Nz
      scenario1Benchmark.dR (Real.pi / 6) (Real.pi / 2)
    geom.InValidZone ∧ 0 < betaBR ∧
      (∫ e : Fin (scenario1Benchmark.Ny * scenario1Benchmark.Nz) → ℝ,
          rhoD * (∑ m : Fin scenario1Benchmark.M,
            ‖totalChannel (losChannelBR betaBR aB aR)
              (perturbedRisPhaseDiag aB hBU aR hRU e) hRU hBU m‖ ^ 2)
          ∂gaussianPhaseErrorMeasure (scenario1Benchmark.Ny * scenario1Benchmark.Nz) sigmaE) =
        rhoD * ((∑ m : Fin scenario1Benchmark.M, ‖hBU m‖ ^ 2) +
          2 * Real.sqrt betaBR * ‖∑ m : Fin scenario1Benchmark.M, star (aB m) * hBU m‖ *
            (∑ n : Fin (scenario1Benchmark.Ny * scenario1Benchmark.Nz), ‖hRU n‖) *
            Real.exp (-sigmaE ^ 2 / 2) +
          betaBR * (scenario1Benchmark.M : ℝ) *
            ((∑ n : Fin (scenario1Benchmark.Ny * scenario1Benchmark.Nz), ‖hRU n‖ ^ 2) +
              (∑ n : Fin (scenario1Benchmark.Ny * scenario1Benchmark.Nz),
                ∑ n' ∈ Finset.univ.erase n, ‖hRU n‖ * ‖hRU n'‖) *
                Real.exp (-sigmaE ^ 2))) := by
  dsimp only
  have hgeom : (benchmarkCellGeometry 50).InValidZone :=
    benchmarkCellGeometry_inValidZone (by norm_num) (by norm_num)
  have hdBR : 0 < (benchmarkCellGeometry 50).dBR :=
    (CellGeometry.inValidZone_iff _).mp hgeom |>.2.2.2.1
  have hbeta_pos : 0 < pathloss 1 1 (benchmarkCellGeometry 50).dBR 1 2 :=
    pathloss_pos zero_lt_one zero_lt_one hdBR zero_lt_one 2
  refine ⟨hgeom, hbeta_pos, ?_⟩
  exact integral_meanSnr_perturbedRisPhaseDiag rhoD (le_of_lt hbeta_pos)
    (isUnitModulusVec_bsSteeringVec _ _ _ _)
    (isUnitModulusVec_risSteeringVecFlat _ _ _ _ _) hBU hRU sigmaE

/-- Intended-domain joint non-vacuity instantiation on `scenario1Benchmark` ($M = 32$, $N_y = 12$,
$N_z = 8$, $C = 3$ clusters, $S = 5$ subrays per cluster for both UE-BS and UE-RIS links) and
`benchmarkCellGeometry 50`: cell-zone validity, strictly positive RIS-BS and UE-BS pathlosses,
and the joint clustered-channel mean SNR lower bound hold simultaneously with all measurability,
integrability, and channel-power assumptions discharged automatically. -/
theorem scenario1Benchmark_joint_meanSnr_clustered_ge_lowerBound {rhoD : ℝ} (hrho : 0 ≤ rhoD)
    (sigmaE : ℝ) (phiBU thetaBU phiRU thetaRU : Fin 3 → Fin 5 → ℝ) :
    let geom := benchmarkCellGeometry 50
    let betaBR := pathloss 1 1 geom.dBR 1 2
    let betaBU := pathloss 1 1 geom.dBU 1 (37 / 10)
    let betaRU := pathloss 1 1 geom.dRU 1 (37 / 10)
    let betaBU_cs : Fin 3 → Fin 5 → ℝ := fun c _s ↦ subrayPower (clusterPower betaBU (1 / 10) c) 5
    let betaRU_cs : Fin 3 → Fin 5 → ℝ := fun c _s ↦ subrayPower (clusterPower betaRU (1 / 10) c) 5
    let aB := bsSteeringVec scenario1Benchmark.M scenario1Benchmark.dB (Real.pi / 6) (Real.pi / 2)
    let aR := risSteeringVecFlat scenario1Benchmark.Ny scenario1Benchmark.Nz
      scenario1Benchmark.dR (Real.pi / 6) (Real.pi / 2)
    let aBU := fun c s ↦
      bsSteeringVec scenario1Benchmark.M scenario1Benchmark.dB (phiBU c s) (thetaBU c s)
    let aRU := fun c s ↦ risSteeringVecFlat scenario1Benchmark.Ny scenario1Benchmark.Nz
      scenario1Benchmark.dR (phiRU c s) (thetaRU c s)
    let hBU : ((Fin 3 × Fin 5) → ℝ) → Fin scenario1Benchmark.M → ℂ := fun Th ↦
      clusteredChannelVec (fun c s ↦ rayGain (betaBU_cs c s) (Th (c, s))) aBU
    let hRU : ((Fin 3 × Fin 5) → ℝ) → Fin (scenario1Benchmark.Ny * scenario1Benchmark.Nz) → ℂ :=
      fun Th ↦ clusteredChannelVec (fun c s ↦ rayGain (betaRU_cs c s) (Th (c, s))) aRU
    geom.InValidZone ∧ 0 < betaBR ∧ 0 < betaBU ∧
      meanSnrLowerBound rhoD ((scenario1Benchmark.M : ℝ) * betaBU)
          (2 * Real.sqrt betaBR *
            (∫ w, ‖∑ m : Fin scenario1Benchmark.M, star (aB m) * hBU w m‖
              ∂uniformRayPhaseMeasure 3 5) *
            (∫ w, (∑ n : Fin (scenario1Benchmark.Ny * scenario1Benchmark.Nz), ‖hRU w n‖)
              ∂uniformRayPhaseMeasure 3 5))
          (betaBR * (scenario1Benchmark.M : ℝ) *
            (∫ w, (∑ n : Fin (scenario1Benchmark.Ny * scenario1Benchmark.Nz), ‖hRU w n‖) ^ 2
              ∂uniformRayPhaseMeasure 3 5)) sigmaE ≤
        ∫ z : (((Fin 3 × Fin 5) → ℝ) × ((Fin 3 × Fin 5) → ℝ)) ×
            (Fin (scenario1Benchmark.Ny * scenario1Benchmark.Nz) → ℝ),
          rhoD * (∑ m : Fin scenario1Benchmark.M,
            ‖totalChannel (losChannelBR betaBR aB aR)
              (perturbedRisPhaseDiag aB (hBU z.1.1) aR (hRU z.1.2) z.2)
              (hRU z.1.2) (hBU z.1.1) m‖ ^ 2)
          ∂(((uniformRayPhaseMeasure 3 5).prod (uniformRayPhaseMeasure 3 5)).prod
            (gaussianPhaseErrorMeasure (scenario1Benchmark.Ny * scenario1Benchmark.Nz) sigmaE)) :=
  by
  dsimp only
  have hgeom : (benchmarkCellGeometry 50).InValidZone :=
    benchmarkCellGeometry_inValidZone (by norm_num) (by norm_num)
  have hzone := (CellGeometry.inValidZone_iff _).mp hgeom
  have hdBR : 0 < (benchmarkCellGeometry 50).dBR := hzone.2.2.2.1
  have hdBU : 0 < (benchmarkCellGeometry 50).dBU := hzone.2.2.2.2.1
  have hdRU : 0 < (benchmarkCellGeometry 50).dRU := hzone.2.2.2.2.2
  have hbetaBR : 0 < pathloss 1 1 (benchmarkCellGeometry 50).dBR 1 2 :=
    pathloss_pos zero_lt_one zero_lt_one hdBR zero_lt_one 2
  have hbetaBU : 0 < pathloss 1 1 (benchmarkCellGeometry 50).dBU 1 (37 / 10) :=
    pathloss_pos zero_lt_one zero_lt_one hdBU zero_lt_one (37 / 10)
  have hbetaRU : 0 < pathloss 1 1 (benchmarkCellGeometry 50).dRU 1 (37 / 10) :=
    pathloss_pos zero_lt_one zero_lt_one hdRU zero_lt_one (37 / 10)
  have hBU_nn : ∀ (c : Fin 3) (_s : Fin 5),
      0 ≤ subrayPower (clusterPower (pathloss 1 1 (benchmarkCellGeometry 50).dBU 1 (37 / 10))
        (1 / 10) c) 5 := fun c _s ↦
    subrayPower_nonneg (clusterPower_nonneg (le_of_lt hbetaBU) (by norm_num) c) 5
  have hRU_nn : ∀ (c : Fin 3) (_s : Fin 5),
      0 ≤ subrayPower (clusterPower (pathloss 1 1 (benchmarkCellGeometry 50).dRU 1 (37 / 10))
        (1 / 10) c) 5 := fun c _s ↦
    subrayPower_nonneg (clusterPower_nonneg (le_of_lt hbetaRU) (by norm_num) c) 5
  have hsumBU :
      (∑ c : Fin 3, ∑ _s : Fin 5,
        subrayPower (clusterPower (pathloss 1 1 (benchmarkCellGeometry 50).dBU 1 (37 / 10))
          (1 / 10) c) 5) =
      pathloss 1 1 (benchmarkCellGeometry 50).dBU 1 (37 / 10) := by
    simp_rw [sum_subrayPower (by norm_num : (5 : ℕ) ≠ 0)]
    exact sum_clusterPower (by norm_num) (by norm_num) _
  refine ⟨hgeom, hbetaBR, hbetaBU, ?_⟩
  exact integral_joint_meanSnr_clustered_ge_lowerBound hrho _ (le_of_lt hbetaBR) hBU_nn hsumBU
    hRU_nn (isUnitModulusVec_bsSteeringVec _ _ _ _)
    (isUnitModulusVec_risSteeringVecFlat _ _ _ _ _)
    (fun c s ↦ isUnitModulusVec_bsSteeringVec _ _ _ _)
    (fun c s ↦ isUnitModulusVec_risSteeringVecFlat _ _ _ _ _) sigmaE

/-- Intended-domain non-vacuity instantiation on `scenario2Benchmark` ($M = 32$, $N = 192$,
$C = 2$ clusters, $S = 2$ subrays per cluster): concrete ray-based RIS-BS scattering expectation
equals `nmseFactorA2` and obeys the coherent alignment bound. -/
theorem scenario2Benchmark_a2_coherent_bound (phiScat thetaScat : Fin 2 → Fin 2 → ℝ)
    (hBUHat : Fin scenario2Benchmark.M → ℂ)
    (hRUHat : Fin (scenario2Benchmark.Ny * scenario2Benchmark.Nz) → ℂ) :
    let geom := benchmarkCellGeometry 50
    let betaTotal := pathloss 1 1 geom.dBR 1 2
    let betaScat := scatteredPathloss (10 ^ (scenario2Benchmark.kFactorDB / 10)) betaTotal
    let betaCS : Fin 2 → Fin 2 → ℝ := fun c _s ↦ subrayPower (clusterPower betaScat (1 / 10) c) 2
    let aBScat := fun c s ↦
      bsSteeringVec scenario2Benchmark.M scenario2Benchmark.dB (phiScat c s) (thetaScat c s)
    let aRScat := fun c s ↦ risSteeringVecFlat scenario2Benchmark.Ny scenario2Benchmark.Nz
      scenario2Benchmark.dR (phiScat c s) (thetaScat c s)
    let aBLos := bsSteeringVec scenario2Benchmark.M scenario2Benchmark.dB 0 (Real.pi / 2)
    let aRLos := risSteeringVecFlat scenario2Benchmark.Ny scenario2Benchmark.Nz
      scenario2Benchmark.dR 0 (Real.pi / 2)
    geom.InValidZone ∧ 0 < betaScat ∧
      (∫ Theta : (Fin 2 × Fin 2) → ℝ,
          (∑ m : Fin scenario2Benchmark.M,
            ‖(scatteredChannelBR (fun c s ↦ rayGain (betaCS c s) (Theta (c, s)))
                aBScat aRScat *
              optimalRisPhaseDiag aBLos hBUHat aRLos hRUHat).mulVec hRUHat m‖ ^ 2)
          ∂uniformRayPhaseMeasure 2 2) =
        nmseFactorA2 scenario2Benchmark.M betaCS aRScat aRLos hRUHat ∧
      nmseFactorA2 scenario2Benchmark.M betaCS aRScat aRLos hRUHat ≤
        (scenario2Benchmark.M : ℝ) * (∑ c : Fin 2, ∑ s : Fin 2, betaCS c s) *
          (∑ n : Fin (scenario2Benchmark.Ny * scenario2Benchmark.Nz), ‖hRUHat n‖) ^ 2 := by
  dsimp only
  have hgeom : (benchmarkCellGeometry 50).InValidZone :=
    benchmarkCellGeometry_inValidZone (by norm_num) (by norm_num)
  have hdBR : 0 < (benchmarkCellGeometry 50).dBR :=
    (CellGeometry.inValidZone_iff _).mp hgeom |>.2.2.2.1
  have hbetaTot : 0 < pathloss 1 1 (benchmarkCellGeometry 50).dBR 1 2 :=
    pathloss_pos zero_lt_one zero_lt_one hdBR zero_lt_one 2
  have hK : 0 ≤ (10 : ℝ) ^ (scenario2Benchmark.kFactorDB / 10) := by positivity
  have hbetaScat : 0 < scatteredPathloss ((10 : ℝ) ^ (scenario2Benchmark.kFactorDB / 10))
      (pathloss 1 1 (benchmarkCellGeometry 50).dBR 1 2) := by
    rw [scatteredPathloss_def]; positivity
  have hbetaCS : ∀ c _s : Fin 2, 0 ≤ subrayPower
      (clusterPower (scatteredPathloss ((10 : ℝ) ^ (scenario2Benchmark.kFactorDB / 10))
        (pathloss 1 1 (benchmarkCellGeometry 50).dBR 1 2)) (1 / 10) c) 2 := fun c _s ↦
    subrayPower_nonneg (clusterPower_nonneg (le_of_lt hbetaScat) (by norm_num) c) 2
  refine ⟨hgeom, hbetaScat, ?_, ?_⟩
  · exact integral_norm_sq_scattered_ris_error_eq_nmseFactorA2 hbetaCS
      (fun c s ↦ isUnitModulusVec_bsSteeringVec _ _ _ _) _ _ hBUHat _ hRUHat
  · exact nmseFactorA2_le_coherent_max scenario2Benchmark.M hbetaCS
      (fun c s ↦ isUnitModulusVec_risSteeringVecFlat _ _ _ _ _)
      (isUnitModulusVec_risSteeringVecFlat _ _ _ _ _) hRUHat

end Papers.arxiv_2210_09605
