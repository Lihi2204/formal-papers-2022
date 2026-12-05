module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Zaid Abdullah,
   Pandelis Kourtessis, Steven Kisseleff, and Ioannis Krikidis, "Coverage Probability of STAR-RIS
   assisted Massive MIMO systems with Correlation and Phase Errors", arXiv:2205.15710 (v1),
   https://arxiv.org/abs/2205.15710v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15710.Coverage

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Passive Beamforming Problem `(P1)` and Existence of Global Maximizers

This module formalizes the passive beamforming optimization problem `(P1)` (Section III.C,
Eq. (10)) under both the Energy Splitting (ES) and Mode Switching (MS) protocols for Anastasios
Papazafeiropoulos, Zaid Abdullah, Pandelis Kourtessis, Steven Kisseleff, and Ioannis Krikidis,
*"Coverage Probability of STAR-RIS assisted Massive MIMO systems with Correlation and Phase
Errors"* (`arXiv:2205.15710v1`):

1. **Zero-guarded coverage objective and periodic phase wrapping**:
   `Papers.arxiv_2205_15710.regularizedCoverage`,
   `Papers.arxiv_2205_15710.regularizedStarRISCoverage`,
   `Papers.arxiv_2205_15710.regularizedTotalCoverage`, and
   `Papers.arxiv_2205_15710.wrapPhase` (`[0, 2π)` periodic representative preserving `pbmDiag` and
   `pbmMatrix`),
   eliminating Lean's `T / 0 = 0` jump discontinuity at zero SNR (`β^k = 0`).
2. **Continuity of closed-form SNR on positive-semidefinite cascaded covariances**:
   `Papers.arxiv_2205_15710.closedFormSNR_le_trace_div`,
   `Papers.arxiv_2205_15710.continuous_pbmDiag`,
   `Papers.arxiv_2205_15710.continuous_cascadedCovariance_pbm`, and
   `Papers.arxiv_2205_15710.continuousOn_closedFormSNR_pbm`
   (including points where `tr(R̄_k) = 0` when `σ₀ > 0`).
3. **Compactness of ES/MS parameter boxes and global maximizer existence for `(P1)`**:
   `Papers.arxiv_2205_15710.esParamSet`, `Papers.arxiv_2205_15710.msParamSet`,
   `Papers.arxiv_2205_15710.exists_global_maximizer_P1_es`,
   `Papers.arxiv_2205_15710.exists_global_maximizer_P1_ms`,
   `Papers.arxiv_2205_15710.exists_global_maximizer_total_es`, and
   `Papers.arxiv_2205_15710.exists_global_maximizer_total_ms`, together with the optimal protocol
   ordering
   `Conventional RIS ≤ MS ≤ ES`.
4. **Fixed-amplitude phase optimization for alternating optimization of `(P1)`**:
   `Papers.arxiv_2205_15710.phaseBoxSet`,
   `Papers.arxiv_2205_15710.exists_phase_maximizer_P1`, and
   `Papers.arxiv_2205_15710.exists_phase_maximizer_P1_config`.

## Main declarations

* `Papers.arxiv_2205_15710.regularizedCoverage`,
  `Papers.arxiv_2205_15710.continuous_regularizedCoverage`, `Papers.arxiv_2205_15710.wrapPhase`
* `Papers.arxiv_2205_15710.regularizedStarRISCoverage`,
  `Papers.arxiv_2205_15710.regularizedTotalCoverage`
* `Papers.arxiv_2205_15710.mkStarRISConfig`,
  `Papers.arxiv_2205_15710.closedFormSNR_le_trace_div`,
  `Papers.arxiv_2205_15710.continuousOn_closedFormSNR_pbm`
* `Papers.arxiv_2205_15710.esParamSet`, `Papers.arxiv_2205_15710.msParamSet`,
  `Papers.arxiv_2205_15710.phaseBoxSet`
* `Papers.arxiv_2205_15710.exists_global_maximizer_P1_es`,
  `Papers.arxiv_2205_15710.exists_global_maximizer_P1_ms`,
  `Papers.arxiv_2205_15710.exists_global_maximizer_total_es`,
  `Papers.arxiv_2205_15710.exists_global_maximizer_total_ms`
* `Papers.arxiv_2205_15710.exists_phase_maximizer_P1`,
  `Papers.arxiv_2205_15710.exists_phase_maximizer_P1_config`

## Source correspondence

* Section III.C (`(P1)` Eq. (10), ES & MS feasible sets, alternating phase optimization):
  `regularizedStarRISCoverage`, `regularizedTotalCoverage`, `mkStarRISConfig`, `esParamSet`,
  `msParamSet`, `phaseBoxSet`, `exists_global_maximizer_P1_es`, `exists_global_maximizer_P1_ms`,
  `exists_global_maximizer_total_es`, `exists_global_maximizer_total_ms`,
  `exists_phase_maximizer_P1`, `exists_phase_maximizer_P1_config`.

## Formalization Notes

* See `Papers/arxiv_2205_15710/GradientAscent.lean`, `Papers/arxiv_2205_15710/ErrataWitnesses.lean`,
  and `Papers/arxiv_2205_15710/README.md` (`## Formalization Notes`) for discrepancies in the
  Lemma 1 interference gradient (Eq. (16)) and PGA projection amplitude (Eq. (12)).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ComplexOrder Topology NNReal Matrix

namespace Papers.arxiv_2205_15710

/-! ### Section 1: Zero-Guarded Coverage Objective and Periodic Phase Wrapping -/

/-- Zero-guarded coverage probability function `P_c(γ, T, L)` extending `coverageApprox` by its
right-hand limit `0` (for `T > 0`) or `1` (for `T ≤ 0`) on `γ ≤ 0`, avoiding Lean's `T / 0 = 0`
jump discontinuity when all RIS elements are allocated to the opposite user (`β^k = 0`). -/
def regularizedCoverage (L : ℕ) (γ T : ℝ) : ℝ :=
  if γ ≤ 0 then (if T ≤ 0 then 1 else 0) else coverageApprox L γ T

lemma regularizedCoverage_def (L : ℕ) (γ T : ℝ) :
    regularizedCoverage L γ T =
      if γ ≤ 0 then (if T ≤ 0 then 1 else 0) else coverageApprox L γ T := rfl

lemma regularizedCoverage_eq_of_pos (L : ℕ) {γ : ℝ} (hγ : 0 < γ) (T : ℝ) :
    regularizedCoverage L γ T = coverageApprox L γ T :=
  ite_eq_right (not_le.mpr hγ)

lemma regularizedCoverage_eq_of_nonpos (L : ℕ) {γ : ℝ} (hγ : γ ≤ 0) (T : ℝ) :
    regularizedCoverage L γ T = if T ≤ 0 then 1 else 0 :=
  ite_eq_left hγ

theorem regularizedCoverage_nonneg (L : ℕ) (γ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ regularizedCoverage L γ T := by
  rcases le_or_gt γ 0 with hγ | hγ
  · rw [regularizedCoverage_eq_of_nonpos L hγ T]
    split_ifs <;> norm_num
  · rw [regularizedCoverage_eq_of_pos L hγ T]
    exact coverageApprox_nonneg L hγ hT

theorem regularizedCoverage_le_one (L : ℕ) (γ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    regularizedCoverage L γ T ≤ 1 := by
  rcases le_or_gt γ 0 with hγ | hγ
  · rw [regularizedCoverage_eq_of_nonpos L hγ T]
    split_ifs <;> norm_num
  · rw [regularizedCoverage_eq_of_pos L hγ T]
    exact coverageApprox_le_one L hγ hT

/-- For `L ≥ 1` and `T > 0`, `γ ↦ regularizedCoverage L γ T` is continuous on all of `ℝ`. -/
theorem continuous_regularizedCoverage {L : ℕ} (hL : 1 ≤ L) {T : ℝ} (hT : 0 < T) :
    Continuous (fun γ : ℝ ↦ regularizedCoverage L γ T) := by
  have hη : 0 < alzerEta L := alzerEta_pos hL
  rw [continuous_iff_continuousAt]
  intro γ
  rcases lt_trichotomy γ 0 with hlt | rfl | hgt
  · have hev : (fun x : ℝ ↦ regularizedCoverage L x T) =ᶠ[𝓝 γ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hlt] with x hx
      rw [regularizedCoverage_eq_of_nonpos L hx.le T, ite_eq_right (not_le.mpr hT)]
    exact continuousAt_const.congr hev.symm
  · rw [ContinuousAt, regularizedCoverage_eq_of_nonpos L le_rfl T, ite_eq_right (not_le.mpr hT)]
    have hlim_pos : Tendsto (fun x : ℝ ↦ 1 - (1 - Real.exp (-alzerEta L * T / x)) ^ L)
        (𝓝[>] 0) (𝓝 0) := by
      have hdiv : Tendsto (fun x : ℝ ↦ (-alzerEta L * T) / x) (𝓝[>] 0) atBot := by
        have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
        have hmul := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos hη hT)) hinv
        simpa [div_eq_mul_inv] using hmul
      have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-alzerEta L * T / x)) (𝓝[>] 0) (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hdiv
      have hpow : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-alzerEta L * T / x)) ^ L)
          (𝓝[>] 0) (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).pow L
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
    have hnhds : 𝓝 (0 : ℝ) = 𝓝[≤] 0 ⊔ 𝓝[>] 0 := by
      rw [← nhdsWithin_union, Set.Iic_union_Ioi, nhdsWithin_univ]
    conv_lhs => rw [hnhds]
    rw [tendsto_sup]
    refine ⟨?_, ?_⟩
    · have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝[≤] 0] fun x : ℝ ↦ regularizedCoverage L x T := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [regularizedCoverage_eq_of_nonpos L hx T, ite_eq_right (not_le.mpr hT)]
      exact (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[≤] 0) (𝓝 0)).congr' hev
    · have hev : (fun x : ℝ ↦ 1 - (1 - Real.exp (-alzerEta L * T / x)) ^ L) =ᶠ[𝓝[>] 0]
          fun x : ℝ ↦ regularizedCoverage L x T := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [regularizedCoverage_eq_of_pos L hx T, coverageApprox_eq_one_sub_pow]
      exact hlim_pos.congr' hev
  · have hev : (fun x : ℝ ↦ regularizedCoverage L x T) =ᶠ[𝓝 γ]
        fun x : ℝ ↦ 1 - (1 - Real.exp (-alzerEta L * T / x)) ^ L := by
      filter_upwards [eventually_gt_nhds hgt] with x hx
      rw [regularizedCoverage_eq_of_pos L hx T, coverageApprox_eq_one_sub_pow]
    have hcont : ContinuousAt (fun x : ℝ ↦ 1 - (1 - Real.exp (-alzerEta L * T / x)) ^ L) γ := by
      refine continuousAt_const.sub (ContinuousAt.pow ?_ L)
      refine continuousAt_const.sub (Real.continuous_exp.continuousAt.comp ?_)
      exact ContinuousAt.div continuousAt_const continuousAt_id hgt.ne'
    exact hcont.congr hev.symm

/-- For `L ≥ 1` and `T > 0`, `γ ↦ regularizedCoverage L γ T` is monotone on all of `ℝ` and
strictly increasing on `[0, ∞)`. -/
theorem regularizedCoverage_monotone {L : ℕ} (hL : 1 ≤ L) {T : ℝ} (hT : 0 < T) :
    Monotone (fun γ : ℝ ↦ regularizedCoverage L γ T) := by
  intro γ₁ γ₂ hle
  dsimp only
  rcases le_or_gt γ₁ 0 with h₁ | h₁
  · rw [regularizedCoverage_eq_of_nonpos L h₁ T, ite_eq_right (not_le.mpr hT)]
    exact regularizedCoverage_nonneg L γ₂ hT.le
  · have h₂ : 0 < γ₂ := lt_of_lt_of_le h₁ hle
    rw [regularizedCoverage_eq_of_pos L h₁ T, regularizedCoverage_eq_of_pos L h₂ T]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (coverageApprox_strictMono_snr hL hT h₁ hlt).le

theorem regularizedCoverage_strictMonoOn {L : ℕ} (hL : 1 ≤ L) {T : ℝ} (hT : 0 < T) :
    StrictMonoOn (fun γ : ℝ ↦ regularizedCoverage L γ T) (Set.Ici 0) := by
  intro γ₁ h₁ γ₂ h₂ hlt
  dsimp only
  have hγ₂ : 0 < γ₂ := lt_of_le_of_lt h₁ hlt
  rcases eq_or_lt_of_le h₁ with rfl | hγ₁
  · rw [regularizedCoverage_eq_of_nonpos L le_rfl T, ite_eq_right (not_le.mpr hT),
      regularizedCoverage_eq_of_pos L hγ₂ T, coverageApprox_eq_one_sub_pow]
    have hexp_pos : 0 < Real.exp (-alzerEta L * T / γ₂) := Real.exp_pos _
    have hbase : 1 - Real.exp (-alzerEta L * T / γ₂) < 1 := by linarith
    have hbase_nn : 0 ≤ 1 - Real.exp (-alzerEta L * T / γ₂) := by
      have hexp_le : Real.exp (-alzerEta L * T / γ₂) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (alzerEta_pos hL).le) hT.le) hγ₂.le
      linarith
    have hpow : (1 - Real.exp (-alzerEta L * T / γ₂)) ^ L < 1 :=
      pow_lt_one₀ hbase_nn hbase (by omega)
    linarith
  · rw [regularizedCoverage_eq_of_pos L hγ₁ T, regularizedCoverage_eq_of_pos L hγ₂ T]
    exact coverageApprox_strictMono_snr hL hT hγ₁ hlt

/-- Zero-guarded single-user coverage probability. -/
def regularizedStarRISCoverage {M N : ℕ} (L : ℕ) (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ_k : Matrix (Fin N) (Fin N) ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ T : ℝ) : ℝ :=
  regularizedCoverage L (closedFormSNR (cascadedCovariance β_k G Φ_k R m) σ₀) T

lemma regularizedStarRISCoverage_def {M N : ℕ} (L : ℕ) (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (Φ_k : Matrix (Fin N) (Fin N) ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ T : ℝ) :
    regularizedStarRISCoverage L β_k G Φ_k R m σ₀ T =
      regularizedCoverage L (closedFormSNR (cascadedCovariance β_k G Φ_k R m) σ₀) T := rfl

lemma regularizedStarRISCoverage_eq_of_snr_pos {M N : ℕ} (L : ℕ) (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ T : ℝ)
    (hsnr : 0 < closedFormSNR (cascadedCovariance β_k G Φ_k R m) σ₀) :
    regularizedStarRISCoverage L β_k G Φ_k R m σ₀ T =
      starRISCoverage L β_k G Φ_k R m σ₀ T := by
  rw [regularizedStarRISCoverage_def, starRISCoverage_def,
    regularizedCoverage_eq_of_pos L hsnr T]

/-- Zero-guarded total STAR-RIS sum coverage probability `P_c^t + P_c^r`. -/
def regularizedTotalCoverage {M N : ℕ} (L : ℕ) (β_t β_r : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (cfg : StarRISConfig N) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ T : ℝ) : ℝ :=
  regularizedStarRISCoverage L β_t G (cfg.pbm .transmit) R m σ₀ T +
    regularizedStarRISCoverage L β_r G (cfg.pbm .reflect) R m σ₀ T

lemma regularizedTotalCoverage_def {M N : ℕ} (L : ℕ) (β_t β_r : ℝ) (G : Matrix (Fin M) (Fin N) ℂ)
    (cfg : StarRISConfig N) (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ T : ℝ) :
    regularizedTotalCoverage L β_t β_r G cfg R m σ₀ T =
      regularizedStarRISCoverage L β_t G (cfg.pbm .transmit) R m σ₀ T +
        regularizedStarRISCoverage L β_r G (cfg.pbm .reflect) R m σ₀ T := rfl

/-- Wraps any real phase angle modulo `2π` into `[0, 2π)`. -/
def wrapPhase (x : ℝ) : ℝ :=
  x - 2 * Real.pi * ↑⌊x / (2 * Real.pi)⌋

lemma wrapPhase_def (x : ℝ) :
    wrapPhase x = x - 2 * Real.pi * ↑⌊x / (2 * Real.pi)⌋ := rfl

theorem wrapPhase_mem_Ico (x : ℝ) : wrapPhase x ∈ Set.Ico 0 (2 * Real.pi) := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hle : (⌊x / (2 * Real.pi)⌋ : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
  have hlt : x / (2 * Real.pi) < (⌊x / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : (⌊x / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ x := (le_div_iff₀ hpi).mp hle
  have h2 : x < ((⌊x / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ hpi).mp hlt
  rw [wrapPhase_def]
  exact ⟨by linarith, by linarith⟩

theorem wrapPhase_eq_self {x : ℝ} (hx : x ∈ Set.Ico 0 (2 * Real.pi)) :
    wrapPhase x = x := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hfl : ⌊x / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_iff]
    exact ⟨by simp [div_nonneg hx.1 hpi.le], by simpa using (div_lt_one hpi).mpr hx.2⟩
  simp [wrapPhase_def, hfl]

theorem cexp_I_wrapPhase (x : ℝ) :
    Complex.exp (Complex.I * (wrapPhase x : ℂ)) = Complex.exp (Complex.I * (x : ℂ)) := by
  have hdecomp :
      (x : ℂ) = (wrapPhase x : ℂ) + (⌊x / (2 * Real.pi)⌋ : ℂ) * (2 * Real.pi : ℂ) := by
    rw [wrapPhase_def]
    push_cast
    ring
  have hper : Complex.exp (Complex.I * ((⌊x / (2 * Real.pi)⌋ : ℂ) * (2 * Real.pi : ℂ))) = 1 := by
    have hmul : Complex.I * ((⌊x / (2 * Real.pi)⌋ : ℂ) * (2 * Real.pi : ℂ)) =
        (⌊x / (2 * Real.pi)⌋ : ℂ) * (2 * ↑Real.pi * Complex.I) := by ring
    rw [hmul, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  conv_rhs => rw [hdecomp, mul_add, Complex.exp_add, hper, mul_one]

theorem pbmDiag_wrapPhase {N : ℕ} (β φ : Fin N → ℝ) :
    pbmDiag β (fun n ↦ wrapPhase (φ n)) = pbmDiag β φ := by
  funext n
  simp only [pbmDiag_apply, cexp_I_wrapPhase]

theorem pbmMatrix_wrapPhase {N : ℕ} (β φ : Fin N → ℝ) :
    pbmMatrix β (fun n ↦ wrapPhase (φ n)) = pbmMatrix β φ := by
  rw [pbmMatrix_def, pbmMatrix_def, pbmDiag_wrapPhase]

/-- Constructs a feasible `StarRISConfig N` from transmit amplitudes `β_t ∈ [0, 1]^N` and
arbitrary real phase vectors `φ_t, φ_r : Fin N → ℝ` (wrapped into `[0, 2π)`). -/
def mkStarRISConfig {N : ℕ} (β_t φ_t φ_r : Fin N → ℝ)
    (hβ0 : ∀ n, 0 ≤ β_t n) (hβ1 : ∀ n, β_t n ≤ 1) : StarRISConfig N where
  amp k := match k with
    | .transmit => β_t
    | .reflect => fun n ↦ 1 - β_t n
  phase k := match k with
    | .transmit => fun n ↦ wrapPhase (φ_t n)
    | .reflect => fun n ↦ wrapPhase (φ_r n)
  amp_nonneg k n := by
    cases k with
    | transmit => exact hβ0 n
    | reflect => linarith [hβ1 n]
  amp_le_one k n := by
    cases k with
    | transmit => exact hβ1 n
    | reflect => linarith [hβ0 n]
  energy_conservation n := by simp
  phase_mem_Ico k n := by
    cases k <;> exact wrapPhase_mem_Ico _

lemma mkStarRISConfig_pbm_transmit {N : ℕ} (β_t φ_t φ_r : Fin N → ℝ)
    (hβ0 : ∀ n, 0 ≤ β_t n) (hβ1 : ∀ n, β_t n ≤ 1) :
    (mkStarRISConfig β_t φ_t φ_r hβ0 hβ1).pbm .transmit = pbmMatrix β_t φ_t := by
  rw [StarRISConfig.pbm_def]
  exact pbmMatrix_wrapPhase β_t φ_t

lemma mkStarRISConfig_pbm_reflect {N : ℕ} (β_t φ_t φ_r : Fin N → ℝ)
    (hβ0 : ∀ n, 0 ≤ β_t n) (hβ1 : ∀ n, β_t n ≤ 1) :
    (mkStarRISConfig β_t φ_t φ_r hβ0 hβ1).pbm .reflect = pbmMatrix (fun n ↦ 1 - β_t n) φ_r := by
  rw [StarRISConfig.pbm_def]
  exact pbmMatrix_wrapPhase (fun n ↦ 1 - β_t n) φ_r

lemma mkStarRISConfig_isModeSwitching {N : ℕ} (β_t φ_t φ_r : Fin N → ℝ)
    (hβ0 : ∀ n, 0 ≤ β_t n) (hβ1 : ∀ n, β_t n ≤ 1)
    (hms : ∀ n, β_t n = 0 ∨ β_t n = 1) :
    (mkStarRISConfig β_t φ_t φ_r hβ0 hβ1).IsModeSwitching := by
  rw [StarRISConfig.isModeSwitching_def]
  intro k n
  cases k with
  | transmit => exact hms n
  | reflect =>
    rcases hms n with h0 | h1
    · right; dsimp [mkStarRISConfig]; linarith
    · left; dsimp [mkStarRISConfig]; linarith

/-! ### Section 2: Continuity of Closed-Form SNR and Compact Global Maximizers -/

private lemma hermitian_trace_re_nonneg_of_posSemidef {M : ℕ}
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef) :
    0 ≤ A.trace.re := by
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  exact Finset.sum_nonneg fun _ _ ↦ (Complex.nonneg_iff.mp hA.diag_nonneg).1

private lemma hermitian_sq_trace_re_nonneg' {M : ℕ}
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) :
    0 ≤ (A ^ 2).trace.re := by
  rw [sq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  rw [← hA.apply j i, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  exact sq_nonneg _

private lemma hermitian_sq_trace_re_pos' {M : ℕ}
    {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) (htr : 0 < A.trace.re) :
    0 < (A ^ 2).trace.re := by
  have hsq : (A ^ 2).trace.re = ∑ i : Fin M, ∑ j : Fin M, ‖A i j‖ ^ 2 := by
    rw [sq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hA.apply j i, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hsq]
  by_contra hle
  push Not at hle
  have h0 : ∑ i : Fin M, ∑ j : Fin M, ‖A i j‖ ^ 2 = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hzi : ∀ i ∈ Finset.univ, ∑ j : Fin M, ‖A i j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _).mp h0
  have htr0 : A.trace.re = 0 := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hzj : ∀ j ∈ Finset.univ, ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp (hzi i hi)
    have hii0 : A i i = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (hzj i (Finset.mem_univ i)))
    simp [hii0]
  linarith

/-- Upper bound `closedFormSNR R_bar σ₀ ≤ tr(R_bar) / σ₀` for any Hermitian `R_bar` with
nonnegative trace and `σ₀ > 0`, ensuring `closedFormSNR → 0` continuously as `R_bar → 0`. -/
theorem closedFormSNR_le_trace_div {M : ℕ} {R_bar : Matrix (Fin M) (Fin M) ℂ}
    (hR : R_bar.IsHermitian) (htr : 0 ≤ R_bar.trace.re) {σ₀ : ℝ} (hσ : 0 < σ₀) :
    closedFormSNR R_bar σ₀ ≤ R_bar.trace.re / σ₀ := by
  rw [closedFormSNR_def]
  rcases eq_or_lt_of_le htr with h0 | hpos
  · simp [← h0]
  · have hsq_nn : 0 ≤ (R_bar ^ 2).trace.re := hermitian_sq_trace_re_nonneg' hR
    have hden_pos : 0 < σ₀ * R_bar.trace.re := mul_pos hσ hpos
    have hle : R_bar.trace.re ^ 2 / ((R_bar ^ 2).trace.re + σ₀ * R_bar.trace.re) ≤
        R_bar.trace.re ^ 2 / (σ₀ * R_bar.trace.re) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (by linarith)
    have hcancel : R_bar.trace.re ^ 2 / (σ₀ * R_bar.trace.re) = R_bar.trace.re / σ₀ := by
      field_simp [hσ.ne', hpos.ne']
    exact hle.trans_eq hcancel

private lemma continuous_sum {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have heq : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      funext a
      exact Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_matrix_mul {m n k : ℕ} {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin m) (Fin n) ℂ} {B : X → Matrix (Fin n) (Fin k) ℂ}
    (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun x ↦ A x * B x) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp_rw [Matrix.mul_apply]
  refine continuous_sum Finset.univ fun l _ ↦ ?_
  exact ((continuous_apply l).comp ((continuous_apply i).comp hA)).mul
    ((continuous_apply j).comp ((continuous_apply l).comp hB))

private lemma continuous_matrix_conjTranspose {m n : ℕ} {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin m) (Fin n) ℂ} (hA : Continuous A) :
    Continuous (fun x ↦ (A x)ᴴ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp_rw [Matrix.conjTranspose_apply]
  exact continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hA))

private lemma continuous_matrix_diagonal {N : ℕ} {X : Type*} [TopologicalSpace X]
    {w : X → Fin N → ℂ} (hw : Continuous w) :
    Continuous (fun x ↦ Matrix.diagonal (w x)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp_rw [Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    exact (continuous_apply i).comp hw
  · simp only [hij, ↓reduceIte]
    exact continuous_const

private lemma continuous_matrix_const_smul {m n : ℕ} {X : Type*} [TopologicalSpace X]
    (c : ℂ) {A : X → Matrix (Fin m) (Fin n) ℂ} (hA : Continuous A) :
    Continuous (fun x ↦ c • A x) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp_rw [Matrix.smul_apply, smul_eq_mul]
  exact continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp hA))

/-- Continuity of the diagonal PBM vector `(β, φ) ↦ pbmDiag β φ`. -/
theorem continuous_pbmDiag (N : ℕ) :
    Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ pbmDiag p.1 p.2) := by
  refine continuous_pi fun n ↦ ?_
  simp_rw [pbmDiag_apply]
  have h1 : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ (Real.sqrt (p.1 n) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp ((continuous_apply n).comp continuous_fst))
  have h2 : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      Complex.exp (Complex.I * (p.2 n : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_apply n).comp continuous_snd)))
  exact h1.mul h2

/-- Continuity of the cascaded covariance matrix
`(β, φ) ↦ cascadedCovariance β_k G (pbmMatrix β φ) R m`. -/
theorem continuous_cascadedCovariance_pbm {M N : ℕ} (β_k : ℝ)
    (G : Matrix (Fin M) (Fin N) ℂ) (R : Matrix (Fin N) (Fin N) ℂ) (m : ℝ) :
    Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
      cascadedCovariance β_k G (pbmMatrix p.1 p.2) R m) := by
  have hG : Continuous (fun _ : (Fin N → ℝ) × (Fin N → ℝ) ↦ G) := continuous_const
  have hR' : Continuous (fun _ : (Fin N → ℝ) × (Fin N → ℝ) ↦ effectiveCorrelation R m) :=
    continuous_const
  have hGh : Continuous (fun _ : (Fin N → ℝ) × (Fin N → ℝ) ↦ Gᴴ) := continuous_const
  have hdiag := continuous_matrix_diagonal (continuous_pbmDiag N)
  have h1 := continuous_matrix_mul hG hdiag
  have h2 := continuous_matrix_mul h1 hR'
  have h3 := continuous_matrix_mul h2 (continuous_matrix_conjTranspose hdiag)
  have h4 := continuous_matrix_mul h3 hGh
  simpa only [cascadedCovariance_def, pbmMatrix_def] using
    continuous_matrix_const_smul (β_k : ℂ) h4

private lemma continuous_matrix_trace_re {M : ℕ} {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin M) (Fin M) ℂ} (hA : Continuous A) :
    Continuous (fun x ↦ (A x).trace.re) := by
  have heq : (fun x ↦ (A x).trace.re) = fun x ↦ ∑ i : Fin M, (A x i i).re := by
    funext x
    simp [Matrix.trace, Matrix.diag, Complex.re_sum]
  rw [heq]
  exact continuous_sum Finset.univ fun i _ ↦
    Complex.continuous_re.comp ((continuous_apply i).comp ((continuous_apply i).comp hA))

private lemma continuous_matrix_sq_trace_re {M : ℕ} {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin M) (Fin M) ℂ} (hA : Continuous A) :
    Continuous (fun x ↦ ((A x) ^ 2).trace.re) := by
  have heq : (fun x ↦ ((A x) ^ 2).trace.re) =
      fun x ↦ ∑ i : Fin M, ∑ j : Fin M, (A x i j * A x j i).re := by
    funext x
    rw [sq]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  rw [heq]
  refine continuous_sum Finset.univ fun i _ ↦ continuous_sum Finset.univ fun j _ ↦ ?_
  have hij : Continuous (fun x ↦ A x i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hA)
  have hji : Continuous (fun x ↦ A x j i) :=
    (continuous_apply i).comp ((continuous_apply j).comp hA)
  exact Complex.continuous_re.comp (hij.mul hji)

/-- Continuity of `closedFormSNR (cascadedCovariance β_k G (pbmMatrix β φ) R m) σ₀` across all
nonnegative amplitude vectors `β` (including points where `tr(R̄_k) = 0`), provided `σ₀ > 0`. -/
theorem continuousOn_closedFormSNR_pbm {M N : ℕ} {β_k : ℝ} (hβ_k : 0 ≤ β_k)
    (G : Matrix (Fin M) (Fin N) ℂ) {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef)
    {m : ℝ} (hm : m ^ 2 ≤ 1) {σ₀ : ℝ} (hσ : 0 < σ₀) :
    ContinuousOn
      (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦
        closedFormSNR (cascadedCovariance β_k G (pbmMatrix p.1 p.2) R m) σ₀)
      {p | ∀ n, 0 ≤ p.1 n} := by
  let S : Set ((Fin N → ℝ) × (Fin N → ℝ)) := {p | ∀ n, 0 ≤ p.1 n}
  let Rbar : (Fin N → ℝ) × (Fin N → ℝ) → Matrix (Fin M) (Fin M) ℂ :=
    fun p ↦ cascadedCovariance β_k G (pbmMatrix p.1 p.2) R m
  have hRbar_cont : Continuous Rbar := continuous_cascadedCovariance_pbm β_k G R m
  have htr_cont : Continuous (fun p ↦ (Rbar p).trace.re) := continuous_matrix_trace_re hRbar_cont
  have hsq_cont : Continuous (fun p ↦ (Rbar p ^ 2).trace.re) :=
    continuous_matrix_sq_trace_re hRbar_cont
  have hpsd (p : (Fin N → ℝ) × (Fin N → ℝ)) : (Rbar p).PosSemidef :=
    posSemidef_cascadedCovariance hβ_k G (pbmMatrix p.1 p.2) hR hm
  intro p₀ _
  have htr0_nn : 0 ≤ (Rbar p₀).trace.re := hermitian_trace_re_nonneg_of_posSemidef (hpsd p₀)
  rcases eq_or_lt_of_le htr0_nn with htr0 | htr_pos
  · rw [ContinuousWithinAt, closedFormSNR_def, ← htr0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      zero_div]
    have hlim_hi : Tendsto (fun p ↦ (Rbar p).trace.re / σ₀) (𝓝[S] p₀) (𝓝 0) := by
      have h1 : Tendsto (fun p ↦ (Rbar p).trace.re / σ₀) (𝓝 p₀) (𝓝 ((Rbar p₀).trace.re / σ₀)) :=
        htr_cont.continuousAt.div continuousAt_const hσ.ne'
      rw [← htr0, zero_div] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with p _
      exact closedFormSNR_nonneg (hpsd p).isHermitian
        (hermitian_trace_re_nonneg_of_posSemidef (hpsd p)) hσ.le
    · filter_upwards [self_mem_nhdsWithin] with p _
      exact closedFormSNR_le_trace_div (hpsd p).isHermitian
        (hermitian_trace_re_nonneg_of_posSemidef (hpsd p)) hσ
  · have hsq_pos : 0 < (Rbar p₀ ^ 2).trace.re :=
      hermitian_sq_trace_re_pos' (hpsd p₀).isHermitian htr_pos
    have hden_ne : (Rbar p₀ ^ 2).trace.re + σ₀ * (Rbar p₀).trace.re ≠ 0 :=
      (add_pos_of_pos_of_nonneg hsq_pos (mul_nonneg hσ.le htr_pos.le)).ne'
    have hcont : ContinuousAt (fun p ↦ closedFormSNR (Rbar p) σ₀) p₀ := by
      have heq : (fun p ↦ closedFormSNR (Rbar p) σ₀) =
          fun p ↦ (Rbar p).trace.re ^ 2 / ((Rbar p ^ 2).trace.re + σ₀ * (Rbar p).trace.re) := by
        funext p
        exact closedFormSNR_def (Rbar p) σ₀
      rw [heq]
      exact (htr_cont.continuousAt.pow 2).div
        (hsq_cont.continuousAt.add (continuousAt_const.mul htr_cont.continuousAt)) hden_ne
    exact hcont.continuousWithinAt

/-- Compact parameter box for the Energy Splitting (ES) STAR-RIS protocol:
`β_t ∈ [0, 1]^N` and `φ_t, φ_r ∈ [0, 2π]^N`. -/
def esParamSet (N : ℕ) : Set ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
  (Set.univ.pi fun _ : Fin N ↦ Set.Icc 0 1) ×ˢ
    ((Set.univ.pi fun _ : Fin N ↦ Set.Icc 0 (2 * Real.pi)) ×ˢ
      (Set.univ.pi fun _ : Fin N ↦ Set.Icc 0 (2 * Real.pi)))

/-- Compact parameter box for the Mode Switching (MS) STAR-RIS protocol:
`β_t ∈ {0, 1}^N` and `φ_t, φ_r ∈ [0, 2π]^N`. -/
def msParamSet (N : ℕ) : Set ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :=
  (Set.univ.pi fun _ : Fin N ↦ ({0, 1} : Set ℝ)) ×ˢ
    ((Set.univ.pi fun _ : Fin N ↦ Set.Icc 0 (2 * Real.pi)) ×ˢ
      (Set.univ.pi fun _ : Fin N ↦ Set.Icc 0 (2 * Real.pi)))

theorem isCompact_esParamSet (N : ℕ) : IsCompact (esParamSet N) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))

theorem nonempty_esParamSet (N : ℕ) : (esParamSet N).Nonempty := by
  refine ⟨(fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0), ?_, ?_, ?_⟩
  · intro _ _; exact ⟨le_rfl, zero_le_one⟩
  · intro _ _; exact ⟨le_rfl, Real.two_pi_pos.le⟩
  · intro _ _; exact ⟨le_rfl, Real.two_pi_pos.le⟩

theorem isCompact_msParamSet (N : ℕ) : IsCompact (msParamSet N) :=
  (isCompact_univ_pi fun _ ↦ isCompact_singleton.union isCompact_singleton).prod
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))

theorem nonempty_msParamSet (N : ℕ) : (msParamSet N).Nonempty := by
  refine ⟨(fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0), ?_, ?_, ?_⟩
  · intro _ _; simp
  · intro _ _; exact ⟨le_rfl, Real.two_pi_pos.le⟩
  · intro _ _; exact ⟨le_rfl, Real.two_pi_pos.le⟩

private def configRegionPair {N : ℕ} (k : UserRegion)
    (q : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) : (Fin N → ℝ) × (Fin N → ℝ) :=
  match k with
  | .transmit => (q.1, q.2.1)
  | .reflect => (fun n ↦ 1 - q.1 n, q.2.2)

private lemma continuous_configRegionPair {N : ℕ} (k : UserRegion) :
    Continuous (configRegionPair (N := N) k) := by
  cases k with
  | transmit => exact continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  | reflect =>
    have hfst : Continuous (fun q : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦ q.1) :=
      continuous_fst
    refine (continuous_pi fun n ↦
      continuous_const.sub ((continuous_apply n).comp hfst)).prodMk ?_
    exact continuous_snd.comp continuous_snd

private lemma configRegionPair_mem_nonneg {N : ℕ} (k : UserRegion)
    {q : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)} (hq : q ∈ esParamSet N) (n : Fin N) :
    0 ≤ (configRegionPair k q).1 n := by
  cases k with
  | transmit => exact (hq.1 n trivial).1
  | reflect =>
    have h1 : q.1 n ≤ 1 := (hq.1 n trivial).2
    dsimp [configRegionPair]
    linarith

private lemma starRISConfig_mem_esParamSet {N : ℕ} (cfg : StarRISConfig N) :
    (cfg.amp .transmit, cfg.phase .transmit, cfg.phase .reflect) ∈ esParamSet N := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _; exact ⟨cfg.amp_nonneg .transmit n, cfg.amp_le_one .transmit n⟩
  · intro n _
    have h := cfg.phase_mem_Ico .transmit n
    exact ⟨h.1, h.2.le⟩
  · intro n _
    have h := cfg.phase_mem_Ico .reflect n
    exact ⟨h.1, h.2.le⟩

private lemma starRISConfig_mem_msParamSet {N : ℕ} {cfg : StarRISConfig N}
    (hms : cfg.IsModeSwitching) :
    (cfg.amp .transmit, cfg.phase .transmit, cfg.phase .reflect) ∈ msParamSet N := by
  refine ⟨?_, (starRISConfig_mem_esParamSet cfg).2.1, (starRISConfig_mem_esParamSet cfg).2.2⟩
  intro n _
  rw [StarRISConfig.isModeSwitching_def] at hms
  exact hms .transmit n

private lemma starRISConfig_pbm_eq_configRegionPair {N : ℕ} (cfg : StarRISConfig N)
    (k : UserRegion) :
    cfg.pbm k =
      pbmMatrix (configRegionPair k (cfg.amp .transmit, cfg.phase .transmit, cfg.phase .reflect)).1
        (configRegionPair k (cfg.amp .transmit, cfg.phase .transmit, cfg.phase .reflect)).2 := by
  rw [StarRISConfig.pbm_def]
  cases k with
  | transmit => rfl
  | reflect =>
    dsimp [configRegionPair]
    congr 1
    funext n
    linarith [cfg.energy_conservation n]

private lemma mkStarRISConfig_pbm_eq_configRegionPair {N : ℕ}
    {q : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)} (hq : q ∈ esParamSet N) (k : UserRegion) :
    (mkStarRISConfig q.1 q.2.1 q.2.2
      (fun n ↦ (hq.1 n trivial).1) (fun n ↦ (hq.1 n trivial).2)).pbm k =
      pbmMatrix (configRegionPair k q).1 (configRegionPair k q).2 := by
  cases k with
  | transmit => exact mkStarRISConfig_pbm_transmit _ _ _ _ _
  | reflect => exact mkStarRISConfig_pbm_reflect _ _ _ _ _

/-- **Existence of global maximizer for problem `(P1)` under Energy Splitting (ES)** (Section III.C,
Eq. (10)): for any `L ≥ 1`, `β_k ≥ 0`, positive semidefinite `R`, `m² ≤ 1`, `σ₀ > 0`, and `T > 0`,
there exists a feasible ES configuration `cfg_opt : StarRISConfig N` globally maximizing the
single-user coverage probability `regularizedStarRISCoverage`. -/
theorem exists_global_maximizer_P1_es {M N L : ℕ} (hL : 1 ≤ L) (k : UserRegion)
    {β_k : ℝ} (hβ : 0 ≤ β_k) (G : Matrix (Fin M) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef)
    {m : ℝ} (hm : m ^ 2 ≤ 1) {σ₀ : ℝ} (hσ : 0 < σ₀) {T : ℝ} (hT : 0 < T) :
    ∃ cfg_opt : StarRISConfig N, ∀ cfg : StarRISConfig N,
      regularizedStarRISCoverage L β_k G (cfg.pbm k) R m σ₀ T ≤
        regularizedStarRISCoverage L β_k G (cfg_opt.pbm k) R m σ₀ T := by
  let obj : ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun q ↦
    regularizedStarRISCoverage L β_k G
      (pbmMatrix (configRegionPair k q).1 (configRegionPair k q).2) R m σ₀ T
  have hcont : ContinuousOn obj (esParamSet N) := by
    have h1 := (continuous_regularizedCoverage hL hT).comp_continuousOn
      ((continuousOn_closedFormSNR_pbm hβ G hR hm hσ).comp
        (continuous_configRegionPair (N := N) k).continuousOn
        (fun q hq ↦ configRegionPair_mem_nonneg k hq))
    simpa only [Function.comp_def, regularizedStarRISCoverage_def, obj] using h1
  obtain ⟨q_opt, hq_opt, hmax⟩ :=
    (isCompact_esParamSet N).exists_isMaxOn (nonempty_esParamSet N) hcont
  let cfg_opt := mkStarRISConfig q_opt.1 q_opt.2.1 q_opt.2.2
    (fun n ↦ (hq_opt.1 n trivial).1) (fun n ↦ (hq_opt.1 n trivial).2)
  refine ⟨cfg_opt, fun cfg ↦ ?_⟩
  have h1 : regularizedStarRISCoverage L β_k G (cfg.pbm k) R m σ₀ T =
      obj (cfg.amp .transmit, cfg.phase .transmit, cfg.phase .reflect) := by
    dsimp [obj]
    rw [starRISConfig_pbm_eq_configRegionPair cfg k]
  have h2 : regularizedStarRISCoverage L β_k G (cfg_opt.pbm k) R m σ₀ T = obj q_opt := by
    dsimp [obj, cfg_opt]
    rw [mkStarRISConfig_pbm_eq_configRegionPair hq_opt k]
  rw [h1, h2]
  exact hmax (starRISConfig_mem_esParamSet cfg)

/-- **Existence of global maximizer for problem `(P1)` under Mode Switching (MS)** (Section III.C,
Eq. (10) with `β_n^t, β_n^r ∈ {0, 1}`). -/
theorem exists_global_maximizer_P1_ms {M N L : ℕ} (hL : 1 ≤ L) (k : UserRegion)
    {β_k : ℝ} (hβ : 0 ≤ β_k) (G : Matrix (Fin M) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef)
    {m : ℝ} (hm : m ^ 2 ≤ 1) {σ₀ : ℝ} (hσ : 0 < σ₀) {T : ℝ} (hT : 0 < T) :
    ∃ cfg_opt : StarRISConfig N, cfg_opt.IsModeSwitching ∧
      ∀ cfg : StarRISConfig N, cfg.IsModeSwitching →
        regularizedStarRISCoverage L β_k G (cfg.pbm k) R m σ₀ T ≤
          regularizedStarRISCoverage L β_k G (cfg_opt.pbm k) R m σ₀ T := by
  let obj : ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun q ↦
    regularizedStarRISCoverage L β_k G
      (pbmMatrix (configRegionPair k q).1 (configRegionPair k q).2) R m σ₀ T
  have hsub : msParamSet N ⊆ esParamSet N := by
    intro q hq
    refine ⟨fun n _ ↦ ?_, hq.2.1, hq.2.2⟩
    rcases hq.1 n trivial with h0 | h1
    · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
    · rw [h1]; exact ⟨zero_le_one, le_rfl⟩
  have hcont : ContinuousOn obj (msParamSet N) := by
    have h1 := (continuous_regularizedCoverage hL hT).comp_continuousOn
      ((continuousOn_closedFormSNR_pbm hβ G hR hm hσ).comp
        (continuous_configRegionPair (N := N) k).continuousOn
        (fun q hq ↦ configRegionPair_mem_nonneg k (hsub hq)))
    simpa only [Function.comp_def, regularizedStarRISCoverage_def, obj] using h1
  obtain ⟨q_opt, hq_opt, hmax⟩ :=
    (isCompact_msParamSet N).exists_isMaxOn (nonempty_msParamSet N) hcont
  have hq_es := hsub hq_opt
  let cfg_opt := mkStarRISConfig q_opt.1 q_opt.2.1 q_opt.2.2
    (fun n ↦ (hq_es.1 n trivial).1) (fun n ↦ (hq_es.1 n trivial).2)
  refine ⟨cfg_opt, mkStarRISConfig_isModeSwitching _ _ _ _ _ (fun n ↦ hq_opt.1 n trivial), ?_⟩
  intro cfg hms
  have h1 : regularizedStarRISCoverage L β_k G (cfg.pbm k) R m σ₀ T =
      obj (cfg.amp .transmit, cfg.phase .transmit, cfg.phase .reflect) := by
    dsimp [obj]
    rw [starRISConfig_pbm_eq_configRegionPair cfg k]
  have h2 : regularizedStarRISCoverage L β_k G (cfg_opt.pbm k) R m σ₀ T = obj q_opt := by
    dsimp [obj, cfg_opt]
    rw [mkStarRISConfig_pbm_eq_configRegionPair hq_es k]
  rw [h1, h2]
  exact hmax (starRISConfig_mem_msParamSet hms)

/-- **Existence of global maximizer for total sum coverage `P_c^t + P_c^r` under ES**
(Section III.C). -/
theorem exists_global_maximizer_total_es {M N L : ℕ} (hL : 1 ≤ L)
    {β_t β_r : ℝ} (hβ_t : 0 ≤ β_t) (hβ_r : 0 ≤ β_r) (G : Matrix (Fin M) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef)
    {m : ℝ} (hm : m ^ 2 ≤ 1) {σ₀ : ℝ} (hσ : 0 < σ₀) {T : ℝ} (hT : 0 < T) :
    ∃ cfg_opt : StarRISConfig N, ∀ cfg : StarRISConfig N,
      regularizedTotalCoverage L β_t β_r G cfg R m σ₀ T ≤
        regularizedTotalCoverage L β_t β_r G cfg_opt R m σ₀ T := by
  let obj : ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun q ↦
    regularizedStarRISCoverage L β_t G
        (pbmMatrix (configRegionPair .transmit q).1 (configRegionPair .transmit q).2) R m σ₀ T +
      regularizedStarRISCoverage L β_r G
        (pbmMatrix (configRegionPair .reflect q).1 (configRegionPair .reflect q).2) R m σ₀ T
  have hcont_t : ContinuousOn (fun q ↦ regularizedStarRISCoverage L β_t G
      (pbmMatrix (configRegionPair .transmit q).1 (configRegionPair .transmit q).2) R m σ₀ T)
      (esParamSet N) := by
    have h1 := (continuous_regularizedCoverage hL hT).comp_continuousOn
      ((continuousOn_closedFormSNR_pbm hβ_t G hR hm hσ).comp
        (continuous_configRegionPair (N := N) .transmit).continuousOn
        (fun q hq ↦ configRegionPair_mem_nonneg .transmit hq))
    simpa only [Function.comp_def, regularizedStarRISCoverage_def] using h1
  have hcont_r : ContinuousOn (fun q ↦ regularizedStarRISCoverage L β_r G
      (pbmMatrix (configRegionPair .reflect q).1 (configRegionPair .reflect q).2) R m σ₀ T)
      (esParamSet N) := by
    have h1 := (continuous_regularizedCoverage hL hT).comp_continuousOn
      ((continuousOn_closedFormSNR_pbm hβ_r G hR hm hσ).comp
        (continuous_configRegionPair (N := N) .reflect).continuousOn
        (fun q hq ↦ configRegionPair_mem_nonneg .reflect hq))
    simpa only [Function.comp_def, regularizedStarRISCoverage_def] using h1
  obtain ⟨q_opt, hq_opt, hmax⟩ :=
    (isCompact_esParamSet N).exists_isMaxOn (nonempty_esParamSet N) (hcont_t.add hcont_r)
  let cfg_opt := mkStarRISConfig q_opt.1 q_opt.2.1 q_opt.2.2
    (fun n ↦ (hq_opt.1 n trivial).1) (fun n ↦ (hq_opt.1 n trivial).2)
  refine ⟨cfg_opt, fun cfg ↦ ?_⟩
  have h1 : regularizedTotalCoverage L β_t β_r G cfg R m σ₀ T =
      obj (cfg.amp .transmit, cfg.phase .transmit, cfg.phase .reflect) := by
    rw [regularizedTotalCoverage_def]
    dsimp [obj]
    rw [starRISConfig_pbm_eq_configRegionPair cfg .transmit,
      starRISConfig_pbm_eq_configRegionPair cfg .reflect]
  have h2 : regularizedTotalCoverage L β_t β_r G cfg_opt R m σ₀ T = obj q_opt := by
    rw [regularizedTotalCoverage_def]
    dsimp [obj, cfg_opt]
    rw [mkStarRISConfig_pbm_eq_configRegionPair hq_opt .transmit,
      mkStarRISConfig_pbm_eq_configRegionPair hq_opt .reflect]
  rw [h1, h2]
  exact hmax (starRISConfig_mem_esParamSet cfg)

/-- **Existence of global maximizer for total sum coverage `P_c^t + P_c^r` under MS**
(Section III.C). -/
theorem exists_global_maximizer_total_ms {M N L : ℕ} (hL : 1 ≤ L)
    {β_t β_r : ℝ} (hβ_t : 0 ≤ β_t) (hβ_r : 0 ≤ β_r) (G : Matrix (Fin M) (Fin N) ℂ)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef)
    {m : ℝ} (hm : m ^ 2 ≤ 1) {σ₀ : ℝ} (hσ : 0 < σ₀) {T : ℝ} (hT : 0 < T) :
    ∃ cfg_opt : StarRISConfig N, cfg_opt.IsModeSwitching ∧
      ∀ cfg : StarRISConfig N, cfg.IsModeSwitching →
        regularizedTotalCoverage L β_t β_r G cfg R m σ₀ T ≤
          regularizedTotalCoverage L β_t β_r G cfg_opt R m σ₀ T := by
  let obj : ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) → ℝ := fun q ↦
    regularizedStarRISCoverage L β_t G
        (pbmMatrix (configRegionPair .transmit q).1 (configRegionPair .transmit q).2) R m σ₀ T +
      regularizedStarRISCoverage L β_r G
        (pbmMatrix (configRegionPair .reflect q).1 (configRegionPair .reflect q).2) R m σ₀ T
  have hsub : msParamSet N ⊆ esParamSet N := by
    intro q hq
    refine ⟨fun n _ ↦ ?_, hq.2.1, hq.2.2⟩
    rcases hq.1 n trivial with h0 | h1
    · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
    · rw [h1]; exact ⟨zero_le_one, le_rfl⟩
  have hcont_t : ContinuousOn (fun q ↦ regularizedStarRISCoverage L β_t G
      (pbmMatrix (configRegionPair .transmit q).1 (configRegionPair .transmit q).2) R m σ₀ T)
      (msParamSet N) := by
    have h1 := (continuous_regularizedCoverage hL hT).comp_continuousOn
      ((continuousOn_closedFormSNR_pbm hβ_t G hR hm hσ).comp
        (continuous_configRegionPair (N := N) .transmit).continuousOn
        (fun q hq ↦ configRegionPair_mem_nonneg .transmit (hsub hq)))
    simpa only [Function.comp_def, regularizedStarRISCoverage_def] using h1
  have hcont_r : ContinuousOn (fun q ↦ regularizedStarRISCoverage L β_r G
      (pbmMatrix (configRegionPair .reflect q).1 (configRegionPair .reflect q).2) R m σ₀ T)
      (msParamSet N) := by
    have h1 := (continuous_regularizedCoverage hL hT).comp_continuousOn
      ((continuousOn_closedFormSNR_pbm hβ_r G hR hm hσ).comp
        (continuous_configRegionPair (N := N) .reflect).continuousOn
        (fun q hq ↦ configRegionPair_mem_nonneg .reflect (hsub hq)))
    simpa only [Function.comp_def, regularizedStarRISCoverage_def] using h1
  obtain ⟨q_opt, hq_opt, hmax⟩ :=
    (isCompact_msParamSet N).exists_isMaxOn (nonempty_msParamSet N) (hcont_t.add hcont_r)
  have hq_es := hsub hq_opt
  let cfg_opt := mkStarRISConfig q_opt.1 q_opt.2.1 q_opt.2.2
    (fun n ↦ (hq_es.1 n trivial).1) (fun n ↦ (hq_es.1 n trivial).2)
  refine ⟨cfg_opt, mkStarRISConfig_isModeSwitching _ _ _ _ _ (fun n ↦ hq_opt.1 n trivial), ?_⟩
  intro cfg hms
  have h1 : regularizedTotalCoverage L β_t β_r G cfg R m σ₀ T =
      obj (cfg.amp .transmit, cfg.phase .transmit, cfg.phase .reflect) := by
    rw [regularizedTotalCoverage_def]
    dsimp [obj]
    rw [starRISConfig_pbm_eq_configRegionPair cfg .transmit,
      starRISConfig_pbm_eq_configRegionPair cfg .reflect]
  have h2 : regularizedTotalCoverage L β_t β_r G cfg_opt R m σ₀ T = obj q_opt := by
    rw [regularizedTotalCoverage_def]
    dsimp [obj, cfg_opt]
    rw [mkStarRISConfig_pbm_eq_configRegionPair hq_es .transmit,
      mkStarRISConfig_pbm_eq_configRegionPair hq_es .reflect]
  rw [h1, h2]
  exact hmax (starRISConfig_mem_msParamSet hms)

/-- Whenever `T > 0` and `regularizedStarRISCoverage` is strictly positive, the closed-form SNR is
strictly positive and `regularizedStarRISCoverage` coincides with `starRISCoverage`. -/
theorem snr_pos_of_regularizedStarRISCoverage_pos {M N L : ℕ} {T : ℝ} (hT : 0 < T)
    (β_k : ℝ) (G : Matrix (Fin M) (Fin N) ℂ) (Φ_k : Matrix (Fin N) (Fin N) ℂ)
    (R : Matrix (Fin N) (Fin N) ℂ) (m σ₀ : ℝ)
    (hpos : 0 < regularizedStarRISCoverage L β_k G Φ_k R m σ₀ T) :
    0 < closedFormSNR (cascadedCovariance β_k G Φ_k R m) σ₀ ∧
      regularizedStarRISCoverage L β_k G Φ_k R m σ₀ T =
        starRISCoverage L β_k G Φ_k R m σ₀ T := by
  by_cases hsnr : 0 < closedFormSNR (cascadedCovariance β_k G Φ_k R m) σ₀
  · exact ⟨hsnr, regularizedStarRISCoverage_eq_of_snr_pos L β_k G Φ_k R m σ₀ T hsnr⟩
  · push Not at hsnr
    rw [regularizedStarRISCoverage_def, regularizedCoverage_eq_of_nonpos L hsnr T,
      ite_eq_right (not_le.mpr hT)] at hpos
    exact False.elim (lt_irrefl 0 hpos)

/-! ### Section 3: Fixed-Amplitude Phase Optimization for Alternating Optimization -/

/-- Compact phase-shift parameter box `[0, 2π]^N` for fixed-amplitude phase optimization. -/
def phaseBoxSet (N : ℕ) : Set (Fin N → ℝ) :=
  Set.univ.pi fun _ : Fin N ↦ Set.Icc 0 (2 * Real.pi)

theorem isCompact_phaseBoxSet (N : ℕ) : IsCompact (phaseBoxSet N) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem nonempty_phaseBoxSet (N : ℕ) : (phaseBoxSet N).Nonempty := by
  refine ⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, Real.two_pi_pos.le⟩⟩

/-- **Existence of global phase maximizer for fixed-amplitude subproblem of `(P1)`**
(Section III.C): for fixed nonnegative amplitudes `β : Fin N → ℝ`, there exists a phase vector
`φ_opt ∈ [0, 2π)^N` maximizing the single-user coverage probability over all `φ : Fin N → ℝ`. -/
theorem exists_phase_maximizer_P1 {M N L : ℕ} (hL : 1 ≤ L) {β_k : ℝ} (hβ_k : 0 ≤ β_k)
    (G : Matrix (Fin M) (Fin N) ℂ) (β : Fin N → ℝ) (hβ : ∀ n, 0 ≤ β n)
    {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) {m : ℝ} (hm : m ^ 2 ≤ 1)
    {σ₀ : ℝ} (hσ : 0 < σ₀) {T : ℝ} (hT : 0 < T) :
    ∃ φ_opt : Fin N → ℝ, (∀ n, φ_opt n ∈ Set.Ico 0 (2 * Real.pi)) ∧
      ∀ φ : Fin N → ℝ,
        regularizedStarRISCoverage L β_k G (pbmMatrix β φ) R m σ₀ T ≤
          regularizedStarRISCoverage L β_k G (pbmMatrix β φ_opt) R m σ₀ T := by
  let obj : (Fin N → ℝ) → ℝ := fun φ ↦
    regularizedStarRISCoverage L β_k G (pbmMatrix β φ) R m σ₀ T
  have hcont : ContinuousOn obj (phaseBoxSet N) := by
    have hg : Continuous (fun φ : Fin N → ℝ ↦ (β, φ)) :=
      continuous_const.prodMk continuous_id
    have h1 := (continuous_regularizedCoverage hL hT).comp_continuousOn
      ((continuousOn_closedFormSNR_pbm hβ_k G hR hm hσ).comp
        (hg.continuousOn (s := phaseBoxSet N)) (fun _ _ ↦ hβ))
    simpa only [Function.comp_def, regularizedStarRISCoverage_def, obj] using h1
  obtain ⟨φ_raw, _, hmax⟩ :=
    (isCompact_phaseBoxSet N).exists_isMaxOn (nonempty_phaseBoxSet N) hcont
  let φ_opt : Fin N → ℝ := fun n ↦ wrapPhase (φ_raw n)
  refine ⟨φ_opt, fun n ↦ wrapPhase_mem_Ico (φ_raw n), fun φ ↦ ?_⟩
  let φ_wrap : Fin N → ℝ := fun n ↦ wrapPhase (φ n)
  have hmem : φ_wrap ∈ phaseBoxSet N := fun n _ ↦
    ⟨(wrapPhase_mem_Ico (φ n)).1, (wrapPhase_mem_Ico (φ n)).2.le⟩
  have h1 : regularizedStarRISCoverage L β_k G (pbmMatrix β φ) R m σ₀ T = obj φ_wrap := by
    dsimp [obj, φ_wrap]
    rw [← pbmMatrix_wrapPhase β φ]
  have h2 : regularizedStarRISCoverage L β_k G (pbmMatrix β φ_opt) R m σ₀ T = obj φ_raw := by
    dsimp [obj, φ_opt]
    rw [pbmMatrix_wrapPhase]
  rw [h1, h2]
  exact hmax hmem

/-- **Alternating phase optimization step for `(P1)` on `StarRISConfig`** (Section III.C):
fixing amplitudes `cfg.amp` and the opposite region's phases `cfg.phase k.other`, there exists a
feasible `cfg_opt : StarRISConfig N` (preserving `IsModeSwitching` and `IsConventionalRIS`)
that simultaneously maximizes both region-`k` coverage and total sum coverage `P_c^t + P_c^r`. -/
theorem exists_phase_maximizer_P1_config {M N L : ℕ} (hL : 1 ≤ L) (k : UserRegion)
    {β_t β_r : ℝ} (hβ_t : 0 ≤ β_t) (hβ_r : 0 ≤ β_r) (G : Matrix (Fin M) (Fin N) ℂ)
    (cfg : StarRISConfig N) {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef)
    {m : ℝ} (hm : m ^ 2 ≤ 1) {σ₀ : ℝ} (hσ : 0 < σ₀) {T : ℝ} (hT : 0 < T) :
    ∃ cfg_opt : StarRISConfig N,
      cfg_opt.amp = cfg.amp ∧
      cfg_opt.phase k.other = cfg.phase k.other ∧
      (cfg.IsModeSwitching → cfg_opt.IsModeSwitching) ∧
      (∀ S, cfg.IsConventionalRIS S → cfg_opt.IsConventionalRIS S) ∧
      (∀ cfg' : StarRISConfig N,
        cfg'.amp = cfg.amp →
        cfg'.phase k.other = cfg.phase k.other →
        regularizedStarRISCoverage L (match k with | .transmit => β_t | .reflect => β_r)
          G (cfg'.pbm k) R m σ₀ T ≤
        regularizedStarRISCoverage L (match k with | .transmit => β_t | .reflect => β_r)
          G (cfg_opt.pbm k) R m σ₀ T ∧
        regularizedTotalCoverage L β_t β_r G cfg' R m σ₀ T ≤
        regularizedTotalCoverage L β_t β_r G cfg_opt R m σ₀ T) := by
  cases k with
  | transmit =>
    obtain ⟨φ_opt, hφ_Ico, hφ_max⟩ :=
      exists_phase_maximizer_P1 hL hβ_t G (cfg.amp .transmit) (cfg.amp_nonneg .transmit)
        hR hm hσ hT
    let cfg_opt : StarRISConfig N :=
      { amp := cfg.amp
        phase := fun j ↦ if j = .transmit then φ_opt else cfg.phase j
        amp_nonneg := cfg.amp_nonneg
        amp_le_one := cfg.amp_le_one
        energy_conservation := cfg.energy_conservation
        phase_mem_Ico := fun j n ↦ by
          by_cases hj : j = .transmit
          · subst hj
            simp only [↓reduceIte]
            exact hφ_Ico n
          · simp only [hj, ↓reduceIte]
            exact cfg.phase_mem_Ico j n }
    have hother_eq : cfg_opt.phase .reflect = cfg.phase .reflect := by
      simp only [cfg_opt, reduceCtorEq, ↓reduceIte]
    refine ⟨cfg_opt, rfl, hother_eq, fun hms ↦ hms, fun _ hconv ↦ hconv,
      fun cfg' hamp' hphase' ↦ ?_⟩
    have hpbm_k : cfg_opt.pbm .transmit = pbmMatrix (cfg.amp .transmit) φ_opt := by
      dsimp only [cfg_opt]
      rw [StarRISConfig.pbm_def]
      simp only [↓reduceIte]
    have hpbm_k' : cfg'.pbm .transmit = pbmMatrix (cfg.amp .transmit) (cfg'.phase .transmit) := by
      rw [StarRISConfig.pbm_def, hamp']
    have hk_le :
        regularizedStarRISCoverage L β_t G (cfg'.pbm .transmit) R m σ₀ T ≤
          regularizedStarRISCoverage L β_t G (cfg_opt.pbm .transmit) R m σ₀ T := by
      rw [hpbm_k', hpbm_k]
      exact hφ_max (cfg'.phase .transmit)
    have hpbm_other : cfg'.pbm .reflect = cfg_opt.pbm .reflect := by
      dsimp only [cfg_opt]
      rw [UserRegion.other_transmit] at hphase'
      rw [StarRISConfig.pbm_def, StarRISConfig.pbm_def, hamp', hphase']
      simp only [reduceCtorEq, ↓reduceIte]
    refine ⟨hk_le, ?_⟩
    rw [regularizedTotalCoverage_def, regularizedTotalCoverage_def, hpbm_other]
    exact add_le_add hk_le le_rfl
  | reflect =>
    obtain ⟨φ_opt, hφ_Ico, hφ_max⟩ :=
      exists_phase_maximizer_P1 hL hβ_r G (cfg.amp .reflect) (cfg.amp_nonneg .reflect)
        hR hm hσ hT
    let cfg_opt : StarRISConfig N :=
      { amp := cfg.amp
        phase := fun j ↦ if j = .reflect then φ_opt else cfg.phase j
        amp_nonneg := cfg.amp_nonneg
        amp_le_one := cfg.amp_le_one
        energy_conservation := cfg.energy_conservation
        phase_mem_Ico := fun j n ↦ by
          by_cases hj : j = .reflect
          · subst hj
            simp only [↓reduceIte]
            exact hφ_Ico n
          · simp only [hj, ↓reduceIte]
            exact cfg.phase_mem_Ico j n }
    have hother_eq : cfg_opt.phase .transmit = cfg.phase .transmit := by
      simp only [cfg_opt, reduceCtorEq, ↓reduceIte]
    refine ⟨cfg_opt, rfl, hother_eq, fun hms ↦ hms, fun _ hconv ↦ hconv,
      fun cfg' hamp' hphase' ↦ ?_⟩
    have hpbm_k : cfg_opt.pbm .reflect = pbmMatrix (cfg.amp .reflect) φ_opt := by
      dsimp only [cfg_opt]
      rw [StarRISConfig.pbm_def]
      simp only [↓reduceIte]
    have hpbm_k' : cfg'.pbm .reflect = pbmMatrix (cfg.amp .reflect) (cfg'.phase .reflect) := by
      rw [StarRISConfig.pbm_def, hamp']
    have hk_le :
        regularizedStarRISCoverage L β_r G (cfg'.pbm .reflect) R m σ₀ T ≤
          regularizedStarRISCoverage L β_r G (cfg_opt.pbm .reflect) R m σ₀ T := by
      rw [hpbm_k', hpbm_k]
      exact hφ_max (cfg'.phase .reflect)
    have hpbm_other : cfg'.pbm .transmit = cfg_opt.pbm .transmit := by
      dsimp only [cfg_opt]
      rw [UserRegion.other_reflect] at hphase'
      rw [StarRISConfig.pbm_def, StarRISConfig.pbm_def, hamp', hphase']
      simp only [reduceCtorEq, ↓reduceIte]
    refine ⟨hk_le, ?_⟩
    rw [regularizedTotalCoverage_def, regularizedTotalCoverage_def, hpbm_other]
    exact add_le_add le_rfl hk_le

end Papers.arxiv_2205_15710
