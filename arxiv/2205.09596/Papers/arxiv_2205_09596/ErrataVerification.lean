module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongliang Jing, Yongzhao Li, Andrew W.
   Eckford, "An Extended Kalman Filter for Distance Estimation and Power Control in Mobile
   Molecular Communication", arXiv:2205.09596 (v1), https://arxiv.org/abs/2205.09596. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2205_09596.PhysicalChannel
public import «Papers».arxiv_2205_09596.ExtendedKalmanFilter
public import «Papers».arxiv_2205_09596.PowerControlMoments
public import «Papers».arxiv_2205_09596.OptimalThreshold

/-!
# Intended-Domain Instantiations and Compiled-Source Discrepancies Verification

This module provides:
1. Joint non-vacuity and intended-domain instantiations using the physical blood-vessel
   molecular communication parameters from Section VI, Table II (`kalman_filter.tex`,
   lines 760–784), verifying that all hypotheses across `PhysicalChannel`,
   `ExtendedKalmanFilter`, `PowerControlMoments`, and `OptimalThreshold` hold simultaneously.
2. Concrete, compiling counterexamples demonstrating each mathematical discrepancy in the
   compiled preprint (`arXiv:2205.09596v1`) documented in `README.md#formalization-notes`.

## Main declarations
- `tableIIViscosity`, `tableIIVesselRadius`, `tableIIReceiverRadius`, `tableIIVesselLength`
- `tableIIMoleculeDiffusion`, `tableIITXDiffusion`, `tableIIRXDiffusion`, `tableIISamplingInterval`
- `tableII_channel_and_ekf_jointly_valid`, `tableII_ook_pipeline_jointly_valid`
- `erratum_optimalThreshold_not_stationary`, `erratum_derivative_sign_counterexample`
- `erratum_log_equation_tautology`, `erratum_arisTaylor_leading_one`
- `erratum_process_noise_cov_vs_std`, `erratum_inverted_decision_rule`

## Source correspondence
- Section VI, Table II (`kalman_filter.tex`, lines 760–784): Simulation parameters.
- Section III.A (`kalman_filter.tex`, line 226), Section IV (`kalman_filter.tex`, line 339),
  Section V.C (`kalman_filter.tex`, lines 631, 668–672), and Appendix B (`kalman_filter.tex`,
  lines 1003, 1029, 1035–1038).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_09596

open ProbabilityTheory

/-- Table II fluid viscosity `μ = 1.3 mPa·s = 1.3 × 10⁻³ Pa·s` (line 764). -/
def tableIIViscosity : ℝ := 13 / 10000

/-- Table II blood-vessel radius `R_v = 10 μm = 10⁻⁵ m` (line 766). -/
def tableIIVesselRadius : ℝ := 1 / 100000

/-- Table II passive spherical receiver radius `r_rx = 2.5 μm = 2.5 × 10⁻⁶ m` (line 768). -/
def tableIIReceiverRadius : ℝ := 25 / 10000000

/-- Table II vessel section length `L = 4.0 mm = 4 × 10⁻³ m` (line 770). -/
def tableIIVesselLength : ℝ := 4 / 1000

/-- Table II diffusion coefficient of information molecules `D_m = 9 × 10⁻⁹ m²/s` (line 772). -/
def tableIIMoleculeDiffusion : ℝ := 9 / 1000000000

/-- Table II transmitter diffusion coefficient `D_tx = 2 × 10⁻⁹ m²/s` (line 775). -/
def tableIITXDiffusion : ℝ := 2 / 1000000000

/-- Table II receiver diffusion coefficient `D_rx = 1 × 10⁻¹⁰ m²/s` (line 777). -/
def tableIIRXDiffusion : ℝ := 1 / 10000000000

/-- Table II discrete sampling interval `T = 0.1 ms = 10⁻⁴ s` (line 779). -/
def tableIISamplingInterval : ℝ := 1 / 10000

/-- Joint intended-domain satisfaction for the Table II blood-vessel channel model and 3D EKF
covariance recursion under pressure drop `Δp = 4 Pa` (`κ = 1000 Pa/m`), receiver observation
volume `V_rx = (4/3) π r_rx³ > 0`, and isotropic positive-definite process/observation noise. -/
theorem tableII_channel_and_ekf_jointly_valid (V_rx t d_x σ_nSq : ℝ) (hV : 0 < V_rx)
    (ht : 0 < t) (hσn : 0 < σ_nSq) (L_est : ℕ → Fin 3 → ℝ) (k : ℕ) :
    let κ := pressureGradientPerLength 4 tableIIVesselLength
    let v_eff := meanFluidVelocity κ tableIIVesselRadius tableIIViscosity
    let D_tot := totalDiffusion tableIIMoleculeDiffusion v_eff tableIIVesselRadius
      tableIIRXDiffusion
    let Q : Matrix (Fin 3) (Fin 3) ℝ := (2 * tableIIRXDiffusion * tableIISamplingInterval) • 1
    let R : Matrix (Fin 3) (Fin 3) ℝ := σ_nSq • 1
    0 < poiseuilleVelocity tableIIViscosity κ tableIIVesselRadius 0 ∧
    0 < channelImpulseResponse V_rx tableIIVesselRadius D_tot v_eff d_x t ∧
    (ekfFilteredCovSeq (fun j ↦ ekfJacobian tableIIViscosity κ tableIISamplingInterval
      (L_est j)) Q R k).PosDef := by
  intro κ v_eff D_tot Q R
  have hμ : 0 < tableIIViscosity := by unfold tableIIViscosity; norm_num
  have hRv : 0 < tableIIVesselRadius := by unfold tableIIVesselRadius; norm_num
  have hDm : 0 < tableIIMoleculeDiffusion := by unfold tableIIMoleculeDiffusion; norm_num
  have hDrx : 0 < tableIIRXDiffusion := by unfold tableIIRXDiffusion; norm_num
  have hT : 0 < tableIISamplingInterval := by unfold tableIISamplingInterval; norm_num
  have hκ : 0 < κ := by
    dsimp only [κ]
    rw [pressureGradientPerLength_apply]
    unfold tableIIVesselLength
    norm_num
  have hDtot : 0 < D_tot := totalDiffusion_pos v_eff tableIIVesselRadius hDm hDrx.le
  have hq : 0 < 2 * tableIIRXDiffusion * tableIISamplingInterval := by positivity
  have hQ : Q.PosDef := Matrix.PosDef.smul Matrix.PosDef.one hq
  have hR : R.PosDef := Matrix.PosDef.smul Matrix.PosDef.one hσn
  refine ⟨?_, ?_, ?_⟩
  · rw [poiseuilleVelocity_zero]
    positivity
  · exact channelImpulseResponse_pos v_eff d_x hV hRv.ne' hDtot ht
  · exact (ekfJacobianCovSeq_posDef tableIIViscosity κ tableIISamplingInterval L_est hQ hR k).2.2

/-- Joint intended-domain satisfaction for the OOK power control, moment equations, and strict
global optimality of `optimalThreshold` on `ℝ` for positive molecule releases `N_tx`,
non-degenerate arrival probabilities `0 < P(lag) < 1`, and `k ≥ 1`. -/
theorem tableII_ook_pipeline_jointly_valid (N_tx P : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hN : ∀ i ≤ k, 0 < N_tx i) (hP0 : ∀ j, 0 < P j) (hP1 : ∀ j, P j < 1) :
    let m₀ := mu0 N_tx P k
    let v₀ := sigma0Sq N_tx P k
    let m₁ := mu1 N_tx P k
    let v₁ := sigma1Sq N_tx P k
    m₀ < m₁ ∧ 0 < v₀ ∧ v₀ < v₁ ∧
    ∀ nth ≠ optimalThreshold m₀ (Real.sqrt v₀) m₁ (Real.sqrt v₁),
      detectionErrorProb m₀ (Real.sqrt v₀) m₁ (Real.sqrt v₁)
        (optimalThreshold m₀ (Real.sqrt v₀) m₁ (Real.sqrt v₁)) <
      detectionErrorProb m₀ (Real.sqrt v₀) m₁ (Real.sqrt v₁) nth := by
  intro m₀ v₀ m₁ v₁
  have hNk : 0 < N_tx k := hN k le_rfl
  have hP1_pos : 0 < P 1 := hP0 1
  have hP1_lt : P 1 < 1 := hP1 1
  have hm : m₀ < m₁ := mu0_lt_mu1 hNk hP1_pos
  have hmu0_pos : 0 < m₀ := by
    dsimp only [m₀]
    rw [mu0_apply]
    have hne : (Finset.range k).Nonempty := Finset.nonempty_range_iff.2 (by omega)
    refine mul_pos (by norm_num) (Finset.sum_pos (fun i hi ↦ ?_) hne)
    rw [Finset.mem_range] at hi
    exact mul_pos (hN i (Nat.le_of_lt hi)) (hP0 _)
  have hv₀ : 0 < v₀ := sigma0Sq_pos
    (fun i hi ↦ ⟨(hN i (Nat.le_of_lt hi)).le, (hP0 _).le, (hP1 _).le⟩) hmu0_pos
  have hv : v₀ < v₁ := sigma0Sq_lt_sigma1Sq hNk hP1_pos hP1_lt
  have hσ₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.2 hv₀
  have hσ : Real.sqrt v₀ < Real.sqrt v₁ := Real.sqrt_lt_sqrt hv₀.le hv
  refine ⟨hm, hv₀, hv, fun nth hne ↦ ?_⟩
  exact optimalThreshold_isStrictGlobalMin hσ₀ hσ hm hne

/-- Literal constant `C_lit = (μ₀ σ₁² - μ₁ σ₀²) - 2 σ₀² σ₁² ln(σ₀ / σ₁)` printed in
Section V.C, Equation (46) (line 672) and Appendix B, Equation (78) (line 1038). -/
def paperLiteralConstC (μ₀ σ₀ μ₁ σ₁ : ℝ) : ℝ :=
  (μ₀ * σ₁ ^ 2 - μ₁ * σ₀ ^ 2) - 2 * σ₀ ^ 2 * σ₁ ^ 2 * Real.log (σ₀ / σ₁)

/-- Literal threshold formula printed in Section V.C, Equation (45) (line 668) and
Appendix B, Equation (77) (line 1035), lacking the square under the radical and the squares
on `μ₀², μ₁²`, with inverted log sign. -/
def paperLiteralThreshold (μ₀ σ₀ μ₁ σ₁ : ℝ) : ℝ :=
  ((μ₀ * σ₁ ^ 2 - μ₁ * σ₀ ^ 2) +
    Real.sqrt ((μ₀ * σ₁ ^ 2 - μ₁ * σ₀ ^ 2) -
      (σ₁ ^ 2 - σ₀ ^ 2) * paperLiteralConstC μ₀ σ₀ μ₁ σ₁)) / (σ₁ ^ 2 - σ₀ ^ 2)

/-- Counterexample to Section V.C, Equations (45)–(46) and Appendix B, Equations (77)–(78):
for `(μ₀, σ₀, μ₁, σ₁) = (1, 1, 2, 2)`, the radicand in `paperLiteralThreshold` is negative
(`-4 + 24 * log(1/2) < 0`), so `paperLiteralThreshold 1 1 2 2` evaluates to `2 / 3`, which fails
the stationarity condition `deriv P_e = 0` and has strictly higher error probability than
`optimalThreshold 1 1 2 2`. -/
theorem erratum_optimalThreshold_not_stationary :
    paperLiteralThreshold 1 1 2 2 = 2 / 3 ∧
    deriv (detectionErrorProb 1 1 2 2) (paperLiteralThreshold 1 1 2 2) ≠ 0 ∧
    detectionErrorProb 1 1 2 2 (optimalThreshold 1 1 2 2) <
      detectionErrorProb 1 1 2 2 (paperLiteralThreshold 1 1 2 2) := by
  have hlog : Real.log ((1 : ℝ) / 2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hrad : (1 * (2 : ℝ) ^ 2 - 2 * 1 ^ 2) -
      (2 ^ 2 - 1 ^ 2) * paperLiteralConstC 1 1 2 2 ≤ 0 := by
    simp only [paperLiteralConstC]
    nlinarith
  have hlit : paperLiteralThreshold 1 1 2 2 = 2 / 3 := by
    simp only [paperLiteralThreshold, Real.sqrt_eq_zero_of_nonpos hrad]
    norm_num
  have hne : paperLiteralThreshold 1 1 2 2 ≠ optimalThreshold 1 1 2 2 := by
    rw [hlit]
    intro heq
    have hstat := optimalThreshold_isStationary (σ₀ := 1) (σ₁ := 2) (μ₀ := 1) (μ₁ := 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [← heq, deriv_detectionErrorProb_eq_zero_iff (by norm_num) (by norm_num)] at hstat
    simp at hstat
    linarith
  refine ⟨hlit, ?_, ?_⟩
  · intro hderiv0
    rw [deriv_detectionErrorProb_eq_zero_iff (by norm_num) (by norm_num), hlit] at hderiv0
    simp at hderiv0
    linarith
  · exact optimalThreshold_isStrictGlobalMin (by norm_num) (by norm_num) (by norm_num) hne

/-- Counterexample to Appendix B, Equation (68) (line 1003): omitting the minus signs inside the
Gaussian exponents yields a strictly positive expression at
`(μ₀, σ₀, μ₁, σ₁, N_th) = (0, 1, 2, 1, 0)`, whereas the true derivative
`deriv (detectionErrorProb 0 1 2 1) 0` is strictly negative. -/
theorem erratum_derivative_sign_counterexample :
    deriv (detectionErrorProb 0 1 2 1) 0 < 0 ∧
    0 < (1 / (2 * Real.sqrt (2 * Real.pi))) *
      ((1 / (1 : ℝ)) * Real.exp (((0 : ℝ) - 2) ^ 2 / (2 * 1 ^ 2)) -
        (1 / (1 : ℝ)) * Real.exp (((0 : ℝ) - 0) ^ 2 / (2 * 1 ^ 2))) := by
  refine ⟨?_, ?_⟩
  · rw [(hasDerivAt_detectionErrorProb 0 1 2 1 0).deriv]
    have hc : 0 < 1 / (2 * Real.sqrt (2 * Real.pi)) := by positivity
    have hexp : Real.exp (-2 : ℝ) < Real.exp 0 := Real.exp_lt_exp.2 (by norm_num)
    have hdiff : (1 / (1 : ℝ)) * Real.exp (-(((0 : ℝ) - 2) ^ 2 / (2 * 1 ^ 2))) -
        (1 / (1 : ℝ)) * Real.exp (-(((0 : ℝ) - 0) ^ 2 / (2 * 1 ^ 2))) < 0 := by
      norm_num at *
    exact mul_neg_of_pos_of_neg hc hdiff
  · have hc : 0 < 1 / (2 * Real.sqrt (2 * Real.pi)) := by positivity
    have hexp : Real.exp (0 : ℝ) < Real.exp 2 := Real.exp_lt_exp.2 (by norm_num)
    have hdiff : 0 < (1 / (1 : ℝ)) * Real.exp (((0 : ℝ) - 2) ^ 2 / (2 * 1 ^ 2)) -
        (1 / (1 : ℝ)) * Real.exp (((0 : ℝ) - 0) ^ 2 / (2 * 1 ^ 2)) := by
      norm_num at *
    exact mul_pos hc hdiff

/-- Counterexample to Appendix B, line 1029: repeating `(N_th - μ₀)² / (2 σ₀²)` twice makes the
printed equation collapse to `-ln(σ₀ / σ₁) = 0` identically for every `N_th ∈ ℝ`, independent
of `N_th`, `μ₁`, and `σ₁`. -/
theorem erratum_log_equation_tautology (nth μ₀ σ₀ σ₁ : ℝ) :
    (nth - μ₀) ^ 2 / (2 * σ₀ ^ 2) - (nth - μ₀) ^ 2 / (2 * σ₀ ^ 2) - Real.log (σ₀ / σ₁) =
      -Real.log (σ₀ / σ₁) := by
  ring

/-- Counterexample to Section III.A (line 226): printing `1 + (v_eff R_v)² / (48 D_m)` instead
of `D_m + (v_eff R_v)² / (48 D_m)` differs from the physical Aris–Taylor effective diffusivity at
Table II's molecular diffusion coefficient `D_m = 9 × 10⁻⁹ m²/s`. -/
theorem erratum_arisTaylor_leading_one (v_eff : ℝ) :
    1 + (v_eff * tableIIVesselRadius) ^ 2 / (48 * tableIIMoleculeDiffusion) ≠
      arisTaylorEffectiveDiffusion tableIIMoleculeDiffusion v_eff tableIIVesselRadius := by
  rw [arisTaylorEffectiveDiffusion_apply]
  unfold tableIIMoleculeDiffusion
  intro h
  linarith

/-- Counterexample to Section IV (line 339): writing `Q = √(2 D_rx T) I` equates the covariance
matrix scalar to the standard deviation `√(2 D_rx T)` rather than the increment variance
`2 D_rx T`, which differ at Table II's `D_rx = 10⁻¹⁰ m²/s` and `T = 10⁻⁴ s`. -/
theorem erratum_process_noise_cov_vs_std :
    Real.sqrt (2 * tableIIRXDiffusion * tableIISamplingInterval) ≠
      2 * tableIIRXDiffusion * tableIISamplingInterval := by
  unfold tableIIRXDiffusion tableIISamplingInterval
  intro h
  have hsq := congr_arg (fun x : ℝ ↦ x ^ 2) h
  have hnonneg : (0 : ℝ) ≤ 2 * (1 / 10000000000) * (1 / 10000) := by norm_num
  rw [Real.sq_sqrt hnonneg] at hsq
  norm_num at hsq

/-- Counterexample to Section V.C, line 631: decoding `0` when `N_{rx,k} ≥ N_{th}` (the reverse
of Equations 41–42) yields error probability `1 - detectionErrorProb`, which exceeds `1 / 2` at
the midpoint `(μ₀ + μ₁) / 2` whenever `μ₀ < μ₁` and `σ₀, σ₁ > 0`. -/
theorem erratum_inverted_decision_rule {σ₀ σ₁ μ₀ μ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (hμ : μ₀ < μ₁) :
    1 / 2 < 1 - detectionErrorProb μ₀ σ₀ μ₁ σ₁ ((μ₀ + μ₁) / 2) := by
  have hlt := detectionErrorProb_midpoint_lt_half hσ₀ hσ₁ hμ
  linarith

end Papers.arxiv_2205_09596
