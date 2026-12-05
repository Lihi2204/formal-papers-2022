module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Sauer, "Epidemics: towards
   understanding undulation and decay", arXiv:2206.03133 (v1), https://arxiv.org/abs/2206.03133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2206_03133.CharacteristicRoots
public import Papers.arxiv_2206_03133.DecayEstimates
public import Papers.arxiv_2206_03133.KernelConvolution
public import Papers.arxiv_2206_03133.Linearization
public import Papers.arxiv_2206_03133.ModelReduction
public import Papers.arxiv_2206_03133.NonlinearStability
public import Papers.arxiv_2206_03133.PositivityAndBounds

/-!
# Section 10 Epidemic Model Analysis and Source Erratum Counterexample

Formalization of Section 10 of Niko Sauer, *"Epidemics: towards
understanding undulation and decay"*, `arXiv:2206.03133v1`, together with a compiling Lean
counterexample for the Section 9 unnumbered modal kernel bound (`undulation.tex`, lines
1220–1225), under standard Lean axioms.

## Main declarations

* Section 10 epidemic example: `exampleTheta`, `exampleBeta`, `exampleGamma`,
  `exampleInitF0`, `exampleTauSub`, `exampleTauSuper`, `example_subcritical_spectral_bounds`,
  `example_joint_hypotheses_nonvacuous`, and `example_supercritical_unstable_root`.
* Section 9 modal kernel bound erratum counterexample (`undulation.tex`, lines 1220–1225):
  `erratum_delayKernel_bound_counterexample`.

## Source correspondence

* Section 10 (`\label{example}`, Figs. 2–3): `example_subcritical_spectral_bounds`,
  `example_joint_hypotheses_nonvacuous`, `example_supercritical_unstable_root`.
* Section 9 erratum (`undulation.tex`, lines 1220–1225): `erratum_delayKernel_bound_counterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2206_03133

/-! ### Section 10: Concrete Epidemic Model Example -/

/-- Theta exponent `\theta = 2.8` in the Section 10 epidemic example. -/
@[expose] def exampleTheta : ℝ := 14 / 5

/-- Infection rate `\beta = 0.017` day`^{-1}` in the Section 10 epidemic example. -/
@[expose] def exampleBeta : ℝ := 17 / 1000

/-- Recovery rate `\gamma = 0.9` day`^{-1}` in the Section 10 epidemic example. -/
@[expose] def exampleGamma : ℝ := 9 / 10

/-- Initial normalized level `f_0 = 0.046` in the Section 10 epidemic example. -/
@[expose] def exampleInitF0 : ℝ := 23 / 500

/-- Subcritical infectiousness period `\tau = 32` days in the Section 10 epidemic example. -/
@[expose] def exampleTauSub : ℝ := 32

/-- Supercritical infectiousness period `\tau = 35` days in the Section 10 epidemic example. -/
@[expose] def exampleTauSuper : ℝ := 35

private lemma example_pi_gt : (31415 / 10000 : ℝ) < Real.pi := by
  linarith [Real.pi_gt_d4]

private lemma example_exp_b_lt :
    Real.exp (thetaScaledBeta exampleTheta exampleBeta exampleTauSub *
      starBeta exampleBeta exampleGamma) < 103 / 100 := by
  have hb_eq :
      thetaScaledBeta exampleTheta exampleBeta exampleTauSub *
        starBeta exampleBeta exampleGamma = 16184 / 573125 := by
    simp [thetaScaledBeta_apply, starBeta_apply, exampleTheta, exampleBeta, exampleGamma,
      exampleTauSub]
    norm_num
  rw [hb_eq]
  have h1 : Real.exp (16184 / 573125 : ℝ) < Real.exp (1 / 35 : ℝ) :=
    Real.exp_strictMono (by norm_num)
  have h2 : Real.exp (1 : ℝ) < 14 / 5 := by linarith [Real.exp_one_lt_d9]
  have h3 : (Real.exp (1 / 35 : ℝ)) ^ 35 < (103 / 100 : ℝ) ^ 35 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith
  have h4 : Real.exp (1 / 35 : ℝ) < 103 / 100 := by
    by_contra! hge
    have hpow := pow_le_pow_left₀ (by norm_num) hge 35
    linarith
  linarith

/-- **Section 10 subcritical parameter bounds (`\label{example}`, `\tau = 32`):**
For `\theta = 2.8`, `\beta = 0.017`, `\gamma = 0.9`, and `\tau = 32`, the dimensionless
parameters `b` and `c` satisfy `0 < b`, `0 < c`, `1 < B = c \exp(b) < \pi / 2`, `c < \pi`, and
`x_0 < -b < 0` (so all characteristic roots have strictly negative real part). -/
theorem example_subcritical_spectral_bounds :
    let βtilde := thetaScaledBeta exampleTheta exampleBeta exampleTauSub
    let βstar := starBeta exampleBeta exampleGamma
    let γstar := starGamma exampleBeta exampleGamma
    let b := βtilde * βstar
    let c := βtilde * γstar
    0 < b ∧ 0 < c ∧ 1 < c * Real.exp b ∧ c * Real.exp b < Real.pi / 2 ∧
      c < Real.pi ∧ charRootRe b c 0 < -b ∧ -b < 0 := by
  intro βtilde βstar γstar b c
  have hb_val : b = 16184 / 573125 := by
    simp [b, βtilde, βstar, thetaScaledBeta_apply, starBeta_apply, exampleTheta, exampleBeta,
      exampleGamma, exampleTauSub]
    norm_num
  have hc_val : c = 34272 / 22925 := by
    simp [c, βtilde, γstar, thetaScaledBeta_apply, starGamma_apply, exampleTheta, exampleBeta,
      exampleGamma, exampleTauSub]
    norm_num
  have hb_pos : 0 < b := by rw [hb_val]; norm_num
  have hc_pos : 0 < c := by rw [hc_val]; norm_num
  have hB_gt : 1 < c * Real.exp b := by
    have hexp1 : 1 < Real.exp b := Real.one_lt_exp_iff.mpr hb_pos
    have hc1 : (1 : ℝ) < c := by rw [hc_val]; norm_num
    nlinarith
  have hB_lt_pi2 : c * Real.exp b < Real.pi / 2 := by
    have hexp_lt : Real.exp b < 103 / 100 := example_exp_b_lt
    have hpi := example_pi_gt
    rw [hc_val]
    linarith
  have hc_lt_pi : c < Real.pi := by
    have hpi := example_pi_gt
    rw [hc_val]; linarith
  have hx₀_lt : charRootRe b c 0 < -b := by
    by_contra! hx_ge
    set x := charRootRe b c 0
    set y := charRootIm b c 0
    have hroot := charRoot_eq_zero hb_pos hc_pos hB_gt 0
    have hre := (charQuasiPoly_eq_zero_iff b c x y).mp hroot |>.1
    have hy_eq : y = charCurve b c x := charRootIm_eq_charCurve hb_pos hc_pos hB_gt 0
    have hx_le_xM : x ≤ maxAbscissa b c := (charRootRe_lt_maxAbscissa hb_pos hc_pos hB_gt 0).le
    have hnegb_le_xM : -b ≤ maxAbscissa b c := by
      rw [maxAbscissa_apply]
      linarith [maxShiftParam_pos (mul_pos hc_pos (Real.exp_pos b))]
    have hy_le_B : y ≤ c * Real.exp b := by
      have hk_negb : charCurve b c (-b) = c * Real.exp b := by
        rw [charCurve_apply, charCurveSq_apply]
        have hexp : Real.exp (-2 * -b) = (Real.exp b) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hexp, show -b + b = 0 by ring, zero_pow two_ne_zero, sub_zero]
        have hsq : c ^ 2 * Real.exp b ^ 2 = (c * Real.exp b) ^ 2 := by ring
        rw [hsq, Real.sqrt_sq (by positivity)]
      rw [hy_eq, ← hk_negb]
      rcases eq_or_lt_of_le hx_ge with h_eq | h_gt
      · rw [← h_eq]
      · exact ((strictAntiOn_charCurve hc_pos hB_gt) hnegb_le_xM hx_le_xM h_gt).le
    have hy_nn : 0 ≤ y := by rw [hy_eq]; exact Real.sqrt_nonneg _
    have hcos_pos : 0 < Real.cos y :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
    have h1 : 0 ≤ x + b := by linarith
    have h2 : 0 < c * Real.exp (-x) * Real.cos y := by positivity
    linarith
  exact ⟨hb_pos, hc_pos, hB_gt, hB_lt_pi2, hc_lt_pi, hx₀_lt, by linarith⟩

/-- **Joint non-vacuity of the main theorems on the Section 10 epidemic model (`\tau = 32`):**
For the Section 10 parameter choice `\theta = 2.8`, `\beta = 0.017`, `\gamma = 0.9`, `\tau = 32`
and constant positive initial history `\Phi(t) = f_0 = 0.046`, all hypotheses of Theorems
`\label{positivity}`, Corollary `\label{decay_1}`, `\eqref{est_k}`, and Theorem `\label{stability}`
hold simultaneously, yielding global positivity, explicit upper boundedness, uniform exponential
decay of both the linearized solution and the fundamental kernel `\mathfrak{K}`, and nonlinear
asymptotic convergence `f(t) \to 1` whenever the nonlinear forcing converges. -/
theorem example_joint_hypotheses_nonvacuous :
    let βtilde := thetaScaledBeta exampleTheta exampleBeta exampleTauSub
    let βstar := starBeta exampleBeta exampleGamma
    let γstar := starGamma exampleBeta exampleGamma
    let b := βtilde * βstar
    let c := βtilde * γstar
    let Φ₀ : ℝ → ℝ := fun _ ↦ exampleInitF0
    let φ : ℝ → ℝ := fun _ ↦ exampleInitF0 - 1
    (0 < βtilde ∧ 0 < βstar ∧ 0 < γstar ∧ βstar + γstar = 1) ∧
      (1 < c * Real.exp b ∧ charRootRe b c 0 < 0 ∧ c < Real.pi) ∧
      (ContinuousOn Φ₀ (Icc (-1 : ℝ) 0) ∧ ∀ t ∈ Icc (-1 : ℝ) 0, 0 < Φ₀ t) ∧
      (∀ t ≥ -1, 0 < logisticRecoverySol βtilde βstar γstar Φ₀ t) ∧
      (∀ t > 0, logisticRecoverySol βtilde βstar γstar Φ₀ t < max (Φ₀ 0) βstar⁻¹) ∧
      Tendsto (fun t ↦ linearDelaySol b c φ (fun _ ↦ 0) t) atTop (𝓝 0) ∧
      (∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧ ∀ t ≥ 0, |delayKernel b c t| ≤ C * Real.exp (-μ * t)) ∧
      ((∃ L : ℝ, Tendsto
          (fun t ↦ nonlinearForcing b c
            (shiftedLogisticRecoverySol βtilde βstar γstar φ t)
            (shiftedLogisticRecoverySol βtilde βstar γstar φ (t - 1))) atTop (𝓝 L)) →
        Tendsto (logisticRecoverySol βtilde βstar γstar Φ₀) atTop (𝓝 1)) := by
  intro βtilde βstar γstar b c Φ₀ φ
  have hβt : 0 < βtilde := by
    simp [βtilde, thetaScaledBeta_apply, exampleTheta, exampleBeta, exampleTauSub]
  have hβ : 0 < exampleBeta := by simp [exampleBeta]
  have hγ : 0 < exampleGamma := by simp [exampleGamma]
  have hβs : 0 < βstar := starBeta_pos hβ hγ
  have hγs : 0 < γstar := starGamma_pos hβ hγ
  have hsum : βstar + γstar = 1 := starBeta_add_starGamma_of_pos hβ hγ
  obtain ⟨hb_pos, hc_pos, hB_gt, _, hc_lt_pi, hx₀_lt, hnegb_neg⟩ :=
    example_subcritical_spectral_bounds
  have hx₀_neg : charRootRe b c 0 < 0 := lt_trans hx₀_lt hnegb_neg
  have hΦ₀_cont : ContinuousOn Φ₀ (Icc (-1 : ℝ) 0) := continuousOn_const
  have hΦ₀_pos : ∀ t ∈ Icc (-1 : ℝ) 0, 0 < Φ₀ t := fun _ _ ↦ by
    dsimp only [Φ₀, exampleInitF0]; norm_num
  have hφ_cont : ContinuousOn φ (Icc (-1 : ℝ) 0) := continuousOn_const
  have hφ_gt : ∀ t ∈ Icc (-1 : ℝ) 0, -1 < φ t := fun _ _ ↦ by
    dsimp only [φ, exampleInitF0]; norm_num
  have hΦ₀_eq : (fun t : ℝ ↦ 1 + φ t) = Φ₀ := by
    ext t; dsimp only [φ, Φ₀]; ring
  refine ⟨⟨hβt, hβs, hγs, hsum⟩, ⟨hB_gt, hx₀_neg, hc_lt_pi⟩, ⟨hΦ₀_cont, hΦ₀_pos⟩,
    fun t ht ↦ logisticRecoverySol_pos hβt hβs hΦ₀_cont hΦ₀_pos ht,
    fun t ht ↦ logisticRecovery_lt_max hβt hβs hγs hΦ₀_pos
      (logisticRecoverySol_continuousOn hβt hβs hΦ₀_cont hΦ₀_pos)
      (fun s hs ↦ logisticRecoverySol_eqOn_Icc hs)
      (fun s hs ↦ logisticRecoverySol_hasDerivAt hβt hβs hΦ₀_cont hΦ₀_pos hs) ht,
    linearDelaySol_tendsto_zero hb_pos hc_pos hB_gt hx₀_neg hc_lt_pi hφ_cont,
    delayKernel_exp_decay hb_pos hc_pos hB_gt hx₀_neg hc_lt_pi,
    fun hv_lim ↦ ?_⟩
  have hstab := (nonlinear_asymptotic_stability hβt hβs hγs hsum hB_gt hx₀_neg hc_lt_pi
    hφ_cont hφ_gt hv_lim).2.2
  rwa [hΦ₀_eq] at hstab

/-- **Section 10 supercritical instability threshold (`\label{example}`, `\tau = 35 > \tau_0`):**
When `\tau` is increased from `32` to `35` while holding `\theta = 2.8`, `\beta = 0.017`, and
`\gamma = 0.9` fixed, `\tau` exceeds the critical threshold
`\tau_0 = \mathrm{critTau}(\theta\beta, \gamma/\beta)` (`\approx 34.033` days), and the
characteristic quasipolynomial admits a root `s` with `\mathrm{Re}(s) > 0`. -/
theorem example_supercritical_unstable_root :
    let βeff := thetaScaledBeta exampleTheta exampleBeta 1
    let ρ := reproductionRecip exampleBeta exampleGamma
    let βtilde := thetaScaledBeta exampleTheta exampleBeta exampleTauSuper
    let b := βtilde * starBeta exampleBeta exampleGamma
    let c := βtilde * starGamma exampleBeta exampleGamma
    critTau βeff ρ < exampleTauSuper ∧
      ∃ s : ℂ, 0 < s.re ∧ charQuasiPoly b c s = 0 := by
  intro βeff ρ βtilde b c
  have hβeff_val : βeff = 119 / 2500 := by
    simp [βeff, thetaScaledBeta_apply, exampleTheta, exampleBeta]; norm_num
  have hρ_val : ρ = 900 / 17 := by
    simp [ρ, reproductionRecip_apply, exampleBeta, exampleGamma]; norm_num
  have hβeff_pos : 0 < βeff := by rw [hβeff_val]; norm_num
  have hρ_gt1 : 1 < ρ := by rw [hρ_val]; norm_num
  have hpi := example_pi_gt
  have harc_lt : Real.arccos (-ρ⁻¹) < 159 / 100 := by
    rw [Real.arccos_neg]
    have hinv_pos : 0 < ρ⁻¹ := inv_pos.mpr (by linarith)
    have hsin_lt : ρ⁻¹ < Real.sin (19 / 1000 : ℝ) := by
      have h1 := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 19 / 1000)
      rw [hρ_val]; norm_num at h1 ⊢; linarith
    have h_lo1 : -1 ≤ ρ⁻¹ := by
      have : (0 : ℝ) ≤ ρ⁻¹ := hinv_pos.le
      linarith
    have h_hi1 : ρ⁻¹ ≤ 1 := by rw [hρ_val]; norm_num
    have h_lo2 : -(Real.pi / 2) ≤ (19 / 1000 : ℝ) := by linarith [Real.pi_gt_three]
    have h_hi2 : (19 / 1000 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have harcsin_lt : Real.arcsin ρ⁻¹ < 19 / 1000 :=
      (Real.arcsin_lt_iff_lt_sin ⟨h_lo1, h_hi1⟩ ⟨h_lo2, h_hi2⟩).mpr hsin_lt
    have harc_eq : Real.arccos ρ⁻¹ = Real.pi / 2 - Real.arcsin ρ⁻¹ :=
      Real.arccos_eq_pi_div_two_sub_arcsin ρ⁻¹
    linarith [Real.pi_lt_d4]
  have hsqrt_gt : (5293 / 100 : ℝ) < (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [hρ_val]; norm_num
  have hcritB_lt : critB ρ < 301 / 10000 := by
    rw [critB_apply, Real.rpow_neg (by nlinarith), ← div_eq_inv_mul]
    have h1 : Real.arccos (-ρ⁻¹) / (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) < (159 / 100) / (5293 / 100) :=
      div_lt_div₀ harc_lt hsqrt_gt.le (by positivity) (by positivity)
    linarith
  have hcritB_pos : 0 < critB ρ := by
    rw [critB_apply, Real.rpow_neg (by nlinarith), ← div_eq_inv_mul]
    have harc_pos : 0 < Real.arccos (-ρ⁻¹) :=
      Real.arccos_pos.mpr (by rw [hρ_val]; norm_num)
    have hden_pos : 0 < (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (by rw [hρ_val]; norm_num) _
    exact div_pos harc_pos hden_pos
  have hcritTau_lt : critTau βeff ρ < 342 / 10 := by
    rw [critTau_apply, hβeff_val]
    have hprod : (1 + ρ) * critB ρ < (1 + 900 / 17) * (301 / 10000) := by
      calc (1 + ρ) * critB ρ < (1 + ρ) * (301 / 10000) :=
            mul_lt_mul_of_pos_left hcritB_lt (by linarith)
        _ = (1 + 900 / 17) * (301 / 10000) := by rw [hρ_val]
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 119 / 2500)]
    linarith
  have htau_gt : critTau βeff ρ < exampleTauSuper := by
    have : (342 / 10 : ℝ) < exampleTauSuper := by simp [exampleTauSuper]; norm_num
    linarith
  set σ := exampleTauSuper - critTau βeff ρ
  have hσ_pos : 0 < σ := sub_pos.mpr htau_gt
  have hcritTau_gt : 30 < critTau βeff ρ := by
    rw [critTau_apply, hβeff_val, critB_apply, Real.rpow_neg (by nlinarith), ← div_eq_inv_mul]
    have harc_gt : 3 / 2 < Real.arccos (-ρ⁻¹) := by
      rw [Real.arccos_neg]
      have harc_nonneg : 0 ≤ Real.arcsin ρ⁻¹ :=
        Real.arcsin_nonneg.mpr (inv_nonneg.mpr (by linarith))
      have harcsin_lt : Real.arcsin ρ⁻¹ < 19 / 1000 := by
        rw [Real.arcsin_lt_iff_lt_sin
          ⟨by rw [hρ_val]; norm_num, by rw [hρ_val]; norm_num⟩
          ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩]
        have h1 := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 19 / 1000)
        rw [hρ_val]; norm_num at h1 ⊢; linarith
      have harc_eq : Real.arccos ρ⁻¹ = Real.pi / 2 - Real.arcsin ρ⁻¹ :=
        Real.arccos_eq_pi_div_two_sub_arcsin ρ⁻¹
      linarith [Real.pi_gt_three]
    have hsqrt_lt : (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) < 53 := by
      rw [← Real.sqrt_eq_rpow]
      refine Real.sqrt_lt' (by norm_num) |>.mpr ?_
      rw [hρ_val]; norm_num
    have hden_pos : 0 < (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (by rw [hρ_val]; norm_num) _
    have hB_gt : 3 / 106 < Real.arccos (-ρ⁻¹) / (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) := by
      calc (3 : ℝ) / 106 = (3 / 2) / 53 := by norm_num
        _ < Real.arccos (-ρ⁻¹) / (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) :=
            div_lt_div₀ harc_gt hsqrt_lt.le (by positivity) hden_pos
    have hprod_gt : (1 + 900 / 17 : ℝ) * (3 / 106) <
        (1 + ρ) * (Real.arccos (-ρ⁻¹) / (ρ ^ 2 - 1) ^ (1 / 2 : ℝ)) := by
      calc (1 + 900 / 17 : ℝ) * (3 / 106)
          = (1 + ρ) * (3 / 106) := by rw [hρ_val]
        _ < (1 + ρ) * (Real.arccos (-ρ⁻¹) / (ρ ^ 2 - 1) ^ (1 / 2 : ℝ)) :=
            mul_lt_mul_of_pos_left hB_gt (by linarith)
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 119 / 2500)]
    linarith
  have hβeff_lt : βeff < βeff * ρ := lt_mul_of_one_lt_right hβeff_pos hρ_gt1
  have hρ_div : (βeff * ρ) / βeff = ρ := mul_div_cancel_left₀ ρ hβeff_pos.ne'
  have hσ_upper : βeff * σ ≤
      (((βeff * ρ) / βeff + 1) / ((βeff * ρ) / βeff - 1)) ^ (1 / 2 : ℝ) *
        (Real.pi - (((βeff * ρ) / βeff) ^ 2 - 1) ^ (1 / 2 : ℝ) *
          critB ((βeff * ρ) / βeff)) := by
    rw [hρ_div]
    have hfac1 : (1 : ℝ) ≤ ((ρ + 1) / (ρ - 1)) ^ (1 / 2 : ℝ) := by
      refine Real.one_le_rpow ?_ (by norm_num)
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hsqrt_le : (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) ≤ ρ := by
      rw [← Real.sqrt_eq_rpow]
      calc Real.sqrt (ρ ^ 2 - 1) ≤ Real.sqrt (ρ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = ρ := Real.sqrt_sq (by linarith)
    have hβσ_lt : βeff * σ < 1 := by
      dsimp only [σ]
      have htau_val : exampleTauSuper = 35 := rfl
      rw [htau_val]
      calc βeff * (35 - critTau βeff ρ)
          = (119 / 2500) * (35 - critTau βeff ρ) := by rw [hβeff_val]
        _ < (119 / 2500) * 5 := by linarith
        _ < 1 := by norm_num
    have h1_le_diff : 1 ≤ Real.pi - (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) * critB ρ := by
      have hprod_lt2 : (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) * critB ρ < 2 := by
        calc (ρ ^ 2 - 1) ^ (1 / 2 : ℝ) * critB ρ
            ≤ ρ * (301 / 10000) := by gcongr
          _ < 2 := by rw [hρ_val]; norm_num
      linarith
    nlinarith
  obtain ⟨s, hs_re, hs_root⟩ := exists_pos_root_of_tau_add hβeff_pos hβeff_lt hσ_pos hσ_upper
  rw [hρ_div] at hs_root
  have hb_match :
      scaledBeta βeff (critTau βeff ρ + σ) * starBeta βeff (βeff * ρ) = b := by
    dsimp only [σ, b, βtilde, βeff, ρ]
    rw [add_sub_cancel]
    simp only [scaledBeta_apply, thetaScaledBeta_apply, starBeta_apply, reproductionRecip_apply]
    have hβ : exampleBeta ≠ 0 := by simp [exampleBeta]
    have hθ : exampleTheta ≠ 0 := by simp [exampleTheta]
    have hsum_ne : exampleBeta + exampleGamma ≠ 0 := by
      simp [exampleBeta, exampleGamma]; norm_num
    field_simp [hβ, hθ, hsum_ne]
  have hc_match :
      scaledBeta βeff (critTau βeff ρ + σ) * starGamma βeff (βeff * ρ) = c := by
    dsimp only [σ, c, βtilde, βeff, ρ]
    rw [add_sub_cancel]
    simp only [scaledBeta_apply, thetaScaledBeta_apply, starGamma_apply, reproductionRecip_apply]
    have hβ : exampleBeta ≠ 0 := by simp [exampleBeta]
    have hθ : exampleTheta ≠ 0 := by simp [exampleTheta]
    have hsum_ne : exampleBeta + exampleGamma ≠ 0 := by
      simp [exampleBeta, exampleGamma]; norm_num
    field_simp [hβ, hθ, hsum_ne]
  rw [hb_match, hc_match] at hs_root
  exact ⟨htau_gt, s, hs_re, hs_root⟩

/-! ### Source Erratum Counterexample for Section 9 Lines 1220–1225 -/

private lemma delayKernel_at_two {b c : ℝ} :
    delayKernel b c 2 = Real.exp (-2 * b) * (1 - c * Real.exp b) := by
  have hsol := linearDelaySol_step b c (fun s ↦ Real.exp (-b * (s + 1))) (fun _ ↦ 0) 0
    (by simp : ((1 : ℝ)) ∈ Set.Icc ((0 : ℕ) : ℝ) (((0 : ℕ) : ℝ) + 1))
  simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul, zero_sub] at hsol
  rw [linearDelaySol_of_nonpos b c _ _ le_rfl] at hsol
  have hint :
      (∫ s in (0 : ℝ)..1,
        Real.exp (b * s) * -(c * linearDelaySol b c (fun u ↦ Real.exp (-b * (u + 1)))
          (fun _ ↦ 0) (s - 1))) = -c := by
    have hcongr : Set.EqOn
        (fun s ↦ Real.exp (b * s) * -(c * linearDelaySol b c (fun u ↦ Real.exp (-b * (u + 1)))
          (fun _ ↦ 0) (s - 1)))
        (fun _ : ℝ ↦ -c) (Set.uIcc 0 1) := by
      intro s hs
      dsimp only
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [linearDelaySol_of_nonpos b c _ _ (by linarith [hs.2])]
      have h1 : Real.exp (b * s) * Real.exp (-b * (s - 1 + 1)) = 1 := by
        rw [← Real.exp_add, show b * s + -b * (s - 1 + 1) = 0 by ring, Real.exp_zero]
      calc Real.exp (b * s) * -(c * Real.exp (-b * (s - 1 + 1)))
          = -c * (Real.exp (b * s) * Real.exp (-b * (s - 1 + 1))) := by ring
        _ = -c * 1 := by rw [h1]
        _ = -c := mul_one (-c)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, one_mul]
  rw [hint] at hsol
  have hkern : delayKernel b c 2 =
      linearDelaySol b c (fun s ↦ Real.exp (-b * (s + 1))) (fun _ ↦ 0) 1 := by
    rw [delayKernel_of_nonneg b c (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hkern]
  calc linearDelaySol b c (fun s ↦ Real.exp (-b * (s + 1))) (fun _ ↦ 0) 1
      = Real.exp (-b * 1) * (Real.exp (b * 1) *
          linearDelaySol b c (fun s ↦ Real.exp (-b * (s + 1))) (fun _ ↦ 0) 1) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
    _ = Real.exp (-b * 1) * (Real.exp (-b * (0 + 1)) + -c) := by rw [hsol]
    _ = Real.exp (-2 * b) * (1 - c * Real.exp b) := by
          have hexp2 : Real.exp (-b * 1) * Real.exp (-b * (0 + 1)) = Real.exp (-2 * b) := by
            rw [← Real.exp_add]; congr 1; ring
          have hexp_mul : Real.exp (-b * 1) * (-c) = -Real.exp (-2 * b) * (c * Real.exp b) := by
            have heq : Real.exp (-2 * b) * Real.exp b = Real.exp (-b * 1) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (-b * 1) * (-c) = -(c * Real.exp (-b * 1)) := by ring
              _ = -(c * (Real.exp (-2 * b) * Real.exp b)) := by rw [heq]
              _ = -Real.exp (-2 * b) * (c * Real.exp b) := by ring
          calc Real.exp (-b * 1) * (Real.exp (-b * (0 + 1)) + -c)
              = Real.exp (-b * 1) * Real.exp (-b * (0 + 1)) + Real.exp (-b * 1) * (-c) := by
                  ring
            _ = Real.exp (-2 * b) + (-Real.exp (-2 * b) * (c * Real.exp b)) := by
                  rw [hexp2, hexp_mul]
            _ = Real.exp (-2 * b) * (1 - c * Real.exp b) := by ring

private lemma exp_charRootRe_zero_lt_of_pi_div_two_lt {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : Real.pi / 2 < c * Real.exp b) :
    Real.exp (charRootRe b c 0) < 2 * c / Real.pi := by
  have hB1 : 1 < c * Real.exp b := lt_trans (by linarith [Real.pi_gt_three]) hB
  have hy_mem := charRootIm_mem_Ioo hb hc hB1 0
  have hy_pos : 0 < charRootIm b c 0 := by
    have := hy_mem.1; simp only [Nat.cast_zero, mul_zero, zero_mul] at this; exact this
  have hy_lt_pi : charRootIm b c 0 < Real.pi := by
    have := hy_mem.2; simp only [Nat.cast_zero, mul_zero, zero_add, one_mul] at this
    exact this
  have hroot := (charQuasiPoly_eq_zero_iff b c (charRootRe b c 0) (charRootIm b c 0)).mp
    (by
      rw [← charRoot_re b c 0, ← charRoot_im b c 0, Complex.re_add_im]
      exact charRoot_eq_zero hb hc hB1 0)
  rcases le_or_gt (charRootIm b c 0) (Real.pi / 2) with hy_le | hy_gt
  · have hcos_nn : 0 ≤ Real.cos (charRootIm b c 0) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hy_le⟩
    have hxb_le : charRootRe b c 0 + b ≤ 0 := by
      have hterm_nn : 0 ≤ c * Real.exp (-charRootRe b c 0) * Real.cos (charRootIm b c 0) :=
        mul_nonneg (mul_nonneg hc.le (Real.exp_pos _).le) hcos_nn
      linarith [hroot.1]
    have hx_le : charRootRe b c 0 ≤ -b := by linarith
    have hexp_le : Real.exp (charRootRe b c 0) ≤ Real.exp (-b) := Real.exp_le_exp.mpr hx_le
    have hexp_lt : Real.exp (-b) < 2 * c / Real.pi := by
      rw [Real.exp_neg, lt_div_iff₀ Real.pi_pos]
      have h1 : Real.pi < 2 * c * Real.exp b := by linarith
      calc (Real.exp b)⁻¹ * Real.pi < (Real.exp b)⁻¹ * (2 * c * Real.exp b) :=
            mul_lt_mul_of_pos_left h1 (inv_pos.mpr (Real.exp_pos b))
        _ = 2 * c := by field_simp [(Real.exp_pos b).ne']
    exact lt_of_le_of_lt hexp_le hexp_lt
  · have hsin_pos : 0 < Real.sin (charRootIm b c 0) := Real.sin_pos_of_pos_of_lt_pi hy_pos hy_lt_pi
    have hsin_le : Real.sin (charRootIm b c 0) ≤ 1 := Real.sin_le_one _
    have hexp_eq : Real.exp (charRootRe b c 0) =
        c * Real.sin (charRootIm b c 0) / charRootIm b c 0 := by
      rw [charRootRe_apply, Real.exp_log (div_pos (mul_pos hc hsin_pos) hy_pos)]
    rw [hexp_eq]
    have hnum_le : c * Real.sin (charRootIm b c 0) ≤ c := mul_le_of_le_one_right hc.le hsin_le
    calc c * Real.sin (charRootIm b c 0) / charRootIm b c 0
        ≤ c / charRootIm b c 0 := div_le_div_of_nonneg_right hnum_le hy_pos.le
      _ < c / (Real.pi / 2) := div_lt_div_of_pos_left hc (by linarith [Real.pi_pos]) hy_gt
      _ = 2 * c / Real.pi := by ring

private lemma riemannZeta_ofReal_re_eq_tsum' {p : ℝ} (hp : 1 < p) :
    (riemannZeta (p : ℂ)).re = ∑' n : ℕ, 1 / (n : ℝ) ^ p := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hp)]
  have hterm : ∀ n : ℕ, (1 / (n : ℂ) ^ (p : ℂ)) = ((1 / (n : ℝ) ^ p : ℝ) : ℂ) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | _
    · simp [(by linarith : p ≠ 0)]
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_div, Complex.ofReal_one]
  simp_rw [hterm]
  rw [Complex.re_tsum (Complex.summable_ofReal.mpr (Real.summable_one_div_nat_rpow.mpr hp))]
  exact tsum_congr fun n ↦ Complex.ofReal_re _

private lemma riemannZeta_three_re_le : (riemannZeta ((3 : ℝ) : ℂ)).re ≤ 5 / 4 := by
  rw [riemannZeta_ofReal_re_eq_tsum' (by norm_num : (1 : ℝ) < 3)]
  have hpart : ∀ N : ℕ, (∑ n ∈ Finset.range (N + 1), 1 / (n : ℝ) ^ (3 : ℝ)) ≤ 5 / 4 := by
    intro N
    induction N with
    | zero => norm_num
    | succ k _ =>
      have hterm_le :
          ∀ n ∈ Finset.range (k + 2),
            1 / (n : ℝ) ^ (3 : ℝ) ≤
              if n = 0 then 0
              else if n = 1 then 1
              else (1 / 2 : ℝ) * (1 / ((n - 1 : ℝ) * n) - 1 / ((n : ℝ) * (n + 1))) := by
        intro n _
        rcases n with _ | _ | m
        · norm_num
        · norm_num
        · set r : ℝ := ((m + 2 : ℕ) : ℝ)
          have hr2 : 2 ≤ r := by dsimp only [r]; push_cast; linarith
          have hr1_pos : 0 < r - 1 := by linarith
          have hr_cube : r ^ (3 : ℝ) = r ^ (3 : ℕ) := by norm_cast
          rw [hr_cube]
          have hden : 0 < (r - 1) * r * (r + 1) := by positivity
          have hden_le : (r - 1) * r * (r + 1) ≤ r ^ 3 := by
            have hdiff : r ^ 3 - (r - 1) * r * (r + 1) = r := by ring
            linarith
          have h1 : 1 / r ^ 3 ≤ 1 / ((r - 1) * r * (r + 1)) :=
            one_div_le_one_div_of_le hden hden_le
          have hid : 1 / ((r - 1) * r * (r + 1)) =
              (1 / 2 : ℝ) * (1 / ((r - 1) * r) - 1 / (r * (r + 1))) := by
            have hr0 : r ≠ 0 := by linarith
            have hr1 : r - 1 ≠ 0 := by linarith
            have hrp1 : r + 1 ≠ 0 := by linarith
            field_simp [hr0, hr1, hrp1]; ring
          have hid' :
              1 / r ^ 3 ≤ (1 / 2 : ℝ) * (1 / ((r - 1) * r) - 1 / (r * (r + 1))) :=
            h1.trans_eq hid
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
          exact hid'
      have htele : ∀ n : ℕ,
          (∑ i ∈ Finset.range (n + 2),
            if i = 0 then (0 : ℝ)
            else if i = 1 then 1
            else (1 / 2 : ℝ) * (1 / ((i - 1 : ℝ) * i) - 1 / ((i : ℝ) * (i + 1)))) =
            5 / 4 - 1 / (2 * ((n + 1 : ℝ) * (n + 2))) := by
        intro n
        induction n with
        | zero =>
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          norm_num
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
          push_cast
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
          have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
          have hsub : ((m : ℝ) + 2 - 1) = (m : ℝ) + 1 := by ring
          rw [hsub]
          field_simp [hm1, hm2, hm3]; ring
      calc (∑ n ∈ Finset.range (k + 1 + 1), 1 / (n : ℝ) ^ (3 : ℝ))
          ≤ ∑ n ∈ Finset.range (k + 2),
              if n = 0 then (0 : ℝ)
              else if n = 1 then 1
              else (1 / 2 : ℝ) * (1 / ((n - 1 : ℝ) * n) - 1 / ((n : ℝ) * (n + 1))) :=
            Finset.sum_le_sum hterm_le
        _ = 5 / 4 - 1 / (2 * ((k + 1 : ℝ) * (k + 2))) := htele k
        _ ≤ 5 / 4 := by
            have : 0 ≤ 1 / (2 * ((k + 1 : ℝ) * (k + 2))) := by positivity
            linarith
  exact Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun n ↦ by
    rcases n with _ | m
    · norm_num
    · exact hpart m

/-- **Source erratum counterexample for Section 9 lines 1220–1225 (`arXiv:2206.03133v1`):**
With standing parameters `\tilde{\beta} = 1201 / 200`, `\beta^* = 1200 / 1201`,
`\gamma^* = 1 / 1201` (giving `b = 6`, `c = 1 / 200`, `1 < B < \pi`, `x_0 < 0`, `c < \pi`)
and `t = 2 > 1`, the literal Section 9 unnumbered bound
`|\mathfrak{K}(t)| < 2 (c |x_0|)^{-1} \exp(-|x_0| (t + 1)) +`
`2 (E c)^{-1} \zeta(t + 1) \exp(-\lambda (t + 1))` fails strictly. -/
theorem erratum_delayKernel_bound_counterexample :
    let βtilde : ℝ := 1201 / 200
    let βstar : ℝ := 1200 / 1201
    let γstar : ℝ := 1 / 1201
    let b := βtilde * βstar
    let c := βtilde * γstar
    let lam := Real.log (Real.pi / c)
    0 < βtilde ∧ 0 < βstar ∧ 0 < γstar ∧ βstar + γstar = 1 ∧
      1 < c * Real.exp b ∧ charRootRe b c 0 < 0 ∧ c < Real.pi ∧
      2 * (c * |charRootRe b c 0|)⁻¹ * Real.exp (-|charRootRe b c 0| * ((2 : ℝ) + 1)) +
          2 * (auxParamE b c * c)⁻¹ * (riemannZeta (((2 : ℝ) + 1 : ℝ) : ℂ)).re *
            Real.exp (-lam * ((2 : ℝ) + 1)) <
        |delayKernel b c 2| := by
  intro βtilde βstar γstar b c lam
  have hb_val : b = 6 := by simp only [b, βtilde, βstar]; norm_num
  have hc_val : c = 1 / 200 := by simp only [c, βtilde, γstar]; norm_num
  have hb_pos : 0 < b := by rw [hb_val]; norm_num
  have hc_pos : 0 < c := by rw [hc_val]; norm_num
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_lt : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  have he1_gt : (271828 / 100000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he1_lt : Real.exp 1 < (27183 / 10000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he6_eq : Real.exp 6 = (Real.exp 1) ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  have he6_gt : (4034 / 10 : ℝ) < Real.exp 6 := by
    rw [he6_eq]
    have hpow : (271828 / 100000 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
      pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num)
    exact lt_trans (by norm_num : (4034 / 10 : ℝ) < (271828 / 100000 : ℝ) ^ 6) hpow
  have he6_lt : Real.exp 6 < (4035 / 10 : ℝ) := by
    rw [he6_eq]
    have hpow : (Real.exp 1) ^ 6 < (27183 / 10000 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ he1_lt (Real.exp_pos 1).le (by norm_num)
    exact lt_trans hpow (by norm_num : (27183 / 10000 : ℝ) ^ 6 < 4035 / 10)
  have hB_gt_two : 2 < c * Real.exp b := by rw [hb_val, hc_val]; linarith
  have hB_gt : 1 < c * Real.exp b := by linarith
  have hB_gt_pi2 : Real.pi / 2 < c * Real.exp b := by linarith
  have hexp_x0_lt : Real.exp (charRootRe b c 0) < 2 * c / Real.pi :=
    exp_charRootRe_zero_lt_of_pi_div_two_lt hb_pos hc_pos hB_gt_pi2
  have hexp_x0_lt1 : Real.exp (charRootRe b c 0) < 1 := by
    have hlt : 2 * c / Real.pi < 1 := by
      rw [div_lt_one Real.pi_pos, hc_val]; linarith
    exact lt_trans hexp_x0_lt hlt
  have hx0_neg : charRootRe b c 0 < 0 := Real.exp_lt_one_iff.mp hexp_x0_lt1
  have h_abs_x0 : |charRootRe b c 0| = -charRootRe b c 0 := abs_of_neg hx0_neg
  have he5_lt : Real.exp 5 < 300 := by
    rw [show Real.exp 5 = (Real.exp 1) ^ 5 by rw [← Real.exp_nat_mul]; norm_num]
    have hpow : (Real.exp 1) ^ 5 < (28 / 10 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ (by linarith) (Real.exp_pos 1).le (by norm_num)
    exact lt_trans hpow (by norm_num : (28 / 10 : ℝ) ^ 5 < 300)
  have h_abs_x0_gt : 5 < |charRootRe b c 0| := by
    have h300_lt : (300 : ℝ) < Real.pi / (2 * c) := by
      rw [lt_div_iff₀ (by linarith), hc_val]; linarith
    have hexp5_lt : Real.exp 5 < Real.pi / (2 * c) := lt_trans he5_lt h300_lt
    have hexp_neg_lt : Real.exp 5 < Real.exp (-charRootRe b c 0) := by
      rw [Real.exp_neg]
      have h1 : (Real.pi / (2 * c)) ≤ (Real.exp (charRootRe b c 0))⁻¹ := by
        have hid : Real.pi / (2 * c) = (2 * c / Real.pi)⁻¹ := by rw [inv_div]
        rw [hid]
        exact inv_anti₀ (Real.exp_pos _) hexp_x0_lt.le
      exact lt_of_lt_of_le hexp5_lt h1
    rw [h_abs_x0]
    exact Real.exp_lt_exp.mp hexp_neg_lt
  have hterm1_lt :
      2 * (c * |charRootRe b c 0|)⁻¹ * Real.exp (-|charRootRe b c 0| * ((2 : ℝ) + 1)) <
        26 / 10000000 := by
    have hexp3_eq : Real.exp (-|charRootRe b c 0| * ((2 : ℝ) + 1)) =
        (Real.exp (charRootRe b c 0)) ^ 3 := by
      rw [h_abs_x0, neg_neg, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have hexp3_lt : Real.exp (-|charRootRe b c 0| * ((2 : ℝ) + 1)) < (2 * c / Real.pi) ^ 3 := by
      rw [hexp3_eq]
      exact pow_lt_pow_left₀ hexp_x0_lt (Real.exp_pos _).le (by norm_num)
    have hc_abs_gt : 1 / 40 < c * |charRootRe b c 0| := by
      calc (1 / 40 : ℝ) = (1 / 200) * 5 := by norm_num
        _ = c * 5 := by rw [hc_val]
        _ < c * |charRootRe b c 0| := mul_lt_mul_of_pos_left h_abs_x0_gt hc_pos
    have hinv_lt : (c * |charRootRe b c 0|)⁻¹ < 40 := by
      have hmul : (1 : ℝ) < 40 * (c * |charRootRe b c 0|) := by
        calc (1 : ℝ) = 40 * (1 / 40) := by norm_num
          _ < 40 * (c * |charRootRe b c 0|) := mul_lt_mul_of_pos_left hc_abs_gt (by norm_num)
      exact (inv_lt_iff_one_lt_mul₀ (mul_pos hc_pos (abs_pos.mpr hx0_neg.ne))).mpr hmul
    have h2pi_lt : (2 * c / Real.pi) ^ 3 < (1 / 314 : ℝ) ^ 3 := by
      have hlt : 2 * c / Real.pi < 1 / 314 := by
        rw [hc_val, div_lt_div_iff₀ Real.pi_pos (by norm_num)]; linarith
      exact pow_lt_pow_left₀ hlt (div_nonneg (by linarith) Real.pi_pos.le) (by norm_num)
    have hprod_lt :
        2 * (c * |charRootRe b c 0|)⁻¹ * Real.exp (-|charRootRe b c 0| * ((2 : ℝ) + 1)) <
          2 * 40 * (1 / 314 : ℝ) ^ 3 := by
      calc 2 * (c * |charRootRe b c 0|)⁻¹ * Real.exp (-|charRootRe b c 0| * ((2 : ℝ) + 1))
          < 2 * 40 * Real.exp (-|charRootRe b c 0| * ((2 : ℝ) + 1)) := by
            gcongr
        _ < 2 * 40 * (2 * c / Real.pi) ^ 3 := by gcongr
        _ < 2 * 40 * (1 / 314 : ℝ) ^ 3 := by gcongr
    linarith [show (2 : ℝ) * 40 * (1 / 314 : ℝ) ^ 3 < 26 / 10000000 by norm_num]
  have hE_gt : (9 / 10 : ℝ) < auxParamE b c := by
    rw [auxParamE_apply]
    refine Real.lt_sqrt_of_sq_lt ?_
    have hB_pos : 0 < c * Real.exp b := by linarith
    have hB_inv_lt : (c * Real.exp b)⁻¹ < 1 / 2 := by
      rw [inv_lt_iff_one_lt_mul₀ hB_pos]; linarith
    have he_inv_lt : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
      linarith
    have hsq : (c * Real.exp b)⁻¹ ^ 2 < (1 / 2 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hB_inv_lt (by positivity) (by norm_num)
    have hprod_lt : (c * Real.exp b)⁻¹ ^ 2 * Real.exp (-1) < (1 / 2 : ℝ) ^ 2 * (1 / 2) := by
      nlinarith [Real.exp_pos (-1 : ℝ)]
    linarith
  have hterm2_lt :
      2 * (auxParamE b c * c)⁻¹ * (riemannZeta (((2 : ℝ) + 1 : ℝ) : ℂ)).re *
          Real.exp (-lam * ((2 : ℝ) + 1)) <
        23 / 10000000 := by
    have hE_pos : 0 < auxParamE b c := auxParamE_pos hB_gt
    have hzeta_le : (riemannZeta (((2 : ℝ) + 1 : ℝ) : ℂ)).re ≤ 5 / 4 := by
      rw [show ((2 : ℝ) + 1 : ℝ) = 3 by ring]
      exact riemannZeta_three_re_le
    have hzeta_nn : 0 ≤ (riemannZeta (((2 : ℝ) + 1 : ℝ) : ℂ)).re := by
      rw [show ((2 : ℝ) + 1 : ℝ) = 3 by ring,
        riemannZeta_ofReal_re_eq_tsum' (by norm_num : (1 : ℝ) < 3)]
      exact tsum_nonneg fun _ ↦ by positivity
    have hEc_inv_lt : (auxParamE b c * c)⁻¹ < 2000 / 9 := by
      rw [inv_lt_iff_one_lt_mul₀ (mul_pos hE_pos hc_pos), hc_val]; nlinarith
    have hlam_eq : Real.exp (-lam * ((2 : ℝ) + 1)) = (c / Real.pi) ^ 3 := by
      dsimp only [lam]
      rw [show -Real.log (Real.pi / c) * ((2 : ℝ) + 1) =
          (3 : ℕ) * Real.log (c / Real.pi) by
          rw [show c / Real.pi = (Real.pi / c)⁻¹ by rw [inv_div], Real.log_inv]; push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (div_pos hc_pos Real.pi_pos)]
    have hcp3_lt : (c / Real.pi) ^ 3 < (1 / 628 : ℝ) ^ 3 := by
      have hlt : c / Real.pi < 1 / 628 := by
        rw [hc_val, div_lt_div_iff₀ Real.pi_pos (by norm_num)]; linarith
      exact pow_lt_pow_left₀ hlt (div_nonneg hc_pos.le Real.pi_pos.le) (by norm_num)
    rw [hlam_eq]
    have hprod_lt :
        2 * (auxParamE b c * c)⁻¹ * (riemannZeta (((2 : ℝ) + 1 : ℝ) : ℂ)).re *
            (c / Real.pi) ^ 3 <
          2 * (2000 / 9) * (5 / 4) * (1 / 628 : ℝ) ^ 3 := by
      calc 2 * (auxParamE b c * c)⁻¹ * (riemannZeta (((2 : ℝ) + 1 : ℝ) : ℂ)).re *
              (c / Real.pi) ^ 3
          ≤ 2 * (auxParamE b c * c)⁻¹ * (5 / 4) * (c / Real.pi) ^ 3 := by gcongr
        _ < 2 * (2000 / 9) * (5 / 4) * (c / Real.pi) ^ 3 := by gcongr
        _ < 2 * (2000 / 9) * (5 / 4) * (1 / 628 : ℝ) ^ 3 := by gcongr
    linarith [show (2 : ℝ) * (2000 / 9) * (5 / 4) * (1 / 628 : ℝ) ^ 3 < 23 / 10000000 by
      norm_num]
  have hK_gt : (624 / 100000000 : ℝ) < |delayKernel b c 2| := by
    rw [delayKernel_at_two, hb_val, hc_val, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1_neg : (1 : ℝ) - (1 / 200) * Real.exp 6 < 0 := by linarith
    rw [abs_of_neg h1_neg]
    have hexp_neg12 : Real.exp (-2 * 6) = (Real.exp 6)⁻¹ ^ 2 := by
      rw [show (-2 * 6 : ℝ) = -(6 + 6) by ring, Real.exp_neg, Real.exp_add]; ring
    have he6_inv_gt : (10 / 4035 : ℝ) < (Real.exp 6)⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ (Real.exp_pos 6)]
      linarith
    have he12_gt : (10 / 4035 : ℝ) ^ 2 < Real.exp (-2 * 6) := by
      rw [hexp_neg12]
      exact pow_lt_pow_left₀ he6_inv_gt (by norm_num) (by norm_num)
    have hsub_gt : (1017 / 1000 : ℝ) < (1 / 200) * Real.exp 6 - 1 := by linarith
    have hmul : (10 / 4035 : ℝ) ^ 2 * (1017 / 1000) <
        Real.exp (-2 * 6) * -((1 : ℝ) - (1 / 200) * Real.exp 6) := by
      nlinarith
    linarith [show (624 / 100000000 : ℝ) < (10 / 4035 : ℝ) ^ 2 * (1017 / 1000) by norm_num]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hB_gt, hx0_neg,
    by rw [hc_val]; linarith, ?_⟩
  linarith

end Papers.arxiv_2206_03133

end
