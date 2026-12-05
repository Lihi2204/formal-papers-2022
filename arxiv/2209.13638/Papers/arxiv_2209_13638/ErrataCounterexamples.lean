module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Song, Zheng Shi, Qingping Dou,
   Guanghua Yang, Yunfei Li, Shaodan Ma, "Outage Probability Analysis of HARQ-Aided Terahertz
   Communications", arXiv:2209.13638 (v1), https://arxiv.org/abs/2209.13638. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13638.ChannelModel
public import Papers.arxiv_2209_13638.EnvelopeDistribution
public import Papers.arxiv_2209_13638.ChaseCombiningMellin
public import Papers.arxiv_2209_13638.ChaseCombining

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2209.13638v1`

This module formalizes compiling counterexamples on the paper's actual channel carriers verifying
three statement discrepancies observed in the compiled TeX of `arXiv:2209.13638v1`
(`thz-harq_202107042109.tex`):

1. **Spurious `\hat{h}_f^{\alpha - \phi}` denominator factor in `\eqref{eqn:Parr}` (L197)**:
   `eqnParr_spurious_hhat_counterexample` proves that at genuine channel parameters `α = 2`,
   `μ = 1`, `ϕ = 1`, `S_0 = 1`, `h_hat = 2`, `ρ = 1`, `h_l = 1`, `t = 1`, `c = 1 / 2`, the
   exact single-round Laplace transform `singleRoundSnrLaplace` is strictly positive, so dividing
   the prefactor `ϕ / (2 * Γ(μ))` by `h_hat ^ (α - ϕ) = 2` makes the right-hand side of
   `\eqref{eqn:Parr}` differ strictly from the LHS for every `M ≥ 1` (while omitting
   `h_hat ^ (α - ϕ)` gives exact equality by `singleRoundSnrLaplace_eq_mellinBarnes`).
2. **Fox $H$-function order indices in `\eqref{eqn:harq_ccc}` (L227) and `\eqref{eqn:res}` (L333)**:
   `harqCCFoxH_order_mismatch_counterexample` proves that with the literal printed indices
   `m = 1, n = 2, p = 0, q = 1` in `\eqref{eqn:HF}`, the `p = 0` upper product collapses to `1`
   and omits the supplied `((1 - ϕ, 1), (1 - μ, 1 / α))` gamma numerator factors as well as
   `Γ(1 + ϕ - s)` in the denominator; at `α = 2, μ = 1, ϕ = 1, S_0 = 1, h_hat = 1, ρ = 1,`
   `h_l = 1, t = 1, c = 1 / 2`, the exact `H_{2,2}^{1,2}` value `harqCCFoxH` equals `π / 2`
   whereas the literal `H_{0,1}^{1,2}` value equals `2 * exp (-1)`.
3. **Equal-exponent boundary `α * μ - ϕ = 0` omitted in `\eqref{eqn:asy I}` and
   `\eqref{eqn:cc_int}`**: `alphaMuPointingRealCdf_equal_exponent_boundary_witness` shows that
   at valid physical channel parameters `α = 2, μ = 1, ϕ = 2, S_0 = 1, h_hat = 1`, the argument
   `(α * μ - ϕ) / α = 0` hits the pole of `Real.Gamma` and `(ϕ - α * μ) = 0` vanishes, leaving
   both conditional asymptotic formulas `\eqref{eqn:asy I}` and `\eqref{eqn:cc_int}` unaddressed
   at `α * μ = ϕ`.

## Main declarations

* `Papers.«arxiv-2209.13638».eqnParr_spurious_hhat_counterexample`
* `Papers.«arxiv-2209.13638».harqCCFoxH_order_mismatch_counterexample`
* `Papers.«arxiv-2209.13638».alphaMuPointingRealCdf_equal_exponent_boundary_witness`

## Source correspondence

* `thz-harq_202107042109.tex`:
  - `\eqref{eqn:Parr}` (L197): `eqnParr_spurious_hhat_counterexample`.
  - `\eqref{eqn:HF}` (L217), `\eqref{eqn:harq_ccc}` (L227), `\eqref{eqn:res}` (L333):
    `harqCCFoxH_order_mismatch_counterexample`.
  - `\eqref{eqn:asy I}` (L141–147), `\eqref{eqn:cc_int}` (L425–431):
    `alphaMuPointingRealCdf_equal_exponent_boundary_witness`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2209_13638

private lemma singleRoundSnrLaplace_re_pos {α μ ϕ S_0 h_hat ρ h_l r : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hρ : 0 < ρ) (hr : 0 < r) :
    0 < (singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l (r : ℂ)).re := by
  rw [singleRoundSnrLaplace_eq_integral_measure hμ hϕ hS hh ρ h_l (r : ℂ)]
  have hreal_fun :
      (fun x : ℝ ↦ Complex.exp (-(r : ℂ) * (instantaneousSnr ρ h_l x : ℂ))) =
        fun x : ℝ ↦ ((Real.exp (-r * instantaneousSnr ρ h_l x) : ℝ) : ℂ) := by
    ext x
    rw [show -(r : ℂ) * (instantaneousSnr ρ h_l x : ℂ) =
        (((-r * instantaneousSnr ρ h_l x) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
  rw [hreal_fun]
  have hf_int : Integrable (fun x : ℝ ↦ Real.exp (-r * instantaneousSnr ρ h_l x))
      (alphaMuPointingMeasure α μ ϕ S_0 h_hat) := by
    have : IsProbabilityMeasure (alphaMuPointingMeasure α μ ϕ S_0 h_hat) :=
      isProbabilityMeasure_alphaMuPointingMeasure hα hμ hϕ hS hh
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
    · have hcont : Continuous (fun x : ℝ ↦ Real.exp (-r * instantaneousSnr ρ h_l x)) := by
        simp_rw [instantaneousSnr_def]; fun_prop
      exact hcont.aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hr.le)
          (instantaneousSnr_nonneg hρ.le h_l x))
  have hc_int :
      Integrable (fun x : ℝ ↦ ((Real.exp (-r * instantaneousSnr ρ h_l x) : ℝ) : ℂ))
        (alphaMuPointingMeasure α μ ϕ S_0 h_hat) :=
    hf_int.ofReal
  have hcomm := Complex.reCLM.integral_comp_comm hc_int
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hcomm
  rw [← hcomm, integral_alphaMuPointingMeasure hμ hϕ hS hh]
  have h_ioi :
      IntegrableOn (fun x : ℝ ↦
          alphaMuPointingPdf α μ ϕ S_0 h_hat x * Real.exp (-r * instantaneousSnr ρ h_l x))
        (Ioi 0) := by
    refine (integrable_alphaMuPointingPdf hα hμ hϕ hS hh).integrableOn.mono' ?_ ?_
    · refine ((measurable_alphaMuPointingPdf hμ hS hh).mul ?_).aestronglyMeasurable
      have hcont : Continuous (fun x : ℝ ↦ Real.exp (-r * instantaneousSnr ρ h_l x)) := by
        simp_rw [instantaneousSnr_def]; fun_prop
      exact hcont.measurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_of_nonneg
        (mul_nonneg (alphaMuPointingPdf_nonneg hμ hϕ hS hh x) (Real.exp_nonneg _))]
      exact mul_le_of_le_one_right (alphaMuPointingPdf_nonneg hμ hϕ hS hh x)
        (Real.exp_le_one_iff.2
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hr.le)
            (instantaneousSnr_nonneg hρ.le h_l x)))
  simp_rw [smul_eq_mul]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ h_ioi).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    exact mul_nonneg (alphaMuPointingPdf_nonneg hμ hϕ hS hh x) (Real.exp_nonneg _)
  · have hsup :
        Function.support (fun x : ℝ ↦
          alphaMuPointingPdf α μ ϕ S_0 h_hat x * Real.exp (-r * instantaneousSnr ρ h_l x)) ∩
            Ioi 0 =
          Ioi 0 := by
      ext x
      simp only [Function.mem_support, mem_inter_iff, mem_Ioi]
      refine ⟨fun h ↦ h.2, fun hx ↦ ⟨?_, hx⟩⟩
      exact mul_ne_zero (alphaMuPointingPdf_pos hμ hϕ hS hh hx).ne' (Real.exp_pos _).ne'
    rw [hsup, Real.volume_Ioi]
    simp

/-- **Counterexample to the spurious `\hat{h}_f^{\alpha - \phi}` factor in `\eqref{eqn:Parr}`
(L197)**: at genuine positive channel parameters `α = 2, μ = 1, ϕ = 1, S_0 = 1, h_hat = 2,`
`ρ = 1, h_l = 1, t = 1, c = 1 / 2`, the true Parseval representation from
`singleRoundSnrLaplace_eq_mellinBarnes` has strictly positive real part, whereas multiplying by
`1 / h_hat ^ (α - ϕ) = 1 / 2` yields a strictly unequal value for every `M ≥ 1`. -/
theorem eqnParr_spurious_hhat_counterexample {M : ℕ} (hM : 1 ≤ M) :
    let α : ℝ := 2
    let μ : ℝ := 1
    let ϕ : ℝ := 1
    let S_0 : ℝ := 1
    let h_hat : ℝ := 2
    let ρ : ℝ := 1
    let h_l : ℝ := 1
    let c : ℝ := 1 / 2
    let t : ℂ := 1
    let I_mb : ℂ :=
      verticalLineIntegral c (fun s : ℂ ↦
        (Complex.Gamma (s / 2) * Complex.Gamma ((ϕ : ℂ) - s) *
          Complex.Gamma ((μ : ℂ) - s / (α : ℂ)) /
          Complex.Gamma (1 + (ϕ : ℂ) - s)) *
        ((((ρ * h_l ^ 2 : ℝ) : ℂ) * t) ^ (1 / 2 : ℂ) *
          (((μ / (h_hat ^ α * S_0 ^ α) : ℝ) : ℂ) ^ (-(1 / (α : ℂ))))) ^ (-s))
    ((singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t) ^ M ≠
      (((ϕ / (2 * h_hat ^ (α - ϕ) * Real.Gamma μ) : ℝ) : ℂ) * I_mb) ^ M) ∧
    (singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t =
      ((ϕ / (2 * Real.Gamma μ) : ℝ) : ℂ) * I_mb) := by
  intro α μ ϕ S_0 h_hat ρ h_l c t I_mb
  have hα : 0 < α := by norm_num [α]
  have hμ : 0 < μ := by norm_num [μ]
  have hϕ : 0 < ϕ := by norm_num [ϕ]
  have hS : 0 < S_0 := by norm_num [S_0]
  have hh : 0 < h_hat := by norm_num [h_hat]
  have hρ : 0 < ρ := by norm_num [ρ]
  have hhl : h_l ≠ 0 := by norm_num [h_l]
  have ht : 0 < t.re := by simp [t]
  have hc0 : 0 < c := by norm_num [c]
  have hc1 : c < min ϕ (α * μ) := by norm_num [c, ϕ, α, μ]
  have h_exact := singleRoundSnrLaplace_eq_mellinBarnes hα hμ hϕ hS hh hρ hhl ht hc0 hc1
  change singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t =
    ((ϕ / (2 * Real.Gamma μ) : ℝ) : ℂ) * I_mb at h_exact
  refine ⟨?_, h_exact⟩
  have h_pos_re : 0 < (singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t).re := by
    simpa [t] using singleRoundSnrLaplace_re_pos (h_l := h_l) hα hμ hϕ hS hh hρ zero_lt_one
  have h_ne0 : singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at h_pos_re
    exact lt_irrefl _ h_pos_re
  have h_scale :
      ((ϕ / (2 * h_hat ^ (α - ϕ) * Real.Gamma μ) : ℝ) : ℂ) * I_mb =
        (1 / 2 : ℂ) * singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t := by
    rw [h_exact]
    have hpow : h_hat ^ (α - ϕ) = 2 := by
      dsimp [h_hat, α, ϕ]; norm_num
    rw [hpow, ← mul_assoc]
    have hG_ne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
    have hϕ_ne : ϕ ≠ 0 := hϕ.ne'
    have h_real_eq : ϕ / (2 * 2 * Real.Gamma μ) = (1 / 2 : ℝ) * (ϕ / (2 * Real.Gamma μ)) := by
      field_simp [hG_ne, hϕ_ne]
    rw [h_real_eq, Complex.ofReal_mul]
    push_cast
    ring
  rw [h_scale, mul_pow]
  intro heq
  have h_half_pow : (1 / 2 : ℂ) ^ M = 1 := by
    have h1 : (1 : ℂ) * (singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t) ^ M =
        (1 / 2 : ℂ) ^ M * (singleRoundSnrLaplace α μ ϕ S_0 h_hat ρ h_l t) ^ M := by
      simpa [one_mul] using heq
    exact (mul_right_cancel₀ (pow_ne_zero M h_ne0) h1).symm
  have h_norm := congrArg (fun z : ℂ ↦ ‖z‖) h_half_pow
  simp only [norm_pow, norm_div, norm_one, norm_ofNat] at h_norm
  have h_lt : ((1 / 2 : ℝ) ^ M) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (Nat.pos_iff_ne_zero.1 hM)
  linarith

private lemma singleRoundSnrLaplace_two_one_one :
    singleRoundSnrLaplace 2 1 1 1 1 1 1 1 = ((Real.pi / 4 : ℝ) : ℂ) := by
  rw [singleRoundSnrLaplace_def]
  have hpref : ((1 * (1 : ℝ) ^ ((1 : ℝ) / 2) / ((1 : ℝ) ^ (1 : ℝ) * (1 : ℝ) ^ (1 : ℝ) *
      Real.Gamma 1) : ℝ) : ℂ) = 1 := by simp
  rw [hpref, one_mul, setIntegral_congr_fun measurableSet_Ioi
    (g := fun x : ℝ ↦ ((Real.exp (-x ^ 2) * Real.upperIncompleteGamma (1 / 2 : ℝ) (x ^ 2) : ℝ) : ℂ))
    fun x _ ↦ by
      simp only [Complex.ofReal_one, sub_self, Complex.cpow_zero, one_mul, one_pow, mul_one,
        Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]
      norm_num,
    integral_complex_ofReal]
  congr 1
  let G : ℝ → ℝ := fun x ↦ -(1 / 4 : ℝ) * (Real.upperIncompleteGamma (1 / 2) (x ^ 2)) ^ 2
  have hcont : ContinuousWithinAt G (Ici 0) 0 := by
    have h1 : Continuous (fun x : ℝ ↦ Real.upperIncompleteGamma (1 / 2) (x ^ 2)) :=
      (Real.continuous_upperIncompleteGamma (by norm_num)).comp (continuous_pow 2)
    exact (continuous_const.mul (h1.pow 2)).continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt G (Real.exp (-x ^ 2) * Real.upperIncompleteGamma (1 / 2) (x ^ 2)) x := by
    intro x hx
    have hx0 : 0 < x := hx
    have hu : HasDerivAt (fun t : ℝ ↦ Real.upperIncompleteGamma (1 / 2) (t ^ 2))
        (-((x ^ 2) ^ ((1 / 2 : ℝ) - 1) * Real.exp (-x ^ 2)) * (2 * x)) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x : HasDerivAt (fun t : ℝ ↦ t ^ 2) (↑2 * x ^ (2 - 1)) x)
      exact HasDerivAt.comp x
        (Real.hasDerivAt_upperIncompleteGamma (1 / 2) (sq_pos_of_pos hx0)) hsq
    have hpow_eq : (x ^ 2) ^ ((1 / 2 : ℝ) - 1) * (2 * x) = 2 := by
      rw [show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hx0.le,
        show (2 : ℝ) * ((1 / 2 : ℝ) - 1) = -1 by norm_num, Real.rpow_neg_one]
      field_simp [hx0.ne']
    have hu2 : HasDerivAt (fun t : ℝ ↦ Real.upperIncompleteGamma (1 / 2) (t ^ 2))
        (-2 * Real.exp (-x ^ 2)) x := by
      refine hu.congr_deriv ?_
      calc -((x ^ 2) ^ ((1 / 2 : ℝ) - 1) * Real.exp (-x ^ 2)) * (2 * x)
          = -(((x ^ 2) ^ ((1 / 2 : ℝ) - 1) * (2 * x)) * Real.exp (-x ^ 2)) := by ring
        _ = -2 * Real.exp (-x ^ 2) := by rw [hpow_eq]; ring
    refine ((hu2.pow 2).const_mul (-(1 / 4 : ℝ))).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ),
      0 ≤ Real.exp (-x ^ 2) * Real.upperIncompleteGamma (1 / 2) (x ^ 2) :=
    fun x _ ↦ mul_nonneg (Real.exp_nonneg _) (Real.upperIncompleteGamma_nonneg _ _)
  have hlim : Tendsto G atTop (𝓝 0) := by
    have h_ug_lim :
        Tendsto (fun x : ℝ ↦ Real.upperIncompleteGamma (1 / 2) (x ^ 2)) atTop (𝓝 0) := by
      have h_le : ∀ᶠ x : ℝ in atTop,
          0 ≤ Real.upperIncompleteGamma (1 / 2) (x ^ 2) ∧
            Real.upperIncompleteGamma (1 / 2) (x ^ 2) ≤ Real.exp (-x ^ 2) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hx2 : 1 ≤ x ^ 2 := by nlinarith
        refine ⟨Real.upperIncompleteGamma_nonneg _ _, ?_⟩
        have hexp_eq : Real.exp (-x ^ 2) = ∫ t in Ioi (x ^ 2), Real.exp (-t) := by
          have h1 := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (x ^ 2)
          simpa using h1.symm
        rw [Real.upperIncompleteGamma_eq_integral (by positivity), hexp_eq]
        refine setIntegral_mono_on (Real.integrableOn_rpow_mul_exp_neg_Ioi (by positivity))
          ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (x ^ 2)).congr_fun
            (fun t _ ↦ by simp) measurableSet_Ioi)
          measurableSet_Ioi fun t ht ↦ ?_
        have ht1 : 1 ≤ t := hx2.trans ht.le
        have ht_rpow : t ^ ((1 / 2 : ℝ) - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
        exact mul_le_of_le_one_left (Real.exp_nonneg _) ht_rpow
      have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        exact Filter.tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
        (h_le.mono fun _ h ↦ h.1) (h_le.mono fun _ h ↦ h.2)
    simpa [G] using (h_ug_lim.pow 2).const_mul (-(1 / 4 : ℝ))
  have hres := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg hlim
  rw [hres, zero_sub]
  dsimp [G]
  rw [zero_pow two_ne_zero, Real.upperIncompleteGamma_zero_right (by norm_num),
    Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_pos.le]
  ring

private lemma extendedFoxH_zero_one_eq_two_exp_neg_one :
    extendedFoxH 1 2 0 1 Fin.elim0 ![((0 : ℂ), (1 / 2 : ℂ), (1 : ℂ))] (-(1 / 2 : ℝ)) 1 =
      ((2 * Real.exp (-1) : ℝ) : ℂ) := by
  let lower : Fin 1 → ℂ × ℂ × ℂ := ![((0 : ℂ), (1 / 2 : ℂ), (1 : ℂ))]
  have h_eq : extendedFoxH 1 2 0 1 Fin.elim0 lower (-(1 / 2 : ℝ)) 1 =
      verticalLineIntegral (1 / 2) (fun s : ℂ ↦ Complex.Gamma (s / 2)) := by
    rw [extendedFoxH_def, verticalLineIntegral_def, verticalLineIntegral_def]
    congr 1
    rw [← integral_neg_eq_self _ volume]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp [lower]
    simp only [Fin.prod_univ_zero, Fin.prod_univ_one, Fin.val_zero, Nat.zero_lt_one, ↓reduceIte,
      Matrix.cons_val_zero, Complex.cpow_one, not_le_of_gt Nat.zero_lt_one, mul_one, one_mul,
      div_one, Complex.one_cpow, zero_sub]
    congr 2
    push_cast
    ring
  rw [h_eq]
  let f : ℝ → ℂ := fun x ↦ Complex.exp (-(x : ℂ) ^ (2 : ℂ))
  have hm_eq : ∀ s : ℂ, 0 < s.re → mellin f s = (1 / 2 : ℂ) * Complex.Gamma (s / 2) := by
    intro s hs
    have h := mellin_exp_neg_quad_eq (ρ := 1) (h_l := 1) (t := 1) hs zero_lt_one one_ne_zero
      (by simp)
    simpa [mellin, smul_eq_mul, f] using h
  have h_scale : verticalLineIntegral (1 / 2) (fun s : ℂ ↦ Complex.Gamma (s / 2)) =
      2 * verticalLineIntegral (1 / 2) (mellin f) := by
    rw [verticalLineIntegral_def, verticalLineIntegral_def, mul_left_comm]
    congr 1
    rw [← integral_const_mul (2 : ℂ)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hre : 0 < (((1 / 2 : ℝ) : ℂ) + y * Complex.I).re := by simp
    dsimp only
    rw [hm_eq _ hre]
    ring
  have h_inv_eq : verticalLineIntegral (1 / 2) (mellin f) =
      mellinInv (1 / 2 : ℝ) (mellin f) 1 := by
    rw [mellinInv_eq_verticalLineIntegral]
    simp
  rw [h_scale, h_inv_eq]
  have hf_mellin : MellinConvergent f (((1 / 2 : ℝ) : ℂ)) := by
    refine mellinConvergent_of_isBigO_rpow (E := ℂ) (a := 1) (b := 0) ?_ ?_ (by norm_num) ?_
      (by norm_num)
    · have hfc : Continuous f := by
        have h2 : ∀ x : ℝ, f x = Complex.exp (-((x ^ 2 : ℝ) : ℂ)) := fun x ↦ by
          dsimp [f]; rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
            ← Complex.ofReal_pow]
        rw [funext h2]; fun_prop
      exact hfc.continuousOn.locallyIntegrableOn measurableSet_Ioi
    · refine Asymptotics.isBigO_iff.2 ⟨1, eventually_atTop.2 ⟨1, fun x hx ↦ ?_⟩⟩
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      have hre : (-(x : ℂ) ^ (2 : ℂ)).re = -x ^ 2 := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
          ← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.ofReal_re]
      dsimp [f]
      rw [Complex.norm_exp, hre,
        abs_of_nonneg (Real.rpow_nonneg hx0.le (-1 : ℝ)), Real.rpow_neg_one, one_mul]
      have hexp : Real.exp (-x ^ 2) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by nlinarith)
      exact hexp.trans
        (by rw [Real.exp_neg]; exact inv_anti₀ hx0 (by linarith [Real.add_one_le_exp x]))
    · refine Asymptotics.isBigO_iff.2
        ⟨1, eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun x hx ↦ ?_⟩
      have hre : (-(x : ℂ) ^ (2 : ℂ)).re = -x ^ 2 := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
          ← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.ofReal_re]
      dsimp [f]
      rw [Complex.norm_exp, hre, neg_zero, Real.rpow_zero, abs_one, one_mul]
      exact Real.exp_le_one_iff.2 (by nlinarith)
  have hf_vert : Complex.VerticalIntegrable (mellin f) (1 / 2) := by
    have hv : Complex.VerticalIntegrable Complex.Gamma ((1 / 2 : ℝ) * (1 / 2 : ℝ)) :=
      Complex.verticalIntegrable_Gamma (σ := (1 / 2 : ℝ) * (1 / 2 : ℝ))
        (fun n hn ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hv_scale :
        Complex.VerticalIntegrable (fun z : ℂ ↦ Complex.Gamma ((1 / 2 : ℝ) * z)) (1 / 2) :=
      (verticalIntegrable_scale (N := 1 / 2) (by norm_num) Complex.Gamma).2 hv
    change Integrable (fun y : ℝ ↦ mellin f (((1 / 2 : ℝ) : ℂ) + y * Complex.I))
    refine (hv_scale.const_mul (1 / 2 : ℂ)).congr (Eventually.of_forall fun y ↦ ?_)
    have hre : 0 < (((1 / 2 : ℝ) : ℂ) + y * Complex.I).re := by simp
    dsimp only
    rw [hm_eq _ hre]
    congr 2
    push_cast
    ring
  rw [mellinInv_mellin_eq (1 / 2 : ℝ) f zero_lt_one hf_mellin hf_vert]
  · dsimp [f]
    rw [show -((1 : ℂ) ^ (2 : ℂ)) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
  · have h2 : ∀ x : ℝ, f x = Complex.exp (-((x ^ 2 : ℝ) : ℂ)) := fun x ↦ by
      dsimp [f]; rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
        ← Complex.ofReal_pow]
    rw [funext h2]
    exact (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-((x ^ 2 : ℝ) : ℂ))).continuousAt

/-- **Counterexample to the Fox $H$-function order indices in `\eqref{eqn:harq_ccc}` (L227) and
`\eqref{eqn:res}` (L333)**: evaluating the literal `H_{0,1}^{1,2}` contour (under `\eqref{eqn:HF}`,
`p = 0, q = 1` drops both upper parameters `((1 - ϕ, 1), (1 - μ, 1/α))` and the lower denominator
parameter `(-ϕ, 1)`) at `α = 2, μ = 1, ϕ = 1, c = 1 / 2, z = 1` yields `2 * exp (-1)`, whereas
the actual `H_{2,2}^{1,2}` function `harqCCFoxH 2 1 1 (1 / 2) 1` equals `π / 2`. -/
theorem harqCCFoxH_order_mismatch_counterexample :
    harqCCFoxH 2 1 1 (1 / 2) 1 = ((Real.pi / 2 : ℝ) : ℂ) ∧
    extendedFoxH 1 2 0 1 Fin.elim0 ![((0 : ℂ), (1 / 2 : ℂ), (1 : ℂ))] (-(1 / 2 : ℝ)) 1 =
      ((2 * Real.exp (-1) : ℝ) : ℂ) ∧
    harqCCFoxH 2 1 1 (1 / 2) 1 ≠
      extendedFoxH 1 2 0 1 Fin.elim0 ![((0 : ℂ), (1 / 2 : ℂ), (1 : ℂ))] (-(1 / 2 : ℝ)) 1 := by
  have h1 : harqCCFoxH 2 1 1 (1 / 2) 1 = ((Real.pi / 2 : ℝ) : ℂ) := by
    have hlap := singleRoundSnrLaplace_eq_harqCCFoxH (α := 2) (μ := 1) (ϕ := 1) (S_0 := 1)
      (h_hat := 1) (ρ := 1) (h_l := 1) (c := 1 / 2) (t := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by simp) (by norm_num) (by norm_num)
    have harg : ((((1 : ℝ) * (1 : ℝ) ^ 2 : ℝ) : ℂ) * (1 : ℂ)) ^ (1 / 2 : ℂ) *
        (((1 / ((1 : ℝ) ^ (2 : ℝ) * (1 : ℝ) ^ (2 : ℝ)) : ℝ) : ℂ)) ^ (-(1 / ((2 : ℝ) : ℂ))) = 1 := by
      norm_num
    rw [harg, singleRoundSnrLaplace_two_one_one, Real.Gamma_one, mul_one] at hlap
    have h_eq : ((Real.pi / 4 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) * harqCCFoxH 2 1 1 (1 / 2) 1 := by
      simpa using hlap
    have h2 : (2 : ℂ) * ((Real.pi / 4 : ℝ) : ℂ) = harqCCFoxH 2 1 1 (1 / 2) 1 := by
      calc (2 : ℂ) * ((Real.pi / 4 : ℝ) : ℂ)
          = (2 : ℂ) * (((1 / 2 : ℝ) : ℂ) * harqCCFoxH 2 1 1 (1 / 2) 1) := by rw [h_eq]
        _ = harqCCFoxH 2 1 1 (1 / 2) 1 := by push_cast; ring
    rw [← h2]
    push_cast
    ring
  have h2 := extendedFoxH_zero_one_eq_two_exp_neg_one
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro heq
  have hreal : Real.pi / 2 = 2 * Real.exp (-1) := Complex.ofReal_inj.1 heq
  have h_prod : Real.pi * Real.exp 1 = 4 := by
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [Real.exp_neg] at hreal
    field_simp [hpos.ne'] at hreal ⊢
    linarith
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have he : 2.71 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  nlinarith

/-- **Equal-exponent boundary witness (`α * μ - ϕ = 0`)**: at valid positive channel parameters
`α = 2, μ = 1, ϕ = 2, S_0 = 1, h_hat = 1`, the envelope density integrates to `1` on `(0, ∞)`
(`integral_Ioi_alphaMuPointingPdf_eq_one`), yet both `(α * μ - ϕ) / α = 0` (the pole of
`Real.Gamma`) and `ϕ - α * μ = 0` vanish, leaving the `α * μ = ϕ` case uncovered by the strict
`>` and `<` branches of `\eqref{eqn:asy I}` and `\eqref{eqn:cc_int}`. -/
theorem alphaMuPointingRealCdf_equal_exponent_boundary_witness :
    let α : ℝ := 2
    let μ : ℝ := 1
    let ϕ : ℝ := 2
    let S_0 : ℝ := 1
    let h_hat : ℝ := 1
    (∫ t in Ioi (0 : ℝ), alphaMuPointingPdf α μ ϕ S_0 h_hat t = 1) ∧
    (α * μ - ϕ = 0) ∧
    (Real.Gamma ((α * μ - ϕ) / α) = 0) ∧
    (ϕ - α * μ = 0) := by
  refine ⟨integral_Ioi_alphaMuPointingPdf_eq_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_, ?_, ?_⟩ <;>
  simp [Real.Gamma_zero]

end Papers.arxiv_2209_13638
