module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ross Hyman, Nicolaus Tideman, "A New
   Perspective on Impartial and Unbiased Apportionment", arXiv:2201.11787 (v1),
   https://arxiv.org/abs/2201.11787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11787.SlideRule
public import Papers.arxiv_2201_11787.Unbiased
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lognormal Unbiased Apportionment

Formalizes Section 11 (, Eqs. 20–21) of Ross Hyman and Nicolaus Tideman,
*A New Perspective on Impartial and Unbiased Apportionment* (`arXiv:2201.11787v1`).

## Main declarations
* `Papers.arxiv_2201_11787.sqNNReal`: Nonnegative variance $\sigma^2 \in \mathbb{R}_{\ge 0}$.
* `Papers.arxiv_2201_11787.logNormalCDF`: Lognormal cumulative distribution function
  $I_{LN}(q, \log q_g, \sigma)$.
* `Papers.arxiv_2201_11787.logNormalCDF_scale`: Scale invariance
  $I_{LN}(qD, \log(q_g D), \sigma) = I_{LN}(q, \log q_g, \sigma)$.
* `Papers.arxiv_2201_11787.logNormalCDF_integral_eq`: Closed-form integral of the lognormal
  CDF over $[f, f+1]$ (Eq. 21).
* `Papers.arxiv_2201_11787.logNormalRoundingMark`,
  `Papers.arxiv_2201_11787.logNormalRoundingMark_quota_eq`: Unbiased lognormal rounding marks
  and their quota-scale equation (Eqs. 20–21).
* `Papers.arxiv_2201_11787.logNormalMethod_immune_to_paradoxes`: Immunity of the a priori
  unbiased lognormal apportionment method to both the New States and Alabama paradoxes.
* `Papers.arxiv_2201_11787.logNormalRoundingMark_not_divisor`: Non-homogeneity of the
  lognormal rounding mark $r_{LN}(f, D)$ (dependence on $D$, hence not a divisor method).

## Source correspondence
* `main.tex`, Section 11,
  Eqs. (20)–(21), lines 286–357.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2201_11787

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability intervalIntegral
open scoped Topology NNReal

/-- Nonnegative variance $\sigma^2 \in \mathbb{R}_{\ge 0}$ associated with $\sigma \in \mathbb{R}$.
-/
noncomputable def sqNNReal (σ : ℝ) : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩

private lemma sqNNReal_ne_zero {σ : ℝ} (hσ : σ ≠ 0) : sqNNReal σ ≠ 0 := by
  intro h
  exact pow_ne_zero 2 hσ (congrArg NNReal.toReal h)

/-- Cumulative distribution function $I_{LN}(q, \log q_g, \sigma)$ of a lognormal distribution
with log-mean `logQg` and log-standard-deviation `σ` (Section 11, line 319). -/
noncomputable def logNormalCDF (logQg σ q : ℝ) : ℝ :=
  ProbabilityTheory.cdf
    (TauCeti.Probability.logNormalMeasure logQg (sqNNReal σ)) q

lemma logNormalCDF_def (logQg σ q : ℝ) :
    logNormalCDF logQg σ q =
      ProbabilityTheory.cdf
        (TauCeti.Probability.logNormalMeasure logQg (sqNNReal σ)) q := by rfl

/-- The lognormal CDF vanishes on $(-\infty, 0]$. -/
@[simp]
lemma logNormalCDF_of_nonpos (logQg σ : ℝ) {q : ℝ} (hq : q ≤ 0) :
    logNormalCDF logQg σ q = 0 := by
  rw [logNormalCDF_def, cdf_eq_real, measureReal_def,
    measure_mono_null (Set.Iic_subset_Iic.mpr hq) (logNormalMeasure_Iic_zero logQg _),
    ENNReal.toReal_zero]

/-- Standard Gaussian CDF formula $I_{LN}(q, \log q_g, \sigma) = \Phi((\log q - \log q_g)/\sigma)$
for $\sigma > 0$ and $q > 0$. -/
lemma logNormalCDF_eq_gaussianCDF (logQg : ℝ) {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q) :
    logNormalCDF logQg σ q =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((Real.log q - logQg) / σ) := by
  rw [logNormalCDF_def, cdf_logNormalMeasure_eq logQg (sqNNReal_ne_zero hσ.ne') q,
    ite_eq_right (not_le.mpr hq), cdf_gaussianReal_zero_one]
  have hval : (sqNNReal σ : ℝ) = σ ^ 2 := rfl
  have hsqrt : √(2 * (sqNNReal σ : ℝ)) = σ * √2 := by
    rw [hval, mul_comm 2, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  rw [hsqrt, div_div]

/-- Scaling identity $I_{LN}(q D, \log(q_g D), \sigma) = I_{LN}(q, \log q_g, \sigma)$ for
$q_g, D, q > 0$ (Section 11, line 319). -/
theorem logNormalCDF_scale {qg D q : ℝ} (hqg : 0 < qg) (hD : 0 < D) (hq : 0 < q) (σ : ℝ) :
    logNormalCDF (Real.log (qg * D)) σ (q * D) = logNormalCDF (Real.log qg) σ q := by
  rcases lt_trichotomy σ 0 with hσ_neg | rfl | hσ_pos
  · have hneg : 0 < -σ := neg_pos.mpr hσ_neg
    have hsq : sqNNReal σ = sqNNReal (-σ) := by ext; change σ ^ 2 = (-σ) ^ 2; ring
    have h1 : logNormalCDF (Real.log (qg * D)) σ (q * D) =
        logNormalCDF (Real.log (qg * D)) (-σ) (q * D) := by
      simp only [logNormalCDF_def, hsq]
    have h2 : logNormalCDF (Real.log qg) σ q = logNormalCDF (Real.log qg) (-σ) q := by
      simp only [logNormalCDF_def, hsq]
    rw [h1, h2, logNormalCDF_eq_gaussianCDF _ hneg (mul_pos hq hD),
      logNormalCDF_eq_gaussianCDF _ hneg hq,
      Real.log_mul hq.ne' hD.ne', Real.log_mul hqg.ne' hD.ne']
    ring_nf
  · rw [logNormalCDF_def, logNormalCDF_def]
    have hv0 : sqNNReal 0 = 0 := by ext; change (0 : ℝ) ^ 2 = 0; norm_num
    rw [hv0, cdf_logNormalMeasure_zero_var, cdf_logNormalMeasure_zero_var,
      Real.exp_log (mul_pos hqg hD), Real.exp_log hqg]
    by_cases hle : qg ≤ q
    · have hle' : qg * D ≤ q * D := mul_le_mul_of_nonneg_right hle hD.le
      simp [hle, hle']
    · have hlt' : ¬ (qg * D ≤ q * D) := fun h ↦ hle (le_of_mul_le_mul_right h hD)
      simp [hle, hlt']
  · rw [logNormalCDF_eq_gaussianCDF _ hσ_pos (mul_pos hq hD),
      logNormalCDF_eq_gaussianCDF _ hσ_pos hq,
      Real.log_mul hq.ne' hD.ne', Real.log_mul hqg.ne' hD.ne']
    ring_nf

/-- For $\sigma > 0$, `logNormalCDF logQg σ` is continuous on $[0, \infty)$. -/
theorem continuousOn_logNormalCDF (logQg : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ContinuousOn (logNormalCDF logQg σ) (Set.Ici 0) := by
  have hgauss_cont : Continuous (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  intro q hq
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hq) with rfl | hq_pos
  · rw [ContinuousWithinAt, logNormalCDF_of_nonpos logQg σ le_rfl]
    have hlog_bot : Tendsto Real.log (𝓝[>] 0) atBot := by
      have h := tendsto_neg_atTop_atBot.comp (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)
      refine h.congr fun x ↦ ?_
      simp [Function.comp_def, Real.log_inv]
    have hlim_neg : Tendsto (fun x : ℝ ↦ (Real.log x - logQg) / σ) (𝓝[>] 0) atBot :=
      ((tendsto_atBot_add_const_right atBot (-logQg) tendsto_id).comp hlog_bot).atBot_div_const hσ
    have hlim_cdf : Tendsto (fun x : ℝ ↦
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((Real.log x - logQg) / σ))
        (𝓝[>] 0) (𝓝 0) :=
      (tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1)).comp hlim_neg
    have hlim_Ioi : Tendsto (logNormalCDF logQg σ) (𝓝[>] 0) (𝓝 0) := by
      refine hlim_cdf.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact (logNormalCDF_eq_gaussianCDF logQg hσ hx).symm
    have hset : Set.Ici (0 : ℝ) = ({0} : Set ℝ) ∪ Set.Ioi 0 := by
      ext x; simp [le_iff_eq_or_lt, eq_comm]
    rw [hset, nhdsWithin_union, nhdsWithin_singleton]
    refine Tendsto.sup ?_ hlim_Ioi
    rw [tendsto_pure_left]
    intro s hs
    simpa [logNormalCDF_of_nonpos logQg σ le_rfl] using mem_of_mem_nhds hs
  · have hcont_at : ContinuousAt (fun x : ℝ ↦
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((Real.log x - logQg) / σ)) q :=
      hgauss_cont.continuousAt.comp
        (((Real.continuousAt_log hq_pos.ne').sub continuousAt_const).div_const σ)
    have hcont_at' : ContinuousAt (logNormalCDF logQg σ) q := by
      refine hcont_at.congr ?_
      filter_upwards [Ioi_mem_nhds hq_pos] with x hx
      exact (logNormalCDF_eq_gaussianCDF logQg hσ hx).symm
    exact hcont_at'.continuousWithinAt

/-- For $\sigma > 0$, `logNormalCDF logQg σ` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_logNormalCDF (logQg : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (logNormalCDF logQg σ) (Set.Ici 0) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hq₁) with rfl | hq₁_pos
  · rw [logNormalCDF_of_nonpos logQg σ le_rfl, logNormalCDF_eq_gaussianCDF logQg hσ hlt]
    exact cdf_gaussianReal_pos 0 one_ne_zero _
  · have hq₂_pos : 0 < q₂ := lt_trans hq₁_pos hlt
    rw [logNormalCDF_eq_gaussianCDF logQg hσ hq₁_pos, logNormalCDF_eq_gaussianCDF logQg hσ hq₂_pos]
    exact strictMono_cdf_gaussianReal 0 one_ne_zero
      (div_lt_div_of_pos_right (sub_lt_sub_right (Real.log_lt_log hq₁_pos hlt) logQg) hσ)

/-- On $(0, \infty)$, `logNormalCDF logQg σ` has derivative
`logNormalPDFReal logQg (sqNNReal σ) q`. -/
theorem hasDerivAt_logNormalCDF (logQg : ℝ) {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q) :
    HasDerivAt (logNormalCDF logQg σ)
      (logNormalPDFReal logQg (sqNNReal σ) q) q := by
  have hv_ne : sqNNReal σ ≠ 0 := sqNNReal_ne_zero hσ.ne'
  have hd_gauss := (hasDerivAt_cdf_gaussianReal logQg hv_ne (Real.log q)).comp q
    (Real.hasDerivAt_log hq.ne')
  have hd_val : gaussianPDFReal logQg (sqNNReal σ) (Real.log q) * q⁻¹ =
      logNormalPDFReal logQg (sqNNReal σ) q := by
    rw [logNormalPDFReal_eq_gaussianPDFReal hq, mul_comm]
  refine (hd_gauss.congr_deriv hd_val).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hq] with x hx
  have hx_pos : 0 < x := hx
  dsimp only [Function.comp_def]
  rw [logNormalCDF_eq_gaussianCDF logQg hσ hx_pos,
    cdf_gaussianReal_eq_cdf_zero_one logQg hv_ne (Real.log x)]
  have hsqrt : √(sqNNReal σ : ℝ) = σ := Real.sqrt_sq hσ.le
  rw [hsqrt]

private lemma mul_logNormalPDFReal_eq {qg σ q : ℝ} (hqg : 0 < qg) (hσ : 0 < σ) (hq : 0 < q) :
    q * logNormalPDFReal (Real.log qg) (sqNNReal σ) q =
      Real.exp (σ ^ 2 / 2) * qg *
        logNormalPDFReal (σ ^ 2 + Real.log qg) (sqNNReal σ) q := by
  rw [logNormalPDFReal_of_pos hq, logNormalPDFReal_of_pos hq]
  have hqg_exp : qg = Real.exp (Real.log qg) := (Real.exp_log hqg).symm
  have hq_inv : q⁻¹ = Real.exp (-Real.log q) := by rw [Real.exp_neg, Real.exp_log hq]
  conv_lhs =>
    rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
  conv_rhs =>
    enter [1, 2]
    rw [hqg_exp]
  conv_rhs =>
    rw [← Real.exp_add, mul_inv, hq_inv, mul_left_comm, mul_assoc, mul_left_comm,
      ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Real.exp_eq_exp]
  change -(Real.log q - Real.log qg) ^ 2 / (2 * σ ^ 2) =
    -Real.log q + (σ ^ 2 / 2 + Real.log qg +
      -(Real.log q - (σ ^ 2 + Real.log qg)) ^ 2 / (2 * σ ^ 2))
  field_simp [hσ.ne']
  ring

private lemma continuousOn_logNormalPDFReal_Icc {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ}
    (ha : 0 < a) :
    ContinuousOn (logNormalPDFReal m v) (Set.Icc a b) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  intro q hq
  have hq_pos : 0 < q := lt_of_lt_of_le ha (Set.mem_Icc.mp hq).1
  have heq : ∀ᶠ x in 𝓝 q, logNormalPDFReal m v x =
      (x * √(2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-(Real.log x - m) ^ 2 / (2 * (v : ℝ))) := by
    filter_upwards [Ioi_mem_nhds hq_pos] with x hx
    exact logNormalPDFReal_of_pos hx m v
  refine (ContinuousAt.congr ?_ (EventuallyEq.symm heq)).continuousWithinAt
  have h1 : ContinuousAt (fun x : ℝ ↦ (x * √(2 * Real.pi * (v : ℝ)))⁻¹) q :=
    (continuousAt_id.mul continuousAt_const).inv₀
      (mul_ne_zero hq_pos.ne' (Real.sqrt_pos.mpr (by positivity)).ne')
  have h2 : ContinuousAt (fun x : ℝ ↦ Real.exp (-(Real.log x - m) ^ 2 / (2 * (v : ℝ)))) q :=
    Real.continuous_exp.continuousAt.comp
      ((((Real.continuousAt_log hq_pos.ne').sub continuousAt_const).pow 2).neg.div_const _)
  exact h1.mul h2

private lemma logNormalCDF_integral_Icc_of_pos {a b qg σ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hqg : 0 < qg) (hσ : 0 < σ) :
    ∫ q in a..b, logNormalCDF (Real.log qg) σ q =
      logNormalCDF (Real.log qg) σ b * b
      - logNormalCDF (Real.log qg) σ a * a
      - logNormalCDF (σ ^ 2 + Real.log qg) σ b * (Real.exp (σ ^ 2 / 2) * qg)
      + logNormalCDF (σ ^ 2 + Real.log qg) σ a * (Real.exp (σ ^ 2 / 2) * qg) := by
  let v : ℝ≥0 := sqNNReal σ
  have hv_ne : v ≠ 0 := sqNNReal_ne_zero hσ.ne'
  have hsub : Set.uIcc a b ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le hab]; exact fun _ hx ↦ lt_of_lt_of_le ha hx.1
  have hint_pdf1 : IntervalIntegrable (logNormalPDFReal (Real.log qg) v) volume a b :=
    (continuousOn_logNormalPDFReal_Icc hv_ne ha).intervalIntegrable_of_Icc hab
  have hint_pdf2 : IntervalIntegrable (logNormalPDFReal (σ ^ 2 + Real.log qg) v) volume a b :=
    (continuousOn_logNormalPDFReal_Icc hv_ne ha).intervalIntegrable_of_Icc hab
  have hibp :
      ∫ q in a..b, logNormalCDF (Real.log qg) σ q * 1 =
        logNormalCDF (Real.log qg) σ b * b - logNormalCDF (Real.log qg) σ a * a -
          ∫ q in a..b, logNormalPDFReal (Real.log qg) v q * q :=
    integral_mul_deriv_eq_deriv_mul
      (u := logNormalCDF (Real.log qg) σ) (u' := logNormalPDFReal (Real.log qg) v)
      (v := fun x : ℝ ↦ x) (v' := fun _ : ℝ ↦ (1 : ℝ))
      (fun q hq ↦ hasDerivAt_logNormalCDF (Real.log qg) hσ (hsub hq))
      (fun q _ ↦ hasDerivAt_id q) hint_pdf1 intervalIntegrable_const
  have hftc2 : ∫ q in a..b, logNormalPDFReal (σ ^ 2 + Real.log qg) v q =
      logNormalCDF (σ ^ 2 + Real.log qg) σ b - logNormalCDF (σ ^ 2 + Real.log qg) σ a :=
    integral_eq_sub_of_hasDerivAt
      (fun q hq ↦ hasDerivAt_logNormalCDF (σ ^ 2 + Real.log qg) hσ (hsub hq)) hint_pdf2
  have hcongr_rhs :
      ∫ q in a..b, logNormalPDFReal (Real.log qg) v q * q =
        (Real.exp (σ ^ 2 / 2) * qg) *
          ∫ q in a..b, logNormalPDFReal (σ ^ 2 + Real.log qg) v q := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [mul_comm, mul_logNormalPDFReal_eq hqg hσ (hsub hq)]
  simp only [mul_one] at hibp
  rw [hibp, hcongr_rhs, hftc2]
  ring

/-- **Closed-form integral of the lognormal CDF (Section 11, Eq. 21, lines 324–327)**:
For every family $f \in \mathbb{N}$ and parameters $q_g > 0$, $\sigma > 0$,
$$\int_f^{f+1} I_{LN}(q, \log q_g, \sigma)\,dq =
  I_{LN}(f+1, \log q_g, \sigma)(f+1) - I_{LN}(f, \log q_g, \sigma)f
  - I_{LN}(f+1, \sigma^2 + \log q_g, \sigma)e^{\sigma^2/2}q_g
  + I_{LN}(f, \sigma^2 + \log q_g, \sigma)e^{\sigma^2/2}q_g.$$ -/
theorem logNormalCDF_integral_eq (f : ℕ) {qg σ : ℝ} (hqg : 0 < qg) (hσ : 0 < σ) :
    ∫ q in (f : ℝ)..((f : ℝ) + 1), logNormalCDF (Real.log qg) σ q =
      logNormalCDF (Real.log qg) σ ((f : ℝ) + 1) * ((f : ℝ) + 1)
      - logNormalCDF (Real.log qg) σ (f : ℝ) * (f : ℝ)
      - logNormalCDF (σ ^ 2 + Real.log qg) σ ((f : ℝ) + 1) * (Real.exp (σ ^ 2 / 2) * qg)
      + logNormalCDF (σ ^ 2 + Real.log qg) σ (f : ℝ) * (Real.exp (σ ^ 2 / 2) * qg) := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · simp only [Nat.cast_zero, zero_add, logNormalCDF_of_nonpos _ _ le_rfl, mul_zero, sub_zero]
    let g := logNormalCDF (Real.log qg) σ
    let g₂ := logNormalCDF (σ ^ 2 + Real.log qg) σ
    let c := Real.exp (σ ^ 2 / 2) * qg
    let R : ℝ → ℝ := fun ε ↦ g 1 * 1 - g ε * ε - g₂ 1 * c + g₂ ε * c
    have hR_lim : Tendsto R (𝓝[>] 0) (𝓝 (g 1 * 1 - g₂ 1 * c + 0 * c)) := by
      have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
        have hc := (continuousOn_logNormalCDF (Real.log qg) hσ 0 (Set.mem_Ici.mpr le_rfl)).tendsto
        rw [logNormalCDF_of_nonpos _ _ le_rfl] at hc
        exact hc.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      have hg₂_lim : Tendsto g₂ (𝓝[>] 0) (𝓝 0) := by
        have hc :=
          (continuousOn_logNormalCDF (σ ^ 2 + Real.log qg) hσ 0 (Set.mem_Ici.mpr le_rfl)).tendsto
        rw [logNormalCDF_of_nonpos _ _ le_rfl] at hc
        exact hc.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      have h1 := ((tendsto_const_nhds (x := g 1 * 1)).sub
        (hg_lim.mul (tendsto_id.mono_left nhdsWithin_le_nhds))).sub
        (tendsto_const_nhds (x := g₂ 1 * c))
      simpa [R] using h1.add (hg₂_lim.mul tendsto_const_nhds)
    have hL_lim : Tendsto (fun ε : ℝ ↦ ∫ q in ε..1, g q) (𝓝[>] 0) (𝓝 (∫ q in (0 : ℝ)..1, g q)) := by
      have hint01 : IntervalIntegrable g volume 0 1 :=
        ((continuousOn_logNormalCDF (Real.log qg) hσ).mono fun _ hx ↦
          (Set.mem_Icc.mp hx).1).intervalIntegrable_of_Icc zero_le_one
      have hsub_lim : Tendsto (fun ε : ℝ ↦ ∫ q in (0 : ℝ)..ε, g q) (𝓝[>] 0) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro η hη
        refine Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_min hη zero_lt_one)) fun ε hε ↦ ?_
        have hbound : ∀ q ∈ Set.uIoc 0 ε, ‖g q‖ ≤ 1 := fun q _ ↦ by
          rw [Real.norm_eq_abs]
          dsimp [g]; rw [logNormalCDF_def, abs_of_nonneg (cdf_nonneg _ _)]
          exact cdf_le_one _ _
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos hε.1, one_mul] at hnorm
        rw [Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt hnorm (lt_of_lt_of_le hε.2 (min_le_left _ _))
      have hadd := (tendsto_const_nhds (x := ∫ q in (0 : ℝ)..1, g q)).sub hsub_lim
      rw [sub_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      have h1 := hint01.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hε.1.le, hε.2.le⟩)))
      have h2 := hint01.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hε.1.le, hε.2.le⟩)) Set.right_mem_uIcc)
      linarith [integral_add_adjacent_intervals h1 h2]
    have heq_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∫ q in ε..1, g q) = R ε := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      exact logNormalCDF_integral_Icc_of_pos hε.1 hε.2.le hqg hσ
    exact tendsto_nhds_unique hL_lim (hR_lim.congr' (heq_ev.mono fun _ h ↦ h.symm))
  · exact logNormalCDF_integral_Icc_of_pos (Nat.cast_pos.mpr hf) (by linarith) hqg hσ

/-- Unbiased rounding mark $r_{LN}(f, D)$ for a lognormal population distribution with a priori
median $v_g > 0$ and log-standard-deviation $\sigma > 0$ (Section 11, Eq. 20). -/
noncomputable def logNormalRoundingMark (vg σ : ℝ) (f : ℕ) (D : ℝ) : ℝ :=
  unbiasedRoundingMark (logNormalCDF (Real.log vg) σ) f D

lemma logNormalRoundingMark_def (vg σ : ℝ) (f : ℕ) (D : ℝ) :
    logNormalRoundingMark vg σ f D =
      unbiasedRoundingMark (logNormalCDF (Real.log vg) σ) f D := by rfl

/-- Unbiasedness and quota-scale characterization (Eqs. 20–21): for $v_g > 0$, $\sigma > 0$,
and $D > 0$, setting $q_g = v_g / D$, the rounding mark $r = r_{LN}(f, D)$ lies in $(f, f+1)$
and satisfies $I_{LN}(r, \log q_g, \sigma) = \int_f^{f+1} I_{LN}(q, \log q_g, \sigma)\,dq$. -/
theorem logNormalRoundingMark_quota_eq {vg σ : ℝ} (hvg : 0 < vg) (hσ : 0 < σ)
    (f : ℕ) {D : ℝ} (hD : 0 < D) :
    let qg := vg / D
    let r := logNormalRoundingMark vg σ f D
    r ∈ Set.Ioo (f : ℝ) ((f : ℝ) + 1) ∧
    IsUnbiasedRoundingMark (logNormalCDF (Real.log vg) σ) f D r ∧
    logNormalCDF (Real.log qg) σ r =
      logNormalCDF (Real.log qg) σ ((f : ℝ) + 1) * ((f : ℝ) + 1)
      - logNormalCDF (Real.log qg) σ (f : ℝ) * (f : ℝ)
      - logNormalCDF (σ ^ 2 + Real.log qg) σ ((f : ℝ) + 1) * (Real.exp (σ ^ 2 / 2) * qg)
      + logNormalCDF (σ ^ 2 + Real.log qg) σ (f : ℝ) * (Real.exp (σ ^ 2 / 2) * qg) := by
  intro qg r
  have hsub : Set.Icc ((f : ℝ) * D) (((f : ℝ) + 1) * D) ⊆ Set.Ici 0 := fun _ hv ↦
    le_trans (by positivity) hv.1
  have hcont := (continuousOn_logNormalCDF (Real.log vg) hσ).mono hsub
  have hmono := (strictMonoOn_logNormalCDF (Real.log vg) hσ).mono hsub
  have hmem := unbiasedRoundingMark_mem_Ioo hD hcont hmono
  have hunb := unbiasedRoundingMark_spec hD hcont hmono
  refine ⟨hmem, hunb, ?_⟩
  have hqg_pos : 0 < qg := div_pos hvg hD
  have hr_pos : 0 < r := lt_of_le_of_lt (Nat.cast_nonneg f) hmem.1
  have hvg_eq : vg = qg * D := (div_mul_cancel₀ vg hD.ne').symm
  have hscale_lhs : logNormalCDF (Real.log qg) σ r = logNormalCDF (Real.log vg) σ (r * D) := by
    rw [hvg_eq]; exact (logNormalCDF_scale hqg_pos hD hr_pos σ).symm
  have hunb_eq := (isUnbiasedRoundingMark_iff _ _ _ _).mp hunb
  change logNormalCDF (Real.log vg) σ (r * D) = _ at hunb_eq
  rw [hscale_lhs, hunb_eq, ← logNormalCDF_integral_eq f hqg_pos hσ]
  have hcov : (1 / D) * ∫ v in ((f : ℝ) * D)..(((f : ℝ) + 1) * D), logNormalCDF (Real.log vg) σ v =
      ∫ q in (f : ℝ)..((f : ℝ) + 1), logNormalCDF (Real.log vg) σ (q * D) := by
    rw [← mul_integral_comp_mul_right (a := (f : ℝ)) (b := (f : ℝ) + 1) (c := D)]
    field_simp [hD.ne']
  rw [hcov]
  refine intervalIntegral.integral_congr fun q hq ↦ ?_
  rw [Set.uIcc_of_le (by linarith)] at hq
  rcases eq_or_lt_of_le (le_trans (Nat.cast_nonneg f) hq.1) with rfl | hq_pos
  · simp [logNormalCDF_of_nonpos]
  · rw [hvg_eq]; exact logNormalCDF_scale hqg_pos hD hq_pos σ

/-- **Section 11 Paradox Immunity Theorem (line 329)**:
When $v_g > 0$ and $\sigma > 0$ are fixed a priori (independent of the observed state
populations), the unbiased lognormal apportionment method is immune to both the New States
paradox and the Alabama paradox. -/
theorem logNormalMethod_immune_to_paradoxes {ι : Type*} (vg : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ImmuneToNewStatesParadox (slideRuleMethod (ι := ι) (logNormalRoundingMark vg σ)) ∧
    ImmuneToAlabamaParadox (slideRuleMethod (ι := ι) (logNormalRoundingMark vg σ)) := by
  have h := unbiasedMethod_immune_to_paradoxes (ι := ι)
    (continuousOn_logNormalCDF (Real.log vg) hσ) (strictMonoOn_logNormalCDF (Real.log vg) hσ)
  simpa only [immuneToNewStatesParadox_iff, immuneToAlabamaParadox_iff,
    slideRuleMethod_def, logNormalRoundingMark_def] using h

private lemma gaussian_tail_shift_le {z δ : ℝ} (hδ : 0 ≤ δ) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(z + δ)) ≤
      Real.exp (-δ * z) * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-z) := by
  have h3 := integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero (z + δ)
  have h4 := integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero z
  simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one] at h3 h4
  rw [← h3, ← h4, ← MeasureTheory.integral_const_mul]
  have hcomp : ∫ t in Set.Ioi (z + δ), gaussianPDFReal 0 1 t =
      ∫ u in Set.Ioi z, gaussianPDFReal 0 1 (u + δ) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_add_right_eq_self
        (fun t ↦ (Set.Ioi (z + δ)).indicator (gaussianPDFReal 0 1) t) δ]
    congr 1; ext u
    simp only [Set.indicator_apply, Set.mem_Ioi, add_lt_add_iff_right]
  rw [hcomp]
  have hint_shift : IntegrableOn (fun u ↦ gaussianPDFReal 0 1 (u + δ)) (Set.Ioi z) volume := by
    have hcomp_int : Integrable (fun u ↦ gaussianPDFReal 0 1 (u + δ)) volume :=
      (integrable_gaussianPDFReal 0 1).comp_add_right δ
    exact hcomp_int.integrableOn
  refine MeasureTheory.setIntegral_mono_on hint_shift
    ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul _)
    measurableSet_Ioi fun u (hu : z < u) ↦ ?_
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hexp_le : Real.exp (-(u + δ) ^ 2 / 2) ≤ Real.exp (-δ * z) * Real.exp (-u ^ 2 / 2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hsq : 0 ≤ δ ^ 2 + 2 * δ * (u - z) := by nlinarith
    linarith
  calc
    (√(2 * Real.pi))⁻¹ * Real.exp (-(u + δ) ^ 2 / 2)
      ≤ (√(2 * Real.pi))⁻¹ * (Real.exp (-δ * z) * Real.exp (-u ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = Real.exp (-δ * z) * ((√(2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)) := by ring

/-- **Non-homogeneity of the lognormal unbiased method (Section 11, lines 329–330)**:
For every $v_g > 0$ and $\sigma > 0$, the unbiased lognormal rounding mark $r_{LN}(f, D)$
depends nontrivially on $D$ and therefore does not define a homogeneous divisor method. -/
theorem logNormalRoundingMark_not_divisor {vg σ : ℝ} (hvg : 0 < vg) (hσ : 0 < σ) :
    ¬ ∃ r : ℕ → ℝ, ∀ (f : ℕ) {D : ℝ}, 0 < D → logNormalRoundingMark vg σ f D = r f := by
  rintro ⟨r, hr⟩
  let r₀ : ℝ := r 0
  have hr₀_mem : r₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    have h := (logNormalRoundingMark_quota_eq hvg hσ 0 zero_lt_one).1
    rw [hr 0 zero_lt_one] at h; simpa [r₀] using h
  have hr₀_pos : 0 < r₀ := hr₀_mem.1
  have hr₀_lt1 : r₀ < 1 := hr₀_mem.2
  let c : ℝ := -Real.log r₀
  have hc_pos : 0 < c := neg_pos.mpr (Real.log_neg hr₀_pos hr₀_lt1)
  let s : ℝ := Real.sqrt r₀
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr₀_pos
  have hs_lt1 : s < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hr₀_pos.le hr₀_lt1
  have h1s_pos : 0 < 1 - s := by linarith
  let δ : ℝ := c / (2 * σ)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (|Real.log (1 - s)| / δ + 1)
  let m : ℝ := max (M : ℝ) 1 * σ
  have hm_pos : 0 < m := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ 1)) hσ
  let D : ℝ := vg * Real.exp (-m)
  have hD_pos : 0 < D := mul_pos hvg (Real.exp_pos _)
  have hvg' : vg = Real.exp m * D := by
    dsimp [D]; rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hunb := (logNormalRoundingMark_quota_eq hvg hσ 0 hD_pos).2.1
  rw [hr 0 hD_pos] at hunb
  change IsUnbiasedRoundingMark (logNormalCDF (Real.log vg) σ) 0 D r₀ at hunb
  rw [isUnbiasedRoundingMark_iff] at hunb
  have hcov : (1 / D) * ∫ v in ((0 : ℕ) : ℝ) * D..(((0 : ℕ) : ℝ) + 1) * D,
      logNormalCDF (Real.log vg) σ v = ∫ q in (0 : ℝ)..1, logNormalCDF m σ q := by
    rw [← mul_integral_comp_mul_right (a := ((0 : ℕ) : ℝ)) (b := ((0 : ℕ) : ℝ) + 1) (c := D)]
    simp only [Nat.cast_zero, zero_add]
    have hmulD : (1 / D) * (D * ∫ q in (0 : ℝ)..1, logNormalCDF (Real.log vg) σ (q * D)) =
        ∫ q in (0 : ℝ)..1, logNormalCDF (Real.log vg) σ (q * D) := by field_simp [hD_pos.ne']
    rw [hmulD]
    refine intervalIntegral.integral_congr fun q hq ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hq
    rcases eq_or_lt_of_le hq.1 with rfl | hq_pos
    · simp [logNormalCDF_of_nonpos]
    · have h1 : logNormalCDF (Real.log vg) σ (q * D) =
          logNormalCDF (Real.log (Real.exp m * D)) σ (q * D) := by rw [hvg']
      rw [h1, logNormalCDF_scale (Real.exp_pos m) hD_pos hq_pos σ, Real.log_exp]
  have hlhs_eq : logNormalCDF (Real.log vg) σ (r₀ * D) = logNormalCDF m σ r₀ := by
    have h1 : logNormalCDF (Real.log vg) σ (r₀ * D) =
        logNormalCDF (Real.log (Real.exp m * D)) σ (r₀ * D) := by rw [hvg']
    rw [h1, logNormalCDF_scale (Real.exp_pos m) hD_pos hr₀_pos σ, Real.log_exp]
  rw [hlhs_eq, hcov] at hunb
  have hint_01 : IntervalIntegrable (logNormalCDF m σ) volume 0 1 :=
    ((continuousOn_logNormalCDF m hσ).mono fun _ hx ↦
      (Set.mem_Icc.mp hx).1).intervalIntegrable_of_Icc zero_le_one
  have hsplit_int : ∫ q in (0 : ℝ)..1, logNormalCDF m σ q =
      (∫ q in (0 : ℝ)..s, logNormalCDF m σ q) + (∫ q in s..1, logNormalCDF m σ q) :=
    (integral_add_adjacent_intervals
      (hint_01.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hs_pos.le, hs_lt1.le⟩))))
      (hint_01.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hs_pos.le, hs_lt1.le⟩)) Set.right_mem_uIcc))).symm
  have hnonneg_0s : 0 ≤ ∫ q in (0 : ℝ)..s, logNormalCDF m σ q :=
    integral_nonneg hs_pos.le fun _ _ ↦ by
      rw [logNormalCDF_def]; exact cdf_nonneg _ _
  have hlower_s1 : (1 - s) * logNormalCDF m σ s ≤ ∫ q in s..1, logNormalCDF m σ q := by
    have hconst : (1 - s) * logNormalCDF m σ s = ∫ _ in s..1, logNormalCDF m σ s := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on hs_lt1.le intervalIntegrable_const
      (hint_01.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hs_pos.le, hs_lt1.le⟩)) Set.right_mem_uIcc))
      fun q hq ↦ (strictMonoOn_logNormalCDF m hσ).monotoneOn hs_pos.le
        (le_trans hs_pos.le hq.1) hq.1
  let z : ℝ := (m + c / 2) / σ
  have hz_pos : 0 < z := by positivity
  have hlhs_cdf : logNormalCDF m σ r₀ =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(z + δ)) := by
    rw [logNormalCDF_eq_gaussianCDF m hσ hr₀_pos]; congr 1
    dsimp [z, δ, c]; field_simp [hσ.ne']; ring
  have hs_cdf : logNormalCDF m σ s =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-z) := by
    rw [logNormalCDF_eq_gaussianCDF m hσ hs_pos]; congr 1
    have hlogs : Real.log s = Real.log r₀ / 2 := by
      dsimp [s]; rw [Real.sqrt_eq_rpow, Real.log_rpow hr₀_pos]; ring
    rw [hlogs]; dsimp [z, c]; field_simp [hσ.ne']; ring
  have htail := gaussian_tail_shift_le (z := z) hδ_pos.le
  have hexp_lt : Real.exp (-δ * z) < 1 - s := by
    rw [← Real.exp_log h1s_pos, Real.exp_lt_exp]
    have hz_ge : (M : ℝ) ≤ z := by
      have hm_ge : (M : ℝ) * σ ≤ m := mul_le_mul_of_nonneg_right (le_max_left _ 1) hσ.le
      exact le_trans ((le_div_iff₀ hσ).mpr hm_ge) (div_le_div_of_nonneg_right (by linarith) hσ.le)
    have hδz : |Real.log (1 - s)| < δ * z := by
      have hdiv_lt : |Real.log (1 - s)| / δ < (M : ℝ) := by linarith
      have h1 : |Real.log (1 - s)| < δ * (M : ℝ) := by
        rw [div_lt_iff₀ hδ_pos, mul_comm] at hdiv_lt; exact hdiv_lt
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hz_ge hδ_pos.le)
    linarith [neg_abs_le (Real.log (1 - s))]
  have hmul_lt : Real.exp (-δ * z) * logNormalCDF m σ s < (1 - s) * logNormalCDF m σ s := by
    rw [hs_cdf]
    exact mul_lt_mul_of_pos_right hexp_lt (cdf_gaussianReal_pos 0 one_ne_zero _)
  have h_lhs_lt : logNormalCDF m σ r₀ < (1 - s) * logNormalCDF m σ s := by
    have h1 : logNormalCDF m σ r₀ ≤ Real.exp (-δ * z) * logNormalCDF m σ s := by
      rw [hlhs_cdf, hs_cdf]; exact htail
    exact lt_of_le_of_lt h1 hmul_lt
  rw [hunb, hsplit_int] at h_lhs_lt
  linarith [hnonneg_0s, hlower_s1, h_lhs_lt]

end Papers.arxiv_2201_11787
