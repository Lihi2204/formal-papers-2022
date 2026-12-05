module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stan Tendijck, Jonathan Tawn, Philip
   Jonathan, "Extremal Characteristics of Conditional Models", arXiv:2202.11673 (v1),
   https://arxiv.org/abs/2202.11673, DOI: https://doi.org/10.1007/s10687-022-00453-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Density

/-!
# Haver–Winterstein Conditional Model: Distribution, Kernel, and Two-Mode Bounds

Formalization of Section 3 (,
`paper3_extremes.tex`) of Tendijck, Tawn, and Jonathan
(`arXiv:2202.11673v1`), establishing:
- the hybrid log-normal / Weibull marginal distribution `hwMarginalMeasure`, its
  probability-measure property, upper tail, and quantile inversion;
- a non-degenerate parameter witness `nonempty_hwParams` verifying joint consistency of continuity
  at the threshold `u`, unit total mass, and the shape restriction `2 * μ₂ < k`;
- the conditional log-normal kernel `hwCondSurvival`, bivariate joint law
  `hwJointMeasure`, its first marginal, and the survival representations;
- the two-mode structure of the integrand `hwIntegrand` with asymptotic modes
  `hwModeSmall` and `hwModeLarge`, the piecewise upper bound, and
  strict asymptotic dominance of the small-`x` mode when `2 * μ₂ < k`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_11673

/-! ### Haver–Winterstein parameters and non-vacuity -/

/-- Valid parameter tuple `(u, α, k, λ, θ, μ₀, μ₁, μ₂, σ₀, σ₁, σ₂)` for the Haver–Winterstein
model in the restricted parameter regime `0 < μ₂ < 1 / 2` and `2 * μ₂ < k`. -/
structure HWParams where
  /-- Threshold separating the log-normal body `(0, u]` from the Weibull tail `(u, ∞)`. -/
  u : ℝ
  /-- Log-standard-deviation parameter `α > 0` of the log-normal body. -/
  α : ℝ
  /-- Weibull shape parameter `k > 0`. -/
  k : ℝ
  /-- Weibull scale parameter `λ > 0`. -/
  lam : ℝ
  /-- Log-location parameter `θ ∈ ℝ` of the log-normal body. -/
  θ : ℝ
  /-- Baseline conditional log-mean parameter `μ₀ ∈ ℝ`. -/
  μ₀ : ℝ
  /-- Conditional log-mean power coefficient `μ₁ > 0`. -/
  μ₁ : ℝ
  /-- Conditional log-mean power exponent `μ₂ ∈ (0, 1 / 2)`. -/
  μ₂ : ℝ
  /-- Asymptotic conditional log-variance parameter `σ₀ > 0`. -/
  σ₀ : ℝ
  /-- Exponentially decaying conditional log-variance amplitude `σ₁ > 0`. -/
  σ₁ : ℝ
  /-- Exponential decay rate `σ₂ > 0` of conditional log-variance. -/
  σ₂ : ℝ
  hu : 0 < u
  hα : 0 < α
  hk : 0 < k
  hlam : 0 < lam
  hμ₁ : 0 < μ₁
  hμ₂_pos : 0 < μ₂
  hμ₂_lt : μ₂ < 1 / 2
  hk_gt : 2 * μ₂ < k
  hσ₀ : 0 < σ₀
  hσ₁ : 0 < σ₁
  hσ₂ : 0 < σ₂
  /-- Continuity of the marginal density at the threshold `u`. -/
  hcont : TauCeti.Probability.logNormalPDFReal θ ⟨α ^ 2, sq_nonneg α⟩ u =
    TauCeti.Probability.weibullPDFReal k lam u
  /-- Unit total mass of the hybrid marginal density. -/
  hmass : (∫ x in Set.Ioc 0 u, TauCeti.Probability.logNormalPDFReal θ ⟨α ^ 2, sq_nonneg α⟩ x) +
    Real.exp (-(u / lam) ^ k) = 1

private lemma integrable_logNormalPDFReal_aux (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (TauCeti.Probability.logNormalPDFReal m v) volume := by
  refine TauCeti.Probability.integrable_of_eq_withDensity
    (ν := TauCeti.Probability.logNormalMeasure m v) ?_
    (TauCeti.Probability.measurable_logNormalPDFReal m v).aemeasurable
    (ae_of_all _ (TauCeti.Probability.logNormalPDFReal_nonneg m v))
  rw [TauCeti.Probability.logNormalMeasure_eq_withDensity m hv]
  congr 1
  exact funext (TauCeti.Probability.logNormalPDF_eq_ofReal m v)

private lemma setIntegral_logNormalPDFReal_Ioc_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {u : ℝ} (hu : 0 < u) :
    ∫ x in Set.Ioc 0 u, TauCeti.Probability.logNormalPDFReal m v x =
      (1 + TauCeti.Real.erf ((Real.log u - m) / √(2 * (v : ℝ)))) / 2 := by
  have hmeas : (TauCeti.Probability.logNormalMeasure m v).real (Set.Ioc 0 u) =
      ∫ x in Set.Ioc 0 u, TauCeti.Probability.logNormalPDFReal m v x := by
    rw [TauCeti.Probability.logNormalMeasure_eq_withDensity m hv,
      funext (TauCeti.Probability.logNormalPDF_eq_ofReal m v)]
    exact TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ (TauCeti.Probability.logNormalPDFReal_nonneg m v)) measurableSet_Ioc
      (integrable_logNormalPDFReal_aux m hv).integrableOn.aemeasurable
  have hdiff_set : Set.Iic u \ Set.Iic (0 : ℝ) = Set.Ioc 0 u := by
    ext x
    simp [and_comm]
  rw [← hmeas, ← hdiff_set,
    measureReal_sdiff (Set.Iic_subset_Iic.mpr hu.le) measurableSet_Iic,
    ← cdf_eq_real, ← cdf_eq_real,
    TauCeti.Probability.cdf_logNormalMeasure_eq m hv u,
    TauCeti.Probability.cdf_logNormalMeasure_eq m hv 0]
  simp [not_le.mpr hu]

/-- The Haver–Winterstein parameter space `HWParams` is nonempty, witnessed at threshold `u = 1`
with `α = 1`, `θ = 0`, `μ₂ = 1 / 4`, and matching Weibull shape and scale. -/
theorem nonempty_hwParams : Nonempty HWParams := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : 0 < Real.sqrt (2 * Real.pi) * Real.log 2 :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) hlog2_pos
  let k : ℝ := 2 / (Real.sqrt (2 * Real.pi) * Real.log 2)
  have hk_pos : 0 < k := div_pos zero_lt_two hden_pos
  let lam : ℝ := (Real.log 2) ^ (-(1 / k))
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hlog2_pos _
  have hinv_lam : (1 / lam) ^ k = Real.log 2 := by
    have h1 : 1 / lam = (Real.log 2) ^ (1 / k) := by
      simp [lam, one_div, Real.rpow_neg hlog2_pos.le]
    rw [h1, ← Real.rpow_mul hlog2_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  have hk_gt_one : 1 < k := by
    rw [one_lt_div hden_pos]
    have hpi : Real.sqrt (2 * Real.pi) < 2.6 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.pi_lt_d2]
    have hlog2_lt : Real.log 2 < 3 / 4 := by
      have hpow_lt : (2 : ℝ) < Real.exp (3 / 4) := by
        have h1 : (1 + 1 / 20 : ℝ) ≤ Real.exp (1 / 20) := by
          linarith [Real.add_one_le_exp (1 / 20 : ℝ)]
        have h2 : (1 + 1 / 20 : ℝ) ^ (15 : ℕ) ≤ (Real.exp (1 / 20)) ^ (15 : ℕ) := by gcongr
        have h3 : (Real.exp (1 / 20)) ^ (15 : ℕ) = Real.exp (3 / 4) := by
          rw [← Real.exp_nat_mul]
          norm_num
        norm_num at h2
        linarith
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      exact hpow_lt
    nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
  refine ⟨{
    u := 1
    α := 1
    k := k
    lam := lam
    θ := 0
    μ₀ := 0
    μ₁ := 1
    μ₂ := 1 / 4
    σ₀ := 1
    σ₁ := 1
    σ₂ := 1
    hu := zero_lt_one
    hα := zero_lt_one
    hk := hk_pos
    hlam := hlam_pos
    hμ₁ := zero_lt_one
    hμ₂_pos := by norm_num
    hμ₂_lt := by norm_num
    hk_gt := by linarith
    hσ₀ := zero_lt_one
    hσ₁ := zero_lt_one
    hσ₂ := zero_lt_one
    hcont := ?_
    hmass := ?_
  }⟩
  · let v1 : ℝ≥0 := ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩
    have hv1 : (v1 : ℝ) = 1 := one_pow 2
    have hln := TauCeti.Probability.logNormalPDFReal_of_pos zero_lt_one 0 v1
    change TauCeti.Probability.logNormalPDFReal 0 v1 1 = TauCeti.Probability.weibullPDFReal k lam 1
    rw [hln, hv1, TauCeti.Probability.weibullPDFReal_of_pos hk_pos hlam_pos zero_lt_one]
    have hpow : (1 / lam) * (1 / lam) ^ (k - 1) = Real.log 2 := by
      have hpos : 0 < 1 / lam := one_div_pos.mpr hlam_pos
      calc
        (1 / lam) * (1 / lam) ^ (k - 1) = (1 / lam) ^ (1 : ℝ) * (1 / lam) ^ (k - 1) := by
          rw [Real.rpow_one]
        _ = (1 / lam) ^ (1 + (k - 1)) := (Real.rpow_add hpos 1 (k - 1)).symm
        _ = (1 / lam) ^ k := by ring_nf
        _ = Real.log 2 := hinv_lam
    simp only [mul_one, Real.log_one, sub_self, zero_pow two_ne_zero, zero_div, neg_zero,
      Real.exp_zero, hinv_lam, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hmul : k / lam * (1 / lam) ^ (k - 1) = k * ((1 / lam) * (1 / lam) ^ (k - 1)) := by ring
    rw [hmul, hpow]
    dsimp only [k]
    field_simp [hden_pos.ne', (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne']
  · let v1 : ℝ≥0 := ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩
    have hv1 : (v1 : ℝ) = 1 := one_pow 2
    have hv1_ne : v1 ≠ 0 := by
      intro h
      have h0 : (v1 : ℝ) = 0 := congr_arg NNReal.toReal h
      rw [hv1] at h0
      exact one_ne_zero h0
    change (∫ x in Set.Ioc 0 1, TauCeti.Probability.logNormalPDFReal 0 v1 x) +
      Real.exp (-(1 / lam) ^ k) = 1
    rw [setIntegral_logNormalPDFReal_Ioc_zero 0 hv1_ne zero_lt_one, hv1]
    simp only [mul_one, Real.log_one, sub_self, zero_div,
      TauCeti.Real.erf_zero, add_zero, hinv_lam, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num

/-! ### Marginal density, measure, survival, and quantile (`Eq. \ref{HW_HS}`) -/

/-- The hybrid log-normal / Weibull marginal density `f_X` of the Haver–Winterstein model
(`Eq. \ref{HW_HS}`, `paper3_extremes.tex:405`). -/
@[expose] noncomputable def hwMarginalPDFReal (p : HWParams) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x ≤ p.u then TauCeti.Probability.logNormalPDFReal p.θ ⟨p.α ^ 2, sq_nonneg p.α⟩ x
  else TauCeti.Probability.weibullPDFReal p.k p.lam x

/-- Definitional expansion of `hwMarginalPDFReal`. -/
theorem hwMarginalPDFReal_def (p : HWParams) (x : ℝ) :
    hwMarginalPDFReal p x =
      if x ≤ 0 then 0
      else if x ≤ p.u then TauCeti.Probability.logNormalPDFReal p.θ ⟨p.α ^ 2, sq_nonneg p.α⟩ x
      else TauCeti.Probability.weibullPDFReal p.k p.lam x :=
  rfl

/-- `hwMarginalPDFReal` vanishes on `(-∞, 0]`. -/
@[simp]
theorem hwMarginalPDFReal_of_nonpos (p : HWParams) {x : ℝ} (hx : x ≤ 0) :
    hwMarginalPDFReal p x = 0 := by
  rw [hwMarginalPDFReal_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- On `(0, u]`, `hwMarginalPDFReal` agrees with the log-normal density. -/
theorem hwMarginalPDFReal_of_mem_Ioc (p : HWParams) {x : ℝ} (hx : x ∈ Set.Ioc 0 p.u) :
    hwMarginalPDFReal p x =
      TauCeti.Probability.logNormalPDFReal p.θ ⟨p.α ^ 2, sq_nonneg p.α⟩ x := by
  rw [hwMarginalPDFReal_def, ite_eq_right_iff.mpr (fun h ↦ absurd hx.1 (not_lt.mpr h))]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h

/-- On `(u, ∞)`, `hwMarginalPDFReal` agrees with the Weibull density. -/
theorem hwMarginalPDFReal_of_gt (p : HWParams) {x : ℝ} (hx : p.u < x) :
    hwMarginalPDFReal p x = TauCeti.Probability.weibullPDFReal p.k p.lam x := by
  rw [hwMarginalPDFReal_def,
    ite_eq_right_iff.mpr (fun h ↦ absurd (p.hu.trans hx) (not_lt.mpr h))]
  exact ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)

/-- `hwMarginalPDFReal` is everywhere nonnegative. -/
theorem hwMarginalPDFReal_nonneg (p : HWParams) (x : ℝ) : 0 ≤ hwMarginalPDFReal p x := by
  rw [hwMarginalPDFReal_def]
  split_ifs
  · exact le_rfl
  · exact TauCeti.Probability.logNormalPDFReal_nonneg _ _ _
  · exact TauCeti.Probability.weibullPDFReal_nonneg _ _ _

/-- `hwMarginalPDFReal` is strictly positive if and only if `0 < x`. -/
theorem hwMarginalPDFReal_pos_iff (p : HWParams) {x : ℝ} :
    0 < hwMarginalPDFReal p x ↔ 0 < x := by
  constructor
  · intro hpos
    by_contra hx
    rw [hwMarginalPDFReal_of_nonpos p (not_lt.mp hx)] at hpos
    exact lt_irrefl 0 hpos
  · intro hx
    by_cases hxu : x ≤ p.u
    · rw [hwMarginalPDFReal_of_mem_Ioc p ⟨hx, hxu⟩]
      have hv : (⟨p.α ^ 2, sq_nonneg p.α⟩ : ℝ≥0) ≠ 0 :=
        NNReal.coe_ne_zero.mp (sq_pos_of_pos p.hα).ne'
      exact TauCeti.Probability.logNormalPDFReal_pos p.θ hv hx
    · rw [hwMarginalPDFReal_of_gt p (not_le.mp hxu)]
      exact (TauCeti.Probability.weibullPDFReal_pos_iff p.hk p.hlam).mpr hx

/-- `hwMarginalPDFReal` is Borel measurable. -/
theorem measurable_hwMarginalPDFReal (p : HWParams) : Measurable (hwMarginalPDFReal p) := by
  have hfun : hwMarginalPDFReal p = fun x ↦
      if x ≤ 0 then 0
      else if x ≤ p.u then TauCeti.Probability.logNormalPDFReal p.θ ⟨p.α ^ 2, sq_nonneg p.α⟩ x
      else TauCeti.Probability.weibullPDFReal p.k p.lam x :=
    funext (hwMarginalPDFReal_def p)
  rw [hfun]
  exact Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iic
      (TauCeti.Probability.measurable_logNormalPDFReal _ _)
      (TauCeti.Probability.measurable_weibullPDFReal _ _))

private lemma hwMarginalPDFReal_eq_indicator_add (p : HWParams) :
    hwMarginalPDFReal p =
      (Set.Ioc 0 p.u).indicator
          (TauCeti.Probability.logNormalPDFReal p.θ ⟨p.α ^ 2, sq_nonneg p.α⟩) +
        (Set.Ioi p.u).indicator (TauCeti.Probability.weibullPDFReal p.k p.lam) := by
  funext x
  simp only [Pi.add_apply]
  by_cases hx0 : x ≤ 0
  · have hx_not_ioc : x ∉ Set.Ioc 0 p.u := fun h ↦ not_le.mpr h.1 hx0
    have hx_not_ioi : x ∉ Set.Ioi p.u := fun h ↦ not_le.mpr (p.hu.trans h) hx0
    rw [hwMarginalPDFReal_of_nonpos p hx0, Set.indicator_of_notMem hx_not_ioc,
      Set.indicator_of_notMem hx_not_ioi, add_zero]
  · push Not at hx0
    by_cases hxu : x ≤ p.u
    · have hx_ioc : x ∈ Set.Ioc 0 p.u := ⟨hx0, hxu⟩
      have hx_not_ioi : x ∉ Set.Ioi p.u := not_lt.mpr hxu
      rw [hwMarginalPDFReal_of_mem_Ioc p hx_ioc, Set.indicator_of_mem hx_ioc,
        Set.indicator_of_notMem hx_not_ioi, add_zero]
    · push Not at hxu
      have hx_not_ioc : x ∉ Set.Ioc 0 p.u := fun h ↦ not_le.mpr hxu h.2
      rw [hwMarginalPDFReal_of_gt p hxu, Set.indicator_of_notMem hx_not_ioc,
        Set.indicator_of_mem hxu, zero_add]

/-- `hwMarginalPDFReal` is Lebesgue integrable on `ℝ`. -/
theorem integrable_hwMarginalPDFReal (p : HWParams) : Integrable (hwMarginalPDFReal p) volume := by
  have hv : (⟨p.α ^ 2, sq_nonneg p.α⟩ : ℝ≥0) ≠ 0 :=
    NNReal.coe_ne_zero.mp (sq_pos_of_pos p.hα).ne'
  rw [hwMarginalPDFReal_eq_indicator_add p]
  exact ((integrable_logNormalPDFReal_aux p.θ hv).indicator measurableSet_Ioc).add
    ((TauCeti.Probability.integrable_weibullPDFReal p.k p.lam).indicator measurableSet_Ioi)

/-- `hwMarginalPDFReal` integrates to `1` over `ℝ`. -/
theorem integral_hwMarginalPDFReal (p : HWParams) : ∫ x, hwMarginalPDFReal p x = 1 := by
  have hv : (⟨p.α ^ 2, sq_nonneg p.α⟩ : ℝ≥0) ≠ 0 :=
    NNReal.coe_ne_zero.mp (sq_pos_of_pos p.hα).ne'
  rw [hwMarginalPDFReal_eq_indicator_add p]
  refine (integral_add
    ((integrable_logNormalPDFReal_aux p.θ hv).indicator measurableSet_Ioc)
    ((TauCeti.Probability.integrable_weibullPDFReal p.k p.lam).indicator
      measurableSet_Ioi)).trans ?_
  rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioi,
    TauCeti.Probability.integral_weibullPDFReal_Ioi p.hk p.hlam p.hu]
  exact p.hmass

/-- The marginal probability distribution of `X` in the Haver–Winterstein model. -/
@[expose] noncomputable def hwMarginalMeasure (p : HWParams) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (hwMarginalPDFReal p x)

/-- Definitional expansion of `hwMarginalMeasure`. -/
theorem hwMarginalMeasure_def (p : HWParams) :
    hwMarginalMeasure p = volume.withDensity fun x ↦ ENNReal.ofReal (hwMarginalPDFReal p x) :=
  rfl

/-- `hwMarginalMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_hwMarginalMeasure (p : HWParams) :
    IsProbabilityMeasure (hwMarginalMeasure p) := by
  constructor
  rw [hwMarginalMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_hwMarginalPDFReal p)
      (ae_of_all _ (hwMarginalPDFReal_nonneg p)),
    integral_hwMarginalPDFReal p, ENNReal.ofReal_one]

/-- Upper tail probability `(hwMarginalMeasure p).real (Set.Ioi x) = exp(-(x / λ)^k)` for
`u ≤ x`. -/
theorem hwMarginalMeasure_real_Ioi_of_ge (p : HWParams) {x : ℝ} (hx : p.u ≤ x) :
    (hwMarginalMeasure p).real (Set.Ioi x) = Real.exp (-(x / p.lam) ^ p.k) := by
  rw [hwMarginalMeasure_def,
    TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ (hwMarginalPDFReal_nonneg p)) measurableSet_Ioi
      (integrable_hwMarginalPDFReal p).integrableOn.aemeasurable]
  have hcongr : EqOn (hwMarginalPDFReal p) (TauCeti.Probability.weibullPDFReal p.k p.lam)
      (Set.Ioi x) := fun t ht ↦ hwMarginalPDFReal_of_gt p (hx.trans_lt ht)
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    TauCeti.Probability.integral_weibullPDFReal_Ioi p.hk p.hlam (p.hu.trans_le hx)]

private lemma cdf_hwMarginalMeasure_eq_one_sub_measureReal_Ioi (p : HWParams) (x : ℝ) :
    cdf (hwMarginalMeasure p) x = 1 - (hwMarginalMeasure p).real (Set.Ioi x) := by
  have : IsProbabilityMeasure (hwMarginalMeasure p) := isProbabilityMeasure_hwMarginalMeasure p
  rw [cdf_eq_real, ← compl_Ioi, measureReal_compl measurableSet_Ioi]
  simp [measureReal_def]

private lemma strictMonoOn_cdf_hwMarginalMeasure (p : HWParams) :
    StrictMonoOn (cdf (hwMarginalMeasure p))
      (cdf (hwMarginalMeasure p) ⁻¹' Set.Ioo 0 1) := by
  have : IsProbabilityMeasure (hwMarginalMeasure p) := isProbabilityMeasure_hwMarginalMeasure p
  have hsub : cdf (hwMarginalMeasure p) ⁻¹' Set.Ioo 0 1 ⊆ Set.Ioi 0 := by
    intro x hx
    by_contra hx0
    have hzero : cdf (hwMarginalMeasure p) x = 0 := by
      rw [cdf_eq_real, hwMarginalMeasure_def,
        TauCeti.Probability.measureReal_withDensity_ofReal
          (ae_of_all _ (hwMarginalPDFReal_nonneg p)) measurableSet_Iic
          (integrable_hwMarginalPDFReal p).integrableOn.aemeasurable]
      exact integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Iic).mono fun t ht ↦
        hwMarginalPDFReal_of_nonpos p (ht.trans (not_lt.mp hx0)))
    rw [Set.mem_preimage, hzero] at hx
    exact lt_irrefl 0 hx.1
  refine StrictMonoOn.mono ?_ hsub
  intro a ha b hb hab
  have hunion : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := Set.Iic_union_Ioc_eq_Iic hab.le
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := Set.Iic_disjoint_Ioc le_rfl
  have hdiff : cdf (hwMarginalMeasure p) b - cdf (hwMarginalMeasure p) a =
      ∫ t in Set.Ioc a b, hwMarginalPDFReal p t := by
    rw [cdf_eq_real, cdf_eq_real, ← hunion,
      measureReal_union hdisj measurableSet_Ioc, add_sub_cancel_left,
      hwMarginalMeasure_def,
      TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ (hwMarginalPDFReal_nonneg p)) measurableSet_Ioc
        (integrable_hwMarginalPDFReal p).integrableOn.aemeasurable]
  have hpos : 0 < ∫ t in Set.Ioc a b, hwMarginalPDFReal p t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ (hwMarginalPDFReal_nonneg p))
      (integrable_hwMarginalPDFReal p).integrableOn]
    have hsub_supp : Set.Ioo a b ⊆ Function.support (hwMarginalPDFReal p) ∩ Set.Ioc a b := by
      intro t ht
      refine ⟨?_, ⟨ht.1, ht.2.le⟩⟩
      rw [Function.mem_support]
      exact ((hwMarginalPDFReal_pos_iff p).mpr (ha.trans ht.1)).ne'
    exact lt_of_lt_of_le (by simp [hab]) (measure_mono hsub_supp)
  linarith

/-- Quantile inversion of `hwMarginalMeasure p` in the Weibull tail `w > (u / λ)^k`. -/
theorem quantile_hwMarginalMeasure_one_sub_exp (p : HWParams) {w : ℝ}
    (hw : (p.u / p.lam) ^ p.k < w) :
    (hwMarginalMeasure p).quantile (1 - Real.exp (-w)) = p.lam * w ^ (1 / p.k) := by
  have hw_pos : 0 < w := (Real.rpow_pos_of_pos (div_pos p.hu p.hlam) p.k).trans hw
  have hx_gt : p.u < p.lam * w ^ (1 / p.k) := by
    have h1 : p.u / p.lam < w ^ (1 / p.k) := by
      calc
        p.u / p.lam = ((p.u / p.lam) ^ p.k) ^ (1 / p.k) := by
          rw [← Real.rpow_mul (div_pos p.hu p.hlam).le, mul_one_div_cancel p.hk.ne', Real.rpow_one]
        _ < w ^ (1 / p.k) := Real.rpow_lt_rpow (Real.rpow_nonneg (div_pos p.hu p.hlam).le _) hw
          (one_div_pos.mpr p.hk)
    exact (div_lt_iff₀' p.hlam).mp h1
  have hcdf : cdf (hwMarginalMeasure p) (p.lam * w ^ (1 / p.k)) = 1 - Real.exp (-w) := by
    rw [cdf_hwMarginalMeasure_eq_one_sub_measureReal_Ioi p,
      hwMarginalMeasure_real_Ioi_of_ge p hx_gt.le,
      mul_div_cancel_left₀ _ p.hlam.ne', ← Real.rpow_mul hw_pos.le,
      one_div_mul_cancel p.hk.ne', Real.rpow_one]
  have ht_mem : 1 - Real.exp (-w) ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw_pos)), ?_⟩
    linarith [Real.exp_pos (-w)]
  exact Measure.quantile_eq_of_cdf_eq (hwMarginalMeasure p)
    (strictMonoOn_cdf_hwMarginalMeasure p) hcdf ht_mem

/-! ### Conditional log-normal kernel and joint measure (`Eq. \ref{HW_TP}`) -/

/-- Conditional log-mean `μ(x) = μ₀ + μ₁ x^{μ₂}` given `X = x`. -/
@[expose] noncomputable def hwMu (p : HWParams) (x : ℝ) : ℝ :=
  p.μ₀ + p.μ₁ * x ^ p.μ₂

/-- Definitional expansion of `hwMu`. -/
theorem hwMu_def (p : HWParams) (x : ℝ) : hwMu p x = p.μ₀ + p.μ₁ * x ^ p.μ₂ := rfl

/-- Conditional log-variance `σ(x)^2 = σ₀ + σ₁ exp(-σ₂ x)` given `X = x`. -/
@[expose] noncomputable def hwSigmaSq (p : HWParams) (x : ℝ) : ℝ :=
  p.σ₀ + p.σ₁ * Real.exp (-p.σ₂ * x)

/-- Definitional expansion of `hwSigmaSq`. -/
theorem hwSigmaSq_def (p : HWParams) (x : ℝ) :
    hwSigmaSq p x = p.σ₀ + p.σ₁ * Real.exp (-p.σ₂ * x) := rfl

/-- `hwSigmaSq p x` is strictly positive for every `x : ℝ`. -/
theorem hwSigmaSq_pos (p : HWParams) (x : ℝ) : 0 < hwSigmaSq p x := by
  rw [hwSigmaSq_def]
  linarith [p.hσ₀, mul_pos p.hσ₁ (Real.exp_pos (-p.σ₂ * x))]

/-- For `0 ≤ x`, `hwSigmaSq p x ≤ p.σ₀ + p.σ₁`. -/
theorem hwSigmaSq_le_of_nonneg (p : HWParams) {x : ℝ} (hx : 0 ≤ x) :
    hwSigmaSq p x ≤ p.σ₀ + p.σ₁ := by
  rw [hwSigmaSq_def]
  have hexp : Real.exp (-p.σ₂ * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [p.hσ₂])
  nlinarith [p.hσ₁]

/-- Conditional log-standard-deviation `σ(x) = √(σ₀ + σ₁ exp(-σ₂ x))`. -/
@[expose] noncomputable def hwSigma (p : HWParams) (x : ℝ) : ℝ :=
  Real.sqrt (hwSigmaSq p x)

/-- Definitional expansion of `hwSigma`. -/
theorem hwSigma_def (p : HWParams) (x : ℝ) : hwSigma p x = Real.sqrt (hwSigmaSq p x) := rfl

/-- `hwSigma p x` is strictly positive for every `x : ℝ`. -/
theorem hwSigma_pos (p : HWParams) (x : ℝ) : 0 < hwSigma p x :=
  Real.sqrt_pos.mpr (hwSigmaSq_pos p x)

/-- Conditional survival function `\overline{\Phi}((\log y - \mu(x)) / \sigma(x))` of `Y | X = x`
expressed via `TauCeti.Real.erfc` (`Eq. \ref{WLN_integral1}`, `paper3_extremes.tex:430`). -/
@[expose] noncomputable def hwCondSurvival (p : HWParams) (x y : ℝ) : ℝ :=
  (1 / 2) * TauCeti.Real.erfc ((Real.log y - hwMu p x) / (Real.sqrt 2 * hwSigma p x))

/-- Definitional expansion of `hwCondSurvival`. -/
theorem hwCondSurvival_def (p : HWParams) (x y : ℝ) :
    hwCondSurvival p x y =
      (1 / 2) * TauCeti.Real.erfc ((Real.log y - hwMu p x) / (Real.sqrt 2 * hwSigma p x)) :=
  rfl

/-- `hwCondSurvival p x y` is strictly positive for all `x, y : ℝ`. -/
theorem hwCondSurvival_pos (p : HWParams) (x y : ℝ) : 0 < hwCondSurvival p x y := by
  rw [hwCondSurvival_def]
  exact mul_pos (by norm_num) (TauCeti.Real.erfc_pos _)

/-- `hwCondSurvival p x y` is nonnegative for all `x, y : ℝ`. -/
theorem hwCondSurvival_nonneg (p : HWParams) (x y : ℝ) : 0 ≤ hwCondSurvival p x y :=
  (hwCondSurvival_pos p x y).le

/-- `hwCondSurvival p x y` is at most `1` for all `x, y : ℝ`. -/
theorem hwCondSurvival_le_one (p : HWParams) (x y : ℝ) : hwCondSurvival p x y ≤ 1 := by
  rw [hwCondSurvival_def]
  linarith [TauCeti.Real.erfc_lt_two ((Real.log y - hwMu p x) / (Real.sqrt 2 * hwSigma p x))]

private noncomputable def hwCondVar (p : HWParams) (x : ℝ) : ℝ≥0 :=
  ⟨hwSigmaSq p x, (hwSigmaSq_pos p x).le⟩

private lemma hwCondVar_ne_zero (p : HWParams) (x : ℝ) : hwCondVar p x ≠ 0 :=
  NNReal.coe_ne_zero.mp (hwSigmaSq_pos p x).ne'

/-- Joint density `f_{X,Y}(x, y) = f_X(x) f_{Y|X}(y | x)` of the Haver–Winterstein model. -/
@[expose] noncomputable def hwJointPDFReal (p : HWParams) (x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then
    hwMarginalPDFReal p x *
      TauCeti.Probability.logNormalPDFReal (hwMu p x) ⟨hwSigmaSq p x, (hwSigmaSq_pos p x).le⟩ y
  else 0

/-- Definitional expansion of `hwJointPDFReal`. -/
theorem hwJointPDFReal_def (p : HWParams) (x y : ℝ) :
    hwJointPDFReal p x y =
      if 0 < x ∧ 0 < y then
        hwMarginalPDFReal p x *
          TauCeti.Probability.logNormalPDFReal (hwMu p x) ⟨hwSigmaSq p x, (hwSigmaSq_pos p x).le⟩ y
      else 0 :=
  rfl

private lemma hwJointPDFReal_eq_mul (p : HWParams) (x y : ℝ) :
    hwJointPDFReal p x y =
      hwMarginalPDFReal p x *
        TauCeti.Probability.logNormalPDFReal (hwMu p x) (hwCondVar p x) y := by
  rw [hwJointPDFReal_def]
  split_ifs with hxy
  · rfl
  · by_cases hx : 0 < x
    · have hy : y ≤ 0 := not_lt.mp fun hy' ↦ hxy ⟨hx, hy'⟩
      rw [TauCeti.Probability.logNormalPDFReal_of_nonpos hy, mul_zero]
    · rw [hwMarginalPDFReal_of_nonpos p (not_lt.mp hx), zero_mul]

private lemma hwJointPDFReal_nonneg (p : HWParams) (x y : ℝ) : 0 ≤ hwJointPDFReal p x y := by
  rw [hwJointPDFReal_eq_mul]
  exact mul_nonneg (hwMarginalPDFReal_nonneg p x)
    (TauCeti.Probability.logNormalPDFReal_nonneg _ _ _)

private lemma measurable_hwJointPDFReal (p : HWParams) :
    Measurable fun z : ℝ × ℝ ↦ hwJointPDFReal p z.1 z.2 := by
  have hmu : Measurable (hwMu p) :=
    measurable_const.add (measurable_const.mul (measurable_id.pow_const p.μ₂))
  have hsig : Measurable (hwSigmaSq p) :=
    measurable_const.add (measurable_const.mul
      ((measurable_const.mul measurable_id).exp))
  have hformula : Measurable fun z : ℝ × ℝ ↦
      hwMarginalPDFReal p z.1 *
        ((z.2 * √(2 * Real.pi * hwSigmaSq p z.1))⁻¹ *
          Real.exp (-(Real.log z.2 - hwMu p z.1) ^ 2 / (2 * hwSigmaSq p z.1))) := by
    refine ((measurable_hwMarginalPDFReal p).comp measurable_fst).mul ?_
    refine ((measurable_snd.mul ((measurable_const.mul
      (hsig.comp measurable_fst)).sqrt)).inv).mul ?_
    refine Measurable.exp ?_
    exact (((Real.measurable_log.comp measurable_snd).sub
      (hmu.comp measurable_fst)).pow_const 2).neg.div
      (measurable_const.mul (hsig.comp measurable_fst))
  have heq : (fun z : ℝ × ℝ ↦ hwJointPDFReal p z.1 z.2) = fun z : ℝ × ℝ ↦
      if z.2 ≤ 0 then 0 else
        hwMarginalPDFReal p z.1 *
          ((z.2 * √(2 * Real.pi * hwSigmaSq p z.1))⁻¹ *
            Real.exp (-(Real.log z.2 - hwMu p z.1) ^ 2 / (2 * hwSigmaSq p z.1))) := by
    funext z
    rw [hwJointPDFReal_eq_mul]
    split_ifs with hz2
    · rw [TauCeti.Probability.logNormalPDFReal_of_nonpos hz2, mul_zero]
    · rw [TauCeti.Probability.logNormalPDFReal_of_pos (not_le.mp hz2)]
      rfl
  rw [heq]
  exact Measurable.ite (measurable_snd measurableSet_Iic) measurable_const hformula

private lemma lintegral_condPDF_univ (p : HWParams) (x : ℝ) :
    ∫⁻ y, ENNReal.ofReal
      (TauCeti.Probability.logNormalPDFReal (hwMu p x) (hwCondVar p x) y) = 1 := by
  have hv := hwCondVar_ne_zero p x
  have h1 : (fun y ↦ ENNReal.ofReal
      (TauCeti.Probability.logNormalPDFReal (hwMu p x) (hwCondVar p x) y)) =
      TauCeti.Probability.logNormalPDF (hwMu p x) (hwCondVar p x) :=
    funext fun y ↦ (TauCeti.Probability.logNormalPDF_eq_ofReal (hwMu p x) (hwCondVar p x) y).symm
  rw [h1, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← TauCeti.Probability.logNormalMeasure_eq_withDensity (hwMu p x) hv]
  exact measure_univ

private lemma lintegral_condPDF_Ioi (p : HWParams) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ∫⁻ y' in Set.Ioi y, ENNReal.ofReal
      (TauCeti.Probability.logNormalPDFReal (hwMu p x) (hwCondVar p x) y') =
      ENNReal.ofReal (hwCondSurvival p x y) := by
  have hv := hwCondVar_ne_zero p x
  have h1 : (fun y' ↦ ENNReal.ofReal
      (TauCeti.Probability.logNormalPDFReal (hwMu p x) (hwCondVar p x) y')) =
      TauCeti.Probability.logNormalPDF (hwMu p x) (hwCondVar p x) :=
    funext fun y' ↦ (TauCeti.Probability.logNormalPDF_eq_ofReal (hwMu p x) (hwCondVar p x) y').symm
  rw [h1, ← withDensity_apply _ measurableSet_Ioi,
    ← TauCeti.Probability.logNormalMeasure_eq_withDensity (hwMu p x) hv]
  have hsurv : (TauCeti.Probability.logNormalMeasure (hwMu p x) (hwCondVar p x)).real (Set.Ioi y) =
      hwCondSurvival p x y := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, ← cdf_eq_real,
      TauCeti.Probability.cdf_logNormalMeasure_eq (hwMu p x) hv y,
      ite_eq_right_iff.mpr (fun h ↦ absurd hy (not_lt.mpr h)),
      hwCondSurvival_def, TauCeti.Real.erfc_def]
    have hsqrt : √(2 * (hwCondVar p x : ℝ)) = Real.sqrt 2 * hwSigma p x := by
      dsimp only [hwCondVar, hwSigma]
      exact Real.sqrt_mul zero_le_two _
    rw [hsqrt]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
    ring
  rw [← hsurv, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Bivariate joint distribution of `(X, Y)` in the Haver–Winterstein model. -/
@[expose] noncomputable def hwJointMeasure (p : HWParams) : Measure (ℝ × ℝ) :=
  (volume.prod volume).withDensity fun z ↦ ENNReal.ofReal (hwJointPDFReal p z.1 z.2)

/-- Definitional expansion of `hwJointMeasure`. -/
theorem hwJointMeasure_def (p : HWParams) :
    hwJointMeasure p =
      (volume.prod volume).withDensity fun z ↦ ENNReal.ofReal (hwJointPDFReal p z.1 z.2) :=
  rfl

/-- The first marginal of `hwJointMeasure p` equals `hwMarginalMeasure p`. -/
theorem hwJointMeasure_fst (p : HWParams) : (hwJointMeasure p).fst = hwMarginalMeasure p := by
  ext s hs
  have hpre : (Prod.fst ⁻¹' s : Set (ℝ × ℝ)) = s ×ˢ Set.univ := by ext z; simp
  rw [Measure.fst_apply hs, hpre, hwJointMeasure_def, hwMarginalMeasure_def,
    withDensity_apply _ (hs.prod MeasurableSet.univ), withDensity_apply _ hs]
  have hmeas : Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal (hwJointPDFReal p z.1 z.2) :=
    ENNReal.measurable_ofReal.comp (measurable_hwJointPDFReal p)
  rw [setLIntegral_prod _ hmeas.aemeasurable]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  have hinner :
      ∫⁻ y : ℝ, ENNReal.ofReal (hwJointPDFReal p x y) = ENNReal.ofReal (hwMarginalPDFReal p x) := by
    simp only [hwJointPDFReal_eq_mul, ENNReal.ofReal_mul (hwMarginalPDFReal_nonneg p x)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_condPDF_univ p x, mul_one]
  simpa using hinner

/-- `hwJointMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_hwJointMeasure (p : HWParams) :
    IsProbabilityMeasure (hwJointMeasure p) := by
  have : IsProbabilityMeasure (hwMarginalMeasure p) := isProbabilityMeasure_hwMarginalMeasure p
  constructor
  have hfst : (hwJointMeasure p).fst Set.univ = (hwMarginalMeasure p) Set.univ := by
    rw [hwJointMeasure_fst p]
  rw [Measure.fst_apply MeasurableSet.univ, Set.preimage_univ] at hfst
  exact hfst.trans measure_univ

/-- Joint tail probability `P(X > x₀, Y > y)` for `0 ≤ x₀` and `0 < y`. -/
theorem hwJointMeasure_real_Ioi_prod_Ioi (p : HWParams) {x₀ y : ℝ} (hx₀ : 0 ≤ x₀) (hy : 0 < y) :
    (hwJointMeasure p).real (Set.Ioi x₀ ×ˢ Set.Ioi y) =
      ∫ x in Set.Ioi x₀, hwCondSurvival p x y * hwMarginalPDFReal p x := by
  have hmeas : Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal (hwJointPDFReal p z.1 z.2) :=
    ENNReal.measurable_ofReal.comp (measurable_hwJointPDFReal p)
  have hsub_pos : Set.Ioi x₀ ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hx₀
  have hlint : (hwJointMeasure p) (Set.Ioi x₀ ×ˢ Set.Ioi y) =
      ∫⁻ x in Set.Ioi x₀, ENNReal.ofReal (hwCondSurvival p x y * hwMarginalPDFReal p x) := by
    rw [hwJointMeasure_def, withDensity_apply _ (measurableSet_Ioi.prod measurableSet_Ioi),
      setLIntegral_prod _ hmeas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := hsub_pos hx
    simp only [hwJointPDFReal_eq_mul,
      ENNReal.ofReal_mul ((hwMarginalPDFReal_pos_iff p).mpr hx_pos).le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_condPDF_Ioi p x hy,
      mul_comm (ENNReal.ofReal (hwMarginalPDFReal p x)),
      ENNReal.ofReal_mul (hwCondSurvival_nonneg p x y)]
  have hint_prod : Integrable (fun x ↦ hwCondSurvival p x y * hwMarginalPDFReal p x) volume := by
    refine (integrable_hwMarginalPDFReal p).bdd_mul (c := 1) ?_ (ae_of_all _ fun x ↦ ?_)
    · refine (measurable_const.mul
        (TauCeti.Real.continuous_erfc.measurable.comp ?_)).aestronglyMeasurable
      have hmu : Measurable (hwMu p) :=
        measurable_const.add (measurable_const.mul (measurable_id.pow_const p.μ₂))
      have hsig : Measurable (hwSigma p) :=
        (measurable_const.add (measurable_const.mul
          (measurable_const.mul measurable_id).exp)).sqrt
      exact (measurable_const.sub hmu).div (measurable_const.mul hsig)
    · rw [Real.norm_of_nonneg (hwCondSurvival_nonneg p x y)]
      exact hwCondSurvival_le_one p x y
  rw [measureReal_def, hlint,
    ← ofReal_integral_eq_lintegral_ofReal hint_prod.integrableOn
      (ae_of_all _ fun x ↦ mul_nonneg (hwCondSurvival_nonneg p x y) (hwMarginalPDFReal_nonneg p x)),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦
      mul_nonneg (hwCondSurvival_nonneg p x y) (hwMarginalPDFReal_nonneg p x))]

/-- Marginal survival probability `P(Y > y)` (`Eq. \ref{WLN_integral1}`,
`paper3_extremes.tex:430`) for `0 < y`. -/
theorem hwJointMeasure_snd_real_Ioi (p : HWParams) {y : ℝ} (hy : 0 < y) :
    (hwJointMeasure p).snd.real (Set.Ioi y) =
      ∫ x in Set.Ioi (0 : ℝ), hwCondSurvival p x y * hwMarginalPDFReal p x := by
  have : IsProbabilityMeasure (hwJointMeasure p) := isProbabilityMeasure_hwJointMeasure p
  have hpre : (Prod.snd ⁻¹' Set.Ioi y : Set (ℝ × ℝ)) = Set.univ ×ˢ Set.Ioi y := by ext z; simp
  rw [← hwJointMeasure_real_Ioi_prod_Ioi p le_rfl hy, measureReal_def,
    Measure.snd_apply measurableSet_Ioi, hpre, measureReal_def]
  congr 1
  have huniv : (Set.univ : Set ℝ) ×ˢ Set.Ioi y =
      (Set.Iic (0 : ℝ) ×ˢ Set.Ioi y) ∪ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi y) := by
    rw [← Set.union_prod, Set.Iic_union_Ioi]
  have hdisj : Disjoint (Set.Iic (0 : ℝ) ×ˢ Set.Ioi y) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi y) :=
    Set.disjoint_prod.mpr (Or.inl (Set.Iic_disjoint_Ioi le_rfl))
  have hnull : (hwJointMeasure p) (Set.Iic (0 : ℝ) ×ˢ Set.Ioi y) = 0 := by
    rw [hwJointMeasure_def, withDensity_apply _ (measurableSet_Iic.prod measurableSet_Ioi)]
    exact setLIntegral_eq_zero (measurableSet_Iic.prod measurableSet_Ioi) fun z hz ↦ by
      simp [hwJointPDFReal_of_nonpos_aux p hz.1]
  rw [huniv, measure_union hdisj (measurableSet_Ioi.prod measurableSet_Ioi), hnull, zero_add]
where
  hwJointPDFReal_of_nonpos_aux (p : HWParams) {x : ℝ} (hx : x ≤ 0) (y' : ℝ) :
      hwJointPDFReal p x y' = 0 := by
    rw [hwJointPDFReal_def]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_lt.mpr hx)

/-! ### Two-mode structure and upper bound (`Eqs. \ref{gy}`, `\ref{upperboundExample}`) -/

/-- Integrand `g_y(x) = \overline{\Phi}((\log y - \mu(x)) / \sigma(x)) f_X(x)`
(`Eq. \ref{gy}`, `paper3_extremes.tex:434`). -/
@[expose] noncomputable def hwIntegrand (p : HWParams) (y x : ℝ) : ℝ :=
  hwCondSurvival p x y * hwMarginalPDFReal p x

/-- Definitional expansion of `hwIntegrand`. -/
theorem hwIntegrand_def (p : HWParams) (y x : ℝ) :
    hwIntegrand p y x = hwCondSurvival p x y * hwMarginalPDFReal p x :=
  rfl

/-- `hwIntegrand p y x` is everywhere nonnegative. -/
theorem hwIntegrand_nonneg (p : HWParams) (y x : ℝ) : 0 ≤ hwIntegrand p y x :=
  mul_nonneg (hwCondSurvival_nonneg p x y) (hwMarginalPDFReal_nonneg p x)

/-- `hwIntegrand p y x` is strictly positive whenever `0 < x`. -/
theorem hwIntegrand_pos (p : HWParams) (y : ℝ) {x : ℝ} (hx : 0 < x) : 0 < hwIntegrand p y x :=
  mul_pos (hwCondSurvival_pos p x y) ((hwMarginalPDFReal_pos_iff p).mpr hx)

/-- Small-`x` local mode approximation `x_y^*` of `g_y` (`paper3_extremes.tex:448`). -/
@[expose] noncomputable def hwModeSmall (p : HWParams) (y : ℝ) : ℝ :=
  ((p.σ₁ * p.σ₂ * Real.log y) / (2 * p.μ₁ * p.μ₂ * (p.σ₀ + p.σ₁))) ^ (-(1 : ℝ) / (1 - p.μ₂))

/-- Definitional expansion of `hwModeSmall`. -/
theorem hwModeSmall_def (p : HWParams) (y : ℝ) :
    hwModeSmall p y =
      ((p.σ₁ * p.σ₂ * Real.log y) / (2 * p.μ₁ * p.μ₂ * (p.σ₀ + p.σ₁))) ^
        (-(1 : ℝ) / (1 - p.μ₂)) :=
  rfl

/-- `hwModeSmall p y` is strictly positive whenever `1 < y`. -/
theorem hwModeSmall_pos (p : HWParams) {y : ℝ} (hy : 1 < y) : 0 < hwModeSmall p y := by
  rw [hwModeSmall_def]
  refine Real.rpow_pos_of_pos (div_pos ?_ ?_) _
  · exact mul_pos (mul_pos p.hσ₁ p.hσ₂) (Real.log_pos hy)
  · exact mul_pos (mul_pos (mul_pos two_pos p.hμ₁) p.hμ₂_pos) (add_pos p.hσ₀ p.hσ₁)

/-- Large-`x` local mode approximation `x_y^{**}` of `g_y` (`paper3_extremes.tex:448`). -/
@[expose] noncomputable def hwModeLarge (p : HWParams) (y : ℝ) : ℝ :=
  ((p.lam ^ p.k * p.μ₁ * p.μ₂ * Real.log y) / (p.k * p.σ₀)) ^ ((1 : ℝ) / (p.k - p.μ₂))

/-- Definitional expansion of `hwModeLarge`. -/
theorem hwModeLarge_def (p : HWParams) (y : ℝ) :
    hwModeLarge p y =
      ((p.lam ^ p.k * p.μ₁ * p.μ₂ * Real.log y) / (p.k * p.σ₀)) ^ ((1 : ℝ) / (p.k - p.μ₂)) :=
  rfl

/-- `hwModeLarge p y` is strictly positive whenever `1 < y`. -/
theorem hwModeLarge_pos (p : HWParams) {y : ℝ} (hy : 1 < y) : 0 < hwModeLarge p y := by
  rw [hwModeLarge_def]
  refine Real.rpow_pos_of_pos (div_pos ?_ ?_) _
  · exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos p.hlam p.k) p.hμ₁) p.hμ₂_pos)
      (Real.log_pos hy)
  · exact mul_pos p.hk p.hσ₀

/-- Piecewise upper bound on `g_y(x)` (`Eq. \ref{upperboundExample}`, `paper3_extremes.tex:459`). -/
theorem hwIntegrand_le_piecewise_upper (p : HWParams) {y M : ℝ} (hy : 0 < y) (hM : 0 < M)
    (hmax : ∀ x ∈ Set.Icc 0 M, hwIntegrand p y x ≤ hwIntegrand p y (hwModeSmall p y))
    (x : ℝ) (hx : 0 < x) :
    hwIntegrand p y x ≤
      Set.indicator (Set.Icc 0 M) (fun _ ↦ hwIntegrand p y (hwModeSmall p y)) x +
        Set.indicator (Set.Ioi M) (hwMarginalPDFReal p) x := by
  have hy_pos : 0 < y := hy
  by_cases hxM : x ≤ M
  · have hx_mem : x ∈ Set.Icc 0 M := ⟨hx.le, hxM⟩
    have hx_not_mem : x ∉ Set.Ioi M := not_lt.mpr hxM
    rw [Set.indicator_of_mem hx_mem, Set.indicator_of_notMem hx_not_mem, add_zero]
    exact hmax x hx_mem
  · have hx_gt : M < x := not_le.mp hxM
    have hx_not_mem : x ∉ Set.Icc 0 M := fun h ↦ hxM h.2
    rw [Set.indicator_of_notMem hx_not_mem, Set.indicator_of_mem hx_gt, zero_add,
      hwIntegrand_def]
    calc
      hwCondSurvival p x y * hwMarginalPDFReal p x ≤ 1 * hwMarginalPDFReal p x :=
        mul_le_mul_of_nonneg_right (hwCondSurvival_le_one p x y)
          ((hwMarginalPDFReal_pos_iff p).mpr (hM.trans hx_gt)).le
      _ = hwMarginalPDFReal p x := one_mul _

private lemma integrable_gaussianKernel_aux :
    Integrable (fun t : ℝ ↦ 2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) volume := by
  have h1 : Integrable (fun t : ℝ ↦ Real.exp (-1 * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq zero_lt_one
  have h2 : (fun t : ℝ ↦ 2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) =
      fun t : ℝ ↦ (2 / Real.sqrt Real.pi) * Real.exp (-1 * t ^ 2) := by
    funext t; ring_nf
  rw [h2]
  exact h1.const_mul _

private lemma erfc_eq_setIntegral_Ioi (x : ℝ) :
    TauCeti.Real.erfc x = ∫ t in Set.Ioi x, (2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) := by
  have hderiv : ∀ t ∈ Set.Ici x,
      HasDerivAt (fun z ↦ -TauCeti.Real.erfc z)
        (2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) t := by
    intro t _
    exact (TauCeti.Real.hasDerivAt_erfc t).neg.congr_deriv (by simp)
  have hlim : Filter.Tendsto (fun z ↦ -TauCeti.Real.erfc z) Filter.atTop (𝓝 0) := by
    simpa using TauCeti.Real.tendsto_erfc_atTop.neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv integrable_gaussianKernel_aux.integrableOn
    hlim, zero_sub, neg_neg]

private lemma erfc_ge_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    2 / Real.sqrt Real.pi * Real.exp (-(x + 1) ^ 2) ≤ TauCeti.Real.erfc x := by
  rw [erfc_eq_setIntegral_Ioi x]
  have hint := integrable_gaussianKernel_aux.integrableOn (s := Set.Ioi x)
  have hsub : Set.Ioc x (x + 1) ⊆ Set.Ioi x := Set.Ioc_subset_Ioi_self
  have hmono_int :
      ∫ t in Set.Ioc x (x + 1), (2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) ≤
        ∫ t in Set.Ioi x, (2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) :=
    setIntegral_mono_set hint (ae_of_all _ fun t ↦ by positivity) hsub.eventuallySubset
  have hconst :
      2 / Real.sqrt Real.pi * Real.exp (-(x + 1) ^ 2) ≤
        ∫ t in Set.Ioc x (x + 1), (2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) := by
    have h1 :
        ∫ _t in Set.Ioc x (x + 1), (2 / Real.sqrt Real.pi * Real.exp (-(x + 1) ^ 2)) ≤
          ∫ t in Set.Ioc x (x + 1), (2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
        measurableSet_Ioc fun t ht ↦ ?_
      have ht_sq : t ^ 2 ≤ (x + 1) ^ 2 := by nlinarith [ht.1, ht.2]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    simpa [sub_self] using h1
  exact hconst.trans hmono_int

private lemma erfc_le_exp_neg_sq {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.Real.erfc x ≤ Real.exp (-x ^ 2) := by
  have hint_pos := integrable_gaussianKernel_aux.integrableOn (s := Set.Ioi (0 : ℝ))
  have hshift :
      ∫ t in Set.Ioi x, (2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) =
        ∫ u in Set.Ioi (0 : ℝ), (2 / Real.sqrt Real.pi * Real.exp (-(u + x) ^ 2)) := by
    have hind : (Set.Ioi x).indicator (fun t ↦ 2 / Real.sqrt Real.pi * Real.exp (-t ^ 2)) =
        fun t ↦ (Set.Ioi (0 : ℝ)).indicator
          (fun u ↦ 2 / Real.sqrt Real.pi * Real.exp (-(u + x) ^ 2)) (t - x) := by
      funext t
      by_cases ht : x < t
      · have ht_mem : t ∈ Set.Ioi x := ht
        have ht0_mem : t - x ∈ Set.Ioi (0 : ℝ) := sub_pos.mpr ht
        simp [Set.indicator_of_mem ht_mem, Set.indicator_of_mem ht0_mem]
      · have ht_not : t ∉ Set.Ioi x := ht
        have ht0_not : t - x ∉ Set.Ioi (0 : ℝ) := fun h ↦ ht (sub_pos.mp h)
        simp [Set.indicator_of_notMem ht_not, Set.indicator_of_notMem ht0_not]
    rw [← integral_indicator measurableSet_Ioi, hind,
      integral_sub_right_eq_self (fun u ↦ (Set.Ioi (0 : ℝ)).indicator
        (fun w ↦ 2 / Real.sqrt Real.pi * Real.exp (-(w + x) ^ 2)) u) x,
      integral_indicator measurableSet_Ioi]
  have hint_shift :
      IntegrableOn (fun u ↦ 2 / Real.sqrt Real.pi * Real.exp (-(u + x) ^ 2))
        (Set.Ioi (0 : ℝ)) volume := by
    refine hint_pos.mono' ?_ ?_
    · exact (measurable_const.mul
        ((measurable_id.add_const x).pow_const 2).neg.exp).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : u ^ 2 ≤ (u + x) ^ 2 := by nlinarith [hu.out]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  rw [erfc_eq_setIntegral_Ioi x, hshift]
  have hdom :
      ∫ u in Set.Ioi (0 : ℝ), (2 / Real.sqrt Real.pi * Real.exp (-(u + x) ^ 2)) ≤
        ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-x ^ 2) * (2 / Real.sqrt Real.pi * Real.exp (-u ^ 2)) := by
    refine setIntegral_mono_on hint_shift (hint_pos.const_mul _)
      measurableSet_Ioi fun u hu ↦ ?_
    have hsq : x ^ 2 + u ^ 2 ≤ (u + x) ^ 2 := by nlinarith [hu.out]
    calc
      2 / Real.sqrt Real.pi * Real.exp (-(u + x) ^ 2) ≤
          2 / Real.sqrt Real.pi * Real.exp (-(x ^ 2 + u ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = Real.exp (-x ^ 2) * (2 / Real.sqrt Real.pi * Real.exp (-u ^ 2)) := by
        rw [neg_add, Real.exp_add]; ring
  have hzero := erfc_eq_setIntegral_Ioi 0
  rw [TauCeti.Real.erfc_zero] at hzero
  conv_rhs at hdom => rw [integral_const_mul, ← hzero, mul_one]
  exact hdom

private lemma log_hwMarginalPDF_modeSmall_lower (p : HWParams) {c₁ a₁ : ℝ}
    (hc₁ : 0 < c₁) (ha₁ : 0 < a₁) :
    ∃ K_ln : ℝ, ∀ L : ℝ, 1 ≤ L → c₁ * L ^ (-a₁) ≤ p.u →
      -K_ln * L ≤ Real.log (hwMarginalPDFReal p (c₁ * L ^ (-a₁))) := by
  let K_ln : ℝ := |Real.log (c₁ * Real.sqrt (2 * Real.pi) * p.α)| +
    (2 * (Real.log c₁ - p.θ) ^ 2 + 8 * a₁ ^ 2) / (2 * p.α ^ 2)
  refine ⟨K_ln, fun L hL1 hxu ↦ ?_⟩
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  set x₁ : ℝ := c₁ * L ^ (-a₁)
  have hx₁_pos : 0 < x₁ := mul_pos hc₁ (Real.rpow_pos_of_pos hL_pos _)
  let vα : ℝ≥0 := ⟨p.α ^ 2, sq_nonneg p.α⟩
  have hvα : (vα : ℝ) = p.α ^ 2 := rfl
  rw [hwMarginalPDFReal_of_mem_Ioc p ⟨hx₁_pos, hxu⟩]
  change -K_ln * L ≤ Real.log (TauCeti.Probability.logNormalPDFReal p.θ vα x₁)
  rw [TauCeti.Probability.logNormalPDFReal_of_pos hx₁_pos p.θ vα, hvα]
  have hsqrt_v : √(2 * Real.pi * p.α ^ 2) = Real.sqrt (2 * Real.pi) * p.α := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq p.hα.le]
  rw [hsqrt_v, Real.log_mul (inv_ne_zero (mul_pos hx₁_pos
    (mul_pos (Real.sqrt_pos.mpr (by positivity)) p.hα)).ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_exp]
  have hlog_x₁ : Real.log x₁ = Real.log c₁ - a₁ * Real.log L := by
    dsimp only [x₁]
    rw [Real.log_mul hc₁.ne' (Real.rpow_pos_of_pos hL_pos _).ne', Real.log_rpow hL_pos]
    ring
  have hlogL_nonneg : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlogL_sq : (Real.log L) ^ 2 ≤ 4 * L := by
    have hsq_eq : Real.log L = 2 * Real.log (Real.sqrt L) := by
      have h1 : Real.log (Real.sqrt L ^ 2) = Real.log L := by rw [Real.sq_sqrt hL_pos.le]
      rw [← h1, Real.log_pow]
      norm_num
    have hle : Real.log (Real.sqrt L) ≤ Real.sqrt L := by
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)]
    calc
      (Real.log L) ^ 2 = (2 * Real.log (Real.sqrt L)) ^ 2 := by rw [hsq_eq]
      _ ≤ (2 * Real.sqrt L) ^ 2 := by nlinarith
      _ = 4 * Real.sqrt L ^ 2 := by ring
      _ = 4 * L := by rw [Real.sq_sqrt hL_pos.le]
  have hquad_le : (Real.log x₁ - p.θ) ^ 2 ≤
      (2 * (Real.log c₁ - p.θ) ^ 2 + 8 * a₁ ^ 2) * L := by
    have h1 : (Real.log x₁ - p.θ) ^ 2 ≤
        2 * (Real.log c₁ - p.θ) ^ 2 + 2 * a₁ ^ 2 * (Real.log L) ^ 2 := by
      rw [hlog_x₁]
      nlinarith [sq_nonneg ((Real.log c₁ - p.θ) + a₁ * Real.log L)]
    have h2 : (Real.log c₁ - p.θ) ^ 2 ≤ (Real.log c₁ - p.θ) ^ 2 * L :=
      le_mul_of_one_le_right (sq_nonneg _) hL1
    nlinarith [sq_nonneg a₁]
  have hfirst_ge : -|Real.log (c₁ * Real.sqrt (2 * Real.pi) * p.α)| * L ≤
      -Real.log (x₁ * (Real.sqrt (2 * Real.pi) * p.α)) := by
    have hmul_eq : x₁ * (Real.sqrt (2 * Real.pi) * p.α) =
        (c₁ * Real.sqrt (2 * Real.pi) * p.α) * L ^ (-a₁) := by
      dsimp only [x₁]; ring
    have hconst_pos : 0 < c₁ * Real.sqrt (2 * Real.pi) * p.α :=
      mul_pos (mul_pos hc₁ (Real.sqrt_pos.mpr (by positivity))) p.hα
    rw [hmul_eq, Real.log_mul hconst_pos.ne' (Real.rpow_pos_of_pos hL_pos _).ne',
      Real.log_rpow hL_pos]
    have h1 : -|Real.log (c₁ * Real.sqrt (2 * Real.pi) * p.α)| * L ≤
        -|Real.log (c₁ * Real.sqrt (2 * Real.pi) * p.α)| := by
      nlinarith [abs_nonneg (Real.log (c₁ * Real.sqrt (2 * Real.pi) * p.α))]
    have h2 : -|Real.log (c₁ * Real.sqrt (2 * Real.pi) * p.α)| ≤
        -Real.log (c₁ * Real.sqrt (2 * Real.pi) * p.α) :=
      neg_le_neg (le_abs_self _)
    have h3 : 0 ≤ -(-a₁ * Real.log L) := by nlinarith
    linarith
  have hdiv_le : -((2 * (Real.log c₁ - p.θ) ^ 2 + 8 * a₁ ^ 2) / (2 * p.α ^ 2)) * L ≤
      -(Real.log x₁ - p.θ) ^ 2 / (2 * p.α ^ 2) := by
    have hden : 0 < 2 * p.α ^ 2 := mul_pos two_pos (sq_pos_of_pos p.hα)
    rw [neg_div]
    have hdiv := div_le_div_of_nonneg_right hquad_le hden.le
    have hmul_div :
        ((2 * (Real.log c₁ - p.θ) ^ 2 + 8 * a₁ ^ 2) * L) / (2 * p.α ^ 2) =
          ((2 * (Real.log c₁ - p.θ) ^ 2 + 8 * a₁ ^ 2) / (2 * p.α ^ 2)) * L := by ring
    linarith
  dsimp only [K_ln]
  rw [neg_add_rev, add_mul]
  linarith

private lemma log_hwCondSurvival_modeSmall_lower (p : HWParams) {c₁ a₁ : ℝ}
    (hc₁ : 0 < c₁) (ha₁ : 1 < a₁) :
    ∃ K_s : ℝ, ∀ L : ℝ, 1 ≤ L →
      p.σ₁ * p.σ₂ * (c₁ * L ^ (-a₁)) ≤ (p.σ₀ + p.σ₁) / 2 →
      |p.μ₀| + p.μ₁ * (c₁ * L ^ (-a₁)) ^ p.μ₂ ≤ L →
      -(L ^ 2 / (2 * (p.σ₀ + p.σ₁))) - K_s * L ≤
        Real.log (hwCondSurvival p (c₁ * L ^ (-a₁)) (Real.exp L)) := by
  let S : ℝ := p.σ₀ + p.σ₁
  have hS_pos : 0 < S := add_pos p.hσ₀ p.hσ₁
  let D : ℝ := p.σ₁ * p.σ₂
  have hD_pos : 0 < D := mul_pos p.hσ₁ p.hσ₂
  let M₀ : ℝ := |p.μ₀|
  let K_z : ℝ := 4 / Real.sqrt (2 * p.σ₀) + 1
  let K_sq : ℝ := (2 * M₀ + M₀ ^ 2) / (2 * S) +
    (D * c₁ * (1 + 2 * M₀ + M₀ ^ 2)) / S ^ 2
  refine ⟨Real.log Real.pi + K_z + K_sq, fun L hL1 hDx hmuL ↦ ?_⟩
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  set x₁ : ℝ := c₁ * L ^ (-a₁)
  have hx₁_pos : 0 < x₁ := mul_pos hc₁ (Real.rpow_pos_of_pos hL_pos _)
  set z₁ : ℝ := (L - hwMu p x₁) / (Real.sqrt 2 * hwSigma p x₁)
  have hmu_ge : -M₀ ≤ hwMu p x₁ := by
    rw [hwMu_def]
    have h1 : -M₀ ≤ p.μ₀ := neg_abs_le p.μ₀
    have h2 : 0 ≤ p.μ₁ * x₁ ^ p.μ₂ :=
      mul_nonneg p.hμ₁.le (Real.rpow_nonneg hx₁_pos.le _)
    linarith
  have hmu_le : hwMu p x₁ ≤ L := by
    rw [hwMu_def]
    exact (add_le_add_left (le_abs_self p.μ₀) _).trans hmuL
  have hz₁_nonneg : 0 ≤ z₁ :=
    div_nonneg (sub_nonneg.mpr hmu_le)
      (mul_nonneg (Real.sqrt_nonneg 2) (hwSigma_pos p x₁).le)
  have hz₁_le : z₁ ≤ 2 / Real.sqrt (2 * p.σ₀) * L := by
    have hsig_ge : Real.sqrt (2 * p.σ₀) ≤ Real.sqrt 2 * hwSigma p x₁ := by
      rw [hwSigma_def, ← Real.sqrt_mul zero_le_two,
        Real.sqrt_le_sqrt_iff (mul_nonneg zero_le_two (hwSigmaSq_pos p x₁).le), hwSigmaSq_def]
      linarith [mul_pos p.hσ₁ (Real.exp_pos (-p.σ₂ * x₁))]
    have hnum_le : L - hwMu p x₁ ≤ 2 * L := by
      have : M₀ ≤ L := (le_add_of_nonneg_right
        (mul_nonneg p.hμ₁.le (Real.rpow_nonneg hx₁_pos.le _))).trans hmuL
      linarith
    calc
      z₁ = (L - hwMu p x₁) / (Real.sqrt 2 * hwSigma p x₁) := rfl
      _ ≤ (2 * L) / Real.sqrt (2 * p.σ₀) :=
        div_le_div₀ (mul_nonneg zero_le_two hL_pos.le) hnum_le
          (Real.sqrt_pos.mpr (mul_pos two_pos p.hσ₀)) hsig_ge
      _ = 2 / Real.sqrt (2 * p.σ₀) * L := by ring
  have hz₁_sq_le : z₁ ^ 2 ≤ L ^ 2 / (2 * S) + K_sq * L := by
    have hnum_sq : (L - hwMu p x₁) ^ 2 ≤ L ^ 2 + (2 * M₀ + M₀ ^ 2) * L := by
      have h1 : L - hwMu p x₁ ≤ L + M₀ := by linarith
      have h2 : (L - hwMu p x₁) ^ 2 ≤ (L + M₀) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (sub_nonneg.mpr hmu_le),
          abs_of_nonneg (add_nonneg hL_pos.le (abs_nonneg p.μ₀))]; exact h1)
      have h3 : M₀ ^ 2 ≤ M₀ ^ 2 * L := le_mul_of_one_le_right (sq_nonneg M₀) hL1
      nlinarith
    have hsig_sq_ge : S - D * x₁ ≤ hwSigmaSq p x₁ := by
      rw [hwSigmaSq_def]
      have hexp := Real.add_one_le_exp (-p.σ₂ * x₁)
      nlinarith [p.hσ₁]
    have hSD_pos : 0 < S - D * x₁ := by linarith
    have hden_eq : (Real.sqrt 2 * hwSigma p x₁) ^ 2 = 2 * hwSigmaSq p x₁ := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, hwSigma_def,
        Real.sq_sqrt (hwSigmaSq_pos p x₁).le]
    have hinv_le : 1 / (S - D * x₁) ≤ 1 / S + (2 * D / S ^ 2) * x₁ := by
      rw [div_le_iff₀ hSD_pos]
      have hmul : (1 / S + 2 * D / S ^ 2 * x₁) * (S - D * x₁) =
          1 + (D * x₁ * (S - 2 * D * x₁)) / S ^ 2 := by
        field_simp [hS_pos.ne']
        ring
      rw [hmul]
      have hnonneg : 0 ≤ D * x₁ * (S - 2 * D * x₁) / S ^ 2 :=
        div_nonneg (mul_nonneg (mul_nonneg hD_pos.le hx₁_pos.le) (by linarith)) (sq_nonneg S)
      linarith
    have hL2x₁ : L ^ 2 * x₁ ≤ c₁ * L := by
      have hpow : L ^ 2 * L ^ (-a₁) ≤ L := by
        calc
          L ^ 2 * L ^ (-a₁) = L ^ ((2 : ℝ) + (-a₁)) := by
            rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL_pos]
            norm_num
          _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          _ = L := Real.rpow_one L
      calc
        L ^ 2 * x₁ = c₁ * (L ^ 2 * L ^ (-a₁)) := by dsimp only [x₁]; ring
        _ ≤ c₁ * L := mul_le_mul_of_nonneg_left hpow hc₁.le
    have hLx₁ : L * x₁ ≤ c₁ * L := by
      have hpow : L ^ (-a₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
      calc
        L * x₁ = c₁ * (L * L ^ (-a₁)) := by dsimp only [x₁]; ring
        _ ≤ c₁ * (L * 1) := by gcongr
        _ = c₁ * L := by ring
    have hterm_le :
        (D / S ^ 2) * (L ^ 2 * x₁ + (2 * M₀ + M₀ ^ 2) * (L * x₁)) ≤
          (D / S ^ 2) * (c₁ * L + (2 * M₀ + M₀ ^ 2) * (c₁ * L)) := by
      gcongr
    have hquad_nonneg : 0 ≤ L ^ 2 + (2 * M₀ + M₀ ^ 2) * L :=
      add_nonneg (sq_nonneg L)
        (mul_nonneg (add_nonneg (mul_nonneg zero_le_two (abs_nonneg p.μ₀)) (sq_nonneg M₀))
          hL_pos.le)
    calc
      z₁ ^ 2 = (L - hwMu p x₁) ^ 2 / (2 * hwSigmaSq p x₁) := by
        rw [div_pow, hden_eq]
      _ ≤ (L ^ 2 + (2 * M₀ + M₀ ^ 2) * L) / (2 * (S - D * x₁)) :=
        div_le_div₀ hquad_nonneg hnum_sq (mul_pos two_pos hSD_pos) (by linarith)
      _ = (1 / 2) * (L ^ 2 + (2 * M₀ + M₀ ^ 2) * L) * (1 / (S - D * x₁)) := by
        field_simp [hSD_pos.ne']
      _ ≤ (1 / 2) * (L ^ 2 + (2 * M₀ + M₀ ^ 2) * L) * (1 / S + (2 * D / S ^ 2) * x₁) :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = L ^ 2 / (2 * S) + (2 * M₀ + M₀ ^ 2) / (2 * S) * L +
          (D / S ^ 2) * (L ^ 2 * x₁ + (2 * M₀ + M₀ ^ 2) * (L * x₁)) := by ring_nf
      _ ≤ L ^ 2 / (2 * S) + (2 * M₀ + M₀ ^ 2) / (2 * S) * L +
          (D / S ^ 2) * (c₁ * L + (2 * M₀ + M₀ ^ 2) * (c₁ * L)) :=
        add_le_add_right hterm_le (L ^ 2 / (2 * S) + (2 * M₀ + M₀ ^ 2) / (2 * S) * L)
      _ = L ^ 2 / (2 * S) + K_sq * L := by
        dsimp only [K_sq]; ring
  have herfc := erfc_ge_of_nonneg hz₁_nonneg
  have hsurv_ge : (Real.sqrt Real.pi)⁻¹ * Real.exp (-(z₁ + 1) ^ 2) ≤
      hwCondSurvival p x₁ (Real.exp L) := by
    rw [hwCondSurvival_def, Real.log_exp]
    change (Real.sqrt Real.pi)⁻¹ * Real.exp (-(z₁ + 1) ^ 2) ≤
      (1 / 2) * TauCeti.Real.erfc z₁
    calc
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-(z₁ + 1) ^ 2) =
          (1 / 2) * (2 / Real.sqrt Real.pi * Real.exp (-(z₁ + 1) ^ 2)) := by ring
      _ ≤ (1 / 2) * TauCeti.Real.erfc z₁ :=
        mul_le_mul_of_nonneg_left herfc (by norm_num)
  have hlog_ge := Real.log_le_log
    (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) (Real.exp_pos _)) hsurv_ge
  rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_sqrt Real.pi_pos.le, Real.log_exp] at hlog_ge
  have hlog_pi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.two_le_pi])
  have h2z1 : 2 * z₁ + 1 ≤ K_z * L := by
    dsimp only [K_z]
    rw [add_mul, one_mul]
    have h4 : 2 * (2 / Real.sqrt (2 * p.σ₀) * L) = 4 / Real.sqrt (2 * p.σ₀) * L := by ring
    linarith
  have hmul_sum : (Real.log Real.pi + K_z + K_sq) * L =
      Real.log Real.pi * L + K_z * L + K_sq * L := by ring
  have hpi_le : Real.log Real.pi ≤ Real.log Real.pi * L := le_mul_of_one_le_right hlog_pi hL1
  rw [hmul_sum]
  linarith

private lemma log_hwIntegrand_modeSmall_lower (p : HWParams) :
    ∃ C : ℝ, ∀ᶠ L in Filter.atTop,
      -(L ^ 2 / (2 * (p.σ₀ + p.σ₁))) - C * L ≤
        Real.log (hwIntegrand p (Real.exp L) (hwModeSmall p (Real.exp L))) := by
  let a₁ : ℝ := 1 / (1 - p.μ₂)
  have h1m_pos : 0 < 1 - p.μ₂ := by linarith [p.hμ₂_lt]
  have ha₁_gt_one : 1 < a₁ := by
    rw [one_lt_div h1m_pos]
    linarith [p.hμ₂_pos]
  let b₁ : ℝ := (p.σ₁ * p.σ₂) / (2 * p.μ₁ * p.μ₂ * (p.σ₀ + p.σ₁))
  have hb₁_pos : 0 < b₁ :=
    div_pos (mul_pos p.hσ₁ p.hσ₂)
      (mul_pos (mul_pos (mul_pos two_pos p.hμ₁) p.hμ₂_pos) (add_pos p.hσ₀ p.hσ₁))
  let c₁ : ℝ := b₁ ^ (-a₁)
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos hb₁_pos _
  rcases log_hwCondSurvival_modeSmall_lower p hc₁_pos ha₁_gt_one with ⟨K_s, h_surv⟩
  rcases log_hwMarginalPDF_modeSmall_lower p hc₁_pos (zero_lt_one.trans ha₁_gt_one) with
    ⟨K_ln, h_pdf⟩
  have hx₁_tendsto : Filter.Tendsto (fun L : ℝ ↦ c₁ * L ^ (-a₁)) Filter.atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (zero_lt_one.trans ha₁_gt_one))
  have h_ev1 : ∀ᶠ L : ℝ in Filter.atTop, 1 ≤ L := Filter.eventually_ge_atTop 1
  have h_ev2 : ∀ᶠ L : ℝ in Filter.atTop, c₁ * L ^ (-a₁) ≤ p.u :=
    hx₁_tendsto.eventually (Iic_mem_nhds p.hu)
  have h_ev3 : ∀ᶠ L : ℝ in Filter.atTop,
      p.σ₁ * p.σ₂ * (c₁ * L ^ (-a₁)) ≤ (p.σ₀ + p.σ₁) / 2 := by
    have hlim : Filter.Tendsto (fun L : ℝ ↦ p.σ₁ * p.σ₂ * (c₁ * L ^ (-a₁))) Filter.atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hx₁_tendsto
    exact hlim.eventually (Iic_mem_nhds (half_pos (add_pos p.hσ₀ p.hσ₁)))
  have h_ev4 : ∀ᶠ L : ℝ in Filter.atTop,
      |p.μ₀| + p.μ₁ * (c₁ * L ^ (-a₁)) ^ p.μ₂ ≤ L := by
    have hmu_tendsto : Filter.Tendsto
        (fun L : ℝ ↦ |p.μ₀| + p.μ₁ * (c₁ * L ^ (-a₁)) ^ p.μ₂) Filter.atTop
        (𝓝 (|p.μ₀| + p.μ₁ * (0 : ℝ) ^ p.μ₂)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.mul (hx₁_tendsto.rpow_const (Or.inr p.hμ₂_pos.le)))
    have hlt : |p.μ₀| + p.μ₁ * (0 : ℝ) ^ p.μ₂ < |p.μ₀| + 1 := by
      rw [Real.zero_rpow p.hμ₂_pos.ne', mul_zero, add_zero]
      linarith
    filter_upwards [hmu_tendsto.eventually (Iic_mem_nhds hlt),
      Filter.eventually_ge_atTop (|p.μ₀| + 1)] with L hL1 hL2
    exact hL1.trans hL2
  refine ⟨K_s + K_ln, ?_⟩
  filter_upwards [h_ev1, h_ev2, h_ev3, h_ev4] with L hL1 hxu hDx hmuL
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have hx₁_eq : hwModeSmall p (Real.exp L) = c₁ * L ^ (-a₁) := by
    rw [hwModeSmall_def, Real.log_exp]
    have hmul : b₁ * L = (p.σ₁ * p.σ₂ * L) / (2 * p.μ₁ * p.μ₂ * (p.σ₀ + p.σ₁)) := by
      dsimp only [b₁]; ring
    have hexp : -1 / (1 - p.μ₂) = -a₁ := by dsimp only [a₁]; rw [neg_div]
    rw [← hmul, Real.mul_rpow hb₁_pos.le hL_pos.le, hexp]
  set x₁ : ℝ := c₁ * L ^ (-a₁)
  have hx₁_pos : 0 < x₁ := mul_pos hc₁_pos (Real.rpow_pos_of_pos hL_pos _)
  rw [hx₁_eq, hwIntegrand_def,
    Real.log_mul (hwCondSurvival_pos p x₁ (Real.exp L)).ne'
      ((hwMarginalPDFReal_pos_iff p).mpr hx₁_pos).ne']
  have hs1 := h_surv L hL1 hDx hmuL
  have hp1 := h_pdf L hL1 hxu
  have hadd : (K_s + K_ln) * L = K_s * L + K_ln * L := add_mul K_s K_ln L
  linarith

private lemma log_hwIntegrand_modeLarge_upper (p : HWParams) :
    ∃ c_hi C : ℝ, 1 / (2 * (p.σ₀ + p.σ₁)) < c_hi ∧ ∀ᶠ L in Filter.atTop,
      Real.log (hwIntegrand p (Real.exp L) (hwModeLarge p (Real.exp L))) ≤
        -c_hi * L ^ 2 + C * L := by
  have hkm_pos : 0 < p.k - p.μ₂ := by linarith [p.hk_gt, p.hμ₂_pos]
  let a₂ : ℝ := 1 / (p.k - p.μ₂)
  have ha₂_pos : 0 < a₂ := one_div_pos.mpr hkm_pos
  have ha₂_mu : a₂ * p.μ₂ < 1 := by
    dsimp only [a₂]
    rw [one_div_mul_eq_div, div_lt_one hkm_pos]
    linarith [p.hk_gt]
  let b₂ : ℝ := (p.lam ^ p.k * p.μ₁ * p.μ₂) / (p.k * p.σ₀)
  have hb₂_pos : 0 < b₂ :=
    div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos p.hlam p.k) p.hμ₁) p.hμ₂_pos)
      (mul_pos p.hk p.hσ₀)
  let c₂ : ℝ := b₂ ^ a₂
  have hc₂_pos : 0 < c₂ := Real.rpow_pos_of_pos hb₂_pos _
  let r₀ : ℝ := 1 / (2 * (p.σ₀ + p.σ₁))
  let r₁ : ℝ := 1 / (2 * (p.σ₀ + p.σ₁ / 2))
  have hr_lt : r₀ < r₁ := by
    dsimp only [r₀, r₁]
    exact one_div_lt_one_div_of_lt (by linarith [p.hσ₀, p.hσ₁]) (by linarith [p.hσ₁])
  have hcont_r : ContinuousAt (fun t : ℝ ↦ (1 - t) ^ 2 / (2 * (p.σ₀ + p.σ₁ / 2))) 0 :=
    ((continuous_const.sub continuous_id).pow 2).div_const _ |>.continuousAt
  have hr_mem : {t : ℝ | r₀ < (1 - t) ^ 2 / (2 * (p.σ₀ + p.σ₁ / 2))} ∈ 𝓝 (0 : ℝ) :=
    hcont_r.preimage_mem_nhds (Ioi_mem_nhds (by simpa [r₁] using hr_lt))
  rcases Metric.mem_nhds_iff.mp hr_mem with ⟨δ, hδ_pos, hδ_sub⟩
  let ε₁ : ℝ := min (1 / 2) (δ / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (by norm_num) (half_pos hδ_pos)
  have hε₁_le : ε₁ ≤ 1 / 2 := min_le_left _ _
  have hε₁_dist : dist ε₁ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε₁_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  let c_hi : ℝ := (1 - ε₁) ^ 2 / (2 * (p.σ₀ + p.σ₁ / 2))
  have hc_hi_gt : r₀ < c_hi := hδ_sub hε₁_dist
  have hx₂_atTop : Filter.Tendsto (fun L : ℝ ↦ c₂ * L ^ a₂) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc₂_pos (tendsto_rpow_atTop ha₂_pos)
  have h_ev1 : ∀ᶠ L : ℝ in Filter.atTop, 1 ≤ L := Filter.eventually_ge_atTop 1
  have h_ev2 : ∀ᶠ L : ℝ in Filter.atTop, p.u < c₂ * L ^ a₂ :=
    hx₂_atTop.eventually (Filter.eventually_gt_atTop p.u)
  have h_ev3 : ∀ᶠ L : ℝ in Filter.atTop,
      p.σ₁ * Real.exp (-p.σ₂ * (c₂ * L ^ a₂)) ≤ p.σ₁ / 2 := by
    have hexp_tendsto : Filter.Tendsto
        (fun L : ℝ ↦ p.σ₁ * Real.exp (-p.σ₂ * (c₂ * L ^ a₂))) Filter.atTop (𝓝 0) := by
      have hpos_lim := Filter.Tendsto.const_mul_atTop p.hσ₂ hx₂_atTop
      have hneg_lim :
          Filter.Tendsto (fun L : ℝ ↦ -p.σ₂ * (c₂ * L ^ a₂)) Filter.atTop Filter.atBot := by
        have hcomp := Filter.tendsto_neg_atTop_atBot.comp hpos_lim
        simpa [Function.comp_def, neg_mul] using hcomp
      simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg_lim)
    exact hexp_tendsto.eventually (Iic_mem_nhds (half_pos p.hσ₁))
  have h_ev4 : ∀ᶠ L : ℝ in Filter.atTop,
      p.μ₀ + p.μ₁ * (c₂ * L ^ a₂) ^ p.μ₂ ≤ ε₁ * L := by
    have hratio_tendsto : Filter.Tendsto
        (fun L : ℝ ↦ p.μ₀ * L ^ (-1 : ℝ) + (p.μ₁ * c₂ ^ p.μ₂) * L ^ (a₂ * p.μ₂ - 1))
        Filter.atTop (𝓝 0) := by
      have ht1 : Filter.Tendsto (fun L : ℝ ↦ p.μ₀ * L ^ (-1 : ℝ)) Filter.atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop zero_lt_one)
      have ht2 : Filter.Tendsto
          (fun L : ℝ ↦ (p.μ₁ * c₂ ^ p.μ₂) * L ^ (a₂ * p.μ₂ - 1)) Filter.atTop (𝓝 0) := by
        have heq : (fun L : ℝ ↦ (p.μ₁ * c₂ ^ p.μ₂) * L ^ (a₂ * p.μ₂ - 1)) =
            fun L : ℝ ↦ (p.μ₁ * c₂ ^ p.μ₂) * L ^ (-(1 - a₂ * p.μ₂)) := by
          funext L; ring_nf
        rw [heq]
        simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (sub_pos.mpr ha₂_mu))
      simpa using ht1.add ht2
    filter_upwards [hratio_tendsto.eventually (Iic_mem_nhds hε₁_pos), h_ev1] with L hrat hL1
    have hL_pos : 0 < L := zero_lt_one.trans_le hL1
    have hmul_L := mul_le_mul_of_nonneg_right hrat hL_pos.le
    have hpow_eq : (c₂ * L ^ a₂) ^ p.μ₂ = c₂ ^ p.μ₂ * L ^ (a₂ * p.μ₂) := by
      rw [Real.mul_rpow hc₂_pos.le (Real.rpow_nonneg hL_pos.le _),
        ← Real.rpow_mul hL_pos.le]
    have hident :
        (p.μ₀ * L ^ (-1 : ℝ) + (p.μ₁ * c₂ ^ p.μ₂) * L ^ (a₂ * p.μ₂ - 1)) * L =
          p.μ₀ + p.μ₁ * (c₂ * L ^ a₂) ^ p.μ₂ := by
      rw [hpow_eq, add_mul, mul_assoc, ← Real.rpow_add_one hL_pos.ne', neg_add_cancel,
        Real.rpow_zero, mul_one, mul_assoc, ← Real.rpow_add_one hL_pos.ne', sub_add_cancel]
      ring
    linarith
  let A_w : ℝ := (p.k / p.lam) * (c₂ / p.lam) ^ (p.k - 1)
  have hAw_pos : 0 < A_w :=
    mul_pos (div_pos p.hk p.hlam) (Real.rpow_pos_of_pos (div_pos hc₂_pos p.hlam) _)
  let C : ℝ := |Real.log A_w| + |a₂ * (p.k - 1)|
  refine ⟨c_hi, C, hc_hi_gt, ?_⟩
  filter_upwards [h_ev1, h_ev2, h_ev3, h_ev4] with L hL1 hxu hsig hmuL
  have hL_pos : 0 < L := zero_lt_one.trans_le hL1
  have hx₂_eq : hwModeLarge p (Real.exp L) = c₂ * L ^ a₂ := by
    rw [hwModeLarge_def, Real.log_exp]
    have hmul : b₂ * L = (p.lam ^ p.k * p.μ₁ * p.μ₂ * L) / (p.k * p.σ₀) := by
      dsimp only [b₂]; ring
    rw [← hmul, Real.mul_rpow hb₂_pos.le hL_pos.le]
  set x₂ : ℝ := c₂ * L ^ a₂
  have hx₂_pos : 0 < x₂ := p.hu.trans hxu
  set z₂ : ℝ := (L - hwMu p x₂) / (Real.sqrt 2 * hwSigma p x₂)
  have hnum_ge : (1 - ε₁) * L ≤ L - hwMu p x₂ := by
    rw [hwMu_def]; linarith
  have hz₂_nonneg : 0 ≤ z₂ :=
    div_nonneg (le_trans (mul_nonneg (by linarith) hL_pos.le) hnum_ge)
      (mul_nonneg (Real.sqrt_nonneg 2) (hwSigma_pos p x₂).le)
  have hz₂_sq_ge : c_hi * L ^ 2 ≤ z₂ ^ 2 := by
    have hden_eq : (Real.sqrt 2 * hwSigma p x₂) ^ 2 = 2 * hwSigmaSq p x₂ := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, hwSigma_def,
        Real.sq_sqrt (hwSigmaSq_pos p x₂).le]
    have hsig_sq_le : hwSigmaSq p x₂ ≤ p.σ₀ + p.σ₁ / 2 := by
      rw [hwSigmaSq_def]; linarith
    have hnum_sq : ((1 - ε₁) * L) ^ 2 ≤ (L - hwMu p x₂) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg (by linarith) hL_pos.le),
        abs_of_nonneg (le_trans (mul_nonneg (by linarith) hL_pos.le) hnum_ge)]; exact hnum_ge)
    have hden_pos : 0 < 2 * (p.σ₀ + p.σ₁ / 2) := by linarith [p.hσ₀, p.hσ₁]
    calc
      c_hi * L ^ 2 = ((1 - ε₁) * L) ^ 2 / (2 * (p.σ₀ + p.σ₁ / 2)) := by
        dsimp only [c_hi]; ring
      _ ≤ (L - hwMu p x₂) ^ 2 / (2 * hwSigmaSq p x₂) :=
        div_le_div₀ (sq_nonneg _) hnum_sq (mul_pos two_pos (hwSigmaSq_pos p x₂)) (by linarith)
      _ = z₂ ^ 2 := by rw [div_pow, hden_eq]
  have hsurv_le : hwCondSurvival p x₂ (Real.exp L) ≤ Real.exp (-c_hi * L ^ 2) := by
    rw [hwCondSurvival_def, Real.log_exp]
    change (1 / 2) * TauCeti.Real.erfc z₂ ≤ Real.exp (-c_hi * L ^ 2)
    calc
      (1 / 2) * TauCeti.Real.erfc z₂ ≤ 1 * Real.exp (-z₂ ^ 2) :=
        mul_le_mul (by norm_num) (erfc_le_exp_neg_sq hz₂_nonneg)
          (TauCeti.Real.erfc_pos _).le zero_le_one
      _ = Real.exp (-z₂ ^ 2) := one_mul _
      _ ≤ Real.exp (-c_hi * L ^ 2) := Real.exp_le_exp.mpr (by linarith)
  have hpdf_le : hwMarginalPDFReal p x₂ ≤ A_w * Real.exp (|a₂ * (p.k - 1)| * L) := by
    rw [hwMarginalPDFReal_of_gt p hxu,
      TauCeti.Probability.weibullPDFReal_of_pos p.hk p.hlam hx₂_pos]
    have hexp_le : Real.exp (-(x₂ / p.lam) ^ p.k) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (Real.rpow_nonneg (div_nonneg hx₂_pos.le p.hlam.le) _))
    have hpow_eq : (p.k / p.lam) * (x₂ / p.lam) ^ (p.k - 1) =
        A_w * L ^ (a₂ * (p.k - 1)) := by
      have h1 : x₂ / p.lam = (c₂ / p.lam) * L ^ a₂ := by dsimp only [x₂]; ring
      rw [h1, Real.mul_rpow (div_nonneg hc₂_pos.le p.hlam.le) (Real.rpow_nonneg hL_pos.le _),
        ← Real.rpow_mul hL_pos.le]
      dsimp only [A_w]; ring
    have hrpow_le : L ^ (a₂ * (p.k - 1)) ≤ Real.exp (|a₂ * (p.k - 1)| * L) := by
      rw [Real.rpow_def_of_pos hL_pos]
      refine Real.exp_le_exp.mpr ?_
      have hlogL_nonneg : 0 ≤ Real.log L := Real.log_nonneg hL1
      have hlogL_le : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hL_pos]
      calc
        Real.log L * (a₂ * (p.k - 1)) ≤ Real.log L * |a₂ * (p.k - 1)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hlogL_nonneg
        _ ≤ L * |a₂ * (p.k - 1)| :=
          mul_le_mul_of_nonneg_right hlogL_le (abs_nonneg _)
        _ = |a₂ * (p.k - 1)| * L := mul_comm _ _
    have hcoeff_nonneg : 0 ≤ (p.k / p.lam) * (x₂ / p.lam) ^ (p.k - 1) :=
      mul_nonneg (div_pos p.hk p.hlam).le (Real.rpow_nonneg (div_nonneg hx₂_pos.le p.hlam.le) _)
    calc
      (p.k / p.lam) * (x₂ / p.lam) ^ (p.k - 1) * Real.exp (-(x₂ / p.lam) ^ p.k) ≤
          (p.k / p.lam) * (x₂ / p.lam) ^ (p.k - 1) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le hcoeff_nonneg
      _ = A_w * L ^ (a₂ * (p.k - 1)) := by rw [mul_one, hpow_eq]
      _ ≤ A_w * Real.exp (|a₂ * (p.k - 1)| * L) :=
        mul_le_mul_of_nonneg_left hrpow_le hAw_pos.le
  rw [hx₂_eq, hwIntegrand_def]
  have hprod_le : hwCondSurvival p x₂ (Real.exp L) * hwMarginalPDFReal p x₂ ≤
      A_w * Real.exp (-c_hi * L ^ 2 + |a₂ * (p.k - 1)| * L) := by
    calc
      hwCondSurvival p x₂ (Real.exp L) * hwMarginalPDFReal p x₂ ≤
          Real.exp (-c_hi * L ^ 2) * (A_w * Real.exp (|a₂ * (p.k - 1)| * L)) :=
        mul_le_mul hsurv_le hpdf_le (hwMarginalPDFReal_nonneg p x₂) (Real.exp_pos _).le
      _ = A_w * (Real.exp (-c_hi * L ^ 2) * Real.exp (|a₂ * (p.k - 1)| * L)) := by ring
      _ = A_w * Real.exp (-c_hi * L ^ 2 + |a₂ * (p.k - 1)| * L) := by rw [← Real.exp_add]
  have hlog_le := Real.log_le_log
    (mul_pos (hwCondSurvival_pos p x₂ (Real.exp L)) ((hwMarginalPDFReal_pos_iff p).mpr hx₂_pos))
    hprod_le
  rw [Real.log_mul hAw_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog_le
  have hlogAw : Real.log A_w ≤ |Real.log A_w| * L :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hL1)
  dsimp only [C]
  linarith

/-- For sufficiently large `y`, the Haver–Winterstein integrand at the small-`x` mode strictly
exceeds the integrand at the large-`x` mode when `2 * μ₂ < k` (`paper3_extremes.tex:449`). -/
theorem hwIntegrand_modeSmall_gt_modeLarge (p : HWParams) :
    ∀ᶠ y in Filter.atTop,
      hwIntegrand p y (hwModeLarge p y) < hwIntegrand p y (hwModeSmall p y) := by
  rcases log_hwIntegrand_modeSmall_lower p with ⟨C₁, h_small⟩
  rcases log_hwIntegrand_modeLarge_upper p with ⟨c_hi, C₂, hc_hi, h_large⟩
  let δ : ℝ := c_hi - 1 / (2 * (p.σ₀ + p.σ₁))
  have hδ_pos : 0 < δ := sub_pos.mpr hc_hi
  have hquad_atTop :
      Filter.Tendsto (fun L : ℝ ↦ L * (δ * L - (C₁ + C₂))) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    have hM : ∀ᶠ L : ℝ in Filter.atTop, max 1 ((max b 0 + (C₁ + C₂)) / δ) ≤ L :=
      Filter.eventually_ge_atTop _
    filter_upwards [hM] with L hL
    have h1 : 1 ≤ L := (le_max_left _ _).trans hL
    have h2 : (max b 0 + (C₁ + C₂)) / δ ≤ L := (le_max_right _ _).trans hL
    have h3 : max b 0 ≤ δ * L - (C₁ + C₂) := by
      have := (div_le_iff₀' hδ_pos).mp h2
      linarith
    have hb : b ≤ max b 0 := le_max_left b 0
    have hnonneg : 0 ≤ max b 0 := le_max_right b 0
    nlinarith
  have h_ev_L : ∀ᶠ L : ℝ in Filter.atTop,
      hwIntegrand p (Real.exp L) (hwModeLarge p (Real.exp L)) <
        hwIntegrand p (Real.exp L) (hwModeSmall p (Real.exp L)) := by
    filter_upwards [h_small, h_large, Filter.eventually_gt_atTop (0 : ℝ),
      hquad_atTop.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with L hsm hlg hL_pos hq
    have hexp_gt_one : 1 < Real.exp L := Real.one_lt_exp_iff.mpr hL_pos
    have hpos_lg : 0 < hwIntegrand p (Real.exp L) (hwModeLarge p (Real.exp L)) :=
      hwIntegrand_pos p _ (hwModeLarge_pos p hexp_gt_one)
    have hpos_sm : 0 < hwIntegrand p (Real.exp L) (hwModeSmall p (Real.exp L)) :=
      hwIntegrand_pos p _ (hwModeSmall_pos p hexp_gt_one)
    rw [← Real.log_lt_log_iff hpos_lg hpos_sm]
    have hgap : 0 < (c_hi - 1 / (2 * (p.σ₀ + p.σ₁))) * L ^ 2 - (C₁ + C₂) * L := by
      have hmul : L * (δ * L - (C₁ + C₂)) =
          (c_hi - 1 / (2 * (p.σ₀ + p.σ₁))) * L ^ 2 - (C₁ + C₂) * L := by
        dsimp only [δ]; ring
      linarith
    have hdiv_eq : L ^ 2 / (2 * (p.σ₀ + p.σ₁)) = (1 / (2 * (p.σ₀ + p.σ₁))) * L ^ 2 := by ring
    linarith
  filter_upwards [Real.tendsto_log_atTop.eventually h_ev_L,
    Filter.eventually_gt_atTop (0 : ℝ)] with y hy_log hy_pos
  simpa [Real.exp_log hy_pos] using hy_log

end Papers.arxiv_2202_11673
