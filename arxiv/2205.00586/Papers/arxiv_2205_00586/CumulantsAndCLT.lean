module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Nzokem, V. T. Montshiwa, "Fitting
   Generalized Tempered Stable distribution: Fractional Fourier Transform (FRFT) Approach",
   arXiv:2205.00586 (v2), https://arxiv.org/abs/2205.00586. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00586.CumulantsAndMoments

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Gamma.CharFun

/-!
# Generalized Tempered Stable Marginal Scaling, Power Series, and Central Limit Theorem

Formalization under standard Lean axioms of Lévy-process marginal scaling, one-sided Gamma
and generalized binomial series, Bilateral Gamma and Variance-Gamma weak limits, reflection
symmetry and skewness comparisons, power-series expansion of the characteristic exponent,
asymptotic Gaussian convergence of standardized Generalized Tempered Stable (GTS) Lévy processes,
and Table 3 empirical witnesses from Sections 2, 2.1, and 4 of A. H. Nzokem and V. T. Montshiwa,
*Fitting Generalized Tempered Stable distribution: Fractional Fourier Transform (FRFT) Approach*
(`arXiv:2205.00586v2`).

## Main declarations

- **Marginal scaling** (Corollary 2.4): `gtsTimeMeasure_eq_gtsMeasure_scale`,
  `GTSParams.scaleTime`, `GTSParams.timeMeasure_eq_scaleTime_measure`,
  `map_eval_eq_gtsMeasure_of_isLevyProcessInProb`, `hasLaw_eval_gtsMeasure_of_isLevyProcess`,
  `GTSParams.hasLaw_eval_of_isLevyProcess`.
- **Power series, CLT, and Table 3** (Theorem 2.5; Table 3): `hasSum_gtsComplexExp`,
  `hasSum_gtsCharExp`, `gtsCharExp_eq_tsum`, `exists_norm_gtsCharExp_sub_quadratic_le`,
  `tendsto_charFun_gts_standardized`, `tendsto_probabilityMeasure_gts_standardized`,
  `tendstoInDistribution_gtsProcess_standardized`, `tendstoInDistribution_gts_standardized`,
  `tendstoInDistribution_gts_div_sqrt`, `GTSParams.tendstoInDistribution_process_standardized`,
  `witness_symmetricHalf_cumulants_and_kurtosis`, `witness_empiricalFits_variance_and_kurtosis`.
- **One-sided series, Bilateral Gamma weak limit, and skewness/symmetry** (Sections 2 & 2.1):
  `hasSum_oneSidedGTS_gamma_series`, `gamma_div_factorial_mul_pow_eq_genBinom`,
  `hasSum_oneSidedGTS_binomial_series`, `not_summable_gtsCharExp_series_at_two`,
  `not_integrableOn_pos_exp_misprint`, `not_integrable_id_gtsLevyMeasure_zero_lam`,
  `gtsMeasure_zero_zero_eq_bilateralGamma_conv`, `gtsProbMeasure`,
  `tendsto_gtsProbMeasure_bilateralGamma`, `tendsto_gtsProbMeasure_nhds_bilateralGamma`,
  `tendsto_gtsProbMeasure_varianceGamma`, `gtsMeasure_map_neg`, `gtsMeasure_symmetric_of_eq`,
  `gtsSkewness_neg_of_lamNeg_lt_lamPos`, `gtsSkewness_pos_of_lamPos_lt_lamNeg`,
  `erratum_asymmetric_of_lamPos_eq_lamNeg`.

## Source correspondence

- `arXiv:2205.00586v2`, Section 2 (Eq. 2.3) & Section 2.1 (Theorems 2.1--2.5, Eq. 2.10--2.22):
  `gtsMeasure_map_neg`, `gtsMeasure_symmetric_of_eq`, `gtsSkewness_neg_of_lamNeg_lt_lamPos`,
  `gtsSkewness_pos_of_lamPos_lt_lamNeg`, `erratum_asymmetric_of_lamPos_eq_lamNeg`,
  `hasSum_oneSidedGTS_gamma_series`, `gamma_div_factorial_mul_pow_eq_genBinom`,
  `hasSum_oneSidedGTS_binomial_series`, `gtsMeasure_zero_zero_eq_bilateralGamma_conv`,
  `tendsto_gtsProbMeasure_bilateralGamma`, `tendsto_gtsProbMeasure_nhds_bilateralGamma`,
  `tendsto_gtsProbMeasure_varianceGamma`, `not_integrableOn_pos_exp_misprint`,
  `not_integrable_id_gtsLevyMeasure_zero_lam`, `gtsTimeMeasure_eq_gtsMeasure_scale`,
  `map_eval_eq_gtsMeasure_of_isLevyProcessInProb`, `hasLaw_eval_gtsMeasure_of_isLevyProcess`,
  `hasSum_gtsCharExp`, `not_summable_gtsCharExp_series_at_two`, `tendsto_charFun_gts_standardized`,
  `tendstoInDistribution_gtsProcess_standardized`, `tendstoInDistribution_gts_standardized`.
- `arXiv:2205.00586v2`, Section 4, Table 3:
  `witness_symmetricHalf_cumulants_and_kurtosis`, `witness_empiricalFits_variance_and_kurtosis`.

## Formalization notes

- **Convergence radius $|\xi| < \min(\lambda_+, \lambda_-)$ in Eqs. 2.10--2.11, 2.19--2.20, 2.21**:
  diverges outside this disk, witnessed at $\xi = 2$ (`not_summable_gtsCharExp_series_at_two`).
- **Sign misprint $e^{+\lambda_- y}$ in Eq. 2.18 and $\lambda_\pm > 0$**:
  non-integrable for $\xi \neq 0$ (`not_integrableOn_pos_exp_misprint`), and $\lambda_\pm = 0$
  destroys finite first moments (`not_integrable_id_gtsLevyMeasure_zero_lam`).
- **Symmetry in $\lambda_+$ vs. $\lambda_-$ (Section 2, after Eq. 2.3)**: requires $\alpha_+ =
  \alpha_-$, $\beta_+ = \beta_-$, $\mu = 0$ (`erratum_asymmetric_of_lamPos_eq_lamNeg`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2205_00586

section MarginalScaling
private lemma oneSidedGTSMeasure_smul {β α lam t : ℝ} (ht : 0 ≤ t) :
    oneSidedGTSMeasure β (t * α) lam = ENNReal.ofReal t • oneSidedGTSMeasure β α lam := by
  rw [oneSidedGTSMeasure_def, oneSidedGTSMeasure_def,
    ← withDensity_smul (ENNReal.ofReal t) ((measurable_oneSidedGTSDensity β α lam).ennreal_ofReal)]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  by_cases hx : 0 < x
  · by_cases hα : 0 ≤ α
    · rw [oneSidedGTSDensity_of_pos (mul_nonneg ht hα) hx, oneSidedGTSDensity_of_pos hα hx,
        show t * α * Real.exp (-(lam * x)) / x ^ (1 + β) =
          t * (α * Real.exp (-(lam * x)) / x ^ (1 + β)) by ring, ENNReal.ofReal_mul ht]
    · push Not at hα; rcases ht.eq_or_lt with rfl | htp
      · simp [oneSidedGTSDensity_def]
      · simp [oneSidedGTSDensity_def, not_le.mpr hα, not_le.mpr (mul_neg_of_pos_of_neg htp hα)]
  · simp [oneSidedGTSDensity_of_nonpos (not_lt.mp hx)]

private lemma gtsLevyMeasure_smul {βPos βNeg αPos αNeg lamPos lamNeg t : ℝ} (ht : 0 ≤ t) :
    gtsLevyMeasure βPos βNeg (t * αPos) (t * αNeg) lamPos lamNeg =
      ENNReal.ofReal t • gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg := by
  rw [gtsLevyMeasure_eq_add_neg, gtsLevyMeasure_eq_add_neg,
    oneSidedGTSMeasure_smul ht, oneSidedGTSMeasure_smul ht, smul_add,
    Measure.map_smul (ENNReal.ofReal t) measurable_neg.aemeasurable]

private lemma integrable_cexp_sub_one_gtsLevyMeasure {βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (ξ : ℝ) :
    Integrable (fun y : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) - 1)
      (gtsLevyMeasure βPos βNeg αPos αNeg lamPos lamNeg) :=
  integrable_gtsLevyMeasure
    (integrable_cexp_sub_one_oneSidedGTSMeasure_of_re_lt hβPos hαPos hlamPos
      (z := Complex.I * ξ) (by simp [hlamPos]))
    ((integrable_cexp_sub_one_oneSidedGTSMeasure_of_re_lt hβNeg hαNeg hlamNeg
      (z := -(Complex.I * ξ)) (by simp [hlamNeg])).congr
      (ae_of_all _ fun y ↦ by push_cast; ring_nf)) (by fun_prop)

private lemma gtsCharExp_time_scale {t μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ} (ht : 0 ≤ t)
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (ξ : ℝ) :
    gtsCharExp (t * μ) βPos βNeg (t * αPos) (t * αNeg) lamPos lamNeg ξ =
      (t : ℂ) * gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg ξ := by
  have hint := integrable_cexp_sub_one_gtsLevyMeasure hβPos hβNeg hαPos hαNeg hlamPos hlamNeg ξ
  rw [gtsCharExp_def, gtsCharExp_def, pureJumpCharExp_def, pureJumpCharExp_def,
    gtsLevyMeasure_smul ht, integral_smul_measure, ENNReal.toReal_ofReal ht, Complex.real_smul]
  push_cast; ring

/-- **Marginal scaling for the canonical GTS process**: at every time $t \ge 0$,
`gtsTimeMeasure t μ β₊ β₋ α₊ α₋ λ₊ λ₋` equals `gtsMeasure (t μ) β₊ β₋ (t α₊) (t α₋) λ₊ λ₋`. -/
theorem gtsTimeMeasure_eq_gtsMeasure_scale {t μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (ht : 0 ≤ t) (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg =
      gtsMeasure (t * μ) βPos βNeg (t * αPos) (t * αNeg) lamPos lamNeg := by
  have := isProbabilityMeasure_gtsTimeMeasure (μ := μ) ht hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  have := isProbabilityMeasure_gtsMeasure (t * μ) hβPos hβNeg
    (mul_nonneg ht hαPos) (mul_nonneg ht hαNeg) hlamPos hlamNeg
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_gtsTimeMeasure ht hβPos hβNeg hαPos hαNeg hlamPos hlamNeg ξ,
    charFun_gtsMeasure (t * μ) hβPos hβNeg (mul_nonneg ht hαPos) (mul_nonneg ht hαNeg)
      hlamPos hlamNeg ξ,
    gtsCharExp_time_scale ht hβPos hβNeg hαPos hαNeg hlamPos hlamNeg ξ]

/-- Rescales a `GTSParams` parameter vector by time $t \ge 0$. -/
@[expose] def GTSParams.scaleTime (p : GTSParams) {t : ℝ} (ht : 0 ≤ t) : GTSParams where
  μ := t * p.μ; βPos := p.βPos; βNeg := p.βNeg; αPos := t * p.αPos; αNeg := t * p.αNeg
  lamPos := p.lamPos; lamNeg := p.lamNeg; βPos_lt_one := p.βPos_lt_one; βNeg_lt_one := p.βNeg_lt_one
  αPos_nonneg := mul_nonneg ht p.αPos_nonneg; αNeg_nonneg := mul_nonneg ht p.αNeg_nonneg
  lamPos_pos := p.lamPos_pos; lamNeg_pos := p.lamNeg_pos

/-- Marginal scaling identity `p.timeMeasure t = (p.scaleTime ht).measure` for `p : GTSParams`. -/
theorem GTSParams.timeMeasure_eq_scaleTime_measure (p : GTSParams) {t : ℝ} (ht : 0 ≤ t) :
    p.timeMeasure t = (p.scaleTime ht).measure := by
  rw [GTSParams.timeMeasure_def, GTSParams.measure_def]
  exact gtsTimeMeasure_eq_gtsMeasure_scale ht p.βPos_lt_one p.βNeg_lt_one
    p.αPos_nonneg p.αNeg_nonneg p.lamPos_pos p.lamNeg_pos

private lemma continuous_eq_one_of_pow_eq_one {n : ℕ} [NeZero n] {g : ℝ → ℂ}
    (hg : Continuous g) (hg0 : g 0 = 1) (hpow : ∀ ξ : ℝ, g ξ ^ n = 1) : ∀ ξ : ℝ, g ξ = 1 := by
  have hfin : ({z : ℂ | z ^ n = 1} : Set ℂ).Finite :=
    (Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.subset fun z hz ↦
      (Polynomial.mem_nthRootsFinset (NeZero.pos n) 1).mpr hz
  exact fun ξ ↦ (isPreconnected_univ.constant_of_mapsTo hfin.isDiscrete hg.continuousOn
    (fun x _ ↦ hpow x) (Set.mem_univ ξ) (Set.mem_univ 0)).trans hg0

private lemma continuous_gtsCharExp {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    Continuous (gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg) :=
  ((@differentiableOn_gtsComplexExp μ βPos βNeg αPos αNeg lamPos lamNeg
    hβPos hβNeg hαPos hαNeg hlamPos hlamNeg).continuousOn.comp_continuous
    (continuous_const.mul Complex.continuous_ofReal) (fun ξ ↦ by
      change (Complex.I * (ξ : ℂ)).re ∈ Ioo (-lamNeg) lamPos
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      norm_num [hlamNeg, hlamPos])).congr
    fun ξ ↦ gtsComplexExp_I_mul μ βPos βNeg αPos αNeg lamPos lamNeg ξ

/-- **General Lévy-process marginal scaling**: if $Y = (Y_t)$ is a Lévy process in probability with
$Y_1 \sim \mathrm{GTS}(\mu, \beta_+, \beta_-, \alpha_+, \alpha_-, \lambda_+, \lambda_-)$, then for
every $t \ge 0$, $Y_t \sim \mathrm{GTS}(t\mu, \beta_+, \beta_-, t\alpha_+, t\alpha_-, \lambda_+,
\lambda_-)$. -/
theorem map_eval_eq_gtsMeasure_of_isLevyProcessInProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → ℝ} (hY : IsLevyProcessInProb P Y)
    {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hY1 : P.map (Y 1) = gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg)
    {t : ℝ} (ht : 0 ≤ t) :
    P.map (Y t) = gtsMeasure (t * μ) βPos βNeg (t * αPos) (t * αNeg) lamPos lamNeg := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let Ψ (ξ : ℝ) : ℂ := gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg ξ
  let φ (s : ℝ) (ξ : ℝ) : ℂ := charFun (P.map (Y s)) ξ
  let h (s : ℝ) (ξ : ℝ) : ℂ := φ s ξ * Complex.exp (-(s : ℂ) * Ψ ξ)
  have h0 (ξ : ℝ) : h 0 ξ = 1 := by
    have hm0 : P.map (Y 0) = Measure.dirac 0 := by
      rw [Measure.map_congr hY.ae_zero, Measure.map_const, measure_univ, one_smul]
    simp [h, φ, hm0]
  have h1 (ξ : ℝ) : h 1 ξ = 1 := by
    simp only [h, φ, hY1, charFun_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg ξ,
      Complex.ofReal_one, neg_mul, one_mul, Ψ, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hξ0 {s : ℝ} (hs : 0 ≤ s) : h s 0 = 1 := by
    have : IsProbabilityMeasure (P.map (Y s)) :=
      (Measure.isProbabilityMeasure_map_iff (hY.measurable_eval hs).aemeasurable).mpr inferInstance
    simp [h, φ, Ψ, gtsCharExp_zero]
  have hadd {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (ξ : ℝ) : h (s + u) ξ = h s ξ * h u ξ := by
    let τ : Fin 3 → ℝ≥0 := ![0, ⟨s, hs⟩, ⟨s + u, add_nonneg hs hu⟩]
    have hτ : Monotone τ := Fin.monotone_iff_le_succ.mpr fun i ↦ by
      fin_cases i; · exact bot_le
      · exact Subtype.mk_le_mk.mpr (le_add_of_nonneg_right hu)
    have hind : IndepFun (Y s) (fun ω ↦ Y (s + u) ω - Y s ω) P :=
      ((hY.hasIndepIncrements 2 τ hτ).indepFun (by decide : (0 : Fin 2) ≠ 1)).congr
        (by filter_upwards [hY.ae_zero] with ω hω; change Y s ω - Y 0 ω = Y s ω; rw [hω, sub_zero])
        .rfl
    have hcf := congrFun (hind.charFun_map_fun_add_eq_mul (hY.measurable_eval hs).aemeasurable
      ((hY.measurable_eval (add_nonneg hs hu)).sub (hY.measurable_eval hs)).aemeasurable) ξ
    change charFun (P.map (fun ω ↦ Y s ω + (Y (s + u) ω - Y s ω))) ξ =
      charFun (P.map (Y s)) ξ * charFun (P.map (fun ω ↦ Y (s + u) ω - Y s ω)) ξ at hcf
    have hsum_fn : (fun ω ↦ Y s ω + (Y (s + u) ω - Y s ω)) = Y (s + u) := by ext ω; ring
    have hstat : P.map (fun ω ↦ Y (s + u) ω - Y s ω) = P.map (Y u) := by
      simpa using hY.map_sub_eq hs (le_add_of_nonneg_right hu)
    rw [hsum_fn, hstat] at hcf; dsimp only [h, φ]
    rw [hcf, show -((s + u : ℝ) : ℂ) * Ψ ξ = -(s : ℂ) * Ψ ξ + -(u : ℂ) * Ψ ξ
      by push_cast; ring, Complex.exp_add]; ring
  have hnat_mul (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (ξ : ℝ) : h ((m : ℝ) * s) ξ = (h s ξ) ^ m := by
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        hadd (mul_nonneg (Nat.cast_nonneg m) hs) hs, ih, pow_succ]
  have hcont_ξ {s : ℝ} (hs : 0 ≤ s) : Continuous (fun ξ ↦ h s ξ) := by
    have : IsProbabilityMeasure (P.map (Y s)) :=
      (Measure.isProbabilityMeasure_map_iff (hY.measurable_eval hs).aemeasurable).mpr inferInstance
    exact Continuous.mul continuous_charFun (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_gtsCharExp hβPos hβNeg hαPos hαNeg hlamPos hlamNeg)))
  have hdyadic (k : ℕ) (ξ : ℝ) : h (1 / (2 : ℝ) ^ k) ξ = 1 := by
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
    refine continuous_eq_one_of_pow_eq_one (n := 2 ^ k) (hcont_ξ (by positivity))
      (hξ0 (by positivity)) (fun ξ' ↦ ?_) ξ
    rw [← hnat_mul (2 ^ k) (by positivity), Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div_cancel (pow_ne_zero k two_ne_zero), h1]
  have hφt (ξ : ℝ) : φ t ξ = Complex.exp ((t : ℂ) * Ψ ξ) := by
    let q (k : ℕ) : ℝ := (⌊(2 : ℝ) ^ k * t⌋₊ : ℝ) / (2 : ℝ) ^ k
    have hq_nonneg (k : ℕ) : 0 ≤ q k := by dsimp [q]; positivity
    have hq_lim : Tendsto q atTop (𝓝 t) := by
      have hlower : Tendsto (fun k : ℕ ↦ t - (1 / 2 : ℝ) ^ k) atTop (𝓝 t) := by
        simpa using (tendsto_const_nhds (x := t)).sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
        (.of_forall fun k ↦ ?_) (.of_forall fun k ↦ ?_)
      · dsimp [q]; rw [one_div_pow, sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
        linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ k * t)]
      · dsimp [q]; have h2pow : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos two_pos k
        rw [div_le_iff₀ h2pow]
        exact (Nat.floor_le (mul_nonneg h2pow.le ht)).trans_eq (mul_comm _ _)
    have hq_in_prob : TendstoInMeasure P (fun k ↦ Y (q k)) atTop (Y t) := by
      refine tendstoInMeasure_of_ne_top fun ε hε hε_top ↦ ?_
      have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      let δ : ℝ := ε.toReal / 2; have hδ : 0 < δ := half_pos hε_pos
      have hsub (k : ℕ) :
          {x | ε ≤ edist (Y (q k) x) (Y t x)} ⊆ {x | δ < ‖Y (q k) x - Y t x‖} := by
        intro x hx; rw [mem_ofPred_eq, eDist_eq_eNorm_sub] at hx
        have hle : ε ≤ ENNReal.ofReal |Y (q k) x - Y t x| :=
          hx.trans_eq (by rw [← Real.norm_eq_abs, ofReal_norm])
        have h1 : ε.toReal ≤ |Y (q k) x - Y t x| := by
          simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        change δ < |Y (q k) x - Y t x|; dsimp only [δ]; linarith
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((hY.tendsto_measure_norm_sub_gt ht hδ).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
            (.of_forall fun k ↦ hq_nonneg k)))
        (fun _ ↦ bot_le) (fun k ↦ measure_mono (hsub k))
    have hcf_q : Tendsto (fun k ↦ φ (q k) ξ) atTop (𝓝 (φ t ξ)) := by
      have hd := (hq_in_prob.tendstoInDistribution fun k ↦
        (hY.measurable_eval (hq_nonneg k)).aemeasurable).tendsto
      simpa [φ] using (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hd) ξ
    have hq_val (k : ℕ) : φ (q k) ξ = Complex.exp ((q k : ℂ) * Ψ ξ) := by
      have h1' : h (q k) ξ = 1 := by
        rw [show q k = (⌊(2 : ℝ) ^ k * t⌋₊ : ℝ) * (1 / (2 : ℝ) ^ k) by dsimp [q]; ring,
          hnat_mul _ (by positivity), hdyadic k ξ, one_pow]
      have := congrArg (· * Complex.exp ((q k : ℂ) * Ψ ξ)) h1'
      simpa [h, mul_assoc, ← Complex.exp_add] using this
    exact tendsto_nhds_unique (hcf_q.congr fun k ↦ hq_val k)
      (Complex.continuous_exp.continuousAt.tendsto.comp
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hq_lim).mul tendsto_const_nhds))
  have : IsProbabilityMeasure (P.map (Y t)) :=
    (Measure.isProbabilityMeasure_map_iff (hY.measurable_eval ht).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (gtsMeasure (t * μ) βPos βNeg (t * αPos) (t * αNeg) lamPos lamNeg) :=
    isProbabilityMeasure_gtsMeasure (t * μ) hβPos hβNeg (mul_nonneg ht hαPos) (mul_nonneg ht hαNeg)
      hlamPos hlamNeg
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_); change φ t ξ = _
  rw [hφt, charFun_gtsMeasure (t * μ) hβPos hβNeg (mul_nonneg ht hαPos) (mul_nonneg ht hαNeg)
    hlamPos hlamNeg ξ, gtsCharExp_time_scale ht hβPos hβNeg hαPos hαNeg hlamPos hlamNeg ξ]

/-- `HasLaw` form of marginal scaling for any càdlàg Lévy process generated by `gtsMeasure`. -/
theorem hasLaw_eval_gtsMeasure_of_isLevyProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → ℝ} (hY : IsLevyProcess P Y)
    {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hY1 : HasLaw (Y 1) (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg) P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (Y t) (gtsMeasure (t * μ) βPos βNeg (t * αPos) (t * αNeg) lamPos lamNeg) P :=
  ⟨(hY.measurable_eval ht).aemeasurable,
    map_eval_eq_gtsMeasure_of_isLevyProcessInProb hY.isLevyProcessInProb
      hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hY1.map_eq ht⟩

/-- `HasLaw` marginal scaling for any càdlàg Lévy process generated by `p : GTSParams`. -/
theorem GTSParams.hasLaw_eval_of_isLevyProcess (p : GTSParams) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → ℝ} (hY : IsLevyProcess P Y) (hY1 : HasLaw (Y 1) p.measure P)
    {t : ℝ} (ht : 0 ≤ t) : HasLaw (Y t) (p.scaleTime ht).measure P := by
  rw [GTSParams.measure_def] at hY1 ⊢
  exact hasLaw_eval_gtsMeasure_of_isLevyProcess hY p.βPos_lt_one p.βNeg_lt_one
    p.αPos_nonneg p.αNeg_nonneg p.lamPos_pos p.lamNeg_pos hY1 ht
end MarginalScaling

section PowerSeriesAndCLT
/-- Power-series expansion of `gtsComplexExp` on `Metric.ball 0 (min lamPos lamNeg)`. -/
theorem hasSum_gtsComplexExp {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (min lamPos lamNeg)) :
    HasSum (fun j : ℕ ↦
        ((gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg j : ℂ) / (j.factorial : ℂ)) * z ^ j)
      (gtsComplexExp μ βPos βNeg αPos αNeg lamPos lamNeg z) := by
  refine (Complex.hasSum_taylorSeries_on_ball
    (differentiableOn_gtsComplexExp_ball hβPos hβNeg hαPos hαNeg hlamPos hlamNeg) hz).congr_fun
    fun j ↦ ?_
  rw [sub_zero, iteratedDeriv_gtsComplexExp_zero hβPos hβNeg hαPos hαNeg hlamPos hlamNeg j,
    smul_eq_mul, smul_eq_mul, div_eq_mul_inv]; ring

/-- **Power-series expansion of $\Psi(\xi)$**: for $|\xi| < \min(\lambda_+, \lambda_-)$,
$\Psi(\xi) = \sum_{j=0}^{+\infty} \frac{\kappa_j}{j!} (i\xi)^j$. -/
theorem hasSum_gtsCharExp {μ βPos βNeg αPos αNeg lamPos lamNeg ξ : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hξ : |ξ| < min lamPos lamNeg) :
    HasSum (fun j : ℕ ↦
        ((gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg j : ℂ) / (j.factorial : ℂ)) *
          (Complex.I * ξ) ^ j)
      (gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg ξ) := by
  have hz : Complex.I * (ξ : ℂ) ∈ Metric.ball (0 : ℂ) (min lamPos lamNeg) := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]; exact hξ
  simpa only [gtsComplexExp_I_mul] using
    hasSum_gtsComplexExp hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hz

/-- Infinite-sum `tsum` representation of `gtsCharExp` for `|ξ| < min lamPos lamNeg`. -/
theorem gtsCharExp_eq_tsum {μ βPos βNeg αPos αNeg lamPos lamNeg ξ : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hξ : |ξ| < min lamPos lamNeg) :
    gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg ξ =
      ∑' j : ℕ, ((gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg j : ℂ) / (j.factorial : ℂ)) *
        (Complex.I * ξ) ^ j :=
  (hasSum_gtsCharExp hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hξ).tsum_eq.symm

/-- Cubic Taylor remainder bound for the GTS characteristic exponent near the origin. -/
theorem exists_norm_gtsCharExp_sub_quadratic_le {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |u| ≤ min lamPos lamNeg / 2 →
      ‖gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg u -
        (Complex.I * (gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 1 : ℂ) * u -
          ((gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2 : ℂ) / 2) * (u : ℂ) ^ 2)‖ ≤
        C * |u| ^ 3 := by
  let κ (j : ℕ) : ℝ := gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg j
  let r : ℝ := min lamPos lamNeg; have hr : 0 < r := lt_min hlamPos hlamNeg
  let w : ℝ := (3 / 4) * r; have hw_pos : 0 < w := by dsimp [w]; linarith
  have hw_ball : (w : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
    dsimp [w]; linarith
  have hsum_w := hasSum_gtsComplexExp (μ := μ) hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hw_ball
  obtain ⟨M, hM⟩ := (tendsto_norm_zero.comp hsum_w.summable.tendsto_atTop_zero).bddAbove_range
  let M' : ℝ := max M 0
  have hterm_le (n : ℕ) : (|κ n| / (n.factorial : ℝ)) * w ^ n ≤ M' := by
    have hnorm : ‖((κ n : ℂ) / (n.factorial : ℂ)) * (w : ℂ) ^ n‖ =
        (|κ n| / (n.factorial : ℝ)) * w ^ n := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
    exact hnorm ▸ (hM ⟨n, rfl⟩).trans (le_max_left M 0)
  have hgeom : Summable (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ⟨(M' / w ^ 3) * (∑' n : ℕ, (2 / 3 : ℝ) ^ n),
    mul_nonneg (div_nonneg (le_max_right M 0) (pow_nonneg hw_pos.le 3))
      (tsum_nonneg fun _ ↦ by positivity), fun u hu ↦ ?_⟩
  have hsum_u := hasSum_gtsCharExp (μ := μ) hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
    (by change |u| ≤ min lamPos lamNeg / 2 at hu; linarith)
  let f (j : ℕ) : ℂ := ((κ j : ℂ) / (j.factorial : ℂ)) * (Complex.I * u) ^ j
  have hsplit : gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg u -
      (Complex.I * (κ 1 : ℂ) * u - ((κ 2 : ℂ) / 2) * (u : ℂ) ^ 2) = ∑' n : ℕ, f (n + 3) := by
    rw [← hsum_u.tsum_eq, ← hsum_u.summable.sum_add_tsum_nat_add 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, f, κ, gtsCumulant_zero,
      Complex.ofReal_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one,
      Nat.factorial_one, div_one, pow_one, Nat.factorial_two]
    have hI2 : (Complex.I * (u : ℂ)) ^ 2 = -(u : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
    rw [hI2]; norm_num; ring
  rw [hsplit]
  have hu_le : |u| ≤ (2 / 3) * w := by
    change |u| ≤ (2 / 3) * ((3 / 4) * min lamPos lamNeg)
    change |u| ≤ min lamPos lamNeg / 2 at hu; linarith
  have hdom (n : ℕ) : ‖f (n + 3)‖ ≤ |u| ^ 3 * ((M' / w ^ 3) * (2 / 3 : ℝ) ^ n) := by
    have hfn : ‖f (n + 3)‖ = |u| ^ 3 * ((|κ (n + 3)| / ((n + 3).factorial : ℝ)) * |u| ^ n) := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast,
        norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        pow_add |u| n 3]; ring
    rw [hfn]; refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg u) 3)
    calc (|κ (n + 3)| / ((n + 3).factorial : ℝ)) * |u| ^ n
        ≤ (|κ (n + 3)| / ((n + 3).factorial : ℝ)) * ((2 / 3 : ℝ) ^ n * w ^ n) :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg u) hu_le n).trans_eq
            (mul_pow (2 / 3) w n)) (by positivity)
      _ = ((|κ (n + 3)| / ((n + 3).factorial : ℝ)) * w ^ (n + 3)) / w ^ 3 * (2 / 3 : ℝ) ^ n := by
          rw [pow_add w n 3]; field_simp [pow_ne_zero 3 hw_pos.ne']
      _ ≤ (M' / w ^ 3) * (2 / 3 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (hterm_le (n + 3)) (pow_nonneg hw_pos.le 3)) (by positivity)
  have hsum_dom : Summable (fun n : ℕ ↦ |u| ^ 3 * ((M' / w ^ 3) * (2 / 3 : ℝ) ^ n)) :=
    (hgeom.mul_left (M' / w ^ 3)).mul_left (|u| ^ 3)
  have hsum_norm : Summable (fun n : ℕ ↦ ‖f (n + 3)‖) :=
    hsum_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hasSum_le hdom hsum_norm.hasSum hsum_dom.hasSum).trans_eq
      (by rw [tsum_mul_left, tsum_mul_left]; ring))

private lemma tendsto_charFun_gts_scaled {μ βPos βNeg αPos αNeg lamPos lamNeg c : ℝ}
    (hc : 0 < c) (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (v : ℝ≥0)
    (hv : (v : ℝ) = gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2 / c ^ 2) (ξ : ℝ) :
    Tendsto (fun t : ℝ ↦
        charFun ((gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg).map
          (fun x : ℝ ↦
            (x - t * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 1) / (c * Real.sqrt t))) ξ)
      atTop (𝓝 (charFun (gaussianReal 0 v) ξ)) := by
  let κ₁ := gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 1
  let κ₂ := gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2
  obtain ⟨C, _, hC⟩ :=
    exists_norm_gtsCharExp_sub_quadratic_le (μ := μ) hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  let r : ℝ := min lamPos lamNeg; let u (t : ℝ) : ℝ := ξ / (c * Real.sqrt t)
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    simpa [u, div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.const_mul_atTop hc)).const_mul ξ
  have habs_lim : Tendsto (fun t ↦ |u t|) atTop (𝓝 0) := by
    simpa [Function.comp_def, abs_zero] using continuous_abs.continuousAt.tendsto.comp hu_lim
  have hev_small : ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ |u t| ≤ r / 2 :=
    (eventually_ge_atTop (1 : ℝ)).and
      (habs_lim.eventually (Iic_mem_nhds (half_pos (lt_min hlamPos hlamNeg))))
  have hexp_lim : Tendsto (fun t : ℝ ↦
      -(ξ : ℂ) * ((t * κ₁ / (c * Real.sqrt t) : ℝ) : ℂ) * Complex.I +
        (t : ℂ) * gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg (u t))
      atTop (𝓝 (-((v : ℂ) * (ξ : ℂ) ^ 2 / 2))) := by
    have hrem_lim : Tendsto (fun t : ℝ ↦
        ‖(t : ℂ) * (gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg (u t) -
          (Complex.I * (κ₁ : ℂ) * u t - ((κ₂ : ℂ) / 2) * (u t : ℂ) ^ 2))‖) atTop (𝓝 0) := by
      have hlim0 : Tendsto (fun t : ℝ ↦ C * |ξ| ^ 3 / c ^ 3 * (Real.sqrt t)⁻¹) atTop (𝓝 0) := by
        simpa using Tendsto.const_mul (C * |ξ| ^ 3 / c ^ 3)
          (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
        (.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [hev_small] with t ⟨ht1, htu⟩
      have ht_pos : 0 < t := zero_lt_one.trans_le ht1
      have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      refine (mul_le_mul_of_nonneg_left (hC (u t) htu) ht_pos.le).trans_eq ?_
      have hub : |u t| ^ 3 = |ξ| ^ 3 / (c ^ 3 * (t * Real.sqrt t)) := by
        dsimp only [u]; rw [abs_div, abs_mul, abs_of_pos hc, abs_of_pos hsqrt_pos, div_pow, mul_pow,
          show Real.sqrt t ^ 3 = Real.sqrt t ^ 2 * Real.sqrt t by ring, Real.sq_sqrt ht_pos.le]
      rw [hub]; field_simp [ht_pos.ne', hsqrt_pos.ne', hc.ne']
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hrem_lim.congr' ?_
    filter_upwards [hev_small] with t ⟨ht1, _⟩
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have hsqrt_ne : (Real.sqrt t : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht_pos).ne'
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hv_coe : (v : ℂ) = (κ₂ : ℂ) / (c : ℂ) ^ 2 := by
      have := congrArg (Complex.ofReal : ℝ → ℂ) hv; simpa [κ₂] using this
    have hu_coe : (u t : ℂ) = (ξ : ℂ) / ((c : ℂ) * (Real.sqrt t : ℂ)) := by
      dsimp only [u]; push_cast; rfl
    have hsq : ((Real.sqrt t : ℝ) : ℂ) ^ 2 = (t : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt ht_pos.le]
    congr 1; rw [hv_coe, hu_coe]; push_cast; field_simp [hsqrt_ne, hc_ne]; exact hsq ▸ by ring
  rw [charFun_gaussianReal]; simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  have hcf_eq : ∀ᶠ t : ℝ in atTop,
      charFun ((gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg).map
        (fun x : ℝ ↦ (x - t * κ₁) / (c * Real.sqrt t))) ξ =
      Complex.exp (-(ξ : ℂ) * ((t * κ₁ / (c * Real.sqrt t) : ℝ) : ℂ) * Complex.I +
        (t : ℂ) * gtsCharExp μ βPos βNeg αPos αNeg lamPos lamNeg (u t)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    have ht0 : 0 ≤ t := zero_le_one.trans ht1
    have := isProbabilityMeasure_gtsTimeMeasure (μ := μ)
      ht0 hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
      show ∫ x : ℝ,
          Complex.exp ((ξ : ℂ) * (((x - t * κ₁) / (c * Real.sqrt t) : ℝ) : ℂ) * Complex.I)
          ∂(gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg) =
        Complex.exp (-(ξ : ℂ) * ((t * κ₁ / (c * Real.sqrt t) : ℝ) : ℂ) * Complex.I) *
          charFun (gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg) (u t) by
        rw [charFun_apply_real, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only; rw [← Complex.exp_add]; congr 1; dsimp only [u]; push_cast; ring,
      charFun_gtsTimeMeasure ht0 hβPos hβNeg hαPos hαNeg hlamPos hlamNeg (u t), ← Complex.exp_add]
  refine (Complex.continuous_exp.continuousAt.tendsto.comp hexp_lim).congr' ?_
  filter_upwards [hcf_eq] with t ht_eq; rw [ht_eq]; exact congrArg Complex.exp (by ring)

/-- **Characteristic-function CLT for standardized GTS processes**: as $t \to +\infty$, the
standardized characteristic function converges pointwise to $e^{-\xi^2 / 2} =
\widehat{N(0, 1)}(\xi)$. -/
theorem tendsto_charFun_gts_standardized {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hα : 0 < αPos ∨ 0 < αNeg) (ξ : ℝ) :
    Tendsto (fun t : ℝ ↦
        charFun ((gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg).map
          (fun x : ℝ ↦ (x - t * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 1) /
            Real.sqrt (t * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2))) ξ)
      atTop (𝓝 (charFun (gaussianReal 0 1) ξ)) := by
  have hk2 := gtsCumulant_two_pos (μ := μ) hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hα
  have hv : ((1 : ℝ≥0) : ℝ) = gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2 /
      Real.sqrt (gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2) ^ 2 := by
    rw [NNReal.coe_one, Real.sq_sqrt hk2.le, div_self hk2.ne']
  refine (tendsto_charFun_gts_scaled (μ := μ) (Real.sqrt_pos.mpr hk2)
    hβPos hβNeg hαPos hαNeg hlamPos hlamNeg 1 hv ξ).congr fun t ↦ ?_
  by_cases ht : 0 ≤ t
  · simp [Real.sqrt_mul ht, mul_comm]
  · have hlt : t < 0 := not_le.mp ht
    simp [Real.sqrt_eq_zero_of_nonpos hlt.le,
      Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hlt.le hk2.le)]

private lemma gtsProcess_of_nonpos {t μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ} (ht : t < 0) :
    gtsProcess μ βPos βNeg αPos αNeg lamPos lamNeg t = fun _ ↦ t * μ := by
  classical
  ext ω
  have h1 : prmSubordinator (oneSidedGTSMeasure βPos αPos lamPos) t ω.1 = 0 := by
    rw [prmSubordinator_def (oneSidedGTSMeasure βPos αPos lamPos) t ω.1, ite_eq_right_iff]
    intro hc; exact absurd hc.2.1 (not_le.mpr ht)
  have h2 : prmSubordinator (oneSidedGTSMeasure βNeg αNeg lamNeg) t ω.2 = 0 := by
    rw [prmSubordinator_def (oneSidedGTSMeasure βNeg αNeg lamNeg) t ω.2, ite_eq_right_iff]
    intro hc; exact absurd hc.2.1 (not_le.mpr ht)
  simp [gtsProcess_def, h1, h2]

private lemma gtsTimeMeasure_of_nonpos {t μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ} (ht : t < 0) :
    gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg = Measure.dirac (t * μ) := by
  rw [gtsTimeMeasure_def, gtsProcess_of_nonpos ht, Measure.map_const, measure_univ, one_smul]

/-- Probability-measure wrapper for the standardized GTS marginal at time `t`. -/
def gtsScaledProbMeasure (t μ βPos βNeg αPos αNeg lamPos lamNeg d : ℝ)
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) : ProbabilityMeasure ℝ :=
  ⟨(gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg).map
    (fun x : ℝ ↦ (x - t * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 1) / d), by
    have : IsProbabilityMeasure (gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg) := by
      by_cases ht : 0 ≤ t
      · exact isProbabilityMeasure_gtsTimeMeasure ht hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
      · rw [gtsTimeMeasure_of_nonpos (not_le.mp ht)]; infer_instance
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

@[simp, grind =] theorem coe_gtsScaledProbMeasure (t μ βPos βNeg αPos αNeg lamPos lamNeg d : ℝ)
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    (gtsScaledProbMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg d
      hβPos hβNeg hαPos hαNeg hlamPos hlamNeg : Measure ℝ) =
      (gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg).map
        (fun x : ℝ ↦ (x - t * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 1) / d) := by rfl

/-- Centered Gaussian probability measure `N(0, v)` in `ProbabilityMeasure ℝ`. -/
def gaussianRealProb (v : ℝ≥0) : ProbabilityMeasure ℝ := ⟨gaussianReal 0 v, inferInstance⟩

@[simp, grind =] theorem coe_gaussianRealProb (v : ℝ≥0) :
    (gaussianRealProb v : Measure ℝ) = gaussianReal 0 v := by rfl

private lemma tendsto_probabilityMeasure_of_tendsto_charFun_atTop
    {F : ℝ → ProbabilityMeasure ℝ} {μ₀ : ProbabilityMeasure ℝ}
    (hcf : ∀ ξ : ℝ, Tendsto (fun t : ℝ ↦ charFun (F t : Measure ℝ) ξ) atTop (𝓝 (charFun μ₀ ξ))) :
    Tendsto F atTop (𝓝 μ₀) :=
  (@Filter.tendsto_iff_seq_tendsto ℝ (ProbabilityMeasure ℝ) F atTop (𝓝 μ₀) _).mpr fun u hu ↦
    ProbabilityMeasure.tendsto_of_tendsto_charFun (μ := F ∘ u) fun ξ ↦ (hcf ξ).comp hu

/-- Weak convergence in `ProbabilityMeasure ℝ` of standardized GTS marginals to `N(0, 1)` as
$t \to +\infty$. -/
theorem tendsto_probabilityMeasure_gts_standardized {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hα : 0 < αPos ∨ 0 < αNeg) :
    Tendsto (fun t : ℝ ↦
        gtsScaledProbMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg
          (Real.sqrt (t * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2))
          hβPos hβNeg hαPos hαNeg hlamPos hlamNeg)
      atTop (𝓝 (gaussianRealProb 1)) :=
  tendsto_probabilityMeasure_of_tendsto_charFun_atTop
    (F := fun t : ℝ ↦ gtsScaledProbMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg
      (Real.sqrt (t * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2))
      hβPos hβNeg hαPos hαNeg hlamPos hlamNeg)
    (μ₀ := gaussianRealProb 1)
    fun ξ ↦ by simpa only [coe_gtsScaledProbMeasure, coe_gaussianRealProb] using
      tendsto_charFun_gts_standardized hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hα ξ

private lemma tendstoInDistribution_gts_of_scaled {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : ℝ → Ω → ℝ} {Z : Ω' → ℝ} (hY : IsLevyProcessInProb P Y)
    {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hY1 : P.map (Y 1) = gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg)
    (hYm : ∀ t : ℝ, AEMeasurable (Y t) P) (d : ℝ → ℝ) (v : ℝ≥0)
    (hZ : HasLaw Z (gaussianReal 0 v) P')
    (hcf : ∀ ξ : ℝ, Tendsto (fun t : ℝ ↦
        charFun ((gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg).map
          (fun x : ℝ ↦ (x - t * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 1) / d t)) ξ)
      atTop (𝓝 (charFun (gaussianReal 0 v) ξ))) :
    TendstoInDistribution
      (fun t ω ↦ (Y t ω - t * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 1) / d t)
      atTop Z (fun _ ↦ P) P' := by
  refine ⟨fun t ↦ ((hYm t).sub aemeasurable_const).div_const _, hZ.aemeasurable, ?_⟩
  rw [show (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) = gaussianRealProb v
    from Subtype.ext hZ.map_eq]
  refine (tendsto_probabilityMeasure_of_tendsto_charFun_atTop
    (F := fun t : ℝ ↦ gtsScaledProbMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg (d t)
      hβPos hβNeg hαPos hαNeg hlamPos hlamNeg)
    (μ₀ := gaussianRealProb v) hcf).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  refine Subtype.ext ?_
  have hmap_t := map_eval_eq_gtsMeasure_of_isLevyProcessInProb hY
    hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hY1 ht
  rw [← gtsTimeMeasure_eq_gtsMeasure_scale ht hβPos hβNeg hαPos hαNeg hlamPos hlamNeg] at hmap_t
  change Measure.map (fun x : ℝ ↦ (x - t * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 1) / d t)
      (gtsTimeMeasure t μ βPos βNeg αPos αNeg lamPos lamNeg) =
    Measure.map (fun ω ↦ (Y t ω - t * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 1) / d t) P
  rw [← hmap_t, Measure.map_map (by fun_prop) (hY.measurable_eval ht)]; rfl

/-- **General Lévy-process CLT for GTS processes**: for any Lévy process $Y = (Y_t)$ in probability
with $Y_1 \sim \mathrm{GTS}(\mu, \beta_+, \beta_-, \alpha_+, \alpha_-, \lambda_+, \lambda_-)$ and
$\alpha_+ > 0 \lor \alpha_- > 0$, $(Y_t - t\kappa_1)/\sqrt{t\kappa_2}$ converges in distribution to
$N(0, 1)$ as $t \to +\infty$. -/
theorem tendstoInDistribution_gts_standardized {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : ℝ → Ω → ℝ} {Z : Ω' → ℝ} (hY : IsLevyProcessInProb P Y)
    {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hα : 0 < αPos ∨ 0 < αNeg)
    (hY1 : P.map (Y 1) = gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg)
    (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hYm : ∀ t : ℝ, AEMeasurable (Y t) P) :
    TendstoInDistribution
      (fun t ω ↦ (Y t ω - t * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 1) /
        Real.sqrt (t * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2))
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_gts_of_scaled hY hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hY1 hYm _ 1 hZ
    (tendsto_charFun_gts_standardized hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hα)

/-- **Asymptotic Gaussian convergence of the canonical GTS Lévy process**:
$(Y_t - t\kappa_1)/\sqrt{t\kappa_2} \overset{d}{\to} N(0, 1)$ as $t \to +\infty$. -/
theorem tendstoInDistribution_gtsProcess_standardized {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) (hα : 0 < αPos ∨ 0 < αNeg) :
    TendstoInDistribution
      (fun t ω ↦ (gtsProcess μ βPos βNeg αPos αNeg lamPos lamNeg t ω -
        t * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 1) /
        Real.sqrt (t * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2))
      atTop id (fun _ ↦ gtsSampleMeasure βPos βNeg αPos αNeg lamPos lamNeg)
      (gaussianReal 0 1) := by
  have hL := isLevyProcess_gtsProcess μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  exact tendstoInDistribution_gts_standardized hL.isLevyProcessInProb
    hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hα
    (by rw [← gtsTimeMeasure_def, gtsMeasure_def]) ⟨aemeasurable_id, Measure.map_id⟩
    fun t ↦ by by_cases ht : 0 ≤ t; · exact (hL.measurable_eval ht).aemeasurable
               · rw [gtsProcess_of_nonpos (not_le.mp ht)]; fun_prop

/-- Unstandardized scaling limit $(Y_t - t\kappa_1)/\sqrt{t} \overset{d}{\to} N(0, \kappa_2)$
valid across the entire GTS parameter space (including the deterministic limit $\kappa_2 = 0$). -/
theorem tendstoInDistribution_gts_div_sqrt {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : ℝ → Ω → ℝ} {Z : Ω' → ℝ} (hY : IsLevyProcessInProb P Y)
    {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hY1 : P.map (Y 1) = gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg)
    (hZ : HasLaw Z (gaussianReal 0 ⟨gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2,
      gtsCumulant_two_nonneg hβPos hβNeg hαPos hαNeg hlamPos hlamNeg⟩) P')
    (hYm : ∀ t : ℝ, AEMeasurable (Y t) P) :
    TendstoInDistribution
      (fun t ω ↦ (Y t ω - t * gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 1) / Real.sqrt t)
      atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_gts_of_scaled hY hβPos hβNeg hαPos hαNeg hlamPos hlamNeg hY1 hYm
    (fun t ↦ Real.sqrt t)
    ⟨gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2,
      gtsCumulant_two_nonneg hβPos hβNeg hαPos hαNeg hlamPos hlamNeg⟩ hZ
    fun ξ ↦ (tendsto_charFun_gts_scaled (μ := μ) zero_lt_one hβPos hβNeg hαPos hαNeg
      hlamPos hlamNeg
      ⟨gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2,
        gtsCumulant_two_nonneg hβPos hβNeg hαPos hαNeg hlamPos hlamNeg⟩
      (by change gtsCumulant μ βPos βNeg αPos αNeg lamPos lamNeg 2 = _ / 1 ^ 2; ring) ξ).congr
      (fun t ↦ by simp)

/-- Asymptotic Gaussian convergence of `p.process` for any `p : GTSParams` with
`0 < p.αPos ∨ 0 < p.αNeg`. -/
theorem GTSParams.tendstoInDistribution_process_standardized (p : GTSParams)
    (hα : 0 < p.αPos ∨ 0 < p.αNeg) :
    TendstoInDistribution
      (fun t ω ↦ (p.process t ω - t * p.cumulant 1) / Real.sqrt (t * p.cumulant 2))
      atTop id (fun _ ↦ gtsSampleMeasure p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg)
      (gaussianReal 0 1) := by
  simp only [GTSParams.process_def, GTSParams.cumulant_def]
  exact tendstoInDistribution_gtsProcess_standardized p.βPos_lt_one p.βNeg_lt_one
    p.αPos_nonneg p.αNeg_nonneg p.lamPos_pos p.lamNeg_pos hα
end PowerSeriesAndCLT

section Witnesses
/-- Exact closed-form evaluation of cumulants, central moments, skewness, and leptokurtic
kurtosis on the symmetric benchmark `GTSParams.symmetricHalf`. -/
theorem witness_symmetricHalf_cumulants_and_kurtosis :
    GTSParams.symmetricHalf.cumulant 1 = 0 ∧
      GTSParams.symmetricHalf.cumulant 2 = Real.sqrt Real.pi ∧
      GTSParams.symmetricHalf.cumulant 3 = 0 ∧
      ProbabilityTheory.cumulant id 4 GTSParams.symmetricHalf.measure =
        (15 / 4) * Real.sqrt Real.pi ∧
      GTSParams.symmetricHalf.skewness = 0 ∧
      GTSParams.symmetricHalf.kurtosis = 3 + 15 / (4 * Real.sqrt Real.pi) ∧
      3 < GTSParams.symmetricHalf.kurtosis ∧
      ∫ x : ℝ, x ∂GTSParams.symmetricHalf.measure = 0 ∧
      variance id GTSParams.symmetricHalf.measure = Real.sqrt Real.pi := by
  let p := GTSParams.symmetricHalf
  have h32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have h52 : Real.Gamma (5 / 2 : ℝ) = (3 / 4) * Real.sqrt Real.pi := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), h32]; ring
  have h72 : Real.Gamma (7 / 2 : ℝ) = (15 / 8) * Real.sqrt Real.pi := by
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), h52]; ring
  have hk1 : p.cumulant 1 = 0 := by rw [GTSParams.cumulant_def, gtsCumulant_one]; simp [p]
  have hk2 : p.cumulant 2 = Real.sqrt Real.pi := by
    rw [GTSParams.cumulant_def, gtsCumulant_of_two_le _ _ _ _ _ _ _ le_rfl]
    simp [p, show (2 : ℝ) - 2⁻¹ = 3 / 2 by norm_num, h32]; ring
  have hk3 : p.cumulant 3 = 0 := by
    rw [GTSParams.cumulant_def, gtsCumulant_of_two_le _ _ _ _ _ _ _ (by norm_num)]; simp [p]; ring
  have hk4 : p.cumulant 4 = (15 / 4) * Real.sqrt Real.pi := by
    rw [GTSParams.cumulant_def, gtsCumulant_of_two_le _ _ _ _ _ _ _ (by norm_num)]
    simp [p, show (4 : ℝ) - 2⁻¹ = 7 / 2 by norm_num, h72]; ring
  have hpk4 : ProbabilityTheory.cumulant id 4 p.measure = (15 / 4) * Real.sqrt Real.pi :=
    (p.probCumulant_eq_cumulant 4).trans hk4
  have hskew : p.skewness = 0 := by
    rw [GTSParams.skewness_def, gtsSkewness_def, ← GTSParams.cumulant_def,
      ← GTSParams.cumulant_def, hk3, zero_div]
  have hkurt : p.kurtosis = 3 + 15 / (4 * Real.sqrt Real.pi) := by
    rw [GTSParams.kurtosis_def, gtsKurtosis_def, ← GTSParams.cumulant_def,
      ← GTSParams.cumulant_def, hk4, hk2, Real.sq_sqrt Real.pi_pos.le]
    nth_rw 2 [← Real.mul_self_sqrt Real.pi_pos.le]
    rw [mul_div_mul_right _ _ (Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
  have hm : p.measure = gtsMeasure p.μ p.βPos p.βNeg p.αPos p.αNeg p.lamPos p.lamNeg :=
    p.measure_def
  have hmean : ∫ x : ℝ, x ∂p.measure = 0 := by
    rw [hm, integral_id_gtsMeasure p.βPos_lt_one p.βNeg_lt_one
      p.αPos_nonneg p.αNeg_nonneg p.lamPos_pos p.lamNeg_pos, ← GTSParams.cumulant_def, hk1]
  have hvar : variance id p.measure = Real.sqrt Real.pi := by
    rw [hm, variance_id_gtsMeasure p.βPos_lt_one p.βNeg_lt_one
      p.αPos_nonneg p.αNeg_nonneg p.lamPos_pos p.lamNeg_pos, ← GTSParams.cumulant_def, hk2]
  exact ⟨hk1, hk2, hk3, hpk4, hskew, hkurt, p.three_lt_kurtosis (Or.inl zero_lt_one), hmean, hvar⟩

/-- Non-degeneracy, positive variance, and leptokurtic kurtosis ($> 3$) on the three empirical
maximum-likelihood GTS parameter vectors (`sp500Fit`, `spyFit`, and `btcFit`). -/
theorem witness_empiricalFits_variance_and_kurtosis :
    (0 < GTSParams.sp500Fit.cumulant 2 ∧ 3 < GTSParams.sp500Fit.kurtosis) ∧
      (0 < GTSParams.spyFit.cumulant 2 ∧ 3 < GTSParams.spyFit.kurtosis) ∧
      (0 < GTSParams.btcFit.cumulant 2 ∧ 3 < GTSParams.btcFit.kurtosis) :=
  ⟨⟨GTSParams.sp500Fit.cumulant_two_pos (Or.inl (by change (0 : ℝ) < 0.6735391; norm_num)),
      GTSParams.sp500Fit.three_lt_kurtosis (Or.inl (by change (0 : ℝ) < 0.6735391; norm_num))⟩,
    ⟨GTSParams.spyFit.cumulant_two_pos (Or.inl (by change (0 : ℝ) < 0.6365290; norm_num)),
      GTSParams.spyFit.three_lt_kurtosis (Or.inl (by change (0 : ℝ) < 0.6365290; norm_num))⟩,
    ⟨GTSParams.btcFit.cumulant_two_pos (Or.inl (by change (0 : ℝ) < 1.2868131; norm_num)),
      GTSParams.btcFit.three_lt_kurtosis (Or.inl (by change (0 : ℝ) < 1.2868131; norm_num))⟩⟩
end Witnesses

section OneSidedSeriesAndSharpness
/-- Power-series expansion of the one-sided GTS Fourier integral in Gamma coefficients. -/
theorem hasSum_oneSidedGTS_gamma_series {β α lam ξ : ℝ}
    (hβ : β < 1) (hα : 0 ≤ α) (hlam : 0 < lam) (hξ : |ξ| < lam) :
    HasSum (fun k : ℕ ↦
      ((α : ℂ) * (Complex.Gamma (((k + 1 : ℕ) : ℂ) - β) / ((k + 1).factorial : ℂ))) *
        ((lam : ℂ) ^ ((β - (k + 1 : ℕ) : ℝ) : ℂ)) * (Complex.I * ξ) ^ (k + 1))
      (∫ y : ℝ, (Complex.exp (Complex.I * ξ * y) - 1) ∂(oneSidedGTSMeasure β α lam)) := by
  have hsum := hasSum_gtsCharExp (μ := 0) (βPos := β) (βNeg := 0) (αPos := α) (αNeg := 0)
    (lamPos := lam) (lamNeg := lam) hβ zero_lt_one hα le_rfl hlam hlam (by simpa using hξ)
  rw [gtsCharExp_eq_add hβ zero_lt_one hα le_rfl hlam hlam ξ] at hsum
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_add, oneSidedGTSMeasure_zero_intensity,
    integral_zero_measure, add_zero] at hsum
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum
  simp only [Finset.sum_range_one, gtsCumulant_zero, Complex.ofReal_zero, zero_div, zero_mul,
    sub_zero] at hshift
  refine hshift.congr_fun fun k ↦ ?_
  rw [show gtsCumulant 0 β 0 α 0 lam lam (k + 1) =
      α * Real.Gamma (((k + 1 : ℕ) : ℝ) - β) / lam ^ (((k + 1 : ℕ) : ℝ) - β) by
        rw [gtsCumulant_succ]; simp,
    Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal, Complex.ofReal_cpow hlam.le,
    div_eq_mul_inv (a := (α : ℂ) * _), ← Complex.cpow_neg,
    show ((((k + 1 : ℕ) : ℝ) - β : ℝ) : ℂ) = ((k + 1 : ℕ) : ℂ) - β by push_cast; ring,
    show -(((k + 1 : ℕ) : ℂ) - (β : ℂ)) = ((β - (k + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring]; ring

private lemma nat_sub_ofReal_ne_zero {β : ℝ} (hβ : β < 1) (hβ0 : β ≠ 0) (m : ℕ) :
    (m : ℂ) - β ≠ 0 := fun h ↦ by
  have hre : (m : ℝ) - β = 0 := by simpa using congrArg Complex.re h
  rcases m.eq_zero_or_pos with rfl | hm <;>
    [exact hβ0 (by simpa using hre); linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]]

private lemma gamma_neg_ne_zero {β : ℝ} (hβ : β < 1) (hβ0 : β ≠ 0) :
    Complex.Gamma (-(β : ℂ)) ≠ 0 := by
  rw [ne_eq, Complex.Gamma_eq_zero_iff]; rintro ⟨m, hm⟩
  exact nat_sub_ofReal_ne_zero hβ hβ0 m (sub_eq_zero.mpr (neg_inj.mp hm).symm)

/-- Generalized binomial-coefficient identity for Gamma ratios when `β < 1` and `β ≠ 0`. -/
theorem gamma_div_factorial_mul_pow_eq_genBinom {β : ℝ} (hβ : β < 1) (hβ0 : β ≠ 0)
    (k : ℕ) (z : ℂ) :
    Complex.Gamma ((k : ℂ) - β) / (Complex.Gamma (-β) * (k.factorial : ℂ)) * z ^ k =
      (∏ j ∈ Finset.range k, ((β : ℂ) - j) / ((j + 1 : ℕ) : ℂ)) * (-z) ^ k := by
  have hΓ0 : Complex.Gamma (-(β : ℂ)) ≠ 0 := gamma_neg_ne_zero hβ hβ0
  induction k with
  | zero => simp [div_self hΓ0]
  | succ m ih =>
    have hΓ_step : Complex.Gamma (((m + 1 : ℕ) : ℂ) - β) =
        ((m : ℂ) - β) * Complex.Gamma ((m : ℂ) - β) := by
      rw [show ((m + 1 : ℕ) : ℂ) - (β : ℂ) = ((m : ℂ) - β) + 1 by push_cast; ring]
      exact Complex.Gamma_add_one ((m : ℂ) - β) (nat_sub_ofReal_ne_zero hβ hβ0 m)
    rw [Finset.prod_range_succ, pow_succ (-z) m, pow_succ z m, hΓ_step, Nat.factorial_succ,
      Nat.cast_mul, show ((m : ℂ) - β) * Complex.Gamma ((m : ℂ) - β) /
        (Complex.Gamma (-β) * (((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ))) * (z ^ m * z) =
        (Complex.Gamma ((m : ℂ) - β) / (Complex.Gamma (-β) * (m.factorial : ℂ)) * z ^ m) *
          ((((m : ℂ) - β) / ((m + 1 : ℕ) : ℂ)) * z) by
        field_simp [hΓ0, Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)], ih]; ring

/-- Generalized binomial-series expansion of the one-sided GTS Fourier integral. -/
theorem hasSum_oneSidedGTS_binomial_series {β α lam ξ : ℝ}
    (hβ : β < 1) (hβ0 : β ≠ 0) (hα : 0 ≤ α) (hlam : 0 < lam) (hξ : |ξ| < lam) :
    HasSum (fun k : ℕ ↦ (α : ℂ) * (lam : ℂ) ^ (β : ℂ) * Complex.Gamma (-β) *
      ((∏ j ∈ Finset.range (k + 1), ((β : ℂ) - j) / ((j + 1 : ℕ) : ℂ)) *
        (-(Complex.I * ξ / lam)) ^ (k + 1)))
      (∫ y : ℝ, (Complex.exp (Complex.I * ξ * y) - 1) ∂(oneSidedGTSMeasure β α lam)) := by
  have hΓ0 := gamma_neg_ne_zero hβ hβ0; have hlam_ne := Complex.ofReal_ne_zero.mpr hlam.ne'
  refine (hasSum_oneSidedGTS_gamma_series hβ hα hlam hξ).congr_fun fun k ↦ ?_
  rw [← gamma_div_factorial_mul_pow_eq_genBinom hβ hβ0 (k + 1) (Complex.I * ξ / lam),
    show (lam : ℂ) ^ ((β - (k + 1 : ℕ) : ℝ) : ℂ) = (lam : ℂ) ^ (β : ℂ) / (lam : ℂ) ^ (k + 1) by
      rw [← Complex.ofReal_cpow hlam.le, ← Complex.ofReal_cpow hlam.le, ← Complex.ofReal_pow,
        ← Real.rpow_natCast, ← Complex.ofReal_div]
      exact congrArg Complex.ofReal (Real.rpow_sub hlam β (k + 1 : ℕ)), div_pow]
  field_simp [hΓ0, pow_ne_zero (k + 1) hlam_ne,
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1)) : ((k + 1).factorial : ℂ) ≠ 0)]

/-- Divergence of the GTS cumulant power series outside `|ξ| < min λ₊ λ₋` at `ξ = 2`. -/
theorem not_summable_gtsCharExp_series_at_two :
    ¬ Summable (fun j : ℕ ↦ ((GTSParams.symmetricHalf.cumulant j : ℂ) / (j.factorial : ℂ)) *
      (Complex.I * (2 : ℂ)) ^ j) := by
  let b (m : ℕ) : ℝ := 2 * Real.Gamma (((2 * (m + 1) : ℕ) : ℝ) - 1 / 2) /
    ((2 * (m + 1)).factorial : ℝ) * (2 : ℝ) ^ (2 * (m + 1))
  have hb (m : ℕ) : 1 ≤ b m := by
    induction m with
    | zero =>
      dsimp only [b]; rw [show (((2 * (0 + 1) : ℕ) : ℝ) - 1 / 2) = 1 / 2 + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
        show Nat.factorial (2 * (0 + 1)) = 2 from rfl]
      norm_num; linarith [Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])]
    | succ m ih =>
      let k : ℕ := 2 * (m + 1)
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ 2 * (m + 1) by omega)
      have hstep : b (m + 1) = b m *
          (4 * ((k : ℝ) + 1 / 2) * ((k : ℝ) - 1 / 2) / (((k : ℝ) + 2) * ((k : ℝ) + 1))) := by
        change b (m + 1) = (2 * Real.Gamma ((k : ℝ) - 1 / 2) / k.factorial * (2 : ℝ) ^ k) * _
        dsimp only [b]; rw [show 2 * (m + 1 + 1) = k + 2 by dsimp [k]; ring,
          show ((k + 2 : ℕ) : ℝ) - 1 / 2 = (((k : ℝ) - 1 / 2) + 1) + 1 by push_cast; ring,
          Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith),
          show (k : ℝ) - 1 / 2 + 1 = (k : ℝ) + 1 / 2 by ring,
          Nat.factorial_succ, Nat.factorial_succ, pow_add]; push_cast
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
          (by linarith : (k : ℝ) + 1 ≠ 0), (by linarith : (k : ℝ) + 2 ≠ 0)]; ring
      rw [hstep]; nlinarith [(one_le_div (by positivity : (0 : ℝ) < ((k : ℝ) + 2) * (k + 1))).mpr
        (by nlinarith : ((k : ℝ) + 2) * (k + 1) ≤ 4 * (k + 1 / 2) * (k - 1 / 2))]
  have hnorm (m : ℕ) : ‖((GTSParams.symmetricHalf.cumulant (2 * (m + 1)) : ℂ) /
      ((2 * (m + 1)).factorial : ℂ)) * (Complex.I * (2 : ℂ)) ^ (2 * (m + 1))‖ = b m := by
    let k : ℕ := 2 * (m + 1); have hk_even : Even k := ⟨m + 1, by dsimp [k]; ring⟩
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ 2 * (m + 1) by omega)
    have hcum : GTSParams.symmetricHalf.cumulant k = 2 * Real.Gamma ((k : ℝ) - 1 / 2) := by
      rw [GTSParams.cumulant_def, gtsCumulant_of_two_le _ _ _ _ _ _ _ (by dsimp [k]; omega)]
      simp [hk_even.neg_one_pow]; ring
    have hpos := mul_pos two_pos (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < k - 1 / 2))
    change ‖((GTSParams.symmetricHalf.cumulant k : ℂ) / k.factorial) * (Complex.I * 2) ^ k‖ =
      2 * Real.Gamma ((k : ℝ) - 1 / 2) / k.factorial * (2 : ℝ) ^ k
    rw [hcum, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      Complex.norm_natCast, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_ofNat]
  intro hs
  linarith [ge_of_tendsto (((tendsto_norm_zero.comp hs.tendsto_atTop_zero).comp
    (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m (hm : N ≤ m) ↦ by omega⟩)).congr hnorm)
    (Eventually.of_forall hb)]

/-- Non-integrability of `(exp(-i ξ y) - 1) α exp(λ y) / y^(1 + β)` on `(0, ∞)` for `ξ ≠ 0`. -/
theorem not_integrableOn_pos_exp_misprint {β α lam ξ : ℝ}
    (hβ : β < 1) (hα : 0 < α) (hlam : 0 < lam) (hξ : ξ ≠ 0) :
    ¬ IntegrableOn (fun y : ℝ ↦ (Complex.exp (-Complex.I * ξ * y) - 1) *
      ((α * Real.exp (lam * y) / y ^ (1 + β) : ℝ) : ℂ)) (Set.Ioi 0) volume := by
  intro hint
  let g (y : ℝ) : ℝ := (1 - Real.cos (ξ * y)) * (α * Real.exp (lam * y) / y ^ (1 + β))
  have hg_int : IntegrableOn g (Ioi 0) volume := by
    refine (Complex.reCLM.integrable_comp hint).neg.congr (ae_of_all _ fun y ↦ ?_)
    change -(((Complex.exp (-Complex.I * (ξ : ℂ) * y) - 1) *
      ((α * Real.exp (lam * y) / y ^ (1 + β) : ℝ) : ℂ)).re) = g y
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re,
      Complex.one_re, show -Complex.I * (ξ : ℂ) * y = ((-(ξ * y) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]; dsimp only [g]; ring
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    exact mul_nonneg (sub_nonneg.mpr (Real.cos_le_one (ξ * y)))
      (div_nonneg (mul_nonneg hα.le (Real.exp_nonneg _)) (Real.rpow_nonneg hy.le _))
  have hξ_pos := abs_pos.mpr hξ; let L : ℝ := Real.pi / |ξ|
  have hL_pos : 0 < L := div_pos Real.pi_pos hξ_pos
  let M : ℝ := ∫ y in Ioi (0 : ℝ), g y; let C : ℝ := L * (α * (lam ^ 3 / 6))
  have hC_pos : 0 < C := by dsimp [C]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (max (|ξ| / (2 * Real.pi)) ((max M 0 + 1) / (2 * L * C)))
  let a : ℝ := (2 * n + 1 / 2) * L; let b : ℝ := (2 * n + 3 / 2) * L
  have ha1 : 1 ≤ a := by
    have h1 := (div_lt_iff₀ (mul_pos two_pos Real.pi_pos)).mp ((le_max_left _ _).trans_lt hn)
    dsimp [a, L]; rw [← mul_div_assoc]
    exact ((lt_div_iff₀ hξ_pos).mpr (by linarith [Real.pi_pos])).le
  have ha_pos : 0 < a := zero_lt_one.trans_le ha1; have hab : a ≤ b := by dsimp [a, b]; linarith
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun _ hy ↦ ha_pos.trans hy.1
  have hlower_pt (y : ℝ) (hy : y ∈ Ioc a b) : α * (lam ^ 3 / 6) * a ≤ g y := by
    have hy_pos : 0 < y := ha_pos.trans hy.1
    have hcos_le : Real.cos (ξ * y) ≤ 0 := by
      rw [← Real.cos_abs, abs_mul, abs_of_pos hy_pos]
      let θ : ℝ := |ξ| * y - Real.pi - n * (2 * Real.pi)
      have hξL : |ξ| * L = Real.pi := mul_div_cancel₀ _ hξ_pos.ne'
      have hcosθ : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
        ⟨by have := mul_lt_mul_of_pos_left hy.1 hξ_pos; dsimp [θ, a] at *; nlinarith,
         by have := mul_le_mul_of_nonneg_left hy.2 hξ_pos.le; dsimp [θ, b] at *; nlinarith⟩
      rw [show |ξ| * y = (θ + Real.pi) + n * (2 * Real.pi) by dsimp [θ]; ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]; linarith
    have hexp_ge : (lam * y) ^ 3 / 6 ≤ Real.exp (lam * y) := by
      have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hlam.le hy_pos.le) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum; nlinarith [mul_nonneg hlam.le hy_pos.le, sq_nonneg (lam * y)]
    have hrpow_le : y ^ (1 + β) ≤ y ^ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (ha1.trans hy.1.le) (by linarith : 1 + β ≤ 2)
    have hfrac : α * (lam ^ 3 / 6) * a ≤ α * Real.exp (lam * y) / y ^ (1 + β) :=
      (mul_le_mul_of_nonneg_left hy.1.le (by positivity)).trans <|
        (show α * (lam ^ 3 / 6) * y = α * ((lam * y) ^ 3 / 6) / y ^ 2 by
          field_simp [hy_pos.ne']).trans_le <|
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge hα.le)
          (sq_nonneg y)).trans <|
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hy_pos _) hrpow_le
    simpa only [g, one_mul] using
      mul_le_mul (by linarith : (1 : ℝ) ≤ 1 - Real.cos (ξ * y)) hfrac (by positivity) (by linarith)
  have hmono := (setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (hg_int.mono_set hsub) measurableSet_Ioc hlower_pt).trans
    (setIntegral_mono_set hg_int hg_nonneg (Eventually.of_forall hsub))
  rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    smul_eq_mul, show b - a = L by dsimp [a, b]; ring] at hmono
  have h1 := (div_lt_iff₀ (mul_pos (mul_pos two_pos hL_pos) hC_pos)).mp
    ((le_max_right _ _).trans_lt hn)
  have h2 : (n : ℝ) * (2 * L * C) < L * (α * (lam ^ 3 / 6) * a) := by
    rw [show L * (α * (lam ^ 3 / 6) * a) = C * a by dsimp [C]; ring]
    dsimp [a]; nlinarith [mul_pos hC_pos hL_pos]
  linarith [le_max_left M 0]

/-- Non-integrability of `id` against `gtsLevyMeasure (1 / 2) (1 / 2) 1 1 0 1` at `λ₊ = 0`. -/
theorem not_integrable_id_gtsLevyMeasure_zero_lam :
    ¬ Integrable id (gtsLevyMeasure (1 / 2) (1 / 2) 1 1 0 1) := by
  intro hint; rw [gtsLevyMeasure_eq_add_neg, integrable_add_measure] at hint
  have heq : oneSidedGTSMeasure (1 / 2) 1 0 = alphaStableLevyMeasure (1 / 2) 1 := by
    rw [oneSidedGTSMeasure_def, alphaStableLevyMeasure_def]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ congrArg ENNReal.ofReal ?_)
    by_cases hx : 0 < x
    · rw [oneSidedGTSDensity_of_pos zero_le_one hx,
        alphaStableLevyDensity_of_pos (by norm_num) (by norm_num) zero_lt_one hx]; simp [add_comm]
    · simp [oneSidedGTSDensity_of_nonpos (not_lt.mp hx),
        alphaStableLevyDensity_of_nonpos (not_lt.mp hx)]
  exact witness_alphaStable_half.2.2 (heq ▸ hint.1)
end OneSidedSeriesAndSharpness

section BilateralGammaWeakLimit
private lemma charFun_map_neg_local (ν : Measure ℝ) (ξ : ℝ) :
    charFun (ν.map Neg.neg) ξ = charFun ν (-ξ) := by
  rw [charFun_apply_real, charFun_apply_real,
    integral_map measurable_neg.aemeasurable (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ congrArg Complex.exp (by push_cast; ring))

/-- Bilateral Gamma convolution identity at `β₊ = β₋ = 0` for `α₊, α₋, λ₊, λ₋ > 0`. -/
theorem gtsMeasure_zero_zero_eq_bilateralGamma_conv (μ : ℝ)
    {αPos αNeg lamPos lamNeg : ℝ} (hαPos : 0 < αPos) (hαNeg : 0 < αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    gtsMeasure μ 0 0 αPos αNeg lamPos lamNeg =
      Measure.dirac μ ∗ (gammaMeasure αPos lamPos ∗ (gammaMeasure αNeg lamNeg).map Neg.neg) := by
  have := isProbabilityMeasure_gtsMeasure μ zero_lt_one zero_lt_one hαPos.le hαNeg.le
    hlamPos hlamNeg
  have := isProbabilityMeasure_gammaMeasure hαPos hlamPos
  have := isProbabilityMeasure_gammaMeasure hαNeg hlamNeg
  have : IsProbabilityMeasure ((gammaMeasure αNeg lamNeg).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  have hz1 : (1 : ℂ) - Complex.I * ξ / lamPos ≠ 0 :=
    fun h ↦ by simpa [Complex.div_ofReal_re] using congrArg Complex.re h
  have hz2 : (1 : ℂ) + Complex.I * ξ / lamNeg ≠ 0 :=
    fun h ↦ by simpa [Complex.div_ofReal_re] using congrArg Complex.re h
  rw [charFun_gtsMeasure μ zero_lt_one zero_lt_one hαPos.le hαNeg.le hlamPos hlamNeg ξ,
    gtsCharExp_zero_zero hαPos.le hαNeg.le hlamPos hlamNeg ξ, bilateralGammaCharExp_def,
    charFun_conv, charFun_conv, charFun_dirac, charFun_map_neg_local,
    TauCeti.Probability.charFun_gammaMeasure hαPos hlamPos ξ,
    TauCeti.Probability.charFun_gammaMeasure hαNeg hlamNeg (-ξ),
    show (1 : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ) / lamNeg = 1 + Complex.I * ξ / lamNeg by
      push_cast; ring,
    Complex.cpow_def_of_ne_zero hz1, Complex.cpow_def_of_ne_zero hz2, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring

/-- Unit-time GTS probability law packaged in `ProbabilityMeasure ℝ`. -/
def gtsProbMeasure (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ)
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) : ProbabilityMeasure ℝ :=
  ⟨gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg,
    isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg⟩

/-- Coercion of `gtsProbMeasure` to `Measure ℝ`. -/
@[simp, grind =] theorem coe_gtsProbMeasure (μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ)
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    (gtsProbMeasure μ βPos βNeg αPos αNeg lamPos lamNeg hβPos hβNeg hαPos hαNeg
      hlamPos hlamNeg : Measure ℝ) = gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg := by rfl

/-- Sequential weak convergence of `gtsProbMeasure` to the Bilateral Gamma boundary law. -/
theorem tendsto_gtsProbMeasure_bilateralGamma {μ αPos αNeg lamPos lamNeg : ℝ}
    {βPos βNeg : ℕ → ℝ} (hβPos : ∀ n, βPos n < 1) (hβNeg : ∀ n, βNeg n < 1)
    (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg) (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg)
    (hlim : Tendsto (fun n ↦ (βNeg n, βPos n)) atTop (𝓝 ((0 : ℝ), (0 : ℝ)))) :
    Tendsto (fun n ↦ gtsProbMeasure μ (βPos n) (βNeg n) αPos αNeg lamPos lamNeg
        (hβPos n) (hβNeg n) hαPos hαNeg hlamPos hlamNeg)
      atTop (𝓝 (gtsProbMeasure μ 0 0 αPos αNeg lamPos lamNeg
        zero_lt_one zero_lt_one hαPos hαNeg hlamPos hlamNeg)) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun ξ ↦ ?_; simp only [coe_gtsProbMeasure]
  rw [charFun_gtsMeasure μ zero_lt_one zero_lt_one hαPos hαNeg hlamPos hlamNeg ξ,
    gtsCharExp_zero_zero hαPos hαNeg hlamPos hlamNeg ξ]
  exact (Complex.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_gtsCharExp_bilateralGamma hαPos hαNeg hlamPos hlamNeg ξ).comp hlim)).congr fun n ↦
      (charFun_gtsMeasure μ (hβPos n) (hβNeg n) hαPos hαNeg hlamPos hlamNeg ξ).symm

/-- Filter weak convergence of `gtsProbMeasure` to the Bilateral Gamma boundary law. -/
theorem tendsto_gtsProbMeasure_nhds_bilateralGamma {μ αPos αNeg lamPos lamNeg : ℝ}
    (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg) (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    Tendsto (fun p : {p : ℝ × ℝ // p.2 < 1 ∧ p.1 < 1} ↦ gtsProbMeasure μ p.1.2 p.1.1 αPos αNeg
        lamPos lamNeg p.2.1 p.2.2 hαPos hαNeg hlamPos hlamNeg)
      (𝓝 ⟨(0, 0), zero_lt_one, zero_lt_one⟩)
      (𝓝 (gtsProbMeasure μ 0 0 αPos αNeg lamPos lamNeg
        zero_lt_one zero_lt_one hαPos hαNeg hlamPos hlamNeg)) :=
  Filter.tendsto_iff_seq_tendsto.mpr fun u hu ↦
    tendsto_gtsProbMeasure_bilateralGamma (fun n ↦ (u n).2.1) (fun n ↦ (u n).2.2)
      hαPos hαNeg hlamPos hlamNeg (continuous_subtype_val.continuousAt.tendsto.comp hu)

/-- Weak convergence of equal-intensity `gtsProbMeasure` to the Variance-Gamma law. -/
theorem tendsto_gtsProbMeasure_varianceGamma {μ α lamPos lamNeg : ℝ}
    (hα : 0 < α) (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    Tendsto (fun p : {p : ℝ × ℝ // p.2 < 1 ∧ p.1 < 1} ↦
        gtsProbMeasure μ p.1.2 p.1.1 α α lamPos lamNeg p.2.1 p.2.2 hα.le hα.le hlamPos hlamNeg)
      (𝓝 ⟨(0, 0), zero_lt_one, zero_lt_one⟩)
      (𝓝 (gtsProbMeasure μ 0 0 α α lamPos lamNeg
        zero_lt_one zero_lt_one hα.le hα.le hlamPos hlamNeg)) ∧
      gtsMeasure μ 0 0 α α lamPos lamNeg =
        Measure.dirac μ ∗ (gammaMeasure α lamPos ∗ (gammaMeasure α lamNeg).map Neg.neg) ∧
      ∀ ξ : ℝ, charFun (gtsMeasure μ 0 0 α α lamPos lamNeg) ξ =
        Complex.exp (varianceGammaCharExp μ α lamPos lamNeg ξ) :=
  ⟨tendsto_gtsProbMeasure_nhds_bilateralGamma hα.le hα.le hlamPos hlamNeg,
    gtsMeasure_zero_zero_eq_bilateralGamma_conv μ hα hα hlamPos hlamNeg, fun ξ ↦ by
      rw [charFun_gtsMeasure μ zero_lt_one zero_lt_one hα.le hα.le hlamPos hlamNeg ξ,
        gtsCharExp_zero_zero hα.le hα.le hlamPos hlamNeg ξ,
        bilateralGammaCharExp_eq_varianceGammaCharExp hlamPos hlamNeg ξ]⟩
end BilateralGammaWeakLimit

section SymmetryAndSkewness
/-- Reflection law of `gtsMeasure` under `Neg.neg`. -/
theorem gtsMeasure_map_neg {μ βPos βNeg αPos αNeg lamPos lamNeg : ℝ}
    (hβPos : βPos < 1) (hβNeg : βNeg < 1) (hαPos : 0 ≤ αPos) (hαNeg : 0 ≤ αNeg)
    (hlamPos : 0 < lamPos) (hlamNeg : 0 < lamNeg) :
    (gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg).map Neg.neg =
      gtsMeasure (-μ) βNeg βPos αNeg αPos lamNeg lamPos := by
  have := isProbabilityMeasure_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg
  have : IsProbabilityMeasure ((gtsMeasure μ βPos βNeg αPos αNeg lamPos lamNeg).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  have := isProbabilityMeasure_gtsMeasure (-μ) hβNeg hβPos hαNeg hαPos hlamNeg hlamPos
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_map_neg_local, charFun_gtsMeasure μ hβPos hβNeg hαPos hαNeg hlamPos hlamNeg (-ξ),
    charFun_gtsMeasure (-μ) hβNeg hβPos hαNeg hαPos hlamNeg hlamPos ξ,
    gtsCharExp_eq_add hβPos hβNeg hαPos hαNeg hlamPos hlamNeg (-ξ),
    gtsCharExp_eq_add hβNeg hβPos hαNeg hαPos hlamNeg hlamPos ξ, neg_neg]
  congr 1; push_cast; ring

/-- Reflection symmetry at `μ = 0` and vanishing skewness under equal tail parameters. -/
theorem gtsMeasure_symmetric_of_eq (μ : ℝ) {β α lam : ℝ}
    (hβ : β < 1) (hα : 0 ≤ α) (hlam : 0 < lam) :
    (gtsMeasure 0 β β α α lam lam).map Neg.neg = gtsMeasure 0 β β α α lam lam ∧
      gtsSkewness μ β β α α lam lam = 0 := by
  refine ⟨by rw [gtsMeasure_map_neg hβ hβ hα hα hlam hlam, neg_zero], ?_⟩
  rw [gtsSkewness_def, gtsCumulant_of_two_le _ _ _ _ _ _ _ (by norm_num)]
  exact div_eq_zero_iff.mpr (Or.inl (by ring))

/-- Negative skewness when `λ₊ > λ₋` under equal stability index `β < 1` and intensity `α > 0`. -/
theorem gtsSkewness_neg_of_lamNeg_lt_lamPos (μ : ℝ) {β α lamPos lamNeg : ℝ}
    (hβ : β < 1) (hα : 0 < α) (hlamNeg : 0 < lamNeg) (hlt : lamNeg < lamPos) :
    gtsSkewness μ β β α α lamPos lamNeg < 0 := by
  have hk2 := gtsCumulant_two_pos (μ := μ) hβ hβ hα.le hα.le (hlamNeg.trans hlt) hlamNeg (.inl hα)
  have h3β : 0 < (3 : ℝ) - β := by linarith
  have hinv_lt := one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hlamNeg _)
    (Real.rpow_lt_rpow hlamNeg.le hlt h3β)
  have hk3 : gtsCumulant μ β β α α lamPos lamNeg 3 < 0 := by
    rw [gtsCumulant_of_two_le _ _ _ _ _ _ _ (by norm_num),
      show α * Real.Gamma (((3 : ℕ) : ℝ) - β) / lamPos ^ (((3 : ℕ) : ℝ) - β) +
        (-1 : ℝ) ^ 3 * (α * Real.Gamma (((3 : ℕ) : ℝ) - β) / lamNeg ^ (((3 : ℕ) : ℝ) - β)) =
        (α * Real.Gamma ((3 : ℝ) - β)) *
          (1 / lamPos ^ ((3 : ℝ) - β) - 1 / lamNeg ^ ((3 : ℝ) - β)) by push_cast; ring]
    exact mul_neg_of_pos_of_neg (mul_pos hα (Real.Gamma_pos_of_pos h3β)) (sub_neg.mpr hinv_lt)
  rw [gtsSkewness_def]; exact div_neg_of_neg_of_pos hk3 (Real.rpow_pos_of_pos hk2 _)

/-- Positive skewness when `λ₊ < λ₋` under equal stability index `β < 1` and intensity `α > 0`. -/
theorem gtsSkewness_pos_of_lamPos_lt_lamNeg (μ : ℝ) {β α lamPos lamNeg : ℝ}
    (hβ : β < 1) (hα : 0 < α) (hlamPos : 0 < lamPos) (hlt : lamPos < lamNeg) :
    0 < gtsSkewness μ β β α α lamPos lamNeg := by
  have hneg := gtsSkewness_neg_of_lamNeg_lt_lamPos μ hβ hα hlamPos hlt
  have hk3 : gtsCumulant μ β β α α lamPos lamNeg 3 = -gtsCumulant μ β β α α lamNeg lamPos 3 := by
    simp only [gtsCumulant_of_two_le _ _ _ _ _ _ _ (by norm_num : 2 ≤ 3)]; ring
  have hk2 : gtsCumulant μ β β α α lamPos lamNeg 2 = gtsCumulant μ β β α α lamNeg lamPos 2 := by
    simp only [gtsCumulant_of_two_le _ _ _ _ _ _ _ le_rfl]; ring
  rw [gtsSkewness_def, hk3, hk2, neg_div]; exact neg_pos.mpr (gtsSkewness_def .. ▸ hneg)

/-- Asymmetry counterexample when `λ₊ = λ₋` but `α₊ ≠ α₋`. -/
theorem erratum_asymmetric_of_lamPos_eq_lamNeg :
    0 < gtsSkewness 0 (1 / 2) (1 / 2) 2 1 1 1 ∧
      (gtsMeasure 0 (1 / 2) (1 / 2) 2 1 1 1).map Neg.neg ≠
        gtsMeasure 0 (1 / 2) (1 / 2) 2 1 1 1 := by
  have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
  have hk2 := gtsCumulant_two_pos (μ := 0) hhalf hhalf
    (by norm_num : (0 : ℝ) ≤ 2) zero_le_one zero_lt_one zero_lt_one (Or.inl zero_lt_two)
  have hk3 : 0 < gtsCumulant 0 (1 / 2) (1 / 2) 2 1 1 1 3 := by
    rw [gtsCumulant_of_two_le _ _ _ _ _ _ _ (by norm_num)]
    simp only [Nat.cast_ofNat, Real.one_rpow, div_one, show (3 : ℝ) - 1 / 2 = 5 / 2 by norm_num]
    linarith [Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
  refine ⟨by rw [gtsSkewness_def]; exact div_pos hk3 (Real.rpow_pos_of_pos hk2 _), fun heq ↦ ?_⟩
  rw [gtsMeasure_map_neg hhalf hhalf (by norm_num) zero_le_one zero_lt_one zero_lt_one,
    neg_zero] at heq
  have hm := congrArg (fun ν : Measure ℝ ↦ ∫ x : ℝ, x ∂ν) heq
  have hmean (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :=
    integral_id_gtsMeasure (μ := 0) hhalf hhalf ha hb zero_lt_one zero_lt_one
  simp only [hmean 1 2 zero_le_one (by norm_num), hmean 2 1 (by norm_num) zero_le_one,
    gtsCumulant_one, Real.one_rpow, div_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hm
  linarith [Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
end SymmetryAndSkewness

end Papers.arxiv_2205_00586
