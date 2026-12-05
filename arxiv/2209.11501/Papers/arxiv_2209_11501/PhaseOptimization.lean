module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cao, Huan Zhang, Zheng Shi, Hong Wang,
   Yaru Fu, Guanghua Yang, Shaodan Ma, "Outage Performance Analysis of HARQ-Aided Multi-RIS
   Systems", arXiv:2209.11501 (v1), https://arxiv.org/abs/2209.11501. Original paper copyright
   (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2209_11501.OutageAnalysis
public import Papers.arxiv_2209_11501.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import TauCeti.Probability.Distributions.NoncentralChiSquared.StochasticOrder

import TauCeti.Probability.Distributions.NoncentralChiSquared.Convolution

/-!
# Phase-Shift Monotonicity, Global Optimality, and Section V Benchmark Verification

This module formalizes outage antitonicity in $\Psi_{gLoS}(\boldsymbol{\theta})$ and the
phase-shift optimization problem $\mathcal{P}$ in Section IV-B1 (`\label{eq_optimal}`, lines
317–329), the Abstract (line 57), Section V (lines 389–401), and Section VI (line 431) of Qi Cao,
Huan Zhang, Zheng Shi, Hong Wang, Yaru Fu, Guanghua Yang, and Shaodan Ma, *Outage Performance
Analysis of HARQ-Aided Multi-RIS Systems* (`arXiv:2209.11501v1`).

## Main declarations

* `Papers.arxiv_2209_11501.MultiRISNetwork.totalGainCDF_le_of_psiGLoS_le`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.totalGainCDF_lt_of_psiGLoS_lt`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.channelGainCDF_le_of_psiGLoS_le`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.channelGainCDF_lt_of_psiGLoS_lt`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.outageProbCC_le_of_psiGLoS_le`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.outageProbCC_lt_of_psiGLoS_lt`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.outageProbTypeI_le_of_psiGLoS_le`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.outageProbTypeI_lt_of_psiGLoS_lt`: Non-strict and
  strict antitonicity of exact CDFs and outage probabilities in $\Psi_{gLoS}(\boldsymbol{\theta})$.
* `Papers.arxiv_2209_11501.MultiRISNetwork.phaseShiftImpactFactor_le_of_psiGLoS_le`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.phaseShiftImpactFactor_lt_of_psiGLoS_lt`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.asympOutageTypeI_le_of_psiGLoS_le`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.asympOutageTypeI_lt_of_psiGLoS_lt`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.asympOutageCC_le_of_psiGLoS_le`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.asympOutageCC_lt_of_psiGLoS_lt`: Non-strict and strict
  antitonicity of the phase-shift impact factor and asymptotic outage probabilities.
* `Papers.arxiv_2209_11501.MultiRISNetwork.maxPsiGLoS`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.optimalPhaseShift`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.feasiblePhaseShift_optimalPhaseShift`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.losRD_mul_exp_optimalPhaseShift_mul_losSR`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.psiGLoS_optimalPhaseShift`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.isGreatest_psiGLoS`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.isLeast_phaseShiftImpactFactor`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.isLeast_asympOutageTypeI`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.isLeast_asympOutageCC`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.isLeast_outageProbCC`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.isLeast_outageProbTypeI`: Closed-form coherent
  LoS-alignment solution $\boldsymbol{\theta}^\ast$ to Problem $\mathcal{P}$ and global optimality
  across all exact and asymptotic metrics.
* `losRD_mul_exp_mul_losSR_eq_losSD_of_psiGLoS_eq_maxPsiGLoS`,
  `exp_phaseShift_eq_exp_optimalPhaseShift_of_psiGLoS_eq_maxPsiGLoS`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.psiGLoS_shift_invariant_of_kappaSD_zero`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.maxPsiGLoS_mono_N`: Converse optimality (uniqueness of
  reflecting-link alignment when direct and reflected LoS paths are active), shift invariance when
  $\kappa^{(s,d)} = 0$, and monotonicity of $\Psi_{gLoS}^\ast$ in element counts $N_k$.
* `Papers.arxiv_2209_11501.complexLoSAlignmentNetwork`,
  `Papers.arxiv_2209_11501.sec5BenchmarkFixedPhaseShift`,
  `Papers.arxiv_2209_11501.sec5Benchmark_strict_outage_chain`,
  `Papers.arxiv_2209_11501.sec5Benchmark_optimal_beats_benchmark`,
  `Papers.arxiv_2209_11501.sec5Benchmark_optimal_beats_fixed`: Concrete non-trivial complex
  branch-wrapping witness and Section V joint non-vacuity and Fig. 5 comparisons.

## Source correspondence

* `HARQ_RIS.tex`:
  * Section IV-B1 (`\label{eq_optimal}`, lines 317–329): antitonicity in
    $\Psi_{gLoS}(\boldsymbol{\theta})$, `MultiRISNetwork.maxPsiGLoS`,
    `MultiRISNetwork.optimalPhaseShift`, `MultiRISNetwork.isGreatest_psiGLoS`, and
    `isLeast_{phaseShiftImpactFactor,asympOutageTypeI,asympOutageCC,outageProbCC,outageProbTypeI}`.
  * Abstract (line 57) and Section VI (`\label{sec:con}`, line 431): converse necessity of
    coherent phase alignment via
    `MultiRISNetwork.losRD_mul_exp_mul_losSR_eq_losSD_of_psiGLoS_eq_maxPsiGLoS`.
  * Section V (`\label{sec:num}`, lines 389–401, Fig. 5): `sec5BenchmarkFixedPhaseShift`,
    `sec5Benchmark_strict_outage_chain`, `sec5Benchmark_optimal_beats_benchmark`,
    `sec5Benchmark_optimal_beats_fixed`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace Papers.arxiv_2209_11501

/-! ### Strict Stochastic Ordering of Noncentral Chi-Squared CDFs in Noncentrality -/

/-- Strict monotonicity of the noncentral $\chi^2$ CDF with respect to its noncentrality parameter
for positive degrees of freedom $k > 0$ and threshold $z > 0$: if $l_1 < l_2$, then
$\mathrm{cdf}(\chi^2_k(l_2), z) < \mathrm{cdf}(\chi^2_k(l_1), z)$. -/
private theorem cdf_noncentralChiSquaredMeasure_lt_of_lt {k : ℝ} (hk : 0 < k)
    {l₁ l₂ : ℝ≥0} (hl : l₁ < l₂) {z : ℝ} (hz : 0 < z) :
    cdf (TauCeti.Probability.noncentralChiSquaredMeasure k l₂) z <
      cdf (TauCeti.Probability.noncentralChiSquaredMeasure k l₁) z := by
  let μ := TauCeti.Probability.noncentralChiSquaredMeasure k l₁
  let ν := TauCeti.Probability.noncentralChiSquaredMeasure 0 (l₂ - l₁)
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure hk.le l₁
  let _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure le_rfl (l₂ - l₁)
  have hconv : μ ∗ ν = TauCeti.Probability.noncentralChiSquaredMeasure k l₂ := by
    rw [TauCeti.Probability.noncentralChiSquaredMeasure_conv_noncentralChiSquaredMeasure
      hk.le le_rfl l₁ (l₂ - l₁), add_zero, add_tsub_cancel_of_le hl.le]
  rw [← hconv]
  have hdiff_ne : l₂ - l₁ ≠ 0 := (tsub_pos_of_lt hl).ne'
  have hhalf_le : z / 2 ≤ z := half_le_self hz.le
  have hhalf_nonneg : 0 ≤ z / 2 := (half_pos hz).le
  have hhalf_lt : z / 2 < z := half_lt_self hz
  have hμ_strict : cdf μ (z / 2) < cdf μ z :=
    TauCeti.Probability.strictMonoOn_cdf_noncentralChiSquaredMeasure
      hk.le (Or.inl hk.ne') hhalf_nonneg hz.le hhalf_lt
  have hν_lt_one_real : cdf ν (z / 2) < 1 :=
    TauCeti.Probability.cdf_noncentralChiSquaredMeasure_lt_one le_rfl (Or.inr hdiff_ne) (z / 2)
  have hν_lt_one : ν (Iic (z / 2)) < 1 := by
    have hfin : ν (Iic (z / 2)) ≠ ∞ := measure_ne_top ν _
    rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, ← cdf_eq_real, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hν_lt_one_real
  have hμ_Ioc_pos : 0 < μ.real (Ioc (z / 2) z) := by
    rw [Measure.measureReal_Ioc_eq_cdf_sub μ hhalf_le]
    linarith
  have hμ_Ioc_ne_zero : μ (Ioc (z / 2) z) ≠ 0 := by
    intro hzero
    simp [measureReal_def, hzero] at hμ_Ioc_pos
  have hμ_Ioc_ne_top : μ (Ioc (z / 2) z) ≠ ∞ := measure_ne_top μ _
  have hμ_Iic_half_ne_top : μ (Iic (z / 2)) ≠ ∞ := measure_ne_top μ _
  have hμ_Iic_eq : μ (Iic z) = μ (Iic (z / 2)) + μ (Ioc (z / 2) z) := by
    have hunion : Iic (z / 2) ∪ Ioc (z / 2) z = Iic z := Set.Iic_union_Ioc_eq_Iic hhalf_le
    have hdisj : Disjoint (Iic (z / 2)) (Ioc (z / 2) z) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact not_lt_of_ge hx1 hx2.1
    rw [← hunion, measure_union hdisj measurableSet_Ioc]
  let f : ℝ → ℝ≥0∞ := (Iic z).indicator (fun _ ↦ 1)
  have hf_meas : Measurable f := measurable_one.indicator measurableSet_Iic
  let g : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ y : ℝ, f (x + y) ∂ν
  have hconv_Iic : (μ ∗ ν) (Iic z) = ∫⁻ x : ℝ, g x ∂μ := by
    rw [← lintegral_indicator_one measurableSet_Iic]
    exact Measure.lintegral_conv hf_meas
  have hν_ae_nonneg : ∀ᵐ y ∂ν, 0 ≤ y :=
    TauCeti.Probability.ae_nonneg_noncentralChiSquaredMeasure 0 (l₂ - l₁)
  have hg_zero_of_gt : ∀ x : ℝ, z < x → g x = 0 := by
    intro x hx
    have hzero : (fun y : ℝ ↦ f (x + y)) =ᵐ[ν] 0 := by
      filter_upwards [hν_ae_nonneg] with y hy
      have hgt : ¬ x + y ≤ z := by linarith
      simp [f, hgt]
    simp only [g, lintegral_congr_ae hzero, Pi.zero_apply, lintegral_zero]
  have hg_le_one : ∀ x : ℝ, g x ≤ 1 := by
    intro x
    calc
      g x = ∫⁻ y : ℝ, f (x + y) ∂ν := rfl
      _ ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂ν := lintegral_mono fun y ↦ by
            by_cases hxy : x + y ≤ z <;> simp [f, hxy]
      _ = 1 := by simp
  have hg_le_half_of_Ioc : ∀ x : ℝ, x ∈ Ioc (z / 2) z → g x ≤ ν (Iic (z / 2)) := by
    intro x hx
    have hle : (fun y : ℝ ↦ f (x + y)) ≤ᵐ[ν] (Iic (z / 2)).indicator (fun _ ↦ 1) := by
      filter_upwards [hν_ae_nonneg] with y hy
      by_cases hxy : x + y ≤ z
      · have hy_half : y ≤ z / 2 := by linarith [hx.1]
        simp [f, hxy, hy_half]
      · simp [f, hxy]
    calc
      g x = ∫⁻ y : ℝ, f (x + y) ∂ν := rfl
      _ ≤ ∫⁻ y : ℝ, (Iic (z / 2)).indicator (fun _ ↦ 1) y ∂ν := lintegral_mono_ae hle
      _ = ν (Iic (z / 2)) := lintegral_indicator_one measurableSet_Iic
  have hint_compl : ∫⁻ x in (Iic z)ᶜ, g x ∂μ = 0 := by
    refine setLIntegral_eq_zero measurableSet_Iic.compl fun x hx ↦ ?_
    exact hg_zero_of_gt x (by simpa [Set.mem_Iic] using hx)
  have hint_split :
      ∫⁻ x in Iic z, g x ∂μ =
        (∫⁻ x in Iic (z / 2), g x ∂μ) + ∫⁻ x in Ioc (z / 2) z, g x ∂μ := by
    have hadd := (lintegral_add_compl (μ := μ.restrict (Iic z)) g
      (measurableSet_Iic (a := z / 2))).symm
    have hleft :
        (μ.restrict (Iic z)).restrict (Iic (z / 2)) = μ.restrict (Iic (z / 2)) := by
      rw [Measure.restrict_restrict measurableSet_Iic]
      congr 1
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, and_iff_left_iff_imp]
      exact fun hx ↦ hx.trans hhalf_le
    have hright :
        (μ.restrict (Iic z)).restrict (Iic (z / 2))ᶜ = μ.restrict (Ioc (z / 2) z) := by
      rw [Measure.restrict_restrict measurableSet_Iic.compl]
      congr 1
      ext x
      simp [Set.mem_Ioc, and_comm]
    rwa [hleft, hright] at hadd
  have h1 : ∫⁻ x in Iic (z / 2), g x ∂μ ≤ μ (Iic (z / 2)) := by
    calc
      ∫⁻ x in Iic (z / 2), g x ∂μ
        ≤ ∫⁻ _ in Iic (z / 2), (1 : ℝ≥0∞) ∂μ := setLIntegral_mono_ae' measurableSet_Iic
            (Filter.Eventually.of_forall fun x _ ↦ hg_le_one x)
      _ = μ (Iic (z / 2)) := by simp
  have h2 : ∫⁻ x in Ioc (z / 2) z, g x ∂μ ≤ ν (Iic (z / 2)) * μ (Ioc (z / 2) z) := by
    calc
      ∫⁻ x in Ioc (z / 2) z, g x ∂μ
        ≤ ∫⁻ _ in Ioc (z / 2) z, ν (Iic (z / 2)) ∂μ := setLIntegral_mono_ae' measurableSet_Ioc
            (Filter.Eventually.of_forall fun x hx ↦ hg_le_half_of_Ioc x hx)
      _ = ν (Iic (z / 2)) * μ (Ioc (z / 2) z) := setLIntegral_const _ _
  have hstrict : (μ ∗ ν) (Iic z) < μ (Iic z) := by
    rw [hconv_Iic, ← lintegral_add_compl g measurableSet_Iic, hint_compl, add_zero, hint_split,
      hμ_Iic_eq]
    have hmul_lt : ν (Iic (z / 2)) * μ (Ioc (z / 2) z) < μ (Ioc (z / 2) z) := by
      simpa only [one_mul, mul_comm] using
        ENNReal.mul_lt_mul_right hμ_Ioc_ne_zero hμ_Ioc_ne_top hν_lt_one
    calc
      (∫⁻ x in Iic (z / 2), g x ∂μ) + ∫⁻ x in Ioc (z / 2) z, g x ∂μ
        ≤ μ (Iic (z / 2)) + ν (Iic (z / 2)) * μ (Ioc (z / 2) z) := add_le_add h1 h2
      _ < μ (Iic (z / 2)) + μ (Ioc (z / 2) z) :=
          ENNReal.add_lt_add_left hμ_Iic_half_ne_top hmul_lt
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def]
  exact ENNReal.toReal_strict_mono (measure_ne_top μ _) hstrict

namespace MultiRISNetwork

variable {K : ℕ}

/-! ### Monotonicity in $\Psi_{gLoS}(\boldsymbol{\theta})$ -/

/-- Non-strict antitonicity of `totalGainCDF` in $\Psi_{gLoS}(\boldsymbol{\theta})$ for all
$L \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem totalGainCDF_le_of_psiGLoS_le (net : MultiRISNetwork K)
    {θ₁ θ₂ : net.PhaseShift} (h : net.psiGLoS θ₁ ≤ net.psiGLoS θ₂) (L : ℕ) (x : ℝ) :
    net.totalGainCDF θ₂ L x ≤ net.totalGainCDF θ₁ L x := by
  rcases eq_or_ne L 0 with rfl | hL_ne
  · simp only [totalGainCDF_def, totalGainCDFTerm_def, xiParam_def, Nat.cast_zero, zero_mul,
      zero_div, le_rfl]
  · have hL : 0 < L := Nat.pos_of_ne_zero hL_ne
    rw [net.totalGainCDF_eq_cdf_noncentralChiSquaredMeasure θ₁ hL x,
      net.totalGainCDF_eq_cdf_noncentralChiSquaredMeasure θ₂ hL x]
    refine TauCeti.Probability.cdf_noncentralChiSquaredMeasure_le
      (by positivity : 0 ≤ 2 * (L : ℝ)) le_rfl (Real.toNNReal_le_toNNReal ?_) _
    rw [xiParam_def, xiParam_def]
    gcongr
    exact net.psiGNLoS_pos.le

/-- Strict antitonicity of `totalGainCDF` in $\Psi_{gLoS}(\boldsymbol{\theta})$ for $L \ge 1$ and
$x > 0$. -/
theorem totalGainCDF_lt_of_psiGLoS_lt (net : MultiRISNetwork K)
    {θ₁ θ₂ : net.PhaseShift} (h : net.psiGLoS θ₁ < net.psiGLoS θ₂) {L : ℕ} (hL : 0 < L)
    {x : ℝ} (hx : 0 < x) :
    net.totalGainCDF θ₂ L x < net.totalGainCDF θ₁ L x := by
  rw [net.totalGainCDF_eq_cdf_noncentralChiSquaredMeasure θ₁ hL x,
    net.totalGainCDF_eq_cdf_noncentralChiSquaredMeasure θ₂ hL x]
  have hk : 0 < 2 * (L : ℝ) := by positivity
  have hz : 0 < x / (net.psiGNLoS / 2) := div_pos hx (half_pos net.psiGNLoS_pos)
  have hxi2_pos : 0 < 2 * net.xiParam θ₂ L := by
    rw [xiParam_def]
    exact mul_pos zero_lt_two
      (div_pos (mul_pos (Nat.cast_pos.mpr hL) ((net.psiGLoS_nonneg θ₁).trans_lt h))
        net.psiGNLoS_pos)
  have hxi_lt : 2 * net.xiParam θ₁ L < 2 * net.xiParam θ₂ L := by
    rw [xiParam_def, xiParam_def]
    have hL_pos : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
    have hgn : 0 < net.psiGNLoS := net.psiGNLoS_pos
    gcongr
  have hl : Real.toNNReal (2 * net.xiParam θ₁ L) < Real.toNNReal (2 * net.xiParam θ₂ L) :=
    (Real.toNNReal_lt_toNNReal_iff hxi2_pos).mpr hxi_lt
  exact cdf_noncentralChiSquaredMeasure_lt_of_lt hk hl hz

/-- Non-strict antitonicity of `channelGainCDF` in $\Psi_{gLoS}(\boldsymbol{\theta})$. -/
theorem channelGainCDF_le_of_psiGLoS_le (net : MultiRISNetwork K)
    {θ₁ θ₂ : net.PhaseShift} (h : net.psiGLoS θ₁ ≤ net.psiGLoS θ₂) (x : ℝ) :
    net.channelGainCDF θ₂ x ≤ net.channelGainCDF θ₁ x := by
  rw [← net.totalGainCDF_one_eq_channelGainCDF θ₁ x, ← net.totalGainCDF_one_eq_channelGainCDF θ₂ x]
  exact net.totalGainCDF_le_of_psiGLoS_le h 1 x

/-- Strict antitonicity of `channelGainCDF` in $\Psi_{gLoS}(\boldsymbol{\theta})$ for $x > 0$. -/
theorem channelGainCDF_lt_of_psiGLoS_lt (net : MultiRISNetwork K)
    {θ₁ θ₂ : net.PhaseShift} (h : net.psiGLoS θ₁ < net.psiGLoS θ₂) {x : ℝ} (hx : 0 < x) :
    net.channelGainCDF θ₂ x < net.channelGainCDF θ₁ x := by
  rw [← net.totalGainCDF_one_eq_channelGainCDF θ₁ x, ← net.totalGainCDF_one_eq_channelGainCDF θ₂ x]
  exact net.totalGainCDF_lt_of_psiGLoS_lt h Nat.one_pos hx

/-- Non-strict antitonicity of `outageProbCC` in $\Psi_{gLoS}(\boldsymbol{\theta})$. -/
theorem outageProbCC_le_of_psiGLoS_le (net : MultiRISNetwork K)
    {θ₁ θ₂ : net.PhaseShift} (h : net.psiGLoS θ₁ ≤ net.psiGLoS θ₂) (L : ℕ) (R rho : ℝ) :
    net.outageProbCC θ₂ L R rho ≤ net.outageProbCC θ₁ L R rho := by
  rw [outageProbCC_def, outageProbCC_def]
  exact net.totalGainCDF_le_of_psiGLoS_le h L (outageThreshold R rho)

/-- Strict antitonicity of `outageProbCC` in $\Psi_{gLoS}(\boldsymbol{\theta})$ for $L \ge 1$,
$R > 0$, and $\rho > 0$. -/
theorem outageProbCC_lt_of_psiGLoS_lt (net : MultiRISNetwork K)
    {θ₁ θ₂ : net.PhaseShift} (h : net.psiGLoS θ₁ < net.psiGLoS θ₂) {L : ℕ} (hL : 0 < L)
    {R rho : ℝ} (hR : 0 < R) (hrho : 0 < rho) :
    net.outageProbCC θ₂ L R rho < net.outageProbCC θ₁ L R rho := by
  rw [outageProbCC_def, outageProbCC_def]
  exact net.totalGainCDF_lt_of_psiGLoS_lt h hL (outageThreshold_pos hR hrho)

/-- Non-strict antitonicity of `outageProbTypeI` in $\Psi_{gLoS}(\boldsymbol{\theta})$. -/
theorem outageProbTypeI_le_of_psiGLoS_le (net : MultiRISNetwork K)
    {θ₁ θ₂ : net.PhaseShift} (h : net.psiGLoS θ₁ ≤ net.psiGLoS θ₂) (L : ℕ) (R rho : ℝ) :
    net.outageProbTypeI θ₂ L R rho ≤ net.outageProbTypeI θ₁ L R rho := by
  rw [outageProbTypeI_def, outageProbTypeI_def]
  exact pow_le_pow_left₀ (net.channelGainCDF_nonneg θ₂ _)
    (net.channelGainCDF_le_of_psiGLoS_le h (outageThreshold R rho)) L

/-- Strict antitonicity of `outageProbTypeI` in $\Psi_{gLoS}(\boldsymbol{\theta})$ for $L \ge 1$,
$R > 0$, and $\rho > 0$. -/
theorem outageProbTypeI_lt_of_psiGLoS_lt (net : MultiRISNetwork K)
    {θ₁ θ₂ : net.PhaseShift} (h : net.psiGLoS θ₁ < net.psiGLoS θ₂) {L : ℕ} (hL : 0 < L)
    {R rho : ℝ} (hR : 0 < R) (hrho : 0 < rho) :
    net.outageProbTypeI θ₂ L R rho < net.outageProbTypeI θ₁ L R rho := by
  rw [outageProbTypeI_def, outageProbTypeI_def]
  exact pow_lt_pow_left₀
    (net.channelGainCDF_lt_of_psiGLoS_lt h (outageThreshold_pos hR hrho))
    (net.channelGainCDF_nonneg θ₂ _) hL.ne'

/-- Non-strict antitonicity of `phaseShiftImpactFactor` in $\Psi_{gLoS}(\boldsymbol{\theta})$. -/
theorem phaseShiftImpactFactor_le_of_psiGLoS_le (net : MultiRISNetwork K)
    {θ₁ θ₂ : net.PhaseShift} (h : net.psiGLoS θ₁ ≤ net.psiGLoS θ₂) (L : ℕ) :
    net.phaseShiftImpactFactor θ₂ L ≤ net.phaseShiftImpactFactor θ₁ L := by
  rw [phaseShiftImpactFactor_def, phaseShiftImpactFactor_def]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (Real.rpow_nonneg net.psiGNLoS_pos.le _)
  have hdiv := div_le_div_of_nonneg_right h net.psiGNLoS_pos.le
  have hmul := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg L)
  linarith

/-- Strict antitonicity of `phaseShiftImpactFactor` in $\Psi_{gLoS}(\boldsymbol{\theta})$ for
$L \ge 1$. -/
theorem phaseShiftImpactFactor_lt_of_psiGLoS_lt (net : MultiRISNetwork K)
    {θ₁ θ₂ : net.PhaseShift} (h : net.psiGLoS θ₁ < net.psiGLoS θ₂) {L : ℕ} (hL : 0 < L) :
    net.phaseShiftImpactFactor θ₂ L < net.phaseShiftImpactFactor θ₁ L := by
  rw [phaseShiftImpactFactor_def, phaseShiftImpactFactor_def]
  refine mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr ?_)
    (Real.rpow_pos_of_pos net.psiGNLoS_pos _)
  have hdiv := div_lt_div_of_pos_right h net.psiGNLoS_pos
  have hmul := mul_lt_mul_of_pos_left hdiv (Nat.cast_pos.mpr hL)
  linarith

/-- Non-strict antitonicity of `asympOutageTypeI` in $\Psi_{gLoS}(\boldsymbol{\theta})$ for
$R \ge 0$ and $\rho > 0$. -/
theorem asympOutageTypeI_le_of_psiGLoS_le (net : MultiRISNetwork K)
    {θ₁ θ₂ : net.PhaseShift} (h : net.psiGLoS θ₁ ≤ net.psiGLoS θ₂) (L : ℕ)
    {R rho : ℝ} (hR : 0 ≤ R) (hrho : 0 < rho) :
    net.asympOutageTypeI θ₂ L R rho ≤ net.asympOutageTypeI θ₁ L R rho := by
  rw [asympOutageTypeI_def, asympOutageTypeI_def]
  refine mul_le_mul_of_nonneg_right ?_
    (pow_nonneg (div_nonneg (outageThreshold_nonneg hR hrho) net.psiGNLoS_pos.le) L)
  have hdiv := div_le_div_of_nonneg_right h net.psiGNLoS_pos.le
  have hmul := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg L)
  exact Real.exp_le_exp.mpr (by linarith)

/-- Strict antitonicity of `asympOutageTypeI` in $\Psi_{gLoS}(\boldsymbol{\theta})$ for
$L \ge 1$, $R > 0$, and $\rho > 0$. -/
theorem asympOutageTypeI_lt_of_psiGLoS_lt (net : MultiRISNetwork K)
    {θ₁ θ₂ : net.PhaseShift} (h : net.psiGLoS θ₁ < net.psiGLoS θ₂) {L : ℕ} (hL : 0 < L)
    {R rho : ℝ} (hR : 0 < R) (hrho : 0 < rho) :
    net.asympOutageTypeI θ₂ L R rho < net.asympOutageTypeI θ₁ L R rho := by
  rw [net.asympOutageTypeI_eq_factorization θ₁ L hR hrho,
    net.asympOutageTypeI_eq_factorization θ₂ L hR hrho]
  exact mul_lt_mul_of_pos_right (net.phaseShiftImpactFactor_lt_of_psiGLoS_lt h hL)
    (Real.rpow_pos_of_pos (mul_pos (codingGainTypeI_pos hR) hrho) _)

/-- Non-strict antitonicity of `asympOutageCC` in $\Psi_{gLoS}(\boldsymbol{\theta})$ for $R \ge 0$
and $\rho > 0$. -/
theorem asympOutageCC_le_of_psiGLoS_le (net : MultiRISNetwork K)
    {θ₁ θ₂ : net.PhaseShift} (h : net.psiGLoS θ₁ ≤ net.psiGLoS θ₂) (L : ℕ)
    {R rho : ℝ} (hR : 0 ≤ R) (hrho : 0 < rho) :
    net.asympOutageCC θ₂ L R rho ≤ net.asympOutageCC θ₁ L R rho := by
  rw [asympOutageCC_eq_asympOutageTypeI_div_Gamma, asympOutageCC_eq_asympOutageTypeI_div_Gamma]
  exact div_le_div_of_nonneg_right (net.asympOutageTypeI_le_of_psiGLoS_le h L hR hrho)
    (Real.Gamma_pos_of_pos (by positivity)).le

/-- Strict antitonicity of `asympOutageCC` in $\Psi_{gLoS}(\boldsymbol{\theta})$ for $L \ge 1$,
$R > 0$, and $\rho > 0$. -/
theorem asympOutageCC_lt_of_psiGLoS_lt (net : MultiRISNetwork K)
    {θ₁ θ₂ : net.PhaseShift} (h : net.psiGLoS θ₁ < net.psiGLoS θ₂) {L : ℕ} (hL : 0 < L)
    {R rho : ℝ} (hR : 0 < R) (hrho : 0 < rho) :
    net.asympOutageCC θ₂ L R rho < net.asympOutageCC θ₁ L R rho := by
  rw [asympOutageCC_eq_asympOutageTypeI_div_Gamma, asympOutageCC_eq_asympOutageTypeI_div_Gamma]
  exact div_lt_div_of_pos_right (net.asympOutageTypeI_lt_of_psiGLoS_lt h hL hR hrho)
    (Real.Gamma_pos_of_pos (by positivity))

/-! ### Closed-Form Optimal Phase Shift $\boldsymbol{\theta}^\ast$ and Global Optimality -/

/-- Maximum achievable LoS power
$\Psi_{gLoS}^\ast = \Bigl(\sqrt{\frac{\beta^{(s,d)}\kappa^{(s,d)}}{\kappa^{(s,d)} + 1}} +
\sum_{k \in K} N_k
\sqrt{\frac{\beta_k^{(r,d)}\beta_k^{(s,r)}\kappa_k^{(r,d)}}{\kappa_k^{(r,d)} + 1}}\Bigr)^2$. -/
def maxPsiGLoS (net : MultiRISNetwork K) : ℝ :=
  (Real.sqrt (net.betaSD * net.kappaSD / (net.kappaSD + 1)) +
    ∑ k : Fin K, (net.N k : ℝ) *
      Real.sqrt (net.betaRD k * net.betaSR k * net.kappaRD k / (net.kappaRD k + 1))) ^ 2

/-- Defining formula for `maxPsiGLoS`. -/
theorem maxPsiGLoS_def (net : MultiRISNetwork K) :
    net.maxPsiGLoS =
      (Real.sqrt (net.betaSD * net.kappaSD / (net.kappaSD + 1)) +
        ∑ k : Fin K, (net.N k : ℝ) *
          Real.sqrt (net.betaRD k * net.betaSR k * net.kappaRD k / (net.kappaRD k + 1))) ^ 2 :=
  (rfl)

/-- Increasing the RIS element counts $N_k$ with fixed path losses and Rician factors increases the
maximum achievable LoS power `maxPsiGLoS`. -/
theorem maxPsiGLoS_mono_N {net₁ net₂ : MultiRISNetwork K} (hN : ∀ k, net₁.N k ≤ net₂.N k)
    (hbetaSD : net₁.betaSD = net₂.betaSD) (hbetaSR : net₁.betaSR = net₂.betaSR)
    (hbetaRD : net₁.betaRD = net₂.betaRD) (hkappaSD : net₁.kappaSD = net₂.kappaSD)
    (hkappaRD : net₁.kappaRD = net₂.kappaRD) :
    net₁.maxPsiGLoS ≤ net₂.maxPsiGLoS := by
  rw [maxPsiGLoS_def, maxPsiGLoS_def, hbetaSD, hbetaSR, hbetaRD, hkappaSD, hkappaRD]
  refine pow_le_pow_left₀ ?_ ?_ 2
  · exact add_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  · refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) _
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN k)) (Real.sqrt_nonneg _)

/-- Triangle-inequality upper bound on the modulus of `losMean θ` for any phase-shift
configuration $\boldsymbol{\theta}$. -/
theorem norm_losMean_le (net : MultiRISNetwork K) (θ : net.PhaseShift) :
    ‖net.losMean θ‖ ≤
      Real.sqrt (net.betaSD * net.kappaSD / (net.kappaSD + 1)) +
        ∑ k : Fin K, (net.N k : ℝ) *
          Real.sqrt (net.betaRD k * net.betaSR k * net.kappaRD k / (net.kappaRD k + 1)) := by
  rw [losMean_def]
  have hsd : ‖(Real.sqrt (net.betaSD * net.kappaSD / (net.kappaSD + 1)) : ℂ) * net.losSD‖ =
      Real.sqrt (net.betaSD * net.kappaSD / (net.kappaSD + 1)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), net.norm_losSD,
      mul_one]
  have href : ∀ (k : Fin K) (n : Fin (net.N k)),
      ‖(Real.sqrt (net.betaRD k * net.betaSR k * net.kappaRD k / (net.kappaRD k + 1)) : ℂ) *
          net.losRD k n * Complex.exp (Complex.I * (θ k n : ℂ)) * net.losSR k n‖ =
        Real.sqrt (net.betaRD k * net.betaSR k * net.kappaRD k / (net.kappaRD k + 1)) := by
    intro k n
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), net.norm_losRD k n, net.norm_losSR k n,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one, mul_one]
  calc
    ‖(Real.sqrt (net.betaSD * net.kappaSD / (net.kappaSD + 1)) : ℂ) * net.losSD +
        ∑ k : Fin K, ∑ n : Fin (net.N k),
          (Real.sqrt (net.betaRD k * net.betaSR k * net.kappaRD k / (net.kappaRD k + 1)) : ℂ) *
            net.losRD k n * Complex.exp (Complex.I * (θ k n : ℂ)) * net.losSR k n‖
      ≤ ‖(Real.sqrt (net.betaSD * net.kappaSD / (net.kappaSD + 1)) : ℂ) * net.losSD‖ +
          ‖∑ k : Fin K, ∑ n : Fin (net.N k),
            (Real.sqrt (net.betaRD k * net.betaSR k * net.kappaRD k / (net.kappaRD k + 1)) : ℂ) *
              net.losRD k n * Complex.exp (Complex.I * (θ k n : ℂ)) * net.losSR k n‖ :=
        norm_add_le _ _
    _ ≤ Real.sqrt (net.betaSD * net.kappaSD / (net.kappaSD + 1)) +
          ∑ k : Fin K, ∑ n : Fin (net.N k),
            ‖(Real.sqrt (net.betaRD k * net.betaSR k * net.kappaRD k / (net.kappaRD k + 1)) : ℂ) *
              net.losRD k n * Complex.exp (Complex.I * (θ k n : ℂ)) * net.losSR k n‖ := by
        rw [hsd]
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ norm_sum_le _ _)
    _ = Real.sqrt (net.betaSD * net.kappaSD / (net.kappaSD + 1)) +
          ∑ k : Fin K, (net.N k : ℝ) *
            Real.sqrt (net.betaRD k * net.betaSR k * net.kappaRD k / (net.kappaRD k + 1)) := by
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [href k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Universal upper bound $\Psi_{gLoS}(\boldsymbol{\theta}) \le \Psi_{gLoS}^\ast$ for every
phase-shift configuration $\boldsymbol{\theta}$. -/
theorem psiGLoS_le_maxPsiGLoS (net : MultiRISNetwork K) (θ : net.PhaseShift) :
    net.psiGLoS θ ≤ net.maxPsiGLoS := by
  rw [psiGLoS_def, maxPsiGLoS_def]
  exact pow_le_pow_left₀ (norm_nonneg _) (net.norm_losMean_le θ) 2

/-- Optimal coherent phase-shift configuration $\boldsymbol{\theta}^\ast \in [0, 2\pi]^{\sum N_k}$
aligning each reflecting link's LoS phase with the direct link LoS phase $\bar{h}^{s,d}$, i.e.,
$\theta_{k,n}^\ast \equiv \arg(\bar{h}^{s,d} / (\bar{h}_{k,n}^{(r,d)} \bar{h}_{k,n}^{(s,r)}))
\pmod{2\pi}$ mapped into $[0, 2\pi]$. -/
def optimalPhaseShift (net : MultiRISNetwork K) : net.PhaseShift :=
  fun k n ↦
    let w := net.losSD / (net.losRD k n * net.losSR k n)
    if 0 ≤ w.arg then w.arg else w.arg + 2 * Real.pi

/-- Evaluation formula for `optimalPhaseShift` at `(k, n)`. -/
theorem optimalPhaseShift_apply (net : MultiRISNetwork K) (k : Fin K) (n : Fin (net.N k)) :
    net.optimalPhaseShift k n =
      let w := net.losSD / (net.losRD k n * net.losSR k n)
      if 0 ≤ w.arg then w.arg else w.arg + 2 * Real.pi :=
  (rfl)

/-- The optimal phase-shift configuration $\boldsymbol{\theta}^\ast$ satisfies the physical domain
constraint $0 \le \theta_{k,n}^\ast \le 2\pi$ for all `k` and `n`. -/
theorem feasiblePhaseShift_optimalPhaseShift (net : MultiRISNetwork K) :
    net.FeasiblePhaseShift net.optimalPhaseShift := by
  rw [feasiblePhaseShift_iff]
  intro k n
  rw [optimalPhaseShift_apply]
  dsimp only
  set w := net.losSD / (net.losRD k n * net.losSR k n)
  have hlow : -Real.pi < w.arg := Complex.neg_pi_lt_arg w
  have hhigh : w.arg ≤ Real.pi := Complex.arg_le_pi w
  have hpi : 0 < Real.pi := Real.pi_pos
  split_ifs with h
  · exact ⟨h, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

/-- At the optimal phase shift $\theta_{k,n}^\ast$, the complex exponential $e^{j\theta_{k,n}^\ast}$
equals $\bar{h}^{s,d} / (\bar{h}_{k,n}^{(r,d)} \bar{h}_{k,n}^{(s,r)})$. -/
theorem exp_optimalPhaseShift (net : MultiRISNetwork K) (k : Fin K) (n : Fin (net.N k)) :
    Complex.exp (Complex.I * (net.optimalPhaseShift k n : ℂ)) =
      net.losSD / (net.losRD k n * net.losSR k n) := by
  rw [optimalPhaseShift_apply]
  dsimp only
  set w := net.losSD / (net.losRD k n * net.losSR k n)
  have hnorm_w : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_div, norm_mul, net.norm_losSD, net.norm_losRD k n, net.norm_losSR k n, mul_one,
      div_one]
  have hexp_arg : Complex.exp (Complex.I * (w.arg : ℂ)) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hnorm_w, Complex.ofReal_one, one_mul, mul_comm _ Complex.I] at h
    exact h
  split_ifs with h
  · exact hexp_arg
  · have hshift : Complex.I * ((w.arg + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (w.arg : ℂ) + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [hshift, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hexp_arg]

/-- Under `optimalPhaseShift`, every reflecting link's LoS direction aligns identically with the
direct link LoS direction:
$\bar{h}_{k,n}^{(r,d)} e^{j\theta_{k,n}^\ast} \bar{h}_{k,n}^{(s,r)} = \bar{h}^{s,d}$. -/
@[simp, grind =]
theorem losRD_mul_exp_optimalPhaseShift_mul_losSR (net : MultiRISNetwork K) (k : Fin K)
    (n : Fin (net.N k)) :
    net.losRD k n * Complex.exp (Complex.I * (net.optimalPhaseShift k n : ℂ)) * net.losSR k n =
      net.losSD := by
  rw [net.exp_optimalPhaseShift k n]
  have hRD_ne : net.losRD k n ≠ 0 := by
    intro h
    have := net.norm_losRD k n
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hSR_ne : net.losSR k n ≠ 0 := by
    intro h
    have := net.norm_losSR k n
    rw [h, norm_zero] at this
    exact zero_ne_one this
  calc
    net.losRD k n * (net.losSD / (net.losRD k n * net.losSR k n)) * net.losSR k n
      = (net.losSD / (net.losRD k n * net.losSR k n)) * (net.losRD k n * net.losSR k n) := by ring
    _ = net.losSD := div_mul_cancel₀ net.losSD (mul_ne_zero hRD_ne hSR_ne)

/-- Under `optimalPhaseShift`, the composite LoS mean `losMean` is a nonnegative real multiple of
the direct LoS reference $\bar{h}^{s,d}$. -/
theorem losMean_optimalPhaseShift (net : MultiRISNetwork K) :
    net.losMean net.optimalPhaseShift =
      ((Real.sqrt (net.betaSD * net.kappaSD / (net.kappaSD + 1)) +
        ∑ k : Fin K, (net.N k : ℝ) *
          Real.sqrt (net.betaRD k * net.betaSR k * net.kappaRD k / (net.kappaRD k + 1)) : ℝ) :
        ℂ) * net.losSD := by
  rw [losMean_def]
  have hsum :
      (∑ k : Fin K, ∑ n : Fin (net.N k),
        (Real.sqrt (net.betaRD k * net.betaSR k * net.kappaRD k / (net.kappaRD k + 1)) : ℂ) *
          net.losRD k n * Complex.exp (Complex.I * (net.optimalPhaseShift k n : ℂ)) *
          net.losSR k n) =
      (∑ k : Fin K,
        ((net.N k : ℝ) *
          Real.sqrt (net.betaRD k * net.betaSR k * net.kappaRD k / (net.kappaRD k + 1)) : ℂ)) *
        net.losSD := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner : ∀ n : Fin (net.N k),
        (Real.sqrt (net.betaRD k * net.betaSR k * net.kappaRD k / (net.kappaRD k + 1)) : ℂ) *
            net.losRD k n * Complex.exp (Complex.I * (net.optimalPhaseShift k n : ℂ)) *
            net.losSR k n =
          (Real.sqrt (net.betaRD k * net.betaSR k * net.kappaRD k / (net.kappaRD k + 1)) : ℂ) *
            net.losSD := fun n ↦ by
      rw [mul_assoc _ (net.losRD k n), mul_assoc _ (net.losRD k n * _),
        net.losRD_mul_exp_optimalPhaseShift_mul_losSR k n]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hsum]
  push_cast
  ring

/-- The coherent phase-shift configuration `optimalPhaseShift` achieves the global maximum LoS power
$\Psi_{gLoS}(\boldsymbol{\theta}^\ast) = \Psi_{gLoS}^\ast$. -/
@[grind =]
theorem psiGLoS_optimalPhaseShift (net : MultiRISNetwork K) :
    net.psiGLoS net.optimalPhaseShift = net.maxPsiGLoS := by
  rw [psiGLoS_def, maxPsiGLoS_def, net.losMean_optimalPhaseShift, norm_mul, Complex.norm_real,
    net.norm_losSD, mul_one, Real.norm_of_nonneg]
  exact add_nonneg (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))

/-- `maxPsiGLoS` is the greatest value of $\Psi_{gLoS}(\boldsymbol{\theta})$ over all feasible
phase-shift configurations $\boldsymbol{\theta} \in [0, 2\pi]^{\sum N_k}$. -/
theorem isGreatest_psiGLoS (net : MultiRISNetwork K) :
    IsGreatest (net.psiGLoS '' {θ | net.FeasiblePhaseShift θ}) net.maxPsiGLoS := by
  refine ⟨⟨net.optimalPhaseShift, net.feasiblePhaseShift_optimalPhaseShift,
    net.psiGLoS_optimalPhaseShift⟩, ?_⟩
  rintro _ ⟨θ, _, rfl⟩
  exact net.psiGLoS_le_maxPsiGLoS θ

/-- The coherent phase-shift configuration `optimalPhaseShift` globally minimizes
`phaseShiftImpactFactor`. -/
theorem phaseShiftImpactFactor_optimalPhaseShift_le (net : MultiRISNetwork K)
    (θ : net.PhaseShift) (L : ℕ) :
    net.phaseShiftImpactFactor net.optimalPhaseShift L ≤ net.phaseShiftImpactFactor θ L :=
  net.phaseShiftImpactFactor_le_of_psiGLoS_le
    (by rw [net.psiGLoS_optimalPhaseShift]; exact net.psiGLoS_le_maxPsiGLoS θ) L

/-- `net.phaseShiftImpactFactor net.optimalPhaseShift L` is the least achievable impact factor over
all feasible phase-shift configurations. -/
theorem isLeast_phaseShiftImpactFactor (net : MultiRISNetwork K) (L : ℕ) :
    IsLeast ((fun θ ↦ net.phaseShiftImpactFactor θ L) '' {θ | net.FeasiblePhaseShift θ})
      (net.phaseShiftImpactFactor net.optimalPhaseShift L) := by
  refine ⟨⟨net.optimalPhaseShift, net.feasiblePhaseShift_optimalPhaseShift, rfl⟩, ?_⟩
  rintro _ ⟨θ, _, rfl⟩
  exact net.phaseShiftImpactFactor_optimalPhaseShift_le θ L

/-- The coherent phase-shift configuration `optimalPhaseShift` globally minimizes `asympOutageTypeI`
for $R \ge 0$ and $\rho > 0$. -/
theorem asympOutageTypeI_optimalPhaseShift_le (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (L : ℕ) {R rho : ℝ} (hR : 0 ≤ R) (hrho : 0 < rho) :
    net.asympOutageTypeI net.optimalPhaseShift L R rho ≤ net.asympOutageTypeI θ L R rho :=
  net.asympOutageTypeI_le_of_psiGLoS_le
    (by rw [net.psiGLoS_optimalPhaseShift]; exact net.psiGLoS_le_maxPsiGLoS θ) L hR hrho

/-- `net.asympOutageTypeI net.optimalPhaseShift L R rho` is the least achievable asymptotic Type-I
HARQ outage probability over all feasible phase shifts for $R \ge 0$ and $\rho > 0$. -/
theorem isLeast_asympOutageTypeI (net : MultiRISNetwork K) (L : ℕ) {R rho : ℝ} (hR : 0 ≤ R)
    (hrho : 0 < rho) :
    IsLeast ((fun θ ↦ net.asympOutageTypeI θ L R rho) '' {θ | net.FeasiblePhaseShift θ})
      (net.asympOutageTypeI net.optimalPhaseShift L R rho) := by
  refine ⟨⟨net.optimalPhaseShift, net.feasiblePhaseShift_optimalPhaseShift, rfl⟩, ?_⟩
  rintro _ ⟨θ, _, rfl⟩
  exact net.asympOutageTypeI_optimalPhaseShift_le θ L hR hrho

/-- The coherent phase-shift configuration `optimalPhaseShift` globally minimizes `asympOutageCC`
for $R \ge 0$ and $\rho > 0$. -/
theorem asympOutageCC_optimalPhaseShift_le (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (L : ℕ) {R rho : ℝ} (hR : 0 ≤ R) (hrho : 0 < rho) :
    net.asympOutageCC net.optimalPhaseShift L R rho ≤ net.asympOutageCC θ L R rho :=
  net.asympOutageCC_le_of_psiGLoS_le
    (by rw [net.psiGLoS_optimalPhaseShift]; exact net.psiGLoS_le_maxPsiGLoS θ) L hR hrho

/-- `net.asympOutageCC net.optimalPhaseShift L R rho` is the least achievable asymptotic HARQ-CC
outage probability over all feasible phase shifts for $R \ge 0$ and $\rho > 0$. -/
theorem isLeast_asympOutageCC (net : MultiRISNetwork K) (L : ℕ) {R rho : ℝ} (hR : 0 ≤ R)
    (hrho : 0 < rho) :
    IsLeast ((fun θ ↦ net.asympOutageCC θ L R rho) '' {θ | net.FeasiblePhaseShift θ})
      (net.asympOutageCC net.optimalPhaseShift L R rho) := by
  refine ⟨⟨net.optimalPhaseShift, net.feasiblePhaseShift_optimalPhaseShift, rfl⟩, ?_⟩
  rintro _ ⟨θ, _, rfl⟩
  exact net.asympOutageCC_optimalPhaseShift_le θ L hR hrho

/-- The coherent phase-shift configuration `optimalPhaseShift` globally minimizes `outageProbCC`
across all phase-shift configurations. -/
theorem outageProbCC_optimalPhaseShift_le (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ)
    (R rho : ℝ) :
    net.outageProbCC net.optimalPhaseShift L R rho ≤ net.outageProbCC θ L R rho :=
  net.outageProbCC_le_of_psiGLoS_le
    (by rw [net.psiGLoS_optimalPhaseShift]; exact net.psiGLoS_le_maxPsiGLoS θ) L R rho

/-- The coherent phase-shift configuration `optimalPhaseShift` globally minimizes `outageProbTypeI`
across all phase-shift configurations. -/
theorem outageProbTypeI_optimalPhaseShift_le (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (L : ℕ) (R rho : ℝ) :
    net.outageProbTypeI net.optimalPhaseShift L R rho ≤ net.outageProbTypeI θ L R rho :=
  net.outageProbTypeI_le_of_psiGLoS_le
    (by rw [net.psiGLoS_optimalPhaseShift]; exact net.psiGLoS_le_maxPsiGLoS θ) L R rho

/-- `net.outageProbCC net.optimalPhaseShift L R rho` is the least achievable HARQ-CC outage
probability over all feasible phase-shift configurations. -/
theorem isLeast_outageProbCC (net : MultiRISNetwork K) (L : ℕ) (R rho : ℝ) :
    IsLeast ((fun θ ↦ net.outageProbCC θ L R rho) '' {θ | net.FeasiblePhaseShift θ})
      (net.outageProbCC net.optimalPhaseShift L R rho) := by
  refine ⟨⟨net.optimalPhaseShift, net.feasiblePhaseShift_optimalPhaseShift, rfl⟩, ?_⟩
  rintro _ ⟨θ, _, rfl⟩
  exact net.outageProbCC_optimalPhaseShift_le θ L R rho

/-- `net.outageProbTypeI net.optimalPhaseShift L R rho` is the least achievable Type-I HARQ outage
probability over all feasible phase-shift configurations. -/
theorem isLeast_outageProbTypeI (net : MultiRISNetwork K) (L : ℕ) (R rho : ℝ) :
    IsLeast ((fun θ ↦ net.outageProbTypeI θ L R rho) '' {θ | net.FeasiblePhaseShift θ})
      (net.outageProbTypeI net.optimalPhaseShift L R rho) := by
  refine ⟨⟨net.optimalPhaseShift, net.feasiblePhaseShift_optimalPhaseShift, rfl⟩, ?_⟩
  rintro _ ⟨θ, _, rfl⟩
  exact net.outageProbTypeI_optimalPhaseShift_le θ L R rho

/-! ### Converse Optimality and Shift-Invariance Boundary Case -/

/-- Converse optimality of coherent phase alignment: when the direct S–D link and every RIS–D link
have strictly positive Rician factors ($\kappa^{(s,d)} > 0$ and $\kappa_k^{(r,d)} > 0$), any
phase shift achieving $\Psi_{gLoS}(\boldsymbol{\theta}) = \Psi_{gLoS}^\ast$ must align every
reflected LoS path with the direct LoS path:
$\bar{h}_{k,n}^{(r,d)} e^{j\theta_{k,n}} \bar{h}_{k,n}^{(s,r)} = \bar{h}^{s,d}$. -/
theorem losRD_mul_exp_mul_losSR_eq_losSD_of_psiGLoS_eq_maxPsiGLoS (net : MultiRISNetwork K)
    {θ : net.PhaseShift} (hkSD : 0 < net.kappaSD) (hkRD : ∀ k : Fin K, 0 < net.kappaRD k)
    (hmax : net.psiGLoS θ = net.maxPsiGLoS) (k : Fin K) (n : Fin (net.N k)) :
    net.losRD k n * Complex.exp (Complex.I * (θ k n : ℂ)) * net.losSR k n = net.losSD := by
  let s₀ : ℝ := Real.sqrt (net.betaSD * net.kappaSD / (net.kappaSD + 1))
  let s : Fin K → ℝ := fun j ↦
    Real.sqrt (net.betaRD j * net.betaSR j * net.kappaRD j / (net.kappaRD j + 1))
  let v : ∀ j : Fin K, Fin (net.N j) → ℂ := fun j m ↦
    (net.losRD j m * Complex.exp (Complex.I * (θ j m : ℂ)) * net.losSR j m) / net.losSD
  have hs₀_pos : 0 < s₀ :=
    Real.sqrt_pos.mpr (div_pos (mul_pos net.betaSD_pos hkSD) net.kappaSD_add_one_pos)
  have hs_pos : ∀ j : Fin K, 0 < s j := fun j ↦
    Real.sqrt_pos.mpr
      (div_pos (mul_pos (mul_pos (net.betaRD_pos j) (net.betaSR_pos j)) (hkRD j))
        (net.kappaRD_add_one_pos j))
  have hv_norm : ∀ (j : Fin K) (m : Fin (net.N j)), ‖v j m‖ = 1 := fun j m ↦ by
    dsimp [v]
    rw [norm_div, norm_mul, norm_mul, net.norm_losRD j m, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, net.norm_losSR j m, net.norm_losSD, mul_one, mul_one,
      div_one]
  let M : ℝ := s₀ + ∑ j : Fin K, (net.N j : ℝ) * s j
  have hM_nonneg : 0 ≤ M := add_nonneg hs₀_pos.le
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hs_pos j).le)
  have hnorm_losMean : ‖net.losMean θ‖ = M := by
    have hsq : ‖net.losMean θ‖ ^ 2 = M ^ 2 := by
      simpa only [psiGLoS_def, maxPsiGLoS_def] using hmax
    have h1 : ‖net.losMean θ‖ = Real.sqrt (‖net.losMean θ‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    have h2 : M = Real.sqrt (M ^ 2) := (Real.sqrt_sq hM_nonneg).symm
    rw [h1, h2, hsq]
  have hlosSD_ne : net.losSD ≠ 0 := by
    intro h
    have := net.norm_losSD
    rw [h, norm_zero] at this
    exact zero_ne_one this
  let S : ℂ := ∑ j : Fin K, ∑ m : Fin (net.N j), (s j : ℂ) * v j m
  have hw_eq : net.losMean θ / net.losSD = (s₀ : ℂ) + S := by
    rw [losMean_def, add_div, Finset.sum_div]
    congr 1
    · dsimp [s₀]
      rw [mul_div_cancel_right₀ _ hlosSD_ne]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [s, v]
      ring
  have hnorm_w : ‖(s₀ : ℂ) + S‖ = M := by
    rw [← hw_eq, norm_div, net.norm_losSD, div_one, hnorm_losMean]
  have hnorm_S_le : ‖S‖ ≤ ∑ j : Fin K, (net.N j : ℝ) * s j := by
    calc
      ‖S‖ ≤ ∑ j : Fin K, ∑ m : Fin (net.N j), ‖(s j : ℂ) * v j m‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _)
      _ = ∑ j : Fin K, (net.N j : ℝ) * s j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hnm : ∀ m : Fin (net.N j), ‖(s j : ℂ) * v j m‖ = s j := fun m ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs_pos j).le,
              hv_norm j m, mul_one]
          simp_rw [hnm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htri : M ≤ ‖(s₀ : ℂ)‖ + ‖S‖ := hnorm_w ▸ norm_add_le (s₀ : ℂ) S
  have hnorm_s₀ : ‖(s₀ : ℂ)‖ = s₀ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs₀_pos.le]
  have hnorm_S_eq : ‖S‖ = ∑ j : Fin K, (net.N j : ℝ) * s j := by
    dsimp [M] at htri
    linarith
  have hnorm_sum_eq : ‖(s₀ : ℂ) + S‖ = s₀ + ‖S‖ := by
    dsimp [M] at hnorm_w
    rw [hnorm_w, ← hnorm_S_eq]
  have hsq_eq : ‖(s₀ : ℂ) + S‖ ^ 2 = (s₀ + ‖S‖) ^ 2 := by rw [hnorm_sum_eq]
  have hS_re_eq : S.re = ‖S‖ := by
    have hL : ‖(s₀ : ℂ) + S‖ ^ 2 = s₀ ^ 2 + 2 * s₀ * S.re + ‖S‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, ofReal_re, add_im, ofReal_im, zero_add]
      ring
    have hR : (s₀ + ‖S‖) ^ 2 = s₀ ^ 2 + 2 * s₀ * ‖S‖ + ‖S‖ ^ 2 := by ring
    have h2 : 2 * s₀ * S.re = 2 * s₀ * ‖S‖ := by linarith
    nlinarith
  have hS_re_sum : S.re = ∑ j : Fin K, ∑ m : Fin (net.N j), s j * (v j m).re := by
    dsimp [S]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp
  have hsum_zero :
      ∑ j : Fin K, ∑ m : Fin (net.N j), s j * (1 - (v j m).re) = 0 := by
    have hrewrite :
        ∑ j : Fin K, ∑ m : Fin (net.N j), s j * (1 - (v j m).re) =
          (∑ j : Fin K, (net.N j : ℝ) * s j) - S.re := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← hS_re_sum]
    rw [hrewrite, hS_re_eq, hnorm_S_eq, sub_self]
  have houter_zero :
      ∀ j ∈ (Finset.univ : Finset (Fin K)),
        ∑ m : Fin (net.N j), s j * (1 - (v j m).re) = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ ?_).mp hsum_zero
    refine Finset.sum_nonneg fun m _ ↦ ?_
    have hre_le : (v j m).re ≤ 1 := (Complex.re_le_norm (v j m)).trans_eq (hv_norm j m)
    exact mul_nonneg (hs_pos j).le (sub_nonneg.mpr hre_le)
  have hinner_zero :
      ∀ m ∈ (Finset.univ : Finset (Fin (net.N k))), s k * (1 - (v k m).re) = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ ?_).mp (houter_zero k (Finset.mem_univ k))
    have hre_le : (v k m).re ≤ 1 := (Complex.re_le_norm (v k m)).trans_eq (hv_norm k m)
    exact mul_nonneg (hs_pos k).le (sub_nonneg.mpr hre_le)
  have hk_zero := hinner_zero n (Finset.mem_univ n)
  have hv_re : (v k n).re = 1 := by
    have hsub : 1 - (v k n).re = 0 := (mul_eq_zero.mp hk_zero).resolve_left (hs_pos k).ne'
    linarith
  have hv_im : (v k n).im = 0 := by
    have hsq1 : (v k n).re ^ 2 + (v k n).im ^ 2 = 1 := by
      have hn := congrArg (· ^ 2) (hv_norm k n)
      rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at hn
      simpa [sq] using hn
    rw [hv_re, one_pow] at hsq1
    nlinarith
  have hv_one : v k n = 1 := Complex.ext hv_re hv_im
  dsimp [v] at hv_one
  exact (div_eq_one_iff_eq hlosSD_ne).mp hv_one

/-- Converse uniqueness modulo $2\pi$ of `optimalPhaseShift`: when $\kappa^{(s,d)} > 0$ and
$\kappa_k^{(r,d)} > 0$ for all $k$, any phase shift achieving $\Psi_{gLoS}(\boldsymbol{\theta}) =
\Psi_{gLoS}^\ast$ induces the exact same unit phasors $e^{j\theta_{k,n}} =
e^{j\theta_{k,n}^\ast}$ at every element `(k, n)`. -/
theorem exp_phaseShift_eq_exp_optimalPhaseShift_of_psiGLoS_eq_maxPsiGLoS
    (net : MultiRISNetwork K) {θ : net.PhaseShift} (hkSD : 0 < net.kappaSD)
    (hkRD : ∀ k : Fin K, 0 < net.kappaRD k) (hmax : net.psiGLoS θ = net.maxPsiGLoS)
    (k : Fin K) (n : Fin (net.N k)) :
    Complex.exp (Complex.I * (θ k n : ℂ)) =
      Complex.exp (Complex.I * (net.optimalPhaseShift k n : ℂ)) := by
  have h1 := net.losRD_mul_exp_mul_losSR_eq_losSD_of_psiGLoS_eq_maxPsiGLoS hkSD hkRD hmax k n
  have h2 := net.losRD_mul_exp_optimalPhaseShift_mul_losSR k n
  have hRD_ne : net.losRD k n ≠ 0 := by
    intro h
    have := net.norm_losRD k n
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hSR_ne : net.losSR k n ≠ 0 := by
    intro h
    have := net.norm_losSR k n
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hmul :
      Complex.exp (Complex.I * (θ k n : ℂ)) * (net.losRD k n * net.losSR k n) =
        Complex.exp (Complex.I * (net.optimalPhaseShift k n : ℂ)) *
          (net.losRD k n * net.losSR k n) := by
    calc
      Complex.exp (Complex.I * (θ k n : ℂ)) * (net.losRD k n * net.losSR k n)
        = net.losRD k n * Complex.exp (Complex.I * (θ k n : ℂ)) * net.losSR k n := by ring
      _ = net.losSD := h1
      _ = net.losRD k n * Complex.exp (Complex.I * (net.optimalPhaseShift k n : ℂ)) *
            net.losSR k n := h2.symm
      _ = Complex.exp (Complex.I * (net.optimalPhaseShift k n : ℂ)) *
            (net.losRD k n * net.losSR k n) := by ring
  exact mul_right_cancel₀ (mul_ne_zero hRD_ne hSR_ne) hmul

/-- Boundary behavior when $\kappa^{(s,d)} = 0$: with no direct LoS link, shifting all RIS
phase angles by a uniform offset $\phi \in \mathbb{R}$ leaves $\Psi_{gLoS}(\boldsymbol{\theta})$
invariant. -/
theorem psiGLoS_shift_invariant_of_kappaSD_zero (net : MultiRISNetwork K)
    (hkSD : net.kappaSD = 0) (θ : net.PhaseShift) (phi : ℝ) :
    net.psiGLoS (fun k n ↦ θ k n + phi) = net.psiGLoS θ := by
  have hlos :
      net.losMean (fun k n ↦ θ k n + phi) =
        Complex.exp (Complex.I * (phi : ℂ)) * net.losMean θ := by
    rw [losMean_def, losMean_def, hkSD]
    simp only [mul_zero, zero_div, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, zero_add,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp :
        Complex.exp (Complex.I * ((θ k n + phi : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (phi : ℂ)) * Complex.exp (Complex.I * (θ k n : ℂ)) := by
      push_cast
      rw [mul_add, Complex.exp_add, mul_comm]
    rw [hexp]
    ring
  rw [psiGLoS_def, psiGLoS_def, hlos, norm_mul, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, one_mul]

end MultiRISNetwork

/-! ### Complex LoS Wrapping Witness and Section V Joint Non-Vacuity -/

/-- Concrete 1-RIS, 1-element network with non-real unit-modulus LoS phases ($\bar{h}^{s,d} = -i$,
$\bar{h}_{1,1}^{(s,r)} = 1$, $\bar{h}_{1,1}^{(r,d)} = 1$), forcing the negative-argument wrapping
branch (`w.arg < 0`, yielding $\theta^\ast = 3\pi / 2 > \pi$) in `optimalPhaseShift`. -/
def complexLoSAlignmentNetwork : MultiRISNetwork 1 where
  N := ![1]
  betaSD := 1
  betaSR := ![1]
  betaRD := ![1]
  kappaSD := 1
  kappaRD := ![1]
  losSD := -Complex.I
  losSR := fun _ _ ↦ 1
  losRD := fun _ _ ↦ 1
  betaSD_pos := one_pos
  betaSR_pos := fun k ↦ by fin_cases k; exact one_pos
  betaRD_pos := fun k ↦ by fin_cases k; exact one_pos
  kappaSD_nonneg := zero_le_one
  kappaRD_nonneg := fun k ↦ by fin_cases k; exact zero_le_one
  norm_losSD := by simp
  norm_losSR := fun _ _ ↦ norm_one
  norm_losRD := fun _ _ ↦ norm_one

/-- Element count $N_0 = 1$ of `complexLoSAlignmentNetwork`. -/
@[simp]
theorem complexLoSAlignmentNetwork_N (k : Fin 1) : complexLoSAlignmentNetwork.N k = 1 := by
  fin_cases k
  rfl

/-- RIS–D Rician factor $\kappa_0^{(r,d)} = 1$ of `complexLoSAlignmentNetwork`. -/
@[simp]
theorem complexLoSAlignmentNetwork_kappaRD (k : Fin 1) :
    complexLoSAlignmentNetwork.kappaRD k = 1 := by
  fin_cases k
  rfl

/-- Direct LoS component $\bar{h}^{s,d} = -i$ of `complexLoSAlignmentNetwork`. -/
@[simp]
theorem complexLoSAlignmentNetwork_losSD : complexLoSAlignmentNetwork.losSD = -Complex.I := (rfl)

/-- S–RIS LoS component of `complexLoSAlignmentNetwork`. -/
@[simp]
theorem complexLoSAlignmentNetwork_losSR (k : Fin 1)
    (n : Fin (complexLoSAlignmentNetwork.N k)) :
    complexLoSAlignmentNetwork.losSR k n = 1 :=
  (rfl)

/-- RIS–D LoS component of `complexLoSAlignmentNetwork`. -/
@[simp]
theorem complexLoSAlignmentNetwork_losRD (k : Fin 1)
    (n : Fin (complexLoSAlignmentNetwork.N k)) :
    complexLoSAlignmentNetwork.losRD k n = 1 :=
  (rfl)

/-- On `complexLoSAlignmentNetwork`, the optimal phase shift wraps from $-\pi/2$ into
$3\pi/2 > \pi$. -/
theorem optimalPhaseShift_complexLoSAlignmentNetwork_gt_pi :
    Real.pi < complexLoSAlignmentNetwork.optimalPhaseShift 0
      ⟨0, by rw [complexLoSAlignmentNetwork_N]; exact zero_lt_one⟩ := by
  rw [MultiRISNetwork.optimalPhaseShift_apply]
  dsimp only
  have hw :
      complexLoSAlignmentNetwork.losSD /
          (complexLoSAlignmentNetwork.losRD 0
            ⟨0, by rw [complexLoSAlignmentNetwork_N]; exact zero_lt_one⟩ *
            complexLoSAlignmentNetwork.losSR 0
              ⟨0, by rw [complexLoSAlignmentNetwork_N]; exact zero_lt_one⟩) =
        -Complex.I := by
    simp
  rw [hw, Complex.arg_neg_I]
  split_ifs with h
  · exfalso
    linarith [Real.pi_pos]
  · linarith [Real.pi_pos]

/-- On `complexLoSAlignmentNetwork`, `optimalPhaseShift` achieves strictly greater LoS power than
the naive zero phase shift $\theta = 0$, strictly lowering exact and asymptotic outage probabilities
in both HARQ schemes. -/
theorem psiGLoS_complexLoSAlignmentNetwork_zero_lt_optimal :
    complexLoSAlignmentNetwork.psiGLoS (fun _ _ ↦ 0) <
      complexLoSAlignmentNetwork.psiGLoS complexLoSAlignmentNetwork.optimalPhaseShift := by
  rw [MultiRISNetwork.psiGLoS_optimalPhaseShift]
  refine lt_of_le_of_ne (complexLoSAlignmentNetwork.psiGLoS_le_maxPsiGLoS _) ?_
  intro heq
  have hkSD : 0 < complexLoSAlignmentNetwork.kappaSD := by
    rw [show complexLoSAlignmentNetwork.kappaSD = 1 from rfl]
    exact zero_lt_one
  have hkRD : ∀ k : Fin 1, 0 < complexLoSAlignmentNetwork.kappaRD k := fun k ↦ by
    rw [complexLoSAlignmentNetwork_kappaRD]
    exact zero_lt_one
  have halign :=
    complexLoSAlignmentNetwork.losRD_mul_exp_mul_losSR_eq_losSD_of_psiGLoS_eq_maxPsiGLoS
      hkSD hkRD heq 0 ⟨0, by rw [complexLoSAlignmentNetwork_N]; exact zero_lt_one⟩
  simp only [complexLoSAlignmentNetwork_losRD, complexLoSAlignmentNetwork_losSR,
    complexLoSAlignmentNetwork_losSD, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] at halign
  have him := congrArg Complex.im halign
  simp only [Complex.one_im, Complex.neg_im, Complex.I_im] at him
  norm_num at him

/-- Constant Section V comparison phase shift $\theta_{k,n} = \pi / 3$. -/
def sec5BenchmarkFixedPhaseShift : sec5BenchmarkNetwork.PhaseShift :=
  fun _ _ ↦ Real.pi / 3

/-- The constant phase shift `sec5BenchmarkFixedPhaseShift` is feasible in $[0, 2\pi]$. -/
theorem feasiblePhaseShift_sec5BenchmarkFixedPhaseShift :
    sec5BenchmarkNetwork.FeasiblePhaseShift sec5BenchmarkFixedPhaseShift := by
  rw [MultiRISNetwork.feasiblePhaseShift_iff]
  intro k n
  dsimp [sec5BenchmarkFixedPhaseShift]
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor <;> linarith

/-- Helper bound: $\kappa^{(s,d)} > 0$ on `sec5BenchmarkNetwork`. -/
private theorem sec5Benchmark_kappaSD_pos : 0 < sec5BenchmarkNetwork.kappaSD := by
  rw [sec5BenchmarkNetwork_kappaSD]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- Helper bound: $\kappa_k^{(r,d)} > 0$ on `sec5BenchmarkNetwork`. -/
private theorem sec5Benchmark_kappaRD_pos (k : Fin 3) : 0 < sec5BenchmarkNetwork.kappaRD k := by
  rw [sec5BenchmarkNetwork_kappaRD]
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- On `sec5BenchmarkNetwork`, the Section V phase shift `sec5BenchmarkPhaseShift` is strictly
suboptimal: $\Psi_{gLoS}(\boldsymbol{\theta}_{\mathrm{bench}}) < \Psi_{gLoS}^\ast$. -/
theorem sec5Benchmark_psiGLoS_lt_maxPsiGLoS :
    sec5BenchmarkNetwork.psiGLoS sec5BenchmarkPhaseShift < sec5BenchmarkNetwork.maxPsiGLoS := by
  refine lt_of_le_of_ne (sec5BenchmarkNetwork.psiGLoS_le_maxPsiGLoS _) ?_
  intro heq
  have halign :=
    sec5BenchmarkNetwork.losRD_mul_exp_mul_losSR_eq_losSD_of_psiGLoS_eq_maxPsiGLoS
      sec5Benchmark_kappaSD_pos sec5Benchmark_kappaRD_pos heq 0
      ⟨1, by rw [sec5BenchmarkNetwork_N]; decide⟩
  rw [sec5BenchmarkNetwork_losRD, sec5BenchmarkNetwork_losSR, sec5BenchmarkNetwork_losSD,
    one_mul, mul_one, sec5BenchmarkPhaseShift_apply] at halign
  have hval :
      ![0, Real.pi / 6, Real.pi / 4, Real.pi / 3]
        (Fin.cast (sec5BenchmarkNetwork_N 0) ⟨1, by rw [sec5BenchmarkNetwork_N]; decide⟩) =
      Real.pi / 6 := rfl
  rw [hval, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin] at halign
  have hcos := congrArg Complex.re halign
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, add_zero, Complex.one_re] at hcos
  rw [Real.cos_pi_div_six] at hcos
  have hsq : (Real.sqrt 3 / 2) ^ 2 = 1 := by
    rw [hcos]
    norm_num
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- On `sec5BenchmarkNetwork`, the Section V constant phase shift `sec5BenchmarkFixedPhaseShift`
($\pi / 3$) is strictly suboptimal:
$\Psi_{gLoS}(\boldsymbol{\theta}_{\mathrm{fixed}}) < \Psi_{gLoS}^\ast$. -/
theorem sec5BenchmarkFixed_psiGLoS_lt_maxPsiGLoS :
    sec5BenchmarkNetwork.psiGLoS sec5BenchmarkFixedPhaseShift <
      sec5BenchmarkNetwork.maxPsiGLoS := by
  refine lt_of_le_of_ne (sec5BenchmarkNetwork.psiGLoS_le_maxPsiGLoS _) ?_
  intro heq
  have halign :=
    sec5BenchmarkNetwork.losRD_mul_exp_mul_losSR_eq_losSD_of_psiGLoS_eq_maxPsiGLoS
      sec5Benchmark_kappaSD_pos sec5Benchmark_kappaRD_pos heq 0
      ⟨0, by rw [sec5BenchmarkNetwork_N]; decide⟩
  rw [sec5BenchmarkNetwork_losRD, sec5BenchmarkNetwork_losSR,
    sec5BenchmarkNetwork_losSD, one_mul, mul_one] at halign
  change Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) = 1 at halign
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin] at halign
  have hcos := congrArg Complex.re halign
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, add_zero, Complex.one_re] at hcos
  rw [Real.cos_pi_div_three] at hcos
  norm_num at hcos

/-- Joint non-vacuity and strict multi-round outage chain on `sec5BenchmarkNetwork` for all
$L \ge 2$, $R > 0$, and $\rho > 0$:
$$0 < P_{\mathrm{out}}^{\mathrm{CC}}(\boldsymbol{\theta}^\ast)
  < P_{\mathrm{out}}^{\mathrm{CC}}(\boldsymbol{\theta}_{\mathrm{bench}})
  < P_{\mathrm{out}}^{\mathrm{Type\text{-}I}}(\boldsymbol{\theta}_{\mathrm{bench}}) < 1.$$ -/
theorem sec5Benchmark_strict_outage_chain {L : ℕ} (hL : 2 ≤ L) {R rho : ℝ} (hR : 0 < R)
    (hrho : 0 < rho) :
    0 < sec5BenchmarkNetwork.outageProbCC sec5BenchmarkNetwork.optimalPhaseShift L R rho ∧
      sec5BenchmarkNetwork.outageProbCC sec5BenchmarkNetwork.optimalPhaseShift L R rho <
        sec5BenchmarkNetwork.outageProbCC sec5BenchmarkPhaseShift L R rho ∧
      sec5BenchmarkNetwork.outageProbCC sec5BenchmarkPhaseShift L R rho <
        sec5BenchmarkNetwork.outageProbTypeI sec5BenchmarkPhaseShift L R rho ∧
      sec5BenchmarkNetwork.outageProbTypeI sec5BenchmarkPhaseShift L R rho < 1 := by
  have hL_pos : 0 < L := by omega
  have hpsi_opt :
      sec5BenchmarkNetwork.psiGLoS sec5BenchmarkPhaseShift <
        sec5BenchmarkNetwork.psiGLoS sec5BenchmarkNetwork.optimalPhaseShift := by
    rw [sec5BenchmarkNetwork.psiGLoS_optimalPhaseShift]
    exact sec5Benchmark_psiGLoS_lt_maxPsiGLoS
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [MultiRISNetwork.outageProbCC_def]
    exact sec5BenchmarkNetwork.totalGainCDF_pos _ hL_pos (outageThreshold_pos hR hrho)
  · exact sec5BenchmarkNetwork.outageProbCC_lt_of_psiGLoS_lt hpsi_opt hL_pos hR hrho
  · exact sec5BenchmarkNetwork.outageProbCC_lt_outageProbTypeI_of_two_le _ hL hR hrho
  · rw [MultiRISNetwork.outageProbTypeI_def]
    exact pow_lt_one₀ (sec5BenchmarkNetwork.channelGainCDF_nonneg _ _)
      (sec5BenchmarkNetwork.channelGainCDF_lt_one _ _) hL_pos.ne'

/-- On `sec5BenchmarkNetwork`, `optimalPhaseShift` strictly outperforms `sec5BenchmarkPhaseShift`
on exact and asymptotic HARQ-CC and Type-I outage probabilities for all $L \ge 1$, $R > 0$,
$\rho > 0$. -/
theorem sec5Benchmark_optimal_beats_benchmark {L : ℕ} (hL : 0 < L) {R rho : ℝ} (hR : 0 < R)
    (hrho : 0 < rho) :
    sec5BenchmarkNetwork.outageProbCC sec5BenchmarkNetwork.optimalPhaseShift L R rho <
        sec5BenchmarkNetwork.outageProbCC sec5BenchmarkPhaseShift L R rho ∧
      sec5BenchmarkNetwork.outageProbTypeI sec5BenchmarkNetwork.optimalPhaseShift L R rho <
        sec5BenchmarkNetwork.outageProbTypeI sec5BenchmarkPhaseShift L R rho ∧
      sec5BenchmarkNetwork.asympOutageCC sec5BenchmarkNetwork.optimalPhaseShift L R rho <
        sec5BenchmarkNetwork.asympOutageCC sec5BenchmarkPhaseShift L R rho ∧
      sec5BenchmarkNetwork.asympOutageTypeI sec5BenchmarkNetwork.optimalPhaseShift L R rho <
        sec5BenchmarkNetwork.asympOutageTypeI sec5BenchmarkPhaseShift L R rho := by
  have hpsi_opt :
      sec5BenchmarkNetwork.psiGLoS sec5BenchmarkPhaseShift <
        sec5BenchmarkNetwork.psiGLoS sec5BenchmarkNetwork.optimalPhaseShift := by
    rw [sec5BenchmarkNetwork.psiGLoS_optimalPhaseShift]
    exact sec5Benchmark_psiGLoS_lt_maxPsiGLoS
  exact
    ⟨sec5BenchmarkNetwork.outageProbCC_lt_of_psiGLoS_lt hpsi_opt hL hR hrho,
      sec5BenchmarkNetwork.outageProbTypeI_lt_of_psiGLoS_lt hpsi_opt hL hR hrho,
      sec5BenchmarkNetwork.asympOutageCC_lt_of_psiGLoS_lt hpsi_opt hL hR hrho,
      sec5BenchmarkNetwork.asympOutageTypeI_lt_of_psiGLoS_lt hpsi_opt hL hR hrho⟩

/-- On `sec5BenchmarkNetwork`, `optimalPhaseShift` strictly outperforms the Section V fixed phase
shift $\theta_{k,n} = \pi / 3$ on exact and asymptotic HARQ-CC and Type-I outage probabilities for
all $L \ge 1$, $R > 0$, $\rho > 0$. -/
theorem sec5Benchmark_optimal_beats_fixed {L : ℕ} (hL : 0 < L) {R rho : ℝ} (hR : 0 < R)
    (hrho : 0 < rho) :
    sec5BenchmarkNetwork.outageProbCC sec5BenchmarkNetwork.optimalPhaseShift L R rho <
        sec5BenchmarkNetwork.outageProbCC sec5BenchmarkFixedPhaseShift L R rho ∧
      sec5BenchmarkNetwork.outageProbTypeI sec5BenchmarkNetwork.optimalPhaseShift L R rho <
        sec5BenchmarkNetwork.outageProbTypeI sec5BenchmarkFixedPhaseShift L R rho ∧
      sec5BenchmarkNetwork.asympOutageCC sec5BenchmarkNetwork.optimalPhaseShift L R rho <
        sec5BenchmarkNetwork.asympOutageCC sec5BenchmarkFixedPhaseShift L R rho ∧
      sec5BenchmarkNetwork.asympOutageTypeI sec5BenchmarkNetwork.optimalPhaseShift L R rho <
        sec5BenchmarkNetwork.asympOutageTypeI sec5BenchmarkFixedPhaseShift L R rho := by
  have hpsi_opt :
      sec5BenchmarkNetwork.psiGLoS sec5BenchmarkFixedPhaseShift <
        sec5BenchmarkNetwork.psiGLoS sec5BenchmarkNetwork.optimalPhaseShift := by
    rw [sec5BenchmarkNetwork.psiGLoS_optimalPhaseShift]
    exact sec5BenchmarkFixed_psiGLoS_lt_maxPsiGLoS
  exact
    ⟨sec5BenchmarkNetwork.outageProbCC_lt_of_psiGLoS_lt hpsi_opt hL hR hrho,
      sec5BenchmarkNetwork.outageProbTypeI_lt_of_psiGLoS_lt hpsi_opt hL hR hrho,
      sec5BenchmarkNetwork.asympOutageCC_lt_of_psiGLoS_lt hpsi_opt hL hR hrho,
      sec5BenchmarkNetwork.asympOutageTypeI_lt_of_psiGLoS_lt hpsi_opt hL hR hrho⟩

end Papers.arxiv_2209_11501
