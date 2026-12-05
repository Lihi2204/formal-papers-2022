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

public import Papers.arxiv_2210_10302.DFTAndCFAR
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.OrderStatistic.Basic
public import Mathlib.Probability.Density
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.Relations

/-!
# False Alarm Analysis for CA-CFAR and OS-CFAR (`arXiv:2210.10302v1`)

This module formalizes the exact false alarm probability analysis for Cell-Averaging CFAR
(CA-CFAR) and Order-Statistic CFAR (OS-CFAR) in Section III-A of Menghuai Xu, Jiang Zhu, Jun Fang,
Ning Zhang, and Zhiwei Xu, *CFAR based NOMP for Line Spectral Estimation and Detection*
(`arXiv:2210.10302v1`), proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_10302.caFalseAlarmIntegral` and
  `Papers.arxiv_2210_10302.caFalseAlarmSum`: the integral and alternating binomial sum
  representations of the CA-CFAR average false alarm probability $\bar{\mathrm{P}}_{\mathrm{FA}}$,
  proved equal in `caFalseAlarmIntegral_eq_caFalseAlarmSum`.
- `Papers.arxiv_2210_10302.hasLaw_caThreshold`,
  `Papers.arxiv_2210_10302.caFalseAlarmProb_eq_caFalseAlarmIntegral`,
  `Papers.arxiv_2210_10302.caFalseAlarmProb_eq_caFalseAlarmSum`, and
  `Papers.arxiv_2210_10302.proposition1_caFalseAlarm`: probabilistic derivation of the Gamma
  threshold law $\hat{T} \sim \mathrm{Gamma}(N_r, N_r / (\alpha \sigma^2))$ and exact false
  alarm probability under independent exponential test and reference cells.
- `Papers.arxiv_2210_10302.strictAntiOn_caFalseAlarmSum`,
  `Papers.arxiv_2210_10302.tendsto_caFalseAlarmSum_nhdsGT_zero`,
  `Papers.arxiv_2210_10302.tendsto_caFalseAlarmSum_atTop_alpha`, and
  `Papers.arxiv_2210_10302.existsUnique_caThresholdMultiplier`: strict monotonicity, boundary
  limits, and unique existence of the threshold multiplier $\alpha > 0$ for any target
  $\bar{\mathrm{P}}_{\mathrm{FA}} \in (0, 1)$.
- `Papers.arxiv_2210_10302.tendsto_caFalseAlarmSum_atTop_nr` and
  `Papers.arxiv_2210_10302.one_sub_one_sub_exp_neg_eq_iff_nompThreshold`: large-reference-window
  convergence $N_r \to \infty$ to the noise-aware NOMP false alarm rate and threshold equivalence.
- `Papers.arxiv_2210_10302.caFalseAlarmTerm`,
  `Papers.arxiv_2210_10302.caFalseAlarmTermRatio_eq`,
  `Papers.arxiv_2210_10302.caFalseAlarmSum_le_mul_bin`, and
  `Papers.arxiv_2210_10302.abs_caFalseAlarmSum_sub_mul_bin_le`: term-ratio formula and
  high-threshold single-bin approximation bounds.
- `Papers.arxiv_2210_10302.osThresholdPDFReal`,
  `Papers.arxiv_2210_10302.integral_osThresholdPDFReal_eq_one`,
  `Papers.arxiv_2210_10302.hasPDF_osThreshold`,
  `Papers.arxiv_2210_10302.osFalseAlarmIntegral`, and
  `Papers.arxiv_2210_10302.osFalseAlarmIntegral_sigma_invariant`: repaired OS-CFAR threshold PDF
  (using reference-window size $N_r$ and noise variance $\sigma^2$), unit-integral normalization,
  order-statistic density identification, and exact $\sigma^2$-invariance of the OS-CFAR false
  alarm integral.

## Source correspondence

- `single12.tex` (`arXiv:2210.10302v1`), Section III-A
  (`\label{detdesign}`):
  - Proposition 1 (`\label{Propfalse}`, `\label{simplePoe}`, `\label{resultPoe}`,
    `\label{distribution of That}`–`\label{binomial Poe}`): `caFalseAlarmIntegral`,
    `caFalseAlarmSum`, `caFalseAlarmIntegral_eq_caFalseAlarmSum`, `hasLaw_caThreshold`,
    `caFalseAlarmProb_eq_caFalseAlarmIntegral`, `caFalseAlarmProb_eq_caFalseAlarmSum`,
    `proposition1_caFalseAlarm`.
  - Algorithm 1 (`\label{CFARdetector}`) Step 1: `strictAntiOn_caFalseAlarmSum`,
    `tendsto_caFalseAlarmSum_nhdsGT_zero`, `tendsto_caFalseAlarmSum_atTop_alpha`,
    `existsUnique_caThresholdMultiplier`.
  - Remark 1 (`\label{limitation of Nr}`, `\label{resultPoe Nr is big}`,
    `\label{alpha of big Nr}`): `tendsto_caFalseAlarmSum_atTop_nr`,
    `one_sub_one_sub_exp_neg_eq_iff_nompThreshold`.
  - Remark 2 (`\label{constraintofDom}`, `\label{resultPoeapp}`): `caFalseAlarmTerm`,
    `caFalseAlarmTermRatio_eq`, `caFalseAlarmSum_le_mul_bin`,
    `abs_caFalseAlarmSum_sub_mul_bin_le`.
  - Remark 3 (`\label{ThatofOSCFAR}`, `\label{PDF of ThatinOS}`): `osThresholdPDFReal`,
    `integral_osThresholdPDFReal_eq_one`, `hasLaw_osThreshold`, `hasPDF_osThreshold`,
    `pdf_osThreshold_ae_eq`, `osFalseAlarmIntegral`, `osFalseAlarmProb_eq_osFalseAlarmIntegral`,
    `osFalseAlarmIntegral_sigma_invariant` (using reference-window size $N_r$ and scale
    $\alpha_{\mathrm{OS}} \sigma^2$; see `Papers/arxiv_2210_10302/README.md`).
-/

@[expose] public section

namespace Papers.arxiv_2210_10302

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Nat

section CAFalseAlarmFormulas

/-- Integral representation of the CA-CFAR average false alarm probability for $N$ test cells,
$N_r$ reference cells, and threshold multiplier $\alpha$. -/
noncomputable def caFalseAlarmIntegral (N Nr : ℕ) (α : ℝ) : ℝ :=
  1 - ((Nr - 1)! : ℝ)⁻¹ * ∫ x in Set.Ioi (0 : ℝ),
    (1 - Real.exp (-(α / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x)

theorem caFalseAlarmIntegral_def (N Nr : ℕ) (α : ℝ) :
    caFalseAlarmIntegral N Nr α = 1 - ((Nr - 1)! : ℝ)⁻¹ * ∫ x in Set.Ioi (0 : ℝ),
      (1 - Real.exp (-(α / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x) := rfl

/-- Alternating binomial sum representation of the CA-CFAR average false alarm probability for $N$
test cells, $N_r$ reference cells, and threshold multiplier $\alpha$. -/
noncomputable def caFalseAlarmSum (N Nr : ℕ) (α : ℝ) : ℝ :=
  1 - ∑ n ∈ Finset.range (N + 1),
    (-1 : ℝ) ^ n * (N.choose n : ℝ) / ((n : ℝ) * α / Nr + 1) ^ Nr

theorem caFalseAlarmSum_def (N Nr : ℕ) (α : ℝ) :
    caFalseAlarmSum N Nr α = 1 - ∑ n ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ n * (N.choose n : ℝ) / ((n : ℝ) * α / Nr + 1) ^ Nr := rfl

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-(b * x))) (Set.Ioi 0) := by
  have hk : (-1 : ℝ) < k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (k : ℝ)) (b := b)
    hk one_pos hb
  refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp [Real.rpow_natCast, neg_mul]

private lemma integral_pow_mul_exp_neg_mul_Ioi (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-(b * x)) = (k ! : ℝ) / b ^ (k + 1) := by
  have hk : (-1 : ℝ) < k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (q := (k : ℝ)) (b := b)
    one_pos hk hb
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-(b * x)) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (k : ℝ) * Real.exp (-b * x ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp [Real.rpow_natCast, neg_mul]
  rw [hcongr, h]
  simp only [div_one, Real.Gamma_nat_eq_factorial, Real.rpow_neg hb.le]
  norm_cast
  rw [mul_one, inv_mul_eq_div]

private lemma caIntegrand_eq_sum (N Nr : ℕ) (α x : ℝ) :
    (1 - Real.exp (-(α / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x) =
      ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n * (N.choose n : ℝ) *
        (x ^ (Nr - 1) * Real.exp (-(((n : ℝ) * α / Nr + 1) * x))) := by
  have hbin : (1 - Real.exp (-(α / Nr) * x)) ^ N =
      ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n * (N.choose n : ℝ) *
        Real.exp (-((n : ℝ) * (α / Nr) * x)) := by
    rw [sub_eq_add_neg, add_comm, add_pow (-Real.exp (-(α / Nr) * x)) 1 N]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [one_pow, mul_one]
    rw [neg_eq_neg_one_mul, mul_pow, ← Real.exp_nat_mul]
    ring_nf
  rw [hbin, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hexp : Real.exp (-((n : ℝ) * (α / Nr) * x)) * Real.exp (-x) =
      Real.exp (-(((n : ℝ) * α / Nr + 1) * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc (-1 : ℝ) ^ n * (N.choose n : ℝ) * Real.exp (-((n : ℝ) * (α / Nr) * x)) *
        x ^ (Nr - 1) * Real.exp (-x)
      = (-1 : ℝ) ^ n * (N.choose n : ℝ) * x ^ (Nr - 1) *
          (Real.exp (-((n : ℝ) * (α / Nr) * x)) * Real.exp (-x)) := by ring
    _ = (-1 : ℝ) ^ n * (N.choose n : ℝ) *
          (x ^ (Nr - 1) * Real.exp (-(((n : ℝ) * α / Nr + 1) * x))) := by rw [hexp]; ring

private lemma integrableOn_caIntegrand (N : ℕ) {Nr : ℕ} (hNr : 0 < Nr)
    {α : ℝ} (hα : 0 ≤ α) :
    IntegrableOn (fun x : ℝ ↦
      (1 - Real.exp (-(α / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x)) (Set.Ioi 0) := by
  have hsum : IntegrableOn (fun x : ℝ ↦ ∑ n ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ n * (N.choose n : ℝ) *
        (x ^ (Nr - 1) * Real.exp (-(((n : ℝ) * α / Nr + 1) * x)))) (Set.Ioi 0) := by
    refine integrable_finsetSum (Finset.range (N + 1)) fun n _ ↦ ?_
    have hb : 0 < (n : ℝ) * α / Nr + 1 := by positivity
    exact (integrableOn_pow_mul_exp_neg_mul_Ioi (Nr - 1) hb).const_mul _
  exact hsum.congr_fun (fun x _ ↦ (caIntegrand_eq_sum N Nr α x).symm) measurableSet_Ioi

/-- Equivalence of the integral and alternating binomial sum representations of the CA-CFAR
false alarm probability for all $N \in \mathbb{N}$, $N_r > 0$, and $\alpha \ge 0$. -/
theorem caFalseAlarmIntegral_eq_caFalseAlarmSum_of_nonneg (N : ℕ) {Nr : ℕ} (hNr : 0 < Nr)
    {α : ℝ} (hα : 0 ≤ α) :
    caFalseAlarmIntegral N Nr α = caFalseAlarmSum N Nr α := by
  rw [caFalseAlarmIntegral_def, caFalseAlarmSum_def]
  have hcongr : ∫ x in Set.Ioi (0 : ℝ),
      (1 - Real.exp (-(α / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x) =
      ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n * (N.choose n : ℝ) *
        (((Nr - 1)! : ℝ) / ((n : ℝ) * α / Nr + 1) ^ Nr) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ caIntegrand_eq_sum N Nr α x),
      integral_finsetSum _ (fun n _ ↦
        (integrableOn_pow_mul_exp_neg_mul_Ioi (Nr - 1) (by positivity)).const_mul _)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi (Nr - 1) (by positivity),
      Nat.sub_add_cancel hNr]
  have hfac_ne : (((Nr - 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hcongr, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  field_simp [hfac_ne]

/-- Equivalence of the integral and alternating binomial sum representations of the CA-CFAR
false alarm probability for all $N \in \mathbb{N}$, $N_r > 0$, and $\alpha > 0$. -/
theorem caFalseAlarmIntegral_eq_caFalseAlarmSum {N Nr : ℕ} (hNr : 0 < Nr)
    {α : ℝ} (hα : 0 < α) :
    caFalseAlarmIntegral N Nr α = caFalseAlarmSum N Nr α :=
  caFalseAlarmIntegral_eq_caFalseAlarmSum_of_nonneg N hNr hα.le

end CAFalseAlarmFormulas

section ProbabilisticProposition1

/-- Under $N_r > 0$ independent $\mathrm{Exp}(1 / \sigma^2)$ reference cells $W_j$, the CA-CFAR
detection threshold $\hat{T} = \frac{\alpha}{N_r} \sum_{j=0}^{N_r-1} W_j$ follows a Gamma
distribution with shape $N_r$ and rate $N_r / (\alpha \sigma^2)$. -/
theorem hasLaw_caThreshold {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Nr : ℕ} (hNr : 0 < Nr) {α σSq : ℝ} (hα : 0 < α) (hσ : 0 < σSq)
    {W : Fin Nr → Ω → ℝ} (hW_indep : iIndepFun W P)
    (hW_law : ∀ j, HasLaw (W j) (expMeasure (1 / σSq)) P) :
    HasLaw (fun ω ↦ (α / Nr) * ∑ j : Fin Nr, W j ω)
      (gammaMeasure Nr (Nr / (α * σSq))) P := by
  let _ : Nonempty (Fin Nr) := ⟨⟨0, hNr⟩⟩
  have hr : (0 : ℝ) < 1 / σSq := one_div_pos.mpr hσ
  have hsum : HasLaw (fun ω ↦ ∑ j : Fin Nr, W j ω) (gammaMeasure Nr (1 / σSq)) P := by
    have h := hW_indep.hasLaw_sum_gammaMeasure (s := Finset.univ) hr Finset.univ_nonempty
      (fun _ _ ↦ zero_lt_one) (fun j _ ↦ by simpa only [expMeasure] using hW_law j)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      using h
  have hc : (0 : ℝ) < α / Nr := div_pos hα (Nat.cast_pos.mpr hNr)
  have hscaled := (hasLaw_map (measurable_const_mul (α / Nr)).aemeasurable).comp hsum
  rw [TauCeti.Probability.gammaMeasure_map_const_mul hc] at hscaled
  have hrate : (1 / σSq) / (α / Nr) = Nr / (α * σSq) := by
    field_simp [hα.ne', hσ.ne', (Nat.cast_pos.mpr hNr).ne']
  rwa [hrate] at hscaled

private lemma prob_threshold_le_max_exp_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 0 < N) {σSq : ℝ} (hσ : 0 < σSq)
    {Z : Fin N → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ i, HasLaw (Z i) (expMeasure (1 / σSq)) P)
    {T : Ω → ℝ} {ρ : ℝ → ℝ} (hρ_meas : Measurable ρ) (hρ_nn : ∀ t, 0 ≤ ρ t)
    (hρ_neg : ∀ t < 0, ρ t = 0) (hρ_int : Integrable ρ) (hρ_one : ∫ t, ρ t = 1)
    (hT_law : HasLaw T (volume.withDensity fun t ↦ ENNReal.ofReal (ρ t)) P)
    (hZT : IndepFun (fun ω i ↦ Z i ω) T P) :
    P.real {ω | T ω ≤ Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ Z i ω)} =
      1 - ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-(t / σSq))) ^ N * ρ t := by
  have _ : IsProbabilityMeasure P := hZ_indep.isProbabilityMeasure
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hr : (0 : ℝ) < 1 / σSq := one_div_pos.mpr hσ
  have _ : IsProbabilityMeasure (expMeasure (1 / σSq)) := isProbabilityMeasure_expMeasure hr
  let fZ : (Fin N → ℝ) → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ z i)
  have hfZ : Measurable fZ := by
    have h := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin N)))
      Finset.univ_nonempty fun i _ ↦ (measurable_pi_apply i : Measurable (fun z : Fin N → ℝ ↦ z i))
    convert h using 1
    ext z
    simp [fZ]
  let M : Ω → ℝ := fun ω ↦ fZ (fun i ↦ Z i ω)
  let μM : Measure ℝ :=
    (Measure.pi (α := fun _ : Fin N ↦ ℝ) fun _ ↦ expMeasure (1 / σSq)).map fZ
  have hM_law : HasLaw M μM P :=
    (hasLaw_map (hfZ.aemeasurable
      (μ := Measure.pi (α := fun _ : Fin N ↦ ℝ) fun _ ↦ expMeasure (1 / σSq)))).comp
      (hZ_indep.hasLaw_pi hZ_law)
  have _ : IsProbabilityMeasure μM := hM_law.isProbabilityMeasure_iff.mp ‹_›
  let μT : Measure ℝ := volume.withDensity fun t ↦ ENNReal.ofReal (ρ t)
  have _ : IsProbabilityMeasure μT := hT_law.isProbabilityMeasure_iff.mp ‹_›
  have hTM : IndepFun T M P := hZT.symm.comp measurable_id hfZ
  have hprod := hTM.hasLaw_prod hT_law hM_law
  have hs_meas : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    measurableSet_le measurable_fst measurable_snd
  change P.real {ω | (T ω, M ω).1 ≤ (T ω, M ω).2} = _
  rw [hprod.measureReal_eq hs_meas, measureReal_def, Measure.prod_apply hs_meas]
  have hμM_Ici : ∀ t ∈ Set.Ioi (0 : ℝ),
      μM (Set.Ici t) = ENNReal.ofReal (1 - (1 - Real.exp (-(t / σSq))) ^ N) := by
    intro t ht
    have hpre_lt : fZ ⁻¹' Set.Iio t = Set.pi Set.univ (fun _ : Fin N ↦ Set.Iio t) := by
      ext z
      simp [fZ, Finset.sup'_lt_iff]
    have hIio : μM (Set.Iio t) = (expMeasure (1 / σSq) (Set.Iio t)) ^ N := by
      rw [Measure.map_apply hfZ measurableSet_Iio, hpre_lt, Measure.pi_pi]
      simp
    have hnull : expMeasure (1 / σSq) (Set.Iio t) = expMeasure (1 / σSq) (Set.Iic t) := by
      rw [← Set.Iic_sdiff_right, measure_sdiff_null (measure_singleton t)]
    have hcdf : expMeasure (1 / σSq) (Set.Iic t) =
        ENNReal.ofReal (1 - Real.exp (-(t / σSq))) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, ← cdf_eq_real,
        cdf_expMeasure_eq hr t, ite_eq_left ht.le]
      simp [div_eq_inv_mul]
    have hsub_nn : 0 ≤ 1 - Real.exp (-(t / σSq)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_pos ht hσ).le))
    rw [← Set.compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ,
      hIio, hnull, hcdf, ← ENNReal.ofReal_pow hsub_nn, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (pow_nonneg hsub_nn N)]
  let g : ℝ → ℝ := fun t ↦ if 0 < t then ρ t * (1 - (1 - Real.exp (-(t / σSq))) ^ N) else 0
  have hlint : ∫⁻ t, μM (Prod.mk t ⁻¹' {p : ℝ × ℝ | p.1 ≤ p.2}) ∂μT =
      ∫⁻ t, ENNReal.ofReal (g t) := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hρ_meas.ennreal_ofReal.aemeasurable
      (measurable_measure_prodMk_left hs_meas).aemeasurable]
    have hae : (fun t ↦ ENNReal.ofReal (ρ t) *
        μM (Prod.mk t ⁻¹' {p : ℝ × ℝ | p.1 ≤ p.2})) =ᵐ[volume] fun t ↦ ENNReal.ofReal (g t) := by
      filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht0
      have hmk : Prod.mk t ⁻¹' {p : ℝ × ℝ | p.1 ≤ p.2} = Set.Ici t := rfl
      rcases lt_or_gt_of_ne ht0 with ht | ht
      · simp [g, hρ_neg t ht]
      · rw [hmk, hμM_Ici t ht, ← ENNReal.ofReal_mul (hρ_nn t)]
        simp [g, ht]
    exact lintegral_congr_ae hae
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Ioi (hρ_meas.mul (by fun_prop)) measurable_const
  have hg_nn : ∀ t, 0 ≤ g t := by
    intro t
    dsimp [g]
    split_ifs with ht
    · exact mul_nonneg (hρ_nn t) (sub_nonneg.mpr (pow_le_one₀
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_pos ht hσ).le)))
        (sub_le_self _ (Real.exp_pos _).le)))
    · exact le_rfl
  have hg_int : Integrable g := by
    refine hρ_int.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hg_nn t)]
    dsimp [g]
    split_ifs with ht
    · exact mul_le_of_le_one_right (hρ_nn t) (sub_le_self _ (pow_nonneg
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_pos ht hσ).le))) _))
    · exact hρ_nn t
  have hIoi_ρ : ∫ t in Set.Ioi (0 : ℝ), ρ t = 1 := by
    have hzero : ∫ t in Set.Iic (0 : ℝ), ρ t = 0 := by
      rw [integral_Iic_eq_integral_Iio]
      exact setIntegral_eq_zero_of_forall_eq_zero hρ_neg
    rw [← hρ_one,
      ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hρ_int.integrableOn hρ_int.integrableOn,
      hzero, zero_add]
  have hIoi_sub : IntegrableOn (fun t ↦ (1 - Real.exp (-(t / σSq))) ^ N * ρ t) (Set.Ioi 0) := by
    refine hρ_int.integrableOn.mono' (by fun_prop : Measurable
        (fun t ↦ (1 - Real.exp (-(t / σSq))) ^ N * ρ t)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have h0 : 0 ≤ 1 - Real.exp (-(t / σSq)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_pos ht hσ).le))
    have h1 : (1 - Real.exp (-(t / σSq))) ^ N ≤ 1 :=
      pow_le_one₀ h0 (sub_le_self _ (Real.exp_pos _).le)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 _),
      abs_of_nonneg (hρ_nn t)]
    exact mul_le_of_le_one_left (hρ_nn t) h1
  have hcongr_g : ∫ t in Set.Ioi (0 : ℝ), g t =
      ∫ t in Set.Ioi (0 : ℝ), (ρ t - (1 - Real.exp (-(t / σSq))) ^ N * ρ t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [g, ht, ↓reduceIte]
    ring
  rw [hlint, ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn) hg_meas.aestronglyMeasurable,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi 0)
      (fun t (ht : t ∉ Set.Ioi (0 : ℝ)) ↦ by simp [g, Set.mem_Ioi.not.mp ht]),
    hcongr_g, integral_sub hρ_int.integrableOn hIoi_sub, hIoi_ρ]

/-- Probabilistic Proposition 1 (integral form): under $N > 0$ independent test cells and
$N_r > 0$ independent reference cells distributed as $\mathrm{Exp}(1/\sigma^2)$, the CA-CFAR
false alarm probability equals `caFalseAlarmIntegral N Nr α`. -/
theorem caFalseAlarmProb_eq_caFalseAlarmIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N Nr : ℕ} (hN : 0 < N) (hNr : 0 < Nr) {α σSq : ℝ} (hα : 0 < α) (hσ : 0 < σSq)
    {Z : Fin N → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ i, HasLaw (Z i) (expMeasure (1 / σSq)) P)
    {W : Fin Nr → Ω → ℝ} (hW_indep : iIndepFun W P)
    (hW_law : ∀ j, HasLaw (W j) (expMeasure (1 / σSq)) P)
    (hZW : IndepFun (fun ω i ↦ Z i ω) (fun ω j ↦ W j ω) P) :
    P.real {ω | (α / Nr) * ∑ j : Fin Nr, W j ω ≤
        Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ Z i ω)} =
      caFalseAlarmIntegral N Nr α := by
  have _ : IsProbabilityMeasure P := hZ_indep.isProbabilityMeasure
  let rT : ℝ := Nr / (α * σSq)
  have hrT : 0 < rT := div_pos (Nat.cast_pos.mpr hNr) (mul_pos hα hσ)
  have hNr_pos : (0 : ℝ) < Nr := Nat.cast_pos.mpr hNr
  have hTHat_law : HasLaw (fun ω ↦ (α / Nr) * ∑ j : Fin Nr, W j ω)
      (volume.withDensity fun t ↦ ENNReal.ofReal (gammaPDFReal Nr rT t)) P := by
    simpa only [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal] using
      hasLaw_caThreshold hNr hα hσ hW_indep hW_law
  have hmeas_T : Measurable (fun w : Fin Nr → ℝ ↦ (α / Nr) * ∑ j : Fin Nr, w j) := by fun_prop
  have hZT : IndepFun (fun ω i ↦ Z i ω) (fun ω ↦ (α / Nr) * ∑ j : Fin Nr, W j ω) P :=
    hZW.comp measurable_id hmeas_T
  have hint_one : ∫ t : ℝ, gammaPDFReal Nr rT t = 1 := by
    have h := TauCeti.Probability.integral_gammaMeasure_eq hNr_pos hrT (fun _ ↦ (1 : ℝ))
    simp only [smul_eq_mul, mul_one, integral_const] at h
    have _ := isProbabilityMeasure_gammaMeasure hNr_pos hrT
    simpa using h.symm
  have hprob := prob_threshold_le_max_exp_eq hN hσ hZ_indep hZ_law
    (measurable_gammaPDFReal Nr rT) (gammaPDFReal_nonneg hNr_pos hrT)
    (fun t ht ↦ by rw [gammaPDFReal, ite_eq_right (not_le.mpr ht)])
    (TauCeti.Probability.integrable_gammaPDFReal hNr_pos hrT) hint_one hTHat_law hZT
  rw [hprob, caFalseAlarmIntegral_def]
  congr 1
  have hb : 0 < rT⁻¹ := inv_pos.mpr hrT
  have hzero_mul : (0 : ℝ) = rT⁻¹ * 0 := (mul_zero _).symm
  conv_lhs =>
    rw [hzero_mul, ← integral_comp_mul_left_Ioi'
      (fun t ↦ (1 - Real.exp (-(t / σSq))) ^ N * gammaPDFReal Nr rT t) 0 hb]
  rw [smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hnonneg : 0 ≤ rT⁻¹ * u := mul_nonneg hb.le hu.le
  rw [TauCeti.Probability.gammaPDFReal_nat_eq hNr hnonneg]
  have hexp_arg : rT⁻¹ * u / σSq = α / Nr * u := by
    dsimp [rT]
    field_simp [hα.ne', hσ.ne', hNr_pos.ne']
  have hgamma_arg : rT * (rT⁻¹ * u) = u := mul_inv_cancel_left₀ hrT.ne' u
  have hpow_rT : rT⁻¹ * (rT ^ Nr / ((Nr - 1)! : ℝ) * (rT⁻¹ * u) ^ (Nr - 1)) =
      ((Nr - 1)! : ℝ)⁻¹ * u ^ (Nr - 1) := by
    rw [mul_pow, inv_pow]
    have hrT_pow : rT ^ Nr = rT * rT ^ (Nr - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hNr, pow_succ']
    rw [hrT_pow]
    have hfac_ne : (((Nr - 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hrT.ne', hfac_ne]
  rw [hexp_arg, hgamma_arg]
  calc rT⁻¹ * ((1 - Real.exp (-(α / Nr * u))) ^ N *
        (rT ^ Nr / ((Nr - 1)! : ℝ) * (rT⁻¹ * u) ^ (Nr - 1) * Real.exp (-u)))
      = (1 - Real.exp (-(α / Nr * u))) ^ N *
          (rT⁻¹ * (rT ^ Nr / ((Nr - 1)! : ℝ) * (rT⁻¹ * u) ^ (Nr - 1))) * Real.exp (-u) := by ring
    _ = ((Nr - 1)! : ℝ)⁻¹ *
          ((1 - Real.exp (-(α / Nr) * u)) ^ N * u ^ (Nr - 1) * Real.exp (-u)) := by
        rw [hpow_rT]
        ring_nf

/-- Probabilistic Proposition 1 (sum form): under $N > 0$ independent test cells and $N_r > 0$
independent reference cells distributed as $\mathrm{Exp}(1/\sigma^2)$, the CA-CFAR false alarm
probability equals `caFalseAlarmSum N Nr α`. -/
theorem caFalseAlarmProb_eq_caFalseAlarmSum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N Nr : ℕ} (hN : 0 < N) (hNr : 0 < Nr) {α σSq : ℝ} (hα : 0 < α) (hσ : 0 < σSq)
    {Z : Fin N → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ i, HasLaw (Z i) (expMeasure (1 / σSq)) P)
    {W : Fin Nr → Ω → ℝ} (hW_indep : iIndepFun W P)
    (hW_law : ∀ j, HasLaw (W j) (expMeasure (1 / σSq)) P)
    (hZW : IndepFun (fun ω i ↦ Z i ω) (fun ω j ↦ W j ω) P) :
    P.real {ω | (α / Nr) * ∑ j : Fin Nr, W j ω ≤
        Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ Z i ω)} =
      caFalseAlarmSum N Nr α :=
  (caFalseAlarmProb_eq_caFalseAlarmIntegral hN hNr hα hσ hZ_indep hZ_law hW_indep hW_law hZW).trans
    (caFalseAlarmIntegral_eq_caFalseAlarmSum hNr hα)

/-- Full probabilistic Proposition 1 bundling the Gamma threshold law and both closed-form
expressions for the CA-CFAR false alarm probability. -/
theorem proposition1_caFalseAlarm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N Nr : ℕ} (hN : 0 < N) (hNr : 0 < Nr) {α σSq : ℝ} (hα : 0 < α) (hσ : 0 < σSq)
    {Z : Fin N → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ i, HasLaw (Z i) (expMeasure (1 / σSq)) P)
    {W : Fin Nr → Ω → ℝ} (hW_indep : iIndepFun W P)
    (hW_law : ∀ j, HasLaw (W j) (expMeasure (1 / σSq)) P)
    (hZW : IndepFun (fun ω i ↦ Z i ω) (fun ω j ↦ W j ω) P) :
    HasLaw (fun ω ↦ (α / Nr) * ∑ j : Fin Nr, W j ω)
        (gammaMeasure Nr (Nr / (α * σSq))) P ∧
      P.real {ω | (α / Nr) * ∑ j : Fin Nr, W j ω ≤
          Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ Z i ω)} =
        caFalseAlarmIntegral N Nr α ∧
      P.real {ω | (α / Nr) * ∑ j : Fin Nr, W j ω ≤
          Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ Z i ω)} =
        caFalseAlarmSum N Nr α :=
  ⟨hasLaw_caThreshold hNr hα hσ hW_indep hW_law,
    caFalseAlarmProb_eq_caFalseAlarmIntegral hN hNr hα hσ hZ_indep hZ_law hW_indep hW_law hZW,
    caFalseAlarmProb_eq_caFalseAlarmSum hN hNr hα hσ hZ_indep hZ_law hW_indep hW_law hZW⟩

end ProbabilisticProposition1

section MonotonicityAndThreshold

/-- Continuity of `caFalseAlarmSum N Nr` on `[0, ∞)` for any $N, N_r \in \mathbb{N}$. -/
theorem continuousOn_caFalseAlarmSum (N Nr : ℕ) :
    ContinuousOn (caFalseAlarmSum N Nr) (Set.Ici 0) := by
  unfold caFalseAlarmSum
  refine continuousOn_const.sub (continuousOn_finsetSum _ fun n _ ↦ ?_)
  refine ContinuousOn.div continuousOn_const
    (((continuousOn_const.mul continuousOn_id).div_const _).add continuousOn_const |>.pow _)
    fun α (hα : 0 ≤ α) ↦ ?_
  have hpos : 0 < (n : ℝ) * α / Nr + 1 := by positivity
  exact pow_ne_zero _ hpos.ne'

/-- Strict antitonicity of `caFalseAlarmSum N Nr` on `(0, ∞)` whenever $N > 0$ and $N_r > 0$. -/
theorem strictAntiOn_caFalseAlarmSum {N Nr : ℕ} (hN : 0 < N) (hNr : 0 < Nr) :
    StrictAntiOn (caFalseAlarmSum N Nr) (Set.Ioi 0) := by
  intro α₁ (hα₁ : 0 < α₁) α₂ (hα₂ : 0 < α₂) hlt
  rw [← caFalseAlarmIntegral_eq_caFalseAlarmSum hNr hα₁,
    ← caFalseAlarmIntegral_eq_caFalseAlarmSum hNr hα₂,
    caFalseAlarmIntegral_def, caFalseAlarmIntegral_def]
  have hNr_pos : (0 : ℝ) < Nr := Nat.cast_pos.mpr hNr
  have hfac_pos : (0 : ℝ) < ((Nr - 1)! : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hint₁ := integrableOn_caIntegrand N hNr hα₁.le
  have hint₂ := integrableOn_caIntegrand N hNr hα₂.le
  have hdiff_pos : 0 < ∫ x in Set.Ioi (0 : ℝ),
      ((1 - Real.exp (-(α₂ / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x) -
       (1 - Real.exp (-(α₁ / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x)) := by
    have hpt : ∀ x ∈ Set.Ioi (0 : ℝ), 0 <
        (1 - Real.exp (-(α₂ / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x) -
        (1 - Real.exp (-(α₁ / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x) := by
      intro x (hx : 0 < x)
      have hexp_lt : Real.exp (-(α₂ / Nr) * x) < Real.exp (-(α₁ / Nr) * x) := by
        refine Real.exp_lt_exp.mpr ?_
        nlinarith [div_lt_div_of_pos_right hlt hNr_pos]
      have h0 : 0 ≤ 1 - Real.exp (-(α₁ / Nr) * x) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hx.le))
      have hpow_lt : (1 - Real.exp (-(α₁ / Nr) * x)) ^ N < (1 - Real.exp (-(α₂ / Nr) * x)) ^ N :=
        pow_lt_pow_left₀ (sub_lt_sub_left hexp_lt 1) h0 hN.ne'
      have htail : 0 < x ^ (Nr - 1) * Real.exp (-x) :=
        mul_pos (pow_pos hx _) (Real.exp_pos _)
      nlinarith
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (hpt x hx).le)
      (hint₂.sub hint₁)]
    have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun x ↦
        (1 - Real.exp (-(α₂ / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x) -
        (1 - Real.exp (-(α₁ / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x)) ∩ Set.Ioi 0 :=
      fun x hx ↦ ⟨(hpt x hx).ne', hx⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  rw [integral_sub hint₂ hint₁, sub_pos] at hdiff_pos
  linarith [mul_lt_mul_of_pos_left hdiff_pos hfac_pos]

/-- Right-hand limit at zero: $\lim_{\alpha \to 0^+} \bar{\mathrm{P}}_{\mathrm{FA}}(\alpha) = 1$
whenever $N > 0$. -/
theorem tendsto_caFalseAlarmSum_nhdsGT_zero {N Nr : ℕ} (hN : 0 < N) :
    Tendsto (caFalseAlarmSum N Nr) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
  have hval : caFalseAlarmSum N Nr 0 = 1 := by
    rw [caFalseAlarmSum_def]
    have hbin : ∑ n ∈ Finset.range (N + 1),
        (-1 : ℝ) ^ n * (N.choose n : ℝ) / ((n : ℝ) * 0 / Nr + 1) ^ Nr = 0 := by
      have hsum : ∑ n ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ n * (N.choose n : ℝ) / ((n : ℝ) * 0 / Nr + 1) ^ Nr =
          (-1 + (1 : ℝ)) ^ N := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp
      rw [hsum, neg_add_cancel, zero_pow hN.ne']
    rw [hbin, sub_zero]
  rw [← hval]
  exact ((continuousOn_caFalseAlarmSum N Nr 0 (le_rfl : (0 : ℝ) ≤ 0)).mono_left
    (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self))

/-- High-threshold limit: $\lim_{\alpha \to \infty} \bar{\mathrm{P}}_{\mathrm{FA}}(\alpha) = 0$
whenever $N_r > 0$. -/
theorem tendsto_caFalseAlarmSum_atTop_alpha {N Nr : ℕ} (hNr : 0 < Nr) :
    Tendsto (caFalseAlarmSum N Nr) atTop (𝓝 0) := by
  have hNr_pos : (0 : ℝ) < Nr := Nat.cast_pos.mpr hNr
  have heq : caFalseAlarmSum N Nr = fun α ↦ - ∑ n ∈ Finset.range N,
      (-1 : ℝ) ^ (n + 1) * (N.choose (n + 1) : ℝ) /
        (((n + 1 : ℕ) : ℝ) * α / Nr + 1) ^ Nr := by
    ext α
    rw [caFalseAlarmSum_def, Finset.sum_range_succ']
    simp only [pow_zero, Nat.cast_zero, zero_mul, zero_div, zero_add, one_pow, div_one,
      Nat.choose_zero_right, Nat.cast_one, mul_one]
    ring
  rw [heq, show (0 : ℝ) = - ∑ _n ∈ Finset.range N, (0 : ℝ) by simp]
  refine Tendsto.neg (tendsto_finsetSum (Finset.range N) fun n _ ↦ ?_)
  have hc : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / Nr := div_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hNr_pos
  have hlin : Tendsto (fun α : ℝ ↦ ((n + 1 : ℕ) : ℝ) * α / Nr + 1) atTop atTop := by
    have hmul : Tendsto (fun α : ℝ ↦ (((n + 1 : ℕ) : ℝ) / Nr) * α + 1) atTop atTop :=
      (tendsto_id.const_mul_atTop hc).atTop_add tendsto_const_nhds
    refine hmul.congr fun α ↦ ?_
    ring
  have hpow : Tendsto (fun α : ℝ ↦ (((n + 1 : ℕ) : ℝ) * α / Nr + 1) ^ Nr) atTop atTop :=
    (tendsto_pow_atTop hNr.ne').comp hlin
  exact tendsto_const_nhds.div_atTop hpow

/-- Existence and uniqueness of the CA-CFAR threshold multiplier $\alpha > 0$ attaining any
target false alarm probability $\bar{\mathrm{P}}_{\mathrm{FA}} \in (0, 1)$ when $N > 0$ and
$N_r > 0$. -/
theorem existsUnique_caThresholdMultiplier {N Nr : ℕ} (hN : 0 < N) (hNr : 0 < Nr)
    {pFA : ℝ} (hpFA : pFA ∈ Set.Ioo 0 1) :
    ∃! α : ℝ, 0 < α ∧ caFalseAlarmSum N Nr α = pFA := by
  have ha_ev : ∀ᶠ α in nhdsWithin 0 (Set.Ioi 0), pFA < caFalseAlarmSum N Nr α :=
    (tendsto_caFalseAlarmSum_nhdsGT_zero hN).eventually (Ioi_mem_nhds hpFA.2)
  obtain ⟨a, ha_gt, ha_pos⟩ := (ha_ev.and self_mem_nhdsWithin).exists
  have hb_ev : ∀ᶠ α in atTop, caFalseAlarmSum N Nr α < pFA :=
    (tendsto_caFalseAlarmSum_atTop_alpha hNr).eventually (Iio_mem_nhds hpFA.1)
  obtain ⟨b, hb_le, hb_lt⟩ := ((eventually_ge_atTop a).and hb_ev).exists
  have hcont : ContinuousOn (caFalseAlarmSum N Nr) (Set.Icc a b) :=
    (continuousOn_caFalseAlarmSum N Nr).mono (fun x hx ↦ le_trans (le_of_lt ha_pos) hx.1)
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc' hb_le hcont ⟨hb_lt.le, ha_gt.le⟩
  refine ⟨α, ⟨lt_of_lt_of_le ha_pos hα_mem.1, hα_eq⟩, fun α' ⟨hα'_pos, hα'_eq⟩ ↦ ?_⟩
  exact (strictAntiOn_caFalseAlarmSum hN hNr).injOn hα'_pos
    (lt_of_lt_of_le ha_pos hα_mem.1) (hα'_eq.trans hα_eq.symm)

end MonotonicityAndThreshold

section Remark1LargeWindow

/-- Large-reference-window limit: for any $N \in \mathbb{N}$ and $\alpha > 0$, as $N_r \to \infty$
the CA-CFAR false alarm probability converges to the noise-aware NOMP false alarm probability
$1 - (1 - \mathrm{e}^{-\alpha})^N$. -/
theorem tendsto_caFalseAlarmSum_atTop_nr (N : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun Nr : ℕ ↦ caFalseAlarmSum N Nr α)
      atTop (𝓝 (1 - (1 - Real.exp (-α)) ^ N)) := by
  have _ := hα
  have hbin : (1 - Real.exp (-α)) ^ N = ∑ n ∈ Finset.range (N + 1),
      (-1 : ℝ) ^ n * (N.choose n : ℝ) / Real.exp ((n : ℝ) * α) := by
    rw [sub_eq_add_neg, add_comm, add_pow (-Real.exp (-α)) 1 N]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [one_pow, mul_one]
    rw [neg_eq_neg_one_mul, mul_pow, ← Real.exp_nat_mul, mul_neg, Real.exp_neg, div_eq_mul_inv]
    ring_nf
  rw [hbin]
  refine tendsto_const_nhds.sub (tendsto_finsetSum (Finset.range (N + 1)) fun n _ ↦ ?_)
  have hlim : Tendsto (fun Nr : ℕ ↦ ((n : ℝ) * α / Nr + 1) ^ Nr)
      atTop (𝓝 (Real.exp ((n : ℝ) * α))) := by
    simpa only [add_comm] using Real.tendsto_one_add_div_pow_exp ((n : ℝ) * α)
  exact tendsto_const_nhds.div hlim (Real.exp_ne_zero _)

/-- Equivalence between the large-window false alarm equation
$1 - (1 - \mathrm{e}^{-\alpha})^N = \bar{\mathrm{P}}_{\mathrm{FA}}$ and the noise-aware NOMP
threshold formula $\alpha = \alpha'_{\mathrm{NOMP}}(N, \bar{\mathrm{P}}_{\mathrm{FA}})$ for
$N > 0$, $\alpha > 0$, and $\bar{\mathrm{P}}_{\mathrm{FA}} \in (0, 1)$. -/
theorem one_sub_one_sub_exp_neg_eq_iff_nompThreshold {N : ℕ} (hN : 0 < N)
    {α pFA : ℝ} (hα : 0 < α) (hpFA : pFA ∈ Set.Ioo 0 1) :
    1 - (1 - Real.exp (-α)) ^ N = pFA ↔ α = nompThreshold N pFA := by
  constructor
  · intro h
    have hpow : (1 - Real.exp (-α)) ^ N = 1 - pFA := by linarith
    have hbase : 0 < 1 - Real.exp (-α) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hα))
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hrpow : 1 - Real.exp (-α) = (1 - pFA) ^ ((1 : ℝ) / N) := by
      calc 1 - Real.exp (-α)
          = ((1 - Real.exp (-α)) ^ (N : ℝ)) ^ ((1 : ℝ) / N) := by
              rw [← Real.rpow_mul hbase.le, mul_one_div_cancel hN_pos.ne', Real.rpow_one]
        _ = ((1 - Real.exp (-α)) ^ N) ^ ((1 : ℝ) / N) := by rw [Real.rpow_natCast]
        _ = (1 - pFA) ^ ((1 : ℝ) / N) := by rw [hpow]
    have hexp : Real.exp (-α) = 1 - (1 - pFA) ^ ((1 : ℝ) / N) := by linarith
    rw [nompThreshold_def, ← hexp, Real.log_exp, neg_neg]
  · rintro rfl
    rw [one_sub_one_sub_exp_neg_nompThreshold_pow hN hpFA.1 hpFA.2.le]
    ring

end Remark1LargeWindow

section Remark2HighThresholdApproximation

/-- Unsigned $n$-th term $\binom{N}{n} \bigl(\frac{n \alpha}{N_r} + 1\bigr)^{-N_r}$ in the
alternating binomial expansion of the CA-CFAR false alarm probability. -/
noncomputable def caFalseAlarmTerm (N Nr n : ℕ) (α : ℝ) : ℝ :=
  (N.choose n : ℝ) / ((n : ℝ) * α / Nr + 1) ^ Nr

theorem caFalseAlarmTerm_def (N Nr n : ℕ) (α : ℝ) :
    caFalseAlarmTerm N Nr n α = (N.choose n : ℝ) / ((n : ℝ) * α / Nr + 1) ^ Nr := rfl

theorem caFalseAlarmTerm_one (N : ℕ) {Nr : ℕ} (hNr : 0 < Nr) {α : ℝ} (hα : 0 ≤ α) :
    caFalseAlarmTerm N Nr 1 α = (N : ℝ) * (α / Nr + 1) ^ (-(Nr : ℝ)) := by
  have _ := hNr
  have hpos : 0 ≤ α / Nr + 1 := by positivity
  rw [caFalseAlarmTerm_def, Nat.choose_one_right, Nat.cast_one, one_mul,
    Real.rpow_neg hpos, Real.rpow_natCast, div_eq_mul_inv]

/-- Exact ratio between the leading single-bin term ($n = 1$) and the $n$-th term ($2 \le n \le N$)
in the CA-CFAR false alarm series. -/
theorem caFalseAlarmTermRatio_eq {N Nr n : ℕ} (hNr : 0 < Nr) (hn2 : 2 ≤ n) (hnN : n ≤ N)
    {α : ℝ} (hα : 0 < α) :
    caFalseAlarmTerm N Nr 1 α / caFalseAlarmTerm N Nr n α =
      ((N - n)! * n ! : ℝ) / ((N - 1)! : ℝ) * (((n : ℝ) * α + Nr) / (α + Nr)) ^ Nr := by
  have hNr_pos : (0 : ℝ) < Nr := Nat.cast_pos.mpr hNr
  have h1_pos : (0 : ℝ) < α + Nr := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) * α + Nr := by positivity
  have hchoose : (N.choose n : ℝ) = (N ! : ℝ) / ((n ! : ℝ) * ((N - n)! : ℝ)) := by
    have hdvd : n ! * (N - n)! ∣ N ! := Nat.factorial_mul_factorial_dvd_factorial hnN
    rw [Nat.choose_eq_factorial_div_factorial hnN, Nat.cast_div hdvd (by positivity)]
    push_cast
    rfl
  have hfacN : (N ! : ℝ) = (N : ℝ) * ((N - 1)! : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : N ≠ 0)).symm
  rw [caFalseAlarmTerm_def, caFalseAlarmTerm_def, Nat.choose_one_right, Nat.cast_one, one_mul,
    hchoose, hfacN]
  have hbase1 : α / Nr + 1 = (α + Nr) / Nr := by field_simp [hNr_pos.ne']
  have hbasen : (n : ℝ) * α / Nr + 1 = ((n : ℝ) * α + Nr) / Nr := by field_simp [hNr_pos.ne']
  rw [hbase1, hbasen, div_pow, div_pow, div_pow]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac1_ne : (((N - 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfacn_ne : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfacNn_ne : (((N - n)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hN_ne, hfac1_ne, hfacn_ne, hfacNn_ne, hNr_pos.ne', h1_pos.ne', hn_pos.ne']

private lemma one_sub_pow_bounds (N : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (1 - u) ^ N - (1 - (N : ℝ) * u) ∧
      (1 - u) ^ N - (1 - (N : ℝ) * u) ≤ (N.choose 2 : ℝ) * u ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hid : (1 - u) ^ (N + 1) - (1 - ((N + 1 : ℕ) : ℝ) * u) =
        (1 - u) * ((1 - u) ^ N - (1 - (N : ℝ) * u)) + (N : ℝ) * u ^ 2 := by
      push_cast
      ring
    have hchoose : (((N + 1).choose 2 : ℕ) : ℝ) = (N.choose 2 : ℝ) + (N : ℝ) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      push_cast
      ring
    rw [hid, hchoose]
    have h1u_nn : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have h1u_le : 1 - u ≤ 1 := sub_le_self 1 hu0
    constructor
    · exact add_nonneg (mul_nonneg h1u_nn ih.1) (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg u))
    · have hmul : (1 - u) * ((1 - u) ^ N - (1 - (N : ℝ) * u)) ≤ (N.choose 2 : ℝ) * u ^ 2 :=
        calc (1 - u) * ((1 - u) ^ N - (1 - (N : ℝ) * u))
            ≤ 1 * ((1 - u) ^ N - (1 - (N : ℝ) * u)) := mul_le_mul_of_nonneg_right h1u_le ih.1
          _ = (1 - u) ^ N - (1 - (N : ℝ) * u) := one_mul _
          _ ≤ (N.choose 2 : ℝ) * u ^ 2 := ih.2
      linarith

/-- Union-bound upper estimate: the CA-CFAR false alarm probability never exceeds $N$ times the
single-bin CA-CFAR false alarm probability $N (\alpha / N_r + 1)^{-N_r}$. -/
theorem caFalseAlarmSum_le_mul_bin {N Nr : ℕ} (hNr : 0 < Nr)
    {α : ℝ} (hα : 0 < α) :
    caFalseAlarmSum N Nr α ≤ (N : ℝ) * (α / Nr + 1) ^ (-(Nr : ℝ)) := by
  rw [← caFalseAlarmIntegral_eq_caFalseAlarmSum hNr hα, caFalseAlarmIntegral_def]
  have hNr_pos : (0 : ℝ) < Nr := Nat.cast_pos.mpr hNr
  have hfac_pos : (0 : ℝ) < ((Nr - 1)! : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hint1 : IntegrableOn (fun x : ℝ ↦ x ^ (Nr - 1) * Real.exp (-x)) (Set.Ioi 0) := by
    simpa only [one_mul] using integrableOn_pow_mul_exp_neg_mul_Ioi (Nr - 1) one_pos
  have hint2 : IntegrableOn
      (fun x : ℝ ↦ (N : ℝ) * (x ^ (Nr - 1) * Real.exp (-((α / Nr + 1) * x)))) (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul_Ioi (Nr - 1) (by positivity)).const_mul _
  have hmono : ∫ x in Set.Ioi (0 : ℝ),
        (x ^ (Nr - 1) * Real.exp (-x) -
          (N : ℝ) * (x ^ (Nr - 1) * Real.exp (-((α / Nr + 1) * x)))) ≤
      ∫ x in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-(α / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x) := by
    refine setIntegral_mono_on (hint1.sub hint2) (integrableOn_caIntegrand N hNr hα.le)
      measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hu0 : 0 ≤ Real.exp (-(α / Nr) * x) := (Real.exp_pos _).le
    have hu1 : Real.exp (-(α / Nr) * x) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hx.le)
    have hpow := (one_sub_pow_bounds N hu0 hu1).1
    have hexp :
        Real.exp (-(α / Nr) * x) * Real.exp (-x) = Real.exp (-((α / Nr + 1) * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have htail : 0 ≤ x ^ (Nr - 1) * Real.exp (-x) :=
      mul_nonneg (pow_nonneg hx.le _) (Real.exp_pos _).le
    calc x ^ (Nr - 1) * Real.exp (-x) - (N : ℝ) * (x ^ (Nr - 1) * Real.exp (-((α / Nr + 1) * x)))
        = (1 - (N : ℝ) * Real.exp (-(α / Nr) * x)) * (x ^ (Nr - 1) * Real.exp (-x)) := by
            rw [← hexp]; ring
      _ ≤ (1 - Real.exp (-(α / Nr) * x)) ^ N * (x ^ (Nr - 1) * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_right (by linarith) htail
      _ = (1 - Real.exp (-(α / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x) := by ring
  rw [integral_sub hint1 hint2] at hmono
  have hi1 : ∫ x in Set.Ioi (0 : ℝ), x ^ (Nr - 1) * Real.exp (-x) = ((Nr - 1)! : ℝ) := by
    have h := integral_pow_mul_exp_neg_mul_Ioi (Nr - 1) one_pos
    simpa only [one_mul, one_pow, div_one] using h
  have hi2 : ∫ x in Set.Ioi (0 : ℝ), (N : ℝ) * (x ^ (Nr - 1) * Real.exp (-((α / Nr + 1) * x))) =
      (N : ℝ) * (((Nr - 1)! : ℝ) / (α / Nr + 1) ^ Nr) := by
    rw [integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi (Nr - 1) (by positivity),
      Nat.sub_add_cancel hNr]
  rw [hi1, hi2] at hmono
  have hfac_ne : (((Nr - 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdiv : ((Nr - 1)! : ℝ)⁻¹ *
      (((Nr - 1)! : ℝ) - (N : ℝ) * (((Nr - 1)! : ℝ) / (α / Nr + 1) ^ Nr)) =
      1 - (N : ℝ) * (α / Nr + 1) ^ (-(Nr : ℝ)) := by
    rw [Real.rpow_neg (by positivity : 0 ≤ α / Nr + 1), Real.rpow_natCast]
    field_simp [hfac_ne]
  have hmul := mul_le_mul_of_nonneg_left hmono hfac_pos.le
  rw [hdiv] at hmul
  linarith

/-- Quantitative Bonferroni remainder bound for the high-threshold approximation:
$|\bar{\mathrm{P}}_{\mathrm{FA}} - N (\alpha / N_r + 1)^{-N_r}| \le
\binom{N}{2} (2\alpha / N_r + 1)^{-N_r}$. -/
theorem abs_caFalseAlarmSum_sub_mul_bin_le {N Nr : ℕ} (hNr : 0 < Nr)
    {α : ℝ} (hα : 0 < α) :
    |caFalseAlarmSum N Nr α - (N : ℝ) * (α / Nr + 1) ^ (-(Nr : ℝ))| ≤
      (N.choose 2 : ℝ) * (2 * α / Nr + 1) ^ (-(Nr : ℝ)) := by
  have hle := caFalseAlarmSum_le_mul_bin (N := N) hNr hα
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  rw [← caFalseAlarmIntegral_eq_caFalseAlarmSum hNr hα, caFalseAlarmIntegral_def]
  have hNr_pos : (0 : ℝ) < Nr := Nat.cast_pos.mpr hNr
  have hfac_pos : (0 : ℝ) < ((Nr - 1)! : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hfac_ne : (((Nr - 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hint1 : IntegrableOn (fun x : ℝ ↦ x ^ (Nr - 1) * Real.exp (-x)) (Set.Ioi 0) := by
    simpa only [one_mul] using integrableOn_pow_mul_exp_neg_mul_Ioi (Nr - 1) one_pos
  have hint2 : IntegrableOn
      (fun x : ℝ ↦ (N : ℝ) * (x ^ (Nr - 1) * Real.exp (-((α / Nr + 1) * x)))) (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul_Ioi (Nr - 1) (by positivity)).const_mul _
  have hint3 : IntegrableOn
      (fun x : ℝ ↦ (N.choose 2 : ℝ) * (x ^ (Nr - 1) * Real.exp (-((2 * α / Nr + 1) * x))))
      (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul_Ioi (Nr - 1) (by positivity)).const_mul _
  have hbound : ∫ x in Set.Ioi (0 : ℝ),
        ((1 - Real.exp (-(α / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x) -
          (x ^ (Nr - 1) * Real.exp (-x) -
            (N : ℝ) * (x ^ (Nr - 1) * Real.exp (-((α / Nr + 1) * x))))) ≤
      ∫ x in Set.Ioi (0 : ℝ),
        (N.choose 2 : ℝ) * (x ^ (Nr - 1) * Real.exp (-((2 * α / Nr + 1) * x))) := by
    refine setIntegral_mono_on ((integrableOn_caIntegrand N hNr hα.le).sub (hint1.sub hint2))
      hint3 measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have hu0 : 0 ≤ Real.exp (-(α / Nr) * x) := (Real.exp_pos _).le
    have hu1 : Real.exp (-(α / Nr) * x) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hx.le)
    have hpow := (one_sub_pow_bounds N hu0 hu1).2
    have hexp1 : Real.exp (-(α / Nr) * x) * Real.exp (-x) = Real.exp (-((α / Nr + 1) * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp2 : (Real.exp (-(α / Nr) * x)) ^ 2 * Real.exp (-x) =
        Real.exp (-((2 * α / Nr + 1) * x)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have htail : 0 ≤ x ^ (Nr - 1) * Real.exp (-x) :=
      mul_nonneg (pow_nonneg hx.le _) (Real.exp_pos _).le
    calc (1 - Real.exp (-(α / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x) -
          (x ^ (Nr - 1) * Real.exp (-x) -
            (N : ℝ) * (x ^ (Nr - 1) * Real.exp (-((α / Nr + 1) * x))))
        = ((1 - Real.exp (-(α / Nr) * x)) ^ N - (1 - (N : ℝ) * Real.exp (-(α / Nr) * x))) *
            (x ^ (Nr - 1) * Real.exp (-x)) := by rw [← hexp1]; ring
      _ ≤ ((N.choose 2 : ℝ) * (Real.exp (-(α / Nr) * x)) ^ 2) *
            (x ^ (Nr - 1) * Real.exp (-x)) := mul_le_mul_of_nonneg_right hpow htail
      _ = (N.choose 2 : ℝ) * (x ^ (Nr - 1) * Real.exp (-((2 * α / Nr + 1) * x))) := by
            rw [← hexp2]; ring
  have hsub1 : ∫ x in Set.Ioi (0 : ℝ),
      ((1 - Real.exp (-(α / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x) -
        (x ^ (Nr - 1) * Real.exp (-x) -
          (N : ℝ) * (x ^ (Nr - 1) * Real.exp (-((α / Nr + 1) * x))))) =
      (∫ x in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-(α / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x)) -
      (∫ x in Set.Ioi (0 : ℝ), x ^ (Nr - 1) * Real.exp (-x) -
        (N : ℝ) * (x ^ (Nr - 1) * Real.exp (-((α / Nr + 1) * x)))) :=
    integral_sub (integrableOn_caIntegrand N hNr hα.le) (hint1.sub hint2)
  rw [hsub1, integral_sub hint1 hint2] at hbound
  have hi1 : ∫ x in Set.Ioi (0 : ℝ), x ^ (Nr - 1) * Real.exp (-x) = ((Nr - 1)! : ℝ) := by
    simpa only [one_mul, one_pow, div_one] using integral_pow_mul_exp_neg_mul_Ioi (Nr - 1) one_pos
  have hi2 : ∫ x in Set.Ioi (0 : ℝ), (N : ℝ) * (x ^ (Nr - 1) * Real.exp (-((α / Nr + 1) * x))) =
      (N : ℝ) * (((Nr - 1)! : ℝ) / (α / Nr + 1) ^ Nr) := by
    rw [integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi (Nr - 1) (by positivity),
      Nat.sub_add_cancel hNr]
  have hi3 : ∫ x in Set.Ioi (0 : ℝ),
      (N.choose 2 : ℝ) * (x ^ (Nr - 1) * Real.exp (-((2 * α / Nr + 1) * x))) =
      (N.choose 2 : ℝ) * (((Nr - 1)! : ℝ) / (2 * α / Nr + 1) ^ Nr) := by
    rw [integral_const_mul, integral_pow_mul_exp_neg_mul_Ioi (Nr - 1) (by positivity),
      Nat.sub_add_cancel hNr]
  rw [hi1, hi2, hi3] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound hfac_pos.le
  have hrpow1 : (α / Nr + 1) ^ (-(Nr : ℝ)) = ((α / Nr + 1) ^ Nr)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hrpow2 : (2 * α / Nr + 1) ^ (-(Nr : ℝ)) = ((2 * α / Nr + 1) ^ Nr)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [hrpow1, hrpow2]
  have hEqL : ((Nr - 1)! : ℝ)⁻¹ *
      ((∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-(α / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x)) -
        (((Nr - 1)! : ℝ) - (N : ℝ) * (((Nr - 1)! : ℝ) / (α / Nr + 1) ^ Nr))) =
      (N : ℝ) * ((α / Nr + 1) ^ Nr)⁻¹ -
        (1 - ((Nr - 1)! : ℝ)⁻¹ * ∫ x in Set.Ioi (0 : ℝ),
          (1 - Real.exp (-(α / Nr) * x)) ^ N * x ^ (Nr - 1) * Real.exp (-x)) := by
    field_simp [hfac_ne]
    ring
  have hEqR : ((Nr - 1)! : ℝ)⁻¹ *
      ((N.choose 2 : ℝ) * (((Nr - 1)! : ℝ) / (2 * α / Nr + 1) ^ Nr)) =
      (N.choose 2 : ℝ) * ((2 * α / Nr + 1) ^ Nr)⁻¹ := by
    field_simp [hfac_ne]
  rwa [hEqL, hEqR] at hmul

end Remark2HighThresholdApproximation

section Remark3OSCFAR

/-- Repaired real-valued probability density function of the OS-CFAR threshold
$\hat{T} = \alpha_{\mathrm{OS}} W_{(r)}$ for $N_r$ independent $\mathrm{Exp}(1/\sigma^2)$
reference cells, $1 \le r \le N_r$, and threshold multiplier $\alpha_{\mathrm{OS}} > 0$. -/
noncomputable def osThresholdPDFReal (Nr r : ℕ) (αOS σSq t : ℝ) : ℝ :=
  if 0 ≤ t then
    (r : ℝ) / (αOS * σSq) * (Nr.choose r : ℝ) *
      Real.exp (-(t / (αOS * σSq))) ^ (Nr - r + 1) *
      (1 - Real.exp (-(t / (αOS * σSq)))) ^ (r - 1)
  else 0

theorem osThresholdPDFReal_def (Nr r : ℕ) (αOS σSq t : ℝ) :
    osThresholdPDFReal Nr r αOS σSq t =
      if 0 ≤ t then
        (r : ℝ) / (αOS * σSq) * (Nr.choose r : ℝ) *
          Real.exp (-(t / (αOS * σSq))) ^ (Nr - r + 1) *
          (1 - Real.exp (-(t / (αOS * σSq)))) ^ (r - 1)
      else 0 := rfl

theorem osThresholdPDFReal_of_nonneg (Nr r : ℕ) (αOS σSq : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    osThresholdPDFReal Nr r αOS σSq t =
      (r : ℝ) / (αOS * σSq) * (Nr.choose r : ℝ) *
        Real.exp (-(t / (αOS * σSq))) ^ (Nr - r + 1) *
        (1 - Real.exp (-(t / (αOS * σSq)))) ^ (r - 1) :=
  ite_eq_left ht

theorem osThresholdPDFReal_of_neg (Nr r : ℕ) (αOS σSq : ℝ) {t : ℝ} (ht : t < 0) :
    osThresholdPDFReal Nr r αOS σSq t = 0 :=
  ite_eq_right (not_le.mpr ht)

theorem osThresholdPDFReal_nonneg (Nr r : ℕ) {αOS σSq : ℝ} (hα : 0 < αOS) (hσ : 0 < σSq)
    (t : ℝ) : 0 ≤ osThresholdPDFReal Nr r αOS σSq t := by
  rw [osThresholdPDFReal_def]
  split_ifs with ht
  · have h1 : 0 ≤ 1 - Real.exp (-(t / (αOS * σSq))) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    positivity
  · exact le_rfl

private lemma measurable_osThresholdPDFReal (Nr r : ℕ) (αOS σSq : ℝ) :
    Measurable (osThresholdPDFReal Nr r αOS σSq) := by
  unfold osThresholdPDFReal
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private lemma r_mul_choose_eq_inv_beta {Nr r : ℕ} (hr1 : 1 ≤ r) (hrNr : r ≤ Nr) :
    (r : ℝ) * (Nr.choose r : ℝ) = (ProbabilityTheory.beta r (Nr - r + 1))⁻¹ := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  rw [ProbabilityTheory.beta]
  have hadd : (r : ℝ) + ((Nr - r + 1 : ℕ) : ℝ) = ((Nr + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : r + (Nr - r + 1) = Nr + 1)
  have hG1 : Real.Gamma (r : ℝ) = ((r - 1)! : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr1
    simp [Real.Gamma_nat_eq_factorial]
  have hG2 : Real.Gamma ((Nr - r + 1 : ℕ) : ℝ) = ((Nr - r)! : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have hG3 : Real.Gamma ((Nr + 1 : ℕ) : ℝ) = (Nr ! : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have hchoose : (Nr.choose r : ℝ) = (Nr ! : ℝ) / ((r ! : ℝ) * ((Nr - r)! : ℝ)) := by
    have hdvd : r ! * (Nr - r)! ∣ Nr ! := Nat.factorial_mul_factorial_dvd_factorial hrNr
    rw [Nat.choose_eq_factorial_div_factorial hrNr, Nat.cast_div hdvd (by positivity)]
    push_cast
    rfl
  have hfacr : (r ! : ℝ) = (r : ℝ) * ((r - 1)! : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : r ≠ 0)).symm
  have hcast : ((Nr - r + 1 : ℕ) : ℝ) = (Nr : ℝ) - r + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hrNr, Nat.cast_one]
  rw [← hcast, hadd, hG1, hG2, hG3, hchoose, hfacr]
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have hfac1_ne : (((r - 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2_ne : (((Nr - r)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hr_ne, hfac1_ne, hfac2_ne]

private lemma osThresholdPDFReal_antideriv
    {Nr r : ℕ} (hr1 : 1 ≤ r) (hrNr : r ≤ Nr) {αOS σSq : ℝ} (hα : 0 < αOS) (hσ : 0 < σSq) :
    let lam : ℝ := (αOS * σSq)⁻¹
    let F : ℝ → ℝ := fun u ↦
      (ProbabilityTheory.beta r (Nr - r + 1))⁻¹ *
        ∫ s in (0 : ℝ)..u, s ^ (r - 1) * (1 - s) ^ (Nr - r)
    let G : ℝ → ℝ := fun t ↦ F (1 - Real.exp (-(lam * t)))
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt G (osThresholdPDFReal Nr r αOS σSq t) t) ∧
      G 0 = 0 ∧
      Tendsto G atTop (𝓝 1) := by
  intro lam F G
  have hcont_integrand : Continuous (fun s : ℝ ↦ s ^ (r - 1) * (1 - s) ^ (Nr - r)) := by fun_prop
  have hcont_F : Continuous F :=
    (intervalIntegral.continuous_primitive
      (fun a b ↦ hcont_integrand.intervalIntegrable a b) 0).const_mul _
  have hderiv_F : ∀ u : ℝ,
      HasDerivAt F ((ProbabilityTheory.beta r (Nr - r + 1))⁻¹ *
        (u ^ (r - 1) * (1 - u) ^ (Nr - r))) u := fun u ↦
    (intervalIntegral.integral_hasDerivAt_right (hcont_integrand.intervalIntegrable 0 u)
      (hcont_integrand.stronglyMeasurableAtFilter _ _) hcont_integrand.continuousAt).const_mul _
  refine ⟨?_, ?_, ?_⟩
  · intro t (ht : 0 ≤ t)
    have hu : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-(lam * x)))
        (lam * Real.exp (-(lam * t))) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(lam * x)) (-lam) t := by
        have h0 := ((hasDerivAt_id t).const_mul lam).neg
        rw [mul_one] at h0
        exact h0
      simpa [mul_comm] using (h1.exp).const_sub 1
    have hcomp := (hderiv_F (1 - Real.exp (-(lam * t)))).comp t hu
    refine hcomp.congr_deriv ?_
    rw [osThresholdPDFReal_of_nonneg Nr r αOS σSq ht]
    have hB : (ProbabilityTheory.beta r (Nr - r + 1))⁻¹ = (r : ℝ) * (Nr.choose r : ℝ) :=
      (r_mul_choose_eq_inv_beta hr1 hrNr).symm
    have h1sub : 1 - (1 - Real.exp (-(lam * t))) = Real.exp (-(lam * t)) := by ring
    have hexp_arg : -(lam * t) = -(t / (αOS * σSq)) := by
      dsimp [lam]; ring
    rw [hB, h1sub, hexp_arg]
    have hpow : Real.exp (-(t / (αOS * σSq))) ^ (Nr - r) * Real.exp (-(t / (αOS * σSq))) =
        Real.exp (-(t / (αOS * σSq))) ^ (Nr - r + 1) := by
      rw [← pow_succ]
    have hlam : lam = (αOS * σSq)⁻¹ := rfl
    rw [hlam]
    calc (r : ℝ) * (Nr.choose r : ℝ) *
          ((1 - Real.exp (-(t / (αOS * σSq)))) ^ (r - 1) *
            Real.exp (-(t / (αOS * σSq))) ^ (Nr - r)) *
          ((αOS * σSq)⁻¹ * Real.exp (-(t / (αOS * σSq))))
        = (r : ℝ) / (αOS * σSq) * (Nr.choose r : ℝ) *
            (Real.exp (-(t / (αOS * σSq))) ^ (Nr - r) * Real.exp (-(t / (αOS * σSq)))) *
            (1 - Real.exp (-(t / (αOS * σSq)))) ^ (r - 1) := by ring
      _ = (r : ℝ) / (αOS * σSq) * (Nr.choose r : ℝ) *
            Real.exp (-(t / (αOS * σSq))) ^ (Nr - r + 1) *
            (1 - Real.exp (-(t / (αOS * σSq)))) ^ (r - 1) := by rw [hpow]
  · simp [G, F]
  · have hlam_pos : 0 < lam := inv_pos.mpr (mul_pos hα hσ)
    have hneg_top : Tendsto (fun t : ℝ ↦ -(lam * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hlam_pos)
    have hu_top : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-(lam * t))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hneg_top)
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    have hNr_pos : (0 : ℝ) < (Nr : ℝ) - r + 1 := by
      have : (r : ℝ) ≤ Nr := Nat.cast_le.mpr hrNr
      linarith
    have hF1 : F 1 = 1 := by
      have hreg := TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hr_pos hNr_pos
        ⟨zero_le_one, le_rfl⟩
      rw [TauCeti.regularizedIncompleteBeta_eq_one_of_one_le hr_pos.le hNr_pos le_rfl] at hreg
      have hint_eq : ∫ s in (0 : ℝ)..1, s ^ ((r : ℝ) - 1) * (1 - s) ^ ((Nr : ℝ) - r + 1 - 1) =
          ∫ s in (0 : ℝ)..1, s ^ (r - 1) * (1 - s) ^ (Nr - r) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub hr1, Nat.cast_one]
        have hNr_cast : ((Nr - r : ℕ) : ℝ) = (Nr : ℝ) - r + 1 - 1 := by
          rw [Nat.cast_sub hrNr]; ring
        rw [← hr_cast, ← hNr_cast, Real.rpow_natCast, Real.rpow_natCast]
      rw [hint_eq] at hreg
      dsimp [F]
      rw [inv_mul_eq_div, ← hreg]
    rw [← hF1]
    exact hcont_F.continuousAt.tendsto.comp hu_top

private lemma integrable_osThresholdPDFReal {Nr r : ℕ} (hr1 : 1 ≤ r) (hrNr : r ≤ Nr)
    {αOS σSq : ℝ} (hα : 0 < αOS) (hσ : 0 < σSq) :
    Integrable (osThresholdPDFReal Nr r αOS σSq) := by
  obtain ⟨hderiv, _, htop⟩ := osThresholdPDFReal_antideriv hr1 hrNr hα hσ
  have hIoi : IntegrableOn (osThresholdPDFReal Nr r αOS σSq) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun t _ ↦ osThresholdPDFReal_nonneg Nr r hα hσ t) htop
  have hIic : IntegrableOn (osThresholdPDFReal Nr r αOS σSq) (Set.Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    exact integrableOn_zero.congr_fun
      (fun t ht ↦ (osThresholdPDFReal_of_neg Nr r αOS σSq ht).symm) measurableSet_Iio
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi]
  exact hIic.union hIoi

/-- Unit-integral normalization of `osThresholdPDFReal`: for $1 \le r \le N_r$,
$\alpha_{\mathrm{OS}} > 0$, and $\sigma^2 > 0$,
$\int_{-\infty}^{+\infty} p_{\hat{T}}(t)\,\mathrm{d}t = 1$. -/
theorem integral_osThresholdPDFReal_eq_one {Nr r : ℕ} (hr1 : 1 ≤ r) (hrNr : r ≤ Nr)
    {αOS σSq : ℝ} (hα : 0 < αOS) (hσ : 0 < σSq) :
    ∫ t : ℝ, osThresholdPDFReal Nr r αOS σSq t = 1 := by
  obtain ⟨hderiv, hzero, htop⟩ := osThresholdPDFReal_antideriv hr1 hrNr hα hσ
  have hIoi_eq : ∫ t in Set.Ioi (0 : ℝ), osThresholdPDFReal Nr r αOS σSq t = 1 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun t _ ↦ osThresholdPDFReal_nonneg Nr r hα hσ t) htop, hzero, sub_zero]
  have hint := integrable_osThresholdPDFReal hr1 hrNr hα hσ
  have hIic_eq : ∫ t in Set.Iic (0 : ℝ), osThresholdPDFReal Nr r αOS σSq t = 0 := by
    rw [integral_Iic_eq_integral_Iio]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ osThresholdPDFReal_of_neg Nr r αOS σSq ht
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hint.integrableOn hint.integrableOn,
    hIic_eq, hIoi_eq, zero_add]

/-- Distributional law of the OS-CFAR threshold $\hat{T} = \alpha_{\mathrm{OS}} W_{(r)}$ under
$N_r$ independent $\mathrm{Exp}(1/\sigma^2)$ reference cells and $1 \le r \le N_r$. -/
theorem hasLaw_osThreshold {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Nr r : ℕ} (hr1 : 1 ≤ r) (hrNr : r ≤ Nr) {αOS σSq : ℝ} (hα : 0 < αOS) (hσ : 0 < σSq)
    {W : Fin Nr → Ω → ℝ} (hW_indep : iIndepFun W P)
    (hW_law : ∀ j, HasLaw (W j) (expMeasure (1 / σSq)) P) :
    HasLaw (fun ω ↦ αOS * TauCeti.orderStatistic ⟨r - 1, by omega⟩ (fun j ↦ W j ω))
      (volume.withDensity fun t ↦ ENNReal.ofReal (osThresholdPDFReal Nr r αOS σSq t)) P := by
  have _ : IsProbabilityMeasure P := hW_indep.isProbabilityMeasure
  let k : Fin Nr := ⟨r - 1, by omega⟩
  let TOS : Ω → ℝ := fun ω ↦ αOS * TauCeti.orderStatistic k (fun j ↦ W j ω)
  let μOS : Measure ℝ :=
    volume.withDensity fun t ↦ ENNReal.ofReal (osThresholdPDFReal Nr r αOS σSq t)
  have hnn_ρ : ∀ t, 0 ≤ osThresholdPDFReal Nr r αOS σSq t :=
    osThresholdPDFReal_nonneg Nr r hα hσ
  have hint_ρ : Integrable (osThresholdPDFReal Nr r αOS σSq) :=
    integrable_osThresholdPDFReal hr1 hrNr hα hσ
  have hone_ρ : ∫ t, osThresholdPDFReal Nr r αOS σSq t = 1 :=
    integral_osThresholdPDFReal_eq_one hr1 hrNr hα hσ
  have hprob_μOS : IsProbabilityMeasure μOS := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_ρ (ae_of_all _ hnn_ρ), hone_ρ, ENNReal.ofReal_one]
  let lam : ℝ := (αOS * σSq)⁻¹
  have hlam : 0 < lam := inv_pos.mpr (mul_pos hα hσ)
  have _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hW_scaled_law : ∀ j : Fin Nr, HasLaw (fun ω ↦ αOS * W j ω) (expMeasure lam) P := by
    intro j
    have h := (hasLaw_map (measurable_const_mul αOS).aemeasurable).comp (hW_law j)
    rw [TauCeti.Probability.expMeasure_map_const_mul hα] at h
    have hrate : (1 / σSq) / αOS = lam := by
      dsimp [lam]; field_simp [hα.ne', hσ.ne']
    rwa [hrate] at h
  have hW_scaled_indep : iIndepFun (fun j ω ↦ αOS * W j ω) P :=
    hW_indep.comp (fun _ x ↦ αOS * x) (fun _ ↦ by fun_prop)
  have hTOS_eq : TOS = fun ω ↦ TauCeti.orderStatistic k (fun j ↦ αOS * W j ω) := by
    ext ω
    exact (TauCeti.orderStatistic_comp_of_monotone (αOS * ·)
      (monotone_mul_left_of_nonneg hα.le) k (fun j ↦ W j ω)).symm
  have hTOS_meas : AEMeasurable TOS P := by
    rw [hTOS_eq]
    exact (TauCeti.measurable_orderStatistic k).comp_aemeasurable
      (AEMeasurable.of_eval fun j ↦ (hW_scaled_law j).aemeasurable)
  refine ⟨hTOS_meas, ?_⟩
  refine (Measure.cdf_eq_iff (P.map TOS) μOS).1 ?_
  ext x
  have hcdf_TOS : cdf (P.map TOS) x =
      TauCeti.regularizedIncompleteBeta r ((Nr : ℝ) - r + 1) (cdf (expMeasure lam) x) := by
    have hvec_meas : AEMeasurable (fun ω (j : Fin Nr) ↦ αOS * W j ω) P :=
      AEMeasurable.of_eval fun j ↦ (hW_scaled_law j).aemeasurable
    have hpi : (Measure.pi fun _ : Fin Nr ↦ expMeasure lam).map (TauCeti.orderStatistic k) =
        P.map TOS := by
      rw [← (hW_scaled_indep.hasLaw_pi hW_scaled_law).map_eq,
        AEMeasurable.map_map_of_aemeasurable (TauCeti.measurable_orderStatistic k).aemeasurable
          hvec_meas]
      exact Measure.map_congr (ae_of_all _ fun ω ↦ (congrFun hTOS_eq ω).symm)
    rw [← hpi, TauCeti.Probability.cdf_map_orderStatistic_pi_eq_regularizedIncompleteBeta]
    have hk1 : ((k : ℝ) + 1) = (r : ℝ) := by
      dsimp [k]
      rw [Nat.cast_sub hr1, Nat.cast_one]
      ring
    have hnk : ((Nr : ℝ) - (k : ℝ)) = (Nr : ℝ) - r + 1 := by
      have hk_eq : (k : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub hr1, Nat.cast_one]
      rw [hk_eq]
      ring
    rw [hk1, hnk]
  have hcdf_μOS : cdf μOS x =
      TauCeti.regularizedIncompleteBeta r ((Nr : ℝ) - r + 1) (cdf (expMeasure lam) x) := by
    rw [cdf_eq_real, TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ hnn_ρ) measurableSet_Iic
      (measurable_osThresholdPDFReal Nr r αOS σSq).aemeasurable]
    rcases le_or_gt x 0 with hx | hx
    · have hzero : ∫ t in Set.Iic x, osThresholdPDFReal Nr r αOS σSq t = 0 := by
        rw [integral_Iic_eq_integral_Iio]
        exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
          osThresholdPDFReal_of_neg Nr r αOS σSq (ht.trans_le hx)
      rw [hzero]
      have hcdf_nonpos : cdf (expMeasure lam) x ≤ 0 := by
        rw [cdf_expMeasure_eq hlam x]
        split_ifs with h0
        · have hx0 : x = 0 := le_antisymm hx h0
          simp [hx0]
        · exact le_rfl
      exact (TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos
        (Nat.cast_pos.mpr hr1).ne' _ hcdf_nonpos).symm
    · obtain ⟨hderiv, hzero, _⟩ := osThresholdPDFReal_antideriv hr1 hrNr hα hσ
      have hsplit : ∫ t in Set.Iic x, osThresholdPDFReal Nr r αOS σSq t =
          ∫ t in (0 : ℝ)..x, osThresholdPDFReal Nr r αOS σSq t := by
        have hIic0 : ∫ t in Set.Iic (0 : ℝ), osThresholdPDFReal Nr r αOS σSq t = 0 := by
          rw [integral_Iic_eq_integral_Iio]
          exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
            osThresholdPDFReal_of_neg Nr r αOS σSq ht
        rw [← Set.Iic_union_Ioc_eq_Iic hx.le,
          setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            hint_ρ.integrableOn hint_ρ.integrableOn,
          hIic0, zero_add, ← intervalIntegral.integral_of_le hx.le]
      have hftc : ∫ t in (0 : ℝ)..x, osThresholdPDFReal Nr r αOS σSq t =
          (ProbabilityTheory.beta r (Nr - r + 1))⁻¹ *
            ∫ s in (0 : ℝ)..(1 - Real.exp (-(lam * x))), s ^ (r - 1) * (1 - s) ^ (Nr - r) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hderiv t (Set.uIcc_of_le hx.le ▸ ht).1)
          (hint_ρ.intervalIntegrable (a := 0) (b := x))
        simpa [lam, hzero, mul_assoc] using h
      rw [hsplit, hftc]
      have hcdf_eq : cdf (expMeasure lam) x = 1 - Real.exp (-(lam * x)) := by
        rw [cdf_expMeasure_eq hlam x, ite_eq_left hx.le]
      have hmem : 1 - Real.exp (-(lam * x)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))),
          sub_le_self _ (Real.exp_pos _).le⟩
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      have hNr_pos : (0 : ℝ) < (Nr : ℝ) - r + 1 := by
        have : (r : ℝ) ≤ Nr := Nat.cast_le.mpr hrNr
        linarith
      rw [hcdf_eq, TauCeti.regularizedIncompleteBeta_def_of_mem_Icc hr_pos hNr_pos hmem]
      have hint_eq : ∫ s in (0 : ℝ)..(1 - Real.exp (-(lam * x))),
            s ^ ((r : ℝ) - 1) * (1 - s) ^ ((Nr : ℝ) - r + 1 - 1) =
          ∫ s in (0 : ℝ)..(1 - Real.exp (-(lam * x))), s ^ (r - 1) * (1 - s) ^ (Nr - r) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub hr1, Nat.cast_one]
        have hNr_cast : ((Nr - r : ℕ) : ℝ) = (Nr : ℝ) - r + 1 - 1 := by
          rw [Nat.cast_sub hrNr]; ring
        rw [← hr_cast, ← hNr_cast, Real.rpow_natCast, Real.rpow_natCast]
      rw [hint_eq, inv_mul_eq_div]
  rw [hcdf_TOS, hcdf_μOS]

/-- Existence of a Lebesgue PDF for the OS-CFAR threshold $\hat{T} = \alpha_{\mathrm{OS}} W_{(r)}$
under $N_r$ independent $\mathrm{Exp}(1/\sigma^2)$ reference cells and $1 \le r \le N_r$. -/
theorem hasPDF_osThreshold {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Nr r : ℕ} (hr1 : 1 ≤ r) (hrNr : r ≤ Nr) {αOS σSq : ℝ} (hα : 0 < αOS) (hσ : 0 < σSq)
    {W : Fin Nr → Ω → ℝ} (hW_indep : iIndepFun W P)
    (hW_law : ∀ j, HasLaw (W j) (expMeasure (1 / σSq)) P) :
    HasPDF (fun ω ↦ αOS * TauCeti.orderStatistic ⟨r - 1, by omega⟩ (fun j ↦ W j ω)) P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_osThresholdPDFReal Nr r αOS σSq).ennreal_ofReal.aemeasurable
    (hasLaw_osThreshold hr1 hrNr hα hσ hW_indep hW_law)

/-- Almost-everywhere identification of the Lebesgue PDF of the OS-CFAR threshold
$\hat{T} = \alpha_{\mathrm{OS}} W_{(r)}$ with `ENNReal.ofReal ∘ osThresholdPDFReal Nr r αOS σSq`. -/
theorem pdf_osThreshold_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Nr r : ℕ} (hr1 : 1 ≤ r) (hrNr : r ≤ Nr) {αOS σSq : ℝ} (hα : 0 < αOS) (hσ : 0 < σSq)
    {W : Fin Nr → Ω → ℝ} (hW_indep : iIndepFun W P)
    (hW_law : ∀ j, HasLaw (W j) (expMeasure (1 / σSq)) P) :
    pdf (fun ω ↦ αOS * TauCeti.orderStatistic ⟨r - 1, by omega⟩ (fun j ↦ W j ω)) P =ᵐ[volume]
      fun t ↦ ENNReal.ofReal (osThresholdPDFReal Nr r αOS σSq t) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_osThresholdPDFReal Nr r αOS σSq).ennreal_ofReal.aemeasurable
    (hasLaw_osThreshold hr1 hrNr hα hσ hW_indep hW_law)

/-- Integral formula for the OS-CFAR average false alarm probability using the repaired
threshold PDF `osThresholdPDFReal Nr r αOS σSq`. -/
noncomputable def osFalseAlarmIntegral (N Nr r : ℕ) (αOS σSq : ℝ) : ℝ :=
  1 - ∫ t in Set.Ioi (0 : ℝ),
    (1 - Real.exp (-(t / σSq))) ^ N * osThresholdPDFReal Nr r αOS σSq t

theorem osFalseAlarmIntegral_def (N Nr r : ℕ) (αOS σSq : ℝ) :
    osFalseAlarmIntegral N Nr r αOS σSq =
      1 - ∫ t in Set.Ioi (0 : ℝ),
        (1 - Real.exp (-(t / σSq))) ^ N * osThresholdPDFReal Nr r αOS σSq t := rfl

/-- Probabilistic OS-CFAR false alarm identity: under $N > 0$ independent test cells and
$N_r \ge r \ge 1$ independent reference cells distributed as $\mathrm{Exp}(1/\sigma^2)$, the
OS-CFAR false alarm probability equals `osFalseAlarmIntegral N Nr r αOS σSq`. -/
theorem osFalseAlarmProb_eq_osFalseAlarmIntegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N Nr r : ℕ} (hN : 0 < N) (hr1 : 1 ≤ r) (hrNr : r ≤ Nr)
    {αOS σSq : ℝ} (hα : 0 < αOS) (hσ : 0 < σSq)
    {Z : Fin N → Ω → ℝ} (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ i, HasLaw (Z i) (expMeasure (1 / σSq)) P)
    {W : Fin Nr → Ω → ℝ} (hW_indep : iIndepFun W P)
    (hW_law : ∀ j, HasLaw (W j) (expMeasure (1 / σSq)) P)
    (hZW : IndepFun (fun ω i ↦ Z i ω) (fun ω j ↦ W j ω) P) :
    P.real {ω | αOS * TauCeti.orderStatistic ⟨r - 1, by omega⟩ (fun j ↦ W j ω) ≤
        Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i ↦ Z i ω)} =
      osFalseAlarmIntegral N Nr r αOS σSq := by
  have hmeas_os : Measurable
      (fun w : Fin Nr → ℝ ↦ αOS * TauCeti.orderStatistic ⟨r - 1, by omega⟩ w) :=
    (TauCeti.measurable_orderStatistic ⟨r - 1, by omega⟩).const_mul αOS
  exact prob_threshold_le_max_exp_eq hN hσ hZ_indep hZ_law
    (measurable_osThresholdPDFReal Nr r αOS σSq) (osThresholdPDFReal_nonneg Nr r hα hσ)
    (fun t ht ↦ osThresholdPDFReal_of_neg Nr r αOS σSq ht)
    (integrable_osThresholdPDFReal hr1 hrNr hα hσ)
    (integral_osThresholdPDFReal_eq_one hr1 hrNr hα hσ)
    (hasLaw_osThreshold hr1 hrNr hα hσ hW_indep hW_law)
    (hZW.comp measurable_id hmeas_os)

/-- Reduction of `osFalseAlarmIntegral N Nr r αOS σSq` to unit noise variance $\sigma^2 = 1$
for any $\sigma^2 > 0$. -/
theorem osFalseAlarmIntegral_eq_unit_sigma (N Nr r : ℕ) (αOS : ℝ) {σSq : ℝ} (hσ : 0 < σSq) :
    osFalseAlarmIntegral N Nr r αOS σSq = osFalseAlarmIntegral N Nr r αOS 1 := by
  rw [osFalseAlarmIntegral_def, osFalseAlarmIntegral_def]
  congr 1
  have hzero_mul : (0 : ℝ) = σSq * 0 := (mul_zero _).symm
  conv_lhs =>
    rw [hzero_mul, ← integral_comp_mul_left_Ioi'
      (fun t ↦ (1 - Real.exp (-(t / σSq))) ^ N * osThresholdPDFReal Nr r αOS σSq t) 0 hσ]
  rw [smul_eq_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  have hnonneg : 0 ≤ σSq * x := mul_nonneg hσ.le hx.le
  rw [osThresholdPDFReal_of_nonneg Nr r αOS σSq hnonneg,
    osThresholdPDFReal_of_nonneg Nr r αOS 1 hx.le]
  have h1 : σSq * x / σSq = x := mul_div_cancel_left₀ x hσ.ne'
  have h2 : σSq * x / (αOS * σSq) = x / (αOS * 1) := by
    rw [mul_one, mul_comm αOS σSq, mul_div_mul_left x αOS hσ.ne']
  have h3 : σSq * ((r : ℝ) / (αOS * σSq)) = (r : ℝ) / (αOS * 1) := by
    rw [mul_one, mul_div_assoc', mul_comm σSq (r : ℝ), mul_div_mul_right (r : ℝ) αOS hσ.ne']
  rw [h1, h2, div_one x]
  calc σSq * ((1 - Real.exp (-x)) ^ N *
        ((r : ℝ) / (αOS * σSq) * (Nr.choose r : ℝ) *
          Real.exp (-(x / (αOS * 1))) ^ (Nr - r + 1) *
          (1 - Real.exp (-(x / (αOS * 1)))) ^ (r - 1)))
      = (1 - Real.exp (-x)) ^ N *
          ((σSq * ((r : ℝ) / (αOS * σSq))) * (Nr.choose r : ℝ) *
            Real.exp (-(x / (αOS * 1))) ^ (Nr - r + 1) *
            (1 - Real.exp (-(x / (αOS * 1)))) ^ (r - 1)) := by ring
    _ = (1 - Real.exp (-x)) ^ N *
          ((r : ℝ) / (αOS * 1) * (Nr.choose r : ℝ) *
            Real.exp (-(x / (αOS * 1))) ^ (Nr - r + 1) *
            (1 - Real.exp (-(x / (αOS * 1)))) ^ (r - 1)) := by rw [h3]

/-- Exact $\sigma^2$-invariance of the OS-CFAR false alarm integral: for any two positive noise
variances $\sigma_1^2 > 0$ and $\sigma_2^2 > 0$,
`osFalseAlarmIntegral N Nr r αOS σSq₁ = osFalseAlarmIntegral N Nr r αOS σSq₂`. -/
theorem osFalseAlarmIntegral_sigma_invariant (N Nr r : ℕ) {αOS σSq₁ σSq₂ : ℝ}
    (hσ₁ : 0 < σSq₁) (hσ₂ : 0 < σSq₂) :
    osFalseAlarmIntegral N Nr r αOS σSq₁ = osFalseAlarmIntegral N Nr r αOS σSq₂ :=
  (osFalseAlarmIntegral_eq_unit_sigma N Nr r αOS hσ₁).trans
    (osFalseAlarmIntegral_eq_unit_sigma N Nr r αOS hσ₂).symm

/-- Counterexample showing that replacing the reference-window size $N_r$ by the test-cell count $N$
in the OS-CFAR threshold density (`osThresholdPDFReal N r αOS 1` when $N < r \le N_r$) violates
unit-integral normalization: for $N = 1$, $N_r = 2$, $r = 2$, and $\alpha_{\mathrm{OS}} = 1$, the
$N$-indexed formula integrates to $0 \ne 1$. -/
theorem osThresholdPDFReal_source_counterexample_integral :
    ∫ t : ℝ, osThresholdPDFReal 1 2 1 1 t ≠ 1 := by
  have hzero : ∀ t, osThresholdPDFReal 1 2 1 1 t = 0 := fun t ↦ by
    simp [osThresholdPDFReal]
  simp [hzero]

/-- Counterexample on genuine i.i.d. exponential reference cells showing that omitting the noise
variance $\sigma^2$ (`osThresholdPDFReal N r αOS 1` instead of `osThresholdPDFReal N r αOS σSq`)
disagrees almost everywhere on $(0, 1)$ with the true Lebesgue PDF of
$\alpha_{\mathrm{OS}} W_{(r)}$ even when $N = N_r = 1$, $r = 1$, $\alpha_{\mathrm{OS}} = 1$, and
$\sigma^2 = 4$. -/
theorem osThresholdPDFReal_source_counterexample_sigma :
    let μ : Measure ℝ := expMeasure (1 / 4)
    let P : Measure (Fin 1 → ℝ) := Measure.pi fun _ ↦ μ
    ¬ (pdf (fun ω : Fin 1 → ℝ ↦
        (1 : ℝ) * TauCeti.orderStatistic ⟨1 - 1, by omega⟩ (fun j ↦ ω j)) P =ᵐ[volume]
      fun t ↦ ENNReal.ofReal (osThresholdPDFReal 1 1 1 1 t)) := by
  intro μ P hfalse
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure (by norm_num)
  have hW_indep : iIndepFun (fun (j : Fin 1) (ω : Fin 1 → ℝ) ↦ ω j) P :=
    iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hW_law : ∀ j : Fin 1, HasLaw (fun ω : Fin 1 → ℝ ↦ ω j) μ P := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable,
      (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ μ) j).map_eq⟩
  have htrue := pdf_osThreshold_ae_eq (hr1 := le_rfl) (hrNr := le_rfl)
    (hα := one_pos) (hσ := (by norm_num : (0 : ℝ) < 4)) hW_indep hW_law
  have hae : (fun t ↦ ENNReal.ofReal (osThresholdPDFReal 1 1 1 4 t)) =ᵐ[volume]
      fun t ↦ ENNReal.ofReal (osThresholdPDFReal 1 1 1 1 t) :=
    htrue.symm.trans hfalse
  have _ : NeZero (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hae_res : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      t ∈ Set.Ioo (0 : ℝ) 1 ∧
        ENNReal.ofReal (osThresholdPDFReal 1 1 1 4 t) =
          ENNReal.ofReal (osThresholdPDFReal 1 1 1 1 t) :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (by
      filter_upwards [hae] with t ht hmem
      exact ⟨hmem, ht⟩)
  obtain ⟨t, ht_mem, ht_eq⟩ := hae_res.exists
  have ht0 : 0 ≤ t := ht_mem.1.le
  have hL : osThresholdPDFReal 1 1 1 4 t = (1 / 4) * Real.exp (-(t / 4)) := by
    rw [osThresholdPDFReal_of_nonneg 1 1 1 4 ht0]
    norm_num
  have hR : osThresholdPDFReal 1 1 1 1 t = Real.exp (-t) := by
    rw [osThresholdPDFReal_of_nonneg 1 1 1 1 ht0]
    norm_num
  have hL_pos : 0 < osThresholdPDFReal 1 1 1 4 t := by
    rw [hL]; positivity
  have hreal : osThresholdPDFReal 1 1 1 4 t = osThresholdPDFReal 1 1 1 1 t :=
    (ENNReal.ofReal_eq_ofReal_iff hL_pos.le (osThresholdPDFReal_nonneg 1 1 one_pos one_pos t)).mp
      ht_eq
  rw [hL, hR] at hreal
  have hexp_eq : Real.exp (3 * t / 4) = 4 := by
    have h1 : Real.exp (3 * t / 4) * Real.exp (-t) = Real.exp (-(t / 4)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    nlinarith [Real.exp_pos (-t)]
  have hexp_lt : Real.exp (3 * t / 4) < 3 := by
    have hlt1 : 3 * t / 4 < 1 := by linarith [ht_mem.2]
    exact (Real.exp_lt_exp.mpr hlt1).trans (Real.exp_one_lt_d9.trans (by norm_num))
  linarith

end Remark3OSCFAR

end Papers.arxiv_2210_10302
