module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Jurečková, Jan Kalina, Jan Večeř,
   "Estimation of Expected Shortfall under Various Experimental Conditions", arXiv:2212.12419
   (v1), https://arxiv.org/abs/2212.12419. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_12419.HeavyTail
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Huber-Type Heavy-Tail Contamination and Chi-Squared Instantiations (Section 5.2)

This module formalizes Section 5.2 and the `χ²₁` numerical illustrations
(Tables 2 and 3, `main.tex` lines 434–533) of Jurečková, Kalina, and Večeř (`arXiv:2212.12419v1`):

1. **Section 5.2 — Huber-type contamination with heavy tails (Theorem 5.2)**:
   * `continuous_huberParetoCdf`, `huberParetoCdf_mem_cdfContaminationNeighborhood`,
     `isCdf_huberParetoCdf`, and `shortfallDistortion_one_sub_huberParetoCdf`: continuity,
     contamination neighborhood membership, CDF validity, and distorted survival representation
     `\label{Choquet10}` for `huberParetoCdf`.
   * **Theorem 5.2** (`\label{th:huber}`, equation (5.11) `\label{Choquet11}`):
     `setIntegral_shortfallDistortion_huberParetoCdf_Ioi`,
     `choquetDistortedLoss_huberParetoCdf`, `integrable_id_huberParetoCdf`, and
     `expectedShortfall_huberParetoCdf` establishing
     `CVaR_{γ, α} = (1 - ε) ES_α(μ₀) + ε (γ / (γ - 1)) VaR_α(μ₀)`, plus
     `choquetDistortedLoss_huberParetoCdf_zero` and
     `strictAntiOn_choquetDistortedLoss_huberParetoCdf_gamma`.
   * Exact comparative-static dichotomy in `ε ∈ [0, 1]`:
     `strictMonoOn_choquetDistortedLoss_huberParetoCdf_eps_iff`,
     `strictAntiOn_choquetDistortedLoss_huberParetoCdf_eps_iff`, and the constant equality case
     `choquetDistortedLoss_huberParetoCdf_eq_of_expectedShortfall_eq`.

2. **Tables 2 & 3 — `χ²₁` (`chiSquaredMeasure 1`) instantiations**:
   * `integrable_id_chiSquaredMeasure_one`, `continuous_cdf_chiSquaredMeasure_one`,
     `cdf_chiSquaredMeasure_one_zero`, and `quantile_chiSquaredMeasure_one_pos`.
   * Instantiations of Theorems 5.1 and 5.2 on `chiSquaredMeasure 1`.
   * Closed-form identity `expectedShortfall_chiSquaredMeasure_one` and exact proof of the Table 3
     dichotomy at `α = 24 / 25` (`0.96`): strictly increasing in `ε` at `γ = 2` and strictly
     decreasing in `ε` at `γ = 5` (refuting the blanket claim at `main.tex` line 508).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_12419

/-! ### Section 5.2: Huber-type contamination with heavy tails (Theorem 5.2) -/

section Section5_2

/-- Global continuity of `huberParetoCdf F₀ γ α ε` on `ℝ`. -/
theorem continuous_huberParetoCdf {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀) (hcont : Continuous F₀)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < genInvCdf F₀ α) (ε : ℝ) :
    Continuous (huberParetoCdf F₀ γ α ε) := by
  have heq : huberParetoCdf F₀ γ α ε =
      fun x ↦ (1 - ε) * F₀ x + ε * splicedParetoCdf F₀ γ α x :=
    funext (huberParetoCdf_def F₀ γ α ε)
  rw [heq]
  exact (continuous_const.mul hcont).add
    (continuous_const.mul (continuous_splicedParetoCdf hF₀ hcont hγ hα hq))

/-- `huberParetoCdf F₀ γ α ε` belongs to the CDF-level Huber contamination neighborhood
`cdfContaminationNeighborhood ε F₀` (equations (5.2) `\label{C2}` and (5.9) `\label{contam2}`). -/
theorem huberParetoCdf_mem_cdfContaminationNeighborhood {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀)
    (hcont : Continuous F₀) {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hq : 0 < genInvCdf F₀ α) (ε : ℝ) :
    huberParetoCdf F₀ γ α ε ∈ cdfContaminationNeighborhood ε F₀ :=
  mem_cdfContaminationNeighborhood_iff.mpr
    ⟨splicedParetoCdf F₀ γ α, isCdf_splicedParetoCdf hF₀ hcont hγ hα hq,
      funext (huberParetoCdf_def F₀ γ α ε)⟩

/-- For `ε ∈ [0, 1]`, `huberParetoCdf F₀ γ α ε` is a cumulative distribution function (`IsCdf`). -/
theorem isCdf_huberParetoCdf {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀) (hcont : Continuous F₀)
    {γ α ε : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < genInvCdf F₀ α)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    IsCdf (huberParetoCdf F₀ γ α ε) :=
  isCdf_of_mem_cdfContaminationNeighborhood hε hF₀
    (huberParetoCdf_mem_cdfContaminationNeighborhood hF₀ hcont hγ hα hq ε)

/-- **Equation (5.10)**: piecewise formula for the distorted survival
function `Φ_α(1 - \widetilde{F}_{γ, α}(x))` under `shortfallDistortion α`. -/
theorem shortfallDistortion_one_sub_huberParetoCdf {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀)
    (hcont : Continuous F₀) {γ α ε : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hq : 0 < genInvCdf F₀ α) (hε : ε ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    shortfallDistortion α (1 - huberParetoCdf F₀ γ α ε x) =
      if x ≤ genInvCdf F₀ α then 1
      else (1 - ε) * (1 - α)⁻¹ * (1 - F₀ x) + ε * (genInvCdf F₀ α / x) ^ γ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
  by_cases hx : x ≤ genInvCdf F₀ α
  · rw [ite_eq_left hx, huberParetoCdf_of_le F₀ γ α ε hx]
    have hle : F₀ x ≤ α :=
      (hF₀.monotone hx).trans_eq (hF₀.apply_genInvCdf hcont hα.1 hα.2)
    exact shortfallDistortion_of_le hα.2 (sub_le_sub_left hle 1)
  · have hgt : genInvCdf F₀ α < x := not_le.mp hx
    have hx0 : 0 < x := hq.trans hgt
    rw [ite_eq_right hx]
    have hsurv : 1 - huberParetoCdf F₀ γ α ε x =
        (1 - ε) * (1 - F₀ x) + ε * ((1 - α) * (genInvCdf F₀ α / x) ^ γ) := by
      rw [huberParetoCdf_of_gt F₀ γ α ε hgt,
        paretoTailCdf_of_gt F₀ γ α ((paretoThreshold_lt_genInvCdf hγ hα hq).trans hgt)]
      ring
    have hF₀_ge : α ≤ F₀ x := (hF₀.genInvCdf_le_iff hα.1 hα.2).mp hgt.le
    have hF₀_le : F₀ x ≤ 1 := hF₀.le_one x
    have hpow_nonneg : 0 ≤ (genInvCdf F₀ α / x) ^ γ :=
      Real.rpow_nonneg (div_nonneg hq.le hx0.le) γ
    have hpow_le : (genInvCdf F₀ α / x) ^ γ ≤ 1 :=
      Real.rpow_le_one (div_nonneg hq.le hx0.le) ((div_le_one hx0).mpr hgt.le) hγ.le
    have ht0 : 0 ≤ 1 - huberParetoCdf F₀ γ α ε x := by
      rw [hsurv]
      exact add_nonneg (mul_nonneg h1ε (sub_nonneg.mpr hF₀_le))
        (mul_nonneg hε.1 (mul_nonneg h1α.le hpow_nonneg))
    have ht1 : 1 - huberParetoCdf F₀ γ α ε x ≤ 1 - α := by
      rw [hsurv]
      calc
        (1 - ε) * (1 - F₀ x) + ε * ((1 - α) * (genInvCdf F₀ α / x) ^ γ) ≤
            (1 - ε) * (1 - α) + ε * ((1 - α) * 1) :=
          add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left hF₀_ge 1) h1ε)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le h1α.le) hε.1)
        _ = 1 - α := by ring
    rw [shortfallDistortion_of_mem_Icc hα.2 ht0 ht1, hsurv]
    field_simp [h1α.ne']

private lemma shortfallDistortion_one_sub_huberParetoCdf_eq_add {F₀ : ℝ → ℝ} (hF₀ : IsCdf F₀)
    (hcont : Continuous F₀) {γ α ε : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hq : 0 < genInvCdf F₀ α) (hε : ε ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    shortfallDistortion α (1 - huberParetoCdf F₀ γ α ε x) =
      (1 - ε) * shortfallDistortion α (1 - F₀ x) +
        ε * (if x ≤ genInvCdf F₀ α then 1 else (genInvCdf F₀ α / x) ^ γ) := by
  rw [shortfallDistortion_one_sub_huberParetoCdf hF₀ hcont hγ hα hq hε x]
  by_cases hx : x ≤ genInvCdf F₀ α
  · have hle : F₀ x ≤ α :=
      (hF₀.monotone hx).trans_eq (hF₀.apply_genInvCdf hcont hα.1 hα.2)
    rw [ite_eq_left hx, ite_eq_left hx, shortfallDistortion_of_le hα.2 (sub_le_sub_left hle 1)]
    ring
  · have hgt : genInvCdf F₀ α < x := not_le.mp hx
    have hge : α ≤ F₀ x := (hF₀.genInvCdf_le_iff hα.1 hα.2).mp hgt.le
    rw [ite_eq_right hx, ite_eq_right hx,
      shortfallDistortion_of_mem_Icc hα.2 (sub_nonneg.mpr (hF₀.le_one x))
        (sub_le_sub_left hge 1)]
    ring

private lemma integrableOn_paretoSurvival_Ioi {q γ : ℝ} (hq : 0 < q) (hγ : 1 < γ) :
    IntegrableOn (fun x : ℝ ↦ if x ≤ q then (1 : ℝ) else (q / x) ^ γ) (Set.Ioi 0) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 q ∪ Set.Ioi q := (Ioc_union_Ioi_eq_Ioi hq.le).symm
  rw [hunion, integrableOn_union]
  refine ⟨?_, ?_⟩
  · exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun
      (fun _ hx ↦ (ite_eq_left hx.2).symm) measurableSet_Ioc
  · have hrpow : IntegrableOn (fun x : ℝ ↦ q ^ γ * x ^ (-γ)) (Set.Ioi q) :=
      ((integrableOn_Ioi_rpow_iff hq).mpr (by linarith)).const_mul (q ^ γ)
    refine hrpow.congr_fun (fun x (hx : q < x) ↦ ?_) measurableSet_Ioi
    dsimp only
    have hx0 : 0 < x := hq.trans hx
    rw [ite_eq_right hx.not_ge, Real.div_rpow hq.le hx0.le, div_eq_mul_inv, Real.rpow_neg hx0.le]

private lemma setIntegral_paretoSurvival_Ioi {q γ : ℝ} (hq : 0 < q) (hγ : 1 < γ) :
    ∫ x in Set.Ioi (0 : ℝ), (if x ≤ q then (1 : ℝ) else (q / x) ^ γ) =
      (γ / (γ - 1)) * q := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 q ∪ Set.Ioi q := (Ioc_union_Ioi_eq_Ioi hq.le).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) q) (Set.Ioi q) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2.not_gt hx₂
  have hint := integrableOn_paretoSurvival_Ioi hq hγ
  rw [hunion] at hint ⊢
  rw [integrableOn_union] at hint
  rw [setIntegral_union hdisj measurableSet_Ioi hint.1 hint.2]
  have h1 : ∫ x in Set.Ioc (0 : ℝ) q, (if x ≤ q then (1 : ℝ) else (q / x) ^ γ) = q := by
    have hcongr : ∫ x in Set.Ioc (0 : ℝ) q, (if x ≤ q then (1 : ℝ) else (q / x) ^ γ) =
        ∫ _ in Set.Ioc (0 : ℝ) q, (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc fun _ hx ↦ ite_eq_left hx.2
    rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hq.le, smul_eq_mul, mul_one]
  have h2 : ∫ x in Set.Ioi q, (if x ≤ q then (1 : ℝ) else (q / x) ^ γ) =
      (γ - 1)⁻¹ * q := by
    have hcongr : ∫ x in Set.Ioi q, (if x ≤ q then (1 : ℝ) else (q / x) ^ γ) =
        ∫ x in Set.Ioi q, q ^ γ * x ^ (-γ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : q < x) ↦ ?_
      have hx0 : 0 < x := hq.trans hx
      rw [ite_eq_right hx.not_ge, Real.div_rpow hq.le hx0.le, div_eq_mul_inv, Real.rpow_neg hx0.le]
    rw [hcongr, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hq]
    have hpow : q ^ γ * q ^ (-γ + 1) = q := by
      rw [← Real.rpow_add hq, add_neg_cancel_left, Real.rpow_one]
    calc
      q ^ γ * (-q ^ (-γ + 1) / (-γ + 1)) = -(q ^ γ * q ^ (-γ + 1)) / (-γ + 1) := by ring
      _ = -q / (-γ + 1) := by rw [hpow]
      _ = (γ - 1)⁻¹ * q := by
        have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
        have hγ1' : -γ + 1 ≠ 0 := by linarith
        field_simp [hγ1, hγ1']
        ring
  rw [h1, h2]
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  field_simp [hγ1]
  ring

/-- **Theorem 5.2 (`\label{th:huber}`, equation (5.11) `\label{Choquet11}`, positive-axis Choquet
integral)**: for any Borel probability measure `μ₀` on `ℝ` with `Integrable id μ₀`, continuous CDF
`cdf μ₀`, `α ∈ (0, 1)`, `0 < μ₀.quantile α`, `1 < γ`, and `ε ∈ [0, 1]`,
`∫ x in Ioi 0, Φ_α(1 - \widetilde{F}_{γ, α}(x)) = (1 - ε) ES_α(μ₀) + ε (γ / (γ - 1)) VaR_α(μ₀)`. -/
theorem setIntegral_shortfallDistortion_huberParetoCdf_Ioi {μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₀] (hμ₀ : Integrable id μ₀) (hcont : Continuous (cdf μ₀))
    {γ α ε : ℝ} (hγ : 1 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < μ₀.quantile α)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in Set.Ioi (0 : ℝ),
        shortfallDistortion α (1 - huberParetoCdf (cdf μ₀) γ α ε x) =
      (1 - ε) * expectedShortfall μ₀ α + ε * (γ / (γ - 1)) * μ₀.quantile α := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hq' : 0 < genInvCdf (cdf μ₀) α := by rwa [genInvCdf_cdf]
  have hcongr :
      (fun x ↦ shortfallDistortion α (1 - huberParetoCdf (cdf μ₀) γ α ε x)) =
        fun x ↦ (1 - ε) * shortfallDistortion α (1 - cdf μ₀ x) +
          ε * (if x ≤ μ₀.quantile α then 1 else (μ₀.quantile α / x) ^ γ) := by
    ext x
    rw [shortfallDistortion_one_sub_huberParetoCdf_eq_add (isCdf_cdf μ₀) hcont hγ0 hα hq' hε x,
      genInvCdf_cdf]
  have hint₁ : IntegrableOn (fun x ↦ shortfallDistortion α (1 - cdf μ₀ x)) (Set.Ioi 0) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 (μ₀.quantile α) ∪ Set.Ioi (μ₀.quantile α) :=
      (Ioc_union_Ioi_eq_Ioi hq.le).symm
    rw [hunion, integrableOn_union]
    refine ⟨?_, ?_⟩
    · rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).congr_fun
        (fun x hx ↦ (shortfallDistortion_one_sub_cdf_of_lt_quantile μ₀ hα hx.2).symm)
        measurableSet_Ioo
    · have hsurv :
          IntegrableOn (fun x ↦ (1 - α)⁻¹ * survivalFun μ₀ x) (Set.Ioi (μ₀.quantile α)) :=
        (integrableOn_survivalFun_Ioi_of_max (hμ₀.sup (integrable_zero _ _ _))
          (μ₀.quantile α)).const_mul (1 - α)⁻¹
      exact hsurv.congr_fun (fun x hx ↦
        (shortfallDistortion_one_sub_cdf_of_quantile_le μ₀ hα (mem_Ioi.mp hx).le).symm)
        measurableSet_Ioi
  have hint₂ := integrableOn_paretoSurvival_Ioi hq hγ
  rw [hcongr, integral_add (hint₁.const_mul (1 - ε)) (hint₂.const_mul ε),
    integral_const_mul, integral_const_mul,
    setIntegral_shortfallDistortion_Ioi_eq_expectedShortfall hμ₀ hα hq.le,
    setIntegral_paretoSurvival_Ioi hq hγ, mul_assoc]

/-- **Theorem 5.2 (`\label{th:huber}`, equation (5.11) `\label{Choquet11}`)**: for any Borel
probability measure `μ₀` on `ℝ` with `Integrable id μ₀`, continuous CDF `cdf μ₀`, `α ∈ (0, 1)`,
`0 < μ₀.quantile α`, `1 < γ`, and `ε ∈ [0, 1]`, the Choquet Expected Shortfall of the
Huber-contaminated heavy-tailed model `huberParetoCdf (cdf μ₀) γ α ε` equals
`(1 - ε) * expectedShortfall μ₀ α + ε * (γ / (γ - 1)) * μ₀.quantile α`. -/
theorem choquetDistortedLoss_huberParetoCdf {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : Integrable id μ₀) (hcont : Continuous (cdf μ₀)) {γ α ε : ℝ} (hγ : 1 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < μ₀.quantile α) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    choquetDistortedLoss (shortfallDistortion α) (huberParetoCdf (cdf μ₀) γ α ε) =
      (1 - ε) * expectedShortfall μ₀ α + ε * (γ / (γ - 1)) * μ₀.quantile α := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hq' : 0 < genInvCdf (cdf μ₀) α := by rwa [genInvCdf_cdf]
  rw [choquetDistortedLoss_def,
    setIntegral_shortfallDistortion_huberParetoCdf_Ioi hμ₀ hcont hγ hα hq hε]
  have hIic :
      ∫ x in Set.Iic (0 : ℝ),
        (shortfallDistortion α (1 - huberParetoCdf (cdf μ₀) γ α ε x) - 1) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x (hx : x ≤ 0) ↦ ?_
    rw [shortfallDistortion_one_sub_huberParetoCdf (isCdf_cdf μ₀) hcont hγ0 hα hq' hε x,
      ite_eq_left (hx.trans hq'.le), sub_self]
  rw [hIic, add_zero]

/-- At `ε = 0`, the Huber-contaminated heavy-tail Expected Shortfall of Theorem 5.2 reduces to the
uncontaminated Expected Shortfall `expectedShortfall μ₀ α`. -/
theorem choquetDistortedLoss_huberParetoCdf_zero {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : Integrable id μ₀) (hcont : Continuous (cdf μ₀)) {γ α : ℝ} (hγ : 1 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < μ₀.quantile α) :
    choquetDistortedLoss (shortfallDistortion α) (huberParetoCdf (cdf μ₀) γ α 0) =
      expectedShortfall μ₀ α := by
  rw [choquetDistortedLoss_huberParetoCdf hμ₀ hcont hγ hα hq ⟨le_rfl, zero_le_one⟩]
  ring

/-- Comparative static of Theorem 5.2 (`\label{th:huber}`, `main.tex` line 488): for `ε ∈ (0, 1]`
and `0 < μ₀.quantile α`, the contaminated Expected Shortfall is strictly decreasing in the Pareto
tail index `γ` on `(1, ∞)`. -/
theorem strictAntiOn_choquetDistortedLoss_huberParetoCdf_gamma {μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₀] (hμ₀ : Integrable id μ₀) (hcont : Continuous (cdf μ₀))
    {α ε : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < μ₀.quantile α)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    StrictAntiOn
      (fun γ ↦ choquetDistortedLoss (shortfallDistortion α) (huberParetoCdf (cdf μ₀) γ α ε))
      (Set.Ioi 1) := by
  intro γ₁ (hγ₁ : 1 < γ₁) γ₂ (hγ₂ : 1 < γ₂) hlt
  have hε_Icc : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε.1.le, hε.2⟩
  dsimp only
  rw [choquetDistortedLoss_huberParetoCdf hμ₀ hcont hγ₁ hα hq hε_Icc,
    choquetDistortedLoss_huberParetoCdf hμ₀ hcont hγ₂ hα hq hε_Icc]
  have hratio : γ₂ / (γ₂ - 1) < γ₁ / (γ₁ - 1) := by
    have h1 : 0 < γ₁ - 1 := sub_pos.mpr hγ₁
    have h2 : 0 < γ₂ - 1 := sub_pos.mpr hγ₂
    rw [div_lt_div_iff₀ h2 h1]
    nlinarith
  have hmul : ε * (γ₂ / (γ₂ - 1)) * μ₀.quantile α < ε * (γ₁ / (γ₁ - 1)) * μ₀.quantile α :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hratio hε.1) hq
  linarith

/-- Integrability of the identity under the Lebesgue–Stieltjes measure of
`huberParetoCdf (cdf μ₀) γ α ε` when `Integrable id μ₀` and `1 < γ`. -/
theorem integrable_id_huberParetoCdf {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : Integrable id μ₀) (hcont : Continuous (cdf μ₀)) {γ α ε : ℝ} (hγ : 1 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < μ₀.quantile α) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    Integrable id
      (isCdf_huberParetoCdf (isCdf_cdf μ₀) hcont (zero_lt_one.trans hγ) hα
        (by rwa [genInvCdf_cdf]) hε).toStieltjesFunction.measure := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hq' : 0 < genInvCdf (cdf μ₀) α := by rwa [genInvCdf_cdf]
  have hF := isCdf_huberParetoCdf (isCdf_cdf μ₀) hcont hγ0 hα hq' hε
  have hS := isCdf_splicedParetoCdf (isCdf_cdf μ₀) hcont hγ0 hα hq'
  let μ : Measure ℝ := hF.toStieltjesFunction.measure
  let μS : Measure ℝ := hS.toStieltjesFunction.measure
  let _ : IsProbabilityMeasure μ := hF.isProbabilityMeasure_measure
  let _ : IsProbabilityMeasure μS := hS.isProbabilityMeasure_measure
  let ν : Measure ℝ := ENNReal.ofReal (1 - ε) • μ₀ + ENNReal.ofReal ε • μS
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h1ε hε.1, sub_add_cancel, ENNReal.ofReal_one]
  let _ : IsProbabilityMeasure ν := hν_prob
  have hcdf_eq : cdf ν = cdf μ := by
    ext x
    rw [cdf_eq_real, hF.cdf_measure, huberParetoCdf_def, ← hS.cdf_measure]
    simp only [ν, Measure.real, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ₀ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μS _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1ε,
      ENNReal.toReal_ofReal hε.1, ← measureReal_def, ← measureReal_def,
      ← cdf_eq_real, ← cdf_eq_real]
  have hμ_eq : μ = ν := Measure.eq_of_cdf μ ν hcdf_eq.symm
  have hμS_int : Integrable id μS :=
    integrable_id_splicedParetoCdf_cdf hμ₀ hcont hγ hα hq
  change Integrable id μ
  rw [hμ_eq]
  exact (hμ₀.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hμS_int.smul_measure ENNReal.ofReal_ne_top)

/-- Bridge from Theorem 5.2 (`choquetDistortedLoss_huberParetoCdf`) to
`ProbabilityTheory.expectedShortfall` for the Lebesgue–Stieltjes measure induced by
`huberParetoCdf (cdf μ₀) γ α ε`. -/
theorem expectedShortfall_huberParetoCdf {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hμ₀ : Integrable id μ₀) (hcont : Continuous (cdf μ₀)) {γ α ε : ℝ} (hγ : 1 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < μ₀.quantile α) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    expectedShortfall
        (isCdf_huberParetoCdf (isCdf_cdf μ₀) hcont (zero_lt_one.trans hγ) hα
          (by rwa [genInvCdf_cdf]) hε).toStieltjesFunction.measure α =
      (1 - ε) * expectedShortfall μ₀ α + ε * (γ / (γ - 1)) * μ₀.quantile α := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hq' : 0 < genInvCdf (cdf μ₀) α := by rwa [genInvCdf_cdf]
  have hF := isCdf_huberParetoCdf (isCdf_cdf μ₀) hcont hγ0 hα hq' hε
  let _ : IsProbabilityMeasure hF.toStieltjesFunction.measure := hF.isProbabilityMeasure_measure
  have hbridge := choquetDistortedLoss_shortfallDistortion_eq_expectedShortfall
    (integrable_id_huberParetoCdf hμ₀ hcont hγ hα hq hε) hα
  rw [hF.cdf_measure, choquetDistortedLoss_huberParetoCdf hμ₀ hcont hγ hα hq hε] at hbridge
  exact hbridge.symm

/-- Direct equivalence between `choquetDistortedLoss (shortfallDistortion α)` and
`expectedShortfall` for `huberParetoCdf (cdf μ₀) γ α ε`. -/
theorem choquetDistortedLoss_huberParetoCdf_eq_expectedShortfall {μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₀] (hμ₀ : Integrable id μ₀) (hcont : Continuous (cdf μ₀))
    {γ α ε : ℝ} (hγ : 1 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < μ₀.quantile α)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    choquetDistortedLoss (shortfallDistortion α) (huberParetoCdf (cdf μ₀) γ α ε) =
      expectedShortfall
        (isCdf_huberParetoCdf (isCdf_cdf μ₀) hcont (zero_lt_one.trans hγ) hα
          (by rwa [genInvCdf_cdf]) hε).toStieltjesFunction.measure α :=
  (choquetDistortedLoss_huberParetoCdf hμ₀ hcont hγ hα hq hε).trans
    (expectedShortfall_huberParetoCdf hμ₀ hcont hγ hα hq hε).symm

/-- Exact `ε`-comparative-static monotonicity dichotomy (`main.tex` line 508 and Table 3):
the Huber-contaminated Expected Shortfall is strictly increasing in `ε ∈ [0, 1]` iff the Pareto
tail Expected Shortfall `(γ / (γ - 1)) * μ₀.quantile α` strictly exceeds
`expectedShortfall μ₀ α`. -/
theorem strictMonoOn_choquetDistortedLoss_huberParetoCdf_eps_iff {μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₀] (hμ₀ : Integrable id μ₀) (hcont : Continuous (cdf μ₀))
    {γ α : ℝ} (hγ : 1 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < μ₀.quantile α) :
    StrictMonoOn
        (fun ε ↦ choquetDistortedLoss (shortfallDistortion α)
          (huberParetoCdf (cdf μ₀) γ α ε))
        (Set.Icc (0 : ℝ) 1) ↔
      expectedShortfall μ₀ α < (γ / (γ - 1)) * μ₀.quantile α := by
  constructor
  · intro hmono
    have hlt := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
    dsimp only at hlt
    rw [choquetDistortedLoss_huberParetoCdf hμ₀ hcont hγ hα hq ⟨le_rfl, zero_le_one⟩,
      choquetDistortedLoss_huberParetoCdf hμ₀ hcont hγ hα hq ⟨zero_le_one, le_rfl⟩] at hlt
    linarith
  · intro hlt ε₁ hε₁ ε₂ hε₂ h12
    dsimp only
    rw [choquetDistortedLoss_huberParetoCdf hμ₀ hcont hγ hα hq hε₁,
      choquetDistortedLoss_huberParetoCdf hμ₀ hcont hγ hα hq hε₂]
    nlinarith

/-- Exact `ε`-comparative-static anti-monotonicity dichotomy (`main.tex` line 508 and Table 3):
the Huber-contaminated Expected Shortfall is strictly decreasing in `ε ∈ [0, 1]` iff
`(γ / (γ - 1)) * μ₀.quantile α < expectedShortfall μ₀ α`. -/
theorem strictAntiOn_choquetDistortedLoss_huberParetoCdf_eps_iff {μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₀] (hμ₀ : Integrable id μ₀) (hcont : Continuous (cdf μ₀))
    {γ α : ℝ} (hγ : 1 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < μ₀.quantile α) :
    StrictAntiOn
        (fun ε ↦ choquetDistortedLoss (shortfallDistortion α)
          (huberParetoCdf (cdf μ₀) γ α ε))
        (Set.Icc (0 : ℝ) 1) ↔
      (γ / (γ - 1)) * μ₀.quantile α < expectedShortfall μ₀ α := by
  constructor
  · intro hanti
    have hlt := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
    dsimp only at hlt
    rw [choquetDistortedLoss_huberParetoCdf hμ₀ hcont hγ hα hq ⟨le_rfl, zero_le_one⟩,
      choquetDistortedLoss_huberParetoCdf hμ₀ hcont hγ hα hq ⟨zero_le_one, le_rfl⟩] at hlt
    linarith
  · intro hlt ε₁ hε₁ ε₂ hε₂ h12
    dsimp only
    rw [choquetDistortedLoss_huberParetoCdf hμ₀ hcont hγ hα hq hε₁,
      choquetDistortedLoss_huberParetoCdf hμ₀ hcont hγ hα hq hε₂]
    nlinarith

/-- Constant boundary case of the `ε` dichotomy: when
`expectedShortfall μ₀ α = (γ / (γ - 1)) * μ₀.quantile α`, the contaminated Expected Shortfall is
independent of `ε ∈ [0, 1]`. -/
theorem choquetDistortedLoss_huberParetoCdf_eq_of_expectedShortfall_eq {μ₀ : Measure ℝ}
    [IsProbabilityMeasure μ₀] (hμ₀ : Integrable id μ₀) (hcont : Continuous (cdf μ₀))
    {γ α : ℝ} (hγ : 1 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < μ₀.quantile α)
    (heq : expectedShortfall μ₀ α = (γ / (γ - 1)) * μ₀.quantile α)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    choquetDistortedLoss (shortfallDistortion α) (huberParetoCdf (cdf μ₀) γ α ε) =
      expectedShortfall μ₀ α := by
  rw [choquetDistortedLoss_huberParetoCdf hμ₀ hcont hγ hα hq hε, mul_assoc, ← heq]
  ring

end Section5_2

/-! ### Tables 2 & 3: Chi-squared (`χ²₁`) instantiations of Theorems 5.1 and 5.2 -/

section ChiSquaredOne

open TauCeti.Probability

/-- The identity function is integrable with respect to `chiSquaredMeasure 1`. -/
theorem integrable_id_chiSquaredMeasure_one : Integrable id (chiSquaredMeasure 1) := by
  have h1 : Integrable (fun x : ℝ ↦ x ^ (1 : ℝ)) (chiSquaredMeasure 1) :=
    (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff one_pos 1).mpr (by norm_num)
  refine h1.congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure one_pos] with x hx
  exact Real.rpow_one x

/-- The cumulative distribution function of `chiSquaredMeasure 1` is continuous on `ℝ`. -/
theorem continuous_cdf_chiSquaredMeasure_one : Continuous (cdf (chiSquaredMeasure 1)) := by
  have heq : (cdf (chiSquaredMeasure 1) : ℝ → ℝ) =
      fun x ↦ TauCeti.regularizedGamma (1 / 2) (x / 2) :=
    funext (TauCeti.Probability.cdf_chiSquaredMeasure_eq one_pos)
  rw [heq]
  fun_prop

/-- At `x = 0`, `cdf (chiSquaredMeasure 1) 0 = 0`. -/
theorem cdf_chiSquaredMeasure_one_zero : cdf (chiSquaredMeasure 1) 0 = 0 := by
  rw [TauCeti.Probability.cdf_chiSquaredMeasure_eq one_pos, zero_div,
    TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl]

/-- For every `α ∈ (0, 1)`, the `χ²₁` quantile `(chiSquaredMeasure 1).quantile α` is strictly
positive (`main.tex` line 439). -/
theorem quantile_chiSquaredMeasure_one_pos {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (chiSquaredMeasure 1).quantile α := by
  rw [← genInvCdf_cdf]
  exact genInvCdf_pos_of_apply_zero_lt (isCdf_cdf _) hα.2
    (by rw [cdf_chiSquaredMeasure_one_zero]; exact hα.1)

/-- Theorem 5.1 instantiated on `F₀ = cdf (chiSquaredMeasure 1)` (Table 2, `main.tex` line 437). -/
theorem cvar_splicedParetoCdf_chiSquared_one {γ α : ℝ} (hγ : 1 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (1 - α)⁻¹ *
        (∫ t in Set.Ioo α 1, genInvCdf (splicedParetoCdf (cdf (chiSquaredMeasure 1)) γ α) t) =
      (γ / (γ - 1)) * (chiSquaredMeasure 1).quantile α := by
  have hq : 0 < genInvCdf (cdf (chiSquaredMeasure 1)) α := by
    rw [genInvCdf_cdf]; exact quantile_chiSquaredMeasure_one_pos hα
  rw [← genInvCdf_cdf]
  exact (cvar_splicedParetoCdf (isCdf_cdf _) continuous_cdf_chiSquaredMeasure_one hγ hα hq).1

/-- Unconditional mean decomposition of Theorem 5.1 instantiated on `chiSquaredMeasure 1`. -/
theorem setIntegral_genInvCdf_splicedParetoCdf_unit_chiSquared_one {γ α : ℝ} (hγ : 1 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ t in Set.Ioo (0 : ℝ) 1, genInvCdf (splicedParetoCdf (cdf (chiSquaredMeasure 1)) γ α) t =
      (∫ t in Set.Ioo 0 α, (chiSquaredMeasure 1).quantile t) +
        (1 - α) * (γ / (γ - 1)) * (chiSquaredMeasure 1).quantile α := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hq : 0 < genInvCdf (cdf (chiSquaredMeasure 1)) α := by
    rw [genInvCdf_cdf]; exact quantile_chiSquaredMeasure_one_pos hα
  have hint01 : IntegrableOn (chiSquaredMeasure 1).quantile (Set.Ioo 0 1) :=
    (Measure.integrableOn_quantile_iff (chiSquaredMeasure 1)).mpr
      integrable_id_chiSquaredMeasure_one
  have hint : IntegrableOn (genInvCdf (cdf (chiSquaredMeasure 1))) (Set.Ioo 0 α) := by
    have hsub : Set.Ioo (0 : ℝ) α ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_right hα.2.le
    exact (hint01.mono_set hsub).congr_fun
      (fun t _ ↦ (genInvCdf_cdf (chiSquaredMeasure 1) t).symm) measurableSet_Ioo
  have heq := setIntegral_genInvCdf_splicedParetoCdf_unit (isCdf_cdf _)
    continuous_cdf_chiSquaredMeasure_one hγ hα hq hint
  rw [heq, genInvCdf_cdf,
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ genInvCdf_cdf (chiSquaredMeasure 1) t]

/-- Strict anti-monotonicity in `γ` of Theorem 5.1 instantiated on `chiSquaredMeasure 1`
(refuting `main.tex` line 438). -/
theorem strictAntiOn_cvar_splicedParetoCdf_gamma_chiSquared_one {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn
      (fun γ ↦ (1 - α)⁻¹ *
        ∫ t in Set.Ioo α 1, genInvCdf (splicedParetoCdf (cdf (chiSquaredMeasure 1)) γ α) t)
      (Set.Ioi 1) := by
  have hq : 0 < genInvCdf (cdf (chiSquaredMeasure 1)) α := by
    rw [genInvCdf_cdf]; exact quantile_chiSquaredMeasure_one_pos hα
  exact strictAntiOn_cvar_splicedParetoCdf_gamma (isCdf_cdf _)
    continuous_cdf_chiSquaredMeasure_one hα hq

/-- Strict monotonicity on `(0, 1)` of the quantile function of `chiSquaredMeasure 1`. -/
theorem strictMonoOn_quantile_chiSquaredMeasure_one :
    StrictMonoOn (chiSquaredMeasure 1).quantile (Set.Ioo (0 : ℝ) 1) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  intro a ha b hb hab
  by_contra! hle
  have hm := (isCdf_cdf (chiSquaredMeasure 1)).monotone hle
  rw [(chiSquaredMeasure 1).cdf_quantile continuous_cdf_chiSquaredMeasure_one ha.1 ha.2,
    (chiSquaredMeasure 1).cdf_quantile continuous_cdf_chiSquaredMeasure_one hb.1 hb.2] at hm
  linarith

/-- Strict monotonicity in `α ∈ (0, 1)` of Theorem 5.1 instantiated on `chiSquaredMeasure 1`
(refuting the `"decreasing α"` claim at `main.tex` line 438). -/
theorem strictMonoOn_cvar_splicedParetoCdf_alpha_chiSquared_one {γ : ℝ} (hγ : 1 < γ) :
    StrictMonoOn
      (fun α ↦ (1 - α)⁻¹ *
        ∫ t in Set.Ioo α 1, genInvCdf (splicedParetoCdf (cdf (chiSquaredMeasure 1)) γ α) t)
      (Set.Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  dsimp only
  rw [cvar_splicedParetoCdf_chiSquared_one hγ ha, cvar_splicedParetoCdf_chiSquared_one hγ hb]
  exact mul_lt_mul_of_pos_left (strictMonoOn_quantile_chiSquaredMeasure_one ha hb hab)
    (div_pos (zero_lt_one.trans hγ) (sub_pos.mpr hγ))

/-- **Refutation of the Table 2 prose `"increasing ... with a decreasing α"`
(`main.tex` line 438)**: for every Pareto shape `γ > 1`, the `χ²₁`-spliced Expected Shortfall is
not antitone in `α ∈ (0, 1)`. -/
theorem not_antitoneOn_cvar_splicedParetoCdf_alpha_chiSquared_one {γ : ℝ} (hγ : 1 < γ) :
    ¬ AntitoneOn
      (fun α ↦ (1 - α)⁻¹ *
        ∫ t in Set.Ioo α 1, genInvCdf (splicedParetoCdf (cdf (chiSquaredMeasure 1)) γ α) t)
      (Set.Ioo (0 : ℝ) 1) := fun hanti ↦ by
  have ha : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hb : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlt := strictMonoOn_cvar_splicedParetoCdf_alpha_chiSquared_one hγ ha hb (by norm_num)
  have hle := hanti ha hb (by norm_num)
  exact not_lt_of_ge hle hlt

/-- Theorem 5.2 instantiated on `μ₀ = chiSquaredMeasure 1` (Table 3, `main.tex` line 505). -/
theorem choquetDistortedLoss_huberParetoCdf_chiSquared_one {γ α ε : ℝ} (hγ : 1 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    choquetDistortedLoss (shortfallDistortion α)
        (huberParetoCdf (cdf (chiSquaredMeasure 1)) γ α ε) =
      (1 - ε) * expectedShortfall (chiSquaredMeasure 1) α +
        ε * (γ / (γ - 1)) * (chiSquaredMeasure 1).quantile α := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  exact choquetDistortedLoss_huberParetoCdf integrable_id_chiSquaredMeasure_one
    continuous_cdf_chiSquaredMeasure_one hγ hα (quantile_chiSquaredMeasure_one_pos hα) hε

/-- Strict anti-monotonicity in `γ` of Theorem 5.2 instantiated on `chiSquaredMeasure 1`
(Table 3, `main.tex` line 508). -/
theorem strictAntiOn_choquetDistortedLoss_huberParetoCdf_gamma_chiSquared_one {α ε : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    StrictAntiOn
      (fun γ ↦ choquetDistortedLoss (shortfallDistortion α)
        (huberParetoCdf (cdf (chiSquaredMeasure 1)) γ α ε))
      (Set.Ioi 1) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  exact strictAntiOn_choquetDistortedLoss_huberParetoCdf_gamma integrable_id_chiSquaredMeasure_one
    continuous_cdf_chiSquaredMeasure_one hα (quantile_chiSquaredMeasure_one_pos hα) hε

/-- Exact closed-form Expected Shortfall for `chiSquaredMeasure 1` at level `α ∈ (0, 1)`:
`expectedShortfall (chiSquaredMeasure 1) α = 1 + 2 * q * chiSquaredPDFReal 1 q / (1 - α)`
where `q = (chiSquaredMeasure 1).quantile α`. -/
theorem expectedShortfall_chiSquaredMeasure_one {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let q := (chiSquaredMeasure 1).quantile α
    expectedShortfall (chiSquaredMeasure 1) α =
      1 + 2 * q * TauCeti.Probability.chiSquaredPDFReal 1 q / (1 - α) := by
  dsimp only
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  set q := (chiSquaredMeasure 1).quantile α
  have hμ_int : Integrable id (chiSquaredMeasure 1) := integrable_id_chiSquaredMeasure_one
  have hq_pos : 0 < q := quantile_chiSquaredMeasure_one_pos hα
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hcdf_q : cdf (chiSquaredMeasure 1) q = α :=
    (chiSquaredMeasure 1).cdf_quantile continuous_cdf_chiSquaredMeasure_one hα.1 hα.2
  have hIoi_real : (chiSquaredMeasure 1).real (Set.Ioi q) = 1 - α := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf_q]
  have hES_eq : expectedShortfall (chiSquaredMeasure 1) α =
      (1 - α)⁻¹ * ∫ x in Set.Ioi q, x ∂chiSquaredMeasure 1 := by
    rw [← quantile_add_inv_mul_setIntegral_survivalFun_eq_expectedShortfall hμ_int hα,
      integral_survivalFun_Ioi_eq_setIntegral_sub_of_max
        (hμ_int.sup (integrable_zero _ _ _)) q]
    have hid_int : IntegrableOn (fun x : ℝ ↦ x) (Set.Ioi q) (chiSquaredMeasure 1) :=
      hμ_int.integrableOn
    have hint_q : IntegrableOn (fun _ : ℝ ↦ q) (Set.Ioi q) (chiSquaredMeasure 1) :=
      integrableOn_const (hs := measure_ne_top _ _)
    rw [integral_sub hid_int hint_q, setIntegral_const, smul_eq_mul, hIoi_real]
    field_simp [h1α.ne']
    ring
  have hf_meas : Measurable (TauCeti.Probability.chiSquaredPDF 1) :=
    TauCeti.Probability.measurable_chiSquaredPDF 1
  have hf_top : ∀ᵐ x ∂volume.restrict (Set.Ioi q),
      TauCeti.Probability.chiSquaredPDF 1 x < ∞ :=
    ae_of_all _ fun x ↦ by
      rw [TauCeti.Probability.chiSquaredPDF_eq_ofReal]
      exact ENNReal.ofReal_lt_top
  have htoReal : ∀ x : ℝ,
      (TauCeti.Probability.chiSquaredPDF 1 x).toReal =
        TauCeti.Probability.chiSquaredPDFReal 1 x := fun x ↦ by
    rw [TauCeti.Probability.chiSquaredPDF_eq_ofReal,
      ENNReal.toReal_ofReal (TauCeti.Probability.chiSquaredPDFReal_nonneg zero_le_one x)]
  have hint_xf_vol :
      Integrable (fun x : ℝ ↦ TauCeti.Probability.chiSquaredPDFReal 1 x * x) volume := by
    have h := (TauCeti.Probability.integrable_gammaMeasure_iff (a := (1 : ℝ) / 2)
      (r := (1 : ℝ) / 2) (by norm_num) (by norm_num) (g := id)).mp
      (by rwa [← TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure one_pos])
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    simp [TauCeti.Probability.chiSquaredPDFReal_eq_gammaPDFReal]
  have hint_f_vol : Integrable (TauCeti.Probability.chiSquaredPDFReal 1) volume := by
    have h := (TauCeti.Probability.integrable_gammaMeasure_iff (a := (1 : ℝ) / 2)
      (r := (1 : ℝ) / 2) (by norm_num) (by norm_num) (g := fun _ : ℝ ↦ (1 : ℝ))).mp
      (by rw [← chiSquaredMeasure_eq_gammaMeasure one_pos]; exact integrable_const 1)
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    simp [TauCeti.Probability.chiSquaredPDFReal_eq_gammaPDFReal]
  have hint_xf :
      IntegrableOn (fun x ↦ TauCeti.Probability.chiSquaredPDFReal 1 x * x) (Set.Ioi q) :=
    hint_xf_vol.integrableOn
  have hint_f : IntegrableOn (TauCeti.Probability.chiSquaredPDFReal 1) (Set.Ioi q) :=
    hint_f_vol.integrableOn
  have h_id_eq : ∫ x in Set.Ioi q, x ∂chiSquaredMeasure 1 =
      ∫ x in Set.Ioi q, TauCeti.Probability.chiSquaredPDFReal 1 x * x := by
    rw [TauCeti.Probability.chiSquaredMeasure_eq_withDensity one_pos,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hf_meas hf_top
        (fun x : ℝ ↦ x) measurableSet_Ioi]
    simp_rw [smul_eq_mul, htoReal]
  have h_one_eq : 1 - α = ∫ x in Set.Ioi q, TauCeti.Probability.chiSquaredPDFReal 1 x := by
    have h1 : (1 - α) = ∫ _ in Set.Ioi q, (1 : ℝ) ∂chiSquaredMeasure 1 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, hIoi_real]
    rw [h1, TauCeti.Probability.chiSquaredMeasure_eq_withDensity one_pos,
      setIntegral_withDensity_eq_setIntegral_toReal_smul hf_meas hf_top _ measurableSet_Ioi]
    simp_rw [smul_eq_mul, mul_one, htoReal]
  set C : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 2) * Real.Gamma (1 / 2)
  have hC_pos : 0 < C :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by norm_num))
  let g₀ : ℝ → ℝ := fun x ↦ (-2 / C) * (x ^ ((1 : ℝ) / 2) * Real.exp (-x / 2))
  have hg₀_deriv : ∀ x > 0,
      HasDerivAt g₀
        (TauCeti.Probability.chiSquaredPDFReal 1 x * x -
          TauCeti.Probability.chiSquaredPDFReal 1 x) x := by
    intro x hx
    have hx_ne : x ≠ 0 := hx.ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2)) ((1 / 2) * x ^ ((1 : ℝ) / 2 - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx_ne)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2)) (-(1 / 2) * Real.exp (-x / 2)) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -t / 2) (-(1 / 2)) x := by
        simpa [neg_div] using ((hasDerivAt_id x).neg.div_const 2)
      simpa [mul_comm] using hlin.exp
    have hprod := (h1.mul h2).const_mul (-2 / C)
    refine hprod.congr_deriv ?_
    rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hx.le]
    have hx_rpow : x ^ ((1 : ℝ) / 2) = x ^ ((1 : ℝ) / 2 - 1) * x := by
      calc
        x ^ ((1 : ℝ) / 2) = x ^ (((1 : ℝ) / 2 - 1) + 1) := by ring_nf
        _ = x ^ ((1 : ℝ) / 2 - 1) * x ^ (1 : ℝ) := Real.rpow_add hx _ _
        _ = x ^ ((1 : ℝ) / 2 - 1) * x := by rw [Real.rpow_one]
    rw [hx_rpow]
    field_simp [hC_pos.ne']
    ring
  have hg₀_q : g₀ q = -2 * q * TauCeti.Probability.chiSquaredPDFReal 1 q := by
    dsimp only [g₀]
    rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hq_pos.le]
    have hq_rpow : q ^ ((1 : ℝ) / 2) = q ^ ((1 : ℝ) / 2 - 1) * q := by
      calc
        q ^ ((1 : ℝ) / 2) = q ^ (((1 : ℝ) / 2 - 1) + 1) := by ring_nf
        _ = q ^ ((1 : ℝ) / 2 - 1) * q ^ (1 : ℝ) := Real.rpow_add hq_pos _ _
        _ = q ^ ((1 : ℝ) / 2 - 1) * q := by rw [Real.rpow_one]
    rw [hq_rpow]
    field_simp [hC_pos.ne']
    ring
  have hg₀_tendsto : Tendsto g₀ atTop (𝓝 0) := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1 : ℝ) / 2) ((1 : ℝ) / 2)
      (by norm_num)).const_mul (-2 / C)
    rw [mul_zero] at ht
    refine ht.congr fun x ↦ ?_
    dsimp only [g₀]
    ring_nf
  have hint_interval :
      Tendsto (fun b : ℝ ↦
        ∫ x in q..b, (TauCeti.Probability.chiSquaredPDFReal 1 x * x -
          TauCeti.Probability.chiSquaredPDFReal 1 x)) atTop
        (𝓝 (∫ x in Set.Ioi q, (TauCeti.Probability.chiSquaredPDFReal 1 x * x -
          TauCeti.Probability.chiSquaredPDFReal 1 x))) :=
    intervalIntegral_tendsto_integral_Ioi q (hint_xf.sub hint_f) tendsto_id
  have hint_eq_sub : ∀ᶠ b in atTop,
      (∫ x in q..b, (TauCeti.Probability.chiSquaredPDFReal 1 x * x -
        TauCeti.Probability.chiSquaredPDFReal 1 x)) = g₀ b - g₀ q := by
    filter_upwards [eventually_ge_atTop q] with b hqb
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
    · intro x hx
      rw [Set.uIcc_of_le hqb] at hx
      exact hg₀_deriv x (hq_pos.trans_le hx.1)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hqb).mpr
        ((hint_xf.sub hint_f).mono_set Set.Ioc_subset_Ioi_self)
  have heq_int :
      ∫ x in Set.Ioi q, (TauCeti.Probability.chiSquaredPDFReal 1 x * x -
        TauCeti.Probability.chiSquaredPDFReal 1 x) = -g₀ q := by
    have hlim := tendsto_nhds_unique (hint_interval.congr' hint_eq_sub)
      (hg₀_tendsto.sub_const (g₀ q))
    simpa only [zero_sub] using hlim
  have h_tail_id :
      ∫ x in Set.Ioi q, x ∂chiSquaredMeasure 1 =
        (1 - α) + 2 * q * TauCeti.Probability.chiSquaredPDFReal 1 q := by
    have hsub :
        (∫ x in Set.Ioi q, x ∂chiSquaredMeasure 1) - (1 - α) =
          2 * q * TauCeti.Probability.chiSquaredPDFReal 1 q := by
      rw [h_id_eq, h_one_eq, ← integral_sub hint_xf hint_f, heq_int, hg₀_q]
      ring
    linarith
  rw [hES_eq, h_tail_id]
  field_simp [h1α.ne']

/-- `expectedShortfall` form of Theorem 5.2 instantiated on `chiSquaredMeasure 1`. -/
theorem expectedShortfall_huberParetoCdf_chiSquared_one {γ α ε : ℝ} (hγ : 1 < γ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    expectedShortfall
        (isCdf_huberParetoCdf (isCdf_cdf _) continuous_cdf_chiSquaredMeasure_one
          (zero_lt_one.trans hγ) hα
          (by rw [genInvCdf_cdf]; exact quantile_chiSquaredMeasure_one_pos hα)
          hε).toStieltjesFunction.measure α =
      (1 - ε) * expectedShortfall (chiSquaredMeasure 1) α +
        ε * (γ / (γ - 1)) * (chiSquaredMeasure 1).quantile α := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  exact expectedShortfall_huberParetoCdf integrable_id_chiSquaredMeasure_one
    continuous_cdf_chiSquaredMeasure_one hγ hα (quantile_chiSquaredMeasure_one_pos hα) hε

private lemma erfc_gt_mills_lower (x : ℝ) :
    (2 / √π) * Real.exp (-x ^ 2) * x / (2 * x ^ 2 + 1) < TauCeti.Real.erfc x := by
  let c : ℝ := 2 / √π
  have hpi_pos : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  let G : ℝ → ℝ := fun t ↦ c * (Real.exp (-t ^ 2) * t / (2 * t ^ 2 + 1)) - TauCeti.Real.erfc t
  have hG_deriv : ∀ t : ℝ,
      HasDerivAt G ((4 / √π) * Real.exp (-t ^ 2) / (2 * t ^ 2 + 1) ^ 2) t := fun t ↦ by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by norm_num)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (Real.exp (-t ^ 2) * -(2 * t)) t :=
      hpow.neg.exp
    have hnum : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2) * s)
        (Real.exp (-t ^ 2) * -(2 * t) * t + Real.exp (-t ^ 2) * 1) t :=
      hexp.mul (hasDerivAt_id t)
    have hden : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2 + 1) (4 * t) t :=
      ((hpow.const_mul 2).add_const 1).congr_deriv (by ring)
    have hden_ne : 2 * t ^ 2 + 1 ≠ 0 := by positivity
    have hq : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2) * s / (2 * s ^ 2 + 1)) _ t :=
      hnum.div hden hden_ne
    refine ((hq.const_mul c).sub (TauCeti.Real.hasDerivAt_erfc t)).congr_deriv ?_
    dsimp only [c]
    field_simp [hpi_pos.ne', hden_ne]
    ring
  have hmono : StrictMono G := strictMono_of_deriv_pos fun t ↦ by
    rw [(hG_deriv t).deriv]
    positivity
  have htend_frac :
      Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2) * t / (2 * t ^ 2 + 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      Real.tendsto_exp_neg_atTop_nhds_zero ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have h1 : Real.exp (-t ^ 2) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
      have h2 : t / (2 * t ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
      calc
        Real.exp (-t ^ 2) * t / (2 * t ^ 2 + 1) =
            Real.exp (-t ^ 2) * (t / (2 * t ^ 2 + 1)) := mul_div_assoc _ _ _
        _ ≤ Real.exp (-t) * 1 := mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
        _ = Real.exp (-t) := mul_one _
  have htend : Tendsto G atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = c * 0 - 0 := by ring
    rw [h0]
    exact (tendsto_const_nhds.mul htend_frac).sub TauCeti.Real.tendsto_erfc_atTop
  have hlt : G x < G (x + 1) := hmono (lt_add_one x)
  have hle : G (x + 1) ≤ 0 :=
    ge_of_tendsto htend ((eventually_ge_atTop (x + 1)).mono fun _ hz ↦ hmono.monotone hz)
  have hG_neg : G x < 0 := hlt.trans_le hle
  dsimp only [G, c] at hG_neg
  rw [← mul_div_assoc, ← mul_assoc] at hG_neg
  linarith

private lemma erfc_lt_mills_upper {x : ℝ} (hx : 1 ≤ x) :
    TauCeti.Real.erfc x < (4 / √π) * Real.exp (-x ^ 2) * x / (4 * x ^ 2 + 1) := by
  let c : ℝ := 4 / √π
  have hpi_pos : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  let F : ℝ → ℝ := fun t ↦ c * (Real.exp (-t ^ 2) * t / (4 * t ^ 2 + 1)) - TauCeti.Real.erfc t
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt F ((2 / √π) * Real.exp (-t ^ 2) * (3 - 4 * t ^ 2) / (4 * t ^ 2 + 1) ^ 2) t :=
    fun t ↦ by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
        (hasDerivAt_pow 2 t).congr_deriv (by norm_num)
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (Real.exp (-t ^ 2) * -(2 * t)) t :=
        hpow.neg.exp
      have hnum : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2) * s)
          (Real.exp (-t ^ 2) * -(2 * t) * t + Real.exp (-t ^ 2) * 1) t :=
        hexp.mul (hasDerivAt_id t)
      have hden : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 2 + 1) (8 * t) t :=
        ((hpow.const_mul 4).add_const 1).congr_deriv (by ring)
      have hden_ne : 4 * t ^ 2 + 1 ≠ 0 := by positivity
      have hq : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2) * s / (4 * s ^ 2 + 1)) _ t :=
        hnum.div hden hden_ne
      refine ((hq.const_mul c).sub (TauCeti.Real.hasDerivAt_erfc t)).congr_deriv ?_
      dsimp only [c]
      field_simp [hpi_pos.ne', hden_ne]
      ring
  have hF_cont : ContinuousOn F (Set.Ici 1) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hF_deriv t).continuousAt).continuousOn
  have hF_neg : ∀ t ∈ interior (Set.Ici (1 : ℝ)), deriv F t < 0 := by
    intro t ht
    rw [interior_Ici] at ht
    have ht1 : 1 < t := ht
    rw [(hF_deriv t).deriv]
    have hnum_neg : (2 / √π) * Real.exp (-t ^ 2) * (3 - 4 * t ^ 2) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (div_pos two_pos hpi_pos) (Real.exp_pos _)) (by nlinarith)
    exact div_neg_of_neg_of_pos hnum_neg (by positivity)
  have hanti : StrictAntiOn F (Set.Ici 1) :=
    strictAntiOn_of_deriv_neg (convex_Ici 1) hF_cont hF_neg
  have htend_frac :
      Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2) * t / (4 * t ^ 2 + 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      Real.tendsto_exp_neg_atTop_nhds_zero ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have h1 : Real.exp (-t ^ 2) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
      have h2 : t / (4 * t ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
      calc
        Real.exp (-t ^ 2) * t / (4 * t ^ 2 + 1) =
            Real.exp (-t ^ 2) * (t / (4 * t ^ 2 + 1)) := mul_div_assoc _ _ _
        _ ≤ Real.exp (-t) * 1 := mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
        _ = Real.exp (-t) := mul_one _
  have htend : Tendsto F atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = c * 0 - 0 := by ring
    rw [h0]
    exact (tendsto_const_nhds.mul htend_frac).sub TauCeti.Real.tendsto_erfc_atTop
  have hx_mem : x ∈ Set.Ici (1 : ℝ) := hx
  have hx1_mem : x + 1 ∈ Set.Ici (1 : ℝ) := Set.mem_Ici.mpr (by linarith)
  have hlt : F (x + 1) < F x := hanti hx_mem hx1_mem (lt_add_one x)
  have hle : 0 ≤ F (x + 1) :=
    le_of_tendsto htend ((eventually_ge_atTop (x + 1)).mono fun z hz ↦
      hanti.antitoneOn hx1_mem (Set.mem_Ici.mpr (by linarith)) hz)
  have hF_pos : 0 < F x := hle.trans_lt hlt
  dsimp only [F, c] at hF_pos
  rw [← mul_div_assoc, ← mul_assoc] at hF_pos
  linarith

private lemma cdf_chiSquaredMeasure_one_eq_one_sub_erfc {x : ℝ} (hx : 0 ≤ x) :
    cdf (chiSquaredMeasure 1) x = 1 - TauCeti.Real.erfc √(x / 2) := by
  have hx2 : 0 ≤ x / 2 := div_nonneg hx two_pos.le
  rw [TauCeti.Probability.cdf_chiSquaredMeasure_eq one_pos x, TauCeti.Real.erfc_def,
    TauCeti.Real.erf_eq_regularizedGamma_half_sq (Real.sqrt_nonneg (x / 2)), Real.sq_sqrt hx2]
  ring

private lemma two_lt_quantile_chiSquaredMeasure_one :
    2 < (chiSquaredMeasure 1).quantile (24 / 25) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  set q := (chiSquaredMeasure 1).quantile (24 / 25)
  have hcdf_q : cdf (chiSquaredMeasure 1) q = 24 / 25 :=
    (chiSquaredMeasure 1).cdf_quantile continuous_cdf_chiSquaredMeasure_one
      (by norm_num) (by norm_num)
  have hsqrt_pi : √π ≤ 2 := by
    calc
      √π ≤ √(2 ^ 2) := Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])
      _ = 2 := Real.sqrt_sq two_pos.le
  have hpi_factor : 1 ≤ 2 / √π := (one_le_div (Real.sqrt_pos.mpr Real.pi_pos)).mpr hsqrt_pi
  have hexp_inv : 1 / 3 < Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hmills : 1 / 25 < TauCeti.Real.erfc 1 := by
    have hlow := erfc_gt_mills_lower 1
    have hsq : (1 : ℝ) ^ 2 = 1 := one_pow 2
    rw [hsq, mul_one] at hlow
    have h19 : (1 / 9 : ℝ) < (2 / √π) * Real.exp (-1) / (2 * 1 + 1) := by
      have hnum : 1 * (1 / 3 : ℝ) < (2 / √π) * Real.exp (-1) :=
        mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hpi_factor hexp_inv (by norm_num)
          (div_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos))
      linarith
    linarith
  have hcdf2 : cdf (chiSquaredMeasure 1) 2 < 24 / 25 := by
    rw [cdf_chiSquaredMeasure_one_eq_one_sub_erfc two_pos.le, div_self two_pos.ne', Real.sqrt_one]
    linarith
  by_contra! hle
  have hmono := (isCdf_cdf (chiSquaredMeasure 1)).monotone hle
  linarith

private lemma quantile_chiSquaredMeasure_one_lt_six :
    (chiSquaredMeasure 1).quantile (24 / 25) < 6 := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  set q := (chiSquaredMeasure 1).quantile (24 / 25)
  have hcdf_q : cdf (chiSquaredMeasure 1) q = 24 / 25 :=
    (chiSquaredMeasure 1).cdf_quantile continuous_cdf_chiSquaredMeasure_one
      (by norm_num) (by norm_num)
  have hsqrt3_ge_one : 1 ≤ √3 := by
    calc
      (1 : ℝ) = √(1 ^ 2) := (Real.sqrt_sq zero_le_one).symm
      _ ≤ √3 := Real.sqrt_le_sqrt (by norm_num)
  have hsqrt3_lt_two : √3 < 2 := by
    calc
      √3 < √(2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 2 := Real.sqrt_sq two_pos.le
  have hsqrt_pi_gt_one : 1 < √π := by
    calc
      (1 : ℝ) = √(1 ^ 2) := (Real.sqrt_sq zero_le_one).symm
      _ < √π := Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.two_le_pi])
  have hratio_lt : √3 / √π < 2 := (div_lt_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)).mpr (by nlinarith)
  have hexp3_gt : 19 < Real.exp 3 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have heq : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul 1 3]
      norm_num
    linarith [show (19 : ℝ) < (2.7 : ℝ) ^ 3 by norm_num]
  have hexp_neg3_lt : Real.exp (-3) < 1 / 19 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp3_gt
  have hmills : TauCeti.Real.erfc √3 < 1 / 25 := by
    have hup := erfc_lt_mills_upper hsqrt3_ge_one
    have hsq : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [hsq] at hup
    have hprod : 4 * (√3 / √π) * Real.exp (-3) < 4 * 2 * (1 / 19) := by
      have h1 : (√3 / √π) * Real.exp (-3) < 2 * (1 / 19) :=
        mul_lt_mul hratio_lt hexp_neg3_lt.le (Real.exp_pos _) (by norm_num)
      linarith
    have hrhs : (4 / √π) * Real.exp (-3) * √3 / (4 * 3 + 1) =
        4 * (√3 / √π) * Real.exp (-3) / 13 := by ring
    linarith
  have hcdf6 : 24 / 25 < cdf (chiSquaredMeasure 1) 6 := by
    have h62 : (6 : ℝ) / 2 = 3 := by norm_num
    rw [cdf_chiSquaredMeasure_one_eq_one_sub_erfc (by norm_num), h62]
    linarith
  by_contra! hle
  have hmono := (isCdf_cdf (chiSquaredMeasure 1)).monotone hle
  linarith

private lemma expectedShortfall_chiSquaredMeasure_one_eq_mills :
    let q := (chiSquaredMeasure 1).quantile (24 / 25)
    let z := √(q / 2)
    expectedShortfall (chiSquaredMeasure 1) (24 / 25) =
      1 + ((2 / √π) * Real.exp (-z ^ 2) * z) / TauCeti.Real.erfc z := by
  dsimp only
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  set q := (chiSquaredMeasure 1).quantile (24 / 25)
  set z := √(q / 2)
  have hα : (24 / 25 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hq_pos : 0 < q := (by norm_num : (0 : ℝ) < 2).trans two_lt_quantile_chiSquaredMeasure_one
  have hz_sq : z ^ 2 = q / 2 := Real.sq_sqrt (div_nonneg hq_pos.le two_pos.le)
  have hcdf_q : cdf (chiSquaredMeasure 1) q = 24 / 25 :=
    (chiSquaredMeasure 1).cdf_quantile continuous_cdf_chiSquaredMeasure_one hα.1 hα.2
  have herfc_eq : 1 - (24 / 25 : ℝ) = TauCeti.Real.erfc z := by
    have h := cdf_chiSquaredMeasure_one_eq_one_sub_erfc hq_pos.le
    linarith
  have hpdf_eq : 2 * q * TauCeti.Probability.chiSquaredPDFReal 1 q =
      (2 / √π) * Real.exp (-z ^ 2) * z := by
    rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hq_pos.le]
    have hq_rpow : q ^ ((1 : ℝ) / 2 - 1) * q = q ^ ((1 : ℝ) / 2) := by
      calc
        q ^ ((1 : ℝ) / 2 - 1) * q = q ^ ((1 : ℝ) / 2 - 1) * q ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = q ^ (((1 : ℝ) / 2 - 1) + 1) := (Real.rpow_add hq_pos _ _).symm
        _ = q ^ ((1 : ℝ) / 2) := by ring_nf
    have hz_rpow : q ^ ((1 : ℝ) / 2) / (2 : ℝ) ^ ((1 : ℝ) / 2) = z := by
      rw [← Real.div_rpow hq_pos.le two_pos.le, ← Real.sqrt_eq_rpow]
    have hexp_eq : Real.exp (-q / 2) = Real.exp (-z ^ 2) := by
      congr 1; linarith
    have h2_ne : (2 : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hpi_ne : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    calc
      2 * q * (q ^ ((1 : ℝ) / 2 - 1) * Real.exp (-q / 2) /
          ((2 : ℝ) ^ ((1 : ℝ) / 2) * Real.Gamma (1 / 2))) =
          2 * (q ^ ((1 : ℝ) / 2 - 1) * q) * Real.exp (-q / 2) /
            ((2 : ℝ) ^ ((1 : ℝ) / 2) * √π) := by
        rw [Real.Gamma_one_half_eq]; ring
      _ = (2 / √π) * Real.exp (-z ^ 2) * (q ^ ((1 : ℝ) / 2) / (2 : ℝ) ^ ((1 : ℝ) / 2)) := by
        rw [hq_rpow, hexp_eq]; field_simp [h2_ne, hpi_ne]
      _ = (2 / √π) * Real.exp (-z ^ 2) * z := by rw [hz_rpow]
  rw [expectedShortfall_chiSquaredMeasure_one hα, hpdf_eq, herfc_eq]

/-- **Table 3 (`γ = 2`) comparative static** (`main.tex` lines 505–532): for `chiSquaredMeasure 1`
at `α = 24 / 25`, `expectedShortfall (chiSquaredMeasure 1) (24 / 25) < 2 * q`, so the
contaminated Expected Shortfall is strictly increasing in `ε ∈ [0, 1]`. -/
theorem expectedShortfall_chiSquaredMeasure_one_lt_gamma_two :
    expectedShortfall (chiSquaredMeasure 1) (24 / 25) <
      (2 / (2 - 1)) * (chiSquaredMeasure 1).quantile (24 / 25) := by
  set q := (chiSquaredMeasure 1).quantile (24 / 25)
  set z := √(q / 2)
  have h2ltq : 2 < q := two_lt_quantile_chiSquaredMeasure_one
  have hq_pos : 0 < q := (by norm_num : (0 : ℝ) < 2).trans h2ltq
  have hz_sq : z ^ 2 = q / 2 := Real.sq_sqrt (div_nonneg hq_pos.le two_pos.le)
  have hmills : (2 / √π) * Real.exp (-z ^ 2) * z / TauCeti.Real.erfc z < 2 * z ^ 2 + 1 := by
    have hlow := erfc_gt_mills_lower z
    have hden_pos : 0 < 2 * z ^ 2 + 1 := by positivity
    exact (div_lt_iff₀ (TauCeti.Real.erfc_pos z)).mpr
      (by linarith [(div_lt_iff₀ hden_pos).mp hlow])
  have hES_lt : expectedShortfall (chiSquaredMeasure 1) (24 / 25) < q + 2 := by
    rw [expectedShortfall_chiSquaredMeasure_one_eq_mills]
    linarith
  linarith

/-- For `chiSquaredMeasure 1` at `α = 24 / 25` and `γ = 2`, the Huber-contaminated Expected
Shortfall is strictly increasing in `ε ∈ [0, 1]` (Table 3, `main.tex` line 508). -/
theorem strictMonoOn_choquetDistortedLoss_huberParetoCdf_chiSquared_one_gamma_two :
    StrictMonoOn
      (fun ε ↦ choquetDistortedLoss (shortfallDistortion (24 / 25))
        (huberParetoCdf (cdf (chiSquaredMeasure 1)) 2 (24 / 25) ε))
      (Set.Icc (0 : ℝ) 1) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hα : (24 / 25 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact (strictMonoOn_choquetDistortedLoss_huberParetoCdf_eps_iff
    integrable_id_chiSquaredMeasure_one continuous_cdf_chiSquaredMeasure_one
    (by norm_num) hα (quantile_chiSquaredMeasure_one_pos hα)).mpr
    expectedShortfall_chiSquaredMeasure_one_lt_gamma_two

/-- **Table 3 (`γ = 5`) comparative static** (`main.tex` lines 505–532): for `chiSquaredMeasure 1`
at `α = 24 / 25`, `(5 / (5 - 1)) * q < expectedShortfall (chiSquaredMeasure 1) (24 / 25)`. -/
theorem gamma_five_lt_expectedShortfall_chiSquaredMeasure_one :
    (5 / (5 - 1)) * (chiSquaredMeasure 1).quantile (24 / 25) <
      expectedShortfall (chiSquaredMeasure 1) (24 / 25) := by
  set q := (chiSquaredMeasure 1).quantile (24 / 25)
  set z := √(q / 2)
  have h2ltq : 2 < q := two_lt_quantile_chiSquaredMeasure_one
  have hqlt6 : q < 6 := quantile_chiSquaredMeasure_one_lt_six
  have hq_pos : 0 < q := (by norm_num : (0 : ℝ) < 2).trans h2ltq
  have hz_sq : z ^ 2 = q / 2 := Real.sq_sqrt (div_nonneg hq_pos.le two_pos.le)
  have hz_gt_one : 1 < z := by
    calc
      (1 : ℝ) = √(1 ^ 2) := (Real.sqrt_sq zero_le_one).symm
      _ < √(q / 2) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hmills :
      (4 * z ^ 2 + 1) / 2 < (2 / √π) * Real.exp (-z ^ 2) * z / TauCeti.Real.erfc z := by
    have hup := erfc_lt_mills_upper hz_gt_one.le
    have hden_pos : 0 < 4 * z ^ 2 + 1 := by positivity
    have hmul :
        TauCeti.Real.erfc z * (4 * z ^ 2 + 1) < 2 * ((2 / √π) * Real.exp (-z ^ 2) * z) := by
      calc
        TauCeti.Real.erfc z * (4 * z ^ 2 + 1) < (4 / √π) * Real.exp (-z ^ 2) * z :=
          (lt_div_iff₀ hden_pos).mp hup
        _ = 2 * ((2 / √π) * Real.exp (-z ^ 2) * z) := by ring
    exact (lt_div_iff₀ (TauCeti.Real.erfc_pos z)).mpr (by linarith)
  have hES_gt : q + 3 / 2 < expectedShortfall (chiSquaredMeasure 1) (24 / 25) := by
    rw [expectedShortfall_chiSquaredMeasure_one_eq_mills]
    linarith
  linarith

/-- **Refutation of the blanket monotonicity claim in Table 3 (`main.tex` line 508)**: for
`chiSquaredMeasure 1` at `α = 24 / 25` and `γ = 5`, the Huber-contaminated Expected Shortfall is
strictly decreasing in `ε ∈ [0, 1]`. -/
theorem strictAntiOn_choquetDistortedLoss_huberParetoCdf_chiSquared_one_gamma_five :
    StrictAntiOn
      (fun ε ↦ choquetDistortedLoss (shortfallDistortion (24 / 25))
        (huberParetoCdf (cdf (chiSquaredMeasure 1)) 5 (24 / 25) ε))
      (Set.Icc (0 : ℝ) 1) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hα : (24 / 25 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact (strictAntiOn_choquetDistortedLoss_huberParetoCdf_eps_iff
    integrable_id_chiSquaredMeasure_one continuous_cdf_chiSquaredMeasure_one
    (by norm_num) hα (quantile_chiSquaredMeasure_one_pos hα)).mpr
    gamma_five_lt_expectedShortfall_chiSquaredMeasure_one

/-- Explicit negation of the blanket `ε`-monotonicity prose in Table 3 (`main.tex` line 508):
for `chiSquaredMeasure 1` at `α = 24 / 25` and `γ = 5`, the Huber-contaminated Expected
Shortfall is not monotone increasing in `ε ∈ [0, 1]`. -/
theorem not_monotoneOn_choquetDistortedLoss_huberParetoCdf_chiSquared_one_gamma_five :
    ¬ MonotoneOn
      (fun ε ↦ choquetDistortedLoss (shortfallDistortion (24 / 25))
        (huberParetoCdf (cdf (chiSquaredMeasure 1)) 5 (24 / 25) ε))
      (Set.Icc (0 : ℝ) 1) := fun hmono ↦ by
  have hanti := strictAntiOn_choquetDistortedLoss_huberParetoCdf_chiSquared_one_gamma_five
  have hlt := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  exact not_lt_of_ge hle hlt

/-- Counterexample to the printed right-hand side of Theorem 5.1, equation (5.8),
on Table 2's `χ²₁` baseline law `F₀ = cdf (chiSquaredMeasure 1)` at `α = 24 / 25` and `γ = 2`:
`F₀ 0 = 0 < α`, `0 < q = (chiSquaredMeasure 1).quantile α`, the true spliced Expected Shortfall
is `2 * q`, whereas the printed right-hand side evaluates to
`expectedShortfall (chiSquaredMeasure 1) α + (1 - 2)⁻¹ * q < q < 2 * q`. -/
theorem printed_thm_pareto_chiSquared_counterexample :
    let F₀ : ℝ → ℝ := cdf (chiSquaredMeasure 1)
    let γ : ℝ := 2
    let α : ℝ := 24 / 25
    let q : ℝ := genInvCdf F₀ α
    IsCdf F₀ ∧ Continuous F₀ ∧ F₀ 0 < α ∧ 0 < q ∧
      (1 - α)⁻¹ * (∫ t in Set.Ioo α 1, genInvCdf (splicedParetoCdf F₀ γ α) t) = 2 * q ∧
      (1 - α)⁻¹ * (∫ t in Set.Ioo α 1, genInvCdf F₀ t) + (1 - γ)⁻¹ * q =
        expectedShortfall (chiSquaredMeasure 1) α - q ∧
      (1 - α)⁻¹ * (∫ t in Set.Ioo α 1, genInvCdf (splicedParetoCdf F₀ γ α) t) ≠
        (1 - α)⁻¹ * (∫ t in Set.Ioo α 1, genInvCdf F₀ t) + (1 - γ)⁻¹ * q := by
  dsimp only
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hα : (24 / 25 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hF₀_zero : (cdf (chiSquaredMeasure 1) 0 : ℝ) < 24 / 25 := by
    rw [cdf_chiSquaredMeasure_one_zero]; norm_num
  have hq_eq : genInvCdf (cdf (chiSquaredMeasure 1)) (24 / 25) =
      (chiSquaredMeasure 1).quantile (24 / 25) := genInvCdf_cdf _ _
  have hq_pos : 0 < genInvCdf (cdf (chiSquaredMeasure 1)) (24 / 25) := by
    rw [hq_eq]; exact quantile_chiSquaredMeasure_one_pos hα
  have hcvar_spliced :
      (1 - (24 / 25 : ℝ))⁻¹ *
        (∫ t in Set.Ioo (24 / 25 : ℝ) 1,
          genInvCdf (splicedParetoCdf (cdf (chiSquaredMeasure 1)) 2 (24 / 25)) t) =
        2 * genInvCdf (cdf (chiSquaredMeasure 1)) (24 / 25) := by
    rw [hq_eq, cvar_splicedParetoCdf_chiSquared_one (by norm_num) hα]; ring
  have hbase_es :
      (1 - (24 / 25 : ℝ))⁻¹ *
        (∫ t in Set.Ioo (24 / 25 : ℝ) 1, genInvCdf (cdf (chiSquaredMeasure 1)) t) =
        expectedShortfall (chiSquaredMeasure 1) (24 / 25) := by
    rw [expectedShortfall_apply]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ genInvCdf_cdf (chiSquaredMeasure 1) t
  have hprinted :
      (1 - (24 / 25 : ℝ))⁻¹ *
        (∫ t in Set.Ioo (24 / 25 : ℝ) 1, genInvCdf (cdf (chiSquaredMeasure 1)) t) +
        (1 - (2 : ℝ))⁻¹ * genInvCdf (cdf (chiSquaredMeasure 1)) (24 / 25) =
        expectedShortfall (chiSquaredMeasure 1) (24 / 25) -
          genInvCdf (cdf (chiSquaredMeasure 1)) (24 / 25) := by
    rw [hbase_es]; ring
  have hlt := expectedShortfall_chiSquaredMeasure_one_lt_gamma_two
  rw [← hq_eq] at hlt
  refine ⟨isCdf_cdf _, continuous_cdf_chiSquaredMeasure_one, hF₀_zero, hq_pos, hcvar_spliced,
    hprinted, ?_⟩
  rw [hcvar_spliced, hprinted]
  linarith

/-- **Counterexample to the literal piecewise right branch of equation (5.9) (`\label{contam2}`,
`main.tex` line 463)**: the literal printed formula `F₀ x + ε * (1 - α) * (q / x) ^ γ` omits the
`(1 - ε)` factor and the `ε` baseline shift from line 459, so on `F₀ = cdf (chiSquaredMeasure 1)`
at `γ = 2`, `α = 24 / 25`, `ε = 1 / 2`, and `x = 18 > q`, it strictly exceeds `1` and disagrees
with the true CDF `huberParetoCdf F₀ γ α ε`. -/
theorem printed_eq_contam2_branch_counterexample :
    let F₀ : ℝ → ℝ := cdf (chiSquaredMeasure 1)
    let γ : ℝ := 2
    let α : ℝ := 24 / 25
    let ε : ℝ := 1 / 2
    let q : ℝ := genInvCdf F₀ α
    let x : ℝ := 18
    IsCdf F₀ ∧ Continuous F₀ ∧ F₀ 0 < α ∧ q < x ∧
      huberParetoCdf F₀ γ α ε x ≤ 1 ∧
      1 < F₀ x + ε * (1 - α) * (q / x) ^ γ ∧
      huberParetoCdf F₀ γ α ε x ≠ F₀ x + ε * (1 - α) * (q / x) ^ γ := by
  dsimp only
  let _ : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hα : (24 / 25 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hε : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hF₀_zero : (cdf (chiSquaredMeasure 1) 0 : ℝ) < 24 / 25 := by
    rw [cdf_chiSquaredMeasure_one_zero]; norm_num
  have hq_eq : genInvCdf (cdf (chiSquaredMeasure 1)) (24 / 25) =
      (chiSquaredMeasure 1).quantile (24 / 25) := genInvCdf_cdf _ _
  have hq_gt2 : 2 < genInvCdf (cdf (chiSquaredMeasure 1)) (24 / 25) := by
    rw [hq_eq]; exact two_lt_quantile_chiSquaredMeasure_one
  have hq_lt6 : genInvCdf (cdf (chiSquaredMeasure 1)) (24 / 25) < 6 := by
    rw [hq_eq]; exact quantile_chiSquaredMeasure_one_lt_six
  have hq_pos : 0 < genInvCdf (cdf (chiSquaredMeasure 1)) (24 / 25) :=
    (by norm_num : (0 : ℝ) < 2).trans hq_gt2
  have hcdf_le1 : huberParetoCdf (cdf (chiSquaredMeasure 1)) 2 (24 / 25) (1 / 2) 18 ≤ 1 :=
    (isCdf_huberParetoCdf (isCdf_cdf _) continuous_cdf_chiSquaredMeasure_one
      zero_lt_two hα hq_pos hε).le_one 18
  have hsqrt_pi_gt_one : 1 < √π := by
    calc
      (1 : ℝ) = √(1 ^ 2) := (Real.sqrt_sq zero_le_one).symm
      _ < √π := Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.two_le_pi])
  have hexp9_gt : (19 : ℝ) ^ 3 < Real.exp 9 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (19 : ℝ) < Real.exp 1 ^ 3 :=
      (by norm_num : (19 : ℝ) < (2.7 : ℝ) ^ 3).trans
        (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num))
    have h9 : (19 : ℝ) ^ 3 < (Real.exp 1 ^ 3) ^ 3 :=
      pow_lt_pow_left₀ h3 (by norm_num) (by norm_num)
    have heq : Real.exp 9 = (Real.exp 1 ^ 3) ^ 3 := by
      rw [← pow_mul, ← Real.exp_nat_mul]; norm_num
    linarith
  have hexp_neg9_lt : Real.exp (-9) < 1 / 6859 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [hexp9_gt])
  have herfc3 : TauCeti.Real.erfc 3 < 1 / 6859 := by
    have hup := erfc_lt_mills_upper (x := 3) (by norm_num)
    have hpi_inv : 12 / (37 * √π) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hnum : (4 / √π) * Real.exp (-3 ^ 2) * 3 / (4 * 3 ^ 2 + 1) =
        (12 / (37 * √π)) * Real.exp (-9) := by
      rw [show (-3 ^ 2 : ℝ) = -9 by norm_num]; ring
    rw [hnum] at hup
    have hmul : (12 / (37 * √π)) * Real.exp (-9) < 1 * (1 / 6859 : ℝ) :=
      mul_lt_mul hpi_inv hexp_neg9_lt.le (Real.exp_pos _) zero_le_one
    linarith
  have hcdf18 : 1 - 1 / 6859 < cdf (chiSquaredMeasure 1) 18 := by
    rw [cdf_chiSquaredMeasure_one_eq_one_sub_erfc (by norm_num),
      show (18 : ℝ) / 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hpow_gt : 1 / 81 < (genInvCdf (cdf (chiSquaredMeasure 1)) (24 / 25) / 18) ^ 2 := by
    have hdiv : (2 / 18 : ℝ) < genInvCdf (cdf (chiSquaredMeasure 1)) (24 / 25) / 18 := by linarith
    have hsq := pow_lt_pow_left₀ hdiv (by norm_num) (by decide : 2 ≠ 0)
    norm_num at hsq ⊢
    exact hsq
  have hgt_one :
      1 < cdf (chiSquaredMeasure 1) 18 +
        (1 / 2 : ℝ) * (1 - 24 / 25) *
          (genInvCdf (cdf (chiSquaredMeasure 1)) (24 / 25) / 18) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  refine ⟨isCdf_cdf _, continuous_cdf_chiSquaredMeasure_one, hF₀_zero, by linarith,
    hcdf_le1, hgt_one, by linarith⟩

end ChiSquaredOne

end Papers.arxiv_2212_12419
