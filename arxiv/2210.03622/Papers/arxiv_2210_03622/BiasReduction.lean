/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Lambardi di San Miniato,
   "Bias-reduced estimation of mean absolute deviation around the median", arXiv:2210.03622
   (v1), https://arxiv.org/abs/2210.03622, DOI: https://doi.org/10.2139/ssrn.4308385. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Estimation.QuantileRegression.MedianAsymptotics
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2210_03622.AbstractAsymptotics
public import Papers.arxiv_2210_03622.Defs
public import Papers.arxiv_2210_03622.Errata
public import Papers.arxiv_2210_03622.ZStat
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Statistics.Estimation.QuantileRegression.ConvexArgminLimit
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# End-to-End Linear-Model MAD Bias Reduction and Asymptotic Normality

This module combines Koenker's (2005) median-regression asymptotics (`MedianAsymptotics.lean`),
the Section 2 algebraic and stochastic derivations (`AbstractAsymptotics.lean`), the repaired
Vitali/variance lemmas (`Errata.lean`), and the standardized $Z$-statistic central limit theorem
(`ZStat.lean`) into end-to-end linear-model theorems for Michele Lambardi di San Miniato,
*"Bias-reduced estimation of mean absolute deviation around the median"* (`arXiv:2210.03622v1`),
under standard Lean axioms with zero external Bahadur–Kiefer or LAN assumptions.

## Main declarations

- `Papers.«arxiv-2210.03622».half_mul_madCriterion_sub_oracleMad_eq_medianLanObj` and
  `Papers.«arxiv-2210.03622».half_mul_pluginMad_sub_oracleMad_eq_medianLanObj`: exact algebraic
  bridge between $\frac{n}{2}(\gamma(b) - \bar{\gamma})$ and `Statistics.medianLanObj`.
- `Papers.«arxiv-2210.03622».pluginMad_div_gamma_location_scale`: location-scale invariance of
  $\hat{\gamma}/\gamma$, $\bar{\gamma}/\gamma$, and `madZStat` (`main.tex:151`).
- `Papers.«arxiv-2210.03622».linearModel_lan_at_tight`: LAN expansion for any
  $\sqrt{n}$-consistent estimator sequence $b_n = \beta + O_p(n^{-1/2})$ (`main.tex:120-123, 147`).
- `Papers.«arxiv-2210.03622».linearModel_oracleMad_consistent` and
  `Papers.«arxiv-2210.03622».linearModel_pluginMad_consistent`: weak consistency of $\bar{\gamma}$
  and $\hat{\gamma}$ for $\gamma$.
- `Papers.«arxiv-2210.03622».scaledScoreQuadForm`,
  `Papers.«arxiv-2210.03622».linearModel_eq_koenker`,
  `Papers.«arxiv-2210.03622».linearModel_scaled_quadForm_tendstoInDistribution_chiSquared`,
  `Papers.«arxiv-2210.03622».linearModel_integral_scaled_quadForm_tendsto`, and
  `Papers.«arxiv-2210.03622».linearModel_eq_degfreed`: end-to-end Equations (3) and (4) and
  asymptotic $\chi^2_p$ law and expectation limit of the scaled quadratic form.
- `Papers.«arxiv-2210.03622».linearModel_eq_leadbias` and
  `Papers.«arxiv-2210.03622».linearModel_biasReducedMad_expectation_bias_reduced`: end-to-end
  Equation (5) and first-order expectation bias elimination of $\tilde{\gamma}$.
- `Papers.«arxiv-2210.03622».linearModel_biasReducedMad_sub_oracleMad_expansion`,
  `Papers.«arxiv-2210.03622».linearModel_empiricalBiasReducedMad_sub_biasReducedMad`, and
  `Papers.«arxiv-2210.03622».linearModel_empiricalBiasReducedMad_sub_oracleMad_expansion`:
  end-to-end $o_p(n^{-1})$ expansions for $\tilde{\gamma}$ and $\check{\gamma}$.
- `Papers.«arxiv-2210.03622».linearModel_madZStat_pluginMad_tendstoInDistribution`,
  `Papers.«arxiv-2210.03622».linearModel_madZStat_biasReducedMad_tendstoInDistribution`, and
  `Papers.«arxiv-2210.03622».linearModel_madZStat_empiricalBiasReducedMad_tendstoInDistribution`:
  end-to-end asymptotic $\mathcal{N}(0, 1)$ normality of the $Z$-statistics for $\hat{\gamma}$,
  $\tilde{\gamma}$, and $\check{\gamma}$.
-/

public section

namespace Papers.arxiv_2210_03622

open scoped Real InnerProductSpace NNReal ENNReal Topology
open Filter MeasureTheory ProbabilityTheory PaperLib

/-! ### Private helper lemmas -/

private lemma matrix_inv_smul_posDef {p : ℕ} {c : ℝ} (hc : c ≠ 0)
    (A : Matrix (Fin p) (Fin p) ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hdet : A.det = 0
  · have hcdet : (c • A).det = 0 := by rw [Matrix.det_smul, hdet, mul_zero]
    rw [Matrix.inv_def, Matrix.inv_def, hdet, hcdet, Ring.inverse_zero, zero_smul, zero_smul,
      smul_zero]
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)]

private lemma isTightInProb_scaled_quadForm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {ε : ℕ → Ω → ℝ}
    {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 : ℝ}
    (hγ : 0 < γ) (hf0 : 0 < f0)
    (hε : ∀ i, Measurable (ε i)) (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀)) :
    IsTightInProb P (fun n ω ↦
      (4 * f0 / γ) * ⟪Statistics.medianScore n x ε ω,
        (((f0 / γ) • D₀)⁻¹).toEuclideanLin (Statistics.medianScore n x ε ω)⟫_ℝ) := by
  have hmed_all : ∀ i, P.real {ω | ε i ω ≤ 0} = 1 / 2 := fun i ↦ by
    have hmap : P.real {ω | ε i ω ≤ 0} = P.real {ω | ε 0 ω ≤ 0} := by
      rw [Measure.real, Measure.real]
      have h1 : P {ω | ε i ω ≤ 0} = (P.map (ε i)) (Set.Iic 0) :=
        (Measure.map_apply (hε i) measurableSet_Iic).symm
      have h0 : P {ω | ε 0 ω ≤ 0} = (P.map (ε 0)) (Set.Iic 0) :=
        (Measure.map_apply (hε 0) measurableSet_Iic).symm
      rw [h1, h0, (hident i).map_eq]
    rw [hmap, hmed]
  have hW_tight := Statistics.isTight_medianScore hε hindep hmed_all hD₀
  set L := (((f0 / γ) • D₀)⁻¹).toEuclideanLin.toContinuousLinearMap
  set C : ℝ := (4 * f0 / γ) * ‖L‖
  rw [isTightInProb_def]
  intro η hη
  obtain ⟨M, hM_pos, hM⟩ := hW_tight η hη
  refine ⟨C * M ^ 2 + 1, by positivity, ?_⟩
  filter_upwards [hM] with n hn
  refine (measureReal_mono fun ω hω ↦ ?_).trans hn
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  by_contra hle
  push Not at hle
  have hinner : |⟪Statistics.medianScore n x ε ω, L (Statistics.medianScore n x ε ω)⟫_ℝ| ≤
      ‖L‖ * ‖Statistics.medianScore n x ε ω‖ ^ 2 := by
    calc |⟪Statistics.medianScore n x ε ω, L (Statistics.medianScore n x ε ω)⟫_ℝ|
        ≤ ‖Statistics.medianScore n x ε ω‖ * ‖L (Statistics.medianScore n x ε ω)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖Statistics.medianScore n x ε ω‖ * (‖L‖ * ‖Statistics.medianScore n x ε ω‖) :=
          mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)
      _ = ‖L‖ * ‖Statistics.medianScore n x ε ω‖ ^ 2 := by ring
  have hsq : ‖Statistics.medianScore n x ε ω‖ ^ 2 ≤ M ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (Statistics.medianScore n x ε ω)]) hle
  have hbound : |(4 * f0 / γ) * ⟪Statistics.medianScore n x ε ω,
      (((f0 / γ) • D₀)⁻¹).toEuclideanLin (Statistics.medianScore n x ε ω)⟫_ℝ| ≤
      C * M ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * f0 / γ)]
    calc (4 * f0 / γ) * |⟪Statistics.medianScore n x ε ω, L (Statistics.medianScore n x ε ω)⟫_ℝ|
        ≤ (4 * f0 / γ) * (‖L‖ * ‖Statistics.medianScore n x ε ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ ≤ (4 * f0 / γ) * (‖L‖ * M ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (norm_nonneg L)) (by positivity)
      _ = C * M ^ 2 := by ring
  linarith

private lemma measurable_pluginMad {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (n : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p)) (γ : ℝ)
    {ε : ℕ → Ω → ℝ} {βHat : Ω → EuclideanSpace ℝ (Fin p)}
    (hε : ∀ i, Measurable (ε i)) (hβHat : Measurable βHat) :
    Measurable (pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') βHat) := by
  have hfun : pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') βHat =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat ω⟫_ℝ| := by
    ext ω; rw [pluginMad_def, madCriterion_def]
  rw [hfun]
  refine (Finset.measurable_sum _ fun i _ ↦ ?_).const_mul _
  have h1 : Measurable (fun ω ↦ ⟪x i, β⟫_ℝ + γ * ε i ω) :=
    measurable_const.add ((hε i).const_mul γ)
  have h2 : Measurable (fun ω ↦ ⟪x i, βHat ω⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable.comp hβHat
  exact continuous_abs.measurable.comp (h1.sub h2)

private lemma integrable_scaled_quadForm
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    (n : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin p)) (A : Matrix (Fin p) (Fin p) ℝ) (c : ℝ)
    {ε : ℕ → Ω → ℝ} (hε : ∀ i, Measurable (ε i)) :
    Integrable (fun ω ↦ c * ⟪Statistics.medianScore n x ε ω,
      A.toEuclideanLin (Statistics.medianScore n x ε ω)⟫_ℝ) P := by
  set L := A.toEuclideanLin.toContinuousLinearMap
  have hmeas : Measurable (fun ω ↦ c * ⟪Statistics.medianScore n x ε ω,
      A.toEuclideanLin (Statistics.medianScore n x ε ω)⟫_ℝ) := by
    have hW := Statistics.measurable_medianScore n x hε
    have hq : Continuous (fun w : EuclideanSpace ℝ (Fin p) ↦ c * ⟪w, L w⟫_ℝ) :=
      continuous_const.mul (continuous_id.inner L.continuous)
    exact hq.measurable.comp hW
  set B : ℝ := (Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) * ‖x i‖
  have hW_bound : ∀ ω, ‖Statistics.medianScore n x ε ω‖ ≤ B := fun ω ↦ by
    rw [Statistics.medianScore_def, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |(1 / 2 : ℝ) - (if ε i ω ≤ 0 then (1 : ℝ) else 0)| = 1 / 2 := by
      split_ifs <;> norm_num
    rw [habs]
  refine Integrable.of_bound hmeas.aestronglyMeasurable (|c| * ‖L‖ * B ^ 2)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hinner : |⟪Statistics.medianScore n x ε ω, L (Statistics.medianScore n x ε ω)⟫_ℝ| ≤
      ‖L‖ * ‖Statistics.medianScore n x ε ω‖ ^ 2 := by
    calc |⟪Statistics.medianScore n x ε ω, L (Statistics.medianScore n x ε ω)⟫_ℝ|
        ≤ ‖Statistics.medianScore n x ε ω‖ * ‖L (Statistics.medianScore n x ε ω)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖Statistics.medianScore n x ε ω‖ * (‖L‖ * ‖Statistics.medianScore n x ε ω‖) :=
          mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)
      _ = ‖L‖ * ‖Statistics.medianScore n x ε ω‖ ^ 2 := by ring
  have hB_nonneg : 0 ≤ B := by positivity
  have hsq : ‖Statistics.medianScore n x ε ω‖ ^ 2 ≤ B ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (Statistics.medianScore n x ε ω)]) (hW_bound ω)
  calc |c| * |⟪Statistics.medianScore n x ε ω, L (Statistics.medianScore n x ε ω)⟫_ℝ|
      ≤ |c| * (‖L‖ * ‖Statistics.medianScore n x ε ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hinner (abs_nonneg c)
    _ ≤ |c| * (‖L‖ * B ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (norm_nonneg L)) (abs_nonneg c)
    _ = |c| * ‖L‖ * B ^ 2 := by ring

/-! ### Part 1: Algebraic LAN Bridge and Location-Scale Invariance -/

/-- Exact algebraic identity linking the scaled difference `(n / 2) * (γ(b) - γ̄)` to the
local asymptotic normality objective `Statistics.medianLanObj` at `δ = √n (b - β)`. -/
theorem half_mul_madCriterion_sub_oracleMad_eq_medianLanObj
    {Ω : Type*} {p n : ℕ} (hn : n ≠ 0)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p)) (γ : ℝ)
    (ε : ℕ → Ω → ℝ) (b : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    let Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
    ((n : ℝ) / 2) * (madCriterion n x Y b ω - oracleMad n x Y β ω) =
      Statistics.medianLanObj n x γ ε (Real.sqrt (n : ℝ) • (b - β)) ω := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  dsimp only
  rw [oracleMad_def, madCriterion_def, madCriterion_def, Statistics.medianLanObj_def]
  rw [← mul_sub, ← mul_assoc]
  have hcoeff : ((n : ℝ) / 2) * (n : ℝ)⁻¹ = (1 / 2 : ℝ) := by
    field_simp [hn_pos.ne']
  rw [hcoeff, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (⟪x i, β⟫_ℝ + γ * ε i ω) - ⟪x i, b⟫_ℝ =
      γ * ε i ω - ⟪x i, (Real.sqrt (n : ℝ))⁻¹ • (Real.sqrt (n : ℝ) • (b - β))⟫_ℝ := by
    rw [smul_smul, inv_mul_cancel₀ hsq_ne, one_smul, inner_sub_right]
    ring
  have h2 : (⟪x i, β⟫_ℝ + γ * ε i ω) - ⟪x i, β⟫_ℝ = γ * ε i ω := by ring
  rw [h1, h2]

/-- Specialization of `half_mul_madCriterion_sub_oracleMad_eq_medianLanObj` to the plug-in
estimator `γ̂ = γ(βHat)`. -/
theorem half_mul_pluginMad_sub_oracleMad_eq_medianLanObj
    {Ω : Type*} {p n : ℕ} (hn : n ≠ 0)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p)) (γ : ℝ)
    (ε : ℕ → Ω → ℝ) (βHat : Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    let Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
    ((n : ℝ) / 2) * (pluginMad n x Y βHat ω - oracleMad n x Y β ω) =
      Statistics.medianLanObj n x γ ε (Real.sqrt (n : ℝ) • (βHat ω - β)) ω := by
  dsimp only
  rw [pluginMad_def]
  exact half_mul_madCriterion_sub_oracleMad_eq_medianLanObj hn x β γ ε (βHat ω) ω

/-- Location-scale invariance of the median regression linear model (`main.tex:151`):
standardizing `u = γ⁻¹ (b - β)` reduces any `(β, γ)` with `γ > 0` to `(0, 1)` while preserving
`ℓ₁`-optimality, `γ̂ / γ`, `γ̄ / γ`, and `madZStat`. -/
theorem pluginMad_div_gamma_location_scale
    {Ω : Type*} {p : ℕ} (n : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p))
    {γ : ℝ} (hγ : 0 < γ) (v : ℝ) (ε : ℕ → Ω → ℝ)
    (βHat : Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    let Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
    let Y₀ : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, (0 : EuclideanSpace ℝ (Fin p))⟫_ℝ + (1 : ℝ) * ε i ω'
    let uHat : Ω → EuclideanSpace ℝ (Fin p) := fun ω' ↦ γ⁻¹ • (βHat ω' - β)
    ((∀ b, madCriterion n x Y (βHat ω) ω ≤ madCriterion n x Y b ω) ↔
        (∀ u, madCriterion n x Y₀ (uHat ω) ω ≤ madCriterion n x Y₀ u ω)) ∧
      pluginMad n x Y βHat ω / γ = pluginMad n x Y₀ uHat ω ∧
      oracleMad n x Y β ω / γ = oracleMad n x Y₀ 0 ω ∧
      madZStat n γ v (pluginMad n x Y βHat ω) = madZStat n 1 v (pluginMad n x Y₀ uHat ω) := by
  dsimp only
  have hcrit : ∀ b : EuclideanSpace ℝ (Fin p),
      madCriterion n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') b ω =
        γ * madCriterion n x
          (fun i ω' ↦ ⟪x i, (0 : EuclideanSpace ℝ (Fin p))⟫_ℝ + (1 : ℝ) * ε i ω')
          (γ⁻¹ • (b - β)) ω := fun b ↦ by
    rw [madCriterion_def, madCriterion_def, ← mul_assoc, mul_comm γ (n : ℝ)⁻¹, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_zero_right, zero_add, one_mul, inner_smul_right, inner_sub_right]
    have hEq : ⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, b⟫_ℝ =
        γ * (ε i ω - γ⁻¹ * (⟪x i, b⟫_ℝ - ⟪x i, β⟫_ℝ)) := by
      field_simp [hγ.ne']
      ring
    rw [hEq, abs_mul, abs_of_pos hγ]
  have hplug : pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') βHat ω / γ =
      pluginMad n x (fun i ω' ↦ ⟪x i, (0 : EuclideanSpace ℝ (Fin p))⟫_ℝ + (1 : ℝ) * ε i ω')
        (fun ω' ↦ γ⁻¹ • (βHat ω' - β)) ω := by
    rw [pluginMad_def, pluginMad_def, hcrit (βHat ω), mul_div_cancel_left₀ _ hγ.ne']
  have horac : oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω / γ =
      oracleMad n x (fun i ω' ↦ ⟪x i, (0 : EuclideanSpace ℝ (Fin p))⟫_ℝ + (1 : ℝ) * ε i ω')
        0 ω := by
    rw [oracleMad_def, oracleMad_def, hcrit β, sub_self, smul_zero,
      mul_div_cancel_left₀ _ hγ.ne']
  refine ⟨?_, hplug, horac, ?_⟩
  · constructor
    · intro hmin u
      have hb := hmin (β + γ • u)
      rw [hcrit (βHat ω), hcrit (β + γ • u)] at hb
      have hsimpl : γ⁻¹ • (β + γ • u - β) = u := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
      rw [hsimpl] at hb
      exact le_of_mul_le_mul_left hb hγ
    · intro hmin b
      rw [hcrit (βHat ω), hcrit b]
      exact mul_le_mul_of_nonneg_left (hmin (γ⁻¹ • (b - β))) hγ.le
  · rw [madZStat_def, madZStat_def, hplug, div_one]

/-! ### Part 2: LAN at General Tight Estimators and Oracle Consistency -/

/-- Local asymptotic normality expansion (`main.tex:120-123, 146-147, 165`) evaluated at any
`√n`-consistent sequence `b_n = β + O_p(n^{-1/2})` (including non-minimizing estimators such as
OLS under symmetric errors). -/
theorem linearModel_lan_at_tight
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)}
    {ε : ℕ → Ω → ℝ} {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 : ℝ}
    {b : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ : 0 < γ)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (hb_tight : IsTightInProb P (fun n ω ↦ Real.sqrt (n : ℝ) • (b n ω - β))) :
    let Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
    IsLittleOInProb P 0 (fun n ω ↦
      ((n : ℝ) / 2) * (madCriterion n x Y (b n ω) ω - oracleMad n x Y β ω) -
        (-⟪Real.sqrt (n : ℝ) • (b n ω - β), Statistics.medianScore n x ε ω⟫_ℝ +
          (1 / 2 : ℝ) * ⟪Real.sqrt (n : ℝ) • (b n ω - β),
            ((f0 / γ) • D₀).toEuclideanLin (Real.sqrt (n : ℝ) • (b n ω - β))⟫_ℝ)) := by
  dsimp only
  rw [isLittleOInProb_def]
  intro η hη
  have hconv : ∀ n ω, ConvexOn ℝ Set.univ (fun δ ↦ Statistics.medianLanObj n x γ ε δ ω) :=
    fun n ω ↦ Statistics.convexOn_medianLanObj n x γ ε ω
  have hpt : ∀ δ, ∀ ε' : ℝ, 0 < ε' →
      Tendsto (fun n ↦ P.real {ω |
        ε' < |Statistics.medianLanObj n x γ ε δ ω -
          (-⟪δ, Statistics.medianScore n x ε ω⟫_ℝ +
            (1 / 2 : ℝ) * ⟪δ, ((f0 / γ) • D₀).toEuclideanLin δ⟫_ℝ)|})
        atTop (𝓝 0) :=
    fun δ ↦ Statistics.medianLanObj_tendstoInMeasure_pointwise
      hγ hε hindep hident hf0_deriv hD₀ hNoether δ
  have hlan := Statistics.convex_lan_eval_at_tight
    (Z := fun n ω δ ↦ Statistics.medianLanObj n x γ ε δ ω)
    (W := fun n ω ↦ Statistics.medianScore n x ε ω)
    (A := (f0 / γ) • D₀)
    (θ := fun n ω ↦ Real.sqrt (n : ℝ) • (b n ω - β))
    hconv hpt (by rwa [isTightInProb_def] at hb_tight) hη
  refine hlan.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Real.rpow_zero, div_one]
  rw [half_mul_madCriterion_sub_oracleMad_eq_medianLanObj hn0 x β γ ε (b n ω) ω]

/-- Specialization of `linearModel_lan_at_tight` to deterministic local perturbations
`b_n = β + n^{-1/2} δ` (`main.tex:120-123`). -/
theorem linearModel_lan_at_local
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)}
    {ε : ℕ → Ω → ℝ} {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 : ℝ}
    (hγ : 0 < γ)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (δ : EuclideanSpace ℝ (Fin p)) :
    let Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
    let b : ℕ → EuclideanSpace ℝ (Fin p) := fun n ↦ β + (Real.sqrt (n : ℝ))⁻¹ • δ
    IsLittleOInProb P 0 (fun n ω ↦
      ((n : ℝ) / 2) * (madCriterion n x Y (b n) ω - oracleMad n x Y β ω) -
        (-⟪δ, Statistics.medianScore n x ε ω⟫_ℝ +
          (1 / 2 : ℝ) * ⟪δ, ((f0 / γ) • D₀).toEuclideanLin δ⟫_ℝ)) := by
  dsimp only
  rw [isLittleOInProb_def]
  intro η hη
  have hpt := Statistics.medianLanObj_tendstoInMeasure_pointwise
    hγ hε hindep hident hf0_deriv hD₀ hNoether δ η hη
  refine hpt.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))
  have hδ : Real.sqrt (n : ℝ) • ((β + (Real.sqrt (n : ℝ))⁻¹ • δ) - β) = δ := by
    rw [add_sub_cancel_left, smul_inv_smul₀ hsq_pos.ne']
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Real.rpow_zero, div_one]
  rw [half_mul_madCriterion_sub_oracleMad_eq_medianLanObj hn0 x β γ ε
    (β + (Real.sqrt (n : ℝ))⁻¹ • δ) ω, hδ]

/-- Weak consistency of the oracle MAD estimator `γ̄_n = γ(β)` for `γ`: under finite second moment
of `|ε_0|`, `γ̄_n - γ = o_p(1)`. -/
theorem linearModel_oracleMad_consistent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (β : EuclideanSpace ℝ (Fin p))
    {γ : ℝ} (hγ : 0 ≤ γ) {ε : ℕ → Ω → ℝ}
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmean : ∫ ω, |ε 0 ω| ∂P = 1)
    (hmem2 : MemLp (fun ω ↦ |ε 0 ω|) 2 P) :
    let Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
    IsLittleOInProb P 0 (fun n ω ↦ oracleMad n x Y β ω - γ) := by
  dsimp only
  rw [isLittleOInProb_def]
  intro η hη
  have hmem1_abs0 : Integrable (fun ω ↦ |ε 0 ω|) P :=
    memLp_one_iff_integrable.mp (hmem2.mono_exponent (by norm_num))
  have hint0 : Integrable (ε 0) P :=
    (integrable_norm_iff (hε 0).aestronglyMeasurable).mp hmem1_abs0
  have hint_all : ∀ i, Integrable (ε i) P := fun i ↦
    ((hident i).integrable_iff).mpr hint0
  have habs_all : ∀ i, ∫ ω, |ε i ω| ∂P = 1 := fun i ↦ by
    have hcomp := (hident i).comp continuous_abs.measurable
    change ∫ ω, (abs ∘ ε i) ω ∂P = 1
    rw [hcomp.integral_eq]
    exact hmean
  have hbound_lim : Tendsto (fun n : ℕ ↦
      (γ ^ 2 * variance (fun ω ↦ |ε 0 ω|) P / (n : ℝ)) / η ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun n : ℕ ↦ (γ ^ 2 * variance (fun ω ↦ |ε 0 ω|) P / η ^ 2) * (n : ℝ)⁻¹)
        atTop (𝓝 0) := by
      simpa using hinv.const_mul (γ ^ 2 * variance (fun ω ↦ |ε 0 ω|) P / η ^ 2)
    refine hmul.congr fun n ↦ ?_
    ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbound_lim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  set G : Ω → ℝ := oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β
  have hG_eq : G = fun ω ↦ γ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |ε i ω|) := by
    ext ω; exact oracleMad_eq_linearModel n x β hγ ε ω
  have hG_mem2 : MemLp G 2 P := by
    rw [hG_eq]
    have hsum : ∀ s : Finset ℕ, MemLp (fun ω ↦ ∑ i ∈ s, |ε i ω|) 2 P := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a s' ha ih
        have hcomp := (hident a).comp continuous_abs.measurable
        have ha_mem : MemLp (fun ω ↦ |ε a ω|) 2 P := (hcomp.memLp_iff (p := 2)).mpr hmem2
        have hfun : (fun ω ↦ ∑ i ∈ insert a s', |ε i ω|) =
            fun ω ↦ |ε a ω| + ∑ i ∈ s', |ε i ω| := by
          ext ω; exact Finset.sum_insert ha
        rw [hfun]
        exact ha_mem.add ih
    exact ((hsum (Finset.range n)).const_mul (n : ℝ)⁻¹).const_mul γ
  have hG_mean : ∫ ω, G ω ∂P = γ :=
    integral_oracleMad hn0 x β hγ (fun i _ ↦ hint_all i) (fun i _ ↦ habs_all i)
  have hG_var : variance G P = γ ^ 2 * variance (fun ω ↦ |ε 0 ω|) P / (n : ℝ) :=
    variance_oracleMad_eq hn0 x β hγ hindep (fun i _ ↦ hident i) hmem2
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hG_mem2 hη
  have hreal : P.real {ω | η ≤ |G ω - ∫ ω', G ω' ∂P|} ≤ variance G P / η ^ 2 := by
    have hfin : ENNReal.ofReal (variance G P / η ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hto := ENNReal.toReal_mono hfin hcheb
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg η))] at hto
    simpa [Measure.real] using hto
  have hmono : P.real {ω | η < |(G ω - γ) / (n : ℝ) ^ (0 : ℝ)|} ≤
      P.real {ω | η ≤ |G ω - ∫ ω', G ω' ∂P|} := by
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.rpow_zero, div_one, hG_mean] at hω ⊢
    exact hω.le
  exact hmono.trans (by rwa [hG_var] at hreal)

/-! ### Part 3: End-to-End Equations (3), (4), (5) and Chi-Squared Limit -/

/-- End-to-end linear-model Equation (3) (`eq:koenker`, `main.tex:128`): deriving
`γ̂_n - γ̄_n = -n⁻¹ W_nᵀ D₁⁻¹ W_n + o_p(n⁻¹)` directly from the linear-model assumptions via
`Statistics.koenker_median_bahadur_kiefer` and `Statistics.koenker_median_lan_at_argmin`. -/
theorem linearModel_eq_koenker
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)}
    {ε : ℕ → Ω → ℝ} {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 : ℝ}
    {βHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ : 0 < γ) (hf0 : 0 < f0) (hD₀_pos : D₀.PosDef)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2)
    (hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (hmin : ∀ n ω b,
      ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
        ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, b⟫_ℝ|) :
    let Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
    IsLittleOInProb P (-1) (fun n ω ↦
      (pluginMad n x Y (βHat n) ω - oracleMad n x Y β ω) +
        (n : ℝ)⁻¹ * ⟪Statistics.medianScore n x ε ω,
          (((f0 / γ) • D₀)⁻¹).toEuclideanLin (Statistics.medianScore n x ε ω)⟫_ℝ) := by
  dsimp only
  have hD₁ : ((f0 / γ) • D₀).PosDef := hD₀_pos.smul (div_pos hf0 hγ)
  have hbk := Statistics.koenker_median_bahadur_kiefer
    hγ hf0 hD₀_pos hε hindep hident hmed hf0_deriv hD₀ hNoether hmin
  have hlan0 := Statistics.koenker_median_lan_at_argmin
    hγ hf0 hD₀_pos hε hindep hident hmed hf0_deriv hD₀ hNoether hmin
  have hlan : IsLittleOInProb P 0 (fun n ω ↦
      ((n : ℝ) / 2) * (pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat n) ω -
          oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω) -
        (-⟪Real.sqrt (n : ℝ) • (βHat n ω - β), Statistics.medianScore n x ε ω⟫_ℝ +
          (1 / 2) * ⟪Real.sqrt (n : ℝ) • (βHat n ω - β),
            ((f0 / γ) • D₀).toEuclideanLin (Real.sqrt (n : ℝ) • (βHat n ω - β))⟫_ℝ)) := by
    rw [isLittleOInProb_def]
    intro η hη
    refine (hlan0 η hη).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, Real.rpow_zero, div_one]
    rw [half_mul_pluginMad_sub_oracleMad_eq_medianLanObj hn0 x β γ ε (βHat n) ω]
  exact eq_koenker_of_bahadur_lan hD₁ hbk hlan

/-- The rescaled median-score quadratic form `Q_n = (4 f(0) / γ) ⟪W_n, ((f(0) / γ) D₀)⁻¹ W_n⟫`,
which is asymptotically `χ²_p`-distributed with expectation tending to `p`. -/
noncomputable def scaledScoreQuadForm {Ω : Type*} {p : ℕ} (n : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (ε : ℕ → Ω → ℝ)
    (D₀ : Matrix (Fin p) (Fin p) ℝ) (γ f0 : ℝ) (ω : Ω) : ℝ :=
  (4 * f0 / γ) * ⟪Statistics.medianScore n x ε ω,
    (((f0 / γ) • D₀)⁻¹).toEuclideanLin (Statistics.medianScore n x ε ω)⟫_ℝ

/-- Unfolding lemma for `scaledScoreQuadForm`. -/
theorem scaledScoreQuadForm_def {Ω : Type*} {p : ℕ} (n : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin p)) (ε : ℕ → Ω → ℝ)
    (D₀ : Matrix (Fin p) (Fin p) ℝ) (γ f0 : ℝ) (ω : Ω) :
    scaledScoreQuadForm n x ε D₀ γ f0 ω =
      (4 * f0 / γ) * ⟪Statistics.medianScore n x ε ω,
        (((f0 / γ) • D₀)⁻¹).toEuclideanLin (Statistics.medianScore n x ε ω)⟫_ℝ := by rfl

/-- Asymptotic `χ²_p` distribution of the rescaled quadratic form
`Q_n = (4 f(0) / γ) ⟪W_n, D₁⁻¹ W_n⟫` (`main.tex:131-133`). -/
theorem linearModel_scaled_quadForm_tendstoInDistribution_chiSquared
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {ε : ℕ → Ω → ℝ}
    {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 : ℝ} {χ : Ω' → ℝ}
    (hγ : 0 < γ) (hf0 : 0 < f0) (hD₀_pos : D₀.PosDef)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (hχ : HasLaw χ (TauCeti.Probability.chiSquaredMeasure p) P') :
    TendstoInDistribution (fun n ω ↦ scaledScoreQuadForm n x ε D₀ γ f0 ω)
      atTop χ (fun _ ↦ P) P' := by
  set μW : Measure (EuclideanSpace ℝ (Fin p)) := multivariateGaussian 0 ((1 / 4 : ℝ) • D₀)
  have hW_law : HasLaw (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) μW μW :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hW_conv := Statistics.medianScore_tendstoInDistribution
    hD₀_pos.posSemidef hε hindep hident hmed hD₀ hNoether hW_law
  set q : EuclideanSpace ℝ (Fin p) → ℝ := fun w ↦
    (4 * f0 / γ) * ⟪w, (((f0 / γ) • D₀)⁻¹).toEuclideanLin w⟫_ℝ
  have hq_cont : Continuous q := by
    have hL : Continuous ((((f0 / γ) • D₀)⁻¹).toEuclideanLin) :=
      ((((f0 / γ) • D₀)⁻¹).toEuclideanLin).continuous_of_finiteDimensional
    exact continuous_const.mul (continuous_id.inner hL)
  have hq_conv : TendstoInDistribution (fun n ω ↦ q (Statistics.medianScore n x ε ω))
      atTop (q ∘ id) (fun _ ↦ P) μW :=
    hW_conv.continuous_comp (g := q) hq_cont
  have hq_law : HasLaw q (TauCeti.Probability.chiSquaredMeasure p) μW :=
    (hasLaw_chiSquared_scaled_quadForm hD₀_pos hγ hf0 hW_law).1
  have hmap_eq : μW.map q = P'.map χ := hq_law.map_eq.trans hχ.map_eq.symm
  change TendstoInDistribution (fun n ω ↦ q (Statistics.medianScore n x ε ω)) atTop χ (fun _ ↦ P) P'
  exact ⟨hq_conv.1, hχ.aemeasurable, by simpa [hmap_eq] using hq_conv.3⟩

/-- Convergence of the expectation of the rescaled quadratic form `Q_n` to `p`:
`E[Q_n] → p` as `n → ∞`. -/
theorem linearModel_integral_scaled_quadForm_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {ε : ℕ → Ω → ℝ}
    {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 : ℝ}
    (hγ : 0 < γ) (hf0 : 0 < f0) (hD₀_pos : D₀.PosDef)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, scaledScoreQuadForm n x ε D₀ γ f0 ω ∂P)
      atTop (𝓝 (p : ℝ)) := by
  have hmed_all : ∀ i, P.real {ω | ε i ω ≤ 0} = 1 / 2 := fun i ↦ by
    have hmap : P.real {ω | ε i ω ≤ 0} = P.real {ω | ε 0 ω ≤ 0} := by
      rw [Measure.real, Measure.real]
      have h1 : P {ω | ε i ω ≤ 0} = (P.map (ε i)) (Set.Iic 0) :=
        (Measure.map_apply (hε i) measurableSet_Iic).symm
      have h0 : P {ω | ε 0 ω ≤ 0} = (P.map (ε 0)) (Set.Iic 0) :=
        (Measure.map_apply (hε 0) measurableSet_Iic).symm
      rw [h1, h0, (hident i).map_eq]
    rw [hmap, hmed]
  have hf0γ_ne : f0 / γ ≠ 0 := (div_pos hf0 hγ).ne'
  have hinv : (((f0 / γ) • D₀)⁻¹) = (f0 / γ)⁻¹ • D₀⁻¹ := matrix_inv_smul_posDef hf0γ_ne D₀
  have htr_id : (D₀⁻¹ * D₀).trace = (p : ℝ) := by
    have hdet : IsUnit D₀.det := isUnit_iff_ne_zero.mpr hD₀_pos.det_pos.ne'
    rw [Matrix.nonsing_inv_mul D₀ hdet, Matrix.trace_one, Fintype.card_fin]
  have hcont : Continuous (fun M : Matrix (Fin p) (Fin p) ℝ ↦ (D₀⁻¹ * M).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    fun_prop
  have hlim : Tendsto (fun n : ℕ ↦ (D₀⁻¹ * ((n : ℝ)⁻¹ •
      ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)).trace)
      atTop (𝓝 (p : ℝ)) := by
    have hcomp := (hcont.tendsto D₀).comp hD₀
    rw [htr_id] at hcomp
    exact hcomp
  refine hlim.congr fun n ↦ ?_
  simp only [scaledScoreQuadForm]
  rw [integral_const_mul, Statistics.integral_quadForm_medianScore n x (((f0 / γ) • D₀)⁻¹)
    hε hindep hmed_all, hinv, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  field_simp [hγ.ne', hf0.ne']

/-- End-to-end linear-model Equation (4) (`eq:degfreed`, `main.tex:133`):
`γ̂_n - γ̄_n = -γ (Q_n / n) / (4 f(0)) + o_p(n⁻¹)` where `Q_n` is asymptotically `χ²_p`. -/
theorem linearModel_eq_degfreed
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)}
    {ε : ℕ → Ω → ℝ} {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 : ℝ}
    {βHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ : 0 < γ) (hf0 : 0 < f0) (hD₀_pos : D₀.PosDef)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2)
    (hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (hmin : ∀ n ω b,
      ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
        ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, b⟫_ℝ|) :
    let Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
    IsLittleOInProb P (-1) (fun n ω ↦
      (pluginMad n x Y (βHat n) ω - oracleMad n x Y β ω) +
        γ * ((scaledScoreQuadForm n x ε D₀ γ f0 ω / (n : ℝ)) / (4 * f0))) :=
  eq_degfreed_of_eq_koenker D₀ hγ hf0 (linearModel_eq_koenker
    hγ hf0 hD₀_pos hε hindep hident hmed hf0_deriv hD₀ hNoether hmin)

/-- End-to-end linear-model Equation (5) (`eq:leadbias`, `main.tex:137`):
under the repaired uniform integrability condition (Erratum 2),
`E[γ̂_n] = (1 - c_n) γ + o(n⁻¹)` with `c_n = (p / n) / (4 f(0))`. -/
theorem linearModel_eq_leadbias
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)}
    {ε : ℕ → Ω → ℝ} {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 : ℝ}
    {βHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ : 0 < γ) (hf0 : 0 < f0) (hD₀_pos : D₀.PosDef)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2)
    (hint0 : Integrable (ε 0) P)
    (hmean : ∫ ω, |ε 0 ω| ∂P = 1)
    (hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (hβHat_meas : ∀ n, Measurable (βHat n))
    (hmin : ∀ n ω b,
      ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
        ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, b⟫_ℝ|)
    (hUI : UnifIntegrable (fun n ω ↦
      ((pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat n) ω -
          oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω) +
        γ * ((scaledScoreQuadForm n x ε D₀ γ f0 ω / (n : ℝ)) / (4 * f0))) /
          (n : ℝ) ^ (-1 : ℝ)) 1 P) :
    let Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
    IsLittleOReal (-1) (fun n ↦
      (∫ ω, pluginMad n x Y (βHat n) ω ∂P) - (1 - biasCorrection p n f0) * γ) := by
  dsimp only
  set Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
  have hint_all : ∀ i, Integrable (ε i) P := fun i ↦ ((hident i).integrable_iff).mpr hint0
  have habs_all : ∀ i, ∫ ω, |ε i ω| ∂P = 1 := fun i ↦ by
    have hcomp := (hident i).comp continuous_abs.measurable
    change ∫ ω, (abs ∘ ε i) ω ∂P = 1
    rw [hcomp.integral_eq]
    exact hmean
  have hγBar_unbiased : ∀ᶠ n in atTop, ∫ ω, oracleMad n x Y β ω ∂P = γ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact integral_oracleMad (Nat.one_le_iff_ne_zero.mp hn) x β hγ.le
      (fun i _ ↦ hint_all i) (fun i _ ↦ habs_all i)
  have hγBar_int : ∀ n, Integrable (oracleMad n x Y β) P := fun n ↦ by
    have hfun : oracleMad n x Y β = fun ω ↦ γ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |ε i ω|) := by
      ext ω; exact oracleMad_eq_linearModel n x β hγ.le ε ω
    rw [hfun]
    have hsum : ∀ s : Finset ℕ, Integrable (fun ω ↦ ∑ i ∈ s, |ε i ω|) P := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a s' ha ih
        have hfun' : (fun ω ↦ ∑ i ∈ insert a s', |ε i ω|) =
            fun ω ↦ |ε a ω| + ∑ i ∈ s', |ε i ω| := by
          ext ω; exact Finset.sum_insert ha
        rw [hfun']
        exact (hint_all a).norm.add ih
    exact ((hsum (Finset.range n)).const_mul _).const_mul γ
  have hγHat_int : ∀ n, Integrable (pluginMad n x Y (βHat n)) P := fun n ↦ by
    refine (hγBar_int n).mono' (measurable_pluginMad n x β γ hε (hβHat_meas n)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, pluginMad_def, abs_of_nonneg (madCriterion_nonneg n x Y (βHat n ω) ω)]
    rw [← pluginMad_def]
    refine pluginMad_le_oracleMad n x Y β (βHat n) (fun ω' b ↦ ?_) ω
    rw [madCriterion_def, madCriterion_def]
    exact mul_le_mul_of_nonneg_left (hmin n ω' b) (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hQ_int : ∀ n, Integrable (fun ω ↦ scaledScoreQuadForm n x ε D₀ γ f0 ω) P := fun n ↦
    integrable_scaled_quadForm n x (((f0 / γ) • D₀)⁻¹) (4 * f0 / γ) hε
  have hQ_mean := linearModel_integral_scaled_quadForm_tendsto hγ hf0 hD₀_pos hε hindep hident
    hmed hD₀
  have hdeg := linearModel_eq_degfreed hγ hf0 hD₀_pos hε hindep hident hmed hf0_deriv hD₀
    hNoether hmin
  exact eq_leadbias_of_eq_degfreed hdeg hγBar_unbiased hQ_mean hγHat_int hγBar_int hQ_int hUI

/-- End-to-end first-order expectation bias elimination for the exact bias-reduced estimator
`γ̃_n = γ̂_n / (1 - c_n)` (`main.tex:139-140`): `E[γ̃_n] - γ = o(n⁻¹)`. -/
theorem linearModel_biasReducedMad_expectation_bias_reduced
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)}
    {ε : ℕ → Ω → ℝ} {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 : ℝ}
    {βHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ : 0 < γ) (hf0 : 0 < f0) (hD₀_pos : D₀.PosDef)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2)
    (hint0 : Integrable (ε 0) P)
    (hmean : ∫ ω, |ε 0 ω| ∂P = 1)
    (hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (hβHat_meas : ∀ n, Measurable (βHat n))
    (hmin : ∀ n ω b,
      ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
        ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, b⟫_ℝ|)
    (hUI : UnifIntegrable (fun n ω ↦
      ((pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat n) ω -
          oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω) +
        γ * ((scaledScoreQuadForm n x ε D₀ γ f0 ω / (n : ℝ)) / (4 * f0))) /
          (n : ℝ) ^ (-1 : ℝ)) 1 P) :
    let Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
    IsLittleOReal (-1) (fun n ↦
      (∫ ω, biasReducedMad p n f0 (pluginMad n x Y (βHat n) ω) ∂P) - γ) :=
  biasReducedMad_expectation_bias_reduced (linearModel_eq_leadbias hγ hf0 hD₀_pos hε hindep
    hident hmed hint0 hmean hf0_deriv hD₀ hNoether hβHat_meas hmin hUI)

/-! ### Part 4: Consistency, Stochastic Expansions, and End-to-End `Z`-Statistic Normality -/

/-- End-to-end `o_p(n^{-1/2})` equivalence between the plug-in and oracle MAD estimators
(`main.tex:111`): `γ̂_n - γ̄_n = o_p(n^{-1/2})`. -/
theorem linearModel_pluginMad_sub_oracleMad_o_p_neg_half
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)}
    {ε : ℕ → Ω → ℝ} {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 : ℝ}
    {βHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ : 0 < γ) (hf0 : 0 < f0) (hD₀_pos : D₀.PosDef)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2)
    (hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (hmin : ∀ n ω b,
      ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
        ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, b⟫_ℝ|) :
    let Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
    IsLittleOInProb P (-1 / 2) (fun n ω ↦ pluginMad n x Y (βHat n) ω - oracleMad n x Y β ω) := by
  dsimp only
  have hdeg := linearModel_eq_degfreed hγ hf0 hD₀_pos hε hindep hident hmed hf0_deriv hD₀
    hNoether hmin
  have hQ_tight : IsTightInProb P (fun n ω ↦ scaledScoreQuadForm n x ε D₀ γ f0 ω) :=
    isTightInProb_scaled_quadForm hγ hf0 hε hindep hident hmed hD₀
  refine isLittleOInProb_neg_half_of_tight_div_n (c := -(γ / (4 * f0))) hQ_tight ?_
  have hfun : (fun n ω ↦
        (pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat n) ω -
          oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω) -
        -(γ / (4 * f0)) * (scaledScoreQuadForm n x ε D₀ γ f0 ω / (n : ℝ))) =
      fun n ω ↦
        (pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat n) ω -
          oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω) +
        γ * ((scaledScoreQuadForm n x ε D₀ γ f0 ω / (n : ℝ)) / (4 * f0)) := by
    ext n ω; ring
  rwa [hfun]

/-- Weak consistency of the plug-in MAD estimator `γ̂_n` for `γ`: `γ̂_n - γ = o_p(1)`. -/
theorem linearModel_pluginMad_consistent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)}
    {ε : ℕ → Ω → ℝ} {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 : ℝ}
    {βHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ : 0 < γ) (hf0 : 0 < f0) (hD₀_pos : D₀.PosDef)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2)
    (hmean : ∫ ω, |ε 0 ω| ∂P = 1)
    (hmem2 : MemLp (fun ω ↦ |ε 0 ω|) 2 P)
    (hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (hmin : ∀ n ω b,
      ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
        ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, b⟫_ℝ|) :
    let Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
    IsLittleOInProb P 0 (fun n ω ↦ pluginMad n x Y (βHat n) ω - γ) := by
  dsimp only
  have hdiff_half := linearModel_pluginMad_sub_oracleMad_o_p_neg_half
    hγ hf0 hD₀_pos hε hindep hident hmed hf0_deriv hD₀ hNoether hmin
  have hdiff0 : IsLittleOInProb P 0 (fun n ω ↦
      pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat n) ω -
        oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω) := by
    rw [isLittleOInProb_def] at hdiff_half ⊢
    intro η hη
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hdiff_half η hη)
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.rpow_zero, div_one] at hω ⊢
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by simpa using Real.sqrt_le_sqrt hn1
    have hle : |pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat n) ω -
          oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω| ≤
        |(pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat n) ω -
          oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω) / (n : ℝ) ^ (-1 / 2 : ℝ)| := by
      rw [neg_div, Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow, div_inv_eq_mul,
        abs_mul, abs_of_pos (lt_of_lt_of_le one_pos hsq1)]
      exact le_mul_of_one_le_right (abs_nonneg _) hsq1
    exact lt_of_lt_of_le hω hle
  have horac := linearModel_oracleMad_consistent x β hγ.le hε hindep hident hmean hmem2
  have hsum := hdiff0.add horac
  have hfun : (fun n ω ↦
        (pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat n) ω -
          oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω) +
        (oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω - γ)) =
      fun n ω ↦ pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat n) ω - γ := by
    ext n ω; ring
  rwa [hfun] at hsum

/-- End-to-end `o_p(n⁻¹)` stochastic expansion of the exact bias-reduced estimator `γ̃_n` around
the oracle estimator `γ̄_n`. -/
theorem linearModel_biasReducedMad_sub_oracleMad_expansion
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)}
    {ε : ℕ → Ω → ℝ} {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 : ℝ}
    {βHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ : 0 < γ) (hf0 : 0 < f0) (hD₀_pos : D₀.PosDef)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2)
    (hmean : ∫ ω, |ε 0 ω| ∂P = 1)
    (hmem2 : MemLp (fun ω ↦ |ε 0 ω|) 2 P)
    (hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (hmin : ∀ n ω b,
      ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
        ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, b⟫_ℝ|) :
    let Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
    IsLittleOInProb P (-1) (fun n ω ↦
      (biasReducedMad p n f0 (pluginMad n x Y (βHat n) ω) - oracleMad n x Y β ω) -
        (γ / (4 * (n : ℝ) * f0)) * ((p : ℝ) - scaledScoreQuadForm n x ε D₀ γ f0 ω)) :=
  biasReducedMad_sub_oracleMad_expansion hf0
    (linearModel_eq_degfreed hγ hf0 hD₀_pos hε hindep hident hmed hf0_deriv hD₀ hNoether hmin)
    (linearModel_pluginMad_consistent hγ hf0 hD₀_pos hε hindep hident hmed hmean hmem2 hf0_deriv
      hD₀ hNoether hmin)

/-- End-to-end `o_p(n⁻¹)` equivalence between the empirical and exact bias-reduced MAD
estimators `γ̌_n` and `γ̃_n` when `f̂(0) = f(0) + o_p(1)` (`main.tex:142-143`). -/
theorem linearModel_empiricalBiasReducedMad_sub_biasReducedMad
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)}
    {ε : ℕ → Ω → ℝ} {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 : ℝ}
    {βHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {fHat0 : ℕ → Ω → ℝ}
    (hγ : 0 < γ) (hf0 : 0 < f0) (hD₀_pos : D₀.PosDef)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2)
    (hmean : ∫ ω, |ε 0 ω| ∂P = 1)
    (hmem2 : MemLp (fun ω ↦ |ε 0 ω|) 2 P)
    (hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (hmin : ∀ n ω b,
      ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
        ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, b⟫_ℝ|)
    (hfHat : IsLittleOInProb P 0 (fun n ω ↦ fHat0 n ω - f0)) :
    let Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
    IsLittleOInProb P (-1) (fun n ω ↦
      empiricalBiasReducedMad p n (fHat0 n ω) (pluginMad n x Y (βHat n) ω) -
        biasReducedMad p n f0 (pluginMad n x Y (βHat n) ω)) := by
  dsimp only
  have hcons := linearModel_pluginMad_consistent hγ hf0 hD₀_pos hε hindep hident hmed hmean hmem2
    hf0_deriv hD₀ hNoether hmin
  have htight : IsTightInProb P (fun n ω ↦
      pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat n) ω) := by
    rw [isTightInProb_def]
    intro η hη
    refine ⟨|γ| + 1, by positivity, ?_⟩
    have h1 := (isLittleOInProb_def P 0 _ ▸ hcons) 1 one_pos
    filter_upwards [(tendsto_order.mp h1).2 η hη] with n hn
    refine (measureReal_mono fun ω hω ↦ ?_).trans hn.le
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.rpow_zero, div_one] at hω ⊢
    have htri := abs_sub_abs_le_abs_sub
      (pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat n) ω) γ
    linarith
  exact empiricalBiasReducedMad_sub_biasReducedMad hf0 hfHat htight

/-- End-to-end `o_p(n⁻¹)` stochastic expansion of the empirical bias-reduced estimator `γ̌_n`
around the oracle estimator `γ̄_n`. -/
theorem linearModel_empiricalBiasReducedMad_sub_oracleMad_expansion
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)}
    {ε : ℕ → Ω → ℝ} {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 : ℝ}
    {βHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {fHat0 : ℕ → Ω → ℝ}
    (hγ : 0 < γ) (hf0 : 0 < f0) (hD₀_pos : D₀.PosDef)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2)
    (hmean : ∫ ω, |ε 0 ω| ∂P = 1)
    (hmem2 : MemLp (fun ω ↦ |ε 0 ω|) 2 P)
    (hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (hmin : ∀ n ω b,
      ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
        ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, b⟫_ℝ|)
    (hfHat : IsLittleOInProb P 0 (fun n ω ↦ fHat0 n ω - f0)) :
    let Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
    IsLittleOInProb P (-1) (fun n ω ↦
      (empiricalBiasReducedMad p n (fHat0 n ω) (pluginMad n x Y (βHat n) ω) -
        oracleMad n x Y β ω) -
        (γ / (4 * (n : ℝ) * f0)) * ((p : ℝ) - scaledScoreQuadForm n x ε D₀ γ f0 ω)) :=
  empiricalBiasReducedMad_sub_oracleMad_expansion hf0
    (linearModel_eq_degfreed hγ hf0 hD₀_pos hε hindep hident hmed hf0_deriv hD₀ hNoether hmin)
    (linearModel_pluginMad_consistent hγ hf0 hD₀_pos hε hindep hident hmed hmean hmem2 hf0_deriv
      hD₀ hNoether hmin)
    hfHat

/-- End-to-end asymptotic standard normality (`main.tex:111, 154`) of `madZStat` for the
plug-in MAD estimator `γ̂_n`. -/
theorem linearModel_madZStat_pluginMad_tendstoInDistribution
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)}
    {ε : ℕ → Ω → ℝ} {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 v : ℝ}
    {βHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {Z : Ω' → ℝ}
    (hγ : 0 < γ) (hf0 : 0 < f0) (hv : 0 < v) (hD₀_pos : D₀.PosDef)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2)
    (hmean : ∫ ω, |ε 0 ω| ∂P = 1)
    (hmem2 : MemLp (fun ω ↦ |ε 0 ω|) 2 P)
    (hvar : variance (fun ω ↦ |ε 0 ω|) P = v)
    (hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (hβHat_meas : ∀ n, Measurable (βHat n))
    (hmin : ∀ n ω b,
      ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
        ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, b⟫_ℝ|)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    let Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
    TendstoInDistribution (fun n ω ↦ madZStat n γ v (pluginMad n x Y (βHat n) ω))
      atTop Z (fun _ ↦ P) P' :=
  madZStat_of_degfreed_tendstoInDistribution hγ hv
    (madZStat_oracleMad_tendstoInDistribution x β hγ hv hε hindep hident hmean hmem2 hvar hZ)
    (isTightInProb_scaled_quadForm hγ hf0 hε hindep hident hmed hD₀)
    (fun n ↦ (measurable_pluginMad n x β γ hε (hβHat_meas n)).aemeasurable)
    (linearModel_eq_degfreed hγ hf0 hD₀_pos hε hindep hident hmed hf0_deriv hD₀ hNoether hmin)

/-- End-to-end asymptotic standard normality (`main.tex:154`) of `madZStat` for the exact
bias-reduced MAD estimator `γ̃_n`. -/
theorem linearModel_madZStat_biasReducedMad_tendstoInDistribution
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)}
    {ε : ℕ → Ω → ℝ} {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 v : ℝ}
    {βHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {Z : Ω' → ℝ}
    (hγ : 0 < γ) (hf0 : 0 < f0) (hv : 0 < v) (hD₀_pos : D₀.PosDef)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2)
    (hmean : ∫ ω, |ε 0 ω| ∂P = 1)
    (hmem2 : MemLp (fun ω ↦ |ε 0 ω|) 2 P)
    (hvar : variance (fun ω ↦ |ε 0 ω|) P = v)
    (hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (hβHat_meas : ∀ n, Measurable (βHat n))
    (hmin : ∀ n ω b,
      ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
        ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, b⟫_ℝ|)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    let Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
    TendstoInDistribution
      (fun n ω ↦ madZStat n γ v (biasReducedMad p n f0 (pluginMad n x Y (βHat n) ω)))
      atTop Z (fun _ ↦ P) P' :=
  madZStat_biasReducedMad_tendstoInDistribution_of_expansion hγ hv
    (madZStat_oracleMad_tendstoInDistribution x β hγ hv hε hindep hident hmean hmem2 hvar hZ)
    (isTightInProb_scaled_quadForm hγ hf0 hε hindep hident hmed hD₀)
    (fun n ↦ (measurable_pluginMad n x β γ hε (hβHat_meas n)).aemeasurable)
    (linearModel_biasReducedMad_sub_oracleMad_expansion hγ hf0 hD₀_pos hε hindep hident hmed
      hmean hmem2 hf0_deriv hD₀ hNoether hmin)

/-- End-to-end asymptotic standard normality (`main.tex:154`) of `madZStat` for the empirical
bias-reduced MAD estimator `γ̌_n`. -/
theorem linearModel_madZStat_empiricalBiasReducedMad_tendstoInDistribution
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)}
    {ε : ℕ → Ω → ℝ} {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 v : ℝ}
    {βHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {fHat0 : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hγ : 0 < γ) (hf0 : 0 < f0) (hv : 0 < v) (hD₀_pos : D₀.PosDef)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2)
    (hmean : ∫ ω, |ε 0 ω| ∂P = 1)
    (hmem2 : MemLp (fun ω ↦ |ε 0 ω|) 2 P)
    (hvar : variance (fun ω ↦ |ε 0 ω|) P = v)
    (hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (hβHat_meas : ∀ n, Measurable (βHat n))
    (hmin : ∀ n ω b,
      ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
        ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, b⟫_ℝ|)
    (hfHat_meas : ∀ n, Measurable (fHat0 n))
    (hfHat : IsLittleOInProb P 0 (fun n ω ↦ fHat0 n ω - f0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    let Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
    TendstoInDistribution
      (fun n ω ↦ madZStat n γ v
        (empiricalBiasReducedMad p n (fHat0 n ω) (pluginMad n x Y (βHat n) ω)))
      atTop Z (fun _ ↦ P) P' :=
  madZStat_empiricalBiasReducedMad_tendstoInDistribution_of_expansion hγ hv
    (madZStat_oracleMad_tendstoInDistribution x β hγ hv hε hindep hident hmean hmem2 hvar hZ)
    (isTightInProb_scaled_quadForm hγ hf0 hε hindep hident hmed hD₀)
    (fun n ↦ (measurable_pluginMad n x β γ hε (hβHat_meas n)).aemeasurable)
    (fun n ↦ (hfHat_meas n).aemeasurable)
    (linearModel_empiricalBiasReducedMad_sub_oracleMad_expansion hγ hf0 hD₀_pos hε hindep hident
      hmed hmean hmem2 hf0_deriv hD₀ hNoether hmin hfHat)

/-- Asymptotic variance equivalence (`main.tex:111`): under the linear median-regression model
and uniform integrability of `n (γ̂_n - γ̄_n)²`, both `n · Var(γ̂_n) → γ² v` and
`n · Var(γ̂_n / γ) → v` as `n → ∞`. -/
theorem linearModel_tendsto_mul_variance_pluginMad
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {β : EuclideanSpace ℝ (Fin p)}
    {ε : ℕ → Ω → ℝ} {D₀ : Matrix (Fin p) (Fin p) ℝ} {γ f0 v : ℝ}
    {βHat : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ : 0 < γ) (hf0 : 0 < f0) (hD₀_pos : D₀.PosDef)
    (hε : ∀ i, Measurable (ε i))
    (hindep : iIndepFun ε P)
    (hident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hmed : P.real {ω | ε 0 ω ≤ 0} = 1 / 2)
    (hint0 : Integrable (ε 0) P)
    (hmean : ∫ ω, |ε 0 ω| ∂P = 1)
    (hmem2 : MemLp (fun ω ↦ |ε 0 ω|) 2 P)
    (hvar : variance (fun ω ↦ |ε 0 ω|) P = v)
    (hf0_deriv : HasDerivAt (fun s : ℝ ↦ P.real {ω | ε 0 ω ≤ s}) f0 0)
    (hD₀ : Tendsto (fun n : ℕ ↦
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Matrix.vecMulVec (x i).ofLp (x i).ofLp)
      atTop (𝓝 D₀))
    (hNoether : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ i < n, ‖x i‖ / Real.sqrt (n : ℝ) ≤ η)
    (hβHat_meas : ∀ n, Measurable (βHat n))
    (hmin : ∀ n ω b,
      ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, βHat n ω⟫_ℝ| ≤
        ∑ i ∈ Finset.range n, |⟪x i, β⟫_ℝ + γ * ε i ω - ⟪x i, b⟫_ℝ|)
    (hUI_sq : UnifIntegrable (fun (n : ℕ) ω ↦
      (Real.sqrt (n : ℝ) *
        (pluginMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') (βHat n) ω -
          oracleMad n x (fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω') β ω)) ^ 2) 1 P) :
    let Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
    Tendsto (fun n : ℕ ↦ (n : ℝ) * variance (pluginMad n x Y (βHat n)) P)
        atTop (𝓝 (γ ^ 2 * v)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * variance (fun ω ↦ pluginMad n x Y (βHat n) ω / γ) P)
        atTop (𝓝 v) := by
  dsimp only
  set Y : ℕ → Ω → ℝ := fun i ω' ↦ ⟪x i, β⟫_ℝ + γ * ε i ω'
  set γBar : ℕ → Ω → ℝ := fun n ↦ oracleMad n x Y β
  set γHat : ℕ → Ω → ℝ := fun n ↦ pluginMad n x Y (βHat n)
  set U : ℕ → Ω → ℝ := fun n ω ↦ Real.sqrt (n : ℝ) * (γBar n ω - γ)
  set R : ℕ → Ω → ℝ := fun n ω ↦ Real.sqrt (n : ℝ) * (γHat n ω - γBar n ω)
  have hint_all : ∀ i, Integrable (ε i) P := fun i ↦ ((hident i).integrable_iff).mpr hint0
  have habs_all : ∀ i, ∫ ω, |ε i ω| ∂P = 1 := fun i ↦ by
    have hcomp := (hident i).comp continuous_abs.measurable
    simpa [Function.comp_def, hmean] using hcomp.integral_eq
  have hγBar_meas : ∀ n, Measurable (γBar n) := fun n ↦ by
    have hfun : γBar n = fun ω ↦ γ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |ε i ω|) := by
      ext ω; exact oracleMad_eq_linearModel n x β hγ.le ε ω
    rw [hfun]
    exact ((Finset.measurable_sum _ fun i _ ↦
      continuous_abs.measurable.comp (hε i)).const_mul _).const_mul γ
  have hγBar_mem2 : ∀ n, MemLp (γBar n) 2 P := fun n ↦ by
    have hfun : γBar n = fun ω ↦ γ * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, |ε i ω|) := by
      ext ω; exact oracleMad_eq_linearModel n x β hγ.le ε ω
    rw [hfun]
    have hsum : ∀ s : Finset ℕ, MemLp (fun ω ↦ ∑ i ∈ s, |ε i ω|) 2 P := by
      intro s
      refine Finset.induction_on s (by simp) fun a s' ha ih ↦ ?_
      have hcomp := (hident a).comp continuous_abs.measurable
      have ha_mem : MemLp (fun ω ↦ |ε a ω|) 2 P := (hcomp.memLp_iff (p := 2)).mpr hmem2
      have hfun' : (fun ω ↦ ∑ i ∈ insert a s', |ε i ω|) =
          fun ω ↦ |ε a ω| + ∑ i ∈ s', |ε i ω| := by
        ext ω; exact Finset.sum_insert ha
      rw [hfun']
      exact ha_mem.add ih
    exact ((hsum (Finset.range n)).const_mul (n : ℝ)⁻¹).const_mul γ
  have hγHat_mem2 : ∀ n, MemLp (γHat n) 2 P := fun n ↦ by
    refine (hγBar_mem2 n).mono'
      (measurable_pluginMad n x β γ hε (hβHat_meas n)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ γHat n ω := by
      dsimp only [γHat]
      rw [pluginMad_def]
      exact madCriterion_nonneg n x Y (βHat n ω) ω
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    refine pluginMad_le_oracleMad n x Y β (βHat n) (fun ω' b ↦ ?_) ω
    rw [madCriterion_def, madCriterion_def]
    exact mul_le_mul_of_nonneg_left (hmin n ω' b) (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hU_mem2 : ∀ n, MemLp (U n) 2 P := fun n ↦
    ((hγBar_mem2 n).sub (memLp_const γ)).const_mul _
  have hR_mem2 : ∀ n, MemLp (R n) 2 P := fun n ↦
    ((hγHat_mem2 n).sub (hγBar_mem2 n)).const_mul _
  have hR_sq_op : IsLittleOInProb P 0 (fun n ω ↦ R n ω ^ 2) := by
    have hsub := linearModel_pluginMad_sub_oracleMad_o_p_neg_half
      hγ hf0 hD₀_pos hε hindep hident hmed hf0_deriv hD₀ hNoether hmin
    rw [isLittleOInProb_def] at hsub ⊢
    intro η hη
    refine (hsub (Real.sqrt η) (Real.sqrt_pos.mpr hη)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn |> Nat.pos_of_ne_zero)
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, Real.rpow_zero, div_one, R]
    rw [neg_div, Real.rpow_neg (Nat.cast_nonneg n), ← Real.sqrt_eq_rpow, div_inv_eq_mul,
      mul_comm (γHat n ω - γBar n ω), abs_sq]
    set d : ℝ := √(n : ℝ) * (γHat n ω - γBar n ω)
    constructor
    · intro h
      have h1 : √η * √η < |d| * |d| := mul_self_lt_mul_self (Real.sqrt_nonneg η) h
      rw [Real.mul_self_sqrt hη.le, ← sq, sq_abs] at h1
      exact h1
    · intro h
      by_contra! hle
      have h1 : |d| * |d| ≤ √η * √η := mul_self_le_mul_self (abs_nonneg _) hle
      rw [Real.mul_self_sqrt hη.le, ← sq, sq_abs] at h1
      linarith
  have hR_sq_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ R n ω ^ 2) P := fun n ↦
    ((measurable_const.mul ((measurable_pluginMad n x β γ hε (hβHat_meas n)).sub
      (hγBar_meas n))).pow_const 2).aestronglyMeasurable
  have hR_sq_lim : Tendsto (fun n : ℕ ↦ ∫ ω, R n ω ^ 2 ∂P) atTop (𝓝 0) := by
    have hUI_sq' : UnifIntegrable (fun (n : ℕ) ω ↦ R n ω ^ 2 / (n : ℝ) ^ (0 : ℝ)) 1 P := by
      simpa [R, Real.rpow_zero, div_one] using hUI_sq
    have ho :=
      isLittleOReal_integral_of_isLittleOInProb_of_unifIntegrable hR_sq_meas hR_sq_op hUI_sq'
    rw [isLittleOReal_def] at ho
    simpa [Real.rpow_zero, div_one] using ho
  have hR_mean_lim : Tendsto (fun n : ℕ ↦ ∫ ω, R n ω ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hR_sq_lim (η ^ 2) (sq_pos_of_pos hη)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsq_lt : ∫ ω, R n ω ^ 2 ∂P < η ^ 2 := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h
    have hvar_eq : variance (R n) P = (∫ ω, R n ω ^ 2 ∂P) - (∫ ω, R n ω ∂P) ^ 2 :=
      variance_eq_sub (hR_mem2 n)
    have hmean_sq : (∫ ω, R n ω ∂P) ^ 2 < η ^ 2 := by
      linarith [variance_nonneg (R n) P]
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact abs_lt_of_sq_lt_sq' hmean_sq hη.le
  have hU_mean : ∀ᶠ n : ℕ in atTop, ∫ ω, U n ω ∂P = 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
    simp only [U]
    rw [integral_const_mul, integral_sub
      ((memLp_one_iff_integrable.mp ((hγBar_mem2 n).mono_exponent (by norm_num))))
      (integrable_const γ),
      integral_oracleMad hn0 x β hγ.le (fun i _ ↦ hint_all i) (fun i _ ↦ habs_all i),
      integral_const, smul_eq_mul, probReal_univ, one_mul, sub_self, mul_zero]
  have hU_sq : ∀ᶠ n : ℕ in atTop, ∫ ω, U n ω ^ 2 ∂P = γ ^ 2 * v := by
    filter_upwards [eventually_ge_atTop 1, hU_mean] with n hn hum
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
    have hvar_eq : variance (U n) P = (∫ ω, U n ω ^ 2 ∂P) - (∫ ω, U n ω ∂P) ^ 2 :=
      variance_eq_sub (hU_mem2 n)
    rw [hum, zero_pow two_ne_zero, sub_zero] at hvar_eq
    have hvar_U : variance (U n) P = (n : ℝ) * variance (γBar n) P := by
      have hfun : U n = fun ω ↦ Real.sqrt (n : ℝ) * (γBar n ω - γ) := rfl
      rw [hfun, variance_const_mul, variance_sub_const (hγBar_meas n).aestronglyMeasurable,
        Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [← hvar_eq, hvar_U, variance_oracleMad_eq hn0 x β hγ.le hindep (fun i _ ↦ hident i) hmem2,
      hvar]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    field_simp [hn_ne]
  have hUR_lim : Tendsto (fun n : ℕ ↦ ∫ ω, U n ω * R n ω ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have hγv_nonneg : 0 ≤ γ ^ 2 * v := by
      have hv_nonneg : 0 ≤ v := hvar ▸ variance_nonneg _ _
      positivity
    set δ : ℝ := η / (γ ^ 2 * v + 1)
    have hδ_pos : 0 < δ := div_pos hη (by linarith)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hU_sq
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hR_sq_lim (η * δ) (mul_pos hη hδ_pos)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hUn_sq : ∫ ω, U n ω ^ 2 ∂P = γ ^ 2 * v := hN₁ n (le_of_max_le_left hn)
    have hRn_sq : ∫ ω, R n ω ^ 2 ∂P < η * δ := by
      have h := hN₂ n (le_of_max_le_right hn)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h
    have hU2_int : Integrable (fun ω ↦ U n ω ^ 2) P :=
      (memLp_two_iff_integrable_sq (hU_mem2 n).aestronglyMeasurable).mp (hU_mem2 n)
    have hR2_int : Integrable (fun ω ↦ R n ω ^ 2) P :=
      (memLp_two_iff_integrable_sq (hR_mem2 n).aestronglyMeasurable).mp (hR_mem2 n)
    have hUR_int : Integrable (fun ω ↦ U n ω * R n ω) P := by
      have hsum2 : Integrable (fun ω ↦ (U n ω + R n ω) ^ 2) P :=
        (memLp_two_iff_integrable_sq ((hU_mem2 n).add (hR_mem2 n)).aestronglyMeasurable).mp
          ((hU_mem2 n).add (hR_mem2 n))
      have hfun : (fun ω ↦ U n ω * R n ω) =
          fun ω ↦ ((U n ω + R n ω) ^ 2 - U n ω ^ 2 - R n ω ^ 2) / 2 := by
        ext ω; ring
      rw [hfun]
      exact ((hsum2.sub hU2_int).sub hR2_int).div_const 2
    have hbd_int : Integrable (fun ω ↦ (δ / 2) * U n ω ^ 2 + (δ⁻¹ / 2) * R n ω ^ 2) P :=
      (hU2_int.const_mul _).add (hR2_int.const_mul _)
    have hupper : ∫ ω, U n ω * R n ω ∂P ≤
        ∫ ω, ((δ / 2) * U n ω ^ 2 + (δ⁻¹ / 2) * R n ω ^ 2) ∂P := by
      refine integral_mono hUR_int hbd_int fun ω ↦ ?_
      have hsq : 0 ≤ (Real.sqrt δ * U n ω - (Real.sqrt δ)⁻¹ * R n ω) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt δ * U n ω - (Real.sqrt δ)⁻¹ * R n ω) ^ 2 =
          δ * U n ω ^ 2 - 2 * (U n ω * R n ω) + δ⁻¹ * R n ω ^ 2 := by
        have hsq_d : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ_pos.le
        have hsq_inv : (Real.sqrt δ)⁻¹ * (Real.sqrt δ)⁻¹ = δ⁻¹ := by
          rw [← mul_inv, hsq_d]
        have hcross : Real.sqrt δ * (Real.sqrt δ)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hδ_pos).ne'
        calc (Real.sqrt δ * U n ω - (Real.sqrt δ)⁻¹ * R n ω) ^ 2
            = (Real.sqrt δ * Real.sqrt δ) * U n ω ^ 2 -
                2 * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * (U n ω * R n ω) +
                ((Real.sqrt δ)⁻¹ * (Real.sqrt δ)⁻¹) * R n ω ^ 2 := by ring
          _ = δ * U n ω ^ 2 - 2 * (U n ω * R n ω) + δ⁻¹ * R n ω ^ 2 := by
                rw [hsq_d, hcross, hsq_inv]; ring
      linarith
    have hlower : ∫ ω, -((δ / 2) * U n ω ^ 2 + (δ⁻¹ / 2) * R n ω ^ 2) ∂P ≤
        ∫ ω, U n ω * R n ω ∂P := by
      refine integral_mono hbd_int.neg hUR_int fun ω ↦ ?_
      have hsq : 0 ≤ (Real.sqrt δ * U n ω + (Real.sqrt δ)⁻¹ * R n ω) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt δ * U n ω + (Real.sqrt δ)⁻¹ * R n ω) ^ 2 =
          δ * U n ω ^ 2 + 2 * (U n ω * R n ω) + δ⁻¹ * R n ω ^ 2 := by
        have hsq_d : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ_pos.le
        have hsq_inv : (Real.sqrt δ)⁻¹ * (Real.sqrt δ)⁻¹ = δ⁻¹ := by
          rw [← mul_inv, hsq_d]
        have hcross : Real.sqrt δ * (Real.sqrt δ)⁻¹ = 1 :=
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hδ_pos).ne'
        calc (Real.sqrt δ * U n ω + (Real.sqrt δ)⁻¹ * R n ω) ^ 2
            = (Real.sqrt δ * Real.sqrt δ) * U n ω ^ 2 +
                2 * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * (U n ω * R n ω) +
                ((Real.sqrt δ)⁻¹ * (Real.sqrt δ)⁻¹) * R n ω ^ 2 := by ring
          _ = δ * U n ω ^ 2 + 2 * (U n ω * R n ω) + δ⁻¹ * R n ω ^ 2 := by
                rw [hsq_d, hcross, hsq_inv]; ring
      linarith
    have hbd_eval : ∫ ω, ((δ / 2) * U n ω ^ 2 + (δ⁻¹ / 2) * R n ω ^ 2) ∂P =
        (δ / 2) * (γ ^ 2 * v) + (δ⁻¹ / 2) * ∫ ω, R n ω ^ 2 ∂P := by
      rw [integral_add (hU2_int.const_mul _) (hR2_int.const_mul _),
        integral_const_mul, integral_const_mul, hUn_sq]
    rw [integral_neg] at hlower
    have h1 : (δ / 2) * (γ ^ 2 * v) < η / 2 := by
      have hlt : γ ^ 2 * v < γ ^ 2 * v + 1 := by linarith
      calc (δ / 2) * (γ ^ 2 * v) < (δ / 2) * (γ ^ 2 * v + 1) :=
            mul_lt_mul_of_pos_left hlt (half_pos hδ_pos)
        _ = η / 2 := by
            simp only [δ]; field_simp [(by linarith : γ ^ 2 * v + 1 ≠ 0)]
    have h2 : (δ⁻¹ / 2) * ∫ ω, R n ω ^ 2 ∂P < η / 2 := by
      calc (δ⁻¹ / 2) * ∫ ω, R n ω ^ 2 ∂P < (δ⁻¹ / 2) * (η * δ) :=
            mul_lt_mul_of_pos_left hRn_sq (by positivity)
        _ = η / 2 := by field_simp [hδ_pos.ne']
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  have hvar_main : Tendsto (fun n : ℕ ↦ (n : ℝ) * variance (γHat n) P) atTop (𝓝 (γ ^ 2 * v)) := by
    have hcomb : Tendsto (fun n : ℕ ↦
        (γ ^ 2 * v + 2 * ∫ ω, U n ω * R n ω ∂P + ∫ ω, R n ω ^ 2 ∂P) -
          (∫ ω, R n ω ∂P) ^ 2)
        atTop (𝓝 ((γ ^ 2 * v + 2 * 0 + 0) - 0 ^ 2)) :=
      ((tendsto_const_nhds.add (hUR_lim.const_mul 2)).add hR_sq_lim).sub (hR_mean_lim.pow 2)
    have hlim_eq : (γ ^ 2 * v + 2 * (0 : ℝ) + 0) - (0 : ℝ) ^ 2 = γ ^ 2 * v := by ring
    rw [hlim_eq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hU_mean, hU_sq] with n _ hum husq
    have hU2_int : Integrable (fun ω ↦ U n ω ^ 2) P :=
      (memLp_two_iff_integrable_sq (hU_mem2 n).aestronglyMeasurable).mp (hU_mem2 n)
    have hR2_int : Integrable (fun ω ↦ R n ω ^ 2) P :=
      (memLp_two_iff_integrable_sq (hR_mem2 n).aestronglyMeasurable).mp (hR_mem2 n)
    have hUR_int : Integrable (fun ω ↦ U n ω * R n ω) P := by
      have hsum2 : Integrable (fun ω ↦ (U n ω + R n ω) ^ 2) P :=
        (memLp_two_iff_integrable_sq ((hU_mem2 n).add (hR_mem2 n)).aestronglyMeasurable).mp
          ((hU_mem2 n).add (hR_mem2 n))
      have hfun : (fun ω ↦ U n ω * R n ω) =
          fun ω ↦ ((U n ω + R n ω) ^ 2 - U n ω ^ 2 - R n ω ^ 2) / 2 := by
        ext ω; ring
      rw [hfun]
      exact ((hsum2.sub hU2_int).sub hR2_int).div_const 2
    have hU1_int : Integrable (U n) P :=
      memLp_one_iff_integrable.mp ((hU_mem2 n).mono_exponent (by norm_num))
    have hR1_int : Integrable (R n) P :=
      memLp_one_iff_integrable.mp ((hR_mem2 n).mono_exponent (by norm_num))
    have hvar_n : (n : ℝ) * variance (γHat n) P = variance (U n + R n) P := by
      have hfun : U n + R n = fun ω ↦ Real.sqrt (n : ℝ) * (γHat n ω - γ) := by
        ext ω; simp only [Pi.add_apply, U, R]; ring
      rw [hfun, variance_const_mul,
        variance_sub_const (measurable_pluginMad n x β γ hε (hβHat_meas n)).aestronglyMeasurable,
        Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [hvar_n, variance_eq_sub ((hU_mem2 n).add (hR_mem2 n))]
    have hexp_sq : ∫ ω, ((U n + R n) ^ 2) ω ∂P =
        (∫ ω, U n ω ^ 2 ∂P) + 2 * (∫ ω, U n ω * R n ω ∂P) + ∫ ω, R n ω ^ 2 ∂P := by
      have h1 := integral_add (hU2_int.add (hUR_int.const_mul 2)) hR2_int
      have h2 := integral_add hU2_int (hUR_int.const_mul 2)
      have hfun : (fun ω ↦ ((U n + R n) ^ 2) ω) =
          fun ω ↦ ((fun ω' ↦ U n ω' ^ 2) + fun ω' ↦ 2 * (U n ω' * R n ω')) ω + R n ω ^ 2 := by
        ext ω; simp only [Pi.pow_apply, Pi.add_apply]; ring
      rw [hfun]
      simpa only [Pi.add_apply, integral_const_mul] using
        h1.trans (congrArg (· + ∫ ω, R n ω ^ 2 ∂P) h2)
    have hexp_m : ∫ ω, (U n + R n) ω ∂P = ∫ ω, R n ω ∂P := by
      change ∫ ω, (U n ω + R n ω) ∂P = ∫ ω, R n ω ∂P
      rw [integral_add hU1_int hR1_int, hum, zero_add]
    rw [hexp_sq, hexp_m, husq]
  refine ⟨hvar_main, ?_⟩
  have hscaled : Tendsto (fun n : ℕ ↦ (γ ^ 2)⁻¹ * ((n : ℝ) * variance (γHat n) P))
      atTop (𝓝 ((γ ^ 2)⁻¹ * (γ ^ 2 * v))) :=
    hvar_main.const_mul (γ ^ 2)⁻¹
  have hlim_v : (γ ^ 2)⁻¹ * (γ ^ 2 * v) = v := by field_simp [hγ.ne']
  rw [hlim_v] at hscaled
  refine hscaled.congr fun n ↦ ?_
  have hfun : (fun ω ↦ γHat n ω / γ) = fun ω ↦ γ⁻¹ * γHat n ω := by
    ext ω; rw [div_eq_inv_mul]
  rw [hfun, variance_const_mul]
  ring

end Papers.arxiv_2210_03622
