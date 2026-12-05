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

public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2210_03622.Defs
public import Papers.arxiv_2210_03622.Errata
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Section 2 Abstract Asymptotic Derivations for MAD Bias Reduction

This module formalizes the direct asymptotic deductions in Section 2 of Michele Lambardi di San
Miniato, *"Bias-reduced estimation of mean absolute deviation around the median"*
(`arXiv:2210.03622v1`), deriving the stochastic quadratic expansion of
$\hat{\gamma} - \bar{\gamma}$, its chi-squared representation, the leading first-order
expectation bias of $\hat{\gamma}$, and the first-order bias elimination properties of the exact
and empirical bias-reduced estimators $\tilde{\gamma}$ and $\check{\gamma}$ under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2210.03622».quad_lan_stationary_cancel`: deterministic quadratic stationary-point
  identity for the local asymptotic normality expansion around $\delta = D_1^{-1} w + e$.
- `Papers.«arxiv-2210.03622».eq_koenker_of_bahadur_lan`: deduction of the quadratic expansion
  $\hat{\gamma} - \bar{\gamma} = -n^{-1} W^\top D_1^{-1} W + o_p(n^{-1})$ from the Bahadur–Kiefer
  representation and the LAN expansion.
- `Papers.«arxiv-2210.03622».scaled_quadForm_eq_mahalanobisForm` and
  `Papers.«arxiv-2210.03622».hasLaw_chiSquared_scaled_quadForm`: identification of the rescaled
  quadratic form with a $\chi^2_p$ random variable of mean $p$ and variance $2p$.
- `Papers.«arxiv-2210.03622».eq_degfreed_of_eq_koenker`: chi-squared degrees-of-freedom form of
  $\hat{\gamma} - \bar{\gamma}$.
- `Papers.«arxiv-2210.03622».eq_leadbias_of_eq_degfreed`: leading expectation bias
  $\mathbb{E}[\hat{\gamma}] = (1 - c)\gamma + o(n^{-1})$ under uniform integrability.
- `Papers.«arxiv-2210.03622».biasReducedMad_expectation_bias_reduced` and
  `Papers.«arxiv-2210.03622».biasReducedMad_sub_oracleMad_expansion`: expectation bias elimination
  and stochastic expansion of the exact bias-reduced estimator $\tilde{\gamma}$.
- `Papers.«arxiv-2210.03622».empiricalBiasCorrection_sub_biasCorrection`,
  `Papers.«arxiv-2210.03622».empiricalBiasReducedMad_sub_biasReducedMad`, and
  `Papers.«arxiv-2210.03622».empiricalBiasReducedMad_sub_oracleMad_expansion`: asymptotic
  equivalence of the empirical bias-reduced estimator $\check{\gamma}$ with $\tilde{\gamma}$ up to
  $o_p(n^{-1})$ when $\hat{f}(0) = f(0) + o_p(1)$.
-/

public section

namespace Papers.arxiv_2210_03622

open scoped Real InnerProductSpace NNReal ENNReal Topology
open Filter MeasureTheory ProbabilityTheory

/-! ### Helper lemmas for matrices and asymptotic orders -/

private lemma matrix_inv_smul_eq {p : ℕ} {c : ℝ} (hc : c ≠ 0) (A : Matrix (Fin p) (Fin p) ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hdet : A.det = 0
  · have hcdet : (c • A).det = 0 := by
      rw [Matrix.det_smul, hdet, mul_zero]
    rw [Matrix.inv_def, Matrix.inv_def, hdet, hcdet, Ring.inverse_zero, zero_smul, zero_smul,
      smul_zero]
  · refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)]

private lemma isLittleOInProb_zero_of_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    IsLittleOInProb P 0 (fun n _ ↦ a n) := by
  rw [isLittleOInProb_def]
  intro ε hε
  have hev : ∀ᶠ n : ℕ in atTop, |a n| ≤ ε := by
    have hlt : ∀ᶠ n : ℕ in atTop, |a n| < ε := by
      have h := Metric.tendsto_atTop.mp ha ε hε
      rw [eventually_atTop]
      obtain ⟨N, hN⟩ := h
      exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩
    exact hlt.mono fun _ h ↦ h.le
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with n hn
  have hempty : {ω : Ω | ε < |a n / (n : ℝ) ^ (0 : ℝ)|} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun _ h ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.rpow_zero, div_one] at h
    linarith
  rw [hempty, measureReal_empty]

private lemma isLittleOInProb_zero_mul_det {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {a : ℕ → ℝ} {L : ℝ} {X : ℕ → Ω → ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (hX : IsLittleOInProb P 0 X) :
    IsLittleOInProb P 0 (fun n ω ↦ a n * X n ω) := by
  have htight : IsTightInProb P (fun n (_ : Ω) ↦ a n) := by
    rw [isTightInProb_def]
    intro ε hε
    refine ⟨|L| + 1, by positivity, ?_⟩
    have hlt : ∀ᶠ n : ℕ in atTop, |a n - L| < 1 := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha 1 one_pos
      rw [eventually_atTop]
      exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩
    filter_upwards [hlt] with n hn
    have hempty : {ω : Ω | |L| + 1 < ‖a n‖} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun _ h ↦ ?_
      simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at h
      have htri : |a n| ≤ |a n - L| + |L| := by
        simpa [sub_add_cancel] using abs_add_le (a n - L) L
      linarith
    rw [hempty, measureReal_empty]
    exact hε.le
  exact htight.mul_isLittleOInProb hX

private lemma isTightInProb_of_sub_const_isLittleOInProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {c : ℝ}
    (hX : IsLittleOInProb P 0 (fun n ω ↦ X n ω - c)) :
    IsTightInProb P X := by
  rw [isLittleOInProb_def] at hX
  rw [isTightInProb_def]
  intro ε hε
  refine ⟨|c| + 1, by positivity, ?_⟩
  have h1 := Metric.tendsto_atTop.mp (hX 1 one_pos) ε hε
  rw [eventually_atTop]
  obtain ⟨N, hN⟩ := h1
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbound : P.real {ω | 1 < |(X n ω - c) / (n : ℝ) ^ (0 : ℝ)|} < ε := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
  have hsub : {ω | |c| + 1 < ‖X n ω‖} ⊆ {ω | 1 < |(X n ω - c) / (n : ℝ) ^ (0 : ℝ)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.rpow_zero, div_one] at hω ⊢
    have htri : |X n ω| ≤ |X n ω - c| + |c| := by
      simpa [sub_add_cancel] using abs_add_le (X n ω - c) c
    linarith
  exact (measureReal_mono hsub).trans hbound.le

private lemma tendsto_biasCorrection_zero (p : ℕ) (f0 : ℝ) :
    Tendsto (fun n : ℕ ↦ biasCorrection p n f0) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun n : ℕ ↦ ((p : ℝ) / (4 * f0)) * (n : ℝ)⁻¹) atTop
      (𝓝 (((p : ℝ) / (4 * f0)) * 0)) :=
    hinv.const_mul _
  rw [mul_zero] at hmul
  refine hmul.congr fun n ↦ ?_
  rw [biasCorrection_def]
  ring

/-! ### Quadratic stationary-point cancellation and stochastic expansion -/

/-- Deterministic quadratic stationary-point cancellation for a positive definite matrix `D₁`:
expanding `δ = D₁⁻¹ w + e` eliminates the linear cross-term between `w` and `e`. -/
theorem quad_lan_stationary_cancel {p : ℕ} {D₁ : Matrix (Fin p) (Fin p) ℝ} (hD₁ : D₁.PosDef)
    (w e : EuclideanSpace ℝ (Fin p)) :
    let δ := D₁⁻¹.toEuclideanLin w + e;
    -⟪δ, w⟫_ℝ + (1 / 2) * ⟪δ, D₁.toEuclideanLin δ⟫_ℝ =
      -(1 / 2) * ⟪w, D₁⁻¹.toEuclideanLin w⟫_ℝ + (1 / 2) * ⟪e, D₁.toEuclideanLin e⟫_ℝ := by
  intro δ
  have hdet : D₁.det ≠ 0 := hD₁.det_pos.ne'
  have hcancel : D₁.toEuclideanLin (D₁⁻¹.toEuclideanLin w) = w := by
    rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply]
    exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet w
  have hcross : ⟪D₁⁻¹.toEuclideanLin w, D₁.toEuclideanLin e⟫_ℝ = ⟪w, e⟫_ℝ := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) D₁ e,
      ← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM,
      hD₁.isHermitian.eq, Matrix.toEuclideanCLM_apply, hcancel]
  have hlin : D₁.toEuclideanLin δ = w + D₁.toEuclideanLin e := by
    dsimp only [δ]
    rw [map_add, hcancel]
  have hinner1 : ⟪δ, w⟫_ℝ = ⟪w, D₁⁻¹.toEuclideanLin w⟫_ℝ + ⟪e, w⟫_ℝ := by
    dsimp only [δ]
    rw [inner_add_left, real_inner_comm (D₁⁻¹.toEuclideanLin w) w]
  have hinner2 : ⟪δ, D₁.toEuclideanLin δ⟫_ℝ =
      ⟪w, D₁⁻¹.toEuclideanLin w⟫_ℝ + 2 * ⟪e, w⟫_ℝ + ⟪e, D₁.toEuclideanLin e⟫_ℝ := by
    rw [hlin]
    dsimp only [δ]
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (D₁⁻¹.toEuclideanLin w) w, hcross, real_inner_comm w e]
    ring
  rw [hinner1, hinner2]
  ring

/-- Quadratic stochastic expansion of `γ̂ - γ̄` from the Bahadur–Kiefer representation of `β̂` and
the local asymptotic normality expansion of `γ_n`. -/
theorem eq_koenker_of_bahadur_lan
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {D₁ : Matrix (Fin p) (Fin p) ℝ} (hD₁ : D₁.PosDef)
    {γHat γBar : ℕ → Ω → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} {βHat W : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hbahadur : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε < ‖Real.sqrt n • (βHat n ω - β) -
        D₁⁻¹.toEuclideanLin (W n ω)‖}) atTop (𝓝 0))
    (hlan : IsLittleOInProb P 0 (fun n ω ↦
      ((n : ℝ) / 2) * (γHat n ω - γBar n ω) -
        (-⟪Real.sqrt n • (βHat n ω - β), W n ω⟫_ℝ +
          (1 / 2) * ⟪Real.sqrt n • (βHat n ω - β),
            D₁.toEuclideanLin (Real.sqrt n • (βHat n ω - β))⟫_ℝ))) :
    IsLittleOInProb P (-1) (fun n ω ↦
      (γHat n ω - γBar n ω) + (n : ℝ)⁻¹ * ⟪W n ω, D₁⁻¹.toEuclideanLin (W n ω)⟫_ℝ) := by
  let e : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ Real.sqrt n • (βHat n ω - β) - D₁⁻¹.toEuclideanLin (W n ω)
  have hquad_e : IsLittleOInProb P 0 (fun n ω ↦ ⟪e n ω, D₁.toEuclideanLin (e n ω)⟫_ℝ) := by
    rw [isLittleOInProb_def]
    intro ε hε
    let C : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D₁‖ + 1
    have hC_pos : 0 < C := by positivity
    have hη_pos : 0 < Real.sqrt (ε / C) := Real.sqrt_pos.mpr (div_pos hε hC_pos)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_)
      (hbahadur (Real.sqrt (ε / C)) hη_pos)
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.rpow_zero, div_one] at hω ⊢
    by_contra! hle
    have hbound : |⟪e n ω, D₁.toEuclideanLin (e n ω)⟫_ℝ| ≤ C * ‖e n ω‖ ^ 2 := by
      calc
        |⟪e n ω, D₁.toEuclideanLin (e n ω)⟫_ℝ|
          ≤ ‖e n ω‖ * ‖D₁.toEuclideanLin (e n ω)‖ := abs_real_inner_le_norm _ _
        _ = ‖e n ω‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D₁ (e n ω)‖ := by
              rw [Matrix.toEuclideanCLM_apply]
        _ ≤ ‖e n ω‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) D₁‖ * ‖e n ω‖) := by
              gcongr
              exact (Matrix.toEuclideanCLM (𝕜 := ℝ) D₁).le_opNorm (e n ω)
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D₁‖ * ‖e n ω‖ ^ 2 := by ring
        _ ≤ C * ‖e n ω‖ ^ 2 := by
              have hC_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D₁‖ ≤ C := by dsimp [C]; linarith
              gcongr
    have hsq : ‖e n ω‖ ^ 2 ≤ ε / C := by
      have h1 : ‖e n ω‖ ^ 2 ≤ Real.sqrt (ε / C) ^ 2 := by
        gcongr
      rwa [Real.sq_sqrt (div_pos hε hC_pos).le] at h1
    have hmul : C * ‖e n ω‖ ^ 2 ≤ ε := by
      calc
        C * ‖e n ω‖ ^ 2 ≤ C * (ε / C) := by gcongr
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    linarith
  have hsum : IsLittleOInProb P 0 (fun n ω ↦
      (n : ℝ) * (γHat n ω - γBar n ω) + ⟪W n ω, D₁⁻¹.toEuclideanLin (W n ω)⟫_ℝ) := by
    have hcomb := (hlan.const_mul 2).add hquad_e
    rw [isLittleOInProb_def] at hcomb ⊢
    intro ε hε
    refine (hcomb ε hε).congr fun n ↦ ?_
    congr 1; ext ω
    have hδ : Real.sqrt n • (βHat n ω - β) = D₁⁻¹.toEuclideanLin (W n ω) + e n ω := by
      dsimp only [e]
      abel
    have hcancel := quad_lan_stationary_cancel hD₁ (W n ω) (e n ω)
    dsimp only at hcancel
    rw [← hδ] at hcancel
    have halg : 2 * (((n : ℝ) / 2) * (γHat n ω - γBar n ω) -
        (-⟪Real.sqrt n • (βHat n ω - β), W n ω⟫_ℝ +
          (1 / 2) * ⟪Real.sqrt n • (βHat n ω - β),
            D₁.toEuclideanLin (Real.sqrt n • (βHat n ω - β))⟫_ℝ)) +
        ⟪e n ω, D₁.toEuclideanLin (e n ω)⟫_ℝ =
        (n : ℝ) * (γHat n ω - γBar n ω) + ⟪W n ω, D₁⁻¹.toEuclideanLin (W n ω)⟫_ℝ := by
      rw [hcancel]
      ring
    simp only [Set.mem_ofPred_eq, halg]
  rw [isLittleOInProb_neg_one_iff, isLittleOInProb_def]
  rw [isLittleOInProb_def] at hsum
  intro ε hε
  refine (hsum ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  congr 1; ext ω
  have halg : (n : ℝ) * (γHat n ω - γBar n ω) + ⟪W n ω, D₁⁻¹.toEuclideanLin (W n ω)⟫_ℝ =
      (n : ℝ) * ((γHat n ω - γBar n ω) + (n : ℝ)⁻¹ * ⟪W n ω, D₁⁻¹.toEuclideanLin (W n ω)⟫_ℝ) := by
    field_simp [hn_ne]
  simp only [Set.mem_ofPred_eq, halg]

/-! ### Chi-squared quadratic form identity, law, and degrees-of-freedom representation -/

/-- Algebraic scaling identity relating the quadratic form `⟪w, D₁⁻¹ w⟫` for `D₁ = (f0 / γ) • D₀`
to the Mahalanobis quadratic form with covariance `(1 / 4) • D₀`. -/
theorem scaled_quadForm_eq_mahalanobisForm {p : ℕ} (D₀ : Matrix (Fin p) (Fin p) ℝ)
    {γ f0 : ℝ} (hγ : 0 < γ) (hf0 : 0 < f0) (w : EuclideanSpace ℝ (Fin p)) :
    (4 * f0 / γ) * ⟪w, ((f0 / γ) • D₀)⁻¹.toEuclideanLin w⟫_ℝ =
      ProbabilityTheory.mahalanobisForm ((1 / 4 : ℝ) • D₀) w := by
  have h1 : f0 / γ ≠ 0 := div_ne_zero hf0.ne' hγ.ne'
  have h2 : (1 / 4 : ℝ) ≠ 0 := by norm_num
  rw [ProbabilityTheory.mahalanobisForm_def, matrix_inv_smul_eq h1 D₀, matrix_inv_smul_eq h2 D₀,
    map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    inner_smul_right, inner_smul_right]
  field_simp [hγ.ne', hf0.ne']

/-- Exact chi-squared distribution, mean, and variance of the rescaled quadratic form
`Q = (4 f0 / γ) ⟪W, D₁⁻¹ W⟫` when `W ~ N(0, (1 / 4) • D₀)` and `D₁ = (f0 / γ) • D₀`. -/
theorem hasLaw_chiSquared_scaled_quadForm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} {D₀ : Matrix (Fin p) (Fin p) ℝ} (hD₀ : D₀.PosDef)
    {γ f0 : ℝ} (hγ : 0 < γ) (hf0 : 0 < f0)
    {W : Ω → EuclideanSpace ℝ (Fin p)}
    (hW : HasLaw W (multivariateGaussian 0 ((1 / 4 : ℝ) • D₀)) P) :
    let D₁ := (f0 / γ) • D₀
    let Q : Ω → ℝ := fun ω ↦ (4 * f0 / γ) * ⟪W ω, D₁⁻¹.toEuclideanLin (W ω)⟫_ℝ
    HasLaw Q (TauCeti.Probability.chiSquaredMeasure p) P ∧
      (∫ ω, Q ω ∂P = (p : ℝ)) ∧
      variance Q P = 2 * (p : ℝ) := by
  intro D₁ Q
  have hS : ((1 / 4 : ℝ) • D₀).PosDef := hD₀.smul (by norm_num : (0 : ℝ) < 1 / 4)
  have hQ_eq : Q = fun ω ↦ ProbabilityTheory.mahalanobisForm ((1 / 4 : ℝ) • D₀) (W ω) := by
    ext ω
    exact scaled_quadForm_eq_mahalanobisForm D₀ hγ hf0 (W ω)
  have hlaw : HasLaw Q (TauCeti.Probability.chiSquaredMeasure p) P := by
    rw [hQ_eq]
    simpa [Fintype.card_fin] using
      ProbabilityTheory.hasLaw_mahalanobisForm_multivariateGaussian_zero hS hW
  have hmean : ∫ ω, Q ω ∂P = (p : ℝ) := by
    have h1 : ∫ ω, Q ω ∂P = ∫ x, x ∂(P.map Q) :=
      (integral_map hlaw.aemeasurable aestronglyMeasurable_id).symm
    rw [h1, hlaw.map_eq, TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg p)]
  have hvar : variance Q P = 2 * (p : ℝ) := by
    have h1 : variance Q P = variance id (P.map Q) :=
      (variance_map aemeasurable_id hlaw.aemeasurable).symm
    rw [h1, hlaw.map_eq, TauCeti.Probability.variance_id_chiSquaredMeasure (Nat.cast_nonneg p)]
  exact ⟨hlaw, hmean, hvar⟩

/-- Chi-squared degrees-of-freedom representation of `γ̂ - γ̄` obtained by rewriting the
quadratic expansion in terms of `Q_n = (4 f0 / γ) ⟪W_n, ((f0 / γ) • D₀)⁻¹ W_n⟫`. -/
theorem eq_degfreed_of_eq_koenker
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    (D₀ : Matrix (Fin p) (Fin p) ℝ) {γ f0 : ℝ} (hγ : 0 < γ) (hf0 : 0 < f0)
    {γHat γBar : ℕ → Ω → ℝ} {W : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hkoenker : IsLittleOInProb P (-1) (fun n ω ↦
      (γHat n ω - γBar n ω) +
        (n : ℝ)⁻¹ * ⟪W n ω, ((f0 / γ) • D₀)⁻¹.toEuclideanLin (W n ω)⟫_ℝ)) :
    let Q : ℕ → Ω → ℝ :=
      fun n ω ↦ (4 * f0 / γ) * ⟪W n ω, ((f0 / γ) • D₀)⁻¹.toEuclideanLin (W n ω)⟫_ℝ
    IsLittleOInProb P (-1) (fun n ω ↦
      (γHat n ω - γBar n ω) + γ * ((Q n ω / (n : ℝ)) / (4 * f0))) := by
  intro Q
  have hfun : (fun n ω ↦ (γHat n ω - γBar n ω) + γ * ((Q n ω / (n : ℝ)) / (4 * f0))) =
      fun n ω ↦ (γHat n ω - γBar n ω) +
        (n : ℝ)⁻¹ * ⟪W n ω, ((f0 / γ) • D₀)⁻¹.toEuclideanLin (W n ω)⟫_ℝ := by
    ext n ω
    dsimp only [Q]
    have hterm : γ * (((4 * f0 / γ) * ⟪W n ω, ((f0 / γ) • D₀)⁻¹.toEuclideanLin (W n ω)⟫_ℝ /
        (n : ℝ)) / (4 * f0)) =
        (n : ℝ)⁻¹ * ⟪W n ω, ((f0 / γ) • D₀)⁻¹.toEuclideanLin (W n ω)⟫_ℝ := by
      field_simp [hγ.ne', hf0.ne']
    rw [hterm]
  rwa [hfun]

/-! ### Leading expectation bias and exact bias-reduced estimator `γ̃` -/

/-- Leading first-order expectation bias `E[γ̂_n] = (1 - c_n) γ + o(n⁻¹)` deduced from the
degrees-of-freedom expansion under uniform integrability of the scaled remainder. -/
theorem eq_leadbias_of_eq_degfreed
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {γ f0 : ℝ} {γHat γBar Q : ℕ → Ω → ℝ}
    (hdeg : IsLittleOInProb P (-1) (fun n ω ↦
      (γHat n ω - γBar n ω) + γ * ((Q n ω / (n : ℝ)) / (4 * f0))))
    (hγBar_unbiased : ∀ᶠ n in atTop, ∫ ω, γBar n ω ∂P = γ)
    (hQ_mean : Tendsto (fun n ↦ ∫ ω, Q n ω ∂P) atTop (𝓝 (p : ℝ)))
    (hγHat_int : ∀ n, Integrable (γHat n) P)
    (hγBar_int : ∀ n, Integrable (γBar n) P)
    (hQ_int : ∀ n, Integrable (Q n) P)
    (hUI : UnifIntegrable (fun n ω ↦
      ((γHat n ω - γBar n ω) + γ * ((Q n ω / (n : ℝ)) / (4 * f0))) / (n : ℝ) ^ (-1 : ℝ)) 1 P) :
    IsLittleOReal (-1) (fun n ↦ (∫ ω, γHat n ω ∂P) - (1 - biasCorrection p n f0) * γ) := by
  let R : ℕ → Ω → ℝ := fun n ω ↦ (γHat n ω - γBar n ω) + γ * ((Q n ω / (n : ℝ)) / (4 * f0))
  have hR_int : ∀ n, Integrable (R n) P := fun n ↦
    ((hγHat_int n).sub (hγBar_int n)).add ((((hQ_int n).div_const _).div_const _).const_mul γ)
  have hR_o : IsLittleOReal (-1) (fun n ↦ ∫ ω, R n ω ∂P) :=
    isLittleOReal_integral_of_isLittleOInProb_of_unifIntegrable
      (fun n ↦ (hR_int n).aestronglyMeasurable) hdeg hUI
  have hR_eval : ∀ n, ∫ ω, R n ω ∂P =
      (∫ ω, γHat n ω ∂P) - (∫ ω, γBar n ω ∂P) +
        γ * (((∫ ω, Q n ω ∂P) / (n : ℝ)) / (4 * f0)) := by
    intro n
    dsimp only [R]
    have hsub_int : Integrable (fun ω ↦ γHat n ω - γBar n ω) P :=
      (hγHat_int n).sub (hγBar_int n)
    have hq_int : Integrable (fun ω ↦ γ * ((Q n ω / (n : ℝ)) / (4 * f0))) P :=
      (((hQ_int n).div_const _).div_const _).const_mul γ
    rw [integral_add hsub_int hq_int, integral_sub (hγHat_int n) (hγBar_int n),
      integral_const_mul, integral_div, integral_div]
  have hQ_term : Tendsto (fun n : ℕ ↦ (γ / (4 * f0)) * ((p : ℝ) - ∫ ω, Q n ω ∂P))
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ (p : ℝ) - ∫ ω, Q n ω ∂P) atTop (𝓝 ((p : ℝ) - (p : ℝ))) :=
      tendsto_const_nhds.sub hQ_mean
    rw [sub_self] at hsub
    simpa [mul_zero] using hsub.const_mul (γ / (4 * f0))
  rw [isLittleOReal_def] at hR_o
  have hsum : Tendsto (fun n : ℕ ↦
      (∫ ω, R n ω ∂P) / (n : ℝ) ^ (-1 : ℝ) +
        (γ / (4 * f0)) * ((p : ℝ) - ∫ ω, Q n ω ∂P)) atTop (𝓝 0) := by
    simpa [add_zero] using hR_o.add hQ_term
  rw [isLittleOReal_def]
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hγBar_unbiased] with n hn hbar
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [hR_eval n, hbar, biasCorrection_def, Real.rpow_neg_one, div_inv_eq_mul, div_inv_eq_mul]
  have h1 : γ * (((∫ ω, Q n ω ∂P) / (n : ℝ)) / (4 * f0)) * (n : ℝ) =
      (γ / (4 * f0)) * (∫ ω, Q n ω ∂P) := by
    calc
      γ * (((∫ ω, Q n ω ∂P) / (n : ℝ)) / (4 * f0)) * (n : ℝ)
        = (γ / (4 * f0)) * ((∫ ω, Q n ω ∂P) / (n : ℝ) * (n : ℝ)) := by ring
      _ = (γ / (4 * f0)) * (∫ ω, Q n ω ∂P) := by rw [div_mul_cancel₀ _ hn_ne]
  have h2 : (((p : ℝ) / (n : ℝ)) / (4 * f0)) * γ * (n : ℝ) = (γ / (4 * f0)) * (p : ℝ) := by
    calc
      (((p : ℝ) / (n : ℝ)) / (4 * f0)) * γ * (n : ℝ)
        = (γ / (4 * f0)) * ((p : ℝ) / (n : ℝ) * (n : ℝ)) := by ring
      _ = (γ / (4 * f0)) * (p : ℝ) := by rw [div_mul_cancel₀ _ hn_ne]
  calc
    ((∫ ω, γHat n ω ∂P) - γ + γ * (((∫ ω, Q n ω ∂P) / (n : ℝ)) / (4 * f0))) * (n : ℝ) +
        (γ / (4 * f0)) * ((p : ℝ) - ∫ ω, Q n ω ∂P)
      = ((∫ ω, γHat n ω ∂P) - γ) * (n : ℝ) +
          γ * (((∫ ω, Q n ω ∂P) / (n : ℝ)) / (4 * f0)) * (n : ℝ) +
          (γ / (4 * f0)) * ((p : ℝ) - ∫ ω, Q n ω ∂P) := by ring
    _ = ((∫ ω, γHat n ω ∂P) - γ) * (n : ℝ) + (γ / (4 * f0)) * (p : ℝ) := by
          rw [h1]; ring
    _ = ((∫ ω, γHat n ω ∂P) - γ) * (n : ℝ) + (((p : ℝ) / (n : ℝ)) / (4 * f0)) * γ * (n : ℝ) := by
          rw [h2]
    _ = ((∫ ω, γHat n ω ∂P) - (1 - ((p : ℝ) / (n : ℝ)) / (4 * f0)) * γ) * (n : ℝ) := by ring

/-- First-order expectation bias elimination of the exact bias-reduced estimator `γ̃`:
if `E[γ̂_n] = (1 - c_n) γ + o(n⁻¹)`, then `E[γ̃_n] = γ + o(n⁻¹)`. -/
theorem biasReducedMad_expectation_bias_reduced
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {γ f0 : ℝ} {γHat : ℕ → Ω → ℝ}
    (hlead : IsLittleOReal (-1) (fun n ↦
      (∫ ω, γHat n ω ∂P) - (1 - biasCorrection p n f0) * γ)) :
    IsLittleOReal (-1) (fun n ↦
      (∫ ω, biasReducedMad p n f0 (γHat n ω) ∂P) - γ) := by
  have hc_zero : Tendsto (fun n : ℕ ↦ biasCorrection p n f0) atTop (𝓝 0) :=
    tendsto_biasCorrection_zero p f0
  have hden : Tendsto (fun n : ℕ ↦ 1 - biasCorrection p n f0) atTop (𝓝 1) := by
    simpa [sub_zero] using tendsto_const_nhds.sub hc_zero
  have hinv : Tendsto (fun n : ℕ ↦ (1 - biasCorrection p n f0)⁻¹) atTop (𝓝 1) := by
    simpa [inv_one] using hden.inv₀ one_ne_zero
  have hne : ∀ᶠ n : ℕ in atTop, 1 - biasCorrection p n f0 ≠ 0 :=
    hden.eventually_ne one_ne_zero
  rw [isLittleOReal_def] at hlead
  have hprod : Tendsto (fun n : ℕ ↦
      ((∫ ω, γHat n ω ∂P) - (1 - biasCorrection p n f0) * γ) / (n : ℝ) ^ (-1 : ℝ) *
        (1 - biasCorrection p n f0)⁻¹) atTop (𝓝 0) := by
    simpa [zero_mul] using hlead.mul hinv
  rw [isLittleOReal_def]
  refine hprod.congr' ?_
  filter_upwards [hne] with n hn
  have hint : ∫ ω, biasReducedMad p n f0 (γHat n ω) ∂P =
      (∫ ω, γHat n ω ∂P) / (1 - biasCorrection p n f0) := by
    simp only [biasReducedMad_def]
    exact integral_div _ _
  rw [hint, div_mul_eq_mul_div, sub_mul, ← div_eq_mul_inv, mul_right_comm,
    mul_inv_cancel₀ hn, one_mul]

/-- Stochastic expansion of `γ̃_n - γ̄_n` up to `o_p(n⁻¹)`:
`γ̃_n - γ̄_n = (γ / (4 n f0)) (p - Q_n) + o_p(n⁻¹)`. -/
theorem biasReducedMad_sub_oracleMad_expansion
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {γ f0 : ℝ} (hf0 : 0 < f0) {γHat γBar Q : ℕ → Ω → ℝ}
    (hdeg : IsLittleOInProb P (-1) (fun n ω ↦
      (γHat n ω - γBar n ω) + γ * ((Q n ω / (n : ℝ)) / (4 * f0))))
    (hγHat_cons : IsLittleOInProb P 0 (fun n ω ↦ γHat n ω - γ)) :
    IsLittleOInProb P (-1) (fun n ω ↦
      (biasReducedMad p n f0 (γHat n ω) - γBar n ω) -
        (γ / (4 * (n : ℝ) * f0)) * ((p : ℝ) - Q n ω)) := by
  have hc_zero : Tendsto (fun n : ℕ ↦ biasCorrection p n f0) atTop (𝓝 0) :=
    tendsto_biasCorrection_zero p f0
  have hden : Tendsto (fun n : ℕ ↦ 1 - biasCorrection p n f0) atTop (𝓝 1) := by
    simpa [sub_zero] using tendsto_const_nhds.sub hc_zero
  have hinv : Tendsto (fun n : ℕ ↦ (1 - biasCorrection p n f0)⁻¹) atTop (𝓝 1) := by
    simpa [inv_one] using hden.inv₀ one_ne_zero
  have hne : ∀ᶠ n : ℕ in atTop, 1 - biasCorrection p n f0 ≠ 0 :=
    hden.eventually_ne one_ne_zero
  have ha1 : Tendsto (fun n : ℕ ↦
      (n : ℝ) * (biasCorrection p n f0 / (1 - biasCorrection p n f0)))
      atTop (𝓝 ((p : ℝ) / (4 * f0))) := by
    have hconst : Tendsto (fun n : ℕ ↦ ((p : ℝ) / (4 * f0)) * (1 - biasCorrection p n f0)⁻¹)
        atTop (𝓝 ((p : ℝ) / (4 * f0))) := by
      simpa [mul_one] using hinv.const_mul ((p : ℝ) / (4 * f0))
    refine hconst.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    rw [biasCorrection_def]
    field_simp [hn_ne, hf0.ne']
  have ha2 : Tendsto (fun n : ℕ ↦
      (n : ℝ) * (biasCorrection p n f0 ^ 2 / (1 - biasCorrection p n f0)) * γ)
      atTop (𝓝 0) := by
    have hprod : Tendsto (fun n : ℕ ↦
        ((p : ℝ) / (4 * f0)) * biasCorrection p n f0 * (1 - biasCorrection p n f0)⁻¹ * γ)
        atTop (𝓝 0) := by
      have h1 := (hc_zero.const_mul ((p : ℝ) / (4 * f0))).mul hinv
      simpa [mul_zero, zero_mul] using h1.mul_const γ
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    rw [biasCorrection_def]
    field_simp [hn_ne, hf0.ne']
  have ht1 : IsLittleOInProb P 0 (fun n ω ↦
      (n : ℝ) * ((γHat n ω - γBar n ω) + γ * ((Q n ω / (n : ℝ)) / (4 * f0)))) :=
    isLittleOInProb_neg_one_iff.mp hdeg
  have ht2 : IsLittleOInProb P 0 (fun n ω ↦
      ((n : ℝ) * (biasCorrection p n f0 / (1 - biasCorrection p n f0))) * (γHat n ω - γ)) :=
    isLittleOInProb_zero_mul_det ha1 hγHat_cons
  have ht3 : IsLittleOInProb P 0 (fun n _ ↦
      (n : ℝ) * (biasCorrection p n f0 ^ 2 / (1 - biasCorrection p n f0)) * γ) :=
    isLittleOInProb_zero_of_tendsto_zero ha2
  have hsum := (ht1.add ht2).add ht3
  rw [isLittleOInProb_def] at hsum
  rw [isLittleOInProb_neg_one_iff, isLittleOInProb_def]
  intro ε hε
  refine (hsum ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1, hne] with n hn hden_ne
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  congr 1; ext ω
  have halg : (n : ℝ) * ((γHat n ω - γBar n ω) + γ * ((Q n ω / (n : ℝ)) / (4 * f0))) +
      (n : ℝ) * (biasCorrection p n f0 / (1 - biasCorrection p n f0)) * (γHat n ω - γ) +
      (n : ℝ) * (biasCorrection p n f0 ^ 2 / (1 - biasCorrection p n f0)) * γ =
      (n : ℝ) * ((biasReducedMad p n f0 (γHat n ω) - γBar n ω) -
        (γ / (4 * (n : ℝ) * f0)) * ((p : ℝ) - Q n ω)) := by
    rw [biasReducedMad_def]
    have hsplit : γHat n ω / (1 - biasCorrection p n f0) - γHat n ω -
        biasCorrection p n f0 * γ =
        (biasCorrection p n f0 / (1 - biasCorrection p n f0)) * (γHat n ω - γ) +
          (biasCorrection p n f0 ^ 2 / (1 - biasCorrection p n f0)) * γ := by
      field_simp [hden_ne]
      ring
    have hlin : (γ / (4 * (n : ℝ) * f0)) * ((p : ℝ) - Q n ω) =
        biasCorrection p n f0 * γ - γ * ((Q n ω / (n : ℝ)) / (4 * f0)) := by
      rw [biasCorrection_def]
      field_simp [hn_ne, hf0.ne']
    rw [hlin]
    linear_combination (n : ℝ) * (-hsplit)
  simp only [Set.mem_ofPred_eq, halg]

/-! ### Empirical bias-reduced estimator `γ̌` -/

/-- When `f̂(0) = f(0) + o_p(1)` with `f(0) > 0`, the empirical bias correction satisfies
`ĉ_n - c_n = o_p(n⁻¹)`. -/
theorem empiricalBiasCorrection_sub_biasCorrection
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {p : ℕ}
    {f0 : ℝ} (hf0 : 0 < f0) {fHat0 : ℕ → Ω → ℝ}
    (hfHat : IsLittleOInProb P 0 (fun n ω ↦ fHat0 n ω - f0)) :
    IsLittleOInProb P (-1) (fun n ω ↦
      empiricalBiasCorrection p n (fHat0 n ω) - biasCorrection p n f0) := by
  have hinv_diff : IsLittleOInProb P 0 (fun n ω ↦ (fHat0 n ω)⁻¹ - f0⁻¹) := by
    rw [isLittleOInProb_def] at hfHat ⊢
    intro ε hε
    let δ : ℝ := min (f0 / 2) (ε * f0 ^ 2 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hf0) (by positivity)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_)
      (hfHat δ hδ_pos)
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.rpow_zero, div_one] at hω ⊢
    by_contra! hle
    have hδ1 : δ ≤ f0 / 2 := min_le_left _ _
    have hδ2 : δ ≤ ε * f0 ^ 2 / 2 := min_le_right _ _
    have hfHat_ge : f0 / 2 ≤ fHat0 n ω := by
      have h1 : -(fHat0 n ω - f0) ≤ |fHat0 n ω - f0| := neg_le_abs _
      linarith
    have hfHat_pos : 0 < fHat0 n ω := lt_of_lt_of_le (half_pos hf0) hfHat_ge
    have hdiff_eq : |(fHat0 n ω)⁻¹ - f0⁻¹| = |fHat0 n ω - f0| / (fHat0 n ω * f0) := by
      have hsub : (fHat0 n ω)⁻¹ - f0⁻¹ = -(fHat0 n ω - f0) / (fHat0 n ω * f0) := by
        field_simp [hfHat_pos.ne', hf0.ne']
        ring
      rw [hsub, abs_div, abs_neg, abs_of_pos (mul_pos hfHat_pos hf0)]
    have hden_ge : f0 ^ 2 / 2 ≤ fHat0 n ω * f0 := by nlinarith
    have hbound : |(fHat0 n ω)⁻¹ - f0⁻¹| ≤ ε := by
      rw [hdiff_eq]
      rw [div_le_iff₀ (mul_pos hfHat_pos hf0)]
      nlinarith
    linarith
  have hscaled := hinv_diff.const_mul ((p : ℝ) / 4)
  rw [isLittleOInProb_def] at hscaled
  rw [isLittleOInProb_neg_one_iff, isLittleOInProb_def]
  intro ε hε
  refine (hscaled ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  congr 1; ext ω
  have halg : ((p : ℝ) / 4) * ((fHat0 n ω)⁻¹ - f0⁻¹) =
      (n : ℝ) * (empiricalBiasCorrection p n (fHat0 n ω) - biasCorrection p n f0) := by
    rw [empiricalBiasCorrection_def, biasCorrection_def]
    by_cases hf : fHat0 n ω = 0
    · rw [hf]
      simp only [mul_zero, div_zero, inv_zero, zero_sub]
      field_simp [hn_ne, hf0.ne']
    · field_simp [hn_ne, hf0.ne', hf]
  simp only [Set.mem_ofPred_eq, halg]

/-- Asymptotic equivalence of the empirical and exact bias-reduced estimators up to `o_p(n⁻¹)`:
when `f̂(0) = f(0) + o_p(1)` with `f(0) > 0` and `γ̂_n = O_p(1)`, we have
`γ̌_n - γ̃_n = o_p(n⁻¹)`. -/
theorem empiricalBiasReducedMad_sub_biasReducedMad
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {f0 : ℝ} (hf0 : 0 < f0) {fHat0 γHat : ℕ → Ω → ℝ}
    (hfHat : IsLittleOInProb P 0 (fun n ω ↦ fHat0 n ω - f0))
    (hγHat_tight : IsTightInProb P γHat) :
    IsLittleOInProb P (-1) (fun n ω ↦
      empiricalBiasReducedMad p n (fHat0 n ω) (γHat n ω) -
        biasReducedMad p n f0 (γHat n ω)) := by
  have hc_diff : IsLittleOInProb P 0 (fun n ω ↦
      (n : ℝ) * (empiricalBiasCorrection p n (fHat0 n ω) - biasCorrection p n f0)) :=
    isLittleOInProb_neg_one_iff.mp (empiricalBiasCorrection_sub_biasCorrection hf0 hfHat)
  have hc_zero : Tendsto (fun n : ℕ ↦ biasCorrection p n f0) atTop (𝓝 0) :=
    tendsto_biasCorrection_zero p f0
  have hc_small : ∀ᶠ n : ℕ in atTop, |biasCorrection p n f0| ≤ 1 / 4 := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc_zero (1 / 4) (by norm_num)
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    exact (by simpa [Real.dist_eq] using hN n hn : |biasCorrection p n f0| < 1 / 4).le
  have hinv_diff : IsLittleOInProb P (-1) (fun n ω ↦
      (1 - empiricalBiasCorrection p n (fHat0 n ω))⁻¹ - (1 - biasCorrection p n f0)⁻¹) := by
    rw [isLittleOInProb_def] at hc_diff
    rw [isLittleOInProb_neg_one_iff, isLittleOInProb_def]
    intro ε hε
    let δ : ℝ := min (1 / 4) (ε / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hc_diff δ hδ_pos)
    filter_upwards [eventually_ge_atTop 1, hc_small] with n hn hcn
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.rpow_zero, div_one] at hω ⊢
    by_contra! hle
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le one_pos hn_ge1
    set cHat : ℝ := empiricalBiasCorrection p n (fHat0 n ω)
    set c : ℝ := biasCorrection p n f0
    have hmul_le : (n : ℝ) * |cHat - c| ≤ δ := by
      rwa [abs_mul, abs_of_pos hn_pos] at hle
    have hdiff_le : |cHat - c| ≤ 1 / 4 := by
      have h1 : |cHat - c| ≤ (n : ℝ) * |cHat - c| :=
        le_mul_of_one_le_left (abs_nonneg _) hn_ge1
      exact h1.trans (hmul_le.trans (min_le_left _ _))
    have hc_le : c ≤ 1 / 4 := (le_abs_self c).trans hcn
    have hcHat_le : cHat ≤ 1 / 2 := by
      have h1 : cHat - c ≤ |cHat - c| := le_abs_self _
      linarith
    have h1_c_ge : (1 / 2 : ℝ) ≤ 1 - c := by linarith
    have h1_cHat_ge : (1 / 2 : ℝ) ≤ 1 - cHat := by linarith
    have h1_c_pos : 0 < 1 - c := by linarith
    have h1_cHat_pos : 0 < 1 - cHat := by linarith
    have hinv_eq : |(1 - cHat)⁻¹ - (1 - c)⁻¹| = |cHat - c| / ((1 - cHat) * (1 - c)) := by
      have hsub : (1 - cHat)⁻¹ - (1 - c)⁻¹ = (cHat - c) / ((1 - cHat) * (1 - c)) := by
        field_simp [h1_cHat_pos.ne', h1_c_pos.ne']
        ring
      rw [hsub, abs_div, abs_of_pos (mul_pos h1_cHat_pos h1_c_pos)]
    have hinv_le : |(1 - cHat)⁻¹ - (1 - c)⁻¹| ≤ 4 * |cHat - c| := by
      rw [hinv_eq, div_le_iff₀ (mul_pos h1_cHat_pos h1_c_pos)]
      have hprod_ge : (1 / 4 : ℝ) ≤ (1 - cHat) * (1 - c) := by nlinarith
      nlinarith [abs_nonneg (cHat - c)]
    have hfinal : |(n : ℝ) * ((1 - cHat)⁻¹ - (1 - c)⁻¹)| ≤ ε := by
      rw [abs_mul, abs_of_pos hn_pos]
      have hδ2 : δ ≤ ε / 4 := min_le_right _ _
      nlinarith
    linarith
  have hprod := hγHat_tight.mul_isLittleOInProb hinv_diff
  have hfun : (fun n ω ↦ empiricalBiasReducedMad p n (fHat0 n ω) (γHat n ω) -
        biasReducedMad p n f0 (γHat n ω)) =
      fun n ω ↦ γHat n ω * ((1 - empiricalBiasCorrection p n (fHat0 n ω))⁻¹ -
        (1 - biasCorrection p n f0)⁻¹) := by
    ext n ω
    rw [empiricalBiasReducedMad_def, biasReducedMad_def]
    ring
  rwa [hfun]

/-- Combined stochastic expansion of the empirical bias-reduced estimator `γ̌_n`:
`γ̌_n - γ̄_n = (γ / (4 n f0)) (p - Q_n) + o_p(n⁻¹)`. -/
theorem empiricalBiasReducedMad_sub_oracleMad_expansion
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}
    {γ f0 : ℝ} (hf0 : 0 < f0) {γHat γBar Q fHat0 : ℕ → Ω → ℝ}
    (hdeg : IsLittleOInProb P (-1) (fun n ω ↦
      (γHat n ω - γBar n ω) + γ * ((Q n ω / (n : ℝ)) / (4 * f0))))
    (hγHat_cons : IsLittleOInProb P 0 (fun n ω ↦ γHat n ω - γ))
    (hfHat : IsLittleOInProb P 0 (fun n ω ↦ fHat0 n ω - f0)) :
    IsLittleOInProb P (-1) (fun n ω ↦
      (empiricalBiasReducedMad p n (fHat0 n ω) (γHat n ω) - γBar n ω) -
        (γ / (4 * (n : ℝ) * f0)) * ((p : ℝ) - Q n ω)) := by
  have hγHat_tight : IsTightInProb P γHat :=
    isTightInProb_of_sub_const_isLittleOInProb hγHat_cons
  have h1 := empiricalBiasReducedMad_sub_biasReducedMad (p := p) hf0 hfHat hγHat_tight
  have h2 := biasReducedMad_sub_oracleMad_expansion (p := p) hf0 hdeg hγHat_cons
  have hfun : (fun n ω ↦
      (empiricalBiasReducedMad p n (fHat0 n ω) (γHat n ω) - γBar n ω) -
        (γ / (4 * (n : ℝ) * f0)) * ((p : ℝ) - Q n ω)) =
      fun n ω ↦
        (empiricalBiasReducedMad p n (fHat0 n ω) (γHat n ω) - biasReducedMad p n f0 (γHat n ω)) +
          ((biasReducedMad p n f0 (γHat n ω) - γBar n ω) -
            (γ / (4 * (n : ℝ) * f0)) * ((p : ℝ) - Q n ω)) := by
    ext n ω
    ring
  rw [hfun]
  exact h1.add h2

end Papers.arxiv_2210_03622
