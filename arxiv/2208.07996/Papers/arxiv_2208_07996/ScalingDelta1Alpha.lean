module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.ScalingDelta1Helpers

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Leading Linearized Term and Sample-Average Fourth-Power Bound for $\delta_1^2$

This module formalizes the orthogonalized decomposition $\delta_1^2 = \alpha + \beta$ for the
first-order bootstrap scaling fluctuation $\delta_1$, the integrability of $\alpha$ and
$\beta$ under `sampleLaw μ n`, and the $O(n^{-1})$ second-moment bound on
$F(\bar{\mathbf{x}})^4 - F(\mathbf{x}^*)^4$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.scaleAlpha`, `Papers.arxiv_2208_07996.scaleBeta`:
  leading linearized term $\alpha$ and denominator-perturbation remainder $\beta$ in $\delta_1^2$.
- `Papers.arxiv_2208_07996.scaleDelta1_sq_eq_alpha_add_beta`:
  pointwise identity $\delta_1^2 = \alpha + \beta$.
- `Papers.arxiv_2208_07996.integrable_bootstrapMultiExpect_scaleAlpha`,
  `Papers.arxiv_2208_07996.integrable_bootstrapMultiExpect_scaleBeta`:
  integrability of the conditional bootstrap expectations of $\alpha$ and $\beta$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:est_delta1_2}` (§7.2.4, lines 1359–1446): `scaleAlpha`, `scaleBeta`,
  `scaleDelta1_sq_eq_alpha_add_beta`, `integrable_bootstrapMultiExpect_scaleAlpha`,
  `integrable_bootstrapMultiExpect_scaleBeta`.
-/

public section

namespace Papers.arxiv_2208_07996

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

/-! ### Decomposition $\delta_1^2 = \alpha + \beta$ and Sample-Average Moment Bound -/

/-- Leading term $\alpha$ obtained by replacing the sample-dependent denominator in
$\delta_1^2$ with $F(\mathbf{x}^*)^4$. -/
noncomputable def scaleAlpha {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) : ℝ :=
  (scalingS1 F x k *
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) -
    scalingS2 F x k *
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ^ 2 /
    (F (xStar μ)) ^ 4

/-- Defining formula for `scaleAlpha`. -/
lemma scaleAlpha_def {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) :
    scaleAlpha F μ x k =
      (scalingS1 F x k *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) -
        scalingS2 F x k *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ^ 2 /
        (F (xStar μ)) ^ 4 := by
  rfl

/-- Remainder term $\beta = \delta_1^2 - \alpha$ capturing the denominator perturbation. -/
noncomputable def scaleBeta {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) : ℝ :=
  ((F (sampleAvg x)) ^ 4 * (F (xStar μ)) ^ 4 -
      (bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 4) /
    ((bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 4 *
      (F (xStar μ)) ^ 4) *
    (scalingS1 F x k *
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) -
      scalingS2 F x k *
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ^ 2

/-- Defining formula for `scaleBeta`. -/
lemma scaleBeta_def {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) :
    scaleBeta F μ x k =
      ((F (sampleAvg x)) ^ 4 * (F (xStar μ)) ^ 4 -
          (bootstrapSingleExpect
            (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 4) /
        ((bootstrapSingleExpect
            (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 4 *
          (F (xStar μ)) ^ 4) *
        (scalingS1 F x k *
            bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) -
          scalingS2 F x k *
            bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ^ 2 := by
  rfl

/-- Pointwise decomposition $\delta_1^2 = \alpha + \beta$ under `HasPositiveLowerBound F`. -/
lemma scaleDelta1_sq_eq_alpha_add_beta {d n K : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpos : HasPositiveLowerBound F)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) :
    (scaleDelta1 F x k) ^ 2 = scaleAlpha F μ x k + scaleBeta F μ x k := by
  rcases (hasPositiveLowerBound_iff F).mp hpos with ⟨B, hB, hFB⟩
  have hE2_ne := ((sq_pos_of_pos hB).trans_le (bootstrapSingleExpect_F_sq_ge hn hB hFB x)).ne'
  have hFs_ne := (hB.trans_le (hFB (xStar μ))).ne'
  rw [scaleDelta1_def, scaleAlpha_def, scaleBeta_def]
  field_simp [hE2_ne, hFs_ne]
  ring

/-- Integrability of the conditional bootstrap expectation of `scaleAlpha` under the sample law. -/
lemma integrable_bootstrapMultiExpect_scaleAlpha {d n K : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) :
    Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ scaleAlpha F μ x k))
      (sampleLaw μ n) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  rcases continuous_bootstrapExpect_pair (n := n) hF_cont with ⟨hE1_c, hE2_c⟩
  let E₁ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x ↦ bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))
  let E₂ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x ↦ bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)
  let Φ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦ (E₂ x) ^ 2 + (E₁ x) ^ 2
  let Ψ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x ↦ bootstrapMultiExpect
      (fun k : Fin K → Fin n → Fin n ↦ (scalingS1 F x k) ^ 2 + (scalingS2 F x k) ^ 2)
  have hΦ_cont : Continuous Φ := (hE2_c.pow 2).add (hE1_c.pow 2)
  have hΨ_cont : Continuous Ψ := continuous_bootstrapMultiExpect fun k ↦
    ((continuous_scalingS1 hF_cont k).pow 2).add ((continuous_scalingS2 hF_cont k).pow 2)
  have hΦ2 : Integrable (fun x ↦ (Φ x) ^ 2) (sampleLaw μ n) := by
    have hE2_4 := integrable_bootstrapSingleExpect_F_pow_two_pow hn 2 2 (by omega) hF hμ
    have hE1_4 := integrable_bootstrapSingleExpect_F_pow_two_pow hn 1 2 (by omega) hF hμ
    have hΦ_asm : AEStronglyMeasurable (fun x ↦ (Φ x) ^ 2) (sampleLaw μ n) :=
      (hΦ_cont.pow 2).aestronglyMeasurable
    refine (scaleDelta_integrable_add_fn (hE2_4.const_mul 2) (hE1_4.const_mul 2)).mono' hΦ_asm
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [pow_one, show (2 ^ 2 : ℕ) = 4 by rfl]
    dsimp [Φ, E₁, E₂]
    exact (add_sq_le ((E₂ x) ^ 2) ((E₁ x) ^ 2)).trans_eq (by ring)
  have hΨ2 : Integrable (fun x ↦ (Ψ x) ^ 2) (sampleLaw μ n) := by
    have hΨ_asm : AEStronglyMeasurable (fun x ↦ (Ψ x) ^ 2) (sampleLaw μ n) :=
      (hΨ_cont.pow 2).aestronglyMeasurable
    refine ((scaleDelta_integrable_add_fn
        (integrable_bootstrapMultiExpect_scalingS1_pow (K := K) hF hμ 4)
        (integrable_bootstrapMultiExpect_scalingS2_pow (K := K) hF hμ 4)).const_mul 2).mono'
      hΨ_asm (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := scaleDelta_sq_bootstrapMultiExpect_le
      (fun k : Fin K → Fin n → Fin n ↦ (scalingS1 F x k) ^ 2 + (scalingS2 F x k) ^ 2)
    have h2 : bootstrapMultiExpect
        (fun k : Fin K → Fin n → Fin n ↦ ((scalingS1 F x k) ^ 2 + (scalingS2 F x k) ^ 2) ^ 2) ≤
        2 * (bootstrapMultiExpect
            (fun k : Fin K → Fin n → Fin n ↦ (scalingS1 F x k) ^ 4) +
          bootstrapMultiExpect
            (fun k : Fin K → Fin n → Fin n ↦ (scalingS2 F x k) ^ 4)) := by
      rw [← bootstrapMultiExpect_add, ← bootstrapMultiExpect_const_mul]
      refine bootstrapMultiExpect_mono fun k ↦ ?_
      exact (add_sq_le ((scalingS1 F x k) ^ 2) ((scalingS2 F x k) ^ 2)).trans_eq (by ring)
    dsimp [Ψ]; linarith
  have hΦ_asm : AEStronglyMeasurable (fun x ↦ Φ x) (sampleLaw μ n) :=
    hΦ_cont.aestronglyMeasurable
  have hΨ_asm : AEStronglyMeasurable (fun x ↦ Ψ x) (sampleLaw μ n) :=
    hΨ_cont.aestronglyMeasurable
  have hdom :=
    ((scaleDelta_integrable_mul_of_integrable_sq hΦ_asm hΨ_asm hΦ2 hΨ2).const_mul 2).const_mul
      ((F (xStar μ) ^ 4)⁻¹)
  have hcont_a : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ scaleAlpha F μ x k)) :=
    continuous_bootstrapMultiExpect fun k ↦
      ((((continuous_scalingS1 hF_cont k).mul hE2_c).sub
        ((continuous_scalingS2 hF_cont k).mul hE1_c)).pow 2).div_const _
  refine hdom.mono' hcont_a.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ scaleAlpha F μ x k) := by
    rw [bootstrapMultiExpect_def]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
    dsimp [scaleAlpha]; positivity
  rw [Real.norm_of_nonneg hnn]
  have hrhs : (F (xStar μ) ^ 4)⁻¹ * (2 * (Φ x * Ψ x)) =
      bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦
        (F (xStar μ) ^ 4)⁻¹ * (2 * (Φ x * ((scalingS1 F x k) ^ 2 + (scalingS2 F x k) ^ 2)))) := by
    dsimp [Ψ]
    rw [bootstrapMultiExpect_const_mul, bootstrapMultiExpect_const_mul,
      bootstrapMultiExpect_const_mul]
  rw [hrhs]
  refine bootstrapMultiExpect_mono fun k ↦ ?_
  dsimp [scaleAlpha, Φ]
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [sq_nonneg (scalingS1 F x k * E₂ x + scalingS2 F x k * E₁ x),
    sq_nonneg (E₂ x * scalingS2 F x k), sq_nonneg (E₁ x * scalingS1 F x k)]

/-- Integrability of the conditional bootstrap expectation of `scaleBeta` under the sample law. -/
lemma integrable_bootstrapMultiExpect_scaleBeta {d n K : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (hpos : HasPositiveLowerBound F) :
    Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ scaleBeta F μ x k))
      (sampleLaw μ n) := by
  have heq : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ scaleBeta F μ x k)) =
      fun x ↦ bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scaleDelta1 F x k) ^ 2) -
        bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ scaleAlpha F μ x k) := by
    funext x
    rw [← bootstrapMultiExpect_sub]
    congr 1; funext k
    linarith [scaleDelta1_sq_eq_alpha_add_beta hn μ hpos x k]
  rw [heq]
  exact (integrable_bootstrapMultiExpect_scaleDelta1_sq hn hF hμ hpos).sub
    (integrable_bootstrapMultiExpect_scaleAlpha hn μ hF hμ)

/-- Second-moment bound $\mathbb{E}[(F(\bar{\mathbf{x}})^4 - F(\mathbf{x}^*)^4)^2] \le C n^{-1}$
under `HasBoundedFourthDeriv` and `HasFiniteMomentsAllOrders`. -/
lemma integral_F_sampleAvg_pow_four_sub_xStar_sq_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d), ((F (sampleAvg x)) ^ 4 - (F (xStar μ)) ^ 4) ^ 2
        ∂sampleLaw μ n ≤ C / (n : ℝ) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  obtain ⟨C₁, hC1_0, hC1⟩ := exists_abs_sub_le_of_hasBoundedFourthDeriv hF (xStar μ)
  obtain ⟨A₄, hA4_0, hA4⟩ := sampleAvg_sub_xStar_pow_two_mul_bound (m := 2) (by omega) μ hμ
  obtain ⟨A₁₆, hA16_0, hA16⟩ := sampleAvg_sub_xStar_pow_two_mul_bound (m := 8) (by omega) μ hμ
  obtain ⟨M₁₂, hM12_0, hM12⟩ := sample_and_bootstrap_F_moments_bound (l := 12) (by omega) μ hF hμ
  let Fstar := F (xStar μ)
  let C_F4 : ℝ := 8 * C₁ ^ 4 * (A₄ + A₁₆)
  let C_F12 : ℝ := 2 * M₁₂ + 2 * Fstar ^ 12
  refine ⟨8 * Real.sqrt C_F4 * Real.sqrt C_F12,
    by dsimp [C_F4, C_F12]; positivity, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hFbar_c : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ F (sampleAvg x)) :=
    hF_cont.comp continuous_sampleAvg
  have hi_avg4 := integrable_norm_sampleAvg_sub_xStar_pow (n := n)
    (hμ.integrable_norm_sub_xStar_pow 4) le_rfl
  have hi_avg16 := integrable_norm_sampleAvg_sub_xStar_pow (n := n)
    (hμ.integrable_norm_sub_xStar_pow 16) le_rfl
  have hU1_pt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      ((F (sampleAvg x) - Fstar) ^ 2) ^ 2 ≤
        8 * C₁ ^ 4 * (‖sampleAvg x - xStar μ‖ ^ 4 + ‖sampleAvg x - xStar μ‖ ^ 16) := fun x ↦ by
    have h := hC1 (xStar μ) (sampleAvg x)
    rw [sub_self, norm_zero, zero_pow (by omega : 3 ≠ 0), add_zero] at h
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h 4
    rw [abs_pow_two_mul _ 2] at h4
    have h13 : (1 + ‖sampleAvg x - xStar μ‖ ^ 3) ^ 4 ≤
        8 * (1 + ‖sampleAvg x - xStar μ‖ ^ 12) := by
      have ha : (1 + ‖sampleAvg x - xStar μ‖ ^ 3) ^ 2 ≤
          2 * (1 + ‖sampleAvg x - xStar μ‖ ^ 6) := by
        nlinarith [sq_nonneg (1 - ‖sampleAvg x - xStar μ‖ ^ 3)]
      have hb := pow_le_pow_left₀ (sq_nonneg _) ha 2
      nlinarith [sq_nonneg (1 - ‖sampleAvg x - xStar μ‖ ^ 6),
        show ((1 + ‖sampleAvg x - xStar μ‖ ^ 3) ^ 2) ^ 2 =
          (1 + ‖sampleAvg x - xStar μ‖ ^ 3) ^ 4 by ring]
    calc ((F (sampleAvg x) - Fstar) ^ 2) ^ 2 = (F (sampleAvg x) - Fstar) ^ 4 := by ring
      _ ≤ C₁ ^ 4 * ‖sampleAvg x - xStar μ‖ ^ 4 * (1 + ‖sampleAvg x - xStar μ‖ ^ 3) ^ 4 :=
          h4.trans_eq (by ring)
      _ ≤ C₁ ^ 4 * ‖sampleAvg x - xStar μ‖ ^ 4 * (8 * (1 + ‖sampleAvg x - xStar μ‖ ^ 12)) :=
          mul_le_mul_of_nonneg_left h13 (by positivity)
      _ = 8 * C₁ ^ 4 * (‖sampleAvg x - xStar μ‖ ^ 4 + ‖sampleAvg x - xStar μ‖ ^ 16) := by ring
  have hFsub_asm : AEStronglyMeasurable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (F (sampleAvg x) - Fstar) ^ 2)
      (sampleLaw μ n) := ((hFbar_c.sub continuous_const).pow 2).aestronglyMeasurable
  have hFadd_asm : AEStronglyMeasurable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (F (sampleAvg x)) ^ 6 + Fstar ^ 6)
      (sampleLaw μ n) := ((hFbar_c.pow 6).add continuous_const).aestronglyMeasurable
  have hU1_asm : AEStronglyMeasurable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ((F (sampleAvg x) - Fstar) ^ 2) ^ 2)
      (sampleLaw μ n) := (((hFbar_c.sub continuous_const).pow 2).pow 2).aestronglyMeasurable
  have hU1_int : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ((F (sampleAvg x) - Fstar) ^ 2) ^ 2)
      (sampleLaw μ n) := by
    refine ((scaleDelta_integrable_add_fn hi_avg4 hi_avg16).const_mul (8 * C₁ ^ 4)).mono' hU1_asm
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hU1_pt x
  have hU1_le : ∫ x, ((F (sampleAvg x) - Fstar) ^ 2) ^ 2 ∂sampleLaw μ n ≤
      C_F4 / (n : ℝ) ^ 2 := by
    have hmono := integral_mono hU1_int
      ((scaleDelta_integrable_add_fn hi_avg4 hi_avg16).const_mul (8 * C₁ ^ 4)) hU1_pt
    rw [integral_const_mul, integral_add hi_avg4 hi_avg16] at hmono
    have h16_n2 : ∫ x, ‖sampleAvg x - xStar μ‖ ^ 16 ∂sampleLaw μ n ≤ A₁₆ / (n : ℝ) ^ 2 :=
      (hA16 n hn).trans (div_le_div_of_nonneg_left hA16_0 (by positivity)
        (pow_le_pow_right₀ hn1 (by omega : 2 ≤ 8)))
    have h4_n2 := hA4 n hn
    dsimp [C_F4]
    calc ∫ x, ((F (sampleAvg x) - Fstar) ^ 2) ^ 2 ∂sampleLaw μ n
        ≤ 8 * C₁ ^ 4 * (A₄ / (n : ℝ) ^ 2 + A₁₆ / (n : ℝ) ^ 2) :=
          hmono.trans (mul_le_mul_of_nonneg_left (add_le_add h4_n2 h16_n2) (by positivity))
      _ = 8 * C₁ ^ 4 * (A₄ + A₁₆) / (n : ℝ) ^ 2 := by ring
  have hV1_asm : AEStronglyMeasurable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ((F (sampleAvg x)) ^ 6 + Fstar ^ 6) ^ 2)
      (sampleLaw μ n) := (((hFbar_c.pow 6).add continuous_const).pow 2).aestronglyMeasurable
  have hV1_dom : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        2 * (F (sampleAvg x)) ^ 12 + 2 * Fstar ^ 12)
      (sampleLaw μ n) :=
    scaleDelta_integrable_add_fn ((integrable_F_sampleAvg_pow (n := n) hF hμ 12).const_mul 2)
      (integrable_const (2 * Fstar ^ 12))
  have hV1_int : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ((F (sampleAvg x)) ^ 6 + Fstar ^ 6) ^ 2)
      (sampleLaw μ n) := by
    refine hV1_dom.mono' hV1_asm (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (add_sq_le ((F (sampleAvg x)) ^ 6) (Fstar ^ 6)).trans_eq (by ring)
  have hV1_le : ∫ x, ((F (sampleAvg x)) ^ 6 + Fstar ^ 6) ^ 2 ∂sampleLaw μ n ≤ C_F12 := by
    have hmono := integral_mono hV1_int hV1_dom fun x ↦
      (add_sq_le ((F (sampleAvg x)) ^ 6) (Fstar ^ 6)).trans_eq (by ring)
    rw [integral_add ((integrable_F_sampleAvg_pow (n := n) hF hμ 12).const_mul 2)
      (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
    have hm12 : ∫ x, (F (sampleAvg x)) ^ 12 ∂sampleLaw μ n ≤ M₁₂ := by
      have heq : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (F (sampleAvg x)) ^ 12) =
          fun x ↦ |F (sampleAvg x)| ^ 12 := by
        funext x; rw [abs_pow_two_mul _ 6]
      rw [heq]; exact (hM12 n hn).1
    dsimp [C_F12]; linarith
  have ha_sq_asm : AEStronglyMeasurable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ((F (sampleAvg x)) ^ 4 - Fstar ^ 4) ^ 2)
      (sampleLaw μ n) := (((hFbar_c.pow 4).sub continuous_const).pow 2).aestronglyMeasurable
  have ha_sq_int : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ ((F (sampleAvg x)) ^ 4 - Fstar ^ 4) ^ 2)
      (sampleLaw μ n) := by
    have hprod :=
      (scaleDelta_integrable_mul_of_integrable_sq
        hFsub_asm hFadd_asm hU1_int hV1_int).const_mul 8
    refine hprod.mono' ha_sq_asm (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_four_sub_pow_four_sq_le (F (sampleAvg x)) Fstar).trans_eq (by ring)
  have hcs := integral_abs_mul_le_sqrt hFsub_asm hFadd_asm hU1_int hV1_int
  have hmono := integral_mono ha_sq_int
    ((scaleDelta_integrable_mul_of_integrable_sq
      hFsub_asm hFadd_asm hU1_int hV1_int).norm.const_mul 8)
    fun x ↦ by
      have h1 := pow_four_sub_pow_four_sq_le (F (sampleAvg x)) Fstar
      have h2 := le_abs_self ((F (sampleAvg x) - Fstar) ^ 2 * ((F (sampleAvg x)) ^ 6 + Fstar ^ 6))
      rw [Real.norm_eq_abs]
      nlinarith
  rw [integral_const_mul] at hmono
  have hs1 : Real.sqrt (∫ x, ((F (sampleAvg x) - Fstar) ^ 2) ^ 2 ∂sampleLaw μ n) ≤
      Real.sqrt C_F4 / (n : ℝ) := by
    have h := Real.sqrt_le_sqrt hU1_le
    rwa [Real.sqrt_div (by dsimp [C_F4]; positivity), Real.sqrt_sq hn_pos.le] at h
  have hs2 : Real.sqrt (∫ x, ((F (sampleAvg x)) ^ 6 + Fstar ^ 6) ^ 2 ∂sampleLaw μ n) ≤
      Real.sqrt C_F12 := Real.sqrt_le_sqrt hV1_le
  calc ∫ x, ((F (sampleAvg x)) ^ 4 - Fstar ^ 4) ^ 2 ∂sampleLaw μ n
      ≤ 8 * (Real.sqrt C_F4 / (n : ℝ) * Real.sqrt C_F12) :=
        hmono.trans (mul_le_mul_of_nonneg_left
          (hcs.trans (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity))) (by norm_num))
    _ = 8 * Real.sqrt C_F4 * Real.sqrt C_F12 / (n : ℝ) := by ring

end Papers.arxiv_2208_07996
