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

public import Papers.arxiv_2208_07996.ScalingDelta1Alpha

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Denominator Perturbation Bounds for the First-Order Scaling Fluctuation

This module formalizes the $O(n^{-1})$ second-moment estimate for the fourth power of the
conditional second bootstrap moment of $F(\tilde{\mathbf{x}})$ around $F(\mathbf{x}^*)^8$, as
well as the integrability and $O(n^{-1})$ $L^2$-bound for the denominator-perturbation factor
$F(\bar{\mathbf{x}})^4 F(\mathbf{x}^*)^4 - \mathbb{E}_{\tilde{\mathbf{x}}}[F^2]^4$ in
`scaleBeta`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.integrable_F_pow_four_sub_E2_pow_four_sq`:
  integrability of $(F(\bar{\mathbf{x}})^4 F(\mathbf{x}^*)^4 -
  \mathbb{E}_{\tilde{\mathbf{x}}}[F^2]^4)^2$ under `sampleLaw μ n`.
- `Papers.arxiv_2208_07996.integral_F_pow_four_sub_E2_pow_four_sq_le`:
  $O(n^{-1})$ upper bound on the second moment of the denominator-perturbation factor.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:est_delta1_2}` (§7.2.4, lines 1359–1446): denominator-perturbation moment bounds
  for `est_scaleDelta1_beta`.
-/

public section

namespace Papers.arxiv_2208_07996

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

/-! ### Denominator Perturbation Second-Moment Bounds -/

private lemma integral_E2_pow_four_sub_xStar_sq_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        ((bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 4 -
          (F (xStar μ) ^ 2) ^ 4) ^ 2 ∂sampleLaw μ n ≤ C / (n : ℝ) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  obtain ⟨C₂, hC2_0, hC2⟩ := exists_sq_sub_sq_le_of_hasBoundedFourthDeriv hF (xStar μ)
  obtain ⟨A₄, hA4_0, hA4⟩ := sampleAvg_sub_xStar_pow_two_mul_bound (m := 2) (by omega) μ hμ
  obtain ⟨A₃₂, hA32_0, hA32⟩ := sampleAvg_sub_xStar_pow_two_mul_bound (m := 16) (by omega) μ hμ
  obtain ⟨B₄, hB4_0, hB4⟩ := bootstrap_diff_pow_two_mul_bound (m := 2) (by omega) μ hμ
  obtain ⟨B₃₂, hB32_0, hB32⟩ := bootstrap_diff_pow_two_mul_bound (m := 16) (by omega) μ hμ
  obtain ⟨M₃₂, hM32_0, hM32⟩ := sample_and_bootstrap_F_moments_bound (l := 32) (by omega) μ hF hμ
  let Fstar := F (xStar μ)
  let C_E4 : ℝ := 8 * C₂ ^ 4 * (16 * (A₄ + B₄) + (2 : ℝ) ^ 32 * (A₃₂ + B₃₂))
  let C_E12 : ℝ := 2 * (1 + M₃₂) + 2 * Fstar ^ 24
  refine ⟨8 * Real.sqrt C_E4 * Real.sqrt C_E12,
    by dsimp [C_E4, C_E12]; positivity, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let E₂ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x ↦ bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)
  have hE2_cont : Continuous E₂ := (continuous_bootstrapExpect_pair (n := n) hF_cont).2
  have hi_avg4 := integrable_norm_sampleAvg_sub_xStar_pow (n := n)
    (hμ.integrable_norm_sub_xStar_pow 4) le_rfl
  have hi_avg32 := integrable_norm_sampleAvg_sub_xStar_pow (n := n)
    (hμ.integrable_norm_sub_xStar_pow 32) le_rfl
  have hi_bs4 := integrable_bootstrapSingleExpect_norm_sub_pow (n := n)
    (hμ.integrable_norm_sub_xStar_pow 4) le_rfl
  have hi_bs32 := integrable_bootstrapSingleExpect_norm_sub_pow (n := n)
    (hμ.integrable_norm_sub_xStar_pow 32) le_rfl
  have hE2_4_pt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      ((E₂ x - Fstar ^ 2) ^ 2) ^ 2 ≤
        8 * C₂ ^ 4 * (16 * (‖sampleAvg x - xStar μ‖ ^ 4 +
          bootstrapSingleExpect
            (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 4)) +
          (2 : ℝ) ^ 32 * (‖sampleAvg x - xStar μ‖ ^ 32 +
            bootstrapSingleExpect
              (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 32))) := fun x ↦ by
    have hdiff_eq : E₂ x - Fstar ^ 2 =
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
          (F (bootstrapMean x k₀)) ^ 2 - Fstar ^ 2) := by
      dsimp [E₂]; rw [bootstrapSingleExpect_sub, bootstrapSingleExpect_const hn]
    have hjensen : (E₂ x - Fstar ^ 2) ^ 4 ≤
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
          ((F (bootstrapMean x k₀)) ^ 2 - Fstar ^ 2) ^ 4) := by
      rw [hdiff_eq]
      simpa only [show (2 ^ 2 : ℕ) = 4 by rfl] using bootstrapSingleExpect_pow_two_pow_le hn 2
        (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2 - Fstar ^ 2)
    have hpt_k0 : ∀ k₀ : Fin n → Fin n,
        ((F (bootstrapMean x k₀)) ^ 2 - Fstar ^ 2) ^ 4 ≤
          8 * C₂ ^ 4 * (16 * (‖sampleAvg x - xStar μ‖ ^ 4 +
            ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 4) +
            (2 : ℝ) ^ 32 * (‖sampleAvg x - xStar μ‖ ^ 32 +
              ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 32)) := fun k₀ ↦ by
      have h := hC2 (xStar μ) (bootstrapMean x k₀)
      rw [sub_self, norm_zero, zero_pow (by omega : 7 ≠ 0), add_zero] at h
      let u := ‖sampleAvg x - xStar μ‖
      let v := ‖bootstrapMean x k₀ - sampleAvg x‖
      have hu0 : 0 ≤ u := norm_nonneg _
      have hv0 : 0 ≤ v := norm_nonneg _
      have htri : ‖bootstrapMean x k₀ - xStar μ‖ ≤ u + v := by
        calc ‖bootstrapMean x k₀ - xStar μ‖
            = ‖(bootstrapMean x k₀ - sampleAvg x) + (sampleAvg x - xStar μ)‖ := by
                rw [sub_add_sub_cancel]
          _ ≤ v + u := norm_add_le (bootstrapMean x k₀ - sampleAvg x) (sampleAvg x - xStar μ)
          _ = u + v := add_comm v u
      have hw4 : ‖bootstrapMean x k₀ - xStar μ‖ ^ 4 ≤ 16 * (u ^ 4 + v ^ 4) :=
        (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans
          ((add_pow_le_two_pow_mul_add_pow hu0 hv0 4).trans_eq (by norm_num))
      have hw32 : ‖bootstrapMean x k₀ - xStar μ‖ ^ 32 ≤ (2 : ℝ) ^ 32 * (u ^ 32 + v ^ 32) :=
        (pow_le_pow_left₀ (norm_nonneg _) htri 32).trans
          (add_pow_le_two_pow_mul_add_pow hu0 hv0 32)
      have h17 : (1 + ‖bootstrapMean x k₀ - xStar μ‖ ^ 7) ^ 4 ≤
          8 * (1 + ‖bootstrapMean x k₀ - xStar μ‖ ^ 28) := by
        have ha : (1 + ‖bootstrapMean x k₀ - xStar μ‖ ^ 7) ^ 2 ≤
            2 * (1 + ‖bootstrapMean x k₀ - xStar μ‖ ^ 14) := by
          nlinarith [sq_nonneg (1 - ‖bootstrapMean x k₀ - xStar μ‖ ^ 7)]
        have hb := pow_le_pow_left₀ (sq_nonneg _) ha 2
        nlinarith [sq_nonneg (1 - ‖bootstrapMean x k₀ - xStar μ‖ ^ 14),
          show ((1 + ‖bootstrapMean x k₀ - xStar μ‖ ^ 7) ^ 2) ^ 2 =
            (1 + ‖bootstrapMean x k₀ - xStar μ‖ ^ 7) ^ 4 by ring]
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h 4
      rw [abs_pow_two_mul _ 2] at h4
      calc ((F (bootstrapMean x k₀)) ^ 2 - Fstar ^ 2) ^ 4
          ≤ C₂ ^ 4 * ‖bootstrapMean x k₀ - xStar μ‖ ^ 4 *
              (1 + ‖bootstrapMean x k₀ - xStar μ‖ ^ 7) ^ 4 := h4.trans_eq (by ring)
        _ ≤ C₂ ^ 4 * ‖bootstrapMean x k₀ - xStar μ‖ ^ 4 *
              (8 * (1 + ‖bootstrapMean x k₀ - xStar μ‖ ^ 28)) :=
            mul_le_mul_of_nonneg_left h17 (by positivity)
        _ = 8 * C₂ ^ 4 * (‖bootstrapMean x k₀ - xStar μ‖ ^ 4 +
              ‖bootstrapMean x k₀ - xStar μ‖ ^ 32) := by ring
        _ ≤ 8 * C₂ ^ 4 * (16 * (u ^ 4 + v ^ 4) + (2 : ℝ) ^ 32 * (u ^ 32 + v ^ 32)) :=
            mul_le_mul_of_nonneg_left (add_le_add hw4 hw32) (by positivity)
    have hm := bootstrapSingleExpect_mono hpt_k0
    rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_add,
      bootstrapSingleExpect_const_mul, bootstrapSingleExpect_add, bootstrapSingleExpect_const hn,
      bootstrapSingleExpect_const_mul, bootstrapSingleExpect_add,
      bootstrapSingleExpect_const hn] at hm
    exact (le_of_eq (by ring)).trans (hjensen.trans hm)
  have hU2_dom : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        8 * C₂ ^ 4 * (16 * (‖sampleAvg x - xStar μ‖ ^ 4 +
          bootstrapSingleExpect
            (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 4)) +
          (2 : ℝ) ^ 32 * (‖sampleAvg x - xStar μ‖ ^ 32 +
            bootstrapSingleExpect
              (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 32))))
      (sampleLaw μ n) :=
    ((scaleDelta_integrable_add_fn ((scaleDelta_integrable_add_fn hi_avg4 hi_bs4).const_mul 16)
      ((scaleDelta_integrable_add_fn hi_avg32 hi_bs32).const_mul ((2 : ℝ) ^ 32))).const_mul
      (8 * C₂ ^ 4))
  have hE2sub_asm : AEStronglyMeasurable (fun x ↦ (E₂ x - Fstar ^ 2) ^ 2) (sampleLaw μ n) :=
    ((hE2_cont.sub continuous_const).pow 2).aestronglyMeasurable
  have hE2add_asm : AEStronglyMeasurable (fun x ↦ (E₂ x) ^ 6 + Fstar ^ 12) (sampleLaw μ n) :=
    ((hE2_cont.pow 6).add continuous_const).aestronglyMeasurable
  have hU2_asm : AEStronglyMeasurable
      (fun x ↦ ((E₂ x - Fstar ^ 2) ^ 2) ^ 2) (sampleLaw μ n) :=
    (((hE2_cont.sub continuous_const).pow 2).pow 2).aestronglyMeasurable
  have hU2_int : Integrable (fun x ↦ ((E₂ x - Fstar ^ 2) ^ 2) ^ 2) (sampleLaw μ n) := by
    refine hU2_dom.mono' hU2_asm (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hE2_4_pt x
  have hU2_le : ∫ x, ((E₂ x - Fstar ^ 2) ^ 2) ^ 2 ∂sampleLaw μ n ≤ C_E4 / (n : ℝ) ^ 2 := by
    have hmono := integral_mono hU2_int hU2_dom hE2_4_pt
    rw [integral_const_mul, integral_add
        ((scaleDelta_integrable_add_fn hi_avg4 hi_bs4).const_mul 16)
        ((scaleDelta_integrable_add_fn hi_avg32 hi_bs32).const_mul ((2 : ℝ) ^ 32)),
      integral_const_mul, integral_const_mul, integral_add hi_avg4 hi_bs4,
      integral_add hi_avg32 hi_bs32] at hmono
    have havg32_le : ∫ x, ‖sampleAvg x - xStar μ‖ ^ 32 ∂sampleLaw μ n ≤ A₃₂ / (n : ℝ) ^ 2 :=
      (hA32 n hn).trans (div_le_div_of_nonneg_left hA32_0 (by positivity)
        (pow_le_pow_right₀ hn1 (by omega : 2 ≤ 16)))
    have hbs32_le : ∫ x, bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
        ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 32) ∂sampleLaw μ n ≤ B₃₂ / (n : ℝ) ^ 2 :=
      (hB32 n hn).trans (div_le_div_of_nonneg_left hB32_0 (by positivity)
        (pow_le_pow_right₀ hn1 (by omega : 2 ≤ 16)))
    have hadd1 : ∫ x, ‖sampleAvg x - xStar μ‖ ^ 4 ∂sampleLaw μ n +
        ∫ x, bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
          ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 4) ∂sampleLaw μ n ≤ (A₄ + B₄) / (n : ℝ) ^ 2 :=
      (add_le_add (by simpa only [show 2 * 2 = 4 by rfl] using hA4 n hn)
        (by simpa only [show 2 * 2 = 4 by rfl] using hB4 n hn)).trans_eq (add_div _ _ _).symm
    have hadd2 : ∫ x, ‖sampleAvg x - xStar μ‖ ^ 32 ∂sampleLaw μ n +
        ∫ x, bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
          ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 32) ∂sampleLaw μ n ≤
        (A₃₂ + B₃₂) / (n : ℝ) ^ 2 :=
      (add_le_add havg32_le hbs32_le).trans_eq (add_div _ _ _).symm
    dsimp [C_E4]
    calc ∫ x, ((E₂ x - Fstar ^ 2) ^ 2) ^ 2 ∂sampleLaw μ n
        ≤ 8 * C₂ ^ 4 * (16 * ((A₄ + B₄) / (n : ℝ) ^ 2) +
            (2 : ℝ) ^ 32 * ((A₃₂ + B₃₂) / (n : ℝ) ^ 2)) :=
          hmono.trans (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hadd1 (by norm_num))
            (mul_le_mul_of_nonneg_left hadd2 (by positivity))) (by positivity))
      _ = 8 * C₂ ^ 4 * (16 * (A₄ + B₄) + (2 : ℝ) ^ 32 * (A₃₂ + B₃₂)) / (n : ℝ) ^ 2 := by ring
  have hE2_12_pt : ∀ x, ((E₂ x) ^ 6 + Fstar ^ 12) ^ 2 ≤
      2 * (1 + bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 32)) + 2 * Fstar ^ 24 := fun x ↦ by
    have hE2_0 : 0 ≤ E₂ x := by
      dsimp [E₂]; rw [bootstrapSingleExpect_def]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h12_16 := scaleDelta_pow_le_one_add_pow hE2_0 (by omega : 12 ≤ 16)
    have h16_32 : (E₂ x) ^ 16 ≤
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 32) := by
      have h := bootstrapSingleExpect_pow_two_pow_le hn 4
        (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)
      simpa only [show (2 ^ 4 : ℕ) = 16 by rfl, ← pow_mul] using h
    have hsq : ((E₂ x) ^ 6 + Fstar ^ 12) ^ 2 ≤ 2 * (E₂ x) ^ 12 + 2 * Fstar ^ 24 := by
      nlinarith [sq_nonneg ((E₂ x) ^ 6 - Fstar ^ 12)]
    linarith
  have hV2_dom : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        2 * (1 + bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 32)) + 2 * Fstar ^ 24)
      (sampleLaw μ n) :=
    scaleDelta_integrable_add_fn
      ((scaleDelta_integrable_add_fn (integrable_const (1 : ℝ))
        (integrable_bootstrapSingleExpect_F_pow (n := n) hF hμ 32)).const_mul 2)
      (integrable_const (2 * Fstar ^ 24))
  have hV2_asm : AEStronglyMeasurable (fun x ↦ ((E₂ x) ^ 6 + Fstar ^ 12) ^ 2) (sampleLaw μ n) :=
    (((hE2_cont.pow 6).add continuous_const).pow 2).aestronglyMeasurable
  have hV2_int : Integrable (fun x ↦ ((E₂ x) ^ 6 + Fstar ^ 12) ^ 2) (sampleLaw μ n) := by
    refine hV2_dom.mono' hV2_asm (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hE2_12_pt x
  have hV2_le : ∫ x, ((E₂ x) ^ 6 + Fstar ^ 12) ^ 2 ∂sampleLaw μ n ≤ C_E12 := by
    have hmono := integral_mono hV2_int hV2_dom hE2_12_pt
    rw [integral_add ((scaleDelta_integrable_add_fn (integrable_const (1 : ℝ))
        (integrable_bootstrapSingleExpect_F_pow (n := n) hF hμ 32)).const_mul 2)
        (integrable_const _),
      integral_const_mul, integral_add (integrable_const (1 : ℝ))
        (integrable_bootstrapSingleExpect_F_pow (n := n) hF hμ 32),
      integral_const, integral_const, probReal_univ] at hmono
    simp only [smul_eq_mul, one_mul] at hmono
    have hm32 : ∫ x, bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 32) ∂sampleLaw μ n ≤ M₃₂ := by
      have heq : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 32)) =
          fun x ↦ bootstrapSingleExpect
            (fun k₀ : Fin n → Fin n ↦ |F (bootstrapMean x k₀)| ^ 32) := by
        funext x; congr 1; funext k₀; rw [abs_pow_two_mul _ 16]
      rw [heq]; exact (hM32 n hn).2
    dsimp [C_E12]; linarith
  have hb_sq_asm : AEStronglyMeasurable
      (fun x ↦ ((E₂ x) ^ 4 - (Fstar ^ 2) ^ 4) ^ 2) (sampleLaw μ n) :=
    (((hE2_cont.pow 4).sub continuous_const).pow 2).aestronglyMeasurable
  have hb_sq_int : Integrable (fun x ↦ ((E₂ x) ^ 4 - (Fstar ^ 2) ^ 4) ^ 2) (sampleLaw μ n) := by
    have hprod :=
      (scaleDelta_integrable_mul_of_integrable_sq
        hE2sub_asm hE2add_asm hU2_int hV2_int).const_mul 8
    refine hprod.mono' hb_sq_asm (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_four_sub_pow_four_sq_le (E₂ x) (Fstar ^ 2)).trans_eq (by ring)
  have hcs := integral_abs_mul_le_sqrt hE2sub_asm hE2add_asm hU2_int hV2_int
  have hmono := integral_mono hb_sq_int
    ((scaleDelta_integrable_mul_of_integrable_sq
      hE2sub_asm hE2add_asm hU2_int hV2_int).norm.const_mul 8)
    fun x ↦ by
      have h1 := pow_four_sub_pow_four_sq_le (E₂ x) (Fstar ^ 2)
      have h2 := le_abs_self ((E₂ x - Fstar ^ 2) ^ 2 * ((E₂ x) ^ 6 + (Fstar ^ 2) ^ 6))
      rw [show (Fstar ^ 2) ^ 6 = Fstar ^ 12 by ring] at h2
      rw [Real.norm_eq_abs]
      nlinarith
  rw [integral_const_mul] at hmono
  have hs1 : Real.sqrt (∫ x, ((E₂ x - Fstar ^ 2) ^ 2) ^ 2 ∂sampleLaw μ n) ≤
      Real.sqrt C_E4 / (n : ℝ) := by
    have h := Real.sqrt_le_sqrt hU2_le
    rwa [Real.sqrt_div (by dsimp [C_E4]; positivity), Real.sqrt_sq hn_pos.le] at h
  have hs2 : Real.sqrt (∫ x, ((E₂ x) ^ 6 + Fstar ^ 12) ^ 2 ∂sampleLaw μ n) ≤
      Real.sqrt C_E12 := Real.sqrt_le_sqrt hV2_le
  calc ∫ x, ((E₂ x) ^ 4 - (Fstar ^ 2) ^ 4) ^ 2 ∂sampleLaw μ n
      ≤ 8 * (Real.sqrt C_E4 / (n : ℝ) * Real.sqrt C_E12) :=
        hmono.trans (mul_le_mul_of_nonneg_left
          (hcs.trans (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity))) (by norm_num))
    _ = 8 * Real.sqrt C_E4 * Real.sqrt C_E12 / (n : ℝ) := by ring

/-- Integrability of the squared denominator-perturbation factor $(F(\bar{\mathbf{x}})^4
F(\mathbf{x}^*)^4 - \mathbb{E}_{\tilde{\mathbf{x}}}[F^2]^4)^2$ under `sampleLaw μ n`. -/
lemma integrable_F_pow_four_sub_E2_pow_four_sq {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((F (sampleAvg x)) ^ 4 * (F (xStar μ)) ^ 4 -
        (bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 4) ^ 2)
      (sampleLaw μ n) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  have hE2_c := (continuous_bootstrapExpect_pair (n := n) hF_cont).2
  have hFbar_c := hF_cont.comp (continuous_sampleAvg (d := d) (n := n))
  have hE2_8 := integrable_bootstrapSingleExpect_F_pow_two_pow hn 2 3 (by omega) hF hμ
  have h_asm : AEStronglyMeasurable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((F (sampleAvg x)) ^ 4 * (F (xStar μ)) ^ 4 -
        (bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 4) ^ 2)
      (sampleLaw μ n) :=
    (((hFbar_c.pow 4).mul continuous_const).sub (hE2_c.pow 4)).pow 2 |>.aestronglyMeasurable
  refine (scaleDelta_integrable_add_fn
    ((integrable_F_sampleAvg_pow (n := n) hF hμ 8).const_mul (2 * (F (xStar μ)) ^ 8))
    (hE2_8.const_mul 2)).mono' h_asm (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [show (2 ^ 3 : ℕ) = 8 by rfl]
  nlinarith [sq_nonneg ((F (sampleAvg x)) ^ 4 * (F (xStar μ)) ^ 4 +
    (bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 4)]

/-- Asymptotic $O(n^{-1})$ bound for the second moment of the denominator-perturbation factor
$F(\bar{\mathbf{x}})^4 F(\mathbf{x}^*)^4 - \mathbb{E}_{\tilde{\mathbf{x}}}[F^2]^4$. -/
lemma integral_F_pow_four_sub_E2_pow_four_sq_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        ((F (sampleAvg x)) ^ 4 * (F (xStar μ)) ^ 4 -
          (bootstrapSingleExpect
            (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 4) ^ 2
          ∂sampleLaw μ n ≤ C / (n : ℝ) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  obtain ⟨C_a, hCa_0, hCa⟩ := integral_F_sampleAvg_pow_four_sub_xStar_sq_le μ hF hμ
  obtain ⟨C_b, hCb_0, hCb⟩ := integral_E2_pow_four_sub_xStar_sq_le μ hF hμ
  let Fstar := F (xStar μ)
  refine ⟨2 * Fstar ^ 8 * C_a + 2 * C_b, by positivity, fun n hn ↦ ?_⟩
  let E₂ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x ↦ bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)
  have hE2_c := (continuous_bootstrapExpect_pair (n := n) hF_cont).2
  have hFbar_c := hF_cont.comp (continuous_sampleAvg (d := d) (n := n))
  have ha_asm : AEStronglyMeasurable (fun x ↦ ((F (sampleAvg x)) ^ 4 - Fstar ^ 4) ^ 2)
      (sampleLaw μ n) :=
    (((hFbar_c.pow 4).sub continuous_const).pow 2).aestronglyMeasurable
  have ha_int : Integrable (fun x ↦ ((F (sampleAvg x)) ^ 4 - Fstar ^ 4) ^ 2) (sampleLaw μ n) := by
    refine (scaleDelta_integrable_add_fn
        ((integrable_F_sampleAvg_pow (n := n) hF hμ 8).const_mul 2)
      (integrable_const (2 * Fstar ^ 8))).mono' ha_asm (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg ((F (sampleAvg x)) ^ 4 + Fstar ^ 4)]
  have hb_asm : AEStronglyMeasurable (fun x ↦ ((E₂ x) ^ 4 - (Fstar ^ 2) ^ 4) ^ 2)
      (sampleLaw μ n) :=
    (((hE2_c.pow 4).sub continuous_const).pow 2).aestronglyMeasurable
  have hb_int : Integrable (fun x ↦ ((E₂ x) ^ 4 - (Fstar ^ 2) ^ 4) ^ 2) (sampleLaw μ n) := by
    have hE2_8 := integrable_bootstrapSingleExpect_F_pow_two_pow hn 2 3 (by omega) hF hμ
    refine (scaleDelta_integrable_add_fn (hE2_8.const_mul 2)
      (integrable_const (2 * (Fstar ^ 2) ^ 8))).mono' hb_asm
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [show (2 ^ 3 : ℕ) = 8 by rfl]
    nlinarith [sq_nonneg ((E₂ x) ^ 4 + (Fstar ^ 2) ^ 4)]
  have hmono := integral_mono (integrable_F_pow_four_sub_E2_pow_four_sq hn μ hF hμ)
    (scaleDelta_integrable_add_fn (ha_int.const_mul (2 * Fstar ^ 8)) (hb_int.const_mul 2))
    fun x ↦ by
    have heq : (F (sampleAvg x)) ^ 4 * Fstar ^ 4 - (E₂ x) ^ 4 =
        Fstar ^ 4 * ((F (sampleAvg x)) ^ 4 - Fstar ^ 4) -
          ((E₂ x) ^ 4 - (Fstar ^ 2) ^ 4) := by ring
    rw [heq]
    nlinarith [sq_nonneg (Fstar ^ 4 * ((F (sampleAvg x)) ^ 4 - Fstar ^ 4) +
      ((E₂ x) ^ 4 - (Fstar ^ 2) ^ 4))]
  rw [integral_add (ha_int.const_mul (2 * Fstar ^ 8)) (hb_int.const_mul 2),
    integral_const_mul, integral_const_mul] at hmono
  calc ∫ x, ((F (sampleAvg x)) ^ 4 * Fstar ^ 4 - (E₂ x) ^ 4) ^ 2 ∂sampleLaw μ n
      ≤ 2 * Fstar ^ 8 * (C_a / (n : ℝ)) + 2 * (C_b / (n : ℝ)) :=
        hmono.trans (add_le_add (mul_le_mul_of_nonneg_left (hCa n hn) (by positivity))
          (mul_le_mul_of_nonneg_left (hCb n hn) (by norm_num)))
    _ = (2 * Fstar ^ 8 * C_a + 2 * C_b) / (n : ℝ) := by ring

end Papers.arxiv_2208_07996
