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

public import Papers.arxiv_2208_07996.ScalingCounterexampleAlpha

import Papers.arxiv_2208_07996.ScalingCounterexampleBase
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counterexample to the Literal Scaling Debiasing Theorem

This module constructs an explicit two-dimensional convex quadratic objective $F$ and an isotropic
Rademacher product probability measure $\mu$ on $\mathbb{R}^2$ that jointly satisfy all standing
regularity, positivity, finite-moment, and strict printed asymptotic variance hypotheses of the
paper's scaling debiasing theorem at $C_K = 1$ (with $0 < 2083/25$), yet for all sufficiently
large $n$ with $K = n$, the scaling-debiased estimator has strictly larger mean squared error than
the sample plug-in estimator, thereby refuting the literal theorem statement under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2208_07996.rademacher_2d_scaling_counterexample`:
  explicit two-dimensional quadratic and isotropic Rademacher counterexample satisfying all
  standing hypotheses and the printed inequality at $C_K = 1$ with strictly larger scaling MSE
  for all sufficiently large $n$ and $K = n$.
- `Papers.arxiv_2208_07996.disprove_literal_main_scaling_2d`:
  negation of the literal two-dimensional scaling debiasing theorem statement under standard Lean
  axioms.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{thm:main_scaling}`, `\label{eqn:thm_cond_scaling}` (§3):
  `rademacher_2d_scaling_counterexample`, `disprove_literal_main_scaling_2d`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Public Counterexample and Disproof Theorems -/

/-- Explicit two-dimensional counterexample to the literal scaling debiasing theorem: the convex
quadratic objective $F(x_0, x_1) = \frac{1}{4} + (x_0 - \frac{3}{2})^2 + 3 x_1^2$ and the
two-dimensional isotropic Rademacher product law $\mu$ satisfy all regularity, positivity,
finite-moment, strict $\sigma_1, \sigma_2 > 0$, and printed asymptotic variance conditions at
$C_K = 1$ (with $0 < \frac{2083}{25}$), yet for all sufficiently large $n$ with $K = n$, the
scaling-debiased estimator has strictly larger mean squared error than the plug-in estimator. -/
theorem rademacher_2d_scaling_counterexample :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : Measure (EuclideanSpace ℝ (Fin 2))),
      IsProbabilityMeasure μ ∧
      HasBoundedFourthDeriv F ∧
      HasPositiveLowerBound F ∧
      HasFiniteMomentsAllOrders μ ∧
      0 < sigma1 F μ ∧
      0 < sigma2 F μ ∧
      0 < (sigma2 F μ) ^ 2 / 4 + sigma3 F μ + sigma4 F μ +
        2 * sigma3Prime F μ / F (xStar μ) +
        4 * sigma1 F μ * sigma2 F μ / F (xStar μ) -
        3 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2 - sigma1 F μ / 1 ∧
      ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
        ∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n <
          jointExpect μ (fun x (k : Fin n → Fin n → Fin n) ↦
            (scaleDebiasedEstimate F x k - F (xStar μ)) ^ 2) := by
  have hprob : IsProbabilityMeasure ceLaw := isProbabilityMeasure_ceLaw
  have hF_conv : IsConvexWithBoundedFourthDeriv ceF := isConvexWithBoundedFourthDeriv_ceF
  have hF : HasBoundedFourthDeriv ceF := hF_conv.hasBoundedFourthDeriv
  have hpos : HasPositiveLowerBound ceF := hasPositiveLowerBound_ceF
  have hμ : HasFiniteMomentsAllOrders ceLaw := hasFiniteMomentsAllOrders_ceLaw
  refine ⟨ceF, ceLaw, hprob, hF, hpos, hμ, by rw [sigma1_ceF_ceLaw]; norm_num,
    by rw [sigma2_ceF_ceLaw]; norm_num, ?_, ?_⟩
  · rw [sigma1_ceF_ceLaw, sigma2_ceF_ceLaw, sigma3_ceF_ceLaw, sigma4_ceF, sigma3Prime_ceF_ceLaw,
      ceF_xStar_ceLaw]
    norm_num
  · obtain ⟨C_c, hCc_0, hCc⟩ := est_expectedScaleC_sq_exact ceLaw hF hμ hpos
    obtain ⟨C_α, hCα_0, hCα⟩ := est_scaleDelta1_alpha_ceLaw_lower
    obtain ⟨C_β, hCβ_0, hCβ⟩ := est_scaleDelta1_beta ceLaw zero_lt_one hF hμ hpos
    obtain ⟨C_cd2, hCcd2_0, hCcd2⟩ := est_expectedScaleC_scaleDelta2 ceLaw zero_lt_one hF hμ hpos
    obtain ⟨C_12, hC12_0, hC12⟩ := est_scaleDelta1_scaleDelta2 ceLaw zero_lt_one hF hμ hpos
    obtain ⟨C_cF, hCcF_0, hCcF⟩ := est_expectedScaleC_Fdiff_exact ceLaw hF hμ hpos
    obtain ⟨C_2F, hC2F_0, hC2F⟩ := est_scaleDelta2_Fdiff ceLaw zero_lt_one hF hμ hpos
    let C_tot : ℝ := C_c + C_α + C_β + 2 * C_cd2 + 2 * C_12 + 2 * C_cF + 2 * C_2F
    have hCtot_0 : 0 ≤ C_tot := by dsimp [C_tot]; positivity
    let N : ℕ := max 1 (Nat.ceil ((25 * C_tot / 77) ^ 2) + 1)
    refine ⟨N, le_max_left _ _, fun n hnN ↦ ?_⟩
    have hn : 1 ≤ n := (le_max_left _ _).trans hnN
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hKn : (1 : ℝ) * (n : ℝ) ≤ (n : ℝ) := by linarith
    have h52 : (n : ℝ) ^ ((5 : ℝ) / 2) ≤ (n : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast (n : ℝ) 3]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hdecomp := jointExpect_scaleDebiasedEstimate_sub_sq (K := n) hn hn ceLaw hF hμ hpos
    have hc2_low : (1444 / 25 : ℝ) / (n : ℝ) ^ 2 - C_c / (n : ℝ) ^ ((5 : ℝ) / 2) ≤
        ∫ x, (expectedScaleC ceF x) ^ 2 ∂sampleLaw ceLaw n := by
      have h := (abs_le.mp (hCc n hn)).1
      rw [sigma1_ceF_ceLaw, sigma2_ceF_ceLaw, ceF_xStar_ceLaw] at h
      linarith [show (8 + 2 * 9 / (5 / 2 : ℝ)) ^ 2 / (4 * (n : ℝ) ^ 2) =
        (1444 / 25 : ℝ) / (n : ℝ) ^ 2 by ring]
    have hd1_split : jointExpect ceLaw
        (fun x (k : Fin n → Fin n → Fin n) ↦ (scaleDelta1 ceF x k) ^ 2) =
        jointExpect ceLaw (fun x (k : Fin n → Fin n → Fin n) ↦ scaleAlpha ceF ceLaw x k) +
          jointExpect ceLaw (fun x (k : Fin n → Fin n → Fin n) ↦ scaleBeta ceF ceLaw x k) := by
      simp only [jointExpect_def]
      have hpt : (fun x : Fin n → EuclideanSpace ℝ (Fin 2) ↦
          bootstrapMultiExpect (fun k : Fin n → Fin n → Fin n ↦ (scaleDelta1 ceF x k) ^ 2)) =
          fun x ↦ bootstrapMultiExpect (fun k : Fin n → Fin n → Fin n ↦ scaleAlpha ceF ceLaw x k) +
            bootstrapMultiExpect (fun k : Fin n → Fin n → Fin n ↦ scaleBeta ceF ceLaw x k) := by
        funext x; rw [← bootstrapMultiExpect_add]; congr 1; funext k
        exact scaleDelta1_sq_eq_alpha_add_beta hn ceLaw hpos x k
      rw [hpt]
      exact integral_add (integrable_bootstrapMultiExpect_scaleAlpha (K := n) hn ceLaw hF hμ)
        (integrable_bootstrapMultiExpect_scaleBeta (K := n) hn ceLaw hF hμ hpos)
    have hd1_low : 9 / (n : ℝ) ^ 2 - (C_α + C_β) / (n : ℝ) ^ ((5 : ℝ) / 2) ≤
        jointExpect ceLaw (fun x (k : Fin n → Fin n → Fin n) ↦ (scaleDelta1 ceF x k) ^ 2) := by
      rw [hd1_split]
      have hβ_low := (abs_le.mp (hCβ n n hn hKn)).1
      linarith [hCα n hn, show (C_α + C_β) / (n : ℝ) ^ ((5 : ℝ) / 2) =
        C_α / (n : ℝ) ^ ((5 : ℝ) / 2) + C_β / (n : ℝ) ^ ((5 : ℝ) / 2) by ring]
    have hd2_nn : 0 ≤ jointExpect ceLaw
        (fun x (k : Fin n → Fin n → Fin n) ↦ (scaleDelta2 ceF x k) ^ 2) := by
      rw [jointExpect_def]
      refine integral_nonneg fun x ↦ ?_
      rw [bootstrapMultiExpect_def]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hcd2_low : -(C_cd2 / (n : ℝ) ^ ((5 : ℝ) / 2)) ≤ jointExpect ceLaw
        (fun x (k : Fin n → Fin n → Fin n) ↦ expectedScaleC ceF x * scaleDelta2 ceF x k) := by
      have h1 := (abs_le.mp (hCcd2 n n hn hKn)).1
      have h2 := div_le_div_of_nonneg_left hCcd2_0 (Real.rpow_pos_of_pos hn_pos _) h52
      linarith
    have h12_low : -(C_12 / (n : ℝ) ^ ((5 : ℝ) / 2)) ≤ jointExpect ceLaw
        (fun x (k : Fin n → Fin n → Fin n) ↦ scaleDelta1 ceF x k * scaleDelta2 ceF x k) := by
      have h1 := (abs_le.mp (hC12 n n hn hKn)).1
      have h2 := div_le_div_of_nonneg_left hC12_0 (Real.rpow_pos_of_pos hn_pos _) h52
      linarith
    have hcF_low : (-796 / 25 : ℝ) / (n : ℝ) ^ 2 - C_cF / (n : ℝ) ^ ((5 : ℝ) / 2) ≤
        ∫ x, expectedScaleC ceF x * (ceF (sampleAvg x) - ceF (xStar ceLaw)) ∂sampleLaw ceLaw n := by
      have h := (abs_le.mp (hCcF n hn)).1
      have hF0 : ceF 0 = 5 / 2 := ceF_zero
      rw [sigma1_ceF_ceLaw, sigma2_ceF_ceLaw, sigma4_ceF, sigma12_ceF_ceLaw, xStar_ceLaw,
        centeredInnerQuadFormIntegral_ceLaw, hF0] at h
      rw [ceF_xStar_ceLaw]
      linarith [show -(2 * (n : ℝ) ^ 2)⁻¹ * 0 +
        (-(8 : ℝ) ^ 2 - 2 * 9 * 8 / (5 / 2) - 2 * 0 - 8 * 18 / (5 / 2) +
          4 * 9 ^ 2 / (5 / 2) ^ 2) / (4 * (n : ℝ) ^ 2) =
        (-796 / 25 : ℝ) / (n : ℝ) ^ 2 by ring]
    have h2F_low : -(C_2F / (n : ℝ) ^ ((5 : ℝ) / 2)) ≤ jointExpect ceLaw
        (fun x (k : Fin n → Fin n → Fin n) ↦
          scaleDelta2 ceF x k * (ceF (sampleAvg x) - ceF (xStar ceLaw))) := by
      have h := (abs_le.mp (hC2F n n hn hKn)).1
      linarith
    have hdiff_low : (77 / 25 : ℝ) / (n : ℝ) ^ 2 - C_tot / (n : ℝ) ^ ((5 : ℝ) / 2) ≤
        jointExpect ceLaw (fun x (k : Fin n → Fin n → Fin n) ↦
            (scaleDebiasedEstimate ceF x k - ceF (xStar ceLaw)) ^ 2) -
          ∫ x, (ceF (sampleAvg x) - ceF (xStar ceLaw)) ^ 2 ∂sampleLaw ceLaw n := by
      rw [hdecomp]
      linarith [show (1444 / 25 : ℝ) / (n : ℝ) ^ 2 + 9 / (n : ℝ) ^ 2 +
          2 * ((-796 / 25 : ℝ) / (n : ℝ) ^ 2) = (77 / 25 : ℝ) / (n : ℝ) ^ 2 by ring,
        show C_tot / (n : ℝ) ^ ((5 : ℝ) / 2) =
          C_c / (n : ℝ) ^ ((5 : ℝ) / 2) + (C_α + C_β) / (n : ℝ) ^ ((5 : ℝ) / 2) +
          2 * (C_cd2 / (n : ℝ) ^ ((5 : ℝ) / 2)) + 2 * (C_12 / (n : ℝ) ^ ((5 : ℝ) / 2)) +
          2 * (C_cF / (n : ℝ) ^ ((5 : ℝ) / 2)) + 2 * (C_2F / (n : ℝ) ^ ((5 : ℝ) / 2)) by
          dsimp [C_tot]; ring]
    have hsqrt_gt : 25 * C_tot / 77 < Real.sqrt (n : ℝ) := by
      have hceil : (25 * C_tot / 77) ^ 2 < (n : ℝ) := by
        have h1 : Nat.ceil ((25 * C_tot / 77) ^ 2) + 1 ≤ n := (le_max_right _ _).trans hnN
        have h2 : (Nat.ceil ((25 * C_tot / 77) ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
        linarith [Nat.le_ceil ((25 * C_tot / 77) ^ 2)]
      have hsq : Real.sqrt ((25 * C_tot / 77) ^ 2) < Real.sqrt (n : ℝ) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) hceil
      rwa [Real.sqrt_sq (by positivity)] at hsq
    have hrpow : (n : ℝ) ^ ((5 : ℝ) / 2) = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
    have hpos_diff : 0 < (77 / 25 : ℝ) / (n : ℝ) ^ 2 - C_tot / (n : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [hrpow]
      have hmul : C_tot < (77 / 25 : ℝ) * Real.sqrt (n : ℝ) := by linarith
      have hdiv : C_tot / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) < (77 / 25 : ℝ) / (n : ℝ) ^ 2 := by
        rw [div_lt_div_iff₀ (mul_pos (sq_pos_of_pos hn_pos) (Real.sqrt_pos.mpr hn_pos))
          (sq_pos_of_pos hn_pos)]
        nlinarith [sq_pos_of_pos hn_pos]
      linarith
    linarith

/-- Negation of the literal two-dimensional scaling debiasing theorem statement under standard
Lean axioms: the printed asymptotic variance inequality in the paper's scaling theorem does not
imply asymptotic mean-squared-error reduction for all $n \ge N$ and $K \ge C_K n$. -/
theorem disprove_literal_main_scaling_2d :
    ¬ (∀ (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
        (F : EuclideanSpace ℝ (Fin 2) → ℝ) (C_K : ℝ),
        HasBoundedFourthDeriv F → HasFiniteMomentsAllOrders μ →
        HasPositiveLowerBound F → 0 < C_K →
        0 < (sigma2 F μ) ^ 2 / 4 + sigma3 F μ + sigma4 F μ +
          2 * sigma3Prime F μ / F (xStar μ) +
          4 * sigma1 F μ * sigma2 F μ / F (xStar μ) -
          3 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2 - sigma1 F μ / C_K →
        ∃ N : ℕ, 1 ≤ N ∧ ∀ (n K : ℕ), N ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
          jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦
              (scaleDebiasedEstimate F x k - F (xStar μ)) ^ 2) <
            ∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n) := by
  intro hlit
  obtain ⟨F, μ, hprob, hF, hpos, hμ, _, _, hineq, N₁, _, hN₁⟩ :=
    rademacher_2d_scaling_counterexample
  obtain ⟨N₂, _, hN₂⟩ := @hlit μ hprob F 1 hF hμ hpos zero_lt_one hineq
  let n : ℕ := max N₁ N₂
  have h1 := hN₁ n (le_max_left _ _)
  have h2 := hN₂ n n (le_max_right _ _) (by linarith)
  exact lt_asymm h1 h2

end Papers.arxiv_2208_07996
