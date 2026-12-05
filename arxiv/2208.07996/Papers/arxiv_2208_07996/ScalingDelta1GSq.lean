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

public import Papers.arxiv_2208_07996.ScalingDelta1GSqBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Linearized Second-Moment Bound for the First-Order Scaling Numerator

This module formalizes the $L^2$ Taylor linearization estimate for the centered single-bootstrap
scaling numerator $g$, proving
$\mathbb{E}[g^2] \le F(\mathbf{x}^*)^4 (\sigma_1 / n + C_{\mathrm{in}} / n^2) +
C_{\mathrm{rem}} / n^{3/2}$ for all $n \ge 1$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.integral_bootstrapSingleExpect_g_sq_le`:
  asymptotic $L^2$ bound for the single-bootstrap expectation of $g^2$ under
  `HasBoundedFourthDeriv` and `HasFiniteMomentsAllOrders`.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:est_delta1_2}` (§7.2.4): `integral_bootstrapSingleExpect_g_sq_le`.
-/

public section

namespace Papers.arxiv_2208_07996

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

/-! ### Section 1: Second-Moment Bounds for Linear and Cross Terms -/

private lemma scaleLin_sq_bound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C_in ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleLin μ F x k₀) ^ 2))
        (sampleLaw μ n) ∧
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleLin μ F x k₀) ^ 2)
          ∂sampleLaw μ n ≤
        (F (xStar μ)) ^ 4 * (sigma1 F μ / (n : ℝ) + C_in / (n : ℝ) ^ 2) := by
  obtain ⟨C_in, hCin_0, hCin⟩ :=
    bootstrap_inner_sq_expect_approx μ hμ.hasFiniteMomentsUpTo8 (gradVec F (xStar μ))
  refine ⟨C_in, hCin_0, fun n hn ↦ ⟨?_, ?_⟩⟩
  · have hi_bs2 := integrable_bootstrapSingleExpect_norm_sub_pow (n := n)
      (hμ.integrable_norm_sub_xStar_pow 2) le_rfl
    have hA2_asm : AEStronglyMeasurable
        (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleLin μ F x k₀) ^ 2))
        (sampleLaw μ n) :=
      (continuous_bootstrapSingleExpect fun k₀ ↦
        (continuous_scaleLin μ F k₀).pow 2).aestronglyMeasurable
    refine (hi_bs2.const_mul ((F (xStar μ)) ^ 4 * ‖gradVec F (xStar μ)‖ ^ 2)).mono' hA2_asm
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have h0 : 0 ≤ bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleLin μ F x k₀) ^ 2) := by
      rw [bootstrapSingleExpect_def]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Real.norm_of_nonneg h0, ← bootstrapSingleExpect_const_mul]
    refine bootstrapSingleExpect_mono fun k₀ ↦ ?_
    have h1 : |scaleLin μ F x k₀| ≤
        (F (xStar μ)) ^ 2 * (‖gradVec F (xStar μ)‖ * ‖bootstrapMean x k₀ - sampleAvg x‖) := by
      rw [scaleLin_def, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at hsq
    exact hsq.trans_eq (by ring)
  · have heq : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleLin μ F x k₀) ^ 2)) = fun x ↦
        (F (xStar μ)) ^ 4 * bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
          ⟪gradVec F (xStar μ), bootstrapMean x k₀ - sampleAvg x⟫_ℝ ^ 2) := by
      funext x; rw [← bootstrapSingleExpect_const_mul]
      congr 1; funext k₀; rw [scaleLin_def]; ring
    rw [heq, integral_const_mul]
    have h := (abs_le.mp (hCin n hn)).2
    rw [← sigma1_eq_quadForm F μ, inv_mul_eq_div] at h
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma scaleLin_mul_rem_bound {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cont : Continuous F) (hσ1_nn : 0 ≤ sigma1 F μ)
    {C_in C_R2 : ℝ} (hCin_0 : 0 ≤ C_in) (hCR2_0 : 0 ≤ C_R2)
    (hA2_int : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleLin μ F x k₀) ^ 2))
        (sampleLaw μ n))
    (hR2_int : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleRem μ F x k₀) ^ 2))
        (sampleLaw μ n))
    (hA2_exact : ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleLin μ F x k₀) ^ 2)
          ∂sampleLaw μ n ≤
        (F (xStar μ)) ^ 4 * (sigma1 F μ / (n : ℝ) + C_in / (n : ℝ) ^ 2))
    (hR2_le : ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleRem μ F x k₀) ^ 2)
          ∂sampleLaw μ n ≤
        C_R2 / (n : ℝ) ^ 2) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
        |scaleLin μ F x k₀ * scaleRem μ F x k₀|))
      (sampleLaw μ n) ∧
    ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
        |scaleLin μ F x k₀ * scaleRem μ F x k₀|) ∂sampleLaw μ n ≤
      Real.sqrt ((F (xStar μ)) ^ 4 * (sigma1 F μ + C_in)) * Real.sqrt C_R2 /
        (n : ℝ) ^ ((3 : ℝ) / 2) := by
  refine ⟨?_, ?_⟩
  · have hA_abs_c : ∀ k₀ : Fin n → Fin n,
        Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ |scaleLin μ F x k₀|) :=
      fun k₀ ↦ (continuous_scaleLin μ F k₀).abs
    have hR_abs_c : ∀ k₀ : Fin n → Fin n,
        Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ |scaleRem μ F x k₀|) :=
      fun k₀ ↦ (continuous_scaleRem μ hF_cont k₀).abs
    simp_rw [abs_mul]
    exact integrable_bootstrapSingleExpect_mul_of_sq hA_abs_c hR_abs_c
      (by simpa only [sq_abs] using hA2_int) (by simpa only [sq_abs] using hR2_int)
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    let C_A : ℝ := (F (xStar μ)) ^ 4 * (sigma1 F μ + C_in)
    have hCA_0 : 0 ≤ C_A := by dsimp only [C_A]; positivity
    have hA2_le : ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleLin μ F x k₀) ^ 2)
          ∂sampleLaw μ n ≤ C_A / (n : ℝ) := by
      have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        calc (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := le_mul_of_one_le_right hn_pos.le hn1
          _ = (n : ℝ) ^ 2 := (sq _).symm
      have hCin_n : C_in / (n : ℝ) ^ 2 ≤ C_in / (n : ℝ) :=
        div_le_div_of_nonneg_left hCin_0 hn_pos hn_le_sq
      have h1 :
          (F (xStar μ)) ^ 4 * (sigma1 F μ / (n : ℝ) + C_in / (n : ℝ) ^ 2) ≤ C_A / (n : ℝ) := by
        calc (F (xStar μ)) ^ 4 * (sigma1 F μ / (n : ℝ) + C_in / (n : ℝ) ^ 2)
            ≤ (F (xStar μ)) ^ 4 * (sigma1 F μ / (n : ℝ) + C_in / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (add_le_add le_rfl hCin_n) (by positivity)
          _ = C_A / (n : ℝ) := by dsimp only [C_A]; ring
      exact hA2_exact.trans h1
    have hcs := jointSingleExpect_abs_mul_le_sqrt μ
      (continuous_scaleLin (n := n) μ F) (continuous_scaleRem (n := n) μ hF_cont) hA2_int hR2_int
    have hsA : Real.sqrt (∫ x, bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ (scaleLin μ F x k₀) ^ 2) ∂sampleLaw μ n) ≤
        Real.sqrt C_A / Real.sqrt (n : ℝ) := by
      have h := Real.sqrt_le_sqrt hA2_le; rwa [Real.sqrt_div hCA_0] at h
    have hsR : Real.sqrt (∫ x, bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ (scaleRem μ F x k₀) ^ 2) ∂sampleLaw μ n) ≤
        Real.sqrt C_R2 / (n : ℝ) := by
      have h := Real.sqrt_le_sqrt hR2_le
      rwa [Real.sqrt_div hCR2_0, Real.sqrt_sq hn_pos.le] at h
    have hrpow : Real.sqrt (n : ℝ) * (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      norm_num
    calc ∫ x, bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
            |scaleLin μ F x k₀ * scaleRem μ F x k₀|) ∂sampleLaw μ n
        ≤ (Real.sqrt C_A / Real.sqrt (n : ℝ)) * (Real.sqrt C_R2 / (n : ℝ)) :=
          hcs.trans (mul_le_mul hsA hsR (Real.sqrt_nonneg _) (by positivity))
      _ = Real.sqrt C_A * Real.sqrt C_R2 / (Real.sqrt (n : ℝ) * (n : ℝ)) := by ring
      _ = Real.sqrt C_A * Real.sqrt C_R2 / (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [hrpow]

/-! ### Section 2: Asymptotic $L^2$ Bound for $g$ -/

/-- Asymptotic $L^2$ upper bound for the single-bootstrap expectation of the squared linearized
scaling numerator $g^2$: under `HasBoundedFourthDeriv F` and `HasFiniteMomentsAllOrders μ`,
there exist constants $C_{\mathrm{in}}, C_{\mathrm{rem}} \ge 0$ such that for all $n \ge 1$,
$\mathbb{E}[g^2] \le F(\mathbf{x}^*)^4 (\sigma_1 / n + C_{\mathrm{in}} / n^2) +
C_{\mathrm{rem}} / n^{3/2}$. -/
lemma integral_bootstrapSingleExpect_g_sq_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C_in ≥ (0 : ℝ), ∃ C_rem ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
          (F (bootstrapMean x k₀) *
              bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (F (bootstrapMean x k₁)) ^ 2) -
            (F (bootstrapMean x k₀)) ^ 2 *
              bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ F (bootstrapMean x k₁))) ^ 2)
          ∂sampleLaw μ n ≤
        (F (xStar μ)) ^ 4 * (sigma1 F μ / (n : ℝ) + C_in / (n : ℝ) ^ 2) +
          C_rem / (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  have hσ1_nn : 0 ≤ sigma1 F μ := sigma1_nonneg F μ (integrable_sub_xStar_mul_allOrders hμ)
  obtain ⟨C_in, hCin_0, hA2⟩ := scaleLin_sq_bound μ F hμ
  obtain ⟨C_R2, hCR2_0, hR2⟩ := scaleRem_sq_bound μ hF hμ
  let Fstar := F (xStar μ)
  let C_A : ℝ := Fstar ^ 4 * (sigma1 F μ + C_in)
  let C_rem : ℝ := 2 * Real.sqrt C_A * Real.sqrt C_R2 + C_R2
  refine ⟨C_in, hCin_0, C_rem, by dsimp only [C_rem]; positivity, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  rcases hA2 n hn with ⟨hA2_int, hA2_exact⟩
  rcases hR2 n hn with ⟨hR2_int, hR2_le⟩
  rcases scaleLin_mul_rem_bound hn μ hF_cont hσ1_nn hCin_0 hCR2_0 hA2_int hR2_int
      hA2_exact hR2_le with ⟨hAR_int, hAR_le⟩
  have hR2_32 : ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleRem μ F x k₀) ^ 2) ∂sampleLaw μ n ≤
      C_R2 / (n : ℝ) ^ ((3 : ℝ) / 2) := by
    refine hR2_le.trans (div_le_div_of_nonneg_left hCR2_0 (Real.rpow_pos_of_pos hn_pos _) ?_)
    rw [← Real.rpow_natCast (n : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hpt_g2 : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleG F x k₀) ^ 2) ≤
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleLin μ F x k₀) ^ 2) +
          2 * bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
            |scaleLin μ F x k₀ * scaleRem μ F x k₀|) +
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleRem μ F x k₀) ^ 2) := fun x ↦ by
    rw [← bootstrapSingleExpect_const_mul, ← bootstrapSingleExpect_add,
      ← bootstrapSingleExpect_add]
    refine bootstrapSingleExpect_mono fun k₀ ↦ ?_
    have heq : scaleG F x k₀ = scaleLin μ F x k₀ + scaleRem μ F x k₀ := by
      rw [scaleRem_def]; ring
    rw [heq]
    linarith [le_abs_self (scaleLin μ F x k₀ * scaleRem μ F x k₀),
      show (scaleLin μ F x k₀ + scaleRem μ F x k₀) ^ 2 =
        (scaleLin μ F x k₀) ^ 2 + 2 * (scaleLin μ F x k₀ * scaleRem μ F x k₀) +
          (scaleRem μ F x k₀) ^ 2 by ring]
  have hg2_asm : AEStronglyMeasurable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleG F x k₀) ^ 2))
      (sampleLaw μ n) :=
    (continuous_bootstrapSingleExpect fun k₀ ↦
      (continuous_scaleG hF_cont k₀).pow 2).aestronglyMeasurable
  have hg2_int : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleG F x k₀) ^ 2))
      (sampleLaw μ n) := by
    refine (scaleDelta_integrable_add_fn
      (scaleDelta_integrable_add_fn hA2_int (hAR_int.const_mul 2)) hR2_int).mono'
      hg2_asm (Filter.Eventually.of_forall fun x ↦ ?_)
    have h0 : 0 ≤ bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleG F x k₀) ^ 2) := by
      rw [bootstrapSingleExpect_def]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Real.norm_of_nonneg h0]
    exact hpt_g2 x
  have hmono_g := integral_mono hg2_int
    (scaleDelta_integrable_add_fn
      (scaleDelta_integrable_add_fn hA2_int (hAR_int.const_mul 2)) hR2_int) hpt_g2
  rw [integral_add (scaleDelta_integrable_add_fn hA2_int (hAR_int.const_mul 2)) hR2_int,
    integral_add hA2_int (hAR_int.const_mul 2), integral_const_mul] at hmono_g
  have hgsq : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
        (F (bootstrapMean x k₀) *
            bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (F (bootstrapMean x k₁)) ^ 2) -
          (F (bootstrapMean x k₀)) ^ 2 *
            bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ F (bootstrapMean x k₁))) ^ 2)) =
      fun x ↦ bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleG F x k₀) ^ 2) := by
    funext x; congr 1; funext k₀; rw [scaleG_def]
  rw [hgsq]
  calc ∫ x, bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleG F x k₀) ^ 2) ∂sampleLaw μ n
      ≤ Fstar ^ 4 * (sigma1 F μ / (n : ℝ) + C_in / (n : ℝ) ^ 2) +
          2 * (Real.sqrt C_A * Real.sqrt C_R2 / (n : ℝ) ^ ((3 : ℝ) / 2)) +
            C_R2 / (n : ℝ) ^ ((3 : ℝ) / 2) :=
        hmono_g.trans
          (add_le_add (add_le_add hA2_exact (mul_le_mul_of_nonneg_left hAR_le zero_le_two))
            hR2_32)
    _ = Fstar ^ 4 * (sigma1 F μ / (n : ℝ) + C_in / (n : ℝ) ^ 2) +
          C_rem / (n : ℝ) ^ ((3 : ℝ) / 2) := by dsimp only [C_rem]; ring

end Papers.arxiv_2208_07996
