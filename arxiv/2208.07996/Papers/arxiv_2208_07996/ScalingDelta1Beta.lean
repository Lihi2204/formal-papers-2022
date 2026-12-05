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

public import Papers.arxiv_2208_07996.ScalingDelta1Denom

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Remainder Bound for the First-Order Scaling Fluctuation

This module formalizes the $O(n^{-4})$ second-moment bound for the conditional bootstrap
expectation of the linearized scaling numerator and the $O(n^{-5/2})$ remainder bound on
$\mathbb{E}[\beta]$ in the decomposition $\delta_1^2 = \alpha + \beta$ when $K \ge C_K n$,
re-exporting `ScalingDelta1Denom`, `ScalingDelta1Alpha`, and `ScalingDelta1Helpers`, proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.est_scaleDelta1_beta`:
  remainder bound $|\mathbb{E}[\beta]| \le C n^{-5/2}$ for all $n \ge 1$ and $K \ge C_K n$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:est_delta1_2}` (§7.2.4, lines 1359–1446): `est_scaleDelta1_beta`.
-/

public section

namespace Papers.arxiv_2208_07996

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

/-! ### Remainder Bound on $\beta$ -/

private lemma integrable_bootstrapMultiExpect_Q_sq_sq {d n K : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦
        (scalingS1 F x k *
            bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) -
          scalingS2 F x k *
            bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ^ 2)) ^ 2)
      (sampleLaw μ n) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  rcases continuous_bootstrapExpect_pair (n := n) hF_cont with ⟨hE1_c, hE2_c⟩
  have hE2_8 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 4) ^ 2)
      (sampleLaw μ n) := by
    simpa only [← pow_mul, show (2 ^ 3 : ℕ) = 4 * 2 by rfl] using
      integrable_bootstrapSingleExpect_F_pow_two_pow hn 2 3 (by omega) hF hμ
  have hE1_8 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ^ 4) ^ 2)
      (sampleLaw μ n) := by
    simpa only [pow_one, ← pow_mul, show (2 ^ 3 : ℕ) = 4 * 2 by rfl] using
      integrable_bootstrapSingleExpect_F_pow_two_pow hn 1 3 (by omega) hF hμ
  have hS1_c : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scalingS1 F x k) ^ 4)) :=
    continuous_bootstrapMultiExpect fun k ↦ (continuous_scalingS1 hF_cont k).pow 4
  have hS2_c : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scalingS2 F x k) ^ 4)) :=
    continuous_bootstrapMultiExpect fun k ↦ (continuous_scalingS2 hF_cont k).pow 4
  have hS1_sq : Integrable (fun x ↦
      (bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scalingS1 F x k) ^ 4)) ^ 2)
      (sampleLaw μ n) := by
    have h_asm : AEStronglyMeasurable (fun x ↦
        (bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scalingS1 F x k) ^ 4)) ^ 2)
        (sampleLaw μ n) := (hS1_c.pow 2).aestronglyMeasurable
    refine (integrable_bootstrapMultiExpect_scalingS1_pow (K := K) hF hμ 8).mono' h_asm
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h :=
      scaleDelta_sq_bootstrapMultiExpect_le (fun k : Fin K → Fin n → Fin n ↦ (scalingS1 F x k) ^ 4)
    have heq : (fun k : Fin K → Fin n → Fin n ↦ ((scalingS1 F x k) ^ 4) ^ 2) =
        fun k ↦ (scalingS1 F x k) ^ 8 := by funext k; ring
    rwa [heq] at h
  have hS2_sq : Integrable (fun x ↦
      (bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scalingS2 F x k) ^ 4)) ^ 2)
      (sampleLaw μ n) := by
    have h_asm : AEStronglyMeasurable (fun x ↦
        (bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scalingS2 F x k) ^ 4)) ^ 2)
        (sampleLaw μ n) := (hS2_c.pow 2).aestronglyMeasurable
    refine (integrable_bootstrapMultiExpect_scalingS2_pow (K := K) hF hμ 8).mono' h_asm
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h :=
      scaleDelta_sq_bootstrapMultiExpect_le (fun k : Fin K → Fin n → Fin n ↦ (scalingS2 F x k) ^ 4)
    have heq : (fun k : Fin K → Fin n → Fin n ↦ ((scalingS2 F x k) ^ 4) ^ 2) =
        fun k ↦ (scalingS2 F x k) ^ 8 := by funext k; ring
    rwa [heq] at h
  have hE2_4_asm : AEStronglyMeasurable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 4)
      (sampleLaw μ n) := (hE2_c.pow 4).aestronglyMeasurable
  have hE1_4_asm : AEStronglyMeasurable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ^ 4)
      (sampleLaw μ n) := (hE1_c.pow 4).aestronglyMeasurable
  have hp1 := scaleDelta_integrable_mul_of_integrable_sq
    hE2_4_asm hS1_c.aestronglyMeasurable hE2_8 hS1_sq
  have hp2 := scaleDelta_integrable_mul_of_integrable_sq
    hE1_4_asm hS2_c.aestronglyMeasurable hE1_8 hS2_sq
  have hQ_c := continuous_bootstrapMultiExpect fun k : Fin K → Fin n → Fin n ↦
    (((continuous_scalingS1 hF_cont k).mul hE2_c).sub
      ((continuous_scalingS2 hF_cont k).mul hE1_c)).pow 2
  have hQ2_asm : AEStronglyMeasurable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦
        (scalingS1 F x k *
            bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) -
          scalingS2 F x k *
            bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ^ 2)) ^ 2)
      (sampleLaw μ n) := (hQ_c.pow 2).aestronglyMeasurable
  refine ((scaleDelta_integrable_add_fn hp1 hp2).const_mul 8).mono' hQ2_asm
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := scaleDelta_sq_bootstrapMultiExpect_le (fun k : Fin K → Fin n → Fin n ↦
    (scalingS1 F x k *
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) -
      scalingS2 F x k *
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ^ 2)
  have h2 : bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦
      ((scalingS1 F x k *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) -
        scalingS2 F x k *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ^ 2) ^ 2) ≤
      8 * ((bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 4 *
          bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scalingS1 F x k) ^ 4) +
        (bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ^ 4 *
          bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scalingS2 F x k) ^ 4)) := by
    rw [← bootstrapMultiExpect_const_mul, ← bootstrapMultiExpect_const_mul,
      ← bootstrapMultiExpect_add, ← bootstrapMultiExpect_const_mul]
    refine bootstrapMultiExpect_mono fun k ↦ ?_
    rw [← pow_mul]; exact (sub_pow_four_le _ _).trans_eq (by ring)
  exact h1.trans h2

private lemma integral_bootstrapMultiExpect_Q_sq_sq_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {C_K : ℝ} (hCK : 0 < C_K)
    (hF : HasBoundedFourthDeriv F) (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C ≥ (0 : ℝ), ∀ (n K : ℕ), 1 ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        (bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦
          (scalingS1 F x k *
              bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) -
            scalingS2 F x k *
              bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ^ 2)) ^ 2
          ∂sampleLaw μ n ≤ C / (n : ℝ) ^ 4 := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  obtain ⟨M₁₆, hM16_0, hM16⟩ := sample_and_bootstrap_F_moments_bound (l := 16) (by omega) μ hF hμ
  obtain ⟨M₈, hM8_0, hM8⟩ := sample_and_bootstrap_F_moments_bound (l := 8) (by omega) μ hF hμ
  obtain ⟨C_s, hCs_0, hCs⟩ := bootstrap_s1_s2_moments_bound (l := 8) (by omega) μ hF hμ
  let C : ℝ := 8 * (Real.sqrt M₁₆ + Real.sqrt M₈) * (Real.sqrt C_s / C_K ^ 2)
  refine ⟨C, by dsimp [C]; positivity, fun n K hn hKn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK : 1 ≤ K := Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hCK hn_pos) hKn))
  let E₁ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x ↦ bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))
  let E₂ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x ↦ bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)
  rcases continuous_bootstrapExpect_pair (n := n) hF_cont with ⟨hE1_c, hE2_c⟩
  let Q : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin K → Fin n → Fin n) → ℝ :=
    fun x k ↦ scalingS1 F x k * E₂ x - scalingS2 F x k * E₁ x
  let S₁ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x ↦ bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scalingS1 F x k) ^ 4)
  let S₂ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x ↦ bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scalingS2 F x k) ^ 4)
  have hS1_cont : Continuous S₁ :=
    continuous_bootstrapMultiExpect fun k ↦ (continuous_scalingS1 hF_cont k).pow 4
  have hS2_cont : Continuous S₂ :=
    continuous_bootstrapMultiExpect fun k ↦ (continuous_scalingS2 hF_cont k).pow 4
  have hE2_8_int : Integrable (fun x ↦ ((E₂ x) ^ 4) ^ 2) (sampleLaw μ n) := by
    simpa only [← pow_mul, show (2 ^ 3 : ℕ) = 4 * 2 by rfl] using
      integrable_bootstrapSingleExpect_F_pow_two_pow hn 2 3 (by omega) hF hμ
  have hE1_8_int : Integrable (fun x ↦ ((E₁ x) ^ 4) ^ 2) (sampleLaw μ n) := by
    simpa only [pow_one, ← pow_mul, show (2 ^ 3 : ℕ) = 4 * 2 by rfl] using
      integrable_bootstrapSingleExpect_F_pow_two_pow hn 1 3 (by omega) hF hμ
  have hS1_sq_int : Integrable (fun x ↦ (S₁ x) ^ 2) (sampleLaw μ n) := by
    have h_asm : AEStronglyMeasurable (fun x ↦ (S₁ x) ^ 2) (sampleLaw μ n) :=
      (hS1_cont.pow 2).aestronglyMeasurable
    refine (integrable_bootstrapMultiExpect_scalingS1_pow (K := K) hF hμ 8).mono' h_asm
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := scaleDelta_sq_bootstrapMultiExpect_le
      (fun k : Fin K → Fin n → Fin n ↦ (scalingS1 F x k) ^ 4)
    have heq : (fun k : Fin K → Fin n → Fin n ↦ ((scalingS1 F x k) ^ 4) ^ 2) =
        fun k ↦ (scalingS1 F x k) ^ 8 := by funext k; ring
    rwa [heq] at h
  have hS2_sq_int : Integrable (fun x ↦ (S₂ x) ^ 2) (sampleLaw μ n) := by
    have h_asm : AEStronglyMeasurable (fun x ↦ (S₂ x) ^ 2) (sampleLaw μ n) :=
      (hS2_cont.pow 2).aestronglyMeasurable
    refine (integrable_bootstrapMultiExpect_scalingS2_pow (K := K) hF hμ 8).mono' h_asm
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := scaleDelta_sq_bootstrapMultiExpect_le
      (fun k : Fin K → Fin n → Fin n ↦ (scalingS2 F x k) ^ 4)
    have heq : (fun k : Fin K → Fin n → Fin n ↦ ((scalingS2 F x k) ^ 4) ^ 2) =
        fun k ↦ (scalingS2 F x k) ^ 8 := by funext k; ring
    rwa [heq] at h
  have hE2_8_le : ∫ x, ((E₂ x) ^ 4) ^ 2 ∂sampleLaw μ n ≤ M₁₆ := by
    have hmono := integral_mono hE2_8_int
      (integrable_bootstrapSingleExpect_abs_F_pow (n := n) hF hμ 16) fun x ↦ by
      rw [← pow_mul, show 4 * 2 = 2 ^ 3 by rfl]
      exact bootstrapSingleExpect_F_pow_two_pow_abs_le hn 2 3 (by omega) F x
    exact hmono.trans (hM16 n hn).2
  have hE1_8_le : ∫ x, ((E₁ x) ^ 4) ^ 2 ∂sampleLaw μ n ≤ M₈ := by
    have hmono := integral_mono hE1_8_int
      (integrable_bootstrapSingleExpect_abs_F_pow (n := n) hF hμ 8) fun x ↦ by
      rw [← pow_mul, show 4 * 2 = 8 by rfl]
      simpa only [pow_one, one_mul, show (2 ^ 3 : ℕ) = 8 by rfl] using
        bootstrapSingleExpect_F_pow_two_pow_abs_le hn 1 3 (by omega) F x
    exact hmono.trans (hM8 n hn).2
  have hCK_le : C_K ^ 2 * (n : ℝ) ^ 4 ≤ ((K : ℝ) * (n : ℝ)) ^ 2 := by
    calc C_K ^ 2 * (n : ℝ) ^ 4 = ((C_K * (n : ℝ)) * (n : ℝ)) ^ 2 := by ring
      _ ≤ ((K : ℝ) * (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hKn hn_pos.le) 2
  have hrpow : ((K : ℝ) * (n : ℝ)) ^ (((8 : ℕ) : ℝ) / 2) = ((K : ℝ) * (n : ℝ)) ^ 4 := by norm_num
  have hS1_sq_le : Real.sqrt (∫ x, (S₁ x) ^ 2 ∂sampleLaw μ n) ≤
      Real.sqrt C_s / (C_K ^ 2 * (n : ℝ) ^ 4) := by
    have h1 : ∫ x, (S₁ x) ^ 2 ∂sampleLaw μ n ≤ C_s / ((K : ℝ) * (n : ℝ)) ^ 4 := by
      have hmono := integral_mono hS1_sq_int
        (integrable_bootstrapMultiExpect_abs_scalingS1_pow (n := n) (K := K) hF hμ 8) fun x ↦ by
        have h := scaleDelta_sq_bootstrapMultiExpect_le
          (fun k : Fin K → Fin n → Fin n ↦ (scalingS1 F x k) ^ 4)
        have heq : (fun k : Fin K → Fin n → Fin n ↦ ((scalingS1 F x k) ^ 4) ^ 2) =
            fun k ↦ |scalingS1 F x k| ^ 8 := by
          funext k; rw [← pow_mul, abs_pow_two_mul _ 4]
        rwa [heq] at h
      have hs := (hCs n K hn hK).1; rw [hrpow, jointExpect_def] at hs; exact hmono.trans hs
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_div hCs_0, show ((K : ℝ) * (n : ℝ)) ^ 4 = (((K : ℝ) * (n : ℝ)) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)] at h2
    exact h2.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hCK_le)
  have hS2_sq_le : Real.sqrt (∫ x, (S₂ x) ^ 2 ∂sampleLaw μ n) ≤
      Real.sqrt C_s / (C_K ^ 2 * (n : ℝ) ^ 4) := by
    have h1 : ∫ x, (S₂ x) ^ 2 ∂sampleLaw μ n ≤ C_s / ((K : ℝ) * (n : ℝ)) ^ 4 := by
      have hmono := integral_mono hS2_sq_int
        (integrable_bootstrapMultiExpect_abs_scalingS2_pow (n := n) (K := K) hF hμ 8) fun x ↦ by
        have h := scaleDelta_sq_bootstrapMultiExpect_le
          (fun k : Fin K → Fin n → Fin n ↦ (scalingS2 F x k) ^ 4)
        have heq : (fun k : Fin K → Fin n → Fin n ↦ ((scalingS2 F x k) ^ 4) ^ 2) =
            fun k ↦ |scalingS2 F x k| ^ 8 := by
          funext k; rw [← pow_mul, abs_pow_two_mul _ 4]
        rwa [heq] at h
      have hs := (hCs n K hn hK).2; rw [hrpow, jointExpect_def] at hs; exact hmono.trans hs
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_div hCs_0, show ((K : ℝ) * (n : ℝ)) ^ 4 = (((K : ℝ) * (n : ℝ)) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)] at h2
    exact h2.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hCK_le)
  have hE2_4_asm : AEStronglyMeasurable (fun x ↦ (E₂ x) ^ 4) (sampleLaw μ n) :=
    (hE2_c.pow 4).aestronglyMeasurable
  have hE1_4_asm : AEStronglyMeasurable (fun x ↦ (E₁ x) ^ 4) (sampleLaw μ n) :=
    (hE1_c.pow 4).aestronglyMeasurable
  have hp1_int := scaleDelta_integrable_mul_of_integrable_sq hE2_4_asm
    hS1_cont.aestronglyMeasurable hE2_8_int hS1_sq_int
  have hp2_int := scaleDelta_integrable_mul_of_integrable_sq hE1_4_asm
    hS2_cont.aestronglyMeasurable hE1_8_int hS2_sq_int
  have hQ_sq_sq_int := integrable_bootstrapMultiExpect_Q_sq_sq (K := K) hn μ hF hμ
  have hmono_all := integral_mono hQ_sq_sq_int
    ((scaleDelta_integrable_add_fn hp1_int.norm hp2_int.norm).const_mul 8) fun x ↦ by
      have h1 := scaleDelta_sq_bootstrapMultiExpect_le (fun k : Fin K → Fin n → Fin n ↦ (Q x k) ^ 2)
      have hrhs : 8 * ((E₂ x) ^ 4 * S₁ x + (E₁ x) ^ 4 * S₂ x) =
          bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦
            8 * ((E₂ x) ^ 4 * (scalingS1 F x k) ^ 4 + (E₁ x) ^ 4 * (scalingS2 F x k) ^ 4)) := by
        dsimp [S₁, S₂]
        rw [bootstrapMultiExpect_const_mul, bootstrapMultiExpect_add,
          bootstrapMultiExpect_const_mul, bootstrapMultiExpect_const_mul]
      have hpt : bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ ((Q x k) ^ 2) ^ 2) ≤
          8 * ((E₂ x) ^ 4 * S₁ x + (E₁ x) ^ 4 * S₂ x) := by
        rw [hrhs]; refine bootstrapMultiExpect_mono fun k ↦ ?_
        rw [← pow_mul]; exact (sub_pow_four_le _ _).trans_eq (by ring)
      have ha1 := le_abs_self ((E₂ x) ^ 4 * S₁ x)
      have ha2 := le_abs_self ((E₁ x) ^ 4 * S₂ x)
      dsimp only [Q, E₁, E₂] at h1 hpt
      simp only [Real.norm_eq_abs]
      linarith
  rw [integral_const_mul, integral_add hp1_int.norm hp2_int.norm] at hmono_all
  have hcs1 := integral_abs_mul_le_sqrt hE2_4_asm hS1_cont.aestronglyMeasurable hE2_8_int hS1_sq_int
  have hcs2 := integral_abs_mul_le_sqrt hE1_4_asm hS2_cont.aestronglyMeasurable hE1_8_int hS2_sq_int
  have hb1 : ∫ x, |(E₂ x) ^ 4 * S₁ x| ∂sampleLaw μ n ≤
      Real.sqrt M₁₆ * (Real.sqrt C_s / (C_K ^ 2 * (n : ℝ) ^ 4)) :=
    hcs1.trans (mul_le_mul (Real.sqrt_le_sqrt hE2_8_le) hS1_sq_le
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hb2 : ∫ x, |(E₁ x) ^ 4 * S₂ x| ∂sampleLaw μ n ≤
      Real.sqrt M₈ * (Real.sqrt C_s / (C_K ^ 2 * (n : ℝ) ^ 4)) :=
    hcs2.trans (mul_le_mul (Real.sqrt_le_sqrt hE1_8_le) hS2_sq_le
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  calc ∫ x, (bootstrapMultiExpect (fun k ↦ (Q x k) ^ 2)) ^ 2 ∂sampleLaw μ n
      ≤ 8 * (Real.sqrt M₁₆ * (Real.sqrt C_s / (C_K ^ 2 * (n : ℝ) ^ 4)) +
          Real.sqrt M₈ * (Real.sqrt C_s / (C_K ^ 2 * (n : ℝ) ^ 4))) :=
        hmono_all.trans (mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (by norm_num))
    _ = C / (n : ℝ) ^ 4 := by dsimp [C]; ring

/-- Asymptotic $O(n^{-5/2})$ bound on the expectation of the denominator remainder `scaleBeta`
when $K \ge C_K n$. -/
lemma est_scaleDelta1_beta {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {C_K : ℝ} (hCK : 0 < C_K)
    (hF : HasBoundedFourthDeriv F) (hμ : HasFiniteMomentsAllOrders μ)
    (hpos : HasPositiveLowerBound F) :
    ∃ C ≥ (0 : ℝ), ∀ (n K : ℕ), 1 ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
      |jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ scaleBeta F μ x k)| ≤
        C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  rcases (hasPositiveLowerBound_iff F).mp hpos with ⟨B, hB, hFB⟩
  obtain ⟨C_U, hCU_0, hCU⟩ := integral_F_pow_four_sub_E2_pow_four_sq_le μ hF hμ
  obtain ⟨C_Q, hCQ_0, hCQ⟩ := integral_bootstrapMultiExpect_Q_sq_sq_le μ hCK hF hμ
  refine ⟨(B ^ 12)⁻¹ * (Real.sqrt C_U * Real.sqrt C_Q), by positivity, fun n K hn hKn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let Fstar := F (xStar μ)
  rcases continuous_bootstrapExpect_pair (n := n) hF_cont with ⟨hE1_c, hE2_c⟩
  have hFbar_c := hF_cont.comp (continuous_sampleAvg (d := d) (n := n))
  let U : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦
    (F (sampleAvg x)) ^ 4 * Fstar ^ 4 -
      (bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 4
  let V : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦
    bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦
      (scalingS1 F x k *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) -
        scalingS2 F x k *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ^ 2)
  have hU_c : Continuous U := ((hFbar_c.pow 4).mul continuous_const).sub (hE2_c.pow 4)
  have hV_c : Continuous V := continuous_bootstrapMultiExpect fun k ↦
    (((continuous_scalingS1 hF_cont k).mul hE2_c).sub
      ((continuous_scalingS2 hF_cont k).mul hE1_c)).pow 2
  have hU_asm : AEStronglyMeasurable (fun x ↦ U x) (sampleLaw μ n) := hU_c.aestronglyMeasurable
  have hV_asm : AEStronglyMeasurable (fun x ↦ V x) (sampleLaw μ n) := hV_c.aestronglyMeasurable
  have hU2_int := integrable_F_pow_four_sub_E2_pow_four_sq hn μ hF hμ
  have hV2_int := integrable_bootstrapMultiExpect_Q_sq_sq (K := K) hn μ hF hμ
  have hUV_int := scaleDelta_integrable_mul_of_integrable_sq hU_asm hV_asm hU2_int hV2_int
  have hbeta_int := integrable_bootstrapMultiExpect_scaleBeta (K := K) hn μ hF hμ hpos
  have hpt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      |bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ scaleBeta F μ x k)| ≤
        (B ^ 12)⁻¹ * |U x * V x| := fun x ↦ by
    have hE2_ge := bootstrapSingleExpect_F_sq_ge hn hB hFB x
    have hE2_0 : 0 ≤
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) :=
      (sq_nonneg B).trans hE2_ge
    have hFs_ge : B ≤ Fstar := hFB (xStar μ)
    have hden_ge : B ^ 12 ≤
        (bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 4 * Fstar ^ 4 := by
      have h1 : B ^ 8 ≤
          (bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 4 :=
        (show B ^ 8 = (B ^ 2) ^ 4 by ring).symm ▸ pow_le_pow_left₀ (by positivity) hE2_ge 4
      have h2 : B ^ 4 ≤ Fstar ^ 4 := pow_le_pow_left₀ hB.le hFs_ge 4
      calc B ^ 12 = B ^ 8 * B ^ 4 := by ring
        _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hpull : bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ scaleBeta F μ x k) =
        (U x / ((bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 4 * Fstar ^ 4)) * V x := by
      simp_rw [scaleBeta_def]
      rw [bootstrapMultiExpect_const_mul]
    have hV0 : 0 ≤ V x := by
      dsimp [V]; rw [bootstrapMultiExpect_def]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hden_0 : 0 ≤
        (bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 4 * Fstar ^ 4 := by
      positivity
    rw [hpull, abs_mul, abs_div, abs_of_nonneg hden_0, abs_of_nonneg hV0]
    have hdiv := div_le_div_of_nonneg_left (abs_nonneg (U x)) (by positivity : 0 < B ^ 12) hden_ge
    simp only [div_eq_inv_mul] at hdiv
    rw [abs_mul, abs_of_nonneg hV0]
    calc |U x| / ((bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 4 * Fstar ^ 4) * V x
        ≤ ((B ^ 12)⁻¹ * |U x|) * V x := by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right hdiv hV0
      _ = (B ^ 12)⁻¹ * (|U x| * V x) := by ring
  have hle_abs : |jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ scaleBeta F μ x k)| ≤
      (B ^ 12)⁻¹ * ∫ x, |U x * V x| ∂sampleLaw μ n := by
    rw [jointExpect_def]
    refine abs_integral_le_integral_abs.trans ?_
    have hmono := integral_mono hbeta_int.norm (hUV_int.norm.const_mul ((B ^ 12)⁻¹)) fun x ↦ by
      simpa only [Real.norm_eq_abs] using hpt x
    rwa [integral_const_mul] at hmono
  have hcs := integral_abs_mul_le_sqrt hU_asm hV_asm hU2_int hV2_int
  have hsU : Real.sqrt (∫ x, (U x) ^ 2 ∂sampleLaw μ n) ≤ Real.sqrt C_U / Real.sqrt (n : ℝ) := by
    have h := Real.sqrt_le_sqrt (hCU n hn); rwa [Real.sqrt_div hCU_0] at h
  have hsV : Real.sqrt (∫ x, (V x) ^ 2 ∂sampleLaw μ n) ≤ Real.sqrt C_Q / (n : ℝ) ^ 2 := by
    have h := Real.sqrt_le_sqrt (hCQ n K hn hKn)
    rwa [Real.sqrt_div hCQ_0, show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)] at h
  have hrpow : Real.sqrt (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
  calc |jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ scaleBeta F μ x k)|
      ≤ (B ^ 12)⁻¹ * ((Real.sqrt C_U / Real.sqrt (n : ℝ)) * (Real.sqrt C_Q / (n : ℝ) ^ 2)) :=
        hle_abs.trans (mul_le_mul_of_nonneg_left
          (hcs.trans (mul_le_mul hsU hsV (Real.sqrt_nonneg _) (by positivity))) (by positivity))
    _ = (B ^ 12)⁻¹ * (Real.sqrt C_U * Real.sqrt C_Q) / (Real.sqrt (n : ℝ) * (n : ℝ) ^ 2) := by
        ring
    _ = (B ^ 12)⁻¹ * (Real.sqrt C_U * Real.sqrt C_Q) / (n : ℝ) ^ ((5 : ℝ) / 2) := by rw [hrpow]

end Papers.arxiv_2208_07996
