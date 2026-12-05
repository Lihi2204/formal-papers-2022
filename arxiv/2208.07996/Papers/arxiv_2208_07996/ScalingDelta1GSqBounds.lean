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

public import Papers.arxiv_2208_07996.ScalingDelta1Beta

import Papers.arxiv_2208_07996.ScalingDelta1Rem
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Linearization Terms, Continuity, and Remainder Bounds for $g$

Taylor linearization components (`scaleG`, `scaleLin`, `scaleRem`, `scalePolyP`, `scaleWeightW`),
continuity lemmas, fourth-moment bounds, and the $O(n^{-2})$ remainder second-moment bound
`scaleRem_sq_bound` under standard Lean axioms.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`),
`\label{eqn:est_delta1_2}` (§7.2.4): `scaleRem_sq_bound`.
-/

public section

namespace Papers.arxiv_2208_07996

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

/-! ### Section 1: Linearization Terms and Continuity -/

/-- Centered single-bootstrap scaling numerator $g(x, k_0)$. -/
noncomputable def scaleG {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k₀ : Fin n → Fin n) : ℝ :=
  F (bootstrapMean x k₀) *
      bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (F (bootstrapMean x k₁)) ^ 2) -
    (F (bootstrapMean x k₀)) ^ 2 *
      bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ F (bootstrapMean x k₁))

/-- Defining formula for `scaleG`. -/
lemma scaleG_def {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k₀ : Fin n → Fin n) :
    scaleG F x k₀ = F (bootstrapMean x k₀) *
        bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (F (bootstrapMean x k₁)) ^ 2) -
      (F (bootstrapMean x k₀)) ^ 2 *
        bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ F (bootstrapMean x k₁)) := by rfl

/-- First-order linear approximation of `scaleG` around the sample average. -/
noncomputable def scaleLin {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (k₀ : Fin n → Fin n) : ℝ :=
  -(F (xStar μ)) ^ 2 * ⟪gradVec F (xStar μ), bootstrapMean x k₀ - sampleAvg x⟫_ℝ

/-- Defining formula for `scaleLin`. -/
lemma scaleLin_def {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (k₀ : Fin n → Fin n) : scaleLin μ F x k₀ =
    -(F (xStar μ)) ^ 2 * ⟪gradVec F (xStar μ), bootstrapMean x k₀ - sampleAvg x⟫_ℝ := by rfl

/-- Remainder `scaleG - scaleLin` in the linearization of `scaleG`. -/
noncomputable def scaleRem {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (k₀ : Fin n → Fin n) : ℝ := scaleG F x k₀ - scaleLin μ F x k₀

/-- Defining formula for `scaleRem`. -/
lemma scaleRem_def {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (k₀ : Fin n → Fin n) : scaleRem μ F x k₀ = scaleG F x k₀ - scaleLin μ F x k₀ := by rfl

/-- Polynomial envelope factor $P(x, k_0)$ controlling higher-order Taylor remainders. -/
noncomputable def scalePolyP {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k₀ : Fin n → Fin n) : ℝ :=
  1 + ‖sampleAvg x - xStar μ‖ ^ 16 + ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 16

/-- Weight factor $W(x, k_0)$ capturing small-deviation powers in the remainder bound. -/
noncomputable def scaleWeightW {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k₀ : Fin n → Fin n) : ℝ :=
  ‖sampleAvg x - xStar μ‖ ^ 2 + ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 2 +
    ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 8 +
    bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ ‖bootstrapMean x k₁ - sampleAvg x‖ ^ 2) +
    bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ ‖bootstrapMean x k₁ - sampleAvg x‖ ^ 8)

/-- Continuity of `scaleG F · k₀` in the sample vector `x`. -/
lemma continuous_scaleG {d n : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cont : Continuous F) (k₀ : Fin n → Fin n) :
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ scaleG F x k₀) := by
  rcases continuous_bootstrapExpect_pair (n := n) hF_cont with ⟨hE1_c, hE2_c⟩
  dsimp only [scaleG]
  exact ((hF_cont.comp (continuous_bootstrapMean k₀)).mul hE2_c).sub
    (((hF_cont.comp (continuous_bootstrapMean k₀)).pow 2).mul hE1_c)

/-- Continuity of `scaleLin μ F · k₀` in the sample vector `x`. -/
lemma continuous_scaleLin {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (k₀ : Fin n → Fin n) :
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ scaleLin μ F x k₀) := by
  dsimp only [scaleLin]
  exact continuous_const.mul ((innerSL ℝ (gradVec F (xStar μ))).continuous.comp
    ((continuous_bootstrapMean k₀).sub continuous_sampleAvg))

/-- Continuity of `scaleRem μ F · k₀` in the sample vector `x`. -/
lemma continuous_scaleRem {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF_cont : Continuous F) (k₀ : Fin n → Fin n) :
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ scaleRem μ F x k₀) := by
  dsimp only [scaleRem]
  exact (continuous_scaleG hF_cont k₀).sub (continuous_scaleLin μ F k₀)

/-- Continuity of `scalePolyP μ · k₀` in the sample vector `x`. -/
lemma continuous_scalePolyP {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (k₀ : Fin n → Fin n) :
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ scalePolyP μ x k₀) := by
  dsimp only [scalePolyP]
  exact (continuous_const.add ((continuous_sampleAvg.sub continuous_const).norm.pow 16)).add
    (((continuous_bootstrapMean k₀).sub continuous_sampleAvg).norm.pow 16)

/-- Continuity of `scaleWeightW μ · k₀` in the sample vector `x`. -/
lemma continuous_scaleWeightW {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (k₀ : Fin n → Fin n) :
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ scaleWeightW μ x k₀) := by
  dsimp only [scaleWeightW]
  exact (((((continuous_sampleAvg.sub continuous_const).norm.pow 2).add
    (((continuous_bootstrapMean k₀).sub continuous_sampleAvg).norm.pow 2)).add
    (((continuous_bootstrapMean k₀).sub continuous_sampleAvg).norm.pow 8)).add
    (continuous_bootstrapSingleExpect fun k₁ ↦
      ((continuous_bootstrapMean k₁).sub continuous_sampleAvg).norm.pow 2)).add
    (continuous_bootstrapSingleExpect fun k₁ ↦
      ((continuous_bootstrapMean k₁).sub continuous_sampleAvg).norm.pow 8)

/-! ### Section 2: Fourth-Moment Bounds for Polynomial and Weight Factors -/

private lemma bootstrapSingleExpect_nonneg {n m : ℕ} {ϕ : (Fin m → Fin n) → ℝ}
    (hϕ : ∀ k : Fin m → Fin n, 0 ≤ ϕ k) : 0 ≤ bootstrapSingleExpect ϕ := by
  rw [bootstrapSingleExpect_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hϕ k)

private lemma bootstrapSingleExpect_scalePolyP_pow4_pt {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ ((scalePolyP μ x k₀) ^ 2) ^ 2) ≤
      27 * (1 + ‖sampleAvg x - xStar μ‖ ^ 64 + bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 64)) := by
  have hpt : ∀ k₀ : Fin n → Fin n, ((scalePolyP μ x k₀) ^ 2) ^ 2 ≤ 27 * (1 +
      ‖sampleAvg x - xStar μ‖ ^ 64 + ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 64) := fun k₀ ↦ by
    dsimp only [scalePolyP]; rw [← pow_mul, show 2 * 2 = 4 by rfl]
    have h := add_three_pow_four_le 1 (‖sampleAvg x - xStar μ‖ ^ 16)
      (‖bootstrapMean x k₀ - sampleAvg x‖ ^ 16)
    rw [one_pow, ← pow_mul, ← pow_mul, show 16 * 4 = 64 by norm_num] at h
    exact h
  have hm := bootstrapSingleExpect_mono hpt
  rwa [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_add,
    bootstrapSingleExpect_const hn] at hm

/-- Uniform $O(1)$ bound on the fourth moment of the polynomial envelope factor `scalePolyP`. -/
lemma scalePolyP_pow4_bound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C_P ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ ((scalePolyP μ x k₀) ^ 2) ^ 2))
        (sampleLaw μ n) ∧
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ ((scalePolyP μ x k₀) ^ 2) ^ 2)
          ∂sampleLaw μ n ≤ C_P := by
  obtain ⟨A₆₄, hA64_0, hA64⟩ := sampleAvg_sub_xStar_pow_two_mul_bound (m := 32) (by omega) μ hμ
  obtain ⟨B₆₄, hB64_0, hB64⟩ := bootstrap_diff_pow_two_mul_bound (m := 32) (by omega) μ hμ
  refine ⟨27 * (1 + A₆₄ + B₆₄), by positivity, fun n hn ↦ ?_⟩
  have hi_avg64 := integrable_norm_sampleAvg_sub_xStar_pow (n := n)
    (hμ.integrable_norm_sub_xStar_pow 64) le_rfl
  have hi_bs64 := integrable_bootstrapSingleExpect_norm_sub_pow (n := n)
    (hμ.integrable_norm_sub_xStar_pow 64) le_rfl
  have hP4_dom : Integrable (fun x ↦ 27 * (1 + ‖sampleAvg x - xStar μ‖ ^ 64 +
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 64)))
      (sampleLaw μ n) :=
    (scaleDelta_integrable_add_fn
      (scaleDelta_integrable_add_fn (integrable_const (1 : ℝ)) hi_avg64) hi_bs64).const_mul 27
  have hP4_int : Integrable (fun x ↦ bootstrapSingleExpect
      (fun k₀ : Fin n → Fin n ↦ ((scalePolyP μ x k₀) ^ 2) ^ 2)) (sampleLaw μ n) := by
    refine hP4_dom.mono' (continuous_bootstrapSingleExpect fun k₀ ↦
      ((continuous_scalePolyP μ k₀).pow 2).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (bootstrapSingleExpect_nonneg fun _ ↦ sq_nonneg _)]
    exact bootstrapSingleExpect_scalePolyP_pow4_pt hn μ x
  refine ⟨hP4_int, ?_⟩
  have hm := integral_mono hP4_int hP4_dom (bootstrapSingleExpect_scalePolyP_pow4_pt hn μ)
  rw [integral_const_mul, integral_add (scaleDelta_integrable_add_fn (integrable_const (1 : ℝ))
      hi_avg64) hi_bs64, integral_add (integrable_const (1 : ℝ)) hi_avg64, integral_const,
    probReal_univ, one_smul] at hm
  linarith [(hA64 n hn).trans (div_le_self hA64_0 (one_le_pow₀ (Nat.one_le_cast.mpr hn))),
    (hB64 n hn).trans (div_le_self hB64_0 (one_le_pow₀ (Nat.one_le_cast.mpr hn)))]

private lemma bootstrapSingleExpect_scaleWeightW_pow4_pt {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ ((scaleWeightW μ x k₀) ^ 2) ^ 2) ≤
      4096 * (‖sampleAvg x - xStar μ‖ ^ 8 +
        2 * bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 8) +
        2 * bootstrapSingleExpect
          (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 32)) := by
  have hV_nn : ∀ r : ℕ, 0 ≤ bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦
      ‖bootstrapMean x k₁ - sampleAvg x‖ ^ r) :=
    fun _ ↦ bootstrapSingleExpect_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
  have hpow4 : ∀ r : ℕ, (bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦
      ‖bootstrapMean x k₁ - sampleAvg x‖ ^ r)) ^ 4 ≤ bootstrapSingleExpect
      (fun k₁ : Fin n → Fin n ↦ ‖bootstrapMean x k₁ - sampleAvg x‖ ^ (r * 4)) := fun r ↦ by
    simpa only [show (2 ^ 2 : ℕ) = 4 by rfl, ← pow_mul] using
      bootstrapSingleExpect_pow_two_pow_le hn 2
        (fun k₁ : Fin n → Fin n ↦ ‖bootstrapMean x k₁ - sampleAvg x‖ ^ r)
  have hpt : ∀ k₀ : Fin n → Fin n, ((scaleWeightW μ x k₀) ^ 2) ^ 2 ≤
      4096 * (‖sampleAvg x - xStar μ‖ ^ 8 + ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 8 +
        ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 32 +
        bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ ‖bootstrapMean x k₁ - sampleAvg x‖ ^ 8) +
        bootstrapSingleExpect
          (fun k₁ : Fin n → Fin n ↦ ‖bootstrapMean x k₁ - sampleAvg x‖ ^ 32)) := fun k₀ ↦ by
    dsimp only [scaleWeightW]; rw [← pow_mul, show 2 * 2 = 4 by rfl]
    have h5 := sum_five_pow_four_le (sq_nonneg ‖sampleAvg x - xStar μ‖)
      (sq_nonneg ‖bootstrapMean x k₀ - sampleAvg x‖)
      (pow_nonneg (norm_nonneg (bootstrapMean x k₀ - sampleAvg x)) 8) (hV_nn 2) (hV_nn 8)
    refine h5.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← pow_mul, ← pow_mul, ← pow_mul, show 2 * 4 = 8 by rfl, show 8 * 4 = 32 by rfl]
    exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl le_rfl) le_rfl) (hpow4 2))
      (hpow4 8)
  have hm := bootstrapSingleExpect_mono hpt
  rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_add, bootstrapSingleExpect_add,
    bootstrapSingleExpect_add, bootstrapSingleExpect_add, bootstrapSingleExpect_const hn,
    bootstrapSingleExpect_const hn, bootstrapSingleExpect_const hn] at hm
  exact hm.trans_eq (by ring)

/-- Fourth-moment $O(n^{-4})$ bound for the remainder weight factor `scaleWeightW`. -/
lemma scaleWeightW_pow4_bound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C_W ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ ((scaleWeightW μ x k₀) ^ 2) ^ 2))
        (sampleLaw μ n) ∧
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ ((scaleWeightW μ x k₀) ^ 2) ^ 2)
          ∂sampleLaw μ n ≤ C_W / (n : ℝ) ^ 4 := by
  obtain ⟨A₈, hA8_0, hA8⟩ := sampleAvg_sub_xStar_pow_two_mul_bound (m := 4) (by omega) μ hμ
  obtain ⟨B₈, hB8_0, hB8⟩ := bootstrap_diff_pow_two_mul_bound (m := 4) (by omega) μ hμ
  obtain ⟨B₃₂, hB32_0, hB32⟩ := bootstrap_diff_pow_two_mul_bound (m := 16) (by omega) μ hμ
  refine ⟨4096 * (A₈ + 2 * B₈ + 2 * B₃₂), by positivity, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hi_avg8 := integrable_norm_sampleAvg_sub_xStar_pow (n := n)
    (hμ.integrable_norm_sub_xStar_pow 8) le_rfl
  have hi_bs8 := integrable_bootstrapSingleExpect_norm_sub_pow (n := n)
    (hμ.integrable_norm_sub_xStar_pow 8) le_rfl
  have hi_bs32 := integrable_bootstrapSingleExpect_norm_sub_pow (n := n)
    (hμ.integrable_norm_sub_xStar_pow 32) le_rfl
  have hW4_dom : Integrable (fun x ↦ 4096 * (‖sampleAvg x - xStar μ‖ ^ 8 +
      2 * bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 8) +
      2 * bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 32))) (sampleLaw μ n) :=
    (scaleDelta_integrable_add_fn (scaleDelta_integrable_add_fn hi_avg8 (hi_bs8.const_mul 2))
      (hi_bs32.const_mul 2)).const_mul 4096
  have hW4_int : Integrable (fun x ↦ bootstrapSingleExpect
      (fun k₀ : Fin n → Fin n ↦ ((scaleWeightW μ x k₀) ^ 2) ^ 2)) (sampleLaw μ n) := by
    refine hW4_dom.mono' (continuous_bootstrapSingleExpect fun k₀ ↦
      ((continuous_scaleWeightW μ k₀).pow 2).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (bootstrapSingleExpect_nonneg fun _ ↦ sq_nonneg _)]
    exact bootstrapSingleExpect_scaleWeightW_pow4_pt hn μ x
  refine ⟨hW4_int, ?_⟩
  have hm := integral_mono hW4_int hW4_dom (bootstrapSingleExpect_scaleWeightW_pow4_pt hn μ)
  rw [integral_const_mul, integral_add (scaleDelta_integrable_add_fn hi_avg8 (hi_bs8.const_mul 2))
      (hi_bs32.const_mul 2), integral_add hi_avg8 (hi_bs8.const_mul 2), integral_const_mul,
    integral_const_mul] at hm
  have hb32_n4 : ∫ x, bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
      ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 32) ∂sampleLaw μ n ≤ B₃₂ / (n : ℝ) ^ 4 :=
    (hB32 n hn).trans (div_le_div_of_nonneg_left hB32_0 (pow_pos hn_pos 4)
      (pow_le_pow_right₀ hn1 (by omega : 4 ≤ 16)))
  have ha8 : ∫ x, ‖sampleAvg x - xStar μ‖ ^ 8 ∂sampleLaw μ n ≤ A₈ / (n : ℝ) ^ 4 := by
    simpa only [show 2 * 4 = 8 by rfl] using hA8 n hn
  have hb8 : ∫ x, bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
      ‖bootstrapMean x k₀ - sampleAvg x‖ ^ 8) ∂sampleLaw μ n ≤ B₈ / (n : ℝ) ^ 4 := by
    simpa only [show 2 * 4 = 8 by rfl] using hB8 n hn
  calc ∫ x, bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
          ((scaleWeightW μ x k₀) ^ 2) ^ 2) ∂sampleLaw μ n
      ≤ 4096 * (A₈ / (n : ℝ) ^ 4 + 2 * (B₈ / (n : ℝ) ^ 4) + 2 * (B₃₂ / (n : ℝ) ^ 4)) :=
        hm.trans (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add ha8 (mul_le_mul_of_nonneg_left hb8 zero_le_two))
            (mul_le_mul_of_nonneg_left hb32_n4 zero_le_two)) (by norm_num))
    _ = 4096 * (A₈ + 2 * B₈ + 2 * B₃₂) / (n : ℝ) ^ 4 := by ring

/-! ### Section 3: Second-Moment Bound for the Remainder -/

private lemma scaleRem_sq_pointwise_bound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ C_R ≥ (0 : ℝ), ∀ {n : ℕ}, 1 ≤ n →
      ∀ (x : Fin n → EuclideanSpace ℝ (Fin d)) (k₀ : Fin n → Fin n),
        (scaleRem μ F x k₀) ^ 2 ≤
          C_R ^ 2 * ((scalePolyP μ x k₀) ^ 2 * (scaleWeightW μ x k₀) ^ 2) := by
  obtain ⟨C_R, hCR_0, hCR⟩ := scale_g_remainder_bound μ hF
  refine ⟨C_R, hCR_0, fun {n} hn x k₀ ↦ ?_⟩
  have heq : scaleRem μ F x k₀ =
      F (bootstrapMean x k₀) *
          bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (F (bootstrapMean x k₁)) ^ 2) -
        (F (bootstrapMean x k₀)) ^ 2 *
          bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ F (bootstrapMean x k₁)) +
        (F (xStar μ)) ^ 2 * ⟪gradVec F (xStar μ), bootstrapMean x k₀ - sampleAvg x⟫_ℝ := by
    dsimp only [scaleRem, scaleG, scaleLin]; ring
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (hCR hn x k₀) 2
  rw [sq_abs, ← heq] at hsq
  refine hsq.trans_eq ?_; dsimp only [scalePolyP, scaleWeightW]; ring

/-- Second-moment $O(n^{-2})$ bound for the Taylor linearization remainder `scaleRem`. -/
lemma scaleRem_sq_bound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C_R2 ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleRem μ F x k₀) ^ 2))
        (sampleLaw μ n) ∧
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleRem μ F x k₀) ^ 2)
          ∂sampleLaw μ n ≤ C_R2 / (n : ℝ) ^ 2 := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  obtain ⟨C_R, _, hCR⟩ := scaleRem_sq_pointwise_bound μ hF
  obtain ⟨C_P, _, hP4⟩ := scalePolyP_pow4_bound μ hμ
  obtain ⟨C_W, hCW_0, hW4⟩ := scaleWeightW_pow4_bound μ hμ
  let C_R2 : ℝ := C_R ^ 2 * (Real.sqrt C_P * Real.sqrt C_W)
  refine ⟨C_R2, by dsimp only [C_R2]; positivity, fun n hn ↦ ?_⟩
  rcases hP4 n hn with ⟨hP4_int, hP4_le⟩
  rcases hW4 n hn with ⟨hW4_int, hW4_le⟩
  have hP2_c : ∀ k₀ : Fin n → Fin n,
      Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (scalePolyP μ x k₀) ^ 2) :=
    fun k₀ ↦ (continuous_scalePolyP μ k₀).pow 2
  have hW2_c : ∀ k₀ : Fin n → Fin n,
      Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (scaleWeightW μ x k₀) ^ 2) :=
    fun k₀ ↦ (continuous_scaleWeightW μ k₀).pow 2
  have hPW_int := integrable_bootstrapSingleExpect_mul_of_sq hP2_c hW2_c hP4_int hW4_int
  have hR2_int : Integrable (fun x ↦ bootstrapSingleExpect
      (fun k₀ : Fin n → Fin n ↦ (scaleRem μ F x k₀) ^ 2)) (sampleLaw μ n) := by
    refine (hPW_int.const_mul (C_R ^ 2)).mono' (continuous_bootstrapSingleExpect fun k₀ ↦
      (continuous_scaleRem μ hF_cont k₀).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (bootstrapSingleExpect_nonneg fun _ ↦ sq_nonneg _),
      ← bootstrapSingleExpect_const_mul]
    exact bootstrapSingleExpect_mono fun k₀ ↦ hCR hn x k₀
  refine ⟨hR2_int, ?_⟩
  have hmono := integral_mono hR2_int (hPW_int.const_mul (C_R ^ 2)) fun x ↦ by
    rw [← bootstrapSingleExpect_const_mul]
    exact bootstrapSingleExpect_mono fun k₀ ↦ hCR hn x k₀
  rw [integral_const_mul] at hmono
  have hcs := jointSingleExpect_abs_mul_le_sqrt μ hP2_c hW2_c hP4_int hW4_int
  have heq : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ bootstrapSingleExpect
      (fun k₀ : Fin n → Fin n ↦ |(scalePolyP μ x k₀) ^ 2 * (scaleWeightW μ x k₀) ^ 2|)) =
      fun x ↦ bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ (scalePolyP μ x k₀) ^ 2 * (scaleWeightW μ x k₀) ^ 2) := by
    funext x; congr 1; funext k₀; rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  rw [heq] at hcs
  have hsW : Real.sqrt (∫ x, bootstrapSingleExpect
      (fun k₀ : Fin n → Fin n ↦ ((scaleWeightW μ x k₀) ^ 2) ^ 2) ∂sampleLaw μ n) ≤
      Real.sqrt C_W / (n : ℝ) ^ 2 := by
    have h := Real.sqrt_le_sqrt hW4_le
    rwa [Real.sqrt_div hCW_0, show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)] at h
  calc ∫ x, bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (scaleRem μ F x k₀) ^ 2)
          ∂sampleLaw μ n
      ≤ C_R ^ 2 * (Real.sqrt C_P * (Real.sqrt C_W / (n : ℝ) ^ 2)) :=
        hmono.trans (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hP4_le)
          hsW (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (sq_nonneg _))
    _ = C_R2 / (n : ℝ) ^ 2 := by dsimp only [C_R2]; ring

end Papers.arxiv_2208_07996
