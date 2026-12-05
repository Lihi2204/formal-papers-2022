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

public import Papers.arxiv_2208_07996.ScalingMoments
public import Papers.arxiv_2208_07996.ResamplingMoments
public import Papers.arxiv_2208_07996.TaylorBounds
public import Papers.arxiv_2208_07996.AsymptoticIdentities

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scaling Fluctuation Base Definitions and Pointwise Identities

This module formalizes the bootstrap scaling debiasing decomposition definitions $\bar{s}$,
$\bar{c}$, $\delta_1$, and $\delta_2$, the pointwise decomposition $\hat{s} F(\bar{\mathbf{x}}) -
y_0 = (F(\bar{\mathbf{x}}) - y_0) + (\bar{c} + \delta_1 + \delta_2)$, and conditional unbiasedness
$\mathbb{E}_{\tilde{\mathbf{x}}}[\delta_1] = 0$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.expectedScaleS`, `Papers.arxiv_2208_07996.expectedScaleC`,
  `Papers.arxiv_2208_07996.scaleDelta1`, `Papers.arxiv_2208_07996.scaleDelta2`:
  conditional expected bootstrap scaling ratio $\bar{s}$, expected scaling shift $\bar{c}$, and
  first- and second-order bootstrap scaling fluctuations $\delta_1, \delta_2$.
- `Papers.arxiv_2208_07996.scaleDebiasedEstimate_sub_eq`,
  `Papers.arxiv_2208_07996.bootstrapMultiExpect_scaleDelta1_eq_zero`:
  exact pointwise decomposition and conditional unbiasedness
  $\mathbb{E}_{\tilde{\mathbf{x}}}[\delta_1] = 0$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:scaling_to_est}` (§7.2): `expectedScaleS`, `expectedScaleC`, `scaleDelta1`,
  `scaleDelta2`, `bootstrapSingleExpect_F_sq_ge`, `bootstrapSingleExpect_F_sq_add_scalingS2_eq`,
  `bootstrapSingleExpect_F_sq_add_scalingS2_ge`, `scaleDebiasedEstimate_sub_eq`,
  `bootstrapMultiExpect_scaleDelta1_eq_zero`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Scaling Decomposition Definitions and Pointwise Identities -/

/-- Conditional expected bootstrap scaling factor
$\bar{s} = \frac{F(\bar{\mathbf{x}})\,\mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})]}
{\mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})^2]}$. -/
noncomputable def expectedScaleS {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (F (sampleAvg x) * bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) /
    bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)

/-- Defining formula for `expectedScaleS`. -/
lemma expectedScaleS_def {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    expectedScaleS F x =
      (F (sampleAvg x) *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) /
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) := by rfl

/-- Conditional expected scaling shift $\bar{c} = (\bar{s} - 1) F(\bar{\mathbf{x}})$. -/
noncomputable def expectedScaleC {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (expectedScaleS F x - 1) * F (sampleAvg x)

/-- Defining formula for `expectedScaleC`. -/
lemma expectedScaleC_def {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    expectedScaleC F x = (expectedScaleS F x - 1) * F (sampleAvg x) := by rfl

/-- First-order bootstrap scaling fluctuation
$\delta_1 = \frac{F(\bar{\mathbf{x}})^2
(s_1 \mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})^2] -
s_2 \mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})])}
{(\mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})^2])^2}$. -/
noncomputable def scaleDelta1 {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) : ℝ :=
  (F (sampleAvg x)) ^ 2 *
      (scalingS1 F x k *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) -
        scalingS2 F x k *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) /
    (bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 2

/-- Defining formula for `scaleDelta1`. -/
lemma scaleDelta1_def {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) :
    scaleDelta1 F x k =
      (F (sampleAvg x)) ^ 2 *
          (scalingS1 F x k *
              bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) -
            scalingS2 F x k *
              bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) /
        (bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 2 := by
  rfl

/-- Higher-order bootstrap scaling fluctuation
$\delta_2 = -\frac{F(\bar{\mathbf{x}})^2
(s_1 \mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})^2] -
s_2 \mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})]) s_2}
{(\mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})^2] + s_2)
(\mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})^2])^2}$. -/
noncomputable def scaleDelta2 {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) : ℝ :=
  -((F (sampleAvg x)) ^ 2 *
      (scalingS1 F x k *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) -
        scalingS2 F x k *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) *
      scalingS2 F x k) /
    ((bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) +
        scalingS2 F x k) *
      (bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 2)

/-- Defining formula for `scaleDelta2`. -/
lemma scaleDelta2_def {d n K : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) :
    scaleDelta2 F x k =
      -((F (sampleAvg x)) ^ 2 *
          (scalingS1 F x k *
              bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) -
            scalingS2 F x k *
              bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) *
          scalingS2 F x k) /
        ((bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) +
            scalingS2 F x k) *
          (bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 2) := by
  rfl

/-- When $F \ge B > 0$ everywhere and $n \ge 1$, the conditional second bootstrap moment of $F$
satisfies $\mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})^2] \ge B^2$. -/
theorem bootstrapSingleExpect_F_sq_ge {d n : ℕ} (hn : 1 ≤ n)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hB : 0 < B)
    (hFB : ∀ z : EuclideanSpace ℝ (Fin d), B ≤ F z)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    B ^ 2 ≤ bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) := by
  have hmono := bootstrapSingleExpect_mono fun k₀ : Fin n → Fin n ↦
    pow_le_pow_left₀ hB.le (hFB (bootstrapMean x k₀)) 2
  rwa [bootstrapSingleExpect_const hn] at hmono

/-- Algebraic identity expressing $\mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})^2] + s_2$
as the empirical $K$-resample average $\frac{1}{K} \sum_{r=1}^K F(\tilde{\mathbf{x}}_r)^2$. -/
theorem bootstrapSingleExpect_F_sq_add_scalingS2_eq {d n K : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (k : Fin K → Fin n → Fin n) :
    bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) +
        scalingS2 F x k =
      (K : ℝ)⁻¹ * ∑ r : Fin K, (F (bootstrapMean x (k r))) ^ 2 := by
  rw [scalingS2_def]; ring

/-- When $F \ge B > 0$ everywhere and $K \ge 1$, the empirical $K$-resample second moment
$\mathbb{E}_{\tilde{\mathbf{x}}}[F(\tilde{\mathbf{x}})^2] + s_2$ is bounded below by $B^2$. -/
theorem bootstrapSingleExpect_F_sq_add_scalingS2_ge {d n K : ℕ} (hK : 1 ≤ K)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hB : 0 < B)
    (hFB : ∀ z : EuclideanSpace ℝ (Fin d), B ≤ F z)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) :
    B ^ 2 ≤
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) +
        scalingS2 F x k := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [bootstrapSingleExpect_F_sq_add_scalingS2_eq]
  have hsum : (K : ℝ) * B ^ 2 ≤ ∑ r : Fin K, (F (bootstrapMean x (k r))) ^ 2 := by
    calc (K : ℝ) * B ^ 2 = ∑ _r : Fin K, B ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ r : Fin K, (F (bootstrapMean x (k r))) ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ pow_le_pow_left₀ hB.le (hFB (bootstrapMean x (k r))) 2
  calc B ^ 2 = (K : ℝ)⁻¹ * ((K : ℝ) * B ^ 2) := by rw [inv_mul_cancel_left₀ hK0]
    _ ≤ (K : ℝ)⁻¹ * ∑ r : Fin K, (F (bootstrapMean x (k r))) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Pointwise decomposition of the scaling-debiased estimator error around any scalar $y_0$:
$\hat{s} F(\bar{\mathbf{x}}) - y_0 = (F(\bar{\mathbf{x}}) - y_0) + (\bar{c} + \delta_1 +
\delta_2)$ for $n \ge 1$, $K \ge 1$, and $F$ satisfying `HasPositiveLowerBound`. -/
theorem scaleDebiasedEstimate_sub_eq {d n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hpos : HasPositiveLowerBound F)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) (y₀ : ℝ) :
    scaleDebiasedEstimate F x k - y₀ =
      (F (sampleAvg x) - y₀) + (expectedScaleC F x + scaleDelta1 F x k + scaleDelta2 F x k) := by
  rcases (hasPositiveLowerBound_iff F).mp hpos with ⟨B, hB, hFB⟩
  have hE2_ne := ((sq_pos_of_pos hB).trans_le (bootstrapSingleExpect_F_sq_ge hn hB hFB x)).ne'
  have hE2s2_ne :=
    ((sq_pos_of_pos hB).trans_le (bootstrapSingleExpect_F_sq_add_scalingS2_ge hK hB hFB x k)).ne'
  have hmean1 : (K : ℝ)⁻¹ * ∑ r : Fin K, F (bootstrapMean x (k r)) =
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀)) +
        scalingS1 F x k := by rw [scalingS1_def]; ring
  rw [scaleDebiasedEstimate_def, ← empiricalScaleS_eq_div_mean hK F x k,
    ← bootstrapSingleExpect_F_sq_add_scalingS2_eq F x k, hmean1,
    expectedScaleC_def, expectedScaleS_def, scaleDelta1_def, scaleDelta2_def]
  field_simp [hE2_ne, hE2s2_ne]; ring

/-- Conditional bootstrap unbiasedness of the first-order scaling fluctuation:
$\mathbb{E}_{\tilde{\mathbf{x}}}[\delta_1] = 0$ for $K \ge 1$. -/
theorem bootstrapMultiExpect_scaleDelta1_eq_zero {d n K : ℕ} (hK : 1 ≤ K)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bootstrapMultiExpect (scaleDelta1 (K := K) F x) = 0 := by
  let E₁ : ℝ := bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))
  let E₂ : ℝ := bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)
  let c : ℝ := (F (sampleAvg x)) ^ 2 / E₂ ^ 2
  have hlin : scaleDelta1 (K := K) F x =
      fun k ↦ (c * E₂) * scalingS1 F x k - (c * E₁) * scalingS2 F x k := by
    funext k; rw [scaleDelta1_def]; dsimp [E₁, E₂, c]; ring
  rw [hlin, bootstrapMultiExpect_sub, bootstrapMultiExpect_const_mul,
    bootstrapMultiExpect_const_mul, bootstrapMultiExpect_scalingS1_eq_zero hK F x,
    bootstrapMultiExpect_scalingS2_eq_zero hK F x, mul_zero, mul_zero, sub_self]

end Papers.arxiv_2208_07996
