module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudarshan Adiga, Ravi Tandon, "Unsupervised
   Change Detection using DRE-CUSUM", arXiv:2201.11678 (v1), https://arxiv.org/abs/2201.11678.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity

/-!
# Parametric Mixture Distributions and Weighted Kullback-Leibler Divergences

This module defines the parametric convex mixture measure $P(\lambda) = \lambda P_1 +
(1 - \lambda) P_2$, the weighted Kullback-Leibler divergence combinations $f_1(\gamma, \lambda)$
and $f_2(\gamma, \lambda)$, the time-series split ratios $\alpha_1, \alpha_2$, the left and right
split distributions $P_{\mathrm{left}}, P_{\mathrm{right}}$, the minimum expected drift $C$, and
the accuracy radius $\alpha(A, C, \beta)$ for unsupervised DR-CUSUM change-point detection.

## Main declarations

* `Papers.arxiv_2201_11678.parametricMixture`: convex mixture measure
  $P(\lambda) = \lambda P_1 + (1 - \lambda) P_2$.
* `Papers.arxiv_2201_11678.weightedKLDiv₁`, `Papers.arxiv_2201_11678.weightedKLDiv₂`,
  `Papers.arxiv_2201_11678.weightedKLDiv`: weighted Kullback-Leibler divergence combinations
  $f_i(\gamma, \lambda) = \gamma^{-1} D_{\mathrm{KL}}(P(\lambda) \Vert P_i) +
  (1 - \gamma)\gamma^{-1} D_{\mathrm{KL}}(P_i \Vert P(\lambda))$.
* `Papers.arxiv_2201_11678.splitAlpha₁` (`splitAlpha₁_def`),
  `Papers.arxiv_2201_11678.splitAlpha₂` (`splitAlpha₂_def`): split mixing ratios
  $\alpha_1 = (n - T^*) / (n - T_{\mathrm{split}})$ and
  $\alpha_2 = T^* / T_{\mathrm{split}}$.
* `Papers.arxiv_2201_11678.leftSplitMeasure`, `Papers.arxiv_2201_11678.rightSplitMeasure`:
  marginal mixture distributions $P_{\mathrm{left}}$ and $P_{\mathrm{right}}$ induced by splitting
  at $T_{\mathrm{split}}$.
* `Papers.arxiv_2201_11678.minExpectedDrift`, `Papers.arxiv_2201_11678.accuracyRadius`:
  minimum expected log-ratio drift $C$ and accuracy radius
  $\alpha = (2 A^2 / C^2) \log(32 / (3 \beta))$.

## Source correspondence

* Source: `arXiv:2201.11678v1` (`main.tex`).
* Definition 1 (`parametricMixture`, `weightedKLDiv₁`, `weightedKLDiv₂`, `weightedKLDiv`):
  `main.tex:187-196`.
* Split distributions & mixing ratios: `main.tex:154-166`, `main.tex:200-220`,
  `main.tex:633-635`, `main.tex:673-675`.
* Minimum drift $C$ and accuracy radius $\alpha$: `thm: Theorem-2` (`main.tex:266-281`).
-/

public section

namespace Papers.arxiv_2201_11678

open MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal

section ParametricMixture

variable {α : Type*} [MeasurableSpace α]

/-- Parametric convex mixture $P(\lambda) = \lambda P_1 + (1 - \lambda) P_2$ of two measures $P_1$
and $P_2$ on a measurable space, using `ENNReal.ofReal` weights. -/
noncomputable def parametricMixture (P₁ P₂ : Measure α) (lam : ℝ) : Measure α :=
  ENNReal.ofReal lam • P₁ + ENNReal.ofReal (1 - lam) • P₂

lemma parametricMixture_def (P₁ P₂ : Measure α) (lam : ℝ) :
    parametricMixture P₁ P₂ lam = ENNReal.ofReal lam • P₁ + ENNReal.ofReal (1 - lam) • P₂ := by
  rfl

lemma parametricMixture_eq_nnreal_smul (P₁ P₂ : Measure α) (lam : ℝ) :
    parametricMixture P₁ P₂ lam = Real.toNNReal lam • P₁ + Real.toNNReal (1 - lam) • P₂ := by
  rw [parametricMixture_def, ← Measure.coe_nnreal_smul, ← Measure.coe_nnreal_smul]
  rfl

@[simp]
lemma parametricMixture_zero (P₁ P₂ : Measure α) :
    parametricMixture P₁ P₂ 0 = P₂ := by
  simp [parametricMixture_def]

@[simp]
lemma parametricMixture_one (P₁ P₂ : Measure α) :
    parametricMixture P₁ P₂ 1 = P₁ := by
  simp [parametricMixture_def]

lemma parametricMixture_self (P : Measure α) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    parametricMixture P P lam = P := by
  rw [parametricMixture_def, ← add_smul, ← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1),
    add_sub_cancel, ENNReal.ofReal_one, one_smul]

/-- For $\lambda \in [0, 1]$ and probability measures $P_1, P_2$, the mixture $P(\lambda)$ is a
probability measure. -/
theorem isProbabilityMeasure_parametricMixture (P₁ P₂ : Measure α)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsProbabilityMeasure (parametricMixture P₁ P₂ lam) where
  measure_univ := by
    simp only [parametricMixture_def, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1), add_sub_cancel, ENNReal.ofReal_one]

/-- Any component with positive mixture weight is absolutely continuous with respect to
$P(\lambda)$. -/
theorem absolutelyContinuous_parametricMixture_left {P₁ P₂ : Measure α} {lam : ℝ}
    (hpos : 0 < lam) :
    P₁ ≪ parametricMixture P₁ P₂ lam := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  simp only [parametricMixture_def, add_apply, smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero,
    ENNReal.ofReal_eq_zero] at hs
  exact hs.1.resolve_left (not_le_of_gt hpos)

/-- Any second component with weight $1 - \lambda > 0$ is absolutely continuous with respect to
$P(\lambda)$. -/
theorem absolutelyContinuous_parametricMixture_right {P₁ P₂ : Measure α} {lam : ℝ}
    (hlt : lam < 1) :
    P₂ ≪ parametricMixture P₁ P₂ lam := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  simp only [parametricMixture_def, add_apply, smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero,
    ENNReal.ofReal_eq_zero] at hs
  exact hs.2.resolve_left (not_le_of_gt (sub_pos.mpr hlt))

/-- Under mutual absolute continuity $P_1 \ll P_2$ and $P_2 \ll P_1$, $P(\lambda)$ is mutually
absolutely continuous with both $P_1$ and $P_2$ for every $\lambda \in [0, 1]$. -/
theorem absolutelyContinuous_parametricMixture_iff {P₁ P₂ : Measure α}
    (h₁₂ : P₁ ≪ P₂) (h₂₁ : P₂ ≪ P₁) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (parametricMixture P₁ P₂ lam ≪ P₁ ∧ P₁ ≪ parametricMixture P₁ P₂ lam) ∧
      (parametricMixture P₁ P₂ lam ≪ P₂ ∧ P₂ ≪ parametricMixture P₁ P₂ lam) := by
  have hmix_le₁ : parametricMixture P₁ P₂ lam ≪ P₁ := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    simp [parametricMixture_def, hs, h₂₁ hs]
  have hmix_le₂ : parametricMixture P₁ P₂ lam ≪ P₂ := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    simp [parametricMixture_def, hs, h₁₂ hs]
  have h₁_le : P₁ ≪ parametricMixture P₁ P₂ lam := by
    rcases eq_or_lt_of_le h0 with rfl | hpos
    · simpa using h₁₂
    · exact absolutelyContinuous_parametricMixture_left hpos
  have h₂_le : P₂ ≪ parametricMixture P₁ P₂ lam := by
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · simpa using h₂₁
    · exact absolutelyContinuous_parametricMixture_right hlt
  exact ⟨⟨hmix_le₁, h₁_le⟩, ⟨hmix_le₂, h₂_le⟩⟩

/-- If $D_{\mathrm{KL}}(P_2 \Vert P_1) < \infty$, then $D_{\mathrm{KL}}(P(\lambda) \Vert P_1) <
\infty$ for all $\lambda \in [0, 1]$ by joint convexity of Kullback-Leibler divergence. -/
theorem klDiv_parametricMixture_left_first_ne_top {P₁ P₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₂₁ : klDiv P₂ P₁ ≠ ∞) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    klDiv (parametricMixture P₁ P₂ lam) P₁ ≠ ∞ := by
  have hab : Real.toNNReal lam + Real.toNNReal (1 - lam) = 1 := by
    ext; simp [Real.coe_toNNReal lam h0, Real.coe_toNNReal (1 - lam) (sub_nonneg.mpr h1)]
  have hsame : Real.toNNReal lam • P₁ + Real.toNNReal (1 - lam) • P₁ = P₁ := by
    rw [← add_smul, hab, one_smul]
  have hle : klDiv (parametricMixture P₁ P₂ lam) P₁ ≤
      Real.toNNReal lam * klDiv P₁ P₁ + Real.toNNReal (1 - lam) * klDiv P₂ P₁ := by
    calc klDiv (parametricMixture P₁ P₂ lam) P₁
        = klDiv (Real.toNNReal lam • P₁ + Real.toNNReal (1 - lam) • P₂)
            (Real.toNNReal lam • P₁ + Real.toNNReal (1 - lam) • P₁) := by
          rw [parametricMixture_eq_nnreal_smul P₁ P₂ lam, hsame]
      _ ≤ Real.toNNReal lam * klDiv P₁ P₁ + Real.toNNReal (1 - lam) * klDiv P₂ P₁ :=
          klDiv_smul_add_smul_le_add hab
  refine ne_top_of_le_ne_top ?_ hle
  simp [ENNReal.mul_eq_top, h₂₁]

/-- If $D_{\mathrm{KL}}(P_1 \Vert P_2) < \infty$, then $D_{\mathrm{KL}}(P(\lambda) \Vert P_2) <
\infty$ for all $\lambda \in [0, 1]$ by joint convexity of Kullback-Leibler divergence. -/
theorem klDiv_parametricMixture_left_second_ne_top {P₁ P₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁₂ : klDiv P₁ P₂ ≠ ∞) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    klDiv (parametricMixture P₁ P₂ lam) P₂ ≠ ∞ := by
  have hab : Real.toNNReal lam + Real.toNNReal (1 - lam) = 1 := by
    ext; simp [Real.coe_toNNReal lam h0, Real.coe_toNNReal (1 - lam) (sub_nonneg.mpr h1)]
  have hsame : Real.toNNReal lam • P₂ + Real.toNNReal (1 - lam) • P₂ = P₂ := by
    rw [← add_smul, hab, one_smul]
  have hle : klDiv (parametricMixture P₁ P₂ lam) P₂ ≤
      Real.toNNReal lam * klDiv P₁ P₂ + Real.toNNReal (1 - lam) * klDiv P₂ P₂ := by
    calc klDiv (parametricMixture P₁ P₂ lam) P₂
        = klDiv (Real.toNNReal lam • P₁ + Real.toNNReal (1 - lam) • P₂)
            (Real.toNNReal lam • P₂ + Real.toNNReal (1 - lam) • P₂) := by
          rw [parametricMixture_eq_nnreal_smul P₁ P₂ lam, hsame]
      _ ≤ Real.toNNReal lam * klDiv P₁ P₂ + Real.toNNReal (1 - lam) * klDiv P₂ P₂ :=
          klDiv_smul_add_smul_le_add hab
  refine ne_top_of_le_ne_top ?_ hle
  simp [ENNReal.mul_eq_top, h₁₂]

/-- If $D_{\mathrm{KL}}(P_1 \Vert P_2) < \infty$, then $D_{\mathrm{KL}}(P_1 \Vert P(\lambda)) <
\infty$ for all $\lambda \in [0, 1]$ by convexity of Kullback-Leibler divergence in its second
argument. -/
theorem klDiv_parametricMixture_right_first_ne_top {P₁ P₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁₂ : klDiv P₁ P₂ ≠ ∞) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    klDiv P₁ (parametricMixture P₁ P₂ lam) ≠ ∞ := by
  have hab : Real.toNNReal lam + Real.toNNReal (1 - lam) = 1 := by
    ext; simp [Real.coe_toNNReal lam h0, Real.coe_toNNReal (1 - lam) (sub_nonneg.mpr h1)]
  have hle : klDiv P₁ (parametricMixture P₁ P₂ lam) ≤
      Real.toNNReal lam * klDiv P₁ P₁ + Real.toNNReal (1 - lam) * klDiv P₁ P₂ := by
    rw [parametricMixture_eq_nnreal_smul P₁ P₂ lam]
    exact klDiv_smul_add_smul_right_le hab
  refine ne_top_of_le_ne_top ?_ hle
  simp [ENNReal.mul_eq_top, h₁₂]

/-- If $D_{\mathrm{KL}}(P_2 \Vert P_1) < \infty$, then $D_{\mathrm{KL}}(P_2 \Vert P(\lambda)) <
\infty$ for all $\lambda \in [0, 1]$ by convexity of Kullback-Leibler divergence in its second
argument. -/
theorem klDiv_parametricMixture_right_second_ne_top {P₁ P₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₂₁ : klDiv P₂ P₁ ≠ ∞) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    klDiv P₂ (parametricMixture P₁ P₂ lam) ≠ ∞ := by
  have hab : Real.toNNReal lam + Real.toNNReal (1 - lam) = 1 := by
    ext; simp [Real.coe_toNNReal lam h0, Real.coe_toNNReal (1 - lam) (sub_nonneg.mpr h1)]
  have hle : klDiv P₂ (parametricMixture P₁ P₂ lam) ≤
      Real.toNNReal lam * klDiv P₂ P₁ + Real.toNNReal (1 - lam) * klDiv P₂ P₂ := by
    rw [parametricMixture_eq_nnreal_smul P₁ P₂ lam]
    exact klDiv_smul_add_smul_right_le hab
  refine ne_top_of_le_ne_top ?_ hle
  simp [ENNReal.mul_eq_top, h₂₁]

/-- Distinctness $P(\lambda) \ne P_1$ whenever $P_1 \ne P_2$ and $\lambda \in [0, 1)$. -/
theorem parametricMixture_ne_left {P₁ P₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hne : P₁ ≠ P₂) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    parametricMixture P₁ P₂ lam ≠ P₁ := by
  intro heq
  apply hne
  ext s _
  have h_eval := congrArg (fun μ : Measure α ↦ μ.real s) heq
  simp only [measureReal_def, parametricMixture_def, add_apply, smul_apply, smul_eq_mul] at h_eval
  have h_fin₁ : ENNReal.ofReal lam * P₁ s ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₁ s)
  have h_fin₂ : ENNReal.ofReal (1 - lam) * P₂ s ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₂ s)
  rw [ENNReal.toReal_add h_fin₁ h_fin₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (sub_nonneg.mpr h1.le)] at h_eval
  have h_sub : (1 - lam) * ((P₂ s).toReal - (P₁ s).toReal) = 0 := by linarith
  have h_eq_real : (P₁ s).toReal = (P₂ s).toReal := by
    rcases mul_eq_zero.mp h_sub with hlam | hdiff
    · linarith
    · linarith
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P₁ s) (measure_ne_top P₂ s)).mp h_eq_real

/-- Distinctness $P(\lambda) \ne P_2$ whenever $P_1 \ne P_2$ and $\lambda \in (0, 1]$. -/
theorem parametricMixture_ne_right {P₁ P₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hne : P₁ ≠ P₂) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    parametricMixture P₁ P₂ lam ≠ P₂ := by
  intro heq
  apply hne
  ext s _
  have h_eval := congrArg (fun μ : Measure α ↦ μ.real s) heq
  simp only [measureReal_def, parametricMixture_def, add_apply, smul_apply, smul_eq_mul] at h_eval
  have h_fin₁ : ENNReal.ofReal lam * P₁ s ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₁ s)
  have h_fin₂ : ENNReal.ofReal (1 - lam) * P₂ s ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₂ s)
  rw [ENNReal.toReal_add h_fin₁ h_fin₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h0.le, ENNReal.toReal_ofReal (sub_nonneg.mpr h1)] at h_eval
  have h_sub : lam * ((P₁ s).toReal - (P₂ s).toReal) = 0 := by linarith
  have h_eq_real : (P₁ s).toReal = (P₂ s).toReal := by
    rcases mul_eq_zero.mp h_sub with hlam | hdiff
    · linarith
    · linarith
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P₁ s) (measure_ne_top P₂ s)).mp h_eq_real

/-- First weighted Kullback-Leibler divergence combination
$f_1(\gamma, \lambda) = \frac{1}{\gamma} D_{\mathrm{KL}}(P(\lambda) \Vert P_1) +
\frac{1 - \gamma}{\gamma} D_{\mathrm{KL}}(P_1 \Vert P(\lambda))$. -/
noncomputable def weightedKLDiv₁ (P₁ P₂ : Measure α) (γ lam : ℝ) : ℝ :=
  (1 / γ) * (klDiv (parametricMixture P₁ P₂ lam) P₁).toReal +
    ((1 - γ) / γ) * (klDiv P₁ (parametricMixture P₁ P₂ lam)).toReal

lemma weightedKLDiv₁_def (P₁ P₂ : Measure α) (γ lam : ℝ) :
    weightedKLDiv₁ P₁ P₂ γ lam =
      (1 / γ) * (klDiv (parametricMixture P₁ P₂ lam) P₁).toReal +
        ((1 - γ) / γ) * (klDiv P₁ (parametricMixture P₁ P₂ lam)).toReal := by
  rfl

/-- Second weighted Kullback-Leibler divergence combination
$f_2(\gamma, \lambda) = \frac{1}{\gamma} D_{\mathrm{KL}}(P(\lambda) \Vert P_2) +
\frac{1 - \gamma}{\gamma} D_{\mathrm{KL}}(P_2 \Vert P(\lambda))$. -/
noncomputable def weightedKLDiv₂ (P₁ P₂ : Measure α) (γ lam : ℝ) : ℝ :=
  (1 / γ) * (klDiv (parametricMixture P₁ P₂ lam) P₂).toReal +
    ((1 - γ) / γ) * (klDiv P₂ (parametricMixture P₁ P₂ lam)).toReal

lemma weightedKLDiv₂_def (P₁ P₂ : Measure α) (γ lam : ℝ) :
    weightedKLDiv₂ P₁ P₂ γ lam =
      (1 / γ) * (klDiv (parametricMixture P₁ P₂ lam) P₂).toReal +
        ((1 - γ) / γ) * (klDiv P₂ (parametricMixture P₁ P₂ lam)).toReal := by
  rfl

/-- Indexed family $f_i(\gamma, \lambda)$ ($i \in \{0, 1\}$ corresponding to $i \in \{1, 2\}$)
unifying `weightedKLDiv₁` and `weightedKLDiv₂`. -/
noncomputable def weightedKLDiv (P₁ P₂ : Measure α) (i : Fin 2) (γ lam : ℝ) : ℝ :=
  Fin.cases (weightedKLDiv₁ P₁ P₂ γ lam) (fun _ ↦ weightedKLDiv₂ P₁ P₂ γ lam) i

lemma weightedKLDiv_def (P₁ P₂ : Measure α) (i : Fin 2) (γ lam : ℝ) :
    weightedKLDiv P₁ P₂ i γ lam =
      Fin.cases (weightedKLDiv₁ P₁ P₂ γ lam) (fun _ ↦ weightedKLDiv₂ P₁ P₂ γ lam) i := by
  rfl

@[simp]
lemma weightedKLDiv_zero (P₁ P₂ : Measure α) (γ lam : ℝ) :
    weightedKLDiv P₁ P₂ 0 γ lam = weightedKLDiv₁ P₁ P₂ γ lam := by
  rfl

@[simp]
lemma weightedKLDiv_one (P₁ P₂ : Measure α) (γ lam : ℝ) :
    weightedKLDiv P₁ P₂ 1 γ lam = weightedKLDiv₂ P₁ P₂ γ lam := by
  rfl

/-- Nonnegativity of $f_1(\gamma, \lambda)$ for $\gamma \in (0, 1]$. -/
theorem weightedKLDiv₁_nonneg (P₁ P₂ : Measure α) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (lam : ℝ) :
    0 ≤ weightedKLDiv₁ P₁ P₂ γ lam := by
  rw [weightedKLDiv₁_def]
  exact add_nonneg (mul_nonneg (div_nonneg zero_le_one hγ0.le) ENNReal.toReal_nonneg)
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hγ1) hγ0.le) ENNReal.toReal_nonneg)

/-- Nonnegativity of $f_2(\gamma, \lambda)$ for $\gamma \in (0, 1]$. -/
theorem weightedKLDiv₂_nonneg (P₁ P₂ : Measure α) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (lam : ℝ) :
    0 ≤ weightedKLDiv₂ P₁ P₂ γ lam := by
  rw [weightedKLDiv₂_def]
  exact add_nonneg (mul_nonneg (div_nonneg zero_le_one hγ0.le) ENNReal.toReal_nonneg)
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hγ1) hγ0.le) ENNReal.toReal_nonneg)

@[simp]
lemma weightedKLDiv₁_one_zero (P₁ P₂ : Measure α) :
    weightedKLDiv₁ P₁ P₂ 1 0 = (klDiv P₂ P₁).toReal := by
  simp [weightedKLDiv₁_def]

@[simp]
lemma weightedKLDiv₂_one_one (P₁ P₂ : Measure α) :
    weightedKLDiv₂ P₁ P₂ 1 1 = (klDiv P₁ P₂).toReal := by
  simp [weightedKLDiv₂_def]

/-- Strict positivity of $f_1(\gamma, \lambda)$ when $\gamma \in (0, 1]$, $\lambda \in [0, 1)$,
$P_1 \ne P_2$, and $D_{\mathrm{KL}}(P_2 \Vert P_1) < \infty$. -/
theorem weightedKLDiv₁_pos {P₁ P₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hne : P₁ ≠ P₂) (h₂₁ : klDiv P₂ P₁ ≠ ∞)
    {γ lam : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    0 < weightedKLDiv₁ P₁ P₂ γ lam := by
  have := isProbabilityMeasure_parametricMixture P₁ P₂ hlam0 hlam1.le
  have hmix_ne : parametricMixture P₁ P₂ lam ≠ P₁ :=
    parametricMixture_ne_left hne hlam0 hlam1
  have hkl_ne_zero : klDiv (parametricMixture P₁ P₂ lam) P₁ ≠ 0 :=
    (klDiv_eq_zero_iff (μ := parametricMixture P₁ P₂ lam) (ν := P₁)).not.mpr hmix_ne
  have hkl_ne_top : klDiv (parametricMixture P₁ P₂ lam) P₁ ≠ ∞ :=
    klDiv_parametricMixture_left_first_ne_top h₂₁ hlam0 hlam1.le
  have hpos_first : 0 < (1 / γ) * (klDiv (parametricMixture P₁ P₂ lam) P₁).toReal :=
    mul_pos (one_div_pos.mpr hγ0) (ENNReal.toReal_pos hkl_ne_zero hkl_ne_top)
  have hnonneg_second : 0 ≤ ((1 - γ) / γ) * (klDiv P₁ (parametricMixture P₁ P₂ lam)).toReal :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hγ1) hγ0.le) ENNReal.toReal_nonneg
  rw [weightedKLDiv₁_def]
  linarith

/-- Strict positivity of $f_2(\gamma, \lambda)$ when $\gamma \in (0, 1]$, $\lambda \in (0, 1]$,
$P_1 \ne P_2$, and $D_{\mathrm{KL}}(P_1 \Vert P_2) < \infty$. -/
theorem weightedKLDiv₂_pos {P₁ P₂ : Measure α}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hne : P₁ ≠ P₂) (h₁₂ : klDiv P₁ P₂ ≠ ∞)
    {γ lam : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    0 < weightedKLDiv₂ P₁ P₂ γ lam := by
  have := isProbabilityMeasure_parametricMixture P₁ P₂ hlam0.le hlam1
  have hmix_ne : parametricMixture P₁ P₂ lam ≠ P₂ :=
    parametricMixture_ne_right hne hlam0 hlam1
  have hkl_ne_zero : klDiv (parametricMixture P₁ P₂ lam) P₂ ≠ 0 :=
    (klDiv_eq_zero_iff (μ := parametricMixture P₁ P₂ lam) (ν := P₂)).not.mpr hmix_ne
  have hkl_ne_top : klDiv (parametricMixture P₁ P₂ lam) P₂ ≠ ∞ :=
    klDiv_parametricMixture_left_second_ne_top h₁₂ hlam0.le hlam1
  have hpos_first : 0 < (1 / γ) * (klDiv (parametricMixture P₁ P₂ lam) P₂).toReal :=
    mul_pos (one_div_pos.mpr hγ0) (ENNReal.toReal_pos hkl_ne_zero hkl_ne_top)
  have hnonneg_second : 0 ≤ ((1 - γ) / γ) * (klDiv P₂ (parametricMixture P₁ P₂ lam)).toReal :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hγ1) hγ0.le) ENNReal.toReal_nonneg
  rw [weightedKLDiv₂_def]
  linarith

end ParametricMixture

section SplitRatios

/-- Post-change fraction $\alpha_1 = \frac{n - T^*}{n - T_{\mathrm{split}}}$ in the right segment
when $T_{\mathrm{split}} \le T^* < n$. -/
noncomputable def splitAlpha₁ (n Tstar Tsplit : ℕ) : ℝ :=
  ((n : ℝ) - (Tstar : ℝ)) / ((n : ℝ) - (Tsplit : ℝ))

lemma splitAlpha₁_def (n Tstar Tsplit : ℕ) :
    splitAlpha₁ n Tstar Tsplit = ((n : ℝ) - (Tstar : ℝ)) / ((n : ℝ) - (Tsplit : ℝ)) := by
  rfl

/-- Pre-change fraction $\alpha_2 = \frac{T^*}{T_{\mathrm{split}}}$ in the left segment when
$1 \le T^* \le T_{\mathrm{split}}$. -/
noncomputable def splitAlpha₂ (Tstar Tsplit : ℕ) : ℝ :=
  (Tstar : ℝ) / (Tsplit : ℝ)

lemma splitAlpha₂_def (Tstar Tsplit : ℕ) :
    splitAlpha₂ Tstar Tsplit = (Tstar : ℝ) / (Tsplit : ℝ) := by
  rfl

lemma splitAlpha₁_self {n Tstar : ℕ} (hlt : Tstar < n) :
    splitAlpha₁ n Tstar Tstar = 1 := by
  rw [splitAlpha₁_def, div_self]
  have hne : (Tstar : ℝ) ≠ (n : ℝ) := by exact_mod_cast hlt.ne
  exact sub_ne_zero.mpr hne.symm

lemma splitAlpha₂_self {Tstar : ℕ} (hpos : 1 ≤ Tstar) :
    splitAlpha₂ Tstar Tstar = 1 := by
  rw [splitAlpha₂_def, div_self]
  exact Nat.cast_ne_zero.mpr (by omega)

lemma splitAlpha₁_pos {n Tstar Tsplit : ℕ} (hle : Tsplit ≤ Tstar) (hlt : Tstar < n) :
    0 < splitAlpha₁ n Tstar Tsplit := by
  rw [splitAlpha₁_def]
  have h1 : (Tstar : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hlt
  have h2 : (Tsplit : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (lt_of_le_of_lt hle hlt)
  exact div_pos (sub_pos.mpr h1) (sub_pos.mpr h2)

lemma splitAlpha₁_le_one {n Tstar Tsplit : ℕ} (hle : Tsplit ≤ Tstar) (hlt : Tstar < n) :
    splitAlpha₁ n Tstar Tsplit ≤ 1 := by
  rw [splitAlpha₁_def, div_le_one (sub_pos.mpr (Nat.cast_lt.mpr (lt_of_le_of_lt hle hlt)))]
  have : (Tsplit : ℝ) ≤ (Tstar : ℝ) := Nat.cast_le.mpr hle
  linarith

lemma splitAlpha₂_pos {Tstar Tsplit : ℕ} (hpos : 1 ≤ Tstar) (hle : Tstar ≤ Tsplit) :
    0 < splitAlpha₂ Tstar Tsplit := by
  rw [splitAlpha₂_def]
  have h1 : (0 : ℝ) < (Tstar : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (0 : ℝ) < (Tsplit : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos h1 h2

lemma splitAlpha₂_le_one {Tstar Tsplit : ℕ} (hle : Tstar ≤ Tsplit) :
    splitAlpha₂ Tstar Tsplit ≤ 1 := by
  rcases eq_zero_or_pos Tsplit with rfl | hpos
  · simp [splitAlpha₂_def]
  · rw [splitAlpha₂_def, div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr hle

/-- Error radius $\alpha(A, C, \beta) = \frac{2 A^2}{C^2} \log\left(\frac{32}{3 \beta}\right)$ for
DR-CUSUM $(\alpha, \beta)$-accuracy. -/
noncomputable def accuracyRadius (A C β : ℝ) : ℝ :=
  (2 * A ^ 2 / C ^ 2) * Real.log (32 / (3 * β))

lemma accuracyRadius_def (A C β : ℝ) :
    accuracyRadius A C β = (2 * A ^ 2 / C ^ 2) * Real.log (32 / (3 * β)) := by
  rfl

@[simp]
lemma accuracyRadius_apply (A C β : ℝ) :
    accuracyRadius A C β = (2 * A ^ 2 / C ^ 2) * Real.log (32 / (3 * β)) := by
  rfl

end SplitRatios

section SplitMeasures

variable {α : Type*} [MeasurableSpace α]

/-- Distribution $P_{\mathrm{left}}$ of samples before the split point $T_{\mathrm{split}}$:
pure $P_1$ when $T_{\mathrm{split}} \le T^*$, and mixture $P(\alpha_2)$ when
$T_{\mathrm{split}} \ge T^*$. -/
noncomputable def leftSplitMeasure (P₁ P₂ : Measure α) (Tstar Tsplit : ℕ) : Measure α :=
  if Tsplit ≤ Tstar then P₁ else parametricMixture P₁ P₂ (splitAlpha₂ Tstar Tsplit)

lemma leftSplitMeasure_def (P₁ P₂ : Measure α) (Tstar Tsplit : ℕ) :
    leftSplitMeasure P₁ P₂ Tstar Tsplit =
      if Tsplit ≤ Tstar then P₁ else parametricMixture P₁ P₂ (splitAlpha₂ Tstar Tsplit) := by
  rfl

/-- Distribution $P_{\mathrm{right}}$ of samples from the split point $T_{\mathrm{split}}$ onward:
mixture $P(1 - \alpha_1)$ when $T_{\mathrm{split}} \le T^*$, and pure $P_2$ when
$T_{\mathrm{split}} \ge T^*$. -/
noncomputable def rightSplitMeasure (P₁ P₂ : Measure α) (n Tstar Tsplit : ℕ) : Measure α :=
  if Tsplit ≤ Tstar then parametricMixture P₁ P₂ (1 - splitAlpha₁ n Tstar Tsplit) else P₂

lemma rightSplitMeasure_def (P₁ P₂ : Measure α) (n Tstar Tsplit : ℕ) :
    rightSplitMeasure P₁ P₂ n Tstar Tsplit =
      if Tsplit ≤ Tstar then parametricMixture P₁ P₂ (1 - splitAlpha₁ n Tstar Tsplit) else P₂ := by
  rfl

lemma leftSplitMeasure_of_le (P₁ P₂ : Measure α) {Tstar Tsplit : ℕ} (hle : Tsplit ≤ Tstar) :
    leftSplitMeasure P₁ P₂ Tstar Tsplit = P₁ := by
  exact ite_eq_left hle

lemma leftSplitMeasure_of_ge (P₁ P₂ : Measure α) {Tstar Tsplit : ℕ}
    (hpos : 1 ≤ Tstar) (hge : Tstar ≤ Tsplit) :
    leftSplitMeasure P₁ P₂ Tstar Tsplit = parametricMixture P₁ P₂ (splitAlpha₂ Tstar Tsplit) := by
  by_cases hle : Tsplit ≤ Tstar
  · have heq : Tsplit = Tstar := le_antisymm hle hge
    subst heq
    rw [leftSplitMeasure_of_le P₁ P₂ le_rfl, splitAlpha₂_self hpos, parametricMixture_one]
  · exact ite_eq_right hle

lemma rightSplitMeasure_of_le (P₁ P₂ : Measure α) (n : ℕ) {Tstar Tsplit : ℕ}
    (hle : Tsplit ≤ Tstar) :
    rightSplitMeasure P₁ P₂ n Tstar Tsplit =
      parametricMixture P₁ P₂ (1 - splitAlpha₁ n Tstar Tsplit) := by
  exact ite_eq_left hle

lemma rightSplitMeasure_of_ge (P₁ P₂ : Measure α) {n Tstar Tsplit : ℕ}
    (hlt : Tstar < n) (hge : Tstar ≤ Tsplit) :
    rightSplitMeasure P₁ P₂ n Tstar Tsplit = P₂ := by
  by_cases hle : Tsplit ≤ Tstar
  · have heq : Tsplit = Tstar := le_antisymm hle hge
    subst heq
    rw [rightSplitMeasure_of_le P₁ P₂ n le_rfl, splitAlpha₁_self hlt, sub_self,
      parametricMixture_zero]
  · exact ite_eq_right hle

@[simp]
lemma leftSplitMeasure_self (P₁ P₂ : Measure α) (Tstar : ℕ) :
    leftSplitMeasure P₁ P₂ Tstar Tstar = P₁ := by
  exact ite_eq_left le_rfl

lemma rightSplitMeasure_self (P₁ P₂ : Measure α) {n Tstar : ℕ} (hlt : Tstar < n) :
    rightSplitMeasure P₁ P₂ n Tstar Tstar = P₂ :=
  rightSplitMeasure_of_ge P₁ P₂ hlt le_rfl

/-- Both $P_{\mathrm{left}}$ and $P_{\mathrm{right}}$ are probability measures whenever $P_1, P_2$
are probability measures and $1 \le T^* < n$. -/
theorem isProbabilityMeasure_splitMeasures (P₁ P₂ : Measure α)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {n Tstar Tsplit : ℕ}
    (hpos : 1 ≤ Tstar) (hlt : Tstar < n) :
    IsProbabilityMeasure (leftSplitMeasure P₁ P₂ Tstar Tsplit) ∧
      IsProbabilityMeasure (rightSplitMeasure P₁ P₂ n Tstar Tsplit) := by
  by_cases hle : Tsplit ≤ Tstar
  · rw [leftSplitMeasure_of_le P₁ P₂ hle, rightSplitMeasure_of_le P₁ P₂ n hle]
    have ha0 : 0 < splitAlpha₁ n Tstar Tsplit := splitAlpha₁_pos hle hlt
    have ha1 : splitAlpha₁ n Tstar Tsplit ≤ 1 := splitAlpha₁_le_one hle hlt
    exact ⟨inferInstance, isProbabilityMeasure_parametricMixture P₁ P₂ (by linarith) (by linarith)⟩
  · have hge : Tstar ≤ Tsplit := le_of_not_ge hle
    rw [leftSplitMeasure_of_ge P₁ P₂ hpos hge, rightSplitMeasure_of_ge P₁ P₂ hlt hge]
    have ha0 : 0 < splitAlpha₂ Tstar Tsplit := splitAlpha₂_pos hpos hge
    have ha1 : splitAlpha₂ Tstar Tsplit ≤ 1 := splitAlpha₂_le_one hge
    exact ⟨isProbabilityMeasure_parametricMixture P₁ P₂ ha0.le ha1, inferInstance⟩

/-- Minimum expected log-likelihood ratio magnitude $C$ across the pre-change and post-change
segments:
$\min(D_{\mathrm{KL}}(P_1 \Vert P(1 - \alpha_1)), f_1(\alpha_1, 1 - \alpha_1))$ when
$T_{\mathrm{split}} \le T^*$, and
$\min(f_2(\alpha_2, \alpha_2), D_{\mathrm{KL}}(P_2 \Vert P(\alpha_2)))$ when
$T_{\mathrm{split}} \ge T^*$. -/
noncomputable def minExpectedDrift (P₁ P₂ : Measure α) (n Tstar Tsplit : ℕ) : ℝ :=
  if Tsplit ≤ Tstar then
    min (klDiv P₁ (parametricMixture P₁ P₂ (1 - splitAlpha₁ n Tstar Tsplit))).toReal
      (weightedKLDiv₁ P₁ P₂ (splitAlpha₁ n Tstar Tsplit) (1 - splitAlpha₁ n Tstar Tsplit))
  else
    min (weightedKLDiv₂ P₁ P₂ (splitAlpha₂ Tstar Tsplit) (splitAlpha₂ Tstar Tsplit))
      (klDiv P₂ (parametricMixture P₁ P₂ (splitAlpha₂ Tstar Tsplit))).toReal

lemma minExpectedDrift_def (P₁ P₂ : Measure α) (n Tstar Tsplit : ℕ) :
    minExpectedDrift P₁ P₂ n Tstar Tsplit =
      if Tsplit ≤ Tstar then
        min (klDiv P₁ (parametricMixture P₁ P₂ (1 - splitAlpha₁ n Tstar Tsplit))).toReal
          (weightedKLDiv₁ P₁ P₂ (splitAlpha₁ n Tstar Tsplit) (1 - splitAlpha₁ n Tstar Tsplit))
      else
        min (weightedKLDiv₂ P₁ P₂ (splitAlpha₂ Tstar Tsplit) (splitAlpha₂ Tstar Tsplit))
          (klDiv P₂ (parametricMixture P₁ P₂ (splitAlpha₂ Tstar Tsplit))).toReal := by
  rfl

lemma minExpectedDrift_of_le (P₁ P₂ : Measure α) (n : ℕ) {Tstar Tsplit : ℕ}
    (hle : Tsplit ≤ Tstar) :
    minExpectedDrift P₁ P₂ n Tstar Tsplit =
      min (klDiv P₁ (parametricMixture P₁ P₂ (1 - splitAlpha₁ n Tstar Tsplit))).toReal
        (weightedKLDiv₁ P₁ P₂ (splitAlpha₁ n Tstar Tsplit) (1 - splitAlpha₁ n Tstar Tsplit)) := by
  exact ite_eq_left hle

lemma minExpectedDrift_of_ge (P₁ P₂ : Measure α) {n Tstar Tsplit : ℕ}
    (hpos : 1 ≤ Tstar) (hlt : Tstar < n) (hge : Tstar ≤ Tsplit) :
    minExpectedDrift P₁ P₂ n Tstar Tsplit =
      min (weightedKLDiv₂ P₁ P₂ (splitAlpha₂ Tstar Tsplit) (splitAlpha₂ Tstar Tsplit))
        (klDiv P₂ (parametricMixture P₁ P₂ (splitAlpha₂ Tstar Tsplit))).toReal := by
  by_cases hle : Tsplit ≤ Tstar
  · have heq : Tsplit = Tstar := le_antisymm hle hge
    subst heq
    rw [minExpectedDrift_of_le P₁ P₂ n le_rfl, splitAlpha₁_self hlt, splitAlpha₂_self hpos,
      sub_self, parametricMixture_zero, parametricMixture_one, weightedKLDiv₁_one_zero,
      weightedKLDiv₂_one_one]
  · exact ite_eq_right hle

lemma minExpectedDrift_self (P₁ P₂ : Measure α) {n Tstar : ℕ} (hlt : Tstar < n) :
    minExpectedDrift P₁ P₂ n Tstar Tstar = min (klDiv P₁ P₂).toReal (klDiv P₂ P₁).toReal := by
  rw [minExpectedDrift_of_le P₁ P₂ n le_rfl, splitAlpha₁_self hlt, sub_self,
    parametricMixture_zero, weightedKLDiv₁_one_zero]

end SplitMeasures

end Papers.arxiv_2201_11678
