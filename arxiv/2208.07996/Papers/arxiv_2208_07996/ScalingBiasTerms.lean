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

public import Papers.arxiv_2208_07996.ScalingBiasNormBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Leading Scaling Bias Terms and Bootstrap Taylor Expansion Identities

This module formalizes the leading $O(n^{-1})$ quadratic-form term `scaleLeadM`, the
second-order $O(n^{-3/2})$ correction `scaleSecondCB`, the bootstrap Taylor expansion terms
`bsTaylorL`, `bsTaylorQ`, and `bsTaylorT3`, exact bootstrap resampling moment identities, and
pointwise remainder bounds for `e1` and `v2`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.scaleLeadM`, `Papers.arxiv_2208_07996.scaleSecondCB`:
  leading $O(n^{-1})$ quadratic-form term and $O(n^{-3/2})$ third-order correction in $\bar{c}$.
- `Papers.arxiv_2208_07996.bsTaylorL`, `Papers.arxiv_2208_07996.bsTaylorQ`,
  `Papers.arxiv_2208_07996.bsTaylorT3`:
  first-, second-, and third-order bootstrap Taylor expansion terms around $\bar{\mathbf{x}}$.
- `Papers.arxiv_2208_07996.expectedScaleC_alg_split`,
  `Papers.arxiv_2208_07996.bootstrap_taylor_moments`,
  `Papers.arxiv_2208_07996.quadForm_scalingMatrixA_comb`,
  `Papers.arxiv_2208_07996.bootstrap_e1_v2_bounds`:
  algebraic splitting, bootstrap Taylor moments, and pointwise remainder bounds for `e1` and `v2`.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:est_cbar2}` (§7.2.5) and `\label{eqn:est_cbar_Fdiff}` (§7.2.7):
  leading bias terms, bootstrap Taylor moments, and pointwise `e1`/`v2` remainder estimates.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Leading Scaling Bias Terms and Bootstrap Taylor Expansions -/

/-- Leading $O(n^{-1})$ quadratic-form term $-\frac{1}{2 n^2}
\sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|_{A(\mathbf{x}^*)}^2$ in $\bar{c}$. -/
noncomputable def scaleLeadM {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm (scalingMatrixA F (xStar μ)) (x i - sampleAvg x)

/-- Defining formula for `scaleLeadM`. -/
lemma scaleLeadM_def {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    scaleLeadM (n := n) μ F = fun x ↦
      -(2 * (n : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, quadForm (scalingMatrixA F (xStar μ)) (x i - sampleAvg x) :=
  by rfl

/-- Pointwise evaluation of `scaleLeadM`. -/
@[simp, grind =]
theorem scaleLeadM_apply {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    scaleLeadM μ F x = -(2 * (n : ℝ) ^ 2)⁻¹ *
      ∑ i : Fin n, quadForm (scalingMatrixA F (xStar μ)) (x i - sampleAvg x) :=
  by rfl

/-- Continuity of `scaleLeadM μ F`. -/
lemma continuous_scaleLeadM {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    Continuous (scaleLeadM (n := n) μ F) := by
  rw [scaleLeadM_def]
  exact continuous_const.mul (scaleBias_continuous_finset_sum_fn Finset.univ fun i _ ↦
    (continuous_quadForm (scalingMatrixA F (xStar μ))).comp
      ((continuous_apply i).sub continuous_sampleAvg))

/-- Second-order $O(n^{-3/2})$ correction term $-\frac{1}{2 n^2}
\sum_{i=1}^n B_{abc}(\mathbf{x}^*) (\mathbf{x}_i - \bar{\mathbf{x}})^a
(\mathbf{x}_i - \bar{\mathbf{x}})^b (\bar{\mathbf{x}} - \mathbf{x}^*)^c$ in $\bar{c}$. -/
noncomputable def scaleSecondCB {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(2 * (n : ℝ) ^ 2)⁻¹ *
    ∑ i : Fin n,
      thirdForm (scalingTensorB F (xStar μ)) (x i - sampleAvg x) (x i - sampleAvg x)
        (sampleAvg x - xStar μ)

/-- Defining formula for `scaleSecondCB`. -/
lemma scaleSecondCB_def {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    scaleSecondCB (n := n) μ F = fun x ↦ -(2 * (n : ℝ) ^ 2)⁻¹ *
      ∑ i : Fin n,
        thirdForm (scalingTensorB F (xStar μ)) (x i - sampleAvg x) (x i - sampleAvg x)
          (sampleAvg x - xStar μ) :=
  by rfl

/-- Pointwise evaluation of `scaleSecondCB`. -/
@[simp, grind =]
theorem scaleSecondCB_apply {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    scaleSecondCB μ F x = -(2 * (n : ℝ) ^ 2)⁻¹ *
      ∑ i : Fin n,
        thirdForm (scalingTensorB F (xStar μ)) (x i - sampleAvg x) (x i - sampleAvg x)
          (sampleAvg x - xStar μ) :=
  by rfl

/-- Continuity of `scaleSecondCB μ F`. -/
lemma continuous_scaleSecondCB {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    Continuous (scaleSecondCB (n := n) μ F) := by
  rw [scaleSecondCB_def]
  refine continuous_const.mul (scaleBias_continuous_finset_sum_fn Finset.univ fun i _ ↦ ?_)
  simp_rw [thirdForm_def]
  exact scaleBias_continuous_finset_sum_fn Finset.univ fun a _ ↦
    scaleBias_continuous_finset_sum_fn Finset.univ fun b _ ↦
      scaleBias_continuous_finset_sum_fn Finset.univ fun c _ ↦
        ((continuous_const.mul ((EuclideanSpace.proj a).continuous.comp
          ((continuous_apply i).sub continuous_sampleAvg))).mul
          ((EuclideanSpace.proj b).continuous.comp
            ((continuous_apply i).sub continuous_sampleAvg))).mul
          ((EuclideanSpace.proj c).continuous.comp (continuous_sampleAvg.sub continuous_const))

/-- First-order bootstrap Taylor term $\langle \nabla F(\bar{\mathbf{x}}),
\tilde{\mathbf{x}} - \bar{\mathbf{x}} \rangle$ at resampling indices `k₀`. -/
noncomputable def bsTaylorL {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k₀ : Fin n → Fin n) : ℝ :=
  ⟪gradVec F (sampleAvg x), bootstrapMean x k₀ - sampleAvg x⟫_ℝ

/-- Defining formula for `bsTaylorL`. -/
lemma bsTaylorL_def {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bsTaylorL F x = fun k₀ ↦ ⟪gradVec F (sampleAvg x), bootstrapMean x k₀ - sampleAvg x⟫_ℝ :=
  by rfl

/-- Pointwise evaluation of `bsTaylorL`. -/
@[simp, grind =]
theorem bsTaylorL_apply {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k₀ : Fin n → Fin n) :
    bsTaylorL F x k₀ = ⟪gradVec F (sampleAvg x), bootstrapMean x k₀ - sampleAvg x⟫_ℝ :=
  by rfl

/-- Second-order bootstrap Taylor term $\frac{1}{2}
(\tilde{\mathbf{x}} - \bar{\mathbf{x}})^T \nabla^2 F(\bar{\mathbf{x}})
(\tilde{\mathbf{x}} - \bar{\mathbf{x}})$ at resampling indices `k₀`. -/
noncomputable def bsTaylorQ {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k₀ : Fin n → Fin n) : ℝ :=
  (1 / 2 : ℝ) * quadForm (hessianMatrix F (sampleAvg x)) (bootstrapMean x k₀ - sampleAvg x)

/-- Defining formula for `bsTaylorQ`. -/
lemma bsTaylorQ_def {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bsTaylorQ F x = fun k₀ ↦
      (1 / 2 : ℝ) * quadForm (hessianMatrix F (sampleAvg x)) (bootstrapMean x k₀ - sampleAvg x) :=
  by rfl

/-- Pointwise evaluation of `bsTaylorQ`. -/
@[simp, grind =]
theorem bsTaylorQ_apply {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k₀ : Fin n → Fin n) :
    bsTaylorQ F x k₀ =
      (1 / 2 : ℝ) * quadForm (hessianMatrix F (sampleAvg x)) (bootstrapMean x k₀ - sampleAvg x) :=
  by rfl

/-- Third-order bootstrap Taylor term at resampling indices `k₀`. -/
noncomputable def bsTaylorT3 {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k₀ : Fin n → Fin n) : ℝ :=
  (1 / 6 : ℝ) * thirdForm (thirdDerivTensor F (sampleAvg x))
    (bootstrapMean x k₀ - sampleAvg x) (bootstrapMean x k₀ - sampleAvg x)
    (bootstrapMean x k₀ - sampleAvg x)

/-- Defining formula for `bsTaylorT3`. -/
lemma bsTaylorT3_def {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bsTaylorT3 F x = fun k₀ ↦ (1 / 6 : ℝ) * thirdForm (thirdDerivTensor F (sampleAvg x))
      (bootstrapMean x k₀ - sampleAvg x) (bootstrapMean x k₀ - sampleAvg x)
      (bootstrapMean x k₀ - sampleAvg x) :=
  by rfl

/-- Pointwise evaluation of `bsTaylorT3`. -/
@[simp, grind =]
theorem bsTaylorT3_apply {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k₀ : Fin n → Fin n) :
    bsTaylorT3 F x k₀ = (1 / 6 : ℝ) * thirdForm (thirdDerivTensor F (sampleAvg x))
      (bootstrapMean x k₀ - sampleAvg x) (bootstrapMean x k₀ - sampleAvg x)
      (bootstrapMean x k₀ - sampleAvg x) :=
  by rfl

/-- Algebraic splitting of `(F0 * E1 / E2 - 1) * F0` in terms of `e1 = E1 - F0` and
`v2 = E2 - F0 ^ 2 - 2 * F0 * e1`. -/
lemma expectedScaleC_alg_split {F0 E1 E2 e1 v2 : ℝ} (hF0 : F0 ≠ 0) (hE2 : E2 ≠ 0)
    (he1 : e1 = E1 - F0) (hE2_eq : E2 = F0 ^ 2 + 2 * F0 * e1 + v2) :
    (F0 * E1 / E2 - 1) * F0 =
      -e1 - v2 / F0 - (2 * e1 ^ 2 / F0 + e1 * v2 / F0 ^ 2) +
        E1 * (E2 - F0 ^ 2) ^ 2 / (F0 ^ 2 * E2) := by
  field_simp [hF0, hE2]
  rw [hE2_eq, show E1 = F0 + e1 by linarith]
  ring

/-- Bootstrap resampling moments of `bsTaylorL`, `bsTaylorQ`, and `bsTaylorT3`. -/
lemma bootstrap_taylor_moments {d n : ℕ} (hn : 1 ≤ n)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    let xbar := sampleAvg x
    bootstrapSingleExpect (bsTaylorL F x) = 0 ∧
    bootstrapSingleExpect (bsTaylorQ F x) =
      (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm (hessianMatrix F xbar) (x i - xbar) ∧
    bootstrapSingleExpect (fun k₀ ↦ (bsTaylorL F x k₀) ^ 2) =
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
        quadForm (Matrix.of fun a b : Fin d ↦ gradVec F xbar a * gradVec F xbar b) (x i - xbar) ∧
    bootstrapSingleExpect (bsTaylorT3 F x) =
      (6 * (n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n,
        thirdForm (thirdDerivTensor F xbar) (x i - xbar) (x i - xbar) (x i - xbar) ∧
    bootstrapSingleExpect (fun k₀ ↦ 2 * bsTaylorL F x k₀ * bsTaylorQ F x k₀) =
      ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n,
        ⟪gradVec F xbar, x i - xbar⟫_ℝ * quadForm (hessianMatrix F xbar) (x i - xbar) := by
  intro xbar
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bsTaylorL_def]
    exact bootstrapSingleExpect_inner_sub_sampleAvg hn hn x (gradVec F xbar)
  · rw [bsTaylorQ_def, bootstrapSingleExpect_const_mul, bootstrapSingleExpect_quadForm hn hn x, sq]
    ring
  · let M : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun a b : Fin d ↦ gradVec F xbar a * gradVec F xbar b
    have hquad : ∀ v : EuclideanSpace ℝ (Fin d), quadForm M v = ⟪gradVec F xbar, v⟫_ℝ ^ 2 :=
      fun v ↦ by
        rw [quadForm_def, PiLp.inner_apply, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [M, Matrix.of_apply, RCLike.inner_apply, conj_trivial]; ring
    have hL2 : (fun k₀ ↦ (bsTaylorL F x k₀) ^ 2) =
        fun k₀ ↦ quadForm M (bootstrapMean x k₀ - xbar) :=
      funext fun k₀ ↦ by rw [bsTaylorL_apply]; exact (hquad _).symm
    rw [hL2, bootstrapSingleExpect_quadForm hn hn x, sq]
  · rw [bsTaylorT3_def, bootstrapSingleExpect_const_mul, bootstrapSingleExpect_thirdForm hn hn x]
    ring
  · let T_gH : Fin d → Fin d → Fin d → ℝ :=
      fun a b c ↦ gradVec F xbar a * hessianMatrix F xbar b c
    have hid : ∀ v : EuclideanSpace ℝ (Fin d),
        ⟪gradVec F xbar, v⟫_ℝ * quadForm (hessianMatrix F xbar) v = thirdForm T_gH v v v :=
      fun v ↦ by
        rw [PiLp.inner_apply, quadForm_def, thirdForm_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial, T_gH]; ring
    have hpt : (fun k₀ : Fin n → Fin n ↦ 2 * bsTaylorL F x k₀ * bsTaylorQ F x k₀) =
        fun k₀ ↦ thirdForm T_gH (bootstrapMean x k₀ - xbar) (bootstrapMean x k₀ - xbar)
          (bootstrapMean x k₀ - xbar) := funext fun k₀ ↦ by
      rw [bsTaylorL_apply, bsTaylorQ_apply, ← hid]; ring
    rw [hpt, bootstrapSingleExpect_thirdForm hn hn x T_gH]
    simp_rw [← hid]
    ring

/-- Combination identity reducing the Hessian and rank-one gradient quadratic forms to
`quadForm (scalingMatrixA F (sampleAvg x))`. -/
lemma quadForm_scalingMatrixA_comb {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    let xbar := sampleAvg x;
    -(2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm (hessianMatrix F xbar) (x i - xbar) -
      (((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
        quadForm (Matrix.of fun a b : Fin d ↦ gradVec F xbar a * gradVec F xbar b)
          (x i - xbar)) /
        F xbar =
      -(2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm (scalingMatrixA F xbar) (x i - xbar) := by
  intro xbar
  have hsumA : ∑ i : Fin n, quadForm (scalingMatrixA F xbar) (x i - xbar) =
      (∑ i : Fin n, quadForm (hessianMatrix F xbar) (x i - xbar)) +
      (2 / F xbar) * ∑ i : Fin n,
        quadForm (Matrix.of fun a b : Fin d ↦ gradVec F xbar a * gradVec F xbar b)
          (x i - xbar) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [quadForm_def, scalingMatrixA_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.of_apply]; ring
  rw [hsumA]; ring

/-- Pointwise and bootstrap-expectation remainder bounds for `e1` and `v2`. -/
lemma bootstrap_e1_v2_bounds {d n : ℕ} (hn : 1 ≤ n) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g C_H C_3 C_T : ℝ} (hCg0 : 0 ≤ C_g) (hCH0 : 0 ≤ C_H) (hC30 : 0 ≤ C_3) (hCT0 : 0 ≤ C_T)
    (x₀ : EuclideanSpace ℝ (Fin d)) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hCg : (∑ a : Fin d, |gradVec F (sampleAvg x) a|) ≤ C_g * (1 + ‖sampleAvg x - x₀‖ ^ 3))
    (hCH : (∑ a : Fin d, ∑ b : Fin d, |hessianMatrix F (sampleAvg x) a b|) ≤
      C_H * (1 + ‖sampleAvg x - x₀‖ ^ 2))
    (hC3 : (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |thirdDerivTensor F (sampleAvg x) a b c|) ≤
      C_3 * (1 + ‖sampleAvg x - x₀‖))
    (hCT : ∀ y : EuclideanSpace ℝ (Fin d),
      |F y - (F (sampleAvg x) + ⟪gradVec F (sampleAvg x), y - sampleAvg x⟫_ℝ +
        (1 / 2 : ℝ) * quadForm (hessianMatrix F (sampleAvg x)) (y - sampleAvg x) +
        (1 / 6 : ℝ) * thirdForm (thirdDerivTensor F (sampleAvg x))
          (y - sampleAvg x) (y - sampleAvg x) (y - sampleAvg x))| ≤
        C_T * ‖y - sampleAvg x‖ ^ 4) :
    let xbar := sampleAvg x
    let ux := ‖xbar - x₀‖
    let Δ : (Fin n → Fin n) → ℝ := fun k₀ ↦ F (bootstrapMean x k₀) - F xbar
    let rF : (Fin n → Fin n) → ℝ :=
      fun k₀ ↦ Δ k₀ - (bsTaylorL F x k₀ + bsTaylorQ F x k₀ + bsTaylorT3 F x k₀)
    let r2 : (Fin n → Fin n) → ℝ := fun k₀ ↦ bsTaylorT3 F x k₀ + rF k₀
    let C_r2 := C_3 / 6 + C_T
    let C_Q2 := C_H / 2 + 4 * C_r2
    let C_Δ := C_g + 4 * C_Q2
    let C_v := 4 * C_Δ ^ 2
    (∀ k₀ : Fin n → Fin n, |rF k₀| ≤ C_T * ‖bootstrapMean x k₀ - xbar‖ ^ 4) ∧
    (∀ k₀ : Fin n → Fin n, |2 * bsTaylorL F x k₀ * r2 k₀| ≤ (8 * C_g * C_r2) * (1 + ux ^ 4) *
      (‖bootstrapMean x k₀ - xbar‖ ^ 4 + ‖bootstrapMean x k₀ - xbar‖ ^ 5)) ∧
    (∀ k₀ : Fin n → Fin n, (bsTaylorQ F x k₀ + r2 k₀) ^ 2 ≤ 4 * C_Q2 ^ 2 * (1 + ux ^ 4) *
      (‖bootstrapMean x k₀ - xbar‖ ^ 4 + ‖bootstrapMean x k₀ - xbar‖ ^ 8)) ∧
    |bootstrapSingleExpect Δ| ≤ C_Q2 * (1 + ux ^ 2) * (bsNormMom 2 x + bsNormMom 4 x) ∧
    |bootstrapSingleExpect (fun k₀ ↦ (Δ k₀) ^ 2)| ≤
      C_v * (1 + ux ^ 6) * (bsNormMom 2 x + bsNormMom 8 x) := by
  intro xbar ux Δ rF r2 C_r2 C_Q2 C_Δ C_v
  have hux0 : 0 ≤ ux := norm_nonneg _
  have hL_pt : ∀ v : EuclideanSpace ℝ (Fin d),
      |⟪gradVec F xbar, v⟫_ℝ| ≤ C_g * (1 + ux ^ 3) * ‖v‖ := fun v ↦
    (abs_inner_le_sum_abs_mul_norm _ _).trans (mul_le_mul_of_nonneg_right hCg (norm_nonneg v))
  have hQ_pt : ∀ v : EuclideanSpace ℝ (Fin d),
      |(1 / 2 : ℝ) * quadForm (hessianMatrix F xbar) v| ≤ (C_H / 2) * (1 + ux ^ 2) * ‖v‖ ^ 2 :=
    fun v ↦ by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h1 := (abs_quadForm_le_sum_abs_mul_norm_sq (hessianMatrix F xbar) v).trans
        (mul_le_mul_of_nonneg_right hCH (sq_nonneg ‖v‖))
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring)
  have hT3_pt : ∀ v : EuclideanSpace ℝ (Fin d),
      |(1 / 6 : ℝ) * thirdForm (thirdDerivTensor F xbar) v v v| ≤
        (C_3 / 6) * (1 + ux) * ‖v‖ ^ 3 := fun v ↦ by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    have h1 := (abs_thirdForm_le_sum_abs_mul_norm (thirdDerivTensor F xbar) v v v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC3 (norm_nonneg v)) (norm_nonneg v)) (norm_nonneg v))
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring)
  have hrF_pt : ∀ k₀ : Fin n → Fin n, |rF k₀| ≤ C_T * ‖bootstrapMean x k₀ - xbar‖ ^ 4 :=
    fun k₀ ↦ by
      have hid : rF k₀ = F (bootstrapMean x k₀) - (F xbar +
          ⟪gradVec F xbar, bootstrapMean x k₀ - xbar⟫_ℝ +
          (1 / 2 : ℝ) * quadForm (hessianMatrix F xbar) (bootstrapMean x k₀ - xbar) +
          (1 / 6 : ℝ) * thirdForm (thirdDerivTensor F xbar) (bootstrapMean x k₀ - xbar)
            (bootstrapMean x k₀ - xbar) (bootstrapMean x k₀ - xbar)) := by
        dsimp [rF, Δ]; rw [bsTaylorL_apply, bsTaylorQ_apply, bsTaylorT3_apply]; ring
      rw [hid]; exact hCT (bootstrapMean x k₀)
  have hr2_pt : ∀ k₀ : Fin n → Fin n, |r2 k₀| ≤ C_r2 * (1 + ux) *
      (‖bootstrapMean x k₀ - xbar‖ ^ 3 + ‖bootstrapMean x k₀ - xbar‖ ^ 4) := fun k₀ ↦ by
    let u := ‖bootstrapMean x k₀ - xbar‖
    have h2 : |rF k₀| ≤ C_T * (1 + ux) * u ^ 4 :=
      (hrF_pt k₀).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hCT0 (le_add_of_nonneg_right hux0)) (pow_nonneg (norm_nonneg _) 4))
    have hT3k : |bsTaylorT3 F x k₀| ≤ (C_3 / 6) * (1 + ux) * u ^ 3 := by
      rw [bsTaylorT3_apply]; exact hT3_pt _
    have hsum : |r2 k₀| ≤ (C_3 / 6) * (1 + ux) * u ^ 3 + C_T * (1 + ux) * u ^ 4 :=
      (abs_add_le _ _).trans (add_le_add hT3k h2)
    have ha : (C_3 / 6) * (1 + ux) * u ^ 3 ≤ C_r2 * (1 + ux) * u ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C_r2]; linarith)
        (by linarith)) (pow_nonneg (norm_nonneg _) 3)
    have hb : C_T * (1 + ux) * u ^ 4 ≤ C_r2 * (1 + ux) * u ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C_r2]; linarith)
        (by linarith)) (pow_nonneg (norm_nonneg _) 4)
    linarith [show C_r2 * (1 + ux) * (u ^ 3 + u ^ 4) =
      C_r2 * (1 + ux) * u ^ 3 + C_r2 * (1 + ux) * u ^ 4 by ring]
  have hQr2_pt : ∀ k₀ : Fin n → Fin n, |bsTaylorQ F x k₀ + r2 k₀| ≤ C_Q2 * (1 + ux ^ 2) *
      (‖bootstrapMean x k₀ - xbar‖ ^ 2 + ‖bootstrapMean x k₀ - xbar‖ ^ 4) := fun k₀ ↦ by
    let u := ‖bootstrapMean x k₀ - xbar‖
    have hu0 : 0 ≤ u := norm_nonneg _
    have hu3 := scaleBias_pow_le_pow_add_pow hu0 (by omega : 2 ≤ 3) (by omega : 3 ≤ 4)
    have h1u : 1 + ux ≤ 2 * (1 + ux ^ 2) := by
      have := pow_le_one_add_pow_of_le hux0 (by omega : 1 ≤ 2)
      rw [pow_one] at this; linarith only [this, sq_nonneg ux]
    have hCr2 : 0 ≤ C_r2 := by dsimp [C_r2]; positivity
    have hr' : |r2 k₀| ≤ (4 * C_r2) * (1 + ux ^ 2) * (u ^ 2 + u ^ 4) := by
      have h1 := (hr2_pt k₀).trans (mul_le_mul (mul_le_mul_of_nonneg_left h1u hCr2)
        (add_le_add hu3 le_rfl) (by positivity) (by positivity))
      have h2u : u ^ 2 + u ^ 4 + u ^ 4 ≤ 2 * (u ^ 2 + u ^ 4) := by linarith [sq_nonneg u]
      exact h1.trans ((mul_le_mul_of_nonneg_left h2u
        (mul_nonneg hCr2 (by positivity : 0 ≤ 2 * (1 + ux ^ 2)))).trans_eq (by ring))
    have hQ' : |bsTaylorQ F x k₀| ≤ (C_H / 2) * (1 + ux ^ 2) * (u ^ 2 + u ^ 4) := by
      rw [bsTaylorQ_apply]
      exact (hQ_pt _).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (pow_nonneg hu0 4)) (by positivity))
    exact (abs_add_le _ _).trans ((add_le_add hQ' hr').trans_eq (by dsimp [C_Q2]; ring))
  have h2Lr2_pt : ∀ k₀ : Fin n → Fin n, |2 * bsTaylorL F x k₀ * r2 k₀| ≤
      (8 * C_g * C_r2) * (1 + ux ^ 4) *
        (‖bootstrapMean x k₀ - xbar‖ ^ 4 + ‖bootstrapMean x k₀ - xbar‖ ^ 5) := fun k₀ ↦ by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h31 := one_add_pow_mul_one_add_pow_le hux0 3 1
    rw [pow_one] at h31
    have hLk : |bsTaylorL F x k₀| ≤ C_g * (1 + ux ^ 3) * ‖bootstrapMean x k₀ - xbar‖ := by
      rw [bsTaylorL_apply]; exact hL_pt _
    calc 2 * |bsTaylorL F x k₀| * |r2 k₀|
        ≤ 2 * (C_g * (1 + ux ^ 3) * ‖bootstrapMean x k₀ - xbar‖) *
            (C_r2 * (1 + ux) * (‖bootstrapMean x k₀ - xbar‖ ^ 3 +
              ‖bootstrapMean x k₀ - xbar‖ ^ 4)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLk (by norm_num)) (hr2_pt k₀)
            (abs_nonneg _) (by positivity)
      _ = 2 * C_g * C_r2 * ((1 + ux ^ 3) * (1 + ux)) *
            (‖bootstrapMean x k₀ - xbar‖ ^ 4 + ‖bootstrapMean x k₀ - xbar‖ ^ 5) := by ring
      _ ≤ 2 * C_g * C_r2 * (4 * (1 + ux ^ 4)) *
            (‖bootstrapMean x k₀ - xbar‖ ^ 4 + ‖bootstrapMean x k₀ - xbar‖ ^ 5) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h31 (by dsimp [C_r2]; positivity)) (by positivity)
      _ = (8 * C_g * C_r2) * (1 + ux ^ 4) *
            (‖bootstrapMean x k₀ - xbar‖ ^ 4 + ‖bootstrapMean x k₀ - xbar‖ ^ 5) := by ring
  have hQr2_sq_pt : ∀ k₀ : Fin n → Fin n, (bsTaylorQ F x k₀ + r2 k₀) ^ 2 ≤
      4 * C_Q2 ^ 2 * (1 + ux ^ 4) *
        (‖bootstrapMean x k₀ - xbar‖ ^ 4 + ‖bootstrapMean x k₀ - xbar‖ ^ 8) := fun k₀ ↦ by
    let u := ‖bootstrapMean x k₀ - xbar‖
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hQr2_pt k₀) 2
    rw [sq_abs, mul_pow, mul_pow] at h1
    have hux2 : (1 + ux ^ 2) ^ 2 ≤ 2 * (1 + ux ^ 4) := by nlinarith only [sq_nonneg (1 - ux ^ 2)]
    have hu2 : (u ^ 2 + u ^ 4) ^ 2 ≤ 2 * (u ^ 4 + u ^ 8) := by
      nlinarith only [sq_nonneg (u ^ 2 - u ^ 4)]
    calc (bsTaylorQ F x k₀ + r2 k₀) ^ 2
        ≤ C_Q2 ^ 2 * (1 + ux ^ 2) ^ 2 * (u ^ 2 + u ^ 4) ^ 2 := h1
      _ ≤ C_Q2 ^ 2 * (2 * (1 + ux ^ 4)) * (2 * (u ^ 4 + u ^ 8)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hux2 (sq_nonneg C_Q2)) hu2
            (sq_nonneg _) (by positivity)
      _ = 4 * C_Q2 ^ 2 * (1 + ux ^ 4) * (u ^ 4 + u ^ 8) := by ring
  have he1_le : |bootstrapSingleExpect Δ| ≤
      C_Q2 * (1 + ux ^ 2) * (bsNormMom 2 x + bsNormMom 4 x) := by
    have he1_eq : bootstrapSingleExpect Δ =
        bootstrapSingleExpect (fun k₀ ↦ bsTaylorQ F x k₀ + r2 k₀) := by
      have hpt : Δ = fun k₀ ↦ bsTaylorL F x k₀ + (bsTaylorQ F x k₀ + r2 k₀) :=
        funext fun k₀ ↦ by dsimp [r2, rF]; ring
      rw [hpt, bootstrapSingleExpect_add, bsTaylorL_def,
        bootstrapSingleExpect_inner_sub_sampleAvg hn hn x (gradVec F xbar), zero_add]
    rw [he1_eq]
    have h1 := abs_bootstrapSingleExpect_le (fun k₀ ↦ bsTaylorQ F x k₀ + r2 k₀)
    have hm := bootstrapSingleExpect_mono hQr2_pt
    rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_add] at hm
    exact h1.trans (hm.trans_eq (by simp only [bsNormMom_apply, xbar]))
  have hv2_le : |bootstrapSingleExpect (fun k₀ ↦ (Δ k₀) ^ 2)| ≤
      C_v * (1 + ux ^ 6) * (bsNormMom 2 x + bsNormMom 8 x) := by
    have hΔ_pt : ∀ k₀ : Fin n → Fin n, |Δ k₀| ≤ C_Δ * (1 + ux ^ 3) *
        (‖bootstrapMean x k₀ - xbar‖ + ‖bootstrapMean x k₀ - xbar‖ ^ 4) := fun k₀ ↦ by
      let u := ‖bootstrapMean x k₀ - xbar‖
      have hu0 : 0 ≤ u := norm_nonneg _
      have hu2 : u ^ 2 ≤ u + u ^ 4 := by
        simpa only [pow_one] using
          scaleBias_pow_le_pow_add_pow hu0 (by omega : 1 ≤ 2) (by omega : 2 ≤ 4)
      have hux23 : 1 + ux ^ 2 ≤ 2 * (1 + ux ^ 3) := by
        have := pow_le_one_add_pow_of_le hux0 (by omega : 2 ≤ 3)
        linarith only [this, pow_nonneg hux0 3]
      have hCQ2 : 0 ≤ C_Q2 := by dsimp [C_Q2, C_r2]; positivity
      have hΔeq : Δ k₀ = bsTaylorL F x k₀ + (bsTaylorQ F x k₀ + r2 k₀) := by dsimp [r2, rF]; ring
      have hL' : |bsTaylorL F x k₀| ≤ C_g * (1 + ux ^ 3) * (u + u ^ 4) := by
        rw [bsTaylorL_apply]
        exact (hL_pt _).trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (pow_nonneg hu0 4)) (by positivity))
      have h2u : u + u ^ 4 + u ^ 4 ≤ 2 * (u + u ^ 4) := by linarith [pow_nonneg hu0 4]
      have hQr2' : |bsTaylorQ F x k₀ + r2 k₀| ≤ (4 * C_Q2) * (1 + ux ^ 3) * (u + u ^ 4) := by
        have h1 := (hQr2_pt k₀).trans (mul_le_mul (mul_le_mul_of_nonneg_left hux23 hCQ2)
          (add_le_add hu2 le_rfl) (by positivity) (by positivity))
        exact h1.trans ((mul_le_mul_of_nonneg_left h2u
          (mul_nonneg hCQ2 (by positivity : 0 ≤ 2 * (1 + ux ^ 3)))).trans_eq (by ring))
      have hsum := (abs_add_le (bsTaylorL F x k₀) (bsTaylorQ F x k₀ + r2 k₀)).trans
        (add_le_add hL' hQr2')
      rw [← hΔeq] at hsum
      exact hsum.trans_eq (by dsimp [C_Δ]; ring)
    have hΔ2_pt : ∀ k₀ : Fin n → Fin n, (Δ k₀) ^ 2 ≤
        C_v * (1 + ux ^ 6) * (‖bootstrapMean x k₀ - xbar‖ ^ 2 +
          ‖bootstrapMean x k₀ - xbar‖ ^ 8) := fun k₀ ↦ by
      let u := ‖bootstrapMean x k₀ - xbar‖
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hΔ_pt k₀) 2
      rw [sq_abs, mul_pow, mul_pow] at h1
      have hux3 : (1 + ux ^ 3) ^ 2 ≤ 2 * (1 + ux ^ 6) := by
        nlinarith only [sq_nonneg (1 - ux ^ 3)]
      have hu14 : (u + u ^ 4) ^ 2 ≤ 2 * (u ^ 2 + u ^ 8) := by nlinarith only [sq_nonneg (u - u ^ 4)]
      calc (Δ k₀) ^ 2 ≤ C_Δ ^ 2 * (1 + ux ^ 3) ^ 2 * (u + u ^ 4) ^ 2 := h1
        _ ≤ C_Δ ^ 2 * (2 * (1 + ux ^ 6)) * (2 * (u ^ 2 + u ^ 8)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hux3 (sq_nonneg C_Δ)) hu14
              (sq_nonneg _) (by positivity)
        _ = C_v * (1 + ux ^ 6) * (u ^ 2 + u ^ 8) := by dsimp [C_v]; ring
    have hv2_nn : 0 ≤ bootstrapSingleExpect (fun k₀ ↦ (Δ k₀) ^ 2) := by
      rw [bootstrapSingleExpect_def]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [abs_of_nonneg hv2_nn]
    have hm := bootstrapSingleExpect_mono hΔ2_pt
    rw [bootstrapSingleExpect_const_mul, bootstrapSingleExpect_add] at hm
    exact hm.trans_eq (by simp only [bsNormMom_apply, xbar])
  exact ⟨hrF_pt, h2Lr2_pt, hQr2_sq_pt, he1_le, hv2_le⟩

end Papers.arxiv_2208_07996
