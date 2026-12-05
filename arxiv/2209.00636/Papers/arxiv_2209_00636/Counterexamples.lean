module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Dustin, Bertrand Clarke, "Testing for
   the Important Components of Posterior Predictive Variance", arXiv:2209.00636 (v1),
   https://arxiv.org/abs/2209.00636. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00636.StackingMixture
public import Papers.arxiv_2209_00636.BootstrapTesting
public import PaperLib.Probability.Distributions.GaussianQuadraticForm
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian

import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments

/-!
# Counterexamples for Section 3.2–3.3 Formulas and Two-Factor Predictive Mixture Example

Formalization of probability-measure and matrix counterexamples for four mathematical claims in
Sections 3.2 and 3.3 of Dean Dustin and Bertrand Clarke, *Testing for the Important Components of
Posterior Predictive Variance* (`arXiv:2209.00636v1`,
`siuro_article.tex`), together with an explicit two-factor
(`Fin 2 × Fin 3`) heteroscedastic Gaussian predictive mixture example, proved under standard Lean
axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2209_00636.counterexample_rankOneOuterProduct_uniform`,
  `Papers.arxiv_2209_00636.counterexample_rankOneOuterProduct_unequal`: rank-1 outer products
  `W_i W_iᵀ` and `S Sᵀ` vs. diagonal weight matrices in `\eqref{T2Q}`, `\eqref{T3Q}`,
  `\eqref{Quad_T2}`–`\eqref{Quad_T3}`, and Proposition 3.
* `Papers.arxiv_2209_00636.counterexample_cochrandist2_duplicateWeight`,
  `Papers.arxiv_2209_00636.counterexample_prop4_dependentGaussianBlocks`: duplicate outer `ξ_i`
  factor in `\eqref{Cochrandist2}` and dependent Gaussian blocks in Proposition 4.
* `Papers.arxiv_2209_00636.counterexample_extraterm_noncentralChiSquaredScaling`,
  `Papers.arxiv_2209_00636.counterexample_boxCumulant_missingExponent`,
  `Papers.arxiv_2209_00636.counterexample_satterthwaite_scaleAndEqualDof`: noncentral
  chi-squared scaling in `\eqref{extraterm}`, missing exponent in the Box cumulant formula (L885),
  and inverted Box–Satterthwaite scale `g` and equal-eigenvalue remark (L900–908).
* `Papers.arxiv_2209_00636.counterexample_secondStageBootstrap_resampleCentering`: `{0, 1}`
  collapse of resample-mean centering vs. interior `exactBootstrapASL` on `Fin 3` (Section 3.3).
* `Papers.arxiv_2209_00636.intendedDomain_twoFactor_witness`: non-uniform `Fin 2 × Fin 3`
  Gaussian predictive mixture with three strictly positive P-ANOVA variance components.

## Source correspondence

* `siuro_article.tex` L779–805, L958–988: Section 1 below.
* `siuro_article.tex` L841–854, L995–1010: Section 2 below.
* `siuro_article.tex` L858–908: Section 3 below.
* `siuro_article.tex` L1068–1080: Section 4 below.
* `siuro_article.tex` L580–685, L736–769: Section 5 below.

## Formalization Notes

In `arXiv:2209.00636v1`: (1) `\eqref{T2Q}`, `\eqref{T3Q}`, `\eqref{Quad_T2}`–`\eqref{Quad_T3}`, and
Proposition 3 write rank-1 outer products `W Wᵀ` (`(Wᵀ Y)²`) in place of `Matrix.diagonal` weight
matrices; (2) `\eqref{Cochrandist2}` multiplies by a duplicate `ξ_i` after absorbing `√ξ_i` into
`√ξ_i Yhat_i ~ N(0, Σ_i)`, and Proposition 4 omits cross-block independence when summing weighted
`χ²(1)` laws; (3) L859 writes `σ² χ²_1(μ²)` instead of `σ² χ²_1(μ² / σ²)`, L885 omits the power
`λ_j^i` in Box's cumulant formula, L900 writes `g = (1/2) Q_1^2 / Q_2` instead of `Q_2 / (2 Q_1)`,
and L907–908 states `h < r` for equal rather than unequal `λ_j`; (4) L1068–1075 centers each
second-stage resample by its own resample mean `z̄'_j - τ` instead of `z̄ - τ`.
-/

public section

namespace Papers.arxiv_2209_00636

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory RealInnerProductSpace

/-! ### 1. Rank-1 Outer Product `W Wᵀ` vs. Diagonal Weight Matrix -/

section CounterexampleRankOneOuterProduct

private lemma dotProduct_vecMulVec_mulVec {n : Type*} [Fintype n] (u y : n → ℝ) :
    y ⬝ᵥ (Matrix.vecMulVec u u *ᵥ y) = (∑ j, u j * y j) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
  have hrow : ∀ j, y j * ∑ k, u j * u k * y k = (u j * y j) * ∑ k, u k * y k := fun j ↦ by
    simp_rw [mul_assoc (u j), ← Finset.mul_sum]; ring
  simp_rw [hrow, ← Finset.sum_mul, sq]

private lemma dotProduct_diagonal_mulVec {n : Type*} [Fintype n] [DecidableEq n] (w y : n → ℝ) :
    y ⬝ᵥ (Matrix.diagonal w *ᵥ y) = ∑ j, w j * y j ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isProbDist_half_fin_two : IsProbDist (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
  isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

private lemma isProbDist_quarter_fin_two : IsProbDist (![1 / 4, 3 / 4] : Fin 2 → ℝ) :=
  isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

/-- **Counterexample 1a (`siuro_article.tex` L779–805, Proposition 3 `\label{pred_cochran}`)**:
under uniform weights `ξ = ![1 / 2, 1 / 2]`, `ω i = ![1 / 2, 1 / 2]`, and `κ (i, j) =
gaussianReal (μ i j) 1` with `μ = ![![-2, 0], ![0, 2]]`, both rank-1 forms vanish (`= 0`), whereas
the diagonal quadratic forms equal `1 > 0` and the posterior predictive variance is `3 ≠ 1`. -/
theorem counterexample_rankOneOuterProduct_uniform :
    let ξ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let ω : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 2]
    let μ : Fin 2 → Fin 2 → ℝ := ![![-2, 0], ![0, 2]]
    let κ : Fin 2 × Fin 2 → Measure ℝ := fun p ↦ gaussianReal (μ p.1 p.2) 1
    let S : Fin 2 → ℝ := fun i ↦ √(ξ i)
    let W : Fin 2 → Fin 2 → ℝ := fun i j ↦ √(ω i j)
    let yHat : Fin 2 → Fin 2 → ℝ := fun i j ↦ ∫ y, y ∂κ (i, j)
    let yBarI : Fin 2 → ℝ := fun i ↦ ∑ j, ω i j * yHat i j
    let yBar : ℝ := ∑ i, ξ i * yBarI i
    let Yhat : Fin 2 → Fin 2 → ℝ := fun i j ↦ yHat i j - yBarI i
    let barY : Fin 2 → ℝ := fun i ↦ yBarI i - yBar
    ∃ (hξ : IsProbDist ξ) (hω : ∀ i, IsProbDist (ω i)),
      (∀ i, 0 < ξ i) ∧ (∀ i j, 0 < ω i j) ∧
      (∀ p, IsProbabilityMeasure (κ p)) ∧ (∀ p, Var[id; κ p] = 1) ∧
      (∀ i, Yhat i ⬝ᵥ (Matrix.vecMulVec (W i) (W i) *ᵥ Yhat i) = 0) ∧
      barY ⬝ᵥ (Matrix.vecMulVec S S *ᵥ barY) = 0 ∧
      (∑ i, ξ i * (Yhat i ⬝ᵥ (Matrix.diagonal (ω i) *ᵥ Yhat i))) = 1 ∧
      barY ⬝ᵥ (Matrix.diagonal ξ *ᵥ barY) = 1 ∧ (∑ i, ξ i * (yBarI i - yBar) ^ 2) = 1 ∧
      Var[id; predictiveMixture (isProbDist_prod_mul hξ hω) κ] = 3 ∧
      Var[id; predictiveMixture (isProbDist_prod_mul hξ hω) κ] ≠
        (∑ i, ξ i * ∑ j, ω i j * Var[id; κ (i, j)]) +
          (∑ i, ξ i * (Yhat i ⬝ᵥ (Matrix.vecMulVec (W i) (W i) *ᵥ Yhat i))) +
          barY ⬝ᵥ (Matrix.vecMulVec S S *ᵥ barY) := by
  intro ξ ω μ κ S W yHat yBarI yBar Yhat barY
  have hξ : IsProbDist ξ := isProbDist_half_fin_two
  have hω : ∀ i, IsProbDist (ω i) := fun _ ↦ isProbDist_half_fin_two
  have hyHat : ∀ i j, yHat i j = μ i j := fun i j ↦ by simp [yHat, κ]
  have hyBarI0 : yBarI 0 = -1 := by simp [yBarI, hyHat, ω, μ, Fin.sum_univ_two]
  have hyBarI1 : yBarI 1 = 1 := by simp [yBarI, hyHat, ω, μ, Fin.sum_univ_two]
  have hyBar : yBar = 0 := by simp [yBar, hyBarI0, hyBarI1, ξ, Fin.sum_univ_two]
  have hW0 : ∀ i, Yhat i ⬝ᵥ (Matrix.vecMulVec (W i) (W i) *ᵥ Yhat i) = 0 := fun i ↦ by
    rw [dotProduct_vecMulVec_mulVec]
    fin_cases i <;> simp [Yhat, hyHat, hyBarI0, hyBarI1, W, ω, μ, Fin.sum_univ_two] <;> ring
  have hS0 : barY ⬝ᵥ (Matrix.vecMulVec S S *ᵥ barY) = 0 := by
    rw [dotProduct_vecMulVec_mulVec]; simp [barY, hyBarI0, hyBarI1, hyBar, S, ξ, Fin.sum_univ_two]
  have hVar : Var[id; predictiveMixture (isProbDist_prod_mul hξ hω) κ] = 3 := by
    have hdecomp := twoLevelPredVariance_sum hξ hω κ (fun _ ↦ memLp_id_gaussianReal 2)
    dsimp only at hdecomp; rw [hdecomp]; simp [κ, ξ, ω, μ, Fin.sum_univ_two]; norm_num
  have hRes : (∑ i, ξ i * ∑ j, ω i j * Var[id; κ (i, j)]) = 1 := by
    simp [κ, ξ, ω, Fin.sum_univ_two]; norm_num
  refine ⟨hξ, hω, fun i ↦ by fin_cases i <;> norm_num [ξ],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ω],
    fun _ ↦ inferInstance, fun _ ↦ by simp [κ], hW0, hS0, ?_, ?_, ?_, hVar, ?_⟩
  · simp_rw [dotProduct_diagonal_mulVec]
    simp [Yhat, hyHat, hyBarI0, hyBarI1, ξ, ω, μ, Fin.sum_univ_two]; norm_num
  · rw [dotProduct_diagonal_mulVec]; simp [barY, hyBarI0, hyBarI1, hyBar, ξ, Fin.sum_univ_two]
    norm_num
  · simp [hyBarI0, hyBarI1, hyBar, ξ, Fin.sum_univ_two]; norm_num
  · rw [hVar, hRes, Finset.sum_eq_zero fun i _ ↦ by rw [hW0 i, mul_zero], hS0]; norm_num

/-- **Counterexample 1b (`siuro_article.tex` L788–805, Proposition 3 `\label{pred_cochran}`)**:
under unequal weights `ξ = ![1 / 4, 3 / 4]`, `ω i = ![1 / 4, 3 / 4]`, and `μ = ![![-3, 1], ![1, 5]]`
(`yBarI = ![0, 4]`, `yBar = 3`), `(∑ i, √(ξ i) * (yBarI i - yBar)) ^ 2 = (√3 - 3) ^ 2 / 4 > 0`
disagrees with `∑ i, ξ i * (yBarI i - yBar) ^ 2 = 3` and with the predictive mixture variance. -/
theorem counterexample_rankOneOuterProduct_unequal :
    let ξ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let ω : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![1 / 4, 3 / 4]
    let μ : Fin 2 → Fin 2 → ℝ := ![![-3, 1], ![1, 5]]
    let κ : Fin 2 × Fin 2 → Measure ℝ := fun p ↦ gaussianReal (μ p.1 p.2) 1
    let S : Fin 2 → ℝ := fun i ↦ √(ξ i)
    let W : Fin 2 → Fin 2 → ℝ := fun i j ↦ √(ω i j)
    let yHat : Fin 2 → Fin 2 → ℝ := fun i j ↦ ∫ y, y ∂κ (i, j)
    let yBarI : Fin 2 → ℝ := fun i ↦ ∑ j, ω i j * yHat i j
    let yBar : ℝ := ∑ i, ξ i * yBarI i
    let Yhat : Fin 2 → Fin 2 → ℝ := fun i j ↦ yHat i j - yBarI i
    let barY : Fin 2 → ℝ := fun i ↦ yBarI i - yBar
    ∃ (hξ : IsProbDist ξ) (hω : ∀ i, IsProbDist (ω i)),
      (∀ i, 0 < ξ i) ∧ ξ 0 ≠ ξ 1 ∧ (∀ i j, 0 < ω i j) ∧ yBarI = ![0, 4] ∧ yBar = 3 ∧
      barY ⬝ᵥ (Matrix.vecMulVec S S *ᵥ barY) = (∑ i, √(ξ i) * (yBarI i - yBar)) ^ 2 ∧
      (∑ i, √(ξ i) * (yBarI i - yBar)) ^ 2 = (√3 - 3) ^ 2 / 4 ∧
      0 < barY ⬝ᵥ (Matrix.vecMulVec S S *ᵥ barY) ∧ (∑ i, ξ i * (yBarI i - yBar) ^ 2) = 3 ∧
      (∑ i, √(ξ i) * (yBarI i - yBar)) ^ 2 ≠ ∑ i, ξ i * (yBarI i - yBar) ^ 2 ∧
      Var[id; predictiveMixture (isProbDist_prod_mul hξ hω) κ] ≠
        (∑ i, ξ i * ∑ j, ω i j * Var[id; κ (i, j)]) +
          (∑ i, ξ i * (Yhat i ⬝ᵥ (Matrix.vecMulVec (W i) (W i) *ᵥ Yhat i))) +
          barY ⬝ᵥ (Matrix.vecMulVec S S *ᵥ barY) := by
  intro ξ ω μ κ S W yHat yBarI yBar Yhat barY
  have hξ : IsProbDist ξ := isProbDist_quarter_fin_two
  have hω : ∀ i, IsProbDist (ω i) := fun _ ↦ isProbDist_quarter_fin_two
  have hyHat : ∀ i j, yHat i j = μ i j := fun i j ↦ by simp [yHat, κ]
  have hyBarI : yBarI = ![0, 4] := by
    ext i; fin_cases i <;> simp [yBarI, hyHat, ω, μ, Fin.sum_univ_two] <;> norm_num
  have hyBar : yBar = 3 := by simp [yBar, hyBarI, ξ, Fin.sum_univ_two]
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_q1 : √(1 / 4 : ℝ) = 1 / 2 := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one, hsqrt4]
  have hsqrt_q3 : √(3 / 4 : ℝ) = √3 / 2 := by rw [Real.sqrt_div (by norm_num), hsqrt4]
  have hSform : barY ⬝ᵥ (Matrix.vecMulVec S S *ᵥ barY) = (∑ i, √(ξ i) * (yBarI i - yBar)) ^ 2 :=
    dotProduct_vecMulVec_mulVec S barY
  have hSval : (∑ i, √(ξ i) * (yBarI i - yBar)) ^ 2 = (√3 - 3) ^ 2 / 4 := by
    simp only [Fin.sum_univ_two, hyBarI, hyBar, ξ, Matrix.cons_val_zero, Matrix.cons_val_one,
      hsqrt_q1, hsqrt_q3]; ring
  have hrt3_pos : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hrt3_lt : √(3 : ℝ) < 3 := by
    have h9 : (3 : ℝ) = √(9 : ℝ) := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h9]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq_expand : (√(3 : ℝ) - 3) ^ 2 / 4 = 3 - 3 / 2 * √(3 : ℝ) := by
    have hsq3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (√(3 : ℝ) - 3) ^ 2 / 4 = (√(3 : ℝ) ^ 2 - 6 * √(3 : ℝ) + 9) / 4 := by ring
      _ = 3 - 3 / 2 * √(3 : ℝ) := by rw [hsq3]; ring
  have hT3 : (∑ i, ξ i * (yBarI i - yBar) ^ 2) = 3 := by
    simp [hyBarI, hyBar, ξ, Fin.sum_univ_two]; norm_num
  have hWval : ∀ i, Yhat i ⬝ᵥ (Matrix.vecMulVec (W i) (W i) *ᵥ Yhat i) = (√3 - 3) ^ 2 / 4 :=
    fun i ↦ by
      rw [dotProduct_vecMulVec_mulVec]
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Yhat, hyHat, hyBarI, W, ω, μ, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, hsqrt_q1, hsqrt_q3] <;> ring
  have hVar : Var[id; predictiveMixture (isProbDist_prod_mul hξ hω) κ] = 7 := by
    have hdecomp := twoLevelPredVariance_sum hξ hω κ (fun _ ↦ memLp_id_gaussianReal 2)
    dsimp only at hdecomp; rw [hdecomp]; simp [κ, ξ, ω, μ, Fin.sum_univ_two]; norm_num
  have hRes : (∑ i, ξ i * ∑ j, ω i j * Var[id; κ (i, j)]) = 1 := by
    simp [κ, ξ, ω, Fin.sum_univ_two]; norm_num
  refine ⟨hξ, hω, fun i ↦ by fin_cases i <;> norm_num [ξ], by norm_num [ξ],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ω],
    hyBarI, hyBar, hSform, hSval, ?_, hT3, by rw [hSval, hT3, hsq_expand]; linarith, ?_⟩
  · rw [hSform, hSval]; exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hrt3_lt.ne)) (by norm_num)
  · rw [hVar, hRes, hSform, hSval]
    simp only [hWval, ξ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hsq_expand]
    linarith

end CounterexampleRankOneOuterProduct

/-! ### 2. Duplicate Weight Factor in `\eqref{Cochrandist2}` and Dependent Blocks in Prop. 4 -/

section CounterexampleCochranDistAndProp4

private lemma stdGaussian_eq_multivariateGaussian_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    stdGaussian (EuclideanSpace ℝ ι) = multivariateGaussian 0 (1 : Matrix ι ι ℝ) := by
  rw [multivariateGaussian_zero_eq_map_stdGaussian_sqrt, CFC.sqrt_one]
  have hid : (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix ι ι ℝ) :
      EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = id := by ext x j; simp
  rw [hid, Measure.map_id]

/-- **Counterexample 2a (Duplicate outer `ξ_i` factor in `\eqref{Cochrandist2}`, L841–851)**: with
`ξ = ![1 / 4, 3 / 4]`, `ω₀ = ![1 / 2, 1 / 2]`, and `√(ξ 0) • Yhat₀ ~ multivariateGaussian 0 1` on
`Fin 2`, both `ξ 0 * ∑ j, ω₀ j * (Yhat₀ j) ^ 2` and `ξ 0 * ⟪Yhat₀, A₀ Yhat₀⟫` have expectation `1`,
whereas multiplying `weightedChiSquaredLaw` by `ξ 0` as on L847 gives expectation `1 / 4 ≠ 1`. -/
theorem counterexample_cochrandist2_duplicateWeight :
    let ξ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let ω₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let D₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ω₀
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec (fun j ↦ √(ω₀ j)) (fun j ↦ √(ω₀ j))
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 S₀
    let Yhat₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u ↦ (√(ξ 0))⁻¹ • u
    IsProbDist ξ ∧ IsProbDist ω₀ ∧ ∃ (hD₀ : D₀.IsHermitian) (hA₀ : A₀.IsHermitian),
      (∀ i, 0 < ξ i) ∧ (∀ j, 0 < ω₀ j) ∧ S₀.PosDef ∧
      HasLaw (fun u ↦ √(ξ 0) • Yhat₀ u) (multivariateGaussian 0 S₀) P ∧
      ∫ x, x ∂P.map (fun u ↦ ξ 0 * ∑ j, ω₀ j * (Yhat₀ u j) ^ 2) = 1 ∧
      ∫ x, x ∂(weightedChiSquaredLaw
        (Matrix.isHermitian_sqrt_mul_mul_sqrt S₀ hD₀).eigenvalues).map (ξ 0 * ·) = 1 / 4 ∧
      P.map (fun u ↦ ξ 0 * ∑ j, ω₀ j * (Yhat₀ u j) ^ 2) ≠
        (weightedChiSquaredLaw
          (Matrix.isHermitian_sqrt_mul_mul_sqrt S₀ hD₀).eigenvalues).map (ξ 0 * ·) ∧
      P.map (fun u ↦ ξ 0 * ⟪Yhat₀ u, A₀.toEuclideanLin (Yhat₀ u)⟫) ≠
        (weightedChiSquaredLaw
          (Matrix.isHermitian_sqrt_mul_mul_sqrt S₀ hA₀).eigenvalues).map (ξ 0 * ·) := by
  intro ξ ω₀ D₀ A₀ S₀ P Yhat₀
  have hD₀ : D₀.IsHermitian := Matrix.isHermitian_diagonal ω₀
  have hA₀ : A₀.IsHermitian := by ext i j; simp [A₀, Matrix.vecMulVec_apply, mul_comm]
  have hS₀ : S₀.PosDef := Matrix.PosDef.one
  have hrt_ne : √(ξ 0) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num [ξ])).ne'
  have hscale : (fun u ↦ √(ξ 0) • Yhat₀ u) = id := by
    ext u j; simp [Yhat₀, smul_smul, mul_inv_cancel₀ hrt_ne]
  have hsq_xi : ξ 0 * ((√(ξ 0))⁻¹) ^ 2 = 1 := by
    have hsq : √(ξ 0) ^ 2 = ξ 0 := Real.sq_sqrt (by norm_num [ξ])
    field_simp [hrt_ne]; linarith
  have hfunD : (fun u : EuclideanSpace ℝ (Fin 2) ↦ ξ 0 * ∑ j, ω₀ j * (Yhat₀ u j) ^ 2) =
      fun u ↦ ⟪u, D₀.toEuclideanLin u⟫ := by
    ext u
    have hinner : ⟪u, D₀.toEuclideanLin u⟫ = ∑ j : Fin 2, ω₀ j * (u j) ^ 2 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, D₀, Matrix.mulVec_diagonal, Fin.sum_univ_two]
      ring
    rw [hinner, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ξ 0 * (ω₀ j * (((√(ξ 0))⁻¹) * u j) ^ 2) = ω₀ j * (u j) ^ 2
    calc ξ 0 * (ω₀ j * (((√(ξ 0))⁻¹) * u j) ^ 2)
        = (ξ 0 * ((√(ξ 0))⁻¹) ^ 2) * (ω₀ j * (u j) ^ 2) := by ring
      _ = ω₀ j * (u j) ^ 2 := by rw [hsq_xi, one_mul]
  have hfunA : (fun u : EuclideanSpace ℝ (Fin 2) ↦ ξ 0 * ⟪Yhat₀ u, A₀.toEuclideanLin (Yhat₀ u)⟫) =
      fun u ↦ ⟪u, A₀.toEuclideanLin u⟫ := by
    ext u; simp only [Yhat₀, map_smul, real_inner_smul_left, real_inner_smul_right]
    calc ξ 0 * ((√(ξ 0))⁻¹ * ((√(ξ 0))⁻¹ * ⟪u, A₀.toEuclideanLin u⟫))
        = (ξ 0 * ((√(ξ 0))⁻¹) ^ 2) * ⟪u, A₀.toEuclideanLin u⟫ := by ring
      _ = ⟪u, A₀.toEuclideanLin u⟫ := by rw [hsq_xi, one_mul]
  have htrD : D₀.trace = 1 := by simp [D₀, ω₀, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  have htrA : A₀.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, A₀, Matrix.vecMulVec_apply, Fin.sum_univ_two, ω₀,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← sq]
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hint_pair : ∀ {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian), M.trace = 1 →
      ∫ x, x ∂P.map (fun u ↦ ⟪u, M.toEuclideanLin u⟫) = 1 ∧
      ∫ x, x ∂(weightedChiSquaredLaw
        (Matrix.isHermitian_sqrt_mul_mul_sqrt S₀ hM).eigenvalues).map (ξ 0 * ·) = 1 / 4 := by
    intro M hM htr
    have heig : (∑ j, (Matrix.isHermitian_sqrt_mul_mul_sqrt S₀ hM).eigenvalues j) = 1 := by
      simpa [S₀, htr] using sum_eigenvalues_pow_sqrt_mul_mul_sqrt_eq_trace_pow hS₀.posSemidef hM 1
    refine ⟨?_, ?_⟩
    · rw [map_inner_toEuclideanLin_multivariateGaussian_zero S₀ hM,
        integral_id_weightedChiSquaredLaw, heig]
    · rw [integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop), integral_const_mul,
        integral_id_weightedChiSquaredLaw, heig]; norm_num [ξ]
  obtain ⟨hintD, hintD_dup⟩ := hint_pair hD₀ htrD
  obtain ⟨hintA, hintA_dup⟩ := hint_pair hA₀ htrA
  rw [← hfunD] at hintD; rw [← hfunA] at hintA
  refine ⟨isProbDist_quarter_fin_two, isProbDist_half_fin_two, hD₀, hA₀,
    fun i ↦ by fin_cases i <;> norm_num [ξ], fun j ↦ by fin_cases j <;> norm_num [ω₀], hS₀,
    by rw [hscale]; exact ⟨aemeasurable_id, Measure.map_id⟩, hintD, hintD_dup,
    fun heq ↦ by have hc := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) heq; linarith,
    fun heq ↦ by have hc := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) heq; linarith⟩

/-- **Counterexample 2b (Dependent Gaussian blocks in Proposition 4 `\label{weight_chi_sq_prop}`,
L995–1010)**: under `P = stdGaussian (EuclideanSpace ℝ (Fin 2))`, `Y₁ = id` and `Y₂ = id` each
satisfy `HasLaw Y_k (multivariateGaussian 0 1) P` with `w = ![1 / 2, 1 / 2]`, yet the sum of their
two quadratic forms has variance `4` whereas the independent sum of weighted `χ²(1)` laws with
their marginal eigenvalues has variance `2 ≠ 4`, so their distributions are unequal. -/
theorem counterexample_prop4_dependentGaussianBlocks :
    let P : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal w
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Y₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let Y₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let Qsum : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ ⟪Y₁ x, D.toEuclideanLin (Y₁ x)⟫ + ⟪Y₂ x, D.toEuclideanLin (Y₂ x)⟫
    IsProbDist w ∧ ∃ hD : D.IsHermitian,
      let lam : Fin 2 → ℝ := (Matrix.isHermitian_sqrt_mul_mul_sqrt S₀ hD).eigenvalues
      (∀ j, 0 < w j) ∧ S₀.PosDef ∧
      HasLaw Y₁ (multivariateGaussian 0 S₀) P ∧ HasLaw Y₂ (multivariateGaussian 0 S₀) P ∧
      HasLaw (fun x ↦ ⟪Y₁ x, D.toEuclideanLin (Y₁ x)⟫) (weightedChiSquaredLaw lam) P ∧
      HasLaw (fun x ↦ ⟪Y₂ x, D.toEuclideanLin (Y₂ x)⟫) (weightedChiSquaredLaw lam) P ∧
      variance Qsum P = 4 ∧
      variance id ((Measure.pi fun _ : Fin 2 ↦ weightedChiSquaredLaw lam).map
        (fun y ↦ ∑ b, y b)) = 2 ∧
      P.map Qsum ≠ (Measure.pi fun _ : Fin 2 ↦ weightedChiSquaredLaw lam).map
        (fun y ↦ ∑ b, y b) := by
  intro P w D S₀ Y₁ Y₂ Qsum
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal w
  have hS₀ : S₀.PosDef := Matrix.PosDef.one
  have hPeq : P = multivariateGaussian 0 S₀ := stdGaussian_eq_multivariateGaussian_zero_one
  have hlaw1 : HasLaw Y₁ (multivariateGaussian 0 S₀) P :=
    ⟨aemeasurable_id, Measure.map_id.trans hPeq⟩
  let lam : Fin 2 → ℝ := (Matrix.isHermitian_sqrt_mul_mul_sqrt S₀ hD).eigenvalues
  have htwoD : (2 : ℝ) • D = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, w]
  have hQeq : Qsum = fun x ↦ ⟪x, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x⟫ := by
    ext x; rw [← htwoD]; simp [Qsum, Y₁, Y₂, map_smul, real_inner_smul_right, two_mul]
  have hvarQ : variance Qsum P = 4 := by
    rw [hQeq, hPeq,
      variance_inner_toEuclideanLin_multivariateGaussian_zero hS₀.posSemidef Matrix.isHermitian_one]
    simp [S₀, Matrix.trace]; norm_num
  have hvarIndep : variance id ((Measure.pi fun _ : Fin 2 ↦ weightedChiSquaredLaw lam).map
      (fun y ↦ ∑ b, y b)) = 2 := by
    rw [map_sum_pi_weightedChiSquaredLaw, variance_id_weightedChiSquaredLaw, Fintype.sum_sigma]
    have htr := sum_eigenvalues_pow_sqrt_mul_mul_sqrt_eq_trace_pow hS₀.posSemidef hD 2
    simp only [lam, htr, S₀, Matrix.mul_one, D, Matrix.diagonal_pow, Matrix.trace_diagonal,
      Fin.sum_univ_two, Pi.pow_apply, w, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  refine ⟨isProbDist_half_fin_two, hD, fun j ↦ by fin_cases j <;> norm_num [w], hS₀, hlaw1, hlaw1,
    hlaw1.inner_toEuclideanLin_multivariateGaussian_zero hD,
    hlaw1.inner_toEuclideanLin_multivariateGaussian_zero hD, hvarQ, hvarIndep, fun heq ↦ ?_⟩
  have hmap_var : variance id (P.map Qsum) = 4 := by
    rw [variance_id_map (by rw [hQeq]; exact Measurable.aemeasurable (by fun_prop)), hvarQ]
  have hcongr := congrArg (variance id) heq; linarith

end CounterexampleCochranDistAndProp4

/-! ### 3. `\eqref{extraterm}`, Box Cumulants, and Box–Satterthwaite Parameters (L858–908) -/

section CounterexampleExtratermAndBoxSatterthwaite

/-- **Counterexample 3a (`\eqref{extraterm}` noncentral chi-squared scaling, L858–862)**: for
`μ = 1` and `σ = 2` (`X ~ gaussianReal 1 4`), `(gaussianReal 1 4).map (· ^ 2)` equals
`(noncentralChiSquaredMeasure 1 (1 / 4)).map (4 * ·)` with expectation `5`, whereas
`(noncentralChiSquaredMeasure 1 1).map (4 * ·)` (`σ² χ²_1(μ²)` on L859) has expectation `8 ≠ 5`. -/
theorem counterexample_extraterm_noncentralChiSquaredScaling :
    ∫ y, y ∂(gaussianReal 1 4).map (fun x : ℝ ↦ x ^ 2) = 5 ∧
      (gaussianReal 1 4).map (fun x : ℝ ↦ x ^ 2) =
        (noncentralChiSquaredMeasure 1 (1 / 4 : ℝ≥0)).map (4 * ·) ∧
      ∫ y, y ∂(noncentralChiSquaredMeasure 1 1).map (4 * ·) = 8 ∧
      (gaussianReal 1 4).map (fun x : ℝ ↦ x ^ 2) ≠
        (noncentralChiSquaredMeasure 1 1).map (4 * ·) := by
  have hgauss_scale : gaussianReal 1 4 = (gaussianReal (1 / 2) 1).map ((2 : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul]; congr 1; · norm_num
    ext; norm_num
  have hnorm_half : ‖(1 / 2 : ℝ)‖₊ ^ 2 = (1 / 4 : ℝ≥0) := by ext; simp; norm_num
  have hrepaired : (gaussianReal 1 4).map (fun x : ℝ ↦ x ^ 2) =
      (noncentralChiSquaredMeasure 1 (1 / 4 : ℝ≥0)).map (4 * ·) := by
    rw [hgauss_scale, Measure.map_map (by fun_prop) (by fun_prop), ← hnorm_half,
      ← gaussianReal_map_sq_noncentral (1 / 2 : ℝ), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext z; simp only [Function.comp_apply]; ring
  have hint_true : ∫ y, y ∂(gaussianReal 1 4).map (fun x : ℝ ↦ x ^ 2) = 5 := by
    rw [hrepaired, integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop),
      integral_const_mul, integral_id_noncentralChiSquaredMeasure zero_le_one]; norm_num
  have hint_lit : ∫ y, y ∂(noncentralChiSquaredMeasure 1 1).map (4 * ·) = 8 := by
    rw [integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop), integral_const_mul,
      integral_id_noncentralChiSquaredMeasure zero_le_one]; norm_num
  exact ⟨hint_true, hrepaired, hint_lit, fun heq ↦ by
    have hc := congrArg (fun ν : Measure ℝ ↦ ∫ y, y ∂ν) heq; linarith⟩

/-- **Counterexample 3b (Missing power `i` in Box cumulant formula, L885)**: at order `i = 2`, on
both `Fin 1` with `λ₁ = ![3]` and `Fin 2` with `λ₂ = ![1, 3]` (realized by `multivariateGaussian 0
(Matrix.diagonal λ)` and identity quadratic form), the second cumulant is `18` (resp. `20`) rather
than `2 ^ (2 - 1) * (2 - 1)! * ∑ j, λ j = 6` (resp. `8`). -/
theorem counterexample_boxCumulant_missingExponent :
    let lam₁ : Fin 1 → ℝ := ![3]
    let lam₂ : Fin 2 → ℝ := ![1, 3]
    (Matrix.diagonal lam₁).PosDef ∧ (Matrix.diagonal lam₂).PosDef ∧
      cumulant (fun x ↦ ⟪x, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x⟫) 2
        (multivariateGaussian 0 (Matrix.diagonal lam₁)) = 18 ∧
      cumulant id 2 (weightedChiSquaredLaw lam₁) = 18 ∧
      2 ^ (2 - 1) * (Nat.factorial (2 - 1) : ℝ) * (∑ j, lam₁ j) = 6 ∧
      cumulant id 2 (weightedChiSquaredLaw lam₁) ≠
        2 ^ (2 - 1) * (Nat.factorial (2 - 1) : ℝ) * (∑ j, lam₁ j) ∧
      cumulant (fun x ↦ ⟪x, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x⟫) 2
        (multivariateGaussian 0 (Matrix.diagonal lam₂)) = 20 ∧
      cumulant id 2 (weightedChiSquaredLaw lam₂) = 20 ∧
      2 ^ (2 - 1) * (Nat.factorial (2 - 1) : ℝ) * (∑ j, lam₂ j) = 8 ∧
      cumulant id 2 (weightedChiSquaredLaw lam₂) ≠
        2 ^ (2 - 1) * (Nat.factorial (2 - 1) : ℝ) * (∑ j, lam₂ j) := by
  intro lam₁ lam₂
  have hS₁ : (Matrix.diagonal lam₁).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by fin_cases i; norm_num [lam₁]
  have hS₂ : (Matrix.diagonal lam₂).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num [lam₂]
  have hmvn₁ : cumulant (fun x ↦ ⟪x, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x⟫) 2
      (multivariateGaussian 0 (Matrix.diagonal lam₁)) = 18 := by
    rw [cumulant_inner_toEuclideanLin_multivariateGaussian_zero_eq_trace hS₁.posSemidef
      Matrix.isHermitian_one (by decide)]
    simp [lam₁, Matrix.diagonal_pow, Matrix.trace_diagonal]; norm_num
  have hlaw₁ : cumulant id 2 (weightedChiSquaredLaw lam₁) = 18 := by
    rw [cumulant_id_weightedChiSquaredLaw lam₁ (by decide)]; simp [lam₁]; norm_num
  have hlit₁ : 2 ^ (2 - 1) * (Nat.factorial (2 - 1) : ℝ) * (∑ j, lam₁ j) = 6 := by
    simp [lam₁]; norm_num
  have hmvn₂ : cumulant (fun x ↦ ⟪x, (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x⟫) 2
      (multivariateGaussian 0 (Matrix.diagonal lam₂)) = 20 := by
    rw [cumulant_inner_toEuclideanLin_multivariateGaussian_zero_eq_trace hS₂.posSemidef
      Matrix.isHermitian_one (by decide)]
    simp [lam₂, Matrix.diagonal_pow, Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
  have hlaw₂ : cumulant id 2 (weightedChiSquaredLaw lam₂) = 20 :=
    satterthwaite_fin_two_witness.2.2.2
  have hlit₂ : 2 ^ (2 - 1) * (Nat.factorial (2 - 1) : ℝ) * (∑ j, lam₂ j) = 8 := by
    simp [lam₂, Fin.sum_univ_two]; norm_num
  exact ⟨hS₁, hS₂, hmvn₁, hlaw₁, hlit₁, by linarith, hmvn₂, hlaw₂, hlit₂, by linarith⟩

/-- **Counterexample 3c (Inverted Box–Satterthwaite scale `g` on L900 and equal-eigenvalue remark on
L907–908)**: for `lamEq = ![2, 2]` on `Fin 2` (`Q₁ = 4`, `Q₂ = 16`),
`satterthwaiteScale lamEq = 2 = Q₂ / (2 * Q₁)` while `(1 / 2) * Q₁ ^ 2 / Q₂ = 1 / 2 ≠ 2` yields
mean `1 ≠ 4`, and `satterthwaiteDof lamEq = 2 = Fintype.card (Fin 2)` achieves exact cardinality
equality when all `λ_j` are equal whereas unequal `lamNe = ![1, 3]` has `satterthwaiteDof = 8 / 5 <
2`. -/
theorem counterexample_satterthwaite_scaleAndEqualDof :
    let lamEq : Fin 2 → ℝ := ![2, 2]
    let lamNe : Fin 2 → ℝ := ![1, 3]
    let Q₁ : ℝ := cumulant id 1 (weightedChiSquaredLaw lamEq)
    let Q₂ : ℝ := cumulant id 2 (weightedChiSquaredLaw lamEq)
    let gLit : ℝ := (1 / 2 : ℝ) * Q₁ ^ 2 / Q₂
    Q₁ = 4 ∧ Q₂ = 16 ∧ satterthwaiteScale lamEq = 2 ∧ satterthwaiteScale lamEq = Q₂ / (2 * Q₁) ∧
      gLit = 1 / 2 ∧ gLit ≠ satterthwaiteScale lamEq ∧
      ∫ x, x ∂weightedChiSquaredLaw lamEq = 4 ∧
      ∫ x, x ∂(chiSquaredMeasure (satterthwaiteDof lamEq)).map (gLit * ·) = 1 ∧
      (chiSquaredMeasure (satterthwaiteDof lamEq)).map (gLit * ·) ≠ weightedChiSquaredLaw lamEq ∧
      (chiSquaredMeasure (satterthwaiteDof lamEq)).map (satterthwaiteScale lamEq * ·) =
        weightedChiSquaredLaw lamEq ∧
      satterthwaiteDof lamEq = (Fintype.card (Fin 2) : ℝ) ∧
      satterthwaiteDof lamNe = 8 / 5 ∧ satterthwaiteDof lamNe < (Fintype.card (Fin 2) : ℝ) := by
  intro lamEq lamNe Q₁ Q₂ gLit
  have hconst : lamEq = fun _ : Fin 2 ↦ (2 : ℝ) := by ext j; fin_cases j <;> rfl
  have hQ₁ : Q₁ = 4 := by
    rw [show Q₁ = cumulant id 1 (weightedChiSquaredLaw lamEq) from rfl,
      cumulant_id_weightedChiSquaredLaw lamEq le_rfl]; simp [lamEq, Fin.sum_univ_two]; norm_num
  have hQ₂ : Q₂ = 16 := by
    rw [show Q₂ = cumulant id 2 (weightedChiSquaredLaw lamEq) from rfl,
      cumulant_id_weightedChiSquaredLaw lamEq (by decide)]; simp [lamEq, Fin.sum_univ_two]; norm_num
  have hScale : satterthwaiteScale lamEq = 2 := by rw [hconst, satterthwaiteScale_const]
  have hDof : satterthwaiteDof lamEq = (Fintype.card (Fin 2) : ℝ) := by
    rw [hconst, satterthwaiteDof_const (by norm_num)]
  have hgLit : gLit = 1 / 2 := by simp only [gLit, hQ₁, hQ₂]; norm_num
  have hint_exact : ∫ x, x ∂weightedChiSquaredLaw lamEq = 4 := by
    rw [integral_id_weightedChiSquaredLaw]; simp [lamEq, Fin.sum_univ_two]; norm_num
  have hint_lit : ∫ x, x ∂(chiSquaredMeasure (satterthwaiteDof lamEq)).map (gLit * ·) = 1 := by
    rw [integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop), integral_const_mul,
      integral_id_chiSquaredMeasure (satterthwaiteDof_nonneg lamEq), hgLit, hDof]; norm_num
  have hexact_law :
      (chiSquaredMeasure (satterthwaiteDof lamEq)).map (satterthwaiteScale lamEq * ·) =
        weightedChiSquaredLaw lamEq := by
    rw [hDof, hScale, hconst, weightedChiSquaredLaw_const]
  exact ⟨hQ₁, hQ₂, hScale, by rw [hScale, hQ₁, hQ₂]; norm_num, hgLit, by linarith, hint_exact,
    hint_lit, fun heq ↦ by have hc := congrArg (fun ν : Measure ℝ ↦ ∫ x, x ∂ν) heq; linarith,
    hexact_law, hDof, satterthwaite_fin_two_witness.2.1, satterthwaite_fin_two_witness.2.2.1⟩

end CounterexampleExtratermAndBoxSatterthwaite

/-! ### 4. Second-Stage Bootstrap Centering by Resample Mean (`siuro_article.tex` L1068–1080) -/

section CounterexampleSecondStageBootstrap

/-- **Counterexample 4 (Second-stage bootstrap centering by resample mean, L1068–1080)**: on
`z = ![0, 1 / 2, 1] : Fin 3 → ℝ` (`0 < sampleStdErr z`) at `τ = 1 / 4 > 0`, even on non-degenerate
resamples `0 < sampleStdErr z'`, `literalBootstrapTStat z' τ = 0` and `estimatedASL` collapses to
`{0, 1}` (equaling `1` at `bootstrapTStat z τ`), whereas under `repairedBootstrapTStat` on
`bootstrapSampleLaw (Fin 3) z` conditioned on `{z' | 0 < sampleStdErr z'}`, the null-shifted mean
has expectation `τ = 1 / 4` and non-degenerate support resamples straddle `bootstrapTStat z τ`,
giving `0 < exactBootstrapASL (Fin 3) z τ < 1`. -/
theorem counterexample_secondStageBootstrap_resampleCentering :
    let z : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let τ : ℝ := 1 / 4
    2 ≤ Fintype.card (Fin 3) ∧ (∀ b, z b ∈ Set.Icc (0 : ℝ) 1) ∧ 0 < sampleStdErr z ∧ 0 < τ ∧
      (∀ z' : Fin 3 → ℝ, 0 < sampleStdErr z' →
        0 < sampleStdErr (literalShiftedResample z' τ) ∧ literalBootstrapTStat z' τ = 0) ∧
      (∀ (J : ℕ) [NeZero J] (z' : Fin J → Fin 3 → ℝ) (tObs : ℝ),
        (∀ j, 0 < sampleStdErr (z' j)) →
        estimatedASL (fun j ↦ literalBootstrapTStat (z' j) τ) tObs ∈ ({0, 1} : Set ℝ)) ∧
      (∀ (J : ℕ) [NeZero J] (z' : Fin J → Fin 3 → ℝ),
        (∀ j, 0 < sampleStdErr (z' j)) →
        estimatedASL (fun j ↦ literalBootstrapTStat (z' j) τ) (bootstrapTStat z τ) = 1) ∧
      ∫ z', sampleMean (nullShiftedResample z z' τ) ∂bootstrapSampleLaw (Fin 3) z = τ ∧
      (∃ z'₁ z'₂ : Fin 3 → ℝ,
        0 < ((bootstrapSampleLaw (Fin 3) z)[|{z' | 0 < sampleStdErr z'}]).real {z'₁} ∧
        0 < ((bootstrapSampleLaw (Fin 3) z)[|{z' | 0 < sampleStdErr z'}]).real {z'₂} ∧
        0 < sampleStdErr z'₁ ∧ 0 < sampleStdErr z'₂ ∧
        repairedBootstrapTStat z z'₁ τ ≤ bootstrapTStat z τ ∧
        bootstrapTStat z τ < repairedBootstrapTStat z z'₂ τ) ∧
      0 < exactBootstrapASL (Fin 3) z τ ∧ exactBootstrapASL (Fin 3) z τ < 1 := by
  intro z τ
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  have hz_Icc : ∀ b, z b ∈ Set.Icc (0 : ℝ) 1 := fun b ↦ by fin_cases b <;> simp [z]; norm_num
  have hz_mean : sampleMean z = 1 / 2 := by simp [z, sampleMean_apply, Fin.sum_univ_three]; norm_num
  have hz_se : 0 < sampleStdErr z := (sampleStdErr_pos_iff hcard z).mpr ⟨0, 2, by norm_num [z]⟩
  have hsqrt36 : √(36 : ℝ) = 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ht_pos : 0 < bootstrapTStat z τ := by
    rw [bootstrapTStat_def, hz_mean]; exact div_pos (by norm_num [τ]) hz_se
  have ht_lt_two : bootstrapTStat z τ < 2 := by
    have hz_dev : sampleSumSqDev z = 1 / 2 := by
      rw [sampleSumSqDev_apply, hz_mean]; simp [z, Fin.sum_univ_three]; norm_num
    have hz_se_gt : 1 / 8 < sampleStdErr z := by
      rw [sampleStdErr_def, hz_dev, show (Fintype.card (Fin 3) : ℝ) = 3 by norm_num,
        show (1 / 8 : ℝ) = √((1 / 8 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [bootstrapTStat_def, hz_mean, div_lt_iff₀ hz_se]; linarith [show τ = 1 / 4 from rfl]
  let k₁ : Fin 3 → Fin 3 := ![0, 0, 1]
  let k₂ : Fin 3 → Fin 3 := ![1, 2, 2]
  let z'₁ : Fin 3 → ℝ := fun i ↦ z (k₁ i)
  let z'₂ : Fin 3 → ℝ := fun i ↦ z (k₂ i)
  have hm₁ : sampleMean z'₁ = 1 / 6 := by
    simp [z'₁, k₁, z, sampleMean_apply, Fin.sum_univ_three]; norm_num
  have hse₁ : sampleStdErr z'₁ = 1 / 6 := by
    simp only [sampleStdErr_def, sampleSumSqDev_apply, hm₁, z'₁, k₁, z, Fintype.card_fin,
      Nat.cast_ofNat, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]; norm_num [hsqrt36]
  have ht₁ : repairedBootstrapTStat z z'₁ τ = -2 := by
    rw [repairedBootstrapTStat_eq, hm₁, hz_mean, hse₁]; norm_num
  have hm₂ : sampleMean z'₂ = 5 / 6 := by
    simp [z'₂, k₂, z, sampleMean_apply, Fin.sum_univ_three]; norm_num
  have hse₂ : sampleStdErr z'₂ = 1 / 6 := by
    simp only [sampleStdErr_def, sampleSumSqDev_apply, hm₂, z'₂, k₂, z, Fintype.card_fin,
      Nat.cast_ofNat, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]; norm_num [hsqrt36]
  have ht₂ : repairedBootstrapTStat z z'₂ τ = 2 := by
    rw [repairedBootstrapTStat_eq, hm₂, hz_mean, hse₂]; norm_num
  have hsupp_raw : ∀ k₀ : Fin 3 → Fin 3,
      0 < (bootstrapSampleLaw (Fin 3) z).real {fun i ↦ z (k₀ i)} := fun k₀ ↦ by
    classical
    let s : Set (Fin 3 → ℝ) := {fun i ↦ z (k₀ i)}
    have hs : MeasurableSet s := measurableSet_singleton _
    rw [← integral_indicator_one hs,
      integral_bootstrapSampleLaw (F := s.indicator (1 : (Fin 3 → ℝ) → ℝ))
        (stronglyMeasurable_const.indicator hs) z, smul_eq_mul]
    refine mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one ?_)
    have hle := Finset.single_le_sum (f := fun k : Fin 3 → Fin 3 ↦
        s.indicator (1 : (Fin 3 → ℝ) → ℝ) (fun i ↦ z (k i)))
      (fun k _ ↦ by simp only [Set.indicator_apply, Pi.one_apply]; split_ifs <;> norm_num)
      (Finset.mem_univ k₀)
    simpa [s] using hle
  have hsupp : ∀ k₀ : Fin 3 → Fin 3, 0 < sampleStdErr (fun i ↦ z (k₀ i)) →
      0 < ((bootstrapSampleLaw (Fin 3) z)[|{z' | 0 < sampleStdErr z'}]).real
        {fun i ↦ z (k₀ i)} := fun k₀ hk₀ ↦ by
    let A : Set (Fin 3 → ℝ) := {z' | 0 < sampleStdErr z'}
    have hinter : A ∩ {fun i ↦ z (k₀ i)} = {fun i ↦ z (k₀ i)} :=
      Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hk₀)
    rw [measureReal_def, ProbabilityTheory.cond_apply' (measurableSet_singleton _) _, hinter,
      ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div, ← measureReal_def, ← measureReal_def]
    exact div_pos (hsupp_raw k₀) (bootstrapSampleLaw_real_pos_sampleStdErr (Fin 3) hcard hz_se)
  have hden_pos := sum_sampleStdErr_pos_pos (Fin 3) hcard hz_se
  have hasl_pos : 0 < exactBootstrapASL (Fin 3) z τ := by
    rw [exactBootstrapASL_eq_sum_div (Fin 3) hcard hz_se τ]
    refine div_pos (lt_of_lt_of_le zero_lt_one ?_) hden_pos
    have hk₁_cond : 0 < sampleStdErr z'₁ ∧ repairedBootstrapTStat z z'₁ τ ≤ bootstrapTStat z τ :=
      ⟨by linarith, by linarith⟩
    have hle := Finset.single_le_sum (f := fun k : Fin 3 → Fin 3 ↦
        if 0 < sampleStdErr (fun i ↦ z (k i)) ∧
            repairedBootstrapTStat z (fun i ↦ z (k i)) τ ≤ bootstrapTStat z τ
          then (1 : ℝ) else 0)
      (fun k _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ k₁)
    simpa [z'₁, hk₁_cond] using hle
  have hasl_lt_one : exactBootstrapASL (Fin 3) z τ < 1 := by
    rw [exactBootstrapASL_eq_sum_div (Fin 3) hcard hz_se τ, div_lt_one hden_pos]
    have hk₂_pos : 0 < sampleStdErr z'₂ := by linarith
    have hk₂_not_le : ¬ repairedBootstrapTStat z z'₂ τ ≤ bootstrapTStat z τ := by linarith
    exact Finset.sum_lt_sum
      (fun k _ ↦ by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd h1.1 h2
        · exact zero_le_one
        · exact le_rfl)
      ⟨k₂, Finset.mem_univ k₂, by simp [z'₂, hk₂_pos, hk₂_not_le]⟩
  exact ⟨hcard, hz_Icc, hz_se, by norm_num [τ],
    fun z' hz' ↦ ⟨by simpa using hz', literalBootstrapTStat_eq_zero z' τ⟩,
    fun J _ z' tObs _ ↦ by rw [estimatedASL_literalBootstrapTStat]; split_ifs <;> simp,
    fun J _ z' _ ↦ by rw [estimatedASL_literalBootstrapTStat]; simp [ht_pos.le],
    integral_sampleMean_nullShiftedResample_bootstrapSampleLaw (Fin 3) z τ,
    ⟨z'₁, z'₂, hsupp k₁ (by linarith), hsupp k₂ (by linarith), by linarith, by linarith,
      by linarith, by linarith⟩,
    hasl_pos, hasl_lt_one⟩

end CounterexampleSecondStageBootstrap

/-! ### 5. Two-Factor Heteroscedastic Gaussian Predictive Mixture on `Fin 2 × Fin 3` -/

section IntendedDomainWitness

/-- **Two-factor predictive mixture example (`intendedDomain_twoFactor_witness`)**: a two-factor
(`K = 2`) predictive mixture on `Fin 2 × Fin 3` with strictly positive non-uniform weights
`ξ = ![1 / 3, 2 / 3]` and `ω`, six pairwise distinct normal predictive means `μ i j`, and strictly
positive heteroscedastic variances `v i j`, for which all three P-ANOVA variance components
(`T₁ = 23 / 9`, `T₂ = 25 / 3`, `T₃ = 2`) are strictly positive, sum to
`Var[id; predictiveMixture (isProbDist_prod_mul hξ hω) κ] = 116 / 9 > 0`, and yield strictly
interior proportions in `(0, 1)` summing to `1`. -/
theorem intendedDomain_twoFactor_witness :
    let ξ : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let ω : Fin 2 → Fin 3 → ℝ := ![![1 / 6, 1 / 3, 1 / 2], ![1 / 2, 1 / 3, 1 / 6]]
    let μ : Fin 2 → Fin 3 → ℝ := ![![0, 3, 6], ![4, 9, 12]]
    let v : Fin 2 → Fin 3 → ℝ≥0 := ![![1, 2, 3], ![2, 3, 4]]
    let κ : Fin 2 × Fin 3 → Measure ℝ := fun p ↦ gaussianReal (μ p.1 p.2) (v p.1 p.2)
    ∃ (hξ : IsProbDist ξ) (hω : ∀ i, IsProbDist (ω i)),
      (∀ i, 0 < ξ i) ∧ ξ 0 ≠ ξ 1 ∧ (∀ i j, 0 < ω i j) ∧ (∀ i j, 0 < v i j) ∧
      Function.Injective (fun p : Fin 2 × Fin 3 ↦ μ p.1 p.2) ∧
      (∀ p, IsProbabilityMeasure (κ p)) ∧ (∀ p, MemLp (id : ℝ → ℝ) 2 (κ p)) ∧
      let yHat : Fin 2 → Fin 3 → ℝ := fun i j ↦ ∫ y, y ∂κ (i, j)
      let yBarI : Fin 2 → ℝ := fun i ↦ ∑ j, ω i j * yHat i j
      let yBar : ℝ := ∑ i, ξ i * yBarI i
      let T₁ : ℝ := ∑ i, ξ i * ∑ j, ω i j * Var[id; κ (i, j)]
      let T₂ : ℝ := ∑ i, ξ i * ∑ j, ω i j * (yHat i j - yBarI i) ^ 2
      let T₃ : ℝ := ∑ i, ξ i * (yBarI i - yBar) ^ 2
      let V : ℝ := Var[id; predictiveMixture (isProbDist_prod_mul hξ hω) κ]
      T₁ = 23 / 9 ∧ T₂ = 25 / 3 ∧ T₃ = 2 ∧ V = 116 / 9 ∧
      0 < T₁ ∧ 0 < T₂ ∧ 0 < T₃ ∧ 0 < V ∧ V = T₁ + T₂ + T₃ ∧
      T₁ / V ∈ Set.Ioo 0 1 ∧ T₂ / V ∈ Set.Ioo 0 1 ∧ T₃ / V ∈ Set.Ioo 0 1 ∧
      T₁ / V + T₂ / V + T₃ / V = 1 := by
  intro ξ ω μ v κ
  have hξ : IsProbDist ξ :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [ξ],
      by simp [ξ, Fin.sum_univ_two]; norm_num⟩
  have hω : ∀ i, IsProbDist (ω i) := fun i ↦ by
    rw [isProbDist_iff]
    fin_cases i <;>
      exact ⟨fun j ↦ by fin_cases j <;> norm_num [ω], by simp [ω, Fin.sum_univ_three]; norm_num⟩
  have hinj : Function.Injective (fun p : Fin 2 × Fin 3 ↦ μ p.1 p.2) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp [μ] at h ⊢
  have hmem : ∀ p, MemLp (id : ℝ → ℝ) 2 (κ p) := fun _ ↦ memLp_id_gaussianReal 2
  refine ⟨hξ, hω, fun i ↦ by fin_cases i <;> norm_num [ξ], by norm_num [ξ],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [ω],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [v],
    hinj, fun _ ↦ inferInstance, hmem, ?_⟩
  intro yHat yBarI yBar T₁ T₂ T₃ V
  have hyHat : ∀ i j, yHat i j = μ i j := fun i j ↦ by simp [yHat, κ]
  have hyBarI0 : yBarI 0 = 4 := by simp [yBarI, hyHat, ω, μ, Fin.sum_univ_three]; norm_num
  have hyBarI1 : yBarI 1 = 7 := by simp [yBarI, hyHat, ω, μ, Fin.sum_univ_three]; norm_num
  have hyBar : yBar = 6 := by simp [yBar, hyBarI0, hyBarI1, ξ, Fin.sum_univ_two]; norm_num
  have hT₁ : T₁ = 23 / 9 := by
    simp [T₁, κ, ξ, ω, v, Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  have hT₂ : T₂ = 25 / 3 := by
    simp [T₂, hyHat, hyBarI0, hyBarI1, ξ, ω, μ, Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  have hT₃ : T₃ = 2 := by simp [T₃, hyBarI0, hyBarI1, hyBar, ξ, Fin.sum_univ_two]; norm_num
  have hsum : V = T₁ + T₂ + T₃ := by
    simpa [V, T₁, T₂, T₃, yHat, yBarI, yBar] using twoLevelPredVariance_sum hξ hω κ hmem
  have hV : V = 116 / 9 := by rw [hsum, hT₁, hT₂, hT₃]; norm_num
  exact ⟨hT₁, hT₂, hT₃, hV, by linarith, by linarith, by linarith, by linarith, hsum,
    ⟨by rw [hT₁, hV]; norm_num, by rw [hT₁, hV]; norm_num⟩,
    ⟨by rw [hT₂, hV]; norm_num, by rw [hT₂, hV]; norm_num⟩,
    ⟨by rw [hT₃, hV]; norm_num, by rw [hT₃, hV]; norm_num⟩,
    by rw [hT₁, hT₂, hT₃, hV]; norm_num⟩

end IntendedDomainWitness

end

end Papers.arxiv_2209_00636
