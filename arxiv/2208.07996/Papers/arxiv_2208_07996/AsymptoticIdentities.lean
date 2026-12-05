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

public import Papers.arxiv_2208_07996.SampleMoments
public import Papers.arxiv_2208_07996.ResamplingMoments
public import Papers.arxiv_2208_07996.TaylorBounds
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Centered Empirical Identities, Covariance Unbiasedness, and Quadratic Infima

This module formalizes exact algebraic centering decompositions for empirical bilinear and
quadratic forms, population and sample-average quadratic-form trace expectations, unbiasedness of
the sample covariance matrix and second-order quadratic shifting estimator, and the closed-form
infimum of unconstrained positive-definite quadratic objectives under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.sum_mul_sub_sampleAvg_eq`,
  `Papers.arxiv_2208_07996.sum_quadForm_sub_sampleAvg_eq`:
  exact empirical centering decompositions relating sample-average deviations to reference-point
  deviations.
- `Papers.arxiv_2208_07996.integral_quadForm_sub_xStar_eq_trace`,
  `Papers.arxiv_2208_07996.integral_quadForm_sampleAvg_sub_xStar`,
  `Papers.arxiv_2208_07996.integral_sampleCovMatrix_eq_moment2Matrix`,
  `Papers.arxiv_2208_07996.integral_covEstimateShiftC_eq_idealShiftC_quadratic`:
  exact trace expectations for centered quadratic forms and unbiasedness of `sampleCovMatrix` and
  `covEstimateShiftC` on quadratic functions.
- `Papers.arxiv_2208_07996.ciInf_quadForm_add_inner_eq`:
  exact closed-form minimum $-\frac{1}{2} \mathbf{b}^T A^{-1} \mathbf{b}$ of unconstrained
  positive-definite quadratic optimization objectives.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:cov_est}` (§2.2): `sum_mul_sub_sampleAvg_eq`, `sum_quadForm_sub_sampleAvg_eq`,
  `integral_quadForm_sub_xStar_eq_trace`, `integral_quadForm_sampleAvg_sub_xStar`,
  `integral_sampleCovMatrix_eq_moment2Matrix`,
  `integral_covEstimateShiftC_eq_idealShiftC_quadratic`.
- `\label{eqn:opt_uncons}` (§4.4): `ciInf_quadForm_add_inner_eq`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Product-Measure Integration, Integrability, and Cauchy–Schwarz Helpers -/

private lemma integrable_add_fn {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun x ↦ f x + g x) ν :=
  hf.add hg

private lemma integrable_sub_fn {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun x ↦ f x - g x) ν :=
  hf.sub hg

private lemma continuous_coord {d : ℕ} (a : Fin d) :
    Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ v a) :=
  (EuclideanSpace.proj a).continuous

private lemma continuous_eval_coord {d n : ℕ} (i : Fin n) (a : Fin d) :
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ x i a) :=
  (continuous_coord a).comp (continuous_apply i)

private lemma continuous_sampleAvg_coord {d n : ℕ} (a : Fin d) :
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ sampleAvg x a) :=
  (continuous_coord a).comp continuous_sampleAvg

private lemma abs_coord_le_norm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    |v a| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v a

private lemma integrable_mu_of_le_norm_pow {d k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (hk : k ≤ 8)
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hϕ : Continuous ϕ) {C : ℝ}
    (hbound : ∀ z : EuclideanSpace ℝ (Fin d), |ϕ z| ≤ C * ‖z - xStar μ‖ ^ k) :
    Integrable ϕ μ := by
  refine ((hμ.integrable_norm_sub_xStar_pow hk).const_mul C).mono' hϕ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hbound z

private lemma integrable_sampleLaw_of_poly {d n k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (hk : k ≤ 8)
    {Φ : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ} (hΦ : Continuous Φ)
    {C A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      |Φ x| ≤ C * (A + B * ∑ i : Fin n, ‖x i - xStar μ‖) ^ k) :
    Integrable Φ (sampleLaw μ n) := by
  have hsum_cont : Continuous
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (A + B * ∑ i : Fin n, ‖x i - xStar μ‖) ^ k) := by fun_prop
  have hbase : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (A + B * ∑ i : Fin n, ‖x i - xStar μ‖) ^ k) (sampleLaw μ n) := by
    refine integrable_of_le_const_add_sum_norm (hμ.integrable_norm_sub_xStar_pow hk)
      hsum_cont hA hB le_rfl fun x ↦ ?_
    rw [abs_of_nonneg (pow_nonneg (add_nonneg hA
      (mul_nonneg hB (Finset.sum_nonneg fun i _ ↦ norm_nonneg _))) k)]
  refine (hbase.const_mul C).mono' hΦ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hbound x

private lemma integral_sub_xStar_coord {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (a : Fin d) :
    ∫ z, (z a - xStar μ a) ∂μ = 0 := by
  have hint_a : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ z a) μ :=
    (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hμ.integrable_id
  rw [integral_sub hint_a (integrable_const _), integral_const, probReal_univ, one_smul,
    ← xStar_apply μ hμ.integrable_id a, sub_self]

private lemma integral_sampleLaw_eval {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin n) :
    ∫ x, f (x i) ∂sampleLaw μ n = ∫ z, f z ∂μ := by
  let F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun r z ↦ if r = i then f z else 1
  have hprod : ∀ x : Fin n → EuclideanSpace ℝ (Fin d), (∏ r : Fin n, F r (x r)) = f (x i) :=
    fun x ↦ by simp [F]
  rw [sampleLaw_def]
  simp_rw [← hprod]
  rw [integral_fintype_prod_eq_prod]
  have hrhs : ∀ r : Fin n, (∫ z, F r z ∂μ) = if r = i then ∫ z, f z ∂μ else 1 := fun r ↦ by
    by_cases hr : r = i <;> simp [F, hr]
  simp [hrhs]

private lemma integral_sampleLaw_eval_mul_of_ne {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∫ x, f (x i) * g (x j) ∂sampleLaw μ n = (∫ z, f z ∂μ) * (∫ z, g z ∂μ) := by
  classical
  let F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun r z ↦ if r = i then f z else if r = j then g z else 1
  have hprod : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      (∏ r : Fin n, F r (x r)) = f (x i) * g (x j) := fun x ↦ by
    have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub (fun r _ hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      simp [F, hr.1, hr.2])]
    rw [Finset.prod_pair hij]
    simp [F, hij.symm]
  rw [sampleLaw_def]
  simp_rw [← hprod]
  rw [integral_fintype_prod_eq_prod]
  have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub (fun r _ hr ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp [F, hr.1, hr.2])]
  rw [Finset.prod_pair hij]
  simp [F, hij.symm]

private lemma integral_sampleLaw_triple_eq_zero_of_ne {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {f₁ f₂ f₃ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : ∫ z, f₁ z ∂μ = 0) (hf₂ : ∫ z, f₂ z ∂μ = 0)
    {i j : Fin n} (hij : i ≠ j) (k : Fin n) :
    ∫ x, f₁ (x i) * f₂ (x j) * f₃ (x k) ∂sampleLaw μ n = 0 := by
  classical
  by_cases hik : k = i
  · subst hik
    have hrew : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        f₁ (x k) * f₂ (x j) * f₃ (x k)) =
        fun x ↦ (f₁ (x k) * f₃ (x k)) * f₂ (x j) := by
      funext x
      ring
    rw [hrew, integral_sampleLaw_eval_mul_of_ne μ (fun z ↦ f₁ z * f₃ z) f₂ hij, hf₂, mul_zero]
  · by_cases hjk : k = j
    · subst hjk
      have hrew : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
          f₁ (x i) * f₂ (x k) * f₃ (x k)) =
          fun x ↦ f₁ (x i) * (f₂ (x k) * f₃ (x k)) := by
        funext x
        ring
      rw [hrew, integral_sampleLaw_eval_mul_of_ne μ f₁ (fun z ↦ f₂ z * f₃ z) hij, hf₁, zero_mul]
    · let F : Fin n → EuclideanSpace ℝ (Fin d) → ℝ :=
        fun r z ↦ if r = i then f₁ z else if r = j then f₂ z else if r = k then f₃ z else 1
      have hsub : ({i, j, k} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hi_not : i ∉ ({j, k} : Finset (Fin n)) := by
        simp [hij, Ne.symm hik]
      have hprod : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
          (∏ r : Fin n, F r (x r)) = f₁ (x i) * f₂ (x j) * f₃ (x k) := fun x ↦ by
        rw [← Finset.prod_subset hsub (fun r _ hr ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [F, hr.1, hr.2.1, hr.2.2])]
        rw [Finset.prod_insert hi_not, Finset.prod_pair (Ne.symm hjk)]
        simp only [F, ↓reduceIte, hij.symm, hik, hjk]
        ring
      rw [sampleLaw_def]
      simp_rw [← hprod]
      rw [integral_fintype_prod_eq_prod]
      rw [← Finset.prod_subset hsub (fun r _ hr ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp [F, hr.1, hr.2.1, hr.2.2])]
      rw [Finset.prod_insert hi_not, Finset.prod_pair (Ne.symm hjk)]
      simp only [F, ↓reduceIte, hij.symm, hik, hjk, hf₁, zero_mul]

private lemma sum_pair_sampleLaw_integral {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∫ x, f (x i) * g (x j) ∂sampleLaw μ n) =
      (n : ℝ) ^ 2 * ((∫ z, f z ∂μ) * (∫ z, g z ∂μ)) +
        (n : ℝ) * ((∫ z, f z * g z ∂μ) - (∫ z, f z ∂μ) * (∫ z, g z ∂μ)) := by
  classical
  let c : ℝ := (∫ z, f z ∂μ) * (∫ z, g z ∂μ)
  let d₀ : ℝ := ∫ z, f z * g z ∂μ
  have hterm : ∀ i j : Fin n,
      (∫ x, f (x i) * g (x j) ∂sampleLaw μ n) = c + if i = j then d₀ - c else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, add_sub_cancel]
      exact integral_sampleLaw_eval μ (fun z ↦ f z * g z) i
    · simp only [hij, ↓reduceIte, add_zero]
      exact integral_sampleLaw_eval_mul_of_ne μ f g hij
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private lemma sq_integral_mul_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {U V : α → ℝ} (hUV : Integrable (fun z ↦ U z * V z) ν)
    (hU2 : Integrable (fun z ↦ (U z) ^ 2) ν) (hV2 : Integrable (fun z ↦ (V z) ^ 2) ν) :
    (∫ z, U z * V z ∂ν) ^ 2 ≤ (∫ z, (U z) ^ 2 ∂ν) * (∫ z, (V z) ^ 2 ∂ν) := by
  let I_UV : ℝ := ∫ z, U z * V z ∂ν
  let I_U : ℝ := ∫ z, (U z) ^ 2 ∂ν
  let I_V : ℝ := ∫ z, (V z) ^ 2 ∂ν
  have hV_nonneg : 0 ≤ I_V := integral_nonneg fun z ↦ sq_nonneg (V z)
  have hquad : ∀ t : ℝ, 0 ≤ I_U + 2 * t * I_UV + t ^ 2 * I_V := fun t ↦ by
    have h1 : Integrable (fun z ↦ 2 * t * (U z * V z)) ν := hUV.const_mul (2 * t)
    have h2 : Integrable (fun z ↦ t ^ 2 * (V z) ^ 2) ν := hV2.const_mul (t ^ 2)
    have h0 : 0 ≤ ∫ z, (U z + t * V z) ^ 2 ∂ν := integral_nonneg fun z ↦ sq_nonneg _
    have hexp : (fun z ↦ (U z + t * V z) ^ 2) =
        fun z ↦ ((U z) ^ 2 + 2 * t * (U z * V z)) + t ^ 2 * (V z) ^ 2 := by
      funext z
      ring
    rw [hexp, integral_add (integrable_add_fn hU2 h1) h2, integral_add hU2 h1,
      integral_const_mul, integral_const_mul] at h0
    exact h0
  by_cases hV0 : I_V = 0
  · have hUV0 : I_UV = 0 := by
      by_contra hne
      have hq := hquad (-(I_U + 1) / (2 * I_UV))
      rw [hV0, mul_zero, add_zero] at hq
      have h2ne : 2 * I_UV ≠ 0 := mul_ne_zero two_ne_zero hne
      have hsimp : I_U + 2 * (-(I_U + 1) / (2 * I_UV)) * I_UV = -1 := by
        field_simp [h2ne]
        ring
      linarith
    change I_UV ^ 2 ≤ I_U * I_V
    rw [hUV0, hV0]
    norm_num
  · have hV_pos : 0 < I_V := lt_of_le_of_ne hV_nonneg (Ne.symm hV0)
    have hq := mul_nonneg (hquad (-I_UV / I_V)) hV_pos.le
    have hsimp : (I_U + 2 * (-I_UV / I_V) * I_UV + (-I_UV / I_V) ^ 2 * I_V) * I_V =
        I_U * I_V - I_UV ^ 2 := by
      field_simp [hV0]
      ring
    rw [hsimp] at hq
    change I_UV ^ 2 ≤ I_U * I_V
    linarith

private lemma quadForm_add_symm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ a b : Fin d, A a b = A b a) (u v : EuclideanSpace ℝ (Fin d)) :
    quadForm A (u + v) =
      quadForm A u + 2 * (∑ a : Fin d, ∑ b : Fin d, u a * A a b * v b) + quadForm A v := by
  have hexp : quadForm A (u + v) =
      quadForm A u + (∑ a : Fin d, ∑ b : Fin d, u a * A a b * v b) +
        (∑ a : Fin d, ∑ b : Fin d, v a * A a b * u b) + quadForm A v := by
    simp only [quadForm_def, PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hswap : (∑ a : Fin d, ∑ b : Fin d, v a * A a b * u b) =
      ∑ a : Fin d, ∑ b : Fin d, u a * A a b * v b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hA a b]
    ring
  rw [hexp, hswap]
  ring

/-! ### Section 2: Empirical Centering Decompositions, Covariance Unbiasedness, and Infima -/

/-- Coordinatewise empirical centering identity: for $n \ge 1$ and any reference vector
$\mathbf{z}_0 \in \mathbb{R}^d$, the centered product sum
$\sum_{i=1}^n (x_i^a - \bar{x}^a)(x_i^b - \bar{x}^b)$ decomposes as
$\sum_{i=1}^n (x_i^a - z_0^a)(x_i^b - z_0^b) - n (\bar{x}^a - z_0^a)(\bar{x}^b - z_0^b)$. -/
theorem sum_mul_sub_sampleAvg_eq {d n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (z₀ : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    (∑ i : Fin n, (x i a - sampleAvg x a) * (x i b - sampleAvg x b)) =
      (∑ i : Fin n, (x i a - z₀ a) * (x i b - z₀ b)) -
        (n : ℝ) * ((sampleAvg x a - z₀ a) * (sampleAvg x b - z₀ b)) := by
  have hpt : ∀ i : Fin n, (x i a - z₀ a) * (x i b - z₀ b) =
      (x i a - sampleAvg x a) * (x i b - sampleAvg x b) +
        (x i a - sampleAvg x a) * (sampleAvg x b - z₀ b) +
        (sampleAvg x a - z₀ a) * (x i b - sampleAvg x b) +
        (sampleAvg x a - z₀ a) * (sampleAvg x b - z₀ b) := fun i ↦ by ring
  have hsum : (∑ i : Fin n, (x i a - z₀ a) * (x i b - z₀ b)) =
      (∑ i : Fin n, (x i a - sampleAvg x a) * (x i b - sampleAvg x b)) +
        (∑ i : Fin n, (x i a - sampleAvg x a)) * (sampleAvg x b - z₀ b) +
        (sampleAvg x a - z₀ a) * (∑ i : Fin n, (x i b - sampleAvg x b)) +
        (n : ℝ) * ((sampleAvg x a - z₀ a) * (sampleAvg x b - z₀ b)) := by
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [sum_sub_sampleAvg_coord_eq_zero hn x a, sum_sub_sampleAvg_coord_eq_zero hn x b,
    zero_mul, mul_zero] at hsum
  linarith

/-- Empirical centering decomposition for symmetric quadratic forms: for $n \ge 1$, a symmetric
matrix $A \in \mathbb{R}^{d \times d}$, and any reference vector $\mathbf{z}_0 \in \mathbb{R}^d$,
$\sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|_A^2 =
\sum_{i=1}^n \|\mathbf{x}_i - \mathbf{z}_0\|_A^2 - n \|\bar{\mathbf{x}} - \mathbf{z}_0\|_A^2$. -/
theorem sum_quadForm_sub_sampleAvg_eq {d n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : ∀ a b : Fin d, A a b = A b a)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (z₀ : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin n, quadForm A (x i - sampleAvg x)) =
      (∑ i : Fin n, quadForm A (x i - z₀)) - (n : ℝ) * quadForm A (sampleAvg x - z₀) := by
  have hpt : ∀ i : Fin n, quadForm A (x i - z₀) =
      quadForm A (x i - sampleAvg x) +
        2 * (∑ a : Fin d, ∑ b : Fin d,
          (x i - sampleAvg x) a * A a b * (sampleAvg x - z₀) b) +
        quadForm A (sampleAvg x - z₀) := fun i ↦ by
    have hsplit : x i - z₀ = (x i - sampleAvg x) + (sampleAvg x - z₀) := by abel
    rw [hsplit]
    exact quadForm_add_symm hA (x i - sampleAvg x) (sampleAvg x - z₀)
  have hcross : (∑ i : Fin n, ∑ a : Fin d, ∑ b : Fin d,
      (x i - sampleAvg x) a * A a b * (sampleAvg x - z₀) b) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hlin : (∑ i : Fin n, (x i - sampleAvg x) a * A a b * (sampleAvg x - z₀) b) =
        (∑ i : Fin n, (x i a - sampleAvg x a)) * (A a b * (sampleAvg x - z₀) b) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply]
      ring
    rw [hlin, sum_sub_sampleAvg_coord_eq_zero hn x a, zero_mul]
  have hsum : (∑ i : Fin n, quadForm A (x i - z₀)) =
      (∑ i : Fin n, quadForm A (x i - sampleAvg x)) +
        2 * (∑ i : Fin n, ∑ a : Fin d, ∑ b : Fin d,
          (x i - sampleAvg x) a * A a b * (sampleAvg x - z₀) b) +
        (n : ℝ) * quadForm A (sampleAvg x - z₀) := by
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hcross, mul_zero, add_zero] at hsum
  linarith

/-- Population expectation of a centered quadratic form:
$\mathbb{E}_\mu[\|\mathbf{z} - \mathbf{x}^*\|_A^2] = \mathrm{Tr}(M_2 A)$. -/
theorem integral_quadForm_sub_xStar_eq_trace {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (A : Matrix (Fin d) (Fin d) ℝ) :
    ∫ z, quadForm A (z - xStar μ) ∂μ = Matrix.trace (moment2Matrix μ * A) := by
  have hint_ab : ∀ a b : Fin d,
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        (z a - xStar μ a) * (z b - xStar μ b)) μ := fun a b ↦ by
    refine integrable_mu_of_le_norm_pow hμ (by omega : 2 ≤ 8)
      (((continuous_coord a).sub continuous_const).mul
        ((continuous_coord b).sub continuous_const)) (C := 1) fun z ↦ ?_
    rw [one_mul, abs_mul, sq]
    exact mul_le_mul (abs_coord_le_norm (z - xStar μ) a) (abs_coord_le_norm (z - xStar μ) b)
      (abs_nonneg _) (norm_nonneg _)
  have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦ quadForm A (z - xStar μ)) =
      fun z ↦ ∑ a : Fin d, ∑ b : Fin d,
        A a b * ((z a - xStar μ a) * (z b - xStar μ b)) := by
    funext z
    rw [quadForm_def]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [PiLp.sub_apply]
    ring
  rw [hrew, integral_finsetSum Finset.univ
    (fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦ (hint_ab a b).const_mul (A a b))]
  simp_rw [integral_finsetSum Finset.univ (fun b _ ↦ (hint_ab _ b).const_mul _),
    integral_const_mul, ← moment2Matrix_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [moment2Matrix_symm μ b a, mul_comm]

private lemma integral_sampleAvg_sub_xStar_mul {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (a b : Fin d) :
    ∫ x, (sampleAvg x a - xStar μ a) * (sampleAvg x b - xStar μ b) ∂sampleLaw μ n =
      (n : ℝ)⁻¹ * moment2Matrix μ a b := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (sampleAvg x a - xStar μ a) * (sampleAvg x b - xStar μ b)) =
      fun x ↦ ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        (x i a - xStar μ a) * (x j b - xStar μ b) := by
    funext x
    have ha : sampleAvg x a - xStar μ a = (n : ℝ)⁻¹ * ∑ i : Fin n, (x i a - xStar μ a) := by
      rw [sampleAvg_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn0]
    have hb : sampleAvg x b - xStar μ b = (n : ℝ)⁻¹ * ∑ j : Fin n, (x j b - xStar μ b) := by
      rw [sampleAvg_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn0]
    rw [ha, hb]
    calc ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i a - xStar μ a)) *
          ((n : ℝ)⁻¹ * ∑ j : Fin n, (x j b - xStar μ b))
        = ((n : ℝ) ^ 2)⁻¹ *
            ((∑ i : Fin n, (x i a - xStar μ a)) * ∑ j : Fin n, (x j b - xStar μ b)) := by
          rw [sq, mul_inv]; ring
      _ = ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
            (x i a - xStar μ a) * (x j b - xStar μ b) := by
          congr 1
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hint_ij : ∀ i j : Fin n,
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (x i a - xStar μ a) * (x j b - xStar μ b)) (sampleLaw μ n) := fun i j ↦ by
    refine integrable_sampleLaw_of_poly hμ (by omega : 2 ≤ 8)
      (((continuous_eval_coord i a).sub continuous_const).mul
        ((continuous_eval_coord j b).sub continuous_const))
      (C := 1) le_rfl zero_le_one fun x ↦ ?_
    rw [one_mul, zero_add, one_mul, abs_mul, sq]
    have hi : |x i a - xStar μ a| ≤ ∑ r : Fin n, ‖x r - xStar μ‖ :=
      (abs_coord_le_norm (x i - xStar μ) a).trans
        (Finset.single_le_sum (fun r _ ↦ norm_nonneg (x r - xStar μ)) (Finset.mem_univ i))
    have hj : |x j b - xStar μ b| ≤ ∑ r : Fin n, ‖x r - xStar μ‖ :=
      (abs_coord_le_norm (x j - xStar μ) b).trans
        (Finset.single_le_sum (fun r _ ↦ norm_nonneg (x r - xStar μ)) (Finset.mem_univ j))
    exact mul_le_mul hi hj (abs_nonneg _)
      (Finset.sum_nonneg fun r _ ↦ norm_nonneg (x r - xStar μ))
  rw [hexp, integral_const_mul, integral_finsetSum Finset.univ
    (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j)]
  simp_rw [integral_finsetSum Finset.univ (fun j _ ↦ hint_ij _ j)]
  rw [sum_pair_sampleLaw_integral μ (fun z ↦ z a - xStar μ a) (fun z ↦ z b - xStar μ b),
    integral_sub_xStar_coord μ hμ a, integral_sub_xStar_coord μ hμ b,
    ← moment2Matrix_apply]
  field_simp [hn0]
  ring

/-- Expectation of a quadratic form applied to the sample-average deviation
$\bar{\mathbf{x}} - \mathbf{x}^*$: for $n \ge 1$,
$\mathbb{E}[\|\bar{\mathbf{x}} - \mathbf{x}^*\|_A^2] = \frac{1}{n} \mathrm{Tr}(M_2 A)$. -/
theorem integral_quadForm_sampleAvg_sub_xStar {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (A : Matrix (Fin d) (Fin d) ℝ) :
    ∫ x, quadForm A (sampleAvg x - xStar μ) ∂sampleLaw μ n =
      (n : ℝ)⁻¹ * Matrix.trace (moment2Matrix μ * A) := by
  have hint_ab : ∀ a b : Fin d,
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (sampleAvg x a - xStar μ a) * (sampleAvg x b - xStar μ b)) (sampleLaw μ n) :=
    fun a b ↦ by
      refine (integrable_norm_sampleAvg_sub_xStar_pow
        (hμ.integrable_norm_sub_xStar_pow (by omega : 2 ≤ 8)) le_rfl).mono'
        (((continuous_sampleAvg_coord a).sub continuous_const).mul
          ((continuous_sampleAvg_coord b).sub continuous_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (abs_coord_le_norm (sampleAvg x - xStar μ) a)
        (abs_coord_le_norm (sampleAvg x - xStar μ) b) (abs_nonneg _) (norm_nonneg _)
  have hrew : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ quadForm A (sampleAvg x - xStar μ)) =
      fun x ↦ ∑ a : Fin d, ∑ b : Fin d,
        A a b * ((sampleAvg x a - xStar μ a) * (sampleAvg x b - xStar μ b)) := by
    funext x
    rw [quadForm_def]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [PiLp.sub_apply]
    ring
  rw [hrew, integral_finsetSum Finset.univ
    (fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦ (hint_ab a b).const_mul (A a b))]
  simp_rw [integral_finsetSum Finset.univ (fun b _ ↦ (hint_ab _ b).const_mul _),
    integral_const_mul, integral_sampleAvg_sub_xStar_mul hn μ hμ]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [moment2Matrix_symm μ b a]
  ring

/-- Unbiasedness of the sample covariance matrix: for $n \ge 2$,
$\mathbb{E}[\widehat{C}_{ab}] = (M_2)^{ab}$. -/
theorem integral_sampleCovMatrix_eq_moment2Matrix {d n : ℕ} (hn : 2 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (a b : Fin d) :
    ∫ x, sampleCovMatrix x a b ∂sampleLaw μ n = moment2Matrix μ a b := by
  have hn1 : 1 ≤ n := by omega
  have hn_sub_ne : (n : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ sampleCovMatrix x a b) =
      fun x ↦ ((n : ℝ) - 1)⁻¹ *
        ((∑ i : Fin n, (x i a - xStar μ a) * (x i b - xStar μ b)) -
          (n : ℝ) * ((sampleAvg x a - xStar μ a) * (sampleAvg x b - xStar μ b))) := by
    funext x
    rw [sampleCovMatrix_def, sum_mul_sub_sampleAvg_eq hn1 x (xStar μ) a b]
  have hint_i : ∀ i : Fin n,
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (x i a - xStar μ a) * (x i b - xStar μ b)) (sampleLaw μ n) := fun i ↦ by
    refine (hμ.integrable_eval_norm_sub_xStar_pow i (by omega : 2 ≤ 8)).mono'
      (((continuous_eval_coord i a).sub continuous_const).mul
        ((continuous_eval_coord i b).sub continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (abs_coord_le_norm (x i - xStar μ) a)
      (abs_coord_le_norm (x i - xStar μ) b) (abs_nonneg _) (norm_nonneg _)
  have hint_avg : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (sampleAvg x a - xStar μ a) * (sampleAvg x b - xStar μ b)) (sampleLaw μ n) := by
    refine (integrable_norm_sampleAvg_sub_xStar_pow
      (hμ.integrable_norm_sub_xStar_pow (by omega : 2 ≤ 8)) le_rfl).mono'
      (((continuous_sampleAvg_coord a).sub continuous_const).mul
        ((continuous_sampleAvg_coord b).sub continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (abs_coord_le_norm (sampleAvg x - xStar μ) a)
      (abs_coord_le_norm (sampleAvg x - xStar μ) b) (abs_nonneg _) (norm_nonneg _)
  rw [hrew, integral_const_mul,
    integral_sub (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i)
      (hint_avg.const_mul (n : ℝ)),
    integral_finsetSum Finset.univ (fun i _ ↦ hint_i i), integral_const_mul,
    integral_sampleAvg_sub_xStar_mul hn1 μ hμ a b]
  have hi_eq : ∀ i : Fin n,
      ∫ x, (x i a - xStar μ a) * (x i b - xStar μ b) ∂sampleLaw μ n = moment2Matrix μ a b :=
    fun i ↦ by
      rw [integral_sampleLaw_eval μ (fun z ↦ (z a - xStar μ a) * (z b - xStar μ b)) i,
        ← moment2Matrix_apply]
  simp_rw [hi_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_sub_ne, hn0]

/-- Exact unbiasedness of the second-order covariance shifting estimator `covEstimateShiftC` on
any quadratic function $F(\mathbf{y}) = \frac{1}{2} \mathbf{y}^T A \mathbf{y} +
\langle \mathbf{b}_0, \mathbf{y} \rangle + c_0$ with symmetric Hessian $A$ for $n \ge 2$. -/
theorem integral_covEstimateShiftC_eq_idealShiftC_quadratic {d n : ℕ} (hn : 2 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ a b : Fin d, A a b = A b a) (b₀ : EuclideanSpace ℝ (Fin d)) (c₀ : ℝ) :
    ∫ x, covEstimateShiftC A x ∂sampleLaw μ n =
      idealShiftC (fun y ↦ (1 / 2 : ℝ) * quadForm A y + ⟪b₀, y⟫_ℝ + c₀) μ n := by
  have hn1 : 1 ≤ n := by omega
  have hcov_int : ∀ a b : Fin d,
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ sampleCovMatrix x a b)
        (sampleLaw μ n) := fun a b ↦ by
    simp_rw [sampleCovMatrix_def]
    refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
    refine (integrable_norm_eval_sub_sampleAvg_pow
      (hμ.integrable_norm_sub_xStar_pow (by omega : 2 ≤ 8)) i le_rfl).mono'
      (((continuous_eval_coord i a).sub (continuous_sampleAvg_coord a)).mul
        ((continuous_eval_coord i b).sub (continuous_sampleAvg_coord b))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (abs_coord_le_norm (x i - sampleAvg x) a)
      (abs_coord_le_norm (x i - sampleAvg x) b) (abs_nonneg _) (norm_nonneg _)
  have hlhs : ∫ x, covEstimateShiftC A x ∂sampleLaw μ n =
      -(2 * (n : ℝ))⁻¹ * Matrix.trace (moment2Matrix μ * A) := by
    simp_rw [← covEstimateShiftC_eq_neg_trace A]
    rw [integral_const_mul]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [integral_finsetSum Finset.univ
      (fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦ (hcov_int a b).mul_const (A b a))]
    simp_rw [integral_finsetSum Finset.univ (fun b _ ↦ (hcov_int _ b).mul_const _),
      integral_mul_const, integral_sampleCovMatrix_eq_moment2Matrix hn μ hμ]
  let Q : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ (1 / 2 : ℝ) * quadForm A y + ⟪b₀, y⟫_ℝ + c₀
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    ∑ b : Fin d, ((∑ a : Fin d, xStar μ a * A a b) + b₀ b) • EuclideanSpace.proj b
  have hQ_decomp : ∀ y : EuclideanSpace ℝ (Fin d),
      Q y = Q (xStar μ) + L (y - xStar μ) + (1 / 2 : ℝ) * quadForm A (y - xStar μ) := fun y ↦ by
    have hy : y = xStar μ + (y - xStar μ) := by abel
    have hq : quadForm A y = quadForm A (xStar μ) +
        2 * (∑ a : Fin d, ∑ b : Fin d, xStar μ a * A a b * (y - xStar μ) b) +
        quadForm A (y - xStar μ) := by
      conv_lhs => rw [hy]
      exact quadForm_add_symm hA (xStar μ) (y - xStar μ)
    have hin : ⟪b₀, y⟫_ℝ = ⟪b₀, xStar μ⟫_ℝ + ⟪b₀, y - xStar μ⟫_ℝ := by
      conv_lhs => rw [hy]
      rw [inner_add_right]
    have hL_val : L (y - xStar μ) =
        (∑ a : Fin d, ∑ b : Fin d, xStar μ a * A a b * (y - xStar μ) b) +
          ⟪b₀, y - xStar μ⟫_ℝ := by
      simp only [L, sum_apply, smul_apply,
        EuclideanSpace.coe_proj, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.sum_comm (f := fun a b ↦ xStar μ a * A a b * (y - xStar μ) b),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [add_mul, Finset.sum_mul]
      ring
    dsimp only [Q]
    rw [hq, hin, hL_val]
    ring
  have havg_int : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ sampleAvg x - xStar μ) (sampleLaw μ n) :=
    (integrable_sampleAvg μ hμ.integrable_id).sub (integrable_const _)
  have hL_int : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ L (sampleAvg x - xStar μ))
      (sampleLaw μ n) := L.integrable_comp havg_int
  have hL_zero : ∫ x, L (sampleAvg x - xStar μ) ∂sampleLaw μ n = 0 := by
    have hcomm := L.integral_comp_comm havg_int
    have hsub0 : ∫ x, (sampleAvg x - xStar μ) ∂sampleLaw μ n = 0 := by
      rw [integral_sub (integrable_sampleAvg μ hμ.integrable_id) (integrable_const _),
        integral_sampleAvg_eq_xStar hn1 μ hμ.integrable_id, integral_const, probReal_univ,
        one_smul, sub_self]
    rw [hcomm, hsub0, map_zero]
  have hquad_int : Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * quadForm A (sampleAvg x - xStar μ)) (sampleLaw μ n) := by
    refine ((integrable_norm_sampleAvg_sub_xStar_pow
      (hμ.integrable_norm_sub_xStar_pow (by omega : 2 ≤ 8)) le_rfl).const_mul
      ((1 / 2 : ℝ) * ∑ a : Fin d, ∑ b : Fin d, |A a b|)).mono'
      ((continuous_const.mul (continuous_quadForm A)).comp
        (continuous_sampleAvg.sub continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (abs_quadForm_le_sum_abs_mul_norm_sq A (sampleAvg x - xStar μ)) (by norm_num)
  have hQ_expect : ∫ x, Q (sampleAvg x) ∂sampleLaw μ n =
      Q (xStar μ) + (1 / 2 : ℝ) * ((n : ℝ)⁻¹ * Matrix.trace (moment2Matrix μ * A)) := by
    have hfun : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ Q (sampleAvg x)) =
        fun x ↦ (Q (xStar μ) + L (sampleAvg x - xStar μ)) +
          (1 / 2 : ℝ) * quadForm A (sampleAvg x - xStar μ) :=
      funext fun x ↦ hQ_decomp (sampleAvg x)
    rw [hfun, integral_add (integrable_add_fn (integrable_const _) hL_int) hquad_int,
      integral_add (integrable_const _) hL_int, integral_const, probReal_univ, one_smul,
      hL_zero, add_zero, integral_const_mul, integral_quadForm_sampleAvg_sub_xStar hn1 μ hμ A]
  rw [hlhs, idealShiftC_def]
  change -(2 * (n : ℝ))⁻¹ * Matrix.trace (moment2Matrix μ * A) =
    Q (xStar μ) - ∫ x, Q (sampleAvg x) ∂sampleLaw μ n
  rw [hQ_expect, mul_inv]
  ring

/-- Optimal value of an unconstrained positive-definite quadratic minimization problem:
for a positive-definite matrix $A \in \mathbb{R}^{d \times d}$ and any vector
$\mathbf{b} \in \mathbb{R}^d$,
$\inf_{\mathbf{x} \in \mathbb{R}^d} (\frac{1}{2} \mathbf{x}^T A \mathbf{x} +
\langle \mathbf{b}, \mathbf{x} \rangle) = -\frac{1}{2} \mathbf{b}^T A^{-1} \mathbf{b}$. -/
theorem ciInf_quadForm_add_inner_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef)
    (b : EuclideanSpace ℝ (Fin d)) :
    (⨅ x : EuclideanSpace ℝ (Fin d), ((1 / 2 : ℝ) * quadForm A x + ⟪b, x⟫_ℝ)) =
      -(1 / 2 : ℝ) * quadForm A⁻¹ b := by
  have hAsymm : ∀ i j : Fin d, A i j = A j i := fun i j ↦ by
    simpa using hA.isHermitian.apply j i
  have hAnonneg : ∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ quadForm A v := fun v ↦ by
    have h0 := hA.posSemidef.dotProduct_mulVec_nonneg v.ofLp
    have heq : star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = quadForm A v := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, quadForm_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change v i * (A i j * v j) = v i * A i j * v j
      ring
    rwa [heq] at h0
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hmul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (-(A⁻¹ *ᵥ b.ofLp))
  have hx₀_mul : ∀ i : Fin d, ∑ j : Fin d, A i j * x₀ j = -b i := fun i ↦ by
    have hmv : (A *ᵥ x₀.ofLp) i = (-b.ofLp) i := by
      change (A *ᵥ (-(A⁻¹ *ᵥ b.ofLp))) i = (-b.ofLp) i
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using hmv
  have hbx₀ : ∑ i : Fin d, b i * x₀ i = -quadForm A⁻¹ b := by
    simp only [x₀, Pi.neg_apply, Matrix.mulVec, dotProduct, quadForm_def]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_neg, neg_inj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change b i * (A⁻¹ i j * b j) = b i * A⁻¹ i j * b j
    ring
  have hqx₀ : quadForm A x₀ = quadForm A⁻¹ b := by
    calc quadForm A x₀
        = ∑ i : Fin d, x₀ i * ∑ j : Fin d, A i j * x₀ j := by
          rw [quadForm_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin d, x₀ i * (-b i) := by simp_rw [hx₀_mul]
      _ = -(∑ i : Fin d, b i * x₀ i) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = quadForm A⁻¹ b := by rw [hbx₀, neg_neg]
  have hdecomp : ∀ x : EuclideanSpace ℝ (Fin d),
      (1 / 2 : ℝ) * quadForm A x + ⟪b, x⟫_ℝ =
        (1 / 2 : ℝ) * quadForm A (x - x₀) - (1 / 2 : ℝ) * quadForm A⁻¹ b := fun x ↦ by
    have hx : x = x₀ + (x - x₀) := by abel
    have hq : quadForm A x = quadForm A x₀ +
        2 * (∑ i : Fin d, ∑ j : Fin d, x₀ i * A i j * (x - x₀) j) +
        quadForm A (x - x₀) := by
      conv_lhs => rw [hx]
      exact quadForm_add_symm hAsymm x₀ (x - x₀)
    have hcross : (∑ i : Fin d, ∑ j : Fin d, x₀ i * A i j * (x - x₀) j) =
        ∑ j : Fin d, (-b j) * (x j - x₀ j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hx₀_mul j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hAsymm i j]
      simp only [PiLp.sub_apply]
      ring
    have hin : ⟪b, x⟫_ℝ = (∑ j : Fin d, b j * (x j - x₀ j)) + ∑ j : Fin d, b j * x₀ j := by
      rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have hcancel : (∑ j : Fin d, (-b j) * (x j - x₀ j)) +
        (∑ j : Fin d, b j * (x j - x₀ j)) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ ↦ by ring
    rw [hq, hqx₀, hcross, hin, hbx₀]
    linarith
  have hbdd : BddBelow (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * quadForm A x + ⟪b, x⟫_ℝ) := by
    refine ⟨-(1 / 2 : ℝ) * quadForm A⁻¹ b, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    rw [hdecomp x]
    linarith [hAnonneg (x - x₀)]
  refine le_antisymm ?_ ?_
  · calc (⨅ x : EuclideanSpace ℝ (Fin d), ((1 / 2 : ℝ) * quadForm A x + ⟪b, x⟫_ℝ))
        ≤ (1 / 2 : ℝ) * quadForm A x₀ + ⟪b, x₀⟫_ℝ := ciInf_le hbdd x₀
      _ = -(1 / 2 : ℝ) * quadForm A⁻¹ b := by
          rw [hdecomp x₀, sub_self, quadForm_zero, mul_zero, zero_sub]
          ring
  · refine le_ciInf fun x ↦ ?_
    rw [hdecomp x]
    linarith [hAnonneg (x - x₀)]

end Papers.arxiv_2208_07996
