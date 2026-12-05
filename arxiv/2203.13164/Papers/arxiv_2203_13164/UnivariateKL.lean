module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre L. M. Levada, "On the
   Kullback-Leibler divergence between pairwise isotropic Gaussian-Markov random fields",
   arXiv:2203.13164 (v1), https://arxiv.org/abs/2203.13164. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13164.Defs
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian

import Mathlib.Probability.Moments.Variance

/-!
# Univariate Pairwise Isotropic GMRF Kullback–Leibler Divergence

This module formalizes Section 2.1 of Levada (`arXiv:2203.13164v1`), deriving the closed-form
Kullback–Leibler divergence `D_KL(p, q)` and symmetrized Kullback–Leibler divergence
`D_KL^{sym}(p, q)` between two univariate pairwise isotropic Gaussian-Markov random fields
(GMRFs), along with the Gaussian specialization at `β₁ = β₂ = 0`, nonnegativity under the
stationary GMRF innovation variance condition, and the patch covariance matrix decomposition
(`ρ` and `Σ⁻`) for `3 × 3` second-order neighborhoods (`Δ = 8`).

## Main declarations

* `Papers.«arxiv-2203.13164».univariateLocalLogRatio_eq`: pointwise expansion of the local
  conditional log-likelihood ratio `log (p(xᵢ | η, θ₁) / q(xᵢ | η, θ₂))`.
* `Papers.«arxiv-2203.13164».toReal_klDiv_univariateLocalConditionalLaw`: closed-form KL
  divergence between the local conditional Gaussian laws `p(· | x_η, θ₁)` and `q(· | x_η, θ₂)`.
* `Papers.«arxiv-2203.13164».integral_first_quad_eq`,
  `Papers.«arxiv-2203.13164».integral_sub_sq_center`,
  `Papers.«arxiv-2203.13164».integral_sub_mul_center_neighbor`,
  `Papers.«arxiv-2203.13164».integral_sub_mul_neighbors`,
  `Papers.«arxiv-2203.13164».integral_second_quad_eq`: second-moment and covariance expansions
  of the two conditional quadratic forms under `P`.
* `Papers.«arxiv-2203.13164».integral_univariateLocalLogRatio_eq_univariateGMRFKLDiv`: main
  closed-form formula for `D_KL(p, q)` in terms of site covariances.
* `Papers.«arxiv-2203.13164».univariateGMRFKLDiv_zero_beta_eq_toReal_klDiv_gaussianReal`:
  reduction to univariate Gaussian KL divergence when `β₁ = β₂ = 0`.
* `Papers.«arxiv-2203.13164».univariateGMRFKLDiv_nonneg_of_innovation_var`,
  `Papers.«arxiv-2203.13164».univariateGMRFKLDiv_nonneg_of_stationary`,
  `Papers.«arxiv-2203.13164».integral_univariateLocalLogRatio_nonneg_of_stationary`: reduction to
  a Gaussian KL formula and nonnegativity under innovation-variance, coupling-imbalance, and
  coupled stationary GMRF conditions.
* `Papers.«arxiv-2203.13164».half_add_univariateGMRFKLDiv_eq_sym`: closed-form identity for the
  symmetrized divergence `2⁻¹ * (D_KL(p, q) + D_KL(q, p))`.
* `Papers.«arxiv-2203.13164».vectorEntrySum_patchOffCenterRow`,
  `Papers.«arxiv-2203.13164».matrixEntrySum_patchDeletedSubmatrix`,
  `Papers.«arxiv-2203.13164».univariateGMRFKLDiv_eq_univariatePatchGMRFKLDiv`,
  `Papers.«arxiv-2203.13164».univariateGMRFSymKLDiv_eq_univariatePatchGMRFSymKLDiv`,
  `Papers.«arxiv-2203.13164».secondOrderPatchGMRFKLDiv_eq`: patch covariance matrix decomposition
  (`ρ` and `Σ⁻`) and specialization to `3 × 3` second-order neighborhoods (`Δ = 8`).

## Source correspondence

* Section 2.1, Equation `\label{eq:DKLpq}` (lines 246–249) in
  `ecrc-template.tex` (`arXiv:2203.13164v1`):
  `univariateLocalLogRatio_eq`, `toReal_klDiv_univariateLocalConditionalLaw`.
* Section 2.1, Equations (lines 253–287), `\label{eq:Ep2}`: `integral_first_quad_eq`,
  `integral_sub_sq_center`, `integral_sub_mul_center_neighbor`, `integral_sub_mul_neighbors`,
  `integral_second_quad_eq`.
* Section 2.1, Equations (lines 290–304):
  `integral_univariateLocalLogRatio_eq_univariateGMRFKLDiv`,
  `univariateGMRFKLDiv_zero_beta_eq_toReal_klDiv_gaussianReal`,
  `univariateGMRFKLDiv_nonneg_of_innovation_var`, `univariateGMRFKLDiv_nonneg_of_stationary`,
  `integral_univariateLocalLogRatio_nonneg_of_stationary`,
  `half_add_univariateGMRFKLDiv_eq_sym`.
* Section 2.1, Figure 2 (`matriz_covariancia.pdf`) and patch entry-sum KL formulas
  (lines 306–327): `vectorEntrySum_patchOffCenterRow`, `matrixEntrySum_patchDeletedSubmatrix`,
  `univariateGMRFKLDiv_eq_univariatePatchGMRFKLDiv`,
  `univariateGMRFSymKLDiv_eq_univariatePatchGMRFSymKLDiv`,
  `integral_univariateLocalLogRatio_eq_univariatePatchGMRFKLDiv`, `secondOrderPatchGMRFKLDiv_eq`,
  `secondOrderPatchGMRFKLDiv_apply`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Papers.arxiv_2203_13164

/-! ### Pointwise Log-Likelihood Ratio and Local Conditional Gaussian KL Divergence -/

section PointwiseLogRatio

variable {V : Type*}

/-- Pointwise expansion of the univariate GMRF local conditional log-likelihood ratio
`log (p(xᵢ | η, θ₁) / q(xᵢ | η, θ₂))` (Equation `\label{eq:DKLpq}`). -/
theorem univariateLocalLogRatio_eq (η : Finset V) (μ₁ : ℝ) {v₁ : ℝ≥0} (hv₁ : v₁ ≠ 0)
    (β₁ μ₂ : ℝ) {v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0) (β₂ : ℝ) (i : V) (x : V → ℝ) :
    univariateLocalLogRatio η μ₁ v₁ β₁ μ₂ v₂ β₂ i x =
      Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) +
        (1 / (2 * (v₂ : ℝ))) * (x i - μ₂ - β₂ * ∑ j ∈ η, (x j - μ₂)) ^ 2 -
        (1 / (2 * (v₁ : ℝ))) * (x i - μ₁ - β₁ * ∑ j ∈ η, (x j - μ₁)) ^ 2 := by
  have hv₁_pos : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂_pos : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hr₁_pos : 0 < Real.sqrt (v₁ : ℝ) := Real.sqrt_pos.mpr hv₁_pos
  have hr₂_pos : 0 < Real.sqrt (v₂ : ℝ) := Real.sqrt_pos.mpr hv₂_pos
  rw [univariateLocalLogRatio_def, univariateLocalConditionalPDF_def,
    univariateLocalConditionalPDF_def, univariateLocalMean_def, univariateLocalMean_def,
    gaussianPDFReal_def, gaussianPDFReal_def]
  dsimp only
  have hdiv :
      ((Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹ *
          Real.exp (-(x i - (μ₁ + β₁ * ∑ j ∈ η, (x j - μ₁))) ^ 2 / (2 * (v₁ : ℝ)))) /
        ((Real.sqrt (2 * Real.pi * (v₂ : ℝ)))⁻¹ *
          Real.exp (-(x i - (μ₂ + β₂ * ∑ j ∈ η, (x j - μ₂))) ^ 2 / (2 * (v₂ : ℝ)))) =
        (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) *
          Real.exp ((1 / (2 * (v₂ : ℝ))) * (x i - μ₂ - β₂ * ∑ j ∈ η, (x j - μ₂)) ^ 2 -
            (1 / (2 * (v₁ : ℝ))) * (x i - μ₁ - β₁ * ∑ j ∈ η, (x j - μ₁)) ^ 2) := by
    have hsqrt :
        Real.sqrt (2 * Real.pi * (v₂ : ℝ)) / Real.sqrt (2 * Real.pi * (v₁ : ℝ)) =
          Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) (v₂ : ℝ),
        Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) (v₁ : ℝ)]
      have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hpi_ne, hr₁_pos.ne']
    rw [div_eq_mul_inv, mul_inv, inv_inv, ← mul_assoc, mul_right_comm _ (Real.exp _),
      ← div_eq_inv_mul, hsqrt, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hdiv, Real.log_mul (div_pos hr₂_pos hr₁_pos).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Closed-form Kullback–Leibler divergence between the local conditional Gaussian laws
`univariateLocalConditionalLaw η μ₁ v₁ β₁ x` and `univariateLocalConditionalLaw η μ₂ v₂ β₂ x`
for a fixed neighborhood configuration `x`. -/
theorem toReal_klDiv_univariateLocalConditionalLaw (η : Finset V) (μ₁ : ℝ) {v₁ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (β₁ μ₂ : ℝ) {v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0) (β₂ : ℝ) (x : V → ℝ) :
    (InformationTheory.klDiv (univariateLocalConditionalLaw η μ₁ v₁ β₁ x)
      (univariateLocalConditionalLaw η μ₂ v₂ β₂ x)).toReal =
      2⁻¹ * (Real.log ((v₂ : ℝ) / v₁) +
        ((v₁ : ℝ) + (univariateLocalMean η μ₁ β₁ x - univariateLocalMean η μ₂ β₂ x) ^ 2) / v₂ -
        1) := by
  rw [univariateLocalConditionalLaw_def, univariateLocalConditionalLaw_def]
  exact InformationTheory.toReal_klDiv_gaussianReal _ _ hv₁ hv₂

end PointwiseLogRatio

/-! ### Second-Moment and Covariance Expansions of the Conditional Quadratic Forms -/

section MomentExpansions

variable {V : Type*}

private lemma memLp_sub_const {P : Measure (V → ℝ)} [IsProbabilityMeasure P] {u : V}
    (hLp : MemLp (fun x ↦ x u) 2 P) (c : ℝ) :
    MemLp (fun x ↦ x u - c) 2 P :=
  hLp.sub (memLp_const c)

private lemma memLp_finsetSum_fn {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ j ∈ s, MemLp (f j) 2 μ) :
    MemLp (fun x ↦ ∑ j ∈ s, f j x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_finsetSum_fn {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ j ∈ s, Integrable (f j) μ) :
    Integrable (fun x ↦ ∑ j ∈ s, f j x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finsetSum_fn {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ j ∈ s, Integrable (f j) μ) :
    ∫ x, ∑ j ∈ s, f j x ∂μ = ∑ j ∈ s, ∫ x, f j x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum_fn s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_sub_eq_zero {P : Measure (V → ℝ)} [IsProbabilityMeasure P] {u : V}
    {μ₁ : ℝ} (hLp : MemLp (fun x ↦ x u) 2 P) (hmean : ∫ x, x u ∂P = μ₁) :
    ∫ x, (x u - μ₁) ∂P = 0 := by
  rw [integral_sub (hLp.integrable one_le_two) (integrable_const μ₁), hmean, integral_const,
    probReal_univ, one_smul, sub_self]

private lemma integrable_sub_mul_sub {P : Measure (V → ℝ)} [IsProbabilityMeasure P] {u w : V}
    (hLpu : MemLp (fun x ↦ x u) 2 P) (hLpw : MemLp (fun x ↦ x w) 2 P) (c₁ c₂ : ℝ) :
    Integrable (fun x ↦ (x u - c₁) * (x w - c₂)) P :=
  (memLp_sub_const hLpu c₁).integrable_mul (memLp_sub_const hLpw c₂)

private lemma integral_sub_mul_eq_covariance {P : Measure (V → ℝ)}
    {u w : V} {μ₁ : ℝ} (hmeanu : ∫ x, x u ∂P = μ₁) (hmeanw : ∫ x, x w ∂P = μ₁) :
    ∫ x, (x u - μ₁) * (x w - μ₁) ∂P = cov[fun x ↦ x u, fun x ↦ x w; P] := by
  rw [covariance, hmeanu, hmeanw]

private lemma integral_sub_mul_shift {P : Measure (V → ℝ)} [IsProbabilityMeasure P]
    {u w : V} {μ₁ : ℝ} (hLpu : MemLp (fun x ↦ x u) 2 P) (hLpw : MemLp (fun x ↦ x w) 2 P)
    (hmeanu : ∫ x, x u ∂P = μ₁) (hmeanw : ∫ x, x w ∂P = μ₁) (μ₂ : ℝ) :
    ∫ x, (x u - μ₂) * (x w - μ₂) ∂P = cov[fun x ↦ x u, fun x ↦ x w; P] + (μ₁ - μ₂) ^ 2 := by
  have h1 : Integrable (fun x ↦ (x u - μ₁) * (x w - μ₁)) P :=
    integrable_sub_mul_sub hLpu hLpw μ₁ μ₁
  have h2 : Integrable (fun x ↦ (μ₁ - μ₂) * (x u - μ₁)) P :=
    ((memLp_sub_const hLpu μ₁).integrable one_le_two).const_mul (μ₁ - μ₂)
  have h3 : Integrable (fun x ↦ (μ₁ - μ₂) * (x w - μ₁)) P :=
    ((memLp_sub_const hLpw μ₁).integrable one_le_two).const_mul (μ₁ - μ₂)
  have h4 : Integrable (fun _ : V → ℝ ↦ (μ₁ - μ₂) ^ 2) P := integrable_const _
  have hpt : (fun x : V → ℝ ↦ (x u - μ₂) * (x w - μ₂)) =
      fun x : V → ℝ ↦ ((x u - μ₁) * (x w - μ₁) + (μ₁ - μ₂) * (x u - μ₁)) +
        ((μ₁ - μ₂) * (x w - μ₁) + (μ₁ - μ₂) ^ 2) := by
    ext x
    ring
  rw [hpt, integral_add (by exact h1.add h2) (by exact h3.add h4),
    integral_add h1 h2, integral_add h3 h4,
    integral_const_mul, integral_const_mul, integral_sub_eq_zero hLpu hmeanu,
    integral_sub_eq_zero hLpw hmeanw, integral_const, probReal_univ, one_smul,
    integral_sub_mul_eq_covariance hmeanu hmeanw]
  ring

private lemma integrable_localResidual_sq [DecidableEq V] {P : Measure (V → ℝ)}
    [IsProbabilityMeasure P] (η : Finset V) (i : V)
    (hLp : ∀ u ∈ insert i η, MemLp (fun x ↦ x u) 2 P) (μ β : ℝ) :
    Integrable (fun x ↦ (x i - μ - β * ∑ j ∈ η, (x j - μ)) ^ 2) P := by
  have hi : MemLp (fun x ↦ x i - μ) 2 P := memLp_sub_const (hLp i (by simp)) μ
  have hsum : MemLp (fun x ↦ ∑ j ∈ η, (x j - μ)) 2 P :=
    memLp_finsetSum_fn η fun j hj ↦ memLp_sub_const (hLp j (by simp [hj])) μ
  have hres : MemLp (fun x ↦ (x i - μ) - β * ∑ j ∈ η, (x j - μ)) 2 P :=
    hi.sub (hsum.const_mul β)
  simpa only [sub_sub] using hres.integrable_sq

/-- Expansion of the first quadratic expectation
`E_P[(xᵢ - μ₁ - β₁ ∑_{j ∈ η} (xⱼ - μ₁))²]` in terms of `v₁ = Var(xᵢ)` and covariances
`σ_{ij}`, `σ_{jk}` under `P` (Section 2.1, line 254). -/
theorem integral_first_quad_eq [DecidableEq V] {P : Measure (V → ℝ)} [IsProbabilityMeasure P]
    (η : Finset V) (μ₁ : ℝ) {v₁ : ℝ≥0} (β₁ : ℝ) (i : V)
    (hLp : ∀ u ∈ insert i η, MemLp (fun x ↦ x u) 2 P)
    (hmean : ∀ u ∈ insert i η, ∫ x, x u ∂P = μ₁)
    (hvar : Var[fun x ↦ x i; P] = v₁) :
    ∫ x, (x i - μ₁ - β₁ * ∑ j ∈ η, (x j - μ₁)) ^ 2 ∂P =
      (v₁ : ℝ) - 2 * β₁ * ∑ j ∈ η, cov[fun x ↦ x i, fun x ↦ x j; P] +
        β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, cov[fun x ↦ x j, fun x ↦ x k; P] := by
  have hi_Lp : MemLp (fun x ↦ x i) 2 P := hLp i (by simp)
  have hi_int : Integrable (fun x ↦ (x i - μ₁) ^ 2) P :=
    (memLp_sub_const hi_Lp μ₁).integrable_sq
  have h_ij_int : ∀ j ∈ η, Integrable (fun x ↦ (x i - μ₁) * (x j - μ₁)) P := fun j hj ↦
    integrable_sub_mul_sub hi_Lp (hLp j (by simp [hj])) μ₁ μ₁
  have h_jk_int : ∀ j ∈ η, ∀ k ∈ η, Integrable (fun x ↦ (x j - μ₁) * (x k - μ₁)) P :=
    fun j hj k hk ↦ integrable_sub_mul_sub (hLp j (by simp [hj])) (hLp k (by simp [hk])) μ₁ μ₁
  have hpt : (fun x : V → ℝ ↦ (x i - μ₁ - β₁ * ∑ j ∈ η, (x j - μ₁)) ^ 2) =
      fun x : V → ℝ ↦ ((x i - μ₁) ^ 2 - 2 * β₁ * ∑ j ∈ η, (x i - μ₁) * (x j - μ₁)) +
        β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, (x j - μ₁) * (x k - μ₁) := by
    ext x
    have h1 : (x i - μ₁) * ∑ j ∈ η, (x j - μ₁) = ∑ j ∈ η, (x i - μ₁) * (x j - μ₁) :=
      Finset.mul_sum η _ _
    have h2 : (∑ j ∈ η, (x j - μ₁)) ^ 2 = ∑ j ∈ η, ∑ k ∈ η, (x j - μ₁) * (x k - μ₁) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
    calc (x i - μ₁ - β₁ * ∑ j ∈ η, (x j - μ₁)) ^ 2
        = (x i - μ₁) ^ 2 - 2 * β₁ * ((x i - μ₁) * ∑ j ∈ η, (x j - μ₁)) +
            β₁ ^ 2 * (∑ j ∈ η, (x j - μ₁)) ^ 2 := by ring
      _ = ((x i - μ₁) ^ 2 - 2 * β₁ * ∑ j ∈ η, (x i - μ₁) * (x j - μ₁)) +
            β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, (x j - μ₁) * (x k - μ₁) := by rw [h1, h2]
  have hsum1 : Integrable (fun x ↦ 2 * β₁ * ∑ j ∈ η, (x i - μ₁) * (x j - μ₁)) P :=
    (integrable_finsetSum_fn η h_ij_int).const_mul (2 * β₁)
  have hsum2 : Integrable (fun x ↦ β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, (x j - μ₁) * (x k - μ₁)) P :=
    (integrable_finsetSum_fn η fun j hj ↦ integrable_finsetSum_fn η (h_jk_int j hj)).const_mul
      (β₁ ^ 2)
  rw [hpt, integral_add (by exact hi_int.sub hsum1) hsum2, integral_sub hi_int hsum1,
    integral_const_mul, integral_const_mul, integral_finsetSum_fn η h_ij_int,
    integral_finsetSum_fn η fun j hj ↦ integrable_finsetSum_fn η (h_jk_int j hj)]
  have hvar_eq : ∫ x, (x i - μ₁) ^ 2 ∂P = (v₁ : ℝ) := by
    rw [← hvar, variance_eq_integral hi_Lp.aemeasurable, hmean i (by simp)]
  rw [hvar_eq]
  congr 1
  · congr 2
    refine Finset.sum_congr (M := ℝ) rfl fun j hj ↦ ?_
    exact integral_sub_mul_eq_covariance (hmean i (by simp)) (hmean j (by simp [hj]))
  · congr 1
    refine Finset.sum_congr (M := ℝ) rfl fun j hj ↦ ?_
    rw [integral_finsetSum_fn η (h_jk_int j hj)]
    refine Finset.sum_congr (M := ℝ) rfl fun k hk ↦ ?_
    exact integral_sub_mul_eq_covariance (hmean j (by simp [hj])) (hmean k (by simp [hk]))

/-- Shifted second-moment identity `E_P[(xᵢ - μ₂)²] = v₁ + (μ₁ - μ₂)²` (Section 2.1,
line 265). -/
theorem integral_sub_sq_center {P : Measure (V → ℝ)} [IsProbabilityMeasure P] {i : V}
    {μ₁ : ℝ} {v₁ : ℝ≥0} (hLp : MemLp (fun x ↦ x i) 2 P) (hmean : ∫ x, x i ∂P = μ₁)
    (hvar : Var[fun x ↦ x i; P] = v₁) (μ₂ : ℝ) :
    ∫ x, (x i - μ₂) ^ 2 ∂P = (v₁ : ℝ) + (μ₁ - μ₂) ^ 2 := by
  have hsq : (fun x : V → ℝ ↦ (x i - μ₂) ^ 2) = fun x : V → ℝ ↦ (x i - μ₂) * (x i - μ₂) := by
    ext x
    ring
  rw [hsq, integral_sub_mul_shift hLp hLp hmean hmean μ₂, covariance_self hLp.aemeasurable, hvar]

/-- Shifted cross-moment identity `E_P[(xᵢ - μ₂)(xⱼ - μ₂)] = σ_{ij} + (μ₁ - μ₂)²`
(Section 2.1, line 271). -/
theorem integral_sub_mul_center_neighbor {P : Measure (V → ℝ)} [IsProbabilityMeasure P] {i j : V}
    {μ₁ : ℝ} (hLpi : MemLp (fun x ↦ x i) 2 P) (hLpj : MemLp (fun x ↦ x j) 2 P)
    (hmeani : ∫ x, x i ∂P = μ₁) (hmeanj : ∫ x, x j ∂P = μ₁) (μ₂ : ℝ) :
    ∫ x, (x i - μ₂) * (x j - μ₂) ∂P = cov[fun x ↦ x i, fun x ↦ x j; P] + (μ₁ - μ₂) ^ 2 :=
  integral_sub_mul_shift hLpi hLpj hmeani hmeanj μ₂

/-- Shifted neighbor cross-moment identity `E_P[(xⱼ - μ₂)(xₖ - μ₂)] = σ_{jk} + (μ₁ - μ₂)²`
(Section 2.1, line 275). -/
theorem integral_sub_mul_neighbors {P : Measure (V → ℝ)} [IsProbabilityMeasure P] {j k : V}
    {μ₁ : ℝ} (hLpj : MemLp (fun x ↦ x j) 2 P) (hLpk : MemLp (fun x ↦ x k) 2 P)
    (hmeanj : ∫ x, x j ∂P = μ₁) (hmeank : ∫ x, x k ∂P = μ₁) (μ₂ : ℝ) :
    ∫ x, (x j - μ₂) * (x k - μ₂) ∂P = cov[fun x ↦ x j, fun x ↦ x k; P] + (μ₁ - μ₂) ^ 2 :=
  integral_sub_mul_shift hLpj hLpk hmeanj hmeank μ₂

/-- Expansion of the second quadratic expectation
`E_P[(xᵢ - μ₂ - β₂ ∑_{j ∈ η} (xⱼ - μ₂))²]` combining the variance, covariances, and shifted
mean factor `(μ₁ - μ₂)² (1 - Δ β₂)²` (Equation `\label{eq:Ep2}`, line 287). -/
theorem integral_second_quad_eq [DecidableEq V] {P : Measure (V → ℝ)} [IsProbabilityMeasure P]
    (η : Finset V) (μ₁ : ℝ) {v₁ : ℝ≥0} (μ₂ β₂ : ℝ) (i : V)
    (hLp : ∀ u ∈ insert i η, MemLp (fun x ↦ x u) 2 P)
    (hmean : ∀ u ∈ insert i η, ∫ x, x u ∂P = μ₁)
    (hvar : Var[fun x ↦ x i; P] = v₁) :
    ∫ x, (x i - μ₂ - β₂ * ∑ j ∈ η, (x j - μ₂)) ^ 2 ∂P =
      ((v₁ : ℝ) - 2 * β₂ * ∑ j ∈ η, cov[fun x ↦ x i, fun x ↦ x j; P] +
          β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, cov[fun x ↦ x j, fun x ↦ x k; P]) +
        (μ₁ - μ₂) ^ 2 * (1 - (η.card : ℝ) * β₂) ^ 2 := by
  have hi_Lp : MemLp (fun x ↦ x i) 2 P := hLp i (by simp)
  have hi_int : Integrable (fun x ↦ (x i - μ₂) ^ 2) P :=
    (memLp_sub_const hi_Lp μ₂).integrable_sq
  have h_ij_int : ∀ j ∈ η, Integrable (fun x ↦ (x i - μ₂) * (x j - μ₂)) P := fun j hj ↦
    integrable_sub_mul_sub hi_Lp (hLp j (by simp [hj])) μ₂ μ₂
  have h_jk_int : ∀ j ∈ η, ∀ k ∈ η, Integrable (fun x ↦ (x j - μ₂) * (x k - μ₂)) P :=
    fun j hj k hk ↦ integrable_sub_mul_sub (hLp j (by simp [hj])) (hLp k (by simp [hk])) μ₂ μ₂
  have hpt : (fun x : V → ℝ ↦ (x i - μ₂ - β₂ * ∑ j ∈ η, (x j - μ₂)) ^ 2) =
      fun x : V → ℝ ↦ ((x i - μ₂) ^ 2 - 2 * β₂ * ∑ j ∈ η, (x i - μ₂) * (x j - μ₂)) +
        β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, (x j - μ₂) * (x k - μ₂) := by
    ext x
    have h1 : (x i - μ₂) * ∑ j ∈ η, (x j - μ₂) = ∑ j ∈ η, (x i - μ₂) * (x j - μ₂) :=
      Finset.mul_sum η _ _
    have h2 : (∑ j ∈ η, (x j - μ₂)) ^ 2 = ∑ j ∈ η, ∑ k ∈ η, (x j - μ₂) * (x k - μ₂) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
    calc (x i - μ₂ - β₂ * ∑ j ∈ η, (x j - μ₂)) ^ 2
        = (x i - μ₂) ^ 2 - 2 * β₂ * ((x i - μ₂) * ∑ j ∈ η, (x j - μ₂)) +
            β₂ ^ 2 * (∑ j ∈ η, (x j - μ₂)) ^ 2 := by ring
      _ = ((x i - μ₂) ^ 2 - 2 * β₂ * ∑ j ∈ η, (x i - μ₂) * (x j - μ₂)) +
            β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, (x j - μ₂) * (x k - μ₂) := by rw [h1, h2]
  have hsum1 : Integrable (fun x ↦ 2 * β₂ * ∑ j ∈ η, (x i - μ₂) * (x j - μ₂)) P :=
    (integrable_finsetSum_fn η h_ij_int).const_mul (2 * β₂)
  have hsum2 : Integrable (fun x ↦ β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, (x j - μ₂) * (x k - μ₂)) P :=
    (integrable_finsetSum_fn η fun j hj ↦ integrable_finsetSum_fn η (h_jk_int j hj)).const_mul
      (β₂ ^ 2)
  rw [hpt, integral_add (by exact hi_int.sub hsum1) hsum2, integral_sub hi_int hsum1,
    integral_const_mul, integral_const_mul, integral_finsetSum_fn η h_ij_int,
    integral_finsetSum_fn η fun j hj ↦ integrable_finsetSum_fn η (h_jk_int j hj),
    integral_sub_sq_center hi_Lp (hmean i (by simp)) hvar μ₂]
  have hsum_ij : ∑ j ∈ η, ∫ x, (x i - μ₂) * (x j - μ₂) ∂P =
      (∑ j ∈ η, cov[fun x ↦ x i, fun x ↦ x j; P]) + (η.card : ℝ) * (μ₁ - μ₂) ^ 2 := by
    calc ∑ j ∈ η, ∫ x, (x i - μ₂) * (x j - μ₂) ∂P
        = ∑ j ∈ η, (cov[fun x ↦ x i, fun x ↦ x j; P] + (μ₁ - μ₂) ^ 2) :=
          Finset.sum_congr rfl fun j hj ↦
            integral_sub_mul_center_neighbor hi_Lp (hLp j (by simp [hj]))
              (hmean i (by simp)) (hmean j (by simp [hj])) μ₂
      _ = (∑ j ∈ η, cov[fun x ↦ x i, fun x ↦ x j; P]) + ∑ _j ∈ η, (μ₁ - μ₂) ^ 2 :=
          Finset.sum_add_distrib
      _ = (∑ j ∈ η, cov[fun x ↦ x i, fun x ↦ x j; P]) + (η.card : ℝ) * (μ₁ - μ₂) ^ 2 := by
          simp
  have hsum_jk : ∑ j ∈ η, ∫ x, ∑ k ∈ η, (x j - μ₂) * (x k - μ₂) ∂P =
      (∑ j ∈ η, ∑ k ∈ η, cov[fun x ↦ x j, fun x ↦ x k; P]) +
        (η.card : ℝ) * ((η.card : ℝ) * (μ₁ - μ₂) ^ 2) := by
    calc ∑ j ∈ η, ∫ x, ∑ k ∈ η, (x j - μ₂) * (x k - μ₂) ∂P
        = ∑ j ∈ η, ∑ k ∈ η, (cov[fun x ↦ x j, fun x ↦ x k; P] + (μ₁ - μ₂) ^ 2) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [integral_finsetSum_fn η (h_jk_int j hj)]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          exact integral_sub_mul_neighbors (hLp j (by simp [hj])) (hLp k (by simp [hk]))
            (hmean j (by simp [hj])) (hmean k (by simp [hk])) μ₂
      _ = ∑ j ∈ η, ((∑ k ∈ η, cov[fun x ↦ x j, fun x ↦ x k; P]) +
            (η.card : ℝ) * (μ₁ - μ₂) ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_add_distrib]
          simp
      _ = (∑ j ∈ η, ∑ k ∈ η, cov[fun x ↦ x j, fun x ↦ x k; P]) +
            (η.card : ℝ) * ((η.card : ℝ) * (μ₁ - μ₂) ^ 2) := by
          rw [Finset.sum_add_distrib]
          simp
  rw [hsum_ij, hsum_jk]
  ring

end MomentExpansions

/-! ### Closed-Form Univariate GMRF KL Divergence, Special Cases, and Symmetrization -/

section MainKLTheorems

variable {V : Type*}

/-- Main closed-form Kullback–Leibler divergence formula between two univariate pairwise
isotropic GMRFs (Section 2.1, line 291). -/
theorem integral_univariateLocalLogRatio_eq_univariateGMRFKLDiv [DecidableEq V]
    {P : Measure (V → ℝ)} [IsProbabilityMeasure P] (η : Finset V) (μ₁ : ℝ) {v₁ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (β₁ μ₂ : ℝ) {v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0) (β₂ : ℝ) (i : V)
    (hLp : ∀ u ∈ insert i η, MemLp (fun x ↦ x u) 2 P)
    (hmean : ∀ u ∈ insert i η, ∫ x, x u ∂P = μ₁)
    (hvar : Var[fun x ↦ x i; P] = v₁) :
    ∫ x, univariateLocalLogRatio η μ₁ v₁ β₁ μ₂ v₂ β₂ i x ∂P =
      univariateGMRFKLDiv η μ₁ v₁ β₁ μ₂ v₂ β₂
        (fun u w ↦ cov[fun x ↦ x u, fun x ↦ x w; P]) i := by
  have h1 : Integrable (fun x ↦ (x i - μ₁ - β₁ * ∑ j ∈ η, (x j - μ₁)) ^ 2) P :=
    integrable_localResidual_sq η i hLp μ₁ β₁
  have h2 : Integrable (fun x ↦ (x i - μ₂ - β₂ * ∑ j ∈ η, (x j - μ₂)) ^ 2) P :=
    integrable_localResidual_sq η i hLp μ₂ β₂
  have hc : Integrable (fun _ : V → ℝ ↦ Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ))) P :=
    integrable_const _
  simp_rw [univariateLocalLogRatio_eq η μ₁ hv₁ β₁ μ₂ hv₂ β₂ i]
  rw [integral_sub (by exact hc.add (h2.const_mul _)) (by exact h1.const_mul _),
    integral_add hc (by exact h2.const_mul _),
    integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul,
    integral_first_quad_eq η μ₁ β₁ i hLp hmean hvar,
    integral_second_quad_eq η μ₁ μ₂ β₂ i hLp hmean hvar,
    univariateGMRFKLDiv_def]
  ring

/-- When `β₁ = 0` and `β₂ = 0`, `univariateGMRFKLDiv` reduces to the Kullback–Leibler
divergence between two univariate Gaussian distributions `N(μ₁, v₁)` and `N(μ₂, v₂)`
(Section 2.1, line 294). -/
theorem univariateGMRFKLDiv_zero_beta_eq_toReal_klDiv_gaussianReal (η : Finset V) (μ₁ : ℝ)
    {v₁ : ℝ≥0} (hv₁ : v₁ ≠ 0) (μ₂ : ℝ) {v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0) (σ : V → V → ℝ) (i : V) :
    univariateGMRFKLDiv η μ₁ v₁ 0 μ₂ v₂ 0 σ i =
      (InformationTheory.klDiv (ProbabilityTheory.gaussianReal μ₁ v₁)
        (ProbabilityTheory.gaussianReal μ₂ v₂)).toReal := by
  have hv₁_ne : (v₁ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv₁
  have hlog : Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) =
      2⁻¹ * Real.log ((v₂ : ℝ) / (v₁ : ℝ)) := by
    rw [← Real.sqrt_div (NNReal.coe_nonneg v₂),
      Real.log_sqrt (div_nonneg (NNReal.coe_nonneg v₂) (NNReal.coe_nonneg v₁))]
    ring
  rw [univariateGMRFKLDiv_def, InformationTheory.toReal_klDiv_gaussianReal μ₁ μ₂ hv₁ hv₂, hlog]
  simp only [mul_zero, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero, one_mul,
    pow_two]
  field_simp [hv₁_ne]
  ring

/-- Under the stationary GMRF innovation variance condition
`(v₁ : ℝ) - 2 * β₁ * ∑ j ∈ η, σ i j + β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σ j k = (v₁ : ℝ)` with matching
coupling `β₂ = β₁`, `univariateGMRFKLDiv` collapses to the Gaussian KL formula between
`N(μ₁, v₁)` and `N(μ₂ + (μ₁ - μ₂) * Δ * β₂, v₂)` and is therefore nonnegative. -/
theorem univariateGMRFKLDiv_nonneg_of_innovation_var (η : Finset V) (μ₁ : ℝ) {v₁ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (β₁ μ₂ : ℝ) {v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0) (β₂ : ℝ) (σ : V → V → ℝ) (i : V)
    (hinnov : (v₁ : ℝ) - 2 * β₁ * ∑ j ∈ η, σ i j + β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σ j k = (v₁ : ℝ))
    (hβ : β₂ = β₁) :
    univariateGMRFKLDiv η μ₁ v₁ β₁ μ₂ v₂ β₂ σ i =
      2⁻¹ * (Real.log ((v₂ : ℝ) / v₁) +
        ((v₁ : ℝ) + (μ₁ - μ₂) ^ 2 * (1 - (η.card : ℝ) * β₂) ^ 2) / v₂ - 1) ∧
      0 ≤ univariateGMRFKLDiv η μ₁ v₁ β₁ μ₂ v₂ β₂ σ i := by
  have hv₁_ne : (v₁ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv₁
  have hlog : Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) =
      2⁻¹ * Real.log ((v₂ : ℝ) / (v₁ : ℝ)) := by
    rw [← Real.sqrt_div (NNReal.coe_nonneg v₂),
      Real.log_sqrt (div_nonneg (NNReal.coe_nonneg v₂) (NNReal.coe_nonneg v₁))]
    ring
  have heq : univariateGMRFKLDiv η μ₁ v₁ β₁ μ₂ v₂ β₂ σ i =
      2⁻¹ * (Real.log ((v₂ : ℝ) / v₁) +
        ((v₁ : ℝ) + (μ₁ - μ₂) ^ 2 * (1 - (η.card : ℝ) * β₂) ^ 2) / v₂ - 1) := by
    rw [univariateGMRFKLDiv_def, hβ, hinnov, hlog]
    field_simp [hv₁_ne]
    ring
  refine ⟨heq, ?_⟩
  have hkl :
      (InformationTheory.klDiv (ProbabilityTheory.gaussianReal μ₁ v₁)
        (ProbabilityTheory.gaussianReal (μ₂ + (μ₁ - μ₂) * (η.card : ℝ) * β₂) v₂)).toReal =
        2⁻¹ * (Real.log ((v₂ : ℝ) / v₁) +
          ((v₁ : ℝ) + (μ₁ - μ₂) ^ 2 * (1 - (η.card : ℝ) * β₂) ^ 2) / v₂ - 1) := by
    rw [InformationTheory.toReal_klDiv_gaussianReal _ _ hv₁ hv₂]
    congr 2
    ring
  rw [heq, ← hkl]
  exact ENNReal.toReal_nonneg

/-- Nonnegativity of `univariateGMRFKLDiv` whenever the variance-weighted coupling quadratic
terms satisfy
`(v₂ : ℝ) * (-2 * β₁ * ∑ j ∈ η, σ i j + β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σ j k) ≤ (v₁ : ℝ) * (-2 * β₂
* ∑ j ∈ η, σ i j + β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σ j k)`.
Because `univariateGMRFKLDiv` follows Section 2.1 in substituting `Var[xᵢ; P] = v₁`, this
criterion applies without forcing `β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σ j k = 0`; see
`integral_univariateLocalLogRatio_nonneg_of_stationary` for unconditional nonnegativity of the
expected local log-likelihood ratio under a coupled stationary GMRF whose marginal variance
exceeds its innovation variance `v₁`. -/
theorem univariateGMRFKLDiv_nonneg_of_stationary (η : Finset V) (μ₁ : ℝ) {v₁ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (β₁ μ₂ : ℝ) {v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0) (β₂ : ℝ) (σ : V → V → ℝ) (i : V)
    (hquad :
      (v₂ : ℝ) * (-2 * β₁ * ∑ j ∈ η, σ i j + β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σ j k) ≤
        (v₁ : ℝ) * (-2 * β₂ * ∑ j ∈ η, σ i j + β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σ j k)) :
    0 ≤ univariateGMRFKLDiv η μ₁ v₁ β₁ μ₂ v₂ β₂ σ i := by
  have hv₁_pos : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂_pos : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hlog : Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) =
      2⁻¹ * Real.log ((v₂ : ℝ) / (v₁ : ℝ)) := by
    rw [← Real.sqrt_div (NNReal.coe_nonneg v₂),
      Real.log_sqrt (div_nonneg (NNReal.coe_nonneg v₂) (NNReal.coe_nonneg v₁))]
    ring
  have hkl_nonneg :
      0 ≤ 2⁻¹ * (Real.log ((v₂ : ℝ) / v₁) +
        ((v₁ : ℝ) + (μ₁ - μ₂) ^ 2 * (1 - (η.card : ℝ) * β₂) ^ 2) / v₂ - 1) := by
    have hkl :
        (InformationTheory.klDiv (ProbabilityTheory.gaussianReal μ₁ v₁)
          (ProbabilityTheory.gaussianReal (μ₂ + (μ₁ - μ₂) * (η.card : ℝ) * β₂) v₂)).toReal =
          2⁻¹ * (Real.log ((v₂ : ℝ) / v₁) +
            ((v₁ : ℝ) + (μ₁ - μ₂) ^ 2 * (1 - (η.card : ℝ) * β₂) ^ 2) / v₂ - 1) := by
      rw [InformationTheory.toReal_klDiv_gaussianReal _ _ hv₁ hv₂]
      congr 2
      ring
    rw [← hkl]
    exact ENNReal.toReal_nonneg
  have hdiff :
      univariateGMRFKLDiv η μ₁ v₁ β₁ μ₂ v₂ β₂ σ i =
        2⁻¹ * (Real.log ((v₂ : ℝ) / v₁) +
          ((v₁ : ℝ) + (μ₁ - μ₂) ^ 2 * (1 - (η.card : ℝ) * β₂) ^ 2) / v₂ - 1) +
          ((v₁ : ℝ) * (-2 * β₂ * ∑ j ∈ η, σ i j + β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σ j k) -
            (v₂ : ℝ) * (-2 * β₁ * ∑ j ∈ η, σ i j + β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σ j k)) /
            (2 * (v₁ : ℝ) * (v₂ : ℝ)) := by
    rw [univariateGMRFKLDiv_def, hlog]
    field_simp [hv₁_pos.ne', hv₂_pos.ne']
    ring
  rw [hdiff]
  have hextra :
      0 ≤ ((v₁ : ℝ) * (-2 * β₂ * ∑ j ∈ η, σ i j + β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σ j k) -
          (v₂ : ℝ) * (-2 * β₁ * ∑ j ∈ η, σ i j + β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σ j k)) /
          (2 * (v₁ : ℝ) * (v₂ : ℝ)) :=
    div_nonneg (sub_nonneg.mpr hquad) (by positivity)
  linarith

/-- Nonnegativity of the expected local conditional log-likelihood ratio under a stationary GMRF
law `P` whose conditional (innovation) variance equals `v₁` and whose site-neighbor covariances
satisfy the normal equation
`∑ j ∈ η, cov[xᵢ, xⱼ; P] = β₁ * ∑ j ∈ η, ∑ k ∈ η, cov[xⱼ, xₖ; P]`.
Unlike `univariateGMRFKLDiv` (which follows Section 2.1 in setting `Var[xᵢ; P] = v₁`), this
theorem does not constrain the marginal variance `Var[xᵢ; P]` to equal `v₁`, so it applies to
non-degenerate coupled stationary GMRFs with `β₁ ≠ 0` and
`0 < ∑ j ∈ η, ∑ k ∈ η, cov[xⱼ, xₖ; P]`. -/
theorem integral_univariateLocalLogRatio_nonneg_of_stationary [DecidableEq V]
    {P : Measure (V → ℝ)} [IsProbabilityMeasure P] (η : Finset V) (μ₁ : ℝ) {v₁ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (β₁ μ₂ : ℝ) {v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0) (β₂ : ℝ) (i : V)
    (hLp : ∀ u ∈ insert i η, MemLp (fun x ↦ x u) 2 P)
    (hmean : ∀ u ∈ insert i η, ∫ x, x u ∂P = μ₁)
    (hinnov : ∫ x, (x i - μ₁ - β₁ * ∑ j ∈ η, (x j - μ₁)) ^ 2 ∂P = (v₁ : ℝ))
    (hnorm : ∑ j ∈ η, cov[fun x ↦ x i, fun x ↦ x j; P] =
      β₁ * ∑ j ∈ η, ∑ k ∈ η, cov[fun x ↦ x j, fun x ↦ x k; P]) :
    0 ≤ ∫ x, univariateLocalLogRatio η μ₁ v₁ β₁ μ₂ v₂ β₂ i x ∂P := by
  have hv₁_pos : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂_pos : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  set R₁ : (V → ℝ) → ℝ := fun x ↦ x i - μ₁ - β₁ * ∑ j ∈ η, (x j - μ₁)
  set S : (V → ℝ) → ℝ := fun x ↦ ∑ j ∈ η, (x j - μ₁)
  set c : ℝ := (μ₁ - μ₂) * (1 - (η.card : ℝ) * β₂)
  have hinnov' : ∫ x, R₁ x ^ 2 ∂P = (v₁ : ℝ) := hinnov
  have hi_Lp : MemLp (fun x ↦ x i) 2 P := hLp i (by simp)
  have hS_Lp : MemLp S 2 P :=
    memLp_finsetSum_fn η fun j hj ↦ memLp_sub_const (hLp j (by simp [hj])) μ₁
  have hR₁_Lp : MemLp R₁ 2 P := (memLp_sub_const hi_Lp μ₁).sub (hS_Lp.const_mul β₁)
  have hS_int0 : ∫ x, S x ∂P = 0 := by
    change ∫ x, ∑ j ∈ η, (x j - μ₁) ∂P = 0
    rw [integral_finsetSum_fn η fun j hj ↦
      (memLp_sub_const (hLp j (by simp [hj])) μ₁).integrable one_le_two]
    exact Finset.sum_eq_zero fun j hj ↦
      integral_sub_eq_zero (hLp j (by simp [hj])) (hmean j (by simp [hj]))
  have hR₁_int0 : ∫ x, R₁ x ∂P = 0 := by
    change ∫ x, (x i - μ₁) - β₁ * S x ∂P = 0
    rw [integral_sub ((memLp_sub_const hi_Lp μ₁).integrable one_le_two)
        ((hS_Lp.integrable one_le_two).const_mul β₁),
      integral_const_mul, integral_sub_eq_zero hi_Lp (hmean i (by simp)), hS_int0, mul_zero,
      sub_zero]
  have hR₁S_int0 : ∫ x, R₁ x * S x ∂P = 0 := by
    have h_ij_int : ∀ j ∈ η, Integrable (fun x ↦ (x i - μ₁) * (x j - μ₁)) P := fun j hj ↦
      integrable_sub_mul_sub hi_Lp (hLp j (by simp [hj])) μ₁ μ₁
    have h_jk_int : ∀ j ∈ η, ∀ k ∈ η, Integrable (fun x ↦ (x j - μ₁) * (x k - μ₁)) P :=
      fun j hj k hk ↦ integrable_sub_mul_sub (hLp j (by simp [hj])) (hLp k (by simp [hk])) μ₁ μ₁
    have hpt : (fun x ↦ R₁ x * S x) = fun x ↦
        (∑ j ∈ η, (x i - μ₁) * (x j - μ₁)) -
          β₁ * ∑ j ∈ η, ∑ k ∈ η, (x j - μ₁) * (x k - μ₁) := by
      ext x
      have h1 : (x i - μ₁) * ∑ j ∈ η, (x j - μ₁) = ∑ j ∈ η, (x i - μ₁) * (x j - μ₁) :=
        Finset.mul_sum η _ _
      have h2 : (∑ j ∈ η, (x j - μ₁)) * (∑ j ∈ η, (x j - μ₁)) =
          ∑ j ∈ η, ∑ k ∈ η, (x j - μ₁) * (x k - μ₁) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
      calc R₁ x * S x
          = (x i - μ₁) * (∑ j ∈ η, (x j - μ₁)) -
              β₁ * ((∑ j ∈ η, (x j - μ₁)) * (∑ j ∈ η, (x j - μ₁))) := by
            simp only [R₁, S]; ring
        _ = (∑ j ∈ η, (x i - μ₁) * (x j - μ₁)) -
              β₁ * ∑ j ∈ η, ∑ k ∈ η, (x j - μ₁) * (x k - μ₁) := by rw [h1, h2]
    rw [hpt, integral_sub (integrable_finsetSum_fn η h_ij_int)
        ((integrable_finsetSum_fn η fun j hj ↦
          integrable_finsetSum_fn η (h_jk_int j hj)).const_mul β₁),
      integral_const_mul, integral_finsetSum_fn η h_ij_int,
      integral_finsetSum_fn η fun j hj ↦ integrable_finsetSum_fn η (h_jk_int j hj)]
    have hsum1 : ∑ j ∈ η, ∫ x, (x i - μ₁) * (x j - μ₁) ∂P =
        ∑ j ∈ η, cov[fun x ↦ x i, fun x ↦ x j; P] :=
      Finset.sum_congr rfl fun j hj ↦
        integral_sub_mul_eq_covariance (hmean i (by simp)) (hmean j (by simp [hj]))
    have hsum2 : ∑ j ∈ η, ∫ x, ∑ k ∈ η, (x j - μ₁) * (x k - μ₁) ∂P =
        ∑ j ∈ η, ∑ k ∈ η, cov[fun x ↦ x j, fun x ↦ x k; P] := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [integral_finsetSum_fn η (h_jk_int j hj)]
      exact Finset.sum_congr rfl fun k hk ↦
        integral_sub_mul_eq_covariance (hmean j (by simp [hj])) (hmean k (by simp [hk]))
    rw [hsum1, hsum2, hnorm, sub_self]
  have hquad₂ :
      ∫ x, (x i - μ₂ - β₂ * ∑ j ∈ η, (x j - μ₂)) ^ 2 ∂P =
        (v₁ : ℝ) + (β₁ - β₂) ^ 2 * (∫ x, S x ^ 2 ∂P) + c ^ 2 := by
    have hpt : (fun x : V → ℝ ↦ (x i - μ₂ - β₂ * ∑ j ∈ η, (x j - μ₂)) ^ 2) =
        fun x : V → ℝ ↦
          ((R₁ x ^ 2 + (β₁ - β₂) ^ 2 * S x ^ 2) + c ^ 2) +
            ((2 * (β₁ - β₂) * (R₁ x * S x) + 2 * c * R₁ x) + 2 * c * (β₁ - β₂) * S x) := by
      ext x
      have hshift : ∑ j ∈ η, (x j - μ₂) = S x + (η.card : ℝ) * (μ₁ - μ₂) := by
        simp only [S, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
      have hdecomp : x i - μ₂ - β₂ * ∑ j ∈ η, (x j - μ₂) =
          R₁ x + (β₁ - β₂) * S x + c := by
        rw [hshift]
        simp only [R₁, S, c]
        ring
      rw [hdecomp]
      ring
    have hI1 : Integrable (fun x ↦ R₁ x ^ 2) P := hR₁_Lp.integrable_sq
    have hI2 : Integrable (fun x ↦ (β₁ - β₂) ^ 2 * S x ^ 2) P :=
      hS_Lp.integrable_sq.const_mul _
    have hI3 : Integrable (fun _ : V → ℝ ↦ c ^ 2) P := integrable_const _
    have hI4 : Integrable (fun x ↦ 2 * (β₁ - β₂) * (R₁ x * S x)) P :=
      (hR₁_Lp.integrable_mul hS_Lp).const_mul _
    have hI5 : Integrable (fun x ↦ 2 * c * R₁ x) P :=
      (hR₁_Lp.integrable one_le_two).const_mul _
    have hI6 : Integrable (fun x ↦ 2 * c * (β₁ - β₂) * S x) P :=
      (hS_Lp.integrable one_le_two).const_mul _
    rw [hpt, integral_add (by exact (hI1.add hI2).add hI3) (by exact (hI4.add hI5).add hI6),
      integral_add (by exact hI1.add hI2) hI3, integral_add hI1 hI2,
      integral_add (by exact hI4.add hI5) hI6, integral_add hI4 hI5,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, hinnov', hR₁S_int0, hR₁_int0, hS_int0]
    ring
  have h1 : Integrable (fun x ↦ (x i - μ₁ - β₁ * ∑ j ∈ η, (x j - μ₁)) ^ 2) P :=
    integrable_localResidual_sq η i hLp μ₁ β₁
  have h2 : Integrable (fun x ↦ (x i - μ₂ - β₂ * ∑ j ∈ η, (x j - μ₂)) ^ 2) P :=
    integrable_localResidual_sq η i hLp μ₂ β₂
  have hc_int : Integrable (fun _ : V → ℝ ↦ Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ))) P :=
    integrable_const _
  have hlog : Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) =
      2⁻¹ * Real.log ((v₂ : ℝ) / (v₁ : ℝ)) := by
    rw [← Real.sqrt_div (NNReal.coe_nonneg v₂),
      Real.log_sqrt (div_nonneg (NNReal.coe_nonneg v₂) (NNReal.coe_nonneg v₁))]
    ring
  have hkl_nonneg :
      0 ≤ 2⁻¹ * (Real.log ((v₂ : ℝ) / v₁) + ((v₁ : ℝ) + c ^ 2) / v₂ - 1) := by
    have hkl :
        (InformationTheory.klDiv (ProbabilityTheory.gaussianReal μ₁ v₁)
          (ProbabilityTheory.gaussianReal (μ₂ + (μ₁ - μ₂) * (η.card : ℝ) * β₂) v₂)).toReal =
          2⁻¹ * (Real.log ((v₂ : ℝ) / v₁) + ((v₁ : ℝ) + c ^ 2) / v₂ - 1) := by
      rw [InformationTheory.toReal_klDiv_gaussianReal _ _ hv₁ hv₂]
      simp only [c]
      ring
    rw [← hkl]
    exact ENNReal.toReal_nonneg
  have hSsq_nonneg : 0 ≤ ∫ x, S x ^ 2 ∂P := integral_nonneg fun x ↦ sq_nonneg (S x)
  simp_rw [univariateLocalLogRatio_eq η μ₁ hv₁ β₁ μ₂ hv₂ β₂ i]
  rw [integral_sub (by exact hc_int.add (h2.const_mul _)) (by exact h1.const_mul _),
    integral_add hc_int (by exact h2.const_mul _),
    integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, hquad₂, hinnov, hlog]
  have hrearr :
      2⁻¹ * Real.log ((v₂ : ℝ) / (v₁ : ℝ)) +
        1 / (2 * (v₂ : ℝ)) * ((v₁ : ℝ) + (β₁ - β₂) ^ 2 * (∫ x, S x ^ 2 ∂P) + c ^ 2) -
        1 / (2 * (v₁ : ℝ)) * (v₁ : ℝ) =
      2⁻¹ * (Real.log ((v₂ : ℝ) / (v₁ : ℝ)) + ((v₁ : ℝ) + c ^ 2) / (v₂ : ℝ) - 1) +
        (1 / (2 * (v₂ : ℝ))) * ((β₁ - β₂) ^ 2 * ∫ x, S x ^ 2 ∂P) := by
    field_simp [hv₁_pos.ne', hv₂_pos.ne']
    ring
  rw [hrearr]
  have hextra : 0 ≤ (1 / (2 * (v₂ : ℝ))) * ((β₁ - β₂) ^ 2 * ∫ x, S x ^ 2 ∂P) := by positivity
  linarith

/-- Symmetrized Kullback–Leibler divergence identity
`2⁻¹ * (D_KL(p, q) + D_KL(q, p)) = D_KL^{sym}(p, q)` (Section 2.1, lines 297 and 303). -/
theorem half_add_univariateGMRFKLDiv_eq_sym (η : Finset V) (μ₁ : ℝ) {v₁ : ℝ≥0} (hv₁ : v₁ ≠ 0)
    (β₁ μ₂ : ℝ) {v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0) (β₂ : ℝ) (σp σq : V → V → ℝ) (i : V) :
    2⁻¹ * (univariateGMRFKLDiv η μ₁ v₁ β₁ μ₂ v₂ β₂ σp i +
        univariateGMRFKLDiv η μ₂ v₂ β₂ μ₁ v₁ β₁ σq i) =
      univariateGMRFSymKLDiv η μ₁ v₁ β₁ μ₂ v₂ β₂ σp σq i := by
  have hv₁_pos : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂_pos : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hr₁_ne : Real.sqrt (v₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv₁_pos).ne'
  have hr₂_ne : Real.sqrt (v₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv₂_pos).ne'
  have hlog : Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) +
      Real.log (Real.sqrt (v₁ : ℝ) / Real.sqrt (v₂ : ℝ)) = 0 := by
    rw [← Real.log_mul (div_pos (Real.sqrt_pos.mpr hv₂_pos) (Real.sqrt_pos.mpr hv₁_pos)).ne'
      (div_pos (Real.sqrt_pos.mpr hv₁_pos) (Real.sqrt_pos.mpr hv₂_pos)).ne']
    have hmul : (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) *
        (Real.sqrt (v₁ : ℝ) / Real.sqrt (v₂ : ℝ)) = 1 := by
      field_simp [hr₁_ne, hr₂_ne]
    rw [hmul, Real.log_one]
  rw [univariateGMRFKLDiv_def, univariateGMRFKLDiv_def, univariateGMRFSymKLDiv_def]
  have hrearr :
      2⁻¹ * ((Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) -
          (1 / (2 * (v₁ : ℝ))) *
            ((v₁ : ℝ) - 2 * β₁ * ∑ j ∈ η, σp i j + β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σp j k) +
          (1 / (2 * (v₂ : ℝ))) *
            (((v₁ : ℝ) - 2 * β₂ * ∑ j ∈ η, σp i j + β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σp j k) +
              (μ₁ - μ₂) ^ 2 * (1 - (η.card : ℝ) * β₂) ^ 2)) +
        (Real.log (Real.sqrt (v₁ : ℝ) / Real.sqrt (v₂ : ℝ)) -
          (1 / (2 * (v₂ : ℝ))) *
            ((v₂ : ℝ) - 2 * β₂ * ∑ j ∈ η, σq i j + β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σq j k) +
          (1 / (2 * (v₁ : ℝ))) *
            (((v₂ : ℝ) - 2 * β₁ * ∑ j ∈ η, σq i j + β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σq j k) +
              (μ₂ - μ₁) ^ 2 * (1 - (η.card : ℝ) * β₁) ^ 2))) =
      2⁻¹ * (Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) +
          Real.log (Real.sqrt (v₁ : ℝ) / Real.sqrt (v₂ : ℝ))) +
        2⁻¹ * (-(1 / (2 * (v₁ : ℝ))) *
            ((v₁ : ℝ) - 2 * β₁ * ∑ j ∈ η, σp i j + β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σp j k) +
          (1 / (2 * (v₂ : ℝ))) *
            (((v₁ : ℝ) - 2 * β₂ * ∑ j ∈ η, σp i j + β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σp j k) +
              (μ₁ - μ₂) ^ 2 * (1 - (η.card : ℝ) * β₂) ^ 2) -
          (1 / (2 * (v₂ : ℝ))) *
            ((v₂ : ℝ) - 2 * β₂ * ∑ j ∈ η, σq i j + β₂ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σq j k) +
          (1 / (2 * (v₁ : ℝ))) *
            (((v₂ : ℝ) - 2 * β₁ * ∑ j ∈ η, σq i j + β₁ ^ 2 * ∑ j ∈ η, ∑ k ∈ η, σq j k) +
              (μ₂ - μ₁) ^ 2 * (1 - (η.card : ℝ) * β₁) ^ 2)) := by
    ring
  rw [hrearr, hlog, mul_zero, zero_add]
  have hsum_ij : ∑ j ∈ η, (σp i j - σq i j) = (∑ j ∈ η, σp i j) - ∑ j ∈ η, σq i j :=
    Finset.sum_sub_distrib (σp i) (σq i)
  have hsum_jk : ∑ j ∈ η, ∑ k ∈ η, (σp j k - σq j k) =
      (∑ j ∈ η, ∑ k ∈ η, σp j k) - ∑ j ∈ η, ∑ k ∈ η, σq j k := by
    simp_rw [Finset.sum_sub_distrib]
  rw [hsum_ij, hsum_jk]
  field_simp [hv₁_pos.ne', hv₂_pos.ne']
  ring

end MainKLTheorems

/-! ### Patch Covariance Matrix Decomposition (`ρ` and `Σ⁻`) and `3 × 3` Second-Order Patches -/

section PatchCovarianceDecomp

/-- The entry-sum `‖ρ‖₊` of the off-center central row `patchOffCenterRow c Sp` equals the sum of
covariances between the central site `c` and all off-center patch sites `j ∈ Finset.univ.erase c`
(Figure `fig:cov_matrix`). -/
theorem vectorEntrySum_patchOffCenterRow {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι)
    (Sp : Matrix ι ι ℝ) :
    vectorEntrySum (patchOffCenterRow c Sp) = ∑ j ∈ Finset.univ.erase c, Sp c j := by
  rw [vectorEntrySum_def]
  simp_rw [patchOffCenterRow_apply]
  exact Finset.sum_coe_sort (Finset.univ.erase c) (fun j ↦ Sp c j)

/-- The entry-sum `‖Σ⁻‖₊` of the deleted principal submatrix `patchDeletedSubmatrix c Sp` equals
the double sum of covariances `Sp j k` over `j, k ∈ Finset.univ.erase c`
(Figure `fig:cov_matrix`). -/
theorem matrixEntrySum_patchDeletedSubmatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι)
    (Sp : Matrix ι ι ℝ) :
    matrixEntrySum (patchDeletedSubmatrix c Sp) =
      ∑ j ∈ Finset.univ.erase c, ∑ k ∈ Finset.univ.erase c, Sp j k := by
  rw [matrixEntrySum_def]
  simp_rw [patchDeletedSubmatrix_apply]
  rw [Finset.sum_coe_sort (Finset.univ.erase c)
    (fun j ↦ ∑ k : ↥(Finset.univ.erase c), Sp j k.1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Finset.sum_coe_sort (Finset.univ.erase c) (fun k ↦ Sp j k)

/-- Equivalence between the neighborhood-sum KL formula `univariateGMRFKLDiv` and the
patch-covariance formula `univariatePatchGMRFKLDiv` in terms of `‖ρ⁽ᵖ⁾‖₊` and `‖Σ₍ₚ₎⁻‖₊`
(Equation `\label{eq:KL_GMRFA}`, line 320). -/
theorem univariateGMRFKLDiv_eq_univariatePatchGMRFKLDiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι) (μ₁ : ℝ) (v₁ : ℝ≥0) (β₁ μ₂ : ℝ) (v₂ : ℝ≥0) (β₂ : ℝ) (Sp : Matrix ι ι ℝ) :
    univariateGMRFKLDiv (Finset.univ.erase c) μ₁ v₁ β₁ μ₂ v₂ β₂ (fun u w ↦ Sp u w) c =
      univariatePatchGMRFKLDiv c μ₁ v₁ β₁ μ₂ v₂ β₂ Sp := by
  rw [univariateGMRFKLDiv_def, univariatePatchGMRFKLDiv_def,
    vectorEntrySum_patchOffCenterRow, matrixEntrySum_patchDeletedSubmatrix]
  simp [Finset.card_erase_of_mem (Finset.mem_univ c)]

/-- Equivalence between the neighborhood-sum symmetrized KL formula `univariateGMRFSymKLDiv` and
the patch-covariance formula `univariatePatchGMRFSymKLDiv`
(Equation `\label{eq:KL_GMRF_sym}`, line 325). -/
theorem univariateGMRFSymKLDiv_eq_univariatePatchGMRFSymKLDiv {ι : Type*} [Fintype ι]
    [DecidableEq ι] (c : ι) (μ₁ : ℝ) (v₁ : ℝ≥0) (β₁ μ₂ : ℝ) (v₂ : ℝ≥0) (β₂ : ℝ)
    (Sp Sq : Matrix ι ι ℝ) :
    univariateGMRFSymKLDiv (Finset.univ.erase c) μ₁ v₁ β₁ μ₂ v₂ β₂
      (fun u w ↦ Sp u w) (fun u w ↦ Sq u w) c =
      univariatePatchGMRFSymKLDiv c μ₁ v₁ β₁ μ₂ v₂ β₂ Sp Sq := by
  rw [univariateGMRFSymKLDiv_def, univariatePatchGMRFSymKLDiv_def,
    vectorEntrySum_patchOffCenterRow, vectorEntrySum_patchOffCenterRow,
    matrixEntrySum_patchDeletedSubmatrix, matrixEntrySum_patchDeletedSubmatrix]
  simp [Finset.card_erase_of_mem (Finset.mem_univ c)]

/-- Expected local conditional log-likelihood ratio over a patch distribution `P` on
`EuclideanSpace ℝ ι` expressed directly via `TauCeti.covMatrix P` (Section 2.1, lines 306–321). -/
theorem integral_univariateLocalLogRatio_eq_univariatePatchGMRFKLDiv {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (c : ι)
    (μ₁ : ℝ) {v₁ : ℝ≥0} (hv₁ : v₁ ≠ 0) (β₁ μ₂ : ℝ) {v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0) (β₂ : ℝ)
    (hLp : MemLp id 2 P) (hmean : ∀ u : ι, ∫ x : EuclideanSpace ℝ ι, x u ∂P = μ₁)
    (hvar : Var[fun x : EuclideanSpace ℝ ι ↦ x c; P] = v₁) :
    ∫ x : EuclideanSpace ℝ ι,
        univariateLocalLogRatio (Finset.univ.erase c) μ₁ v₁ β₁ μ₂ v₂ β₂ c (fun u ↦ x u) ∂P =
      univariatePatchGMRFKLDiv c μ₁ v₁ β₁ μ₂ v₂ β₂ (TauCeti.covMatrix P) := by
  have hLp_coord : ∀ u : ι, MemLp (fun x : EuclideanSpace ℝ ι ↦ x u) 2 P := fun u ↦
    (ContinuousLinearMap.lipschitzWith (EuclideanSpace.proj (𝕜 := ℝ) u)).comp_memLp (by simp) hLp
  have hmeas_toPi : Measurable (fun x : EuclideanSpace ℝ ι ↦ (fun u ↦ x u)) :=
    Measurable.of_eval fun u ↦ (EuclideanSpace.proj (𝕜 := ℝ) u).continuous.measurable
  have hprob_pi : IsProbabilityMeasure (P.map fun x : EuclideanSpace ℝ ι ↦ (fun u ↦ x u)) :=
    ⟨by simp [Measure.map_apply hmeas_toPi MeasurableSet.univ]⟩
  have hmap : ∫ x : EuclideanSpace ℝ ι,
      univariateLocalLogRatio (Finset.univ.erase c) μ₁ v₁ β₁ μ₂ v₂ β₂ c (fun u ↦ x u) ∂P =
      ∫ y : ι → ℝ,
        univariateLocalLogRatio (Finset.univ.erase c) μ₁ v₁ β₁ μ₂ v₂ β₂ c y
          ∂(P.map fun x : EuclideanSpace ℝ ι ↦ (fun u ↦ x u)) := by
    have hae : AEStronglyMeasurable
        (univariateLocalLogRatio (Finset.univ.erase c) μ₁ v₁ β₁ μ₂ v₂ β₂ c)
        (P.map fun x : EuclideanSpace ℝ ι ↦ (fun u ↦ x u)) := by
      have heq : univariateLocalLogRatio (Finset.univ.erase c) μ₁ v₁ β₁ μ₂ v₂ β₂ c =
          fun y : ι → ℝ ↦
            Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) +
              (1 / (2 * (v₂ : ℝ))) *
                (y c - μ₂ - β₂ * ∑ j ∈ Finset.univ.erase c, (y j - μ₂)) ^ 2 -
              (1 / (2 * (v₁ : ℝ))) *
                (y c - μ₁ - β₁ * ∑ j ∈ Finset.univ.erase c, (y j - μ₁)) ^ 2 :=
        funext fun y ↦ univariateLocalLogRatio_eq _ μ₁ hv₁ β₁ μ₂ hv₂ β₂ c y
      rw [heq]
      exact Continuous.aestronglyMeasurable (by fun_prop)
    rw [integral_map hmeas_toPi.aemeasurable hae]
  have hLp_pi : ∀ u ∈ insert c (Finset.univ.erase c),
      MemLp (fun y : ι → ℝ ↦ y u) 2 (P.map fun x : EuclideanSpace ℝ ι ↦ (fun u ↦ x u)) := by
    intro u _
    rw [memLp_map_measure_iff (continuous_apply u).aestronglyMeasurable hmeas_toPi.aemeasurable]
    exact hLp_coord u
  have hmean_pi : ∀ u ∈ insert c (Finset.univ.erase c),
      ∫ y : ι → ℝ, y u ∂(P.map fun x : EuclideanSpace ℝ ι ↦ (fun u ↦ x u)) = μ₁ := by
    intro u _
    rw [integral_map hmeas_toPi.aemeasurable (continuous_apply u).aestronglyMeasurable]
    exact hmean u
  have hvar_pi :
      Var[fun y : ι → ℝ ↦ y c; P.map fun x : EuclideanSpace ℝ ι ↦ (fun u ↦ x u)] = v₁ := by
    rw [variance_eq_integral (continuous_apply c).aemeasurable,
      integral_map hmeas_toPi.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      integral_map hmeas_toPi.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      ← variance_eq_integral (hLp_coord c).aemeasurable, hvar]
  rw [hmap,
    @integral_univariateLocalLogRatio_eq_univariateGMRFKLDiv _ _ _ hprob_pi _ μ₁ v₁ hv₁ β₁ μ₂
      v₂ hv₂ β₂ c hLp_pi hmean_pi hvar_pi]
  have hcov : (fun u w : ι ↦
      cov[fun y : ι → ℝ ↦ y u, fun y : ι → ℝ ↦ y w;
        P.map fun x : EuclideanSpace ℝ ι ↦ (fun u ↦ x u)]) =
      fun u w : ι ↦ TauCeti.covMatrix P u w := by
    ext u w
    rw [TauCeti.covMatrix_apply, covariance, covariance,
      integral_map hmeas_toPi.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      integral_map hmeas_toPi.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
      integral_map hmeas_toPi.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  rw [hcov, univariateGMRFKLDiv_eq_univariatePatchGMRFKLDiv]

/-- Specialization of the patch covariance decomposition to a `3 × 3` second-order neighborhood
system (`ι = Fin 9`, central site `c = 4`, neighborhood `secondOrderNeighbors` of size `Δ = 8`;
Figure `fig:cov_matrix`). -/
theorem secondOrderPatchGMRFKLDiv_eq (μ₁ : ℝ) (v₁ : ℝ≥0) (β₁ μ₂ : ℝ) (v₂ : ℝ≥0) (β₂ : ℝ)
    (Sp : Matrix (Fin 9) (Fin 9) ℝ) :
    univariateGMRFKLDiv secondOrderNeighbors μ₁ v₁ β₁ μ₂ v₂ β₂ (fun u w ↦ Sp u w) 4 =
      univariatePatchGMRFKLDiv (4 : Fin 9) μ₁ v₁ β₁ μ₂ v₂ β₂ Sp := by
  rw [secondOrderNeighbors_def]
  exact univariateGMRFKLDiv_eq_univariatePatchGMRFKLDiv (4 : Fin 9) μ₁ v₁ β₁ μ₂ v₂ β₂ Sp

/-- Explicit `Δ = 8` form of `univariatePatchGMRFKLDiv` on a `3 × 3` second-order patch around
central site `4 : Fin 9`. -/
theorem secondOrderPatchGMRFKLDiv_apply (μ₁ : ℝ) (v₁ : ℝ≥0) (β₁ μ₂ : ℝ) (v₂ : ℝ≥0) (β₂ : ℝ)
    (Sp : Matrix (Fin 9) (Fin 9) ℝ) :
    univariatePatchGMRFKLDiv (4 : Fin 9) μ₁ v₁ β₁ μ₂ v₂ β₂ Sp =
      Real.log (Real.sqrt (v₂ : ℝ) / Real.sqrt (v₁ : ℝ)) -
        (1 / (2 * (v₁ : ℝ))) *
          ((v₁ : ℝ) - 2 * β₁ * vectorEntrySum (patchOffCenterRow (4 : Fin 9) Sp) +
            β₁ ^ 2 * matrixEntrySum (patchDeletedSubmatrix (4 : Fin 9) Sp)) +
        (1 / (2 * (v₂ : ℝ))) *
          (((v₁ : ℝ) - 2 * β₂ * vectorEntrySum (patchOffCenterRow (4 : Fin 9) Sp) +
              β₂ ^ 2 * matrixEntrySum (patchDeletedSubmatrix (4 : Fin 9) Sp)) +
            (μ₁ - μ₂) ^ 2 * (1 - 8 * β₂) ^ 2) := by
  rw [univariatePatchGMRFKLDiv_def]
  norm_num

end PatchCovarianceDecomp

end Papers.arxiv_2203_13164
