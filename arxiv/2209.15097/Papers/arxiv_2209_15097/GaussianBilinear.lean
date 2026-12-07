module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yubo Zhuang, Xiaohui Chen, Yun Yang,
   "Likelihood Adjusted Semidefinite Programs for Clustering Heterogeneous Data",
   arXiv:2209.15097 (v2), https://arxiv.org/abs/2209.15097. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.GaussianQuadraticForm
public import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
public import PaperLib.Probability.RandomMatrix.Hermitization

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Gaussian Bilinear Forms, Cluster Quadratic Forms, and Spectral KL Ratios

Probability and random-matrix concentration infrastructure supporting the exact-recovery
analysis of likelihood-adjusted semidefinite programming (LA-SDP), formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Standard Gaussian concatenation, flattening, and matrix embeddings**:
   `hasLaw_sumEquivProd_symm_stdGaussian`, `hasLaw_flattenStdGaussian_of_injective`,
   `hasLaw_flattenStdGaussian`, `hasLaw_flattenStdGaussian_finset`,
   and `hasLaw_stdGaussianMatrix_of_cols`.
2. **Hanson–Wright concentration for bilinear Gaussian forms**:
   Girko hermitization identities `inner_hermitize_sumEquivProd_symm` and
   `trace_hermitize_mul_self`, two-sided sub-gamma moment-generating function
   `hasTwoSidedSubGammaMGF_inner_bilin_stdGaussian`, quantile tail bound
   `measureReal_abs_inner_bilin_gt_stdGaussian_le`, rational Bernstein bound
   `measureReal_abs_inner_bilin_ge_stdGaussian_le`, and multivariate Gaussian bilinear
   extensions.
3. **Cluster sample means, block-diagonal Wishart forms, and cluster noise operator norms**:
   `clusterSampleMean`, `measureReal_norm_clusterSampleMean_gt_le`,
   `hasTwoSidedSubGammaMGF_sum_inner_sub_trace`, `measureReal_abs_sum_inner_sub_trace_gt_le`,
   `measureReal_abs_sum_inner_sub_trace_ge_le`,
   `measureReal_abs_inner_clusterSampleMean_gt_le_of_notMem`,
   `measureReal_abs_inner_clusterSampleMean_sub_trace_gt_le_of_mem`,
   `measureReal_abs_inner_clusterSampleMean_gt_le`, `clusterNoiseMatrix`, and
   `measureReal_opNorm_clusterNoise_gt_le`.
4. **Universal spectral KL-ratio upper bound**:
   `klDivEigRatio` and `min_klDivEigRatio_le_one` showing that for any two positive-definite
   matrices, the minimum of the two directional spectral KL-divergence ratios is at most `1`.

## Main declarations

- `Papers.«arxiv-2209.15097».hasLaw_sumEquivProd_symm_stdGaussian`,
  `Papers.«arxiv-2209.15097».hasLaw_flattenStdGaussian`,
  `Papers.«arxiv-2209.15097».hasLaw_stdGaussianMatrix_of_cols`.
- `Papers.«arxiv-2209.15097».hasTwoSidedSubGammaMGF_inner_bilin_stdGaussian`,
  `Papers.«arxiv-2209.15097».measureReal_abs_inner_bilin_gt_stdGaussian_le`,
  `Papers.«arxiv-2209.15097».measureReal_abs_inner_bilin_ge_stdGaussian_le`.
- `Papers.«arxiv-2209.15097».clusterSampleMean`,
  `Papers.«arxiv-2209.15097».measureReal_norm_clusterSampleMean_gt_le`,
  `Papers.«arxiv-2209.15097».measureReal_abs_sum_inner_sub_trace_gt_le`,
  `Papers.«arxiv-2209.15097».measureReal_abs_sum_inner_sub_trace_ge_le`,
  `Papers.«arxiv-2209.15097».measureReal_abs_inner_clusterSampleMean_gt_le`,
  `Papers.«arxiv-2209.15097».clusterNoiseMatrix`,
  `Papers.«arxiv-2209.15097».measureReal_opNorm_clusterNoise_gt_le`.
- `Papers.«arxiv-2209.15097».klDivEigRatio`,
  `Papers.«arxiv-2209.15097».min_klDivEigRatio_le_one`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Matrix ProbabilityTheory Real TauCeti TauCeti.Probability WithLp
open scoped BigOperators ENNReal MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2209_15097

/-! ### 1. Standard Gaussian Concatenation, Flattening, and Matrix Embeddings -/

section GaussianConcatenation

private lemma inner_sumEquivProd_symm_left {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (x₁ : EuclideanSpace ℝ d₁) (x₂ : EuclideanSpace ℝ d₂)
    (t : EuclideanSpace ℝ (d₁ ⊕ d₂)) :
    ⟪(EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm (x₁, x₂), t⟫ =
      ⟪x₁, (EuclideanSpace.sumEquivProd (𝕜 := ℝ) t).1⟫ +
        ⟪x₂, (EuclideanSpace.sumEquivProd (𝕜 := ℝ) t).2⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fintype.sum_sum_type]
  rfl

private lemma norm_sq_sumEquivProd {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (t : EuclideanSpace ℝ (d₁ ⊕ d₂)) :
    ‖t‖ ^ 2 = ‖(EuclideanSpace.sumEquivProd (𝕜 := ℝ) t).1‖ ^ 2 +
      ‖(EuclideanSpace.sumEquivProd (𝕜 := ℝ) t).2‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]; rfl

/-- Concatenating two independent standard real Gaussian vectors via
`(EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm` produces a standard real Gaussian vector on the
sum index type `d₁ ⊕ d₂`. -/
theorem hasLaw_sumEquivProd_symm_stdGaussian
    {Ω d₁ d₂ : Type*} [MeasurableSpace Ω] [Fintype d₁] [Fintype d₂]
    {P : Measure Ω} {g₁ : Ω → EuclideanSpace ℝ d₁} {g₂ : Ω → EuclideanSpace ℝ d₂}
    (hg₁ : HasLaw g₁ (stdGaussian (EuclideanSpace ℝ d₁)) P)
    (hg₂ : HasLaw g₂ (stdGaussian (EuclideanSpace ℝ d₂)) P) (hindep : g₁ ⟂ᵢ[P] g₂) :
    HasLaw (fun ω ↦ (EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm (g₁ ω, g₂ ω))
      (stdGaussian (EuclideanSpace ℝ (d₁ ⊕ d₂))) P := by
  let _ : IsProbabilityMeasure P := hg₁.isProbabilityMeasure
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := d₁) (κ := d₂)
  let g : Ω → EuclideanSpace ℝ (d₁ ⊕ d₂) := fun ω ↦ e.symm (g₁ ω, g₂ ω)
  have hg_meas : AEMeasurable g P :=
    e.symm.continuous.measurable.comp_aemeasurable (hg₁.aemeasurable.prodMk hg₂.aemeasurable)
  refine ⟨hg_meas, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [charFun_stdGaussian, charFun_apply, integral_map hg_meas (by fun_prop)]
  have hint : (fun ω ↦ Complex.exp (⟪g ω, t⟫ * Complex.I)) =
      fun ω ↦ Complex.exp (⟪g₁ ω, (e t).1⟫ * Complex.I) *
        Complex.exp (⟪g₂ ω, (e t).2⟫ * Complex.I) := by
    ext ω; rw [inner_sumEquivProd_symm_left, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hind_int := hindep.integral_fun_comp_mul_comp hg₁.aemeasurable hg₂.aemeasurable
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ d₁ ↦
      Complex.exp (⟪x, (e t).1⟫ * Complex.I)).aestronglyMeasurable
    (by fun_prop : Continuous fun y : EuclideanSpace ℝ d₂ ↦
      Complex.exp (⟪y, (e t).2⟫ * Complex.I)).aestronglyMeasurable
  rw [hint, hind_int]
  have h1 : ∫ ω, Complex.exp (⟪g₁ ω, (e t).1⟫ * Complex.I) ∂P =
      Complex.exp (-↑‖(e t).1‖ ^ 2 / 2) := by
    have hm : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ d₁ ↦ Complex.exp (⟪x, (e t).1⟫ * Complex.I)) (P.map g₁) :=
      (by fun_prop : Continuous _).aestronglyMeasurable
    rw [← integral_map hg₁.aemeasurable hm, ← charFun_apply, hg₁.map_eq, charFun_stdGaussian]
  have h2 : ∫ ω, Complex.exp (⟪g₂ ω, (e t).2⟫ * Complex.I) ∂P =
      Complex.exp (-↑‖(e t).2‖ ^ 2 / 2) := by
    have hm : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ d₂ ↦ Complex.exp (⟪x, (e t).2⟫ * Complex.I)) (P.map g₂) :=
      (by fun_prop : Continuous _).aestronglyMeasurable
    rw [← integral_map hg₂.aemeasurable hm, ← charFun_apply, hg₂.map_eq, charFun_stdGaussian]
  rw [h1, h2, ← Complex.exp_add]
  congr 1
  have hnorm : (‖t‖ : ℂ) ^ 2 = (‖(e t).1‖ : ℂ) ^ 2 + (‖(e t).2‖ : ℂ) ^ 2 := by
    exact_mod_cast norm_sq_sumEquivProd t
  rw [hnorm]; ring

/-- Flattening an injective subfamily of mutually independent standard real Gaussian vectors in
`EuclideanSpace ℝ (Fin p)` produces a standard real Gaussian vector on `α × Fin p`. -/
theorem hasLaw_flattenStdGaussian_of_injective
    {Ω ι α : Type*} [MeasurableSpace Ω] [Fintype α] (p : ℕ)
    {P : Measure Ω} {Z : ι → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {f : α → ι} (hf : Function.Injective f) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun q : α × Fin p ↦ (Z (f q.1) ω).ofLp q.2)
      (stdGaussian (EuclideanSpace ℝ (α × Fin p))) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let W : Ω → EuclideanSpace ℝ (α × Fin p) :=
    fun ω ↦ WithLp.toLp 2 fun q : α × Fin p ↦ (Z (f q.1) ω).ofLp q.2
  have hW_meas : AEMeasurable W P :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : α × Fin p ↦ ℝ)).symm.continuous.measurable
      |>.comp_aemeasurable (aemeasurable_pi_iff.mpr fun q ↦
        (EuclideanSpace.proj (𝕜 := ℝ) q.2).continuous.measurable.comp_aemeasurable
          (hZ (f q.1)).aemeasurable)
  refine ⟨hW_meas, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  rw [charFun_stdGaussian, charFun_apply, integral_map hW_meas (by fun_prop)]
  let tBlock : α → EuclideanSpace ℝ (Fin p) :=
    fun a ↦ WithLp.toLp 2 fun j : Fin p ↦ t.ofLp (a, j)
  have hinner : ∀ ω, ⟪W ω, t⟫ = ∑ a : α, ⟪Z (f a) ω, tBlock a⟫ := fun ω ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fintype.sum_prod_type]
    rfl
  have hexp : (fun ω ↦ Complex.exp (⟪W ω, t⟫ * Complex.I)) =
      fun ω ↦ ∏ a : α, Complex.exp (⟪Z (f a) ω, tBlock a⟫ * Complex.I) := by
    ext ω; rw [hinner ω, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [hexp, (hindep.precomp hf).integral_fun_prod_comp (fun a ↦ (hZ (f a)).aemeasurable)
    (fun a ↦ (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin p) ↦
      Complex.exp (⟪x, tBlock a⟫ * Complex.I)).aestronglyMeasurable)]
  have hfac (a : α) : ∫ ω, Complex.exp (⟪Z (f a) ω, tBlock a⟫ * Complex.I) ∂P =
      Complex.exp (-↑‖tBlock a‖ ^ 2 / 2) := by
    have hm : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin p) ↦ Complex.exp (⟪x, tBlock a⟫ * Complex.I))
        (P.map (Z (f a))) := (by fun_prop : Continuous _).aestronglyMeasurable
    rw [← integral_map (hZ (f a)).aemeasurable hm, ← charFun_apply,
      (hZ (f a)).map_eq, charFun_stdGaussian]
  simp_rw [hfac, ← Complex.exp_sum]
  congr 1
  have hnorm : (‖t‖ : ℂ) ^ 2 = ∑ a : α, (‖tBlock a‖ : ℂ) ^ 2 := by
    exact_mod_cast (by simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]; rfl :
      ‖t‖ ^ 2 = ∑ a : α, ‖tBlock a‖ ^ 2)
  rw [hnorm]; simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]

/-- Flattening `m` mutually independent standard real Gaussian vectors in `EuclideanSpace ℝ (Fin p)`
produces a standard real Gaussian vector on `Fin m × Fin p`. -/
theorem hasLaw_flattenStdGaussian
    {Ω : Type*} [MeasurableSpace Ω] (m p : ℕ)
    {P : Measure Ω} {Z : Fin m → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun q : Fin m × Fin p ↦ (Z q.1 ω).ofLp q.2)
      (stdGaussian (EuclideanSpace ℝ (Fin m × Fin p))) P :=
  hasLaw_flattenStdGaussian_of_injective p hindep hZ Function.injective_id

/-- Flattening a finite subset `s : Finset ι` of mutually independent standard real Gaussian
vectors in `EuclideanSpace ℝ (Fin p)` produces a standard real Gaussian vector on `s × Fin p`. -/
theorem hasLaw_flattenStdGaussian_finset
    {Ω ι : Type*} [MeasurableSpace Ω] (p : ℕ)
    {P : Measure Ω} {Z : ι → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) (s : Finset ι) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun q : s × Fin p ↦ (Z q.1.1 ω).ofLp q.2)
      (stdGaussian (EuclideanSpace ℝ (s × Fin p))) P :=
  hasLaw_flattenStdGaussian_of_injective p hindep hZ Subtype.val_injective

/-- Assembling `m` mutually independent standard real Gaussian vectors in `EuclideanSpace ℝ (Fin p)`
as columns of a `p × m` matrix produces `TauCeti.Probability.stdGaussianMatrix p m`. -/
theorem hasLaw_stdGaussianMatrix_of_cols
    {Ω : Type*} [MeasurableSpace Ω] (m p : ℕ)
    {P : Measure Ω} {Z : Fin m → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ j, HasLaw (Z j) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) :
    HasLaw (fun ω ↦ Matrix.of fun i j ↦ (Z j ω).ofLp i) (stdGaussianMatrix p m) P := by
  let toEucl : Matrix (Fin p) (Fin m) ℝ ≃ᵐ EuclideanSpace ℝ (Fin p × Fin m) :=
    { toFun := fun G ↦ WithLp.toLp 2 fun q : Fin p × Fin m ↦ G q.1 q.2
      invFun := fun x ↦ Matrix.of fun i j ↦ x.ofLp (i, j)
      left_inv := fun G ↦ by ext i j; rfl
      right_inv := fun x ↦ by ext ⟨i, j⟩; rfl
      measurable_toFun :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p × Fin m ↦ ℝ)).symm.continuous.measurable.comp
          (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)
      measurable_invFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (i, j)).continuous.measurable }
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodComm (Fin m) (Fin p))
  have he : MeasurePreserving e (stdGaussian (EuclideanSpace ℝ (Fin m × Fin p)))
      (stdGaussian (EuclideanSpace ℝ (Fin p × Fin m))) :=
    ⟨e.continuous.measurable, stdGaussian_map e⟩
  exact (((measurePreserving_toEuclidean_stdGaussianMatrix p m).symm toEucl).comp
    he).hasLaw.comp (hasLaw_flattenStdGaussian m p hindep hZ)

end GaussianConcatenation

/-! ### 2. Hanson–Wright Concentration for Bilinear Gaussian Forms -/

section BilinearHansonWright

/-- Quadratic form of the Girko hermitization `Matrix.hermitize B` evaluated on the concatenated
Euclidean vector `(EuclideanSpace.sumEquivProd).symm (x₁, x₂)` equals `2 * ⟪x₁, B x₂⟫`. -/
theorem inner_hermitize_sumEquivProd_symm
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] [DecidableEq d₁] [DecidableEq d₂]
    (B : Matrix d₁ d₂ ℝ) (x₁ : EuclideanSpace ℝ d₁) (x₂ : EuclideanSpace ℝ d₂) :
    ⟪(EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm (x₁, x₂),
        (PaperLib.Matrix.hermitize B).toEuclideanLin
          ((EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm (x₁, x₂))⟫ =
      2 * ⟪x₁, B.toEuclideanLin x₂⟫ := by
  have hinl (i : d₁) :
      ((EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm (x₁, x₂)).ofLp (Sum.inl i) = x₁.ofLp i := rfl
  have hinr (j : d₂) :
      ((EuclideanSpace.sumEquivProd (𝕜 := ℝ)).symm (x₁, x₂)).ofLp (Sum.inr j) = x₂.ofLp j := rfl
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
    dotProduct, Matrix.mulVec, Fintype.sum_sum_type, PaperLib.Matrix.hermitize_inl_inl,
    PaperLib.Matrix.hermitize_inl_inr, PaperLib.Matrix.hermitize_inr_inl,
    PaperLib.Matrix.hermitize_inr_inr, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    hinl, hinr]
  have hswap : (∑ j : d₂, (∑ i : d₁, B i j * x₁.ofLp i) * x₂.ofLp j) =
      ∑ i : d₁, (∑ j : d₂, B i j * x₂.ofLp j) * x₁.ofLp i := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap, two_mul]

/-- Trace of the square of the Girko hermitization `Matrix.hermitize B` equals twice the squared
Frobenius norm `(Bᵀ * B).trace`. -/
theorem trace_hermitize_mul_self
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂] (B : Matrix d₁ d₂ ℝ) :
    (PaperLib.Matrix.hermitize B * PaperLib.Matrix.hermitize B).trace = 2 * (Bᵀ * B).trace := by
  classical
  rw [← sq, show (2 : ℕ) = 2 * (0 + 1) from rfl,
    PaperLib.Matrix.trace_hermitize_pow_two_mul_succ B 0,
    pow_one, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm B Bᵀ]

private lemma trace_transpose_mul_self_nonneg' {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (B : Matrix d₁ d₂ ℝ) : 0 ≤ (Bᵀ * B).trace := by
  rw [Matrix.trace_transpose_mul_self_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

open scoped Matrix.Norms.L2Operator in
/-- **Two-sided sub-gamma MGF bound for bilinear Gaussian forms**: for independent standard real
Gaussian vectors `g₁ ~ N(0, I_{d₁})` and `g₂ ~ N(0, I_{d₂})` and any matrix `B : Matrix d₁ d₂ ℝ`,
the bilinear statistic `ω ↦ ⟪g₁ ω, B.toEuclideanLin (g₂ ω)⟫` has a two-sided sub-gamma MGF with
variance factor `‖B‖_F ^ 2 = (Bᵀ * B).trace` and scale parameter `‖B‖_op`. -/
theorem hasTwoSidedSubGammaMGF_inner_bilin_stdGaussian
    {Ω d₁ d₂ : Type*} [MeasurableSpace Ω] [Fintype d₁] [Fintype d₂] [DecidableEq d₂]
    {P : Measure Ω} {g₁ : Ω → EuclideanSpace ℝ d₁} {g₂ : Ω → EuclideanSpace ℝ d₂}
    (hg₁ : HasLaw g₁ (stdGaussian (EuclideanSpace ℝ d₁)) P)
    (hg₂ : HasLaw g₂ (stdGaussian (EuclideanSpace ℝ d₂)) P)
    (hindep : g₁ ⟂ᵢ[P] g₂) (B : Matrix d₁ d₂ ℝ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ ⟪g₁ ω, B.toEuclideanLin (g₂ ω)⟫)
      (Real.toNNReal (Bᵀ * B).trace) ‖B‖₊ P := by
  classical
  have hsg := (hasLaw_sumEquivProd_symm_stdGaussian hg₁ hg₂
    hindep).hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian
    (PaperLib.Matrix.isHermitian_hermitize B)
  simp only [PaperLib.Matrix.trace_hermitize, sub_zero, inner_hermitize_sumEquivProd_symm,
    trace_hermitize_mul_self] at hsg
  have hnorm : ‖PaperLib.Matrix.hermitize B‖₊ = ‖B‖₊ :=
    NNReal.eq (PaperLib.Matrix.l2_opNorm_hermitize B)
  rw [hnorm] at hsg
  have hmul := hsg.const_mul (2 : ℝ)⁻¹
  have hfn : (fun ω ↦ (2 : ℝ)⁻¹ * (2 * ⟪g₁ ω, B.toEuclideanLin (g₂ ω)⟫)) =
      fun ω ↦ ⟪g₁ ω, B.toEuclideanLin (g₂ ω)⟫ := by
    ext ω; rw [inv_mul_cancel_left₀ two_ne_zero]
  have hv : ‖(2 : ℝ)⁻¹‖₊ ^ 2 * (2 * Real.toNNReal (2 * (Bᵀ * B).trace)) =
      Real.toNNReal (Bᵀ * B).trace := by
    have h2 : 0 ≤ 2 * (Bᵀ * B).trace := mul_nonneg zero_le_two (trace_transpose_mul_self_nonneg' B)
    apply NNReal.eq; push_cast
    rw [Real.coe_toNNReal _ h2, Real.coe_toNNReal _ (trace_transpose_mul_self_nonneg' B),
      Real.norm_of_nonneg (by positivity)]
    ring
  have hc : ‖(2 : ℝ)⁻¹‖₊ * (2 * ‖B‖₊) = ‖B‖₊ := by
    apply NNReal.eq; push_cast; rw [Real.norm_of_nonneg (by positivity)]; ring
  rwa [hfn, hv, hc] at hmul

open scoped Matrix.Norms.L2Operator in
/-- **Hanson–Wright two-sided quantile tail bound for bilinear Gaussian forms**: for independent
`g₁ ~ N(0, I_{d₁})` and `g₂ ~ N(0, I_{d₂})`, any `B : Matrix d₁ d₂ ℝ`, and `t ≥ 0`,
`P.real {ω | √(2 * (Bᵀ * B).trace * t) + ‖B‖ * t < |⟪g₁ ω, B.toEuclideanLin (g₂ ω)⟫|} ≤
  2 * exp (-t)`. -/
theorem measureReal_abs_inner_bilin_gt_stdGaussian_le
    {Ω d₁ d₂ : Type*} [MeasurableSpace Ω] [Fintype d₁] [Fintype d₂] [DecidableEq d₂]
    {P : Measure Ω} {g₁ : Ω → EuclideanSpace ℝ d₁} {g₂ : Ω → EuclideanSpace ℝ d₂}
    (hg₁ : HasLaw g₁ (stdGaussian (EuclideanSpace ℝ d₁)) P)
    (hg₂ : HasLaw g₂ (stdGaussian (EuclideanSpace ℝ d₂)) P)
    (hindep : g₁ ⟂ᵢ[P] g₂) (B : Matrix d₁ d₂ ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | √(2 * (Bᵀ * B).trace * t) + ‖B‖ * t <
        |⟪g₁ ω, B.toEuclideanLin (g₂ ω)⟫|} ≤ 2 * Real.exp (-t) := by
  have hq := (hasTwoSidedSubGammaMGF_inner_bilin_stdGaussian hg₁ hg₂ hindep
    B).measureReal_abs_gt_quantile_le ht
  rwa [Real.coe_toNNReal _ (trace_transpose_mul_self_nonneg' B), coe_nnNorm] at hq

open scoped Matrix.Norms.L2Operator in
/-- **Hanson–Wright rational Bernstein tail bound for bilinear Gaussian forms**: for independent
`g₁ ~ N(0, I_{d₁})` and `g₂ ~ N(0, I_{d₂})`, any `B : Matrix d₁ d₂ ℝ`, and `t ≥ 0`,
`P.real {ω | t ≤ |⟪g₁ ω, B.toEuclideanLin (g₂ ω)⟫|} ≤
  2 * exp (-t ^ 2 / (2 * ((Bᵀ * B).trace + ‖B‖ * t)))`. -/
theorem measureReal_abs_inner_bilin_ge_stdGaussian_le
    {Ω d₁ d₂ : Type*} [MeasurableSpace Ω] [Fintype d₁] [Fintype d₂] [DecidableEq d₂]
    {P : Measure Ω} {g₁ : Ω → EuclideanSpace ℝ d₁} {g₂ : Ω → EuclideanSpace ℝ d₂}
    (hg₁ : HasLaw g₁ (stdGaussian (EuclideanSpace ℝ d₁)) P)
    (hg₂ : HasLaw g₂ (stdGaussian (EuclideanSpace ℝ d₂)) P)
    (hindep : g₁ ⟂ᵢ[P] g₂) (B : Matrix d₁ d₂ ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |⟪g₁ ω, B.toEuclideanLin (g₂ ω)⟫|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((Bᵀ * B).trace + ‖B‖ * t))) := by
  have hb := (hasTwoSidedSubGammaMGF_inner_bilin_stdGaussian hg₁ hg₂ hindep
    B).measureReal_abs_ge_le ht
  rwa [Real.coe_toNNReal _ (trace_transpose_mul_self_nonneg' B), coe_nnNorm] at hb

private lemma trace_sandwich_transpose_mul_sandwich
    {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    {S₁ : Matrix d₁ d₁ ℝ} {S₂ : Matrix d₂ d₂ ℝ} {R₁ : Matrix d₁ d₁ ℝ} {R₂ : Matrix d₂ d₂ ℝ}
    (hR₁ : R₁ᵀ = R₁) (hR₂ : R₂ᵀ = R₂) (hsq₁ : R₁ * R₁ = S₁) (hsq₂ : R₂ * R₂ = S₂)
    (M : Matrix d₁ d₂ ℝ) :
    ((R₁ * M * R₂)ᵀ * (R₁ * M * R₂)).trace = (Mᵀ * S₁ * M * S₂).trace := by
  have hmul : (R₁ * M * R₂)ᵀ * (R₁ * M * R₂) = R₂ * (Mᵀ * (R₁ * R₁) * M) * R₂ := by
    simp only [Matrix.transpose_mul, hR₁, hR₂, Matrix.mul_assoc]
  rw [hmul, hsq₁, Matrix.trace_mul_cycle, hsq₂, Matrix.trace_mul_comm]

open scoped Matrix.Norms.L2Operator in
/-- **Two-sided sub-gamma MGF bound for bilinear forms in independent centered multivariate
Gaussians**: for independent `X₁ ~ N(0, S₁)` and `X₂ ~ N(0, S₂)` (`S₁, S₂ ≽ 0`) and any
`M : Matrix d₁ d₂ ℝ`, `ω ↦ ⟪X₁ ω, M.toEuclideanLin (X₂ ω)⟫` has a two-sided sub-gamma MGF with
variance factor `(Mᵀ * S₁ * M * S₂).trace` and scale parameter `‖CFC.sqrt S₁ * M * CFC.sqrt S₂‖`. -/
theorem hasTwoSidedSubGammaMGF_inner_bilin_multivariateGaussian
    {Ω d₁ d₂ : Type*} [MeasurableSpace Ω] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {P : Measure Ω}
    {X₁ : Ω → EuclideanSpace ℝ d₁} {X₂ : Ω → EuclideanSpace ℝ d₂}
    {S₁ : Matrix d₁ d₁ ℝ} {S₂ : Matrix d₂ d₂ ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hX₁ : HasLaw X₁ (multivariateGaussian 0 S₁) P)
    (hX₂ : HasLaw X₂ (multivariateGaussian 0 S₂) P)
    (hindep : X₁ ⟂ᵢ[P] X₂) (M : Matrix d₁ d₂ ℝ) :
    HasTwoSidedSubGammaMGF (fun ω ↦ ⟪X₁ ω, M.toEuclideanLin (X₂ ω)⟫)
      (Real.toNNReal (Mᵀ * S₁ * M * S₂).trace) ‖CFC.sqrt S₁ * M * CFC.sqrt S₂‖₊ P := by
  let _ : IsProbabilityMeasure P := hX₁.isProbabilityMeasure
  let μ₁ := stdGaussian (EuclideanSpace ℝ d₁)
  let μ₂ := stdGaussian (EuclideanSpace ℝ d₂)
  let μ := μ₁.prod μ₂
  have hg₁ : HasLaw Prod.fst μ₁ μ := ⟨measurable_fst.aemeasurable, by simp [μ]⟩
  have hg₂ : HasLaw Prod.snd μ₂ μ := ⟨measurable_snd.aemeasurable, by simp [μ]⟩
  have hind_prod : (Prod.fst : EuclideanSpace ℝ d₁ × EuclideanSpace ℝ d₂ → _) ⟂ᵢ[μ] Prod.snd :=
    indepFun_prod measurable_id measurable_id
  let B : Matrix d₁ d₂ ℝ := CFC.sqrt S₁ * M * CFC.sqrt S₂
  have hsg := hasTwoSidedSubGammaMGF_inner_bilin_stdGaussian hg₁ hg₂ hind_prod B
  have hR₁ : (CFC.sqrt S₁)ᵀ = CFC.sqrt S₁ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S₁)).isHermitian.eq]
  have hR₂ : (CFC.sqrt S₂)ᵀ = CFC.sqrt S₂ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S₂)).isHermitian.eq]
  rw [trace_sandwich_transpose_mul_sandwich hR₁ hR₂
    (CFC.sqrt_mul_sqrt_self S₁ hS₁.nonneg) (CFC.sqrt_mul_sqrt_self S₂ hS₂.nonneg) M] at hsg
  let φ : EuclideanSpace ℝ d₁ × EuclideanSpace ℝ d₂ →
      EuclideanSpace ℝ d₁ × EuclideanSpace ℝ d₂ :=
    Prod.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₂))
  have hφ_meas : Measurable φ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁)).continuous.measurable.prodMap
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₂)).continuous.measurable
  have hmap_prod : μ.map φ = P.map (fun ω ↦ (X₁ ω, X₂ ω)) := by
    rw [hindep.map_prod_eq_prod_map_map hX₁.aemeasurable hX₂.aemeasurable,
      hX₁.map_eq, hX₂.map_eq, multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
      multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
    exact (Measure.map_prod_map μ₁ μ₂
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₁)).continuous.measurable
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₂)).continuous.measurable).symm
  let f : EuclideanSpace ℝ d₁ × EuclideanSpace ℝ d₂ → ℝ := fun q ↦ ⟪q.1, M.toEuclideanLin q.2⟫
  have hf_meas : Measurable f := by fun_prop
  have hcomp_eq : f ∘ φ = fun q ↦ ⟪q.1, B.toEuclideanLin q.2⟫ := by
    ext q
    simp only [Function.comp_apply, φ, f, B, Prod.map_fst, Prod.map_snd,
      Matrix.toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.toLpLin_apply]
    have hvt : (M *ᵥ (CFC.sqrt S₂ *ᵥ q.2.ofLp)) ᵥ* CFC.sqrt S₁ =
        CFC.sqrt S₁ *ᵥ (M *ᵥ (CFC.sqrt S₂ *ᵥ q.2.ofLp)) := by
      rw [← Matrix.vecMul_transpose (CFC.sqrt S₁), hR₁]
    rw [Matrix.dotProduct_mulVec, hvt]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hsg_map : HasTwoSidedSubGammaMGF f (Real.toNNReal (Mᵀ * S₁ * M * S₂).trace)
      ‖B‖₊ (μ.map φ) := by
    have hsg' : HasTwoSidedSubGammaMGF (f ∘ φ)
        (Real.toNNReal (Mᵀ * S₁ * M * S₂).trace) ‖B‖₊ μ := by
      rw [hcomp_eq]; exact hsg
    rw [← HasTwoSidedSubGammaMGF.id_map_iff hf_meas.aemeasurable,
      Measure.map_map hf_meas hφ_meas]
    exact (HasTwoSidedSubGammaMGF.id_map_iff (hf_meas.comp hφ_meas).aemeasurable).mpr hsg'
  rw [hmap_prod] at hsg_map
  exact hsg_map.of_map (T := fun ω ↦ (X₁ ω, X₂ ω)) (hX₁.aemeasurable.prodMk hX₂.aemeasurable)

open scoped Matrix.Norms.L2Operator in
/-- **Hanson–Wright two-sided quantile tail bound for bilinear forms in independent centered
multivariate Gaussians**. -/
theorem measureReal_abs_inner_bilin_gt_multivariateGaussian_le
    {Ω d₁ d₂ : Type*} [MeasurableSpace Ω] [Fintype d₁] [Fintype d₂]
    [DecidableEq d₁] [DecidableEq d₂] {P : Measure Ω}
    {X₁ : Ω → EuclideanSpace ℝ d₁} {X₂ : Ω → EuclideanSpace ℝ d₂}
    {S₁ : Matrix d₁ d₁ ℝ} {S₂ : Matrix d₂ d₂ ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hX₁ : HasLaw X₁ (multivariateGaussian 0 S₁) P)
    (hX₂ : HasLaw X₂ (multivariateGaussian 0 S₂) P)
    (hindep : X₁ ⟂ᵢ[P] X₂) (M : Matrix d₁ d₂ ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | √(2 * (Mᵀ * S₁ * M * S₂).trace * t) +
        ‖CFC.sqrt S₁ * M * CFC.sqrt S₂‖ * t < |⟪X₁ ω, M.toEuclideanLin (X₂ ω)⟫|} ≤
      2 * Real.exp (-t) := by
  have hq := (hasTwoSidedSubGammaMGF_inner_bilin_multivariateGaussian hS₁ hS₂ hX₁ hX₂ hindep
    M).measureReal_abs_gt_quantile_le ht
  have hR₁ : (CFC.sqrt S₁)ᵀ = CFC.sqrt S₁ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S₁)).isHermitian.eq]
  have hR₂ : (CFC.sqrt S₂)ᵀ = CFC.sqrt S₂ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S₂)).isHermitian.eq]
  have htr_nn : 0 ≤ (Mᵀ * S₁ * M * S₂).trace := by
    rw [← trace_sandwich_transpose_mul_sandwich hR₁ hR₂
      (CFC.sqrt_mul_sqrt_self S₁ hS₁.nonneg) (CFC.sqrt_mul_sqrt_self S₂ hS₂.nonneg) M]
    exact trace_transpose_mul_self_nonneg' _
  rwa [Real.coe_toNNReal _ htr_nn, coe_nnNorm] at hq

end BilinearHansonWright

/-! ### 3. Cluster Sample Means, Block-Diagonal Wishart Forms, and Cluster Noise Norms -/

section ClusterConcentration

/-- Empirical cluster sample mean `(s.card : ℝ)⁻¹ • ∑ i ∈ s, ε i ω` over a finite index set
`s : Finset ι`. Evaluates to `0` when `s = ∅`. -/
def clusterSampleMean {Ω ι : Type*} {p : ℕ} (s : Finset ι)
    (ε : ι → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  (s.card : ℝ)⁻¹ • ∑ i ∈ s, ε i ω

/-- Definitional unfolding of `clusterSampleMean`. -/
lemma clusterSampleMean_def {Ω ι : Type*} {p : ℕ} (s : Finset ι)
    (ε : ι → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    clusterSampleMean s ε ω = (s.card : ℝ)⁻¹ • ∑ i ∈ s, ε i ω := rfl

/-- Cluster sample mean over the empty cluster is `0`. -/
@[simp]
lemma clusterSampleMean_empty {Ω ι : Type*} {p : ℕ}
    (ε : ι → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) : clusterSampleMean ∅ ε ω = 0 := by
  simp [clusterSampleMean]

private lemma inv_card_sq_mul_card (c : ℕ) : (c : ℝ)⁻¹ ^ 2 * (c : ℝ) = (c : ℝ)⁻¹ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc; field_simp

private lemma ofLp_sum {ι κ : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ κ) (a : κ) :
    (∑ i ∈ s, f i).ofLp a = ∑ i ∈ s, (f i).ofLp a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

/-- **Frobenius-envelope norm bound for a linear transformation of a Gaussian cluster sample
mean**: for mutually independent `Z i ~ N(0, I_p)`, `ε i ω = (CFC.sqrt S).toEuclideanLin (Z i ω)`
(`S ≽ 0`), any matrix `A : Matrix (Fin q) (Fin p) ℝ`, any subset `s : Finset (Fin n)`, and any
`t ≥ 0`,
`P.real {ω | gaussianQuadEnvelope t * √((s.card : ℝ)⁻¹ * (A * S * Aᵀ).trace) <
  ‖A.toEuclideanLin (clusterSampleMean s ε ω)‖} ≤ exp (-t)`. -/
theorem measureReal_norm_matrix_clusterSampleMean_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {n p q : ℕ} {P : Measure Ω}
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (A : Matrix (Fin q) (Fin p) ℝ) (s : Finset (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | gaussianQuadEnvelope t * √((s.card : ℝ)⁻¹ * (A * S * Aᵀ).trace) <
        ‖A.toEuclideanLin
          (clusterSampleMean s (fun i ω ↦ (CFC.sqrt S).toEuclideanLin (Z i ω)) ω)‖} ≤
      Real.exp (-t) := by
  let ε : Fin n → Ω → EuclideanSpace ℝ (Fin p) :=
    fun i ω ↦ (CFC.sqrt S).toEuclideanLin (Z i ω)
  have hg := hasLaw_flattenStdGaussian_finset p hindep hZ s
  let M : Matrix (Fin q) (s × Fin p) ℝ :=
    Matrix.of fun a qb ↦ (s.card : ℝ)⁻¹ * (A * CFC.sqrt S) a qb.2
  have hlin : ∀ ω, M.toEuclideanLin
      (WithLp.toLp 2 fun qb : s × Fin p ↦ (Z qb.1.1 ω).ofLp qb.2) =
      A.toEuclideanLin (clusterSampleMean s ε ω) := fun ω ↦ by
    ext a
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      clusterSampleMean, map_smul, map_sum, PiLp.smul_apply, ofLp_sum, PiLp.toLp_apply,
      smul_eq_mul, M, Matrix.of_apply, ε]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [← Finset.sum_coe_sort s]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  open scoped Matrix.Norms.Frobenius in
  have hnorm_eq : ‖M‖ = √((s.card : ℝ)⁻¹ * (A * S * Aᵀ).trace) := by
    rw [← Real.sqrt_sq (norm_nonneg M), ← Matrix.trace_transpose_mul_self_eq_frobenius_norm_sq]
    congr 1
    have htr1 : (Mᵀ * M).trace =
        (s.card : ℝ)⁻¹ * ((A * CFC.sqrt S)ᵀ * (A * CFC.sqrt S)).trace := by
      rw [Matrix.trace_transpose_mul_self_eq_sum_sq, Matrix.trace_transpose_mul_self_eq_sum_sq]
      simp only [M, Matrix.of_apply, Fintype.sum_prod_type, mul_pow, Finset.sum_const,
        Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.mul_sum]
      rw [← mul_assoc, inv_card_sq_mul_card]
    have htr2 : ((A * CFC.sqrt S)ᵀ * (A * CFC.sqrt S)).trace = (A * S * Aᵀ).trace := by
      have hR : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
          (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq]
      rw [Matrix.transpose_mul, hR,
        show CFC.sqrt S * Aᵀ * (A * CFC.sqrt S) = CFC.sqrt S * (Aᵀ * A) * CFC.sqrt S by
          simp only [Matrix.mul_assoc],
        hS.trace_sqrt_mul_mul_sqrt (Aᵀ * A), Matrix.mul_assoc Aᵀ A S,
        Matrix.trace_mul_comm Aᵀ (A * S)]
    rw [htr1, htr2]
  have htail := hg.measureReal_norm_toEuclideanLin_gt_stdGaussian_le M ht
  open scoped Matrix.Norms.Frobenius in
  rw [hnorm_eq] at htail
  simp_rw [hlin] at htail
  exact htail

/-- **Frobenius-envelope norm bound for `(CFC.sqrt Ψ).toEuclideanLin (clusterSampleMean s ε ω)`**:
for mutually independent `Z i ~ N(0, I_p)`, `ε i ω = (CFC.sqrt S).toEuclideanLin (Z i ω)`
(`S, Ψ ≽ 0`), any subset `s : Finset (Fin n)`, and `t ≥ 0`,
`P.real {ω | gaussianQuadEnvelope t * √((s.card : ℝ)⁻¹ * (Ψ * S).trace) <
  ‖(CFC.sqrt Ψ).toEuclideanLin (clusterSampleMean s ε ω)‖} ≤ exp (-t)`. -/
theorem measureReal_norm_clusterSampleMean_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ} {P : Measure Ω}
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {S Ψ : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hΨ : Ψ.PosSemidef)
    (s : Finset (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | gaussianQuadEnvelope t * √((s.card : ℝ)⁻¹ * (Ψ * S).trace) <
        ‖(CFC.sqrt Ψ).toEuclideanLin
          (clusterSampleMean s (fun i ω ↦ (CFC.sqrt S).toEuclideanLin (Z i ω)) ω)‖} ≤
      Real.exp (-t) := by
  have h := measureReal_norm_matrix_clusterSampleMean_gt_le hindep hZ hS (CFC.sqrt Ψ) s ht
  have hR : (CFC.sqrt Ψ)ᵀ = CFC.sqrt Ψ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Ψ)).isHermitian.eq]
  have htr : (CFC.sqrt Ψ * S * (CFC.sqrt Ψ)ᵀ).trace = (Ψ * S).trace := by
    rw [hR, Matrix.trace_mul_cycle, CFC.sqrt_mul_sqrt_self Ψ hΨ.nonneg, Matrix.trace_mul_comm]
  rwa [htr] at h

open scoped Matrix.Norms.L2Operator in
/-- **Sub-gamma MGF bound for block-diagonal Wishart quadratic forms**: for mutually independent
`Z i ~ N(0, I_p)`, `ε i ω = (CFC.sqrt S).toEuclideanLin (Z i ω)` (`S ≽ 0`), symmetric
`M : Matrix (Fin p) (Fin p) ℝ`, and `s : Finset (Fin n)`, the centered sum
`ω ↦ ∑ i ∈ s, ⟪ε i ω, M.toEuclideanLin (ε i ω)⟫ - s.card * (M * S).trace` satisfies
`HasTwoSidedSubGammaMGF` with variance factor `2 * s.card * (M * S * M * S).trace` and scale
parameter `2 * ‖CFC.sqrt S * M * CFC.sqrt S‖`. -/
theorem hasTwoSidedSubGammaMGF_sum_inner_sub_trace
    {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ} {P : Measure Ω}
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {S M : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hM : M.IsHermitian)
    (s : Finset (Fin n)) :
    HasTwoSidedSubGammaMGF
      (fun ω ↦ (∑ i ∈ s, ⟪(CFC.sqrt S).toEuclideanLin (Z i ω),
          M.toEuclideanLin ((CFC.sqrt S).toEuclideanLin (Z i ω))⟫) -
        (s.card : ℝ) * (M * S).trace)
      (2 * Real.toNNReal ((s.card : ℝ) * (M * S * M * S).trace))
      (2 * ‖CFC.sqrt S * M * CFC.sqrt S‖₊) P := by
  classical
  let S₀ : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt S * M * CFC.sqrt S
  have hS₀ : S₀.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt S hM
  let B : Matrix (s × Fin p) (s × Fin p) ℝ :=
    Matrix.of fun ia jb ↦ if ia.1 = jb.1 then S₀ ia.2 jb.2 else 0
  have hB : B.IsHermitian := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.conjTranspose_apply, B, Matrix.of_apply, star_trivial]
    by_cases hij : i = j
    · subst hij; simpa using (hS₀.apply b a).symm
    · simp [hij, Ne.symm hij]
  have hg := hasLaw_flattenStdGaussian_finset p hindep hZ s
  have hsg := hg.hasTwoSidedSubGammaMGF_inner_toEuclideanLin_sub_trace_stdGaussian hB
  have hquad : ∀ ω,
      ⟪WithLp.toLp 2 fun q : s × Fin p ↦ (Z q.1.1 ω).ofLp q.2,
        B.toEuclideanLin (WithLp.toLp 2 fun q : s × Fin p ↦ (Z q.1.1 ω).ofLp q.2)⟫ =
      ∑ i ∈ s, ⟪(CFC.sqrt S).toEuclideanLin (Z i ω),
        M.toEuclideanLin ((CFC.sqrt S).toEuclideanLin (Z i ω))⟫ := fun ω ↦ by
    rw [← Finset.sum_coe_sort s]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      dotProduct, Matrix.mulVec, B, Matrix.of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hstep := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin S M (Z i.1 ω)
    simp only [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      dotProduct, Matrix.mulVec] at hstep
    rw [hstep]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]
    simp [S₀]
  have htr1 : B.trace = (s.card : ℝ) * (M * S).trace := by
    change (∑ ia : s × Fin p, B ia ia) = (s.card : ℝ) * (M * S).trace
    simp only [B, Matrix.of_apply, Fintype.sum_prod_type, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← hS.trace_sqrt_mul_mul_sqrt M]
    rfl
  have htr2 : (B * B).trace = (s.card : ℝ) * (M * S * M * S).trace := by
    have hBB : (B * B).trace = (s.card : ℝ) * (S₀ * S₀).trace := by
      change (∑ x : s × Fin p, ∑ y : s × Fin p, B x y * B y x) =
        (s.card : ℝ) * (∑ a : Fin p, ∑ b : Fin p, S₀ a b * S₀ b a)
      simp only [Fintype.sum_prod_type, B, Matrix.of_apply, mul_ite, ite_mul, zero_mul, mul_zero]
      have hrow : ∀ i : s, (∑ a : Fin p, ∑ j : s, ∑ b : Fin p,
          if j = i then (if i = j then S₀ a b * S₀ b a else 0) else 0) =
          ∑ a : Fin p, ∑ b : Fin p, S₀ a b * S₀ b a := fun i ↦ by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp)]
        simp only [↓reduceIte]
      simp_rw [hrow]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [hBB, hS.trace_sqrt_mul_mul_sqrt_mul_self M]
  have hop : ‖B‖₊ ≤ ‖S₀‖₊ := by
    change ‖B‖ ≤ ‖S₀‖
    rw [← Matrix.l2_opNorm_toEuclideanCLM B, ← Matrix.l2_opNorm_toEuclideanCLM S₀]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    let wi : s → EuclideanSpace ℝ (Fin p) := fun i ↦ WithLp.toLp 2 fun a : Fin p ↦ w.ofLp (i, a)
    have hBw : ∀ i : s, ∀ a : Fin p, (B.toEuclideanLin w).ofLp (i, a) =
        (S₀.toEuclideanLin (wi i)).ofLp a := fun i a ↦ by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, B, Matrix.of_apply,
        Fintype.sum_prod_type, wi]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]
      simp
    have hsq : ‖B.toEuclideanLin w‖ ^ 2 ≤ (‖S₀‖ * ‖w‖) ^ 2 := by
      calc ‖B.toEuclideanLin w‖ ^ 2
          = ∑ i : s, ∑ a : Fin p, ((B.toEuclideanLin w).ofLp (i, a)) ^ 2 := by
            simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
        _ = ∑ i : s, ‖S₀.toEuclideanLin (wi i)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [EuclideanSpace.real_norm_sq_eq]
            exact Finset.sum_congr rfl fun a _ ↦ by rw [hBw i a]
        _ ≤ ∑ i : s, (‖S₀‖ * ‖wi i‖) ^ 2 := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec S₀ (wi i)) 2
        _ = (‖S₀‖ * ‖w‖) ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]
            have hw : ∑ i : s, ‖wi i‖ ^ 2 = ‖w‖ ^ 2 := by
              simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, wi]
            rw [hw]
    rw [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg S₀) (norm_nonneg w))).mp hsq
  simp_rw [hquad, htr1, htr2] at hsg
  exact hsg.mono le_rfl (mul_le_mul_of_nonneg_left hop zero_le_two)

open scoped Matrix.Norms.L2Operator in
/-- **Hanson–Wright two-sided quantile tail bound for block-diagonal Wishart quadratic forms**:
for mutually independent `Z i ~ N(0, I_p)`, `ε i ω = (CFC.sqrt S).toEuclideanLin (Z i ω)`
(`S ≽ 0`), symmetric `M : Matrix (Fin p) (Fin p) ℝ`, `s : Finset (Fin n)`, and `t ≥ 0`,
`P.real {ω | 2 * √(s.card * (M * S * M * S).trace * t) + 2 * ‖CFC.sqrt S * M * CFC.sqrt S‖ * t <
  |∑ i ∈ s, ⟪ε i ω, M.toEuclideanLin (ε i ω)⟫ - s.card * (M * S).trace|} ≤ 2 * exp (-t)`. -/
theorem measureReal_abs_sum_inner_sub_trace_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ} {P : Measure Ω}
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {S M : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hM : M.IsHermitian)
    (s : Finset (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 2 * √((s.card : ℝ) * (M * S * M * S).trace * t) +
        2 * ‖CFC.sqrt S * M * CFC.sqrt S‖ * t <
        |(∑ i ∈ s, ⟪(CFC.sqrt S).toEuclideanLin (Z i ω),
            M.toEuclideanLin ((CFC.sqrt S).toEuclideanLin (Z i ω))⟫) -
          (s.card : ℝ) * (M * S).trace|} ≤ 2 * Real.exp (-t) := by
  have hq := (hasTwoSidedSubGammaMGF_sum_inner_sub_trace hindep hZ hS hM
    s).measureReal_abs_gt_quantile_le ht
  have htr_nn : 0 ≤ (M * S * M * S).trace := by
    rw [← hS.trace_sqrt_mul_mul_sqrt_mul_self M]
    exact (Matrix.isHermitian_sqrt_mul_mul_sqrt S hM).trace_mul_self_nonneg
  have hsqrt : √(2 * ((2 * Real.toNNReal ((s.card : ℝ) * (M * S * M * S).trace) : ℝ≥0) : ℝ) * t) =
      2 * √((s.card : ℝ) * (M * S * M * S).trace * t) := by
    push_cast
    rw [Real.coe_toNNReal _ (by positivity),
      show 2 * (2 * ((s.card : ℝ) * (M * S * M * S).trace)) * t =
        2 ^ 2 * ((s.card : ℝ) * (M * S * M * S).trace * t) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  rw [hsqrt] at hq; push_cast at hq; exact hq

open scoped Matrix.Norms.L2Operator in
/-- **Hanson–Wright rational Bernstein tail bound for block-diagonal Wishart quadratic forms**:
for mutually independent `Z i ~ N(0, I_p)`, `ε i ω = (CFC.sqrt S).toEuclideanLin (Z i ω)`
(`S ≽ 0`), symmetric `M : Matrix (Fin p) (Fin p) ℝ`, `s : Finset (Fin n)`, and `t ≥ 0`,
`P.real {ω | t ≤ |∑ i ∈ s, ⟪ε i ω, M.toEuclideanLin (ε i ω)⟫ - s.card * (M * S).trace|} ≤
  2 * exp (-t ^ 2 / (4 * (s.card * (M * S * M * S).trace +
    ‖CFC.sqrt S * M * CFC.sqrt S‖ * t)))`. -/
theorem measureReal_abs_sum_inner_sub_trace_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ} {P : Measure Ω}
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {S M : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hM : M.IsHermitian)
    (s : Finset (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(∑ i ∈ s, ⟪(CFC.sqrt S).toEuclideanLin (Z i ω),
        M.toEuclideanLin ((CFC.sqrt S).toEuclideanLin (Z i ω))⟫) -
      (s.card : ℝ) * (M * S).trace|} ≤
      2 * Real.exp (-t ^ 2 / (4 * ((s.card : ℝ) * (M * S * M * S).trace +
        ‖CFC.sqrt S * M * CFC.sqrt S‖ * t))) := by
  have hb := (hasTwoSidedSubGammaMGF_sum_inner_sub_trace hindep hZ hS hM
    s).measureReal_abs_ge_le ht
  have htr_nn : 0 ≤ (M * S * M * S).trace := by
    rw [← hS.trace_sqrt_mul_mul_sqrt_mul_self M]
    exact (Matrix.isHermitian_sqrt_mul_mul_sqrt S hM).trace_mul_self_nonneg
  push_cast at hb; rw [Real.coe_toNNReal _ (by positivity)] at hb
  refine hb.trans_eq ?_; congr 2; ring

lemma inner_sqrt_mul_mul_sqrt_pair {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (M : Matrix (Fin p) (Fin p) ℝ) (x y : EuclideanSpace ℝ (Fin p)) :
    ⟪(CFC.sqrt S).toEuclideanLin x, M.toEuclideanLin ((CFC.sqrt S).toEuclideanLin y)⟫ =
      ⟪x, (CFC.sqrt S * M * CFC.sqrt S).toEuclideanLin y⟫ := by
  have hR : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
  have hvt : (M *ᵥ (CFC.sqrt S *ᵥ y.ofLp)) ᵥ* CFC.sqrt S =
      CFC.sqrt S *ᵥ (M *ᵥ (CFC.sqrt S *ᵥ y.ofLp)) := by
    rw [← Matrix.vecMul_transpose (CFC.sqrt S) (M *ᵥ (CFC.sqrt S *ᵥ y.ofLp)), hR]
  rw [Matrix.dotProduct_mulVec, hvt]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

open scoped Matrix.Norms.L2Operator in
/-- **Hanson–Wright two-sided tail bound for `⟪clusterSampleMean s ε, M (ε j)⟫` when `j ∉ s`**:
when `j ∉ s`, `clusterSampleMean s ε` and `ε j` are independent, yielding the sharp bilinear
Gaussian tail bound with probability at most `2 * exp (-t)`. -/
theorem measureReal_abs_inner_clusterSampleMean_gt_le_of_notMem
    {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ} {P : Measure Ω}
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (M : Matrix (Fin p) (Fin p) ℝ) {s : Finset (Fin n)} {j : Fin n} (hj : j ∉ s)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | √(2 * ((s.card : ℝ)⁻¹ * (Mᵀ * S * M * S).trace) * t) +
        √((s.card : ℝ)⁻¹) * ‖CFC.sqrt S * M * CFC.sqrt S‖ * t <
        |⟪clusterSampleMean s (fun i ω ↦ (CFC.sqrt S).toEuclideanLin (Z i ω)) ω,
          M.toEuclideanLin ((CFC.sqrt S).toEuclideanLin (Z j ω))⟫|} ≤ 2 * Real.exp (-t) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let ε : Fin n → Ω → EuclideanSpace ℝ (Fin p) := fun i ω ↦ (CFC.sqrt S).toEuclideanLin (Z i ω)
  let g₁ : Ω → EuclideanSpace ℝ (s × Fin p) :=
    fun ω ↦ WithLp.toLp 2 fun q : s × Fin p ↦ (Z q.1.1 ω).ofLp q.2
  have hg₁ : HasLaw g₁ (stdGaussian (EuclideanSpace ℝ (s × Fin p))) P :=
    hasLaw_flattenStdGaussian_finset p hindep hZ s
  have hind_g : g₁ ⟂ᵢ[P] Z j := by
    let φ₁ : (s → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (s × Fin p) :=
      fun x ↦ WithLp.toLp 2 fun q : s × Fin p ↦ (x q.1).ofLp q.2
    have hφ₁ : Measurable φ₁ :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : s × Fin p ↦ ℝ)).symm.continuous.measurable.comp
        (measurable_pi_iff.mpr fun q ↦
          (EuclideanSpace.proj (𝕜 := ℝ) q.2).continuous.measurable.comp (measurable_pi_apply q.1))
    exact (hindep.indepFun_finset₀ s {j} (Finset.disjoint_singleton_right.mpr hj)
      (fun i ↦ (hZ i).aemeasurable)).comp hφ₁
      (measurable_pi_apply (⟨j, Finset.mem_singleton_self j⟩ : ({j} : Finset (Fin n))))
  let S₀ : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt S * M * CFC.sqrt S
  let B : Matrix (s × Fin p) (Fin p) ℝ := Matrix.of fun ia b ↦ (s.card : ℝ)⁻¹ * S₀ ia.2 b
  have hinner : ∀ ω, ⟪g₁ ω, B.toEuclideanLin (Z j ω)⟫ =
      ⟪clusterSampleMean s ε ω, M.toEuclideanLin (ε j ω)⟫ := fun ω ↦ by
    have hstep : ∀ i : s, ⟪Z i.1 ω, S₀.toEuclideanLin (Z j ω)⟫ =
        ⟪ε i.1 ω, M.toEuclideanLin (ε j ω)⟫ := fun i ↦
      (inner_sqrt_mul_mul_sqrt_pair M (Z i.1 ω) (Z j ω)).symm
    calc ⟪g₁ ω, B.toEuclideanLin (Z j ω)⟫
        = ∑ i : s, (s.card : ℝ)⁻¹ * ⟪Z i.1 ω, S₀.toEuclideanLin (Z j ω)⟫ := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
            dotProduct, Matrix.mulVec, B, Matrix.of_apply, Fintype.sum_prod_type, g₁]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [mul_assoc, ← Finset.mul_sum]
      _ = ⟪clusterSampleMean s ε ω, M.toEuclideanLin (ε j ω)⟫ := by
          simp_rw [hstep]
          rw [← Finset.mul_sum,
            Finset.sum_coe_sort s (fun i ↦ ⟪ε i ω, M.toEuclideanLin (ε j ω)⟫),
            clusterSampleMean, inner_smul_left, sum_inner,
            show starRingEnd ℝ = RingHom.id ℝ from rfl]
          rfl
  have htr : (Bᵀ * B).trace = (s.card : ℝ)⁻¹ * (Mᵀ * S * M * S).trace := by
    have hR : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq]
    rw [← trace_sandwich_transpose_mul_sandwich hR hR
      (CFC.sqrt_mul_sqrt_self S hS.nonneg) (CFC.sqrt_mul_sqrt_self S hS.nonneg) M,
      Matrix.trace_transpose_mul_self_eq_sum_sq, Matrix.trace_transpose_mul_self_eq_sum_sq]
    simp only [B, Matrix.of_apply, Fintype.sum_prod_type, mul_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← Finset.mul_sum, S₀]
    rw [← mul_assoc, inv_card_sq_mul_card]
  have hop : ‖B‖ ≤ √((s.card : ℝ)⁻¹) * ‖S₀‖ := by
    have hsq : ∀ v : EuclideanSpace ℝ (Fin p),
        ‖B.toEuclideanLin v‖ ^ 2 ≤ (√((s.card : ℝ)⁻¹) * ‖S₀‖ * ‖v‖) ^ 2 := fun v ↦ by
      calc ‖B.toEuclideanLin v‖ ^ 2
          = ∑ i : s, ∑ a : Fin p, ((B.toEuclideanLin v).ofLp (i, a)) ^ 2 := by
            simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
        _ = ∑ i : s, ∑ a : Fin p, ((s.card : ℝ)⁻¹ * (S₀.toEuclideanLin v).ofLp a) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
            simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, B, Matrix.of_apply]
            simp only [mul_assoc, ← Finset.mul_sum]
        _ = (s.card : ℝ)⁻¹ * ‖S₀.toEuclideanLin v‖ ^ 2 := by
            simp only [mul_pow, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_coe, nsmul_eq_mul, ← EuclideanSpace.real_norm_sq_eq]
            rw [← mul_assoc, inv_card_sq_mul_card]
        _ ≤ (s.card : ℝ)⁻¹ * (‖S₀‖ * ‖v‖) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec S₀ v) 2) (by positivity)
        _ = (√((s.card : ℝ)⁻¹) * ‖S₀‖ * ‖v‖) ^ 2 := by
            simp only [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg s.card))]; ring
    change ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ √((s.card : ℝ)⁻¹) * ‖S₀‖
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsq v)
  have htail := measureReal_abs_inner_bilin_gt_stdGaussian_le hg₁ (hZ j) hind_g B ht
  have hsub : {ω | √(2 * ((s.card : ℝ)⁻¹ * (Mᵀ * S * M * S).trace) * t) +
        √((s.card : ℝ)⁻¹) * ‖S₀‖ * t <
        |⟪clusterSampleMean s ε ω, M.toEuclideanLin (ε j ω)⟫|} ⊆
      {ω | √(2 * (Bᵀ * B).trace * t) + ‖B‖ * t < |⟪g₁ ω, B.toEuclideanLin (Z j ω)⟫|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, htr, hinner ω] at hω ⊢
    exact (by gcongr : √(2 * ((s.card : ℝ)⁻¹ * (Mᵀ * S * M * S).trace) * t) + ‖B‖ * t ≤
      √(2 * ((s.card : ℝ)⁻¹ * (Mᵀ * S * M * S).trace) * t) +
        √((s.card : ℝ)⁻¹) * ‖S₀‖ * t).trans_lt hω
  exact (measureReal_mono hsub).trans htail

private lemma clusterSampleMean_insert_erase_split
    {Ω : Type*} {n p : ℕ} (ε : Fin n → Ω → EuclideanSpace ℝ (Fin p))
    {s : Finset (Fin n)} {j : Fin n} (hj : j ∈ s) (ω : Ω) :
    clusterSampleMean s ε ω = (s.card : ℝ)⁻¹ • ε j ω +
      (((s.erase j).card : ℝ) / (s.card : ℝ)) • clusterSampleMean (s.erase j) ε ω := by
  simp only [clusterSampleMean]
  rw [← Finset.add_sum_erase s (fun i ↦ ε i ω) hj, smul_add]
  congr 1
  rcases eq_or_ne (s.erase j).card 0 with h0 | hpos
  · rw [Finset.card_eq_zero.mp h0]; simp
  · have hpos' : ((s.erase j).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos
    rw [smul_smul]; congr 1; field_simp

open scoped Matrix.Norms.L2Operator in
/-- **Hanson–Wright centered two-sided tail bound for `⟪clusterSampleMean s ε, M (ε j)⟫` when
`j ∈ s`**: splitting `j` out from `s.erase j` bounds the deviation around
`(s.card : ℝ)⁻¹ * (M * S).trace` with probability at most `4 * exp (-t)`. -/
theorem measureReal_abs_inner_clusterSampleMean_sub_trace_gt_le_of_mem
    {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ} {P : Measure Ω}
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {S M : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hM : M.IsHermitian)
    {s : Finset (Fin n)} {j : Fin n} (hj : j ∈ s) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (s.card : ℝ)⁻¹ *
        (2 * √((M * S * M * S).trace * t) + 2 * ‖CFC.sqrt S * M * CFC.sqrt S‖ * t) +
        (√(2 * ((s.card : ℝ)⁻¹ * (M * S * M * S).trace) * t) +
          √((s.card : ℝ)⁻¹) * ‖CFC.sqrt S * M * CFC.sqrt S‖ * t) <
        |⟪clusterSampleMean s (fun i ω ↦ (CFC.sqrt S).toEuclideanLin (Z i ω)) ω,
          M.toEuclideanLin ((CFC.sqrt S).toEuclideanLin (Z j ω))⟫ -
          (s.card : ℝ)⁻¹ * (M * S).trace|} ≤ 4 * Real.exp (-t) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let ε : Fin n → Ω → EuclideanSpace ℝ (Fin p) := fun i ω ↦ (CFC.sqrt S).toEuclideanLin (Z i ω)
  let S₀ : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt S * M * CFC.sqrt S
  let vTr : ℝ := (M * S * M * S).trace
  have hvTr_nn : 0 ≤ vTr := by
    dsimp [vTr]; rw [← hS.trace_sqrt_mul_mul_sqrt_mul_self M]
    exact (Matrix.isHermitian_sqrt_mul_mul_sqrt S hM).trace_mul_self_nonneg
  let D : Ω → ℝ := fun ω ↦ (s.card : ℝ)⁻¹ * (⟪ε j ω, M.toEuclideanLin (ε j ω)⟫ - (M * S).trace)
  let R : Ω → ℝ := fun ω ↦ (((s.erase j).card : ℝ) / (s.card : ℝ)) *
    ⟪clusterSampleMean (s.erase j) ε ω, M.toEuclideanLin (ε j ω)⟫
  have hsplit : ∀ ω, ⟪clusterSampleMean s ε ω, M.toEuclideanLin (ε j ω)⟫ -
      (s.card : ℝ)⁻¹ * (M * S).trace = D ω + R ω := fun ω ↦ by
    rw [clusterSampleMean_insert_erase_split ε hj ω, inner_add_left, inner_smul_left,
      inner_smul_left, show starRingEnd ℝ = RingHom.id ℝ from rfl]
    dsimp [D, R]; ring
  let a : ℝ := (s.card : ℝ)⁻¹ * (2 * √(vTr * t) + 2 * ‖S₀‖ * t)
  let b : ℝ := √(2 * ((s.card : ℝ)⁻¹ * vTr) * t) + √((s.card : ℝ)⁻¹) * ‖S₀‖ * t
  have hD_tail : P.real {ω | a < |D ω|} ≤ 2 * Real.exp (-t) := by
    have hdiag := measureReal_abs_sum_inner_sub_trace_gt_le hindep hZ hS hM {j} ht
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at hdiag
    have hc_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, hj⟩)
    refine (measureReal_mono fun ω hω ↦ ?_).trans hdiag
    simp only [Set.mem_ofPred_eq, D, abs_mul, abs_of_pos (inv_pos.mpr hc_pos), a] at hω ⊢
    exact (mul_lt_mul_iff_right₀ (inv_pos.mpr hc_pos)).mp hω
  have hR_tail : P.real {ω | b < |R ω|} ≤ 2 * Real.exp (-t) := by
    have hoff := measureReal_abs_inner_clusterSampleMean_gt_le_of_notMem hindep hZ hS M
      (Finset.notMem_erase j s) ht
    have hMT : Mᵀ = M := hM.eq
    rw [hMT] at hoff
    have hc_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, hj⟩)
    have her_le : ((s.erase j).card : ℝ) ≤ s.card := Nat.cast_le.mpr Finset.card_erase_le
    let r : ℝ := ((s.erase j).card : ℝ) / (s.card : ℝ)
    have hr0 : 0 ≤ r := by positivity
    have hvar_le : r ^ 2 * ((s.erase j).card : ℝ)⁻¹ ≤ (s.card : ℝ)⁻¹ := by
      dsimp [r]
      rcases eq_or_ne (s.erase j).card 0 with h0 | hpos
      · rw [h0]; simp
      · have hpos' : ((s.erase j).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos
        calc (((s.erase j).card : ℝ) / (s.card : ℝ)) ^ 2 * ((s.erase j).card : ℝ)⁻¹
            = ((s.erase j).card : ℝ) / (s.card : ℝ) ^ 2 := by field_simp
          _ ≤ (s.card : ℝ) / (s.card : ℝ) ^ 2 := by gcongr
          _ = (s.card : ℝ)⁻¹ := by rw [sq]; exact div_self_mul_self' _
    have hop_le : r * √(((s.erase j).card : ℝ)⁻¹) ≤ √((s.card : ℝ)⁻¹) := by
      rw [← Real.sqrt_sq hr0, ← Real.sqrt_mul (sq_nonneg r)]
      exact Real.sqrt_le_sqrt hvar_le
    refine (measureReal_mono fun ω hω ↦ ?_).trans hoff
    simp only [Set.mem_ofPred_eq, R, abs_mul] at hω ⊢
    change b < |r| * |⟪clusterSampleMean (s.erase j) ε ω, M.toEuclideanLin (ε j ω)⟫| at hω
    rw [abs_of_nonneg hr0] at hω
    rcases eq_or_ne r 0 with hr_eq | hr_ne
    · rw [hr_eq, zero_mul] at hω; linarith [show 0 ≤ b by positivity]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_ne)
      have h1 : √(2 * (((s.erase j).card : ℝ)⁻¹ * vTr) * t) ≤
          r⁻¹ * √(2 * ((s.card : ℝ)⁻¹ * vTr) * t) := by
        rw [le_inv_mul_iff₀ hr_pos, ← Real.sqrt_sq hr0, ← Real.sqrt_mul (sq_nonneg r)]
        exact Real.sqrt_le_sqrt (by
          calc r ^ 2 * (2 * (((s.erase j).card : ℝ)⁻¹ * vTr) * t)
              = 2 * ((r ^ 2 * ((s.erase j).card : ℝ)⁻¹) * vTr) * t := by ring
            _ ≤ 2 * ((s.card : ℝ)⁻¹ * vTr) * t := by gcongr)
      have h2 : √(((s.erase j).card : ℝ)⁻¹) * ‖S₀‖ * t ≤
          r⁻¹ * (√((s.card : ℝ)⁻¹) * ‖S₀‖ * t) := by
        rw [le_inv_mul_iff₀ hr_pos]
        calc r * (√(((s.erase j).card : ℝ)⁻¹) * ‖S₀‖ * t)
            = (r * √(((s.erase j).card : ℝ)⁻¹)) * ‖S₀‖ * t := by ring
          _ ≤ √((s.card : ℝ)⁻¹) * ‖S₀‖ * t := by gcongr
      have hlt : r⁻¹ * b < |⟪clusterSampleMean (s.erase j) ε ω, M.toEuclideanLin (ε j ω)⟫| :=
        (inv_mul_lt_iff₀ hr_pos).mpr hω
      exact (add_le_add h1 h2).trans_lt (by simpa [b, mul_add] using hlt)
  have hsub : {ω | a + b < |⟪clusterSampleMean s ε ω, M.toEuclideanLin (ε j ω)⟫ -
        (s.card : ℝ)⁻¹ * (M * S).trace|} ⊆ {ω | a < |D ω|} ∪ {ω | b < |R ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, hsplit ω] at hω ⊢
    by_contra! hnot
    linarith [(abs_add_le (D ω) (R ω)).trans (add_le_add hnot.1 hnot.2)]
  calc P.real {ω | a + b < |⟪clusterSampleMean s ε ω, M.toEuclideanLin (ε j ω)⟫ -
        (s.card : ℝ)⁻¹ * (M * S).trace|}
      ≤ P.real ({ω | a < |D ω|} ∪ {ω | b < |R ω|}) := measureReal_mono hsub
    _ ≤ P.real {ω | a < |D ω|} + P.real {ω | b < |R ω|} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-t) + 2 * Real.exp (-t) := add_le_add hD_tail hR_tail
    _ = 4 * Real.exp (-t) := by ring

open scoped Matrix.Norms.L2Operator in
/-- **Hanson–Wright uncentered two-sided tail bound for `⟪clusterSampleMean s ε, M (ε j)⟫` when
`j ∈ s`**. -/
theorem measureReal_abs_inner_clusterSampleMean_gt_le_of_mem
    {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ} {P : Measure Ω}
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {S M : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hM : M.IsHermitian)
    {s : Finset (Fin n)} {j : Fin n} (hj : j ∈ s) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (s.card : ℝ)⁻¹ * |(M * S).trace| +
        (s.card : ℝ)⁻¹ *
          (2 * √((M * S * M * S).trace * t) + 2 * ‖CFC.sqrt S * M * CFC.sqrt S‖ * t) +
        (√(2 * ((s.card : ℝ)⁻¹ * (M * S * M * S).trace) * t) +
          √((s.card : ℝ)⁻¹) * ‖CFC.sqrt S * M * CFC.sqrt S‖ * t) <
        |⟪clusterSampleMean s (fun i ω ↦ (CFC.sqrt S).toEuclideanLin (Z i ω)) ω,
          M.toEuclideanLin ((CFC.sqrt S).toEuclideanLin (Z j ω))⟫|} ≤ 4 * Real.exp (-t) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let ε : Fin n → Ω → EuclideanSpace ℝ (Fin p) := fun i ω ↦ (CFC.sqrt S).toEuclideanLin (Z i ω)
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_abs_inner_clusterSampleMean_sub_trace_gt_le_of_mem hindep hZ hS hM hj ht)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h1 : |⟪clusterSampleMean s ε ω, M.toEuclideanLin (ε j ω)⟫| ≤
      |(s.card : ℝ)⁻¹ * (M * S).trace| +
        |⟪clusterSampleMean s ε ω, M.toEuclideanLin (ε j ω)⟫ -
          (s.card : ℝ)⁻¹ * (M * S).trace| := by
    simpa [add_sub_cancel] using abs_add_le ((s.card : ℝ)⁻¹ * (M * S).trace)
      (⟪clusterSampleMean s ε ω, M.toEuclideanLin (ε j ω)⟫ - (s.card : ℝ)⁻¹ * (M * S).trace)
  rw [show |(s.card : ℝ)⁻¹ * (M * S).trace| = (s.card : ℝ)⁻¹ * |(M * S).trace| by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg s.card))]] at h1
  linarith

open scoped Matrix.Norms.L2Operator in
/-- **Uniform Hanson–Wright two-sided tail bound for `⟪clusterSampleMean s ε, M (ε j)⟫` for any
index `j : Fin n`** (covering both `j ∉ s` and `j ∈ s`). -/
theorem measureReal_abs_inner_clusterSampleMean_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ} {P : Measure Ω}
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {S M : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (hM : M.IsHermitian)
    (s : Finset (Fin n)) (j : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (s.card : ℝ)⁻¹ * |(M * S).trace| +
        (s.card : ℝ)⁻¹ *
          (2 * √((M * S * M * S).trace * t) + 2 * ‖CFC.sqrt S * M * CFC.sqrt S‖ * t) +
        (√(2 * ((s.card : ℝ)⁻¹ * (M * S * M * S).trace) * t) +
          √((s.card : ℝ)⁻¹) * ‖CFC.sqrt S * M * CFC.sqrt S‖ * t) <
        |⟪clusterSampleMean s (fun i ω ↦ (CFC.sqrt S).toEuclideanLin (Z i ω)) ω,
          M.toEuclideanLin ((CFC.sqrt S).toEuclideanLin (Z j ω))⟫|} ≤ 4 * Real.exp (-t) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  by_cases hj : j ∈ s
  · exact measureReal_abs_inner_clusterSampleMean_gt_le_of_mem hindep hZ hS hM hj ht
  · have hoff := measureReal_abs_inner_clusterSampleMean_gt_le_of_notMem hindep hZ hS M hj ht
    have hMT : Mᵀ = M := hM.eq
    rw [hMT] at hoff
    have hvTr_nn : 0 ≤ (M * S * M * S).trace := by
      rw [← hS.trace_sqrt_mul_mul_sqrt_mul_self M]
      exact (Matrix.isHermitian_sqrt_mul_mul_sqrt S hM).trace_mul_self_nonneg
    have hsub : {ω | (s.card : ℝ)⁻¹ * |(M * S).trace| +
          (s.card : ℝ)⁻¹ *
            (2 * √((M * S * M * S).trace * t) + 2 * ‖CFC.sqrt S * M * CFC.sqrt S‖ * t) +
          (√(2 * ((s.card : ℝ)⁻¹ * (M * S * M * S).trace) * t) +
            √((s.card : ℝ)⁻¹) * ‖CFC.sqrt S * M * CFC.sqrt S‖ * t) <
          |⟪clusterSampleMean s (fun i ω ↦ (CFC.sqrt S).toEuclideanLin (Z i ω)) ω,
            M.toEuclideanLin ((CFC.sqrt S).toEuclideanLin (Z j ω))⟫|} ⊆
        {ω | √(2 * ((s.card : ℝ)⁻¹ * (M * S * M * S).trace) * t) +
          √((s.card : ℝ)⁻¹) * ‖CFC.sqrt S * M * CFC.sqrt S‖ * t <
          |⟪clusterSampleMean s (fun i ω ↦ (CFC.sqrt S).toEuclideanLin (Z i ω)) ω,
            M.toEuclideanLin ((CFC.sqrt S).toEuclideanLin (Z j ω))⟫|} := by
      intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
      have hextra : 0 ≤ (s.card : ℝ)⁻¹ * |(M * S).trace| + (s.card : ℝ)⁻¹ *
          (2 * √((M * S * M * S).trace * t) + 2 * ‖CFC.sqrt S * M * CFC.sqrt S‖ * t) := by
        positivity
      linarith
    exact (measureReal_mono hsub).trans (hoff.trans (by linarith [Real.exp_pos (-t)]))

/-- Weighted cluster noise matrix `∑ i ∈ s, (v i) • (A (ε i ω)) ⊗ e_iᵀ` in
`Matrix (Fin q) (Fin n) ℝ`, whose `i`-th column is `v i • A.toEuclideanLin (ε i ω)` for
`i ∈ s` and `0` otherwise. -/
def clusterNoiseMatrix {Ω : Type*} {n p q : ℕ} (s : Finset (Fin n))
    (A : Matrix (Fin q) (Fin p) ℝ) (ε : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (v : Fin n → ℝ)
    (ω : Ω) : Matrix (Fin q) (Fin n) ℝ :=
  Matrix.of fun a i ↦ if i ∈ s then v i * (A.toEuclideanLin (ε i ω)).ofLp a else 0

/-- Expansion of `clusterNoiseMatrix` as a weighted finite sum of rank-one column matrices. -/
theorem clusterNoiseMatrix_eq_sum {Ω : Type*} {n p q : ℕ} (s : Finset (Fin n))
    (A : Matrix (Fin q) (Fin p) ℝ) (ε : Fin n → Ω → EuclideanSpace ℝ (Fin p)) (v : Fin n → ℝ)
    (ω : Ω) :
    clusterNoiseMatrix s A ε v ω =
      ∑ i ∈ s, (v i) •
        Matrix.of fun a j ↦ if j = i then (A.toEuclideanLin (ε i ω)).ofLp a else 0 := by
  ext a j
  simp only [clusterNoiseMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    mul_ite, mul_zero]
  by_cases hj : j ∈ s
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro habs; exact absurd hj habs
  · rw [ite_eq_right hj, Finset.sum_eq_zero]
    intro i hi; have hij : j ≠ i := fun h ↦ hj (h ▸ hi); rw [ite_eq_right hij]

open scoped Matrix.Norms.L2Operator in
/-- **Euclidean operator-norm concentration for weighted Gaussian cluster noise matrices**:
for mutually independent `Z i ~ N(0, I_p)`, `ε i ω = (CFC.sqrt S).toEuclideanLin (Z i ω)`
(`S ≽ 0`), left linear map `A : Matrix (Fin q) (Fin p) ℝ`, cluster `s : Finset (Fin n)`, weights
`v : Fin n → ℝ`, and `u ≥ 0`,
`P.real {ω | ‖A * CFC.sqrt S‖ * √(∑ i ∈ s, v i ^ 2) +
  √((Aᵀ * A * S).trace) * ‖fun i ↦ if i ∈ s then v i else 0‖ +
  u * ‖A * CFC.sqrt S‖ * ‖fun i ↦ if i ∈ s then v i else 0‖ <
  ‖clusterNoiseMatrix s A ε v ω‖} ≤ exp (-u ^ 2 / 2)`. -/
theorem measureReal_opNorm_clusterNoise_gt_le
    {Ω : Type*} [MeasurableSpace Ω] {n p q : ℕ} {P : Measure Ω}
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin p)} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian (EuclideanSpace ℝ (Fin p))) P)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (A : Matrix (Fin q) (Fin p) ℝ) (s : Finset (Fin n)) (v : Fin n → ℝ)
    {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | ‖A * CFC.sqrt S‖ * √(∑ i ∈ s, v i ^ 2) +
        √((Aᵀ * A * S).trace) * ‖fun i ↦ if i ∈ s then v i else 0‖ +
        u * ‖A * CFC.sqrt S‖ * ‖fun i ↦ if i ∈ s then v i else 0‖ <
        ‖clusterNoiseMatrix s A (fun i ω ↦ (CFC.sqrt S).toEuclideanLin (Z i ω)) v ω‖} ≤
      Real.exp (-u ^ 2 / 2) := by
  let G : Ω → Matrix (Fin p) (Fin n) ℝ := fun ω ↦ Matrix.of fun b i ↦ (Z i ω).ofLp b
  have hG : HasLaw G (stdGaussianMatrix p n) P := hasLaw_stdGaussianMatrix_of_cols n p hindep hZ
  let T : Matrix (Fin q) (Fin p) ℝ := A * CFC.sqrt S
  let w : Fin n → ℝ := fun i ↦ if i ∈ s then v i else 0
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal w
  have hmat_eq : ∀ ω, clusterNoiseMatrix s A
      (fun i ω ↦ (CFC.sqrt S).toEuclideanLin (Z i ω)) v ω = T * G ω * D := fun ω ↦ by
    ext a i
    simp only [clusterNoiseMatrix, Matrix.of_apply, T, G, D, Matrix.mul_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hi : i ∈ s
    · simp only [w, ite_eq_left hi]; rw [mul_comm (v i)]; congr 1
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
        mul_assoc]
      exact Finset.sum_comm
    · simp [w, ite_eq_right hi]
  have htrT : (Tᵀ * T).trace = (Aᵀ * A * S).trace := by
    have hR : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq]
    have hT_eq : (Tᵀ * T).trace = (CFC.sqrt S * (Aᵀ * A) * CFC.sqrt S).trace := by
      dsimp [T]; rw [Matrix.transpose_mul, hR]; simp only [Matrix.mul_assoc]
    rw [hT_eq, hS.trace_sqrt_mul_mul_sqrt (Aᵀ * A)]
  have htrD : (Dᵀ * D).trace = ∑ i ∈ s, v i ^ 2 := by
    have hD_eq : Dᵀ * D = Matrix.diagonal (fun i ↦ w i * w i) := by
      dsimp [D]; rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    rw [hD_eq, Matrix.trace_diagonal]
    have hterm : ∀ i : Fin n, w i * w i = if i ∈ s then v i ^ 2 else 0 := fun i ↦ by
      by_cases hi : i ∈ s <;> simp [w, hi, sq]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  have hopT : ‖T.toEuclideanLin.toContinuousLinearMap‖ = ‖T‖ := rfl
  have hopD : ‖D.toEuclideanLin.toContinuousLinearMap‖ = ‖w‖ := by
    change ‖D‖ = ‖w‖; exact Matrix.l2_opNorm_diagonal w
  have htail := TauCeti.Probability.measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le T D hu
  let L : Matrix (Fin q) (Fin n) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  have hcont_op : Continuous fun M : Matrix (Fin q) (Fin n) ℝ ↦
      ‖M.toEuclideanLin.toContinuousLinearMap‖ :=
    continuous_norm.comp (LinearMap.continuous_of_finiteDimensional L)
  have hmeas_set : MeasurableSet {G₀ : Matrix (Fin p) (Fin n) ℝ |
      ‖T.toEuclideanLin.toContinuousLinearMap‖ * √(Dᵀ * D).trace +
        √(Tᵀ * T).trace * ‖D.toEuclideanLin.toContinuousLinearMap‖ +
        u * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
          ‖D.toEuclideanLin.toContinuousLinearMap‖ <
      ‖(T * G₀ * D).toEuclideanLin.toContinuousLinearMap‖} :=
    measurableSet_lt measurable_const
      (hcont_op.comp ((continuous_const.matrix_mul continuous_id).matrix_mul
        continuous_const)).measurable
  have hmap_eq : P.real {ω | ‖T‖ * √(∑ i ∈ s, v i ^ 2) + √(Aᵀ * A * S).trace * ‖w‖ +
      u * ‖T‖ * ‖w‖ < ‖clusterNoiseMatrix s A
        (fun i ω ↦ (CFC.sqrt S).toEuclideanLin (Z i ω)) v ω‖} =
      (stdGaussianMatrix p n).real {G₀ : Matrix (Fin p) (Fin n) ℝ |
        ‖T.toEuclideanLin.toContinuousLinearMap‖ * √(Dᵀ * D).trace +
          √(Tᵀ * T).trace * ‖D.toEuclideanLin.toContinuousLinearMap‖ +
          u * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
            ‖D.toEuclideanLin.toContinuousLinearMap‖ <
        ‖(T * G₀ * D).toEuclideanLin.toContinuousLinearMap‖} := by
    rw [← hG.map_eq, Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hG.aemeasurable hmeas_set]
    congr 2; ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hmat_eq ω, hopT, hopD, htrT, htrD]
    rfl
  exact hmap_eq ▸ htail

end ClusterConcentration

/-! ### 4. Universal Spectral KL-Ratio Upper Bound -/

section SpectralKLRatio

/-- Spectral KL-divergence ratio `D_{(1, 2)}` between two `p × p` matrices `S₁` and `S₂`, defined as
`(∑ i, (λ i - Real.log (1 + λ i))) / (p * max_i |λ i|)` where `λ₁, …, λ_p` are the eigenvalues
of `CFC.sqrt S₂ * S₁⁻¹ * CFC.sqrt S₂ - 1`, and `0` when `p = 0`, all `λ i = 0`, or the
conjugate matrix fails to be Hermitian. -/
def klDivEigRatio {p : ℕ} (S₁ S₂ : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  if hB : (CFC.sqrt S₂ * S₁⁻¹ * CFC.sqrt S₂ - 1).IsHermitian then
    let lam := hB.eigenvalues
    if hp : 0 < p then
      let m := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ |lam i|
      if m = 0 then 0 else (∑ i, (lam i - Real.log (1 + lam i))) / ((p : ℝ) * m)
    else 0
  else 0

/-- Definitional unfolding of `klDivEigRatio`. -/
lemma klDivEigRatio_def {p : ℕ} (S₁ S₂ : Matrix (Fin p) (Fin p) ℝ) :
    klDivEigRatio S₁ S₂ =
      if hB : (CFC.sqrt S₂ * S₁⁻¹ * CFC.sqrt S₂ - 1).IsHermitian then
        let lam := hB.eigenvalues
        if hp : 0 < p then
          let m := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i ↦ |lam i|
          if m = 0 then 0 else (∑ i, (lam i - Real.log (1 + lam i))) / ((p : ℝ) * m)
        else 0
      else 0 := rfl

private lemma scalar_sub_one_sub_log_le {μ : ℝ} (hμ : 0 < μ) :
    μ - 1 - Real.log μ ≤ max |μ - 1| |μ⁻¹ - 1| := by
  rcases le_total 1 μ with h1 | h1
  · exact (sub_le_self (μ - 1) (Real.log_nonneg h1)).trans ((le_abs_self _).trans (le_max_left _ _))
  · have hlog : -Real.log μ ≤ μ⁻¹ - 1 := by
      rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr hμ)
    have hsub : μ - 1 ≤ 0 := sub_nonpos.mpr h1
    exact (by linarith : μ - 1 - Real.log μ ≤ μ⁻¹ - 1).trans
      ((le_abs_self _).trans (le_max_right _ _))

private lemma map_eigenvalues_eq_of_charpoly_eq_diagonal {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (d : Fin p → ℝ)
    (hchar : A.charpoly = (Matrix.diagonal d).charpoly) :
    Finset.univ.val.map hA.eigenvalues = Finset.univ.val.map d := by
  have h1 := hA.roots_charpoly_eq_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at h1
  have hroots := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map d)
  rw [Multiset.map_map] at hroots
  rw [← h1, hchar, Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod]
  exact hroots

private lemma map_eigenvalues_sub_one_eq {p : ℕ}
    {H : Matrix (Fin p) (Fin p) ℝ} (hH : H.IsHermitian) :
    Finset.univ.val.map (hH.sub isHermitian_one).eigenvalues =
      Finset.univ.val.map (fun i ↦ hH.eigenvalues i - 1) := by
  refine map_eigenvalues_eq_of_charpoly_eq_diagonal (hH.sub isHermitian_one) _ ?_
  let U : Matrix (Fin p) (Fin p) ℝ := (hH.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hH_eq : H = U * Matrix.diagonal hH.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hsub_eq : H - 1 = U * Matrix.diagonal (fun i ↦ hH.eigenvalues i - 1) * Uᴴ := by
    conv_lhs => rw [hH_eq, ← hUU]
    have hdiag : Matrix.diagonal (fun i ↦ hH.eigenvalues i - 1) =
        Matrix.diagonal hH.eigenvalues - 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [hsub_eq, Matrix.charpoly_mul_comm (U * Matrix.diagonal _) Uᴴ, ← Matrix.mul_assoc, hU'U,
    Matrix.one_mul]

private lemma posDef_sqrt_mul_inv_mul_sqrt {p : ℕ}
    {S₁ S₂ : Matrix (Fin p) (Fin p) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (CFC.sqrt S₂ * S₁⁻¹ * CFC.sqrt S₂).PosDef := by
  have hR₂_unit : IsUnit (CFC.sqrt S₂) := hS₂.isStrictlyPositive.isUnit_cfcSqrt S₂
  have hR₂_star : star (CFC.sqrt S₂) = CFC.sqrt S₂ := (CFC.sqrt_nonneg S₂).star_eq
  nth_rewrite 1 [← hR₂_star]
  exact hR₂_unit.posDef_star_left_conjugate_iff.mpr hS₁.inv

private lemma isUnit_det_cfcSqrt {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    IsUnit (CFC.sqrt S).det := by
  refine isUnit_iff_ne_zero.mpr ?_
  have hmul : (CFC.sqrt S).det * (CFC.sqrt S).det = S.det := by
    rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  exact left_ne_zero_of_mul (hmul ▸ hS.det_pos.ne')

private lemma map_eigenvalues_conj_inv_eq {p : ℕ}
    {S₁ S₂ : Matrix (Fin p) (Fin p) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    Finset.univ.val.map (posDef_sqrt_mul_inv_mul_sqrt hS₂ hS₁).isHermitian.eigenvalues =
      Finset.univ.val.map
        (fun i ↦ ((posDef_sqrt_mul_inv_mul_sqrt hS₁ hS₂).isHermitian.eigenvalues i)⁻¹) := by
  let H₁₂ := CFC.sqrt S₂ * S₁⁻¹ * CFC.sqrt S₂
  let H₂₁ := CFC.sqrt S₁ * S₂⁻¹ * CFC.sqrt S₁
  have hH₁₂ : H₁₂.PosDef := posDef_sqrt_mul_inv_mul_sqrt hS₁ hS₂
  have hH₂₁ : H₂₁.PosDef := posDef_sqrt_mul_inv_mul_sqrt hS₂ hS₁
  have hR₂_det : IsUnit (CFC.sqrt S₂).det := isUnit_det_cfcSqrt hS₂
  have hS₁_det : IsUnit S₁.det := isUnit_iff_ne_zero.mpr hS₁.det_pos.ne'
  have hH₁₂_inv_eq : H₁₂⁻¹ = (CFC.sqrt S₂)⁻¹ * S₁ * (CFC.sqrt S₂)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (CFC.sqrt S₂ * S₁⁻¹ * CFC.sqrt S₂) * ((CFC.sqrt S₂)⁻¹ * S₁ * (CFC.sqrt S₂)⁻¹)
        = CFC.sqrt S₂ * S₁⁻¹ * (CFC.sqrt S₂ * (CFC.sqrt S₂)⁻¹) * (S₁ * (CFC.sqrt S₂)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = CFC.sqrt S₂ * (S₁⁻¹ * S₁) * (CFC.sqrt S₂)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hR₂_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ hS₁_det, Matrix.mul_one, Matrix.mul_nonsing_inv _ hR₂_det]
  have hH₂₁_char : H₂₁.charpoly = H₁₂⁻¹.charpoly := by
    have h1 : H₂₁ = (CFC.sqrt S₁ * (CFC.sqrt S₂)⁻¹) * ((CFC.sqrt S₂)⁻¹ * CFC.sqrt S₁) := by
      have hS₂_inv : S₂⁻¹ = (CFC.sqrt S₂)⁻¹ * (CFC.sqrt S₂)⁻¹ := by
        conv_lhs => rw [← CFC.sqrt_mul_sqrt_self S₂ hS₂.posSemidef.nonneg]
        exact Matrix.mul_inv_rev (CFC.sqrt S₂) (CFC.sqrt S₂)
      simp only [H₂₁, hS₂_inv, Matrix.mul_assoc]
    have h2 : H₁₂⁻¹ = ((CFC.sqrt S₂)⁻¹ * CFC.sqrt S₁) * (CFC.sqrt S₁ * (CFC.sqrt S₂)⁻¹) := by
      rw [hH₁₂_inv_eq]
      conv_lhs => rw [← CFC.sqrt_mul_sqrt_self S₁ hS₁.posSemidef.nonneg]
      simp only [Matrix.mul_assoc]
    rw [h1, h2, Matrix.charpoly_mul_comm]
  refine map_eigenvalues_eq_of_charpoly_eq_diagonal hH₂₁.isHermitian _ ?_
  rw [hH₂₁_char]
  let U : Matrix (Fin p) (Fin p) ℝ :=
    (hH₁₂.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH₁₂.isHermitian.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH₁₂.isHermitian.eigenvectorUnitary
  have hH₁₂_eq : H₁₂ = U * Matrix.diagonal hH₁₂.isHermitian.eigenvalues * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH₁₂.isHermitian.spectral_theorem
  have hinv_diag : H₁₂⁻¹ =
      U * Matrix.diagonal (fun i ↦ (hH₁₂.isHermitian.eigenvalues i)⁻¹) * Uᴴ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [congrArg ((U * Matrix.diagonal (fun i ↦ (hH₁₂.isHermitian.eigenvalues i)⁻¹) * Uᴴ) * ·)
      hH₁₂_eq]
    calc (U * Matrix.diagonal (fun i ↦ (hH₁₂.isHermitian.eigenvalues i)⁻¹) * Uᴴ) *
          (U * Matrix.diagonal hH₁₂.isHermitian.eigenvalues * Uᴴ)
        = U * (Matrix.diagonal (fun i ↦ (hH₁₂.isHermitian.eigenvalues i)⁻¹) * (Uᴴ * U) *
            Matrix.diagonal hH₁₂.isHermitian.eigenvalues) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal fun i ↦
            (hH₁₂.isHermitian.eigenvalues i)⁻¹ * hH₁₂.isHermitian.eigenvalues i) * Uᴴ := by
          rw [hU'U, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
          have hone : Matrix.diagonal (fun i ↦
              (hH₁₂.isHermitian.eigenvalues i)⁻¹ * hH₁₂.isHermitian.eigenvalues i) = 1 := by
            ext i j; by_cases hij : i = j
            · subst hij; simp [(hH₁₂.eigenvalues_pos i).ne']
            · simp [hij]
          rw [hone, Matrix.mul_one, hUU]
  rw [hinv_diag, Matrix.charpoly_mul_comm (U * Matrix.diagonal _) Uᴴ, ← Matrix.mul_assoc, hU'U,
    Matrix.one_mul]

private lemma sum_eq_of_map_eq {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) (φ : ℝ → ℝ) :
    ∑ i, φ (f i) = ∑ i, φ (g i) := by
  change (Multiset.map (φ ∘ f) Finset.univ.val).sum = (Multiset.map (φ ∘ g) Finset.univ.val).sum
  rw [← Multiset.map_map, ← Multiset.map_map, h]

private lemma sup'_abs_eq_of_map_eq {p : ℕ} (hp : 0 < p) {f g : Fin p → ℝ}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun i ↦ |f i|) =
      Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun i ↦ |g i|) := by
  have hle : ∀ (u v : Fin p → ℝ), Finset.univ.val.map u = Finset.univ.val.map v →
      Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun i ↦ |u i|) ≤
        Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun i ↦ |v i|) := by
    intro u v huv; refine Finset.sup'_le _ _ fun i _ ↦ ?_
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp (huv ▸ Multiset.mem_map_of_mem u (Finset.mem_univ i))
    rw [← hj]; exact Finset.le_sup' (fun k ↦ |v k|) (Finset.mem_univ j)
  exact le_antisymm (hle f g h) (hle g f h.symm)

private lemma klDivEigRatio_eq_of_posDef {p : ℕ} (hp : 0 < p)
    {S₁ S₂ : Matrix (Fin p) (Fin p) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    let hH := posDef_sqrt_mul_inv_mul_sqrt hS₁ hS₂
    let m := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
      (fun i ↦ |hH.isHermitian.eigenvalues i - 1|)
    klDivEigRatio S₁ S₂ = if m = 0 then 0 else (∑ i, (hH.isHermitian.eigenvalues i - 1 -
      Real.log (hH.isHermitian.eigenvalues i))) / ((p : ℝ) * m) := by
  intro hH m
  have hB : (CFC.sqrt S₂ * S₁⁻¹ * CFC.sqrt S₂ - 1).IsHermitian := hH.isHermitian.sub isHermitian_one
  rw [klDivEigRatio_def, dite_eq_left hB, dite_eq_left hp]
  have hmap := map_eigenvalues_sub_one_eq hH.isHermitian
  have hm_eq : Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun i ↦ |hB.eigenvalues i|) = m :=
    sup'_abs_eq_of_map_eq hp hmap
  have hsum_eq : ∑ i, (hB.eigenvalues i - Real.log (1 + hB.eigenvalues i)) =
      ∑ i, (hH.isHermitian.eigenvalues i - 1 - Real.log (hH.isHermitian.eigenvalues i)) := by
    rw [sum_eq_of_map_eq hmap (fun x ↦ x - Real.log (1 + x))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [add_sub_cancel]
  rw [hm_eq, hsum_eq]

/-- The spectral KL-divergence ratio `klDivEigRatio S S` of a positive-definite matrix with itself
is `0`. -/
@[simp]
theorem klDivEigRatio_self {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    klDivEigRatio S S = 0 := by
  by_cases hp : 0 < p
  · rw [klDivEigRatio_eq_of_posDef hp hS hS]
    split_ifs with hm
    · rfl
    · exfalso; apply hm
      have hH := posDef_sqrt_mul_inv_mul_sqrt hS hS
      have hR_det : IsUnit (CFC.sqrt S).det := isUnit_det_cfcSqrt hS
      have hS_inv : S⁻¹ = (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ := by
        conv_lhs => rw [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
        exact Matrix.mul_inv_rev (CFC.sqrt S) (CFC.sqrt S)
      have hB_zero : CFC.sqrt S * S⁻¹ * CFC.sqrt S - 1 = 0 := by
        calc CFC.sqrt S * S⁻¹ * CFC.sqrt S - 1
            = CFC.sqrt S * ((CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹) * CFC.sqrt S - 1 := by rw [hS_inv]
          _ = (CFC.sqrt S * (CFC.sqrt S)⁻¹) * ((CFC.sqrt S)⁻¹ * CFC.sqrt S) - 1 := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by
              rw [Matrix.mul_nonsing_inv _ hR_det, Matrix.nonsing_inv_mul _ hR_det,
                Matrix.mul_one, sub_self]
      have hmap := map_eigenvalues_sub_one_eq hH.isHermitian
      have heig0 : ∀ i, hH.isHermitian.eigenvalues i - 1 = 0 := fun i ↦ by
        obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp
          (hmap.symm ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i))
        have hz := (hH.isHermitian.sub isHermitian_one).eigenvalues_eq_zero_iff.mpr hB_zero
        rw [← hk, hz, Pi.zero_apply]
      refine le_antisymm ?_ (le_trans (abs_nonneg _)
        (Finset.le_sup' (fun i ↦ |hH.isHermitian.eigenvalues i - 1|) (Finset.mem_univ ⟨0, hp⟩)))
      exact Finset.sup'_le _ _ fun i _ ↦ by rw [heig0 i, abs_zero]
  · simp [klDivEigRatio_def, hp]

/-- The spectral KL-divergence ratio `klDivEigRatio S₁ S₂` is nonnegative for any two
positive-definite matrices `S₁` and `S₂`. -/
theorem klDivEigRatio_nonneg {p : ℕ} {S₁ S₂ : Matrix (Fin p) (Fin p) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) : 0 ≤ klDivEigRatio S₁ S₂ := by
  by_cases hp : 0 < p
  · rw [klDivEigRatio_eq_of_posDef hp hS₁ hS₂]
    split_ifs with hm
    · exact le_rfl
    · have hH := posDef_sqrt_mul_inv_mul_sqrt hS₁ hS₂
      have hm_pos : 0 < Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
          (fun i ↦ |hH.isHermitian.eigenvalues i - 1|) :=
        lt_of_le_of_ne (le_trans (abs_nonneg _)
          (Finset.le_sup' (fun i ↦ |hH.isHermitian.eigenvalues i - 1|)
            (Finset.mem_univ ⟨0, hp⟩))) (Ne.symm hm)
      refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (by positivity)
      linarith [Real.log_le_sub_one_of_pos (hH.eigenvalues_pos i)]
  · simp [klDivEigRatio_def, hp]

/-- **Universal spectral KL-ratio upper bound**: for any two positive-definite `p × p` matrices
`S₁` and `S₂`, `min (klDivEigRatio S₁ S₂) (klDivEigRatio S₂ S₁) ≤ 1`. -/
theorem min_klDivEigRatio_le_one {p : ℕ} {S₁ S₂ : Matrix (Fin p) (Fin p) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    min (klDivEigRatio S₁ S₂) (klDivEigRatio S₂ S₁) ≤ 1 := by
  by_cases hp : 0 < p
  · have hH₁₂ := posDef_sqrt_mul_inv_mul_sqrt hS₁ hS₂
    have hH₂₁ := posDef_sqrt_mul_inv_mul_sqrt hS₂ hS₁
    let μ : Fin p → ℝ := hH₁₂.isHermitian.eigenvalues
    have hμ_pos : ∀ i, 0 < μ i := hH₁₂.eigenvalues_pos
    have hconj := map_eigenvalues_conj_inv_eq hS₁ hS₂
    let M₁ : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun i ↦ |μ i - 1|)
    let M₂ : ℝ := Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun i ↦ |(μ i)⁻¹ - 1|)
    have hM₂_eq : Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
        (fun i ↦ |hH₂₁.isHermitian.eigenvalues i - 1|) = M₂ := by
      have hmap : Finset.univ.val.map (fun i ↦ hH₂₁.isHermitian.eigenvalues i - 1) =
          Finset.univ.val.map (fun i ↦ (μ i)⁻¹ - 1) := by
        have h3 : (Finset.univ.val.map hH₂₁.isHermitian.eigenvalues).map (· - 1) =
            (Finset.univ.val.map (fun i ↦ (μ i)⁻¹)).map (· - 1) := congrArg _ hconj
        simpa [Multiset.map_map, Function.comp_def] using h3
      exact sup'_abs_eq_of_map_eq hp hmap
    have hsum₂_eq : ∑ i, (hH₂₁.isHermitian.eigenvalues i - 1 -
          Real.log (hH₂₁.isHermitian.eigenvalues i)) =
        ∑ i, ((μ i)⁻¹ - 1 - Real.log (μ i)⁻¹) :=
      sum_eq_of_map_eq hconj (fun x ↦ x - 1 - Real.log x)
    rw [klDivEigRatio_eq_of_posDef hp hS₁ hS₂, klDivEigRatio_eq_of_posDef hp hS₂ hS₁,
      hM₂_eq, hsum₂_eq]
    change min (if M₁ = 0 then 0 else (∑ i, (μ i - 1 - Real.log (μ i))) / ((p : ℝ) * M₁))
        (if M₂ = 0 then 0 else (∑ i, ((μ i)⁻¹ - 1 - Real.log (μ i)⁻¹)) / ((p : ℝ) * M₂)) ≤ 1
    by_cases hM₁0 : M₁ = 0
    · exact (min_le_left _ _).trans (by rw [ite_eq_left hM₁0]; exact zero_le_one)
    · by_cases hM₂0 : M₂ = 0
      · exact (min_le_right _ _).trans (by rw [ite_eq_left hM₂0]; exact zero_le_one)
      · have hM₁_pos : 0 < M₁ := lt_of_le_of_ne
          (le_trans (abs_nonneg _) (Finset.le_sup' (fun i ↦ |μ i - 1|) (Finset.mem_univ ⟨0, hp⟩)))
          (Ne.symm hM₁0)
        have hM₂_pos : 0 < M₂ := lt_of_le_of_ne
          (le_trans (abs_nonneg _)
            (Finset.le_sup' (fun i ↦ |(μ i)⁻¹ - 1|) (Finset.mem_univ ⟨0, hp⟩)))
          (Ne.symm hM₂0)
        rcases le_total M₂ M₁ with hle | hle
        · refine (min_le_left _ _).trans ?_
          rw [ite_eq_right hM₁0, div_le_one (by positivity)]
          calc ∑ i : Fin p, (μ i - 1 - Real.log (μ i))
              ≤ ∑ _i : Fin p, M₁ := Finset.sum_le_sum fun i _ ↦
                (scalar_sub_one_sub_log_le (hμ_pos i)).trans (max_le
                  (Finset.le_sup' (fun k ↦ |μ k - 1|) (Finset.mem_univ i))
                  ((Finset.le_sup' (fun k ↦ |(μ k)⁻¹ - 1|) (Finset.mem_univ i)).trans hle))
            _ = (p : ℝ) * M₁ := by simp [Finset.sum_const, nsmul_eq_mul]
        · refine (min_le_right _ _).trans ?_
          rw [ite_eq_right hM₂0, div_le_one (by positivity)]
          calc ∑ i : Fin p, ((μ i)⁻¹ - 1 - Real.log (μ i)⁻¹)
              ≤ ∑ _i : Fin p, M₂ := Finset.sum_le_sum fun i _ ↦
                (scalar_sub_one_sub_log_le (inv_pos.mpr (hμ_pos i))).trans (max_le
                  (Finset.le_sup' (fun k ↦ |(μ k)⁻¹ - 1|) (Finset.mem_univ i))
                  (by have hinv : ((μ i)⁻¹)⁻¹ = μ i := inv_inv (μ i)
                      rw [hinv]
                      exact (Finset.le_sup' (fun k ↦ |μ k - 1|) (Finset.mem_univ i)).trans hle))
            _ = (p : ℝ) * M₂ := by simp [Finset.sum_const, nsmul_eq_mul]
  · simp [klDivEigRatio_def, hp]

end SpectralKLRatio

end Papers.arxiv_2209_15097

end
