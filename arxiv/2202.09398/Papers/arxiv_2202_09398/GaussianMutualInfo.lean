module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Fereydounian, Aryan Mokhtari,
   Ramtin Pedarsani, Hamed Hassani, "Provably Private Distributed Averaging Consensus: An
   Information-Theoretic Approach", arXiv:2202.09398, https://arxiv.org/abs/2202.09398, DOI:
   https://doi.org/10.1109/tit.2023.3300711. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Centered Quadratic Moments and Gaussian Linear-Observation Mutual Information

This module formalizes the multivariate Gaussian expectation and mutual-information identities
underlying the privacy analysis of the Provably Private Averaging Consensus (PPAC) protocol under
standard Lean axioms:

1. **Multivariate Gaussian law characterization and centered quadratic moments**: every Gaussian
   measure on finite-dimensional Euclidean space equals `multivariateGaussian` of its Bochner mean
   and covariance matrix, and for any square-integrable random vector $\mathbf{X}$ and arbitrary
   (not necessarily symmetric) matrix $A$,
   $\mathbb{E}[(\mathbf{X} - \mathbb{E}[\mathbf{X}])^\top A (\mathbf{X} - \mathbb{E}[\mathbf{X}])]
   = \mathrm{tr}(A \Sigma_{\mathbf{X}})$.
2. **Closed-form mutual information for Gaussian linear observations**: for jointly Gaussian
   $(X, \mathbf{Y})$ with $X \perp \mathbf{Y}$ and invertible covariance matrix
   $\Sigma_{\mathbf{Y}}$,
   $\mathcal{I}(a_1 X + Y_1, \dots, a_k X + Y_k; X)
   = \frac{1}{2}\log(1 + \sigma_X^2 \mathbf{a}^\top \Sigma_{\mathbf{Y}}^{-1} \mathbf{a})$,
   accompanied by an explicit bivariate standard normal counterexample refuting the unscaled-signal
   variant $\mathcal{I}(X + a_1 Y_1, \dots, X + a_k Y_k; X)$.

## Main declarations

* `Papers.arxiv_2202_09398.eq_multivariateGaussian_of_isGaussian`,
  `Papers.arxiv_2202_09398.integral_centered_mulVec_eq_trace_mul_covMatrix`,
  `Papers.arxiv_2202_09398.integral_centered_mulVec_pi_eq_trace_mul_covMatrix`.
* `Papers.arxiv_2202_09398.mutualInfoRV_add_smul_gaussian`,
  `Papers.arxiv_2202_09398.mutualInfoRV_add_smul_gaussian_ne_top`,
  `Papers.arxiv_2202_09398.toReal_mutualInfoRV_add_smul_gaussian`,
  `Papers.arxiv_2202_09398.mutualInfoRV_add_smul_gaussian_pi`,
  `Papers.arxiv_2202_09398.mutualInfoRV_add_smul_gaussian_pi_ne_top`,
  `Papers.arxiv_2202_09398.toReal_mutualInfoRV_add_smul_gaussian_pi`,
  `Papers.arxiv_2202_09398.not_mutualInfoRV_unrepaired_lemma_b4`.

## Source correspondence

*  in `appendix.tex` (lines 238–248):
  `integral_centered_mulVec_eq_trace_mul_covMatrix`,
  `integral_centered_mulVec_pi_eq_trace_mul_covMatrix`.
*  in `appendix.tex` (lines 250–364):
  `eq_multivariateGaussian_of_isGaussian`, `not_mutualInfoRV_unrepaired_lemma_b4`,
  `mutualInfoRV_add_smul_gaussian`, `mutualInfoRV_add_smul_gaussian_ne_top`,
  `toReal_mutualInfoRV_add_smul_gaussian`, `mutualInfoRV_add_smul_gaussian_pi`,
  `mutualInfoRV_add_smul_gaussian_pi_ne_top`, `toReal_mutualInfoRV_add_smul_gaussian_pi`.

## Formalization Notes

* **Misplaced coefficient vector in **
  (`appendix.tex`, line 253): the displayed equation writes
  $\mathcal{I}(X + a_1 Y_1, \dots, X + a_k Y_k; X)
  = \frac{1}{2}\log(1 + \sigma_X^2 \mathbf{a}^\top \Sigma_{\mathbf{Y}}^{-1}\mathbf{a})$, whereas
  line 258 of its proof defines $\mathbf{Z} = \mathbf{Y} + X \mathbf{a}$ ($Z_s = a_s X + Y_s$,
  matching `appendix.tex` lines 369–371). For independent $X, Y_1 \sim \mathcal{N}(0, 1)$ with
  $a_1 = 2$, the literal left-hand side evaluates to $\frac{1}{2}\log(5/4) \ne \frac{1}{2}\log 5$.
  Disproved by `not_mutualInfoRV_unrepaired_lemma_b4` and repaired by
  `mutualInfoRV_add_smul_gaussian`.
-/

public section

namespace Papers.arxiv_2202_09398

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Matrix RealInnerProductSpace

/-! ### 1. Multivariate Gaussian Characterization and Centered Quadratic Moments -/

section CenteredQuadraticMoment

/-- Every Gaussian probability measure on `EuclideanSpace ℝ κ` coincides with the canonical
multivariate normal distribution determined by its Bochner mean and covariance matrix. -/
theorem eq_multivariateGaussian_of_isGaussian {κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ : Measure (EuclideanSpace ℝ κ)) [IsGaussian μ] :
    μ = multivariateGaussian (∫ x, x ∂μ) (TauCeti.covMatrix μ) := by
  have hpsd : (TauCeti.covMatrix μ).PosSemidef :=
    TauCeti.posSemidef_covMatrix μ IsGaussian.memLp_two_id
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
  · ext x y
    rw [TauCeti.covarianceBilin_eq_covMatrix μ IsGaussian.memLp_two_id x y,
      covarianceBilin_multivariateGaussian hpsd x y, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hlin : ((TauCeti.covMatrix μ).toEuclideanLin y).ofLp =
        TauCeti.covMatrix μ *ᵥ y.ofLp := by
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) (TauCeti.covMatrix μ) y
    rw [hlin, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For a square-integrable random vector `X : Ω → EuclideanSpace ℝ ι` under a probability measure
`P` and any (not necessarily symmetric) matrix `A : Matrix ι ι ℝ`, the expectation of the centered
quadratic form
`((X ω).ofLp - (∫ ω', X ω' ∂P).ofLp) ⬝ᵥ (A *ᵥ ((X ω).ofLp - (∫ ω', X ω' ∂P).ofLp))`
equals `(A * TauCeti.covMatrix (P.map X)).trace`. -/
theorem integral_centered_mulVec_eq_trace_mul_covMatrix
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) (A : Matrix ι ι ℝ) :
    ∫ ω, ((X ω).ofLp - (∫ ω', X ω' ∂P).ofLp) ⬝ᵥ
        (A *ᵥ ((X ω).ofLp - (∫ ω', X ω' ∂P).ofLp)) ∂P =
      (A * TauCeti.covMatrix (P.map X)).trace := by
  classical
  have hpt : ∀ ω : Ω,
      ((X ω).ofLp - (∫ ω', X ω' ∂P).ofLp) ⬝ᵥ (A *ᵥ ((X ω).ofLp - (∫ ω', X ω' ∂P).ofLp)) =
        ⟪A.toEuclideanLin (X ω - ∫ ω', X ω' ∂P), X ω - ∫ ω', X ω' ∂P⟫ := fun ω ↦ by
    have hsub : (X ω - ∫ ω', X ω' ∂P).ofLp = (X ω).ofLp - (∫ ω', X ω' ∂P).ofLp := rfl
    have hlin : (A.toEuclideanLin (X ω - ∫ ω', X ω' ∂P)).ofLp =
        A *ᵥ ((X ω).ofLp - (∫ ω', X ω' ∂P).ofLp) := by
      rw [← hsub]
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) A (X ω - ∫ ω', X ω' ∂P)
    rw [PiLp.inner_apply, hlin, hsub, dotProduct]
    simp only [RCLike.inner_apply, conj_trivial]
  simp_rw [hpt]
  exact TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix_map hX A

/-- Coordinate-function form of the centered quadratic-form expectation identity for a
square-integrable random vector `X : Ω → ι → ℝ`. -/
theorem integral_centered_mulVec_pi_eq_trace_mul_covMatrix
    {X : Ω → ι → ℝ} (hX : MemLp X 2 P) (A : Matrix ι ι ℝ) :
    ∫ ω, (X ω - ∫ ω', X ω' ∂P) ⬝ᵥ (A *ᵥ (X ω - ∫ ω', X ω' ∂P)) ∂P =
      (A * TauCeti.covMatrix (P.map (WithLp.toLp 2 ∘ X))).trace := by
  let L : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  have hLX : MemLp (WithLp.toLp 2 ∘ X) 2 P :=
    hX.continuousLinearMap_comp L.toContinuousLinearMap
  have hmean : (∫ ω', WithLp.toLp 2 (X ω') ∂P).ofLp = ∫ ω', X ω' ∂P :=
    congrArg WithLp.ofLp (L.toContinuousLinearMap.integral_comp_comm (hX.integrable one_le_two))
  simpa only [Function.comp_apply, WithLp.ofLp_toLp, hmean] using
    integral_centered_mulVec_eq_trace_mul_covMatrix hLX A

end CenteredQuadraticMoment

/-! ### 2. Gaussian Linear-Observation Mutual Information and Counterexample -/

section GaussianLinearMutualInfo

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (Prod.fst : α × β → α) ⟂ᵢ[μ.prod ν] (Prod.snd : α × β → β) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable]
  have h1 : (μ.prod ν).map Prod.fst = μ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h2 : (μ.prod ν).map Prod.snd = ν := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  rw [h1, h2]
  exact Measure.map_id

private lemma klDiv_map_measurableEquiv_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma posDef_fromBlocks_scalar {ι : Type*} [Finite ι]
    {c : ℝ} (hc : 0 < c) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c) 0 0 S).PosDef := by
  classical
  let _ := Fintype.ofFinite ι
  have hHerm : (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c) 0 0 S).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j <;>
      [rfl; simp; simp; simpa using (hS.isHermitian.apply j i).symm]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x hx ↦ ?_⟩
  let x₁ : ℝ := x (Sum.inl ())
  let x₂ : ι → ℝ := fun i ↦ x (Sum.inr i)
  have hdot : star x ⬝ᵥ ((Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c) 0 0 S) *ᵥ x) =
      c * x₁ ^ 2 + star x₂ ⬝ᵥ (S *ᵥ x₂) := by
    simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, Matrix.mulVec, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      x₁, x₂]
    ring
  rw [hdot]
  by_cases hx₁ : x₁ = 0
  · have hx₂ : x₂ ≠ 0 := fun h0 ↦ hx <| funext fun
      | Sum.inl () => hx₁ | Sum.inr i => congrFun h0 i
    have hpos₂ : 0 < star x₂ ⬝ᵥ (S *ᵥ x₂) := (Matrix.posDef_iff_dotProduct_mulVec.mp hS).2 hx₂
    have hnn₁ : 0 ≤ c * x₁ ^ 2 := by positivity
    linarith
  · have hpos₁ : 0 < c * x₁ ^ 2 := mul_pos hc (sq_pos_of_ne_zero hx₁)
    have hnn₂ : 0 ≤ star x₂ ⬝ᵥ (S *ᵥ x₂) := hS.posSemidef.dotProduct_mulVec_nonneg x₂
    linarith

private lemma inv_fromBlocks_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : c ≠ 0) {S : Matrix ι ι ℝ} (hS : IsUnit S) :
    (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c) 0 0 S)⁻¹ =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c⁻¹) 0 0 S⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.fromBlocks_multiply]
  have h11 : Matrix.of (fun _ _ : Unit ↦ c) * Matrix.of (fun _ _ : Unit ↦ c⁻¹) = 1 := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.mul_apply, mul_inv_cancel₀ hc]
  have h22 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  simp [h11, h22, Matrix.fromBlocks_one]

private lemma klDiv_gaussian_add_smul_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ₁ : EuclideanSpace ℝ (Unit ⊕ ι)) {c : ℝ} (hc : 0 < c) {SY : Matrix ι ι ℝ} (hSY : SY.PosDef)
    (a : ι → ℝ) :
    let J : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := Matrix.fromBlocks 1 0 (Matrix.of fun s _ ↦ a s) 1
    let SW : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c) 0 0 SY
    let S₂ : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c) 0 0 (SY + c • Matrix.vecMulVec a a)
    (J * SW * Jᵀ).submatrix Sum.inr Sum.inr = SY + c • Matrix.vecMulVec a a ∧
      klDiv (multivariateGaussian μ₁ (J * SW * Jᵀ)) (multivariateGaussian μ₁ S₂) =
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + c * (a ⬝ᵥ (SY⁻¹ *ᵥ a)))) := by
  dsimp only
  set A₀ : Matrix ι Unit ℝ := Matrix.of fun s _ ↦ a s
  set J : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := Matrix.fromBlocks 1 0 A₀ 1
  set SW : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
    Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c) 0 0 SY
  set SZ : Matrix ι ι ℝ := SY + c • Matrix.vecMulVec a a
  set S₁ : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := J * SW * Jᵀ
  set S₂ : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
    Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c) 0 0 SZ
  have hSW_pd : SW.PosDef := posDef_fromBlocks_scalar hc hSY
  have hSZ_pd : SZ.PosDef := hSY.add_posSemidef
    (by simpa using (Matrix.posSemidef_vecMulVec_self_star a).smul hc.le)
  have hS₂_pd : S₂.PosDef := posDef_fromBlocks_scalar hc hSZ_pd
  have hJ_det : J.det = 1 := by simp [J]
  have hJt_unit : IsUnit Jᵀ :=
    (Matrix.isUnit_iff_isUnit_det Jᵀ).mpr (by rw [Matrix.det_transpose, hJ_det]; exact isUnit_one)
  have hS₁_pd : S₁.PosDef := (show S₁ = (Jᵀ)ᴴ * SW * Jᵀ by simp [S₁]) ▸
    (Matrix.IsUnit.posDef_star_left_conjugate_iff hJt_unit).mpr hSW_pd
  have hS₁_blocks : S₁ = Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c)
      (Matrix.of fun _ t ↦ c * a t) (Matrix.of fun s _ ↦ a s * c) SZ := by
    have hJt : Jᵀ = Matrix.fromBlocks 1 A₀ᵀ 0 1 := by simp [J, Matrix.fromBlocks_transpose]
    have hJSW : J * SW = Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ c) 0
        (A₀ * Matrix.of fun _ _ : Unit ↦ c) SY := by simp [J, SW, Matrix.fromBlocks_multiply]
    dsimp only [S₁]
    rw [hJSW, hJt, Matrix.fromBlocks_multiply]
    congr 1 <;> [simp; (ext ⟨⟩ t; simp [A₀, Matrix.mul_apply]);
      (ext s ⟨⟩; simp [A₀, Matrix.mul_apply]); skip]
    ext s t
    rw [Matrix.mul_one]
    simp only [SZ, A₀, Matrix.add_apply, Matrix.mul_apply, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    ring
  refine ⟨by rw [hS₁_blocks]; rfl, ?_⟩
  have htrace : (S₂⁻¹ * S₁).trace = (Fintype.card (Unit ⊕ ι) : ℝ) := by
    rw [inv_fromBlocks_scalar hc.ne' hSZ_pd.isUnit, hS₁_blocks, Matrix.fromBlocks_multiply]
    have h11 : (Matrix.of fun _ _ : Unit ↦ c⁻¹) * (Matrix.of fun _ _ : Unit ↦ c) = 1 := by
      ext ⟨⟩ ⟨⟩
      simp [Matrix.mul_apply, inv_mul_cancel₀ hc.ne']
    have h22 : SZ⁻¹ * SZ = 1 :=
      Matrix.nonsing_inv_mul SZ ((Matrix.isUnit_iff_isUnit_det SZ).mp hSZ_pd.isUnit)
    simp [Matrix.trace, Fintype.sum_sum_type, h11, h22]
  have hdet_div : S₂.det / S₁.det = 1 + c * (a ⬝ᵥ (SY⁻¹ *ᵥ a)) := by
    have hdet_S₁ : S₁.det = c * SY.det := by
      simp [S₁, SW, Matrix.det_mul, hJ_det, Matrix.det_transpose]
    have hsmul_vec : c • Matrix.vecMulVec a a = Matrix.vecMulVec (c • a) a := by
      ext s t
      simp [Matrix.vecMulVec_apply, mul_assoc]
    have hdet_SZ : SZ.det = SY.det * (1 + c * (a ⬝ᵥ (SY⁻¹ *ᵥ a))) := by
      rw [show SZ = SY + c • Matrix.vecMulVec a a from rfl, hsmul_vec,
        Matrix.det_add_vecMulVec hSY.isUnit (c • a) a, Matrix.mulVec_smul, dotProduct_smul,
        smul_eq_mul]
    rw [show S₂.det = c * SZ.det by simp [S₂], hdet_S₁, hdet_SZ]
    have hSY_det : SY.det ≠ 0 := hSY.det_pos.ne'
    field_simp [hc.ne', hSY_det]
  rw [klDiv_multivariateGaussian_same_mean μ₁ hS₁_pd hS₂_pd, htrace, hdet_div]
  ring_nf

private noncomputable def prodEuclideanEquivSum (ι : Type*) [Fintype ι] :
    (ℝ × EuclideanSpace ℝ ι) ≃L[ℝ] EuclideanSpace ℝ (Unit ⊕ ι) :=
  (((ContinuousLinearEquiv.funUnique Unit ℝ ℝ).symm.trans
      (EuclideanSpace.equiv Unit ℝ).symm).prodCongr
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ ι))).trans EuclideanSpace.sumEquivProd.symm

private lemma prodEuclideanEquivSum_ofLp_inl {ι : Type*} [Fintype ι]
    (p : ℝ × EuclideanSpace ℝ ι) (u : Unit) :
    (prodEuclideanEquivSum ι p).ofLp (Sum.inl u) = p.1 := rfl

private lemma prodEuclideanEquivSum_ofLp_inr {ι : Type*} [Fintype ι]
    (p : ℝ × EuclideanSpace ℝ ι) (s : ι) :
    (prodEuclideanEquivSum ι p).ofLp (Sum.inr s) = (p.2).ofLp s := rfl

private noncomputable def prodPiMeasurableEquivSum (ι : Type*) [Fintype ι] :
    (ℝ × (ι → ℝ)) ≃ᵐ EuclideanSpace ℝ (Unit ⊕ ι) :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv ι ℝ).symm).trans
    (prodEuclideanEquivSum ι) |>.toHomeomorph.toMeasurableEquiv

private lemma prodPiMeasurableEquivSum_apply {ι : Type*} [Fintype ι] (p : ℝ × (ι → ℝ)) :
    prodPiMeasurableEquivSum ι p = prodEuclideanEquivSum ι (p.1, WithLp.toLp 2 p.2) := rfl

private lemma map_prodEuclideanEquivSum_eq {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {Q : Measure Ω} {U : Ω → ℝ} {V : Ω → EuclideanSpace ℝ ι}
    (hU : HasGaussianLaw U Q) (hV : HasGaussianLaw V Q) (hind : U ⟂ᵢ[Q] V) :
    Q.map (fun ω ↦ prodEuclideanEquivSum ι (U ω, V ω)) =
      multivariateGaussian (prodEuclideanEquivSum ι (∫ ω, U ω ∂Q, ∫ ω, V ω ∂Q))
        (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ variance U Q) 0 0
          (TauCeti.covMatrix (Q.map V))) := by
  have _ : IsProbabilityMeasure Q := hU.isProbabilityMeasure
  let W : Ω → EuclideanSpace ℝ (Unit ⊕ ι) := fun ω ↦ prodEuclideanEquivSum ι (U ω, V ω)
  have hW_gauss : HasGaussianLaw W Q :=
    (hind.hasGaussianLaw hU hV).map_equiv_fun (prodEuclideanEquivSum ι)
  have _ : IsGaussian (Q.map W) := hW_gauss.isGaussian_map
  have hmean : ∫ w, w ∂(Q.map W) = prodEuclideanEquivSum ι (∫ ω, U ω ∂Q, ∫ ω, V ω ∂Q) := by
    have h1 : ∫ w, w ∂(Q.map W) = ∫ ω, W ω ∂Q :=
      integral_map hW_gauss.aemeasurable aestronglyMeasurable_id
    have hUV_int : Integrable (fun ω ↦ (U ω, V ω)) Q := hU.integrable.prodMk hV.integrable
    have hpair : ∫ ω, (U ω, V ω) ∂Q = (∫ ω, U ω ∂Q, ∫ ω, V ω ∂Q) := Prod.ext
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ ι)).integral_comp_comm hUV_int).symm
      ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ ι)).integral_comp_comm hUV_int).symm
    rw [h1, ← hpair]
    exact (prodEuclideanEquivSum ι).toContinuousLinearMap.integral_comp_comm hUV_int
  have hcov : TauCeti.covMatrix (Q.map W) =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ variance U Q) 0 0
        (TauCeti.covMatrix (Q.map V)) := by
    ext u v
    rw [TauCeti.covMatrix_apply,
      covariance_map (by fun_prop) (by fun_prop) hW_gauss.aemeasurable]
    rcases u with ⟨⟩ | s <;> rcases v with ⟨⟩ | t
    · simp only [Function.comp_def, Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
      exact covariance_self hU.aemeasurable
    · simp only [Function.comp_def, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact (hind.comp measurable_id
        (EuclideanSpace.proj (𝕜 := ℝ) t).measurable).covariance_eq_zero
        hU.memLp_two (hV.map_fun (EuclideanSpace.proj (𝕜 := ℝ) t)).memLp_two
    · simp only [Function.comp_def, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact (hind.symm.comp (EuclideanSpace.proj (𝕜 := ℝ) s).measurable
        measurable_id).covariance_eq_zero
        (hV.map_fun (EuclideanSpace.proj (𝕜 := ℝ) s)).memLp_two hU.memLp_two
    · simp only [Function.comp_def, Matrix.fromBlocks_apply₂₂]
      rw [TauCeti.covMatrix_apply,
        covariance_map (by fun_prop) (by fun_prop) hV.aemeasurable]
      rfl
  have h := eq_multivariateGaussian_of_isGaussian (Q.map W)
  rwa [hmean, hcov] at h

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- For jointly Gaussian `(X, Y)` on `ℝ × EuclideanSpace ℝ ι` with `X` independent of `Y` and
invertible covariance matrix `Σ_Y = TauCeti.covMatrix (P.map Y)`, the mutual information between
`ω ↦ fun s ↦ a s * X ω + Y ω s` and `X` equals
`ENNReal.ofReal ((1 / 2) * log (1 + Var[X; P] * (a ⬝ᵥ (Σ_Y⁻¹ *ᵥ a))))`. -/
theorem mutualInfoRV_add_smul_gaussian {P : Measure Ω} {X : Ω → ℝ}
    {Y : Ω → EuclideanSpace ℝ ι} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hindep : X ⟂ᵢ[P] Y) (hSY : IsUnit (TauCeti.covMatrix (P.map Y))) (a : ι → ℝ) :
    mutualInfoRV (fun ω (s : ι) ↦ a s * X ω + Y ω s) X P =
      ENNReal.ofReal ((1 / 2 : ℝ) *
        Real.log (1 + variance X P * (a ⬝ᵥ ((TauCeti.covMatrix (P.map Y))⁻¹ *ᵥ a)))) := by
  have _ : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  have hX : HasGaussianLaw X P := hXY.fst
  have hY : HasGaussianLaw Y P := hXY.snd
  set σX2 : ℝ := variance X P
  set SY : Matrix ι ι ℝ := TauCeti.covMatrix (P.map Y)
  let Z : Ω → ι → ℝ := fun ω s ↦ a s * X ω + Y ω s
  have hZ_ae : AEMeasurable Z P := aemeasurable_pi_iff.mpr fun s ↦
    (hX.aemeasurable.const_mul (a s)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) s).measurable.comp_aemeasurable hY.aemeasurable)
  by_cases hσ0 : σX2 = 0
  · have hX_const : X =ᵐ[P] fun _ ↦ P[X] := ae_eq_integral_of_variance_eq_zero hX.memLp_two hσ0
    have hind_ZX : Z ⟂ᵢ[P] X := (indepFun_const_right Z (P[X])).congr .rfl hX_const.symm
    rw [(mutualInfoRV_eq_zero_iff_indepFun hZ_ae hX.aemeasurable).mpr hind_ZX, hσ0]
    simp
  · have hσ_pos : 0 < σX2 := lt_of_le_of_ne (variance_nonneg X P) (Ne.symm hσ0)
    have _ : IsGaussian (P.map Y) := hY.isGaussian_map
    have hSY_pd : SY.PosDef :=
      (TauCeti.posSemidef_covMatrix (P.map Y) IsGaussian.memLp_two_id).posDef_iff_isUnit.mpr hSY
    let W : Ω → EuclideanSpace ℝ (Unit ⊕ ι) := fun ω ↦ prodEuclideanEquivSum ι (X ω, Y ω)
    have hW_ae : AEMeasurable W P := (hXY.map_equiv_fun (prodEuclideanEquivSum ι)).aemeasurable
    let μW : EuclideanSpace ℝ (Unit ⊕ ι) := prodEuclideanEquivSum ι (∫ ω, X ω ∂P, ∫ ω, Y ω ∂P)
    let SW : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ σX2) 0 0 SY
    have hSW_pd : SW.PosDef := posDef_fromBlocks_scalar hσ_pos hSY_pd
    have hmap_W : P.map W = multivariateGaussian μW SW := map_prodEuclideanEquivSum_eq hX hY hindep
    let J : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := Matrix.fromBlocks 1 0 (Matrix.of fun s _ ↦ a s) 1
    let S₁ : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := J * SW * Jᵀ
    let SZ : Matrix ι ι ℝ := SY + σX2 • Matrix.vecMulVec a a
    let S₂ : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ σX2) 0 0 SZ
    let μ₁ : EuclideanSpace ℝ (Unit ⊕ ι) := J.toEuclideanLin μW
    obtain ⟨hsub_S₁, hkl_blocks⟩ := klDiv_gaussian_add_smul_blocks μ₁ hσ_pos hSY_pd a
    have hSZ_pd : SZ.PosDef := hSY_pd.add_posSemidef
      (by simpa using (Matrix.posSemidef_vecMulVec_self_star a).smul hσ_pos.le)
    have hS₁_psd : S₁.PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hSW_pd.posSemidef.mul_mul_conjTranspose_same J
    let φ := prodPiMeasurableEquivSum ι
    let ρ : Measure (ℝ × (ι → ℝ)) := P.map fun ω ↦ (X ω, Z ω)
    let ν : Measure (ℝ × (ι → ℝ)) := ρ.fst.prod ρ.snd
    have hφ_XZ : ∀ ω : Ω, φ (X ω, Z ω) = J.toEuclideanLin (W ω) := fun ω ↦ by
      ext k
      have hlin : (J.toEuclideanLin (W ω)).ofLp = J *ᵥ (W ω).ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) J (W ω)
      change (φ (X ω, Z ω)).ofLp k = (J.toEuclideanLin (W ω)).ofLp k
      rw [hlin]
      rcases k with ⟨⟩ | s <;> simp [φ, prodPiMeasurableEquivSum_apply,
        prodEuclideanEquivSum_ofLp_inl, prodEuclideanEquivSum_ofLp_inr, W, Z, J, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    have hmap_ρ : ρ.map φ = multivariateGaussian μ₁ S₁ := by
      have h1 : ρ.map φ = (P.map W).map (fun w ↦ J.toEuclideanLin w + 0) := by
        rw [AEMeasurable.map_map_of_aemeasurable φ.measurable.aemeasurable
          (hX.aemeasurable.prodMk hZ_ae),
          AEMeasurable.map_map_of_aemeasurable (by fun_prop) hW_ae]
        exact congrArg (P.map ·) (funext fun ω ↦ by simp [Function.comp_apply, hφ_XZ ω])
      rw [h1, hmap_W, TauCeti.Probability.map_affine_multivariateGaussian μW hSW_pd.posSemidef J 0,
        add_zero]
    let μZ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun s ↦ μ₁ (Sum.inr s)
    have hmap_Z : P.map (WithLp.toLp 2 ∘ Z) = multivariateGaussian μZ SZ := by
      have hproj : P.map (WithLp.toLp 2 ∘ Z) =
          (ρ.map φ).map (fun x : EuclideanSpace ℝ (Unit ⊕ ι) ↦
            WithLp.toLp 2 fun s : ι ↦ x (Sum.inr s)) := by
        rw [Measure.map_map (by fun_prop) φ.measurable,
          AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX.aemeasurable.prodMk hZ_ae)]
        rfl
      rw [hproj, hmap_ρ, TauCeti.Probability.map_comp_multivariateGaussian μ₁ hS₁_psd Sum.inr,
        hsub_S₁]
    have hmap_ν : ν.map φ = multivariateGaussian μ₁ S₂ := by
      have htoLp_meas : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
      have hfst_ν : ν.map Prod.fst = P.map X := by
        rw [Measure.map_fst_prod, measure_univ, one_smul,
          Measure.fst_map_prodMk₀ hX.aemeasurable hZ_ae]
      have hsnd_ν : ν.map (WithLp.toLp 2 ∘ Prod.snd) = P.map (WithLp.toLp 2 ∘ Z) := by
        rw [← Measure.map_map htoLp_meas measurable_snd, Measure.map_snd_prod, measure_univ,
          one_smul, Measure.snd_map_prodMk₀ hX.aemeasurable hZ_ae,
          AEMeasurable.map_map_of_aemeasurable htoLp_meas.aemeasurable hZ_ae]
      have hU_ν : HasGaussianLaw (Prod.fst : ℝ × (ι → ℝ) → ℝ) ν :=
        ⟨measurable_fst.aemeasurable, by rw [hfst_ν]; exact hX.isGaussian_map⟩
      have hV_ν : HasGaussianLaw (WithLp.toLp 2 ∘ Prod.snd : ℝ × (ι → ℝ) → EuclideanSpace ℝ ι) ν :=
        ⟨(htoLp_meas.comp measurable_snd).aemeasurable, by rw [hsnd_ν, hmap_Z]; infer_instance⟩
      have hm := map_prodEuclideanEquivSum_eq hU_ν hV_ν
        ((indepFun_fst_snd_prod ρ.fst ρ.snd).comp measurable_id htoLp_meas)
      have hvar_ν : variance Prod.fst ν = σX2 := by
        rw [← variance_id_map measurable_fst.aemeasurable, hfst_ν, variance_id_map hX.aemeasurable]
      have hcov_snd : TauCeti.covMatrix (ν.map (WithLp.toLp 2 ∘ Prod.snd)) = SZ := by
        rw [hsnd_ν, hmap_Z, TauCeti.Probability.covMatrix_multivariateGaussian _ hSZ_pd.posSemidef]
      have hmean_eq : prodEuclideanEquivSum ι
          (∫ p, p.1 ∂ν, ∫ p, (WithLp.toLp 2 ∘ Prod.snd) p ∂ν) = μ₁ := by
        have hm1 : ∫ p, p.1 ∂ν = ∫ ω, X ω ∂P :=
          (integral_map (μ := ν) measurable_fst.aemeasurable aestronglyMeasurable_id).symm.trans
            (hfst_ν ▸ integral_map (μ := P) hX.aemeasurable aestronglyMeasurable_id)
        have hm2 : ∫ p, (WithLp.toLp 2 ∘ Prod.snd) p ∂ν = μZ :=
          (integral_map (μ := ν) hV_ν.aemeasurable aestronglyMeasurable_id).symm.trans
            (hsnd_ν ▸ hmap_Z ▸ integral_id_multivariateGaussian)
        rw [hm1, hm2]
        ext (⟨⟩ | s)
        · have hlin₁ : (J.toEuclideanLin μW).ofLp = J *ᵥ μW.ofLp := by
            simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) J μW
          change (prodEuclideanEquivSum ι _).ofLp (Sum.inl ()) = (J.toEuclideanLin μW).ofLp _
          rw [hlin₁]
          simp [prodEuclideanEquivSum_ofLp_inl, μW, J, Matrix.mulVec, dotProduct,
            Fintype.sum_sum_type]
        · rfl
      have hφ_fn : (⇑φ : ℝ × (ι → ℝ) → EuclideanSpace ℝ (Unit ⊕ ι)) =
          fun p ↦ prodEuclideanEquivSum ι (p.1, (WithLp.toLp 2 ∘ Prod.snd) p) := rfl
      rw [hφ_fn, hm, hmean_eq, hvar_ν, hcov_snd]
    rw [show (fun ω (s : ι) ↦ a s * X ω + Y ω s) = Z from rfl,
      mutualInfoRV_comm hZ_ae hX.aemeasurable, mutualInfoRV_def, mutualInfo_def,
      ← klDiv_map_measurableEquiv_eq ρ ν φ, hmap_ρ, hmap_ν]
    exact hkl_blocks

/-- Under the hypotheses of `mutualInfoRV_add_smul_gaussian`, the mutual information is finite. -/
theorem mutualInfoRV_add_smul_gaussian_ne_top {P : Measure Ω} {X : Ω → ℝ}
    {Y : Ω → EuclideanSpace ℝ ι} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hindep : X ⟂ᵢ[P] Y) (hSY : IsUnit (TauCeti.covMatrix (P.map Y))) (a : ι → ℝ) :
    mutualInfoRV (fun ω (s : ι) ↦ a s * X ω + Y ω s) X P ≠ ⊤ := by
  rw [mutualInfoRV_add_smul_gaussian hXY hindep hSY a]
  exact ENNReal.ofReal_ne_top

/-- Real-valued closed form for the Gaussian linear-observation mutual information. -/
theorem toReal_mutualInfoRV_add_smul_gaussian {P : Measure Ω} {X : Ω → ℝ}
    {Y : Ω → EuclideanSpace ℝ ι} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (hindep : X ⟂ᵢ[P] Y) (hSY : IsUnit (TauCeti.covMatrix (P.map Y))) (a : ι → ℝ) :
    (mutualInfoRV (fun ω (s : ι) ↦ a s * X ω + Y ω s) X P).toReal =
      (1 / 2 : ℝ) *
        Real.log (1 + variance X P * (a ⬝ᵥ ((TauCeti.covMatrix (P.map Y))⁻¹ *ᵥ a))) := by
  have _ : IsProbabilityMeasure P := hXY.isProbabilityMeasure
  have _ : IsGaussian (P.map Y) := hXY.snd.isGaussian_map
  have hSY_pd : (TauCeti.covMatrix (P.map Y)).PosDef :=
    (TauCeti.posSemidef_covMatrix (P.map Y) IsGaussian.memLp_two_id).posDef_iff_isUnit.mpr hSY
  have hquad : 0 ≤ a ⬝ᵥ ((TauCeti.covMatrix (P.map Y))⁻¹ *ᵥ a) :=
    hSY_pd.inv.posSemidef.dotProduct_mulVec_nonneg a
  have harg : 1 ≤ 1 + variance X P * (a ⬝ᵥ ((TauCeti.covMatrix (P.map Y))⁻¹ *ᵥ a)) :=
    le_add_of_nonneg_right (mul_nonneg (variance_nonneg X P) hquad)
  rw [mutualInfoRV_add_smul_gaussian hXY hindep hSY a,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Real.log_nonneg harg))]

/-- Coordinate-function (`Ω → ι → ℝ`) version of `mutualInfoRV_add_smul_gaussian`. -/
theorem mutualInfoRV_add_smul_gaussian_pi {P : Measure Ω} {X : Ω → ℝ} {Y : Ω → ι → ℝ}
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) (hindep : X ⟂ᵢ[P] Y)
    (hSY : IsUnit (TauCeti.covMatrix (P.map (WithLp.toLp 2 ∘ Y)))) (a : ι → ℝ) :
    mutualInfoRV (fun ω (s : ι) ↦ a s * X ω + Y ω s) X P =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + variance X P *
        (a ⬝ᵥ ((TauCeti.covMatrix (P.map (WithLp.toLp 2 ∘ Y)))⁻¹ *ᵥ a)))) :=
  mutualInfoRV_add_smul_gaussian
    (hXY.map_equiv_fun
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv ι ℝ).symm))
    (hindep.comp measurable_id (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable) hSY a

/-- Finiteness companion to `mutualInfoRV_add_smul_gaussian_pi`. -/
theorem mutualInfoRV_add_smul_gaussian_pi_ne_top {P : Measure Ω} {X : Ω → ℝ} {Y : Ω → ι → ℝ}
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) (hindep : X ⟂ᵢ[P] Y)
    (hSY : IsUnit (TauCeti.covMatrix (P.map (WithLp.toLp 2 ∘ Y)))) (a : ι → ℝ) :
    mutualInfoRV (fun ω (s : ι) ↦ a s * X ω + Y ω s) X P ≠ ⊤ := by
  rw [mutualInfoRV_add_smul_gaussian_pi hXY hindep hSY a]
  exact ENNReal.ofReal_ne_top

/-- Real-valued companion to `mutualInfoRV_add_smul_gaussian_pi`. -/
theorem toReal_mutualInfoRV_add_smul_gaussian_pi {P : Measure Ω} {X : Ω → ℝ} {Y : Ω → ι → ℝ}
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) (hindep : X ⟂ᵢ[P] Y)
    (hSY : IsUnit (TauCeti.covMatrix (P.map (WithLp.toLp 2 ∘ Y)))) (a : ι → ℝ) :
    (mutualInfoRV (fun ω (s : ι) ↦ a s * X ω + Y ω s) X P).toReal =
      (1 / 2 : ℝ) * Real.log (1 + variance X P *
        (a ⬝ᵥ ((TauCeti.covMatrix (P.map (WithLp.toLp 2 ∘ Y)))⁻¹ *ᵥ a))) :=
  toReal_mutualInfoRV_add_smul_gaussian
    (hXY.map_equiv_fun
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv ι ℝ).symm))
    (hindep.comp measurable_id (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable) hSY a

/-- Explicit bivariate standard normal counterexample refuting the unscaled-signal identity
`mutualInfoRV (fun ω _ ↦ X ω + a₁ * Y ω 0) X P =
ENNReal.ofReal ((1 / 2) * log (1 + Var[X; P] * (a ⬝ᵥ (Σ_Y⁻¹ *ᵥ a))))`: for independent standard
normal `X, Y₀` and `a₁ = 2`, the joint Gaussian, independence, and invertible-covariance
hypotheses all hold while the left-hand side equals `(1 / 2) * log (5 / 4)` rather than
`(1 / 2) * log 5`. -/
theorem not_mutualInfoRV_unrepaired_lemma_b4 :
    let P : Measure (ℝ × EuclideanSpace ℝ (Fin 1)) :=
      (gaussianReal 0 1).prod (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
    let X : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := Prod.fst
    let Y : ℝ × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := Prod.snd
    HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P ∧ X ⟂ᵢ[P] Y ∧ IsUnit (TauCeti.covMatrix (P.map Y)) ∧
      mutualInfoRV (fun ω (_ : Fin 1) ↦ X ω + (2 : ℝ) * Y ω 0) X P ≠
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + variance X P *
          ((fun _ : Fin 1 ↦ (2 : ℝ)) ⬝ᵥ
            ((TauCeti.covMatrix (P.map Y))⁻¹ *ᵥ (fun _ : Fin 1 ↦ (2 : ℝ)))))) := by
  dsimp only
  set P : Measure (ℝ × EuclideanSpace ℝ (Fin 1)) :=
    (gaussianReal 0 1).prod (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
  let X : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := Prod.fst
  let Y : ℝ × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := Prod.snd
  have hmap_X : P.map X = gaussianReal 0 1 := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_Y : P.map Y = multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hX_gauss : HasGaussianLaw X P :=
    ⟨measurable_fst.aemeasurable, by rw [hmap_X]; infer_instance⟩
  have hY_gauss : HasGaussianLaw Y P :=
    ⟨measurable_snd.aemeasurable, by rw [hmap_Y]; infer_instance⟩
  have hindep : X ⟂ᵢ[P] Y := indepFun_fst_snd_prod _ _
  have hcov_Y : TauCeti.covMatrix (P.map Y) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hmap_Y, TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one]
  refine ⟨hindep.hasGaussianLaw hX_gauss hY_gauss, hindep, hcov_Y ▸ isUnit_one, ?_⟩
  let Y' : ℝ × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun ω ↦ (2 : ℝ) • Y ω
  have hmap_Y' : P.map Y' = multivariateGaussian 0 ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    have hcomp : P.map Y' =
        (P.map Y).map (fun z : EuclideanSpace ℝ (Fin 1) ↦ 0 + (2 : ℝ) • z) := by
      rw [Measure.map_map (by fun_prop) measurable_snd]
      congr 1
      funext ω
      simp [Y', Y]
    rw [hcomp, hmap_Y,
      TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one 0 (2 : ℝ)]
    norm_num
  have hcov_Y' : TauCeti.covMatrix (P.map Y') = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hmap_Y', TauCeti.Probability.covMatrix_multivariateGaussian 0
      (Matrix.PosSemidef.one.smul (by norm_num))]
  have hSY' : IsUnit (TauCeti.covMatrix (P.map Y')) :=
    hcov_Y' ▸ (Matrix.PosDef.one.smul (by norm_num)).isUnit
  have hindep' : X ⟂ᵢ[P] Y' := hindep.comp measurable_id (by fun_prop)
  have hXY'_gauss : HasGaussianLaw (fun ω ↦ (X ω, Y' ω)) P := hindep'.hasGaussianLaw hX_gauss
    (hY_gauss.map_fun ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))))
  have hvar_X : variance X P = 1 := by
    rw [← variance_id_map measurable_fst.aemeasurable, hmap_X, variance_id_gaussianReal]
    norm_num
  have hlhs_eq : (fun ω (_ : Fin 1) ↦ X ω + (2 : ℝ) * Y ω 0) =
      fun ω (s : Fin 1) ↦ (1 : ℝ) * X ω + Y' ω s := by
    funext ω s
    fin_cases s
    simp [Y', one_mul]
  have hinv4 : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      (4⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; norm_num)
  rw [hlhs_eq, mutualInfoRV_add_smul_gaussian hXY'_gauss hindep' hSY' (fun _ ↦ (1 : ℝ)),
    hvar_X, hcov_Y', hcov_Y, hinv4]
  have hdot1 : ((fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ
      (((4⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)))) = 1 / 4 := by
    simp [dotProduct, Matrix.mulVec]
  have hdot2 : ((fun _ : Fin 1 ↦ (2 : ℝ)) ⬝ᵥ
      ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ (fun _ : Fin 1 ↦ (2 : ℝ)))) = 4 := by
    simp [dotProduct, Matrix.mulVec]
    norm_num
  rw [hdot1, hdot2]
  intro heq
  have hlt_log : Real.log (1 + 1 * (1 / 4 : ℝ)) < Real.log (1 + 1 * (4 : ℝ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))),
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))] at hreal
  linarith

end GaussianLinearMutualInfo

end Papers.arxiv_2202_09398
