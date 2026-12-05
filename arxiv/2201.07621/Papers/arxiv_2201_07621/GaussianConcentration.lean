module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilles Mordant, "About limiting spectral
   distributions of block-rescaled empirical covariance matrices", arXiv:2201.07621,
   https://arxiv.org/abs/2201.07621. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2201_07621.DeterministicSilverstein
public import TauCeti.Probability.Distributions.MatrixNormal.Basic

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPasturProof
import PaperLib.Probability.SpikedSampleCovariance.ResolventAlgebra
import PaperLib.Probability.SpikedSampleCovariance.StieltjesConcentration
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2201_07621.CochranWishart
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.Resolvent.RankBound
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Matrix-Normal Concentration and Regularized Jacobi Stieltjes Convergence

Finite-sample concentration and asymptotic expectation convergence for the regularized Jacobi Gram
resolvent trace `jacobiRegGramStieltjes` under independent standard matrix-normal blocks `(U, V)`:

1. `isStandardizedFourthMomentMatrix_of_hasLaw_matrixNormal` and
   `isStandardizedFourthMomentMatrix_matrixNormal`: `matrixNormalMeasure 0 1 1` has `M₄ = 3`.
2. `jacobiRegGramStieltjes`, `measurable_jacobiRegGramStieltjes`,
   `jacobiRegGramStieltjes_eq_resolventTransform_jacobiRegMatrix`, `norm_jacobiRegGramStieltjes_le`,
   and `jacobiRegGramStieltjes_eq_anisoRegMatrix`.
3. `measureReal_jacobiRegGramStieltjes_prod_sub_mean_ge_le`: product-space exponential McDiarmid
   concentration via column rank-2 sensitivity and anisotropic concentration.
4. `tendsto_integral_jacobiRegGramStieltjes`: convergence of the expected regularized Jacobi Gram
   Stieltjes transform to `regJacobiStieltjes c δ z`.

## Source correspondence
* `LSD_blockCov.tex` (`arXiv:2201.07621v1`), §1.3 (lines 247–274).

## Source Notes
None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped Matrix MatrixOrder ENNReal NNReal

namespace Papers.arxiv_2201_07621

/-! ### Part 1: Standardized fourth-moment property of `matrixNormalMeasure 0 1 1` -/

section StandardizedMatrixNormal

private theorem matrixNormalMeasure_zero_one_one_eq_map_pi
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    TauCeti.Probability.matrixNormalMeasure (0 : Matrix ι κ ℝ) 1 1 =
      (Measure.pi fun _ : κ × ι ↦ gaussianReal 0 1).map
        (fun z ↦ Matrix.of fun i j ↦ z (j, i)) := by
  rw [TauCeti.Probability.matrixNormalMeasure_of_posSemidef 0
      Matrix.PosSemidef.one Matrix.PosSemidef.one,
    Matrix.one_kronecker_one, Matrix.vec_zero, WithLp.toLp_zero,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
  simp_rw [WithLp.ofLp_zero, Pi.zero_apply]
  rw [Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
  congr 1; funext z
  exact TauCeti.matrixVecMeasurableEquiv_symm_apply 2 (WithLp.toLp 2 z)

/-- Any random `p × m` matrix with law `matrixNormalMeasure 0 1 1` is a standardized
fourth-moment matrix with fourth-moment bound `M₄ = 3`. -/
theorem isStandardizedFourthMomentMatrix_of_hasLaw_matrixNormal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p m : ℕ}
    {Z : Ω → Matrix (Fin p) (Fin m) ℝ}
    (hZ : HasLaw Z
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin m) ℝ) 1 1) P) :
    IsStandardizedFourthMomentMatrix Z P 3 := by
  have _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hEntry (i : Fin p) (j : Fin m) : HasLaw (fun ω ↦ Z ω i j) (gaussianReal 0 1) P := by
    have hMap := TauCeti.Probability.map_apply_matrixNormalMeasure
      (0 : Matrix (Fin p) (Fin m) ℝ) Matrix.PosSemidef.one Matrix.PosSemidef.one i j
    simp only [Matrix.zero_apply, Matrix.one_apply_eq, mul_one, Real.toNNReal_one] at hMap
    exact (HasLaw.mk Matrix.measurable_apply.aemeasurable hMap).comp hZ
  have hPi :
      HasLaw (fun ω (ij : Fin p × Fin m) ↦ Z ω ij.1 ij.2)
        (Measure.pi fun _ : Fin p × Fin m ↦ gaussianReal 0 1) P := by
    let fromMat : Matrix (Fin p) (Fin m) ℝ → (Fin p × Fin m → ℝ) := fun X ij ↦ X ij.1 ij.2
    have hfrom : Measurable fromMat := measurable_pi_iff.2 fun _ ↦ Matrix.measurable_apply
    have hcongr := (measurePreserving_piCongrLeft
      (fun _ : Fin p × Fin m ↦ (gaussianReal 0 1 : Measure ℝ))
      (Equiv.prodComm (Fin m) (Fin p))).map_eq
    have htoMat : Measurable (fun z : Fin m × Fin p → ℝ ↦ Matrix.of fun i j ↦ z (j, i)) := by
      rw [Matrix.measurable_iff]; intro _ _; exact measurable_pi_apply _
    have hMapFrom :
        (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin m) ℝ) 1 1).map
            fromMat = Measure.pi fun _ : Fin p × Fin m ↦ gaussianReal 0 1 := by
      rw [matrixNormalMeasure_zero_one_one_eq_map_pi, Measure.map_map hfrom htoMat, ← hcongr]
      congr 1
    exact (HasLaw.mk hfrom.aemeasurable hMapFrom).comp hZ
  rw [isStandardizedFourthMomentMatrix_iff]
  refine ⟨(iIndepFun_iff_hasLaw_pi_pi (fun ij : Fin p × Fin m ↦ hEntry ij.1 ij.2)).mpr hPi,
    fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simpa [Function.comp_def] using
      (hEntry i j).integrable_comp (TauCeti.integrable_pow_gaussianReal 0 1 1)
  · rw [(hEntry i j).integral_eq]; exact integral_id_gaussianReal
  · rw [show (fun ω ↦ Z ω i j ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ (fun ω ↦ Z ω i j) from rfl,
      (hEntry i j).integral_comp (by fun_prop)]
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  · exact (hEntry i j).integrable_comp (TauCeti.integrable_pow_gaussianReal 0 1 4)
  · rw [show (fun ω ↦ Z ω i j ^ 4) = (fun x : ℝ ↦ x ^ 4) ∘ (fun ω ↦ Z ω i j) from rfl,
      (hEntry i j).integral_comp (by fun_prop)]
    have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
    simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h4; exact h4.le

/-- The identity random variable on `matrixNormalMeasure 0 1 1` is a standardized fourth-moment
matrix with bound `M₄ = 3`. -/
theorem isStandardizedFourthMomentMatrix_matrixNormal (p m : ℕ) :
    IsStandardizedFourthMomentMatrix id
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin m) ℝ) 1 1) 3 :=
  isStandardizedFourthMomentMatrix_of_hasLaw_matrixNormal
    (HasLaw.id (μ := TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin m) ℝ) 1 1))

end StandardizedMatrixNormal

/-! ### Part 2: Measurable regularized Jacobi Gram Stieltjes function -/

section JacobiRegGramStieltjes

private lemma posSemidef_mul_transpose_self {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    (X * Xᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose X

/-- Measurable normalized resolvent trace `(p : ℂ)⁻¹ tr ((M⁻¹ * (p⁻¹ G₁))_ℂ - z I_p)⁻¹`
for `M = p⁻¹ (G₁ + G₂) + δ I_p`. -/
def jacobiRegGramStieltjes (p : ℕ) (δ : ℝ) (z : ℂ)
    (G₁ G₂ : Matrix (Fin p) (Fin p) ℝ) : ℂ :=
  (p : ℂ)⁻¹ *
    (((((p : ℝ)⁻¹ • (G₁ + G₂) + δ • 1)⁻¹ * ((p : ℝ)⁻¹ • G₁)).map Complex.ofReal) -
      z • 1)⁻¹.trace

/-- Definitional expansion of `jacobiRegGramStieltjes`. -/
theorem jacobiRegGramStieltjes_def (p : ℕ) (δ : ℝ) (z : ℂ)
    (G₁ G₂ : Matrix (Fin p) (Fin p) ℝ) :
    jacobiRegGramStieltjes p δ z G₁ G₂ =
      (p : ℂ)⁻¹ *
        (((((p : ℝ)⁻¹ • (G₁ + G₂) + δ • 1)⁻¹ * ((p : ℝ)⁻¹ • G₁)).map Complex.ofReal) -
          z • 1)⁻¹.trace := by rfl

/-- Joint Borel measurability of `jacobiRegGramStieltjes` in `(G₁, G₂)`. -/
theorem measurable_jacobiRegGramStieltjes (p : ℕ) (δ : ℝ) (z : ℂ) :
    Measurable (fun G : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ ↦
      jacobiRegGramStieltjes p δ z G.1 G.2) := by
  have hM : Measurable (fun G : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ ↦
      (p : ℝ)⁻¹ • (G.1 + G.2) + δ • (1 : Matrix (Fin p) (Fin p) ℝ)) := by
    rw [Matrix.measurable_iff]; intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (measurable_const.mul ((Matrix.measurable_apply.comp measurable_fst).add
      (Matrix.measurable_apply.comp measurable_snd))).add measurable_const
  have hA : Measurable (fun G : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ ↦
      (p : ℝ)⁻¹ • G.1) := by
    rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.smul_apply, smul_eq_mul]
    exact measurable_const.mul (Matrix.measurable_apply.comp measurable_fst)
  have hprod : Measurable (fun G : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ ↦
      ((p : ℝ)⁻¹ • (G.1 + G.2) + δ • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ * ((p : ℝ)⁻¹ • G.1)) :=
    TauCeti.measurable_matrix_mul.comp ((TauCeti.measurable_matrix_inv.comp hM).prodMk hA)
  have hmap : Measurable (fun X : Matrix (Fin p) (Fin p) ℝ ↦ X.map Complex.ofReal - z • 1) := by
    rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.sub_apply, Matrix.map_apply]
    exact (Complex.continuous_ofReal.measurable.comp Matrix.measurable_apply).sub measurable_const
  have htr : Measurable (fun X : Matrix (Fin p) (Fin p) ℂ ↦ X.trace) :=
    Finset.measurable_sum Finset.univ fun _ _ ↦ Matrix.measurable_apply
  exact measurable_const.mul (htr.comp (TauCeti.measurable_matrix_inv.comp (hmap.comp hprod)))

/-- For positive-semidefinite `G₁, G₂`, `δ > 0`, and `z.im ≠ 0`, `jacobiRegGramStieltjes` equals
the resolvent transform of `jacobiRegMatrix δ (p⁻¹ • G₁) (p⁻¹ • G₂)`. -/
theorem jacobiRegGramStieltjes_eq_resolventTransform_jacobiRegMatrix
    {p : ℕ} [Nonempty (Fin p)] {δ : ℝ} {z : ℂ} {G₁ G₂ : Matrix (Fin p) (Fin p) ℝ}
    (hδ : 0 < δ) (hz : z.im ≠ 0) (hG₁ : G₁.PosSemidef) (hG₂ : G₂.PosSemidef) :
    jacobiRegGramStieltjes p δ z G₁ G₂ =
      resolventTransform
        ((jacobiRegMatrix δ ((p : ℝ)⁻¹ • G₁) ((p : ℝ)⁻¹ • G₂)).spectralMeasure
          (isHermitian_jacobiRegMatrix (hG₁.smul (inv_nonneg.mpr p.cast_nonneg))
            (hG₂.smul (inv_nonneg.mpr p.cast_nonneg)) hδ) : Measure ℝ) z := by
  let A : Matrix (Fin p) (Fin p) ℝ := (p : ℝ)⁻¹ • G₁
  let B : Matrix (Fin p) (Fin p) ℝ := (p : ℝ)⁻¹ • G₂
  have hA : A.PosSemidef := hG₁.smul (inv_nonneg.mpr p.cast_nonneg)
  have hB : B.PosSemidef := hG₂.smul (inv_nonneg.mpr p.cast_nonneg)
  let M : Matrix (Fin p) (Fin p) ℝ := A + B + δ • 1
  have hM_eq : (p : ℝ)⁻¹ • (G₁ + G₂) + δ • (1 : Matrix (Fin p) (Fin p) ℝ) = M := by
    simp only [M, A, B, smul_add]
  let S : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt A
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  let C : Matrix (Fin p) (Fin p) ℂ := (M⁻¹ * S).map Complex.ofReal
  let D : Matrix (Fin p) (Fin p) ℂ := S.map Complex.ofReal
  have hCD : C * D = (M⁻¹ * A).map Complex.ofReal := by
    ext i j; have hmul : (M⁻¹ * S) * S = M⁻¹ * A := by rw [Matrix.mul_assoc, hSS]
    simp [C, D, Matrix.mul_apply, Complex.ofReal_sum, ← hmul]
  have hDC : D * C = (jacobiRegMatrix δ A B).map Complex.ofReal := by
    ext i j; have hmul : S * (M⁻¹ * S) = jacobiRegMatrix δ A B := by
      simp [jacobiRegMatrix_def, M, S, Matrix.mul_assoc]
    simp [C, D, Matrix.mul_apply, Complex.ofReal_sum, ← hmul]
  have hJ := isHermitian_jacobiRegMatrix hA hB hδ
  have hDC_herm : (D * C).IsHermitian := by rw [hDC]; exact hJ.map_ofReal
  let R : Matrix (Fin p) (Fin p) ℂ := (D * C - z • 1)⁻¹
  have hR_unit := Matrix.isUnit_iff_isUnit_det _ |>.mp
    (hDC_herm.isUnit_sub_smul_one_of_im_ne_zero hz)
  have hDCR : D * C * R = 1 + z • R := by
    have h := Matrix.mul_nonsing_inv _ hR_unit
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at h
    exact sub_eq_iff_eq_add.mp (by simpa [R] using h)
  have hRDC : R * (D * C) = 1 + z • R := by
    have h := Matrix.nonsing_inv_mul _ hR_unit
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] at h
    exact sub_eq_iff_eq_add.mp (by simpa [R] using h)
  have hz0 : z ≠ 0 := fun h ↦ hz (by rw [h, Complex.zero_im])
  have hCD_inv : (C * D - z • 1)⁻¹ = -z⁻¹ • 1 + z⁻¹ • (C * R * D) := by
    refine Matrix.inv_eq_right_inv ?_
    have hassoc : C * D * (C * R * D) = C * ((D * C) * R) * D := by simp only [Matrix.mul_assoc]
    rw [Matrix.mul_add, neg_smul, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hassoc, hDCR, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, add_sub_cancel_right,
      smul_sub, smul_smul, inv_mul_cancel₀ hz0, one_smul]
    abel
  have htr_cyc : (C * R * D).trace = (R * (D * C)).trace := by
    simpa [Matrix.mul_assoc] using Matrix.trace_mul_comm C (R * D)
  have htr : (C * D - z • 1)⁻¹.trace = R.trace := by
    rw [hCD_inv, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr_cyc, hRDC,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    field_simp [hz0]; ring
  have hJ_spec : ((jacobiRegMatrix δ A B).map Complex.ofReal).spectralMeasure hJ.map_ofReal =
      (jacobiRegMatrix δ A B).spectralMeasure hJ :=
    Matrix.spectralMeasure_map_ofReal _ hJ.map_ofReal
  rw [jacobiRegGramStieltjes_def, hM_eq, ← hCD, htr, ← hJ_spec,
    Matrix.resolventTransform_spectralMeasure _ hJ.map_ofReal
      (hJ.map_ofReal.notMem_spectrum_of_im_ne_zero hz), Fintype.card_fin, ← hDC]

/-- Uniform resolvent bound `‖jacobiRegGramStieltjes p δ z G₁ G₂‖ ≤ |z.im|⁻¹` for positive
semidefinite `G₁, G₂`, `δ > 0`, and `z.im ≠ 0`. -/
theorem norm_jacobiRegGramStieltjes_le
    {p : ℕ} {δ : ℝ} {z : ℂ} {G₁ G₂ : Matrix (Fin p) (Fin p) ℝ}
    (hδ : 0 < δ) (hz : z.im ≠ 0) (hG₁ : G₁.PosSemidef) (hG₂ : G₂.PosSemidef) :
    ‖jacobiRegGramStieltjes p δ z G₁ G₂‖ ≤ |z.im|⁻¹ := by
  by_cases hp : p = 0
  · subst hp; rw [jacobiRegGramStieltjes_def]; simp [inv_nonneg.mpr (abs_nonneg z.im)]
  · have _ : Nonempty (Fin p) := ⟨⟨0, Nat.pos_of_ne_zero hp⟩⟩
    rw [jacobiRegGramStieltjes_eq_resolventTransform_jacobiRegMatrix hδ hz hG₁ hG₂]
    let μ : Measure ℝ := (jacobiRegMatrix δ ((p : ℝ)⁻¹ • G₁) ((p : ℝ)⁻¹ • G₂)).spectralMeasure
      (isHermitian_jacobiRegMatrix (hG₁.smul (inv_nonneg.mpr p.cast_nonneg))
        (hG₂.smul (inv_nonneg.mpr p.cast_nonneg)) hδ)
    exact (norm_resolventTransform_le (μ := μ) hz).trans_eq (by simp)

/-- Algebraic Möbius reduction expressing `jacobiRegGramStieltjes p δ z (U * Uᵀ) (V * Vᵀ)` in
terms of the anisotropic sample covariance of `U` with inverse-Gram population matrix
`((p : ℝ)⁻¹ • (V * Vᵀ) + δ • 1)⁻¹`. -/
theorem jacobiRegGramStieltjes_eq_anisoRegMatrix
    {p m : ℕ} [Nonempty (Fin p)] {δ : ℝ} {z : ℂ} (hδ : 0 < δ) (hz : z.im ≠ 0)
    (U : Matrix (Fin p) (Fin p) ℝ) (V : Matrix (Fin p) (Fin m) ℝ) :
    jacobiRegGramStieltjes p δ z (U * Uᵀ) (V * Vᵀ) =
      (1 - z)⁻¹ + (1 - z)⁻¹ ^ 2 *
        resolventTransform
          ((Matrix.anisotropicSampleCovariance
            ((p : ℝ)⁻¹ • (V * Vᵀ) + δ • 1)⁻¹ U).spectralMeasure
            (Matrix.isHermitian_anisotropicSampleCovariance _ _) : Measure ℝ)
          (z / (1 - z)) := by
  have hU := posSemidef_mul_transpose_self U
  have hV := posSemidef_mul_transpose_self V
  have hA : ((p : ℝ)⁻¹ • (U * Uᵀ)).PosSemidef := hU.smul (by positivity)
  have hB : ((p : ℝ)⁻¹ • (V * Vᵀ)).PosSemidef := hV.smul (by positivity)
  rw [jacobiRegGramStieltjes_eq_resolventTransform_jacobiRegMatrix hδ hz hU hV,
    resolventTransform_jacobiRegMatrix_eq_anisoRegMatrix hA hB hδ hz]
  have haniso :
      anisoRegMatrix δ ((p : ℝ)⁻¹ • (U * Uᵀ)) ((p : ℝ)⁻¹ • (V * Vᵀ)) =
        Matrix.anisotropicSampleCovariance ((p : ℝ)⁻¹ • (V * Vᵀ) + δ • 1)⁻¹ U := by
    rw [anisoRegMatrix_def, Matrix.anisotropicSampleCovariance_def, Matrix.sampleCovariance_def]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin]
  congr 2; simp_rw [haniso]

private lemma measurable_jacobiRegGramStieltjes_mul_transpose (p m : ℕ) (δ : ℝ) (z : ℂ) :
    Measurable fun UV : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin m) ℝ ↦
      jacobiRegGramStieltjes p δ z (UV.1 * UV.1ᵀ) (UV.2 * UV.2ᵀ) := by
  have h1 : Measurable fun UV : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin m) ℝ ↦
      UV.1 * UV.1ᵀ := by
    rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun _ _ ↦
      (Matrix.measurable_apply.comp measurable_fst).mul
        (Matrix.measurable_apply.comp measurable_fst)
  have h2 : Measurable fun UV : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin m) ℝ ↦
      UV.2 * UV.2ᵀ := by
    rw [Matrix.measurable_iff]; intro i j; simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_sum _ fun _ _ ↦
      (Matrix.measurable_apply.comp measurable_snd).mul
        (Matrix.measurable_apply.comp measurable_snd)
  have h12 : Measurable fun UV : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin m) ℝ ↦
      (UV.1 * UV.1ᵀ, UV.2 * UV.2ᵀ) := h1.prodMk h2
  have hcomp := (measurable_jacobiRegGramStieltjes p δ z).comp h12
  exact hcomp

private lemma norm_jacobiRegGramStieltjes_mul_transpose_le {p m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {z : ℂ} (hz : 0 < z.im) (U : Matrix (Fin p) (Fin p) ℝ) (V : Matrix (Fin p) (Fin m) ℝ) :
    ‖jacobiRegGramStieltjes p δ z (U * Uᵀ) (V * Vᵀ)‖ ≤ z.im⁻¹ := by
  simpa [abs_of_pos hz] using norm_jacobiRegGramStieltjes_le hδ hz.ne'
    (posSemidef_mul_transpose_self U) (posSemidef_mul_transpose_self V)

private lemma measurable_resolventTransform_anisotropicSampleCovariance
    {p : ℕ} [Nonempty (Fin p)] (A : Matrix (Fin p) (Fin p) ℝ) {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    Measurable fun U : Matrix (Fin p) (Fin p) ℝ ↦
      resolventTransform ((Matrix.anisotropicSampleCovariance A U).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance _ _) : Measure ℝ) ζ := by
  rw [show (fun U : Matrix (Fin p) (Fin p) ℝ ↦
      resolventTransform ((Matrix.anisotropicSampleCovariance A U).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance _ _) : Measure ℝ) ζ) =
      fun U ↦ stieltjesOfCols ((CFC.sqrt A).map Complex.ofReal) ζ (fun j i ↦ U i j) from
    funext fun U ↦ resolventTransform_anisotropicSampleCovariance_eq_stieltjesOfCols A U hζ]
  exact (measurable_stieltjesOfCols _ _).comp
    (measurable_pi_iff.2 fun _ ↦ measurable_pi_iff.2 fun _ ↦ Matrix.measurable_apply)

private lemma integral_jacobiRegGramStieltjes_left_eq
    {p m : ℕ} [Nonempty (Fin p)] {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.im)
    (V : Matrix (Fin p) (Fin m) ℝ) :
    let μU := TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin p) ℝ) 1 1
    let A_V : Matrix (Fin p) (Fin p) ℝ := ((p : ℝ)⁻¹ • (V * Vᵀ) + δ • 1)⁻¹
    ∫ U, jacobiRegGramStieltjes p δ z (U * Uᵀ) (V * Vᵀ) ∂μU =
      (1 - z)⁻¹ + (1 - z)⁻¹ ^ 2 *
        ∫ U, resolventTransform ((Matrix.anisotropicSampleCovariance A_V U).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance _ _) : Measure ℝ) (z / (1 - z)) ∂μU := by
  intro μU A_V; have hζ := (im_div_one_sub_pos hz).ne'
  have hm_int : Integrable (fun U ↦ resolventTransform
      ((Matrix.anisotropicSampleCovariance A_V U).spectralMeasure
        (Matrix.isHermitian_anisotropicSampleCovariance _ _) : Measure ℝ) (z / (1 - z))) μU :=
    (integrable_const |(z / (1 - z)).im|⁻¹).mono'
      (measurable_resolventTransform_anisotropicSampleCovariance
        A_V hζ).stronglyMeasurable.aestronglyMeasurable
      (.of_forall fun U ↦ by
        let ν : Measure ℝ := (Matrix.anisotropicSampleCovariance A_V U).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance _ _)
        exact (norm_resolventTransform_le (μ := ν) hζ).trans_eq (by simp))
  simp_rw [jacobiRegGramStieltjes_eq_anisoRegMatrix hδ hz.ne' _ V]
  rw [integral_add (integrable_const _) (hm_int.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul]

end JacobiRegGramStieltjes

/-! ### Part 3: Finite-sample McDiarmid exponential concentration on `(U, V)` -/

section ProductConcentration

private lemma rank_jacobiRegMatrix_sub_le_two
    {p m : ℕ} [Nonempty (Fin p)] {δ : ℝ} (hδ : 0 < δ)
    {G₁ : Matrix (Fin p) (Fin p) ℝ} (hG₁ : G₁.PosSemidef)
    {cols cols' : Fin m → Fin p → ℝ} {j : Fin m} (hagree : ∀ l, l ≠ j → cols l = cols' l) :
    let V : Matrix (Fin p) (Fin m) ℝ := Matrix.of fun i l ↦ cols l i
    let V' : Matrix (Fin p) (Fin m) ℝ := Matrix.of fun i l ↦ cols' l i
    let A := (p : ℝ)⁻¹ • G₁
    (jacobiRegMatrix δ A ((p : ℝ)⁻¹ • (V * Vᵀ)) -
      jacobiRegMatrix δ A ((p : ℝ)⁻¹ • (V' * V'ᵀ))).rank ≤ 2 := by
  intro V V' A
  have hA : A.PosSemidef := hG₁.smul (by positivity)
  have hV := posSemidef_mul_transpose_self V
  have hV' := posSemidef_mul_transpose_self V'
  let M : Matrix (Fin p) (Fin p) ℝ := A + (p : ℝ)⁻¹ • (V * Vᵀ) + δ • 1
  let M' : Matrix (Fin p) (Fin p) ℝ := A + (p : ℝ)⁻¹ • (V' * V'ᵀ) + δ • 1
  have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr <| isUnit_iff_ne_zero.mpr
    ((Matrix.PosDef.one.smul hδ).posSemidef_add (hA.add (hV.smul (by positivity)))).det_pos.ne'
  have hM'_unit : IsUnit M' := (Matrix.isUnit_iff_isUnit_det M').mpr <| isUnit_iff_ne_zero.mpr
    ((Matrix.PosDef.one.smul hδ).posSemidef_add (hA.add (hV'.smul (by positivity)))).det_pos.ne'
  have hdiff :
      jacobiRegMatrix δ A ((p : ℝ)⁻¹ • (V * Vᵀ)) -
          jacobiRegMatrix δ A ((p : ℝ)⁻¹ • (V' * V'ᵀ)) =
        CFC.sqrt A * (M⁻¹ - M'⁻¹) * CFC.sqrt A := by
    simp [jacobiRegMatrix_def, M, M', Matrix.mul_sub, Matrix.sub_mul]
  have hM_diff : M - M' = (p : ℝ)⁻¹ • (V * Vᵀ - V' * V'ᵀ) := by
    rw [show M - M' = (p : ℝ)⁻¹ • (V * Vᵀ) - (p : ℝ)⁻¹ • (V' * V'ᵀ) by dsimp [M, M']; abel,
      ← smul_sub]
  have hV_rank1 : (V - V').rank ≤ 1 := by
    rw [Matrix.rank_le_iff_exists_eq_mul]
    refine ⟨Matrix.of fun i (_ : Fin 1) ↦ cols j i - cols' j i,
      Matrix.of fun (_ : Fin 1) l ↦ if l = j then 1 else 0, ?_⟩
    ext i l; simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, V,
      V']
    by_cases hl : l = j
    · subst hl; simp
    · simp [hl, hagree l hl]
  have hVV_rank : (V * Vᵀ - V' * V'ᵀ).rank ≤ 2 := by
    have h := Matrix.rank_mul_conjTranspose_self_sub_mul_conjTranspose_self_le V V'
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h.trans (Nat.mul_le_mul_left 2 hV_rank1)
  have hp_ne : (p : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne')
  calc
    (jacobiRegMatrix δ A ((p : ℝ)⁻¹ • (V * Vᵀ)) -
        jacobiRegMatrix δ A ((p : ℝ)⁻¹ • (V' * V'ᵀ))).rank
        = (CFC.sqrt A * (M⁻¹ - M'⁻¹) * CFC.sqrt A).rank := by rw [hdiff]
    _ ≤ (CFC.sqrt A * (M⁻¹ - M'⁻¹)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (M⁻¹ - M'⁻¹).rank := Matrix.rank_mul_le_right _ _
    _ = (M - M').rank := Matrix.rank_inv_sub_inv hM_unit hM'_unit
    _ = ((p : ℝ)⁻¹ • (V * Vᵀ - V' * V'ᵀ)).rank := by rw [hM_diff]
    _ = (V * Vᵀ - V' * V'ᵀ).rank :=
          Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hp_ne)
    _ ≤ 2 := hVV_rank

private lemma norm_jacobiRegGramStieltjes_sub_le_of_cols
    {p m : ℕ} [Nonempty (Fin p)] {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.im)
    {G₁ : Matrix (Fin p) (Fin p) ℝ} (hG₁ : G₁.PosSemidef)
    {cols cols' : Fin m → Fin p → ℝ} {j : Fin m} (hagree : ∀ l, l ≠ j → cols l = cols' l) :
    let V : Matrix (Fin p) (Fin m) ℝ := Matrix.of fun i l ↦ cols l i
    let V' : Matrix (Fin p) (Fin m) ℝ := Matrix.of fun i l ↦ cols' l i
    ‖jacobiRegGramStieltjes p δ z G₁ (V * Vᵀ) - jacobiRegGramStieltjes p δ z G₁ (V' * V'ᵀ)‖ ≤
      2 / ((p : ℝ) * z.im) := by
  intro V V'
  have hV := posSemidef_mul_transpose_self V
  have hV' := posSemidef_mul_transpose_self V'
  have hA : ((p : ℝ)⁻¹ • G₁).PosSemidef := hG₁.smul (by positivity)
  have hB : ((p : ℝ)⁻¹ • (V * Vᵀ)).PosSemidef := hV.smul (by positivity)
  have hB' : ((p : ℝ)⁻¹ • (V' * V'ᵀ)).PosSemidef := hV'.smul (by positivity)
  let J := jacobiRegMatrix δ ((p : ℝ)⁻¹ • G₁) ((p : ℝ)⁻¹ • (V * Vᵀ))
  let J' := jacobiRegMatrix δ ((p : ℝ)⁻¹ • G₁) ((p : ℝ)⁻¹ • (V' * V'ᵀ))
  have hJ := isHermitian_jacobiRegMatrix hA hB hδ
  have hJ' := isHermitian_jacobiRegMatrix hA hB' hδ
  have hJ_spec : (J.map Complex.ofReal).spectralMeasure hJ.map_ofReal = J.spectralMeasure hJ :=
    Matrix.spectralMeasure_map_ofReal J hJ.map_ofReal
  have hJ'_spec : (J'.map Complex.ofReal).spectralMeasure hJ'.map_ofReal =
      J'.spectralMeasure hJ' :=
    Matrix.spectralMeasure_map_ofReal J' hJ'.map_ofReal
  rw [jacobiRegGramStieltjes_eq_resolventTransform_jacobiRegMatrix hδ hz.ne' hG₁ hV,
    jacobiRegGramStieltjes_eq_resolventTransform_jacobiRegMatrix hδ hz.ne' hG₁ hV',
    ← hJ_spec, ← hJ'_spec]
  have hbd := hJ.map_ofReal.norm_resolventTransform_spectralMeasure_sub_le_rank
    hJ'.map_ofReal hz.ne'
  have hrank : ((J.map Complex.ofReal - J'.map Complex.ofReal).rank : ℝ) ≤ 2 := by
    have hmap : J.map Complex.ofReal - J'.map Complex.ofReal = (J - J').map Complex.ofRealHom := by
      ext i j; simp
    rw [hmap, Matrix.rank_map]
    exact Nat.cast_le.mpr (rank_jacobiRegMatrix_sub_le_two hδ hG₁ hagree)
  rw [Fintype.card_fin, abs_of_pos hz] at hbd
  exact hbd.trans (div_le_div_of_nonneg_right hrank (by positivity))

/-- Finite-sample exponential McDiarmid concentration for `jacobiRegGramStieltjes` under
independent standard matrix-normal `(U, V)`. -/
theorem measureReal_jacobiRegGramStieltjes_prod_sub_mean_ge_le
    {p m : ℕ} [Nonempty (Fin p)] (hm : 0 < m)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.im) {ε : ℝ} (hε : 0 ≤ ε) :
    let μU := TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin p) ℝ) 1 1
    let μV := TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin m) ℝ) 1 1
    let F : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin m) ℝ → ℂ :=
      fun UV ↦ jacobiRegGramStieltjes p δ z (UV.1 * UV.1ᵀ) (UV.2 * UV.2ᵀ)
    (μU.prod μV).real {UV | ε ≤ ‖F UV - ∫ UV', F UV' ∂(μU.prod μV)‖} ≤
      4 * Real.exp (-(p : ℝ) * z.im ^ 2 * ε ^ 2 / 16) +
        4 * Real.exp (-(p : ℝ) ^ 2 * z.im ^ 2 * ε ^ 2 / (16 * (m : ℝ))) := by
  intro μU μV F
  have hF_meas : Measurable F := measurable_jacobiRegGramStieltjes_mul_transpose p m δ z
  have hF_bd (U : Matrix (Fin p) (Fin p) ℝ) (V : Matrix (Fin p) (Fin m) ℝ) :
      ‖F (U, V)‖ ≤ z.im⁻¹ := norm_jacobiRegGramStieltjes_mul_transpose_le hδ hz U V
  have hF_int : Integrable F (μU.prod μV) :=
    (integrable_const z.im⁻¹).mono' hF_meas.stronglyMeasurable.aestronglyMeasurable
      (.of_forall fun ⟨U, V⟩ ↦ hF_bd U V)
  let g : Matrix (Fin p) (Fin m) ℝ → ℂ := fun V ↦ ∫ U, F (U, V) ∂μU
  have hg_meas : StronglyMeasurable g := hF_meas.stronglyMeasurable.integral_prod_left'
  have hg_int : Integrable g μV :=
    (integrable_const z.im⁻¹).mono' hg_meas.aestronglyMeasurable (.of_forall fun V ↦ by
      simpa only [probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := μU) (C := z.im⁻¹)
          (.of_forall fun U ↦ hF_bd U V))
  have hmean : ∫ UV', F UV' ∂(μU.prod μV) = ∫ V', g V' ∂μV := integral_prod_symm F hF_int
  let S₁ : Set (Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin m) ℝ) :=
    {UV | ε / 2 ≤ ‖F UV - g UV.2‖}
  let S₂ : Set (Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin m) ℝ) :=
    {UV | ε / 2 ≤ ‖g UV.2 - ∫ V', g V' ∂μV‖}
  have hS₁_meas : MeasurableSet S₁ :=
    measurableSet_le measurable_const (hF_meas.sub (hg_meas.measurable.comp measurable_snd)).norm
  have hincl : {UV | ε ≤ ‖F UV - ∫ UV', F UV' ∂(μU.prod μV)‖} ⊆ S₁ ∪ S₂ := by
    intro ⟨U, V⟩ hUV; rw [Set.mem_ofPred_eq, hmean] at hUV; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, S₁, S₂] at hnot
    linarith [norm_sub_le_norm_sub_add_norm_sub (F (U, V)) (g V) (∫ V', g V' ∂μV)]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_nonempty.mpr ‹_›)
  have h1z_ne : 1 - z ≠ 0 := fun h ↦ hz.ne' (by simpa using congrArg Complex.im h)
  have hS₁_le : (μU.prod μV).real S₁ ≤ 4 * Real.exp (-(p : ℝ) * z.im ^ 2 * ε ^ 2 / 16) := by
    let ζ : ℂ := z / (1 - z); have hζ : 0 < ζ.im := im_div_one_sub_pos hz
    have hζ_im : ζ.im = z.im / ‖1 - z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.div_im, ← sub_div]; congr 1; simp; ring
    let δ' : ℝ := (ε / 2) * ‖1 - z‖ ^ 2; have hδ' : 0 ≤ δ' := by positivity
    have hsec (V : Matrix (Fin p) (Fin m) ℝ) :
        μU ((fun U ↦ (U, V)) ⁻¹' S₁) ≤
          ENNReal.ofReal (4 * Real.exp (-(p : ℝ) * z.im ^ 2 * ε ^ 2 / 16)) := by
      let A_V : Matrix (Fin p) (Fin p) ℝ := ((p : ℝ)⁻¹ • (V * Vᵀ) + δ • 1)⁻¹
      let m_V : Matrix (Fin p) (Fin p) ℝ → ℂ := fun U ↦
        resolventTransform ((Matrix.anisotropicSampleCovariance A_V U).spectralMeasure
          (Matrix.isHermitian_anisotropicSampleCovariance _ _) : Measure ℝ) ζ
      have hgV : g V = (1 - z)⁻¹ + (1 - z)⁻¹ ^ 2 * ∫ U', m_V U' ∂μU :=
        integral_jacobiRegGramStieltjes_left_eq hδ hz V
      have hset : (fun U ↦ (U, V)) ⁻¹' S₁ = {U | δ' ≤ ‖m_V U - ∫ U', m_V U' ∂μU‖} := by
        ext U
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S₁, F]
        rw [jacobiRegGramStieltjes_eq_anisoRegMatrix hδ hz.ne' U V, hgV]
        dsimp only [m_V, ζ, A_V, δ']
        rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, norm_pow, norm_inv, inv_pow,
          ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr h1z_ne))]
      have htail := measureReal_norm_resolventTransform_anisotropicSampleCovariance_sub_mean_ge_le
        (P := μU) (Fin.pos_iff_nonempty.mpr ‹_›) A_V
        (isStandardizedFourthMomentMatrix_matrixNormal p p) hζ hδ'
      have hexp : -(p : ℝ) ^ 2 * ζ.im ^ 2 * δ' ^ 2 / (4 * (p : ℝ)) =
          -(p : ℝ) * z.im ^ 2 * ε ^ 2 / 16 := by
        have h1z_norm : ‖1 - z‖ ≠ 0 := norm_ne_zero_iff.mpr h1z_ne
        dsimp only [δ']; rw [hζ_im]; field_simp [hp_pos.ne', h1z_norm]; ring
      rw [hset, ← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (hexp ▸ htail)
    rw [Measure.real, Measure.prod_apply_symm hS₁_meas]
    have hlint := lintegral_mono (μ := μV) hsec
    rw [lintegral_const, measure_univ, mul_one] at hlint
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint
  have hS₂_le : (μU.prod μV).real S₂ ≤
      4 * Real.exp (-(p : ℝ) ^ 2 * z.im ^ 2 * ε ^ 2 / (16 * (m : ℝ))) := by
    have hmap : (μU.prod μV).real S₂ = μV.real {V | ε / 2 ≤ ‖g V - ∫ V', g V' ∂μV‖} := by
      have hS₂_eq : S₂ = Prod.snd ⁻¹' {V | ε / 2 ≤ ‖g V - ∫ V', g V' ∂μV‖} := rfl
      rw [hS₂_eq, Measure.real, Measure.real, ← Measure.map_apply measurable_snd
        (measurableSet_le measurable_const (hg_meas.measurable.sub_const _).norm),
        Measure.map_snd_prod, measure_univ, one_smul]
    rw [hmap]
    let X : Fin m → Matrix (Fin p) (Fin m) ℝ → (Fin p → ℝ) := fun j V i ↦ V i j
    have hX_meas (j : Fin m) : AEMeasurable (X j) μV :=
      aemeasurable_pi_iff.2 fun _ ↦ Matrix.measurable_apply.aemeasurable
    have hind : iIndepFun X μV :=
      iIndepFun_columns (isStandardizedFourthMomentMatrix_matrixNormal p m)
    let matOfCols : (Fin m → Fin p → ℝ) → Matrix (Fin p) (Fin m) ℝ :=
      fun cols ↦ Matrix.of fun i j ↦ cols j i
    have hmat_meas : Measurable matOfCols := by
      rw [Matrix.measurable_iff]; intro i j
      exact (measurable_pi_apply i).comp (measurable_pi_apply j)
    let G : (Fin m → Fin p → ℝ) → ℂ := g ∘ matOfCols
    have hG_meas : Measurable G := hg_meas.measurable.comp hmat_meas
    have hGX (V : Matrix (Fin p) (Fin m) ℝ) : G (fun j ↦ X j V) = g V := by
      dsimp only [G, Function.comp_apply]; congr 1
    have hG_bd (j : Fin m) (cols cols' : Fin m → Fin p → ℝ)
        (hagree : ∀ l, l ≠ j → cols l = cols' l) : ‖G cols - G cols'‖ ≤ 2 / ((p : ℝ) * z.im) := by
      dsimp only [G, Function.comp_apply, g]
      have hi (cs : Fin m → Fin p → ℝ) : Integrable (fun U ↦ F (U, matOfCols cs)) μU :=
        (integrable_const z.im⁻¹).mono'
          ((hF_meas.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
            |>.aestronglyMeasurable) (.of_forall fun U ↦ hF_bd U _)
      rw [← integral_sub (hi cols) (hi cols')]
      refine (norm_integral_le_integral_norm _).trans
        ((integral_mono ((hi cols).sub (hi cols')).norm (integrable_const (2 / ((p : ℝ) * z.im)))
          fun U ↦ norm_jacobiRegGramStieltjes_sub_le_of_cols hδ hz
            (posSemidef_mul_transpose_self U) hagree).trans_eq (by simp))
    have hre_int : (∫ V', g V' ∂μV).re = ∫ V', (g V').re ∂μV := by
      simpa using (Complex.reCLM.integral_comp_comm hg_int).symm
    have him_int : (∫ V', g V' ∂μV).im = ∫ V', (g V').im ∂μV := by
      simpa using (Complex.imCLM.integral_comp_comm hg_int).symm
    let δ₂ : ℝ := (ε / 2) / Real.sqrt 2; have hδ₂ : 0 ≤ δ₂ := by positivity
    have hincl2 : {V | ε / 2 ≤ ‖g V - ∫ V', g V' ∂μV‖} ⊆
        {V | δ₂ ≤ |(g V).re - ∫ V', (g V').re ∂μV|} ∪
          {V | δ₂ ≤ |(g V).im - ∫ V', (g V').im ∂μV|} := by
      intro V hV
      rw [Set.mem_ofPred_eq] at hV; rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      by_contra! hlt
      have hsq (a : ℝ) (ha : |a| < δ₂) : a ^ 2 < δ₂ ^ 2 := by
        rw [← sq_abs]; exact sq_lt_sq.2 (by rwa [abs_abs, abs_of_nonneg hδ₂])
      have hδ₂_sq : δ₂ ^ 2 + δ₂ ^ 2 = (ε / 2) ^ 2 := by
        dsimp only [δ₂]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
      have hns : ‖g V - ∫ V', g V' ∂μV‖ ^ 2 =
          ((g V).re - ∫ V', (g V').re ∂μV) ^ 2 + ((g V).im - ∫ V', (g V').im ∂μV) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          hre_int, him_int, sq, sq]
      linarith [hsq _ hlt.1, hsq _ hlt.2, sq_le_sq' (by linarith) hV]
    let cbd : Fin m → ℝ := fun _ ↦ 2 / ((p : ℝ) * z.im)
    have hre := hind.measureReal_abs_sub_integral_ge_le_of_bounded_differences hX_meas
      (Complex.continuous_re.measurable.comp hG_meas) cbd (fun j x x' h ↦ by
        dsimp only [Function.comp_apply]; rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans (hG_bd j x x' h)) hδ₂
    have him := hind.measureReal_abs_sub_integral_ge_le_of_bounded_differences hX_meas
      (Complex.continuous_im.measurable.comp hG_meas) cbd (fun j x x' h ↦ by
        dsimp only [Function.comp_apply]; rw [← Complex.sub_im]
        exact (Complex.abs_im_le_norm _).trans (hG_bd j x x' h)) hδ₂
    simp only [Function.comp_apply, hGX] at hre him
    have hexp2 : -δ₂ ^ 2 / (2 * ∑ j : Fin m, (cbd j / 2) ^ 2) =
        -(p : ℝ) ^ 2 * z.im ^ 2 * ε ^ 2 / (16 * (m : ℝ)) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      dsimp only [δ₂, cbd]; rw [div_pow, Real.sq_sqrt (by positivity), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hp_pos.ne', hm_pos.ne', hz.ne']; ring
    rw [hexp2] at hre him
    exact ((measureReal_mono hincl2).trans (measureReal_union_le _ _)).trans (by linarith)
  exact ((measureReal_mono hincl).trans (measureReal_union_le S₁ S₂)).trans (by linarith)

end ProductConcentration

/-! ### Part 4: Expectation convergence to `regJacobiStieltjes c δ z` -/

section ExpectationConvergence

open scoped Matrix.Norms.L2Operator

private lemma spectralMeasure_smul_one_eq_dirac {q : ℕ} [Nonempty (Fin q)] (d : ℝ)
    (h : (d • (1 : Matrix (Fin q) (Fin q) ℝ)).IsHermitian) :
    ((d • (1 : Matrix (Fin q) (Fin q) ℝ)).spectralMeasure h : Measure ℝ) = Measure.dirac d := by
  have heig : ∀ i : Fin q, h.eigenvalues i = d := fun i ↦ by
    have hmul := h.mulVec_eigenvectorBasis i
    have hne : ⇑(h.eigenvectorBasis i) ≠ (0 : Fin q → ℝ) :=
      fun h0 ↦ h.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h0)
    rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    exact (smul_left_injective ℝ hne hmul).symm
  ext s hs
  rw [Matrix.spectralMeasure_apply _ _ hs, Measure.dirac_apply' _ hs]
  simp only [heig, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hq_ne : ((q : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr ‹_›).ne'
  rw [← mul_assoc, ENNReal.inv_mul_cancel hq_ne (ENNReal.natCast_ne_top q), one_mul]

private lemma cfc_sqrt_smul_one {q : ℕ} {d : ℝ} (hd : 0 ≤ d) :
    CFC.sqrt (d • (1 : Matrix (Fin q) (Fin q) ℝ)) = Real.sqrt d • 1 := by
  rw [CFC.sqrt_eq_iff (d • (1 : Matrix (Fin q) (Fin q) ℝ)) (Real.sqrt d • 1)
    (Matrix.PosSemidef.one.smul hd).nonneg
    (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg d)).nonneg,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Real.mul_self_sqrt hd]

private lemma anisotropicSampleCovariance_div_smul_one {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (V : Matrix (Fin p) (Fin m) ℝ) :
    Matrix.anisotropicSampleCovariance
        (((m : ℝ) / (p : ℝ)) • (1 : Matrix (Fin p) (Fin p) ℝ)) V =
      (p : ℝ)⁻¹ • (V * Vᵀ) := by
  rw [Matrix.anisotropicSampleCovariance_def, Matrix.sampleCovariance_def,
    cfc_sqrt_smul_one (by positivity), Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul,
    Real.mul_self_sqrt (by positivity)]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin]
  congr 1; field_simp [(Nat.cast_pos.mpr hm).ne', (Nat.cast_pos.mpr hp).ne']

private lemma inv_unitary_conj_diagonal_shift {q : ℕ} {U : Matrix (Fin q) (Fin q) ℝ}
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1) {lam : Fin q → ℝ} (δ : ℝ) (hδ : ∀ i, lam i + δ ≠ 0) :
    (U * Matrix.diagonal lam * Uᵀ + δ • 1)⁻¹ =
      U * Matrix.diagonal (fun i ↦ (lam i + δ)⁻¹) * Uᵀ := by
  have hd : δ • (1 : Matrix (Fin q) (Fin q) ℝ) = U * Matrix.diagonal (fun _ ↦ δ) * Uᵀ := by
    rw [show Matrix.diagonal (fun _ : Fin q ↦ δ) = δ • (1 : Matrix (Fin q) (Fin q) ℝ) by
      ext i j; by_cases hij : i = j <;> simp [hij], Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUUt]
  rw [hd, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  refine Matrix.inv_eq_right_inv ?_
  rw [show U * Matrix.diagonal (fun i ↦ lam i + δ) * Uᵀ *
      (U * Matrix.diagonal (fun i ↦ (lam i + δ)⁻¹) * Uᵀ) =
      U * (Matrix.diagonal (fun i ↦ lam i + δ) * (Uᵀ * U) *
        Matrix.diagonal (fun i ↦ (lam i + δ)⁻¹)) * Uᵀ by simp only [Matrix.mul_assoc],
    hUtU, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
    show (fun i ↦ (lam i + δ) * (lam i + δ)⁻¹) = fun _ ↦ (1 : ℝ) from
      funext fun i ↦ mul_inv_cancel₀ (hδ i),
    Matrix.diagonal_one, Matrix.mul_one, hUUt]

private lemma spectralMeasure_and_norm_add_smul_one_inv {q : ℕ} [Nonempty (Fin q)] {δ : ℝ}
    (hδ : 0 < δ) {W : Matrix (Fin q) (Fin q) ℝ} (hW : W.PosSemidef) :
    let A := (W + δ • 1)⁻¹
    let hA : A.PosSemidef := (hW.add (Matrix.PosSemidef.one.smul hδ.le)).inv
    let φ : ℝ → ℝ := fun x ↦ (max x 0 + δ)⁻¹
    A.spectralMeasure hA.isHermitian = (W.spectralMeasure hW.isHermitian).map φ ∧ ‖A‖ ≤ δ⁻¹ := by
  intro A hA φ
  let U := (hW.isHermitian.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℝ)
  let lam := hW.isHermitian.eigenvalues
  have hst : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUtU : Uᵀ * U = 1 := hst ▸ Unitary.coe_star_mul_self hW.isHermitian.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := hst ▸ Unitary.coe_mul_star_self hW.isHermitian.eigenvectorUnitary
  have hW_spec : W = U * Matrix.diagonal lam * Uᵀ := by
    have h3 := hW.isHermitian.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h3
    change W = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U at h3
    rwa [hst, show RCLike.ofReal ∘ lam = lam from rfl] at h3
  have hlam : ∀ i, lam i + δ ≠ 0 :=
    fun i ↦ (add_pos_of_nonneg_of_pos (hW.eigenvalues_nonneg i) hδ).ne'
  have hφ : (fun i ↦ (lam i + δ)⁻¹) = φ ∘ lam := funext fun i ↦ by
    dsimp only [Function.comp_apply, φ]; rw [max_eq_left (hW.eigenvalues_nonneg i)]
  have hA_eq : A = U * Matrix.diagonal (φ ∘ lam) * Uᵀ := by
    dsimp only [A]; rw [hW_spec, inv_unitary_conj_diagonal_shift hUtU hUUt δ hlam, hφ]
  have hchar : A.charpoly = (Matrix.diagonal (φ ∘ lam)).charpoly := by
    rw [hA_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul]
  have hroots :
      Finset.univ.val.map hA.isHermitian.eigenvalues = Finset.univ.val.map (φ ∘ lam) := by
    have hp := congrArg Polynomial.roots (hA.isHermitian.charpoly_eq.symm.trans
      (hchar.trans (Matrix.charpoly_diagonal (φ ∘ lam))))
    rw [Polynomial.roots_prod, Polynomial.roots_prod] at hp
    · simpa [Multiset.bind_singleton] using hp
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hφ_cont : Continuous φ := by
    fun_prop (disch := intro x; exact (add_pos_of_nonneg_of_pos (le_max_right x 0) hδ).ne')
  refine ⟨?_, ?_⟩
  · rw [Matrix.spectralMeasure_def, Matrix.spectralMeasure_def,
      TauCeti.Probability.map_empiricalMeasureOfFintype hφ_cont.measurable lam]
    exact TauCeti.Probability.empiricalMeasureOfFintype_eq_of_map_univ_val_eq hroots
  · rw [hA.isHermitian.l2_opNorm_eq_norm_eigenvalues,
      pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hδ.le)]
    intro i
    have hmem : hA.isHermitian.eigenvalues i ∈ Finset.univ.val.map (φ ∘ lam) :=
      hroots ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rcases Multiset.mem_map.mp hmem with ⟨j, _, hj⟩
    have hnn : 0 ≤ φ (lam j) := inv_nonneg.mpr (add_pos_of_nonneg_of_pos (le_max_right _ 0) hδ).le
    rw [← hj, Function.comp_apply, Real.norm_of_nonneg hnn]
    exact (inv_le_inv₀ (add_pos_of_nonneg_of_pos (le_max_right _ 0) hδ) hδ).mpr
      (by linarith [le_max_right (lam j) 0])

/-- For `c ∈ (0, 1]`, `δ > 0`, `z ∈ ℂ⁺`, and a Marchenko–Pastur schedule `(p, m)` with
aspect ratio `c / (2 - c)` and `∑_k (m k)⁻² < ∞`, the expected regularized Jacobi Gram
Stieltjes transform under `(U, V) ~ matrixNormalMeasure 0 1 1 ×ˢ matrixNormalMeasure 0 1 1`
converges to `regJacobiStieltjes c δ z`. -/
theorem tendsto_integral_jacobiRegGramStieltjes
    {c δ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.im)
    {p m : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))]
    (hS : IsMarchenkoPasturSchedule p m (c / (2 - c)))
    (hsum : Summable (fun k : ℕ ↦ ((m k : ℝ) ^ 2)⁻¹)) :
    let μUV : ∀ k,
        Measure (Matrix (Fin (p k)) (Fin (p k)) ℝ × Matrix (Fin (p k)) (Fin (m k)) ℝ) :=
      fun k ↦
        (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin (p k)) (Fin (p k)) ℝ) 1 1).prod
          (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin (p k)) (Fin (m k)) ℝ) 1 1)
    Tendsto
      (fun k ↦ ∫ UV, jacobiRegGramStieltjes (p k) δ z (UV.1 * UV.1ᵀ) (UV.2 * UV.2ᵀ) ∂(μUV k))
      atTop (𝓝 (regJacobiStieltjes c δ z)) := by
  intro μUV
  let r : ℝ := c / (2 - c); have hr0 : 0 < r := div_pos hc0 (by linarith)
  let σSq : ℝ := (2 - c) / c; have hσ0 : 0 < σSq := div_pos (by linarith) hc0
  let P : Measure CanonicalGaussianPairSpace := canonicalGaussianPairMeasure
  let V : ∀ k, CanonicalGaussianPairSpace → Matrix (Fin (p k)) (Fin (m k)) ℝ :=
    fun k ω ↦ upperLeftSubmatrix (canonicalLeftArray ω) (p k) (m k)
  have hV_law (k : ℕ) :
      HasLaw (V k)
        (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin (p k)) (Fin (m k)) ℝ) 1 1) P :=
    hasLaw_upperLeftSubmatrix_left isTwoIndepStandardGaussianArrays_canonical (p k) (m k)
  have hV_meas (k : ℕ) : Measurable (V k) := by
    rw [Matrix.measurable_iff]; intro i j
    simpa [V, upperLeftSubmatrix_apply, canonicalLeftArray_apply] using
      measurable_pi_apply (true, i.1, j.1)
  have hV_4m (k : ℕ) : IsStandardizedFourthMomentMatrix (V k) P 3 :=
    isStandardizedFourthMomentMatrix_of_hasLaw_matrixNormal (hV_law k)
  let A_V : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ :=
    fun k ↦ ((m k : ℝ) / (p k : ℝ)) • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ)
  have hA_psd (k : ℕ) : (A_V k).PosSemidef := Matrix.PosSemidef.one.smul (by positivity)
  have hH_dirac : IsCompactNonnegProbMeasure (Measure.dirac σSq) :=
    isCompactNonnegProbMeasure_dirac hσ0.le
  have hGMP_prob :=
    (isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hr0 hH_dirac).isProbabilityMeasure
  have hreg_prob := (isCompactNonnegProbMeasure_regInvMPMeasure hc0 hc1 hδ).isProbabilityMeasure
  have hratio_inv : Tendsto (fun k ↦ (m k : ℝ) / (p k : ℝ)) atTop (𝓝 σSq) := by
    rw [show (fun k ↦ (m k : ℝ) / (p k : ℝ)) = fun k ↦ ((p k : ℝ) / (m k : ℝ))⁻¹ from
        funext fun k ↦ (inv_div _ _).symm,
      show σSq = r⁻¹ from by dsimp [r, σSq]; rw [inv_div]]
    exact hS.tendsto_aspectRatio.inv₀ hr0.ne'
  have hA_norm : ∀ᶠ k in atTop, ‖A_V k‖ ≤ 2 * σSq := by
    filter_upwards [hratio_inv.eventually (Iic_mem_nhds (by linarith : σSq < 2 * σSq))] with k hk
    calc
      ‖A_V k‖ = |(m k : ℝ) / (p k : ℝ)| * ‖(1 : Matrix (Fin (p k)) (Fin (p k)) ℝ)‖ :=
          norm_smul _ (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ)
      _ ≤ ((m k : ℝ) / (p k : ℝ)) * 1 := by
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (by positivity)
      _ ≤ 2 * σSq := by linarith
  have hA_spec :
      Tendsto (fun k ↦ (A_V k).spectralMeasure (hA_psd k).isHermitian)
        atTop (𝓝 (Measure.dirac σSq).toProbabilityMeasure) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
    have hdir (k : ℕ) :
        ∫ x, f x ∂((A_V k).spectralMeasure (hA_psd k).isHermitian : Measure ℝ) =
          f ((m k : ℝ) / (p k : ℝ)) := by
      rw [spectralMeasure_smul_one_eq_dirac, integral_dirac]
    simp_rw [hdir, Measure.coe_toProbabilityMeasure, integral_dirac]
    exact f.continuous.continuousAt.tendsto.comp hratio_inv
  have hGMP_ae := anisotropic_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur_of_posSemidef
    hS hsum (by norm_num : (0 : ℝ) < 3) hH_dirac (by positivity : 0 ≤ 2 * σSq) hA_norm
    hA_psd hA_spec hV_4m
  let φ : ℝ → ℝ := fun x ↦ (max x 0 + δ)⁻¹
  have hφ_cont : Continuous φ := by
    fun_prop (disch := intro x; exact (add_pos_of_nonneg_of_pos (le_max_right x 0) hδ).ne')
  have hGMP_eq :
      generalizedMarchenkoPasturMeasure r (Measure.dirac σSq) =
        (TauCeti.Probability.marchenkoPastur (Real.toNNReal r)).map (fun x : ℝ ↦ σSq * x) := by
    rw [generalizedMarchenkoPasturMeasure_dirac hr0 hσ0.le,
      marchenkoPasturMeasure_eq_marchenkoPastur hr0.le]
    congr 2; exact (Real.toNNReal_of_nonneg hr0.le).symm
  have hGMP_map :
      (generalizedMarchenkoPasturMeasure (c / (2 - c)) (Measure.dirac σSq)).toProbabilityMeasure.map
          φ = (regInvMPMeasure c δ).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
      Measure.coe_toProbabilityMeasure, show c / (2 - c) = r from rfl, hGMP_eq,
      Measure.map_map hφ_cont.measurable (measurable_const_mul σSq), regInvMPMeasure_def]
    congr 1; funext x
    have hm := mul_max_of_nonneg x 0 hσ0.le
    rw [mul_zero] at hm; dsimp only [φ, Function.comp_apply]; rw [← hm]
  let W_mat (k : ℕ) (ω : CanonicalGaussianPairSpace) : Matrix (Fin (p k)) (Fin (p k)) ℝ :=
    (p k : ℝ)⁻¹ • (V k ω * (V k ω)ᵀ)
  have hW_psd (k : ℕ) (ω : CanonicalGaussianPairSpace) : (W_mat k ω).PosSemidef :=
    (posSemidef_mul_transpose_self (V k ω)).smul (by positivity)
  let A_mat (k : ℕ) (ω : CanonicalGaussianPairSpace) : Matrix (Fin (p k)) (Fin (p k)) ℝ :=
    (W_mat k ω + δ • 1)⁻¹
  have hA_mat_psd (k : ℕ) (ω : CanonicalGaussianPairSpace) : (A_mat k ω).PosSemidef :=
    ((hW_psd k ω).add (Matrix.PosSemidef.one.smul hδ.le)).inv
  have hreg_ae :
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ (A_mat k ω).spectralMeasure (hA_mat_psd k ω).isHermitian)
        atTop (𝓝 (regInvMPMeasure c δ).toProbabilityMeasure) := by
    filter_upwards [hGMP_ae] with ω hω
    have hmap_lim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (show Tendsto _ atTop (𝓝 (generalizedMarchenkoPasturMeasure (c / (2 - c))
        (Measure.dirac σSq)).toProbabilityMeasure) from hω) hφ_cont
    rw [hGMP_map] at hmap_lim
    refine hmap_lim.congr fun k ↦ ?_
    have haniso : Matrix.anisotropicSampleCovariance (A_V k) (V k ω) = W_mat k ω :=
      anisotropicSampleCovariance_div_smul_one (hS.featureDim_pos k) (hS.sampleSize_pos k) (V k ω)
    have hsm := (spectralMeasure_and_norm_add_smul_one_inv hδ (hW_psd k ω)).1
    simp_rw [haniso]; exact hsm.symm
  let F_k (k : ℕ) :
      Matrix (Fin (p k)) (Fin (p k)) ℝ × Matrix (Fin (p k)) (Fin (m k)) ℝ → ℂ :=
    fun UV ↦ jacobiRegGramStieltjes (p k) δ z (UV.1 * UV.1ᵀ) (UV.2 * UV.2ᵀ)
  have hFk_meas (k : ℕ) : Measurable (F_k k) :=
    measurable_jacobiRegGramStieltjes_mul_transpose (p k) (m k) δ z
  let g_k (k : ℕ) (Vk : Matrix (Fin (p k)) (Fin (m k)) ℝ) : ℂ :=
    ∫ U, F_k k (U, Vk)
      ∂TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin (p k)) (Fin (p k)) ℝ) 1 1
  let I (k : ℕ) (ω : CanonicalGaussianPairSpace) : ℂ := g_k k (V k ω)
  have hLHS (k : ℕ) :
      ∫ UV, jacobiRegGramStieltjes (p k) δ z (UV.1 * UV.1ᵀ) (UV.2 * UV.2ᵀ) ∂(μUV k) =
        ∫ ω, I k ω ∂P := by
    have hFk_int : Integrable (F_k k) (μUV k) :=
      (integrable_const z.im⁻¹).mono' (hFk_meas k).stronglyMeasurable.aestronglyMeasurable
        (.of_forall fun ⟨U, Vk⟩ ↦ norm_jacobiRegGramStieltjes_mul_transpose_le hδ hz U Vk)
    rw [integral_prod_symm (F_k k) hFk_int]
    exact ((hV_law k).integral_comp
      (hFk_meas k).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable).symm
  simp_rw [hLHS]
  have hS_pp : IsMarchenkoPasturSchedule p p 1 := by
    rw [isMarchenkoPasturSchedule_iff]
    refine ⟨hS.featureDim_pos, hS.featureDim_pos, hS.tendsto_featureDim_atTop, zero_lt_one, ?_⟩
    rw [show (fun k ↦ (p k : ℝ) / (p k : ℝ)) = fun _ ↦ (1 : ℝ) from
      funext fun k ↦ div_self (Nat.cast_ne_zero.mpr (hS.featureDim_pos k).ne')]
    exact tendsto_const_nhds
  have hM4_div : Tendsto (fun k ↦ (3 : ℝ) / (p k : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        hS.tendsto_featureDim_atTop)).const_mul (3 : ℝ)
  have hI_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ I k ω) atTop (𝓝 (regJacobiStieltjes c δ z)) := by
    filter_upwards [hreg_ae] with ω hω
    have hAnorm : ∀ᶠ k in atTop, ‖A_mat k ω‖ ≤ δ⁻¹ :=
      .of_forall fun k ↦ (spectralMeasure_and_norm_add_smul_one_inv hδ (hW_psd k ω)).2
    have hlim := tendsto_integral_resolventTransform_anisotropicSampleCovariance_of_varying
      (P := fun k ↦
        TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin (p k)) (Fin (p k)) ℝ) 1 1)
      (M₄ := fun _ ↦ (3 : ℝ)) hS_pp (fun _ ↦ by norm_num) hM4_div
      (isCompactNonnegProbMeasure_regInvMPMeasure hc0 hc1 hδ) (inv_nonneg.mpr hδ.le) hAnorm
      (hA_mat_psd · ω) hω
      (fun k ↦ isStandardizedFourthMomentMatrix_matrixNormal (p k) (p k))
      (im_div_one_sub_pos hz)
    have hIk_eq (k : ℕ) :
        I k ω = (1 - z)⁻¹ + (1 - z)⁻¹ ^ 2 *
          ∫ U, resolventTransform
            ((Matrix.anisotropicSampleCovariance (A_mat k ω) U).spectralMeasure
              (Matrix.isHermitian_anisotropicSampleCovariance _ _) : Measure ℝ) (z / (1 - z))
            ∂TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin (p k)) (Fin (p k)) ℝ) 1 1 :=
      integral_jacobiRegGramStieltjes_left_eq hδ hz (V k ω)
    simp_rw [hIk_eq]
    have hcomp_eq :
        regJacobiStieltjes c δ z = (1 - z)⁻¹ + (1 - z)⁻¹ ^ 2 *
          resolventTransform (generalizedMarchenkoPasturMeasure 1 (regInvMPMeasure c δ))
            (z / (1 - z)) := by
      have hid := resolventTransform_generalizedCompanionMPMeasure_eq_add_div zero_lt_one
        (isCompactNonnegProbMeasure_regInvMPMeasure hc0 hc1 hδ) (im_div_one_sub_pos hz)
      simp only [Complex.ofReal_one, one_mul, sub_self, zero_div, add_zero] at hid
      rw [regJacobiStieltjes_def, hid]
    rw [hcomp_eq]; exact tendsto_const_nhds.add (tendsto_const_nhds.mul hlim)
  have hI_meas (k : ℕ) : AEStronglyMeasurable (I k) P :=
    ((hFk_meas k).stronglyMeasurable.integral_prod_left'.comp_measurable
      (hV_meas k)).aestronglyMeasurable
  have hI_bd (k : ℕ) : ∀ᵐ ω ∂P, ‖I k ω‖ ≤ z.im⁻¹ := .of_forall fun ω ↦ by
    dsimp only [I, g_k, F_k]
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (μ := TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin (p k)) (Fin (p k)) ℝ) 1 1)
      (C := z.im⁻¹)
      (.of_forall fun U ↦ norm_jacobiRegGramStieltjes_mul_transpose_le hδ hz U (V k ω))
  simpa only [integral_const, probReal_univ, one_smul] using
    tendsto_integral_of_dominated_convergence (fun _ ↦ z.im⁻¹) hI_meas (integrable_const z.im⁻¹)
      hI_bd hI_ae

end ExpectationConvergence

end Papers.arxiv_2201_07621

end
