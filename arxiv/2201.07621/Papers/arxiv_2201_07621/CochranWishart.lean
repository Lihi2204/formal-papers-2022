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

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2201_07621.Distributions
public import TauCeti.Probability.Distributions.MatrixNormal.Basic
public import TauCeti.Probability.Distributions.Wishart.Basic

import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Independence.InfinitePi

/-!
# Cochran Projection Factorization, Submatrix Laws, and Centered Wishart Identity

This module establishes the probabilistic Gaussian-matrix, Wishart-rank, Cochran orthogonal
projection, and sample-mean centering identities underlying Mordant's paper `arXiv:2201.07621v1`
(*About limiting spectral distributions of block-rescaled empirical covariance matrices*):

1. **Canonical infinite standard Gaussian pair witness**: `CanonicalGaussianPairSpace`,
   `canonicalGaussianPairMeasure`, `canonicalLeftArray`, `canonicalRightArray`, and
   `isTwoIndepStandardGaussianArrays_canonical`, proving non-vacuity of the infinite array setup.
2. **Marginal and joint matrix-normal laws of finite submatrices**:
   `hasLaw_upperLeftSubmatrix_left`, `hasLaw_upperLeftSubmatrix_right`,
   `indepFun_upperLeftSubmatrix`, and `hasLaw_upperLeftSubmatrix_pair`.
3. **Wishart Gram law and almost-sure positive definiteness (`p ≤ m`)**:
   `map_gram_matrixNormalMeasure_eq_wishartGramMeasure` and
   `ae_posDef_mul_transpose_of_matrixNormal`.
4. **Cochran's orthogonal projection factorization**: `orthProjMat`, `finSplitEquiv`,
   `exists_orthogonal_orthProjMat_eq`, `map_orthProjMat_gram_matrixNormal_of_posDef`,
   `map_orthProjMat_gram_prod_matrixNormal`, and `hasLaw_orthProjMat_gram_upperLeftSubmatrix`.
5. **Sample-mean centering Wishart identity**: explicit `n × n` Helmert orthogonal matrix
   `helmertMatrix` and `hasLaw_centered_sample_scatter_wishart` proving that the centered sample
   scatter matrix of `n ≥ 1` i.i.d. `N(μ, S)` vectors has law `wishartGramMeasure (n - 1) S`.

## Source correspondence

* `LSD_blockCov.tex` (`arXiv:2201.07621v1`), §1 (lines 115–128), §1.1 (lines 149–158), and
  §1.3 (lines 258–272).

## Source Notes

None in these probabilistic reductions; the two finite-sample/parameter discrepancies elsewhere in
the source are recorded in `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped Matrix MatrixOrder ENNReal NNReal

namespace Papers.arxiv_2201_07621

/-! ### Part 1: Canonical infinite standard Gaussian pair probability space witness -/

/-- Canonical sample space `(Bool × ℕ × ℕ) → ℝ` carrying two infinite real arrays indexed by
`(true, i, j)` and `(false, i, j)`. -/
abbrev CanonicalGaussianPairSpace : Type := (Bool × ℕ × ℕ) → ℝ

/-- Infinite product of standard normal laws `gaussianReal 0 1` on `CanonicalGaussianPairSpace`. -/
def canonicalGaussianPairMeasure : Measure CanonicalGaussianPairSpace :=
  Measure.infinitePi fun _ ↦ gaussianReal 0 1

/-- Definitional expansion of `canonicalGaussianPairMeasure`. -/
theorem canonicalGaussianPairMeasure_def :
    canonicalGaussianPairMeasure = Measure.infinitePi fun _ ↦ gaussianReal 0 1 := by rfl

/-- `canonicalGaussianPairMeasure` is a probability measure. -/
instance instIsProbabilityMeasureCanonicalGaussianPairMeasure :
    IsProbabilityMeasure canonicalGaussianPairMeasure := by
  rw [canonicalGaussianPairMeasure_def]
  infer_instance

/-- Left infinite array `ω ↦ (i, j) ↦ ω (true, i, j)` on `CanonicalGaussianPairSpace`. -/
def canonicalLeftArray (ω : CanonicalGaussianPairSpace) (i j : ℕ) : ℝ :=
  ω (true, i, j)

@[simp]
theorem canonicalLeftArray_apply (ω : CanonicalGaussianPairSpace) (i j : ℕ) :
    canonicalLeftArray ω i j = ω (true, i, j) := by rfl

/-- Right infinite array `ω ↦ (i, j) ↦ ω (false, i, j)` on `CanonicalGaussianPairSpace`. -/
def canonicalRightArray (ω : CanonicalGaussianPairSpace) (i j : ℕ) : ℝ :=
  ω (false, i, j)

@[simp]
theorem canonicalRightArray_apply (ω : CanonicalGaussianPairSpace) (i j : ℕ) :
    canonicalRightArray ω i j = ω (false, i, j) := by rfl

/-- The canonical infinite product space `(CanonicalGaussianPairSpace,
canonicalGaussianPairMeasure)` realizes two independent infinite standard Gaussian arrays
(`LSD_blockCov.tex` line 149). -/
theorem isTwoIndepStandardGaussianArrays_canonical :
    IsTwoIndepStandardGaussianArrays canonicalGaussianPairMeasure
      canonicalLeftArray canonicalRightArray := by
  rw [isTwoIndepStandardGaussianArrays_iff, canonicalGaussianPairMeasure_def]
  refine ⟨?_, fun b i j ↦ ?_⟩
  · have hcoord :
        (fun bijk : Bool × ℕ × ℕ ↦ fun ω : CanonicalGaussianPairSpace ↦
          if bijk.1 = true then canonicalLeftArray ω bijk.2.1 bijk.2.2
          else canonicalRightArray ω bijk.2.1 bijk.2.2) = fun bijk ω ↦ ω bijk := by
      funext ⟨b, i, j⟩ ω; cases b <;> rfl
    rw [hcoord]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : Bool × ℕ × ℕ ↦ (gaussianReal 0 1 : Measure ℝ))
  · have heval :
        (fun ω : CanonicalGaussianPairSpace ↦
          if b = true then canonicalLeftArray ω i j else canonicalRightArray ω i j) =
          Function.eval (b, i, j) := by
      funext ω; cases b <;> rfl
    rw [heval]
    exact ⟨(measurable_pi_apply (b, i, j)).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : Bool × ℕ × ℕ ↦ (gaussianReal 0 1 : Measure ℝ))
        (b, i, j)⟩

/-! ### Part 2: Marginal and joint matrix-normal laws of finite submatrices -/

private theorem measurable_matrix_transpose {α β : Type*} :
    Measurable (Matrix.transpose : Matrix α β ℝ → Matrix β α ℝ) := by
  rw [Matrix.measurable_iff]
  intro _ _
  exact Matrix.measurable_apply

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

private theorem measurable_upperLeftSubmatrix (p m : ℕ) :
    Measurable fun M : ℕ → ℕ → ℝ ↦ upperLeftSubmatrix M p m := by
  rw [Matrix.measurable_iff]
  intro i j
  simp only [upperLeftSubmatrix_apply]
  exact (measurable_pi_apply j.1).comp (measurable_pi_apply i.1)

private theorem isTwoIndepStandardGaussianArrays_symm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℕ → ℕ → ℝ} (hXY : IsTwoIndepStandardGaussianArrays P X Y) :
    IsTwoIndepStandardGaussianArrays P Y X := by
  rw [isTwoIndepStandardGaussianArrays_iff] at hXY ⊢
  let swapBool : Bool × ℕ × ℕ → Bool × ℕ × ℕ := fun p ↦ (!p.1, p.2)
  have hswap : Function.Injective swapBool := by
    rintro ⟨b₁, p₁⟩ ⟨b₂, p₂⟩ h
    cases b₁ <;> cases b₂ <;> simp_all [swapBool]
  refine ⟨?_, fun b i j ↦ ?_⟩
  · convert hXY.1.precomp hswap using 1
    funext ⟨b, i, j⟩ ω; cases b <;> rfl
  · have h := hXY.2 (!b) i j
    cases b <;> simpa using h

/-- For two independent infinite standard Gaussian arrays `(X, Y)`, the upper-left `p × m`
submatrix of `X` has the standard matrix-normal law `matrixNormalMeasure 0 1 1`
(`LSD_blockCov.tex` lines 149–150). -/
theorem hasLaw_upperLeftSubmatrix_left {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℕ → ℕ → ℝ}
    (hXY : IsTwoIndepStandardGaussianArrays P X Y) (p m : ℕ) :
    HasLaw (fun ω ↦ upperLeftSubmatrix (X ω) p m)
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin m) ℝ) 1 1) P := by
  let emb : Fin m × Fin p → Bool × ℕ × ℕ := fun ji ↦ (true, ji.2.1, ji.1.1)
  have hemb : Function.Injective emb := by
    rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h
    simp only [emb, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.2.2) (Fin.ext h.2.1)
  have hind : iIndepFun (fun ji : Fin m × Fin p ↦ fun ω ↦ X ω ji.2.1 ji.1.1) P := by
    simpa [emb] using ((isTwoIndepStandardGaussianArrays_iff P X Y).mp hXY).1.precomp hemb
  have hpi : HasLaw (fun ω (ji : Fin m × Fin p) ↦ X ω ji.2.1 ji.1.1)
      (Measure.pi fun _ : Fin m × Fin p ↦ gaussianReal 0 1) P :=
    hind.hasLaw_pi fun ji ↦ (hXY.hasLaw_entry ji.2.1 ji.1.1).1
  let toMat : (Fin m × Fin p → ℝ) → Matrix (Fin p) (Fin m) ℝ :=
    fun z ↦ Matrix.of fun i j ↦ z (j, i)
  have htoMat : Measurable toMat := by
    rw [Matrix.measurable_iff]; intro i j; exact measurable_pi_apply (j, i)
  have hcomp :
      (fun ω ↦ upperLeftSubmatrix (X ω) p m) =
        toMat ∘ fun ω (ji : Fin m × Fin p) ↦ X ω ji.2.1 ji.1.1 := by
    funext ω; ext i j; simp [toMat, upperLeftSubmatrix_apply]
  rw [hcomp]
  refine ⟨htoMat.aemeasurable.comp_aemeasurable hpi.aemeasurable, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable htoMat.aemeasurable hpi.aemeasurable,
    hpi.map_eq, matrixNormalMeasure_zero_one_one_eq_map_pi]

/-- For two independent infinite standard Gaussian arrays `(X, Y)`, the upper-left `q × m`
submatrix of `Y` has the standard matrix-normal law `matrixNormalMeasure 0 1 1`
(`LSD_blockCov.tex` lines 149–150). -/
theorem hasLaw_upperLeftSubmatrix_right {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℕ → ℕ → ℝ}
    (hXY : IsTwoIndepStandardGaussianArrays P X Y) (q m : ℕ) :
    HasLaw (fun ω ↦ upperLeftSubmatrix (Y ω) q m)
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin m) ℝ) 1 1) P :=
  hasLaw_upperLeftSubmatrix_left (isTwoIndepStandardGaussianArrays_symm hXY) q m

/-- The finite upper-left submatrices `upperLeftSubmatrix (X ·) p m` and
`upperLeftSubmatrix (Y ·) q m` extracted from `IsTwoIndepStandardGaussianArrays` are
independent. -/
theorem indepFun_upperLeftSubmatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℕ → ℕ → ℝ}
    (hXY : IsTwoIndepStandardGaussianArrays P X Y) (p q m : ℕ) :
    IndepFun (fun ω ↦ upperLeftSubmatrix (X ω) p m)
      (fun ω ↦ upperLeftSubmatrix (Y ω) q m) P :=
  hXY.indepFun_arrays.comp (measurable_upperLeftSubmatrix p m)
    (measurable_upperLeftSubmatrix q m)

/-- Joint product matrix-normal law of `(upperLeftSubmatrix (X ·) p m,
upperLeftSubmatrix (Y ·) q m)` for two independent infinite standard Gaussian arrays `(X, Y)`. -/
theorem hasLaw_upperLeftSubmatrix_pair {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℕ → ℕ → ℝ}
    (hXY : IsTwoIndepStandardGaussianArrays P X Y) (p q m : ℕ) :
    HasLaw (fun ω ↦ (upperLeftSubmatrix (X ω) p m, upperLeftSubmatrix (Y ω) q m))
      ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin m) ℝ) 1 1).prod
        (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin m) ℝ) 1 1)) P := by
  have hL := hasLaw_upperLeftSubmatrix_left hXY p m
  have hR := hasLaw_upperLeftSubmatrix_right hXY q m
  have _ : IsProbabilityMeasure P := hL.isProbabilityMeasure
  exact (indepFun_upperLeftSubmatrix hXY p q m).hasLaw_prod hL hR

/-! ### Part 3: Wishart Gram law and almost-sure positive definiteness (`p ≤ m`) -/

private def sampleColsMatrix {p m : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin m) ℝ :=
  Matrix.of fun i r ↦ X r i

private theorem measurable_sampleColsMatrix {p m : ℕ} :
    Measurable (sampleColsMatrix :
      (Fin m → EuclideanSpace ℝ (Fin p)) → Matrix (Fin p) (Fin m) ℝ) := by
  rw [Matrix.measurable_iff]
  intro i r
  exact (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) i).measurable.comp (measurable_pi_apply r)

private theorem sampleColsMatrix_mul_transpose_eq_coe_wishartGram {p m : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin p)) :
    sampleColsMatrix X * (sampleColsMatrix X)ᵀ =
      (TauCeti.Probability.wishartGram X : Matrix (Fin p) (Fin p) ℝ) := by
  ext i j
  simp [sampleColsMatrix, TauCeti.Probability.coe_wishartGram, Matrix.mul_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply]

private theorem map_sampleColsMatrix_pi_one {p m : ℕ} :
    (Measure.pi fun _ : Fin m ↦
      multivariateGaussian 0 (1 : Matrix (Fin p) (Fin p) ℝ)).map sampleColsMatrix =
      TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin m) ℝ) 1 1 := by
  simp_rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi, WithLp.ofLp_zero, Pi.zero_apply]
  rw [← Measure.pi_map_pi (fun _ : Fin m ↦ (by fun_prop :
      AEMeasurable (WithLp.toLp 2) (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1))),
    Measure.map_map measurable_sampleColsMatrix (by fun_prop),
    matrixNormalMeasure_zero_one_one_eq_map_pi]
  let e : Fin m × Fin p ≃ (Σ _ : Fin m, Fin p) := (Equiv.sigmaEquivProd (Fin m) (Fin p)).symm
  have hflat := (TauCeti.measurePreserving_piCurry
    (fun _ : Fin m ↦ fun _ : Fin p ↦ (gaussianReal 0 1 : Measure ℝ))).comp
    (measurePreserving_piCongrLeft
      (fun _ : (Σ _ : Fin m, Fin p) ↦ (gaussianReal 0 1 : Measure ℝ)) e)
  rw [← hflat.map_eq,
    Measure.map_map (measurable_sampleColsMatrix.comp (by fun_prop)) hflat.measurable]
  congr 1

private theorem map_sampleColsMatrix_pi_multivariateGaussian {p m : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    (Measure.pi fun _ : Fin m ↦ multivariateGaussian 0 S).map sampleColsMatrix =
      TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin m) ℝ) S 1 := by
  have h1 : multivariateGaussian 0 S =
      (multivariateGaussian 0 (1 : Matrix (Fin p) (Fin p) ℝ)).map
        (CFC.sqrt S).toEuclideanLin := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin p)) Matrix.PosSemidef.one (CFC.sqrt S) 0
    simpa [Matrix.mul_one, hS.sqrt_mul_transpose_sqrt] using h.symm
  have hpi_map :
      (Measure.pi fun _ : Fin m ↦ multivariateGaussian 0 S) =
        (Measure.pi fun _ : Fin m ↦
          multivariateGaussian 0 (1 : Matrix (Fin p) (Fin p) ℝ)).map
          (fun X r ↦ (CFC.sqrt S).toEuclideanLin (X r)) := by
    simp_rw [h1]
    exact (Measure.pi_map_pi fun _ : Fin m ↦ (by fun_prop :
      AEMeasurable (CFC.sqrt S).toEuclideanLin _)).symm
  have hlin :
      sampleColsMatrix ∘ (fun (X : Fin m → EuclideanSpace ℝ (Fin p)) r ↦
          (CFC.sqrt S).toEuclideanLin (X r)) =
        (fun M : Matrix (Fin p) (Fin m) ℝ ↦
          CFC.sqrt S * M * (1 : Matrix (Fin m) (Fin m) ℝ) +
            (0 : Matrix (Fin p) (Fin m) ℝ)) ∘ sampleColsMatrix := by
    funext X; ext i r
    simp [sampleColsMatrix, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.mul_one, Matrix.mul_apply]
  have hmul_meas : Measurable fun M : Matrix (Fin p) (Fin m) ℝ ↦
      CFC.sqrt S * M * (1 : Matrix (Fin m) (Fin m) ℝ) + (0 : Matrix (Fin p) (Fin m) ℝ) := by
    simp only [Matrix.mul_one, add_zero]
    exact TauCeti.measurable_matrix_mul.comp
      ((measurable_const (a := CFC.sqrt S)).prodMk measurable_id)
  rw [hpi_map, Measure.map_map measurable_sampleColsMatrix (by fun_prop), hlin,
    ← Measure.map_map hmul_meas measurable_sampleColsMatrix, map_sampleColsMatrix_pi_one,
    TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure 0
      Matrix.PosSemidef.one Matrix.PosSemidef.one (CFC.sqrt S)
      (1 : Matrix (Fin m) (Fin m) ℝ) (0 : Matrix (Fin p) (Fin m) ℝ)]
  simp [Matrix.mul_one, hS.sqrt_mul_transpose_sqrt]

/-- Bundling the sample Gram matrix `X * Xᵀ` into
`selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)`. -/
def matrixSelfAdjointGram {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
  ⟨X * Xᵀ, Matrix.isHermitian_iff_isSelfAdjoint.mp
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_conjTranspose_self X)⟩

@[simp]
theorem coe_matrixSelfAdjointGram {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    (matrixSelfAdjointGram X : Matrix (Fin p) (Fin p) ℝ) = X * Xᵀ := by rfl

private theorem measurable_matrixSelfAdjointGram {p m : ℕ} :
    Measurable (matrixSelfAdjointGram (p := p) (m := m)) :=
  Measurable.subtype_mk
    (TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk measurable_matrix_transpose))

/-- Pushing `matrixNormalMeasure (0 : Matrix (Fin p) (Fin m) ℝ) S 1` forward along
`X ↦ X * Xᵀ` (in the symmetric-matrix subspace) yields `wishartGramMeasure m S`
(`LSD_blockCov.tex` lines 124–126). -/
theorem map_gram_matrixNormalMeasure_eq_wishartGramMeasure {p m : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) :
    (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin m) ℝ) S 1).map
        matrixSelfAdjointGram =
      TauCeti.Probability.wishartGramMeasure m S := by
  have hpi :
      HasLaw (TauCeti.Probability.wishartGram (p := p) (ι := Fin m))
        (TauCeti.Probability.wishartGramMeasure m S)
        (Measure.pi fun _ : Fin m ↦ multivariateGaussian 0 S) :=
    TauCeti.Probability.hasLaw_wishartGram_gaussian
      (fun r ↦ (measurePreserving_eval (fun _ : Fin m ↦ multivariateGaussian 0 S) r).hasLaw)
      (iIndepFun_pi fun _ ↦ aemeasurable_id)
  rw [← hpi.map_eq, ← map_sampleColsMatrix_pi_multivariateGaussian hS,
    Measure.map_map measurable_matrixSelfAdjointGram measurable_sampleColsMatrix]
  congr 1; funext X
  exact Subtype.ext (sampleColsMatrix_mul_transpose_eq_coe_wishartGram X)

/-- **Almost-sure positive definiteness of sample Gram matrices (`p ≤ m`)**: under the standard
matrix-normal law on `p × m` matrices with `p ≤ m`, `X * Xᵀ` is almost surely positive definite. -/
theorem ae_posDef_mul_transpose_of_matrixNormal {p m : ℕ} (hp : p ≤ m) :
    ∀ᵐ X ∂TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin m) ℝ) 1 1,
      (X * Xᵀ).PosDef := by
  have hw := TauCeti.Probability.ae_posDef_wishartGramMeasure
    (Matrix.PosDef.one (n := Fin p)) hp
  rw [← map_gram_matrixNormalMeasure_eq_wishartGramMeasure Matrix.PosSemidef.one] at hw
  have hmeas_set :
      MeasurableSet {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
        (A : Matrix (Fin p) (Fin p) ℝ).PosDef} :=
    TauCeti.measurableSet_setOfPred_posDef.preimage continuous_subtype_val.measurable
  exact (ae_map_iff measurable_matrixSelfAdjointGram.aemeasurable hmeas_set).mp hw

/-! ### Part 4: Cochran's orthogonal projection factorization (`LSD_blockCov.tex` line 272) -/

/-- Orthogonal projector `P_X = Xᵀ * (X * Xᵀ)⁻¹ * X` onto the row space of
`X : Matrix (Fin p) (Fin m) ℝ` (`LSD_blockCov.tex` line 260). -/
def orthProjMat {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Xᵀ * (X * Xᵀ)⁻¹ * X

/-- Definitional expansion of `orthProjMat`. -/
theorem orthProjMat_def {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    orthProjMat X = Xᵀ * (X * Xᵀ)⁻¹ * X := by rfl

/-- `orthProjMat X` is symmetric for every `X`. -/
theorem transpose_orthProjMat {p m : ℕ} (X : Matrix (Fin p) (Fin m) ℝ) :
    (orthProjMat X)ᵀ = orthProjMat X := by
  rw [orthProjMat_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hsym : ((X * Xᵀ)⁻¹)ᵀ = (X * Xᵀ)⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_nonsing_inv,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [hsym, Matrix.mul_assoc]

/-- Canonical index equivalence `Fin p ⊕ Fin (m - p) ≃ Fin m` for `p ≤ m` induced by
`finSumFinEquiv`. -/
def finSplitEquiv {p m : ℕ} (hp : p ≤ m) : Fin p ⊕ Fin (m - p) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hp))

@[simp]
theorem finSplitEquiv_inl {p m : ℕ} (hp : p ≤ m) (i : Fin p) :
    finSplitEquiv hp (Sum.inl i) = Fin.castLE hp i := by
  ext; simp [finSplitEquiv]

@[simp]
theorem finSplitEquiv_inr_val {p m : ℕ} (hp : p ≤ m) (j : Fin (m - p)) :
    (finSplitEquiv hp (Sum.inr j)).1 = p + j.1 := by
  simp [finSplitEquiv]

private theorem castLE_ne_finSplitEquiv_inr {p m : ℕ} (hp : p ≤ m)
    (r : Fin p) (s : Fin (m - p)) : Fin.castLE hp r ≠ finSplitEquiv hp (Sum.inr s) := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [Fin.val_castLE, finSplitEquiv_inr_val] at hval
  omega

private theorem submatrix_one_castLE_transpose_mul {p m : ℕ} (hp : p ≤ m) :
    ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hp) id)ᵀ *
        (1 : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hp) id =
      (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0
        (0 : Matrix (Fin (m - p)) (Fin (m - p)) ℝ)).submatrix
        (finSplitEquiv hp).symm (finSplitEquiv hp).symm := by
  ext i j
  obtain ⟨u, rfl⟩ := (finSplitEquiv hp).surjective i
  obtain ⟨v, rfl⟩ := (finSplitEquiv hp).surjective j
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.mul_apply,
    Matrix.transpose_apply, id_eq, Matrix.one_apply]
  rcases u with r₁ | s₁ <;> rcases v with r₂ | s₂
  · simp only [finSplitEquiv_inl, Fin.castLE_inj, Matrix.fromBlocks_apply₁₁]
    rw [Finset.sum_eq_single r₁]
    · by_cases h : r₁ = r₂ <;> simp [h, Matrix.one_apply]
    · intro r _ hr; simp [hr]
    · intro hr; exact absurd (Finset.mem_univ r₁) hr
  · simp [castLE_ne_finSplitEquiv_inr hp]
  · simp [castLE_ne_finSplitEquiv_inr hp]
  · simp [castLE_ne_finSplitEquiv_inr hp]

/-- **Orthogonal diagonalization of `orthProjMat X` and `1 - orthProjMat X`**: when `p ≤ m` and
`X * Xᵀ` is positive definite, there exists an orthogonal `Q : Matrix (Fin m) (Fin m) ℝ`
(`Q * Qᵀ = 1`) such that `X = CFC.sqrt (X * Xᵀ) * Q.submatrix (Fin.castLE hp) id`, `orthProjMat X`
conjugates to `diag(I_p, 0)`, and `1 - orthProjMat X` conjugates to `diag(0, I_{m - p})`. -/
theorem exists_orthogonal_orthProjMat_eq {p m : ℕ} (hp : p ≤ m)
    {X : Matrix (Fin p) (Fin m) ℝ} (hX : (X * Xᵀ).PosDef) :
    ∃ Q : Matrix (Fin m) (Fin m) ℝ,
      Q * Qᵀ = 1 ∧
      X = CFC.sqrt (X * Xᵀ) * Q.submatrix (Fin.castLE hp) id ∧
      orthProjMat X =
        Qᵀ * (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0
          (0 : Matrix (Fin (m - p)) (Fin (m - p)) ℝ)).submatrix
          (finSplitEquiv hp).symm (finSplitEquiv hp).symm * Q ∧
      1 - orthProjMat X =
        Qᵀ * (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0
          (1 : Matrix (Fin (m - p)) (Fin (m - p)) ℝ)).submatrix
          (finSplitEquiv hp).symm (finSplitEquiv hp).symm * Q := by
  set Tm : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt (X * Xᵀ)
  have hTm_sq : Tm * Tmᵀ = X * Xᵀ := hX.posSemidef.sqrt_mul_transpose_sqrt
  have hTm_det : Tm.det ≠ 0 := by
    intro h0
    have hpos := hX.det_pos
    rw [← hTm_sq, Matrix.det_mul, h0, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hTm_unit : IsUnit Tm.det := isUnit_iff_ne_zero.mpr hTm_det
  have hTmt_unit : IsUnit Tmᵀ.det := by rwa [Matrix.det_transpose]
  obtain ⟨Q, hQ, _, hXfac⟩ :=
    Matrix.exists_orthogonal_mul_eq_mul_submatrix_one (Fin.castLE_injective hp) X Tm hTm_det hTm_sq
  set E : Matrix (Fin p) (Fin m) ℝ := (1 : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hp) id
  have hEQ : E * Q = Q.submatrix (Fin.castLE hp) id := by
    simpa [E] using Matrix.one_submatrix_mul (Fin.castLE hp) (Equiv.refl (Fin m)) Q
  have hP : orthProjMat X = Qᵀ * (Eᵀ * E) * Q := by
    have hinv : (X * Xᵀ)⁻¹ = (Tmᵀ)⁻¹ * Tm⁻¹ := by rw [← hTm_sq, Matrix.mul_inv_rev]
    rw [orthProjMat_def, hinv]
    nth_rewrite 1 [hXfac]
    nth_rewrite 1 [hXfac]
    calc
      (Tm * (E * Q))ᵀ * ((Tmᵀ)⁻¹ * Tm⁻¹) * (Tm * (E * Q))
          = Qᵀ * Eᵀ * (Tmᵀ * (Tmᵀ)⁻¹) * (Tm⁻¹ * Tm) * E * Q := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Qᵀ * (Eᵀ * E) * Q := by
            rw [Matrix.mul_nonsing_inv _ hTmt_unit, Matrix.nonsing_inv_mul _ hTm_unit]
            simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin m))).mp hQ
  have hcompl :
      1 - (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0
          (0 : Matrix (Fin (m - p)) (Fin (m - p)) ℝ)).submatrix
          (finSplitEquiv hp).symm (finSplitEquiv hp).symm =
        (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0
          (1 : Matrix (Fin (m - p)) (Fin (m - p)) ℝ)).submatrix
          (finSplitEquiv hp).symm (finSplitEquiv hp).symm := by
    ext i j
    have hij : (i = j) ↔ ((finSplitEquiv hp).symm i = (finSplitEquiv hp).symm j) :=
      ((finSplitEquiv hp).symm.injective.eq_iff).symm
    rcases h_i : (finSplitEquiv hp).symm i with r₁ | s₁ <;>
      rcases h_j : (finSplitEquiv hp).symm j with r₂ | s₂ <;>
      simp [Matrix.one_apply, hij, h_i, h_j]
  refine ⟨Q, hQ, by rwa [← hEQ], by rw [hP, submatrix_one_castLE_transpose_mul hp], ?_⟩
  rw [hP, submatrix_one_castLE_transpose_mul hp, ← hcompl, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, hQtQ]

private def splitCols {p q m : ℕ} (hp : p ≤ m) (W : Matrix (Fin q) (Fin m) ℝ) :
    Matrix (Fin q) (Fin p) ℝ × Matrix (Fin q) (Fin (m - p)) ℝ :=
  (W.submatrix id (finSplitEquiv hp ∘ Sum.inl), W.submatrix id (finSplitEquiv hp ∘ Sum.inr))

private theorem measurable_splitCols {p q m : ℕ} (hp : p ≤ m) :
    Measurable (splitCols hp : Matrix (Fin q) (Fin m) ℝ →
      Matrix (Fin q) (Fin p) ℝ × Matrix (Fin q) (Fin (m - p)) ℝ) := by
  refine Measurable.prodMk ?_ ?_ <;>
  · rw [Matrix.measurable_iff]; intro _ _; exact Matrix.measurable_apply

private theorem mul_fromBlocks_submatrix_finSplitEquiv {p q m : ℕ} (hp : p ≤ m)
    (W : Matrix (Fin q) (Fin m) ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (D : Matrix (Fin (m - p)) (Fin (m - p)) ℝ) :
    W * (Matrix.fromBlocks A 0 0 D).submatrix
        (finSplitEquiv hp).symm (finSplitEquiv hp).symm * Wᵀ =
      (splitCols hp W).1 * A * (splitCols hp W).1ᵀ +
        (splitCols hp W).2 * D * (splitCols hp W).2ᵀ := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, splitCols, Function.comp_apply, id_eq]
  rw [← (finSplitEquiv hp).sum_comp]
  simp only [Fintype.sum_sum_type, Equiv.symm_apply_apply]
  congr 1 <;>
  · refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← (finSplitEquiv hp).sum_comp]
    simp [Fintype.sum_sum_type]

private theorem map_splitCols_matrixNormalMeasure {p q m : ℕ} (hp : p ≤ m) :
    (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin m) ℝ) 1 1).map
        (splitCols hp) =
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin p) ℝ) 1 1).prod
        (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin (m - p)) ℝ) 1 1) := by
  have hm_qm : Measurable fun z : Fin m × Fin q → ℝ ↦ Matrix.of fun i j ↦ z (j, i) := by
    rw [Matrix.measurable_iff]; intro _ _; exact measurable_pi_apply _
  have hm_qp : Measurable fun z : Fin p × Fin q → ℝ ↦ Matrix.of fun i j ↦ z (j, i) := by
    rw [Matrix.measurable_iff]; intro _ _; exact measurable_pi_apply _
  have hm_qmp : Measurable fun z : Fin (m - p) × Fin q → ℝ ↦ Matrix.of fun i j ↦ z (j, i) := by
    rw [Matrix.measurable_iff]; intro _ _; exact measurable_pi_apply _
  rw [matrixNormalMeasure_zero_one_one_eq_map_pi, matrixNormalMeasure_zero_one_one_eq_map_pi,
    matrixNormalMeasure_zero_one_one_eq_map_pi,
    Measure.map_prod_map _ _ hm_qp hm_qmp, Measure.map_map (measurable_splitCols hp) hm_qm]
  let e : (Fin p × Fin q) ⊕ (Fin (m - p) × Fin q) ≃ Fin m × Fin q :=
    (Equiv.sumProdDistrib (Fin p) (Fin (m - p)) (Fin q)).symm.trans
      ((finSplitEquiv hp).prodCongr (Equiv.refl (Fin q)))
  have hcongr := (measurePreserving_piCongrLeft
    (fun _ : Fin m × Fin q ↦ (gaussianReal 0 1 : Measure ℝ)) e).map_eq
  have hsum := (measurePreserving_sumPiEquivProdPi
    (fun _ : (Fin p × Fin q) ⊕ (Fin (m - p) × Fin q) ↦ (gaussianReal 0 1 : Measure ℝ))).map_eq
  rw [← hcongr, ← hsum,
    Measure.map_map ((measurable_splitCols hp).comp hm_qm) (MeasurableEquiv.measurable _),
    Measure.map_map (hm_qp.prodMap hm_qmp) (MeasurableEquiv.measurable _)]
  congr 1; funext z
  refine Prod.ext ?_ ?_ <;> ext i r
  · have he : e.symm (Fin.castLE hp r, i) = Sum.inl (r, i) := by
      apply e.injective
      simp [e]
    simp [splitCols, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, he,
      MeasurableEquiv.coe_sumPiEquivProdPi]
  · have he : e.symm (finSplitEquiv hp (Sum.inr r), i) = Sum.inr (r, i) := by
      apply e.injective
      simp [e]
    simp [splitCols, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, he,
      MeasurableEquiv.coe_sumPiEquivProdPi]

/-- **Conditional Cochran factorization**: for every fixed `X : Matrix (Fin p) (Fin m) ℝ` (`p ≤ m`)
with `(X * Xᵀ).PosDef`, pushing `Y ~ matrixNormalMeasure 0 1 1` forward along
`Y ↦ (Y * orthProjMat X * Yᵀ, Y * (1 - orthProjMat X) * Yᵀ)` agrees with pushing two independent
standard matrix-normal matrices `(U, V)` of sizes `q × p` and `q × (m - p)` forward along
`(U, V) ↦ (U * Uᵀ, V * Vᵀ)`. -/
theorem map_orthProjMat_gram_matrixNormal_of_posDef {p q m : ℕ} (hp : p ≤ m)
    {X : Matrix (Fin p) (Fin m) ℝ} (hX : (X * Xᵀ).PosDef) :
    (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin m) ℝ) 1 1).map
        (fun Y ↦ (Y * orthProjMat X * Yᵀ, Y * (1 - orthProjMat X) * Yᵀ)) =
      ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin p) ℝ) 1 1).prod
        (TauCeti.Probability.matrixNormalMeasure
          (0 : Matrix (Fin q) (Fin (m - p)) ℝ) 1 1)).map
        (fun UV ↦ (UV.1 * UV.1ᵀ, UV.2 * UV.2ᵀ)) := by
  obtain ⟨Q, hQ, _, hP₁, hP₂⟩ := exists_orthogonal_orthProjMat_eq hp hX
  have hrot :
      (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin m) ℝ) 1 1).map
          (fun Y : Matrix (Fin q) (Fin m) ℝ ↦ Y * Qᵀ) =
        TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin m) ℝ) 1 1 := by
    simpa [hQ] using TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure
      (0 : Matrix (Fin q) (Fin m) ℝ) Matrix.PosSemidef.one Matrix.PosSemidef.one
      (1 : Matrix (Fin q) (Fin q) ℝ) Qᵀ 0
  have hgram_meas :
      Measurable fun UV : Matrix (Fin q) (Fin p) ℝ × Matrix (Fin q) (Fin (m - p)) ℝ ↦
        (UV.1 * UV.1ᵀ, UV.2 * UV.2ᵀ) :=
    (TauCeti.measurable_matrix_mul.comp
        (measurable_fst.prodMk (measurable_matrix_transpose.comp measurable_fst))).prodMk
      (TauCeti.measurable_matrix_mul.comp
        (measurable_snd.prodMk (measurable_matrix_transpose.comp measurable_snd)))
  have hrot_meas : Measurable fun Y : Matrix (Fin q) (Fin m) ℝ ↦ Y * Qᵀ :=
    TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk measurable_const)
  rw [← map_splitCols_matrixNormalMeasure hp, ← hrot,
    Measure.map_map (measurable_splitCols hp) hrot_meas,
    Measure.map_map hgram_meas ((measurable_splitCols hp).comp hrot_meas)]
  congr 1; funext Y
  have h₁ :
      Y * orthProjMat X * Yᵀ =
        (splitCols hp (Y * Qᵀ)).1 * (splitCols hp (Y * Qᵀ)).1ᵀ := by
    rw [hP₁]
    have hassoc :
        Y * (Qᵀ * (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0
            (0 : Matrix (Fin (m - p)) (Fin (m - p)) ℝ)).submatrix
            (finSplitEquiv hp).symm (finSplitEquiv hp).symm * Q) * Yᵀ =
          (Y * Qᵀ) * (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0
            (0 : Matrix (Fin (m - p)) (Fin (m - p)) ℝ)).submatrix
            (finSplitEquiv hp).symm (finSplitEquiv hp).symm * (Y * Qᵀ)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hassoc, mul_fromBlocks_submatrix_finSplitEquiv]
    simp
  have h₂ :
      Y * (1 - orthProjMat X) * Yᵀ =
        (splitCols hp (Y * Qᵀ)).2 * (splitCols hp (Y * Qᵀ)).2ᵀ := by
    rw [hP₂]
    have hassoc :
        Y * (Qᵀ * (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0
            (1 : Matrix (Fin (m - p)) (Fin (m - p)) ℝ)).submatrix
            (finSplitEquiv hp).symm (finSplitEquiv hp).symm * Q) * Yᵀ =
          (Y * Qᵀ) * (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) 0 0
            (1 : Matrix (Fin (m - p)) (Fin (m - p)) ℝ)).submatrix
            (finSplitEquiv hp).symm (finSplitEquiv hp).symm * (Y * Qᵀ)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hassoc, mul_fromBlocks_submatrix_finSplitEquiv]
    simp
  exact Prod.ext h₁ h₂

private theorem measurable_orthProjMat {p m : ℕ} :
    Measurable (orthProjMat : Matrix (Fin p) (Fin m) ℝ → Matrix (Fin m) (Fin m) ℝ) := by
  have hXXt : Measurable fun X : Matrix (Fin p) (Fin m) ℝ ↦ X * Xᵀ :=
    TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk measurable_matrix_transpose)
  have hleft : Measurable fun X : Matrix (Fin p) (Fin m) ℝ ↦ Xᵀ * (X * Xᵀ)⁻¹ :=
    TauCeti.measurable_matrix_mul.comp
      (measurable_matrix_transpose.prodMk (TauCeti.measurable_matrix_inv.comp hXXt))
  exact TauCeti.measurable_matrix_mul.comp (hleft.prodMk measurable_id)

private theorem measurable_orthProjMat_gram_pair {p q m : ℕ} :
    Measurable fun XY : Matrix (Fin p) (Fin m) ℝ × Matrix (Fin q) (Fin m) ℝ ↦
      (XY.2 * orthProjMat XY.1 * XY.2ᵀ, XY.2 * (1 - orthProjMat XY.1) * XY.2ᵀ) := by
  have hP : Measurable fun XY : Matrix (Fin p) (Fin m) ℝ × Matrix (Fin q) (Fin m) ℝ ↦
      orthProjMat XY.1 := measurable_orthProjMat.comp measurable_fst
  have hQ : Measurable fun XY : Matrix (Fin p) (Fin m) ℝ × Matrix (Fin q) (Fin m) ℝ ↦
      (1 : Matrix (Fin m) (Fin m) ℝ) - orthProjMat XY.1 := by
    rw [Matrix.measurable_iff]; intro _ _
    simp only [Matrix.sub_apply]; exact measurable_const.sub hP.eval_matrix
  have h₁ : Measurable fun XY : Matrix (Fin p) (Fin m) ℝ × Matrix (Fin q) (Fin m) ℝ ↦
      XY.2 * orthProjMat XY.1 * XY.2ᵀ :=
    TauCeti.measurable_matrix_mul.comp
      ((TauCeti.measurable_matrix_mul.comp (measurable_snd.prodMk hP)).prodMk
        (measurable_matrix_transpose.comp measurable_snd))
  have h₂ : Measurable fun XY : Matrix (Fin p) (Fin m) ℝ × Matrix (Fin q) (Fin m) ℝ ↦
      XY.2 * (1 - orthProjMat XY.1) * XY.2ᵀ :=
    TauCeti.measurable_matrix_mul.comp
      ((TauCeti.measurable_matrix_mul.comp (measurable_snd.prodMk hQ)).prodMk
        (measurable_matrix_transpose.comp measurable_snd))
  exact h₁.prodMk h₂

/-- **Unconditional joint Cochran factorization** (`LSD_blockCov.tex` line 272): for `p ≤ m` and
`(X, Y) ~ matrixNormalMeasure 0 1 1 ×ˢ matrixNormalMeasure 0 1 1`, the joint law of
`(Y * orthProjMat X * Yᵀ, Y * (1 - orthProjMat X) * Yᵀ)` coincides with the joint law of
`(U * Uᵀ, V * Vᵀ)` for independent standard matrix-normal matrices `U` (`q × p`) and
`V` (`q × (m - p)`). -/
theorem map_orthProjMat_gram_prod_matrixNormal {p q m : ℕ} (hp : p ≤ m) :
    ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin m) ℝ) 1 1).prod
        (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin m) ℝ) 1 1)).map
      (fun XY ↦ (XY.2 * orthProjMat XY.1 * XY.2ᵀ,
        XY.2 * (1 - orthProjMat XY.1) * XY.2ᵀ)) =
      ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin p) ℝ) 1 1).prod
        (TauCeti.Probability.matrixNormalMeasure
          (0 : Matrix (Fin q) (Fin (m - p)) ℝ) 1 1)).map
        (fun UV ↦ (UV.1 * UV.1ᵀ, UV.2 * UV.2ᵀ)) := by
  let μX := TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin p) (Fin m) ℝ) 1 1
  let μY := TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin m) ℝ) 1 1
  let Φ : Matrix (Fin p) (Fin m) ℝ × Matrix (Fin q) (Fin m) ℝ →
      Matrix (Fin q) (Fin q) ℝ × Matrix (Fin q) (Fin q) ℝ :=
    fun XY ↦ (XY.2 * orthProjMat XY.1 * XY.2ᵀ, XY.2 * (1 - orthProjMat XY.1) * XY.2ᵀ)
  let rhs :=
    ((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin p) ℝ) 1 1).prod
      (TauCeti.Probability.matrixNormalMeasure
        (0 : Matrix (Fin q) (Fin (m - p)) ℝ) 1 1)).map
      (fun UV ↦ (UV.1 * UV.1ᵀ, UV.2 * UV.2ᵀ))
  ext s hs
  rw [Measure.map_apply measurable_orthProjMat_gram_pair hs,
    Measure.prod_apply (measurable_orthProjMat_gram_pair hs)]
  have hae : ∀ᵐ X ∂μX, μY (Prod.mk X ⁻¹' (Φ ⁻¹' s)) = rhs s := by
    filter_upwards [ae_posDef_mul_transpose_of_matrixNormal hp] with X hX
    have hsec_meas : Measurable (Φ ∘ Prod.mk X) :=
      measurable_orthProjMat_gram_pair.comp (measurable_const.prodMk measurable_id)
    rw [← Set.preimage_comp, ← Measure.map_apply hsec_meas hs]
    exact congrArg (fun ν ↦ ν s) (map_orthProjMat_gram_matrixNormal_of_posDef hp hX)
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- Transfer of Cochran's joint Wishart factorization to finite submatrices extracted from any
probability space carrying `IsTwoIndepStandardGaussianArrays P X Y` (`p ≤ m`). -/
theorem hasLaw_orthProjMat_gram_upperLeftSubmatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℕ → ℕ → ℝ}
    (hXY : IsTwoIndepStandardGaussianArrays P X Y) {p q m : ℕ} (hp : p ≤ m) :
    HasLaw
      (fun ω ↦
        (upperLeftSubmatrix (Y ω) q m * orthProjMat (upperLeftSubmatrix (X ω) p m) *
          (upperLeftSubmatrix (Y ω) q m)ᵀ,
         upperLeftSubmatrix (Y ω) q m * (1 - orthProjMat (upperLeftSubmatrix (X ω) p m)) *
          (upperLeftSubmatrix (Y ω) q m)ᵀ))
      (((TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin q) (Fin p) ℝ) 1 1).prod
        (TauCeti.Probability.matrixNormalMeasure
          (0 : Matrix (Fin q) (Fin (m - p)) ℝ) 1 1)).map
        (fun UV ↦ (UV.1 * UV.1ᵀ, UV.2 * UV.2ᵀ))) P :=
  (HasLaw.mk measurable_orthProjMat_gram_pair.aemeasurable
    (map_orthProjMat_gram_prod_matrixNormal hp)).fun_comp (hasLaw_upperLeftSubmatrix_pair hXY p q m)

/-! ### Part 5: Sample-mean centering Wishart identity (`LSD_blockCov.tex` line 116) -/

/-- Explicit `n × n` Helmert orthogonal matrix: row `0` is constant `(√n)⁻¹`, and row `i ≥ 1` has
`(√(i(i+1)))⁻¹` in columns `j < i`, `-i (√(i(i+1)))⁻¹` in column `i`, and `0` in columns
`j > i`. -/
def helmertMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then
      (Real.sqrt (n : ℝ))⁻¹
    else
      let c := (Real.sqrt ((i.1 : ℝ) * ((i.1 : ℝ) + 1)))⁻¹
      if j.1 < i.1 then c
      else if j.1 = i.1 then -(i.1 : ℝ) * c
      else 0

/-- Definitional entry formula of `helmertMatrix`. -/
theorem helmertMatrix_apply (n : ℕ) (i j : Fin n) :
    helmertMatrix n i j =
      if i.1 = 0 then
        (Real.sqrt (n : ℝ))⁻¹
      else
        let c := (Real.sqrt ((i.1 : ℝ) * ((i.1 : ℝ) + 1)))⁻¹
        if j.1 < i.1 then c
        else if j.1 = i.1 then -(i.1 : ℝ) * c
        else 0 := by rfl

private def finPrefixSet {n : ℕ} (k : ℕ) (hk : k ≤ n) : Finset (Fin n) :=
  Finset.univ.map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩

private theorem mem_finPrefixSet_iff {n k : ℕ} (hk : k ≤ n) (j : Fin n) :
    j ∈ finPrefixSet k hk ↔ j.1 < k := by
  simp only [finPrefixSet, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
  exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩⟩

private theorem sum_apply_helmertMatrix_row {n : ℕ} (i : Fin n) (hi : i.1 ≠ 0)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ j : Fin n, f (helmertMatrix n i j) =
      f (-(i.1 : ℝ) * (Real.sqrt ((i.1 : ℝ) * ((i.1 : ℝ) + 1)))⁻¹) +
        (i.1 : ℝ) * f ((Real.sqrt ((i.1 : ℝ) * ((i.1 : ℝ) + 1)))⁻¹) := by
  set c : ℝ := (Real.sqrt ((i.1 : ℝ) * ((i.1 : ℝ) + 1)))⁻¹
  have hnot_mem : i ∉ finPrefixSet i.1 i.2.le := by
    rw [mem_finPrefixSet_iff]; exact lt_irrefl i.1
  rw [← Finset.sum_subset (Finset.subset_univ (insert i (finPrefixSet i.1 i.2.le)))]
  · rw [Finset.sum_insert hnot_mem]
    have hdiag : helmertMatrix n i i = -(i.1 : ℝ) * c := by simp [helmertMatrix_apply, hi, c]
    have hpref : ∑ j ∈ finPrefixSet i.1 i.2.le, f (helmertMatrix n i j) = (i.1 : ℝ) * f c := by
      have hcongr : ∀ j ∈ finPrefixSet i.1 i.2.le, f (helmertMatrix n i j) = f c := by
        intro j hj
        have hjlt : j.1 < i.1 := (mem_finPrefixSet_iff i.2.le j).mp hj
        simp [helmertMatrix_apply, hi, hjlt, c]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, finPrefixSet, Finset.card_map,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hdiag, hpref]
  · intro j _ hj
    simp only [Finset.mem_insert, mem_finPrefixSet_iff, not_or, not_lt] at hj
    have hgt : i.1 < j.1 := lt_of_le_of_ne hj.2 (fun h ↦ hj.1 (Fin.ext h.symm))
    simp [helmertMatrix_apply, hi, not_lt.mpr hj.2, hgt.ne', hf0]

private theorem sum_helmertMatrix_row_of_ne_zero {n : ℕ} (i : Fin n) (hi : i.1 ≠ 0) :
    ∑ j : Fin n, helmertMatrix n i j = 0 := by
  rw [sum_apply_helmertMatrix_row i hi (fun x ↦ x) rfl]
  ring

private theorem sum_helmertMatrix_row_sq_of_ne_zero {n : ℕ} (i : Fin n) (hi : i.1 ≠ 0) :
    ∑ j : Fin n, helmertMatrix n i j * helmertMatrix n i j = 1 := by
  rw [sum_apply_helmertMatrix_row i hi (fun x ↦ x * x) (mul_zero 0)]
  set c : ℝ := (Real.sqrt ((i.1 : ℝ) * ((i.1 : ℝ) + 1)))⁻¹
  have hipos : 0 < (i.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)
  have hprod_pos : 0 < (i.1 : ℝ) * ((i.1 : ℝ) + 1) := by positivity
  have hc2 : c * c = ((i.1 : ℝ) * ((i.1 : ℝ) + 1))⁻¹ := by
    dsimp only [c]; rw [← mul_inv, Real.mul_self_sqrt hprod_pos.le]
  calc
    (-(i.1 : ℝ) * c) * (-(i.1 : ℝ) * c) + (i.1 : ℝ) * (c * c)
        = ((i.1 : ℝ) * ((i.1 : ℝ) + 1)) * (c * c) := by ring
    _ = 1 := by rw [hc2, mul_inv_cancel₀ hprod_pos.ne']

private theorem sum_helmertMatrix_mul_of_lt {n : ℕ} {i₁ i₂ : Fin n}
    (hi₁ : i₁.1 ≠ 0) (hlt : i₁.1 < i₂.1) :
    ∑ j : Fin n, helmertMatrix n i₁ j * helmertMatrix n i₂ j = 0 := by
  have hi₂ : i₂.1 ≠ 0 := by omega
  set c₂ : ℝ := (Real.sqrt ((i₂.1 : ℝ) * ((i₂.1 : ℝ) + 1)))⁻¹
  have hterm : ∀ j : Fin n,
      helmertMatrix n i₁ j * helmertMatrix n i₂ j = helmertMatrix n i₁ j * c₂ := by
    intro j
    by_cases hj : j.1 ≤ i₁.1
    · simp [helmertMatrix_apply, hi₂, lt_of_le_of_lt hj hlt, c₂]
    · have hgt : i₁.1 < j.1 := not_le.mp hj
      simp [helmertMatrix_apply, hi₁, not_lt.mpr hgt.le, hgt.ne']
  simp_rw [hterm, ← Finset.sum_mul, sum_helmertMatrix_row_of_ne_zero i₁ hi₁, zero_mul]

/-- The `n × n` Helmert matrix has orthonormal rows: `helmertMatrix n * (helmertMatrix n)ᵀ = 1`. -/
theorem helmertMatrix_mul_transpose (n : ℕ) :
    helmertMatrix n * (helmertMatrix n)ᵀ = 1 := by
  ext i₁ i₂
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  by_cases h₁ : i₁.1 = 0
  · by_cases h₂ : i₂.1 = 0
    · obtain rfl : i₁ = i₂ := Fin.ext (h₁.trans h₂.symm)
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i₁.2)
      simp only [helmertMatrix_apply, h₁, ↓reduceIte, Matrix.one_apply_eq, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_inv,
        Real.mul_self_sqrt hn_pos.le]
      exact mul_inv_cancel₀ hn_pos.ne'
    · rw [Matrix.one_apply_ne (by rintro rfl; exact h₂ h₁)]
      have hconst : ∀ j : Fin n,
          helmertMatrix n i₁ j * helmertMatrix n i₂ j =
            (Real.sqrt (n : ℝ))⁻¹ * helmertMatrix n i₂ j :=
        fun j ↦ by simp [helmertMatrix_apply, h₁]
      simp_rw [hconst, ← Finset.mul_sum, sum_helmertMatrix_row_of_ne_zero i₂ h₂, mul_zero]
  · by_cases h₂ : i₂.1 = 0
    · rw [Matrix.one_apply_ne (by rintro rfl; exact h₁ h₂)]
      have hconst : ∀ j : Fin n,
          helmertMatrix n i₁ j * helmertMatrix n i₂ j =
            helmertMatrix n i₁ j * (Real.sqrt (n : ℝ))⁻¹ :=
        fun j ↦ by simp [helmertMatrix_apply, h₂]
      simp_rw [hconst, ← Finset.sum_mul, sum_helmertMatrix_row_of_ne_zero i₁ h₁, zero_mul]
    · rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
      · rw [Matrix.one_apply_ne (fun h ↦ hlt.ne (congrArg Fin.val h))]
        exact sum_helmertMatrix_mul_of_lt h₁ hlt
      · obtain rfl : i₁ = i₂ := Fin.ext heq
        rw [Matrix.one_apply_eq]
        exact sum_helmertMatrix_row_sq_of_ne_zero i₁ h₁
      · rw [Matrix.one_apply_ne (fun h ↦ hgt.ne' (congrArg Fin.val h)),
          show ∑ j : Fin n, helmertMatrix n i₁ j * helmertMatrix n i₂ j =
            ∑ j : Fin n, helmertMatrix n i₂ j * helmertMatrix n i₁ j from
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
        exact sum_helmertMatrix_mul_of_lt h₂ hgt

/-- The `n × n` Helmert matrix has orthonormal columns:
`(helmertMatrix n)ᵀ * helmertMatrix n = 1`. -/
theorem transpose_helmertMatrix_mul (n : ℕ) :
    (helmertMatrix n)ᵀ * helmertMatrix n = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mp (helmertMatrix_mul_transpose n)

private def helmertTail (n : ℕ) (hn : 1 ≤ n) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  (helmertMatrix n).submatrix (fun r : Fin (n - 1) ↦ ⟨r.1 + 1, by omega⟩) id

private theorem helmertTail_mul_transpose {n : ℕ} (hn : 1 ≤ n) :
    helmertTail n hn * (helmertTail n hn)ᵀ = 1 := by
  ext r s
  have h := congrFun (congrFun (helmertMatrix_mul_transpose n)
    ⟨r.1 + 1, by omega⟩) ⟨s.1 + 1, by omega⟩
  simpa [helmertTail, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using h

private theorem transpose_helmertTail_mul {n : ℕ} (hn : 1 ≤ n) (j k : Fin n) :
    ((helmertTail n hn)ᵀ * helmertTail n hn) j k =
      (1 : Matrix (Fin n) (Fin n) ℝ) j k - (n : ℝ)⁻¹ := by
  have hcol := congrFun (congrFun (transpose_helmertMatrix_mul n) j) k
  rw [Matrix.mul_apply, ← (finSplitEquiv hn).sum_comp] at hcol
  simp only [Fintype.sum_sum_type, Fin.sum_univ_one] at hcol
  have h0 : finSplitEquiv hn (Sum.inl 0) = ⟨0, hn⟩ := by ext; simp [finSplitEquiv]
  have hr : ∀ r : Fin (n - 1), finSplitEquiv hn (Sum.inr r) = ⟨r.1 + 1, by omega⟩ := by
    intro r; ext; simp [finSplitEquiv, Nat.add_comm]
  simp only [Matrix.transpose_apply, h0, hr] at hcol
  have hrow0 : helmertMatrix n ⟨0, hn⟩ j * helmertMatrix n ⟨0, hn⟩ k = (n : ℝ)⁻¹ := by
    simp [helmertMatrix_apply, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have htail :
      ∑ x : Fin (n - 1), helmertMatrix n ⟨x.1 + 1, by omega⟩ j *
          helmertMatrix n ⟨x.1 + 1, by omega⟩ k =
        ((helmertTail n hn)ᵀ * helmertTail n hn) j k := by
    simp [helmertTail, Matrix.mul_apply]
  rw [hrow0, htail] at hcol
  linarith

private theorem wishartGram_centered_zero_eq_helmertTail_gram {d n : ℕ} (hn : 1 ≤ n)
    (Z₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.wishartGram (fun k ↦ Z₀ k - (n : ℝ)⁻¹ • ∑ j : Fin n, Z₀ j) =
      matrixSelfAdjointGram (sampleColsMatrix Z₀ * (helmertTail n hn)ᵀ) := by
  refine Subtype.ext ?_
  rw [← sampleColsMatrix_mul_transpose_eq_coe_wishartGram, coe_matrixSelfAdjointGram]
  set M₀ : Matrix (Fin d) (Fin n) ℝ := sampleColsMatrix Z₀
  set C : Matrix (Fin n) (Fin n) ℝ := (helmertTail n hn)ᵀ * helmertTail n hn
  have hcol : sampleColsMatrix (fun k ↦ Z₀ k - (n : ℝ)⁻¹ • ∑ j : Fin n, Z₀ j) = M₀ * C := by
    ext i k
    rw [Matrix.mul_apply]
    have hsum_sub :
        ∑ j : Fin n, M₀ i j * C j k =
          (∑ j : Fin n, M₀ i j * (1 : Matrix (Fin n) (Fin n) ℝ) j k) -
            (∑ j : Fin n, M₀ i j) * (n : ℝ)⁻¹ := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [C]
      rw [transpose_helmertTail_mul hn, mul_sub]
    rw [hsum_sub]
    have hone : ∑ j : Fin n, M₀ i j * (1 : Matrix (Fin n) (Fin n) ℝ) j k = M₀ i k := by
      simp [Matrix.one_apply]
    rw [hone]
    simp [M₀, sampleColsMatrix, mul_comm (n : ℝ)⁻¹]
  have hCCt : C * Cᵀ = C := by
    calc
      C * Cᵀ = (helmertTail n hn)ᵀ * (helmertTail n hn * (helmertTail n hn)ᵀ) *
            helmertTail n hn := by
          simp only [C, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = C := by rw [helmertTail_mul_transpose hn, Matrix.mul_one]
  rw [hcol]
  calc
    (M₀ * C) * (M₀ * C)ᵀ = M₀ * (C * Cᵀ) * M₀ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = M₀ * C * M₀ᵀ := by rw [hCCt]
    _ = (M₀ * (helmertTail n hn)ᵀ) * (M₀ * (helmertTail n hn)ᵀ)ᵀ := by
      simp only [C, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private theorem wishartGram_centered_eq_helmertTail_gram {d n : ℕ} (hn : 1 ≤ n)
    (μ : EuclideanSpace ℝ (Fin d)) (Z : Fin n → EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.wishartGram (fun k ↦ Z k - (n : ℝ)⁻¹ • ∑ j : Fin n, Z j) =
      matrixSelfAdjointGram
        (sampleColsMatrix (fun k ↦ Z k - μ) * (helmertTail n hn)ᵀ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hshift :
      (fun k : Fin n ↦ Z k - (n : ℝ)⁻¹ • ∑ j : Fin n, Z j) =
        fun k : Fin n ↦ (Z k - μ) - (n : ℝ)⁻¹ • ∑ j : Fin n, (Z j - μ) := by
    funext k; ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_sub, inv_mul_cancel_left₀ hn_ne]
    ring
  rw [hshift, wishartGram_centered_zero_eq_helmertTail_gram hn]

/-- **Sample-mean centering Wishart identity** (`LSD_blockCov.tex` line 116): for `n ≥ 1`, positive
semidefinite covariance `S : Matrix (Fin d) (Fin d) ℝ`, mean `μ : EuclideanSpace ℝ (Fin d)`, and
`n` independent `multivariateGaussian μ S` random vectors
`Z : Fin n → Ω → EuclideanSpace ℝ (Fin d)`, the centered scatter matrix
`∑ k, (Z k - Z̄) (Z k - Z̄)ᵀ` has law `wishartGramMeasure (n - 1) S`. -/
theorem hasLaw_centered_sample_scatter_wishart {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d n : ℕ} (hn : 1 ≤ n) {μ : EuclideanSpace ℝ (Fin d)}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {Z : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : ∀ k, HasLaw (Z k) (multivariateGaussian μ S) P)
    (hindep : iIndepFun Z P) :
    HasLaw
      (fun ω ↦ TauCeti.Probability.wishartGram
        (fun k ↦ Z k ω - (n : ℝ)⁻¹ • ∑ j : Fin n, Z j ω))
      (TauCeti.Probability.wishartGramMeasure (n - 1) S) P := by
  let shift : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ x - μ
  have hshift_meas : Measurable shift := by fun_prop
  have hmap_shift : (multivariateGaussian μ S).map shift = multivariateGaussian 0 S := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian μ hS
      (1 : Matrix (Fin d) (Fin d) ℝ) (-μ)
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
        (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x + -μ) = shift := by
      funext x; simp [shift, sub_eq_add_neg]
    rw [hfun] at h
    simpa using h
  have hZ₀ : ∀ k : Fin n, HasLaw (fun ω ↦ shift (Z k ω)) (multivariateGaussian 0 S) P :=
    fun k ↦ (HasLaw.mk hshift_meas.aemeasurable hmap_shift).fun_comp (hZ k)
  have hindep₀ : iIndepFun (fun k ω ↦ shift (Z k ω)) P :=
    hindep.comp (fun _ ↦ shift) (fun _ ↦ hshift_meas)
  have hpi₀ : HasLaw (fun ω k ↦ shift (Z k ω))
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S) P :=
    hindep₀.hasLaw_pi hZ₀
  let projMap : (Fin n → EuclideanSpace ℝ (Fin d)) →
      selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    fun X ↦ matrixSelfAdjointGram (sampleColsMatrix X * (helmertTail n hn)ᵀ)
  have hmul_tail_meas :
      Measurable fun M : Matrix (Fin d) (Fin n) ℝ ↦ M * (helmertTail n hn)ᵀ :=
    TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk measurable_const)
  have hproj_meas : Measurable projMap :=
    measurable_matrixSelfAdjointGram.comp (hmul_tail_meas.comp measurable_sampleColsMatrix)
  have hproj_law :
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S).map projMap =
        TauCeti.Probability.wishartGramMeasure (n - 1) S := by
    have hmul_law :
        (TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin d) (Fin n) ℝ) S 1).map
            (fun M ↦ M * (helmertTail n hn)ᵀ) =
          TauCeti.Probability.matrixNormalMeasure (0 : Matrix (Fin d) (Fin (n - 1)) ℝ) S 1 := by
      simpa [helmertTail_mul_transpose hn] using
        TauCeti.Probability.map_mul_mul_add_matrixNormalMeasure
          (0 : Matrix (Fin d) (Fin n) ℝ) hS Matrix.PosSemidef.one
          (1 : Matrix (Fin d) (Fin d) ℝ) (helmertTail n hn)ᵀ 0
    change (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S).map
        ((matrixSelfAdjointGram ∘ fun M ↦ M * (helmertTail n hn)ᵀ) ∘ sampleColsMatrix) = _
    rw [← Measure.map_map (measurable_matrixSelfAdjointGram.comp hmul_tail_meas)
        measurable_sampleColsMatrix,
      map_sampleColsMatrix_pi_multivariateGaussian hS,
      ← Measure.map_map measurable_matrixSelfAdjointGram hmul_tail_meas,
      hmul_law, map_gram_matrixNormalMeasure_eq_wishartGramMeasure hS]
  have hlaw := (HasLaw.mk hproj_meas.aemeasurable hproj_law).fun_comp hpi₀
  convert hlaw using 1
  funext ω
  exact wishartGram_centered_eq_helmertTail_gram hn μ (fun k ↦ Z k ω)

end Papers.arxiv_2201_07621

end
