module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frame, Aaron Towne, "Space-time POD
   and the Hankel matrix", arXiv:2206.08995 (arXiv:2206.08995v1),
   https://arxiv.org/abs/2206.08995. Original paper copyright (c) 2022 Peter Frame, Aaron Towne,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Core Definitions for Space-Time POD and the Hankel Matrix

Shared discrete and continuous definitions and foundational algebraic/positivity lemmas for
proper orthogonal decomposition (POD), spectral POD (SPOD), space-time POD, block Hankel and
spaced-column data matrices, short-time constant-correlation block matrices, and ergodic
block-Toeplitz sample correlation matrices, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_08995.sampleCorrelation`, `weightedDataMatrix`, `weightedSymmCorrelation`:
  discrete sample correlation `m⁻¹ • (Q * Qᴴ)`, weighted data matrix, and symmetrized weighted
  correlation matrix.
* `Papers.arxiv_2206_08995.weightedInner`, `weightedNormSq`, `discretePODEnergy`,
  `discretePODEnergySum`: discrete `W`-weighted inner product, squared norm, single-mode Rayleigh
  energy functional, and cumulative `k`-mode energy sum.
* `Papers.arxiv_2206_08995.scalarHankel`, `blockHankel`, `spacedDataMatrix`,
  `constTimeBlockMatrix`, `constTimeEmbed`: scalar/block Hankel matrices, spaced-column data
  matrices, and constant-in-time block matrices/embeddings.
* `Papers.arxiv_2206_08995.toeplitzLagBlock`, `ergodicToeplitzCorrelation`: lag-averaged spatial
  correlation blocks and the symmetric block-Toeplitz correlation matrix built via
  `Matrix.blockToeplitz`.
* `Papers.arxiv_2206_08995.contWeightedInner`, `contWeightedNormSq`, `contPODEnergy`,
  `correlationKernel`, `correlationIntegralOp`, `angularFourier`, `crossSpectralDensity`:
  continuous weighted inner products, Rayleigh energy functionals, correlation kernels/integral
  operators, angular-frequency Fourier transforms, and cross-spectral density kernels.

## Source correspondence

Formalizes the core carriers of Peter Frame and Aaron Towne, "Space-time POD and the Hankel
matrix" (`arXiv:2206.08995v1`), Sections 2–7 and 8.5.

## Formalization Notes

* In `discretePODEnergy` and `contPODEnergy`, the denominator uses the squared `W`-norm rather
  than the unsquared norm so that the Rayleigh quotient is scale-invariant and bounded above
  (see `README.md#formalization-notes`, Item 1).
* In `toeplitzLagBlock`, a time series of length `m + d - 1` yields `m + d - 1 - lag` valid
  ordered pairs at lag `lag < d` rather than `m + d - lag` (see `README.md#formalization-notes`,
  Item 3).
-/

public section

noncomputable section

open MeasureTheory
open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2206_08995

section SampleCorrelation

variable {𝕜 ι : Type*} [RCLike 𝕜]

/-- The discrete sample correlation matrix `m⁻¹ • (Q * Qᴴ)` associated to a data matrix `Q`
with `m` snapshot or trajectory columns. -/
def sampleCorrelation {m : ℕ} (Q : Matrix ι (Fin m) 𝕜) : Matrix ι ι 𝕜 :=
  ((m : 𝕜)⁻¹) • (Q * Qᴴ)

theorem sampleCorrelation_def {m : ℕ} (Q : Matrix ι (Fin m) 𝕜) :
    sampleCorrelation Q = ((m : 𝕜)⁻¹) • (Q * Qᴴ) := by
  rfl

@[simp]
theorem sampleCorrelation_apply {m : ℕ} (Q : Matrix ι (Fin m) 𝕜) (i j : ι) :
    sampleCorrelation Q i j = (m : 𝕜)⁻¹ * ∑ k : Fin m, Q i k * star (Q j k) := by
  simp [sampleCorrelation_def, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The sample correlation matrix is Hermitian. -/
theorem isHermitian_sampleCorrelation {m : ℕ} (Q : Matrix ι (Fin m) 𝕜) :
    (sampleCorrelation Q).IsHermitian := by
  rw [sampleCorrelation_def]
  have hS : IsSelfAdjoint ((m : 𝕜)⁻¹) := by simp
  exact hS.smul (Matrix.isHermitian_mul_conjTranspose_self Q)

/-- The sample correlation matrix is positive semidefinite. -/
theorem posSemidef_sampleCorrelation [Finite ι] {m : ℕ} (Q : Matrix ι (Fin m) 𝕜) :
    (sampleCorrelation Q).PosSemidef := by
  rw [sampleCorrelation_def]
  have hsmul : ((m : 𝕜)⁻¹) • (Q * Qᴴ) = (m : ℝ)⁻¹ • (Q * Qᴴ) := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    congr 1
    push_cast
    rfl
  rw [hsmul]
  exact (Matrix.posSemidef_self_mul_conjTranspose Q).smul (inv_nonneg.mpr (Nat.cast_nonneg m))

end SampleCorrelation

section WeightedMatrices

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The weighted data matrix `(√m)⁻¹ • (CFC.sqrt W * Q)` whose singular value decomposition
yields discrete `W`-weighted POD modes and energies. -/
def weightedDataMatrix {m : ℕ} (W : Matrix ι ι 𝕜) (Q : Matrix ι (Fin m) 𝕜) :
    Matrix ι (Fin m) 𝕜 :=
  ((Real.sqrt m : 𝕜)⁻¹) • (CFC.sqrt W * Q)

theorem weightedDataMatrix_def {m : ℕ} (W : Matrix ι ι 𝕜) (Q : Matrix ι (Fin m) 𝕜) :
    weightedDataMatrix W Q = ((Real.sqrt m : 𝕜)⁻¹) • (CFC.sqrt W * Q) := by
  rfl

@[simp]
theorem weightedDataMatrix_apply {m : ℕ} (W : Matrix ι ι 𝕜) (Q : Matrix ι (Fin m) 𝕜)
    (i : ι) (j : Fin m) :
    weightedDataMatrix W Q i j = (Real.sqrt m : 𝕜)⁻¹ * (CFC.sqrt W * Q) i j := by
  rfl

/-- When `W = 1`, the weighted data matrix reduces to `(√m)⁻¹ • Q`. -/
@[simp]
theorem weightedDataMatrix_one {m : ℕ} (Q : Matrix ι (Fin m) 𝕜) :
    weightedDataMatrix (1 : Matrix ι ι 𝕜) Q = ((Real.sqrt m : 𝕜)⁻¹) • Q := by
  rw [weightedDataMatrix_def, CFC.sqrt_one, Matrix.one_mul]

/-- The symmetrized weighted correlation matrix
`CFC.sqrt W * sampleCorrelation Q * CFC.sqrt W`. -/
def weightedSymmCorrelation {m : ℕ} (W : Matrix ι ι 𝕜) (Q : Matrix ι (Fin m) 𝕜) :
    Matrix ι ι 𝕜 :=
  CFC.sqrt W * sampleCorrelation Q * CFC.sqrt W

theorem weightedSymmCorrelation_def {m : ℕ} (W : Matrix ι ι 𝕜) (Q : Matrix ι (Fin m) 𝕜) :
    weightedSymmCorrelation W Q = CFC.sqrt W * sampleCorrelation Q * CFC.sqrt W := by
  rfl

@[simp]
theorem weightedSymmCorrelation_apply {m : ℕ} (W : Matrix ι ι 𝕜) (Q : Matrix ι (Fin m) 𝕜)
    (i j : ι) :
    weightedSymmCorrelation W Q i j = (CFC.sqrt W * sampleCorrelation Q * CFC.sqrt W) i j := by
  rfl

/-- Multiplying the weighted data matrix by its conjugate transpose gives the symmetrized
weighted correlation matrix when `0 < m`. -/
theorem weightedDataMatrix_mul_conjTranspose {m : ℕ} (hm : 0 < m)
    (W : Matrix ι ι 𝕜) (Q : Matrix ι (Fin m) 𝕜) :
    weightedDataMatrix W Q * (weightedDataMatrix W Q)ᴴ = weightedSymmCorrelation W Q := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_sq : (Real.sqrt m : 𝕜)⁻¹ * (Real.sqrt m : 𝕜)⁻¹ = (m : 𝕜)⁻¹ := by
    rw [← mul_inv, ← RCLike.ofReal_mul, Real.mul_self_sqrt hm_pos.le, RCLike.ofReal_natCast]
  have hS : (CFC.sqrt W)ᴴ = CFC.sqrt W :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg W)).isHermitian.eq
  rw [weightedDataMatrix_def, weightedSymmCorrelation_def, sampleCorrelation_def]
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hstar : star ((Real.sqrt m : 𝕜)⁻¹) = (Real.sqrt m : 𝕜)⁻¹ := by simp
  rw [hstar, hsqrt_sq, Matrix.conjTranspose_mul, hS, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc Q Qᴴ (CFC.sqrt W), Matrix.smul_mul, Matrix.mul_smul]

/-- The symmetrized weighted correlation matrix is Hermitian. -/
theorem isHermitian_weightedSymmCorrelation {m : ℕ}
    (W : Matrix ι ι 𝕜) (Q : Matrix ι (Fin m) 𝕜) :
    (weightedSymmCorrelation W Q).IsHermitian := by
  rw [weightedSymmCorrelation_def]
  have hS : (CFC.sqrt W)ᴴ = CFC.sqrt W :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg W)).isHermitian.eq
  simpa only [hS] using
    Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt W) (isHermitian_sampleCorrelation Q)

/-- The symmetrized weighted correlation matrix is positive semidefinite. -/
theorem posSemidef_weightedSymmCorrelation {m : ℕ}
    (W : Matrix ι ι 𝕜) (Q : Matrix ι (Fin m) 𝕜) :
    (weightedSymmCorrelation W Q).PosSemidef := by
  rw [weightedSymmCorrelation_def]
  have hS : (CFC.sqrt W)ᴴ = CFC.sqrt W :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg W)).isHermitian.eq
  simpa only [hS] using
    (posSemidef_sampleCorrelation Q).conjTranspose_mul_mul_same (CFC.sqrt W)

end WeightedMatrices

section DiscreteWeightedInner

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- The discrete `W`-weighted inner product `star v ⬝ᵥ (W *ᵥ u)` (linear in the first argument
`u` and conjugate-linear in the second argument `v`). -/
def weightedInner (W : Matrix ι ι 𝕜) (u v : ι → 𝕜) : 𝕜 :=
  star v ⬝ᵥ (W *ᵥ u)

theorem weightedInner_def (W : Matrix ι ι 𝕜) (u v : ι → 𝕜) :
    weightedInner W u v = star v ⬝ᵥ (W *ᵥ u) := by
  rfl

@[simp]
theorem weightedInner_apply (W : Matrix ι ι 𝕜) (u v : ι → 𝕜) :
    weightedInner W u v = ∑ i, star (v i) * (W *ᵥ u) i := by
  rfl

theorem weightedInner_zero_left (W : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    weightedInner W 0 v = 0 := by
  rw [weightedInner_def]
  simp

theorem weightedInner_zero_right (W : Matrix ι ι 𝕜) (u : ι → 𝕜) :
    weightedInner W u 0 = 0 := by
  rw [weightedInner_def]
  simp

theorem weightedInner_add_left (W : Matrix ι ι 𝕜) (u₁ u₂ v : ι → 𝕜) :
    weightedInner W (u₁ + u₂) v = weightedInner W u₁ v + weightedInner W u₂ v := by
  rw [weightedInner_def, weightedInner_def, weightedInner_def, Matrix.mulVec_add, dotProduct_add]

theorem weightedInner_add_right (W : Matrix ι ι 𝕜) (u v₁ v₂ : ι → 𝕜) :
    weightedInner W u (v₁ + v₂) = weightedInner W u v₁ + weightedInner W u v₂ := by
  rw [weightedInner_def, weightedInner_def, weightedInner_def, star_add, add_dotProduct]

theorem weightedInner_smul_left (W : Matrix ι ι 𝕜) (c : 𝕜) (u v : ι → 𝕜) :
    weightedInner W (c • u) v = c * weightedInner W u v := by
  rw [weightedInner_def, weightedInner_def, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem weightedInner_smul_right (W : Matrix ι ι 𝕜) (c : 𝕜) (u v : ι → 𝕜) :
    weightedInner W u (c • v) = star c * weightedInner W u v := by
  rw [weightedInner_def, weightedInner_def, star_smul, smul_dotProduct, smul_eq_mul]

/-- Conjugate symmetry of `weightedInner W` when `W` is Hermitian. -/
theorem weightedInner_conj_symm {W : Matrix ι ι 𝕜} (hW : W.IsHermitian) (u v : ι → 𝕜) :
    star (weightedInner W u v) = weightedInner W v u := by
  simp only [weightedInner_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', star_star,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : star (W i j) = W j i := by simpa using hW.apply j i
  rw [hij]
  ring

/-- The squared `W`-norm `RCLike.re (weightedInner W u u)`. -/
def weightedNormSq (W : Matrix ι ι 𝕜) (u : ι → 𝕜) : ℝ :=
  RCLike.re (weightedInner W u u)

theorem weightedNormSq_def (W : Matrix ι ι 𝕜) (u : ι → 𝕜) :
    weightedNormSq W u = RCLike.re (weightedInner W u u) := by
  rfl

@[simp]
theorem weightedNormSq_zero (W : Matrix ι ι 𝕜) :
    weightedNormSq W 0 = 0 := by
  simp [weightedNormSq_def]

theorem weightedNormSq_smul (W : Matrix ι ι 𝕜) (c : 𝕜) (u : ι → 𝕜) :
    weightedNormSq W (c • u) = ‖c‖ ^ 2 * weightedNormSq W u := by
  rw [weightedNormSq_def, weightedInner_smul_left, weightedInner_smul_right, ← mul_assoc,
    mul_comm c (star c), RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
    RCLike.re_ofReal_mul, weightedNormSq_def]

/-- For positive-definite `W`, every nonzero vector has strictly positive squared `W`-norm. -/
theorem weightedNormSq_pos_of_ne_zero {W : Matrix ι ι 𝕜} (hW : W.PosDef) {u : ι → 𝕜}
    (hu : u ≠ 0) :
    0 < weightedNormSq W u :=
  hW.re_dotProduct_pos hu

/-- For positive-semidefinite `W`, the squared `W`-norm is nonnegative. -/
theorem weightedNormSq_nonneg {W : Matrix ι ι 𝕜} (hW : W.PosSemidef) (u : ι → 𝕜) :
    0 ≤ weightedNormSq W u :=
  hW.re_dotProduct_nonneg u

/-- The discrete POD Rayleigh energy functional: normalized sample-mean squared `W`-projection
of the columns of `Q` onto `φ`. -/
def discretePODEnergy {m : ℕ} (W : Matrix ι ι 𝕜) (Q : Matrix ι (Fin m) 𝕜) (φ : ι → 𝕜) : ℝ :=
  (weightedNormSq W φ)⁻¹ * ((m : ℝ)⁻¹ * ∑ k : Fin m, ‖weightedInner W (fun i ↦ Q i k) φ‖ ^ 2)

theorem discretePODEnergy_def {m : ℕ} (W : Matrix ι ι 𝕜) (Q : Matrix ι (Fin m) 𝕜)
    (φ : ι → 𝕜) :
    discretePODEnergy W Q φ =
      (weightedNormSq W φ)⁻¹ *
        ((m : ℝ)⁻¹ * ∑ k : Fin m, ‖weightedInner W (fun i ↦ Q i k) φ‖ ^ 2) := by
  rfl

/-- Scale invariance of the discrete POD Rayleigh energy functional for nonzero scalars. -/
theorem discretePODEnergy_smul {m : ℕ} (W : Matrix ι ι 𝕜) (Q : Matrix ι (Fin m) 𝕜)
    {c : 𝕜} (hc : c ≠ 0) (φ : ι → 𝕜) :
    discretePODEnergy W Q (c • φ) = discretePODEnergy W Q φ := by
  have hc_norm : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [discretePODEnergy_def, discretePODEnergy_def, weightedNormSq_smul]
  have hsum : (∑ k : Fin m, ‖weightedInner W (fun i ↦ Q i k) (c • φ)‖ ^ 2) =
      ‖c‖ ^ 2 * ∑ k : Fin m, ‖weightedInner W (fun i ↦ Q i k) φ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [weightedInner_smul_right, norm_mul, norm_star, mul_pow]
  rw [hsum]
  field_simp [hc_norm]

/-- Cumulative discrete POD energy captured by a family of `k` candidate modes. -/
def discretePODEnergySum {m k : ℕ} (W : Matrix ι ι 𝕜) (Q : Matrix ι (Fin m) 𝕜)
    (ψ : Fin k → ι → 𝕜) : ℝ :=
  ∑ i : Fin k, discretePODEnergy W Q (ψ i)

theorem discretePODEnergySum_def {m k : ℕ} (W : Matrix ι ι 𝕜) (Q : Matrix ι (Fin m) 𝕜)
    (ψ : Fin k → ι → 𝕜) :
    discretePODEnergySum W Q ψ = ∑ i : Fin k, discretePODEnergy W Q (ψ i) := by
  rfl

@[simp]
theorem discretePODEnergySum_apply {m k : ℕ} (W : Matrix ι ι 𝕜) (Q : Matrix ι (Fin m) 𝕜)
    (ψ : Fin k → ι → 𝕜) :
    discretePODEnergySum W Q ψ = ∑ i : Fin k, discretePODEnergy W Q (ψ i) := by
  rfl

end DiscreteWeightedInner

section HankelSpacedAndToeplitzDefs

/-- Scalar Hankel matrix of height `d` and width `m` formed from a scalar time series
`g : ℕ → 𝕜`, with `(i, j)` entry `g (i + j)`. -/
def scalarHankel {𝕜 : Type*} (g : ℕ → 𝕜) (d m : ℕ) : Matrix (Fin d) (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ g (i.val + j.val)

theorem scalarHankel_def {𝕜 : Type*} (g : ℕ → 𝕜) (d m : ℕ) :
    scalarHankel g d m = Matrix.of fun i j ↦ g (i.val + j.val) := by
  rfl

@[simp]
theorem scalarHankel_apply {𝕜 : Type*} (g : ℕ → 𝕜) (d m : ℕ) (i : Fin d) (j : Fin m) :
    scalarHankel g d m i j = g (i.val + j.val) := by
  rfl

/-- Block Hankel matrix of height `d` time steps and width `m` columns formed from a
vector-valued time series `q : ℕ → ι → 𝕜`, with entry `((t, x), j)` equal to `q (t + j) x`. -/
def blockHankel {𝕜 ι : Type*} (q : ℕ → ι → 𝕜) (d m : ℕ) : Matrix (Fin d × ι) (Fin m) 𝕜 :=
  Matrix.of fun p j ↦ q (p.1.val + j.val) p.2

theorem blockHankel_def {𝕜 ι : Type*} (q : ℕ → ι → 𝕜) (d m : ℕ) :
    blockHankel q d m = Matrix.of fun p j ↦ q (p.1.val + j.val) p.2 := by
  rfl

@[simp]
theorem blockHankel_apply {𝕜 ι : Type*} (q : ℕ → ι → 𝕜) (d m : ℕ) (p : Fin d × ι)
    (j : Fin m) :
    blockHankel q d m p j = q (p.1.val + j.val) p.2 := by
  rfl

/-- Spaced-column data matrix `Q_UC` with temporal spacing `s` between consecutive columns,
with entry `((t, x), j)` equal to `q (t + s * j) x`. -/
def spacedDataMatrix {𝕜 ι : Type*} (q : ℕ → ι → 𝕜) (d m s : ℕ) :
    Matrix (Fin d × ι) (Fin m) 𝕜 :=
  Matrix.of fun p j ↦ q (p.1.val + s * j.val) p.2

theorem spacedDataMatrix_def {𝕜 ι : Type*} (q : ℕ → ι → 𝕜) (d m s : ℕ) :
    spacedDataMatrix q d m s = Matrix.of fun p j ↦ q (p.1.val + s * j.val) p.2 := by
  rfl

@[simp]
theorem spacedDataMatrix_apply {𝕜 ι : Type*} (q : ℕ → ι → 𝕜) (d m s : ℕ) (p : Fin d × ι)
    (j : Fin m) :
    spacedDataMatrix q d m s p j = q (p.1.val + s * j.val) p.2 := by
  rfl

/-- Spacing `s = 1` recovers the block Hankel matrix. -/
@[simp]
theorem spacedDataMatrix_one_eq_blockHankel {𝕜 ι : Type*} (q : ℕ → ι → 𝕜) (d m : ℕ) :
    spacedDataMatrix q d m 1 = blockHankel q d m := by
  ext p j
  simp

/-- The `d × d` block constant-in-time space-time correlation matrix whose every `(t₁, t₂)`
block equals the spatial correlation matrix `Cx`. -/
def constTimeBlockMatrix {𝕜 ι : Type*} (Cx : Matrix ι ι 𝕜) (d : ℕ) :
    Matrix (Fin d × ι) (Fin d × ι) 𝕜 :=
  Matrix.of fun p q ↦ Cx p.2 q.2

theorem constTimeBlockMatrix_def {𝕜 ι : Type*} (Cx : Matrix ι ι 𝕜) (d : ℕ) :
    constTimeBlockMatrix Cx d = Matrix.of fun p q ↦ Cx p.2 q.2 := by
  rfl

@[simp]
theorem constTimeBlockMatrix_apply {𝕜 ι : Type*} (Cx : Matrix ι ι 𝕜) (d : ℕ)
    (p q : Fin d × ι) :
    constTimeBlockMatrix Cx d p q = Cx p.2 q.2 := by
  rfl

/-- Constant-in-time embedding of a spatial mode `φ : ι → 𝕜` onto `Fin d × ι`. -/
def constTimeEmbed {𝕜 ι : Type*} (d : ℕ) (φ : ι → 𝕜) : Fin d × ι → 𝕜 :=
  fun p ↦ φ p.2

theorem constTimeEmbed_def {𝕜 ι : Type*} (d : ℕ) (φ : ι → 𝕜) :
    constTimeEmbed d φ = fun p ↦ φ p.2 := by
  rfl

@[simp]
theorem constTimeEmbed_apply {𝕜 ι : Type*} (d : ℕ) (φ : ι → 𝕜) (p : Fin d × ι) :
    constTimeEmbed d φ p = φ p.2 := by
  rfl

/-- Sample lag-`lag` spatial correlation block computed from all `m + d - 1 - lag` ordered
snapshot pairs separated by `lag` steps in a length-`(m + d - 1)` time series. -/
def toeplitzLagBlock {𝕜 ι : Type*} [RCLike 𝕜] (q : ℕ → ι → 𝕜) (d m : ℕ) (lag : Fin d) :
    Matrix ι ι 𝕜 :=
  (((m + d - 1 - lag.val : ℕ) : 𝕜)⁻¹) •
    ∑ k : Fin (m + d - 1 - lag.val),
      Matrix.of fun x₁ x₂ ↦ q k.val x₁ * star (q (k.val + lag.val) x₂)

theorem toeplitzLagBlock_def {𝕜 ι : Type*} [RCLike 𝕜] (q : ℕ → ι → 𝕜) (d m : ℕ)
    (lag : Fin d) :
    toeplitzLagBlock q d m lag =
      (((m + d - 1 - lag.val : ℕ) : 𝕜)⁻¹) •
        ∑ k : Fin (m + d - 1 - lag.val),
          Matrix.of fun x₁ x₂ ↦ q k.val x₁ * star (q (k.val + lag.val) x₂) := by
  rfl

@[simp]
theorem toeplitzLagBlock_apply {𝕜 ι : Type*} [RCLike 𝕜] (q : ℕ → ι → 𝕜) (d m : ℕ)
    (lag : Fin d) (x₁ x₂ : ι) :
    toeplitzLagBlock q d m lag x₁ x₂ =
      ((m + d - 1 - lag.val : ℕ) : 𝕜)⁻¹ *
        ∑ k : Fin (m + d - 1 - lag.val), q k.val x₁ * star (q (k.val + lag.val) x₂) := by
  simp [toeplitzLagBlock_def, Matrix.sum_apply]

/-- Symmetric block-Toeplitz space-time correlation matrix constructed from all valid lag pairs
of a length-`(m + d - 1)` ergodic time series via `Matrix.blockToeplitz`. -/
def ergodicToeplitzCorrelation {𝕜 ι : Type*} [RCLike 𝕜] (q : ℕ → ι → 𝕜) (d m : ℕ) :
    Matrix (Fin d × ι) (Fin d × ι) 𝕜 :=
  Matrix.blockToeplitz (fun lag ↦ (toeplitzLagBlock q d m lag)ᴴ) (toeplitzLagBlock q d m)

theorem ergodicToeplitzCorrelation_def {𝕜 ι : Type*} [RCLike 𝕜] (q : ℕ → ι → 𝕜) (d m : ℕ) :
    ergodicToeplitzCorrelation q d m =
      Matrix.blockToeplitz (fun lag ↦ (toeplitzLagBlock q d m lag)ᴴ) (toeplitzLagBlock q d m) := by
  rfl

@[simp]
theorem ergodicToeplitzCorrelation_apply {𝕜 ι : Type*} [RCLike 𝕜] (q : ℕ → ι → 𝕜) (d m : ℕ)
    (t₁ t₂ : Fin d) (x₁ x₂ : ι) :
    ergodicToeplitzCorrelation q d m (t₁, x₁) (t₂, x₂) =
      if (t₂ : ℕ) ≤ t₁ then star (toeplitzLagBlock q d m (t₁ - t₂) x₂ x₁)
      else toeplitzLagBlock q d m (t₂ - t₁) x₁ x₂ := by
  simp [ergodicToeplitzCorrelation_def, Matrix.blockToeplitz_apply, Matrix.conjTranspose_apply]

end HankelSpacedAndToeplitzDefs

section ContinuousPODDefs

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-- Continuous `W`-weighted inner product `∫ x, weightedInner (W x) (f x) (g x) ∂μ` over a
spatial or spatiotemporal measure space `(X, μ)`. -/
def contWeightedInner {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (W : X → Matrix ι ι 𝕜) (f g : X → ι → 𝕜) : 𝕜 :=
  ∫ x, weightedInner (W x) (f x) (g x) ∂μ

theorem contWeightedInner_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (W : X → Matrix ι ι 𝕜) (f g : X → ι → 𝕜) :
    contWeightedInner μ W f g = ∫ x, weightedInner (W x) (f x) (g x) ∂μ := by
  rfl

/-- Continuous squared `W`-norm `RCLike.re (contWeightedInner μ W f f)`. -/
def contWeightedNormSq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (W : X → Matrix ι ι 𝕜) (f : X → ι → 𝕜) : ℝ :=
  RCLike.re (contWeightedInner μ W f f)

theorem contWeightedNormSq_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (W : X → Matrix ι ι 𝕜) (f : X → ι → 𝕜) :
    contWeightedNormSq μ W f = RCLike.re (contWeightedInner μ W f f) := by
  rfl

/-- Continuous POD Rayleigh energy functional over an ensemble/probability measure `P`:
`(contWeightedNormSq μ W φ)⁻¹ * ∫ ω, ‖contWeightedInner μ W (q ω) φ‖ ^ 2 ∂P`. -/
def contPODEnergy {P_space X : Type*} [MeasurableSpace P_space] [MeasurableSpace X]
    (P : Measure P_space) (μ : Measure X) (W : X → Matrix ι ι 𝕜)
    (q : P_space → X → ι → 𝕜) (φ : X → ι → 𝕜) : ℝ :=
  (contWeightedNormSq μ W φ)⁻¹ * ∫ ω, ‖contWeightedInner μ W (q ω) φ‖ ^ 2 ∂P

theorem contPODEnergy_def {P_space X : Type*} [MeasurableSpace P_space] [MeasurableSpace X]
    (P : Measure P_space) (μ : Measure X) (W : X → Matrix ι ι 𝕜)
    (q : P_space → X → ι → 𝕜) (φ : X → ι → 𝕜) :
    contPODEnergy P μ W q φ =
      (contWeightedNormSq μ W φ)⁻¹ * ∫ ω, ‖contWeightedInner μ W (q ω) φ‖ ^ 2 ∂P := by
  rfl

/-- Weighted correlation integral operator `(T_{C,W} φ)(x₁)_i = ∫ x₂, (C(x₁, x₂) W(x₂) φ(x₂))_i`. -/
def correlationIntegralOp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (C : X → X → Matrix ι ι 𝕜) (W : X → Matrix ι ι 𝕜) (φ : X → ι → 𝕜) (x₁ : X) : ι → 𝕜 :=
  fun i₁ ↦ ∫ x₂, (C x₁ x₂ *ᵥ (W x₂ *ᵥ φ x₂)) i₁ ∂μ

theorem correlationIntegralOp_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (C : X → X → Matrix ι ι 𝕜) (W : X → Matrix ι ι 𝕜) (φ : X → ι → 𝕜) :
    correlationIntegralOp μ C W φ =
      fun x₁ i₁ ↦ ∫ x₂, (C x₁ x₂ *ᵥ (W x₂ *ᵥ φ x₂)) i₁ ∂μ := by
  rfl

@[simp]
theorem correlationIntegralOp_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (C : X → X → Matrix ι ι 𝕜) (W : X → Matrix ι ι 𝕜) (φ : X → ι → 𝕜) (x₁ : X) (i₁ : ι) :
    correlationIntegralOp μ C W φ x₁ i₁ = ∫ x₂, (C x₁ x₂ *ᵥ (W x₂ *ᵥ φ x₂)) i₁ ∂μ := by
  rfl

end ContinuousPODDefs

section KernelAndFourierDefs

/-- Two-point correlation kernel `C(x₁, x₂) = 𝔼[q(x₁) q(x₂)*]` with `(i₁, i₂)` matrix entry
`∫ ω, q ω x₁ i₁ * star (q ω x₂ i₂) ∂P`. -/
def correlationKernel {𝕜 ι P_space X : Type*} [RCLike 𝕜] [MeasurableSpace P_space]
    (P : Measure P_space) (q : P_space → X → ι → 𝕜) (x₁ x₂ : X) : Matrix ι ι 𝕜 :=
  Matrix.of fun i₁ i₂ ↦ ∫ ω, q ω x₁ i₁ * star (q ω x₂ i₂) ∂P

theorem correlationKernel_def {𝕜 ι P_space X : Type*} [RCLike 𝕜] [MeasurableSpace P_space]
    (P : Measure P_space) (q : P_space → X → ι → 𝕜) (x₁ x₂ : X) :
    correlationKernel P q x₁ x₂ =
      Matrix.of fun i₁ i₂ ↦ ∫ ω, q ω x₁ i₁ * star (q ω x₂ i₂) ∂P := by
  rfl

@[simp]
theorem correlationKernel_apply {𝕜 ι P_space X : Type*} [RCLike 𝕜] [MeasurableSpace P_space]
    (P : Measure P_space) (q : P_space → X → ι → 𝕜) (x₁ x₂ : X) (i₁ i₂ : ι) :
    correlationKernel P q x₁ x₂ i₁ i₂ = ∫ ω, q ω x₁ i₁ * star (q ω x₂ i₂) ∂P := by
  rfl

/-- Angular-frequency temporal Fourier transform `∫ t : ℝ, exp(-i ω t) • f t`. -/
def angularFourier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℝ → E) (ω : ℝ) : E :=
  ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) • f t

theorem angularFourier_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℝ → E) (ω : ℝ) :
    angularFourier f ω = ∫ t : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) • f t := by
  rfl

/-- Cross-spectral density matrix `S_ω(x₁, x₂) = ∫_{-∞}^∞ C(x₁, x₂, τ) e^{-i ω τ} dτ` of a
wide-sense stationary space-time correlation kernel `C_stat`. -/
def crossSpectralDensity {ι X : Type*} (C_stat : X → X → ℝ → Matrix ι ι ℂ) (ω : ℝ)
    (x₁ x₂ : X) : Matrix ι ι ℂ :=
  Matrix.of fun i₁ i₂ ↦ angularFourier (fun τ ↦ C_stat x₁ x₂ τ i₁ i₂) ω

theorem crossSpectralDensity_def {ι X : Type*} (C_stat : X → X → ℝ → Matrix ι ι ℂ) (ω : ℝ)
    (x₁ x₂ : X) :
    crossSpectralDensity C_stat ω x₁ x₂ =
      Matrix.of fun i₁ i₂ ↦ angularFourier (fun τ ↦ C_stat x₁ x₂ τ i₁ i₂) ω := by
  rfl

@[simp]
theorem crossSpectralDensity_apply {ι X : Type*} (C_stat : X → X → ℝ → Matrix ι ι ℂ) (ω : ℝ)
    (x₁ x₂ : X) (i₁ i₂ : ι) :
    crossSpectralDensity C_stat ω x₁ x₂ i₁ i₂ =
      angularFourier (fun τ ↦ C_stat x₁ x₂ τ i₁ i₂) ω := by
  rfl

end KernelAndFourierDefs

end Papers.arxiv_2206_08995

end
