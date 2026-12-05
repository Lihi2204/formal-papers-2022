module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Buijsman, "Solvable random matrix
   ensemble with a logarithmic weakly confining potential", arXiv:2211.07594 (v1),
   https://arxiv.org/abs/2211.07594, DOI: https://doi.org/10.1103/PhysRevE.107.034107. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Random Matrix Construction via Double-Wishart Matrices

This module formalizes Section 4 (`sec: matrix`) of Wouter Buijsman, *Solvable random matrix
ensemble with a logarithmic weakly confining potential* under standard Lean axioms.

## Main Definitions and Results

* **Gaussian entry probability densities ($\beta \in \{1, 2, 4\}$)**:
  `realGaussianEntryPDF`, `complexGaussianEntryPDF`, and `quaternionGaussianEntryPDF` define the
  normalized probability densities for real, complex, and quaternionic Gaussian matrix entries,
  each proved to integrate to `1`. We also formalize `printedQuaternionEntryPDF` and prove that
  it integrates to `π / 2 ≠ 1`, witnessing the normalization constant error (`2 / π` instead of
  `4 / π ^ 2`) in the source.
* **Wishart and double-Wishart matrices**:
  For an `RCLike` scalar field `𝕜` (covering both `ℝ` and `ℂ`), `wishartMatrix X = Xᴴ * X` is
  positive semidefinite, and `wishartMatrix X₁ + wishartMatrix X₂` is positive definite (hence
  invertible) whenever `X₁` and `X₂` have trivial joint kernel. The double-Wishart matrix
  `doubleWishartMatrix X₁ X₂ = W₁ * (W₁ + W₂)⁻¹` is similar via `(W₁ + W₂) ^ (1 / 2)` to the
  Hermitian matrix `symDoubleWishart X₁ X₂`, which satisfies `0 ≤ symDoubleWishart X₁ X₂ ≤ 1`.
  Consequently, every eigenvalue `z` of `doubleWishartMatrix X₁ X₂` is real and lies in `[0, 1]`,
  and lies strictly in `(0, 1)` when both `X₁` and `X₂` have injective column multiplication.
* **Jacobi and Lorentzian eigenvalue transformations and exponent formulas**:
  We formalize `jacobiFromDoubleWishart z = 1 - 2 * z` mapping `[0, 1]` onto `[-1, 1]` and
  `logEnsembleFromJacobi y = y / √(1 - y ^ 2)` mapping `(-1, 1)` onto `ℝ`, together with the
  Jacobi exponent parameter `jacobiParam β M N = M - N + 1 - 2 / β` (`> -1` when
  `2 / β < M - N + 2`, specializing to `1` at `β = 2, M = N + 1`) and a counterexample to the
  printed sign `N - M + 1 - 2 / β`.
-/

public section

namespace Papers.arxiv_2211_07594

open MeasureTheory Matrix
open scoped ComplexOrder MatrixOrder

/-! ### 1. Gaussian Matrix Entry Densities for Dyson Indices `β ∈ {1, 2, 4}` -/

/-- Real Gaussian matrix entry probability density for Dyson index `β = 1`:
`p₁(x) = (2π)⁻¹/² exp(-x² / 2)`. -/
noncomputable def realGaussianEntryPDF (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2)

/-- Evaluation formula for `realGaussianEntryPDF`. -/
@[simp]
theorem realGaussianEntryPDF_apply (x : ℝ) :
    realGaussianEntryPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
  rfl

/-- `realGaussianEntryPDF` is strictly positive everywhere on `ℝ`. -/
theorem realGaussianEntryPDF_pos (x : ℝ) : 0 < realGaussianEntryPDF x := by
  rw [realGaussianEntryPDF_apply]
  positivity

/-- `realGaussianEntryPDF` is nonnegative everywhere on `ℝ`. -/
theorem realGaussianEntryPDF_nonneg (x : ℝ) : 0 ≤ realGaussianEntryPDF x :=
  (realGaussianEntryPDF_pos x).le

/-- `realGaussianEntryPDF` is Lebesgue integrable on `ℝ`. -/
theorem integrable_realGaussianEntryPDF : Integrable realGaussianEntryPDF := by
  rw [funext realGaussianEntryPDF_apply]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

/-- Total probability normalization `∫ x : ℝ, realGaussianEntryPDF x = 1`. -/
theorem integral_realGaussianEntryPDF : ∫ x : ℝ, realGaussianEntryPDF x = 1 := by
  rw [funext realGaussianEntryPDF_apply, integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hdiv]
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))

/-- Complex Gaussian matrix entry probability density for Dyson index `β = 2`:
`p₂(z) = π⁻¹ exp(-|z|²)`. -/
noncomputable def complexGaussianEntryPDF (z : ℂ) : ℝ :=
  Real.pi⁻¹ * Real.exp (-Complex.normSq z)

/-- Evaluation formula for `complexGaussianEntryPDF`. -/
@[simp]
theorem complexGaussianEntryPDF_apply (z : ℂ) :
    complexGaussianEntryPDF z = Real.pi⁻¹ * Real.exp (-Complex.normSq z) := by rfl

/-- `complexGaussianEntryPDF` is strictly positive everywhere on `ℂ`. -/
theorem complexGaussianEntryPDF_pos (z : ℂ) : 0 < complexGaussianEntryPDF z := by
  rw [complexGaussianEntryPDF_apply]
  positivity

/-- `complexGaussianEntryPDF` is nonnegative everywhere on `ℂ`. -/
theorem complexGaussianEntryPDF_nonneg (z : ℂ) : 0 ≤ complexGaussianEntryPDF z :=
  (complexGaussianEntryPDF_pos z).le

/-- `complexGaussianEntryPDF` is Lebesgue integrable on `ℂ`. -/
theorem integrable_complexGaussianEntryPDF : Integrable complexGaussianEntryPDF := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (-1 * x ^ 2)) :=
    integrable_exp_neg_mul_sq zero_lt_one
  refine ((h1.mul_prod h1).const_mul Real.pi⁻¹).congr (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [Function.comp_apply, complexGaussianEntryPDF_apply,
    Complex.measurableEquivRealProd_symm_apply, Complex.normSq_mk, ← Real.exp_add]
  congr 2
  ring

/-- Total probability normalization `∫ z : ℂ, complexGaussianEntryPDF z = 1`. -/
theorem integral_complexGaussianEntryPDF : ∫ z : ℂ, complexGaussianEntryPDF z = 1 := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp']
  have hrew :
      (fun p : ℝ × ℝ ↦ complexGaussianEntryPDF (Complex.measurableEquivRealProd.symm p)) =
        fun p : ℝ × ℝ ↦ Real.pi⁻¹ * (Real.exp (-1 * p.1 ^ 2) * Real.exp (-1 * p.2 ^ 2)) := by
    ext p
    simp only [complexGaussianEntryPDF_apply, Complex.measurableEquivRealProd_symm_apply,
      Complex.normSq_mk, ← Real.exp_add]
    congr 2
    ring
  rw [hrew, integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (fun x : ℝ ↦ Real.exp (-1 * x ^ 2)) (fun y : ℝ ↦ Real.exp (-1 * y ^ 2)),
    integral_gaussian (1 : ℝ), div_one, Real.mul_self_sqrt Real.pi_nonneg]
  exact inv_mul_cancel₀ Real.pi_ne_zero

/-- File-local measurable space structure on `Quaternion ℝ` induced by `Quaternion.equivTuple ℝ`. -/
local instance instMeasurableSpaceQuaternion : MeasurableSpace (Quaternion ℝ) :=
  MeasurableSpace.comap (Quaternion.equivTuple ℝ) inferInstance

private def quaternionMeasurableEquivTuple : Quaternion ℝ ≃ᵐ (Fin 4 → ℝ) where
  toEquiv := Quaternion.equivTuple ℝ
  measurable_toFun := comap_measurable (Quaternion.equivTuple ℝ)
  measurable_invFun := by
    intro s hs
    rcases hs with ⟨t, _, rfl⟩
    have hpre : (Quaternion.equivTuple ℝ).symm ⁻¹' ((Quaternion.equivTuple ℝ) ⁻¹' t) = t := by
      ext x
      simp
    rwa [hpre]

/-- Canonical Lebesgue measure on `Quaternion ℝ` pushed forward along the coordinate
isomorphism `w ↦ ![w.re, w.imI, w.imJ, w.imK]`. -/
noncomputable def quaternionVolume : Measure (Quaternion ℝ) :=
  Measure.map quaternionMeasurableEquivTuple.symm volume

/-- File-local measure space structure on `Quaternion ℝ` equipped with `quaternionVolume`. -/
noncomputable local instance instMeasureSpaceQuaternion : MeasureSpace (Quaternion ℝ) :=
  ⟨quaternionVolume⟩

private theorem measurePreserving_quaternionMeasurableEquivTuple_symm :
    MeasurePreserving quaternionMeasurableEquivTuple.symm volume quaternionVolume :=
  ⟨quaternionMeasurableEquivTuple.symm.measurable, rfl⟩

private theorem quaternion_exp_normSq_eq_prod (x : Fin 4 → ℝ) :
    Real.exp (-2 * Quaternion.normSq ((Quaternion.equivTuple ℝ).symm x)) =
      ∏ i : Fin 4, Real.exp (-2 * x i ^ 2) := by
  rw [Quaternion.normSq_def', Quaternion.equivTuple_symm_apply, Fin.prod_univ_four,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem integrable_quaternion_gaussian_prefactor (c : ℝ) :
    Integrable (fun w : Quaternion ℝ ↦ c * Real.exp (-2 * Quaternion.normSq w)) := by
  change Integrable (fun w : Quaternion ℝ ↦ c * Real.exp (-2 * Quaternion.normSq w))
    quaternionVolume
  rw [← measurePreserving_quaternionMeasurableEquivTuple_symm.integrable_comp_emb
    quaternionMeasurableEquivTuple.symm.measurableEmbedding]
  have h4 : Integrable (fun x : Fin 4 → ℝ ↦ ∏ i : Fin 4, Real.exp (-2 * x i ^ 2)) :=
    Integrable.fintype_prod fun _ : Fin 4 ↦ integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
  refine (h4.const_mul c).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply]
  rw [← quaternion_exp_normSq_eq_prod]
  rfl

private theorem integral_quaternion_gaussian_prefactor (c : ℝ) :
    ∫ w : Quaternion ℝ, c * Real.exp (-2 * Quaternion.normSq w) = c * (Real.pi ^ 2 / 4) := by
  change ∫ w : Quaternion ℝ, c * Real.exp (-2 * Quaternion.normSq w) ∂quaternionVolume =
    c * (Real.pi ^ 2 / 4)
  rw [← measurePreserving_quaternionMeasurableEquivTuple_symm.integral_comp']
  have hrew :
      (fun x : Fin 4 → ℝ ↦
        c * Real.exp (-2 * Quaternion.normSq (quaternionMeasurableEquivTuple.symm x))) =
      fun x : Fin 4 → ℝ ↦ c * ∏ i : Fin 4, Real.exp (-2 * x i ^ 2) := by
    ext x
    rw [← quaternion_exp_normSq_eq_prod]
    rfl
  rw [hrew, integral_const_mul]
  change c *
    ∫ x : Fin 4 → ℝ, ∏ i : Fin 4, Real.exp (-2 * x i ^ 2) ∂Measure.pi (fun _ ↦ volume) =
    c * (Real.pi ^ 2 / 4)
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin 4) (t : ℝ) ↦ Real.exp (-2 * t ^ 2))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, integral_gaussian (2 : ℝ)]
  have hsq : (Real.sqrt (Real.pi / 2)) ^ 4 = ((Real.sqrt (Real.pi / 2)) ^ 2) ^ 2 := by ring
  rw [hsq, Real.sq_sqrt (by positivity)]
  ring

/-- Quaternionic Gaussian matrix entry probability density for Dyson index `β = 4`:
`p₄(w) = (4 / π²) exp(-2 |w|²)`. -/
noncomputable def quaternionGaussianEntryPDF (w : Quaternion ℝ) : ℝ :=
  (4 / Real.pi ^ 2) * Real.exp (-2 * Quaternion.normSq w)

/-- Evaluation formula for `quaternionGaussianEntryPDF`. -/
@[simp]
theorem quaternionGaussianEntryPDF_apply (w : Quaternion ℝ) :
    quaternionGaussianEntryPDF w = (4 / Real.pi ^ 2) * Real.exp (-2 * Quaternion.normSq w) := by
  rfl

/-- `quaternionGaussianEntryPDF` is strictly positive everywhere on `Quaternion ℝ`. -/
theorem quaternionGaussianEntryPDF_pos (w : Quaternion ℝ) : 0 < quaternionGaussianEntryPDF w := by
  rw [quaternionGaussianEntryPDF_apply]
  positivity

/-- `quaternionGaussianEntryPDF` is nonnegative everywhere on `Quaternion ℝ`. -/
theorem quaternionGaussianEntryPDF_nonneg (w : Quaternion ℝ) :
    0 ≤ quaternionGaussianEntryPDF w :=
  (quaternionGaussianEntryPDF_pos w).le

/-- `quaternionGaussianEntryPDF` is Lebesgue integrable on `Quaternion ℝ`. -/
theorem integrable_quaternionGaussianEntryPDF : Integrable quaternionGaussianEntryPDF :=
  integrable_quaternion_gaussian_prefactor (4 / Real.pi ^ 2)

/-- Total probability normalization `∫ w : Quaternion ℝ, quaternionGaussianEntryPDF w = 1`. -/
theorem integral_quaternionGaussianEntryPDF :
    ∫ w : Quaternion ℝ, quaternionGaussianEntryPDF w = 1 := by
  simp only [quaternionGaussianEntryPDF_apply]
  rw [integral_quaternion_gaussian_prefactor]
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp [hpi]

/-- Printed quaternionic Gaussian entry density formula `(2 / π) exp(-2 |w|²)` in the source. -/
noncomputable def printedQuaternionEntryPDF (w : Quaternion ℝ) : ℝ :=
  (2 / Real.pi) * Real.exp (-2 * Quaternion.normSq w)

/-- Evaluation formula for `printedQuaternionEntryPDF`. -/
@[simp]
theorem printedQuaternionEntryPDF_apply (w : Quaternion ℝ) :
    printedQuaternionEntryPDF w = (2 / Real.pi) * Real.exp (-2 * Quaternion.normSq w) := by rfl

/-- `printedQuaternionEntryPDF` is Lebesgue integrable on `Quaternion ℝ`. -/
theorem integrable_printedQuaternionEntryPDF : Integrable printedQuaternionEntryPDF :=
  integrable_quaternion_gaussian_prefactor (2 / Real.pi)

/-- Total integral of the printed quaternionic density formula `(2 / π) exp(-2 |w|²)` equals
`π / 2`. -/
theorem integral_printedQuaternionEntryPDF :
    ∫ w : Quaternion ℝ, printedQuaternionEntryPDF w = Real.pi / 2 := by
  simp only [printedQuaternionEntryPDF_apply]
  rw [integral_quaternion_gaussian_prefactor]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Erratum witness: the printed quaternionic entry density `(2 / π) exp(-2 |w|²)` fails unit
normalization (`∫ w, printedQuaternionEntryPDF w = π / 2 ≠ 1`). -/
theorem integral_printedQuaternionEntryPDF_ne_one :
    ∫ w : Quaternion ℝ, printedQuaternionEntryPDF w ≠ 1 := by
  rw [integral_printedQuaternionEntryPDF]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  linarith

/-! ### 2. Wishart and Double-Wishart (MANOVA) Matrix Construction -/

section Wishart

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Wishart matrix `W = Xᴴ X` associated to an `M × N` matrix `X` over `𝕜`. -/
def wishartMatrix {M N : ℕ} (X : Matrix (Fin M) (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜 :=
  X.conjTranspose * X

/-- Evaluation formula for `wishartMatrix`. -/
@[simp]
theorem wishartMatrix_apply {M N : ℕ} (X : Matrix (Fin M) (Fin N) 𝕜) :
    wishartMatrix X = X.conjTranspose * X := by rfl

/-- Every Wishart matrix `Xᴴ X` is Hermitian. -/
theorem wishartMatrix_isHermitian {M N : ℕ} (X : Matrix (Fin M) (Fin N) 𝕜) :
    (wishartMatrix X).IsHermitian := by
  rw [wishartMatrix_apply]
  exact Matrix.isHermitian_conjTranspose_mul_self X

/-- Every Wishart matrix `Xᴴ X` is positive semidefinite. -/
theorem wishartMatrix_posSemidef {M N : ℕ} (X : Matrix (Fin M) (Fin N) 𝕜) :
    (wishartMatrix X).PosSemidef := by
  rw [wishartMatrix_apply]
  exact Matrix.posSemidef_conjTranspose_mul_self X

/-- If `X` has injective column multiplication (`X *ᵥ v = 0 → v = 0`), then `wishartMatrix X`
is strictly positive definite. -/
theorem wishartMatrix_posDef {M N : ℕ} {X : Matrix (Fin M) (Fin N) 𝕜}
    (hX : Function.Injective X.mulVec) : (wishartMatrix X).PosDef := by
  rw [wishartMatrix_apply]
  exact Matrix.PosDef.conjTranspose_mul_self X hX

/-- The sum `wishartMatrix X₁ + wishartMatrix X₂` of two Wishart matrices is positive
semidefinite. -/
theorem wishartMatrix_sum_posSemidef {M₁ M₂ N : ℕ}
    (X₁ : Matrix (Fin M₁) (Fin N) 𝕜) (X₂ : Matrix (Fin M₂) (Fin N) 𝕜) :
    (wishartMatrix X₁ + wishartMatrix X₂).PosSemidef :=
  (wishartMatrix_posSemidef X₁).add (wishartMatrix_posSemidef X₂)

private theorem dotProduct_star_self_eq_zero {M : ℕ} (y : Fin M → 𝕜) :
    star y ⬝ᵥ y = 0 ↔ y = 0 := by
  simp

private theorem wishartMatrix_mulVec_eq_zero_iff {M N : ℕ} (X : Matrix (Fin M) (Fin N) 𝕜)
    (v : Fin N → 𝕜) : wishartMatrix X *ᵥ v = 0 ↔ X *ᵥ v = 0 := by
  constructor
  · intro h
    have h0 : star (X *ᵥ v) ⬝ᵥ (X *ᵥ v) = 0 := by
      have hdot : star v ⬝ᵥ (wishartMatrix X *ᵥ v) = 0 := by rw [h, dotProduct_zero]
      rwa [wishartMatrix_apply, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_conjTranspose, star_star] at hdot
    exact (dotProduct_star_self_eq_zero (X *ᵥ v)).mp h0
  · intro h
    rw [wishartMatrix_apply, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

/-- If `X₁` and `X₂` have trivial joint kernel (`X₁ *ᵥ v = 0 → X₂ *ᵥ v = 0 → v = 0`), then
`wishartMatrix X₁ + wishartMatrix X₂` is strictly positive definite. -/
theorem wishartMatrix_sum_posDef {M₁ M₂ N : ℕ}
    {X₁ : Matrix (Fin M₁) (Fin N) 𝕜} {X₂ : Matrix (Fin M₂) (Fin N) 𝕜}
    (hker : ∀ v : Fin N → 𝕜, X₁ *ᵥ v = 0 → X₂ *ᵥ v = 0 → v = 0) :
    (wishartMatrix X₁ + wishartMatrix X₂).PosDef := by
  rw [(wishartMatrix_sum_posSemidef X₁ X₂).posDef_iff_mulVec_injective]
  refine (injective_iff_map_eq_zero (wishartMatrix X₁ + wishartMatrix X₂).mulVecLin).mpr ?_
  intro v hv
  change (wishartMatrix X₁ + wishartMatrix X₂) *ᵥ v = 0 at hv
  have hsum_re :
      RCLike.re (star v ⬝ᵥ (wishartMatrix X₁ *ᵥ v)) +
        RCLike.re (star v ⬝ᵥ (wishartMatrix X₂ *ᵥ v)) = 0 := by
    have h0 : RCLike.re (star v ⬝ᵥ ((wishartMatrix X₁ + wishartMatrix X₂) *ᵥ v)) = 0 := by
      rw [hv, dotProduct_zero, map_zero]
    rwa [Matrix.add_mulVec, dotProduct_add, map_add] at h0
  have h1_nonneg := (wishartMatrix_posSemidef X₁).re_dotProduct_nonneg v
  have h2_nonneg := (wishartMatrix_posSemidef X₂).re_dotProduct_nonneg v
  have h1_re : RCLike.re (star v ⬝ᵥ (wishartMatrix X₁ *ᵥ v)) = 0 := by linarith
  have h2_re : RCLike.re (star v ⬝ᵥ (wishartMatrix X₂ *ᵥ v)) = 0 := by linarith
  have h1_im : RCLike.im (star v ⬝ᵥ (wishartMatrix X₁ *ᵥ v)) = 0 :=
    (RCLike.nonneg_iff.mp ((wishartMatrix_posSemidef X₁).dotProduct_mulVec_nonneg v)).2
  have h2_im : RCLike.im (star v ⬝ᵥ (wishartMatrix X₂ *ᵥ v)) = 0 :=
    (RCLike.nonneg_iff.mp ((wishartMatrix_posSemidef X₂).dotProduct_mulVec_nonneg v)).2
  have h1_zero : star v ⬝ᵥ (wishartMatrix X₁ *ᵥ v) = 0 :=
    RCLike.ext (h1_re.trans (map_zero RCLike.re).symm) (h1_im.trans (map_zero RCLike.im).symm)
  have h2_zero : star v ⬝ᵥ (wishartMatrix X₂ *ᵥ v) = 0 :=
    RCLike.ext (h2_re.trans (map_zero RCLike.re).symm) (h2_im.trans (map_zero RCLike.im).symm)
  rw [(wishartMatrix_posSemidef X₁).dotProduct_mulVec_zero_iff,
    wishartMatrix_mulVec_eq_zero_iff] at h1_zero
  rw [(wishartMatrix_posSemidef X₂).dotProduct_mulVec_zero_iff,
    wishartMatrix_mulVec_eq_zero_iff] at h2_zero
  exact hker v h1_zero h2_zero

/-- In particular, `wishartMatrix X₁ + wishartMatrix X₂` is positive definite whenever `X₁` has
injective column multiplication. -/
theorem wishartMatrix_sum_posDef_of_left {M₁ M₂ N : ℕ}
    {X₁ : Matrix (Fin M₁) (Fin N) 𝕜} (hX₁ : Function.Injective X₁.mulVec)
    (X₂ : Matrix (Fin M₂) (Fin N) 𝕜) :
    (wishartMatrix X₁ + wishartMatrix X₂).PosDef :=
  wishartMatrix_sum_posDef fun _ hv₁ _ ↦
    hX₁ (hv₁.trans (Matrix.mulVec_zero X₁).symm)

/-- Symmetrically, `wishartMatrix X₁ + wishartMatrix X₂` is positive definite whenever `X₂` has
injective column multiplication. -/
theorem wishartMatrix_sum_posDef_of_right {M₁ M₂ N : ℕ}
    (X₁ : Matrix (Fin M₁) (Fin N) 𝕜) {X₂ : Matrix (Fin M₂) (Fin N) 𝕜}
    (hX₂ : Function.Injective X₂.mulVec) :
    (wishartMatrix X₁ + wishartMatrix X₂).PosDef :=
  wishartMatrix_sum_posDef fun _ _ hv₂ ↦
    hX₂ (hv₂.trans (Matrix.mulVec_zero X₂).symm)

/-- Under trivial joint kernel, `wishartMatrix X₁ + wishartMatrix X₂` is invertible (`IsUnit`). -/
theorem wishartMatrix_sum_isUnit {M₁ M₂ N : ℕ}
    {X₁ : Matrix (Fin M₁) (Fin N) 𝕜} {X₂ : Matrix (Fin M₂) (Fin N) 𝕜}
    (hker : ∀ v : Fin N → 𝕜, X₁ *ᵥ v = 0 → X₂ *ᵥ v = 0 → v = 0) :
    IsUnit (wishartMatrix X₁ + wishartMatrix X₂) :=
  (wishartMatrix_sum_posDef hker).isUnit

/-- Double-Wishart (MANOVA) matrix `W = W₁ (W₁ + W₂)⁻¹` where `W₁ = X₁ᴴ X₁` and `W₂ = X₂ᴴ X₂`. -/
noncomputable def doubleWishartMatrix {M₁ M₂ N : ℕ}
    (X₁ : Matrix (Fin M₁) (Fin N) 𝕜) (X₂ : Matrix (Fin M₂) (Fin N) 𝕜) :
    Matrix (Fin N) (Fin N) 𝕜 :=
  wishartMatrix X₁ * (wishartMatrix X₁ + wishartMatrix X₂)⁻¹

/-- Evaluation formula for `doubleWishartMatrix`. -/
@[simp]
theorem doubleWishartMatrix_apply {M₁ M₂ N : ℕ}
    (X₁ : Matrix (Fin M₁) (Fin N) 𝕜) (X₂ : Matrix (Fin M₂) (Fin N) 𝕜) :
    doubleWishartMatrix X₁ X₂ = wishartMatrix X₁ * (wishartMatrix X₁ + wishartMatrix X₂)⁻¹ := by
  rfl

/-! ### 3. Symmetric Square-Root Conjugation and Eigenvalue Confinement in `[0, 1]` and `(0, 1)` -/

private theorem isUnit_det_of_isUnit {N : ℕ} {A : Matrix (Fin N) (Fin N) 𝕜} (hA : IsUnit A) :
    IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).mp hA

private theorem mulVec_injective_of_isUnit_inv {N : ℕ} {A : Matrix (Fin N) (Fin N) 𝕜}
    (hA : IsUnit A) : Function.Injective A⁻¹.mulVec := by
  have hdet := isUnit_det_of_isUnit hA
  intro u v huv
  calc
    u = (A * A⁻¹) *ᵥ u := by rw [Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
    _ = A *ᵥ (A⁻¹ *ᵥ u) := by rw [Matrix.mulVec_mulVec]
    _ = A *ᵥ (A⁻¹ *ᵥ v) := by rw [huv]
    _ = (A * A⁻¹) *ᵥ v := by rw [← Matrix.mulVec_mulVec]
    _ = v := by rw [Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

/-- Hermitian symmetrization `S⁻¹ W₁ S⁻¹` of `doubleWishartMatrix X₁ X₂` using the positive
semidefinite square root `S = CFC.sqrt (W₁ + W₂)`. -/
noncomputable def symDoubleWishart {M₁ M₂ N : ℕ}
    (X₁ : Matrix (Fin M₁) (Fin N) 𝕜) (X₂ : Matrix (Fin M₂) (Fin N) 𝕜) :
    Matrix (Fin N) (Fin N) 𝕜 :=
  (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹ * wishartMatrix X₁ *
    (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹

/-- Evaluation formula for `symDoubleWishart`. -/
@[simp]
theorem symDoubleWishart_apply {M₁ M₂ N : ℕ}
    (X₁ : Matrix (Fin M₁) (Fin N) 𝕜) (X₂ : Matrix (Fin M₂) (Fin N) 𝕜) :
    symDoubleWishart X₁ X₂ =
      (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹ * wishartMatrix X₁ *
        (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹ := by rfl

/-- `CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂)` is positive semidefinite. -/
theorem sqrt_wishartMatrix_sum_posSemidef {M₁ M₂ N : ℕ}
    (X₁ : Matrix (Fin M₁) (Fin N) 𝕜) (X₂ : Matrix (Fin M₂) (Fin N) 𝕜) :
    (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂)).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

/-- `CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂)` is Hermitian. -/
theorem sqrt_wishartMatrix_sum_isHermitian {M₁ M₂ N : ℕ}
    (X₁ : Matrix (Fin M₁) (Fin N) 𝕜) (X₂ : Matrix (Fin M₂) (Fin N) 𝕜) :
    (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂)).IsHermitian :=
  (sqrt_wishartMatrix_sum_posSemidef X₁ X₂).isHermitian

/-- `CFC.sqrt (W₁ + W₂) * CFC.sqrt (W₁ + W₂) = W₁ + W₂`. -/
theorem sqrt_wishartMatrix_sum_mul_self {M₁ M₂ N : ℕ}
    (X₁ : Matrix (Fin M₁) (Fin N) 𝕜) (X₂ : Matrix (Fin M₂) (Fin N) 𝕜) :
    CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂) *
      CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂) =
      wishartMatrix X₁ + wishartMatrix X₂ :=
  CFC.sqrt_mul_sqrt_self _
    (Matrix.nonneg_iff_posSemidef.mpr (wishartMatrix_sum_posSemidef X₁ X₂))

/-- Under trivial joint kernel, `CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂)` is strictly
positive definite. -/
theorem sqrt_wishartMatrix_sum_posDef {M₁ M₂ N : ℕ}
    {X₁ : Matrix (Fin M₁) (Fin N) 𝕜} {X₂ : Matrix (Fin M₂) (Fin N) 𝕜}
    (hker : ∀ v : Fin N → 𝕜, X₁ *ᵥ v = 0 → X₂ *ᵥ v = 0 → v = 0) :
    (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂)).PosDef := by
  rw [(sqrt_wishartMatrix_sum_posSemidef X₁ X₂).posDef_iff_mulVec_injective]
  refine (injective_iff_map_eq_zero
    (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂)).mulVecLin).mpr ?_
  intro v hv
  change CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂) *ᵥ v = 0 at hv
  have h2 : (wishartMatrix X₁ + wishartMatrix X₂) *ᵥ v = 0 := by
    rw [← sqrt_wishartMatrix_sum_mul_self X₁ X₂, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  exact (wishartMatrix_sum_posDef hker).mulVec_injective
    (h2.trans (Matrix.mulVec_zero _).symm)

/-- Under trivial joint kernel, `CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂)` is invertible. -/
theorem sqrt_wishartMatrix_sum_isUnit {M₁ M₂ N : ℕ}
    {X₁ : Matrix (Fin M₁) (Fin N) 𝕜} {X₂ : Matrix (Fin M₂) (Fin N) 𝕜}
    (hker : ∀ v : Fin N → 𝕜, X₁ *ᵥ v = 0 → X₂ *ᵥ v = 0 → v = 0) :
    IsUnit (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂)) :=
  (sqrt_wishartMatrix_sum_posDef hker).isUnit

private theorem inv_sqrt_wishartMatrix_sum_isHermitian {M₁ M₂ N : ℕ}
    (X₁ : Matrix (Fin M₁) (Fin N) 𝕜) (X₂ : Matrix (Fin M₂) (Fin N) 𝕜) :
    (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹.IsHermitian :=
  (sqrt_wishartMatrix_sum_posSemidef X₁ X₂).inv.isHermitian

private theorem conj_inv_sqrt_posSemidef {M₁ M₂ N : ℕ}
    (X₁ : Matrix (Fin M₁) (Fin N) 𝕜) (X₂ : Matrix (Fin M₂) (Fin N) 𝕜)
    {A : Matrix (Fin N) (Fin N) 𝕜} (hA : A.PosSemidef) :
    ((CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹ * A *
      (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹).PosSemidef := by
  have h := hA.conjTranspose_mul_mul_same (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹
  rwa [inv_sqrt_wishartMatrix_sum_isHermitian X₁ X₂] at h

private theorem conj_inv_sqrt_posDef {M₁ M₂ N : ℕ}
    {X₁ : Matrix (Fin M₁) (Fin N) 𝕜} {X₂ : Matrix (Fin M₂) (Fin N) 𝕜}
    (hker : ∀ v : Fin N → 𝕜, X₁ *ᵥ v = 0 → X₂ *ᵥ v = 0 → v = 0)
    {A : Matrix (Fin N) (Fin N) 𝕜} (hA : A.PosDef) :
    ((CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹ * A *
      (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹).PosDef := by
  have h := hA.conjTranspose_mul_mul_same
    (mulVec_injective_of_isUnit_inv (sqrt_wishartMatrix_sum_isUnit hker))
  rwa [inv_sqrt_wishartMatrix_sum_isHermitian X₁ X₂] at h

/-- The symmetrized double-Wishart matrix `symDoubleWishart X₁ X₂ = S⁻¹ W₁ S⁻¹` is Hermitian. -/
theorem symDoubleWishart_isHermitian {M₁ M₂ N : ℕ}
    (X₁ : Matrix (Fin M₁) (Fin N) 𝕜) (X₂ : Matrix (Fin M₂) (Fin N) 𝕜) :
    (symDoubleWishart X₁ X₂).IsHermitian := by
  have hSinv := inv_sqrt_wishartMatrix_sum_isHermitian X₁ X₂
  have hW₁ := wishartMatrix_isHermitian X₁
  rw [symDoubleWishart_apply, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hSinv, hW₁, Matrix.mul_assoc]

/-- `symDoubleWishart X₁ X₂` is positive semidefinite (`0 ≤ symDoubleWishart X₁ X₂`). -/
theorem symDoubleWishart_posSemidef {M₁ M₂ N : ℕ}
    (X₁ : Matrix (Fin M₁) (Fin N) 𝕜) (X₂ : Matrix (Fin M₂) (Fin N) 𝕜) :
    (symDoubleWishart X₁ X₂).PosSemidef :=
  conj_inv_sqrt_posSemidef X₁ X₂ (wishartMatrix_posSemidef X₁)

/-- If `X₁` has injective column multiplication, then `symDoubleWishart X₁ X₂` is strictly
positive definite. -/
theorem symDoubleWishart_posDef {M₁ M₂ N : ℕ}
    {X₁ : Matrix (Fin M₁) (Fin N) 𝕜} (hX₁ : Function.Injective X₁.mulVec)
    (X₂ : Matrix (Fin M₂) (Fin N) 𝕜) :
    (symDoubleWishart X₁ X₂).PosDef :=
  conj_inv_sqrt_posDef (fun _ hv₁ _ ↦ hX₁ (hv₁.trans (Matrix.mulVec_zero X₁).symm))
    (wishartMatrix_posDef hX₁)

/-- Identity `1 - symDoubleWishart X₁ X₂ = S⁻¹ W₂ S⁻¹` when `W₁ + W₂` is positive definite. -/
theorem one_sub_symDoubleWishart_eq {M₁ M₂ N : ℕ}
    {X₁ : Matrix (Fin M₁) (Fin N) 𝕜} {X₂ : Matrix (Fin M₂) (Fin N) 𝕜}
    (hker : ∀ v : Fin N → 𝕜, X₁ *ᵥ v = 0 → X₂ *ᵥ v = 0 → v = 0) :
    1 - symDoubleWishart X₁ X₂ =
      (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹ * wishartMatrix X₂ *
        (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹ := by
  have hSdet := isUnit_det_of_isUnit (sqrt_wishartMatrix_sum_isUnit hker)
  have h1 :
      (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹ *
        (wishartMatrix X₁ + wishartMatrix X₂) *
        (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹ = 1 := by
    nth_rw 2 [← sqrt_wishartMatrix_sum_mul_self X₁ X₂]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mul,
      Matrix.mul_nonsing_inv _ hSdet]
  rw [symDoubleWishart_apply, ← h1, Matrix.mul_add, Matrix.add_mul, add_sub_cancel_left]

/-- `1 - symDoubleWishart X₁ X₂` is positive semidefinite (`symDoubleWishart X₁ X₂ ≤ 1`). -/
theorem one_sub_symDoubleWishart_posSemidef {M₁ M₂ N : ℕ}
    {X₁ : Matrix (Fin M₁) (Fin N) 𝕜} {X₂ : Matrix (Fin M₂) (Fin N) 𝕜}
    (hker : ∀ v : Fin N → 𝕜, X₁ *ᵥ v = 0 → X₂ *ᵥ v = 0 → v = 0) :
    (1 - symDoubleWishart X₁ X₂).PosSemidef := by
  rw [one_sub_symDoubleWishart_eq hker]
  exact conj_inv_sqrt_posSemidef X₁ X₂ (wishartMatrix_posSemidef X₂)

/-- If `X₂` has injective column multiplication, then `1 - symDoubleWishart X₁ X₂` is strictly
positive definite. -/
theorem one_sub_symDoubleWishart_posDef {M₁ M₂ N : ℕ}
    (X₁ : Matrix (Fin M₁) (Fin N) 𝕜) {X₂ : Matrix (Fin M₂) (Fin N) 𝕜}
    (hX₂ : Function.Injective X₂.mulVec) :
    (1 - symDoubleWishart X₁ X₂).PosDef := by
  have hker : ∀ v : Fin N → 𝕜, X₁ *ᵥ v = 0 → X₂ *ᵥ v = 0 → v = 0 := fun _ _ hv₂ ↦
    hX₂ (hv₂.trans (Matrix.mulVec_zero X₂).symm)
  rw [one_sub_symDoubleWishart_eq hker]
  exact conj_inv_sqrt_posDef hker (wishartMatrix_posDef hX₂)

/-- Similarity relation `S * symDoubleWishart X₁ X₂ * S⁻¹ = doubleWishartMatrix X₁ X₂` where
`S = CFC.sqrt (W₁ + W₂)`. -/
theorem sqrt_conj_symDoubleWishart_eq_doubleWishartMatrix {M₁ M₂ N : ℕ}
    {X₁ : Matrix (Fin M₁) (Fin N) 𝕜} {X₂ : Matrix (Fin M₂) (Fin N) 𝕜}
    (hker : ∀ v : Fin N → 𝕜, X₁ *ᵥ v = 0 → X₂ *ᵥ v = 0 → v = 0) :
    CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂) * symDoubleWishart X₁ X₂ *
      (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹ =
      doubleWishartMatrix X₁ X₂ := by
  have hSdet := isUnit_det_of_isUnit (sqrt_wishartMatrix_sum_isUnit hker)
  have hinv :
      (wishartMatrix X₁ + wishartMatrix X₂)⁻¹ =
        (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹ *
          (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹ := by
    nth_rw 1 [← sqrt_wishartMatrix_sum_mul_self X₁ X₂]
    exact Matrix.mul_inv_rev _ _
  rw [symDoubleWishart_apply, doubleWishartMatrix_apply, hinv, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSdet, Matrix.one_mul, Matrix.mul_assoc]

private theorem eigenvectorBasis_dotProduct_self {N : ℕ} {A : Matrix (Fin N) (Fin N) 𝕜}
    (hA : A.IsHermitian) (i : Fin N) :
    star (⇑(hA.eigenvectorBasis i) : Fin N → 𝕜) ⬝ᵥ ⇑(hA.eigenvectorBasis i) = 1 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K, hA.eigenvectorBasis.orthonormal.1 i]
  simp

/-- Every spectral eigenvalue of `symDoubleWishart X₁ X₂` lies in `[0, 1]`. -/
theorem symDoubleWishart_eigenvalues_mem_Icc {M₁ M₂ N : ℕ}
    {X₁ : Matrix (Fin M₁) (Fin N) 𝕜} {X₂ : Matrix (Fin M₂) (Fin N) 𝕜}
    (hker : ∀ v : Fin N → 𝕜, X₁ *ᵥ v = 0 → X₂ *ᵥ v = 0 → v = 0) (i : Fin N) :
    (symDoubleWishart_isHermitian X₁ X₂).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(symDoubleWishart_posSemidef X₁ X₂).eigenvalues_nonneg i, ?_⟩
  set hA := symDoubleWishart_isHermitian X₁ X₂
  have h1_nonneg :=
    (one_sub_symDoubleWishart_posSemidef hker).re_dotProduct_nonneg ⇑(hA.eigenvectorBasis i)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    eigenvectorBasis_dotProduct_self hA i, map_sub, RCLike.one_re,
    ← hA.eigenvalues_eq i] at h1_nonneg
  linarith

/-- When both `X₁` and `X₂` have injective column multiplication, every spectral eigenvalue of
`symDoubleWishart X₁ X₂` lies strictly in `(0, 1)`. -/
theorem symDoubleWishart_eigenvalues_mem_Ioo {M₁ M₂ N : ℕ}
    {X₁ : Matrix (Fin M₁) (Fin N) 𝕜} (hX₁ : Function.Injective X₁.mulVec)
    {X₂ : Matrix (Fin M₂) (Fin N) 𝕜} (hX₂ : Function.Injective X₂.mulVec) (i : Fin N) :
    (symDoubleWishart_isHermitian X₁ X₂).eigenvalues i ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨(symDoubleWishart_posDef hX₁ X₂).eigenvalues_pos i, ?_⟩
  set hA := symDoubleWishart_isHermitian X₁ X₂
  have hu_ne : (⇑(hA.eigenvectorBasis i) : Fin N → 𝕜) ≠ 0 := by
    intro hzero
    have h1 := hA.eigenvectorBasis.orthonormal.1 i
    have hvec : hA.eigenvectorBasis i = 0 := by ext j; exact congrFun hzero j
    rw [hvec, norm_zero] at h1
    exact zero_ne_one h1
  have h1_pos := (one_sub_symDoubleWishart_posDef X₁ hX₂).re_dotProduct_pos hu_ne
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    eigenvectorBasis_dotProduct_self hA i, map_sub, RCLike.one_re,
    ← hA.eigenvalues_eq i] at h1_pos
  linarith

private theorem symDoubleWishart_eigenvector_real {M₁ M₂ N : ℕ}
    {X₁ : Matrix (Fin M₁) (Fin N) 𝕜} {X₂ : Matrix (Fin M₂) (Fin N) 𝕜}
    (hker : ∀ v : Fin N → 𝕜, X₁ *ᵥ v = 0 → X₂ *ᵥ v = 0 → v = 0)
    {μ : 𝕜} {v : Fin N → 𝕜} (hv_ne : v ≠ 0)
    (hv : doubleWishartMatrix X₁ X₂ *ᵥ v = μ • v) :
    let u : Fin N → 𝕜 := (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹ *ᵥ v
    u ≠ 0 ∧ 0 < RCLike.re (star u ⬝ᵥ u) ∧ μ = RCLike.ofReal (RCLike.re μ) ∧
      RCLike.re (star u ⬝ᵥ (symDoubleWishart X₁ X₂ *ᵥ u)) =
        RCLike.re μ * RCLike.re (star u ⬝ᵥ u) := by
  have hSdet := isUnit_det_of_isUnit (sqrt_wishartMatrix_sum_isUnit hker)
  set u : Fin N → 𝕜 := (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹ *ᵥ v
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hv_ne
    rw [← Matrix.one_mulVec v, ← Matrix.mul_nonsing_inv _ hSdet, ← Matrix.mulVec_mulVec]
    change CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂) *ᵥ u = 0
    rw [hu0, Matrix.mulVec_zero]
  have hcomm :
      (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹ * doubleWishartMatrix X₁ X₂ =
        symDoubleWishart X₁ X₂ * (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹ := by
    rw [← sqrt_conj_symDoubleWishart_eq_doubleWishartMatrix hker, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mul]
  have hu_eig : symDoubleWishart X₁ X₂ *ᵥ u = μ • u := by
    rw [show u = (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹ *ᵥ v from rfl,
      Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  have h1 : (1 : Matrix (Fin N) (Fin N) 𝕜).PosDef := Matrix.PosDef.one
  have hu_norm_pos : 0 < RCLike.re (star u ⬝ᵥ u) := by
    simpa [Matrix.one_mulVec] using h1.re_dotProduct_pos hu_ne
  have hu_norm_im : RCLike.im (star u ⬝ᵥ u) = 0 := by
    have hge := h1.posSemidef.dotProduct_mulVec_nonneg u
    simpa [Matrix.one_mulVec] using (RCLike.nonneg_iff.mp hge).2
  have hquad : star u ⬝ᵥ (symDoubleWishart X₁ X₂ *ᵥ u) = μ * (star u ⬝ᵥ u) := by
    rw [hu_eig, dotProduct_smul, smul_eq_mul]
  have hμ_im : RCLike.im μ = 0 := by
    have hge := (symDoubleWishart_posSemidef X₁ X₂).dotProduct_mulVec_nonneg u
    rw [hquad] at hge
    have him := (RCLike.nonneg_iff.mp hge).2
    rw [RCLike.mul_im, hu_norm_im, mul_zero, zero_add] at him
    exact (mul_eq_zero.mp him).resolve_right hu_norm_pos.ne'
  have hre : RCLike.re (star u ⬝ᵥ (symDoubleWishart X₁ X₂ *ᵥ u)) =
      RCLike.re μ * RCLike.re (star u ⬝ᵥ u) := by
    rw [hquad, RCLike.mul_re, hu_norm_im, mul_zero, sub_zero]
  exact ⟨hu_ne, hu_norm_pos, RCLike.ext (by simp) (by simp [hμ_im]), hre⟩

/-- Every eigenvalue `μ : 𝕜` of `doubleWishartMatrix X₁ X₂` (with eigenvector `v ≠ 0`) is real
(`μ = RCLike.ofReal z`) and satisfies `z ∈ [0, 1]`. -/
theorem doubleWishartMatrix_eigenvector_eigenvalue_mem_Icc {M₁ M₂ N : ℕ}
    {X₁ : Matrix (Fin M₁) (Fin N) 𝕜} {X₂ : Matrix (Fin M₂) (Fin N) 𝕜}
    (hker : ∀ v : Fin N → 𝕜, X₁ *ᵥ v = 0 → X₂ *ᵥ v = 0 → v = 0)
    {μ : 𝕜} {v : Fin N → 𝕜} (hv_ne : v ≠ 0)
    (hv : doubleWishartMatrix X₁ X₂ *ᵥ v = μ • v) :
    ∃ z ∈ Set.Icc (0 : ℝ) 1, μ = RCLike.ofReal z := by
  obtain ⟨_, hu_norm_pos, hμ_real, hre⟩ := symDoubleWishart_eigenvector_real hker hv_ne hv
  set u : Fin N → 𝕜 := (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹ *ᵥ v
  have hlow := (symDoubleWishart_posSemidef X₁ X₂).re_dotProduct_nonneg u
  rw [hre] at hlow
  have hhigh := (one_sub_symDoubleWishart_posSemidef hker).re_dotProduct_nonneg u
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, map_sub, hre] at hhigh
  exact ⟨RCLike.re μ, ⟨nonneg_of_mul_nonneg_left hlow hu_norm_pos, by nlinarith⟩, hμ_real⟩

/-- When both `X₁` and `X₂` have injective column multiplication, every eigenvalue `μ : 𝕜` of
`doubleWishartMatrix X₁ X₂` is real (`μ = RCLike.ofReal z`) and lies strictly in `(0, 1)`. -/
theorem doubleWishartMatrix_eigenvector_eigenvalue_mem_Ioo {M₁ M₂ N : ℕ}
    {X₁ : Matrix (Fin M₁) (Fin N) 𝕜} (hX₁ : Function.Injective X₁.mulVec)
    {X₂ : Matrix (Fin M₂) (Fin N) 𝕜} (hX₂ : Function.Injective X₂.mulVec)
    {μ : 𝕜} {v : Fin N → 𝕜} (hv_ne : v ≠ 0)
    (hv : doubleWishartMatrix X₁ X₂ *ᵥ v = μ • v) :
    ∃ z ∈ Set.Ioo (0 : ℝ) 1, μ = RCLike.ofReal z := by
  have hker : ∀ w : Fin N → 𝕜, X₁ *ᵥ w = 0 → X₂ *ᵥ w = 0 → w = 0 := fun _ hw₁ _ ↦
    hX₁ (hw₁.trans (Matrix.mulVec_zero X₁).symm)
  obtain ⟨hu_ne, hu_norm_pos, hμ_real, hre⟩ := symDoubleWishart_eigenvector_real hker hv_ne hv
  set u : Fin N → 𝕜 := (CFC.sqrt (wishartMatrix X₁ + wishartMatrix X₂))⁻¹ *ᵥ v
  have hlow := (symDoubleWishart_posDef hX₁ X₂).re_dotProduct_pos hu_ne
  rw [hre] at hlow
  have hhigh := (one_sub_symDoubleWishart_posDef X₁ hX₂).re_dotProduct_pos hu_ne
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, map_sub, hre] at hhigh
  exact ⟨RCLike.re μ, ⟨pos_of_mul_pos_left hlow hu_norm_pos.le, by nlinarith⟩, hμ_real⟩

/-- `Module.End.HasEigenvalue` formulation of `[0, 1]` eigenvalue confinement for
`doubleWishartMatrix X₁ X₂`. -/
theorem doubleWishartMatrix_hasEigenvalue_mem_Icc {M₁ M₂ N : ℕ}
    {X₁ : Matrix (Fin M₁) (Fin N) 𝕜} {X₂ : Matrix (Fin M₂) (Fin N) 𝕜}
    (hker : ∀ v : Fin N → 𝕜, X₁ *ᵥ v = 0 → X₂ *ᵥ v = 0 → v = 0) {μ : 𝕜}
    (heig : Module.End.HasEigenvalue (Matrix.mulVecLin (doubleWishartMatrix X₁ X₂)) μ) :
    ∃ z ∈ Set.Icc (0 : ℝ) 1, μ = RCLike.ofReal z := by
  rw [Module.End.hasEigenvalue_iff] at heig
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  exact doubleWishartMatrix_eigenvector_eigenvalue_mem_Icc hker hv_ne hv_mem

/-- `Module.End.HasEigenvalue` formulation of `(0, 1)` eigenvalue confinement when both `X₁`
and `X₂` have injective column multiplication. -/
theorem doubleWishartMatrix_hasEigenvalue_mem_Ioo {M₁ M₂ N : ℕ}
    {X₁ : Matrix (Fin M₁) (Fin N) 𝕜} (hX₁ : Function.Injective X₁.mulVec)
    {X₂ : Matrix (Fin M₂) (Fin N) 𝕜} (hX₂ : Function.Injective X₂.mulVec) {μ : 𝕜}
    (heig : Module.End.HasEigenvalue (Matrix.mulVecLin (doubleWishartMatrix X₁ X₂)) μ) :
    ∃ z ∈ Set.Ioo (0 : ℝ) 1, μ = RCLike.ofReal z := by
  rw [Module.End.hasEigenvalue_iff] at heig
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig
  rw [Module.End.mem_eigenspace_iff] at hv_mem
  exact doubleWishartMatrix_eigenvector_eigenvalue_mem_Ioo hX₁ hX₂ hv_ne hv_mem

end Wishart

/-! ### 4. Jacobi and Lorentzian Eigenvalue Transformations and Exponent Parameters -/

/-- Affine transformation `y = 1 - 2 z` mapping double-Wishart eigenvalues `z ∈ [0, 1]` to
Jacobi ensemble coordinates `y ∈ [-1, 1]`. -/
def jacobiFromDoubleWishart (z : ℝ) : ℝ :=
  1 - 2 * z

/-- Evaluation formula for `jacobiFromDoubleWishart`. -/
@[simp]
theorem jacobiFromDoubleWishart_apply (z : ℝ) :
    jacobiFromDoubleWishart z = 1 - 2 * z := by rfl

/-- Inverse coordinate map `x = y / √(1 - y²)` mapping Jacobi coordinates `y ∈ (-1, 1)` to
logarithmic ensemble eigenvalues `x ∈ ℝ`. -/
noncomputable def logEnsembleFromJacobi (y : ℝ) : ℝ :=
  y / Real.sqrt (1 - y ^ 2)

/-- Evaluation formula for `logEnsembleFromJacobi`. -/
@[simp]
theorem logEnsembleFromJacobi_apply (y : ℝ) :
    logEnsembleFromJacobi y = y / Real.sqrt (1 - y ^ 2) := by rfl

/-- Composite map from double-Wishart eigenvalues `z ∈ (0, 1)` to logarithmic ensemble
eigenvalues `x = logEnsembleFromJacobi (jacobiFromDoubleWishart z) ∈ ℝ`. -/
noncomputable def logEnsembleFromDoubleWishart (z : ℝ) : ℝ :=
  logEnsembleFromJacobi (jacobiFromDoubleWishart z)

/-- Evaluation formula for `logEnsembleFromDoubleWishart`. -/
@[simp]
theorem logEnsembleFromDoubleWishart_apply (z : ℝ) :
    logEnsembleFromDoubleWishart z = logEnsembleFromJacobi (jacobiFromDoubleWishart z) := by rfl

/-- `z ∈ [0, 1]` if and only if `jacobiFromDoubleWishart z ∈ [-1, 1]`. -/
theorem jacobiFromDoubleWishart_mem_Icc_iff (z : ℝ) :
    z ∈ Set.Icc (0 : ℝ) 1 ↔ jacobiFromDoubleWishart z ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [Set.mem_Icc, jacobiFromDoubleWishart_apply]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- `z ∈ (0, 1)` if and only if `jacobiFromDoubleWishart z ∈ (-1, 1)`. -/
theorem jacobiFromDoubleWishart_mem_Ioo_iff (z : ℝ) :
    z ∈ Set.Ioo (0 : ℝ) 1 ↔ jacobiFromDoubleWishart z ∈ Set.Ioo (-1 : ℝ) 1 := by
  simp only [Set.mem_Ioo, jacobiFromDoubleWishart_apply]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Explicit algebraic formula `x = (1 - 2z) / (2 √(z (1 - z)))` for `z ∈ (0, 1)`. -/
theorem logEnsembleFromDoubleWishart_eq_of_mem_Ioo {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    logEnsembleFromDoubleWishart z = (1 - 2 * z) / (2 * Real.sqrt (z * (1 - z))) := by
  have hz_prod : 0 ≤ z * (1 - z) := by nlinarith [hz.1, hz.2]
  have hid : 1 - (1 - 2 * z) ^ 2 = 4 * (z * (1 - z)) := by ring
  rw [logEnsembleFromDoubleWishart_apply, logEnsembleFromJacobi_apply,
    jacobiFromDoubleWishart_apply, hid,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]

/-- Applying the forward transformation `x ↦ x / √(1 + x²)` to `x = logEnsembleFromDoubleWishart z`
recovers the Jacobi coordinate `y = jacobiFromDoubleWishart z` for every `z ∈ (0, 1)`. -/
theorem logEnsembleFromDoubleWishart_forward_eq {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    logEnsembleFromDoubleWishart z / Real.sqrt (1 + (logEnsembleFromDoubleWishart z) ^ 2) =
      jacobiFromDoubleWishart z := by
  have hy : jacobiFromDoubleWishart z ∈ Set.Ioo (-1 : ℝ) 1 :=
    (jacobiFromDoubleWishart_mem_Ioo_iff z).mp hz
  set y := jacobiFromDoubleWishart z
  have hy2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have hsqrt_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hy2
  have hx_eq : logEnsembleFromDoubleWishart z = y / Real.sqrt (1 - y ^ 2) := rfl
  have h1x2 : 1 + (y / Real.sqrt (1 - y ^ 2)) ^ 2 = (1 - y ^ 2)⁻¹ := by
    rw [div_pow, Real.sq_sqrt hy2.le]
    field_simp [hy2.ne']
    ring
  rw [hx_eq, h1x2, Real.sqrt_inv, div_inv_eq_mul, div_mul_cancel₀ y hsqrt_pos.ne']

/-- End-to-end spectral mapping: every eigenvalue `μ` of `doubleWishartMatrix X₁ X₂` (with
injective `X₁.mulVec` and `X₂.mulVec`) corresponds to `z ∈ (0, 1)`, Jacobi coordinate
`y = 1 - 2 z ∈ (-1, 1)`, and logarithmic ensemble coordinate `x = y / √(1 - y²)`. -/
theorem doubleWishartMatrix_transformed_eigenvalue {𝕜 : Type*} [RCLike 𝕜] {M₁ M₂ N : ℕ}
    {X₁ : Matrix (Fin M₁) (Fin N) 𝕜} (hX₁ : Function.Injective X₁.mulVec)
    {X₂ : Matrix (Fin M₂) (Fin N) 𝕜} (hX₂ : Function.Injective X₂.mulVec) {μ : 𝕜}
    (heig : Module.End.HasEigenvalue (Matrix.mulVecLin (doubleWishartMatrix X₁ X₂)) μ) :
    ∃ z ∈ Set.Ioo (0 : ℝ) 1,
      μ = RCLike.ofReal z ∧
        jacobiFromDoubleWishart z ∈ Set.Ioo (-1 : ℝ) 1 ∧
        logEnsembleFromDoubleWishart z / Real.sqrt (1 + (logEnsembleFromDoubleWishart z) ^ 2) =
          jacobiFromDoubleWishart z := by
  obtain ⟨z, hz, hμ⟩ := doubleWishartMatrix_hasEigenvalue_mem_Ioo hX₁ hX₂ heig
  exact ⟨z, hz, hμ, (jacobiFromDoubleWishart_mem_Ioo_iff z).mp hz,
    logEnsembleFromDoubleWishart_forward_eq hz⟩

/-- Corrected Jacobi exponent parameter `a = M - N + 1 - 2 / β` for a Wishart block of size
`M × N` at Dyson index `β`. -/
noncomputable def jacobiParam (β : ℝ) (M N : ℕ) : ℝ :=
  (M : ℝ) - (N : ℝ) + 1 - 2 / β

/-- Evaluation formula for `jacobiParam`. -/
@[simp]
theorem jacobiParam_apply (β : ℝ) (M N : ℕ) :
    jacobiParam β M N = (M : ℝ) - (N : ℝ) + 1 - 2 / β := by rfl

/-- For `2 / β < M - N + 2`, the Jacobi exponent `jacobiParam β M N` strictly exceeds `-1`,
satisfying the integrability condition `a > -1, b > -1`. -/
theorem neg_one_lt_jacobiParam {β : ℝ} {M N : ℕ}
    (h : 2 / β < (M : ℝ) - (N : ℝ) + 2) : -1 < jacobiParam β M N := by
  rw [jacobiParam_apply]; linarith

/-- For any Dyson index `β > 1` (covering `β ∈ {2, 4}`) and `M ≥ N`, `-1 < jacobiParam β M N`. -/
theorem neg_one_lt_jacobiParam_of_one_lt {β : ℝ} (hβ : 1 < β) {M N : ℕ} (hNM : N ≤ M) :
    -1 < jacobiParam β M N := by
  refine neg_one_lt_jacobiParam ?_
  have hMN : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hNM
  have h2β : 2 / β < 2 := by rw [div_lt_iff₀ (zero_lt_one.trans hβ)]; linarith
  linarith

/-- For any Dyson index `β ≥ 1` (covering `β ∈ {1, 2, 4}`) and `M ≥ N + 1`,
`-1 < jacobiParam β M N`. -/
theorem neg_one_lt_jacobiParam_of_one_le {β : ℝ} (hβ : 1 ≤ β) {M N : ℕ} (hNM : N + 1 ≤ M) :
    -1 < jacobiParam β M N := by
  refine neg_one_lt_jacobiParam ?_
  have hMN : (N : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hNM
  have h2β : 2 / β ≤ 2 := by rw [div_le_iff₀ (zero_lt_one.trans_le hβ)]; linarith
  linarith

/-- At `β = 2` and `M = N + 1`, the Jacobi exponent evaluates to `jacobiParam 2 (N + 1) N = 1`. -/
theorem jacobiParam_two_succ (N : ℕ) : jacobiParam 2 (N + 1) N = 1 := by
  rw [jacobiParam_apply]; push_cast; ring

/-- At `β = 2` and `M₁ = M₂ = N + 1` (giving `a = b = 1`), the Jacobi ensemble weight
`(1 - y)^{a β / 2} (1 + y)^{b β / 2}` equals `(1 - y)(1 + y) = 1 - y²`. -/
theorem jacobiWeight_at_two_succ (N : ℕ) (y : ℝ) :
    (1 - y) ^ (jacobiParam 2 (N + 1) N * 2 / 2) *
      (1 + y) ^ (jacobiParam 2 (N + 1) N * 2 / 2) = 1 - y ^ 2 := by
  rw [jacobiParam_two_succ]; norm_num; ring

/-- Printed Jacobi exponent parameter formula `N - M + 1 - 2 / β` in Section 4 of the source. -/
noncomputable def printedJacobiParam (β : ℝ) (M N : ℕ) : ℝ :=
  (N : ℝ) - (M : ℝ) + 1 - 2 / β

/-- Evaluation formula for `printedJacobiParam`. -/
@[simp]
theorem printedJacobiParam_apply (β : ℝ) (M N : ℕ) :
    printedJacobiParam β M N = (N : ℝ) - (M : ℝ) + 1 - 2 / β := by rfl

/-- Erratum witness (boundary case `M = N + 1, β = 2`): the printed formula evaluates to
`printedJacobiParam 2 (N + 1) N = -1`, violating the strict inequality `a > -1`. -/
theorem printedJacobiParam_two_succ (N : ℕ) : printedJacobiParam 2 (N + 1) N = -1 := by
  rw [printedJacobiParam_apply]; push_cast; ring

/-- Erratum witness (`M = N + 2 ≥ N, β = 2`): the printed formula evaluates to
`printedJacobiParam 2 (N + 2) N = -2 < -1`, violating `a > -1`. -/
theorem printedJacobiParam_two_add_two_lt_neg_one (N : ℕ) :
    printedJacobiParam 2 (N + 2) N = -2 ∧ printedJacobiParam 2 (N + 2) N < -1 := by
  rw [printedJacobiParam_apply]; push_cast; constructor <;> linarith

end Papers.arxiv_2211_07594

end
