module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. B. Watson, Z. E. Musielak, "On The
   Physical Non-Equivalence of Chiral Bases", arXiv:2211.16411 (v1),
   https://arxiv.org/abs/2211.16411. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Dirac Algebra and Chiral Rotations

This module defines the Minkowski metric with mostly-minus signature `(+,-,-,-)`, the Minkowski
inner product, the abstract Clifford algebra structure `DiracMatrices`, the chirality matrix `γ5`,
an involution matrix exponential Euler formula, unitary chiral rotations `chiralRotation` and mass
phase factors `chiralFactor`, and the standard Dirac representation `diracGamma` constructed from
`TauCeti.pauli`, all under standard Lean axioms.

## Main declarations

* `minkowskiDiag`, `minkowskiMetric`, `minkowskiInner`, `spatialNormSq`
* `DiracMatrices`, `γ5`, `γ5_def`, `γ5_sq`, `γ5_isHermitian`, `γ5_anticomm`
* `exp_smul_of_sq_eq_one`, `exp_mul_I_of_sq_eq_one`, `exp_neg_mul_I_of_sq_eq_one`
* `chiralFactor`, `chiralRotation`, `chiralRotation_unitary`, `γ_mul_chiralRotation`
* `diracGamma`: concrete Dirac representation built from `TauCeti.pauli`

## Source correspondence

* Section 2 (, `main.tex:44-50`, `arXiv:2211.16411v1`): chiral factor
  `chiralFactor`.
* Section 3 (`main.tex:96-101` and Footnote 1, `arXiv:2211.16411v1`): unitary chiral rotation
  `chiralRotation` acting on bi-spinors with fixed Clifford generators `DiracMatrices`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_16411

open Matrix

/-! ## Minkowski metric and inner product -/

/-- The diagonal entries `(1, -1, -1, -1)` of the Minkowski metric in `(+,-,-,-)` signature. -/
def minkowskiDiag : Fin 4 → ℝ := ![1, -1, -1, -1]

/-- Defining equation for `minkowskiDiag`. -/
theorem minkowskiDiag_def : minkowskiDiag = ![1, -1, -1, -1] := by rfl

/-- Evaluation of `minkowskiDiag` at index `μ`. -/
theorem minkowskiDiag_apply (μ : Fin 4) : minkowskiDiag μ = ![1, -1, -1, -1] μ := by rfl

/-- Temporal component of `minkowskiDiag`. -/
@[simp]
theorem minkowskiDiag_zero : minkowskiDiag 0 = 1 := by rfl

/-- Spatial components of `minkowskiDiag`. -/
@[simp]
theorem minkowskiDiag_succ (i : Fin 3) : minkowskiDiag i.succ = -1 := by
  fin_cases i <;> rfl

/-- First spatial component of `minkowskiDiag`. -/
theorem minkowskiDiag_one : minkowskiDiag 1 = -1 := by rfl

/-- Second spatial component of `minkowskiDiag`. -/
theorem minkowskiDiag_two : minkowskiDiag 2 = -1 := by rfl

/-- Third spatial component of `minkowskiDiag`. -/
theorem minkowskiDiag_three : minkowskiDiag 3 = -1 := by rfl

/-- Each diagonal entry of the Minkowski metric squares to `1`. -/
@[simp]
theorem minkowskiDiag_mul_self (μ : Fin 4) : minkowskiDiag μ * minkowskiDiag μ = 1 := by
  fin_cases μ <;> norm_num [minkowskiDiag_apply]

/-- Square of each diagonal entry of the Minkowski metric. -/
@[simp]
theorem minkowskiDiag_sq (μ : Fin 4) : minkowskiDiag μ ^ 2 = 1 := by
  rw [sq, minkowskiDiag_mul_self]

/-- The Minkowski metric tensor `η_{μν}` with signature `(+,-,-,-)`. -/
def minkowskiMetric (μ ν : Fin 4) : ℝ := if μ = ν then minkowskiDiag μ else 0

/-- Unapplied defining equation for `minkowskiMetric`. -/
theorem minkowskiMetric_def :
    minkowskiMetric = fun μ ν ↦ if μ = ν then minkowskiDiag μ else 0 := by rfl

/-- Evaluation of `minkowskiMetric`. -/
theorem minkowskiMetric_apply (μ ν : Fin 4) :
    minkowskiMetric μ ν = if μ = ν then minkowskiDiag μ else 0 := by rfl

/-- Diagonal entry of the Minkowski metric. -/
@[simp]
theorem minkowskiMetric_self (μ : Fin 4) : minkowskiMetric μ μ = minkowskiDiag μ := by
  simp [minkowskiMetric_apply]

/-- Off-diagonal entries of the Minkowski metric vanish. -/
@[simp]
theorem minkowskiMetric_of_ne {μ ν : Fin 4} (h : μ ≠ ν) : minkowskiMetric μ ν = 0 := by
  simp [minkowskiMetric_apply, h]

/-- Symmetry of the Minkowski metric tensor. -/
theorem minkowskiMetric_symm (μ ν : Fin 4) : minkowskiMetric μ ν = minkowskiMetric ν μ := by
  by_cases h : μ = ν
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- The Minkowski inner product `p ⋅ x = p₀ x₀ - p₁ x₁ - p₂ x₂ - p₃ x₃`. -/
def minkowskiInner (p x : Fin 4 → ℝ) : ℝ := ∑ μ : Fin 4, minkowskiDiag μ * p μ * x μ

/-- Unapplied defining equation for `minkowskiInner`. -/
theorem minkowskiInner_def :
    minkowskiInner = fun p x ↦ ∑ μ : Fin 4, minkowskiDiag μ * p μ * x μ := by rfl

/-- Evaluation of `minkowskiInner`. -/
theorem minkowskiInner_apply (p x : Fin 4 → ℝ) :
    minkowskiInner p x = ∑ μ : Fin 4, minkowskiDiag μ * p μ * x μ := by rfl

/-- Split form of the Minkowski inner product into temporal minus spatial terms. -/
theorem minkowskiInner_eq_sub (p x : Fin 4 → ℝ) :
    minkowskiInner p x = p 0 * x 0 - ∑ i : Fin 3, p i.succ * x i.succ := by
  rw [minkowskiInner_apply, Fin.sum_univ_succ]
  simp [Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Symmetry of the Minkowski inner product. -/
theorem minkowskiInner_comm (p x : Fin 4 → ℝ) : minkowskiInner p x = minkowskiInner x p := by
  simp only [minkowskiInner_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-- Left additivity of the Minkowski inner product. -/
theorem minkowskiInner_add_left (p q x : Fin 4 → ℝ) :
    minkowskiInner (p + q) x = minkowskiInner p x + minkowskiInner q x := by
  simp only [minkowskiInner_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-- Right additivity of the Minkowski inner product. -/
theorem minkowskiInner_add_right (p x y : Fin 4 → ℝ) :
    minkowskiInner p (x + y) = minkowskiInner p x + minkowskiInner p y := by
  simp only [minkowskiInner_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-- Left scalar linearity of the Minkowski inner product. -/
theorem minkowskiInner_smul_left (c : ℝ) (p x : Fin 4 → ℝ) :
    minkowskiInner (c • p) x = c * minkowskiInner p x := by
  simp only [minkowskiInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-- Right scalar linearity of the Minkowski inner product. -/
theorem minkowskiInner_smul_right (c : ℝ) (p x : Fin 4 → ℝ) :
    minkowskiInner p (c • x) = c * minkowskiInner p x := by
  simp only [minkowskiInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-- Left negation for the Minkowski inner product. -/
theorem minkowskiInner_neg_left (p x : Fin 4 → ℝ) :
    minkowskiInner (-p) x = -minkowskiInner p x := by
  simpa using minkowskiInner_smul_left (-1) p x

/-- Right negation for the Minkowski inner product. -/
theorem minkowskiInner_neg_right (p x : Fin 4 → ℝ) :
    minkowskiInner p (-x) = -minkowskiInner p x := by
  simpa using minkowskiInner_smul_right (-1) p x

/-- Vanishing of the Minkowski inner product with zero on the left. -/
@[simp]
theorem minkowskiInner_zero_left (x : Fin 4 → ℝ) : minkowskiInner 0 x = 0 := by
  simp [minkowskiInner_apply]

/-- Vanishing of the Minkowski inner product with zero on the right. -/
@[simp]
theorem minkowskiInner_zero_right (p : Fin 4 → ℝ) : minkowskiInner p 0 = 0 := by
  simp [minkowskiInner_apply]

/-- Minkowski inner product with a rest-frame 4-momentum `(m, 0, 0, 0)`. -/
theorem minkowskiInner_rest (m : ℝ) (x : Fin 4 → ℝ) :
    minkowskiInner ![m, 0, 0, 0] x = m * x 0 := by
  rw [minkowskiInner_eq_sub]
  simp [Fin.sum_univ_three]

/-- Minkowski inner product when all spatial components of the first vector vanish. -/
theorem minkowskiInner_eq_of_spatial_zero {p x : Fin 4 → ℝ} (hp : ∀ i : Fin 3, p i.succ = 0) :
    minkowskiInner p x = p 0 * x 0 := by
  rw [minkowskiInner_eq_sub]
  simp [hp]

/-- Squared Euclidean norm `|p|² = p₁² + p₂² + p₃²` of the spatial components of a 4-vector. -/
def spatialNormSq (p : Fin 4 → ℝ) : ℝ := ∑ i : Fin 3, p i.succ ^ 2

/-- Unapplied defining equation for `spatialNormSq`. -/
theorem spatialNormSq_def : spatialNormSq = fun p ↦ ∑ i : Fin 3, p i.succ ^ 2 := by rfl

/-- Evaluation of `spatialNormSq`. -/
theorem spatialNormSq_apply (p : Fin 4 → ℝ) :
    spatialNormSq p = ∑ i : Fin 3, p i.succ ^ 2 := by rfl

/-- Nonnegativity of the spatial squared norm. -/
theorem spatialNormSq_nonneg (p : Fin 4 → ℝ) : 0 ≤ spatialNormSq p :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (p i.succ)

/-- Minkowski self-inner product expressed as `p₀² - |p|²`. -/
theorem minkowskiInner_self_eq (p : Fin 4 → ℝ) :
    minkowskiInner p p = p 0 ^ 2 - spatialNormSq p := by
  rw [minkowskiInner_eq_sub, spatialNormSq_apply, sq]
  simp [sq]

/-! ## Clifford algebra and Dirac matrices -/

/-- A 4-dimensional complex Dirac representation satisfying the Clifford anticommutation
relations for `minkowskiMetric` together with standard Hermiticity conditions. -/
@[ext]
structure DiracMatrices where
  /-- The four gamma matrices `γ⁰, γ¹, γ², γ³`. -/
  γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  /-- The Clifford anticommutation relations `{γ^μ, γ^ν} = 2 η^{μν} I`. -/
  clifford : ∀ μ ν : Fin 4,
    γ μ * γ ν + γ ν * γ μ =
      ((2 * minkowskiMetric μ ν : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
  /-- `γ⁰` is Hermitian. -/
  hermitian_zero : (γ 0).IsHermitian
  /-- Spatial gamma matrices `γⁱ` are anti-Hermitian. -/
  antihermitian_spatial : ∀ i : Fin 3, (γ i.succ)ᴴ = -γ i.succ

namespace DiracMatrices

/-- `(γ⁰)² = 1`. -/
theorem γ_sq_zero (d : DiracMatrices) : d.γ 0 * d.γ 0 = 1 := by
  have h := d.clifford 0 0
  rw [minkowskiMetric_self, minkowskiDiag_zero, mul_one] at h
  have h2 : (2 : ℂ) • (d.γ 0 * d.γ 0) = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    simpa [two_smul] using h
  exact smul_right_injective (Matrix (Fin 4) (Fin 4) ℂ) (by norm_num : (2 : ℂ) ≠ 0) h2

/-- `(γⁱ)² = -1` for spatial indices `i : Fin 3`. -/
theorem γ_sq_succ (d : DiracMatrices) (i : Fin 3) : d.γ i.succ * d.γ i.succ = -1 := by
  have h := d.clifford i.succ i.succ
  rw [minkowskiMetric_self, minkowskiDiag_succ] at h
  have h2 : (2 : ℂ) • (d.γ i.succ * d.γ i.succ) = (2 : ℂ) • (-1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    simpa [two_smul, smul_neg] using h
  exact smul_right_injective (Matrix (Fin 4) (Fin 4) ℂ) (by norm_num : (2 : ℂ) ≠ 0) h2

/-- `(γ^μ)² = η_{μμ} I` for any `μ : Fin 4`. -/
theorem γ_mul_γ_self (d : DiracMatrices) (μ : Fin 4) :
    d.γ μ * d.γ μ = (minkowskiDiag μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · simp [d.γ_sq_zero]
  · simp [d.γ_sq_succ]

/-- Distinct gamma matrices anticommute: `γ^μ γ^ν = -γ^ν γ^μ` for `μ ≠ ν`. -/
theorem γ_anticomm_ne (d : DiracMatrices) {μ ν : Fin 4} (h : μ ≠ ν) :
    d.γ μ * d.γ ν = -(d.γ ν * d.γ μ) := by
  have hc := d.clifford μ ν
  rw [minkowskiMetric_of_ne h] at hc
  simp only [mul_zero, Complex.ofReal_zero, zero_smul] at hc
  exact eq_neg_of_add_eq_zero_left hc

/-- Every gamma matrix is invertible (`IsUnit`). -/
theorem γ_isUnit (d : DiracMatrices) (μ : Fin 4) : IsUnit (d.γ μ) := by
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · exact ⟨⟨d.γ 0, d.γ 0, d.γ_sq_zero, d.γ_sq_zero⟩, rfl⟩
  · refine ⟨⟨d.γ i.succ, -d.γ i.succ, ?_, ?_⟩, rfl⟩
    · rw [mul_neg, d.γ_sq_succ, neg_neg]
    · rw [neg_mul, d.γ_sq_succ, neg_neg]

/-- `(γ⁰)ᴴ = γ⁰`. -/
@[simp]
theorem γ_conjTranspose_zero (d : DiracMatrices) : (d.γ 0)ᴴ = d.γ 0 :=
  d.hermitian_zero.eq

/-- `(γⁱ)ᴴ = -γⁱ` for spatial indices `i : Fin 3`. -/
@[simp]
theorem γ_conjTranspose_succ (d : DiracMatrices) (i : Fin 3) : (d.γ i.succ)ᴴ = -d.γ i.succ :=
  d.antihermitian_spatial i

/-- Dirac Hermiticity relation `(γ^μ)ᴴ γ⁰ = γ⁰ γ^μ`. -/
theorem γ_conjTranspose_mul_γ_zero (d : DiracMatrices) (μ : Fin 4) :
    (d.γ μ)ᴴ * d.γ 0 = d.γ 0 * d.γ μ := by
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · rw [d.γ_conjTranspose_zero]
  · rw [d.γ_conjTranspose_succ, neg_mul, d.γ_anticomm_ne (Fin.succ_ne_zero i), neg_neg]

end DiracMatrices

/-! ## The chirality matrix `γ5` -/

/-- The chirality matrix `γ⁵ = i γ⁰ γ¹ γ² γ³`. -/
def γ5 (d : DiracMatrices) : Matrix (Fin 4) (Fin 4) ℂ :=
  Complex.I • (d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3)

/-- Unapplied defining equation for `γ5`. -/
theorem γ5_def : γ5 = fun d ↦ Complex.I • (d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3) := by rfl

/-- Evaluation of `γ5`. -/
theorem γ5_apply (d : DiracMatrices) :
    γ5 d = Complex.I • (d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3) := by rfl

private theorem swap_adj1 (a : Matrix (Fin 4) (Fin 4) ℂ) {b c : Matrix (Fin 4) (Fin 4) ℂ}
    (h : b * c = -(c * b)) : a * b * c = -(a * c * b) := by
  rw [Matrix.mul_assoc a b c, h, Matrix.mul_neg, ← Matrix.mul_assoc]

private theorem swap_adj2 (a : Matrix (Fin 4) (Fin 4) ℂ) {b c : Matrix (Fin 4) (Fin 4) ℂ}
    (d : Matrix (Fin 4) (Fin 4) ℂ) (h : b * c = -(c * b)) :
    a * b * c * d = -(a * c * b * d) := by
  rw [swap_adj1 a h, Matrix.neg_mul]

/-- `(γ⁵)² = 1`. -/
@[simp]
theorem γ5_sq (d : DiracMatrices) : γ5 d * γ5 d = 1 := by
  have h01 : d.γ 1 * d.γ 0 = -(d.γ 0 * d.γ 1) := d.γ_anticomm_ne (by decide)
  have h02 : d.γ 2 * d.γ 0 = -(d.γ 0 * d.γ 2) := d.γ_anticomm_ne (by decide)
  have h03 : d.γ 3 * d.γ 0 = -(d.γ 0 * d.γ 3) := d.γ_anticomm_ne (by decide)
  have h12 : d.γ 2 * d.γ 1 = -(d.γ 1 * d.γ 2) := d.γ_anticomm_ne (by decide)
  have h13 : d.γ 3 * d.γ 1 = -(d.γ 1 * d.γ 3) := d.γ_anticomm_ne (by decide)
  have h23 : d.γ 3 * d.γ 2 = -(d.γ 2 * d.γ 3) := d.γ_anticomm_ne (by decide)
  have h00 : d.γ 0 * d.γ 0 = 1 := d.γ_sq_zero
  have h11 : d.γ 1 * d.γ 1 = -1 := d.γ_sq_succ 0
  have h22 : d.γ 2 * d.γ 2 = -1 := d.γ_sq_succ 1
  have h33 : d.γ 3 * d.γ 3 = -1 := d.γ_sq_succ 2
  have hprod :
      (d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3) * (d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3) = -1 := by
    calc
      (d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3) * (d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3)
          = d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3 * d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3 := by
            simp only [Matrix.mul_assoc]
      _ = -(d.γ 0 * d.γ 1 * d.γ 2 * d.γ 0 * d.γ 3 * d.γ 1 * d.γ 2 * d.γ 3) := by
            rw [swap_adj2 (d.γ 0 * d.γ 1 * d.γ 2) (d.γ 1) h03]
            simp only [Matrix.neg_mul]
      _ = d.γ 0 * d.γ 1 * d.γ 0 * d.γ 2 * d.γ 3 * d.γ 1 * d.γ 2 * d.γ 3 := by
            rw [swap_adj2 (d.γ 0 * d.γ 1) (d.γ 3) h02]
            simp only [Matrix.neg_mul, neg_neg]
      _ = -(d.γ 0 * d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3 * d.γ 1 * d.γ 2 * d.γ 3) := by
            rw [swap_adj2 (d.γ 0) (d.γ 2) h01]
            simp only [Matrix.neg_mul]
      _ = -(d.γ 1 * d.γ 2 * d.γ 3 * d.γ 1 * d.γ 2 * d.γ 3) := by
            rw [h00, Matrix.one_mul]
      _ = d.γ 1 * d.γ 2 * d.γ 1 * d.γ 3 * d.γ 2 * d.γ 3 := by
            rw [swap_adj2 (d.γ 1 * d.γ 2) (d.γ 2) h13, Matrix.neg_mul, neg_neg]
      _ = -(d.γ 1 * d.γ 1 * d.γ 2 * d.γ 3 * d.γ 2 * d.γ 3) := by
            rw [swap_adj2 (d.γ 1) (d.γ 3) h12, Matrix.neg_mul, Matrix.neg_mul]
      _ = d.γ 2 * d.γ 3 * d.γ 2 * d.γ 3 := by
            rw [h11, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.neg_mul,
              Matrix.neg_mul, neg_neg]
      _ = -(d.γ 2 * d.γ 2 * d.γ 3 * d.γ 3) := by
            rw [swap_adj2 (d.γ 2) (d.γ 3) h23]
      _ = -1 := by
            rw [h22, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mul, neg_neg, h33]
  rw [γ5_apply, smul_mul_smul_comm, Complex.I_mul_I, hprod]
  simp

/-- `γ⁵` is Hermitian. -/
theorem γ5_isHermitian (d : DiracMatrices) : (γ5 d).IsHermitian := by
  have h01 : d.γ 1 * d.γ 0 = -(d.γ 0 * d.γ 1) := d.γ_anticomm_ne (by decide)
  have h02 : d.γ 2 * d.γ 0 = -(d.γ 0 * d.γ 2) := d.γ_anticomm_ne (by decide)
  have h03 : d.γ 3 * d.γ 0 = -(d.γ 0 * d.γ 3) := d.γ_anticomm_ne (by decide)
  have h12 : d.γ 2 * d.γ 1 = -(d.γ 1 * d.γ 2) := d.γ_anticomm_ne (by decide)
  have h13 : d.γ 3 * d.γ 1 = -(d.γ 1 * d.γ 3) := d.γ_anticomm_ne (by decide)
  have h23 : d.γ 3 * d.γ 2 = -(d.γ 2 * d.γ 3) := d.γ_anticomm_ne (by decide)
  have hrev :
      d.γ 3 * d.γ 2 * d.γ 1 * d.γ 0 = d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3 := by
    calc
      d.γ 3 * d.γ 2 * d.γ 1 * d.γ 0
          = -(d.γ 3 * d.γ 2 * d.γ 0 * d.γ 1) := swap_adj1 (d.γ 3 * d.γ 2) h01
      _ = d.γ 3 * d.γ 0 * d.γ 2 * d.γ 1 := by
            rw [swap_adj2 (d.γ 3) (d.γ 1) h02, neg_neg]
      _ = -(d.γ 0 * d.γ 3 * d.γ 2 * d.γ 1) := by
            rw [h03, Matrix.neg_mul, Matrix.neg_mul]
      _ = d.γ 0 * d.γ 3 * d.γ 1 * d.γ 2 := by
            rw [swap_adj1 (d.γ 0 * d.γ 3) h12, neg_neg]
      _ = -(d.γ 0 * d.γ 1 * d.γ 3 * d.γ 2) := by
            rw [swap_adj2 (d.γ 0) (d.γ 2) h13]
      _ = d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3 := by
            rw [swap_adj1 (d.γ 0 * d.γ 1) h23, neg_neg]
  have hc0 := d.γ_conjTranspose_zero
  have hc1 : (d.γ 1)ᴴ = -d.γ 1 := d.γ_conjTranspose_succ 0
  have hc2 : (d.γ 2)ᴴ = -d.γ 2 := d.γ_conjTranspose_succ 1
  have hc3 : (d.γ 3)ᴴ = -d.γ 3 := d.γ_conjTranspose_succ 2
  rw [IsHermitian, γ5_apply, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_mul, hc0, hc1, hc2, hc3]
  simp only [Complex.star_def, Complex.conj_I, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_smul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hrev, smul_neg, neg_neg]

/-- `(γ⁵)ᴴ = γ⁵`. -/
@[simp]
theorem γ5_conjTranspose (d : DiracMatrices) : (γ5 d)ᴴ = γ5 d :=
  (γ5_isHermitian d).eq

/-- `γ⁵` anticommutes with every gamma matrix: `γ⁵ γ^μ = -γ^μ γ⁵`. -/
theorem γ5_anticomm (d : DiracMatrices) (μ : Fin 4) : γ5 d * d.γ μ = -(d.γ μ * γ5 d) := by
  have h03 : d.γ 3 * d.γ 0 = -(d.γ 0 * d.γ 3) := d.γ_anticomm_ne (by decide)
  have h02 : d.γ 2 * d.γ 0 = -(d.γ 0 * d.γ 2) := d.γ_anticomm_ne (by decide)
  have h01 : d.γ 1 * d.γ 0 = -(d.γ 0 * d.γ 1) := d.γ_anticomm_ne (by decide)
  have h13 : d.γ 3 * d.γ 1 = -(d.γ 1 * d.γ 3) := d.γ_anticomm_ne (by decide)
  have h12 : d.γ 2 * d.γ 1 = -(d.γ 1 * d.γ 2) := d.γ_anticomm_ne (by decide)
  have h10 : d.γ 0 * d.γ 1 = -(d.γ 1 * d.γ 0) := d.γ_anticomm_ne (by decide)
  have h23 : d.γ 3 * d.γ 2 = -(d.γ 2 * d.γ 3) := d.γ_anticomm_ne (by decide)
  have h21 : d.γ 1 * d.γ 2 = -(d.γ 2 * d.γ 1) := d.γ_anticomm_ne (by decide)
  have h20 : d.γ 0 * d.γ 2 = -(d.γ 2 * d.γ 0) := d.γ_anticomm_ne (by decide)
  have h32 : d.γ 2 * d.γ 3 = -(d.γ 3 * d.γ 2) := d.γ_anticomm_ne (by decide)
  have h31 : d.γ 1 * d.γ 3 = -(d.γ 3 * d.γ 1) := d.γ_anticomm_ne (by decide)
  have h30 : d.γ 0 * d.γ 3 = -(d.γ 3 * d.γ 0) := d.γ_anticomm_ne (by decide)
  rw [γ5_apply, smul_mul_assoc, mul_smul_comm, ← smul_neg]
  congr 1
  fin_cases μ
  · calc
      d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3 * d.γ 0
          = -(d.γ 0 * d.γ 1 * d.γ 2 * d.γ 0 * d.γ 3) :=
            swap_adj1 (d.γ 0 * d.γ 1 * d.γ 2) h03
      _ = d.γ 0 * d.γ 1 * d.γ 0 * d.γ 2 * d.γ 3 := by
            rw [swap_adj2 (d.γ 0 * d.γ 1) (d.γ 3) h02, neg_neg]
      _ = -(d.γ 0 * d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3) := by
            rw [swap_adj2 (d.γ 0) (d.γ 2) h01, Matrix.neg_mul]
      _ = -(d.γ 0 * (d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3)) := by
            simp only [Matrix.mul_assoc]
  · calc
      d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3 * d.γ 1
          = -(d.γ 0 * d.γ 1 * d.γ 2 * d.γ 1 * d.γ 3) :=
            swap_adj1 (d.γ 0 * d.γ 1 * d.γ 2) h13
      _ = d.γ 0 * d.γ 1 * d.γ 1 * d.γ 2 * d.γ 3 := by
            rw [swap_adj2 (d.γ 0 * d.γ 1) (d.γ 3) h12, neg_neg]
      _ = -(d.γ 1 * d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3) := by
            rw [h10, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul]
      _ = -(d.γ 1 * (d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3)) := by
            simp only [Matrix.mul_assoc]
  · calc
      d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3 * d.γ 2
          = -(d.γ 0 * d.γ 1 * d.γ 2 * d.γ 2 * d.γ 3) :=
            swap_adj1 (d.γ 0 * d.γ 1 * d.γ 2) h23
      _ = d.γ 0 * d.γ 2 * d.γ 1 * d.γ 2 * d.γ 3 := by
            rw [swap_adj2 (d.γ 0) (d.γ 2) h21, Matrix.neg_mul, neg_neg]
      _ = -(d.γ 2 * d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3) := by
            rw [h20, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul]
      _ = -(d.γ 2 * (d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3)) := by
            simp only [Matrix.mul_assoc]
  · calc
      d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3 * d.γ 3
          = -(d.γ 0 * d.γ 1 * d.γ 3 * d.γ 2 * d.γ 3) := by
            rw [swap_adj2 (d.γ 0 * d.γ 1) (d.γ 3) h32]
      _ = d.γ 0 * d.γ 3 * d.γ 1 * d.γ 2 * d.γ 3 := by
            rw [swap_adj2 (d.γ 0) (d.γ 2) h31, Matrix.neg_mul, neg_neg]
      _ = -(d.γ 3 * d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3) := by
            rw [h30, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul]
      _ = -(d.γ 3 * (d.γ 0 * d.γ 1 * d.γ 2 * d.γ 3)) := by
            simp only [Matrix.mul_assoc]

/-- `γ^μ γ⁵ = -γ⁵ γ^μ` for every `μ : Fin 4`. -/
theorem γ_mul_γ5 (d : DiracMatrices) (μ : Fin 4) : d.γ μ * γ5 d = -(γ5 d * d.γ μ) := by
  rw [γ5_anticomm, neg_neg]

/-- `γ⁵` is invertible (`IsUnit`). -/
theorem γ5_isUnit (d : DiracMatrices) : IsUnit (γ5 d) :=
  ⟨⟨γ5 d, γ5 d, γ5_sq d, γ5_sq d⟩, rfl⟩

/-! ## Involution exponential Euler formula -/

private theorem smul_pow_of_sq_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hG : G * G = 1) (z : ℂ) (k : ℕ) :
    (z • G) ^ k =
      ((z ^ k + (-z) ^ k) / 2) • (1 : Matrix n n ℂ) +
        ((z ^ k - (-z) ^ k) / 2) • G := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, ih, add_mul, smul_mul_smul_comm, smul_mul_smul_comm, Matrix.one_mul, hG]
    have ha :
        (z ^ k - (-z) ^ k) / 2 * z = (z ^ (k + 1) + (-z) ^ (k + 1)) / 2 := by
      rw [pow_succ, pow_succ]
      ring
    have hb :
        (z ^ k + (-z) ^ k) / 2 * z = (z ^ (k + 1) - (-z) ^ (k + 1)) / 2 := by
      rw [pow_succ, pow_succ]
      ring
    rw [ha, hb, add_comm]

/-- Exponential Euler identity for an involutive complex matrix `G` satisfying `G * G = 1`. -/
theorem exp_smul_of_sq_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hG : G * G = 1) (z : ℂ) :
    NormedSpace.exp (z • G) =
      ((Complex.exp z + Complex.exp (-z)) / 2) • (1 : Matrix n n ℂ) +
        ((Complex.exp z - Complex.exp (-z)) / 2) • G := by
  have hz : HasSum (fun k : ℕ ↦ z ^ k / (Nat.factorial k : ℂ)) (Complex.exp z) := by
    simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp z
  have hnz : HasSum (fun k : ℕ ↦ (-z) ^ k / (Nat.factorial k : ℂ)) (Complex.exp (-z)) := by
    simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (-z)
  have h1 :
      HasSum (fun k : ℕ ↦
        ((z ^ k / (Nat.factorial k : ℂ) + (-z) ^ k / (Nat.factorial k : ℂ)) / 2) •
          (1 : Matrix n n ℂ))
        (((Complex.exp z + Complex.exp (-z)) / 2) • (1 : Matrix n n ℂ)) :=
    ((hz.add hnz).div_const 2).smul_const (1 : Matrix n n ℂ)
  have h2 :
      HasSum (fun k : ℕ ↦
        ((z ^ k / (Nat.factorial k : ℂ) - (-z) ^ k / (Nat.factorial k : ℂ)) / 2) • G)
        (((Complex.exp z - Complex.exp (-z)) / 2) • G) :=
    ((hz.sub hnz).div_const 2).smul_const G
  have hsum := h1.add h2
  rw [NormedSpace.exp_eq_tsum ℂ]
  have hterm :
      (fun k : ℕ ↦ (Nat.factorial k : ℂ)⁻¹ • (z • G) ^ k) =
        fun k : ℕ ↦
          ((z ^ k / (Nat.factorial k : ℂ) + (-z) ^ k / (Nat.factorial k : ℂ)) / 2) •
            (1 : Matrix n n ℂ) +
            ((z ^ k / (Nat.factorial k : ℂ) - (-z) ^ k / (Nat.factorial k : ℂ)) / 2) • G := by
    ext k
    rw [smul_pow_of_sq_eq_one hG z k, smul_add, smul_smul, smul_smul]
    have hk1 :
        (Nat.factorial k : ℂ)⁻¹ * ((z ^ k + (-z) ^ k) / 2) =
          (z ^ k / (Nat.factorial k : ℂ) + (-z) ^ k / (Nat.factorial k : ℂ)) / 2 := by
      ring
    have hk2 :
        (Nat.factorial k : ℂ)⁻¹ * ((z ^ k - (-z) ^ k) / 2) =
          (z ^ k / (Nat.factorial k : ℂ) - (-z) ^ k / (Nat.factorial k : ℂ)) / 2 := by
      ring
    rw [hk1, hk2]
  dsimp only
  rw [hterm]
  exact hsum.tsum_eq

/-- Trigonometric Euler formula `exp (i θ G) = cos θ • 1 + i sin θ • G` for `G * G = 1`. -/
theorem exp_mul_I_of_sq_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hG : G * G = 1) (θ : ℝ) :
    NormedSpace.exp ((Complex.I * (θ : ℂ)) • G) =
      (Real.cos θ : ℂ) • (1 : Matrix n n ℂ) + (Complex.I * (Real.sin θ : ℂ)) • G := by
  rw [exp_smul_of_sq_eq_one hG (Complex.I * (θ : ℂ))]
  have hexp1 : Complex.exp (Complex.I * (θ : ℂ)) = Complex.cos θ + Complex.sin θ * Complex.I := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
  have hexp2 :
      Complex.exp (-(Complex.I * (θ : ℂ))) = Complex.cos θ - Complex.sin θ * Complex.I := by
    rw [show -(Complex.I * (θ : ℂ)) = (-(θ : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  have hc :
      (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) / 2 =
        (Real.cos θ : ℂ) := by
    rw [hexp1, hexp2, Complex.ofReal_cos]
    ring
  have hs :
      (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-(Complex.I * (θ : ℂ)))) / 2 =
        Complex.I * (Real.sin θ : ℂ) := by
    rw [hexp1, hexp2, Complex.ofReal_sin]
    ring
  rw [hc, hs]

/-- Trigonometric Euler formula `exp (-i θ G) = cos θ • 1 - i sin θ • G` for `G * G = 1`. -/
theorem exp_neg_mul_I_of_sq_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hG : G * G = 1) (θ : ℝ) :
    NormedSpace.exp ((-Complex.I * (θ : ℂ)) • G) =
      (Real.cos θ : ℂ) • (1 : Matrix n n ℂ) - (Complex.I * (Real.sin θ : ℂ)) • G := by
  have h := exp_mul_I_of_sq_eq_one hG (-θ)
  simpa [Complex.ofReal_neg, mul_neg, neg_mul, Real.cos_neg, Real.sin_neg,
    sub_eq_add_neg] using h

/-! ## Chiral phase factor and unitary chiral rotations -/

/-- The chiral mass phase factor `exp (-i α γ⁵)` appearing in the Chiral Dirac Equation. -/
noncomputable def chiralFactor (d : DiracMatrices) (α : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  NormedSpace.exp ((-Complex.I * (α : ℂ)) • γ5 d)

/-- Unapplied defining equation for `chiralFactor`. -/
theorem chiralFactor_def :
    chiralFactor = fun d (α : ℝ) ↦ NormedSpace.exp ((-Complex.I * (α : ℂ)) • γ5 d) := by rfl

/-- Evaluation of `chiralFactor`. -/
theorem chiralFactor_apply (d : DiracMatrices) (α : ℝ) :
    chiralFactor d α = NormedSpace.exp ((-Complex.I * (α : ℂ)) • γ5 d) := by rfl

/-- Euler expansion `exp (-i α γ⁵) = cos α • 1 - i sin α • γ⁵`. -/
theorem chiralFactor_eq (d : DiracMatrices) (α : ℝ) :
    chiralFactor d α =
      (Real.cos α : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (Complex.I * (Real.sin α : ℂ)) • γ5 d :=
  exp_neg_mul_I_of_sq_eq_one (γ5_sq d) α

/-- At `α = 0`, the chiral mass phase factor reduces to the identity. -/
@[simp]
theorem chiralFactor_zero (d : DiracMatrices) : chiralFactor d 0 = 1 := by
  simp [chiralFactor_eq]

/-- At `α = π`, `exp (-i π γ⁵) = -1`. -/
@[simp]
theorem chiralFactor_pi (d : DiracMatrices) : chiralFactor d Real.pi = -1 := by
  simp [chiralFactor_eq]

/-- `2π`-periodicity of `chiralFactor`. -/
theorem chiralFactor_add_two_pi (d : DiracMatrices) (α : ℝ) :
    chiralFactor d (α + 2 * Real.pi) = chiralFactor d α := by
  simp [chiralFactor_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Negation formula for `chiralFactor`. -/
theorem chiralFactor_neg (d : DiracMatrices) (α : ℝ) :
    chiralFactor d (-α) =
      (Real.cos α : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        (Complex.I * (Real.sin α : ℂ)) • γ5 d := by
  simp [chiralFactor_eq, sub_eq_add_neg]

/-- The unitary chiral rotation operator `U(α) = exp (i (α / 2) γ⁵)`. -/
noncomputable def chiralRotation (d : DiracMatrices) (α : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  NormedSpace.exp ((Complex.I * ((α / 2 : ℝ) : ℂ)) • γ5 d)

/-- Unapplied defining equation for `chiralRotation`. -/
theorem chiralRotation_def :
    chiralRotation = fun d (α : ℝ) ↦
      NormedSpace.exp ((Complex.I * ((α / 2 : ℝ) : ℂ)) • γ5 d) := by rfl

/-- Evaluation of `chiralRotation`. -/
theorem chiralRotation_apply (d : DiracMatrices) (α : ℝ) :
    chiralRotation d α = NormedSpace.exp ((Complex.I * ((α / 2 : ℝ) : ℂ)) • γ5 d) := by rfl

/-- Euler expansion `U(α) = cos (α / 2) • 1 + i sin (α / 2) • γ⁵`. -/
theorem chiralRotation_eq (d : DiracMatrices) (α : ℝ) :
    chiralRotation d α =
      (Real.cos (α / 2) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        (Complex.I * (Real.sin (α / 2) : ℂ)) • γ5 d :=
  exp_mul_I_of_sq_eq_one (γ5_sq d) (α / 2)

/-- At `α = 0`, the chiral rotation is the identity matrix. -/
@[simp]
theorem chiralRotation_zero (d : DiracMatrices) : chiralRotation d 0 = 1 := by
  simp [chiralRotation_eq]

/-- At `α = π`, `U(π) = i γ⁵`. -/
theorem chiralRotation_pi (d : DiracMatrices) :
    chiralRotation d Real.pi = Complex.I • γ5 d := by
  simp [chiralRotation_eq]

/-- Additivity (one-parameter group law) `U(α + β) = U(α) U(β)`. -/
theorem chiralRotation_add (d : DiracMatrices) (α β : ℝ) :
    chiralRotation d (α + β) = chiralRotation d α * chiralRotation d β := by
  rw [chiralRotation_apply, chiralRotation_apply, chiralRotation_apply]
  have hcomm :
      Commute ((Complex.I * ((α / 2 : ℝ) : ℂ)) • γ5 d)
        ((Complex.I * ((β / 2 : ℝ) : ℂ)) • γ5 d) :=
    ((Commute.refl (γ5 d)).smul_left _).smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
  congr 2
  push_cast
  ring

/-- Trigonometric expansion of `U(-α)`. -/
theorem chiralRotation_neg (d : DiracMatrices) (α : ℝ) :
    chiralRotation d (-α) =
      (Real.cos (α / 2) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (Complex.I * (Real.sin (α / 2) : ℂ)) • γ5 d := by
  simp [chiralRotation_eq, neg_div, sub_eq_add_neg]

/-- `U(α) * U(-α) = 1`. -/
@[simp]
theorem chiralRotation_mul_neg (d : DiracMatrices) (α : ℝ) :
    chiralRotation d α * chiralRotation d (-α) = 1 := by
  rw [← chiralRotation_add, add_neg_cancel, chiralRotation_zero]

/-- `U(-α) * U(α) = 1`. -/
@[simp]
theorem chiralRotation_neg_mul (d : DiracMatrices) (α : ℝ) :
    chiralRotation d (-α) * chiralRotation d α = 1 := by
  rw [← chiralRotation_add, neg_add_cancel, chiralRotation_zero]

/-- Adjoint of a chiral rotation: `U(α)ᴴ = U(-α)`. -/
@[simp]
theorem chiralRotation_conjTranspose (d : DiracMatrices) (α : ℝ) :
    (chiralRotation d α)ᴴ = chiralRotation d (-α) := by
  rw [chiralRotation_eq, chiralRotation_neg, conjTranspose_add, conjTranspose_smul,
    conjTranspose_smul, conjTranspose_one, γ5_conjTranspose]
  simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [sub_eq_add_neg, neg_mul, neg_smul]

/-- Inverse of a chiral rotation: `U(α)⁻¹ = U(-α)`. -/
@[simp]
theorem chiralRotation_inv (d : DiracMatrices) (α : ℝ) :
    (chiralRotation d α)⁻¹ = chiralRotation d (-α) :=
  Matrix.inv_eq_left_inv (chiralRotation_neg_mul d α)

/-- Every chiral rotation `U(α)` belongs to `Matrix.unitaryGroup (Fin 4) ℂ`. -/
theorem chiralRotation_mem_unitaryGroup (d : DiracMatrices) (α : ℝ) :
    chiralRotation d α ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change chiralRotation d α * (chiralRotation d α)ᴴ = 1
  rw [chiralRotation_conjTranspose, chiralRotation_mul_neg]

/-- `chiralRotation d α` bundled as an element of `Matrix.unitaryGroup (Fin 4) ℂ`. -/
noncomputable def chiralRotation_unitary (d : DiracMatrices) (α : ℝ) :
    Matrix.unitaryGroup (Fin 4) ℂ :=
  ⟨chiralRotation d α, chiralRotation_mem_unitaryGroup d α⟩

/-- Underlying matrix of `chiralRotation_unitary`. -/
@[simp]
theorem coe_chiralRotation_unitary (d : DiracMatrices) (α : ℝ) :
    (chiralRotation_unitary d α : Matrix (Fin 4) (Fin 4) ℂ) = chiralRotation d α := by rfl

/-- Intertwining of gamma matrices with chiral rotations: `γ^μ U(α) = U(-α) γ^μ`. -/
theorem γ_mul_chiralRotation (d : DiracMatrices) (μ : Fin 4) (α : ℝ) :
    d.γ μ * chiralRotation d α = chiralRotation d (-α) * d.γ μ := by
  rw [chiralRotation_eq, chiralRotation_neg, mul_add, sub_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, γ_mul_γ5 d μ]
  simp [sub_eq_add_neg]

/-- Intertwining from the left: `U(α) γ^μ = γ^μ U(-α)`. -/
theorem chiralRotation_mul_γ (d : DiracMatrices) (μ : Fin 4) (α : ℝ) :
    chiralRotation d α * d.γ μ = d.γ μ * chiralRotation d (-α) := by
  simpa using (γ_mul_chiralRotation d μ (-α)).symm

/-- Relation between `chiralFactor` and `chiralRotation`:
`exp (-i α γ⁵) U(α) = U(-α)`. -/
theorem chiralFactor_mul_chiralRotation (d : DiracMatrices) (α : ℝ) :
    chiralFactor d α * chiralRotation d α = chiralRotation d (-α) := by
  rw [chiralFactor_apply, chiralRotation_apply, chiralRotation_apply]
  have hcomm :
      Commute ((-Complex.I * (α : ℂ)) • γ5 d)
        ((Complex.I * ((α / 2 : ℝ) : ℂ)) • γ5 d) :=
    ((Commute.refl (γ5 d)).smul_left _).smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
  congr 2
  push_cast
  ring

/-- Commuting order: `U(α) exp (-i α γ⁵) = U(-α)`. -/
theorem chiralRotation_mul_chiralFactor (d : DiracMatrices) (α : ℝ) :
    chiralRotation d α * chiralFactor d α = chiralRotation d (-α) := by
  rw [chiralRotation_apply, chiralFactor_apply, chiralRotation_apply]
  have hcomm :
      Commute ((Complex.I * ((α / 2 : ℝ) : ℂ)) • γ5 d)
        ((-Complex.I * (α : ℂ)) • γ5 d) :=
    ((Commute.refl (γ5 d)).smul_left _).smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
  congr 2
  push_cast
  ring

/-- Expanded trigonometric identity for `exp (-i α γ⁵) U(α)`. -/
theorem chiralFactor_mul_chiralRotation_eq (d : DiracMatrices) (α : ℝ) :
    chiralFactor d α * chiralRotation d α =
      (Real.cos (α / 2) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (Complex.I * (Real.sin (α / 2) : ℂ)) • γ5 d := by
  rw [chiralFactor_mul_chiralRotation, chiralRotation_neg]

/-! ## Concrete standard Dirac representation -/

private def diracBlock (μ : Fin 4) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Fin.cases (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (-1))
    (fun i ↦ fromBlocks 0 (TauCeti.pauli (Pi.single i 1))
      (-TauCeti.pauli (Pi.single i 1)) 0) μ

private theorem pauli_single_mul_add_mul (i j : Fin 3) :
    TauCeti.pauli (Pi.single i 1) * TauCeti.pauli (Pi.single j 1) +
      TauCeti.pauli (Pi.single j 1) * TauCeti.pauli (Pi.single i 1) =
        if i = j then (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0 := by
  rw [TauCeti.pauli_mul_pauli, TauCeti.pauli_mul_pauli, ← cross_anticomm (Pi.single i (1 : ℝ))]
  rw [map_neg, smul_neg, dotProduct_comm (Pi.single j (1 : ℝ))]
  have hadd :
      (((Pi.single i (1 : ℝ) ⬝ᵥ Pi.single j (1 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Complex.I • TauCeti.pauli (Pi.single i 1 ⨯₃ Pi.single j 1)) +
      (((Pi.single i (1 : ℝ) ⬝ᵥ Pi.single j (1 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Complex.I • TauCeti.pauli (Pi.single i 1 ⨯₃ Pi.single j 1)) =
      (2 * ((Pi.single i (1 : ℝ) ⬝ᵥ Pi.single j (1 : ℝ) : ℝ) : ℂ)) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    module
  rw [sub_eq_add_neg] at hadd
  rw [hadd]
  fin_cases i <;> fin_cases j <;>
    simp [dotProduct, Fin.sum_univ_three, two_smul]

private theorem diracBlock_clifford (μ ν : Fin 4) :
    diracBlock μ * diracBlock ν + diracBlock ν * diracBlock μ =
      ((2 * minkowskiMetric μ ν : ℝ) : ℂ) •
        (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
  refine Fin.cases ?_ (fun i ↦ ?_) μ <;> refine Fin.cases ?_ (fun j ↦ ?_) ν
  · simp only [diracBlock, Fin.cases_zero, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.mul_neg, neg_neg, add_zero, zero_add, fromBlocks_add, minkowskiMetric_self,
      minkowskiDiag_zero, mul_one]
    rw [← Matrix.fromBlocks_one, fromBlocks_smul, fromBlocks_inj]
    refine ⟨?_, by simp, by simp, ?_⟩ <;> simp [two_smul]
  · simp only [diracBlock, Fin.cases_zero, Fin.cases_succ, fromBlocks_multiply, Matrix.one_mul,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_zero,
      zero_add, fromBlocks_add, minkowskiMetric_of_ne (Fin.succ_ne_zero j).symm]
    simp
  · simp only [diracBlock, Fin.cases_zero, Fin.cases_succ, fromBlocks_multiply, Matrix.one_mul,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_zero,
      zero_add, fromBlocks_add, minkowskiMetric_of_ne (Fin.succ_ne_zero i)]
    simp
  · simp only [diracBlock, Fin.cases_succ, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, fromBlocks_add]
    have hij := pauli_single_mul_add_mul i j
    have hsum :
        -(TauCeti.pauli (Pi.single i 1) * TauCeti.pauli (Pi.single j 1)) +
          -(TauCeti.pauli (Pi.single j 1) * TauCeti.pauli (Pi.single i 1)) =
            -(TauCeti.pauli (Pi.single i 1) * TauCeti.pauli (Pi.single j 1) +
              TauCeti.pauli (Pi.single j 1) * TauCeti.pauli (Pi.single i 1)) := by
      abel
    rw [hsum, hij]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, minkowskiMetric_self, minkowskiDiag_succ, mul_neg, mul_one,
        Complex.ofReal_neg, Complex.ofReal_ofNat]
      rw [← Matrix.fromBlocks_one, fromBlocks_smul, fromBlocks_inj]
      refine ⟨?_, by simp, by simp, ?_⟩ <;> simp [two_smul]
    · simp only [h, ↓reduceIte, neg_zero, add_zero, fromBlocks_zero,
        minkowskiMetric_of_ne ((Fin.succ_inj).ne.mpr h), mul_zero, Complex.ofReal_zero, zero_smul]

/-- The standard Dirac representation built from `TauCeti.pauli` via `finSumFinEquiv`. -/
def diracGamma : DiracMatrices where
  γ μ := Matrix.reindex finSumFinEquiv finSumFinEquiv (diracBlock μ)
  clifford μ ν := by
    have h := congrArg (Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv) (diracBlock_clifford μ ν)
    simpa only [Matrix.coe_reindexAlgEquiv, map_add, map_mul, map_smul, map_one] using h
  hermitian_zero := by
    rw [IsHermitian, Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
    congr 1
    simp [diracBlock, fromBlocks_conjTranspose]
  antihermitian_spatial i := by
    have hP : (TauCeti.pauli (Pi.single i 1))ᴴ = TauCeti.pauli (Pi.single i 1) :=
      (TauCeti.isHermitian_pauli (Pi.single i 1)).eq
    have hB : (diracBlock i.succ)ᴴ = -diracBlock i.succ := by
      simp [diracBlock, fromBlocks_conjTranspose, hP, Matrix.fromBlocks_neg]
    rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
    ext a b
    simp [Matrix.submatrix_apply, hB]

/-- Block form of `diracGamma.γ 0`. -/
theorem diracGamma_zero_eq :
    diracGamma.γ 0 =
      Matrix.reindex (finSumFinEquiv (m := 2) (n := 2)) (finSumFinEquiv (m := 2) (n := 2))
        (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (-1)) := by rfl

/-- Block form of `diracGamma.γ i.succ` using `TauCeti.pauli`. -/
theorem diracGamma_succ_eq (i : Fin 3) :
    diracGamma.γ i.succ =
      Matrix.reindex (finSumFinEquiv (m := 2) (n := 2)) (finSumFinEquiv (m := 2) (n := 2))
        (Matrix.fromBlocks 0 (TauCeti.pauli (Pi.single i 1))
          (-TauCeti.pauli (Pi.single i 1)) 0) := by rfl

/-- Block form `γ⁵ = [[0, 1], [1, 0]]` in the standard Dirac representation. -/
theorem diracGamma_γ5_eq :
    γ5 diracGamma =
      Matrix.reindex (finSumFinEquiv (m := 2) (n := 2)) (finSumFinEquiv (m := 2) (n := 2))
        (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 0) := by
  have h12 :
      TauCeti.pauli (Pi.single 1 1) * TauCeti.pauli (Pi.single 2 1) =
        Complex.I • TauCeti.pauli (Pi.single 0 1) := by
    rw [TauCeti.pauli_mul_pauli]
    have hd : Pi.single (1 : Fin 3) (1 : ℝ) ⬝ᵥ Pi.single 2 1 = 0 := by
      simp [dotProduct, Fin.sum_univ_three]
    have hc : Pi.single (1 : Fin 3) (1 : ℝ) ⨯₃ Pi.single 2 1 = Pi.single 0 1 := by
      ext k; fin_cases k <;> simp [cross_apply]
    simp [hd, hc]
  have h00 :
      TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 0 1) = 1 := by
    rw [TauCeti.pauli_mul_self]
    have hd : Pi.single (0 : Fin 3) (1 : ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    simp [hd]
  have hblock :
      Complex.I •
        (diracBlock 0 * diracBlock 1 * diracBlock 2 * diracBlock 3) =
          fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 0 := by
    simp only [Matrix.mul_assoc]
    change Complex.I •
      (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (-1) *
        (fromBlocks 0 (TauCeti.pauli (Pi.single 0 1)) (-TauCeti.pauli (Pi.single 0 1)) 0 *
          (fromBlocks 0 (TauCeti.pauli (Pi.single 1 1)) (-TauCeti.pauli (Pi.single 1 1)) 0 *
            fromBlocks 0 (TauCeti.pauli (Pi.single 2 1)) (-TauCeti.pauli (Pi.single 2 1)) 0))) =
      fromBlocks 0 1 1 0
    simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
      Matrix.neg_mul, Matrix.mul_neg, add_zero, zero_add, neg_neg, h12, Matrix.mul_smul, h00,
      fromBlocks_smul, smul_neg, neg_zero]
    simp only [smul_zero, neg_zero, add_zero, smul_neg, zero_add, fromBlocks_inj, and_true,
      and_self, true_and]
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hreindex :
      γ5 diracGamma =
        Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv
          (Complex.I • (diracBlock 0 * diracBlock 1 * diracBlock 2 * diracBlock 3)) := by
    rw [γ5_apply]
    simp only [map_smul, map_mul, Matrix.coe_reindexAlgEquiv]
    rfl
  rw [hreindex, hblock, Matrix.coe_reindexAlgEquiv]

private theorem finSumFinEquiv_symm_zero :
    (finSumFinEquiv (m := 2) (n := 2)).symm 0 = Sum.inl 0 := by rfl

private theorem finSumFinEquiv_symm_one :
    (finSumFinEquiv (m := 2) (n := 2)).symm 1 = Sum.inl 1 := by rfl

private theorem finSumFinEquiv_symm_two :
    (finSumFinEquiv (m := 2) (n := 2)).symm 2 = Sum.inr 0 := by rfl

private theorem finSumFinEquiv_symm_three :
    (finSumFinEquiv (m := 2) (n := 2)).symm 3 = Sum.inr 1 := by rfl

/-- Explicit matrix entries of `diracGamma.γ 0`. -/
theorem diracGamma_zero_matrix :
    diracGamma.γ 0 =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]] := by
  rw [diracGamma_zero_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, finSumFinEquiv_symm_zero, finSumFinEquiv_symm_one,
      finSumFinEquiv_symm_two, finSumFinEquiv_symm_three]

/-- Explicit matrix entries of `diracGamma.γ 1`. -/
theorem diracGamma_one_matrix :
    diracGamma.γ 1 =
      Matrix.of ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]] := by
  have h := diracGamma_succ_eq 0
  change diracGamma.γ 1 = _ at h
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, TauCeti.pauli_apply, finSumFinEquiv_symm_zero,
      finSumFinEquiv_symm_one, finSumFinEquiv_symm_two, finSumFinEquiv_symm_three]

/-- Explicit matrix entries of `diracGamma.γ 2`. -/
theorem diracGamma_two_matrix :
    diracGamma.γ 2 =
      Matrix.of
        ![![0, 0, 0, -Complex.I], ![0, 0, Complex.I, 0],
          ![0, Complex.I, 0, 0], ![-Complex.I, 0, 0, 0]] := by
  have h := diracGamma_succ_eq 1
  change diracGamma.γ 2 = _ at h
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, TauCeti.pauli_apply, finSumFinEquiv_symm_zero,
      finSumFinEquiv_symm_one, finSumFinEquiv_symm_two, finSumFinEquiv_symm_three]

/-- Explicit matrix entries of `diracGamma.γ 3`. -/
theorem diracGamma_three_matrix :
    diracGamma.γ 3 =
      Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, -1], ![-1, 0, 0, 0], ![0, 1, 0, 0]] := by
  have h := diracGamma_succ_eq 2
  change diracGamma.γ 3 = _ at h
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, TauCeti.pauli_apply, finSumFinEquiv_symm_zero,
      finSumFinEquiv_symm_one, finSumFinEquiv_symm_two, finSumFinEquiv_symm_three]

/-- Explicit matrix entries of `γ5 diracGamma`. -/
theorem diracGamma_γ5_matrix :
    γ5 diracGamma =
      Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]] := by
  rw [diracGamma_γ5_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, finSumFinEquiv_symm_zero, finSumFinEquiv_symm_one,
      finSumFinEquiv_symm_two, finSumFinEquiv_symm_three]

/-- Coordinate entry evaluation of `diracGamma.γ 0`. -/
theorem diracGamma_γ_zero_apply (i j : Fin 4) :
    diracGamma.γ 0 i j =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]] i j := by
  rw [diracGamma_zero_matrix]

/-- Coordinate entry evaluation of `γ5 diracGamma`. -/
theorem diracGamma_γ5_apply (i j : Fin 4) :
    γ5 diracGamma i j =
      Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]] i j := by
  rw [diracGamma_γ5_matrix]

/-- Action of `diracGamma.γ 0` on a 4-spinor `v : Fin 4 → ℂ`. -/
theorem diracGamma_zero_mulVec (v : Fin 4 → ℂ) :
    diracGamma.γ 0 *ᵥ v = ![v 0, v 1, -v 2, -v 3] := by
  rw [diracGamma_zero_matrix]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]

/-- Action of `diracGamma.γ 1` on a 4-spinor `v : Fin 4 → ℂ`. -/
theorem diracGamma_one_mulVec (v : Fin 4 → ℂ) :
    diracGamma.γ 1 *ᵥ v = ![v 3, v 2, -v 1, -v 0] := by
  rw [diracGamma_one_matrix]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]

/-- Action of `diracGamma.γ 2` on a 4-spinor `v : Fin 4 → ℂ`. -/
theorem diracGamma_two_mulVec (v : Fin 4 → ℂ) :
    diracGamma.γ 2 *ᵥ v =
      ![-Complex.I * v 3, Complex.I * v 2, Complex.I * v 1, -Complex.I * v 0] := by
  rw [diracGamma_two_matrix]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]

/-- Action of `diracGamma.γ 3` on a 4-spinor `v : Fin 4 → ℂ`. -/
theorem diracGamma_three_mulVec (v : Fin 4 → ℂ) :
    diracGamma.γ 3 *ᵥ v = ![v 2, -v 3, -v 0, v 1] := by
  rw [diracGamma_three_matrix]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]

/-- Action of `γ5 diracGamma` on a 4-spinor `v : Fin 4 → ℂ`. -/
theorem diracGamma_γ5_mulVec (v : Fin 4 → ℂ) :
    γ5 diracGamma *ᵥ v = ![v 2, v 3, v 0, v 1] := by
  rw [diracGamma_γ5_matrix]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]

end Papers.arxiv_2211_16411
