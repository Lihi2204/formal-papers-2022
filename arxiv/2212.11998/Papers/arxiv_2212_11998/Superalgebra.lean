/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. S. Hamilton, "The Supergeometric
   Algebra", arXiv:2212.11998, https://arxiv.org/abs/2212.11998, DOI:
   https://doi.org/10.1007/s00006-022-01256-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2212_11998.ChiralRep

import Mathlib.Tactic.Ring

/-!
# Supergeometric Algebra, Spinor Outer Products, and Coefficient Inversion

This module formalizes row spinors, the spinor scalar product, outer products of column and row
spinors, index raising and lowering, the `(1 + 2^n) × (1 + 2^n)` block-matrix realization of the
supergeometric algebra (exclusion principle and associative rule), inductive outer product formulas
for both spinor metrics, chiral outer products, and trace orthogonality with coefficient inversion
(`arXiv:2212.11998`, Sections 2.4--2.5, 3.1--3.2, and 5).

## Main declarations

- `Papers.arxiv_2212_11998.rowSpinor`, `Papers.arxiv_2212_11998.spinorScalar`,
  `Papers.arxiv_2212_11998.spinorOuter`, `Papers.arxiv_2212_11998.spinorSymOuter`,
  `Papers.arxiv_2212_11998.spinorAntiOuter`,
  `Papers.arxiv_2212_11998.raisedBasisSpinor`:
  row spinors $\psi \cdot = \psi^\top \varepsilon$, scalar products $\psi \cdot \chi$, outer
  products $\chi \psi \cdot$, symmetric/antisymmetric combinations, and raised-index basis
  spinors.
- `Papers.arxiv_2212_11998.scalarBlock`, `Papers.arxiv_2212_11998.colBlock`,
  `Papers.arxiv_2212_11998.rowBlock`, `Papers.arxiv_2212_11998.multivectorBlock`,
  `Papers.arxiv_2212_11998.superElement`,
  `Papers.arxiv_2212_11998.superElementEquiv`:
  `(1 + 2^n) × (1 + 2^n)` block-matrix embedding of the supergeometric algebra.
- `Papers.arxiv_2212_11998.bitDownCount`, `Papers.arxiv_2212_11998.outerParitySign`:
  down-bit count and multivector parity sign of a basis spinor outer product.
- `Papers.arxiv_2212_11998.gammaCoeffUpper`, `Papers.arxiv_2212_11998.gammaCoeffLower`:
  expansion coefficients $\gamma^A_{ab}$ and $\gamma_A^{ab}$.

## Source correspondence

- `\label{rowspinor}`, `\label{spinorassociative}`:
  `rowSpinor`, `spinorScalar`, `spinorScalar_evenSpinorMetric_symm`,
  `spinorScalar_evenAltSpinorMetric_symm`, `spinorOuter`, `spinorOuter_trace`,
  `spinorOuter_mul_spinorOuter`.
- `\label{spinormultiplication}`: `scalarBlock_mul_scalarBlock`, `rowBlock_mul_colBlock`,
  `rowBlock_rowSpinor_mul_colBlock`, `colBlock_mul_rowBlock`, `colBlock_mul_rowBlock_rowSpinor`,
  `rowBlock_mul_rowBlock`, `colBlock_mul_colBlock`, `multivectorBlock_mul_multivectorBlock`,
  `multivectorBlock_mul_colBlock`, `rowBlock_mul_multivectorBlock`, `superalgebra_associative`.
- `\label{bepsilonrep}`: `rowSpinor_evenSpinorMetric_succ_true`,
  `rowSpinor_evenSpinorMetric_succ_false`, `rowSpinor_evenAltSpinorMetric_succ_true`,
  `rowSpinor_evenAltSpinorMetric_succ_false`.
- `\label{bepsilontrixproto}`, `\label{bepsilontrixNN2}`:
  `spinorOuter_evenSpinorMetric_succ_tt`, `spinorOuter_evenAltSpinorMetric_succ_tt`,
  `bepsilontrix_evenSpinorMetric_tt`, `bepsilontrix_evenAltSpinorMetric_tt`,
  `bepsilontrixNN2_evenSpinorMetric`, `bepsilontrixNN2_evenAltSpinorMetric`.
- `\label{gammacoeff}`: `evenMultivectorMat_trace_eq_zero_of_nonempty`,
  `evenMultivectorRevMat_mul_evenMultivectorMat_trace`, `evenMultivectorMat_linearIndependent`,
  `gammaCoeffUpper`, `gammaCoeffLower`, `spinorOuter_eq_sum_evenMultivectorMat`,
  `evenMultivectorMat_eq_sum_spinorOuter_evenSpinorMetric`,
  `evenMultivectorMat_eq_sum_spinorOuter_evenAltSpinorMetric`,
  `sum_gammaCoeffUpper_mul_gammaCoeffLower`.
- Section 5 chiral outer products: `spinorOuter_chiral_of_left`, `spinorOuter_rightHanded`,
  `spinorOuter_leftHanded`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_11998

open Matrix
open scoped Matrix

/-! ### 1. Row Spinors, Scalar Products, Outer Products, and Spinor Indices -/

/-- Row spinor `\psi \cdot = \psi^\top E` associated to a column spinor `\psi` via spinor metric
`E`. -/
def rowSpinor {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ψ : Fin (2 ^ n) → ℂ) :
    Fin (2 ^ n) → ℂ := ψ ᵥ* E

/-- Unfolding lemma for `rowSpinor`. -/
theorem rowSpinor_def {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : Fin (2 ^ n) → ℂ) : rowSpinor E ψ = ψ ᵥ* E := rfl

section
variable {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)

@[simp] theorem rowSpinor_zero : rowSpinor E 0 = 0 := by simp [rowSpinor_def]

@[simp] theorem rowSpinor_add (ψ χ : Fin (2 ^ n) → ℂ) :
    rowSpinor E (ψ + χ) = rowSpinor E ψ + rowSpinor E χ := by
  simp [rowSpinor_def, Matrix.add_vecMul]

@[simp] theorem rowSpinor_sub (ψ χ : Fin (2 ^ n) → ℂ) :
    rowSpinor E (ψ - χ) = rowSpinor E ψ - rowSpinor E χ := by
  simp [rowSpinor_def, Matrix.sub_vecMul]

@[simp] theorem rowSpinor_neg (ψ : Fin (2 ^ n) → ℂ) :
    rowSpinor E (-ψ) = -rowSpinor E ψ := by simp [rowSpinor_def, Matrix.neg_vecMul]

@[simp] theorem rowSpinor_smul (c : ℂ) (ψ : Fin (2 ^ n) → ℂ) :
    rowSpinor E (c • ψ) = c • rowSpinor E ψ := by simp [rowSpinor_def, Matrix.smul_vecMul]

end

@[simp] theorem rowSpinor_one {n : ℕ} (ψ : Fin (2 ^ n) → ℂ) :
    rowSpinor (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ψ = ψ := by simp [rowSpinor_def]

/-- Spinor scalar product `\psi \cdot \chi = \psi^\top E \chi` relative to spinor metric `E`. -/
def spinorScalar {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (ψ χ : Fin (2 ^ n) → ℂ) :
    ℂ := rowSpinor E ψ ⬝ᵥ χ

/-- Unfolding lemma for `spinorScalar`. -/
theorem spinorScalar_def {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ χ : Fin (2 ^ n) → ℂ) : spinorScalar E ψ χ = rowSpinor E ψ ⬝ᵥ χ := rfl

section
variable {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)

/-- Expression of `spinorScalar` as `\psi \cdot (E \chi)`. -/
theorem spinorScalar_eq_dotProduct_mulVec (ψ χ : Fin (2 ^ n) → ℂ) :
    spinorScalar E ψ χ = ψ ⬝ᵥ (E *ᵥ χ) := by
  rw [spinorScalar_def, rowSpinor_def, Matrix.dotProduct_mulVec]

@[simp] theorem spinorScalar_zero_left (χ : Fin (2 ^ n) → ℂ) : spinorScalar E 0 χ = 0 := by
  simp [spinorScalar_def]

@[simp] theorem spinorScalar_zero_right (ψ : Fin (2 ^ n) → ℂ) : spinorScalar E ψ 0 = 0 := by
  simp [spinorScalar_def]

@[simp] theorem spinorScalar_add_left (ψ₁ ψ₂ χ : Fin (2 ^ n) → ℂ) :
    spinorScalar E (ψ₁ + ψ₂) χ = spinorScalar E ψ₁ χ + spinorScalar E ψ₂ χ := by
  simp [spinorScalar_def, add_dotProduct]

@[simp] theorem spinorScalar_add_right (ψ χ₁ χ₂ : Fin (2 ^ n) → ℂ) :
    spinorScalar E ψ (χ₁ + χ₂) = spinorScalar E ψ χ₁ + spinorScalar E ψ χ₂ := by
  simp [spinorScalar_def, dotProduct_add]

@[simp] theorem spinorScalar_sub_left (ψ₁ ψ₂ χ : Fin (2 ^ n) → ℂ) :
    spinorScalar E (ψ₁ - ψ₂) χ = spinorScalar E ψ₁ χ - spinorScalar E ψ₂ χ := by
  simp [spinorScalar_def, sub_dotProduct]

@[simp] theorem spinorScalar_sub_right (ψ χ₁ χ₂ : Fin (2 ^ n) → ℂ) :
    spinorScalar E ψ (χ₁ - χ₂) = spinorScalar E ψ χ₁ - spinorScalar E ψ χ₂ := by
  simp [spinorScalar_def, dotProduct_sub]

@[simp] theorem spinorScalar_neg_left (ψ χ : Fin (2 ^ n) → ℂ) :
    spinorScalar E (-ψ) χ = -spinorScalar E ψ χ := by simp [spinorScalar_def]

@[simp] theorem spinorScalar_neg_right (ψ χ : Fin (2 ^ n) → ℂ) :
    spinorScalar E ψ (-χ) = -spinorScalar E ψ χ := by simp [spinorScalar_def]

@[simp] theorem spinorScalar_smul_left (c : ℂ) (ψ χ : Fin (2 ^ n) → ℂ) :
    spinorScalar E (c • ψ) χ = c * spinorScalar E ψ χ := by simp [spinorScalar_def]

@[simp] theorem spinorScalar_smul_right (c : ℂ) (ψ χ : Fin (2 ^ n) → ℂ) :
    spinorScalar E ψ (c • χ) = c * spinorScalar E ψ χ := by simp [spinorScalar_def]

/-- Symmetry or antisymmetry of `spinorScalar` when `Eᵀ = s • E`. -/
theorem spinorScalar_symm_of_transpose_eq (s : ℂ) (hE : Eᵀ = s • E) (ψ χ : Fin (2 ^ n) → ℂ) :
    spinorScalar E ψ χ = s * spinorScalar E χ ψ := by
  rw [spinorScalar_eq_dotProduct_mulVec, spinorScalar_eq_dotProduct_mulVec,
    ← Matrix.dotProduct_transpose_mulVec, hE, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

end

@[simp] theorem spinorScalar_one {n : ℕ} (ψ χ : Fin (2 ^ n) → ℂ) :
    spinorScalar (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ψ χ = ψ ⬝ᵥ χ := by
  simp [spinorScalar_def]

/-- Symmetry of the scalar product for `\varepsilon_{2n}`. -/
theorem spinorScalar_evenSpinorMetric_symm (n : ℕ) (ψ χ : Fin (2 ^ n) → ℂ) :
    spinorScalar (evenSpinorMetric n) ψ χ =
      (-1 : ℂ) ^ ((2 * n + 1) / 4) * spinorScalar (evenSpinorMetric n) χ ψ :=
  spinorScalar_symm_of_transpose_eq _ _ (evenSpinorMetric_transpose_eq_sign_smul n) ψ χ

/-- Symmetry of the scalar product for `\varepsilon_{\mathrm{alt}, 2n}`. -/
theorem spinorScalar_evenAltSpinorMetric_symm (n : ℕ) (ψ χ : Fin (2 ^ n) → ℂ) :
    spinorScalar (evenAltSpinorMetric n) ψ χ =
      (-1 : ℂ) ^ ((2 * n + 2) / 4) * spinorScalar (evenAltSpinorMetric n) χ ψ :=
  spinorScalar_symm_of_transpose_eq _ _ (evenAltSpinorMetric_transpose_eq_sign_smul n) ψ χ

/-- Evaluation of the `\varepsilon_{2n}` scalar product on chiral basis spinors. -/
theorem spinorScalar_basisSpinor_evenSpinorMetric (n : ℕ) (a b : Fin n → Bool) :
    spinorScalar (evenSpinorMetric n) (basisSpinor n a) (basisSpinor n b) =
      if a = bitFlip b then ∏ k : Fin n, if b k then (-1 : ℂ) ^ (k : ℕ) else 1 else 0 := by
  rw [spinorScalar_eq_dotProduct_mulVec, evenSpinorMetric_mulVec_basisSpinor, dotProduct_smul,
    basisSpinor_dotProduct, smul_eq_mul]
  split_ifs <;> simp

/-- Evaluation of the `\varepsilon_{\mathrm{alt}, 2n}` scalar product on chiral basis spinors. -/
theorem spinorScalar_basisSpinor_evenAltSpinorMetric (n : ℕ) (a b : Fin n → Bool) :
    spinorScalar (evenAltSpinorMetric n) (basisSpinor n a) (basisSpinor n b) =
      if a = bitFlip b then ∏ k : Fin n, if b k then (-1 : ℂ) ^ ((k : ℕ) + 1) else 1
      else 0 := by
  rw [spinorScalar_eq_dotProduct_mulVec, evenAltSpinorMetric_mulVec_basisSpinor, dotProduct_smul,
    basisSpinor_dotProduct, smul_eq_mul]
  split_ifs <;> simp

/-- Outer product `\chi \psi \cdot = \chi \psi^\top E` of a column spinor `\chi` and a row spinor
`\psi \cdot`. -/
def spinorOuter {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (χ ψ : Fin (2 ^ n) → ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := Matrix.vecMulVec χ (rowSpinor E ψ)

/-- Unfolding lemma for `spinorOuter`. -/
theorem spinorOuter_def {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (χ ψ : Fin (2 ^ n) → ℂ) : spinorOuter E χ ψ = Matrix.vecMulVec χ (rowSpinor E ψ) := rfl

section
variable {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)

@[simp] theorem spinorOuter_apply (χ ψ : Fin (2 ^ n) → ℂ) (i j : Fin (2 ^ n)) :
    spinorOuter E χ ψ i j = χ i * rowSpinor E ψ j := rfl

@[simp] theorem spinorOuter_zero_left (ψ : Fin (2 ^ n) → ℂ) : spinorOuter E 0 ψ = 0 := by
  simp [spinorOuter_def]

@[simp] theorem spinorOuter_zero_right (χ : Fin (2 ^ n) → ℂ) : spinorOuter E χ 0 = 0 := by
  simp [spinorOuter_def]

@[simp] theorem spinorOuter_add_left (χ₁ χ₂ ψ : Fin (2 ^ n) → ℂ) :
    spinorOuter E (χ₁ + χ₂) ψ = spinorOuter E χ₁ ψ + spinorOuter E χ₂ ψ := by
  simp [spinorOuter_def, Matrix.add_vecMulVec]

@[simp] theorem spinorOuter_add_right (χ ψ₁ ψ₂ : Fin (2 ^ n) → ℂ) :
    spinorOuter E χ (ψ₁ + ψ₂) = spinorOuter E χ ψ₁ + spinorOuter E χ ψ₂ := by
  simp [spinorOuter_def, Matrix.vecMulVec_add]

@[simp] theorem spinorOuter_sub_left (χ₁ χ₂ ψ : Fin (2 ^ n) → ℂ) :
    spinorOuter E (χ₁ - χ₂) ψ = spinorOuter E χ₁ ψ - spinorOuter E χ₂ ψ := by
  simp [spinorOuter_def, Matrix.sub_vecMulVec]

@[simp] theorem spinorOuter_sub_right (χ ψ₁ ψ₂ : Fin (2 ^ n) → ℂ) :
    spinorOuter E χ (ψ₁ - ψ₂) = spinorOuter E χ ψ₁ - spinorOuter E χ ψ₂ := by
  simp [spinorOuter_def, Matrix.vecMulVec_sub]

@[simp] theorem spinorOuter_neg_left (χ ψ : Fin (2 ^ n) → ℂ) :
    spinorOuter E (-χ) ψ = -spinorOuter E χ ψ := by simp [spinorOuter_def]

@[simp] theorem spinorOuter_neg_right (χ ψ : Fin (2 ^ n) → ℂ) :
    spinorOuter E χ (-ψ) = -spinorOuter E χ ψ := by simp [spinorOuter_def]

@[simp] theorem spinorOuter_smul_left (c : ℂ) (χ ψ : Fin (2 ^ n) → ℂ) :
    spinorOuter E (c • χ) ψ = c • spinorOuter E χ ψ := by simp [spinorOuter_def]

@[simp] theorem spinorOuter_smul_right (c : ℂ) (χ ψ : Fin (2 ^ n) → ℂ) :
    spinorOuter E χ (c • ψ) = c • spinorOuter E χ ψ := by simp [spinorOuter_def]

@[simp] theorem spinorOuter_mulVec (χ ψ φ : Fin (2 ^ n) → ℂ) :
    spinorOuter E χ ψ *ᵥ φ = spinorScalar E ψ φ • χ := by
  rw [spinorOuter_def, Matrix.vecMulVec_mulVec, spinorScalar_def]; simp

/-- Left multiplication of an outer product by a matrix acts on the column spinor. -/
theorem mul_spinorOuter (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (χ ψ : Fin (2 ^ n) → ℂ) :
    M * spinorOuter E χ ψ = spinorOuter E (M *ᵥ χ) ψ := by
  rw [spinorOuter_def, Matrix.mul_vecMulVec, spinorOuter_def]

/-- Trace of an outer product equals the scalar product:
`\mathrm{Tr}(\chi \psi \cdot) = \psi \cdot \chi`. -/
theorem spinorOuter_trace (χ ψ : Fin (2 ^ n) → ℂ) :
    (spinorOuter E χ ψ).trace = spinorScalar E ψ χ := by
  rw [spinorOuter_def, Matrix.trace_vecMulVec, dotProduct_comm, spinorScalar_def]

/-- Associative rule for outer products of spinors:
`(\chi \psi \cdot)(\varphi \xi \cdot) = (\psi \cdot \varphi) \, \chi \xi \cdot`. -/
theorem spinorOuter_mul_spinorOuter (χ ψ φ ξ : Fin (2 ^ n) → ℂ) :
    spinorOuter E χ ψ * spinorOuter E φ ξ = spinorScalar E ψ φ • spinorOuter E χ ξ := by
  rw [spinorOuter_def, spinorOuter_def, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul,
    ← spinorOuter_def, ← spinorScalar_def]

end

/-- Symmetric outer product `\{\chi, \psi\}\cdot = \chi \psi\cdot + \psi \chi\cdot`. -/
def spinorSymOuter {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (χ ψ : Fin (2 ^ n) → ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := spinorOuter E χ ψ + spinorOuter E ψ χ

/-- Unfolding lemma for `spinorSymOuter`. -/
theorem spinorSymOuter_def {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (χ ψ : Fin (2 ^ n) → ℂ) : spinorSymOuter E χ ψ = spinorOuter E χ ψ + spinorOuter E ψ χ := rfl

/-- Commutativity of the symmetric outer product. -/
theorem spinorSymOuter_comm {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (χ ψ : Fin (2 ^ n) → ℂ) : spinorSymOuter E χ ψ = spinorSymOuter E ψ χ := by
  rw [spinorSymOuter_def, spinorSymOuter_def, add_comm]

/-- Antisymmetric outer product `[\chi, \psi]\cdot = \chi \psi\cdot - \psi \chi\cdot`. -/
def spinorAntiOuter {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (χ ψ : Fin (2 ^ n) → ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := spinorOuter E χ ψ - spinorOuter E ψ χ

/-- Unfolding lemma for `spinorAntiOuter`. -/
theorem spinorAntiOuter_def {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (χ ψ : Fin (2 ^ n) → ℂ) :
    spinorAntiOuter E χ ψ = spinorOuter E χ ψ - spinorOuter E ψ χ := rfl

/-- Anticommutativity of the antisymmetric outer product. -/
theorem spinorAntiOuter_anticomm {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (χ ψ : Fin (2 ^ n) → ℂ) : spinorAntiOuter E χ ψ = -spinorAntiOuter E ψ χ := by
  rw [spinorAntiOuter_def, spinorAntiOuter_def, neg_sub]

/-- Self-annihilation of the antisymmetric outer product. -/
@[simp] theorem spinorAntiOuter_self {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : Fin (2 ^ n) → ℂ) : spinorAntiOuter E ψ ψ = 0 := by
  rw [spinorAntiOuter_def, sub_self]

/-- Raised-index chiral basis spinor `\bepsilon^a = E \bepsilon_a`. -/
def raisedBasisSpinor {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (a : Fin n → Bool) : Fin (2 ^ n) → ℂ := E *ᵥ basisSpinor n a

/-- Unfolding lemma for `raisedBasisSpinor`. -/
theorem raisedBasisSpinor_def {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (a : Fin n → Bool) : raisedBasisSpinor E a = E *ᵥ basisSpinor n a := rfl

/-- Expansion of `\bepsilon^a` in the lowered basis `\bepsilon_b`:
`\bepsilon^a = \sum_b E^\top_{ab} \bepsilon_b`. -/
theorem raisedBasisSpinor_eq_sum_upper {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (a : Fin n → Bool) :
    raisedBasisSpinor E a =
      ∑ b : Fin n → Bool, Eᵀ (bitcodeEquiv n a) (bitcodeEquiv n b) • basisSpinor n b := by
  ext i
  rw [raisedBasisSpinor_def, basisSpinor_def, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisSpinor_apply, mul_ite, mul_one,
    mul_zero, transpose_apply, Matrix.col_apply]
  rw [Finset.sum_eq_single ((bitcodeEquiv n).symm i)]
  · simp
  · intro b _ hb; rw [ite_eq_right (fun h ↦ absurd h (fun e ↦ hb (by simp [e])))]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Lowering spinor indices when `E^\top E = 1`: `\bepsilon_b = \sum_a E_{ba} \bepsilon^a`. -/
theorem basisSpinor_eq_sum_lower {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hE : Eᵀ * E = 1) (b : Fin n → Bool) :
    basisSpinor n b =
      ∑ a : Fin n → Bool, E (bitcodeEquiv n b) (bitcodeEquiv n a) • raisedBasisSpinor E a := by
  have hmul : E * Eᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hE
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, raisedBasisSpinor_def, basisSpinor_def,
    Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, Pi.single_apply]
  have hsum : ∑ a : Fin n → Bool, E (bitcodeEquiv n b) (bitcodeEquiv n a) * E i (bitcodeEquiv n a) =
      (E * Eᵀ) (bitcodeEquiv n b) i := by
    rw [Matrix.mul_apply, ← (bitcodeEquiv n).sum_comp]; simp [Matrix.transpose_apply]
  rw [hsum, hmul, Matrix.one_apply]; simp [eq_comm]

/-- Index lowering for `\varepsilon_{2n}`. -/
theorem basisSpinor_eq_sum_lower_evenSpinorMetric (n : ℕ) (b : Fin n → Bool) :
    basisSpinor n b =
      ∑ a : Fin n → Bool, (evenSpinorMetric n) (bitcodeEquiv n b) (bitcodeEquiv n a) •
        raisedBasisSpinor (evenSpinorMetric n) a :=
  basisSpinor_eq_sum_lower (evenSpinorMetric n) (evenSpinorMetric_transpose_mul n) b

/-- Index lowering for `\varepsilon_{\mathrm{alt}, 2n}`. -/
theorem basisSpinor_eq_sum_lower_evenAltSpinorMetric (n : ℕ) (b : Fin n → Bool) :
    basisSpinor n b =
      ∑ a : Fin n → Bool, (evenAltSpinorMetric n) (bitcodeEquiv n b) (bitcodeEquiv n a) •
        raisedBasisSpinor (evenAltSpinorMetric n) a :=
  basisSpinor_eq_sum_lower (evenAltSpinorMetric n) (evenAltSpinorMetric_transpose_mul n) b

/-! ### 2. Supergeometric Algebra as `(1 + 2^n) × (1 + 2^n)` Block Matrices -/

/-- Embedding of a complex scalar into the top-left `1 × 1` block of the supergeometric algebra. -/
def scalarBlock (n : ℕ) (c : ℂ) : Matrix (Unit ⊕ Fin (2 ^ n)) (Unit ⊕ Fin (2 ^ n)) ℂ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ c) 0 0 0

/-- Embedding of a column spinor into the bottom-left `2^n × 1` block. -/
def colBlock {n : ℕ} (ψ : Fin (2 ^ n) → ℂ) :
    Matrix (Unit ⊕ Fin (2 ^ n)) (Unit ⊕ Fin (2 ^ n)) ℂ :=
  Matrix.fromBlocks 0 0 (Matrix.of fun i _ ↦ ψ i) 0

/-- Embedding of a row spinor into the top-right `1 × 2^n` block. -/
def rowBlock {n : ℕ} (ρ : Fin (2 ^ n) → ℂ) :
    Matrix (Unit ⊕ Fin (2 ^ n)) (Unit ⊕ Fin (2 ^ n)) ℂ :=
  Matrix.fromBlocks 0 (Matrix.of fun _ j ↦ ρ j) 0 0

/-- Embedding of a `2^n × 2^n` multivector matrix into the bottom-right block. -/
def multivectorBlock {n : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Unit ⊕ Fin (2 ^ n)) (Unit ⊕ Fin (2 ^ n)) ℂ := Matrix.fromBlocks 0 0 0 A

/-- Assembles a scalar, column spinor, row spinor, and multivector into a single element of
`Matrix (Unit ⊕ Fin (2 ^ n)) (Unit ⊕ Fin (2 ^ n)) ℂ`. -/
def superElement {n : ℕ} (c : ℂ) (ψ ρ : Fin (2 ^ n) → ℂ)
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Unit ⊕ Fin (2 ^ n)) (Unit ⊕ Fin (2 ^ n)) ℂ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ c) (Matrix.of fun _ j ↦ ρ j)
    (Matrix.of fun i _ ↦ ψ i) A

/-- Unfolding lemma for `scalarBlock`. -/
theorem scalarBlock_def (n : ℕ) (c : ℂ) :
    scalarBlock n c = Matrix.fromBlocks (Matrix.of fun _ _ ↦ c) 0 0 0 := rfl

/-- Unfolding lemma for `colBlock`. -/
theorem colBlock_def {n : ℕ} (ψ : Fin (2 ^ n) → ℂ) :
    colBlock ψ = Matrix.fromBlocks 0 0 (Matrix.of fun i _ ↦ ψ i) 0 := rfl

/-- Unfolding lemma for `rowBlock`. -/
theorem rowBlock_def {n : ℕ} (ρ : Fin (2 ^ n) → ℂ) :
    rowBlock ρ = Matrix.fromBlocks 0 (Matrix.of fun _ j ↦ ρ j) 0 0 := rfl

/-- Unfolding lemma for `multivectorBlock`. -/
theorem multivectorBlock_def {n : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    multivectorBlock A = Matrix.fromBlocks 0 0 0 A := rfl

/-- Unfolding lemma for `superElement`. -/
theorem superElement_def {n : ℕ} (c : ℂ) (ψ ρ : Fin (2 ^ n) → ℂ)
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    superElement c ψ ρ A = Matrix.fromBlocks (Matrix.of fun _ _ ↦ c)
      (Matrix.of fun _ j ↦ ρ j) (Matrix.of fun i _ ↦ ψ i) A := rfl

@[simp] theorem scalarBlock_zero (n : ℕ) : scalarBlock n 0 = 0 := by
  ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [scalarBlock_def]

@[simp] theorem scalarBlock_add (n : ℕ) (c₁ c₂ : ℂ) :
    scalarBlock n (c₁ + c₂) = scalarBlock n c₁ + scalarBlock n c₂ := by
  ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [scalarBlock_def]

@[simp] theorem scalarBlock_smul (n : ℕ) (a c : ℂ) :
    scalarBlock n (a * c) = a • scalarBlock n c := by
  ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [scalarBlock_def]

@[simp] theorem colBlock_zero {n : ℕ} : colBlock (0 : Fin (2 ^ n) → ℂ) = 0 := by
  ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [colBlock_def]

@[simp] theorem colBlock_add {n : ℕ} (ψ₁ ψ₂ : Fin (2 ^ n) → ℂ) :
    colBlock (ψ₁ + ψ₂) = colBlock ψ₁ + colBlock ψ₂ := by
  ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [colBlock_def]

@[simp] theorem colBlock_smul {n : ℕ} (a : ℂ) (ψ : Fin (2 ^ n) → ℂ) :
    colBlock (a • ψ) = a • colBlock ψ := by ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [colBlock_def]

@[simp] theorem rowBlock_zero {n : ℕ} : rowBlock (0 : Fin (2 ^ n) → ℂ) = 0 := by
  ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [rowBlock_def]

@[simp] theorem rowBlock_add {n : ℕ} (ρ₁ ρ₂ : Fin (2 ^ n) → ℂ) :
    rowBlock (ρ₁ + ρ₂) = rowBlock ρ₁ + rowBlock ρ₂ := by
  ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [rowBlock_def]

@[simp] theorem rowBlock_smul {n : ℕ} (a : ℂ) (ρ : Fin (2 ^ n) → ℂ) :
    rowBlock (a • ρ) = a • rowBlock ρ := by ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [rowBlock_def]

@[simp] theorem multivectorBlock_zero {n : ℕ} :
    multivectorBlock (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 0 := by
  ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [multivectorBlock_def]

@[simp] theorem multivectorBlock_add {n : ℕ} (A₁ A₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    multivectorBlock (A₁ + A₂) = multivectorBlock A₁ + multivectorBlock A₂ := by
  ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [multivectorBlock_def]

@[simp] theorem multivectorBlock_smul {n : ℕ} (a : ℂ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    multivectorBlock (a • A) = a • multivectorBlock A := by
  ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [multivectorBlock_def]

/-- Decomposition of `superElement` into its four orthogonal block summands. -/
theorem superElement_eq_sum {n : ℕ} (c : ℂ) (ψ ρ : Fin (2 ^ n) → ℂ)
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    superElement c ψ ρ A = scalarBlock n c + colBlock ψ + rowBlock ρ + multivectorBlock A := by
  ext (⟨⟩ | i) (⟨⟩ | j) <;>
    simp [superElement_def, scalarBlock_def, colBlock_def, rowBlock_def, multivectorBlock_def]

@[simp] theorem superElement_zero {n : ℕ} :
    superElement (0 : ℂ) (0 : Fin (2 ^ n) → ℂ) 0 0 = 0 := by
  rw [superElement_eq_sum]; simp

/-- Linear equivalence decomposing the supergeometric algebra
`Matrix (Unit ⊕ Fin (2 ^ n)) (Unit ⊕ Fin (2 ^ n)) ℂ` into scalars, column spinors, row spinors,
and multivectors. -/
def superElementEquiv (n : ℕ) :
    (ℂ × (Fin (2 ^ n) → ℂ) × (Fin (2 ^ n) → ℂ) × Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ≃ₗ[ℂ]
      Matrix (Unit ⊕ Fin (2 ^ n)) (Unit ⊕ Fin (2 ^ n)) ℂ where
  toFun p := superElement p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun M :=
    (M (.inl ()) (.inl ()), fun i ↦ M (.inr i) (.inl ()), fun j ↦ M (.inl ()) (.inr j),
      M.toBlocks₂₂)
  left_inv p := by rcases p with ⟨c, ψ, ρ, A⟩; ext <;> simp [superElement_def, Matrix.toBlocks₂₂]
  right_inv M := by
    ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [superElement_def, Matrix.toBlocks₂₂]
  map_add' p q := by ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [superElement_def]
  map_smul' a p := by ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [superElement_def]

@[simp] theorem superElementEquiv_apply (n : ℕ)
    (p : ℂ × (Fin (2 ^ n) → ℂ) × (Fin (2 ^ n) → ℂ) × Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    superElementEquiv n p = superElement p.1 p.2.1 p.2.2.1 p.2.2.2 := rfl

@[simp] theorem superElementEquiv_symm_apply (n : ℕ)
    (M : Matrix (Unit ⊕ Fin (2 ^ n)) (Unit ⊕ Fin (2 ^ n)) ℂ) :
    (superElementEquiv n).symm M = (M (.inl ()) (.inl ()), fun i ↦ M (.inr i) (.inl ()),
      fun j ↦ M (.inl ()) (.inr j), M.toBlocks₂₂) := rfl

/-- Complex dimension `(1 + 2 ^ n) ^ 2` of the supergeometric algebra matrix ring. -/
theorem finrank_superalgebra (n : ℕ) :
    Module.finrank ℂ (Matrix (Unit ⊕ Fin (2 ^ n)) (Unit ⊕ Fin (2 ^ n)) ℂ) = (1 + 2 ^ n) ^ 2 := by
  rw [Module.finrank_matrix, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
    Module.finrank_self, mul_one, sq]

/-- Product of two scalar blocks. -/
theorem scalarBlock_mul_scalarBlock (n : ℕ) (c₁ c₂ : ℂ) :
    scalarBlock n c₁ * scalarBlock n c₂ = scalarBlock n (c₁ * c₂) := by
  rw [scalarBlock_def, scalarBlock_def, scalarBlock_def, fromBlocks_multiply]
  ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [Matrix.mul_apply]

/-- Product of a row block and a column block yields a scalar block. -/
theorem rowBlock_mul_colBlock {n : ℕ} (ρ ψ : Fin (2 ^ n) → ℂ) :
    rowBlock ρ * colBlock ψ = scalarBlock n (ρ ⬝ᵥ ψ) := by
  rw [rowBlock_def, colBlock_def, scalarBlock_def, fromBlocks_multiply]
  ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [Matrix.mul_apply, dotProduct]

/-- Product of a metric-induced row spinor block and a column spinor block yields the spinor scalar
product. -/
theorem rowBlock_rowSpinor_mul_colBlock {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ χ : Fin (2 ^ n) → ℂ) :
    rowBlock (rowSpinor E ψ) * colBlock χ = scalarBlock n (spinorScalar E ψ χ) := by
  rw [rowBlock_mul_colBlock, spinorScalar_def]

/-- Product of a column block and a row block yields a multivector block. -/
theorem colBlock_mul_rowBlock {n : ℕ} (ψ ρ : Fin (2 ^ n) → ℂ) :
    colBlock ψ * rowBlock ρ = multivectorBlock (Matrix.vecMulVec ψ ρ) := by
  rw [colBlock_def, rowBlock_def, multivectorBlock_def, fromBlocks_multiply]
  ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

/-- Product of a column spinor block and a metric-induced row spinor block yields the outer product
multivector. -/
theorem colBlock_mul_rowBlock_rowSpinor {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (χ ψ : Fin (2 ^ n) → ℂ) :
    colBlock χ * rowBlock (rowSpinor E ψ) = multivectorBlock (spinorOuter E χ ψ) := by
  rw [colBlock_mul_rowBlock, spinorOuter_def]

/-- Exclusion principle: product of two row spinor blocks vanishes. -/
theorem rowBlock_mul_rowBlock {n : ℕ} (ρ₁ ρ₂ : Fin (2 ^ n) → ℂ) :
    rowBlock ρ₁ * rowBlock ρ₂ = 0 := by
  rw [rowBlock_def, rowBlock_def, fromBlocks_multiply]; simp

/-- Exclusion principle: product of two column spinor blocks vanishes. -/
theorem colBlock_mul_colBlock {n : ℕ} (ψ₁ ψ₂ : Fin (2 ^ n) → ℂ) :
    colBlock ψ₁ * colBlock ψ₂ = 0 := by
  rw [colBlock_def, colBlock_def, fromBlocks_multiply]; simp

/-- Product of two multivector blocks. -/
theorem multivectorBlock_mul_multivectorBlock {n : ℕ}
    (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    multivectorBlock A * multivectorBlock B = multivectorBlock (A * B) := by
  rw [multivectorBlock_def, multivectorBlock_def, multivectorBlock_def, fromBlocks_multiply]; simp

/-- Action of a multivector block on a column spinor block. -/
theorem multivectorBlock_mul_colBlock {n : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : Fin (2 ^ n) → ℂ) : multivectorBlock A * colBlock ψ = colBlock (A *ᵥ ψ) := by
  rw [multivectorBlock_def, colBlock_def, colBlock_def, fromBlocks_multiply]
  ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Action of a row spinor block on a multivector block. -/
theorem rowBlock_mul_multivectorBlock {n : ℕ} (ρ : Fin (2 ^ n) → ℂ)
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    rowBlock ρ * multivectorBlock A = rowBlock (ρ ᵥ* A) := by
  rw [rowBlock_def, multivectorBlock_def, rowBlock_def, fromBlocks_multiply]
  ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-- Right action of a scalar block on a column spinor block. -/
theorem colBlock_mul_scalarBlock {n : ℕ} (ψ : Fin (2 ^ n) → ℂ) (c : ℂ) :
    colBlock ψ * scalarBlock n c = colBlock (c • ψ) := by
  rw [colBlock_def, scalarBlock_def, colBlock_def, fromBlocks_multiply]
  ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [Matrix.mul_apply, mul_comm]

/-- Associative rule inside the `(1 + 2^n) × (1 + 2^n)` supergeometric algebra matrix ring. -/
theorem superalgebra_associative {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (χ ψ φ ξ : Fin (2 ^ n) → ℂ) :
    (colBlock χ * rowBlock (rowSpinor E ψ)) * (colBlock φ * rowBlock (rowSpinor E ξ)) =
      spinorScalar E ψ φ • (colBlock χ * rowBlock (rowSpinor E ξ)) := by
  calc (colBlock χ * rowBlock (rowSpinor E ψ)) * (colBlock φ * rowBlock (rowSpinor E ξ))
      = colBlock χ * (rowBlock (rowSpinor E ψ) * colBlock φ) * rowBlock (rowSpinor E ξ) := by
        simp only [mul_assoc]
    _ = (colBlock χ * scalarBlock n (spinorScalar E ψ φ)) * rowBlock (rowSpinor E ξ) := by
        rw [rowBlock_rowSpinor_mul_colBlock]
    _ = spinorScalar E ψ φ • (colBlock χ * rowBlock (rowSpinor E ξ)) := by
        rw [colBlock_mul_scalarBlock, colBlock_smul, Algebra.smul_mul_assoc]

/-! ### 3. Inductive Chiral Row Spinors and Outer-Product Matrices -/

/-- Row spinor transformation under an antidiagonal block metric `blockMat 0 E (s • E) 0`. -/
theorem rowSpinor_blockMat_antiDiag {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s : ℂ)
    (u v : Fin (2 ^ n) → ℂ) :
    rowSpinor (blockMat 0 E (s • E) 0) (stackVec u v) =
      stackVec (s • rowSpinor E v) (rowSpinor E u) := by
  ext i
  obtain ⟨x, rfl⟩ := (finSplit n).surjective i
  rw [rowSpinor_def, Matrix.vecMul, dotProduct, ← (finSplit n).sum_comp, Fintype.sum_sum_type]
  cases x <;> simp [rowSpinor_def, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_left_comm]

/-- Inductive formula for `\varepsilon_{2(n+1)}` on up-bit row spinors. -/
theorem rowSpinor_evenSpinorMetric_succ_true {n : ℕ} (a : Fin (n + 1) → Bool)
    (ha : a (Fin.last n) = true) :
    rowSpinor (evenSpinorMetric (n + 1)) (basisSpinor (n + 1) a) =
      stackVec 0 (rowSpinor (evenSpinorMetric n) (basisSpinor n (fun k ↦ a k.castSucc))) := by
  rw [basisSpinor_succ_true a ha, evenSpinorMetric_succ, rowSpinor_blockMat_antiDiag]; simp

/-- Inductive formula for `\varepsilon_{2(n+1)}` on down-bit row spinors. -/
theorem rowSpinor_evenSpinorMetric_succ_false {n : ℕ} (a : Fin (n + 1) → Bool)
    (ha : a (Fin.last n) = false) :
    rowSpinor (evenSpinorMetric (n + 1)) (basisSpinor (n + 1) a) =
      stackVec (((-1 : ℂ) ^ n) •
        rowSpinor (evenSpinorMetric n) (basisSpinor n (fun k ↦ a k.castSucc))) 0 := by
  rw [basisSpinor_succ_false a ha, evenSpinorMetric_succ, rowSpinor_blockMat_antiDiag]; simp

/-- Inductive formula for `\varepsilon_{\mathrm{alt}, 2(n+1)}` on up-bit row spinors. -/
theorem rowSpinor_evenAltSpinorMetric_succ_true {n : ℕ} (a : Fin (n + 1) → Bool)
    (ha : a (Fin.last n) = true) :
    rowSpinor (evenAltSpinorMetric (n + 1)) (basisSpinor (n + 1) a) =
      stackVec 0 (rowSpinor (evenAltSpinorMetric n) (basisSpinor n (fun k ↦ a k.castSucc))) := by
  rw [basisSpinor_succ_true a ha, evenAltSpinorMetric_succ, rowSpinor_blockMat_antiDiag]; simp

/-- Inductive formula for `\varepsilon_{\mathrm{alt}, 2(n+1)}` on down-bit row spinors. -/
theorem rowSpinor_evenAltSpinorMetric_succ_false {n : ℕ} (a : Fin (n + 1) → Bool)
    (ha : a (Fin.last n) = false) :
    rowSpinor (evenAltSpinorMetric (n + 1)) (basisSpinor (n + 1) a) =
      stackVec (((-1 : ℂ) ^ (n + 1)) •
        rowSpinor (evenAltSpinorMetric n) (basisSpinor n (fun k ↦ a k.castSucc))) 0 := by
  rw [basisSpinor_succ_false a ha, evenAltSpinorMetric_succ, rowSpinor_blockMat_antiDiag]; simp

/-- Outer product of stacked vectors in `blockMat` form. -/
theorem vecMulVec_stackVec {n : ℕ} (u₁ v₁ u₂ v₂ : Fin (2 ^ n) → ℂ) :
    Matrix.vecMulVec (stackVec u₁ v₁) (stackVec u₂ v₂) =
      blockMat (Matrix.vecMulVec u₁ u₂) (Matrix.vecMulVec u₁ v₂)
        (Matrix.vecMulVec v₁ u₂) (Matrix.vecMulVec v₁ v₂) := by
  refine blockMat_ext fun x y ↦ ?_; cases x <;> cases y <;> simp [Matrix.vecMulVec_apply]

private lemma basisSpinor_snoc_true {n : ℕ} (A : Fin n → Bool) :
    basisSpinor (n + 1) (Fin.snoc A true) = stackVec (basisSpinor n A) 0 := by
  rw [basisSpinor_succ_true _ (by simp)]; congr 1; ext k; simp [Fin.snoc_castSucc]

private lemma basisSpinor_snoc_false {n : ℕ} (A : Fin n → Bool) :
    basisSpinor (n + 1) (Fin.snoc A false) = stackVec 0 (basisSpinor n A) := by
  rw [basisSpinor_succ_false _ (by simp)]; congr 1; ext k; simp [Fin.snoc_castSucc]

private lemma rowSpinor_antiDiag_snoc_true {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s : ℂ) (B : Fin n → Bool) :
    rowSpinor (blockMat 0 E (s • E) 0) (basisSpinor (n + 1) (Fin.snoc B true)) =
      stackVec 0 (rowSpinor E (basisSpinor n B)) := by
  rw [basisSpinor_snoc_true, rowSpinor_blockMat_antiDiag, rowSpinor_zero, smul_zero]

private lemma rowSpinor_antiDiag_snoc_false {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s : ℂ) (B : Fin n → Bool) :
    rowSpinor (blockMat 0 E (s • E) 0) (basisSpinor (n + 1) (Fin.snoc B false)) =
      stackVec (s • rowSpinor E (basisSpinor n B)) 0 := by
  rw [basisSpinor_snoc_false, rowSpinor_blockMat_antiDiag, rowSpinor_zero]

/-- Parametric `\uparrow\uparrow` block outer product for an antidiagonal metric
`blockMat 0 E (s • E) 0`. -/
theorem spinorOuter_blockMat_antiDiag_tt {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s : ℂ) (A B : Fin n → Bool) :
    spinorOuter (blockMat 0 E (s • E) 0) (basisSpinor (n + 1) (Fin.snoc A true))
        (basisSpinor (n + 1) (Fin.snoc B true)) =
      blockMat 0 (spinorOuter E (basisSpinor n A) (basisSpinor n B)) 0 0 := by
  rw [spinorOuter_def, basisSpinor_snoc_true, rowSpinor_antiDiag_snoc_true, vecMulVec_stackVec]
  simp [spinorOuter_def]

/-- Parametric `\uparrow\downarrow` block outer product. -/
theorem spinorOuter_blockMat_antiDiag_tf {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s : ℂ) (A B : Fin n → Bool) :
    spinorOuter (blockMat 0 E (s • E) 0) (basisSpinor (n + 1) (Fin.snoc A true))
        (basisSpinor (n + 1) (Fin.snoc B false)) =
      blockMat (s • spinorOuter E (basisSpinor n A) (basisSpinor n B)) 0 0 0 := by
  rw [spinorOuter_def, basisSpinor_snoc_true, rowSpinor_antiDiag_snoc_false, vecMulVec_stackVec]
  simp [spinorOuter_def]

/-- Parametric `\downarrow\uparrow` block outer product. -/
theorem spinorOuter_blockMat_antiDiag_ft {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s : ℂ) (A B : Fin n → Bool) :
    spinorOuter (blockMat 0 E (s • E) 0) (basisSpinor (n + 1) (Fin.snoc A false))
        (basisSpinor (n + 1) (Fin.snoc B true)) =
      blockMat 0 0 0 (spinorOuter E (basisSpinor n A) (basisSpinor n B)) := by
  rw [spinorOuter_def, basisSpinor_snoc_false, rowSpinor_antiDiag_snoc_true, vecMulVec_stackVec]
  simp [spinorOuter_def]

/-- Parametric `\downarrow\downarrow` block outer product. -/
theorem spinorOuter_blockMat_antiDiag_ff {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s : ℂ) (A B : Fin n → Bool) :
    spinorOuter (blockMat 0 E (s • E) 0) (basisSpinor (n + 1) (Fin.snoc A false))
        (basisSpinor (n + 1) (Fin.snoc B false)) =
      blockMat 0 0 (s • spinorOuter E (basisSpinor n A) (basisSpinor n B)) 0 := by
  rw [spinorOuter_def, basisSpinor_snoc_false, rowSpinor_antiDiag_snoc_false, vecMulVec_stackVec]
  simp [spinorOuter_def]

/-- Block outer product `\bepsilon_{A\uparrow} \bepsilon_{B\uparrow}\cdot` for
`\varepsilon_{2(n+1)}`. -/
theorem spinorOuter_evenSpinorMetric_succ_tt (n : ℕ) (A B : Fin n → Bool) :
    spinorOuter (evenSpinorMetric (n + 1)) (basisSpinor (n + 1) (Fin.snoc A true))
        (basisSpinor (n + 1) (Fin.snoc B true)) =
      blockMat 0 (spinorOuter (evenSpinorMetric n) (basisSpinor n A) (basisSpinor n B)) 0 0 := by
  rw [evenSpinorMetric_succ, spinorOuter_blockMat_antiDiag_tt]

/-- Block outer product `\bepsilon_{A\uparrow} \bepsilon_{B\downarrow}\cdot` for
`\varepsilon_{2(n+1)}`. -/
theorem spinorOuter_evenSpinorMetric_succ_tf (n : ℕ) (A B : Fin n → Bool) :
    spinorOuter (evenSpinorMetric (n + 1)) (basisSpinor (n + 1) (Fin.snoc A true))
        (basisSpinor (n + 1) (Fin.snoc B false)) =
      blockMat (((-1 : ℂ) ^ n) •
        spinorOuter (evenSpinorMetric n) (basisSpinor n A) (basisSpinor n B)) 0 0 0 := by
  rw [evenSpinorMetric_succ, spinorOuter_blockMat_antiDiag_tf]

/-- Block outer product `\bepsilon_{A\downarrow} \bepsilon_{B\uparrow}\cdot` for
`\varepsilon_{2(n+1)}`. -/
theorem spinorOuter_evenSpinorMetric_succ_ft (n : ℕ) (A B : Fin n → Bool) :
    spinorOuter (evenSpinorMetric (n + 1)) (basisSpinor (n + 1) (Fin.snoc A false))
        (basisSpinor (n + 1) (Fin.snoc B true)) =
      blockMat 0 0 0 (spinorOuter (evenSpinorMetric n) (basisSpinor n A) (basisSpinor n B)) := by
  rw [evenSpinorMetric_succ, spinorOuter_blockMat_antiDiag_ft]

/-- Block outer product `\bepsilon_{A\downarrow} \bepsilon_{B\downarrow}\cdot` for
`\varepsilon_{2(n+1)}`. -/
theorem spinorOuter_evenSpinorMetric_succ_ff (n : ℕ) (A B : Fin n → Bool) :
    spinorOuter (evenSpinorMetric (n + 1)) (basisSpinor (n + 1) (Fin.snoc A false))
        (basisSpinor (n + 1) (Fin.snoc B false)) =
      blockMat 0 0 (((-1 : ℂ) ^ n) •
        spinorOuter (evenSpinorMetric n) (basisSpinor n A) (basisSpinor n B)) 0 := by
  rw [evenSpinorMetric_succ, spinorOuter_blockMat_antiDiag_ff]

/-- Block outer product `\bepsilon_{A\uparrow} \bepsilon_{B\uparrow}\cdot` for
`\varepsilon_{\mathrm{alt}, 2(n+1)}`. -/
theorem spinorOuter_evenAltSpinorMetric_succ_tt (n : ℕ) (A B : Fin n → Bool) :
    spinorOuter (evenAltSpinorMetric (n + 1)) (basisSpinor (n + 1) (Fin.snoc A true))
        (basisSpinor (n + 1) (Fin.snoc B true)) =
      blockMat 0
        (spinorOuter (evenAltSpinorMetric n) (basisSpinor n A) (basisSpinor n B)) 0 0 := by
  rw [evenAltSpinorMetric_succ, spinorOuter_blockMat_antiDiag_tt]

/-- Block outer product `\bepsilon_{A\uparrow} \bepsilon_{B\downarrow}\cdot` for
`\varepsilon_{\mathrm{alt}, 2(n+1)}`. -/
theorem spinorOuter_evenAltSpinorMetric_succ_tf (n : ℕ) (A B : Fin n → Bool) :
    spinorOuter (evenAltSpinorMetric (n + 1)) (basisSpinor (n + 1) (Fin.snoc A true))
        (basisSpinor (n + 1) (Fin.snoc B false)) =
      blockMat (((-1 : ℂ) ^ (n + 1)) •
        spinorOuter (evenAltSpinorMetric n) (basisSpinor n A) (basisSpinor n B)) 0 0 0 := by
  rw [evenAltSpinorMetric_succ, spinorOuter_blockMat_antiDiag_tf]

/-- Block outer product `\bepsilon_{A\downarrow} \bepsilon_{B\uparrow}\cdot` for
`\varepsilon_{\mathrm{alt}, 2(n+1)}`. -/
theorem spinorOuter_evenAltSpinorMetric_succ_ft (n : ℕ) (A B : Fin n → Bool) :
    spinorOuter (evenAltSpinorMetric (n + 1)) (basisSpinor (n + 1) (Fin.snoc A false))
        (basisSpinor (n + 1) (Fin.snoc B true)) =
      blockMat 0 0 0
        (spinorOuter (evenAltSpinorMetric n) (basisSpinor n A) (basisSpinor n B)) := by
  rw [evenAltSpinorMetric_succ, spinorOuter_blockMat_antiDiag_ft]

/-- Block outer product `\bepsilon_{A\downarrow} \bepsilon_{B\downarrow}\cdot` for
`\varepsilon_{\mathrm{alt}, 2(n+1)}`. -/
theorem spinorOuter_evenAltSpinorMetric_succ_ff (n : ℕ) (A B : Fin n → Bool) :
    spinorOuter (evenAltSpinorMetric (n + 1)) (basisSpinor (n + 1) (Fin.snoc A false))
        (basisSpinor (n + 1) (Fin.snoc B false)) =
      blockMat 0 0 (((-1 : ℂ) ^ (n + 1)) •
        spinorOuter (evenAltSpinorMetric n) (basisSpinor n A) (basisSpinor n B)) 0 := by
  rw [evenAltSpinorMetric_succ, spinorOuter_blockMat_antiDiag_ff]

/-- Number of down (`false`) bits in a spinor bitcode `a : Fin n → Bool`. -/
def bitDownCount {n : ℕ} (a : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun k ↦ a k = false).card

/-- Unfolding lemma for `bitDownCount`. -/
theorem bitDownCount_def {n : ℕ} (a : Fin n → Bool) :
    bitDownCount a = (Finset.univ.filter fun k ↦ a k = false).card := rfl

/-- Chiral parity sign `(-1) ^ (#down(A) + n + #down(B))` determining whether the outer product
`\bepsilon_A \bepsilon_B\cdot` is even (`+1`) or odd (`-1`). -/
def outerParitySign (n : ℕ) (A B : Fin n → Bool) : ℂ :=
  (-1 : ℂ) ^ (bitDownCount A + n + bitDownCount B)

/-- Unfolding lemma for `outerParitySign`. -/
theorem outerParitySign_def (n : ℕ) (A B : Fin n → Bool) :
    outerParitySign n A B = (-1 : ℂ) ^ (bitDownCount A + n + bitDownCount B) := rfl

private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- Squaring `outerParitySign n A B` yields `1`. -/
@[simp] theorem outerParitySign_mul_self (n : ℕ) (A B : Fin n → Bool) :
    outerParitySign n A B * outerParitySign n A B = 1 := by
  rw [outerParitySign_def, neg_one_pow_mul_self]

private lemma evenSpinorMetric_mul_evenChiralOpMat (n : ℕ) :
    evenSpinorMetric n * evenChiralOpMat n =
      (-1 : ℂ) ^ n • (evenChiralOpMat n * evenSpinorMetric n) := by
  have h := congrArg ((-1 : ℂ) ^ n • ·) (evenChiralOpMat_mul_evenSpinorMetric n)
  rw [smul_smul, neg_one_pow_mul_self, one_smul] at h
  exact h.symm

private lemma evenChiralOpMat_mul_spinorOuter_mul_evenChiralOpMat_aux {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hE : E * evenChiralOpMat n = (-1 : ℂ) ^ n • (evenChiralOpMat n * E))
    (A B : Fin n → Bool) :
    evenChiralOpMat n * spinorOuter E (basisSpinor n A) (basisSpinor n B) * evenChiralOpMat n =
      outerParitySign n A B • spinorOuter E (basisSpinor n A) (basisSpinor n B) := by
  rw [mul_spinorOuter, evenChiralOpMat_mulVec_basisSpinor, spinorOuter_smul_left,
    Algebra.smul_mul_assoc, spinorOuter_def, Matrix.vecMulVec_mul, rowSpinor_def,
    Matrix.vecMul_vecMul, hE, Matrix.vecMul_smul, ← Matrix.vecMul_vecMul,
    ← evenChiralOpMat_transpose n, Matrix.vecMul_transpose, evenChiralOpMat_mulVec_basisSpinor,
    Matrix.smul_vecMul, ← rowSpinor_def]
  simp only [Matrix.vecMulVec_smul, ← spinorOuter_def, smul_smul]
  rw [outerParitySign_def, bitDownCount_def, bitDownCount_def, pow_add, pow_add, mul_assoc]

/-- Chiral conjugation of a basis outer product for `\varepsilon_{2n}`:
`\varkappa_{2n} (\bepsilon_A \bepsilon_B\cdot) \varkappa_{2n} =`
`\pm (\bepsilon_A \bepsilon_B\cdot)`. -/
theorem evenChiralOpMat_mul_spinorOuter_mul_evenChiralOpMat_evenSpinorMetric
    (n : ℕ) (A B : Fin n → Bool) :
    evenChiralOpMat n * spinorOuter (evenSpinorMetric n) (basisSpinor n A) (basisSpinor n B) *
        evenChiralOpMat n =
      outerParitySign n A B •
        spinorOuter (evenSpinorMetric n) (basisSpinor n A) (basisSpinor n B) :=
  evenChiralOpMat_mul_spinorOuter_mul_evenChiralOpMat_aux (evenSpinorMetric n)
    (evenSpinorMetric_mul_evenChiralOpMat n) A B

/-- Chiral conjugation of a basis outer product for `\varepsilon_{\mathrm{alt}, 2n}`. -/
theorem evenChiralOpMat_mul_spinorOuter_mul_evenChiralOpMat_evenAltSpinorMetric
    (n : ℕ) (A B : Fin n → Bool) :
    evenChiralOpMat n *
        spinorOuter (evenAltSpinorMetric n) (basisSpinor n A) (basisSpinor n B) *
        evenChiralOpMat n =
      outerParitySign n A B •
        spinorOuter (evenAltSpinorMetric n) (basisSpinor n A) (basisSpinor n B) := by
  refine evenChiralOpMat_mul_spinorOuter_mul_evenChiralOpMat_aux (evenAltSpinorMetric n) ?_ A B
  calc evenAltSpinorMetric n * evenChiralOpMat n
      = evenChiralOpMat n * (evenSpinorMetric n * evenChiralOpMat n) := by
        rw [evenAltSpinorMetric_eq_evenChiralOpMat_mul, mul_assoc]
    _ = (-1 : ℂ) ^ n • (evenChiralOpMat n * evenAltSpinorMetric n) := by
        rw [evenSpinorMetric_mul_evenChiralOpMat, mul_smul_comm,
          evenAltSpinorMetric_eq_evenChiralOpMat_mul]

private lemma inv_sqrt_two_mul_sqrt_two :
    (1 / (Real.sqrt 2 : ℂ)) * (Real.sqrt 2 : ℂ) = 1 := by
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
  field_simp [hne]

private lemma block_factor_tt {n : ℕ} (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (p : ℂ) :
    blockMat 0 M 0 0 =
      (1 / (Real.sqrt 2 : ℂ)) • (liftSignedMat p M * chiralVecMat (n + 1) (Fin.last n)) := by
  rw [liftSignedMat_def, chiralVecMat_succ_last, blockMat_mul, blockMat_smul]
  simp only [mul_zero, add_zero, smul_zero, mul_smul_comm, mul_one, smul_smul]
  rw [inv_sqrt_two_mul_sqrt_two, one_smul]

private lemma block_factor_tf {n : ℕ} (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s p : ℂ) :
    blockMat (s • M) 0 0 0 =
      (s * (1 / 2 : ℂ)) • (liftSignedMat p M *
        (chiralVecMat (n + 1) (Fin.last n) * chiralBarVecMat (n + 1) (Fin.last n))) := by
  rw [liftSignedMat_def, chiralVecMat_mul_chiralBarVecMat_succ_last, blockMat_mul, blockMat_smul]
  simp [smul_smul]

private lemma block_factor_ft {n : ℕ} (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (p : ℂ) (hp : p * p = 1) :
    blockMat 0 0 0 M =
      (p * (1 / 2 : ℂ)) • (liftSignedMat p M *
        (chiralBarVecMat (n + 1) (Fin.last n) * chiralVecMat (n + 1) (Fin.last n))) := by
  rw [liftSignedMat_def, chiralBarVecMat_mul_chiralVecMat_succ_last, blockMat_mul, blockMat_smul]
  simp [smul_smul, mul_assoc, hp]

private lemma block_factor_ff {n : ℕ} (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (s p : ℂ) (hp : p * p = 1) :
    blockMat 0 0 (s • M) 0 =
      (p * s * (1 / (Real.sqrt 2 : ℂ))) •
        (liftSignedMat p M * chiralBarVecMat (n + 1) (Fin.last n)) := by
  rw [liftSignedMat_def, chiralBarVecMat_succ_last, blockMat_mul, blockMat_smul]
  simp only [mul_zero, add_zero, smul_zero, zero_add, mul_smul_comm, mul_one, smul_smul]
  have hc : p * s * (1 / (Real.sqrt 2 : ℂ)) * ((Real.sqrt 2 : ℂ) * p) = s := by
    calc p * s * (1 / (Real.sqrt 2 : ℂ)) * ((Real.sqrt 2 : ℂ) * p)
        = (p * p) * s * ((1 / (Real.sqrt 2 : ℂ)) * (Real.sqrt 2 : ℂ)) := by ring
      _ = s := by rw [hp, inv_sqrt_two_mul_sqrt_two, one_mul, mul_one]
  rw [hc]

/-- Inductive `\uparrow\uparrow` representation for `\varepsilon_{2(n+1)}`. -/
theorem bepsilontrix_evenSpinorMetric_tt (n : ℕ) (A B : Fin n → Bool) :
    spinorOuter (evenSpinorMetric (n + 1)) (basisSpinor (n + 1) (Fin.snoc A true))
        (basisSpinor (n + 1) (Fin.snoc B true)) =
      (1 / (Real.sqrt 2 : ℂ)) • (liftSignedMat (outerParitySign n A B)
        (spinorOuter (evenSpinorMetric n) (basisSpinor n A) (basisSpinor n B)) *
          chiralVecMat (n + 1) (Fin.last n)) := by
  rw [spinorOuter_evenSpinorMetric_succ_tt, block_factor_tt]

/-- Inductive `\uparrow\downarrow` representation for `\varepsilon_{2(n+1)}`. -/
theorem bepsilontrix_evenSpinorMetric_tf (n : ℕ) (A B : Fin n → Bool) :
    spinorOuter (evenSpinorMetric (n + 1)) (basisSpinor (n + 1) (Fin.snoc A true))
        (basisSpinor (n + 1) (Fin.snoc B false)) =
      ((-1 : ℂ) ^ n * (1 / 2 : ℂ)) • (liftSignedMat (outerParitySign n A B)
        (spinorOuter (evenSpinorMetric n) (basisSpinor n A) (basisSpinor n B)) *
          (chiralVecMat (n + 1) (Fin.last n) * chiralBarVecMat (n + 1) (Fin.last n))) := by
  rw [spinorOuter_evenSpinorMetric_succ_tf, block_factor_tf]

/-- Inductive `\downarrow\uparrow` representation for `\varepsilon_{2(n+1)}`. -/
theorem bepsilontrix_evenSpinorMetric_ft (n : ℕ) (A B : Fin n → Bool) :
    spinorOuter (evenSpinorMetric (n + 1)) (basisSpinor (n + 1) (Fin.snoc A false))
        (basisSpinor (n + 1) (Fin.snoc B true)) =
      (outerParitySign n A B * (1 / 2 : ℂ)) • (liftSignedMat (outerParitySign n A B)
        (spinorOuter (evenSpinorMetric n) (basisSpinor n A) (basisSpinor n B)) *
          (chiralBarVecMat (n + 1) (Fin.last n) * chiralVecMat (n + 1) (Fin.last n))) := by
  rw [spinorOuter_evenSpinorMetric_succ_ft, block_factor_ft _ _ (outerParitySign_mul_self n A B)]

/-- Inductive `\downarrow\downarrow` representation for `\varepsilon_{2(n+1)}`. -/
theorem bepsilontrix_evenSpinorMetric_ff (n : ℕ) (A B : Fin n → Bool) :
    spinorOuter (evenSpinorMetric (n + 1)) (basisSpinor (n + 1) (Fin.snoc A false))
        (basisSpinor (n + 1) (Fin.snoc B false)) =
      (outerParitySign n A B * (-1 : ℂ) ^ n * (1 / (Real.sqrt 2 : ℂ))) •
        (liftSignedMat (outerParitySign n A B)
          (spinorOuter (evenSpinorMetric n) (basisSpinor n A) (basisSpinor n B)) *
            chiralBarVecMat (n + 1) (Fin.last n)) := by
  rw [spinorOuter_evenSpinorMetric_succ_ff, block_factor_ff _ _ _ (outerParitySign_mul_self n A B)]

/-- Lifting relation for `\varepsilon_{2(n+1)}`. -/
theorem bepsilontrixNN2_evenSpinorMetric (n : ℕ) (A B : Fin n → Bool) :
    liftSignedMat (outerParitySign n A B)
        (spinorOuter (evenSpinorMetric n) (basisSpinor n A) (basisSpinor n B)) =
      (-1 : ℂ) ^ n • spinorOuter (evenSpinorMetric (n + 1))
        (basisSpinor (n + 1) (Fin.snoc A true)) (basisSpinor (n + 1) (Fin.snoc B false)) +
        outerParitySign n A B • spinorOuter (evenSpinorMetric (n + 1))
          (basisSpinor (n + 1) (Fin.snoc A false)) (basisSpinor (n + 1) (Fin.snoc B true)) := by
  rw [spinorOuter_evenSpinorMetric_succ_tf, spinorOuter_evenSpinorMetric_succ_ft, liftSignedMat_def,
    blockMat_smul, blockMat_smul, blockMat_add, smul_smul, neg_one_pow_mul_self, one_smul]; simp

/-- Inductive `\uparrow\uparrow` representation for `\varepsilon_{\mathrm{alt}, 2(n+1)}`. -/
theorem bepsilontrix_evenAltSpinorMetric_tt (n : ℕ) (A B : Fin n → Bool) :
    spinorOuter (evenAltSpinorMetric (n + 1)) (basisSpinor (n + 1) (Fin.snoc A true))
        (basisSpinor (n + 1) (Fin.snoc B true)) =
      (1 / (Real.sqrt 2 : ℂ)) • (liftSignedMat (outerParitySign n A B)
        (spinorOuter (evenAltSpinorMetric n) (basisSpinor n A) (basisSpinor n B)) *
          chiralVecMat (n + 1) (Fin.last n)) := by
  rw [spinorOuter_evenAltSpinorMetric_succ_tt, block_factor_tt]

/-- Inductive `\uparrow\downarrow` representation for `\varepsilon_{\mathrm{alt}, 2(n+1)}`. -/
theorem bepsilontrix_evenAltSpinorMetric_tf (n : ℕ) (A B : Fin n → Bool) :
    spinorOuter (evenAltSpinorMetric (n + 1)) (basisSpinor (n + 1) (Fin.snoc A true))
        (basisSpinor (n + 1) (Fin.snoc B false)) =
      ((-1 : ℂ) ^ (n + 1) * (1 / 2 : ℂ)) • (liftSignedMat (outerParitySign n A B)
        (spinorOuter (evenAltSpinorMetric n) (basisSpinor n A) (basisSpinor n B)) *
          (chiralVecMat (n + 1) (Fin.last n) * chiralBarVecMat (n + 1) (Fin.last n))) := by
  rw [spinorOuter_evenAltSpinorMetric_succ_tf, block_factor_tf]

/-- Inductive `\downarrow\uparrow` representation for `\varepsilon_{\mathrm{alt}, 2(n+1)}`. -/
theorem bepsilontrix_evenAltSpinorMetric_ft (n : ℕ) (A B : Fin n → Bool) :
    spinorOuter (evenAltSpinorMetric (n + 1)) (basisSpinor (n + 1) (Fin.snoc A false))
        (basisSpinor (n + 1) (Fin.snoc B true)) =
      (outerParitySign n A B * (1 / 2 : ℂ)) • (liftSignedMat (outerParitySign n A B)
        (spinorOuter (evenAltSpinorMetric n) (basisSpinor n A) (basisSpinor n B)) *
          (chiralBarVecMat (n + 1) (Fin.last n) * chiralVecMat (n + 1) (Fin.last n))) := by
  rw [spinorOuter_evenAltSpinorMetric_succ_ft, block_factor_ft _ _ (outerParitySign_mul_self n A B)]

/-- Inductive `\downarrow\downarrow` representation for `\varepsilon_{\mathrm{alt}, 2(n+1)}`. -/
theorem bepsilontrix_evenAltSpinorMetric_ff (n : ℕ) (A B : Fin n → Bool) :
    spinorOuter (evenAltSpinorMetric (n + 1)) (basisSpinor (n + 1) (Fin.snoc A false))
        (basisSpinor (n + 1) (Fin.snoc B false)) =
      (outerParitySign n A B * (-1 : ℂ) ^ (n + 1) * (1 / (Real.sqrt 2 : ℂ))) •
        (liftSignedMat (outerParitySign n A B)
          (spinorOuter (evenAltSpinorMetric n) (basisSpinor n A) (basisSpinor n B)) *
            chiralBarVecMat (n + 1) (Fin.last n)) := by
  rw [spinorOuter_evenAltSpinorMetric_succ_ff,
    block_factor_ff _ _ _ (outerParitySign_mul_self n A B)]

/-- Lifting relation for `\varepsilon_{\mathrm{alt}, 2(n+1)}`. -/
theorem bepsilontrixNN2_evenAltSpinorMetric (n : ℕ) (A B : Fin n → Bool) :
    liftSignedMat (outerParitySign n A B)
        (spinorOuter (evenAltSpinorMetric n) (basisSpinor n A) (basisSpinor n B)) =
      (-1 : ℂ) ^ (n + 1) • spinorOuter (evenAltSpinorMetric (n + 1))
        (basisSpinor (n + 1) (Fin.snoc A true)) (basisSpinor (n + 1) (Fin.snoc B false)) +
        outerParitySign n A B • spinorOuter (evenAltSpinorMetric (n + 1))
          (basisSpinor (n + 1) (Fin.snoc A false)) (basisSpinor (n + 1) (Fin.snoc B true)) := by
  rw [spinorOuter_evenAltSpinorMetric_succ_tf, spinorOuter_evenAltSpinorMetric_succ_ft,
    liftSignedMat_def, blockMat_smul, blockMat_smul, blockMat_add, smul_smul, neg_one_pow_mul_self,
    one_smul]; simp

/-- Chirality of an outer product is inherited from its left column spinor factor:
`\varkappa_{2n} \chi = \mu \chi` implies
`\varkappa_{2n} (\chi \psi \cdot) = \mu (\chi \psi \cdot)`. -/
theorem spinorOuter_chiral_of_left {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (χ ψ : Fin (2 ^ n) → ℂ) (μ : ℂ) (hχ : evenChiralOpMat n *ᵥ χ = μ • χ) :
    evenChiralOpMat n * spinorOuter E χ ψ = μ • spinorOuter E χ ψ := by
  rw [mul_spinorOuter, hχ, spinorOuter_smul_left]

/-- An outer product of a right-handed column spinor with any row spinor is right-handed. -/
theorem spinorOuter_rightHanded {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (χ ψ : Fin (2 ^ n) → ℂ) (hχ : evenChiralOpMat n *ᵥ χ = χ) :
    evenChiralOpMat n * spinorOuter E χ ψ = spinorOuter E χ ψ := by
  simpa using spinorOuter_chiral_of_left E χ ψ 1 (by simpa using hχ)

/-- An outer product of a left-handed column spinor with any row spinor is left-handed. -/
theorem spinorOuter_leftHanded {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (χ ψ : Fin (2 ^ n) → ℂ) (hχ : evenChiralOpMat n *ᵥ χ = -χ) :
    evenChiralOpMat n * spinorOuter E χ ψ = -spinorOuter E χ ψ := by
  simpa using spinorOuter_chiral_of_left E χ ψ (-1) (by simpa using hχ)

/-! ### 4. Trace Orthogonality and Coefficient Inversion -/

private lemma evenChiralOpMat_mul_list_prod (n : ℕ) (l : List (Fin (2 * n))) :
    evenChiralOpMat n * (l.map (evenBasisVecMat n)).prod =
      (-1 : ℂ) ^ l.length • ((l.map (evenBasisVecMat n)).prod * evenChiralOpMat n) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    rw [← mul_assoc, evenChiralOpMat_mul_evenBasisVecMat, neg_mul, mul_assoc, ih, mul_smul_comm,
      ← neg_smul, ← neg_one_mul, ← mul_assoc]

private lemma list_prod_evenBasisVecMat_mul_right (n : ℕ) {a : Fin (2 * n)}
    {l : List (Fin (2 * n))} (ha : a ∉ l) :
    (l.map (evenBasisVecMat n)).prod * evenBasisVecMat n a =
      (-1 : ℂ) ^ l.length • (evenBasisVecMat n a * (l.map (evenBasisVecMat n)).prod) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hab : b ≠ a := fun e ↦ ha (by simp [e])
    have hal : a ∉ l := fun h ↦ ha (by simp [h])
    simp only [List.map_cons, List.prod_cons, List.length_cons, mul_assoc, ih hal]
    rw [mul_smul_comm, ← mul_assoc (evenBasisVecMat n b), evenBasisVecMat_anticomm n hab, neg_mul,
      smul_neg, ← neg_one_smul ℂ, smul_smul, ← pow_succ', mul_assoc (evenBasisVecMat n a)]

private lemma trace_eq_zero_of_conj_neg {m : Type*} [Fintype m] [DecidableEq m]
    (U A : Matrix m m ℂ) (hU : U * U = 1) (hconj : U * A * U = -A) : A.trace = 0 := by
  have htr := congrArg Matrix.trace hconj
  rw [Matrix.trace_mul_cycle, hU, one_mul, Matrix.trace_neg] at htr
  simpa using eq_neg_iff_add_eq_zero.mp htr

/-- Every nonempty orthonormal basis `p`-vector matrix `\bgamma_A` is traceless. -/
theorem evenMultivectorMat_trace_eq_zero_of_nonempty {n : ℕ} {s : Finset (Fin (2 * n))}
    (hs : s.Nonempty) : (evenMultivectorMat n s).trace = 0 := by
  by_cases hodd : s.card % 2 = 1
  · refine trace_eq_zero_of_conj_neg (evenChiralOpMat n) _ (evenChiralOpMat_mul_self n) ?_
    rw [evenMultivectorMat_def, evenChiralOpMat_mul_list_prod, smul_mul_assoc, mul_assoc,
      evenChiralOpMat_mul_self, mul_one, Finset.length_sort]
    rcases Nat.even_or_odd' s.card with ⟨k, hk | hk⟩
    · omega
    · rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_smul]
  · have hne : s.sort (· ≤ ·) ≠ [] := by
      intro h; obtain ⟨x, hx⟩ := hs
      have hmem := (s.mem_sort (· ≤ ·)).mpr hx
      rw [h] at hmem; simp at hmem
    cases hsort : s.sort (· ≤ ·) with
    | nil => exact absurd hsort hne
    | cons a l =>
      have hnodup := s.sort_nodup (· ≤ ·)
      rw [hsort, List.nodup_cons] at hnodup
      have hlen : l.length + 1 = s.card := by simpa [hsort] using s.length_sort (· ≤ ·)
      refine trace_eq_zero_of_conj_neg (evenBasisVecMat n a) _ (evenBasisVecMat_mul_self n a) ?_
      rw [evenMultivectorMat_def, hsort, List.map_cons, List.prod_cons,
        ← mul_assoc (evenBasisVecMat n a), evenBasisVecMat_mul_self, one_mul,
        list_prod_evenBasisVecMat_mul_right n hnodup.1]
      rcases Nat.even_or_odd' l.length with ⟨k, hk | hk⟩
      · omega
      · rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_smul]

private lemma evenBasisVecMat_mul_sorted_prod (n : ℕ) (a : Fin (2 * n))
    (l : List (Fin (2 * n))) (hl : l.Pairwise (· < ·)) :
    ∃ c : ℂ, evenBasisVecMat n a * (l.map (evenBasisVecMat n)).prod =
      c • evenMultivectorMat n (symmDiff {a} l.toFinset) := by
  induction l with
  | nil =>
    refine ⟨1, ?_⟩
    rw [List.toFinset_nil, ← Finset.bot_eq_empty, symmDiff_bot]; simp [evenMultivectorMat_def]
  | cons b l ih =>
    rw [List.pairwise_cons] at hl
    have hbnot : b ∉ l.toFinset := fun h ↦ lt_irrefl b (hl.1 b (List.mem_toFinset.mp h))
    have hnodup_l : l.Nodup := hl.2.imp ne_of_lt
    have hl_sort : l.toFinset.sort (· ≤ ·) = l :=
      (List.toFinset_sort (· ≤ ·) hnodup_l).mpr (hl.2.imp le_of_lt)
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hanot : a ∉ (b :: l).toFinset := fun h ↦ by
        rcases List.mem_cons.mp (List.mem_toFinset.mp h) with rfl | hmem
        · exact lt_irrefl _ hab
        · exact lt_irrefl _ (hab.trans (hl.1 _ hmem))
      have hnodup_ab : (a :: b :: l).Nodup :=
        List.nodup_cons.mpr ⟨by simpa [List.mem_toFinset] using hanot,
          List.nodup_cons.mpr ⟨by simpa [List.mem_toFinset] using hbnot, hnodup_l⟩⟩
      have hp_ab : (a :: b :: l).Pairwise (· ≤ ·) := by
        refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦
          le_of_lt (hl.1 x hx), hl.2.imp le_of_lt⟩⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact le_of_lt hab
        · exact le_of_lt (hab.trans (hl.1 x hmem))
      have hsdiff : symmDiff {a} (b :: l).toFinset = (a :: b :: l).toFinset := by
        have hdisj : Disjoint ({a} : Finset (Fin (2 * n))) (b :: l).toFinset := by
          simpa using hanot
        rw [hdisj.symmDiff_eq_sup]; simp only [Finset.singleton_union, List.toFinset_cons]
      refine ⟨1, ?_⟩
      rw [hsdiff, evenMultivectorMat_def, (List.toFinset_sort (· ≤ ·) hnodup_ab).mpr hp_ab,
        one_smul]; simp
    · have hsdiff : symmDiff {a} (a :: l).toFinset = l.toFinset := by
        have hdisj : Disjoint ({a} : Finset (Fin (2 * n))) l.toFinset := by simpa using hbnot
        rw [List.toFinset_cons, ← Finset.singleton_union, ← hdisj.symmDiff_eq_sup,
          symmDiff_symmDiff_cancel_left]
      refine ⟨1, ?_⟩
      rw [hsdiff, evenMultivectorMat_def, hl_sort, one_smul, List.map_cons, List.prod_cons,
        ← mul_assoc, evenBasisVecMat_mul_self, one_mul]
    · obtain ⟨c, hc⟩ := ih hl.2
      let u := symmDiff {a} l.toFinset
      have hbu : ∀ x ∈ u, b < x := fun x hx ↦ by
        rcases Finset.mem_symmDiff.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [Finset.mem_singleton] at h1; rw [h1]; exact hba
        · exact hl.1 x (List.mem_toFinset.mp h1)
      have hbnotu : b ∉ u := fun h ↦ lt_irrefl b (hbu b h)
      have hsdiff : symmDiff {a} (b :: l).toFinset = insert b u := by
        have hdisj1 : Disjoint ({b} : Finset (Fin (2 * n))) l.toFinset := by simpa using hbnot
        have hdisj2 : Disjoint ({b} : Finset (Fin (2 * n))) u := by simpa using hbnotu
        rw [List.toFinset_cons, ← Finset.singleton_union, ← hdisj1.symmDiff_eq_sup,
          symmDiff_left_comm, hdisj2.symmDiff_eq_sup, Finset.singleton_union]
      refine ⟨-c, ?_⟩
      rw [hsdiff, evenMultivectorMat_def,
        Finset.sort_insert (· ≤ ·) (fun x hx ↦ le_of_lt (hbu x hx)) hbnotu, List.map_cons,
        List.prod_cons, List.map_cons, List.prod_cons, ← mul_assoc,
        evenBasisVecMat_anticomm n (ne_of_gt hba), neg_mul, mul_assoc, hc, mul_smul_comm,
        ← evenMultivectorMat_def, ← neg_smul]

private lemma list_prod_mul_evenMultivectorMat (n : ℕ) (t : Finset (Fin (2 * n)))
    (l : List (Fin (2 * n))) (hl : l.Nodup) :
    ∃ c : ℂ, (l.map (evenBasisVecMat n)).prod * evenMultivectorMat n t =
      c • evenMultivectorMat n (symmDiff l.toFinset t) := by
  induction l with
  | nil =>
    refine ⟨1, ?_⟩
    rw [List.toFinset_nil, ← Finset.bot_eq_empty, bot_symmDiff]; simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨c₂, hc₂⟩ := ih hl.2
    let u := symmDiff l.toFinset t
    obtain ⟨c₃, hc₃⟩ :=
      evenBasisVecMat_mul_sorted_prod n a (u.sort (· ≤ ·)) (u.sortedLT_sort).pairwise
    rw [u.sort_toFinset, ← evenMultivectorMat_def] at hc₃
    have hdisj : Disjoint ({a} : Finset (Fin (2 * n))) l.toFinset := by simpa using hl.1
    have hsdiff : symmDiff (a :: l).toFinset t = symmDiff {a} u := by
      rw [List.toFinset_cons, ← Finset.singleton_union, ← hdisj.symmDiff_eq_sup, symmDiff_assoc]
    refine ⟨c₃ * c₂, ?_⟩
    rw [hsdiff, List.map_cons, List.prod_cons, mul_assoc, hc₂, mul_smul_comm, hc₃, smul_smul,
      mul_comm c₃ c₂]

/-- Trace orthogonality of orthonormal basis multivectors:
`\mathrm{Tr}(\tilde{\bgamma}_A \bgamma_B) = 2^n \delta_{AB}`. -/
theorem evenMultivectorRevMat_mul_evenMultivectorMat_trace (n : ℕ)
    (s t : Finset (Fin (2 * n))) :
    (evenMultivectorRevMat n s * evenMultivectorMat n t).trace =
      if s = t then (2 : ℂ) ^ n else 0 := by
  by_cases hst : s = t
  · subst hst
    rw [ite_eq_left rfl, evenMultivectorRevMat_mul, Matrix.trace_one, Fintype.card_fin]
    norm_cast
  · rw [ite_eq_right hst, evenMultivectorRevMat_eq, smul_mul_assoc, Matrix.trace_smul,
      smul_eq_mul]
    obtain ⟨c, hc⟩ := list_prod_mul_evenMultivectorMat n t (s.sort (· ≤ ·)) (s.sort_nodup _)
    rw [s.sort_toFinset, ← evenMultivectorMat_def] at hc
    rw [hc, Matrix.trace_smul, smul_eq_mul]
    have hne : symmDiff s t ≠ ∅ := fun h ↦ hst (symmDiff_eq_bot.mp h)
    rw [evenMultivectorMat_trace_eq_zero_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hne),
      mul_zero, mul_zero]

/-- Linear independence of the `2^(2n)` orthonormal basis multivector matrices `\bgamma_A`. -/
theorem evenMultivectorMat_linearIndependent (n : ℕ) :
    LinearIndependent ℂ (evenMultivectorMat n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc t
  have htr : (evenMultivectorRevMat n t * ∑ s : Finset (Fin (2 * n)),
      c s • evenMultivectorMat n s).trace = 0 := by rw [hc, mul_zero, Matrix.trace_zero]
  simp only [Finset.mul_sum, mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    evenMultivectorRevMat_mul_evenMultivectorMat_trace, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at htr
  exact (mul_eq_zero.mp htr).resolve_right (by norm_num)

/-- Spanning property of the orthonormal basis multivector matrices `\bgamma_A` in
`Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ`. -/
theorem evenMultivectorMat_span_eq_top (n : ℕ) :
    Submodule.span ℂ (Set.range (evenMultivectorMat n)) = ⊤ := by
  refine (evenMultivectorMat_linearIndependent n).span_eq_top_of_card_eq_finrank ?_
  rw [Fintype.card_finset, Fintype.card_fin, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one, ← pow_add, two_mul]

/-- Trace-inversion expansion of an arbitrary `2^n × 2^n` matrix in the orthonormal basis
`\bgamma_A`. -/
theorem matrix_eq_sum_evenMultivectorMat {n : ℕ}
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    M = ∑ s : Finset (Fin (2 * n)),
      ((1 / (2 : ℂ) ^ n) * (evenMultivectorRevMat n s * M).trace) • evenMultivectorMat n s := by
  have hmem : M ∈ Submodule.span ℂ (Set.range (evenMultivectorMat n)) := by
    rw [evenMultivectorMat_span_eq_top]; trivial
  refine Submodule.span_induction (p := fun A _ ↦
      A = ∑ s : Finset (Fin (2 * n)),
        ((1 / (2 : ℂ) ^ n) * (evenMultivectorRevMat n s * A).trace) • evenMultivectorMat n s)
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨t, rfl⟩
    simp only [evenMultivectorRevMat_mul_evenMultivectorMat_trace, mul_ite, mul_zero, ite_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [one_div_mul_cancel (by norm_num), one_smul]
  · simp only [mul_zero, Matrix.trace_zero, zero_smul, Finset.sum_const_zero]
  · intro A B _ _ hA hB
    conv_lhs => rw [hA, hB]
    simp only [mul_add, Matrix.trace_add, add_smul, Finset.sum_add_distrib]
  · intro a A _ hA
    conv_lhs => rw [hA]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, smul_smul]; congr 1; ring

/-- Expansion of an arbitrary `2^n × 2^n` matrix in the basis spinor outer-product basis when
`E^\top E = 1`. -/
theorem matrix_eq_sum_spinorOuter {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hE : Eᵀ * E = 1) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    M = ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
      (M * Eᵀ) (bitcodeEquiv n a) (bitcodeEquiv n b) •
        spinorOuter E (basisSpinor n a) (basisSpinor n b) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, spinorOuter_apply,
    basisSpinor_apply, rowSpinor_def, Matrix.vecMul, dotProduct, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single ((bitcodeEquiv n).symm i)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    rw [(bitcodeEquiv n).sum_comp (fun k ↦ (M * Eᵀ) i k * E k j), ← Matrix.mul_apply,
      Matrix.mul_assoc, hE, Matrix.mul_one]
  · intro a _ ha
    have hne : i ≠ bitcodeEquiv n a := fun h ↦ ha (by simp [h])
    simp only [hne, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Outer products of chiral basis spinors span `Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ` whenever
`E^\top E = 1`. -/
theorem spinorOuter_basis_span_eq_top {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hE : Eᵀ * E = 1) :
    Submodule.span ℂ (Set.range fun p : (Fin n → Bool) × (Fin n → Bool) ↦
      spinorOuter E (basisSpinor n p.1) (basisSpinor n p.2)) = ⊤ := by
  rw [eq_top_iff]
  intro M _
  rw [matrix_eq_sum_spinorOuter E hE M]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, b), rfl⟩)

/-- Expansion coefficient `\gamma^A_{ab} = 2^{-n} (\bepsilon_b \cdot \tilde{\bgamma}_A
\bepsilon_a)`. -/
noncomputable def gammaCoeffUpper {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (s : Finset (Fin (2 * n))) (a b : Fin n → Bool) : ℂ :=
  (1 / (2 : ℂ) ^ n) *
    spinorScalar E (basisSpinor n b) (evenMultivectorRevMat n s *ᵥ basisSpinor n a)

/-- Unfolding lemma for `gammaCoeffUpper`. -/
theorem gammaCoeffUpper_def {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (s : Finset (Fin (2 * n))) (a b : Fin n → Bool) :
    gammaCoeffUpper E s a b = (1 / (2 : ℂ) ^ n) *
      spinorScalar E (basisSpinor n b) (evenMultivectorRevMat n s *ᵥ basisSpinor n a) := rfl

/-- Expansion coefficient
`\gamma_A^{ab} = s_{\varepsilon^2} (\bepsilon^a \cdot \bgamma_A \bepsilon^b)`. -/
noncomputable def gammaCoeffLower {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s_sq : ℂ)
    (s : Finset (Fin (2 * n))) (a b : Fin n → Bool) : ℂ :=
  s_sq * spinorScalar E (raisedBasisSpinor E a) (evenMultivectorMat n s *ᵥ raisedBasisSpinor E b)

/-- Unfolding lemma for `gammaCoeffLower`. -/
theorem gammaCoeffLower_def {n : ℕ} (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s_sq : ℂ)
    (s : Finset (Fin (2 * n))) (a b : Fin n → Bool) :
    gammaCoeffLower E s_sq s a b = s_sq *
      spinorScalar E (raisedBasisSpinor E a) (evenMultivectorMat n s *ᵥ raisedBasisSpinor E b) :=
  rfl

/-- Expansion of a basis spinor outer product in terms of orthonormal basis multivectors. -/
theorem spinorOuter_eq_sum_evenMultivectorMat {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (a b : Fin n → Bool) :
    spinorOuter E (basisSpinor n a) (basisSpinor n b) =
      ∑ s : Finset (Fin (2 * n)), gammaCoeffUpper E s a b • evenMultivectorMat n s := by
  conv_lhs =>
    rw [matrix_eq_sum_evenMultivectorMat (spinorOuter E (basisSpinor n a) (basisSpinor n b))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_spinorOuter, spinorOuter_trace, gammaCoeffUpper_def]

/-- Expansion of a basis spinor outer product for `\varepsilon_{2n}`. -/
theorem spinorOuter_evenSpinorMetric_eq_sum_evenMultivectorMat (n : ℕ) (a b : Fin n → Bool) :
    spinorOuter (evenSpinorMetric n) (basisSpinor n a) (basisSpinor n b) =
      ∑ s : Finset (Fin (2 * n)),
        gammaCoeffUpper (evenSpinorMetric n) s a b • evenMultivectorMat n s :=
  spinorOuter_eq_sum_evenMultivectorMat (evenSpinorMetric n) a b

/-- Expansion of a basis spinor outer product for `\varepsilon_{\mathrm{alt}, 2n}`. -/
theorem spinorOuter_evenAltSpinorMetric_eq_sum_evenMultivectorMat (n : ℕ) (a b : Fin n → Bool) :
    spinorOuter (evenAltSpinorMetric n) (basisSpinor n a) (basisSpinor n b) =
      ∑ s : Finset (Fin (2 * n)),
        gammaCoeffUpper (evenAltSpinorMetric n) s a b • evenMultivectorMat n s :=
  spinorOuter_eq_sum_evenMultivectorMat (evenAltSpinorMetric n) a b

private lemma spinorScalar_raisedBasisSpinor {n : ℕ}
    (E M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hE : Eᵀ * E = 1) (a b : Fin n → Bool) :
    spinorScalar E (raisedBasisSpinor E a) (M *ᵥ raisedBasisSpinor E b) =
      (M * E) (bitcodeEquiv n a) (bitcodeEquiv n b) := by
  calc spinorScalar E (raisedBasisSpinor E a) (M *ᵥ raisedBasisSpinor E b)
      = (E *ᵥ basisSpinor n a) ⬝ᵥ (E *ᵥ (M *ᵥ (E *ᵥ basisSpinor n b))) := by
        simp only [spinorScalar_eq_dotProduct_mulVec, raisedBasisSpinor_def]
    _ = (M *ᵥ (E *ᵥ basisSpinor n b)) ⬝ᵥ (Eᵀ *ᵥ (E *ᵥ basisSpinor n a)) := by
        rw [← Matrix.dotProduct_transpose_mulVec]
    _ = basisSpinor n a ⬝ᵥ ((M * E) *ᵥ basisSpinor n b) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hE, Matrix.one_mulVec, dotProduct_comm]
    _ = (M * E) (bitcodeEquiv n a) (bitcodeEquiv n b) := by
        simp only [basisSpinor_def, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
          single_dotProduct, Matrix.col_apply, one_mul]

/-- Expansion of an orthonormal basis multivector in terms of outer products of basis spinors. -/
theorem evenMultivectorMat_eq_sum_spinorOuter {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s_sq : ℂ) (hE : Eᵀ * E = 1)
    (hsq : E * E = s_sq • 1) (hs : s_sq * s_sq = 1) (s : Finset (Fin (2 * n))) :
    evenMultivectorMat n s =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        gammaCoeffLower E s_sq s a b • spinorOuter E (basisSpinor n a) (basisSpinor n b) := by
  have hET : Eᵀ = s_sq • E := by
    have h1 := congrArg (Eᵀ * ·) hsq
    rw [← Matrix.mul_assoc, hE, one_mul, mul_smul_comm, Matrix.mul_one] at h1
    have h2 := congrArg (s_sq • ·) h1
    rw [smul_smul, hs, one_smul] at h2
    exact h2.symm
  conv_lhs => rw [matrix_eq_sum_spinorOuter E hE (evenMultivectorMat n s)]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  congr 1
  rw [gammaCoeffLower_def, spinorScalar_raisedBasisSpinor E (evenMultivectorMat n s) hE a b, hET,
    mul_smul_comm, Matrix.smul_apply, smul_eq_mul]

/-- Expansion of an orthonormal basis multivector `\bgamma_A` in terms of outer products of basis
spinors for `\varepsilon_{2n}`. -/
theorem evenMultivectorMat_eq_sum_spinorOuter_evenSpinorMetric (n : ℕ)
    (s : Finset (Fin (2 * n))) :
    evenMultivectorMat n s =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        gammaCoeffLower (evenSpinorMetric n) ((-1 : ℂ) ^ ((2 * n + 1) / 4)) s a b •
          spinorOuter (evenSpinorMetric n) (basisSpinor n a) (basisSpinor n b) :=
  evenMultivectorMat_eq_sum_spinorOuter (evenSpinorMetric n) ((-1 : ℂ) ^ ((2 * n + 1) / 4))
    (evenSpinorMetric_transpose_mul n) (evenSpinorMetric_mul_self n)
    (neg_one_pow_mul_self _) s

/-- Expansion of an orthonormal basis multivector `\bgamma_A` in terms of outer products of basis
spinors for `\varepsilon_{\mathrm{alt}, 2n}`. -/
theorem evenMultivectorMat_eq_sum_spinorOuter_evenAltSpinorMetric (n : ℕ)
    (s : Finset (Fin (2 * n))) :
    evenMultivectorMat n s =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        gammaCoeffLower (evenAltSpinorMetric n) ((-1 : ℂ) ^ ((2 * n + 2) / 4)) s a b •
          spinorOuter (evenAltSpinorMetric n) (basisSpinor n a) (basisSpinor n b) :=
  evenMultivectorMat_eq_sum_spinorOuter (evenAltSpinorMetric n) ((-1 : ℂ) ^ ((2 * n + 2) / 4))
    (evenAltSpinorMetric_transpose_mul n) (evenAltSpinorMetric_mul_self n)
    (neg_one_pow_mul_self _) s

private lemma rowSpinor_map_conj_eq_self {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hE : E.map (starRingEnd ℂ) = E) (a : Fin n → Bool) :
    star (rowSpinor E (basisSpinor n a)) = rowSpinor E (basisSpinor n a) := by
  ext j
  simp only [Pi.star_apply, Complex.star_def, rowSpinor_def, Matrix.vecMul, dotProduct,
    map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := congrFun (basisSpinor_map_conj n a) i
  simp only [Pi.star_apply, Complex.star_def] at h1
  have h2 : (starRingEnd ℂ) (E i j) = E i j := by simpa using congrFun (congrFun hE i) j
  rw [h1, h2]

private lemma spinorOuter_map_conj_eq_self {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hE : E.map (starRingEnd ℂ) = E) (a b : Fin n → Bool) :
    (spinorOuter E (basisSpinor n a) (basisSpinor n b)).map (starRingEnd ℂ) =
      spinorOuter E (basisSpinor n a) (basisSpinor n b) := by
  ext i j
  have h1 := congrFun (basisSpinor_map_conj n a) i
  have h2 := congrFun (rowSpinor_map_conj_eq_self E hE b) j
  simp only [Pi.star_apply, Complex.star_def] at h1 h2
  simp only [Matrix.map_apply, spinorOuter_apply, map_mul, h1, h2]

/-- In the chiral representation with `\varepsilon_{2n}`, every row basis spinor
`\bepsilon_a\cdot` is real. -/
theorem rowSpinor_evenSpinorMetric_basisSpinor_star (n : ℕ) (a : Fin n → Bool) :
    star (rowSpinor (evenSpinorMetric n) (basisSpinor n a)) =
      rowSpinor (evenSpinorMetric n) (basisSpinor n a) :=
  rowSpinor_map_conj_eq_self (evenSpinorMetric n) (evenSpinorMetric_map_conj n) a

/-- In the chiral representation with `\varepsilon_{\mathrm{alt}, 2n}`, every row basis spinor
`\bepsilon_a\cdot` is real. -/
theorem rowSpinor_evenAltSpinorMetric_basisSpinor_star (n : ℕ) (a : Fin n → Bool) :
    star (rowSpinor (evenAltSpinorMetric n) (basisSpinor n a)) =
      rowSpinor (evenAltSpinorMetric n) (basisSpinor n a) :=
  rowSpinor_map_conj_eq_self (evenAltSpinorMetric n) (evenAltSpinorMetric_map_conj n) a

/-- In the chiral representation with `\varepsilon_{2n}`, every basis spinor outer product
`\bepsilon_a \bepsilon_b\cdot` is real. -/
theorem spinorOuter_evenSpinorMetric_basisSpinor_map_conj (n : ℕ) (a b : Fin n → Bool) :
    (spinorOuter (evenSpinorMetric n) (basisSpinor n a) (basisSpinor n b)).map (starRingEnd ℂ) =
      spinorOuter (evenSpinorMetric n) (basisSpinor n a) (basisSpinor n b) :=
  spinorOuter_map_conj_eq_self (evenSpinorMetric n) (evenSpinorMetric_map_conj n) a b

/-- In the chiral representation with `\varepsilon_{\mathrm{alt}, 2n}`, every basis spinor outer
product `\bepsilon_a \bepsilon_b\cdot` is real. -/
theorem spinorOuter_evenAltSpinorMetric_basisSpinor_map_conj (n : ℕ) (a b : Fin n → Bool) :
    (spinorOuter (evenAltSpinorMetric n) (basisSpinor n a) (basisSpinor n b)).map
        (starRingEnd ℂ) =
      spinorOuter (evenAltSpinorMetric n) (basisSpinor n a) (basisSpinor n b) :=
  spinorOuter_map_conj_eq_self (evenAltSpinorMetric n) (evenAltSpinorMetric_map_conj n) a b

/-- Inverse orthogonality of `\gamma_A^{ab}` and `\gamma^B_{ab}` over spinor indices
`\sum_{a, b} \gamma_A^{ab} \gamma^B_{ab} = \delta_A^B`. -/
theorem sum_gammaCoeffLower_mul_gammaCoeffUpper {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s_sq : ℂ) (hE : Eᵀ * E = 1)
    (hsq : E * E = s_sq • 1) (hs : s_sq * s_sq = 1) (t u : Finset (Fin (2 * n))) :
    ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        gammaCoeffLower E s_sq t a b * gammaCoeffUpper E u a b =
      if t = u then 1 else 0 := by
  have hmul : evenMultivectorRevMat n u * evenMultivectorMat n t =
      ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, gammaCoeffLower E s_sq t a b •
        (evenMultivectorRevMat n u * spinorOuter E (basisSpinor n a) (basisSpinor n b)) := by
    conv_lhs => rhs; rw [evenMultivectorMat_eq_sum_spinorOuter E s_sq hE hsq hs t]
    simp only [Finset.mul_sum, mul_smul_comm]
  have htr : ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, gammaCoeffLower E s_sq t a b *
        spinorScalar E (basisSpinor n b) (evenMultivectorRevMat n u *ᵥ basisSpinor n a) =
      (evenMultivectorRevMat n u * evenMultivectorMat n t).trace := by
    have h := congrArg Matrix.trace hmul
    simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, mul_spinorOuter,
      spinorOuter_trace] at h
    exact h.symm
  calc ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
          gammaCoeffLower E s_sq t a b * gammaCoeffUpper E u a b
      = (1 / (2 : ℂ) ^ n) * ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
          gammaCoeffLower E s_sq t a b *
            spinorScalar E (basisSpinor n b) (evenMultivectorRevMat n u *ᵥ basisSpinor n a) := by
        simp only [gammaCoeffUpper_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = (1 / (2 : ℂ) ^ n) * (evenMultivectorRevMat n u * evenMultivectorMat n t).trace := by
        rw [htr]
    _ = if t = u then 1 else 0 := by
        rw [evenMultivectorRevMat_mul_evenMultivectorMat_trace]
        by_cases htu : t = u
        · subst htu; simp only [↓reduceIte]; exact one_div_mul_cancel (by norm_num)
        · have hut : u ≠ t := fun e ↦ htu e.symm; simp [htu, hut]

/-- Inverse orthogonality of `\gamma^A_{ab}` and `\gamma_A^{cd}` over multivector indices
`\sum_A \gamma^A_{ab} \gamma_A^{cd} = \delta_a^c \delta_b^d`. -/
theorem sum_gammaCoeffUpper_mul_gammaCoeffLower {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s_sq : ℂ) (hE : Eᵀ * E = 1)
    (hsq : E * E = s_sq • 1) (hs : s_sq * s_sq = 1) (a b a' b' : Fin n → Bool) :
    ∑ s : Finset (Fin (2 * n)),
        gammaCoeffUpper E s a b * gammaCoeffLower E s_sq s a' b' =
      if a = a' ∧ b = b' then 1 else 0 := by
  have hexp : spinorOuter E (basisSpinor n a) (basisSpinor n b) =
      ∑ c : Fin n → Bool, ∑ d : Fin n → Bool,
        (∑ s : Finset (Fin (2 * n)), gammaCoeffUpper E s a b * gammaCoeffLower E s_sq s c d) •
          spinorOuter E (basisSpinor n c) (basisSpinor n d) := by
    conv_lhs => rw [spinorOuter_eq_sum_evenMultivectorMat E a b]
    simp_rw [evenMultivectorMat_eq_sum_spinorOuter E s_sq hE hsq hs, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun d _ ↦ by rw [Finset.sum_smul]
  have hm := congrArg (· * Eᵀ) hexp
  have hmulE : E * Eᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hE
  have hterm : ∀ c d : Fin n → Bool,
      spinorOuter E (basisSpinor n c) (basisSpinor n d) * Eᵀ =
        Matrix.vecMulVec (basisSpinor n c) (basisSpinor n d) := fun c d ↦ by
    rw [spinorOuter_def, Matrix.vecMulVec_mul, rowSpinor_def, Matrix.vecMul_vecMul, hmulE,
      Matrix.vecMul_one]
  simp only [hterm, Finset.sum_mul, smul_mul_assoc] at hm
  have hentry := congrArg (fun M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ ↦
    M (bitcodeEquiv n a') (bitcodeEquiv n b')) hm
  simp only [Matrix.vecMulVec_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    basisSpinor_apply, (bitcodeEquiv n).injective.eq_iff, mul_ite, mul_one, mul_zero] at hentry
  rw [Finset.sum_eq_single a' _ (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single b' _ (fun h ↦ absurd (Finset.mem_univ _) h)] at hentry
  · simp only [↓reduceIte] at hentry; rw [← hentry]
    by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb, eq_comm]
  · intro d _ hd; simp [Ne.symm hd]
  · intro c _ hc; simp [Ne.symm hc]

end Papers.arxiv_2212_11998
