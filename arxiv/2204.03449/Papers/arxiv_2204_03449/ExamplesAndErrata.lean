module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, R. Deb, A. K. Das, "Column
   competent tensors and tensor complementarity problem", arXiv:2204.03449,
   https://arxiv.org/abs/2204.03449. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03449.AuxiliaryMatrix
public import Papers.arxiv_2204_03449.ColumnCompetent
public import Papers.arxiv_2204_03449.Preliminaries

import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases

/-!
# Examples, Intended-Domain Witnesses, and Source Discrepancies for `arxiv-2204.03449`

This module formalizes Examples 3.1–3.6 of A. Dutta, R. Deb, and A. K. Das, *"Column competent
tensors and tensor complementarity problem"* (`arXiv:2204.03449v1`), constructs concrete
non-symmetric intended-domain witnesses satisfying the standing hypotheses of Section 3 (both
row-diagonal and non-row-diagonal with `B = 0`), and provides formal counterexamples and repaired
theorems for all four mathematical discrepancies identified in the source preprint.

## Main declarations

- **Paper Examples 3.1–3.6**:
  - `ex_3_1_tensor`, `vecContract_ex_3_1_tensor`, `ex_3_1_isColumnCompetent` (Example 3.1).
  - `ex_3_2_tensor`, `vecContract_ex_3_2_tensor`, `ex_3_2_isColumnCompetent`,
    `ex_3_2_not_isColumnAdequate` (Example 3.2: column competent but not column adequate).
  - `ex_3_3_tensor`, `vecContract_ex_3_3_tensor`, `ex_3_3_isColumnAdequate`,
    `ex_3_3_not_isPosSemidef` (Example 3.3: column adequate but not positive semidefinite).
  - `ex_3_4_tensor`, `ex_3_4_isZTensor`, `vecContract_ex_3_4_tensor`,
    `ex_3_4_not_isColumnCompetent` (Example 3.4: `Z`-tensor that is not column competent).
  - `ex_3_5_tensor`, `vecContract_ex_3_5_tensor`, `ex_3_5_isColumnCompetent`,
    `ex_3_5_not_isNondegenerate` (Example 3.5: column competent but not nondegenerate).
  - `ex_3_6_printedMatrix`, `ex_3_6_auxMatrix_eq`, `ex_3_6_printedMatrix_ne_vecContract`,
    `ex_3_6_auxMatrix_not_isColumnCompetent`, `ex_3_6_printedMatrix_not_isColumnCompetent`
    (Example 3.6 and its auxiliary matrix correction).
- **Intended-domain joint non-vacuity witnesses**:
  - `nondegEvenRowDiagTensor` and its verified properties (`nondegEvenRowDiagTensor_isRowDiagonal`,
    `nondegEvenRowDiagTensor_not_isSymmetric`, `nondegEvenRowDiagTensor_not_isDiagonal`,
    `nondegEvenRowDiagTensor_isNondegenerate`, `nondegEvenRowDiagTensor_isColumnCompetent`,
    `nondegEvenRowDiagTensor_isColumnAdequate`, `nondegEvenRowDiagTensor_isR0Tensor`,
    `nondegEvenRowDiagTensor_auxBlock_eq_zero`,
    `nondegEvenRowDiagTensor_auxMatrix_isColumnCompetent`,
    `nondegEvenRowDiagTensor_tcpSolution`, `nondegEvenRowDiagTensor_isLocallyOmegaUnique`).
  - `nonRowDiagAuxZeroTensor` (a non-row-diagonal even-order column competent tensor with
    `auxOffDiagBlock = 0`, establishing Theorems 3.12–3.13 and Corollary 3.4 outside the
    row-diagonal class).
- **Source discrepancy counterexamples and repaired statements**:
  - Erratum 1 (Proposition 3.1): `prop_3_1_free_x_counterexample`,
    `prop_3_1_even_ineq_counterexample`, `prop_3_1_repaired_pointwise`,
    `prop_3_1_repaired_columnCompetent`.
  - Erratum 2 (Proposition 3.2): `prop_3_2_counterexample`, `prop_3_2_repaired`.
  - Erratum 3 (Example 3.6): `ex_3_6_auxMatrix_eq`, `ex_3_6_printedMatrix_ne_vecContract`.
  - Erratum 4 (Theorem 3.10 proof step): `thm_3_10_proof_step_tensor`,
    `thm_3_10_proof_step_majorizationMatrix`, `thm_3_10_proof_step_offDiag_ne_zero`,
    `thm_3_10_proof_step_auxMatrix_not_isColumnCompetent`,
    `thm_3_10_proof_step_allOnes_mulVec_zero`.

## Source correspondence

- `Competent-1.tex`:
  - Example 3.1: `ex_3_1_tensor`, `ex_3_1_isColumnCompetent`.
  - Example 3.2: `ex_3_2_tensor`, `ex_3_2_isColumnAdequate`, `ex_3_2_isColumnCompetent`.
  - Example 3.3: `ex_3_3_tensor`, `ex_3_3_isColumnAdequate`, `ex_3_3_not_isPosSemidef`.
  - Proposition 3.1: `prop_3_1_free_x_counterexample`, `prop_3_1_even_ineq_counterexample`,
    `prop_3_1_repaired_pointwise`, `prop_3_1_repaired_columnCompetent`.
  - Example 3.4: `ex_3_4_tensor`, `ex_3_4_isZTensor`, `ex_3_4_not_isColumnCompetent`.
  - Proposition 3.2: `prop_3_2_counterexample`, `prop_3_2_repaired`.
  - Example 3.5: `ex_3_5_tensor`, `ex_3_5_isColumnCompetent`, `ex_3_5_not_isNondegenerate`.
  - Example 3.6: `ex_3_6_printedMatrix`, `ex_3_6_auxMatrix_eq`,
    `ex_3_6_printedMatrix_ne_vecContract`, `ex_3_6_auxMatrix_not_isColumnCompetent`.
  - Theorem 3.10 proof step:
    `thm_3_10_proof_step_tensor`, `thm_3_10_proof_step_allOnes_mulVec_zero`.

## Formalization Notes

Four formal discrepancies in `Competent-1.tex` (Proposition 3.1, Proposition 3.2, Example 3.6, and
Theorem 3.10's block dimension and necessity proof step) are proved and documented in
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2204_03449

@[expose] public section

open Matrix

private lemma reindex_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℝ) (y : κ → ℝ) :
    Matrix.reindex e e M *ᵥ y = (M *ᵥ (y ∘ e)) ∘ e.symm := by
  ext k
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  exact (Fintype.sum_equiv e (fun b ↦ M (e.symm k) b * y (e b))
    (fun j ↦ M (e.symm k) (e.symm j) * y j) (fun b ↦ by simp)).symm

private def fin3ToFin2Equiv : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 where
  toFun idx := (idx 0, idx 1, idx 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv idx := funext fun k ↦ by fin_cases k <;> rfl
  right_inv _ := rfl

private def fin4ToFin2Equiv : (Fin 4 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 where
  toFun idx := (idx 0, idx 1, idx 2, idx 3)
  invFun p := ![p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv idx := funext fun k ↦ by fin_cases k <;> rfl
  right_inv _ := rfl

private lemma sum_fin3_fin2 (f : (Fin 3 → Fin 2) → ℝ) :
    (∑ idx : Fin 3 → Fin 2, f idx) =
      f ![0, 0, 0] + f ![0, 0, 1] + f ![0, 1, 0] + f ![0, 1, 1] +
        f ![1, 0, 0] + f ![1, 0, 1] + f ![1, 1, 0] + f ![1, 1, 1] := by
  rw [← Equiv.sum_comp fin3ToFin2Equiv.symm]
  simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have h : ∀ a b c : Fin 2, fin3ToFin2Equiv.symm (a, b, c) = ![a, b, c] := fun _ _ _ ↦ rfl
  simp_rw [h]
  ring

private lemma sum_fin4_fin2 (f : (Fin 4 → Fin 2) → ℝ) :
    (∑ idx : Fin 4 → Fin 2, f idx) =
      f ![0, 0, 0, 0] + f ![0, 0, 0, 1] + f ![0, 0, 1, 0] + f ![0, 0, 1, 1] +
        f ![0, 1, 0, 0] + f ![0, 1, 0, 1] + f ![0, 1, 1, 0] + f ![0, 1, 1, 1] +
        f ![1, 0, 0, 0] + f ![1, 0, 0, 1] + f ![1, 0, 1, 0] + f ![1, 0, 1, 1] +
        f ![1, 1, 0, 0] + f ![1, 1, 0, 1] + f ![1, 1, 1, 0] + f ![1, 1, 1, 1] := by
  rw [← Equiv.sum_comp fin4ToFin2Equiv.symm]
  simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have h : ∀ a b c d : Fin 2, fin4ToFin2Equiv.symm (a, b, c, d) = ![a, b, c, d] :=
    fun _ _ _ _ ↦ rfl
  simp_rw [h]
  ring

private lemma erase_zero_fin3 :
    (Finset.univ.erase (⟨0, by omega⟩ : Fin 3)) = {1, 2} := by
  decide

private lemma erase_zero_fin4 :
    (Finset.univ.erase (⟨0, by omega⟩ : Fin 4)) = {1, 2, 3} := by
  decide

/-! ### Section 1: Paper Examples 3.1–3.5 -/

/-- **Example 3.1**: the order-`3`, dimension-`2` tensor with `a_{001} = a_{010} = a_{011} =
a_{101} = a_{110} = a_{111} = 1` and `a_{000} = a_{100} = 0`. -/
def ex_3_1_tensor : CubicTensor 3 2 ℝ :=
  fun idx ↦ if idx 1 = 0 ∧ idx 2 = 0 then 0 else 1

/-- Contraction formula `𝒜 x² = (2 x₀ x₁ + x₁², 2 x₀ x₁ + x₁²)ᵀ` for Example 3.1. -/
theorem vecContract_ex_3_1_tensor (x : Fin 2 → ℝ) :
    ex_3_1_tensor.vecContract x = ![2 * x 0 * x 1 + x 1 ^ 2, 2 * x 0 * x 1 + x 1 ^ 2] := by
  ext i
  rw [CubicTensor.vecContract_apply_of_pos (by omega), sum_fin3_fin2, erase_zero_fin3]
  fin_cases i <;>
  · simp [ex_3_1_tensor]
    ring

/-- Example 3.1 is a column competent tensor. -/
theorem ex_3_1_isColumnCompetent : ex_3_1_tensor.IsColumnCompetent := by
  intro x hx
  rw [vecContract_ex_3_1_tensor] at hx ⊢
  have h1 : x 1 * (2 * x 0 * x 1 + x 1 ^ 2) = 0 := by simpa using hx 1
  have hval : 2 * x 0 * x 1 + x 1 ^ 2 = 0 := by
    rcases eq_or_ne (x 1) 0 with hx1 | hx1
    · simp [hx1]
    · exact (mul_eq_zero.mp h1).resolve_left hx1
  ext i
  fin_cases i <;> simp [hval]

/-- **Example 3.2**: the order-`4`, dimension-`2` tensor with `a_{0000} = -1`, `a_{0001} = -1`,
`a_{0010} = 1`, and `0` elsewhere. -/
def ex_3_2_tensor : CubicTensor 4 2 ℝ :=
  fun idx ↦
    if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 0 then -1
    else if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 1 then -1
    else if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 1 ∧ idx 3 = 0 then 1
    else 0

/-- Contraction formula `𝒜 x³ = (-x₀³, 0)ᵀ` for Example 3.2. -/
theorem vecContract_ex_3_2_tensor (x : Fin 2 → ℝ) :
    ex_3_2_tensor.vecContract x = ![-(x 0 ^ 3), 0] := by
  ext i
  rw [CubicTensor.vecContract_apply_of_pos (by omega), sum_fin4_fin2, erase_zero_fin4]
  fin_cases i
  · simp [ex_3_2_tensor]
    ring
  · simp [ex_3_2_tensor]

/-- Example 3.2 is a column competent tensor. -/
theorem ex_3_2_isColumnCompetent : ex_3_2_tensor.IsColumnCompetent := by
  intro x hx
  rw [vecContract_ex_3_2_tensor] at hx ⊢
  have h0 : -(x 0 ^ 4) = 0 := by
    have h0' : x 0 * -(x 0 ^ 3) = 0 := by simpa using hx 0
    linarith
  have hx0 : x 0 = 0 := eq_zero_of_pow_eq_zero (neg_eq_zero.mp h0)
  ext i
  fin_cases i <;> simp [hx0]

/-- Example 3.2 is not column adequate, witnessed by `x = (1, 2)ᵀ`. -/
theorem ex_3_2_not_isColumnAdequate : ¬ ex_3_2_tensor.IsColumnAdequate := by
  intro had
  have hle : ∀ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i * ex_3_2_tensor.vecContract ![1, 2] i ≤ 0 := by
    intro i
    rw [vecContract_ex_3_2_tensor]
    fin_cases i <;> norm_num
  have hzero := congrFun (had ![1, 2] hle) 0
  rw [vecContract_ex_3_2_tensor] at hzero
  norm_num at hzero

/-- **Example 3.3**: the order-`4`, dimension-`2` tensor with `a_{0000} = 2`, `a_{0001} = 1`,
`a_{1011} = 4`, `a_{1111} = 2`, and `0` elsewhere. -/
def ex_3_3_tensor : CubicTensor 4 2 ℝ :=
  fun idx ↦
    if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 0 then 2
    else if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 1 then 1
    else if idx 0 = 1 ∧ idx 1 = 0 ∧ idx 2 = 1 ∧ idx 3 = 1 then 4
    else if idx 0 = 1 ∧ idx 1 = 1 ∧ idx 2 = 1 ∧ idx 3 = 1 then 2
    else 0

/-- Contraction formula `𝒜 x³ = (2 x₀³ + x₀² x₁, 4 x₀ x₁² + 2 x₁³)ᵀ` for Example 3.3. -/
theorem vecContract_ex_3_3_tensor (x : Fin 2 → ℝ) :
    ex_3_3_tensor.vecContract x =
      ![2 * x 0 ^ 3 + x 0 ^ 2 * x 1, 4 * x 0 * x 1 ^ 2 + 2 * x 1 ^ 3] := by
  ext i
  rw [CubicTensor.vecContract_apply_of_pos (by omega), sum_fin4_fin2, erase_zero_fin4]
  fin_cases i <;>
  · simp [ex_3_3_tensor]
    ring

/-- Example 3.3 is a column adequate tensor. -/
theorem ex_3_3_isColumnAdequate : ex_3_3_tensor.IsColumnAdequate := by
  intro x hx
  rw [vecContract_ex_3_3_tensor] at hx ⊢
  have h0 : x 0 ^ 3 * (2 * x 0 + x 1) ≤ 0 := by
    have h0' : x 0 * (2 * x 0 ^ 3 + x 0 ^ 2 * x 1) ≤ 0 := by simpa using hx 0
    linarith
  have h1 : 2 * x 1 ^ 3 * (2 * x 0 + x 1) ≤ 0 := by
    have h1' : x 1 * (4 * x 0 * x 1 ^ 2 + 2 * x 1 ^ 3) ≤ 0 := by simpa using hx 1
    linarith
  have hlin : 2 * x 0 + x 1 = 0 := by
    rcases lt_trichotomy (2 * x 0 + x 1) 0 with hlt | heq | hgt
    · have hx0 : 0 ≤ x 0 := by
        by_contra hx0neg
        push Not at hx0neg
        have hp : 0 < x 0 ^ 3 * (2 * x 0 + x 1) :=
          mul_pos_of_neg_of_neg (Odd.pow_neg (by decide) hx0neg) hlt
        linarith
      have hx1 : 0 ≤ x 1 := by
        by_contra hx1neg
        push Not at hx1neg
        have hp : 0 < 2 * x 1 ^ 3 * (2 * x 0 + x 1) :=
          mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg zero_lt_two
            (Odd.pow_neg (by decide) hx1neg)) hlt
        linarith
      linarith
    · exact heq
    · have hx0 : x 0 ≤ 0 := by
        by_contra hx0pos
        push Not at hx0pos
        have hp : 0 < x 0 ^ 3 * (2 * x 0 + x 1) := mul_pos (pow_pos hx0pos 3) hgt
        linarith
      have hx1 : x 1 ≤ 0 := by
        by_contra hx1pos
        push Not at hx1pos
        have hp : 0 < 2 * x 1 ^ 3 * (2 * x 0 + x 1) :=
          mul_pos (mul_pos zero_lt_two (pow_pos hx1pos 3)) hgt
        linarith
      linarith
  have hvec0 : 2 * x 0 ^ 3 + x 0 ^ 2 * x 1 = x 0 ^ 2 * (2 * x 0 + x 1) := by ring
  have hvec1 : 4 * x 0 * x 1 ^ 2 + 2 * x 1 ^ 3 = 2 * x 1 ^ 2 * (2 * x 0 + x 1) := by ring
  ext i
  fin_cases i
  · simp [hvec0, hlin]
  · simp [hvec1, hlin]

/-- Example 3.3 is not positive semidefinite, witnessed by `x = (-1, 1)ᵀ`. -/
theorem ex_3_3_not_isPosSemidef : ¬ ex_3_3_tensor.IsPosSemidef := by
  intro hpsd
  have hneg := hpsd ![-1, 1]
  rw [← CubicTensor.dotProduct_vecContract (by omega), vecContract_ex_3_3_tensor] at hneg
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hneg
  norm_num at hneg

/-- **Example 3.4**: the order-`3`, dimension-`2` tensor with `a_{011} = -1` and `0` elsewhere. -/
def ex_3_4_tensor : CubicTensor 3 2 ℝ :=
  fun idx ↦ if idx 0 = 0 ∧ idx 1 = 1 ∧ idx 2 = 1 then -1 else 0

/-- Example 3.4 is a `Z`-tensor. -/
theorem ex_3_4_isZTensor : ex_3_4_tensor.IsZTensor := by
  intro idx _
  simp only [ex_3_4_tensor]
  split_ifs <;> norm_num

/-- Contraction formula `𝒜 x² = (-x₁², 0)ᵀ` for Example 3.4. -/
theorem vecContract_ex_3_4_tensor (x : Fin 2 → ℝ) :
    ex_3_4_tensor.vecContract x = ![-(x 1 ^ 2), 0] := by
  ext i
  rw [CubicTensor.vecContract_apply_of_pos (by omega), sum_fin3_fin2, erase_zero_fin3]
  fin_cases i
  · simp [ex_3_4_tensor]
    ring
  · simp [ex_3_4_tensor]

/-- Example 3.4 is not column competent, witnessed by `x = (0, 5)ᵀ`. -/
theorem ex_3_4_not_isColumnCompetent : ¬ ex_3_4_tensor.IsColumnCompetent := by
  intro hcomp
  have hx : ∀ i : Fin 2, (![0, 5] : Fin 2 → ℝ) i * ex_3_4_tensor.vecContract ![0, 5] i = 0 := by
    intro i
    rw [vecContract_ex_3_4_tensor]
    fin_cases i <;> norm_num
  have hzero := congrFun (hcomp ![0, 5] hx) 0
  rw [vecContract_ex_3_4_tensor] at hzero
  norm_num at hzero

/-- **Example 3.5**: the order-`4`, dimension-`2` tensor with `a_{0000} = -1`, `a_{0101} = -2`,
`a_{1100} = 4`, `a_{1010} = -2`, `a_{1001} = -2`, and `0` elsewhere. -/
def ex_3_5_tensor : CubicTensor 4 2 ℝ :=
  fun idx ↦
    if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 0 then -1
    else if idx 0 = 0 ∧ idx 1 = 1 ∧ idx 2 = 0 ∧ idx 3 = 1 then -2
    else if idx 0 = 1 ∧ idx 1 = 1 ∧ idx 2 = 0 ∧ idx 3 = 0 then 4
    else if idx 0 = 1 ∧ idx 1 = 0 ∧ idx 2 = 1 ∧ idx 3 = 0 then -2
    else if idx 0 = 1 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 1 then -2
    else 0

/-- Contraction formula `𝒜 x³ = (-x₀ (x₀² + 2 x₁²), 0)ᵀ` for Example 3.5. -/
theorem vecContract_ex_3_5_tensor (x : Fin 2 → ℝ) :
    ex_3_5_tensor.vecContract x = ![-(x 0 * (x 0 ^ 2 + 2 * x 1 ^ 2)), 0] := by
  ext i
  rw [CubicTensor.vecContract_apply_of_pos (by omega), sum_fin4_fin2, erase_zero_fin4]
  fin_cases i <;>
  · simp [ex_3_5_tensor]
    ring

/-- Example 3.5 is a column competent tensor. -/
theorem ex_3_5_isColumnCompetent : ex_3_5_tensor.IsColumnCompetent := by
  intro x hx
  rw [vecContract_ex_3_5_tensor] at hx ⊢
  have h0 : x 0 ^ 2 * (x 0 ^ 2 + 2 * x 1 ^ 2) = 0 := by
    have h0' : x 0 * -(x 0 * (x 0 ^ 2 + 2 * x 1 ^ 2)) = 0 := by simpa using hx 0
    linarith
  have hx0 : x 0 = 0 := by
    rcases mul_eq_zero.mp h0 with hsq | hsum
    · exact eq_zero_of_pow_eq_zero hsq
    · have hle : x 0 ^ 2 ≤ 0 := by linarith [sq_nonneg (x 1)]
      exact eq_zero_of_pow_eq_zero (le_antisymm hle (sq_nonneg (x 0)))
  ext i
  fin_cases i <;> simp [hx0]

/-- Example 3.5 is not nondegenerate, witnessed by `x = (0, 1)ᵀ`. -/
theorem ex_3_5_not_isNondegenerate : ¬ ex_3_5_tensor.IsNondegenerate := by
  intro hnd
  have hx : ∀ i : Fin 2, (![0, 1] : Fin 2 → ℝ) i * ex_3_5_tensor.vecContract ![0, 1] i = 0 := by
    intro i
    rw [vecContract_ex_3_5_tensor]
    fin_cases i <;> norm_num
  have hzero := congrFun (hnd ![0, 1] hx) 1
  norm_num at hzero

/-! ### Section 2: Intended-Domain Joint Non-Vacuity Witnesses -/

/-- A non-symmetric, non-diagonal, even-order (`m = 4, n = 2`) row-diagonal nondegenerate tensor
with `a_{0000} = 2`, `a_{0111} = 1`, `a_{1000} = 1`, `a_{1111} = 3`, and `0` elsewhere. -/
def nondegEvenRowDiagTensor : CubicTensor 4 2 ℝ :=
  fun idx ↦
    if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 0 then 2
    else if idx 0 = 0 ∧ idx 1 = 1 ∧ idx 2 = 1 ∧ idx 3 = 1 then 1
    else if idx 0 = 1 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 0 then 1
    else if idx 0 = 1 ∧ idx 1 = 1 ∧ idx 2 = 1 ∧ idx 3 = 1 then 3
    else 0

/-- `nondegEvenRowDiagTensor` is row diagonal. -/
theorem nondegEvenRowDiagTensor_isRowDiagonal : nondegEvenRowDiagTensor.IsRowDiagonal := by
  rw [CubicTensor.isRowDiagonal_iff]
  rintro idx ⟨j, k, hj, hk, hjk⟩
  simp only [nondegEvenRowDiagTensor]
  split_ifs <;> fin_cases j <;> fin_cases k <;> simp_all

/-- `nondegEvenRowDiagTensor` is not symmetric. -/
theorem nondegEvenRowDiagTensor_not_isSymmetric : ¬ nondegEvenRowDiagTensor.IsSymmetric := by
  intro hsym
  have h := hsym (Equiv.swap 0 1) ![0, 1, 1, 1]
  have h1 : nondegEvenRowDiagTensor ![0, 1, 1, 1] = 1 := by simp [nondegEvenRowDiagTensor]
  have hswap : (![0, 1, 1, 1] : Fin 4 → Fin 2) ∘ Equiv.swap 0 1 = ![1, 0, 1, 1] :=
    funext fun k ↦ by fin_cases k <;> decide
  have h2 : nondegEvenRowDiagTensor ![1, 0, 1, 1] = 0 := by simp [nondegEvenRowDiagTensor]
  rw [h1, hswap, h2] at h
  norm_num at h

/-- `nondegEvenRowDiagTensor` is not diagonal. -/
theorem nondegEvenRowDiagTensor_not_isDiagonal : ¬ nondegEvenRowDiagTensor.IsDiagonal := by
  intro hdiag
  have h := hdiag ![0, 1, 1, 1] ⟨0, 1, by decide⟩
  simp [nondegEvenRowDiagTensor] at h

/-- The majorization matrix of `nondegEvenRowDiagTensor` is `![![2, 1], ![1, 3]]`. -/
theorem nondegEvenRowDiagTensor_majorizationMatrix :
    nondegEvenRowDiagTensor.majorizationMatrix = Matrix.of ![![2, 1], ![1, 3]] := by
  ext i j
  rw [CubicTensor.majorizationMatrix_apply_ite]
  fin_cases i <;> fin_cases j <;> simp [nondegEvenRowDiagTensor]

/-- Vector contraction formula for `nondegEvenRowDiagTensor`. -/
theorem vecContract_nondegEvenRowDiagTensor (x : Fin 2 → ℝ) :
    nondegEvenRowDiagTensor.vecContract x =
      ![2 * x 0 ^ 3 + x 1 ^ 3, x 0 ^ 3 + 3 * x 1 ^ 3] := by
  rw [nondegEvenRowDiagTensor_isRowDiagonal.vecContract_eq (by omega),
    nondegEvenRowDiagTensor_majorizationMatrix]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `nondegEvenRowDiagTensor` is nondegenerate. -/
theorem nondegEvenRowDiagTensor_isNondegenerate : nondegEvenRowDiagTensor.IsNondegenerate := by
  intro x hx
  rw [vecContract_nondegEvenRowDiagTensor] at hx
  have h0 : x 0 * (2 * x 0 ^ 3 + x 1 ^ 3) = 0 := by simpa using hx 0
  have h1 : x 1 * (x 0 ^ 3 + 3 * x 1 ^ 3) = 0 := by simpa using hx 1
  have hsum : 2 * x 0 ^ 4 + x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3 + 3 * x 1 ^ 4 = 0 := by
    linear_combination h0 + h1
  have hsq : 2 * x 0 ^ 4 + x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3 + 3 * x 1 ^ 4 =
      (x 0 ^ 2 + (1 / 2 : ℝ) * x 0 * x 1) ^ 2 +
        ((1 / 2 : ℝ) * x 0 * x 1 + x 1 ^ 2) ^ 2 +
        (x 0 ^ 2 - (1 / 4 : ℝ) * x 1 ^ 2) ^ 2 +
        (31 / 16 : ℝ) * x 1 ^ 4 := by ring
  have hx1 : x 1 = 0 := by
    by_contra hx1ne
    have h1pow : 0 < (31 / 16 : ℝ) * x 1 ^ 4 := by positivity
    have h2pow : 0 ≤ (x 0 ^ 2 + (1 / 2 : ℝ) * x 0 * x 1) ^ 2 +
        ((1 / 2 : ℝ) * x 0 * x 1 + x 1 ^ 2) ^ 2 +
        (x 0 ^ 2 - (1 / 4 : ℝ) * x 1 ^ 2) ^ 2 := by positivity
    linarith
  have hx0 : x 0 = 0 := by
    rw [hx1] at hsum
    have hx04 : x 0 ^ 4 = 0 := by linarith
    exact eq_zero_of_pow_eq_zero hx04
  ext i
  fin_cases i <;> simp [hx0, hx1]

/-- `nondegEvenRowDiagTensor` is column competent. -/
theorem nondegEvenRowDiagTensor_isColumnCompetent : nondegEvenRowDiagTensor.IsColumnCompetent :=
  thm_3_6_isColumnCompetent_of_isNondegenerate (by omega) nondegEvenRowDiagTensor_isNondegenerate

/-- `nondegEvenRowDiagTensor` is column adequate. -/
theorem nondegEvenRowDiagTensor_isColumnAdequate : nondegEvenRowDiagTensor.IsColumnAdequate := by
  refine thm_3_4_isColumnAdequate_of_isPosSemidef (by omega)
    nondegEvenRowDiagTensor_isColumnCompetent fun x ↦ ?_
  rw [← CubicTensor.dotProduct_vecContract (by omega), vecContract_nondegEvenRowDiagTensor]
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : x 0 * (2 * x 0 ^ 3 + x 1 ^ 3) + x 1 * (x 0 ^ 3 + 3 * x 1 ^ 3) =
      (x 0 ^ 2 + (1 / 2 : ℝ) * x 0 * x 1) ^ 2 +
        ((1 / 2 : ℝ) * x 0 * x 1 + x 1 ^ 2) ^ 2 +
        (x 0 ^ 2 - (1 / 4 : ℝ) * x 1 ^ 2) ^ 2 +
        (31 / 16 : ℝ) * x 1 ^ 4 := by ring
  rw [hsq]
  positivity

/-- `nondegEvenRowDiagTensor` is an `R₀`-tensor. -/
theorem nondegEvenRowDiagTensor_isR0Tensor : nondegEvenRowDiagTensor.IsR0Tensor :=
  prop_3_4_isR0Tensor_of_isNondegenerate nondegEvenRowDiagTensor_isNondegenerate

/-- The off-diagonal auxiliary block of `nondegEvenRowDiagTensor` is zero. -/
theorem nondegEvenRowDiagTensor_auxBlock_eq_zero :
    auxOffDiagBlock (by omega : 2 ≤ 4) nondegEvenRowDiagTensor = 0 :=
  auxOffDiagBlock_eq_zero_of_isRowDiagonal (by omega) nondegEvenRowDiagTensor_isRowDiagonal

/-- The auxiliary matrix of `nondegEvenRowDiagTensor` is column competent. -/
theorem nondegEvenRowDiagTensor_auxMatrix_isColumnCompetent :
    (auxMatrix (by omega : 2 ≤ 4) (by omega : 1 ≤ 2) nondegEvenRowDiagTensor).IsColumnCompetent :=
  ((thm_3_12_even_auxBlockZero_tfae (by omega : 2 ≤ 4) (by omega : 1 ≤ 2) ⟨2, rfl⟩
    nondegEvenRowDiagTensor_auxBlock_eq_zero).out 3 2).mp
    nondegEvenRowDiagTensor_isColumnCompetent

/-- `x = (1, 1)ᵀ` solves `TCP((-3, -4)ᵀ, nondegEvenRowDiagTensor)` with `ω = 0`. -/
theorem nondegEvenRowDiagTensor_tcpSolution :
    (![1, 1] : Fin 2 → ℝ) ∈ nondegEvenRowDiagTensor.tcpSolutionSet ![-3, -4] := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
  · simp only [Pi.add_apply]
    rw [vecContract_nondegEvenRowDiagTensor]
    fin_cases i <;> norm_num

/-- `ω = 0` is locally `ω`-unique for `TCP((-3, -4)ᵀ, nondegEvenRowDiagTensor)`. -/
theorem nondegEvenRowDiagTensor_isLocallyOmegaUnique :
    nondegEvenRowDiagTensor.IsLocallyOmegaUnique ![-3, -4] 0 := by
  refine cor_3_4_locallyOmegaUnique_of_even_auxBlockZero (by omega : 2 ≤ 4) (by omega : 1 ≤ 2)
    ⟨2, rfl⟩ nondegEvenRowDiagTensor_isColumnCompetent
    nondegEvenRowDiagTensor_auxBlock_eq_zero ![-3, -4] 0 ?_
  refine ⟨![1, 1], nondegEvenRowDiagTensor_tcpSolution, ?_⟩
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  rw [vecContract_nondegEvenRowDiagTensor]
  fin_cases i <;> norm_num

/-- A non-row-diagonal, even-order (`m = 4, n = 2`) nondegenerate tensor with vanishing
off-diagonal auxiliary block `B = 0`, obtained by perturbing `nondegEvenRowDiagTensor` by
`a_{0001} = 1` and `a_{0010} = -1`. -/
def nonRowDiagAuxZeroTensor : CubicTensor 4 2 ℝ :=
  fun idx ↦
    nondegEvenRowDiagTensor idx +
      (if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 1 then 1
      else if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 1 ∧ idx 3 = 0 then -1
      else 0)

/-- `nonRowDiagAuxZeroTensor` is not row diagonal (`a_{0001} = 1 ≠ 0`). -/
theorem nonRowDiagAuxZeroTensor_not_isRowDiagonal : ¬ nonRowDiagAuxZeroTensor.IsRowDiagonal := by
  intro hrow
  have h := hrow ![0, 0, 0, 1] ⟨1, 3, by decide, by decide, by decide⟩
  simp [nonRowDiagAuxZeroTensor, nondegEvenRowDiagTensor] at h

/-- The majorization matrix of `nonRowDiagAuxZeroTensor` agrees with `nondegEvenRowDiagTensor`. -/
theorem nonRowDiagAuxZeroTensor_majorizationMatrix :
    nonRowDiagAuxZeroTensor.majorizationMatrix = nondegEvenRowDiagTensor.majorizationMatrix := by
  ext i j
  rw [CubicTensor.majorizationMatrix_apply_ite, CubicTensor.majorizationMatrix_apply_ite]
  fin_cases i <;> fin_cases j <;> simp [nonRowDiagAuxZeroTensor]

/-- The off-diagonal auxiliary block `B` of `nonRowDiagAuxZeroTensor` vanishes identically. -/
theorem nonRowDiagAuxZeroTensor_auxBlock_eq_zero :
    auxOffDiagBlock (by omega : 2 ≤ 4) nonRowDiagAuxZeroTensor = 0 := by
  let perturb : (Fin 4 → Fin 2) → ℝ := fun idx ↦
    if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 1 then 1
    else if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 1 ∧ idx 3 = 0 then -1
    else 0
  have htail : tailSym (![0, 0, 0, 1] : Fin 4 → Fin 2) =
      tailSym (![0, 0, 1, 0] : Fin 4 → Fin 2) := by
    apply Subtype.ext
    rw [Sym.val_eq_coe, Sym.val_eq_coe, coe_tailSym, coe_tailSym]
    decide
  have hpert_zero : ∀ idx : Fin 4 → Fin 2,
      idx ≠ ![0, 0, 0, 1] → idx ≠ ![0, 0, 1, 0] → perturb idx = 0 := by
    intro idx h1 h2
    simp only [perturb]
    split_ifs with c1 c2
    · exact absurd (funext fun k ↦ by fin_cases k <;> simp [c1]) h1
    · exact absurd (funext fun k ↦ by fin_cases k <;> simp [c2]) h2
    · rfl
  ext i s
  rw [auxOffDiagBlock_apply, auxTopSum_def]
  have hsplit : (∑ idx : Fin 4 → Fin 2,
        if idx ⟨0, by omega⟩ = i ∧ tailSym idx = s.1 then nonRowDiagAuxZeroTensor idx else 0) =
      (∑ idx : Fin 4 → Fin 2,
        if idx ⟨0, by omega⟩ = i ∧ tailSym idx = s.1 then nondegEvenRowDiagTensor idx else 0) +
      (∑ idx : Fin 4 → Fin 2,
        if idx ⟨0, by omega⟩ = i ∧ tailSym idx = s.1 then perturb idx else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    split_ifs <;> simp [nonRowDiagAuxZeroTensor, perturb]
  rw [hsplit]
  have h1 : (∑ idx : Fin 4 → Fin 2,
      if idx ⟨0, by omega⟩ = i ∧ tailSym idx = s.1 then nondegEvenRowDiagTensor idx else 0) =
      0 := by
    simpa [auxOffDiagBlock_apply, auxTopSum_def] using
      congrFun (congrFun nondegEvenRowDiagTensor_auxBlock_eq_zero i) s
  have h2 : (∑ idx : Fin 4 → Fin 2,
      if idx ⟨0, by omega⟩ = i ∧ tailSym idx = s.1 then perturb idx else 0) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({![0, 0, 0, 1], ![0, 0, 1, 0]} :
        Finset (Fin 4 → Fin 2))) (fun idx _ hnot ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [hpert_zero idx hnot.1 hnot.2])]
    rw [Finset.sum_pair (by decide : (![0, 0, 0, 1] : Fin 4 → Fin 2) ≠ ![0, 0, 1, 0])]
    have hp1 : perturb ![0, 0, 0, 1] = 1 := by simp [perturb]
    have hp2 : perturb ![0, 0, 1, 0] = -1 := by simp [perturb]
    have h0a : (![0, 0, 0, 1] : Fin 4 → Fin 2) ⟨0, by omega⟩ = 0 := rfl
    have h0b : (![0, 0, 1, 0] : Fin 4 → Fin 2) ⟨0, by omega⟩ = 0 := rfl
    simp only [hp1, hp2, h0a, h0b, htail]
    split_ifs <;> ring
  rw [h1, h2, add_zero]
  rfl

/-- `nonRowDiagAuxZeroTensor` induces the same vector contraction as `nondegEvenRowDiagTensor`. -/
theorem vecContract_nonRowDiagAuxZeroTensor (x : Fin 2 → ℝ) :
    nonRowDiagAuxZeroTensor.vecContract x = nondegEvenRowDiagTensor.vecContract x := by
  ext i
  rw [← auxMatrix_mulVec_monomialVec_inl (by omega : 2 ≤ 4) (by omega : 1 ≤ 2)
      nonRowDiagAuxZeroTensor x i,
    auxMatrix_mulVec_apply_inl, nonRowDiagAuxZeroTensor_majorizationMatrix,
    nonRowDiagAuxZeroTensor_auxBlock_eq_zero, Matrix.zero_mulVec, Pi.zero_apply, add_zero,
    nondegEvenRowDiagTensor_isRowDiagonal.vecContract_eq (by omega)]
  simp [monomialVec_inl]

/-- `nonRowDiagAuxZeroTensor` is column competent. -/
theorem nonRowDiagAuxZeroTensor_isColumnCompetent :
    nonRowDiagAuxZeroTensor.IsColumnCompetent := by
  intro x hx
  have hx' : ∀ i, x i * nondegEvenRowDiagTensor.vecContract x i = 0 := fun i ↦ by
    rw [← vecContract_nonRowDiagAuxZeroTensor]
    exact hx i
  rw [vecContract_nonRowDiagAuxZeroTensor]
  exact nondegEvenRowDiagTensor_isColumnCompetent x hx'

/-- The auxiliary matrix of `nonRowDiagAuxZeroTensor` is column competent. -/
theorem nonRowDiagAuxZeroTensor_auxMatrix_isColumnCompetent :
    (auxMatrix (by omega : 2 ≤ 4) (by omega : 1 ≤ 2)
      nonRowDiagAuxZeroTensor).IsColumnCompetent :=
  ((thm_3_12_even_auxBlockZero_tfae (by omega : 2 ≤ 4) (by omega : 1 ≤ 2) ⟨2, rfl⟩
    nonRowDiagAuxZeroTensor_auxBlock_eq_zero).out 3 2).mp
    nonRowDiagAuxZeroTensor_isColumnCompetent

/-- `ω = 0` is locally `ω`-unique for `TCP((-3, -4)ᵀ, nonRowDiagAuxZeroTensor)`. -/
theorem nonRowDiagAuxZeroTensor_isLocallyOmegaUnique :
    nonRowDiagAuxZeroTensor.IsLocallyOmegaUnique ![-3, -4] 0 := by
  refine cor_3_4_locallyOmegaUnique_of_even_auxBlockZero (by omega : 2 ≤ 4) (by omega : 1 ≤ 2)
    ⟨2, rfl⟩ nonRowDiagAuxZeroTensor_isColumnCompetent
    nonRowDiagAuxZeroTensor_auxBlock_eq_zero ![-3, -4] 0 ?_
  refine ⟨![1, 1], ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · simp only [Pi.add_apply, vecContract_nonRowDiagAuxZeroTensor,
      vecContract_nondegEvenRowDiagTensor]
    fin_cases i <;> norm_num
  · simp only [Pi.add_apply, vecContract_nonRowDiagAuxZeroTensor,
      vecContract_nondegEvenRowDiagTensor]
    fin_cases i <;> norm_num
  · ext i
    simp only [Pi.add_apply, Pi.zero_apply, vecContract_nonRowDiagAuxZeroTensor,
      vecContract_nondegEvenRowDiagTensor]
    fin_cases i <;> norm_num

/-! ### Section 3: Source Discrepancy Counterexamples and Repaired Theorems -/

/-! #### Erratum 1: Proposition 3.1 (`Competent-1.tex:542-551`) -/

/-- **Erratum 1a (Free-variable quantifier disproof for Proposition 3.1)**:
For `ex_3_4_tensor ∈ T_{3,2}`, the tensor is a `Z`-tensor and `x = (0, 0)ᵀ` satisfies
`x_i (𝒜 x²)ᵢ = 0`, `𝒜 |x|² ≥ 0`, and `𝒜 x² ≤ 0`, yet `𝒜` is not column competent. -/
theorem prop_3_1_free_x_counterexample :
    ex_3_4_tensor.IsZTensor ∧
      (∀ i : Fin 2, (0 : Fin 2 → ℝ) i * ex_3_4_tensor.vecContract 0 i = 0) ∧
      (∀ i : Fin 2, 0 ≤ ex_3_4_tensor.vecContract (absVec 0) i) ∧
      (∀ i : Fin 2, ex_3_4_tensor.vecContract 0 i ≤ 0) ∧
      ¬ ex_3_4_tensor.IsColumnCompetent := by
  refine ⟨ex_3_4_isZTensor, fun i ↦ by simp, fun i ↦ ?_, fun i ↦ ?_,
    ex_3_4_not_isColumnCompetent⟩
  · rw [vecContract_ex_3_4_tensor]
    fin_cases i <;> simp
  · rw [vecContract_ex_3_4_tensor]
    fin_cases i <;> norm_num

/-- **Erratum 1b (Proof-step inequality disproof for Proposition 3.1 in even order)**:
For `𝒜 = ℐ₂ ∈ T_{2,2}`, `𝒜` is a `Z`-tensor and `x = (-1, 0)ᵀ` satisfies `𝒜 |x| ≥ 0` and
`𝒜 x ≤ 0`, yet `(𝒜 x)₀ = -1 < 1 = (𝒜 |x|)₀`, refuting `𝒜 x^{m-1} ≥ 𝒜 |x|^{m-1}` for even
`m`. -/
theorem prop_3_1_even_ineq_counterexample :
    (CubicTensor.identity 2 2 : CubicTensor 2 2 ℝ).IsZTensor ∧
      (∀ i : Fin 2, 0 ≤ (CubicTensor.identity 2 2).vecContract (absVec ![-1, 0]) i) ∧
      (∀ i : Fin 2, (CubicTensor.identity 2 2).vecContract ![-1, 0] i ≤ 0) ∧
      ¬ ((CubicTensor.identity 2 2).vecContract (absVec ![-1, 0]) 0 ≤
        (CubicTensor.identity 2 2).vecContract ![-1, 0] 0) := by
  have hidZ : (CubicTensor.identity 2 2 : CubicTensor 2 2 ℝ).IsZTensor := by
    intro idx ⟨j, k, hjk⟩
    rw [CubicTensor.identity_apply_of_ne hjk]
  refine ⟨hidZ, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [CubicTensor.vecContract_identity (by omega)]
    fin_cases i <;> simp
  · rw [CubicTensor.vecContract_identity (by omega)]
    fin_cases i <;> norm_num
  · rw [CubicTensor.vecContract_identity (by omega), CubicTensor.vecContract_identity (by omega)]
    simp

/-- **Erratum 1 (Repaired Proposition 3.1, pointwise form)**:
If `2 ≤ m`, `𝒜 ∈ T_{m,n}` is a `Z`-tensor, and `x ∈ ℝⁿ` satisfies `x_i (𝒜 x^{m-1})ᵢ = 0` for all
`i`, `𝒜 |x|^{m-1} ≥ 0`, and `𝒜 x^{m-1} ≤ 0`, then `𝒜 x^{m-1} = 0`. -/
theorem prop_3_1_repaired_pointwise {m n : ℕ} (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hZ : A.IsZTensor) {x : Fin n → ℝ} (hmul : ∀ i, x i * A.vecContract x i = 0)
    (habs : ∀ i, 0 ≤ A.vecContract (absVec x) i) (hle : ∀ i, A.vecContract x i ≤ 0) :
    A.vecContract x = 0 := by
  have hm0 : 0 < m := Nat.zero_lt_two.trans_le hm
  let k₀ : Fin m := ⟨0, hm0⟩
  let k₁ : Fin m := ⟨1, hm⟩
  have hk10 : k₁ ≠ k₀ := Fin.ne_of_val_ne Nat.one_ne_zero
  ext i
  rcases eq_or_ne (x i) 0 with hxi | hxi
  · have hge : A.vecContract (absVec x) i ≤ A.vecContract x i := by
      rw [CubicTensor.vecContract_apply_of_pos hm0, CubicTensor.vecContract_apply_of_pos hm0]
      refine Finset.sum_le_sum fun idx _ ↦ ?_
      split_ifs with h0
      · by_cases hconst : idx = fun _ ↦ i
        · have hprod0 : ∏ k ∈ Finset.univ.erase k₀, x (idx k) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk10, Finset.mem_univ k₁⟩)
              (by simp [hconst, hxi])
          have hprodAbs0 : ∏ k ∈ Finset.univ.erase k₀, absVec x (idx k) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk10, Finset.mem_univ k₁⟩)
              (by simp [hconst, hxi])
          change A idx * ∏ k ∈ Finset.univ.erase k₀, absVec x (idx k) ≤
            A idx * ∏ k ∈ Finset.univ.erase k₀, x (idx k)
          rw [hprod0, hprodAbs0]
        · have hAidx : A idx ≤ 0 := by
            apply hZ idx
            by_contra hall
            push Not at hall
            exact hconst (funext fun k ↦ (hall k k₀).trans h0)
          have hprod :
              ∏ k ∈ Finset.univ.erase k₀, x (idx k) ≤
                ∏ k ∈ Finset.univ.erase k₀, absVec x (idx k) := by
            simpa [Finset.abs_prod] using
              le_abs_self (∏ k ∈ Finset.univ.erase k₀, x (idx k))
          exact mul_le_mul_of_nonpos_left hprod hAidx
      · exact le_rfl
    exact le_antisymm (hle i) ((habs i).trans hge)
  · exact (mul_eq_zero.mp (hmul i)).resolve_left hxi

/-- **Erratum 1 (Repaired Proposition 3.1, column competence form)**:
If `2 ≤ m`, `𝒜 ∈ T_{m,n}` is a `Z`-tensor, and every `x ∈ ℝⁿ` with `x_i (𝒜 x^{m-1})ᵢ = 0` for
all `i` satisfies `𝒜 |x|^{m-1} ≥ 0` and `𝒜 x^{m-1} ≤ 0`, then `𝒜` is column competent. -/
theorem prop_3_1_repaired_columnCompetent {m n : ℕ} (hm : 2 ≤ m) {A : CubicTensor m n ℝ}
    (hZ : A.IsZTensor)
    (hcond : ∀ x : Fin n → ℝ, (∀ i, x i * A.vecContract x i = 0) →
      (∀ i, 0 ≤ A.vecContract (absVec x) i) ∧ (∀ i, A.vecContract x i ≤ 0)) :
    A.IsColumnCompetent := fun x hx ↦
  prop_3_1_repaired_pointwise hm hZ hx (hcond x hx).1 (hcond x hx).2

/-! #### Erratum 2: Proposition 3.2 (`Competent-1.tex:573-585`) -/

/-- **Erratum 2 (Disproof of Proposition 3.2)**:
For `𝒜 = ℐ₂ ∈ T_{2,2}` and `x = (1, 0)ᵀ`, `𝒜` is column competent and a `P₀`-tensor,
`x ≠ 0` and `x ≥ 0`, yet `x ∉ SOL(0, 𝒜)` since `x₀ (𝒜 x)₀ = 1 ≠ 0`. -/
theorem prop_3_2_counterexample :
    (CubicTensor.identity 2 2 : CubicTensor 2 2 ℝ).IsColumnCompetent ∧
      (CubicTensor.identity 2 2 : CubicTensor 2 2 ℝ).IsP0Tensor ∧
      (![1, 0] : Fin 2 → ℝ) ≠ 0 ∧
      (∀ i : Fin 2, 0 ≤ (![1, 0] : Fin 2 → ℝ) i) ∧
      ¬ (CubicTensor.identity 2 2 : CubicTensor 2 2 ℝ).IsTCPSolution 0 ![1, 0] := by
  have hidRow : (CubicTensor.identity 2 2 : CubicTensor 2 2 ℝ).IsRowDiagonal := by
    rw [CubicTensor.isRowDiagonal_iff]
    rintro idx ⟨j, k, _, _, hjk⟩
    exact CubicTensor.identity_apply_of_ne hjk
  have hidComp : (CubicTensor.identity 2 2 : CubicTensor 2 2 ℝ).IsColumnCompetent := by
    refine hidRow.isColumnCompetent_of_majorizationMatrix (by omega) fun z hz ↦ ?_
    ext i
    have hi := hz i
    have hM : (CubicTensor.identity 2 2 : CubicTensor 2 2 ℝ).majorizationMatrix = 1 := by
      ext a b
      rw [CubicTensor.majorizationMatrix_apply_ite]
      fin_cases a <;> fin_cases b <;> simp [CubicTensor.identity_apply]
    rw [hM, Matrix.one_mulVec] at hi ⊢
    exact mul_self_eq_zero.mp hi
  have hidP0 : (CubicTensor.identity 2 2 : CubicTensor 2 2 ℝ).IsP0Tensor :=
    CubicTensor.isDiagDominant_identity.isP0Tensor ⟨1, rfl⟩ (by omega)
  refine ⟨hidComp, hidP0, fun h ↦ by simpa using congrFun h 0,
    fun i ↦ by fin_cases i <;> norm_num, fun hsol ↦ ?_⟩
  have hmul := hsol.mul_eq_zero 0
  have hvec : (CubicTensor.identity 2 2 : CubicTensor 2 2 ℝ).vecContract ![1, 0] 0 = 1 := by
    rw [CubicTensor.vecContract_identity (by omega)]
    simp
  simp only [Pi.add_apply, Pi.zero_apply, add_zero, hvec, Matrix.cons_val_zero, mul_one,
    one_ne_zero] at hmul

/-- **Erratum 2 (Repaired Proposition 3.2)**:
Adding the missing complementarity hypothesis `x_i (𝒜 x^{m-1})ᵢ = 0` for all `i` to `x ≥ 0` and
column competence of `𝒜` yields `x ∈ SOL(0, 𝒜)` and `𝒜 x^{m-1} = 0` (Proposition 3.3). -/
theorem prop_3_2_repaired {m n : ℕ} {A : CubicTensor m n ℝ} (hcomp : A.IsColumnCompetent)
    {x : Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hmul : ∀ i, x i * A.vecContract x i = 0) :
    A.IsTCPSolution 0 x ∧ A.vecContract x = 0 :=
  prop_3_3_tcpSolution_zero hcomp hx0 hmul

/-! #### Erratum 3: Example 3.6 (`Competent-1.tex:735-749`) -/

/-- The `3 × 3` matrix printed in Example 3.6 of the preprint, which has `1` rather than `2` in
the `(0, 2)` and `(1, 2)` positions. -/
def ex_3_6_printedMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 1], ![0, 1, 1], ![0, 0, 0]]

private lemma offDiagMonomial_three_two_eq (s : OffDiagMonomial 3 2) :
    s.1 = ⟨{0, 1}, rfl⟩ := by
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp s.1.2
  fin_cases a <;> fin_cases b
  · exact absurd (Subtype.ext hab : s.1 = Sym.replicate 2 0) (s.2 0)
  · exact Subtype.ext hab
  · exact Subtype.ext (hab.trans (Multiset.pair_comm 1 0))
  · exact absurd (Subtype.ext hab : s.1 = Sym.replicate 2 1) (s.2 1)

private instance instSubsingletonOffDiagMonomialThreeTwo : Subsingleton (OffDiagMonomial 3 2) :=
  ⟨fun s₁ s₂ ↦ Subtype.ext ((offDiagMonomial_three_two_eq s₁).trans
    (offDiagMonomial_three_two_eq s₂).symm)⟩

private lemma sym_ne_replicate_of_coe_ne {α : Type*} {n : ℕ} (s : Sym α n) (a : α)
    (h : s.1 ≠ Multiset.replicate n a) : s ≠ Sym.replicate n a :=
  fun hs ↦ h (congrArg Subtype.val hs)

private lemma tailSym_fin3_eq_iff (idx : Fin 3 → Fin 2) (s : OffDiagMonomial 3 2) :
    tailSym idx = s.1 ↔ idx 1 ::ₘ {idx 2} = s.1.1 :=
  Subtype.ext_iff

private lemma tailSym_fin4_eq_iff (idx : Fin 4 → Fin 2) (s : OffDiagMonomial 4 2) :
    tailSym idx = s.1 ↔ idx 1 ::ₘ idx 2 ::ₘ {idx 3} = s.1.1 :=
  Subtype.ext_iff

private def offDiag32Unique : OffDiagMonomial 3 2 :=
  ⟨⟨0 ::ₘ {1}, rfl⟩,
    @Fin.cases 1 (fun j ↦ (⟨0 ::ₘ {1}, rfl⟩ : Sym (Fin 2) 2) ≠ Sym.replicate (3 - 1) j)
      (sym_ne_replicate_of_coe_ne _ 0 (by decide))
      (@Fin.cases 0 (fun j ↦ (⟨0 ::ₘ {1}, rfl⟩ : Sym (Fin 2) 2) ≠ Sym.replicate (3 - 1) j.succ)
        (sym_ne_replicate_of_coe_ne _ 1 (by decide)) finZeroElim)⟩

/-- **Erratum 3 (Exact auxiliary matrix for Example 3.6)**:
For `ex_3_1_tensor ∈ T_{3,2}`, the true auxiliary matrix `Ā` has `(0, 2)` and `(1, 2)` entries
equal to `2` (matching `(𝒜 x²)ᵢ = 2 x₀ x₁ + x₁²`), not `1`. -/
theorem ex_3_6_auxMatrix_eq (hm : 2 ≤ 3 := by omega) (hn : 1 ≤ 2 := by omega)
    (hN : auxDim 3 2 = 3 := by decide) :
    Matrix.reindex (finCongr hN) (finCongr hN) (auxMatrix hm hn ex_3_1_tensor) =
      Matrix.of ![![0, 1, 2], ![0, 1, 2], ![0, 0, 0]] := by
  have h0 : auxIndexEquiv hm hn ((finCongr hN).symm ⟨0, by omega⟩) = Sum.inl 0 :=
    auxIndexEquiv_inl_nat hm hn 0 (by omega)
  have h1 : auxIndexEquiv hm hn ((finCongr hN).symm ⟨1, by omega⟩) = Sum.inl 1 :=
    auxIndexEquiv_inl_nat hm hn 1 (by omega)
  have h2 : auxIndexEquiv hm hn ((finCongr hN).symm ⟨2, by omega⟩) = Sum.inr offDiag32Unique :=
    auxIndexEquiv_inr_subsingleton hm hn offDiag32Unique hN
  have hM : ∀ i j : Fin 2, ex_3_1_tensor.majorizationMatrix i j = if j = 0 then 0 else 1 := by
    intro i j
    rw [CubicTensor.majorizationMatrix_apply_ite]
    fin_cases i <;> fin_cases j <;> simp [ex_3_1_tensor]
  have hB : ∀ i : Fin 2, auxOffDiagBlock hm ex_3_1_tensor i offDiag32Unique = 2 := by
    intro i
    rw [auxOffDiagBlock_apply, auxTopSum_def, sum_fin3_fin2]
    simp only [tailSym_fin3_eq_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have h000 : (0 ::ₘ {0} : Multiset (Fin 2)) ≠ offDiag32Unique.1.1 := by decide
    have h001 : (0 ::ₘ {1} : Multiset (Fin 2)) = offDiag32Unique.1.1 := by decide
    have h010 : (1 ::ₘ {0} : Multiset (Fin 2)) = offDiag32Unique.1.1 := by decide
    have h011 : (1 ::ₘ {1} : Multiset (Fin 2)) ≠ offDiag32Unique.1.1 := by decide
    fin_cases i <;>
    · simp only [h000, h001, h010, h011]
      norm_num [ex_3_1_tensor]
  ext a b
  rw [auxMatrix_def, auxMatrixBlock_def]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  fin_cases a <;> fin_cases b <;>
  · dsimp only
    simp only [h0, h1, h2, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, hM, hB]
    norm_num [Fin.ext_iff]

/-- The matrix printed in Example 3.6 fails the defining contraction identity `(Ā y)₀ = (𝒜 x²)₀`
at `x = (1, 1)ᵀ` (yielding `2 ≠ 3`). -/
theorem ex_3_6_printedMatrix_ne_vecContract (hN : auxDim 3 2 = 3 := by decide) :
    (ex_3_6_printedMatrix *ᵥ
        (monomialVec (by omega : 2 ≤ 3) (by omega : 1 ≤ 2) ![1, 1] ∘ (finCongr hN).symm)) 0 ≠
      ex_3_1_tensor.vecContract ![1, 1] 0 := by
  have hm : 2 ≤ 3 := by omega
  have hn : 1 ≤ 2 := by omega
  have hy0 : monomialVec hm hn ![1, 1] ((finCongr hN).symm 0) = 1 := by
    have hidx0 : (finCongr hN).symm 0 = (auxIndexEquiv hm hn).symm (Sum.inl 0) :=
      (auxIndexEquiv hm hn).eq_symm_apply.mpr (auxIndexEquiv_inl_nat hm hn 0 (by omega))
    rw [hidx0, monomialVec_inl]
    norm_num
  have hy1 : monomialVec hm hn ![1, 1] ((finCongr hN).symm 1) = 1 := by
    have hidx1 : (finCongr hN).symm 1 = (auxIndexEquiv hm hn).symm (Sum.inl 1) :=
      (auxIndexEquiv hm hn).eq_symm_apply.mpr (auxIndexEquiv_inl_nat hm hn 1 (by omega))
    rw [hidx1, monomialVec_inl]
    norm_num
  have hy2 : monomialVec hm hn ![1, 1] ((finCongr hN).symm 2) = 1 := by
    have hidx2 : (finCongr hN).symm 2 = (auxIndexEquiv hm hn).symm (Sum.inr offDiag32Unique) :=
      (auxIndexEquiv hm hn).eq_symm_apply.mpr
        (auxIndexEquiv_inr_subsingleton hm hn offDiag32Unique hN)
    rw [hidx2, monomialVec_inr, monomialProd_def]
    simp [offDiag32Unique]
  have hL : (ex_3_6_printedMatrix *ᵥ
      (monomialVec hm hn ![1, 1] ∘ (finCongr hN).symm)) 0 = 2 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Function.comp_apply, hy0, hy1, hy2,
      ex_3_6_printedMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    norm_num
  have hR : ex_3_1_tensor.vecContract ![1, 1] 0 = 3 := by
    rw [vecContract_ex_3_1_tensor]
    norm_num
  linarith

/-- The true auxiliary matrix of Example 3.1 is not column competent, witnessed by
`y = (0, 0, 1)ᵀ`. -/
theorem ex_3_6_auxMatrix_not_isColumnCompetent :
    ¬ (auxMatrix (by omega : 2 ≤ 3) (by omega : 1 ≤ 2) ex_3_1_tensor).IsColumnCompetent := by
  have hm : 2 ≤ 3 := by omega
  have hn : 1 ≤ 2 := by omega
  change ¬ (auxMatrix hm hn ex_3_1_tensor).IsColumnCompetent
  intro hcomp
  have hN : auxDim 3 2 = 3 := by decide
  let y : Fin (auxDim 3 2) → ℝ := (![0, 0, 1] : Fin 3 → ℝ) ∘ finCongr hN
  have hM : auxMatrix hm hn ex_3_1_tensor =
      Matrix.reindex (finCongr hN).symm (finCongr hN).symm
        (Matrix.of ![![0, 1, 2], ![0, 1, 2], ![0, 0, 0]]) := by
    rw [← ex_3_6_auxMatrix_eq hm hn hN]
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.symm_apply_apply]
  have hy : ∀ k : Fin (auxDim 3 2),
      y k * (auxMatrix hm hn ex_3_1_tensor *ᵥ y) k = 0 := by
    intro k
    obtain ⟨j, rfl⟩ := (finCongr hN).symm.surjective k
    rw [hM, reindex_mulVec]
    simp only [y, Function.comp_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    fin_cases j <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply]
      norm_num
  have hzero := congrFun (hcomp y hy) ((finCongr hN).symm 0)
  rw [hM, reindex_mulVec] at hzero
  simp only [y, Function.comp_apply, Equiv.symm_symm, Equiv.apply_symm_apply, Pi.zero_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hzero
  norm_num at hzero

/-- The printed matrix of Example 3.6 is also not column competent, witnessed by
`y = (0, 0, 1)ᵀ`. -/
theorem ex_3_6_printedMatrix_not_isColumnCompetent :
    ¬ ex_3_6_printedMatrix.IsColumnCompetent := by
  intro hcomp
  have hy : ∀ k : Fin 3,
      (![0, 0, 1] : Fin 3 → ℝ) k * (ex_3_6_printedMatrix *ᵥ ![0, 0, 1]) k = 0 := by
    intro k
    fin_cases k <;>
    · simp only [ex_3_6_printedMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      norm_num
  have hzero := congrFun (hcomp ![0, 0, 1] hy) 0
  simp only [ex_3_6_printedMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply] at hzero
  norm_num at hzero

/-! #### Erratum 4: Theorem 3.10 proof step and block dimension (`Competent-1.tex:779-816`) -/

/-- Counterexample tensor `𝒜 ∈ T_{4,2}` (`N = 4`, `N - n = 2`) with `a_{0001} = 1`,
`a_{0011} = -1`, and `0` elsewhere, showing that `B ≠ 0` and `¬ Ā.IsColumnCompetent` can hold
even when `Ā *ᵥ (0_n, e_{N-n}) = 0` for the all-ones off-diagonal test vector
`e_{N-n} = (1, 1)ᵀ`. -/
def thm_3_10_proof_step_tensor : CubicTensor 4 2 ℝ :=
  fun idx ↦
    if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 ∧ idx 3 = 1 then 1
    else if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 1 ∧ idx 3 = 1 then -1
    else 0

/-- Auxiliary matrix dimension of `thm_3_10_proof_step_tensor` (`N = 4`). -/
theorem thm_3_10_proof_step_auxDim : auxDim 4 2 = 4 := by
  decide

/-- The majorization matrix of `thm_3_10_proof_step_tensor` is `0`. -/
theorem thm_3_10_proof_step_majorizationMatrix :
    thm_3_10_proof_step_tensor.majorizationMatrix = 0 := by
  ext i j
  rw [CubicTensor.majorizationMatrix_apply_ite]
  fin_cases i <;> fin_cases j <;> simp [thm_3_10_proof_step_tensor]

private def offDiag42True : OffDiagMonomial 4 2 :=
  ⟨⟨0 ::ₘ 0 ::ₘ {1}, rfl⟩,
    @Fin.cases 1
      (fun j ↦ (⟨0 ::ₘ 0 ::ₘ {1}, rfl⟩ : Sym (Fin 2) 3) ≠ Sym.replicate (4 - 1) j)
      (sym_ne_replicate_of_coe_ne _ 0 (by decide))
      (@Fin.cases 0
        (fun j ↦ (⟨0 ::ₘ 0 ::ₘ {1}, rfl⟩ : Sym (Fin 2) 3) ≠ Sym.replicate (4 - 1) j.succ)
        (sym_ne_replicate_of_coe_ne _ 1 (by decide)) finZeroElim)⟩

private def offDiag42False : OffDiagMonomial 4 2 :=
  ⟨⟨0 ::ₘ 1 ::ₘ {1}, rfl⟩,
    @Fin.cases 1
      (fun j ↦ (⟨0 ::ₘ 1 ::ₘ {1}, rfl⟩ : Sym (Fin 2) 3) ≠ Sym.replicate (4 - 1) j)
      (sym_ne_replicate_of_coe_ne _ 0 (by decide))
      (@Fin.cases 0
        (fun j ↦ (⟨0 ::ₘ 1 ::ₘ {1}, rfl⟩ : Sym (Fin 2) 3) ≠ Sym.replicate (4 - 1) j.succ)
        (sym_ne_replicate_of_coe_ne _ 1 (by decide)) finZeroElim)⟩

private def offDiag42EquivBool : OffDiagMonomial 4 2 ≃ Bool where
  toFun s := decide ((0 : Fin 2) ∈ s.1.1 - {(0 : Fin 2), (1 : Fin 2)})
  invFun b := if b then offDiag42True else offDiag42False
  left_inv s := by
    obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.mp s.1.2
    have hcase : s.1.1 = {0, 0, 1} ∨ s.1.1 = {0, 1, 1} := by
      fin_cases a <;> fin_cases b <;> fin_cases c
      · exact absurd (Subtype.ext habc : s.1 = Sym.replicate 3 0) (s.2 0)
      · exact Or.inl habc
      · exact Or.inl (by rw [habc]; decide)
      · exact Or.inr habc
      · exact Or.inl (by rw [habc]; decide)
      · exact Or.inr (by rw [habc]; decide)
      · exact Or.inr (by rw [habc]; decide)
      · exact absurd (Subtype.ext habc : s.1 = Sym.replicate 3 1) (s.2 1)
    change (if decide ((0 : Fin 2) ∈ s.1.1 - {(0 : Fin 2), (1 : Fin 2)})
      then offDiag42True else offDiag42False) = s
    rcases hcase with h | h
    · have hmem : decide ((0 : Fin 2) ∈ s.1.1 - {(0 : Fin 2), (1 : Fin 2)}) = true := by
        rw [h]; decide
      rw [hmem]
      exact Subtype.ext (Subtype.ext (by rw [h]; decide))
    · have hmem : decide ((0 : Fin 2) ∈ s.1.1 - {(0 : Fin 2), (1 : Fin 2)}) = false := by
        rw [h]; decide
      rw [hmem]
      exact Subtype.ext (Subtype.ext (by rw [h]; decide))
  right_inv b := by
    cases b <;> decide

private lemma thm_3_10_proof_step_offDiag_apply (hm : 2 ≤ 4 := by omega) (i : Fin 2) (b : Bool) :
    auxOffDiagBlock hm thm_3_10_proof_step_tensor i (offDiag42EquivBool.symm b) =
      if i = 0 then (if b then 1 else -1) else 0 := by
  have hz : ∀ idx : Fin 4 → Fin 2, idx ≠ ![0, 0, 0, 1] → idx ≠ ![0, 0, 1, 1] →
      thm_3_10_proof_step_tensor idx = 0 := by
    intro idx h1 h2
    simp only [thm_3_10_proof_step_tensor]
    split_ifs with c1 c2
    · exact absurd (funext fun k ↦ by fin_cases k <;> simp [c1]) h1
    · exact absurd (funext fun k ↦ by fin_cases k <;> simp [c2]) h2
    · rfl
  have hne : (![0, 0, 0, 1] : Fin 4 → Fin 2) ≠ ![0, 0, 1, 1] := by decide
  have hv1 : thm_3_10_proof_step_tensor ![0, 0, 0, 1] = 1 := by
    simp [thm_3_10_proof_step_tensor]
  have hv2 : thm_3_10_proof_step_tensor ![0, 0, 1, 1] = -1 := by
    simp [thm_3_10_proof_step_tensor]
  have hT : offDiag42EquivBool.symm true = offDiag42True := rfl
  have hF : offDiag42EquivBool.symm false = offDiag42False := rfl
  have h1t : (0 ::ₘ 0 ::ₘ {1} : Multiset (Fin 2)) = offDiag42True.1.1 := by decide
  have h1f : (0 ::ₘ 0 ::ₘ {1} : Multiset (Fin 2)) ≠ offDiag42False.1.1 := by decide
  have h2t : (0 ::ₘ 1 ::ₘ {1} : Multiset (Fin 2)) ≠ offDiag42True.1.1 := by decide
  have h2f : (0 ::ₘ 1 ::ₘ {1} : Multiset (Fin 2)) = offDiag42False.1.1 := by decide
  rw [auxOffDiagBlock_apply, auxTopSum_def]
  rw [← Finset.sum_subset (Finset.subset_univ ({![0, 0, 0, 1], ![0, 0, 1, 1]} :
      Finset (Fin 4 → Fin 2))) (fun idx _ hnot ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp [hz idx hnot.1 hnot.2])]
  rw [Finset.sum_pair hne, hv1, hv2]
  cases b
  · rw [hF]
    simp only [tailSym_fin4_eq_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      h1f, h2f]
    fin_cases i <;> simp
  · rw [hT]
    simp only [tailSym_fin4_eq_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      h1t, h2t, ↓reduceIte]
    fin_cases i <;> simp

/-- The off-diagonal auxiliary block of `thm_3_10_proof_step_tensor` is nonzero. -/
theorem thm_3_10_proof_step_offDiag_ne_zero :
    auxOffDiagBlock (by omega : 2 ≤ 4) thm_3_10_proof_step_tensor ≠ 0 := by
  intro h0
  have hentry := congrFun (congrFun h0 0) (offDiag42EquivBool.symm true)
  rw [thm_3_10_proof_step_offDiag_apply] at hentry
  simp at hentry

/-- The auxiliary matrix of `thm_3_10_proof_step_tensor` is not column competent. -/
theorem thm_3_10_proof_step_auxMatrix_not_isColumnCompetent :
    ¬ (auxMatrix (by omega : 2 ≤ 4) (by omega : 1 ≤ 2)
      thm_3_10_proof_step_tensor).IsColumnCompetent := by
  rw [thm_3_10_auxMatrix_isColumnCompetent_iff (by omega : 2 ≤ 4) (by omega : 1 ≤ 2)
    thm_3_10_proof_step_tensor]
  exact fun ⟨_, hB⟩ ↦ thm_3_10_proof_step_offDiag_ne_zero hB

/-- On `thm_3_10_proof_step_tensor`, the all-ones off-diagonal test vector `y = (0_2, e_2)ᵀ`
used in the source proof of Theorem 3.10 satisfies `Ā *ᵥ y = 0` even though `B ≠ 0`. -/
theorem thm_3_10_proof_step_allOnes_mulVec_zero :
    (auxMatrix (by omega : 2 ≤ 4) (by omega : 1 ≤ 2) thm_3_10_proof_step_tensor) *ᵥ
      (Sum.elim (0 : Fin 2 → ℝ) (fun _ ↦ 1) ∘
        auxIndexEquiv (by omega : 2 ≤ 4) (by omega : 1 ≤ 2)) = 0 := by
  have hm : 2 ≤ 4 := by omega
  have hn : 1 ≤ 2 := by omega
  ext k
  obtain ⟨u, rfl⟩ := (auxIndexEquiv hm hn).symm.surjective k
  rcases u with i | s
  · rw [auxMatrix_mulVec_apply_inl, thm_3_10_proof_step_majorizationMatrix, Matrix.zero_mulVec,
      Pi.zero_apply, zero_add]
    simp only [Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inr, Matrix.mulVec,
      dotProduct, mul_one]
    rw [← Equiv.sum_comp offDiag42EquivBool.symm, Fintype.sum_bool]
    simp_rw [thm_3_10_proof_step_offDiag_apply]
    fin_cases i <;> norm_num
  · rw [auxMatrix_mulVec_apply_inr, Pi.zero_apply]

end

end Papers.arxiv_2204_03449
