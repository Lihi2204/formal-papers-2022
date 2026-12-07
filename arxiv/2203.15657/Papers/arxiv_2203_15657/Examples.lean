module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipak K. Bhunia, Cristina
   Fernández-Córdoba, Mercè Villanueva, "Construction and Linearity of Z_pZ_{p^2}-Linear
   Generalized Hadamard Codes", arXiv:2203.15657 (v1), https://arxiv.org/abs/2203.15657.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15657.Equivalence
public import Papers.arxiv_2203_15657.LinearityAndKernel
public import Papers.arxiv_2203_15657.PuncturedCodes

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Concrete Examples and Ternary Classification Table (`arXiv:2203.15657v1`)

This module formalizes all concrete worked examples and parameter tables in
`arXiv:2203.15657v1`:

1. **Generator matrices for $p = 3$**: explicit entries of $A_3^{1, 1}$,
   $A_3^{1, 2}$, and $A_3^{2, 1}$ (`example_A3_11`, `example_A3_12`, `example_A3_21`).
2. **Ternary GH code $H_3^{1, 1}$ and $9 \times 9$ GH matrix**: explicit
   matrix `ghMatrixH3_3`, verification that it is a normalized generalized Hadamard matrix
   $H(3, 3)$ generating $H_3^{1, 1}$ of type $(3, 2; 1, 1)$, length $9$, cardinality $27$, and
   minimum distance $6$ (`example_H3_11_ghMatrix`).
3. **Ternary GH codes $H_3^{1, 2}$ and $H_3^{2, 1}$ (Section 3, p. 6)**: types $(9, 6; 1, 2)$ and
   $(9, 24; 2, 1)$, cardinalities $81$ and $243$, and minimum distances $18$ and $54$
   (`example_H3_12`, `example_H3_21`).
4. **Nine equivalent starting matrices for $p = 3$ (Section 4)**: characterization and cardinality
   $9$ of the set $S = \{(1 + 3x, 2 + 3y) : x, y \in \mathbb{Z}_3\} \subset \mathbb{Z}_9^2$,
   pairwise distinctness of the $9$ starting matrices $A_{3, a}^{1, 1}$, permutation equivalence
   of all $9$ resulting codes $H_{3, a}^{1, 1}$, invariance under permuting coordinates of $a$,
   refutation of the claim that $9$ distinct additive codes arise, and sharp classification into
   $3$ distinct additive codes (`example_section4_S`, `example_section4_S_genMatrices`,
   `not_pairwise_ne_ghAdditiveCodeWith_section4_S`, `example_section4_S_distinct_additiveCodes`).
5. **Non-linearity witness for $H_3^{1, 1}$ (Section 5)**: explicit sum
   $\Phi(0, 1, 2 \mid 1, 2) + \Phi(0, 2, 1 \mid 2, 4) =
   (0, 0, 0, 0, 0, 0, 1, 1, 1) \notin H_3^{1, 1}$
   (`example_H3_11_nonlinear_witness`).
6. **Rank, kernel dimension, and Table 1 comparison (Section 6, Table 1)**:
   exact parameters $(r, k) = (4, 2)$ for $H_3^{1, 1}$ (`example_H3_11_rank_and_kernelDim`),
   construction of the $(0, 3; 1, 1)$ $\mathbb{Z}_9$-linear GH code with $(r, k) = (3, 3)$ and
   proof of its non-equivalence to $H_3^{1, 1}$ (`example_z9_0_3_1_1_not_equiv_H3_11`), and
   verification of all $\mathbb{Z}_3\mathbb{Z}_9$-linear GH types and kernel dimensions in
   Table 1 for $2 \le t \le 8$ (`table1_ternary_types_and_kernelDims`).

## Main declarations

* `example_A3_11`, `example_A3_12`, `example_A3_21`.
* `ghMatrixH3_3`, `ghMatrixH3_3_def`, `example_H3_11_ghMatrix`, `example_H3_12`, `example_H3_21`.
* `ternaryValidTuples`, `ternaryValidTuples_def`, `example_section4_S`,
  `example_section4_S_genMatrices`, `not_pairwise_ne_ghAdditiveCodeWith_section4_S`,
  `example_section4_S_distinct_additiveCodes`.
* `example_H3_11_nonlinear_witness`.
* `example_H3_11_rank_and_kernelDim`, `z9LinearCode_0_3_1_1`, `z9LinearCode_0_3_1_1_def`,
  `example_z9_0_3_1_1_not_equiv_H3_11`, `table1_ternary_types_and_kernelDims`.

## Source correspondence

* `arXiv:2203.15657v1`:
  * Section 3 (Example 3.1): `example_A3_11`, `example_A3_12`, `example_A3_21`.
  * Section 3 (Example 3.2): `ghMatrixH3_3`, `example_H3_11_ghMatrix`.
  * Section 3 (Examples 3.3 and 3.4, `main.tex:455-462`): `example_H3_12`, `example_H3_21`.
  * Section 4 (Example 4.1, `main.tex:528-538`): `ternaryValidTuples`, `example_section4_S`,
    `example_section4_S_genMatrices`, `not_pairwise_ne_ghAdditiveCodeWith_section4_S`,
    `example_section4_S_distinct_additiveCodes`.
  * Section 5 (Example 5.1, `main.tex:550-552`): `example_H3_11_nonlinear_witness`.
  * Section 6 (Table 1, `main.tex:588-633`):
    `example_H3_11_rank_and_kernelDim`, `z9LinearCode_0_3_1_1`,
    `example_z9_0_3_1_1_not_equiv_H3_11`, `table1_ternary_types_and_kernelDims`.

## Formalization Notes

* Section 4, Example 4.1 (`main.tex:537`): the paper remarks that the $9$ starting matrices
  $A_{3, a}^{1, 1}$ ($a \in S$) generate $9$ different $\mathbb{Z}_3\mathbb{Z}_9$-additive codes.
  While the $9$ generator matrices are pairwise distinct (`example_section4_S_genMatrices`),
  scaling by $4, 7 \in \mathbb{Z}_9^\times$ preserves the $\mathbb{Z}_3$-coordinates, so $S$
  yields only $3$ distinct additive codes (`not_pairwise_ne_ghAdditiveCodeWith_section4_S`,
  `example_section4_S_distinct_additiveCodes`).
-/

public section

namespace Papers.arxiv_2203_15657

open Finset Function Matrix

/-! ### 1. Section 3 generator-matrix examples -/

section GeneratorMatrixExamples

/-- Evaluation $\alpha_1(3, 1, 1) = 3$. -/
theorem alpha1_3_1_1 : alpha1 3 1 1 = 3 := alpha1_one_one 3

/-- Evaluation $\alpha_2(3, 1, 1) = 2$. -/
theorem alpha2_3_1_1 : alpha2 3 1 1 = 2 := alpha2_one_one 3

/-- Evaluation $\alpha_1(3, 1, 2) = 9$. -/
theorem alpha1_3_1_2 : alpha1 3 1 2 = 9 := by rw [alpha1_def]; decide

/-- Evaluation $\alpha_2(3, 1, 2) = 6$. -/
theorem alpha2_3_1_2 : alpha2 3 1 2 = 6 := by rw [alpha2_def]; decide

/-- Evaluation $\alpha_1(3, 2, 1) = 9$. -/
theorem alpha1_3_2_1 : alpha1 3 2 1 = 9 := by rw [alpha1_def]; decide

/-- Evaluation $\alpha_2(3, 2, 1) = 24$. -/
theorem alpha2_3_2_1 : alpha2 3 2 1 = 24 := by rw [alpha2_def]; decide

/-- Evaluation of the mixed-Gray-image length $\alpha_1(3, 1, 1) + 3 \alpha_2(3, 1, 1) = 9$. -/
theorem len_3_1_1 : alpha1 3 1 1 + 3 * alpha2 3 1 1 = 9 := by
  rw [alpha1_3_1_1, alpha2_3_1_1]

/-- Example: explicit entries of $A_3^{1, 1} = (A_1 \mid A_2)$ over
$\mathbb{Z}_3^3 \times \mathbb{Z}_9^2$. -/
theorem example_A3_11 :
    alpha1 3 1 1 = 3 ∧ alpha2 3 1 1 = 2 ∧
      (∀ (r : Fin 2) (c : Fin 3),
        genMatrixLeft 3 1 1 r (finCongr (alpha1_3_1_1).symm c) =
          ![![1, 1, 1], ![0, 1, 2]] r c) ∧
      (∀ (r : Fin 2) (c : Fin 2),
        genMatrixRight 3 1 1 r (finCongr (alpha2_3_1_1).symm c) =
          ![![3, 3], ![1, 2]] r c) := by
  refine ⟨alpha1_3_1_1, alpha2_3_1_1, fun r c ↦ ?_, fun r c ↦ ?_⟩
  · rw [genMatrixLeft_def, genMatrixLeftWith_one_one, baseLeftMatrix_apply]
    fin_cases r <;> fin_cases c <;> decide
  · rw [genMatrixRight_def, genMatrixRightWith_one_one, baseRightMatrix_apply]
    simp only [standardGenTuple_apply]
    fin_cases r <;> fin_cases c <;> decide

/-- Example: explicit entries of $A_3^{1, 2}$ over
$\mathbb{Z}_3^9 \times \mathbb{Z}_9^6$. -/
theorem example_A3_12 :
    alpha1 3 1 2 = 9 ∧ alpha2 3 1 2 = 6 ∧
      (∀ (r : Fin 3) (c : Fin 9),
        genMatrixLeft 3 1 2 r (finCongr (alpha1_3_1_2).symm c) =
          ![![1, 1, 1, 1, 1, 1, 1, 1, 1],
            ![0, 1, 2, 0, 1, 2, 0, 1, 2],
            ![0, 0, 0, 1, 1, 1, 2, 2, 2]] r c) ∧
      (∀ (r : Fin 3) (c : Fin 6),
        genMatrixRight 3 1 2 r (finCongr (alpha2_3_1_2).symm c) =
          ![![3, 3, 3, 3, 3, 3],
            ![1, 2, 1, 2, 1, 2],
            ![0, 0, 3, 3, 6, 6]] r c) := by
  refine ⟨alpha1_3_1_2, alpha2_3_1_2, fun r c ↦ ?_, fun r c ↦ ?_⟩
  · rw [genMatrixLeft_def,
      genMatrixLeftWith_succ_right 3 1 1 (standardGenTuple 3) le_rfl le_rfl]
    simp only [Matrix.submatrix_apply]
    obtain ⟨⟨b, c'⟩, hbc⟩ := (stepTwoLeftEquiv 3 (alpha1 3 1 1)).surjective
      (finCongr (alpha1_succ_right 3 1 1 le_rfl le_rfl) (finCongr (alpha1_3_1_2).symm c))
    rw [← hbc]
    obtain ⟨c'', hc''⟩ : ∃ c'' : Fin 3, c'' = finCongr alpha1_3_1_1 c' := ⟨_, rfl⟩
    have hc' : c' = finCongr alpha1_3_1_1.symm c'' := by ext; simp [hc'']
    rw [hc']
    fin_cases r
    · change stepTwoLeft (genMatrixLeftWith 3 1 1 (standardGenTuple 3))
        (0 : Fin 2).castSucc (stepTwoLeftEquiv 3 (alpha1 3 1 1) (b, _)) = _
      rw [stepTwoLeft_castSucc, genMatrixLeftWith_one_one, baseLeftMatrix_apply]
      have hval : c.val = 3 * b.val + c''.val := by
        have h := congrArg Fin.val hbc
        simpa [stepTwoLeftEquiv_val, alpha1_one_one, hc'] using h.symm
      fin_cases b <;> fin_cases c'' <;> fin_cases c <;> simp at hval <;> decide
    · change stepTwoLeft (genMatrixLeftWith 3 1 1 (standardGenTuple 3))
        (1 : Fin 2).castSucc (stepTwoLeftEquiv 3 (alpha1 3 1 1) (b, _)) = _
      rw [stepTwoLeft_castSucc, genMatrixLeftWith_one_one, baseLeftMatrix_apply]
      have hval : c.val = 3 * b.val + c''.val := by
        have h := congrArg Fin.val hbc
        simpa [stepTwoLeftEquiv_val, alpha1_one_one, hc'] using h.symm
      fin_cases b <;> fin_cases c'' <;> fin_cases c <;> simp at hval <;> decide
    · change stepTwoLeft (genMatrixLeftWith 3 1 1 (standardGenTuple 3))
        (Fin.last 2) (stepTwoLeftEquiv 3 (alpha1 3 1 1) (b, _)) = _
      rw [stepTwoLeft_last]
      have hval : c.val = 3 * b.val + c''.val := by
        have h := congrArg Fin.val hbc
        simpa [stepTwoLeftEquiv_val, alpha1_one_one, hc'] using h.symm
      fin_cases b <;> fin_cases c'' <;> fin_cases c <;> simp at hval <;> decide
  · rw [genMatrixRight_def,
      genMatrixRightWith_succ_right 3 1 1 (standardGenTuple 3) le_rfl le_rfl]
    simp only [Matrix.submatrix_apply]
    obtain ⟨⟨b, c'⟩, hbc⟩ := (stepTwoRightEquiv 3 (alpha2 3 1 1)).surjective
      (finCongr (alpha2_succ_right 3 1 1 le_rfl le_rfl) (finCongr (alpha2_3_1_2).symm c))
    rw [← hbc]
    obtain ⟨c'', hc''⟩ : ∃ c'' : Fin 2, c'' = finCongr alpha2_3_1_1 c' := ⟨_, rfl⟩
    have hc' : c' = finCongr alpha2_3_1_1.symm c'' := by ext; simp [hc'']
    rw [hc']
    fin_cases r
    · change stepTwoRight (genMatrixRightWith 3 1 1 (standardGenTuple 3))
        (0 : Fin 2).castSucc (stepTwoRightEquiv 3 (alpha2 3 1 1) (b, _)) = _
      rw [stepTwoRight_castSucc, genMatrixRightWith_one_one, baseRightMatrix_apply]
      have hval : c.val = 2 * b.val + c''.val := by
        have h := congrArg Fin.val hbc
        simpa [stepTwoRightEquiv_val, alpha2_one_one, hc'] using h.symm
      fin_cases b <;> fin_cases c'' <;> fin_cases c <;> simp at hval <;> decide
    · change stepTwoRight (genMatrixRightWith 3 1 1 (standardGenTuple 3))
        (1 : Fin 2).castSucc (stepTwoRightEquiv 3 (alpha2 3 1 1) (b, _)) = _
      rw [stepTwoRight_castSucc, genMatrixRightWith_one_one, baseRightMatrix_apply]
      simp only [standardGenTuple_apply]
      have hval : c.val = 2 * b.val + c''.val := by
        have h := congrArg Fin.val hbc
        simpa [stepTwoRightEquiv_val, alpha2_one_one, hc'] using h.symm
      fin_cases b <;> fin_cases c'' <;> fin_cases c <;> simp at hval <;> decide
    · change stepTwoRight (genMatrixRightWith 3 1 1 (standardGenTuple 3))
        (Fin.last 2) (stepTwoRightEquiv 3 (alpha2 3 1 1) (b, _)) = _
      rw [stepTwoRight_last]
      have hval : c.val = 2 * b.val + c''.val := by
        have h := congrArg Fin.val hbc
        simpa [stepTwoRightEquiv_val, alpha2_one_one, hc'] using h.symm
      fin_cases b <;> fin_cases c'' <;> fin_cases c <;> simp at hval <;> decide

/-- Example: dimensions $(9, 24)$ and explicit block entries of $A_3^{2, 1}$ over
$\mathbb{Z}_3^9 \times \mathbb{Z}_9^{24}$. -/
theorem example_A3_21 :
    alpha1 3 2 1 = 9 ∧ alpha2 3 2 1 = 24 ∧
      (∀ (r : Fin 3) (c : Fin 9),
        genMatrixLeft 3 2 1 r (finCongr (alpha1_3_2_1).symm c) =
          ![![1, 1, 1, 1, 1, 1, 1, 1, 1],
            ![0, 1, 2, 0, 1, 2, 0, 1, 2],
            ![0, 0, 0, 1, 1, 1, 2, 2, 2]] r c) ∧
      (∀ r : Fin 3,
        (fun j : Fin 6 ↦
            genMatrixRight 3 2 1 r (finCongr (alpha2_3_2_1).symm ⟨j.val, by omega⟩)) =
          ![![3, 3, 3, 3, 3, 3],
            ![0, 3, 6, 0, 3, 6],
            ![1, 1, 1, 2, 2, 2]] r) ∧
      (∀ r : Fin 3,
        (fun j : Fin 4 ↦
            genMatrixRight 3 2 1 r (finCongr (alpha2_3_2_1).symm ⟨6 + j.val, by omega⟩)) =
          ![![3, 3, 3, 3],
            ![1, 2, 1, 2],
            ![0, 0, 1, 1]] r) ∧
      (∀ r : Fin 3,
        (fun j : Fin 2 ↦
            genMatrixRight 3 2 1 r (finCongr (alpha2_3_2_1).symm ⟨22 + j.val, by omega⟩)) =
          ![![3, 3],
            ![1, 2],
            ![8, 8]] r) := by
  refine ⟨alpha1_3_2_1, alpha2_3_2_1, fun r c ↦ ?_, fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [genMatrixLeft_def,
      genMatrixLeftWith_succ_left_one 3 1 (standardGenTuple 3) le_rfl]
    simp only [Matrix.submatrix_apply]
    obtain ⟨⟨b, c'⟩, hbc⟩ := (stepOneLeftEquiv 3 (alpha1 3 1 1)).surjective
      (finCongr (alpha1_succ_left 3 1 1 le_rfl le_rfl) (finCongr (alpha1_3_2_1).symm c))
    rw [← hbc]
    obtain ⟨c'', hc''⟩ : ∃ c'' : Fin 3, c'' = finCongr alpha1_3_1_1 c' := ⟨_, rfl⟩
    have hc' : c' = finCongr alpha1_3_1_1.symm c'' := by ext; simp [hc'']
    rw [hc']
    fin_cases r
    · change stepOneLeft (genMatrixLeftWith 3 1 1 (standardGenTuple 3))
        (0 : Fin 2).castSucc (stepOneLeftEquiv 3 (alpha1 3 1 1) (b, _)) = _
      rw [stepOneLeft_castSucc, genMatrixLeftWith_one_one, baseLeftMatrix_apply]
      have hval : c.val = 3 * b.val + c''.val := by
        have h := congrArg Fin.val hbc
        simpa [stepOneLeftEquiv_val, alpha1_one_one, hc'] using h.symm
      fin_cases b <;> fin_cases c'' <;> fin_cases c <;> simp at hval <;> decide
    · change stepOneLeft (genMatrixLeftWith 3 1 1 (standardGenTuple 3))
        (1 : Fin 2).castSucc (stepOneLeftEquiv 3 (alpha1 3 1 1) (b, _)) = _
      rw [stepOneLeft_castSucc, genMatrixLeftWith_one_one, baseLeftMatrix_apply]
      have hval : c.val = 3 * b.val + c''.val := by
        have h := congrArg Fin.val hbc
        simpa [stepOneLeftEquiv_val, alpha1_one_one, hc'] using h.symm
      fin_cases b <;> fin_cases c'' <;> fin_cases c <;> simp at hval <;> decide
    · change stepOneLeft (genMatrixLeftWith 3 1 1 (standardGenTuple 3))
        (Fin.last 2) (stepOneLeftEquiv 3 (alpha1 3 1 1) (b, _)) = _
      rw [stepOneLeft_last]
      have hval : c.val = 3 * b.val + c''.val := by
        have h := congrArg Fin.val hbc
        simpa [stepOneLeftEquiv_val, alpha1_one_one, hc'] using h.symm
      fin_cases b <;> fin_cases c'' <;> fin_cases c <;> simp at hval <;> decide
  · ext j
    rw [genMatrixRight_def,
      genMatrixRightWith_succ_left_one 3 1 (standardGenTuple 3) le_rfl]
    simp only [Matrix.submatrix_apply]
    let b : Fin (3 - 1) := ⟨j.val / 3, by omega⟩
    let c' : Fin (alpha1 3 1 1) := ⟨j.val % 3, by rw [alpha1_one_one]; omega⟩
    have hidx : finCongr (alpha2_succ_left 3 1 1 le_rfl le_rfl)
        (finCongr (alpha2_3_2_1).symm ⟨j.val, by omega⟩) =
        stepOneRightEquiv 3 (alpha1 3 1 1) (alpha2 3 1 1) (Sum.inl (b, c')) := by
      apply Fin.ext
      simp only [finCongr_apply, Fin.val_cast, stepOneRightEquiv_inl_val, alpha1_one_one, b, c']
      omega
    rw [hidx]
    fin_cases r
    · change stepOneRight (genMatrixLeftWith 3 1 1 (standardGenTuple 3))
        (genMatrixRightWith 3 1 1 (standardGenTuple 3))
        (0 : Fin 2).castSucc (stepOneRightEquiv 3 _ _ (Sum.inl (b, c'))) = _
      rw [stepOneRight_castSucc_inl, genMatrixLeftWith_one_one, baseLeftMatrix_apply,
        liftMulP_apply]
      fin_cases j <;> decide
    · change stepOneRight (genMatrixLeftWith 3 1 1 (standardGenTuple 3))
        (genMatrixRightWith 3 1 1 (standardGenTuple 3))
        (1 : Fin 2).castSucc (stepOneRightEquiv 3 _ _ (Sum.inl (b, c'))) = _
      rw [stepOneRight_castSucc_inl, genMatrixLeftWith_one_one, baseLeftMatrix_apply,
        liftMulP_apply]
      fin_cases j <;> decide
    · change stepOneRight (genMatrixLeftWith 3 1 1 (standardGenTuple 3))
        (genMatrixRightWith 3 1 1 (standardGenTuple 3))
        (Fin.last 2) (stepOneRightEquiv 3 _ _ (Sum.inl (b, c'))) = _
      rw [stepOneRight_last_inl]
      fin_cases j <;> decide
  · ext j
    rw [genMatrixRight_def,
      genMatrixRightWith_succ_left_one 3 1 (standardGenTuple 3) le_rfl]
    simp only [Matrix.submatrix_apply]
    let b : Fin (3 ^ 2) := ⟨j.val / 2, by omega⟩
    let c' : Fin (alpha2 3 1 1) := ⟨j.val % 2, by rw [alpha2_one_one]; omega⟩
    have hidx : finCongr (alpha2_succ_left 3 1 1 le_rfl le_rfl)
        (finCongr (alpha2_3_2_1).symm ⟨6 + j.val, by omega⟩) =
        stepOneRightEquiv 3 (alpha1 3 1 1) (alpha2 3 1 1) (Sum.inr (b, c')) := by
      apply Fin.ext
      simp only [finCongr_apply, Fin.val_cast, stepOneRightEquiv_inr_val, alpha1_one_one,
        alpha2_one_one, b, c']
      omega
    rw [hidx]
    fin_cases r
    · change stepOneRight (genMatrixLeftWith 3 1 1 (standardGenTuple 3))
        (genMatrixRightWith 3 1 1 (standardGenTuple 3))
        (0 : Fin 2).castSucc (stepOneRightEquiv 3 _ _ (Sum.inr (b, c'))) = _
      rw [stepOneRight_castSucc_inr, genMatrixRightWith_one_one, baseRightMatrix_apply]
      fin_cases j <;> decide
    · change stepOneRight (genMatrixLeftWith 3 1 1 (standardGenTuple 3))
        (genMatrixRightWith 3 1 1 (standardGenTuple 3))
        (1 : Fin 2).castSucc (stepOneRightEquiv 3 _ _ (Sum.inr (b, c'))) = _
      rw [stepOneRight_castSucc_inr, genMatrixRightWith_one_one, baseRightMatrix_apply]
      simp only [standardGenTuple_apply]
      fin_cases j <;> decide
    · change stepOneRight (genMatrixLeftWith 3 1 1 (standardGenTuple 3))
        (genMatrixRightWith 3 1 1 (standardGenTuple 3))
        (Fin.last 2) (stepOneRightEquiv 3 _ _ (Sum.inr (b, c'))) = _
      rw [stepOneRight_last_inr]
      fin_cases j <;> decide
  · ext j
    rw [genMatrixRight_def,
      genMatrixRightWith_succ_left_one 3 1 (standardGenTuple 3) le_rfl]
    simp only [Matrix.submatrix_apply]
    let b : Fin (3 ^ 2) := ⟨8, by decide⟩
    let c' : Fin (alpha2 3 1 1) := ⟨j.val, by rw [alpha2_one_one]; omega⟩
    have hidx : finCongr (alpha2_succ_left 3 1 1 le_rfl le_rfl)
        (finCongr (alpha2_3_2_1).symm ⟨22 + j.val, by omega⟩) =
        stepOneRightEquiv 3 (alpha1 3 1 1) (alpha2 3 1 1) (Sum.inr (b, c')) := by
      apply Fin.ext
      simp only [finCongr_apply, Fin.val_cast, stepOneRightEquiv_inr_val, alpha1_one_one,
        alpha2_one_one, b, c']
      omega
    rw [hidx]
    fin_cases r
    · change stepOneRight (genMatrixLeftWith 3 1 1 (standardGenTuple 3))
        (genMatrixRightWith 3 1 1 (standardGenTuple 3))
        (0 : Fin 2).castSucc (stepOneRightEquiv 3 _ _ (Sum.inr (b, c'))) = _
      rw [stepOneRight_castSucc_inr, genMatrixRightWith_one_one, baseRightMatrix_apply]
      fin_cases j <;> decide
    · change stepOneRight (genMatrixLeftWith 3 1 1 (standardGenTuple 3))
        (genMatrixRightWith 3 1 1 (standardGenTuple 3))
        (1 : Fin 2).castSucc (stepOneRightEquiv 3 _ _ (Sum.inr (b, c'))) = _
      rw [stepOneRight_castSucc_inr, genMatrixRightWith_one_one, baseRightMatrix_apply]
      simp only [standardGenTuple_apply]
      fin_cases j <;> decide
    · change stepOneRight (genMatrixLeftWith 3 1 1 (standardGenTuple 3))
        (genMatrixRightWith 3 1 1 (standardGenTuple 3))
        (Fin.last 2) (stepOneRightEquiv 3 _ _ (Sum.inr (b, c'))) = _
      rw [stepOneRight_last_inr]
      fin_cases j <;> decide

end GeneratorMatrixExamples

/-! ### 2. Section 3 code examples (Example 3.2, $H_3^{1, 2}$, $H_3^{2, 1}$) -/

section TernaryCodeExamples

/-- The explicit $9 \times 9$ generalized Hadamard matrix $H(3, 3)$ over $\mathbb{Z}_3$ from
Example 3.2 (`arXiv:2203.15657v1`, `main.tex:406-422`). -/
@[nolint defsWithUnderscore]
def ghMatrixH3_3 : Matrix (Fin 9) (Fin 9) (ZMod 3) :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 2, 0, 1, 2, 0, 2, 1],
    ![0, 2, 1, 0, 2, 1, 1, 2, 0],
    ![0, 0, 0, 1, 1, 1, 2, 2, 2],
    ![0, 1, 2, 1, 2, 0, 2, 1, 0],
    ![0, 2, 1, 1, 0, 2, 0, 1, 2],
    ![0, 0, 0, 2, 2, 2, 1, 1, 1],
    ![0, 1, 2, 2, 0, 1, 1, 0, 2],
    ![0, 2, 1, 2, 1, 0, 2, 0, 1]]

/-- Definitional expansion of `ghMatrixH3_3`. -/
theorem ghMatrixH3_3_def :
    ghMatrixH3_3 =
      ![![0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 1, 2, 0, 1, 2, 0, 2, 1],
        ![0, 2, 1, 0, 2, 1, 1, 2, 0],
        ![0, 0, 0, 1, 1, 1, 2, 2, 2],
        ![0, 1, 2, 1, 2, 0, 2, 1, 0],
        ![0, 2, 1, 1, 0, 2, 0, 1, 2],
        ![0, 0, 0, 2, 2, 2, 1, 1, 1],
        ![0, 1, 2, 2, 0, 1, 1, 0, 2],
        ![0, 2, 1, 2, 1, 0, 2, 0, 1]] :=
  (rfl)

private lemma genRow_3_1_1_zero_fst (c : Fin 3) :
    (genRow 3 1 1 0).1 (finCongr (alpha1_3_1_1).symm c) = (![1, 1, 1] : Fin 3 → ZMod 3) c := by
  rw [genRow_def, genRowWith_fst, genMatrixLeftWith_one_one, baseLeftMatrix_apply]
  fin_cases c <;> decide

private lemma genRow_3_1_1_zero_snd (c : Fin 2) :
    (genRow 3 1 1 0).2 (finCongr (alpha2_3_1_1).symm c) = (![3, 3] : Fin 2 → ZMod 9) c := by
  rw [genRow_def, genRowWith_snd, genMatrixRightWith_one_one, baseRightMatrix_apply]
  fin_cases c <;> decide

private lemma genRow_3_1_1_one_fst (c : Fin 3) :
    (genRow 3 1 1 1).1 (finCongr (alpha1_3_1_1).symm c) = (![0, 1, 2] : Fin 3 → ZMod 3) c := by
  rw [genRow_def, genRowWith_fst, genMatrixLeftWith_one_one, baseLeftMatrix_apply]
  fin_cases c <;> decide

private lemma genRow_3_1_1_one_snd (c : Fin 2) :
    (genRow 3 1 1 1).2 (finCongr (alpha2_3_1_1).symm c) = (![1, 2] : Fin 2 → ZMod 9) c := by
  rw [genRow_def, genRowWith_snd, genMatrixRightWith_one_one, baseRightMatrix_apply]
  simp only [standardGenTuple_apply]
  fin_cases c <;> decide

private lemma carletGrayMap_three_eval (u : ZMod 9) (j : Fin 3) :
    Coding.carletGrayMap 3 u j = ((j.val * (u.val % 3) + u.val / 3 : ℕ) : ZMod 3) := by
  simp only [Coding.carletGrayMap_apply, Coding.pAryLow_def, Coding.pAryHigh_def]
  push_cast
  rfl

private lemma mixedGrayMap_3_1_1_apply (w : MixedWord 3 (alpha1 3 1 1) (alpha2 3 1 1)) (j : Fin 9) :
    Coding.mixedGrayMap 3 (alpha1 3 1 1) (alpha2 3 1 1) w (finCongr len_3_1_1.symm j) =
      Coding.mixedGrayMap 3 3 2
        (fun c ↦ w.1 (finCongr (alpha1_3_1_1).symm c),
         fun c ↦ w.2 (finCongr (alpha2_3_1_1).symm c)) j := by
  obtain ⟨x, hx⟩ := (Coding.mixedGrayIndexEquiv 3 3 2).surjective j
  subst hx
  rcases x with c | ⟨k, r⟩
  · have hidx : finCongr len_3_1_1.symm (Coding.mixedGrayIndexEquiv 3 3 2 (Sum.inl c)) =
        Coding.mixedGrayIndexEquiv 3 (alpha1 3 1 1) (alpha2 3 1 1)
          (Sum.inl (finCongr (alpha1_3_1_1).symm c)) :=
      Fin.ext (by simp only [finCongr_apply, Fin.val_cast, Coding.mixedGrayIndexEquiv_inl])
    rw [hidx, Coding.mixedGrayMap_inl, Coding.mixedGrayMap_inl]
  · have hidx : finCongr len_3_1_1.symm (Coding.mixedGrayIndexEquiv 3 3 2 (Sum.inr (k, r))) =
        Coding.mixedGrayIndexEquiv 3 (alpha1 3 1 1) (alpha2 3 1 1)
          (Sum.inr (finCongr (alpha2_3_1_1).symm k, r)) :=
      Fin.ext (by
        simp only [finCongr_apply, Fin.val_cast, Coding.mixedGrayIndexEquiv_inr, alpha1_3_1_1])
    rw [hidx, Coding.mixedGrayMap_inr, Coding.mixedGrayMap_inr]

private lemma ghMatrixH3_3_row_eq (k : Fin 9) (j : Fin 9) :
    ghMatrixH3_3 k j =
      Coding.mixedGrayMap 3 (alpha1 3 1 1) (alpha2 3 1 1)
        ((k : ZMod 9).val • genRow 3 1 1 1) (finCongr len_3_1_1.symm j) := by
  rw [mixedGrayMap_3_1_1_apply]
  have h1 : (fun c : Fin 3 ↦
      ((k : ZMod 9).val • genRow 3 1 1 1).1 (finCongr (alpha1_3_1_1).symm c)) =
      (k : ZMod 9).val • (![0, 1, 2] : Fin 3 → ZMod 3) := by
    ext c; rw [Prod.smul_fst, Pi.smul_apply, genRow_3_1_1_one_fst]; rfl
  have h2 : (fun c : Fin 2 ↦
      ((k : ZMod 9).val • genRow 3 1 1 1).2 (finCongr (alpha2_3_1_1).symm c)) =
      (k : ZMod 9).val • (![1, 2] : Fin 2 → ZMod 9) := by
    ext c; rw [Prod.smul_snd, Pi.smul_apply, genRow_3_1_1_one_snd]; rfl
  rw [h1, h2, ghMatrixH3_3_def]
  obtain ⟨x, hx⟩ := (Coding.mixedGrayIndexEquiv 3 3 2).surjective j
  subst hx
  rcases x with c | ⟨c, r⟩
  · have hidx : Coding.mixedGrayIndexEquiv 3 3 2 (Sum.inl c) = ⟨c.val, by omega⟩ :=
      Fin.ext (Coding.mixedGrayIndexEquiv_inl 3 3 2 c)
    rw [Coding.mixedGrayMap_inl, hidx]
    fin_cases k <;> fin_cases c <;> decide
  · have hidx : Coding.mixedGrayIndexEquiv 3 3 2 (Sum.inr (c, r)) =
        ⟨3 + (3 * c.val + r.val), by omega⟩ :=
      Fin.ext (Coding.mixedGrayIndexEquiv_inr 3 3 2 c r)
    rw [Coding.mixedGrayMap_inr, carletGrayMap_three_eval, hidx]
    fin_cases k <;> fin_cases c <;> fin_cases r <;> decide

/-- Example: `ghMatrixH3_3` is a normalized generalized Hadamard matrix
$H(3, 3)$ whose rows are $\Phi(A_0)$ with
$A_0 = \{\lambda (0, 1, 2 \mid 1, 2) : \lambda \in \Z_9\}$, generating $H_3^{1, 1}$ of type
$(3, 2; 1, 1)$, length $9$, cardinality $27$, and minimum distance $6$. -/
theorem example_H3_11_ghMatrix :
    ghMatrixH3_3.IsNormalizedGenHadamard 3 3 ∧
      (fun c : Fin (alpha1 3 1 1 + 3 * alpha2 3 1 1) → ZMod 3 ↦
        fun j : Fin 9 ↦ c (finCongr len_3_1_1.symm j)) '' ghLinearCode 3 1 1 =
        Coding.genHadamardCode ghMatrixH3_3 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 1 1) (alpha2 3 1 1) 1 1 (ghAdditiveCode 3 1 1) ∧
      alpha1 3 1 1 = 3 ∧ alpha2 3 1 1 = 2 ∧
      Nat.card (ghLinearCode 3 1 1) = 27 ∧
      Set.hammingMinDist (ghLinearCode 3 1 1) = 6 := by
  have hnorm : ghMatrixH3_3.IsNormalizedGenHadamard 3 3 := by
    rw [Matrix.isNormalizedGenHadamard_def, Matrix.isGenHadamard_def, ghMatrixH3_3_def]
    refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
    · intro i j hij a; fin_cases i <;> fin_cases j <;> fin_cases a <;> revert hij <;> decide
    · intro i j hi; fin_cases i <;> fin_cases j <;> revert hi <;> decide
    · intro i j hj; fin_cases i <;> fin_cases j <;> revert hj <;> decide
  have hadd_apply : ∀ (k : Fin 9) (lam : ZMod 3) (j : Fin 9),
      Coding.mixedGrayMap 3 (alpha1 3 1 1) (alpha2 3 1 1)
        ((k : ZMod 9).val • genRow 3 1 1 1 + lam.val • genRow 3 1 1 0)
        (finCongr len_3_1_1.symm j) = ghMatrixH3_3 k j + lam := by
    intro k lam j
    have heq : lam.val • genRow 3 1 1 0 =
        (fun _ ↦ lam, fun _ ↦ (lam.val : ZMod (3 ^ 2)) * (3 : ZMod (3 ^ 2))) := by
      ext c
      · rw [Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul, genRow_def, genRowWith_fst,
          genMatrixLeftWith_row_zero 3 1 1 (standardGenTuple 3) le_rfl le_rfl 0 rfl c,
          mul_one, ZMod.natCast_zmod_val]
      · rw [Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul, genRow_def, genRowWith_snd,
          genMatrixRightWith_row_zero 1 1 (standardGenTuple 3) le_rfl le_rfl 0 rfl c]
        dsimp only
        push_cast
        ring
    rw [heq]
    have hshift := Coding.mixedGrayMap_add_const_shift ((k : ZMod 9).val • genRow 3 1 1 1) lam
    exact (congrFun hshift (finCongr len_3_1_1.symm j)).trans
      (by simp [ghMatrixH3_3_row_eq k j])
  have hcode : (fun c : Fin (alpha1 3 1 1 + 3 * alpha2 3 1 1) → ZMod 3 ↦
        fun j : Fin 9 ↦ c (finCongr len_3_1_1.symm j)) '' ghLinearCode 3 1 1 =
      Coding.genHadamardCode ghMatrixH3_3 := by
    ext c
    rw [Set.mem_image, ghLinearCode_def, ghLinearCodeWith_def, Coding.mem_genHadamardCode_iff]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, ← range_rowComboHomWith 1 1 (standardGenTuple 3) le_rfl le_rfl] at hw
      obtain ⟨cd, rfl⟩ := hw
      let k : Fin 9 := ⟨(cd.1 0).val, (cd.1 0).isLt⟩
      let lam : ZMod 3 := cd.2 0
      have hcombo : rowComboHomWith 1 1 (standardGenTuple 3) le_rfl le_rfl cd =
          (k : ZMod 9).val • genRow 3 1 1 1 + lam.val • genRow 3 1 1 0 := by
        have hk_eq : ((k.val : ℕ) : ZMod 9) = cd.1 0 := ZMod.natCast_zmod_val (cd.1 0)
        have hk_val : ((k : ZMod 9)).val = (cd.1 0).val := by simp [k]
        have hlam_cast : ((lam.val : ℕ) : ZMod 3) = lam := ZMod.natCast_zmod_val lam
        ext idx
        · rw [rowComboHomWith_fst, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton, Finset.sum_singleton,
            Prod.fst_add, Pi.add_apply, Prod.smul_fst, Pi.smul_apply, Prod.smul_fst, Pi.smul_apply,
            nsmul_eq_mul, nsmul_eq_mul, hk_val, hlam_cast,
            genRow_def, genRowWith_fst, genRow_def, genRowWith_fst]
          rfl
        · rw [rowComboHomWith_snd, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton, Finset.sum_singleton,
            Prod.snd_add, Pi.add_apply, Prod.smul_snd, Pi.smul_apply, Prod.smul_snd, Pi.smul_apply,
            nsmul_eq_mul, nsmul_eq_mul, hk_eq,
            genRow_def, genRowWith_snd, genRow_def, genRowWith_snd]
          rfl
      refine ⟨k, lam, funext fun j ↦ ?_⟩
      rw [hcombo, hadd_apply k lam j]
    · rintro ⟨k, lam, rfl⟩
      rw [ghAdditiveCodeWith_standard]
      refine ⟨Coding.mixedGrayMap 3 (alpha1 3 1 1) (alpha2 3 1 1)
          ((k : ZMod 9).val • genRow 3 1 1 1 + lam.val • genRow 3 1 1 0),
        ⟨_, (ghAdditiveCode 3 1 1).add_mem
          (nsmul_mem (genRow_mem_ghAdditiveCode 3 1 1 1) _)
          (nsmul_mem (genRow_mem_ghAdditiveCode 3 1 1 0) _), rfl⟩,
        funext fun j ↦ hadd_apply k lam j⟩
  exact ⟨hnorm, hcode,
    isZpZp2AdditiveGHCodeOfType_one_one (p := 3), alpha1_3_1_1, alpha2_3_1_1,
    by simpa using natCard_ghLinearCode (p := 3) 1 1 le_rfl le_rfl,
    by simpa using hammingMinDist_ghLinearCode_one_one (p := 3)⟩

/-- Example (Section 3, p. 6): $H_3^{1, 2}$ is a $\mathbb{Z}_3\mathbb{Z}_9$-linear GH code of
type $(9, 6; 1, 2)$, length $27$, cardinality $81$, and minimum distance $18$. -/
theorem example_H3_12 :
    IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 1 2) (alpha2 3 1 2) 1 2 (ghAdditiveCode 3 1 2) ∧
      alpha1 3 1 2 = 9 ∧ alpha2 3 1 2 = 6 ∧
      alpha1 3 1 2 + 3 * alpha2 3 1 2 = 27 ∧
      Nat.card (ghLinearCode 3 1 2) = 81 ∧
      Set.hammingMinDist (ghLinearCode 3 1 2) = 18 := by
  have hlen : alpha1 3 1 2 + 3 * alpha2 3 1 2 = 27 := by rw [alpha1_3_1_2, alpha2_3_1_2]
  have hdist : Set.hammingMinDist (ghLinearCode 3 1 2) = 18 := by
    rw [hammingMinDist_ghLinearCode 1 2 le_rfl (by decide), hlen]
  exact ⟨isZpZp2AdditiveGHCodeOfType_ghAdditiveCode (p := 3) 1 2 le_rfl (by decide),
    alpha1_3_1_2, alpha2_3_1_2, hlen,
    by simpa using natCard_ghLinearCode (p := 3) 1 2 le_rfl (by decide), hdist⟩

/-- Example (Section 3, p. 6): $H_3^{2, 1}$ is a $\mathbb{Z}_3\mathbb{Z}_9$-linear GH code of
type $(9, 24; 2, 1)$, length $81$, cardinality $243$, and minimum distance $54$. -/
theorem example_H3_21 :
    IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 2 1) (alpha2 3 2 1) 2 1 (ghAdditiveCode 3 2 1) ∧
      alpha1 3 2 1 = 9 ∧ alpha2 3 2 1 = 24 ∧
      alpha1 3 2 1 + 3 * alpha2 3 2 1 = 81 ∧
      Nat.card (ghLinearCode 3 2 1) = 243 ∧
      Set.hammingMinDist (ghLinearCode 3 2 1) = 54 := by
  have hlen : alpha1 3 2 1 + 3 * alpha2 3 2 1 = 81 := by rw [alpha1_3_2_1, alpha2_3_2_1]
  have hdist : Set.hammingMinDist (ghLinearCode 3 2 1) = 54 := by
    rw [hammingMinDist_ghLinearCode 2 1 (by decide) le_rfl, hlen]
  exact ⟨isZpZp2AdditiveGHCodeOfType_ghAdditiveCode (p := 3) 2 1 (by decide) le_rfl,
    alpha1_3_2_1, alpha2_3_2_1, hlen,
    by simpa using natCard_ghLinearCode (p := 3) 2 1 (by decide) le_rfl, hdist⟩

end TernaryCodeExamples

/-! ### 3. Section 4 & Section 5 ternary examples -/

section Section4And5Examples

/-- The set $S = \{(1 + 3x, 2 + 3y) : x, y \in \mathbb{Z}_3\} \subset \mathbb{Z}_9^2$ of $9$
valid starting tuples for $p = 3$ (Section 4). -/
def ternaryValidTuples : Set (Fin 2 → ZMod 9) :=
  {a | ∃ x y : ZMod 3, a = ![1 + 3 * (x.val : ZMod 9), 2 + 3 * (y.val : ZMod 9)]}

/-- Definitional expansion of `ternaryValidTuples`. -/
theorem ternaryValidTuples_def :
    ternaryValidTuples =
      {a : Fin 2 → ZMod 9 |
        ∃ x y : ZMod 3, a = ![1 + 3 * (x.val : ZMod 9), 2 + 3 * (y.val : ZMod 9)]} :=
  (rfl)

/-- Example (Section 4, p. 7): for $p = 3$, $S = \{(a_1, a_2) \in \mathbb{Z}_9^2 :
(3a_1, 3a_2) = (3, 6)\} = \{(1 + 3x, 2 + 3y) : x, y \in \mathbb{Z}_3\}$, $|S| = 9$, every $a \in S$
is a valid generator tuple whose resulting code $H_{3, a}^{1, 1}$ is permutation-equivalent to
$H_3^{1, 1}$ and to every other $H_{3, b}^{1, 1}$ ($b \in S$), and permuting the coordinates of $a$
preserves validity and permutation equivalence. -/
theorem example_section4_S :
    (∀ a : Fin 2 → ZMod 9,
        ((3 : ZMod 9) * a 0 = 3 ∧ (3 : ZMod 9) * a 1 = 6) ↔ a ∈ ternaryValidTuples) ∧
      Nat.card ternaryValidTuples = 9 ∧
      (∀ a ∈ ternaryValidTuples, IsValidGenTuple 3 a) ∧
      (∀ a ∈ ternaryValidTuples,
        ArePermEquivCodes (ghLinearCodeWith 3 1 1 a) (ghLinearCode 3 1 1)) ∧
      (∀ a ∈ ternaryValidTuples, ∀ b ∈ ternaryValidTuples,
        ArePermEquivCodes (ghLinearCodeWith 3 1 1 a) (ghLinearCodeWith 3 1 1 b)) ∧
      (∀ a ∈ ternaryValidTuples,
        IsValidGenTuple 3 ![a 1, a 0] ∧
          ArePermEquivCodes (ghLinearCodeWith 3 1 1 ![a 1, a 0]) (ghLinearCode 3 1 1)) := by
  have hiff : ∀ a : Fin 2 → ZMod 9,
      ((3 : ZMod 9) * a 0 = 3 ∧ (3 : ZMod 9) * a 1 = 6) ↔ a ∈ ternaryValidTuples := by
    intro a
    rw [ternaryValidTuples_def]
    change ((3 : ZMod 9) * a 0 = 3 ∧ (3 : ZMod 9) * a 1 = 6) ↔
      ∃ x y : ZMod 3, a = ![1 + 3 * (x.val : ZMod 9), 2 + 3 * (y.val : ZMod 9)]
    constructor
    · rintro ⟨ha0_eq, ha1_eq⟩
      have ha0 : a 0 = 1 ∨ a 0 = 4 ∨ a 0 = 7 := by
        generalize ha0v : a 0 = u at ha0_eq ⊢
        fin_cases u <;>
          first
          | exact absurd ha0_eq (by decide)
          | exact Or.inl rfl
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr rfl)
      have ha1 : a 1 = 2 ∨ a 1 = 5 ∨ a 1 = 8 := by
        generalize ha1v : a 1 = v at ha1_eq ⊢
        fin_cases v <;>
          first
          | exact absurd ha1_eq (by decide)
          | exact Or.inl rfl
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr rfl)
      rcases ha0 with h0v | h0v | h0v <;> rcases ha1 with h1v | h1v | h1v
      · exact ⟨0, 0, by ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, h0v, h1v,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;> decide⟩
      · exact ⟨0, 1, by ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, h0v, h1v,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;> decide⟩
      · exact ⟨0, 2, by ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, h0v, h1v,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;> decide⟩
      · exact ⟨1, 0, by ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, h0v, h1v,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;> decide⟩
      · exact ⟨1, 1, by ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, h0v, h1v,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;> decide⟩
      · exact ⟨1, 2, by ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, h0v, h1v,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;> decide⟩
      · exact ⟨2, 0, by ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, h0v, h1v,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;> decide⟩
      · exact ⟨2, 1, by ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, h0v, h1v,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;> decide⟩
      · exact ⟨2, 2, by ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, h0v, h1v,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;> decide⟩
    · rintro ⟨x, y, rfl⟩
      refine ⟨?_, ?_⟩
      · change (3 : ZMod 9) * (1 + 3 * (x.val : ZMod 9)) = 3
        rw [mul_add, ← mul_assoc, show (3 : ZMod 9) * 3 = 0 by decide, zero_mul, add_zero,
          mul_one]
      · change (3 : ZMod 9) * (2 + 3 * (y.val : ZMod 9)) = 6
        rw [mul_add, ← mul_assoc, show (3 : ZMod 9) * 3 = 0 by decide, zero_mul, add_zero]
        decide
  have hvalid : ∀ a ∈ ternaryValidTuples, IsValidGenTuple 3 a := by
    intro a ha
    obtain ⟨hk0, hk1⟩ := (hiff a).mpr ha
    rw [isValidGenTuple_def]
    ext z
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    have hz : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 := by
      fin_cases z <;>
        first
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor
    all_goals
      first
      | rintro ⟨_, hne⟩; exact absurd rfl hne
      | intro _; exact ⟨⟨1, by decide⟩, by decide⟩
      | intro _; exact ⟨⟨2, by decide⟩, by decide⟩
      | intro _; exact ⟨0, hk0⟩
      | intro _; exact ⟨1, hk1⟩
      | rintro ⟨j, h⟩
        fin_cases j <;> dsimp only at h <;>
          first
          | exact absurd (hk0.symm.trans h) (by decide)
          | exact absurd (hk1.symm.trans h) (by decide)
      | rintro ⟨⟨y, hy⟩, _⟩
        fin_cases y <;> dsimp only at hy <;> exact absurd hy (by decide)
  have hcard : Nat.card ternaryValidTuples = 9 := by
    let f : ZMod 3 × ZMod 3 → Fin 2 → ZMod 9 :=
      fun xy ↦ ![1 + 3 * (xy.1.val : ZMod 9), 2 + 3 * (xy.2.val : ZMod 9)]
    have hrange : ternaryValidTuples = Set.range f := by
      ext a
      simp [ternaryValidTuples_def, f, Prod.exists, eq_comm]
    have hinj : Function.Injective f := by
      rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;>
        dsimp only [f] at h0 h1 <;>
        first
        | rfl
        | exact absurd h0 (by decide)
        | exact absurd h1 (by decide)
    rw [hrange, Nat.card_range_of_injective hinj, Nat.card_prod, Nat.card_eq_fintype_card,
      ZMod.card]
  refine ⟨hiff, hcard, hvalid, ?_, ?_, ?_⟩
  · intro a ha
    exact arePermEquivCodes_ghLinearCodeWith 1 1 (hvalid a ha) le_rfl le_rfl
  · intro a ha b hb
    exact arePermEquivCodes_ghLinearCodeWith_of_valid 1 1
      (hvalid a ha) (hvalid b hb) le_rfl le_rfl
  · intro a ha
    have hswap : ![a 1, a 0] = a ∘ Equiv.swap (0 : Fin 2) 1 := by
      ext i; fin_cases i <;> rfl
    have hval : IsValidGenTuple 3 ![a 1, a 0] := by
      rw [hswap]; exact (hvalid a ha).comp_perm (Equiv.swap 0 1)
    exact ⟨hval, arePermEquivCodes_ghLinearCodeWith 1 1 hval le_rfl le_rfl⟩

private lemma ghAdditiveCodeWith_3_1_1_eq_of_scale {a b : Fin 2 → ZMod 9} (k : ZMod 9)
    (hk_unit : IsUnit k) (hk_mod : k.val % 3 = 1) (hb : b = fun j ↦ k * a j) :
    ghAdditiveCodeWith 3 1 1 b = ghAdditiveCodeWith 3 1 1 a := by
  have heq : ∀ (c : ZMod 9) (d : ZMod 3),
      rowComboHomWith 1 1 b le_rfl le_rfl (fun _ ↦ c, fun _ ↦ d) =
        rowComboHomWith 1 1 a le_rfl le_rfl (fun _ ↦ k * c, fun _ ↦ d) := by
    intro c d
    ext col
    · rw [rowComboHomWith_fst, rowComboHomWith_fst, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
      have hkc : (((k * c).val : ZMod 3)) = (c.val : ZMod 3) := by
        have h1 : (k.val * c.val) % 3 = c.val % 3 := by
          rw [Nat.mul_mod, hk_mod, one_mul, Nat.mod_mod]
        have h2 : ((k * c).val : ℕ) % 3 = c.val % 3 := by
          rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), h1]
        rw [← ZMod.natCast_mod _ 3, h2, ZMod.natCast_mod]
      rw [hkc]
      simp [genMatrixLeftWith_one_one, baseLeftMatrix_apply]
    · rw [rowComboHomWith_snd, rowComboHomWith_snd, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
      simp only [Fin.val_zero, ↓reduceIte, genMatrixRightWith_one_one,
        baseRightMatrix_apply, hb, show (0 + 1 = 0) ↔ False by decide]
      ring
  obtain ⟨u, rfl⟩ := hk_unit
  rw [← range_rowComboHomWith (p := 3) 1 1 b le_rfl le_rfl,
    ← range_rowComboHomWith (p := 3) 1 1 a le_rfl le_rfl]
  ext w
  simp only [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨cd, rfl⟩
    refine ⟨(fun _ ↦ (u : ZMod 9) * cd.1 0, cd.2), ?_⟩
    have hcd_eq : cd = (fun _ ↦ cd.1 0, fun _ ↦ cd.2 0) :=
      Prod.ext (funext fun i ↦ by fin_cases i; rfl) (funext fun i ↦ by fin_cases i; rfl)
    calc rowComboHomWith 1 1 a le_rfl le_rfl (fun _ ↦ (u : ZMod 9) * (fun _ ↦ cd.1 0) 0, cd.2)
        = rowComboHomWith 1 1 a le_rfl le_rfl (fun _ ↦ (u : ZMod 9) * cd.1 0, fun _ ↦ cd.2 0) := by
            congr 1; ext i <;> (fin_cases i; rfl)
      _ = rowComboHomWith 1 1 b le_rfl le_rfl (fun _ ↦ cd.1 0, fun _ ↦ cd.2 0) :=
            (heq (cd.1 0) (cd.2 0)).symm
      _ = rowComboHomWith 1 1 b le_rfl le_rfl cd := by rw [← hcd_eq]
  · rintro ⟨cd, rfl⟩
    refine ⟨(fun _ ↦ (u⁻¹ : ZMod 9) * cd.1 0, cd.2), ?_⟩
    have hcd_eq : cd = (fun _ ↦ cd.1 0, fun _ ↦ cd.2 0) :=
      Prod.ext (funext fun i ↦ by fin_cases i; rfl) (funext fun i ↦ by fin_cases i; rfl)
    have hmul : (fun _ : Fin 1 ↦ (u : ZMod 9) * ((u⁻¹ : ZMod 9) * cd.1 0)) = fun _ ↦ cd.1 0 := by
      ext _; simp [← mul_assoc]
    calc rowComboHomWith 1 1 b le_rfl le_rfl (fun _ ↦ (u⁻¹ : ZMod 9) * (fun _ ↦ cd.1 0) 0, cd.2)
        = rowComboHomWith 1 1 b le_rfl le_rfl
            (fun _ ↦ (u⁻¹ : ZMod 9) * cd.1 0, fun _ ↦ cd.2 0) := by
            congr 1; ext i <;> (fin_cases i; rfl)
      _ = rowComboHomWith 1 1 a le_rfl le_rfl
            (fun _ ↦ (u : ZMod 9) * ((u⁻¹ : ZMod 9) * cd.1 0), fun _ ↦ cd.2 0) :=
            heq ((u⁻¹ : ZMod 9) * cd.1 0) (cd.2 0)
      _ = rowComboHomWith 1 1 a le_rfl le_rfl cd := by
            rw [hmul, ← hcd_eq]

private lemma ghAdditiveCodeWith_3_1_1_mem_tuples (x y : ZMod 3) :
    ![1 + 3 * (x.val : ZMod 9), 2 + 3 * (y.val : ZMod 9)] ∈ ternaryValidTuples :=
  ⟨x, y, rfl⟩

private lemma genRowWith_3_1_1_not_mem {a b : Fin 2 → ZMod 9}
    (hnot : ∀ (c : ZMod 9) (d : ZMod 3),
      rowComboHomWith 1 1 b le_rfl le_rfl (fun _ ↦ c, fun _ ↦ d) ≠ genRowWith 3 1 1 a 1) :
    ghAdditiveCodeWith 3 1 1 a ≠ ghAdditiveCodeWith 3 1 1 b := by
  intro heq
  have hmem : genRowWith 3 1 1 a 1 ∈ ghAdditiveCodeWith 3 1 1 b := by
    rw [← heq]; exact genRowWith_mem_ghAdditiveCodeWith 3 1 1 a 1
  rw [← range_rowComboHomWith (p := 3) 1 1 b le_rfl le_rfl, AddMonoidHom.mem_range] at hmem
  obtain ⟨cd, hcd⟩ := hmem
  have hcd_eq : cd = (fun _ ↦ cd.1 0, fun _ ↦ cd.2 0) :=
    Prod.ext (funext fun i ↦ by fin_cases i; rfl) (funext fun i ↦ by fin_cases i; rfl)
  rw [hcd_eq] at hcd
  exact hnot (cd.1 0) (cd.2 0) hcd

/-- Formal counterexample to the distinctness subclause of Example 4.1 (`arXiv:2203.15657v1`,
Section 4, `main.tex:537`): although the $9$ starting tuples $a \in S$ produce $9$ distinct
generator matrices $A_{3, a}^{1, 1}$, they do not generate $9$ pairwise distinct
$\mathbb{Z}_3\mathbb{Z}_9$-additive codes $\mathcal{H}_{3, a}^{1, 1}$; for example,
$a = (1, 2)$ and $a' = (4, 8)$ generate the exact same additive code because
$(0, 1, 2 \mid 4, 8) = 4(0, 1, 2 \mid 1, 2)$ with $4 \in \mathbb{Z}_9^\times$. -/
theorem not_pairwise_ne_ghAdditiveCodeWith_section4_S :
    ghAdditiveCodeWith 3 1 1 ![1, 2] = ghAdditiveCodeWith 3 1 1 ![4, 8] ∧
      (![1, 2] : Fin 2 → ZMod 9) ∈ ternaryValidTuples ∧
      (![4, 8] : Fin 2 → ZMod 9) ∈ ternaryValidTuples ∧
      (![1, 2] : Fin 2 → ZMod 9) ≠ ![4, 8] ∧
      ¬ Set.Pairwise ternaryValidTuples
        (fun a b ↦ ghAdditiveCodeWith 3 1 1 a ≠ ghAdditiveCodeWith 3 1 1 b) := by
  have heq48 : ghAdditiveCodeWith 3 1 1 ![4, 8] = ghAdditiveCodeWith 3 1 1 ![1, 2] :=
    ghAdditiveCodeWith_3_1_1_eq_of_scale 4 ⟨⟨4, 7, by decide, by decide⟩, rfl⟩ (by decide)
      (by ext j; fin_cases j <;> decide)
  have ha12 : (![1, 2] : Fin 2 → ZMod 9) ∈ ternaryValidTuples :=
    ⟨0, 0, by ext j; fin_cases j <;> decide⟩
  have ha48 : (![4, 8] : Fin 2 → ZMod 9) ∈ ternaryValidTuples :=
    ⟨1, 2, by ext j; fin_cases j <;> decide⟩
  have hne : (![1, 2] : Fin 2 → ZMod 9) ≠ ![4, 8] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  refine ⟨heq48.symm, ha12, ha48, hne, fun hp ↦ hp ha12 ha48 hne heq48.symm⟩

/-- Sharp classification of the $\mathbb{Z}_3\mathbb{Z}_9$-additive codes in Example 4.1
(`arXiv:2203.15657v1`, Section 4, `main.tex:528-538`): the $9$ starting matrices $A_{3, a}^{1, 1}$
($a \in S$) generate exactly $3$ distinct $\mathbb{Z}_3\mathbb{Z}_9$-additive codes, represented by
$a = (1, 2), (1, 5), (1, 8)$ (each shared by a $3$-element scaling coset
$\{(a_1, a_2), (a_1 + 3, a_2 + 6), (a_1 + 6, a_2 + 3)\}$). -/
theorem example_section4_S_distinct_additiveCodes :
    {C : ZpZp2AdditiveCode 3 (alpha1 3 1 1) (alpha2 3 1 1) |
        ∃ a ∈ ternaryValidTuples, C = ghAdditiveCodeWith 3 1 1 a} =
      {ghAdditiveCodeWith 3 1 1 ![1, 2],
        ghAdditiveCodeWith 3 1 1 ![1, 5],
        ghAdditiveCodeWith 3 1 1 ![1, 8]} ∧
      ghAdditiveCodeWith 3 1 1 ![1, 2] ≠ ghAdditiveCodeWith 3 1 1 ![1, 5] ∧
      ghAdditiveCodeWith 3 1 1 ![1, 2] ≠ ghAdditiveCodeWith 3 1 1 ![1, 8] ∧
      ghAdditiveCodeWith 3 1 1 ![1, 5] ≠ ghAdditiveCodeWith 3 1 1 ![1, 8] ∧
      Nat.card {C : ZpZp2AdditiveCode 3 (alpha1 3 1 1) (alpha2 3 1 1) |
        ∃ a ∈ ternaryValidTuples, C = ghAdditiveCodeWith 3 1 1 a} = 3 := by
  have hu4 : IsUnit (4 : ZMod 9) := ⟨⟨4, 7, by decide, by decide⟩, rfl⟩
  have hu7 : IsUnit (7 : ZMod 9) := ⟨⟨7, 4, by decide, by decide⟩, rfl⟩
  have h12_mem : (![1, 2] : Fin 2 → ZMod 9) ∈ ternaryValidTuples :=
    ⟨0, 0, by ext j; fin_cases j <;> decide⟩
  have h15_mem : (![1, 5] : Fin 2 → ZMod 9) ∈ ternaryValidTuples :=
    ⟨0, 1, by ext j; fin_cases j <;> decide⟩
  have h18_mem : (![1, 8] : Fin 2 → ZMod 9) ∈ ternaryValidTuples :=
    ⟨0, 2, by ext j; fin_cases j <;> decide⟩
  have hset :
      {C : ZpZp2AdditiveCode 3 (alpha1 3 1 1) (alpha2 3 1 1) |
          ∃ a ∈ ternaryValidTuples, C = ghAdditiveCodeWith 3 1 1 a} =
        {ghAdditiveCodeWith 3 1 1 ![1, 2],
          ghAdditiveCodeWith 3 1 1 ![1, 5],
          ghAdditiveCodeWith 3 1 1 ![1, 8]} := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ⟨x, y, rfl⟩, rfl⟩
      fin_cases x <;> fin_cases y
      · left; rfl
      · right; left; rfl
      · right; right; rfl
      · right; left
        exact ghAdditiveCodeWith_3_1_1_eq_of_scale 4 hu4 (by decide)
          (by ext j; fin_cases j <;> decide)
      · right; right
        exact ghAdditiveCodeWith_3_1_1_eq_of_scale 4 hu4 (by decide)
          (by ext j; fin_cases j <;> decide)
      · left
        exact ghAdditiveCodeWith_3_1_1_eq_of_scale 4 hu4 (by decide)
          (by ext j; fin_cases j <;> decide)
      · right; right
        exact ghAdditiveCodeWith_3_1_1_eq_of_scale 7 hu7 (by decide)
          (by ext j; fin_cases j <;> decide)
      · left
        exact ghAdditiveCodeWith_3_1_1_eq_of_scale 7 hu7 (by decide)
          (by ext j; fin_cases j <;> decide)
      · right; left
        exact ghAdditiveCodeWith_3_1_1_eq_of_scale 7 hu7 (by decide)
          (by ext j; fin_cases j <;> decide)
    · rintro (rfl | rfl | rfl)
      · exact ⟨![1, 2], h12_mem, rfl⟩
      · exact ⟨![1, 5], h15_mem, rfl⟩
      · exact ⟨![1, 8], h18_mem, rfl⟩
  have hne_of_snd1 {x y : ZMod 9} (hxy : x ≠ y) :
      ghAdditiveCodeWith 3 1 1 ![1, x] ≠ ghAdditiveCodeWith 3 1 1 ![1, y] := by
    refine genRowWith_3_1_1_not_mem fun c d h ↦ ?_
    have hL0 := congrFun (congrArg Prod.fst h) ⟨0, by rw [alpha1_one_one]; decide⟩
    have hR0 := congrFun (congrArg Prod.snd h) ⟨0, by rw [alpha2_one_one]; decide⟩
    have hR1 := congrFun (congrArg Prod.snd h) ⟨1, by rw [alpha2_one_one]; decide⟩
    simp only [rowComboHomWith_fst, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      genRowWith_fst, genMatrixLeftWith_one_one, baseLeftMatrix_apply, Fin.val_zero, Fin.val_one,
      Nat.one_ne_zero, ↓reduceIte, mul_zero, mul_one, zero_add, Nat.cast_zero] at hL0
    simp only [rowComboHomWith_snd, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      genRowWith_snd, genMatrixRightWith_one_one, baseRightMatrix_apply, Fin.val_zero, Fin.val_one,
      Nat.one_ne_zero, ↓reduceIte, finCongr_apply] at hR0 hR1
    have hd0 : d = 0 := hL0
    rw [hd0, ZMod.val_zero, Nat.cast_zero, zero_mul, add_zero] at hR0 hR1
    have hc1 : c = 1 := by simpa using hR0
    rw [hc1, one_mul] at hR1
    exact hxy (by simpa using hR1.symm)
  have hne12_15 : ghAdditiveCodeWith 3 1 1 ![1, 2] ≠ ghAdditiveCodeWith 3 1 1 ![1, 5] :=
    hne_of_snd1 (by decide)
  have hne12_18 : ghAdditiveCodeWith 3 1 1 ![1, 2] ≠ ghAdditiveCodeWith 3 1 1 ![1, 8] :=
    hne_of_snd1 (by decide)
  have hne15_18 : ghAdditiveCodeWith 3 1 1 ![1, 5] ≠ ghAdditiveCodeWith 3 1 1 ![1, 8] :=
    hne_of_snd1 (by decide)
  have hcard : Nat.card {C : ZpZp2AdditiveCode 3 (alpha1 3 1 1) (alpha2 3 1 1) |
      ∃ a ∈ ternaryValidTuples, C = ghAdditiveCodeWith 3 1 1 a} = 3 := by
    rw [hset]
    let f : Fin 3 → ZpZp2AdditiveCode 3 (alpha1 3 1 1) (alpha2 3 1 1) :=
      ![ghAdditiveCodeWith 3 1 1 ![1, 2],
        ghAdditiveCodeWith 3 1 1 ![1, 5],
        ghAdditiveCodeWith 3 1 1 ![1, 8]]
    have hrange : {ghAdditiveCodeWith 3 1 1 ![1, 2],
        ghAdditiveCodeWith 3 1 1 ![1, 5],
        ghAdditiveCodeWith 3 1 1 ![1, 8]} = Set.range f := by
      ext C
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
        IsEmpty.exists_iff, or_false]
      dsimp only [f]
      tauto
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [f] at hij
      · rfl
      · exact absurd hij hne12_15
      · exact absurd hij hne12_18
      · exact absurd hij.symm hne12_15
      · rfl
      · exact absurd hij hne15_18
      · exact absurd hij.symm hne12_18
      · exact absurd hij.symm hne15_18
      · rfl
    rw [hrange, Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨hset, hne12_15, hne12_18, hne15_18, hcard⟩

/-- Example 4.1 (`main.tex:529-537`): $a = (1, 2)$ reproduces the standard starting matrix
$A_3^{1, 1}$ and code $\mathcal{H}_3^{1, 1}$, and the $9$ tuples $a \in S$ give $9$ pairwise
distinct starting matrices $A_{3, a}^{1, 1}$. -/
theorem example_section4_S_genMatrices :
    (![1, 2] : Fin 2 → ZMod 9) = standardGenTuple 3 ∧
      genMatrixRightWith 3 1 1 ![1, 2] = genMatrixRight 3 1 1 ∧
      ghAdditiveCodeWith 3 1 1 ![1, 2] = ghAdditiveCode 3 1 1 ∧
      Set.Pairwise ternaryValidTuples
        (fun a b ↦ genMatrixRightWith 3 1 1 a ≠ genMatrixRightWith 3 1 1 b) := by
  have hstd : (![1, 2] : Fin 2 → ZMod 9) = standardGenTuple 3 := by
    ext k; fin_cases k <;> simp [standardGenTuple_apply]
  refine ⟨hstd, ?_, ?_, ?_⟩
  · rw [hstd, genMatrixRightWith_standard]
  · rw [hstd, ghAdditiveCodeWith_standard]
  · intro a _ b _ hab heq
    apply hab
    ext k
    have hrow := congrFun (congrFun heq ⟨1, by decide⟩) (finCongr (alpha2_3_1_1).symm k)
    simpa [genMatrixRightWith_one_one, baseRightMatrix_apply] using hrow

/-- Example (Section 5, p. 8): explicit non-linearity witness in $H_3^{1, 1}$,
$\Phi(0, 1, 2 \mid 1, 2) + \Phi(0, 2, 1 \mid 2, 4) = (0, 0, 0, 0, 0, 0, 1, 1, 1) \notin H_3^{1, 1}$.
-/
theorem example_H3_11_nonlinear_witness :
    (fun j : Fin 9 ↦
        Coding.mixedGrayMap 3 (alpha1 3 1 1) (alpha2 3 1 1)
          (genRow 3 1 1 1) (finCongr len_3_1_1.symm j)) = ![0, 1, 2, 0, 1, 2, 0, 2, 1] ∧
      (fun j : Fin 9 ↦
        Coding.mixedGrayMap 3 (alpha1 3 1 1) (alpha2 3 1 1)
          (2 • genRow 3 1 1 1) (finCongr len_3_1_1.symm j)) = ![0, 2, 1, 0, 2, 1, 1, 2, 0] ∧
      ((fun j : Fin 9 ↦
          Coding.mixedGrayMap 3 (alpha1 3 1 1) (alpha2 3 1 1)
            (genRow 3 1 1 1) (finCongr len_3_1_1.symm j)) +
        (fun j : Fin 9 ↦
          Coding.mixedGrayMap 3 (alpha1 3 1 1) (alpha2 3 1 1)
            (2 • genRow 3 1 1 1) (finCongr len_3_1_1.symm j))) = ![0, 0, 0, 0, 0, 0, 1, 1, 1] ∧
      (fun idx : Fin (alpha1 3 1 1 + 3 * alpha2 3 1 1) ↦
        (![0, 0, 0, 0, 0, 0, 1, 1, 1] : Fin 9 → ZMod 3) (finCongr len_3_1_1 idx)) ∉
        ghLinearCode 3 1 1 := by
  have hv1 : (fun j : Fin 9 ↦
      Coding.mixedGrayMap 3 (alpha1 3 1 1) (alpha2 3 1 1)
        (genRow 3 1 1 1) (finCongr len_3_1_1.symm j)) = ![0, 1, 2, 0, 1, 2, 0, 2, 1] := by
    have h1 : (((⟨1, by decide⟩ : Fin 9) : ZMod 9).val • genRow 3 1 1 1) = genRow 3 1 1 1 :=
      one_nsmul _
    ext j
    rw [← h1, ← ghMatrixH3_3_row_eq ⟨1, by decide⟩ j, ghMatrixH3_3_def]
    fin_cases j <;> decide
  have hv2 : (fun j : Fin 9 ↦
      Coding.mixedGrayMap 3 (alpha1 3 1 1) (alpha2 3 1 1)
        (2 • genRow 3 1 1 1) (finCongr len_3_1_1.symm j)) = ![0, 2, 1, 0, 2, 1, 1, 2, 0] := by
    have h2 : (((⟨2, by decide⟩ : Fin 9) : ZMod 9).val • genRow 3 1 1 1) = 2 • genRow 3 1 1 1 :=
      rfl
    ext j
    rw [← h2, ← ghMatrixH3_3_row_eq ⟨2, by decide⟩ j, ghMatrixH3_3_def]
    fin_cases j <;> decide
  have hsum : (fun j : Fin 9 ↦
        Coding.mixedGrayMap 3 (alpha1 3 1 1) (alpha2 3 1 1)
          (genRow 3 1 1 1) (finCongr len_3_1_1.symm j)) +
      (fun j : Fin 9 ↦
        Coding.mixedGrayMap 3 (alpha1 3 1 1) (alpha2 3 1 1)
          (2 • genRow 3 1 1 1) (finCongr len_3_1_1.symm j)) = ![0, 0, 0, 0, 0, 0, 1, 1, 1] := by
    rw [hv1, hv2]; ext j; fin_cases j <;> decide
  have hnotmem : (fun idx : Fin (alpha1 3 1 1 + 3 * alpha2 3 1 1) ↦
      (![0, 0, 0, 0, 0, 0, 1, 1, 1] : Fin 9 → ZMod 3) (finCongr len_3_1_1 idx)) ∉
      ghLinearCode 3 1 1 := by
    intro hmem
    have himg : (![0, 0, 0, 0, 0, 0, 1, 1, 1] : Fin 9 → ZMod 3) ∈
        (fun c : Fin (alpha1 3 1 1 + 3 * alpha2 3 1 1) → ZMod 3 ↦
          fun j : Fin 9 ↦ c (finCongr len_3_1_1.symm j)) '' ghLinearCode 3 1 1 :=
      ⟨_, hmem, funext fun j ↦ by simp⟩
    rw [example_H3_11_ghMatrix.2.1, Coding.mem_genHadamardCode_iff, ghMatrixH3_3_def] at himg
    rcases himg with ⟨i, a, heq⟩
    have h0 := congrFun heq 0
    have h3 := congrFun heq 3
    have h6 := congrFun heq 6
    have h8 := congrFun heq 8
    fin_cases i <;> fin_cases a <;> dsimp only at h0 h3 h6 h8 <;>
      first
      | exact absurd h0 (by decide)
      | exact absurd h3 (by decide)
      | exact absurd h6 (by decide)
      | exact absurd h8 (by decide)
  exact ⟨hv1, hv2, hsum, hnotmem⟩

end Section4And5Examples

/-! ### 4. Section 6 rank, kernel dimension, and Table 1 verification -/

section Section6AndTable1

/-- Example (Section 6, Table 1, $p = 3, t = 2$): $H_3^{1, 1}$ has linear span
rank $r = 4$ and kernel dimension $k = 2$. -/
theorem example_H3_11_rank_and_kernelDim :
    Coding.codeRank (ZMod 3) (ghLinearCode 3 1 1) = 4 ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 1 1) = 2 := by
  let reidx : (Fin (alpha1 3 1 1 + 3 * alpha2 3 1 1) → ZMod 3) ≃ₗ[ZMod 3] (Fin 9 → ZMod 3) :=
    LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) (finCongr len_3_1_1.symm)
  let C9 : Set (Fin 9 → ZMod 3) := reidx '' ghLinearCode 3 1 1
  have hC9_eq : C9 = Coding.genHadamardCode ghMatrixH3_3 := example_H3_11_ghMatrix.2.1
  let b : Fin 4 → (Fin 9 → ZMod 3) :=
    ![![1, 1, 1, 1, 1, 1, 1, 1, 1],
      ![0, 1, 2, 0, 1, 2, 0, 2, 1],
      ![0, 0, 0, 1, 1, 1, 2, 2, 2],
      ![0, 0, 0, 0, 0, 0, 1, 1, 1]]
  have hspan : Submodule.span (ZMod 3) C9 = Submodule.span (ZMod 3) (Set.range b) := by
    apply le_antisymm
    · rw [Submodule.span_le, hC9_eq]
      intro v hv
      rw [Coding.mem_genHadamardCode_iff] at hv
      rcases hv with ⟨i, a, rfl⟩
      have hrow_mem : ghMatrixH3_3 i ∈ Submodule.span (ZMod 3) (Set.range b) := by
        have hdecomp : ghMatrixH3_3 i =
            match i.val with
            | 0 => 0
            | 1 => b 1
            | 2 => (2 : ZMod 3) • b 1 + b 3
            | 3 => b 2
            | 4 => b 1 + b 2
            | 5 => (2 : ZMod 3) • b 1 + b 2 + b 3
            | 6 => (2 : ZMod 3) • b 2
            | 7 => b 1 + (2 : ZMod 3) • b 2
            | _ => (2 : ZMod 3) • b 1 + (2 : ZMod 3) • b 2 + b 3 := by
          rw [ghMatrixH3_3_def]
          fin_cases i <;> (ext j; fin_cases j <;> decide)
        rw [hdecomp]
        fin_cases i <;>
          repeat
            first
            | apply Submodule.zero_mem
            | apply Submodule.add_mem
            | apply Submodule.smul_mem
            | exact Submodule.subset_span ⟨_, rfl⟩
      have hconst_mem : (fun _ : Fin 9 ↦ a) ∈ Submodule.span (ZMod 3) (Set.range b) := by
        have ha : (fun _ : Fin 9 ↦ a) = a • b 0 := by
          ext j; fin_cases j <;> simp [b]
        rw [ha]
        exact Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩)
      exact Submodule.add_mem _ hrow_mem hconst_mem
    · rw [Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      fin_cases m
      · apply Submodule.subset_span
        rw [hC9_eq, Coding.mem_genHadamardCode_iff]
        refine ⟨0, 1, ?_⟩
        rw [ghMatrixH3_3_def]; ext j; fin_cases j <;> decide
      · apply Submodule.subset_span
        rw [hC9_eq, Coding.mem_genHadamardCode_iff]
        refine ⟨1, 0, ?_⟩
        rw [ghMatrixH3_3_def]; ext j; fin_cases j <;> decide
      · apply Submodule.subset_span
        rw [hC9_eq, Coding.mem_genHadamardCode_iff]
        refine ⟨3, 0, ?_⟩
        rw [ghMatrixH3_3_def]; ext j; fin_cases j <;> decide
      · have h0 : ![0, 1, 2, 0, 1, 2, 0, 2, 1] ∈ Submodule.span (ZMod 3) C9 := by
          apply Submodule.subset_span
          rw [hC9_eq, Coding.mem_genHadamardCode_iff]
          refine ⟨1, 0, ?_⟩
          rw [ghMatrixH3_3_def]; ext j; fin_cases j <;> decide
        have h2 : ![0, 2, 1, 0, 2, 1, 1, 2, 0] ∈ Submodule.span (ZMod 3) C9 := by
          apply Submodule.subset_span
          rw [hC9_eq, Coding.mem_genHadamardCode_iff]
          refine ⟨2, 0, ?_⟩
          rw [ghMatrixH3_3_def]; ext j; fin_cases j <;> decide
        have hsum : b 3 = ![0, 1, 2, 0, 1, 2, 0, 2, 1] + ![0, 2, 1, 0, 2, 1, 1, 2, 0] := by
          ext j; fin_cases j <;> decide
        change b 3 ∈ Submodule.span (ZMod 3) C9
        rw [hsum]
        exact Submodule.add_mem _ h0 h2
  have hli : LinearIndependent (ZMod 3) b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h3 := congrFun hg 3
    have h6 := congrFun hg 6
    simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at h0 h1 h3 h6
    have hg0 : g 0 = 0 := by simpa using h0
    have hg1 : g 1 = 0 := by
      have : g 0 + g 1 = 0 := by simpa using h1
      rw [hg0, zero_add] at this; exact this
    have hg2 : g 2 = 0 := by
      have : g 0 + g 2 = 0 := by simpa using h3
      rw [hg0, zero_add] at this; exact this
    have hg3 : g 3 = 0 := by
      have : g 0 + g 2 * 2 + g 3 = 0 := by simpa using h6
      rw [hg0, hg2] at this; simpa using this
    intro i; fin_cases i <;> assumption
  have hrk : Coding.codeRank (ZMod 3) (ghLinearCode 3 1 1) = 4 := by
    have hlin_eq := Coding.codeRank_image_linearEquiv reidx (ghLinearCode 3 1 1)
    rw [← hlin_eq]
    change Coding.codeRank (ZMod 3) C9 = 4
    rw [Coding.codeRank_def, hspan, ← Finsupp.range_linearCombination,
      LinearMap.finrank_range_of_inj hli,
      (Finsupp.linearEquivFunOnFinite (ZMod 3) (ZMod 3) (Fin 4)).finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  exact ⟨hrk, codeKernelDim_ghLinearCode 3 (by decide) 1 1 le_rfl le_rfl⟩

/-- The $\mathbb{Z}_9$-linear generalized Hadamard code of type $(0, 3; 1, 1)$ and length $9$
(Table 1, row $p = 3, t = 2$), obtained as the Gray image of the subgroup of
$\mathbb{Z}_9^3$ generated by $(1, 1, 1)$ and $(0, 3, 6)$. -/
def z9LinearCode_0_3_1_1 : Set (Fin 9 → ZMod 3) :=
  Coding.mixedGrayMap 3 0 3 ''
    ((fun y : Fin 3 → ZMod 9 ↦ ((0 : Fin 0 → ZMod 3), y)) ''
      (AddSubgroup.closure ({![1, 1, 1], ![0, 3, 6]} : Set (Fin 3 → ZMod 9)) :
        Set (Fin 3 → ZMod 9)))

/-- Definitional expansion of `z9LinearCode_0_3_1_1`. -/
theorem z9LinearCode_0_3_1_1_def :
    z9LinearCode_0_3_1_1 =
      Coding.mixedGrayMap 3 0 3 ''
        ((fun y : Fin 3 → ZMod 9 ↦ ((0 : Fin 0 → ZMod 3), y)) ''
          (AddSubgroup.closure ({![1, 1, 1], ![0, 3, 6]} : Set (Fin 3 → ZMod 9)) :
            Set (Fin 3 → ZMod 9))) :=
  (rfl)

/-- Section 6 comparison at $p = 3, t = 2$ (Table 1): the $(0, 3; 1, 1)$
$\mathbb{Z}_9$-linear code has parameters $(r, k) = (3, 3)$, whereas $H_3^{1, 1}$ of type
$(3, 2; 1, 1)$ has $(r, k) = (4, 2)$; hence $H_3^{1, 1}$ is neither permutation-equivalent nor
monomially equivalent to the $\mathbb{Z}_9$-linear GH code of type $(0, 3; 1, 1)$. -/
theorem example_z9_0_3_1_1_not_equiv_H3_11 :
    Coding.codeRank (ZMod 3) z9LinearCode_0_3_1_1 = 3 ∧
      Coding.codeKernelDim 3 z9LinearCode_0_3_1_1 = 3 ∧
      (∀ e : Equiv.Perm (Fin 9),
        LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3)
          ((finCongr len_3_1_1).trans e) '' z9LinearCode_0_3_1_1 ≠
          ghLinearCode 3 1 1) ∧
      ∀ (u : Fin 9 → (ZMod 3)ˣ) (σ : Fin 9 ≃ Fin (alpha1 3 1 1 + 3 * alpha2 3 1 1)),
        TauCeti.monomialEquiv u σ '' z9LinearCode_0_3_1_1 ≠ ghLinearCode 3 1 1 := by
  let b : Fin 3 → (Fin 9 → ZMod 3) :=
    ![![1, 1, 1, 1, 1, 1, 1, 1, 1],
      ![0, 1, 2, 0, 1, 2, 0, 1, 2],
      ![0, 0, 0, 1, 1, 1, 2, 2, 2]]
  let f : ZMod 9 × ZMod 3 → Fin 3 → ZMod 9 :=
    fun cd ↦ cd.1.val • (![1, 1, 1] : Fin 3 → ZMod 9) + cd.2.val • (![0, 3, 6] : Fin 3 → ZMod 9)
  have hf_val : ∀ (c : ZMod 9) (d : ZMod 3) (i : Fin 3),
      f (c, d) i = c + (d.val : ZMod 9) * (3 * (i.val : ZMod 9)) := by
    intro c d i
    fin_cases i
    · change c.val • (1 : ZMod 9) + d.val • (0 : ZMod 9) = c + (d.val : ZMod 9) * (3 * 0)
      simp only [nsmul_eq_mul, ZMod.natCast_zmod_val]; ring
    · change c.val • (1 : ZMod 9) + d.val • (3 : ZMod 9) = c + (d.val : ZMod 9) * (3 * 1)
      simp only [nsmul_eq_mul, ZMod.natCast_zmod_val]; ring
    · change c.val • (1 : ZMod 9) + d.val • (6 : ZMod 9) = c + (d.val : ZMod 9) * (3 * 2)
      simp only [nsmul_eq_mul, ZMod.natCast_zmod_val]; ring
  have hclo : (AddSubgroup.closure ({![1, 1, 1], ![0, 3, 6]} : Set (Fin 3 → ZMod 9)) :
      Set (Fin 3 → ZMod 9)) = Set.range f := by
    apply le_antisymm
    · let S : AddSubgroup (Fin 3 → ZMod 9) :=
        { carrier := Set.range f
          zero_mem' := ⟨(0, 0), by simp [f]⟩
          add_mem' := by
            rintro _ _ ⟨⟨c₁, d₁⟩, rfl⟩ ⟨⟨c₂, d₂⟩, rfl⟩
            refine ⟨(c₁ + c₂, d₁ + d₂), ?_⟩
            ext i
            rw [Pi.add_apply, hf_val, hf_val, hf_val]
            have hd_mod : (d₁ + d₂).val * 3 % 9 = (d₁.val + d₂.val) * 3 % 9 := by
              rw [ZMod.val_add]
              omega
            have hd_cast : (((d₁ + d₂).val : ZMod 9) * 3) =
                ((d₁.val : ZMod 9) + (d₂.val : ZMod 9)) * 3 := by
              have h1 : (((d₁ + d₂).val * 3 : ℕ) : ZMod 9) =
                  (((d₁.val + d₂.val) * 3 : ℕ) : ZMod 9) := by
                rw [← ZMod.natCast_mod _ 9, hd_mod, ZMod.natCast_mod]
              simpa [Nat.cast_mul, Nat.cast_add] using h1
            symm
            calc
              c₁ + (d₁.val : ZMod 9) * (3 * (i.val : ZMod 9)) +
                  (c₂ + (d₂.val : ZMod 9) * (3 * (i.val : ZMod 9))) =
                (c₁ + c₂) + ((d₁.val : ZMod 9) + (d₂.val : ZMod 9)) * 3 * (i.val : ZMod 9) := by
                  ring
              _ = (c₁ + c₂) + ((d₁ + d₂).val : ZMod 9) * 3 * (i.val : ZMod 9) := by
                  rw [hd_cast]
              _ = (c₁ + c₂) + ((d₁ + d₂).val : ZMod 9) * (3 * (i.val : ZMod 9)) := by
                  ring
          neg_mem' := by
            rintro _ ⟨⟨c, d⟩, rfl⟩
            refine ⟨(-c, -d), ?_⟩
            ext i
            rw [Pi.neg_apply, hf_val, hf_val]
            have hd_cast : (((-d).val : ZMod 9) * 3) = -((d.val : ZMod 9) * 3) := by
              fin_cases d <;> decide
            symm
            calc
              -(c + (d.val : ZMod 9) * (3 * (i.val : ZMod 9))) =
                -c + (-((d.val : ZMod 9) * 3)) * (i.val : ZMod 9) := by ring
              _ = -c + ((-d).val : ZMod 9) * (3 * (i.val : ZMod 9)) := by
                rw [← hd_cast]; ring }
      change (AddSubgroup.closure ({![1, 1, 1], ![0, 3, 6]} : Set (Fin 3 → ZMod 9)) :
        Set (Fin 3 → ZMod 9)) ≤ (S : Set (Fin 3 → ZMod 9))
      rw [SetLike.coe_subset_coe, AddSubgroup.closure_le]
      rintro x (rfl | rfl)
      · exact ⟨(1, 0), by ext i; fin_cases i <;> decide⟩
      · exact ⟨(0, 1), by ext i; fin_cases i <;> decide⟩
    · rintro _ ⟨⟨c, d⟩, rfl⟩
      exact add_mem
        (nsmul_mem (AddSubgroup.subset_closure (by simp)) c.val)
        (nsmul_mem (AddSubgroup.subset_closure (by simp)) d.val)
  have hdecomp : ∀ (c : ZMod 9) (d : ZMod 3),
      Coding.mixedGrayMap 3 0 3 (0, f (c, d)) =
        (Coding.pAryHigh 3 c : ZMod 3) • b 0 +
          (Coding.pAryLow 3 c : ZMod 3) • b 1 + d • b 2 := by
    intro c d
    ext j
    obtain ⟨x, hx⟩ := (Coding.mixedGrayIndexEquiv 3 0 3).surjective j
    subst hx
    rcases x with c0 | ⟨k, r⟩
    · exact Fin.elim0 c0
    · have hidx : Coding.mixedGrayIndexEquiv 3 0 3 (Sum.inr (k, r)) =
          ⟨3 * k.val + r.val, by omega⟩ :=
        Fin.ext (by rw [Coding.mixedGrayIndexEquiv_inr, zero_add])
      rw [Coding.mixedGrayMap_inr, carletGrayMap_three_eval, hidx]
      simp only [Coding.pAryHigh_def, Coding.pAryLow_def]
      fin_cases c <;> fin_cases d <;> fin_cases k <;> fin_cases r <;> decide
  have hspan_eq :
      z9LinearCode_0_3_1_1 = (Submodule.span (ZMod 3) (Set.range b) : Set (Fin 9 → ZMod 3)) := by
    rw [z9LinearCode_0_3_1_1_def, hclo]
    ext x
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨c, d⟩, rfl⟩
      rw [hdecomp]
      exact Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
    · intro hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨g, rfl⟩ := hx
      let c : ZMod 9 := ((g 1).val + 3 * (g 0).val : ℕ)
      let d : ZMod 3 := g 2
      refine ⟨(c, d), ?_⟩
      rw [hdecomp]
      have h0lt : (g 0).val < 3 := ZMod.val_lt (g 0)
      have h1lt : (g 1).val < 3 := ZMod.val_lt (g 1)
      have hc_val : c.val = (g 1).val + 3 * (g 0).val :=
        ZMod.val_natCast_of_lt (by omega)
      have hhigh : (Coding.pAryHigh 3 c : ZMod 3) = g 0 := by
        rw [Coding.pAryHigh_def, hc_val,
          show (g 1).val + 3 * (g 0).val = (g 1).val + (g 0).val * 3 by ring,
          Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt h1lt, zero_add,
          ZMod.natCast_zmod_val]
      have hlow : (Coding.pAryLow 3 c : ZMod 3) = g 1 := by
        rw [Coding.pAryLow_def, hc_val,
          show (g 1).val + 3 * (g 0).val = (g 1).val + (g 0).val * 3 by ring,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1lt, ZMod.natCast_zmod_val]
      rw [hhigh, hlow, Fin.sum_univ_three]
  have hli : LinearIndependent (ZMod 3) b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h3 := congrFun hg 3
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h3
    have hg0 : g 0 = 0 := by simpa using h0
    have hg1 : g 1 = 0 := by
      have : g 0 + g 1 = 0 := by simpa using h1
      rw [hg0, zero_add] at this; exact this
    have hg2 : g 2 = 0 := by
      have : g 0 + g 2 = 0 := by simpa using h3
      rw [hg0, zero_add] at this; exact this
    intro i; fin_cases i <;> assumption
  have hlin : Coding.IsLinearCode (ZMod 3) z9LinearCode_0_3_1_1 :=
    (Coding.isLinearCode_def (ZMod 3) z9LinearCode_0_3_1_1).mpr
      ⟨Submodule.span (ZMod 3) (Set.range b), hspan_eq.symm⟩
  have hrk : Coding.codeRank (ZMod 3) z9LinearCode_0_3_1_1 = 3 := by
    rw [Coding.codeRank_def, hspan_eq, Submodule.span_span, ← Finsupp.range_linearCombination,
      LinearMap.finrank_range_of_inj hli,
      (Finsupp.linearEquivFunOnFinite (ZMod 3) (ZMod 3) (Fin 3)).finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hkdim : Coding.codeKernelDim 3 z9LinearCode_0_3_1_1 = 3 := by
    rw [← Coding.codeRank_eq_codeKernelDim_of_isLinearCode hlin, hrk]
  have hne_mon : ∀ (u : Fin 9 → (ZMod 3)ˣ) (σ : Fin 9 ≃ Fin (alpha1 3 1 1 + 3 * alpha2 3 1 1)),
      TauCeti.monomialEquiv u σ '' z9LinearCode_0_3_1_1 ≠ ghLinearCode 3 1 1 := by
    intro u σ heq
    have hdim := congrArg (Coding.codeKernelDim 3) heq
    rw [Coding.codeKernelDim_image_monomialEquiv, hkdim,
      example_H3_11_rank_and_kernelDim.2] at hdim
    omega
  have hne_perm : ∀ e : Equiv.Perm (Fin 9),
      LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3)
        ((finCongr len_3_1_1).trans e) '' z9LinearCode_0_3_1_1 ≠
        ghLinearCode 3 1 1 := by
    intro e heq
    have hdim := congrArg (Coding.codeKernelDim 3) heq
    rw [Coding.codeKernelDim_image_linearEquiv, hkdim, example_H3_11_rank_and_kernelDim.2] at hdim
    omega
  exact ⟨hrk, hkdim, hne_perm, hne_mon⟩

/-- Table 1 (`main.tex:588-633`): verification of the type $(\alpha_1, \alpha_2; t_1, t_2)$,
generalized Hadamard property, non-linearity, and kernel dimension $k = t_1 + t_2$ for all
$\mathbb{Z}_3\mathbb{Z}_9$-linear GH codes with $\alpha_1 \neq 0$ and $2 \le t \le 8$. -/
theorem table1_ternary_types_and_kernelDims :
    -- t = 2: (3, 2; 1, 1), k = 2
    (alpha1 3 1 1 = 3 ∧ alpha2 3 1 1 = 2 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 1 1) (alpha2 3 1 1) 1 1 (ghAdditiveCode 3 1 1) ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 1 1) = 2) ∧
    -- t = 3: (9, 6; 1, 2), k = 3
    (alpha1 3 1 2 = 9 ∧ alpha2 3 1 2 = 6 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 1 2) (alpha2 3 1 2) 1 2 (ghAdditiveCode 3 1 2) ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 1 2) = 3) ∧
    -- t = 4: (27, 18; 1, 3), k = 4 and (9, 24; 2, 1), k = 3
    (alpha1 3 1 3 = 27 ∧ alpha2 3 1 3 = 18 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 1 3) (alpha2 3 1 3) 1 3 (ghAdditiveCode 3 1 3) ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 1 3) = 4) ∧
    (alpha1 3 2 1 = 9 ∧ alpha2 3 2 1 = 24 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 2 1) (alpha2 3 2 1) 2 1 (ghAdditiveCode 3 2 1) ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 2 1) = 3) ∧
    -- t = 5: (81, 54; 1, 4), k = 5 and (27, 72; 2, 2), k = 4
    (alpha1 3 1 4 = 81 ∧ alpha2 3 1 4 = 54 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 1 4) (alpha2 3 1 4) 1 4 (ghAdditiveCode 3 1 4) ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 1 4) = 5) ∧
    (alpha1 3 2 2 = 27 ∧ alpha2 3 2 2 = 72 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 2 2) (alpha2 3 2 2) 2 2 (ghAdditiveCode 3 2 2) ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 2 2) = 4) ∧
    -- t = 6: (243, 162; 1, 5), k = 6; (81, 216; 2, 3), k = 5; (27, 234; 3, 1), k = 4
    (alpha1 3 1 5 = 243 ∧ alpha2 3 1 5 = 162 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 1 5) (alpha2 3 1 5) 1 5 (ghAdditiveCode 3 1 5) ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 1 5) = 6) ∧
    (alpha1 3 2 3 = 81 ∧ alpha2 3 2 3 = 216 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 2 3) (alpha2 3 2 3) 2 3 (ghAdditiveCode 3 2 3) ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 2 3) = 5) ∧
    (alpha1 3 3 1 = 27 ∧ alpha2 3 3 1 = 234 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 3 1) (alpha2 3 3 1) 3 1 (ghAdditiveCode 3 3 1) ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 3 1) = 4) ∧
    -- t = 7: (729, 486; 1, 6), k = 7; (243, 648; 2, 4), k = 6; (81, 702; 3, 2), k = 5
    (alpha1 3 1 6 = 729 ∧ alpha2 3 1 6 = 486 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 1 6) (alpha2 3 1 6) 1 6 (ghAdditiveCode 3 1 6) ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 1 6) = 7) ∧
    (alpha1 3 2 4 = 243 ∧ alpha2 3 2 4 = 648 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 2 4) (alpha2 3 2 4) 2 4 (ghAdditiveCode 3 2 4) ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 2 4) = 6) ∧
    (alpha1 3 3 2 = 81 ∧ alpha2 3 3 2 = 702 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 3 2) (alpha2 3 3 2) 3 2 (ghAdditiveCode 3 3 2) ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 3 2) = 5) ∧
    -- t = 8: (2187, 1458; 1, 7), k = 8; (729, 1944; 2, 5), k = 7;
    --        (243, 2106; 3, 3), k = 6; (81, 2160; 4, 1), k = 5
    (alpha1 3 1 7 = 2187 ∧ alpha2 3 1 7 = 1458 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 1 7) (alpha2 3 1 7) 1 7 (ghAdditiveCode 3 1 7) ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 1 7) = 8) ∧
    (alpha1 3 2 5 = 729 ∧ alpha2 3 2 5 = 1944 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 2 5) (alpha2 3 2 5) 2 5 (ghAdditiveCode 3 2 5) ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 2 5) = 7) ∧
    (alpha1 3 3 3 = 243 ∧ alpha2 3 3 3 = 2106 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 3 3) (alpha2 3 3 3) 3 3 (ghAdditiveCode 3 3 3) ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 3 3) = 6) ∧
    (alpha1 3 4 1 = 81 ∧ alpha2 3 4 1 = 2160 ∧
      IsZpZp2AdditiveGHCodeOfType 3 (alpha1 3 4 1) (alpha2 3 4 1) 4 1 (ghAdditiveCode 3 4 1) ∧
      Coding.codeKernelDim 3 (ghLinearCode 3 4 1) = 5) :=
  ⟨⟨by rw [alpha1_def]; decide, by rw [alpha2_def]; decide,
      isZpZp2AdditiveGHCodeOfType_ghAdditiveCode (p := 3) 1 1 (by decide) (by decide),
      codeKernelDim_ghLinearCode 3 (by decide) 1 1 (by decide) (by decide)⟩,
    ⟨by rw [alpha1_def]; decide, by rw [alpha2_def]; decide,
      isZpZp2AdditiveGHCodeOfType_ghAdditiveCode (p := 3) 1 2 (by decide) (by decide),
      codeKernelDim_ghLinearCode 3 (by decide) 1 2 (by decide) (by decide)⟩,
    ⟨by rw [alpha1_def]; decide, by rw [alpha2_def]; decide,
      isZpZp2AdditiveGHCodeOfType_ghAdditiveCode (p := 3) 1 3 (by decide) (by decide),
      codeKernelDim_ghLinearCode 3 (by decide) 1 3 (by decide) (by decide)⟩,
    ⟨by rw [alpha1_def]; decide, by rw [alpha2_def]; decide,
      isZpZp2AdditiveGHCodeOfType_ghAdditiveCode (p := 3) 2 1 (by decide) (by decide),
      codeKernelDim_ghLinearCode 3 (by decide) 2 1 (by decide) (by decide)⟩,
    ⟨by rw [alpha1_def]; decide, by rw [alpha2_def]; decide,
      isZpZp2AdditiveGHCodeOfType_ghAdditiveCode (p := 3) 1 4 (by decide) (by decide),
      codeKernelDim_ghLinearCode 3 (by decide) 1 4 (by decide) (by decide)⟩,
    ⟨by rw [alpha1_def]; decide, by rw [alpha2_def]; decide,
      isZpZp2AdditiveGHCodeOfType_ghAdditiveCode (p := 3) 2 2 (by decide) (by decide),
      codeKernelDim_ghLinearCode 3 (by decide) 2 2 (by decide) (by decide)⟩,
    ⟨by rw [alpha1_def]; decide, by rw [alpha2_def]; decide,
      isZpZp2AdditiveGHCodeOfType_ghAdditiveCode (p := 3) 1 5 (by decide) (by decide),
      codeKernelDim_ghLinearCode 3 (by decide) 1 5 (by decide) (by decide)⟩,
    ⟨by rw [alpha1_def]; decide, by rw [alpha2_def]; decide,
      isZpZp2AdditiveGHCodeOfType_ghAdditiveCode (p := 3) 2 3 (by decide) (by decide),
      codeKernelDim_ghLinearCode 3 (by decide) 2 3 (by decide) (by decide)⟩,
    ⟨by rw [alpha1_def]; decide, by rw [alpha2_def]; decide,
      isZpZp2AdditiveGHCodeOfType_ghAdditiveCode (p := 3) 3 1 (by decide) (by decide),
      codeKernelDim_ghLinearCode 3 (by decide) 3 1 (by decide) (by decide)⟩,
    ⟨by rw [alpha1_def]; decide, by rw [alpha2_def]; decide,
      isZpZp2AdditiveGHCodeOfType_ghAdditiveCode (p := 3) 1 6 (by decide) (by decide),
      codeKernelDim_ghLinearCode 3 (by decide) 1 6 (by decide) (by decide)⟩,
    ⟨by rw [alpha1_def]; decide, by rw [alpha2_def]; decide,
      isZpZp2AdditiveGHCodeOfType_ghAdditiveCode (p := 3) 2 4 (by decide) (by decide),
      codeKernelDim_ghLinearCode 3 (by decide) 2 4 (by decide) (by decide)⟩,
    ⟨by rw [alpha1_def]; decide, by rw [alpha2_def]; decide,
      isZpZp2AdditiveGHCodeOfType_ghAdditiveCode (p := 3) 3 2 (by decide) (by decide),
      codeKernelDim_ghLinearCode 3 (by decide) 3 2 (by decide) (by decide)⟩,
    ⟨by rw [alpha1_def]; decide, by rw [alpha2_def]; decide,
      isZpZp2AdditiveGHCodeOfType_ghAdditiveCode (p := 3) 1 7 (by decide) (by decide),
      codeKernelDim_ghLinearCode 3 (by decide) 1 7 (by decide) (by decide)⟩,
    ⟨by rw [alpha1_def]; decide, by rw [alpha2_def]; decide,
      isZpZp2AdditiveGHCodeOfType_ghAdditiveCode (p := 3) 2 5 (by decide) (by decide),
      codeKernelDim_ghLinearCode 3 (by decide) 2 5 (by decide) (by decide)⟩,
    ⟨by rw [alpha1_def]; decide, by rw [alpha2_def]; decide,
      isZpZp2AdditiveGHCodeOfType_ghAdditiveCode (p := 3) 3 3 (by decide) (by decide),
      codeKernelDim_ghLinearCode 3 (by decide) 3 3 (by decide) (by decide)⟩,
    ⟨by rw [alpha1_def]; decide, by rw [alpha2_def]; decide,
      isZpZp2AdditiveGHCodeOfType_ghAdditiveCode (p := 3) 4 1 (by decide) (by decide),
      codeKernelDim_ghLinearCode 3 (by decide) 4 1 (by decide) (by decide)⟩⟩

end Section6AndTable1

end Papers.arxiv_2203_15657
