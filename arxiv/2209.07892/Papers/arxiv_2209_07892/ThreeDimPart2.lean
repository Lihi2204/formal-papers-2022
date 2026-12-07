module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Mancini, "Biderivations of
   low-dimensional Leibniz algebras", arXiv:2209.07892, https://arxiv.org/abs/2209.07892v3, DOI:
   https://doi.org/10.1007/978-3-031-32707-0_8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07892.ThreeDimPart1
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Biderivations of Three-Dimensional Right Leibniz Algebras (Part 2: `L₈`–`L₁₅` & Theorem 3.2)

This module formalizes the remaining seven cases (`L₈`, `L₉`, `L₁₀`, `L₁₂(α)` for `α ≠ 0`, `L₁₃`,
`L₁₄`, `L₁₅`) of Theorem 3.2 in Section 3.2 of Mancini (2022), and assembles the complete
classification theorem `theorem_3_2_classification` for all thirteen non-isomorphic
three-dimensional right Leibniz algebras over a field `F` with `char(F) ≠ 2`.

## Main declarations

- `threeDimL8_isBiderMatrix_iff`, `threeDimL8_bideriv_iff`: classification of `Bider(L₈)`.
- `threeDimL9_isBiderMatrix_iff`, `threeDimL9_bideriv_iff`: classification of `Bider(L₉)`.
- `threeDimL10_isBiderMatrix_iff`, `threeDimL10_bideriv_iff`: classification of `Bider(L₁₀)`.
- `threeDimL12_isBiderMatrix_iff`, `threeDimL12_bideriv_iff`: classification of `Bider(L₁₂(α))`.
- `threeDimL13_isBiderMatrix_iff`, `threeDimL13_bideriv_iff`: classification of `Bider(L₁₃)`.
- `threeDimL14_isBiderMatrix_iff`, `threeDimL14_bideriv_iff`: classification of `Bider(L₁₄)`.
- `threeDimL15_isBiderMatrix_iff`, `threeDimL15_bideriv_iff`: classification of `Bider(L₁₅)`.
- `theorem_3_2_classification`: unified Theorem 3.2 combining all thirteen cases.

## Source correspondence

- `Biderivations_of_low-dimensional_Leibniz_algebras.tex`, lines 429–572 (Theorem 3.2, items 7–13
  and full statement): all declarations in this module.

## Formalization notes

- **Theorem 3.2, `L₈` (`lines 501–510`)**: In `Bider(L₈)`, the anti-derivation entries `D₁₂ = u`
  and `D₁₃ = v` are free parameters independent of `d₁₂ = z` and `d₁₃ = t` (whereas the source
  couples `D₁₂ = z` and `D₁₃ = t`).
- **Theorem 3.2, `L₁₃` (`lines 541–550`)**: In `Bider(L₁₃)`, the top-left `2 × 2` block of `d` is
  an arbitrary matrix `Matrix.of ![![x, u], ![v, y]]` (`gl₂(F)`), whereas the source omits the
  off-diagonal entries `u, v`. See `Papers/arxiv_2209_07892/README.md`.
-/

public section

namespace Papers.arxiv_2209_07892

open Matrix

section MatrixHelpers2

private theorem eq_mat3' {F : Type*} (M : Matrix (Fin 3) (Fin 3) F) :
    M = Matrix.of ![![M 0 0, M 0 1, M 0 2],
                    ![M 1 0, M 1 1, M 1 2],
                    ![M 2 0, M 2 1, M 2 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

end MatrixHelpers2

section ThreeDimPart2

variable {F : Type*} [Field F] [NeZero (2 : F)]

private lemma two_ne_zero_3d2 : (2 : F) ≠ 0 := NeZero.ne (2 : F)

/-! ### Case 7: `L₈` -/

omit [NeZero (2 : F)] in
/-- Repaired matrix characterization of `Bider(L₈)` (Theorem 3.2, item 7, lines 501–510). -/
theorem threeDimL8_isBiderMatrix_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    IsBiderMatrix (threeDimL8Table F) M N ↔
      ∃ x y z t u v a : F,
        M = Matrix.of ![![x + y, z, t],
                        ![0,     x, 0],
                        ![0,     0, y]] ∧
        N = Matrix.of ![![0, u, v],
                        ![0, 0, a],
                        ![0, 0, y]] := by
  constructor
  · rintro ⟨hDer, hAnti, hCompat⟩
    have hd120 : M 0 0 = M 1 1 + M 2 2 := by
      simpa [threeDimL8Table_apply, Fin.sum_univ_three] using hDer 1 2 0
    have hd121 : M 1 0 = 0 := by
      simpa [threeDimL8Table_apply, Fin.sum_univ_three] using hDer 1 2 1
    have hd122 : M 2 0 = 0 := by
      simpa [threeDimL8Table_apply, Fin.sum_univ_three] using hDer 1 2 2
    have hd110 : 0 = M 2 1 := by
      simpa [threeDimL8Table_apply, Fin.sum_univ_three] using hDer 1 1 0
    have hd220 : 0 = M 1 2 := by
      simpa [threeDimL8Table_apply, Fin.sum_univ_three] using hDer 2 2 0
    have ha120 : N 0 0 = N 1 1 := by
      simpa [threeDimL8Table_apply, Fin.sum_univ_three] using hAnti 1 2 0
    have ha210 : 0 = -N 1 1 := by
      simpa [threeDimL8Table_apply, Fin.sum_univ_three] using hAnti 2 1 0
    have ha121 : N 1 0 = 0 := by
      simpa [threeDimL8Table_apply, Fin.sum_univ_three] using hAnti 1 2 1
    have ha122 : N 2 0 = 0 := by
      simpa [threeDimL8Table_apply, Fin.sum_univ_three] using hAnti 1 2 2
    have hc110 : M 2 1 = N 2 1 := by
      simpa [threeDimL8Table_apply, Fin.sum_univ_three] using hCompat 1 1 0
    have hc120 : M 2 2 = N 2 2 := by
      simpa [threeDimL8Table_apply, Fin.sum_univ_three] using hCompat 1 2 0
    have hM00 : M 0 0 = M 1 1 + M 2 2 := by linear_combination hd120
    have hM10 : M 1 0 = 0 := hd121
    have hM20 : M 2 0 = 0 := hd122
    have hM21 : M 2 1 = 0 := hd110.symm
    have hM12 : M 1 2 = 0 := hd220.symm
    have hN11 : N 1 1 = 0 := by linear_combination ha210
    have hN00 : N 0 0 = 0 := by rw [ha120, hN11]
    have hN10 : N 1 0 = 0 := ha121
    have hN20 : N 2 0 = 0 := ha122
    have hN21 : N 2 1 = 0 := by linear_combination -hc110 + hM21
    have hN22 : N 2 2 = M 2 2 := by linear_combination -hc120
    refine ⟨M 1 1, M 2 2, M 0 1, M 0 2, N 0 1, N 0 2, N 1 2, ?_, ?_⟩
    · rw [eq_mat3' M, hM00, hM10, hM12, hM20, hM21]; simp
    · rw [eq_mat3' N, hN00, hN10, hN11, hN20, hN21, hN22]; simp
  · rintro ⟨x, y, z, t, u, v, a, rfl, rfl⟩
    refine ⟨fun i j l ↦ ?_, fun i j l ↦ ?_, fun i j l ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL8Table_apply]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL8Table_apply]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL8Table_apply]

omit [NeZero (2 : F)] in
/-- Biderivation classification for `L₈` (Theorem 3.2, item 7). -/
theorem threeDimL8_bideriv_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL8Table F)),
      (biderMatrixEquiv (threeDimL8Table F) b).1 = (M, N)) ↔
      ∃ x y z t u v a : F,
        M = Matrix.of ![![x + y, z, t],
                        ![0,     x, 0],
                        ![0,     0, y]] ∧
        N = Matrix.of ![![0, u, v],
                        ![0, 0, a],
                        ![0, 0, y]] :=
  (exists_biderMatrixEquiv_iff (threeDimL8Table F) M N).trans (threeDimL8_isBiderMatrix_iff M N)

/-! ### Case 8: `L₉` -/

/-- Matrix characterization of `Bider(L₉)` (Theorem 3.2, item 8, lines 511–520). -/
theorem threeDimL9_isBiderMatrix_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    IsBiderMatrix (threeDimL9Table F) M N ↔
      ∃ x y a b : F,
        M = Matrix.of ![![x, y, 0],
                        ![y, x, 0],
                        ![0, 0, 0]] ∧
        N = Matrix.of ![![0, 0, a],
                        ![0, 0, b],
                        ![0, 0, 0]] := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_3d2
  constructor
  · rintro ⟨hDer, hAnti, hCompat⟩
    have hd021 : M 1 1 = M 0 0 + M 2 2 := by
      simpa [threeDimL9Table_apply, Fin.sum_univ_three] using hDer 0 2 1
    have hd120 : M 0 0 = M 1 1 + M 2 2 := by
      simpa [threeDimL9Table_apply, Fin.sum_univ_three] using hDer 1 2 0
    have hd020 : M 0 1 = M 1 0 := by
      simpa [threeDimL9Table_apply, Fin.sum_univ_three] using hDer 0 2 0
    have hd022 : M 2 1 = 0 := by
      simpa [threeDimL9Table_apply, Fin.sum_univ_three] using hDer 0 2 2
    have hd122 : M 2 0 = 0 := by
      simpa [threeDimL9Table_apply, Fin.sum_univ_three] using hDer 1 2 2
    have hd220 : 0 = M 1 2 := by
      simpa [threeDimL9Table_apply, Fin.sum_univ_three] using hDer 2 2 0
    have hd221 : 0 = M 0 2 := by
      simpa [threeDimL9Table_apply, Fin.sum_univ_three] using hDer 2 2 1
    have ha022 : N 2 1 = 0 := by
      simpa [threeDimL9Table_apply, Fin.sum_univ_three] using hAnti 0 2 2
    have ha122 : N 2 0 = 0 := by
      simpa [threeDimL9Table_apply, Fin.sum_univ_three] using hAnti 1 2 2
    have ha021 : N 1 1 = N 0 0 := by
      simpa [threeDimL9Table_apply, Fin.sum_univ_three] using hAnti 0 2 1
    have ha201 : N 0 0 = 0 := by
      simpa [threeDimL9Table_apply, Fin.sum_univ_three] using hAnti 2 0 1
    have ha200 : N 1 0 = 0 := by
      simpa [threeDimL9Table_apply, Fin.sum_univ_three] using hAnti 2 0 0
    have ha211 : N 0 1 = 0 := by
      simpa [threeDimL9Table_apply, Fin.sum_univ_three] using hAnti 2 1 1
    have hc021 : M 2 2 = N 2 2 := by
      simpa [threeDimL9Table_apply, Fin.sum_univ_three] using hCompat 0 2 1
    have hM22 : M 2 2 = 0 := mul_left_cancel₀ h2 (by linear_combination -hd021 - hd120)
    have hM11 : M 1 1 = M 0 0 := by linear_combination hd021 + hM22
    have hM01 : M 0 1 = M 1 0 := hd020
    have hM21 : M 2 1 = 0 := hd022
    have hM20 : M 2 0 = 0 := hd122
    have hM12 : M 1 2 = 0 := hd220.symm
    have hM02 : M 0 2 = 0 := hd221.symm
    have hN21 : N 2 1 = 0 := ha022
    have hN20 : N 2 0 = 0 := ha122
    have hN00 : N 0 0 = 0 := ha201
    have hN11 : N 1 1 = 0 := by linear_combination ha021 + hN00
    have hN10 : N 1 0 = 0 := ha200
    have hN01 : N 0 1 = 0 := ha211
    have hN22 : N 2 2 = 0 := by linear_combination -hc021 + hM22
    refine ⟨M 0 0, M 1 0, N 0 2, N 1 2, ?_, ?_⟩
    · rw [eq_mat3' M, hM01, hM02, hM11, hM12, hM20, hM21, hM22]; simp
    · rw [eq_mat3' N, hN00, hN01, hN10, hN11, hN20, hN21, hN22]; simp
  · rintro ⟨x, y, a, b, rfl, rfl⟩
    refine ⟨fun i j l ↦ ?_, fun i j l ↦ ?_, fun i j l ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL9Table_apply]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL9Table_apply]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL9Table_apply]

/-- Biderivation classification for `L₉` (Theorem 3.2, item 8). -/
theorem threeDimL9_bideriv_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL9Table F)),
      (biderMatrixEquiv (threeDimL9Table F) b).1 = (M, N)) ↔
      ∃ x y a b : F,
        M = Matrix.of ![![x, y, 0],
                        ![y, x, 0],
                        ![0, 0, 0]] ∧
        N = Matrix.of ![![0, 0, a],
                        ![0, 0, b],
                        ![0, 0, 0]] :=
  (exists_biderMatrixEquiv_iff (threeDimL9Table F) M N).trans (threeDimL9_isBiderMatrix_iff M N)

/-! ### Case 9: `L₁₀` -/

/-- Matrix characterization of `Bider(L₁₀)` (Theorem 3.2, item 9, lines 521–530). -/
theorem threeDimL10_isBiderMatrix_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    IsBiderMatrix (threeDimL10Table F) M N ↔
      ∃ x y a b : F,
        M = Matrix.of ![![x, -y, 0],
                        ![y, x,  0],
                        ![0, 0,  0]] ∧
        N = Matrix.of ![![0, 0, a],
                        ![0, 0, b],
                        ![0, 0, 0]] := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_3d2
  constructor
  · rintro ⟨hDer, hAnti, hCompat⟩
    have hd021 : M 1 1 = M 0 0 + M 2 2 := by
      simpa [threeDimL10Table_apply, Fin.sum_univ_three] using hDer 0 2 1
    have hd120 : -M 0 0 = -M 1 1 + -M 2 2 := by
      simpa [threeDimL10Table_apply, Fin.sum_univ_three] using hDer 1 2 0
    have hd020 : M 0 1 = -M 1 0 := by
      simpa [threeDimL10Table_apply, Fin.sum_univ_three] using hDer 0 2 0
    have hd022 : M 2 1 = 0 := by
      simpa [threeDimL10Table_apply, Fin.sum_univ_three] using hDer 0 2 2
    have hd122 : M 2 0 = 0 := by
      simpa [threeDimL10Table_apply, Fin.sum_univ_three] using hDer 1 2 2
    have hd220 : 0 = -M 1 2 := by
      simpa [threeDimL10Table_apply, Fin.sum_univ_three] using hDer 2 2 0
    have hd221 : 0 = M 0 2 := by
      simpa [threeDimL10Table_apply, Fin.sum_univ_three] using hDer 2 2 1
    have ha022 : N 2 1 = 0 := by
      simpa [threeDimL10Table_apply, Fin.sum_univ_three] using hAnti 0 2 2
    have ha122 : N 2 0 = 0 := by
      simpa [threeDimL10Table_apply, Fin.sum_univ_three] using hAnti 1 2 2
    have ha021 : N 1 1 = N 0 0 := by
      simpa [threeDimL10Table_apply, Fin.sum_univ_three] using hAnti 0 2 1
    have ha201 : N 0 0 = 0 := by
      simpa [threeDimL10Table_apply, Fin.sum_univ_three] using hAnti 2 0 1
    have ha200 : 0 = N 1 0 := by
      simpa [threeDimL10Table_apply, Fin.sum_univ_three] using hAnti 2 0 0
    have ha211 : N 0 1 = 0 := by
      simpa [threeDimL10Table_apply, Fin.sum_univ_three] using hAnti 2 1 1
    have hc021 : M 2 2 = N 2 2 := by
      simpa [threeDimL10Table_apply, Fin.sum_univ_three] using hCompat 0 2 1
    have hM22 : M 2 2 = 0 := mul_left_cancel₀ h2 (by linear_combination -hd021 + hd120)
    have hM11 : M 1 1 = M 0 0 := by linear_combination hd021 + hM22
    have hM01 : M 0 1 = -M 1 0 := hd020
    have hM21 : M 2 1 = 0 := hd022
    have hM20 : M 2 0 = 0 := hd122
    have hM12 : M 1 2 = 0 := by linear_combination hd220
    have hM02 : M 0 2 = 0 := hd221.symm
    have hN21 : N 2 1 = 0 := ha022
    have hN20 : N 2 0 = 0 := ha122
    have hN00 : N 0 0 = 0 := ha201
    have hN11 : N 1 1 = 0 := by linear_combination ha021 + hN00
    have hN10 : N 1 0 = 0 := ha200.symm
    have hN01 : N 0 1 = 0 := ha211
    have hN22 : N 2 2 = 0 := by linear_combination -hc021 + hM22
    refine ⟨M 0 0, M 1 0, N 0 2, N 1 2, ?_, ?_⟩
    · rw [eq_mat3' M, hM01, hM02, hM11, hM12, hM20, hM21, hM22]; simp
    · rw [eq_mat3' N, hN00, hN01, hN10, hN11, hN20, hN21, hN22]; simp
  · rintro ⟨x, y, a, b, rfl, rfl⟩
    refine ⟨fun i j l ↦ ?_, fun i j l ↦ ?_, fun i j l ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL10Table_apply]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL10Table_apply]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL10Table_apply]

/-- Biderivation classification for `L₁₀` (Theorem 3.2, item 9). -/
theorem threeDimL10_bideriv_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL10Table F)),
      (biderMatrixEquiv (threeDimL10Table F) b).1 = (M, N)) ↔
      ∃ x y a b : F,
        M = Matrix.of ![![x, -y, 0],
                        ![y, x,  0],
                        ![0, 0,  0]] ∧
        N = Matrix.of ![![0, 0, a],
                        ![0, 0, b],
                        ![0, 0, 0]] :=
  (exists_biderMatrixEquiv_iff (threeDimL10Table F) M N).trans (threeDimL10_isBiderMatrix_iff M N)

/-! ### Case 10: `L₁₂(α)` (`α ≠ 0`) -/

/-- Matrix characterization of `Bider(L₁₂(α))` for `α ≠ 0` (Theorem 3.2, item 10, lines 531–540). -/
theorem threeDimL12_isBiderMatrix_iff {α : F} (hα : α ≠ 0)
    (M N : Matrix (Fin 3) (Fin 3) F) :
    IsBiderMatrix (threeDimL12Table F α) M N ↔
      ∃ x y a b : F,
        M = Matrix.of ![![x, α * y, 0],
                        ![y, x + y, 0],
                        ![0, 0,     0]] ∧
        N = Matrix.of ![![0, 0, a],
                        ![0, 0, b],
                        ![0, 0, 0]] := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_3d2
  constructor
  · rintro ⟨hDer, hAnti, hCompat⟩
    have hd022 : M 2 1 = 0 := by
      simpa [threeDimL12Table_apply, Fin.sum_univ_three] using hDer 0 2 2
    have hd122 : α * M 2 0 + M 2 1 = 0 := by
      simpa [threeDimL12Table_apply, Fin.sum_univ_three] using hDer 1 2 2
    have hd020 : M 0 1 = M 1 0 * α := by
      simpa [threeDimL12Table_apply, Fin.sum_univ_three] using hDer 0 2 0
    have hd021 : M 1 1 = M 0 0 + M 1 0 + M 2 2 := by
      simpa [threeDimL12Table_apply, Fin.sum_univ_three] using hDer 0 2 1
    have hd120 : α * M 0 0 + M 0 1 = M 1 1 * α + M 2 2 * α := by
      simpa [threeDimL12Table_apply, Fin.sum_univ_three] using hDer 1 2 0
    have hd220 : 0 = M 1 2 * α := by
      simpa [threeDimL12Table_apply, Fin.sum_univ_three] using hDer 2 2 0
    have hd221 : 0 = M 0 2 + M 1 2 := by
      simpa [threeDimL12Table_apply, Fin.sum_univ_three] using hDer 2 2 1
    have ha022 : N 2 1 = 0 := by
      simpa [threeDimL12Table_apply, Fin.sum_univ_three] using hAnti 0 2 2
    have ha122 : α * N 2 0 + N 2 1 = 0 := by
      simpa [threeDimL12Table_apply, Fin.sum_univ_three] using hAnti 1 2 2
    have ha200 : 0 = N 1 0 * α := by
      simpa [threeDimL12Table_apply, Fin.sum_univ_three] using hAnti 2 0 0
    have ha201 : 0 = -N 1 0 + -N 0 0 := by
      simpa [threeDimL12Table_apply, Fin.sum_univ_three] using hAnti 2 0 1
    have ha210 : 0 = N 1 1 * α := by
      simpa [threeDimL12Table_apply, Fin.sum_univ_three] using hAnti 2 1 0
    have ha211 : 0 = -N 1 1 + -N 0 1 := by
      simpa [threeDimL12Table_apply, Fin.sum_univ_three] using hAnti 2 1 1
    have ha021 : N 1 1 = N 0 0 + N 1 0 := by
      simpa [threeDimL12Table_apply, Fin.sum_univ_three] using hAnti 0 2 1
    have hc021 : M 2 2 = N 2 2 := by
      simpa [threeDimL12Table_apply, Fin.sum_univ_three] using hCompat 0 2 1
    have hM21 : M 2 1 = 0 := hd022
    have hM20 : M 2 0 = 0 := mul_left_cancel₀ hα (by linear_combination hd122 - hM21)
    have hM01 : M 0 1 = α * M 1 0 := by linear_combination hd020
    have hM22 : M 2 2 = 0 :=
      mul_left_cancel₀ (mul_ne_zero h2 hα) (by linear_combination -α * hd021 - hd120 + hM01)
    have hM11 : M 1 1 = M 0 0 + M 1 0 := by linear_combination hd021 + hM22
    have hM12 : M 1 2 = 0 := mul_left_cancel₀ hα (by linear_combination -hd220)
    have hM02 : M 0 2 = 0 := by linear_combination -hd221 - hM12
    have hN21 : N 2 1 = 0 := ha022
    have hN20 : N 2 0 = 0 := mul_left_cancel₀ hα (by linear_combination ha122 - hN21)
    have hN10 : N 1 0 = 0 := mul_left_cancel₀ hα (by linear_combination -ha200)
    have hN00 : N 0 0 = 0 := by linear_combination ha201 - hN10
    have hN11 : N 1 1 = 0 := mul_left_cancel₀ hα (by linear_combination -ha210)
    have hN01 : N 0 1 = 0 := by linear_combination ha211 - hN11
    have hN22 : N 2 2 = 0 := by linear_combination -hc021 + hM22
    refine ⟨M 0 0, M 1 0, N 0 2, N 1 2, ?_, ?_⟩
    · rw [eq_mat3' M, hM01, hM02, hM11, hM12, hM20, hM21, hM22]; simp
    · rw [eq_mat3' N, hN00, hN01, hN10, hN11, hN20, hN21, hN22]; simp
  · rintro ⟨x, y, a, b, rfl, rfl⟩
    refine ⟨fun i j l ↦ ?_, fun i j l ↦ ?_, fun i j l ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL12Table_apply, Fin.sum_univ_three] <;> ring
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL12Table_apply, Fin.sum_univ_three]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL12Table_apply]

/-- Biderivation classification for `L₁₂(α)` when `α ≠ 0` (Theorem 3.2, item 10). -/
theorem threeDimL12_bideriv_iff {α : F} (hα : α ≠ 0) (M N : Matrix (Fin 3) (Fin 3) F) :
    (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL12Table F α)),
      (biderMatrixEquiv (threeDimL12Table F α) b).1 = (M, N)) ↔
      ∃ x y a b : F,
        M = Matrix.of ![![x, α * y, 0],
                        ![y, x + y, 0],
                        ![0, 0,     0]] ∧
        N = Matrix.of ![![0, 0, a],
                        ![0, 0, b],
                        ![0, 0, 0]] :=
  (exists_biderMatrixEquiv_iff (threeDimL12Table F α) M N).trans
    (threeDimL12_isBiderMatrix_iff hα M N)

/-! ### Case 11: `L₁₃` -/

omit [NeZero (2 : F)] in
/-- Repaired matrix characterization of `Bider(L₁₃)` (Theorem 3.2, item 11, lines 541–550). -/
theorem threeDimL13_isBiderMatrix_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    IsBiderMatrix (threeDimL13Table F) M N ↔
      ∃ x u v y a b : F,
        M = Matrix.of ![![x, u, 0],
                        ![v, y, 0],
                        ![0, 0, 0]] ∧
        N = Matrix.of ![![0, 0, a],
                        ![0, 0, b],
                        ![0, 0, 0]] := by
  constructor
  · rintro ⟨hDer, hAnti, hCompat⟩
    have hd020 : M 0 0 = M 0 0 + M 2 2 := by
      simpa [threeDimL13Table_apply, Fin.sum_univ_three] using hDer 0 2 0
    have hd022 : M 2 0 = 0 := by
      simpa [threeDimL13Table_apply, Fin.sum_univ_three] using hDer 0 2 2
    have hd122 : M 2 1 = 0 := by
      simpa [threeDimL13Table_apply, Fin.sum_univ_three] using hDer 1 2 2
    have hd220 : 0 = M 0 2 := by
      simpa [threeDimL13Table_apply, Fin.sum_univ_three] using hDer 2 2 0
    have hd221 : 0 = M 1 2 := by
      simpa [threeDimL13Table_apply, Fin.sum_univ_three] using hDer 2 2 1
    have ha022 : N 2 0 = 0 := by
      simpa [threeDimL13Table_apply, Fin.sum_univ_three] using hAnti 0 2 2
    have ha122 : N 2 1 = 0 := by
      simpa [threeDimL13Table_apply, Fin.sum_univ_three] using hAnti 1 2 2
    have ha200 : N 0 0 = 0 := by
      simpa [threeDimL13Table_apply, Fin.sum_univ_three] using hAnti 2 0 0
    have ha201 : N 1 0 = 0 := by
      simpa [threeDimL13Table_apply, Fin.sum_univ_three] using hAnti 2 0 1
    have ha210 : N 0 1 = 0 := by
      simpa [threeDimL13Table_apply, Fin.sum_univ_three] using hAnti 2 1 0
    have ha211 : N 1 1 = 0 := by
      simpa [threeDimL13Table_apply, Fin.sum_univ_three] using hAnti 2 1 1
    have hc020 : M 2 2 = N 2 2 := by
      simpa [threeDimL13Table_apply, Fin.sum_univ_three] using hCompat 0 2 0
    have hM22 : M 2 2 = 0 := by linear_combination -hd020
    have hM20 : M 2 0 = 0 := hd022
    have hM21 : M 2 1 = 0 := hd122
    have hM02 : M 0 2 = 0 := hd220.symm
    have hM12 : M 1 2 = 0 := hd221.symm
    have hN22 : N 2 2 = 0 := by linear_combination -hc020 + hM22
    have hN20 : N 2 0 = 0 := ha022
    have hN21 : N 2 1 = 0 := ha122
    have hN00 : N 0 0 = 0 := ha200
    have hN10 : N 1 0 = 0 := ha201
    have hN01 : N 0 1 = 0 := ha210
    have hN11 : N 1 1 = 0 := ha211
    refine ⟨M 0 0, M 0 1, M 1 0, M 1 1, N 0 2, N 1 2, ?_, ?_⟩
    · rw [eq_mat3' M, hM02, hM12, hM20, hM21, hM22]; simp
    · rw [eq_mat3' N, hN00, hN01, hN10, hN11, hN20, hN21, hN22]; simp
  · rintro ⟨x, u, v, y, a, b, rfl, rfl⟩
    refine ⟨fun i j l ↦ ?_, fun i j l ↦ ?_, fun i j l ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL13Table_apply]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL13Table_apply]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL13Table_apply]

omit [NeZero (2 : F)] in
/-- Biderivation classification for `L₁₃` (Theorem 3.2, item 11). -/
theorem threeDimL13_bideriv_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL13Table F)),
      (biderMatrixEquiv (threeDimL13Table F) b).1 = (M, N)) ↔
      ∃ x u v y a b : F,
        M = Matrix.of ![![x, u, 0],
                        ![v, y, 0],
                        ![0, 0, 0]] ∧
        N = Matrix.of ![![0, 0, a],
                        ![0, 0, b],
                        ![0, 0, 0]] :=
  (exists_biderMatrixEquiv_iff (threeDimL13Table F) M N).trans (threeDimL13_isBiderMatrix_iff M N)

/-! ### Case 12: `L₁₄` -/

omit [NeZero (2 : F)] in
/-- Matrix characterization of `Bider(L₁₄)` (Theorem 3.2, item 12, lines 551–560). -/
theorem threeDimL14_isBiderMatrix_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    IsBiderMatrix (threeDimL14Table F) M N ↔
      ∃ x y z a b : F,
        M = Matrix.of ![![2 * x, 0,     y],
                        ![y,     3 * x, z],
                        ![0,     0,     x]] ∧
        N = Matrix.of ![![0, 0, a],
                        ![0, 0, b],
                        ![0, 0, x]] := by
  constructor
  · rintro ⟨hDer, hAnti, hCompat⟩
    have hd022 : M 2 1 = 0 := by
      simpa [threeDimL14Table_apply, Fin.sum_univ_three] using hDer 0 2 2
    have hd222 : M 2 0 = 0 := by
      simpa [threeDimL14Table_apply, Fin.sum_univ_three] using hDer 2 2 2
    have hd220 : M 0 0 = M 2 2 + M 2 2 := by
      simpa [threeDimL14Table_apply, Fin.sum_univ_three] using hDer 2 2 0
    have hd221 : M 1 0 = M 0 2 := by
      simpa [threeDimL14Table_apply, Fin.sum_univ_three] using hDer 2 2 1
    have hd020 : M 0 1 = M 2 0 := by
      simpa [threeDimL14Table_apply, Fin.sum_univ_three] using hDer 0 2 0
    have hd021 : M 1 1 = M 0 0 + M 2 2 := by
      simpa [threeDimL14Table_apply, Fin.sum_univ_three] using hDer 0 2 1
    have ha220 : N 0 0 = 0 := by
      simpa [threeDimL14Table_apply, Fin.sum_univ_three] using hAnti 2 2 0
    have ha221 : N 1 0 = 0 := by
      simpa [threeDimL14Table_apply, Fin.sum_univ_three] using hAnti 2 2 1
    have ha222 : N 2 0 = 0 := by
      simpa [threeDimL14Table_apply, Fin.sum_univ_three] using hAnti 2 2 2
    have ha020 : N 0 1 = N 2 0 := by
      simpa [threeDimL14Table_apply, Fin.sum_univ_three] using hAnti 0 2 0
    have ha021 : N 1 1 = N 0 0 := by
      simpa [threeDimL14Table_apply, Fin.sum_univ_three] using hAnti 0 2 1
    have ha022 : N 2 1 = 0 := by
      simpa [threeDimL14Table_apply, Fin.sum_univ_three] using hAnti 0 2 2
    have hc220 : M 2 2 = N 2 2 := by
      simpa [threeDimL14Table_apply, Fin.sum_univ_three] using hCompat 2 2 0
    have hM21 : M 2 1 = 0 := hd022
    have hM20 : M 2 0 = 0 := hd222
    have hM00 : M 0 0 = 2 * M 2 2 := by linear_combination hd220
    have hM10 : M 1 0 = M 0 2 := hd221
    have hM01 : M 0 1 = 0 := by linear_combination hd020 + hM20
    have hM11 : M 1 1 = 3 * M 2 2 := by linear_combination hd021 + hM00
    have hN00 : N 0 0 = 0 := ha220
    have hN10 : N 1 0 = 0 := ha221
    have hN20 : N 2 0 = 0 := ha222
    have hN01 : N 0 1 = 0 := by linear_combination ha020 + hN20
    have hN11 : N 1 1 = 0 := by linear_combination ha021 + hN00
    have hN21 : N 2 1 = 0 := ha022
    have hN22 : N 2 2 = M 2 2 := by linear_combination -hc220
    refine ⟨M 2 2, M 0 2, M 1 2, N 0 2, N 1 2, ?_, ?_⟩
    · rw [eq_mat3' M, hM00, hM01, hM10, hM11, hM20, hM21]; simp
    · rw [eq_mat3' N, hN00, hN01, hN10, hN11, hN20, hN21, hN22]; simp
  · rintro ⟨x, y, z, a, b, rfl, rfl⟩
    refine ⟨fun i j l ↦ ?_, fun i j l ↦ ?_, fun i j l ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL14Table_apply] <;> ring
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL14Table_apply]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL14Table_apply]

omit [NeZero (2 : F)] in
/-- Biderivation classification for `L₁₄` (Theorem 3.2, item 12). -/
theorem threeDimL14_bideriv_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL14Table F)),
      (biderMatrixEquiv (threeDimL14Table F) b).1 = (M, N)) ↔
      ∃ x y z a b : F,
        M = Matrix.of ![![2 * x, 0,     y],
                        ![y,     3 * x, z],
                        ![0,     0,     x]] ∧
        N = Matrix.of ![![0, 0, a],
                        ![0, 0, b],
                        ![0, 0, x]] :=
  (exists_biderMatrixEquiv_iff (threeDimL14Table F) M N).trans (threeDimL14_isBiderMatrix_iff M N)

/-! ### Case 13: `L₁₅` -/

omit [NeZero (2 : F)] in
/-- Matrix characterization of `Bider(L₁₅)` (Theorem 3.2, item 13, lines 561–570). -/
theorem threeDimL15_isBiderMatrix_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    IsBiderMatrix (threeDimL15Table F) M N ↔
      ∃ x y a b : F,
        M = Matrix.of ![![x, 0, x],
                        ![x, 0, y],
                        ![0, 0, 0]] ∧
        N = Matrix.of ![![0, 0, a],
                        ![0, 0, b],
                        ![0, 0, 0]] := by
  constructor
  · rintro ⟨hDer, hAnti, hCompat⟩
    have hd222 : M 2 0 = 0 := by
      simpa [threeDimL15Table_apply, Fin.sum_univ_three] using hDer 2 2 2
    have hd022 : M 2 0 + M 2 1 = 0 := by
      simpa [threeDimL15Table_apply, Fin.sum_univ_three] using hDer 0 2 2
    have hd120 : 0 = M 0 1 + M 2 1 := by
      simpa [threeDimL15Table_apply, Fin.sum_univ_three] using hDer 1 2 0
    have hd020 : M 0 0 + M 0 1 = M 0 0 + M 2 0 + M 2 2 := by
      simpa [threeDimL15Table_apply, Fin.sum_univ_three] using hDer 0 2 0
    have hd220 : M 0 0 = M 0 2 + M 2 2 + M 2 2 := by
      simpa [threeDimL15Table_apply, Fin.sum_univ_three] using hDer 2 2 0
    have hd221 : M 1 0 = M 0 2 := by
      simpa [threeDimL15Table_apply, Fin.sum_univ_three] using hDer 2 2 1
    have hd021 : M 1 0 + M 1 1 = M 0 0 + M 2 2 := by
      simpa [threeDimL15Table_apply, Fin.sum_univ_three] using hDer 0 2 1
    have ha220 : N 0 0 = 0 := by
      simpa [threeDimL15Table_apply, Fin.sum_univ_three] using hAnti 2 2 0
    have ha221 : N 1 0 = 0 := by
      simpa [threeDimL15Table_apply, Fin.sum_univ_three] using hAnti 2 2 1
    have ha222 : N 2 0 = 0 := by
      simpa [threeDimL15Table_apply, Fin.sum_univ_three] using hAnti 2 2 2
    have ha020 : N 0 0 + N 0 1 = N 0 0 + N 2 0 := by
      simpa [threeDimL15Table_apply, Fin.sum_univ_three] using hAnti 0 2 0
    have ha021 : N 1 0 + N 1 1 = N 0 0 := by
      simpa [threeDimL15Table_apply, Fin.sum_univ_three] using hAnti 0 2 1
    have ha022 : N 2 0 + N 2 1 = 0 := by
      simpa [threeDimL15Table_apply, Fin.sum_univ_three] using hAnti 0 2 2
    have hc220 : M 2 2 = N 2 2 := by
      simpa [threeDimL15Table_apply, Fin.sum_univ_three] using hCompat 2 2 0
    have hM20 : M 2 0 = 0 := hd222
    have hM21 : M 2 1 = 0 := by linear_combination hd022 - hM20
    have hM01 : M 0 1 = 0 := by linear_combination -hd120 - hM21
    have hM22 : M 2 2 = 0 := by linear_combination -hd020 + hM01 - hM20
    have hM00 : M 0 0 = M 0 2 := by linear_combination hd220 + 2 * hM22
    have hM10 : M 1 0 = M 0 2 := hd221
    have hM11 : M 1 1 = 0 := by linear_combination hd021 + hM00 + hM22 - hM10
    have hN00 : N 0 0 = 0 := ha220
    have hN10 : N 1 0 = 0 := ha221
    have hN20 : N 2 0 = 0 := ha222
    have hN01 : N 0 1 = 0 := by linear_combination ha020 + hN20
    have hN11 : N 1 1 = 0 := by linear_combination ha021 - hN10 + hN00
    have hN21 : N 2 1 = 0 := by linear_combination ha022 - hN20
    have hN22 : N 2 2 = 0 := by linear_combination -hc220 + hM22
    refine ⟨M 0 2, M 1 2, N 0 2, N 1 2, ?_, ?_⟩
    · rw [eq_mat3' M, hM00, hM01, hM10, hM11, hM20, hM21, hM22]; simp
    · rw [eq_mat3' N, hN00, hN01, hN10, hN11, hN20, hN21, hN22]; simp
  · rintro ⟨x, y, a, b, rfl, rfl⟩
    refine ⟨fun i j l ↦ ?_, fun i j l ↦ ?_, fun i j l ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL15Table_apply, Fin.sum_univ_three]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL15Table_apply, Fin.sum_univ_three]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL15Table_apply]

omit [NeZero (2 : F)] in
/-- Biderivation classification for `L₁₅` (Theorem 3.2, item 13). -/
theorem threeDimL15_bideriv_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL15Table F)),
      (biderMatrixEquiv (threeDimL15Table F) b).1 = (M, N)) ↔
      ∃ x y a b : F,
        M = Matrix.of ![![x, 0, x],
                        ![x, 0, y],
                        ![0, 0, 0]] ∧
        N = Matrix.of ![![0, 0, a],
                        ![0, 0, b],
                        ![0, 0, 0]] :=
  (exists_biderMatrixEquiv_iff (threeDimL15Table F) M N).trans (threeDimL15_isBiderMatrix_iff M N)

/-! ### Unified Theorem 3.2 -/

/-- **Theorem 3.2** (Mancini 2022, lines 429–572): Complete classification of the biderivation
algebras of all thirteen non-isomorphic three-dimensional right Leibniz algebras `L₁` through `L₁₅`
over a field `F` with `char(F) ≠ 2` (`NeZero (2 : F)`). -/
theorem theorem_3_2_classification :
    (∀ M N : Matrix (Fin 3) (Fin 3) F,
      (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL1Table F)),
        (biderMatrixEquiv (threeDimL1Table F) b).1 = (M, N)) ↔
      ∃ x y a : F, M = Matrix.of ![![2 * x, y, 0], ![0, x, y], ![0, 0, 0]] ∧
        N = Matrix.of ![![0, -y, a], ![0, x, y], ![0, 0, 0]]) ∧
    (∀ α : F, α ≠ 0 → α ≠ -1 → ∀ M N : Matrix (Fin 3) (Fin 3) F,
      (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL2Table F α)),
        (biderMatrixEquiv (threeDimL2Table F α) b).1 = (M, N)) ↔
      ∃ x y z b : F, M = Matrix.of ![![x, 0, 0], ![0, y, z], ![0, 0, 0]] ∧
        N = Matrix.of ![![0, 0, b], ![0, y, z], ![0, 0, 0]]) ∧
    (∀ M N : Matrix (Fin 3) (Fin 3) F,
      (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL2Table F (-1))),
        (biderMatrixEquiv (threeDimL2Table F (-1)) b).1 = (M, N)) ↔
      ∃ x y z a b : F, M = Matrix.of ![![x, 0, 0], ![0, y, z], ![0, 0, 0]] ∧
        N = Matrix.of ![![0, a, b], ![0, y, z], ![0, 0, 0]]) ∧
    (∀ M N : Matrix (Fin 3) (Fin 3) F,
      (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL3Table F)),
        (biderMatrixEquiv (threeDimL3Table F) b).1 = (M, N)) ↔
      ∃ x y z a : F, M = Matrix.of ![![0, 0, y], ![0, x, z], ![0, 0, 0]] ∧
        N = Matrix.of ![![0, 0, a], ![0, x, z], ![0, 0, 0]]) ∧
    (∀ M N : Matrix (Fin 3) (Fin 3) F,
      (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL4Table F)),
        (biderMatrixEquiv (threeDimL4Table F) b).1 = (M, N)) ↔
      ∃ x y z a b : F, M = Matrix.of ![![2 * x, y, z], ![0, x, 0], ![0, 0, x]] ∧
        N = Matrix.of ![![0, a, b], ![0, x, 0], ![0, 0, x]]) ∧
    (∀ M N : Matrix (Fin 3) (Fin 3) F,
      (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL5Table F)),
        (biderMatrixEquiv (threeDimL5Table F) b).1 = (M, N)) ↔
      ∃ x y t a b : F, M = Matrix.of ![![2 * x, y, t], ![0, x, 0], ![0, 0, x]] ∧
        N = Matrix.of ![![0, a, b], ![0, x, 0], ![0, 0, x]]) ∧
    (∀ α : F, α ≠ 0 → ∀ M N : Matrix (Fin 3) (Fin 3) F,
      (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL7Table F α)),
        (biderMatrixEquiv (threeDimL7Table F α) b).1 = (M, N)) ↔
      ∃ x y z a b : F, let γ : F := (4 * α - 1) / (2 * α)
        M = Matrix.of ![![γ * x, y, z], ![0, x, x / 2], ![0, -(x / (2 * α)), (γ - 1) * x]] ∧
        N = Matrix.of ![![0, a, b], ![0, x, x / 2], ![0, -(x / (2 * α)), (γ - 1) * x]]) ∧
    (∀ M N : Matrix (Fin 3) (Fin 3) F,
      (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL8Table F)),
        (biderMatrixEquiv (threeDimL8Table F) b).1 = (M, N)) ↔
      ∃ x y z t u v a : F, M = Matrix.of ![![x + y, z, t], ![0, x, 0], ![0, 0, y]] ∧
        N = Matrix.of ![![0, u, v], ![0, 0, a], ![0, 0, y]]) ∧
    (∀ M N : Matrix (Fin 3) (Fin 3) F,
      (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL9Table F)),
        (biderMatrixEquiv (threeDimL9Table F) b).1 = (M, N)) ↔
      ∃ x y a b : F, M = Matrix.of ![![x, y, 0], ![y, x, 0], ![0, 0, 0]] ∧
        N = Matrix.of ![![0, 0, a], ![0, 0, b], ![0, 0, 0]]) ∧
    (∀ M N : Matrix (Fin 3) (Fin 3) F,
      (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL10Table F)),
        (biderMatrixEquiv (threeDimL10Table F) b).1 = (M, N)) ↔
      ∃ x y a b : F, M = Matrix.of ![![x, -y, 0], ![y, x, 0], ![0, 0, 0]] ∧
        N = Matrix.of ![![0, 0, a], ![0, 0, b], ![0, 0, 0]]) ∧
    (∀ α : F, α ≠ 0 → ∀ M N : Matrix (Fin 3) (Fin 3) F,
      (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL12Table F α)),
        (biderMatrixEquiv (threeDimL12Table F α) b).1 = (M, N)) ↔
      ∃ x y a b : F, M = Matrix.of ![![x, α * y, 0], ![y, x + y, 0], ![0, 0, 0]] ∧
        N = Matrix.of ![![0, 0, a], ![0, 0, b], ![0, 0, 0]]) ∧
    (∀ M N : Matrix (Fin 3) (Fin 3) F,
      (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL13Table F)),
        (biderMatrixEquiv (threeDimL13Table F) b).1 = (M, N)) ↔
      ∃ x u v y a b : F, M = Matrix.of ![![x, u, 0], ![v, y, 0], ![0, 0, 0]] ∧
        N = Matrix.of ![![0, 0, a], ![0, 0, b], ![0, 0, 0]]) ∧
    (∀ M N : Matrix (Fin 3) (Fin 3) F,
      (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL14Table F)),
        (biderMatrixEquiv (threeDimL14Table F) b).1 = (M, N)) ↔
      ∃ x y z a b : F, M = Matrix.of ![![2 * x, 0, y], ![y, 3 * x, z], ![0, 0, x]] ∧
        N = Matrix.of ![![0, 0, a], ![0, 0, b], ![0, 0, x]]) ∧
    (∀ M N : Matrix (Fin 3) (Fin 3) F,
      (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL15Table F)),
        (biderMatrixEquiv (threeDimL15Table F) b).1 = (M, N)) ↔
      ∃ x y a b : F, M = Matrix.of ![![x, 0, x], ![x, 0, y], ![0, 0, 0]] ∧
        N = Matrix.of ![![0, 0, a], ![0, 0, b], ![0, 0, 0]]) :=
  ⟨threeDimL1_bideriv_iff,
   fun _ hα hα1 ↦ threeDimL2_bideriv_iff_of_ne_neg_one hα hα1,
   threeDimL2_neg_one_bideriv_iff,
   threeDimL3_bideriv_iff,
   threeDimL4_bideriv_iff,
   threeDimL5_bideriv_iff,
   fun _ hα ↦ threeDimL7_bideriv_iff hα,
   threeDimL8_bideriv_iff,
   threeDimL9_bideriv_iff,
   threeDimL10_bideriv_iff,
   fun _ hα ↦ threeDimL12_bideriv_iff hα,
   threeDimL13_bideriv_iff,
   threeDimL14_bideriv_iff,
   threeDimL15_bideriv_iff⟩

end ThreeDimPart2

end Papers.arxiv_2209_07892
