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

public import Papers.arxiv_2209_07892.BiderMatrixEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Biderivations of Three-Dimensional Right Leibniz Algebras (Part 1: `L₁` through `L₇(α)`)

This module formalizes the first six cases of Theorem 3.2 in Section 3.2 of Mancini (2022),
classifying all biderivations of the three-dimensional right Leibniz algebras `L₁`, `L₂(α)`
(`α ≠ 0`, distinguishing `α ≠ -1` and `α = -1`), `L₃`, `L₄`, `L₅`, and `L₇(α)` (`α ≠ 0`) over
a field `F` with `char(F) ≠ 2`.

## Main declarations

- `threeDimL1_isBiderMatrix_iff`, `threeDimL1_bideriv_iff`: classification of `Bider(L₁)`.
- `threeDimL2_isBiderMatrix_iff_of_ne_neg_one`, `threeDimL2_bideriv_iff_of_ne_neg_one`,
  `threeDimL2_neg_one_isBiderMatrix_iff`, `threeDimL2_neg_one_bideriv_iff`: classification of
  `Bider(L₂(α))` for `α ≠ -1` and `α = -1`.
- `threeDimL3_isBiderMatrix_iff`, `threeDimL3_bideriv_iff`: classification of `Bider(L₃)`.
- `threeDimL4_isBiderMatrix_iff`, `threeDimL4_bideriv_iff`: classification of `Bider(L₄)`.
- `threeDimL5_isBiderMatrix_iff`, `threeDimL5_bideriv_iff`: classification of `Bider(L₅)`.
- `threeDimL7_isBiderMatrix_iff`, `threeDimL7_bideriv_iff`: classification of `Bider(L₇(α))`.

## Source correspondence

- `Biderivations_of_low-dimensional_Leibniz_algebras.tex`, lines 429–500 (Theorem 3.2, items 1–6):
  all declarations in this module.

## Formalization notes

- **Theorem 3.2, `L₂(α)` (`lines 442–460`)**: The anti-derivation equation
  `D([e₃, e₂]) = [D(e₃), e₂] - [D(e₂), e₃]` yields `(α + 1) D₁₂ = 0`, so `D₁₂ = a` is free when
  `α = -1` and `D₁₂ = 0` when `α ≠ -1` (interchanged in the source statement).
- **Theorem 3.2, `L₅` (`lines 481–490`)**: Over a field with `char(F) ≠ 2`, `d([e₂, e₃]) = 0` forces
  `d₃₂ = d₂₃`, `D([e₂, e₃]) = 0` forces `D₃₂ = -D₂₃`, and compatibility forces `d₂₃ = D₂₃ = 0`
  (so `z = 0`).
-/

public section

namespace Papers.arxiv_2209_07892

open Matrix

section MatrixHelpers

private theorem eq_mat3 {F : Type*} (M : Matrix (Fin 3) (Fin 3) F) :
    M = Matrix.of ![![M 0 0, M 0 1, M 0 2],
                    ![M 1 0, M 1 1, M 1 2],
                    ![M 2 0, M 2 1, M 2 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

end MatrixHelpers

section ThreeDimPart1

variable {F : Type*} [Field F] [NeZero (2 : F)]

private lemma two_ne_zero_3d1 : (2 : F) ≠ 0 := NeZero.ne (2 : F)

/-! ### Case 1: `L₁` -/

/-- Matrix characterization of `Bider(L₁)` (Theorem 3.2, item 1, lines 432–441). -/
theorem threeDimL1_isBiderMatrix_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    IsBiderMatrix (threeDimL1Table F) M N ↔
      ∃ x y a : F,
        M = Matrix.of ![![2 * x, y, 0],
                        ![0,     x, y],
                        ![0,     0, 0]] ∧
        N = Matrix.of ![![0, -y, a],
                        ![0, x,  y],
                        ![0, 0,  0]] := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_3d1
  constructor
  · rintro ⟨hDer, hAnti, hCompat⟩
    have hd021 : 2 * M 1 0 = M 1 0 := by
      simpa [threeDimL1Table_apply, Fin.sum_univ_three] using hDer 0 2 1
    have hd022 : (2 : F) = 0 ∨ M 2 0 = 0 := by
      simpa [threeDimL1Table_apply, Fin.sum_univ_three] using hDer 0 2 2
    have hd020 : -(2 * M 0 0) = -(M 0 0 * 2) + -(M 2 2 * 2) := by
      simpa [threeDimL1Table_apply, Fin.sum_univ_three] using hDer 0 2 0
    have hd110 : M 0 0 = M 1 1 + M 1 1 := by
      simpa [threeDimL1Table_apply, Fin.sum_univ_three] using hDer 1 1 0
    have hd010 : 0 = M 1 0 + -(M 2 1 * 2) := by
      simpa [threeDimL1Table_apply, Fin.sum_univ_three] using hDer 0 1 0
    have hd120 : -M 0 1 = -(M 0 1 * 2) + M 1 2 := by
      simpa [threeDimL1Table_apply, Fin.sum_univ_three] using hDer 1 2 0
    have hd220 : M 0 2 = 0 ∨ (2 : F) = 0 := by
      simpa [threeDimL1Table_apply, Fin.sum_univ_three] using hDer 2 2 0
    have ha110 : N 0 0 = 0 := by
      simpa [threeDimL1Table_apply, Fin.sum_univ_three] using hAnti 1 1 0
    have ha111 : N 1 0 = 0 := by
      simpa [threeDimL1Table_apply, Fin.sum_univ_three] using hAnti 1 1 1
    have ha112 : N 2 0 = 0 := by
      simpa [threeDimL1Table_apply, Fin.sum_univ_three] using hAnti 1 1 2
    have ha122 : N 2 1 = 0 := by
      simpa [threeDimL1Table_apply, Fin.sum_univ_three] using hAnti 1 2 2
    have ha120 : -N 0 1 = -(N 0 1 * 2) - N 1 2 := by
      simpa [threeDimL1Table_apply, Fin.sum_univ_three] using hAnti 1 2 0
    have hc110 : M 1 1 = N 1 1 := by
      simpa [threeDimL1Table_apply, Fin.sum_univ_three] using hCompat 1 1 0
    have hc120 : M 1 2 = N 1 2 := by
      simpa [threeDimL1Table_apply, Fin.sum_univ_three] using hCompat 1 2 0
    have hc020 : M 2 2 = N 2 2 ∨ (2 : F) = 0 := by
      simpa [threeDimL1Table_apply, Fin.sum_univ_three] using hCompat 0 2 0
    have hM10 : M 1 0 = 0 := by linear_combination hd021
    have hM20 : M 2 0 = 0 := hd022.resolve_left h2
    have hM22 : M 2 2 = 0 := mul_left_cancel₀ h2 (by linear_combination hd020)
    have hM00 : M 0 0 = 2 * M 1 1 := by linear_combination hd110
    have hM21 : M 2 1 = 0 := mul_left_cancel₀ h2 (by linear_combination hd010 + hM10)
    have hM01 : M 0 1 = M 1 2 := by linear_combination hd120
    have hM02 : M 0 2 = 0 := hd220.resolve_right h2
    have hN00 : N 0 0 = 0 := ha110
    have hN10 : N 1 0 = 0 := ha111
    have hN20 : N 2 0 = 0 := ha112
    have hN21 : N 2 1 = 0 := ha122
    have hN11 : N 1 1 = M 1 1 := by linear_combination -hc110
    have hN12 : N 1 2 = M 1 2 := by linear_combination -hc120
    have hN01 : N 0 1 = -M 1 2 := by linear_combination ha120 - hN12
    have hN22 : N 2 2 = 0 := by rw [← hc020.resolve_right h2, hM22]
    refine ⟨M 1 1, M 1 2, N 0 2, ?_, ?_⟩
    · rw [eq_mat3 M, hM00, hM01, hM02, hM10, hM20, hM21, hM22]; simp
    · rw [eq_mat3 N, hN00, hN01, hN10, hN11, hN12, hN20, hN21, hN22]; simp
  · rintro ⟨x, y, a, rfl, rfl⟩
    refine ⟨fun i j l ↦ ?_, fun i j l ↦ ?_, fun i j l ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL1Table_apply] <;> ring
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL1Table_apply] <;> ring
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL1Table_apply]

/-- Biderivation classification for `L₁` (Theorem 3.2, item 1). -/
theorem threeDimL1_bideriv_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL1Table F)),
      (biderMatrixEquiv (threeDimL1Table F) b).1 = (M, N)) ↔
      ∃ x y a : F,
        M = Matrix.of ![![2 * x, y, 0],
                        ![0,     x, y],
                        ![0,     0, 0]] ∧
        N = Matrix.of ![![0, -y, a],
                        ![0, x,  y],
                        ![0, 0,  0]] :=
  (exists_biderMatrixEquiv_iff (threeDimL1Table F) M N).trans (threeDimL1_isBiderMatrix_iff M N)

/-! ### Case 2: `L₂(α)` (`α ≠ 0`) -/

omit [NeZero (2 : F)] in
/-- Repaired matrix characterization of `Bider(L₂(α))` for `α ≠ 0` and `α ≠ -1`
(Theorem 3.2, item 2, lines 442–460). -/
theorem threeDimL2_isBiderMatrix_iff_of_ne_neg_one {α : F} (hα : α ≠ 0) (hα1 : α ≠ -1)
    (M N : Matrix (Fin 3) (Fin 3) F) :
    IsBiderMatrix (threeDimL2Table F α) M N ↔
      ∃ x y z b : F,
        M = Matrix.of ![![x, 0, 0],
                        ![0, y, z],
                        ![0, 0, 0]] ∧
        N = Matrix.of ![![0, 0, b],
                        ![0, y, z],
                        ![0, 0, 0]] := by
  have hαp : α + 1 ≠ 0 := fun h ↦ hα1 (eq_neg_of_add_eq_zero_left h)
  constructor
  · rintro ⟨hDer, hAnti, hCompat⟩
    have hd020 : α * M 0 0 = M 0 0 * α + M 2 2 * α := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hDer 0 2 0
    have hd201 : 0 = M 1 0 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hDer 2 0 1
    have hd022 : 0 = α * M 2 0 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hDer 0 2 2
    have hd010 : 0 = M 2 1 * α := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hDer 0 1 0
    have hd210 : M 0 1 = 0 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hDer 2 1 0
    have hd220 : 0 = M 0 2 * α := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hDer 2 2 0
    have ha200 : 0 = N 0 0 * α := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hAnti 2 0 0
    have ha201 : 0 = N 1 0 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hAnti 2 0 1
    have ha022 : 0 = α * N 2 0 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hAnti 0 2 2
    have ha122 : N 2 1 = 0 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hAnti 1 2 2
    have ha210 : N 0 1 = -(N 0 1 * α) := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hAnti 2 1 0
    have hc211 : M 1 1 = N 1 1 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hCompat 2 1 1
    have hc221 : M 1 2 = N 1 2 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hCompat 2 2 1
    have hc020 : M 2 2 = N 2 2 ∨ α = 0 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hCompat 0 2 0
    have hM22 : M 2 2 = 0 := mul_left_cancel₀ hα (by linear_combination -hd020)
    have hM10 : M 1 0 = 0 := hd201.symm
    have hM20 : M 2 0 = 0 := mul_left_cancel₀ hα (by linear_combination -hd022)
    have hM21 : M 2 1 = 0 := mul_left_cancel₀ hα (by linear_combination -hd010)
    have hM01 : M 0 1 = 0 := hd210
    have hM02 : M 0 2 = 0 := mul_left_cancel₀ hα (by linear_combination -hd220)
    have hN00 : N 0 0 = 0 := mul_left_cancel₀ hα (by linear_combination -ha200)
    have hN10 : N 1 0 = 0 := ha201.symm
    have hN20 : N 2 0 = 0 := mul_left_cancel₀ hα (by linear_combination -ha022)
    have hN21 : N 2 1 = 0 := ha122
    have hN01 : N 0 1 = 0 := mul_left_cancel₀ hαp (by linear_combination ha210)
    have hN11 : N 1 1 = M 1 1 := by linear_combination -hc211
    have hN12 : N 1 2 = M 1 2 := by linear_combination -hc221
    have hN22 : N 2 2 = 0 := by rw [← hc020.resolve_right hα, hM22]
    refine ⟨M 0 0, M 1 1, M 1 2, N 0 2, ?_, ?_⟩
    · rw [eq_mat3 M, hM01, hM02, hM10, hM20, hM21, hM22]; simp
    · rw [eq_mat3 N, hN00, hN01, hN10, hN11, hN12, hN20, hN21, hN22]; simp
  · rintro ⟨x, y, z, b, rfl, rfl⟩
    refine ⟨fun i j l ↦ ?_, fun i j l ↦ ?_, fun i j l ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL2Table_apply]; ring
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL2Table_apply]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL2Table_apply]

omit [NeZero (2 : F)] in
/-- Biderivation classification for `L₂(α)` when `α ≠ 0` and `α ≠ -1`. -/
theorem threeDimL2_bideriv_iff_of_ne_neg_one {α : F} (hα : α ≠ 0) (hα1 : α ≠ -1)
    (M N : Matrix (Fin 3) (Fin 3) F) :
    (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL2Table F α)),
      (biderMatrixEquiv (threeDimL2Table F α) b).1 = (M, N)) ↔
      ∃ x y z b : F,
        M = Matrix.of ![![x, 0, 0],
                        ![0, y, z],
                        ![0, 0, 0]] ∧
        N = Matrix.of ![![0, 0, b],
                        ![0, y, z],
                        ![0, 0, 0]] :=
  (exists_biderMatrixEquiv_iff (threeDimL2Table F α) M N).trans
    (threeDimL2_isBiderMatrix_iff_of_ne_neg_one hα hα1 M N)

omit [NeZero (2 : F)] in
/-- Repaired matrix characterization of `Bider(L₂(-1))` (Theorem 3.2, item 2, lines 442–460). -/
theorem threeDimL2_neg_one_isBiderMatrix_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    IsBiderMatrix (threeDimL2Table F (-1)) M N ↔
      ∃ x y z a b : F,
        M = Matrix.of ![![x, 0, 0],
                        ![0, y, z],
                        ![0, 0, 0]] ∧
        N = Matrix.of ![![0, a, b],
                        ![0, y, z],
                        ![0, 0, 0]] := by
  constructor
  · rintro ⟨hDer, hAnti, hCompat⟩
    have hd020 : M 2 2 = 0 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hDer 0 2 0
    have hd201 : 0 = M 1 0 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hDer 2 0 1
    have hd022 : M 2 0 = 0 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hDer 0 2 2
    have hd010 : M 2 1 = 0 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hDer 0 1 0
    have hd210 : M 0 1 = 0 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hDer 2 1 0
    have hd220 : M 0 2 = 0 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hDer 2 2 0
    have ha200 : 0 = N 0 0 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hAnti 2 0 0
    have ha201 : 0 = N 1 0 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hAnti 2 0 1
    have ha022 : N 2 0 = 0 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hAnti 0 2 2
    have ha122 : N 2 1 = 0 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hAnti 1 2 2
    have hc211 : M 1 1 = N 1 1 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hCompat 2 1 1
    have hc221 : M 1 2 = N 1 2 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hCompat 2 2 1
    have hc020 : M 2 2 = N 2 2 := by
      simpa [threeDimL2Table_apply, Fin.sum_univ_three] using hCompat 0 2 0
    have hM22 : M 2 2 = 0 := hd020
    have hM10 : M 1 0 = 0 := hd201.symm
    have hM20 : M 2 0 = 0 := hd022
    have hM21 : M 2 1 = 0 := hd010
    have hM01 : M 0 1 = 0 := hd210
    have hM02 : M 0 2 = 0 := hd220
    have hN00 : N 0 0 = 0 := ha200.symm
    have hN10 : N 1 0 = 0 := ha201.symm
    have hN20 : N 2 0 = 0 := ha022
    have hN21 : N 2 1 = 0 := ha122
    have hN11 : N 1 1 = M 1 1 := by linear_combination -hc211
    have hN12 : N 1 2 = M 1 2 := by linear_combination -hc221
    have hN22 : N 2 2 = 0 := by rw [← hc020, hM22]
    refine ⟨M 0 0, M 1 1, M 1 2, N 0 1, N 0 2, ?_, ?_⟩
    · rw [eq_mat3 M, hM01, hM02, hM10, hM20, hM21, hM22]; simp
    · rw [eq_mat3 N, hN00, hN10, hN11, hN12, hN20, hN21, hN22]; simp
  · rintro ⟨x, y, z, a, b, rfl, rfl⟩
    refine ⟨fun i j l ↦ ?_, fun i j l ↦ ?_, fun i j l ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL2Table_apply]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL2Table_apply]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL2Table_apply]

omit [NeZero (2 : F)] in
/-- Biderivation classification for `L₂(-1)`. -/
theorem threeDimL2_neg_one_bideriv_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL2Table F (-1))),
      (biderMatrixEquiv (threeDimL2Table F (-1)) b).1 = (M, N)) ↔
      ∃ x y z a b : F,
        M = Matrix.of ![![x, 0, 0],
                        ![0, y, z],
                        ![0, 0, 0]] ∧
        N = Matrix.of ![![0, a, b],
                        ![0, y, z],
                        ![0, 0, 0]] :=
  (exists_biderMatrixEquiv_iff (threeDimL2Table F (-1)) M N).trans
    (threeDimL2_neg_one_isBiderMatrix_iff M N)

/-! ### Case 3: `L₃` -/

omit [NeZero (2 : F)] in
/-- Matrix characterization of `Bider(L₃)` (Theorem 3.2, item 3, lines 461–470). -/
theorem threeDimL3_isBiderMatrix_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    IsBiderMatrix (threeDimL3Table F) M N ↔
      ∃ x y z a : F,
        M = Matrix.of ![![0, 0, y],
                        ![0, x, z],
                        ![0, 0, 0]] ∧
        N = Matrix.of ![![0, 0, a],
                        ![0, x, z],
                        ![0, 0, 0]] := by
  constructor
  · rintro ⟨hDer, hAnti, hCompat⟩
    have hd121 : M 2 2 = 0 := by
      simpa [threeDimL3Table_apply, Fin.sum_univ_three] using hDer 1 2 1
    have hd122 : M 2 1 = 0 := by
      simpa [threeDimL3Table_apply, Fin.sum_univ_three] using hDer 1 2 2
    have hd220 : -M 0 0 = -M 2 2 + -M 2 2 := by
      simpa [threeDimL3Table_apply, Fin.sum_univ_three] using hDer 2 2 0
    have hd221 : M 1 0 = 0 := by
      simpa [threeDimL3Table_apply, Fin.sum_univ_three] using hDer 2 2 1
    have hd222 : M 2 0 = 0 := by
      simpa [threeDimL3Table_apply, Fin.sum_univ_three] using hDer 2 2 2
    have hd210 : M 0 1 = -M 2 1 := by
      simpa [threeDimL3Table_apply, Fin.sum_univ_three] using hDer 2 1 0
    have ha220 : N 0 0 = 0 := by
      simpa [threeDimL3Table_apply, Fin.sum_univ_three] using hAnti 2 2 0
    have ha221 : N 1 0 = 0 := by
      simpa [threeDimL3Table_apply, Fin.sum_univ_three] using hAnti 2 2 1
    have ha222 : N 2 0 = 0 := by
      simpa [threeDimL3Table_apply, Fin.sum_univ_three] using hAnti 2 2 2
    have ha122 : N 2 1 = 0 := by
      simpa [threeDimL3Table_apply, Fin.sum_univ_three] using hAnti 1 2 2
    have ha210 : N 0 1 = N 2 1 := by
      simpa [threeDimL3Table_apply, Fin.sum_univ_three] using hAnti 2 1 0
    have hc211 : M 1 1 = N 1 1 := by
      simpa [threeDimL3Table_apply, Fin.sum_univ_three] using hCompat 2 1 1
    have hc221 : M 1 2 = N 1 2 := by
      simpa [threeDimL3Table_apply, Fin.sum_univ_three] using hCompat 2 2 1
    have hc220 : M 2 2 = N 2 2 := by
      simpa [threeDimL3Table_apply, Fin.sum_univ_three] using hCompat 2 2 0
    have hM22 : M 2 2 = 0 := hd121
    have hM21 : M 2 1 = 0 := hd122
    have hM00 : M 0 0 = 0 := by linear_combination -hd220 + 2 * hM22
    have hM10 : M 1 0 = 0 := hd221
    have hM20 : M 2 0 = 0 := hd222
    have hM01 : M 0 1 = 0 := by linear_combination hd210 - hM21
    have hN00 : N 0 0 = 0 := ha220
    have hN10 : N 1 0 = 0 := ha221
    have hN20 : N 2 0 = 0 := ha222
    have hN21 : N 2 1 = 0 := ha122
    have hN01 : N 0 1 = 0 := by linear_combination ha210 + hN21
    have hN11 : N 1 1 = M 1 1 := by linear_combination -hc211
    have hN12 : N 1 2 = M 1 2 := by linear_combination -hc221
    have hN22 : N 2 2 = 0 := by rw [← hc220, hM22]
    refine ⟨M 1 1, M 0 2, M 1 2, N 0 2, ?_, ?_⟩
    · rw [eq_mat3 M, hM00, hM01, hM10, hM20, hM21, hM22]; simp
    · rw [eq_mat3 N, hN00, hN01, hN10, hN11, hN12, hN20, hN21, hN22]; simp
  · rintro ⟨x, y, z, a, rfl, rfl⟩
    refine ⟨fun i j l ↦ ?_, fun i j l ↦ ?_, fun i j l ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL3Table_apply]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL3Table_apply]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL3Table_apply]

omit [NeZero (2 : F)] in
/-- Biderivation classification for `L₃` (Theorem 3.2, item 3). -/
theorem threeDimL3_bideriv_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL3Table F)),
      (biderMatrixEquiv (threeDimL3Table F) b).1 = (M, N)) ↔
      ∃ x y z a : F,
        M = Matrix.of ![![0, 0, y],
                        ![0, x, z],
                        ![0, 0, 0]] ∧
        N = Matrix.of ![![0, 0, a],
                        ![0, x, z],
                        ![0, 0, 0]] :=
  (exists_biderMatrixEquiv_iff (threeDimL3Table F) M N).trans (threeDimL3_isBiderMatrix_iff M N)

/-! ### Case 4: `L₄` -/

/-- Matrix characterization of `Bider(L₄)` (Theorem 3.2, item 4, lines 471–480). -/
theorem threeDimL4_isBiderMatrix_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    IsBiderMatrix (threeDimL4Table F) M N ↔
      ∃ x y z a b : F,
        M = Matrix.of ![![2 * x, y, z],
                        ![0,     x, 0],
                        ![0,     0, x]] ∧
        N = Matrix.of ![![0, a, b],
                        ![0, x, 0],
                        ![0, 0, x]] := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_3d1
  constructor
  · rintro ⟨hDer, hAnti, hCompat⟩
    have hd110 : M 0 0 = M 1 1 + M 1 1 := by
      simpa [threeDimL4Table_apply, Fin.sum_univ_three] using hDer 1 1 0
    have hd111 : M 1 0 = 0 := by
      simpa [threeDimL4Table_apply, Fin.sum_univ_three] using hDer 1 1 1
    have hd112 : M 2 0 = 0 := by
      simpa [threeDimL4Table_apply, Fin.sum_univ_three] using hDer 1 1 2
    have hd220 : M 0 0 = M 2 2 + M 2 2 := by
      simpa [threeDimL4Table_apply, Fin.sum_univ_three] using hDer 2 2 0
    have hd120 : 0 = M 2 1 + M 1 2 := by
      simpa [threeDimL4Table_apply, Fin.sum_univ_three] using hDer 1 2 0
    have ha110 : N 0 0 = 0 := by
      simpa [threeDimL4Table_apply, Fin.sum_univ_three] using hAnti 1 1 0
    have ha111 : N 1 0 = 0 := by
      simpa [threeDimL4Table_apply, Fin.sum_univ_three] using hAnti 1 1 1
    have ha112 : N 2 0 = 0 := by
      simpa [threeDimL4Table_apply, Fin.sum_univ_three] using hAnti 1 1 2
    have ha120 : 0 = N 2 1 - N 1 2 := by
      simpa [threeDimL4Table_apply, Fin.sum_univ_three] using hAnti 1 2 0
    have hc110 : M 1 1 = N 1 1 := by
      simpa [threeDimL4Table_apply, Fin.sum_univ_three] using hCompat 1 1 0
    have hc220 : M 2 2 = N 2 2 := by
      simpa [threeDimL4Table_apply, Fin.sum_univ_three] using hCompat 2 2 0
    have hc120 : M 1 2 = N 1 2 := by
      simpa [threeDimL4Table_apply, Fin.sum_univ_three] using hCompat 1 2 0
    have hc210 : M 2 1 = N 2 1 := by
      simpa [threeDimL4Table_apply, Fin.sum_univ_three] using hCompat 2 1 0
    have hM00 : M 0 0 = 2 * M 1 1 := by linear_combination hd110
    have hM10 : M 1 0 = 0 := hd111
    have hM20 : M 2 0 = 0 := hd112
    have hM22 : M 2 2 = M 1 1 := mul_left_cancel₀ h2 (by linear_combination -hd220 + hM00)
    have hN00 : N 0 0 = 0 := ha110
    have hN10 : N 1 0 = 0 := ha111
    have hN20 : N 2 0 = 0 := ha112
    have hN11 : N 1 1 = M 1 1 := by linear_combination -hc110
    have hN22 : N 2 2 = M 1 1 := by linear_combination -hc220 + hM22
    have hM12 : M 1 2 = 0 :=
      mul_left_cancel₀ h2 (by linear_combination -hd120 + ha120 + hc120 - hc210)
    have hM21 : M 2 1 = 0 := by linear_combination -hd120 - hM12
    have hN12 : N 1 2 = 0 := by linear_combination -hc120 + hM12
    have hN21 : N 2 1 = 0 := by linear_combination -hc210 + hM21
    refine ⟨M 1 1, M 0 1, M 0 2, N 0 1, N 0 2, ?_, ?_⟩
    · rw [eq_mat3 M, hM00, hM10, hM12, hM20, hM21, hM22]; simp
    · rw [eq_mat3 N, hN00, hN10, hN11, hN12, hN20, hN21, hN22]; simp
  · rintro ⟨x, y, z, a, b, rfl, rfl⟩
    refine ⟨fun i j l ↦ ?_, fun i j l ↦ ?_, fun i j l ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL4Table_apply] <;> ring
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL4Table_apply]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL4Table_apply]

/-- Biderivation classification for `L₄` (Theorem 3.2, item 4). -/
theorem threeDimL4_bideriv_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL4Table F)),
      (biderMatrixEquiv (threeDimL4Table F) b).1 = (M, N)) ↔
      ∃ x y z a b : F,
        M = Matrix.of ![![2 * x, y, z],
                        ![0,     x, 0],
                        ![0,     0, x]] ∧
        N = Matrix.of ![![0, a, b],
                        ![0, x, 0],
                        ![0, 0, x]] :=
  (exists_biderMatrixEquiv_iff (threeDimL4Table F) M N).trans (threeDimL4_isBiderMatrix_iff M N)

/-! ### Case 5: `L₅` -/

/-- Repaired matrix characterization of `Bider(L₅)` over a field `F` with `char(F) ≠ 2`
(Theorem 3.2, item 5, lines 481–490). -/
theorem threeDimL5_isBiderMatrix_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    IsBiderMatrix (threeDimL5Table F) M N ↔
      ∃ x y t a b : F,
        M = Matrix.of ![![2 * x, y, t],
                        ![0,     x, 0],
                        ![0,     0, x]] ∧
        N = Matrix.of ![![0, a, b],
                        ![0, x, 0],
                        ![0, 0, x]] := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_3d1
  constructor
  · rintro ⟨hDer, hAnti, hCompat⟩
    have hd110 : M 0 0 = M 1 1 + M 1 1 := by
      simpa [threeDimL5Table_apply, Fin.sum_univ_three] using hDer 1 1 0
    have hd111 : M 1 0 = 0 := by
      simpa [threeDimL5Table_apply, Fin.sum_univ_three] using hDer 1 1 1
    have hd112 : M 2 0 = 0 := by
      simpa [threeDimL5Table_apply, Fin.sum_univ_three] using hDer 1 1 2
    have hd220 : -M 0 0 = -M 2 2 + -M 2 2 := by
      simpa [threeDimL5Table_apply, Fin.sum_univ_three] using hDer 2 2 0
    have hd120 : 0 = -M 2 1 + M 1 2 := by
      simpa [threeDimL5Table_apply, Fin.sum_univ_three] using hDer 1 2 0
    have ha110 : N 0 0 = 0 := by
      simpa [threeDimL5Table_apply, Fin.sum_univ_three] using hAnti 1 1 0
    have ha111 : N 1 0 = 0 := by
      simpa [threeDimL5Table_apply, Fin.sum_univ_three] using hAnti 1 1 1
    have ha112 : N 2 0 = 0 := by
      simpa [threeDimL5Table_apply, Fin.sum_univ_three] using hAnti 1 1 2
    have ha120 : 0 = -N 2 1 - N 1 2 := by
      simpa [threeDimL5Table_apply, Fin.sum_univ_three] using hAnti 1 2 0
    have hc110 : M 1 1 = N 1 1 := by
      simpa [threeDimL5Table_apply, Fin.sum_univ_three] using hCompat 1 1 0
    have hc220 : M 2 2 = N 2 2 := by
      simpa [threeDimL5Table_apply, Fin.sum_univ_three] using hCompat 2 2 0
    have hc120 : M 1 2 = N 1 2 := by
      simpa [threeDimL5Table_apply, Fin.sum_univ_three] using hCompat 1 2 0
    have hc210 : M 2 1 = N 2 1 := by
      simpa [threeDimL5Table_apply, Fin.sum_univ_three] using hCompat 2 1 0
    have hM00 : M 0 0 = 2 * M 1 1 := by linear_combination hd110
    have hM10 : M 1 0 = 0 := hd111
    have hM20 : M 2 0 = 0 := hd112
    have hM22 : M 2 2 = M 1 1 := mul_left_cancel₀ h2 (by linear_combination hd220 + hM00)
    have hN00 : N 0 0 = 0 := ha110
    have hN10 : N 1 0 = 0 := ha111
    have hN20 : N 2 0 = 0 := ha112
    have hN11 : N 1 1 = M 1 1 := by linear_combination -hc110
    have hN22 : N 2 2 = M 1 1 := by rw [← hc220, hM22]
    have hM12 : M 1 2 = 0 :=
      mul_left_cancel₀ h2 (by linear_combination -hd120 + ha120 + hc120 + hc210)
    have hM21 : M 2 1 = 0 := by linear_combination hd120 + hM12
    have hN12 : N 1 2 = 0 := by linear_combination -hc120 + hM12
    have hN21 : N 2 1 = 0 := by linear_combination -hc210 + hM21
    refine ⟨M 1 1, M 0 1, M 0 2, N 0 1, N 0 2, ?_, ?_⟩
    · rw [eq_mat3 M, hM00, hM10, hM12, hM20, hM21, hM22]; simp
    · rw [eq_mat3 N, hN00, hN10, hN11, hN12, hN20, hN21, hN22]; simp
  · rintro ⟨x, y, t, a, b, rfl, rfl⟩
    refine ⟨fun i j l ↦ ?_, fun i j l ↦ ?_, fun i j l ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL5Table_apply] <;> ring
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL5Table_apply]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL5Table_apply]

/-- Biderivation classification for `L₅` (Theorem 3.2, item 5). -/
theorem threeDimL5_bideriv_iff (M N : Matrix (Fin 3) (Fin 3) F) :
    (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL5Table F)),
      (biderMatrixEquiv (threeDimL5Table F) b).1 = (M, N)) ↔
      ∃ x y t a b : F,
        M = Matrix.of ![![2 * x, y, t],
                        ![0,     x, 0],
                        ![0,     0, x]] ∧
        N = Matrix.of ![![0, a, b],
                        ![0, x, 0],
                        ![0, 0, x]] :=
  (exists_biderMatrixEquiv_iff (threeDimL5Table F) M N).trans (threeDimL5_isBiderMatrix_iff M N)

/-! ### Case 6: `L₇(α)` (`α ≠ 0`) -/

/-- Matrix characterization of `Bider(L₇(α))` for `α ≠ 0` with `γ = (4α - 1) / (2α)`
(Theorem 3.2, item 6, lines 491–500). -/
theorem threeDimL7_isBiderMatrix_iff {α : F} (hα : α ≠ 0)
    (M N : Matrix (Fin 3) (Fin 3) F) :
    IsBiderMatrix (threeDimL7Table F α) M N ↔
      ∃ x y z a b : F,
        let γ : F := (4 * α - 1) / (2 * α)
        M = Matrix.of ![![γ * x, y,               z],
                        ![0,     x,               x / 2],
                        ![0,     -(x / (2 * α)), (γ - 1) * x]] ∧
        N = Matrix.of ![![0, a,               b],
                        ![0, x,               x / 2],
                        ![0, -(x / (2 * α)), (γ - 1) * x]] := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_3d1
  have h2α : 2 * α ≠ 0 := mul_ne_zero h2 hα
  constructor
  · rintro ⟨hDer, hAnti, hCompat⟩
    have hd111 : M 1 0 = 0 := by
      simpa [threeDimL7Table_apply, Fin.sum_univ_three] using hDer 1 1 1
    have hd112 : M 2 0 = 0 := by
      simpa [threeDimL7Table_apply, Fin.sum_univ_three] using hDer 1 1 2
    have hd210 : 0 = M 1 2 + M 2 1 * α := by
      simpa [threeDimL7Table_apply, Fin.sum_univ_three] using hDer 2 1 0
    have hd110 : M 0 0 = M 1 1 + (M 1 1 + M 2 1) := by
      simpa [threeDimL7Table_apply, Fin.sum_univ_three] using hDer 1 1 0
    have hd120 : M 0 0 = M 1 1 + M 2 1 * α + (M 1 2 + M 2 2) := by
      simpa [threeDimL7Table_apply, Fin.sum_univ_three] using hDer 1 2 0
    have ha110 : N 0 0 = 0 := by
      simpa [threeDimL7Table_apply, Fin.sum_univ_three] using hAnti 1 1 0
    have ha111 : N 1 0 = 0 := by
      simpa [threeDimL7Table_apply, Fin.sum_univ_three] using hAnti 1 1 1
    have ha112 : N 2 0 = 0 := by
      simpa [threeDimL7Table_apply, Fin.sum_univ_three] using hAnti 1 1 2
    have ha120 : N 0 0 = N 1 1 + N 2 1 * α - N 1 2 := by
      simpa [threeDimL7Table_apply, Fin.sum_univ_three] using hAnti 1 2 0
    have hc210 : M 2 1 = N 2 1 ∨ α = 0 := by
      simpa [threeDimL7Table_apply, Fin.sum_univ_three] using hCompat 2 1 0
    have hc110 : M 1 1 + M 2 1 = N 1 1 + N 2 1 := by
      simpa [threeDimL7Table_apply, Fin.sum_univ_three] using hCompat 1 1 0
    have hc220 : M 2 2 = N 2 2 ∨ α = 0 := by
      simpa [threeDimL7Table_apply, Fin.sum_univ_three] using hCompat 2 2 0
    have hc120 : M 1 2 + M 2 2 = N 1 2 + N 2 2 := by
      simpa [threeDimL7Table_apply, Fin.sum_univ_three] using hCompat 1 2 0
    have hM10 : M 1 0 = 0 := hd111
    have hM20 : M 2 0 = 0 := hd112
    have hN00 : N 0 0 = 0 := ha110
    have hN10 : N 1 0 = 0 := ha111
    have hN20 : N 2 0 = 0 := ha112
    have hN21 : N 2 1 = M 2 1 := (hc210.resolve_right hα).symm
    have hN11 : N 1 1 = M 1 1 := by linear_combination -hc110 - hN21
    have hN22 : N 2 2 = M 2 2 := (hc220.resolve_right hα).symm
    have hN12 : N 1 2 = M 1 2 := by linear_combination -hc120 - hN22
    have hM12 : M 1 2 = M 1 1 / 2 := by
      apply mul_left_cancel₀ h2
      have hmul : (2 : F) * (M 1 1 / 2) = M 1 1 := mul_div_cancel₀ _ h2
      linear_combination -hmul + ha120 - hN00 + hN11 + α * hN21 - hN12 - hd210
    have hM21 : M 2 1 = -(M 1 1 / (2 * α)) := by
      apply mul_left_cancel₀ h2α
      calc
        (2 * α) * M 2 1 = -(2 * M 1 2) := by linear_combination -2 * hd210
        _ = -M 1 1 := by rw [hM12, mul_div_cancel₀ _ h2]
        _ = (2 * α) * -(M 1 1 / (2 * α)) := by rw [mul_neg, mul_div_cancel₀ _ h2α]
    have hM22 : M 2 2 = ((4 * α - 1) / (2 * α) - 1) * M 1 1 := by
      apply mul_left_cancel₀ h2α
      calc
        (2 * α) * M 2 2 = (2 * α) * (M 1 1 + (M 1 1 + M 2 1) - M 1 1 - M 2 1 * α - M 1 2) := by
          congr 1; linear_combination hd110 - hd120
        _ = (2 * α) * M 1 1 + (2 * α) * M 2 1 - (2 * α) * (M 1 2 + M 2 1 * α) := by ring
        _ = (2 * α) * M 1 1 - M 1 1 := by
          rw [← hd210, mul_zero, sub_zero, hM21, mul_neg, mul_div_cancel₀ _ h2α]; ring
        _ = ((2 * α) * ((4 * α - 1) / (2 * α)) - 2 * α) * M 1 1 := by
          rw [mul_div_cancel₀ _ h2α]; ring
        _ = (2 * α) * (((4 * α - 1) / (2 * α) - 1) * M 1 1) := by ring
    have hM00 : M 0 0 = (4 * α - 1) / (2 * α) * M 1 1 := by
      apply mul_left_cancel₀ h2α
      calc
        (2 * α) * M 0 0 = (2 * α) * (M 1 1 + (M 1 1 + M 2 1)) := by rw [hd110]
        _ = 4 * α * M 1 1 + (2 * α) * M 2 1 := by ring
        _ = (4 * α - 1) * M 1 1 := by
          rw [hM21, mul_neg, mul_div_cancel₀ _ h2α]; ring
        _ = ((2 * α) * ((4 * α - 1) / (2 * α))) * M 1 1 := by
          rw [mul_div_cancel₀ _ h2α]
        _ = (2 * α) * ((4 * α - 1) / (2 * α) * M 1 1) := by ring
    refine ⟨M 1 1, M 0 1, M 0 2, N 0 1, N 0 2, ?_, ?_⟩
    · rw [eq_mat3 M, hM00, hM10, hM12, hM20, hM21, hM22]; simp
    · rw [eq_mat3 N, hN00, hN10, hN11, hN12, hN20, hN21, hN22, hM12, hM21, hM22]; simp
  · rintro ⟨x, y, z, a, b, rfl, rfl⟩
    refine ⟨fun i j l ↦ ?_, fun i j l ↦ ?_, fun i j l ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL7Table_apply, Fin.sum_univ_three] <;> field_simp <;> ring
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL7Table_apply, Fin.sum_univ_three] <;> field_simp <;> ring
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL7Table_apply, Fin.sum_univ_three]

/-- Biderivation classification for `L₇(α)` when `α ≠ 0` (Theorem 3.2, item 6). -/
theorem threeDimL7_bideriv_iff {α : F} (hα : α ≠ 0) (M N : Matrix (Fin 3) (Fin 3) F) :
    (∃ b : RightLeibnizBiderivation F (TableLeibniz F 3 (threeDimL7Table F α)),
      (biderMatrixEquiv (threeDimL7Table F α) b).1 = (M, N)) ↔
      ∃ x y z a b : F,
        let γ : F := (4 * α - 1) / (2 * α)
        M = Matrix.of ![![γ * x, y,               z],
                        ![0,     x,               x / 2],
                        ![0,     -(x / (2 * α)), (γ - 1) * x]] ∧
        N = Matrix.of ![![0, a,               b],
                        ![0, x,               x / 2],
                        ![0, -(x / (2 * α)), (γ - 1) * x]] :=
  (exists_biderMatrixEquiv_iff (threeDimL7Table F α) M N).trans
    (threeDimL7_isBiderMatrix_iff hα M N)

end ThreeDimPart1

end Papers.arxiv_2209_07892
