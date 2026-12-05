module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Mancini, "Biderivations of
   low-dimensional Leibniz algebras", arXiv:2209.07892, https://arxiv.org/abs/2209.07892v1, DOI:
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
# Biderivations of the Dieudonné Leibniz Algebra `𝔡₁` and Two-Dimensional Leibniz Algebras

This module formalizes Section 2 (Remarks 2.4–2.5 and Example 2.7 on the four-dimensional
Dieudonné right Leibniz algebra `𝔡₁`) and Section 3.1 (the absence of non-trivial one-dimensional
Leibniz algebras and the complete classification of derivations, anti-derivations, biderivations,
and inner biderivations of the two non-isomorphic two-dimensional non-Lie Leibniz algebras `L₁`
and `L₂` over a field `F` with `char(F) ≠ 2`).

## Main declarations

- `antiDeriv_lieDeriv_rightModule`, `antiDeriv_leftAction_leftModule`,
  `antiDeriv_vanish_leibnizKernel`: Remarks 2.4–2.5 on the `Der(L)`-module actions on
  anti-derivations and vanishing on `Leib(L)`.
- `dieudonne1_isDerMatrix_iff`, `dieudonne1_isAntiDerMatrix_iff`, `dieudonne1_isBiderMatrix_iff`,
  `dieudonne1_bideriv_iff`, `dieudonne1_mem_range_innerBideriv_iff`: Example 2.7 computing
  `Der(𝔡₁)`, `AntiDer(𝔡₁)`, `Bider(𝔡₁)`, and inner biderivations of `𝔡₁`.
- `oneDim_table_isAbelian`, `oneDim_isAbelian`: absence of non-trivial one-dimensional right
  Leibniz algebras (both via structure constants and coordinate-free).
- `twoDimL1_isSymmetric`, `twoDimL1_isNilpotent`, `twoDimL2_not_isSymmetric`, `twoDimL2_isSolvable`:
  structural properties of `L₁` and `L₂`.
- `twoDimL1_bideriv_iff`, `twoDimL1_mem_range_innerBideriv_iff`, `twoDimL2_bideriv_iff`,
  `twoDimL2_innerBideriv_surjective`: complete description of `Bider(L₁)` and `Bider(L₂)` and
  their inner biderivations.

## Source correspondence

- `Biderivations_of_low-dimensional_Leibniz_algebras.tex`, lines 180–194 (Remarks 2.4–2.5):
  `antiDeriv_lieDeriv_rightModule`, `antiDeriv_leftAction_leftModule`,
  `antiDeriv_vanish_leibnizKernel`.
- `Biderivations_of_low-dimensional_Leibniz_algebras.tex`, lines 223–298 (Example 2.7):
  `dieudonne1_isDerMatrix_iff`, `dieudonne1_isAntiDerMatrix_iff`, `dieudonne1_isBiderMatrix_iff`,
  `dieudonne1_bideriv_iff`, `dieudonne1_mem_range_innerBideriv_iff`.
- `Biderivations_of_low-dimensional_Leibniz_algebras.tex`, lines 302–366 (Section 3.1):
  `oneDim_table_isAbelian`, `oneDim_isAbelian`, `twoDimL1_isSymmetric`, `twoDimL1_isNilpotent`,
  `twoDimL2_not_isSymmetric`, `twoDimL2_isSolvable`, `twoDimL1_bideriv_iff`,
  `twoDimL1_mem_range_innerBideriv_iff`, `twoDimL2_bideriv_iff`,
  `twoDimL2_innerBideriv_surjective`.

## Formalization notes

- **Remark 2.4 (`lines 180–186`)**: The source defines `d · D := [D, d] = D ∘ d - d ∘ D` and calls
  it a left `Der(L)`-module action; this bracket order defines a **right** `Der(L)`-module action
  `[[D, d₁], d₂] - [[D, d₂], d₁] = [D, [d₁, d₂]]` (`antiDeriv_lieDeriv_rightModule`), whereas the
  opposite bracket `[d, D] = d ∘ D - D ∘ d = -D.lieDeriv d` defines a **left** `Der(L)`-module
  action (`antiDeriv_leftAction_leftModule`).
- **Example 2.7 (`lines 251, 257–258, 278–279`)**: On `line 251`, the equation from `[e₃, e₂] = z`
  is printed as `-a₁₂ - a₂₂ - a₃₃ = 0` instead of `-a₁₂ - a₂₂ + a₃₃ = 0` (the sign mismatch on `a₃₃`
  would together with `line 250` force `a₃₃ = 0`). Moreover, from `a₁₁ + a₂₁ + a₃₃ = 0`
  (`line 249`), one gets `a₃₃ = -(a₁₁ + a₂₁)` and `a₂₂ = -(a₁₁ + a₂₁) - a₁₂` (minus sign omitted
  on `lines 257–258`, formalized with the corrected sign in `dieudonne1_isAntiDerMatrix_iff`),
  yielding the top-left `2 × 2` block
  `Matrix.of ![![(x - y) / 2, (y - x) / 2], ![-(x + y) / 2, (y + x) / 2]]` for `D` in
  `Bider(𝔡₁)` (`lines 278–279`). See `Papers/arxiv_2209_07892/README.md`.
-/

public section

namespace Papers.arxiv_2209_07892

open Matrix

section GeneralRemarks

variable {R : Type*} {A : Type*} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- Remark 2.4: The bracket `d · D := [D, d] = D ∘ d - d ∘ D` defines a right `Der(A)`-module
action on anti-derivations: `[[D, d₁], d₂] - [[D, d₂], d₁] = [D, [d₁, d₂]]`. -/
theorem antiDeriv_lieDeriv_rightModule (D : RightLeibnizAntiDerivation R A)
    (d₁ d₂ : RightLeibnizDerivation R A) :
    (D.lieDeriv d₁).lieDeriv d₂ - (D.lieDeriv d₂).lieDeriv d₁ = D.lieDeriv ⁅d₁, d₂⁆ := by
  ext x
  simp only [RightLeibnizAntiDerivation.sub_apply, RightLeibnizAntiDerivation.lieDeriv_apply,
    RightLeibnizDerivation.bracket_apply, map_sub]
  abel

/-- Remark 2.4 (left-module bracket order): The opposite bracket
`[d, D] = d ∘ D - D ∘ d = -D.lieDeriv d` defines a left `Der(A)`-module action on
anti-derivations: `[⁅d₁, d₂⁆, D] = [d₁, [d₂, D]] - [d₂, [d₁, D]]`. -/
theorem antiDeriv_leftAction_leftModule (D : RightLeibnizAntiDerivation R A)
    (d₁ d₂ : RightLeibnizDerivation R A) :
    let act : RightLeibnizDerivation R A → RightLeibnizAntiDerivation R A →
        RightLeibnizAntiDerivation R A := fun d D ↦ -D.lieDeriv d
    act ⁅d₁, d₂⁆ D = act d₁ (act d₂ D) - act d₂ (act d₁ D) := by
  intro act
  ext x
  simp only [act, RightLeibnizAntiDerivation.neg_apply, RightLeibnizAntiDerivation.sub_apply,
    RightLeibnizAntiDerivation.lieDeriv_apply, RightLeibnizDerivation.bracket_apply,
    map_neg, map_sub]
  abel

/-- Remark 2.5: Every anti-derivation `D` vanishes on `⁅x, x⁆` and on `Leib(A)`. -/
theorem antiDeriv_vanish_leibnizKernel (D : RightLeibnizAntiDerivation R A) :
    (∀ x : A, D ⁅x, x⁆ = 0) ∧
      ∀ z ∈ RightLeibnizAlgebra.leibnizKernel R A, D z = 0 :=
  ⟨fun x ↦ D.map_lie_self x, fun z hz ↦ by
    have hmem : z ∈ LinearMap.ker (D : A →ₗ[R] A) :=
      RightLeibnizAntiDerivation.leibnizKernel_le_ker D hz
    exact LinearMap.mem_ker.mp hmem⟩

end GeneralRemarks

section MatrixHelpers

private theorem eq_mat2 {F : Type*} (M : Matrix (Fin 2) (Fin 2) F) :
    M = Matrix.of ![![M 0 0, M 0 1], ![M 1 0, M 1 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem eq_mat4 {F : Type*} (M : Matrix (Fin 4) (Fin 4) F) :
    M = Matrix.of ![![M 0 0, M 0 1, M 0 2, M 0 3],
                    ![M 1 0, M 1 1, M 1 2, M 1 3],
                    ![M 2 0, M 2 1, M 2 2, M 2 3],
                    ![M 3 0, M 3 1, M 3 2, M 3 3]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

end MatrixHelpers

/-! ### Example 2.7: The four-dimensional Dieudonné Leibniz algebra `𝔡₁` -/

section Dieudonne1

variable {F : Type*} [Field F] [NeZero (2 : F)]

private lemma two_ne_zero' : (2 : F) ≠ 0 := NeZero.ne (2 : F)

/-- Characterization of derivation matrices of the 4D Dieudonné Leibniz algebra `𝔡₁`
(Example 2.7, line 230). -/
theorem dieudonne1_isDerMatrix_iff (M : Matrix (Fin 4) (Fin 4) F) :
    IsDerMatrix (dieudonne1Table F) M ↔
      ∃ x y α a₁ a₂ a₃ : F,
        M = Matrix.of ![![x,  0,  α,  0],
                        ![0,  x,  0,  0],
                        ![0,  0,  y,  0],
                        ![a₁, a₂, a₃, x + y]] := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero'
  constructor
  · intro hM
    have h11 : 0 = M 2 1 + M 2 1 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hM 1 1 3
    have h22 : 0 = M 0 2 + M 1 2 + (-M 0 2 + M 1 2) := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hM 2 2 3
    have h01 : 0 = M 2 0 + M 2 1 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hM 0 1 3
    have h03 : 0 = M 2 3 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hM 0 3 3
    have h23 : 0 = -M 0 3 + M 1 3 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hM 2 3 3
    have h32 : 0 = M 0 3 + M 1 3 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hM 3 2 3
    have h02 : M 3 3 = M 0 0 + M 1 0 + M 2 2 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hM 0 2 3
    have h20 : -M 3 3 = -M 2 2 + (-M 0 0 + M 1 0) := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hM 2 0 3
    have h12 : M 3 3 = M 0 1 + M 1 1 + M 2 2 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hM 1 2 3
    have h21 : M 3 3 = M 2 2 + (-M 0 1 + M 1 1) := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hM 2 1 3
    have hM21 : M 2 1 = 0 := mul_left_cancel₀ h2 (by linear_combination -h11)
    have hM12 : M 1 2 = 0 := mul_left_cancel₀ h2 (by linear_combination -h22)
    have hM20 : M 2 0 = 0 := by linear_combination -h01 - hM21
    have hM23 : M 2 3 = 0 := by linear_combination -h03
    have hM13 : M 1 3 = 0 := mul_left_cancel₀ h2 (by linear_combination -h23 - h32)
    have hM03 : M 0 3 = 0 := by linear_combination -h32 - hM13
    have hM10 : M 1 0 = 0 := mul_left_cancel₀ h2 (by linear_combination -h02 - h20)
    have hM33 : M 3 3 = M 0 0 + M 2 2 := by linear_combination h02 + hM10
    have hM01 : M 0 1 = 0 := mul_left_cancel₀ h2 (by linear_combination -h12 + h21)
    have hM11 : M 1 1 = M 0 0 := by linear_combination -h12 + h02 - hM01 + hM10
    refine ⟨M 0 0, M 2 2, M 0 2, M 3 0, M 3 1, M 3 2, ?_⟩
    rw [eq_mat4 M, hM01, hM03, hM10, hM11, hM12, hM13, hM20, hM21, hM23, hM33]
    simp
  · rintro ⟨x, y, α, a₁, a₂, a₃, rfl⟩ i j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [dieudonne1Table_apply, Fin.sum_univ_four]; ring

/-- Repaired characterization of anti-derivation matrices of the 4D Dieudonné Leibniz algebra
`𝔡₁` over a field `F` with `char(F) ≠ 2` (Example 2.7, lines 237–261). -/
theorem dieudonne1_isAntiDerMatrix_iff (N : Matrix (Fin 4) (Fin 4) F) :
    IsAntiDerMatrix (dieudonne1Table F) N ↔
      ∃ a₁₁ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ A₁ A₂ A₃ : F,
        N = Matrix.of ![![a₁₁, a₁₂,                a₁₃,          0],
                        ![a₂₁, -(a₁₁ + a₂₁) - a₁₂, a₂₃,          0],
                        ![a₃₁, -a₃₁,               -(a₁₁ + a₂₁), 0],
                        ![A₁,  A₂,                 A₃,           0]] := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero'
  constructor
  · intro hN
    have hN03 : N 0 3 = 0 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hN 0 2 0
    have hN13 : N 1 3 = 0 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hN 0 2 1
    have hN23 : N 2 3 = 0 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hN 0 2 2
    have ha01 : 0 = N 2 0 + N 2 1 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hN 0 1 3
    have ha02 : N 3 3 = N 0 0 + N 1 0 + N 2 2 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hN 0 2 3
    have ha12 : N 3 3 = N 0 1 + N 1 1 - N 2 2 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hN 1 2 3
    have ha21 : N 3 3 = N 2 2 - (N 0 1 + N 1 1) := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hN 2 1 3
    have hN33 : N 3 3 = 0 := mul_left_cancel₀ h2 (by linear_combination ha12 + ha21)
    have hN21 : N 2 1 = -N 2 0 := by linear_combination -ha01
    have hN22 : N 2 2 = -(N 0 0 + N 1 0) := by linear_combination -ha02 + hN33
    have hN11 : N 1 1 = -(N 0 0 + N 1 0) - N 0 1 := by linear_combination -ha12 + hN33 + hN22
    refine ⟨N 0 0, N 0 1, N 0 2, N 1 0, N 1 2, N 2 0, N 3 0, N 3 1, N 3 2, ?_⟩
    rw [eq_mat4 N, hN03, hN11, hN13, hN21, hN22, hN23, hN33]
    simp
  · rintro ⟨a₁₁, a₁₂, a₁₃, a₂₁, a₂₃, a₃₁, A₁, A₂, A₃, rfl⟩ i j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [dieudonne1Table_apply, Fin.sum_univ_four]

/-- Repaired characterization of biderivation matrix pairs `(M, N)` of the 4D Dieudonné Leibniz
algebra `𝔡₁` over a field `F` with `char(F) ≠ 2` (Example 2.7, lines 272–283). -/
theorem dieudonne1_isBiderMatrix_iff (M N : Matrix (Fin 4) (Fin 4) F) :
    IsBiderMatrix (dieudonne1Table F) M N ↔
      ∃ x y α β a₁ a₂ a₃ A₁ A₂ A₃ : F,
        M = Matrix.of ![![x,  0,  α,  0],
                        ![0,  x,  0,  0],
                        ![0,  0,  y,  0],
                        ![a₁, a₂, a₃, x + y]] ∧
        N = Matrix.of ![![(x - y) / 2,  (y - x) / 2, α + β, 0],
                        ![-(x + y) / 2, (y + x) / 2, β,     0],
                        ![0,            0,           y,     0],
                        ![A₁,           A₂,          A₃,    0]] := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero'
  constructor
  · rintro ⟨hDer, hAnti, hCompat⟩
    obtain ⟨x, y, α, a₁, a₂, a₃, hM⟩ := (dieudonne1_isDerMatrix_iff M).mp hDer
    subst hM
    have ha03 : 0 = N 2 3 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hAnti 0 3 3
    have ha23 : 0 = -N 1 3 + -N 0 3 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hAnti 2 3 3
    have ha12 : N 3 3 = N 0 1 + N 1 1 - N 2 2 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hAnti 1 2 3
    have ha21 : N 3 3 = N 2 2 - (N 0 1 + N 1 1) := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hAnti 2 1 3
    have ha02 : N 3 3 = N 0 0 + N 1 0 + N 2 2 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hAnti 0 2 3
    have hc23 : 0 = -N 0 3 + N 1 3 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hCompat 2 3 3
    have hc00 : 0 = N 2 0 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hCompat 0 0 3
    have hc20 : -x = -N 0 0 + N 1 0 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hCompat 2 0 3
    have hc01 : 0 = N 2 1 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hCompat 0 1 3
    have hc21 : x = -N 0 1 + N 1 1 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hCompat 2 1 3
    have hc02 : y = N 2 2 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hCompat 0 2 3
    have hc22 : -α = -N 0 2 + N 1 2 := by
      simpa [dieudonne1Table_apply, Fin.sum_univ_four] using hCompat 2 2 3
    have hN23 : N 2 3 = 0 := ha03.symm
    have hN03 : N 0 3 = 0 :=
      (mul_eq_zero.mp (by linear_combination ha23 + hc23 : (2 : F) * N 0 3 = 0)).resolve_left h2
    have hN13 : N 1 3 = 0 := by linear_combination ha23 - hN03
    have hN33 : N 3 3 = 0 := mul_left_cancel₀ h2 (by linear_combination ha12 + ha21)
    have hN20 : N 2 0 = 0 := hc00.symm
    have hN21 : N 2 1 = 0 := hc01.symm
    have hN22 : N 2 2 = y := hc02.symm
    have hN00 : N 0 0 = (x - y) / 2 := by
      apply mul_left_cancel₀ h2
      have hmul : (2 : F) * ((x - y) / 2) = x - y := mul_div_cancel₀ _ h2
      linear_combination -ha02 + hc20 - hN22 + hN33 - hmul
    have hN10 : N 1 0 = -(x + y) / 2 := by
      apply mul_left_cancel₀ h2
      have hmul : (2 : F) * (-(x + y) / 2) = -(x + y) := mul_div_cancel₀ _ h2
      linear_combination -ha02 - hc20 - hN22 + hN33 - hmul
    have hN01 : N 0 1 = (y - x) / 2 := by
      apply mul_left_cancel₀ h2
      have hmul : (2 : F) * ((y - x) / 2) = y - x := mul_div_cancel₀ _ h2
      linear_combination -ha12 + hc21 + hN22 + hN33 - hmul
    have hN11 : N 1 1 = (y + x) / 2 := by
      apply mul_left_cancel₀ h2
      have hmul : (2 : F) * ((y + x) / 2) = y + x := mul_div_cancel₀ _ h2
      linear_combination -ha12 - hc21 + hN22 + hN33 - hmul
    have hN02 : N 0 2 = α + N 1 2 := by linear_combination hc22
    refine ⟨x, y, α, N 1 2, a₁, a₂, a₃, N 3 0, N 3 1, N 3 2, rfl, ?_⟩
    rw [eq_mat4 N, hN00, hN01, hN02, hN03, hN10, hN11, hN13, hN20, hN21, hN22, hN23, hN33]
    simp
  · rintro ⟨x, y, α, β, a₁, a₂, a₃, A₁, A₂, A₃, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (dieudonne1_isDerMatrix_iff _).mpr ⟨x, y, α, a₁, a₂, a₃, rfl⟩
    · intro i j l
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [dieudonne1Table_apply, Fin.sum_univ_four] <;> field_simp <;> ring
    · intro i j l
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [dieudonne1Table_apply, Fin.sum_univ_four] <;> field_simp <;> ring

/-- Classification of `RightLeibnizBiderivation F (TableLeibniz F 4 (dieudonne1Table F))`
via its standard-basis matrix representation (Example 2.7). -/
theorem dieudonne1_bideriv_iff (M N : Matrix (Fin 4) (Fin 4) F) :
    (∃ b : RightLeibnizBiderivation F (TableLeibniz F 4 (dieudonne1Table F)),
        (biderMatrixEquiv (dieudonne1Table F) b).1 = (M, N)) ↔
      ∃ x y α β a₁ a₂ a₃ A₁ A₂ A₃ : F,
        M = Matrix.of ![![x,  0,  α,  0],
                        ![0,  x,  0,  0],
                        ![0,  0,  y,  0],
                        ![a₁, a₂, a₃, x + y]] ∧
        N = Matrix.of ![![(x - y) / 2,  (y - x) / 2, α + β, 0],
                        ![-(x + y) / 2, (y + x) / 2, β,     0],
                        ![0,            0,           y,     0],
                        ![A₁,           A₂,          A₃,    0]] := by
  constructor
  · rintro ⟨b, hb⟩
    have h := (biderMatrixEquiv (dieudonne1Table F) b).2
    rw [mem_biderMatrixSubmodule_iff, hb] at h
    exact (dieudonne1_isBiderMatrix_iff M N).mp h
  · intro h
    have hMN := (dieudonne1_isBiderMatrix_iff M N).mpr h
    exact ⟨(biderMatrixEquiv (dieudonne1Table F)).symm ⟨(M, N), hMN⟩, by simp⟩

/-- Characterization of inner biderivation matrices of `𝔡₁` (Example 2.7, lines 284–297). -/
theorem dieudonne1_innerBiderMatrix_iff (M N : Matrix (Fin 4) (Fin 4) F) :
    (∃ u : TableLeibniz F 4 (dieudonne1Table F),
      innerBiderMatrix (dieudonne1Table F) u = (M, N)) ↔
      ∃ a₁ a₃ A₃ : F,
        M = Matrix.of ![![0,  0,  0,  0],
                        ![0,  0,  0,  0],
                        ![0,  0,  0,  0],
                        ![a₁, a₁, a₃, 0]] ∧
        N = Matrix.of ![![0,  0,   0,  0],
                        ![0,  0,   0,  0],
                        ![0,  0,   0,  0],
                        ![a₁, -a₁, A₃, 0]] := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero'
  constructor
  · rintro ⟨u, hu⟩
    injection hu with hM hN
    refine ⟨-u.val 2, u.val 0 - u.val 1, u.val 0 + u.val 1, ?_, ?_⟩
    · rw [← hM]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [dieudonne1Table_apply, Fin.sum_univ_four]; ring
    · rw [← hN]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [dieudonne1Table_apply, Fin.sum_univ_four]
  · rintro ⟨a₁, a₃, A₃, rfl, rfl⟩
    refine ⟨⟨![(A₃ + a₃) / 2, (A₃ - a₃) / 2, -a₁, 0]⟩, Prod.ext ?_ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [innerBiderMatrix_fst_apply, dieudonne1Table_apply, Fin.sum_univ_four]
      field_simp; ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [innerBiderMatrix_snd_apply, dieudonne1Table_apply, Fin.sum_univ_four]
      field_simp; ring

/-- Characterization of inner biderivations in `RightLeibnizBiderivation F (TableLeibniz F 4
(dieudonne1Table F))` (Example 2.7). -/
theorem dieudonne1_mem_range_innerBideriv_iff
    (b : RightLeibnizBiderivation F (TableLeibniz F 4 (dieudonne1Table F))) :
    b ∈ Set.range
        (RightLeibnizAlgebra.innerBideriv F (TableLeibniz F 4 (dieudonne1Table F))) ↔
      ∃ a₁ a₃ A₃ : F,
        (biderMatrixEquiv (dieudonne1Table F) b).1 =
          (Matrix.of ![![0,  0,  0,  0],
                       ![0,  0,  0,  0],
                       ![0,  0,  0,  0],
                       ![a₁, a₁, a₃, 0]],
           Matrix.of ![![0,  0,   0,  0],
                       ![0,  0,   0,  0],
                       ![0,  0,   0,  0],
                       ![a₁, -a₁, A₃, 0]]) := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [biderMatrixEquiv_innerBideriv]
    obtain ⟨a₁, a₃, A₃, h1, h2⟩ :=
      (dieudonne1_innerBiderMatrix_iff _ _).mp ⟨u, rfl⟩
    exact ⟨a₁, a₃, A₃, Prod.ext h1 h2⟩
  · rintro ⟨a₁, a₃, A₃, hb⟩
    obtain ⟨u, hu⟩ :=
      (dieudonne1_innerBiderMatrix_iff _ _).mpr ⟨a₁, a₃, A₃, rfl, rfl⟩
    refine ⟨u, (biderMatrixEquiv (dieudonne1Table F)).injective ?_⟩
    ext1
    rw [biderMatrixEquiv_innerBideriv, hu, hb]

end Dieudonne1

/-! ### Section 3.1: One- and two-dimensional right Leibniz algebras `L₁` and `L₂` -/

section TwoDim

variable {F : Type*} [Field F] [NeZero (2 : F)]

omit [NeZero (2 : F)] in
/-- Section 3.1 (`line 302`): Every one-dimensional right Leibniz algebra over a field `F` is
abelian (there is no non-trivial one-dimensional Leibniz algebra). -/
theorem oneDim_table_isAbelian (c : Fin 1 → Fin 1 → Fin 1 → F) (hc : IsRightLeibnizTable c) :
    have : Fact (IsRightLeibnizTable c) := ⟨hc⟩
    RightLeibnizAlgebra.IsAbelian F (TableLeibniz F 1 c) := by
  have hc0 : c 0 0 0 = 0 := by simpa using hc 0 0 0 0
  intro _
  ext x
  simp only [Submodule.mem_bot]
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, b, _, _, rfl⟩ := hz
      ext l
      fin_cases l
      simp [TableLeibniz.bracket_val, hc0]
    | zero => rfl
    | add _ _ _ _ h1 h2 => simp [h1, h2]
    | smul r _ _ h1 => simp [h1]
  · rintro rfl
    exact Submodule.zero_mem _

omit [NeZero (2 : F)] in
/-- Section 3.1 (`line 302`): Every one-dimensional right Leibniz algebra over a field `F` is
abelian (coordinate-free statement). -/
theorem oneDim_isAbelian {A : Type*} [RightLeibnizRing A] [RightLeibnizAlgebra F A]
    (hdim : Module.finrank F A = 1) :
    RightLeibnizAlgebra.IsAbelian F A := by
  have : Module.Finite F A := Module.finite_of_finrank_eq_succ hdim
  let b : Module.Basis (Fin 1) F A := Module.finBasisOfFinrankEq F A hdim
  let c : F := b.repr ⁅b 0, b 0⁆ 0
  have hbb : ⁅b 0, b 0⁆ = c • b 0 := by
    have hsum := (b.sum_repr ⁅b 0, b 0⁆).symm
    simpa [c, Fin.sum_univ_one] using hsum
  have hleib : ⁅b 0, ⁅b 0, b 0⁆⁆ = 0 := by
    rw [RightLeibnizRing.lie_leibniz, sub_self]
  have hc2 : (c * c) • b 0 = 0 := by
    rw [hbb, RightLeibnizAlgebra.lie_smul, hbb, smul_smul] at hleib
    exact hleib
  have hc0 : c = 0 := by
    rcases smul_eq_zero.mp hc2 with hcc | h0
    · exact mul_self_eq_zero.mp hcc
    · exact absurd h0 (b.ne_zero 0)
  have hzero : ⁅b 0, b 0⁆ = 0 := by rw [hbb, hc0, zero_smul]
  rw [RightLeibnizAlgebra.isAbelian_iff]
  intro x y
  have hx : x = b.repr x 0 • b 0 := by
    simpa [Fin.sum_univ_one] using (b.sum_repr x).symm
  have hy : y = b.repr y 0 • b 0 := by
    simpa [Fin.sum_univ_one] using (b.sum_repr y).symm
  rw [hx, hy, RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.lie_smul, hzero, smul_zero,
    smul_zero]

omit [NeZero (2 : F)] in
/-- The 2D algebra `L₁` (`[e₂, e₂] = e₁`) is symmetric (`line 313`). -/
theorem twoDimL1_isSymmetric :
    RightLeibnizAlgebra.IsSymmetric F (TableLeibniz F 2 (twoDimL1Table F)) := by
  intro x y z
  ext l
  fin_cases l <;> simp [TableLeibniz.bracket_val, twoDimL1Table_apply, Fin.sum_univ_two]

omit [NeZero (2 : F)] in
/-- The 2D algebra `L₁` is 2-step nilpotent (`line 309`). -/
theorem twoDimL1_isNilpotent :
    RightLeibnizAlgebra.lowerCentralSeries F (TableLeibniz F 2 (twoDimL1Table F)) 1 ≠ ⊥ ∧
      RightLeibnizAlgebra.lowerCentralSeries F (TableLeibniz F 2 (twoDimL1Table F)) 2 = ⊥ := by
  refine ⟨?_, ?_⟩
  · intro hbot
    have hmem :
        ⁅TableLeibniz.basis (twoDimL1Table F) (1 : Fin 2),
          TableLeibniz.basis (twoDimL1Table F) (1 : Fin 2)⁆ ∈
          RightLeibnizAlgebra.lowerCentralSeries F (TableLeibniz F 2 (twoDimL1Table F)) 1 :=
      RightLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrArg (fun z : TableLeibniz F 2 (twoDimL1Table F) ↦ z.val 0) hmem
    simp [twoDimL1Table_apply] at h0
  · rw [eq_bot_iff]
    intro z hz
    change z ∈ RightLeibnizAlgebra.bracketSubmodule F _
      (RightLeibnizAlgebra.bracketSubmodule F _ ⊤ ⊤) ⊤ at hz
    rw [RightLeibnizAlgebra.bracketSubmodule_def] at hz
    induction hz using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, hx, y, _, rfl⟩ := h
      rw [RightLeibnizAlgebra.bracketSubmodule_def] at hx
      induction hx using Submodule.span_induction with
      | mem _ hxy =>
        obtain ⟨a, _, b, _, rfl⟩ := hxy
        rw [Submodule.mem_bot]
        ext l
        fin_cases l <;> simp [TableLeibniz.bracket_val, twoDimL1Table_apply, Fin.sum_univ_two]
      | zero => rw [RightLeibnizRing.zero_lie]; exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => rw [RightLeibnizRing.add_lie]; exact Submodule.add_mem _ ha hb
      | smul r _ _ ha => rw [RightLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ r ha
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => exact Submodule.smul_mem _ r ha

omit [NeZero (2 : F)] in
/-- The 2D algebra `L₂` (`[e₁, e₂] = [e₂, e₂] = e₁`) is not symmetric (`line 313`). -/
theorem twoDimL2_not_isSymmetric :
    ¬ RightLeibnizAlgebra.IsSymmetric F (TableLeibniz F 2 (twoDimL2Table F)) := by
  intro hsym
  let e₂ := TableLeibniz.basis (twoDimL2Table F) (1 : Fin 2)
  have h := congrArg (fun z : TableLeibniz F 2 (twoDimL2Table F) ↦ z.val 0) (hsym e₂ e₂ e₂)
  simp [e₂, TableLeibniz.bracket_val, twoDimL2Table_apply, Fin.sum_univ_two] at h

omit [NeZero (2 : F)] in
/-- The 2D algebra `L₂` is 2-step solvable (`line 310`). -/
theorem twoDimL2_isSolvable :
    RightLeibnizAlgebra.derivedSeries F (TableLeibniz F 2 (twoDimL2Table F)) 1 ≠ ⊥ ∧
      RightLeibnizAlgebra.derivedSeries F (TableLeibniz F 2 (twoDimL2Table F)) 2 = ⊥ := by
  refine ⟨?_, ?_⟩
  · intro hbot
    have hmem :
        ⁅TableLeibniz.basis (twoDimL2Table F) (1 : Fin 2),
          TableLeibniz.basis (twoDimL2Table F) (1 : Fin 2)⁆ ∈
          RightLeibnizAlgebra.derivedSeries F (TableLeibniz F 2 (twoDimL2Table F)) 1 :=
      RightLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrArg (fun z : TableLeibniz F 2 (twoDimL2Table F) ↦ z.val 0) hmem
    simp [twoDimL2Table_apply] at h0
  · rw [eq_bot_iff]
    intro z hz
    change z ∈ RightLeibnizAlgebra.bracketSubmodule F _
      (RightLeibnizAlgebra.bracketSubmodule F _ ⊤ ⊤)
      (RightLeibnizAlgebra.bracketSubmodule F _ ⊤ ⊤) at hz
    rw [RightLeibnizAlgebra.bracketSubmodule_def] at hz
    induction hz using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      rw [RightLeibnizAlgebra.bracketSubmodule_def] at hx hy
      induction hx using Submodule.span_induction with
      | mem _ hxy =>
        obtain ⟨a, _, b, _, rfl⟩ := hxy
        induction hy using Submodule.span_induction with
        | mem _ huv =>
          obtain ⟨u, _, v, _, rfl⟩ := huv
          rw [Submodule.mem_bot]
          ext l
          fin_cases l <;> simp [TableLeibniz.bracket_val, twoDimL2Table_apply, Fin.sum_univ_two]
        | zero => rw [RightLeibnizRing.lie_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ ha hb => rw [RightLeibnizRing.lie_add]; exact Submodule.add_mem _ ha hb
        | smul r _ _ ha => rw [RightLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ r ha
      | zero => rw [RightLeibnizRing.zero_lie]; exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => rw [RightLeibnizRing.add_lie]; exact Submodule.add_mem _ ha hb
      | smul r _ _ ha => rw [RightLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ r ha
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => exact Submodule.smul_mem _ r ha

omit [NeZero (2 : F)] in
/-- Characterization of derivation matrices of the 2D algebra `L₁` (`lines 315–318`). -/
theorem twoDimL1_isDerMatrix_iff (M : Matrix (Fin 2) (Fin 2) F) :
    IsDerMatrix (twoDimL1Table F) M ↔
      ∃ a b : F, M = Matrix.of ![![2 * a, b], ![0, a]] := by
  constructor
  · intro hM
    have h00 : M 0 0 = 2 * M 1 1 := by
      have h110 := hM 1 1 0
      simp [twoDimL1Table_apply] at h110
      linear_combination h110
    have h10 : M 1 0 = 0 := by
      have h111 := hM 1 1 1
      simpa [twoDimL1Table_apply] using h111
    refine ⟨M 1 1, M 0 1, ?_⟩
    rw [eq_mat2 M, h00, h10]
    simp
  · rintro ⟨a, b, rfl⟩ i j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [twoDimL1Table_apply]; ring

omit [NeZero (2 : F)] in
/-- Characterization of anti-derivation matrices of `L₁` and `L₂` (`lines 327–333`). -/
theorem twoDimL1_isAntiDerMatrix_iff (N : Matrix (Fin 2) (Fin 2) F) :
    IsAntiDerMatrix (twoDimL1Table F) N ↔
      ∃ x y : F, N = Matrix.of ![![0, x], ![0, y]] := by
  constructor
  · intro hN
    have h00 : N 0 0 = 0 := by
      have h110 := hN 1 1 0
      simpa [twoDimL1Table_apply] using h110
    have h10 : N 1 0 = 0 := by
      have h111 := hN 1 1 1
      simpa [twoDimL1Table_apply] using h111
    refine ⟨N 0 1, N 1 1, ?_⟩
    rw [eq_mat2 N, h00, h10]
    simp
  · rintro ⟨x, y, rfl⟩ i j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [twoDimL1Table_apply]

omit [NeZero (2 : F)] in
/-- Characterization of biderivation matrix pairs of the 2D algebra `L₁` (`lines 336–343`). -/
theorem twoDimL1_isBiderMatrix_iff (M N : Matrix (Fin 2) (Fin 2) F) :
    IsBiderMatrix (twoDimL1Table F) M N ↔
      ∃ a b x : F, M = Matrix.of ![![2 * a, b], ![0, a]] ∧ N = Matrix.of ![![0, x], ![0, a]] := by
  constructor
  · rintro ⟨hDer, hAnti, hCompat⟩
    obtain ⟨a, b, rfl⟩ := (twoDimL1_isDerMatrix_iff M).mp hDer
    obtain ⟨x, y, rfl⟩ := (twoDimL1_isAntiDerMatrix_iff N).mp hAnti
    have hc := hCompat 1 1 0
    have hya : y = a := by symm; simpa [twoDimL1Table_apply] using hc
    subst y
    exact ⟨a, b, x, rfl, rfl⟩
  · rintro ⟨a, b, x, rfl, rfl⟩
    refine ⟨(twoDimL1_isDerMatrix_iff _).mpr ⟨a, b, rfl⟩,
      (twoDimL1_isAntiDerMatrix_iff _).mpr ⟨x, a, rfl⟩, fun i j l ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [twoDimL1Table_apply]

omit [NeZero (2 : F)] in
/-- Classification of biderivations of the 2D algebra `L₁` (`lines 336–343`). -/
theorem twoDimL1_bideriv_iff (M N : Matrix (Fin 2) (Fin 2) F) :
    (∃ b : RightLeibnizBiderivation F (TableLeibniz F 2 (twoDimL1Table F)),
        (biderMatrixEquiv (twoDimL1Table F) b).1 = (M, N)) ↔
      ∃ a b x : F,
        M = Matrix.of ![![2 * a, b], ![0, a]] ∧
        N = Matrix.of ![![0, x], ![0, a]] := by
  constructor
  · rintro ⟨b, hb⟩
    have h := (biderMatrixEquiv (twoDimL1Table F) b).2
    rw [mem_biderMatrixSubmodule_iff, hb] at h
    exact (twoDimL1_isBiderMatrix_iff M N).mp h
  · intro h
    have hMN := (twoDimL1_isBiderMatrix_iff M N).mpr h
    exact ⟨(biderMatrixEquiv (twoDimL1Table F)).symm ⟨(M, N), hMN⟩, by simp⟩

omit [NeZero (2 : F)] in
/-- Characterization of inner biderivations of `L₁` (`lines 354–364`). -/
theorem twoDimL1_mem_range_innerBideriv_iff
    (b : RightLeibnizBiderivation F (TableLeibniz F 2 (twoDimL1Table F))) :
    b ∈ Set.range
        (RightLeibnizAlgebra.innerBideriv F (TableLeibniz F 2 (twoDimL1Table F))) ↔
      ∃ c : F,
        (biderMatrixEquiv (twoDimL1Table F) b).1 =
          (Matrix.of ![![0, c], ![0, 0]], Matrix.of ![![0, -c], ![0, 0]]) := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [biderMatrixEquiv_innerBideriv]
    refine ⟨-u.val 1, Prod.ext ?_ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [innerBiderMatrix_fst_apply, twoDimL1Table_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [innerBiderMatrix_snd_apply, twoDimL1Table_apply]
  · rintro ⟨c, hb⟩
    refine ⟨⟨![0, -c]⟩, (biderMatrixEquiv (twoDimL1Table F)).injective ?_⟩
    ext1
    rw [biderMatrixEquiv_innerBideriv, hb]
    refine Prod.ext ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [innerBiderMatrix_fst_apply, twoDimL1Table_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [innerBiderMatrix_snd_apply, twoDimL1Table_apply]

omit [NeZero (2 : F)] in
/-- Characterization of derivation matrices of the 2D algebra `L₂` (`lines 322–325`). -/
theorem twoDimL2_isDerMatrix_iff (M : Matrix (Fin 2) (Fin 2) F) :
    IsDerMatrix (twoDimL2Table F) M ↔
      ∃ a : F, M = Matrix.of ![![a, a], ![0, 0]] := by
  constructor
  · intro hM
    have h010 : M 0 0 = M 0 0 + M 1 0 + M 1 1 := by
      simpa [twoDimL2Table_apply, Fin.sum_univ_two] using hM 0 1 0
    have h011 : M 1 0 = 0 := by
      simpa [twoDimL2Table_apply, Fin.sum_univ_two] using hM 0 1 1
    have h110 : M 0 0 = M 0 1 + M 1 1 + M 1 1 := by
      simpa [twoDimL2Table_apply, Fin.sum_univ_two] using hM 1 1 0
    have hM11 : M 1 1 = 0 := by linear_combination -h010 - h011
    have hM01 : M 0 1 = M 0 0 := by linear_combination -h110 - 2 * hM11
    refine ⟨M 0 0, ?_⟩
    rw [eq_mat2 M, h011, hM01, hM11]
    simp
  · rintro ⟨a, rfl⟩ i j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [twoDimL2Table_apply, Fin.sum_univ_two]

omit [NeZero (2 : F)] in
/-- Characterization of anti-derivation matrices of the 2D algebra `L₂` (`lines 327–333`). -/
theorem twoDimL2_isAntiDerMatrix_iff (N : Matrix (Fin 2) (Fin 2) F) :
    IsAntiDerMatrix (twoDimL2Table F) N ↔
      ∃ x y : F, N = Matrix.of ![![0, x], ![0, y]] := by
  constructor
  · intro hN
    have h00 : N 0 0 = 0 := by
      have h110 := hN 1 1 0
      simpa [twoDimL2Table_apply, Fin.sum_univ_two] using h110
    have h10 : N 1 0 = 0 := by
      have h010 := hN 0 1 0
      simpa [twoDimL2Table_apply, Fin.sum_univ_two] using h010
    refine ⟨N 0 1, N 1 1, ?_⟩
    rw [eq_mat2 N, h00, h10]
    simp
  · rintro ⟨x, y, rfl⟩ i j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [twoDimL2Table_apply, Fin.sum_univ_two]

omit [NeZero (2 : F)] in
/-- Characterization of biderivation matrix pairs of the 2D algebra `L₂` (`lines 346–353`). -/
theorem twoDimL2_isBiderMatrix_iff (M N : Matrix (Fin 2) (Fin 2) F) :
    IsBiderMatrix (twoDimL2Table F) M N ↔
      ∃ a x : F, M = Matrix.of ![![a, a], ![0, 0]] ∧ N = Matrix.of ![![0, x], ![0, 0]] := by
  constructor
  · rintro ⟨hDer, hAnti, hCompat⟩
    obtain ⟨a, rfl⟩ := (twoDimL2_isDerMatrix_iff M).mp hDer
    obtain ⟨x, y, rfl⟩ := (twoDimL2_isAntiDerMatrix_iff N).mp hAnti
    have hc := hCompat 0 1 0
    have hy0 : y = 0 := by symm; simpa [twoDimL2Table_apply] using hc
    subst y
    exact ⟨a, x, rfl, rfl⟩
  · rintro ⟨a, x, rfl, rfl⟩
    refine ⟨(twoDimL2_isDerMatrix_iff _).mpr ⟨a, rfl⟩,
      (twoDimL2_isAntiDerMatrix_iff _).mpr ⟨x, 0, rfl⟩, fun i j l ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [twoDimL2Table_apply]

omit [NeZero (2 : F)] in
/-- Classification of biderivations of the 2D algebra `L₂` (`lines 346–353`). -/
theorem twoDimL2_bideriv_iff (M N : Matrix (Fin 2) (Fin 2) F) :
    (∃ b : RightLeibnizBiderivation F (TableLeibniz F 2 (twoDimL2Table F)),
        (biderMatrixEquiv (twoDimL2Table F) b).1 = (M, N)) ↔
      ∃ a x : F,
        M = Matrix.of ![![a, a], ![0, 0]] ∧
        N = Matrix.of ![![0, x], ![0, 0]] := by
  constructor
  · rintro ⟨b, hb⟩
    have h := (biderMatrixEquiv (twoDimL2Table F) b).2
    rw [mem_biderMatrixSubmodule_iff, hb] at h
    exact (twoDimL2_isBiderMatrix_iff M N).mp h
  · intro h
    have hMN := (twoDimL2_isBiderMatrix_iff M N).mpr h
    exact ⟨(biderMatrixEquiv (twoDimL2Table F)).symm ⟨(M, N), hMN⟩, by simp⟩

omit [NeZero (2 : F)] in
/-- Section 3.1 (`line 365`): Every biderivation of the 2D algebra `L₂` is inner. -/
theorem twoDimL2_innerBideriv_surjective :
    Function.Surjective
      (RightLeibnizAlgebra.innerBideriv F (TableLeibniz F 2 (twoDimL2Table F))) := by
  intro b
  obtain ⟨a, x, hM, hN⟩ := (twoDimL2_bideriv_iff _ _).mp ⟨b, rfl⟩
  have hb : (biderMatrixEquiv (twoDimL2Table F) b).1 =
      (Matrix.of ![![a, a], ![0, 0]], Matrix.of ![![0, x], ![0, 0]]) := Prod.ext hM hN
  refine ⟨⟨![x + a, -a]⟩, (biderMatrixEquiv (twoDimL2Table F)).injective ?_⟩
  ext1
  rw [biderMatrixEquiv_innerBideriv, hb]
  refine Prod.ext ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [innerBiderMatrix_fst_apply, twoDimL2Table_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [innerBiderMatrix_snd_apply, twoDimL2Table_apply, Fin.sum_univ_two]

end TwoDim

end Papers.arxiv_2209_07892
