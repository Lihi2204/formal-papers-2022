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

public import Papers.arxiv_2209_07892.DieudonneAndTwoDim
public import Papers.arxiv_2209_07892.ThreeDimPart2
public import Papers.arxiv_2209_07892.GeneralTheory
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Counterexamples and Formalization Notes for `arXiv:2209.07892`

This module exhibits concrete counterexamples over `ℚ` witnessing the source discrepancies and
structural remarks in Mancini (2022) (`arXiv:2209.07892v1`) documented under
`## Formalization Notes` in `Papers/arxiv_2209_07892/README.md`.

## Main declarations

- `erratum_remark_2_4_not_left_module`: on the 2D algebra `L₁` over `ℚ`, `d · D := [D, d]` fails
  the left Lie-module identity `[d₁, d₂] · D = d₁ · (d₂ · D) - d₂ · (d₁ · D)`.
- `erratum_example_2_7_dieudonne1_source_matrix_invalid`: the source's `D`-matrix for `𝔡₁` with
  `x = 0, y = 1` fails `IsAntiDerMatrix (dieudonne1Table ℚ)`.
- `erratum_theorem_3_2_L2_swapped_branches`: for `L₂(1)` (`α = 1 ≠ -1`), `D₁₂ = 1` violates
  `IsAntiDerMatrix`, whereas for `L₂(-1)` (`α = -1`), `(0, E₁₂)` is a valid biderivation.
- `erratum_theorem_3_2_L5_nonzero_z_invalid`: for `L₅`, the source's matrix with `z = 1` fails
  `IsDerMatrix (threeDimL5Table ℚ)`.
- `erratum_theorem_3_2_L8_extra_biderivations`: for `L₈`, `(0, E₁₂)` and `(0, E₁₃)` are
  valid biderivations excluded by the source's formula.
- `erratum_theorem_3_2_L13_off_diagonal_derivation`: for `L₁₃`, `(E₁₂, 0)` is a valid
  biderivation excluded by the source's diagonal `d`-block.
- `note_section_1_leftAnnihilator_not_leftIdeal`: on the 2D algebra `L₂` over `ℚ`, `Z_l(L₂)` is a
  subalgebra (by `leftAnnihilatorSubalgebra`) that fails to be a left ideal.
- `note_section_2_leftMul_not_derivation`: on the 2D algebra `L₂` over `ℚ`, left adjoint
  multiplication `leftMul ℚ _ e₁` fails the Leibniz derivation law.

## Source correspondence

- `Biderivations_of_low-dimensional_Leibniz_algebras.tex`, line 126 (Section 1, left annihilator),
  line 163 (Section 2, left adjoint maps), lines 180–186 (Remark 2.4), lines 257–258, 278–281
  (Example 2.7), lines 442–460 (`L₂(α)`), lines 481–490 (`L₅`), lines 501–510 (`L₈`),
  lines 541–550 (`L₁₃`).
-/

public section

namespace Papers.arxiv_2209_07892

open Matrix

section Counterexamples

/-- **Source discrepancy 1 (Remark 2.4, lines 180–186)**: On `L₁` over `ℚ`, the bracket
`d · D := [D, d]` does not satisfy the left Lie-module law
`[d₁, d₂] · D = d₁ · (d₂ · D) - d₂ · (d₁ · D)`. -/
theorem erratum_remark_2_4_not_left_module :
    ∃ (d₁ d₂ : RightLeibnizDerivation ℚ (TableLeibniz ℚ 2 (twoDimL1Table ℚ)))
      (D : RightLeibnizAntiDerivation ℚ (TableLeibniz ℚ 2 (twoDimL1Table ℚ))),
      D.lieDeriv ⁅d₁, d₂⁆ ≠ (D.lieDeriv d₂).lieDeriv d₁ - (D.lieDeriv d₁).lieDeriv d₂ := by
  have hd₁ : IsDerMatrix (twoDimL1Table ℚ) (Matrix.of ![![2, 0], ![0, 1]]) := by
    intro i j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [twoDimL1Table_apply]; norm_num
  have hd₂ : IsDerMatrix (twoDimL1Table ℚ) (Matrix.of ![![0, 1], ![0, 0]]) := by
    intro i j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [twoDimL1Table_apply]
  have hD : IsAntiDerMatrix (twoDimL1Table ℚ) (Matrix.of ![![0, 0], ![0, 1]]) := by
    intro i j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [twoDimL1Table_apply]
  let d₁ : RightLeibnizDerivation ℚ (TableLeibniz ℚ 2 (twoDimL1Table ℚ)) :=
    ⟨tableLinearOfMatrix (twoDimL1Table ℚ) (Matrix.of ![![2, 0], ![0, 1]]),
      (isDerMatrix_iff_isDerivation _ _).mp hd₁⟩
  let d₂ : RightLeibnizDerivation ℚ (TableLeibniz ℚ 2 (twoDimL1Table ℚ)) :=
    ⟨tableLinearOfMatrix (twoDimL1Table ℚ) (Matrix.of ![![0, 1], ![0, 0]]),
      (isDerMatrix_iff_isDerivation _ _).mp hd₂⟩
  let D : RightLeibnizAntiDerivation ℚ (TableLeibniz ℚ 2 (twoDimL1Table ℚ)) :=
    ⟨tableLinearOfMatrix (twoDimL1Table ℚ) (Matrix.of ![![0, 0], ![0, 1]]),
      (isAntiDerMatrix_iff_isAntiDerivation _ _).mp hD⟩
  refine ⟨d₁, d₂, D, fun heq ↦ ?_⟩
  have hval := congrArg
    (fun f : RightLeibnizAntiDerivation ℚ (TableLeibniz ℚ 2 (twoDimL1Table ℚ)) ↦
      (f (TableLeibniz.basis (twoDimL1Table ℚ) (1 : Fin 2))).val 0) heq
  simp [d₁, d₂, D, RightLeibnizAntiDerivation.lieDeriv_apply,
    RightLeibnizDerivation.bracket_apply, RightLeibnizAntiDerivation.sub_apply,
    TableLeibniz.basis_val, Fin.sum_univ_two] at hval
  norm_num at hval

/-- **Source discrepancy 2 (Example 2.7, lines 278–281)**: For `𝔡₁` over `ℚ` with `x = 0, y = 1`
and all other parameters zero, the source's `D`-matrix fails
`IsAntiDerMatrix (dieudonne1Table ℚ)`. -/
theorem erratum_example_2_7_dieudonne1_source_matrix_invalid :
    ¬ IsAntiDerMatrix (dieudonne1Table ℚ)
        (Matrix.of ![![(1 : ℚ) / 2, (1 : ℚ) / 2, 0, 0],
                     ![(1 : ℚ) / 2, (1 : ℚ) / 2, 0, 0],
                     ![0,           0,           1, 0],
                     ![0,           0,           0, 0]]) := by
  intro hAnti
  have h := hAnti 0 2 3
  simp [dieudonne1Table_apply, Fin.sum_univ_four] at h
  norm_num at h

/-- **Source discrepancy 3 (Theorem 3.2, `L₂(α)`, lines 442–460)**: For `α = 1 ≠ -1`, `D₁₂ = 1`
violates `IsAntiDerMatrix (threeDimL2Table ℚ 1)`, while for `α = -1`, `(0, E₁₂)` is a valid
biderivation. -/
theorem erratum_theorem_3_2_L2_swapped_branches :
    ¬ IsAntiDerMatrix (threeDimL2Table ℚ 1)
        (Matrix.of ![![(0 : ℚ), 1, 0], ![0, 0, 0], ![0, 0, 0]]) ∧
      IsBiderMatrix (threeDimL2Table ℚ (-1)) 0
        (Matrix.of ![![(0 : ℚ), 1, 0], ![0, 0, 0], ![0, 0, 0]]) := by
  refine ⟨?_, ?_⟩
  · intro hAnti
    have h := hAnti 2 1 0
    simp [threeDimL2Table_apply] at h
    norm_num at h
  · refine ⟨fun i j l ↦ ?_, fun i j l ↦ ?_, fun i j l ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL2Table_apply]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL2Table_apply]
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [threeDimL2Table_apply]

/-- **Source discrepancy 4 (Theorem 3.2, `L₅`, lines 481–490)**: For `L₅` over `ℚ`, setting `z = 1`
and all other parameters zero in the source's formula violates
`IsDerMatrix (threeDimL5Table ℚ)`. -/
theorem erratum_theorem_3_2_L5_nonzero_z_invalid :
    ¬ IsDerMatrix (threeDimL5Table ℚ)
        (Matrix.of ![![(0 : ℚ), 0, 0], ![0, 0, -1], ![0, 1, 0]]) := by
  intro hDer
  have h := hDer 1 2 0
  simp [threeDimL5Table_apply] at h
  norm_num at h

/-- **Source discrepancy 5 (Theorem 3.2, `L₈`, lines 501–510)**: For `L₈` over `ℚ`, `(0, E₁₂)` and
`(0, E₁₃)` are valid biderivations missing from the source's formula. -/
theorem erratum_theorem_3_2_L8_extra_biderivations :
    IsBiderMatrix (threeDimL8Table ℚ) 0
        (Matrix.of ![![(0 : ℚ), 1, 0], ![0, 0, 0], ![0, 0, 0]]) ∧
      IsBiderMatrix (threeDimL8Table ℚ) 0
        (Matrix.of ![![(0 : ℚ), 0, 1], ![0, 0, 0], ![0, 0, 0]]) := by
  refine ⟨⟨fun _ _ _ ↦ by simp, fun i j l ↦ ?_, fun i j l ↦ ?_⟩,
          ⟨fun _ _ _ ↦ by simp, fun i j l ↦ ?_, fun i j l ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [threeDimL8Table_apply]
  · fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [threeDimL8Table_apply]
  · fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [threeDimL8Table_apply]
  · fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [threeDimL8Table_apply]

/-- **Source discrepancy 6 (Theorem 3.2, `L₁₃`, lines 541–550)**: For `L₁₃` over `ℚ`, `(E₁₂, 0)` is
a valid biderivation missing from the source's diagonal `d`-block. -/
theorem erratum_theorem_3_2_L13_off_diagonal_derivation :
    IsBiderMatrix (threeDimL13Table ℚ)
        (Matrix.of ![![(0 : ℚ), 1, 0], ![0, 0, 0], ![0, 0, 0]]) 0 := by
  refine ⟨?_, fun _ _ _ ↦ by simp, ?_⟩
  · intro i j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [threeDimL13Table_apply]
  · intro i j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [threeDimL13Table_apply]

/-- **Formalization note (Section 1, line 126)**: On the two-dimensional right Leibniz algebra `L₂`
over `ℚ`, the element `e₀ - e₁` lies in the left annihilator `Z_l(L₂)` (which is a subalgebra by
`leftAnnihilatorSubalgebra`), yet `⁅e₁, e₀ - e₁⁆ ∉ Z_l(L₂)`, so `Z_l(L₂)` fails to be a left
ideal. -/
theorem note_section_1_leftAnnihilator_not_leftIdeal :
    let e₀ := TableLeibniz.basis (twoDimL2Table ℚ) (0 : Fin 2)
    let e₁ := TableLeibniz.basis (twoDimL2Table ℚ) (1 : Fin 2)
    e₀ - e₁ ∈ RightLeibnizAlgebra.leftAnnihilator ℚ (TableLeibniz ℚ 2 (twoDimL2Table ℚ)) ∧
      ⁅e₁, e₀ - e₁⁆ ∉
        RightLeibnizAlgebra.leftAnnihilator ℚ (TableLeibniz ℚ 2 (twoDimL2Table ℚ)) := by
  intro e₀ e₁
  refine ⟨?_, ?_⟩
  · rw [RightLeibnizAlgebra.mem_leftAnnihilator_iff]
    intro x
    ext l
    fin_cases l <;>
      simp [e₀, e₁, twoDimL2Table_apply, Fin.sum_univ_two]
  · intro hmem
    rw [RightLeibnizAlgebra.mem_leftAnnihilator_iff] at hmem
    have hval := congrArg (fun z : TableLeibniz ℚ 2 (twoDimL2Table ℚ) ↦ z.val 0) (hmem e₁)
    simp [e₀, e₁, twoDimL2Table_apply, Fin.sum_univ_two] at hval

/-- **Formalization note (Section 2, line 163)**: On the two-dimensional right Leibniz algebra `L₂`
over `ℚ`, left adjoint multiplication `leftMul ℚ _ e₁` fails the Leibniz derivation identity,
witnessing that left adjoint maps are not derivations in general. -/
theorem note_section_2_leftMul_not_derivation :
    let e₁ := TableLeibniz.basis (twoDimL2Table ℚ) (1 : Fin 2)
    ∃ x y : TableLeibniz ℚ 2 (twoDimL2Table ℚ),
      RightLeibnizAlgebra.leftMul ℚ (TableLeibniz ℚ 2 (twoDimL2Table ℚ)) e₁ ⁅x, y⁆ ≠
        ⁅RightLeibnizAlgebra.leftMul ℚ (TableLeibniz ℚ 2 (twoDimL2Table ℚ)) e₁ x, y⁆ +
          ⁅x, RightLeibnizAlgebra.leftMul ℚ (TableLeibniz ℚ 2 (twoDimL2Table ℚ)) e₁ y⁆ := by
  intro e₁
  refine ⟨e₁, e₁, fun heq ↦ ?_⟩
  have hval := congrArg (fun z : TableLeibniz ℚ 2 (twoDimL2Table ℚ) ↦ z.val 0) heq
  simp [e₁, RightLeibnizAlgebra.leftMul_apply, twoDimL2Table_apply, Fin.sum_univ_two] at hval

end Counterexamples

end Papers.arxiv_2209_07892
