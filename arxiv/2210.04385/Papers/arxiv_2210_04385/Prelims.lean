module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Tamás Erdélyi, "On the oscillation of the modulus of the Rudin-Shapiro polynomials around the
   middle of their ranges", arXiv:2210.04385v3, https://arxiv.org/abs/2210.04385. Original paper
   copyright (c) 2022 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Analysis.Polynomial.ErdosTuran.Discrepancy

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Preliminaries: Erdős–Turán and Soundararajan Inequalities (`arXiv:2210.04385v3`)

Formalization of the monic polynomial Erdős–Turán angular discrepancy theorem and
Soundararajan's sharpened constant from Tamás Erdélyi's paper *On the oscillation of the modulus
of the Rudin-Shapiro polynomials around the middle of their ranges* (`arXiv:2210.04385v3`):

1. **Height formula for monic polynomials**: equivalence between
   `(1 / √‖P.coeff 0‖) * P.circleSupNorm` and `P.erdosTuranHeight` when `P.Monic`.
2. **Classical Erdős–Turán inequality (`C = 16`)**: bound on
   `|N([α, β], P) - n (β - α) / (2π)|` for monic complex polynomials with nonzero constant term
   and `[α, β] ⊆ [0, 2π]` (generalizing `[0, 2π)`).
3. **Soundararajan constant (`C = 8 / π`)**: the sharpened discrepancy bound replacing `16` by
   `8 / π`.
4. **Non-vacuity check**: explicit instantiation on `X ^ 2 + 1 ∈ ℂ[X]`.

## Main declarations

- `Papers.«arxiv-2210.04385».monicHeight_eq_erdosTuranHeight`
- `Papers.«arxiv-2210.04385».abs_rootCountInInterval_sub_le_erdosTuran_of_monic`
- `Papers.«arxiv-2210.04385».abs_rootCountInInterval_sub_le_soundararajan_of_monic`
- `Papers.«arxiv-2210.04385».witness_erdosTuran_X_sq_add_one`

## Source correspondence

- `RS25.tex`:
  - Section 1 (`(1.3)` and Theorem 1.1):
    `Papers.«arxiv-2210.04385».monicHeight_eq_erdosTuranHeight`,
    `Papers.«arxiv-2210.04385».abs_rootCountInInterval_sub_le_erdosTuran_of_monic`.
  - Section 1 (Soundararajan remark replacing `16` by `8 / π`):
    `Papers.«arxiv-2210.04385».abs_rootCountInInterval_sub_le_soundararajan_of_monic`.
-/

public section

noncomputable section

open scoped Polynomial Real

namespace Papers.arxiv_2210_04385

/-- For a monic complex polynomial `P`, the height `(1 / √‖P.coeff 0‖) * P.circleSupNorm` equals
`P.erdosTuranHeight`. -/
theorem monicHeight_eq_erdosTuranHeight {P : ℂ[X]} (hP : P.Monic) :
    (1 / Real.sqrt ‖P.coeff 0‖) * P.circleSupNorm = P.erdosTuranHeight := by
  rw [Polynomial.erdosTuranHeight_eq_of_monic hP, one_div, inv_mul_eq_div]

/-- Angular root discrepancy bound (Theorem 1.1) for monic complex polynomials `P` with nonzero
constant term on `[α, β] ⊆ [0, 2π]` with Erdős–Turán constant `16`. -/
theorem abs_rootCountInInterval_sub_le_erdosTuran_of_monic {P : ℂ[X]} (hP : P.Monic)
    (h0 : P.coeff 0 ≠ 0) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    |(P.rootCountInInterval α β : ℝ) - (P.natDegree : ℝ) * (β - α) / (2 * Real.pi)| ≤
      16 * Real.sqrt ((P.natDegree : ℝ) *
        Real.log ((1 / Real.sqrt ‖P.coeff 0‖) * P.circleSupNorm)) := by
  rw [monicHeight_eq_erdosTuranHeight hP]
  exact Polynomial.abs_rootCountInInterval_sub_le_erdosTuran h0 hα hαβ hβ

/-- Sharpened angular root discrepancy bound for monic complex polynomials `P` with nonzero
constant term on `[α, β] ⊆ [0, 2π]` with Soundararajan constant `8 / π`. -/
theorem abs_rootCountInInterval_sub_le_soundararajan_of_monic {P : ℂ[X]} (hP : P.Monic)
    (h0 : P.coeff 0 ≠ 0) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 2 * Real.pi) :
    |(P.rootCountInInterval α β : ℝ) - (P.natDegree : ℝ) * (β - α) / (2 * Real.pi)| ≤
      (8 / Real.pi) * Real.sqrt ((P.natDegree : ℝ) *
        Real.log ((1 / Real.sqrt ‖P.coeff 0‖) * P.circleSupNorm)) := by
  rw [monicHeight_eq_erdosTuranHeight hP]
  exact Polynomial.abs_rootCountInInterval_sub_le_soundararajan h0 hα hαβ hβ

/-- Non-vacuity witness instantiating the monic discrepancy bounds on `X ^ 2 + 1 ∈ ℂ[X]` over
`[0, π]`. -/
theorem witness_erdosTuran_X_sq_add_one :
    let P : ℂ[X] := Polynomial.X ^ 2 + 1
    P.Monic ∧ P.coeff 0 ≠ 0 ∧
      |(P.rootCountInInterval 0 Real.pi : ℝ) -
          (P.natDegree : ℝ) * (Real.pi - 0) / (2 * Real.pi)| ≤
        (8 / Real.pi) * Real.sqrt ((P.natDegree : ℝ) *
          Real.log ((1 / Real.sqrt ‖P.coeff 0‖) * P.circleSupNorm)) := by
  let P : ℂ[X] := Polynomial.X ^ 2 + 1
  have hP : P.Monic := by
    refine Polynomial.monic_X_pow_add_C (1 : ℂ) (by decide)
  have h0 : P.coeff 0 ≠ 0 := by simp [P]
  exact ⟨hP, h0, abs_rootCountInInterval_sub_le_soundararajan_of_monic hP h0
    le_rfl Real.pi_nonneg (by linarith [Real.pi_pos])⟩

end Papers.arxiv_2210_04385

end
