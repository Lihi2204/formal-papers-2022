module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ran Gutin, "A visualisation for conveying the dynamics of iterative eigenvalue algorithms over
PSD matrices", arXiv:2204.00383 (2022-03-31), https://arxiv.org/abs/2204.00383. Original paper
copyright (c) 2022 Ran Gutin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2204_00383.Basic
public import Papers.arxiv_2204_00383.QRAlgorithm
public import Papers.arxiv_2204_00383.LRAlgorithm

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Explicit 2×2 QR and LR Dynamics over PSD Matrices

Formalization of the explicit `2 × 2` QR and Cholesky/LR iteration formulas and the qualitative
ellipse dynamics of Section 2 (Observations 1–8) from `paper2.tex`
(lines 158–193), together with concrete intended-domain non-vacuity witnesses:

- **Closed-form `2 × 2` QR step**: explicit Givens QR factorization `(Q, R)` on positive-definite
  `2 × 2` matrices (`qrFactorPair_fin_two_of_posDef`), closed-form entry recurrences
  `qrIterStep_fin_two_apply_zero_zero`, `qrIterStep_fin_two_apply_zero_one`, and
  `qrIterStep_fin_two_apply_one_one`, plus one-step diagonalization on singular PSD matrices
  (`qrIterStep_fin_two_isDiag_of_det_eq_zero`).
- **Closed-form `2 × 2` LR step**: explicit lower-triangular Cholesky factor `L` on
  positive-definite `2 × 2` matrices (`lrCholeskyFactor_fin_two_of_posDef`), closed-form entry
  recurrences `lrCholeskyStep_fin_two_apply_zero_zero`, `lrCholeskyStep_fin_two_apply_zero_one`,
  and `lrCholeskyStep_fin_two_apply_one_one`, plus one-step diagonalization on singular PSD
  matrices (`lrCholeskyStep_fin_two_isDiag_of_det_eq_zero`).
- **Qualitative `2 × 2` ellipse dynamics (Observations 1–8)**:
  - **Observation 1 (global convergence)**: `tendsto_qrIterStep_fin_two`,
    `tendsto_lrCholeskyStep_fin_two`, `exists_diag_tendsto_qrIterStep_of_posSemidef`, and
    `exists_diag_tendsto_lrCholeskyStep_of_posSemidef`.
  - **Observation 2 (axis alignment / strict increase of `(0, 0)` entry)**:
    `qrIterStep_fin_two_zero_zero_lt` and `lrCholeskyStep_fin_two_zero_zero_lt`.
  - **Observation 3 (quadrant preservation)**: `qrIterStep_fin_two_quadrant_preserved` and
    `lrCholeskyStep_fin_two_quadrant_preserved`.
  - **Observations 5 & 6 (stable vs. unstable diagonal fixed points)**:
    `qrIterStep_fin_two_unstable_repulsion`, `lrCholeskyStep_fin_two_unstable_repulsion`,
    `qrIterStep_fin_two_stable_attraction`, `lrCholeskyStep_fin_two_stable_attraction`,
    `qrIterStep_fin_two_slow_escape_bound`, and `lrCholeskyStep_fin_two_slow_escape_bound`.
  - **Observation 7 (slow rotation near circles)**: `tendsto_qrIterStep_fin_two_near_circle` and
    `tendsto_lrCholeskyStep_fin_two_near_circle`.
  - **Observation 8 (instant convergence on line segments)**:
    `qrIterStep_fin_two_instant_line_segment` and `lrCholeskyStep_fin_two_instant_line_segment`.
- **Non-vacuity**: `exists_qr_lr_nonDiag_witnesses`.

## Main declarations

- **Closed-form QR step**: `qrFactorPair_fin_two_of_posDef`,
  `qrIterStep_fin_two_apply_zero_zero`, `qrIterStep_fin_two_apply_zero_one`,
  `qrIterStep_fin_two_apply_one_one`, `qrIterStep_fin_two_isDiag_of_det_eq_zero`,
  `qrIterStep_fin_two_apply_zero_one_of_det_eq_zero`.
- **Closed-form LR step**: `lrCholeskyFactor_fin_two_of_posDef`,
  `lrCholeskyStep_fin_two_apply_zero_zero`, `lrCholeskyStep_fin_two_apply_zero_one`,
  `lrCholeskyStep_fin_two_apply_one_one`, `lrCholeskyStep_fin_two_isDiag_of_det_eq_zero`,
  `lrCholeskyStep_fin_two_apply_zero_one_of_det_eq_zero`.
- **Observations 1–8**: `qrIterStep_fin_two_zero_zero_lt`, `lrCholeskyStep_fin_two_zero_zero_lt`,
  `qrIterStep_fin_two_quadrant_preserved`, `lrCholeskyStep_fin_two_quadrant_preserved`,
  `qrIterStep_fin_two_instant_line_segment`, `lrCholeskyStep_fin_two_instant_line_segment`,
  `tendsto_qrIterStep_fin_two`, `tendsto_lrCholeskyStep_fin_two`,
  `exists_diag_tendsto_qrIterStep_of_posSemidef`,
  `exists_diag_tendsto_lrCholeskyStep_of_posSemidef`,
  `qrIterStep_fin_two_unstable_repulsion`, `lrCholeskyStep_fin_two_unstable_repulsion`,
  `qrIterStep_fin_two_stable_attraction`, `lrCholeskyStep_fin_two_stable_attraction`,
  `qrIterStep_fin_two_slow_escape_bound`, `lrCholeskyStep_fin_two_slow_escape_bound`,
  `tendsto_qrIterStep_fin_two_near_circle`, `tendsto_lrCholeskyStep_fin_two_near_circle`.
- **Witnesses**: `exists_qr_lr_nonDiag_witnesses`.

## Source correspondence

- `paper2.tex`, Section 2, Observations 1–8 (lines 158–193).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2204_00383

/-! ### 1. Private 2×2 symmetric and PSD entry lemmas -/

section TwoByTwoHelpers

private lemma posSemidef_fin_two_apply_one_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) : M 1 0 = M 0 1 := by
  have h := congrFun (congrFun hM.isHermitian.eq 1) 0
  simpa using h.symm

private lemma posSemidef_fin_two_det_eq {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) : M.det = M 0 0 * M 1 1 - M 0 1 ^ 2 := by
  rw [Matrix.det_fin_two, posSemidef_fin_two_apply_one_zero hM, sq]

private lemma posSemidef_fin_two_isDiag_iff {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) : M.IsDiag ↔ M 0 1 = 0 := by
  refine ⟨fun hD ↦ hD (by decide), fun h01 ↦ fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [posSemidef_fin_two_apply_one_zero hM]

private lemma posSemidef_fin_two_posDef_iff_det_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) : M.PosDef ↔ 0 < M.det := by
  refine ⟨fun hPD ↦ hPD.det_pos, fun hdet ↦
    Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hM.isHermitian, fun x hx ↦ ?_⟩⟩
  have hdet' : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2 := by rwa [← posSemidef_fin_two_det_eq hM]
  have h00_nonneg : 0 ≤ M 0 0 := hM.diag_nonneg (i := 0)
  have h11_nonneg : 0 ≤ M 1 1 := hM.diag_nonneg (i := 1)
  have hprod_pos : 0 < M 0 0 * M 1 1 := by nlinarith [sq_nonneg (M 0 1)]
  have h00_pos : 0 < M 0 0 := by
    by_contra hle
    have h0 : M 0 0 = 0 := le_antisymm (not_lt.mp hle) h00_nonneg
    simp [h0] at hprod_pos
  have hquad : star x ⬝ᵥ M.mulVec x =
      (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 / M 0 0 + (M.det / M 0 0) * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
      posSemidef_fin_two_apply_one_zero hM, posSemidef_fin_two_det_eq hM]
    field_simp [h00_pos.ne']
    ring
  rw [hquad]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i <;> simp [h0, hx1]
    have hsq0 : 0 < (M 0 0 * x 0) ^ 2 / M 0 0 :=
      div_pos (sq_pos_of_ne_zero (mul_ne_zero h00_pos.ne' hx0)) h00_pos
    simpa [hx1] using hsq0
  · have hterm1 : 0 ≤ (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 / M 0 0 :=
      div_nonneg (sq_nonneg _) h00_pos.le
    have hterm2 : 0 < (M.det / M 0 0) * x 1 ^ 2 :=
      mul_pos (div_pos hdet h00_pos) (sq_pos_of_ne_zero hx1)
    linarith

private lemma posDef_fin_two_zero_zero_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosDef) : 0 < M 0 0 :=
  hM.diag_pos (i := 0)

private lemma posDef_fin_two_one_one_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosDef) : 0 < M 1 1 :=
  hM.diag_pos (i := 1)

private lemma posSemidef_fin_two_disc_nonneg {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) : 0 ≤ M.trace ^ 2 - 4 * M.det := by
  have hdisc : M.trace ^ 2 - 4 * M.det = (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2 := by
    rw [Matrix.trace_fin_two, posSemidef_fin_two_det_eq hM]
    ring
  rw [hdisc]
  nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1)]

private lemma posSemidef_fin_two_sq_apply_zero_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) : M 0 1 ^ 2 = M 0 0 * (M.trace - M 0 0) - M.det := by
  rw [Matrix.trace_fin_two, posSemidef_fin_two_det_eq hM]
  ring

end TwoByTwoHelpers

/-! ### 2. Closed-form 2×2 QR step -/

section TwoByTwoQR

/-- Explicit closed-form `2 × 2` Givens orthogonal factor `Q`. -/
noncomputable def givensQ2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let r := Real.sqrt (M 0 0 ^ 2 + M 0 1 ^ 2)
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then M 0 0 / r else -M 0 1 / r)
    else (if j = 0 then M 0 1 / r else M 0 0 / r)

/-- Explicit closed-form `2 × 2` Givens upper-triangular factor `R`. -/
noncomputable def givensR2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let r := Real.sqrt (M 0 0 ^ 2 + M 0 1 ^ 2)
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then r else M 0 1 * (M 0 0 + M 1 1) / r)
    else (if j = 0 then 0 else M.det / r)

/-- Explicit Givens QR factorization `(Q, R)` of a positive-definite `2 × 2` real matrix `M`,
with `r = √(M 0 0 ^ 2 + M 0 1 ^ 2)`. -/
theorem qrFactorPair_fin_two_of_posDef {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    qrFactorPair M = (givensQ2 M, givensR2 M) := by
  have h00 : 0 < M 0 0 := posDef_fin_two_zero_zero_pos hM
  have h10 : M 1 0 = M 0 1 := posSemidef_fin_two_apply_one_zero hM.posSemidef
  have hdet_eq : M.det = M 0 0 * M 1 1 - M 0 1 ^ 2 := posSemidef_fin_two_det_eq hM.posSemidef
  have hsum_pos : 0 < M 0 0 ^ 2 + M 0 1 ^ 2 := by nlinarith [sq_pos_of_pos h00, sq_nonneg (M 0 1)]
  set r : ℝ := Real.sqrt (M 0 0 ^ 2 + M 0 1 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_sq : r ^ 2 = M 0 0 ^ 2 + M 0 1 ^ 2 := Real.sq_sqrt hsum_pos.le
  refine qrFactorPair_eq_of_posDef hM ?_ ?_ ?_ ?_
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [givensQ2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.transpose_apply, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, zero_ne_one,
        one_ne_zero, ↓reduceIte]
    · calc
        M 0 0 / r * (M 0 0 / r) + -M 0 1 / r * (-M 0 1 / r)
            = (M 0 0 ^ 2 + M 0 1 ^ 2) / r ^ 2 := by ring
        _ = 1 := by rw [hr_sq, div_self hsum_pos.ne']
    · ring
    · ring
    · calc
        M 0 1 / r * (M 0 1 / r) + M 0 0 / r * (M 0 0 / r)
            = (M 0 0 ^ 2 + M 0 1 ^ 2) / r ^ 2 := by ring
        _ = 1 := by rw [hr_sq, div_self hsum_pos.ne']
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (lt_irrefl _)
    · exact absurd hij (by decide)
    · simp [givensR2]
    · exact absurd hij (lt_irrefl _)
  · intro i
    fin_cases i
    · simp only [givensR2, Matrix.of_apply, Fin.zero_eta, ↓reduceIte]
      exact hr_pos.le
    · simp only [givensR2, Matrix.of_apply, Fin.mk_one, one_ne_zero, ↓reduceIte]
      exact div_nonneg hM.det_pos.le hr_pos.le
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [givensQ2, givensR2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero]
    · field_simp [hr_ne]; ring
    · symm
      calc
        M 0 0 / r * (M 0 1 * (M 0 0 + M 1 1) / r) + -M 0 1 / r * (M.det / r)
            = M 0 1 * (M 0 0 ^ 2 + M 0 1 ^ 2) / r ^ 2 := by rw [hdet_eq]; ring
        _ = M 0 1 := by rw [hr_sq]; field_simp [hsum_pos.ne']
    · rw [h10]
      field_simp [hr_ne]; ring
    · symm
      calc
        M 0 1 / r * (M 0 1 * (M 0 0 + M 1 1) / r) + M 0 0 / r * (M.det / r)
            = M 1 1 * (M 0 0 ^ 2 + M 0 1 ^ 2) / r ^ 2 := by rw [hdet_eq]; ring
        _ = M 1 1 := by rw [hr_sq]; field_simp [hsum_pos.ne']

/-- Closed-form `(0, 0)` entry after one naive QR step on a positive-definite `2 × 2` matrix. -/
theorem qrIterStep_fin_two_apply_zero_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    (qrIterStep M) 0 0 =
      M 0 0 + M 0 1 ^ 2 * (M 0 0 + M 1 1) / (M 0 0 ^ 2 + M 0 1 ^ 2) := by
  have h00 : 0 < M 0 0 := posDef_fin_two_zero_zero_pos hM
  have hsum_pos : 0 < M 0 0 ^ 2 + M 0 1 ^ 2 := by nlinarith [sq_pos_of_pos h00, sq_nonneg (M 0 1)]
  set r : ℝ := Real.sqrt (M 0 0 ^ 2 + M 0 1 ^ 2)
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hsum_pos).ne'
  have hr_sq : r ^ 2 = M 0 0 ^ 2 + M 0 1 ^ 2 := Real.sq_sqrt hsum_pos.le
  rw [qrIterStep_def, qrFactorPair_fin_two_of_posDef hM]
  simp only [givensR2, givensQ2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    ↓reduceIte, one_ne_zero]
  calc
    r * (M 0 0 / r) + M 0 1 * (M 0 0 + M 1 1) / r * (M 0 1 / r)
        = M 0 0 + M 0 1 ^ 2 * (M 0 0 + M 1 1) / r ^ 2 := by field_simp [hr_ne]
    _ = M 0 0 + M 0 1 ^ 2 * (M 0 0 + M 1 1) / (M 0 0 ^ 2 + M 0 1 ^ 2) := by rw [hr_sq]

/-- Closed-form `(0, 1)` entry after one naive QR step on a positive-definite `2 × 2` matrix. -/
theorem qrIterStep_fin_two_apply_zero_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    (qrIterStep M) 0 1 = (M.det / (M 0 0 ^ 2 + M 0 1 ^ 2)) * M 0 1 := by
  have h00 : 0 < M 0 0 := posDef_fin_two_zero_zero_pos hM
  have hdet_eq : M.det = M 0 0 * M 1 1 - M 0 1 ^ 2 := posSemidef_fin_two_det_eq hM.posSemidef
  have hsum_pos : 0 < M 0 0 ^ 2 + M 0 1 ^ 2 := by nlinarith [sq_pos_of_pos h00, sq_nonneg (M 0 1)]
  set r : ℝ := Real.sqrt (M 0 0 ^ 2 + M 0 1 ^ 2)
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hsum_pos).ne'
  have hr_sq : r ^ 2 = M 0 0 ^ 2 + M 0 1 ^ 2 := Real.sq_sqrt hsum_pos.le
  rw [qrIterStep_def, qrFactorPair_fin_two_of_posDef hM]
  simp only [givensR2, givensQ2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    ↓reduceIte, one_ne_zero]
  calc
    r * (-M 0 1 / r) + M 0 1 * (M 0 0 + M 1 1) / r * (M 0 0 / r)
        = (-M 0 1 * r ^ 2 + M 0 1 * (M 0 0 + M 1 1) * M 0 0) / r ^ 2 := by
      field_simp [hr_ne]
    _ = ((M 0 0 * M 1 1 - M 0 1 ^ 2) / (M 0 0 ^ 2 + M 0 1 ^ 2)) * M 0 1 := by
      rw [hr_sq]
      ring
    _ = (M.det / (M 0 0 ^ 2 + M 0 1 ^ 2)) * M 0 1 := by rw [← hdet_eq]

/-- Closed-form `(1, 1)` entry after one naive QR step on a `2 × 2` real matrix, determined by
trace invariance. -/
theorem qrIterStep_fin_two_apply_one_one (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (qrIterStep M) 1 1 = M.trace - (qrIterStep M) 0 0 := by
  have htr : M.trace = (qrIterStep M).trace := (qrIterStep_orthogonallySimilar M).trace_eq
  rw [htr, Matrix.trace_fin_two]
  ring

private lemma posSemidef_fin_two_eq_vecMulVec_of_det_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) (hdet : M.det = 0) (h00 : M 0 0 ≠ 0) :
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then Real.sqrt (M 0 0) else M 0 1 / Real.sqrt (M 0 0)
    x 0 ≠ 0 ∧ Matrix.vecMulVec x x = M := by
  have h00_pos : 0 < M 0 0 := lt_of_le_of_ne (hM.diag_nonneg (i := 0)) (Ne.symm h00)
  intro x
  have hx0 : x 0 ≠ 0 := (Real.sqrt_pos.mpr h00_pos).ne'
  refine ⟨hx0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [x, Matrix.vecMulVec_apply, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero]
  · exact Real.mul_self_sqrt h00_pos.le
  · exact mul_div_cancel₀ _ hx0
  · rw [posSemidef_fin_two_apply_one_zero hM]
    exact div_mul_cancel₀ _ hx0
  · have hd := posSemidef_fin_two_det_eq hM
    rw [hdet, eq_comm, sub_eq_zero] at hd
    calc
      M 0 1 / Real.sqrt (M 0 0) * (M 0 1 / Real.sqrt (M 0 0))
          = M 0 1 ^ 2 / (Real.sqrt (M 0 0) * Real.sqrt (M 0 0)) := by ring
      _ = M 0 0 * M 1 1 / M 0 0 := by rw [Real.mul_self_sqrt h00_pos.le, ← hd]
      _ = M 1 1 := mul_div_cancel_left₀ _ h00

/-- One naive QR step on any singular `2 × 2` positive-semidefinite matrix (`M.det = 0`) yields a
diagonal matrix. -/
theorem qrIterStep_fin_two_isDiag_of_det_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) (hdet : M.det = 0) : (qrIterStep M).IsDiag := by
  by_cases h00 : M 0 0 = 0
  · have h01 : M 0 1 = 0 := by
      have hd := posSemidef_fin_two_det_eq hM
      rw [hdet, h00, zero_mul, zero_sub] at hd
      nlinarith [sq_nonneg (M 0 1)]
    have hD : M.IsDiag := (posSemidef_fin_two_isDiag_iff hM).mpr h01
    rwa [qrIterStep_of_isDiag hM hD]
  · obtain ⟨hx0, hvec⟩ := posSemidef_fin_two_eq_vecMulVec_of_det_eq_zero hM hdet h00
    rw [← hvec, qrIterStep_vecMulVec_eq_diagonal hx0]
    exact Matrix.isDiag_diagonal _

/-- On any singular `2 × 2` positive-semidefinite matrix, the `(0, 1)` entry vanishes after one
naive QR step. -/
theorem qrIterStep_fin_two_apply_zero_one_of_det_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) (hdet : M.det = 0) : (qrIterStep M) 0 1 = 0 :=
  qrIterStep_fin_two_isDiag_of_det_eq_zero hM hdet (by decide)

end TwoByTwoQR

/-! ### 3. Closed-form 2×2 LR step -/

section TwoByTwoLR

/-- Explicit closed-form `2 × 2` lower-triangular Cholesky factor. -/
noncomputable def choleskyL2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then Real.sqrt (M 0 0) else 0)
    else (if j = 0 then M 0 1 / Real.sqrt (M 0 0) else Real.sqrt (M.det / M 0 0))

/-- Explicit lower-triangular Cholesky factor `L` of a positive-definite `2 × 2` real matrix `M`. -/
theorem lrCholeskyFactor_fin_two_of_posDef {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    lrCholeskyFactor M = choleskyL2 M := by
  have h00 : 0 < M 0 0 := posDef_fin_two_zero_zero_pos hM
  have h10 : M 1 0 = M 0 1 := posSemidef_fin_two_apply_one_zero hM.posSemidef
  have hdet_eq : M.det = M 0 0 * M 1 1 - M 0 1 ^ 2 := posSemidef_fin_two_det_eq hM.posSemidef
  have hr0_pos : 0 < Real.sqrt (M 0 0) := Real.sqrt_pos.mpr h00
  have hr0_ne : Real.sqrt (M 0 0) ≠ 0 := hr0_pos.ne'
  refine lrCholeskyFactor_eq_of_posDef hM ?_ ?_ ?_
  · intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    fin_cases i <;> fin_cases j
    · exact absurd hij' (lt_irrefl _)
    · simp [choleskyL2]
    · exact absurd hij' (by decide)
    · exact absurd hij' (lt_irrefl _)
  · intro i
    fin_cases i <;> simp [choleskyL2, hr0_pos, Real.sqrt_pos.mpr (div_pos hM.det_pos h00)]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [choleskyL2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.transpose_apply, ↓reduceIte, one_ne_zero]
    · simp [Real.mul_self_sqrt h00.le]
    · simp [mul_div_cancel₀ _ hr0_ne]
    · simp [h10, div_mul_cancel₀ _ hr0_ne]
    · calc
        M 0 1 / Real.sqrt (M 0 0) * (M 0 1 / Real.sqrt (M 0 0)) +
            Real.sqrt (M.det / M 0 0) * Real.sqrt (M.det / M 0 0)
            = M 0 1 ^ 2 / (Real.sqrt (M 0 0) * Real.sqrt (M 0 0)) + M.det / M 0 0 := by
          rw [Real.mul_self_sqrt (div_nonneg hM.det_pos.le h00.le)]
          ring
        _ = (M 0 1 ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2)) / M 0 0 := by
          rw [Real.mul_self_sqrt h00.le, hdet_eq, add_div]
        _ = M 1 1 := by field_simp [h00.ne']; ring

/-- Closed-form `(0, 0)` entry after one LR/Cholesky step on a positive-definite `2 × 2` matrix. -/
theorem lrCholeskyStep_fin_two_apply_zero_zero {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    (lrCholeskyStep M) 0 0 = M 0 0 + M 0 1 ^ 2 / M 0 0 := by
  have h00 : 0 < M 0 0 := posDef_fin_two_zero_zero_pos hM
  rw [lrCholeskyStep_def, lrCholeskyFactor_fin_two_of_posDef hM]
  simp only [choleskyL2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.transpose_apply, ↓reduceIte, one_ne_zero]
  calc
    Real.sqrt (M 0 0) * Real.sqrt (M 0 0) +
        M 0 1 / Real.sqrt (M 0 0) * (M 0 1 / Real.sqrt (M 0 0))
        = Real.sqrt (M 0 0) * Real.sqrt (M 0 0) +
            M 0 1 ^ 2 / (Real.sqrt (M 0 0) * Real.sqrt (M 0 0)) := by ring
    _ = M 0 0 + M 0 1 ^ 2 / M 0 0 := by rw [Real.mul_self_sqrt h00.le]

/-- Closed-form `(0, 1)` entry after one LR/Cholesky step on a positive-definite `2 × 2` matrix. -/
theorem lrCholeskyStep_fin_two_apply_zero_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    (lrCholeskyStep M) 0 1 = (Real.sqrt M.det / M 0 0) * M 0 1 := by
  have h00 : 0 < M 0 0 := posDef_fin_two_zero_zero_pos hM
  rw [lrCholeskyStep_def, lrCholeskyFactor_fin_two_of_posDef hM]
  simp only [choleskyL2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.transpose_apply, ↓reduceIte, one_ne_zero]
  rw [Real.sqrt_div hM.det_pos.le]
  calc
    Real.sqrt (M 0 0) * 0 + M 0 1 / Real.sqrt (M 0 0) * (Real.sqrt M.det / Real.sqrt (M 0 0))
        = (Real.sqrt M.det / (Real.sqrt (M 0 0) * Real.sqrt (M 0 0))) * M 0 1 := by ring
    _ = (Real.sqrt M.det / M 0 0) * M 0 1 := by rw [Real.mul_self_sqrt h00.le]

/-- Closed-form `(1, 1)` entry after one LR/Cholesky step on a positive-definite `2 × 2` matrix,
determined by trace invariance. -/
theorem lrCholeskyStep_fin_two_apply_one_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    (lrCholeskyStep M) 1 1 = M.trace - (lrCholeskyStep M) 0 0 := by
  have htr : M.trace = (lrCholeskyStep M).trace :=
    (lrCholeskyStep_orthogonallySimilar hM.posSemidef).trace_eq
  rw [htr, Matrix.trace_fin_two]
  ring

/-- One LR/Cholesky step on any singular `2 × 2` positive-semidefinite matrix (`M.det = 0`) yields
a diagonal matrix. -/
theorem lrCholeskyStep_fin_two_isDiag_of_det_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) (hdet : M.det = 0) : (lrCholeskyStep M).IsDiag := by
  by_cases h00 : M 0 0 = 0
  · have h01 : M 0 1 = 0 := by
      have hd := posSemidef_fin_two_det_eq hM
      rw [hdet, h00, zero_mul, zero_sub, eq_comm, neg_eq_zero, sq_eq_zero_iff] at hd
      exact hd
    have hD : M.IsDiag := (posSemidef_fin_two_isDiag_iff hM).mpr h01
    rwa [lrCholeskyStep_of_isDiag hM hD]
  · obtain ⟨hx0, hvec⟩ := posSemidef_fin_two_eq_vecMulVec_of_det_eq_zero hM hdet h00
    rw [← hvec, lrCholeskyStep_vecMulVec_eq_diagonal hx0]
    exact Matrix.isDiag_diagonal _

/-- On any singular `2 × 2` positive-semidefinite matrix, the `(0, 1)` entry vanishes after one
LR/Cholesky step. -/
theorem lrCholeskyStep_fin_two_apply_zero_one_of_det_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) (hdet : M.det = 0) : (lrCholeskyStep M) 0 1 = 0 :=
  lrCholeskyStep_fin_two_isDiag_of_det_eq_zero hM hdet (by decide)

end TwoByTwoLR

/-! ### 4. Qualitative 2×2 ellipse observations (Section 2, Observations 1–8) -/

section Observations

/-- **Observation 2 (QR axis alignment)**: for any non-diagonal positive-definite `2 × 2` matrix,
one naive QR step strictly increases the `(0, 0)` entry. -/
theorem qrIterStep_fin_two_zero_zero_lt {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosDef) (hnd : ¬ M.IsDiag) : M 0 0 < (qrIterStep M) 0 0 := by
  have h01 : M 0 1 ≠ 0 := fun h ↦ hnd ((posSemidef_fin_two_isDiag_iff hM.posSemidef).mpr h)
  have h00 : 0 < M 0 0 := posDef_fin_two_zero_zero_pos hM
  have h11 : 0 < M 1 1 := posDef_fin_two_one_one_pos hM
  rw [qrIterStep_fin_two_apply_zero_zero hM]
  have hinc : 0 < M 0 1 ^ 2 * (M 0 0 + M 1 1) / (M 0 0 ^ 2 + M 0 1 ^ 2) :=
    div_pos (mul_pos (sq_pos_of_ne_zero h01) (add_pos h00 h11))
      (by nlinarith [sq_pos_of_pos h00, sq_nonneg (M 0 1)])
  linarith

/-- **Observation 2 (LR axis alignment)**: for any non-diagonal positive-definite `2 × 2` matrix,
one LR/Cholesky step strictly increases the `(0, 0)` entry. -/
theorem lrCholeskyStep_fin_two_zero_zero_lt {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosDef) (hnd : ¬ M.IsDiag) : M 0 0 < (lrCholeskyStep M) 0 0 := by
  have h01 : M 0 1 ≠ 0 := fun h ↦ hnd ((posSemidef_fin_two_isDiag_iff hM.posSemidef).mpr h)
  have h00 : 0 < M 0 0 := posDef_fin_two_zero_zero_pos hM
  rw [lrCholeskyStep_fin_two_apply_zero_zero hM]
  have hinc : 0 < M 0 1 ^ 2 / M 0 0 := div_pos (sq_pos_of_ne_zero h01) h00
  linarith

/-- **Observation 3 (QR quadrant preservation)**: for any `2 × 2` PSD matrix, one naive QR step
preserves the sign of the off-diagonal `(0, 1)` entry. -/
theorem qrIterStep_fin_two_quadrant_preserved {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) : 0 ≤ M 0 1 * (qrIterStep M) 0 1 := by
  by_cases hPD : M.PosDef
  · rw [qrIterStep_fin_two_apply_zero_one hPD]
    have h00 : 0 < M 0 0 := posDef_fin_two_zero_zero_pos hPD
    have hfac : 0 ≤ M.det / (M 0 0 ^ 2 + M 0 1 ^ 2) :=
      div_nonneg hPD.det_pos.le (by nlinarith [sq_pos_of_pos h00, sq_nonneg (M 0 1)])
    have heq : M 0 1 * (M.det / (M 0 0 ^ 2 + M 0 1 ^ 2) * M 0 1) =
        (M.det / (M 0 0 ^ 2 + M 0 1 ^ 2)) * M 0 1 ^ 2 := by ring
    rw [heq]
    exact mul_nonneg hfac (sq_nonneg _)
  · have hdet : M.det = 0 := by
      have hle : ¬ 0 < M.det := fun h ↦ hPD ((posSemidef_fin_two_posDef_iff_det_pos hM).mpr h)
      exact le_antisymm (not_lt.mp hle) hM.det_nonneg
    rw [qrIterStep_fin_two_apply_zero_one_of_det_eq_zero hM hdet, mul_zero]

/-- **Observation 3 (LR quadrant preservation)**: for any `2 × 2` PSD matrix, one LR/Cholesky step
preserves the sign of the off-diagonal `(0, 1)` entry. -/
theorem lrCholeskyStep_fin_two_quadrant_preserved {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) : 0 ≤ M 0 1 * (lrCholeskyStep M) 0 1 := by
  by_cases hPD : M.PosDef
  · rw [lrCholeskyStep_fin_two_apply_zero_one hPD]
    have h00 : 0 < M 0 0 := posDef_fin_two_zero_zero_pos hPD
    have hfac : 0 ≤ Real.sqrt M.det / M 0 0 := div_nonneg (Real.sqrt_nonneg _) h00.le
    have heq : M 0 1 * (Real.sqrt M.det / M 0 0 * M 0 1) =
        (Real.sqrt M.det / M 0 0) * M 0 1 ^ 2 := by ring
    rw [heq]
    exact mul_nonneg hfac (sq_nonneg _)
  · have hdet : M.det = 0 := by
      have hle : ¬ 0 < M.det := fun h ↦ hPD ((posSemidef_fin_two_posDef_iff_det_pos hM).mpr h)
      exact le_antisymm (not_lt.mp hle) hM.det_nonneg
    rw [lrCholeskyStep_fin_two_apply_zero_one_of_det_eq_zero hM hdet, mul_zero]

/-- **Observation 8 (QR instant convergence on line segments)**: any singular `2 × 2` PSD matrix
(`M.det = 0`) becomes diagonal in a single naive QR step. -/
theorem qrIterStep_fin_two_instant_line_segment {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) (hdet : M.det = 0) :
    (qrIterStep M).IsDiag ∧ (qrIterStep M) 0 1 = 0 :=
  ⟨qrIterStep_fin_two_isDiag_of_det_eq_zero hM hdet,
    qrIterStep_fin_two_apply_zero_one_of_det_eq_zero hM hdet⟩

/-- **Observation 8 (LR instant convergence on line segments)**: any singular `2 × 2` PSD matrix
(`M.det = 0`) becomes diagonal in a single LR/Cholesky step. -/
theorem lrCholeskyStep_fin_two_instant_line_segment {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) (hdet : M.det = 0) :
    (lrCholeskyStep M).IsDiag ∧ (lrCholeskyStep M) 0 1 = 0 :=
  ⟨lrCholeskyStep_fin_two_isDiag_of_det_eq_zero hM hdet,
    lrCholeskyStep_fin_two_apply_zero_one_of_det_eq_zero hM hdet⟩

private lemma posDef_fin_two_eigenvalues_bounds {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosDef) (h01 : M 0 1 ≠ 0) :
    let disc := Real.sqrt (M.trace ^ 2 - 4 * M.det)
    let lamMin := (M.trace - disc) / 2
    let lamMax := (M.trace + disc) / 2
    lamMin < M 0 0 ∧ M 0 0 < lamMax ∧ lamMin < lamMax := by
  intro disc lamMin lamMax
  have hdisc_sq : disc ^ 2 = (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2 := by
    rw [Real.sq_sqrt (posSemidef_fin_two_disc_nonneg hM.posSemidef), Matrix.trace_fin_two,
      posSemidef_fin_two_det_eq hM.posSemidef]
    ring
  have hdisc_pos : 0 < disc := by
    refine Real.sqrt_pos.mpr ?_
    have : M.trace ^ 2 - 4 * M.det = (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2 := by
      rw [Matrix.trace_fin_two, posSemidef_fin_two_det_eq hM.posSemidef]
      ring
    rw [this]
    nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_pos_of_ne_zero h01]
  have hquad : (M 0 0 - lamMin) * (lamMax - M 0 0) = M 0 1 ^ 2 := by
    dsimp only [lamMin, lamMax]
    calc
      (M 0 0 - (M.trace - disc) / 2) * ((M.trace + disc) / 2 - M 0 0)
          = (disc ^ 2 - (2 * M 0 0 - M.trace) ^ 2) / 4 := by ring
      _ = M 0 1 ^ 2 := by rw [hdisc_sq, Matrix.trace_fin_two]; ring
  have hprod_pos : 0 < (M 0 0 - lamMin) * (lamMax - M 0 0) := by
    rw [hquad]
    exact sq_pos_of_ne_zero h01
  have hlt : lamMin < lamMax := by
    dsimp only [lamMin, lamMax]
    linarith
  have hlow : lamMin < M 0 0 := by
    by_contra hle
    have h1 : M 0 0 - lamMin ≤ 0 := by linarith
    have h2 : 0 ≤ lamMax - M 0 0 := by linarith
    nlinarith
  have hhigh : M 0 0 < lamMax := by
    by_contra hle
    have h1 : 0 ≤ M 0 0 - lamMin := by linarith
    have h2 : lamMax - M 0 0 ≤ 0 := by linarith
    nlinarith
  exact ⟨hlow, hhigh, hlt⟩

private lemma tendsto_matrix_fin_two_of_entries {f : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : Filter.Tendsto (fun k ↦ f k 0 0) Filter.atTop (nhds (A 0 0)))
    (h01 : Filter.Tendsto (fun k ↦ f k 0 1) Filter.atTop (nhds (A 0 1)))
    (h10 : Filter.Tendsto (fun k ↦ f k 1 0) Filter.atTop (nhds (A 1 0)))
    (h11 : Filter.Tendsto (fun k ↦ f k 1 1) Filter.atTop (nhds (A 1 1))) :
    Filter.Tendsto f Filter.atTop (nhds A) := by
  change Filter.Tendsto (fun k i j ↦ f k i j) Filter.atTop (nhds (fun i j ↦ A i j))
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro j
  fin_cases i <;> fin_cases j <;> assumption

private lemma tendsto_qrIterStep_fin_two_of_posDef_nonDiag {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosDef) (h01 : M 0 1 ≠ 0) :
    Filter.Tendsto (fun k ↦ qrIterStep^[k] M) Filter.atTop
      (nhds (Matrix.diagonal fun i ↦
        if i = 0 then (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
        else (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2)) := by
  let S : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ qrIterStep^[k] M
  have hPD : ∀ k, (S k).PosDef := fun k ↦ qrIterStep_iterate_posDef hM k
  have htr : ∀ k, (S k).trace = M.trace := fun k ↦
    (qrIterStep_iterate_orthogonallySimilar M k).trace_eq.symm
  have hdet : ∀ k, (S k).det = M.det := fun k ↦
    (qrIterStep_iterate_orthogonallySimilar M k).det_eq.symm
  have hoff : ∀ k, S k 0 1 ≠ 0 := by
    intro k
    induction k with
    | zero => exact h01
    | succ k ih =>
      have hstep : S (k + 1) = qrIterStep (S k) := Function.iterate_succ_apply' qrIterStep k M
      rw [hstep, qrIterStep_fin_two_apply_zero_one (hPD k), hdet k]
      have h00k : 0 < S k 0 0 := posDef_fin_two_zero_zero_pos (hPD k)
      have hden : S k 0 0 ^ 2 + S k 0 1 ^ 2 ≠ 0 := by
        nlinarith [sq_pos_of_pos h00k, sq_nonneg (S k 0 1)]
      exact mul_ne_zero (div_ne_zero hM.det_pos.ne' hden) ih
  let a : ℕ → ℝ := fun k ↦ S k 0 0
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun k ↦ by
    dsimp only [a, S]
    rw [Function.iterate_succ_apply']
    have hnd : ¬ (qrIterStep^[k] M).IsDiag := fun hD ↦
      hoff k ((posSemidef_fin_two_isDiag_iff (hPD k).posSemidef).mp hD)
    exact (qrIterStep_fin_two_zero_zero_lt (hPD k) hnd).le
  have ha_bdd : BddAbove (Set.range a) := by
    refine ⟨M.trace, ?_⟩
    rintro _ ⟨k, rfl⟩
    have htr_k : S k 0 0 + S k 1 1 = M.trace := by rw [← Matrix.trace_fin_two, htr k]
    have h11_pos : 0 < S k 1 1 := posDef_fin_two_one_one_pos (hPD k)
    dsimp only [a]
    linarith
  set L : ℝ := ⨆ k, a k
  have ha_lim : Filter.Tendsto a Filter.atTop (nhds L) := tendsto_atTop_ciSup ha_mono ha_bdd
  have ha_shift : Filter.Tendsto (fun k ↦ a (k + 1)) Filter.atTop (nhds L) :=
    ha_lim.comp (Filter.tendsto_add_atTop_nat 1)
  have ha0_lt_L : a 0 < L := by
    have h01_lt : a 0 < a 1 := by
      have hnd : ¬ M.IsDiag := fun hD ↦ h01 ((posSemidef_fin_two_isDiag_iff hM.posSemidef).mp hD)
      exact qrIterStep_fin_two_zero_zero_lt hM hnd
    exact lt_of_lt_of_le h01_lt (le_ciSup ha_bdd 1)
  have ha0_pos : 0 < a 0 := posDef_fin_two_zero_zero_pos hM
  have hL_pos : 0 < L := lt_trans ha0_pos ha0_lt_L
  have hT_pos : 0 < M.trace := by
    rw [Matrix.trace_fin_two]
    exact add_pos (posDef_fin_two_zero_zero_pos hM) (posDef_fin_two_one_one_pos hM)
  have hb2_eq : ∀ k, S k 0 1 ^ 2 = a k * (M.trace - a k) - M.det := by
    intro k
    have h := posSemidef_fin_two_sq_apply_zero_one (hPD k).posSemidef
    rwa [htr k, hdet k] at h
  have hden_eq : ∀ k, a k ^ 2 + S k 0 1 ^ 2 = a k * M.trace - M.det := by
    intro k
    rw [hb2_eq k]
    ring
  have hstep_diff : ∀ k, a (k + 1) - a k =
      (a k * (M.trace - a k) - M.det) * M.trace / (a k * M.trace - M.det) := by
    intro k
    have hstep : a (k + 1) =
        a k + S k 0 1 ^ 2 * (S k 0 0 + S k 1 1) / (S k 0 0 ^ 2 + S k 0 1 ^ 2) := by
      dsimp only [a, S]
      rw [Function.iterate_succ_apply', qrIterStep_fin_two_apply_zero_zero (hPD k)]
    rw [hstep, ← Matrix.trace_fin_two, htr k, hden_eq k, hb2_eq k]
    ring
  have hLT_sub_ne : L * M.trace - M.det ≠ 0 := by
    have h0_sub : 0 < M 0 0 * M.trace - M.det := by
      have ha0_eq : a 0 = M 0 0 := rfl
      rw [← ha0_eq, ← hden_eq 0]
      nlinarith [sq_pos_of_pos ha0_pos, sq_nonneg (S 0 0 1)]
    have h0_le_L : M 0 0 ≤ L := le_ciSup ha_bdd 0
    nlinarith
  have hlim_zero : Filter.Tendsto (fun k ↦ a (k + 1) - a k) Filter.atTop (nhds 0) := by
    simpa using ha_shift.sub ha_lim
  have hlim_rhs : Filter.Tendsto
      (fun k ↦ (a k * (M.trace - a k) - M.det) * M.trace / (a k * M.trace - M.det))
      Filter.atTop (nhds ((L * (M.trace - L) - M.det) * M.trace / (L * M.trace - M.det))) := by
    refine Filter.Tendsto.div ?_ ?_ hLT_sub_ne
    · exact ((ha_lim.mul (tendsto_const_nhds.sub ha_lim)).sub tendsto_const_nhds).mul
        tendsto_const_nhds
    · exact (ha_lim.mul tendsto_const_nhds).sub tendsto_const_nhds
  have hlim_eq : (L * (M.trace - L) - M.det) * M.trace / (L * M.trace - M.det) = 0 := by
    have heq_fn : (fun k ↦ a (k + 1) - a k) =
        fun k ↦ (a k * (M.trace - a k) - M.det) * M.trace / (a k * M.trace - M.det) :=
      funext hstep_diff
    have hlim_zero' :
        Filter.Tendsto
          (fun k ↦ (a k * (M.trace - a k) - M.det) * M.trace / (a k * M.trace - M.det))
          Filter.atTop (nhds 0) := by
      rwa [heq_fn] at hlim_zero
    exact tendsto_nhds_unique hlim_rhs hlim_zero'
  have hquad_L : L * (M.trace - L) - M.det = 0 := by
    have hmul0 := (div_eq_zero_iff.mp hlim_eq).resolve_right hLT_sub_ne
    exact (mul_eq_zero.mp hmul0).resolve_right hT_pos.ne'
  set disc : ℝ := Real.sqrt (M.trace ^ 2 - 4 * M.det)
  set lamMin : ℝ := (M.trace - disc) / 2
  set lamMax : ℝ := (M.trace + disc) / 2
  have hdisc_sq : disc ^ 2 = M.trace ^ 2 - 4 * M.det :=
    Real.sq_sqrt (posSemidef_fin_two_disc_nonneg hM.posSemidef)
  have hfac_L : (L - lamMin) * (L - lamMax) = 0 := by
    calc
      (L - lamMin) * (L - lamMax)
          = -(L * (M.trace - L) - M.det) - (disc ^ 2 - (M.trace ^ 2 - 4 * M.det)) / 4 := by
        dsimp only [lamMin, lamMax]
        ring
      _ = 0 := by rw [hquad_L, hdisc_sq]; ring
  obtain ⟨hlow, _, _⟩ := posDef_fin_two_eigenvalues_bounds hM h01
  have hL_gt_min : lamMin < L := lt_trans hlow ha0_lt_L
  have hL_eq : L = lamMax :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac_L).resolve_left (sub_ne_zero.mpr hL_gt_min.ne'))
  have h00_lim : Filter.Tendsto (fun k ↦ S k 0 0) Filter.atTop (nhds lamMax) := by
    rwa [hL_eq] at ha_lim
  have h11_lim : Filter.Tendsto (fun k ↦ S k 1 1) Filter.atTop (nhds lamMin) := by
    have h11_eq : (fun k ↦ S k 1 1) = fun k ↦ M.trace - S k 0 0 := by
      ext k
      have h := htr k
      rw [Matrix.trace_fin_two] at h
      linarith
    have hmin_eq : M.trace - lamMax = lamMin := by
      dsimp only [lamMin, lamMax]
      ring
    rw [h11_eq, ← hmin_eq]
    exact tendsto_const_nhds.sub h00_lim
  have hb2_lim : Filter.Tendsto (fun k ↦ S k 0 1 ^ 2) Filter.atTop (nhds 0) := by
    have hb2_fn : (fun k ↦ S k 0 1 ^ 2) = fun k ↦ a k * (M.trace - a k) - M.det :=
      funext hb2_eq
    have h0_eq : lamMax * (M.trace - lamMax) - M.det = 0 := by
      rw [← hL_eq]
      exact hquad_L
    rw [hb2_fn, ← h0_eq]
    exact (h00_lim.mul (tendsto_const_nhds.sub h00_lim)).sub tendsto_const_nhds
  have h01_lim : Filter.Tendsto (fun k ↦ S k 0 1) Filter.atTop (nhds 0) := by
    have habs_lim : Filter.Tendsto (fun k ↦ |S k 0 1|) Filter.atTop (nhds 0) := by
      have hsqrt := hb2_lim.sqrt
      simpa [Real.sqrt_sq_eq_abs] using hsqrt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_lim)
  have h10_lim : Filter.Tendsto (fun k ↦ S k 1 0) Filter.atTop (nhds 0) := by
    have h10_fn : (fun k ↦ S k 1 0) = fun k ↦ S k 0 1 :=
      funext fun k ↦ posSemidef_fin_two_apply_one_zero (hPD k).posSemidef
    rwa [h10_fn]
  refine tendsto_matrix_fin_two_of_entries ?_ ?_ ?_ ?_ <;>
    simpa [S, lamMax, lamMin, disc]

private lemma tendsto_lrCholeskyStep_fin_two_of_posDef_nonDiag {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosDef) (h01 : M 0 1 ≠ 0) :
    Filter.Tendsto (fun k ↦ lrCholeskyStep^[k] M) Filter.atTop
      (nhds (Matrix.diagonal fun i ↦
        if i = 0 then (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
        else (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2)) := by
  let S : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ lrCholeskyStep^[k] M
  have hPD : ∀ k, (S k).PosDef := fun k ↦ lrCholeskyStep_iterate_posDef hM k
  have htr : ∀ k, (S k).trace = M.trace := fun k ↦
    (lrCholeskyStep_iterate_orthogonallySimilar hM.posSemidef k).trace_eq.symm
  have hdet : ∀ k, (S k).det = M.det := fun k ↦
    (lrCholeskyStep_iterate_orthogonallySimilar hM.posSemidef k).det_eq.symm
  have hoff : ∀ k, S k 0 1 ≠ 0 := by
    intro k
    induction k with
    | zero => exact h01
    | succ k ih =>
      have hstep : S (k + 1) = lrCholeskyStep (S k) :=
        Function.iterate_succ_apply' lrCholeskyStep k M
      rw [hstep, lrCholeskyStep_fin_two_apply_zero_one (hPD k), hdet k]
      have h00k : 0 < S k 0 0 := posDef_fin_two_zero_zero_pos (hPD k)
      exact mul_ne_zero (div_ne_zero (Real.sqrt_pos.mpr hM.det_pos).ne' h00k.ne') ih
  let a : ℕ → ℝ := fun k ↦ S k 0 0
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun k ↦ by
    dsimp only [a, S]
    rw [Function.iterate_succ_apply']
    have hnd : ¬ (lrCholeskyStep^[k] M).IsDiag := fun hD ↦
      hoff k ((posSemidef_fin_two_isDiag_iff (hPD k).posSemidef).mp hD)
    exact (lrCholeskyStep_fin_two_zero_zero_lt (hPD k) hnd).le
  have ha_bdd : BddAbove (Set.range a) := by
    refine ⟨M.trace, ?_⟩
    rintro _ ⟨k, rfl⟩
    have htr_k : S k 0 0 + S k 1 1 = M.trace := by rw [← Matrix.trace_fin_two, htr k]
    have h11_pos : 0 < S k 1 1 := posDef_fin_two_one_one_pos (hPD k)
    dsimp only [a]
    linarith
  set L : ℝ := ⨆ k, a k
  have ha_lim : Filter.Tendsto a Filter.atTop (nhds L) := tendsto_atTop_ciSup ha_mono ha_bdd
  have ha_shift : Filter.Tendsto (fun k ↦ a (k + 1)) Filter.atTop (nhds L) :=
    ha_lim.comp (Filter.tendsto_add_atTop_nat 1)
  have ha0_lt_L : a 0 < L := by
    have h01_lt : a 0 < a 1 := by
      have hnd : ¬ M.IsDiag := fun hD ↦ h01 ((posSemidef_fin_two_isDiag_iff hM.posSemidef).mp hD)
      exact lrCholeskyStep_fin_two_zero_zero_lt hM hnd
    exact lt_of_lt_of_le h01_lt (le_ciSup ha_bdd 1)
  have ha0_pos : 0 < a 0 := posDef_fin_two_zero_zero_pos hM
  have hL_pos : 0 < L := lt_trans ha0_pos ha0_lt_L
  have hb2_eq : ∀ k, S k 0 1 ^ 2 = a k * (M.trace - a k) - M.det := by
    intro k
    have h := posSemidef_fin_two_sq_apply_zero_one (hPD k).posSemidef
    rwa [htr k, hdet k] at h
  have hstep_diff : ∀ k, a (k + 1) - a k = (a k * (M.trace - a k) - M.det) / a k := by
    intro k
    have hstep : a (k + 1) = a k + S k 0 1 ^ 2 / a k := by
      dsimp only [a, S]
      rw [Function.iterate_succ_apply', lrCholeskyStep_fin_two_apply_zero_zero (hPD k)]
    rw [hstep, hb2_eq k]
    ring
  have hlim_zero : Filter.Tendsto (fun k ↦ a (k + 1) - a k) Filter.atTop (nhds 0) := by
    simpa using ha_shift.sub ha_lim
  have hlim_rhs : Filter.Tendsto (fun k ↦ (a k * (M.trace - a k) - M.det) / a k)
      Filter.atTop (nhds ((L * (M.trace - L) - M.det) / L)) :=
    Filter.Tendsto.div ((ha_lim.mul (tendsto_const_nhds.sub ha_lim)).sub tendsto_const_nhds)
      ha_lim hL_pos.ne'
  have hlim_eq : (L * (M.trace - L) - M.det) / L = 0 := by
    have heq_fn : (fun k ↦ a (k + 1) - a k) =
        fun k ↦ (a k * (M.trace - a k) - M.det) / a k := funext hstep_diff
    have hlim_zero' :
        Filter.Tendsto (fun k ↦ (a k * (M.trace - a k) - M.det) / a k) Filter.atTop (nhds 0) := by
      rwa [heq_fn] at hlim_zero
    exact tendsto_nhds_unique hlim_rhs hlim_zero'
  have hquad_L : L * (M.trace - L) - M.det = 0 :=
    (div_eq_zero_iff.mp hlim_eq).resolve_right hL_pos.ne'
  set disc : ℝ := Real.sqrt (M.trace ^ 2 - 4 * M.det)
  set lamMin : ℝ := (M.trace - disc) / 2
  set lamMax : ℝ := (M.trace + disc) / 2
  have hdisc_sq : disc ^ 2 = M.trace ^ 2 - 4 * M.det :=
    Real.sq_sqrt (posSemidef_fin_two_disc_nonneg hM.posSemidef)
  have hfac_L : (L - lamMin) * (L - lamMax) = 0 := by
    calc
      (L - lamMin) * (L - lamMax)
          = -(L * (M.trace - L) - M.det) - (disc ^ 2 - (M.trace ^ 2 - 4 * M.det)) / 4 := by
        dsimp only [lamMin, lamMax]
        ring
      _ = 0 := by rw [hquad_L, hdisc_sq]; ring
  obtain ⟨hlow, _, _⟩ := posDef_fin_two_eigenvalues_bounds hM h01
  have hL_gt_min : lamMin < L := lt_trans hlow ha0_lt_L
  have hL_eq : L = lamMax :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac_L).resolve_left (sub_ne_zero.mpr hL_gt_min.ne'))
  have h00_lim : Filter.Tendsto (fun k ↦ S k 0 0) Filter.atTop (nhds lamMax) := by
    rwa [hL_eq] at ha_lim
  have h11_lim : Filter.Tendsto (fun k ↦ S k 1 1) Filter.atTop (nhds lamMin) := by
    have h11_eq : (fun k ↦ S k 1 1) = fun k ↦ M.trace - S k 0 0 := by
      ext k
      have h := htr k
      rw [Matrix.trace_fin_two] at h
      linarith
    have hmin_eq : M.trace - lamMax = lamMin := by
      dsimp only [lamMin, lamMax]
      ring
    rw [h11_eq, ← hmin_eq]
    exact tendsto_const_nhds.sub h00_lim
  have hb2_lim : Filter.Tendsto (fun k ↦ S k 0 1 ^ 2) Filter.atTop (nhds 0) := by
    have hb2_fn : (fun k ↦ S k 0 1 ^ 2) = fun k ↦ a k * (M.trace - a k) - M.det :=
      funext hb2_eq
    have h0_eq : lamMax * (M.trace - lamMax) - M.det = 0 := by
      rw [← hL_eq]
      exact hquad_L
    rw [hb2_fn, ← h0_eq]
    exact (h00_lim.mul (tendsto_const_nhds.sub h00_lim)).sub tendsto_const_nhds
  have h01_lim : Filter.Tendsto (fun k ↦ S k 0 1) Filter.atTop (nhds 0) := by
    have habs_lim : Filter.Tendsto (fun k ↦ |S k 0 1|) Filter.atTop (nhds 0) := by
      simpa [Real.sqrt_sq_eq_abs] using hb2_lim.sqrt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_lim)
  have h10_lim : Filter.Tendsto (fun k ↦ S k 1 0) Filter.atTop (nhds 0) := by
    have h10_fn : (fun k ↦ S k 1 0) = fun k ↦ S k 0 1 :=
      funext fun k ↦ posSemidef_fin_two_apply_one_zero (hPD k).posSemidef
    rwa [h10_fn]
  refine tendsto_matrix_fin_two_of_entries ?_ ?_ ?_ ?_ <;>
    simpa [S, lamMax, lamMin, disc]

private lemma fin_two_diag_eq_ordered_of_ge {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) (h01 : M 0 1 = 0) (hge : M 1 1 ≤ M 0 0) :
    M = Matrix.diagonal fun i ↦
      if i = 0 then (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
      else (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2 := by
  have hdisc : Real.sqrt (M.trace ^ 2 - 4 * M.det) = M 0 0 - M 1 1 := by
    have hsq : M.trace ^ 2 - 4 * M.det = (M 0 0 - M 1 1) ^ 2 := by
      rw [Matrix.trace_fin_two, posSemidef_fin_two_det_eq hM, h01]
      ring
    rw [hsq, Real.sqrt_sq (sub_nonneg.mpr hge)]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.diagonal_apply_eq, Fin.zero_eta, ↓reduceIte]
    rw [hdisc, Matrix.trace_fin_two]
    ring
  · simp [h01]
  · simp [posSemidef_fin_two_apply_one_zero hM, h01]
  · simp only [Matrix.diagonal_apply_eq, Fin.mk_one, one_ne_zero, ↓reduceIte]
    rw [hdisc, Matrix.trace_fin_two]
    ring

private lemma fin_two_singular_nonDiag_step_eq {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) (hdet : M.det = 0) (h01 : M 0 1 ≠ 0) :
    qrIterStep M = Matrix.diagonal (fun i ↦
        if i = 0 then (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
        else (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2) ∧
      lrCholeskyStep M = Matrix.diagonal (fun i ↦
        if i = 0 then (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
        else (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2) := by
  have htr_nonneg : 0 ≤ M.trace := by
    rw [Matrix.trace_fin_two]
    exact add_nonneg (hM.diag_nonneg (i := 0)) (hM.diag_nonneg (i := 1))
  have hdisc : Real.sqrt (M.trace ^ 2 - 4 * M.det) = M.trace := by
    rw [hdet, mul_zero, sub_zero, Real.sqrt_sq htr_nonneg]
  have h00_ne : M 0 0 ≠ 0 := by
    intro h0
    have hd := posSemidef_fin_two_det_eq hM
    rw [hdet, h0, zero_mul, zero_sub] at hd
    exact h01 (by nlinarith [sq_nonneg (M 0 1)])
  have h00_pos : 0 < M 0 0 := lt_of_le_of_ne (hM.diag_nonneg (i := 0)) (Ne.symm h00_ne)
  obtain ⟨hx0, hvec⟩ := posSemidef_fin_two_eq_vecMulVec_of_det_eq_zero hM hdet h00_ne
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then Real.sqrt (M 0 0) else M 0 1 / Real.sqrt (M 0 0)
  have hsum_x : ∑ j : Fin 2, x j ^ 2 = M.trace := by
    rw [Fin.sum_univ_two]
    dsimp only [x]
    simp only [↓reduceIte, one_ne_zero]
    have hd := posSemidef_fin_two_det_eq hM
    rw [hdet, eq_comm, sub_eq_zero] at hd
    calc
      Real.sqrt (M 0 0) ^ 2 + (M 0 1 / Real.sqrt (M 0 0)) ^ 2
          = M 0 0 + M 0 1 ^ 2 / (Real.sqrt (M 0 0) * Real.sqrt (M 0 0)) := by
        rw [Real.sq_sqrt h00_pos.le]; ring
      _ = M 0 0 + M 0 0 * M 1 1 / M 0 0 := by rw [Real.mul_self_sqrt h00_pos.le, ← hd]
      _ = M.trace := by rw [mul_div_cancel_left₀ _ h00_ne, Matrix.trace_fin_two]
  have hdiag_eq :
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then ∑ j : Fin 2, x j ^ 2 else 0) =
      Matrix.diagonal (fun i : Fin 2 ↦
        if i = 0 then (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
        else (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, hsum_x, hdisc]
  refine ⟨?_, ?_⟩
  · have hqr := qrIterStep_vecMulVec_eq_diagonal (x := x) hx0
    rw [hvec, hdiag_eq] at hqr
    exact hqr
  · have hlr := lrCholeskyStep_vecMulVec_eq_diagonal (x := x) hx0
    rw [hvec, hdiag_eq] at hlr
    exact hlr

/-- **Observation 1 (global 2×2 QR convergence to ordered eigenvalues)**: for every `2 × 2` PSD
matrix `M` not starting at the unstable diagonal fixed point (`M 0 1 = 0 ∧ M 0 0 < M 1 1`),
`qrIterStep^[k] M` converges to `diag(λ_max, λ_min)`. -/
theorem tendsto_qrIterStep_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosSemidef)
    (hnot_unstable : ¬ (M 0 1 = 0 ∧ M 0 0 < M 1 1)) :
    Filter.Tendsto (fun k ↦ qrIterStep^[k] M) Filter.atTop
      (nhds (Matrix.diagonal fun i ↦
        if i = 0 then (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
        else (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2)) := by
  by_cases h01 : M 0 1 = 0
  · have hge : M 1 1 ≤ M 0 0 := not_lt.mp fun hlt ↦ hnot_unstable ⟨h01, hlt⟩
    have hD : M.IsDiag := (posSemidef_fin_two_isDiag_iff hM).mpr h01
    have hfix : ∀ k, qrIterStep^[k] M = M := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, qrIterStep_of_isDiag hM hD]
    simp_rw [hfix, ← fin_two_diag_eq_ordered_of_ge hM h01 hge]
    exact tendsto_const_nhds
  · by_cases hPD : M.PosDef
    · exact tendsto_qrIterStep_fin_two_of_posDef_nonDiag hPD h01
    · have hdet : M.det = 0 := by
        have hle : ¬ 0 < M.det := fun h ↦ hPD ((posSemidef_fin_two_posDef_iff_det_pos hM).mpr h)
        exact le_antisymm (not_lt.mp hle) hM.det_nonneg
      obtain ⟨hstep1, _⟩ := fin_two_singular_nonDiag_step_eq hM hdet h01
      set D := Matrix.diagonal fun i : Fin 2 ↦
        if i = 0 then (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
        else (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
      have hD_psd : D.PosSemidef := by
        rw [← hstep1]
        exact qrIterStep_posSemidef hM
      have hD_diag : D.IsDiag := Matrix.isDiag_diagonal _
      have hev : ∀ᶠ k in Filter.atTop, qrIterStep^[k] M = D := by
        refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        clear hk
        induction m with
        | zero => simpa using hstep1
        | succ m ih =>
          have hsucc : 1 + (m + 1) = (1 + m) + 1 := by ring
          rw [hsucc, Function.iterate_succ_apply', ih, qrIterStep_of_isDiag hD_psd hD_diag]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Observation 1 (global 2×2 LR convergence to ordered eigenvalues)**: for every `2 × 2` PSD
matrix `M` not starting at the unstable diagonal fixed point (`M 0 1 = 0 ∧ M 0 0 < M 1 1`),
`lrCholeskyStep^[k] M` converges to `diag(λ_max, λ_min)`. -/
theorem tendsto_lrCholeskyStep_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosSemidef)
    (hnot_unstable : ¬ (M 0 1 = 0 ∧ M 0 0 < M 1 1)) :
    Filter.Tendsto (fun k ↦ lrCholeskyStep^[k] M) Filter.atTop
      (nhds (Matrix.diagonal fun i ↦
        if i = 0 then (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
        else (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2)) := by
  by_cases h01 : M 0 1 = 0
  · have hge : M 1 1 ≤ M 0 0 := not_lt.mp fun hlt ↦ hnot_unstable ⟨h01, hlt⟩
    have hD : M.IsDiag := (posSemidef_fin_two_isDiag_iff hM).mpr h01
    have hfix : ∀ k, lrCholeskyStep^[k] M = M := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, lrCholeskyStep_of_isDiag hM hD]
    simp_rw [hfix, ← fin_two_diag_eq_ordered_of_ge hM h01 hge]
    exact tendsto_const_nhds
  · by_cases hPD : M.PosDef
    · exact tendsto_lrCholeskyStep_fin_two_of_posDef_nonDiag hPD h01
    · have hdet : M.det = 0 := by
        have hle : ¬ 0 < M.det := fun h ↦ hPD ((posSemidef_fin_two_posDef_iff_det_pos hM).mpr h)
        exact le_antisymm (not_lt.mp hle) hM.det_nonneg
      obtain ⟨_, hstep1⟩ := fin_two_singular_nonDiag_step_eq hM hdet h01
      set D := Matrix.diagonal fun i : Fin 2 ↦
        if i = 0 then (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
        else (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
      have hD_psd : D.PosSemidef := by
        rw [← hstep1]
        exact lrCholeskyStep_posSemidef M
      have hD_diag : D.IsDiag := Matrix.isDiag_diagonal _
      have hev : ∀ᶠ k in Filter.atTop, lrCholeskyStep^[k] M = D := by
        refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        clear hk
        induction m with
        | zero => simpa using hstep1
        | succ m ih =>
          have hsucc : 1 + (m + 1) = (1 + m) + 1 := by ring
          rw [hsucc, Function.iterate_succ_apply', ih, lrCholeskyStep_of_isDiag hD_psd hD_diag]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Observation 1 (unconditional 2×2 QR diagonal convergence)**: for every `2 × 2` PSD matrix `M`,
the naive QR iterates converge to a nonnegative diagonal matrix orthogonally similar to `M`. -/
theorem exists_diag_tendsto_qrIterStep_of_posSemidef {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) :
    ∃ d : Fin 2 → ℝ, (∀ i, 0 ≤ d i) ∧ OrthogonallySimilar M (Matrix.diagonal d) ∧
      Filter.Tendsto (fun k ↦ qrIterStep^[k] M) Filter.atTop (nhds (Matrix.diagonal d)) := by
  by_cases hu : M 0 1 = 0 ∧ M 0 0 < M 1 1
  · have hD : M.IsDiag := (posSemidef_fin_two_isDiag_iff hM).mpr hu.1
    refine ⟨Matrix.diag M, fun i ↦ hM.diag_nonneg (i := i), ?_, ?_⟩
    · simp [hD.diagonal_diag]
    · have hfix : ∀ k, qrIterStep^[k] M = M := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, qrIterStep_of_isDiag hM hD]
      simp_rw [hfix, hD.diagonal_diag]
      exact tendsto_const_nhds
  · set d : Fin 2 → ℝ := fun i ↦
      if i = 0 then (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
      else (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
    have hlim := tendsto_qrIterStep_fin_two hM hu
    have hD_herm : (Matrix.diagonal d).IsHermitian := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij, Ne.symm]
    have hD_psd : (Matrix.diagonal d).PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hD_herm, fun x ↦ ?_⟩
      have hcont : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ star x ⬝ᵥ A.mulVec x) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial]
        fun_prop
      exact ge_of_tendsto' (hcont.continuousAt.tendsto.comp hlim) fun k ↦
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (qrIterStep_iterate_posSemidef hM k)).2 x
    refine ⟨d, fun i ↦ (Matrix.posSemidef_diagonal_iff.mp hD_psd) i, ?_, hlim⟩
    have htr_const : Filter.Tendsto (fun _ : ℕ ↦ M.trace) Filter.atTop (nhds M.trace) :=
      tendsto_const_nhds
    have htr : M.trace = (Matrix.diagonal d).trace :=
      tendsto_nhds_unique htr_const
        (by
          have hc : Continuous (Matrix.trace : Matrix (Fin 2) (Fin 2) ℝ → ℝ) := by
            rw [show (Matrix.trace : Matrix (Fin 2) (Fin 2) ℝ → ℝ) =
                fun A ↦ A 0 0 + A 1 1 from funext Matrix.trace_fin_two]
            fun_prop
          exact (hc.continuousAt.tendsto.comp hlim).congr'
            (Filter.Eventually.of_forall fun k ↦
              (qrIterStep_iterate_orthogonallySimilar M k).trace_eq.symm))
    have hdet_const : Filter.Tendsto (fun _ : ℕ ↦ M.det) Filter.atTop (nhds M.det) :=
      tendsto_const_nhds
    have hdet : M.det = (Matrix.diagonal d).det :=
      tendsto_nhds_unique hdet_const
        (by
          have hc : Continuous (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) := by
            rw [show (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) =
                fun A ↦ A 0 0 * A 1 1 - A 0 1 * A 1 0 from funext Matrix.det_fin_two]
            fun_prop
          exact (hc.continuousAt.tendsto.comp hlim).congr'
            (Filter.Eventually.of_forall fun k ↦
              (qrIterStep_iterate_orthogonallySimilar M k).det_eq.symm))
    refine (orthogonallySimilar_iff_charpoly_eq hM.isHermitian hD_psd.isHermitian).mpr ?_
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, htr, hdet]

/-- **Observation 1 (unconditional 2×2 LR diagonal convergence)**: for every `2 × 2` PSD matrix `M`,
the LR/Cholesky iterates converge to a nonnegative diagonal matrix orthogonally similar to `M`. -/
theorem exists_diag_tendsto_lrCholeskyStep_of_posSemidef {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) :
    ∃ d : Fin 2 → ℝ, (∀ i, 0 ≤ d i) ∧ OrthogonallySimilar M (Matrix.diagonal d) ∧
      Filter.Tendsto (fun k ↦ lrCholeskyStep^[k] M) Filter.atTop (nhds (Matrix.diagonal d)) := by
  by_cases hu : M 0 1 = 0 ∧ M 0 0 < M 1 1
  · have hD : M.IsDiag := (posSemidef_fin_two_isDiag_iff hM).mpr hu.1
    refine ⟨Matrix.diag M, fun i ↦ hM.diag_nonneg (i := i), ?_, ?_⟩
    · simp [hD.diagonal_diag]
    · have hfix : ∀ k, lrCholeskyStep^[k] M = M := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, lrCholeskyStep_of_isDiag hM hD]
      simp_rw [hfix, hD.diagonal_diag]
      exact tendsto_const_nhds
  · set d : Fin 2 → ℝ := fun i ↦
      if i = 0 then (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
      else (M.trace - Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2
    have hlim := tendsto_lrCholeskyStep_fin_two hM hu
    have hD_herm : (Matrix.diagonal d).IsHermitian := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij, Ne.symm]
    have hD_psd : (Matrix.diagonal d).PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hD_herm, fun x ↦ ?_⟩
      have hcont : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ star x ⬝ᵥ A.mulVec x) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial]
        fun_prop
      exact ge_of_tendsto' (hcont.continuousAt.tendsto.comp hlim) fun k ↦
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (lrCholeskyStep_iterate_posSemidef hM k)).2 x
    refine ⟨d, fun i ↦ (Matrix.posSemidef_diagonal_iff.mp hD_psd) i, ?_, hlim⟩
    have htr_const : Filter.Tendsto (fun _ : ℕ ↦ M.trace) Filter.atTop (nhds M.trace) :=
      tendsto_const_nhds
    have htr : M.trace = (Matrix.diagonal d).trace :=
      tendsto_nhds_unique htr_const
        (by
          have hc : Continuous (Matrix.trace : Matrix (Fin 2) (Fin 2) ℝ → ℝ) := by
            rw [show (Matrix.trace : Matrix (Fin 2) (Fin 2) ℝ → ℝ) =
                fun A ↦ A 0 0 + A 1 1 from funext Matrix.trace_fin_two]
            fun_prop
          exact (hc.continuousAt.tendsto.comp hlim).congr'
            (Filter.Eventually.of_forall fun k ↦
              (lrCholeskyStep_iterate_orthogonallySimilar hM k).trace_eq.symm))
    have hdet_const : Filter.Tendsto (fun _ : ℕ ↦ M.det) Filter.atTop (nhds M.det) :=
      tendsto_const_nhds
    have hdet : M.det = (Matrix.diagonal d).det :=
      tendsto_nhds_unique hdet_const
        (by
          have hc : Continuous (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) := by
            rw [show (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ) =
                fun A ↦ A 0 0 * A 1 1 - A 0 1 * A 1 0 from funext Matrix.det_fin_two]
            fun_prop
          exact (hc.continuousAt.tendsto.comp hlim).congr'
            (Filter.Eventually.of_forall fun k ↦
              (lrCholeskyStep_iterate_orthogonallySimilar hM k).det_eq.symm))
    refine (orthogonallySimilar_iff_charpoly_eq hM.isHermitian hD_psd.isHermitian).mpr ?_
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, htr, hdet]

/-- **Observation 6 (QR repulsion near the unstable diagonal fixed point)**: for eigenvalues
`0 < λ₁ < λ₂`, near `diag(λ₁, λ₂)` (`M 0 0 < 2 * λ₁ * λ₂ / (λ₁ + λ₂)` and `M 0 1 ≠ 0`), one QR
step strictly increases `|M 0 1|`. -/
theorem qrIterStep_fin_two_unstable_repulsion {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlam : lam1 < lam2) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef)
    (htr : M.trace = lam1 + lam2) (hdet : M.det = lam1 * lam2) (h01 : M 0 1 ≠ 0)
    (hnear : M 0 0 < 2 * lam1 * lam2 / (lam1 + lam2)) :
    |M 0 1| < |(qrIterStep M) 0 1| := by
  have hsum_pos : 0 < lam1 + lam2 := by linarith
  have hden_eq : M 0 0 ^ 2 + M 0 1 ^ 2 = M 0 0 * (lam1 + lam2) - lam1 * lam2 := by
    rw [posSemidef_fin_two_sq_apply_zero_one hM.posSemidef, htr, hdet]
    ring
  have h00 : 0 < M 0 0 := posDef_fin_two_zero_zero_pos hM
  have hden_pos : 0 < M 0 0 ^ 2 + M 0 1 ^ 2 := by nlinarith [sq_pos_of_pos h00, sq_nonneg (M 0 1)]
  have hden_lt : M 0 0 ^ 2 + M 0 1 ^ 2 < M.det := by
    rw [hden_eq, hdet]
    have hmul : M 0 0 * (lam1 + lam2) < 2 * lam1 * lam2 := (lt_div_iff₀ hsum_pos).mp hnear
    linarith
  have hfac_gt : 1 < M.det / (M 0 0 ^ 2 + M 0 1 ^ 2) := (one_lt_div hden_pos).mpr hden_lt
  rw [qrIterStep_fin_two_apply_zero_one hM, abs_mul,
    abs_of_pos (div_pos hM.det_pos hden_pos)]
  nlinarith [abs_pos.mpr h01]

/-- **Observation 6 (LR repulsion near the unstable diagonal fixed point)**: for any
positive-definite `2 × 2` matrix `M` with `M.det = lam1 * lam2`, `M 0 1 ≠ 0`, and
`M 0 0 < √(lam1 * lam2)` (in particular near `diag(λ₁, λ₂)` with `0 < λ₁ < λ₂`), one LR step
strictly increases `|M 0 1|`. -/
theorem lrCholeskyStep_fin_two_unstable_repulsion {lam1 lam2 : ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef)
    (hdet : M.det = lam1 * lam2) (h01 : M 0 1 ≠ 0) (hnear : M 0 0 < Real.sqrt (lam1 * lam2)) :
    |M 0 1| < |(lrCholeskyStep M) 0 1| := by
  have h00 : 0 < M 0 0 := posDef_fin_two_zero_zero_pos hM
  have hfac_gt : 1 < Real.sqrt M.det / M 0 0 := by
    rw [hdet]
    exact (one_lt_div h00).mpr hnear
  rw [lrCholeskyStep_fin_two_apply_zero_one hM, abs_mul,
    abs_of_pos (div_pos (Real.sqrt_pos.mpr hM.det_pos) h00)]
  nlinarith [abs_pos.mpr h01]

/-- **Observation 5 (QR contraction near the stable diagonal fixed point)**: for eigenvalues
`0 < λ₁ < λ₂`, whenever `(λ₁ + λ₂) / 2 < M 0 0` and `M 0 1 ≠ 0`, one QR step strictly decreases
`|M 0 1|`. -/
theorem qrIterStep_fin_two_stable_attraction {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam : lam1 < lam2)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) (htr : M.trace = lam1 + lam2)
    (hdet : M.det = lam1 * lam2) (h01 : M 0 1 ≠ 0) (hnear : (lam1 + lam2) / 2 < M 0 0) :
    |(qrIterStep M) 0 1| < |M 0 1| := by
  have hsum_pos : 0 < lam1 + lam2 := by linarith
  have hden_eq : M 0 0 ^ 2 + M 0 1 ^ 2 = M 0 0 * (lam1 + lam2) - lam1 * lam2 := by
    rw [posSemidef_fin_two_sq_apply_zero_one hM.posSemidef, htr, hdet]
    ring
  have h00 : 0 < M 0 0 := posDef_fin_two_zero_zero_pos hM
  have hden_pos : 0 < M 0 0 ^ 2 + M 0 1 ^ 2 := by nlinarith [sq_pos_of_pos h00, sq_nonneg (M 0 1)]
  have hdet_lt : M.det < M 0 0 ^ 2 + M 0 1 ^ 2 := by
    rw [hden_eq, hdet]
    have ham : 4 * (lam1 * lam2) < (lam1 + lam2) ^ 2 := by
      nlinarith [sq_pos_of_pos (sub_pos.mpr hlam)]
    nlinarith
  have hfac_lt : M.det / (M 0 0 ^ 2 + M 0 1 ^ 2) < 1 := (div_lt_one hden_pos).mpr hdet_lt
  rw [qrIterStep_fin_two_apply_zero_one hM, abs_mul,
    abs_of_pos (div_pos hM.det_pos hden_pos)]
  nlinarith [abs_pos.mpr h01]

/-- **Observation 5 (LR contraction near the stable diagonal fixed point)**: for eigenvalues
`0 < λ₁ < λ₂`, whenever `(λ₁ + λ₂) / 2 < M 0 0` and `M 0 1 ≠ 0`, one LR step strictly decreases
`|M 0 1|`. -/
theorem lrCholeskyStep_fin_two_stable_attraction {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlam : lam1 < lam2) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef)
    (hdet : M.det = lam1 * lam2) (h01 : M 0 1 ≠ 0) (hnear : (lam1 + lam2) / 2 < M 0 0) :
    |(lrCholeskyStep M) 0 1| < |M 0 1| := by
  have h00 : 0 < M 0 0 := posDef_fin_two_zero_zero_pos hM
  have hsqrt_lt : Real.sqrt M.det < M 0 0 := by
    rw [hdet]
    refine (Real.sqrt_lt' h00).mpr ?_
    have ham : 4 * (lam1 * lam2) < (lam1 + lam2) ^ 2 := by
      nlinarith [sq_pos_of_pos (sub_pos.mpr hlam)]
    have hsum : 0 < lam1 + lam2 := by linarith
    nlinarith
  have hfac_lt : Real.sqrt M.det / M 0 0 < 1 := (div_lt_one h00).mpr hsqrt_lt
  rw [lrCholeskyStep_fin_two_apply_zero_one hM, abs_mul,
    abs_of_pos (div_pos (Real.sqrt_pos.mpr hM.det_pos) h00)]
  nlinarith [abs_pos.mpr h01]

/-- **Observation 6 (slow QR escape near the unstable fixed point)**: for eigenvalues
`0 < λ₁ ≤ λ₂`, the single-step off-diagonal displacement is bounded by `(λ₂ / λ₁ + 1) * |M 0 1|`,
so it vanishes as `M 0 1 → 0`. -/
theorem qrIterStep_fin_two_slow_escape_bound {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam : lam1 ≤ lam2)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) (htr : M.trace = lam1 + lam2)
    (hdet : M.det = lam1 * lam2) :
    |(qrIterStep M) 0 1 - M 0 1| ≤ (lam2 / lam1 + 1) * |M 0 1| := by
  have hquad : (M 0 0 - lam1) * (lam2 - M 0 0) = M 0 1 ^ 2 := by
    rw [posSemidef_fin_two_sq_apply_zero_one hM.posSemidef, htr, hdet]
    ring
  have h00_ge : lam1 ≤ M 0 0 := by
    by_contra hlt
    have h1 : M 0 0 - lam1 < 0 := by linarith
    have h2 : 0 < lam2 - M 0 0 := by linarith
    nlinarith [sq_nonneg (M 0 1)]
  have h00 : 0 < M 0 0 := posDef_fin_two_zero_zero_pos hM
  have hden_pos : 0 < M 0 0 ^ 2 + M 0 1 ^ 2 := by nlinarith [sq_pos_of_pos h00, sq_nonneg (M 0 1)]
  have hden_ge : lam1 ^ 2 ≤ M 0 0 ^ 2 + M 0 1 ^ 2 := by nlinarith [sq_nonneg (M 0 1)]
  have hfac_nonneg : 0 ≤ M.det / (M 0 0 ^ 2 + M 0 1 ^ 2) :=
    div_nonneg hM.det_pos.le hden_pos.le
  have hfac_le : M.det / (M 0 0 ^ 2 + M 0 1 ^ 2) ≤ lam2 / lam1 := by
    calc
      M.det / (M 0 0 ^ 2 + M 0 1 ^ 2)
          ≤ (lam1 * lam2) / lam1 ^ 2 := by
        rw [hdet]
        exact div_le_div_of_nonneg_left (mul_nonneg hlam1.le (le_trans hlam1.le hlam))
          (sq_pos_of_pos hlam1) hden_ge
      _ = lam2 / lam1 := by field_simp [hlam1.ne']
  have habs_fac : |M.det / (M 0 0 ^ 2 + M 0 1 ^ 2) - 1| ≤ lam2 / lam1 + 1 := by
    rw [abs_le]
    constructor <;> linarith [div_nonneg (le_trans hlam1.le hlam) hlam1.le]
  calc
    |(qrIterStep M) 0 1 - M 0 1|
        = |(M.det / (M 0 0 ^ 2 + M 0 1 ^ 2) - 1) * M 0 1| := by
      rw [qrIterStep_fin_two_apply_zero_one hM]
      ring_nf
    _ = |M.det / (M 0 0 ^ 2 + M 0 1 ^ 2) - 1| * |M 0 1| := abs_mul _ _
    _ ≤ (lam2 / lam1 + 1) * |M 0 1| :=
      mul_le_mul_of_nonneg_right habs_fac (abs_nonneg _)

/-- **Observation 6 (slow LR escape near the unstable fixed point)**: for eigenvalues
`0 < λ₁ ≤ λ₂`, the single-step off-diagonal displacement is bounded by
`(Real.sqrt (λ₁ * λ₂) / λ₁ + 1) * |M 0 1|`, so it vanishes as `M 0 1 → 0`. -/
theorem lrCholeskyStep_fin_two_slow_escape_bound {lam1 lam2 : ℝ} (hlam1 : 0 < lam1)
    (hlam : lam1 ≤ lam2) {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef)
    (htr : M.trace = lam1 + lam2) (hdet : M.det = lam1 * lam2) :
    |(lrCholeskyStep M) 0 1 - M 0 1| ≤ (Real.sqrt (lam1 * lam2) / lam1 + 1) * |M 0 1| := by
  have hquad : (M 0 0 - lam1) * (lam2 - M 0 0) = M 0 1 ^ 2 := by
    rw [posSemidef_fin_two_sq_apply_zero_one hM.posSemidef, htr, hdet]
    ring
  have h00_ge : lam1 ≤ M 0 0 := by
    by_contra hlt
    have h1 : M 0 0 - lam1 < 0 := by linarith
    have h2 : 0 < lam2 - M 0 0 := by linarith
    nlinarith [sq_nonneg (M 0 1)]
  have h00 : 0 < M 0 0 := posDef_fin_two_zero_zero_pos hM
  have hfac_nonneg : 0 ≤ Real.sqrt M.det / M 0 0 := div_nonneg (Real.sqrt_nonneg _) h00.le
  have hfac_le : Real.sqrt M.det / M 0 0 ≤ Real.sqrt (lam1 * lam2) / lam1 := by
    rw [hdet]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hlam1 h00_ge
  have habs_fac : |Real.sqrt M.det / M 0 0 - 1| ≤ Real.sqrt (lam1 * lam2) / lam1 + 1 := by
    rw [abs_le]
    constructor <;> linarith
  calc
    |(lrCholeskyStep M) 0 1 - M 0 1|
        = |(Real.sqrt M.det / M 0 0 - 1) * M 0 1| := by
      rw [lrCholeskyStep_fin_two_apply_zero_one hM]
      ring_nf
    _ = |Real.sqrt M.det / M 0 0 - 1| * |M 0 1| := abs_mul _ _
    _ ≤ (Real.sqrt (lam1 * lam2) / lam1 + 1) * |M 0 1| :=
      mul_le_mul_of_nonneg_right habs_fac (abs_nonneg _)

/-- **Observation 7 (slow QR rotation near circles)**: for `0 < c`, as `M → c • 1` through
non-diagonal positive-definite `2 × 2` matrices, the off-diagonal contraction ratio
`(qrIterStep M) 0 1 / M 0 1` converges to `1`. -/
theorem tendsto_qrIterStep_fin_two_near_circle {ι : Type*} {l : Filter ι}
    {M : ι → Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (hc : 0 < c)
    (hM : Filter.Tendsto M l (nhds (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))))
    (hPD : ∀ᶠ k in l, (M k).PosDef) (h01 : ∀ᶠ k in l, (M k) 0 1 ≠ 0) :
    Filter.Tendsto (fun k ↦ (qrIterStep (M k)) 0 1 / (M k) 0 1) l (nhds 1) := by
  have hentry : ∀ i j : Fin 2, Filter.Tendsto (fun k ↦ M k i j) l
      (nhds ((c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j)) := by
    intro i j
    exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp hM
  have h00 : Filter.Tendsto (fun k ↦ M k 0 0) l (nhds c) := by simpa using hentry 0 0
  have h01_lim : Filter.Tendsto (fun k ↦ M k 0 1) l (nhds 0) := by simpa using hentry 0 1
  have h10_lim : Filter.Tendsto (fun k ↦ M k 1 0) l (nhds 0) := by simpa using hentry 1 0
  have h11 : Filter.Tendsto (fun k ↦ M k 1 1) l (nhds c) := by simpa using hentry 1 1
  have hdet_lim : Filter.Tendsto (fun k ↦ (M k).det) l (nhds (c ^ 2)) := by
    have hdet_fn : (fun k ↦ (M k).det) = fun k ↦ M k 0 0 * M k 1 1 - M k 0 1 * M k 1 0 :=
      funext fun k ↦ Matrix.det_fin_two (M k)
    rw [hdet_fn]
    have hlim := (h00.mul h11).sub (h01_lim.mul h10_lim)
    simpa [sq] using hlim
  have hden_lim : Filter.Tendsto (fun k ↦ M k 0 0 ^ 2 + M k 0 1 ^ 2) l (nhds (c ^ 2)) := by
    have hlim := (h00.pow 2).add (h01_lim.pow 2)
    simpa using hlim
  have hratio : Filter.Tendsto (fun k ↦ (M k).det / (M k 0 0 ^ 2 + M k 0 1 ^ 2)) l (nhds 1) := by
    have hlim := hdet_lim.div hden_lim (pow_ne_zero 2 hc.ne')
    rwa [div_self (pow_ne_zero 2 hc.ne')] at hlim
  refine hratio.congr' ?_
  filter_upwards [hPD, h01] with k hkPD hk01
  rw [qrIterStep_fin_two_apply_zero_one hkPD, mul_div_cancel_right₀ _ hk01]

/-- **Observation 7 (slow LR rotation near circles)**: for `0 < c`, as `M → c • 1` through
non-diagonal positive-definite `2 × 2` matrices, the off-diagonal contraction ratio
`(lrCholeskyStep M) 0 1 / M 0 1` converges to `1`. -/
theorem tendsto_lrCholeskyStep_fin_two_near_circle {ι : Type*} {l : Filter ι}
    {M : ι → Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (hc : 0 < c)
    (hM : Filter.Tendsto M l (nhds (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))))
    (hPD : ∀ᶠ k in l, (M k).PosDef) (h01 : ∀ᶠ k in l, (M k) 0 1 ≠ 0) :
    Filter.Tendsto (fun k ↦ (lrCholeskyStep (M k)) 0 1 / (M k) 0 1) l (nhds 1) := by
  have hentry : ∀ i j : Fin 2, Filter.Tendsto (fun k ↦ M k i j) l
      (nhds ((c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j)) := by
    intro i j
    exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp hM
  have h00 : Filter.Tendsto (fun k ↦ M k 0 0) l (nhds c) := by simpa using hentry 0 0
  have h01_lim : Filter.Tendsto (fun k ↦ M k 0 1) l (nhds 0) := by simpa using hentry 0 1
  have h10_lim : Filter.Tendsto (fun k ↦ M k 1 0) l (nhds 0) := by simpa using hentry 1 0
  have h11 : Filter.Tendsto (fun k ↦ M k 1 1) l (nhds c) := by simpa using hentry 1 1
  have hdet_lim : Filter.Tendsto (fun k ↦ (M k).det) l (nhds (c ^ 2)) := by
    have hdet_fn : (fun k ↦ (M k).det) = fun k ↦ M k 0 0 * M k 1 1 - M k 0 1 * M k 1 0 :=
      funext fun k ↦ Matrix.det_fin_two (M k)
    rw [hdet_fn]
    have hlim := (h00.mul h11).sub (h01_lim.mul h10_lim)
    simpa [sq] using hlim
  have hsqrt_lim : Filter.Tendsto (fun k ↦ Real.sqrt (M k).det) l (nhds c) := by
    have hlim := hdet_lim.sqrt
    rwa [Real.sqrt_sq hc.le] at hlim
  have hratio : Filter.Tendsto (fun k ↦ Real.sqrt (M k).det / M k 0 0) l (nhds 1) := by
    have hlim := hsqrt_lim.div h00 hc.ne'
    rwa [div_self hc.ne'] at hlim
  refine hratio.congr' ?_
  filter_upwards [hPD, h01] with k hkPD hk01
  rw [lrCholeskyStep_fin_two_apply_zero_one hkPD, mul_div_cancel_right₀ _ hk01]

end Observations

/-! ### 5. Concrete intended-domain non-vacuity witnesses -/

section Witnesses

/-- Concrete `2 × 2` intended-domain non-vacuity witnesses demonstrating:
1. An indefinite real symmetric matrix shifted by `μ = 3` into the positive-definite cone;
2. A non-diagonal positive-definite matrix `M` moving non-trivially under both `qrIterStep` and
   `lrCholeskyStep` while preserving orthogonal similarity and strictly increasing `M 0 0`;
3. A singular rank-one non-diagonal PSD matrix aligning to diagonal form in one step under both
   QR and LR, contrasted with a diagonal PSD fixed point. -/
theorem exists_qr_lr_nonDiag_witnesses :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℝ),
      A.IsSymm ∧ ¬ A.PosSemidef ∧ (A + μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef) ∧
    (∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M.PosDef ∧ ¬ M.IsDiag ∧ qrIterStep M ≠ M ∧ lrCholeskyStep M ≠ M ∧
      OrthogonallySimilar M (qrIterStep M) ∧ OrthogonallySimilar M (lrCholeskyStep M) ∧
      M 0 0 < (qrIterStep M) 0 0 ∧ M 0 0 < (lrCholeskyStep M) 0 0) ∧
    (∃ (S D : Matrix (Fin 2) (Fin 2) ℝ),
      S.PosSemidef ∧ ¬ S.PosDef ∧ ¬ S.IsDiag ∧
      (qrIterStep S).IsDiag ∧ (lrCholeskyStep S).IsDiag ∧
      D.PosSemidef ∧ D.IsDiag ∧ qrIterStep D = D ∧ lrCholeskyStep D = D) := by
  refine ⟨?_, ?_, ?_⟩
  · let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then -1 else 1) else (if j = 0 then 1 else 2)
    refine ⟨A, 3, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [A]
    · intro hPSD
      have h00 : 0 ≤ A 0 0 := hPSD.diag_nonneg
      norm_num [A] at h00
    · let B : Matrix (Fin 2) (Fin 2) ℝ := A + (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      have hB_psd : B.PosSemidef := by
        refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
        · ext i j
          fin_cases i <;> fin_cases j <;> simp [B, A]
        · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, B, A,
            Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul,
            ↓reduceIte, zero_ne_one, one_ne_zero]
          nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
      refine (posSemidef_fin_two_posDef_iff_det_pos hB_psd).mpr ?_
      rw [posSemidef_fin_two_det_eq hB_psd]
      norm_num [B, A]
  · let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 1 else 5)
    have hM_psd : M.PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [M]
      · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, M, Matrix.of_apply,
          ↓reduceIte, one_ne_zero]
        nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    have hM_pd : M.PosDef := by
      refine (posSemidef_fin_two_posDef_iff_det_pos hM_psd).mpr ?_
      rw [posSemidef_fin_two_det_eq hM_psd]
      norm_num [M]
    have hM_nd : ¬ M.IsDiag := by
      rw [posSemidef_fin_two_isDiag_iff hM_psd]
      norm_num [M]
    refine ⟨M, hM_pd, hM_nd, ?_, ?_, qrIterStep_orthogonallySimilar M,
      lrCholeskyStep_orthogonallySimilar hM_psd,
      qrIterStep_fin_two_zero_zero_lt hM_pd hM_nd,
      lrCholeskyStep_fin_two_zero_zero_lt hM_pd hM_nd⟩
    · intro hfix
      exact hM_nd ((qrIterStep_eq_self_iff_isDiag hM_psd).mp hfix)
    · intro hfix
      exact hM_nd ((lrCholeskyStep_eq_self_iff_isDiag hM_psd).mp hfix)
  · let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec x x
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 3 else 1
    have hS_psd : S.PosSemidef := by
      simpa [S] using Matrix.posSemidef_vecMulVec_self_star x
    have hS_det : S.det = 0 := by
      rw [posSemidef_fin_two_det_eq hS_psd]
      norm_num [S, x, Matrix.vecMulVec_apply]
    have hS_not_pd : ¬ S.PosDef := fun hPD ↦ by
      linarith [hPD.det_pos, hS_det]
    have hS_nd : ¬ S.IsDiag := by
      rw [posSemidef_fin_two_isDiag_iff hS_psd]
      norm_num [S, x, Matrix.vecMulVec_apply]
    have hD_psd : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
      fin_cases i <;> norm_num [D]
    have hD_diag : D.IsDiag := Matrix.isDiag_diagonal _
    refine ⟨S, D, hS_psd, hS_not_pd, hS_nd,
      qrIterStep_fin_two_isDiag_of_det_eq_zero hS_psd hS_det,
      lrCholeskyStep_fin_two_isDiag_of_det_eq_zero hS_psd hS_det,
      hD_psd, hD_diag, qrIterStep_of_isDiag hD_psd hD_diag, lrCholeskyStep_of_isDiag hD_psd hD_diag⟩

end Witnesses

end Papers.arxiv_2204_00383
