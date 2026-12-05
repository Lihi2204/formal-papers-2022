module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Benjamín A. Itzá-Ortiz and Rubén A. Martínez-Avendaño, "Matrices similar to centrosymmetric
matrices", arXiv:2210.04594 (v1), https://arxiv.org/abs/2210.04594 (published in J. Korean Math.
Soc. 59 (2022), no. 5, 997-1013, DOI: 10.4134/JKMS.j220108). Original paper copyright (c) 2022
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.RCLike.Sqrt
public import Papers.arxiv_2210_04594.Similarity

import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Linear-Entry Toeplitz Matrix Similarity Examples

This module formalizes the linear-entry Toeplitz matrix applications and remarks at the end of
Section 1 (, compiled lines 350–447) of Benjamín A. Itzá-Ortiz and Rubén A.
Martínez-Avendaño, "Matrices similar to centrosymmetric matrices" (`arXiv:2210.04594v1`):

1. **General linear-entry Toeplitz matrices (`Papers.arxiv_2210_04594.toeplitzLinear`)**:
   the `n × n` complex Toeplitz matrix with `(i, j)` entry `α + i - j`, together with its
   `2m × 2m` even block decomposition
   `Papers.arxiv_2210_04594.toeplitzLinear_evenBlockMatrix`.
2. **`4 × 4` Toeplitz example (compiled lines 352–389)**:
   when `α ^ 2 ≠ 5`, the explicit invertible `2 × 2` matrix
   `Papers.arxiv_2210_04594.toeplitzFourX α` solves `X * A = D * X` and `C = X * B * X`,
   proving `toeplitzLinear 4 α` is conjugate to a centrosymmetric matrix
   (`Papers.arxiv_2210_04594.toeplitzLinear_four_similar_of_sq_ne_five`); when `α ^ 2 = 5`,
   `C = X * B * X` has exactly two solutions `±X_pos`, neither of which satisfies `X * A = D * X`
   (`Papers.arxiv_2210_04594.toeplitzLinear_four_sq_eq_five_solutions`).
3. **`6 × 6` Toeplitz example (compiled lines 392–444)**:
   when `9 * α ^ 2 ≠ 105` and `α ≠ 15`, `Papers.arxiv_2210_04594.toeplitzSixX α` yields
   similarity to a centrosymmetric matrix
   (`Papers.arxiv_2210_04594.toeplitzLinear_six_similar_of_sq_ne`); at `α = 15`,
   `Papers.arxiv_2210_04594.toeplitzSixFifteenX` covers the remaining nonsingular case
   (`Papers.arxiv_2210_04594.toeplitzLinear_six_similar_fifteen`), combining into
   `Papers.arxiv_2210_04594.toeplitzLinear_six_similar_of_nine_sq_ne`; when `9 * α ^ 2 = 105`, no
   solution to `C = X * B * X` satisfies `X * A = D * X`
   (`Papers.arxiv_2210_04594.toeplitzLinear_six_sq_eq_105_no_intertwine`), while the full
   solution set consists of two parallel complex lines `s • X_base + t • Z` (`s ∈ {1, -1}`,
   `t : ℂ`), and is therefore infinite
   (`Papers.arxiv_2210_04594.toeplitzLinear_six_sq_eq_105_solutions_erratum`).
4. **`2 × 2` Toeplitz remark (compiled line 446)**:
   the `1 × 1` blocks of `toeplitzLinear 2 α` admit an invertible solution to `X * A = D * X` and
   `C = X * B * X` iff `α ≠ 1 ∧ α ≠ -1`
   (`Papers.arxiv_2210_04594.toeplitzLinear_two_block_eq_iff`), and `toeplitzLinear 2 α` is
   conjugate to a centrosymmetric matrix iff `α ≠ 1 ∧ α ≠ -1`
   (`Papers.arxiv_2210_04594.toeplitzLinear_two_similar_iff`).

## Main declarations

* `Papers.arxiv_2210_04594.toeplitzLinear`, `Papers.arxiv_2210_04594.toeplitzLinear_def`,
  `Papers.arxiv_2210_04594.toeplitzLinear_apply`,
  `Papers.arxiv_2210_04594.toeplitzLinear_evenBlockMatrix`: linear-entry Toeplitz matrices and
  block form.
* `Papers.arxiv_2210_04594.toeplitzFourX`, `Papers.arxiv_2210_04594.toeplitzFourX_spec`,
  `Papers.arxiv_2210_04594.toeplitzLinear_four_similar_of_sq_ne_five`,
  `Papers.arxiv_2210_04594.toeplitzLinear_four_sq_eq_five_solutions`: `4 × 4` Toeplitz analysis.
* `Papers.arxiv_2210_04594.toeplitzSixX`, `Papers.arxiv_2210_04594.toeplitzSixX_spec`,
  `Papers.arxiv_2210_04594.toeplitzLinear_six_similar_of_sq_ne`,
  `Papers.arxiv_2210_04594.toeplitzSixFifteenX`,
  `Papers.arxiv_2210_04594.toeplitzSixFifteenX_spec`,
  `Papers.arxiv_2210_04594.toeplitzLinear_six_similar_fifteen`,
  `Papers.arxiv_2210_04594.toeplitzLinear_six_similar_of_nine_sq_ne`,
  `Papers.arxiv_2210_04594.toeplitzLinear_six_sq_eq_105_no_intertwine`,
  `Papers.arxiv_2210_04594.toeplitzLinear_six_sq_eq_105_solutions_erratum`: `6 × 6` Toeplitz
  analysis and classification of solutions at `9 * α ^ 2 = 105`.
* `Papers.arxiv_2210_04594.toeplitzLinear_two_block_eq_iff`,
  `Papers.arxiv_2210_04594.toeplitzLinear_two_similar_iff`:
  `2 × 2` Toeplitz block-equation and similarity characterizations.

## Source correspondence

Compiled LaTeX source: `main.tex` (`arXiv:2210.04594v1`),
Section 1, lines 350–447:
* `4 × 4` Toeplitz example (lines 352–389): `Papers.arxiv_2210_04594.toeplitzFourX`,
  `Papers.arxiv_2210_04594.toeplitzFourX_spec`,
  `Papers.arxiv_2210_04594.toeplitzLinear_four_similar_of_sq_ne_five`,
  `Papers.arxiv_2210_04594.toeplitzLinear_four_sq_eq_five_solutions`.
* `6 × 6` Toeplitz example (lines 392–444): `Papers.arxiv_2210_04594.toeplitzSixX`,
  `Papers.arxiv_2210_04594.toeplitzSixX_spec`,
  `Papers.arxiv_2210_04594.toeplitzLinear_six_similar_of_sq_ne`,
  `Papers.arxiv_2210_04594.toeplitzSixFifteenX`,
  `Papers.arxiv_2210_04594.toeplitzSixFifteenX_spec`,
  `Papers.arxiv_2210_04594.toeplitzLinear_six_similar_fifteen`,
  `Papers.arxiv_2210_04594.toeplitzLinear_six_similar_of_nine_sq_ne`,
  `Papers.arxiv_2210_04594.toeplitzLinear_six_sq_eq_105_no_intertwine`,
  `Papers.arxiv_2210_04594.toeplitzLinear_six_sq_eq_105_solutions_erratum`.
* `2 × 2` Toeplitz remark (line 446):
  `Papers.arxiv_2210_04594.toeplitzLinear_two_block_eq_iff`,
  `Papers.arxiv_2210_04594.toeplitzLinear_two_similar_iff`.

## Formalization Notes

In `arXiv:2210.04594v1`, at the end of the `6 × 6` Toeplitz example in Section 1
(, compiled line 443), the text states that when `α = ± √(35 / 3)` (that is,
`9 * α ^ 2 = 105`) there are "only two solutions to the matrix equation `C = X B X`". In fact,
when `9 * α ^ 2 = 105`, the `3 × 3` block `B` is singular of rank `2` with both left and right
kernels spanned by `v = ![1, -2, 1]`, so adding any complex scalar multiple of `Z = v * vᵀ` to a
solution leaves `X * B * X` unchanged. Thus `C = X * B * X` admits infinitely many solutions,
forming two parallel complex lines `s • X_base + t • Z` (`s ∈ {1, -1}`, `t : ℂ`), as proved in
`Papers.arxiv_2210_04594.toeplitzLinear_six_sq_eq_105_solutions_erratum`. The claim that no
solution satisfies `X * A = D * X` remains valid
(`Papers.arxiv_2210_04594.toeplitzLinear_six_sq_eq_105_no_intertwine`).
-/

public section

namespace Papers.arxiv_2210_04594

open Matrix

section Helpers

private lemma complex_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  simp [Complex.sqrt]

private lemma complex_sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro h
  apply hz
  calc
    z = Complex.sqrt z ^ 2 := (complex_sqrt_sq z).symm
    _ = 0 := by rw [h]; norm_num

private lemma fin_two_sqrt_nilpotent_classify {Y N : Matrix (Fin 2) (Fin 2) ℂ} {d c : ℂ}
    (hd : d ≠ 0) (hc : c ≠ 0) (hN00 : N 0 0 = c) (hN11 : N 1 1 = -c)
    (hNsq : N * N = 0) (hYsq : Y * Y = d • (1 : Matrix (Fin 2) (Fin 2) ℂ) + N) :
    ∃ a : ℂ, a ^ 2 = d ∧ Y = a • (1 + (1 / (2 * d) : ℂ) • N) := by
  have hcomm : Y * N = N * Y := by
    calc
      Y * N = Y * (Y * Y - d • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rw [hYsq, add_sub_cancel_left]
      _ = Y * (Y * Y) - d • Y := by
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      _ = (Y * Y) * Y - d • Y := by rw [Matrix.mul_assoc]
      _ = (Y * Y - d • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Y := by
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = N * Y := by rw [hYsq, add_sub_cancel_left]
  let a : ℂ := (Y 0 0 + Y 1 1) / 2
  let b : ℂ := (Y 0 0 - Y 1 1) / (2 * c)
  have h01_comm := congrFun (congrFun hcomm 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hN00, hN11] at h01_comm
  have h10_comm := congrFun (congrFun hcomm 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hN00, hN11] at h10_comm
  have hY01 : Y 0 1 = b * N 0 1 := by
    have hc2 : 2 * c ≠ 0 := mul_ne_zero (by norm_num) hc
    have hmul : (2 * c) * Y 0 1 = (2 * c) * (b * N 0 1) := by
      dsimp [b]
      field_simp [hc2]
      linear_combination -h01_comm
    exact mul_left_cancel₀ hc2 hmul
  have hY10 : Y 1 0 = b * N 1 0 := by
    have hc2 : 2 * c ≠ 0 := mul_ne_zero (by norm_num) hc
    have hmul : (2 * c) * Y 1 0 = (2 * c) * (b * N 1 0) := by
      dsimp [b]
      field_simp [hc2]
      linear_combination h10_comm
    exact mul_left_cancel₀ hc2 hmul
  have hYeq : Y = a • (1 : Matrix (Fin 2) (Fin 2) ℂ) + b • N := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    · simp only [Matrix.one_apply_eq, mul_one, hN00, a, b]
      field_simp [hc]
      ring
    · simp [hY01]
    · simp [hY10]
    · simp only [Matrix.one_apply_eq, mul_one, hN11, a, b]
      field_simp [hc]
      ring
  have hYsq' : Y * Y = (a ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * a * b) • N := by
    calc
      Y * Y = (a • (1 : Matrix (Fin 2) (Fin 2) ℂ) + b • N) *
          (a • (1 : Matrix (Fin 2) (Fin 2) ℂ) + b • N) := by rw [hYeq]
      _ = (a * a) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (a * b) • N + (b * a) • N +
          (b * b) • (N * N) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul]
        abel
      _ = (a ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * a * b) • N := by
        rw [hNsq, smul_zero, add_zero, ← pow_two, add_assoc, ← add_smul]
        congr 2
        ring
  have hcomb : (a ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (2 * a * b) • N =
      d • (1 : Matrix (Fin 2) (Fin 2) ℂ) + N := hYsq'.symm.trans hYsq
  have h00 := congrFun (congrFun hcomb 0) 0
  have h11 := congrFun (congrFun hcomb 1) 1
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    hN00, hN11] at h00 h11
  have ha2 : a ^ 2 = d := by linear_combination (h00 + h11) / 2
  have hab : 2 * a * b = 1 := by
    have hsub : c * (4 * a * b - 2) = 0 := by linear_combination h00 - h11
    have h4 : 4 * a * b - 2 = 0 := (mul_eq_zero.mp hsub).resolve_left hc
    linear_combination h4 / 2
  have ha0 : a ≠ 0 := by
    intro ha
    apply hd
    rw [← ha2, ha, zero_pow (by decide)]
  have hb : b = a / (2 * d) := by
    have hmul : (2 * a) * b = (2 * a) * (a / (2 * d)) := by
      rw [hab]
      field_simp [hd]
      exact ha2.symm
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) ha0) hmul
  refine ⟨a, ha2, ?_⟩
  rw [hYeq, hb]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

end Helpers

/-! ### 1. Linear-entry Toeplitz matrices -/

section ToeplitzLinear

/-- The `n × n` complex linear-entry Toeplitz matrix with `(i, j)` entry `α + i - j`. -/
@[expose] def toeplitzLinear (n : ℕ) (α : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun (i j : Fin n) ↦ α + (i : ℂ) - (j : ℂ)

/-- Definitional expansion of `Papers.arxiv_2210_04594.toeplitzLinear`. -/
theorem toeplitzLinear_def (n : ℕ) (α : ℂ) :
    toeplitzLinear n α = Matrix.of fun (i j : Fin n) ↦ α + (i : ℂ) - (j : ℂ) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2210_04594.toeplitzLinear`. -/
@[simp, grind =]
theorem toeplitzLinear_apply (n : ℕ) (α : ℂ) (i j : Fin n) :
    toeplitzLinear n α i j = α + (i : ℂ) - (j : ℂ) :=
  rfl

/-- Even-size block decomposition of `Papers.arxiv_2210_04594.toeplitzLinear (2 * m) α`. -/
theorem toeplitzLinear_evenBlockMatrix (m : ℕ) (α : ℂ) :
    toeplitzLinear (2 * m) α =
      evenBlockMatrix (toeplitzLinear m α) (toeplitzLinear m (α - m))
        (toeplitzLinear m (α + m)) (toeplitzLinear m α) := by
  ext i j
  obtain ⟨si, rfl⟩ := (evenBlockEquiv m).surjective i
  obtain ⟨sj, rfl⟩ := (evenBlockEquiv m).surjective j
  rcases si with i | i <;> rcases sj with j | j <;>
    simp [toeplitzLinear_apply] <;> ring

end ToeplitzLinear

/-! ### 2. `4 × 4` Toeplitz example -/

section ToeplitzFour

/-- Explicit `2 × 2` intertwining matrix for `toeplitzLinear 4 α` when `α ^ 2 ≠ 5`. -/
@[expose] noncomputable def toeplitzFourX (α : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Complex.sqrt (α ^ 2 - 5))⁻¹ •
    Matrix.of fun i j ↦ if i = j then (2 : ℂ) else if i = 0 then α - 1 else α + 1

/-- Definitional expansion of `Papers.arxiv_2210_04594.toeplitzFourX`. -/
theorem toeplitzFourX_def (α : ℂ) :
    toeplitzFourX α =
      (Complex.sqrt (α ^ 2 - 5))⁻¹ •
        Matrix.of fun i j ↦ if i = j then (2 : ℂ) else if i = 0 then α - 1 else α + 1 :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2210_04594.toeplitzFourX`. -/
@[simp, grind =]
theorem toeplitzFourX_apply (α : ℂ) (i j : Fin 2) :
    toeplitzFourX α i j =
      (Complex.sqrt (α ^ 2 - 5))⁻¹ *
        (if i = j then (2 : ℂ) else if i = 0 then α - 1 else α + 1) :=
  rfl

/-- When `α ^ 2 ≠ 5`, `Papers.arxiv_2210_04594.toeplitzFourX α` is invertible and satisfies the
even block similarity equations `X * A = D * X` and `C = X * B * X` for `toeplitzLinear 4 α`. -/
theorem toeplitzFourX_spec (α : ℂ) (hα : α ^ 2 ≠ 5) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := toeplitzLinear 2 α
    let B : Matrix (Fin 2) (Fin 2) ℂ := toeplitzLinear 2 (α - 2)
    let C : Matrix (Fin 2) (Fin 2) ℂ := toeplitzLinear 2 (α + 2)
    let D : Matrix (Fin 2) (Fin 2) ℂ := toeplitzLinear 2 α
    let X : Matrix (Fin 2) (Fin 2) ℂ := toeplitzFourX α
    IsUnit X ∧ X * A = D * X ∧ C = X * B * X := by
  intro A B C D X
  let X₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then (2 : ℂ) else if i = 0 then α - 1 else α + 1
  let s : ℂ := Complex.sqrt (α ^ 2 - 5)
  have hsub : α ^ 2 - 5 ≠ 0 := sub_ne_zero.mpr hα
  have hs : s ≠ 0 := complex_sqrt_ne_zero hsub
  have hsq : s ^ 2 = α ^ 2 - 5 := complex_sqrt_sq (α ^ 2 - 5)
  have hXeq : X = s⁻¹ • X₀ := rfl
  have hX₀det : X₀.det = -(α ^ 2 - 5) := by
    rw [det_fin_two]
    simp [X₀]
    ring
  have hdet : X.det ≠ 0 := by
    rw [hXeq, det_smul, Fintype.card_fin, hX₀det]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hs)) (neg_ne_zero.mpr hsub)
  have hunit : IsUnit X := (isUnit_iff_isUnit_det X).mpr (Ne.isUnit hdet)
  have hX₀A : X₀ * A = D * X₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X₀, A, D, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hAD : X * A = D * X := by
    rw [hXeq, Matrix.smul_mul, Matrix.mul_smul, hX₀A]
  have hX₀BX₀ : X₀ * B * X₀ = (α ^ 2 - 5) • C := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X₀, B, C, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hCB : C = X * B * X := by
    rw [hXeq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hX₀BX₀]
    have hcoeff : s⁻¹ * (s⁻¹ * (α ^ 2 - 5)) = 1 := by
      rw [← mul_assoc, ← mul_inv, ← pow_two, hsq, inv_mul_cancel₀ hsub]
    rw [hcoeff, one_smul]
  exact ⟨hunit, hAD, hCB⟩

/-- When `α ^ 2 ≠ 5`, the `4 × 4` linear-entry Toeplitz matrix `toeplitzLinear 4 α` is conjugate
to a centrosymmetric matrix. -/
theorem toeplitzLinear_four_similar_of_sq_ne_five (α : ℂ) (hα : α ^ 2 ≠ 5) :
    ∃ C₀ : Matrix (Fin 4) (Fin 4) ℂ, C₀.IsCentrosymmetric ∧ IsConj (toeplitzLinear 4 α) C₀ := by
  obtain ⟨hunit, hAD, hCB⟩ := toeplitzFourX_spec α hα
  rw [show (4 : ℕ) = 2 * 2 by rfl, toeplitzLinear_evenBlockMatrix 2 α]
  exact exists_isConj_isCentrosymmetric_evenBlockMatrix _ _ _ _ (toeplitzFourX α) hunit
    (by simpa using hAD) (by simpa using hCB)

/-- When `α ^ 2 = 5`, the equation `C = X * B * X` for the `2 × 2` blocks of `toeplitzLinear 4 α`
has exactly two solutions `±X_pos`, where `X_pos = (1 + (1 / 2 : ℂ) • (C * B - 1)) * B⁻¹`, and
neither satisfies `X * A = D * X`. -/
theorem toeplitzLinear_four_sq_eq_five_solutions (α : ℂ) (hα : α ^ 2 = 5) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := toeplitzLinear 2 α
    let B : Matrix (Fin 2) (Fin 2) ℂ := toeplitzLinear 2 (α - 2)
    let C : Matrix (Fin 2) (Fin 2) ℂ := toeplitzLinear 2 (α + 2)
    let D : Matrix (Fin 2) (Fin 2) ℂ := toeplitzLinear 2 α
    let X_pos : Matrix (Fin 2) (Fin 2) ℂ := (1 + (1 / 2 : ℂ) • (C * B - 1)) * B⁻¹
    X_pos ≠ -X_pos ∧
      (∀ X : Matrix (Fin 2) (Fin 2) ℂ, C = X * B * X ↔ X = X_pos ∨ X = -X_pos) ∧
      (∀ X : Matrix (Fin 2) (Fin 2) ℂ, C = X * B * X → X * A ≠ D * X) := by
  intro A B C D X_pos
  have hBdet : B.det = 1 := by
    rw [det_fin_two]
    simp [B]
    ring
  have hBdet_unit : IsUnit B.det := by rw [hBdet]; exact isUnit_one
  have hBmul : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBdet_unit
  have hBinv_eq : B⁻¹ =
      Matrix.of fun i j ↦ if i = j then α - 2 else if i = 0 then 3 - α else 1 - α := by
    apply inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  let N : Matrix (Fin 2) (Fin 2) ℂ := C * B - 1
  have hN_eq : N = Matrix.of fun i j ↦
      if i = j then (if i = 0 then (4 : ℂ) else -4)
      else if i = 0 then 2 - 2 * α else 2 + 2 * α := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N, B, C, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linear_combination 2 * hα
  have hN00 : N 0 0 = 4 := by simp [hN_eq]
  have hN11 : N 1 1 = -4 := by simp [hN_eq]
  have hNsq : N * N = 0 := by
    rw [hN_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -4 * hα
    · ring
    · ring
    · linear_combination -4 * hα
  have hXpos_eq : X_pos = Matrix.of fun i j ↦ if i = j then α else (2 : ℂ) := by
    have hX : X_pos = (1 + (1 / 2 : ℂ) • N) * B⁻¹ := rfl
    rw [hX, hN_eq, hBinv_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hα
    · linear_combination -hα
    · linear_combination hα
    · linear_combination -hα
  have hCB_pos : C = X_pos * B * X_pos := by
    rw [hXpos_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, C, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -(α + 2) * hα
    · linear_combination -(α + 1) * hα
    · linear_combination -(α + 3) * hα
    · linear_combination -(α + 2) * hα
  have hne : X_pos ≠ -X_pos := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [hXpos_eq] at h01
    norm_num at h01
  have hiff : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, C = X * B * X ↔ X = X_pos ∨ X = -X_pos := by
    intro X
    constructor
    · intro hCX
      let Y : Matrix (Fin 2) (Fin 2) ℂ := X * B
      have hYsq : Y * Y = (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + N := by
        calc
          Y * Y = (X * B * X) * B := by simp only [Y, Matrix.mul_assoc]
          _ = C * B := by rw [← hCX]
          _ = (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + N := by simp [N]
      obtain ⟨a, ha2, hYeq⟩ := fin_two_sqrt_nilpotent_classify (by norm_num : (1 : ℂ) ≠ 0)
        (by norm_num : (4 : ℂ) ≠ 0) hN00 hN11 hNsq hYsq
      have ha : a = 1 ∨ a = -1 := by
        have hfac : (a - 1) * (a + 1) = 0 := by linear_combination ha2
        rcases mul_eq_zero.mp hfac with h1 | h1
        · exact Or.inl (by linear_combination h1)
        · exact Or.inr (by linear_combination h1)
      have hX_from_Y : X = Y * B⁻¹ := by
        calc
          X = X * (B * B⁻¹) := by rw [hBmul, Matrix.mul_one]
          _ = Y * B⁻¹ := by simp only [Y, Matrix.mul_assoc]
      rcases ha with rfl | rfl
      · left
        rw [hX_from_Y, hYeq, one_smul]
        simp [X_pos, N]
      · right
        rw [hX_from_Y, hYeq, neg_one_smul, Matrix.neg_mul]
        simp [X_pos, N]
    · rintro (rfl | rfl)
      · exact hCB_pos
      · simpa [Matrix.neg_mul, Matrix.mul_neg] using hCB_pos
  have hno_inter : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, C = X * B * X → X * A ≠ D * X := by
    intro X hCX hXA
    have hpos_no : X_pos * A ≠ D * X_pos := by
      intro heq
      have h00 : (X_pos * A) 0 0 = (D * X_pos) 0 0 := congrFun (congrFun heq 0) 0
      have h4 : (4 : ℂ) = 0 := by
        calc
          (4 : ℂ) = (X_pos * A) 0 0 - (D * X_pos) 0 0 := by
            simp [hXpos_eq, A, D, Matrix.mul_apply, Fin.sum_univ_two]
            ring
          _ = 0 := sub_eq_zero.mpr h00
      norm_num at h4
    rcases (hiff X).mp hCX with rfl | rfl
    · exact hpos_no hXA
    · apply hpos_no
      simpa [Matrix.neg_mul, Matrix.mul_neg] using hXA
  exact ⟨hne, hiff, hno_inter⟩

end ToeplitzFour

/-! ### 3. `6 × 6` Toeplitz example -/

section ToeplitzSix

/-- Explicit `3 × 3` intertwining matrix for `toeplitzLinear 6 α` when `9 * α ^ 2 ≠ 105` and
`α ≠ 15`. -/
@[expose] noncomputable def toeplitzSixX (α : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (Complex.sqrt (9 * α ^ 2 - 105))⁻¹ •
    Matrix.of fun i j : Fin 3 ↦
      if i = 0 then (if j = 0 then 0 else if j = 1 then 16 else 3 * α - 13)
      else if i = 1 then (if j = 0 then 20 else if j = 1 then 3 * (α - 9) else 16)
      else (if j = 0 then 3 * α - 5 else if j = 1 then 20 else 0)

/-- Definitional expansion of `Papers.arxiv_2210_04594.toeplitzSixX`. -/
theorem toeplitzSixX_def (α : ℂ) :
    toeplitzSixX α =
      (Complex.sqrt (9 * α ^ 2 - 105))⁻¹ •
        Matrix.of fun i j : Fin 3 ↦
          if i = 0 then (if j = 0 then 0 else if j = 1 then 16 else 3 * α - 13)
          else if i = 1 then (if j = 0 then 20 else if j = 1 then 3 * (α - 9) else 16)
          else (if j = 0 then 3 * α - 5 else if j = 1 then 20 else 0) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2210_04594.toeplitzSixX`. -/
@[simp, grind =]
theorem toeplitzSixX_apply (α : ℂ) (i j : Fin 3) :
    toeplitzSixX α i j =
      (Complex.sqrt (9 * α ^ 2 - 105))⁻¹ *
        (if i = 0 then (if j = 0 then 0 else if j = 1 then 16 else 3 * α - 13)
         else if i = 1 then (if j = 0 then 20 else if j = 1 then 3 * (α - 9) else 16)
         else (if j = 0 then 3 * α - 5 else if j = 1 then 20 else 0)) :=
  rfl

/-- When `9 * α ^ 2 ≠ 105` and `α ≠ 15`, `Papers.arxiv_2210_04594.toeplitzSixX α` is invertible
and satisfies the even block similarity equations `X * A = D * X` and `C = X * B * X` for
`toeplitzLinear 6 α`. -/
theorem toeplitzSixX_spec (α : ℂ) (hα : 9 * α ^ 2 ≠ 105) (h15 : α ≠ 15) :
    let A : Matrix (Fin 3) (Fin 3) ℂ := toeplitzLinear 3 α
    let B : Matrix (Fin 3) (Fin 3) ℂ := toeplitzLinear 3 (α - 3)
    let C : Matrix (Fin 3) (Fin 3) ℂ := toeplitzLinear 3 (α + 3)
    let D : Matrix (Fin 3) (Fin 3) ℂ := toeplitzLinear 3 α
    let X : Matrix (Fin 3) (Fin 3) ℂ := toeplitzSixX α
    IsUnit X ∧ X * A = D * X ∧ C = X * B * X := by
  intro A B C D X
  let X₀ : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j : Fin 3 ↦
      if i = 0 then (if j = 0 then 0 else if j = 1 then 16 else 3 * α - 13)
      else if i = 1 then (if j = 0 then 20 else if j = 1 then 3 * (α - 9) else 16)
      else (if j = 0 then 3 * α - 5 else if j = 1 then 20 else 0)
  let s : ℂ := Complex.sqrt (9 * α ^ 2 - 105)
  have hsub : 9 * α ^ 2 - 105 ≠ 0 := sub_ne_zero.mpr hα
  have hs : s ≠ 0 := complex_sqrt_ne_zero hsub
  have hsq : s ^ 2 = 9 * α ^ 2 - 105 := complex_sqrt_sq (9 * α ^ 2 - 105)
  have hXeq : X = s⁻¹ • X₀ := rfl
  have hX₀det : X₀.det = -3 * (α - 15) * (9 * α ^ 2 - 105) := by
    rw [det_fin_three]
    simp [X₀]
    ring
  have hdet : X.det ≠ 0 := by
    rw [hXeq, det_smul, Fintype.card_fin, hX₀det]
    exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hs))
      (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h15)) hsub)
  have hunit : IsUnit X := (isUnit_iff_isUnit_det X).mpr (Ne.isUnit hdet)
  have hX₀A : X₀ * A = D * X₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X₀, A, D, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hAD : X * A = D * X := by
    rw [hXeq, Matrix.smul_mul, Matrix.mul_smul, hX₀A]
  have hX₀BX₀ : X₀ * B * X₀ = (9 * α ^ 2 - 105) • C := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X₀, B, C, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hCB : C = X * B * X := by
    rw [hXeq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hX₀BX₀]
    have hcoeff : s⁻¹ * (s⁻¹ * (9 * α ^ 2 - 105)) = 1 := by
      rw [← mul_assoc, ← mul_inv, ← pow_two, hsq, inv_mul_cancel₀ hsub]
    rw [hcoeff, one_smul]
  exact ⟨hunit, hAD, hCB⟩

/-- When `9 * α ^ 2 ≠ 105` and `α ≠ 15`, `toeplitzLinear 6 α` is conjugate to a centrosymmetric
matrix. -/
theorem toeplitzLinear_six_similar_of_sq_ne (α : ℂ) (hα : 9 * α ^ 2 ≠ 105) (h15 : α ≠ 15) :
    ∃ C₀ : Matrix (Fin 6) (Fin 6) ℂ, C₀.IsCentrosymmetric ∧ IsConj (toeplitzLinear 6 α) C₀ := by
  obtain ⟨hunit, hAD, hCB⟩ := toeplitzSixX_spec α hα h15
  rw [show (6 : ℕ) = 2 * 3 by rfl, toeplitzLinear_evenBlockMatrix 3 α]
  exact exists_isConj_isCentrosymmetric_evenBlockMatrix _ _ _ _ (toeplitzSixX α) hunit
    (by simpa using hAD) (by simpa using hCB)

/-- Explicit `3 × 3` intertwining matrix for `toeplitzLinear 6 15`. -/
@[expose] noncomputable def toeplitzSixFifteenX : Matrix (Fin 3) (Fin 3) ℂ :=
  (16 * Complex.sqrt 30)⁻¹ •
    Matrix.of fun i j : Fin 3 ↦
      if i = 0 then (if j = 0 then -9 else if j = 1 then 50 else 55)
      else if i = 1 then (if j = 0 then 58 else if j = 1 then 0 else 50)
      else (if j = 0 then 71 else if j = 1 then 58 else -9)

/-- Definitional expansion of `Papers.arxiv_2210_04594.toeplitzSixFifteenX`. -/
theorem toeplitzSixFifteenX_def :
    toeplitzSixFifteenX =
      (16 * Complex.sqrt 30)⁻¹ •
        Matrix.of fun i j : Fin 3 ↦
          if i = 0 then (if j = 0 then -9 else if j = 1 then 50 else 55)
          else if i = 1 then (if j = 0 then 58 else if j = 1 then 0 else 50)
          else (if j = 0 then 71 else if j = 1 then 58 else -9) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2210_04594.toeplitzSixFifteenX`. -/
@[simp, grind =]
theorem toeplitzSixFifteenX_apply (i j : Fin 3) :
    toeplitzSixFifteenX i j =
      (16 * Complex.sqrt 30)⁻¹ *
        (if i = 0 then (if j = 0 then -9 else if j = 1 then 50 else 55)
         else if i = 1 then (if j = 0 then 58 else if j = 1 then 0 else 50)
         else (if j = 0 then 71 else if j = 1 then 58 else -9)) :=
  rfl

/-- `Papers.arxiv_2210_04594.toeplitzSixFifteenX` is invertible and satisfies the even block
similarity equations `X * A = D * X` and `C = X * B * X` for `toeplitzLinear 6 15`. -/
theorem toeplitzSixFifteenX_spec :
    let A : Matrix (Fin 3) (Fin 3) ℂ := toeplitzLinear 3 15
    let B : Matrix (Fin 3) (Fin 3) ℂ := toeplitzLinear 3 (15 - 3)
    let C : Matrix (Fin 3) (Fin 3) ℂ := toeplitzLinear 3 (15 + 3)
    let D : Matrix (Fin 3) (Fin 3) ℂ := toeplitzLinear 3 15
    let X : Matrix (Fin 3) (Fin 3) ℂ := toeplitzSixFifteenX
    IsUnit X ∧ X * A = D * X ∧ C = X * B * X := by
  intro A B C D X
  let X₁ : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j : Fin 3 ↦
      if i = 0 then (if j = 0 then -9 else if j = 1 then 50 else 55)
      else if i = 1 then (if j = 0 then 58 else if j = 1 then 0 else 50)
      else (if j = 0 then 71 else if j = 1 then 58 else -9)
  let s : ℂ := 16 * Complex.sqrt 30
  have hs30 : Complex.sqrt 30 ≠ 0 := complex_sqrt_ne_zero (by norm_num)
  have hs : s ≠ 0 := mul_ne_zero (by norm_num) hs30
  have hsq : s ^ 2 = 7680 := by
    calc
      s ^ 2 = 256 * Complex.sqrt 30 ^ 2 := by dsimp [s]; ring
      _ = 256 * 30 := by rw [complex_sqrt_sq]
      _ = 7680 := by norm_num
  have hXeq : X = s⁻¹ • X₁ := rfl
  have hX₁det : X₁.det = 414720 := by
    rw [det_fin_three]
    simp [X₁]
    norm_num
  have hdet : X.det ≠ 0 := by
    rw [hXeq, det_smul, Fintype.card_fin, hX₁det]
    exact mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hs)) (by norm_num)
  have hunit : IsUnit X := (isUnit_iff_isUnit_det X).mpr (Ne.isUnit hdet)
  have hX₁A : X₁ * A = D * X₁ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X₁, A, D, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hAD : X * A = D * X := by
    rw [hXeq, Matrix.smul_mul, Matrix.mul_smul, hX₁A]
  have hX₁BX₁ : X₁ * B * X₁ = (7680 : ℂ) • C := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X₁, B, C, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hCB : C = X * B * X := by
    rw [hXeq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hX₁BX₁]
    have hcoeff : s⁻¹ * (s⁻¹ * 7680) = 1 := by
      rw [← mul_assoc, ← mul_inv, ← pow_two, hsq]
      norm_num
    rw [hcoeff, one_smul]
  exact ⟨hunit, hAD, hCB⟩

/-- When `α = 15`, `toeplitzLinear 6 15` is conjugate to a centrosymmetric matrix. -/
theorem toeplitzLinear_six_similar_fifteen :
    ∃ C₀ : Matrix (Fin 6) (Fin 6) ℂ, C₀.IsCentrosymmetric ∧ IsConj (toeplitzLinear 6 15) C₀ := by
  obtain ⟨hunit, hAD, hCB⟩ := toeplitzSixFifteenX_spec
  rw [show (6 : ℕ) = 2 * 3 by rfl, toeplitzLinear_evenBlockMatrix 3 15]
  exact exists_isConj_isCentrosymmetric_evenBlockMatrix _ _ _ _ toeplitzSixFifteenX hunit
    (by simpa using hAD) (by simpa using hCB)

/-- Whenever `9 * α ^ 2 ≠ 105`, the `6 × 6` linear-entry Toeplitz matrix `toeplitzLinear 6 α` is
conjugate to a centrosymmetric matrix. -/
theorem toeplitzLinear_six_similar_of_nine_sq_ne (α : ℂ) (hα : 9 * α ^ 2 ≠ 105) :
    ∃ C₀ : Matrix (Fin 6) (Fin 6) ℂ, C₀.IsCentrosymmetric ∧ IsConj (toeplitzLinear 6 α) C₀ := by
  by_cases h15 : α = 15
  · subst h15
    exact toeplitzLinear_six_similar_fifteen
  · exact toeplitzLinear_six_similar_of_sq_ne α hα h15

section SixErratumHelpers

private noncomputable def basisSixP : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 then 1
    else if i = 1 then (if j = 0 then 1 else if j = 1 then 0 else -2)
    else (if j = 0 then 1 else if j = 1 then -1 else 1)

private noncomputable def basisSixPInv : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 then 1 / 3
    else if i = 1 then (if j = 0 then 1 / 2 else if j = 1 then 0 else -1 / 2)
    else (if j = 0 then 1 / 6 else if j = 1 then -1 / 3 else 1 / 6)

private lemma basisSixP_mul_inv : basisSixP * basisSixPInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisSixPInv, basisSixP, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private noncomputable def toeplitzTwoBasis (x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 3 * x else 2) else (if j = 0 then -3 else 0)

private noncomputable def embedTwo (M₀ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    if hi : i.1 < 2 then (if hj : j.1 < 2 then M₀ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0) else 0

private noncomputable def topLeftTwo (M : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M.submatrix Fin.castSucc Fin.castSucc

private lemma topLeftTwo_embedTwo (M₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    topLeftTwo (embedTwo M₀) = M₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [topLeftTwo, embedTwo]

private lemma basisSix_conj_toeplitzLinear (x : ℂ) :
    basisSixPInv * toeplitzLinear 3 x * basisSixP = embedTwo (toeplitzTwoBasis x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [basisSixPInv, basisSixP, toeplitzLinear_apply, embedTwo, toeplitzTwoBasis,
      Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma topLeftTwo_mul_embedTwo (Xt : Matrix (Fin 3) (Fin 3) ℂ)
    (M₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    topLeftTwo (Xt * embedTwo M₀) = topLeftTwo Xt * M₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [topLeftTwo, embedTwo, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

private lemma topLeftTwo_embedTwo_mul (M₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (Xt : Matrix (Fin 3) (Fin 3) ℂ) :
    topLeftTwo (embedTwo M₀ * Xt) = M₀ * topLeftTwo Xt := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [topLeftTwo, embedTwo, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

private lemma topLeftTwo_mul_embedTwo_mul (Xt : Matrix (Fin 3) (Fin 3) ℂ)
    (M₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    topLeftTwo (Xt * embedTwo M₀ * Xt) = topLeftTwo Xt * M₀ * topLeftTwo Xt := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [topLeftTwo, embedTwo, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

private lemma mul_embedTwo_mul_row_two (Xt : Matrix (Fin 3) (Fin 3) ℂ)
    (M₀ : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    (Xt * embedTwo M₀ * Xt) 2 j.castSucc =
      ∑ k : Fin 2, Xt 2 k.castSucc * (M₀ * topLeftTwo Xt) k j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, topLeftTwo,
    Matrix.submatrix_apply]
  fin_cases j <;> simp [embedTwo] <;> ring

private lemma mul_embedTwo_mul_col_two (Xt : Matrix (Fin 3) (Fin 3) ℂ)
    (M₀ : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    (Xt * embedTwo M₀ * Xt) i.castSucc 2 =
      ∑ l : Fin 2, (topLeftTwo Xt * M₀) i l * Xt l.castSucc 2 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, topLeftTwo,
    Matrix.submatrix_apply]
  fin_cases i <;> simp [embedTwo]

private lemma fin_two_vecMul_eq_zero {w : Fin 2 → ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsUnit M) (hw : ∀ j : Fin 2, ∑ k : Fin 2, w k * M k j = 0) (i : Fin 2) :
    w i = 0 := by
  have hMdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMdet
  have hsum : ∑ j : Fin 2, (∑ k : Fin 2, w k * M k j) * M⁻¹ j i = 0 := by simp [hw]
  calc
    w i = ∑ k : Fin 2, w k * (1 : Matrix (Fin 2) (Fin 2) ℂ) k i := by
      rw [Fin.sum_univ_two]
      rcases eq_or_ne i 0 with rfl | hi
      · simp
      · have hi1 : i = 1 := by omega
        subst hi1
        simp
    _ = ∑ k : Fin 2, w k * (M * M⁻¹) k i := by rw [hMinv]
    _ = ∑ j : Fin 2, (∑ k : Fin 2, w k * M k j) * M⁻¹ j i := by
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = 0 := hsum

private lemma fin_two_mulVec_eq_zero {u : Fin 2 → ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : IsUnit M) (hu : ∀ i : Fin 2, ∑ l : Fin 2, M i l * u l = 0) (j : Fin 2) :
    u j = 0 := by
  have hMdet : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  have hMinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hMdet
  have hsum : ∑ i : Fin 2, M⁻¹ j i * (∑ l : Fin 2, M i l * u l) = 0 := by simp [hu]
  calc
    u j = ∑ l : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℂ) j l * u l := by
      rw [Fin.sum_univ_two]
      rcases eq_or_ne j 0 with rfl | hj
      · simp
      · have hj1 : j = 1 := by omega
        subst hj1
        simp
    _ = ∑ l : Fin 2, (M⁻¹ * M) j l * u l := by rw [hMinv]
    _ = ∑ i : Fin 2, M⁻¹ j i * (∑ l : Fin 2, M i l * u l) := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = 0 := hsum

private lemma six_sq_eq_105_reduced_classify {α : ℂ} (hα : 9 * α ^ 2 = 105)
    {X₀ : Matrix (Fin 2) (Fin 2) ℂ}
    (hC₀ : toeplitzTwoBasis (α + 3) = X₀ * toeplitzTwoBasis (α - 3) * X₀) :
    let X₀_base : Matrix (Fin 2) (Fin 2) ℂ :=
      Complex.sqrt 6 •
        Matrix.of fun i j : Fin 2 ↦
          if i = j then (if i = 0 then (α + 3) / 4 else (α - 3) / 4) else 0
    IsUnit X₀ ∧ ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ X₀ = s • X₀_base := by
  intro X₀_base
  let B₀ : Matrix (Fin 2) (Fin 2) ℂ := toeplitzTwoBasis (α - 3)
  let C₀ : Matrix (Fin 2) (Fin 2) ℂ := toeplitzTwoBasis (α + 3)
  have hB₀det : B₀.det = 6 := by
    rw [det_fin_two]
    simp [B₀, toeplitzTwoBasis]
    norm_num
  have hC₀det : C₀.det = 6 := by
    rw [det_fin_two]
    simp [C₀, toeplitzTwoBasis]
    norm_num
  have hB₀det_unit : IsUnit B₀.det := by
    rw [hB₀det]
    exact Ne.isUnit (by norm_num)
  have hB₀mul : B₀ * B₀⁻¹ = 1 := Matrix.mul_nonsing_inv B₀ hB₀det_unit
  have hB₀inv_eq : B₀⁻¹ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else -1 / 3)
        else (if j = 0 then 1 / 2 else (α - 3) / 2) := by
    apply inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B₀, toeplitzTwoBasis, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hX₀det : X₀.det ^ 2 = 1 := by
    have hd : C₀.det = (X₀ * B₀ * X₀).det := congrArg Matrix.det hC₀
    rw [Matrix.det_mul, Matrix.det_mul, hC₀det, hB₀det] at hd
    linear_combination -hd / 6
  have hX₀unit : IsUnit X₀ := by
    rw [isUnit_iff_isUnit_det]
    apply Ne.isUnit
    intro h0
    rw [h0, zero_pow (by decide)] at hX₀det
    norm_num at hX₀det
  let N₀ : Matrix (Fin 2) (Fin 2) ℂ := C₀ * B₀ - (6 : ℂ) • 1
  have hN₀00 : N₀ 0 0 = 12 := by
    simp [N₀, B₀, C₀, toeplitzTwoBasis, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hα
  have hN₀11 : N₀ 1 1 = -12 := by
    simp [N₀, B₀, C₀, toeplitzTwoBasis, Matrix.mul_apply]
    norm_num
  have hN₀sq : N₀ * N₀ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N₀, B₀, C₀, toeplitzTwoBasis, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (9 * α ^ 2 - 87) * hα
    · linear_combination (6 * α + 18) * hα
    · linear_combination (-9 * α + 27) * hα
    · linear_combination -6 * hα
  let Y₀ : Matrix (Fin 2) (Fin 2) ℂ := X₀ * B₀
  have hY₀sq : Y₀ * Y₀ = (6 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + N₀ := by
    calc
      Y₀ * Y₀ = (X₀ * B₀ * X₀) * B₀ := by simp only [Y₀, Matrix.mul_assoc]
      _ = C₀ * B₀ := by rw [← hC₀]
      _ = (6 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + N₀ := by simp [N₀]
  obtain ⟨a, ha2, hY₀eq⟩ := fin_two_sqrt_nilpotent_classify (by norm_num : (6 : ℂ) ≠ 0)
    (by norm_num : (12 : ℂ) ≠ 0) hN₀00 hN₀11 hN₀sq hY₀sq
  have ha : a = Complex.sqrt 6 ∨ a = -Complex.sqrt 6 := by
    have hfac : (a - Complex.sqrt 6) * (a + Complex.sqrt 6) = 0 := by
      linear_combination ha2 - complex_sqrt_sq 6
    rcases mul_eq_zero.mp hfac with h1 | h1
    · exact Or.inl (by linear_combination h1)
    · exact Or.inr (by linear_combination h1)
  have hstep : (1 + (1 / (2 * 6) : ℂ) • N₀) * B₀⁻¹ =
      Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (α + 3) / 4 else (α - 3) / 4) else 0 := by
    rw [hB₀inv_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N₀, B₀, C₀, toeplitzTwoBasis, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hX₀_from_Y₀ : X₀ = Y₀ * B₀⁻¹ := by
    calc
      X₀ = X₀ * (B₀ * B₀⁻¹) := by rw [hB₀mul, Matrix.mul_one]
      _ = Y₀ * B₀⁻¹ := by simp only [Y₀, Matrix.mul_assoc]
  refine ⟨hX₀unit, ?_⟩
  rcases ha with rfl | rfl
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [one_smul, hX₀_from_Y₀, hY₀eq, Matrix.smul_mul, hstep]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [hX₀_from_Y₀, hY₀eq, neg_smul, Matrix.neg_mul, Matrix.smul_mul, hstep, neg_one_smul]

private lemma six_sq_eq_105_sol_decompose {α : ℂ} (hα : 9 * α ^ 2 = 105)
    {X : Matrix (Fin 3) (Fin 3) ℂ}
    (hCX : toeplitzLinear 3 (α + 3) = X * toeplitzLinear 3 (α - 3) * X) :
    let v : Fin 3 → ℂ := ![1, -2, 1]
    let Z : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ v i * v j
    let X_base : Matrix (Fin 3) (Fin 3) ℂ :=
      (Complex.sqrt 6 / 24) • Matrix.of fun i j : Fin 3 ↦
        if i = 1 ∨ j = 1 then 2 * α + 6
        else if i = j then 5 * α - 3
        else 15 - α
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∃ t : ℂ, X = s • X_base + t • Z := by
  intro v Z X_base
  let B : Matrix (Fin 3) (Fin 3) ℂ := toeplitzLinear 3 (α - 3)
  let C : Matrix (Fin 3) (Fin 3) ℂ := toeplitzLinear 3 (α + 3)
  let Xt : Matrix (Fin 3) (Fin 3) ℂ := basisSixPInv * X * basisSixP
  have hCt : embedTwo (toeplitzTwoBasis (α + 3)) =
      Xt * embedTwo (toeplitzTwoBasis (α - 3)) * Xt := by
    rw [← basisSix_conj_toeplitzLinear, ← basisSix_conj_toeplitzLinear]
    calc
      basisSixPInv * C * basisSixP = basisSixPInv * (X * B * X) * basisSixP := by
        rw [show C = X * B * X from hCX]
      _ = Xt * (basisSixPInv * B * basisSixP) * Xt := by
        simp only [Xt, Matrix.mul_assoc, ← Matrix.mul_assoc basisSixP basisSixPInv,
          basisSixP_mul_inv, Matrix.one_mul]
  have hC₀ : toeplitzTwoBasis (α + 3) =
      topLeftTwo Xt * toeplitzTwoBasis (α - 3) * topLeftTwo Xt := by
    have htl := congrArg topLeftTwo hCt
    rwa [topLeftTwo_embedTwo, topLeftTwo_mul_embedTwo_mul] at htl
  obtain ⟨hX₀unit, s, hs, hX₀⟩ := six_sq_eq_105_reduced_classify hα hC₀
  have hB₀det : (toeplitzTwoBasis (α - 3)).det = 6 := by
    rw [det_fin_two]
    simp [toeplitzTwoBasis]
    norm_num
  have hB₀unit : IsUnit (toeplitzTwoBasis (α - 3)) :=
    (isUnit_iff_isUnit_det _).mpr (by rw [hB₀det]; exact Ne.isUnit (by norm_num))
  have hBX_unit : IsUnit (toeplitzTwoBasis (α - 3) * topLeftTwo Xt) := hB₀unit.mul hX₀unit
  have hXB_unit : IsUnit (topLeftTwo Xt * toeplitzTwoBasis (α - 3)) := hX₀unit.mul hB₀unit
  have hw : ∀ i : Fin 2, Xt 2 i.castSucc = 0 := by
    refine fin_two_vecMul_eq_zero hBX_unit fun j ↦ ?_
    have h := congrFun (congrFun hCt 2) j.castSucc
    rw [mul_embedTwo_mul_row_two] at h
    have h0 : embedTwo (toeplitzTwoBasis (α + 3)) 2 j.castSucc = 0 := by simp [embedTwo]
    exact h0.symm.trans h |>.symm
  have hu : ∀ j : Fin 2, Xt j.castSucc 2 = 0 := by
    refine fin_two_mulVec_eq_zero hXB_unit fun i ↦ ?_
    have h := congrFun (congrFun hCt i.castSucc) 2
    rw [mul_embedTwo_mul_col_two] at h
    have h0 : embedTwo (toeplitzTwoBasis (α + 3)) i.castSucc 2 = 0 := by simp [embedTwo]
    exact h0.symm.trans h |>.symm
  let X₀_base : Matrix (Fin 2) (Fin 2) ℂ :=
    Complex.sqrt 6 •
      Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (α + 3) / 4 else (α - 3) / 4) else 0
  have hXbase_conj : basisSixP * embedTwo X₀_base * basisSixPInv = X_base := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [basisSixP, basisSixPInv, embedTwo, X₀_base, X_base, Matrix.mul_apply,
        Fin.sum_univ_three] <;> ring
  let E₂₂ : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦ if i = 2 then (if j = 2 then (1 : ℂ) else 0) else 0
  have hE₂₂_conj : basisSixP * E₂₂ * basisSixPInv = (1 / 6 : ℂ) • Z := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [basisSixP, basisSixPInv, E₂₂, Z, v, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] <;>
      norm_num
  let t : ℂ := Xt 2 2 / 6
  have hXt_decomp : Xt = s • embedTwo X₀_base + (6 * t) • E₂₂ := by
    ext i j
    fin_cases i <;> fin_cases j
    · have h := congrFun (congrFun hX₀ 0) 0
      simpa [topLeftTwo, embedTwo, E₂₂, X₀_base] using h
    · have h := congrFun (congrFun hX₀ 0) 1
      simpa [topLeftTwo, embedTwo, E₂₂, X₀_base] using h
    · simpa [embedTwo, E₂₂] using hu 0
    · have h := congrFun (congrFun hX₀ 1) 0
      simpa [topLeftTwo, embedTwo, E₂₂, X₀_base] using h
    · have h := congrFun (congrFun hX₀ 1) 1
      simpa [topLeftTwo, embedTwo, E₂₂, X₀_base] using h
    · simpa [embedTwo, E₂₂] using hu 1
    · simpa [embedTwo, E₂₂] using hw 0
    · simpa [embedTwo, E₂₂] using hw 1
    · simp [embedTwo, E₂₂, t]
      ring
  refine ⟨s, hs, t, ?_⟩
  calc
    X = basisSixP * Xt * basisSixPInv := by
      simp only [Xt, Matrix.mul_assoc, ← Matrix.mul_assoc basisSixP basisSixPInv,
        basisSixP_mul_inv, Matrix.one_mul, Matrix.mul_one]
    _ = basisSixP * (s • embedTwo X₀_base + (6 * t) • E₂₂) * basisSixPInv := by
      rw [hXt_decomp]
    _ = s • (basisSixP * embedTwo X₀_base * basisSixPInv) +
        (6 * t) • (basisSixP * E₂₂ * basisSixPInv) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = s • X_base + t • Z := by
      rw [hXbase_conj, hE₂₂_conj, smul_smul (6 * t)]
      have h6t : 6 * t * (1 / 6 : ℂ) = t := by ring
      rw [h6t]

end SixErratumHelpers

/-- When `9 * α ^ 2 = 105`, no `3 × 3` solution `X` to `C = X * B * X` for `toeplitzLinear 6 α`
satisfies `X * A = D * X`. -/
theorem toeplitzLinear_six_sq_eq_105_no_intertwine (α : ℂ) (hα : 9 * α ^ 2 = 105) :
    let A : Matrix (Fin 3) (Fin 3) ℂ := toeplitzLinear 3 α
    let B : Matrix (Fin 3) (Fin 3) ℂ := toeplitzLinear 3 (α - 3)
    let C : Matrix (Fin 3) (Fin 3) ℂ := toeplitzLinear 3 (α + 3)
    let D : Matrix (Fin 3) (Fin 3) ℂ := toeplitzLinear 3 α
    ∀ X : Matrix (Fin 3) (Fin 3) ℂ, C = X * B * X → X * A ≠ D * X := by
  intro A B C D X hCB hXA
  let Xt : Matrix (Fin 3) (Fin 3) ℂ := basisSixPInv * X * basisSixP
  have hCt : basisSixPInv * C * basisSixP = Xt * (basisSixPInv * B * basisSixP) * Xt := by
    calc
      basisSixPInv * C * basisSixP = basisSixPInv * (X * B * X) * basisSixP := by rw [hCB]
      _ = (basisSixPInv * X * basisSixP) * (basisSixPInv * B * basisSixP) *
          (basisSixPInv * X * basisSixP) := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc basisSixP basisSixPInv, basisSixP_mul_inv,
          Matrix.one_mul]
  rw [basisSix_conj_toeplitzLinear, basisSix_conj_toeplitzLinear] at hCt
  have hC₀ : toeplitzTwoBasis (α + 3) =
      topLeftTwo Xt * toeplitzTwoBasis (α - 3) * topLeftTwo Xt := by
    have htl := congrArg topLeftTwo hCt
    rwa [topLeftTwo_embedTwo, topLeftTwo_mul_embedTwo_mul] at htl
  obtain ⟨-, s, hs, hX₀⟩ := six_sq_eq_105_reduced_classify hα hC₀
  have hXtA : Xt * (basisSixPInv * A * basisSixP) = (basisSixPInv * A * basisSixP) * Xt := by
    calc
      Xt * (basisSixPInv * A * basisSixP) = basisSixPInv * (X * A) * basisSixP := by
        simp only [Xt, Matrix.mul_assoc, ← Matrix.mul_assoc basisSixP basisSixPInv,
          basisSixP_mul_inv, Matrix.one_mul]
      _ = basisSixPInv * (D * X) * basisSixP := by rw [hXA]
      _ = (basisSixPInv * A * basisSixP) * Xt := by
        simp only [Xt, A, D, Matrix.mul_assoc, ← Matrix.mul_assoc basisSixP basisSixPInv,
          basisSixP_mul_inv, Matrix.one_mul]
  rw [basisSix_conj_toeplitzLinear] at hXtA
  have htlA := congrArg topLeftTwo hXtA
  rw [topLeftTwo_mul_embedTwo, topLeftTwo_embedTwo_mul, hX₀] at htlA
  have h01 := congrFun (congrFun htlA 0) 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, toeplitzTwoBasis,
    Matrix.of_apply] at h01
  norm_num at h01
  have hdiff : s * Complex.sqrt 6 * 3 = 0 := by linear_combination h01
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have h6 : Complex.sqrt 6 ≠ 0 := complex_sqrt_ne_zero (by norm_num)
  exact mul_ne_zero (mul_ne_zero hs0 h6) (by norm_num) hdiff

/-- When `9 * α ^ 2 = 105`, the full solution set of `C = X * B * X` for `toeplitzLinear 6 α`
consists of two parallel complex affine lines `s • X_base + t • Z` (`s ∈ {1, -1}`, `t : ℂ`),
and is therefore infinite. -/
theorem toeplitzLinear_six_sq_eq_105_solutions_erratum (α : ℂ) (hα : 9 * α ^ 2 = 105) :
    let B : Matrix (Fin 3) (Fin 3) ℂ := toeplitzLinear 3 (α - 3)
    let C : Matrix (Fin 3) (Fin 3) ℂ := toeplitzLinear 3 (α + 3)
    let v : Fin 3 → ℂ := ![1, -2, 1]
    let Z : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ v i * v j
    let X_base : Matrix (Fin 3) (Fin 3) ℂ :=
      (Complex.sqrt 6 / 24) • Matrix.of fun i j : Fin 3 ↦
        if i = 1 ∨ j = 1 then 2 * α + 6
        else if i = j then 5 * α - 3
        else 15 - α
    (∀ X : Matrix (Fin 3) (Fin 3) ℂ,
      C = X * B * X ↔ ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∃ t : ℂ, X = s • X_base + t • Z) ∧
    (X_base + (0 : ℂ) • Z ≠ X_base + (1 : ℂ) • Z ∧
      X_base + (0 : ℂ) • Z ≠ X_base + (2 : ℂ) • Z ∧
      X_base + (1 : ℂ) • Z ≠ X_base + (2 : ℂ) • Z) ∧
    Set.Infinite { X : Matrix (Fin 3) (Fin 3) ℂ | C = X * B * X } := by
  intro B C v Z X_base
  have hBZ : B * Z = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Z, v, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hZB : Z * B = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Z, v, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hCbase : C = X_base * B * X_base := by
    have hsq6 : Complex.sqrt 6 ^ 2 = 6 := complex_sqrt_sq 6
    have hα2 : α ^ 2 = 35 / 3 := by linear_combination hα / 9
    have hα3 : α ^ 3 = (35 / 3) * α := by linear_combination α * hα2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C, B, X_base, Matrix.mul_apply, Fin.sum_univ_three] <;>
      ring_nf <;>
      simp only [hsq6, hα3, hα2] <;>
      ring
  have hiff : ∀ X : Matrix (Fin 3) (Fin 3) ℂ,
      C = X * B * X ↔ ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∃ t : ℂ, X = s • X_base + t • Z := by
    intro X
    constructor
    · intro hCX
      exact six_sq_eq_105_sol_decompose hα hCX
    · rintro ⟨s, hs, t, rfl⟩
      have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hXBZ : X_base * B * Z = 0 := by
        rw [Matrix.mul_assoc, hBZ, Matrix.mul_zero]
      calc
        C = (s * s) • (X_base * B * X_base) := by rw [hs2, one_smul, hCbase]
        _ = (s • X_base + t • Z) * B * (s • X_base + t • Z) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            hZB, hXBZ, smul_zero, add_zero, smul_smul]
  have hinj : Function.Injective (fun t : ℂ ↦ X_base + t • Z) := by
    intro t₁ t₂ h
    have h00 := congrFun (congrFun h 0) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Z, Matrix.of_apply, v,
      Matrix.cons_val_zero, mul_one] at h00
    linear_combination h00
  have hdistinct : X_base + (0 : ℂ) • Z ≠ X_base + (1 : ℂ) • Z ∧
      X_base + (0 : ℂ) • Z ≠ X_base + (2 : ℂ) • Z ∧
      X_base + (1 : ℂ) • Z ≠ X_base + (2 : ℂ) • Z :=
    ⟨hinj.ne (by norm_num), hinj.ne (by norm_num), hinj.ne (by norm_num)⟩
  have hinf : Set.Infinite { X : Matrix (Fin 3) (Fin 3) ℂ | C = X * B * X } := by
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro X ⟨t, rfl⟩
    exact (hiff (X_base + t • Z)).mpr ⟨1, Or.inl rfl, t, by rw [one_smul]⟩
  exact ⟨hiff, hdistinct, hinf⟩

end ToeplitzSix

/-! ### 4. `2 × 2` Toeplitz remark -/

section ToeplitzTwo

/-- The `1 × 1` blocks of `toeplitzLinear 2 α` admit an invertible solution `X` to
`X * A = D * X` and `C = X * B * X` if and only if `α ≠ 1 ∧ α ≠ -1`. -/
theorem toeplitzLinear_two_block_eq_iff (α : ℂ) :
    let N := (toeplitzLinear 2 α).submatrix (evenBlockEquiv 1) (evenBlockEquiv 1)
    (∃ X : Matrix (Fin 1) (Fin 1) ℂ, IsUnit X ∧
      X * N.toBlocks₁₁ = N.toBlocks₂₂ * X ∧ N.toBlocks₂₁ = X * N.toBlocks₁₂ * X) ↔
      α ≠ 1 ∧ α ≠ -1 := by
  intro N
  have h2 : toeplitzLinear 2 α = evenBlockMatrix (toeplitzLinear 1 α) (toeplitzLinear 1 (α - 1))
      (toeplitzLinear 1 (α + 1)) (toeplitzLinear 1 α) := by
    simpa using toeplitzLinear_evenBlockMatrix 1 α
  have hN : N = Matrix.fromBlocks (toeplitzLinear 1 α) (toeplitzLinear 1 (α - 1))
      (toeplitzLinear 1 (α + 1)) (toeplitzLinear 1 α) := by
    dsimp [N]
    rw [h2, evenBlockMatrix_submatrix_evenBlockEquiv]
  have h11 : N.toBlocks₁₁ = toeplitzLinear 1 α := by rw [hN]; rfl
  have h12 : N.toBlocks₁₂ = toeplitzLinear 1 (α - 1) := by rw [hN]; rfl
  have h21 : N.toBlocks₂₁ = toeplitzLinear 1 (α + 1) := by rw [hN]; rfl
  have h22 : N.toBlocks₂₂ = toeplitzLinear 1 α := by rw [hN]; rfl
  rw [h11, h12, h21, h22]
  constructor
  · rintro ⟨X, hX, -, hCB⟩
    have hX0 : X 0 0 ≠ 0 := by
      have hdet := ((isUnit_iff_isUnit_det X).mp hX).ne_zero
      rwa [det_unique] at hdet
    have h00 := congrFun (congrFun hCB 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, toeplitzLinear_apply, Fin.val_zero,
      CharP.cast_eq_zero, add_zero, sub_zero] at h00
    constructor
    · intro h1
      rw [h1] at h00
      norm_num at h00
    · intro hm1
      rw [hm1] at h00
      apply hX0
      have hsq : X 0 0 ^ 2 = 0 := by linear_combination h00 / 2
      exact sq_eq_zero_iff.mp hsq
  · rintro ⟨h1, hm1⟩
    have hnum : α + 1 ≠ 0 := fun h ↦ hm1 (by linear_combination h)
    have hden : α - 1 ≠ 0 := fun h ↦ h1 (by linear_combination h)
    let x : ℂ := Complex.sqrt ((α + 1) / (α - 1))
    have hxsq : x ^ 2 = (α + 1) / (α - 1) := complex_sqrt_sq _
    have hxne : x ≠ 0 := complex_sqrt_ne_zero (div_ne_zero hnum hden)
    refine ⟨Matrix.of fun _ _ ↦ x, ?_, ?_, ?_⟩
    · rw [isUnit_iff_isUnit_det, det_unique]
      exact Ne.isUnit hxne
    · ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply, mul_comm]
    · ext i j
      fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, Fin.sum_univ_one, toeplitzLinear_apply, Matrix.of_apply,
        Fin.val_zero, CharP.cast_eq_zero, add_zero, sub_zero]
      calc
        α + 1 = ((α + 1) / (α - 1)) * (α - 1) := by field_simp [hden]
        _ = x ^ 2 * (α - 1) := by rw [hxsq]
        _ = x * (α - 1) * x := by ring

/-- The `2 × 2` linear-entry Toeplitz matrix `toeplitzLinear 2 α` is conjugate to a
centrosymmetric matrix if and only if `α ≠ 1 ∧ α ≠ -1`. -/
theorem toeplitzLinear_two_similar_iff (α : ℂ) :
    (∃ C₀ : Matrix (Fin 2) (Fin 2) ℂ,
      C₀.IsCentrosymmetric ∧ IsConj (toeplitzLinear 2 α) C₀) ↔ α ≠ 1 ∧ α ≠ -1 := by
  constructor
  · intro h
    rw [exists_isConj_isCentrosymmetric_fin_two_complex_iff] at h
    rcases h with ⟨c, hc⟩ | ⟨lam₁, lam₂, hne, h1, h2⟩
    · have h01 := congrFun (congrFun hc 0) 1
      have h10 := congrFun (congrFun hc 1) 0
      simp only [toeplitzLinear_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        mul_zero, Fin.val_zero, Fin.val_one, CharP.cast_eq_zero, Nat.cast_one, add_zero,
        sub_zero] at h01 h10
      exfalso
      have h2eq : (2 : ℂ) = 0 := by linear_combination h10 - h01
      norm_num at h2eq
    · have hroot : ∀ lam : ℂ, Module.End.HasEigenvalue (toeplitzLinear 2 α).toLin' lam →
          lam ^ 2 - 2 * α * lam + 1 = 0 := by
        intro lam hlam
        rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
          Polynomial.IsRoot.def, charpoly_fin_two] at hlam
        have htr : (toeplitzLinear 2 α).trace = 2 * α := by
          rw [trace_fin_two]
          simp [toeplitzLinear_apply]
          ring
        have hdet : (toeplitzLinear 2 α).det = 1 := by
          rw [det_fin_two]
          simp [toeplitzLinear_apply]
          ring
        rw [htr, hdet] at hlam
        simpa [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_mul, Polynomial.eval_C, mul_comm lam] using hlam
      have hr₁ := hroot lam₁ h1
      have hr₂ := hroot lam₂ h2
      constructor
      · rintro rfl
        have hl1 : lam₁ = 1 := by
          have hs : (lam₁ - 1) ^ 2 = 0 := by linear_combination hr₁
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
        have hl2 : lam₂ = 1 := by
          have hs : (lam₂ - 1) ^ 2 = 0 := by linear_combination hr₂
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
        exact hne (hl1.trans hl2.symm)
      · rintro rfl
        have hl1 : lam₁ = -1 := by
          have hs : (lam₁ + 1) ^ 2 = 0 := by linear_combination hr₁
          exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hs)
        have hl2 : lam₂ = -1 := by
          have hs : (lam₂ + 1) ^ 2 = 0 := by linear_combination hr₂
          exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hs)
        exact hne (hl1.trans hl2.symm)
  · intro hα
    obtain ⟨X, hX, hAD, hCB⟩ := (toeplitzLinear_two_block_eq_iff α).mpr hα
    rw [evenBlockMatrix_toBlocks (m := 1) (toeplitzLinear 2 α)]
    exact exists_isConj_isCentrosymmetric_evenBlockMatrix _ _ _ _ X hX hAD hCB

end ToeplitzTwo

end Papers.arxiv_2210_04594
