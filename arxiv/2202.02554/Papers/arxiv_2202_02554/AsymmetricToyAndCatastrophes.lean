module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Confluences of
   exceptional points and a systematic classification of quantum catastrophes", arXiv:2202.02554
   (v1), https://arxiv.org/abs/2202.02554, DOI: https://doi.org/10.1038/s41598-022-07345-7.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymmetric Six-Dimensional Toy Hamiltonian and Quantum Catastrophe Classification

This module formalizes the two-parameter asymmetric `6 × 6` real tridiagonal Hamiltonian and the
Jordan-block partition classification of exceptional points of order `N` (`EPN`) from Sections 6.2
and 6.3 of Miloslav Znojil, *"Confluences of exceptional points and a systematic classification of
quantum catastrophes"* (`arXiv:2202.02554v1`).

## Main declarations

* `Papers.arxiv_2202_02554.asymToyHam`: the `6 × 6` real tridiagonal Hamiltonian `H^(toy)(g, λ)`.
* `Papers.arxiv_2202_02554.asymToyHam_neg_one`: diagonal truncated harmonic-oscillator limit at
  `λ = -1`.
* `Papers.arxiv_2202_02554.asymToyCharpolyEval`, `Papers.arxiv_2202_02554.charpoly_asymToyHam`,
  `Papers.arxiv_2202_02554.charpoly_asymToyHam_zero`: exact characteristic polynomial for
  `-1 ≤ λ` and its equidistant factorization at `g = 0`.
* `Papers.arxiv_2202_02554.isSimilar_asymToyHam_zero_zero_upperJordanBlock6`: minimal geometric
  multiplicity (`K = 1`) `EP6` Jordan normal form at `(g, λ) = (0, 0)`.
* `Papers.arxiv_2202_02554.exists_ep6_confluence_params`,
  `Papers.arxiv_2202_02554.exists_ep6_maximal_geometric_multiplicity`: existence of a maximal
  geometric multiplicity (`K = 3`) confluence `EP6 = EP2 ⊕ EP2 ⊕ EP2` for `g ∈ (0, 1 / 5)`.
* `Papers.arxiv_2202_02554.Conjecture3`, `Papers.arxiv_2202_02554.conjecture3_def`,
  `Papers.arxiv_2202_02554.ordering_at_one_fifth`: monotone ordering conjecture for the three
  `EP2` curves on `(0, 1 / 5)` and rigorous root ordering at `g = 1 / 5`.
* `Papers.arxiv_2202_02554.ep_jordan_partition_classification`: general Jordan-block partition
  classification `H ~ ⨁_{j=1}^K J^{(N_j)}(η_j)` with `N_j ≥ 2` and `1 ≤ K ≤ N / 2`.

## Source correspondence

Corresponds to `parlme.tex` (`arXiv:2202.02554v1`),
Sections 6.2 and 6.3:
* Eq.  (`asymToyHam`, `asymToyHam_neg_one`, `charpoly_asymToyHam`,
  `charpoly_asymToyHam_zero`).
* Conjecture  (`Conjecture3`, `ordering_at_one_fifth`).
* Proposition and Eqs. ,  (`exists_ep6_confluence_params`,
  `exists_ep6_maximal_geometric_multiplicity`, `isSimilar_asymToyHam_zero_zero_upperJordanBlock6`).
* Proposition and Eq.  (`ep_jordan_partition_classification`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2202_02554

/-! ### 1. Asymmetric 6×6 real tridiagonal toy Hamiltonian -/

/-- The two-parameter asymmetric `6 × 6` real tridiagonal Hamiltonian `H^(toy)(g, λ)`. -/
noncomputable def asymToyHam (g lam : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -5 + g
    | 1, 1 => -3
    | 2, 2 => -1
    | 3, 3 => 1
    | 4, 4 => 3
    | 5, 5 => 5 - g
    | 0, 1 | 4, 5 => Real.sqrt (5 + 5 * lam)
    | 1, 2 | 3, 4 => 2 * Real.sqrt (2 + 2 * lam)
    | 2, 3 => 3 * Real.sqrt (1 + lam)
    | 1, 0 | 5, 4 => -Real.sqrt (5 + 5 * lam)
    | 2, 1 | 4, 3 => -2 * Real.sqrt (2 + 2 * lam)
    | 3, 2 => -3 * Real.sqrt (1 + lam)
    | _, _ => 0

/-- Entrywise evaluation of `asymToyHam g lam`. -/
@[simp, grind =]
theorem asymToyHam_apply (g lam : ℝ) (i j : Fin 6) :
    asymToyHam g lam i j =
      match i.1, j.1 with
      | 0, 0 => -5 + g
      | 1, 1 => -3
      | 2, 2 => -1
      | 3, 3 => 1
      | 4, 4 => 3
      | 5, 5 => 5 - g
      | 0, 1 | 4, 5 => Real.sqrt (5 + 5 * lam)
      | 1, 2 | 3, 4 => 2 * Real.sqrt (2 + 2 * lam)
      | 2, 3 => 3 * Real.sqrt (1 + lam)
      | 1, 0 | 5, 4 => -Real.sqrt (5 + 5 * lam)
      | 2, 1 | 4, 3 => -2 * Real.sqrt (2 + 2 * lam)
      | 3, 2 => -3 * Real.sqrt (1 + lam)
      | _, _ => 0 :=
  rfl

/-- At `λ = -1`, `asymToyHam g (-1)` reduces to the diagonal Hermitian truncated harmonic
oscillator with diagonal entries `(-5 + g, -3, -1, 1, 3, 5 - g)`. -/
theorem asymToyHam_neg_one (g : ℝ) :
    asymToyHam g (-1) = Matrix.diagonal ![-5 + g, -3, -1, 1, 3, 5 - g] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-! ### 2. Characteristic polynomial and K = 1 EP6 at (g, λ) = (0, 0) -/

/-- Exact characteristic polynomial of `asymToyHam g lam` evaluated at `E` for `-1 ≤ lam`. -/
def asymToyCharpolyEval (g lam E : ℝ) : ℝ :=
  E ^ 6 + (35 * lam + g * (10 - g)) * E ^ 4 +
    (259 * lam ^ 2 + 5 * g * (44 - 5 * g) * lam + 15 * g * (8 - g)) * E ^ 2 +
    (225 * lam ^ 3 + g * (450 - 64 * g) * lam ^ 2 + 5 * g * (120 - 19 * g) * lam + 40 * g * (6 - g))

/-- Definitional expansion of `asymToyCharpolyEval`. -/
theorem asymToyCharpolyEval_def (g lam E : ℝ) :
    asymToyCharpolyEval g lam E =
      E ^ 6 + (35 * lam + g * (10 - g)) * E ^ 4 +
        (259 * lam ^ 2 + 5 * g * (44 - 5 * g) * lam + 15 * g * (8 - g)) * E ^ 2 +
        (225 * lam ^ 3 + g * (450 - 64 * g) * lam ^ 2 +
          5 * g * (120 - 19 * g) * lam + 40 * g * (6 - g)) :=
  rfl

private theorem tridiag6_det (M : Matrix (Fin 6) (Fin 6) ℝ)
    (htri : ∀ i j : Fin 6, 1 < Int.natAbs ((i : ℤ) - (j : ℤ)) → M i j = 0) :
    M.det =
      let p1 := M 0 0
      let p2 := M 1 1 * p1 - M 0 1 * M 1 0
      let p3 := M 2 2 * p2 - M 1 2 * M 2 1 * p1
      let p4 := M 3 3 * p3 - M 2 3 * M 3 2 * p2
      let p5 := M 4 4 * p4 - M 3 4 * M 4 3 * p3
      M 5 5 * p5 - M 4 5 * M 5 4 * p4 := by
  have h02 : M 0 2 = 0 := htri 0 2 (by decide)
  have h03 : M 0 3 = 0 := htri 0 3 (by decide)
  have h04 : M 0 4 = 0 := htri 0 4 (by decide)
  have h05 : M 0 5 = 0 := htri 0 5 (by decide)
  have h13 : M 1 3 = 0 := htri 1 3 (by decide)
  have h14 : M 1 4 = 0 := htri 1 4 (by decide)
  have h15 : M 1 5 = 0 := htri 1 5 (by decide)
  have h20 : M 2 0 = 0 := htri 2 0 (by decide)
  have h24 : M 2 4 = 0 := htri 2 4 (by decide)
  have h25 : M 2 5 = 0 := htri 2 5 (by decide)
  have h30 : M 3 0 = 0 := htri 3 0 (by decide)
  have h31 : M 3 1 = 0 := htri 3 1 (by decide)
  have h35 : M 3 5 = 0 := htri 3 5 (by decide)
  have h40 : M 4 0 = 0 := htri 4 0 (by decide)
  have h41 : M 4 1 = 0 := htri 4 1 (by decide)
  have h42 : M 4 2 = 0 := htri 4 2 (by decide)
  have h50 : M 5 0 = 0 := htri 5 0 (by decide)
  have h51 : M 5 1 = 0 := htri 5 1 (by decide)
  have h52 : M 5 2 = 0 := htri 5 2 (by decide)
  have h53 : M 5 3 = 0 := htri 5 3 (by decide)
  let M5 : Matrix (Fin 5) (Fin 5) ℝ := M.submatrix Fin.succ Fin.succ
  let M4 : Matrix (Fin 4) (Fin 4) ℝ := M5.submatrix Fin.succ Fin.succ
  let M3 : Matrix (Fin 3) (Fin 3) ℝ := M4.submatrix Fin.succ Fin.succ
  have hd3 : M3.det = M 3 3 * (M 4 4 * M 5 5 - M 4 5 * M 5 4) - M 3 4 * M 4 3 * M 5 5 := by
    rw [Matrix.det_fin_three]; dsimp [M3, M4, M5]; rw [h35, h53]; ring
  have hd4 : M4.det = M 2 2 * M3.det - M 2 3 * M 3 2 * (M 4 4 * M 5 5 - M 4 5 * M 5 4) := by
    rw [Matrix.det_succ_column_zero]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul,
      neg_one_mul]
    have hc2 : M4 2 0 = 0 := h42
    have hc3 : M4 3 0 = 0 := h52
    have hs0 : M4.submatrix (0 : Fin 4).succAbove Fin.succ = M3 := by
      ext a b; simp [M3, Fin.succAbove_zero]
    have hs1 : (M4.submatrix (1 : Fin 4).succAbove Fin.succ).det =
        M 2 3 * (M 4 4 * M 5 5 - M 4 5 * M 5 4) := by
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_three, Fin.val_zero, pow_zero, one_mul]
      have hz0 : (M4.submatrix (1 : Fin 4).succAbove Fin.succ) 0 0 = M 2 3 := rfl
      have hz1 : (M4.submatrix (1 : Fin 4).succAbove Fin.succ) 0 1 = 0 := h24
      have hz2 : (M4.submatrix (1 : Fin 4).succAbove Fin.succ) 0 2 = 0 := h25
      have hsub2 : ((M4.submatrix (1 : Fin 4).succAbove Fin.succ).submatrix
          Fin.succ (0 : Fin 3).succAbove).det = M 4 4 * M 5 5 - M 4 5 * M 5 4 := by
        rw [Matrix.det_fin_two]; rfl
      rw [hz0, hz1, hz2, hsub2]; ring
    rw [hc2, hc3, hs0, hs1]; dsimp [M4, M5]; ring
  have hd5 : M5.det = M 1 1 * M4.det - M 1 2 * M 2 1 * M3.det := by
    rw [Matrix.det_succ_column_zero]
    simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul,
      neg_one_mul]
    have hc2 : M5 2 0 = 0 := h31
    have hc3 : M5 3 0 = 0 := h41
    have hc4 : M5 4 0 = 0 := h51
    have hs0 : M5.submatrix (0 : Fin 5).succAbove Fin.succ = M4 := by
      ext a b; simp [M4, Fin.succAbove_zero]
    have hs1 : (M5.submatrix (1 : Fin 5).succAbove Fin.succ).det = M 1 2 * M3.det := by
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_four, Fin.val_zero, pow_zero, one_mul]
      have hz0 : (M5.submatrix (1 : Fin 5).succAbove Fin.succ) 0 0 = M 1 2 := rfl
      have hz1 : (M5.submatrix (1 : Fin 5).succAbove Fin.succ) 0 1 = 0 := h13
      have hz2 : (M5.submatrix (1 : Fin 5).succAbove Fin.succ) 0 2 = 0 := h14
      have hz3 : (M5.submatrix (1 : Fin 5).succAbove Fin.succ) 0 3 = 0 := h15
      have hsub3 : (M5.submatrix (1 : Fin 5).succAbove Fin.succ).submatrix
          Fin.succ (0 : Fin 4).succAbove = M3 := by
        ext a b; fin_cases a <;> fin_cases b <;> rfl
      rw [hz0, hz1, hz2, hz3, hsub3]; ring
    rw [hc2, hc3, hc4, hs0, hs1]; dsimp [M5]; ring
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul]
  have hs0 : M.submatrix (0 : Fin 6).succAbove Fin.succ = M5 := by
    ext a b; simp [M5, Fin.succAbove_zero]
  have hs1 : (M.submatrix (1 : Fin 6).succAbove Fin.succ).det = M 0 1 * M4.det := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_five, Fin.val_zero, pow_zero, one_mul]
    have hz0 : (M.submatrix (1 : Fin 6).succAbove Fin.succ) 0 0 = M 0 1 := rfl
    have hz1 : (M.submatrix (1 : Fin 6).succAbove Fin.succ) 0 1 = 0 := h02
    have hz2 : (M.submatrix (1 : Fin 6).succAbove Fin.succ) 0 2 = 0 := h03
    have hz3 : (M.submatrix (1 : Fin 6).succAbove Fin.succ) 0 3 = 0 := h04
    have hz4 : (M.submatrix (1 : Fin 6).succAbove Fin.succ) 0 4 = 0 := h05
    have hsub4 : (M.submatrix (1 : Fin 6).succAbove Fin.succ).submatrix
        Fin.succ (0 : Fin 5).succAbove = M4 := by
      ext a b; fin_cases a <;> fin_cases b <;> rfl
    rw [hz0, hz1, hz2, hz3, hz4, hsub4]; ring
  rw [h20, h30, h40, h50, hs0, hs1, hd5, hd4, hd3]; ring

/-- For `-1 ≤ lam`, the characteristic polynomial of `asymToyHam g lam` evaluated at `E` equals
`asymToyCharpolyEval g lam E`. -/
theorem charpoly_asymToyHam {g lam : ℝ} (hlam : -1 ≤ lam) (E : ℝ) :
    (asymToyHam g lam).charpoly.eval E = asymToyCharpolyEval g lam E := by
  rw [Matrix.eval_charpoly]
  have hdet := tridiag6_det (Matrix.scalar (Fin 6) E - asymToyHam g lam) (fun i j hij ↦ by
    have hne : i ≠ j := fun h ↦ by subst h; simp at hij
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, hne, ↓reduceIte,
      asymToyHam_apply]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢)
  rw [hdet]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, asymToyHam_apply]
  norm_num
  have hsq5 : Real.sqrt (5 + 5 * lam) * Real.sqrt (5 + 5 * lam) = 5 + 5 * lam :=
    Real.mul_self_sqrt (by linarith)
  have hsq2 : Real.sqrt (2 + 2 * lam) * Real.sqrt (2 + 2 * lam) = 2 + 2 * lam :=
    Real.mul_self_sqrt (by linarith)
  have hsq1 : Real.sqrt (1 + lam) * Real.sqrt (1 + lam) = 1 + lam :=
    Real.mul_self_sqrt (by linarith)
  rw [asymToyCharpolyEval_def]
  have h22 : 2 * Real.sqrt (2 + 2 * lam) * (2 * Real.sqrt (2 + 2 * lam)) = 4 * (2 + 2 * lam) := by
    calc 2 * Real.sqrt (2 + 2 * lam) * (2 * Real.sqrt (2 + 2 * lam))
        = 4 * (Real.sqrt (2 + 2 * lam) * Real.sqrt (2 + 2 * lam)) := by ring
      _ = 4 * (2 + 2 * lam) := by rw [hsq2]
  have h33 : 3 * Real.sqrt (1 + lam) * (3 * Real.sqrt (1 + lam)) = 9 * (1 + lam) := by
    calc 3 * Real.sqrt (1 + lam) * (3 * Real.sqrt (1 + lam))
        = 9 * (Real.sqrt (1 + lam) * Real.sqrt (1 + lam)) := by ring
      _ = 9 * (1 + lam) := by rw [hsq1]
  rw [hsq5, h22, h33]
  ring

/-- At `g = 0` and `-1 ≤ lam`, the characteristic polynomial factors into
`(E ^ 2 + 25 * lam) * (E ^ 2 + 9 * lam) * (E ^ 2 + lam)`, giving the equidistant spectrum
`±√(-lam), ±3√(-lam), ±5√(-lam)` for `lam < 0`. -/
theorem charpoly_asymToyHam_zero {lam : ℝ} (hlam : -1 ≤ lam) (E : ℝ) :
    (asymToyHam 0 lam).charpoly.eval E =
      (E ^ 2 + 25 * lam) * (E ^ 2 + 9 * lam) * (E ^ 2 + lam) := by
  rw [charpoly_asymToyHam hlam E, asymToyCharpolyEval_def]
  ring

private theorem finrank_ker_asymToyHam_sub_le_one {g lam : ℝ} (hlam : -1 < lam) (μ : ℝ) :
    Module.finrank ℝ (LinearMap.ker
      ((asymToyHam g lam - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) μ).mulVecLin)) ≤ 1 := by
  set H := asymToyHam g lam
  set N := H - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) μ
  have hs5 : Real.sqrt (5 + 5 * lam) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
  have hs2 : 2 * Real.sqrt (2 + 2 * lam) ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr (by linarith))
  have hs1 : 3 * Real.sqrt (1 + lam) ≠ 0 :=
    mul_ne_zero three_ne_zero (Real.sqrt_ne_zero'.mpr (by linarith))
  let s0 := Real.sqrt (5 + 5 * lam)
  let s1 := 2 * Real.sqrt (2 + 2 * lam)
  let s2 := 3 * Real.sqrt (1 + lam)
  let d0 := -5 + g - μ
  let d1 := -3 - μ
  let d2 := -1 - μ
  let d3 := 1 - μ
  let d4 := 3 - μ
  let a1 := -d0 / s0
  let a2 := (s0 - d1 * a1) / s1
  let a3 := (s1 * a1 - d2 * a2) / s2
  let a4 := (s2 * a2 - d3 * a3) / s1
  let a5 := (s1 * a3 - d4 * a4) / s0
  let c : Fin 6 → ℝ := ![1, a1, a2, a3, a4, a5]
  have hker_le : LinearMap.ker N.mulVecLin ≤ ℝ ∙ c := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hr0 := congrFun hv 0
    have hr1 := congrFun hv 1
    have hr2 := congrFun hv 2
    have hr3 := congrFun hv 3
    have hr4 := congrFun hv 4
    simp only [N, H, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.sub_apply,
      Matrix.algebraMap_matrix_apply, asymToyHam_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Pi.zero_apply] at hr0 hr1 hr2 hr3 hr4
    norm_num at hr0 hr1 hr2 hr3 hr4
    have hv1 : v 1 = v 0 * a1 := by
      dsimp [a1]; rw [← mul_div_assoc, eq_div_iff hs5]; dsimp [s0, d0]; linarith
    have hv2 : v 2 = v 0 * a2 := by
      dsimp [a2]; rw [← mul_div_assoc, eq_div_iff hs2]; dsimp [s0, s1, d1]; rw [hv1] at hr1
      linarith
    have hv3 : v 3 = v 0 * a3 := by
      dsimp [a3]; rw [← mul_div_assoc, eq_div_iff hs1]; dsimp [s1, s2, d2]; rw [hv1, hv2] at hr2
      linarith
    have hv4 : v 4 = v 0 * a4 := by
      dsimp [a4]; rw [← mul_div_assoc, eq_div_iff hs2]; dsimp [s1, s2, d3]; rw [hv2, hv3] at hr3
      linarith
    have hv5 : v 5 = v 0 * a5 := by
      dsimp [a5]; rw [← mul_div_assoc, eq_div_iff hs5]; dsimp [s0, s1, d4]; rw [hv3, hv4] at hr4
      linarith
    have hveq : v = v 0 • c := by
      ext i; fin_cases i <;> simp [c, hv1, hv2, hv3, hv4, hv5, smul_eq_mul]
    rw [hveq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self c)
  have hc_ne : c ≠ 0 := fun h0 ↦ by have h := congrFun h0 0; simp [c] at h
  exact (Submodule.finrank_mono hker_le).trans_eq (finrank_span_singleton hc_ne)

private theorem finrank_ker_asymToyHam_sub_eq_one_of_eval_zero {g lam : ℝ} (hlam : -1 < lam)
    {μ : ℝ} (heval : (asymToyHam g lam).charpoly.eval μ = 0) :
    Module.finrank ℝ (LinearMap.ker
      ((asymToyHam g lam - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) μ).mulVecLin)) = 1 := by
  have hle := finrank_ker_asymToyHam_sub_le_one hlam μ (g := g)
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker
      ((asymToyHam g lam - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) μ).mulVecLin)) := by
    rw [Nat.pos_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]
    intro hbot
    have hunit : IsUnit (asymToyHam g lam - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) μ) :=
      Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hbot)
    have hdet_ne : (asymToyHam g lam - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) μ).det ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero
    rw [Matrix.eval_charpoly] at heval
    have hneg : Matrix.scalar (Fin 6) μ - asymToyHam g lam =
        -(asymToyHam g lam - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) μ) := by
      ext i j
      simp [Matrix.scalar_apply, Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]
    rw [hneg, Matrix.det_neg, Fintype.card_fin] at heval
    norm_num at heval
    exact hdet_ne heval
  omega

/-- At `(g, λ) = (0, 0)`, `asymToyHam 0 0` realizes an `EP6` with minimal geometric multiplicity
`K = 1` and is similar to the single `6 × 6` upper Jordan block `Matrix.upperJordanBlock 6 0`. -/
theorem isSimilar_asymToyHam_zero_zero_upperJordanBlock6 :
    Matrix.IsSimilar (asymToyHam 0 0) (Matrix.upperJordanBlock 6 (0 : ℝ)) := by
  have hcp_eq : (asymToyHam 0 0).charpoly = Polynomial.X ^ 6 := by
    apply Polynomial.funext; intro E
    rw [charpoly_asymToyHam (by norm_num) E, asymToyCharpolyEval_def, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring
  have hpow6 : (asymToyHam 0 0 - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) 0) ^ 6 = 0 := by
    rw [map_zero, sub_zero]
    have hch := Matrix.aeval_self_charpoly (asymToyHam 0 0)
    rwa [hcp_eq, map_pow, Polynomial.aeval_X] at hch
  have hker1 : Module.finrank ℝ (LinearMap.ker
      ((asymToyHam 0 0 - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) 0).mulVecLin)) = 1 := by
    refine finrank_ker_asymToyHam_sub_eq_one_of_eval_zero (by norm_num) ?_
    rw [hcp_eq]; simp
  exact (Matrix.isSimilar_upperJordanBlock_iff (by decide) (asymToyHam 0 0) 0).mpr
    ⟨hpow6, hker1⟩

/-! ### 3. Maximal geometric multiplicity (K = 3) EP6 confluence -/

private def ep6C2 (g lam : ℝ) : ℝ :=
  35 * lam + g * (10 - g)

private def ep6C1 (g lam : ℝ) : ℝ :=
  259 * lam ^ 2 + 5 * g * (44 - 5 * g) * lam + 15 * g * (8 - g)

private def ep6C0 (g lam : ℝ) : ℝ :=
  225 * lam ^ 3 + g * (450 - 64 * g) * lam ^ 2 + 5 * g * (120 - 19 * g) * lam + 40 * g * (6 - g)

private theorem ep6C0_slope_lower_bound {g x y : ℝ} (hg1 : 1 / 50 ≤ g) (hg2 : g ≤ 3 / 100)
    (hx : x ∈ Set.Icc (-3 / 10 : ℝ) (-1 / 5)) (hy : y ∈ Set.Icc (-3 / 10 : ℝ) (-1 / 5)) :
    25 ≤ 225 * (y ^ 2 + y * x + x ^ 2) +
      g * (450 - 64 * g) * (y + x) + 5 * g * (120 - 19 * g) := by
  rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
  have hsq : 3 / 25 ≤ y ^ 2 + y * x + x ^ 2 := by nlinarith
  have h450 : 0 ≤ 450 - 64 * g := by linarith
  have hgyx : (3 / 100) * (-3 / 5) ≤ g * (y + x) := by nlinarith
  have hlin : -9 ≤ g * (450 - 64 * g) * (y + x) := by nlinarith
  have hconst : 11 ≤ 5 * g * (120 - 19 * g) := by nlinarith
  linarith

private theorem ep6C0_strictMono_lam {g : ℝ} (hg1 : 1 / 50 ≤ g) (hg2 : g ≤ 3 / 100) :
    StrictMonoOn (ep6C0 g) (Set.Icc (-3 / 10) (-1 / 5)) := by
  intro x hx y hy hxy
  have hfac : ep6C0 g y - ep6C0 g x =
      (y - x) * (225 * (y ^ 2 + y * x + x ^ 2) +
        g * (450 - 64 * g) * (y + x) + 5 * g * (120 - 19 * g)) := by dsimp [ep6C0]; ring
  have hpos := ep6C0_slope_lower_bound hg1 hg2 hx hy
  have hdiff : 0 < ep6C0 g y - ep6C0 g x := by
    rw [hfac]; exact mul_pos (sub_pos.mpr hxy) (by linarith)
  linarith

private theorem ep6C0_lower_bound {g : ℝ} (hg1 : 1 / 50 ≤ g) (hg2 : g ≤ 3 / 100)
    {x y : ℝ} (hx : x ∈ Set.Icc (-3 / 10 : ℝ) (-1 / 5)) (hy : y ∈ Set.Icc (-3 / 10 : ℝ) (-1 / 5)) :
    25 * |y - x| ≤ |ep6C0 g y - ep6C0 g x| := by
  have hfac : ep6C0 g y - ep6C0 g x =
      (y - x) * (225 * (y ^ 2 + y * x + x ^ 2) +
        g * (450 - 64 * g) * (y + x) + 5 * g * (120 - 19 * g)) := by dsimp [ep6C0]; ring
  have hpos := ep6C0_slope_lower_bound hg1 hg2 hx hy
  rw [hfac, abs_mul, abs_of_pos (show 0 < 225 * (y ^ 2 + y * x + x ^ 2) +
    g * (450 - 64 * g) * (y + x) + 5 * g * (120 - 19 * g) by linarith)]
  nlinarith [abs_nonneg (y - x)]

private theorem exists_ep6C0_root {g : ℝ} (hg1 : 1 / 50 ≤ g) (hg2 : g ≤ 3 / 100) :
    ∃ lam ∈ Set.Ioo (-3 / 10 : ℝ) (-1 / 5), ep6C0 g lam = 0 := by
  have hcont : ContinuousOn (ep6C0 g) (Set.Icc (-3 / 10) (-1 / 5)) := by unfold ep6C0; fun_prop
  have hneg : ep6C0 g (-3 / 10) < 0 := by dsimp [ep6C0]; nlinarith
  have hpos : 0 < ep6C0 g (-1 / 5) := by dsimp [ep6C0]; nlinarith
  obtain ⟨lam, hmem, hroot⟩ := intermediate_value_Icc (by norm_num) hcont ⟨hneg.le, hpos.le⟩
  refine ⟨lam, ⟨?_, ?_⟩, hroot⟩
  · by_contra hle
    rw [le_antisymm (not_lt.mp hle) hmem.1] at hroot; linarith
  · by_contra hge
    rw [le_antisymm hmem.2 (not_lt.mp hge)] at hroot; linarith

private theorem ep6C0_root_mem_Ioo {g a b r : ℝ} (hg1 : 1 / 50 ≤ g) (hg2 : g ≤ 3 / 100)
    (ha : -3 / 10 ≤ a) (hab : a ≤ b) (hb : b ≤ -1 / 5)
    (hr_mem : r ∈ Set.Ioo (-3 / 10 : ℝ) (-1 / 5))
    (hr : ep6C0 g r = 0) (hfa : ep6C0 g a < 0) (hfb : 0 < ep6C0 g b) :
    r ∈ Set.Ioo a b := by
  have hsm := ep6C0_strictMono_lam hg1 hg2
  refine ⟨?_, ?_⟩
  · by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | rfl
    · have := hsm ⟨hr_mem.1.le, hr_mem.2.le⟩ ⟨ha, by linarith⟩ hlt; linarith
    · linarith
  · by_contra hge
    rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | rfl
    · have := hsm ⟨by linarith, hb⟩ ⟨hr_mem.1.le, hr_mem.2.le⟩ hgt; linarith
    · linarith

/-- There exist `g ∈ (0, 1 / 5)`, `lam ∈ (-1, 0)`, and `α > 0` such that the characteristic
polynomial of `asymToyHam g lam` factors as `E ^ 2 * (E ^ 2 - α) ^ 2`. -/
theorem exists_ep6_confluence_params :
    ∃ g ∈ Set.Ioo (0 : ℝ) (1 / 5), ∃ lam ∈ Set.Ioo (-1 : ℝ) 0, ∃ α > 0,
      ∀ E : ℝ, asymToyCharpolyEval g lam E = E ^ 2 * (E ^ 2 - α) ^ 2 := by
  classical
  let lamFn : ℝ → ℝ := fun g ↦
    if hg : 1 / 50 ≤ g ∧ g ≤ 3 / 100 then (exists_ep6C0_root hg.1 hg.2).choose else -1 / 4
  have hlam_mem {g : ℝ} (hg1 : 1 / 50 ≤ g) (hg2 : g ≤ 3 / 100) :
      lamFn g ∈ Set.Ioo (-3 / 10 : ℝ) (-1 / 5) := by
    simp only [lamFn, hg1, hg2, and_self, ↓reduceDIte]
    exact (exists_ep6C0_root hg1 hg2).choose_spec.1
  have hlam_root {g : ℝ} (hg1 : 1 / 50 ≤ g) (hg2 : g ≤ 3 / 100) :
      ep6C0 g (lamFn g) = 0 := by
    simp only [lamFn, hg1, hg2, and_self, ↓reduceDIte]
    exact (exists_ep6C0_root hg1 hg2).choose_spec.2
  have hlam_cont : ContinuousOn lamFn (Set.Icc (1 / 50) (3 / 100)) := by
    rw [Metric.continuousOn_iff]
    intro g hg ε hε
    refine ⟨ε / 15, by linarith, fun g' hg' hdist ↦ ?_⟩
    have hm := hlam_mem hg.1 hg.2
    have hm' := hlam_mem hg'.1 hg'.2
    have hlow := ep6C0_lower_bound hg'.1 hg'.2 ⟨hm.1.le, hm.2.le⟩ ⟨hm'.1.le, hm'.2.le⟩
    rw [hlam_root hg'.1 hg'.2, zero_sub, abs_neg] at hlow
    have hlip : |ep6C0 g' (lamFn g)| ≤ 300 * |g' - g| := by
      have hfac : ep6C0 g' (lamFn g) =
          (g' - g) * ((450 - 64 * (g' + g)) * (lamFn g) ^ 2 +
            5 * (120 - 19 * (g' + g)) * (lamFn g) + 40 * (6 - (g' + g))) := by
        have hsub : ep6C0 g' (lamFn g) = ep6C0 g' (lamFn g) - ep6C0 g (lamFn g) := by
          rw [hlam_root hg.1 hg.2, sub_zero]
        rw [hsub]; dsimp [ep6C0]; ring
      rw [hfac, abs_mul]
      have hb : |(450 - 64 * (g' + g)) * (lamFn g) ^ 2 +
          5 * (120 - 19 * (g' + g)) * (lamFn g) + 40 * (6 - (g' + g))| ≤ 300 := by
        rw [abs_le]
        rcases hm with ⟨hm1, hm2⟩
        have h1a : 0 ≤ 450 - 64 * (g' + g) := by linarith [hg.2, hg'.2]
        have h1b : 450 - 64 * (g' + g) ≤ 450 := by linarith [hg.1, hg'.1]
        have h2a : 0 ≤ (lamFn g) ^ 2 := sq_nonneg _
        have h2b : (lamFn g) ^ 2 ≤ 9 / 100 := by nlinarith
        have h3a : 0 ≤ (450 - 64 * (g' + g)) * (lamFn g) ^ 2 := mul_nonneg h1a h2a
        have h3b : (450 - 64 * (g' + g)) * (lamFn g) ^ 2 ≤ 450 * (lamFn g) ^ 2 := by nlinarith
        have h4a : 0 ≤ 5 * (120 - 19 * (g' + g)) := by linarith [hg.2, hg'.2]
        have h4b : 5 * (120 - 19 * (g' + g)) ≤ 600 := by linarith [hg.1, hg'.1]
        have h5a : 600 * (lamFn g) ≤ 5 * (120 - 19 * (g' + g)) * (lamFn g) := by nlinarith
        have h5b : 5 * (120 - 19 * (g' + g)) * (lamFn g) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos h4a (by linarith)
        have h6a : 0 ≤ 40 * (6 - (g' + g)) := by linarith [hg.2, hg'.2]
        have h6b : 40 * (6 - (g' + g)) ≤ 240 := by linarith [hg.1, hg'.1]
        constructor <;> linarith
      nlinarith [abs_nonneg (g' - g)]
    rw [Real.dist_eq] at hdist ⊢; linarith
  let disc : ℝ → ℝ := fun g ↦ ep6C2 g (lamFn g) ^ 2 - 4 * ep6C1 g (lamFn g)
  have hdisc_cont : ContinuousOn disc (Set.Icc (1 / 50) (3 / 100)) := by
    unfold disc ep6C2 ep6C1; fun_prop
  have hdisc_left : 0 < disc (1 / 50) := by
    have hbr := ep6C0_root_mem_Ioo (g := 1 / 50) (a := -23 / 100) (b := -22 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hlam_mem (by norm_num) (by norm_num)) (hlam_root (by norm_num) (by norm_num))
      (by dsimp [ep6C0]; norm_num) (by dsimp [ep6C0]; norm_num)
    dsimp [disc, ep6C2, ep6C1]; rcases hbr with ⟨h1, h2⟩; nlinarith
  have hdisc_right : disc (3 / 100) < 0 := by
    have hbr := ep6C0_root_mem_Ioo (g := 3 / 100) (a := -26 / 100) (b := -24 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hlam_mem (by norm_num) (by norm_num)) (hlam_root (by norm_num) (by norm_num))
      (by dsimp [ep6C0]; norm_num) (by dsimp [ep6C0]; norm_num)
    dsimp [disc, ep6C2, ep6C1]; rcases hbr with ⟨h1, h2⟩; nlinarith
  obtain ⟨g, hg, hdisc0⟩ := intermediate_value_Icc' (by norm_num) hdisc_cont
    ⟨hdisc_right.le, hdisc_left.le⟩
  have hm := hlam_mem hg.1 hg.2
  have hc0 : ep6C0 g (lamFn g) = 0 := hlam_root hg.1 hg.2
  have hc2_neg : ep6C2 g (lamFn g) < 0 := by
    dsimp [ep6C2]; rcases hg with ⟨hg1, hg2⟩; rcases hm with ⟨hm1, hm2⟩; nlinarith
  refine ⟨g, ⟨by linarith [hg.1], by linarith [hg.2]⟩, lamFn g,
    ⟨by linarith [hm.1], by linarith [hm.2]⟩, -ep6C2 g (lamFn g) / 2, by linarith, fun E ↦ ?_⟩
  have h1 : ep6C1 g (lamFn g) = (-ep6C2 g (lamFn g) / 2) ^ 2 := by
    dsimp [disc] at hdisc0; linarith
  rw [asymToyCharpolyEval_def]
  change E ^ 6 + ep6C2 g (lamFn g) * E ^ 4 + ep6C1 g (lamFn g) * E ^ 2 + ep6C0 g (lamFn g) = _
  rw [h1, hc0]; ring

private theorem iSup_maxGenEigenspace_eq_top_of_ep6_confluence {g lam α : ℝ} (hα : 0 < α)
    (hcp : (asymToyHam g lam).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (Real.sqrt α)) ^ 2 *
        (Polynomial.X - Polynomial.C (-Real.sqrt α)) ^ 2) :
    ⨆ μ : ℝ, Module.End.maxGenEigenspace
      ((asymToyHam g lam).mulVecLin : Module.End ℝ (Fin 6 → ℝ)) μ = ⊤ := by
  rw [eq_top_iff]; intro v _
  set H := asymToyHam g lam
  set s := Real.sqrt α
  have hs_ne : s ≠ 0 := Real.sqrt_ne_zero'.mpr hα
  let P0 : ℝ[X] := Polynomial.X ^ 2
  let Ps : ℝ[X] := (Polynomial.X - Polynomial.C s) ^ 2
  let Pms : ℝ[X] := (Polynomial.X - Polynomial.C (-s)) ^ 2
  let Q0 : ℝ[X] := Polynomial.C (1 / s ^ 4) * (Ps * Pms)
  let Q2 : ℝ[X] := Polynomial.C (1 / s ^ 4) * (Polynomial.C (2 * s ^ 2) - P0)
  let R1 : ℝ[X] := Polynomial.C (1 / (4 * s ^ 3)) * (Polynomial.X + Polynomial.C (2 * s))
  let R2 : ℝ[X] := Polynomial.C (1 / (4 * s ^ 3)) * (Polynomial.C (2 * s) - Polynomial.X)
  have hbez1 : Q0 + Q2 * P0 = 1 := by
    have hpoly : (Ps * Pms) + (Polynomial.C (2 * s ^ 2) - P0) * P0 = Polynomial.C (s ^ 4) := by
      dsimp [P0, Ps, Pms]; simp only [map_mul, map_neg, map_pow, Polynomial.C_ofNat]; ring
    calc Q0 + Q2 * P0 = Polynomial.C (1 / s ^ 4) *
          ((Ps * Pms) + (Polynomial.C (2 * s ^ 2) - P0) * P0) := by dsimp [Q0, Q2]; ring
      _ = Polynomial.C (1 / s ^ 4 * s ^ 4) := by rw [hpoly, ← map_mul]
      _ = 1 := by rw [one_div_mul_cancel (pow_ne_zero 4 hs_ne), map_one]
  have hbez2 : R2 * Pms + R1 * Ps = 1 := by
    have hpoly : (Polynomial.C (2 * s) - Polynomial.X) * Pms +
        (Polynomial.X + Polynomial.C (2 * s)) * Ps = Polynomial.C (4 * s ^ 3) := by
      dsimp [Ps, Pms]; simp only [map_mul, map_neg, map_pow, Polynomial.C_ofNat]; ring
    have h4 : 4 * s ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hs_ne)
    calc R2 * Pms + R1 * Ps = Polynomial.C (1 / (4 * s ^ 3)) *
          ((Polynomial.C (2 * s) - Polynomial.X) * Pms +
            (Polynomial.X + Polynomial.C (2 * s)) * Ps) := by dsimp [R1, R2]; ring
      _ = Polynomial.C (1 / (4 * s ^ 3) * (4 * s ^ 3)) := by rw [hpoly, ← map_mul]
      _ = 1 := by rw [one_div_mul_cancel h4, map_one]
  have hch : Polynomial.aeval H (P0 * (Ps * Pms)) = 0 := by
    have hcp' : (asymToyHam g lam).charpoly = P0 * (Ps * Pms) := by
      rw [hcp]; dsimp [P0, Ps, Pms]; ring
    rw [← hcp']; exact Matrix.aeval_self_charpoly H
  let u0 : Fin 6 → ℝ := Polynomial.aeval H Q0 *ᵥ v
  let u2 : Fin 6 → ℝ := Polynomial.aeval H (Q2 * P0) *ᵥ v
  let ws : Fin 6 → ℝ := Polynomial.aeval H (R2 * Pms) *ᵥ u2
  let wms : Fin 6 → ℝ := Polynomial.aeval H (R1 * Ps) *ᵥ u2
  have hv_split : v = u0 + (ws + wms) := by
    have hu2 : ws + wms = u2 := by
      dsimp [ws, wms]; rw [← Matrix.add_mulVec, ← map_add, hbez2, map_one, Matrix.one_mulVec]
    rw [hu2]; dsimp [u0, u2]; rw [← Matrix.add_mulVec, ← map_add, hbez1, map_one, Matrix.one_mulVec]
  have mem_gen {ν : ℝ} {x : Fin 6 → ℝ}
      (hx : Polynomial.aeval H ((Polynomial.X - Polynomial.C ν) ^ 2) *ᵥ x = 0) :
      x ∈ ⨆ μ : ℝ, Module.End.maxGenEigenspace (H.mulVecLin : Module.End ℝ (Fin 6 → ℝ)) μ := by
    refine Submodule.mem_iSup_of_mem ν ?_
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨2, ?_⟩
    have hsub : H.mulVecLin - ν • (1 : Module.End ℝ (Fin 6 → ℝ)) =
        (H - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) ν).mulVecLin := by
      ext y i; simp [Algebra.algebraMap_eq_smul_one]
    rw [hsub, ← Matrix.toLin'_apply', ← Matrix.toLin'_pow, Matrix.toLin'_apply',
      Matrix.mulVecLin_apply]
    simpa only [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] using hx
  have hu0_mem : u0 ∈
      ⨆ μ : ℝ, Module.End.maxGenEigenspace (H.mulVecLin : Module.End ℝ (Fin 6 → ℝ)) μ := by
    refine mem_gen (ν := 0) ?_
    have h0 : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ 2 = P0 := by simp [P0]
    rw [h0]; dsimp [u0]; rw [Matrix.mulVec_mulVec, ← map_mul]
    have hfac : P0 * Q0 = Polynomial.C (1 / s ^ 4) * (P0 * (Ps * Pms)) := by dsimp [Q0]; ring
    rw [hfac, map_mul, hch, mul_zero, Matrix.zero_mulVec]
  have hws_mem : ws ∈
      ⨆ μ : ℝ, Module.End.maxGenEigenspace (H.mulVecLin : Module.End ℝ (Fin 6 → ℝ)) μ := by
    refine mem_gen (ν := s) ?_
    change Polynomial.aeval H Ps *ᵥ ws = 0; dsimp [ws, u2]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul]
    have hfac : Ps * (R2 * Pms) * (Q2 * P0) = (R2 * Q2) * (P0 * (Ps * Pms)) := by ring
    rw [hfac, map_mul, hch, mul_zero, Matrix.zero_mulVec]
  have hwms_mem : wms ∈
      ⨆ μ : ℝ, Module.End.maxGenEigenspace (H.mulVecLin : Module.End ℝ (Fin 6 → ℝ)) μ := by
    refine mem_gen (ν := -s) ?_
    change Polynomial.aeval H Pms *ᵥ wms = 0; dsimp [wms, u2]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul]
    have hfac : Pms * (R1 * Ps) * (Q2 * P0) = (R1 * Q2) * (P0 * (Ps * Pms)) := by ring
    rw [hfac, map_mul, hch, mul_zero, Matrix.zero_mulVec]
  rw [hv_split]
  exact Submodule.add_mem _ hu0_mem (Submodule.add_mem _ hws_mem hwms_mem)

/-- At the confluence parameters `(g, lam)` of `exists_ep6_confluence_params`, `asymToyHam g lam`
has three distinct real eigenvalues `0`, `√α`, `-√α`, each with a 1-dimensional eigenspace, and is
similar to `Matrix.jordanNormalMatrix ![2, 2, 2] ![0, Real.sqrt α, -Real.sqrt α] (by decide)`
(total geometric multiplicity `K = 3`). -/
theorem exists_ep6_maximal_geometric_multiplicity :
    ∃ g ∈ Set.Ioo (0 : ℝ) (1 / 5), ∃ lam ∈ Set.Ioo (-1 : ℝ) 0, ∃ α > 0,
      0 ≠ Real.sqrt α ∧ 0 ≠ -Real.sqrt α ∧ Real.sqrt α ≠ -Real.sqrt α ∧
      (∀ μ ∈ ({0, Real.sqrt α, -Real.sqrt α} : Finset ℝ),
        Module.finrank ℝ (LinearMap.ker
          ((asymToyHam g lam - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) μ).mulVecLin)) = 1) ∧
      Matrix.IsSimilar (asymToyHam g lam)
        (Matrix.jordanNormalMatrix ![2, 2, 2] ![0, Real.sqrt α, -Real.sqrt α] (by decide)) := by
  obtain ⟨g, hg, lam, hlam, α, hα, hfac⟩ := exists_ep6_confluence_params
  set H := asymToyHam g lam
  set s := Real.sqrt α
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hα
  have hs_sq : s ^ 2 = α := Real.sq_sqrt hα.le
  have h0s : (0 : ℝ) ≠ s := ne_of_lt hs_pos
  have h0ms : (0 : ℝ) ≠ -s := by linarith
  have hsms : s ≠ -s := by linarith
  have hcp : H.charpoly =
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C s) ^ 2 *
        (Polynomial.X - Polynomial.C (-s)) ^ 2 := by
    apply Polynomial.funext; intro E
    rw [charpoly_asymToyHam hlam.1.le E, hfac E]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_C]
    calc E ^ 2 * (E ^ 2 - α) ^ 2 = E ^ 2 * (E ^ 2 - s ^ 2) ^ 2 := by rw [hs_sq]
      _ = E ^ 2 * (E - s) ^ 2 * (E - -s) ^ 2 := by ring
  have hker : ∀ μ ∈ ({0, s, -s} : Finset ℝ),
      Module.finrank ℝ
        (LinearMap.ker ((H - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) μ).mulVecLin)) = 1 := by
    intro μ hμ
    refine finrank_ker_asymToyHam_sub_eq_one_of_eval_zero hlam.1 ?_
    rw [hcp]; simp only [Finset.mem_insert, Finset.mem_singleton] at hμ
    rcases hμ with rfl | rfl | rfl <;> simp
  obtain ⟨p, r, μ, hsum, hr_pos, hsim⟩ :=
    Matrix.exists_isSimilar_jordanNormalMatrix_of_iSup_maxGenEigenspace_eq_top H
      (iSup_maxGenEigenspace_eq_top_of_ep6_confluence hα hcp)
  set J := Matrix.jordanNormalMatrix r μ hsum
  have hμ_inj : Function.Injective μ := by
    intro i j hij
    have hcard : Finset.card (Finset.univ.filter (fun k : Fin p ↦ μ k = μ j)) ≤ 1 := by
      rw [← Matrix.finrank_ker_jordanNormalMatrix_sub r μ hsum hr_pos (μ j),
        ← pow_one (J - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) (μ j)),
        ← hsim.finrank_ker_sub_pow_eq (μ j) 1, pow_one]
      exact finrank_ker_asymToyHam_sub_le_one hlam.1 (μ j)
    have hle := Finset.card_le_card (s := {i, j}) (t := Finset.univ.filter (fun k ↦ μ k = μ j))
      (fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hk with rfl | rfl <;> simp [hij])
    by_contra hne; rw [Finset.card_pair hne] at hle; omega
  have hJ_cp : J.charpoly = ∏ i : Fin p, (Polynomial.X - Polynomial.C (μ i)) ^ (r i) := by
    rw [Matrix.charpoly_of_isUpperTriangular J
      (Matrix.isUpperTriangular_jordanNormalMatrix r μ hsum)]
    have hprod : (∏ a : Fin 6, (Polynomial.X - Polynomial.C (J a a))) =
        ∏ x : Σ i : Fin p, Fin (r i),
          (Polynomial.X - Polynomial.C (J (Fin.cast hsum (finSigmaFinEquiv x))
            (Fin.cast hsum (finSigmaFinEquiv x)))) :=
      (Fintype.prod_equiv (finSigmaFinEquiv.trans (finCongr hsum)) _ _ (fun _ ↦ rfl)).symm
    rw [hprod, Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [J, Matrix.jordanNormalMatrix_apply_same]
  have hcp_eq : ∏ i : Fin p, (Polynomial.X - Polynomial.C (μ i)) ^ (r i) =
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C s) ^ 2 *
        (Polynomial.X - Polynomial.C (-s)) ^ 2 := by
    rw [← hJ_cp, ← hsim.charpoly_eq, hcp]
  have hex_idx {ν : ℝ} (hν : ν = 0 ∨ ν = s ∨ ν = -s) : ∃ i : Fin p, μ i = ν := by
    have hev0 : (∏ i : Fin p, (Polynomial.X - Polynomial.C (μ i)) ^ (r i)).eval ν = 0 := by
      rw [hcp_eq]; rcases hν with rfl | rfl | rfl <;> simp
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hev0
    obtain ⟨i, _, hi⟩ := hev0
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hi
    by_contra hne
    push Not at hne
    exact pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm (hne i))) hi
  obtain ⟨i0, hi0_μ⟩ := hex_idx (Or.inl rfl)
  obtain ⟨i1, hi1_μ⟩ := hex_idx (Or.inr (Or.inl rfl))
  obtain ⟨i2, hi2_μ⟩ := hex_idx (Or.inr (Or.inr rfl))
  have h01 : i0 ≠ i1 := fun h ↦ h0s (hi0_μ.symm.trans ((congrArg μ h).trans hi1_μ))
  have h02 : i0 ≠ i2 := fun h ↦ h0ms (hi0_μ.symm.trans ((congrArg μ h).trans hi2_μ))
  have h12 : i1 ≠ i2 := fun h ↦ hsms (hi1_μ.symm.trans ((congrArg μ h).trans hi2_μ))
  have hcop_sub {a b : ℝ} (hab : a ≠ b) :
      IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
    refine ⟨Polynomial.C ((b - a)⁻¹), -Polynomial.C ((b - a)⁻¹), ?_⟩
    have hdiff : (Polynomial.X - Polynomial.C a) - (Polynomial.X - Polynomial.C b) =
        Polynomial.C (b - a) := by simp
    calc Polynomial.C ((b - a)⁻¹) * (Polynomial.X - Polynomial.C a) +
          -Polynomial.C ((b - a)⁻¹) * (Polynomial.X - Polynomial.C b)
        = Polynomial.C ((b - a)⁻¹) *
            ((Polynomial.X - Polynomial.C a) - (Polynomial.X - Polynomial.C b)) := by ring
      _ = Polynomial.C ((b - a)⁻¹ * (b - a)) := by rw [hdiff, ← map_mul]
      _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), map_one]
  have hker_le2 {ν : ℝ} (hν : ν = 0 ∨ ν = s ∨ ν = -s) :
      Module.finrank ℝ (LinearMap.ker
        (((H - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) ν) ^ 3).mulVecLin)) ≤
      Module.finrank ℝ (LinearMap.ker
        (((H - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) ν) ^ 2).mulVecLin)) := by
    refine Submodule.finrank_mono fun v hv ↦ ?_
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    obtain ⟨Q, hQ_cop, hQ_cp⟩ : ∃ Q : ℝ[X],
        IsCoprime (Polynomial.X - Polynomial.C ν) Q ∧
          H.charpoly = (Polynomial.X - Polynomial.C ν) ^ 2 * Q := by
      rcases hν with rfl | rfl | rfl
      · refine ⟨(Polynomial.X - Polynomial.C s) ^ 2 * (Polynomial.X - Polynomial.C (-s)) ^ 2,
          IsCoprime.mul_right (hcop_sub h0s).pow_right (hcop_sub h0ms).pow_right, ?_⟩
        rw [hcp]; simp; ring
      · refine ⟨Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (-s)) ^ 2,
          IsCoprime.mul_right (by simpa using (hcop_sub h0s.symm).pow_right)
            (hcop_sub hsms).pow_right, ?_⟩
        rw [hcp]; ring
      · refine ⟨Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C s) ^ 2,
          IsCoprime.mul_right (by simpa using (hcop_sub h0ms.symm).pow_right)
            (hcop_sub hsms.symm).pow_right, ?_⟩
        rw [hcp]; ring
    obtain ⟨A, B, hAB⟩ := hQ_cop
    have hch := Matrix.aeval_self_charpoly H
    rw [hQ_cp, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hch
    have hev := congrArg (Polynomial.aeval H) hAB
    simp only [map_add, map_mul, map_sub, map_one, Polynomial.aeval_X, Polynomial.aeval_C] at hev
    have hmul := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ ↦
      M *ᵥ (((H - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) ν) ^ 2) *ᵥ v)) hev
    simp only [Matrix.add_mul, Matrix.add_mulVec, Matrix.one_mul, Matrix.mulVec_mulVec] at hmul
    have ht1 : (Polynomial.aeval H A * (H - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) ν) *
        (H - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) ν) ^ 2) *ᵥ v = 0 := by
      have : Polynomial.aeval H A * (H - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) ν) *
          (H - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) ν) ^ 2 =
          Polynomial.aeval H A * ((H - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) ν) ^ 3) := by
        rw [mul_assoc, ← pow_succ']
      rw [this, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    have ht2 : (Polynomial.aeval H B * Polynomial.aeval H Q *
        (H - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) ν) ^ 2) *ᵥ v = 0 := by
      have hcomm : Polynomial.aeval H Q * (H - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) ν) ^ 2 =
          (H - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) ν) ^ 2 * Polynomial.aeval H Q := by
        have hx : H - algebraMap ℝ (Matrix (Fin 6) (Fin 6) ℝ) ν =
            Polynomial.aeval H (Polynomial.X - Polynomial.C ν) := by simp
        rw [hx, ← map_pow, ← map_mul, mul_comm, map_mul]
      rw [mul_assoc, hcomm, hch, mul_zero, Matrix.zero_mulVec]
    rw [ht1, ht2, add_zero] at hmul
    exact hmul.symm
  have hr_le2 {i : Fin p} {ν : ℝ} (hi : μ i = ν) (hν : ν = 0 ∨ ν = s ∨ ν = -s) : r i ≤ 2 := by
    have h32 := hker_le2 hν
    rw [hsim.finrank_ker_sub_pow_eq ν 3, hsim.finrank_ker_sub_pow_eq ν 2,
      Matrix.finrank_ker_jordanNormalMatrix_sub_pow r μ hsum ν 3,
      Matrix.finrank_ker_jordanNormalMatrix_sub_pow r μ hsum ν 2,
      Finset.sum_eq_single i, Finset.sum_eq_single i] at h32
    · omega
    · intro k hk_mem hk
      exact False.elim (hk (hμ_inj ((Finset.mem_filter.mp hk_mem).2.trans hi.symm)))
    · intro hmem; exact False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
    · intro k hk_mem hk
      exact False.elim (hk (hμ_inj ((Finset.mem_filter.mp hk_mem).2.trans hi.symm)))
    · intro hmem; exact False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
  have hr0_le := hr_le2 hi0_μ (Or.inl rfl)
  have hr1_le := hr_le2 hi1_μ (Or.inr (Or.inl rfl))
  have hr2_le := hr_le2 hi2_μ (Or.inr (Or.inr rfl))
  let T : Finset (Fin p) := {i0, i1, i2}
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h02]
  have hT_univ : T = Finset.univ := by
    apply Finset.eq_univ_of_forall; intro i
    have hev := (congrArg (Polynomial.eval (μ i)) hcp_eq).symm
    rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [(hr_pos i).ne'])] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_C, mul_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      pow_eq_zero_iff, sub_eq_zero] at hev
    simp only [T, Finset.mem_insert, Finset.mem_singleton]
    rcases hev with (h | h) | h
    · exact Or.inl (hμ_inj (h.trans hi0_μ.symm))
    · exact Or.inr (Or.inl (hμ_inj (h.trans hi1_μ.symm)))
    · exact Or.inr (Or.inr (hμ_inj (h.trans hi2_μ.symm)))
  have hT_sum : ∑ i ∈ T, r i = 6 := by rw [hT_univ, hsum]
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12] at hT_sum
  have hi0_r : r i0 = 2 := by omega
  have hi1_r : r i1 = 2 := by omega
  have hi2_r : r i2 = 2 := by omega
  have hp3 : p = 3 := by
    have hcard := congrArg Finset.card hT_univ
    rw [Finset.card_univ, Fintype.card_fin, hT_card] at hcard; exact hcard.symm
  let f : Fin 3 → Fin p := ![i0, i1, i2]
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [f]
  let e : Fin 3 ≃ Fin p := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hp3]⟩)
  refine ⟨g, hg, lam, hlam, α, hα, h0s, h0ms, hsms, hker, hsim.trans ?_⟩
  refine Matrix.isSimilar_jordanNormalMatrix_equiv hsum (by decide) e.symm (fun i ↦ ?_) (fun i ↦ ?_)
  · obtain ⟨k, rfl⟩ := e.surjective i; rw [Equiv.symm_apply_apply]
    fin_cases k <;> simp [e, f, hi0_r, hi1_r, hi2_r]
  · obtain ⟨k, rfl⟩ := e.surjective i; rw [Equiv.symm_apply_apply]
    fin_cases k <;> simp [e, f, hi0_μ, hi1_μ, hi2_μ, s]

/-! ### 4. Conjecture 3, ordering at g = 1 / 5, and general partition classification -/

/-- Conjecture 3 of Znojil (`arXiv:2202.02554v1`, Section 6.3): on `(0, 1 / 5)`, the three `EP2`
merger curves `lam₀, lam₁, lam₂ : ℝ → ℝ` (where `lam₁` marks the central level merger at `E = 0` and
`lam₀ = lam₂` marks the symmetric outer pairwise mergers) are strictly decreasing functions into
`(-1, 0)` with `lam₁ g < lam₀ g = lam₂ g < 0` below a confluence threshold `g_c ∈ (0, 1 / 5)` and
`0 > lam₁ g > lam₀ g = lam₂ g` above `g_c`. -/
def Conjecture3 : Prop :=
  ∃ lam₀ lam₁ lam₂ : ℝ → ℝ,
    (∀ g ∈ Set.Ioo (0 : ℝ) (1 / 5),
      lam₀ g ∈ Set.Ioo (-1 : ℝ) 0 ∧ lam₁ g ∈ Set.Ioo (-1 : ℝ) 0 ∧ lam₂ g ∈ Set.Ioo (-1 : ℝ) 0) ∧
    (∀ g ∈ Set.Ioo (0 : ℝ) (1 / 5), asymToyCharpolyEval g (lam₁ g) 0 = 0) ∧
    (∀ g ∈ Set.Ioo (0 : ℝ) (1 / 5), ∃ u > 0, ∀ E : ℝ,
      asymToyCharpolyEval g (lam₀ g) E =
        (E ^ 2 - u) ^ 2 * (E ^ 2 + 2 * u + 35 * lam₀ g + g * (10 - g))) ∧
    (∀ g ∈ Set.Ioo (0 : ℝ) (1 / 5), lam₀ g = lam₂ g) ∧
    StrictAntiOn lam₀ (Set.Ioo (0 : ℝ) (1 / 5)) ∧
    StrictAntiOn lam₁ (Set.Ioo (0 : ℝ) (1 / 5)) ∧
    StrictAntiOn lam₂ (Set.Ioo (0 : ℝ) (1 / 5)) ∧
    ∃ g_c ∈ Set.Ioo (0 : ℝ) (1 / 5),
      (∀ g ∈ Set.Ioo (0 : ℝ) g_c, lam₁ g < lam₀ g ∧ lam₀ g = lam₂ g ∧ lam₂ g < 0) ∧
      (∀ g ∈ Set.Ioo g_c (1 / 5), 0 > lam₁ g ∧ lam₁ g > lam₀ g ∧ lam₀ g = lam₂ g)

/-- Definitional expansion of `Conjecture3`. -/
theorem conjecture3_def :
    Conjecture3 ↔
      ∃ lam₀ lam₁ lam₂ : ℝ → ℝ,
        (∀ g ∈ Set.Ioo (0 : ℝ) (1 / 5),
          lam₀ g ∈ Set.Ioo (-1 : ℝ) 0 ∧ lam₁ g ∈ Set.Ioo (-1 : ℝ) 0 ∧ lam₂ g ∈ Set.Ioo (-1 : ℝ) 0) ∧
        (∀ g ∈ Set.Ioo (0 : ℝ) (1 / 5), asymToyCharpolyEval g (lam₁ g) 0 = 0) ∧
        (∀ g ∈ Set.Ioo (0 : ℝ) (1 / 5), ∃ u > 0, ∀ E : ℝ,
          asymToyCharpolyEval g (lam₀ g) E =
            (E ^ 2 - u) ^ 2 * (E ^ 2 + 2 * u + 35 * lam₀ g + g * (10 - g))) ∧
        (∀ g ∈ Set.Ioo (0 : ℝ) (1 / 5), lam₀ g = lam₂ g) ∧
        StrictAntiOn lam₀ (Set.Ioo (0 : ℝ) (1 / 5)) ∧
        StrictAntiOn lam₁ (Set.Ioo (0 : ℝ) (1 / 5)) ∧
        StrictAntiOn lam₂ (Set.Ioo (0 : ℝ) (1 / 5)) ∧
        ∃ g_c ∈ Set.Ioo (0 : ℝ) (1 / 5),
          (∀ g ∈ Set.Ioo (0 : ℝ) g_c, lam₁ g < lam₀ g ∧ lam₀ g = lam₂ g ∧ lam₂ g < 0) ∧
          (∀ g ∈ Set.Ioo g_c (1 / 5), 0 > lam₁ g ∧ lam₁ g > lam₀ g ∧ lam₀ g = lam₂ g) :=
  Iff.rfl

private def cubicDisc (a b c : ℝ) : ℝ :=
  a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c - 27 * c ^ 2 + 18 * a * b * c

private theorem double_root_factor_of_cubicDisc_eq_zero {a b c : ℝ}
    (hdisc : cubicDisc a b c = 0) (hd : a ^ 2 - 3 * b ≠ 0) :
    let u := (9 * c - a * b) / (2 * (a ^ 2 - 3 * b))
    ∀ X : ℝ, X ^ 3 + a * X ^ 2 + b * X + c = (X - u) ^ 2 * (X + 2 * u + a) := by
  intro u X
  set d := 2 * (a ^ 2 - 3 * b)
  set n := 9 * c - a * b
  have hd_ne : d ≠ 0 := mul_ne_zero two_ne_zero hd
  have hid1 : 3 * n ^ 2 + 2 * a * n * d + b * d ^ 2 = -9 * cubicDisc a b c := by
    dsimp [n, d, cubicDisc]; ring
  have hid2 : 2 * n ^ 3 + a * n ^ 2 * d - c * d ^ 3 = (2 * a ^ 3 - 54 * c) * cubicDisc a b c := by
    dsimp [n, d, cubicDisc]; ring
  rw [hdisc, mul_zero] at hid1 hid2
  have h1 : 3 * u ^ 2 + 2 * a * u + b = 0 := by
    dsimp [u]; change 3 * (n / d) ^ 2 + 2 * a * (n / d) + b = 0
    field_simp [hd_ne]; linear_combination hid1
  have h2 : 2 * u ^ 3 + a * u ^ 2 - c = 0 := by
    dsimp [u]; change 2 * (n / d) ^ 3 + a * (n / d) ^ 2 - c = 0
    field_simp [hd_ne]; linear_combination hid2
  calc X ^ 3 + a * X ^ 2 + b * X + c
      = (X - u) ^ 2 * (X + 2 * u + a) + (3 * u ^ 2 + 2 * a * u + b) * X -
          (2 * u ^ 3 + a * u ^ 2 - c) := by ring
    _ = (X - u) ^ 2 * (X + 2 * u + a) := by rw [h1, h2]; ring

/-- At `g = 1 / 5`, there exist a central double-root parameter `lam₁ ∈ (-2 / 5, -39 / 100)`
(with `asymToyCharpolyEval (1 / 5) lam₁ 0 = 0`) and an outer double-root parameter
`lam₀ ∈ (-3 / 5, -11 / 20)` satisfying `-1 / 2 < lam₁` and `lam₀ < lam₁ < 0`. -/
theorem ordering_at_one_fifth :
    ∃ lam₁ ∈ Set.Ioo (-2 / 5 : ℝ) (-39 / 100),
      ∃ lam₀ ∈ Set.Ioo (-3 / 5 : ℝ) (-11 / 20),
        asymToyCharpolyEval (1 / 5) lam₁ 0 = 0 ∧
        (∃ u > 0, ∀ E : ℝ,
          asymToyCharpolyEval (1 / 5) lam₀ E =
            (E ^ 2 - u) ^ 2 * (E ^ 2 + 2 * u + 35 * lam₀ + (1 / 5) * (10 - 1 / 5))) ∧
        -1 / 2 < lam₁ ∧ lam₀ < lam₁ ∧ lam₁ < 0 := by
  have hc0_cont : ContinuousOn (ep6C0 (1 / 5)) (Set.Icc (-2 / 5) (-39 / 100)) := by
    unfold ep6C0; fun_prop
  have hc0_neg : ep6C0 (1 / 5) (-2 / 5) < 0 := by dsimp [ep6C0]; norm_num
  have hc0_pos : 0 < ep6C0 (1 / 5) (-39 / 100) := by dsimp [ep6C0]; norm_num
  obtain ⟨lam₁, hlam₁_mem, hlam₁_root⟩ :=
    intermediate_value_Icc (by norm_num) hc0_cont ⟨hc0_neg.le, hc0_pos.le⟩
  have hlam₁_Ioo : lam₁ ∈ Set.Ioo (-2 / 5 : ℝ) (-39 / 100) := by
    refine ⟨?_, ?_⟩
    · by_contra hle; rw [le_antisymm (not_lt.mp hle) hlam₁_mem.1] at hlam₁_root; linarith
    · by_contra hge; rw [le_antisymm hlam₁_mem.2 (not_lt.mp hge)] at hlam₁_root; linarith
  let fDisc : ℝ → ℝ := fun lam ↦
    cubicDisc (ep6C2 (1 / 5) lam) (ep6C1 (1 / 5) lam) (ep6C0 (1 / 5) lam)
  have hf_cont : ContinuousOn fDisc (Set.Icc (-3 / 5) (-11 / 20)) := by
    unfold fDisc cubicDisc ep6C2 ep6C1 ep6C0; fun_prop
  have hf_pos : 0 < fDisc (-3 / 5) := by dsimp [fDisc, cubicDisc, ep6C2, ep6C1, ep6C0]; norm_num
  have hf_neg : fDisc (-11 / 20) < 0 := by dsimp [fDisc, cubicDisc, ep6C2, ep6C1, ep6C0]; norm_num
  obtain ⟨lam₀, hlam₀_mem, hlam₀_root⟩ :=
    intermediate_value_Icc' (by norm_num) hf_cont ⟨hf_neg.le, hf_pos.le⟩
  have hlam₀_Ioo : lam₀ ∈ Set.Ioo (-3 / 5 : ℝ) (-11 / 20) := by
    refine ⟨?_, ?_⟩
    · by_contra hle; rw [le_antisymm (not_lt.mp hle) hlam₀_mem.1] at hlam₀_root; linarith
    · by_contra hge; rw [le_antisymm hlam₀_mem.2 (not_lt.mp hge)] at hlam₀_root; linarith
  refine ⟨lam₁, hlam₁_Ioo, lam₀, hlam₀_Ioo, ?_, ?_,
    by linarith [hlam₁_Ioo.1], by linarith [hlam₀_Ioo.2, hlam₁_Ioo.1], by linarith [hlam₁_Ioo.2]⟩
  · rw [asymToyCharpolyEval_def]
    change 0 ^ 6 + ep6C2 (1 / 5) lam₁ * 0 ^ 4 + ep6C1 (1 / 5) lam₁ * 0 ^ 2 + ep6C0 (1 / 5) lam₁ = 0
    rw [hlam₁_root]; ring
  · set a := ep6C2 (1 / 5) lam₀
    set b := ep6C1 (1 / 5) lam₀
    set c := ep6C0 (1 / 5) lam₀
    have ha2_3b : 0 < a ^ 2 - 3 * b := by
      dsimp [a, b, ep6C2, ep6C1]; rcases hlam₀_Ioo with ⟨h1, h2⟩; nlinarith
    have hnum : 0 < 9 * c - a * b := by
      dsimp [a, b, c, ep6C2, ep6C1, ep6C0]; rcases hlam₀_Ioo with ⟨h1, h2⟩; nlinarith
    set u := (9 * c - a * b) / (2 * (a ^ 2 - 3 * b))
    refine ⟨u, div_pos hnum (mul_pos two_pos ha2_3b), fun E ↦ ?_⟩
    have hfac := double_root_factor_of_cubicDisc_eq_zero hlam₀_root ha2_3b.ne' (E ^ 2)
    rw [asymToyCharpolyEval_def]
    calc E ^ 6 + (35 * lam₀ + 1 / 5 * (10 - 1 / 5)) * E ^ 4 +
          (259 * lam₀ ^ 2 + 5 * (1 / 5) * (44 - 5 * (1 / 5)) * lam₀ +
            15 * (1 / 5) * (8 - 1 / 5)) * E ^ 2 +
          (225 * lam₀ ^ 3 + 1 / 5 * (450 - 64 * (1 / 5)) * lam₀ ^ 2 +
            5 * (1 / 5) * (120 - 19 * (1 / 5)) * lam₀ + 40 * (1 / 5) * (6 - 1 / 5))
        = (E ^ 2) ^ 3 + a * (E ^ 2) ^ 2 + b * (E ^ 2) + c := by
            dsimp [a, b, c, ep6C2, ep6C1, ep6C0]; ring
      _ = (E ^ 2 - u) ^ 2 * (E ^ 2 + 2 * u + a) := hfac
      _ = (E ^ 2 - u) ^ 2 * (E ^ 2 + 2 * u + 35 * lam₀ + (1 / 5) * (10 - 1 / 5)) := by
            dsimp [a, ep6C2]; ring

/-- **General Jordan-block partition classification at an EPN** (`arXiv:2202.02554v1`, Section 6.3,
Eq. `afora`): over an algebraically closed field `𝕜`, any `N × N` matrix `H` all of whose Jordan
blocks have size `≥ 2` (equivalently, every eigenvector extends to a Jordan chain of length `≥ 2`)
is similar to `Matrix.jordanNormalMatrix r η hsum` with `∑ j : Fin K, r j = N`, `∀ j, 2 ≤ r j`, and
`2 * K ≤ N` (hence `1 ≤ K ≤ N / 2` when `0 < N`); when `K = 1` it is similar to
`Matrix.upperJordanBlock N (η 0)`, and when `2 * K = N` every block has size `2`. -/
theorem ep_jordan_partition_classification {N : ℕ} {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜]
    (H : Matrix (Fin N) (Fin N) 𝕜)
    (hno1 : ∀ (ν : 𝕜) (v : Fin N → 𝕜), H *ᵥ v = ν • v →
      ∃ w : Fin N → 𝕜, (H - algebraMap 𝕜 (Matrix (Fin N) (Fin N) 𝕜) ν) *ᵥ w = v) :
    ∃ (K : ℕ) (r : Fin K → ℕ) (η : Fin K → 𝕜) (hsum : ∑ j, r j = N),
      (∀ j, 2 ≤ r j) ∧ 2 * K ≤ N ∧ (0 < N → 1 ≤ K ∧ K ≤ N / 2) ∧
      Matrix.IsSimilar H (Matrix.jordanNormalMatrix r η hsum) ∧
      (∀ hK : K = 1, Matrix.IsSimilar H (Matrix.upperJordanBlock N (η ⟨0, by omega⟩))) ∧
      (2 * K = N → ∀ j, r j = 2) := by
  obtain ⟨K, r, η, hsum, hr_pos, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix H
  have hr2 : ∀ j : Fin K, 2 ≤ r j := by
    intro j; by_contra hlt
    have hr1 : r j = 1 := by have := hr_pos j; omega
    let idx : Fin N := Fin.cast hsum (finSigmaFinEquiv ⟨j, ⟨0, hr_pos j⟩⟩)
    let e : Fin N → 𝕜 := Pi.single idx 1
    let J := Matrix.jordanNormalMatrix r η hsum
    have hJe : J *ᵥ e = η j • e := by
      ext a
      dsimp only [e]
      rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases ha : a = idx
      · subst ha; simp [J, idx]
      · simp only [ha, ↓reduceIte, mul_zero]
        let σ := finSigmaFinEquiv.trans (finCongr hsum)
        obtain ⟨⟨j', k'⟩, rfl⟩ := σ.surjective a
        by_cases hjj : j' = j
        · subst hjj
          have hk0 : (k' : ℕ) = 0 := by have := k'.isLt; omega
          have hk' : k' = ⟨0, hr_pos j'⟩ := Fin.ext hk0
          subst hk'; exact absurd rfl ha
        · dsimp [J]; exact Matrix.jordanNormalMatrix_apply_ne r η hsum hjj k' ⟨0, hr_pos j⟩
    obtain ⟨P, hP⟩ := hsim
    let v : Fin N → 𝕜 := P.inv *ᵥ e
    have hHv : H *ᵥ v = η j • v := by
      have h1 : P.val *ᵥ (H *ᵥ v) = P.val *ᵥ (η j • v) := by
        calc P.val *ᵥ (H *ᵥ v) = (P.val * H * P.inv) *ᵥ e := by
              dsimp [v]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = J *ᵥ e := by rw [hP]
          _ = η j • e := hJe
          _ = (P.val * P.inv) *ᵥ (η j • e) := by rw [P.val_inv, Matrix.one_mulVec]
          _ = P.val *ᵥ (η j • v) := by dsimp [v]; rw [← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
      simpa [Matrix.mulVec_mulVec] using congrArg (fun x ↦ P.inv *ᵥ x) h1
    obtain ⟨w, hw⟩ := hno1 (η j) v hHv
    have hJu : (J - algebraMap 𝕜 (Matrix (Fin N) (Fin N) 𝕜) (η j)) *ᵥ (P.val *ᵥ w) = e := by
      have hconj : P.val * (H - algebraMap 𝕜 (Matrix (Fin N) (Fin N) 𝕜) (η j)) * P.inv =
          J - algebraMap 𝕜 (Matrix (Fin N) (Fin N) 𝕜) (η j) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hP]
        congr 1
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, mul_one, P.val_inv]
      calc (J - algebraMap 𝕜 (Matrix (Fin N) (Fin N) 𝕜) (η j)) *ᵥ (P.val *ᵥ w)
          = (P.val * (H - algebraMap 𝕜 (Matrix (Fin N) (Fin N) 𝕜) (η j)) * P.inv) *ᵥ
              (P.val *ᵥ w) := by rw [hconj]
        _ = P.val *ᵥ ((H - algebraMap 𝕜 (Matrix (Fin N) (Fin N) 𝕜) (η j)) *ᵥ w) := by
              simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = P.val *ᵥ (P.inv *ᵥ e) := by rw [hw]
        _ = e := by simp [Matrix.mulVec_mulVec]
    have hrow := congrFun hJu idx
    rw [Matrix.mulVec, dotProduct] at hrow
    have hzero : ∑ b : Fin N,
        (J - algebraMap 𝕜 (Matrix (Fin N) (Fin N) 𝕜) (η j)) idx b * (P.val *ᵥ w) b = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      let σ := finSigmaFinEquiv.trans (finCongr hsum)
      obtain ⟨⟨j', k'⟩, rfl⟩ := σ.surjective b
      simp only [Matrix.sub_apply, Matrix.algebraMap_matrix_apply]
      by_cases hjj : j = j'
      · subst hjj
        have hk0 : (k' : ℕ) = 0 := by have := k'.isLt; omega
        have hk' : k' = ⟨0, hr_pos j⟩ := Fin.ext hk0
        subst hk'; dsimp [J, idx, σ]
        change (Matrix.jordanNormalMatrix r η hsum
            (Fin.cast hsum (finSigmaFinEquiv ⟨j, ⟨0, hr_pos j⟩⟩))
            (Fin.cast hsum (finSigmaFinEquiv ⟨j, ⟨0, hr_pos j⟩⟩)) - _) * _ = 0
        rw [Matrix.jordanNormalMatrix_apply_same, Matrix.upperJordanBlock_apply_diag]; simp
      · have hne : idx ≠ σ ⟨j', k'⟩ := fun h ↦ hjj (congrArg Sigma.fst (σ.injective h))
        have hjne : J idx (σ ⟨j', k'⟩) = 0 :=
          Matrix.jordanNormalMatrix_apply_ne r η hsum hjj ⟨0, hr_pos j⟩ k'
        rw [hjne]
        simp [hne]
    rw [hzero] at hrow; simp [e] at hrow
  have h2K : 2 * K ≤ N := by
    calc 2 * K = ∑ _j : Fin K, 2 := by simp [mul_comm]
      _ ≤ ∑ j : Fin K, r j := Finset.sum_le_sum fun j _ ↦ hr2 j
      _ = N := hsum
  refine ⟨K, r, η, hsum, hr2, h2K, fun hN ↦ ⟨?_, by omega⟩, hsim, fun hK ↦ ?_, fun hmax j ↦ ?_⟩
  · by_contra hK0; have hKeq : K = 0 := by omega
    subst hKeq; simp at hsum; omega
  · subst hK; exact hsim.trans (Matrix.isSimilar_jordanNormalMatrix_fin_one r η hsum)
  · by_contra hne
    have hgt : 2 < r j := by have := hr2 j; omega
    have hlt_sum : ∑ i : Fin K, 2 < ∑ i : Fin K, r i :=
      Finset.sum_lt_sum (fun i _ ↦ hr2 i) ⟨j, Finset.mem_univ j, hgt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum] at hlt_sum
    omega

end Papers.arxiv_2202_02554
