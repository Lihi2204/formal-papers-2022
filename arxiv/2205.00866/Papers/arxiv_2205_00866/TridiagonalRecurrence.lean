module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Bao Liu, Lu-Lu Fang, Qian Zheng,
   Xin-Bei Peng, "The Laplacians, Kirchhoff index and complexity of linear M\"obius and cylinder
   octagonal-quadrilateral networks", arXiv:2205.00866 (v1), https://arxiv.org/abs/2205.00866.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SymmetricEigenPoly
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Periodic Tridiagonal Determinant Recurrences and Reciprocal Eigenvalue Sums

This module formalizes under standard Lean axioms the 4-periodic tridiagonal determinant
recurrences, deleted principal minor evaluations, characteristic-polynomial linear coefficients,
and Vieta reciprocal-eigenvalue sums for the signed-corner `(4n) × (4n)` symmetric tridiagonal
matrices governing the anti-symmetric/symmetric Laplacian blocks of linear Möbius and cylinder
octagonal-quadrilateral networks.

## Main declarations

- `Papers.arxiv_2205_00866.muVal`, `Papers.arxiv_2205_00866.nuVal`: the conjugate quadratic
  units `15 + 4√14` and `15 - 4√14`, together with `muVal_add_nuVal`, `muVal_sub_nuVal`,
  `muVal_mul_nuVal`, `nuVal_pos`, `nuVal_lt_one`, `one_lt_muVal`, `muVal_pow_mul_nuVal_pow`,
  `muVal_pow_sub_nuVal_pow_pos`, `muVal_pow_add_nuVal_pow_add_two_pos`, and
  `muVal_pow_add_nuVal_pow_sub_two_pos`.
- `Papers.arxiv_2205_00866.symTridiag`, `Papers.arxiv_2205_00866.diagS1`,
  `Papers.arxiv_2205_00866.diagS2`, `Papers.arxiv_2205_00866.tridiagS1`,
  `Papers.arxiv_2205_00866.tridiagS2`, `Papers.arxiv_2205_00866.qDet`,
  `Papers.arxiv_2205_00866.qPrimeDet`: general `-1`-off-diagonal symmetric tridiagonal matrices,
  two-step top/bottom determinant recurrences (`det_symTridiag_add_two_top`,
  `det_symTridiag_add_two`), 4-periodic diagonal sequences `[4, 2, 2, 4]` and `[2, 2, 4, 4]`, and
  closed-form Binet formulas `qDet_eq_closedForm` and `qPrimeDet_eq_closedForm`.
- `Papers.arxiv_2205_00866.periodicLapS`, `Papers.arxiv_2205_00866.isHermitian_periodicLapS`,
  `Papers.arxiv_2205_00866.det_periodicLapS_eq_qDet_sub_qPrimeDet`,
  `Papers.arxiv_2205_00866.det_periodicLapS_one`,
  `Papers.arxiv_2205_00866.det_periodicLapS_neg_one`: the `(4n) × (4n)` signed-corner periodic
  tridiagonal matrix with corner parameter `s ∈ {1, -1}` (`s = 1` for Möbius `L_S`, `s = -1` for
  cylinder `L'_S`) and its closed-form determinants `μ^n + ν^n + 2` and `μ^n + ν^n - 2`.
- `Papers.arxiv_2205_00866.periodicMinor`,
  `Papers.arxiv_2205_00866.det_minor_periodicLapS_mod_three`,
  `Papers.arxiv_2205_00866.det_minor_periodicLapS_mod_zero`,
  `Papers.arxiv_2205_00866.det_minor_periodicLapS_mod_one`,
  `Papers.arxiv_2205_00866.det_minor_periodicLapS_mod_two`,
  `Papers.arxiv_2205_00866.neg_one_pow_mul_charpoly_coeff_one_periodicLapS`: exact `(4n - 1)`
  deleted principal minors across all four modulo-`4` residue classes and their sum as the signed
  linear coefficient `(-1)^(4n - 1) b_{4n - 1}` of the characteristic polynomial.
- `Papers.arxiv_2205_00866.sum_inv_eigenvalues_periodicLapS_eq_div_det`,
  `Papers.arxiv_2205_00866.sum_inv_eigenvalues_periodicLapS_one`,
  `Papers.arxiv_2205_00866.sum_inv_eigenvalues_periodicLapS_neg_one`,
  `Papers.arxiv_2205_00866.eq3_11_minus_two_discrepancy_n_one`: Vieta's reciprocal-eigenvalue sum
  identity and explicit closed forms for both `s = 1` and `s = -1`.

## Source correspondence

Corresponds to `arXiv:2205.00866v1`, Section 3:
- Characteristic roots `μ, ν`: `muVal`, `nuVal`, `muVal_add_nuVal`, `muVal_mul_nuVal`.
- Claim 1 and Equation (3.9): `qDet`, `qDet_four_periodic_system`, `qDet_mod_zero`,
  `qDet_mod_one`, `qDet_mod_two`, `qDet_mod_three`, `qDet_eq_closedForm`.
- Claim 2: `qPrimeDet`, `qPrimeDet_mod_zero`, `qPrimeDet_mod_one`, `qPrimeDet_mod_two`,
  `qPrimeDet_mod_three`, `qPrimeDet_eq_closedForm`.
- Claim 3 and Theorem 3.3 determinant of `L'_S`: `det_periodicLapS_eq_qDet_sub_qPrimeDet`,
  `det_periodicLapS_one`, `det_periodicLapS_neg_one`.
- Claim 4 (Cases 1–4): `periodicMinor`, `det_minor_periodicLapS_mod_three`,
  `det_minor_periodicLapS_mod_zero`, `det_minor_periodicLapS_mod_one`,
  `det_minor_periodicLapS_mod_two`, `neg_one_pow_mul_charpoly_coeff_one_periodicLapS`.
- Lemma 3.1 and Equation (3.8): `sum_inv_eigenvalues_periodicLapS_eq_div_det`,
  `sum_inv_eigenvalues_periodicLapS_one`, `sum_inv_eigenvalues_periodicLapS_neg_one`.

## Formalization Notes

In `arXiv:2205.00866v1`, Section 3, Equation (3.11) on line 618 writes `μ^n + ν^n - 2` in the
denominator of `∑_{j=1}^{4n} 1 / β_j` for `L_S`, whereas Claim 3 (line 473) proved
`det L_S = μ^n + ν^n + 2` (and Theorem 3.2 immediately uses `+ 2` on lines 624 and 631–632). For
`n = 1`, the true reciprocal-eigenvalue sum of `L_S` is `9 / 4`, whereas the `- 2` formula gives
`18 / 7 ≠ 9 / 4`; see `eq3_11_minus_two_discrepancy_n_one` and
`sum_inv_eigenvalues_periodicLapS_one`.
-/

@[expose] public section

namespace Papers.arxiv_2205_00866

section CharacteristicRoots

/-- Larger quadratic root `15 + 4√14` of the characteristic polynomial `x² - 30x + 1`. -/
noncomputable def muVal : ℝ := 15 + 4 * Real.sqrt 14

/-- Smaller quadratic root `15 - 4√14` of the characteristic polynomial `x² - 30x + 1`. -/
noncomputable def nuVal : ℝ := 15 - 4 * Real.sqrt 14

/-- Definitional unfolding of `muVal`. -/
theorem muVal_def : muVal = 15 + 4 * Real.sqrt 14 := rfl

/-- Definitional unfolding of `nuVal`. -/
theorem nuVal_def : nuVal = 15 - 4 * Real.sqrt 14 := rfl

/-- The trace identity `muVal + nuVal = 30`. -/
theorem muVal_add_nuVal : muVal + nuVal = 30 := by
  rw [muVal, nuVal]; ring

/-- The difference identity `muVal - nuVal = 8√14`. -/
theorem muVal_sub_nuVal : muVal - nuVal = 8 * Real.sqrt 14 := by
  rw [muVal, nuVal]; ring

/-- The norm identity `muVal * nuVal = 1`. -/
theorem muVal_mul_nuVal : muVal * nuVal = 1 := by
  have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  rw [muVal, nuVal]
  linear_combination -16 * h14

private lemma seven_halves_lt_sqrt_fourteen : (7 / 2 : ℝ) < Real.sqrt 14 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14), Real.sqrt_nonneg 14]

private lemma sqrt_fourteen_lt_fifteen_fourths : Real.sqrt 14 < 15 / 4 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14), Real.sqrt_nonneg 14]

/-- Strict positivity of `nuVal = 15 - 4√14`. -/
theorem nuVal_pos : 0 < nuVal := by
  rw [nuVal]; linarith [sqrt_fourteen_lt_fifteen_fourths]

/-- The conjugate root `nuVal` is strictly less than `1`. -/
theorem nuVal_lt_one : nuVal < 1 := by
  rw [nuVal]; linarith [seven_halves_lt_sqrt_fourteen]

/-- The dominant root `muVal` exceeds `29`. -/
theorem twenty_nine_lt_muVal : 29 < muVal := by
  rw [muVal]; linarith [seven_halves_lt_sqrt_fourteen]

/-- The dominant root `muVal` is strictly greater than `1`. -/
theorem one_lt_muVal : 1 < muVal := by linarith [twenty_nine_lt_muVal]

/-- Strict positivity of `muVal`. -/
theorem muVal_pos : 0 < muVal := by linarith [one_lt_muVal]

/-- Product of `n`-th powers of `muVal` and `nuVal` equals `1`. -/
theorem muVal_pow_mul_nuVal_pow (n : ℕ) : muVal ^ n * nuVal ^ n = 1 := by
  rw [← mul_pow, muVal_mul_nuVal, one_pow]

/-- For every `n ≥ 1`, `muVal ^ n - nuVal ^ n` is strictly positive. -/
theorem muVal_pow_sub_nuVal_pow_pos {n : ℕ} (hn : 1 ≤ n) : 0 < muVal ^ n - nuVal ^ n := by
  have hnu : nuVal ^ n < 1 := pow_lt_one₀ nuVal_pos.le nuVal_lt_one (by omega)
  have hmu : 1 < muVal ^ n := one_lt_pow₀ one_lt_muVal (by omega)
  linarith

/-- For every natural number `n`, `muVal ^ n + nuVal ^ n + 2` is strictly positive. -/
theorem muVal_pow_add_nuVal_pow_add_two_pos (n : ℕ) : 0 < muVal ^ n + nuVal ^ n + 2 := by
  linarith [pow_pos muVal_pos n, pow_pos nuVal_pos n]

/-- For every `n ≥ 1`, `muVal ^ n + nuVal ^ n - 2` is strictly positive. -/
theorem muVal_pow_add_nuVal_pow_sub_two_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < muVal ^ n + nuVal ^ n - 2 := by
  have hprod : muVal ^ n * nuVal ^ n = 1 := muVal_pow_mul_nuVal_pow n
  have hnu : 0 < nuVal ^ n := pow_pos nuVal_pos n
  have hmu : 1 < muVal ^ n := one_lt_pow₀ one_lt_muVal (by omega)
  have hpos : 0 < nuVal ^ n * (muVal ^ n - 1) ^ 2 := mul_pos hnu (sq_pos_of_pos (by linarith))
  have hident : muVal ^ n + nuVal ^ n - 2 = nuVal ^ n * (muVal ^ n - 1) ^ 2 := by
    linear_combination (2 - muVal ^ n) * hprod
  linarith

private lemma muVal_pow_pred_eq {n : ℕ} (hn : 1 ≤ n) :
    muVal ^ (n - 1) = muVal ^ n * nuVal := by
  have hn' : n = n - 1 + 1 := (Nat.sub_add_cancel hn).symm
  conv_rhs => rw [hn', pow_succ, mul_assoc, muVal_mul_nuVal, mul_one]

private lemma nuVal_pow_pred_eq {n : ℕ} (hn : 1 ≤ n) :
    nuVal ^ (n - 1) = nuVal ^ n * muVal := by
  have hn' : n = n - 1 + 1 := (Nat.sub_add_cancel hn).symm
  conv_rhs => rw [hn', pow_succ, mul_assoc, mul_comm nuVal muVal, muVal_mul_nuVal, mul_one]

private lemma expand_muVal_succ (a b : ℝ) (k : ℕ) :
    (a + b * Real.sqrt 14) * muVal ^ (k + 1) =
      ((15 * a + 56 * b) + (4 * a + 15 * b) * Real.sqrt 14) * muVal ^ k := by
  have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  rw [pow_succ, muVal]
  linear_combination 4 * b * (15 + 4 * Real.sqrt 14) ^ k * h14

private lemma expand_nuVal_succ (a b : ℝ) (k : ℕ) :
    (a - b * Real.sqrt 14) * nuVal ^ (k + 1) =
      ((15 * a + 56 * b) - (4 * a + 15 * b) * Real.sqrt 14) * nuVal ^ k := by
  have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  rw [pow_succ, nuVal]
  linear_combination 4 * b * (15 - 4 * Real.sqrt 14) ^ k * h14

private lemma expand_muVal_pred (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (a + b * Real.sqrt 14) * muVal ^ (n - 1) =
      ((15 * a - 56 * b) + (-4 * a + 15 * b) * Real.sqrt 14) * muVal ^ n := by
  have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  rw [muVal_pow_pred_eq hn, nuVal]
  linear_combination -4 * b * muVal ^ n * h14

private lemma expand_nuVal_pred (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (a - b * Real.sqrt 14) * nuVal ^ (n - 1) =
      ((15 * a - 56 * b) - (-4 * a + 15 * b) * Real.sqrt 14) * nuVal ^ n := by
  have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  rw [nuVal_pow_pred_eq hn, muVal]
  linear_combination -4 * b * nuVal ^ n * h14

end CharacteristicRoots

section PrincipalTridiagonal

/-- Symmetric `j × j` tridiagonal matrix with diagonal entries `i ↦ d i.val` and `-1` on the
superdiagonal and subdiagonal. -/
noncomputable def symTridiag (d : ℕ → ℝ) (j : ℕ) : Matrix (Fin j) (Fin j) ℝ :=
  Matrix.of fun i k ↦
    if i = k then d i.val
    else if i.val + 1 = k.val ∨ k.val + 1 = i.val then -1
    else 0

/-- Definitional unfolding of `symTridiag`. -/
theorem symTridiag_def (d : ℕ → ℝ) (j : ℕ) :
    symTridiag d j =
      Matrix.of fun i k ↦
        if i = k then d i.val
        else if i.val + 1 = k.val ∨ k.val + 1 = i.val then -1
        else 0 := rfl

@[simp, grind =]
theorem symTridiag_apply (d : ℕ → ℝ) (j : ℕ) (i k : Fin j) :
    symTridiag d j i k =
      if i = k then d i.val
      else if i.val + 1 = k.val ∨ k.val + 1 = i.val then -1
      else 0 := rfl

private lemma symTridiag_congr {d₁ d₂ : ℕ → ℝ} {j : ℕ} (h : ∀ r < j, d₁ r = d₂ r) :
    symTridiag d₁ j = symTridiag d₂ j := by
  ext i k
  simp only [symTridiag_apply]
  split_ifs with hik
  · exact h i.val i.isLt
  · rfl
  · rfl

private lemma symTridiag_heq_det {d₁ d₂ : ℕ → ℝ} {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (hd : ∀ r < m₁, d₁ r = d₂ r) :
    (symTridiag d₁ m₁).det = (symTridiag d₂ m₂).det := by
  subst hm
  rw [symTridiag_congr hd]

/-- The `0 × 0` symmetric tridiagonal matrix has determinant `1`. -/
theorem det_symTridiag_zero (d : ℕ → ℝ) : (symTridiag d 0).det = 1 :=
  Matrix.det_fin_zero

/-- The `1 × 1` symmetric tridiagonal matrix has determinant `d 0`. -/
theorem det_symTridiag_one (d : ℕ → ℝ) : (symTridiag d 1).det = d 0 := by
  rw [Matrix.det_fin_one]; simp

/-- Top-row Laplace determinant recurrence for `symTridiag d (j + 2)`. -/
theorem det_symTridiag_add_two_top (d : ℕ → ℝ) (j : ℕ) :
    (symTridiag d (j + 2)).det =
      d 0 * (symTridiag (fun k ↦ d (k + 1)) (j + 1)).det -
        (symTridiag (fun k ↦ d (k + 2)) j).det := by
  change (symTridiag d (j + 1 + 1)).det =
    d 0 * (symTridiag (fun k ↦ d (k + 1)) (j + 1)).det -
      (symTridiag (fun k ↦ d (k + 2)) j).det
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : ∑ x : Fin j, (-1 : ℝ) ^ (x.succ.succ : ℕ) * symTridiag d (j + 1 + 1) 0 x.succ.succ *
      ((symTridiag d (j + 1 + 1)).submatrix Fin.succ x.succ.succ.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have h0 : symTridiag d (j + 1 + 1) 0 x.succ.succ = 0 := by
      have hz : ((0 : Fin (j + 1 + 1)) : ℕ) = 0 := rfl
      simp only [symTridiag_apply, Fin.ext_iff, hz, Fin.val_succ]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [h0, mul_zero, zero_mul]
  rw [htail, add_zero]
  have hm0 : (symTridiag d (j + 1 + 1)).submatrix Fin.succ (0 : Fin (j + 1 + 1)).succAbove =
      symTridiag (fun k ↦ d (k + 1)) (j + 1) := by
    ext r c
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, symTridiag_apply, Fin.ext_iff,
      Fin.val_succ]
    split_ifs <;> first | rfl | omega
  let B := (symTridiag d (j + 1 + 1)).submatrix Fin.succ (1 : Fin (j + 1 + 1)).succAbove
  have hsa0 : (1 : Fin (j + 1 + 1)).succAbove 0 = 0 := by
    apply Fin.ext; simp [Fin.succAbove]
  have hB : B.det = -(symTridiag (fun k ↦ d (k + 2)) j).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hBtail : ∑ x : Fin j, (-1 : ℝ) ^ (x.succ : ℕ) * B x.succ 0 *
        (B.submatrix x.succ.succAbove Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hB0 : B x.succ 0 = 0 := by
        have hz : ((0 : Fin (j + 1 + 1)) : ℕ) = 0 := rfl
        simp only [B, Matrix.submatrix_apply, hsa0, symTridiag_apply, Fin.ext_iff, Fin.val_succ, hz]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hB0, mul_zero, zero_mul]
    rw [hBtail, add_zero]
    have hB00 : B 0 0 = -1 := by simp [B, hsa0, symTridiag_apply]
    have hBsub : B.submatrix (0 : Fin (j + 1)).succAbove Fin.succ =
        symTridiag (fun k ↦ d (k + 2)) j := by
      ext r c
      have hsac : (1 : Fin (j + 1 + 1)).succAbove c.succ = c.succ.succ := by
        apply Fin.ext; simp [Fin.succAbove, Fin.lt_def]
      simp only [B, Matrix.submatrix_apply, Fin.succAbove_zero, hsac, symTridiag_apply,
        Fin.ext_iff, Fin.val_succ]
      split_ifs <;> first | rfl | omega
    rw [hB00, hBsub]
    simp only [Fin.val_zero, pow_zero]
    ring
  have ha00 : symTridiag d (j + 1 + 1) 0 0 = d 0 := by simp [symTridiag_apply]
  have ha01 : symTridiag d (j + 1 + 1) 0 1 = -1 := by simp [symTridiag_apply]
  have h1 : (Fin.succ (0 : Fin (j + 1))) = (1 : Fin (j + 1 + 1)) := rfl
  rw [h1, ha00, ha01, hm0]
  change (-1 : ℝ) ^ (0 : ℕ) * d 0 * (symTridiag (fun k ↦ d (k + 1)) (j + 1)).det +
      (-1 : ℝ) ^ ((1 : Fin (j + 1 + 1)) : ℕ) * (-1) * B.det = _
  rw [hB]
  simp only [pow_zero, Fin.val_one, pow_one]
  ring

private lemma det_symTridiag_rev (d : ℕ → ℝ) (m : ℕ) :
    (symTridiag (fun r ↦ d (m - 1 - r)) m).det = (symTridiag d m).det := by
  have hsub : (symTridiag d m).submatrix Fin.revPerm Fin.revPerm =
      symTridiag (fun r ↦ d (m - 1 - r)) m := by
    ext i k
    simp only [Matrix.submatrix_apply, Fin.revPerm_apply, symTridiag_apply, Fin.rev_inj,
      Fin.val_rev]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  rw [← hsub]
  exact Matrix.det_reindex_self Fin.revPerm.symm (symTridiag d m)

/-- Bottom-row two-step Laplace determinant recurrence for `symTridiag d (j + 2)`. -/
theorem det_symTridiag_add_two (d : ℕ → ℝ) (j : ℕ) :
    (symTridiag d (j + 2)).det =
      d (j + 1) * (symTridiag d (j + 1)).det - (symTridiag d j).det := by
  let d' : ℕ → ℝ := fun r ↦ d (j + 1 - r)
  have htop := det_symTridiag_add_two_top d' j
  have h0 : symTridiag d' (j + 2) = symTridiag (fun r ↦ d ((j + 2) - 1 - r)) (j + 2) :=
    symTridiag_congr fun r _ ↦ rfl
  have h1 : symTridiag (fun k ↦ d' (k + 1)) (j + 1) =
      symTridiag (fun r ↦ d ((j + 1) - 1 - r)) (j + 1) :=
    symTridiag_congr fun r _ ↦ congrArg d (by omega)
  have h2 : symTridiag (fun k ↦ d' (k + 2)) j = symTridiag (fun r ↦ d (j - 1 - r)) j :=
    symTridiag_congr fun r _ ↦ congrArg d (by omega)
  rw [h0, det_symTridiag_rev, h1, det_symTridiag_rev, h2, det_symTridiag_rev] at htop
  simpa [d'] using htop

/-- 4-periodic diagonal sequence `4, 2, 2, 4, ...` of the principal tridiagonal family `M_j`. -/
noncomputable def diagS1 (k : ℕ) : ℝ :=
  if k % 4 = 0 ∨ k % 4 = 3 then 4 else 2

/-- 4-periodic diagonal sequence `2, 2, 4, 4, ...` of the shifted tridiagonal family `M'_j`. -/
noncomputable def diagS2 (k : ℕ) : ℝ :=
  if k % 4 = 0 ∨ k % 4 = 1 then 2 else 4

/-- Definitional unfolding of `diagS1`. -/
theorem diagS1_def (k : ℕ) : diagS1 k = if k % 4 = 0 ∨ k % 4 = 3 then 4 else 2 := rfl

/-- Definitional unfolding of `diagS2`. -/
theorem diagS2_def (k : ℕ) : diagS2 k = if k % 4 = 0 ∨ k % 4 = 1 then 2 else 4 := rfl

/-- Shifting `diagS1` by one index yields `diagS2`. -/
theorem diagS2_eq_diagS1_succ (k : ℕ) : diagS2 k = diagS1 (k + 1) := by
  simp only [diagS1, diagS2]
  split_ifs <;> first | rfl | omega

private lemma diagS1_congr_mod {a b : ℕ} (h : a % 4 = b % 4) : diagS1 a = diagS1 b := by
  simp only [diagS1, h]

/-- Leading `j × j` principal tridiagonal submatrix `M_j` with diagonal `diagS1`. -/
noncomputable def tridiagS1 (j : ℕ) : Matrix (Fin j) (Fin j) ℝ :=
  symTridiag diagS1 j

/-- Leading `j × j` principal tridiagonal submatrix `M'_j` with diagonal `diagS2`. -/
noncomputable def tridiagS2 (j : ℕ) : Matrix (Fin j) (Fin j) ℝ :=
  symTridiag diagS2 j

/-- Definitional unfolding of `tridiagS1`. -/
theorem tridiagS1_def (j : ℕ) : tridiagS1 j = symTridiag diagS1 j := rfl

/-- Definitional unfolding of `tridiagS2`. -/
theorem tridiagS2_def (j : ℕ) : tridiagS2 j = symTridiag diagS2 j := rfl

/-- Determinant sequence `q_j = det M_j` of `tridiagS1 j`. -/
noncomputable def qDet (j : ℕ) : ℝ := (tridiagS1 j).det

/-- Determinant sequence `q'_j = det M'_j` of `tridiagS2 j`. -/
noncomputable def qPrimeDet (j : ℕ) : ℝ := (tridiagS2 j).det

/-- Definitional unfolding of `qDet`. -/
theorem qDet_def (j : ℕ) : qDet j = (tridiagS1 j).det := rfl

/-- Definitional unfolding of `qPrimeDet`. -/
theorem qPrimeDet_def (j : ℕ) : qPrimeDet j = (tridiagS2 j).det := rfl

/-- Two-step recurrence for `qDet`. -/
theorem qDet_add_two (j : ℕ) : qDet (j + 2) = diagS1 (j + 1) * qDet (j + 1) - qDet j :=
  det_symTridiag_add_two diagS1 j

/-- Two-step recurrence for `qPrimeDet`. -/
theorem qPrimeDet_add_two (j : ℕ) :
    qPrimeDet (j + 2) = diagS2 (j + 1) * qPrimeDet (j + 1) - qPrimeDet j :=
  det_symTridiag_add_two diagS2 j

/-- Initial value `qDet 0 = 1`. -/
@[simp]
theorem qDet_zero : qDet 0 = 1 := det_symTridiag_zero diagS1

/-- Initial value `qDet 1 = 4`. -/
@[simp]
theorem qDet_one : qDet 1 = 4 := by rw [qDet, tridiagS1, det_symTridiag_one, diagS1]; norm_num

/-- Initial value `qDet 2 = 7`. -/
theorem qDet_two : qDet 2 = 7 := by rw [qDet_add_two 0, qDet_one, qDet_zero, diagS1]; norm_num

/-- Initial value `qDet 3 = 10`. -/
theorem qDet_three : qDet 3 = 10 := by rw [qDet_add_two 1, qDet_two, qDet_one, diagS1]; norm_num

/-- Initial value `qDet 4 = 33`. -/
theorem qDet_four : qDet 4 = 33 := by rw [qDet_add_two 2, qDet_three, qDet_two, diagS1]; norm_num

/-- Next four values `qDet 5 = 122`, `qDet 6 = 211`, `qDet 7 = 300`, `qDet 8 = 989`. -/
theorem qDet_five_to_eight :
    qDet 5 = 122 ∧ qDet 6 = 211 ∧ qDet 7 = 300 ∧ qDet 8 = 989 := by
  have h5 : qDet 5 = 122 := by rw [qDet_add_two 3, qDet_four, qDet_three, diagS1]; norm_num
  have h6 : qDet 6 = 211 := by rw [qDet_add_two 4, h5, qDet_four, diagS1]; norm_num
  have h7 : qDet 7 = 300 := by rw [qDet_add_two 5, h6, h5, diagS1]; norm_num
  have h8 : qDet 8 = 989 := by rw [qDet_add_two 6, h7, h6, diagS1]; norm_num
  exact ⟨h5, h6, h7, h8⟩

/-- Initial value `qPrimeDet 0 = 1`. -/
@[simp]
theorem qPrimeDet_zero : qPrimeDet 0 = 1 := det_symTridiag_zero diagS2

/-- Initial value `qPrimeDet 1 = 2`. -/
@[simp]
theorem qPrimeDet_one : qPrimeDet 1 = 2 := by
  rw [qPrimeDet, tridiagS2, det_symTridiag_one, diagS2]; norm_num

/-- Initial value `qPrimeDet 2 = 3`. -/
theorem qPrimeDet_two : qPrimeDet 2 = 3 := by
  rw [qPrimeDet_add_two 0, qPrimeDet_one, qPrimeDet_zero, diagS2]; norm_num

/-- Initial value `qPrimeDet 3 = 10`. -/
theorem qPrimeDet_three : qPrimeDet 3 = 10 := by
  rw [qPrimeDet_add_two 1, qPrimeDet_two, qPrimeDet_one, diagS2]; norm_num

/-- Initial value `qPrimeDet 4 = 37`. -/
theorem qPrimeDet_four : qPrimeDet 4 = 37 := by
  rw [qPrimeDet_add_two 2, qPrimeDet_three, qPrimeDet_two, diagS2]; norm_num

/-- Coupled 4-periodic recurrence system satisfied by `qDet` along residue classes modulo `4`. -/
theorem qDet_four_periodic_system (k : ℕ) :
    qDet (4 * (k + 1)) = 4 * qDet (4 * k + 3) - qDet (4 * k + 2) ∧
    qDet (4 * (k + 1) + 1) = 4 * qDet (4 * (k + 1)) - qDet (4 * k + 3) ∧
    qDet (4 * (k + 1) + 2) = 2 * qDet (4 * (k + 1) + 1) - qDet (4 * (k + 1)) ∧
    qDet (4 * (k + 1) + 3) = 2 * qDet (4 * (k + 1) + 2) - qDet (4 * (k + 1) + 1) := by
  have hd3 : diagS1 (4 * k + 3) = 4 := by rw [diagS1]; split_ifs <;> first | rfl | omega
  have hd0 : diagS1 (4 * (k + 1)) = 4 := by rw [diagS1]; split_ifs <;> first | rfl | omega
  have hd1 : diagS1 (4 * (k + 1) + 1) = 2 := by rw [diagS1]; split_ifs <;> first | rfl | omega
  have hd2 : diagS1 (4 * (k + 1) + 2) = 2 := by rw [diagS1]; split_ifs <;> first | rfl | omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := qDet_add_two (4 * k + 2)
    rw [show 4 * k + 2 + 2 = 4 * (k + 1) by omega,
      show 4 * k + 2 + 1 = 4 * k + 3 by omega, hd3] at h
    exact h
  · have h := qDet_add_two (4 * k + 3)
    rw [show 4 * k + 3 + 2 = 4 * (k + 1) + 1 by omega,
      show 4 * k + 3 + 1 = 4 * (k + 1) by omega, hd0] at h
    exact h
  · simpa [hd1] using qDet_add_two (4 * (k + 1))
  · simpa [hd2] using qDet_add_two (4 * (k + 1) + 1)

/-- Closed-form Binet expression for `qDet j` across all four modulo-`4` residue classes. -/
theorem qDet_eq_closedForm (j : ℕ) :
    qDet j =
      if j % 4 = 0 then
        (1 / 2 + 9 * Real.sqrt 14 / 56) * muVal ^ (j / 4) +
          (1 / 2 - 9 * Real.sqrt 14 / 56) * nuVal ^ (j / 4)
      else if j % 4 = 1 then
        (2 + 31 * Real.sqrt 14 / 56) * muVal ^ (j / 4) +
          (2 - 31 * Real.sqrt 14 / 56) * nuVal ^ (j / 4)
      else if j % 4 = 2 then
        (7 / 2 + 53 * Real.sqrt 14 / 56) * muVal ^ (j / 4) +
          (7 / 2 - 53 * Real.sqrt 14 / 56) * nuVal ^ (j / 4)
      else
        (5 + 75 * Real.sqrt 14 / 56) * muVal ^ (j / 4) +
          (5 - 75 * Real.sqrt 14 / 56) * nuVal ^ (j / 4) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => rw [qDet_zero]; simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, pow_zero]; ring
    | 1 => rw [qDet_one]; norm_num
    | m + 2 =>
      rw [qDet_add_two m, ih (m + 1) (by omega), ih m (by omega)]
      obtain ⟨k, rfl | rfl | rfl | rfl⟩ :
          ∃ k, m = 4 * k ∨ m = 4 * k + 1 ∨ m = 4 * k + 2 ∨ m = 4 * k + 3 :=
        ⟨m / 4, by omega⟩
      · have hd : diagS1 (4 * k + 1) = 2 := by rw [diagS1]; split_ifs <;> first | rfl | omega
        simp only [hd, show (4 * k) % 4 = 0 by omega, show (4 * k) / 4 = k by omega,
          show (4 * k + 1) % 4 = 1 by omega, show (4 * k + 1) / 4 = k by omega,
          show (4 * k + 2) % 4 = 2 by omega, show (4 * k + 2) / 4 = k by omega,
          ↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, Nat.reduceEqDiff]
        ring
      · have hd : diagS1 (4 * k + 1 + 1) = 2 := by rw [diagS1]; split_ifs <;> first | rfl | omega
        simp only [hd, show (4 * k + 1) % 4 = 1 by omega, show (4 * k + 1) / 4 = k by omega,
          show (4 * k + 1 + 1) % 4 = 2 by omega, show (4 * k + 1 + 1) / 4 = k by omega,
          show (4 * k + 1 + 2) % 4 = 3 by omega, show (4 * k + 1 + 2) / 4 = k by omega,
          ↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, Nat.reduceEqDiff]
        ring
      · have hd : diagS1 (4 * k + 2 + 1) = 4 := by rw [diagS1]; split_ifs <;> first | rfl | omega
        simp only [hd, show (4 * k + 2) % 4 = 2 by omega, show (4 * k + 2) / 4 = k by omega,
          show (4 * k + 2 + 1) % 4 = 3 by omega, show (4 * k + 2 + 1) / 4 = k by omega,
          show (4 * k + 2 + 2) % 4 = 0 by omega, show (4 * k + 2 + 2) / 4 = k + 1 by omega,
          ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
        linear_combination -expand_muVal_succ (1 / 2) (9 / 56) k -
          expand_nuVal_succ (1 / 2) (9 / 56) k
      · have hd : diagS1 (4 * k + 3 + 1) = 4 := by rw [diagS1]; split_ifs <;> first | rfl | omega
        simp only [hd, show (4 * k + 3) % 4 = 3 by omega, show (4 * k + 3) / 4 = k by omega,
          show (4 * k + 3 + 1) % 4 = 0 by omega, show (4 * k + 3 + 1) / 4 = k + 1 by omega,
          show (4 * k + 3 + 2) % 4 = 1 by omega, show (4 * k + 3 + 2) / 4 = k + 1 by omega,
          ↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, Nat.reduceEqDiff]
        linear_combination 4 * expand_muVal_succ (1 / 2) (9 / 56) k +
          4 * expand_nuVal_succ (1 / 2) (9 / 56) k -
          expand_muVal_succ 2 (31 / 56) k - expand_nuVal_succ 2 (31 / 56) k

/-- Closed-form formula for `qDet (4 * k)`. -/
theorem qDet_mod_zero (k : ℕ) :
    qDet (4 * k) =
      (1 / 2 + 9 * Real.sqrt 14 / 56) * muVal ^ k +
        (1 / 2 - 9 * Real.sqrt 14 / 56) * nuVal ^ k := by
  rw [qDet_eq_closedForm]
  simp [show (4 * k) % 4 = 0 by omega, show (4 * k) / 4 = k by omega]

/-- Closed-form formula for `qDet (4 * k + 1)`. -/
theorem qDet_mod_one (k : ℕ) :
    qDet (4 * k + 1) =
      (2 + 31 * Real.sqrt 14 / 56) * muVal ^ k +
        (2 - 31 * Real.sqrt 14 / 56) * nuVal ^ k := by
  rw [qDet_eq_closedForm]
  simp [show (4 * k + 1) % 4 = 1 by omega, show (4 * k + 1) / 4 = k by omega]

/-- Closed-form formula for `qDet (4 * k + 2)`. -/
theorem qDet_mod_two (k : ℕ) :
    qDet (4 * k + 2) =
      (7 / 2 + 53 * Real.sqrt 14 / 56) * muVal ^ k +
        (7 / 2 - 53 * Real.sqrt 14 / 56) * nuVal ^ k := by
  rw [qDet_eq_closedForm]
  simp [show (4 * k + 2) % 4 = 2 by omega, show (4 * k + 2) / 4 = k by omega]

/-- Closed-form formula for `qDet (4 * k + 3)`. -/
theorem qDet_mod_three (k : ℕ) :
    qDet (4 * k + 3) =
      (5 + 75 * Real.sqrt 14 / 56) * muVal ^ k +
        (5 - 75 * Real.sqrt 14 / 56) * nuVal ^ k := by
  rw [qDet_eq_closedForm]
  simp [show (4 * k + 3) % 4 = 3 by omega, show (4 * k + 3) / 4 = k by omega]

/-- Closed-form Binet expression for `qPrimeDet j` across all four modulo-`4` residue classes. -/
theorem qPrimeDet_eq_closedForm (j : ℕ) :
    qPrimeDet j =
      if j % 4 = 0 then
        (1 / 2 + 11 * Real.sqrt 14 / 56) * muVal ^ (j / 4) +
          (1 / 2 - 11 * Real.sqrt 14 / 56) * nuVal ^ (j / 4)
      else if j % 4 = 1 then
        (1 + 17 * Real.sqrt 14 / 56) * muVal ^ (j / 4) +
          (1 - 17 * Real.sqrt 14 / 56) * nuVal ^ (j / 4)
      else if j % 4 = 2 then
        (3 / 2 + 23 * Real.sqrt 14 / 56) * muVal ^ (j / 4) +
          (3 / 2 - 23 * Real.sqrt 14 / 56) * nuVal ^ (j / 4)
      else
        (5 + 75 * Real.sqrt 14 / 56) * muVal ^ (j / 4) +
          (5 - 75 * Real.sqrt 14 / 56) * nuVal ^ (j / 4) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => rw [qPrimeDet_zero]; simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, pow_zero]; ring
    | 1 => rw [qPrimeDet_one]; norm_num
    | m + 2 =>
      rw [qPrimeDet_add_two m, ih (m + 1) (by omega), ih m (by omega)]
      obtain ⟨k, rfl | rfl | rfl | rfl⟩ :
          ∃ k, m = 4 * k ∨ m = 4 * k + 1 ∨ m = 4 * k + 2 ∨ m = 4 * k + 3 :=
        ⟨m / 4, by omega⟩
      · have hd : diagS2 (4 * k + 1) = 2 := by rw [diagS2]; split_ifs <;> first | rfl | omega
        simp only [hd, show (4 * k) % 4 = 0 by omega, show (4 * k) / 4 = k by omega,
          show (4 * k + 1) % 4 = 1 by omega, show (4 * k + 1) / 4 = k by omega,
          show (4 * k + 2) % 4 = 2 by omega, show (4 * k + 2) / 4 = k by omega,
          ↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, Nat.reduceEqDiff]
        ring
      · have hd : diagS2 (4 * k + 1 + 1) = 4 := by rw [diagS2]; split_ifs <;> first | rfl | omega
        simp only [hd, show (4 * k + 1) % 4 = 1 by omega, show (4 * k + 1) / 4 = k by omega,
          show (4 * k + 1 + 1) % 4 = 2 by omega, show (4 * k + 1 + 1) / 4 = k by omega,
          show (4 * k + 1 + 2) % 4 = 3 by omega, show (4 * k + 1 + 2) / 4 = k by omega,
          ↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, Nat.reduceEqDiff]
        ring
      · have hd : diagS2 (4 * k + 2 + 1) = 4 := by rw [diagS2]; split_ifs <;> first | rfl | omega
        simp only [hd, show (4 * k + 2) % 4 = 2 by omega, show (4 * k + 2) / 4 = k by omega,
          show (4 * k + 2 + 1) % 4 = 3 by omega, show (4 * k + 2 + 1) / 4 = k by omega,
          show (4 * k + 2 + 2) % 4 = 0 by omega, show (4 * k + 2 + 2) / 4 = k + 1 by omega,
          ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
        linear_combination -expand_muVal_succ (1 / 2) (11 / 56) k -
          expand_nuVal_succ (1 / 2) (11 / 56) k
      · have hd : diagS2 (4 * k + 3 + 1) = 2 := by rw [diagS2]; split_ifs <;> first | rfl | omega
        simp only [hd, show (4 * k + 3) % 4 = 3 by omega, show (4 * k + 3) / 4 = k by omega,
          show (4 * k + 3 + 1) % 4 = 0 by omega, show (4 * k + 3 + 1) / 4 = k + 1 by omega,
          show (4 * k + 3 + 2) % 4 = 1 by omega, show (4 * k + 3 + 2) / 4 = k + 1 by omega,
          ↓reduceIte, OfNat.ofNat_ne_zero, one_ne_zero, Nat.reduceEqDiff]
        linear_combination 2 * expand_muVal_succ (1 / 2) (11 / 56) k +
          2 * expand_nuVal_succ (1 / 2) (11 / 56) k -
          expand_muVal_succ 1 (17 / 56) k - expand_nuVal_succ 1 (17 / 56) k

/-- Closed-form formula for `qPrimeDet (4 * k)`. -/
theorem qPrimeDet_mod_zero (k : ℕ) :
    qPrimeDet (4 * k) =
      (1 / 2 + 11 * Real.sqrt 14 / 56) * muVal ^ k +
        (1 / 2 - 11 * Real.sqrt 14 / 56) * nuVal ^ k := by
  rw [qPrimeDet_eq_closedForm]
  simp [show (4 * k) % 4 = 0 by omega, show (4 * k) / 4 = k by omega]

/-- Closed-form formula for `qPrimeDet (4 * k + 1)`. -/
theorem qPrimeDet_mod_one (k : ℕ) :
    qPrimeDet (4 * k + 1) =
      (1 + 17 * Real.sqrt 14 / 56) * muVal ^ k +
        (1 - 17 * Real.sqrt 14 / 56) * nuVal ^ k := by
  rw [qPrimeDet_eq_closedForm]
  simp [show (4 * k + 1) % 4 = 1 by omega, show (4 * k + 1) / 4 = k by omega]

/-- Closed-form formula for `qPrimeDet (4 * k + 2)`. -/
theorem qPrimeDet_mod_two (k : ℕ) :
    qPrimeDet (4 * k + 2) =
      (3 / 2 + 23 * Real.sqrt 14 / 56) * muVal ^ k +
        (3 / 2 - 23 * Real.sqrt 14 / 56) * nuVal ^ k := by
  rw [qPrimeDet_eq_closedForm]
  simp [show (4 * k + 2) % 4 = 2 by omega, show (4 * k + 2) / 4 = k by omega]

/-- Closed-form formula for `qPrimeDet (4 * k + 3)`. -/
theorem qPrimeDet_mod_three (k : ℕ) :
    qPrimeDet (4 * k + 3) =
      (5 + 75 * Real.sqrt 14 / 56) * muVal ^ k +
        (5 - 75 * Real.sqrt 14 / 56) * nuVal ^ k := by
  rw [qPrimeDet_eq_closedForm]
  simp [show (4 * k + 3) % 4 = 3 by omega, show (4 * k + 3) / 4 = k by omega]

end PrincipalTridiagonal

section PeriodicLaplacianDeterminant

/-- Signed-corner `(4n) × (4n)` periodic symmetric tridiagonal matrix with diagonal `diagS1`,
nearest-neighbor entries `-1`, and opposite-corner entries `s` at `(0, 4n - 1)` and
`(4n - 1, 0)`. -/
noncomputable def periodicLapS (n : ℕ) (s : ℝ) : Matrix (Fin (4 * n)) (Fin (4 * n)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then diagS1 i.val
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
    else if (i.val = 0 ∧ j.val + 1 = 4 * n) ∨ (j.val = 0 ∧ i.val + 1 = 4 * n) then s
    else 0

/-- Definitional unfolding of `periodicLapS`. -/
theorem periodicLapS_def (n : ℕ) (s : ℝ) :
    periodicLapS n s =
      Matrix.of fun i j ↦
        if i = j then diagS1 i.val
        else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
        else if (i.val = 0 ∧ j.val + 1 = 4 * n) ∨ (j.val = 0 ∧ i.val + 1 = 4 * n) then s
        else 0 := rfl

@[simp, grind =]
theorem periodicLapS_apply (n : ℕ) (s : ℝ) (i j : Fin (4 * n)) :
    periodicLapS n s i j =
      if i = j then diagS1 i.val
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
      else if (i.val = 0 ∧ j.val + 1 = 4 * n) ∨ (j.val = 0 ∧ i.val + 1 = 4 * n) then s
      else 0 := rfl

/-- For all `n` and `s`, `periodicLapS n s` is real symmetric (`IsHermitian`). -/
theorem isHermitian_periodicLapS (n : ℕ) (s : ℝ) : (periodicLapS n s).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, periodicLapS_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    have h1 : (j.val + 1 = i.val ∨ i.val + 1 = j.val) ↔
        (i.val + 1 = j.val ∨ j.val + 1 = i.val) := or_comm
    have h2 : ((j.val = 0 ∧ i.val + 1 = 4 * n) ∨ (i.val = 0 ∧ j.val + 1 = 4 * n)) ↔
        ((i.val = 0 ∧ j.val + 1 = 4 * n) ∨ (j.val = 0 ∧ i.val + 1 = 4 * n)) := or_comm
    simp only [h1, h2]

private noncomputable def periodicModel (r : ℕ) (s : ℝ) :
    Matrix (Fin (r + 1 + 1 + 1 + 1)) (Fin (r + 1 + 1 + 1 + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i = j then diagS1 i.val
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
    else if (i.val = 0 ∧ j.val = r + 3) ∨ (j.val = 0 ∧ i.val = r + 3) then s
    else 0

private lemma det_periodicLapS_eq_periodicModel {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    (periodicLapS n s).det = (periodicModel (4 * (n - 1)) s).det := by
  have hr : 4 * (n - 1) + 1 + 1 + 1 + 1 = 4 * n := by omega
  have hsub : (periodicLapS n s).submatrix (finCongr hr) (finCongr hr) =
      periodicModel (4 * (n - 1)) s := by
    ext i j
    simp only [Matrix.submatrix_apply, periodicLapS_apply, periodicModel, Matrix.of_apply,
      Fin.ext_iff, finCongr_apply, Fin.val_cast]
    split_ifs <;> first | rfl | omega
  rw [← hsub]
  exact (Matrix.det_reindex_self (finCongr hr).symm (periodicLapS n s)).symm

private lemma det_periodicModel_minor_prev (k : ℕ) (s : ℝ) :
    ((periodicModel (4 * k) s).submatrix
      (Fin.last (4 * k + 1 + 1 + 1)).succAbove
      ((Fin.last (4 * k + 1 + 1)).castSucc).succAbove).det =
      -qDet (4 * k + 1 + 1) + s := by
  let M := periodicModel (4 * k) s
  let last3 : Fin (4 * k + 1 + 1 + 1 + 1) := Fin.last (4 * k + 1 + 1 + 1)
  let last2 : Fin (4 * k + 1 + 1 + 1) := Fin.last (4 * k + 1 + 1)
  let colPrev : Fin (4 * k + 1 + 1 + 1 + 1) := last2.castSucc
  let B₁ := M.submatrix last3.succAbove colPrev.succAbove
  have hlast3_val : (last3 : ℕ) = 4 * k + 3 := rfl
  have hlast2_val : (last2 : ℕ) = 4 * k + 2 := rfl
  have heven_r : (-1 : ℝ) ^ (4 * k + 1 + 1) = 1 := by
    rw [show 4 * k + 1 + 1 = 2 * (2 * k + 1) by omega, pow_mul]; norm_num
  have heven_diag : (-1 : ℝ) ^ ((4 * k + 1 + 1) + (4 * k + 1 + 1)) = 1 := by
    rw [show (4 * k + 1 + 1) + (4 * k + 1 + 1) = 2 * (4 * k + 2) by omega, pow_mul]; norm_num
  have hcolPrev_last : colPrev.succAbove last2 = last3 := by
    apply Fin.ext; simp [colPrev, last2, last3, Fin.succAbove]
  have hcolPrev_cast : ∀ x : Fin (4 * k + 1 + 1),
      colPrev.succAbove x.castSucc = x.castSucc.castSucc := fun x ↦ by
    apply Fin.ext
    have hx : x.val < 4 * k + 1 + 1 := x.isLt
    simp [colPrev, last2, Fin.succAbove, Fin.lt_def, hx]
  change B₁.det = -qDet (4 * k + 1 + 1) + s
  rw [Matrix.det_succ_column B₁ last2, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hB₁_mid : ∑ x : Fin (4 * k + 1),
      (-1 : ℝ) ^ ((x.succ.castSucc : ℕ) + (last2 : ℕ)) *
        B₁ x.succ.castSucc last2 *
        (B₁.submatrix x.succ.castSucc.succAbove last2.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hBx : B₁ x.succ.castSucc last2 = 0 := by
      have hx : x.val < 4 * k + 1 := x.isLt
      simp only [B₁, M, periodicModel, last3, Matrix.submatrix_apply, Fin.succAbove_last,
        hcolPrev_last, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, hlast3_val]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hBx, mul_zero, zero_mul]
  rw [hB₁_mid, add_zero]
  have hB₁_0 : B₁ 0 last2 = s := by
    have hc0_val : ((last3.succAbove 0) : ℕ) = 0 := by simp [last3]
    simp only [B₁, M, periodicModel, Matrix.submatrix_apply, hcolPrev_last,
      Matrix.of_apply, Fin.ext_iff]
    rw [hc0_val, hlast3_val, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
  have hB₁_last : B₁ last2 last2 = -1 := by
    have hl2_val : ((last3.succAbove last2) : ℕ) = 4 * k + 2 := by simp [last3, hlast2_val]
    simp only [B₁, M, periodicModel, Matrix.submatrix_apply, hcolPrev_last,
      Matrix.of_apply, Fin.ext_iff]
    rw [hl2_val, hlast3_val, ite_eq_right (by omega)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
  have hB₁_sub_last : B₁.submatrix last2.succAbove last2.succAbove =
      tridiagS1 (4 * k + 1 + 1) := by
    ext i j
    simp only [B₁, M, periodicModel, last3, last2, tridiagS1, symTridiag, Matrix.submatrix_apply,
      Fin.succAbove_last, hcolPrev_cast, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc]
    split_ifs <;> first | rfl | omega
  let C₁ := B₁.submatrix (0 : Fin (4 * k + 1 + 1 + 1)).succAbove last2.succAbove
  have hC₁_upper : C₁.IsUpperTriangular := by
    intro i j hij
    simp only [C₁, B₁, M, periodicModel, last3, last2, Matrix.submatrix_apply, Fin.succAbove_zero,
      Fin.succAbove_last, hcolPrev_cast, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ]
    have hij' : j.val < i.val := hij
    split_ifs <;> first | rfl | omega
  have hC₁_det : C₁.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hC₁_upper]
    have hdiag : ∀ i : Fin (4 * k + 1 + 1), C₁ i i = -1 := fun i ↦ by
      have hri : ((last3.succAbove ((0 : Fin (4 * k + 1 + 1 + 1)).succAbove i)) : ℕ) =
          i.val + 1 := by simp [last3]
      have hci : ((colPrev.succAbove (last2.succAbove i)) : ℕ) = i.val := by
        simp [last2, Fin.succAbove_last, hcolPrev_cast]
      simp only [C₁, B₁, M, periodicModel, Matrix.submatrix_apply, Matrix.of_apply, Fin.ext_iff]
      rw [hri, hci, ite_eq_right (by omega)]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
    simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact heven_r
  have hc0 : (0 : Fin (4 * k + 1 + 1)).castSucc = (0 : Fin (4 * k + 1 + 1 + 1)) := rfl
  rw [hc0, hB₁_0, hB₁_last, hB₁_sub_last]
  change (-1 : ℝ) ^ (0 + (4 * k + 1 + 1)) * s * C₁.det +
      (-1 : ℝ) ^ ((4 * k + 1 + 1) + (4 * k + 1 + 1)) * (-1) * qDet (4 * k + 1 + 1) = _
  rw [hC₁_det, zero_add, heven_r, heven_diag]
  ring

private lemma det_periodicModel_minor_zero (k : ℕ) (s : ℝ) :
    ((periodicModel (4 * k) s).submatrix
      (Fin.last (4 * k + 1 + 1 + 1)).succAbove
      (0 : Fin (4 * k + 1 + 1 + 1 + 1)).succAbove).det =
      s * qPrimeDet (4 * k + 1 + 1) - 1 := by
  let M := periodicModel (4 * k) s
  let last3 : Fin (4 * k + 1 + 1 + 1 + 1) := Fin.last (4 * k + 1 + 1 + 1)
  let last2 : Fin (4 * k + 1 + 1 + 1) := Fin.last (4 * k + 1 + 1)
  let B₀ := M.submatrix last3.succAbove (0 : Fin (4 * k + 1 + 1 + 1 + 1)).succAbove
  have hlast2_val : (last2 : ℕ) = 4 * k + 2 := rfl
  have heven_r : (-1 : ℝ) ^ (4 * k + 1 + 1) = 1 := by
    rw [show 4 * k + 1 + 1 = 2 * (2 * k + 1) by omega, pow_mul]; norm_num
  have heven_diag : (-1 : ℝ) ^ ((4 * k + 1 + 1) + (4 * k + 1 + 1)) = 1 := by
    rw [show (4 * k + 1 + 1) + (4 * k + 1 + 1) = 2 * (4 * k + 2) by omega, pow_mul]; norm_num
  change B₀.det = s * qPrimeDet (4 * k + 1 + 1) - 1
  rw [Matrix.det_succ_column B₀ last2, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hB₀_mid : ∑ x : Fin (4 * k + 1),
      (-1 : ℝ) ^ ((x.succ.castSucc : ℕ) + (last2 : ℕ)) *
        B₀ x.succ.castSucc last2 *
        (B₀.submatrix x.succ.castSucc.succAbove last2.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hBx : B₀ x.succ.castSucc last2 = 0 := by
      have hx : x.val < 4 * k + 1 := x.isLt
      simp only [B₀, M, periodicModel, last3, last2, Matrix.submatrix_apply, Fin.succAbove_last,
        Fin.succAbove_zero, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
        hlast2_val]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hBx, mul_zero, zero_mul]
  rw [hB₀_mid, add_zero]
  have hB₀_0 : B₀ 0 last2 = s := by
    have hr0 : ((last3.succAbove 0) : ℕ) = 0 := by simp [last3]
    have hc2 : (((0 : Fin (4 * k + 1 + 1 + 1 + 1)).succAbove last2) : ℕ) = 4 * k + 3 := by
      simp [hlast2_val]
    simp only [B₀, M, periodicModel, Matrix.submatrix_apply, Matrix.of_apply, Fin.ext_iff]
    rw [hr0, hc2, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
  have hB₀_last : B₀ last2 last2 = -1 := by
    have hl2_val : ((last3.succAbove last2) : ℕ) = 4 * k + 2 := by simp [last3, hlast2_val]
    have hc2 : (((0 : Fin (4 * k + 1 + 1 + 1 + 1)).succAbove last2) : ℕ) = 4 * k + 3 := by
      simp [hlast2_val]
    simp only [B₀, M, periodicModel, Matrix.submatrix_apply, Matrix.of_apply, Fin.ext_iff]
    rw [hl2_val, hc2, ite_eq_right (by omega)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
  have hB₀_sub_0 : B₀.submatrix (0 : Fin (4 * k + 1 + 1 + 1)).succAbove last2.succAbove =
      tridiagS2 (4 * k + 1 + 1) := by
    ext i j
    simp only [B₀, M, periodicModel, last3, last2, tridiagS2, symTridiag, Matrix.submatrix_apply,
      Fin.succAbove_zero, Fin.succAbove_last, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ, diagS2_eq_diagS1_succ]
    split_ifs <;> first | rfl | omega
  let C₀ := B₀.submatrix last2.succAbove last2.succAbove
  have hC₀_lower : C₀.IsLowerTriangular := by
    intro i j hij
    simp only [C₀, B₀, M, periodicModel, last3, last2, Matrix.submatrix_apply, Fin.succAbove_last,
      Fin.succAbove_zero, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    have hij' : i.val < j.val := hij
    split_ifs <;> first | rfl | omega
  have hC₀_det : C₀.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular C₀ hC₀_lower]
    have hdiag : ∀ i : Fin (4 * k + 1 + 1), C₀ i i = -1 := fun i ↦ by
      have hri : ((last3.succAbove (last2.succAbove i)) : ℕ) = i.val := by simp [last3, last2]
      have hci : (((0 : Fin (4 * k + 1 + 1 + 1 + 1)).succAbove (last2.succAbove i)) : ℕ) =
          i.val + 1 := by simp [last2]
      simp only [C₀, B₀, M, periodicModel, Matrix.submatrix_apply, Matrix.of_apply, Fin.ext_iff]
      rw [hri, hci, ite_eq_right (by omega)]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
    simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact heven_r
  have hc0 : (0 : Fin (4 * k + 1 + 1)).castSucc = (0 : Fin (4 * k + 1 + 1 + 1)) := rfl
  rw [hc0, hB₀_0, hB₀_last, hB₀_sub_0]
  change (-1 : ℝ) ^ (0 + (4 * k + 1 + 1)) * s * qPrimeDet (4 * k + 1 + 1) +
      (-1 : ℝ) ^ ((4 * k + 1 + 1) + (4 * k + 1 + 1)) * (-1) * C₀.det = _
  rw [hC₀_det, zero_add, heven_r, heven_diag]
  ring

private lemma det_periodicModel_eq (k : ℕ) (s : ℝ) :
    (periodicModel (4 * k) s).det =
      qDet (4 * k + 4) - s ^ 2 * qPrimeDet (4 * k + 2) + 2 * s := by
  let M := periodicModel (4 * k) s
  let last3 : Fin (4 * k + 1 + 1 + 1 + 1) := Fin.last (4 * k + 1 + 1 + 1)
  let last2 : Fin (4 * k + 1 + 1 + 1) := Fin.last (4 * k + 1 + 1)
  have hlast3_val : (last3 : ℕ) = 4 * k + 3 := rfl
  have hz4 : ((0 : Fin (4 * k + 1 + 1 + 1 + 1)) : ℕ) = 0 := rfl
  have hodd_r3 : (-1 : ℝ) ^ (4 * k + 1 + 1 + 1) = -1 := by
    rw [show 4 * k + 1 + 1 + 1 = 2 * (2 * k + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
  have hodd_2r5 : (-1 : ℝ) ^ (4 * k + 1 + 1 + 1 + (4 * k + 1 + 1)) = -1 := by
    rw [show 4 * k + 1 + 1 + 1 + (4 * k + 1 + 1) = 2 * (4 * k + 2) + 1 by omega,
      pow_succ, pow_mul]
    norm_num
  have heven_diag : (-1 : ℝ) ^ ((4 * k + 1 + 1 + 1) + (4 * k + 1 + 1 + 1)) = 1 := by
    rw [show (4 * k + 1 + 1 + 1) + (4 * k + 1 + 1 + 1) = 2 * (4 * k + 3) by omega, pow_mul]
    norm_num
  rw [show (periodicModel (4 * k) s).det = M.det from rfl]
  rw [Matrix.det_succ_row M last3,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hrow_mid : ∑ x : Fin (4 * k + 1),
      (-1 : ℝ) ^ ((last3 : ℕ) + (x.succ.castSucc.castSucc : ℕ)) *
        M last3 x.succ.castSucc.castSucc *
        (M.submatrix last3.succAbove x.succ.castSucc.castSucc.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hMx : M last3 x.succ.castSucc.castSucc = 0 := by
      have hx : x.val < 4 * k + 1 := x.isLt
      simp only [M, periodicModel, Matrix.of_apply, Fin.ext_iff, hlast3_val,
        Fin.val_castSucc, Fin.val_succ]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hMx, mul_zero, zero_mul]
  rw [hrow_mid, add_zero]
  have hM_last : M last3 last3 = 4 := by
    simp only [M, periodicModel, Matrix.of_apply, ↓reduceIte, hlast3_val, diagS1]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
  have hsub_last : M.submatrix last3.succAbove last3.succAbove =
      tridiagS1 (4 * k + 1 + 1 + 1) := by
    ext i j
    simp only [M, periodicModel, last3, tridiagS1, symTridiag, Matrix.submatrix_apply,
      Matrix.of_apply, Fin.succAbove_last, Fin.ext_iff, Fin.val_castSucc]
    split_ifs <;> first | rfl | omega
  let colPrev : Fin (4 * k + 1 + 1 + 1 + 1) := last2.castSucc
  have hcolPrev_val : (colPrev : ℕ) = 4 * k + 2 := rfl
  have hM_prev : M last3 colPrev = -1 := by
    simp only [M, periodicModel, Matrix.of_apply, Fin.ext_iff]
    rw [hlast3_val, hcolPrev_val, ite_eq_right (by omega)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
  have h0_cast : (0 : Fin (4 * k + 1 + 1)).castSucc.castSucc =
      (0 : Fin (4 * k + 1 + 1 + 1 + 1)) := rfl
  have hM_0 : M last3 0 = s := by
    simp only [M, periodicModel, Matrix.of_apply, Fin.ext_iff]
    rw [hlast3_val, hz4, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
  rw [h0_cast, hM_0, hM_prev, hM_last, hsub_last]
  change ((-1 : ℝ) ^ ((4 * k + 1 + 1 + 1) + 0) * s *
      (M.submatrix last3.succAbove (0 : Fin (4 * k + 1 + 1 + 1 + 1)).succAbove).det +
      (-1 : ℝ) ^ ((4 * k + 1 + 1 + 1) + (4 * k + 1 + 1)) * (-1) *
      (M.submatrix last3.succAbove colPrev.succAbove).det) +
      (-1 : ℝ) ^ ((4 * k + 1 + 1 + 1) + (4 * k + 1 + 1 + 1)) * 4 * qDet (4 * k + 1 + 1 + 1) = _
  rw [det_periodicModel_minor_zero k s, det_periodicModel_minor_prev k s,
    add_zero, hodd_r3, hodd_2r5, heven_diag]
  have hrec : qDet (4 * k + 4) = 4 * qDet (4 * k + 1 + 1 + 1) - qDet (4 * k + 1 + 1) := by
    have hd : diagS1 (4 * k + 2 + 1) = 4 := by rw [diagS1]; split_ifs <;> first | rfl | omega
    have h := qDet_add_two (4 * k + 2)
    rw [hd] at h
    exact h
  rw [hrec]
  ring

/-- For `n ≥ 1` and `s ∈ {1, -1}`, the determinant of `periodicLapS n s` equals
`qDet (4 * n) - qPrimeDet (4 * n - 2) + 2 * s`. -/
theorem det_periodicLapS_eq_qDet_sub_qPrimeDet {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    (periodicLapS n s).det = qDet (4 * n) - qPrimeDet (4 * n - 2) + 2 * s := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [det_periodicLapS_eq_periodicModel hn s, det_periodicModel_eq (n - 1) s, hs2, one_mul,
    show 4 * (n - 1) + 4 = 4 * n by omega, show 4 * (n - 1) + 2 = 4 * n - 2 by omega]

private lemma qDet_four_mul_sub_qPrimeDet {n : ℕ} (hn : 1 ≤ n) :
    qDet (4 * n) - qPrimeDet (4 * n - 2) = muVal ^ n + nuVal ^ n := by
  rw [show 4 * n - 2 = 4 * (n - 1) + 2 by omega, qDet_mod_zero n, qPrimeDet_mod_two (n - 1)]
  linear_combination -expand_muVal_pred (3 / 2) (23 / 56) hn -
    expand_nuVal_pred (3 / 2) (23 / 56) hn

/-- For `n ≥ 1`, the determinant of `periodicLapS n 1` equals `muVal ^ n + nuVal ^ n + 2`. -/
theorem det_periodicLapS_one {n : ℕ} (hn : 1 ≤ n) :
    (periodicLapS n 1).det = muVal ^ n + nuVal ^ n + 2 := by
  rw [det_periodicLapS_eq_qDet_sub_qPrimeDet hn (Or.inl rfl)]
  linear_combination qDet_four_mul_sub_qPrimeDet hn

/-- For `n ≥ 1`, the determinant of `periodicLapS n (-1)` equals `muVal ^ n + nuVal ^ n - 2`. -/
theorem det_periodicLapS_neg_one {n : ℕ} (hn : 1 ≤ n) :
    (periodicLapS n (-1)).det = muVal ^ n + nuVal ^ n - 2 := by
  rw [det_periodicLapS_eq_qDet_sub_qPrimeDet hn (Or.inr rfl)]
  linear_combination qDet_four_mul_sub_qPrimeDet hn

/-- For `n ≥ 1` and `s ∈ {1, -1}`, the determinant of `periodicLapS n s` is strictly positive. -/
theorem det_periodicLapS_pos {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    0 < (periodicLapS n s).det := by
  rcases hs with rfl | rfl
  · rw [det_periodicLapS_one hn]; exact muVal_pow_add_nuVal_pow_add_two_pos n
  · rw [det_periodicLapS_neg_one hn]; exact muVal_pow_add_nuVal_pow_sub_two_pos hn

end PeriodicLaplacianDeterminant

section DeletedPrincipalMinors

private noncomputable def genSymTridiag (d e : ℕ → ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i k ↦
    if i = k then d i.val
    else if i.val + 1 = k.val then e i.val
    else if k.val + 1 = i.val then e k.val
    else 0

private noncomputable def signAccum (e : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => (-e t) * signAccum e t

private lemma signAccum_sq {e : ℕ → ℝ} (he : ∀ t, e t = 1 ∨ e t = -1) :
    ∀ t, signAccum e t * signAccum e t = 1
  | 0 => by simp [signAccum]
  | t + 1 => by
    have het : e t * e t = 1 := by rcases he t with h | h <;> simp [h]
    calc
      signAccum e (t + 1) * signAccum e (t + 1)
          = (e t * e t) * (signAccum e t * signAccum e t) := by simp only [signAccum]; ring
      _ = 1 := by rw [het, signAccum_sq he t, one_mul]

private lemma det_genSymTridiag_eq_symTridiag (d : ℕ → ℝ) {e : ℕ → ℝ}
    (he : ∀ t, e t = 1 ∨ e t = -1) (m : ℕ) :
    (genSymTridiag d e m).det = (symTridiag d m).det := by
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun i ↦ signAccum e i.val
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i : Fin m ↦ signAccum e i.val * signAccum e i.val) = fun _ ↦ 1 := by
      ext i; exact signAccum_sq he i.val
    rw [h1, Matrix.diagonal_one]
  have hdetD : D.det * D.det = 1 := by rw [← Matrix.det_mul, hDD, Matrix.det_one]
  have hconj : D * genSymTridiag d e m * D = symTridiag d m := by
    ext i k
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [genSymTridiag, symTridiag, Matrix.of_apply]
    split_ifs with hik h1 h2 h3 h4
    · subst hik
      linear_combination d i.val * signAccum_sq he i.val
    · have het : e i.val * e i.val = 1 := by rcases he i.val with h | h <;> simp [h]
      rw [h1.symm, signAccum]
      linear_combination -signAccum e i.val ^ 2 * het - signAccum_sq he i.val
    · omega
    · have het : e k.val * e k.val = 1 := by rcases he k.val with h | h <;> simp [h]
      rw [h3.symm, signAccum]
      linear_combination -signAccum e k.val ^ 2 * het - signAccum_sq he k.val
    · omega
    · omega
    · ring
  have hdet_conj := congrArg Matrix.det hconj
  rw [Matrix.det_mul, Matrix.det_mul] at hdet_conj
  linear_combination hdet_conj - (genSymTridiag d e m).det * hdetD

private lemma cyclic_fwd_val {N a t : ℕ} (ha : a < N) (ht : t < N - 1) :
    (a + 1 + t) % N = if a + 1 + t < N then a + 1 + t else a + 1 + t - N := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hsub : a + 1 + t - N < N := by omega
    have heq : a + 1 + t = (a + 1 + t - N) + N := by omega
    conv_lhs => rw [heq]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]

private lemma cyclic_inv_val {N a k : ℕ} (ha : a < N) (hk : k < N) :
    (k + N - (a + 1)) % N = if a < k then k - (a + 1) else k + N - (a + 1) := by
  split_ifs with hlt
  · have hsub : k - (a + 1) < N := by omega
    have heq : k + N - (a + 1) = (k - (a + 1)) + N := by omega
    conv_lhs => rw [heq]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
  · exact Nat.mod_eq_of_lt (by omega)

private def cyclicMinorEquiv {n : ℕ} (hn : 1 ≤ n) (idx : Fin (4 * n)) :
    Fin (4 * n - 1) ≃ {k : Fin (4 * n) // k ≠ idx} where
  toFun t :=
    ⟨⟨(idx.val + 1 + t.val) % (4 * n), Nat.mod_lt _ (by omega)⟩, by
      intro h
      have hv := congrArg Fin.val h
      simp only at hv
      rw [cyclic_fwd_val idx.isLt t.isLt] at hv
      have ht : t.val < 4 * n - 1 := t.isLt
      have hidx : idx.val < 4 * n := idx.isLt
      split_ifs at hv <;> omega⟩
  invFun k :=
    ⟨(k.1.val + 4 * n - (idx.val + 1)) % (4 * n), by
      have hne : k.1.val ≠ idx.val := fun h ↦ k.2 (Fin.ext h)
      rw [cyclic_inv_val idx.isLt k.1.isLt]
      have hk : k.1.val < 4 * n := k.1.isLt
      have hidx : idx.val < 4 * n := idx.isLt
      split_ifs <;> omega⟩
  left_inv t := by
    apply Fin.ext
    simp only
    have ht : t.val < 4 * n - 1 := t.isLt
    have hidx : idx.val < 4 * n := idx.isLt
    rw [cyclic_inv_val hidx (Nat.mod_lt _ (by omega)), cyclic_fwd_val hidx ht]
    split_ifs <;> omega
  right_inv k := by
    apply Subtype.ext
    apply Fin.ext
    simp only
    have hk : k.1.val < 4 * n := k.1.isLt
    have hne : k.1.val ≠ idx.val := fun h ↦ k.2 (Fin.ext h)
    have hidx : idx.val < 4 * n := idx.isLt
    have hlt_inv : (k.1.val + 4 * n - (idx.val + 1)) % (4 * n) < 4 * n - 1 := by
      rw [cyclic_inv_val hidx hk]
      split_ifs <;> omega
    rw [cyclic_fwd_val hidx hlt_inv, cyclic_inv_val hidx hk]
    split_ifs <;> omega

private lemma succAbove_equiv_ne {N : ℕ} (hN : 1 ≤ N) (idx : Fin N) :
    ∃ e : Fin (N - 1) ≃ {k : Fin N // k ≠ idx},
      ∀ x : Fin (N - 1),
        ((e x).val : ℕ) = (((idx.cast (Nat.sub_add_cancel hN).symm).succAbove x) : ℕ) := by
  let idx' : Fin (N - 1 + 1) := idx.cast (Nat.sub_add_cancel hN).symm
  have hsa_val : ∀ x : Fin (N - 1),
      ((idx'.succAbove x) : ℕ) = if x.val < idx.val then x.val else x.val + 1 := fun x ↦ by
    by_cases hlt : x.val < idx.val
    · have hlt' : x.castSucc < idx' := by simpa [Fin.lt_def, idx'] using hlt
      simp [Fin.succAbove, hlt, hlt']
    · have hlt' : ¬ x.castSucc < idx' := by simpa [Fin.lt_def, idx'] using hlt
      simp [Fin.succAbove, hlt, hlt']
  refine ⟨{
    toFun := fun x ↦
      ⟨(idx'.succAbove x).cast (Nat.sub_add_cancel hN), by
        intro h
        have hv : ((idx'.succAbove x) : ℕ) = idx.val := by simpa using congrArg Fin.val h
        rw [hsa_val] at hv
        split_ifs at hv <;> omega⟩
    invFun := fun k ↦
      ⟨if k.1.val < idx.val then k.1.val else k.1.val - 1, by
        have hk : k.1.val < N := k.1.isLt
        have hne : k.1.val ≠ idx.val := fun h ↦ k.2 (Fin.ext h)
        split_ifs <;> omega⟩
    left_inv := fun x ↦ by
      apply Fin.ext
      simp only [Fin.val_cast, hsa_val]
      split_ifs <;> omega
    right_inv := fun k ↦ by
      apply Subtype.ext
      apply Fin.ext
      have hk : k.1.val < N := k.1.isLt
      have hne : k.1.val ≠ idx.val := fun h ↦ k.2 (Fin.ext h)
      simp only [Fin.val_cast, hsa_val]
      split_ifs <;> omega }, fun _ ↦ rfl⟩

/-- Deleted `(4n - 1) × (4n - 1)` principal minor obtained by removing row and column `idx` from
`periodicLapS n s` (`n ≥ 1`). -/
noncomputable def periodicMinor (n : ℕ) (hn : 1 ≤ n) (s : ℝ) (idx : Fin (4 * n)) :
    Matrix (Fin (4 * n - 1)) (Fin (4 * n - 1)) ℝ :=
  (periodicLapS n s).submatrix
    (fun t ↦ ((idx.cast (by omega : 4 * n = 4 * n - 1 + 1)).succAbove t).cast
      (by omega : 4 * n - 1 + 1 = 4 * n))
    (fun t ↦ ((idx.cast (by omega : 4 * n = 4 * n - 1 + 1)).succAbove t).cast
      (by omega : 4 * n - 1 + 1 = 4 * n))

/-- Definitional unfolding of `periodicMinor`. -/
theorem periodicMinor_def (n : ℕ) (hn : 1 ≤ n) (s : ℝ) (idx : Fin (4 * n)) :
    periodicMinor n hn s idx =
      (periodicLapS n s).submatrix
        (fun t ↦ ((idx.cast (by omega : 4 * n = 4 * n - 1 + 1)).succAbove t).cast
          (by omega : 4 * n - 1 + 1 = 4 * n))
        (fun t ↦ ((idx.cast (by omega : 4 * n = 4 * n - 1 + 1)).succAbove t).cast
          (by omega : 4 * n - 1 + 1 = 4 * n)) := rfl

@[simp, grind =]
theorem periodicMinor_apply (n : ℕ) (hn : 1 ≤ n) (s : ℝ) (idx : Fin (4 * n))
    (i j : Fin (4 * n - 1)) :
    periodicMinor n hn s idx i j =
      periodicLapS n s
        (((idx.cast (by omega : 4 * n = 4 * n - 1 + 1)).succAbove i).cast
          (by omega : 4 * n - 1 + 1 = 4 * n))
        (((idx.cast (by omega : 4 * n = 4 * n - 1 + 1)).succAbove j).cast
          (by omega : 4 * n - 1 + 1 = 4 * n)) := rfl

private lemma det_periodicMinor_eq_submatrix_ne {n : ℕ} (hn : 1 ≤ n) (s : ℝ) (idx : Fin (4 * n)) :
    (periodicMinor n hn s idx).det =
      ((periodicLapS n s).submatrix
        (Subtype.val : {k : Fin (4 * n) // k ≠ idx} → Fin (4 * n)) Subtype.val).det := by
  obtain ⟨esa, hesa⟩ := succAbove_equiv_ne (by omega : 1 ≤ 4 * n) idx
  have hbridge : periodicMinor n hn s idx =
      ((periodicLapS n s).submatrix
        (Subtype.val : {k : Fin (4 * n) // k ≠ idx} → Fin (4 * n)) Subtype.val).submatrix
        esa esa := by
    ext i j
    simp only [periodicMinor_apply, Matrix.submatrix_apply]
    congr 1 <;> apply Fin.ext <;> simp [hesa]
  have hre := Matrix.det_reindex_self esa.symm
    ((periodicLapS n s).submatrix
      (Subtype.val : {k : Fin (4 * n) // k ≠ idx} → Fin (4 * n)) Subtype.val)
  change (((periodicLapS n s).submatrix
      (Subtype.val : {k : Fin (4 * n) // k ≠ idx} → Fin (4 * n)) Subtype.val).submatrix
      esa esa).det = _ at hre
  rw [hbridge, hre]

/-- Deleting row and column `idx` from `periodicLapS n s` (`n ≥ 1`, `s ∈ {1, -1}`) yields a
principal minor whose determinant equals that of `symTridiag (fun t ↦ diagS1 (idx.val + 1 + t))`
of order `4 * n - 1`. -/
theorem det_minor_periodicLapS_eq_symTridiag {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (idx : Fin (4 * n)) :
    (periodicMinor n hn s idx).det =
      (symTridiag (fun t ↦ diagS1 (idx.val + 1 + t)) (4 * n - 1)).det := by
  rw [det_periodicMinor_eq_submatrix_ne hn s idx]
  let cyc := cyclicMinorEquiv hn idx
  let eOff : ℕ → ℝ := fun t ↦
    if (idx.val + 1 + t) % (4 * n) + 1 = 4 * n then s else -1
  have heOff : ∀ t, eOff t = 1 ∨ eOff t = -1 := fun t ↦ by
    simp only [eOff]; split_ifs
    · exact hs
    · exact Or.inr rfl
  have hsub :
      ((periodicLapS n s).submatrix
        (Subtype.val : {k : Fin (4 * n) // k ≠ idx} → Fin (4 * n)) Subtype.val).submatrix
        cyc cyc =
      genSymTridiag (fun t ↦ diagS1 (idx.val + 1 + t)) eOff (4 * n - 1) := by
    ext i j
    simp only [Matrix.submatrix_apply, periodicLapS_apply, genSymTridiag, Matrix.of_apply]
    have hi : i.val < 4 * n - 1 := i.isLt
    have hj : j.val < 4 * n - 1 := j.isLt
    have hidx : idx.val < 4 * n := idx.isLt
    have hu_val : ((cyc i).val : ℕ) = (idx.val + 1 + i.val) % (4 * n) := rfl
    have hv_val : ((cyc j).val : ℕ) = (idx.val + 1 + j.val) % (4 * n) := rfl
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, hu_val]
      apply diagS1_congr_mod
      rw [cyclic_fwd_val hidx hi]; split_ifs <;> omega
    · have hcyc_ne : (cyc i).val ≠ (cyc j).val := fun h ↦ hij (cyc.injective (Subtype.ext h))
      simp only [hij, hcyc_ne, ↓reduceIte, hu_val, hv_val]
      rw [cyclic_fwd_val hidx hi, cyclic_fwd_val hidx hj]
      by_cases hij1 : i.val + 1 = j.val
      · simp only [hij1, ↓reduceIte, eOff]
        rw [cyclic_fwd_val hidx hi]; split_ifs <;> first | rfl | omega
      · simp only [hij1, ↓reduceIte]
        by_cases hji1 : j.val + 1 = i.val
        · simp only [hji1, ↓reduceIte, eOff]
          rw [cyclic_fwd_val hidx hj]; split_ifs <;> first | rfl | omega
        · simp only [hji1, ↓reduceIte]
          have hij_ne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
          split_ifs <;> first | rfl | omega
  have hre := Matrix.det_reindex_self cyc.symm
    ((periodicLapS n s).submatrix
      (Subtype.val : {k : Fin (4 * n) // k ≠ idx} → Fin (4 * n)) Subtype.val)
  change (((periodicLapS n s).submatrix
      (Subtype.val : {k : Fin (4 * n) // k ≠ idx} → Fin (4 * n)) Subtype.val).submatrix
      cyc cyc).det = _ at hre
  rw [← hre, hsub, det_genSymTridiag_eq_symTridiag _ heOff]

/-- Deleted `(4n - 1)` principal minor of `periodicLapS n s` when `idx.val % 4 = 3`. -/
theorem det_minor_periodicLapS_mod_three {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {idx : Fin (4 * n)} (hmod : idx.val % 4 = 3) :
    (periodicMinor n hn s idx).det = qDet (4 * n - 1) ∧
    qDet (4 * n - 1) = 5 * Real.sqrt 14 * (muVal ^ n - nuVal ^ n) / 56 := by
  refine ⟨?_, ?_⟩
  · rw [det_minor_periodicLapS_eq_symTridiag hn hs idx, qDet, tridiagS1]
    exact congrArg Matrix.det (symTridiag_congr fun t _ ↦ diagS1_congr_mod (by omega))
  · rw [show 4 * n - 1 = 4 * (n - 1) + 3 by omega, qDet_mod_three (n - 1)]
    linear_combination expand_muVal_pred 5 (75 / 56) hn + expand_nuVal_pred 5 (75 / 56) hn

/-- Deleted `(4n - 1)` principal minor of `periodicLapS n s` when `idx.val % 4 = 0`. -/
theorem det_minor_periodicLapS_mod_zero {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {idx : Fin (4 * n)} (hmod : idx.val % 4 = 0) :
    (periodicMinor n hn s idx).det = qPrimeDet (4 * n - 1) ∧
    qPrimeDet (4 * n - 1) = 5 * Real.sqrt 14 * (muVal ^ n - nuVal ^ n) / 56 := by
  refine ⟨?_, ?_⟩
  · rw [det_minor_periodicLapS_eq_symTridiag hn hs idx, qPrimeDet, tridiagS2]
    refine congrArg Matrix.det (symTridiag_congr fun t _ ↦ ?_)
    rw [diagS2_eq_diagS1_succ]
    exact diagS1_congr_mod (by omega)
  · rw [show 4 * n - 1 = 4 * (n - 1) + 3 by omega, qPrimeDet_mod_three (n - 1)]
    linear_combination expand_muVal_pred 5 (75 / 56) hn + expand_nuVal_pred 5 (75 / 56) hn

private lemma det_symTridiag_shift_three (m : ℕ) :
    (symTridiag (fun t ↦ diagS1 (t + 3)) (m + 2)).det =
      4 * qDet (m + 1) - qPrimeDet m := by
  rw [det_symTridiag_add_two_top]
  have hd0 : diagS1 3 = 4 := by simp [diagS1]
  have hs1 : symTridiag (fun k ↦ diagS1 (k + 1 + 3)) (m + 1) = tridiagS1 (m + 1) :=
    symTridiag_congr fun k _ ↦ diagS1_congr_mod (by omega)
  have hs2 : symTridiag (fun k ↦ diagS1 (k + 2 + 3)) m = tridiagS2 m :=
    symTridiag_congr fun k _ ↦ (diagS1_congr_mod (by omega)).trans (diagS2_eq_diagS1_succ k).symm
  rw [hd0, hs1, hs2]
  rfl

/-- Deleted `(4n - 1)` principal minor of `periodicLapS n s` when `idx.val % 4 = 1`. -/
theorem det_minor_periodicLapS_mod_one {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {idx : Fin (4 * n)} (hmod : idx.val % 4 = 1) :
    (periodicMinor n hn s idx).det =
      2 * (4 * qDet (4 * n - 3) - qPrimeDet (4 * n - 4)) - qDet (4 * n - 3) ∧
    2 * (4 * qDet (4 * n - 3) - qPrimeDet (4 * n - 4)) - qDet (4 * n - 3) =
      13 * Real.sqrt 14 * (muVal ^ n - nuVal ^ n) / 56 := by
  refine ⟨?_, ?_⟩
  · rw [det_minor_periodicLapS_eq_symTridiag hn hs idx]
    have h1 : (symTridiag (fun t ↦ diagS1 (idx.val + 1 + t)) (4 * n - 1)).det =
        (symTridiag (fun t ↦ diagS1 (t + 2)) ((4 * n - 3) + 2)).det :=
      symTridiag_heq_det (by omega) fun t _ ↦ diagS1_congr_mod (by omega)
    rw [h1, det_symTridiag_add_two_top]
    have hd2 : diagS1 2 = 2 := by simp [diagS1]
    have hs1 : (symTridiag (fun k ↦ diagS1 (k + 1 + 2)) (4 * n - 3 + 1)).det =
        (symTridiag (fun t ↦ diagS1 (t + 3)) ((4 * n - 4) + 2)).det :=
      symTridiag_heq_det (by omega) fun k _ ↦ diagS1_congr_mod (by omega)
    have hs2 : symTridiag (fun k ↦ diagS1 (k + 2 + 2)) (4 * n - 3) = tridiagS1 (4 * n - 3) :=
      symTridiag_congr fun k _ ↦ diagS1_congr_mod (by omega)
    rw [hd2, hs1, det_symTridiag_shift_three (4 * n - 4),
      show 4 * n - 4 + 1 = 4 * n - 3 by omega, hs2, qDet]
  · rw [show 4 * n - 3 = 4 * (n - 1) + 1 by omega, show 4 * n - 4 = 4 * (n - 1) by omega,
      qDet_mod_one (n - 1), qPrimeDet_mod_zero (n - 1)]
    linear_combination 7 * expand_muVal_pred 2 (31 / 56) hn +
      7 * expand_nuVal_pred 2 (31 / 56) hn -
      2 * expand_muVal_pred (1 / 2) (11 / 56) hn -
      2 * expand_nuVal_pred (1 / 2) (11 / 56) hn

/-- Deleted `(4n - 1)` principal minor of `periodicLapS n s` when `idx.val % 4 = 2`. -/
theorem det_minor_periodicLapS_mod_two {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {idx : Fin (4 * n)} (hmod : idx.val % 4 = 2) :
    (periodicMinor n hn s idx).det = 4 * qDet (4 * n - 2) - qPrimeDet (4 * n - 3) ∧
    4 * qDet (4 * n - 2) - qPrimeDet (4 * n - 3) =
      13 * Real.sqrt 14 * (muVal ^ n - nuVal ^ n) / 56 := by
  refine ⟨?_, ?_⟩
  · rw [det_minor_periodicLapS_eq_symTridiag hn hs idx]
    have h1 : (symTridiag (fun t ↦ diagS1 (idx.val + 1 + t)) (4 * n - 1)).det =
        (symTridiag (fun t ↦ diagS1 (t + 3)) ((4 * n - 3) + 2)).det :=
      symTridiag_heq_det (by omega) fun t _ ↦ diagS1_congr_mod (by omega)
    rw [h1, det_symTridiag_shift_three (4 * n - 3), show 4 * n - 3 + 1 = 4 * n - 2 by omega]
  · rw [show 4 * n - 2 = 4 * (n - 1) + 2 by omega, show 4 * n - 3 = 4 * (n - 1) + 1 by omega,
      qDet_mod_two (n - 1), qPrimeDet_mod_one (n - 1)]
    linear_combination 4 * expand_muVal_pred (7 / 2) (53 / 56) hn +
      4 * expand_nuVal_pred (7 / 2) (53 / 56) hn -
      expand_muVal_pred 1 (17 / 56) hn - expand_nuVal_pred 1 (17 / 56) hn

private lemma sum_powersetCard_pred_eq_sum_erase {N : ℕ} (hN : 1 ≤ N)
    (F : Finset (Fin N) → ℝ) :
    ∑ t ∈ (Finset.univ : Finset (Fin N)).powersetCard (N - 1), F t =
      ∑ idx : Fin N, F (Finset.univ.erase idx) := by
  symm
  refine Finset.sum_bij (fun idx _ ↦ Finset.univ.erase idx) ?_ ?_ ?_ ?_
  · intro idx _
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ idx), Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    by_contra hne
    have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
    rw [← hij] at hi
    exact (Finset.mem_erase.mp hi).1 rfl
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    have hcard : (Finset.univ \ t).card = 1 := by
      rw [Finset.card_sdiff_of_subset ht.1, Finset.card_univ, Fintype.card_fin, ht.2]
      omega
    obtain ⟨idx, hidx⟩ := Finset.card_eq_one.mp hcard
    refine ⟨idx, Finset.mem_univ idx, ?_⟩
    ext x
    have hx_sdiff : x ∈ Finset.univ \ t ↔ x = idx := by rw [hidx, Finset.mem_singleton]
    rw [Finset.mem_sdiff] at hx_sdiff
    simp only [Finset.mem_univ, true_and, Finset.mem_erase, and_true] at hx_sdiff ⊢
    tauto
  · intro _ _; rfl

private def finMulFourEquiv (n : ℕ) : Fin n × Fin 4 ≃ Fin (4 * n) where
  toFun p := ⟨4 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 4, by omega⟩, ⟨k.val % 4, by omega⟩)
  left_inv p := by ext <;> (simp only; omega)
  right_inv k := by apply Fin.ext; simp only; omega

/-- Signed linear coefficient `(-1) ^ (4 * n - 1) * (periodicLapS n s).charpoly.coeff 1` for
`n ≥ 1` and `s ∈ {1, -1}`. -/
theorem neg_one_pow_mul_charpoly_coeff_one_periodicLapS {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    (-1 : ℝ) ^ (4 * n - 1) * (periodicLapS n s).charpoly.coeff 1 =
      9 * (n : ℝ) * Real.sqrt 14 * (muVal ^ n - nuVal ^ n) / 14 := by
  have hk : 4 * n - 1 ≤ 4 * n := by omega
  have hesymm := Matrix.eigenEsymm_eq_neg_one_pow_mul_coeff_charpoly
    (periodicLapS n s) (isHermitian_periodicLapS n s) hk
  rw [show 4 * n - (4 * n - 1) = 1 by omega] at hesymm
  rw [← hesymm, Matrix.eigenEsymm_eq_sum_principal_minors _ _ hk,
    sum_powersetCard_pred_eq_sum_erase (by omega : 1 ≤ 4 * n)]
  have herase : ∀ idx : Fin (4 * n),
      (((periodicLapS n s).submatrix
        (Subtype.val : Finset.univ.erase idx → Fin (4 * n)) Subtype.val)).det =
      (periodicMinor n hn s idx).det := fun idx ↦ by
    rw [det_periodicMinor_eq_submatrix_ne hn s idx]
    let e₁ : (Finset.univ.erase idx : Set (Fin (4 * n))) ≃ {k : Fin (4 * n) // k ≠ idx} :=
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ x.1⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (Matrix.det_reindex_self e₁
      ((periodicLapS n s).submatrix
        (Subtype.val : Finset.univ.erase idx → Fin (4 * n)) Subtype.val)).symm
  simp_rw [herase]
  rw [← (finMulFourEquiv n).sum_comp, Fintype.sum_prod_type]
  have hblock : ∀ a : Fin n,
      (∑ r : Fin 4, (periodicMinor n hn s (finMulFourEquiv n (a, r))).det) =
      9 * Real.sqrt 14 * (muVal ^ n - nuVal ^ n) / 14 := by
    intro a
    rw [Fin.sum_univ_four]
    have h0 : (finMulFourEquiv n (a, 0)).val % 4 = 0 := by simp [finMulFourEquiv]
    have h1 : (finMulFourEquiv n (a, 1)).val % 4 = 1 := by simp [finMulFourEquiv]
    have h2 : (finMulFourEquiv n (a, 2)).val % 4 = 2 := by simp [finMulFourEquiv]
    have h3 : (finMulFourEquiv n (a, 3)).val % 4 = 3 := by simp [finMulFourEquiv]
    have m0 := det_minor_periodicLapS_mod_zero hn hs h0
    have m1 := det_minor_periodicLapS_mod_one hn hs h1
    have m2 := det_minor_periodicLapS_mod_two hn hs h2
    have m3 := det_minor_periodicLapS_mod_three hn hs h3
    rw [m0.1, m0.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2]
    ring
  simp_rw [hblock, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end DeletedPrincipalMinors

section VietaReciprocalSum

/-- Every eigenvalue of `periodicLapS n s` (`n ≥ 1`, `s ∈ {1, -1}`) is nonzero. -/
theorem eigenvalues_periodicLapS_ne_zero {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (j : Fin (4 * n)) :
    (isHermitian_periodicLapS n s).eigenvalues j ≠ 0 := by
  have hdet : (periodicLapS n s).det ≠ 0 := (det_periodicLapS_pos hn hs).ne'
  rw [(isHermitian_periodicLapS n s).det_eq_prod_eigenvalues] at hdet
  exact mod_cast Finset.prod_ne_zero_iff.mp hdet j (Finset.mem_univ j)

/-- Vieta's identity expressing the sum of reciprocals of the eigenvalues of `periodicLapS n s`
as `(-1) ^ (4 * n - 1) * (periodicLapS n s).charpoly.coeff 1 / (periodicLapS n s).det`. -/
theorem sum_inv_eigenvalues_periodicLapS_eq_div_det {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    (∑ j : Fin (4 * n), ((isHermitian_periodicLapS n s).eigenvalues j)⁻¹) =
      (-1 : ℝ) ^ (4 * n - 1) * (periodicLapS n s).charpoly.coeff 1 /
        (periodicLapS n s).det := by
  let hA := isHermitian_periodicLapS n s
  have hdet : (periodicLapS n s).det ≠ 0 := (det_periodicLapS_pos hn hs).ne'
  rw [eq_div_iff hdet]
  have hk : 4 * n - 1 ≤ 4 * n := by omega
  have hesymm := Matrix.eigenEsymm_eq_neg_one_pow_mul_coeff_charpoly (periodicLapS n s) hA hk
  rw [show 4 * n - (4 * n - 1) = 1 by omega] at hesymm
  have hprod : (periodicLapS n s).det = ∏ i : Fin (4 * n), hA.eigenvalues i := by
    simpa using hA.det_eq_prod_eigenvalues
  rw [← hesymm, Matrix.eigenEsymm_eq_sum_powersetCard,
    sum_powersetCard_pred_eq_sum_erase (by omega : 1 ≤ 4 * n), hprod, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ hA.eigenvalues (Finset.mem_univ j),
    inv_mul_cancel_left₀ (eigenvalues_periodicLapS_ne_zero hn hs j)]

/-- Explicit closed form of the reciprocal-eigenvalue sum of `periodicLapS n 1` for `n ≥ 1`. -/
theorem sum_inv_eigenvalues_periodicLapS_one {n : ℕ} (hn : 1 ≤ n) :
    (∑ j : Fin (4 * n), ((isHermitian_periodicLapS n 1).eigenvalues j)⁻¹) =
      9 * (n : ℝ) * Real.sqrt 14 / 14 *
        ((muVal ^ n - nuVal ^ n) / (muVal ^ n + nuVal ^ n + 2)) := by
  rw [sum_inv_eigenvalues_periodicLapS_eq_div_det hn (Or.inl rfl),
    neg_one_pow_mul_charpoly_coeff_one_periodicLapS hn (Or.inl rfl),
    det_periodicLapS_one hn]
  ring

/-- Explicit closed form of the reciprocal-eigenvalue sum of `periodicLapS n (-1)` for `n ≥ 1`. -/
theorem sum_inv_eigenvalues_periodicLapS_neg_one {n : ℕ} (hn : 1 ≤ n) :
    (∑ j : Fin (4 * n), ((isHermitian_periodicLapS n (-1)).eigenvalues j)⁻¹) =
      9 * (n : ℝ) * Real.sqrt 14 / 14 *
        ((muVal ^ n - nuVal ^ n) / (muVal ^ n + nuVal ^ n - 2)) := by
  rw [sum_inv_eigenvalues_periodicLapS_eq_div_det hn (Or.inr rfl),
    neg_one_pow_mul_charpoly_coeff_one_periodicLapS hn (Or.inr rfl),
    det_periodicLapS_neg_one hn]
  ring

/-- Concrete `n = 1` witness showing that the reciprocal-eigenvalue sum of `periodicLapS 1 1`
equals `9 / 4`, whereas replacing `+ 2` by `- 2` in the denominator yields `18 / 7 ≠ 9 / 4`. -/
theorem eq3_11_minus_two_discrepancy_n_one :
    (∑ j : Fin (4 * 1), ((isHermitian_periodicLapS 1 1).eigenvalues j)⁻¹) = 9 / 4 ∧
    (9 * (1 : ℝ) * Real.sqrt 14 / 14) *
      ((muVal ^ 1 - nuVal ^ 1) / (muVal ^ 1 + nuVal ^ 1 - 2)) = 18 / 7 ∧
    (∑ j : Fin (4 * 1), ((isHermitian_periodicLapS 1 1).eigenvalues j)⁻¹) ≠
      (9 * (1 : ℝ) * Real.sqrt 14 / 14) *
        ((muVal ^ 1 - nuVal ^ 1) / (muVal ^ 1 + nuVal ^ 1 - 2)) := by
  have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have hsum : (∑ j : Fin (4 * 1), ((isHermitian_periodicLapS 1 1).eigenvalues j)⁻¹) = 9 / 4 := by
    rw [sum_inv_eigenvalues_periodicLapS_one (le_refl 1), pow_one, pow_one, muVal_sub_nuVal,
      muVal_add_nuVal]
    norm_num
    linear_combination 9 / 56 * h14
  have hminus : (9 * (1 : ℝ) * Real.sqrt 14 / 14) *
      ((muVal ^ 1 - nuVal ^ 1) / (muVal ^ 1 + nuVal ^ 1 - 2)) = 18 / 7 := by
    rw [pow_one, pow_one, muVal_sub_nuVal, muVal_add_nuVal]
    norm_num
    linear_combination 9 / 49 * h14
  refine ⟨hsum, hminus, ?_⟩
  rw [hsum, hminus]
  norm_num

end VietaReciprocalSum

end Papers.arxiv_2205_00866
