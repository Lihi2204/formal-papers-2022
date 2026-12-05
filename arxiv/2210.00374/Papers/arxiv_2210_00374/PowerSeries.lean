module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdon E. Choque-Rivero, Monika Winklmeier,
   "Explicit relation between two resolvent matrices of the truncated Hausdorff matrix moment
   problem", arXiv:2210.00374, https://arxiv.org/abs/2210.00374. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00374.EvenMoments

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Power Series Expansions of `V^{(2n+1)}(z)` at `z = 0`

Appendix A of `arXiv:2210.00374` (first part): explicit block formulas for `V^{(2n+1)}(z)`
(–) and its power series expansion around `z = 0`.

## Main declarations

- `Papers.arxiv_2210_00374.hatAlphaEven`, `hatBetaEven`, `hatGammaEven`, `hatDeltaEven`,
  `hatResolventZeroEven`: Appendix A block entries (–) and
  `resolventZeroEven_eq_hatResolventZeroEven`.
- `Papers.arxiv_2210_00374.smul_inv_hankel_four_add_smul_inv_hankel_three`,
  `remsep1_aux`: auxiliary identities from .
- `Papers.arxiv_2210_00374.hatAlphaEven_eq_sum`, `hatGammaEven_eq_sum`, `hatBetaEven_eq_sum`,
  `hatDeltaEven_eq_sum`: component expansions in .
- `Papers.arxiv_2210_00374.coeffATilde`, `coeffATilde_zero`, `coeffATilde_one`,
  `coeffATilde_of_two_le`, `coeffATilde_factor_of_two_le`, `coeffATilde_succ_n`,
  `coeffATilde_add_two_n`, `coeffATilde_eq_zero_of_gt`, `hatResolventZeroEven_eq_sum`,
  `resolventZeroEven_eq_sum_of_ne`: power series at `z = 0` for `V^{(2n+1)}`.

## Source correspondence

- `TWO-submitted-2022-10-01.tex`:
  - Introduction (lines 340–343): .
  - Appendix A (lines 2468–2625): –, .

## Formalization Notes

- In : line 2528 writes `\sum_{j=1}^{n-1}` instead of `\sum_{j=1}^{n+1}`; lines
  2542–2550 print an incomplete first formula for `\widehat\delta^{2n+1}(z)` before the complete
  display on lines 2552–2562; line 2563 states `2 \le j \le n-1` instead of `2 \le j \le n`; and
  `\widetilde A_{n+1}` on line 2613 applies for `n \ge 1` (at `n = 0`, `n + 1 = 1` is
  `\widetilde A_1`).
-/

@[expose] public section

open Complex Matrix
open scoped ComplexConjugate ComplexOrder

namespace Papers.arxiv_2210_00374

section AppendixAEvenBlocks

variable {q : ℕ}

private lemma isUnit_det_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) : IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).mp hA

private lemma isUnit_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) : IsUnit Aᴴ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
  exact (isUnit_det_of_isUnit hA).star

private lemma conjTranspose_blockShiftResolvent_at_real (j q : ℕ) (t : ℝ) :
    (1 - (t : ℂ) • (blockShift j q)ᴴ) * (blockShiftResolvent j q (t : ℂ))ᴴ = 1 := by
  simpa [RCLike.star_def, Complex.conj_ofReal] using
    one_sub_smul_conjTranspose_blockShift_mul_resolvent j q (t : ℂ)

/-- Top-left block `\widehat{\alpha}^{(2n+1)}(z)` in Appendix A. -/
noncomputable def hatAlphaEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    Matrix (Fin q) (Fin q) ℂ :=
  1 + z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
    ((((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
      ((b : ℂ) • hankelMat a b s .four n + (a : ℂ) • hankelMat a b s .three n))⁻¹ *
    uVec s n)

/-- Definitional expansion of `hatAlphaEven`. -/
theorem hatAlphaEven_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    hatAlphaEven a b s n z =
      1 + z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
        ((((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
          ((b : ℂ) • hankelMat a b s .four n + (a : ℂ) • hankelMat a b s .three n))⁻¹ *
        uVec s n) := rfl

/-- Bottom-left block `\widehat{\gamma}^{(2n+1)}(z)` in Appendix A. -/
noncomputable def hatGammaEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    Matrix (Fin q) (Fin q) ℂ :=
  (uVec s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
    ((((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
      ((b : ℂ) • hankelMat a b s .four n + (a : ℂ) • hankelMat a b s .three n))⁻¹ *
    uVec s n

/-- Definitional expansion of `hatGammaEven`. -/
theorem hatGammaEven_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    hatGammaEven a b s n z =
      (uVec s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
        ((((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
          ((b : ℂ) • hankelMat a b s .four n + (a : ℂ) • hankelMat a b s .three n))⁻¹ *
        uVec s n := rfl

/-- Top-right block `\widehat{\beta}^{(2n+1)}(z)` in Appendix A. -/
noncomputable def hatBetaEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    Matrix (Fin q) (Fin q) ℂ :=
  ((z - (b : ℂ)) * (z - (a : ℂ))) •
    ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
      ((((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
        ((a : ℂ) • (hankelMat a b s .four n)⁻¹ + (b : ℂ) • (hankelMat a b s .three n)⁻¹)) *
      blockUnitVec n q)

/-- Definitional expansion of `hatBetaEven`. -/
theorem hatBetaEven_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    hatBetaEven a b s n z =
      ((z - (b : ℂ)) * (z - (a : ℂ))) •
        ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
          ((((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
            ((a : ℂ) • (hankelMat a b s .four n)⁻¹ + (b : ℂ) • (hankelMat a b s .three n)⁻¹)) *
          blockUnitVec n q) := rfl

/-- Bottom-right block `\widehat{\delta}^{(2n+1)}(z)` in Appendix A. -/
noncomputable def hatDeltaEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    Matrix (Fin q) (Fin q) ℂ :=
  1 + (uVec s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
    ((((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
      ((a : ℂ) • ((z - (b : ℂ)) •
          (((blockShiftResolvent n q (a : ℂ))ᴴ)⁻¹ * (hankelMat a b s .four n)⁻¹)) +
        (b : ℂ) • ((z - (a : ℂ)) •
          (((blockShiftResolvent n q (b : ℂ))ᴴ)⁻¹ * (hankelMat a b s .three n)⁻¹)))) *
    blockUnitVec n q

/-- Definitional expansion of `hatDeltaEven`. -/
theorem hatDeltaEven_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    hatDeltaEven a b s n z =
      1 + (uVec s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
        ((((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
          ((a : ℂ) • ((z - (b : ℂ)) •
              (((blockShiftResolvent n q (a : ℂ))ᴴ)⁻¹ * (hankelMat a b s .four n)⁻¹)) +
            (b : ℂ) • ((z - (a : ℂ)) •
              (((blockShiftResolvent n q (b : ℂ))ᴴ)⁻¹ * (hankelMat a b s .three n)⁻¹)))) *
        blockUnitVec n q := rfl

/-- Polynomial resolvent matrix `V^{(2n+1)}(z)` constructed from Appendix A blocks
(–), removing the apparent singularity at `z = a` from
. -/
noncomputable def hatResolventZeroEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (z : ℂ) : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  Matrix.fromBlocks (hatAlphaEven a b s n z) (hatBetaEven a b s n z)
    (hatGammaEven a b s n z) (hatDeltaEven a b s n z)

/-- Definitional expansion of `hatResolventZeroEven`. -/
theorem hatResolventZeroEven_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (z : ℂ) :
    hatResolventZeroEven a b s n z =
      Matrix.fromBlocks (hatAlphaEven a b s n z) (hatBetaEven a b s n z)
        (hatGammaEven a b s n z) (hatDeltaEven a b s n z) := rfl

private lemma shiftedHankelMat_one_eq_avg {a b : ℝ} (hab : a ≠ b)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    (((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
        ((b : ℂ) • hankelMat a b s .four n + (a : ℂ) • hankelMat a b s .three n) =
      shiftedHankelMat a b s .one n := by
  have h := shiftedHankelMat_one_eq hab s n
  ext x y
  have he := congrFun (congrFun h x) y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul] at he ⊢
  linear_combination -he

/-- Equality  in :
`a H_{4,n}^{-1} + b H_{3,n}^{-1} = (b - a) H_{4,n}^{-1} \widetilde H_{1,n} H_{3,n}^{-1}`. -/
theorem smul_inv_hankel_four_add_smul_inv_hankel_three (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (hH3 : IsUnit (hankelMat a b s .three n)) (hH4 : IsUnit (hankelMat a b s .four n)) :
    (a : ℂ) • (hankelMat a b s .four n)⁻¹ + (b : ℂ) • (hankelMat a b s .three n)⁻¹ =
      ((b - a : ℝ) : ℂ) • ((hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
        (hankelMat a b s .three n)⁻¹) := by
  have h3R : hankelMat a b s .three n * (hankelMat a b s .three n)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_det_of_isUnit hH3)
  have h4L : (hankelMat a b s .four n)⁻¹ * hankelMat a b s .four n = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_det_of_isUnit hH4)
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, sub_smul_shiftedHankelMat_one_eq, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc (hankelMat a b s .four n)⁻¹, h3R, Matrix.mul_one, h4L, Matrix.one_mul]

private lemma inv_avg_hankel_eq {a b : ℝ} (hab : a ≠ b) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (hH3 : IsUnit (hankelMat a b s .three n)) (hH4 : IsUnit (hankelMat a b s .four n)) :
    (((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
        ((a : ℂ) • (hankelMat a b s .four n)⁻¹ + (b : ℂ) • (hankelMat a b s .three n)⁻¹) =
      (hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
        (hankelMat a b s .three n)⁻¹ := by
  rw [smul_inv_hankel_four_add_smul_inv_hankel_three a b s n hH3 hH4, smul_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), Complex.ofReal_one, one_smul]

/-- Simplified form of `hatAlphaEven`: `I + z v_n^* R_n^*(\bar z) \widetilde H_{1,n}^{-1} u_n`. -/
theorem hatAlphaEven_eq {a b : ℝ} (hab : a ≠ b) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (z : ℂ) :
    hatAlphaEven a b s n z =
      1 + z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
        (shiftedHankelMat a b s .one n)⁻¹ * uVec s n) := by
  rw [hatAlphaEven_def, shiftedHankelMat_one_eq_avg hab]

/-- Simplified form of `hatGammaEven`: `u_n^* R_n^*(\bar z) \widetilde H_{1,n}^{-1} u_n`. -/
theorem hatGammaEven_eq {a b : ℝ} (hab : a ≠ b) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (z : ℂ) :
    hatGammaEven a b s n z =
      (uVec s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
        (shiftedHankelMat a b s .one n)⁻¹ * uVec s n := by
  rw [hatGammaEven_def, shiftedHankelMat_one_eq_avg hab]

/-- Simplified form of `hatBetaEven`:
`(z - b)(z - a) v_n^* R_n^*(\bar z) H_{4,n}^{-1} \widetilde H_{1,n} H_{3,n}^{-1} v_n`. -/
theorem hatBetaEven_eq {a b : ℝ} (hab : a ≠ b) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (hH3 : IsUnit (hankelMat a b s .three n)) (hH4 : IsUnit (hankelMat a b s .four n)) (z : ℂ) :
    hatBetaEven a b s n z =
      ((z - (b : ℂ)) * (z - (a : ℂ))) •
        ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
          ((hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
            (hankelMat a b s .three n)⁻¹) *
          blockUnitVec n q) := by
  rw [hatBetaEven_def, inv_avg_hankel_eq hab s n hH3 hH4]

private lemma inv_conjTranspose_blockShiftResolvent_at_real (j q : ℕ) (t : ℝ) :
    ((blockShiftResolvent j q (t : ℂ))ᴴ)⁻¹ = 1 - (t : ℂ) • (blockShift j q)ᴴ := by
  apply Matrix.inv_eq_right_inv
  simpa [RCLike.star_def, Complex.conj_ofReal] using
    conjTranspose_blockShiftResolvent_mul_one_sub_smul j q (t : ℂ)

private lemma inv_hankel_four_mul_uVec4_sub_blockUnitVec_mul_matMEven (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH4 : IsUnit (hankelMat a b s .four n)) (hHt1 : IsUnit (shiftedHankelMat a b s .one n)) :
    (hankelMat a b s .four n)⁻¹ * (uVec4 a s n - blockUnitVec n q * matMEven a b s n) =
      (shiftedHankelMat a b s .one n)⁻¹ * uVec s n := by
  have hV670 := congrArg Matrix.conjTranspose
    (smul_uVec_mul_conjTranspose_blockUnitVec_add_shiftedHankelMat_sub_hankelMat_four a b s n)
  rw [Matrix.conjTranspose_zero, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, (isHermitian_shiftedHankelMat a b s hs .one n).eq,
    (isHermitian_hankelMat a b s hs .four n).eq] at hV670
  have hHt1R : shiftedHankelMat a b s .one n * (shiftedHankelMat a b s .one n)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_det_of_isUnit hHt1)
  have hH4L : (hankelMat a b s .four n)⁻¹ * hankelMat a b s .four n = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_det_of_isUnit hH4)
  have hrel :
      uVec4 a s n - blockUnitVec n q * matMEven a b s n =
        hankelMat a b s .four n * ((shiftedHankelMat a b s .one n)⁻¹ * uVec s n) := by
    have hmul := congrArg (· * ((shiftedHankelMat a b s .one n)⁻¹ * uVec s n)) hV670
    rw [Matrix.zero_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.mul_assoc (1 - (a : ℂ) • blockShift n q),
      ← Matrix.mul_assoc (shiftedHankelMat a b s .one n), hHt1R, Matrix.one_mul, ← uVec4_def]
      at hmul
    rw [matMEven_def, Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_smul,
      ← Matrix.mul_assoc (blockUnitVec n q)]
    ext x y
    have hm := congrFun (congrFun hmul x) y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, Matrix.mul_assoc] at hm ⊢
    linear_combination hm
  rw [hrel, ← Matrix.mul_assoc, hH4L, Matrix.one_mul]

private lemma inv_shifted_three_four_coupling (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    {n : ℕ} (hH3 : IsUnit (hankelMat a b s .three n)) (hH4 : IsUnit (hankelMat a b s .four n))
    (hHt1 : IsUnit (shiftedHankelMat a b s .one n)) :
    (b : ℂ) • ((shiftedHankelMat a b s .one n)⁻¹ * uVec s n * (blockUnitVec n q)ᴴ *
        ((hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
          (hankelMat a b s .three n)⁻¹)) =
      -((1 - (b : ℂ) • (blockShift n q)ᴴ) * ((hankelMat a b s .four n)⁻¹ *
          shiftedHankelMat a b s .one n * (hankelMat a b s .three n)⁻¹)) -
        (hankelMat a b s .four n)⁻¹ := by
  have hV672 :=
    smul_uVec_mul_conjTranspose_blockUnitVec_add_shiftedHankelMat_add_hankelMat_three a b s n
  have hHt1L : (shiftedHankelMat a b s .one n)⁻¹ * shiftedHankelMat a b s .one n = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_det_of_isUnit hHt1)
  have hcomm := inv_hankelMat_four_mul_shiftedHankelMat_mul_inv_hankelMat_three a b s n hH3 hH4
  let K := (hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
    (hankelMat a b s .three n)⁻¹
  have hH3K : (shiftedHankelMat a b s .one n)⁻¹ * hankelMat a b s .three n * K =
      (hankelMat a b s .four n)⁻¹ := by
    change (shiftedHankelMat a b s .one n)⁻¹ * hankelMat a b s .three n *
        ((hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
          (hankelMat a b s .three n)⁻¹) = _
    rw [hcomm]
    calc
      (shiftedHankelMat a b s .one n)⁻¹ * hankelMat a b s .three n *
            ((hankelMat a b s .three n)⁻¹ * shiftedHankelMat a b s .one n *
              (hankelMat a b s .four n)⁻¹)
          = (shiftedHankelMat a b s .one n)⁻¹ *
              ((hankelMat a b s .three n * (hankelMat a b s .three n)⁻¹) *
                shiftedHankelMat a b s .one n) * (hankelMat a b s .four n)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (hankelMat a b s .four n)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ (isUnit_det_of_isUnit hH3), Matrix.one_mul,
              Matrix.mul_assoc _ (shiftedHankelMat a b s .one n),
              ← Matrix.mul_assoc (shiftedHankelMat a b s .one n)⁻¹, hHt1L, Matrix.one_mul]
  have hmul := congrArg (fun M ↦ (shiftedHankelMat a b s .one n)⁻¹ * M * K) hV672
  rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul,
    Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_assoc _ (shiftedHankelMat a b s .one n),
    ← Matrix.mul_assoc (shiftedHankelMat a b s .one n)⁻¹, hHt1L, Matrix.one_mul, hH3K] at hmul
  ext x y
  have he := congrFun (congrFun hmul x) y
  simp only [K, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.zero_apply, Matrix.mul_assoc] at he ⊢
  linear_combination he

private lemma resolvent_sub_smul_eq (j q : ℕ) (t w : ℂ) :
    w • ((blockShiftResolvent j q (star w))ᴴ * (1 - t • (blockShift j q)ᴴ)) - t • 1 =
      (w - t) • (blockShiftResolvent j q (star w))ᴴ := by
  have h1 : (1 : Matrix (Fin (j + 1) × Fin q) (Fin (j + 1) × Fin q) ℂ) =
      (blockShiftResolvent j q (star w))ᴴ * (1 - w • (blockShift j q)ᴴ) := by
    symm
    simp [RCLike.star_def]
  nth_rw 2 [h1]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul]
  ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma auxResolventEven_toBlocks₁₁ {a b : ℝ} (hab : a ≠ b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH4 : IsUnit (hankelMat a b s .four n)) (hHt1 : IsUnit (shiftedHankelMat a b s .one n))
    (z : ℂ) :
    kovAlpha a b s .four n z + kovBeta a b s .four n z * matMEven a b s n =
      hatAlphaEven a b s n z := by
  rw [kovAlpha_def, kovBeta_def, uVecR_four, hatAlphaEven_eq hab]
  calc
    1 + z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
          (hankelMat a b s .four n)⁻¹ * uVec4 a s n) +
        -(z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
          (hankelMat a b s .four n)⁻¹ * blockUnitVec n q)) * matMEven a b s n
        = 1 + z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
            ((hankelMat a b s .four n)⁻¹ *
              (uVec4 a s n - blockUnitVec n q * matMEven a b s n))) := by
          rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_sub]
          simp only [Matrix.mul_assoc, add_assoc, sub_eq_add_neg, smul_add, smul_neg]
    _ = 1 + z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
          (shiftedHankelMat a b s .one n)⁻¹ * uVec s n) := by
          rw [inv_hankel_four_mul_uVec4_sub_blockUnitVec_mul_matMEven a b s hs hH4 hHt1]
          simp only [Matrix.mul_assoc]

private lemma auxResolventEven_toBlocks₂₁ {a b : ℝ} (hab : a ≠ b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH4 : IsUnit (hankelMat a b s .four n)) (hHt1 : IsUnit (shiftedHankelMat a b s .one n))
    (z : ℂ) :
    kovGamma a b s .four n z + kovDelta a b s .four n z * matMEven a b s n =
      (z - (a : ℂ)) • hatGammaEven a b s n z := by
  have h1 :
      kovGamma a b s .four n z + kovDelta a b s .four n z * matMEven a b s n =
        matMEven a b s n + z • ((uVec4 a s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
          ((hankelMat a b s .four n)⁻¹ * (uVec4 a s n - blockUnitVec n q * matMEven a b s n))) := by
    rw [kovGamma_def, kovDelta_def, uVecR_four]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_assoc]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h1, hatGammaEven_eq hab,
    inv_hankel_four_mul_uVec4_sub_blockUnitVec_mul_matMEven a b s hs hH4 hHt1, matMEven_def]
  have hu4 : (uVec4 a s n)ᴴ = (uVec s n)ᴴ * (1 - (a : ℂ) • (blockShift n q)ᴴ) := by
    rw [uVec4_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal]
  have hcomm : (1 - (a : ℂ) • (blockShift n q)ᴴ) * (blockShiftResolvent n q (star z))ᴴ =
      (blockShiftResolvent n q (star z))ᴴ * (1 - (a : ℂ) • (blockShift n q)ᴴ) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_smul, conjTranspose_blockShiftResolvent_mul_conjTranspose_blockShift]
  have hmid :
      -((a : ℂ) • ((uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ * uVec s n)) +
          z • ((uVec4 a s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
            ((shiftedHankelMat a b s .one n)⁻¹ * uVec s n)) =
        (uVec s n)ᴴ *
          (z • ((blockShiftResolvent n q (star z))ᴴ * (1 - (a : ℂ) • (blockShift n q)ᴴ)) -
            (a : ℂ) • 1) * (shiftedHankelMat a b s .one n)⁻¹ * uVec s n := by
    rw [hu4, Matrix.mul_assoc (uVec s n)ᴴ (1 - _) (blockShiftResolvent n q (star z))ᴴ, hcomm]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_assoc]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hmid, resolvent_sub_smul_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

private lemma auxResolventEven_toBlocks₁₂_core {q n : ℕ} (b : ℝ) (z : ℂ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (H4i H1ti K : Matrix (Fin (n + 1) × Fin q) (Fin (n + 1) × Fin q) ℂ)
    (hinv : (b : ℂ) • (H1ti * uVec s n * (blockUnitVec n q)ᴴ * K) =
      -((1 - (b : ℂ) • (blockShift n q)ᴴ) * K) - H4i) :
    (1 + z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ * H1ti * uVec s n)) *
        (-((b : ℂ) • ((blockUnitVec n q)ᴴ * K * blockUnitVec n q))) -
      z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ * H4i * blockUnitVec n q) =
    (z - (b : ℂ)) •
      ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ * K * blockUnitVec n q) := by
  have hinv' :
      -((b : ℂ) • (H1ti * uVec s n * (blockUnitVec n q)ᴴ * K)) - H4i =
        (1 - (b : ℂ) • (blockShift n q)ᴴ) * K := by
    ext x y
    have he := congrFun (congrFun hinv x) y
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at he ⊢
    linear_combination -he
  have hdist :
      (1 + z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ * H1ti * uVec s n)) *
          (-((b : ℂ) • ((blockUnitVec n q)ᴴ * K * blockUnitVec n q))) -
        z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ * H4i * blockUnitVec n q) =
      -((b : ℂ) • ((blockUnitVec n q)ᴴ * K * blockUnitVec n q)) +
        z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
          (-((b : ℂ) • (H1ti * uVec s n * (blockUnitVec n q)ᴴ * K)) - H4i) *
          blockUnitVec n q) := by
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hdist, hinv']
  have hmid :
      -((b : ℂ) • ((blockUnitVec n q)ᴴ * K * blockUnitVec n q)) +
          z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
            ((1 - (b : ℂ) • (blockShift n q)ᴴ) * K) * blockUnitVec n q) =
        (blockUnitVec n q)ᴴ *
          (z • ((blockShiftResolvent n q (star z))ᴴ * (1 - (b : ℂ) • (blockShift n q)ᴴ)) -
            (b : ℂ) • 1) * K * blockUnitVec n q := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hmid, resolvent_sub_smul_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

private lemma auxResolventEven_toBlocks₁₂ {a b : ℝ}
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH3 : IsUnit (hankelMat a b s .three n)) (hH4 : IsUnit (hankelMat a b s .four n))
    (hHt1 : IsUnit (shiftedHankelMat a b s .one n)) (hab : a ≠ b) (z : ℂ) :
    kovAlpha a b s .four n z * matNEven a b s n +
        kovBeta a b s .four n z * (1 + matMEven a b s n * matNEven a b s n) =
      (z - (b : ℂ)) •
        ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
          ((hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
            (hankelMat a b s .three n)⁻¹) *
          blockUnitVec n q) := by
  have h1 :
      kovAlpha a b s .four n z * matNEven a b s n +
          kovBeta a b s .four n z * (1 + matMEven a b s n * matNEven a b s n) =
        (kovAlpha a b s .four n z + kovBeta a b s .four n z * matMEven a b s n) *
          matNEven a b s n + kovBeta a b s .four n z := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.add_mul,
      add_comm (kovBeta a b s .four n z), add_assoc]
  rw [h1, auxResolventEven_toBlocks₁₁ hab hs hH4 hHt1, hatAlphaEven_eq hab, kovBeta_def,
    matNEven_def, ← sub_eq_add_neg]
  simpa only [Matrix.mul_assoc] using
    auxResolventEven_toBlocks₁₂_core b z s (hankelMat a b s .four n)⁻¹
      (shiftedHankelMat a b s .one n)⁻¹
      ((hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n * (hankelMat a b s .three n)⁻¹)
      (inv_shifted_three_four_coupling a b s hH3 hH4 hHt1)

private lemma auxResolventEven_toBlocks₂₂_core {q n : ℕ} (a b : ℝ) (hab : a ≠ b) (z : ℂ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (H4i H3i H1ti K : Matrix (Fin (n + 1) × Fin q) (Fin (n + 1) × Fin q) ℂ)
    (hK_avg : ((b - a : ℝ) : ℂ) • K = (a : ℂ) • H4i + (b : ℂ) • H3i)
    (hinv : (b : ℂ) • (H1ti * uVec s n * (blockUnitVec n q)ᴴ * K) =
      -((1 - (b : ℂ) • (blockShift n q)ᴴ) * K) - H4i) :
    -((z - (a : ℂ)) • ((b : ℂ) • (H1ti * uVec s n * (blockUnitVec n q)ᴴ * K))) -
        z • ((1 - (a : ℂ) • (blockShift n q)ᴴ) * H4i) =
      (((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
        ((a : ℂ) • ((z - (b : ℂ)) • ((1 - (a : ℂ) • (blockShift n q)ᴴ) * H4i)) +
          (b : ℂ) • ((z - (a : ℂ)) • ((1 - (b : ℂ) • (blockShift n q)ᴴ) * H3i))) := by
  let Ta := 1 - (a : ℂ) • (blockShift n q)ᴴ
  let Tb := 1 - (b : ℂ) • (blockShift n q)ᴴ
  have hT : Ta * H4i = H4i - (a : ℂ) • ((blockShift n q)ᴴ * H4i) := by
    simp only [Ta, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  have hTb_mul :
      Tb * (((b - a : ℝ) : ℂ) • K) =
        (a : ℂ) • H4i + (b : ℂ) • (Tb * H3i) -
          (a : ℂ) • ((b : ℂ) • ((blockShift n q)ᴴ * H4i)) := by
    rw [hK_avg, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      show Tb * H4i = H4i - (b : ℂ) • ((blockShift n q)ᴴ * H4i) by
        simp only [Tb, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hLHS :
      ((b - a : ℝ) : ℂ) • (-((z - (a : ℂ)) • (-(Tb * K) - H4i)) - z • (Ta * H4i)) =
        (a : ℂ) • ((z - (b : ℂ)) • (Ta * H4i)) +
          (b : ℂ) • ((z - (a : ℂ)) • (Tb * H3i)) := by
    have hsub :
        ((b - a : ℝ) : ℂ) • (-((z - (a : ℂ)) • (-(Tb * K) - H4i)) - z • (Ta * H4i)) =
          (z - (a : ℂ)) • (Tb * (((b - a : ℝ) : ℂ) • K)) +
            ((b - a : ℝ) : ℂ) • ((z - (a : ℂ)) • H4i) -
            ((b - a : ℝ) : ℂ) • (z • (Ta * H4i)) := by
      rw [Matrix.mul_smul Tb ((b - a : ℝ) : ℂ) K]
      ext x y
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    rw [hsub, hTb_mul, hT]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hinv]
  have h2 := congrArg ((((b - a : ℝ)⁻¹ : ℝ) : ℂ) • ·) hLHS
  rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm),
    Complex.ofReal_one, one_smul] at h2
  exact h2

private lemma auxResolventEven_toBlocks₂₂ {a b : ℝ} (hab : a ≠ b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH3 : IsUnit (hankelMat a b s .three n)) (hH4 : IsUnit (hankelMat a b s .four n))
    (hHt1 : IsUnit (shiftedHankelMat a b s .one n)) (z : ℂ) :
    kovGamma a b s .four n z * matNEven a b s n +
        kovDelta a b s .four n z * (1 + matMEven a b s n * matNEven a b s n) =
      hatDeltaEven a b s n z := by
  have h1 :
      kovGamma a b s .four n z * matNEven a b s n +
          kovDelta a b s .four n z * (1 + matMEven a b s n * matNEven a b s n) =
        (kovGamma a b s .four n z + kovDelta a b s .four n z * matMEven a b s n) *
          matNEven a b s n + kovDelta a b s .four n z := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.add_mul,
      add_comm (kovDelta a b s .four n z), add_assoc]
  rw [h1, auxResolventEven_toBlocks₂₁ hab hs hH4 hHt1, hatGammaEven_eq hab, kovDelta_def,
    uVecR_four, matNEven_def, hatDeltaEven_def,
    inv_conjTranspose_blockShiftResolvent_at_real, inv_conjTranspose_blockShiftResolvent_at_real]
  have hu4 : (uVec4 a s n)ᴴ = (uVec s n)ᴴ * (1 - (a : ℂ) • (blockShift n q)ᴴ) := by
    rw [uVec4_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal]
  have hcomm : (1 - (a : ℂ) • (blockShift n q)ᴴ) * (blockShiftResolvent n q (star z))ᴴ =
      (blockShiftResolvent n q (star z))ᴴ * (1 - (a : ℂ) • (blockShift n q)ᴴ) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_smul, conjTranspose_blockShiftResolvent_mul_conjTranspose_blockShift]
  have hcore := auxResolventEven_toBlocks₂₂_core a b hab z s (hankelMat a b s .four n)⁻¹
    (hankelMat a b s .three n)⁻¹ (shiftedHankelMat a b s .one n)⁻¹
    ((hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n * (hankelMat a b s .three n)⁻¹)
    (smul_inv_hankel_four_add_smul_inv_hankel_three a b s n hH3 hH4).symm
    (inv_shifted_three_four_coupling a b s hH3 hH4 hHt1)
  have hmid :
      (z - (a : ℂ)) • ((uVec s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
            (shiftedHankelMat a b s .one n)⁻¹ * uVec s n) *
          (-((b : ℂ) • ((blockUnitVec n q)ᴴ * (hankelMat a b s .four n)⁻¹ *
            shiftedHankelMat a b s .one n * (hankelMat a b s .three n)⁻¹ * blockUnitVec n q))) +
        (1 - z • ((uVec4 a s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
          (hankelMat a b s .four n)⁻¹ * blockUnitVec n q)) =
        1 + (uVec s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
          (-((z - (a : ℂ)) • ((b : ℂ) • ((shiftedHankelMat a b s .one n)⁻¹ * uVec s n *
              (blockUnitVec n q)ᴴ *
              ((hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
                (hankelMat a b s .three n)⁻¹)))) -
            z • ((1 - (a : ℂ) • (blockShift n q)ᴴ) * (hankelMat a b s .four n)⁻¹)) *
          blockUnitVec n q := by
    rw [hu4, Matrix.mul_assoc (uVec s n)ᴴ (1 - _) (blockShiftResolvent n q (star z))ᴴ, hcomm]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_assoc]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hmid, hcore]

/-- Explicit Appendix A representation of `V^{(2n+1)}(z)` (–):
for all `z ≠ a`, `resolventZeroEven a b s n z = hatResolventZeroEven a b s n z`. -/
theorem resolventZeroEven_eq_hatResolventZeroEven {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hEven : IsHausdorffPosDefEven a b s n) (hHt : IsEvenResolventInvertible a b s n)
    {z : ℂ} (hz : z ≠ (a : ℂ)) :
    resolventZeroEven a b s n z = hatResolventZeroEven a b s n z := by
  have hH3 := (hankelMat_three_posDef_of_even le_rfl hEven).isUnit
  have hH4 := (hankelMat_four_posDef_of_even le_rfl hEven).isUnit
  have hHt1 := isUnit_shiftedHankelMat_one_of_even_invertible hHt
  have hza : z - (a : ℂ) ≠ 0 := sub_ne_zero.mpr hz
  have hV4 :
      auxResolventEven a b s n z =
        Matrix.fromBlocks (hatAlphaEven a b s n z)
          ((z - (b : ℂ)) • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
            ((hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
              (hankelMat a b s .three n)⁻¹) * blockUnitVec n q))
          ((z - (a : ℂ)) • hatGammaEven a b s n z) (hatDeltaEven a b s n z) := by
    rw [auxResolventEven_def, kovalishinaResolvent_eq_fromBlocks, matCEven_def, matDEven_def,
      Matrix.mul_assoc, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, add_zero]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, add_comm (matMEven a b s n * matNEven a b s n) 1]
    rw [auxResolventEven_toBlocks₁₁ hab.ne hs hH4 hHt1 z,
      auxResolventEven_toBlocks₁₂ hs hH3 hH4 hHt1 hab.ne z,
      auxResolventEven_toBlocks₂₁ hab.ne hs hH4 hHt1 z,
      auxResolventEven_toBlocks₂₂ hab.ne hs hH3 hH4 hHt1 z]
  rw [resolventZeroEven_def, hV4, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul, smul_smul]
  rw [inv_mul_cancel₀ hza, mul_inv_cancel₀ hza, one_smul, one_smul,
    mul_comm (z - (a : ℂ)) (z - (b : ℂ)), ← hatBetaEven_eq hab.ne s n hH3 hH4 z,
    hatResolventZeroEven_def]

end AppendixAEvenBlocks

section ExpansionZeroEven

variable {q : ℕ}

private lemma conjTranspose_blockShift_pow_eq_zero_of_le (j q ℓ : ℕ) (hℓ : j + 1 ≤ ℓ) :
    ((blockShift j q)ᴴ) ^ ℓ = 0 := by
  rw [← Matrix.conjTranspose_pow, blockShift_pow_eq_zero_of_le j q ℓ hℓ,
    Matrix.conjTranspose_zero]

private lemma conjTranspose_blockShift_pow_succ_eq_zero (j q : ℕ) :
    ((blockShift j q)ᴴ) ^ (j + 1) = 0 :=
  conjTranspose_blockShift_pow_eq_zero_of_le j q (j + 1) le_rfl

private lemma sum_Icc_one_succ {E : Type*} [AddCommMonoid E] [Module ℂ E] (n : ℕ) (z : ℂ)
    (f : ℕ → E) :
    ∑ j ∈ Finset.Icc 1 (n + 1), z ^ j • f (j - 1) =
      z • f 0 + ∑ k ∈ Finset.range n, z ^ (k + 2) • f (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, add_assoc]
    simp

private lemma sum_Icc_two_add_two {E : Type*} [AddCommMonoid E] [Module ℂ E] (n : ℕ) (z : ℂ)
    (f : ℕ → E) :
    ∑ j ∈ Finset.Icc 2 (n + 2), z ^ j • f (j - 2) =
      ∑ k ∈ Finset.range (n + 1), z ^ (k + 2) • f k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_range_succ (fun k ↦ z ^ (k + 2) • f k) (m + 1)]
    simp [Nat.add_right_comm]

private lemma sum_range_add_three_split {E : Type*} [AddCommMonoid E] (n : ℕ)
    (f : ℕ → E) :
    ∑ j ∈ Finset.range (n + 3), f j = f 0 + f 1 + ∑ k ∈ Finset.range (n + 1), f (k + 2) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  abel

private lemma fromBlocks_congr {l m n o α : Type*}
    {A₁ A₂ : Matrix l n α} {B₁ B₂ : Matrix l o α}
    {C₁ C₂ : Matrix m n α} {D₁ D₂ : Matrix m o α}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂) (hD : D₁ = D₂) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ = Matrix.fromBlocks A₂ B₂ C₂ D₂ := by
  subst hA hB hC hD
  rfl

/-- Auxiliary matrix identity in  (lines 2513–2523):
`a(z - b) R_n^{*-1}(a) H_{4,n}^{-1} + b(z - a) R_n^{*-1}(b) H_{3,n}^{-1}` expressed in terms of
`H_{1,n}`, `\widetilde H_{1,n}`, `H_{3,n}^{-1}`, and `H_{4,n}^{-1}`. -/
theorem remsep1_aux (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (hH3 : IsUnit (hankelMat a b s .three n)) (hH4 : IsUnit (hankelMat a b s .four n)) (z : ℂ) :
    (a : ℂ) • ((z - (b : ℂ)) •
          (((blockShiftResolvent n q (a : ℂ))ᴴ)⁻¹ * (hankelMat a b s .four n)⁻¹)) +
        (b : ℂ) • ((z - (a : ℂ)) •
          (((blockShiftResolvent n q (b : ℂ))ᴴ)⁻¹ * (hankelMat a b s .three n)⁻¹)) =
      ((b - a : ℝ) : ℂ) •
        ((((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ * (hankelMat a b s .four n)⁻¹ *
            shiftedHankelMat a b s .one n -
            (hankelMat a b s .four n)⁻¹ * hankelMat a b s .one n) +
          z • ((hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n +
            (blockShift n q)ᴴ * (hankelMat a b s .four n)⁻¹ *
              (((a * b : ℝ) : ℂ) • hankelMat a b s .one n -
                ((a + b : ℝ) : ℂ) • shiftedHankelMat a b s .one n))) *
          (hankelMat a b s .three n)⁻¹) := by
  rw [inv_conjTranspose_blockShiftResolvent_at_real, inv_conjTranspose_blockShiftResolvent_at_real]
  have h3R : hankelMat a b s .three n * (hankelMat a b s .three n)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_det_of_isUnit hH3)
  have h4L : (hankelMat a b s .four n)⁻¹ * hankelMat a b s .four n = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_det_of_isUnit hH4)
  have hsub_H1 :
      ((b - a : ℝ) : ℂ) • hankelMat a b s .one n =
        hankelMat a b s .three n + hankelMat a b s .four n := by
    rw [hankelMat_three_eq, hankelMat_four_eq]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hH1_prod :
      ((b - a : ℝ) : ℂ) • ((hankelMat a b s .four n)⁻¹ * hankelMat a b s .one n *
          (hankelMat a b s .three n)⁻¹) =
        (hankelMat a b s .three n)⁻¹ + (hankelMat a b s .four n)⁻¹ := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, hsub_H1, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc (hankelMat a b s .four n)⁻¹, h3R, Matrix.mul_one, h4L, Matrix.one_mul,
      add_comm (hankelMat a b s .four n)⁻¹]
  have hHt1_prod :
      ((b - a : ℝ) : ℂ) • ((hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
          (hankelMat a b s .three n)⁻¹) =
        (a : ℂ) • (hankelMat a b s .four n)⁻¹ + (b : ℂ) • (hankelMat a b s .three n)⁻¹ :=
    (smul_inv_hankel_four_add_smul_inv_hankel_three a b s n hH3 hH4).symm
  let H4i := (hankelMat a b s .four n)⁻¹
  let H3i := (hankelMat a b s .three n)⁻¹
  let T := (blockShift n q)ᴴ
  have hT_H1 :
      ((b - a : ℝ) : ℂ) • (T * H4i * hankelMat a b s .one n * H3i) = T * (H3i + H4i) := by
    rw [← hH1_prod]
    simp only [Matrix.mul_smul, Matrix.mul_assoc, T, H4i, H3i]
  have hT_Ht1 :
      ((b - a : ℝ) : ℂ) • (T * H4i * shiftedHankelMat a b s .one n * H3i) =
        T * ((a : ℂ) • H4i + (b : ℂ) • H3i) := by
    rw [← hHt1_prod]
    simp only [Matrix.mul_smul, Matrix.mul_assoc, T, H4i, H3i]
  have hRHS :
      ((b - a : ℝ) : ℂ) •
        ((((a * b : ℝ) : ℂ) • (T * H4i * shiftedHankelMat a b s .one n -
            H4i * hankelMat a b s .one n) +
          z • (H4i * shiftedHankelMat a b s .one n +
            T * H4i * (((a * b : ℝ) : ℂ) • hankelMat a b s .one n -
              ((a + b : ℝ) : ℂ) • shiftedHankelMat a b s .one n))) *
          H3i) =
        ((a * b : ℝ) : ℂ) • (T * ((a : ℂ) • H4i + (b : ℂ) • H3i)) -
          ((a * b : ℝ) : ℂ) • (H3i + H4i) +
          (z • ((a : ℂ) • H4i + (b : ℂ) • H3i) +
            (z • (((a * b : ℝ) : ℂ) • (T * (H3i + H4i)) -
              ((a + b : ℝ) : ℂ) • (T * ((a : ℂ) • H4i + (b : ℂ) • H3i))))) := by
    have hsplit :
        ((b - a : ℝ) : ℂ) •
          ((((a * b : ℝ) : ℂ) • (T * H4i * shiftedHankelMat a b s .one n -
              H4i * hankelMat a b s .one n) +
            z • (H4i * shiftedHankelMat a b s .one n +
              T * H4i * (((a * b : ℝ) : ℂ) • hankelMat a b s .one n -
                ((a + b : ℝ) : ℂ) • shiftedHankelMat a b s .one n))) *
            H3i) =
          ((a * b : ℝ) : ℂ) • (((b - a : ℝ) : ℂ) •
              (T * H4i * shiftedHankelMat a b s .one n * H3i)) -
            ((a * b : ℝ) : ℂ) • (((b - a : ℝ) : ℂ) • (H4i * hankelMat a b s .one n * H3i)) +
            (z • (((b - a : ℝ) : ℂ) • (H4i * shiftedHankelMat a b s .one n * H3i)) +
              z • (((a * b : ℝ) : ℂ) • (((b - a : ℝ) : ℂ) •
                  (T * H4i * hankelMat a b s .one n * H3i)) -
                ((a + b : ℝ) : ℂ) • (((b - a : ℝ) : ℂ) •
                  (T * H4i * shiftedHankelMat a b s .one n * H3i)))) := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        smul_add, smul_sub, smul_comm ((b - a : ℝ) : ℂ), Matrix.mul_assoc]
    rw [hsplit, hT_Ht1, hH1_prod, hHt1_prod, hT_H1]
  change (a : ℂ) • ((z - (b : ℂ)) • ((1 - (a : ℂ) • T) * H4i)) +
      (b : ℂ) • ((z - (a : ℂ)) • ((1 - (b : ℂ) • T) * H3i)) = _
  rw [hRHS]
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, T, H4i, H3i]
  push_cast
  ring

private lemma z_smul_conjTranspose_blockShiftResolvent_eq_sum (j q : ℕ) (z : ℂ) :
    z • (blockShiftResolvent j q (star z))ᴴ =
      ∑ ℓ ∈ Finset.Icc 1 (j + 1), z ^ ℓ • ((blockShift j q)ᴴ) ^ (ℓ - 1) := by
  rw [conjTranspose_blockShiftResolvent_conj, Finset.smul_sum]
  symm
  refine Finset.sum_bij (fun ℓ _ ↦ ℓ - 1) ?_ ?_ ?_ ?_
  · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; rw [Finset.mem_range]; omega
  · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ h; rw [Finset.mem_Icc] at hℓ₁ hℓ₂; omega
  · intro k hk; rw [Finset.mem_range] at hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
  · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ
    rw [smul_smul, show z * z ^ (ℓ - 1) = z ^ ((ℓ - 1) + 1) from (pow_succ' z (ℓ - 1)).symm,
      Nat.sub_add_cancel hℓ.1]

private lemma quad_smul_sum_poly {m : Type*} [Fintype m] [DecidableEq m]
    (T : Matrix m m ℂ) (n : ℕ) (hT1 : T ^ (n + 1) = 0) (hT2 : T ^ (n + 2) = 0)
    (ab apb z : ℂ) :
    (ab + (-apb * z) + z ^ 2) • (∑ k ∈ Finset.range (n + 1), z ^ k • T ^ k) =
      ab • 1 + z • (-apb • 1 + ab • T) +
        ∑ j ∈ Finset.Icc 2 (n + 2), z ^ j • (T ^ (j - 2) * (1 - apb • T + ab • T ^ 2)) := by
  have hsum0 :
      ab • ∑ k ∈ Finset.range (n + 1), z ^ k • T ^ k =
        ab • 1 + z • (ab • T) + ∑ k ∈ Finset.range (n + 1), z ^ (k + 2) • (ab • T ^ (k + 2)) := by
    have hext :
        ∑ k ∈ Finset.range (n + 1), z ^ k • (ab • T ^ k) =
          ∑ k ∈ Finset.range (n + 3), z ^ k • (ab • T ^ k) := by
      rw [Finset.sum_range_succ (fun k ↦ z ^ k • (ab • T ^ k)) (n + 2),
        Finset.sum_range_succ (fun k ↦ z ^ k • (ab • T ^ k)) (n + 1), hT1, hT2]
      simp
    rw [Finset.smul_sum]
    simp_rw [smul_comm ab (z ^ _)]
    rw [hext, sum_range_add_three_split]
    simp
  have hsum1 :
      (-apb * z) • ∑ k ∈ Finset.range (n + 1), z ^ k • T ^ k =
        z • (-apb • 1) +
          ∑ k ∈ Finset.range (n + 1), z ^ (k + 2) • (-apb • T ^ (k + 1)) := by
    have hext :
        ∑ k ∈ Finset.range (n + 1), z ^ (k + 1) • (-apb • T ^ k) =
          ∑ k ∈ Finset.range (n + 2), z ^ (k + 1) • (-apb • T ^ k) := by
      rw [Finset.sum_range_succ (fun k ↦ z ^ (k + 1) • (-apb • T ^ k)) (n + 1), hT1]
      simp
    rw [Finset.smul_sum]
    have hrewrite :
        ∑ k ∈ Finset.range (n + 1), (-apb * z) • (z ^ k • T ^ k) =
          ∑ k ∈ Finset.range (n + 1), z ^ (k + 1) • (-apb • T ^ k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, smul_smul, pow_succ']
      ring_nf
    rw [hrewrite, hext, Finset.sum_range_succ']
    simp only [pow_zero, zero_add, pow_one, _root_.pow_zero]
    rw [add_comm]
  have hsum2 :
      z ^ 2 • ∑ k ∈ Finset.range (n + 1), z ^ k • T ^ k =
        ∑ k ∈ Finset.range (n + 1), z ^ (k + 2) • T ^ k := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, mul_comm (z ^ 2) (z ^ k), ← pow_add]
  have hIcc :
      ∑ j ∈ Finset.Icc 2 (n + 2), z ^ j • (T ^ (j - 2) * (1 - apb • T + ab • T ^ 2)) =
        ∑ k ∈ Finset.range (n + 1),
          z ^ (k + 2) • (T ^ k * (1 - apb • T + ab • T ^ 2)) :=
    sum_Icc_two_add_two n z (fun k ↦ T ^ k * (1 - apb • T + ab • T ^ 2))
  rw [add_smul, add_smul, hsum0, hsum1, hsum2, hIcc]
  have hcomb :
      ∑ k ∈ Finset.range (n + 1), z ^ (k + 2) • (ab • T ^ (k + 2)) +
          ∑ k ∈ Finset.range (n + 1), z ^ (k + 2) • (-apb • T ^ (k + 1)) +
          ∑ k ∈ Finset.range (n + 1), z ^ (k + 2) • T ^ k =
        ∑ k ∈ Finset.range (n + 1), z ^ (k + 2) • (T ^ k * (1 - apb • T + ab • T ^ 2)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
      ← pow_succ, ← pow_add]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [← hcomb]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma quad_smul_conjTranspose_blockShiftResolvent_eq_sum (a b : ℝ) (n q : ℕ) (z : ℂ) :
    ((z - (b : ℂ)) * (z - (a : ℂ))) • (blockShiftResolvent n q (star z))ᴴ =
      ((a * b : ℝ) : ℂ) • 1 +
        z • (-((a + b : ℝ) : ℂ) • 1 + ((a * b : ℝ) : ℂ) • (blockShift n q)ᴴ) +
        ∑ j ∈ Finset.Icc 2 (n + 2), z ^ j • (((blockShift n q)ᴴ) ^ (j - 2) *
          (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
            ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2)) := by
  rw [conjTranspose_blockShiftResolvent_conj]
  have hsplit : (z - (b : ℂ)) * (z - (a : ℂ)) =
      ((a * b : ℝ) : ℂ) + (-((a + b : ℝ) : ℂ) * z) + z ^ 2 := by
    push_cast; ring
  rw [hsplit]
  exact quad_smul_sum_poly (blockShift n q)ᴴ n (conjTranspose_blockShift_pow_succ_eq_zero n q)
    (conjTranspose_blockShift_pow_eq_zero_of_le n q (n + 2) (by omega))
    ((a * b : ℝ) : ℂ) ((a + b : ℝ) : ℂ) z

/-- Power series expansion of `\widehat\alpha^{(2n+1)}(z)` in  (with the
corrected upper sum limit `n + 1` instead of `n - 1`). -/
theorem hatAlphaEven_eq_sum {a b : ℝ} (hab : a ≠ b) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (z : ℂ) :
    hatAlphaEven a b s n z =
      1 + (blockUnitVec n q)ᴴ *
        (∑ j ∈ Finset.Icc 1 (n + 1), z ^ j • (((blockShift n q)ᴴ) ^ (j - 1))) *
        (shiftedHankelMat a b s .one n)⁻¹ * uVec s n := by
  rw [hatAlphaEven_eq hab, ← z_smul_conjTranspose_blockShiftResolvent_eq_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

/-- Power series expansion of `\widehat\gamma^{(2n+1)}(z)` in . -/
theorem hatGammaEven_eq_sum {a b : ℝ} (hab : a ≠ b) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (z : ℂ) :
    hatGammaEven a b s n z =
      (uVec s n)ᴴ * (∑ j ∈ Finset.range (n + 1), z ^ j • (((blockShift n q)ᴴ) ^ j)) *
        (shiftedHankelMat a b s .one n)⁻¹ * uVec s n := by
  rw [hatGammaEven_eq hab, conjTranspose_blockShiftResolvent_conj]

/-- Power series expansion of `\widehat\beta^{(2n+1)}(z)` in . -/
theorem hatBetaEven_eq_sum {a b : ℝ} (hab : a ≠ b) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (hH3 : IsUnit (hankelMat a b s .three n)) (hH4 : IsUnit (hankelMat a b s .four n)) (z : ℂ) :
    hatBetaEven a b s n z =
      (blockUnitVec n q)ᴴ *
        (((a * b : ℝ) : ℂ) • 1 +
          z • (-((a + b : ℝ) : ℂ) • 1 + ((a * b : ℝ) : ℂ) • (blockShift n q)ᴴ) +
          ∑ j ∈ Finset.Icc 2 (n + 2), z ^ j • (((blockShift n q)ᴴ) ^ (j - 2) *
            (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
              ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2))) *
        ((hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
          (hankelMat a b s .three n)⁻¹) * blockUnitVec n q := by
  rw [hatBetaEven_eq hab s n hH3 hH4, ← quad_smul_conjTranspose_blockShiftResolvent_eq_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

private lemma sum_conjTranspose_blockShift_mul_linear {m : Type*} [Fintype m] [DecidableEq m]
    (T K0 K1 Q K : Matrix m m ℂ) (n : ℕ)
    (hTK0_K1 : T * K0 + K1 = Q * K) (hTn_K1 : T ^ n * K1 = T ^ n * (Q * K)) (z : ℂ) :
    (∑ k ∈ Finset.range (n + 1), z ^ k • T ^ k) * (K0 + z • K1) =
      K0 + ∑ j ∈ Finset.Icc 1 (n + 1), z ^ j • (T ^ (j - 1) * Q * K) := by
  rw [Matrix.mul_add, Finset.sum_mul, Finset.sum_mul]
  have hA :
      ∑ k ∈ Finset.range (n + 1), (z ^ k • T ^ k) * K0 =
        K0 + ∑ k ∈ Finset.range n, z ^ (k + 1) • (T ^ k * (T * K0)) := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, _root_.pow_zero, one_smul, Matrix.one_mul]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_mul, pow_succ T k, Matrix.mul_assoc]
  have hB :
      ∑ k ∈ Finset.range (n + 1), (z ^ k • T ^ k) * (z • K1) =
        (∑ k ∈ Finset.range n, z ^ (k + 1) • (T ^ k * K1)) + z ^ (n + 1) • (T ^ n * K1) := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ]
  have hpair :
      (∑ k ∈ Finset.range n, z ^ (k + 1) • (T ^ k * (T * K0))) +
          ∑ k ∈ Finset.range n, z ^ (k + 1) • (T ^ k * K1) =
        ∑ k ∈ Finset.range n, z ^ (k + 1) • (T ^ k * (Q * K)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← smul_add, ← Matrix.mul_add, hTK0_K1]
  have hIcc :
      (∑ k ∈ Finset.range n, z ^ (k + 1) • (T ^ k * (Q * K))) + z ^ (n + 1) • (T ^ n * (Q * K)) =
        ∑ j ∈ Finset.Icc 1 (n + 1), z ^ j • (T ^ (j - 1) * Q * K) := by
    rw [← Finset.sum_range_succ (fun k ↦ z ^ (k + 1) • (T ^ k * (Q * K))) n]
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro k₁ _ k₂ _ h; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; simp [Matrix.mul_assoc]
  rw [hA, hB]
  calc
    K0 + ∑ k ∈ Finset.range n, z ^ (k + 1) • (T ^ k * (T * K0)) +
          ((∑ k ∈ Finset.range n, z ^ (k + 1) • (T ^ k * K1)) + z ^ (n + 1) • (T ^ n * K1))
        = K0 + ((∑ k ∈ Finset.range n, z ^ (k + 1) • (T ^ k * (T * K0))) +
            ∑ k ∈ Finset.range n, z ^ (k + 1) • (T ^ k * K1)) +
          z ^ (n + 1) • (T ^ n * K1) := by abel
    _ = K0 + ∑ j ∈ Finset.Icc 1 (n + 1), z ^ j • (T ^ (j - 1) * Q * K) := by
        rw [hpair, hTn_K1, add_assoc, hIcc]

/-- Power series expansion of `\widehat\delta^{(2n+1)}(z)` matching the complete second display in
 (lines 2552–2562). -/
theorem hatDeltaEven_eq_sum {a b : ℝ} (hab : a ≠ b) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (hH3 : IsUnit (hankelMat a b s .three n)) (hH4 : IsUnit (hankelMat a b s .four n)) (z : ℂ) :
    hatDeltaEven a b s n z =
      1 + ((a * b : ℝ) : ℂ) • ((uVec s n)ᴴ *
          ((blockShift n q)ᴴ * (hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n -
            (hankelMat a b s .four n)⁻¹ * hankelMat a b s .one n) *
          (hankelMat a b s .three n)⁻¹ * blockUnitVec n q) +
        (uVec s n)ᴴ *
          (∑ j ∈ Finset.Icc 1 (n + 1), z ^ j • (((blockShift n q)ᴴ) ^ (j - 1) *
            (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
              ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2))) *
          (hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
          (hankelMat a b s .three n)⁻¹ * blockUnitVec n q := by
  rw [hatDeltaEven_def, remsep1_aux a b s n hH3 hH4 z]
  have hba : (b - a : ℝ) ≠ 0 := sub_ne_zero.mpr hab.symm
  let H4i := (hankelMat a b s .four n)⁻¹
  let H3i := (hankelMat a b s .three n)⁻¹
  let T := (blockShift n q)ᴴ
  let K0 := ((a * b : ℝ) : ℂ) •
      (T * H4i * shiftedHankelMat a b s .one n - H4i * hankelMat a b s .one n) * H3i
  let K1 := (H4i * shiftedHankelMat a b s .one n +
      T * H4i * (((a * b : ℝ) : ℂ) • hankelMat a b s .one n -
        ((a + b : ℝ) : ℂ) • shiftedHankelMat a b s .one n)) * H3i
  let Q := 1 - ((a + b : ℝ) : ℂ) • T + ((a * b : ℝ) : ℂ) • T ^ 2
  let K := H4i * shiftedHankelMat a b s .one n * H3i
  have hTK0_K1 : T * K0 + K1 = Q * K := by
    simp only [K0, K1, Q, K, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc, sq]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, T, H4i, H3i]
    ring
  have hT1 : T ^ (n + 1) = 0 := conjTranspose_blockShift_pow_succ_eq_zero n q
  have hT2 : T ^ (n + 2) = 0 := conjTranspose_blockShift_pow_eq_zero_of_le n q (n + 2) (by omega)
  have hTn_K1 : T ^ n * K1 = T ^ n * (Q * K) := by
    have hL : T ^ n * (T * H4i * (((a * b : ℝ) : ℂ) • hankelMat a b s .one n -
        ((a + b : ℝ) : ℂ) • shiftedHankelMat a b s .one n) * H3i) = 0 := by
      have hTT : T ^ n * T = 0 := by rw [← pow_succ, hT1]
      simp only [← Matrix.mul_assoc]
      rw [hTT]
      simp
    have hR1 : T ^ n * (((a + b : ℝ) : ℂ) • T * K) = 0 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc (T ^ n) T, ← pow_succ, hT1]
      simp
    have hR2 : T ^ n * (((a * b : ℝ) : ℂ) • T ^ 2 * K) = 0 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc (T ^ n) (T ^ 2), ← pow_add, hT2]
      simp
    have hK1_eq :
        T ^ n * K1 = T ^ n * K + T ^ n * (T * H4i * (((a * b : ℝ) : ℂ) • hankelMat a b s .one n -
          ((a + b : ℝ) : ℂ) • shiftedHankelMat a b s .one n) * H3i) := by
      simp only [K1, K, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    have hQ_eq :
        T ^ n * (Q * K) = T ^ n * K - T ^ n * (((a + b : ℝ) : ℂ) • T * K) +
          T ^ n * (((a * b : ℝ) : ℂ) • T ^ 2 * K) := by
      simp only [Q, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.smul_mul]
    rw [hK1_eq, hL, add_zero, hQ_eq, hR1, hR2, sub_zero, add_zero]
  have hcancel :
      (((b - a : ℝ)⁻¹ : ℝ) : ℂ) • ((b - a : ℝ) : ℂ) • (K0 + z • K1) = K0 + z • K1 := by
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hba, Complex.ofReal_one, one_smul]
  have hprod :
      (blockShiftResolvent n q (star z))ᴴ * (K0 + z • K1) =
        K0 + ∑ j ∈ Finset.Icc 1 (n + 1), z ^ j • (T ^ (j - 1) * Q * K) := by
    rw [conjTranspose_blockShiftResolvent_conj]
    exact sum_conjTranspose_blockShift_mul_linear T K0 K1 Q K n hTK0_K1 hTn_K1 z
  rw [show (((a * b : ℝ) : ℂ) • (T * H4i * shiftedHankelMat a b s .one n -
          H4i * hankelMat a b s .one n) +
        z • (H4i * shiftedHankelMat a b s .one n +
          T * H4i * (((a * b : ℝ) : ℂ) • hankelMat a b s .one n -
            ((a + b : ℝ) : ℂ) • shiftedHankelMat a b s .one n))) * H3i = K0 + z • K1 by
      simp only [K0, K1, Matrix.add_mul, Matrix.smul_mul, T, H4i, H3i]]
  rw [Matrix.mul_assoc ((uVec s n)ᴴ), hcancel, hprod, Matrix.mul_add, Matrix.add_mul]
  simp only [K0, Q, K, T, H4i, H3i, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul,
    Matrix.mul_assoc, add_assoc]

/-- Coefficient matrix `\widetilde A_j` in the power series expansion  of
`V^{(2n+1)}(z)` around `z = 0`. -/
noncomputable def coeffATilde (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n j : ℕ) :
    Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  match j with
  | 0 =>
    Matrix.fromBlocks 1
      (((a * b : ℝ) : ℂ) • ((blockUnitVec n q)ᴴ * (hankelMat a b s .four n)⁻¹ *
        shiftedHankelMat a b s .one n * (hankelMat a b s .three n)⁻¹ * blockUnitVec n q))
      ((uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ * uVec s n)
      (1 + ((a * b : ℝ) : ℂ) • ((uVec s n)ᴴ *
        ((blockShift n q)ᴴ * (hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n -
          (hankelMat a b s .four n)⁻¹ * hankelMat a b s .one n) *
        (hankelMat a b s .three n)⁻¹ * blockUnitVec n q))
  | 1 =>
    Matrix.fromBlocks
      ((blockUnitVec n q)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ * uVec s n)
      ((blockUnitVec n q)ᴴ *
        (((a * b : ℝ) : ℂ) • (blockShift n q)ᴴ - ((a + b : ℝ) : ℂ) • 1) *
        (hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
        (hankelMat a b s .three n)⁻¹ * blockUnitVec n q)
      ((uVec s n)ᴴ * (blockShift n q)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ * uVec s n)
      ((uVec s n)ᴴ *
        (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
          ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2) *
        (hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
        (hankelMat a b s .three n)⁻¹ * blockUnitVec n q)
  | j' + 2 =>
    Matrix.fromBlocks
      ((blockUnitVec n q)ᴴ * ((blockShift n q)ᴴ) ^ (j' + 1) *
        (shiftedHankelMat a b s .one n)⁻¹ * uVec s n)
      ((blockUnitVec n q)ᴴ * ((blockShift n q)ᴴ) ^ j' *
        (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
          ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2) *
        (hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
        (hankelMat a b s .three n)⁻¹ * blockUnitVec n q)
      ((uVec s n)ᴴ * ((blockShift n q)ᴴ) ^ (j' + 2) *
        (shiftedHankelMat a b s .one n)⁻¹ * uVec s n)
      ((uVec s n)ᴴ * ((blockShift n q)ᴴ) ^ (j' + 1) *
        (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
          ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2) *
        (hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
        (hankelMat a b s .three n)⁻¹ * blockUnitVec n q)

/-- Explicit formula for `\widetilde A_0`. -/
theorem coeffATilde_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    coeffATilde a b s n 0 =
      Matrix.fromBlocks 1
        (((a * b : ℝ) : ℂ) • ((blockUnitVec n q)ᴴ * (hankelMat a b s .four n)⁻¹ *
          shiftedHankelMat a b s .one n * (hankelMat a b s .three n)⁻¹ * blockUnitVec n q))
        ((uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ * uVec s n)
        (1 + ((a * b : ℝ) : ℂ) • ((uVec s n)ᴴ *
          ((blockShift n q)ᴴ * (hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n -
            (hankelMat a b s .four n)⁻¹ * hankelMat a b s .one n) *
          (hankelMat a b s .three n)⁻¹ * blockUnitVec n q)) := rfl

/-- Explicit formula for `\widetilde A_1`. -/
theorem coeffATilde_one (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    coeffATilde a b s n 1 =
      Matrix.fromBlocks
        ((blockUnitVec n q)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ * uVec s n)
        ((blockUnitVec n q)ᴴ *
          (((a * b : ℝ) : ℂ) • (blockShift n q)ᴴ - ((a + b : ℝ) : ℂ) • 1) *
          (hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
          (hankelMat a b s .three n)⁻¹ * blockUnitVec n q)
        ((uVec s n)ᴴ * (blockShift n q)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ * uVec s n)
        ((uVec s n)ᴴ *
          (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
            ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2) *
          (hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
          (hankelMat a b s .three n)⁻¹ * blockUnitVec n q) := rfl

/-- Explicit block formula for `\widetilde A_j` for all `2 ≤ j` (covering `2 ≤ j ≤ n` in
). -/
theorem coeffATilde_of_two_le (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    {j : ℕ} (hj : 2 ≤ j) :
    coeffATilde a b s n j =
      Matrix.fromBlocks
        ((blockUnitVec n q)ᴴ * ((blockShift n q)ᴴ) ^ (j - 1) *
          (shiftedHankelMat a b s .one n)⁻¹ * uVec s n)
        ((blockUnitVec n q)ᴴ * ((blockShift n q)ᴴ) ^ (j - 2) *
          (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
            ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2) *
          (hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
          (hankelMat a b s .three n)⁻¹ * blockUnitVec n q)
        ((uVec s n)ᴴ * ((blockShift n q)ᴴ) ^ j *
          (shiftedHankelMat a b s .one n)⁻¹ * uVec s n)
        ((uVec s n)ᴴ * ((blockShift n q)ᴴ) ^ (j - 1) *
          (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
            ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2) *
          (hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
          (hankelMat a b s .three n)⁻¹ * blockUnitVec n q) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
  rfl

/-- Factored `2 × 2` block product representation of `\widetilde A_j` for `2 ≤ j` (lines 2597–2609
of ). -/
theorem coeffATilde_factor_of_two_le (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    {j : ℕ} (hj : 2 ≤ j) :
    coeffATilde a b s n j =
      Matrix.fromBlocks ((blockUnitVec n q)ᴴ * ((blockShift n q)ᴴ) ^ (j - 2)) 0 0
          ((uVec s n)ᴴ * ((blockShift n q)ᴴ) ^ (j - 1)) *
        Matrix.fromBlocks 1
          (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
            ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2)
          1
          (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
            ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2) *
        Matrix.fromBlocks ((blockShift n q)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ * uVec s n) 0 0
          ((hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
            (hankelMat a b s .three n)⁻¹ * blockUnitVec n q) := by
  rw [coeffATilde_of_two_le a b s n hj, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, zero_add]
  have h1 : ((blockShift n q)ᴴ) ^ (j - 2) * (blockShift n q)ᴴ = ((blockShift n q)ᴴ) ^ (j - 1) := by
    rw [← pow_succ, show (j - 2) + 1 = j - 1 by omega]
  have h2 : ((blockShift n q)ᴴ) ^ (j - 1) * (blockShift n q)ᴴ = ((blockShift n q)ᴴ) ^ j := by
    rw [← pow_succ, show (j - 1) + 1 = j by omega]
  refine fromBlocks_congr ?_ ?_ ?_ ?_
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (((blockShift n q)ᴴ) ^ (j - 2)), h1]
  · simp only [Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (((blockShift n q)ᴴ) ^ (j - 1)), h2]
  · simp only [Matrix.mul_assoc]

/-- Explicit formula for `\widetilde A_{n+1}` when `1 ≤ n` (, line 2613). -/
theorem coeffATilde_succ_n (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) {n : ℕ} (hn : 1 ≤ n) :
    coeffATilde a b s n (n + 1) =
      Matrix.fromBlocks
        ((blockUnitVec n q)ᴴ * ((blockShift n q)ᴴ) ^ n *
          (shiftedHankelMat a b s .one n)⁻¹ * uVec s n)
        ((blockUnitVec n q)ᴴ * ((blockShift n q)ᴴ) ^ (n - 1) *
          (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ) *
          (hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
          (hankelMat a b s .three n)⁻¹ * blockUnitVec n q)
        0
        ((uVec s n)ᴴ * ((blockShift n q)ᴴ) ^ n *
          (hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
          (hankelMat a b s .three n)⁻¹ * blockUnitVec n q) := by
  rw [coeffATilde_of_two_le a b s n (by omega)]
  have hT1 : ((blockShift n q)ᴴ) ^ (n + 1) = 0 := conjTranspose_blockShift_pow_succ_eq_zero n q
  have hT2 : ((blockShift n q)ᴴ) ^ (n + 2) = 0 :=
    conjTranspose_blockShift_pow_eq_zero_of_le n q (n + 2) (by omega)
  have h12 :
      ((blockShift n q)ᴴ) ^ (n - 1) *
          (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
            ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2) =
        ((blockShift n q)ᴴ) ^ (n - 1) * (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ) := by
    rw [Matrix.mul_add, Matrix.mul_smul, ← pow_add, show (n - 1) + 2 = n + 1 by omega, hT1,
      smul_zero, add_zero]
  have h22 :
      ((blockShift n q)ᴴ) ^ n *
          (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
            ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2) =
        ((blockShift n q)ᴴ) ^ n := by
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
      ← pow_succ, ← pow_add, hT1, hT2, smul_zero, smul_zero, sub_zero, add_zero]
  rw [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega]
  refine fromBlocks_congr rfl ?_ ?_ ?_
  · rw [Matrix.mul_assoc ((blockUnitVec n q)ᴴ) (((blockShift n q)ᴴ) ^ (n - 1)), h12,
      ← Matrix.mul_assoc ((blockUnitVec n q)ᴴ)]
  · rw [hT1, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  · rw [Matrix.mul_assoc ((uVec s n)ᴴ) (((blockShift n q)ᴴ) ^ n), h22]

/-- Explicit formula for `\widetilde A_{n+2}` (, line 2619). -/
theorem coeffATilde_add_two_n (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    coeffATilde a b s n (n + 2) =
      Matrix.fromBlocks 0
        ((blockUnitVec n q)ᴴ * ((blockShift n q)ᴴ) ^ n *
          (hankelMat a b s .four n)⁻¹ * shiftedHankelMat a b s .one n *
          (hankelMat a b s .three n)⁻¹ * blockUnitVec n q)
        0 0 := by
  rw [coeffATilde_of_two_le a b s n (by omega)]
  have hT1 : ((blockShift n q)ᴴ) ^ (n + 1) = 0 := conjTranspose_blockShift_pow_succ_eq_zero n q
  have hT2 : ((blockShift n q)ᴴ) ^ (n + 2) = 0 :=
    conjTranspose_blockShift_pow_eq_zero_of_le n q (n + 2) (by omega)
  have h12 :
      ((blockShift n q)ᴴ) ^ n *
          (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
            ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2) =
        ((blockShift n q)ᴴ) ^ n := by
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
      ← pow_succ, ← pow_add, hT1, hT2, smul_zero, smul_zero, sub_zero, add_zero]
  rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega, hT1, hT2]
  refine fromBlocks_congr ?_ ?_ ?_ ?_
  · rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  · rw [Matrix.mul_assoc ((blockUnitVec n q)ᴴ) (((blockShift n q)ᴴ) ^ n), h12]
  · rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  · rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.zero_mul]

/-- All higher coefficients vanish: `\widetilde A_j = 0` for `n + 2 < j`. -/
theorem coeffATilde_eq_zero_of_gt (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) {n j : ℕ}
    (hj : n + 2 < j) : coeffATilde a b s n j = 0 := by
  rw [coeffATilde_of_two_le a b s n (by omega)]
  rw [conjTranspose_blockShift_pow_eq_zero_of_le n q (j - 1) (by omega),
    conjTranspose_blockShift_pow_eq_zero_of_le n q (j - 2) (by omega),
    conjTranspose_blockShift_pow_eq_zero_of_le n q j (by omega)]
  simp only [Matrix.mul_zero, Matrix.zero_mul]
  exact Matrix.fromBlocks_zero

/-- Power series representation  of `hatResolventZeroEven`:
`V^{(2n+1)}(z) = ∑_{j=0}^{n+2} z^j \widetilde A_j`. -/
theorem hatResolventZeroEven_eq_sum {a b : ℝ} (hab : a ≠ b) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) (hH3 : IsUnit (hankelMat a b s .three n)) (hH4 : IsUnit (hankelMat a b s .four n))
    (z : ℂ) :
    hatResolventZeroEven a b s n z =
      ∑ j ∈ Finset.range (n + 3), z ^ j • coeffATilde a b s n j := by
  have hT1 : ((blockShift n q)ᴴ) ^ (n + 1) = 0 := conjTranspose_blockShift_pow_succ_eq_zero n q
  have hT2 : ((blockShift n q)ᴴ) ^ (n + 2) = 0 :=
    conjTranspose_blockShift_pow_eq_zero_of_le n q (n + 2) (by omega)
  have hblock11 :
      hatAlphaEven a b s n z =
        ∑ j ∈ Finset.range (n + 3), z ^ j • (coeffATilde a b s n j).toBlocks₁₁ := by
    rw [hatAlphaEven_eq_sum hab, sum_range_add_three_split,
      Finset.sum_range_succ (fun k ↦ z ^ (k + 2) • (coeffATilde a b s n (k + 2)).toBlocks₁₁) n]
    simp only [pow_zero, one_smul, pow_one]
    have hIcc :
        ∑ j ∈ Finset.Icc 1 (n + 1), z ^ j • (((blockShift n q)ᴴ) ^ (j - 1)) =
          z • 1 + ∑ k ∈ Finset.range n, z ^ (k + 2) • (((blockShift n q)ᴴ) ^ (k + 1)) :=
      sum_Icc_one_succ n z (fun k ↦ ((blockShift n q)ᴴ) ^ k)
    rw [hIcc]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, coeffATilde, Matrix.toBlocks_fromBlocks₁₁, hT1,
      Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, Matrix.mul_assoc, add_assoc]
  have hblock12 :
      hatBetaEven a b s n z =
        ∑ j ∈ Finset.range (n + 3), z ^ j • (coeffATilde a b s n j).toBlocks₁₂ := by
    rw [hatBetaEven_eq_sum hab s n hH3 hH4 z, sum_range_add_three_split]
    simp only [pow_zero, one_smul, pow_one]
    have hIcc :
        ∑ j ∈ Finset.Icc 2 (n + 2), z ^ j • (((blockShift n q)ᴴ) ^ (j - 2) *
            (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
              ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2)) =
          ∑ k ∈ Finset.range (n + 1), z ^ (k + 2) • (((blockShift n q)ᴴ) ^ k *
            (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
              ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2)) :=
      sum_Icc_two_add_two n z (fun k ↦ ((blockShift n q)ᴴ) ^ k *
        (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
          ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2))
    rw [hIcc]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, coeffATilde, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.mul_assoc, add_assoc]
    congr 2
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hblock21 :
      hatGammaEven a b s n z =
        ∑ j ∈ Finset.range (n + 3), z ^ j • (coeffATilde a b s n j).toBlocks₂₁ := by
    rw [hatGammaEven_eq_sum hab]
    have hsum_ext :
        ∑ j ∈ Finset.range (n + 1), z ^ j • (((blockShift n q)ᴴ) ^ j) =
          ∑ j ∈ Finset.range (n + 3), z ^ j • (((blockShift n q)ᴴ) ^ j) := by
      rw [Finset.sum_range_succ (fun j ↦ z ^ j • (((blockShift n q)ᴴ) ^ j)) (n + 2),
        Finset.sum_range_succ (fun j ↦ z ^ j • (((blockShift n q)ᴴ) ^ j)) (n + 1),
        hT1, hT2, smul_zero, smul_zero, add_zero, add_zero]
    rw [hsum_ext, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases j with _ | _ | k <;>
      simp [coeffATilde, Matrix.toBlocks_fromBlocks₂₁, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc]
  have hblock22 :
      hatDeltaEven a b s n z =
        ∑ j ∈ Finset.range (n + 3), z ^ j • (coeffATilde a b s n j).toBlocks₂₂ := by
    rw [hatDeltaEven_eq_sum hab s n hH3 hH4 z, sum_range_add_three_split,
      Finset.sum_range_succ (fun k ↦ z ^ (k + 2) • (coeffATilde a b s n (k + 2)).toBlocks₂₂) n]
    simp only [pow_zero, one_smul, pow_one]
    have hIcc :
        ∑ j ∈ Finset.Icc 1 (n + 1), z ^ j • (((blockShift n q)ᴴ) ^ (j - 1) *
            (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
              ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2)) =
          z • (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
              ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2) +
            ∑ k ∈ Finset.range n, z ^ (k + 2) • (((blockShift n q)ᴴ) ^ (k + 1) *
              (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
                ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2)) := by
      have h := sum_Icc_one_succ n z (fun k ↦ ((blockShift n q)ᴴ) ^ k *
        (1 - ((a + b : ℝ) : ℂ) • (blockShift n q)ᴴ +
          ((a * b : ℝ) : ℂ) • ((blockShift n q)ᴴ) ^ 2))
      rw [pow_zero, Matrix.one_mul] at h
      exact h
    rw [hIcc]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, coeffATilde, Matrix.toBlocks_fromBlocks₂₂, hT1,
      Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero, Matrix.mul_assoc, add_assoc]
  ext (i | i) (j | j)
  · have h := congrFun (congrFun hblock11 i) j
    simpa [hatResolventZeroEven_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.toBlocks₁₁] using h
  · have h := congrFun (congrFun hblock12 i) j
    simpa [hatResolventZeroEven_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.toBlocks₁₂] using h
  · have h := congrFun (congrFun hblock21 i) j
    simpa [hatResolventZeroEven_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.toBlocks₂₁] using h
  · have h := congrFun (congrFun hblock22 i) j
    simpa [hatResolventZeroEven_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.toBlocks₂₂] using h

/-- Power series representation  of `resolventZeroEven` away from `z = a`. -/
theorem resolventZeroEven_eq_sum_of_ne {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hEven : IsHausdorffPosDefEven a b s n) (hHt : IsEvenResolventInvertible a b s n)
    {z : ℂ} (hz : z ≠ (a : ℂ)) :
    resolventZeroEven a b s n z =
      ∑ j ∈ Finset.range (n + 3), z ^ j • coeffATilde a b s n j := by
  have hH3 := (hankelMat_three_posDef_of_even le_rfl hEven).isUnit
  have hH4 := (hankelMat_four_posDef_of_even le_rfl hEven).isUnit
  rw [resolventZeroEven_eq_hatResolventZeroEven hab hs hEven hHt hz,
    hatResolventZeroEven_eq_sum hab.ne s n hH3 hH4 z]

end ExpansionZeroEven

end Papers.arxiv_2210_00374
