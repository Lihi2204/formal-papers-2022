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

public import Papers.arxiv_2210_00374.OrthogonalPolynomials

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Section 3 Coupling Identities and Boundary Invertibility

Section 3 coupling identities for orthogonal matrix polynomials, `[abKN]` resolvent-matrix
identities, Lemma , Remark , and boundary invertibility at `b` for `arXiv:2210.00374`.

## Main declarations

- `[abKN]` identities (3.6), (3.26), (3.28) and :
  `Papers.arxiv_2210_00374.one_sub_smul_uVec1_resolvent_hankel_inv_mul_polyQ_four`,
  `one_sub_smul_uVec1_resolvent_hankel_inv_eq_polyQ_four`,
  `one_add_smul_blockUnitVec_resolvent_hankel_inv_uVec1_eq_polyQ_four`,
  `one_add_smul_uVec3_hankel_inv_resolvent_mul_polyQ_two`,
  `one_add_smul_uVec3_hankel_inv_resolvent_eq_polyQ_two`,
  `conjTranspose_blockUnitVec_hankel_three_inv_resolvent_mul_polyQ_two`,
  `conjTranspose_blockUnitVec_hankel_three_inv_resolvent_eq_polyP_two`.
- Lemma  (–):
  `blockUnitVec_mul_conjTranspose_uVec_add_hankel_one_mul_sigmaMat_three`,
  `smul_uVec4_sub_blockUnitVec_mul_uVec2Hat_add_hankel_four_mul_sigmaMat_two`,
  `blockUnitVec_mul_conjTranspose_uVec3_sub_hankel_one_mul_sigmaMat_three`,
  `blockUnitVec_mul_conjTranspose_uVec4_add_hankel_one_mul_sigmaMat_four`,
  `uVec4_mul_conjTranspose_blockUnitVec_succ_add_sub_hankel_four_mul_sigmaMat_one`,
  `neg_hankel_four_resolvent_blockShiftL1_add_resolvent_uVec4_mul_sigmaMat_one`,
  `conjTranspose_sigmaMat_four_mul_uVec4_uVec3_coupling_mul_sigmaMat_three`.
- Remark  (, , repaired ):
  `resolvent_at_b_mul_blockUnitVec_mul_conjTranspose_polyQ_three`,
  `conjTranspose_blockUnitVec_resolvent_hankel_one_inv_resolvent_at_b_mul_polyQ_three`,
  `hankelSchur_one_eq_polyP_one_mul_conjTranspose_polyQ_three`,
  `one_sub_smul_uVec1_resolvent_hankel_inv_at_b_mul_polyQ_three`,
  `one_sub_smul_uVec1_resolvent_hankel_inv_at_b_eq_polyQ_three`.
- Remark :
  `isUnit_polyP_one_at_b_of_odd`, `isUnit_polyQ_three_at_b_of_odd`,
  `isUnit_polyP_one_at_b_of_even`, `isUnit_polyQ_three_at_b_of_even`.

## Source correspondence

- `TWO-submitted-2022-10-01.tex`:
  - Section 3 (lines 1307–1501): Lemma  (–),
    Remark  (–), and Remark .
  - Downstream `[abKN]` identities (3.6), (3.26), and (3.28) cited at lines 1462, 1846, 1867.

## Formalization Notes

- Identities  (line 1413, citing `[abKN]` (3.6)) and  (line 1415)
  write `Q_{4,j}^*(z)` and `Q_{3,j}^*(z)` on the RHS where `Q_{4,j}^*(\bar z)` and
  `Q_{3,j}^*(\bar z)` (`(polyQ a b s .four j (star z))ᴴ` and `(polyQ a b s .three j (star z))ᴴ`)
  are required (`one_sub_smul_uVec1_resolvent_hankel_inv_eq_polyQ_four` and
  `one_sub_smul_uVec1_resolvent_hankel_inv_at_b_eq_polyQ_three`).
- In the proof of : line 1337 cites  for , whereas
   follows from , , and `T_j H_{4,j} \Sigma_{4,j} = 0`
  (via the adjoint of ); line 1375 writes `R_j(a)` for `R_j^*(a)` and line 1379
  cites  for ; and  uses
  `T_j H_{3,j} \Sigma_{3,j} = 0` ( for `r = 3`, line 1359), which requires
  invertibility of `H_{3,j-1}` as well as `H_{4,j-1}` for `j ≥ 1`.
- Remark  (lines 1499–1500) mentions `Q_{4,j}` instead of `Q_{3,j}`;
   establishes invertibility of both `P_{1,j}(b)` and `Q_{3,j}(b)` for `j ≤ n`.
-/

@[expose] public section

open Complex Matrix
open scoped ComplexConjugate ComplexOrder

namespace Papers.arxiv_2210_00374

section AbKNIdentities

variable {q : ℕ}

private lemma mul_blockUnitVec_apply {nRows : Type*} {j : ℕ}
    (M : Matrix nRows (Fin (j + 1) × Fin q) ℂ) (x : nRows) (b₁ : Fin q) :
    (M * blockUnitVec j q) x b₁ = M x (0, b₁) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (j + 1))]
  · rw [Finset.sum_eq_single b₁]
    · simp [blockUnitVec_apply]
    · intro y _ hy
      rw [blockUnitVec_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hy h.2)), mul_zero]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · intro c _ hc; exact Finset.sum_eq_zero fun y _ ↦ by
      rw [blockUnitVec_apply,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hc (Fin.ext h.1))), mul_zero]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Cleared-denominator form of `[abKN]` (3.6) / :
`(I - (z - a) u_{1,j}ᴴ R_j(\bar z)ᴴ H_{1,j}⁻¹ R_j(a) v_j) Q_{4,j}(a)ᴴ = Q_{4,j}(\bar z)ᴴ`. -/
theorem one_sub_smul_uVec1_resolvent_hankel_inv_mul_polyQ_four (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {j : ℕ}
    (hH1 : (hankelMat a b s .one j).PosDef)
    (hH4 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .four j')) (z : ℂ) :
    (1 - (z - (a : ℂ)) • ((uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ *
        (hankelMat a b s .one j)⁻¹ * blockShiftResolvent j q (a : ℂ) * blockUnitVec j q)) *
        (polyQ a b s .four j (a : ℂ))ᴴ =
      (polyQ a b s .four j (star z))ᴴ := by
  have hR : (1 - (a : ℂ) • (blockShift j q)ᴴ) * (blockShiftResolvent j q (a : ℂ))ᴴ = 1 := by
    simpa [RCLike.star_def, Complex.conj_ofReal] using
      one_sub_smul_conjTranspose_blockShift_mul_resolvent j q (a : ℂ)
  have hu4a : (uVec4 a s j)ᴴ * (blockShiftResolvent j q (a : ℂ))ᴴ = (uVec s j)ᴴ := by
    rw [uVec4_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal, Matrix.mul_assoc, hR, Matrix.mul_one]
  have hsub := conjTranspose_blockShiftResolvent_sub j q (a : ℂ) z
  rw [show (blockShiftResolvent j q (star (a : ℂ)))ᴴ = (blockShiftResolvent j q (a : ℂ))ᴴ by
    simp [RCLike.star_def]] at hsub
  have hQdiff :
      (polyQ a b s .four j (a : ℂ))ᴴ - (polyQ a b s .four j (star z))ᴴ =
        -((z - (a : ℂ)) • ((uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ *
          sigmaMat a b s .four j)) := by
    calc
      (polyQ a b s .four j (a : ℂ))ᴴ - (polyQ a b s .four j (star z))ᴴ
          = (uVec4 a s j)ᴴ * ((blockShiftResolvent j q (a : ℂ))ᴴ -
              (blockShiftResolvent j q (star z))ᴴ) * sigmaMat a b s .four j := by
            rw [conjTranspose_polyQ_four, conjTranspose_polyQ_four, ← Matrix.sub_mul,
              ← Matrix.mul_sub]
      _ = ((a : ℂ) - z) • (((uVec4 a s j)ᴴ * (blockShiftResolvent j q (a : ℂ))ᴴ) *
              (blockShift j q)ᴴ * (blockShiftResolvent j q (star z))ᴴ *
              sigmaMat a b s .four j) := by
            rw [hsub, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = -((z - (a : ℂ)) • ((uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ *
              sigmaMat a b s .four j)) := by
            rw [hu4a, show (uVec s j)ᴴ * (blockShift j q)ᴴ = (uVec1 s j)ᴴ by
              rw [uVec1_def, Matrix.conjTranspose_mul], ← neg_smul, neg_sub]
  have hH1det : IsUnit (hankelMat a b s .one j).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp hH1.isUnit
  have hterm :
      (uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ * (hankelMat a b s .one j)⁻¹ *
          blockShiftResolvent j q (a : ℂ) * blockUnitVec j q * (polyQ a b s .four j (a : ℂ))ᴴ =
        -((uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ * sigmaMat a b s .four j) := by
    calc
      (uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ * (hankelMat a b s .one j)⁻¹ *
            blockShiftResolvent j q (a : ℂ) * blockUnitVec j q *
            (polyQ a b s .four j (a : ℂ))ᴴ
          = (uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ * (hankelMat a b s .one j)⁻¹ *
              (blockShiftResolvent j q (a : ℂ) * blockUnitVec j q *
                (polyQ a b s .four j (a : ℂ))ᴴ) := by simp only [Matrix.mul_assoc]
      _ = -((uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ * sigmaMat a b s .four j) := by
            rw [resolvent_at_a_mul_blockUnitVec_mul_conjTranspose_polyQ_four a b s hs hH4,
              Matrix.mul_neg,
              ← Matrix.mul_assoc _ (hankelMat a b s .one j) (sigmaMat a b s .four j),
              Matrix.mul_assoc _ (hankelMat a b s .one j)⁻¹ (hankelMat a b s .one j),
              Matrix.nonsing_inv_mul _ hH1det, Matrix.mul_one]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hterm, smul_neg, sub_neg_eq_add,
    ← sub_eq_zero]
  calc
    (polyQ a b s .four j (a : ℂ))ᴴ +
        (z - (a : ℂ)) • ((uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ *
          sigmaMat a b s .four j) - (polyQ a b s .four j (star z))ᴴ
        = ((polyQ a b s .four j (a : ℂ))ᴴ - (polyQ a b s .four j (star z))ᴴ) +
            (z - (a : ℂ)) • ((uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ *
              sigmaMat a b s .four j) := by abel
    _ = 0 := by rw [hQdiff, neg_add_cancel]

/-- Identity `[abKN]` (3.6) / repaired :
`I - (z - a) u_{1,j}ᴴ R_j(\bar z)ᴴ H_{1,j}⁻¹ R_j(a) v_j = Q_{4,j}(\bar z)ᴴ (Q_{4,j}(a)ᴴ)⁻¹`. -/
theorem one_sub_smul_uVec1_resolvent_hankel_inv_eq_polyQ_four (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {j : ℕ}
    (hH1 : (hankelMat a b s .one j).PosDef)
    (hH4 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .four j'))
    (hQ4 : IsUnit (polyQ a b s .four j (a : ℂ))) (z : ℂ) :
    1 - (z - (a : ℂ)) • ((uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ *
        (hankelMat a b s .one j)⁻¹ * blockShiftResolvent j q (a : ℂ) * blockUnitVec j q) =
      (polyQ a b s .four j (star z))ᴴ * ((polyQ a b s .four j (a : ℂ))ᴴ)⁻¹ := by
  have hQ4hdet : IsUnit (polyQ a b s .four j (a : ℂ))ᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact (Matrix.isUnit_iff_isUnit_det _ |>.mp hQ4).star
  have h := congrArg (· * ((polyQ a b s .four j (a : ℂ))ᴴ)⁻¹)
    (one_sub_smul_uVec1_resolvent_hankel_inv_mul_polyQ_four a b s hs hH1 hH4 z)
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ4hdet, Matrix.mul_one] using h

/-- Adjoint specialization at `z = 0`:
`I + a v_jᴴ R_j(a)ᴴ H_{1,j}⁻¹ u_{1,j} = Q_{4,j}(a)⁻¹ Q_{4,j}(0)`. -/
theorem one_add_smul_blockUnitVec_resolvent_hankel_inv_uVec1_eq_polyQ_four (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {j : ℕ}
    (hH1 : (hankelMat a b s .one j).PosDef)
    (hH4 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .four j'))
    (hQ4 : IsUnit (polyQ a b s .four j (a : ℂ))) :
    1 + (a : ℂ) • ((blockUnitVec j q)ᴴ * (blockShiftResolvent j q (a : ℂ))ᴴ *
        (hankelMat a b s .one j)⁻¹ * uVec1 s j) =
      (polyQ a b s .four j (a : ℂ))⁻¹ * polyQ a b s .four j 0 := by
  have h := congrArg Matrix.conjTranspose
    (one_sub_smul_uVec1_resolvent_hankel_inv_eq_polyQ_four a b s hs hH1 hH4 hQ4 0)
  have hH1inv : ((hankelMat a b s .one j)⁻¹)ᴴ = (hankelMat a b s .one j)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hH1.isHermitian.eq]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, star_zero,
    zero_sub, RCLike.star_def, map_neg, conj_ofReal, neg_smul, sub_neg_eq_add] at h
  simp only [blockShiftResolvent_zero, Matrix.conjTranspose_mul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_nonsing_inv, Matrix.one_mul, hH1inv,
    Matrix.mul_assoc] at h
  simpa only [Matrix.mul_assoc] using h

private lemma hankelMat_three_mul_blockUnitVec_add_smul_uVec3_add_uVec2Hat (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    hankelMat a b s .three n * blockUnitVec n q + (a : ℂ) • uVec3 b s n + uVec2Hat a b s n =
      0 := by
  ext ⟨r, i⟩ l
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_blockUnitVec_apply,
    hankelMat_apply, Fin.val_zero, add_zero, uVec3_apply, uVec2Hat_apply, Matrix.zero_apply]
  by_cases hr : (r : ℕ) = 0
  · simp only [hr, ↓reduceIte, momentSeq_three, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  · simp only [hr, ↓reduceIte, momentSeq_three, momentSeq_two, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [(by omega : (r : ℕ) - 1 + 1 = (r : ℕ)), (by omega : (r : ℕ) - 1 + 2 = (r : ℕ) + 1)]
    push_cast; ring

/-- Cleared-denominator form of `[abKN]` (3.26):
`(I + a u_{3,n}ᴴ H_{3,n}⁻¹ R_n(a) v_n) Q_{2,n}(a)ᴴ = Q_{2,n}(0)ᴴ`. -/
theorem one_add_smul_uVec3_hankel_inv_resolvent_mul_polyQ_two (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH3 : (hankelMat a b s .three n).PosDef)
    (hH2 : ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .two n')) :
    (1 + (a : ℂ) • ((uVec3 b s n)ᴴ * (hankelMat a b s .three n)⁻¹ *
        blockShiftResolvent n q (a : ℂ) * blockUnitVec n q)) * (polyQ a b s .two n (a : ℂ))ᴴ =
      (polyQ a b s .two n 0)ᴴ := by
  have hH3det : IsUnit (hankelMat a b s .three n).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp hH3.isUnit
  have hterm :
      (uVec3 b s n)ᴴ * (hankelMat a b s .three n)⁻¹ * blockShiftResolvent n q (a : ℂ) *
          blockUnitVec n q * (polyQ a b s .two n (a : ℂ))ᴴ =
        (uVec3 b s n)ᴴ * sigmaMat a b s .two n := by
    calc
      (uVec3 b s n)ᴴ * (hankelMat a b s .three n)⁻¹ * blockShiftResolvent n q (a : ℂ) *
            blockUnitVec n q * (polyQ a b s .two n (a : ℂ))ᴴ
          = (uVec3 b s n)ᴴ * (hankelMat a b s .three n)⁻¹ *
              (blockShiftResolvent n q (a : ℂ) * blockUnitVec n q *
                (polyQ a b s .two n (a : ℂ))ᴴ) := by simp only [Matrix.mul_assoc]
      _ = (uVec3 b s n)ᴴ * sigmaMat a b s .two n := by
            rw [resolvent_at_a_mul_blockUnitVec_mul_conjTranspose_polyQ_two a b s hs hH2,
              ← Matrix.mul_assoc _ (hankelMat a b s .three n) (sigmaMat a b s .two n),
              Matrix.mul_assoc _ (hankelMat a b s .three n)⁻¹ (hankelMat a b s .three n),
              Matrix.nonsing_inv_mul _ hH3det, Matrix.mul_one]
  have hsum :
      (blockUnitVec n q)ᴴ * hankelMat a b s .three n + (a : ℂ) • (uVec3 b s n)ᴴ +
        (uVec2Hat a b s n)ᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose
      (hankelMat_three_mul_blockUnitVec_add_smul_uVec3_add_uVec2Hat a b s n)
    rw [Matrix.conjTranspose_zero, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, (isHermitian_hankelMat a b s hs .three n).eq,
      Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal] at h; exact h
  have hQ0 : (polyQ a b s .two n 0)ᴴ = -((uVec2Hat a b s n)ᴴ * sigmaMat a b s .two n) := by
    rw [polyQ_two_eval_zero, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hterm,
    conjTranspose_polyQ_two_at_a a b s hs n, hQ0, ← sub_eq_zero, sub_neg_eq_add]
  calc
    (blockUnitVec n q)ᴴ * hankelMat a b s .three n * sigmaMat a b s .two n +
        (a : ℂ) • ((uVec3 b s n)ᴴ * sigmaMat a b s .two n) +
        (uVec2Hat a b s n)ᴴ * sigmaMat a b s .two n
        = ((blockUnitVec n q)ᴴ * hankelMat a b s .three n + (a : ℂ) • (uVec3 b s n)ᴴ +
            (uVec2Hat a b s n)ᴴ) * sigmaMat a b s .two n := by
          rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul]
    _ = 0 := by rw [hsum, Matrix.zero_mul]

/-- Identity `[abKN]` (3.26):
`I + a u_{3,n}ᴴ H_{3,n}⁻¹ R_n(a) v_n = Q_{2,n}(0)ᴴ (Q_{2,n}(a)ᴴ)⁻¹`. -/
theorem one_add_smul_uVec3_hankel_inv_resolvent_eq_polyQ_two (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH3 : (hankelMat a b s .three n).PosDef)
    (hH2 : ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .two n'))
    (hQ2 : IsUnit (polyQ a b s .two n (a : ℂ))) :
    1 + (a : ℂ) • ((uVec3 b s n)ᴴ * (hankelMat a b s .three n)⁻¹ *
        blockShiftResolvent n q (a : ℂ) * blockUnitVec n q) =
      (polyQ a b s .two n 0)ᴴ * ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹ := by
  have hQ2hdet : IsUnit (polyQ a b s .two n (a : ℂ))ᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact (Matrix.isUnit_iff_isUnit_det _ |>.mp hQ2).star
  have h := congrArg (· * ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹)
    (one_add_smul_uVec3_hankel_inv_resolvent_mul_polyQ_two a b s hs hH3 hH2)
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ2hdet, Matrix.mul_one] using h

/-- Cleared-denominator form of `[abKN]` (3.28):
`v_nᴴ H_{3,n}⁻¹ R_n(a) v_n Q_{2,n}(a)ᴴ = P_{2,n}(0)ᴴ`. -/
theorem conjTranspose_blockUnitVec_hankel_three_inv_resolvent_mul_polyQ_two (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH3 : (hankelMat a b s .three n).PosDef)
    (hH2 : ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .two n')) :
    (blockUnitVec n q)ᴴ * (hankelMat a b s .three n)⁻¹ * blockShiftResolvent n q (a : ℂ) *
        blockUnitVec n q * (polyQ a b s .two n (a : ℂ))ᴴ =
      (polyP a b s .two n 0)ᴴ := by
  have hH3det : IsUnit (hankelMat a b s .three n).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp hH3.isUnit
  calc
    (blockUnitVec n q)ᴴ * (hankelMat a b s .three n)⁻¹ * blockShiftResolvent n q (a : ℂ) *
          blockUnitVec n q * (polyQ a b s .two n (a : ℂ))ᴴ
        = (blockUnitVec n q)ᴴ * (hankelMat a b s .three n)⁻¹ *
            (blockShiftResolvent n q (a : ℂ) * blockUnitVec n q *
              (polyQ a b s .two n (a : ℂ))ᴴ) := by simp only [Matrix.mul_assoc]
    _ = (polyP a b s .two n 0)ᴴ := by
          rw [resolvent_at_a_mul_blockUnitVec_mul_conjTranspose_polyQ_two a b s hs hH2,
            ← Matrix.mul_assoc _ (hankelMat a b s .three n) (sigmaMat a b s .two n),
            Matrix.mul_assoc _ (hankelMat a b s .three n)⁻¹ (hankelMat a b s .three n),
            Matrix.nonsing_inv_mul _ hH3det, Matrix.mul_one, conjTranspose_polyP_eval_zero]

/-- Identity `[abKN]` (3.28):
`-b v_nᴴ H_{3,n}⁻¹ R_n(a) v_n = -b P_{2,n}(0)ᴴ (Q_{2,n}(a)ᴴ)⁻¹`. -/
theorem conjTranspose_blockUnitVec_hankel_three_inv_resolvent_eq_polyP_two (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH3 : (hankelMat a b s .three n).PosDef)
    (hH2 : ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .two n'))
    (hQ2 : IsUnit (polyQ a b s .two n (a : ℂ))) :
    -(b : ℂ) • ((blockUnitVec n q)ᴴ * (hankelMat a b s .three n)⁻¹ *
        blockShiftResolvent n q (a : ℂ) * blockUnitVec n q) =
      -(b : ℂ) • ((polyP a b s .two n 0)ᴴ * ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹) := by
  have hQ2hdet : IsUnit (polyQ a b s .two n (a : ℂ))ᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact (Matrix.isUnit_iff_isUnit_det _ |>.mp hQ2).star
  have h := congrArg (· * ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹)
    (conjTranspose_blockUnitVec_hankel_three_inv_resolvent_mul_polyQ_two a b s hs hH3 hH2)
  rw [Matrix.mul_assoc _ (polyQ a b s .two n (a : ℂ))ᴴ, Matrix.mul_nonsing_inv _ hQ2hdet,
    Matrix.mul_one] at h
  rw [h]

end AbKNIdentities

section LemmaA1Coupling

variable {q : ℕ}

/-- Coupling identity :
`(v_j * u_jᴴ + (I - b T_j) * H_{1,j}) * \Sigma_{3,j} = 0`. -/
theorem blockUnitVec_mul_conjTranspose_uVec_add_hankel_one_mul_sigmaMat_three (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {j : ℕ}
    (hH3 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .three j')) :
    (blockUnitVec j q * (uVec s j)ᴴ +
        (1 - (b : ℂ) • blockShift j q) * hankelMat a b s .one j) *
        sigmaMat a b s .three j = 0 := by
  have h83 := blockShift_mul_hankelMat_three a b s hs j
  have hsum :
      blockUnitVec j q * (uVec s j)ᴴ +
          (1 - (b : ℂ) • blockShift j q) * hankelMat a b s .one j =
        -(blockShift j q * hankelMat a b s .three j) := by
    rw [h83]
    abel
  rw [hsum, Matrix.neg_mul, Matrix.mul_assoc,
    blockShift_mul_hankelMat_mul_sigmaMat_of_isUnit a b s j hH3, neg_zero]

/-- Coupling identity :
`(b u_{4,j} * v_jᴴ - v_j * \widehat u_{2,j}ᴴ + H_{4,j} * (I - b T_jᴴ)) * \Sigma_{2,j} = 0`. -/
theorem smul_uVec4_sub_blockUnitVec_mul_uVec2Hat_add_hankel_four_mul_sigmaMat_two (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {j : ℕ}
    (hH2 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .two j')) :
    ((b : ℂ) • (uVec4 a s j * (blockUnitVec j q)ᴴ) -
        blockUnitVec j q * (uVec2Hat a b s j)ᴴ +
        hankelMat a b s .four j * (1 - (b : ℂ) • (blockShift j q)ᴴ)) *
        sigmaMat a b s .two j = 0 := by
  have hV77 := blockShift_mul_hankelMat_two a b s hs j
  have hsum :
      (b : ℂ) • (uVec4 a s j * (blockUnitVec j q)ᴴ) -
          blockUnitVec j q * (uVec2Hat a b s j)ᴴ +
          hankelMat a b s .four j * (1 - (b : ℂ) • (blockShift j q)ᴴ) =
        -(blockShift j q * hankelMat a b s .two j) := by
    rw [hV77]
    abel
  rw [hsum, Matrix.neg_mul, Matrix.mul_assoc,
    blockShift_mul_hankelMat_mul_sigmaMat_of_isUnit a b s j hH2, neg_zero]

private lemma blockShift_mul_hankelMat_three_eq_uVec3 (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) (j : ℕ) :
    blockShift j q * hankelMat a b s .three j =
      blockUnitVec j q * (uVec3 b s j)ᴴ - (b : ℂ) • (uVec1 s j * (blockUnitVec j q)ᴴ) -
        hankelMat a b s .one j * (1 - (b : ℂ) • (blockShift j q)ᴴ) := by
  have h := congrArg Matrix.conjTranspose
    (hankelMat_three_mul_conjTranspose_blockShift_eq_uVec3 a b s hs j)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, RCLike.star_def, conj_ofReal,
    (isHermitian_hankelMat a b s hs .three j).eq,
    (isHermitian_hankelMat a b s hs .one j).eq] at h
  exact h

private lemma blockShift_mul_hankelMat_four_eq_uVec4 (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) (j : ℕ) :
    blockShift j q * hankelMat a b s .four j =
      blockUnitVec j q * (uVec4 a s j)ᴴ + (a : ℂ) • (uVec1 s j * (blockUnitVec j q)ᴴ) +
        hankelMat a b s .one j * (1 - (a : ℂ) • (blockShift j q)ᴴ) := by
  have h := congrArg Matrix.conjTranspose
    (hankelMat_four_mul_conjTranspose_blockShift_eq_uVec4 a b s hs j)
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
    RCLike.star_def, conj_ofReal, (isHermitian_hankelMat a b s hs .four j).eq,
    (isHermitian_hankelMat a b s hs .one j).eq] at h
  exact h

/-- Coupling identity :
`(v_j * u_{3,j}ᴴ - b u_{1,j} * v_jᴴ - H_{1,j} * (I - b T_jᴴ)) * \Sigma_{3,j} = 0`. -/
theorem blockUnitVec_mul_conjTranspose_uVec3_sub_hankel_one_mul_sigmaMat_three (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {j : ℕ}
    (hH3 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .three j')) :
    (blockUnitVec j q * (uVec3 b s j)ᴴ -
        (b : ℂ) • (uVec1 s j * (blockUnitVec j q)ᴴ) -
        hankelMat a b s .one j * (1 - (b : ℂ) • (blockShift j q)ᴴ)) *
        sigmaMat a b s .three j = 0 := by
  rw [← blockShift_mul_hankelMat_three_eq_uVec3 a b s hs j, Matrix.mul_assoc,
    blockShift_mul_hankelMat_mul_sigmaMat_of_isUnit a b s j hH3]

/-- Coupling identity :
`(v_j * u_{4,j}ᴴ + a u_{1,j} * v_jᴴ + H_{1,j} * (I - a T_jᴴ)) * \Sigma_{4,j} = 0`. -/
theorem blockUnitVec_mul_conjTranspose_uVec4_add_hankel_one_mul_sigmaMat_four (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {j : ℕ}
    (hH4 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .four j')) :
    (blockUnitVec j q * (uVec4 a s j)ᴴ +
        (a : ℂ) • (uVec1 s j * (blockUnitVec j q)ᴴ) +
        hankelMat a b s .one j * (1 - (a : ℂ) • (blockShift j q)ᴴ)) *
        sigmaMat a b s .four j = 0 := by
  rw [← blockShift_mul_hankelMat_four_eq_uVec4 a b s hs j, Matrix.mul_assoc,
    blockShift_mul_hankelMat_mul_sigmaMat_of_isUnit a b s j hH4]

/-- Coupling identity :
`(u_{4,j} * v_{j+1}ᴴ + a v_j * u_{1,j+1}ᴴ - H_{4,j} * L_{1,j+1}ᴴ) * \Sigma_{1,j+1} = 0`. -/
theorem uVec4_mul_conjTranspose_blockUnitVec_succ_add_sub_hankel_four_mul_sigmaMat_one (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {j : ℕ}
    (hH1 : IsUnit (hankelMat a b s .one j)) :
    (uVec4 a s j * (blockUnitVec (j + 1) q)ᴴ +
        (a : ℂ) • (blockUnitVec j q * (uVec1 s (j + 1))ᴴ) -
        hankelMat a b s .four j * (blockShiftL1 (j + 1) q)ᴴ) *
        sigmaMat a b s .one (j + 1) = 0 := by
  have hV7 := uVec4_mul_conjTranspose_blockUnitVec_add_smul_sub_hankelMat_four a b s hs j
  have hsum :
      uVec4 a s j * (blockUnitVec (j + 1) q)ᴴ +
          (a : ℂ) • (blockUnitVec j q * (uVec1 s (j + 1))ᴴ) -
          hankelMat a b s .four j * (blockShiftL1 (j + 1) q)ᴴ =
        -((1 - (a : ℂ) • blockShift j q) * (blockShiftL2 (j + 1) q)ᴴ *
          hankelMat a b s .one (j + 1)) :=
    eq_neg_of_add_eq_zero_left hV7
  rw [hsum, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    conjTranspose_blockShiftL2_mul_hankelMat_mul_sigmaMat_of_isUnit a b s hH1,
    Matrix.mul_zero, neg_zero]

/-- Coupling identity :
`(-H_{4,n} * R_n(a)ᴴ * L_{1,n+1}ᴴ + R_n(a) * u_{4,n} * v_{n+1}ᴴ * R_{n+1}(a)ᴴ) *`
`\Sigma_{1,n+1} = 0`. -/
theorem neg_hankel_four_resolvent_blockShiftL1_add_resolvent_uVec4_mul_sigmaMat_one (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) {n : ℕ} (hH1 : IsUnit (hankelMat a b s .one n)) :
    (-(hankelMat a b s .four n * (blockShiftResolvent n q (a : ℂ))ᴴ *
          (blockShiftL1 (n + 1) q)ᴴ) +
        blockShiftResolvent n q (a : ℂ) * uVec4 a s n * (blockUnitVec (n + 1) q)ᴴ *
          (blockShiftResolvent (n + 1) q (a : ℂ))ᴴ) *
        sigmaMat a b s .one (n + 1) = 0 := by
  have hRu4 : blockShiftResolvent n q (a : ℂ) * uVec4 a s n = uVec s n := by
    rw [uVec4_def, ← Matrix.mul_assoc, blockShiftResolvent_mul_one_sub_smul, Matrix.one_mul]
  have hRL1 :
      (blockShiftResolvent n q (a : ℂ))ᴴ * (blockShiftL1 (n + 1) q)ᴴ =
        (blockShiftL1 (n + 1) q)ᴴ * (blockShiftResolvent (n + 1) q (a : ℂ))ᴴ :=
    (conjTranspose_blockShiftL1_mul_conjTranspose_blockShiftResolvent n q (a : ℂ)).symm
  have hmid :
      -(hankelMat a b s .four n * (blockShiftL1 (n + 1) q)ᴴ) +
          uVec s n * (blockUnitVec (n + 1) q)ᴴ =
        -((blockShiftL2 (n + 1) q)ᴴ * hankelMat a b s .one (n + 1) *
          (1 - (a : ℂ) • (blockShift (n + 1) q)ᴴ)) := by
    have h4 := hankelMat_four_eq a b s n
    have h83a := hankelMat_mul_conjTranspose_blockShiftL1_sub a b s n
    have hV4 :=
      uVec_mul_conjTranspose_blockUnitVec_sub_shiftedHankelMat_mul_conjTranspose_blockShiftL1
        a b s n
    rw [h4, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
    ext x y
    have he1 := congrFun (congrFun h83a x) y
    have he2 := congrFun (congrFun hV4 x) y
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply] at he1 he2 ⊢
    linear_combination (a : ℂ) * he1 + he2
  have hR1 :
      (1 - (a : ℂ) • (blockShift (n + 1) q)ᴴ) * (blockShiftResolvent (n + 1) q (a : ℂ))ᴴ = 1 := by
    simpa [RCLike.star_def, Complex.conj_ofReal] using
      one_sub_smul_conjTranspose_blockShift_mul_resolvent (n + 1) q (a : ℂ)
  calc
    (-(hankelMat a b s .four n * (blockShiftResolvent n q (a : ℂ))ᴴ *
          (blockShiftL1 (n + 1) q)ᴴ) +
        blockShiftResolvent n q (a : ℂ) * uVec4 a s n * (blockUnitVec (n + 1) q)ᴴ *
          (blockShiftResolvent (n + 1) q (a : ℂ))ᴴ) *
        sigmaMat a b s .one (n + 1)
        = (-(hankelMat a b s .four n * (blockShiftL1 (n + 1) q)ᴴ) +
            uVec s n * (blockUnitVec (n + 1) q)ᴴ) *
            (blockShiftResolvent (n + 1) q (a : ℂ))ᴴ * sigmaMat a b s .one (n + 1) := by
          rw [Matrix.mul_assoc (hankelMat a b s .four n), hRL1, ← Matrix.mul_assoc, hRu4,
            ← Matrix.neg_mul, ← Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc (uVec s n)]
    _ = -((blockShiftL2 (n + 1) q)ᴴ * (hankelMat a b s .one (n + 1) *
            sigmaMat a b s .one (n + 1))) := by
          rw [hmid, Matrix.neg_mul, Matrix.mul_assoc _ (1 - _), hR1, Matrix.mul_one,
            Matrix.neg_mul, Matrix.mul_assoc (blockShiftL2 (n + 1) q)ᴴ]
    _ = 0 := by
          rw [conjTranspose_blockShiftL2_mul_hankelMat_mul_sigmaMat_of_isUnit a b s hH1, neg_zero]

/-- Coupling identity :
`\Sigma_{4,j}ᴴ * (b u_{4,j} v_jᴴ + a v_j u_{3,j}ᴴ - (b - a) R_j(a) u_{4,j} v_jᴴ R_j(a)ᴴ) *`
`\Sigma_{3,j} = 0`. -/
theorem conjTranspose_sigmaMat_four_mul_uVec4_uVec3_coupling_mul_sigmaMat_three (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {j : ℕ}
    (hH3 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .three j'))
    (hH4 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .four j')) :
    (sigmaMat a b s .four j)ᴴ *
        ((b : ℂ) • (uVec4 a s j * (blockUnitVec j q)ᴴ) +
          (a : ℂ) • (blockUnitVec j q * (uVec3 b s j)ᴴ) -
          ((b - a : ℝ) : ℂ) • (blockShiftResolvent j q (a : ℂ) * uVec4 a s j *
            (blockUnitVec j q)ᴴ * (blockShiftResolvent j q (a : ℂ))ᴴ)) *
        sigmaMat a b s .three j = 0 := by
  have h4null : (sigmaMat a b s .four j)ᴴ * hankelMat a b s .four j * (blockShift j q)ᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose
      (blockShift_mul_hankelMat_mul_sigmaMat_of_isUnit a b s j hH4)
    rw [Matrix.conjTranspose_zero, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (isHermitian_hankelMat a b s hs .four j).eq] at h
    simpa only [Matrix.mul_assoc] using h
  have h3null : blockShift j q * (hankelMat a b s .three j * sigmaMat a b s .three j) = 0 :=
    blockShift_mul_hankelMat_mul_sigmaMat_of_isUnit a b s j hH3
  have hcomb :
      (b : ℂ) • (uVec4 a s j * (blockUnitVec j q)ᴴ) +
          (a : ℂ) • (blockUnitVec j q * (uVec3 b s j)ᴴ) =
        (b : ℂ) • (hankelMat a b s .four j * (blockShift j q)ᴴ) +
          (a : ℂ) • (blockShift j q * hankelMat a b s .three j) -
          ((b - a : ℝ) : ℂ) • hankelMat a b s .one j := by
    have hV99 := hankelMat_four_mul_conjTranspose_blockShift_eq_uVec4 a b s hs j
    have hV88t := blockShift_mul_hankelMat_three_eq_uVec3 a b s hs j
    have h78 := hankelMat_mul_conjTranspose_blockShift_sub a b s hs .one j
    rw [uVecR_one] at h78
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] at hV99
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at hV88t
    ext x y
    have he99 := congrFun (congrFun hV99 x) y
    have he88 := congrFun (congrFun hV88t x) y
    have he78 := congrFun (congrFun h78 x) y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      at he99 he88 he78 ⊢
    push_cast
    linear_combination -(b : ℂ) * he99 - (a : ℂ) * he88 - (a : ℂ) * (b : ℂ) * he78
  have hRu4 : blockShiftResolvent j q (a : ℂ) * uVec4 a s j = uVec s j := by
    rw [uVec4_def, ← Matrix.mul_assoc, blockShiftResolvent_mul_one_sub_smul, Matrix.one_mul]
  have hR : (1 - (a : ℂ) • (blockShift j q)ᴴ) * (blockShiftResolvent j q (a : ℂ))ᴴ = 1 := by
    simpa [RCLike.star_def, Complex.conj_ofReal] using
      one_sub_smul_conjTranspose_blockShift_mul_resolvent j q (a : ℂ)
  have hH1u :
      hankelMat a b s .one j +
          uVec s j * (blockUnitVec j q)ᴴ * (blockShiftResolvent j q (a : ℂ))ᴴ =
        hankelMat a b s .four j * (blockShift j q)ᴴ * (blockShiftResolvent j q (a : ℂ))ᴴ := by
    calc
      hankelMat a b s .one j +
            uVec s j * (blockUnitVec j q)ᴴ * (blockShiftResolvent j q (a : ℂ))ᴴ
          = (hankelMat a b s .one j * (1 - (a : ℂ) • (blockShift j q)ᴴ) +
              uVec s j * (blockUnitVec j q)ᴴ) * (blockShiftResolvent j q (a : ℂ))ᴴ := by
            rw [Matrix.add_mul, Matrix.mul_assoc (hankelMat a b s .one j), hR, Matrix.mul_one]
      _ = hankelMat a b s .four j * (blockShift j q)ᴴ * (blockShiftResolvent j q (a : ℂ))ᴴ := by
            rw [add_comm (hankelMat a b s .one j * _),
              ← hankelMat_four_mul_conjTranspose_blockShift]
  calc
    (sigmaMat a b s .four j)ᴴ *
          ((b : ℂ) • (uVec4 a s j * (blockUnitVec j q)ᴴ) +
            (a : ℂ) • (blockUnitVec j q * (uVec3 b s j)ᴴ) -
            ((b - a : ℝ) : ℂ) • (blockShiftResolvent j q (a : ℂ) * uVec4 a s j *
              (blockUnitVec j q)ᴴ * (blockShiftResolvent j q (a : ℂ))ᴴ)) *
          sigmaMat a b s .three j
        = (sigmaMat a b s .four j)ᴴ *
            ((b : ℂ) • (hankelMat a b s .four j * (blockShift j q)ᴴ) +
              (a : ℂ) • (blockShift j q * hankelMat a b s .three j) -
              ((b - a : ℝ) : ℂ) • (hankelMat a b s .one j +
                uVec s j * (blockUnitVec j q)ᴴ * (blockShiftResolvent j q (a : ℂ))ᴴ)) *
            sigmaMat a b s .three j := by
          rw [hcomb, hRu4]
          congr 2
          ext x y
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
    _ = (b : ℂ) • ((sigmaMat a b s .four j)ᴴ * hankelMat a b s .four j * (blockShift j q)ᴴ *
              sigmaMat a b s .three j) +
            (a : ℂ) • ((sigmaMat a b s .four j)ᴴ *
              (blockShift j q * (hankelMat a b s .three j * sigmaMat a b s .three j))) -
            ((b - a : ℝ) : ℂ) • (((sigmaMat a b s .four j)ᴴ * hankelMat a b s .four j *
              (blockShift j q)ᴴ) * (blockShiftResolvent j q (a : ℂ))ᴴ *
              sigmaMat a b s .three j) := by
          rw [hH1u]
          simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = 0 := by
          rw [h4null, Matrix.zero_mul, smul_zero, h3null, Matrix.mul_zero, smul_zero, add_zero,
            Matrix.zero_mul, Matrix.zero_mul, smul_zero, sub_self]

end LemmaA1Coupling

section Remark660AndPbQb

variable {q : ℕ}

/-- Helper identity `R_j(b) * v_j * Q_{3,j}(b)ᴴ = H_{1,j} * \Sigma_{3,j}`. -/
theorem resolvent_at_b_mul_blockUnitVec_mul_conjTranspose_polyQ_three (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {j : ℕ}
    (hH3 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .three j')) :
    blockShiftResolvent j q (b : ℂ) * blockUnitVec j q * (polyQ a b s .three j (b : ℂ))ᴴ =
      hankelMat a b s .one j * sigmaMat a b s .three j := by
  have hpqH00 := blockUnitVec_mul_conjTranspose_uVec_add_hankel_one_mul_sigmaMat_three a b s hs hH3
  rw [Matrix.add_mul] at hpqH00
  have hvu : -(blockUnitVec j q * (uVec s j)ᴴ * sigmaMat a b s .three j) =
      (1 - (b : ℂ) • blockShift j q) * (hankelMat a b s .one j * sigmaMat a b s .three j) := by
    rw [← Matrix.mul_assoc (1 - (b : ℂ) • blockShift j q)]
    exact (eq_neg_of_add_eq_zero_right hpqH00).symm
  calc
    blockShiftResolvent j q (b : ℂ) * blockUnitVec j q * (polyQ a b s .three j (b : ℂ))ᴴ
        = blockShiftResolvent j q (b : ℂ) *
            (-(blockUnitVec j q * (uVec s j)ᴴ * sigmaMat a b s .three j)) := by
          rw [conjTranspose_polyQ_three_at_b, Matrix.mul_neg, Matrix.mul_neg]
          simp only [Matrix.mul_assoc]
    _ = blockShiftResolvent j q (b : ℂ) *
            ((1 - (b : ℂ) • blockShift j q) *
              (hankelMat a b s .one j * sigmaMat a b s .three j)) := by
          rw [hvu]
    _ = hankelMat a b s .one j * sigmaMat a b s .three j := by
          rw [← Matrix.mul_assoc, blockShiftResolvent_mul_one_sub_smul, Matrix.one_mul]

/-- Coupling identity :
`v_jᴴ * R_j(\bar z)ᴴ * H_{1,j}⁻¹ * R_j(b) * v_j * Q_{3,j}(b)ᴴ = P_{3,j}(\bar z)ᴴ`. -/
theorem conjTranspose_blockUnitVec_resolvent_hankel_one_inv_resolvent_at_b_mul_polyQ_three
    (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {j : ℕ}
    (hH1 : IsUnit (hankelMat a b s .one j))
    (hH3 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .three j')) (z : ℂ) :
    (blockUnitVec j q)ᴴ * (blockShiftResolvent j q (star z))ᴴ * (hankelMat a b s .one j)⁻¹ *
        blockShiftResolvent j q (b : ℂ) * blockUnitVec j q * (polyQ a b s .three j (b : ℂ))ᴴ =
      (polyP a b s .three j (star z))ᴴ := by
  have hH1det : IsUnit (hankelMat a b s .one j).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp hH1
  calc
    (blockUnitVec j q)ᴴ * (blockShiftResolvent j q (star z))ᴴ * (hankelMat a b s .one j)⁻¹ *
          blockShiftResolvent j q (b : ℂ) * blockUnitVec j q * (polyQ a b s .three j (b : ℂ))ᴴ
        = (blockUnitVec j q)ᴴ * (blockShiftResolvent j q (star z))ᴴ *
            (hankelMat a b s .one j)⁻¹ *
            (blockShiftResolvent j q (b : ℂ) * blockUnitVec j q *
              (polyQ a b s .three j (b : ℂ))ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = (blockUnitVec j q)ᴴ * (blockShiftResolvent j q (star z))ᴴ *
            ((hankelMat a b s .one j)⁻¹ * hankelMat a b s .one j) * sigmaMat a b s .three j := by
          rw [resolvent_at_b_mul_blockUnitVec_mul_conjTranspose_polyQ_three a b s hs hH3]
          simp only [Matrix.mul_assoc]
    _ = (polyP a b s .three j (star z))ᴴ := by
          rw [Matrix.nonsing_inv_mul _ hH1det, Matrix.mul_one, conjTranspose_polyP]

/-- Schur complement factorization :
`\widehat H_{1,j} = P_{1,j}(b) * Q_{3,j}(b)ᴴ`. -/
theorem hankelSchur_one_eq_polyP_one_mul_conjTranspose_polyQ_three (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {j : ℕ}
    (hH1 : (hankelMat a b s .one j).PosDef)
    (hH3 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .three j')) :
    hankelSchur a b s .one j =
      polyP a b s .one j (b : ℂ) * (polyQ a b s .three j (b : ℂ))ᴴ := by
  cases j with
  | zero =>
    rw [hankelSchur_zero, momentSeq_one, polyP_zero, Matrix.one_mul, polyQ_zero_three, (hs 0).eq]
  | succ j' =>
    let C : Matrix (Fin (j' + 1) × Fin q) (Fin q) ℂ :=
      (hankelMat a b s .one j')⁻¹ * blockShiftResolvent j' q (b : ℂ) * blockUnitVec j' q *
        (polyQ a b s .three (j' + 1) (b : ℂ))ᴴ
    let M : Matrix (Fin q) (Fin q) ℂ :=
      (hankelSchur a b s .one (j' + 1))⁻¹ * polyP a b s .one (j' + 1) (b : ℂ) *
        (polyQ a b s .three (j' + 1) (b : ℂ))ᴴ
    have hL2v :
        (blockUnitVec (j' + 1) q)ᴴ * blockShiftL2 (j' + 1) q = (blockUnitVec j' q)ᴴ := by
      have h := congrArg Matrix.conjTranspose (conjTranspose_blockShiftL2_mul_blockUnitVec j' q)
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
    have hinv := hankelMat_succ_inv_eq a b s hs hH1
    have hpoly : ∀ z : ℂ,
        (blockUnitVec j' q)ᴴ * (blockShiftResolvent j' q (star z))ᴴ * C +
          (polyP a b s .one (j' + 1) (star z))ᴴ * M =
          (polyP a b s .three (j' + 1) (star z))ᴴ := by
      intro z
      have hpq0 :=
        conjTranspose_blockUnitVec_resolvent_hankel_one_inv_resolvent_at_b_mul_polyQ_three
          a b s hs hH1.isUnit hH3 z
      rw [hinv, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul] at hpq0
      have hT1 :
          (blockUnitVec (j' + 1) q)ᴴ * (blockShiftResolvent (j' + 1) q (star z))ᴴ *
              (blockShiftL2 (j' + 1) q * (hankelMat a b s .one j')⁻¹ *
                (blockShiftL2 (j' + 1) q)ᴴ) *
              blockShiftResolvent (j' + 1) q (b : ℂ) * blockUnitVec (j' + 1) q *
              (polyQ a b s .three (j' + 1) (b : ℂ))ᴴ =
            (blockUnitVec j' q)ᴴ * (blockShiftResolvent j' q (star z))ᴴ * C := by
        calc
          (blockUnitVec (j' + 1) q)ᴴ * (blockShiftResolvent (j' + 1) q (star z))ᴴ *
                (blockShiftL2 (j' + 1) q * (hankelMat a b s .one j')⁻¹ *
                  (blockShiftL2 (j' + 1) q)ᴴ) *
                blockShiftResolvent (j' + 1) q (b : ℂ) * blockUnitVec (j' + 1) q *
                (polyQ a b s .three (j' + 1) (b : ℂ))ᴴ
              = ((blockUnitVec (j' + 1) q)ᴴ *
                  ((blockShiftResolvent (j' + 1) q (star z))ᴴ * blockShiftL2 (j' + 1) q)) *
                  (hankelMat a b s .one j')⁻¹ *
                  (((blockShiftL2 (j' + 1) q)ᴴ * blockShiftResolvent (j' + 1) q (b : ℂ)) *
                    blockUnitVec (j' + 1) q) * (polyQ a b s .three (j' + 1) (b : ℂ))ᴴ := by
                simp only [Matrix.mul_assoc]
          _ = (blockUnitVec j' q)ᴴ * (blockShiftResolvent j' q (star z))ᴴ * C := by
                rw [conjTranspose_blockShiftResolvent_mul_blockShiftL2,
                  conjTranspose_blockShiftL2_mul_blockShiftResolvent,
                  ← Matrix.mul_assoc (blockUnitVec (j' + 1) q)ᴴ (blockShiftL2 (j' + 1) q),
                  hL2v, Matrix.mul_assoc (blockShiftResolvent j' q (b : ℂ)),
                  conjTranspose_blockShiftL2_mul_blockUnitVec]
                simp only [C, Matrix.mul_assoc]
      have hT2 :
          (blockUnitVec (j' + 1) q)ᴴ * (blockShiftResolvent (j' + 1) q (star z))ᴴ *
              (sigmaMat a b s .one (j' + 1) * (hankelSchur a b s .one (j' + 1))⁻¹ *
                (sigmaMat a b s .one (j' + 1))ᴴ) *
              blockShiftResolvent (j' + 1) q (b : ℂ) * blockUnitVec (j' + 1) q *
              (polyQ a b s .three (j' + 1) (b : ℂ))ᴴ =
            (polyP a b s .one (j' + 1) (star z))ᴴ * M := by
        dsimp only [M]
        rw [conjTranspose_polyP, polyP_def]
        simp only [Matrix.mul_assoc]
      rw [hT1, hT2] at hpq0
      exact hpq0
    let A : Fin (j' + 2) → Matrix (Fin q) (Fin q) ℂ := fun k ↦
      (if h : (k : ℕ) < j' + 1 then Matrix.of (fun a₁ b₁ ↦ C (⟨k, h⟩, a₁) b₁) else 0) +
        Matrix.of (fun a₁ b₁ ↦ sigmaMat a b s .one (j' + 1) (k, a₁) b₁) * M
    let B : Fin (j' + 2) → Matrix (Fin q) (Fin q) ℂ := fun k ↦
      Matrix.of (fun a₁ b₁ ↦ sigmaMat a b s .three (j' + 1) (k, a₁) b₁)
    have hlow : ∀ z : ℂ,
        (blockUnitVec j' q)ᴴ * (blockShiftResolvent j' q (star z))ᴴ * C =
          ∑ k : Fin (j' + 2), z ^ (k : ℕ) •
            (if h : (k : ℕ) < j' + 1 then
              Matrix.of (fun a₁ b₁ ↦ C (⟨k, h⟩, a₁) b₁) else 0) := by
      intro z
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_self_iff_false,
        smul_zero, add_zero]
      ext a₁ b₁
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single a₁]
      · rw [conjTranspose_blockUnitVec_mul_conjTranspose_blockShiftResolvent_apply]
        simp
      · intro x _ hxa
        rw [conjTranspose_blockUnitVec_mul_conjTranspose_blockShiftResolvent_apply]
        simp [hxa.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hsum_eq : ∀ z : ℂ,
        (∑ k : Fin (j' + 2), z ^ (k : ℕ) • A k) = ∑ k : Fin (j' + 2), z ^ (k : ℕ) • B k := by
      intro z
      have h1 := hpoly z
      rw [hlow z, conjTranspose_polyP_eval_conj_eq_sum, conjTranspose_polyP_eval_conj_eq_sum,
        Matrix.sum_mul] at h1
      have h2 :
          (∑ k : Fin (j' + 2), z ^ (k : ℕ) •
              Matrix.of (fun a₁ b₁ ↦ sigmaMat a b s .one (j' + 1) (k, a₁) b₁) * M) =
            ∑ k : Fin (j' + 2), z ^ (k : ℕ) •
              (Matrix.of (fun a₁ b₁ ↦ sigmaMat a b s .one (j' + 1) (k, a₁) b₁) * M) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.smul_mul]
      rw [h2, ← Finset.sum_add_distrib] at h1
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h1
      rw [smul_add]
    have hcoeff := coeff_eq_of_poly_sum_eq A B hsum_eq (Fin.last (j' + 1))
    have hlast1 :
        Matrix.of (fun a₁ b₁ ↦ sigmaMat a b s .one (j' + 1) (Fin.last (j' + 1), a₁) b₁) = 1 := by
      ext a₁ b₁; simp [sigmaMat_succ_last]
    have hlast3 :
        Matrix.of (fun a₁ b₁ ↦ sigmaMat a b s .three (j' + 1) (Fin.last (j' + 1), a₁) b₁) = 1 := by
      ext a₁ b₁; simp [sigmaMat_succ_last]
    simp only [A, B, Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_add, hlast1, Matrix.one_mul,
      hlast3] at hcoeff
    have hS : (hankelSchur a b s .one (j' + 1)).PosDef := hankelSchur_posDef hs hH1
    have hSdet : IsUnit (hankelSchur a b s .one (j' + 1)).det :=
      Matrix.isUnit_iff_isUnit_det _ |>.mp hS.isUnit
    have hmul := congrArg (hankelSchur a b s .one (j' + 1) * ·) hcoeff
    rw [Matrix.mul_one] at hmul
    simpa only [M, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSdet, Matrix.one_mul] using
      hmul.symm

/-- Cleared-denominator form of repaired :
`(I - (z - b) u_{1,j}ᴴ R_j(\bar z)ᴴ H_{1,j}⁻¹ R_j(b) v_j) Q_{3,j}(b)ᴴ = Q_{3,j}(\bar z)ᴴ`. -/
theorem one_sub_smul_uVec1_resolvent_hankel_inv_at_b_mul_polyQ_three (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {j : ℕ}
    (hH1 : (hankelMat a b s .one j).PosDef)
    (hH3 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .three j')) (z : ℂ) :
    (1 - (z - (b : ℂ)) • ((uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ *
        (hankelMat a b s .one j)⁻¹ * blockShiftResolvent j q (b : ℂ) * blockUnitVec j q)) *
        (polyQ a b s .three j (b : ℂ))ᴴ =
      (polyQ a b s .three j (star z))ᴴ := by
  have hR : (1 - (b : ℂ) • (blockShift j q)ᴴ) * (blockShiftResolvent j q (b : ℂ))ᴴ = 1 := by
    simpa [RCLike.star_def, Complex.conj_ofReal] using
      one_sub_smul_conjTranspose_blockShift_mul_resolvent j q (b : ℂ)
  have hu3b : (uVec3 b s j)ᴴ * (blockShiftResolvent j q (b : ℂ))ᴴ = -((uVec s j)ᴴ) := by
    rw [uVec3_def, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal,
      Matrix.neg_mul, Matrix.mul_assoc, hR, Matrix.mul_one]
  have hsub := conjTranspose_blockShiftResolvent_sub j q (b : ℂ) z
  rw [show (blockShiftResolvent j q (star (b : ℂ)))ᴴ = (blockShiftResolvent j q (b : ℂ))ᴴ by
    simp [RCLike.star_def]] at hsub
  have hQdiff :
      (polyQ a b s .three j (b : ℂ))ᴴ - (polyQ a b s .three j (star z))ᴴ =
        (z - (b : ℂ)) • ((uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ *
          sigmaMat a b s .three j) := by
    calc
      (polyQ a b s .three j (b : ℂ))ᴴ - (polyQ a b s .three j (star z))ᴴ
          = (uVec3 b s j)ᴴ * ((blockShiftResolvent j q (b : ℂ))ᴴ -
              (blockShiftResolvent j q (star z))ᴴ) * sigmaMat a b s .three j := by
            rw [conjTranspose_polyQ_three, conjTranspose_polyQ_three, ← Matrix.sub_mul,
              ← Matrix.mul_sub]
      _ = ((b : ℂ) - z) • (((uVec3 b s j)ᴴ * (blockShiftResolvent j q (b : ℂ))ᴴ) *
              (blockShift j q)ᴴ * (blockShiftResolvent j q (star z))ᴴ *
              sigmaMat a b s .three j) := by
            rw [hsub, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = (z - (b : ℂ)) • ((uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ *
              sigmaMat a b s .three j) := by
            rw [hu3b, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, smul_neg, ← neg_smul,
              neg_sub, show (uVec s j)ᴴ * (blockShift j q)ᴴ = (uVec1 s j)ᴴ by
                rw [uVec1_def, Matrix.conjTranspose_mul]]
  have hH1det : IsUnit (hankelMat a b s .one j).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp hH1.isUnit
  have hterm :
      (uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ * (hankelMat a b s .one j)⁻¹ *
          blockShiftResolvent j q (b : ℂ) * blockUnitVec j q *
          (polyQ a b s .three j (b : ℂ))ᴴ =
        (uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ * sigmaMat a b s .three j := by
    calc
      (uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ * (hankelMat a b s .one j)⁻¹ *
            blockShiftResolvent j q (b : ℂ) * blockUnitVec j q *
            (polyQ a b s .three j (b : ℂ))ᴴ
          = (uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ * (hankelMat a b s .one j)⁻¹ *
              (blockShiftResolvent j q (b : ℂ) * blockUnitVec j q *
                (polyQ a b s .three j (b : ℂ))ᴴ) := by simp only [Matrix.mul_assoc]
      _ = (uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ * sigmaMat a b s .three j := by
            rw [resolvent_at_b_mul_blockUnitVec_mul_conjTranspose_polyQ_three a b s hs hH3,
              ← Matrix.mul_assoc _ (hankelMat a b s .one j) (sigmaMat a b s .three j),
              Matrix.mul_assoc _ (hankelMat a b s .one j)⁻¹ (hankelMat a b s .one j),
              Matrix.nonsing_inv_mul _ hH1det, Matrix.mul_one]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hterm, ← hQdiff]
  abel

/-- Repaired :
`I - (z - b) u_{1,j}ᴴ R_j(\bar z)ᴴ H_{1,j}⁻¹ R_j(b) v_j = Q_{3,j}(\bar z)ᴴ (Q_{3,j}(b)ᴴ)⁻¹`. -/
theorem one_sub_smul_uVec1_resolvent_hankel_inv_at_b_eq_polyQ_three (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {j : ℕ}
    (hH1 : (hankelMat a b s .one j).PosDef)
    (hH3 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .three j'))
    (hQ3 : IsUnit (polyQ a b s .three j (b : ℂ))) (z : ℂ) :
    1 - (z - (b : ℂ)) • ((uVec1 s j)ᴴ * (blockShiftResolvent j q (star z))ᴴ *
        (hankelMat a b s .one j)⁻¹ * blockShiftResolvent j q (b : ℂ) * blockUnitVec j q) =
      (polyQ a b s .three j (star z))ᴴ * ((polyQ a b s .three j (b : ℂ))ᴴ)⁻¹ := by
  have hQ3hdet : IsUnit (polyQ a b s .three j (b : ℂ))ᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact (Matrix.isUnit_iff_isUnit_det _ |>.mp hQ3).star
  have h := congrArg (· * ((polyQ a b s .three j (b : ℂ))ᴴ)⁻¹)
    (one_sub_smul_uVec1_resolvent_hankel_inv_at_b_mul_polyQ_three a b s hs hH1 hH3 z)
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ3hdet, Matrix.mul_one] using h

private lemma isUnit_pair_of_mul_conjTranspose {A B : Matrix (Fin q) (Fin q) ℂ}
    (h : IsUnit (A * Bᴴ)) : IsUnit A ∧ IsUnit B := by
  have hdet : IsUnit (A.det * star B.det) := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul]
    exact Matrix.isUnit_iff_isUnit_det _ |>.mp h
  rw [IsUnit.mul_iff] at hdet
  exact ⟨(Matrix.isUnit_iff_isUnit_det A).mpr hdet.1,
    (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_star.mp hdet.2)⟩

private lemma isUnit_pair_polyP_one_polyQ_three_of_odd {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n j : ℕ}
    (hj : j ≤ n) (hOdd : IsHausdorffPosDefOdd a b s n) :
    IsUnit (polyP a b s .one j (b : ℂ)) ∧ IsUnit (polyQ a b s .three j (b : ℂ)) := by
  have hH1 := hankelMat_one_posDef_of_odd hj hOdd
  have hH3 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .three j') := fun j' hj' ↦
    (hankelMat_three_posDef_of_odd hab (by omega) hOdd).isUnit
  have hS1 := (hankelSchur_posDef_of_le hs le_rfl hH1).isUnit
  rw [hankelSchur_one_eq_polyP_one_mul_conjTranspose_polyQ_three a b s hs hH1 hH3] at hS1
  exact isUnit_pair_of_mul_conjTranspose hS1

private lemma isUnit_pair_polyP_one_polyQ_three_of_even {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n j : ℕ}
    (hj : j ≤ n) (hEven : IsHausdorffPosDefEven a b s n) :
    IsUnit (polyP a b s .one j (b : ℂ)) ∧ IsUnit (polyQ a b s .three j (b : ℂ)) := by
  have hH1 := hankelMat_one_posDef_of_even hab hj hEven
  have hH3 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .three j') := fun j' hj' ↦
    (hankelMat_three_posDef_of_even (by omega) hEven).isUnit
  have hS1 := (hankelSchur_posDef_of_le hs le_rfl hH1).isUnit
  rw [hankelSchur_one_eq_polyP_one_mul_conjTranspose_polyQ_three a b s hs hH1 hH3] at hS1
  exact isUnit_pair_of_mul_conjTranspose hS1

/-- Remark  (odd case): `P_{1,j}(b)` is invertible for all `j ≤ n`. -/
theorem isUnit_polyP_one_at_b_of_odd {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n j : ℕ}
    (hj : j ≤ n) (hOdd : IsHausdorffPosDefOdd a b s n) :
    IsUnit (polyP a b s .one j (b : ℂ)) :=
  (isUnit_pair_polyP_one_polyQ_three_of_odd hab hs hj hOdd).1

/-- Remark  (odd case): `Q_{3,j}(b)` is invertible for all `j ≤ n`. -/
theorem isUnit_polyQ_three_at_b_of_odd {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n j : ℕ}
    (hj : j ≤ n) (hOdd : IsHausdorffPosDefOdd a b s n) :
    IsUnit (polyQ a b s .three j (b : ℂ)) :=
  (isUnit_pair_polyP_one_polyQ_three_of_odd hab hs hj hOdd).2

/-- Remark  (even case): `P_{1,j}(b)` is invertible for all `j ≤ n`. -/
theorem isUnit_polyP_one_at_b_of_even {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n j : ℕ}
    (hj : j ≤ n) (hEven : IsHausdorffPosDefEven a b s n) :
    IsUnit (polyP a b s .one j (b : ℂ)) :=
  (isUnit_pair_polyP_one_polyQ_three_of_even hab hs hj hEven).1

/-- Remark  (even case): `Q_{3,j}(b)` is invertible for all `j ≤ n`. -/
theorem isUnit_polyQ_three_at_b_of_even {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n j : ℕ}
    (hj : j ≤ n) (hEven : IsHausdorffPosDefEven a b s n) :
    IsUnit (polyQ a b s .three j (b : ℂ)) :=
  (isUnit_pair_polyP_one_polyQ_three_of_even hab hs hj hEven).2

end Remark660AndPbQb

end Papers.arxiv_2210_00374
