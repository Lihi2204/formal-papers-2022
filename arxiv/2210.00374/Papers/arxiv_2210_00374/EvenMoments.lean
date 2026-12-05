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

public import Papers.arxiv_2210_00374.EvenResolvent

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Even-Moment Coupling Factor and Main Resolvent Relation

Formalization of the main resolvent relation and supporting lemmas in Section 4.1 ("Case of an
even number of moments") of `arXiv:2210.00374`:

- Coupling factor `d^{(2n+1)}` (`dEven`, ) and Lemma
  (–).
- Corollary  (repaired  and ).
- Block diagonal scaling matrix `\mathfrak D^{(2n+1)}` (`frakDEven`, ) and the
  main resolvent relation
  `U^{(2n+1)}(z) = \mathfrak J_q V^{(2n+1)}(z) \mathfrak J_q \mathfrak D^{(2n+1)}`
  (`resolventPointAEven_eq`, , ).

## Main declarations

- `Papers.arxiv_2210_00374.dEven`, `isUnit_dEven`,
  `conjTranspose_dEven`, `inv_conjTranspose_dEven`
- `Papers.arxiv_2210_00374.dEven_eq`, `inv_conjTranspose_dEven_eq`, `matMEven_eq`,
  `matMEven_mul_dEven_eq`, `matNEven_mul_inv_conjTranspose_dEven_eq_resolvent`,
  `matNEven_mul_inv_conjTranspose_dEven_eq`, `matNEven_eq`,
  `one_add_matMEven_mul_matNEven_mul_inv_conjTranspose_dEven_eq`
- `Papers.arxiv_2210_00374.rem00BB_one`, `rem00BB_two`,
  `rem00BB_two_of_even`
- `Papers.arxiv_2210_00374.frakDEven`
- `Papers.arxiv_2210_00374.resAlphaEven_eq`, `smul_resBetaEven_eq`, `resBetaEven_eq`,
  `resGammaEven_eq`, `resDeltaEven_eq`, `resolventPointAEven_eq`

## Source correspondence

- `TWO-submitted-2022-10-01.tex`:
  - Section 4.1 (lines 1753–2093): –.

## Formalization Notes

- In  (line 1878), the first term `P_{1,n+1}(a) Q_{1,n+1}^*(a)` should be
  `P_{1,n+1}(a) Q_{2,n}^*(a)` (`rem00BB_one`).
- In the proof of : line 1761 has `+ a T_{n+1}^* R_{n+1}^*(a)` and line 1764
  inserts a compensating minus sign when rewriting `v_{n+1}^* = v_n^* L_{2,n+1}^*`; lines 1782
  and 1787 omit `R_n(a) u_{4,n}` in `u_n` (`dEven_eq` proves the displayed formula );
  line 1847 writes `d^{(2n+2)}` for `d^{(2n+1)}`; and line 1860 omits a minus sign before
  `(I - b T^*)` which cancels against `u_{3,n}^* = -u_n^* (I - b T_n^*)`.
- In the proof of : line 2005 writes `- (z - a)(-b + z) Q_{2,n}^*(\bar z)` for
  `(z - a)(-b + z) P_{2,n}^*(\bar z)`; line 1927 writes `\widetilde\beta^{(2n+1)}(z)` for
  `\widetilde\beta_4^{(n)}(z)`; and line 2066 writes `-` for `+` on `\widetilde\beta_4^{(n)}`.
-/

@[expose] public section

open Complex Matrix
open scoped ComplexConjugate ComplexOrder

namespace Papers.arxiv_2210_00374

section PrivateHelpers

private lemma isUnit_det_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) : IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).mp hA

private lemma isUnit_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) : IsUnit Aᴴ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
  exact (isUnit_det_of_isUnit hA).star

private lemma isUnit_nonsing_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) : IsUnit A⁻¹ :=
  ⟨⟨A⁻¹, A, Matrix.nonsing_inv_mul _ (isUnit_det_of_isUnit hA),
    Matrix.mul_nonsing_inv _ (isUnit_det_of_isUnit hA)⟩, rfl⟩

private lemma conjTranspose_blockShiftResolvent_at_real (j q : ℕ) (t : ℝ) :
    (1 - (t : ℂ) • (blockShift j q)ᴴ) * (blockShiftResolvent j q (t : ℂ))ᴴ = 1 := by
  simpa [RCLike.star_def, Complex.conj_ofReal] using
    one_sub_smul_conjTranspose_blockShift_mul_resolvent j q (t : ℂ)

private lemma blockUnitVec_succ_eq_blockShiftL2_mul (j q : ℕ) :
    (blockUnitVec (j + 1) q)ᴴ = (blockUnitVec j q)ᴴ * (blockShiftL2 (j + 1) q)ᴴ := by
  have h := congrArg Matrix.conjTranspose (blockShiftL2_mul_blockUnitVec j q)
  rw [Matrix.conjTranspose_mul] at h
  exact h.symm

private lemma conjTranspose_blockShiftL2_mul_conjTranspose_blockShift (j q : ℕ) :
    (blockShiftL2 (j + 1) q)ᴴ * (blockShift (j + 1) q)ᴴ = (blockShiftL1 (j + 1) q)ᴴ := by
  have h := congrArg Matrix.conjTranspose (blockShift_mul_blockShiftL2 (j + 1) q)
  rwa [Matrix.conjTranspose_mul] at h

end PrivateHelpers

section Lemma001AndDEven

variable {q : ℕ}

/-- Normalization factor `d^{(2n+1)} = P_{1,n+1}^*(0) P_{1,n+1}^{*-1}(a)`. -/
noncomputable def dEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    Matrix (Fin q) (Fin q) ℂ :=
  (polyP a b s .one (n + 1) 0)ᴴ * ((polyP a b s .one (n + 1) (a : ℂ))ᴴ)⁻¹

/-- Definitional expansion of `dEven`. -/
theorem dEven_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    dEven a b s n = (polyP a b s .one (n + 1) 0)ᴴ * ((polyP a b s .one (n + 1) (a : ℂ))ᴴ)⁻¹ :=
  rfl

/-- Invertibility of `d^{(2n+1)}` under `IsHausdorffPosDefEven` and
`IsEvenResolventInvertible`. -/
theorem isUnit_dEven {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hEven : IsHausdorffPosDefEven a b s n)
    (hHt : IsEvenResolventInvertible a b s n) :
    IsUnit (dEven a b s n) := by
  have hP0 := isUnit_polyP_one_at_zero_of_even hab hs hEven hHt
  have hPa := isUnit_polyP_one_at_a_of_even hab hs le_rfl hEven
  rw [dEven_def]
  exact (isUnit_conjTranspose hP0).mul (isUnit_nonsing_inv_of_isUnit (isUnit_conjTranspose hPa))

/-- Adjoint formula `(d^{(2n+1)})^* = P_{1,n+1}^{-1}(a) P_{1,n+1}(0)`. -/
theorem conjTranspose_dEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    (dEven a b s n)ᴴ = (polyP a b s .one (n + 1) (a : ℂ))⁻¹ * polyP a b s .one (n + 1) 0 := by
  rw [dEven_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- Inverse-adjoint formula `(d^{(2n+1)*})^{-1} = P_{1,n+1}^{-1}(0) P_{1,n+1}(a)`. -/
theorem inv_conjTranspose_dEven {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hEven : IsHausdorffPosDefEven a b s n)
    (hHt : IsEvenResolventInvertible a b s n) :
    ((dEven a b s n)ᴴ)⁻¹ =
      (polyP a b s .one (n + 1) 0)⁻¹ * polyP a b s .one (n + 1) (a : ℂ) := by
  have hP0det := isUnit_det_of_isUnit (isUnit_polyP_one_at_zero_of_even hab hs hEven hHt)
  have hPadet := isUnit_det_of_isUnit (isUnit_polyP_one_at_a_of_even hab hs le_rfl hEven)
  rw [conjTranspose_dEven]
  apply Matrix.inv_eq_right_inv
  calc
    ((polyP a b s .one (n + 1) (a : ℂ))⁻¹ * polyP a b s .one (n + 1) 0) *
          ((polyP a b s .one (n + 1) 0)⁻¹ * polyP a b s .one (n + 1) (a : ℂ))
        = (polyP a b s .one (n + 1) (a : ℂ))⁻¹ *
            (polyP a b s .one (n + 1) 0 * (polyP a b s .one (n + 1) 0)⁻¹) *
            polyP a b s .one (n + 1) (a : ℂ) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hP0det, Matrix.mul_one,
            Matrix.nonsing_inv_mul _ hPadet]

/-- Difference identity  (adjoint form):
`P_{1,n+1}^*(0) - P_{1,n+1}^*(a) = -a v_n^* R_n^*(a) L_{1,n+1}^* \Sigma_{1,n+1}`. -/
theorem conjTranspose_polyP_one_succ_zero_sub_at_a (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    (polyP a b s .one (n + 1) 0)ᴴ - (polyP a b s .one (n + 1) (a : ℂ))ᴴ =
      -((a : ℂ) • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (a : ℂ))ᴴ *
        (blockShiftL1 (n + 1) q)ᴴ * sigmaMat a b s .one (n + 1))) := by
  have hR := conjTranspose_blockShiftResolvent_at_real (n + 1) q a
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul] at hR
  have h1sub :
      1 - (blockShiftResolvent (n + 1) q (a : ℂ))ᴴ =
        -((a : ℂ) • ((blockShift (n + 1) q)ᴴ * (blockShiftResolvent (n + 1) q (a : ℂ))ᴴ)) := by
    rw [← sub_eq_zero]
    have hre :
        (1 - (blockShiftResolvent (n + 1) q (a : ℂ))ᴴ) -
            (-((a : ℂ) • ((blockShift (n + 1) q)ᴴ *
              (blockShiftResolvent (n + 1) q (a : ℂ))ᴴ))) =
          -( (blockShiftResolvent (n + 1) q (a : ℂ))ᴴ -
              (a : ℂ) • ((blockShift (n + 1) q)ᴴ *
                (blockShiftResolvent (n + 1) q (a : ℂ))ᴴ) - 1 ) := by abel
    rw [hre, hR, sub_self, neg_zero]
  calc
    (polyP a b s .one (n + 1) 0)ᴴ - (polyP a b s .one (n + 1) (a : ℂ))ᴴ
        = (blockUnitVec (n + 1) q)ᴴ * (1 - (blockShiftResolvent (n + 1) q (a : ℂ))ᴴ) *
            sigmaMat a b s .one (n + 1) := by
          rw [conjTranspose_polyP_eval_zero, conjTranspose_polyP, Matrix.mul_sub,
            Matrix.mul_one, Matrix.sub_mul]
    _ = -((a : ℂ) • ((blockUnitVec (n + 1) q)ᴴ * (blockShift (n + 1) q)ᴴ *
            (blockShiftResolvent (n + 1) q (a : ℂ))ᴴ * sigmaMat a b s .one (n + 1))) := by
          rw [h1sub, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
    _ = -((a : ℂ) • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (a : ℂ))ᴴ *
            (blockShiftL1 (n + 1) q)ᴴ * sigmaMat a b s .one (n + 1))) := by
          rw [blockUnitVec_succ_eq_blockShiftL2_mul,
            Matrix.mul_assoc (blockUnitVec n q)ᴴ (blockShiftL2 (n + 1) q)ᴴ,
            conjTranspose_blockShiftL2_mul_conjTranspose_blockShift,
            Matrix.mul_assoc ((blockUnitVec n q)ᴴ),
            conjTranspose_blockShiftL1_mul_conjTranspose_blockShiftResolvent]
          simp only [Matrix.mul_assoc]

/-- Difference identity :
`P_{1,n+1}(0) - P_{1,n+1}(a) = -a \Sigma_{1,n+1}^* L_{1,n+1} R_n(a) v_n`. -/
theorem polyP_one_succ_zero_sub_at_a (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    polyP a b s .one (n + 1) 0 - polyP a b s .one (n + 1) (a : ℂ) =
      -((a : ℂ) • ((sigmaMat a b s .one (n + 1))ᴴ * blockShiftL1 (n + 1) q *
        blockShiftResolvent n q (a : ℂ) * blockUnitVec n q)) := by
  have h := congrArg Matrix.conjTranspose (conjTranspose_polyP_one_succ_zero_sub_at_a a b s n)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul,
    RCLike.star_def, conj_ofReal] at h
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    using h

/-- Truncation identity :
`\Sigma_{1,n+1}^* L_{1,n+1} = P_{1,n+1}(0) u_n^* \widetilde H_{1,n}^{-1}`. -/
theorem conjTranspose_sigmaMat_one_succ_mul_blockShiftL1 (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH1 : IsUnit (hankelMat a b s .one n)) (hHt : IsUnit (shiftedHankelMat a b s .one n)) :
    (sigmaMat a b s .one (n + 1))ᴴ * blockShiftL1 (n + 1) q =
      polyP a b s .one (n + 1) 0 * (uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ := by
  have hV4 := congrArg Matrix.conjTranspose
    (uVec_mul_conjTranspose_blockUnitVec_sub_shiftedHankelMat_mul_conjTranspose_blockShiftL1
      a b s n)
  rw [Matrix.conjTranspose_zero, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, (isHermitian_shiftedHankelMat a b s hs .one n).eq,
    (isHermitian_hankelMat a b s hs .one (n + 1)).eq] at hV4
  have hL1H :
      blockShiftL1 (n + 1) q * shiftedHankelMat a b s .one n =
        blockUnitVec (n + 1) q * (uVec s n)ᴴ +
          hankelMat a b s .one (n + 1) * blockShiftL2 (n + 1) q := by
    rw [← sub_eq_zero]
    have hre :
        blockShiftL1 (n + 1) q * shiftedHankelMat a b s .one n -
            (blockUnitVec (n + 1) q * (uVec s n)ᴴ +
              hankelMat a b s .one (n + 1) * blockShiftL2 (n + 1) q) =
          -(blockUnitVec (n + 1) q * (uVec s n)ᴴ -
            blockShiftL1 (n + 1) q * shiftedHankelMat a b s .one n +
            hankelMat a b s .one (n + 1) * blockShiftL2 (n + 1) q) := by abel
    rw [hre, hV4, neg_zero]
  have hnull :
      (sigmaMat a b s .one (n + 1))ᴴ * hankelMat a b s .one (n + 1) *
        blockShiftL2 (n + 1) q = 0 := by
    have h := congrArg Matrix.conjTranspose
      (conjTranspose_blockShiftL2_mul_hankelMat_mul_sigmaMat_of_isUnit a b s hH1)
    rw [Matrix.conjTranspose_zero, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (isHermitian_hankelMat a b s hs .one (n + 1)).eq] at h
    simpa only [Matrix.mul_assoc] using h
  have hHtdet := isUnit_det_of_isUnit hHt
  calc
    (sigmaMat a b s .one (n + 1))ᴴ * blockShiftL1 (n + 1) q
        = (sigmaMat a b s .one (n + 1))ᴴ *
            (blockShiftL1 (n + 1) q * shiftedHankelMat a b s .one n) *
            (shiftedHankelMat a b s .one n)⁻¹ := by
          simp only [Matrix.mul_assoc]
          rw [Matrix.mul_nonsing_inv _ hHtdet, Matrix.mul_one]
    _ = (sigmaMat a b s .one (n + 1))ᴴ *
            (blockUnitVec (n + 1) q * (uVec s n)ᴴ +
              hankelMat a b s .one (n + 1) * blockShiftL2 (n + 1) q) *
            (shiftedHankelMat a b s .one n)⁻¹ := by rw [hL1H]
    _ = polyP a b s .one (n + 1) 0 * (uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ := by
          rw [Matrix.mul_add, Matrix.add_mul,
            ← Matrix.mul_assoc (sigmaMat a b s .one (n + 1))ᴴ (hankelMat a b s .one (n + 1)),
            hnull, Matrix.zero_mul, add_zero,
            ← Matrix.mul_assoc (sigmaMat a b s .one (n + 1))ᴴ (blockUnitVec (n + 1) q),
            ← polyP_eval_zero]

/-- Adjoint of :
`L_{1,n+1}^* \Sigma_{1,n+1} = \widetilde H_{1,n}^{-1} u_n P_{1,n+1}^*(0)`. -/
theorem conjTranspose_blockShiftL1_mul_sigmaMat_one_succ (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH1 : IsUnit (hankelMat a b s .one n)) (hHt : IsUnit (shiftedHankelMat a b s .one n)) :
    (blockShiftL1 (n + 1) q)ᴴ * sigmaMat a b s .one (n + 1) =
      (shiftedHankelMat a b s .one n)⁻¹ * uVec s n * (polyP a b s .one (n + 1) 0)ᴴ := by
  have h := congrArg Matrix.conjTranspose
    (conjTranspose_sigmaMat_one_succ_mul_blockShiftL1 a b s hs hH1 hHt)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_nonsing_inv, (isHermitian_shiftedHankelMat a b s hs .one n).eq] at h
  simpa only [Matrix.mul_assoc] using h

/-- Lemma , identity :
`d^{(2n+1)} = I - a v_n^* H_{4,n}^{-1} R_n(a) u_{4,n}`. -/
theorem dEven_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hEven : IsHausdorffPosDefEven a b s n) :
    dEven a b s n =
      1 - (a : ℂ) • ((blockUnitVec n q)ᴴ * (hankelMat a b s .four n)⁻¹ *
        blockShiftResolvent n q (a : ℂ) * uVec4 a s n) := by
  have hH1 := (hankelMat_one_posDef_of_even hab le_rfl hEven).isUnit
  have hH4 := hankelMat_four_posDef_of_even le_rfl hEven
  have hH4det := isUnit_det_of_isUnit hH4.isUnit
  have h502 := neg_hankel_four_resolvent_blockShiftL1_add_resolvent_uVec4_mul_sigmaMat_one
    a b s hH1
  rw [Matrix.add_mul, Matrix.neg_mul] at h502
  have h502eq :
      hankelMat a b s .four n * (blockShiftResolvent n q (a : ℂ))ᴴ *
          (blockShiftL1 (n + 1) q)ᴴ * sigmaMat a b s .one (n + 1) =
        blockShiftResolvent n q (a : ℂ) * uVec4 a s n *
          ((blockUnitVec (n + 1) q)ᴴ * (blockShiftResolvent (n + 1) q (a : ℂ))ᴴ *
            sigmaMat a b s .one (n + 1)) := by
    have hre := eq_neg_of_add_eq_zero_left h502
    have hre' := congrArg Neg.neg hre
    rw [neg_neg, neg_neg] at hre'
    simpa only [Matrix.mul_assoc] using hre'
  have hR1 :
      (blockShiftResolvent n q (a : ℂ))ᴴ * (blockShiftL1 (n + 1) q)ᴴ *
          sigmaMat a b s .one (n + 1) =
        (hankelMat a b s .four n)⁻¹ * blockShiftResolvent n q (a : ℂ) * uVec4 a s n *
          (polyP a b s .one (n + 1) (a : ℂ))ᴴ := by
    have hmul := congrArg ((hankelMat a b s .four n)⁻¹ * ·) h502eq
    rw [← conjTranspose_polyP] at hmul
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hH4det, Matrix.one_mul] using hmul
  have hdiff := conjTranspose_polyP_one_succ_zero_sub_at_a a b s n
  rw [Matrix.mul_assoc (blockUnitVec n q)ᴴ, Matrix.mul_assoc (blockUnitVec n q)ᴴ, hR1] at hdiff
  have hPa := isUnit_conjTranspose (isUnit_polyP_one_at_a_of_even hab hs le_rfl hEven)
  have hPadet := isUnit_det_of_isUnit hPa
  have hmul := congrArg (· * ((polyP a b s .one (n + 1) (a : ℂ))ᴴ)⁻¹) hdiff
  rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ hPadet, Matrix.neg_mul, Matrix.smul_mul] at hmul
  have hlast :
      ((blockUnitVec n q)ᴴ *
          ((hankelMat a b s .four n)⁻¹ * blockShiftResolvent n q (a : ℂ) * uVec4 a s n *
            (polyP a b s .one (n + 1) (a : ℂ))ᴴ)) *
          ((polyP a b s .one (n + 1) (a : ℂ))ᴴ)⁻¹ =
        (blockUnitVec n q)ᴴ * (hankelMat a b s .four n)⁻¹ *
          blockShiftResolvent n q (a : ℂ) * uVec4 a s n := by
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPadet, Matrix.mul_one]
  rw [hlast, ← dEven_def] at hmul
  exact sub_eq_iff_eq_add'.mp hmul |>.trans (by abel)

/-- Lemma , identity :
`(d^{(2n+1)*})^{-1} = I + a u_n^* \widetilde H_{1,n}^{-1} R_n(a) v_n`. -/
theorem inv_conjTranspose_dEven_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hEven : IsHausdorffPosDefEven a b s n)
    (hHt : IsEvenResolventInvertible a b s n) :
    ((dEven a b s n)ᴴ)⁻¹ =
      1 + (a : ℂ) • ((uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ *
        blockShiftResolvent n q (a : ℂ) * blockUnitVec n q) := by
  have hH1 := (hankelMat_one_posDef_of_even hab le_rfl hEven).isUnit
  have hHtn := isUnit_shiftedHankelMat_one_of_even_invertible hHt
  have hP0 := isUnit_polyP_one_at_zero_of_even hab hs hEven hHt
  have hP0det := isUnit_det_of_isUnit hP0
  have hdiff := polyP_one_succ_zero_sub_at_a a b s n
  rw [conjTranspose_sigmaMat_one_succ_mul_blockShiftL1 a b s hs hH1 hHtn] at hdiff
  have hmul := congrArg ((polyP a b s .one (n + 1) 0)⁻¹ * ·) hdiff
  rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hP0det, Matrix.mul_neg, Matrix.mul_smul] at hmul
  have hterm :
      (polyP a b s .one (n + 1) 0)⁻¹ *
          (polyP a b s .one (n + 1) 0 * (uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ *
            blockShiftResolvent n q (a : ℂ) * blockUnitVec n q) =
        (uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ *
          blockShiftResolvent n q (a : ℂ) * blockUnitVec n q := by
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP0det, Matrix.one_mul]
  rw [hterm, ← inv_conjTranspose_dEven hab hs hEven hHt] at hmul
  ext x y
  have hxy := congrFun (congrFun hmul x) y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul] at hxy ⊢
  linear_combination -hxy

/-- Lemma , identity :
`M^{(2n+1)} = a Q_{1,n+1}^*(0) P_{1,n+1}^{*-1}(0)`. -/
theorem matMEven_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hEven : IsHausdorffPosDefEven a b s n)
    (hHt : IsEvenResolventInvertible a b s n) :
    matMEven a b s n =
      (a : ℂ) • ((polyQ a b s .one (n + 1) 0)ᴴ * ((polyP a b s .one (n + 1) 0)ᴴ)⁻¹) := by
  have hH1 := (hankelMat_one_posDef_of_even hab le_rfl hEven).isUnit
  have hHtn := isUnit_shiftedHankelMat_one_of_even_invertible hHt
  have hP0h := isUnit_conjTranspose (isUnit_polyP_one_at_zero_of_even hab hs hEven hHt)
  have hP0hdet := isUnit_det_of_isUnit hP0h
  have hu1 : (uVec1 s (n + 1))ᴴ = (uVec s n)ᴴ * (blockShiftL1 (n + 1) q)ᴴ := by
    rw [uVec1_eq_blockShiftL1_mul, Matrix.conjTranspose_mul]
  have hQ :
      (polyQ a b s .one (n + 1) 0)ᴴ =
        -((uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ * uVec s n *
          (polyP a b s .one (n + 1) 0)ᴴ) := by
    rw [conjTranspose_polyQ_one, blockShiftResolvent_zero, Matrix.conjTranspose_one,
      Matrix.mul_one, hu1, Matrix.mul_assoc (uVec s n)ᴴ,
      conjTranspose_blockShiftL1_mul_sigmaMat_one_succ a b s hs hH1 hHtn]
    simp only [Matrix.mul_assoc]
  rw [hQ, Matrix.neg_mul, smul_neg, Matrix.mul_assoc _ (polyP a b s .one (n + 1) 0)ᴴ,
    Matrix.mul_nonsing_inv _ hP0hdet, Matrix.mul_one, matMEven_def]

/-- Lemma , identity :
`M^{(2n+1)} d^{(2n+1)} = a Q_{1,n+1}^*(0) P_{1,n+1}^{*-1}(a)`. -/
theorem matMEven_mul_dEven_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hEven : IsHausdorffPosDefEven a b s n)
    (hHt : IsEvenResolventInvertible a b s n) :
    matMEven a b s n * dEven a b s n =
      (a : ℂ) • ((polyQ a b s .one (n + 1) 0)ᴴ * ((polyP a b s .one (n + 1) (a : ℂ))ᴴ)⁻¹) := by
  have hP0h := isUnit_conjTranspose (isUnit_polyP_one_at_zero_of_even hab hs hEven hHt)
  have hP0hdet := isUnit_det_of_isUnit hP0h
  rw [matMEven_eq hab hs hEven hHt, dEven_def, Matrix.smul_mul,
    Matrix.mul_assoc (polyQ a b s .one (n + 1) 0)ᴴ,
    ← Matrix.mul_assoc ((polyP a b s .one (n + 1) 0)ᴴ)⁻¹ (polyP a b s .one (n + 1) 0)ᴴ,
    Matrix.nonsing_inv_mul _ hP0hdet, Matrix.one_mul]

/-- Lemma , identity :
`N^{(2n+1)} (d^{(2n+1)*})^{-1} = -b v_n^* H_{3,n}^{-1} R_n(a) v_n`. -/
theorem matNEven_mul_inv_conjTranspose_dEven_eq_resolvent {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hEven : IsHausdorffPosDefEven a b s n) (hHt : IsEvenResolventInvertible a b s n) :
    matNEven a b s n * ((dEven a b s n)ᴴ)⁻¹ =
      -(b : ℂ) • ((blockUnitVec n q)ᴴ * (hankelMat a b s .three n)⁻¹ *
        blockShiftResolvent n q (a : ℂ) * blockUnitVec n q) := by
  have hH3 := (hankelMat_three_posDef_of_even le_rfl hEven).isUnit
  have hH4 := (hankelMat_four_posDef_of_even le_rfl hEven).isUnit
  have hHtn := isUnit_shiftedHankelMat_one_of_even_invertible hHt
  have hH4det := isUnit_det_of_isUnit hH4
  have hHtdet := isUnit_det_of_isUnit hHtn
  have hV670 := congrArg Matrix.conjTranspose
    (smul_uVec_mul_conjTranspose_blockUnitVec_add_shiftedHankelMat_sub_hankelMat_four a b s n)
  rw [Matrix.conjTranspose_zero, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal,
    Matrix.conjTranspose_conjTranspose, (isHermitian_shiftedHankelMat a b s hs .one n).eq,
    (isHermitian_hankelMat a b s hs .four n).eq] at hV670
  have hH4eq :
      (1 - (a : ℂ) • blockShift n q) * shiftedHankelMat a b s .one n +
          (a : ℂ) • (blockUnitVec n q * (uVec s n)ᴴ) =
        hankelMat a b s .four n := by
    rw [← sub_eq_zero]
    have hre :
        (1 - (a : ℂ) • blockShift n q) * shiftedHankelMat a b s .one n +
            (a : ℂ) • (blockUnitVec n q * (uVec s n)ᴴ) - hankelMat a b s .four n =
          (a : ℂ) • (blockUnitVec n q * (uVec s n)ᴴ) +
            (1 - (a : ℂ) • blockShift n q) * shiftedHankelMat a b s .one n -
            hankelMat a b s .four n := by abel
    rw [hre, hV670]
  have hmid :
      (1 + (a : ℂ) • (blockUnitVec n q * (uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ *
          blockShiftResolvent n q (a : ℂ))) * blockUnitVec n q =
        hankelMat a b s .four n * (shiftedHankelMat a b s .one n)⁻¹ *
          blockShiftResolvent n q (a : ℂ) * blockUnitVec n q := by
    have hR :
        (1 - (a : ℂ) • blockShift n q) * shiftedHankelMat a b s .one n *
            ((shiftedHankelMat a b s .one n)⁻¹ * blockShiftResolvent n q (a : ℂ)) =
          1 := by
      rw [Matrix.mul_assoc (1 - (a : ℂ) • blockShift n q),
        ← Matrix.mul_assoc (shiftedHankelMat a b s .one n),
        Matrix.mul_nonsing_inv _ hHtdet, Matrix.one_mul,
        one_sub_smul_blockShift_mul_resolvent]
    calc
      (1 + (a : ℂ) • (blockUnitVec n q * (uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ *
            blockShiftResolvent n q (a : ℂ))) * blockUnitVec n q
          = ((1 - (a : ℂ) • blockShift n q) * shiftedHankelMat a b s .one n +
                (a : ℂ) • (blockUnitVec n q * (uVec s n)ᴴ)) *
              ((shiftedHankelMat a b s .one n)⁻¹ * blockShiftResolvent n q (a : ℂ)) *
              blockUnitVec n q := by
            rw [Matrix.add_mul (1 : _), Matrix.one_mul, Matrix.smul_mul]
            conv_rhs =>
              rw [Matrix.add_mul, Matrix.add_mul, hR, Matrix.one_mul, Matrix.smul_mul,
                Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
      _ = hankelMat a b s .four n * (shiftedHankelMat a b s .one n)⁻¹ *
            blockShiftResolvent n q (a : ℂ) * blockUnitVec n q := by
            rw [hH4eq]
            simp only [Matrix.mul_assoc]
  have hmatN :
      matNEven a b s n =
        -(b : ℂ) • ((blockUnitVec n q)ᴴ * (hankelMat a b s .three n)⁻¹ *
          shiftedHankelMat a b s .one n * (hankelMat a b s .four n)⁻¹ * blockUnitVec n q) := by
    rw [matNEven_def, neg_smul]
    congr 2
    rw [Matrix.mul_assoc ((blockUnitVec n q)ᴴ), Matrix.mul_assoc ((blockUnitVec n q)ᴴ),
      inv_hankelMat_four_mul_shiftedHankelMat_mul_inv_hankelMat_three a b s n hH3 hH4]
    simp only [Matrix.mul_assoc]
  rw [hmatN, inv_conjTranspose_dEven_eq hab hs hEven hHt, Matrix.smul_mul]
  congr 1
  calc
    (blockUnitVec n q)ᴴ * (hankelMat a b s .three n)⁻¹ * shiftedHankelMat a b s .one n *
          (hankelMat a b s .four n)⁻¹ * blockUnitVec n q *
          (1 + (a : ℂ) • ((uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ *
            blockShiftResolvent n q (a : ℂ) * blockUnitVec n q))
        = (blockUnitVec n q)ᴴ * (hankelMat a b s .three n)⁻¹ * shiftedHankelMat a b s .one n *
            (hankelMat a b s .four n)⁻¹ *
            ((1 + (a : ℂ) • (blockUnitVec n q * (uVec s n)ᴴ *
              (shiftedHankelMat a b s .one n)⁻¹ * blockShiftResolvent n q (a : ℂ))) *
              blockUnitVec n q) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (blockUnitVec n q)ᴴ * (hankelMat a b s .three n)⁻¹ *
            (shiftedHankelMat a b s .one n * ((hankelMat a b s .four n)⁻¹ *
              hankelMat a b s .four n) * (shiftedHankelMat a b s .one n)⁻¹) *
            blockShiftResolvent n q (a : ℂ) * blockUnitVec n q := by
          rw [hmid]
          simp only [Matrix.mul_assoc]
    _ = (blockUnitVec n q)ᴴ * (hankelMat a b s .three n)⁻¹ *
          blockShiftResolvent n q (a : ℂ) * blockUnitVec n q := by
          rw [Matrix.nonsing_inv_mul _ hH4det, Matrix.mul_one, Matrix.mul_nonsing_inv _ hHtdet,
            Matrix.mul_one]

/-- Lemma , identity :
`N^{(2n+1)} (d^{(2n+1)*})^{-1} = -b P_{2,n}^*(0) Q_{2,n}^{*-1}(a)`. -/
theorem matNEven_mul_inv_conjTranspose_dEven_eq {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hEven : IsHausdorffPosDefEven a b s n) (hHt : IsEvenResolventInvertible a b s n) :
    matNEven a b s n * ((dEven a b s n)ᴴ)⁻¹ =
      -(b : ℂ) • ((polyP a b s .two n 0)ᴴ * ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹) := by
  have hH3 := hankelMat_three_posDef_of_even le_rfl hEven
  have hH2 : ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .two n') := fun n' hn ↦
    (hankelMat_two_posDef_of_even hab (by omega) hEven).isUnit
  have hQ2 := isUnit_polyQ_two_at_a_of_even hab hs le_rfl hEven
  rw [matNEven_mul_inv_conjTranspose_dEven_eq_resolvent hab hs hEven hHt,
    conjTranspose_blockUnitVec_hankel_three_inv_resolvent_eq_polyP_two a b s hs hH3 hH2 hQ2]

/-- Lemma , identity :
`N^{(2n+1)} = -b P_{2,n}^*(0) Q_{2,n}^{*-1}(a) P_{1,n+1}^{-1}(a) P_{1,n+1}(0)`. -/
theorem matNEven_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hEven : IsHausdorffPosDefEven a b s n)
    (hHt : IsEvenResolventInvertible a b s n) :
    matNEven a b s n =
      -(b : ℂ) • ((polyP a b s .two n 0)ᴴ * ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹ *
        (polyP a b s .one (n + 1) (a : ℂ))⁻¹ * polyP a b s .one (n + 1) 0) := by
  have hd := isUnit_conjTranspose (isUnit_dEven hab hs hEven hHt)
  have hddet := isUnit_det_of_isUnit hd
  have hmul := congrArg (· * (dEven a b s n)ᴴ)
    (matNEven_mul_inv_conjTranspose_dEven_eq hab hs hEven hHt)
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hddet, Matrix.mul_one, conjTranspose_dEven,
    Matrix.smul_mul] at hmul
  simpa only [Matrix.mul_assoc] using hmul

/-- Lemma , identity :
`(I + M^{(2n+1)} N^{(2n+1)}) (d^{(2n+1)*})^{-1} = Q_{2,n}^*(0) Q_{2,n}^{*-1}(a)`. -/
theorem one_add_matMEven_mul_matNEven_mul_inv_conjTranspose_dEven_eq {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hEven : IsHausdorffPosDefEven a b s n) (hHt : IsEvenResolventInvertible a b s n) :
    (1 + matMEven a b s n * matNEven a b s n) * ((dEven a b s n)ᴴ)⁻¹ =
      (polyQ a b s .two n 0)ᴴ * ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹ := by
  have hH3 := hankelMat_three_posDef_of_even le_rfl hEven
  have hH3det := isUnit_det_of_isUnit hH3.isUnit
  have hHtn := isUnit_shiftedHankelMat_one_of_even_invertible hHt
  have hHtdet := isUnit_det_of_isUnit hHtn
  have hH2 : ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .two n') := fun n' hn ↦
    (hankelMat_two_posDef_of_even hab (by omega) hEven).isUnit
  have hQ2 := isUnit_polyQ_two_at_a_of_even hab hs le_rfl hEven
  have hV672 :=
    smul_uVec_mul_conjTranspose_blockUnitVec_add_shiftedHankelMat_add_hankelMat_three a b s n
  have hH3u :
      hankelMat a b s .three n + (b : ℂ) • (uVec s n * (blockUnitVec n q)ᴴ) =
        -(shiftedHankelMat a b s .one n * (1 - (b : ℂ) • (blockShift n q)ᴴ)) := by
    rw [← sub_eq_zero]
    have hre :
        hankelMat a b s .three n + (b : ℂ) • (uVec s n * (blockUnitVec n q)ᴴ) -
            (-(shiftedHankelMat a b s .one n * (1 - (b : ℂ) • (blockShift n q)ᴴ))) =
          (b : ℂ) • (uVec s n * (blockUnitVec n q)ᴴ) +
            shiftedHankelMat a b s .one n * (1 - (b : ℂ) • (blockShift n q)ᴴ) +
            hankelMat a b s .three n := by abel
    rw [hre, hV672]
  have hu3star : (uVec3 b s n)ᴴ = -((uVec s n)ᴴ * (1 - (b : ℂ) • (blockShift n q)ᴴ)) := by
    rw [uVec3_def, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal]
  have hprod :
      matMEven a b s n * (matNEven a b s n * ((dEven a b s n)ᴴ)⁻¹) =
        (a : ℂ) • ((uVec3 b s n)ᴴ * (hankelMat a b s .three n)⁻¹ *
            blockShiftResolvent n q (a : ℂ) * blockUnitVec n q -
          (uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ *
            blockShiftResolvent n q (a : ℂ) * blockUnitVec n q) := by
    rw [matMEven_def, matNEven_mul_inv_conjTranspose_dEven_eq_resolvent hab hs hEven hHt,
      Matrix.neg_mul, Matrix.mul_smul, neg_smul, neg_neg, Matrix.smul_mul, smul_smul,
      mul_comm (b : ℂ) (a : ℂ), ← smul_smul]
    congr 1
    calc
      (b : ℂ) • ((uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ * uVec s n *
            ((blockUnitVec n q)ᴴ * (hankelMat a b s .three n)⁻¹ *
              blockShiftResolvent n q (a : ℂ) * blockUnitVec n q))
          = (uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ *
              ((b : ℂ) • (uVec s n * (blockUnitVec n q)ᴴ)) *
              (hankelMat a b s .three n)⁻¹ * blockShiftResolvent n q (a : ℂ) *
              blockUnitVec n q := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
      _ = (uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ *
              (hankelMat a b s .three n + (b : ℂ) • (uVec s n * (blockUnitVec n q)ᴴ) -
                hankelMat a b s .three n) *
              (hankelMat a b s .three n)⁻¹ * blockShiftResolvent n q (a : ℂ) *
              blockUnitVec n q := by
            simp only [add_sub_cancel_left]
      _ = (uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ *
              (-(shiftedHankelMat a b s .one n * (1 - (b : ℂ) • (blockShift n q)ᴴ)) -
                hankelMat a b s .three n) *
              (hankelMat a b s .three n)⁻¹ * blockShiftResolvent n q (a : ℂ) *
              blockUnitVec n q := by rw [hH3u]
      _ = (uVec3 b s n)ᴴ * (hankelMat a b s .three n)⁻¹ *
              blockShiftResolvent n q (a : ℂ) * blockUnitVec n q -
            (uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ *
              blockShiftResolvent n q (a : ℂ) * blockUnitVec n q := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul,
              Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul,
              Matrix.mul_assoc (uVec s n)ᴴ (shiftedHankelMat a b s .one n)⁻¹
                (shiftedHankelMat a b s .one n * _),
              ← Matrix.mul_assoc (shiftedHankelMat a b s .one n)⁻¹
                (shiftedHankelMat a b s .one n),
              Matrix.nonsing_inv_mul _ hHtdet, Matrix.one_mul,
              Matrix.mul_assoc _ (hankelMat a b s .three n) (hankelMat a b s .three n)⁻¹,
              Matrix.mul_nonsing_inv _ hH3det, Matrix.mul_one, hu3star]
            simp only [Matrix.neg_mul]
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (matMEven a b s n), hprod,
    inv_conjTranspose_dEven_eq hab hs hEven hHt, smul_sub,
    ← one_add_smul_uVec3_hankel_inv_resolvent_eq_polyQ_two a b s hs hH3 hH2 hQ2]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end Lemma001AndDEven

section CorollaryRem00BB

variable {q : ℕ}

private lemma polyQ_one_succ_zero_mul_conjTranspose_polyP_one_succ_zero (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH1 : IsUnit (hankelMat a b s .one n)) :
    polyQ a b s .one (n + 1) 0 * (polyP a b s .one (n + 1) 0)ᴴ =
      polyP a b s .one (n + 1) 0 * (polyQ a b s .one (n + 1) 0)ᴴ := by
  have h78 := hankelMat_mul_conjTranspose_blockShift_sub a b s hs .one (n + 1)
  rw [uVecR_one] at h78
  have hT1 :
      blockShift (n + 1) q * (hankelMat a b s .one (n + 1) * sigmaMat a b s .one (n + 1)) = 0 :=
    blockShift_mul_hankelMat_mul_sigmaMat_of_isUnit a b s (n + 1) (fun n' hn' ↦ by
      obtain rfl : n' = n := Nat.succ.inj hn'.symm
      exact hH1)
  have hT1adj :
      (sigmaMat a b s .one (n + 1))ᴴ * hankelMat a b s .one (n + 1) *
          (blockShift (n + 1) q)ᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose hT1
    rw [Matrix.conjTranspose_zero, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (isHermitian_hankelMat a b s hs .one (n + 1)).eq] at h
    simpa only [Matrix.mul_assoc] using h
  have hzero :
      (sigmaMat a b s .one (n + 1))ᴴ *
          (hankelMat a b s .one (n + 1) * (blockShift (n + 1) q)ᴴ -
            blockShift (n + 1) q * hankelMat a b s .one (n + 1)) *
          sigmaMat a b s .one (n + 1) = 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc (sigmaMat a b s .one (n + 1))ᴴ,
      hT1adj, Matrix.zero_mul, Matrix.mul_assoc (sigmaMat a b s .one (n + 1))ᴴ,
      Matrix.mul_assoc (blockShift (n + 1) q), hT1, Matrix.mul_zero, sub_self]
  rw [h78, Matrix.mul_sub, Matrix.sub_mul] at hzero
  have hQ0 :
      (polyQ a b s .one (n + 1) 0)ᴴ =
        -((uVec1 s (n + 1))ᴴ * sigmaMat a b s .one (n + 1)) := by
    rw [conjTranspose_polyQ_one, blockShiftResolvent_zero, Matrix.conjTranspose_one,
      Matrix.mul_one]
  have hdiff :
      -(polyQ a b s .one (n + 1) 0 * (polyP a b s .one (n + 1) 0)ᴴ) +
          polyP a b s .one (n + 1) 0 * (polyQ a b s .one (n + 1) 0)ᴴ = 0 := by
    rw [hQ0, polyQ_one_eval_zero, conjTranspose_polyP_eval_zero, polyP_eval_zero,
      Matrix.neg_mul, neg_neg, Matrix.mul_neg]
    simpa only [sub_eq_add_neg, Matrix.mul_assoc] using hzero
  exact neg_inj.mp (eq_neg_of_add_eq_zero_left hdiff)

/-- Repaired Corollary , identity :
`P_{1,n+1}(a) Q_{2,n}^*(a) - a b Q_{1,n+1}(0) P_{2,n}^*(0) - P_{1,n+1}(0) Q_{2,n}^*(0) = 0`. -/
theorem rem00BB_one {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hEven : IsHausdorffPosDefEven a b s n)
    (hHt : IsEvenResolventInvertible a b s n) :
    polyP a b s .one (n + 1) (a : ℂ) * (polyQ a b s .two n (a : ℂ))ᴴ -
      ((a * b : ℝ) : ℂ) • (polyQ a b s .one (n + 1) 0 * (polyP a b s .two n 0)ᴴ) -
      polyP a b s .one (n + 1) 0 * (polyQ a b s .two n 0)ᴴ = 0 := by
  have hH1 := (hankelMat_one_posDef_of_even hab le_rfl hEven).isUnit
  have hP0 := isUnit_polyP_one_at_zero_of_even hab hs hEven hHt
  have hP0det := isUnit_det_of_isUnit hP0
  have hP0hdet := isUnit_det_of_isUnit (isUnit_conjTranspose hP0)
  have hQ2 := isUnit_polyQ_two_at_a_of_even hab hs le_rfl hEven
  have hQ2hdet := isUnit_det_of_isUnit (isUnit_conjTranspose hQ2)
  have hW4 := congrArg (fun X ↦ polyP a b s .one (n + 1) 0 * X * (polyQ a b s .two n (a : ℂ))ᴴ)
    (one_add_matMEven_mul_matNEven_mul_inv_conjTranspose_dEven_eq hab hs hEven hHt)
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.add_mul] at hW4
  have h1 :
      polyP a b s .one (n + 1) 0 * ((dEven a b s n)ᴴ)⁻¹ * (polyQ a b s .two n (a : ℂ))ᴴ =
        polyP a b s .one (n + 1) (a : ℂ) * (polyQ a b s .two n (a : ℂ))ᴴ := by
    rw [inv_conjTranspose_dEven hab hs hEven hHt, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hP0det, Matrix.one_mul]
  have hPM :
      polyP a b s .one (n + 1) 0 * matMEven a b s n =
        (a : ℂ) • polyQ a b s .one (n + 1) 0 := by
    rw [matMEven_eq hab hs hEven hHt, Matrix.mul_smul,
      ← Matrix.mul_assoc (polyP a b s .one (n + 1) 0),
      ← polyQ_one_succ_zero_mul_conjTranspose_polyP_one_succ_zero a b s hs hH1,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP0hdet, Matrix.mul_one]
  have h2 :
      polyP a b s .one (n + 1) 0 * (matMEven a b s n * matNEven a b s n * ((dEven a b s n)ᴴ)⁻¹) *
          (polyQ a b s .two n (a : ℂ))ᴴ =
        -((a * b : ℝ) : ℂ) • (polyQ a b s .one (n + 1) 0 * (polyP a b s .two n 0)ᴴ) := by
    calc
      polyP a b s .one (n + 1) 0 * (matMEven a b s n * matNEven a b s n * ((dEven a b s n)ᴴ)⁻¹) *
            (polyQ a b s .two n (a : ℂ))ᴴ
          = (polyP a b s .one (n + 1) 0 * matMEven a b s n) *
              ((matNEven a b s n * ((dEven a b s n)ᴴ)⁻¹) * (polyQ a b s .two n (a : ℂ))ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = ((a : ℂ) • polyQ a b s .one (n + 1) 0) *
              ((-(b : ℂ) • ((polyP a b s .two n 0)ᴴ * ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹)) *
                (polyQ a b s .two n (a : ℂ))ᴴ) := by
            rw [hPM, matNEven_mul_inv_conjTranspose_dEven_eq hab hs hEven hHt]
      _ = -((a * b : ℝ) : ℂ) • (polyQ a b s .one (n + 1) 0 * (polyP a b s .two n 0)ᴴ) := by
            rw [Matrix.smul_mul (-(b : ℂ)), Matrix.mul_assoc (polyP a b s .two n 0)ᴴ,
              Matrix.nonsing_inv_mul _ hQ2hdet, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul]
            simp [Complex.ofReal_mul]
  have h3 :
      polyP a b s .one (n + 1) 0 *
            ((polyQ a b s .two n 0)ᴴ * ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹) *
            (polyQ a b s .two n (a : ℂ))ᴴ =
        polyP a b s .one (n + 1) 0 * (polyQ a b s .two n 0)ᴴ := by
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ2hdet, Matrix.mul_one]
  rw [h1, h2, h3] at hW4
  ext x y
  have hxy := congrFun (congrFun hW4 x) y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply, neg_smul] at hxy ⊢
  linear_combination hxy

/-- Corollary , identity  (general `IsUnit` form):
`(b - a) Q_{4,n}(a) P_{3,n}^*(a) - b Q_{4,n}(0) P_{3,n}^*(0) - a P_{4,n}(0) Q_{3,n}^*(0) = 0`. -/
theorem rem00BB_two (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    {n : ℕ} (hH3 : ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .three n'))
    (hH4 : ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .four n')) :
    ((b - a : ℝ) : ℂ) • (polyQ a b s .four n (a : ℂ) * (polyP a b s .three n (a : ℂ))ᴴ) -
      (b : ℂ) • (polyQ a b s .four n 0 * (polyP a b s .three n 0)ᴴ) -
      (a : ℂ) • (polyP a b s .four n 0 * (polyQ a b s .three n 0)ᴴ) = 0 := by
  have h363 := congrArg Neg.neg
    (conjTranspose_sigmaMat_four_mul_uVec4_uVec3_coupling_mul_sigmaMat_three
      a b s hs hH3 hH4)
  rw [neg_zero, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul] at h363
  have hT1 :
      (sigmaMat a b s .four n)ᴴ * (uVec4 a s n * (blockUnitVec n q)ᴴ) * sigmaMat a b s .three n =
        polyQ a b s .four n 0 * (polyP a b s .three n 0)ᴴ := by
    rw [polyQ_four_eval_zero, conjTranspose_polyP_eval_zero]
    simp only [Matrix.mul_assoc]
  have hT2 :
      (sigmaMat a b s .four n)ᴴ * (blockUnitVec n q * (uVec3 b s n)ᴴ) * sigmaMat a b s .three n =
        polyP a b s .four n 0 * (polyQ a b s .three n 0)ᴴ := by
    rw [polyP_eval_zero, conjTranspose_polyQ_three, blockShiftResolvent_zero,
      Matrix.conjTranspose_one, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hT3 :
      (sigmaMat a b s .four n)ᴴ * (blockShiftResolvent n q (a : ℂ) * uVec4 a s n *
          (blockUnitVec n q)ᴴ * (blockShiftResolvent n q (a : ℂ))ᴴ) * sigmaMat a b s .three n =
        polyQ a b s .four n (a : ℂ) * (polyP a b s .three n (a : ℂ))ᴴ := by
    rw [polyQ_four, conjTranspose_polyP]
    simp only [Matrix.mul_assoc]
  rw [hT1, hT2, hT3] at h363
  rw [← h363]
  abel

/-- Corollary , identity  (even Hausdorff case). -/
theorem rem00BB_two_of_even (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hEven : IsHausdorffPosDefEven a b s n) :
    ((b - a : ℝ) : ℂ) • (polyQ a b s .four n (a : ℂ) * (polyP a b s .three n (a : ℂ))ᴴ) -
      (b : ℂ) • (polyQ a b s .four n 0 * (polyP a b s .three n 0)ᴴ) -
      (a : ℂ) • (polyP a b s .four n 0 * (polyQ a b s .three n 0)ᴴ) = 0 :=
  rem00BB_two a b s hs
    (fun n' hn' ↦ (hankelMat_three_posDef_of_even (by omega) hEven).isUnit)
    (fun n' hn' ↦ (hankelMat_four_posDef_of_even (by omega) hEven).isUnit)

end CorollaryRem00BB

section MainTheoremEven

variable {q : ℕ}

/-- Block diagonal scaling matrix `\mathfrak D^{(2n+1)}`. -/
noncomputable def frakDEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  Matrix.fromBlocks ((dEven a b s n)ᴴ)⁻¹ 0 0 (dEven a b s n)

/-- Definitional expansion of `frakDEven`. -/
theorem frakDEven_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    frakDEven a b s n = Matrix.fromBlocks ((dEven a b s n)ᴴ)⁻¹ 0 0 (dEven a b s n) := rfl

private lemma blockShift_mul_momentFourCol (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) :
    uVec4 a s n +
        blockShift n q *
          Matrix.of (fun (p : Fin (n + 1) × Fin q) (b₁ : Fin q) ↦
            momentSeq a b s .four (p.1 : ℕ) p.2 b₁) =
      -(blockUnitVec n q * s 0) := by
  ext ⟨r, i⟩ l
  have hbuv : (blockUnitVec n q * s 0) (r, i) l = if (r : ℕ) = 0 then s 0 i l else 0 := by
    rw [Matrix.mul_apply]
    by_cases hr : (r : ℕ) = 0
    · simp only [hr, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp [blockUnitVec_apply, hr]
      · intro x _ hxi; simp [blockUnitVec_apply, hxi.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · simp only [hr, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ ↦ by simp [blockUnitVec_apply, hr]
  rw [Matrix.add_apply, Matrix.neg_apply, hbuv]
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
  · have h0 :
        (blockShift n q *
            Matrix.of (fun (p : Fin (n + 1) × Fin q) (b₁ : Fin q) ↦
              momentSeq a b s .four (p.1 : ℕ) p.2 b₁))
            (0, i) l = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun x _ ↦ by
        simp [blockShift_apply]
    rw [h0, add_zero, uVec4_apply_zero]
    simp
  · have hmul :
        (blockShift n q *
            Matrix.of (fun (p : Fin (n + 1) × Fin q) (b₁ : Fin q) ↦
              momentSeq a b s .four (p.1 : ℕ) p.2 b₁))
            (r'.succ, i) l =
          momentSeq a b s .four (r' : ℕ) i l := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r'.castSucc]
      · rw [Finset.sum_eq_single i]
        · simp [blockShift_apply]
        · intro x _ hxi; simp [blockShift_apply, hxi.symm]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · intro c _ hc
        exact Finset.sum_eq_zero fun x _ ↦ by
          have hc0 : (r' : ℕ) ≠ (c : ℕ) := fun heq ↦ hc (Fin.ext heq.symm)
          simp [blockShift_apply, hc0]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [hmul, uVec4_apply, momentSeq_four]
    simp

private lemma conjTranspose_uVec2_eq_uVec4_uVec2Hat (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) (z : ℂ) :
    (uVec2 a b s n (star z))ᴴ =
      (uVec2Hat a b s n)ᴴ * (1 - z • (blockShift n q)ᴴ) -
        z • ((uVec4 a s n)ᴴ * (1 - (b : ℂ) • (blockShift n q)ᴴ)) := by
  have hvec :
      uVec4 a s n - (b : ℂ) • (blockShift n q * uVec4 a s n) +
          blockShift n q * uVec2Hat a b s n =
        -(blockUnitVec n q * s 0) := by
    rw [uVec2Hat_eq_smul_uVec4_add, Matrix.mul_add, Matrix.mul_smul, ← add_assoc,
      sub_add_cancel, blockShift_mul_momentFourCol]
  have hu2star :
      uVec2 a b s n (star z) =
        (1 - star z • blockShift n q) * uVec2Hat a b s n -
          star z • ((1 - (b : ℂ) • blockShift n q) * uVec4 a s n) := by
    rw [uVec2_def, ← sub_eq_zero]
    have hsum :
        uVec4 a s n - (b : ℂ) • (blockShift n q * uVec4 a s n) +
            blockShift n q * uVec2Hat a b s n + blockUnitVec n q * s 0 = 0 := by
      rw [hvec, neg_add_cancel]
    have hzsum := congrArg (star z • ·) hsum
    rw [smul_zero] at hzsum
    rw [← hzsum]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h := congrArg Matrix.conjTranspose hu2star
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, RCLike.star_def, starRingEnd_self_apply, conj_ofReal] at h
  exact h

private lemma kov_four_coupling_two (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH4 : IsUnit (hankelMat a b s .four n))
    (hH2 : ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .two n')) (z : ℂ) :
    (blockShiftResolvent n q (star z))ᴴ * (hankelMat a b s .four n)⁻¹ *
        (-((b : ℂ) • (uVec4 a s n * (blockUnitVec n q)ᴴ)) +
          blockUnitVec n q * (uVec2Hat a b s n)ᴴ) * sigmaMat a b s .two n =
      (1 - (b : ℂ) • (blockShift n q)ᴴ) * (blockShiftResolvent n q (star z))ᴴ *
        sigmaMat a b s .two n := by
  have h362a := smul_uVec4_sub_blockUnitVec_mul_uVec2Hat_add_hankel_four_mul_sigmaMat_two
    a b s hs hH2
  rw [Matrix.add_mul] at h362a
  have heq :
      (-((b : ℂ) • (uVec4 a s n * (blockUnitVec n q)ᴴ)) +
          blockUnitVec n q * (uVec2Hat a b s n)ᴴ) * sigmaMat a b s .two n =
        hankelMat a b s .four n * (1 - (b : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s .two n := by
    have h1 := eq_neg_of_add_eq_zero_left h362a
    have h2 :
        -((b : ℂ) • (uVec4 a s n * (blockUnitVec n q)ᴴ) -
            blockUnitVec n q * (uVec2Hat a b s n)ᴴ) * sigmaMat a b s .two n =
          hankelMat a b s .four n * (1 - (b : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s .two n := by
      rw [Matrix.neg_mul, h1, neg_neg]
    rw [← h2]
    congr 1
    abel
  have hH4det := isUnit_det_of_isUnit hH4
  have hcomm :
      (blockShiftResolvent n q (star z))ᴴ * (1 - (b : ℂ) • (blockShift n q)ᴴ) =
        (1 - (b : ℂ) • (blockShift n q)ᴴ) * (blockShiftResolvent n q (star z))ᴴ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.smul_mul, conjTranspose_blockShiftResolvent_mul_conjTranspose_blockShift]
  calc
    (blockShiftResolvent n q (star z))ᴴ * (hankelMat a b s .four n)⁻¹ *
          (-((b : ℂ) • (uVec4 a s n * (blockUnitVec n q)ᴴ)) +
            blockUnitVec n q * (uVec2Hat a b s n)ᴴ) * sigmaMat a b s .two n
        = (blockShiftResolvent n q (star z))ᴴ * (hankelMat a b s .four n)⁻¹ *
            ((-((b : ℂ) • (uVec4 a s n * (blockUnitVec n q)ᴴ)) +
              blockUnitVec n q * (uVec2Hat a b s n)ᴴ) * sigmaMat a b s .two n) := by
            simp only [Matrix.mul_assoc]
    _ = (blockShiftResolvent n q (star z))ᴴ *
            ((hankelMat a b s .four n)⁻¹ * hankelMat a b s .four n) *
            (1 - (b : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s .two n := by
            rw [heq]
            simp only [Matrix.mul_assoc]
    _ = (1 - (b : ℂ) • (blockShift n q)ᴴ) * (blockShiftResolvent n q (star z))ᴴ *
          sigmaMat a b s .two n := by
            rw [Matrix.nonsing_inv_mul _ hH4det, Matrix.mul_one, hcomm]

private lemma kov_four_coupling_one (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hH4 : IsUnit (hankelMat a b s .four n))
    (hH1 : IsUnit (hankelMat a b s .one n)) (z : ℂ) :
    (blockShiftResolvent n q (star z))ᴴ * (hankelMat a b s .four n)⁻¹ *
        (uVec4 a s n * (blockUnitVec (n + 1) q)ᴴ +
          (a : ℂ) • (blockUnitVec n q * (uVec1 s (n + 1))ᴴ)) * sigmaMat a b s .one (n + 1) =
      (blockShiftL1 (n + 1) q)ᴴ * (blockShiftResolvent (n + 1) q (star z))ᴴ *
        sigmaMat a b s .one (n + 1) := by
  have hV10 := uVec4_mul_conjTranspose_blockUnitVec_succ_add_sub_hankel_four_mul_sigmaMat_one
    a b s hs hH1
  have heq :
      (uVec4 a s n * (blockUnitVec (n + 1) q)ᴴ +
          (a : ℂ) • (blockUnitVec n q * (uVec1 s (n + 1))ᴴ)) * sigmaMat a b s .one (n + 1) =
        hankelMat a b s .four n * (blockShiftL1 (n + 1) q)ᴴ * sigmaMat a b s .one (n + 1) := by
    rw [Matrix.sub_mul, sub_eq_zero, Matrix.mul_assoc (hankelMat a b s .four n)] at hV10
    simpa only [Matrix.mul_assoc] using hV10
  have hH4det := isUnit_det_of_isUnit hH4
  calc
    (blockShiftResolvent n q (star z))ᴴ * (hankelMat a b s .four n)⁻¹ *
          (uVec4 a s n * (blockUnitVec (n + 1) q)ᴴ +
            (a : ℂ) • (blockUnitVec n q * (uVec1 s (n + 1))ᴴ)) * sigmaMat a b s .one (n + 1)
        = (blockShiftResolvent n q (star z))ᴴ * (hankelMat a b s .four n)⁻¹ *
            ((uVec4 a s n * (blockUnitVec (n + 1) q)ᴴ +
              (a : ℂ) • (blockUnitVec n q * (uVec1 s (n + 1))ᴴ)) *
              sigmaMat a b s .one (n + 1)) := by simp only [Matrix.mul_assoc]
    _ = (blockShiftResolvent n q (star z))ᴴ *
            ((hankelMat a b s .four n)⁻¹ * hankelMat a b s .four n) *
            (blockShiftL1 (n + 1) q)ᴴ * sigmaMat a b s .one (n + 1) := by
            rw [heq]; simp only [Matrix.mul_assoc]
    _ = (blockShiftL1 (n + 1) q)ᴴ * (blockShiftResolvent (n + 1) q (star z))ᴴ *
          sigmaMat a b s .one (n + 1) := by
            rw [Matrix.nonsing_inv_mul _ hH4det, Matrix.mul_one,
              conjTranspose_blockShiftL1_mul_conjTranspose_blockShiftResolvent]

/-- Block relation  in Theorem  (valid for all `z : ℂ`):
`\alpha^{(2n+1)}(z) = (\widetilde\gamma_4^{(n)}(z) N^{(2n+1)} + \widetilde\delta_4^{(n)}(z)
(I + M^{(2n+1)} N^{(2n+1)})) (d^{(2n+1)*})^{-1}`. -/
theorem resAlphaEven_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hEven : IsHausdorffPosDefEven a b s n)
    (hHt : IsEvenResolventInvertible a b s n) (z : ℂ) :
    resAlphaEven a b s n z =
      (kovGamma a b s .four n z * matNEven a b s n +
        kovDelta a b s .four n z * (1 + matMEven a b s n * matNEven a b s n)) *
        ((dEven a b s n)ᴴ)⁻¹ := by
  have hH4 := (hankelMat_four_posDef_of_even le_rfl hEven).isUnit
  have hH2 : ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .two n') := fun n' hn ↦
    (hankelMat_two_posDef_of_even hab (by omega) hEven).isUnit
  have hcoup' :
      (blockShiftResolvent n q (star z))ᴴ * ((hankelMat a b s .four n)⁻¹ *
          ((-((b : ℂ) • (uVec4 a s n * (blockUnitVec n q)ᴴ)) +
            blockUnitVec n q * (uVec2Hat a b s n)ᴴ) * sigmaMat a b s .two n)) =
        (1 - (b : ℂ) • (blockShift n q)ᴴ) * ((blockShiftResolvent n q (star z))ᴴ *
          sigmaMat a b s .two n) := by
    simpa only [Matrix.mul_assoc] using kov_four_coupling_two a b s hs hH4 hH2 z
  have hRz : (1 - z • (blockShift n q)ᴴ) * (blockShiftResolvent n q (star z))ᴴ = 1 := by
    simp [RCLike.star_def]
  have hQ0 : (polyQ a b s .two n 0)ᴴ = -((uVec2Hat a b s n)ᴴ * sigmaMat a b s .two n) := by
    rw [polyQ_two_eval_zero, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hP0 : (polyP a b s .two n 0)ᴴ = (blockUnitVec n q)ᴴ * sigmaMat a b s .two n :=
    conjTranspose_polyP_eval_zero a b s .two n
  have hgam :
      -((b : ℂ) • (kovGamma a b s .four n z * (polyP a b s .two n 0)ᴴ)) +
          kovDelta a b s .four n z * (polyQ a b s .two n 0)ᴴ =
        (z • ((uVec4 a s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
              (hankelMat a b s .four n)⁻¹ *
              (-((b : ℂ) • (uVec4 a s n * (blockUnitVec n q)ᴴ)) +
                blockUnitVec n q * (uVec2Hat a b s n)ᴴ)) -
            (uVec2Hat a b s n)ᴴ) * sigmaMat a b s .two n := by
    rw [kovGamma_def, kovDelta_def, uVecR_four, hP0, hQ0]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [Matrix.add_mul, Matrix.mul_assoc (kovGamma a b s .four n z),
    Matrix.mul_assoc (kovDelta a b s .four n z),
    matNEven_mul_inv_conjTranspose_dEven_eq hab hs hEven hHt,
    one_add_matMEven_mul_matNEven_mul_inv_conjTranspose_dEven_eq hab hs hEven hHt,
    Matrix.mul_smul, neg_smul,
    ← Matrix.mul_assoc (kovGamma a b s .four n z), ← Matrix.mul_assoc (kovDelta a b s .four n z),
    ← Matrix.smul_mul, ← Matrix.neg_mul, ← Matrix.add_mul, hgam, Matrix.sub_mul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc, hcoup']
  have hbr :
      (z • ((uVec4 a s n)ᴴ * ((1 - (b : ℂ) • (blockShift n q)ᴴ) *
            ((blockShiftResolvent n q (star z))ᴴ * sigmaMat a b s .two n))) -
          (uVec2Hat a b s n)ᴴ * sigmaMat a b s .two n) =
        -((uVec2 a b s n (star z))ᴴ * ((blockShiftResolvent n q (star z))ᴴ *
          sigmaMat a b s .two n)) := by
    have h1 :
        (uVec2Hat a b s n)ᴴ * sigmaMat a b s .two n =
          (uVec2Hat a b s n)ᴴ * (1 - z • (blockShift n q)ᴴ) *
            (blockShiftResolvent n q (star z))ᴴ * sigmaMat a b s .two n := by
      rw [Matrix.mul_assoc (uVec2Hat a b s n)ᴴ, hRz, Matrix.mul_one]
    rw [h1, conjTranspose_uVec2_eq_uVec4_uVec2Hat]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc]
    ext x y
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hbr]
  simp only [← Matrix.mul_assoc, ← conjTranspose_polyQ_two, resAlphaEven_def]

/-- Cleared-denominator block relation  in Theorem  (valid for
all `z : ℂ`):
`(z - a) \beta^{(2n+1)}(z) = (\widetilde\gamma_4^{(n)}(z) + \widetilde\delta_4^{(n)}(z)
M^{(2n+1)}) d^{(2n+1)}`. -/
theorem smul_resBetaEven_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hEven : IsHausdorffPosDefEven a b s n)
    (hHt : IsEvenResolventInvertible a b s n) (z : ℂ) :
    (z - (a : ℂ)) • resBetaEven a b s n z =
      (kovGamma a b s .four n z + kovDelta a b s .four n z * matMEven a b s n) * dEven a b s n := by
  have hH4 := (hankelMat_four_posDef_of_even le_rfl hEven).isUnit
  have hH1 := (hankelMat_one_posDef_of_even hab le_rfl hEven).isUnit
  have hcov' :
      (blockShiftResolvent n q (star z))ᴴ * ((hankelMat a b s .four n)⁻¹ *
          ((uVec4 a s n * (blockUnitVec (n + 1) q)ᴴ +
            (a : ℂ) • (blockUnitVec n q * (uVec1 s (n + 1))ᴴ)) *
            sigmaMat a b s .one (n + 1))) =
        (blockShiftL1 (n + 1) q)ᴴ * ((blockShiftResolvent (n + 1) q (star z))ᴴ *
          sigmaMat a b s .one (n + 1)) := by
    simpa only [Matrix.mul_assoc] using kov_four_coupling_one a b s hs hH4 hH1 z
  have hRz :
      (1 - z • (blockShift (n + 1) q)ᴴ) * (blockShiftResolvent (n + 1) q (star z))ᴴ = 1 := by
    simp [RCLike.star_def]
  have hu4L1 :
      (uVec4 a s n)ᴴ * (blockShiftL1 (n + 1) q)ᴴ =
        (uVec1 s (n + 1))ᴴ * (1 - (a : ℂ) • (blockShift (n + 1) q)ᴴ) := by
    have h1 := congrArg Matrix.conjTranspose (blockShift_mul_blockShiftL1 n q)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at h1
    have hu1 : (uVec s n)ᴴ * (blockShiftL1 (n + 1) q)ᴴ = (uVec1 s (n + 1))ᴴ := by
      rw [uVec1_eq_blockShiftL1_mul, Matrix.conjTranspose_mul]
    rw [uVec4_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal, Matrix.mul_assoc (uVec s n)ᴴ,
      Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, ← h1, Matrix.mul_sub, Matrix.mul_smul,
      ← Matrix.mul_assoc (uVec s n)ᴴ, hu1, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  have hP0 :
      (polyP a b s .one (n + 1) 0)ᴴ = (blockUnitVec (n + 1) q)ᴴ * sigmaMat a b s .one (n + 1) :=
    conjTranspose_polyP_eval_zero a b s .one (n + 1)
  have hQ0 :
      (polyQ a b s .one (n + 1) 0)ᴴ = -((uVec1 s (n + 1))ᴴ * sigmaMat a b s .one (n + 1)) := by
    rw [conjTranspose_polyQ_one, blockShiftResolvent_zero, Matrix.conjTranspose_one,
      Matrix.mul_one]
  have hgam :
      kovGamma a b s .four n z * (polyP a b s .one (n + 1) 0)ᴴ +
          (a : ℂ) • (kovDelta a b s .four n z * (polyQ a b s .one (n + 1) 0)ᴴ) =
        (z • ((uVec4 a s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
              (hankelMat a b s .four n)⁻¹ *
              (uVec4 a s n * (blockUnitVec (n + 1) q)ᴴ +
                (a : ℂ) • (blockUnitVec n q * (uVec1 s (n + 1))ᴴ))) -
            (a : ℂ) • (uVec1 s (n + 1))ᴴ) * sigmaMat a b s .one (n + 1) := by
    rw [kovGamma_def, kovDelta_def, uVecR_four, hP0, hQ0]
    simp only [Matrix.mul_neg, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [Matrix.add_mul, Matrix.mul_assoc (kovDelta a b s .four n z),
    matMEven_mul_dEven_eq hab hs hEven hHt, dEven_def, Matrix.mul_smul,
    ← Matrix.mul_assoc (kovGamma a b s .four n z),
    ← Matrix.mul_assoc (kovDelta a b s .four n z),
    ← Matrix.smul_mul, ← Matrix.add_mul, hgam]
  have hleft :
      (z • ((uVec4 a s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
            (hankelMat a b s .four n)⁻¹ *
            (uVec4 a s n * (blockUnitVec (n + 1) q)ᴴ +
              (a : ℂ) • (blockUnitVec n q * (uVec1 s (n + 1))ᴴ))) -
          (a : ℂ) • (uVec1 s (n + 1))ᴴ) * sigmaMat a b s .one (n + 1) =
        (z - (a : ℂ)) • ((uVec1 s (n + 1))ᴴ * (blockShiftResolvent (n + 1) q (star z))ᴴ *
          sigmaMat a b s .one (n + 1)) := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc, hcov']
    have h1 :
        (uVec1 s (n + 1))ᴴ * sigmaMat a b s .one (n + 1) =
          (uVec1 s (n + 1))ᴴ * (1 - z • (blockShift (n + 1) q)ᴴ) *
            (blockShiftResolvent (n + 1) q (star z))ᴴ * sigmaMat a b s .one (n + 1) := by
      rw [Matrix.mul_assoc (uVec1 s (n + 1))ᴴ, hRz, Matrix.mul_one]
    rw [h1, ← Matrix.mul_assoc (uVec4 a s n)ᴴ (blockShiftL1 (n + 1) q)ᴴ, hu4L1]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hleft, Matrix.smul_mul, resBetaEven_def, conjTranspose_polyQ_one, Matrix.neg_mul, neg_neg]

/-- Block relation  in Theorem  (for `z ≠ a`):
`\beta^{(2n+1)}(z) = (z - a)^{-1} (\widetilde\gamma_4^{(n)}(z) + \widetilde\delta_4^{(n)}(z)
M^{(2n+1)}) d^{(2n+1)}`. -/
theorem resBetaEven_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hEven : IsHausdorffPosDefEven a b s n)
    (hHt : IsEvenResolventInvertible a b s n) {z : ℂ} (hz : z ≠ (a : ℂ)) :
    resBetaEven a b s n z =
      (z - (a : ℂ))⁻¹ •
        ((kovGamma a b s .four n z + kovDelta a b s .four n z * matMEven a b s n) *
          dEven a b s n) := by
  have hza : z - (a : ℂ) ≠ 0 := sub_ne_zero.mpr hz
  rw [← smul_resBetaEven_eq hab hs hEven hHt z, smul_smul, inv_mul_cancel₀ hza, one_smul]

/-- Block relation  in Theorem  (valid for all `z : ℂ`):
`\gamma^{(2n+1)}(z) = (z - a) (\widetilde\alpha_4^{(n)}(z) N^{(2n+1)} + \widetilde\beta_4^{(n)}(z)
(I + M^{(2n+1)} N^{(2n+1)})) (d^{(2n+1)*})^{-1}`. -/
theorem resGammaEven_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hEven : IsHausdorffPosDefEven a b s n)
    (hHt : IsEvenResolventInvertible a b s n) (z : ℂ) :
    resGammaEven a b s n z =
      (z - (a : ℂ)) •
        ((kovAlpha a b s .four n z * matNEven a b s n +
          kovBeta a b s .four n z * (1 + matMEven a b s n * matNEven a b s n)) *
          ((dEven a b s n)ᴴ)⁻¹) := by
  have hH4 := (hankelMat_four_posDef_of_even le_rfl hEven).isUnit
  have hH2 : ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .two n') := fun n' hn ↦
    (hankelMat_two_posDef_of_even hab (by omega) hEven).isUnit
  have hcov' :
      (blockShiftResolvent n q (star z))ᴴ * ((hankelMat a b s .four n)⁻¹ *
          ((-((b : ℂ) • (uVec4 a s n * (blockUnitVec n q)ᴴ)) +
            blockUnitVec n q * (uVec2Hat a b s n)ᴴ) * sigmaMat a b s .two n)) =
        (1 - (b : ℂ) • (blockShift n q)ᴴ) * ((blockShiftResolvent n q (star z))ᴴ *
          sigmaMat a b s .two n) := by
    simpa only [Matrix.mul_assoc] using kov_four_coupling_two a b s hs hH4 hH2 z
  have hRz : (1 - z • (blockShift n q)ᴴ) * (blockShiftResolvent n q (star z))ᴴ = 1 := by
    simp [RCLike.star_def]
  have hP0 : (polyP a b s .two n 0)ᴴ = (blockUnitVec n q)ᴴ * sigmaMat a b s .two n :=
    conjTranspose_polyP_eval_zero a b s .two n
  have hQ0 : (polyQ a b s .two n 0)ᴴ = -((uVec2Hat a b s n)ᴴ * sigmaMat a b s .two n) := by
    rw [polyQ_two_eval_zero, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hal :
      -((b : ℂ) • (kovAlpha a b s .four n z * (polyP a b s .two n 0)ᴴ)) +
          kovBeta a b s .four n z * (polyQ a b s .two n 0)ᴴ =
        (-((b : ℂ) • (blockUnitVec n q)ᴴ) +
          z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
            (hankelMat a b s .four n)⁻¹ *
            (-((b : ℂ) • (uVec4 a s n * (blockUnitVec n q)ᴴ)) +
              blockUnitVec n q * (uVec2Hat a b s n)ᴴ))) * sigmaMat a b s .two n := by
    rw [kovAlpha_def, kovBeta_def, uVecR_four, hP0, hQ0]
    simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_assoc]
    ext x y
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [Matrix.add_mul, Matrix.mul_assoc (kovAlpha a b s .four n z),
    Matrix.mul_assoc (kovBeta a b s .four n z),
    matNEven_mul_inv_conjTranspose_dEven_eq hab hs hEven hHt,
    one_add_matMEven_mul_matNEven_mul_inv_conjTranspose_dEven_eq hab hs hEven hHt,
    Matrix.mul_smul, neg_smul,
    ← Matrix.mul_assoc (kovAlpha a b s .four n z), ← Matrix.mul_assoc (kovBeta a b s .four n z),
    ← Matrix.smul_mul, ← Matrix.neg_mul, ← Matrix.add_mul, hal,
    Matrix.add_mul (-((b : ℂ) • (blockUnitVec n q)ᴴ)), Matrix.neg_mul, Matrix.smul_mul,
    Matrix.smul_mul]
  simp only [Matrix.mul_assoc, hcov']
  have h1 :
      (blockUnitVec n q)ᴴ * sigmaMat a b s .two n =
        (blockUnitVec n q)ᴴ * (1 - z • (blockShift n q)ᴴ) *
          (blockShiftResolvent n q (star z))ᴴ * sigmaMat a b s .two n := by
    rw [Matrix.mul_assoc (blockUnitVec n q)ᴴ, hRz, Matrix.mul_one]
  have hbr :
      (-((b : ℂ) • ((blockUnitVec n q)ᴴ * sigmaMat a b s .two n)) +
          z • ((blockUnitVec n q)ᴴ * ((1 - (b : ℂ) • (blockShift n q)ᴴ) *
            ((blockShiftResolvent n q (star z))ᴴ * sigmaMat a b s .two n)))) =
        -((b : ℂ) - z) • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
          sigmaMat a b s .two n) := by
    rw [h1]
    have hcoeff :
        -((b : ℂ) • ((blockUnitVec n q)ᴴ * (1 - z • (blockShift n q)ᴴ))) +
            z • ((blockUnitVec n q)ᴴ * (1 - (b : ℂ) • (blockShift n q)ᴴ)) =
          -((b : ℂ) - z) • (blockUnitVec n q)ᴴ := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_smul, smul_sub, smul_sub, smul_smul, smul_smul, mul_comm z (b : ℂ),
        neg_smul, sub_smul]
      abel
    calc
      -((b : ℂ) • ((blockUnitVec n q)ᴴ * (1 - z • (blockShift n q)ᴴ) *
            (blockShiftResolvent n q (star z))ᴴ * sigmaMat a b s .two n)) +
          z • ((blockUnitVec n q)ᴴ * ((1 - (b : ℂ) • (blockShift n q)ᴴ) *
            ((blockShiftResolvent n q (star z))ᴴ * sigmaMat a b s .two n)))
          = (-((b : ℂ) • ((blockUnitVec n q)ᴴ * (1 - z • (blockShift n q)ᴴ))) +
              z • ((blockUnitVec n q)ᴴ * (1 - (b : ℂ) • (blockShift n q)ᴴ))) *
              ((blockShiftResolvent n q (star z))ᴴ * sigmaMat a b s .two n) := by
            rw [Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]
      _ = -((b : ℂ) - z) • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
            sigmaMat a b s .two n) := by
          rw [hcoeff, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
  rw [hbr, Matrix.smul_mul, smul_smul, mul_comm (z - (a : ℂ)) (-((b : ℂ) - z)), neg_mul,
    ← conjTranspose_polyP, resGammaEven_def]

/-- Block relation  in Theorem  (valid for all `z : ℂ`):
`\delta^{(2n+1)}(z) = (\widetilde\alpha_4^{(n)}(z) + \widetilde\beta_4^{(n)}(z) M^{(2n+1)})
d^{(2n+1)}`. -/
theorem resDeltaEven_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hEven : IsHausdorffPosDefEven a b s n)
    (hHt : IsEvenResolventInvertible a b s n) (z : ℂ) :
    resDeltaEven a b s n z =
      (kovAlpha a b s .four n z + kovBeta a b s .four n z * matMEven a b s n) * dEven a b s n := by
  have hH4 := (hankelMat_four_posDef_of_even le_rfl hEven).isUnit
  have hH1 := (hankelMat_one_posDef_of_even hab le_rfl hEven).isUnit
  have hcov' :
      (blockShiftResolvent n q (star z))ᴴ * ((hankelMat a b s .four n)⁻¹ *
          ((uVec4 a s n * (blockUnitVec (n + 1) q)ᴴ +
            (a : ℂ) • (blockUnitVec n q * (uVec1 s (n + 1))ᴴ)) *
            sigmaMat a b s .one (n + 1))) =
        (blockShiftL1 (n + 1) q)ᴴ * ((blockShiftResolvent (n + 1) q (star z))ᴴ *
          sigmaMat a b s .one (n + 1)) := by
    simpa only [Matrix.mul_assoc] using kov_four_coupling_one a b s hs hH4 hH1 z
  have hRz :
      (1 - z • (blockShift (n + 1) q)ᴴ) * (blockShiftResolvent (n + 1) q (star z))ᴴ = 1 := by
    simp [RCLike.star_def]
  have hvT :
      (blockUnitVec (n + 1) q)ᴴ * (blockShift (n + 1) q)ᴴ =
        (blockUnitVec n q)ᴴ * (blockShiftL1 (n + 1) q)ᴴ := by
    rw [blockUnitVec_succ_eq_blockShiftL2_mul, Matrix.mul_assoc,
      conjTranspose_blockShiftL2_mul_conjTranspose_blockShift]
  have hP0 :
      (polyP a b s .one (n + 1) 0)ᴴ = (blockUnitVec (n + 1) q)ᴴ * sigmaMat a b s .one (n + 1) :=
    conjTranspose_polyP_eval_zero a b s .one (n + 1)
  have hQ0 :
      (polyQ a b s .one (n + 1) 0)ᴴ = -((uVec1 s (n + 1))ᴴ * sigmaMat a b s .one (n + 1)) := by
    rw [conjTranspose_polyQ_one, blockShiftResolvent_zero, Matrix.conjTranspose_one,
      Matrix.mul_one]
  have hal :
      kovAlpha a b s .four n z * (polyP a b s .one (n + 1) 0)ᴴ +
          (a : ℂ) • (kovBeta a b s .four n z * (polyQ a b s .one (n + 1) 0)ᴴ) =
        ((blockUnitVec (n + 1) q)ᴴ +
          z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
            (hankelMat a b s .four n)⁻¹ *
            (uVec4 a s n * (blockUnitVec (n + 1) q)ᴴ +
              (a : ℂ) • (blockUnitVec n q * (uVec1 s (n + 1))ᴴ)))) *
          sigmaMat a b s .one (n + 1) := by
    rw [kovAlpha_def, kovBeta_def, uVecR_four, hP0, hQ0]
    simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_assoc]
    ext x y
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [Matrix.add_mul, Matrix.mul_assoc (kovBeta a b s .four n z),
    matMEven_mul_dEven_eq hab hs hEven hHt, dEven_def, Matrix.mul_smul,
    ← Matrix.mul_assoc (kovAlpha a b s .four n z),
    ← Matrix.mul_assoc (kovBeta a b s .four n z),
    ← Matrix.smul_mul, ← Matrix.add_mul, hal]
  have hleft :
      ((blockUnitVec (n + 1) q)ᴴ +
          z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
            (hankelMat a b s .four n)⁻¹ *
            (uVec4 a s n * (blockUnitVec (n + 1) q)ᴴ +
              (a : ℂ) • (blockUnitVec n q * (uVec1 s (n + 1))ᴴ)))) *
          sigmaMat a b s .one (n + 1) =
        (blockUnitVec (n + 1) q)ᴴ * (blockShiftResolvent (n + 1) q (star z))ᴴ *
          sigmaMat a b s .one (n + 1) := by
    rw [Matrix.add_mul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc, hcov']
    have h1 :
        (blockUnitVec (n + 1) q)ᴴ * sigmaMat a b s .one (n + 1) =
          (blockUnitVec (n + 1) q)ᴴ * (1 - z • (blockShift (n + 1) q)ᴴ) *
            (blockShiftResolvent (n + 1) q (star z))ᴴ * sigmaMat a b s .one (n + 1) := by
      rw [Matrix.mul_assoc (blockUnitVec (n + 1) q)ᴴ, hRz, Matrix.mul_one]
    rw [h1, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hvT, Matrix.sub_mul,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
    abel
  rw [hleft, ← conjTranspose_polyP, resDeltaEven_def]

/-- Main theorem : for `z ≠ a`,
`U^{(2n+1)}(z) = \mathfrak J_q V^{(2n+1)}(z) \mathfrak J_q \mathfrak D^{(2n+1)}`. -/
theorem resolventPointAEven_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hEven : IsHausdorffPosDefEven a b s n)
    (hHt : IsEvenResolventInvertible a b s n) {z : ℂ} (hz : z ≠ (a : ℂ)) :
    resolventPointAEven a b s n z =
      flipJ q * resolventZeroEven a b s n z * flipJ q * frakDEven a b s n := by
  have hza : z - (a : ℂ) ≠ 0 := sub_ne_zero.mpr hz
  let A := kovAlpha a b s .four n z
  let B := kovBeta a b s .four n z
  let C := kovGamma a b s .four n z
  let D := kovDelta a b s .four n z
  let M := matMEven a b s n
  let N := matNEven a b s n
  have hV4 :
      auxResolventEven a b s n z =
        Matrix.fromBlocks (A + B * M) (A * N + B * (1 + M * N))
          (C + D * M) (C * N + D * (1 + M * N)) := by
    rw [auxResolventEven_def, kovalishinaResolvent_eq_fromBlocks, matCEven_def, matDEven_def,
      Matrix.mul_assoc]
    change Matrix.fromBlocks A B C D *
        (Matrix.fromBlocks 1 0 M 1 * Matrix.fromBlocks 1 N 0 1) = _
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, add_zero]
    rw [Matrix.fromBlocks_multiply]
    congr 1 <;> simp [add_comm (M * N) 1]
  have hV :
      resolventZeroEven a b s n z =
        Matrix.fromBlocks (A + B * M) ((z - (a : ℂ)) • (A * N + B * (1 + M * N)))
          ((z - (a : ℂ))⁻¹ • (C + D * M)) (C * N + D * (1 + M * N)) := by
    rw [resolventZeroEven_def, hV4, Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, Matrix.smul_mul]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul, smul_smul]
    rw [mul_inv_cancel₀ hza, one_smul]
  rw [hV, flipJ_mul_fromBlocks_mul_flipJ, frakDEven_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, zero_add]
  rw [resolventPointAEven_def,
    resAlphaEven_eq hab hs hEven hHt z,
    resBetaEven_eq hab hs hEven hHt hz,
    resGammaEven_eq hab hs hEven hHt z,
    resDeltaEven_eq hab hs hEven hHt z,
    Matrix.smul_mul, Matrix.smul_mul]

end MainTheoremEven

end Papers.arxiv_2210_00374
