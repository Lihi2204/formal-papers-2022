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

public import Papers.arxiv_2210_00374.OddResolvent

import Mathlib.Tactic.Abel

/-!
# Odd-Moment Main Resolvent Relation and Positivity Sufficiency

Main resolvent relation and quadratic
positive-definiteness sufficiency theorems for Assumption `(\Gamma_a)` and `(\Gamma_b)` in
Section 4.2 ("Case of an odd number of moments") of `arXiv:2210.00374`.

## Main declarations

- `Papers.arxiv_2210_00374.frakDOdd`
- `Papers.arxiv_2210_00374.resAlphaOdd_eq`, `resBetaOdd_eq`, `resGammaOdd_eq`,
  `resDeltaOdd_eq`, `resolventPointAOdd_eq`
  (, , –)
- `Papers.arxiv_2210_00374.neg_polyQ_four_zero_mul_conjTranspose_polyP_four_zero`,
  `smul_polyQ_three_zero_mul_conjTranspose_polyP_three_zero`,
  `polyQ_three_zero_mul_conjTranspose_polyP_three_zero`,
  `smul_polyQ_four_zero_mul_conjTranspose_polyP_four_zero`
- `Papers.arxiv_2210_00374.isGammaCondAt_left_of_nonneg`,
  `isGammaCondAt_right_of_nonneg`, `isGammaCondAt_right_of_nonpos`,
  `isGammaCondAt_left_of_nonpos`: positive-definiteness sufficiency criteria for `IsGammaCondAt`.

## Source correspondence

- `TWO-submitted-2022-10-01.tex`:
  - Section 4.2 (lines 2275–2464): , , .

## Formalization Notes

- Assumption  states invertibility only at `a`; for `a < 0 < b`, Theorem
   additionally requires `IsGammaCondAt` at `b`.
- In the proof of  (lines 2337–2348, 2362, 2375), `Q_{4,n}(0)^{*-1}` stands
  for `Q_{4,n}(a)^{*-1}` and `P_{4,n}(z)^*` stands for `P_{4,n}(\bar z)^*`.
-/

@[expose] public section

open Complex Matrix
open scoped ComplexConjugate ComplexOrder

namespace Papers.arxiv_2210_00374

section PrivateHelpers

private lemma isUnit_nonsing_inv {q : ℕ} {A : Matrix (Fin q) (Fin q) ℂ} (hA : IsUnit A) :
    IsUnit A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  exact ⟨⟨A⁻¹, A, Matrix.nonsing_inv_mul A hdet, Matrix.mul_nonsing_inv A hdet⟩, rfl⟩

private lemma isUnit_of_smul_isUnit {q : ℕ} {c : ℂ} {A : Matrix (Fin q) (Fin q) ℂ}
    (h : IsUnit (c • A)) : IsUnit A := by
  have hdet : IsUnit (c • A).det := (Matrix.isUnit_iff_isUnit_det _).mp h
  have hcA : c • A = (c • (1 : Matrix (Fin q) (Fin q) ℂ)) * A := by
    rw [Matrix.smul_mul, Matrix.one_mul]
  rw [hcA, Matrix.det_mul, IsUnit.mul_iff] at hdet
  exact (Matrix.isUnit_iff_isUnit_det A).mpr hdet.2

private lemma isUnit_pair_of_mul_conjTranspose {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℂ}
    (h : IsUnit (A * Bᴴ)) : IsUnit A ∧ IsUnit B := by
  have hdet : IsUnit (A.det * star B.det) := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul]
    exact (Matrix.isUnit_iff_isUnit_det _).mp h
  rw [IsUnit.mul_iff] at hdet
  exact ⟨(Matrix.isUnit_iff_isUnit_det A).mpr hdet.1,
    (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_star.mp hdet.2)⟩

private lemma isUnit_hankelMat_three_pred_of_odd {q : ℕ} {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} {n : ℕ} (hOdd : IsHausdorffPosDefOdd a b s n) :
    ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .three n') := fun n' hn ↦
  (hankelMat_three_posDef_of_odd hab (by omega) hOdd).isUnit

private lemma isUnit_hankelMat_four_pred_of_odd {q : ℕ} {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} {n : ℕ} (hOdd : IsHausdorffPosDefOdd a b s n) :
    ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .four n') := fun n' hn ↦
  (hankelMat_four_posDef_of_odd hab (by omega) hOdd).isUnit

end PrivateHelpers

section MainTheoremOdd

variable {q : ℕ}

/-- Diagonal `2q × 2q` scaling matrix `\mathfrak D^{(2n)}`. -/
noncomputable def frakDOdd {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  Matrix.fromBlocks (dOdd a b s n) 0 0 ((dOdd a b s n)ᴴ)⁻¹

/-- Definitional expansion of `frakDOdd`. -/
theorem frakDOdd_def {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    frakDOdd a b s n = Matrix.fromBlocks (dOdd a b s n) 0 0 ((dOdd a b s n)ᴴ)⁻¹ := rfl

private lemma conjTranspose_resolvent_hankel_one_inv_coupling_four (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH1 : IsUnit (hankelMat a b s .one n))
    (hH4p : ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .four n')) (z : ℂ) :
    (blockShiftResolvent n q (star z))ᴴ * (hankelMat a b s .one n)⁻¹ *
        (-((a : ℂ) • (uVec1 s n * (blockUnitVec n q)ᴴ)) -
          blockUnitVec n q * (uVec4 a s n)ᴴ) *
        sigmaMat a b s .four n =
      (1 - (a : ℂ) • (blockShift n q)ᴴ) * (blockShiftResolvent n q (star z))ᴴ *
        sigmaMat a b s .four n := by
  have hH1det : IsUnit (hankelMat a b s .one n).det := (Matrix.isUnit_iff_isUnit_det _).mp hH1
  have h361 := blockUnitVec_mul_conjTranspose_uVec4_add_hankel_one_mul_sigmaMat_four
    a b s hs hH4p
  have hcoup :
      (-((a : ℂ) • (uVec1 s n * (blockUnitVec n q)ᴴ)) -
          blockUnitVec n q * (uVec4 a s n)ᴴ) * sigmaMat a b s .four n =
        hankelMat a b s .one n * (1 - (a : ℂ) • (blockShift n q)ᴴ) *
          sigmaMat a b s .four n := by
    ext x y
    have he := congrFun (congrFun h361 x) y
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Matrix.mul_assoc] at he ⊢
    linear_combination -he
  have hcomm :
      (blockShiftResolvent n q (star z))ᴴ * (1 - (a : ℂ) • (blockShift n q)ᴴ) =
        (1 - (a : ℂ) • (blockShift n q)ᴴ) * (blockShiftResolvent n q (star z))ᴴ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.smul_mul, conjTranspose_blockShiftResolvent_mul_conjTranspose_blockShift]
  calc
    (blockShiftResolvent n q (star z))ᴴ * (hankelMat a b s .one n)⁻¹ *
          (-((a : ℂ) • (uVec1 s n * (blockUnitVec n q)ᴴ)) -
            blockUnitVec n q * (uVec4 a s n)ᴴ) *
          sigmaMat a b s .four n
        = (blockShiftResolvent n q (star z))ᴴ * (hankelMat a b s .one n)⁻¹ *
            (hankelMat a b s .one n * (1 - (a : ℂ) • (blockShift n q)ᴴ) *
              sigmaMat a b s .four n) := by
          rw [Matrix.mul_assoc ((blockShiftResolvent n q (star z))ᴴ * _), hcoup]
    _ = (blockShiftResolvent n q (star z))ᴴ * (1 - (a : ℂ) • (blockShift n q)ᴴ) *
          sigmaMat a b s .four n := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (hankelMat a b s .one n)⁻¹ (hankelMat a b s .one n),
            Matrix.nonsing_inv_mul _ hH1det, Matrix.one_mul]
    _ = (1 - (a : ℂ) • (blockShift n q)ᴴ) * (blockShiftResolvent n q (star z))ᴴ *
          sigmaMat a b s .four n := by rw [hcomm]

private lemma conjTranspose_resolvent_hankel_one_inv_coupling_three (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH1 : IsUnit (hankelMat a b s .one n))
    (hH3p : ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .three n')) (z : ℂ) :
    (blockShiftResolvent n q (star z))ᴴ * (hankelMat a b s .one n)⁻¹ *
        ((b : ℂ) • (uVec1 s n * (blockUnitVec n q)ᴴ) -
          blockUnitVec n q * (uVec3 b s n)ᴴ) *
        sigmaMat a b s .three n =
      -((1 - (b : ℂ) • (blockShift n q)ᴴ) * (blockShiftResolvent n q (star z))ᴴ *
        sigmaMat a b s .three n) := by
  have hH1det : IsUnit (hankelMat a b s .one n).det := (Matrix.isUnit_iff_isUnit_det _).mp hH1
  have h362 := blockUnitVec_mul_conjTranspose_uVec3_sub_hankel_one_mul_sigmaMat_three
    a b s hs hH3p
  have hcoup :
      ((b : ℂ) • (uVec1 s n * (blockUnitVec n q)ᴴ) -
          blockUnitVec n q * (uVec3 b s n)ᴴ) * sigmaMat a b s .three n =
        -(hankelMat a b s .one n * (1 - (b : ℂ) • (blockShift n q)ᴴ) *
          sigmaMat a b s .three n) := by
    ext x y
    have he := congrFun (congrFun h362 x) y
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      Matrix.mul_assoc] at he ⊢
    linear_combination -he
  have hcomm :
      (blockShiftResolvent n q (star z))ᴴ * (1 - (b : ℂ) • (blockShift n q)ᴴ) =
        (1 - (b : ℂ) • (blockShift n q)ᴴ) * (blockShiftResolvent n q (star z))ᴴ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.smul_mul, conjTranspose_blockShiftResolvent_mul_conjTranspose_blockShift]
  calc
    (blockShiftResolvent n q (star z))ᴴ * (hankelMat a b s .one n)⁻¹ *
          ((b : ℂ) • (uVec1 s n * (blockUnitVec n q)ᴴ) -
            blockUnitVec n q * (uVec3 b s n)ᴴ) *
          sigmaMat a b s .three n
        = (blockShiftResolvent n q (star z))ᴴ * (hankelMat a b s .one n)⁻¹ *
            (-(hankelMat a b s .one n * (1 - (b : ℂ) • (blockShift n q)ᴴ) *
              sigmaMat a b s .three n)) := by
          rw [Matrix.mul_assoc ((blockShiftResolvent n q (star z))ᴴ * _), hcoup]
    _ = -((blockShiftResolvent n q (star z))ᴴ * (1 - (b : ℂ) • (blockShift n q)ᴴ) *
          sigmaMat a b s .three n) := by
          rw [Matrix.mul_neg]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (hankelMat a b s .one n)⁻¹ (hankelMat a b s .one n),
            Matrix.nonsing_inv_mul _ hH1det, Matrix.one_mul]
    _ = -((1 - (b : ℂ) • (blockShift n q)ᴴ) * (blockShiftResolvent n q (star z))ᴴ *
          sigmaMat a b s .three n) := by rw [hcomm]

/-- Block `(1,1)` identity  in :
`(\widetilde\gamma_1^{(n)}(z) M^{(2n)} + \widetilde\delta_1^{(n)}(z)) d^{(2n)} = \alpha^{(2n)}(z)`.
Note that `IsGammaCondAt a b s n a` alone suffices. -/
theorem resAlphaOdd_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hOdd : IsHausdorffPosDefOdd a b s n)
    (hGa : IsGammaCondAt a b s n a) (z : ℂ) :
    (kovGamma a b s .one n z * matMOdd a b s n + kovDelta a b s .one n z) * dOdd a b s n =
      resAlphaOdd a b s n z := by
  have hH1 := (hankelMat_one_posDef_of_odd le_rfl hOdd).isUnit
  have hH4p := isUnit_hankelMat_four_pred_of_odd hab hOdd
  have hQ40hdet : IsUnit (polyQ a b s .four n 0)ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_polyQ_four_at_zero hab hs hOdd hGa)).star
  have hMd :
      matMOdd a b s n * dOdd a b s n =
        -((a : ℂ) • ((polyP a b s .four n 0)ᴴ * ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹)) := by
    rw [matMOdd_eq hab hs hOdd hGa, dOdd_def, Matrix.neg_mul, Matrix.smul_mul]
    congr 2
    calc
      (polyP a b s .four n 0)ᴴ * ((polyQ a b s .four n 0)ᴴ)⁻¹ *
            ((polyQ a b s .four n 0)ᴴ * ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹)
          = (polyP a b s .four n 0)ᴴ *
              (((polyQ a b s .four n 0)ᴴ)⁻¹ * (polyQ a b s .four n 0)ᴴ) *
              ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (polyP a b s .four n 0)ᴴ * ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hQ40hdet, Matrix.mul_one]
  have hcoup := conjTranspose_resolvent_hankel_one_inv_coupling_four a b s hs hH1 hH4p z
  have hu14 : (uVec1 s n)ᴴ * (1 - (a : ℂ) • (blockShift n q)ᴴ) =
      (uVec4 a s n)ᴴ * (blockShift n q)ᴴ := by
    rw [uVec1_def, uVec4_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      RCLike.star_def, conj_ofReal, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.smul_mul]
  have hRz : (1 - z • (blockShift n q)ᴴ) * (blockShiftResolvent n q (star z))ᴴ = 1 := by
    simp [RCLike.star_def]
  rw [Matrix.add_mul, Matrix.mul_assoc (kovGamma a b s .one n z), hMd, dOdd_def,
    ← Matrix.mul_assoc (kovDelta a b s .one n z), kovGamma_def, kovDelta_def, uVecR_one,
    conjTranspose_polyP_eval_zero, polyQ_four_eval_zero, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  calc
    z • ((uVec1 s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ * (hankelMat a b s .one n)⁻¹ *
            uVec1 s n) *
          -((a : ℂ) • (((blockUnitVec n q)ᴴ * sigmaMat a b s .four n) *
            ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹)) +
        (1 - z • ((uVec1 s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
            (hankelMat a b s .one n)⁻¹ * blockUnitVec n q)) *
          ((uVec4 a s n)ᴴ * sigmaMat a b s .four n) * ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹
        = (z • ((uVec1 s n)ᴴ * ((blockShiftResolvent n q (star z))ᴴ *
              (hankelMat a b s .one n)⁻¹ * (-((a : ℂ) • (uVec1 s n * (blockUnitVec n q)ᴴ)) -
                blockUnitVec n q * (uVec4 a s n)ᴴ) * sigmaMat a b s .four n)) +
            (uVec4 a s n)ᴴ * sigmaMat a b s .four n) *
          ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹ := by
          simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
            Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          ext x y
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
            smul_eq_mul]
          ring
    _ = (z • ((uVec4 a s n)ᴴ * (blockShift n q)ᴴ) +
            (uVec4 a s n)ᴴ * (1 - z • (blockShift n q)ᴴ)) *
          ((blockShiftResolvent n q (star z))ᴴ * sigmaMat a b s .four n) *
          ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹ := by
          have h2 :
              (uVec4 a s n)ᴴ * sigmaMat a b s .four n =
                (uVec4 a s n)ᴴ * (1 - z • (blockShift n q)ᴴ) *
                  (blockShiftResolvent n q (star z))ᴴ * sigmaMat a b s .four n := by
            rw [Matrix.mul_assoc (uVec4 a s n)ᴴ, hRz, Matrix.mul_one]
          rw [hcoup, Matrix.mul_assoc (1 - (a : ℂ) • (blockShift n q)ᴴ),
            ← Matrix.mul_assoc ((uVec1 s n)ᴴ), hu14, ← Matrix.smul_mul]
          conv_lhs =>
            lhs
            rhs
            rw [h2, Matrix.mul_assoc ((uVec4 a s n)ᴴ * (1 - z • (blockShift n q)ᴴ))]
          rw [← Matrix.add_mul]
    _ = (uVec4 a s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ * sigmaMat a b s .four n *
          ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹ := by
          have hlin :
              z • ((uVec4 a s n)ᴴ * (blockShift n q)ᴴ) +
                  (uVec4 a s n)ᴴ * (1 - z • (blockShift n q)ᴴ) =
                (uVec4 a s n)ᴴ := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
            abel
          rw [hlin]
          simp only [Matrix.mul_assoc]
    _ = resAlphaOdd a b s n z := by
          rw [← conjTranspose_polyQ_four, resAlphaOdd_def]

/-- Block `(2,1)` identity  in :
`(\widetilde\alpha_1^{(n)}(z) M^{(2n)} + \widetilde\beta_1^{(n)}(z)) d^{(2n)} = \gamma^{(2n)}(z)`.
Note that `IsGammaCondAt a b s n a` alone suffices. -/
theorem resGammaOdd_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hOdd : IsHausdorffPosDefOdd a b s n)
    (hGa : IsGammaCondAt a b s n a) (z : ℂ) :
    (kovAlpha a b s .one n z * matMOdd a b s n + kovBeta a b s .one n z) * dOdd a b s n =
      resGammaOdd a b s n z := by
  have hH1 := (hankelMat_one_posDef_of_odd le_rfl hOdd).isUnit
  have hH4p := isUnit_hankelMat_four_pred_of_odd hab hOdd
  have hQ40hdet : IsUnit (polyQ a b s .four n 0)ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_polyQ_four_at_zero hab hs hOdd hGa)).star
  have hMd :
      matMOdd a b s n * dOdd a b s n =
        -((a : ℂ) • ((polyP a b s .four n 0)ᴴ * ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹)) := by
    rw [matMOdd_eq hab hs hOdd hGa, dOdd_def, Matrix.neg_mul, Matrix.smul_mul]
    congr 2
    calc
      (polyP a b s .four n 0)ᴴ * ((polyQ a b s .four n 0)ᴴ)⁻¹ *
            ((polyQ a b s .four n 0)ᴴ * ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹)
          = (polyP a b s .four n 0)ᴴ *
              (((polyQ a b s .four n 0)ᴴ)⁻¹ * (polyQ a b s .four n 0)ᴴ) *
              ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (polyP a b s .four n 0)ᴴ * ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hQ40hdet, Matrix.mul_one]
  have hcoup := conjTranspose_resolvent_hankel_one_inv_coupling_four a b s hs hH1 hH4p z
  have hRz : (1 - z • (blockShift n q)ᴴ) * (blockShiftResolvent n q (star z))ᴴ = 1 := by
    simp [RCLike.star_def]
  rw [Matrix.add_mul, Matrix.mul_assoc (kovAlpha a b s .one n z), hMd, dOdd_def,
    ← Matrix.mul_assoc (kovBeta a b s .one n z), kovAlpha_def, kovBeta_def, uVecR_one,
    conjTranspose_polyP_eval_zero, polyQ_four_eval_zero, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  calc
    (1 + z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
            (hankelMat a b s .one n)⁻¹ * uVec1 s n)) *
          -((a : ℂ) • (((blockUnitVec n q)ᴴ * sigmaMat a b s .four n) *
            ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹)) +
        -(z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
            (hankelMat a b s .one n)⁻¹ * blockUnitVec n q)) *
          ((uVec4 a s n)ᴴ * sigmaMat a b s .four n) * ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹
        = (-((a : ℂ) • ((blockUnitVec n q)ᴴ * sigmaMat a b s .four n)) +
            z • ((blockUnitVec n q)ᴴ * ((blockShiftResolvent n q (star z))ᴴ *
              (hankelMat a b s .one n)⁻¹ * (-((a : ℂ) • (uVec1 s n * (blockUnitVec n q)ᴴ)) -
                blockUnitVec n q * (uVec4 a s n)ᴴ) * sigmaMat a b s .four n))) *
          ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹ := by
          simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
            Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          ext x y
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
            smul_eq_mul]
          ring
    _ = (-((a : ℂ) • ((blockUnitVec n q)ᴴ * (1 - z • (blockShift n q)ᴴ))) +
            z • ((blockUnitVec n q)ᴴ * (1 - (a : ℂ) • (blockShift n q)ᴴ))) *
          ((blockShiftResolvent n q (star z))ᴴ * sigmaMat a b s .four n) *
          ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹ := by
          have h2 :
              (blockUnitVec n q)ᴴ * sigmaMat a b s .four n =
                (blockUnitVec n q)ᴴ * (1 - z • (blockShift n q)ᴴ) *
                  (blockShiftResolvent n q (star z))ᴴ * sigmaMat a b s .four n := by
            rw [Matrix.mul_assoc (blockUnitVec n q)ᴴ, hRz, Matrix.mul_one]
          rw [hcoup]
          conv_lhs =>
            lhs
            lhs
            rw [h2, Matrix.mul_assoc ((blockUnitVec n q)ᴴ * (1 - z • (blockShift n q)ᴴ)),
              ← Matrix.smul_mul, ← Matrix.neg_mul]
          conv_lhs =>
            lhs
            rhs
            rw [Matrix.mul_assoc (1 - (a : ℂ) • (blockShift n q)ᴴ),
              ← Matrix.mul_assoc ((blockUnitVec n q)ᴴ), ← Matrix.smul_mul]
          rw [← Matrix.add_mul]
    _ = (z - (a : ℂ)) • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
          sigmaMat a b s .four n * ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹) := by
          have hlin :
              -((a : ℂ) • ((blockUnitVec n q)ᴴ * (1 - z • (blockShift n q)ᴴ))) +
                  z • ((blockUnitVec n q)ᴴ * (1 - (a : ℂ) • (blockShift n q)ᴴ)) =
                (z - (a : ℂ)) • (blockUnitVec n q)ᴴ := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
              Matrix.mul_smul]
            ext x y
            simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
              smul_eq_mul]
            ring
          rw [hlin, Matrix.smul_mul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
    _ = resGammaOdd a b s n z := by
          rw [← conjTranspose_polyP, resGammaOdd_def]

/-- Block `(1,2)` identity  in :
`(\widetilde\gamma_1^{(n)}(z) (I + M^{(2n)} N^{(2n)}) + \widetilde\delta_1^{(n)}(z) N^{(2n)})`
`((d^{(2n)})ᴴ)⁻¹ = \beta^{(2n)}(z)`. -/
theorem resBetaOdd_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hOdd : IsHausdorffPosDefOdd a b s n)
    (hGa : IsGammaCondAt a b s n a) (hGb : IsGammaCondAt a b s n b) (z : ℂ) :
    (kovGamma a b s .one n z * (1 + matMOdd a b s n * matNOdd a b s n) +
        kovDelta a b s .one n z * matNOdd a b s n) * ((dOdd a b s n)ᴴ)⁻¹ =
      resBetaOdd a b s n z := by
  have hH1 := (hankelMat_one_posDef_of_odd le_rfl hOdd).isUnit
  have hH3p := isUnit_hankelMat_three_pred_of_odd hab hOdd
  have hcoup := conjTranspose_resolvent_hankel_one_inv_coupling_three a b s hs hH1 hH3p z
  have hu13 : (uVec1 s n)ᴴ * (1 - (b : ℂ) • (blockShift n q)ᴴ) =
      -((uVec3 b s n)ᴴ * (blockShift n q)ᴴ) := by
    rw [uVec1_def, uVec3_def, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal, Matrix.neg_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, neg_neg]
    congr 1
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.smul_mul]
  have hRz : (1 - z • (blockShift n q)ᴴ) * (blockShiftResolvent n q (star z))ᴴ = 1 := by
    simp [RCLike.star_def]
  rw [Matrix.add_mul, Matrix.mul_assoc (kovGamma a b s .one n z),
    Matrix.mul_assoc (kovDelta a b s .one n z),
    one_add_matMOdd_mul_matNOdd_mul_inv_conjTranspose_dOdd hab hs hOdd hGa hGb,
    matNOdd_mul_inv_conjTranspose_dOdd hab hs hOdd hGa hGb,
    show (((b - a : ℝ)⁻¹ * b : ℝ) : ℂ) = (((b - a : ℝ)⁻¹ : ℝ) : ℂ) * (b : ℂ) by push_cast; ring,
    ← smul_smul, Matrix.mul_smul _ (((b - a : ℝ)⁻¹ : ℝ) : ℂ),
    Matrix.mul_smul _ (((b - a : ℝ)⁻¹ : ℝ) : ℂ), ← smul_add, kovGamma_def,
    kovDelta_def, uVecR_one, conjTranspose_polyP_eval_zero, conjTranspose_polyQ_three,
    blockShiftResolvent_zero, Matrix.conjTranspose_one, Matrix.mul_one, resBetaOdd_def]
  congr 1
  have h2 :
      (uVec3 b s n)ᴴ * sigmaMat a b s .three n =
        (uVec3 b s n)ᴴ * (1 - z • (blockShift n q)ᴴ) *
          (blockShiftResolvent n q (star z))ᴴ * sigmaMat a b s .three n := by
    rw [Matrix.mul_assoc (uVec3 b s n)ᴴ, hRz, Matrix.mul_one]
  calc
    z • ((uVec1 s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ * (hankelMat a b s .one n)⁻¹ *
            uVec1 s n) *
          ((b : ℂ) • (((blockUnitVec n q)ᴴ * sigmaMat a b s .three n) *
            ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹)) +
        (1 - z • ((uVec1 s n)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
            (hankelMat a b s .one n)⁻¹ * blockUnitVec n q)) *
          (((uVec3 b s n)ᴴ * sigmaMat a b s .three n) * ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹)
        = (z • ((uVec1 s n)ᴴ * ((blockShiftResolvent n q (star z))ᴴ *
              (hankelMat a b s .one n)⁻¹ * ((b : ℂ) • (uVec1 s n * (blockUnitVec n q)ᴴ) -
                blockUnitVec n q * (uVec3 b s n)ᴴ) * sigmaMat a b s .three n)) +
            (uVec3 b s n)ᴴ * sigmaMat a b s .three n) *
          ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹ := by
          simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          ext x y
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
    _ = (-(z • ((uVec1 s n)ᴴ * (1 - (b : ℂ) • (blockShift n q)ᴴ))) +
            (uVec3 b s n)ᴴ * (1 - z • (blockShift n q)ᴴ)) *
          ((blockShiftResolvent n q (star z))ᴴ * sigmaMat a b s .three n) *
          ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹ := by
          rw [hcoup, Matrix.mul_neg, smul_neg,
            Matrix.mul_assoc (1 - (b : ℂ) • (blockShift n q)ᴴ),
            ← Matrix.mul_assoc ((uVec1 s n)ᴴ), ← Matrix.smul_mul, ← Matrix.neg_mul]
          conv_lhs =>
            lhs
            rhs
            rw [h2, Matrix.mul_assoc ((uVec3 b s n)ᴴ * (1 - z • (blockShift n q)ᴴ))]
          rw [← Matrix.add_mul]
    _ = (z • ((uVec3 b s n)ᴴ * (blockShift n q)ᴴ) +
            (uVec3 b s n)ᴴ * (1 - z • (blockShift n q)ᴴ)) *
          ((blockShiftResolvent n q (star z))ᴴ * sigmaMat a b s .three n) *
          ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹ := by
          rw [hu13, smul_neg, neg_neg]
    _ = (polyQ a b s .three n (star z))ᴴ * ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹ := by
          have hlin :
              z • ((uVec3 b s n)ᴴ * (blockShift n q)ᴴ) +
                  (uVec3 b s n)ᴴ * (1 - z • (blockShift n q)ᴴ) =
                (uVec3 b s n)ᴴ := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
            abel
          rw [hlin, ← Matrix.mul_assoc (uVec3 b s n)ᴴ, ← conjTranspose_polyQ_three]

/-- Block `(2,2)` identity  in :
`(\widetilde\alpha_1^{(n)}(z) (I + M^{(2n)} N^{(2n)}) + \widetilde\beta_1^{(n)}(z) N^{(2n)})`
`((d^{(2n)})ᴴ)⁻¹ = \delta^{(2n)}(z)`. -/
theorem resDeltaOdd_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hOdd : IsHausdorffPosDefOdd a b s n)
    (hGa : IsGammaCondAt a b s n a) (hGb : IsGammaCondAt a b s n b) (z : ℂ) :
    (kovAlpha a b s .one n z * (1 + matMOdd a b s n * matNOdd a b s n) +
        kovBeta a b s .one n z * matNOdd a b s n) * ((dOdd a b s n)ᴴ)⁻¹ =
      resDeltaOdd a b s n z := by
  have hH1 := (hankelMat_one_posDef_of_odd le_rfl hOdd).isUnit
  have hH3p := isUnit_hankelMat_three_pred_of_odd hab hOdd
  have hcoup := conjTranspose_resolvent_hankel_one_inv_coupling_three a b s hs hH1 hH3p z
  have hRz : (1 - z • (blockShift n q)ᴴ) * (blockShiftResolvent n q (star z))ᴴ = 1 := by
    simp [RCLike.star_def]
  rw [Matrix.add_mul, Matrix.mul_assoc (kovAlpha a b s .one n z),
    Matrix.mul_assoc (kovBeta a b s .one n z),
    one_add_matMOdd_mul_matNOdd_mul_inv_conjTranspose_dOdd hab hs hOdd hGa hGb,
    matNOdd_mul_inv_conjTranspose_dOdd hab hs hOdd hGa hGb,
    show (((b - a : ℝ)⁻¹ * b : ℝ) : ℂ) = (((b - a : ℝ)⁻¹ : ℝ) : ℂ) * (b : ℂ) by push_cast; ring,
    ← smul_smul, Matrix.mul_smul _ (((b - a : ℝ)⁻¹ : ℝ) : ℂ),
    Matrix.mul_smul _ (((b - a : ℝ)⁻¹ : ℝ) : ℂ), ← smul_add, kovAlpha_def,
    kovBeta_def, uVecR_one, conjTranspose_polyP_eval_zero, conjTranspose_polyQ_three,
    blockShiftResolvent_zero, Matrix.conjTranspose_one, Matrix.mul_one, resDeltaOdd_def]
  congr 1
  have h2 :
      (blockUnitVec n q)ᴴ * sigmaMat a b s .three n =
        (blockUnitVec n q)ᴴ * (1 - z • (blockShift n q)ᴴ) *
          (blockShiftResolvent n q (star z))ᴴ * sigmaMat a b s .three n := by
    rw [Matrix.mul_assoc (blockUnitVec n q)ᴴ, hRz, Matrix.mul_one]
  calc
    (1 + z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
            (hankelMat a b s .one n)⁻¹ * uVec1 s n)) *
          ((b : ℂ) • (((blockUnitVec n q)ᴴ * sigmaMat a b s .three n) *
            ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹)) +
        -(z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
            (hankelMat a b s .one n)⁻¹ * blockUnitVec n q)) *
          (((uVec3 b s n)ᴴ * sigmaMat a b s .three n) * ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹)
        = ((b : ℂ) • ((blockUnitVec n q)ᴴ * sigmaMat a b s .three n) +
            z • ((blockUnitVec n q)ᴴ * ((blockShiftResolvent n q (star z))ᴴ *
              (hankelMat a b s .one n)⁻¹ * ((b : ℂ) • (uVec1 s n * (blockUnitVec n q)ᴴ) -
                blockUnitVec n q * (uVec3 b s n)ᴴ) * sigmaMat a b s .three n))) *
          ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹ := by
          simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.one_mul, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          ext x y
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
            smul_eq_mul]
          ring
    _ = ((b : ℂ) • ((blockUnitVec n q)ᴴ * (1 - z • (blockShift n q)ᴴ)) -
            z • ((blockUnitVec n q)ᴴ * (1 - (b : ℂ) • (blockShift n q)ᴴ))) *
          ((blockShiftResolvent n q (star z))ᴴ * sigmaMat a b s .three n) *
          ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹ := by
          rw [hcoup, Matrix.mul_neg, smul_neg]
          conv_lhs =>
            lhs
            lhs
            rw [h2, Matrix.mul_assoc ((blockUnitVec n q)ᴴ * (1 - z • (blockShift n q)ᴴ)),
              ← Matrix.smul_mul]
          conv_lhs =>
            lhs
            rhs
            rw [Matrix.mul_assoc (1 - (b : ℂ) • (blockShift n q)ᴴ),
              ← Matrix.mul_assoc ((blockUnitVec n q)ᴴ), ← Matrix.smul_mul, ← Matrix.neg_mul]
          rw [← Matrix.add_mul, ← sub_eq_add_neg]
    _ = ((b : ℂ) - z) • ((polyP a b s .three n (star z))ᴴ *
          ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹) := by
          have hlin :
              (b : ℂ) • ((blockUnitVec n q)ᴴ * (1 - z • (blockShift n q)ᴴ)) -
                  z • ((blockUnitVec n q)ᴴ * (1 - (b : ℂ) • (blockShift n q)ᴴ)) =
                ((b : ℂ) - z) • (blockUnitVec n q)ᴴ := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
              Matrix.mul_smul]
            ext x y
            simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
          rw [hlin, Matrix.smul_mul, Matrix.smul_mul,
            ← Matrix.mul_assoc (blockUnitVec n q)ᴴ, ← conjTranspose_polyP]

/-- Main odd-moment theorem:
`U^{(2n)}(z) = \mathfrak J_q V^{(2n)}(z) \mathfrak J_q \mathfrak D^{(2n)}`. -/
theorem resolventPointAOdd_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hOdd : IsHausdorffPosDefOdd a b s n)
    (hGa : IsGammaCondAt a b s n a) (hGb : IsGammaCondAt a b s n b) (z : ℂ) :
    resolventPointAOdd a b s n z =
      flipJ q * resolventZeroOdd a b s n z * flipJ q * frakDOdd a b s n := by
  have hCD :
      matCOdd a b s n * matDOdd a b s n =
        Matrix.fromBlocks (1 + matMOdd a b s n * matNOdd a b s n) (matMOdd a b s n)
          (matNOdd a b s n) 1 := by
    rw [matCOdd_def, matDOdd_def, Matrix.fromBlocks_multiply]
    simp
  have hVCD :
      resolventZeroOdd a b s n z =
        Matrix.fromBlocks
          (kovAlpha a b s .one n z * (1 + matMOdd a b s n * matNOdd a b s n) +
            kovBeta a b s .one n z * matNOdd a b s n)
          (kovAlpha a b s .one n z * matMOdd a b s n + kovBeta a b s .one n z)
          (kovGamma a b s .one n z * (1 + matMOdd a b s n * matNOdd a b s n) +
            kovDelta a b s .one n z * matNOdd a b s n)
          (kovGamma a b s .one n z * matMOdd a b s n + kovDelta a b s .one n z) := by
    rw [resolventZeroOdd_def, Matrix.mul_assoc, kovalishinaResolvent_eq_fromBlocks, hCD,
      Matrix.fromBlocks_multiply]
    simp
  rw [hVCD, flipJ_mul_fromBlocks_mul_flipJ, frakDOdd_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, zero_add]
  rw [resAlphaOdd_eq hab hs hOdd hGa z, resBetaOdd_eq hab hs hOdd hGa hGb z,
    resGammaOdd_eq hab hs hOdd hGa z, resDeltaOdd_eq hab hs hOdd hGa hGb z,
    resolventPointAOdd_def]

end MainTheoremOdd

section GammaSufficiency

variable {q : ℕ}

private lemma injective_one_sub_conjTranspose_blockShift_mul_sigmaMat (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (n : ℕ) (t : ℝ) :
    Function.Injective
      (((1 - (t : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s r n).mulVec) := by
  let M := (1 - (t : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s r n
  have hlast_shift : ∀ (i k : Fin q),
      ((blockShift n q)ᴴ * sigmaMat a b s r n) (Fin.last n, i) k = 0 := by
    intro i k
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    have hne : ¬((c : ℕ) = (Fin.last n : ℕ) + 1 ∧ y = i) := by
      have hc := c.isLt
      simp only [Fin.val_last]
      omega
    rw [Matrix.conjTranspose_apply, blockShift_apply,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), star_zero, zero_mul]
  have hlast_sigma : ∀ (i k : Fin q),
      sigmaMat a b s r n (Fin.last n, i) k = (1 : Matrix (Fin q) (Fin q) ℂ) i k := by
    intro i k
    cases n with
    | zero => simp [Fin.last]
    | succ n' => simp
  have hlast_M : ∀ (i k : Fin q), M (Fin.last n, i) k = (1 : Matrix (Fin q) (Fin q) ℂ) i k := by
    intro i k
    simp only [M, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, hlast_shift, mul_zero, sub_zero, hlast_sigma]
  have hcoord : ∀ (x : Fin q → ℂ) (i : Fin q), (M *ᵥ x) (Fin.last n, i) = x i := by
    intro x i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · simp [hlast_M]
    · intro k _ hki; simp [hlast_M, Matrix.one_apply_ne hki.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  intro x y hxy
  ext i
  have hi := congrFun hxy (Fin.last n, i)
  rwa [hcoord x i, hcoord y i] at hi

private lemma posDef_add_posSemidef_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hA : A.PosDef) (hB : B.PosSemidef) : IsUnit (A + B) :=
  (hA.add_posSemidef hB).isUnit

/-- Quadratic factorization at `a` (`0 ≤ a < b`):
`-(Q_{4,n}(0) * P_{4,n}(0)ᴴ) = ((1 - a T_nᴴ) \Sigma_{4,n})ᴴ H_{1,n} ((1 - a T_nᴴ) \Sigma_{4,n})`
`+ a (T_nᴴ \Sigma_{4,n})ᴴ H_{4,n} (T_nᴴ \Sigma_{4,n})`. -/
theorem neg_polyQ_four_zero_mul_conjTranspose_polyP_four_zero (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH4p : ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .four n')) :
    -(polyQ a b s .four n 0 * (polyP a b s .four n 0)ᴴ) =
      ((1 - (a : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s .four n)ᴴ *
          hankelMat a b s .one n *
          ((1 - (a : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s .four n) +
        (a : ℂ) • (((blockShift n q)ᴴ * sigmaMat a b s .four n)ᴴ *
          hankelMat a b s .four n * ((blockShift n q)ᴴ * sigmaMat a b s .four n)) := by
  have h361 := congrArg (· * sigmaMat a b s .four n)
    (congrArg Matrix.conjTranspose
      (blockUnitVec_mul_conjTranspose_uVec4_add_hankel_one_mul_sigmaMat_four a b s hs hH4p))
  simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, RCLike.star_def, conj_ofReal,
    (isHermitian_hankelMat a b s hs .one n).eq] at h361
  have hLHS :
      -(polyQ a b s .four n 0 * (polyP a b s .four n 0)ᴴ) =
        (sigmaMat a b s .four n)ᴴ *
          ((a : ℂ) • (blockUnitVec n q * (uVec1 s n)ᴴ) +
            (1 - (a : ℂ) • blockShift n q) * hankelMat a b s .one n) *
          sigmaMat a b s .four n := by
    rw [polyQ_four_eval_zero, conjTranspose_polyP_eval_zero]
    ext x y
    have h0 := congrFun (congrFun h361 x) y
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Matrix.mul_assoc] at h0 ⊢
    linear_combination -h0
  have hT4T :
      blockShift n q * hankelMat a b s .four n * (blockShift n q)ᴴ =
        blockUnitVec n q * (uVec1 s n)ᴴ +
          (1 - (a : ℂ) • blockShift n q) * hankelMat a b s .one n * (blockShift n q)ᴴ := by
    rw [blockShift_mul_hankelMat_four a b s hs n, Matrix.add_mul,
      Matrix.mul_assoc (blockUnitVec n q), ← Matrix.conjTranspose_mul (blockShift n q),
      ← uVec1_def]
  rw [hLHS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal,
    Matrix.conjTranspose_conjTranspose]
  calc
    (sigmaMat a b s .four n)ᴴ *
          ((a : ℂ) • (blockUnitVec n q * (uVec1 s n)ᴴ) +
            (1 - (a : ℂ) • blockShift n q) * hankelMat a b s .one n) *
          sigmaMat a b s .four n
        = (sigmaMat a b s .four n)ᴴ *
            ((1 - (a : ℂ) • blockShift n q) * hankelMat a b s .one n *
                (1 - (a : ℂ) • (blockShift n q)ᴴ) +
              (a : ℂ) • (blockShift n q * hankelMat a b s .four n * (blockShift n q)ᴴ)) *
            sigmaMat a b s .four n := by
          rw [hT4T, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, smul_add]
          congr 2
          abel
    _ = ((sigmaMat a b s .four n)ᴴ * (1 - (a : ℂ) • blockShift n q)) *
            hankelMat a b s .one n *
            ((1 - (a : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s .four n) +
          (a : ℂ) • (((sigmaMat a b s .four n)ᴴ * blockShift n q) *
            hankelMat a b s .four n * ((blockShift n q)ᴴ * sigmaMat a b s .four n)) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc]

/-- Positive-definiteness sufficiency for `IsGammaCondAt` at `a` when `0 ≤ a < b`:
if `IsHausdorffPosDefOdd a b s n` and `H_{4,n}.PosSemidef`, then `IsGammaCondAt a b s n a`. -/
theorem isGammaCondAt_left_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hOdd : IsHausdorffPosDefOdd a b s n) (hH4 : (hankelMat a b s .four n).PosSemidef) :
    IsGammaCondAt a b s n a := by
  have hH1 : (hankelMat a b s .one n).PosDef := hankelMat_one_posDef_of_odd le_rfl hOdd
  have hH4p := isUnit_hankelMat_four_pred_of_odd hab hOdd
  have hQ4a : IsUnit (polyQ a b s .four n (a : ℂ)) :=
    isUnit_polyQ_four_at_a_of_odd hab hs le_rfl hOdd
  have hTerm1 :
      (((1 - (a : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s .four n)ᴴ *
        hankelMat a b s .one n *
        ((1 - (a : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s .four n)).PosDef :=
    hH1.conjTranspose_mul_mul_same
      (injective_one_sub_conjTranspose_blockShift_mul_sigmaMat a b s .four n a)
  have hTerm2 :
      ((a : ℂ) • (((blockShift n q)ᴴ * sigmaMat a b s .four n)ᴴ *
        hankelMat a b s .four n * ((blockShift n q)ᴴ * sigmaMat a b s .four n))).PosSemidef :=
    (hH4.conjTranspose_mul_mul_same _).smul (Complex.zero_le_real.mpr ha)
  have hProdUnit : IsUnit (polyQ a b s .four n 0 * (polyP a b s .four n 0)ᴴ) := by
    have hNegUnit := posDef_add_posSemidef_isUnit hTerm1 hTerm2
    rw [← neg_polyQ_four_zero_mul_conjTranspose_polyP_four_zero a b s hs hH4p] at hNegUnit
    simpa using hNegUnit.neg
  have hQ40 : IsUnit (polyQ a b s .four n 0) :=
    (isUnit_pair_of_mul_conjTranspose hProdUnit).1
  rw [isGammaCondAt_iff,
    one_add_smul_blockUnitVec_resolvent_hankel_inv_uVec1_eq_polyQ_four a b s hs hH1 hH4p hQ4a]
  exact (isUnit_nonsing_inv hQ4a).mul hQ40

/-- Quadratic factorization at `b` (`0 ≤ a < b`):
`b • (Q_{3,n}(0) * P_{3,n}(0)ᴴ) = \widehat H_{3,n} +`
`((1 - b T_nᴴ) \Sigma_{3,n})ᴴ \widetilde H_{1,n} ((1 - b T_nᴴ) \Sigma_{3,n})`. -/
theorem smul_polyQ_three_zero_mul_conjTranspose_polyP_three_zero (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH3 : (hankelMat a b s .three n).PosDef) :
    (b : ℂ) • (polyQ a b s .three n 0 * (polyP a b s .three n 0)ᴴ) =
      hankelSchur a b s .three n +
        ((1 - (b : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s .three n)ᴴ *
          shiftedHankelMat a b s .one n *
          ((1 - (b : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s .three n) := by
  have hSchur :
      (sigmaMat a b s .three n)ᴴ * hankelMat a b s .three n * sigmaMat a b s .three n =
        hankelSchur a b s .three n := by
    rw [conjTranspose_sigmaMat_mul_hankelMat_mul_col a b s hs hH3]
    have hlast : (Matrix.of fun a₁ b₁ ↦ sigmaMat a b s .three n (Fin.last n, a₁) b₁) = 1 := by
      ext a₁ b₁
      cases n <;> simp
    rw [hlast, Matrix.mul_one]
  have hNull :
      (sigmaMat a b s .three n)ᴴ *
          (blockShift n q * (hankelMat a b s .three n * sigmaMat a b s .three n)) = 0 := by
    rw [blockShift_mul_hankelMat_mul_sigmaMat a b s hs hH3, Matrix.mul_zero]
  have hV672 :=
    smul_uVec_mul_conjTranspose_blockUnitVec_add_shiftedHankelMat_add_hankelMat_three a b s n
  have hShift :
      shiftedHankelMat a b s .one n * (1 - (b : ℂ) • (blockShift n q)ᴴ) =
        -hankelMat a b s .three n - (b : ℂ) • (uVec s n * (blockUnitVec n q)ᴴ) := by
    rw [← sub_eq_zero]
    ext x y
    have hv := congrFun (congrFun hV672 x) y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply] at hv ⊢
    linear_combination hv
  have hProd :
      (1 - (b : ℂ) • blockShift n q) *
          (shiftedHankelMat a b s .one n * (1 - (b : ℂ) • (blockShift n q)ᴴ)) =
        -hankelMat a b s .three n + (b : ℂ) • (blockShift n q * hankelMat a b s .three n) +
          (b : ℂ) • (uVec3 b s n * (blockUnitVec n q)ᴴ) := by
    rw [hShift, Matrix.mul_sub, Matrix.mul_neg, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_smul, ← Matrix.mul_assoc, uVec3_def, Matrix.neg_mul]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal, Matrix.conjTranspose_conjTranspose,
    ← hSchur, polyQ_three_eval_zero, conjTranspose_polyP_eval_zero]
  have hRHS :
      (sigmaMat a b s .three n)ᴴ * (1 - (b : ℂ) • blockShift n q) *
          shiftedHankelMat a b s .one n *
          ((1 - (b : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s .three n) =
        (sigmaMat a b s .three n)ᴴ *
          ((1 - (b : ℂ) • blockShift n q) *
            (shiftedHankelMat a b s .one n * (1 - (b : ℂ) • (blockShift n q)ᴴ))) *
          sigmaMat a b s .three n := by
    simp only [Matrix.mul_assoc]
  rw [hRHS, hProd]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc]
  rw [hNull, smul_zero, add_zero]
  abel_nf

/-- Positive-definiteness sufficiency for `IsGammaCondAt` at `b` when `0 ≤ a < b`:
if `IsHausdorffPosDefOdd a b s n`, `H_{3,n}.PosDef`, and `H_{4,n}.PosSemidef`, then
`IsGammaCondAt a b s n b`. -/
theorem isGammaCondAt_right_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hOdd : IsHausdorffPosDefOdd a b s n) (hH3 : (hankelMat a b s .three n).PosDef)
    (hH4 : (hankelMat a b s .four n).PosSemidef) :
    IsGammaCondAt a b s n b := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hH1 : (hankelMat a b s .one n).PosDef := hankelMat_one_posDef_of_odd le_rfl hOdd
  have hH3p := isUnit_hankelMat_three_pred_of_odd hab hOdd
  have hQ3b : IsUnit (polyQ a b s .three n (b : ℂ)) :=
    isUnit_polyQ_three_at_b_of_odd hab hs le_rfl hOdd
  have hHt1 : (shiftedHankelMat a b s .one n).PosSemidef := by
    have hsum :
        ((b - a : ℝ) : ℂ) • shiftedHankelMat a b s .one n =
          (a : ℂ) • hankelMat a b s .three n + (b : ℂ) • hankelMat a b s .four n :=
      sub_smul_shiftedHankelMat_one_eq a b s n
    have hRHS :
        ((a : ℂ) • hankelMat a b s .three n + (b : ℂ) • hankelMat a b s .four n).PosSemidef :=
      (hH3.posSemidef.smul (Complex.zero_le_real.mpr ha)).add
        (hH4.smul (Complex.zero_le_real.mpr hb.le))
    have hinv :
        shiftedHankelMat a b s .one n =
          (((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
            ((a : ℂ) • hankelMat a b s .three n + (b : ℂ) • hankelMat a b s .four n) := by
      rw [← hsum, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hba.ne', Complex.ofReal_one,
        one_smul]
    rw [hinv]
    exact hRHS.smul (Complex.zero_le_real.mpr (inv_pos.mpr hba).le)
  have hS3 : (hankelSchur a b s .three n).PosDef := hankelSchur_posDef_of_le hs le_rfl hH3
  have hSmulUnit : IsUnit ((b : ℂ) • (polyQ a b s .three n 0 * (polyP a b s .three n 0)ᴴ)) := by
    rw [smul_polyQ_three_zero_mul_conjTranspose_polyP_three_zero a b s hs hH3]
    exact posDef_add_posSemidef_isUnit hS3 (hHt1.conjTranspose_mul_mul_same _)
  have hProdUnit : IsUnit (polyQ a b s .three n 0 * (polyP a b s .three n 0)ᴴ) :=
    isUnit_of_smul_isUnit hSmulUnit
  have hQ30 : IsUnit (polyQ a b s .three n 0) :=
    (isUnit_pair_of_mul_conjTranspose hProdUnit).1
  rw [isGammaCondAt_iff,
    one_add_smul_blockUnitVec_resolvent_hankel_inv_uVec1_eq_polyQ_three a b s hs hH1 hH3p hQ3b]
  exact (isUnit_nonsing_inv hQ3b).mul hQ30

/-- Quadratic factorization at `b` (`a < b ≤ 0`):
`Q_{3,n}(0) * P_{3,n}(0)ᴴ = ((1 - b T_nᴴ) \Sigma_{3,n})ᴴ H_{1,n} ((1 - b T_nᴴ) \Sigma_{3,n})`
`+ (-b) (T_nᴴ \Sigma_{3,n})ᴴ H_{3,n} (T_nᴴ \Sigma_{3,n})`. -/
theorem polyQ_three_zero_mul_conjTranspose_polyP_three_zero (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH3p : ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .three n')) :
    polyQ a b s .three n 0 * (polyP a b s .three n 0)ᴴ =
      ((1 - (b : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s .three n)ᴴ *
          hankelMat a b s .one n *
          ((1 - (b : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s .three n) +
        (-(b : ℂ)) • (((blockShift n q)ᴴ * sigmaMat a b s .three n)ᴴ *
          hankelMat a b s .three n * ((blockShift n q)ᴴ * sigmaMat a b s .three n)) := by
  have h362 := congrArg (· * sigmaMat a b s .three n)
    (congrArg Matrix.conjTranspose
      (blockUnitVec_mul_conjTranspose_uVec3_sub_hankel_one_mul_sigmaMat_three a b s hs hH3p))
  simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, RCLike.star_def, conj_ofReal,
    (isHermitian_hankelMat a b s hs .one n).eq] at h362
  have hLHS :
      polyQ a b s .three n 0 * (polyP a b s .three n 0)ᴴ =
        (sigmaMat a b s .three n)ᴴ *
          ((b : ℂ) • (blockUnitVec n q * (uVec1 s n)ᴴ) +
            (1 - (b : ℂ) • blockShift n q) * hankelMat a b s .one n) *
          sigmaMat a b s .three n := by
    rw [polyQ_three_eval_zero, conjTranspose_polyP_eval_zero]
    ext x y
    have h0 := congrFun (congrFun h362 x) y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply, Matrix.mul_assoc] at h0 ⊢
    linear_combination h0
  have hT3T :
      blockShift n q * hankelMat a b s .three n * (blockShift n q)ᴴ =
        -(blockUnitVec n q * (uVec1 s n)ᴴ) -
          (1 - (b : ℂ) • blockShift n q) * hankelMat a b s .one n * (blockShift n q)ᴴ := by
    rw [blockShift_mul_hankelMat_three a b s hs n, Matrix.sub_mul, Matrix.neg_mul,
      Matrix.mul_assoc (blockUnitVec n q), ← Matrix.conjTranspose_mul (blockShift n q),
      ← uVec1_def]
  rw [hLHS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal,
    Matrix.conjTranspose_conjTranspose]
  calc
    (sigmaMat a b s .three n)ᴴ *
          ((b : ℂ) • (blockUnitVec n q * (uVec1 s n)ᴴ) +
            (1 - (b : ℂ) • blockShift n q) * hankelMat a b s .one n) *
          sigmaMat a b s .three n
        = (sigmaMat a b s .three n)ᴴ *
            ((1 - (b : ℂ) • blockShift n q) * hankelMat a b s .one n *
                (1 - (b : ℂ) • (blockShift n q)ᴴ) +
              (-(b : ℂ)) • (blockShift n q * hankelMat a b s .three n * (blockShift n q)ᴴ)) *
            sigmaMat a b s .three n := by
          rw [hT3T]
          congr 2
          ext x y
          simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.add_apply,
            Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
          ring
    _ = ((sigmaMat a b s .three n)ᴴ * (1 - (b : ℂ) • blockShift n q)) *
            hankelMat a b s .one n *
            ((1 - (b : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s .three n) +
          (-(b : ℂ)) • (((sigmaMat a b s .three n)ᴴ * blockShift n q) *
            hankelMat a b s .three n * ((blockShift n q)ᴴ * sigmaMat a b s .three n)) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc]

/-- Positive-definiteness sufficiency for `IsGammaCondAt` at `b` when `a < b ≤ 0`:
if `IsHausdorffPosDefOdd a b s n` and `H_{3,n}.PosSemidef`, then `IsGammaCondAt a b s n b`. -/
theorem isGammaCondAt_right_of_nonpos {a b : ℝ} (hb : b ≤ 0) (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hOdd : IsHausdorffPosDefOdd a b s n) (hH3 : (hankelMat a b s .three n).PosSemidef) :
    IsGammaCondAt a b s n b := by
  have hH1 : (hankelMat a b s .one n).PosDef := hankelMat_one_posDef_of_odd le_rfl hOdd
  have hH3p := isUnit_hankelMat_three_pred_of_odd hab hOdd
  have hQ3b : IsUnit (polyQ a b s .three n (b : ℂ)) :=
    isUnit_polyQ_three_at_b_of_odd hab hs le_rfl hOdd
  have hTerm1 :
      (((1 - (b : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s .three n)ᴴ *
        hankelMat a b s .one n *
        ((1 - (b : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s .three n)).PosDef :=
    hH1.conjTranspose_mul_mul_same
      (injective_one_sub_conjTranspose_blockShift_mul_sigmaMat a b s .three n b)
  have hTerm2 :
      ((-(b : ℂ)) • (((blockShift n q)ᴴ * sigmaMat a b s .three n)ᴴ *
        hankelMat a b s .three n * ((blockShift n q)ᴴ * sigmaMat a b s .three n))).PosSemidef := by
    have hnb : (0 : ℂ) ≤ -(b : ℂ) := by
      simpa using Complex.zero_le_real.mpr (neg_nonneg.mpr hb)
    exact (hH3.conjTranspose_mul_mul_same _).smul hnb
  have hProdUnit : IsUnit (polyQ a b s .three n 0 * (polyP a b s .three n 0)ᴴ) := by
    rw [polyQ_three_zero_mul_conjTranspose_polyP_three_zero a b s hs hH3p]
    exact posDef_add_posSemidef_isUnit hTerm1 hTerm2
  have hQ30 : IsUnit (polyQ a b s .three n 0) :=
    (isUnit_pair_of_mul_conjTranspose hProdUnit).1
  rw [isGammaCondAt_iff,
    one_add_smul_blockUnitVec_resolvent_hankel_inv_uVec1_eq_polyQ_three a b s hs hH1 hH3p hQ3b]
  exact (isUnit_nonsing_inv hQ3b).mul hQ30

/-- Quadratic factorization at `a` (`a < b ≤ 0`):
`a • (Q_{4,n}(0) * P_{4,n}(0)ᴴ) = \widehat H_{4,n} +`
`((1 - a T_nᴴ) \Sigma_{4,n})ᴴ (-\widetilde H_{1,n}) ((1 - a T_nᴴ) \Sigma_{4,n})`. -/
theorem smul_polyQ_four_zero_mul_conjTranspose_polyP_four_zero (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH4 : (hankelMat a b s .four n).PosDef) :
    (a : ℂ) • (polyQ a b s .four n 0 * (polyP a b s .four n 0)ᴴ) =
      hankelSchur a b s .four n +
        ((1 - (a : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s .four n)ᴴ *
          (-shiftedHankelMat a b s .one n) *
          ((1 - (a : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s .four n) := by
  have hSchur :
      (sigmaMat a b s .four n)ᴴ * hankelMat a b s .four n * sigmaMat a b s .four n =
        hankelSchur a b s .four n := by
    rw [conjTranspose_sigmaMat_mul_hankelMat_mul_col a b s hs hH4]
    have hlast : (Matrix.of fun a₁ b₁ ↦ sigmaMat a b s .four n (Fin.last n, a₁) b₁) = 1 := by
      ext a₁ b₁
      cases n <;> simp
    rw [hlast, Matrix.mul_one]
  have hNull :
      (sigmaMat a b s .four n)ᴴ *
          (blockShift n q * (hankelMat a b s .four n * sigmaMat a b s .four n)) = 0 := by
    rw [blockShift_mul_hankelMat_mul_sigmaMat a b s hs hH4, Matrix.mul_zero]
  have hV670 :=
    smul_uVec_mul_conjTranspose_blockUnitVec_add_shiftedHankelMat_sub_hankelMat_four a b s n
  have hShift :
      (-shiftedHankelMat a b s .one n) * (1 - (a : ℂ) • (blockShift n q)ᴴ) =
        -hankelMat a b s .four n + (a : ℂ) • (uVec s n * (blockUnitVec n q)ᴴ) := by
    rw [← sub_eq_zero]
    ext x y
    have hv := congrFun (congrFun hV670 x) y
    simp only [Matrix.neg_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hv ⊢
    linear_combination -hv
  have hProd :
      (1 - (a : ℂ) • blockShift n q) *
          ((-shiftedHankelMat a b s .one n) * (1 - (a : ℂ) • (blockShift n q)ᴴ)) =
        -hankelMat a b s .four n + (a : ℂ) • (blockShift n q * hankelMat a b s .four n) +
          (a : ℂ) • (uVec4 a s n * (blockUnitVec n q)ᴴ) := by
    rw [hShift, Matrix.mul_add, Matrix.mul_neg, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_smul, ← Matrix.mul_assoc, ← uVec4_def]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal, Matrix.conjTranspose_conjTranspose,
    ← hSchur, polyQ_four_eval_zero, conjTranspose_polyP_eval_zero]
  have hRHS :
      (sigmaMat a b s .four n)ᴴ * (1 - (a : ℂ) • blockShift n q) *
          (-shiftedHankelMat a b s .one n) *
          ((1 - (a : ℂ) • (blockShift n q)ᴴ) * sigmaMat a b s .four n) =
        (sigmaMat a b s .four n)ᴴ *
          ((1 - (a : ℂ) • blockShift n q) *
            ((-shiftedHankelMat a b s .one n) * (1 - (a : ℂ) • (blockShift n q)ᴴ))) *
          sigmaMat a b s .four n := by
    simp only [Matrix.mul_assoc]
  rw [hRHS, hProd]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc]
  rw [hNull, smul_zero, add_zero]
  abel_nf

/-- Positive-definiteness sufficiency for `IsGammaCondAt` at `a` when `a < b ≤ 0`:
if `IsHausdorffPosDefOdd a b s n`, `H_{3,n}.PosSemidef`, and `H_{4,n}.PosDef`, then
`IsGammaCondAt a b s n a`. -/
theorem isGammaCondAt_left_of_nonpos {a b : ℝ} (hb : b ≤ 0) (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hOdd : IsHausdorffPosDefOdd a b s n) (hH3 : (hankelMat a b s .three n).PosSemidef)
    (hH4 : (hankelMat a b s .four n).PosDef) :
    IsGammaCondAt a b s n a := by
  have ha : a < 0 := lt_of_lt_of_le hab hb
  have hba : 0 < b - a := sub_pos.mpr hab
  have hH1 : (hankelMat a b s .one n).PosDef := hankelMat_one_posDef_of_odd le_rfl hOdd
  have hH4p := isUnit_hankelMat_four_pred_of_odd hab hOdd
  have hQ4a : IsUnit (polyQ a b s .four n (a : ℂ)) :=
    isUnit_polyQ_four_at_a_of_odd hab hs le_rfl hOdd
  have hNegHt1 : (-shiftedHankelMat a b s .one n).PosSemidef := by
    have hsum :
        ((b - a : ℝ) : ℂ) • (-shiftedHankelMat a b s .one n) =
          (-(a : ℂ)) • hankelMat a b s .three n + (-(b : ℂ)) • hankelMat a b s .four n := by
      have h0 := congrArg Neg.neg (sub_smul_shiftedHankelMat_one_eq a b s n)
      rw [← smul_neg] at h0
      rw [h0, neg_add, ← neg_smul, ← neg_smul]
    have hna : (0 : ℂ) ≤ -(a : ℂ) := by
      simpa using Complex.zero_le_real.mpr (neg_nonneg.mpr ha.le)
    have hnb : (0 : ℂ) ≤ -(b : ℂ) := by
      simpa using Complex.zero_le_real.mpr (neg_nonneg.mpr hb)
    have hRHS :
        ((-(a : ℂ)) • hankelMat a b s .three n +
          (-(b : ℂ)) • hankelMat a b s .four n).PosSemidef :=
      (hH3.smul hna).add (hH4.posSemidef.smul hnb)
    have hinv :
        -shiftedHankelMat a b s .one n =
          (((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
            ((-(a : ℂ)) • hankelMat a b s .three n +
              (-(b : ℂ)) • hankelMat a b s .four n) := by
      rw [← hsum, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hba.ne', Complex.ofReal_one,
        one_smul]
    rw [hinv]
    exact hRHS.smul (Complex.zero_le_real.mpr (inv_pos.mpr hba).le)
  have hS4 : (hankelSchur a b s .four n).PosDef := hankelSchur_posDef_of_le hs le_rfl hH4
  have hSmulUnit : IsUnit ((a : ℂ) • (polyQ a b s .four n 0 * (polyP a b s .four n 0)ᴴ)) := by
    rw [smul_polyQ_four_zero_mul_conjTranspose_polyP_four_zero a b s hs hH4]
    exact posDef_add_posSemidef_isUnit hS4 (hNegHt1.conjTranspose_mul_mul_same _)
  have hProdUnit : IsUnit (polyQ a b s .four n 0 * (polyP a b s .four n 0)ᴴ) :=
    isUnit_of_smul_isUnit hSmulUnit
  have hQ40 : IsUnit (polyQ a b s .four n 0) :=
    (isUnit_pair_of_mul_conjTranspose hProdUnit).1
  rw [isGammaCondAt_iff,
    one_add_smul_blockUnitVec_resolvent_hankel_inv_uVec1_eq_polyQ_four a b s hs hH1 hH4p hQ4a]
  exact (isUnit_nonsing_inv hQ4a).mul hQ40

end GammaSufficiency

end Papers.arxiv_2210_00374
