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

public import Papers.arxiv_2210_00374.CouplingIdentities
public import Papers.arxiv_2210_00374.Kovalishina

import Mathlib.Tactic.Abel

/-!
# Odd-Moment Resolvent Matrices and Coupling Lemma

Definitions, unit-only `rem:Q0P0` symmetries, Remark `(i)` (repaired), Remark ,
and Lemma  for Section 4.2 ("Case of an odd number of moments") of
`arXiv:2210.00374`.

## Main declarations

- `Papers.arxiv_2210_00374.polyQ_mul_conjTranspose_polyP_of_isUnit` and
  `conjTranspose_polyP_zero_mul_inv_conjTranspose_polyQ_zero_of_isUnit`: unit-only `rem:Q0P0`
  identities valid for `r = 3, 4` at `j = n` under `IsHausdorffPosDefOdd`.
- `Papers.arxiv_2210_00374.IsGammaCondAt` ( at `a` and `b`),
  `gammaMat`, `matMOdd`, `matNOdd`, `matCOdd`, `matDOdd`, `resolventZeroOdd`.
- `Papers.arxiv_2210_00374.smul_gammaMat_eq_neg_inv_kovAlpha_mul_kovBeta`: repaired Remark `(i)`.
- `Papers.arxiv_2210_00374.resAlphaOdd`, `resBetaOdd`, `resGammaOdd`, `resDeltaOdd`,
  `resolventPointAOdd`.
- `Papers.arxiv_2210_00374.isUnit_polyQ_four_at_zero`, `isUnit_polyQ_three_at_zero`,
  `dOdd`.
- Lemma  (`gammaMat_at_a_eq`, `gammaMat_at_b_eq`, `isHermitian_gammaMat_at_a`,
  `isHermitian_gammaMat_at_b`, `matMOdd_eq`, `isUnit_sub_gamma_mul`, `matNOdd_eq`,
  `matNOdd_mul_inv_conjTranspose_dOdd`, `one_add_matMOdd_mul_matNOdd_mul_inv_conjTranspose_dOdd`).

## Source correspondence

- `TWO-submitted-2022-10-01.tex`:
  - Section 4.2 (lines 2098–2274): , , ,
    , , .

## Formalization Notes

- Assumption  states invertibility only at `a`; for `a < 0 < b`, `\Gamma_b` and
  Lemma  (`gammaMat_at_b_eq`, `matNOdd_eq`, etc.) additionally require
  `IsGammaCondAt` at `b`.
- Remark `(i)` (lines 2157–2158) omits the minus signs in
  `a \Gamma_a = -\widetilde\alpha_1^{(n)}(a)^{-1} \widetilde\beta_1^{(n)}(a)` and
  `b \Gamma_b = -\widetilde\alpha_1^{(n)}(b)^{-1} \widetilde\beta_1^{(n)}(b)`.
- In the proof of Lemma  (line 2253), the bracketed term should be
  `a P_{4,n}(0) Q_{3,n}(0)^* + b Q_{4,n}(0) P_{3,n}(0)^*`, and line 2259 writes `Q_{4,n}(a)^*`
  where `Q_{4,n}(a)` is required (matching ).
-/

@[expose] public section

open Complex Matrix
open scoped ComplexConjugate ComplexOrder

namespace Papers.arxiv_2210_00374

section RemQ0P0Unit

variable {q : ℕ}

private lemma isUnit_conjTranspose {A : Matrix (Fin q) (Fin q) ℂ} (hA : IsUnit A) :
    IsUnit Aᴴ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
  exact ((Matrix.isUnit_iff_isUnit_det A).mp hA).star

private lemma isUnit_nonsing_inv {A : Matrix (Fin q) (Fin q) ℂ} (hA : IsUnit A) :
    IsUnit A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  exact ⟨⟨A⁻¹, A, Matrix.nonsing_inv_mul A hdet, Matrix.mul_nonsing_inv A hdet⟩, rfl⟩

private lemma isUnit_smul {c : ℂ} (hc : c ≠ 0) {A : Matrix (Fin q) (Fin q) ℂ} (hA : IsUnit A) :
    IsUnit (c • A) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  refine ⟨⟨c • A, c⁻¹ • A⁻¹, ?_, ?_⟩, rfl⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv A hdet]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul A hdet]

private lemma isUnit_hankelMat_three_pred_of_odd {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} {n : ℕ} (hOdd : IsHausdorffPosDefOdd a b s n) :
    ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .three n') := fun n' hn ↦
  (hankelMat_three_posDef_of_odd hab (by omega) hOdd).isUnit

private lemma isUnit_hankelMat_four_pred_of_odd {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} {n : ℕ} (hOdd : IsHausdorffPosDefOdd a b s n) :
    ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .four n') := fun n' hn ↦
  (hankelMat_four_posDef_of_odd hab (by omega) hOdd).isUnit

private lemma blockShiftResolvent_mul_hankelMat_mul_sigmaMat_of_isUnit (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) {r : MomentKind} {j : ℕ}
    (hHpred : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s r j')) (w : ℂ) :
    blockShiftResolvent j q w * (hankelMat a b s r j * sigmaMat a b s r j) =
      hankelMat a b s r j * sigmaMat a b s r j := by
  have h1 := blockShiftResolvent_mul_one_sub_smul j q w
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, sub_eq_iff_eq_add] at h1
  have h2 := congrArg (· * (hankelMat a b s r j * sigmaMat a b s r j)) h1
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc _ (blockShift j q),
    blockShift_mul_hankelMat_mul_sigmaMat_of_isUnit a b s j hHpred, Matrix.mul_zero, smul_zero,
    add_zero] at h2
  exact h2

private lemma conjTranspose_sigmaMat_mul_hankelMat_mul_conjTranspose_resolvent_of_isUnit
    (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    {r : MomentKind} {j : ℕ}
    (hHpred : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s r j')) (z : ℂ) :
    (sigmaMat a b s r j)ᴴ * hankelMat a b s r j * (blockShiftResolvent j q (star z))ᴴ =
      (sigmaMat a b s r j)ᴴ * hankelMat a b s r j := by
  have h := congrArg Matrix.conjTranspose
    (blockShiftResolvent_mul_hankelMat_mul_sigmaMat_of_isUnit a b s hHpred (star z))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (isHermitian_hankelMat a b s hs r j).eq] at h
  simpa only [Matrix.mul_assoc] using h

private lemma conjTranspose_sigmaMat_mul_resolvent_mul_hankel_comm_of_isUnit (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    {r : MomentKind} {j : ℕ}
    (hHpred : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s r j')) (z : ℂ) :
    (sigmaMat a b s r j)ᴴ * blockShiftResolvent j q z *
        (hankelMat a b s r j * (blockShift j q)ᴴ - blockShift j q * hankelMat a b s r j) *
        (blockShiftResolvent j q (star z))ᴴ * sigmaMat a b s r j =
      0 := by
  by_cases hz : z = 0
  · subst hz
    have hT : (sigmaMat a b s r j)ᴴ * hankelMat a b s r j * (blockShift j q)ᴴ = 0 := by
      have h := congrArg Matrix.conjTranspose
        (blockShift_mul_hankelMat_mul_sigmaMat_of_isUnit a b s j hHpred)
      rw [Matrix.conjTranspose_zero, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        (isHermitian_hankelMat a b s hs r j).eq] at h
      simpa only [Matrix.mul_assoc] using h
    simp only [star_zero, blockShiftResolvent_zero, Matrix.mul_one, Matrix.conjTranspose_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc ((sigmaMat a b s r j)ᴴ), hT,
      Matrix.zero_mul, Matrix.mul_assoc ((sigmaMat a b s r j)ᴴ),
      Matrix.mul_assoc (blockShift j q) (hankelMat a b s r j),
      blockShift_mul_hankelMat_mul_sigmaMat_of_isUnit a b s j hHpred, Matrix.mul_zero, sub_self]
  · refine smul_right_injective _ hz ?_
    dsimp only
    rw [smul_zero]
    have hmid :
        z • (hankelMat a b s r j * (blockShift j q)ᴴ - blockShift j q * hankelMat a b s r j) =
          (1 - z • blockShift j q) * hankelMat a b s r j -
            hankelMat a b s r j * (1 - z • (blockShift j q)ᴴ) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_smul, smul_sub]
      abel
    have hR2 : (1 - z • (blockShift j q)ᴴ) * (blockShiftResolvent j q (star z))ᴴ = 1 := by
      simp [RCLike.star_def]
    calc
      z • ((sigmaMat a b s r j)ᴴ * blockShiftResolvent j q z *
            (hankelMat a b s r j * (blockShift j q)ᴴ - blockShift j q * hankelMat a b s r j) *
            (blockShiftResolvent j q (star z))ᴴ * sigmaMat a b s r j)
          = (sigmaMat a b s r j)ᴴ * blockShiftResolvent j q z *
              ((1 - z • blockShift j q) * hankelMat a b s r j -
                hankelMat a b s r j * (1 - z • (blockShift j q)ᴴ)) *
              (blockShiftResolvent j q (star z))ᴴ * sigmaMat a b s r j := by
            rw [← Matrix.smul_mul z _ (sigmaMat a b s r j),
              ← Matrix.smul_mul z _ (blockShiftResolvent j q (star z))ᴴ,
              ← Matrix.mul_smul ((sigmaMat a b s r j)ᴴ * blockShiftResolvent j q z) z, hmid]
      _ = (sigmaMat a b s r j)ᴴ * (blockShiftResolvent j q z * (1 - z • blockShift j q)) *
              hankelMat a b s r j * (blockShiftResolvent j q (star z))ᴴ * sigmaMat a b s r j -
            (sigmaMat a b s r j)ᴴ * blockShiftResolvent j q z * hankelMat a b s r j *
              ((1 - z • (blockShift j q)ᴴ) * (blockShiftResolvent j q (star z))ᴴ) *
              sigmaMat a b s r j := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
            simp only [Matrix.mul_assoc]
      _ = 0 := by
            rw [blockShiftResolvent_mul_one_sub_smul, Matrix.mul_one, hR2, Matrix.mul_one,
              conjTranspose_sigmaMat_mul_hankelMat_mul_conjTranspose_resolvent_of_isUnit
                a b s hs hHpred z,
              Matrix.mul_assoc ((sigmaMat a b s r j)ᴴ * blockShiftResolvent j q z),
              Matrix.mul_assoc ((sigmaMat a b s r j)ᴴ) (blockShiftResolvent j q z),
              blockShiftResolvent_mul_hankelMat_mul_sigmaMat_of_isUnit a b s hHpred,
              ← Matrix.mul_assoc ((sigmaMat a b s r j)ᴴ), sub_self]

private lemma polyQ_mul_conjTranspose_polyP_of_comm {a b : ℝ} {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    {r : MomentKind} {j : ℕ} (z : ℂ) (u₁ u₂ : Matrix (Fin (j + 1) × Fin q) (Fin q) ℂ)
    (hcomm : hankelMat a b s r j * (blockShift j q)ᴴ - blockShift j q * hankelMat a b s r j =
      u₁ * (blockUnitVec j q)ᴴ - blockUnitVec j q * u₂ᴴ)
    (hzero : (sigmaMat a b s r j)ᴴ * blockShiftResolvent j q z *
        (hankelMat a b s r j * (blockShift j q)ᴴ - blockShift j q * hankelMat a b s r j) *
        (blockShiftResolvent j q (star z))ᴴ * sigmaMat a b s r j = 0) :
    ((sigmaMat a b s r j)ᴴ * blockShiftResolvent j q z * u₁) *
        ((blockUnitVec j q)ᴴ * (blockShiftResolvent j q (star z))ᴴ * sigmaMat a b s r j) =
      ((sigmaMat a b s r j)ᴴ * blockShiftResolvent j q z * blockUnitVec j q) *
        (u₂ᴴ * (blockShiftResolvent j q (star z))ᴴ * sigmaMat a b s r j) := by
  rw [← sub_eq_zero]
  have hdiff :
      ((sigmaMat a b s r j)ᴴ * blockShiftResolvent j q z * u₁) *
          ((blockUnitVec j q)ᴴ * (blockShiftResolvent j q (star z))ᴴ * sigmaMat a b s r j) -
        ((sigmaMat a b s r j)ᴴ * blockShiftResolvent j q z * blockUnitVec j q) *
          (u₂ᴴ * (blockShiftResolvent j q (star z))ᴴ * sigmaMat a b s r j) =
        (sigmaMat a b s r j)ᴴ * blockShiftResolvent j q z *
          (u₁ * (blockUnitVec j q)ᴴ - blockUnitVec j q * u₂ᴴ) *
          (blockShiftResolvent j q (star z))ᴴ * sigmaMat a b s r j := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  rw [hdiff, ← hcomm, hzero]

/-- Symmetry identity assuming only Hermitian moments and invertibility of
`H_{r,n-1}` when `n ≥ 1`:
`Q_{r,n}(z) * P_{r,n}(\bar z)ᴴ = P_{r,n}(z) * Q_{r,n}(\bar z)ᴴ`. -/
theorem polyQ_mul_conjTranspose_polyP_of_isUnit (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) {r : MomentKind} {n : ℕ}
    (hHpred : ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s r n')) (z : ℂ) :
    polyQ a b s r n z * (polyP a b s r n (star z))ᴴ =
      polyP a b s r n z * (polyQ a b s r n (star z))ᴴ := by
  have hcomm := conjTranspose_sigmaMat_mul_resolvent_mul_hankel_comm_of_isUnit a b s hs hHpred z
  cases r with
  | one =>
    have h78 := hankelMat_mul_conjTranspose_blockShift_sub a b s hs .one n
    rw [uVecR_one] at h78
    rw [polyQ_one, conjTranspose_polyP, polyP_def, conjTranspose_polyQ_one, Matrix.neg_mul,
      Matrix.mul_neg]
    exact congrArg Neg.neg
      (polyQ_mul_conjTranspose_polyP_of_comm z (uVec1 s n) (uVec1 s n) h78 hcomm)
  | two =>
    have h78 := hankelMat_two_mul_conjTranspose_blockShift_sub_uVec2 a b s hs n z
    rw [polyQ_two, conjTranspose_polyP, polyP_def, conjTranspose_polyQ_two, Matrix.neg_mul,
      Matrix.mul_neg]
    exact congrArg Neg.neg
      (polyQ_mul_conjTranspose_polyP_of_comm z (uVec2 a b s n z) (uVec2 a b s n (star z))
        h78 hcomm)
  | three =>
    have h78 := hankelMat_mul_conjTranspose_blockShift_sub a b s hs .three n
    rw [uVecR_three] at h78
    rw [polyQ_three, conjTranspose_polyP, polyP_def, conjTranspose_polyQ_three]
    exact polyQ_mul_conjTranspose_polyP_of_comm z (uVec3 b s n) (uVec3 b s n) h78 hcomm
  | four =>
    have h78 := hankelMat_mul_conjTranspose_blockShift_sub a b s hs .four n
    rw [uVecR_four] at h78
    rw [polyQ_four, conjTranspose_polyP, polyP_def, conjTranspose_polyQ_four]
    exact polyQ_mul_conjTranspose_polyP_of_comm z (uVec4 a s n) (uVec4 a s n) h78 hcomm

/-- Inverse commutation corollary of  at `z = 0` requiring only Hermitian
moments, invertibility of `H_{r,n-1}` when `n ≥ 1`, and invertibility of `Q_{r,n}(0)`:
`P_{r,n}(0)ᴴ * (Q_{r,n}(0)ᴴ)⁻¹ = Q_{r,n}(0)⁻¹ * P_{r,n}(0)`. -/
theorem conjTranspose_polyP_zero_mul_inv_conjTranspose_polyQ_zero_of_isUnit (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {r : MomentKind} {n : ℕ}
    (hHpred : ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s r n'))
    (hQ : IsUnit (polyQ a b s r n 0)) :
    (polyP a b s r n 0)ᴴ * ((polyQ a b s r n 0)ᴴ)⁻¹ =
      (polyQ a b s r n 0)⁻¹ * polyP a b s r n 0 := by
  have hQdet : IsUnit (polyQ a b s r n 0).det := (Matrix.isUnit_iff_isUnit_det _).mp hQ
  have hQhdet : IsUnit (polyQ a b s r n 0)ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hQdet.star
  have hz := polyQ_mul_conjTranspose_polyP_of_isUnit a b s hs hHpred 0
  rw [star_zero] at hz
  have h0 := congrArg (fun M ↦ (polyQ a b s r n 0)⁻¹ * M * ((polyQ a b s r n 0)ᴴ)⁻¹) hz
  rw [← Matrix.mul_assoc ((polyQ a b s r n 0)⁻¹), Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQhdet, Matrix.mul_one] at h0
  exact h0

end RemQ0P0Unit

section OddDefinitions

/-- Invertibility assumption `(\Gamma_t)` at boundary point `t : ℝ` ( at `a`
and its symmetric counterpart at `b`):
`I + t v_nᴴ R_n(t)ᴴ H_{1,n}⁻¹ u_{1,n}` is invertible. -/
def IsGammaCondAt {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (t : ℝ) :
    Prop :=
  IsUnit (1 + (t : ℂ) • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (t : ℂ))ᴴ *
    (hankelMat a b s .one n)⁻¹ * uVec1 s n))

/-- Definitional characterization of `IsGammaCondAt`. -/
theorem isGammaCondAt_iff {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (t : ℝ) :
    IsGammaCondAt a b s n t ↔
      IsUnit (1 + (t : ℂ) • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (t : ℂ))ᴴ *
        (hankelMat a b s .one n)⁻¹ * uVec1 s n)) := Iff.rfl

/-- Equivalence between `IsGammaCondAt a b s n t` and invertibility of the Kovalishina block
`\widetilde\alpha_1^{(n)}(t)`. -/
theorem isGammaCondAt_iff_isUnit_kovAlpha {q : ℕ} (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (t : ℝ) :
    IsGammaCondAt a b s n t ↔ IsUnit (kovAlpha a b s .one n (t : ℂ)) := by
  rw [isGammaCondAt_iff, kovAlpha_def, RCLike.star_def, conj_ofReal, uVecR_one]

/-- Boundary matrix `\Gamma_t` ( for `t = a`,  for `t = b`):
`\Gamma_t = (I + t v_nᴴ R_n(t)ᴴ H_{1,n}⁻¹ u_{1,n})⁻¹ v_nᴴ R_n(t)ᴴ H_{1,n}⁻¹ v_n`. -/
noncomputable def gammaMat {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (t : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  (1 + (t : ℂ) • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (t : ℂ))ᴴ *
      (hankelMat a b s .one n)⁻¹ * uVec1 s n))⁻¹ *
    ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (t : ℂ))ᴴ *
      (hankelMat a b s .one n)⁻¹ * blockUnitVec n q)

/-- Definitional expansion of `gammaMat`. -/
theorem gammaMat_def {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (t : ℝ) :
    gammaMat a b s n t =
      (1 + (t : ℂ) • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (t : ℂ))ᴴ *
          (hankelMat a b s .one n)⁻¹ * uVec1 s n))⁻¹ *
        ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (t : ℂ))ᴴ *
          (hankelMat a b s .one n)⁻¹ * blockUnitVec n q) := rfl

/-- Auxiliary matrix `M^{(2n)} = a \Gamma_a`. -/
noncomputable def matMOdd {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    Matrix (Fin q) (Fin q) ℂ :=
  (a : ℂ) • gammaMat a b s n a

/-- Definitional expansion of `matMOdd`. -/
theorem matMOdd_def {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    matMOdd a b s n = (a : ℂ) • gammaMat a b s n a := rfl

/-- Auxiliary matrix `N^{(2n)} = (b \Gamma_b - a \Gamma_a)⁻¹`. -/
noncomputable def matNOdd {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    Matrix (Fin q) (Fin q) ℂ :=
  ((b : ℂ) • gammaMat a b s n b - (a : ℂ) • gammaMat a b s n a)⁻¹

/-- Definitional expansion of `matNOdd`. -/
theorem matNOdd_def {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    matNOdd a b s n = ((b : ℂ) • gammaMat a b s n b - (a : ℂ) • gammaMat a b s n a)⁻¹ := rfl

/-- Upper-triangular `2q × 2q` transformation matrix `C_1^{(2n)}`. -/
noncomputable def matCOdd {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  Matrix.fromBlocks 1 (matMOdd a b s n) 0 1

/-- Definitional expansion of `matCOdd`. -/
theorem matCOdd_def {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    matCOdd a b s n = Matrix.fromBlocks 1 (matMOdd a b s n) 0 1 := rfl

/-- Lower-triangular `2q × 2q` transformation matrix `D_1^{(2n)}`. -/
noncomputable def matDOdd {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  Matrix.fromBlocks 1 0 (matNOdd a b s n) 1

/-- Definitional expansion of `matDOdd`. -/
theorem matDOdd_def {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    matDOdd a b s n = Matrix.fromBlocks 1 0 (matNOdd a b s n) 1 := rfl

/-- First auxiliary resolvent matrix `V^{(2n)}(z) = \widetilde V_1^{(n)}(z) C_1^{(2n)}
D_1^{(2n)}`. -/
noncomputable def resolventZeroOdd {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) (z : ℂ) : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  kovalishinaResolvent a b s .one n z * matCOdd a b s n * matDOdd a b s n

/-- Definitional expansion of `resolventZeroOdd`. -/
theorem resolventZeroOdd_def {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (z : ℂ) :
    resolventZeroOdd a b s n z =
      kovalishinaResolvent a b s .one n z * matCOdd a b s n * matDOdd a b s n := rfl

/-- Cleared-denominator Remark `(i)` identity:
`\widetilde\alpha_1^{(n)}(t) (t \Gamma_t) = -\widetilde\beta_1^{(n)}(t)`. -/
theorem kovAlpha_mul_smul_gammaMat_eq_neg_kovBeta {q : ℕ} (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (t : ℝ) (hGt : IsGammaCondAt a b s n t) :
    kovAlpha a b s .one n (t : ℂ) * ((t : ℂ) • gammaMat a b s n t) =
      -kovBeta a b s .one n (t : ℂ) := by
  have hAlpha : IsUnit (kovAlpha a b s .one n (t : ℂ)) :=
    (isGammaCondAt_iff_isUnit_kovAlpha a b s n t).mp hGt
  have hdet : IsUnit (kovAlpha a b s .one n (t : ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hAlpha
  rw [gammaMat_def, kovAlpha_def, kovBeta_def, RCLike.star_def, conj_ofReal, uVecR_one,
    Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (by
      simpa [kovAlpha_def, RCLike.star_def, conj_ofReal, uVecR_one] using hdet),
    Matrix.one_mul, neg_neg]

/-- Repaired Remark `(i)` (lines 2157–2158): since `\widetilde\beta_1^{(n)}(t)` carries a minus
sign, `t \Gamma_t = -\widetilde\alpha_1^{(n)}(t)^{-1} \widetilde\beta_1^{(n)}(t)` (rather than
`+\widetilde\alpha_1^{(n)}(t)^{-1} \widetilde\beta_1^{(n)}(t)`). -/
theorem smul_gammaMat_eq_neg_inv_kovAlpha_mul_kovBeta {q : ℕ} (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (t : ℝ) (hGt : IsGammaCondAt a b s n t) :
    (t : ℂ) • gammaMat a b s n t =
      -((kovAlpha a b s .one n (t : ℂ))⁻¹ * kovBeta a b s .one n (t : ℂ)) := by
  have hAlpha : IsUnit (kovAlpha a b s .one n (t : ℂ)) :=
    (isGammaCondAt_iff_isUnit_kovAlpha a b s n t).mp hGt
  have hdet : IsUnit (kovAlpha a b s .one n (t : ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hAlpha
  have h := congrArg ((kovAlpha a b s .one n (t : ℂ))⁻¹ * ·)
    (kovAlpha_mul_smul_gammaMat_eq_neg_kovBeta a b s n t hGt)
  rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.mul_neg] at h

/-- Necessity of the minus sign in Remark `(i)`: for `n = 0`, `q ≥ 1`, `t ≠ 0`, and positive
definite `s 0`, `t \Gamma_t ≠ \widetilde\alpha_1^{(0)}(t)^{-1} \widetilde\beta_1^{(0)}(t)`. -/
theorem smul_gammaMat_ne_inv_kovAlpha_mul_kovBeta_of_zero {q : ℕ} (hq : 0 < q) (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hPos : (s 0).PosDef) {t : ℝ} (ht : t ≠ 0) :
    (t : ℂ) • gammaMat a b s 0 t ≠
      (kovAlpha a b s .one 0 (t : ℂ))⁻¹ * kovBeta a b s .one 0 (t : ℂ) := by
  have hGt : IsGammaCondAt a b s 0 t := by
    rw [isGammaCondAt_iff, uVec1_zero, Matrix.mul_zero, smul_zero, add_zero]
    exact isUnit_one
  intro heq
  rw [smul_gammaMat_eq_neg_inv_kovAlpha_mul_kovBeta a b s 0 t hGt] at heq
  have hzero :
      (2 : ℂ) • ((kovAlpha a b s .one 0 (t : ℂ))⁻¹ * kovBeta a b s .one 0 (t : ℂ)) = 0 := by
    rw [two_smul]
    calc
      (kovAlpha a b s .one 0 (t : ℂ))⁻¹ * kovBeta a b s .one 0 (t : ℂ) +
          (kovAlpha a b s .one 0 (t : ℂ))⁻¹ * kovBeta a b s .one 0 (t : ℂ)
          = -((kovAlpha a b s .one 0 (t : ℂ))⁻¹ * kovBeta a b s .one 0 (t : ℂ)) +
              (kovAlpha a b s .one 0 (t : ℂ))⁻¹ * kovBeta a b s .one 0 (t : ℂ) := by
            nth_rw 1 [← heq]
      _ = 0 := neg_add_cancel _
  have hbeta : kovBeta a b s .one 0 (t : ℂ) = 0 := by
    have h2 : (kovAlpha a b s .one 0 (t : ℂ))⁻¹ * kovBeta a b s .one 0 (t : ℂ) = 0 :=
      smul_right_injective (Matrix (Fin q) (Fin q) ℂ) (two_ne_zero' ℂ) (by simpa using hzero)
    have hAlpha : IsUnit (kovAlpha a b s .one 0 (t : ℂ)) :=
      (isGammaCondAt_iff_isUnit_kovAlpha a b s 0 t).mp hGt
    have hdet : IsUnit (kovAlpha a b s .one 0 (t : ℂ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hAlpha
    have h3 := congrArg (kovAlpha a b s .one 0 (t : ℂ) * ·) h2
    rwa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.mul_zero] at h3
  rw [kovBeta_def, blockShiftResolvent_zero_idx, Matrix.conjTranspose_one, Matrix.mul_one,
    neg_eq_zero] at hbeta
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hquad : (blockUnitVec 0 q)ᴴ * (hankelMat a b s .one 0)⁻¹ * blockUnitVec 0 q = 0 :=
    smul_right_injective _ htC (by simpa using hbeta)
  have hH0 : (hankelMat a b s .one 0).PosDef := by
    have heq0 : hankelMat a b s .one 0 = blockUnitVec 0 q * s 0 * (blockUnitVec 0 q)ᴴ := by
      ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
      obtain rfl : r₁ = 0 := Fin.ext (by omega)
      obtain rfl : c₁ = 0 := Fin.ext (by omega)
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      simp only [hankelMat_apply, Fin.val_zero, add_zero, momentSeq_one, blockUnitVec_zero_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single a₁]
      · rw [Matrix.one_apply_eq, one_mul, Finset.sum_eq_single b₁]
        · simp
        · intro x _ hxb; simp [Matrix.one_apply_ne (Ne.symm hxb)]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      · intro x _ hxa
        simp [Matrix.one_apply_ne hxa.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have hinjVec : Function.Injective (blockUnitVec 0 q).vecMul := by
      intro x y hxy
      have h1 := congrArg (· ᵥ* (blockUnitVec 0 q)ᴴ) hxy
      have hvv : blockUnitVec 0 q * (blockUnitVec 0 q)ᴴ = 1 := by
        ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
        obtain rfl : r₁ = 0 := Fin.ext (by omega)
        obtain rfl : c₁ = 0 := Fin.ext (by omega)
        rw [Matrix.mul_apply, Finset.sum_eq_single a₁]
        · by_cases hab₁ : a₁ = b₁
          · subst hab₁; simp
          · simp [hab₁, Ne.symm hab₁]
        · intro z _ hza
          simp [hza.symm]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      simpa [Matrix.vecMul_vecMul, hvv] using h1
    rw [heq0]
    exact hPos.mul_mul_conjTranspose_same hinjVec
  have hinj : Function.Injective (blockUnitVec 0 q).mulVec := by
    intro x y hxy
    have h1 := congrArg ((blockUnitVec 0 q)ᴴ.mulVec) hxy
    simpa [Matrix.mulVec_mulVec] using h1
  have hUnit0 : IsUnit ((blockUnitVec 0 q)ᴴ * (hankelMat a b s .one 0)⁻¹ * blockUnitVec 0 q) :=
    (hH0.inv.conjTranspose_mul_mul_same hinj).isUnit
  rw [hquad] at hUnit0
  have h1 : (0 : Matrix (Fin q) (Fin q) ℂ) = 1 := by
    simpa using hUnit0.mul_val_inv
  have h01 := congrFun (congrFun h1 ⟨0, hq⟩) ⟨0, hq⟩
  simp at h01

/-- Top-left block `\alpha^{(2n)}(z)` of `U^{(2n)}(z)`. -/
noncomputable def resAlphaOdd {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  (polyQ a b s .four n (star z))ᴴ * ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹

/-- Definitional expansion of `resAlphaOdd`. -/
theorem resAlphaOdd_def {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    resAlphaOdd a b s n z =
      (polyQ a b s .four n (star z))ᴴ * ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹ := rfl

/-- Top-right block `\beta^{(2n)}(z)` of `U^{(2n)}(z)`. -/
noncomputable def resBetaOdd {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  (((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
    ((polyQ a b s .three n (star z))ᴴ * ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹)

/-- Definitional expansion of `resBetaOdd`. -/
theorem resBetaOdd_def {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    resBetaOdd a b s n z =
      (((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
        ((polyQ a b s .three n (star z))ᴴ * ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹) := rfl

/-- Bottom-left block `\gamma^{(2n)}(z)` of `U^{(2n)}(z)`. -/
noncomputable def resGammaOdd {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  (z - (a : ℂ)) •
    ((polyP a b s .four n (star z))ᴴ * ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹)

/-- Definitional expansion of `resGammaOdd`. -/
theorem resGammaOdd_def {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    resGammaOdd a b s n z =
      (z - (a : ℂ)) •
        ((polyP a b s .four n (star z))ᴴ * ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹) := rfl

/-- Bottom-right block `\delta^{(2n)}(z)` of `U^{(2n)}(z)`. -/
noncomputable def resDeltaOdd {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  (((b - a : ℝ)⁻¹ : ℝ) : ℂ) • (((b : ℂ) - z) •
    ((polyP a b s .three n (star z))ᴴ * ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹))

/-- Definitional expansion of `resDeltaOdd`. -/
theorem resDeltaOdd_def {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    resDeltaOdd a b s n z =
      (((b - a : ℝ)⁻¹ : ℝ) : ℂ) • (((b : ℂ) - z) •
        ((polyP a b s .three n (star z))ᴴ * ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹)) := rfl

/-- Resolvent matrix `U^{(2n)}(z)` at the point `a` in the case of an odd number of moments. -/
noncomputable def resolventPointAOdd {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) (z : ℂ) : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  Matrix.fromBlocks (resAlphaOdd a b s n z) (resBetaOdd a b s n z)
    (resGammaOdd a b s n z) (resDeltaOdd a b s n z)

/-- Definitional expansion of `resolventPointAOdd`. -/
theorem resolventPointAOdd_def {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) (z : ℂ) :
    resolventPointAOdd a b s n z =
      Matrix.fromBlocks (resAlphaOdd a b s n z) (resBetaOdd a b s n z)
        (resGammaOdd a b s n z) (resDeltaOdd a b s n z) := rfl

end OddDefinitions

section Remark00CAndLemma42

variable {q : ℕ}

/-- Adjoint boundary quotient at `b` (`z = 0` specialization of repaired ):
`I + b v_nᴴ R_n(b)ᴴ H_{1,n}⁻¹ u_{1,n} = Q_{3,n}(b)⁻¹ Q_{3,n}(0)`. -/
theorem one_add_smul_blockUnitVec_resolvent_hankel_inv_uVec1_eq_polyQ_three
    (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH1 : (hankelMat a b s .one n).PosDef)
    (hH3p : ∀ n' : ℕ, n = n' + 1 → IsUnit (hankelMat a b s .three n'))
    (hQ3 : IsUnit (polyQ a b s .three n (b : ℂ))) :
    1 + (b : ℂ) • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (b : ℂ))ᴴ *
        (hankelMat a b s .one n)⁻¹ * uVec1 s n) =
      (polyQ a b s .three n (b : ℂ))⁻¹ * polyQ a b s .three n 0 := by
  have h := congrArg Matrix.conjTranspose
    (one_sub_smul_uVec1_resolvent_hankel_inv_at_b_eq_polyQ_three a b s hs hH1 hH3p hQ3 0)
  have hH1inv : ((hankelMat a b s .one n)⁻¹)ᴴ = (hankelMat a b s .one n)⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hH1.isHermitian.eq]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, star_zero,
    zero_sub, RCLike.star_def, map_neg, conj_ofReal, neg_smul, sub_neg_eq_add] at h
  simp only [blockShiftResolvent_zero, Matrix.conjTranspose_mul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_nonsing_inv, Matrix.one_mul, hH1inv,
    Matrix.mul_assoc] at h
  simpa only [Matrix.mul_assoc] using h

/-- Remark : under `IsHausdorffPosDefOdd` (`a < b`) and `IsGammaCondAt` at `a`,
the matrix `Q_{4,n}(0)` is invertible. -/
theorem isUnit_polyQ_four_at_zero {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hOdd : IsHausdorffPosDefOdd a b s n) (hGa : IsGammaCondAt a b s n a) :
    IsUnit (polyQ a b s .four n 0) := by
  have hH1 : (hankelMat a b s .one n).PosDef := hankelMat_one_posDef_of_odd le_rfl hOdd
  have hH4p := isUnit_hankelMat_four_pred_of_odd hab hOdd
  have hQ4a : IsUnit (polyQ a b s .four n (a : ℂ)) :=
    isUnit_polyQ_four_at_a_of_odd hab hs le_rfl hOdd
  have hQ4adet : IsUnit (polyQ a b s .four n (a : ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ4a
  have hEq := one_add_smul_blockUnitVec_resolvent_hankel_inv_uVec1_eq_polyQ_four
    a b s hs hH1 hH4p hQ4a
  have hProd : IsUnit ((polyQ a b s .four n (a : ℂ))⁻¹ * polyQ a b s .four n 0) := by
    rw [← hEq]
    exact (isGammaCondAt_iff a b s n a).mp hGa
  have hFact :
      polyQ a b s .four n 0 =
        polyQ a b s .four n (a : ℂ) *
          ((polyQ a b s .four n (a : ℂ))⁻¹ * polyQ a b s .four n 0) := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ4adet, Matrix.one_mul]
  rw [hFact]
  exact hQ4a.mul hProd

/-- Symmetric counterpart of Remark  at `b`: under `IsHausdorffPosDefOdd`
(`a < b`) and `IsGammaCondAt` at `b`, the matrix `Q_{3,n}(0)` is invertible. -/
theorem isUnit_polyQ_three_at_zero {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hOdd : IsHausdorffPosDefOdd a b s n) (hGb : IsGammaCondAt a b s n b) :
    IsUnit (polyQ a b s .three n 0) := by
  have hH1 : (hankelMat a b s .one n).PosDef := hankelMat_one_posDef_of_odd le_rfl hOdd
  have hH3p := isUnit_hankelMat_three_pred_of_odd hab hOdd
  have hQ3b : IsUnit (polyQ a b s .three n (b : ℂ)) :=
    isUnit_polyQ_three_at_b_of_odd hab hs le_rfl hOdd
  have hQ3bdet : IsUnit (polyQ a b s .three n (b : ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ3b
  have hEq := one_add_smul_blockUnitVec_resolvent_hankel_inv_uVec1_eq_polyQ_three
    a b s hs hH1 hH3p hQ3b
  have hProd : IsUnit ((polyQ a b s .three n (b : ℂ))⁻¹ * polyQ a b s .three n 0) := by
    rw [← hEq]
    exact (isGammaCondAt_iff a b s n b).mp hGb
  have hFact :
      polyQ a b s .three n 0 =
        polyQ a b s .three n (b : ℂ) *
          ((polyQ a b s .three n (b : ℂ))⁻¹ * polyQ a b s .three n 0) := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ3bdet, Matrix.one_mul]
  rw [hFact]
  exact hQ3b.mul hProd

/-- Boundary scaling matrix `d^{(2n)} = Q_{4,n}(0)ᴴ * (Q_{4,n}(a)ᴴ)⁻¹`. -/
noncomputable def dOdd {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    Matrix (Fin q) (Fin q) ℂ :=
  (polyQ a b s .four n 0)ᴴ * ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹

/-- Definitional expansion of `dOdd`. -/
theorem dOdd_def {q : ℕ} (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    dOdd a b s n = (polyQ a b s .four n 0)ᴴ * ((polyQ a b s .four n (a : ℂ))ᴴ)⁻¹ := rfl

/-- Invertibility of `d^{(2n)}` under `IsHausdorffPosDefOdd` (`a < b`) and `IsGammaCondAt` at
`a`. -/
theorem isUnit_dOdd {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hOdd : IsHausdorffPosDefOdd a b s n)
    (hGa : IsGammaCondAt a b s n a) :
    IsUnit (dOdd a b s n) := by
  rw [dOdd_def]
  have hQ40 : IsUnit (polyQ a b s .four n 0) := isUnit_polyQ_four_at_zero hab hs hOdd hGa
  have hQ4a : IsUnit (polyQ a b s .four n (a : ℂ)) :=
    isUnit_polyQ_four_at_a_of_odd hab hs le_rfl hOdd
  exact (isUnit_conjTranspose hQ40).mul (isUnit_nonsing_inv (isUnit_conjTranspose hQ4a))

/-- Explicit inverse conjugate transpose of `d^{(2n)}`:
`((d^{(2n)})ᴴ)⁻¹ = Q_{4,n}(0)⁻¹ * Q_{4,n}(a)`. -/
theorem inv_conjTranspose_dOdd {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hOdd : IsHausdorffPosDefOdd a b s n)
    (hGa : IsGammaCondAt a b s n a) :
    ((dOdd a b s n)ᴴ)⁻¹ = (polyQ a b s .four n 0)⁻¹ * polyQ a b s .four n (a : ℂ) := by
  have hQ40 : IsUnit (polyQ a b s .four n 0) := isUnit_polyQ_four_at_zero hab hs hOdd hGa
  have hQ4a : IsUnit (polyQ a b s .four n (a : ℂ)) :=
    isUnit_polyQ_four_at_a_of_odd hab hs le_rfl hOdd
  have hQ40det : IsUnit (polyQ a b s .four n 0).det := (Matrix.isUnit_iff_isUnit_det _).mp hQ40
  have hQ4adet : IsUnit (polyQ a b s .four n (a : ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ4a
  have hdstar : (dOdd a b s n)ᴴ = (polyQ a b s .four n (a : ℂ))⁻¹ * polyQ a b s .four n 0 := by
    rw [dOdd_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [hdstar]
  apply Matrix.inv_eq_right_inv
  calc
    (polyQ a b s .four n (a : ℂ))⁻¹ * polyQ a b s .four n 0 *
          ((polyQ a b s .four n 0)⁻¹ * polyQ a b s .four n (a : ℂ))
        = (polyQ a b s .four n (a : ℂ))⁻¹ *
            (polyQ a b s .four n 0 * (polyQ a b s .four n 0)⁻¹) *
            polyQ a b s .four n (a : ℂ) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.mul_nonsing_inv _ hQ40det, Matrix.mul_one,
            Matrix.nonsing_inv_mul _ hQ4adet]

private lemma gammaMat_at_a_eq_inv_polyQ_four_mul_polyP_four {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hOdd : IsHausdorffPosDefOdd a b s n) (hGa : IsGammaCondAt a b s n a) :
    gammaMat a b s n a = -((polyQ a b s .four n 0)⁻¹ * polyP a b s .four n 0) := by
  have hH1 : (hankelMat a b s .one n).PosDef := hankelMat_one_posDef_of_odd le_rfl hOdd
  have hH1det : IsUnit (hankelMat a b s .one n).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hH1.isUnit
  have hH4p := isUnit_hankelMat_four_pred_of_odd hab hOdd
  have hQ4a : IsUnit (polyQ a b s .four n (a : ℂ)) :=
    isUnit_polyQ_four_at_a_of_odd hab hs le_rfl hOdd
  have hQ40 : IsUnit (polyQ a b s .four n 0) := isUnit_polyQ_four_at_zero hab hs hOdd hGa
  have hQ4adet : IsUnit (polyQ a b s .four n (a : ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ4a
  have hQ40det : IsUnit (polyQ a b s .four n 0).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ40
  have hinv :
      (1 + (a : ℂ) • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (a : ℂ))ᴴ *
          (hankelMat a b s .one n)⁻¹ * uVec1 s n))⁻¹ =
        (polyQ a b s .four n 0)⁻¹ * polyQ a b s .four n (a : ℂ) := by
    rw [one_add_smul_blockUnitVec_resolvent_hankel_inv_uVec1_eq_polyQ_four a b s hs hH1 hH4p hQ4a]
    apply Matrix.inv_eq_right_inv
    calc
      (polyQ a b s .four n (a : ℂ))⁻¹ * polyQ a b s .four n 0 *
            ((polyQ a b s .four n 0)⁻¹ * polyQ a b s .four n (a : ℂ))
          = (polyQ a b s .four n (a : ℂ))⁻¹ *
              (polyQ a b s .four n 0 * (polyQ a b s .four n 0)⁻¹) *
              polyQ a b s .four n (a : ℂ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ hQ40det, Matrix.mul_one,
              Matrix.nonsing_inv_mul _ hQ4adet]
  have hRes :
      polyQ a b s .four n (a : ℂ) *
          ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (a : ℂ))ᴴ *
            (hankelMat a b s .one n)⁻¹ * blockUnitVec n q) =
        -polyP a b s .four n 0 := by
    have h4 := congrArg Matrix.conjTranspose
      (resolvent_at_a_mul_blockUnitVec_mul_conjTranspose_polyQ_four a b s hs hH4p)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hH1.isHermitian.eq] at h4
    have h4' := congrArg (· * ((hankelMat a b s .one n)⁻¹ * blockUnitVec n q)) h4
    calc
      polyQ a b s .four n (a : ℂ) *
            ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (a : ℂ))ᴴ *
              (hankelMat a b s .one n)⁻¹ * blockUnitVec n q)
          = polyQ a b s .four n (a : ℂ) *
              ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (a : ℂ))ᴴ) *
              ((hankelMat a b s .one n)⁻¹ * blockUnitVec n q) := by
            simp only [Matrix.mul_assoc]
      _ = -((sigmaMat a b s .four n)ᴴ * (hankelMat a b s .one n * (hankelMat a b s .one n)⁻¹) *
              blockUnitVec n q) := by
            rw [h4', Matrix.neg_mul]
            simp only [Matrix.mul_assoc]
      _ = -polyP a b s .four n 0 := by
            rw [Matrix.mul_nonsing_inv _ hH1det, Matrix.mul_one, polyP_eval_zero]
  rw [gammaMat_def, hinv, Matrix.mul_assoc]
  calc
    (polyQ a b s .four n 0)⁻¹ *
          (polyQ a b s .four n (a : ℂ) *
            ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (a : ℂ))ᴴ *
              (hankelMat a b s .one n)⁻¹ * blockUnitVec n q))
        = (polyQ a b s .four n 0)⁻¹ * (-polyP a b s .four n 0) := by rw [hRes]
    _ = -((polyQ a b s .four n 0)⁻¹ * polyP a b s .four n 0) := by rw [Matrix.mul_neg]

/-- Lemma :
`\Gamma_a = -P_{4,n}(0)ᴴ (Q_{4,n}(0)ᴴ)⁻¹`. Note that `IsGammaCondAt a b s n a` alone suffices. -/
theorem gammaMat_at_a_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hOdd : IsHausdorffPosDefOdd a b s n)
    (hGa : IsGammaCondAt a b s n a) :
    gammaMat a b s n a = -((polyP a b s .four n 0)ᴴ * ((polyQ a b s .four n 0)ᴴ)⁻¹) := by
  have hH4p := isUnit_hankelMat_four_pred_of_odd hab hOdd
  have hQ40 : IsUnit (polyQ a b s .four n 0) := isUnit_polyQ_four_at_zero hab hs hOdd hGa
  rw [gammaMat_at_a_eq_inv_polyQ_four_mul_polyP_four hab hs hOdd hGa,
    conjTranspose_polyP_zero_mul_inv_conjTranspose_polyQ_zero_of_isUnit a b s hs hH4p hQ40]

private lemma gammaMat_at_b_eq_inv_polyQ_three_mul_polyP_three {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hOdd : IsHausdorffPosDefOdd a b s n) (hGb : IsGammaCondAt a b s n b) :
    gammaMat a b s n b = (polyQ a b s .three n 0)⁻¹ * polyP a b s .three n 0 := by
  have hH1 : (hankelMat a b s .one n).PosDef := hankelMat_one_posDef_of_odd le_rfl hOdd
  have hH1det : IsUnit (hankelMat a b s .one n).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hH1.isUnit
  have hH3p := isUnit_hankelMat_three_pred_of_odd hab hOdd
  have hQ3b : IsUnit (polyQ a b s .three n (b : ℂ)) :=
    isUnit_polyQ_three_at_b_of_odd hab hs le_rfl hOdd
  have hQ30 : IsUnit (polyQ a b s .three n 0) := isUnit_polyQ_three_at_zero hab hs hOdd hGb
  have hQ3bdet : IsUnit (polyQ a b s .three n (b : ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ3b
  have hQ30det : IsUnit (polyQ a b s .three n 0).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ30
  have hinv :
      (1 + (b : ℂ) • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (b : ℂ))ᴴ *
          (hankelMat a b s .one n)⁻¹ * uVec1 s n))⁻¹ =
        (polyQ a b s .three n 0)⁻¹ * polyQ a b s .three n (b : ℂ) := by
    rw [one_add_smul_blockUnitVec_resolvent_hankel_inv_uVec1_eq_polyQ_three a b s hs hH1 hH3p hQ3b]
    apply Matrix.inv_eq_right_inv
    calc
      (polyQ a b s .three n (b : ℂ))⁻¹ * polyQ a b s .three n 0 *
            ((polyQ a b s .three n 0)⁻¹ * polyQ a b s .three n (b : ℂ))
          = (polyQ a b s .three n (b : ℂ))⁻¹ *
              (polyQ a b s .three n 0 * (polyQ a b s .three n 0)⁻¹) *
              polyQ a b s .three n (b : ℂ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ hQ30det, Matrix.mul_one,
              Matrix.nonsing_inv_mul _ hQ3bdet]
  have hRes :
      polyQ a b s .three n (b : ℂ) *
          ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (b : ℂ))ᴴ *
            (hankelMat a b s .one n)⁻¹ * blockUnitVec n q) =
        polyP a b s .three n 0 := by
    have h3 := congrArg Matrix.conjTranspose
      (resolvent_at_b_mul_blockUnitVec_mul_conjTranspose_polyQ_three a b s hs hH3p)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_mul, hH1.isHermitian.eq] at h3
    have h3' := congrArg (· * ((hankelMat a b s .one n)⁻¹ * blockUnitVec n q)) h3
    calc
      polyQ a b s .three n (b : ℂ) *
            ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (b : ℂ))ᴴ *
              (hankelMat a b s .one n)⁻¹ * blockUnitVec n q)
          = polyQ a b s .three n (b : ℂ) *
              ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (b : ℂ))ᴴ) *
              ((hankelMat a b s .one n)⁻¹ * blockUnitVec n q) := by
            simp only [Matrix.mul_assoc]
      _ = (sigmaMat a b s .three n)ᴴ * (hankelMat a b s .one n * (hankelMat a b s .one n)⁻¹) *
            blockUnitVec n q := by
            rw [h3']
            simp only [Matrix.mul_assoc]
      _ = polyP a b s .three n 0 := by
            rw [Matrix.mul_nonsing_inv _ hH1det, Matrix.mul_one, polyP_eval_zero]
  rw [gammaMat_def, hinv, Matrix.mul_assoc, hRes]

/-- Lemma :
`\Gamma_b = P_{3,n}(0)ᴴ (Q_{3,n}(0)ᴴ)⁻¹`. Note that `IsGammaCondAt a b s n b` alone suffices. -/
theorem gammaMat_at_b_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hOdd : IsHausdorffPosDefOdd a b s n)
    (hGb : IsGammaCondAt a b s n b) :
    gammaMat a b s n b = (polyP a b s .three n 0)ᴴ * ((polyQ a b s .three n 0)ᴴ)⁻¹ := by
  have hH3p := isUnit_hankelMat_three_pred_of_odd hab hOdd
  have hQ30 : IsUnit (polyQ a b s .three n 0) := isUnit_polyQ_three_at_zero hab hs hOdd hGb
  rw [gammaMat_at_b_eq_inv_polyQ_three_mul_polyP_three hab hs hOdd hGb,
    conjTranspose_polyP_zero_mul_inv_conjTranspose_polyQ_zero_of_isUnit a b s hs hH3p hQ30]

/-- Lemma : `\Gamma_a` is Hermitian.
Note that `IsGammaCondAt a b s n a` alone suffices. -/
theorem isHermitian_gammaMat_at_a {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hOdd : IsHausdorffPosDefOdd a b s n)
    (hGa : IsGammaCondAt a b s n a) :
    (gammaMat a b s n a).IsHermitian := by
  change (gammaMat a b s n a)ᴴ = gammaMat a b s n a
  conv_lhs => rw [gammaMat_at_a_eq_inv_polyQ_four_mul_polyP_four hab hs hOdd hGa]
  rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
    ← gammaMat_at_a_eq hab hs hOdd hGa]

/-- Lemma : `\Gamma_b` is Hermitian.
Note that `IsGammaCondAt a b s n b` alone suffices. -/
theorem isHermitian_gammaMat_at_b {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hOdd : IsHausdorffPosDefOdd a b s n)
    (hGb : IsGammaCondAt a b s n b) :
    (gammaMat a b s n b).IsHermitian := by
  change (gammaMat a b s n b)ᴴ = gammaMat a b s n b
  conv_lhs => rw [gammaMat_at_b_eq_inv_polyQ_three_mul_polyP_three hab hs hOdd hGb]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv,
    ← gammaMat_at_b_eq hab hs hOdd hGb]

/-- Lemma :
`M^{(2n)} = -a P_{4,n}(0)ᴴ (Q_{4,n}(0)ᴴ)⁻¹`. Note that `IsGammaCondAt a b s n a` alone
suffices. -/
theorem matMOdd_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hOdd : IsHausdorffPosDefOdd a b s n)
    (hGa : IsGammaCondAt a b s n a) :
    matMOdd a b s n =
      -((a : ℂ) • ((polyP a b s .four n 0)ᴴ * ((polyQ a b s .four n 0)ᴴ)⁻¹)) := by
  rw [matMOdd_def, gammaMat_at_a_eq hab hs hOdd hGa, smul_neg]

private lemma sub_gamma_mul_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hOdd : IsHausdorffPosDefOdd a b s n)
    (hGa : IsGammaCondAt a b s n a) (hGb : IsGammaCondAt a b s n b) :
    (b : ℂ) • gammaMat a b s n b - (a : ℂ) • gammaMat a b s n a =
      ((b - a : ℝ) : ℂ) • ((polyQ a b s .four n 0)⁻¹ * polyQ a b s .four n (a : ℂ) *
        (polyP a b s .three n (a : ℂ))ᴴ * ((polyQ a b s .three n 0)ᴴ)⁻¹) := by
  have hQ40 : IsUnit (polyQ a b s .four n 0) := isUnit_polyQ_four_at_zero hab hs hOdd hGa
  have hQ30 : IsUnit (polyQ a b s .three n 0) := isUnit_polyQ_three_at_zero hab hs hOdd hGb
  have hQ40det : IsUnit (polyQ a b s .four n 0).det := (Matrix.isUnit_iff_isUnit_det _).mp hQ40
  have hQ30hdet : IsUnit (polyQ a b s .three n 0)ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hQ30).star
  have hH3p := isUnit_hankelMat_three_pred_of_odd hab hOdd
  have hH4p := isUnit_hankelMat_four_pred_of_odd hab hOdd
  have hcoup :=
    conjTranspose_sigmaMat_four_mul_uVec4_uVec3_coupling_mul_sigmaMat_three a b s hs hH3p hH4p
  have hmid :
      (b : ℂ) • (polyQ a b s .four n 0 * (polyP a b s .three n 0)ᴴ) +
          (a : ℂ) • (polyP a b s .four n 0 * (polyQ a b s .three n 0)ᴴ) =
        ((b - a : ℝ) : ℂ) •
          (polyQ a b s .four n (a : ℂ) * (polyP a b s .three n (a : ℂ))ᴴ) := by
    have hL :
        (b : ℂ) • (polyQ a b s .four n 0 * (polyP a b s .three n 0)ᴴ) +
            (a : ℂ) • (polyP a b s .four n 0 * (polyQ a b s .three n 0)ᴴ) =
          (sigmaMat a b s .four n)ᴴ *
            ((b : ℂ) • (uVec4 a s n * (blockUnitVec n q)ᴴ) +
              (a : ℂ) • (blockUnitVec n q * (uVec3 b s n)ᴴ)) *
            sigmaMat a b s .three n := by
      rw [polyQ_four_eval_zero, conjTranspose_polyP_eval_zero, polyP_eval_zero,
        conjTranspose_polyQ_three, blockShiftResolvent_zero, Matrix.conjTranspose_one,
        Matrix.mul_one]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc]
    have hR :
        ((b - a : ℝ) : ℂ) • (polyQ a b s .four n (a : ℂ) * (polyP a b s .three n (a : ℂ))ᴴ) =
          (sigmaMat a b s .four n)ᴴ *
            (((b - a : ℝ) : ℂ) • (blockShiftResolvent n q (a : ℂ) * uVec4 a s n *
              (blockUnitVec n q)ᴴ * (blockShiftResolvent n q (a : ℂ))ᴴ)) *
            sigmaMat a b s .three n := by
      rw [polyQ_four, conjTranspose_polyP]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hL, hR, ← sub_eq_zero]
    simpa only [Matrix.mul_sub, Matrix.sub_mul] using hcoup
  calc
    (b : ℂ) • gammaMat a b s n b - (a : ℂ) • gammaMat a b s n a
        = (b : ℂ) • ((polyP a b s .three n 0)ᴴ * ((polyQ a b s .three n 0)ᴴ)⁻¹) +
            (a : ℂ) • ((polyQ a b s .four n 0)⁻¹ * polyP a b s .four n 0) := by
          rw [gammaMat_at_b_eq hab hs hOdd hGb,
            gammaMat_at_a_eq_inv_polyQ_four_mul_polyP_four hab hs hOdd hGa, smul_neg,
            sub_neg_eq_add]
    _ = (polyQ a b s .four n 0)⁻¹ *
          ((b : ℂ) • (polyQ a b s .four n 0 * (polyP a b s .three n 0)ᴴ) +
            (a : ℂ) • (polyP a b s .four n 0 * (polyQ a b s .three n 0)ᴴ)) *
          ((polyQ a b s .three n 0)ᴴ)⁻¹ := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul]
          congr 1
          · rw [← Matrix.mul_assoc ((polyQ a b s .four n 0)⁻¹) (polyQ a b s .four n 0),
              Matrix.nonsing_inv_mul _ hQ40det, Matrix.one_mul]
          · simp only [Matrix.mul_assoc]
            rw [Matrix.mul_nonsing_inv _ hQ30hdet, Matrix.mul_one]
    _ = ((b - a : ℝ) : ℂ) • ((polyQ a b s .four n 0)⁻¹ * polyQ a b s .four n (a : ℂ) *
          (polyP a b s .three n (a : ℂ))ᴴ * ((polyQ a b s .three n 0)ᴴ)⁻¹) := by
          rw [hmid, Matrix.mul_smul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]

/-- Invertibility of `b \Gamma_b - a \Gamma_a` ( / Remark `(ii)`). -/
theorem isUnit_sub_gamma_mul {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hOdd : IsHausdorffPosDefOdd a b s n)
    (hGa : IsGammaCondAt a b s n a) (hGb : IsGammaCondAt a b s n b) :
    IsUnit ((b : ℂ) • gammaMat a b s n b - (a : ℂ) • gammaMat a b s n a) := by
  rw [sub_gamma_mul_eq hab hs hOdd hGa hGb]
  have hba : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab.ne')
  have hQ40inv : IsUnit (polyQ a b s .four n 0)⁻¹ :=
    isUnit_nonsing_inv (isUnit_polyQ_four_at_zero hab hs hOdd hGa)
  have hQ4a : IsUnit (polyQ a b s .four n (a : ℂ)) :=
    isUnit_polyQ_four_at_a_of_odd hab hs le_rfl hOdd
  have hP3ah : IsUnit (polyP a b s .three n (a : ℂ))ᴴ :=
    isUnit_conjTranspose (isUnit_polyP_three_at_a_of_odd hab hs le_rfl hOdd)
  have hQ30hinv : IsUnit ((polyQ a b s .three n 0)ᴴ)⁻¹ :=
    isUnit_nonsing_inv (isUnit_conjTranspose (isUnit_polyQ_three_at_zero hab hs hOdd hGb))
  exact isUnit_smul hba (((hQ40inv.mul hQ4a).mul hP3ah).mul hQ30hinv)

/-- Lemma :
`N^{(2n)} = (b - a)⁻¹ Q_{3,n}(0)ᴴ (P_{3,n}(a)ᴴ)⁻¹ Q_{4,n}(a)⁻¹ Q_{4,n}(0)`. -/
theorem matNOdd_eq {a b : ℝ} (hab : a < b) {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hOdd : IsHausdorffPosDefOdd a b s n)
    (hGa : IsGammaCondAt a b s n a) (hGb : IsGammaCondAt a b s n b) :
    matNOdd a b s n =
      (((b - a : ℝ)⁻¹ : ℝ) : ℂ) • ((polyQ a b s .three n 0)ᴴ *
        ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹ * (polyQ a b s .four n (a : ℂ))⁻¹ *
        polyQ a b s .four n 0) := by
  have hba : (b - a : ℝ) ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hsc : ((b - a : ℝ) : ℂ) * (((b - a : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hba, Complex.ofReal_one]
  have hQ40det : IsUnit (polyQ a b s .four n 0).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_polyQ_four_at_zero hab hs hOdd hGa)
  have hQ4adet : IsUnit (polyQ a b s .four n (a : ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_polyQ_four_at_a_of_odd hab hs le_rfl hOdd)
  have hP3ahdet : IsUnit (polyP a b s .three n (a : ℂ))ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_polyP_three_at_a_of_odd hab hs le_rfl hOdd)).star
  have hQ30hdet : IsUnit (polyQ a b s .three n 0)ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_polyQ_three_at_zero hab hs hOdd hGb)).star
  rw [matNOdd_def, sub_gamma_mul_eq hab hs hOdd hGa hGb]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsc, one_smul]
  calc
    (polyQ a b s .four n 0)⁻¹ * polyQ a b s .four n (a : ℂ) *
          (polyP a b s .three n (a : ℂ))ᴴ * ((polyQ a b s .three n 0)ᴴ)⁻¹ *
          ((polyQ a b s .three n 0)ᴴ * ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹ *
            (polyQ a b s .four n (a : ℂ))⁻¹ * polyQ a b s .four n 0)
        = (polyQ a b s .four n 0)⁻¹ *
            (polyQ a b s .four n (a : ℂ) *
              ((polyP a b s .three n (a : ℂ))ᴴ *
                (((polyQ a b s .three n 0)ᴴ)⁻¹ * (polyQ a b s .three n 0)ᴴ) *
                ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹) *
              (polyQ a b s .four n (a : ℂ))⁻¹) *
            polyQ a b s .four n 0 := by simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ hQ30hdet, Matrix.mul_one,
            Matrix.mul_nonsing_inv _ hP3ahdet, Matrix.mul_one,
            Matrix.mul_nonsing_inv _ hQ4adet, Matrix.mul_one,
            Matrix.nonsing_inv_mul _ hQ40det]

/-- Lemma :
`N^{(2n)} ((d^{(2n)})ᴴ)⁻¹ = (b - a)⁻¹ Q_{3,n}(0)ᴴ (P_{3,n}(a)ᴴ)⁻¹`. -/
theorem matNOdd_mul_inv_conjTranspose_dOdd {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hOdd : IsHausdorffPosDefOdd a b s n) (hGa : IsGammaCondAt a b s n a)
    (hGb : IsGammaCondAt a b s n b) :
    matNOdd a b s n * ((dOdd a b s n)ᴴ)⁻¹ =
      (((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
        ((polyQ a b s .three n 0)ᴴ * ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹) := by
  have hQ40det : IsUnit (polyQ a b s .four n 0).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_polyQ_four_at_zero hab hs hOdd hGa)
  have hQ4adet : IsUnit (polyQ a b s .four n (a : ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_polyQ_four_at_a_of_odd hab hs le_rfl hOdd)
  rw [matNOdd_eq hab hs hOdd hGa hGb, inv_conjTranspose_dOdd hab hs hOdd hGa, Matrix.smul_mul]
  congr 1
  calc
    (polyQ a b s .three n 0)ᴴ * ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹ *
          (polyQ a b s .four n (a : ℂ))⁻¹ * polyQ a b s .four n 0 *
          ((polyQ a b s .four n 0)⁻¹ * polyQ a b s .four n (a : ℂ))
        = (polyQ a b s .three n 0)ᴴ * ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹ *
            ((polyQ a b s .four n (a : ℂ))⁻¹ *
              (polyQ a b s .four n 0 * (polyQ a b s .four n 0)⁻¹) *
              polyQ a b s .four n (a : ℂ)) := by simp only [Matrix.mul_assoc]
    _ = (polyQ a b s .three n 0)ᴴ * ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hQ40det, Matrix.mul_one,
            Matrix.nonsing_inv_mul _ hQ4adet, Matrix.mul_one]

/-- Lemma :
`(I + M^{(2n)} N^{(2n)}) ((d^{(2n)})ᴴ)⁻¹ = (b - a)⁻¹ b P_{3,n}(0)ᴴ (P_{3,n}(a)ᴴ)⁻¹`. -/
theorem one_add_matMOdd_mul_matNOdd_mul_inv_conjTranspose_dOdd {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hOdd : IsHausdorffPosDefOdd a b s n) (hGa : IsGammaCondAt a b s n a)
    (hGb : IsGammaCondAt a b s n b) :
    (1 + matMOdd a b s n * matNOdd a b s n) * ((dOdd a b s n)ᴴ)⁻¹ =
      (((b - a : ℝ)⁻¹ * b : ℝ) : ℂ) •
        ((polyP a b s .three n 0)ᴴ * ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹) := by
  have hSubUnit := isUnit_sub_gamma_mul hab hs hOdd hGa hGb
  have hSubDet :
      IsUnit ((b : ℂ) • gammaMat a b s n b - (a : ℂ) • gammaMat a b s n a).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hSubUnit
  have hNinv :
      (matNOdd a b s n)⁻¹ = (b : ℂ) • gammaMat a b s n b - (a : ℂ) • gammaMat a b s n a := by
    rw [matNOdd_def]
    apply Matrix.inv_eq_right_inv
    exact Matrix.nonsing_inv_mul _ hSubDet
  have hNinvMul : (matNOdd a b s n)⁻¹ * matNOdd a b s n = 1 := by
    rw [hNinv, matNOdd_def]
    exact Matrix.mul_nonsing_inv _ hSubDet
  have hQ30hdet : IsUnit (polyQ a b s .three n 0)ᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_polyQ_three_at_zero hab hs hOdd hGb)).star
  calc
    (1 + matMOdd a b s n * matNOdd a b s n) * ((dOdd a b s n)ᴴ)⁻¹
        = ((matNOdd a b s n)⁻¹ * matNOdd a b s n + matMOdd a b s n * matNOdd a b s n) *
            ((dOdd a b s n)ᴴ)⁻¹ := by rw [hNinvMul]
    _ = ((matNOdd a b s n)⁻¹ + matMOdd a b s n) *
          (matNOdd a b s n * ((dOdd a b s n)ᴴ)⁻¹) := by
          rw [← Matrix.add_mul, Matrix.mul_assoc]
    _ = ((b : ℂ) • gammaMat a b s n b) *
          ((((b - a : ℝ)⁻¹ : ℝ) : ℂ) •
            ((polyQ a b s .three n 0)ᴴ * ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹)) := by
          rw [hNinv, matMOdd_def, sub_add_cancel, matNOdd_mul_inv_conjTranspose_dOdd hab hs hOdd
            hGa hGb]
    _ = (((b - a : ℝ)⁻¹ * b : ℝ) : ℂ) •
          ((polyP a b s .three n 0)ᴴ * ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹) := by
          rw [gammaMat_at_b_eq hab hs hOdd hGb, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            mul_comm (b : ℂ), ← Complex.ofReal_mul]
          congr 1
          calc
            (polyP a b s .three n 0)ᴴ * ((polyQ a b s .three n 0)ᴴ)⁻¹ *
                  ((polyQ a b s .three n 0)ᴴ * ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹)
                = (polyP a b s .three n 0)ᴴ *
                    (((polyQ a b s .three n 0)ᴴ)⁻¹ * (polyQ a b s .three n 0)ᴴ) *
                    ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
            _ = (polyP a b s .three n 0)ᴴ * ((polyP a b s .three n (a : ℂ))ᴴ)⁻¹ := by
                  rw [Matrix.nonsing_inv_mul _ hQ30hdet, Matrix.mul_one]

end Remark00CAndLemma42

end Papers.arxiv_2210_00374
