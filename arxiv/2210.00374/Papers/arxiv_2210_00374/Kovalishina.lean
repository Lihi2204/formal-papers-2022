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

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2210_00374.HankelIdentities

import Mathlib.Tactic.Abel

/-!
# Kovalishina Resolvent Matrix and Fundamental Identities

Kovalishina resolvent matrix `\widetilde V_r^{(n)}(z)` (`r = 1, 2, 3, 4`), its `2 × 2` block
decomposition, the master kernel identity, `J_q`-expansivity in the upper half-plane, and the
`J_q`-inversion formula for `arXiv:2210.00374` (Section 4).

## Main declarations

- `Papers.arxiv_2210_00374.kovalishinaResolvent` (`\widetilde V_r^{(n)}(z)`, )
- `Papers.arxiv_2210_00374.kovAlpha`, `kovBeta`, `kovGamma`, `kovDelta`
  (`\widetilde\alpha_r^{(n)}`, `\widetilde\beta_r^{(n)}`, `\widetilde\gamma_r^{(n)}`,
  `\widetilde\delta_r^{(n)}`, –)
- `Papers.arxiv_2210_00374.kovalishinaResolvent_eq_fromBlocks`
- `Papers.arxiv_2210_00374.kovalishinaResolvent_mul_sympJ_mul_conjTranspose_sub`
- `Papers.arxiv_2210_00374.sympJ_sub_kovalishinaResolvent_mul_sympJ_mul_conjTranspose_nonpos`
- `Papers.arxiv_2210_00374.inv_kovalishinaResolvent`

## Source correspondence

- `TWO-submitted-2022-10-01.tex`:
  - Section 4 (, , , ,
    , , –).

## Formalization Notes

- None.
-/

@[expose] public section

open Complex Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder

namespace Papers.arxiv_2210_00374

section KovalishinaResolvent

variable {q : ℕ}

/-- Kovalishina resolvent matrix `\widetilde V_r^{(n)}(z)` of the truncated Hausdorff matrix
moment problem for `r = 1, 2, 3, 4`. -/
noncomputable def kovalishinaResolvent (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) (z : ℂ) : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  1 - (Complex.I * z) •
    (Matrix.fromRows (blockUnitVec n q)ᴴ (uVecR a b s r n)ᴴ *
      (blockShiftResolvent n q (star z))ᴴ *
      (hankelMat a b s r n)⁻¹ *
      Matrix.fromCols (blockUnitVec n q) (uVecR a b s r n) *
      sympJ q)

/-- Definitional expansion of `kovalishinaResolvent`. -/
theorem kovalishinaResolvent_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) (z : ℂ) :
    kovalishinaResolvent a b s r n z =
      1 - (Complex.I * z) •
        (Matrix.fromRows (blockUnitVec n q)ᴴ (uVecR a b s r n)ᴴ *
          (blockShiftResolvent n q (star z))ᴴ *
          (hankelMat a b s r n)⁻¹ *
          Matrix.fromCols (blockUnitVec n q) (uVecR a b s r n) *
          sympJ q) := rfl

/-- At `z = 0`, `\widetilde V_r^{(n)}(0) = I_{2q}`. -/
@[simp]
theorem kovalishinaResolvent_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) :
    kovalishinaResolvent a b s r n 0 = 1 := by
  simp [kovalishinaResolvent_def]

/-- Top-left `q × q` block `\widetilde\alpha_r^{(n)}(z)` of `\widetilde V_r^{(n)}(z)`. -/
noncomputable def kovAlpha (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  1 + z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
    (hankelMat a b s r n)⁻¹ * uVecR a b s r n)

/-- Definitional expansion of `kovAlpha`. -/
theorem kovAlpha_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) (z : ℂ) :
    kovAlpha a b s r n z =
      1 + z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
        (hankelMat a b s r n)⁻¹ * uVecR a b s r n) := rfl

/-- At `z = 0`, `\widetilde\alpha_r^{(n)}(0) = I_q`. -/
@[simp]
theorem kovAlpha_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) :
    kovAlpha a b s r n 0 = 1 := by
  simp [kovAlpha_def]

/-- Top-right `q × q` block `\widetilde\beta_r^{(n)}(z)` of `\widetilde V_r^{(n)}(z)`. -/
noncomputable def kovBeta (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  -(z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
    (hankelMat a b s r n)⁻¹ * blockUnitVec n q))

/-- Definitional expansion of `kovBeta`. -/
theorem kovBeta_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) (z : ℂ) :
    kovBeta a b s r n z =
      -(z • ((blockUnitVec n q)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
        (hankelMat a b s r n)⁻¹ * blockUnitVec n q)) := rfl

/-- At `z = 0`, `\widetilde\beta_r^{(n)}(0) = 0`. -/
@[simp]
theorem kovBeta_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) :
    kovBeta a b s r n 0 = 0 := by
  simp [kovBeta_def]

/-- Bottom-left `q × q` block `\widetilde\gamma_r^{(n)}(z)` of `\widetilde V_r^{(n)}(z)`. -/
noncomputable def kovGamma (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  z • ((uVecR a b s r n)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
    (hankelMat a b s r n)⁻¹ * uVecR a b s r n)

/-- Definitional expansion of `kovGamma`. -/
theorem kovGamma_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) (z : ℂ) :
    kovGamma a b s r n z =
      z • ((uVecR a b s r n)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
        (hankelMat a b s r n)⁻¹ * uVecR a b s r n) := rfl

/-- At `z = 0`, `\widetilde\gamma_r^{(n)}(0) = 0`. -/
@[simp]
theorem kovGamma_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) :
    kovGamma a b s r n 0 = 0 := by
  simp [kovGamma_def]

/-- Bottom-right `q × q` block `\widetilde\delta_r^{(n)}(z)` of `\widetilde V_r^{(n)}(z)`. -/
noncomputable def kovDelta (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  1 - z • ((uVecR a b s r n)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
    (hankelMat a b s r n)⁻¹ * blockUnitVec n q)

/-- Definitional expansion of `kovDelta`. -/
theorem kovDelta_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) (z : ℂ) :
    kovDelta a b s r n z =
      1 - z • ((uVecR a b s r n)ᴴ * (blockShiftResolvent n q (star z))ᴴ *
        (hankelMat a b s r n)⁻¹ * blockUnitVec n q) := rfl

/-- At `z = 0`, `\widetilde\delta_r^{(n)}(0) = I_q`. -/
@[simp]
theorem kovDelta_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) :
    kovDelta a b s r n 0 = 1 := by
  simp [kovDelta_def]

/-- `2 × 2` block decomposition of `\widetilde V_r^{(n)}(z)`. -/
theorem kovalishinaResolvent_eq_fromBlocks (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) (z : ℂ) :
    kovalishinaResolvent a b s r n z =
      Matrix.fromBlocks (kovAlpha a b s r n z) (kovBeta a b s r n z)
        (kovGamma a b s r n z) (kovDelta a b s r n z) := by
  let v := blockUnitVec n q
  let u := uVecR a b s r n
  let M := (blockShiftResolvent n q (star z))ᴴ * (hankelMat a b s r n)⁻¹
  have hLMR : Matrix.fromRows vᴴ uᴴ * M * Matrix.fromCols v u =
      Matrix.fromBlocks (vᴴ * M * v) (vᴴ * M * u) (uᴴ * M * v) (uᴴ * M * u) := by
    rw [Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
  have hJ : Matrix.fromRows vᴴ uᴴ * (blockShiftResolvent n q (star z))ᴴ *
      (hankelMat a b s r n)⁻¹ * Matrix.fromCols v u * sympJ q =
      Matrix.fromBlocks (Complex.I • (vᴴ * M * u)) (-(Complex.I • (vᴴ * M * v)))
        (Complex.I • (uᴴ * M * u)) (-(Complex.I • (uᴴ * M * v))) := by
    have hassoc :
        Matrix.fromRows vᴴ uᴴ * (blockShiftResolvent n q (star z))ᴴ *
            (hankelMat a b s r n)⁻¹ * Matrix.fromCols v u =
          Matrix.fromRows vᴴ uᴴ * M * Matrix.fromCols v u := by
      simp only [M, Matrix.mul_assoc]
    rw [hassoc, hLMR, sympJ_def, Matrix.fromBlocks_multiply]
    simp
  rw [kovalishinaResolvent_def]
  change 1 - (Complex.I * z) • (Matrix.fromRows vᴴ uᴴ * (blockShiftResolvent n q (star z))ᴴ *
    (hankelMat a b s r n)⁻¹ * Matrix.fromCols v u * sympJ q) = _
  rw [hJ, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, sub_eq_add_neg, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_add]
  have hI1 : -((Complex.I * z) * Complex.I) = z := by
    calc -((Complex.I * z) * Complex.I) = -(Complex.I * Complex.I * z) := by ring
      _ = z := by simp [Complex.I_mul_I]
  have hI2 : (Complex.I * z) * Complex.I = -z := by
    calc (Complex.I * z) * Complex.I = Complex.I * Complex.I * z := by ring
      _ = -z := by simp [Complex.I_mul_I]
  rw [kovAlpha_def, kovBeta_def, kovGamma_def, kovDelta_def]
  congr 1
  · rw [smul_smul, ← neg_smul, hI1]
    simp only [v, u, M, Matrix.mul_assoc]
  · rw [zero_add, smul_neg, neg_neg, smul_smul, hI2, neg_smul]
    simp only [v, M, Matrix.mul_assoc]
  · rw [zero_add, smul_smul, ← neg_smul, hI1]
    simp only [u, M, Matrix.mul_assoc]
  · rw [smul_neg, neg_neg, smul_smul, hI2, neg_smul, sub_eq_add_neg]
    simp only [v, u, M, Matrix.mul_assoc]

/-- Top-left block extraction for `kovalishinaResolvent`. -/
@[simp]
theorem toBlocks₁₁_kovalishinaResolvent (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) (z : ℂ) :
    (kovalishinaResolvent a b s r n z).toBlocks₁₁ = kovAlpha a b s r n z := by
  rw [kovalishinaResolvent_eq_fromBlocks, Matrix.toBlocks_fromBlocks₁₁]

/-- Top-right block extraction for `kovalishinaResolvent`. -/
@[simp]
theorem toBlocks₁₂_kovalishinaResolvent (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) (z : ℂ) :
    (kovalishinaResolvent a b s r n z).toBlocks₁₂ = kovBeta a b s r n z := by
  rw [kovalishinaResolvent_eq_fromBlocks, Matrix.toBlocks_fromBlocks₁₂]

/-- Bottom-left block extraction for `kovalishinaResolvent`. -/
@[simp]
theorem toBlocks₂₁_kovalishinaResolvent (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) (z : ℂ) :
    (kovalishinaResolvent a b s r n z).toBlocks₂₁ = kovGamma a b s r n z := by
  rw [kovalishinaResolvent_eq_fromBlocks, Matrix.toBlocks_fromBlocks₂₁]

/-- Bottom-right block extraction for `kovalishinaResolvent`. -/
@[simp]
theorem toBlocks₂₂_kovalishinaResolvent (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) (z : ℂ) :
    (kovalishinaResolvent a b s r n z).toBlocks₂₂ = kovDelta a b s r n z := by
  rw [kovalishinaResolvent_eq_fromBlocks, Matrix.toBlocks_fromBlocks₂₂]

private lemma fromCols_mul_sympJ_mul_conjTranspose (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    (r : MomentKind) (n : ℕ) :
    let X := Matrix.fromCols (blockUnitVec n q) (uVecR a b s r n)
    X * sympJ q * Xᴴ =
      Complex.I • (hankelMat a b s r n * (blockShift n q)ᴴ -
        blockShift n q * hankelMat a b s r n) := by
  intro X
  have hXstar : Xᴴ = Matrix.fromRows (blockUnitVec n q)ᴴ (uVecR a b s r n)ᴴ :=
    Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose _ _
  have hXJ : X * sympJ q =
      Matrix.fromCols (Complex.I • uVecR a b s r n) (-(Complex.I • blockUnitVec n q)) := by
    dsimp [X]
    rw [sympJ_def, Matrix.fromCols_mul_fromBlocks]
    simp [Matrix.mul_smul]
  rw [hXJ, hXstar, Matrix.fromCols_mul_fromRows,
    hankelMat_mul_conjTranspose_blockShift_sub a b s hs]
  simp only [Matrix.smul_mul, Matrix.neg_mul, smul_neg, sub_eq_add_neg, smul_add]

/-- Fundamental Kovalishina kernel identity:
`\widetilde V_r^{(n)}(z) J_q \widetilde V_r^{(n)}(w)ᴴ - J_q =
i (\bar w - z) Xᴴ R_n(\bar z)ᴴ H_{r,n}⁻¹ R_n(\bar w) X`,
where `X = (v_n, u_{r,n})`. -/
theorem kovalishinaResolvent_mul_sympJ_mul_conjTranspose_sub (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    {r : MomentKind} {n : ℕ} (hH : IsUnit (hankelMat a b s r n)) (z w : ℂ) :
    kovalishinaResolvent a b s r n z * sympJ q *
        (kovalishinaResolvent a b s r n w)ᴴ - sympJ q =
      (Complex.I * (star w - z)) •
        ((Matrix.fromCols (blockUnitVec n q) (uVecR a b s r n))ᴴ *
          (blockShiftResolvent n q (star z))ᴴ *
          (hankelMat a b s r n)⁻¹ *
          blockShiftResolvent n q (star w) *
          Matrix.fromCols (blockUnitVec n q) (uVecR a b s r n)) := by
  let X := Matrix.fromCols (blockUnitVec n q) (uVecR a b s r n)
  let H := hankelMat a b s r n
  let T := blockShift n q
  let Rz := blockShiftResolvent n q (star z)
  let Rw := blockShiftResolvent n q (star w)
  let J := sympJ q
  have hXstar : Xᴴ = Matrix.fromRows (blockUnitVec n q)ᴴ (uVecR a b s r n)ᴴ :=
    Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose _ _
  have hH_herm : H.IsHermitian := isHermitian_hankelMat a b s hs r n
  have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hHHinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH_det
  have hHinvH : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hH_det
  have hHinv_herm : (H⁻¹)ᴴ = H⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hH_herm.eq]
  let Kz : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ := Xᴴ * Rzᴴ * H⁻¹ * X
  let Kw : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ := Xᴴ * Rwᴴ * H⁻¹ * X
  have hKw_star : Kwᴴ = Xᴴ * H⁻¹ * Rw * X := by
    dsimp [Kw]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hHinv_herm,
      Matrix.mul_assoc]
  have hVz : kovalishinaResolvent a b s r n z = 1 - (Complex.I * z) • (Kz * J) := by
    rw [kovalishinaResolvent_def, ← hXstar]
  have hVw_star : (kovalishinaResolvent a b s r n w)ᴴ =
      1 + (Complex.I * star w) • (J * Kwᴴ) := by
    have hVw : kovalishinaResolvent a b s r n w = 1 - (Complex.I * w) • (Kw * J) := by
      rw [kovalishinaResolvent_def, ← hXstar]
    have hstar : star (Complex.I * w) = -(Complex.I * star w) := by
      rw [star_mul, Complex.star_def, Complex.conj_I, ← Complex.star_def]
      ring
    rw [hVw, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, conjTranspose_sympJ, hstar, neg_smul, sub_neg_eq_add]
  have hJJ : J * J = 1 := sympJ_mul_self q
  have hVzJ : kovalishinaResolvent a b s r n z * J = J - (Complex.I * z) • Kz := by
    rw [hVz, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc Kz J J, hJJ,
      Matrix.mul_one]
  have hExpand : kovalishinaResolvent a b s r n z * J *
      (kovalishinaResolvent a b s r n w)ᴴ - J =
      (Complex.I * star w) • Kwᴴ - (Complex.I * z) • Kz +
        (z * star w) • (Kz * J * Kwᴴ) := by
    rw [hVzJ, hVw_star, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul,
      ← Matrix.mul_assoc J J Kwᴴ, hJJ, Matrix.one_mul, Matrix.smul_mul, smul_sub, smul_smul]
    have hII : (Complex.I * star w) * (Complex.I * z) = -(z * star w) := by
      calc (Complex.I * star w) * (Complex.I * z)
          = (Complex.I * Complex.I) * (z * star w) := by ring
        _ = -(z * star w) := by simp [Complex.I_mul_I]
    rw [hII, neg_smul, sub_neg_eq_add, ← Matrix.mul_assoc Kz J Kwᴴ]
    abel
  let L := Xᴴ * Rzᴴ * H⁻¹
  let P := H⁻¹ * Rw * X
  have hRz_cancel : Rzᴴ * (1 - z • Tᴴ) = 1 := by
    simp [Rz, T, RCLike.star_def]
  have hRw_cancel : (1 - star w • T) * Rw = 1 := by
    simp [Rw, T]
  have hTerm1 : L * (H * (1 - z • Tᴴ)) * P = Kwᴴ := by
    calc L * (H * (1 - z • Tᴴ)) * P
        = Xᴴ * Rzᴴ * (H⁻¹ * H) * (1 - z • Tᴴ) * (H⁻¹ * Rw * X) := by
            simp only [L, P, Matrix.mul_assoc]
      _ = Xᴴ * (Rzᴴ * (1 - z • Tᴴ)) * (H⁻¹ * Rw * X) := by
            rw [hHinvH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Kwᴴ := by
            rw [hRz_cancel, Matrix.mul_one, hKw_star]; simp only [Matrix.mul_assoc]
  have hTerm2 : L * ((1 - star w • T) * H) * P = Kz := by
    calc L * ((1 - star w • T) * H) * P
        = L * ((1 - star w • T) * (H * H⁻¹) * Rw) * X := by
            simp only [L, P, Matrix.mul_assoc]
      _ = L * ((1 - star w • T) * Rw) * X := by rw [hHHinv, Matrix.mul_one]
      _ = Kz := by rw [hRw_cancel, Matrix.mul_one]
  have hTerm3 : L * (Complex.I • (H * Tᴴ - T * H)) * P = Kz * J * Kwᴴ := by
    have hXJX : X * J * Xᴴ = Complex.I • (H * Tᴴ - T * H) :=
      fromCols_mul_sympJ_mul_conjTranspose a b s hs r n
    calc L * (Complex.I • (H * Tᴴ - T * H)) * P
        = L * (X * J * Xᴴ) * P := by rw [hXJX]
      _ = Kz * J * Kwᴴ := by simp only [Kz, hKw_star, L, P, Matrix.mul_assoc]
  have hMid :
      (Complex.I * star w) • (H * (1 - z • Tᴴ)) -
          (Complex.I * z) • ((1 - star w • T) * H) +
          (z * star w) • (Complex.I • (H * Tᴴ - T * H)) =
        (Complex.I * (star w - z)) • H := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.smul_mul]
    ext p₁ p₂
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  calc kovalishinaResolvent a b s r n z * J * (kovalishinaResolvent a b s r n w)ᴴ - J
      = (Complex.I * star w) • (L * (H * (1 - z • Tᴴ)) * P) -
          (Complex.I * z) • (L * ((1 - star w • T) * H) * P) +
          (z * star w) • (L * (Complex.I • (H * Tᴴ - T * H)) * P) := by
          rw [hExpand, hTerm1, hTerm2, hTerm3]
    _ = L * ((Complex.I * star w) • (H * (1 - z • Tᴴ)) -
          (Complex.I * z) • ((1 - star w • T) * H) +
          (z * star w) • (Complex.I • (H * Tᴴ - T * H))) * P := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_smul, Matrix.smul_mul]
    _ = L * ((Complex.I * (star w - z)) • H) * P := by rw [hMid]
    _ = (Complex.I * (star w - z)) • (Xᴴ * Rzᴴ * (H⁻¹ * H) * H⁻¹ * Rw * X) := by
          simp only [L, P, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (Complex.I * (star w - z)) • (Xᴴ * Rzᴴ * H⁻¹ * Rw * X) := by
          rw [hHinvH, Matrix.mul_one]

/-- Conjugated `J_q`-orthogonality identity:
`\widetilde V_r^{(n)}(z) * J_q * \widetilde V_r^{(n)}(\bar z)ᴴ = J_q`. -/
theorem kovalishinaResolvent_mul_sympJ_mul_conjTranspose_star (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    {r : MomentKind} {n : ℕ} (hH : IsUnit (hankelMat a b s r n)) (z : ℂ) :
    kovalishinaResolvent a b s r n z * sympJ q *
        (kovalishinaResolvent a b s r n (star z))ᴴ = sympJ q := by
  have h := kovalishinaResolvent_mul_sympJ_mul_conjTranspose_sub a b s hs hH z (star z)
  rw [star_star, sub_self, mul_zero, zero_smul, sub_eq_zero] at h
  exact h

/-- Right-inverse identity for the Kovalishina resolvent:
`\widetilde V_r^{(n)}(z) * (J_q * \widetilde V_r^{(n)}(\bar z)ᴴ * J_q) = I_{2q}`. -/
theorem kovalishinaResolvent_mul_sympJ_mul_conjTranspose_star_mul_sympJ (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    {r : MomentKind} {n : ℕ} (hH : IsUnit (hankelMat a b s r n)) (z : ℂ) :
    kovalishinaResolvent a b s r n z *
        (sympJ q * (kovalishinaResolvent a b s r n (star z))ᴴ * sympJ q) = 1 := by
  have h := kovalishinaResolvent_mul_sympJ_mul_conjTranspose_star a b s hs hH z
  calc kovalishinaResolvent a b s r n z *
          (sympJ q * (kovalishinaResolvent a b s r n (star z))ᴴ * sympJ q)
      = (kovalishinaResolvent a b s r n z * sympJ q *
          (kovalishinaResolvent a b s r n (star z))ᴴ) * sympJ q := by
          simp only [Matrix.mul_assoc]
    _ = sympJ q * sympJ q := by rw [h]
    _ = 1 := sympJ_mul_self q

/-- Left-inverse identity for the Kovalishina resolvent:
`(J_q * \widetilde V_r^{(n)}(\bar z)ᴴ * J_q) * \widetilde V_r^{(n)}(z) = I_{2q}`. -/
theorem sympJ_mul_conjTranspose_star_mul_sympJ_mul_kovalishinaResolvent (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    {r : MomentKind} {n : ℕ} (hH : IsUnit (hankelMat a b s r n)) (z : ℂ) :
    (sympJ q * (kovalishinaResolvent a b s r n (star z))ᴴ * sympJ q) *
        kovalishinaResolvent a b s r n z = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin q ⊕ Fin q))).mp
    (kovalishinaResolvent_mul_sympJ_mul_conjTranspose_star_mul_sympJ a b s hs hH z)

/-- Invertibility of the Kovalishina resolvent `\widetilde V_r^{(n)}(z)` for all `z : ℂ`. -/
theorem isUnit_kovalishinaResolvent (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) {r : MomentKind} {n : ℕ}
    (hH : IsUnit (hankelMat a b s r n)) (z : ℂ) :
    IsUnit (kovalishinaResolvent a b s r n z) :=
  ⟨⟨kovalishinaResolvent a b s r n z,
    sympJ q * (kovalishinaResolvent a b s r n (star z))ᴴ * sympJ q,
    kovalishinaResolvent_mul_sympJ_mul_conjTranspose_star_mul_sympJ a b s hs hH z,
    sympJ_mul_conjTranspose_star_mul_sympJ_mul_kovalishinaResolvent a b s hs hH z⟩, rfl⟩

/-- Inversion formula `\left[\widetilde V_r^{(n)}(z)\right]^{-1} =
J_q \widetilde V_r^{(n)}(\bar z)ᴴ J_q`. -/
theorem inv_kovalishinaResolvent (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) {r : MomentKind} {n : ℕ}
    (hH : IsUnit (hankelMat a b s r n)) (z : ℂ) :
    (kovalishinaResolvent a b s r n z)⁻¹ =
      sympJ q * (kovalishinaResolvent a b s r n (star z))ᴴ * sympJ q :=
  Matrix.inv_eq_right_inv
    (kovalishinaResolvent_mul_sympJ_mul_conjTranspose_star_mul_sympJ a b s hs hH z)

/-- Dual conjugated `J_q`-orthogonality identity:
`\widetilde V_r^{(n)}(\bar z)ᴴ * J_q * \widetilde V_r^{(n)}(z) = J_q`. -/
theorem conjTranspose_kovalishinaResolvent_star_mul_sympJ_mul (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    {r : MomentKind} {n : ℕ} (hH : IsUnit (hankelMat a b s r n)) (z : ℂ) :
    (kovalishinaResolvent a b s r n (star z))ᴴ * sympJ q *
        kovalishinaResolvent a b s r n z = sympJ q := by
  have h := congrArg (sympJ q * ·)
    (sympJ_mul_conjTranspose_star_mul_sympJ_mul_kovalishinaResolvent a b s hs hH z)
  calc (kovalishinaResolvent a b s r n (star z))ᴴ * sympJ q *
          kovalishinaResolvent a b s r n z
      = (sympJ q * sympJ q) * ((kovalishinaResolvent a b s r n (star z))ᴴ * sympJ q *
          kovalishinaResolvent a b s r n z) := by
          rw [sympJ_mul_self, Matrix.one_mul]
    _ = sympJ q * ((sympJ q * (kovalishinaResolvent a b s r n (star z))ᴴ * sympJ q) *
          kovalishinaResolvent a b s r n z) := by
          simp only [Matrix.mul_assoc]
    _ = sympJ q := by rw [h, Matrix.mul_one]

/-- Positive semidefinite identity for `\widetilde V_r^{(n)}(z) J_q \widetilde V_r^{(n)}(z)ᴴ - J_q`
when `Im z ≥ 0`. -/
theorem kovalishinaResolvent_mul_sympJ_mul_conjTranspose_sub_sympJ_posSemidef (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    {r : MomentKind} {n : ℕ} (hH : (hankelMat a b s r n).PosDef)
    {z : ℂ} (hz : 0 ≤ z.im) :
    (kovalishinaResolvent a b s r n z * sympJ q *
        (kovalishinaResolvent a b s r n z)ᴴ - sympJ q).PosSemidef := by
  have hkern := kovalishinaResolvent_mul_sympJ_mul_conjTranspose_sub a b s hs hH.isUnit z z
  let X := Matrix.fromCols (blockUnitVec n q) (uVecR a b s r n)
  let Rz := blockShiftResolvent n q (star z)
  have hI : Complex.I * (star z - z) = ((2 * z.im : ℝ) : ℂ) := by
    apply Complex.ext
    · simp; ring
    · simp
  have hQuad :
      (Xᴴ * Rzᴴ * (hankelMat a b s r n)⁻¹ * Rz * X) =
        (Rz * X)ᴴ * (hankelMat a b s r n)⁻¹ * (Rz * X) := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hPos : ((Rz * X)ᴴ * (hankelMat a b s r n)⁻¹ * (Rz * X)).PosSemidef :=
    hH.inv.posSemidef.conjTranspose_mul_mul_same (Rz * X)
  have hScalar : (0 : ℂ) ≤ ((2 * z.im : ℝ) : ℂ) := by
    exact_mod_cast (by linarith : (0 : ℝ) ≤ 2 * z.im)
  rw [hkern]
  change ((Complex.I * (star z - z)) •
    (Xᴴ * Rzᴴ * (hankelMat a b s r n)⁻¹ * Rz * X)).PosSemidef
  rw [hI, hQuad]
  exact hPos.smul hScalar

/-- `J_q`-expansivity of the Kovalishina resolvent in the upper half-plane:
`J_q - \widetilde V_r^{(n)}(z) J_q \widetilde V_r^{(n)}(z)ᴴ ≤ 0` for `Im z ≥ 0`. -/
theorem sympJ_sub_kovalishinaResolvent_mul_sympJ_mul_conjTranspose_nonpos (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    {r : MomentKind} {n : ℕ} (hH : (hankelMat a b s r n).PosDef)
    {z : ℂ} (hz : 0 ≤ z.im) :
    sympJ q - kovalishinaResolvent a b s r n z * sympJ q *
      (kovalishinaResolvent a b s r n z)ᴴ ≤ 0 := by
  rw [Matrix.le_iff, zero_sub, neg_sub]
  exact kovalishinaResolvent_mul_sympJ_mul_conjTranspose_sub_sympJ_posSemidef a b s hs hH hz

/-- Dual `J_q`-expansivity of the Kovalishina resolvent in the upper half-plane:
`J_q - \widetilde V_r^{(n)}(z)ᴴ J_q \widetilde V_r^{(n)}(z) ≤ 0` for `Im z ≥ 0`. -/
theorem sympJ_sub_conjTranspose_kovalishinaResolvent_mul_sympJ_mul_nonpos (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    {r : MomentKind} {n : ℕ} (hH : (hankelMat a b s r n).PosDef)
    {z : ℂ} (hz : 0 ≤ z.im) :
    sympJ q - (kovalishinaResolvent a b s r n z)ᴴ * sympJ q *
      kovalishinaResolvent a b s r n z ≤ 0 := by
  have hkern := kovalishinaResolvent_mul_sympJ_mul_conjTranspose_sub
    a b s hs hH.isUnit (star z) (star z)
  let X := Matrix.fromCols (blockUnitVec n q) (uVecR a b s r n)
  let Rzs := blockShiftResolvent n q (star (star z))
  have hI : Complex.I * (star (star z) - star z) = -((2 * z.im : ℝ) : ℂ) := by
    apply Complex.ext
    · simp; ring
    · simp
  have hNeg : sympJ q - kovalishinaResolvent a b s r n (star z) * sympJ q *
      (kovalishinaResolvent a b s r n (star z))ᴴ =
      ((2 * z.im : ℝ) : ℂ) • ((Rzs * X)ᴴ * (hankelMat a b s r n)⁻¹ * (Rzs * X)) := by
    have hsub : sympJ q - kovalishinaResolvent a b s r n (star z) * sympJ q *
        (kovalishinaResolvent a b s r n (star z))ᴴ =
        -(kovalishinaResolvent a b s r n (star z) * sympJ q *
          (kovalishinaResolvent a b s r n (star z))ᴴ - sympJ q) := by abel
    rw [hsub, hkern]
    change -((Complex.I * (star (star z) - star z)) •
      (Xᴴ * Rzsᴴ * (hankelMat a b s r n)⁻¹ * Rzs * X)) = _
    rw [hI, neg_smul, neg_neg, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hPosBase : (sympJ q - kovalishinaResolvent a b s r n (star z) * sympJ q *
      (kovalishinaResolvent a b s r n (star z))ᴴ).PosSemidef := by
    rw [hNeg]
    exact (hH.inv.posSemidef.conjTranspose_mul_mul_same (Rzs * X)).smul
      (by exact_mod_cast (by linarith : (0 : ℝ) ≤ 2 * z.im))
  let C := sympJ q * kovalishinaResolvent a b s r n z
  have hCstar : Cᴴ = (kovalishinaResolvent a b s r n z)ᴴ * sympJ q := by
    simp only [C, Matrix.conjTranspose_mul, conjTranspose_sympJ]
  have hVJV : (kovalishinaResolvent a b s r n (star z))ᴴ * sympJ q *
      kovalishinaResolvent a b s r n z = sympJ q :=
    conjTranspose_kovalishinaResolvent_star_mul_sympJ_mul a b s hs hH.isUnit z
  have hVJV' : (kovalishinaResolvent a b s r n z)ᴴ * sympJ q *
      kovalishinaResolvent a b s r n (star z) = sympJ q := by
    have h := congrArg Matrix.conjTranspose hVJV
    simpa [Matrix.conjTranspose_mul, conjTranspose_sympJ, Matrix.mul_assoc] using h
  have hConj := hPosBase.conjTranspose_mul_mul_same C
  have hEq : Cᴴ * (sympJ q - kovalishinaResolvent a b s r n (star z) * sympJ q *
      (kovalishinaResolvent a b s r n (star z))ᴴ) * C =
      (kovalishinaResolvent a b s r n z)ᴴ * sympJ q *
        kovalishinaResolvent a b s r n z - sympJ q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hCstar]
    have h1 : (kovalishinaResolvent a b s r n z)ᴴ * sympJ q * sympJ q * C =
        (kovalishinaResolvent a b s r n z)ᴴ * sympJ q * kovalishinaResolvent a b s r n z := by
      simp only [C, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (sympJ q) (sympJ q), sympJ_mul_self, Matrix.one_mul]
    have h2 : (kovalishinaResolvent a b s r n z)ᴴ * sympJ q *
        (kovalishinaResolvent a b s r n (star z) * sympJ q *
          (kovalishinaResolvent a b s r n (star z))ᴴ) * C = sympJ q := by
      calc (kovalishinaResolvent a b s r n z)ᴴ * sympJ q *
              (kovalishinaResolvent a b s r n (star z) * sympJ q *
                (kovalishinaResolvent a b s r n (star z))ᴴ) * C
          = ((kovalishinaResolvent a b s r n z)ᴴ * sympJ q *
              kovalishinaResolvent a b s r n (star z)) * sympJ q *
              ((kovalishinaResolvent a b s r n (star z))ᴴ * sympJ q *
                kovalishinaResolvent a b s r n z) := by
              simp only [C, Matrix.mul_assoc]
        _ = sympJ q * sympJ q * sympJ q := by rw [hVJV', hVJV]
        _ = sympJ q := by rw [sympJ_mul_self, Matrix.one_mul]
    rw [h1, h2]
  rw [hEq] at hConj
  rw [Matrix.le_iff, zero_sub, neg_sub]
  exact hConj

end KovalishinaResolvent

end Papers.arxiv_2210_00374
