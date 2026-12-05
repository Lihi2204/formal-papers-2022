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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Even-Moment Resolvent Matrices and Shifted Hankel Invertibility

Resolvent matrix definitions, shifted-Hankel invertibility assumption ,
sign-definite sufficiency criteria, and shifted Schur complement
invertibility for Section 4.1 of `arXiv:2210.00374`.

## Main declarations

- `Papers.arxiv_2210_00374.IsEvenResolventInvertible`
- `Papers.arxiv_2210_00374.shiftedHankelMat_one_eq`
- `Papers.arxiv_2210_00374.isEvenResolventInvertible_of_nonneg`,
  `Papers.arxiv_2210_00374.isEvenResolventInvertible_of_nonpos`
- `Papers.arxiv_2210_00374.matMEven`, `matNEven`, `matCEven`, `matDEven`,
  `auxResolventEven`, `resolventZeroEven`
- `Papers.arxiv_2210_00374.resAlphaEven`, `resBetaEven`, `resGammaEven`, `resDeltaEven`,
  `resolventPointAEven`
- `Papers.arxiv_2210_00374.shiftedHankelBorderCol`, `shiftedHankelSchur`, `shiftedSigmaMat`,
  `tildeQTwo`
- `Papers.arxiv_2210_00374.shiftedHankelSchur_one_eq_neg_tildeQTwo_mul_conjTranspose_polyP_one`,
  `Papers.arxiv_2210_00374.isUnit_shiftedHankelSchur_one`,
  `Papers.arxiv_2210_00374.isUnit_polyP_one_at_zero_of_even`

## Source correspondence

- `TWO-submitted-2022-10-01.tex`:
  - Section 4.1 (lines 1593–1752): , , ,
    , , .

## Formalization Notes

- None.
-/

@[expose] public section

open Complex Matrix
open scoped ComplexConjugate ComplexOrder

namespace Papers.arxiv_2210_00374

section PrivateHelpers

private lemma isUnit_det_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) : IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).mp hA

private lemma isUnit_pair_of_mul_conjTranspose {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℂ}
    (h : IsUnit (A * Bᴴ)) : IsUnit A ∧ IsUnit B := by
  have hdet : IsUnit (A.det * star B.det) := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul]
    exact isUnit_det_of_isUnit h
  rw [IsUnit.mul_iff] at hdet
  exact ⟨(Matrix.isUnit_iff_isUnit_det A).mpr hdet.1,
    (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_star.mp hdet.2)⟩

private lemma isUnit_pair_of_neg_mul_conjTranspose {q : ℕ} {A B : Matrix (Fin q) (Fin q) ℂ}
    (h : IsUnit (-(A * Bᴴ))) : IsUnit A ∧ IsUnit B :=
  isUnit_pair_of_mul_conjTranspose (by simpa using h.neg)

private lemma conjTranspose_blockShiftL1_mul_col_apply {nCols : Type*} {j q : ℕ}
    (M : Matrix (Fin (j + 2) × Fin q) nCols ℂ) (r : Fin (j + 1)) (a₁ : Fin q) (b : nCols) :
    ((blockShiftL1 (j + 1) q)ᴴ * M) (r, a₁) b = M (r.succ, a₁) b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r.succ]
  · rw [Finset.sum_eq_single a₁]
    · simp [blockShiftL1_apply]
    · intro x _hmem hx; simp [blockShiftL1_apply, hx]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · intro c _hmem hc
    exact Finset.sum_eq_zero fun x _hmemx ↦ by
      have hcr : (c : ℕ) ≠ (r : ℕ) + 1 := fun heq ↦ hc (Fin.ext (by simpa using heq))
      simp [blockShiftL1_apply, hcr]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

end PrivateHelpers

section AssumptionAndRemarkZ0A

variable {q : ℕ}

/-- Shifted-Hankel invertibility assumption  for an even number of moments:
`\widetilde H_{1,n}` is invertible and, if `n = n' + 1`, `\widetilde H_{1,n'}` is invertible. -/
def IsEvenResolventInvertible (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) : Prop :=
  IsUnit (shiftedHankelMat a b s .one n) ∧
    match n with
    | 0 => True
    | n' + 1 => IsUnit (shiftedHankelMat a b s .one n')

/-- Unfolding characterization of `IsEvenResolventInvertible`. -/
theorem isEvenResolventInvertible_iff (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    IsEvenResolventInvertible a b s n ↔
      IsUnit (shiftedHankelMat a b s .one n) ∧
        match n with
        | 0 => True
        | n' + 1 => IsUnit (shiftedHankelMat a b s .one n') := Iff.rfl

/-- Unfolding of `IsEvenResolventInvertible` at `n = 0`. -/
@[simp]
theorem isEvenResolventInvertible_zero_iff (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    IsEvenResolventInvertible a b s 0 ↔ IsUnit (shiftedHankelMat a b s .one 0) := by
  simp [isEvenResolventInvertible_iff]

/-- Unfolding of `IsEvenResolventInvertible` at `n + 1`. -/
@[simp]
theorem isEvenResolventInvertible_succ_iff (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    IsEvenResolventInvertible a b s (n + 1) ↔
      IsUnit (shiftedHankelMat a b s .one (n + 1)) ∧ IsUnit (shiftedHankelMat a b s .one n) :=
  Iff.rfl

/-- Extract invertibility of `\widetilde H_{1,n}` from `IsEvenResolventInvertible`. -/
theorem isUnit_shiftedHankelMat_one_of_even_invertible {a b : ℝ}
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} {n : ℕ} (hHt : IsEvenResolventInvertible a b s n) :
    IsUnit (shiftedHankelMat a b s .one n) := hHt.1

/-- Extract invertibility of `\widetilde H_{1,n'}` when `n = n' + 1` from
`IsEvenResolventInvertible`. -/
theorem isUnit_shiftedHankelMat_one_pred_of_even_invertible {a b : ℝ}
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} {n : ℕ} (hHt : IsEvenResolventInvertible a b s n) :
    ∀ n' : ℕ, n = n' + 1 → IsUnit (shiftedHankelMat a b s .one n') := by
  intro n' hn
  subst hn
  exact (isEvenResolventInvertible_succ_iff a b s n').mp hHt |>.2

/-- Linear combination :
for `a ≠ b`, `\widetilde H_{1,n} = (b - a)⁻¹ (a H_{3,n} + b H_{4,n})`. -/
theorem shiftedHankelMat_one_eq {a b : ℝ} (hab : a ≠ b)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    shiftedHankelMat a b s .one n =
      ((b - a)⁻¹ : ℝ) •
        ((a : ℂ) • hankelMat a b s .three n + (b : ℂ) • hankelMat a b s .four n) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h1 := congrArg (((b - a)⁻¹ : ℝ) • ·) (sub_smul_shiftedHankelMat_one_eq a b s n)
  rw [← h1]
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv,
    Complex.ofReal_sub]
  rw [← mul_assoc, ← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hba, Complex.ofReal_one, one_mul]

/-- Remark  (`0 ≤ a < b`): for `0 ≤ a`, `a < b`, and `IsHausdorffPosDefEven`,
`\widetilde H_{1,j}` is positive definite for all `j ≤ n`. -/
theorem shiftedHankelMat_one_posDef_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} {n : ℕ} (hEven : IsHausdorffPosDefEven a b s n)
    {j : ℕ} (hj : j ≤ n) :
    (shiftedHankelMat a b s .one j).PosDef := by
  have h3 := hankelMat_three_posDef_of_even hj hEven
  have h4 := hankelMat_four_posDef_of_even hj hEven
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have h4s : ((b : ℂ) • hankelMat a b s .four j).PosDef := h4.smul (Complex.zero_lt_real.mpr hb)
  have hsum : ((a : ℂ) • hankelMat a b s .three j + (b : ℂ) • hankelMat a b s .four j).PosDef := by
    rcases ha.eq_or_lt with rfl | ha'
    · simpa using h4s
    · exact (h3.smul (Complex.zero_lt_real.mpr ha')).add h4s
  have hEq :
      shiftedHankelMat a b s .one j =
        (((b - a)⁻¹ : ℝ) : ℂ) •
          ((a : ℂ) • hankelMat a b s .three j + (b : ℂ) • hankelMat a b s .four j) := by
    rw [shiftedHankelMat_one_eq hab.ne]
    ext x y
    simp [Complex.real_smul, mul_add]
  rw [hEq]
  exact hsum.smul (Complex.zero_lt_real.mpr (inv_pos.mpr (sub_pos.mpr hab)))

/-- Remark  (`a < b ≤ 0`): for `b ≤ 0`, `a < b`, and `IsHausdorffPosDefEven`,
`-\widetilde H_{1,j}` is positive definite for all `j ≤ n`. -/
theorem neg_shiftedHankelMat_one_posDef_of_nonpos {a b : ℝ} (hb : b ≤ 0) (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} {n : ℕ} (hEven : IsHausdorffPosDefEven a b s n)
    {j : ℕ} (hj : j ≤ n) :
    (-(shiftedHankelMat a b s .one j)).PosDef := by
  have h3 := hankelMat_three_posDef_of_even hj hEven
  have h4 := hankelMat_four_posDef_of_even hj hEven
  have ha : 0 < -a := neg_pos.mpr (lt_of_lt_of_le hab hb)
  have h3s : (((-a : ℝ) : ℂ) • hankelMat a b s .three j).PosDef :=
    h3.smul (Complex.zero_lt_real.mpr ha)
  have hnb : 0 ≤ -b := neg_nonneg.mpr hb
  have hsum :
      (((-a : ℝ) : ℂ) • hankelMat a b s .three j +
        ((-b : ℝ) : ℂ) • hankelMat a b s .four j).PosDef := by
    rcases hnb.eq_or_lt with hb0 | hnb'
    · have hb' : b = 0 := by linarith
      subst hb'
      simpa using h3s
    · exact h3s.add (h4.smul (Complex.zero_lt_real.mpr hnb'))
  have hEq :
      -(shiftedHankelMat a b s .one j) =
        (((b - a)⁻¹ : ℝ) : ℂ) •
          (((-a : ℝ) : ℂ) • hankelMat a b s .three j +
            ((-b : ℝ) : ℂ) • hankelMat a b s .four j) := by
    rw [shiftedHankelMat_one_eq hab.ne]
    ext x y
    simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Complex.real_smul,
      smul_eq_mul, Complex.ofReal_neg]
    ring
  rw [hEq]
  exact hsum.smul (Complex.zero_lt_real.mpr (inv_pos.mpr (sub_pos.mpr hab)))

/-- Remark : when `0 ≤ a < b`, `IsHausdorffPosDefEven a b s n` implies
`IsEvenResolventInvertible a b s n`. -/
theorem isEvenResolventInvertible_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} {n : ℕ} (hEven : IsHausdorffPosDefEven a b s n) :
    IsEvenResolventInvertible a b s n := by
  refine ⟨(shiftedHankelMat_one_posDef_of_nonneg ha hab hEven le_rfl).isUnit, ?_⟩
  cases n with
  | zero => trivial
  | succ n' => exact (shiftedHankelMat_one_posDef_of_nonneg ha hab hEven (Nat.le_succ n')).isUnit

/-- Remark : when `a < b ≤ 0`, `IsHausdorffPosDefEven a b s n` implies
`IsEvenResolventInvertible a b s n`. -/
theorem isEvenResolventInvertible_of_nonpos {a b : ℝ} (hb : b ≤ 0) (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} {n : ℕ} (hEven : IsHausdorffPosDefEven a b s n) :
    IsEvenResolventInvertible a b s n := by
  refine ⟨by simpa using (neg_shiftedHankelMat_one_posDef_of_nonpos hb hab hEven le_rfl).isUnit.neg,
    ?_⟩
  cases n with
  | zero => trivial
  | succ n' =>
    simpa using
      (neg_shiftedHankelMat_one_posDef_of_nonpos hb hab hEven (Nat.le_succ n')).isUnit.neg

end AssumptionAndRemarkZ0A

section EvenResolventDefs

variable {q : ℕ}

/-- Matrix parameter `M^{(2n+1)} = -a u_n^* \widetilde H_{1,n}^{-1} u_n`. -/
noncomputable def matMEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    Matrix (Fin q) (Fin q) ℂ :=
  -((a : ℂ) • ((uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ * uVec s n))

/-- Definitional expansion of `matMEven`. -/
theorem matMEven_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    matMEven a b s n =
      -((a : ℂ) • ((uVec s n)ᴴ * (shiftedHankelMat a b s .one n)⁻¹ * uVec s n)) := rfl

/-- Matrix parameter `N^{(2n+1)} = -b v_n^* H_{4,n}^{-1} \widetilde H_{1,n} H_{3,n}^{-1} v_n`. -/
noncomputable def matNEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    Matrix (Fin q) (Fin q) ℂ :=
  -((b : ℂ) • ((blockUnitVec n q)ᴴ * (hankelMat a b s .four n)⁻¹ *
    shiftedHankelMat a b s .one n * (hankelMat a b s .three n)⁻¹ * blockUnitVec n q))

/-- Definitional expansion of `matNEven`. -/
theorem matNEven_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    matNEven a b s n =
      -((b : ℂ) • ((blockUnitVec n q)ᴴ * (hankelMat a b s .four n)⁻¹ *
        shiftedHankelMat a b s .one n * (hankelMat a b s .three n)⁻¹ * blockUnitVec n q)) := rfl

/-- Lower-triangular coupling matrix `C^{(2n+1)}`. -/
noncomputable def matCEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  Matrix.fromBlocks 1 0 (matMEven a b s n) 1

/-- Definitional expansion of `matCEven`. -/
theorem matCEven_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    matCEven a b s n = Matrix.fromBlocks 1 0 (matMEven a b s n) 1 := rfl

/-- Upper-triangular coupling matrix `D^{(2n+1)}`. -/
noncomputable def matDEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  Matrix.fromBlocks 1 (matNEven a b s n) 0 1

/-- Definitional expansion of `matDEven`. -/
theorem matDEven_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    matDEven a b s n = Matrix.fromBlocks 1 (matNEven a b s n) 0 1 := rfl

/-- First auxiliary resolvent matrix `V_4^{(2n+1)}(z) = \widetilde V_4^{(n)}(z) C^{(2n+1)}
D^{(2n+1)}`. -/
noncomputable def auxResolventEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (z : ℂ) : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  kovalishinaResolvent a b s .four n z * matCEven a b s n * matDEven a b s n

/-- Definitional expansion of `auxResolventEven`. -/
theorem auxResolventEven_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    auxResolventEven a b s n z =
      kovalishinaResolvent a b s .four n z * matCEven a b s n * matDEven a b s n := rfl

/-- Resolvent matrix `V^{(2n+1)}(z)`. -/
noncomputable def resolventZeroEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (z : ℂ) : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  Matrix.fromBlocks 1 0 0 ((z - (a : ℂ))⁻¹ • 1) * auxResolventEven a b s n z *
    Matrix.fromBlocks 1 0 0 ((z - (a : ℂ)) • 1)

/-- Definitional expansion of `resolventZeroEven`. -/
theorem resolventZeroEven_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    resolventZeroEven a b s n z =
      Matrix.fromBlocks 1 0 0 ((z - (a : ℂ))⁻¹ • 1) * auxResolventEven a b s n z *
        Matrix.fromBlocks 1 0 0 ((z - (a : ℂ)) • 1) := rfl

/-- Top-left block `\alpha^{(2n+1)}(z)` of `U^{(2n+1)}(z)`. -/
noncomputable def resAlphaEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    Matrix (Fin q) (Fin q) ℂ :=
  (polyQ a b s .two n (star z))ᴴ * ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹

/-- Definitional expansion of `resAlphaEven`. -/
theorem resAlphaEven_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    resAlphaEven a b s n z =
      (polyQ a b s .two n (star z))ᴴ * ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹ := rfl

/-- Top-right block `\beta^{(2n+1)}(z)` of `U^{(2n+1)}(z)`. -/
noncomputable def resBetaEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    Matrix (Fin q) (Fin q) ℂ :=
  -((polyQ a b s .one (n + 1) (star z))ᴴ * ((polyP a b s .one (n + 1) (a : ℂ))ᴴ)⁻¹)

/-- Definitional expansion of `resBetaEven`. -/
theorem resBetaEven_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    resBetaEven a b s n z =
      -((polyQ a b s .one (n + 1) (star z))ᴴ * ((polyP a b s .one (n + 1) (a : ℂ))ᴴ)⁻¹) := rfl

/-- Bottom-left block `\gamma^{(2n+1)}(z)` of `U^{(2n+1)}(z)`. -/
noncomputable def resGammaEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    Matrix (Fin q) (Fin q) ℂ :=
  -(((b : ℂ) - z) * (z - (a : ℂ))) •
    ((polyP a b s .two n (star z))ᴴ * ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹)

/-- Definitional expansion of `resGammaEven`. -/
theorem resGammaEven_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    resGammaEven a b s n z =
      -(((b : ℂ) - z) * (z - (a : ℂ))) •
        ((polyP a b s .two n (star z))ᴴ * ((polyQ a b s .two n (a : ℂ))ᴴ)⁻¹) := rfl

/-- Bottom-right block `\delta^{(2n+1)}(z)` of `U^{(2n+1)}(z)`. -/
noncomputable def resDeltaEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    Matrix (Fin q) (Fin q) ℂ :=
  (polyP a b s .one (n + 1) (star z))ᴴ * ((polyP a b s .one (n + 1) (a : ℂ))ᴴ)⁻¹

/-- Definitional expansion of `resDeltaEven`. -/
theorem resDeltaEven_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    resDeltaEven a b s n z =
      (polyP a b s .one (n + 1) (star z))ᴴ * ((polyP a b s .one (n + 1) (a : ℂ))ᴴ)⁻¹ := rfl

/-- Resolvent matrix `U^{(2n+1)}(z)` normalized at `a`. -/
noncomputable def resolventPointAEven (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (z : ℂ) : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  Matrix.fromBlocks (resAlphaEven a b s n z) (resBetaEven a b s n z)
    (resGammaEven a b s n z) (resDeltaEven a b s n z)

/-- Definitional expansion of `resolventPointAEven`. -/
theorem resolventPointAEven_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (z : ℂ) :
    resolventPointAEven a b s n z =
      Matrix.fromBlocks (resAlphaEven a b s n z) (resBetaEven a b s n z)
        (resGammaEven a b s n z) (resDeltaEven a b s n z) := rfl

end EvenResolventDefs

section RemarkAA23

variable {q : ℕ}

/-- Shifted border column `\widetilde Y_{r,j} = [s_{j+1}^{(r)}; ...; s_{2j}^{(r)}]` for
`\widetilde H_{r,j}`. -/
def shiftedHankelBorderCol (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind)
    (j : ℕ) : Matrix (Fin j × Fin q) (Fin q) ℂ :=
  Matrix.of fun ⟨r₁, a₁⟩ b₁ ↦ momentSeq a b s r (j + r₁ + 1) a₁ b₁

/-- Definitional expansion of `shiftedHankelBorderCol`. -/
theorem shiftedHankelBorderCol_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind)
    (j : ℕ) :
    shiftedHankelBorderCol a b s r j =
      Matrix.of fun ⟨r₁, a₁⟩ b₁ ↦ momentSeq a b s r (j + r₁ + 1) a₁ b₁ := rfl

/-- Entrywise evaluation of `shiftedHankelBorderCol`. -/
@[simp, grind =]
theorem shiftedHankelBorderCol_apply (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (j : ℕ) (r₁ : Fin j) (a₁ b₁ : Fin q) :
    shiftedHankelBorderCol a b s r j (r₁, a₁) b₁ = momentSeq a b s r (j + r₁ + 1) a₁ b₁ := rfl

/-- Shifted Schur complement `\widehat{\widetilde H}_{r,j}` of `s_{2j+1}^{(r)}` in
`\widetilde H_{r,j}`. At `j = 0`, `\widehat{\widetilde H}_{r,0} = s_1^{(r)}`. -/
noncomputable def shiftedHankelSchur (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (j : ℕ) : Matrix (Fin q) (Fin q) ℂ :=
  match j with
  | 0 => momentSeq a b s r 1
  | j' + 1 =>
    momentSeq a b s r (2 * (j' + 1) + 1) -
      (shiftedHankelBorderCol a b s r (j' + 1))ᴴ * (shiftedHankelMat a b s r j')⁻¹ *
        shiftedHankelBorderCol a b s r (j' + 1)

/-- At `j = 0`, `\widehat{\widetilde H}_{r,0} = s_1^{(r)}`. -/
@[simp]
theorem shiftedHankelSchur_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) :
    shiftedHankelSchur a b s r 0 = momentSeq a b s r 1 := rfl

/-- Successor formula for `shiftedHankelSchur`. -/
theorem shiftedHankelSchur_succ (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind)
    (j : ℕ) :
    shiftedHankelSchur a b s r (j + 1) =
      momentSeq a b s r (2 * (j + 1) + 1) -
        (shiftedHankelBorderCol a b s r (j + 1))ᴴ * (shiftedHankelMat a b s r j)⁻¹ *
          shiftedHankelBorderCol a b s r (j + 1) := rfl

/-- Canonical shifted block column `\widetilde\Sigma_{r,j} = [-\widetilde H_{r,j-1}^{-1}
\widetilde Y_{r,j}; I_q]`, with `\widetilde\Sigma_{r,0} = I_q`. -/
noncomputable def shiftedSigmaMat (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (j : ℕ) : Matrix (Fin (j + 1) × Fin q) (Fin q) ℂ :=
  match j with
  | 0 => Matrix.of fun ⟨_, a₁⟩ b₁ ↦ (1 : Matrix (Fin q) (Fin q) ℂ) a₁ b₁
  | j' + 1 =>
    Matrix.of fun ⟨r₁, a₁⟩ b₁ ↦
      if h : (r₁ : ℕ) < j' + 1 then
        (-((shiftedHankelMat a b s r j')⁻¹ * shiftedHankelBorderCol a b s r (j' + 1)))
          (⟨r₁, h⟩, a₁) b₁
      else (1 : Matrix (Fin q) (Fin q) ℂ) a₁ b₁

/-- Entrywise evaluation of `shiftedSigmaMat` at `j = 0`. -/
@[simp]
theorem shiftedSigmaMat_zero_apply (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (r₁ : Fin 1) (a₁ b₁ : Fin q) :
    shiftedSigmaMat a b s r 0 (r₁, a₁) b₁ = (1 : Matrix (Fin q) (Fin q) ℂ) a₁ b₁ := rfl

/-- Leading entries of `shiftedSigmaMat` at `j + 1`. -/
@[simp]
theorem shiftedSigmaMat_succ_castSucc (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (j : ℕ) (r₁ : Fin (j + 1)) (a₁ b₁ : Fin q) :
    shiftedSigmaMat a b s r (j + 1) (r₁.castSucc, a₁) b₁ =
      (-((shiftedHankelMat a b s r j)⁻¹ * shiftedHankelBorderCol a b s r (j + 1))) (r₁, a₁) b₁ := by
  change (if h : (r₁.castSucc : ℕ) < j + 1 then
      (-((shiftedHankelMat a b s r j)⁻¹ * shiftedHankelBorderCol a b s r (j + 1)))
        (⟨r₁.castSucc, h⟩, a₁) b₁
    else (1 : Matrix (Fin q) (Fin q) ℂ) a₁ b₁) = _
  split_ifs with h
  · rfl
  · exact False.elim (h r₁.isLt)

/-- Trailing block of `shiftedSigmaMat` at `j + 1` equals `I_q`. -/
@[simp]
theorem shiftedSigmaMat_succ_last (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (j : ℕ) (a₁ b₁ : Fin q) :
    shiftedSigmaMat a b s r (j + 1) (Fin.last (j + 1), a₁) b₁ =
      (1 : Matrix (Fin q) (Fin q) ℂ) a₁ b₁ := by
  simp [shiftedSigmaMat]

/-- Auxiliary polynomial `\widetilde Q_{2,n}(z) = -\widetilde\Sigma_{1,n}^* R_n(z) u_n`. -/
noncomputable def tildeQTwo (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    Matrix (Fin q) (Fin q) ℂ :=
  -((shiftedSigmaMat a b s .one n)ᴴ * blockShiftResolvent n q z * uVec s n)

/-- Definitional expansion of `tildeQTwo`. -/
theorem tildeQTwo_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    tildeQTwo a b s n z =
      -((shiftedSigmaMat a b s .one n)ᴴ * blockShiftResolvent n q z * uVec s n) := rfl

/-- Block reindexing of `\widetilde H_{r,j+1}` via `splitLastBlockEquiv` into `fromBlocks`
form. -/
theorem shiftedHankelMat_succ_reindex {a b : ℝ} {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) (r : MomentKind) (j : ℕ) :
    Matrix.reindex (splitLastBlockEquiv j q) (splitLastBlockEquiv j q)
        (shiftedHankelMat a b s r (j + 1)) =
      Matrix.fromBlocks (shiftedHankelMat a b s r j) (shiftedHankelBorderCol a b s r (j + 1))
        (shiftedHankelBorderCol a b s r (j + 1))ᴴ (momentSeq a b s r (2 * (j + 1) + 1)) := by
  ext x y
  rcases x with ⟨r₁, a₁⟩ | a₁ <;> rcases y with ⟨c₁, b₁⟩ | b₁
  · simp [Matrix.reindex_apply, shiftedHankelMat_apply]
  · simp [Matrix.reindex_apply, shiftedHankelMat_apply, shiftedHankelBorderCol_apply, Nat.add_comm]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, splitLastBlockEquiv_symm_inr,
      splitLastBlockEquiv_symm_inl, shiftedHankelMat_apply, Fin.val_last, Fin.val_castSucc,
      Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, shiftedHankelBorderCol_apply]
    have hHerm := isHermitian_momentSeq a b s hs r (j + 1 + c₁ + 1)
    have hE := congrFun (congrFun hHerm a₁) b₁
    simpa [Matrix.conjTranspose_apply] using hE.symm
  · simp [Matrix.reindex_apply, shiftedHankelMat_apply, two_mul]

private lemma isHermitian_shiftedHankelSchur (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) (r : MomentKind) (j : ℕ) :
    (shiftedHankelSchur a b s r j).IsHermitian := by
  cases j with
  | zero => exact isHermitian_momentSeq a b s hs r 1
  | succ j' =>
    rw [shiftedHankelSchur_succ]
    refine (isHermitian_momentSeq a b s hs r (2 * (j' + 1) + 1)).sub ?_
    change (((shiftedHankelBorderCol a b s r (j' + 1))ᴴ * (shiftedHankelMat a b s r j')⁻¹ *
        shiftedHankelBorderCol a b s r (j' + 1))ᴴ) = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_nonsing_inv, (isHermitian_shiftedHankelMat a b s hs r j').eq,
      Matrix.mul_assoc]

/-- Shifted Schur complement column identity `\widetilde H_{r,j} * \widetilde\Sigma_{r,j} =
[0; \widehat{\widetilde H}_{r,j}]`, requiring only invertibility of `\widetilde H_{r,j-1}`
when `j ≥ 1`. -/
theorem shiftedHankelMat_mul_shiftedSigmaMat_apply_of_isUnit (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {r : MomentKind} {j : ℕ}
    (hHt : ∀ j' : ℕ, j = j' + 1 → IsUnit (shiftedHankelMat a b s r j'))
    (r₁ : Fin (j + 1)) (a₁ b₁ : Fin q) :
    (shiftedHankelMat a b s r j * shiftedSigmaMat a b s r j) (r₁, a₁) b₁ =
      if (r₁ : ℕ) = j then shiftedHankelSchur a b s r j a₁ b₁ else 0 := by
  cases j with
  | zero =>
    fin_cases r₁
    simp only [↓reduceIte, shiftedHankelSchur_zero, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (0 : Fin 1)]
    · rw [Finset.sum_eq_single b₁]
      · simp
      · intro x _hmem hxb; simp [shiftedSigmaMat_zero_apply, Matrix.one_apply_ne hxb]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro c _hmem hc; exact False.elim (hc (Fin.ext (Fin.val_eq_zero c)))
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  | succ j' =>
    have hUnit := hHt j' rfl
    have hTop : ∀ k : Fin (j' + 1),
        (shiftedHankelMat a b s r (j' + 1) * shiftedSigmaMat a b s r (j' + 1))
          (k.castSucc, a₁) b₁ = 0 := by
      intro k
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
      have h1 :
          ∑ x : Fin (j' + 1), ∑ y : Fin q,
              shiftedHankelMat a b s r (j' + 1) (k.castSucc, a₁) (x.castSucc, y) *
                shiftedSigmaMat a b s r (j' + 1) (x.castSucc, y) b₁ =
            (-(shiftedHankelBorderCol a b s r (j' + 1))) (k, a₁) b₁ := by
        have hmul :
            -(shiftedHankelBorderCol a b s r (j' + 1)) =
              shiftedHankelMat a b s r j' *
                (-((shiftedHankelMat a b s r j')⁻¹ *
                  shiftedHankelBorderCol a b s r (j' + 1))) := by
          rw [Matrix.mul_neg, ← Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ (isUnit_det_of_isUnit hUnit), Matrix.one_mul]
        rw [hmul, Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _hmemx ↦ Finset.sum_congr rfl fun y _hmemy ↦ ?_
        rw [shiftedSigmaMat_succ_castSucc]
        simp [shiftedHankelMat_apply]
      have h2 :
          ∑ y : Fin q,
              shiftedHankelMat a b s r (j' + 1) (k.castSucc, a₁) (Fin.last (j' + 1), y) *
                shiftedSigmaMat a b s r (j' + 1) (Fin.last (j' + 1), y) b₁ =
            shiftedHankelBorderCol a b s r (j' + 1) (k, a₁) b₁ := by
        rw [Finset.sum_eq_single b₁]
        · simp [shiftedHankelMat_apply, shiftedHankelBorderCol_apply, Nat.add_comm]
        · intro y _hmem hyb; simp [shiftedSigmaMat_succ_last, Matrix.one_apply_ne hyb]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [h1, h2]
      simp
    have hBot :
        (shiftedHankelMat a b s r (j' + 1) * shiftedSigmaMat a b s r (j' + 1))
            (Fin.last (j' + 1), a₁) b₁ =
          shiftedHankelSchur a b s r (j' + 1) a₁ b₁ := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
      have h1 :
          ∑ x : Fin (j' + 1), ∑ y : Fin q,
              shiftedHankelMat a b s r (j' + 1) (Fin.last (j' + 1), a₁) (x.castSucc, y) *
                shiftedSigmaMat a b s r (j' + 1) (x.castSucc, y) b₁ =
            -((shiftedHankelBorderCol a b s r (j' + 1))ᴴ * (shiftedHankelMat a b s r j')⁻¹ *
              shiftedHankelBorderCol a b s r (j' + 1)) a₁ b₁ := by
        rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _hmemx ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _hmemy ↦ ?_
        rw [shiftedSigmaMat_succ_castSucc, Matrix.neg_apply, mul_neg]
        congr 1
        have hHerm := isHermitian_momentSeq a b s hs r ((x : ℕ) + (j' + 1) + 1)
        have hE := congrFun (congrFun hHerm a₁) y
        simp only [Matrix.conjTranspose_apply, shiftedHankelMat_apply, shiftedHankelBorderCol_apply,
          Fin.val_last, Fin.val_castSucc] at hE ⊢
        rw [Nat.add_comm (j' + 1) (x : ℕ), ← hE]
      have h2 :
          ∑ y : Fin q,
              shiftedHankelMat a b s r (j' + 1) (Fin.last (j' + 1), a₁) (Fin.last (j' + 1), y) *
                shiftedSigmaMat a b s r (j' + 1) (Fin.last (j' + 1), y) b₁ =
            momentSeq a b s r (2 * (j' + 1) + 1) a₁ b₁ := by
        rw [Finset.sum_eq_single b₁]
        · simp [shiftedHankelMat_apply, two_mul]
        · intro y _hmem hyb; simp [shiftedSigmaMat_succ_last, Matrix.one_apply_ne hyb]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      rw [h1, h2, shiftedHankelSchur_succ, Matrix.sub_apply]
      ring
    by_cases hr : (r₁ : ℕ) = j' + 1
    · have hrEq : r₁ = Fin.last (j' + 1) := Fin.ext (by simpa using hr)
      subst hrEq
      simpa using hBot
    · have hrLt : (r₁ : ℕ) < j' + 1 := by omega
      let k : Fin (j' + 1) := ⟨r₁, hrLt⟩
      have hkEq : r₁ = k.castSucc := Fin.ext rfl
      rw [hkEq, hTop k]
      simp [k.isLt.ne]

/-- Adjoint shifted Schur complement row identity `\widetilde\Sigma_{r,j}^* \widetilde H_{r,j}
= [0, \widehat{\widetilde H}_{r,j}]`. -/
theorem conjTranspose_shiftedSigmaMat_mul_shiftedHankelMat_apply_of_isUnit (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {r : MomentKind} {j : ℕ}
    (hHt : ∀ j' : ℕ, j = j' + 1 → IsUnit (shiftedHankelMat a b s r j'))
    (a₁ : Fin q) (c₁ : Fin (j + 1)) (b₁ : Fin q) :
    ((shiftedSigmaMat a b s r j)ᴴ * shiftedHankelMat a b s r j) a₁ (c₁, b₁) =
      if (c₁ : ℕ) = j then shiftedHankelSchur a b s r j a₁ b₁ else 0 := by
  have hS := isHermitian_shiftedHankelSchur a b s hs r j
  have hHM := isHermitian_shiftedHankelMat a b s hs r j
  have hEntry :
      ((shiftedSigmaMat a b s r j)ᴴ * shiftedHankelMat a b s r j) a₁ (c₁, b₁) =
        star ((shiftedHankelMat a b s r j * shiftedSigmaMat a b s r j) (c₁, b₁) a₁) := by
    rw [← Matrix.conjTranspose_apply (shiftedHankelMat a b s r j * shiftedSigmaMat a b s r j)
        (c₁, b₁) a₁, Matrix.conjTranspose_mul, hHM.eq]
  rw [hEntry, shiftedHankelMat_mul_shiftedSigmaMat_apply_of_isUnit a b s hs hHt]
  split_ifs with hc
  · have hE := congrFun (congrFun hS a₁) b₁
    simpa [Matrix.conjTranspose_apply] using hE
  · simp

/-- Multiplication by any `X` extracts `\widehat{\widetilde H}_{r,j}` times the last block of
`X` via `\widetilde\Sigma_{r,j}^* \widetilde H_{r,j}`. -/
theorem conjTranspose_shiftedSigmaMat_mul_shiftedHankelMat_mul_col_of_isUnit {nCols : Type*}
    (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    {r : MomentKind} {j : ℕ}
    (hHt : ∀ j' : ℕ, j = j' + 1 → IsUnit (shiftedHankelMat a b s r j'))
    (X : Matrix (Fin (j + 1) × Fin q) nCols ℂ) :
    (shiftedSigmaMat a b s r j)ᴴ * shiftedHankelMat a b s r j * X =
      shiftedHankelSchur a b s r j * Matrix.of (fun a₁ c₁ ↦ X (Fin.last j, a₁) c₁) := by
  ext a₁ c₁
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_eq_single (Fin.last j)]
  · refine Finset.sum_congr rfl fun y _hmemy ↦ ?_
    rw [conjTranspose_shiftedSigmaMat_mul_shiftedHankelMat_apply_of_isUnit a b s hs hHt]
    simp
  · intro x _hmemx hx
    exact Finset.sum_eq_zero fun y _hmemy ↦ by
      have hx' : (x : ℕ) ≠ j := fun heq ↦ hx (Fin.ext (by simpa using heq))
      rw [conjTranspose_shiftedSigmaMat_mul_shiftedHankelMat_apply_of_isUnit a b s hs hHt]
      simp [hx']
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Remark (a):
`\widehat{\widetilde H}_{1,n} = -\widetilde Q_{2,n}(0) P_{1,n+1}^*(0)`. -/
theorem shiftedHankelSchur_one_eq_neg_tildeQTwo_mul_conjTranspose_polyP_one (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hH1 : IsUnit (hankelMat a b s .one n))
    (hHtp : ∀ n' : ℕ, n = n' + 1 → IsUnit (shiftedHankelMat a b s .one n')) :
    shiftedHankelSchur a b s .one n =
      -(tildeQTwo a b s n 0 * (polyP a b s .one (n + 1) 0)ᴴ) := by
  have hV4 :=
    uVec_mul_conjTranspose_blockUnitVec_sub_shiftedHankelMat_mul_conjTranspose_blockShiftL1 a b s n
  have hHtL1 :
      shiftedHankelMat a b s .one n * (blockShiftL1 (n + 1) q)ᴴ =
        uVec s n * (blockUnitVec (n + 1) q)ᴴ +
          (blockShiftL2 (n + 1) q)ᴴ * hankelMat a b s .one (n + 1) := by
    rw [← sub_eq_zero]
    have hre :
        shiftedHankelMat a b s .one n * (blockShiftL1 (n + 1) q)ᴴ -
            (uVec s n * (blockUnitVec (n + 1) q)ᴴ +
              (blockShiftL2 (n + 1) q)ᴴ * hankelMat a b s .one (n + 1)) =
          -(uVec s n * (blockUnitVec (n + 1) q)ᴴ -
            shiftedHankelMat a b s .one n * (blockShiftL1 (n + 1) q)ᴴ +
            (blockShiftL2 (n + 1) q)ᴴ * hankelMat a b s .one (n + 1)) := by abel
    rw [hre, hV4, neg_zero]
  have hlast :
      Matrix.of (fun a₁ c₁ ↦
          ((blockShiftL1 (n + 1) q)ᴴ * sigmaMat a b s .one (n + 1)) (Fin.last n, a₁) c₁) = 1 := by
    ext a₁ c₁
    rw [Matrix.of_apply, conjTranspose_blockShiftL1_mul_col_apply, Fin.succ_last,
      sigmaMat_succ_last]
  have hcol :=
    conjTranspose_shiftedSigmaMat_mul_shiftedHankelMat_mul_col_of_isUnit a b s hs hHtp
      ((blockShiftL1 (n + 1) q)ᴴ * sigmaMat a b s .one (n + 1))
  rw [hlast, Matrix.mul_one] at hcol
  have hnull := conjTranspose_blockShiftL2_mul_hankelMat_mul_sigmaMat_of_isUnit a b s hH1
  have hQ : tildeQTwo a b s n 0 = -((shiftedSigmaMat a b s .one n)ᴴ * uVec s n) := by
    rw [tildeQTwo_def, blockShiftResolvent_zero, Matrix.mul_one]
  calc
    shiftedHankelSchur a b s .one n
        = (shiftedSigmaMat a b s .one n)ᴴ *
            (shiftedHankelMat a b s .one n * (blockShiftL1 (n + 1) q)ᴴ) *
            sigmaMat a b s .one (n + 1) := by
          rw [← hcol]
          simp only [Matrix.mul_assoc]
    _ = (shiftedSigmaMat a b s .one n)ᴴ *
            (uVec s n * (blockUnitVec (n + 1) q)ᴴ +
              (blockShiftL2 (n + 1) q)ᴴ * hankelMat a b s .one (n + 1)) *
            sigmaMat a b s .one (n + 1) := by rw [hHtL1]
    _ = ((shiftedSigmaMat a b s .one n)ᴴ * uVec s n) *
            ((blockUnitVec (n + 1) q)ᴴ * sigmaMat a b s .one (n + 1)) +
          (shiftedSigmaMat a b s .one n)ᴴ *
            ((blockShiftL2 (n + 1) q)ᴴ *
              (hankelMat a b s .one (n + 1) * sigmaMat a b s .one (n + 1))) := by
          rw [Matrix.mul_add, Matrix.add_mul]
          simp only [Matrix.mul_assoc]
    _ = -(tildeQTwo a b s n 0 * (polyP a b s .one (n + 1) 0)ᴴ) := by
          rw [hnull, Matrix.mul_zero, add_zero, ← conjTranspose_polyP_eval_zero, hQ, Matrix.neg_mul,
            neg_neg]

/-- Remark (b), part 1: under `IsEvenResolventInvertible`, the shifted Schur
complement `\widehat{\widetilde H}_{1,n}` is invertible. -/
theorem isUnit_shiftedHankelSchur_one (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hHt : IsEvenResolventInvertible a b s n) :
    IsUnit (shiftedHankelSchur a b s .one n) := by
  cases n with
  | zero =>
    have hH0 : IsUnit (shiftedHankelMat a b s .one 0) :=
      isUnit_shiftedHankelMat_one_of_even_invertible hHt
    let e : Fin q ≃ Fin 1 × Fin q :=
      { toFun := fun a₁ ↦ (0, a₁)
        invFun := fun p ↦ p.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨r, _⟩ ↦ by fin_cases r; rfl }
    have hEq :
        shiftedHankelSchur a b s .one 0 =
          Matrix.reindex e.symm e.symm (shiftedHankelMat a b s .one 0) := by
      ext a₁ b₁
      simp [e, Matrix.reindex_apply, shiftedHankelMat_apply]
    rw [hEq, Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self]
    exact isUnit_det_of_isUnit hH0
  | succ n' =>
    obtain ⟨hHn1, hHn⟩ := (isEvenResolventInvertible_succ_iff a b s n').mp hHt
    let A := shiftedHankelMat a b s .one n'
    let B := shiftedHankelBorderCol a b s .one (n' + 1)
    let S := shiftedHankelSchur a b s .one (n' + 1)
    let C := momentSeq a b s .one (2 * (n' + 1) + 1)
    have hAdet : IsUnit A.det := isUnit_det_of_isUnit hHn
    have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
    have hAinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAdet
    let L : Matrix ((Fin (n' + 1) × Fin q) ⊕ Fin q) ((Fin (n' + 1) × Fin q) ⊕ Fin q) ℂ :=
      Matrix.fromBlocks 1 0 (Bᴴ * A⁻¹) 1
    let D : Matrix ((Fin (n' + 1) × Fin q) ⊕ Fin q) ((Fin (n' + 1) × Fin q) ⊕ Fin q) ℂ :=
      Matrix.fromBlocks A 0 0 S
    let U : Matrix ((Fin (n' + 1) × Fin q) ⊕ Fin q) ((Fin (n' + 1) × Fin q) ⊕ Fin q) ℂ :=
      Matrix.fromBlocks 1 (A⁻¹ * B) 0 1
    have hFac : Matrix.fromBlocks A B Bᴴ C = L * D * U := by
      rw [show L * D * U =
          Matrix.fromBlocks A (A * (A⁻¹ * B)) (Bᴴ * A⁻¹ * A)
            (Bᴴ * A⁻¹ * A * (A⁻¹ * B) + S) by
          simp only [L, D, U, Matrix.fromBlocks_multiply]
          simp]
      rw [← Matrix.mul_assoc A A⁻¹ B, hAAinv, Matrix.one_mul,
        Matrix.mul_assoc (Bᴴ) A⁻¹ A, hAinvA, Matrix.mul_one]
      have hC : Bᴴ * (A⁻¹ * B) + S = C := by
        rw [← Matrix.mul_assoc Bᴴ A⁻¹ B]
        change Bᴴ * A⁻¹ * B + (C - Bᴴ * A⁻¹ * B) = C
        abel
      rw [hC]
    have hReidx :
        IsUnit (Matrix.reindex (splitLastBlockEquiv n' q) (splitLastBlockEquiv n' q)
          (shiftedHankelMat a b s .one (n' + 1))) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self]
      exact isUnit_det_of_isUnit hHn1
    rw [shiftedHankelMat_succ_reindex hs .one n', hFac] at hReidx
    have hL : IsUnit L := (Matrix.isUnit_fromBlocks_zero₁₂).mpr ⟨isUnit_one, isUnit_one⟩
    have hU : IsUnit U := (Matrix.isUnit_fromBlocks_zero₂₁).mpr ⟨isUnit_one, isUnit_one⟩
    have hDdet : IsUnit D.det := by
      have hdet := isUnit_det_of_isUnit hReidx
      rw [Matrix.det_mul, Matrix.det_mul, IsUnit.mul_iff, IsUnit.mul_iff] at hdet
      exact hdet.1.2
    have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr hDdet
    have hAS : IsUnit A ∧ IsUnit S := (Matrix.isUnit_fromBlocks_zero₂₁).mp hD
    exact hAS.2

/-- Remark (b), part 2 (general `IsUnit` form): `P_{1,n+1}(0)` is invertible
whenever `H_{1,n}` is invertible and `IsEvenResolventInvertible a b s n` holds. -/
theorem isUnit_polyP_one_at_zero_of_isUnit (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) {n : ℕ} (hH1 : IsUnit (hankelMat a b s .one n))
    (hHt : IsEvenResolventInvertible a b s n) :
    IsUnit (polyP a b s .one (n + 1) 0) := by
  have hS := isUnit_shiftedHankelSchur_one a b s hs hHt
  have hHtp := isUnit_shiftedHankelMat_one_pred_of_even_invertible hHt
  rw [shiftedHankelSchur_one_eq_neg_tildeQTwo_mul_conjTranspose_polyP_one a b s hs hH1 hHtp] at hS
  exact (isUnit_pair_of_neg_mul_conjTranspose hS).2

/-- Remark (b) (even Hausdorff case): for `a < b`, `IsHausdorffPosDefEven`,
and `IsEvenResolventInvertible`, `P_{1,n+1}(0)` is invertible. -/
theorem isUnit_polyP_one_at_zero_of_even {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n : ℕ}
    (hEven : IsHausdorffPosDefEven a b s n) (hHt : IsEvenResolventInvertible a b s n) :
    IsUnit (polyP a b s .one (n + 1) 0) :=
  isUnit_polyP_one_at_zero_of_isUnit a b s hs
    (hankelMat_one_posDef_of_even hab le_rfl hEven).isUnit hHt

end RemarkAA23

end Papers.arxiv_2210_00374
