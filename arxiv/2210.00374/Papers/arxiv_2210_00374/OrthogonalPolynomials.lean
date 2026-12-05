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

public import Papers.arxiv_2210_00374.HankelIdentities

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Abel

/-!
# Orthogonal Matrix Polynomials of the First and Second Kind

Orthogonal matrix polynomials of the first and second kind and Section 2.3
algebraic identities (, , –,
) for `arXiv:2210.00374`.

## Main declarations

- `Papers.arxiv_2210_00374.polyP` (`P_{r,j}(z) = \Sigma_{r,j}^* R_j(z) v_j`),
  `Papers.arxiv_2210_00374.polyQ` (`Q_{r,j}(z)` for `r = 1, 2, 3, 4`).
- `Papers.arxiv_2210_00374.sigmaMat_three_eq_four`, `polyP_three_eq_four`,
  `polyQ_three_eq_neg_four`: parameter symmetries.
- `Papers.arxiv_2210_00374.polyQ_mul_conjTranspose_polyP`: symmetry
  `Q_{r,j}(z) P_{r,j}(\bar z)^* = P_{r,j}(z) Q_{r,j}(\bar z)^*`.
- `Papers.arxiv_2210_00374.hankelSchur_one_eq`, `hankelSchur_two_eq`, `hankelSchur_three_eq`,
  `hankelSchur_four_eq`: Schur-complement factorizations (–).
- `Papers.arxiv_2210_00374.isUnit_polyP_one_at_a_of_even`, `isUnit_polyQ_four_at_a_of_even`,
  `isUnit_polyQ_two_at_a_of_even`, `isUnit_polyP_three_at_a_of_even`, and odd counterparts.

## Source correspondence

- `TWO-submitted-2022-10-01.tex`:
  - Section 2.3 (lines 1018–1118): Definition , ,
    , –, .

## Formalization Notes

- Definition  (, line 1032) writes
  `-\Sigma_{2,j}^*(z) R_j(z) u_{2,j}` with `z` placed on `\Sigma_{2,j}` rather than `u_{2,j}(z)`
  (`polyQ_two`).
- Remark  (line 1051) writes `\Sigma_{3,j}(a) = -\Sigma_{4,j}(a)`, whereas both
  `H_{3,j-1}(a) = -H_{4,j-1}(a)` and `Y_{3,j}(a) = -Y_{4,j}(a)` carry a minus sign, so the signs
  cancel and `\Sigma_{3,j}(a) = +\Sigma_{4,j}(a)` (`sigmaMat_three_eq_four`). Consequently
  `P_{3,n}(a, z) = P_{4,n}(a, z)` and `Q_{3,n}(a, z) = -Q_{4,n}(a, z)` both hold.
-/

@[expose] public section

open Complex Matrix
open scoped ComplexConjugate ComplexOrder

namespace Papers.arxiv_2210_00374

section BlockHelpers

variable {q : ℕ}

private lemma sum_prod_ite_left {α : Type*} [Fintype α] [DecidableEq α] (c₀ : α) (b₀ : Fin q)
    (f : α → Fin q → ℂ) :
    (∑ c : α, ∑ y : Fin q, f c y * if c = c₀ ∧ y = b₀ then (1 : ℂ) else 0) = f c₀ b₀ := by
  rw [Finset.sum_eq_single c₀]
  · rw [Finset.sum_eq_single b₀]
    · simp
    · intro y _ hy; simp [hy]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · intro c _ hc; exact Finset.sum_eq_zero fun y _ ↦ by simp [hc]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma sum_prod_ite_right {α : Type*} [Fintype α] [DecidableEq α] (c₀ : α) (a₀ : Fin q)
    (g : α → Fin q → ℂ) :
    (∑ c : α, ∑ y : Fin q, (if c = c₀ ∧ y = a₀ then (1 : ℂ) else 0) * g c y) = g c₀ a₀ := by
  rw [Finset.sum_eq_single c₀]
  · rw [Finset.sum_eq_single a₀]
    · simp
    · intro y _ hy; simp [hy]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · intro c _ hc; exact Finset.sum_eq_zero fun y _ ↦ by simp [hc]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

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

private lemma mul_conjTranspose_blockUnitVec_apply {nRows : Type*} {j : ℕ}
    (w : Matrix nRows (Fin q) ℂ) (x : nRows) (c : Fin (j + 1)) (b₁ : Fin q) :
    (w * (blockUnitVec j q)ᴴ) x (c, b₁) = if (c : ℕ) = 0 then w x b₁ else 0 := by
  rw [Matrix.mul_apply]; by_cases hc : (c : ℕ) = 0
  · simp only [hc, ↓reduceIte]; rw [Finset.sum_eq_single b₁]
    · simp [Matrix.conjTranspose_apply, blockUnitVec_apply, hc]
    · intro y _ hy; simp [Matrix.conjTranspose_apply, blockUnitVec_apply, hy.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · simp only [hc, ↓reduceIte]
    exact Finset.sum_eq_zero fun y _ ↦ by simp [Matrix.conjTranspose_apply, blockUnitVec_apply, hc]

private lemma conjTranspose_blockShiftL2_mul_col_apply {nCols : Type*} {j : ℕ}
    (M : Matrix (Fin (j + 2) × Fin q) nCols ℂ) (r : Fin (j + 1)) (a₁ : Fin q) (b : nCols) :
    ((blockShiftL2 (j + 1) q)ᴴ * M) (r, a₁) b = M (r.castSucc, a₁) b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simpa [blockShiftL2_apply, Fin.ext_iff] using
    sum_prod_ite_right r.castSucc a₁ (fun c y ↦ M (c, y) b)

private lemma conjTranspose_blockShiftL1_mul_col_apply {nCols : Type*} {j : ℕ}
    (M : Matrix (Fin (j + 2) × Fin q) nCols ℂ) (r : Fin (j + 1)) (a₁ : Fin q) (b : nCols) :
    ((blockShiftL1 (j + 1) q)ᴴ * M) (r, a₁) b = M (r.succ, a₁) b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simpa [blockShiftL1_apply, Fin.ext_iff, eq_comm] using
    sum_prod_ite_right r.succ a₁ (fun c y ↦ M (c, y) b)

private lemma mul_blockShiftL1_apply {nRows : Type*} {j : ℕ}
    (M : Matrix nRows (Fin (j + 2) × Fin q) ℂ) (x : nRows) (c : Fin (j + 1)) (b₁ : Fin q) :
    (M * blockShiftL1 (j + 1) q) x (c, b₁) = M x (c.succ, b₁) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simpa [blockShiftL1_apply, Fin.ext_iff] using
    sum_prod_ite_left c.succ b₁ (fun k y ↦ M x (k, y))

private lemma mul_conjTranspose_blockShift_general {nRows : Type*} {m n : ℕ} (hmn : m ≤ n + 1)
    (M : Matrix nRows (Fin (n + 1) × Fin q) ℂ)
    (S : Matrix (Fin (m + 1) × Fin q) (Fin (n + 1) × Fin q) ℂ)
    (hS : ∀ (c : Fin (m + 1)) (b₁ : Fin q) (k : Fin (n + 1)) (y : Fin q),
      S (c, b₁) (k, y) = if (c : ℕ) = (k : ℕ) + 1 ∧ b₁ = y then 1 else 0)
    (x : nRows) (c : Fin (m + 1)) (b₁ : Fin q) :
    (M * Sᴴ) x (c, b₁) =
      if hc : (c : ℕ) = 0 then 0 else M x (⟨(c : ℕ) - 1, by omega⟩, b₁) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]; by_cases hc : (c : ℕ) = 0
  · simp only [hc, ↓reduceDIte]
    exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun y _ ↦ by
      have hck : (c : ℕ) ≠ (k : ℕ) + 1 := by omega
      rw [Matrix.conjTranspose_apply, hS, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hck),
        star_zero, mul_zero]
  · simp only [hc, ↓reduceDIte]
    let k₀ : Fin (n + 1) := ⟨(c : ℕ) - 1, by omega⟩
    have hck0 : (c : ℕ) = (k₀ : ℕ) + 1 := by simp [k₀]; omega
    rw [Finset.sum_eq_single k₀]
    · rw [Finset.sum_eq_single b₁]
      · simp [Matrix.conjTranspose_apply, hS, hck0]
      · intro y _ hy; simp [Matrix.conjTranspose_apply, hS, hy.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · intro k _ hk; exact Finset.sum_eq_zero fun y _ ↦ by
        have hck : (c : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hk (Fin.ext (by simp [k₀]; omega))
        simp [Matrix.conjTranspose_apply, hS, hck]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))

end BlockHelpers

section OrthogonalPolyDefs

variable {q : ℕ}

/-- Orthogonal matrix polynomial of the first kind:
`P_{r,j}(z) = \Sigma_{r,j}ᴴ * R_j(z) * v_j`, recovering `P_{r,0}(z) = I` at `j = 0`. -/
noncomputable def polyP (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (j : ℕ) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  (sigmaMat a b s r j)ᴴ * blockShiftResolvent j q z * blockUnitVec j q

/-- Definitional expansion of `polyP`. -/
theorem polyP_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (j : ℕ)
    (z : ℂ) :
    polyP a b s r j z = (sigmaMat a b s r j)ᴴ * blockShiftResolvent j q z * blockUnitVec j q :=
  rfl

private lemma conjTranspose_sigmaMat_zero_mul {a b : ℝ}
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} {r : MomentKind} {nCols : Type*}
    (v : Matrix (Fin 1 × Fin q) nCols ℂ) :
    (sigmaMat a b s r 0)ᴴ * v = Matrix.of fun a₁ b₁ ↦ v (0, a₁) b₁ := by
  ext a₁ b₁
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Finset.sum_eq_single a₁]
  · simp [Matrix.conjTranspose_apply, sigmaMat_zero_apply]
  · intro x _ hx; simp [Matrix.conjTranspose_apply, sigmaMat_zero_apply, hx]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- At `j = 0`, `P_{r,0}(z) = I`. -/
@[simp] theorem polyP_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind)
    (z : ℂ) : polyP a b s r 0 z = 1 := by
  rw [polyP_def, blockShiftResolvent_zero_idx, Matrix.mul_one, conjTranspose_sigmaMat_zero_mul]
  ext a₁ b₁; simp [Matrix.one_apply]

/-- Evaluation of `P_{r,j}` at `z = 0`: `P_{r,j}(0) = \Sigma_{r,j}ᴴ * v_j`. -/
theorem polyP_eval_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (j : ℕ) :
    polyP a b s r j 0 = (sigmaMat a b s r j)ᴴ * blockUnitVec j q := by
  rw [polyP_def, blockShiftResolvent_zero, Matrix.mul_one]

/-- Conjugate transpose of `P_{r,j}(z)`: `P_{r,j}(z)ᴴ = v_jᴴ * R_j(z)ᴴ * \Sigma_{r,j}`. -/
theorem conjTranspose_polyP (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind)
    (j : ℕ) (z : ℂ) :
    (polyP a b s r j z)ᴴ =
      (blockUnitVec j q)ᴴ * (blockShiftResolvent j q z)ᴴ * sigmaMat a b s r j := by
  rw [polyP_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Conjugate transpose of `P_{r,j}(0)`: `P_{r,j}(0)ᴴ = v_jᴴ * \Sigma_{r,j}`. -/
theorem conjTranspose_polyP_eval_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (j : ℕ) :
    (polyP a b s r j 0)ᴴ = (blockUnitVec j q)ᴴ * sigmaMat a b s r j := by
  rw [polyP_eval_zero, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Orthogonal matrix polynomial of the second kind
(, –). -/
noncomputable def polyQ (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (j : ℕ) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  match r with
  | .one => -((sigmaMat a b s .one j)ᴴ * blockShiftResolvent j q z * uVec1 s j)
  | .two => -((sigmaMat a b s .two j)ᴴ * blockShiftResolvent j q z * uVec2 a b s j z)
  | .three => (sigmaMat a b s .three j)ᴴ * blockShiftResolvent j q z * uVec3 b s j
  | .four => (sigmaMat a b s .four j)ᴴ * blockShiftResolvent j q z * uVec4 a s j

/-- Definitional expansion of `polyQ` for `r = 1`. -/
theorem polyQ_one (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (z : ℂ) :
    polyQ a b s .one j z = -((sigmaMat a b s .one j)ᴴ * blockShiftResolvent j q z * uVec1 s j) :=
  rfl

/-- Definitional expansion of `polyQ` for `r = 2` (with `z` parameter on `u_{2,j}(z)`). -/
theorem polyQ_two (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (z : ℂ) :
    polyQ a b s .two j z =
      -((sigmaMat a b s .two j)ᴴ * blockShiftResolvent j q z * uVec2 a b s j z) := rfl

/-- Definitional expansion of `polyQ` for `r = 3`. -/
theorem polyQ_three (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (z : ℂ) :
    polyQ a b s .three j z =
      (sigmaMat a b s .three j)ᴴ * blockShiftResolvent j q z * uVec3 b s j := rfl

/-- Definitional expansion of `polyQ` for `r = 4`. -/
theorem polyQ_four (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (z : ℂ) :
    polyQ a b s .four j z =
      (sigmaMat a b s .four j)ᴴ * blockShiftResolvent j q z * uVec4 a s j := rfl

/-- At `j = 0`, `Q_{1,0}(z) = 0`. -/
@[simp] theorem polyQ_zero_one (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (z : ℂ) :
    polyQ a b s .one 0 z = 0 := by rw [polyQ_one, uVec1_zero, Matrix.mul_zero, neg_zero]

/-- At `j = 0`, `Q_{2,0}(z) = -(-(a + b) s_0 + s_1 + z s_0)`. -/
theorem polyQ_zero_two (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (z : ℂ) :
    polyQ a b s .two 0 z = -(-((a + b : ℝ) : ℂ) • s 0 + s 1 + z • s 0) := by
  rw [polyQ_two, blockShiftResolvent_zero_idx, Matrix.mul_one, conjTranspose_sigmaMat_zero_mul]
  ext a₁ b₁; simp [uVec2_zero]

/-- At `j = 0`, `Q_{3,0}(z) = s_0`. -/
@[simp] theorem polyQ_zero_three (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (z : ℂ) :
    polyQ a b s .three 0 z = s 0 := by
  rw [polyQ_three, blockShiftResolvent_zero_idx, Matrix.mul_one, conjTranspose_sigmaMat_zero_mul]
  ext a₁ b₁; simp

/-- At `j = 0`, `Q_{4,0}(z) = -s_0`. -/
@[simp] theorem polyQ_zero_four (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (z : ℂ) :
    polyQ a b s .four 0 z = -s 0 := by
  rw [polyQ_four, blockShiftResolvent_zero_idx, Matrix.mul_one, conjTranspose_sigmaMat_zero_mul]
  ext a₁ b₁; simp

/-- Evaluation of `Q_{1,j}` at `z = 0`: `Q_{1,j}(0) = -\Sigma_{1,j}ᴴ * u_{1,j}`. -/
theorem polyQ_one_eval_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    polyQ a b s .one j 0 = -((sigmaMat a b s .one j)ᴴ * uVec1 s j) := by
  rw [polyQ_one, blockShiftResolvent_zero, Matrix.mul_one]

/-- Evaluation of `Q_{2,j}` at `z = 0`: `Q_{2,j}(0) = -\Sigma_{2,j}ᴴ * \widehat u_{2,j}`. -/
@[simp] theorem polyQ_two_eval_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    polyQ a b s .two j 0 = -((sigmaMat a b s .two j)ᴴ * uVec2Hat a b s j) := by
  rw [polyQ_two, blockShiftResolvent_zero, Matrix.mul_one, uVec2_eval_zero]

/-- Evaluation of `Q_{3,j}` at `z = 0`: `Q_{3,j}(0) = \Sigma_{3,j}ᴴ * u_{3,j}`. -/
theorem polyQ_three_eval_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    polyQ a b s .three j 0 = (sigmaMat a b s .three j)ᴴ * uVec3 b s j := by
  rw [polyQ_three, blockShiftResolvent_zero, Matrix.mul_one]

/-- Evaluation of `Q_{4,j}` at `z = 0`: `Q_{4,j}(0) = \Sigma_{4,j}ᴴ * u_{4,j}`. -/
theorem polyQ_four_eval_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    polyQ a b s .four j 0 = (sigmaMat a b s .four j)ᴴ * uVec4 a s j := by
  rw [polyQ_four, blockShiftResolvent_zero, Matrix.mul_one]

/-- Conjugate transpose of `Q_{1,j}(z)`. -/
theorem conjTranspose_polyQ_one (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (z : ℂ) :
    (polyQ a b s .one j z)ᴴ =
      -((uVec1 s j)ᴴ * (blockShiftResolvent j q z)ᴴ * sigmaMat a b s .one j) := by
  rw [polyQ_one, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Conjugate transpose of `Q_{2,j}(z)`. -/
theorem conjTranspose_polyQ_two (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (z : ℂ) :
    (polyQ a b s .two j z)ᴴ =
      -((uVec2 a b s j z)ᴴ * (blockShiftResolvent j q z)ᴴ * sigmaMat a b s .two j) := by
  rw [polyQ_two, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Conjugate transpose of `Q_{3,j}(z)`. -/
theorem conjTranspose_polyQ_three (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (z : ℂ) :
    (polyQ a b s .three j z)ᴴ =
      (uVec3 b s j)ᴴ * (blockShiftResolvent j q z)ᴴ * sigmaMat a b s .three j := by
  rw [polyQ_three, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Conjugate transpose of `Q_{4,j}(z)`. -/
theorem conjTranspose_polyQ_four (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (z : ℂ) :
    (polyQ a b s .four j z)ᴴ =
      (uVec4 a s j)ᴴ * (blockShiftResolvent j q z)ᴴ * sigmaMat a b s .four j := by
  rw [polyQ_four, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Entrywise formula for `v_jᴴ * R_j(\bar z)ᴴ`. -/
theorem conjTranspose_blockUnitVec_mul_conjTranspose_blockShiftResolvent_apply (j q : ℕ) (z : ℂ)
    (a : Fin q) (r : Fin (j + 1)) (b : Fin q) :
    ((blockUnitVec j q)ᴴ * (blockShiftResolvent j q (star z))ᴴ) a (r, b) =
      if a = b then z ^ (r : ℕ) else 0 := by
  have h : ((blockUnitVec j q)ᴴ * (blockShiftResolvent j q (star z))ᴴ) a (r, b) =
      star ((blockShiftResolvent j q (star z) * blockUnitVec j q) (r, b) a) := by
    rw [← Matrix.conjTranspose_mul, Matrix.conjTranspose_apply]
  rw [h, blockShiftResolvent_mul_blockUnitVec_apply]
  by_cases hba : b = a
  · subst hba; simp
  · simp [hba, Ne.symm hba]

/-- Power-series expansion of `P_{r,j}(z)` as a degree-`j` monic matrix polynomial. -/
theorem polyP_eq_sum (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (j : ℕ)
    (z : ℂ) :
    polyP a b s r j z = ∑ k : Fin (j + 1),
      z ^ (k : ℕ) • Matrix.of (fun a₁ b₁ ↦ (sigmaMat a b s r j)ᴴ a₁ (k, b₁)) := by
  ext a₁ b₁; rw [polyP_def, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single b₁]
  · simp [blockShiftResolvent_mul_blockUnitVec_apply, mul_comm]
  · intro x _ hx; simp [blockShiftResolvent_mul_blockUnitVec_apply, hx]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Power-series expansion of `P_{r,j}(\bar z)ᴴ` as a degree-`j` monic matrix polynomial in `z`. -/
theorem conjTranspose_polyP_eval_conj_eq_sum (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (j : ℕ) (z : ℂ) :
    (polyP a b s r j (star z))ᴴ = ∑ k : Fin (j + 1),
      z ^ (k : ℕ) • Matrix.of (fun a₁ b₁ ↦ sigmaMat a b s r j (k, a₁) b₁) := by
  ext a₁ b₁; rw [conjTranspose_polyP, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single a₁]
  · rw [conjTranspose_blockUnitVec_mul_conjTranspose_blockShiftResolvent_apply]; simp
  · intro x _ hx
    rw [conjTranspose_blockUnitVec_mul_conjTranspose_blockShiftResolvent_apply]; simp [hx.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Coefficient uniqueness for `ℂ`-valued matrix polynomials of degree at most `m`. -/
theorem coeff_eq_of_poly_sum_eq {m : ℕ} (A B : Fin (m + 1) → Matrix (Fin q) (Fin q) ℂ)
    (h : ∀ z : ℂ, (∑ k : Fin (m + 1), z ^ (k : ℕ) • A k) = ∑ k : Fin (m + 1), z ^ (k : ℕ) • B k) :
    ∀ k : Fin (m + 1), A k = B k := by
  intro k; ext i l
  let p : Polynomial ℂ := ∑ c : Fin (m + 1), Polynomial.C (A c i l) * Polynomial.X ^ (c : ℕ)
  let qP : Polynomial ℂ := ∑ c : Fin (m + 1), Polynomial.C (B c i l) * Polynomial.X ^ (c : ℕ)
  have heval : ∀ z : ℂ, p.eval z = qP.eval z := fun z ↦ by
    have hz := congrFun (congrFun (h z) i) l
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hz
    dsimp only [p, qP]
    rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have h1 : (∑ c : Fin (m + 1), A c i l * z ^ (c : ℕ)) =
        ∑ c : Fin (m + 1), z ^ (c : ℕ) * A c i l := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h2 : (∑ c : Fin (m + 1), B c i l * z ^ (c : ℕ)) =
        ∑ c : Fin (m + 1), z ^ (c : ℕ) * B c i l := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, h2, hz]
  have hcoeff := congrArg (fun f : Polynomial ℂ ↦ f.coeff (k : ℕ)) (Polynomial.funext heval)
  have hcs : ∀ (C : Fin (m + 1) → ℂ),
      (∑ c : Fin (m + 1), Polynomial.C (C c) * Polynomial.X ^ (c : ℕ)).coeff (k : ℕ) = C k := by
    intro C; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · simp
    · intro c _ hck
      have hne : (k : ℕ) ≠ (c : ℕ) := fun heq ↦ hck (Fin.ext heq.symm)
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun heq ↦ False.elim (hne heq))]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hcs (fun c ↦ A c i l), hcs (fun c ↦ B c i l)] at hcoeff; exact hcoeff

private lemma conjTranspose_blockShiftL1_mul_uVecR_three_eq (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    (blockShiftL1 (j + 1) q)ᴴ * uVecR a b s .three (j + 1) =
      -(hankelMat a b s .three j * blockUnitVec j q) := by
  ext ⟨r, i⟩ l
  rw [conjTranspose_blockShiftL1_mul_uVecR_apply, Matrix.neg_apply, mul_blockUnitVec_apply,
    hankelMat_apply, Fin.val_zero, add_zero]

private lemma uVec2_at_a_eq (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVec2 a b s j (a : ℂ) =
      -((1 - (a : ℂ) • blockShift j q) * (hankelMat a b s .three j * blockUnitVec j q)) := by
  have hL1u := conjTranspose_blockShiftL1_mul_uVecR_three_eq a b s j
  rw [← neg_neg ((1 - (a : ℂ) • blockShift j q) * (hankelMat a b s .three j * blockUnitVec j q)),
    ← Matrix.mul_neg, ← hL1u, neg_neg, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  ext ⟨r, i⟩ l
  rw [uVec2_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    conjTranspose_blockShiftL1_mul_uVecR_apply]
  by_cases hr : (r : ℕ) = 0
  · obtain rfl : r = 0 := Fin.ext hr
    have hmul0 : (blockShift j q * ((blockShiftL1 (j + 1) q)ᴴ * uVecR a b s .three (j + 1))) (0, i)
        l = 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun x _ ↦ by simp [blockShift_apply]
    simp only [Fin.val_zero, ↓reduceIte, uVec2Hat_apply_zero, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, momentSeq_three, hmul0]; push_cast; ring
  · simp only [hr, ↓reduceIte, add_zero, uVec2Hat_apply]
    let r' : Fin (j + 1) := ⟨(r : ℕ) - 1, by omega⟩
    have hmul :
        (blockShift j q * ((blockShiftL1 (j + 1) q)ᴴ * uVecR a b s .three (j + 1))) (r, i) l =
          -(momentSeq a b s .three (r' : ℕ) i l) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r']
      · rw [Finset.sum_eq_single i]
        · have hr1 : (r : ℕ) = (r' : ℕ) + 1 := by simp [r']; omega
          rw [blockShift_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hr1, rfl⟩)),
            one_mul, conjTranspose_blockShiftL1_mul_uVecR_apply]
        · intro x _ hx; simp [blockShift_apply, hx.symm]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro c _ hc; exact Finset.sum_eq_zero fun x _ ↦ by
          have hrc : (r : ℕ) ≠ (c : ℕ) + 1 := fun heq ↦ hc (Fin.ext (by simp [r']; omega))
          simp [blockShift_apply, hrc]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hmul, momentSeq_two_eq_three]
    have hr1 : (r' : ℕ) + 1 = (r : ℕ) := by simp [r']; omega
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, r', hr1]; ring

/-- Explicit identity at `z = a`: `Q_{2,j}(a) = \Sigma_{2,j}ᴴ * H_{3,j} * v_j`. -/
theorem polyQ_two_at_a (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    polyQ a b s .two j (a : ℂ) =
      (sigmaMat a b s .two j)ᴴ * hankelMat a b s .three j * blockUnitVec j q := by
  rw [polyQ_two, uVec2_at_a_eq, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ (1 - _), blockShiftResolvent_mul_one_sub_smul, Matrix.mul_one,
    Matrix.mul_assoc]

/-- Adjoint identity at `z = a`: `Q_{2,j}(a)ᴴ = v_jᴴ * H_{3,j} * \Sigma_{2,j}`. -/
theorem conjTranspose_polyQ_two_at_a (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) (j : ℕ) :
    (polyQ a b s .two j (a : ℂ))ᴴ =
      (blockUnitVec j q)ᴴ * hankelMat a b s .three j * sigmaMat a b s .two j := by
  rw [polyQ_two_at_a, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (isHermitian_hankelMat a b s hs .three j).eq,
    Matrix.mul_assoc]

private lemma hankelMat_one_mul_blockUnitVec (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (j : ℕ) : hankelMat a b s .one j * blockUnitVec j q = -uVec s j := by
  ext ⟨r, i⟩ l
  rw [mul_blockUnitVec_apply, hankelMat_apply, Fin.val_zero, add_zero, momentSeq_one,
    Matrix.neg_apply, uVec_apply, neg_neg]

/-- Explicit identity at `z = a`: `Q_{4,j}(a) = \Sigma_{4,j}ᴴ * u_j`. -/
theorem polyQ_four_at_a_eq_uVec (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    polyQ a b s .four j (a : ℂ) = (sigmaMat a b s .four j)ᴴ * uVec s j := by
  rw [polyQ_four, uVec4_def, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (1 - _),
    blockShiftResolvent_mul_one_sub_smul, Matrix.mul_one]

/-- Explicit identity at `z = a`: `Q_{4,j}(a) = -(\Sigma_{4,j}ᴴ * H_{1,j} * v_j)`. -/
theorem polyQ_four_at_a (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    polyQ a b s .four j (a : ℂ) =
      -((sigmaMat a b s .four j)ᴴ * hankelMat a b s .one j * blockUnitVec j q) := by
  rw [polyQ_four_at_a_eq_uVec, Matrix.mul_assoc, hankelMat_one_mul_blockUnitVec, Matrix.mul_neg,
    neg_neg]

/-- Adjoint identity at `z = a`: `Q_{4,j}(a)ᴴ = u_jᴴ * \Sigma_{4,j}`. -/
theorem conjTranspose_polyQ_four_at_a (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    (polyQ a b s .four j (a : ℂ))ᴴ = (uVec s j)ᴴ * sigmaMat a b s .four j := by
  rw [polyQ_four_at_a_eq_uVec, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Explicit identity at `z = b`: `Q_{3,j}(b) = -(\Sigma_{3,j}ᴴ * u_j)`. -/
theorem polyQ_three_at_b_eq_neg_uVec (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    polyQ a b s .three j (b : ℂ) = -((sigmaMat a b s .three j)ᴴ * uVec s j) := by
  rw [polyQ_three, uVec3_def, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (1 - _),
    blockShiftResolvent_mul_one_sub_smul, Matrix.mul_one]

/-- Adjoint identity at `z = b`: `Q_{3,j}(b)ᴴ = -(u_jᴴ * \Sigma_{3,j})`. -/
theorem conjTranspose_polyQ_three_at_b (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    (polyQ a b s .three j (b : ℂ))ᴴ = -((uVec s j)ᴴ * sigmaMat a b s .three j) := by
  rw [polyQ_three_at_b_eq_neg_uVec, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

end OrthogonalPolyDefs

section ParameterSymmetry

variable {q : ℕ}

private lemma matrix_inv_neg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    (-A)⁻¹ = -(A⁻¹) := by
  by_cases hA : IsUnit A.det
  · apply Matrix.inv_eq_right_inv
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact Matrix.mul_nonsing_inv A hA
  · have hneg : ¬ IsUnit (-A).det := by
      rw [Matrix.det_neg]; exact fun h ↦ hA (IsUnit.mul_iff.mp h).2
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hneg, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      neg_zero]

private lemma sigmaMat_eq_of_momentSeq_eq {a b a' b' : ℝ}
    {s s' : ℕ → Matrix (Fin q) (Fin q) ℂ} {r r' : MomentKind} {j : ℕ}
    (hm : ∀ k, momentSeq a b s r k = momentSeq a' b' s' r' k) :
    sigmaMat a b s r j = sigmaMat a' b' s' r' j := by
  cases j with
  | zero => ext ⟨r₁, a₁⟩ b₁; simp
  | succ j' =>
    have hH : hankelMat a b s r j' = hankelMat a' b' s' r' j' := by
      ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩; simp [hankelMat_apply, hm]
    have hB : hankelBorderCol a b s r (j' + 1) = hankelBorderCol a' b' s' r' (j' + 1) := by
      ext ⟨r₁, a₁⟩ b₁; simp [hankelBorderCol_apply, hm]
    ext ⟨r₁, a₁⟩ b₁; rcases Fin.eq_castSucc_or_eq_last r₁ with ⟨k, rfl⟩ | rfl
    · simp [sigmaMat_succ_castSucc, hH, hB]
    · simp

/-- `s_k^{(3)}` depends only on `b`, not `a`. -/
theorem momentSeq_three_indep_left (a a' b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (k : ℕ) :
    momentSeq a b s .three k = momentSeq a' b s .three k := by simp [momentSeq_three]

/-- `s_k^{(4)}` depends only on `a`, not `b`. -/
theorem momentSeq_four_indep_right (a b b' : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (k : ℕ) :
    momentSeq a b s .four k = momentSeq a b' s .four k := by simp [momentSeq_four]

/-- `H_{3,j}` depends only on `b`, not `a`. -/
theorem hankelMat_three_indep_left (a a' b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    hankelMat a b s .three j = hankelMat a' b s .three j := by
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩; simp [hankelMat_apply, momentSeq_three]

/-- `H_{4,j}` depends only on `a`, not `b`. -/
theorem hankelMat_four_indep_right (a b b' : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    hankelMat a b s .four j = hankelMat a b' s .four j := by
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩; simp [hankelMat_apply, momentSeq_four]

/-- `\Sigma_{3,j}` depends only on `b`, not `a`. -/
theorem sigmaMat_three_indep_left (a a' b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    sigmaMat a b s .three j = sigmaMat a' b s .three j :=
  sigmaMat_eq_of_momentSeq_eq (momentSeq_three_indep_left a a' b s)

/-- `\Sigma_{4,j}` depends only on `a`, not `b`. -/
theorem sigmaMat_four_indep_right (a b b' : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    sigmaMat a b s .four j = sigmaMat a b' s .four j :=
  sigmaMat_eq_of_momentSeq_eq (momentSeq_four_indep_right a b b' s)

/-- `P_{3,j}` depends only on `b`, not `a`. -/
theorem polyP_three_indep_left (a a' b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (z : ℂ) :
    polyP a b s .three j z = polyP a' b s .three j z := by
  rw [polyP_def, polyP_def, sigmaMat_three_indep_left a a' b s j]

/-- `P_{4,j}` depends only on `a`, not `b`. -/
theorem polyP_four_indep_right (a b b' : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (z : ℂ) :
    polyP a b s .four j z = polyP a b' s .four j z := by
  rw [polyP_def, polyP_def, sigmaMat_four_indep_right a b b' s j]

/-- `Q_{3,j}` depends only on `b`, not `a`. -/
theorem polyQ_three_indep_left (a a' b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (z : ℂ) :
    polyQ a b s .three j z = polyQ a' b s .three j z := by
  rw [polyQ_three, polyQ_three, sigmaMat_three_indep_left a a' b s j]

/-- `Q_{4,j}` depends only on `a`, not `b`. -/
theorem polyQ_four_indep_right (a b b' : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (z : ℂ) :
    polyQ a b s .four j z = polyQ a b' s .four j z := by
  rw [polyQ_four, polyQ_four, sigmaMat_four_indep_right a b b' s j]

/-- At equal endpoints `t`, `s_k^{(3)} = -s_k^{(4)}`. -/
theorem momentSeq_three_eq_neg_four (t : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (k : ℕ) :
    momentSeq t t s .three k = -momentSeq t t s .four k := by
  ext i j; simp only [momentSeq_three, momentSeq_four, Matrix.neg_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- At equal endpoints `t`, `H_{3,j} = -H_{4,j}`. -/
theorem hankelMat_three_eq_neg_four (t : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    hankelMat t t s .three j = -hankelMat t t s .four j := by
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩; simp only [hankelMat_apply, Matrix.neg_apply]
  exact congrFun (congrFun (momentSeq_three_eq_neg_four t s ((r₁ : ℕ) + (c₁ : ℕ))) a₁) b₁

/-- At equal endpoints `t`, `Y_{3,j} = -Y_{4,j}`. -/
theorem hankelBorderCol_three_eq_neg_four (t : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    hankelBorderCol t t s .three j = -hankelBorderCol t t s .four j := by
  ext ⟨r₁, a₁⟩ b₁; simp only [hankelBorderCol_apply, Matrix.neg_apply]
  exact congrFun (congrFun (momentSeq_three_eq_neg_four t s (j + (r₁ : ℕ))) a₁) b₁

/-- Repaired  identity: at equal endpoints `t`, `\Sigma_{3,j}(t) = +\Sigma_{4,j}(t)`
(correcting the sign typo `\Sigma_{3,j}(a) = -\Sigma_{4,j}(a)` in the source prose). -/
theorem sigmaMat_three_eq_four (t : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    sigmaMat t t s .three j = sigmaMat t t s .four j := by
  cases j with
  | zero => ext ⟨r₁, a₁⟩ b₁; simp
  | succ j' =>
    ext ⟨r₁, a₁⟩ b₁; rcases Fin.eq_castSucc_or_eq_last r₁ with ⟨k, rfl⟩ | rfl
    · simp [sigmaMat_succ_castSucc, hankelMat_three_eq_neg_four,
        hankelBorderCol_three_eq_neg_four, matrix_inv_neg]
    · simp

/-- At equal endpoints `t`, `u_{3,j}(t) = -u_{4,j}(t)`. -/
theorem uVec3_eq_neg_uVec4 (t : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVec3 t s j = -uVec4 t s j := by rw [uVec3_def, uVec4_def]

/-- First-kind parameter symmetry:
at equal endpoints `t`, `P_{3,j}(t, z) = P_{4,j}(t, z)`. -/
theorem polyP_three_eq_four (t : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (z : ℂ) :
    polyP t t s .three j z = polyP t t s .four j z := by
  rw [polyP_def, polyP_def, sigmaMat_three_eq_four]

/-- Second-kind parameter symmetry:
at equal endpoints `t`, `Q_{3,j}(t, z) = -Q_{4,j}(t, z)`. -/
theorem polyQ_three_eq_neg_four (t : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (z : ℂ) :
    polyQ t t s .three j z = -polyQ t t s .four j z := by
  rw [polyQ_three, polyQ_four, sigmaMat_three_eq_four, uVec3_eq_neg_uVec4, Matrix.mul_neg]

/-- Parameter symmetry  at `b`: `P_{3,n}(b, z) = P_{4,n}(b, z)`. -/
theorem polyP_three_eq_four_right (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    polyP a b s .three n z = polyP b b s .four n z := by
  rw [polyP_three_indep_left a b b s n z, polyP_three_eq_four]

/-- Parameter symmetry  at `a`: `P_{3,n}(a, z) = P_{4,n}(a, z)`. -/
theorem polyP_three_eq_four_left (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    polyP a a s .three n z = polyP a b s .four n z := by
  rw [polyP_three_eq_four, polyP_four_indep_right a a b s n z]

/-- Parameter symmetry  at `b`: `Q_{3,n}(b, z) = -Q_{4,n}(b, z)`. -/
theorem polyQ_three_eq_neg_four_right (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ)
    (z : ℂ) : polyQ a b s .three n z = -polyQ b b s .four n z := by
  rw [polyQ_three_indep_left a b b s n z, polyQ_three_eq_neg_four]

/-- Parameter symmetry  at `a`: `Q_{3,n}(a, z) = -Q_{4,n}(a, z)`. -/
theorem polyQ_three_eq_neg_four_left (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    polyQ a a s .three n z = -polyQ a b s .four n z := by
  rw [polyQ_three_eq_neg_four, polyQ_four_indep_right a a b s n z]

end ParameterSymmetry

section UnitNullAndResolventHelpers

variable {q : ℕ}

private lemma hankelMat_succ_mul_sigmaMat_castSucc (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    {r : MomentKind} {j : ℕ} (hUnit : IsUnit (hankelMat a b s r j))
    (k : Fin (j + 1)) (a₁ b₁ : Fin q) :
    (hankelMat a b s r (j + 1) * sigmaMat a b s r (j + 1)) (k.castSucc, a₁) b₁ = 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  have h1 : ∑ x : Fin (j + 1), ∑ y : Fin q,
        hankelMat a b s r (j + 1) (k.castSucc, a₁) (x.castSucc, y) *
          sigmaMat a b s r (j + 1) (x.castSucc, y) b₁ =
      (-(hankelBorderCol a b s r (j + 1))) (k, a₁) b₁ := by
    have hmul : -(hankelBorderCol a b s r (j + 1)) =
        hankelMat a b s r j * (-((hankelMat a b s r j)⁻¹ * hankelBorderCol a b s r (j + 1))) := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hUnit), Matrix.one_mul]
    rw [hmul, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [sigmaMat_succ_castSucc]; simp [hankelMat_apply]
  have h2 : ∑ y : Fin q, hankelMat a b s r (j + 1) (k.castSucc, a₁) (Fin.last (j + 1), y) *
        sigmaMat a b s r (j + 1) (Fin.last (j + 1), y) b₁ =
      hankelBorderCol a b s r (j + 1) (k, a₁) b₁ := by
    rw [Finset.sum_eq_single b₁]
    · simp [hankelMat_apply, hankelBorderCol_apply, Nat.add_comm]
    · intro y _ hyb; simp [sigmaMat_succ_last, Matrix.one_apply_ne hyb]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [h1, h2]; simp

/-- Null-space identity `T_j * H_{r,j} * \Sigma_{r,j} = 0` requiring only invertibility of
`H_{r,j-1}` when `j ≥ 1`. -/
theorem blockShift_mul_hankelMat_mul_sigmaMat_of_isUnit (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) {r : MomentKind} :
    ∀ j : ℕ, (∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s r j')) →
      blockShift j q * (hankelMat a b s r j * sigmaMat a b s r j) = 0
  | 0, _ => by rw [blockShift_zero, Matrix.zero_mul]
  | j' + 1, hUnit => by
    have hU := hUnit j' rfl
    ext ⟨r₁, a₁⟩ b₁; rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp only [Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    rcases Fin.eq_castSucc_or_eq_last x with ⟨k, rfl⟩ | rfl
    · rw [hankelMat_succ_mul_sigmaMat_castSucc a b s hU k, mul_zero]
    · have hne : ¬((r₁ : ℕ) = (Fin.last (j' + 1) : ℕ) + 1 ∧ a₁ = y) := by
        simp [Fin.val_last]; omega
      rw [blockShift_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), zero_mul]

/-- Truncated null-space identity `L_{2,j+1}ᴴ * H_{r,j+1} * \Sigma_{r,j+1} = 0` requiring only
invertibility of `H_{r,j}`. -/
theorem conjTranspose_blockShiftL2_mul_hankelMat_mul_sigmaMat_of_isUnit (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) {r : MomentKind} {j : ℕ}
    (hUnit : IsUnit (hankelMat a b s r j)) :
    (blockShiftL2 (j + 1) q)ᴴ * (hankelMat a b s r (j + 1) * sigmaMat a b s r (j + 1)) = 0 := by
  ext ⟨r₁, a₁⟩ b₁; rw [Matrix.mul_apply, Fintype.sum_prod_type]; simp only [Matrix.zero_apply]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  rcases Fin.eq_castSucc_or_eq_last x with ⟨k, rfl⟩ | rfl
  · rw [hankelMat_succ_mul_sigmaMat_castSucc a b s hUnit k, mul_zero]
  · have hne : ¬((Fin.last (j + 1) : ℕ) = (r₁ : ℕ) ∧ y = a₁) := by
      simp [Fin.val_last]; omega
    rw [Matrix.conjTranspose_apply, blockShiftL2_apply,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), star_zero, zero_mul]

/-- Last block row of `R_j(z)ᴴ * X` equals the last block row of `X`. -/
theorem conjTranspose_blockShiftResolvent_mul_col_last {nCols : Type*} (j q : ℕ) (z : ℂ)
    (X : Matrix (Fin (j + 1) × Fin q) nCols ℂ) (a₁ : Fin q) (b₁ : nCols) :
    ((blockShiftResolvent j q z)ᴴ * X) (Fin.last j, a₁) b₁ = X (Fin.last j, a₁) b₁ := by
  rw [blockShiftResolvent_def, Matrix.conjTranspose_sum, Matrix.sum_mul, Finset.sum_range_succ']
  simp only [pow_zero, one_smul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.add_apply,
    Matrix.sum_apply]
  have hzero : ∑ x ∈ Finset.range j,
      ((z ^ (x + 1) • blockShift j q ^ (x + 1))ᴴ * X) (Fin.last j, a₁) b₁ = 0 := by
    refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Fintype.sum_prod_type]
    have hsum : ∑ c : Fin (j + 1), ∑ y : Fin q,
        ((blockShift j q ^ (ℓ + 1))ᴴ (Fin.last j, a₁) (c, y) * X (c, y) b₁) = 0 := by
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      rw [Matrix.conjTranspose_apply, blockShift_pow_apply]
      have hne : ¬((c : ℕ) = (Fin.last j : ℕ) + (ℓ + 1) ∧ y = a₁) := fun h ↦ by
        have hc := c.isLt; simp only [Fin.val_last] at h; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), star_zero, zero_mul]
    rw [hsum, mul_zero]
  rw [hzero, zero_add]

end UnitNullAndResolventHelpers

section SymmetryIdentity

variable {q : ℕ}

private lemma blockShiftResolvent_mul_hankelMat_mul_sigmaMat (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    {r : MomentKind} {j : ℕ} (hH : (hankelMat a b s r j).PosDef) (w : ℂ) :
    blockShiftResolvent j q w * (hankelMat a b s r j * sigmaMat a b s r j) =
      hankelMat a b s r j * sigmaMat a b s r j := by
  have h1 := blockShiftResolvent_mul_one_sub_smul j q w
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, sub_eq_iff_eq_add] at h1
  have h2 := congrArg (· * (hankelMat a b s r j * sigmaMat a b s r j)) h1
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc _ (blockShift j q),
    blockShift_mul_hankelMat_mul_sigmaMat a b s hs hH, Matrix.mul_zero, smul_zero, add_zero] at h2
  exact h2

private lemma conjTranspose_sigmaMat_mul_hankelMat_mul_conjTranspose_resolvent (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    {r : MomentKind} {j : ℕ} (hH : (hankelMat a b s r j).PosDef) (z : ℂ) :
    (sigmaMat a b s r j)ᴴ * hankelMat a b s r j * (blockShiftResolvent j q (star z))ᴴ =
      (sigmaMat a b s r j)ᴴ * hankelMat a b s r j := by
  have h := congrArg Matrix.conjTranspose
    (blockShiftResolvent_mul_hankelMat_mul_sigmaMat a b s hs hH (star z))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.isHermitian.eq] at h
  simpa only [Matrix.mul_assoc] using h

private lemma conjTranspose_sigmaMat_mul_resolvent_mul_hankel_comm (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    {r : MomentKind} {j : ℕ} (hH : (hankelMat a b s r j).PosDef) (z : ℂ) :
    (sigmaMat a b s r j)ᴴ * blockShiftResolvent j q z *
      (hankelMat a b s r j * (blockShift j q)ᴴ - blockShift j q * hankelMat a b s r j) *
      (blockShiftResolvent j q (star z))ᴴ * sigmaMat a b s r j = 0 := by
  by_cases hz : z = 0
  · subst hz
    have hT : (sigmaMat a b s r j)ᴴ * hankelMat a b s r j * (blockShift j q)ᴴ = 0 := by
      have h := congrArg Matrix.conjTranspose (blockShift_mul_hankelMat_mul_sigmaMat a b s hs hH)
      rw [Matrix.conjTranspose_zero, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hH.isHermitian.eq] at h; simpa only [Matrix.mul_assoc] using h
    simp only [star_zero, blockShiftResolvent_zero, Matrix.mul_one, Matrix.conjTranspose_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc ((sigmaMat a b s r j)ᴴ), hT,
      Matrix.zero_mul, Matrix.mul_assoc ((sigmaMat a b s r j)ᴴ),
      Matrix.mul_assoc (blockShift j q) (hankelMat a b s r j),
      blockShift_mul_hankelMat_mul_sigmaMat a b s hs hH, Matrix.mul_zero, sub_self]
  · refine smul_right_injective _ hz ?_; dsimp only; rw [smul_zero]
    have hmid :
        z • (hankelMat a b s r j * (blockShift j q)ᴴ - blockShift j q * hankelMat a b s r j) =
          (1 - z • blockShift j q) * hankelMat a b s r j -
            hankelMat a b s r j * (1 - z • (blockShift j q)ᴴ) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_smul, smul_sub]; abel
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
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by
            rw [blockShiftResolvent_mul_one_sub_smul, Matrix.mul_one, hR2, Matrix.mul_one,
              conjTranspose_sigmaMat_mul_hankelMat_mul_conjTranspose_resolvent a b s hs hH z,
              Matrix.mul_assoc ((sigmaMat a b s r j)ᴴ * blockShiftResolvent j q z),
              Matrix.mul_assoc ((sigmaMat a b s r j)ᴴ) (blockShiftResolvent j q z),
              blockShiftResolvent_mul_hankelMat_mul_sigmaMat a b s hs hH z,
              ← Matrix.mul_assoc ((sigmaMat a b s r j)ᴴ), sub_self]

private lemma polyQ_mul_conjTranspose_polyP_pos {a b : ℝ} {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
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
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
  rw [hdiff, ← hcomm, hzero]

/-- Symmetry identity: for `r = 1, 2, 3, 4` and all `z : ℂ`,
`Q_{r,j}(z) * P_{r,j}(\bar z)ᴴ = P_{r,j}(z) * Q_{r,j}(\bar z)ᴴ`. -/
theorem polyQ_mul_conjTranspose_polyP (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) {r : MomentKind} {j : ℕ}
    (hH : (hankelMat a b s r j).PosDef) (z : ℂ) :
    polyQ a b s r j z * (polyP a b s r j (star z))ᴴ =
      polyP a b s r j z * (polyQ a b s r j (star z))ᴴ := by
  have hcomm := conjTranspose_sigmaMat_mul_resolvent_mul_hankel_comm a b s hs hH z
  cases r with
  | one =>
    have h78 := hankelMat_mul_conjTranspose_blockShift_sub a b s hs .one j
    rw [uVecR_one] at h78
    rw [polyQ_one, conjTranspose_polyP, polyP_def, conjTranspose_polyQ_one, Matrix.neg_mul,
      Matrix.mul_neg]
    exact congrArg Neg.neg (polyQ_mul_conjTranspose_polyP_pos z (uVec1 s j) (uVec1 s j) h78 hcomm)
  | two =>
    have h78 := hankelMat_two_mul_conjTranspose_blockShift_sub_uVec2 a b s hs j z
    rw [polyQ_two, conjTranspose_polyP, polyP_def, conjTranspose_polyQ_two, Matrix.neg_mul,
      Matrix.mul_neg]
    exact congrArg Neg.neg
      (polyQ_mul_conjTranspose_polyP_pos z (uVec2 a b s j z) (uVec2 a b s j (star z)) h78 hcomm)
  | three =>
    have h78 := hankelMat_mul_conjTranspose_blockShift_sub a b s hs .three j
    rw [uVecR_three] at h78
    rw [polyQ_three, conjTranspose_polyP, polyP_def, conjTranspose_polyQ_three]
    exact polyQ_mul_conjTranspose_polyP_pos z (uVec3 b s j) (uVec3 b s j) h78 hcomm
  | four =>
    have h78 := hankelMat_mul_conjTranspose_blockShift_sub a b s hs .four j
    rw [uVecR_four] at h78
    rw [polyQ_four, conjTranspose_polyP, polyP_def, conjTranspose_polyQ_four]
    exact polyQ_mul_conjTranspose_polyP_pos z (uVec4 a s j) (uVec4 a s j) h78 hcomm

/-- Specialization of `polyQ_mul_conjTranspose_polyP` at `z = 0`. -/
theorem polyQ_zero_mul_conjTranspose_polyP_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) {r : MomentKind} {j : ℕ}
    (hH : (hankelMat a b s r j).PosDef) :
    polyQ a b s r j 0 * (polyP a b s r j 0)ᴴ = polyP a b s r j 0 * (polyQ a b s r j 0)ᴴ := by
  simpa using polyQ_mul_conjTranspose_polyP a b s hs hH 0

/-- Inverse commutation corollary of  at `z = 0`: `P_{r,j}(0)ᴴ * (Q_{r,j}(0)ᴴ)⁻¹`
`= Q_{r,j}(0)⁻¹ * P_{r,j}(0)` whenever `Q_{r,j}(0)` is invertible. -/
theorem conjTranspose_polyP_zero_mul_inv_conjTranspose_polyQ_zero (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {r : MomentKind} {j : ℕ}
    (hH : (hankelMat a b s r j).PosDef) (hQ : IsUnit (polyQ a b s r j 0)) :
    (polyP a b s r j 0)ᴴ * ((polyQ a b s r j 0)ᴴ)⁻¹ =
      (polyQ a b s r j 0)⁻¹ * polyP a b s r j 0 := by
  have hQdet : IsUnit (polyQ a b s r j 0).det := Matrix.isUnit_iff_isUnit_det _ |>.mp hQ
  have hQhdet : IsUnit (polyQ a b s r j 0)ᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact hQdet.star
  have h0 := congrArg (fun M ↦ (polyQ a b s r j 0)⁻¹ * M * ((polyQ a b s r j 0)ᴴ)⁻¹)
    (polyQ_zero_mul_conjTranspose_polyP_zero a b s hs hH)
  rw [← Matrix.mul_assoc ((polyQ a b s r j 0)⁻¹), Matrix.nonsing_inv_mul _ hQdet, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQhdet, Matrix.mul_one] at h0
  exact h0

end SymmetryIdentity

section SchurPolyIdentities

variable {q : ℕ}

private lemma blockUnitVec_mul_conjTranspose_blockUnitVec_mul_hankelMat_three (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) (j : ℕ) :
    blockUnitVec j q * (blockUnitVec j q)ᴴ * hankelMat a b s .three j =
      (1 - (a : ℂ) • blockShift j q) * hankelMat a b s .three j -
        blockShift j q * hankelMat a b s .two j := by
  have hshift := hankelMat_sub_blockShift_mul_shiftedHankelMat a b s hs .three j
  have hu3 : (uVecR a b s .three (j + 1))ᴴ * blockShiftL1 (j + 1) q =
      -((blockUnitVec j q)ᴴ * hankelMat a b s .three j) := by
    have h1 : (uVecR a b s .three (j + 1))ᴴ * blockShiftL1 (j + 1) q =
        ((blockShiftL1 (j + 1) q)ᴴ * uVecR a b s .three (j + 1))ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [h1, conjTranspose_blockShiftL1_mul_uVecR_three_eq, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_mul, (isHermitian_hankelMat a b s hs .three j).eq]
  have hsub : blockUnitVec j q * (blockUnitVec j q)ᴴ * hankelMat a b s .three j =
      hankelMat a b s .three j - blockShift j q * shiftedHankelMat a b s .three j := by
    rw [hshift, Matrix.mul_assoc (blockUnitVec j q) (uVecR a b s .three (j + 1))ᴴ, hu3,
      Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  rw [hsub, hankelMat_two_eq_hankelMat_three, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.mul_smul]
  ext x y; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Helper identity `R_j(a) * v_j * Q_{2,j}(a)ᴴ = H_{3,j} * \Sigma_{2,j}`. -/
theorem resolvent_at_a_mul_blockUnitVec_mul_conjTranspose_polyQ_two (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {j : ℕ}
    (hH2 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .two j')) :
    blockShiftResolvent j q (a : ℂ) * blockUnitVec j q * (polyQ a b s .two j (a : ℂ))ᴴ =
      hankelMat a b s .three j * sigmaMat a b s .two j := by
  have hT2 : blockShift j q * (hankelMat a b s .two j * sigmaMat a b s .two j) = 0 :=
    blockShift_mul_hankelMat_mul_sigmaMat_of_isUnit a b s j hH2
  calc
    blockShiftResolvent j q (a : ℂ) * blockUnitVec j q * (polyQ a b s .two j (a : ℂ))ᴴ
        = blockShiftResolvent j q (a : ℂ) *
            (blockUnitVec j q * (blockUnitVec j q)ᴴ * hankelMat a b s .three j) *
            sigmaMat a b s .two j := by
          rw [conjTranspose_polyQ_two_at_a a b s hs j]; simp only [Matrix.mul_assoc]
    _ = blockShiftResolvent j q (a : ℂ) *
            (((1 - (a : ℂ) • blockShift j q) * hankelMat a b s .three j -
              blockShift j q * hankelMat a b s .two j) * sigmaMat a b s .two j) := by
          rw [blockUnitVec_mul_conjTranspose_blockUnitVec_mul_hankelMat_three a b s hs j,
            Matrix.mul_assoc (blockShiftResolvent j q (a : ℂ))]
    _ = hankelMat a b s .three j * sigmaMat a b s .two j := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc (blockShift j q), hT2,
            Matrix.mul_zero, sub_zero,
            Matrix.mul_assoc (1 - (a : ℂ) • blockShift j q) (hankelMat a b s .three j),
            ← Matrix.mul_assoc (blockShiftResolvent j q (a : ℂ)),
            blockShiftResolvent_mul_one_sub_smul, Matrix.one_mul]

/-- Helper identity `R_j(a) * v_j * Q_{4,j}(a)ᴴ = -(H_{1,j} * \Sigma_{4,j})`. -/
theorem resolvent_at_a_mul_blockUnitVec_mul_conjTranspose_polyQ_four (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) {j : ℕ}
    (hH4 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .four j')) :
    blockShiftResolvent j q (a : ℂ) * blockUnitVec j q * (polyQ a b s .four j (a : ℂ))ᴴ =
      -(hankelMat a b s .one j * sigmaMat a b s .four j) := by
  have hvu : blockUnitVec j q * (uVec s j)ᴴ =
      blockShift j q * hankelMat a b s .four j -
        (1 - (a : ℂ) • blockShift j q) * hankelMat a b s .one j := by
    rw [blockShift_mul_hankelMat_four a b s hs j]; abel
  have hT4 : blockShift j q * (hankelMat a b s .four j * sigmaMat a b s .four j) = 0 :=
    blockShift_mul_hankelMat_mul_sigmaMat_of_isUnit a b s j hH4
  calc
    blockShiftResolvent j q (a : ℂ) * blockUnitVec j q * (polyQ a b s .four j (a : ℂ))ᴴ
        = blockShiftResolvent j q (a : ℂ) * (blockUnitVec j q * (uVec s j)ᴴ) *
            sigmaMat a b s .four j := by
          rw [conjTranspose_polyQ_four_at_a]; simp only [Matrix.mul_assoc]
    _ = blockShiftResolvent j q (a : ℂ) *
            ((blockShift j q * hankelMat a b s .four j -
              (1 - (a : ℂ) • blockShift j q) * hankelMat a b s .one j) *
              sigmaMat a b s .four j) := by
          rw [hvu, Matrix.mul_assoc (blockShiftResolvent j q (a : ℂ))]
    _ = -(hankelMat a b s .one j * sigmaMat a b s .four j) := by
          rw [Matrix.sub_mul, Matrix.mul_assoc (blockShift j q), hT4, zero_sub, Matrix.mul_neg,
            Matrix.mul_assoc (1 - (a : ℂ) • blockShift j q) (hankelMat a b s .one j),
            ← Matrix.mul_assoc (blockShiftResolvent j q (a : ℂ)),
            blockShiftResolvent_mul_one_sub_smul, Matrix.one_mul]

/-- Schur complement factorization :
`\widehat H_{1,j} = -P_{1,j}(a) * Q_{4,j}(a)ᴴ`. -/
theorem hankelSchur_one_eq (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) {j : ℕ} (hH1 : (hankelMat a b s .one j).PosDef)
    (hH4 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .four j')) :
    hankelSchur a b s .one j =
      -(polyP a b s .one j (a : ℂ) * (polyQ a b s .four j (a : ℂ))ᴴ) := by
  have hS : (sigmaMat a b s .one j)ᴴ * hankelMat a b s .one j * sigmaMat a b s .four j =
      hankelSchur a b s .one j := by
    rw [conjTranspose_sigmaMat_mul_hankelMat_mul_col a b s hs hH1]
    have hlast : (Matrix.of fun a₁ b₁ ↦ sigmaMat a b s .four j (Fin.last j, a₁) b₁) = 1 := by
      ext a₁ b₁; cases j <;> simp
    rw [hlast, Matrix.mul_one]
  rw [polyP_def]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (blockShiftResolvent j q (a : ℂ)) (blockUnitVec j q),
    resolvent_at_a_mul_blockUnitVec_mul_conjTranspose_polyQ_four a b s hs hH4, Matrix.mul_neg,
    neg_neg, ← Matrix.mul_assoc, hS]

/-- Schur complement factorization :
`\widehat H_{3,j} = P_{3,j}(a) * Q_{2,j}(a)ᴴ`. -/
theorem hankelSchur_three_eq (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) {j : ℕ} (hH3 : (hankelMat a b s .three j).PosDef)
    (hH2 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .two j')) :
    hankelSchur a b s .three j =
      polyP a b s .three j (a : ℂ) * (polyQ a b s .two j (a : ℂ))ᴴ := by
  have hS : (sigmaMat a b s .three j)ᴴ * hankelMat a b s .three j * sigmaMat a b s .two j =
      hankelSchur a b s .three j := by
    rw [conjTranspose_sigmaMat_mul_hankelMat_mul_col a b s hs hH3]
    have hlast : (Matrix.of fun a₁ b₁ ↦ sigmaMat a b s .two j (Fin.last j, a₁) b₁) = 1 := by
      ext a₁ b₁; cases j <;> simp
    rw [hlast, Matrix.mul_one]
  rw [polyP_def]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (blockShiftResolvent j q (a : ℂ)) (blockUnitVec j q),
    resolvent_at_a_mul_blockUnitVec_mul_conjTranspose_polyQ_two a b s hs hH2,
    ← Matrix.mul_assoc, hS]

private lemma conjTranspose_blockShiftL2_mul_hankelMat_shift_rel (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r₁ r₂ : MomentKind) (t : ℝ) (j : ℕ)
    (hrec : ∀ k, momentSeq a b s r₂ k =
      (-((t : ℝ) : ℂ)) • momentSeq a b s r₁ k + momentSeq a b s r₁ (k + 1)) :
    (blockShiftL2 (j + 1) q)ᴴ * hankelMat a b s r₁ (j + 1) *
        (1 - (t : ℂ) • (blockShift (j + 1) q)ᴴ) =
      hankelMat a b s r₁ j * blockUnitVec j q * (blockUnitVec (j + 1) q)ᴴ +
        hankelMat a b s r₂ j * (blockShiftL1 (j + 1) q)ᴴ := by
  ext ⟨r, a₁⟩ ⟨c, b₁⟩
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, mul_conjTranspose_blockShift_general (Nat.le_succ _),
    conjTranspose_blockShiftL2_mul_col_apply, conjTranspose_blockShiftL2_mul_col_apply,
    Matrix.add_apply, mul_conjTranspose_blockUnitVec_apply, mul_blockUnitVec_apply,
    mul_conjTranspose_blockShift_general le_rfl]
  · rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c', rfl⟩
    · simp [hankelMat_apply]
    · simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        ↓reduceIte, zero_add, Nat.add_sub_cancel, hankelMat_apply, Fin.val_castSucc]
      have hmk := congrFun (congrFun (hrec ((r : ℕ) + (c' : ℕ))) a₁) b₁
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hmk
      rw [(by omega : (r : ℕ) + ((c' : ℕ) + 1) = (r : ℕ) + (c' : ℕ) + 1), hmk]; ring
  · intro c b₁ k y; simp [blockShiftL1_apply]
  · intro c b₁ k y; simp [blockShift_apply]

private lemma schur_shift_identity {a b : ℝ} {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    (hs : ∀ k, (s k).IsHermitian) {r₁ r₂ : MomentKind} {j : ℕ}
    (hH2 : (hankelMat a b s r₂ j).PosDef) (hH1 : IsUnit (hankelMat a b s r₁ j))
    (hrec : ∀ k, momentSeq a b s r₂ k =
      (-((a : ℝ) : ℂ)) • momentSeq a b s r₁ k + momentSeq a b s r₁ (k + 1)) :
    (sigmaMat a b s r₂ j)ᴴ * hankelMat a b s r₁ j * blockUnitVec j q *
        ((blockUnitVec (j + 1) q)ᴴ * (blockShiftResolvent (j + 1) q (a : ℂ))ᴴ *
          sigmaMat a b s r₁ (j + 1)) + hankelSchur a b s r₂ j = 0 := by
  have hrel := conjTranspose_blockShiftL2_mul_hankelMat_shift_rel a b s r₁ r₂ a j hrec
  have hnull := conjTranspose_blockShiftL2_mul_hankelMat_mul_sigmaMat_of_isUnit a b s
    (r := r₁) (j := j) hH1
  have hL := congrArg (fun M ↦
      (sigmaMat a b s r₂ j)ᴴ * M *
        ((blockShiftResolvent (j + 1) q (a : ℂ))ᴴ * sigmaMat a b s r₁ (j + 1))) hrel
  have hR : (1 - (a : ℂ) • (blockShift (j + 1) q)ᴴ) *
      (blockShiftResolvent (j + 1) q (a : ℂ))ᴴ = 1 := by
    simpa [RCLike.star_def, Complex.conj_ofReal] using
      one_sub_smul_conjTranspose_blockShift_mul_resolvent (j + 1) q (a : ℂ)
  have hLHS :
      (sigmaMat a b s r₂ j)ᴴ * ((blockShiftL2 (j + 1) q)ᴴ * hankelMat a b s r₁ (j + 1) *
            (1 - (a : ℂ) • (blockShift (j + 1) q)ᴴ)) *
          ((blockShiftResolvent (j + 1) q (a : ℂ))ᴴ * sigmaMat a b s r₁ (j + 1)) = 0 := by
    calc
      (sigmaMat a b s r₂ j)ᴴ * ((blockShiftL2 (j + 1) q)ᴴ * hankelMat a b s r₁ (j + 1) *
            (1 - (a : ℂ) • (blockShift (j + 1) q)ᴴ)) *
          ((blockShiftResolvent (j + 1) q (a : ℂ))ᴴ * sigmaMat a b s r₁ (j + 1))
          = (sigmaMat a b s r₂ j)ᴴ * ((blockShiftL2 (j + 1) q)ᴴ * (hankelMat a b s r₁ (j + 1) *
              (((1 - (a : ℂ) • (blockShift (j + 1) q)ᴴ) *
                (blockShiftResolvent (j + 1) q (a : ℂ))ᴴ) *
                sigmaMat a b s r₁ (j + 1)))) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hR, Matrix.one_mul, hnull, Matrix.mul_zero]
  have hlast : Matrix.of (fun a₁ b₁ ↦
      ((blockShiftL1 (j + 1) q)ᴴ * (blockShiftResolvent (j + 1) q (a : ℂ))ᴴ *
        sigmaMat a b s r₁ (j + 1)) (Fin.last j, a₁) b₁) = 1 := by
    ext a₁ b₁
    rw [Matrix.of_apply, conjTranspose_blockShiftL1_mul_conjTranspose_blockShiftResolvent,
      Matrix.mul_assoc, conjTranspose_blockShiftResolvent_mul_col_last,
      conjTranspose_blockShiftL1_mul_col_apply, Fin.succ_last, sigmaMat_succ_last]
  have hcol := conjTranspose_sigmaMat_mul_hankelMat_mul_col a b s hs hH2
    ((blockShiftL1 (j + 1) q)ᴴ * (blockShiftResolvent (j + 1) q (a : ℂ))ᴴ *
      sigmaMat a b s r₁ (j + 1))
  rw [hlast, Matrix.mul_one] at hcol
  rw [hLHS, Matrix.mul_add, Matrix.add_mul] at hL
  simpa only [Matrix.mul_assoc] using (by rw [← hcol]; simpa only [Matrix.mul_assoc] using hL.symm)

/-- Schur complement factorization :
`\widehat H_{2,j} = -Q_{2,j}(a) * P_{3,j+1}(a)ᴴ`. -/
theorem hankelSchur_two_eq (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) {j : ℕ} (hH2 : (hankelMat a b s .two j).PosDef)
    (hH3 : IsUnit (hankelMat a b s .three j)) :
    hankelSchur a b s .two j =
      -(polyQ a b s .two j (a : ℂ) * (polyP a b s .three (j + 1) (a : ℂ))ᴴ) := by
  have h := schur_shift_identity hs hH2 hH3 (momentSeq_two_eq_three a b s)
  rw [← polyQ_two_at_a, ← conjTranspose_polyP] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Schur complement factorization  indexed at `j ≥ 1`:
`\widehat H_{2,j-1} = -Q_{2,j-1}(a) * P_{3,j}(a)ᴴ`. -/
theorem hankelSchur_two_pred_eq (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) {j : ℕ} (hj : 0 < j)
    (hH2 : (hankelMat a b s .two (j - 1)).PosDef)
    (hH3 : IsUnit (hankelMat a b s .three (j - 1))) :
    hankelSchur a b s .two (j - 1) =
      -(polyQ a b s .two (j - 1) (a : ℂ) * (polyP a b s .three j (a : ℂ))ᴴ) := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact hankelSchur_two_eq a b s hs hH2 hH3

/-- Schur complement factorization :
`\widehat H_{4,j} = Q_{4,j}(a) * P_{1,j+1}(a)ᴴ`. -/
theorem hankelSchur_four_eq (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) {j : ℕ} (hH4 : (hankelMat a b s .four j).PosDef)
    (hH1 : IsUnit (hankelMat a b s .one j)) :
    hankelSchur a b s .four j =
      polyQ a b s .four j (a : ℂ) * (polyP a b s .one (j + 1) (a : ℂ))ᴴ := by
  have h := schur_shift_identity hs hH4 hH1 (fun k ↦ by simp [momentSeq_four, momentSeq_one])
  rw [← conjTranspose_polyP, show (sigmaMat a b s .four j)ᴴ * hankelMat a b s .one j *
      blockUnitVec j q = -polyQ a b s .four j (a : ℂ) by rw [polyQ_four_at_a, neg_neg],
    Matrix.neg_mul] at h
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg, add_comm, ← h])

end SchurPolyIdentities

section HausdorffPosDefBridge

variable {q : ℕ}

private lemma blockShiftL1_sub_smul_blockShiftL2_mulVec_injective (j q : ℕ) (t : ℝ) :
    Function.Injective (blockShiftL1 (j + 1) q - (t : ℂ) • blockShiftL2 (j + 1) q).mulVec := by
  intro x y hxy
  have h0 : (blockShiftL1 (j + 1) q - (t : ℂ) • blockShiftL2 (j + 1) q) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  suffices hdiff : x - y = 0 by exact sub_eq_zero.mp hdiff
  let d := x - y
  have hrow : ∀ (k : Fin (j + 1)) (a₁ : Fin q),
      d (k, a₁) = (t : ℂ) * if hk : (k : ℕ) + 1 < j + 1 then d (⟨(k : ℕ) + 1, hk⟩, a₁) else 0 := by
    intro k a₁; have he := congrFun h0 (k.succ, a₁)
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, sub_eq_zero] at he
    have hL1 : (blockShiftL1 (j + 1) q *ᵥ d) (k.succ, a₁) = d (k, a₁) := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single a₁]
        · simp [blockShiftL1_apply]
        · intro b _ hb; simp [blockShiftL1_apply, hb.symm]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro c _ hc; exact Finset.sum_eq_zero fun b _ ↦ by
          have hne : (k : ℕ) + 1 ≠ (c : ℕ) + 1 := fun h ↦ hc (Fin.ext (by omega))
          rw [blockShiftL1_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne), zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hL2 : (blockShiftL2 (j + 1) q *ᵥ d) (k.succ, a₁) =
        if hk : (k : ℕ) + 1 < j + 1 then d (⟨(k : ℕ) + 1, hk⟩, a₁) else 0 := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      by_cases hk : (k : ℕ) + 1 < j + 1
      · simp only [hk, ↓reduceDIte]; let c₀ : Fin (j + 1) := ⟨(k : ℕ) + 1, hk⟩
        rw [Finset.sum_eq_single c₀]
        · rw [Finset.sum_eq_single a₁]
          · simp [c₀, blockShiftL2_apply]
          · intro b _ hb; simp [blockShiftL2_apply, hb.symm]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · intro c _ hc; exact Finset.sum_eq_zero fun b _ ↦ by
            have hne : (k : ℕ) + 1 ≠ (c : ℕ) := fun h ↦ hc (Fin.ext (by simp [c₀]; omega))
            rw [blockShiftL2_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne), zero_mul]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · simp only [hk, ↓reduceDIte]
        exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun b _ ↦ by
          have hne : (k : ℕ) + 1 ≠ (c : ℕ) := by omega
          rw [blockShiftL2_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hne), zero_mul]
    rw [hL1, hL2] at he; exact he
  have hind : ∀ m : ℕ, ∀ (k : Fin (j + 1)) (a₁ : Fin q), j - (k : ℕ) ≤ m → d (k, a₁) = 0 := by
    intro m; induction m with
    | zero =>
      intro k a₁ hk; have hlt : ¬((k : ℕ) < j) := by omega
      simp [hrow k a₁, hlt]
    | succ m ih =>
      intro k a₁ hk; by_cases hlt : (k : ℕ) + 1 < j + 1
      · simp [hrow k a₁, hlt, ih ⟨(k : ℕ) + 1, hlt⟩ a₁ (by dsimp; omega)]
      · simp [hrow k a₁, hlt]
  funext ⟨k, a₁⟩; exact hind j k a₁ (Nat.sub_le j (k : ℕ))

private lemma blockShiftL1_sub_smul_blockShiftL2_conjTranspose_mul_hankelMat (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (t : ℝ) (j : ℕ) :
    (blockShiftL1 (j + 1) q - (t : ℂ) • blockShiftL2 (j + 1) q)ᴴ * hankelMat a b s r (j + 1) *
        (blockShiftL1 (j + 1) q - (t : ℂ) • blockShiftL2 (j + 1) q) =
      Matrix.of fun ⟨r₁, a₁⟩ ⟨c₁, b₁⟩ ↦
        momentSeq a b s r ((r₁ : ℕ) + (c₁ : ℕ) + 2) a₁ b₁ -
          (2 : ℂ) * (t : ℂ) * momentSeq a b s r ((r₁ : ℕ) + (c₁ : ℕ) + 1) a₁ b₁ +
          (t : ℂ) ^ 2 * momentSeq a b s r ((r₁ : ℕ) + (c₁ : ℕ)) a₁ b₁ := by
  let L1 := blockShiftL1 (j + 1) q
  let L2 := blockShiftL2 (j + 1) q
  let H := hankelMat a b s r (j + 1)
  have h11 : ∀ r₁ c₁ : Fin (j + 1), ∀ a₁ b₁ : Fin q,
      (L1ᴴ * H * L1) (r₁, a₁) (c₁, b₁) = momentSeq a b s r ((r₁ : ℕ) + (c₁ : ℕ) + 2) a₁ b₁ := by
    intro r₁ c₁ a₁ b₁; rw [mul_blockShiftL1_apply, conjTranspose_blockShiftL1_mul_col_apply]
    dsimp only [H]; rw [hankelMat_apply]
    simp [(by omega : (r₁ : ℕ) + 1 + ((c₁ : ℕ) + 1) = (r₁ : ℕ) + (c₁ : ℕ) + 2)]
  have h12 : L1ᴴ * H * L2 = shiftedHankelMat a b s r j :=
    (shiftedHankelMat_eq_conjTranspose_blockShiftL1_mul_hankelMat_mul_blockShiftL2 a b s r j).symm
  have h21 : L2ᴴ * H * L1 = shiftedHankelMat a b s r j :=
    (shiftedHankelMat_eq_conjTranspose_blockShiftL2_mul_hankelMat_mul_blockShiftL1 a b s r j).symm
  have h22 : L2ᴴ * H * L2 = hankelMat a b s r j :=
    conjTranspose_blockShiftL2_mul_hankelMat_mul_blockShiftL2 a b s r j
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
  have hL : ((L1 - (t : ℂ) • L2)ᴴ * H * (L1 - (t : ℂ) • L2)) (r₁, a₁) (c₁, b₁) =
      (L1ᴴ * H * L1) (r₁, a₁) (c₁, b₁) - (t : ℂ) * (L1ᴴ * H * L2) (r₁, a₁) (c₁, b₁) -
        (t : ℂ) * (L2ᴴ * H * L1) (r₁, a₁) (c₁, b₁) +
        (t : ℂ) ^ 2 * (L2ᴴ * H * L2) (r₁, a₁) (c₁, b₁) := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  rw [hL, h11, h12, h21, h22]; simp only [shiftedHankelMat_apply, hankelMat_apply, Matrix.of_apply]
  ring

/-- `(b - a) • H_{1,n} = H_{3,n} + H_{4,n}`. -/
theorem smul_hankelMat_one_eq_three_add_four (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (n : ℕ) :
    ((b - a : ℝ) : ℂ) • hankelMat a b s .one n =
      hankelMat a b s .three n + hankelMat a b s .four n := by
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
  have hm := congrFun (congrFun (momentSeq_three_add_four a b s ((r₁ : ℕ) + (c₁ : ℕ))) a₁) b₁
  simpa [hankelMat_apply, momentSeq_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
    hm.symm

/-- Quadratic identity for `(b - a) • H_{2,j}` in terms of `H_{4,j+1}` and `H_{3,j+1}`. -/
theorem smul_hankelMat_two_eq_three_add_four (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (j : ℕ) :
    ((b - a : ℝ) : ℂ) • hankelMat a b s .two j =
      (blockShiftL1 (j + 1) q - (b : ℂ) • blockShiftL2 (j + 1) q)ᴴ *
          hankelMat a b s .four (j + 1) *
          (blockShiftL1 (j + 1) q - (b : ℂ) • blockShiftL2 (j + 1) q) +
        (blockShiftL1 (j + 1) q - (a : ℂ) • blockShiftL2 (j + 1) q)ᴴ *
          hankelMat a b s .three (j + 1) *
          (blockShiftL1 (j + 1) q - (a : ℂ) • blockShiftL2 (j + 1) q) := by
  rw [blockShiftL1_sub_smul_blockShiftL2_conjTranspose_mul_hankelMat,
    blockShiftL1_sub_smul_blockShiftL2_conjTranspose_mul_hankelMat]
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.of_apply, hankelMat_apply,
    momentSeq_two, momentSeq_three, momentSeq_four, Matrix.sub_apply]; push_cast; ring

/-- Quadratic identity for `(b - a) • H_{3,j}` in terms of `H_{2,j}` and `H_{1,j+1}`. -/
theorem smul_hankelMat_three_eq_two_add_one (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (j : ℕ) :
    ((b - a : ℝ) : ℂ) • hankelMat a b s .three j =
      hankelMat a b s .two j +
        (blockShiftL1 (j + 1) q - (b : ℂ) • blockShiftL2 (j + 1) q)ᴴ *
          hankelMat a b s .one (j + 1) *
          (blockShiftL1 (j + 1) q - (b : ℂ) • blockShiftL2 (j + 1) q) := by
  rw [blockShiftL1_sub_smul_blockShiftL2_conjTranspose_mul_hankelMat]
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.of_apply, hankelMat_apply,
    momentSeq_three, momentSeq_two, momentSeq_one, Matrix.sub_apply]; push_cast; ring

/-- Quadratic identity for `(b - a) • H_{4,j}` in terms of `H_{2,j}` and `H_{1,j+1}`. -/
theorem smul_hankelMat_four_eq_two_add_one (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (j : ℕ) :
    ((b - a : ℝ) : ℂ) • hankelMat a b s .four j =
      hankelMat a b s .two j +
        (blockShiftL1 (j + 1) q - (a : ℂ) • blockShiftL2 (j + 1) q)ᴴ *
          hankelMat a b s .one (j + 1) *
          (blockShiftL1 (j + 1) q - (a : ℂ) • blockShiftL2 (j + 1) q) := by
  rw [blockShiftL1_sub_smul_blockShiftL2_conjTranspose_mul_hankelMat]
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.of_apply, hankelMat_apply,
    momentSeq_four, momentSeq_two, momentSeq_one, Matrix.sub_apply]; push_cast; ring

private lemma posDef_of_real_smul_eq {n : Type*} {c : ℝ} (hc : 0 < c)
    {M N : Matrix n n ℂ} (hEq : (c : ℂ) • M = N) (hN : N.PosDef) : M.PosDef := by
  have hinv : M = ((c⁻¹ : ℝ) : ℂ) • N := by
    rw [← hEq, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one,
      one_smul]
  rw [hinv]; exact hN.smul (Complex.zero_lt_real.mpr (inv_pos.mpr hc))

/-- From `IsHausdorffPosDefEven a b s n`, `H_{3,j}` is positive definite for all `j ≤ n`. -/
theorem hankelMat_three_posDef_of_even {a b : ℝ} {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    {n j : ℕ} (hj : j ≤ n) (hEven : IsHausdorffPosDefEven a b s n) :
    (hankelMat a b s .three j).PosDef := by
  rw [isHausdorffPosDefEven_iff] at hEven; exact hankelMat_posDef_of_le hj hEven.1

/-- From `IsHausdorffPosDefEven a b s n`, `H_{4,j}` is positive definite for all `j ≤ n`. -/
theorem hankelMat_four_posDef_of_even {a b : ℝ} {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    {n j : ℕ} (hj : j ≤ n) (hEven : IsHausdorffPosDefEven a b s n) :
    (hankelMat a b s .four j).PosDef := by
  rw [isHausdorffPosDefEven_iff] at hEven; exact hankelMat_posDef_of_le hj hEven.2

/-- From `IsHausdorffPosDefEven a b s n` with `a < b`, `H_{1,j}` is positive definite for all
`j ≤ n`. -/
theorem hankelMat_one_posDef_of_even {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} {n j : ℕ} (hj : j ≤ n)
    (hEven : IsHausdorffPosDefEven a b s n) : (hankelMat a b s .one j).PosDef :=
  posDef_of_real_smul_eq (sub_pos.mpr hab) (smul_hankelMat_one_eq_three_add_four a b s j)
    ((hankelMat_three_posDef_of_even hj hEven).add (hankelMat_four_posDef_of_even hj hEven))

/-- From `IsHausdorffPosDefEven a b s n` with `a < b`, `H_{2,j}` is positive definite for all
`j < n`. -/
theorem hankelMat_two_posDef_of_even {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} {n j : ℕ} (hj : j < n)
    (hEven : IsHausdorffPosDefEven a b s n) : (hankelMat a b s .two j).PosDef :=
  posDef_of_real_smul_eq (sub_pos.mpr hab) (smul_hankelMat_two_eq_three_add_four a b s j)
    (((hankelMat_four_posDef_of_even hj hEven).conjTranspose_mul_mul_same
      (blockShiftL1_sub_smul_blockShiftL2_mulVec_injective j q b)).add
      ((hankelMat_three_posDef_of_even hj hEven).conjTranspose_mul_mul_same
        (blockShiftL1_sub_smul_blockShiftL2_mulVec_injective j q a)))

/-- From `IsHausdorffPosDefOdd a b s n`, `H_{1,j}` is positive definite for all `j ≤ n`. -/
theorem hankelMat_one_posDef_of_odd {a b : ℝ} {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    {n j : ℕ} (hj : j ≤ n) (hOdd : IsHausdorffPosDefOdd a b s n) :
    (hankelMat a b s .one j).PosDef := hankelMat_posDef_of_le hj hOdd.1

/-- From `IsHausdorffPosDefOdd a b s n`, `H_{2,j}` is positive definite for all `j < n`. -/
theorem hankelMat_two_posDef_of_odd {a b : ℝ} {s : ℕ → Matrix (Fin q) (Fin q) ℂ}
    {n j : ℕ} (hj : j < n) (hOdd : IsHausdorffPosDefOdd a b s n) :
    (hankelMat a b s .two j).PosDef := by
  cases n with
  | zero => omega
  | succ n' =>
    rw [isHausdorffPosDefOdd_succ_iff] at hOdd
    exact hankelMat_posDef_of_le (Nat.lt_succ_iff.mp hj) hOdd.2

/-- From `IsHausdorffPosDefOdd a b s n` with `a < b`, `H_{3,j}` is positive definite for all
`j < n`. -/
theorem hankelMat_three_posDef_of_odd {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} {n j : ℕ} (hj : j < n)
    (hOdd : IsHausdorffPosDefOdd a b s n) : (hankelMat a b s .three j).PosDef :=
  posDef_of_real_smul_eq (sub_pos.mpr hab) (smul_hankelMat_three_eq_two_add_one a b s j)
    ((hankelMat_two_posDef_of_odd hj hOdd).add
      ((hankelMat_one_posDef_of_odd hj hOdd).conjTranspose_mul_mul_same
        (blockShiftL1_sub_smul_blockShiftL2_mulVec_injective j q b)))

/-- From `IsHausdorffPosDefOdd a b s n` with `a < b`, `H_{4,j}` is positive definite for all
`j < n`. -/
theorem hankelMat_four_posDef_of_odd {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} {n j : ℕ} (hj : j < n)
    (hOdd : IsHausdorffPosDefOdd a b s n) : (hankelMat a b s .four j).PosDef :=
  posDef_of_real_smul_eq (sub_pos.mpr hab) (smul_hankelMat_four_eq_two_add_one a b s j)
    ((hankelMat_two_posDef_of_odd hj hOdd).add
      ((hankelMat_one_posDef_of_odd hj hOdd).conjTranspose_mul_mul_same
        (blockShiftL1_sub_smul_blockShiftL2_mulVec_injective j q a)))

private lemma isUnit_pair_of_mul_conjTranspose {A B : Matrix (Fin q) (Fin q) ℂ}
    (h : IsUnit (A * Bᴴ)) : IsUnit A ∧ IsUnit B := by
  have hdet : IsUnit (A.det * star B.det) := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul]; exact Matrix.isUnit_iff_isUnit_det _ |>.mp h
  rw [IsUnit.mul_iff] at hdet
  exact ⟨(Matrix.isUnit_iff_isUnit_det A).mpr hdet.1,
    (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_star.mp hdet.2)⟩

private lemma isUnit_pair_of_neg_mul_conjTranspose {A B : Matrix (Fin q) (Fin q) ℂ}
    (h : IsUnit (-(A * Bᴴ))) : IsUnit A ∧ IsUnit B :=
  isUnit_pair_of_mul_conjTranspose (by simpa using h.neg)

private lemma isUnit_pair_polyQ_four_polyP_one_of_even {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n j : ℕ}
    (hj : j ≤ n) (hEven : IsHausdorffPosDefEven a b s n) :
    IsUnit (polyQ a b s .four j (a : ℂ)) ∧ IsUnit (polyP a b s .one (j + 1) (a : ℂ)) := by
  have hH4 := hankelMat_four_posDef_of_even hj hEven
  have hS4 := (hankelSchur_posDef_of_le hs le_rfl hH4).isUnit
  rw [hankelSchur_four_eq a b s hs hH4 (hankelMat_one_posDef_of_even hab hj hEven).isUnit] at hS4
  exact isUnit_pair_of_mul_conjTranspose hS4

private lemma isUnit_pair_polyP_three_polyQ_two_of_even {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n j : ℕ}
    (hj : j ≤ n) (hEven : IsHausdorffPosDefEven a b s n) :
    IsUnit (polyP a b s .three j (a : ℂ)) ∧ IsUnit (polyQ a b s .two j (a : ℂ)) := by
  have hH3 := hankelMat_three_posDef_of_even hj hEven
  have hH2 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .two j') := fun j' hj' ↦
    (hankelMat_two_posDef_of_even hab (by omega) hEven).isUnit
  have hS3 := (hankelSchur_posDef_of_le hs le_rfl hH3).isUnit
  rw [hankelSchur_three_eq a b s hs hH3 hH2] at hS3; exact isUnit_pair_of_mul_conjTranspose hS3

private lemma isUnit_pair_polyP_one_polyQ_four_of_odd {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n j : ℕ}
    (hj : j ≤ n) (hOdd : IsHausdorffPosDefOdd a b s n) :
    IsUnit (polyP a b s .one j (a : ℂ)) ∧ IsUnit (polyQ a b s .four j (a : ℂ)) := by
  have hH1 := hankelMat_one_posDef_of_odd hj hOdd
  have hH4 : ∀ j' : ℕ, j = j' + 1 → IsUnit (hankelMat a b s .four j') := fun j' hj' ↦
    (hankelMat_four_posDef_of_odd hab (by omega) hOdd).isUnit
  have hS1 := (hankelSchur_posDef_of_le hs le_rfl hH1).isUnit
  rw [hankelSchur_one_eq a b s hs hH1 hH4] at hS1; exact isUnit_pair_of_neg_mul_conjTranspose hS1

private lemma isUnit_pair_polyQ_two_polyP_three_of_odd {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n j : ℕ}
    (hj : j < n) (hOdd : IsHausdorffPosDefOdd a b s n) :
    IsUnit (polyQ a b s .two j (a : ℂ)) ∧ IsUnit (polyP a b s .three (j + 1) (a : ℂ)) := by
  have hH2 := hankelMat_two_posDef_of_odd hj hOdd
  have hS2 := (hankelSchur_posDef_of_le hs le_rfl hH2).isUnit
  rw [hankelSchur_two_eq a b s hs hH2 (hankelMat_three_posDef_of_odd hab hj hOdd).isUnit] at hS2
  exact isUnit_pair_of_neg_mul_conjTranspose hS2

/-- Remark  (even case): `P_{1,j}(a)` is invertible for all `j ≤ n + 1`. -/
theorem isUnit_polyP_one_at_a_of_even {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n j : ℕ}
    (hj : j ≤ n + 1) (hEven : IsHausdorffPosDefEven a b s n) :
    IsUnit (polyP a b s .one j (a : ℂ)) := by
  cases j with
  | zero => rw [polyP_zero]; exact isUnit_one
  | succ j' =>
    exact (isUnit_pair_polyQ_four_polyP_one_of_even hab hs (Nat.succ_le_succ_iff.mp hj) hEven).2

/-- Remark  (even case): `Q_{4,j}(a)` is invertible for all `j ≤ n`. -/
theorem isUnit_polyQ_four_at_a_of_even {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n j : ℕ}
    (hj : j ≤ n) (hEven : IsHausdorffPosDefEven a b s n) :
    IsUnit (polyQ a b s .four j (a : ℂ)) :=
  (isUnit_pair_polyQ_four_polyP_one_of_even hab hs hj hEven).1

/-- Remark  (even case): `Q_{2,j}(a)` is invertible for all `j ≤ n`. -/
theorem isUnit_polyQ_two_at_a_of_even {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n j : ℕ}
    (hj : j ≤ n) (hEven : IsHausdorffPosDefEven a b s n) :
    IsUnit (polyQ a b s .two j (a : ℂ)) :=
  (isUnit_pair_polyP_three_polyQ_two_of_even hab hs hj hEven).2

/-- Remark  (even case): `P_{3,j}(a)` is invertible for all `j ≤ n`. -/
theorem isUnit_polyP_three_at_a_of_even {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n j : ℕ}
    (hj : j ≤ n) (hEven : IsHausdorffPosDefEven a b s n) :
    IsUnit (polyP a b s .three j (a : ℂ)) :=
  (isUnit_pair_polyP_three_polyQ_two_of_even hab hs hj hEven).1

/-- Remark  (odd case): `P_{1,j}(a)` is invertible for all `j ≤ n`. -/
theorem isUnit_polyP_one_at_a_of_odd {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n j : ℕ}
    (hj : j ≤ n) (hOdd : IsHausdorffPosDefOdd a b s n) :
    IsUnit (polyP a b s .one j (a : ℂ)) :=
  (isUnit_pair_polyP_one_polyQ_four_of_odd hab hs hj hOdd).1

/-- Remark  (odd case): `Q_{4,j}(a)` is invertible for all `j ≤ n`. -/
theorem isUnit_polyQ_four_at_a_of_odd {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n j : ℕ}
    (hj : j ≤ n) (hOdd : IsHausdorffPosDefOdd a b s n) :
    IsUnit (polyQ a b s .four j (a : ℂ)) :=
  (isUnit_pair_polyP_one_polyQ_four_of_odd hab hs hj hOdd).2

/-- Remark  (odd case): `P_{3,j}(a)` is invertible for all `j ≤ n`. -/
theorem isUnit_polyP_three_at_a_of_odd {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n j : ℕ}
    (hj : j ≤ n) (hOdd : IsHausdorffPosDefOdd a b s n) :
    IsUnit (polyP a b s .three j (a : ℂ)) := by
  cases j with
  | zero => rw [polyP_zero]; exact isUnit_one
  | succ j' => exact (isUnit_pair_polyQ_two_polyP_three_of_odd hab hs (by omega) hOdd).2

/-- Remark  (odd case): `Q_{2,j}(a)` is invertible for all `j < n`. -/
theorem isUnit_polyQ_two_at_a_of_odd {a b : ℝ} (hab : a < b)
    {s : ℕ → Matrix (Fin q) (Fin q) ℂ} (hs : ∀ k, (s k).IsHermitian) {n j : ℕ}
    (hj : j < n) (hOdd : IsHausdorffPosDefOdd a b s n) :
    IsUnit (polyQ a b s .two j (a : ℂ)) :=
  (isUnit_pair_polyQ_two_polyP_three_of_odd hab hs hj hOdd).1

end HausdorffPosDefBridge

end Papers.arxiv_2210_00374
