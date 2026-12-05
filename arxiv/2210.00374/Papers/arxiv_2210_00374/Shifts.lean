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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FinCases

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Block Shifts, Truncations, and Symplectic Sign Matrices

Foundational block-matrix shift, truncation, resolvent, and signature matrices for
`arXiv:2210.00374` (Section 2.1 and Section 4):

- Block down-shift matrix `T_j`, resolvent `R_j(z) = (I - z T_j)⁻¹ = ∑_{ℓ=0}^j z^ℓ T_j^ℓ`,
  truncation inclusions `L_{1,j}`, `L_{2,j}`, and unit block vector `v_j` on
  `Fin (j + 1) × Fin q`.
- Section 2.1 shift and truncation identities (`eq:LLId`–`eqV9`).
- `2q × 2q` block matrices `J_q` and `fraktJ_q` (`eqn:11`–`eqJJ1`).

## Main declarations

- `Papers.arxiv_2210_00374.blockShift` (`T_j`)
- `Papers.arxiv_2210_00374.blockShiftResolvent` (`R_j(z)`)
- `Papers.arxiv_2210_00374.blockShiftL1`, `Papers.arxiv_2210_00374.blockShiftL2`
  (`L_{1,j}`, `L_{2,j}`)
- `Papers.arxiv_2210_00374.blockUnitVec` (`v_j`)
- `Papers.arxiv_2210_00374.sympJ`, `Papers.arxiv_2210_00374.flipJ` (`J_q`, `\mathfrak J_q`)
- All Section 2.1 identities `blockShiftL1_conjTranspose_mul_self` through
  `conjTranspose_blockShiftResolvent_mul_blockShiftL2`.

## Source correspondence

- `TWO-submitted-2022-10-01.tex`:
  - Section 2.1 (–): `blockShift`, `blockShiftResolvent`,
    `blockShiftL1`, `blockShiftL2`, `blockUnitVec`, and algebraic identities.
  - Section 4 (–): `sympJ`, `flipJ`.

## Formalization Notes

- Definition `eq:v_j` (line 537) writes `v_j := L_{2,j-1} v_{j-1}`, whereas the size-compatible
  product is `L_{2,j} v_{j-1}` (established here as `blockShiftL2_mul_blockUnitVec`).
-/

@[expose] public section

open Complex Matrix
open scoped ComplexConjugate

namespace Papers.arxiv_2210_00374

section BlockShift

variable {q : ℕ}

/-- Block down-shift matrix `T_j ∈ M_q((j + 1) × (j + 1))` with `I_q` on the first subdiagonal
and zero elsewhere. -/
def blockShift (j q : ℕ) : Matrix (Fin (j + 1) × Fin q) (Fin (j + 1) × Fin q) ℂ :=
  Matrix.of fun ⟨r, a⟩ ⟨c, b⟩ ↦
    if (r : ℕ) = (c : ℕ) + 1 ∧ a = b then 1 else 0

/-- Definitional expansion of `blockShift`. -/
theorem blockShift_def (j q : ℕ) :
    blockShift j q = Matrix.of fun ⟨r, a⟩ ⟨c, b⟩ ↦
      if (r : ℕ) = (c : ℕ) + 1 ∧ a = b then 1 else 0 := rfl

@[simp, grind =]
theorem blockShift_apply (j q : ℕ) (r c : Fin (j + 1)) (a b : Fin q) :
    blockShift j q (r, a) (c, b) = if (r : ℕ) = (c : ℕ) + 1 ∧ a = b then 1 else 0 := rfl

/-- At `j = 0`, `T_0 = 0`. -/
@[simp]
theorem blockShift_zero (q : ℕ) : blockShift 0 q = 0 := by
  ext ⟨r, a⟩ ⟨c, b⟩
  fin_cases r; fin_cases c
  simp [blockShift_apply]

/-- `(r, c)`-block evaluation of `blockShift j q`. -/
theorem blockShift_block_apply (j q : ℕ) (r c : Fin (j + 1)) (a b : Fin q) :
    blockShift j q (r, a) (c, b) =
      if (r : ℕ) = (c : ℕ) + 1 then (1 : Matrix (Fin q) (Fin q) ℂ) a b else 0 := by
  by_cases hrc : (r : ℕ) = (c : ℕ) + 1
  · simp [blockShift_apply, hrc, Matrix.one_apply]
  · simp [blockShift_apply, hrc]

/-- Block `(j + 1) × j` lower inclusion `L_{1,j} = [0; I_{jq}]`. -/
def blockShiftL1 (j q : ℕ) : Matrix (Fin (j + 1) × Fin q) (Fin j × Fin q) ℂ :=
  Matrix.of fun ⟨r, a⟩ ⟨c, b⟩ ↦
    if (r : ℕ) = (c : ℕ) + 1 ∧ a = b then 1 else 0

/-- Definitional expansion of `blockShiftL1`. -/
theorem blockShiftL1_def (j q : ℕ) :
    blockShiftL1 j q = Matrix.of fun ⟨r, a⟩ ⟨c, b⟩ ↦
      if (r : ℕ) = (c : ℕ) + 1 ∧ a = b then 1 else 0 := rfl

@[simp, grind =]
theorem blockShiftL1_apply (j q : ℕ) (r : Fin (j + 1)) (c : Fin j) (a b : Fin q) :
    blockShiftL1 j q (r, a) (c, b) = if (r : ℕ) = (c : ℕ) + 1 ∧ a = b then 1 else 0 := rfl

/-- Block `(j + 1) × j` upper inclusion `L_{2,j} = [I_{jq}; 0]`. -/
def blockShiftL2 (j q : ℕ) : Matrix (Fin (j + 1) × Fin q) (Fin j × Fin q) ℂ :=
  Matrix.of fun ⟨r, a⟩ ⟨c, b⟩ ↦
    if (r : ℕ) = (c : ℕ) ∧ a = b then 1 else 0

/-- Definitional expansion of `blockShiftL2`. -/
theorem blockShiftL2_def (j q : ℕ) :
    blockShiftL2 j q = Matrix.of fun ⟨r, a⟩ ⟨c, b⟩ ↦
      if (r : ℕ) = (c : ℕ) ∧ a = b then 1 else 0 := rfl

@[simp, grind =]
theorem blockShiftL2_apply (j q : ℕ) (r : Fin (j + 1)) (c : Fin j) (a b : Fin q) :
    blockShiftL2 j q (r, a) (c, b) = if (r : ℕ) = (c : ℕ) ∧ a = b then 1 else 0 := rfl

/-- Block vector `v_j = [I_q; 0; ...; 0]` of size `(j + 1)q × q`. -/
def blockUnitVec (j q : ℕ) : Matrix (Fin (j + 1) × Fin q) (Fin q) ℂ :=
  Matrix.of fun ⟨r, a⟩ b ↦ if (r : ℕ) = 0 ∧ a = b then 1 else 0

/-- Definitional expansion of `blockUnitVec`. -/
theorem blockUnitVec_def (j q : ℕ) :
    blockUnitVec j q = Matrix.of fun ⟨r, a⟩ b ↦ if (r : ℕ) = 0 ∧ a = b then 1 else 0 := rfl

@[simp, grind =]
theorem blockUnitVec_apply (j q : ℕ) (r : Fin (j + 1)) (a b : Fin q) :
    blockUnitVec j q (r, a) b = if (r : ℕ) = 0 ∧ a = b then 1 else 0 := rfl

/-- At `j = 0`, `v_0 = I_q` up to the canonical `(0, a) ↦ a` equivalence. -/
theorem blockUnitVec_zero_apply (q : ℕ) (r : Fin 1) (a b : Fin q) :
    blockUnitVec 0 q (r, a) b = (1 : Matrix (Fin q) (Fin q) ℂ) a b := by
  fin_cases r
  simp [blockUnitVec_apply, Matrix.one_apply]

/-- `v_jᴴ * v_j = I_q`. -/
@[simp]
theorem conjTranspose_blockUnitVec_mul_self (j q : ℕ) :
    (blockUnitVec j q)ᴴ * blockUnitVec j q = 1 := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp only [Matrix.conjTranspose_apply, blockUnitVec_apply, Fin.val_zero, true_and,
    Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ↓reduceIte,
    star_zero, mul_zero, Finset.sum_const_zero, add_zero]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx; simp [hx]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · rw [Matrix.one_apply_ne hab]
    exact Finset.sum_eq_zero fun x _ ↦ by
      by_cases hxa : a = x
      · subst hxa; simp [hab]
      · simp [Ne.symm hxa]

/-- `L_{2,j} * v_{j-1} = v_j` (corrected dimension index vs ). -/
@[simp]
theorem blockShiftL2_mul_blockUnitVec (j q : ℕ) :
    blockShiftL2 (j + 1) q * blockUnitVec j q = blockUnitVec (j + 1) q := by
  ext ⟨r, a⟩ b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hr : (r : ℕ) = 0
  · rw [Finset.sum_eq_single (0 : Fin (j + 1))]
    · rw [Finset.sum_eq_single a]
      · simp [hr]
      · intro x _ hxa; simp [Ne.symm hxa]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro c _ hc
      exact Finset.sum_eq_zero fun x _ ↦ by
        have hc0 : (c : ℕ) ≠ 0 := fun h ↦ hc (Fin.ext h)
        simp [hc0]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · simp only [blockUnitVec_apply, hr, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun x _ ↦ by
      by_cases hc : (c : ℕ) = 0
      · have hrc : (r : ℕ) ≠ (c : ℕ) := by omega
        simp [hrc]
      · simp [hc]

/-- `L_{2,j}ᴴ * v_j = v_{j-1}` for `j ≥ 1`. -/
@[simp]
theorem conjTranspose_blockShiftL2_mul_blockUnitVec (j q : ℕ) :
    (blockShiftL2 (j + 1) q)ᴴ * blockUnitVec (j + 1) q = blockUnitVec j q := by
  ext ⟨r, a⟩ b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hr : (r : ℕ) = 0
  · rw [Finset.sum_eq_single (0 : Fin (j + 2))]
    · rw [Finset.sum_eq_single a]
      · simp [hr]
      · intro x _ hxa; simp [hxa]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro c _ hc
      exact Finset.sum_eq_zero fun x _ ↦ by
        have hc0 : (c : ℕ) ≠ 0 := fun h ↦ hc (Fin.ext h)
        simp [hc0]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · simp only [blockUnitVec_apply, hr, false_and, ↓reduceIte]
    exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun x _ ↦ by
      by_cases hc : (c : ℕ) = 0
      · have hrc : (c : ℕ) ≠ (r : ℕ) := by omega
        simp [hrc]
      · simp [hc]

/-- `L_{1,j}ᴴ * v_j = 0`. -/
@[simp]
theorem conjTranspose_blockShiftL1_mul_blockUnitVec (j q : ℕ) :
    (blockShiftL1 j q)ᴴ * blockUnitVec j q = 0 := by
  ext ⟨r, a⟩ b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.zero_apply]
  exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun x _ ↦ by
    by_cases hc : (c : ℕ) = 0 <;> simp [hc]

/-- `T_jᴴ * v_j = 0`. -/
@[simp]
theorem conjTranspose_blockShift_mul_blockUnitVec (j q : ℕ) :
    (blockShift j q)ᴴ * blockUnitVec j q = 0 := by
  ext ⟨r, a⟩ b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.zero_apply]
  exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun x _ ↦ by
    by_cases hc : (c : ℕ) = 0 <;> simp [hc]

/-- `L_{1,j}ᴴ * L_{1,j} = I`. -/
@[simp]
theorem blockShiftL1_conjTranspose_mul_self (j q : ℕ) :
    (blockShiftL1 j q)ᴴ * blockShiftL1 j q = 1 := by
  ext ⟨r₁, a₁⟩ ⟨r₂, a₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h12 : r₁ = r₂ ∧ a₁ = a₂
  · obtain ⟨rfl, rfl⟩ := h12
    rw [Matrix.one_apply_eq, Finset.sum_eq_single r₁.succ]
    · rw [Finset.sum_eq_single a₁]
      · simp
      · intro x _ hxa; simp [blockShiftL1_apply, hxa]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro c _ hc
      exact Finset.sum_eq_zero fun x _ ↦ by
        have hcv : (c : ℕ) ≠ (r₁ : ℕ) + 1 := fun heq ↦ hc (Fin.ext (by simpa using heq))
        simp [blockShiftL1_apply, hcv]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · rw [Matrix.one_apply_ne (by intro h; exact h12 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)]
    exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun x _ ↦ by
      simp only [Matrix.conjTranspose_apply, blockShiftL1_apply]
      split_ifs with h1 h2
      · exact False.elim (h12 ⟨Fin.ext (by omega), h1.2.symm.trans h2.2⟩)
      all_goals simp

/-- `L_{2,j}ᴴ * L_{2,j} = I`. -/
@[simp]
theorem blockShiftL2_conjTranspose_mul_self (j q : ℕ) :
    (blockShiftL2 j q)ᴴ * blockShiftL2 j q = 1 := by
  ext ⟨r₁, a₁⟩ ⟨r₂, a₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h12 : r₁ = r₂ ∧ a₁ = a₂
  · obtain ⟨rfl, rfl⟩ := h12
    rw [Matrix.one_apply_eq, Finset.sum_eq_single r₁.castSucc]
    · rw [Finset.sum_eq_single a₁]
      · simp
      · intro x _ hxa; simp [blockShiftL2_apply, hxa]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro c _ hc
      exact Finset.sum_eq_zero fun x _ ↦ by
        have hcv : (c : ℕ) ≠ (r₁ : ℕ) := fun heq ↦ hc (Fin.ext (by simpa using heq))
        simp [blockShiftL2_apply, hcv]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · rw [Matrix.one_apply_ne (by intro h; exact h12 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)]
    exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun x _ ↦ by
      simp only [Matrix.conjTranspose_apply, blockShiftL2_apply]
      split_ifs with h1 h2
      · exact False.elim (h12 ⟨Fin.ext (by omega), h1.2.symm.trans h2.2⟩)
      all_goals simp

/-- `L_{1,j} * L_{2,j}ᴴ = T_j`. -/
@[simp]
theorem blockShiftL1_mul_conjTranspose_blockShiftL2 (j q : ℕ) :
    blockShiftL1 j q * (blockShiftL2 j q)ᴴ = blockShift j q := by
  ext ⟨r₁, a₁⟩ ⟨r₂, a₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h12 : (r₁ : ℕ) = (r₂ : ℕ) + 1 ∧ a₁ = a₂
  · obtain ⟨hr12, rfl⟩ := h12
    simp only [blockShift_apply, hr12, and_self, ↓reduceIte]
    have hr2lt : (r₂ : ℕ) < j := by omega
    let c₀ : Fin j := ⟨r₂, hr2lt⟩
    rw [Finset.sum_eq_single c₀]
    · rw [Finset.sum_eq_single a₁]
      · simp [c₀, hr12]
      · intro x _ hxa; simp [blockShiftL1_apply, Ne.symm hxa]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro c _ hc
      exact Finset.sum_eq_zero fun x _ ↦ by
        have hcv : (r₂ : ℕ) ≠ (c : ℕ) := fun heq ↦ hc (Fin.ext (by simpa [c₀] using heq.symm))
        simp [blockShiftL2_apply, hcv]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · simp only [blockShift_apply, h12, ↓reduceIte]
    exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun x _ ↦ by
      simp only [blockShiftL1_apply, blockShiftL2_apply, Matrix.conjTranspose_apply]
      split_ifs with h1 h2
      · exact False.elim (h12 ⟨by omega, h1.2.trans h2.2.symm⟩)
      all_goals simp

/-- `L_{2,j}ᴴ * L_{1,j} = T_{j-1}` for `j ≥ 1`. -/
@[simp]
theorem conjTranspose_blockShiftL2_mul_blockShiftL1 (j q : ℕ) :
    (blockShiftL2 (j + 1) q)ᴴ * blockShiftL1 (j + 1) q = blockShift j q := by
  ext ⟨r₁, a₁⟩ ⟨r₂, a₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h12 : (r₁ : ℕ) = (r₂ : ℕ) + 1 ∧ a₁ = a₂
  · obtain ⟨hr12, rfl⟩ := h12
    simp only [blockShift_apply, hr12, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single r₁.castSucc]
    · rw [Finset.sum_eq_single a₁]
      · simp [hr12]
      · intro x _ hxa; simp [blockShiftL2_apply, hxa]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro c _ hc
      exact Finset.sum_eq_zero fun x _ ↦ by
        have hcv : (c : ℕ) ≠ (r₁ : ℕ) := fun heq ↦ hc (Fin.ext (by simpa using heq))
        simp [blockShiftL2_apply, hcv]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · simp only [blockShift_apply, h12, ↓reduceIte]
    exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun x _ ↦ by
      simp only [Matrix.conjTranspose_apply, blockShiftL2_apply, blockShiftL1_apply]
      split_ifs with h1 h2
      · exact False.elim (h12 ⟨by omega, h1.2.symm.trans h2.2⟩)
      all_goals simp

/-- `L_{1,j}ᴴ * T_j = L_{2,j}ᴴ`. -/
@[simp]
theorem conjTranspose_blockShiftL1_mul_blockShift (j q : ℕ) :
    (blockShiftL1 j q)ᴴ * blockShift j q = (blockShiftL2 j q)ᴴ := by
  rw [← blockShiftL1_mul_conjTranspose_blockShiftL2, ← Matrix.mul_assoc,
    blockShiftL1_conjTranspose_mul_self, Matrix.one_mul]

/-- `T_j * L_{2,j} = L_{1,j}`. -/
@[simp]
theorem blockShift_mul_blockShiftL2 (j q : ℕ) :
    blockShift j q * blockShiftL2 j q = blockShiftL1 j q := by
  rw [← blockShiftL1_mul_conjTranspose_blockShiftL2, Matrix.mul_assoc,
    blockShiftL2_conjTranspose_mul_self, Matrix.mul_one]

/-- `L_{1,j}ᴴ * T_j * L_{2,j} = I`. -/
theorem conjTranspose_blockShiftL1_mul_blockShift_mul_blockShiftL2 (j q : ℕ) :
    (blockShiftL1 j q)ᴴ * blockShift j q * blockShiftL2 j q = 1 := by
  rw [conjTranspose_blockShiftL1_mul_blockShift, blockShiftL2_conjTranspose_mul_self]

/-- `L_{1,j}ᴴ * T_j * L_{1,j} = T_{j-1}`. -/
theorem conjTranspose_blockShiftL1_mul_blockShift_mul_blockShiftL1 (j q : ℕ) :
    (blockShiftL1 (j + 1) q)ᴴ * blockShift (j + 1) q * blockShiftL1 (j + 1) q = blockShift j q := by
  rw [conjTranspose_blockShiftL1_mul_blockShift, conjTranspose_blockShiftL2_mul_blockShiftL1]

/-- `L_{2,j}ᴴ * T_j * L_{2,j} = T_{j-1}`. -/
@[simp]
theorem conjTranspose_blockShiftL2_mul_blockShift_mul_blockShiftL2 (j q : ℕ) :
    (blockShiftL2 (j + 1) q)ᴴ * blockShift (j + 1) q * blockShiftL2 (j + 1) q = blockShift j q := by
  rw [Matrix.mul_assoc, blockShift_mul_blockShiftL2, conjTranspose_blockShiftL2_mul_blockShiftL1]

/-- `T_j * L_{1,j} = L_{1,j} * T_{j-1}`. -/
@[simp]
theorem blockShift_mul_blockShiftL1 (j q : ℕ) :
    blockShift (j + 1) q * blockShiftL1 (j + 1) q = blockShiftL1 (j + 1) q * blockShift j q := by
  rw [← blockShiftL1_mul_conjTranspose_blockShiftL2 (j + 1) q, Matrix.mul_assoc,
    conjTranspose_blockShiftL2_mul_blockShiftL1]

/-- `T_jᴴ * L_{2,j} = L_{2,j} * T_{j-1}ᴴ`. -/
@[simp]
theorem conjTranspose_blockShift_mul_blockShiftL2 (j q : ℕ) :
    (blockShift (j + 1) q)ᴴ * blockShiftL2 (j + 1) q =
      blockShiftL2 (j + 1) q * (blockShift j q)ᴴ := by
  calc
    (blockShift (j + 1) q)ᴴ * blockShiftL2 (j + 1) q
        = (blockShiftL1 (j + 1) q * (blockShiftL2 (j + 1) q)ᴴ)ᴴ * blockShiftL2 (j + 1) q := by
          rw [blockShiftL1_mul_conjTranspose_blockShiftL2]
    _ = blockShiftL2 (j + 1) q * ((blockShiftL1 (j + 1) q)ᴴ * blockShiftL2 (j + 1) q) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = blockShiftL2 (j + 1) q * (blockShift j q)ᴴ := by
          rw [← Matrix.conjTranspose_conjTranspose (blockShiftL2 (j + 1) q),
            ← Matrix.conjTranspose_mul, conjTranspose_blockShiftL2_mul_blockShiftL1]

/-- Exact entrywise power formula for `T_j^ℓ`. -/
theorem blockShift_pow_apply (j q ℓ : ℕ) (r c : Fin (j + 1)) (a b : Fin q) :
    (blockShift j q ^ ℓ) (r, a) (c, b) =
      if (r : ℕ) = (c : ℕ) + ℓ ∧ a = b then 1 else 0 := by
  induction ℓ generalizing r a with
  | zero =>
    simp [Matrix.one_apply, Prod.ext_iff, Fin.ext_iff]
  | succ ℓ ih =>
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hrc : (r : ℕ) = (c : ℕ) + (ℓ + 1) ∧ a = b
    · obtain ⟨hrc1, rfl⟩ := hrc
      simp only [hrc1, and_self, ↓reduceIte]
      have hm_lt : (c : ℕ) + ℓ < j + 1 := by omega
      let m : Fin (j + 1) := ⟨(c : ℕ) + ℓ, hm_lt⟩
      rw [Finset.sum_eq_single m]
      · rw [Finset.sum_eq_single a]
        · simp [m, ih, hrc1, Nat.add_assoc]
        · intro x _ hxa; simp [blockShift_apply, ih, Ne.symm hxa]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro k _ hk
        exact Finset.sum_eq_zero fun x _ ↦ by
          have hk' : (k : ℕ) ≠ (c : ℕ) + ℓ := fun heq ↦ hk (Fin.ext (by simpa [m] using heq))
          simp [ih, hk']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · simp only [hrc, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun x _ ↦ by
        rw [ih, blockShift_apply]
        split_ifs with h1 h2
        · exact False.elim (hrc ⟨by omega, h1.2.trans h2.2⟩)
        all_goals simp

/-- `T_j` is nilpotent of order `j + 1`: `T_j ^ ℓ = 0` for all `j + 1 ≤ ℓ`. -/
theorem blockShift_pow_eq_zero_of_le (j q ℓ : ℕ) (hℓ : j + 1 ≤ ℓ) :
    blockShift j q ^ ℓ = 0 := by
  ext ⟨r, a⟩ ⟨c, b⟩
  rw [blockShift_pow_apply, Matrix.zero_apply, ite_eq_right_iff]
  intro h
  exfalso
  omega

/-- `T_j ^ (j + 1) = 0`. -/
@[simp]
theorem blockShift_pow_succ_eq_zero (j q : ℕ) : blockShift j q ^ (j + 1) = 0 :=
  blockShift_pow_eq_zero_of_le j q (j + 1) le_rfl

/-- `L_{2,j} * v_{j-1} = v_j` and `(I - z T_j)` is invertible with polynomial inverse
`R_j(z) = ∑_{ℓ=0}^j z^ℓ T_j^ℓ`. -/
def blockShiftResolvent (j q : ℕ) (z : ℂ) :
    Matrix (Fin (j + 1) × Fin q) (Fin (j + 1) × Fin q) ℂ :=
  ∑ ℓ ∈ Finset.range (j + 1), z ^ ℓ • blockShift j q ^ ℓ

/-- Definitional expansion of `blockShiftResolvent`. -/
theorem blockShiftResolvent_def (j q : ℕ) (z : ℂ) :
    blockShiftResolvent j q z =
      ∑ ℓ ∈ Finset.range (j + 1), z ^ ℓ • blockShift j q ^ ℓ := rfl

/-- At `z = 0`, `R_j(0) = I`. -/
@[simp]
theorem blockShiftResolvent_zero (j q : ℕ) : blockShiftResolvent j q 0 = 1 := by
  rw [blockShiftResolvent_def, Finset.sum_range_succ']
  simp

/-- At `j = 0`, `R_0(z) = I`. -/
@[simp]
theorem blockShiftResolvent_zero_idx (q : ℕ) (z : ℂ) : blockShiftResolvent 0 q z = 1 := by
  simp [blockShiftResolvent_def]

private lemma telescoping_smul_pow_sub {R : Type*} [Ring R] (M : R) (c : R) (m : ℕ) :
    (∑ ℓ ∈ Finset.range m, c ^ ℓ * M ^ ℓ) -
      ∑ ℓ ∈ Finset.range m, c ^ (ℓ + 1) * M ^ (ℓ + 1) =
      1 - c ^ m * M ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    calc
      (∑ x ∈ Finset.range m, c ^ x * M ^ x + c ^ m * M ^ m) -
          (∑ x ∈ Finset.range m, c ^ (x + 1) * M ^ (x + 1) + c ^ (m + 1) * M ^ (m + 1))
          = ((∑ x ∈ Finset.range m, c ^ x * M ^ x) -
              ∑ x ∈ Finset.range m, c ^ (x + 1) * M ^ (x + 1)) +
            (c ^ m * M ^ m - c ^ (m + 1) * M ^ (m + 1)) := by abel
      _ = (1 - c ^ m * M ^ m) + (c ^ m * M ^ m - c ^ (m + 1) * M ^ (m + 1)) := by rw [ih]
      _ = 1 - c ^ (m + 1) * M ^ (m + 1) := by abel

/-- `(I - z T_j) * R_j(z) = I`. -/
@[simp]
theorem one_sub_smul_blockShift_mul_resolvent (j q : ℕ) (z : ℂ) :
    (1 - z • blockShift j q) * blockShiftResolvent j q z = 1 := by
  rw [blockShiftResolvent_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sum]
  have hsum :
      z • ∑ ℓ ∈ Finset.range (j + 1), blockShift j q * (z ^ ℓ • blockShift j q ^ ℓ) =
        ∑ ℓ ∈ Finset.range (j + 1), z ^ (ℓ + 1) • blockShift j q ^ (ℓ + 1) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Matrix.mul_smul, smul_smul, pow_succ', mul_comm z (z ^ ℓ), ← pow_succ']
  rw [hsum]
  have htele := telescoping_smul_pow_sub (blockShift j q) (algebraMap ℂ _ z) (j + 1)
  have htele' :
      (∑ ℓ ∈ Finset.range (j + 1), z ^ ℓ • blockShift j q ^ ℓ) -
        ∑ ℓ ∈ Finset.range (j + 1), z ^ (ℓ + 1) • blockShift j q ^ (ℓ + 1) =
        1 - z ^ (j + 1) • blockShift j q ^ (j + 1) := by
    simpa [Algebra.smul_def, map_pow] using htele
  rw [htele', blockShift_pow_succ_eq_zero, smul_zero, sub_zero]

/-- `R_j(z) * (I - z T_j) = I`. -/
@[simp]
theorem blockShiftResolvent_mul_one_sub_smul (j q : ℕ) (z : ℂ) :
    blockShiftResolvent j q z * (1 - z • blockShift j q) = 1 := by
  have hcomm : Commute (blockShiftResolvent j q z) (1 - z • blockShift j q) := by
    rw [blockShiftResolvent_def]
    refine Commute.sum_left _ _ _ fun ℓ _ ↦ ?_
    refine Commute.smul_left (Commute.sub_right (Commute.one_right _) ?_) _
    exact (Commute.refl (blockShift j q)).pow_left ℓ |>.smul_right z
  rw [hcomm.eq, one_sub_smul_blockShift_mul_resolvent]

/-- `I - z T_j` is invertible, with inverse `R_j(z)`. -/
theorem isUnit_one_sub_smul_blockShift (j q : ℕ) (z : ℂ) :
    IsUnit (1 - z • blockShift j q) :=
  ⟨⟨1 - z • blockShift j q, blockShiftResolvent j q z,
    one_sub_smul_blockShift_mul_resolvent j q z,
    blockShiftResolvent_mul_one_sub_smul j q z⟩, rfl⟩

/-- `R_j(z)` is invertible, with inverse `I - z T_j`. -/
theorem isUnit_blockShiftResolvent (j q : ℕ) (z : ℂ) :
    IsUnit (blockShiftResolvent j q z) :=
  ⟨⟨blockShiftResolvent j q z, 1 - z • blockShift j q,
    blockShiftResolvent_mul_one_sub_smul j q z,
    one_sub_smul_blockShift_mul_resolvent j q z⟩, rfl⟩

/-- Explicit formula `(I - z T_j)⁻¹ = R_j(z)`. -/
@[simp]
theorem inv_one_sub_smul_blockShift (j q : ℕ) (z : ℂ) :
    (1 - z • blockShift j q)⁻¹ = blockShiftResolvent j q z := by
  apply Matrix.inv_eq_right_inv
  exact one_sub_smul_blockShift_mul_resolvent j q z

/-- Explicit formula `R_j(z)⁻¹ = I - z T_j`. -/
@[simp]
theorem inv_blockShiftResolvent (j q : ℕ) (z : ℂ) :
    (blockShiftResolvent j q z)⁻¹ = 1 - z • blockShift j q := by
  apply Matrix.inv_eq_left_inv
  exact one_sub_smul_blockShift_mul_resolvent j q z

/-- Adjoint formula `R_j(\bar z)ᴴ = ∑_{ℓ=0}^j z^ℓ (T_jᴴ)^ℓ`. -/
theorem conjTranspose_blockShiftResolvent_conj (j q : ℕ) (z : ℂ) :
    (blockShiftResolvent j q (star z))ᴴ =
      ∑ ℓ ∈ Finset.range (j + 1), z ^ ℓ • ((blockShift j q)ᴴ) ^ ℓ := by
  simp only [blockShiftResolvent_def, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_pow, star_pow, star_star]

/-- `(I - z T_jᴴ) * R_j(\bar z)ᴴ = I`. -/
@[simp]
theorem one_sub_smul_conjTranspose_blockShift_mul_resolvent (j q : ℕ) (z : ℂ) :
    (1 - z • (blockShift j q)ᴴ) * (blockShiftResolvent j q ((starRingEnd ℂ) z))ᴴ = 1 := by
  have h := congrArg Matrix.conjTranspose (blockShiftResolvent_mul_one_sub_smul j q (star z))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, star_star] at h
  simpa [RCLike.star_def] using h

/-- `R_j(\bar z)ᴴ * (I - z T_jᴴ) = I`. -/
@[simp]
theorem conjTranspose_blockShiftResolvent_mul_one_sub_smul (j q : ℕ) (z : ℂ) :
    (blockShiftResolvent j q ((starRingEnd ℂ) z))ᴴ * (1 - z • (blockShift j q)ᴴ) = 1 := by
  have h := congrArg Matrix.conjTranspose (one_sub_smul_blockShift_mul_resolvent j q (star z))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, star_star] at h
  simpa [RCLike.star_def] using h

/-- `R_j(z) * T_j = T_j * R_j(z)`. -/
theorem blockShiftResolvent_mul_blockShift (j q : ℕ) (z : ℂ) :
    blockShiftResolvent j q z * blockShift j q = blockShift j q * blockShiftResolvent j q z := by
  simp only [blockShiftResolvent_def, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, ← pow_succ, ← pow_succ']

/-- `R_j(\bar z)ᴴ * T_jᴴ = T_jᴴ * R_j(\bar z)ᴴ`. -/
theorem conjTranspose_blockShiftResolvent_mul_conjTranspose_blockShift (j q : ℕ) (z : ℂ) :
    (blockShiftResolvent j q (star z))ᴴ * (blockShift j q)ᴴ =
      (blockShift j q)ᴴ * (blockShiftResolvent j q (star z))ᴴ := by
  have h := congrArg Matrix.conjTranspose (blockShiftResolvent_mul_blockShift j q (star z))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at h
  exact h.symm

/-- Resolvent identity `R_j(z) - R_j(w) = (z - w) • R_j(z) * T_j * R_j(w)`. -/
theorem blockShiftResolvent_sub_blockShiftResolvent (j q : ℕ) (z w : ℂ) :
    blockShiftResolvent j q z - blockShiftResolvent j q w =
      (z - w) • (blockShiftResolvent j q z * blockShift j q * blockShiftResolvent j q w) := by
  have h1 : (1 - w • blockShift j q) - (1 - z • blockShift j q) = (z - w) • blockShift j q := by
    rw [sub_sub_sub_cancel_left, ← sub_smul]
  have hL :
      blockShiftResolvent j q z * (1 - w • blockShift j q) * blockShiftResolvent j q w =
        blockShiftResolvent j q z := by
    rw [Matrix.mul_assoc, one_sub_smul_blockShift_mul_resolvent, Matrix.mul_one]
  have hR :
      blockShiftResolvent j q z * (1 - z • blockShift j q) * blockShiftResolvent j q w =
        blockShiftResolvent j q w := by
    rw [blockShiftResolvent_mul_one_sub_smul, Matrix.one_mul]
  calc
    blockShiftResolvent j q z - blockShiftResolvent j q w
        = blockShiftResolvent j q z * ((1 - w • blockShift j q) - (1 - z • blockShift j q)) *
            blockShiftResolvent j q w := by
          rw [Matrix.mul_sub, Matrix.sub_mul, hL, hR]
    _ = blockShiftResolvent j q z * ((z - w) • blockShift j q) * blockShiftResolvent j q w := by
          rw [h1]
    _ = (z - w) • (blockShiftResolvent j q z * blockShift j q * blockShiftResolvent j q w) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Adjoint resolvent identity
`R_j(\bar z)ᴴ - R_j(\bar w)ᴴ = (z - w) • R_j(\bar z)ᴴ * T_jᴴ * R_j(\bar w)ᴴ`. -/
theorem conjTranspose_blockShiftResolvent_sub (j q : ℕ) (z w : ℂ) :
    (blockShiftResolvent j q (star z))ᴴ - (blockShiftResolvent j q (star w))ᴴ =
      (z - w) • ((blockShiftResolvent j q (star z))ᴴ * (blockShift j q)ᴴ *
        (blockShiftResolvent j q (star w))ᴴ) := by
  have h := congrArg Matrix.conjTranspose
    (blockShiftResolvent_sub_blockShiftResolvent j q (star w) (star z))
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, star_sub, star_star, star_star] at h
  have hneg :
      (blockShiftResolvent j q (star z))ᴴ - (blockShiftResolvent j q (star w))ᴴ =
        -((blockShiftResolvent j q (star w))ᴴ - (blockShiftResolvent j q (star z))ᴴ) := by abel
  rw [hneg, h, ← neg_smul, neg_sub, Matrix.mul_assoc]

/-- `R_j(z) * v_j` evaluated at block `(r, a), b`. -/
theorem blockShiftResolvent_mul_blockUnitVec_apply (j q : ℕ) (z : ℂ)
    (r : Fin (j + 1)) (a b : Fin q) :
    (blockShiftResolvent j q z * blockUnitVec j q) (r, a) b =
      if a = b then z ^ (r : ℕ) else 0 := by
  rw [blockShiftResolvent_def, Matrix.sum_mul]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fintype.sum_prod_type]
  have hterm : ∀ ℓ ∈ Finset.range (j + 1),
      ∑ x : Fin (j + 1), ∑ y : Fin q,
        z ^ ℓ * (blockShift j q ^ ℓ) (r, a) (x, y) * blockUnitVec j q (x, y) b =
      if (r : ℕ) = ℓ ∧ a = b then z ^ ℓ else 0 := by
    intro ℓ _
    by_cases hrl : (r : ℕ) = ℓ ∧ a = b
    · obtain ⟨hrl1, rfl⟩ := hrl
      simp only [hrl1, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (0 : Fin (j + 1))]
      · rw [Finset.sum_eq_single a]
        · simp [blockShift_pow_apply, hrl1]
        · intro y _ hya; simp [blockUnitVec_apply, hya]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro x _ hx
        exact Finset.sum_eq_zero fun y _ ↦ by
          have hx0 : (x : ℕ) ≠ 0 := fun heq ↦ hx (Fin.ext (by simpa using heq))
          simp [hx0]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · simp only [hrl, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
        rw [blockShift_pow_apply, blockUnitVec_apply]
        split_ifs with h1 h2
        · exact False.elim (hrl ⟨by omega, h1.2.trans h2.2⟩)
        all_goals simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hab : a = b
  · simp only [hab, and_true, ↓reduceIte]
    rw [Finset.sum_eq_single (r : ℕ)]
    · simp
    · intro k _ hkr; simp [hkr.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr r.isLt))
  · simp [hab]

/-- `v_jᴴ * R_j(z) = v_jᴴ`. -/
@[simp]
theorem conjTranspose_blockUnitVec_mul_blockShiftResolvent (j q : ℕ) (z : ℂ) :
    (blockUnitVec j q)ᴴ * blockShiftResolvent j q z = (blockUnitVec j q)ᴴ := by
  have h : (blockShiftResolvent j q (star (star z)))ᴴ * blockUnitVec j q = blockUnitVec j q := by
    rw [conjTranspose_blockShiftResolvent_conj, Matrix.sum_mul, Finset.sum_range_succ']
    simp only [pow_zero, one_smul, Matrix.one_mul]
    have hzero :
        ∑ x ∈ Finset.range j,
          (star z) ^ (x + 1) • ((blockShift j q)ᴴ) ^ (x + 1) * blockUnitVec j q = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      rw [Matrix.smul_mul, pow_succ ((blockShift j q)ᴴ) ℓ, Matrix.mul_assoc,
        conjTranspose_blockShift_mul_blockUnitVec, Matrix.mul_zero, smul_zero]
    rw [hzero, zero_add]
  have h' := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, star_star] at h'
  exact h'

/-- `R_j(z)ᴴ * v_j = v_j`. -/
@[simp]
theorem conjTranspose_blockShiftResolvent_mul_blockUnitVec (j q : ℕ) (z : ℂ) :
    (blockShiftResolvent j q z)ᴴ * blockUnitVec j q = blockUnitVec j q := by
  have h := congrArg Matrix.conjTranspose (conjTranspose_blockUnitVec_mul_blockShiftResolvent j q z)
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h

/-- `R_j(z) * L_{1,j} = L_{1,j} * R_{j-1}(z)`. -/
@[simp]
theorem blockShiftResolvent_mul_blockShiftL1 (j q : ℕ) (z : ℂ) :
    blockShiftResolvent (j + 1) q z * blockShiftL1 (j + 1) q =
      blockShiftL1 (j + 1) q * blockShiftResolvent j q z := by
  have h1 :
      (1 - z • blockShift (j + 1) q) * blockShiftL1 (j + 1) q =
        blockShiftL1 (j + 1) q * (1 - z • blockShift j q) := by
    simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      blockShift_mul_blockShiftL1]
  calc
    blockShiftResolvent (j + 1) q z * blockShiftL1 (j + 1) q
        = blockShiftResolvent (j + 1) q z *
            (blockShiftL1 (j + 1) q * ((1 - z • blockShift j q) * blockShiftResolvent j q z)) := by
          rw [one_sub_smul_blockShift_mul_resolvent, Matrix.mul_one]
    _ = (blockShiftResolvent (j + 1) q z *
            ((1 - z • blockShift (j + 1) q) * blockShiftL1 (j + 1) q)) *
          blockShiftResolvent j q z := by
          rw [h1, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = blockShiftL1 (j + 1) q * blockShiftResolvent j q z := by
          rw [← Matrix.mul_assoc (blockShiftResolvent (j + 1) q z),
            blockShiftResolvent_mul_one_sub_smul, Matrix.one_mul]

/-- `L_{1,j}ᴴ * R_j(\bar z)ᴴ = R_{j-1}(\bar z)ᴴ * L_{1,j}ᴴ`. -/
@[simp]
theorem conjTranspose_blockShiftL1_mul_conjTranspose_blockShiftResolvent (j q : ℕ) (z : ℂ) :
    (blockShiftL1 (j + 1) q)ᴴ * (blockShiftResolvent (j + 1) q z)ᴴ =
      (blockShiftResolvent j q z)ᴴ * (blockShiftL1 (j + 1) q)ᴴ := by
  have h := congrArg Matrix.conjTranspose (blockShiftResolvent_mul_blockShiftL1 j q z)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at h
  exact h

/-- `R_j(z)ᴴ * L_{2,j} = L_{2,j} * R_{j-1}(z)ᴴ`. -/
@[simp]
theorem conjTranspose_blockShiftResolvent_mul_blockShiftL2 (j q : ℕ) (z : ℂ) :
    (blockShiftResolvent (j + 1) q z)ᴴ * blockShiftL2 (j + 1) q =
      blockShiftL2 (j + 1) q * (blockShiftResolvent j q z)ᴴ := by
  have h1 : (1 - star z • (blockShift (j + 1) q)ᴴ) * blockShiftL2 (j + 1) q =
      blockShiftL2 (j + 1) q * (1 - star z • (blockShift j q)ᴴ) := by
    simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
  have hR : (1 - star z • (blockShift j q)ᴴ) * (blockShiftResolvent j q z)ᴴ = 1 := by
    simpa using one_sub_smul_conjTranspose_blockShift_mul_resolvent j q (star z)
  have hL :
      (blockShiftResolvent (j + 1) q z)ᴴ * (1 - star z • (blockShift (j + 1) q)ᴴ) = 1 := by
    simpa using conjTranspose_blockShiftResolvent_mul_one_sub_smul (j + 1) q (star z)
  calc
    (blockShiftResolvent (j + 1) q z)ᴴ * blockShiftL2 (j + 1) q
        = (blockShiftResolvent (j + 1) q z)ᴴ *
            (blockShiftL2 (j + 1) q * ((1 - star z • (blockShift j q)ᴴ) *
              (blockShiftResolvent j q z)ᴴ)) := by
          rw [hR, Matrix.mul_one]
    _ = ((blockShiftResolvent (j + 1) q z)ᴴ *
            ((1 - star z • (blockShift (j + 1) q)ᴴ) * blockShiftL2 (j + 1) q)) *
          (blockShiftResolvent j q z)ᴴ := by
          rw [h1, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = blockShiftL2 (j + 1) q * (blockShiftResolvent j q z)ᴴ := by
          rw [← Matrix.mul_assoc (blockShiftResolvent (j + 1) q z)ᴴ, hL, Matrix.one_mul]

/-- `L_{2,j}ᴴ * R_j(z) = R_{j-1}(z) * L_{2,j}ᴴ`. -/
@[simp]
theorem conjTranspose_blockShiftL2_mul_blockShiftResolvent (j q : ℕ) (z : ℂ) :
    (blockShiftL2 (j + 1) q)ᴴ * blockShiftResolvent (j + 1) q z =
      blockShiftResolvent j q z * (blockShiftL2 (j + 1) q)ᴴ := by
  have h := congrArg Matrix.conjTranspose (conjTranspose_blockShiftResolvent_mul_blockShiftL2 j q z)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose] at h
  exact h

end BlockShift

section Block2x2

/-- Indefinite signature matrix `J_q = [[0, -i I_q], [i I_q, 0]]`. -/
def sympJ (q : ℕ) : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  Matrix.fromBlocks 0 (-Complex.I • 1) (Complex.I • 1) 0

/-- Definitional expansion of `sympJ`. -/
theorem sympJ_def (q : ℕ) :
    sympJ q = Matrix.fromBlocks 0 (-Complex.I • 1) (Complex.I • 1) 0 := rfl

/-- `J_qᴴ = J_q`. -/
@[simp]
theorem conjTranspose_sympJ (q : ℕ) : (sympJ q)ᴴ = sympJ q := by
  rw [sympJ_def, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Complex.star_def, map_neg, Complex.conj_I, neg_neg]

/-- `J_q * J_q = I`. -/
@[simp]
theorem sympJ_mul_self (q : ℕ) : sympJ q * sympJ q = 1 := by
  rw [sympJ_def, Matrix.fromBlocks_multiply]
  simp [Complex.I_mul_I, Matrix.fromBlocks_one, smul_smul]

/-- Block exchange matrix `\mathfrak J_q = [[0, I_q], [I_q, 0]]`. -/
def flipJ (q : ℕ) : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  Matrix.fromBlocks 0 1 1 0

/-- Definitional expansion of `flipJ`. -/
theorem flipJ_def (q : ℕ) :
    flipJ q = Matrix.fromBlocks 0 1 1 0 := rfl

/-- `\mathfrak J_qᴴ = \mathfrak J_q`. -/
@[simp]
theorem conjTranspose_flipJ (q : ℕ) : (flipJ q)ᴴ = flipJ q := by
  rw [flipJ_def, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_one]

/-- `\mathfrak J_q * \mathfrak J_q = I`. -/
@[simp]
theorem flipJ_mul_self (q : ℕ) : flipJ q * flipJ q = 1 := by
  rw [flipJ_def, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

/-- Conjugation by `\mathfrak J_q` swaps diagonal and off-diagonal blocks of a `2 × 2` block
matrix. -/
theorem flipJ_mul_fromBlocks_mul_flipJ {q : ℕ} (A B C D : Matrix (Fin q) (Fin q) ℂ) :
    flipJ q * Matrix.fromBlocks A B C D * flipJ q = Matrix.fromBlocks D C B A := by
  rw [flipJ_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

end Block2x2

end Papers.arxiv_2210_00374
