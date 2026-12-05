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

public import Papers.arxiv_2210_00374.BlockHankel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Moment Vectors and Section 3 Coupling Identities

Moment block vectors `u_j`, `u_{r,j}`, `\widehat u_{2,j}`, `u_{2,j}(z)` and Section 3
Hankel-shift coupling identities for `arXiv:2210.00374` (Section 2.2 and Section 3).

## Main declarations

- `Papers.arxiv_2210_00374.uVec` (`u_j`, )
- `Papers.arxiv_2210_00374.uVec1`, `uVec2Hat`, `uVec2`, `uVec3`, `uVec4`, `uVecR`
  (`u_{1,j}`, `\widehat u_{2,j}`, `u_{2,j}(z)`, `u_{3,j}`, `u_{4,j}`, `u_{r,j}`)
- Section 2.2 vector identities (`eqV11`, `uuu001A`, and corrected L818)
- Section 3 identities (`eq:HH`, `eq83a`, `eq78`, `rem3.1`: `eq833`–`eqV77`, `remA2`:
  `eqV67`–`eqV7`)

## Source correspondence

- `TWO-submitted-2022-10-01.tex`:
  - Section 2.2 (lines 788–857): –
  - Section 3 (lines 1134–1303): –

## Formalization Notes

- On line 818, the printed identity `H_{r,n} - T_n \widetilde H_{r,n} = v_n u_{r,n+1}^* L_{2n}`
  has mismatched dimensions and `L_{2n}` in place of `-L_{1,n+1}`; the exact identity is
  `H_{r,j} - T_j \widetilde H_{r,j} = -(v_j u_{r,j+1}ᴴ L_{1,j+1})`
  (`hankelMat_sub_blockShift_mul_shiftedHankelMat`).
- In  (line 853), `(a + b) u_j - ab T_n u_j + L_{1,j+1}^* u_{j+1}` has index
  typo `T_n` for `T_j` and sign typo `+ L_{1,j+1}^* u_{j+1}` for `- L_{1,j+1}^* u_{j+1}`
  (`uVec2Hat_eq_sum_uVec`).
- In line 1244/1247 ( proof prose), `T_j` is written without `*` on the right of
  `H_{4,j}`, while the displayed equation  (line 1238) uses `I - b T_j^*`
  correctly (`blockShift_mul_hankelMat_two`).
- In line 1285 (remark prose), `-u_j v_j^* - a u_{1,j} v_j^* = u_{4,j} v_j^*` has a sign typo
  on `-u_j` (`+u_j v_j^* - a u_{1,j} v_j^* = u_{4,j} v_j^*`).
- Line 1298 prose writes `\widetilde H_{1,j} L_{1,j}^* = L_{2,j+1}^* H_{1,j+1} - u_j v_{j+1}^*`
  instead of `\widetilde H_{1,j} L_{1,j+1}^* = L_{2,j+1}^* H_{1,j+1} + u_j v_{j+1}^*`.
-/

@[expose] public section

open Complex Matrix
open scoped ComplexConjugate ComplexOrder

namespace Papers.arxiv_2210_00374

section MomentVectors

variable {q : ℕ}

/-- Negative moment column vector `u_j = -[s_0; ...; s_j]`. -/
def uVec (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    Matrix (Fin (j + 1) × Fin q) (Fin q) ℂ :=
  Matrix.of fun ⟨r, a⟩ b ↦ -(s (r : ℕ) a b)

/-- Definitional expansion of `uVec`. -/
theorem uVec_def (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVec s j = Matrix.of fun ⟨r, a⟩ b ↦ -(s (r : ℕ) a b) := rfl

/-- Entrywise evaluation of `uVec`. -/
@[simp, grind =]
theorem uVec_apply (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (r : Fin (j + 1)) (a b : Fin q) :
    uVec s j (r, a) b = -(s (r : ℕ) a b) := rfl

/-- At `j = 0`, `uVec s 0` evaluates to `-s 0`. -/
theorem uVec_zero_apply (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : Fin 1) (a b : Fin q) :
    uVec s 0 (r, a) b = -(s 0 a b) := by fin_cases r; simp

private lemma blockShift_mul_apply {nCols : Type*} {j : ℕ}
    (X : Matrix (Fin (j + 1) × Fin q) nCols ℂ) (r : Fin (j + 1)) (a : Fin q) (b : nCols) :
    (blockShift j q * X) (r, a) b =
      if h : (r : ℕ) = 0 then 0 else X (⟨(r : ℕ) - 1, by omega⟩, a) b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hr : (r : ℕ) = 0
  · simp only [hr, ↓reduceDIte]
    exact Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun x _ ↦ by
      have hrc : (r : ℕ) ≠ (c : ℕ) + 1 := by omega
      simp [blockShift_apply, hrc]
  · simp only [hr, ↓reduceDIte]
    let c₀ : Fin (j + 1) := ⟨(r : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem c₀ (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
      · have hrc : (r : ℕ) = (c₀ : ℕ) + 1 := by simp [c₀]; omega
        simp [blockShift_apply, hrc]
      · intro x _ hxa; simp [blockShift_apply, hxa.symm]
    · intro c _ hc
      exact Finset.sum_eq_zero fun x _ ↦ by
        have hrc : (r : ℕ) ≠ (c : ℕ) + 1 := fun heq ↦ hc (Fin.ext (by simp [c₀]; omega))
        simp [blockShift_apply, hrc]

private lemma conjTranspose_blockShiftL1_mul_col_apply {nCols : Type*} {j : ℕ}
    (X : Matrix (Fin (j + 2) × Fin q) nCols ℂ) (r : Fin (j + 1)) (a : Fin q) (b : nCols) :
    ((blockShiftL1 (j + 1) q)ᴴ * X) (r, a) b = X (r.succ, a) b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem r.succ (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · simp [blockShiftL1_apply]
    · intro x _ hxa; simp [blockShiftL1_apply, hxa]
  · intro c _ hc
    exact Finset.sum_eq_zero fun x _ ↦ by
      have hcr : (c : ℕ) ≠ (r : ℕ) + 1 := fun heq ↦ hc (Fin.ext (by simpa using heq))
      simp [blockShiftL1_apply, hcr]

private lemma conjTranspose_blockShiftL2_mul_col_apply {nCols : Type*} {j : ℕ}
    (X : Matrix (Fin (j + 2) × Fin q) nCols ℂ) (r : Fin (j + 1)) (a : Fin q) (b : nCols) :
    ((blockShiftL2 (j + 1) q)ᴴ * X) (r, a) b = X (r.castSucc, a) b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem r.castSucc (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · simp [blockShiftL2_apply]
    · intro x _ hxa; simp [blockShiftL2_apply, hxa]
  · intro c _ hc
    exact Finset.sum_eq_zero fun x _ ↦ by
      have hcr : (c : ℕ) ≠ (r : ℕ) := fun heq ↦ hc (Fin.ext (by simpa using heq))
      simp [blockShiftL2_apply, hcr]

/-- Truncating the last block of `u_{j+1}` yields `u_j`: `L_{2,j+1}ᴴ * u_{j+1} = u_j`. -/
@[simp]
theorem conjTranspose_blockShiftL2_mul_uVec (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    (blockShiftL2 (j + 1) q)ᴴ * uVec s (j + 1) = uVec s j := by
  ext ⟨r, a⟩ b; rw [conjTranspose_blockShiftL2_mul_col_apply]; simp

/-- Deleting the top block of `u_{j+1}` shifts the moments by one:
`(L_{1,j+1}ᴴ * u_{j+1}) (r, a) b = -(s (r + 1) a b)`. -/
@[simp]
theorem conjTranspose_blockShiftL1_mul_uVec_apply (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (j : ℕ) (r : Fin (j + 1)) (a b : Fin q) :
    ((blockShiftL1 (j + 1) q)ᴴ * uVec s (j + 1)) (r, a) b = -(s ((r : ℕ) + 1) a b) := by
  rw [conjTranspose_blockShiftL1_mul_col_apply]; simp

/-- First-kind shifted moment vector `u_{1,j} = T_j u_j`. -/
def uVec1 (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    Matrix (Fin (j + 1) × Fin q) (Fin q) ℂ :=
  blockShift j q * uVec s j

/-- Definitional expansion of `uVec1`. -/
theorem uVec1_def (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVec1 s j = blockShift j q * uVec s j := rfl

/-- Entrywise evaluation of `uVec1`. -/
theorem uVec1_apply (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (r : Fin (j + 1)) (a b : Fin q) :
    uVec1 s j (r, a) b = if (r : ℕ) = 0 then 0 else -(s ((r : ℕ) - 1) a b) := by
  rw [uVec1_def, blockShift_mul_apply]
  split_ifs with hr <;> simp [uVec_apply]

/-- At `j = 0`, `u_{1,0} = 0`. -/
@[simp]
theorem uVec1_zero (s : ℕ → Matrix (Fin q) (Fin q) ℂ) : uVec1 s 0 = 0 := by
  rw [uVec1_def, blockShift_zero, Matrix.zero_mul]

/-- The top block of `u_{1,j}` vanishes. -/
@[simp]
theorem uVec1_apply_zero (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (a b : Fin q) :
    uVec1 s j (0, a) b = 0 := by simp [uVec1_apply]

/-- Shifted block entries of `u_{1,j+1}`: `u_{1,j+1} (r.succ, a) b = -(s r a b)`. -/
@[simp]
theorem uVec1_apply_succ (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ)
    (r : Fin (j + 1)) (a b : Fin q) :
    uVec1 s (j + 1) (r.succ, a) b = -(s (r : ℕ) a b) := by simp [uVec1_apply]

/-- `u_{1,j+1} = L_{1,j+1} u_j`. -/
theorem uVec1_eq_blockShiftL1_mul (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVec1 s (j + 1) = blockShiftL1 (j + 1) q * uVec s j := by
  ext ⟨r, a⟩ b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨c₀, rfl⟩
  · rw [uVec1_apply_zero]; symm
    exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by simp [blockShiftL1_apply]
  · rw [uVec1_apply_succ, Finset.sum_eq_single_of_mem c₀ (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
      · simp [blockShiftL1_apply, uVec_apply]
      · intro x _ hxa; simp [blockShiftL1_apply, hxa.symm]
    · intro c _ hc
      exact Finset.sum_eq_zero fun x _ ↦ by
        have hce : (c₀ : ℕ) ≠ (c : ℕ) := fun heq ↦ hc (Fin.ext heq.symm)
        simp [blockShiftL1_apply, hce]

/-- `u_j = L_{1,j+1}ᴴ u_{1,j+1}`. -/
theorem uVec_eq_conjTranspose_blockShiftL1_mul (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVec s j = (blockShiftL1 (j + 1) q)ᴴ * uVec1 s (j + 1) := by
  rw [uVec1_eq_blockShiftL1_mul, ← Matrix.mul_assoc, blockShiftL1_conjTranspose_mul_self,
    Matrix.one_mul]

/-- Third-kind shifted moment vector `u_{3,j} = -(I - b T_j) u_j`. -/
def uVec3 (b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    Matrix (Fin (j + 1) × Fin q) (Fin q) ℂ :=
  -((1 - (b : ℂ) • blockShift j q) * uVec s j)

/-- Definitional expansion of `uVec3`. -/
theorem uVec3_def (b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVec3 b s j = -((1 - (b : ℂ) • blockShift j q) * uVec s j) := rfl

/-- Decomposition `u_{3,j} = -u_j + b u_{1,j}`. -/
theorem uVec3_eq_neg_uVec_add_smul_uVec1 (b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVec3 b s j = -uVec s j + (b : ℂ) • uVec1 s j := by
  rw [uVec3_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, uVec1_def]
  abel

/-- Entrywise evaluation of `uVec3`. -/
theorem uVec3_apply (b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ)
    (r : Fin (j + 1)) (i k : Fin q) :
    uVec3 b s j (r, i) k =
      if (r : ℕ) = 0 then s 0 i k
      else s (r : ℕ) i k - (b : ℂ) * s ((r : ℕ) - 1) i k := by
  rw [uVec3_eq_neg_uVec_add_smul_uVec1, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul, uVec_apply, uVec1_apply]
  split_ifs with hr
  · simp [hr]
  · ring

/-- Top block of `u_{3,j}` equals `s_0`. -/
@[simp]
theorem uVec3_apply_zero (b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (i k : Fin q) :
    uVec3 b s j (0, i) k = s 0 i k := by
  simp [uVec3_apply]

/-- Trailing blocks of `u_{3,j+1}` equal `-s_r^{(3)}`. -/
theorem uVec3_apply_succ (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ)
    (r : Fin (j + 1)) (i k : Fin q) :
    uVec3 b s (j + 1) (r.succ, i) k = -(momentSeq a b s .three (r : ℕ) i k) := by
  simp [uVec3_apply, momentSeq_three]

/-- Fourth-kind shifted moment vector `u_{4,j} = (I - a T_j) u_j`. -/
def uVec4 (a : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    Matrix (Fin (j + 1) × Fin q) (Fin q) ℂ :=
  (1 - (a : ℂ) • blockShift j q) * uVec s j

/-- Definitional expansion of `uVec4`. -/
theorem uVec4_def (a : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVec4 a s j = (1 - (a : ℂ) • blockShift j q) * uVec s j := rfl

/-- Decomposition `u_{4,j} = u_j - a u_{1,j}`. -/
theorem uVec4_eq_uVec_sub_smul_uVec1 (a : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVec4 a s j = uVec s j - (a : ℂ) • uVec1 s j := by
  rw [uVec4_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, uVec1_def]

/-- Entrywise evaluation of `uVec4`. -/
theorem uVec4_apply (a : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ)
    (r : Fin (j + 1)) (i k : Fin q) :
    uVec4 a s j (r, i) k =
      if (r : ℕ) = 0 then -(s 0 i k)
      else -(s (r : ℕ) i k) + (a : ℂ) * s ((r : ℕ) - 1) i k := by
  rw [uVec4_eq_uVec_sub_smul_uVec1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    uVec_apply, uVec1_apply]
  split_ifs with hr
  · simp [hr]
  · ring

/-- Top block of `u_{4,j}` equals `-s_0`. -/
@[simp]
theorem uVec4_apply_zero (a : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (i k : Fin q) :
    uVec4 a s j (0, i) k = -(s 0 i k) := by simp [uVec4_apply]

/-- Trailing blocks of `u_{4,j+1}` equal `-s_r^{(4)}`. -/
theorem uVec4_apply_succ (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ)
    (r : Fin (j + 1)) (i k : Fin q) :
    uVec4 a s (j + 1) (r.succ, i) k = -(momentSeq a b s .four (r : ℕ) i k) := by
  simp [uVec4_apply, momentSeq_four]

/-- Second-kind base vector `\widehat u_{2,j} = -L_{1,j+1}^* (I - b T_{j+1})(I - a T_{j+1})
u_{j+1}`. -/
def uVec2Hat (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    Matrix (Fin (j + 1) × Fin q) (Fin q) ℂ :=
  -((blockShiftL1 (j + 1) q)ᴴ * (1 - (b : ℂ) • blockShift (j + 1) q) *
    (1 - (a : ℂ) • blockShift (j + 1) q) * uVec s (j + 1))

/-- Definitional expansion of `uVec2Hat`. -/
theorem uVec2Hat_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVec2Hat a b s j =
      -((blockShiftL1 (j + 1) q)ᴴ * (1 - (b : ℂ) • blockShift (j + 1) q) *
        (1 - (a : ℂ) • blockShift (j + 1) q) * uVec s (j + 1)) := rfl

/-- Vector expansion  (with `T_j` and corrected `- L_{1,j+1}ᴴ u_{j+1}`):
`\widehat u_{2,j} = (a + b) u_j - ab T_j u_j - L_{1,j+1}ᴴ u_{j+1}`. -/
theorem uVec2Hat_eq_sum_uVec (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVec2Hat a b s j =
      ((a + b : ℝ) : ℂ) • uVec s j -
        ((a * b : ℝ) : ℂ) • (blockShift j q * uVec s j) -
        (blockShiftL1 (j + 1) q)ᴴ * uVec s (j + 1) := by
  let L1 := blockShiftL1 (j + 1) q
  let L2 := blockShiftL2 (j + 1) q
  let T1 := blockShift (j + 1) q
  have hL1T : L1ᴴ * T1 = L2ᴴ := conjTranspose_blockShiftL1_mul_blockShift (j + 1) q
  have hL2T : L2ᴴ * T1 = blockShift j q * L2ᴴ := by
    change L2ᴴ * blockShift (j + 1) q = _
    rw [← blockShiftL1_mul_conjTranspose_blockShiftL2 (j + 1) q, ← Matrix.mul_assoc,
      conjTranspose_blockShiftL2_mul_blockShiftL1]
  have h1 : L1ᴴ * (1 - (b : ℂ) • T1) * (1 - (a : ℂ) • T1) =
      L1ᴴ - (b : ℂ) • L2ᴴ - (a : ℂ) • L2ᴴ + ((a * b : ℝ) : ℂ) • (blockShift j q * L2ᴴ) := by
    rw [Matrix.mul_sub L1ᴴ, Matrix.mul_one, Matrix.mul_smul, hL1T, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, hL1T, hL2T]
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [uVec2Hat_def]
  change -(L1ᴴ * (1 - (b : ℂ) • T1) * (1 - (a : ℂ) • T1) * uVec s (j + 1)) = _
  rw [h1, Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_assoc (blockShift j q), conjTranspose_blockShiftL2_mul_uVec]
  ext x y
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- `uVec2Hat` expressed via `u_{4,j}`:
`\widehat u_{2,j} = b u_{4,j} + [s_0^{(4)}; ...; s_j^{(4)}]`. -/
theorem uVec2Hat_eq_smul_uVec4_add (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVec2Hat a b s j =
      (b : ℂ) • uVec4 a s j + Matrix.of fun ⟨k, i⟩ l ↦ momentSeq a b s .four (k : ℕ) i l := by
  rw [uVec2Hat_eq_sum_uVec, uVec4_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  ext ⟨k, i⟩ l
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    uVec_apply, conjTranspose_blockShiftL1_mul_uVec_apply, momentSeq_four]
  push_cast
  ring

/-- Entrywise evaluation of `\widehat u_{2,j}`. -/
theorem uVec2Hat_apply (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ)
    (r : Fin (j + 1)) (i k : Fin q) :
    uVec2Hat a b s j (r, i) k =
      if (r : ℕ) = 0 then (-((a + b : ℝ) : ℂ) • s 0 + s 1) i k
      else -(momentSeq a b s .two ((r : ℕ) - 1) i k) := by
  rw [uVec2Hat_eq_sum_uVec]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, uVec_apply,
    blockShift_mul_apply, conjTranspose_blockShiftL1_mul_uVec_apply]
  split_ifs with hr
  · simp only [hr, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  · simp only [momentSeq_two, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hr1 : (r : ℕ) - 1 + 1 = (r : ℕ) := by omega
    have hr2 : (r : ℕ) - 1 + 2 = (r : ℕ) + 1 := by omega
    rw [hr1, hr2]
    push_cast
    ring

/-- Top block of `\widehat u_{2,j}` equals `-(a + b) s_0 + s_1`. -/
@[simp]
theorem uVec2Hat_apply_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ)
    (i k : Fin q) :
    uVec2Hat a b s j (0, i) k = (-((a + b : ℝ) : ℂ) • s 0 + s 1) i k := by simp [uVec2Hat_apply]

/-- Trailing blocks of `\widehat u_{2,j+1}` equal `-s_r^{(2)}`. -/
@[simp]
theorem uVec2Hat_apply_succ (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ)
    (r : Fin (j + 1)) (i k : Fin q) :
    uVec2Hat a b s (j + 1) (r.succ, i) k = -(momentSeq a b s .two (r : ℕ) i k) := by
  simp [uVec2Hat_apply]

/-- At `j = 0`, `\widehat u_{2,0} = -(a + b) s_0 + s_1 = u_{2,0}`. -/
@[simp]
theorem uVec2Hat_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : Fin 1) (i k : Fin q) :
    uVec2Hat a b s 0 (r, i) k = (-((a + b : ℝ) : ℂ) • s 0 + s 1) i k := by
  fin_cases r; exact uVec2Hat_apply_zero a b s 0 i k

/-- Parameterized second-kind vector `u_{2,j}(z) = \widehat u_{2,j} + z v_j s_0`. -/
def uVec2 (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (z : ℂ) :
    Matrix (Fin (j + 1) × Fin q) (Fin q) ℂ :=
  uVec2Hat a b s j + z • blockUnitVec j q * s 0

/-- Definitional expansion of `uVec2`. -/
theorem uVec2_def (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (z : ℂ) :
    uVec2 a b s j z = uVec2Hat a b s j + z • blockUnitVec j q * s 0 := rfl

private lemma blockUnitVec_mul_mat_apply {nCols : Type*} {j : ℕ} (M : Matrix (Fin q) nCols ℂ)
    (r : Fin (j + 1)) (i : Fin q) (k : nCols) :
    (blockUnitVec j q * M) (r, i) k = if (r : ℕ) = 0 then M i k else 0 := by
  rw [Matrix.mul_apply]
  by_cases hr : (r : ℕ) = 0
  · simp only [hr, ↓reduceIte]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [blockUnitVec_apply, hr]
    · intro x _ hxi; simp [blockUnitVec_apply, hxi.symm]
  · simp only [hr, ↓reduceIte]
    exact Finset.sum_eq_zero fun x _ ↦ by simp [blockUnitVec_apply, hr]

/-- Entrywise evaluation of `uVec2`. -/
theorem uVec2_apply (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) (z : ℂ)
    (r : Fin (j + 1)) (i k : Fin q) :
    uVec2 a b s j z (r, i) k =
      uVec2Hat a b s j (r, i) k + if (r : ℕ) = 0 then z * s 0 i k else 0 := by
  rw [uVec2_def, Matrix.add_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    blockUnitVec_mul_mat_apply]
  split_ifs <;> simp

/-- At `j = 0`, `u_{2,0}(z) = -(a + b) s_0 + s_1 + z s_0`. -/
@[simp]
theorem uVec2_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (z : ℂ)
    (r : Fin 1) (i k : Fin q) :
    uVec2 a b s 0 z (r, i) k = (-((a + b : ℝ) : ℂ) • s 0 + s 1 + z • s 0) i k := by
  fin_cases r; rw [uVec2_apply, uVec2Hat_zero]; simp [add_assoc]

/-- At `z = 0`, `u_{2,j}(0) = \widehat u_{2,j}`. -/
@[simp]
theorem uVec2_eval_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVec2 a b s j 0 = uVec2Hat a b s j := by simp [uVec2_def]

/-- Unified moment vector `u_{r,j}` for `r = 1, 2, 3, 4` (using `\widehat u_{2,j}` for `.two`). -/
def uVecR (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    MomentKind → (j : ℕ) → Matrix (Fin (j + 1) × Fin q) (Fin q) ℂ
  | .one, j => uVec1 s j
  | .two, j => uVec2Hat a b s j
  | .three, j => uVec3 b s j
  | .four, j => uVec4 a s j

@[simp] theorem uVecR_one (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVecR a b s .one j = uVec1 s j := rfl
@[simp] theorem uVecR_two (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVecR a b s .two j = uVec2Hat a b s j := rfl
@[simp] theorem uVecR_three (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVecR a b s .three j = uVec3 b s j := rfl
@[simp] theorem uVecR_four (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVecR a b s .four j = uVec4 a s j := rfl

/-- Trailing blocks of `u_{r,j+1}` equal `-s_k^{(r)}`. -/
@[simp]
theorem uVecR_succ_apply (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (j : ℕ)
    (k : Fin (j + 1)) (i l : Fin q) :
    uVecR a b s r (j + 1) (k.succ, i) l = -(momentSeq a b s r (k : ℕ) i l) := by
  cases r with
  | one => simp [momentSeq_one]
  | two => simp
  | three => exact uVec3_apply_succ a b s j k i l
  | four => exact uVec4_apply_succ a b s j k i l

/-- Deleting the top block of `u_{r,j+1}` yields `-[s_0^{(r)}; ...; s_j^{(r)}]`. -/
@[simp]
theorem conjTranspose_blockShiftL1_mul_uVecR_apply (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (j : ℕ) (k : Fin (j + 1)) (i l : Fin q) :
    ((blockShiftL1 (j + 1) q)ᴴ * uVecR a b s r (j + 1)) (k, i) l =
      -(momentSeq a b s r (k : ℕ) i l) := by
  rw [conjTranspose_blockShiftL1_mul_col_apply, uVecR_succ_apply]

/-- When all moments `s_k` are Hermitian, the top `q × q` block of `u_{r,j}` is Hermitian. -/
theorem isHermitian_uVecR_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) (r : MomentKind) (j : ℕ) :
    (Matrix.of fun i l ↦ uVecR a b s r j (0, i) l).IsHermitian := by
  ext i l
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  cases r with
  | one => simp
  | two =>
    simp only [uVecR_two, uVec2Hat_apply_zero, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h0 : star (s 0 l i) = s 0 i l := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hs 0) i) l
    have h1 : star (s 1 l i) = s 1 i l := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hs 1) i) l
    have hreal : star (-((a + b : ℝ) : ℂ)) = -((a + b : ℝ) : ℂ) := by
      rw [star_neg, Complex.star_def, conj_ofReal]
    rw [star_add, star_mul, h0, h1, hreal, mul_comm (s 0 i l)]
  | three =>
    simp only [uVecR_three, uVec3_apply_zero]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hs 0) i) l
  | four =>
    simp only [uVecR_four, uVec4_apply_zero]
    have h0 : star (s 0 l i) = s 0 i l := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hs 0) i) l
    rw [star_neg, h0]

/-- Corrected line 818 identity for all `r = 1, 2, 3, 4`:
`H_{r,j} - T_j \widetilde H_{r,j} = -(v_j u_{r,j+1}ᴴ L_{1,j+1})`. -/
theorem hankelMat_sub_blockShift_mul_shiftedHankelMat (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    (r : MomentKind) (j : ℕ) :
    hankelMat a b s r j - blockShift j q * shiftedHankelMat a b s r j =
      -(blockUnitVec j q * (uVecR a b s r (j + 1))ᴴ * blockShiftL1 (j + 1) q) := by
  have hL1 : (uVecR a b s r (j + 1))ᴴ * blockShiftL1 (j + 1) q =
      ((blockShiftL1 (j + 1) q)ᴴ * uVecR a b s r (j + 1))ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
  rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_assoc, hL1, blockUnitVec_mul_mat_apply,
    blockShift_mul_apply, hankelMat_apply]
  by_cases hr : (r₁ : ℕ) = 0
  · simp only [hr, ↓reduceDIte, ↓reduceIte, zero_add, sub_zero, Matrix.conjTranspose_apply,
      conjTranspose_blockShiftL1_mul_uVecR_apply, star_neg, neg_neg]
    have hHerm := isHermitian_momentSeq a b s hs r (c₁ : ℕ)
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hHerm a₁) b₁).symm
  · simp only [hr, ↓reduceDIte, ↓reduceIte, neg_zero, shiftedHankelMat_apply]
    have hidx : (r₁ : ℕ) - 1 + (c₁ : ℕ) + 1 = (r₁ : ℕ) + (c₁ : ℕ) := by omega
    rw [hidx, sub_self]

end MomentVectors

section Section3Identities

variable {q : ℕ}

private lemma mul_blockShiftL1_apply {nRows : Type*} {j : ℕ}
    (M : Matrix nRows (Fin (j + 2) × Fin q) ℂ) (x : nRows) (c₁ : Fin (j + 1)) (b₁ : Fin q) :
    (M * blockShiftL1 (j + 1) q) x (c₁, b₁) = M x (c₁.succ, b₁) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem c₁.succ (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem b₁ (Finset.mem_univ _)]
    · simp [blockShiftL1_apply]
    · intro y _ hyb; simp [blockShiftL1_apply, hyb]
  · intro c _ hc
    exact Finset.sum_eq_zero fun y _ ↦ by
      have hc' : (c : ℕ) ≠ (c₁ : ℕ) + 1 := fun heq ↦ hc (Fin.ext (by simpa using heq))
      simp [blockShiftL1_apply, hc']

private lemma mul_blockShiftL2_apply {nRows : Type*} {j : ℕ}
    (M : Matrix nRows (Fin (j + 2) × Fin q) ℂ) (x : nRows) (c₁ : Fin (j + 1)) (b₁ : Fin q) :
    (M * blockShiftL2 (j + 1) q) x (c₁, b₁) = M x (c₁.castSucc, b₁) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem c₁.castSucc (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem b₁ (Finset.mem_univ _)]
    · simp [blockShiftL2_apply]
    · intro y _ hyb; simp [blockShiftL2_apply, hyb]
  · intro c _ hc
    exact Finset.sum_eq_zero fun y _ ↦ by
      have hc' : (c : ℕ) ≠ (c₁ : ℕ) := fun heq ↦ hc (Fin.ext (by simpa using heq))
      simp [blockShiftL2_apply, hc']

private lemma mul_conjTranspose_blockShift_apply {j : ℕ}
    (A : Matrix (Fin (j + 1) × Fin q) (Fin (j + 1) × Fin q) ℂ)
    (r₁ c₁ : Fin (j + 1)) (a₁ b₁ : Fin q) :
    (A * (blockShift j q)ᴴ) (r₁, a₁) (c₁, b₁) =
      if hc : (c₁ : ℕ) = 0 then 0 else A (r₁, a₁) (⟨(c₁ : ℕ) - 1, by omega⟩, b₁) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hc : (c₁ : ℕ) = 0
  · simp only [hc, ↓reduceDIte]
    exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
      have hcx : (c₁ : ℕ) ≠ (x : ℕ) + 1 := by omega
      simp [Matrix.conjTranspose_apply, blockShift_apply, hcx]
  · simp only [hc, ↓reduceDIte]
    let x₀ : Fin (j + 1) := ⟨(c₁ : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem x₀ (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem b₁ (Finset.mem_univ _)]
      · have hcx : (c₁ : ℕ) = (x₀ : ℕ) + 1 := by simp [x₀]; omega
        simp [Matrix.conjTranspose_apply, blockShift_apply, hcx]
      · intro y _ hyb; simp [Matrix.conjTranspose_apply, blockShift_apply, hyb.symm]
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ ↦ by
        have hcx : (c₁ : ℕ) ≠ (x : ℕ) + 1 := fun heq ↦ hx (Fin.ext (by simp [x₀]; omega))
        simp [Matrix.conjTranspose_apply, blockShift_apply, hcx]

private lemma mul_conjTranspose_blockUnitVec_apply {j : ℕ}
    (w : Matrix (Fin (j + 1) × Fin q) (Fin q) ℂ)
    (r₁ c₁ : Fin (j + 1)) (a₁ b₁ : Fin q) :
    (w * (blockUnitVec j q)ᴴ) (r₁, a₁) (c₁, b₁) =
      if (c₁ : ℕ) = 0 then w (r₁, a₁) b₁ else 0 := by
  rw [Matrix.mul_apply]
  by_cases hc : (c₁ : ℕ) = 0
  · simp only [hc, ↓reduceIte]
    rw [Finset.sum_eq_single_of_mem b₁ (Finset.mem_univ _)]
    · simp [Matrix.conjTranspose_apply, blockUnitVec_apply, hc]
    · intro y _ hyb; simp [Matrix.conjTranspose_apply, blockUnitVec_apply, hyb.symm]
  · simp only [hc, ↓reduceIte]
    exact Finset.sum_eq_zero fun y _ ↦ by simp [Matrix.conjTranspose_apply, blockUnitVec_apply, hc]

/-- Shifted Hankel truncation :
`\widetilde H_{r,j} = L_{2,j+1}ᴴ H_{r,j+1} L_{1,j+1}`. -/
theorem shiftedHankelMat_eq_conjTranspose_blockShiftL2_mul_hankelMat_mul_blockShiftL1 (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (j : ℕ) :
    shiftedHankelMat a b s r j =
      (blockShiftL2 (j + 1) q)ᴴ * hankelMat a b s r (j + 1) * blockShiftL1 (j + 1) q := by
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
  rw [mul_blockShiftL1_apply, conjTranspose_blockShiftL2_mul_col_apply]
  simp [shiftedHankelMat_apply, hankelMat_apply, Nat.add_assoc]

/-- Shifted Hankel truncation :
`\widetilde H_{r,j} = L_{1,j+1}ᴴ H_{r,j+1} L_{2,j+1}`. -/
theorem shiftedHankelMat_eq_conjTranspose_blockShiftL1_mul_hankelMat_mul_blockShiftL2 (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (j : ℕ) :
    shiftedHankelMat a b s r j =
      (blockShiftL1 (j + 1) q)ᴴ * hankelMat a b s r (j + 1) * blockShiftL2 (j + 1) q := by
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
  rw [mul_blockShiftL2_apply, conjTranspose_blockShiftL1_mul_col_apply]
  simp only [shiftedHankelMat_apply, hankelMat_apply, Fin.val_succ, Fin.val_castSucc]
  have hidx : (r₁ : ℕ) + (c₁ : ℕ) + 1 = (r₁ : ℕ) + 1 + (c₁ : ℕ) := by omega
  rw [hidx]

/-- Hankel shift identity :
`H_{1,j} L_{1,j+1}ᴴ - L_{2,j+1}ᴴ H_{1,j+1} T_{j+1}ᴴ = 0`. -/
theorem hankelMat_mul_conjTranspose_blockShiftL1_sub (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    hankelMat a b s .one j * (blockShiftL1 (j + 1) q)ᴴ -
      (blockShiftL2 (j + 1) q)ᴴ * hankelMat a b s .one (j + 1) * (blockShift (j + 1) q)ᴴ = 0 := by
  have hT : (blockShift (j + 1) q)ᴴ = blockShiftL2 (j + 1) q * (blockShiftL1 (j + 1) q)ᴴ := by
    rw [← blockShiftL1_mul_conjTranspose_blockShiftL2, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  rw [hT, ← Matrix.mul_assoc ((blockShiftL2 (j + 1) q)ᴴ * hankelMat a b s .one (j + 1)),
    conjTranspose_blockShiftL2_mul_hankelMat_mul_blockShiftL2, sub_self]

private lemma hankelMat_mul_conjTranspose_blockShift_sub_of_vec (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    (r : MomentKind) (j : ℕ) (w : Matrix (Fin (j + 1) × Fin q) (Fin q) ℂ)
    (hw0 : (Matrix.of fun i l ↦ w (0, i) l).IsHermitian)
    (hwsucc : ∀ (k : Fin j) (i l : Fin q),
      w (k.succ, i) l = -(momentSeq a b s r (k : ℕ) i l)) :
    hankelMat a b s r j * (blockShift j q)ᴴ - blockShift j q * hankelMat a b s r j =
      w * (blockUnitVec j q)ᴴ - blockUnitVec j q * wᴴ := by
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
  rw [Matrix.sub_apply, Matrix.sub_apply, mul_conjTranspose_blockShift_apply, blockShift_mul_apply,
    mul_conjTranspose_blockUnitVec_apply, blockUnitVec_mul_mat_apply]
  rcases Fin.eq_zero_or_eq_succ r₁ with rfl | ⟨r₀, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ c₁ with rfl | ⟨c₀, rfl⟩
  · have hw0e : star (w (0, b₁) a₁) = w (0, a₁) b₁ := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hw0 a₁) b₁
    simp [Matrix.conjTranspose_apply, hw0e]
  · simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Fin.val_zero, ↓reduceIte, zero_sub, hankelMat_apply, zero_add, Nat.add_sub_cancel,
      Matrix.conjTranspose_apply]
    rw [hwsucc c₀ b₁ a₁, star_neg, neg_neg]
    have hHerm := isHermitian_momentSeq a b s hs r (c₀ : ℕ)
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hHerm a₁) b₁).symm
  · simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, zero_sub, hankelMat_apply, Nat.add_sub_cancel, add_zero]
    rw [hwsucc r₀ a₁ b₁, sub_zero]
  · simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      ↓reduceIte, hankelMat_apply, Nat.add_sub_cancel, sub_zero]
    have hidx : (r₀ : ℕ) + 1 + (c₀ : ℕ) = (c₀ : ℕ) + 1 + (r₀ : ℕ) := by omega
    rw [Nat.add_comm (r₀ : ℕ) ((c₀ : ℕ) + 1), hidx, sub_self]

/-- Fundamental Lyapunov identity  for `r = 1, 2, 3, 4`:
`H_{r,j} T_jᴴ - T_j H_{r,j} = u_{r,j} v_jᴴ - v_j u_{r,j}ᴴ`. -/
theorem hankelMat_mul_conjTranspose_blockShift_sub (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian)
    (r : MomentKind) (j : ℕ) :
    hankelMat a b s r j * (blockShift j q)ᴴ - blockShift j q * hankelMat a b s r j =
      uVecR a b s r j * (blockUnitVec j q)ᴴ - blockUnitVec j q * (uVecR a b s r j)ᴴ := by
  refine hankelMat_mul_conjTranspose_blockShift_sub_of_vec a b s hs r j (uVecR a b s r j)
    (isHermitian_uVecR_zero a b s hs r j) ?_
  intro k i l
  cases j with
  | zero => exact Fin.elim0 k
  | succ j' => exact uVecR_succ_apply a b s r j' k i l

/-- Fundamental Lyapunov identity  for `r = 2` with `u_{2,j}(z)`:
`H_{2,j} T_jᴴ - T_j H_{2,j} = u_{2,j}(z) v_jᴴ - v_j u_{2,j}(\bar z)ᴴ`. -/
theorem hankelMat_two_mul_conjTranspose_blockShift_sub_uVec2 (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) (j : ℕ) (z : ℂ) :
    hankelMat a b s .two j * (blockShift j q)ᴴ - blockShift j q * hankelMat a b s .two j =
      uVec2 a b s j z * (blockUnitVec j q)ᴴ - blockUnitVec j q * (uVec2 a b s j (star z))ᴴ := by
  rw [hankelMat_mul_conjTranspose_blockShift_sub a b s hs .two j, uVecR_two, uVec2_def,
    uVec2_def, Matrix.add_mul, Matrix.conjTranspose_add, Matrix.mul_add]
  have hz : (z • blockUnitVec j q * s 0) * (blockUnitVec j q)ᴴ =
      blockUnitVec j q * (star z • blockUnitVec j q * s 0)ᴴ := by
    calc (z • blockUnitVec j q * s 0) * (blockUnitVec j q)ᴴ
        = z • (blockUnitVec j q * (s 0 * (blockUnitVec j q)ᴴ)) := by
          rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = blockUnitVec j q * (star z • blockUnitVec j q * s 0)ᴴ := by
          symm
          rw [Matrix.smul_mul, Matrix.conjTranspose_smul, star_star, Matrix.conjTranspose_mul,
            (hs 0).eq, Matrix.mul_smul]
  rw [hz]; abel

/-- Adjoint moment relation :
`u_j v_jᴴ - \widetilde H_{1,j} T_jᴴ + H_{1,j} = 0`. -/
theorem uVec_mul_conjTranspose_blockUnitVec_sub_shiftedHankelMat_mul_conjTranspose_blockShift
    (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVec s j * (blockUnitVec j q)ᴴ - shiftedHankelMat a b s .one j * (blockShift j q)ᴴ +
      hankelMat a b s .one j = 0 := by
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
  rw [Matrix.add_apply, Matrix.sub_apply, mul_conjTranspose_blockUnitVec_apply,
    mul_conjTranspose_blockShift_apply, Matrix.zero_apply]
  by_cases hc : (c₁ : ℕ) = 0
  · simp [hc, uVec_apply, hankelMat_apply, momentSeq_one]
  · simp only [hc, ↓reduceIte, ↓reduceDIte, zero_sub, shiftedHankelMat_apply, hankelMat_apply,
      momentSeq_one]
    have hidx : (r₁ : ℕ) + ((c₁ : ℕ) - 1) + 1 = (r₁ : ℕ) + (c₁ : ℕ) := by omega
    rw [hidx, neg_add_cancel]

/-- Moment relation :
`v_j u_jᴴ - T_j \widetilde H_{1,j} + H_{1,j} = 0`. -/
theorem blockUnitVec_mul_conjTranspose_uVec_sub_blockShift_mul_shiftedHankelMat (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) (j : ℕ) :
    blockUnitVec j q * (uVec s j)ᴴ - blockShift j q * shiftedHankelMat a b s .one j +
      hankelMat a b s .one j = 0 := by
  have h := congrArg Matrix.conjTranspose
    (uVec_mul_conjTranspose_blockUnitVec_sub_shiftedHankelMat_mul_conjTranspose_blockShift a b s j)
  rw [Matrix.conjTranspose_zero, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, (isHermitian_hankelMat a b s hs .one j).eq,
    (isHermitian_shiftedHankelMat a b s hs .one j).eq] at h
  exact h

/-- Truncated moment relation :
`u_j v_{j+1}ᴴ - \widetilde H_{1,j} L_{1,j+1}ᴴ + L_{2,j+1}ᴴ H_{1,j+1} = 0`. -/
theorem uVec_mul_conjTranspose_blockUnitVec_sub_shiftedHankelMat_mul_conjTranspose_blockShiftL1
    (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVec s j * (blockUnitVec (j + 1) q)ᴴ -
      shiftedHankelMat a b s .one j * (blockShiftL1 (j + 1) q)ᴴ +
      (blockShiftL2 (j + 1) q)ᴴ * hankelMat a b s .one (j + 1) = 0 := by
  have h := congrArg ((blockShiftL2 (j + 1) q)ᴴ * ·)
    (uVec_mul_conjTranspose_blockUnitVec_sub_shiftedHankelMat_mul_conjTranspose_blockShift
      a b s (j + 1))
  rw [Matrix.mul_zero, Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc,
    conjTranspose_blockShiftL2_mul_uVec] at h
  have hL2HtL2 : (blockShiftL2 (j + 1) q)ᴴ * shiftedHankelMat a b s .one (j + 1) *
      blockShiftL2 (j + 1) q = shiftedHankelMat a b s .one j := by
    ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
    rw [mul_blockShiftL2_apply, conjTranspose_blockShiftL2_mul_col_apply]
    simp [shiftedHankelMat_apply]
  have hTadj : (blockShift (j + 1) q)ᴴ = blockShiftL2 (j + 1) q * (blockShiftL1 (j + 1) q)ᴴ := by
    rw [← blockShiftL1_mul_conjTranspose_blockShiftL2, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  rw [hTadj,
    ← Matrix.mul_assoc (blockShiftL2 (j + 1) q)ᴴ (shiftedHankelMat a b s .one (j + 1)),
    ← Matrix.mul_assoc ((blockShiftL2 (j + 1) q)ᴴ * shiftedHankelMat a b s .one (j + 1))
      (blockShiftL2 (j + 1) q), hL2HtL2] at h
  exact h

/-- Third-kind Hankel identity :
`H_{3,j} = b H_{1,j} - \widetilde H_{1,j}`. -/
theorem hankelMat_three_eq (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    hankelMat a b s .three j =
      (b : ℂ) • hankelMat a b s .one j - shiftedHankelMat a b s .one j := by
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩; simp [hankelMat_apply, shiftedHankelMat_apply, momentSeq_three]

/-- Fourth-kind Hankel identity :
`H_{4,j} = -a H_{1,j} + \widetilde H_{1,j}`. -/
theorem hankelMat_four_eq (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    hankelMat a b s .four j =
      (-((a : ℝ) : ℂ)) • hankelMat a b s .one j + shiftedHankelMat a b s .one j := by
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩; simp [hankelMat_apply, shiftedHankelMat_apply, momentSeq_four]

/-- Second-kind Hankel identity  in terms of `H_{1,j}` and
`\widetilde H_{1,j+1}`. -/
theorem hankelMat_two_eq_hankelMat_one (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    hankelMat a b s .two j =
      (-((a * b : ℝ) : ℂ)) • hankelMat a b s .one j +
        ((a + b : ℝ) : ℂ) • shiftedHankelMat a b s .one j -
        (blockShiftL2 (j + 1) q)ᴴ * shiftedHankelMat a b s .one (j + 1) *
          blockShiftL1 (j + 1) q := by
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩
  rw [Matrix.sub_apply, mul_blockShiftL1_apply, conjTranspose_blockShiftL2_mul_col_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hankelMat_apply,
    shiftedHankelMat_apply, momentSeq_two, momentSeq_one, Fin.val_castSucc, Fin.val_succ]
  have hidx : (r₁ : ℕ) + ((c₁ : ℕ) + 1) + 1 = (r₁ : ℕ) + (c₁ : ℕ) + 2 := by omega
  rw [hidx]; rfl

/-- Second-kind Hankel identity :
`H_{2,j} = b H_{4,j} - \widetilde H_{4,j}`. -/
theorem hankelMat_two_eq_hankelMat_four (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    hankelMat a b s .two j =
      (b : ℂ) • hankelMat a b s .four j - shiftedHankelMat a b s .four j := by
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩; rw [hankelMat_apply, momentSeq_two_eq_four]; simp [shiftedHankelMat_apply]

/-- Second-kind Hankel identity :
`H_{2,j} = -a H_{3,j} + \widetilde H_{3,j}`. -/
theorem hankelMat_two_eq_hankelMat_three (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    hankelMat a b s .two j =
      (-((a : ℝ) : ℂ)) • hankelMat a b s .three j + shiftedHankelMat a b s .three j := by
  ext ⟨r₁, a₁⟩ ⟨c₁, b₁⟩; rw [hankelMat_apply, momentSeq_two_eq_three]; simp [shiftedHankelMat_apply]

/-- Shifted Hankel relation :
`a u_j v_jᴴ + \widetilde H_{1,j} (I - a T_jᴴ) - H_{4,j} = 0`. -/
theorem smul_uVec_mul_conjTranspose_blockUnitVec_add_shiftedHankelMat_sub_hankelMat_four
    (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    (a : ℂ) • (uVec s j * (blockUnitVec j q)ᴴ) +
      shiftedHankelMat a b s .one j * (1 - (a : ℂ) • (blockShift j q)ᴴ) -
      hankelMat a b s .four j = 0 := by
  have h := congrArg ((a : ℂ) • ·)
    (uVec_mul_conjTranspose_blockUnitVec_sub_shiftedHankelMat_mul_conjTranspose_blockShift a b s j)
  rw [smul_zero, smul_add, smul_sub] at h
  rw [hankelMat_four_eq, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  ext x y
  have he := congrFun (congrFun h x) y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply] at he ⊢
  linear_combination he

/-- Shifted Hankel relation :
`b u_j v_jᴴ + \widetilde H_{1,j} (I - b T_jᴴ) + H_{3,j} = 0`. -/
theorem smul_uVec_mul_conjTranspose_blockUnitVec_add_shiftedHankelMat_add_hankelMat_three
    (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    (b : ℂ) • (uVec s j * (blockUnitVec j q)ᴴ) +
      shiftedHankelMat a b s .one j * (1 - (b : ℂ) • (blockShift j q)ᴴ) +
      hankelMat a b s .three j = 0 := by
  have h := congrArg ((b : ℂ) • ·)
    (uVec_mul_conjTranspose_blockUnitVec_sub_shiftedHankelMat_mul_conjTranspose_blockShift a b s j)
  rw [smul_zero, smul_add, smul_sub] at h
  rw [hankelMat_three_eq, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
  ext x y
  have he := congrFun (congrFun h x) y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply] at he ⊢
  linear_combination he

/-- Linear combination `(b - a) \widetilde H_{1,j} = a H_{3,j} + b H_{4,j}`. -/
theorem sub_smul_shiftedHankelMat_one_eq (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    ((b - a : ℝ) : ℂ) • shiftedHankelMat a b s .one j =
      (a : ℂ) • hankelMat a b s .three j + (b : ℂ) • hankelMat a b s .four j := by
  rw [hankelMat_three_eq, hankelMat_four_eq]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Commutation relation :
`H_{4,j}⁻¹ \widetilde H_{1,j} H_{3,j}⁻¹ = H_{3,j}⁻¹ \widetilde H_{1,j} H_{4,j}⁻¹`. -/
theorem inv_hankelMat_four_mul_shiftedHankelMat_mul_inv_hankelMat_three (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ)
    (hH3 : IsUnit (hankelMat a b s .three j)) (hH4 : IsUnit (hankelMat a b s .four j)) :
    (hankelMat a b s .four j)⁻¹ * shiftedHankelMat a b s .one j * (hankelMat a b s .three j)⁻¹ =
      (hankelMat a b s .three j)⁻¹ * shiftedHankelMat a b s .one j *
        (hankelMat a b s .four j)⁻¹ := by
  by_cases hab : a = b
  · subst hab
    have hneg : hankelMat a a s .three j = -hankelMat a a s .four j := by
      rw [hankelMat_three_eq, hankelMat_four_eq]
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    have hinv : (hankelMat a a s .three j)⁻¹ = -(hankelMat a a s .four j)⁻¹ := by
      rw [hneg]
      apply Matrix.inv_eq_right_inv
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      exact Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hH4)
    rw [hinv, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul]
  · have hba : ((b - a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm hab)
    have h3L : (hankelMat a b s .three j)⁻¹ * hankelMat a b s .three j = 1 :=
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hH3)
    have h3R : hankelMat a b s .three j * (hankelMat a b s .three j)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hH3)
    have h4L : (hankelMat a b s .four j)⁻¹ * hankelMat a b s .four j = 1 :=
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hH4)
    have h4R : hankelMat a b s .four j * (hankelMat a b s .four j)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hH4)
    have hLHS : ((b - a : ℝ) : ℂ) • ((hankelMat a b s .four j)⁻¹ *
        shiftedHankelMat a b s .one j * (hankelMat a b s .three j)⁻¹) =
        (a : ℂ) • (hankelMat a b s .four j)⁻¹ + (b : ℂ) • (hankelMat a b s .three j)⁻¹ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, sub_smul_shiftedHankelMat_one_eq, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc (hankelMat a b s .four j)⁻¹, h3R, Matrix.mul_one, h4L, Matrix.one_mul]
    have hRHS : ((b - a : ℝ) : ℂ) • ((hankelMat a b s .three j)⁻¹ *
        shiftedHankelMat a b s .one j * (hankelMat a b s .four j)⁻¹) =
        (a : ℂ) • (hankelMat a b s .four j)⁻¹ + (b : ℂ) • (hankelMat a b s .three j)⁻¹ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, sub_smul_shiftedHankelMat_one_eq, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        h3L, Matrix.one_mul, Matrix.mul_assoc (hankelMat a b s .three j)⁻¹, h4R, Matrix.mul_one]
    exact smul_right_injective _ hba (hLHS.trans hRHS.symm)

/-- Third-kind shift identity :
`T_j H_{3,j} = -v_j u_jᴴ - (I - b T_j) H_{1,j}`. -/
theorem blockShift_mul_hankelMat_three (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) (j : ℕ) :
    blockShift j q * hankelMat a b s .three j =
      -(blockUnitVec j q * (uVec s j)ᴴ) -
        (1 - (b : ℂ) • blockShift j q) * hankelMat a b s .one j := by
  have h := blockUnitVec_mul_conjTranspose_uVec_sub_blockShift_mul_shiftedHankelMat a b s hs j
  rw [hankelMat_three_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.smul_mul]
  ext x y
  have he := congrFun (congrFun h x) y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply] at he ⊢
  linear_combination he

/-- Third-kind adjoint shift identity :
`H_{3,j} T_jᴴ = -u_j v_jᴴ - H_{1,j} (I - b T_jᴴ)`. -/
theorem hankelMat_three_mul_conjTranspose_blockShift (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    hankelMat a b s .three j * (blockShift j q)ᴴ =
      -(uVec s j * (blockUnitVec j q)ᴴ) -
        hankelMat a b s .one j * (1 - (b : ℂ) • (blockShift j q)ᴴ) := by
  have h := uVec_mul_conjTranspose_blockUnitVec_sub_shiftedHankelMat_mul_conjTranspose_blockShift
    a b s j
  rw [hankelMat_three_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul]
  ext x y
  have he := congrFun (congrFun h x) y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply] at he ⊢
  linear_combination he

/-- Fourth-kind shift identity :
`T_j H_{4,j} = v_j u_jᴴ + (I - a T_j) H_{1,j}`. -/
theorem blockShift_mul_hankelMat_four (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) (j : ℕ) :
    blockShift j q * hankelMat a b s .four j =
      blockUnitVec j q * (uVec s j)ᴴ +
        (1 - (a : ℂ) • blockShift j q) * hankelMat a b s .one j := by
  have h := blockUnitVec_mul_conjTranspose_uVec_sub_blockShift_mul_shiftedHankelMat a b s hs j
  rw [hankelMat_four_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.smul_mul]
  ext x y
  have he := congrFun (congrFun h x) y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply] at he ⊢
  linear_combination -he

/-- Fourth-kind adjoint shift identity :
`H_{4,j} T_jᴴ = u_j v_jᴴ + H_{1,j} (I - a T_jᴴ)`. -/
theorem hankelMat_four_mul_conjTranspose_blockShift (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    hankelMat a b s .four j * (blockShift j q)ᴴ =
      uVec s j * (blockUnitVec j q)ᴴ +
        hankelMat a b s .one j * (1 - (a : ℂ) • (blockShift j q)ᴴ) := by
  have h := uVec_mul_conjTranspose_blockUnitVec_sub_shiftedHankelMat_mul_conjTranspose_blockShift
    a b s j
  rw [hankelMat_four_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul]
  ext x y
  have he := congrFun (congrFun h x) y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply] at he ⊢
  linear_combination -he

/-- Second-kind shift identity :
`T_j H_{2,j} = -b u_{4,j} v_jᴴ + v_j \widehat u_{2,j}ᴴ - H_{4,j} (I - b T_jᴴ)`. -/
theorem blockShift_mul_hankelMat_two (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (hs : ∀ k, (s k).IsHermitian) (j : ℕ) :
    blockShift j q * hankelMat a b s .two j =
      -((b : ℂ) • (uVec4 a s j * (blockUnitVec j q)ᴴ)) +
        blockUnitVec j q * (uVec2Hat a b s j)ᴴ -
        hankelMat a b s .four j * (1 - (b : ℂ) • (blockShift j q)ᴴ) := by
  have h78 := hankelMat_mul_conjTranspose_blockShift_sub a b s hs .four j
  rw [uVecR_four] at h78
  have h818 := hankelMat_sub_blockShift_mul_shiftedHankelMat a b s hs .four j
  rw [uVecR_four] at h818
  have hTH4 : blockShift j q * hankelMat a b s .four j =
      hankelMat a b s .four j * (blockShift j q)ᴴ - uVec4 a s j * (blockUnitVec j q)ᴴ +
        blockUnitVec j q * (uVec4 a s j)ᴴ := by
    rw [← sub_eq_zero,
      show blockShift j q * hankelMat a b s .four j - (hankelMat a b s .four j *
          (blockShift j q)ᴴ - uVec4 a s j * (blockUnitVec j q)ᴴ +
          blockUnitVec j q * (uVec4 a s j)ᴴ) =
        -(hankelMat a b s .four j * (blockShift j q)ᴴ - blockShift j q * hankelMat a b s .four j -
          (uVec4 a s j * (blockUnitVec j q)ᴴ - blockUnitVec j q * (uVec4 a s j)ᴴ)) by abel,
      h78, sub_self, neg_zero]
  have hTHt4 : blockShift j q * shiftedHankelMat a b s .four j = hankelMat a b s .four j +
      blockUnitVec j q * (uVec4 a s (j + 1))ᴴ * blockShiftL1 (j + 1) q := by
    rw [← sub_eq_zero,
      show blockShift j q * shiftedHankelMat a b s .four j - (hankelMat a b s .four j +
          blockUnitVec j q * (uVec4 a s (j + 1))ᴴ * blockShiftL1 (j + 1) q) =
        -(hankelMat a b s .four j - blockShift j q * shiftedHankelMat a b s .four j +
          blockUnitVec j q * (uVec4 a s (j + 1))ᴴ * blockShiftL1 (j + 1) q) by abel,
      h818, neg_add_cancel, neg_zero]
  have hu2star : (uVec2Hat a b s j)ᴴ =
      (b : ℂ) • (uVec4 a s j)ᴴ - (uVec4 a s (j + 1))ᴴ * blockShiftL1 (j + 1) q := by
    ext l ⟨k, i⟩
    have hm : ((uVec4 a s (j + 1))ᴴ * blockShiftL1 (j + 1) q) l (k, i) =
        star (((blockShiftL1 (j + 1) q)ᴴ * uVecR a b s .four (j + 1)) (k, i) l) := by
      have hconj : (uVec4 a s (j + 1))ᴴ * blockShiftL1 (j + 1) q =
          ((blockShiftL1 (j + 1) q)ᴴ * uVecR a b s .four (j + 1))ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, uVecR_four]
      rw [hconj, Matrix.conjTranspose_apply]
    have hhat := congrFun (congrFun (uVec2Hat_eq_smul_uVec4_add a b s j) (k, i)) l
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hhat
    have hHerm := isHermitian_momentSeq a b s hs .four (k : ℕ)
    have hE := congrFun (congrFun hHerm l) i
    simp only [Matrix.conjTranspose_apply] at hE
    have hb : star (b : ℂ) = (b : ℂ) := by simp [RCLike.star_def]
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hm,
      conjTranspose_blockShiftL1_mul_uVecR_apply, star_neg, Matrix.conjTranspose_apply,
      Matrix.conjTranspose_apply, hhat, star_add, star_mul, hb, hE]
    ring
  rw [hankelMat_two_eq_hankelMat_four, Matrix.mul_sub, Matrix.mul_smul, hTH4, hTHt4,
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hu2star, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_assoc (blockUnitVec j q)]
  ext x y; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul]; ring

/-- Left-shifted third-kind identity :
`u_{3,j} v_jᴴ - (I - b T_j) (H_{3,j} T_jᴴ + H_{1,j} (I - b T_jᴴ)) = 0`. -/
theorem uVec3_mul_conjTranspose_blockUnitVec_sub (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVec3 b s j * (blockUnitVec j q)ᴴ -
      (1 - (b : ℂ) • blockShift j q) *
        (hankelMat a b s .three j * (blockShift j q)ᴴ +
          hankelMat a b s .one j * (1 - (b : ℂ) • (blockShift j q)ᴴ)) = 0 := by
  rw [hankelMat_three_mul_conjTranspose_blockShift, sub_add_cancel, Matrix.mul_neg,
    ← Matrix.mul_assoc, uVec3_def, Matrix.neg_mul, sub_self]

/-- Left-shifted fourth-kind identity :
`u_{4,j} v_jᴴ - (I - a T_j) (H_{4,j} T_jᴴ - H_{1,j} (I - a T_jᴴ)) = 0`. -/
theorem uVec4_mul_conjTranspose_blockUnitVec_sub (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (j : ℕ) :
    uVec4 a s j * (blockUnitVec j q)ᴴ -
      (1 - (a : ℂ) • blockShift j q) *
        (hankelMat a b s .four j * (blockShift j q)ᴴ -
          hankelMat a b s .one j * (1 - (a : ℂ) • (blockShift j q)ᴴ)) = 0 := by
  rw [hankelMat_four_mul_conjTranspose_blockShift, add_sub_cancel_right, ← Matrix.mul_assoc,
    uVec4_def, sub_self]

/-- Remark `remA2` third-kind identity :
`H_{3,j} T_jᴴ = u_{3,j} v_jᴴ - b v_j u_{1,j}ᴴ - (I - b T_j) H_{1,j}`. -/
theorem hankelMat_three_mul_conjTranspose_blockShift_eq_uVec3 (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) (j : ℕ) :
    hankelMat a b s .three j * (blockShift j q)ᴴ =
      uVec3 b s j * (blockUnitVec j q)ᴴ - (b : ℂ) • (blockUnitVec j q * (uVec1 s j)ᴴ) -
        (1 - (b : ℂ) • blockShift j q) * hankelMat a b s .one j := by
  have h78 := hankelMat_mul_conjTranspose_blockShift_sub a b s hs .one j
  rw [uVecR_one] at h78
  have hu3 : uVec3 b s j * (blockUnitVec j q)ᴴ =
      -(uVec s j * (blockUnitVec j q)ᴴ) + (b : ℂ) • (uVec1 s j * (blockUnitVec j q)ᴴ) := by
    rw [uVec3_eq_neg_uVec_add_smul_uVec1, Matrix.add_mul, Matrix.neg_mul, Matrix.smul_mul]
  rw [hankelMat_three_mul_conjTranspose_blockShift, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  ext x y
  have he1 := congrFun (congrFun h78 x) y
  have he2 := congrFun (congrFun hu3 x) y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul] at he1 he2 ⊢
  linear_combination (b : ℂ) * he1 - he2

/-- Remark `remA2` fourth-kind identity :
`H_{4,j} T_jᴴ = u_{4,j} v_jᴴ + a v_j u_{1,j}ᴴ + (I - a T_j) H_{1,j}`. -/
theorem hankelMat_four_mul_conjTranspose_blockShift_eq_uVec4 (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) (j : ℕ) :
    hankelMat a b s .four j * (blockShift j q)ᴴ =
      uVec4 a s j * (blockUnitVec j q)ᴴ + (a : ℂ) • (blockUnitVec j q * (uVec1 s j)ᴴ) +
        (1 - (a : ℂ) • blockShift j q) * hankelMat a b s .one j := by
  have h78 := hankelMat_mul_conjTranspose_blockShift_sub a b s hs .one j; rw [uVecR_one] at h78
  have hHT : hankelMat a b s .one j * (blockShift j q)ᴴ =
      blockShift j q * hankelMat a b s .one j + uVec1 s j * (blockUnitVec j q)ᴴ -
        blockUnitVec j q * (uVec1 s j)ᴴ := by
    rw [← sub_eq_zero,
      show hankelMat a b s .one j * (blockShift j q)ᴴ - (blockShift j q * hankelMat a b s .one j +
          uVec1 s j * (blockUnitVec j q)ᴴ - blockUnitVec j q * (uVec1 s j)ᴴ) =
        (hankelMat a b s .one j * (blockShift j q)ᴴ - blockShift j q * hankelMat a b s .one j) -
          (uVec1 s j * (blockUnitVec j q)ᴴ - blockUnitVec j q * (uVec1 s j)ᴴ) by abel, h78,
      sub_self]
  have hu4 : uVec4 a s j * (blockUnitVec j q)ᴴ =
      uVec s j * (blockUnitVec j q)ᴴ - (a : ℂ) • (uVec1 s j * (blockUnitVec j q)ᴴ) := by
    rw [uVec4_eq_uVec_sub_smul_uVec1, Matrix.sub_mul, Matrix.smul_mul]
  rw [hankelMat_four_mul_conjTranspose_blockShift, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hHT, hu4]
  ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Remark `remA2` truncation relation :
`a v_j u_{1,j+1}ᴴ - H_{4,j} L_{1,j+1}ᴴ + (I - a T_j) \widetilde H_{1,j} L_{1,j+1}ᴴ = 0`. -/
theorem smul_blockUnitVec_mul_conjTranspose_uVec1_sub_hankelMat_four (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) (j : ℕ) :
    (a : ℂ) • (blockUnitVec j q * (uVec1 s (j + 1))ᴴ) -
      hankelMat a b s .four j * (blockShiftL1 (j + 1) q)ᴴ +
      (1 - (a : ℂ) • blockShift j q) * shiftedHankelMat a b s .one j *
        (blockShiftL1 (j + 1) q)ᴴ = 0 := by
  have h670 := congrArg Matrix.conjTranspose
    (smul_uVec_mul_conjTranspose_blockUnitVec_add_shiftedHankelMat_sub_hankelMat_four a b s j)
  rw [Matrix.conjTranspose_zero, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, RCLike.star_def, conj_ofReal,
    Matrix.conjTranspose_conjTranspose, (isHermitian_shiftedHankelMat a b s hs .one j).eq,
    (isHermitian_hankelMat a b s hs .four j).eq] at h670
  have hmul := congrArg (· * (blockShiftL1 (j + 1) q)ᴴ) h670
  rw [Matrix.zero_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc,
    ← Matrix.conjTranspose_mul (blockShiftL1 (j + 1) q), ← uVec1_eq_blockShiftL1_mul] at hmul
  rw [← hmul]; abel

/-- Remark `remA2` identity :
`u_{4,j} v_{j+1}ᴴ + a v_j u_{1,j+1}ᴴ - H_{4,j} L_{1,j+1}ᴴ +
(I - a T_j) L_{2,j+1}ᴴ H_{1,j+1} = 0`. -/
theorem uVec4_mul_conjTranspose_blockUnitVec_add_smul_sub_hankelMat_four (a b : ℝ)
    (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (hs : ∀ k, (s k).IsHermitian) (j : ℕ) :
    uVec4 a s j * (blockUnitVec (j + 1) q)ᴴ +
      (a : ℂ) • (blockUnitVec j q * (uVec1 s (j + 1))ᴴ) -
      hankelMat a b s .four j * (blockShiftL1 (j + 1) q)ᴴ +
      (1 - (a : ℂ) • blockShift j q) * (blockShiftL2 (j + 1) q)ᴴ *
        hankelMat a b s .one (j + 1) = 0 := by
  have h41 := smul_blockUnitVec_mul_conjTranspose_uVec1_sub_hankelMat_four a b s hs j
  have hV4 :=
    uVec_mul_conjTranspose_blockUnitVec_sub_shiftedHankelMat_mul_conjTranspose_blockShiftL1 a b s j
  have hHtL1 : shiftedHankelMat a b s .one j * (blockShiftL1 (j + 1) q)ᴴ =
      (blockShiftL2 (j + 1) q)ᴴ * hankelMat a b s .one (j + 1) +
        uVec s j * (blockUnitVec (j + 1) q)ᴴ := by
    rw [← sub_eq_zero,
      show shiftedHankelMat a b s .one j * (blockShiftL1 (j + 1) q)ᴴ - ((blockShiftL2 (j + 1) q)ᴴ *
          hankelMat a b s .one (j + 1) + uVec s j * (blockUnitVec (j + 1) q)ᴴ) =
        -(uVec s j * (blockUnitVec (j + 1) q)ᴴ - shiftedHankelMat a b s .one j *
          (blockShiftL1 (j + 1) q)ᴴ + (blockShiftL2 (j + 1) q)ᴴ *
          hankelMat a b s .one (j + 1)) by abel, hV4, neg_zero]
  rw [Matrix.mul_assoc (1 - (a : ℂ) • blockShift j q), hHtL1, Matrix.mul_add,
    ← Matrix.mul_assoc (1 - (a : ℂ) • blockShift j q) (uVec s j), ← uVec4_def,
    ← Matrix.mul_assoc (1 - (a : ℂ) • blockShift j q)] at h41
  rw [← h41]; abel

end Section3Identities

end Papers.arxiv_2210_00374
