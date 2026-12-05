module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Hofer, Gerhard Larcher, "The exact
   order of discrepancy for Levin's normal number in base 2", arXiv:2205.01566v2,
   https://arxiv.org/abs/2205.01566v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PascalMatrix
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Positivity

/-!
# Properties of the Binary Pascal Matrix for Levin's Normal Number

This module formalizes the binary Pascal matrix
$P = \bigl(\binom{i+j}{j} \bmod 2\bigr)_{i, j \ge 0}$, the regularity of its contiguous
initial-column submatrices $A_{k, t}$ over $\mathbb{Z}$ and $\mathrm{ZMod}\ 2$, and the
definitions, lemmas, corollaries, remarks, and propositions of Section 3 (`\label{sect_c}`) of
Roswitha Hofer and Gerhard Larcher, *The exact order of discrepancy for Levin's normal number in
base 2* (`arXiv:2205.01566`).

## Main declarations

- `Papers.«arxiv-2205.01566».pascalEntry`: entry $\binom{i+j}{j} \bmod 2$ of the Pascal matrix,
  together with `Papers.«arxiv-2205.01566».pascalEntry_symm`,
  `Papers.«arxiv-2205.01566».pascalEntry_two_pow_block`, and
  `Papers.«arxiv-2205.01566».pascalEntry_eq_zero_of_two_pow_le_add`.
- `Papers.«arxiv-2205.01566».pascalBlockInt`, `Papers.«arxiv-2205.01566».pascalBlockA`,
  `Papers.«arxiv-2205.01566».det_pascalBlockInt`,
  `Papers.«arxiv-2205.01566».det_choose_block_int`,
  `Papers.«arxiv-2205.01566».det_pascalBlockA`,
  `Papers.«arxiv-2205.01566».isUnit_pascalBlockA`,
  `Papers.«arxiv-2205.01566».isUnit_transpose_pascalBlockA`,
  `Papers.«arxiv-2205.01566».mulVec_pascalBlockA_eq_iff`,
  `Papers.«arxiv-2205.01566».vecMul_pascalBlockA_eq_iff`: unimodularity over $\mathbb{Z}$ and
  invertibility over $\mathrm{ZMod}\ 2$ of $A_{k, t}$.
- `Papers.«arxiv-2205.01566».pascalBlockB`, `Papers.«arxiv-2205.01566».pascalRowC`,
  `Papers.«arxiv-2205.01566».pascalRowD`, `Papers.«arxiv-2205.01566».xiVec`,
  `Papers.«arxiv-2205.01566».barZero`, `Papers.«arxiv-2205.01566».barOne`,
  `Papers.«arxiv-2205.01566».stackedBarVec`: auxiliary Pascal submatrices and block vectors.
- `Papers.«arxiv-2205.01566».sum_Icc_choose_modEq_two`,
  `Papers.«arxiv-2205.01566».sum_Icc_pascalEntry`: partial row sums of the Pascal matrix.
- `Papers.«arxiv-2205.01566».pascalMatrixDm`,
  `Papers.«arxiv-2205.01566».card_Ico_col_eq_card_col_pascalMatrixDm`,
  `Papers.«arxiv-2205.01566».card_Ico_col_mod_two_eq_card_col_pascalMatrixDm`,
  `Papers.«arxiv-2205.01566».sum_card_col_ones_pascalMatrixDm`,
  `Papers.«arxiv-2205.01566».card_ones_pascalMatrixDm`,
  `Papers.«arxiv-2205.01566».relOnes_pascalMatrixDm`,
  `Papers.«arxiv-2205.01566».card_filter_Ico_choose_add_one_zmod_eq_one`,
  `Papers.«arxiv-2205.01566».card_filter_Ico_choose_add_one_eq_one`: exact count and density
  of $1$s in the submatrix $D_m$.
- `Papers.«arxiv-2205.01566».sum_pascalEntry_eight_block`,
  `Papers.«arxiv-2205.01566».dotProduct_pascalRowC_stackedBarVec`,
  `Papers.«arxiv-2205.01566».dotProduct_pascalRowC_eight_mul_add_stackedBarVec`: 8-block inner
  product identities for rows of $P$.
- `Papers.«arxiv-2205.01566».sum_choose_mul_choose_zmod_two`,
  `Papers.«arxiv-2205.01566».sum_choose_mul_choose_modEq_two`,
  `Papers.«arxiv-2205.01566».sum_range_succ_choose_mul_choose_modEq_zero`,
  `Papers.«arxiv-2205.01566».sum_range_succ_choose_mul_choose_zmod_two_eq_zero`,
  `Papers.«arxiv-2205.01566».sum_range_choose_mul_choose_modEq_of_lt`,
  `Papers.«arxiv-2205.01566».sum_range_choose_mul_choose_zmod_two_of_lt`,
  `Papers.«arxiv-2205.01566».sum_range_choose_mul_choose_modEq`,
  `Papers.«arxiv-2205.01566».sum_range_choose_mul_choose_zmod_two`: binomial convolution
  identities modulo $2$.
- `Papers.«arxiv-2205.01566».pascalRowC_eq_xiVec_vecMul_pascalBlockA`,
  `Papers.«arxiv-2205.01566».pascalRowD_eq_xiVec_vecMul_pascalBlockB_add`,
  `Papers.«arxiv-2205.01566».xiVec_last_of_odd`,
  `Papers.«arxiv-2205.01566».pascalRowC_vecMul_inv_pascalBlockA`,
  `Papers.«arxiv-2205.01566».schur_pascalRowD_dotProduct_stackedBarVec`,
  `Papers.«arxiv-2205.01566».schur_pascalRowD_dotProduct_stackedBarVec_of_le`,
  `Papers.«arxiv-2205.01566».dotProduct_pascalRowC_add_pascalRowD_of_mulVec_eq`: row-dependence
  identities and Schur-complement inner products for $P$.

## Source correspondence

- Section 2 (`\label{sect_b}`), lines 182–192, 248, 252–258: definition, $2^m \times 2^m$ block
  self-similarity, and submatrix regularity of the Pascal matrix $P$.
- Section 3 (`\label{sect_c}`), lines 326–487: submatrices $A_{k, t}$, $B_{k, t}$, row vectors
  $c_{k+t, t}$, $d_{k+t, t}$, $\xi_t$, stacked 8-block vectors, and `\label{lem:1a}`,
  `\label{lem:1b}`, `\label{lem:1c}`, `\label{lem_c}`, `\label{lem_d}`, `\label{cor_b}`,
  `\label{rem_a}`, `\label{prop_a}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_01566

open scoped Matrix

/-! ### Binary Lucas prime-power congruences and Pascal matrix entries -/

private lemma choose_modEq_choose_mod_two_pow_mul_choose_div_two_pow (m n k : ℕ) :
    n.choose k ≡ (n % 2 ^ m).choose (k % 2 ^ m) * (n / 2 ^ m).choose (k / 2 ^ m) [MOD 2] := by
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction m generalizing n k with
  | zero =>
    simp only [pow_zero, Nat.mod_one, Nat.div_one, Nat.choose_zero_right, one_mul]
    rfl
  | succ m ih =>
    have h1 := ih n k
    have h2 : (n / 2 ^ m).choose (k / 2 ^ m) ≡
        (n / 2 ^ m % 2).choose (k / 2 ^ m % 2) *
          (n / 2 ^ m / 2).choose (k / 2 ^ m / 2) [MOD 2] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have h3 := ih (n % 2 ^ (m + 1)) (k % 2 ^ (m + 1))
    rw [pow_succ, Nat.mod_mul_right_mod, Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self] at h3
    have hdiv_n : n / 2 ^ m / 2 = n / 2 ^ (m + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    have hdiv_k : k / 2 ^ m / 2 = k / 2 ^ (m + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    rw [hdiv_n, hdiv_k] at h2
    calc n.choose k
        ≡ (n % 2 ^ m).choose (k % 2 ^ m) * (n / 2 ^ m).choose (k / 2 ^ m) [MOD 2] := h1
      _ ≡ (n % 2 ^ m).choose (k % 2 ^ m) *
          ((n / 2 ^ m % 2).choose (k / 2 ^ m % 2) *
            (n / 2 ^ (m + 1)).choose (k / 2 ^ (m + 1))) [MOD 2] := h2.mul_left _
      _ = ((n % 2 ^ m).choose (k % 2 ^ m) * (n / 2 ^ m % 2).choose (k / 2 ^ m % 2)) *
            (n / 2 ^ (m + 1)).choose (k / 2 ^ (m + 1)) := by ring
      _ ≡ (n % 2 ^ (m + 1)).choose (k % 2 ^ (m + 1)) *
            (n / 2 ^ (m + 1)).choose (k / 2 ^ (m + 1)) [MOD 2] := h3.symm.mul_right _

private lemma choose_zmod_two_eq_mul_two_pow (m n k : ℕ) :
    (n.choose k : ZMod 2) =
      ((n % 2 ^ m).choose (k % 2 ^ m) : ZMod 2) *
        ((n / 2 ^ m).choose (k / 2 ^ m) : ZMod 2) := by
  have h := choose_modEq_choose_mod_two_pow_mul_choose_div_two_pow m n k
  have hz : (n.choose k : ZMod 2) =
      (((n % 2 ^ m).choose (k % 2 ^ m) * (n / 2 ^ m).choose (k / 2 ^ m) : ℕ) : ZMod 2) :=
    (ZMod.natCast_eq_natCast_iff _ _ 2).mpr h
  simpa using hz

private lemma choose_zmod_two_mod_two_pow_of_lt {m k : ℕ} (n : ℕ) (hk : k < 2 ^ m) :
    (n.choose k : ZMod 2) = ((n % 2 ^ m).choose k : ZMod 2) := by
  rw [choose_zmod_two_eq_mul_two_pow m n k, Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk]
  simp

/-- The $(i, j)$ entry $\binom{i+j}{j} \bmod 2$ of the infinite binary Pascal matrix $P$ over
$\mathrm{ZMod}\ 2$, realized via `Matrix.symmPascalInf`. -/
abbrev pascalEntry (i j : ℕ) : ZMod 2 :=
  Matrix.symmPascalInf (ZMod 2) i j

theorem pascalEntry_def (i j : ℕ) :
    pascalEntry i j = Matrix.symmPascalInf (ZMod 2) i j :=
  rfl

private lemma pascalEntry_eq_choose (i j : ℕ) :
    pascalEntry i j = ((i + j).choose j : ZMod 2) := by
  simp only [pascalEntry, Matrix.symmPascalInf_apply]
  rw [Nat.choose_symm_add]

theorem pascalEntry_zero_left (j : ℕ) : pascalEntry 0 j = 1 := by
  simp [pascalEntry, Matrix.symmPascalInf_apply]

theorem pascalEntry_zero_right (i : ℕ) : pascalEntry i 0 = 1 := by
  simp [pascalEntry, Matrix.symmPascalInf_apply]

/-- Symmetry of the Pascal matrix: $p_{i, j} = p_{j, i}$. -/
theorem pascalEntry_symm (i j : ℕ) : pascalEntry i j = pascalEntry j i := by
  simp only [pascalEntry, Matrix.symmPascalInf_apply]
  rw [add_comm i j, Nat.choose_symm_add]

/-- Below the anti-diagonal of the upper-left $2^m \times 2^m$ block of $P$, every entry
vanishes: if $i, j < 2^m$ and $2^m \le i + j$, then $p_{i, j} = 0$. -/
theorem pascalEntry_eq_zero_of_two_pow_le_add {m i j : ℕ}
    (hi : i < 2 ^ m) (hj : j < 2 ^ m) (hij : 2 ^ m ≤ i + j) :
    pascalEntry i j = 0 := by
  rw [pascalEntry_eq_choose, choose_zmod_two_mod_two_pow_of_lt (i + j) hj]
  have hmod : (i + j) % 2 ^ m = i + j - 2 ^ m := by
    rw [Nat.mod_eq_sub_mod hij]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod, Nat.choose_eq_zero_of_lt (by omega)]
  simp

/-- Top-right block of the $2^{m+1} \times 2^{m+1}$ Pascal submatrix: for $i, j < 2^m$,
$p_{i, 2^m + j} = p_{i, j}$. -/
theorem pascalEntry_add_two_pow_right {m i j : ℕ} (hi : i < 2 ^ m) (hj : j < 2 ^ m) :
    pascalEntry i (2 ^ m + j) = pascalEntry i j := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  rw [pascalEntry_eq_choose, show i + (2 ^ m + j) = 2 ^ m + (i + j) by ring,
    choose_zmod_two_eq_mul_two_pow m (2 ^ m + (i + j)) (2 ^ m + j)]
  have hmod1 : (2 ^ m + (i + j)) % 2 ^ m = (i + j) % 2 ^ m := Nat.add_mod_left _ _
  have hmod2 : (2 ^ m + j) % 2 ^ m = j := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  have hdiv2 : (2 ^ m + j) / 2 ^ m = 1 := by
    rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hj]
  rw [hmod1, hmod2, hdiv2]
  by_cases hij : i + j < 2 ^ m
  · have hdiv1 : (2 ^ m + (i + j)) / 2 ^ m = 1 := by
      rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hij]
    rw [Nat.mod_eq_of_lt hij, hdiv1, ← Nat.choose_symm_add]
    simp
  · push Not at hij
    have hlt : (i + j) % 2 ^ m < j := by
      rw [Nat.mod_eq_sub_mod hij, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [Nat.choose_eq_zero_of_lt hlt, pascalEntry_eq_zero_of_two_pow_le_add hi hj hij]
    simp

/-- Bottom-left block of the $2^{m+1} \times 2^{m+1}$ Pascal submatrix: for $i, j < 2^m$,
$p_{2^m + i, j} = p_{i, j}$. -/
theorem pascalEntry_add_two_pow_left {m i j : ℕ} (hi : i < 2 ^ m) (hj : j < 2 ^ m) :
    pascalEntry (2 ^ m + i) j = pascalEntry i j := by
  rw [pascalEntry_symm, pascalEntry_add_two_pow_right hj hi, pascalEntry_symm]

/-- Bottom-right block of the $2^{m+1} \times 2^{m+1}$ Pascal submatrix: for $i, j < 2^m$,
$p_{2^m + i, 2^m + j} = 0$. -/
theorem pascalEntry_add_two_pow_both {m i j : ℕ} (hi : i < 2 ^ m) (hj : j < 2 ^ m) :
    pascalEntry (2 ^ m + i) (2 ^ m + j) = 0 := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  rw [pascalEntry_eq_choose, show 2 ^ m + i + (2 ^ m + j) = 2 * 2 ^ m + (i + j) by ring,
    choose_zmod_two_eq_mul_two_pow m (2 * 2 ^ m + (i + j)) (2 ^ m + j)]
  have hmod1 : (2 * 2 ^ m + (i + j)) % 2 ^ m = (i + j) % 2 ^ m := by
    rw [add_comm, Nat.add_mul_mod_self_right]
  have hmod2 : (2 ^ m + j) % 2 ^ m = j := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  have hdiv2 : (2 ^ m + j) / 2 ^ m = 1 := by
    rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hj]
  rw [hmod1, hmod2, hdiv2]
  by_cases hij : i + j < 2 ^ m
  · have hdiv1 : (2 * 2 ^ m + (i + j)) / 2 ^ m = 2 := by
      rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hij, zero_add]
    rw [hdiv1]
    have h2 : ((2 : ℕ).choose 1 : ZMod 2) = 0 := by decide
    rw [h2, mul_zero]
  · push Not at hij
    have hlt : (i + j) % 2 ^ m < j := by
      rw [Nat.mod_eq_sub_mod hij, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

/-- Self-similarity block decomposition
$A_{m+1} = \begin{pmatrix} A_m & A_m \\ A_m & 0 \end{pmatrix}$ of the Pascal matrix for
$i, j < 2^m$. -/
theorem pascalEntry_two_pow_block {m i j : ℕ} (hi : i < 2 ^ m) (hj : j < 2 ^ m) :
    (pascalEntry i j, pascalEntry i (2 ^ m + j),
      pascalEntry (2 ^ m + i) j, pascalEntry (2 ^ m + i) (2 ^ m + j)) =
    (pascalEntry i j, pascalEntry i j, pascalEntry i j, 0) := by
  rw [pascalEntry_add_two_pow_right hi hj, pascalEntry_add_two_pow_left hi hj,
    pascalEntry_add_two_pow_both hi hj]

/-! ### Contiguous initial-column Pascal submatrices $A_{k, t}$ and invertibility -/

/-- The $t \times t$ integer Pascal submatrix
$\bigl(\binom{k + r + u}{u}\bigr)_{0 \le r, u < t}$. -/
def pascalBlockInt (k t : ℕ) : Matrix (Fin t) (Fin t) ℤ :=
  Matrix.of fun r u ↦ ((k + r.val + u.val).choose u.val : ℤ)

theorem pascalBlockInt_def (k t : ℕ) :
    pascalBlockInt k t = Matrix.of fun r u ↦ ((k + r.val + u.val).choose u.val : ℤ) :=
  rfl

@[simp, grind =]
theorem pascalBlockInt_apply (k t : ℕ) (r u : Fin t) :
    pascalBlockInt k t r u = ((k + r.val + u.val).choose u.val : ℤ) :=
  rfl

private def rowDiffMatrix (t : ℕ) : Matrix (Fin (t + 1)) (Fin (t + 1)) ℤ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if j.val + 1 = i.val then -1
    else 0

private lemma det_rowDiffMatrix (t : ℕ) : (rowDiffMatrix t).det = 1 := by
  have hlow : (rowDiffMatrix t).IsLowerTriangular := by
    intro i j hij
    have hij_val : i.val < j.val := hij
    simp only [rowDiffMatrix, Matrix.of_apply]
    split_ifs with h1 h2
    · subst h1; exact absurd hij_val (lt_irrefl _)
    · omega
    · rfl
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  simp [rowDiffMatrix]

private lemma rowDiffMatrix_mul_pascalBlockInt_zero_zero (k t : ℕ) :
    (rowDiffMatrix t * pascalBlockInt k (t + 1)) 0 0 = 1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp [rowDiffMatrix]
  · intro s _ hs0
    simp [rowDiffMatrix, hs0.symm]
  · simp

private lemma rowDiffMatrix_mul_pascalBlockInt_succ_apply
    (k t : ℕ) (r : Fin t) (j : Fin (t + 1)) :
    (rowDiffMatrix t * pascalBlockInt k (t + 1)) r.succ j =
      pascalBlockInt k (t + 1) r.succ j - pascalBlockInt k (t + 1) r.castSucc j := by
  rw [Matrix.mul_apply]
  have hne : r.castSucc ≠ r.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have hsum : ∀ s : Fin (t + 1), s ≠ r.succ → s ≠ r.castSucc →
      rowDiffMatrix t r.succ s * pascalBlockInt k (t + 1) s j = 0 := by
    intro s hs1 hs2
    have hv2 : s.val ≠ r.val := fun h ↦ hs2 (Fin.ext h)
    have hL : rowDiffMatrix t r.succ s = 0 := by
      simp [rowDiffMatrix, hs1.symm, hv2]
    rw [hL, zero_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r.succ),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase r.succ).erase r.castSucc,
      rowDiffMatrix t r.succ x * pascalBlockInt k (t + 1) x j = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [Finset.mem_erase] at hx
    exact hsum x hx.2.1 hx.1
  rw [hrest, add_zero]
  have h1 : rowDiffMatrix t r.succ r.succ = 1 := by simp [rowDiffMatrix]
  have h2 : rowDiffMatrix t r.succ r.castSucc = -1 := by
    simp [rowDiffMatrix, hne.symm]
  rw [h1, h2]
  ring

/-- Every contiguous $t \times t$ initial-column Pascal submatrix has determinant $1$ over
$\mathbb{Z}$. -/
theorem det_pascalBlockInt (k t : ℕ) : (pascalBlockInt k t).det = 1 := by
  induction t generalizing k with
  | zero => simp [pascalBlockInt]
  | succ t ih =>
    let N := rowDiffMatrix t * pascalBlockInt k (t + 1)
    have hdetN : N.det = (pascalBlockInt k (t + 1)).det := by
      simp [N, Matrix.det_mul, det_rowDiffMatrix]
    rw [← hdetN, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have h00 : N 0 0 = 1 := rowDiffMatrix_mul_pascalBlockInt_zero_zero k t
    have hcol0 : ∀ r : Fin t, N r.succ 0 = 0 := by
      intro r
      simp [N, rowDiffMatrix_mul_pascalBlockInt_succ_apply]
    have hsub : N.submatrix Fin.succ Fin.succ = pascalBlockInt (k + 1) t := by
      ext r u
      simp only [Matrix.submatrix_apply, N,
        rowDiffMatrix_mul_pascalBlockInt_succ_apply, pascalBlockInt_apply,
        Fin.val_succ, Fin.val_castSucc]
      have htop1 : k + (r.val + 1) + (u.val + 1) = (k + 1 + r.val + u.val) + 1 := by ring
      have htop2 : k + r.val + (u.val + 1) = k + 1 + r.val + u.val := by ring
      rw [htop1, htop2, Nat.choose_succ_succ]
      push_cast
      ring
    simp [h00, hcol0, hsub, ih (k + 1)]

/-- Inline-matrix form of `det_pascalBlockInt`: the $t \times t$ integer matrix
$\bigl(\binom{k + r + u}{u}\bigr)_{0 \le r, u < t}$ has determinant $1$ for all
$k, t \in \mathbb{N}$. -/
theorem det_choose_block_int (k t : ℕ) :
    (Matrix.of fun (r u : Fin t) ↦ ((k + r.val + u.val).choose u.val : ℤ)).det = 1 :=
  det_pascalBlockInt k t

/-- The $t \times t$ binary Pascal submatrix $A_{k, t} = (p_{k + r, u})_{0 \le r, u < t}$ over
$\mathrm{ZMod}\ 2$. -/
def pascalBlockA (k t : ℕ) : Matrix (Fin t) (Fin t) (ZMod 2) :=
  Matrix.of fun r u ↦ pascalEntry (k + r.val) u.val

theorem pascalBlockA_def (k t : ℕ) :
    pascalBlockA k t = Matrix.of fun r u ↦ pascalEntry (k + r.val) u.val :=
  rfl

@[simp, grind =]
theorem pascalBlockA_apply (k t : ℕ) (r u : Fin t) :
    pascalBlockA k t r u = pascalEntry (k + r.val) u.val :=
  rfl

/-- Every contiguous $t \times t$ initial-column submatrix $A_{k, t}$ of $P$ has determinant $1$
over $\mathrm{ZMod}\ 2$. -/
theorem det_pascalBlockA (k t : ℕ) : (pascalBlockA k t).det = 1 := by
  have hmap : (Int.castRingHom (ZMod 2)).mapMatrix (pascalBlockInt k t) = pascalBlockA k t := by
    ext r u
    simp [pascalBlockInt, pascalBlockA, Nat.choose_symm_add]
  rw [← hmap, ← RingHom.map_det, det_pascalBlockInt, map_one]

/-- Every contiguous $t \times t$ initial-column submatrix $A_{k, t}$ is invertible over
$\mathrm{ZMod}\ 2$. -/
theorem isUnit_pascalBlockA (k t : ℕ) : IsUnit (pascalBlockA k t) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by simp [det_pascalBlockA])

@[simp]
theorem pascalBlockA_mul_inv (k t : ℕ) :
    pascalBlockA k t * (pascalBlockA k t)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (by simp [det_pascalBlockA])

@[simp]
theorem inv_mul_pascalBlockA (k t : ℕ) :
    (pascalBlockA k t)⁻¹ * pascalBlockA k t = 1 :=
  Matrix.nonsing_inv_mul _ (by simp [det_pascalBlockA])

/-- The transpose $A_{k, t}^{\mathsf{T}} = (p_{r, k + u})_{0 \le r, u < t}$ is invertible over
$\mathrm{ZMod}\ 2$. -/
theorem isUnit_transpose_pascalBlockA (k t : ℕ) : IsUnit (pascalBlockA k t)ᵀ :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by simp [Matrix.det_transpose, det_pascalBlockA])

/-- By symmetry of $P$, the transpose of $A_{k, t}$ is the contiguous initial-row submatrix
$(p_{r, k + u})_{0 \le r, u < t}$. -/
theorem pascalBlockA_transpose_eq (k t : ℕ) :
    (pascalBlockA k t)ᵀ = Matrix.of fun (r u : Fin t) ↦ pascalEntry r.val (k + u.val) := by
  ext r u
  simp only [Matrix.transpose_apply, pascalBlockA_apply, Matrix.of_apply]
  exact pascalEntry_symm _ _

/-- Unique solvability of the column-vector linear system $A_{k, t} x = y$ over
$\mathrm{ZMod}\ 2$. -/
theorem mulVec_pascalBlockA_eq_iff (k t : ℕ) (x y : Fin t → ZMod 2) :
    pascalBlockA k t *ᵥ x = y ↔ x = (pascalBlockA k t)⁻¹ *ᵥ y := by
  constructor
  · rintro rfl
    rw [Matrix.mulVec_mulVec, inv_mul_pascalBlockA, Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, pascalBlockA_mul_inv, Matrix.one_mulVec]

/-- Unique solvability of the row-vector linear system $x A_{k, t} = y$ over $\mathrm{ZMod}\ 2$. -/
theorem vecMul_pascalBlockA_eq_iff (k t : ℕ) (x y : Fin t → ZMod 2) :
    Matrix.vecMul x (pascalBlockA k t) = y ↔ x = Matrix.vecMul y (pascalBlockA k t)⁻¹ := by
  constructor
  · rintro rfl
    rw [Matrix.vecMul_vecMul, pascalBlockA_mul_inv, Matrix.vecMul_one]
  · rintro rfl
    rw [Matrix.vecMul_vecMul, inv_mul_pascalBlockA, Matrix.vecMul_one]

/-- Unique solvability of the transposed linear system $A_{k, t}^{\mathsf{T}} x = y$ over
$\mathrm{ZMod}\ 2$. -/
theorem mulVec_transpose_pascalBlockA_eq_iff (k t : ℕ) (x y : Fin t → ZMod 2) :
    (pascalBlockA k t)ᵀ *ᵥ x = y ↔ x = ((pascalBlockA k t)ᵀ)⁻¹ *ᵥ y := by
  have hdet : IsUnit (pascalBlockA k t)ᵀ.det := by
    simp [Matrix.det_transpose, det_pascalBlockA]
  constructor
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-! ### Auxiliary submatrices and stacked 8-block vectors -/

/-- The $t \times (2^m - t)$ Pascal submatrix
$B_{k, t} = (p_{k + r, t + u})_{0 \le r < t,\, 0 \le u < 2^m - t}$ over $\mathrm{ZMod}\ 2$. -/
def pascalBlockB (m k t : ℕ) : Matrix (Fin t) (Fin (2 ^ m - t)) (ZMod 2) :=
  Matrix.of fun r u ↦ pascalEntry (k + r.val) (t + u.val)

theorem pascalBlockB_def (m k t : ℕ) :
    pascalBlockB m k t = Matrix.of fun r u ↦ pascalEntry (k + r.val) (t + u.val) :=
  rfl

@[simp, grind =]
theorem pascalBlockB_apply (m k t : ℕ) (r : Fin t) (u : Fin (2 ^ m - t)) :
    pascalBlockB m k t r u = pascalEntry (k + r.val) (t + u.val) :=
  rfl

/-- Initial row segment $c_{r, s} = (p_{r, 0}, \dots, p_{r, s - 1})$ of row $r$ of $P$. -/
def pascalRowC (r s : ℕ) : Fin s → ZMod 2 :=
  fun u ↦ pascalEntry r u.val

theorem pascalRowC_def (r s : ℕ) :
    pascalRowC r s = fun u ↦ pascalEntry r u.val :=
  rfl

@[simp, grind =]
theorem pascalRowC_apply (r s : ℕ) (u : Fin s) :
    pascalRowC r s u = pascalEntry r u.val :=
  rfl

/-- Complementary row segment $d_{r, t} = (p_{r, t}, \dots, p_{r, 2^m - 1})$ of row $r$ of $P$. -/
def pascalRowD (m r t : ℕ) : Fin (2 ^ m - t) → ZMod 2 :=
  fun u ↦ pascalEntry r (t + u.val)

theorem pascalRowD_def (m r t : ℕ) :
    pascalRowD m r t = fun u ↦ pascalEntry r (t + u.val) :=
  rfl

@[simp, grind =]
theorem pascalRowD_apply (m r t : ℕ) (u : Fin (2 ^ m - t)) :
    pascalRowD m r t u = pascalEntry r (t + u.val) :=
  rfl

/-- Row vector $\xi_t = \bigl(\binom{t}{0}, \binom{t}{1}, \dots, \binom{t}{t - 1}\bigr) \bmod 2$. -/
def xiVec (t : ℕ) : Fin t → ZMod 2 :=
  fun j ↦ (t.choose j.val : ZMod 2)

theorem xiVec_def (t : ℕ) :
    xiVec t = fun j ↦ (t.choose j.val : ZMod 2) :=
  rfl

@[simp, grind =]
theorem xiVec_apply (t : ℕ) (j : Fin t) :
    xiVec t j = (t.choose j.val : ZMod 2) :=
  rfl

/-- Zero 8-block vector $\overline{0} = (0, 0, 0, 0, 0, 0, 0, 0)$ over $\mathrm{ZMod}\ 2$. -/
def barZero : Fin 8 → ZMod 2 := 0

theorem barZero_def : barZero = 0 := rfl

@[simp, grind =]
theorem barZero_apply (r : Fin 8) : barZero r = 0 := rfl

/-- Unit-head 8-block vector $\overline{1} = (1, 0, 0, 0, 0, 0, 0, 0)$ over $\mathrm{ZMod}\ 2$. -/
def barOne : Fin 8 → ZMod 2 :=
  fun r ↦ if r.val = 0 then 1 else 0

theorem barOne_def :
    barOne = fun r ↦ if r.val = 0 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem barOne_apply (r : Fin 8) :
    barOne r = if r.val = 0 then 1 else 0 :=
  rfl

/-- Vector of length `len` formed by stacking one $\overline{0}$ block, $v$ consecutive
$\overline{1}$ blocks, and trailing zeros. -/
def stackedBarVec (len v : ℕ) : Fin len → ZMod 2 :=
  fun j ↦ if j.val % 8 = 0 ∧ 1 ≤ j.val / 8 ∧ j.val / 8 ≤ v then 1 else 0

theorem stackedBarVec_def (len v : ℕ) :
    stackedBarVec len v =
      fun j ↦ if j.val % 8 = 0 ∧ 1 ≤ j.val / 8 ∧ j.val / 8 ≤ v then 1 else 0 :=
  rfl

@[simp, grind =]
theorem stackedBarVec_apply (len v : ℕ) (j : Fin len) :
    stackedBarVec len v j =
      if j.val % 8 = 0 ∧ 1 ≤ j.val / 8 ∧ j.val / 8 ≤ v then 1 else 0 :=
  rfl

/-- When `8 * (v + 1) ≤ len`, the initial 8-block (`0..7`) of `stackedBarVec len v` equals
`barZero`. -/
theorem stackedBarVec_block_zero {len v : ℕ} (hlen : 8 * (v + 1) ≤ len) (r : Fin 8) :
    stackedBarVec len v ⟨r.val, by omega⟩ = barZero r := by
  have hdiv : r.val / 8 = 0 := Nat.div_eq_of_lt r.isLt
  simp [stackedBarVec, barZero, hdiv]

/-- When `8 * (v + 1) ≤ len`, each 8-block `s` with `1 ≤ s ≤ v` (`8 * s .. 8 * s + 7`) of
`stackedBarVec len v` equals `barOne`. -/
theorem stackedBarVec_block_barOne {len v s : ℕ} (hlen : 8 * (v + 1) ≤ len)
    (hs1 : 1 ≤ s) (hsv : s ≤ v) (r : Fin 8) :
    stackedBarVec len v ⟨8 * s + r.val, by omega⟩ = barOne r := by
  have hmod : (8 * s + r.val) % 8 = r.val := by omega
  have hdiv : (8 * s + r.val) / 8 = s := by omega
  simp [stackedBarVec, barOne, hmod, hdiv, hs1, hsv]

/-- Every entry of `stackedBarVec len v` at index `j ≥ 8 * (v + 1)` vanishes. -/
theorem stackedBarVec_eq_zero_of_ge {len v : ℕ} (j : Fin len) (hj : 8 * (v + 1) ≤ j.val) :
    stackedBarVec len v j = 0 := by
  have hnot : ¬ j.val / 8 ≤ v := by omega
  simp [stackedBarVec, hnot]

/-! ### Partial row sums of the Pascal matrix -/

private lemma sum_range_succ_choose_add (i u : ℕ) :
    ∑ j ∈ Finset.range (u + 1), (i + j).choose j = (i + 1 + u).choose u := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Finset.sum_range_succ, ih,
      show i + (u + 1) = i + 1 + u by ring,
      show i + 1 + (u + 1) = (i + 1 + u) + 1 by ring,
      Nat.choose_succ_succ]

/-- For all $i, u \in \mathbb{N}$,
$\sum_{j = 1}^u \binom{i + j}{j} \equiv \binom{i + 1 + u}{u} + 1 \pmod{2}$. -/
theorem sum_Icc_choose_modEq_two (i u : ℕ) :
    ∑ j ∈ Finset.Icc 1 u, (i + j).choose j ≡ (i + 1 + u).choose u + 1 [MOD 2] := by
  have hsplit : Finset.range (u + 1) = insert 0 (Finset.Icc 1 u) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 u := by simp
  have hsum := sum_range_succ_choose_add i u
  rw [hsplit, Finset.sum_insert h0, add_zero, Nat.choose_zero_right] at hsum
  have heq : (i + 1 + u).choose u + 1 = (∑ j ∈ Finset.Icc 1 u, (i + j).choose j) + 2 := by
    omega
  rw [heq]
  exact (Nat.add_modEq_right).symm

/-- In $\mathrm{ZMod}\ 2$, $\sum_{j = 1}^u p_{i, j} = \binom{i + 1 + u}{u} + 1$ for all
$i, u \in \mathbb{N}$. -/
theorem sum_Icc_pascalEntry (i u : ℕ) :
    ∑ j ∈ Finset.Icc 1 u, pascalEntry i j = ((i + 1 + u).choose u : ZMod 2) + 1 := by
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ 2).mpr (sum_Icc_choose_modEq_two i u)
  simp_rw [pascalEntry_eq_choose]
  simpa using hmod

/-! ### Density of ones in the submatrix $D_m$ -/

/-- The $(14 \cdot 2^{m - 7}) \times 2^{m - 7}$ binary matrix $D_m$ with $(r, j)$ entry
$\binom{(2^{m - 3} - 14 \cdot 2^{m - 7} + r) + 1 + j}{j} + 1 \bmod 2$. -/
def pascalMatrixDm (m : ℕ) : Matrix (Fin (14 * 2 ^ (m - 7))) (Fin (2 ^ (m - 7))) (ZMod 2) :=
  Matrix.of fun r j ↦
    (((2 ^ (m - 3) - 14 * 2 ^ (m - 7) + r.val) + 1 + j.val).choose j.val : ZMod 2) + 1

theorem pascalMatrixDm_def (m : ℕ) :
    pascalMatrixDm m = Matrix.of fun r j ↦
      (((2 ^ (m - 3) - 14 * 2 ^ (m - 7) + r.val) + 1 + j.val).choose j.val : ZMod 2) + 1 :=
  rfl

@[simp, grind =]
theorem pascalMatrixDm_apply (m : ℕ) (r : Fin (14 * 2 ^ (m - 7))) (j : Fin (2 ^ (m - 7))) :
    pascalMatrixDm m r j =
      (((2 ^ (m - 3) - 14 * 2 ^ (m - 7) + r.val) + 1 + j.val).choose j.val : ZMod 2) + 1 :=
  rfl

private lemma zmod_two_mul_eq_one_iff :
    ∀ a b : ZMod 2, a * b = 1 ↔ a = 1 ∧ b = 1 := by
  decide

private lemma zmod_two_add_one_eq_one_iff :
    ∀ a : ZMod 2, a + 1 = 1 ↔ a ≠ 1 := by
  decide

private lemma card_choose_eq_one_two_pow (r : ℕ) :
    ((Finset.range (2 ^ r) ×ˢ Finset.range (2 ^ r)).filter
      fun p ↦ (p.1.choose p.2 : ZMod 2) = 1).card = 3 ^ r := by
  induction r with
  | zero => decide
  | succ r ih =>
    let S := fun n ↦
      (Finset.range n ×ˢ Finset.range n).filter fun p ↦ (p.1.choose p.2 : ZMod 2) = 1
    have hS0 : (S 2).card = 3 := by decide
    have hbij : (S (2 ^ (r + 1))).card = (S 2 ×ˢ S (2 ^ r)).card := by
      refine Finset.card_bij (fun p _ ↦ ((p.1 % 2, p.2 % 2), (p.1 / 2, p.2 / 2))) ?_ ?_ ?_
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        rcases hp with ⟨⟨hp1, hp2⟩, hchoose⟩
        rw [pow_succ'] at hp1 hp2
        rw [choose_zmod_two_eq_mul_two_pow 1 p.1 p.2, pow_one,
          zmod_two_mul_eq_one_iff] at hchoose
        exact ⟨⟨⟨by omega, by omega⟩, hchoose.1⟩, ⟨⟨by omega, by omega⟩, hchoose.2⟩⟩
      · intro p _ q _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨⟨hm1, hm2⟩, ⟨hd1, hd2⟩⟩
        exact Prod.ext (by omega) (by omega)
      · rintro ⟨⟨u0, j0⟩, ⟨u1, j1⟩⟩ hmem
        simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hmem
        rcases hmem with ⟨⟨⟨hu0, hj0⟩, hc0⟩, ⟨⟨hu1, hj1⟩, hc1⟩⟩
        refine ⟨(2 * u1 + u0, 2 * j1 + j0), ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          refine ⟨⟨by rw [pow_succ']; omega, by rw [pow_succ']; omega⟩, ?_⟩
          rw [choose_zmod_two_eq_mul_two_pow 1 (2 * u1 + u0) (2 * j1 + j0), pow_one]
          have hm_u : (2 * u1 + u0) % 2 = u0 := by omega
          have hm_j : (2 * j1 + j0) % 2 = j0 := by omega
          have hd_u : (2 * u1 + u0) / 2 = u1 := by omega
          have hd_j : (2 * j1 + j0) / 2 = j1 := by omega
          rw [hm_u, hm_j, hd_u, hd_j, hc0, hc1, mul_one]
        · simp only [Prod.mk.injEq]
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    change (S (2 ^ (r + 1))).card = 3 ^ (r + 1)
    rw [hbij, Finset.card_product, hS0, ih, pow_succ']

private lemma card_choose_add_one_eq_one_two_pow (r : ℕ) :
    ((Finset.range (2 ^ r) ×ˢ Finset.range (2 ^ r)).filter
      fun p ↦ (p.1.choose p.2 : ZMod 2) + 1 = 1).card = 4 ^ r - 3 ^ r := by
  have hcongr :
      ((Finset.range (2 ^ r) ×ˢ Finset.range (2 ^ r)).filter
        fun p ↦ (p.1.choose p.2 : ZMod 2) + 1 = 1) =
      ((Finset.range (2 ^ r) ×ˢ Finset.range (2 ^ r)).filter
        fun p ↦ ¬ (p.1.choose p.2 : ZMod 2) = 1) := by
    refine Finset.filter_congr fun p _ ↦ ?_
    exact zmod_two_add_one_eq_one_iff _
  rw [hcongr]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.range (2 ^ r) ×ˢ Finset.range (2 ^ r))
    (fun p ↦ (p.1.choose p.2 : ZMod 2) = 1)
  have htot : (Finset.range (2 ^ r) ×ˢ Finset.range (2 ^ r)).card = 4 ^ r := by
    simp [← mul_pow]
  rw [card_choose_eq_one_two_pow r, htot] at hpart
  omega

private lemma card_filter_add_mod_range {N : ℕ} (hN : 0 < N) (c : ℕ)
    (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range N).filter fun t ↦ P ((t + c) % N)).card =
      ((Finset.range N).filter P).card := by
  refine Finset.card_bij (fun t _ ↦ (t + c) % N) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
    exact ⟨Nat.mod_lt _ hN, ht.2⟩
  · intro t1 ht1 t2 ht2 heq
    simp only [Finset.mem_filter, Finset.mem_range] at ht1 ht2
    have hm : t1 + c ≡ t2 + c [MOD N] := heq
    have ht : t1 ≡ t2 [MOD N] := hm.add_right_cancel' c
    simpa [Nat.ModEq, Nat.mod_eq_of_lt ht1.1, Nat.mod_eq_of_lt ht2.1] using ht
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    have hkey : ((u + (N - c % N)) % N + c) % N = u := by
      rw [Nat.mod_add_mod]
      have hlin : u + (N - c % N) + c = u + (N * (c / N) + N) := by
        have hd := Nat.div_add_mod c N
        have hm := Nat.mod_lt c hN
        omega
      rw [hlin, show u + (N * (c / N) + N) = u + N * (c / N + 1) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu.1]
    refine ⟨(u + (N - c % N)) % N, ?_, hkey⟩
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mod_lt _ hN, true_and]
    rw [hkey]
    exact hu.2

private lemma card_col_choose_add_one_blocks (r q a : ℕ) {j : ℕ} (hj : j < 2 ^ r) :
    ((Finset.range (q * 2 ^ r)).filter
      fun t ↦ (((a + t + 1 + j).choose j : ZMod 2) + 1 = 1)).card =
    q * ((Finset.range (2 ^ r)).filter
      fun u ↦ (u.choose j : ZMod 2) + 1 = 1).card := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.card_filter, Finset.sum_range_add, ← Finset.card_filter, ih]
    have hshift :
        (∑ x ∈ Finset.range (2 ^ r),
          if (((a + (q * 2 ^ r + x) + 1 + j).choose j : ZMod 2) + 1 = 1) then 1 else 0) =
        ((Finset.range (2 ^ r)).filter
          fun x ↦ ((((x + (a + q * 2 ^ r + 1 + j)) % 2 ^ r).choose j : ZMod 2) + 1 = 1)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have harg : a + (q * 2 ^ r + x) + 1 + j = x + (a + q * 2 ^ r + 1 + j) := by ring
      rw [harg, choose_zmod_two_mod_two_pow_of_lt _ hj]
    rw [hshift, card_filter_add_mod_range (Nat.two_pow_pos r) _
      (fun u ↦ (u.choose j : ZMod 2) + 1 = 1)]
    ring

/-- For $m > 7$ and every column $l < 2^{m - 7}$, the number of indices
$z \in [2^{m - 3} - 14 \cdot 2^{m - 7}, 2^{m - 3})$ with $\binom{z + 1 + l}{l} + 1 \equiv 1
\pmod 2$ equals the number of $1$s in column $l$ of $D_m$. -/
theorem card_Ico_col_eq_card_col_pascalMatrixDm {m : ℕ} (hm : 7 < m)
    (l : Fin (2 ^ (m - 7))) :
    ((Finset.Ico (2 ^ (m - 3) - 14 * 2 ^ (m - 7)) (2 ^ (m - 3))).filter
      fun z ↦ ((z + 1 + l.val).choose l.val : ZMod 2) + 1 = 1).card =
    ((Finset.univ : Finset (Fin (14 * 2 ^ (m - 7)))).filter
      fun r ↦ pascalMatrixDm m r l = 1).card := by
  have hle : 14 * 2 ^ (m - 7) ≤ 2 ^ (m - 3) := by
    have hm3 : m - 3 = (m - 7) + 4 := by omega
    rw [hm3, pow_add]
    norm_num
    omega
  symm
  refine Finset.card_bij (fun r _ ↦ 2 ^ (m - 3) - 14 * 2 ^ (m - 7) + r.val) ?_ ?_ ?_
  · intro r hr
    have hr' : pascalMatrixDm m r l = 1 := (Finset.mem_filter.mp hr).2
    rw [pascalMatrixDm_apply] at hr'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hr'⟩
  · intro r1 _ r2 _ heq
    exact Fin.ext (by omega)
  · intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hz_ico, hz_eq1⟩
    rcases Finset.mem_Ico.mp hz_ico with ⟨hz1, hz2⟩
    refine ⟨⟨z - (2 ^ (m - 3) - 14 * 2 ^ (m - 7)), by omega⟩, ?_, by simp; omega⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [pascalMatrixDm_apply]
    have hsub : 2 ^ (m - 3) - 14 * 2 ^ (m - 7) + (z - (2 ^ (m - 3) - 14 * 2 ^ (m - 7))) = z := by
      omega
    rwa [hsub]

/-- Summing the number of $1$s across all columns of $D_m$ yields the total number of $1$s in
$D_m$. -/
theorem sum_card_col_ones_pascalMatrixDm (m : ℕ) :
    ∑ l : Fin (2 ^ (m - 7)),
      ((Finset.univ : Finset (Fin (14 * 2 ^ (m - 7)))).filter
        fun r ↦ pascalMatrixDm m r l = 1).card =
    ((Finset.univ : Finset (Fin (14 * 2 ^ (m - 7)) × Fin (2 ^ (m - 7)))).filter
      fun p ↦ pascalMatrixDm m p.1 p.2 = 1).card := by
  simp only [Finset.card_filter]
  rw [← Finset.univ_product_univ, Finset.sum_product_right]

private lemma card_ones_pascalMatrixDm_nat_aux (m : ℕ) :
    ((Finset.univ : Finset (Fin (14 * 2 ^ (m - 7)) × Fin (2 ^ (m - 7)))).filter
      fun p ↦ pascalMatrixDm m p.1 p.2 = 1).card =
    14 * (4 ^ (m - 7) - 3 ^ (m - 7)) := by
  rw [← sum_card_col_ones_pascalMatrixDm]
  have hcol : ∀ l : Fin (2 ^ (m - 7)),
      ((Finset.univ : Finset (Fin (14 * 2 ^ (m - 7)))).filter
        fun r ↦ pascalMatrixDm m r l = 1).card =
      14 * ((Finset.range (2 ^ (m - 7))).filter
        fun u ↦ (u.choose l.val : ZMod 2) + 1 = 1).card := by
    intro l
    rw [← card_col_choose_add_one_blocks (m - 7) 14 (2 ^ (m - 3) - 14 * 2 ^ (m - 7)) l.isLt]
    refine Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_
    · intro r hr
      have hr' : pascalMatrixDm m r l = 1 := (Finset.mem_filter.mp hr).2
      rw [pascalMatrixDm_apply] at hr'
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.isLt, hr'⟩
    · intro r1 _ r2 _ heq
      exact Fin.ext heq
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨ht_lt, ht_eq⟩
      refine ⟨⟨t, Finset.mem_range.mp ht_lt⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [pascalMatrixDm_apply] using ht_eq⟩
  simp_rw [hcol, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ ((Finset.range (2 ^ (m - 7))).filter fun u ↦ (u.choose j : ZMod 2) + 1 = 1).card)]
  have hprod :
      ∑ j ∈ Finset.range (2 ^ (m - 7)),
        ((Finset.range (2 ^ (m - 7))).filter fun u ↦ (u.choose j : ZMod 2) + 1 = 1).card =
      ((Finset.range (2 ^ (m - 7)) ×ˢ Finset.range (2 ^ (m - 7))).filter
        fun p ↦ (p.1.choose p.2 : ZMod 2) + 1 = 1).card := by
    simp only [Finset.card_filter, Finset.sum_product_right]
  rw [hprod, card_choose_add_one_eq_one_two_pow]

/-- Exact real-valued count of $1$s in `[2^{m-3} - 14 \cdot 2^{m-7}, 2^{m-3}) \times [0, 2^{m-7})`
under the $\mathrm{ZMod}\ 2$ condition $\binom{i + 1 + j}{j} + 1 = 1$ for $m > 7$. -/
theorem card_filter_Ico_choose_add_one_zmod_eq_one {m : ℕ} (hm : 7 < m) :
    (((Finset.Ico (2 ^ (m - 3) - 14 * 2 ^ (m - 7)) (2 ^ (m - 3)) ×ˢ
        Finset.range (2 ^ (m - 7))).filter
      fun p ↦ ((p.1 + 1 + p.2).choose p.2 : ZMod 2) + 1 = 1).card : ℝ) =
    14 * (2 : ℝ) ^ (m - 7) * (2 : ℝ) ^ (m - 7) * (1 - (3 / 4 : ℝ) ^ (m - 7)) := by
  have hle : 14 * 2 ^ (m - 7) ≤ 2 ^ (m - 3) := by
    have hm3 : m - 3 = (m - 7) + 4 := by omega
    rw [hm3, pow_add]
    norm_num
    omega
  have hcard :
      ((Finset.Ico (2 ^ (m - 3) - 14 * 2 ^ (m - 7)) (2 ^ (m - 3)) ×ˢ
          Finset.range (2 ^ (m - 7))).filter
        fun p ↦ ((p.1 + 1 + p.2).choose p.2 : ZMod 2) + 1 = 1).card =
      ((Finset.univ : Finset (Fin (14 * 2 ^ (m - 7)) × Fin (2 ^ (m - 7)))).filter
        fun p ↦ pascalMatrixDm m p.1 p.2 = 1).card := by
    symm
    refine Finset.card_bij
      (fun p _ ↦ (2 ^ (m - 3) - 14 * 2 ^ (m - 7) + p.1.val, p.2.val)) ?_ ?_ ?_
    · intro p hp
      have hp' : pascalMatrixDm m p.1 p.2 = 1 := (Finset.mem_filter.mp hp).2
      rw [pascalMatrixDm_apply] at hp'
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, hp'⟩
      exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_range.mpr p.2.isLt⟩
    · intro p1 _ p2 _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext heq.2)
    · rintro ⟨i, j⟩ hij
      rcases Finset.mem_filter.mp hij with ⟨hij_mem, hval⟩
      rcases Finset.mem_product.mp hij_mem with ⟨hi_ico, hj_rg⟩
      rcases Finset.mem_Ico.mp hi_ico with ⟨hi1, hi2⟩
      have hj : j < 2 ^ (m - 7) := Finset.mem_range.mp hj_rg
      refine ⟨(⟨i - (2 ^ (m - 3) - 14 * 2 ^ (m - 7)), by omega⟩, ⟨j, hj⟩), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [pascalMatrixDm_apply]
        have hi_eq :
            2 ^ (m - 3) - 14 * 2 ^ (m - 7) + (i - (2 ^ (m - 3) - 14 * 2 ^ (m - 7))) = i := by
          omega
        simpa [hi_eq] using hval
      · dsimp only
        exact Prod.ext (by omega) rfl
  rw [hcard, card_ones_pascalMatrixDm_nat_aux]
  have hle34 : 3 ^ (m - 7) ≤ 4 ^ (m - 7) := Nat.pow_le_pow_left (by omega) (m - 7)
  rw [Nat.cast_mul, Nat.cast_sub hle34]
  push_cast
  have h22 : (2 : ℝ) ^ (m - 7) * (2 : ℝ) ^ (m - 7) = (4 : ℝ) ^ (m - 7) := by
    rw [← mul_pow]
    norm_num
  have h43 : (4 : ℝ) ^ (m - 7) * (3 / 4 : ℝ) ^ (m - 7) = (3 : ℝ) ^ (m - 7) := by
    rw [← mul_pow]
    norm_num
  rw [← h43, ← h22]
  ring

private lemma add_one_mod_two_eq_one_iff (n : ℕ) :
    (n + 1) % 2 = 1 ↔ (n : ZMod 2) + 1 = 1 := by
  rw [zmod_two_add_one_eq_one_iff]
  have h01 : (n : ZMod 2) ≠ 1 ↔ (n : ZMod 2) = 0 := by
    have hv : (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) :=
      (ZMod.natCast_eq_natCast_iff n (n % 2) 2).mpr (Nat.mod_modEq n 2).symm
    rw [hv]
    have hlt : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hlt with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [h01, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  omega

/-- Parity-modulo-$2$ form of `card_Ico_col_eq_card_col_pascalMatrixDm` for column $l$ of $D_m$. -/
theorem card_Ico_col_mod_two_eq_card_col_pascalMatrixDm {m : ℕ} (hm : 7 < m)
    (l : Fin (2 ^ (m - 7))) :
    ((Finset.Ico (2 ^ (m - 3) - 14 * 2 ^ (m - 7)) (2 ^ (m - 3))).filter
      fun z ↦ ((z + 1 + l.val).choose l.val + 1) % 2 = 1).card =
    ((Finset.univ : Finset (Fin (14 * 2 ^ (m - 7)))).filter
      fun r ↦ pascalMatrixDm m r l = 1).card := by
  simp_rw [add_one_mod_two_eq_one_iff]
  exact card_Ico_col_eq_card_col_pascalMatrixDm hm l

/-- Exact real-valued count of $1$s in `[2^{m-3} - 14 \cdot 2^{m-7}, 2^{m-3}) \times [0, 2^{m-7})`
under the parity condition $(\binom{i + 1 + j}{j} + 1) \bmod 2 = 1$ for $m > 7$. -/
theorem card_filter_Ico_choose_add_one_eq_one {m : ℕ} (hm : 7 < m) :
    (((Finset.Ico (2 ^ (m - 3) - 14 * 2 ^ (m - 7)) (2 ^ (m - 3)) ×ˢ
        Finset.range (2 ^ (m - 7))).filter
      fun p ↦ ((p.1 + 1 + p.2).choose p.2 + 1) % 2 = 1).card : ℝ) =
    14 * (2 : ℝ) ^ (m - 7) * (2 : ℝ) ^ (m - 7) * (1 - (3 / 4 : ℝ) ^ (m - 7)) := by
  simp_rw [add_one_mod_two_eq_one_iff]
  exact card_filter_Ico_choose_add_one_zmod_eq_one hm

/-- For $m > 7$, the number of $1$s in the $(14 \cdot 2^{m - 7}) \times 2^{m - 7}$ matrix $D_m$
equals $14 \cdot 2^{m - 7} \cdot 2^{m - 7} \cdot \bigl(1 - (3 / 4)^{m - 7}\bigr)$. -/
theorem card_ones_pascalMatrixDm {m : ℕ} (hm : 7 < m) :
    (((Finset.univ : Finset (Fin (14 * 2 ^ (m - 7)) × Fin (2 ^ (m - 7)))).filter
      fun p ↦ pascalMatrixDm m p.1 p.2 = 1).card : ℝ) =
    14 * (2 : ℝ) ^ (m - 7) * (2 : ℝ) ^ (m - 7) * (1 - (3 / 4 : ℝ) ^ (m - 7)) := by
  rw [← card_filter_Ico_choose_add_one_zmod_eq_one hm, ← sum_card_col_ones_pascalMatrixDm]
  simp_rw [← card_Ico_col_eq_card_col_pascalMatrixDm hm]
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ ((Finset.Ico (2 ^ (m - 3) - 14 * 2 ^ (m - 7)) (2 ^ (m - 3))).filter
      fun z ↦ ((z + 1 + j).choose j : ZMod 2) + 1 = 1).card)]
  congr 1
  simp only [Finset.card_filter, Finset.sum_product_right]

/-- For $m > 7$, the relative density of $1$s in the matrix $D_m$ equals
$1 - (3 / 4)^{m - 7}$. -/
theorem relOnes_pascalMatrixDm {m : ℕ} (hm : 7 < m) :
    (((Finset.univ : Finset (Fin (14 * 2 ^ (m - 7)) × Fin (2 ^ (m - 7)))).filter
      fun p ↦ pascalMatrixDm m p.1 p.2 = 1).card : ℝ) /
      ((14 * 2 ^ (m - 7) * 2 ^ (m - 7) : ℕ) : ℝ) =
    1 - (3 / 4 : ℝ) ^ (m - 7) := by
  rw [card_ones_pascalMatrixDm hm]
  push_cast
  have hpos : (14 * (2 : ℝ) ^ (m - 7) * (2 : ℝ) ^ (m - 7)) ≠ 0 := by positivity
  exact mul_div_cancel_left₀ _ hpos

/-! ### Inner products with 8-block vectors -/

private lemma pascalEntry_eight_mul_add_right {q i₀ : ℕ} (hi₀ : i₀ < 8) (s : ℕ) :
    pascalEntry (8 * q + i₀) (8 * s) = pascalEntry q s := by
  rw [pascalEntry_eq_choose, show 8 * q + i₀ + 8 * s = 8 * (q + s) + i₀ by ring,
    choose_zmod_two_eq_mul_two_pow 3 (8 * (q + s) + i₀) (8 * s)]
  have hp3 : (2 : ℕ) ^ 3 = 8 := by norm_num
  rw [hp3]
  have hm1 : (8 * (q + s) + i₀) % 8 = i₀ := by omega
  have hm2 : (8 * s) % 8 = 0 := by omega
  have hd1 : (8 * (q + s) + i₀) / 8 = q + s := by omega
  have hd2 : (8 * s) / 8 = s := by omega
  rw [hm1, hm2, hd1, hd2, ← Nat.choose_symm_add]
  simp

/-- General 8-block contraction along row $8 q + i_0$ ($i_0 < 8$) of the Pascal matrix $P$. -/
theorem sum_pascalEntry_eight_block {q i₀ : ℕ} (hi₀ : i₀ < 8) (S : ℕ) (w : ℕ → ZMod 2) :
    ∑ j ∈ Finset.range (8 * S),
      pascalEntry (8 * q + i₀) j * (if j % 8 = 0 then w (j / 8) else 0) =
    ∑ s ∈ Finset.range S, pascalEntry q s * w s := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [show 8 * (S + 1) = 8 * S + 8 by ring, Finset.sum_range_add, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_eq_single 0]
    · have hd : (8 * S) / 8 = S := by omega
      simp only [add_zero, Nat.mul_mod_right, ↓reduceIte, hd, pascalEntry_eight_mul_add_right hi₀ S]
    · intro r hr hr0
      have hr_lt : r < 8 := Finset.mem_range.mp hr
      have hm : (8 * S + r) % 8 ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, mul_zero]
    · simp

/-- When `8 * v < len`, the dot product of initial row segment `pascalRowC i len` with
`stackedBarVec len v` equals $\sum_{s = 1}^v p_{\lfloor i / 8 \rfloor, s}$. -/
theorem dotProduct_pascalRowC_stackedBarVec {i len v : ℕ} (hv : 8 * v < len) :
    dotProduct (pascalRowC i len) (stackedBarVec len v) =
      ∑ s ∈ Finset.Icc 1 v, pascalEntry (i / 8) s := by
  rw [dotProduct]
  simp only [pascalRowC_apply, stackedBarVec_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ pascalEntry i j * (if j % 8 = 0 ∧ 1 ≤ j / 8 ∧ j / 8 ≤ v then 1 else 0))]
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun s _ ↦ 8 * s) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro s1 _ s2 _ heq
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨j / 8, Finset.mem_Icc.mpr ⟨hj.2.2.1, hj.2.2.2⟩, by omega⟩
  · intro s _
    have hi : i = 8 * (i / 8) + i % 8 := (Nat.div_add_mod i 8).symm
    nth_rw 2 [hi]
    exact (pascalEntry_eight_mul_add_right (Nat.mod_lt i (by omega)) s).symm

/-- Explicit $8 q + i_0$ ($i_0 < 8$) form of `dotProduct_pascalRowC_stackedBarVec`. -/
theorem dotProduct_pascalRowC_eight_mul_add_stackedBarVec
    {q i₀ len v : ℕ} (hi₀ : i₀ < 8) (hv : 8 * v < len) :
    dotProduct (pascalRowC (8 * q + i₀) len) (stackedBarVec len v) =
      ∑ s ∈ Finset.Icc 1 v, pascalEntry q s := by
  rw [dotProduct_pascalRowC_stackedBarVec hv]
  have hdiv : (8 * q + i₀) / 8 = q := by omega
  rw [hdiv]

/-! ### Binomial convolution identities modulo $2$ -/

private lemma choose_ite_sub_eq_choose_add (t k l : ℕ) :
    (if t ≤ l then (k + l).choose (l - t) else 0) = (k + l).choose (k + t) := by
  split_ifs with htl
  · have hsub : k + l - (k + t) = l - t := by omega
    rw [← hsub, Nat.choose_symm (by omega)]
  · symm
    exact Nat.choose_eq_zero_of_lt (by omega)

private lemma zmod_two_add_cancel_right :
    ∀ a b : ZMod 2, (a + b) + b = a := by
  decide

private lemma zmod_two_add_cancel_mid :
    ∀ a b : ZMod 2, (a + b) + a = b := by
  decide

private lemma zmod_two_eq_of_add_eq_zero :
    ∀ a b : ZMod 2, a + b = 0 → a = b := by
  decide

private lemma zmod_two_eq_add_of_add_eq :
    ∀ a b c : ZMod 2, a + b = c → a = b + c := by
  decide

private lemma sum_choose_mul_choose_zmod_two_eq_choose_add (t k l : ℕ) :
    ∑ j ∈ Finset.range (t + 1),
      (t.choose j : ZMod 2) * ((k + l + j).choose l : ZMod 2) =
    ((k + l).choose (k + t) : ZMod 2) := by
  induction t generalizing k with
  | zero =>
    simp [Nat.choose_symm_add]
  | succ t ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero,
      Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    have hshift :
        ∑ x ∈ Finset.range (t + 1),
          (t.choose x : ZMod 2) * ((k + l + (x + 1)).choose l : ZMod 2) =
        ∑ x ∈ Finset.range (t + 1),
          (t.choose x : ZMod 2) * (((k + 1) + l + x).choose l : ZMod 2) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [show k + l + (x + 1) = (k + 1) + l + x by ring]
    have htail :
        ∑ x ∈ Finset.range (t + 1),
          (t.choose (x + 1) : ZMod 2) * ((k + l + (x + 1)).choose l : ZMod 2) +
          ((k + l).choose l : ZMod 2) =
        ∑ j ∈ Finset.range (t + 1),
          (t.choose j : ZMod 2) * ((k + l + j).choose l : ZMod 2) := by
      rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
      conv_rhs => rw [Finset.sum_range_succ']
      simp [add_zero]
    rw [hshift, add_assoc, htail, ih (k + 1), ih k]
    have hpas :
        (k + 1 + l).choose (k + 1 + t) =
          (k + l).choose (k + t) + (k + l).choose (k + (t + 1)) := by
      rw [show k + 1 + l = (k + l) + 1 by ring,
        show k + 1 + t = (k + t) + 1 by ring,
        show k + (t + 1) = (k + t) + 1 by ring,
        Nat.choose_succ_succ]
    rw [hpas, Nat.cast_add]
    exact zmod_two_add_cancel_mid _ _

/-- In $\mathrm{ZMod}\ 2$, for all $t, k, l \in \mathbb{N}$,
$\sum_{j = 0}^t \binom{t}{j} \binom{k + l + j}{l}$ equals $\binom{k + l}{l - t}$ if $t \le l$
and $0$ if $l < t$. -/
theorem sum_choose_mul_choose_zmod_two (t k l : ℕ) :
    ∑ j ∈ Finset.range (t + 1),
      (t.choose j : ZMod 2) * ((k + l + j).choose l : ZMod 2) =
    if t ≤ l then ((k + l).choose (l - t) : ZMod 2) else 0 := by
  rw [sum_choose_mul_choose_zmod_two_eq_choose_add, ← choose_ite_sub_eq_choose_add]
  split_ifs <;> simp

/-- Modulo $2$, for all $t, k, l \in \mathbb{N}$,
$\sum_{j = 0}^t \binom{t}{j} \binom{k + l + j}{l}$ is congruent to $\binom{k + l}{l - t}$ when
$t \le l$ and to $0$ when $l < t$. -/
theorem sum_choose_mul_choose_modEq_two (t k l : ℕ) :
    ∑ j ∈ Finset.range (t + 1), t.choose j * (k + l + j).choose l ≡
      (if t ≤ l then (k + l).choose (l - t) else 0) [MOD 2] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa [choose_ite_sub_eq_choose_add] using
    sum_choose_mul_choose_zmod_two_eq_choose_add t k l

/-- In $\mathrm{ZMod}\ 2$, for $l < t$,
$\sum_{j = 0}^t \binom{t}{j} \binom{k + l + j}{l} = 0$. -/
theorem sum_range_succ_choose_mul_choose_zmod_two_eq_zero {t k l : ℕ} (hl : l < t) :
    ∑ j ∈ Finset.range (t + 1),
      (t.choose j : ZMod 2) * ((k + l + j).choose l : ZMod 2) = 0 := by
  have hnot : ¬ t ≤ l := by omega
  simp [sum_choose_mul_choose_zmod_two, hnot]

/-- Modulo $2$, for $l < t$,
$\sum_{j = 0}^t \binom{t}{j} \binom{k + l + j}{l} \equiv 0 \pmod{2}$. -/
theorem sum_range_succ_choose_mul_choose_modEq_zero {t k l : ℕ} (hl : l < t) :
    ∑ j ∈ Finset.range (t + 1), t.choose j * (k + l + j).choose l ≡ 0 [MOD 2] := by
  have hnot : ¬ t ≤ l := by omega
  simpa [hnot] using sum_choose_mul_choose_modEq_two t k l

/-- In $\mathrm{ZMod}\ 2$, for $l < t$,
$\sum_{j = 0}^{t - 1} \binom{t}{j} \binom{k + l + j}{l} = \binom{k + l + t}{l}$. -/
theorem sum_range_choose_mul_choose_zmod_two_of_lt {t k l : ℕ} (hl : l < t) :
    ∑ j ∈ Finset.range t,
      (t.choose j : ZMod 2) * ((k + l + j).choose l : ZMod 2) =
    ((k + l + t).choose l : ZMod 2) := by
  have h := sum_range_succ_choose_mul_choose_zmod_two_eq_zero (k := k) hl
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at h
  exact zmod_two_eq_of_add_eq_zero _ _ h

/-- Modulo $2$, for $l < t$,
$\sum_{j = 0}^{t - 1} \binom{t}{j} \binom{k + l + j}{l} \equiv \binom{k + l + t}{l} \pmod{2}$. -/
theorem sum_range_choose_mul_choose_modEq_of_lt {t k l : ℕ} (hl : l < t) :
    ∑ j ∈ Finset.range t, t.choose j * (k + l + j).choose l ≡
      (k + l + t).choose l [MOD 2] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa using sum_range_choose_mul_choose_zmod_two_of_lt (k := k) hl

/-- In $\mathrm{ZMod}\ 2$, for all $t, k, l \in \mathbb{N}$,
$\sum_{j = 0}^{t - 1} \binom{t}{j} \binom{k + l + j}{l} =
\binom{k + l + t}{l} + [\text{if } t \le l \text{ then } \binom{k + l}{l - t} \text{ else } 0]$. -/
theorem sum_range_choose_mul_choose_zmod_two (t k l : ℕ) :
    ∑ j ∈ Finset.range t,
      (t.choose j : ZMod 2) * ((k + l + j).choose l : ZMod 2) =
    ((k + l + t).choose l : ZMod 2) +
      (if t ≤ l then ((k + l).choose (l - t) : ZMod 2) else 0) := by
  have h := sum_choose_mul_choose_zmod_two t k l
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at h
  exact zmod_two_eq_add_of_add_eq _ _ _ h

/-- Modulo $2$, for all $t, k, l \in \mathbb{N}$,
$\sum_{j = 0}^{t - 1} \binom{t}{j} \binom{k + l + j}{l} \equiv
\binom{k + l + t}{l} + [\text{if } t \le l \text{ then } \binom{k + l}{l - t} \text{ else } 0]
\pmod{2}$. -/
theorem sum_range_choose_mul_choose_modEq (t k l : ℕ) :
    ∑ j ∈ Finset.range t, t.choose j * (k + l + j).choose l ≡
      (k + l + t).choose l +
        (if t ≤ l then (k + l).choose (l - t) else 0) [MOD 2] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  have h := sum_range_choose_mul_choose_zmod_two t k l
  split_ifs at h ⊢ <;> simpa using h

/-! ### Row-dependence identities, odd-length tail entry, and Schur-complement inner product -/

/-- Row-dependence identity $c_{k + t, t} = \xi_t A_{k, t}$ over $\mathrm{ZMod}\ 2$ for all
$k, t \in \mathbb{N}$. -/
theorem pascalRowC_eq_xiVec_vecMul_pascalBlockA (k t : ℕ) :
    pascalRowC (k + t) t = Matrix.vecMul (xiVec t) (pascalBlockA k t) := by
  ext u
  rw [pascalRowC_apply, Matrix.vecMul, dotProduct]
  simp only [xiVec_apply, pascalBlockA_apply, pascalEntry_eq_choose]
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ (t.choose j : ZMod 2) * ((k + j + u.val).choose u.val : ZMod 2))]
  have hsum :
      ∑ j ∈ Finset.range t, (t.choose j : ZMod 2) * ((k + j + u.val).choose u.val : ZMod 2) =
      ∑ j ∈ Finset.range t, (t.choose j : ZMod 2) * ((k + u.val + j).choose u.val : ZMod 2) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show k + j + u.val = k + u.val + j by ring]
  rw [hsum, sum_range_choose_mul_choose_zmod_two_of_lt u.isLt,
    show k + u.val + t = k + t + u.val by ring]

/-- Complementary row-dependence identity
$d_{k + t, t} = \xi_t B_{k, t} + c_{k + t, 2^m - t}$ over $\mathrm{ZMod}\ 2$ for all
$m, k, t \in \mathbb{N}$. -/
theorem pascalRowD_eq_xiVec_vecMul_pascalBlockB_add (m k t : ℕ) :
    pascalRowD m (k + t) t =
      Matrix.vecMul (xiVec t) (pascalBlockB m k t) + pascalRowC (k + t) (2 ^ m - t) := by
  ext u
  rw [pascalRowD_apply, Pi.add_apply, pascalRowC_apply, Matrix.vecMul, dotProduct]
  simp only [xiVec_apply, pascalBlockB_apply, pascalEntry_eq_choose]
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ (t.choose j : ZMod 2) * ((k + j + (t + u.val)).choose (t + u.val) : ZMod 2))]
  let l := t + u.val
  have htl : t ≤ l := by omega
  have hsum :
      ∑ j ∈ Finset.range t, (t.choose j : ZMod 2) * ((k + j + l).choose l : ZMod 2) =
      ∑ j ∈ Finset.range t, (t.choose j : ZMod 2) * ((k + l + j).choose l : ZMod 2) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show k + j + l = k + l + j by ring]
  rw [hsum, sum_range_choose_mul_choose_zmod_two t k l]
  simp only [htl, ↓reduceIte]
  have hl_sub : l - t = u.val := by omega
  have hkl : k + l = k + t + u.val := by omega
  have hklt : k + l + t = k + t + l := by omega
  rw [hl_sub, hklt, hkl]
  exact (zmod_two_add_cancel_right _ _).symm

/-- When $t$ is odd, the last coordinate $\binom{t}{t - 1} \bmod 2$ of $\xi_t$ equals $1$. -/
theorem xiVec_last_of_odd {t : ℕ} (ht : Odd t) :
    xiVec t ⟨t - 1, Nat.sub_one_lt ht.pos.ne'⟩ = 1 := by
  rcases ht with ⟨q, rfl⟩
  simp only [xiVec_apply, Nat.add_sub_cancel]
  have hsub : 2 * q = (2 * q + 1) - 1 := by omega
  nth_rw 2 [hsub]
  rw [Nat.choose_symm (by omega : 1 ≤ 2 * q + 1), Nat.choose_one_right]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [h2]

/-- Coordinate-equality variant of `xiVec_last_of_odd` for any `j : Fin t` with `j.val = t - 1`. -/
theorem xiVec_apply_eq_one_of_odd {t : ℕ} (ht : Odd t) {j : Fin t} (hj : j.val = t - 1) :
    xiVec t j = 1 := by
  have hjeq : j = ⟨t - 1, Nat.sub_one_lt ht.pos.ne'⟩ := Fin.ext hj
  rw [hjeq]
  exact xiVec_last_of_odd ht

/-- Independence of $k$: for all $k, t \in \mathbb{N}$,
$c_{k + t, t} A_{k, t}^{-1} = \xi_t$ over $\mathrm{ZMod}\ 2$. -/
theorem pascalRowC_vecMul_inv_pascalBlockA (k t : ℕ) :
    Matrix.vecMul (pascalRowC (k + t) t) (pascalBlockA k t)⁻¹ = xiVec t := by
  rw [pascalRowC_eq_xiVec_vecMul_pascalBlockA, Matrix.vecMul_vecMul,
    pascalBlockA_mul_inv, Matrix.vecMul_one]

/-- Schur-complement inner-product identity: when `8 * v < 2 ^ m - t`,
$\bigl(d_{k + t, t} - c_{k + t, t} A_{k, t}^{-1} B_{k, t}\bigr) \cdot \mathrm{stackedBarVec} =
\binom{\lfloor (k + t) / 8 \rfloor + 1 + v}{v} + 1$ in $\mathrm{ZMod}\ 2$. -/
theorem schur_pascalRowD_dotProduct_stackedBarVec {m k t v : ℕ} (hv : 8 * v < 2 ^ m - t) :
    dotProduct
      (pascalRowD m (k + t) t -
        Matrix.vecMul (Matrix.vecMul (pascalRowC (k + t) t) (pascalBlockA k t)⁻¹)
          (pascalBlockB m k t))
      (stackedBarVec (2 ^ m - t) v) =
    (((k + t) / 8 + 1 + v).choose v : ZMod 2) + 1 := by
  rw [pascalRowC_vecMul_inv_pascalBlockA, pascalRowD_eq_xiVec_vecMul_pascalBlockB_add,
    add_sub_cancel_left, dotProduct_pascalRowC_stackedBarVec hv, sum_Icc_pascalEntry]

/-- Variant of `schur_pascalRowD_dotProduct_stackedBarVec` assuming `8 * (v + 1) ≤ 2 ^ m - t`. -/
theorem schur_pascalRowD_dotProduct_stackedBarVec_of_le
    {m k t v : ℕ} (hv : 8 * (v + 1) ≤ 2 ^ m - t) :
    dotProduct
      (pascalRowD m (k + t) t -
        Matrix.vecMul (Matrix.vecMul (pascalRowC (k + t) t) (pascalBlockA k t)⁻¹)
          (pascalBlockB m k t))
      (stackedBarVec (2 ^ m - t) v) =
    (((k + t) / 8 + 1 + v).choose v : ZMod 2) + 1 :=
  schur_pascalRowD_dotProduct_stackedBarVec (by omega)

/-- Elimination of `e` from the coupled Pascal linear system
$A_{k, t} e + B_{k, t} b = u$ when $b$ is the stacked 8-block vector `stackedBarVec (2 ^ m - t) v`
with `8 * v < 2 ^ m - t`. -/
theorem dotProduct_pascalRowC_add_pascalRowD_of_mulVec_eq
    {m k t v : ℕ} {e u : Fin t → ZMod 2}
    (he : pascalBlockA k t *ᵥ e + pascalBlockB m k t *ᵥ stackedBarVec (2 ^ m - t) v = u)
    (hv : 8 * v < 2 ^ m - t) :
    dotProduct (pascalRowC (k + t) t) e +
      dotProduct (pascalRowD m (k + t) t) (stackedBarVec (2 ^ m - t) v) =
    dotProduct (xiVec t) u + ((((k + t) / 8 + 1 + v).choose v : ZMod 2) + 1) := by
  have he_sub : pascalBlockA k t *ᵥ e =
      u - pascalBlockB m k t *ᵥ stackedBarVec (2 ^ m - t) v :=
    eq_sub_of_add_eq he
  have he_sol : e =
      (pascalBlockA k t)⁻¹ *ᵥ (u - pascalBlockB m k t *ᵥ stackedBarVec (2 ^ m - t) v) :=
    (mulVec_pascalBlockA_eq_iff k t e _).mp he_sub
  rw [he_sol, Matrix.dotProduct_mulVec, pascalRowC_vecMul_inv_pascalBlockA,
    dotProduct_sub, Matrix.dotProduct_mulVec]
  have hschur := schur_pascalRowD_dotProduct_stackedBarVec (m := m) (k := k) (t := t) hv
  rw [pascalRowC_vecMul_inv_pascalBlockA, sub_dotProduct] at hschur
  rw [← hschur]
  abel

end Papers.arxiv_2205_01566
