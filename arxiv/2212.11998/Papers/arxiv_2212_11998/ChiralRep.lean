/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. S. Hamilton, "The Supergeometric
   Algebra", arXiv:2212.11998, https://arxiv.org/abs/2212.11998, DOI:
   https://doi.org/10.1007/s00006-022-01256-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2212_11998.BlockMatrix

import Mathlib.Tactic.Module

/-!
# Chiral Representation of Gamma Matrices and Spinor Metrics

This module constructs the inductive chiral matrix representation of orthonormal and chiral
gamma matrices, ordered multivectors, the pseudoscalar $I_{2n}$ and chiral operator
$\varkappa_{2n}$, and the standard and alternative spinor metrics $\varepsilon_{2n}$ and
$\varepsilon_{\mathrm{alt}, 2n}$ in even dimensions $N = 2n$, following Hamilton
(*The Supergeometric Algebra*, arXiv:2212.11998, Sections 2 and 3.1--3.2).

## Main declarations

- `Papers.arxiv_2212_11998.gammaPlusMat`, `Papers.arxiv_2212_11998.gammaMinusMat`,
  `Papers.arxiv_2212_11998.evenBasisVecMat`, `Papers.arxiv_2212_11998.chiralVecMat`,
  `Papers.arxiv_2212_11998.chiralBarVecMat`,
  `Papers.arxiv_2212_11998.evenMultivectorMat`,
  `Papers.arxiv_2212_11998.evenMultivectorRevMat`: orthonormal and chiral gamma matrices.
- `Papers.arxiv_2212_11998.evenPseudoscalarMat`,
  `Papers.arxiv_2212_11998.evenChiralOpMat`:
  pseudoscalar $I_{2n}$ and chiral operator $\varkappa_{2n}$.
- `Papers.arxiv_2212_11998.evenSpinorMetric`,
  `Papers.arxiv_2212_11998.evenAltSpinorMetric`:
  standard and alternative spinor metrics in even dimensions, together with Table 1, Table 2,
  commutation laws with $p$-vectors, and bitcode action signs.

## Source correspondence

- `\label{gammaapm}`: `chiralVecMat`, `chiralBarVecMat`,
  `chiralVecMat_mul_add_mul_chiralBarVecMat`.
- `\label{gammapmrep}`, `\label{gammabivecNrep}`:
  `gammaPlusMat_succ_last`, `gammaMinusMat_succ_last`, `chiralVecMat_succ_last`,
  `chiralBarVecMat_succ_last`, `chiralVecMat_mul_chiralBarVecMat_succ_last`,
  `chiralBarVecMat_mul_chiralVecMat_succ_last`, `chiralBivec_eq_chiralVec_comm`.
- `\label{pspinormetricp}`,
  `\label{altpspinormetricNN2}`: `evenSpinorMetric`, `evenAltSpinorMetric`,
  `evenSpinorMetric_succ`, `evenAltSpinorMetric_succ`,
  `evenAltSpinorMetric_eq_evenChiralOpMat_mul`.
- Table 1,
  `\label{symmetrypspinormetric}`: `evenSpinorMetric_mul_self`, `evenAltSpinorMetric_mul_self`,
  `evenSpinorMetric_transpose_eq_sign_smul`, `evenAltSpinorMetric_transpose_eq_sign_smul`.
- `\label{signpspinormetric}`, `\label{signaltpspinormetric}` (even dimensions):
  `evenSpinorMetric_mulVec_basisSpinor`, `evenAltSpinorMetric_mulVec_basisSpinor`.
- Table 2,
  `\label{pspinormetriccommutepp}`: `evenBasisVecMat_transpose_mul_evenSpinorMetric`,
  `evenBasisVecMat_transpose_mul_evenAltSpinorMetric`,
  `evenMultivectorMat_transpose_mul_evenSpinorMetric`,
  `evenMultivectorMat_transpose_mul_evenAltSpinorMetric`.
- `\label{pseudoscalarN}`, `\label{kappaN2}`:
  `evenPseudoscalarMat`, `evenChiralOpMat`, `evenChiralOpMat_succ`, `evenChiralOpMat_mul_self`.

## Formalization Notes

None in the even-dimensional scope of this module (see `OddDimensions` and `Errata` for odd
dimensions).
-/

@[expose] public section

namespace Papers.arxiv_2212_11998

open Complex Matrix
open scoped Matrix ComplexConjugate

private theorem map_conj_zero {m : Type*} :
    (0 : Matrix m m ℂ).map (starRingEnd ℂ) = 0 := by ext i j; simp

private theorem map_conj_one {m : Type*} [DecidableEq m] :
    (1 : Matrix m m ℂ).map (starRingEnd ℂ) = 1 := by ext i j; simp [Matrix.one_apply]

private theorem map_conj_smul {m : Type*} (c : ℂ) (A : Matrix m m ℂ) :
    (c • A).map (starRingEnd ℂ) = conj c • A.map (starRingEnd ℂ) := by ext i j; simp

private theorem map_conj_add {m : Type*} (A B : Matrix m m ℂ) :
    (A + B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) + B.map (starRingEnd ℂ) := by
  ext i j; simp

private theorem map_conj_sub {m : Type*} (A B : Matrix m m ℂ) :
    (A - B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) - B.map (starRingEnd ℂ) := by
  ext i j; simp

private theorem map_conj_neg {m : Type*} (A : Matrix m m ℂ) :
    (-A).map (starRingEnd ℂ) = -(A.map (starRingEnd ℂ)) := by ext i j; simp

/-! ### 1. Inductive Chiral Gamma Matrices -/

/-- The `+`-pair orthonormal basis gamma matrix `\bgamma_k^+` in even dimension `2 * n`. -/
def gammaPlusMat : (n : ℕ) → Fin n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0 => Fin.elim0
  | n + 1 => Fin.lastCases (blockMat 0 1 1 0) (fun k ↦ liftOddMat (gammaPlusMat n k))

/-- The `-`-pair orthonormal basis gamma matrix `\bgamma_k^-` in even dimension `2 * n`. -/
def gammaMinusMat : (n : ℕ) → Fin n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0 => Fin.elim0
  | n + 1 =>
    Fin.lastCases (blockMat 0 ((-Complex.I) • 1) (Complex.I • 1) 0)
      (fun k ↦ liftOddMat (gammaMinusMat n k))

@[simp]
theorem gammaPlusMat_succ_last (n : ℕ) :
    gammaPlusMat (n + 1) (Fin.last n) = blockMat 0 1 1 0 := by
  dsimp [gammaPlusMat]; rw [Fin.lastCases_last]

@[simp]
theorem gammaPlusMat_succ_castSucc (n : ℕ) (k : Fin n) :
    gammaPlusMat (n + 1) k.castSucc = liftOddMat (gammaPlusMat n k) := by
  dsimp [gammaPlusMat]; rw [Fin.lastCases_castSucc]

@[simp]
theorem gammaMinusMat_succ_last (n : ℕ) :
    gammaMinusMat (n + 1) (Fin.last n) = blockMat 0 ((-Complex.I) • 1) (Complex.I • 1) 0 := by
  dsimp [gammaMinusMat]; rw [Fin.lastCases_last]

@[simp]
theorem gammaMinusMat_succ_castSucc (n : ℕ) (k : Fin n) :
    gammaMinusMat (n + 1) k.castSucc = liftOddMat (gammaMinusMat n k) := by
  dsimp [gammaMinusMat]; rw [Fin.lastCases_castSucc]

/-- Orthonormal basis vector matrix `\bgamma_a` for `a : Fin (2 * n)` in even dimension `2 * n`,
interleaving `gammaPlusMat` (even `a`) and `gammaMinusMat` (odd `a`). -/
def evenBasisVecMat (n : ℕ) (a : Fin (2 * n)) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  if a.val % 2 = 0 then gammaPlusMat n ⟨a.val / 2, by omega⟩
  else gammaMinusMat n ⟨a.val / 2, by omega⟩

/-- Unfolding lemma for `evenBasisVecMat`. -/
theorem evenBasisVecMat_def (n : ℕ) (a : Fin (2 * n)) :
    evenBasisVecMat n a =
      if a.val % 2 = 0 then gammaPlusMat n ⟨a.val / 2, by omega⟩
      else gammaMinusMat n ⟨a.val / 2, by omega⟩ := rfl

@[simp]
theorem evenBasisVecMat_two_mul (n : ℕ) (k : Fin n) :
    evenBasisVecMat n ⟨2 * k.val, by omega⟩ = gammaPlusMat n k := by
  have h1 : (2 * k.val) % 2 = 0 := by omega
  have h2 : (⟨(2 * k.val) / 2, by omega⟩ : Fin n) = k :=
    Fin.ext (Nat.mul_div_right k.val (by decide))
  rw [evenBasisVecMat_def, ite_eq_left h1, h2]

@[simp]
theorem evenBasisVecMat_two_mul_add_one (n : ℕ) (k : Fin n) :
    evenBasisVecMat n ⟨2 * k.val + 1, by omega⟩ = gammaMinusMat n k := by
  have h1 : (2 * k.val + 1) % 2 ≠ 0 := by omega
  have h2 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin n) = k :=
    Fin.ext (Nat.mul_add_div (by decide : 0 < 2) k.val 1)
  rw [evenBasisVecMat_def, ite_eq_right h1, h2]

/-- Inductive lifting formula for the first `2 * n` orthonormal vectors into `2 * (n + 1)`
dimensions. -/
theorem evenBasisVecMat_succ_castAdd {n : ℕ} (a : Fin (2 * n)) :
    evenBasisVecMat (n + 1) ⟨a.val, by omega⟩ = liftOddMat (evenBasisVecMat n a) := by
  rw [evenBasisVecMat_def, evenBasisVecMat_def]
  split_ifs with h
  · exact gammaPlusMat_succ_castSucc n ⟨a.val / 2, by omega⟩
  · exact gammaMinusMat_succ_castSucc n ⟨a.val / 2, by omega⟩

@[simp]
theorem evenBasisVecMat_succ_two_mul_last (n : ℕ) :
    evenBasisVecMat (n + 1) ⟨2 * n, by omega⟩ = gammaPlusMat (n + 1) (Fin.last n) :=
  evenBasisVecMat_two_mul (n + 1) (Fin.last n)

@[simp]
theorem evenBasisVecMat_succ_two_mul_last_add_one (n : ℕ) :
    evenBasisVecMat (n + 1) ⟨2 * n + 1, by omega⟩ = gammaMinusMat (n + 1) (Fin.last n) :=
  evenBasisVecMat_two_mul_add_one (n + 1) (Fin.last n)

@[simp]
theorem gammaPlusMat_mul_self (n : ℕ) (k : Fin n) :
    gammaPlusMat n k * gammaPlusMat n k = 1 := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    induction k using Fin.lastCases with
    | last => simp
    | cast j => simp [ih j]

@[simp]
theorem gammaMinusMat_mul_self (n : ℕ) (k : Fin n) :
    gammaMinusMat n k * gammaMinusMat n k = 1 := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    induction k using Fin.lastCases with
    | last => simp [smul_smul, Complex.I_mul_I]
    | cast j => simp [ih j]

/-- Distinct `+`-pair gamma matrices anticommute. -/
theorem gammaPlusMat_anticomm (n : ℕ) {j k : Fin n} (h : j ≠ k) :
    gammaPlusMat n j * gammaPlusMat n k = -(gammaPlusMat n k * gammaPlusMat n j) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    induction j using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last => exact absurd rfl h
      | cast k' => simp [liftSignedMat_def]
    | cast j' =>
      induction k using Fin.lastCases with
      | last => simp [liftSignedMat_def]
      | cast k' => simp [ih (fun e ↦ h (congrArg Fin.castSucc e))]

/-- Distinct `-`-pair gamma matrices anticommute. -/
theorem gammaMinusMat_anticomm (n : ℕ) {j k : Fin n} (h : j ≠ k) :
    gammaMinusMat n j * gammaMinusMat n k = -(gammaMinusMat n k * gammaMinusMat n j) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    induction j using Fin.lastCases with
    | last =>
      induction k using Fin.lastCases with
      | last => exact absurd rfl h
      | cast k' => simp [liftSignedMat_def]
    | cast j' =>
      induction k using Fin.lastCases with
      | last => simp [liftSignedMat_def]
      | cast k' => simp [ih (fun e ↦ h (congrArg Fin.castSucc e))]

/-- Every `+`-pair gamma matrix anticommutes with every `-`-pair gamma matrix. -/
theorem gammaPlusMat_mul_gammaMinusMat_anticomm (n : ℕ) (j k : Fin n) :
    gammaPlusMat n j * gammaMinusMat n k = -(gammaMinusMat n k * gammaPlusMat n j) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    induction j using Fin.lastCases <;> induction k using Fin.lastCases <;>
      simp [liftSignedMat_def, ih]

@[simp]
theorem evenBasisVecMat_mul_self (n : ℕ) (a : Fin (2 * n)) :
    evenBasisVecMat n a * evenBasisVecMat n a = 1 := by
  rw [evenBasisVecMat_def]; split_ifs <;> simp

/-- Distinct orthonormal basis vector matrices anticommute. -/
theorem evenBasisVecMat_anticomm (n : ℕ) {a b : Fin (2 * n)} (hab : a ≠ b) :
    evenBasisVecMat n a * evenBasisVecMat n b = -(evenBasisVecMat n b * evenBasisVecMat n a) := by
  rw [evenBasisVecMat_def, evenBasisVecMat_def]
  split_ifs with ha hb hb
  · refine gammaPlusMat_anticomm n fun e ↦ hab (Fin.ext ?_)
    have hv := congrArg Fin.val e; dsimp at hv; omega
  · exact gammaPlusMat_mul_gammaMinusMat_anticomm n _ _
  · rw [gammaPlusMat_mul_gammaMinusMat_anticomm n _ _, neg_neg]
  · refine gammaMinusMat_anticomm n fun e ↦ hab (Fin.ext ?_)
    have hv := congrArg Fin.val e; dsimp at hv; omega

@[simp]
theorem gammaPlusMat_map_conj (n : ℕ) (k : Fin n) :
    (gammaPlusMat n k).map (starRingEnd ℂ) = gammaPlusMat n k := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    induction k using Fin.lastCases with
    | last => simp
    | cast j => rw [gammaPlusMat_succ_castSucc, liftSignedMat_map_conj (by simp), ih j]

@[simp]
theorem gammaMinusMat_map_conj (n : ℕ) (k : Fin n) :
    (gammaMinusMat n k).map (starRingEnd ℂ) = -(gammaMinusMat n k) := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    induction k using Fin.lastCases with
    | last =>
      rw [gammaMinusMat_succ_last]
      refine blockMat_ext fun x y ↦ ?_
      cases x <;> cases y <;> simp [Matrix.one_apply] <;> split_ifs <;> simp
    | cast j =>
      rw [gammaMinusMat_succ_castSucc, liftSignedMat_map_conj (by simp), ih j, liftSignedMat_neg]

@[simp]
theorem gammaPlusMat_transpose (n : ℕ) (k : Fin n) :
    (gammaPlusMat n k)ᵀ = gammaPlusMat n k := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    induction k using Fin.lastCases with | last => simp | cast j => simp [ih j]

@[simp]
theorem gammaMinusMat_transpose (n : ℕ) (k : Fin n) :
    (gammaMinusMat n k)ᵀ = -(gammaMinusMat n k) := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    induction k using Fin.lastCases with
    | last => simp
    | cast j => rw [gammaMinusMat_succ_castSucc, liftSignedMat_transpose, ih j, liftSignedMat_neg]

@[simp]
theorem gammaPlusMat_conjTranspose (n : ℕ) (k : Fin n) :
    (gammaPlusMat n k)ᴴ = gammaPlusMat n k := by
  change ((gammaPlusMat n k).map (starRingEnd ℂ))ᵀ = gammaPlusMat n k
  rw [gammaPlusMat_map_conj, gammaPlusMat_transpose]

@[simp]
theorem gammaMinusMat_conjTranspose (n : ℕ) (k : Fin n) :
    (gammaMinusMat n k)ᴴ = gammaMinusMat n k := by
  change ((gammaMinusMat n k).map (starRingEnd ℂ))ᵀ = gammaMinusMat n k
  rw [gammaMinusMat_map_conj, Matrix.transpose_neg, gammaMinusMat_transpose, neg_neg]

/-- Each `\bgamma_k^+` is Hermitian. -/
theorem gammaPlusMat_isHermitian (n : ℕ) (k : Fin n) : (gammaPlusMat n k).IsHermitian :=
  gammaPlusMat_conjTranspose n k

/-- Each `\bgamma_k^-` is Hermitian. -/
theorem gammaMinusMat_isHermitian (n : ℕ) (k : Fin n) : (gammaMinusMat n k).IsHermitian :=
  gammaMinusMat_conjTranspose n k

@[simp]
theorem evenBasisVecMat_conjTranspose (n : ℕ) (a : Fin (2 * n)) :
    (evenBasisVecMat n a)ᴴ = evenBasisVecMat n a := by
  rw [evenBasisVecMat_def]; split_ifs <;> simp

/-- Every orthonormal basis vector matrix `\bgamma_a` is Hermitian. -/
theorem evenBasisVecMat_isHermitian (n : ℕ) (a : Fin (2 * n)) :
    (evenBasisVecMat n a).IsHermitian :=
  evenBasisVecMat_conjTranspose n a

/-- Every orthonormal basis vector matrix `\bgamma_a` is unitary. -/
theorem evenBasisVecMat_mem_unitary (n : ℕ) (a : Fin (2 * n)) :
    evenBasisVecMat n a ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, evenBasisVecMat_conjTranspose,
    evenBasisVecMat_mul_self]

/-- Each `\bgamma_k^+` is traceless. -/
theorem gammaPlusMat_trace (n : ℕ) (k : Fin n) : (gammaPlusMat n k).trace = 0 := by
  induction n with
  | zero => exact k.elim0
  | succ n ih => induction k using Fin.lastCases <;> simp [ih]

/-- Each `\bgamma_k^-` is traceless. -/
theorem gammaMinusMat_trace (n : ℕ) (k : Fin n) : (gammaMinusMat n k).trace = 0 := by
  induction n with
  | zero => exact k.elim0
  | succ n ih => induction k using Fin.lastCases <;> simp [ih]

/-- Every orthonormal basis vector matrix `\bgamma_a` is traceless. -/
theorem evenBasisVecMat_trace (n : ℕ) (a : Fin (2 * n)) :
    (evenBasisVecMat n a).trace = 0 := by
  rw [evenBasisVecMat_def]; split_ifs <;> simp [gammaPlusMat_trace, gammaMinusMat_trace]

@[simp]
theorem evenBasisVecMat_transpose (n : ℕ) (a : Fin (2 * n)) :
    (evenBasisVecMat n a)ᵀ =
      if a.val % 2 = 0 then evenBasisVecMat n a else -(evenBasisVecMat n a) := by
  rw [evenBasisVecMat_def]; split_ifs <;> simp

@[simp]
theorem evenBasisVecMat_map_conj (n : ℕ) (a : Fin (2 * n)) :
    (evenBasisVecMat n a).map (starRingEnd ℂ) =
      if a.val % 2 = 0 then evenBasisVecMat n a else -(evenBasisVecMat n a) := by
  rw [evenBasisVecMat_def]; split_ifs <;> simp

/-! ### 2. Ordered Multivectors & Chiral Basis Vectors -/

/-- Matrix representing the ordered basis `p`-vector `\bgamma_A`
indexed by `s : Finset (Fin (2 * n))` in increasing order. -/
def evenMultivectorMat (n : ℕ) (s : Finset (Fin (2 * n))) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((s.sort (· ≤ ·)).map (evenBasisVecMat n)).prod

/-- Matrix representing the reversed basis `p`-vector `\tilde{\bgamma}_A`. -/
def evenMultivectorRevMat (n : ℕ) (s : Finset (Fin (2 * n))) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((s.sort (· ≤ ·)).reverse.map (evenBasisVecMat n)).prod

/-- Unfolding lemma for `evenMultivectorMat`. -/
theorem evenMultivectorMat_def (n : ℕ) (s : Finset (Fin (2 * n))) :
    evenMultivectorMat n s = ((s.sort (· ≤ ·)).map (evenBasisVecMat n)).prod := rfl

/-- Unfolding lemma for `evenMultivectorRevMat`. -/
theorem evenMultivectorRevMat_def (n : ℕ) (s : Finset (Fin (2 * n))) :
    evenMultivectorRevMat n s = ((s.sort (· ≤ ·)).reverse.map (evenBasisVecMat n)).prod := rfl

@[simp]
theorem evenMultivectorMat_empty (n : ℕ) : evenMultivectorMat n ∅ = 1 := by
  simp [evenMultivectorMat_def]

@[simp]
theorem evenMultivectorMat_singleton (n : ℕ) (a : Fin (2 * n)) :
    evenMultivectorMat n {a} = evenBasisVecMat n a := by
  simp [evenMultivectorMat_def]

@[simp]
theorem evenMultivectorRevMat_empty (n : ℕ) : evenMultivectorRevMat n ∅ = 1 := by
  simp [evenMultivectorRevMat_def]

@[simp]
theorem evenMultivectorRevMat_singleton (n : ℕ) (a : Fin (2 * n)) :
    evenMultivectorRevMat n {a} = evenBasisVecMat n a := by
  simp [evenMultivectorRevMat_def]

private theorem neg_one_pow_succ_div_two (k : ℕ) :
    (-1 : ℂ) ^ ((k + 1) / 2) = (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k / 2) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * m) / 2 = m := by omega
    rw [h1, h2, pow_mul, neg_one_sq, one_pow, one_mul]
  · have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    rw [h1, h2, pow_succ, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, mul_neg_one,
      neg_one_mul]

private theorem anticommuting_prod_mul_left {α : Type*} {n : ℕ}
    (f : α → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hanti : ∀ {a b}, a ≠ b → f a * f b = -(f b * f a))
    {a : α} {l : List α} (ha : a ∉ l) :
    (l.map f).prod * f a = (-1 : ℂ) ^ l.length • (f a * (l.map f).prod) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hab : b ≠ a := fun e ↦ ha (by simp [e])
    have hal : a ∉ l := fun h ↦ ha (by simp [h])
    simp only [List.map_cons, List.prod_cons, List.length_cons, mul_assoc, ih hal]
    rw [mul_smul_comm, ← mul_assoc (f b), hanti hab, neg_mul, smul_neg, ← neg_one_smul ℂ,
      smul_smul, ← pow_succ', mul_assoc (f a)]

private theorem anticommuting_list_reverse_props {α : Type*} {n : ℕ}
    (f : α → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hsq : ∀ a, f a * f a = 1)
    (hanti : ∀ {a b}, a ≠ b → f a * f b = -(f b * f a)) :
    ∀ (l : List α), l.Nodup →
      (l.map f).prod * (l.reverse.map f).prod = 1 ∧
      (l.reverse.map f).prod * (l.map f).prod = 1 ∧
      (l.reverse.map f).prod = (-1 : ℂ) ^ (l.length / 2) • (l.map f).prod := by
  intro l hl
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ih1, ih2, ih3⟩ := ih hl.2
    have hcomm := anticommuting_prod_mul_left f hanti hl.1
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
        List.prod_append, List.map_nil, List.prod_nil, mul_one]
      calc f a * (l.map f).prod * ((l.reverse.map f).prod * f a)
          = f a * ((l.map f).prod * (l.reverse.map f).prod) * f a := by simp only [mul_assoc]
        _ = 1 := by rw [ih1, mul_one, hsq]
    · simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
        List.prod_append, List.map_nil, List.prod_nil, mul_one]
      rw [mul_assoc (l.reverse.map f).prod (f a), ← mul_assoc (f a) (f a), hsq, one_mul, ih2]
    · simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append,
        List.prod_append, List.map_nil, List.prod_nil, mul_one, List.length_cons]
      rw [ih3, smul_mul_assoc, hcomm, smul_smul, mul_comm ((-1 : ℂ) ^ (l.length / 2)),
        ← neg_one_pow_succ_div_two]

/-- The reverse of an orthonormal `p`-vector equals `(-1) ^ (p / 2)` times itself. -/
theorem evenMultivectorRevMat_eq (n : ℕ) (s : Finset (Fin (2 * n))) :
    evenMultivectorRevMat n s = (-1 : ℂ) ^ (s.card / 2) • evenMultivectorMat n s := by
  have h := (anticommuting_list_reverse_props (evenBasisVecMat n) (evenBasisVecMat_mul_self n)
    (evenBasisVecMat_anticomm n) (s.sort (· ≤ ·)) (s.sort_nodup _)).2.2
  simpa [evenMultivectorRevMat_def, evenMultivectorMat_def] using h

@[simp]
theorem evenMultivectorMat_mul_rev (n : ℕ) (s : Finset (Fin (2 * n))) :
    evenMultivectorMat n s * evenMultivectorRevMat n s = 1 :=
  (anticommuting_list_reverse_props (evenBasisVecMat n) (evenBasisVecMat_mul_self n)
    (evenBasisVecMat_anticomm n) (s.sort (· ≤ ·)) (s.sort_nodup _)).1

@[simp]
theorem evenMultivectorRevMat_mul (n : ℕ) (s : Finset (Fin (2 * n))) :
    evenMultivectorRevMat n s * evenMultivectorMat n s = 1 :=
  (anticommuting_list_reverse_props (evenBasisVecMat n) (evenBasisVecMat_mul_self n)
    (evenBasisVecMat_anticomm n) (s.sort (· ≤ ·)) (s.sort_nodup _)).2.1

/-- The square of an orthonormal basis `p`-vector is `(-1) ^ (p / 2) • 1`. -/
theorem evenMultivectorMat_mul_self (n : ℕ) (s : Finset (Fin (2 * n))) :
    evenMultivectorMat n s * evenMultivectorMat n s = (-1 : ℂ) ^ (s.card / 2) • 1 := by
  have h1 : evenMultivectorMat n s * ((-1 : ℂ) ^ (s.card / 2) • evenMultivectorMat n s) = 1 := by
    rw [← evenMultivectorRevMat_eq, evenMultivectorMat_mul_rev]
  have h2 := congrArg ((-1 : ℂ) ^ (s.card / 2) • ·) h1
  rw [mul_smul_comm, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_smul] at h2
  exact h2

/-- The chiral basis vector `\bgamma_k = (\bgamma_k^+ + i \bgamma_k^-) / √2`. -/
noncomputable def chiralVecMat (n : ℕ) (k : Fin n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((1 / (Real.sqrt 2 : ℂ))) • (gammaPlusMat n k + Complex.I • gammaMinusMat n k)

/-- The conjugate chiral basis vector `\bgamma_{\bar k} = (\bgamma_k^+ - i \bgamma_k^-) / √2`. -/
noncomputable def chiralBarVecMat (n : ℕ) (k : Fin n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((1 / (Real.sqrt 2 : ℂ))) • (gammaPlusMat n k - Complex.I • gammaMinusMat n k)

/-- Unfolding lemma for `chiralVecMat`. -/
theorem chiralVecMat_def (n : ℕ) (k : Fin n) :
    chiralVecMat n k =
      ((1 / (Real.sqrt 2 : ℂ))) • (gammaPlusMat n k + Complex.I • gammaMinusMat n k) := rfl

/-- Unfolding lemma for `chiralBarVecMat`. -/
theorem chiralBarVecMat_def (n : ℕ) (k : Fin n) :
    chiralBarVecMat n k =
      ((1 / (Real.sqrt 2 : ℂ))) • (gammaPlusMat n k - Complex.I • gammaMinusMat n k) := rfl

private theorem inv_sqrt_two_mul_two_eq :
    (1 / (Real.sqrt 2 : ℂ)) * 2 = (Real.sqrt 2 : ℂ) := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
  field_simp [hne]; exact hsq.symm

private theorem inv_sqrt_two_sq_eq :
    (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
  field_simp [hne]; exact hsq.symm

@[simp]
theorem chiralVecMat_succ_last (n : ℕ) :
    chiralVecMat (n + 1) (Fin.last n) = blockMat 0 ((Real.sqrt 2 : ℂ) • 1) 0 0 := by
  rw [chiralVecMat_def, gammaPlusMat_succ_last, gammaMinusMat_succ_last]
  simp only [blockMat_smul, blockMat_add, smul_zero, add_zero, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul, neg_one_smul, add_neg_cancel]
  rw [← two_smul ℂ (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), smul_smul,
    inv_sqrt_two_mul_two_eq]

@[simp]
theorem chiralBarVecMat_succ_last (n : ℕ) :
    chiralBarVecMat (n + 1) (Fin.last n) = blockMat 0 0 ((Real.sqrt 2 : ℂ) • 1) 0 := by
  rw [chiralBarVecMat_def, gammaPlusMat_succ_last, gammaMinusMat_succ_last]
  simp only [blockMat_smul, blockMat_sub, smul_zero, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul, neg_one_smul, sub_self, sub_neg_eq_add]
  rw [← two_smul ℂ (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), smul_smul,
    inv_sqrt_two_mul_two_eq]

@[simp]
theorem chiralVecMat_succ_castSucc (n : ℕ) (k : Fin n) :
    chiralVecMat (n + 1) k.castSucc = liftOddMat (chiralVecMat n k) := by
  simp [chiralVecMat_def, liftSignedMat_def]

@[simp]
theorem chiralBarVecMat_succ_castSucc (n : ℕ) (k : Fin n) :
    chiralBarVecMat (n + 1) k.castSucc = liftOddMat (chiralBarVecMat n k) := by
  rw [chiralBarVecMat_def, gammaPlusMat_succ_castSucc, gammaMinusMat_succ_castSucc,
    ← liftSignedMat_smul, ← liftSignedMat_sub, ← liftSignedMat_smul, chiralBarVecMat_def]

/-- Block matrix product `\bgamma_n \bgamma_{\bar n}` in the chiral representation. -/
theorem chiralVecMat_mul_chiralBarVecMat_succ_last (n : ℕ) :
    chiralVecMat (n + 1) (Fin.last n) * chiralBarVecMat (n + 1) (Fin.last n) =
      blockMat ((2 : ℂ) • 1) 0 0 0 := by
  rw [chiralVecMat_succ_last, chiralBarVecMat_succ_last]; simp [smul_smul]; norm_cast

/-- Block matrix product `\bgamma_{\bar n} \bgamma_n` in the chiral representation. -/
theorem chiralBarVecMat_mul_chiralVecMat_succ_last (n : ℕ) :
    chiralBarVecMat (n + 1) (Fin.last n) * chiralVecMat (n + 1) (Fin.last n) =
      blockMat 0 0 0 ((2 : ℂ) • 1) := by
  rw [chiralVecMat_succ_last, chiralBarVecMat_succ_last]; simp [smul_smul]; norm_cast

@[simp]
theorem chiralVecMat_mul_self (n : ℕ) (k : Fin n) :
    chiralVecMat n k * chiralVecMat n k = 0 := by
  rw [chiralVecMat_def, smul_mul_smul_comm, mul_add, add_mul, add_mul]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Complex.I_mul_I, gammaPlusMat_mul_self,
    gammaMinusMat_mul_self, gammaPlusMat_mul_gammaMinusMat_anticomm n k k]
  module

@[simp]
theorem chiralBarVecMat_mul_self (n : ℕ) (k : Fin n) :
    chiralBarVecMat n k * chiralBarVecMat n k = 0 := by
  rw [chiralBarVecMat_def, smul_mul_smul_comm, mul_sub, sub_mul, sub_mul]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Complex.I_mul_I, gammaPlusMat_mul_self,
    gammaMinusMat_mul_self, gammaPlusMat_mul_gammaMinusMat_anticomm n k k]
  module

/-- Anticommutation normalization `\bgamma_k \bgamma_{\bar k} + \bgamma_{\bar k} \bgamma_k = 2`. -/
theorem chiralVecMat_mul_add_mul_chiralBarVecMat (n : ℕ) (k : Fin n) :
    chiralVecMat n k * chiralBarVecMat n k + chiralBarVecMat n k * chiralVecMat n k =
      (2 : ℂ) • 1 := by
  rw [chiralVecMat_def, chiralBarVecMat_def, smul_mul_smul_comm, smul_mul_smul_comm,
    inv_sqrt_two_sq_eq, mul_sub, add_mul, add_mul, mul_add, sub_mul, sub_mul]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Complex.I_mul_I, gammaPlusMat_mul_self,
    gammaMinusMat_mul_self, gammaPlusMat_mul_gammaMinusMat_anticomm n k k]
  module

/-- Relation between chiral wedge bivectors and orthonormal bivectors. -/
theorem chiralBivec_eq_chiralVec_comm (n : ℕ) (k : Fin n) :
    (-Complex.I) • (gammaPlusMat n k * gammaMinusMat n k) =
      (1 / 2 : ℂ) • (chiralVecMat n k * chiralBarVecMat n k -
        chiralBarVecMat n k * chiralVecMat n k) := by
  rw [chiralVecMat_def, chiralBarVecMat_def, smul_mul_smul_comm, smul_mul_smul_comm,
    inv_sqrt_two_sq_eq, mul_sub, add_mul, add_mul, mul_add, sub_mul, sub_mul]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Complex.I_mul_I, gammaPlusMat_mul_self,
    gammaMinusMat_mul_self, gammaPlusMat_mul_gammaMinusMat_anticomm n k k]
  module

@[simp]
theorem chiralVecMat_map_conj (n : ℕ) (k : Fin n) :
    (chiralVecMat n k).map (starRingEnd ℂ) = chiralVecMat n k := by
  rw [chiralVecMat_def, map_conj_smul, map_conj_add, map_conj_smul, gammaPlusMat_map_conj,
    gammaMinusMat_map_conj, map_div₀, map_one, Complex.conj_ofReal, Complex.conj_I, neg_smul,
    smul_neg, neg_neg]

@[simp]
theorem chiralBarVecMat_map_conj (n : ℕ) (k : Fin n) :
    (chiralBarVecMat n k).map (starRingEnd ℂ) = chiralBarVecMat n k := by
  rw [chiralBarVecMat_def, map_conj_smul, map_conj_sub, map_conj_smul, gammaPlusMat_map_conj,
    gammaMinusMat_map_conj, map_div₀, map_one, Complex.conj_ofReal, Complex.conj_I, neg_smul,
    smul_neg, neg_neg]

/-! ### 3. Pseudoscalar and Chiral Operator -/

/-- The pseudoscalar `I_{2n} = \bgamma_1^+ \bgamma_1^- \cdots \bgamma_n^+ \bgamma_n^-`. -/
def evenPseudoscalarMat (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  evenMultivectorMat n Finset.univ

/-- Unfolding lemma for `evenPseudoscalarMat`. -/
theorem evenPseudoscalarMat_def (n : ℕ) :
    evenPseudoscalarMat n = evenMultivectorMat n Finset.univ := rfl

/-- The chiral operator `\varkappa_{2n} = (-i)^n I_{2n}`. -/
def evenChiralOpMat (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (-Complex.I) ^ n • evenPseudoscalarMat n

/-- Unfolding lemma for `evenChiralOpMat`. -/
theorem evenChiralOpMat_def (n : ℕ) :
    evenChiralOpMat n = (-Complex.I) ^ n • evenPseudoscalarMat n := rfl

private theorem list_ofFn_pair_prod {M : Type*} [Monoid M] (n : ℕ) (f : Fin (2 * n) → M) :
    ((List.finRange (2 * n)).map f).prod =
      (List.ofFn fun k : Fin n ↦ f ⟨2 * k.val, by omega⟩ * f ⟨2 * k.val + 1, by omega⟩).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfin : List.finRange (2 * (n + 1)) =
        (List.finRange (2 * n)).map (Fin.castLE (by omega)) ++
          [⟨2 * n, by omega⟩, ⟨2 * n + 1, by omega⟩] := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        have hlen : (List.map (Fin.castLE (by omega : 2 * n ≤ 2 * (n + 1)))
            (List.finRange (2 * n))).length = 2 * n := by simp
        by_cases hi : i < 2 * n
        · rw [List.getElem_append_left (by omega), List.getElem_map, List.getElem_finRange]
          ext; simp
        · have hi' : i = 2 * n ∨ i = 2 * n + 1 := by simp at h1; omega
          rw [List.getElem_append_right (by omega)]
          rcases hi' with rfl | rfl <;> simp [hlen]
    rw [hfin, List.map_append, List.prod_append, List.map_map, Function.comp_def,
      ih (fun a ↦ f (a.castLE (by omega)))]
    simp only [List.ofFn_succ_last, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      List.map_cons, List.map_nil]
    rfl

/-- Pairs decomposition `I_{2n} = \prod_{k=1}^n \bgamma_k^+ \bgamma_k^-`. -/
theorem evenPseudoscalarMat_eq_prod_pairs (n : ℕ) :
    evenPseudoscalarMat n =
      (List.ofFn fun k : Fin n ↦ gammaPlusMat n k * gammaMinusMat n k).prod := by
  rw [evenPseudoscalarMat_def, evenMultivectorMat_def, Fin.sort_univ, list_ofFn_pair_prod]
  congr 1; ext k; simp

/-- Decomposition `\varkappa_{2n} = \prod_{k=1}^n (-i) \bgamma_k^+ \bgamma_k^-`. -/
theorem evenChiralOpMat_eq_prod_bivecs (n : ℕ) :
    evenChiralOpMat n =
      (List.ofFn fun k : Fin n ↦ (-Complex.I) • (gammaPlusMat n k * gammaMinusMat n k)).prod := by
  rw [evenChiralOpMat_def, evenPseudoscalarMat_eq_prod_pairs]
  have hl : ∀ {m : ℕ} (c : ℂ) (l : List (Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)),
      c ^ l.length • l.prod = (l.map (c • ·)).prod := by
    intro m c l
    induction l with
    | nil => simp
    | cons x xs ihl =>
      simp only [List.length_cons, List.prod_cons, List.map_cons, pow_succ', smul_mul_assoc, ← ihl]
      rw [mul_smul_comm, smul_smul]
  calc (-Complex.I) ^ n • (List.ofFn fun k : Fin n ↦ gammaPlusMat n k * gammaMinusMat n k).prod
      = (-Complex.I) ^ (List.ofFn fun k : Fin n ↦ gammaPlusMat n k * gammaMinusMat n k).length •
          (List.ofFn fun k : Fin n ↦ gammaPlusMat n k * gammaMinusMat n k).prod := by
        rw [List.length_ofFn]
    _ = ((List.ofFn fun k : Fin n ↦ gammaPlusMat n k * gammaMinusMat n k).map
          ((-Complex.I) • ·)).prod := hl (-Complex.I) _
    _ = (List.ofFn fun k : Fin n ↦ (-Complex.I) • (gammaPlusMat n k * gammaMinusMat n k)).prod := by
        rw [List.map_ofFn]; rfl

@[simp]
theorem evenChiralOpMat_zero : evenChiralOpMat 0 = 1 := by
  simp [evenChiralOpMat_eq_prod_bivecs]

@[simp]
theorem evenChiralOpMat_succ (n : ℕ) :
    evenChiralOpMat (n + 1) = blockMat (evenChiralOpMat n) 0 0 (-(evenChiralOpMat n)) := by
  rw [evenChiralOpMat_eq_prod_bivecs (n + 1), List.ofFn_succ_last, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one]
  have hhom : ∀ l : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      (l.map liftEvenMat).prod = liftEvenMat l.prod := by
    intro l; induction l with | nil => simp | cons x xs ihl => simp [ihl]
  have hmap : (List.ofFn fun k : Fin n ↦
      (-Complex.I) • (gammaPlusMat (n + 1) k.castSucc * gammaMinusMat (n + 1) k.castSucc)) =
      (List.ofFn fun k : Fin n ↦ (-Complex.I) • (gammaPlusMat n k * gammaMinusMat n k)).map
        liftEvenMat := by
    rw [List.map_ofFn]
    congr 1; ext k
    rw [gammaPlusMat_succ_castSucc, gammaMinusMat_succ_castSucc, liftSignedMat_mul, neg_one_mul,
      neg_neg, ← liftSignedMat_smul]
    rfl
  rw [hmap, hhom, ← evenChiralOpMat_eq_prod_bivecs, gammaPlusMat_succ_last,
    gammaMinusMat_succ_last]
  simp [liftSignedMat_def, smul_smul]

/-- `I_{2n} = i^n \varkappa_{2n}`. -/
theorem evenPseudoscalarMat_eq (n : ℕ) :
    evenPseudoscalarMat n = Complex.I ^ n • evenChiralOpMat n := by
  rw [evenChiralOpMat_def, smul_smul, ← mul_pow]; simp

@[simp]
theorem evenChiralOpMat_mul_self (n : ℕ) :
    evenChiralOpMat n * evenChiralOpMat n = 1 := by
  induction n with | zero => simp | succ n ih => simp [ih]

/-- `I_{2n}^2 = (-1)^n`. -/
theorem evenPseudoscalarMat_mul_self (n : ℕ) :
    evenPseudoscalarMat n * evenPseudoscalarMat n = (-1 : ℂ) ^ n • 1 := by
  rw [evenPseudoscalarMat_eq, smul_mul_smul_comm, evenChiralOpMat_mul_self, ← pow_add,
    ← two_mul, pow_mul, Complex.I_sq]

@[simp]
theorem evenChiralOpMat_map_conj (n : ℕ) :
    (evenChiralOpMat n).map (starRingEnd ℂ) = evenChiralOpMat n := by
  induction n with
  | zero => rw [evenChiralOpMat_zero, map_conj_one]
  | succ n ih => rw [evenChiralOpMat_succ, blockMat_map_conj, map_conj_zero, map_conj_neg, ih]

@[simp]
theorem evenChiralOpMat_transpose (n : ℕ) :
    (evenChiralOpMat n)ᵀ = evenChiralOpMat n := by
  induction n with | zero => simp | succ n ih => simp [ih]

@[simp]
theorem evenChiralOpMat_conjTranspose (n : ℕ) :
    (evenChiralOpMat n)ᴴ = evenChiralOpMat n := by
  induction n with | zero => simp | succ n ih => simp [ih]

/-- `\varkappa_{2n}` is Hermitian. -/
theorem evenChiralOpMat_isHermitian (n : ℕ) : (evenChiralOpMat n).IsHermitian :=
  evenChiralOpMat_conjTranspose n

/-- `\varkappa_{2n}` is unitary. -/
theorem evenChiralOpMat_mem_unitary (n : ℕ) :
    evenChiralOpMat n ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, evenChiralOpMat_conjTranspose,
    evenChiralOpMat_mul_self]

/-- `\varkappa_{2n}` anticommutes with every orthonormal basis vector matrix `\bgamma_a`. -/
theorem evenChiralOpMat_mul_evenBasisVecMat (n : ℕ) (a : Fin (2 * n)) :
    evenChiralOpMat n * evenBasisVecMat n a = -(evenBasisVecMat n a * evenChiralOpMat n) := by
  induction n with
  | zero => exact a.elim0
  | succ n ih =>
    by_cases ha : a.val < 2 * n
    · have ha' : a = ⟨(⟨a.val, ha⟩ : Fin (2 * n)).val, by omega⟩ := Fin.ext rfl
      rw [ha', evenBasisVecMat_succ_castAdd, evenChiralOpMat_succ]
      simp [liftSignedMat_def, ih ⟨a.val, ha⟩]
    · have ha' : a.val = 2 * n ∨ a.val = 2 * n + 1 := by omega
      rcases ha' with h | h
      · have hfin : a = ⟨2 * n, by omega⟩ := Fin.ext h
        rw [hfin, evenBasisVecMat_succ_two_mul_last, gammaPlusMat_succ_last, evenChiralOpMat_succ]
        simp
      · have hfin : a = ⟨2 * n + 1, by omega⟩ := Fin.ext h
        rw [hfin, evenBasisVecMat_succ_two_mul_last_add_one, gammaMinusMat_succ_last,
          evenChiralOpMat_succ]
        simp

/-- Eigenvalue of `\varkappa_{2n}` on a chiral basis spinor `\bepsilon_a`: `(-1)^{#down(a)}`. -/
theorem evenChiralOpMat_mulVec_basisSpinor (n : ℕ) (a : Fin n → Bool) :
    evenChiralOpMat n *ᵥ basisSpinor n a =
      ((-1 : ℂ) ^ (Finset.univ.filter fun k : Fin n ↦ a k = false).card) • basisSpinor n a := by
  induction n with
  | zero => ext i; simp
  | succ n ih =>
    let aInit : Fin n → Bool := fun k ↦ a k.castSucc
    have huniv : (Finset.univ : Finset (Fin (n + 1))) =
        insert (Fin.last n) (Finset.univ.image Fin.castSucc) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
      exact Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) x
    have hnot : Fin.last n ∉ (Finset.univ.image Fin.castSucc).filter fun k ↦ a k = false := by
      simp
    have himg : ((Finset.univ.image Fin.castSucc).filter fun k ↦ a k = false).card =
        (Finset.univ.filter fun k : Fin n ↦ aInit k = false).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
    have hcard : (Finset.univ.filter fun k : Fin (n + 1) ↦ a k = false).card =
        (Finset.univ.filter fun k : Fin n ↦ aInit k = false).card +
          if a (Fin.last n) = false then 1 else 0 := by
      rw [huniv, Finset.filter_insert]
      split_ifs with hlast
      · rw [Finset.card_insert_of_notMem hnot, himg, add_comm]
      · rw [himg, add_zero]
    have hih := ih aInit
    cases hlast : a (Fin.last n)
    · have hpow : (-1 : ℂ) ^ ((Finset.univ.filter fun k : Fin n ↦ aInit k = false).card + 1) =
          -((-1 : ℂ) ^ (Finset.univ.filter fun k : Fin n ↦ aInit k = false).card) := by
        rw [pow_add, pow_one, mul_neg_one]
      rw [basisSpinor_succ_false a hlast, evenChiralOpMat_succ, blockMat_mulVec_stackVec, hcard,
        ite_eq_left hlast, hpow]
      simp only [mulVec_zero, zero_mulVec, zero_add, add_zero, smul_zero, Matrix.neg_mulVec,
        ← stackVec_smul]
      exact congrArg (stackVec 0) (by
        rw [show (fun k : Fin n ↦ a k.castSucc) = aInit from rfl, hih, ← neg_smul])
    · rw [basisSpinor_succ_true a hlast, evenChiralOpMat_succ, blockMat_mulVec_stackVec, hcard,
        ite_eq_right (by simp [hlast]), add_zero]
      simp only [mulVec_zero, zero_mulVec, add_zero, smul_zero, ← stackVec_smul]
      exact congrArg (stackVec · 0) (by
        rw [show (fun k : Fin n ↦ a k.castSucc) = aInit from rfl, hih])

/-! ### 4. Spinor Metrics in Even Dimensions -/

/-- Standard spinor metric `\varepsilon_{2n} = \prod_{k=1}^n \bgamma_k^+`. -/
def evenSpinorMetric (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (List.ofFn (gammaPlusMat n)).prod

/-- Alternative spinor metric `\varepsilon_{\mathrm{alt}, 2n} = \prod_{k=1}^n i \bgamma_k^-`. -/
def evenAltSpinorMetric (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (List.ofFn fun k ↦ Complex.I • gammaMinusMat n k).prod

/-- Unfolding lemma for `evenSpinorMetric`. -/
theorem evenSpinorMetric_def (n : ℕ) :
    evenSpinorMetric n = (List.ofFn (gammaPlusMat n)).prod := rfl

/-- Unfolding lemma for `evenAltSpinorMetric`. -/
theorem evenAltSpinorMetric_def (n : ℕ) :
    evenAltSpinorMetric n = (List.ofFn fun k ↦ Complex.I • gammaMinusMat n k).prod := rfl

@[simp]
theorem evenSpinorMetric_zero : evenSpinorMetric 0 = 1 := by simp [evenSpinorMetric_def]

@[simp]
theorem evenAltSpinorMetric_zero : evenAltSpinorMetric 0 = 1 := by simp [evenAltSpinorMetric_def]

private theorem list_map_liftOddMat_prod {n : ℕ}
    (l : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) :
    (l.map liftOddMat).prod = liftSignedMat ((-1 : ℂ) ^ l.length) l.prod := by
  induction l with | nil => simp | cons x xs ih => simp [ih, pow_succ']

@[simp]
theorem evenSpinorMetric_succ (n : ℕ) :
    evenSpinorMetric (n + 1) =
      blockMat 0 (evenSpinorMetric n) (((-1 : ℂ) ^ n) • evenSpinorMetric n) 0 := by
  rw [evenSpinorMetric_def, List.ofFn_succ_last, List.prod_append, List.prod_cons, List.prod_nil,
    mul_one]
  have hmap : List.ofFn (fun k : Fin n ↦ gammaPlusMat (n + 1) k.castSucc) =
      (List.ofFn (gammaPlusMat n)).map liftOddMat := by
    rw [List.map_ofFn]; congr 1; ext k; simp
  rw [hmap, list_map_liftOddMat_prod, List.length_ofFn, ← evenSpinorMetric_def,
    gammaPlusMat_succ_last]
  simp [liftSignedMat_def]

@[simp]
theorem evenAltSpinorMetric_succ (n : ℕ) :
    evenAltSpinorMetric (n + 1) =
      blockMat 0 (evenAltSpinorMetric n) (((-1 : ℂ) ^ (n + 1)) • evenAltSpinorMetric n) 0 := by
  rw [evenAltSpinorMetric_def, List.ofFn_succ_last, List.prod_append, List.prod_cons, List.prod_nil,
    mul_one]
  have hmap : List.ofFn (fun k : Fin n ↦ Complex.I • gammaMinusMat (n + 1) k.castSucc) =
      (List.ofFn (fun k : Fin n ↦ Complex.I • gammaMinusMat n k)).map liftOddMat := by
    rw [List.map_ofFn]; congr 1; ext k; simp
  rw [hmap, list_map_liftOddMat_prod, List.length_ofFn, ← evenAltSpinorMetric_def,
    gammaMinusMat_succ_last]
  simp [liftSignedMat_def, smul_smul, Complex.I_mul_I, pow_succ]

/-- Alternative spinor metric equals `\varkappa_{2n} \varepsilon_{2n}`. -/
theorem evenAltSpinorMetric_eq_evenChiralOpMat_mul (n : ℕ) :
    evenAltSpinorMetric n = evenChiralOpMat n * evenSpinorMetric n := by
  induction n with | zero => simp | succ n ih => simp [ih, pow_succ']

/-- Commutation `\varkappa_{2n} \varepsilon_{2n} = (-1)^n \varepsilon_{2n} \varkappa_{2n}`. -/
theorem evenChiralOpMat_mul_evenSpinorMetric (n : ℕ) :
    evenChiralOpMat n * evenSpinorMetric n =
      ((-1 : ℂ) ^ n) • (evenSpinorMetric n * evenChiralOpMat n) := by
  induction n with | zero => simp | succ n ih => simp [ih, pow_succ, smul_smul]

@[simp]
theorem evenSpinorMetric_map_conj (n : ℕ) :
    (evenSpinorMetric n).map (starRingEnd ℂ) = evenSpinorMetric n := by
  induction n with
  | zero => rw [evenSpinorMetric_zero, map_conj_one]
  | succ n ih =>
    rw [evenSpinorMetric_succ, blockMat_map_conj, map_conj_zero, map_conj_smul, ih]; simp

@[simp]
theorem evenAltSpinorMetric_map_conj (n : ℕ) :
    (evenAltSpinorMetric n).map (starRingEnd ℂ) = evenAltSpinorMetric n := by
  rw [evenAltSpinorMetric_eq_evenChiralOpMat_mul]
  change ((starRingEnd ℂ).mapMatrix (evenChiralOpMat n * evenSpinorMetric n)) = _
  rw [map_mul]
  change (evenChiralOpMat n).map (starRingEnd ℂ) * (evenSpinorMetric n).map (starRingEnd ℂ) = _
  rw [evenChiralOpMat_map_conj, evenSpinorMetric_map_conj]

@[simp]
theorem evenSpinorMetric_mul_transpose (n : ℕ) :
    evenSpinorMetric n * (evenSpinorMetric n)ᵀ = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [evenSpinorMetric_succ, blockMat_transpose, transpose_zero, transpose_smul,
      blockMat_mul, mul_zero, zero_mul, add_zero, zero_add, ih, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_zero]
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, blockMat_one]

@[simp]
theorem evenSpinorMetric_transpose_mul (n : ℕ) :
    (evenSpinorMetric n)ᵀ * evenSpinorMetric n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [evenSpinorMetric_succ, blockMat_transpose, transpose_zero, transpose_smul,
      blockMat_mul, mul_zero, zero_mul, add_zero, zero_add, ih, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_zero]
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, blockMat_one]

@[simp]
theorem evenAltSpinorMetric_mul_transpose (n : ℕ) :
    evenAltSpinorMetric n * (evenAltSpinorMetric n)ᵀ = 1 := by
  rw [evenAltSpinorMetric_eq_evenChiralOpMat_mul, Matrix.transpose_mul, evenChiralOpMat_transpose,
    mul_assoc, ← mul_assoc (evenSpinorMetric n), evenSpinorMetric_mul_transpose, one_mul,
    evenChiralOpMat_mul_self]

@[simp]
theorem evenAltSpinorMetric_transpose_mul (n : ℕ) :
    (evenAltSpinorMetric n)ᵀ * evenAltSpinorMetric n = 1 := by
  rw [evenAltSpinorMetric_eq_evenChiralOpMat_mul, Matrix.transpose_mul, evenChiralOpMat_transpose,
    mul_assoc, ← mul_assoc (evenChiralOpMat n), evenChiralOpMat_mul_self, one_mul,
    evenSpinorMetric_transpose_mul]

private theorem pow_add_div_four_even_succ (n : ℕ) :
    (-1 : ℂ) ^ ((2 * (n + 1) + 1) / 4) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ ((2 * n + 1) / 4) := by
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · have h1 : (2 * (2 * q + 1) + 1) / 4 = q := by omega
    have h2 : (2 * (2 * q) + 1) / 4 = q := by omega
    rw [h1, h2, pow_mul, neg_one_sq, one_pow, one_mul]
  · have h1 : (2 * (2 * q + 1 + 1) + 1) / 4 = q + 1 := by omega
    have h2 : (2 * (2 * q + 1) + 1) / 4 = q := by omega
    rw [h1, h2, pow_succ, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, mul_neg_one,
      neg_one_mul]

private theorem pow_div_four_alt_eq (n : ℕ) :
    (-1 : ℂ) ^ ((2 * n + 2) / 4) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ ((2 * n + 1) / 4) := by
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · have h1 : (2 * (2 * q) + 2) / 4 = q := by omega
    have h2 : (2 * (2 * q) + 1) / 4 = q := by omega
    rw [h1, h2, pow_mul, neg_one_sq, one_pow, one_mul]
  · have h1 : (2 * (2 * q + 1) + 2) / 4 = q + 1 := by omega
    have h2 : (2 * (2 * q + 1) + 1) / 4 = q := by omega
    rw [h1, h2, pow_succ, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, mul_neg_one,
      neg_one_mul]

/-- Table 1 and `\label{pspinormetricsquared}` for standard
spinor metric `\varepsilon_{2n}` in even dimensions. -/
theorem evenSpinorMetric_mul_self (n : ℕ) :
    evenSpinorMetric n * evenSpinorMetric n = ((-1 : ℂ) ^ ((2 * n + 1) / 4)) • 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [evenSpinorMetric_succ, blockMat_mul, mul_zero, zero_mul, add_zero, zero_add,
      mul_smul_comm, smul_mul_assoc, ih, smul_smul, ← pow_add_div_four_even_succ,
      ← blockMat_one, blockMat_smul, smul_zero]

/-- Symmetry `\label{symmetrypspinormetric}` for standard spinor metric `\varepsilon_{2n}` in
even dimensions. -/
theorem evenSpinorMetric_transpose_eq_sign_smul (n : ℕ) :
    (evenSpinorMetric n)ᵀ = ((-1 : ℂ) ^ ((2 * n + 1) / 4)) • evenSpinorMetric n := by
  have h1 := congrArg ((evenSpinorMetric n)ᵀ * ·) (evenSpinorMetric_mul_self n)
  rw [← mul_assoc, evenSpinorMetric_transpose_mul, one_mul, mul_smul_comm, mul_one] at h1
  have h2 := congrArg (((-1 : ℂ) ^ ((2 * n + 1) / 4)) • ·) h1
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h2
  exact h2.symm

/-- Table 1 for alternative spinor metric
`\varepsilon_{\mathrm{alt}, 2n}` in even dimensions. -/
theorem evenAltSpinorMetric_mul_self (n : ℕ) :
    evenAltSpinorMetric n * evenAltSpinorMetric n = ((-1 : ℂ) ^ ((2 * n + 2) / 4)) • 1 := by
  have hswap : evenSpinorMetric n * evenChiralOpMat n =
      (-1 : ℂ) ^ n • (evenChiralOpMat n * evenSpinorMetric n) := by
    have h := congrArg ((-1 : ℂ) ^ n • ·) (evenChiralOpMat_mul_evenSpinorMetric n)
    rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h
    exact h.symm
  rw [evenAltSpinorMetric_eq_evenChiralOpMat_mul, pow_div_four_alt_eq]
  calc evenChiralOpMat n * evenSpinorMetric n * (evenChiralOpMat n * evenSpinorMetric n)
      = evenChiralOpMat n * (evenSpinorMetric n * evenChiralOpMat n) * evenSpinorMetric n := by
        simp only [mul_assoc]
    _ = (-1 : ℂ) ^ n • ((evenChiralOpMat n * evenChiralOpMat n) *
          (evenSpinorMetric n * evenSpinorMetric n)) := by
        rw [hswap, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
    _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ ((2 * n + 1) / 4)) • 1 := by
        rw [evenChiralOpMat_mul_self, one_mul, evenSpinorMetric_mul_self, smul_smul]

/-- Symmetry `\label{symmetrypspinormetric}` for alternative spinor metric
`\varepsilon_{\mathrm{alt}, 2n}` in even dimensions. -/
theorem evenAltSpinorMetric_transpose_eq_sign_smul (n : ℕ) :
    (evenAltSpinorMetric n)ᵀ = ((-1 : ℂ) ^ ((2 * n + 2) / 4)) • evenAltSpinorMetric n := by
  have h1 := congrArg ((evenAltSpinorMetric n)ᵀ * ·) (evenAltSpinorMetric_mul_self n)
  rw [← mul_assoc, evenAltSpinorMetric_transpose_mul, one_mul, mul_smul_comm, mul_one] at h1
  have h2 := congrArg (((-1 : ℂ) ^ ((2 * n + 2) / 4)) • ·) h1
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h2
  exact h2.symm

/-- Action of `\varepsilon_{2n}` on chiral basis spinors (`\label{signpspinormetric}`, even
dimensions). -/
theorem evenSpinorMetric_mulVec_basisSpinor (n : ℕ) (a : Fin n → Bool) :
    evenSpinorMetric n *ᵥ basisSpinor n a =
      (∏ k : Fin n, if a k then (-1 : ℂ) ^ (k : ℕ) else 1) • basisSpinor n (bitFlip a) := by
  induction n with
  | zero => ext i; simp
  | succ n ih =>
    let aInit : Fin n → Bool := fun k ↦ a k.castSucc
    have hprod : (∏ k : Fin (n + 1), if a k then (-1 : ℂ) ^ (k : ℕ) else 1) =
        (if a (Fin.last n) then (-1 : ℂ) ^ n else 1) *
          (∏ k : Fin n, if aInit k then (-1 : ℂ) ^ (k : ℕ) else 1) := by
      rw [Fin.prod_univ_castSucc, mul_comm]; rfl
    have hih := ih aInit
    cases hlast : a (Fin.last n)
    · have hflip : (bitFlip a) (Fin.last n) = true := by simp [hlast]
      rw [basisSpinor_succ_false a hlast, basisSpinor_succ_true (bitFlip a) hflip,
        evenSpinorMetric_succ, blockMat_mulVec_stackVec, hprod, ite_eq_right (by simp [hlast]),
        one_mul]
      simp only [mulVec_zero, zero_mulVec, add_zero, zero_add, smul_zero, ← stackVec_smul]
      exact congrArg (stackVec · 0) (by
        rw [show (fun k : Fin n ↦ a k.castSucc) = aInit from rfl, hih]; rfl)
    · have hflip : (bitFlip a) (Fin.last n) = false := by simp [hlast]
      rw [basisSpinor_succ_true a hlast, basisSpinor_succ_false (bitFlip a) hflip,
        evenSpinorMetric_succ, blockMat_mulVec_stackVec, hprod, ite_eq_left hlast]
      simp only [mulVec_zero, zero_mulVec, add_zero, smul_zero, Matrix.smul_mulVec,
        ← stackVec_smul]
      exact congrArg (stackVec 0) (by
        rw [show (fun k : Fin n ↦ a k.castSucc) = aInit from rfl, hih, smul_smul]; rfl)

/-- Action of `\varepsilon_{\mathrm{alt}, 2n}` on chiral basis spinors
(`\label{signaltpspinormetric}`, even dimensions). -/
theorem evenAltSpinorMetric_mulVec_basisSpinor (n : ℕ) (a : Fin n → Bool) :
    evenAltSpinorMetric n *ᵥ basisSpinor n a =
      (∏ k : Fin n, if a k then (-1 : ℂ) ^ ((k : ℕ) + 1) else 1) • basisSpinor n (bitFlip a) := by
  rw [evenAltSpinorMetric_eq_evenChiralOpMat_mul, ← Matrix.mulVec_mulVec,
    evenSpinorMetric_mulVec_basisSpinor, Matrix.mulVec_smul, evenChiralOpMat_mulVec_basisSpinor,
    smul_smul]
  congr 1
  have hcard : (Finset.univ.filter fun k : Fin n ↦ bitFlip a k = false).card =
      (Finset.univ.filter fun k : Fin n ↦ a k = true).card := by
    congr 1; ext k; simp
  rw [hcard, ← Finset.prod_filter (p := fun k : Fin n ↦ a k = true),
    ← Finset.prod_filter (p := fun k : Fin n ↦ a k = true)]
  simp only [Finset.prod_pow_eq_pow_sum, ← pow_add]
  have hsum : ∑ k ∈ Finset.univ.filter fun k : Fin n ↦ a k = true, (k : ℕ) +
      (Finset.univ.filter fun k : Fin n ↦ a k = true).card =
      ∑ k ∈ Finset.univ.filter fun k : Fin n ↦ a k = true, ((k : ℕ) + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum]

/-- Table 2 and `\label{pspinormetriccommutep}` for standard
spinor metric `\varepsilon_{2n}`:
`\bgamma_a^\top \varepsilon_{2n} = (-1)^{n+1} \varepsilon_{2n} \bgamma_a`. -/
theorem evenBasisVecMat_transpose_mul_evenSpinorMetric (n : ℕ) (a : Fin (2 * n)) :
    (evenBasisVecMat n a)ᵀ * evenSpinorMetric n =
      ((-1 : ℂ) ^ ((2 * n + 3) / 2)) • (evenSpinorMetric n * evenBasisVecMat n a) := by
  have hpow : ∀ m, (-1 : ℂ) ^ ((2 * m + 3) / 2) = (-1 : ℂ) ^ (m + 1) := fun m ↦ by
    have : (2 * m + 3) / 2 = m + 1 := by omega
    rw [this]
  rw [hpow]
  induction n with
  | zero => exact a.elim0
  | succ n ih =>
    by_cases ha : a.val < 2 * n
    · let a0 : Fin (2 * n) := ⟨a.val, ha⟩
      have ha' : a = ⟨a0.val, by omega⟩ := Fin.ext rfl
      rw [ha', evenBasisVecMat_succ_castAdd a0, liftSignedMat_transpose]
      simp only [liftSignedMat_def, evenSpinorMetric_succ, blockMat_mul, blockMat_smul, mul_zero,
        zero_mul, add_zero, zero_add, smul_zero, mul_smul_comm, smul_mul_assoc, smul_smul]
      rw [ih a0, smul_smul]
      have hs1 : (-1 : ℂ) ^ (n + 1) = (-1 : ℂ) ^ (n + 1 + 1) * (-1 : ℂ) := by
        rw [pow_succ (-1 : ℂ) (n + 1)]; ring
      rw [hs1]
      have hs2 : (-1 : ℂ) ^ n * (-1 : ℂ) * ((-1 : ℂ) ^ (n + 1 + 1) * (-1 : ℂ)) =
          (-1 : ℂ) ^ (n + 1 + 1) * (-1 : ℂ) ^ n := by
        rw [pow_succ (-1 : ℂ) (n + 1), pow_succ (-1 : ℂ) n]; ring
      rw [hs2]
    · have ha' : a.val = 2 * n ∨ a.val = 2 * n + 1 := by omega
      rcases ha' with h | h
      · have hfin : a = ⟨2 * n, by omega⟩ := Fin.ext h
        rw [hfin, evenBasisVecMat_succ_two_mul_last, gammaPlusMat_succ_last, evenSpinorMetric_succ]
        simp only [blockMat_transpose, transpose_zero, transpose_one, blockMat_mul, mul_zero,
          Algebra.mul_smul_comm, one_mul, zero_add, zero_mul, add_zero, smul_zero, mul_one,
          blockMat_smul, pow_succ, smul_smul]
        have hs1 : (-1 : ℂ) ^ n * -1 * -1 = (-1 : ℂ) ^ n := by ring
        have hs2 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        rw [hs1, hs2, one_smul]
      · have hfin : a = ⟨2 * n + 1, by omega⟩ := Fin.ext h
        rw [hfin, evenBasisVecMat_succ_two_mul_last_add_one, gammaMinusMat_succ_last,
          evenSpinorMetric_succ]
        simp only [neg_smul, blockMat_transpose, transpose_zero, transpose_smul, transpose_one,
          transpose_neg, blockMat_mul, mul_zero, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          one_mul, zero_add, zero_mul, add_zero, smul_zero, neg_mul, mul_one, mul_neg, neg_zero,
          blockMat_smul, smul_neg, pow_succ, smul_smul]
        have hs : (-1 : ℂ) ^ n * (Complex.I * (-1 : ℂ) ^ n) = Complex.I := by
          rw [mul_comm Complex.I, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
            one_mul]
        rw [hs, neg_neg]

/-- Table 2 and `\label{pspinormetriccommutep}` for alternative
spinor metric `\varepsilon_{\mathrm{alt}, 2n}`:
`\bgamma_a^\top \varepsilon_{\mathrm{alt}, 2n} = (-1)^n \varepsilon_{\mathrm{alt}, 2n} \bgamma_a`.
-/
theorem evenBasisVecMat_transpose_mul_evenAltSpinorMetric (n : ℕ) (a : Fin (2 * n)) :
    (evenBasisVecMat n a)ᵀ * evenAltSpinorMetric n =
      ((-1 : ℂ) ^ ((2 * n) / 2)) • (evenAltSpinorMetric n * evenBasisVecMat n a) := by
  have hpow : (-1 : ℂ) ^ ((2 * n) / 2) = (-1 : ℂ) ^ n := by
    have : (2 * n) / 2 = n := by omega
    rw [this]
  have hcommT : (evenBasisVecMat n a)ᵀ * evenChiralOpMat n =
      -(evenChiralOpMat n * (evenBasisVecMat n a)ᵀ) := by
    have hT := congrArg Matrix.transpose (evenChiralOpMat_mul_evenBasisVecMat n a)
    simpa [Matrix.transpose_mul, evenChiralOpMat_transpose] using hT
  have hpowS : (-1 : ℂ) ^ ((2 * n + 3) / 2) = (-1 : ℂ) ^ (n + 1) := by
    have : (2 * n + 3) / 2 = n + 1 := by omega
    rw [this]
  rw [hpow, evenAltSpinorMetric_eq_evenChiralOpMat_mul, ← mul_assoc, hcommT, neg_mul, mul_assoc,
    evenBasisVecMat_transpose_mul_evenSpinorMetric, hpowS, mul_smul_comm, ← neg_smul, ← mul_assoc,
    pow_succ (-1 : ℂ) n, mul_neg_one, neg_neg]

private theorem multivector_transpose_mul_metric_list {n : ℕ}
    (E : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s_sign : ℂ)
    (hE : ∀ a : Fin (2 * n), (evenBasisVecMat n a)ᵀ * E = s_sign • (E * evenBasisVecMat n a))
    (l : List (Fin (2 * n))) :
    ((l.map (evenBasisVecMat n)).prod)ᵀ * E =
      s_sign ^ l.length • (E * ((l.reverse.map (evenBasisVecMat n)).prod)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.transpose_mul, List.reverse_cons,
      List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one, List.length_cons]
    rw [mul_assoc, hE a, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul, mul_assoc,
      ← pow_succ']

/-- Commutation of an orthonormal `p`-vector with `\varepsilon_{2n}`:
`\bgamma_A^\top \varepsilon = (\pm)^p \varepsilon \tilde{\bgamma}_A`. -/
theorem evenMultivectorMat_transpose_mul_evenSpinorMetric (n : ℕ) (s : Finset (Fin (2 * n))) :
    (evenMultivectorMat n s)ᵀ * evenSpinorMetric n =
      (((-1 : ℂ) ^ ((2 * n + 3) / 2)) ^ s.card) •
        (evenSpinorMetric n * evenMultivectorRevMat n s) := by
  simpa [evenMultivectorMat_def, evenMultivectorRevMat_def] using
    multivector_transpose_mul_metric_list (evenSpinorMetric n) ((-1 : ℂ) ^ ((2 * n + 3) / 2))
      (evenBasisVecMat_transpose_mul_evenSpinorMetric n) (s.sort (· ≤ ·))

/-- Second form of `\label{pspinormetriccommutepp}` for `\varepsilon_{2n}`:
`\bgamma_A^\top \varepsilon = (\pm)^p (-1)^{[p/2]} \varepsilon \bgamma_A`. -/
theorem evenMultivectorMat_transpose_mul_evenSpinorMetric' (n : ℕ) (s : Finset (Fin (2 * n))) :
    (evenMultivectorMat n s)ᵀ * evenSpinorMetric n =
      (((-1 : ℂ) ^ ((2 * n + 3) / 2)) ^ s.card * (-1 : ℂ) ^ (s.card / 2)) •
        (evenSpinorMetric n * evenMultivectorMat n s) := by
  rw [evenMultivectorMat_transpose_mul_evenSpinorMetric, evenMultivectorRevMat_eq, mul_smul_comm,
    smul_smul]

/-- Commutation of an orthonormal `p`-vector with `\varepsilon_{\mathrm{alt}, 2n}`. -/
theorem evenMultivectorMat_transpose_mul_evenAltSpinorMetric (n : ℕ) (s : Finset (Fin (2 * n))) :
    (evenMultivectorMat n s)ᵀ * evenAltSpinorMetric n =
      (((-1 : ℂ) ^ ((2 * n) / 2)) ^ s.card) •
        (evenAltSpinorMetric n * evenMultivectorRevMat n s) := by
  simpa [evenMultivectorMat_def, evenMultivectorRevMat_def] using
    multivector_transpose_mul_metric_list (evenAltSpinorMetric n) ((-1 : ℂ) ^ ((2 * n) / 2))
      (evenBasisVecMat_transpose_mul_evenAltSpinorMetric n) (s.sort (· ≤ ·))

/-- Second form of `\label{pspinormetriccommutepp}` for `\varepsilon_{\mathrm{alt}, 2n}`. -/
theorem evenMultivectorMat_transpose_mul_evenAltSpinorMetric' (n : ℕ) (s : Finset (Fin (2 * n))) :
    (evenMultivectorMat n s)ᵀ * evenAltSpinorMetric n =
      (((-1 : ℂ) ^ ((2 * n) / 2)) ^ s.card * (-1 : ℂ) ^ (s.card / 2)) •
        (evenAltSpinorMetric n * evenMultivectorMat n s) := by
  rw [evenMultivectorMat_transpose_mul_evenAltSpinorMetric, evenMultivectorRevMat_eq, mul_smul_comm,
    smul_smul]

end Papers.arxiv_2212_11998
