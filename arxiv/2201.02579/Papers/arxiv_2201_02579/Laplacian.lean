/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerad Ipsen, Sudipta Mallik, "Incidence and
   Laplacian matrices of wheel graphs and their inverses", arXiv:2201.02579,
   https://arxiv.org/abs/2201.02579. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2201_02579.WheelGraph

import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oriented Incidence and Laplacian Matrices of Wheel Graphs and Their Moore–Penrose Inverses

This module formalizes Section 3 of Ipsen–Mallik (`arXiv:2201.02579`) for the wheel graph `W_n`
on `n ≥ 4` vertices (rim size `m = n - 1 ≥ 3`):

- `laplacianX` and `laplacianY`: the circulant blocks `X` and `Y` in `N⁺`.
- **Theorem 3.1** (`theorem_3_1`, ): explicit block formula for the Moore–Penrose
  inverse `N⁺` of the oriented incidence matrix `N` of `W_n`.
- **Corollary 3.4** (`corollary_3_4`, ): closed-form entries `b_j` of `X`.
- **Corollary 3.5** (`corollary_3_5`): closed-form entries `d_j` of `Y`.
- **Theorem 3.6** (`theorem_3_6` and `theorem_3_6_wheelGraph`): explicit Moore–Penrose inverse
  `L⁺` of the Laplacian `L = N * Nᵀ` of `W_n` (and of `(wheelGraph (n - 1)).lapMatrix ℝ`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2201_02579

open Matrix SimpleGraph BigOperators

/-! ### Blocks `X` and `Y` in the Moore–Penrose inverse of the oriented incidence matrix -/

/-- The `(n - 1) × (n - 1)` block `X = (C Cᵀ + I)⁻¹ (J - n I)` from Theorem 3.1,
parameterized by rim size `m = n - 1` (so `m + 1 = n`). -/
noncomputable def laplacianX (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (wheelCycleOrientInc m * (wheelCycleOrientInc m)ᵀ + 1)⁻¹ *
    (allOnes m ℝ - ((m + 1 : ℕ) : ℝ) • 1)

/-- Definitional unfolding of `laplacianX`. -/
theorem laplacianX_def (m : ℕ) :
    laplacianX m =
      (wheelCycleOrientInc m * (wheelCycleOrientInc m)ᵀ + 1)⁻¹ *
        (allOnes m ℝ - ((m + 1 : ℕ) : ℝ) • 1) := by
  unfold laplacianX; rfl

/-- The `(n - 1) × (n - 1)` block `Y = -Cᵀ X` from Theorem 3.1, parameterized by rim size
`m = n - 1`. -/
noncomputable def laplacianY (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  -(wheelCycleOrientInc m)ᵀ * laplacianX m

/-- Definitional unfolding of `laplacianY`. -/
theorem laplacianY_def (m : ℕ) :
    laplacianY m = -(wheelCycleOrientInc m)ᵀ * laplacianX m := by
  unfold laplacianY; rfl

/-! ### Private algebraic helpers for `B = C Cᵀ + I`, `X`, and `Y` -/

private lemma isUnit_laplacianB {m : ℕ} (hm : 3 ≤ m) :
    IsUnit (wheelCycleOrientInc m * (wheelCycleOrientInc m)ᵀ + 1) := by
  rw [wheelCycleOrientInc_mul_transpose_add_one hm]
  exact isUnit_circTridiag_three hm (by norm_num)

private lemma isSymm_and_circ_laplacianB_inv {m : ℕ} (hm : 3 ≤ m) :
    (wheelCycleOrientInc m * (wheelCycleOrientInc m)ᵀ + 1)⁻¹.IsSymm ∧
      IsRowCirculant (wheelCycleOrientInc m * (wheelCycleOrientInc m)ᵀ + 1)⁻¹ := by
  rw [wheelCycleOrientInc_mul_transpose_add_one hm]
  exact prop_1_1_c (isRowCirculant_circTridiag m 3 (-1) (-1)) (isSymm_circTridiag hm 3 (-1))
    (isUnit_circTridiag_three hm (by norm_num))

private lemma rowSum_laplacianB_inv {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    ∑ j : Fin m, (wheelCycleOrientInc m * (wheelCycleOrientInc m)ᵀ + 1)⁻¹ i j = 1 := by
  have : NeZero m := ⟨by omega⟩
  rw [wheelCycleOrientInc_mul_transpose_add_one hm]
  have h := (prop_1_1_d (isRowCirculant_circTridiag m 3 (-1) (-1))
    (isUnit_circTridiag_three hm (by norm_num))
    (rowSum_circTridiag_three_neg_one hm)).2 i
  simpa using h

private lemma onesRow_mul_laplacianB_inv {m : ℕ} (hm : 3 ≤ m) :
    onesRow m ℝ * (wheelCycleOrientInc m * (wheelCycleOrientInc m)ᵀ + 1)⁻¹ = onesRow m ℝ := by
  have : NeZero m := ⟨by omega⟩
  simpa using onesRow_mul_of_isRowCirculant (isSymm_and_circ_laplacianB_inv hm).2
    (rowSum_laplacianB_inv hm)

private lemma laplacianB_inv_mul_allOnes {m : ℕ} (hm : 3 ≤ m) :
    (wheelCycleOrientInc m * (wheelCycleOrientInc m)ᵀ + 1)⁻¹ * allOnes m ℝ = allOnes m ℝ := by
  simpa using mul_allOnes_of_isRowCirculant (isSymm_and_circ_laplacianB_inv hm).2
    (rowSum_laplacianB_inv hm)

private lemma laplacianB_mul_laplacianX {m : ℕ} (hm : 3 ≤ m) :
    (wheelCycleOrientInc m * (wheelCycleOrientInc m)ᵀ + 1) * laplacianX m =
      allOnes m ℝ - ((m + 1 : ℕ) : ℝ) • 1 := by
  have hu := isUnit_laplacianB hm
  have hmul : (wheelCycleOrientInc m * (wheelCycleOrientInc m)ᵀ + 1) *
      (wheelCycleOrientInc m * (wheelCycleOrientInc m)ᵀ + 1)⁻¹ = 1 :=
    mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hu)
  rw [laplacianX_def, ← Matrix.mul_assoc, hmul, Matrix.one_mul]

private lemma laplacianX_eq_allOnes_sub {m : ℕ} (hm : 3 ≤ m) :
    laplacianX m =
      allOnes m ℝ -
        ((m + 1 : ℕ) : ℝ) • (wheelCycleOrientInc m * (wheelCycleOrientInc m)ᵀ + 1)⁻¹ := by
  rw [laplacianX_def, Matrix.mul_sub, laplacianB_inv_mul_allOnes hm, Matrix.mul_smul,
    Matrix.mul_one]

private lemma isSymm_laplacianX {m : ℕ} (hm : 3 ≤ m) :
    (laplacianX m).IsSymm := by
  rw [laplacianX_eq_allOnes_sub hm, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
    allOnes_transpose, (isSymm_and_circ_laplacianB_inv hm).1.eq]

private lemma onesRow_mul_laplacianX {m : ℕ} (hm : 3 ≤ m) :
    onesRow m ℝ * laplacianX m = -onesRow m ℝ := by
  rw [laplacianX_def, ← Matrix.mul_assoc, onesRow_mul_laplacianB_inv hm, Matrix.mul_sub,
    onesRow_mul_allOnes, Matrix.mul_smul, Matrix.mul_one]
  ext ⟨⟩ j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, onesRow_apply, mul_one,
    Matrix.neg_apply, Nat.cast_add, Nat.cast_one]
  ring

private lemma laplacianX_mul_onesCol {m : ℕ} (hm : 3 ≤ m) :
    laplacianX m * onesCol m ℝ = -onesCol m ℝ := by
  calc laplacianX m * onesCol m ℝ
      = (onesRow m ℝ * (laplacianX m)ᵀ)ᵀ := by simp [Matrix.transpose_mul]
    _ = (onesRow m ℝ * laplacianX m)ᵀ := by rw [(isSymm_laplacianX hm).eq]
    _ = (-onesRow m ℝ)ᵀ := by rw [onesRow_mul_laplacianX hm]
    _ = -onesCol m ℝ := by simp

private lemma laplacianX_mul_allOnes {m : ℕ} (hm : 3 ≤ m) :
    laplacianX m * allOnes m ℝ = -allOnes m ℝ := by
  have hsub : (allOnes m ℝ - ((m + 1 : ℕ) : ℝ) • 1) * allOnes m ℝ = -allOnes m ℝ := by
    rw [Matrix.sub_mul, allOnes_mul_allOnes, Matrix.smul_mul, Matrix.one_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, allOnes_apply, mul_one,
      Matrix.neg_apply, Nat.cast_add, Nat.cast_one]
    ring
  rw [laplacianX_def, Matrix.mul_assoc, hsub, Matrix.mul_neg, laplacianB_inv_mul_allOnes hm]

private lemma wheelCycleOrientInc_transpose_mul_onesCol {m : ℕ} (hm : 3 ≤ m) :
    (wheelCycleOrientInc m)ᵀ * onesCol m ℝ = 0 := by
  have : NeZero m := ⟨by omega⟩
  calc (wheelCycleOrientInc m)ᵀ * onesCol m ℝ
      = (onesRow m ℝ * wheelCycleOrientInc m)ᵀ := by simp [Matrix.transpose_mul]
    _ = ((0 : ℝ) • onesRow m ℝ)ᵀ := by
        rw [onesRow_mul_of_isRowCirculant (isRowCirculant_wheelCycleOrientInc m)
          (rowSum_wheelCycleOrientInc hm)]
    _ = 0 := by simp

private lemma laplacianY_mul_onesCol {m : ℕ} (hm : 3 ≤ m) :
    laplacianY m * onesCol m ℝ = 0 := by
  rw [laplacianY_def, Matrix.mul_assoc, laplacianX_mul_onesCol hm, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, wheelCycleOrientInc_transpose_mul_onesCol hm]

private lemma laplacianY_mul_allOnes {m : ℕ} (hm : 3 ≤ m) :
    laplacianY m * allOnes m ℝ = 0 := by
  rw [laplacianY_def, Matrix.mul_assoc, laplacianX_mul_allOnes hm, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, wheelCycleOrientInc_transpose_mul_allOnes hm]

private lemma neg_laplacianX_add_wheelCycleOrientInc_mul_laplacianY {m : ℕ} (hm : 3 ≤ m) :
    -laplacianX m + wheelCycleOrientInc m * laplacianY m =
      ((m + 1 : ℕ) : ℝ) • 1 - allOnes m ℝ := by
  have h1 : -laplacianX m + wheelCycleOrientInc m * laplacianY m =
      -(wheelCycleOrientInc m * (wheelCycleOrientInc m)ᵀ + 1) * laplacianX m := by
    rw [laplacianY_def, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.neg_mul,
      Matrix.add_mul, Matrix.one_mul, neg_add, add_comm]
  rw [h1, Matrix.neg_mul, laplacianB_mul_laplacianX hm, neg_sub]

/-! ### Theorem 3.1: Moore–Penrose inverse of the oriented incidence matrix `N` -/

/-- **Theorem 3.1**: For `n ≥ 4`, the Moore–Penrose inverse of the oriented
incidence matrix `N = [[𝟏ᵀ, 0], [-I_{n-1}, C]]` of the wheel graph `W_n` is
`N⁺ = (1 / n) [[𝟏, X], [0, Y]]`, where `X = (C Cᵀ + I_{n-1})⁻¹ (J_{n-1} - n I_{n-1})` and
`Y = -Cᵀ X`. -/
theorem theorem_3_1 {n : ℕ} (hn : 4 ≤ n) :
    (wheelOrientIncMatrix (n - 1)).pinv =
      (1 / (n : ℝ)) •
        Matrix.fromBlocks (onesCol (n - 1) ℝ) (laplacianX (n - 1)) 0 (laplacianY (n - 1)) := by
  set m := n - 1
  have hm : 3 ≤ m := by omega
  have hmn : ((m + 1 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast (show m + 1 = n by omega)
  have hm_cast : (m : ℝ) = (n : ℝ) - 1 := by
    have : (m : ℝ) + 1 = (n : ℝ) := by simpa [Nat.cast_add, Nat.cast_one] using hmn
    linarith
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  set N := wheelOrientIncMatrix m
  set H := (1 / (n : ℝ)) • Matrix.fromBlocks (onesCol m ℝ) (laplacianX m) 0 (laplacianY m)
  set Jn : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ :=
    Matrix.fromBlocks (Matrix.of fun _ _ ↦ (1 : ℝ)) (onesRow m ℝ) (onesCol m ℝ) (allOnes m ℝ)
  have hNH : N * H = 1 - (1 / (n : ℝ)) • Jn := by
    have hprod : N * H =
        (1 / (n : ℝ)) • Matrix.fromBlocks (Matrix.of fun _ _ ↦ (m : ℝ)) (-onesRow m ℝ)
          (-onesCol m ℝ) ((n : ℝ) • 1 - allOnes m ℝ) := by
      dsimp only [N, H]
      rw [wheelOrientIncMatrix_def, Matrix.mul_smul, Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.one_mul,
        onesRow_mul_onesCol, onesRow_mul_laplacianX hm,
        neg_laplacianX_add_wheelCycleOrientInc_mul_laplacianY hm, hmn]
    rw [hprod]
    ext u v
    rcases u with ⟨⟩ | i <;> rcases v with ⟨⟩ | j
    · simp only [Jn, Matrix.smul_apply, smul_eq_mul, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
        Matrix.sub_apply, Matrix.one_apply_eq]
      rw [hm_cast]
      field_simp [hn0]
    · simp only [Jn, Matrix.smul_apply, smul_eq_mul, Matrix.fromBlocks_apply₁₂,
        Matrix.neg_apply, onesRow_apply, Matrix.sub_apply, Matrix.one_apply_ne Sum.inl_ne_inr]
      ring
    · simp only [Jn, Matrix.smul_apply, smul_eq_mul, Matrix.fromBlocks_apply₂₁,
        Matrix.neg_apply, onesCol_apply, Matrix.sub_apply, Matrix.one_apply_ne Sum.inr_ne_inl]
      ring
    · simp only [Jn, Matrix.smul_apply, smul_eq_mul, Matrix.fromBlocks_apply₂₂,
        Matrix.sub_apply, allOnes_apply]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.one_apply_eq]
        field_simp [hn0]
      · have hne : (Sum.inr i : Unit ⊕ Fin m) ≠ Sum.inr j := fun h ↦ hij (Sum.inr.inj h)
        simp only [Matrix.one_apply_ne hij, Matrix.one_apply_ne hne]
        ring
  have hHJ : H * Jn = 0 := by
    dsimp only [H, Jn]
    rw [Matrix.smul_mul, Matrix.fromBlocks_multiply]
    have h11 : onesCol m ℝ * (Matrix.of fun _ _ : Unit ↦ (1 : ℝ)) +
        laplacianX m * onesCol m ℝ = 0 := by
      rw [laplacianX_mul_onesCol hm]
      ext i ⟨⟩
      simp [Matrix.mul_apply]
    have h12 : onesCol m ℝ * onesRow m ℝ + laplacianX m * allOnes m ℝ = 0 := by
      rw [onesCol_mul_onesRow, laplacianX_mul_allOnes hm, add_neg_cancel]
    have h21 : (0 : Matrix (Fin m) Unit ℝ) * (Matrix.of fun _ _ : Unit ↦ (1 : ℝ)) +
        laplacianY m * onesCol m ℝ = 0 := by
      rw [Matrix.zero_mul, zero_add, laplacianY_mul_onesCol hm]
    have h22 : (0 : Matrix (Fin m) Unit ℝ) * onesRow m ℝ +
        laplacianY m * allOnes m ℝ = 0 := by
      rw [Matrix.zero_mul, zero_add, laplacianY_mul_allOnes hm]
    rw [h11, h12, h21, h22, Matrix.fromBlocks_zero, smul_zero]
  have hNHN : N * H * N = N := by
    rw [hNH, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul,
      allOnes_block_mul_wheelOrientIncMatrix hm, smul_zero, sub_zero]
  have hHNH : H * N * H = H := by
    rw [Matrix.mul_assoc, hNH, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hHJ, smul_zero,
      sub_zero]
  have hNH_herm : (N * H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hNH,
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
    have hJsym : Jnᵀ = Jn := by
      dsimp only [Jn]
      rw [Matrix.fromBlocks_transpose, onesRow_transpose, onesCol_transpose, allOnes_transpose]
      congr 1
    rw [hJsym]
  have hHN_herm : (H * N).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hHN : H * N = (1 / (n : ℝ)) • Matrix.fromBlocks (allOnes m ℝ - laplacianX m)
        (laplacianX m * wheelCycleOrientInc m)
        ((wheelCycleOrientInc m)ᵀ * laplacianX m)
        (-(wheelCycleOrientInc m)ᵀ * laplacianX m * wheelCycleOrientInc m) := by
      dsimp only [H, N]
      rw [wheelOrientIncMatrix_def, Matrix.smul_mul, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, Matrix.mul_neg, Matrix.mul_one,
        onesCol_mul_onesRow, ← sub_eq_add_neg, zero_sub]
      rw [laplacianY_def, Matrix.neg_mul, neg_neg, Matrix.neg_mul]
    rw [hHN, Matrix.transpose_smul, Matrix.fromBlocks_transpose]
    congr 1
    have hXsym : (laplacianX m)ᵀ = laplacianX m := (isSymm_laplacianX hm).eq
    have h11 : (allOnes m ℝ - laplacianX m)ᵀ = allOnes m ℝ - laplacianX m := by
      rw [Matrix.transpose_sub, allOnes_transpose, hXsym]
    have h12 : ((wheelCycleOrientInc m)ᵀ * laplacianX m)ᵀ =
        laplacianX m * wheelCycleOrientInc m := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hXsym]
    have h21 : (laplacianX m * wheelCycleOrientInc m)ᵀ =
        (wheelCycleOrientInc m)ᵀ * laplacianX m := by
      rw [Matrix.transpose_mul, hXsym]
    have h22 : (-(wheelCycleOrientInc m)ᵀ * laplacianX m * wheelCycleOrientInc m)ᵀ =
        -(wheelCycleOrientInc m)ᵀ * laplacianX m * wheelCycleOrientInc m := by
      rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, hXsym, Matrix.mul_assoc]
    rw [h11, h12, h21, h22]
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  exact ⟨hNHN, hHNH, hNH_herm, hHN_herm⟩

/-! ### Corollaries 3.4 and 3.5: Explicit circulant entries of `X` and `Y` -/

/-- Explicit entry `b_j` of the circulant block `X = circ(b_0, b_1, ..., b_{n-2})` in
Corollary 3.4. -/
noncomputable def laplacianXEntry (n : ℕ) (j : Fin (n - 1)) : ℝ :=
  1 + (n : ℝ) * (2 : ℝ) ^ (n - 1 - (j : ℕ)) / Real.sqrt 5 *
    ((3 + Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ (n - 1) - (3 + Real.sqrt 5) ^ (n - 1)) -
      (3 - Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ (n - 1) - (3 - Real.sqrt 5) ^ (n - 1)))

/-- Definitional unfolding of `laplacianXEntry`. -/
theorem laplacianXEntry_def (n : ℕ) (j : Fin (n - 1)) :
    laplacianXEntry n j =
      1 + (n : ℝ) * (2 : ℝ) ^ (n - 1 - (j : ℕ)) / Real.sqrt 5 *
        ((3 + Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ (n - 1) - (3 + Real.sqrt 5) ^ (n - 1)) -
          (3 - Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ (n - 1) - (3 - Real.sqrt 5) ^ (n - 1))) := by
  unfold laplacianXEntry; rfl

/-- **Corollary 3.4**: For `n ≥ 4`, the block `X` in Theorem 3.1 equals
`circ(b_0, b_1, ..., b_{n-2})` where `b_j = laplacianXEntry n j`. -/
theorem corollary_3_4 {n : ℕ} (hn : 4 ≤ n) :
    laplacianX (n - 1) = rowCirculant (laplacianXEntry n) := by
  have hm : 3 ≤ n - 1 := by omega
  have hmn : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast (show n - 1 + 1 = n by omega)
  rw [laplacianX_eq_allOnes_sub hm, hmn, wheelCycleOrientInc_mul_transpose_add_one hm,
    inv_circTridiag_three_neg_one_ge_three hm]
  ext i j
  simp only [Matrix.sub_apply, allOnes_apply, Matrix.smul_apply, smul_eq_mul,
    rowCirculant_apply, laplacianBInvEntry_def, laplacianXEntry_def]
  ring

/-- Explicit entry `d_j` of the circulant block `Y = circ(d_0, d_1, ..., d_{n-2})` in
Corollary 3.5. -/
noncomputable def laplacianYEntry (n : ℕ) (j : Fin (n - 1)) : ℝ :=
  if j.1 = 0 then
    2 * (n : ℝ) / Real.sqrt 5 *
      (((3 + Real.sqrt 5) ^ (n - 2) - (2 : ℝ) ^ (n - 2)) /
          ((2 : ℝ) ^ (n - 1) - (3 + Real.sqrt 5) ^ (n - 1)) -
        ((3 - Real.sqrt 5) ^ (n - 2) - (2 : ℝ) ^ (n - 2)) /
          ((2 : ℝ) ^ (n - 1) - (3 - Real.sqrt 5) ^ (n - 1)))
  else
    -((n : ℝ) * (2 : ℝ) ^ (n - (j : ℕ)) / (5 + Real.sqrt 5)) *
      ((3 + Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ (n - 1) - (3 + Real.sqrt 5) ^ (n - 1)) +
        2 * (3 - Real.sqrt 5) ^ ((j : ℕ) - 1) /
          ((2 : ℝ) ^ (n - 1) - (3 - Real.sqrt 5) ^ (n - 1)))

/-- Definitional unfolding of `laplacianYEntry`. -/
theorem laplacianYEntry_def (n : ℕ) (j : Fin (n - 1)) :
    laplacianYEntry n j =
      if j.1 = 0 then
        2 * (n : ℝ) / Real.sqrt 5 *
          (((3 + Real.sqrt 5) ^ (n - 2) - (2 : ℝ) ^ (n - 2)) /
              ((2 : ℝ) ^ (n - 1) - (3 + Real.sqrt 5) ^ (n - 1)) -
            ((3 - Real.sqrt 5) ^ (n - 2) - (2 : ℝ) ^ (n - 2)) /
              ((2 : ℝ) ^ (n - 1) - (3 - Real.sqrt 5) ^ (n - 1)))
      else
        -((n : ℝ) * (2 : ℝ) ^ (n - (j : ℕ)) / (5 + Real.sqrt 5)) *
          ((3 + Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ (n - 1) - (3 + Real.sqrt 5) ^ (n - 1)) +
            2 * (3 - Real.sqrt 5) ^ ((j : ℕ) - 1) /
              ((2 : ℝ) ^ (n - 1) - (3 - Real.sqrt 5) ^ (n - 1))) := by
  unfold laplacianYEntry; rfl

private lemma neg_wheelCycleOrientInc_transpose_mul_rowCirculant {m : ℕ} (hm : 3 ≤ m)
    (b : Fin m → ℝ) :
    -(wheelCycleOrientInc m)ᵀ * rowCirculant b =
      rowCirculant (fun j ↦ b (j - ⟨1, by omega⟩) - b j) := by
  have : NeZero m := ⟨by omega⟩
  ext i j
  rw [Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply, rowCirculant_apply]
  let k0 : Fin m := i
  let k1 : Fin m := i + ⟨1, by omega⟩
  have h01 : k0 ≠ k1 := by
    intro h
    have h1 : (⟨1, by omega⟩ : Fin m) = 0 := by
      have h' := congrArg (fun x ↦ x - i) h
      simpa [k0, k1] using h'.symm
    have hval := congrArg Fin.val h1
    change (1 : ℕ) = 0 at hval
    omega
  have hsub_k1 : i - k1 = ⟨m - 1, by omega⟩ := by
    have h1 : (⟨m - 1, by omega⟩ : Fin m) + ⟨1, by omega⟩ = 0 := by
      apply Fin.ext
      change (m - 1 + 1) % m = 0
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hneg : -⟨1, by omega⟩ = (⟨m - 1, by omega⟩ : Fin m) :=
      (eq_neg_of_add_eq_zero_left h1).symm
    have hi : i - k1 = -⟨1, by omega⟩ := by dsimp [k1]; abel
    rw [hi, hneg]
  have hsupp : ∀ k : Fin m, k ∉ ({k0, k1} : Finset (Fin m)) →
      (wheelCycleOrientInc m)ᵀ i k * rowCirculant b k j = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hne0 : (i - k).1 ≠ 0 := by
      intro h0
      exact hk.1 (sub_eq_zero.mp (Fin.ext h0)).symm
    have hnem : (i - k).1 ≠ m - 1 := by
      intro hlm
      have heq : i - k = i - k1 := Fin.ext (by rw [hlm, hsub_k1])
      exact hk.2 (by
        calc k = i - (i - k) := (sub_sub_cancel i k).symm
          _ = i - (i - k1) := by rw [heq]
          _ = k1 := sub_sub_cancel i k1)
    simp [Matrix.transpose_apply, wheelCycleOrientInc_def, rowCirculant_apply,
      wheelCycleOrientIncVec_apply, hne0, hnem]
  rw [← Finset.sum_subset (Finset.subset_univ {k0, k1}) (fun k _ hk ↦ hsupp k hk)]
  rw [Finset.sum_insert (by simp [h01]), Finset.sum_singleton]
  have hv0 : (wheelCycleOrientInc m)ᵀ i k0 = 1 := by
    simp [Matrix.transpose_apply, wheelCycleOrientInc_def, rowCirculant_apply,
      wheelCycleOrientIncVec_apply, k0]
  have hv1 : (wheelCycleOrientInc m)ᵀ i k1 = -1 := by
    simp [Matrix.transpose_apply, wheelCycleOrientInc_def, rowCirculant_apply,
      wheelCycleOrientIncVec_apply, hsub_k1, show m - 1 ≠ 0 by omega]
  rw [hv0, hv1, one_mul, neg_one_mul]
  simp only [rowCirculant_apply, k0, k1]
  have hidx : j - (i + ⟨1, by omega⟩) = j - i - ⟨1, by omega⟩ := by abel
  rw [hidx]
  ring

/-- **Corollary 3.5**: For `n ≥ 4`, the block `Y = -Cᵀ X` in Theorem 3.1 equals
`circ(d_0, d_1, ..., d_{n-2})` where `d_j = laplacianYEntry n j`. -/
theorem corollary_3_5 {n : ℕ} (hn : 4 ≤ n) :
    laplacianY (n - 1) = rowCirculant (laplacianYEntry n) := by
  have hm : 3 ≤ n - 1 := by omega
  rw [laplacianY_def, corollary_3_4 hn,
    neg_wheelCycleOrientInc_transpose_mul_rowCirculant hm (laplacianXEntry n)]
  congr 1
  ext j
  rw [laplacianYEntry_def]
  set s := Real.sqrt 5
  have hsq5 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have h5s_ne : 5 + s ≠ 0 := by linarith
  have hdp : (2 : ℝ) ^ (n - 1) - (3 + s) ^ (n - 1) ≠ 0 :=
    two_pow_sub_three_add_sqrt_five_pow_ne_zero (by omega)
  have hdm : (2 : ℝ) ^ (n - 1) - (3 - s) ^ (n - 1) ≠ 0 :=
    two_pow_sub_three_sub_sqrt_five_pow_ne_zero (by omega)
  by_cases hj0 : j.1 = 0
  · have hjm : ((j - ⟨1, by omega⟩ : Fin (n - 1)) : ℕ) = n - 2 := by
      rw [Fin.val_sub, hj0]
      have h1 : n - 1 - 1 + 0 = n - 2 := by omega
      rw [h1]
      exact Nat.mod_eq_of_lt (by omega)
    rw [laplacianXEntry_def, laplacianXEntry_def, hj0, hjm]
    simp only [↓reduceIte, Nat.sub_zero, pow_zero]
    have hexp1 : n - 1 - (n - 2) = 1 := by omega
    have hpow2 : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
      rw [← pow_succ']; congr 1; omega
    rw [hexp1, pow_one, hpow2]
    ring
  · have hjm : ((j - ⟨1, by omega⟩ : Fin (n - 1)) : ℕ) = j.1 - 1 := by
      rw [Fin.val_sub]
      have h1 : n - 1 - 1 + j.1 = (n - 1) + (j.1 - 1) := by omega
      rw [h1, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [laplacianXEntry_def, laplacianXEntry_def, hjm]
    simp only [hj0, ↓reduceIte]
    have h2a : (2 : ℝ) ^ (n - 1 - (j.1 - 1)) = 2 * (2 : ℝ) ^ (n - 1 - j.1) := by
      rw [← pow_succ']; congr 1; omega
    have h2b : (2 : ℝ) ^ (n - j.1) = 2 * (2 : ℝ) ^ (n - 1 - j.1) := by
      rw [← pow_succ']; congr 1; omega
    have hp_plus : (3 + s) ^ j.1 = (3 + s) * (3 + s) ^ (j.1 - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hp_minus : (3 - s) ^ j.1 = (3 - s) * (3 - s) ^ (j.1 - 1) := by
      rw [← pow_succ']; congr 1; omega
    change 1 + (n : ℝ) * (2 : ℝ) ^ (n - 1 - (j.1 - 1)) / s *
          ((3 + s) ^ (j.1 - 1) / ((2 : ℝ) ^ (n - 1) - (3 + s) ^ (n - 1)) -
            (3 - s) ^ (j.1 - 1) / ((2 : ℝ) ^ (n - 1) - (3 - s) ^ (n - 1))) -
        (1 + (n : ℝ) * (2 : ℝ) ^ (n - 1 - j.1) / s *
          ((3 + s) ^ j.1 / ((2 : ℝ) ^ (n - 1) - (3 + s) ^ (n - 1)) -
            (3 - s) ^ j.1 / ((2 : ℝ) ^ (n - 1) - (3 - s) ^ (n - 1)))) =
      -((n : ℝ) * (2 : ℝ) ^ (n - j.1) / (5 + s)) *
        ((3 + s) ^ j.1 / ((2 : ℝ) ^ (n - 1) - (3 + s) ^ (n - 1)) +
          2 * (3 - s) ^ (j.1 - 1) / ((2 : ℝ) ^ (n - 1) - (3 - s) ^ (n - 1)))
    rw [h2a, h2b, hp_plus, hp_minus]
    set p := (2 : ℝ) ^ (n - 1 - j.1)
    set A := (3 + s) ^ (j.1 - 1)
    set B := (3 - s) ^ (j.1 - 1)
    set Dp := (2 : ℝ) ^ (n - 1) - (3 + s) ^ (n - 1)
    set Dm := (2 : ℝ) ^ (n - 1) - (3 - s) ^ (n - 1)
    field_simp [hs_ne, h5s_ne, hdp, hdm]
    linear_combination (n : ℝ) * p * (A * Dm - B * Dp) * hsq5

/-! ### Theorem 3.6: Moore–Penrose inverse of the Laplacian matrix `L` -/

/-- **Theorem 3.6**: For `n ≥ 4`, the Moore–Penrose inverse of the Laplacian matrix
`L = [[n - 1, -𝟏ᵀ], [-𝟏, circ(3, -1, 0, ..., 0, -1)]]` of the wheel graph `W_n` is
`L⁺ = (1 / n²) [[n - 1, -𝟏ᵀ], [-𝟏, -J_{n-1} - n X]]`. -/
theorem theorem_3_6 {n : ℕ} (hn : 4 ≤ n) :
    (wheelLaplacian (n - 1)).pinv =
      (1 / ((n : ℝ) ^ 2)) •
        Matrix.fromBlocks (Matrix.of fun _ _ ↦ ((n - 1 : ℕ) : ℝ))
          (-onesRow (n - 1) ℝ) (-onesCol (n - 1) ℝ)
          (-allOnes (n - 1) ℝ - (n : ℝ) • laplacianX (n - 1)) := by
  set m := n - 1
  have hm : 3 ≤ m := by omega
  have hmn : ((m + 1 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast (show m + 1 = n by omega)
  have hL : wheelLaplacian m = wheelOrientIncMatrix m * (wheelOrientIncMatrix m)ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (wheelOrientIncMatrix_mul_transpose hm).symm
  have hNpinv : (wheelOrientIncMatrix m).pinv =
      (1 / (n : ℝ)) •
        Matrix.fromBlocks (onesCol m ℝ) (laplacianX m) 0 (laplacianY m) := theorem_3_1 hn
  rw [hL, Matrix.pinv_self_mul_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hNpinv]
  have hXsym : (laplacianX m)ᵀ = laplacianX m := (isSymm_laplacianX hm).eq
  have h22 : laplacianX m * laplacianX m + (laplacianY m)ᵀ * laplacianY m =
      -allOnes m ℝ - (n : ℝ) • laplacianX m := by
    have hYtY : (laplacianY m)ᵀ * laplacianY m =
        laplacianX m * (wheelCycleOrientInc m * (wheelCycleOrientInc m)ᵀ) * laplacianX m := by
      rw [laplacianY_def, Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul,
        Matrix.transpose_transpose, hXsym, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    calc laplacianX m * laplacianX m + (laplacianY m)ᵀ * laplacianY m
        = laplacianX m * laplacianX m +
            laplacianX m * (wheelCycleOrientInc m * (wheelCycleOrientInc m)ᵀ) *
              laplacianX m := by rw [hYtY]
      _ = laplacianX m * ((wheelCycleOrientInc m * (wheelCycleOrientInc m)ᵀ + 1) *
            laplacianX m) := by
          rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_assoc,
            Matrix.mul_assoc, add_comm]
      _ = laplacianX m * (allOnes m ℝ - (n : ℝ) • 1) := by
          rw [laplacianB_mul_laplacianX hm, hmn]
      _ = laplacianX m * allOnes m ℝ - (n : ℝ) • laplacianX m := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      _ = -allOnes m ℝ - (n : ℝ) • laplacianX m := by
          rw [laplacianX_mul_allOnes hm]
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show (1 / (n : ℝ)) * (1 / (n : ℝ)) = 1 / ((n : ℝ) ^ 2) by ring]
  congr 1
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [onesCol_transpose, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    hXsym, onesRow_mul_onesCol, onesRow_mul_laplacianX hm, laplacianX_mul_onesCol hm, h22]

private lemma pinv_reindex {m m' n n' : Type*} [Fintype m] [Fintype m'] [Fintype n] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n ℝ) :
    (Matrix.reindex e₁ e₂ A).pinv = Matrix.reindex e₂ e₁ A.pinv := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.mul_pinv_mul_self]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.pinv_mul_self_mul_pinv]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_submatrix]
    have h := (Matrix.isHermitian_mul_pinv A).eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    rw [h]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.IsHermitian,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_submatrix]
    have h := (Matrix.isHermitian_pinv_mul A).eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    rw [h]

/-- **Theorem 3.6 (canonical `SimpleGraph.wheelGraph` form)**: For `n ≥ 4`, the Moore–Penrose
inverse of the canonical Mathlib Laplacian `(wheelGraph (n - 1)).lapMatrix ℝ` equals the
reindexed block formula of Theorem 3.6. -/
theorem theorem_3_6_wheelGraph {n : ℕ} (hn : 4 ≤ n) :
    ((SimpleGraph.wheelGraph (n - 1)).lapMatrix ℝ).pinv =
      Matrix.reindex (wheelVertexEquiv (n - 1)).symm (wheelVertexEquiv (n - 1)).symm
        ((1 / ((n : ℝ) ^ 2)) •
          Matrix.fromBlocks (Matrix.of fun _ _ ↦ ((n - 1 : ℕ) : ℝ))
            (-onesRow (n - 1) ℝ) (-onesCol (n - 1) ℝ)
            (-allOnes (n - 1) ℝ - (n : ℝ) • laplacianX (n - 1))) := by
  have hm : 3 ≤ n - 1 := by omega
  have hL : (SimpleGraph.wheelGraph (n - 1)).lapMatrix ℝ =
      Matrix.reindex (wheelVertexEquiv (n - 1)).symm (wheelVertexEquiv (n - 1)).symm
        (wheelLaplacian (n - 1)) := by
    rw [wheelLaplacian_eq_reindex_lapMatrix hm]
    simp [Matrix.reindex_apply]
  rw [hL, pinv_reindex, theorem_3_6 hn]

end Papers.arxiv_2201_02579
