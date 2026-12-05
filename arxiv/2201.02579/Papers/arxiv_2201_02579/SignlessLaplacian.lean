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
# Incidence and Signless Laplacian Matrices of Wheel Graphs and Their Moore–Penrose Inverses

This module formalizes Section 2 of Ipsen–Mallik (`arXiv:2201.02579`) for the wheel graph `W_n`
on `n ≥ 4` vertices (rim size `m = n - 1 ≥ 3`):

- `signlessX` and `signlessY`: the circulant blocks `X` and `Y` in `M⁺`.
- **Theorem 2.1** (`theorem_2_1`, ): explicit block formula for the Moore–Penrose
  inverse `M⁺` of the vertex-edge incidence matrix `M` of `W_n`.
- **Corollary 2.2** (`corollary_2_2`): `X` is symmetric circulant and `Y` is circulant.
- **Corollary 2.6** (`corollary_2_6`, ): closed-form entries `b_j` of `X`.
- **Corollary 2.7** (`corollary_2_7`): closed-form entries `d_j` of `Y`.
- **Theorem 2.8** (`theorem_2_8` and `theorem_2_8_wheelGraph`): explicit Moore–Penrose inverse
  `Q⁺` of the signless Laplacian `Q = M * Mᵀ` of `W_n` (and of `(wheelGraph (n - 1)).degMatrix ℝ
  + (wheelGraph (n - 1)).adjMatrix ℝ`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2201_02579

open Matrix SimpleGraph BigOperators

/-! ### Blocks `X` and `Y` in the Moore–Penrose inverse of the incidence matrix -/

/-- The `(n - 1) × (n - 1)` block `X = 2 (C Cᵀ + I)⁻¹ ((n - 1) I - J)` from Theorem 2.1,
parameterized by rim size `m = n - 1`. -/
noncomputable def signlessX (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (2 : ℝ) • (wheelCycleInc m * (wheelCycleInc m)ᵀ + 1)⁻¹ * ((m : ℝ) • 1 - allOnes m ℝ)

/-- Definitional unfolding of `signlessX`. -/
theorem signlessX_def (m : ℕ) :
    signlessX m =
      (2 : ℝ) • (wheelCycleInc m * (wheelCycleInc m)ᵀ + 1)⁻¹ * ((m : ℝ) • 1 - allOnes m ℝ) := by
  unfold signlessX; rfl

/-- The `(n - 1) × (n - 1)` block `Y = J + Cᵀ X` from Theorem 2.1, parameterized by rim size
`m = n - 1`. -/
noncomputable def signlessY (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  allOnes m ℝ + (wheelCycleInc m)ᵀ * signlessX m

/-- Definitional unfolding of `signlessY`. -/
theorem signlessY_def (m : ℕ) :
    signlessY m = allOnes m ℝ + (wheelCycleInc m)ᵀ * signlessX m := by
  unfold signlessY; rfl

/-! ### Private algebraic helpers for `B = C Cᵀ + I`, `X`, and `Y` -/

private lemma isUnit_signlessB {m : ℕ} (hm : 3 ≤ m) :
    IsUnit (wheelCycleInc m * (wheelCycleInc m)ᵀ + 1) := by
  rw [wheelCycleInc_mul_transpose_add_one hm]
  exact isUnit_circTridiag_three hm (by norm_num)

private lemma isSymm_and_circ_signlessB_inv {m : ℕ} (hm : 3 ≤ m) :
    (wheelCycleInc m * (wheelCycleInc m)ᵀ + 1)⁻¹.IsSymm ∧
      IsRowCirculant (wheelCycleInc m * (wheelCycleInc m)ᵀ + 1)⁻¹ := by
  rw [wheelCycleInc_mul_transpose_add_one hm]
  exact prop_1_1_c (isRowCirculant_circTridiag m 3 1 1) (isSymm_circTridiag hm 3 1)
    (isUnit_circTridiag_three hm (by norm_num))

private lemma rowSum_signlessB_inv {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    ∑ j : Fin m, (wheelCycleInc m * (wheelCycleInc m)ᵀ + 1)⁻¹ i j = (5 : ℝ)⁻¹ := by
  have : NeZero m := ⟨by omega⟩
  rw [wheelCycleInc_mul_transpose_add_one hm]
  exact (prop_1_1_d (isRowCirculant_circTridiag m 3 1 1)
    (isUnit_circTridiag_three hm (by norm_num))
    (rowSum_circTridiag_three_one_one hm)).2 i

private lemma onesRow_mul_signlessB_inv {m : ℕ} (hm : 3 ≤ m) :
    onesRow m ℝ * (wheelCycleInc m * (wheelCycleInc m)ᵀ + 1)⁻¹ = (5 : ℝ)⁻¹ • onesRow m ℝ := by
  have : NeZero m := ⟨by omega⟩
  exact onesRow_mul_of_isRowCirculant (isSymm_and_circ_signlessB_inv hm).2 (rowSum_signlessB_inv hm)

private lemma signlessB_inv_mul_allOnes {m : ℕ} (hm : 3 ≤ m) :
    (wheelCycleInc m * (wheelCycleInc m)ᵀ + 1)⁻¹ * allOnes m ℝ = (5 : ℝ)⁻¹ • allOnes m ℝ :=
  mul_allOnes_of_isRowCirculant (isSymm_and_circ_signlessB_inv hm).2 (rowSum_signlessB_inv hm)

private lemma signlessB_mul_signlessX {m : ℕ} (hm : 3 ≤ m) :
    (wheelCycleInc m * (wheelCycleInc m)ᵀ + 1) * signlessX m =
      (2 : ℝ) • ((m : ℝ) • 1 - allOnes m ℝ) := by
  have hu := isUnit_signlessB hm
  have hmul : (wheelCycleInc m * (wheelCycleInc m)ᵀ + 1) *
      (wheelCycleInc m * (wheelCycleInc m)ᵀ + 1)⁻¹ = 1 :=
    mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hu)
  rw [signlessX_def, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hmul, Matrix.one_mul]

private lemma onesRow_mul_signlessX {m : ℕ} (hm : 3 ≤ m) :
    onesRow m ℝ * signlessX m = 0 := by
  rw [signlessX_def, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
    onesRow_mul_signlessB_inv hm, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_one, onesRow_mul_allOnes, sub_self, smul_zero, smul_zero]

private lemma signlessX_add_cycleInc_mul_signlessY {m : ℕ} (hm : 3 ≤ m) :
    signlessX m + wheelCycleInc m * signlessY m =
      (2 * (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  calc signlessX m + wheelCycleInc m * signlessY m
      = signlessX m + wheelCycleInc m * (allOnes m ℝ + (wheelCycleInc m)ᵀ * signlessX m) := by
          rw [signlessY_def]
    _ = signlessX m + wheelCycleInc m * allOnes m ℝ +
          (wheelCycleInc m * (wheelCycleInc m)ᵀ) * signlessX m := by
          rw [Matrix.mul_add, Matrix.mul_assoc, add_assoc]
    _ = (wheelCycleInc m * (wheelCycleInc m)ᵀ + 1) * signlessX m +
          wheelCycleInc m * allOnes m ℝ := by
          rw [Matrix.add_mul, Matrix.one_mul]
          abel
    _ = (2 : ℝ) • ((m : ℝ) • 1 - allOnes m ℝ) + (2 : ℝ) • allOnes m ℝ := by
          rw [signlessB_mul_signlessX hm, wheelCycleInc_mul_allOnes hm]
    _ = (2 * (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
          rw [smul_sub, sub_add_cancel, smul_smul]

private lemma isRowCirculant_one (m : ℕ) (R : Type*) [Zero R] [One R] :
    IsRowCirculant (1 : Matrix (Fin m) (Fin m) R) := by
  by_cases hm : m = 0
  · subst hm
    exact ⟨fun i ↦ Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
  · have : NeZero m := ⟨hm⟩
    exact ⟨Pi.single 0 1, rowCirculant_single_one.symm⟩

private lemma isRowCirculant_signlessX {m : ℕ} (hm : 3 ≤ m) :
    IsRowCirculant (signlessX m) := by
  rw [signlessX_def]
  have h1 : IsRowCirculant ((wheelCycleInc m * (wheelCycleInc m)ᵀ + 1)⁻¹) :=
    (isSymm_and_circ_signlessB_inv hm).2
  have h2 : IsRowCirculant ((m : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - allOnes m ℝ) :=
    ((isRowCirculant_one m ℝ).smul (m : ℝ)).sub (isRowCirculant_allOnes m ℝ)
  exact (h1.smul (2 : ℝ)).mul h2

private lemma isSymm_signlessX {m : ℕ} (hm : 3 ≤ m) :
    (signlessX m).IsSymm := by
  rw [signlessX_def]
  set A : Matrix (Fin m) (Fin m) ℝ := (2 : ℝ) • (wheelCycleInc m * (wheelCycleInc m)ᵀ + 1)⁻¹
  set D : Matrix (Fin m) (Fin m) ℝ := (m : ℝ) • 1 - allOnes m ℝ
  have hA_sym : A.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, (isSymm_and_circ_signlessB_inv hm).1.eq]
  have hD_sym : D.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      allOnes_transpose]
  have hA_circ : IsRowCirculant A := (isSymm_and_circ_signlessB_inv hm).2.smul (2 : ℝ)
  have hD_circ : IsRowCirculant D :=
    ((isRowCirculant_one m ℝ).smul (m : ℝ)).sub (isRowCirculant_allOnes m ℝ)
  rw [Matrix.IsSymm, Matrix.transpose_mul, hD_sym.eq, hA_sym.eq]
  exact prop_1_1_a hD_circ hA_circ

private lemma isRowCirculant_signlessY {m : ℕ} (hm : 3 ≤ m) :
    IsRowCirculant (signlessY m) := by
  rw [signlessY_def]
  exact (isRowCirculant_allOnes m ℝ).add
    ((isRowCirculant_wheelCycleInc m).transpose.mul (isRowCirculant_signlessX hm))

private lemma signlessX_mul_onesCol {m : ℕ} (hm : 3 ≤ m) :
    signlessX m * onesCol m ℝ = 0 := by
  calc signlessX m * onesCol m ℝ
      = (onesRow m ℝ * signlessX m)ᵀ := by
          rw [Matrix.transpose_mul, onesRow_transpose, (isSymm_signlessX hm).eq]
    _ = 0 := by rw [onesRow_mul_signlessX hm, Matrix.transpose_zero]

private lemma allOnes_mul_signlessX {m : ℕ} (hm : 3 ≤ m) :
    allOnes m ℝ * signlessX m = 0 := by
  rw [← onesCol_mul_onesRow, Matrix.mul_assoc, onesRow_mul_signlessX hm, Matrix.mul_zero]

private lemma signlessX_mul_allOnes {m : ℕ} (hm : 3 ≤ m) :
    signlessX m * allOnes m ℝ = 0 := by
  calc signlessX m * allOnes m ℝ
      = (allOnes m ℝ * signlessX m)ᵀ := by
          rw [Matrix.transpose_mul, allOnes_transpose, (isSymm_signlessX hm).eq]
    _ = 0 := by rw [allOnes_mul_signlessX hm, Matrix.transpose_zero]

private lemma allOnes_mul_wheelCycleInc_transpose {m : ℕ} (hm : 3 ≤ m) :
    allOnes m ℝ * (wheelCycleInc m)ᵀ = (2 : ℝ) • allOnes m ℝ := by
  calc allOnes m ℝ * (wheelCycleInc m)ᵀ
      = (wheelCycleInc m * allOnes m ℝ)ᵀ := by
          rw [Matrix.transpose_mul, allOnes_transpose]
    _ = ((2 : ℝ) • allOnes m ℝ)ᵀ := by rw [wheelCycleInc_mul_allOnes hm]
    _ = (2 : ℝ) • allOnes m ℝ := by rw [Matrix.transpose_smul, allOnes_transpose]

/-! ### Theorem 2.1 and Corollary 2.2 -/

private lemma wheelIncMatrix_mul_candidate {m : ℕ} (hm : 3 ≤ m) :
    wheelIncMatrix m *
      ((1 / (2 * (m : ℝ))) •
        Matrix.fromBlocks ((2 : ℝ) • onesCol m ℝ) (signlessX m)
          (-onesCol m ℝ) (signlessY m)) = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2m : (2 * (m : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) hm0
  rw [wheelIncMatrix_def, Matrix.mul_smul, Matrix.fromBlocks_multiply]
  have h11 : onesRow m ℝ * ((2 : ℝ) • onesCol m ℝ) +
      (0 : Matrix Unit (Fin m) ℝ) * (-onesCol m ℝ) =
      (2 * (m : ℝ)) • (1 : Matrix Unit Unit ℝ) := by
    rw [Matrix.zero_mul, add_zero, Matrix.mul_smul, onesRow_mul_onesCol]
    ext ⟨⟩ ⟨⟩
    simp
  have h12 : onesRow m ℝ * signlessX m + (0 : Matrix Unit (Fin m) ℝ) * signlessY m = 0 := by
    rw [Matrix.zero_mul, add_zero, onesRow_mul_signlessX hm]
  have h21 : (1 : Matrix (Fin m) (Fin m) ℝ) * ((2 : ℝ) • onesCol m ℝ) +
      wheelCycleInc m * (-onesCol m ℝ) = 0 := by
    rw [Matrix.one_mul, Matrix.mul_neg, wheelCycleInc_mul_onesCol hm, add_neg_cancel]
  have h22 : (1 : Matrix (Fin m) (Fin m) ℝ) * signlessX m +
      wheelCycleInc m * signlessY m = (2 * (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [Matrix.one_mul, signlessX_add_cycleInc_mul_signlessY hm]
  rw [h11, h12, h21, h22, Matrix.fromBlocks_smul, smul_zero, smul_zero, smul_smul, smul_smul,
    one_div_mul_cancel h2m, one_smul, one_smul]
  exact Matrix.fromBlocks_one

private lemma isSymm_candidate_mul_wheelIncMatrix {m : ℕ} (hm : 3 ≤ m) :
    (((1 / (2 * (m : ℝ))) •
        Matrix.fromBlocks ((2 : ℝ) • onesCol m ℝ) (signlessX m)
          (-onesCol m ℝ) (signlessY m)) * wheelIncMatrix m).IsSymm := by
  rw [wheelIncMatrix_def, Matrix.smul_mul, Matrix.fromBlocks_multiply]
  have h11 : ((2 : ℝ) • onesCol m ℝ) * onesRow m ℝ +
      signlessX m * (1 : Matrix (Fin m) (Fin m) ℝ) = (2 : ℝ) • allOnes m ℝ + signlessX m := by
    rw [Matrix.smul_mul, onesCol_mul_onesRow, Matrix.mul_one]
  have h12 : ((2 : ℝ) • onesCol m ℝ) * (0 : Matrix Unit (Fin m) ℝ) +
      signlessX m * wheelCycleInc m = signlessX m * wheelCycleInc m := by
    rw [Matrix.mul_zero, zero_add]
  have h21 : (-onesCol m ℝ) * onesRow m ℝ +
      signlessY m * (1 : Matrix (Fin m) (Fin m) ℝ) = (wheelCycleInc m)ᵀ * signlessX m := by
    rw [Matrix.neg_mul, onesCol_mul_onesRow, Matrix.mul_one, signlessY_def, neg_add_cancel_left]
  have h22 : (-onesCol m ℝ) * (0 : Matrix Unit (Fin m) ℝ) +
      signlessY m * wheelCycleInc m =
      (2 : ℝ) • allOnes m ℝ + (wheelCycleInc m)ᵀ * signlessX m * wheelCycleInc m := by
    rw [Matrix.mul_zero, zero_add, signlessY_def, Matrix.add_mul, allOnes_mul_wheelCycleInc hm]
  rw [h11, h12, h21, h22, Matrix.IsSymm, Matrix.transpose_smul, Matrix.fromBlocks_transpose]
  congr 1
  congr 1
  · rw [Matrix.transpose_add, Matrix.transpose_smul, allOnes_transpose, (isSymm_signlessX hm).eq]
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, (isSymm_signlessX hm).eq]
  · rw [Matrix.transpose_mul, (isSymm_signlessX hm).eq]
  · rw [Matrix.transpose_add, Matrix.transpose_smul, allOnes_transpose, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, (isSymm_signlessX hm).eq, Matrix.mul_assoc]

/-- **Theorem 2.1**: For `n ≥ 4`, the Moore–Penrose inverse of the incidence matrix
`M` of the wheel graph `W_n` is
`M⁺ = (1 / (2(n - 1))) • [[2·𝟏, X], [-𝟏, Y]]`. -/
theorem theorem_2_1 {n : ℕ} (hn : 4 ≤ n) :
    (wheelIncMatrix (n - 1)).pinv =
      (1 / (2 * ((n - 1 : ℕ) : ℝ))) •
        Matrix.fromBlocks ((2 : ℝ) • onesCol (n - 1) ℝ) (signlessX (n - 1))
          (-onesCol (n - 1) ℝ) (signlessY (n - 1)) := by
  have hm : 3 ≤ n - 1 := by omega
  set M := wheelIncMatrix (n - 1)
  set H := (1 / (2 * ((n - 1 : ℕ) : ℝ))) •
    Matrix.fromBlocks ((2 : ℝ) • onesCol (n - 1) ℝ) (signlessX (n - 1))
      (-onesCol (n - 1) ℝ) (signlessY (n - 1))
  have hMH : M * H = 1 := wheelIncMatrix_mul_candidate hm
  have hHM_sym : (H * M).IsSymm := isSymm_candidate_mul_wheelIncMatrix hm
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hMH, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hMH, Matrix.mul_one]
  · rw [hMH]
    exact Matrix.isHermitian_one
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hHM_sym.eq

/-- **Corollary 2.2**: In Theorem 2.1, `X` is a symmetric circulant matrix and `Y` is a circulant
matrix. -/
theorem corollary_2_2 {n : ℕ} (hn : 4 ≤ n) :
    (signlessX (n - 1)).IsSymm ∧
      IsRowCirculant (signlessX (n - 1)) ∧
      IsRowCirculant (signlessY (n - 1)) := by
  have hm : 3 ≤ n - 1 := by omega
  exact ⟨isSymm_signlessX hm, isRowCirculant_signlessX hm, isRowCirculant_signlessY hm⟩

/-! ### Corollaries 2.6 and 2.7: Explicit closed-form entries of `X` and `Y` -/

/-- Closed-form first-row entry `b_j` of the circulant block `X` in Corollary 2.6
for the wheel graph `W_n` (`n ≥ 4`). -/
noncomputable def signlessXEntry (n : ℕ) (j : Fin (n - 1)) : ℝ :=
  -(2 / 5 : ℝ) +
    (2 : ℝ) ^ (n - (j : ℕ)) * ((n - 1 : ℕ) : ℝ) / Real.sqrt 5 *
      ((-3 + Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ (n - 1) - (-3 + Real.sqrt 5) ^ (n - 1)) -
        (-3 - Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ (n - 1) - (-3 - Real.sqrt 5) ^ (n - 1)))

/-- Definitional unfolding of `signlessXEntry`. -/
theorem signlessXEntry_def (n : ℕ) (j : Fin (n - 1)) :
    signlessXEntry n j =
      -(2 / 5 : ℝ) +
        (2 : ℝ) ^ (n - (j : ℕ)) * ((n - 1 : ℕ) : ℝ) / Real.sqrt 5 *
          ((-3 + Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ (n - 1) - (-3 + Real.sqrt 5) ^ (n - 1)) -
            (-3 - Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ (n - 1) - (-3 - Real.sqrt 5) ^ (n - 1))) := by
  unfold signlessXEntry; rfl

/-- **Corollary 2.6**: For `n ≥ 4`, the block `X` of Theorem 2.1 is the
circulant matrix `circ(b_0, b_1, ..., b_{n-2})` with `b_j = signlessXEntry n j`. -/
theorem corollary_2_6 {n : ℕ} (hn : 4 ≤ n) :
    signlessX (n - 1) = rowCirculant (signlessXEntry n) := by
  have hm : 3 ≤ n - 1 := by omega
  have hX_eq : signlessX (n - 1) =
      (-(2 / 5 : ℝ)) • allOnes (n - 1) ℝ +
        (2 * ((n - 1 : ℕ) : ℝ)) • (circTridiag (n - 1) (3 : ℝ) 1 1)⁻¹ := by
    rw [signlessX_def, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      signlessB_inv_mul_allOnes hm, wheelCycleInc_mul_transpose_add_one hm,
      smul_sub, smul_smul, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hX_eq, allOnes_eq_rowCirculant, inv_circTridiag_three_one_one_ge_three hm,
    ← rowCirculant_smul, ← rowCirculant_smul, ← rowCirculant_add]
  congr 1
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, signlessBInvEntry_def,
    signlessXEntry_def]
  have hj : j.1 < n - 1 := j.2
  have hpow : (2 : ℝ) * (2 : ℝ) ^ (n - 1 - (j : ℕ)) = (2 : ℝ) ^ (n - (j : ℕ)) := by
    rw [mul_comm, ← pow_succ]
    congr 1
    omega
  set bracket :=
    (-3 + Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ (n - 1) - (-3 + Real.sqrt 5) ^ (n - 1)) -
      (-3 - Real.sqrt 5) ^ (j : ℕ) / ((2 : ℝ) ^ (n - 1) - (-3 - Real.sqrt 5) ^ (n - 1))
  calc -(2 / 5 : ℝ) +
        2 * ((n - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (n - 1 - (j : ℕ)) / Real.sqrt 5 * bracket)
      = -(2 / 5 : ℝ) +
          ((2 : ℝ) * (2 : ℝ) ^ (n - 1 - (j : ℕ))) * ((n - 1 : ℕ) : ℝ) / Real.sqrt 5 *
            bracket := by ring
    _ = -(2 / 5 : ℝ) +
          (2 : ℝ) ^ (n - (j : ℕ)) * ((n - 1 : ℕ) : ℝ) / Real.sqrt 5 * bracket := by
        rw [hpow]

/-- Closed-form first-row entry `d_j` of the circulant block `Y` in Corollary 2.7 for the wheel
graph `W_n` (`n ≥ 4`). -/
noncomputable def signlessYEntry (n : ℕ) (j : Fin (n - 1)) : ℝ :=
  if j.1 = 0 then
    1 / 5 +
      4 * ((n - 1 : ℕ) : ℝ) / Real.sqrt 5 *
        (((2 : ℝ) ^ (n - 2) + (-3 + Real.sqrt 5) ^ (n - 2)) /
            ((2 : ℝ) ^ (n - 1) - (-3 + Real.sqrt 5) ^ (n - 1)) -
          ((2 : ℝ) ^ (n - 2) + (-3 - Real.sqrt 5) ^ (n - 2)) /
            ((2 : ℝ) ^ (n - 1) - (-3 - Real.sqrt 5) ^ (n - 1)))
  else
    1 / 5 +
      (2 : ℝ) ^ (n + 1 - (j : ℕ)) * ((n - 1 : ℕ) : ℝ) / (5 + Real.sqrt 5) *
        (2 * (-3 + Real.sqrt 5) ^ ((j : ℕ) - 1) /
            ((2 : ℝ) ^ (n - 1) - (-3 + Real.sqrt 5) ^ (n - 1)) -
          (-3 - Real.sqrt 5) ^ (j : ℕ) /
            ((2 : ℝ) ^ (n - 1) - (-3 - Real.sqrt 5) ^ (n - 1)))

/-- Definitional unfolding of `signlessYEntry`. -/
theorem signlessYEntry_def (n : ℕ) (j : Fin (n - 1)) :
    signlessYEntry n j =
      if j.1 = 0 then
        1 / 5 +
          4 * ((n - 1 : ℕ) : ℝ) / Real.sqrt 5 *
            (((2 : ℝ) ^ (n - 2) + (-3 + Real.sqrt 5) ^ (n - 2)) /
                ((2 : ℝ) ^ (n - 1) - (-3 + Real.sqrt 5) ^ (n - 1)) -
              ((2 : ℝ) ^ (n - 2) + (-3 - Real.sqrt 5) ^ (n - 2)) /
                ((2 : ℝ) ^ (n - 1) - (-3 - Real.sqrt 5) ^ (n - 1)))
      else
        1 / 5 +
          (2 : ℝ) ^ (n + 1 - (j : ℕ)) * ((n - 1 : ℕ) : ℝ) / (5 + Real.sqrt 5) *
            (2 * (-3 + Real.sqrt 5) ^ ((j : ℕ) - 1) /
                ((2 : ℝ) ^ (n - 1) - (-3 + Real.sqrt 5) ^ (n - 1)) -
              (-3 - Real.sqrt 5) ^ (j : ℕ) /
                ((2 : ℝ) ^ (n - 1) - (-3 - Real.sqrt 5) ^ (n - 1))) := by
  unfold signlessYEntry; rfl

private lemma wheelCycleInc_transpose_mul_rowCirculant_row_zero {m : ℕ} (hm : 3 ≤ m)
    (b : Fin m → ℝ) (j : Fin m) :
    ((wheelCycleInc m)ᵀ * rowCirculant b) ⟨0, by omega⟩ j =
      b j + b (j - ⟨1, by omega⟩) := by
  have : NeZero m := ⟨by omega⟩
  rw [Matrix.mul_apply]
  let k0 : Fin m := ⟨0, by omega⟩
  let k1 : Fin m := ⟨1, by omega⟩
  have h01 : k0 ≠ k1 := Fin.ne_of_val_ne (by dsimp [k0, k1]; omega)
  have hsupp : ∀ k : Fin m, k ∉ ({k0, k1} : Finset (Fin m)) →
      (wheelCycleInc m)ᵀ k0 k * rowCirculant b k j = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hne0 : k.1 ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
    have hne1 : k.1 ≠ 1 := fun h ↦ hk.2 (Fin.ext h)
    have hneg_val : (k0 - k).1 = m - k.1 := by
      have hk0 : k0 = 0 := rfl
      rw [hk0, zero_sub, Fin.val_neg']
      exact Nat.mod_eq_of_lt (by omega)
    simp [Matrix.transpose_apply, wheelCycleInc_def, rowCirculant_apply, wheelCycleIncVec_apply,
      hneg_val, show m - k.1 ≠ 0 by omega, show m - k.1 ≠ m - 1 by omega]
  rw [← Finset.sum_subset (Finset.subset_univ {k0, k1}) (fun k _ hk ↦ hsupp k hk)]
  rw [Finset.sum_insert (by simp [h01]), Finset.sum_singleton]
  have hval0 : (wheelCycleInc m)ᵀ k0 k0 = 1 := by
    simp [Matrix.transpose_apply, wheelCycleInc_def, rowCirculant_apply, wheelCycleIncVec_apply]
  have hval1 : (wheelCycleInc m)ᵀ k0 k1 = 1 := by
    have hneg1 : (k0 - k1).1 = m - 1 := by
      have hk0 : k0 = 0 := rfl
      rw [hk0, zero_sub, Fin.val_neg']
      change (m - 1) % m = m - 1
      exact Nat.mod_eq_of_lt (by omega)
    simp [Matrix.transpose_apply, wheelCycleInc_def, rowCirculant_apply, wheelCycleIncVec_apply,
      hneg1]
  have hk0_sub : j - k0 = j := by
    have hk0 : k0 = 0 := rfl
    rw [hk0, sub_zero]
  rw [hval0, hval1, one_mul, one_mul, rowCirculant_apply, rowCirculant_apply, hk0_sub]

/-- **Corollary 2.7**: For `n ≥ 4`, the block `Y` of Theorem 2.1 is the circulant matrix
`circ(d_0, d_1, ..., d_{n-2})` with `d_j = signlessYEntry n j`. -/
theorem corollary_2_7 {n : ℕ} (hn : 4 ≤ n) :
    signlessY (n - 1) = rowCirculant (signlessYEntry n) := by
  have hm : 3 ≤ n - 1 := by omega
  have : NeZero (n - 1) := ⟨by omega⟩
  apply eq_of_isRowCirculant_of_row_zero_eq (isRowCirculant_signlessY hm)
    (isRowCirculant_rowCirculant _)
  ext j
  have h0 : (0 : Fin (n - 1)) = ⟨0, by omega⟩ := rfl
  rw [signlessY_def, corollary_2_6 hn, Matrix.add_apply, allOnes_apply, h0,
    wheelCycleInc_transpose_mul_rowCirculant_row_zero hm (signlessXEntry n) j,
    rowCirculant_apply, show j - ⟨0, by omega⟩ = j from sub_zero j]
  set s := Real.sqrt 5
  have hsq5 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have h5s_ne : 5 + s ≠ 0 := by linarith
  set d1 := (2 : ℝ) ^ (n - 1) - (-3 + s) ^ (n - 1)
  set d2 := (2 : ℝ) ^ (n - 1) - (-3 - s) ^ (n - 1)
  rw [signlessYEntry_def]
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceIte]
    have hsub_val : ((j - ⟨1, by omega⟩ : Fin (n - 1)) : ℕ) = n - 2 := by
      rw [Fin.val_sub, hj0]
      change ((n - 1) - 1 + 0) % (n - 1) = n - 2
      have h1 : n - 1 - 1 + 0 = n - 2 := by omega
      rw [h1]
      exact Nat.mod_eq_of_lt (by omega)
    rw [signlessXEntry_def, signlessXEntry_def, hj0, hsub_val]
    have hpow0 : (2 : ℝ) ^ (n - 0) = 4 * (2 : ℝ) ^ (n - 2) := by
      have : (2 : ℝ) ^ (n - 0) = (2 : ℝ) ^ 2 * (2 : ℝ) ^ (n - 2) := by
        rw [← pow_add]; congr 1; omega
      linarith [this]
    have hpow2 : (2 : ℝ) ^ (n - (n - 2)) = 4 := by
      have : n - (n - 2) = 2 := by omega
      rw [this]; norm_num
    rw [hpow0, hpow2, pow_zero, pow_zero]
    change 1 +
        ((-(2 / 5 : ℝ) + 4 * (2 : ℝ) ^ (n - 2) * ((n - 1 : ℕ) : ℝ) / s * (1 / d1 - 1 / d2)) +
          (-(2 / 5 : ℝ) + 4 * ((n - 1 : ℕ) : ℝ) / s *
            ((-3 + s) ^ (n - 2) / d1 - (-3 - s) ^ (n - 2) / d2))) =
      1 / 5 + 4 * ((n - 1 : ℕ) : ℝ) / s *
        (((2 : ℝ) ^ (n - 2) + (-3 + s) ^ (n - 2)) / d1 -
          ((2 : ℝ) ^ (n - 2) + (-3 - s) ^ (n - 2)) / d2)
    ring
  · simp only [hj0, ↓reduceIte]
    have hj_pos : 1 ≤ j.1 := Nat.pos_of_ne_zero hj0
    have hj_lt : j.1 < n - 1 := j.2
    have hsub_val : ((j - ⟨1, by omega⟩ : Fin (n - 1)) : ℕ) = j.1 - 1 := by
      rw [Fin.val_sub]
      change ((n - 1) - 1 + j.1) % (n - 1) = j.1 - 1
      have h1 : n - 1 - 1 + j.1 = (n - 1) + (j.1 - 1) := by omega
      rw [h1, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    rw [signlessXEntry_def, signlessXEntry_def, hsub_val]
    have hpow_prev : (2 : ℝ) ^ (n - (j.1 - 1)) = 2 * (2 : ℝ) ^ (n - j.1) := by
      rw [mul_comm, ← pow_succ]; congr 1; omega
    have hpow_next : (2 : ℝ) ^ (n + 1 - j.1) = 2 * (2 : ℝ) ^ (n - j.1) := by
      rw [mul_comm, ← pow_succ]; congr 1; omega
    have halpha : (-3 + s) ^ j.1 = (-3 + s) ^ (j.1 - 1) * (-3 + s) := by
      rw [← pow_succ]; congr 1; omega
    have hbeta : (-3 - s) ^ j.1 = (-3 - s) ^ (j.1 - 1) * (-3 - s) := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow_prev, hpow_next]
    change 1 +
        ((-(2 / 5 : ℝ) + (2 : ℝ) ^ (n - j.1) * ((n - 1 : ℕ) : ℝ) / s *
          ((-3 + s) ^ j.1 / d1 - (-3 - s) ^ j.1 / d2)) +
          (-(2 / 5 : ℝ) + 2 * (2 : ℝ) ^ (n - j.1) * ((n - 1 : ℕ) : ℝ) / s *
            ((-3 + s) ^ (j.1 - 1) / d1 - (-3 - s) ^ (j.1 - 1) / d2))) =
      1 / 5 + 2 * (2 : ℝ) ^ (n - j.1) * ((n - 1 : ℕ) : ℝ) / (5 + s) *
        (2 * (-3 + s) ^ (j.1 - 1) / d1 - (-3 - s) ^ j.1 / d2)
    rw [halpha, hbeta]
    have hc1 : (-1 + s) / s = 4 / (5 + s) := by
      field_simp [hs_ne, h5s_ne]
      linear_combination hsq5
    have hc2 : (1 + s) / s = (6 + 2 * s) / (5 + s) := by
      field_simp [hs_ne, h5s_ne]
      linear_combination -hsq5
    calc 1 +
          ((-(2 / 5 : ℝ) + (2 : ℝ) ^ (n - j.1) * ((n - 1 : ℕ) : ℝ) / s *
            ((-3 + s) ^ (j.1 - 1) * (-3 + s) / d1 -
              (-3 - s) ^ (j.1 - 1) * (-3 - s) / d2)) +
            (-(2 / 5 : ℝ) + 2 * (2 : ℝ) ^ (n - j.1) * ((n - 1 : ℕ) : ℝ) / s *
              ((-3 + s) ^ (j.1 - 1) / d1 - (-3 - s) ^ (j.1 - 1) / d2)))
        = 1 / 5 + (2 : ℝ) ^ (n - j.1) * ((n - 1 : ℕ) : ℝ) *
            (((-1 + s) / s) * ((-3 + s) ^ (j.1 - 1) / d1) +
              ((1 + s) / s) * ((-3 - s) ^ (j.1 - 1) / d2)) := by ring
      _ = 1 / 5 + (2 : ℝ) ^ (n - j.1) * ((n - 1 : ℕ) : ℝ) *
            ((4 / (5 + s)) * ((-3 + s) ^ (j.1 - 1) / d1) +
              ((6 + 2 * s) / (5 + s)) * ((-3 - s) ^ (j.1 - 1) / d2)) := by rw [hc1, hc2]
      _ = 1 / 5 + 2 * (2 : ℝ) ^ (n - j.1) * ((n - 1 : ℕ) : ℝ) / (5 + s) *
            (2 * (-3 + s) ^ (j.1 - 1) / d1 -
              (-3 - s) ^ (j.1 - 1) * (-3 - s) / d2) := by ring

/-! ### Theorem 2.8: Moore–Penrose inverse of the signless Laplacian `Q` -/

private lemma signlessX_sq_add_signlessY_transpose_mul_self {m : ℕ} (hm : 3 ≤ m) :
    signlessX m * signlessX m + (signlessY m)ᵀ * signlessY m =
      (m : ℝ) • (allOnes m ℝ + (2 : ℝ) • signlessX m) := by
  have hXsym : (signlessX m)ᵀ = signlessX m := (isSymm_signlessX hm).eq
  have hYt : (signlessY m)ᵀ = allOnes m ℝ + signlessX m * wheelCycleInc m := by
    rw [signlessY_def, Matrix.transpose_add, allOnes_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose, hXsym]
  have hJCX : allOnes m ℝ * (wheelCycleInc m)ᵀ * signlessX m = 0 := by
    rw [allOnes_mul_wheelCycleInc_transpose hm, Matrix.smul_mul, allOnes_mul_signlessX hm,
      smul_zero]
  have hXCJ : signlessX m * wheelCycleInc m * allOnes m ℝ = 0 := by
    rw [Matrix.mul_assoc, wheelCycleInc_mul_allOnes hm, Matrix.mul_smul, signlessX_mul_allOnes hm,
      smul_zero]
  have hXBX : signlessX m * signlessX m +
      signlessX m * wheelCycleInc m * (wheelCycleInc m)ᵀ * signlessX m =
      (2 * (m : ℝ)) • signlessX m := by
    calc signlessX m * signlessX m +
          signlessX m * wheelCycleInc m * (wheelCycleInc m)ᵀ * signlessX m
        = signlessX m * ((wheelCycleInc m * (wheelCycleInc m)ᵀ + 1) * signlessX m) := by
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add]
            simp only [Matrix.mul_assoc]
            rw [add_comm]
      _ = signlessX m * ((2 : ℝ) • ((m : ℝ) • 1 - allOnes m ℝ)) := by
            rw [signlessB_mul_signlessX hm]
      _ = (2 : ℝ) • ((m : ℝ) • signlessX m - signlessX m * allOnes m ℝ) := by
            rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      _ = (2 * (m : ℝ)) • signlessX m := by
            rw [signlessX_mul_allOnes hm, sub_zero, smul_smul]
  calc signlessX m * signlessX m + (signlessY m)ᵀ * signlessY m
      = signlessX m * signlessX m +
          (allOnes m ℝ + signlessX m * wheelCycleInc m) *
            (allOnes m ℝ + (wheelCycleInc m)ᵀ * signlessX m) := by
          rw [hYt, signlessY_def]
    _ = (signlessX m * signlessX m +
          signlessX m * wheelCycleInc m * (wheelCycleInc m)ᵀ * signlessX m) +
          allOnes m ℝ * allOnes m ℝ +
          allOnes m ℝ * (wheelCycleInc m)ᵀ * signlessX m +
          signlessX m * wheelCycleInc m * allOnes m ℝ := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
          simp only [Matrix.mul_assoc]
          abel
    _ = (2 * (m : ℝ)) • signlessX m + (m : ℝ) • allOnes m ℝ := by
          rw [hXBX, allOnes_mul_allOnes, hJCX, hXCJ, add_zero, add_zero]
    _ = (m : ℝ) • (allOnes m ℝ + (2 : ℝ) • signlessX m) := by
          rw [smul_add, smul_smul, mul_comm (m : ℝ) 2, add_comm]

/-- **Theorem 2.8**: For `n ≥ 4`, the Moore–Penrose inverse of the signless Laplacian `Q = M Mᵀ`
of the wheel graph `W_n` is
`Q⁺ = (1 / (4(n - 1))) • [[5, -𝟏ᵀ], [-𝟏, J_{n-1} + 2X]]`. -/
theorem theorem_2_8 {n : ℕ} (hn : 4 ≤ n) :
    (wheelSignlessLaplacian (n - 1)).pinv =
      (1 / (4 * ((n - 1 : ℕ) : ℝ))) •
        Matrix.fromBlocks (Matrix.of fun _ _ ↦ (5 : ℝ)) (-onesRow (n - 1) ℝ)
          (-onesCol (n - 1) ℝ) (allOnes (n - 1) ℝ + (2 : ℝ) • signlessX (n - 1)) := by
  have hm : 3 ≤ n - 1 := by omega
  set m := n - 1
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hQ : wheelSignlessLaplacian m = wheelIncMatrix m * (wheelIncMatrix m)ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, wheelIncMatrix_mul_transpose hm]
  rw [hQ, Matrix.pinv_self_mul_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    theorem_2_1 hn]
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  have hXsym : (signlessX m)ᵀ = signlessX m := (isSymm_signlessX hm).eq
  have h11 : ((2 : ℝ) • onesCol m ℝ)ᵀ * ((2 : ℝ) • onesCol m ℝ) +
      (-onesCol m ℝ)ᵀ * (-onesCol m ℝ) =
      (m : ℝ) • (Matrix.of fun _ _ : Unit ↦ (5 : ℝ)) := by
    rw [Matrix.transpose_smul, Matrix.transpose_neg, onesCol_transpose,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      onesRow_mul_onesCol]
    ext ⟨⟩ ⟨⟩
    simp
    ring
  have h12 : ((2 : ℝ) • onesCol m ℝ)ᵀ * signlessX m + (-onesCol m ℝ)ᵀ * signlessY m =
      (m : ℝ) • (-onesRow m ℝ) := by
    rw [Matrix.transpose_smul, Matrix.transpose_neg, onesCol_transpose, Matrix.smul_mul,
      onesRow_mul_signlessX hm, smul_zero, zero_add, Matrix.neg_mul, signlessY_def,
      Matrix.mul_add, onesRow_mul_allOnes, ← Matrix.mul_assoc,
      onesRow_mul_wheelCycleInc_transpose hm, Matrix.smul_mul, onesRow_mul_signlessX hm,
      smul_zero, add_zero, smul_neg]
  have h21 : (signlessX m)ᵀ * ((2 : ℝ) • onesCol m ℝ) + (signlessY m)ᵀ * (-onesCol m ℝ) =
      (m : ℝ) • (-onesCol m ℝ) := by
    calc (signlessX m)ᵀ * ((2 : ℝ) • onesCol m ℝ) + (signlessY m)ᵀ * (-onesCol m ℝ)
        = (((2 : ℝ) • onesCol m ℝ)ᵀ * signlessX m + (-onesCol m ℝ)ᵀ * signlessY m)ᵀ := by
            rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
              Matrix.transpose_transpose, Matrix.transpose_transpose]
      _ = ((m : ℝ) • (-onesRow m ℝ))ᵀ := by rw [h12]
      _ = (m : ℝ) • (-onesCol m ℝ) := by
            rw [Matrix.transpose_smul, Matrix.transpose_neg, onesRow_transpose]
  have h22 : (signlessX m)ᵀ * signlessX m + (signlessY m)ᵀ * signlessY m =
      (m : ℝ) • (allOnes m ℝ + (2 : ℝ) • signlessX m) := by
    rw [hXsym]
    exact signlessX_sq_add_signlessY_transpose_mul_self hm
  rw [h11, h12, h21, h22, ← Matrix.fromBlocks_smul, smul_smul]
  congr 1
  dsimp only [m] at hm0 ⊢
  field_simp [hm0]
  ring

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

/-- **Theorem 2.8 (canonical `SimpleGraph.wheelGraph` form)**: For `n ≥ 4`, the Moore–Penrose
inverse of the signless Laplacian `(wheelGraph (n - 1)).degMatrix ℝ + (wheelGraph (n - 1)).adjMatrix
ℝ` equals the reindexed block formula of Theorem 2.8. -/
theorem theorem_2_8_wheelGraph {n : ℕ} (hn : 4 ≤ n) :
    ((SimpleGraph.wheelGraph (n - 1)).degMatrix ℝ +
        (SimpleGraph.wheelGraph (n - 1)).adjMatrix ℝ).pinv =
      Matrix.reindex (wheelVertexEquiv (n - 1)).symm (wheelVertexEquiv (n - 1)).symm
        ((1 / (4 * ((n - 1 : ℕ) : ℝ))) •
          Matrix.fromBlocks (Matrix.of fun _ _ ↦ (5 : ℝ)) (-onesRow (n - 1) ℝ)
            (-onesCol (n - 1) ℝ) (allOnes (n - 1) ℝ + (2 : ℝ) • signlessX (n - 1))) := by
  have hm : 3 ≤ n - 1 := by omega
  have hQ : (SimpleGraph.wheelGraph (n - 1)).degMatrix ℝ +
        (SimpleGraph.wheelGraph (n - 1)).adjMatrix ℝ =
      Matrix.reindex (wheelVertexEquiv (n - 1)).symm (wheelVertexEquiv (n - 1)).symm
        (wheelSignlessLaplacian (n - 1)) := by
    rw [wheelSignlessLaplacian_eq_reindex hm]
    simp [Matrix.reindex_apply]
  rw [hQ, pinv_reindex, theorem_2_8 hn]

end Papers.arxiv_2201_02579
