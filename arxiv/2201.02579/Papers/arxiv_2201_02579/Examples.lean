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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete `W_6` Wheel Graph Matrix and Moore–Penrose Inverse Examples

This module formalizes all four explicit `W_6` numerical examples from Ipsen–Mallik
(`arXiv:2201.02579`):

- **Example 2.3**: unoriented incidence matrix `M` (`exampleW6Inc`) and its Moore–Penrose inverse
  `M⁺ = (1 / 10) • exampleW6IncPinvScaled`.
- **Example 2.9**: signless Laplacian matrix `Q` (`exampleW6SignlessLap`) and its Moore–Penrose
  inverse `Q⁺ = (1 / 20) • exampleW6SignlessLapPinvScaled`.
- **Example 3.2**: oriented incidence matrix `N` (`exampleW6OrientInc`) and its Moore–Penrose
  inverse `N⁺ = (1 / 66) • exampleW6OrientIncPinvScaled`.
- **Example 3.7**: Laplacian matrix `L` (`exampleW6Lap`) and its Moore–Penrose inverse
  `L⁺ = (1 / 396) • exampleW6LapPinvScaled`.

Each matrix is identified entry-for-entry with the corresponding reindexed general wheel-graph
matrix (`wheelIncMatrix 5`, `wheelSignlessLaplacian 5`, `wheelOrientIncMatrix 5`,
`wheelLaplacian 5`), and each Moore–Penrose inverse identity is verified under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2201_02579

open Matrix

/-! ### Explicit index equivalences for `W_6` (`6` vertices, `10` edges) -/

/-- Explicit vertex index equivalence identifying `Unit ⊕ Fin 5` (hub `Sum.inl ()`, rim
`Sum.inr i`) with `Fin 6` (`0` for the hub and `i.succ` for rim vertex `i`). -/
def fin6EquivUnitSumFin5 : Unit ⊕ Fin 5 ≃ Fin 6 where
  toFun
    | Sum.inl () => 0
    | Sum.inr i => i.succ
  invFun k :=
    if h : k.1 = 0 then Sum.inl () else Sum.inr ⟨k.1 - 1, by omega⟩
  left_inv x := by
    rcases x with ⟨⟩ | i
    · rfl
    · simp
  right_inv k := by
    by_cases h : k.1 = 0
    · simp [h, Fin.ext_iff]
    · simp only [h, ↓reduceDIte, Fin.ext_iff, Fin.val_succ]
      omega

@[simp]
theorem fin6EquivUnitSumFin5_inl : fin6EquivUnitSumFin5 (Sum.inl ()) = 0 := by
  unfold fin6EquivUnitSumFin5; rfl

@[simp]
theorem fin6EquivUnitSumFin5_inr (i : Fin 5) : fin6EquivUnitSumFin5 (Sum.inr i) = i.succ := by
  unfold fin6EquivUnitSumFin5; rfl

@[simp]
theorem fin6EquivUnitSumFin5_symm_zero : fin6EquivUnitSumFin5.symm 0 = Sum.inl () := by
  unfold fin6EquivUnitSumFin5; rfl

@[simp]
theorem fin6EquivUnitSumFin5_symm_succ (i : Fin 5) :
    fin6EquivUnitSumFin5.symm i.succ = Sum.inr i := by
  exact fin6EquivUnitSumFin5.symm_apply_apply (Sum.inr i)

theorem fin6EquivUnitSumFin5_symm_ne_zero (k : Fin 6) (hk : k.1 ≠ 0) :
    fin6EquivUnitSumFin5.symm k = Sum.inr ⟨k.1 - 1, by omega⟩ := by
  unfold fin6EquivUnitSumFin5
  have hne : k ≠ 0 := fun h ↦ hk (congrArg Fin.val h)
  simp [hne]

/-- Explicit edge index equivalence identifying `Fin 5 ⊕ Fin 5` (spokes `Sum.inl i`, rim edges
`Sum.inr i`) with `Fin 10`. -/
def fin10EquivFin5SumFin5 : Fin 5 ⊕ Fin 5 ≃ Fin 10 where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr i => ⟨i.1 + 5, by omega⟩
  invFun k :=
    if h : k.1 < 5 then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - 5, by omega⟩
  left_inv x := by
    rcases x with i | i
    · simp [i.2]
    · have h : ¬ (i.1 + 5 < 5) := by omega
      simp [h]
  right_inv k := by
    by_cases h : k.1 < 5
    · simp [h]
    · simp only [h, ↓reduceDIte, Fin.ext_iff]
      omega

@[simp]
theorem fin10EquivFin5SumFin5_inl (i : Fin 5) :
    fin10EquivFin5SumFin5 (Sum.inl i) = ⟨i.1, by omega⟩ := by
  unfold fin10EquivFin5SumFin5; rfl

@[simp]
theorem fin10EquivFin5SumFin5_inr (i : Fin 5) :
    fin10EquivFin5SumFin5 (Sum.inr i) = ⟨i.1 + 5, by omega⟩ := by
  unfold fin10EquivFin5SumFin5; rfl

@[simp]
theorem fin10EquivFin5SumFin5_symm_lt (k : Fin 10) (hk : k.1 < 5) :
    fin10EquivFin5SumFin5.symm k = Sum.inl ⟨k.1, hk⟩ := by
  unfold fin10EquivFin5SumFin5
  simp [hk]

@[simp]
theorem fin10EquivFin5SumFin5_symm_ge (k : Fin 10) (hk : 5 ≤ k.1) :
    fin10EquivFin5SumFin5.symm k = Sum.inr ⟨k.1 - 5, by omega⟩ := by
  unfold fin10EquivFin5SumFin5
  have h : ¬ (k.1 < 5) := by omega
  simp [h]

/-! ### Integer-lifting helper for concrete Moore–Penrose inverse verification -/

private lemma pinv_eq_inv_smul_of_int {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (G : Matrix (Fin n) (Fin m) ℤ) (d : ℤ)
    (hd : (d : ℝ) ≠ 0)
    (h1 : A * G * A = d • A)
    (h2 : G * A * G = d • G)
    (h3 : (A * G)ᵀ = A * G)
    (h4 : (G * A)ᵀ = G * A) :
    (A.map (Int.castRingHom ℝ)).pinv = (1 / (d : ℝ)) • (G.map (Int.castRingHom ℝ)) := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  set f : ℤ →+* ℝ := Int.castRingHom ℝ
  have hAG : A.map f * G.map f = (A * G).map f := Matrix.map_mul.symm
  have hGA : G.map f * A.map f = (G * A).map f := Matrix.map_mul.symm
  have hsmulA : (d • A).map f = (d : ℝ) • A.map f := by
    ext i j
    simp [f]
  have hsmulG : (d • G).map f = (d : ℝ) • G.map f := by
    ext i j
    simp [f]
  have h1' : A.map f * G.map f * A.map f = (d : ℝ) • A.map f := by
    rw [hAG, ← Matrix.map_mul, h1, hsmulA]
  have h2' : G.map f * A.map f * G.map f = (d : ℝ) • G.map f := by
    rw [hGA, ← Matrix.map_mul, h2, hsmulG]
  have h3' : (A.map f * G.map f)ᵀ = A.map f * G.map f := by
    rw [hAG, ← Matrix.transpose_map, h3]
  have h4' : (G.map f * A.map f)ᵀ = G.map f * A.map f := by
    rw [hGA, ← Matrix.transpose_map, h4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, h1', smul_smul, one_div_mul_cancel hd, one_smul]
  · rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, h2', smul_smul, smul_smul,
      mul_assoc, one_div_mul_cancel hd, mul_one]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_smul,
      Matrix.transpose_smul, h3']
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.smul_mul,
      Matrix.transpose_smul, h4']

/-! ### Example 2.3: Unoriented incidence matrix `M` of `W_6` and `M⁺` -/

/-- The `6 × 10` unoriented vertex-edge incidence matrix `M` of the wheel graph `W_6`. -/
def exampleW6Inc : Matrix (Fin 6) (Fin 10) ℝ :=
  Matrix.of ![
    ![1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 1, 0, 0, 0, 1],
    ![0, 1, 0, 0, 0, 1, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 1, 1]
  ]

/-- Definitional unfolding of `exampleW6Inc`. -/
theorem exampleW6Inc_def :
    exampleW6Inc = Matrix.of ![
      ![1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
      ![1, 0, 0, 0, 0, 1, 0, 0, 0, 1],
      ![0, 1, 0, 0, 0, 1, 1, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 1, 1, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0, 1, 1]
    ] := by
  unfold exampleW6Inc; rfl

/-- The integer-scaled `10 × 6` matrix `10 • M⁺` for the incidence matrix `M` of `W_6`. -/
def exampleW6IncPinvScaled : Matrix (Fin 10) (Fin 6) ℝ :=
  Matrix.of ![
    ![2, 4, -2, 0, 0, -2],
    ![2, -2, 4, -2, 0, 0],
    ![2, 0, -2, 4, -2, 0],
    ![2, 0, 0, -2, 4, -2],
    ![2, -2, 0, 0, -2, 4],
    ![-1, 3, 3, -1, 1, -1],
    ![-1, -1, 3, 3, -1, 1],
    ![-1, 1, -1, 3, 3, -1],
    ![-1, -1, 1, -1, 3, 3],
    ![-1, 3, -1, 1, -1, 3]
  ]

/-- Definitional unfolding of `exampleW6IncPinvScaled`. -/
theorem exampleW6IncPinvScaled_def :
    exampleW6IncPinvScaled = Matrix.of ![
      ![2, 4, -2, 0, 0, -2],
      ![2, -2, 4, -2, 0, 0],
      ![2, 0, -2, 4, -2, 0],
      ![2, 0, 0, -2, 4, -2],
      ![2, -2, 0, 0, -2, 4],
      ![-1, 3, 3, -1, 1, -1],
      ![-1, -1, 3, 3, -1, 1],
      ![-1, 1, -1, 3, 3, -1],
      ![-1, -1, 1, -1, 3, 3],
      ![-1, 3, -1, 1, -1, 3]
    ] := by
  unfold exampleW6IncPinvScaled; rfl

/-- The explicit Moore–Penrose inverse `M⁺ = (1 / 10) • exampleW6IncPinvScaled` of `W_6`. -/
noncomputable def exampleW6IncPinv : Matrix (Fin 10) (Fin 6) ℝ :=
  (1 / 10 : ℝ) • exampleW6IncPinvScaled

/-- Definitional unfolding of `exampleW6IncPinv`. -/
theorem exampleW6IncPinv_def :
    exampleW6IncPinv = (1 / 10 : ℝ) • exampleW6IncPinvScaled := by
  unfold exampleW6IncPinv; rfl

private def exampleW6IncZ : Matrix (Fin 6) (Fin 10) ℤ :=
  Matrix.of ![
    ![1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 0, 1, 0, 0, 0, 1],
    ![0, 1, 0, 0, 0, 1, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 1, 1, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 1, 1]
  ]

private def exampleW6IncPinvScaledZ : Matrix (Fin 10) (Fin 6) ℤ :=
  Matrix.of ![
    ![2, 4, -2, 0, 0, -2],
    ![2, -2, 4, -2, 0, 0],
    ![2, 0, -2, 4, -2, 0],
    ![2, 0, 0, -2, 4, -2],
    ![2, -2, 0, 0, -2, 4],
    ![-1, 3, 3, -1, 1, -1],
    ![-1, -1, 3, 3, -1, 1],
    ![-1, 1, -1, 3, 3, -1],
    ![-1, -1, 1, -1, 3, 3],
    ![-1, 3, -1, 1, -1, 3]
  ]

private lemma exampleW6Inc_eq_map :
    exampleW6Inc = exampleW6IncZ.map (Int.castRingHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exampleW6Inc_def, exampleW6IncZ]

private lemma exampleW6IncPinvScaled_eq_map :
    exampleW6IncPinvScaled = exampleW6IncPinvScaledZ.map (Int.castRingHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exampleW6IncPinvScaled_def, exampleW6IncPinvScaledZ]

/-- Identification of the concrete `W_6` incidence matrix with the reindexed `wheelIncMatrix 5`. -/
theorem example_2_3_eq_wheelIncMatrix :
    exampleW6Inc =
      Matrix.reindex fin6EquivUnitSumFin5 fin10EquivFin5SumFin5 (wheelIncMatrix 5) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, wheelIncMatrix_def]
  fin_cases i <;> fin_cases j <;>
    simp [exampleW6Inc_def, fin6EquivUnitSumFin5_symm_ne_zero, wheelCycleInc_def,
      rowCirculant_apply, wheelCycleIncVec_apply, Fin.val_neg']

/-- Explicit Moore–Penrose inverse of the `W_6` incidence matrix. -/
theorem example_2_3_pinv :
    exampleW6Inc.pinv = (1 / 10 : ℝ) • exampleW6IncPinvScaled := by
  rw [exampleW6Inc_eq_map, exampleW6IncPinvScaled_eq_map]
  simpa using pinv_eq_inv_smul_of_int exampleW6IncZ exampleW6IncPinvScaledZ 10
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- Explicit Moore–Penrose inverse of the `W_6` incidence matrix expressed as `exampleW6IncPinv`. -/
theorem example_2_3_pinv_eq : exampleW6Inc.pinv = exampleW6IncPinv := by
  rw [exampleW6IncPinv_def, example_2_3_pinv]

/-! ### Example 2.9: Signless Laplacian matrix `Q` of `W_6` and `Q⁺` -/

/-- The `6 × 6` signless Laplacian matrix `Q` of the wheel graph `W_6`. -/
def exampleW6SignlessLap : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![
    ![5, 1, 1, 1, 1, 1],
    ![1, 3, 1, 0, 0, 1],
    ![1, 1, 3, 1, 0, 0],
    ![1, 0, 1, 3, 1, 0],
    ![1, 0, 0, 1, 3, 1],
    ![1, 1, 0, 0, 1, 3]
  ]

/-- Definitional unfolding of `exampleW6SignlessLap`. -/
theorem exampleW6SignlessLap_def :
    exampleW6SignlessLap = Matrix.of ![
      ![5, 1, 1, 1, 1, 1],
      ![1, 3, 1, 0, 0, 1],
      ![1, 1, 3, 1, 0, 0],
      ![1, 0, 1, 3, 1, 0],
      ![1, 0, 0, 1, 3, 1],
      ![1, 1, 0, 0, 1, 3]
    ] := by
  unfold exampleW6SignlessLap; rfl

/-- The integer-scaled `6 × 6` matrix `20 • Q⁺` for the signless Laplacian `Q` of `W_6`. -/
def exampleW6SignlessLapPinvScaled : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![
    ![5, -1, -1, -1, -1, -1],
    ![-1, 9, -3, 1, 1, -3],
    ![-1, -3, 9, -3, 1, 1],
    ![-1, 1, -3, 9, -3, 1],
    ![-1, 1, 1, -3, 9, -3],
    ![-1, -3, 1, 1, -3, 9]
  ]

/-- Definitional unfolding of `exampleW6SignlessLapPinvScaled`. -/
theorem exampleW6SignlessLapPinvScaled_def :
    exampleW6SignlessLapPinvScaled = Matrix.of ![
      ![5, -1, -1, -1, -1, -1],
      ![-1, 9, -3, 1, 1, -3],
      ![-1, -3, 9, -3, 1, 1],
      ![-1, 1, -3, 9, -3, 1],
      ![-1, 1, 1, -3, 9, -3],
      ![-1, -3, 1, 1, -3, 9]
    ] := by
  unfold exampleW6SignlessLapPinvScaled; rfl

/-- The explicit Moore–Penrose inverse `Q⁺ = (1 / 20) • exampleW6SignlessLapPinvScaled` of `W_6`. -/
noncomputable def exampleW6SignlessLapPinv : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / 20 : ℝ) • exampleW6SignlessLapPinvScaled

/-- Definitional unfolding of `exampleW6SignlessLapPinv`. -/
theorem exampleW6SignlessLapPinv_def :
    exampleW6SignlessLapPinv = (1 / 20 : ℝ) • exampleW6SignlessLapPinvScaled := by
  unfold exampleW6SignlessLapPinv; rfl

private def exampleW6SignlessLapZ : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![
    ![5, 1, 1, 1, 1, 1],
    ![1, 3, 1, 0, 0, 1],
    ![1, 1, 3, 1, 0, 0],
    ![1, 0, 1, 3, 1, 0],
    ![1, 0, 0, 1, 3, 1],
    ![1, 1, 0, 0, 1, 3]
  ]

private def exampleW6SignlessLapPinvScaledZ : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![
    ![5, -1, -1, -1, -1, -1],
    ![-1, 9, -3, 1, 1, -3],
    ![-1, -3, 9, -3, 1, 1],
    ![-1, 1, -3, 9, -3, 1],
    ![-1, 1, 1, -3, 9, -3],
    ![-1, -3, 1, 1, -3, 9]
  ]

private lemma exampleW6SignlessLap_eq_map :
    exampleW6SignlessLap = exampleW6SignlessLapZ.map (Int.castRingHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exampleW6SignlessLap_def, exampleW6SignlessLapZ]

private lemma exampleW6SignlessLapPinvScaled_eq_map :
    exampleW6SignlessLapPinvScaled = exampleW6SignlessLapPinvScaledZ.map (Int.castRingHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exampleW6SignlessLapPinvScaled_def, exampleW6SignlessLapPinvScaledZ]

/-- Identification of the concrete `W_6` signless Laplacian with the reindexed
`wheelSignlessLaplacian 5`. -/
theorem example_2_9_eq_wheelSignlessLaplacian :
    exampleW6SignlessLap =
      Matrix.reindex fin6EquivUnitSumFin5 fin6EquivUnitSumFin5 (wheelSignlessLaplacian 5) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, wheelSignlessLaplacian_def]
  fin_cases i <;> fin_cases j <;>
    simp [exampleW6SignlessLap_def, fin6EquivUnitSumFin5_symm_ne_zero, circTridiag_def,
      rowCirculant_apply, circTridiagVec_apply, Fin.val_neg']

/-- Explicit Moore–Penrose inverse of the `W_6` signless Laplacian matrix. -/
theorem example_2_9_pinv :
    exampleW6SignlessLap.pinv = (1 / 20 : ℝ) • exampleW6SignlessLapPinvScaled := by
  rw [exampleW6SignlessLap_eq_map, exampleW6SignlessLapPinvScaled_eq_map]
  simpa using pinv_eq_inv_smul_of_int exampleW6SignlessLapZ exampleW6SignlessLapPinvScaledZ 20
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- Explicit Moore–Penrose inverse of the `W_6` signless Laplacian expressed as
`exampleW6SignlessLapPinv`. -/
theorem example_2_9_pinv_eq : exampleW6SignlessLap.pinv = exampleW6SignlessLapPinv := by
  rw [exampleW6SignlessLapPinv_def, example_2_9_pinv]

/-! ### Example 3.2: Oriented incidence matrix `N` of `W_6` and `N⁺` -/

/-- The `6 × 10` oriented vertex-edge incidence matrix `N` of the wheel graph `W_6`. -/
def exampleW6OrientInc : Matrix (Fin 6) (Fin 10) ℝ :=
  Matrix.of ![
    ![1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 1, 0, 0, 0, -1],
    ![0, -1, 0, 0, 0, -1, 1, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, -1, 1, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, -1, 1, 0],
    ![0, 0, 0, 0, -1, 0, 0, 0, -1, 1]
  ]

/-- Definitional unfolding of `exampleW6OrientInc`. -/
theorem exampleW6OrientInc_def :
    exampleW6OrientInc = Matrix.of ![
      ![1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
      ![-1, 0, 0, 0, 0, 1, 0, 0, 0, -1],
      ![0, -1, 0, 0, 0, -1, 1, 0, 0, 0],
      ![0, 0, -1, 0, 0, 0, -1, 1, 0, 0],
      ![0, 0, 0, -1, 0, 0, 0, -1, 1, 0],
      ![0, 0, 0, 0, -1, 0, 0, 0, -1, 1]
    ] := by
  unfold exampleW6OrientInc; rfl

/-- The integer-scaled `10 × 6` matrix `66 • N⁺` for the oriented incidence matrix `N` of `W_6`. -/
def exampleW6OrientIncPinvScaled : Matrix (Fin 10) (Fin 6) ℝ :=
  Matrix.of ![
    ![11, -19, -1, 5, 5, -1],
    ![11, -1, -19, -1, 5, 5],
    ![11, 5, -1, -19, -1, 5],
    ![11, 5, 5, -1, -19, -1],
    ![11, -1, 5, 5, -1, -19],
    ![0, 18, -18, -6, 0, 6],
    ![0, 6, 18, -18, -6, 0],
    ![0, 0, 6, 18, -18, -6],
    ![0, -6, 0, 6, 18, -18],
    ![0, -18, -6, 0, 6, 18]
  ]

/-- Definitional unfolding of `exampleW6OrientIncPinvScaled`. -/
theorem exampleW6OrientIncPinvScaled_def :
    exampleW6OrientIncPinvScaled = Matrix.of ![
      ![11, -19, -1, 5, 5, -1],
      ![11, -1, -19, -1, 5, 5],
      ![11, 5, -1, -19, -1, 5],
      ![11, 5, 5, -1, -19, -1],
      ![11, -1, 5, 5, -1, -19],
      ![0, 18, -18, -6, 0, 6],
      ![0, 6, 18, -18, -6, 0],
      ![0, 0, 6, 18, -18, -6],
      ![0, -6, 0, 6, 18, -18],
      ![0, -18, -6, 0, 6, 18]
    ] := by
  unfold exampleW6OrientIncPinvScaled; rfl

/-- The explicit Moore–Penrose inverse `N⁺ = (1 / 66) • exampleW6OrientIncPinvScaled` of `W_6`. -/
noncomputable def exampleW6OrientIncPinv : Matrix (Fin 10) (Fin 6) ℝ :=
  (1 / 66 : ℝ) • exampleW6OrientIncPinvScaled

/-- Definitional unfolding of `exampleW6OrientIncPinv`. -/
theorem exampleW6OrientIncPinv_def :
    exampleW6OrientIncPinv = (1 / 66 : ℝ) • exampleW6OrientIncPinvScaled := by
  unfold exampleW6OrientIncPinv; rfl

private def exampleW6OrientIncZ : Matrix (Fin 6) (Fin 10) ℤ :=
  Matrix.of ![
    ![1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 0, 1, 0, 0, 0, -1],
    ![0, -1, 0, 0, 0, -1, 1, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, -1, 1, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, -1, 1, 0],
    ![0, 0, 0, 0, -1, 0, 0, 0, -1, 1]
  ]

private def exampleW6OrientIncPinvScaledZ : Matrix (Fin 10) (Fin 6) ℤ :=
  Matrix.of ![
    ![11, -19, -1, 5, 5, -1],
    ![11, -1, -19, -1, 5, 5],
    ![11, 5, -1, -19, -1, 5],
    ![11, 5, 5, -1, -19, -1],
    ![11, -1, 5, 5, -1, -19],
    ![0, 18, -18, -6, 0, 6],
    ![0, 6, 18, -18, -6, 0],
    ![0, 0, 6, 18, -18, -6],
    ![0, -6, 0, 6, 18, -18],
    ![0, -18, -6, 0, 6, 18]
  ]

private lemma exampleW6OrientInc_eq_map :
    exampleW6OrientInc = exampleW6OrientIncZ.map (Int.castRingHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exampleW6OrientInc_def, exampleW6OrientIncZ]

private lemma exampleW6OrientIncPinvScaled_eq_map :
    exampleW6OrientIncPinvScaled = exampleW6OrientIncPinvScaledZ.map (Int.castRingHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exampleW6OrientIncPinvScaled_def, exampleW6OrientIncPinvScaledZ]

/-- Identification of the concrete `W_6` oriented incidence matrix with the reindexed
`wheelOrientIncMatrix 5`. -/
theorem example_3_2_eq_wheelOrientIncMatrix :
    exampleW6OrientInc =
      Matrix.reindex fin6EquivUnitSumFin5 fin10EquivFin5SumFin5 (wheelOrientIncMatrix 5) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, wheelOrientIncMatrix_def]
  fin_cases i <;> fin_cases j <;>
    simp [exampleW6OrientInc_def, fin6EquivUnitSumFin5_symm_ne_zero, wheelCycleOrientInc_def,
      rowCirculant_apply, wheelCycleOrientIncVec_apply, Fin.val_neg']

/-- Explicit Moore–Penrose inverse of the `W_6` oriented incidence matrix. -/
theorem example_3_2_pinv :
    exampleW6OrientInc.pinv = (1 / 66 : ℝ) • exampleW6OrientIncPinvScaled := by
  rw [exampleW6OrientInc_eq_map, exampleW6OrientIncPinvScaled_eq_map]
  simpa using pinv_eq_inv_smul_of_int exampleW6OrientIncZ exampleW6OrientIncPinvScaledZ 66
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- Explicit Moore–Penrose inverse of the `W_6` oriented incidence matrix expressed as
`exampleW6OrientIncPinv`. -/
theorem example_3_2_pinv_eq : exampleW6OrientInc.pinv = exampleW6OrientIncPinv := by
  rw [exampleW6OrientIncPinv_def, example_3_2_pinv]

/-! ### Example 3.7: Laplacian matrix `L` of `W_6` and `L⁺` -/

/-- The `6 × 6` Laplacian matrix `L` of the wheel graph `W_6`. -/
def exampleW6Lap : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![
    ![5, -1, -1, -1, -1, -1],
    ![-1, 3, -1, 0, 0, -1],
    ![-1, -1, 3, -1, 0, 0],
    ![-1, 0, -1, 3, -1, 0],
    ![-1, 0, 0, -1, 3, -1],
    ![-1, -1, 0, 0, -1, 3]
  ]

/-- Definitional unfolding of `exampleW6Lap`. -/
theorem exampleW6Lap_def :
    exampleW6Lap = Matrix.of ![
      ![5, -1, -1, -1, -1, -1],
      ![-1, 3, -1, 0, 0, -1],
      ![-1, -1, 3, -1, 0, 0],
      ![-1, 0, -1, 3, -1, 0],
      ![-1, 0, 0, -1, 3, -1],
      ![-1, -1, 0, 0, -1, 3]
    ] := by
  unfold exampleW6Lap; rfl

/-- The integer-scaled `6 × 6` matrix `396 • L⁺` for the Laplacian `L` of `W_6`. -/
def exampleW6LapPinvScaled : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![
    ![55, -11, -11, -11, -11, -11],
    ![-11, 103, -5, -41, -41, -5],
    ![-11, -5, 103, -5, -41, -41],
    ![-11, -41, -5, 103, -5, -41],
    ![-11, -41, -41, -5, 103, -5],
    ![-11, -5, -41, -41, -5, 103]
  ]

/-- Definitional unfolding of `exampleW6LapPinvScaled`. -/
theorem exampleW6LapPinvScaled_def :
    exampleW6LapPinvScaled = Matrix.of ![
      ![55, -11, -11, -11, -11, -11],
      ![-11, 103, -5, -41, -41, -5],
      ![-11, -5, 103, -5, -41, -41],
      ![-11, -41, -5, 103, -5, -41],
      ![-11, -41, -41, -5, 103, -5],
      ![-11, -5, -41, -41, -5, 103]
    ] := by
  unfold exampleW6LapPinvScaled; rfl

/-- The explicit Moore–Penrose inverse `L⁺ = (1 / 396) • exampleW6LapPinvScaled` of `W_6`. -/
noncomputable def exampleW6LapPinv : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / 396 : ℝ) • exampleW6LapPinvScaled

/-- Definitional unfolding of `exampleW6LapPinv`. -/
theorem exampleW6LapPinv_def :
    exampleW6LapPinv = (1 / 396 : ℝ) • exampleW6LapPinvScaled := by
  unfold exampleW6LapPinv; rfl

private def exampleW6LapZ : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![
    ![5, -1, -1, -1, -1, -1],
    ![-1, 3, -1, 0, 0, -1],
    ![-1, -1, 3, -1, 0, 0],
    ![-1, 0, -1, 3, -1, 0],
    ![-1, 0, 0, -1, 3, -1],
    ![-1, -1, 0, 0, -1, 3]
  ]

private def exampleW6LapPinvScaledZ : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of ![
    ![55, -11, -11, -11, -11, -11],
    ![-11, 103, -5, -41, -41, -5],
    ![-11, -5, 103, -5, -41, -41],
    ![-11, -41, -5, 103, -5, -41],
    ![-11, -41, -41, -5, 103, -5],
    ![-11, -5, -41, -41, -5, 103]
  ]

private lemma exampleW6Lap_eq_map :
    exampleW6Lap = exampleW6LapZ.map (Int.castRingHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exampleW6Lap_def, exampleW6LapZ]

private lemma exampleW6LapPinvScaled_eq_map :
    exampleW6LapPinvScaled = exampleW6LapPinvScaledZ.map (Int.castRingHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exampleW6LapPinvScaled_def, exampleW6LapPinvScaledZ]

/-- Identification of the concrete `W_6` Laplacian with the reindexed `wheelLaplacian 5`. -/
theorem example_3_7_eq_wheelLaplacian :
    exampleW6Lap =
      Matrix.reindex fin6EquivUnitSumFin5 fin6EquivUnitSumFin5 (wheelLaplacian 5) := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, wheelLaplacian_def]
  fin_cases i <;> fin_cases j <;>
    simp [exampleW6Lap_def, fin6EquivUnitSumFin5_symm_ne_zero, circTridiag_def,
      rowCirculant_apply, circTridiagVec_apply, Fin.val_neg']

/-- Explicit Moore–Penrose inverse of the `W_6` Laplacian matrix. -/
theorem example_3_7_pinv :
    exampleW6Lap.pinv = (1 / 396 : ℝ) • exampleW6LapPinvScaled := by
  rw [exampleW6Lap_eq_map, exampleW6LapPinvScaled_eq_map]
  simpa using pinv_eq_inv_smul_of_int exampleW6LapZ exampleW6LapPinvScaledZ 396
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- Explicit Moore–Penrose inverse of the `W_6` Laplacian expressed as `exampleW6LapPinv`. -/
theorem example_3_7_pinv_eq : exampleW6Lap.pinv = exampleW6LapPinv := by
  rw [exampleW6LapPinv_def, example_3_7_pinv]

end Papers.arxiv_2201_02579
