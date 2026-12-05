module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, David M. Alexander, Zhongming
   Chen, Chen Ling, Ziyan Luo, "Low Rank Approximation of Dual Complex Matrices",
   arXiv:2201.12781v1, https://arxiv.org/abs/2201.12781. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12781.GramUnitaryAlgorithm

import PaperLib.Algebra.DualNumber.Matrix
import PaperLib.LinearAlgebra.Quaternion.EckartYoung

/-!
# Truncated SVD Algorithm and Relative Frobenius Error for Dual Complex Matrices

This module formalizes Algorithm 2 of Section 8.1 and the exact Frobenius-norm and relative-error
identities of Example 8.4 in Section 8.2 of Qi, Alexander, Chen, Ling, and Luo
(`arXiv:2201.12781v1`) under standard Lean axioms, building on Algorithm 1 in
`Papers.arxiv_2201_12781.GramUnitaryAlgorithm`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2201_12781`:

* **Algorithm 2**: `alg2U1`, `alg2U2`, `alg2Sigma1St`, `alg2Sigma1Inf`, `alg2Sigma1InvInf`,
  `alg2Sigma1`, `alg2Sigma1Inv`, `alg2V1St`, `alg2V1Inf`, `alg2V1`, `alg2G`, `alg2U`, `alg2V`,
  `alg2SingularValues`, `alg2Sigma`, `alg2_dualARank_eq_card`, `alg2Sigma1_sq`,
  `alg2Sigma1_mul_inv`, `isPartiallyDualUnitary_alg2V1`, `isDualUnitary_alg2U`,
  `isDualUnitary_alg2V`, `alg2_svd_eq`, `alg2_singularValues_eq`, `alg2_truncated_svd_optimal`,
  `exists_alg2_execution`.
* **Example 8.4 relative error**: `dualFrobNorm_eq_dualSqrt_sum_sq_of_map_fst_ne_zero`,
  `dualFrobNorm_trunc_sub_eq_dualVecNorm`,
  `dualFrobNorm_trunc_sub_eq_dualSqrt_sum_sq_of_lt_dualARank`, `dualTruncRelErr_nonneg`,
  `dualTruncRelErr_le_one`, `dualTruncRelErr_eq_zero_iff`, `dualTruncRelErr_antitone`,
  `dualTruncRelErr_le_of_dualRank_le`.
* **Concrete witness**: `exists_fin_three_sec8_benchmark_witness`.

## Source correspondence

* Section 8.1 Algorithm 2 (, `DCMbrain.tex`, lines 1190–1242):
  `alg2U1` through `exists_alg2_execution`.
* Section 8.2 Example 8.4 (, `DCMbrain.tex`, lines 1538–1558):
  `dualFrobNorm_eq_dualSqrt_sum_sq_of_map_fst_ne_zero` through `dualTruncRelErr_le_of_dualRank_le`.

## Formalization Notes

None (the Algorithm 1 line 1166 erratum is formalized in `GramUnitaryAlgorithm.lean`).
-/

public section

namespace Papers.arxiv_2201_12781

open Matrix DualNumber TrivSqZeroExt
open scoped Matrix ComplexOrder Papers.arxiv_2201_12781

private lemma ext_dual_matrix {α β : Type*} {X Y : Matrix α β ℂ[ε]}
    (hf : X.map fst = Y.map fst) (hs : X.map snd = Y.map snd) : X = Y := by
  ext i j : 2
  · exact congr_fun₂ hf i j
  · exact congr_fun₂ hs i j

private lemma map_fst_inl_add_inr {α β : Type*} (X Y : Matrix α β ℂ) :
    (X.map (inl : ℂ → ℂ[ε]) + Y.map (inr : ℂ → ℂ[ε])).map fst = X :=
  Matrix.ext fun _ _ ↦ by simp

private lemma map_snd_inl_add_inr {α β : Type*} (X Y : Matrix α β ℂ) :
    (X.map (inl : ℂ → ℂ[ε]) + Y.map (inr : ℂ → ℂ[ε])).map snd = Y :=
  Matrix.ext fun _ _ ↦ by simp

private lemma reindex_one_eq {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    Matrix.reindex e e (1 : Matrix α α ℂ) = 1 :=
  Matrix.ext fun a b ↦ by
    by_cases h : a = b <;> simp [reindex_apply, Matrix.one_apply, h, e.symm.injective.ne]

private lemma isDualUnitary_of_fst_and_snd {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ[ε]}
    (hf : (U.map fst)ᴴ * U.map fst = 1)
    (hs : (U.map fst)ᴴ * U.map snd + (U.map snd)ᴴ * U.map fst = 0) : IsDualUnitary U := by
  rw [isDualUnitary_def]
  exact ext_dual_matrix (by simpa [map_fst_mul, map_fst_conjTranspose] using hf)
    (by simpa [map_snd_mul, map_fst_conjTranspose, map_snd_conjTranspose] using hs)

/-! ### 1. Algorithm 2: Dual complex SVD and truncated SVD optimality -/

section Algorithm2

variable {m n r_a : ℕ}

private lemma conjTranspose_map_inl {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℂ) :
    (W.map (inl : ℂ → ℂ[ε]))ᴴ = Wᴴ.map inl := by ext a b : 2 <;> simp [conjTranspose_apply]

private lemma map_fst_map_inl {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℂ) :
    (W.map (inl : ℂ → ℂ[ε])).map fst = W := Matrix.ext fun _ _ ↦ by simp

private lemma map_snd_map_inl {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℂ) :
    (W.map (inl : ℂ → ℂ[ε])).map snd = 0 := Matrix.ext fun _ _ ↦ by simp

private lemma conjTranspose_extendDualCols_mul_extendDualCols {R : Type*} [Semiring R]
    [StarRing R] {p q r : ℕ} (hr_p : r ≤ p) (hr_q : r ≤ q)
    (X₁ : Matrix (Fin p) (Fin r) R) (X₂ : Matrix (Fin p) (Fin (p - r)) R)
    (B : Matrix (Fin p) (Fin q) R) (Y₁ : Matrix (Fin q) (Fin r) R)
    (Y₂ : Matrix (Fin q) (Fin (q - r)) R) :
    (∀ (i : Fin p) (j : Fin q) (hi : (i : ℕ) < r) (hj : (j : ℕ) < r),
      ((extendDualCols hr_p X₁ X₂)ᴴ * B * extendDualCols hr_q Y₁ Y₂) i j =
        (X₁ᴴ * B * Y₁) ⟨i, hi⟩ ⟨j, hj⟩) ∧
    (∀ (i : Fin p) (j : Fin q) (hi : (i : ℕ) < r) (hj : r ≤ (j : ℕ)),
      ((extendDualCols hr_p X₁ X₂)ᴴ * B * extendDualCols hr_q Y₁ Y₂) i j =
        (X₁ᴴ * B * Y₂) ⟨i, hi⟩ ⟨(j : ℕ) - r, by omega⟩) ∧
    (∀ (i : Fin p) (j : Fin q) (hi : r ≤ (i : ℕ)) (hj : (j : ℕ) < r),
      ((extendDualCols hr_p X₁ X₂)ᴴ * B * extendDualCols hr_q Y₁ Y₂) i j =
        (X₂ᴴ * B * Y₁) ⟨(i : ℕ) - r, by omega⟩ ⟨j, hj⟩) ∧
    (∀ (i : Fin p) (j : Fin q) (hi : r ≤ (i : ℕ)) (hj : r ≤ (j : ℕ)),
      ((extendDualCols hr_p X₁ X₂)ᴴ * B * extendDualCols hr_q Y₁ Y₂) i j =
        (X₂ᴴ * B * Y₂) ⟨(i : ℕ) - r, by omega⟩ ⟨(j : ℕ) - r, by omega⟩) :=
  ⟨fun _ _ hi hj ↦ by simp [Matrix.mul_apply, conjTranspose_apply, extendDualCols_apply_of_lt,
      hi, hj],
   fun _ _ hi hj ↦ by simp [Matrix.mul_apply, conjTranspose_apply, extendDualCols_apply_of_lt,
      extendDualCols_apply_of_le, hi, hj],
   fun _ _ hi hj ↦ by simp [Matrix.mul_apply, conjTranspose_apply, extendDualCols_apply_of_lt,
      extendDualCols_apply_of_le, hi, hj],
   fun _ _ hi hj ↦ by simp [Matrix.mul_apply, conjTranspose_apply, extendDualCols_apply_of_le,
      hi, hj]⟩

private lemma isDualUnitary_extendDualCols_mul_inl {p r : ℕ} (hr : r ≤ p)
    {A₁ : Matrix (Fin p) (Fin r) ℂ[ε]} {A₂ : Matrix (Fin p) (Fin (p - r)) ℂ[ε]}
    {W : Matrix (Fin (p - r)) (Fin (p - r)) ℂ}
    (hA : IsDualUnitary (extendDualCols hr A₁ A₂)) (hW : Wᴴ * W = 1) :
    IsDualUnitary (extendDualCols hr A₁ (A₂ * W.map inl)) := by
  obtain ⟨hA₁₁, hA₁₂, hA₂₂⟩ := (isDualUnitary_extendDualCols_iff hr A₁ A₂).mp hA
  have hmap_one : (1 : Matrix (Fin (p - r)) (Fin (p - r)) ℂ).map (inl : ℂ → ℂ[ε]) = 1 := by
    ext a b : 2 <;> by_cases h : a = b <;> simp [Matrix.one_apply, h]
  rw [isDualUnitary_extendDualCols_iff]
  refine ⟨hA₁₁, by rw [← Matrix.mul_assoc, hA₁₂, Matrix.zero_mul], ?_⟩
  rw [conjTranspose_mul, conjTranspose_map_inl, Matrix.mul_assoc, ← Matrix.mul_assoc A₂ᴴ A₂, hA₂₂,
    Matrix.one_mul, map_inl_mul_map_inl, hW, hmap_one]

section Alg2Defs
variable (hra_n : r_a ≤ n)

/-- Leading `r_a` columns `U¹ = (U_B)_{:, 1:r_a}` of the Gram eigenbasis. -/
def alg2U1 (U_B : Matrix (Fin n) (Fin n) ℂ[ε]) : Matrix (Fin n) (Fin r_a) ℂ[ε] :=
  U_B.submatrix id (Fin.castLE hra_n)
/-- Definitional formula for `alg2U1`. -/
theorem alg2U1_def (U_B : Matrix (Fin n) (Fin n) ℂ[ε]) :
    alg2U1 hra_n U_B = U_B.submatrix id (Fin.castLE hra_n) := by rfl
@[simp, grind =]
theorem alg2U1_apply (U_B : Matrix (Fin n) (Fin n) ℂ[ε]) (i : Fin n) (j : Fin r_a) :
    alg2U1 hra_n U_B i j = U_B i (Fin.castLE hra_n j) := by rfl

/-- Trailing `n - r_a` columns `U² = (U_B)_{:, r_a+1:n}` of the Gram eigenbasis. -/
def alg2U2 (U_B : Matrix (Fin n) (Fin n) ℂ[ε]) : Matrix (Fin n) (Fin (n - r_a)) ℂ[ε] :=
  U_B.submatrix id fun j : Fin (n - r_a) ↦ ⟨r_a + j, by omega⟩
/-- Definitional formula for `alg2U2`. -/
theorem alg2U2_def (U_B : Matrix (Fin n) (Fin n) ℂ[ε]) :
    alg2U2 hra_n U_B = U_B.submatrix id fun j : Fin (n - r_a) ↦ ⟨r_a + j, by omega⟩ := by rfl
@[simp, grind =]
theorem alg2U2_apply (U_B : Matrix (Fin n) (Fin n) ℂ[ε]) (i : Fin n) (j : Fin (n - r_a)) :
    alg2U2 hra_n U_B i j = U_B i ⟨r_a + j, by omega⟩ := by rfl

private lemma extendDualCols_alg2U1_alg2U2 (U_B : Matrix (Fin n) (Fin n) ℂ[ε]) :
    extendDualCols hra_n (alg2U1 hra_n U_B) (alg2U2 hra_n U_B) = U_B := Matrix.ext fun i j ↦ by
  by_cases hj : (j : ℕ) < r_a
  · rw [extendDualCols_apply_of_lt hra_n _ _ i j hj]; rfl
  · rw [extendDualCols_apply_of_le hra_n _ _ i j (not_lt.mp hj)]
    exact congrArg (U_B i) (Fin.ext (Nat.add_sub_of_le (not_lt.mp hj)))

/-- Standard part `Σ¹_st = diag(√λ₁, ..., √λ_{r_a})`. -/
noncomputable def alg2Sigma1St (σ_B : Fin n → ℝ[ε]) : Matrix (Fin r_a) (Fin r_a) ℂ :=
  diagonal fun i : Fin r_a ↦ (√(σ_B (Fin.castLE hra_n i)).fst : ℂ)
/-- Definitional formula for `alg2Sigma1St`. -/
theorem alg2Sigma1St_def (σ_B : Fin n → ℝ[ε]) :
    alg2Sigma1St hra_n σ_B =
      diagonal fun i : Fin r_a ↦ (√(σ_B (Fin.castLE hra_n i)).fst : ℂ) := by rfl

/-- Infinitesimal part `Σ¹_I = diag(λ_{i,I} / (2 √λ_i))`. -/
noncomputable def alg2Sigma1Inf (σ_B : Fin n → ℝ[ε]) : Matrix (Fin r_a) (Fin r_a) ℂ :=
  diagonal fun i : Fin r_a ↦
    (((σ_B (Fin.castLE hra_n i)).snd / (2 * √(σ_B (Fin.castLE hra_n i)).fst) : ℝ) : ℂ)
/-- Definitional formula for `alg2Sigma1Inf`. -/
theorem alg2Sigma1Inf_def (σ_B : Fin n → ℝ[ε]) :
    alg2Sigma1Inf hra_n σ_B = diagonal fun i : Fin r_a ↦
      (((σ_B (Fin.castLE hra_n i)).snd / (2 * √(σ_B (Fin.castLE hra_n i)).fst) : ℝ) : ℂ) := by rfl

/-- Infinitesimal inverse part `Σ_I⁻ = diag(λ_{i,I} / (-2 λ_i √λ_i))`. -/
noncomputable def alg2Sigma1InvInf (σ_B : Fin n → ℝ[ε]) : Matrix (Fin r_a) (Fin r_a) ℂ :=
  diagonal fun i : Fin r_a ↦
    (((σ_B (Fin.castLE hra_n i)).snd /
      (-2 * (σ_B (Fin.castLE hra_n i)).fst * √(σ_B (Fin.castLE hra_n i)).fst) : ℝ) : ℂ)
/-- Definitional formula for `alg2Sigma1InvInf`. -/
theorem alg2Sigma1InvInf_def (σ_B : Fin n → ℝ[ε]) :
    alg2Sigma1InvInf hra_n σ_B = diagonal fun i : Fin r_a ↦
      (((σ_B (Fin.castLE hra_n i)).snd /
        (-2 * (σ_B (Fin.castLE hra_n i)).fst * √(σ_B (Fin.castLE hra_n i)).fst) : ℝ) : ℂ) := by rfl

/-- Combined dual complex diagonal matrix `Σ¹ = Σ¹_st + Σ¹_I ε`. -/
noncomputable def alg2Sigma1 (σ_B : Fin n → ℝ[ε]) : Matrix (Fin r_a) (Fin r_a) ℂ[ε] :=
  (alg2Sigma1St hra_n σ_B).map inl + (alg2Sigma1Inf hra_n σ_B).map inr
/-- Definitional formula for `alg2Sigma1`. -/
theorem alg2Sigma1_def (σ_B : Fin n → ℝ[ε]) :
    alg2Sigma1 hra_n σ_B =
      (alg2Sigma1St hra_n σ_B).map inl + (alg2Sigma1Inf hra_n σ_B).map inr := by rfl

/-- Combined dual complex inverse diagonal matrix `(Σ¹)⁻¹ = (Σ¹_st)⁻¹ + Σ_I⁻ ε`. -/
noncomputable def alg2Sigma1Inv (σ_B : Fin n → ℝ[ε]) : Matrix (Fin r_a) (Fin r_a) ℂ[ε] :=
  (alg2Sigma1St hra_n σ_B)⁻¹.map inl + (alg2Sigma1InvInf hra_n σ_B).map inr
/-- Definitional formula for `alg2Sigma1Inv`. -/
theorem alg2Sigma1Inv_def (σ_B : Fin n → ℝ[ε]) :
    alg2Sigma1Inv hra_n σ_B =
      (alg2Sigma1St hra_n σ_B)⁻¹.map inl + (alg2Sigma1InvInf hra_n σ_B).map inr := by rfl

private lemma inv_alg2Sigma1St {σ_B : Fin n → ℝ[ε]}
    (hpos : ∀ i : Fin r_a, 0 < (σ_B (Fin.castLE hra_n i)).fst) :
    (alg2Sigma1St hra_n σ_B)⁻¹ =
      diagonal fun i : Fin r_a ↦ ((√(σ_B (Fin.castLE hra_n i)).fst : ℂ)⁻¹) :=
  Matrix.inv_eq_right_inv <| by
    rw [alg2Sigma1St_def, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i ↦
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hpos i)).ne'))

private lemma conjTranspose_alg2Sigma1Inv {σ_B : Fin n → ℝ[ε]}
    (hpos : ∀ i : Fin r_a, 0 < (σ_B (Fin.castLE hra_n i)).fst) :
    (alg2Sigma1Inv hra_n σ_B)ᴴ = alg2Sigma1Inv hra_n σ_B := by
  rw [alg2Sigma1Inv_def, inv_alg2Sigma1St hra_n hpos, alg2Sigma1InvInf_def]
  exact ext_dual_matrix
    (by rw [map_fst_conjTranspose, map_fst_inl_add_inr, diagonal_conjTranspose];
        exact congrArg diagonal (funext fun _ ↦ by simp))
    (by rw [map_snd_conjTranspose, map_snd_inl_add_inr, diagonal_conjTranspose];
        exact congrArg diagonal (funext fun _ ↦ by simp))

private lemma alg2Sigma1_eq_diagonal_dualSqrt {σ_B : Fin n → ℝ[ε]}
    (hpos : ∀ i : Fin r_a, 0 < (σ_B (Fin.castLE hra_n i)).fst) :
    alg2Sigma1 hra_n σ_B =
      diagonal fun i : Fin r_a ↦ ofReal (dualSqrt (σ_B (Fin.castLE hra_n i))) :=
  Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      rw [alg2Sigma1_def, Matrix.add_apply, Matrix.map_apply, Matrix.map_apply,
        alg2Sigma1St_def, alg2Sigma1Inf_def, diagonal_apply_eq, diagonal_apply_eq,
        diagonal_apply_eq, dualSqrt_of_fst_pos (hpos i)]
      ext <;> simp
    · simp [alg2Sigma1_def, alg2Sigma1St_def, alg2Sigma1Inf_def, hij]

/-- Squaring `alg2Sigma1 hra_n σ_B` recovers the leading `r_a × r_a` diagonal block of `σ_B`. -/
theorem alg2Sigma1_sq {σ_B : Fin n → ℝ[ε]}
    (hpos : ∀ i : Fin r_a, 0 < (σ_B (Fin.castLE hra_n i)).fst) :
    alg2Sigma1 hra_n σ_B * alg2Sigma1 hra_n σ_B =
      diagonal fun i : Fin r_a ↦ ofReal (σ_B (Fin.castLE hra_n i)) := by
  rw [alg2Sigma1_eq_diagonal_dualSqrt hra_n hpos, diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i ↦ by rw [← map_mul, ← sq, dualSqrt_sq_of_fst_pos (hpos i)])

/-- `alg2Sigma1 hra_n σ_B` and `alg2Sigma1Inv hra_n σ_B` are two-sided multiplicative inverses. -/
theorem alg2Sigma1_mul_inv {σ_B : Fin n → ℝ[ε]}
    (hpos : ∀ i : Fin r_a, 0 < (σ_B (Fin.castLE hra_n i)).fst) :
    alg2Sigma1 hra_n σ_B * alg2Sigma1Inv hra_n σ_B = 1 ∧
      alg2Sigma1Inv hra_n σ_B * alg2Sigma1 hra_n σ_B = 1 := by
  have hinv_st := inv_alg2Sigma1St hra_n hpos
  have hlr : alg2Sigma1 hra_n σ_B * alg2Sigma1Inv hra_n σ_B = 1 := ext_dual_matrix
    (by
      rw [map_fst_mul, alg2Sigma1_def, alg2Sigma1Inv_def, map_fst_inl_add_inr, map_fst_inl_add_inr,
        hinv_st, alg2Sigma1St_def, diagonal_mul_diagonal, map_fst_one, ← diagonal_one]
      exact congrArg diagonal (funext fun i ↦
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hpos i)).ne')))
    (by
      rw [map_snd_mul, alg2Sigma1_def, alg2Sigma1Inv_def, map_fst_inl_add_inr, map_snd_inl_add_inr,
        map_fst_inl_add_inr, map_snd_inl_add_inr, hinv_st, alg2Sigma1St_def, alg2Sigma1Inf_def,
        alg2Sigma1InvInf_def, diagonal_mul_diagonal, diagonal_mul_diagonal, map_snd_one]
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, diagonal_apply_eq, Matrix.zero_apply]
        have hfst_ne : (σ_B (Fin.castLE hra_n i)).fst ≠ 0 := (hpos i).ne'
        have hsq_ne : √(σ_B (Fin.castLE hra_n i)).fst ≠ 0 := (Real.sqrt_pos.mpr (hpos i)).ne'
        have hsq : √(σ_B (Fin.castLE hra_n i)).fst ^ 2 = (σ_B (Fin.castLE hra_n i)).fst :=
          Real.sq_sqrt (hpos i).le
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
        exact Complex.ofReal_eq_zero.mpr (by field_simp; rw [hsq]; ring)
      · simp [hij])
  exact ⟨hlr, mul_eq_one_comm.mp hlr⟩

/-- Standard part `V¹_st = A_st U¹_st (Σ¹_st)⁻¹` of the leading left singular columns. -/
noncomputable def alg2V1St (A : Matrix (Fin m) (Fin n) ℂ[ε]) (U_B : Matrix (Fin n) (Fin n) ℂ[ε])
    (σ_B : Fin n → ℝ[ε]) : Matrix (Fin m) (Fin r_a) ℂ :=
  A.map fst * (alg2U1 hra_n U_B).map fst * (alg2Sigma1St hra_n σ_B)⁻¹
/-- Definitional formula for `alg2V1St`. -/
theorem alg2V1St_def (A : Matrix (Fin m) (Fin n) ℂ[ε]) (U_B : Matrix (Fin n) (Fin n) ℂ[ε])
    (σ_B : Fin n → ℝ[ε]) :
    alg2V1St hra_n A U_B σ_B =
      A.map fst * (alg2U1 hra_n U_B).map fst * (alg2Sigma1St hra_n σ_B)⁻¹ := by rfl

/-- Infinitesimal part `V¹_I = A_st U¹_st Σ_I⁻ + A_st U¹_I (Σ¹_st)⁻¹ + A_I U¹_st (Σ¹_st)⁻¹`. -/
noncomputable def alg2V1Inf (A : Matrix (Fin m) (Fin n) ℂ[ε]) (U_B : Matrix (Fin n) (Fin n) ℂ[ε])
    (σ_B : Fin n → ℝ[ε]) : Matrix (Fin m) (Fin r_a) ℂ :=
  A.map fst * (alg2U1 hra_n U_B).map fst * alg2Sigma1InvInf hra_n σ_B +
    A.map fst * (alg2U1 hra_n U_B).map snd * (alg2Sigma1St hra_n σ_B)⁻¹ +
    A.map snd * (alg2U1 hra_n U_B).map fst * (alg2Sigma1St hra_n σ_B)⁻¹
/-- Definitional formula for `alg2V1Inf`. -/
theorem alg2V1Inf_def (A : Matrix (Fin m) (Fin n) ℂ[ε]) (U_B : Matrix (Fin n) (Fin n) ℂ[ε])
    (σ_B : Fin n → ℝ[ε]) :
    alg2V1Inf hra_n A U_B σ_B =
      A.map fst * (alg2U1 hra_n U_B).map fst * alg2Sigma1InvInf hra_n σ_B +
        A.map fst * (alg2U1 hra_n U_B).map snd * (alg2Sigma1St hra_n σ_B)⁻¹ +
        A.map snd * (alg2U1 hra_n U_B).map fst * (alg2Sigma1St hra_n σ_B)⁻¹ := by rfl

/-- Dual complex leading left singular block `V¹ = V¹_st + V¹_I ε`. -/
noncomputable def alg2V1 (A : Matrix (Fin m) (Fin n) ℂ[ε]) (U_B : Matrix (Fin n) (Fin n) ℂ[ε])
    (σ_B : Fin n → ℝ[ε]) : Matrix (Fin m) (Fin r_a) ℂ[ε] :=
  (alg2V1St hra_n A U_B σ_B).map inl + (alg2V1Inf hra_n A U_B σ_B).map inr
/-- Definitional formula for `alg2V1`. -/
theorem alg2V1_def (A : Matrix (Fin m) (Fin n) ℂ[ε]) (U_B : Matrix (Fin n) (Fin n) ℂ[ε])
    (σ_B : Fin n → ℝ[ε]) :
    alg2V1 hra_n A U_B σ_B =
      (alg2V1St hra_n A U_B σ_B).map inl + (alg2V1Inf hra_n A U_B σ_B).map inr := by rfl

private lemma alg2V1_eq_mul (A : Matrix (Fin m) (Fin n) ℂ[ε]) (U_B : Matrix (Fin n) (Fin n) ℂ[ε])
    (σ_B : Fin n → ℝ[ε]) :
    alg2V1 hra_n A U_B σ_B = A * alg2U1 hra_n U_B * alg2Sigma1Inv hra_n σ_B :=
  ext_dual_matrix
    (by rw [alg2V1_def, map_fst_inl_add_inr, alg2V1St_def, map_fst_mul, map_fst_mul,
      alg2Sigma1Inv_def, map_fst_inl_add_inr])
    (by rw [alg2V1_def, map_snd_inl_add_inr, alg2V1Inf_def, map_snd_mul, map_fst_mul, map_snd_mul,
      alg2Sigma1Inv_def, map_fst_inl_add_inr, map_snd_inl_add_inr, Matrix.add_mul, add_assoc])

/-- Residual complex matrix `G = (V²_st)ᴴ A_st U²_I + (V²_st)ᴴ A_I U²_st`. -/
def alg2G (A : Matrix (Fin m) (Fin n) ℂ[ε]) (U_B : Matrix (Fin n) (Fin n) ℂ[ε])
    (V2 : Matrix (Fin m) (Fin (m - r_a)) ℂ[ε]) : Matrix (Fin (m - r_a)) (Fin (n - r_a)) ℂ :=
  (V2.map fst)ᴴ * A.map fst * (alg2U2 hra_n U_B).map snd +
    (V2.map fst)ᴴ * A.map snd * (alg2U2 hra_n U_B).map fst
/-- Definitional formula for `alg2G`. -/
theorem alg2G_def (A : Matrix (Fin m) (Fin n) ℂ[ε]) (U_B : Matrix (Fin n) (Fin n) ℂ[ε])
    (V2 : Matrix (Fin m) (Fin (m - r_a)) ℂ[ε]) :
    alg2G hra_n A U_B V2 = (V2.map fst)ᴴ * A.map fst * (alg2U2 hra_n U_B).map snd +
      (V2.map fst)ᴴ * A.map snd * (alg2U2 hra_n U_B).map fst := by rfl

/-- Right dual unitary matrix `U = (U¹, U² W₂)`. -/
def alg2U (U_B : Matrix (Fin n) (Fin n) ℂ[ε]) (W₂ : Matrix (Fin (n - r_a)) (Fin (n - r_a)) ℂ) :
    Matrix (Fin n) (Fin n) ℂ[ε] :=
  extendDualCols hra_n (alg2U1 hra_n U_B) (alg2U2 hra_n U_B * W₂.map inl)
/-- Definitional formula for `alg2U`. -/
theorem alg2U_def (U_B : Matrix (Fin n) (Fin n) ℂ[ε])
    (W₂ : Matrix (Fin (n - r_a)) (Fin (n - r_a)) ℂ) :
    alg2U hra_n U_B W₂ = extendDualCols hra_n (alg2U1 hra_n U_B) (alg2U2 hra_n U_B * W₂.map inl) :=
  by rfl

/-- Standard and infinitesimal parts of `alg2U` match `(U¹_st, U²_st W₂)` and `(U¹_I, U²_I W₂)`. -/
theorem map_fst_and_snd_alg2U (U_B : Matrix (Fin n) (Fin n) ℂ[ε])
    (W₂ : Matrix (Fin (n - r_a)) (Fin (n - r_a)) ℂ) :
    (alg2U hra_n U_B W₂).map fst =
      extendDualCols hra_n ((alg2U1 hra_n U_B).map fst) ((alg2U2 hra_n U_B).map fst * W₂) ∧
    (alg2U hra_n U_B W₂).map snd =
      extendDualCols hra_n ((alg2U1 hra_n U_B).map snd) ((alg2U2 hra_n U_B).map snd * W₂) :=
  ⟨by rw [alg2U_def, map_extendDualCols, map_fst_mul, map_fst_map_inl],
   by rw [alg2U_def, map_extendDualCols, map_snd_mul, map_fst_map_inl, map_snd_map_inl,
     Matrix.mul_zero, zero_add]⟩

end Alg2Defs

/-- Left dual unitary matrix `V = (V¹, V² W₁)`. -/
noncomputable def alg2V (hra_m : r_a ≤ m) (hra_n : r_a ≤ n) (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (U_B : Matrix (Fin n) (Fin n) ℂ[ε]) (σ_B : Fin n → ℝ[ε])
    (V2 : Matrix (Fin m) (Fin (m - r_a)) ℂ[ε])
    (W₁ : Matrix (Fin (m - r_a)) (Fin (m - r_a)) ℂ) : Matrix (Fin m) (Fin m) ℂ[ε] :=
  extendDualCols hra_m (alg2V1 hra_n A U_B σ_B) (V2 * W₁.map inl)
/-- Definitional formula for `alg2V`. -/
theorem alg2V_def (hra_m : r_a ≤ m) (hra_n : r_a ≤ n) (A : Matrix (Fin m) (Fin n) ℂ[ε])
    (U_B : Matrix (Fin n) (Fin n) ℂ[ε]) (σ_B : Fin n → ℝ[ε])
    (V2 : Matrix (Fin m) (Fin (m - r_a)) ℂ[ε])
    (W₁ : Matrix (Fin (m - r_a)) (Fin (m - r_a)) ℂ) :
    alg2V hra_m hra_n A U_B σ_B V2 W₁ =
      extendDualCols hra_m (alg2V1 hra_n A U_B σ_B) (V2 * W₁.map inl) := by rfl

/-- Standard and infinitesimal parts of `alg2V` match `(V¹_st, V²_st W₁)` and `(V¹_I, V²_I W₁)`. -/
theorem map_fst_and_snd_alg2V (hra_m : r_a ≤ m) (hra_n : r_a ≤ n)
    (A : Matrix (Fin m) (Fin n) ℂ[ε]) (U_B : Matrix (Fin n) (Fin n) ℂ[ε]) (σ_B : Fin n → ℝ[ε])
    (V2 : Matrix (Fin m) (Fin (m - r_a)) ℂ[ε])
    (W₁ : Matrix (Fin (m - r_a)) (Fin (m - r_a)) ℂ) :
    (alg2V hra_m hra_n A U_B σ_B V2 W₁).map fst =
      extendDualCols hra_m (alg2V1St hra_n A U_B σ_B) (V2.map fst * W₁) ∧
    (alg2V hra_m hra_n A U_B σ_B V2 W₁).map snd =
      extendDualCols hra_m (alg2V1Inf hra_n A U_B σ_B) (V2.map snd * W₁) :=
  ⟨by rw [alg2V_def, map_extendDualCols, alg2V1_def, map_fst_inl_add_inr, map_fst_mul,
     map_fst_map_inl],
   by rw [alg2V_def, map_extendDualCols, alg2V1_def, map_snd_inl_add_inr, map_snd_mul,
     map_fst_map_inl, map_snd_map_inl, Matrix.mul_zero, zero_add]⟩

/-- Dual singular values combining `dualSqrt (σ_B i)` (`i < r_a`) and `inr (σ_G (i - r_a))`. -/
noncomputable def alg2SingularValues (hra_m : r_a ≤ m) (hra_n : r_a ≤ n) (σ_B : Fin n → ℝ[ε])
    (σ_G : Fin (min (m - r_a) (n - r_a)) → ℝ) : Fin (min m n) → ℝ[ε] := fun i ↦
  if hi : (i : ℕ) < r_a then dualSqrt (σ_B ⟨i, lt_of_lt_of_le hi hra_n⟩)
  else inr (σ_G ⟨(i : ℕ) - r_a, by
    have hm := lt_of_lt_of_le i.2 (min_le_left m n)
    have hn := lt_of_lt_of_le i.2 (min_le_right m n)
    exact lt_min (by omega) (by omega)⟩)
/-- Definitional formula for `alg2SingularValues`. -/
theorem alg2SingularValues_def (hra_m : r_a ≤ m) (hra_n : r_a ≤ n) (σ_B : Fin n → ℝ[ε])
    (σ_G : Fin (min (m - r_a) (n - r_a)) → ℝ) :
    alg2SingularValues hra_m hra_n σ_B σ_G = fun i : Fin (min m n) ↦
      if hi : (i : ℕ) < r_a then dualSqrt (σ_B ⟨i, lt_of_lt_of_le hi hra_n⟩)
      else inr (σ_G ⟨(i : ℕ) - r_a, by
        have hm := lt_of_lt_of_le i.2 (min_le_left m n)
        have hn := lt_of_lt_of_le i.2 (min_le_right m n)
        exact lt_min (by omega) (by omega)⟩) := by rfl
@[simp, grind =]
theorem alg2SingularValues_apply (hra_m : r_a ≤ m) (hra_n : r_a ≤ n) (σ_B : Fin n → ℝ[ε])
    (σ_G : Fin (min (m - r_a) (n - r_a)) → ℝ) (i : Fin (min m n)) :
    alg2SingularValues hra_m hra_n σ_B σ_G i =
      if hi : (i : ℕ) < r_a then dualSqrt (σ_B ⟨i, lt_of_lt_of_le hi hra_n⟩)
      else inr (σ_G ⟨(i : ℕ) - r_a, by
        have hm := lt_of_lt_of_le i.2 (min_le_left m n)
        have hn := lt_of_lt_of_le i.2 (min_le_right m n)
        exact lt_min (by omega) (by omega)⟩) := by rfl

/-- Rectangular diagonal singular-value matrix `rectDiagonal m n (ofReal ∘ alg2SingularValues)`. -/
noncomputable def alg2Sigma (hra_m : r_a ≤ m) (hra_n : r_a ≤ n) (σ_B : Fin n → ℝ[ε])
    (σ_G : Fin (min (m - r_a) (n - r_a)) → ℝ) : Matrix (Fin m) (Fin n) ℂ[ε] :=
  rectDiagonal m n (ofReal ∘ alg2SingularValues hra_m hra_n σ_B σ_G)
/-- Definitional formula for `alg2Sigma`. -/
theorem alg2Sigma_def (hra_m : r_a ≤ m) (hra_n : r_a ≤ n) (σ_B : Fin n → ℝ[ε])
    (σ_G : Fin (min (m - r_a) (n - r_a)) → ℝ) :
    alg2Sigma hra_m hra_n σ_B σ_G =
      rectDiagonal m n (ofReal ∘ alg2SingularValues hra_m hra_n σ_B σ_G) := by rfl

section Alg2Theorems
variable {A : Matrix (Fin m) (Fin n) ℂ[ε]} {U_B : Matrix (Fin n) (Fin n) ℂ[ε]}
  {σ_B : Fin n → ℝ[ε]} {V2 : Matrix (Fin m) (Fin (m - r_a)) ℂ[ε]}
  {W₁ : Matrix (Fin (m - r_a)) (Fin (m - r_a)) ℂ} {W₂ : Matrix (Fin (n - r_a)) (Fin (n - r_a)) ℂ}
  {σ_G : Fin (min (m - r_a) (n - r_a)) → ℝ}

/-- `dualARank A` equals the number of Gram eigenvalues `σ_B j` with strictly positive standard
part, and satisfies `dualARank A ≤ m` and `dualARank A ≤ n`. -/
theorem alg2_dualARank_eq_card (hU_B : IsDualUnitary U_B)
    (hB : Aᴴ * A = U_B * diagonal (ofReal ∘ σ_B) * U_Bᴴ) (hσ_anti : Antitone σ_B) :
    dualARank A = (Finset.univ.filter fun j : Fin n ↦ 0 < (σ_B j).fst).card ∧
      dualARank A ≤ m ∧ dualARank A ≤ n := by
  set hH := isHermitian_conjTranspose_mul_self A
  have hdiag : U_Bᴴ * (Aᴴ * A) * U_B = diagonal (ofReal ∘ σ_B) := by
    rw [hB]
    calc U_Bᴴ * (U_B * diagonal (ofReal ∘ σ_B) * U_Bᴴ) * U_B
        = (U_Bᴴ * U_B) * diagonal (ofReal ∘ σ_B) * (U_Bᴴ * U_B) := by simp only [Matrix.mul_assoc]
      _ = diagonal (ofReal ∘ σ_B) := by rw [hU_B, Matrix.one_mul, Matrix.mul_one]
  have hσ_eq := dualEigenvalues_eq_of_unitary_diagonal hH hσ_anti
    ((isDualUnitary_iff_mem_unitary U_B).mp hU_B) hdiag
  refine ⟨?_, (dualARank_le_min A).trans (min_le_left m n),
    (dualARank_le_min A).trans (min_le_right m n)⟩
  rw [dualARank_def]
  refine Finset.card_bij (fun i _ ↦ Fin.castLE (min_le_right m n) i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective _ h) (fun j hj ↦ ?_)
  · rw [hσ_eq, dualEigenvalues_conjTranspose_mul_self_eq_dualSingularValues_sq,
      dite_eq_left (by simpa using i.2), fst_pow]
    exact sq_pos_of_pos (Finset.mem_filter.mp hi).2
  · have hpos := (Finset.mem_filter.mp hj).2
    rw [hσ_eq, dualEigenvalues_conjTranspose_mul_self_eq_dualSingularValues_sq] at hpos
    by_cases hj_min : (j : ℕ) < min m n
    · rw [dite_eq_left hj_min, fst_pow] at hpos
      refine ⟨⟨j, hj_min⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
      exact lt_of_le_of_ne (fst_nonneg_of_nonneg (dualSingularValues_nonneg A _))
        (fun h0 ↦ by rw [← h0] at hpos; norm_num at hpos)
    · rw [dite_eq_right hj_min, fst_zero] at hpos; exact absurd hpos (lt_irrefl 0)

/-- `alg2V1 hra_n A U_B σ_B` is partially dual unitary (`V¹ᴴ * V¹ = 1`). -/
theorem isPartiallyDualUnitary_alg2V1 (hra_n : r_a ≤ n) (hU_B : IsDualUnitary U_B)
    (hB : Aᴴ * A = U_B * diagonal (ofReal ∘ σ_B) * U_Bᴴ)
    (hpos : ∀ i : Fin r_a, 0 < (σ_B (Fin.castLE hra_n i)).fst) :
    IsPartiallyDualUnitary (alg2V1 hra_n A U_B σ_B) := by
  have hU_ext : IsDualUnitary (extendDualCols hra_n (alg2U1 hra_n U_B) (alg2U2 hra_n U_B)) := by
    rwa [extendDualCols_alg2U1_alg2U2]
  obtain ⟨hU11, _, _⟩ := (isDualUnitary_extendDualCols_iff hra_n _ _).mp hU_ext
  have hGram_U1 : (Aᴴ * A) * alg2U1 hra_n U_B =
      alg2U1 hra_n U_B * (alg2Sigma1 hra_n σ_B * alg2Sigma1 hra_n σ_B) := by
    have hGram_U : (Aᴴ * A) * U_B = U_B * diagonal (ofReal ∘ σ_B) := by
      rw [hB, Matrix.mul_assoc, hU_B, Matrix.mul_one]
    rw [alg2Sigma1_sq hra_n hpos]; refine Matrix.ext fun i j ↦ ?_
    have h := congr_fun₂ hGram_U i (Fin.castLE hra_n j)
    rw [mul_diagonal] at h; rw [mul_diagonal]; simpa [alg2U1_def, Matrix.mul_apply] using h
  obtain ⟨hS_mul, hInv_mul⟩ := alg2Sigma1_mul_inv hra_n hpos
  rw [isPartiallyDualUnitary_iff, alg2V1_eq_mul, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_alg2Sigma1Inv hra_n hpos]
  calc alg2Sigma1Inv hra_n σ_B * ((alg2U1 hra_n U_B)ᴴ * Aᴴ) *
        (A * alg2U1 hra_n U_B * alg2Sigma1Inv hra_n σ_B)
      = alg2Sigma1Inv hra_n σ_B * ((alg2U1 hra_n U_B)ᴴ * ((Aᴴ * A) * alg2U1 hra_n U_B)) *
          alg2Sigma1Inv hra_n σ_B := by simp only [Matrix.mul_assoc]
    _ = alg2Sigma1Inv hra_n σ_B * (((alg2U1 hra_n U_B)ᴴ * alg2U1 hra_n U_B) *
          (alg2Sigma1 hra_n σ_B * alg2Sigma1 hra_n σ_B)) * alg2Sigma1Inv hra_n σ_B := by
          rw [hGram_U1]; simp only [Matrix.mul_assoc]
    _ = (alg2Sigma1Inv hra_n σ_B * alg2Sigma1 hra_n σ_B) *
          (alg2Sigma1 hra_n σ_B * alg2Sigma1Inv hra_n σ_B) := by
          rw [hU11, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hInv_mul, hS_mul, Matrix.one_mul]

/-- `alg2U hra_n U_B W₂` is dual unitary whenever `U_B` is dual unitary and `W₂` is unitary. -/
theorem isDualUnitary_alg2U (hra_n : r_a ≤ n) (hU_B : IsDualUnitary U_B) (hW₂ : W₂ᴴ * W₂ = 1) :
    IsDualUnitary (alg2U hra_n U_B W₂) :=
  isDualUnitary_extendDualCols_mul_inl hra_n (by rwa [extendDualCols_alg2U1_alg2U2]) hW₂

/-- `alg2V hra_m hra_n A U_B σ_B V2 W₁` is dual unitary whenever `(V¹, V²)` is dual unitary and
`W₁` is unitary. -/
theorem isDualUnitary_alg2V (hra_m : r_a ≤ m) (hra_n : r_a ≤ n)
    (hV : IsDualUnitary (extendDualCols hra_m (alg2V1 hra_n A U_B σ_B) V2)) (hW₁ : W₁ᴴ * W₁ = 1) :
    IsDualUnitary (alg2V hra_m hra_n A U_B σ_B V2 W₁) :=
  isDualUnitary_extendDualCols_mul_inl hra_m hV hW₁

private lemma alg2_svd_rectDiagonal (hra_m : r_a ≤ m) (hra_n : r_a ≤ n)
    (hU_B : IsDualUnitary U_B) (hB : Aᴴ * A = U_B * diagonal (ofReal ∘ σ_B) * U_Bᴴ)
    (hpos : ∀ i : Fin r_a, 0 < (σ_B (Fin.castLE hra_n i)).fst)
    (hzero : ∀ j : Fin (n - r_a), σ_B ⟨r_a + j, by omega⟩ = 0)
    (hV : IsDualUnitary (extendDualCols hra_m (alg2V1 hra_n A U_B σ_B) V2))
    (hG_svd : W₁ᴴ * alg2G hra_n A U_B V2 * W₂ =
      rectDiagonal (m - r_a) (n - r_a) fun i ↦ (σ_G i : ℂ)) :
    (alg2V hra_m hra_n A U_B σ_B V2 W₁)ᴴ * A * alg2U hra_n U_B W₂ =
      alg2Sigma hra_m hra_n σ_B σ_G := by
  set U1 := alg2U1 hra_n U_B; set U2 := alg2U2 hra_n U_B
  set V1 := alg2V1 hra_n A U_B σ_B; set S1 := alg2Sigma1 hra_n σ_B
  set S1_inv := alg2Sigma1Inv hra_n σ_B
  obtain ⟨_, hInv_mul⟩ := alg2Sigma1_mul_inv hra_n hpos
  obtain ⟨hV11, hV12, _⟩ := (isDualUnitary_extendDualCols_iff hra_m V1 V2).mp hV
  have hV21 : V2ᴴ * V1 = 0 := by simpa using congrArg conjTranspose hV12
  have hGram_U2 : (Aᴴ * A) * U2 = 0 := Matrix.ext fun i j ↦ by
    have hGram_U : (Aᴴ * A) * U_B = U_B * diagonal (ofReal ∘ σ_B) := by
      rw [hB, Matrix.mul_assoc, hU_B, Matrix.mul_one]
    have hij := congr_fun₂ hGram_U i ⟨r_a + j, by omega⟩
    rw [mul_diagonal, Function.comp_apply, hzero j, map_zero, mul_zero] at hij
    simpa [U2, alg2U2_def, Matrix.mul_apply] using hij
  have hAU1 : A * U1 = V1 * S1 := by
    rw [show V1 = A * U1 * S1_inv from alg2V1_eq_mul hra_n A U_B σ_B, Matrix.mul_assoc,
      hInv_mul, Matrix.mul_one]
  have hblk11 : V1ᴴ * A * U1 = S1 := by
    rw [Matrix.mul_assoc, hAU1, ← Matrix.mul_assoc, hV11, Matrix.one_mul]
  have hblk12 : V1ᴴ * A * (U2 * W₂.map inl) = (0 : Matrix _ _ ℂ[ε]) := by
    rw [show V1 = A * U1 * S1_inv from alg2V1_eq_mul hra_n A U_B σ_B,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_alg2Sigma1Inv hra_n hpos]
    calc S1_inv * (U1ᴴ * Aᴴ) * A * (U2 * W₂.map inl)
        = S1_inv * U1ᴴ * ((Aᴴ * A) * U2) * W₂.map inl := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hGram_U2, Matrix.mul_zero, Matrix.zero_mul]
  have hblk21 : (V2 * W₁.map inl)ᴴ * A * U1 = (0 : Matrix _ _ ℂ[ε]) := by
    rw [conjTranspose_mul, conjTranspose_map_inl, Matrix.mul_assoc, Matrix.mul_assoc, hAU1,
      ← Matrix.mul_assoc V2ᴴ V1, hV21, Matrix.zero_mul, Matrix.mul_zero]
  have hAU2_fst : (A * U2).map fst = 0 := conjTranspose_mul_self_eq_zero.mp <| by
    have h0 : ((A * U2)ᴴ * (A * U2)).map fst = 0 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A U2, hGram_U2,
        Matrix.mul_zero]; rfl
    simpa [map_fst_mul, map_fst_conjTranspose] using h0
  have hblk22 : V2ᴴ * A * U2 = (alg2G hra_n A U_B V2).map inr := ext_dual_matrix
    (by rw [Matrix.mul_assoc, map_fst_mul, hAU2_fst, Matrix.mul_zero]; ext a b; simp)
    (by
      rw [Matrix.mul_assoc, map_snd_mul, map_fst_conjTranspose, hAU2_fst, Matrix.mul_zero,
        add_zero, map_snd_mul, Matrix.mul_add, alg2G_def]
      simp only [Matrix.mul_assoc]; ext a b; simp [U2])
  have hprod22 : (V2 * W₁.map inl)ᴴ * A * (U2 * W₂.map inl) =
      (rectDiagonal (m - r_a) (n - r_a) fun i ↦ (σ_G i : ℂ)).map inr := by
    calc (V2 * W₁.map inl)ᴴ * A * (U2 * W₂.map inl)
        = W₁ᴴ.map inl * (V2ᴴ * A * U2) * W₂.map inl := by
            rw [conjTranspose_mul, conjTranspose_map_inl]; simp only [Matrix.mul_assoc]
      _ = (W₁ᴴ * alg2G hra_n A U_B V2 * W₂).map inr := by
            rw [hblk22, map_inl_mul_map_inr, map_inr_mul_map_inl]
      _ = _ := by rw [hG_svd]
  obtain ⟨he11, he12, he21, he22⟩ := conjTranspose_extendDualCols_mul_extendDualCols
    hra_m hra_n V1 (V2 * W₁.map inl) A U1 (U2 * W₂.map inl)
  rw [alg2V_def, alg2U_def, alg2Sigma_def]; refine Matrix.ext fun i j ↦ ?_
  by_cases hi : (i : ℕ) < r_a <;> by_cases hj : (j : ℕ) < r_a
  · rw [he11 i j hi hj, hblk11, show S1 = alg2Sigma1 hra_n σ_B from rfl,
      alg2Sigma1_eq_diagonal_dualSqrt hra_n hpos]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hmin : (i : ℕ) < min m n := lt_of_lt_of_le hi (le_min hra_m hra_n)
      rw [show (⟨i, hi⟩ : Fin r_a) = ⟨j, hj⟩ from Fin.ext hij, diagonal_apply_eq,
        rectDiagonal_apply_same m n _ i j hij hmin, Function.comp_apply,
        alg2SingularValues_apply, dite_eq_left hi]
      exact congrArg ofReal (congrArg dualSqrt (congrArg σ_B (Fin.ext hij.symm)))
    · rw [diagonal_apply_ne _ (fun h ↦ hij (congrArg Fin.val h)), rectDiagonal_apply_ne m n _ hij]
  · rw [he12 i j hi (not_lt.mp hj), hblk12, Matrix.zero_apply,
      rectDiagonal_apply_ne m n _ (by omega)]
  · rw [he21 i j (not_lt.mp hi) hj, hblk21, Matrix.zero_apply,
      rectDiagonal_apply_ne m n _ (by omega)]
  · rw [he22 i j (not_lt.mp hi) (not_lt.mp hj), hprod22, map_apply]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · by_cases hmin : (i : ℕ) < min m n
      · have hsub_min : (i : ℕ) - r_a < min (m - r_a) (n - r_a) := by
          have := (Nat.lt_min.mp hmin).1; have := (Nat.lt_min.mp hmin).2
          exact lt_min (by omega) (by omega)
        rw [rectDiagonal_apply_same (m - r_a) (n - r_a) _ ⟨(i : ℕ) - r_a, by omega⟩
            ⟨(j : ℕ) - r_a, by omega⟩ (by dsimp; omega) hsub_min,
          rectDiagonal_apply_same m n _ i j hij hmin, Function.comp_apply,
          alg2SingularValues_apply, dite_eq_right hi, ofReal_inr]
      · have hge : min (m - r_a) (n - r_a) ≤ (i : ℕ) - r_a := by
          by_contra hlt
          have := (Nat.lt_min.mp (Nat.lt_of_not_ge hlt)).1
          have := (Nat.lt_min.mp (Nat.lt_of_not_ge hlt)).2
          exact hmin (lt_min (by omega) (by omega))
        rw [rectDiagonal_apply_of_ge (m - r_a) (n - r_a) _ hge,
          rectDiagonal_apply_of_ge m n _ (Nat.le_of_not_lt hmin), inr_zero]
    · rw [rectDiagonal_apply_ne (m - r_a) (n - r_a) _ (by dsimp; omega),
        rectDiagonal_apply_ne m n _ hij, inr_zero]

/-- SVD factorization correctness: `A = alg2V * alg2Sigma * alg2Uᴴ`. -/
theorem alg2_svd_eq (hra_m : r_a ≤ m) (hra_n : r_a ≤ n) (hU_B : IsDualUnitary U_B)
    (hB : Aᴴ * A = U_B * diagonal (ofReal ∘ σ_B) * U_Bᴴ)
    (hpos : ∀ i : Fin r_a, 0 < (σ_B (Fin.castLE hra_n i)).fst)
    (hzero : ∀ j : Fin (n - r_a), σ_B ⟨r_a + j, by omega⟩ = 0)
    (hV : IsDualUnitary (extendDualCols hra_m (alg2V1 hra_n A U_B σ_B) V2))
    (hW₁ : W₁ᴴ * W₁ = 1) (hW₂ : W₂ᴴ * W₂ = 1)
    (hG_svd : W₁ᴴ * alg2G hra_n A U_B V2 * W₂ =
      rectDiagonal (m - r_a) (n - r_a) fun i ↦ (σ_G i : ℂ)) :
    A = alg2V hra_m hra_n A U_B σ_B V2 W₁ * alg2Sigma hra_m hra_n σ_B σ_G *
      (alg2U hra_n U_B W₂)ᴴ := by
  have hrect := alg2_svd_rectDiagonal hra_m hra_n hU_B hB hpos hzero hV hG_svd
  have hVU := isDualUnitary_alg2V hra_m hra_n hV hW₁
  have hUU := isDualUnitary_alg2U hra_n hU_B hW₂
  rw [← hrect]; simp only [Matrix.mul_assoc]
  rw [hUU.mul_conjTranspose_self, Matrix.mul_one, ← Matrix.mul_assoc,
    hVU.mul_conjTranspose_self, Matrix.one_mul]

/-- Singular-value identification: `alg2SingularValues hra_m hra_n σ_B σ_G = dualSingularValues A`.
-/
theorem alg2_singularValues_eq (hra_m : r_a ≤ m) (hra_n : r_a ≤ n) (hU_B : IsDualUnitary U_B)
    (hB : Aᴴ * A = U_B * diagonal (ofReal ∘ σ_B) * U_Bᴴ) (hσ_anti : Antitone σ_B)
    (hpos : ∀ i : Fin r_a, 0 < (σ_B (Fin.castLE hra_n i)).fst)
    (hzero : ∀ j : Fin (n - r_a), σ_B ⟨r_a + j, by omega⟩ = 0)
    (hV : IsDualUnitary (extendDualCols hra_m (alg2V1 hra_n A U_B σ_B) V2))
    (hW₁ : W₁ᴴ * W₁ = 1) (hW₂ : W₂ᴴ * W₂ = 1) (hσG_anti : Antitone σ_G) (hσG_nn : ∀ i, 0 ≤ σ_G i)
    (hG_svd : W₁ᴴ * alg2G hra_n A U_B V2 * W₂ =
      rectDiagonal (m - r_a) (n - r_a) fun i ↦ (σ_G i : ℂ)) :
    alg2SingularValues hra_m hra_n σ_B σ_G = dualSingularValues A := by
  have hrect := alg2_svd_rectDiagonal hra_m hra_n hU_B hB hpos hzero hV hG_svd
  have hnn : ∀ i, 0 ≤ alg2SingularValues hra_m hra_n σ_B σ_G i := fun i ↦ by
    rw [alg2SingularValues_apply]; split_ifs
    · exact dualSqrt_nonneg _
    · rw [le_iff]; exact Or.inr ⟨rfl, hσG_nn _⟩
  have hanti : Antitone (alg2SingularValues hra_m hra_n σ_B σ_G) := fun i₁ i₂ hij ↦ by
    rw [alg2SingularValues_apply, alg2SingularValues_apply]
    by_cases h₁ : (i₁ : ℕ) < r_a <;> by_cases h₂ : (i₂ : ℕ) < r_a
    · rw [dite_eq_left h₁, dite_eq_left h₂]
      exact dualSqrt_mono_of_fst_pos_or_zero (Or.inr (hpos ⟨i₂, h₂⟩)) (Or.inr (hpos ⟨i₁, h₁⟩))
        (hσ_anti hij)
    · rw [dite_eq_left h₁, dite_eq_right h₂, le_iff]
      exact Or.inl (by rw [fst_inr, fst_dualSqrt]; exact Real.sqrt_pos.mpr (hpos ⟨i₁, h₁⟩))
    · exact absurd (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hij) h₂) h₁
    · rw [dite_eq_right h₁, dite_eq_right h₂, inr_le_inr_iff]
      exact hσG_anti (Fin.le_iff_val_le_val.mp (Nat.sub_le_sub_right hij r_a))
  exact dualSingularValues_eq_of_unitary_rectDiagonal
    (isDualUnitary_alg2V hra_m hra_n hV hW₁) (isDualUnitary_alg2U hra_n hU_B hW₂) hanti hnn hrect

/-- Eckart–Young optimality of the `k`-truncated SVD built from `alg2V`, `alg2Sigma`, `alg2U`. -/
theorem alg2_truncated_svd_optimal {k : ℕ} (hk_m : k ≤ m) (hk_n : k ≤ n) (hra_m : r_a ≤ m)
    (hra_n : r_a ≤ n) {B : Matrix (Fin m) (Fin n) ℂ[ε]} (hU_B : IsDualUnitary U_B)
    (hB : Aᴴ * A = U_B * diagonal (ofReal ∘ σ_B) * U_Bᴴ) (hσ_anti : Antitone σ_B)
    (hpos : ∀ i : Fin r_a, 0 < (σ_B (Fin.castLE hra_n i)).fst)
    (hzero : ∀ j : Fin (n - r_a), σ_B ⟨r_a + j, by omega⟩ = 0)
    (hV : IsDualUnitary (extendDualCols hra_m (alg2V1 hra_n A U_B σ_B) V2))
    (hW₁ : W₁ᴴ * W₁ = 1) (hW₂ : W₂ᴴ * W₂ = 1) (hσG_anti : Antitone σ_G) (hσG_nn : ∀ i, 0 ≤ σ_G i)
    (hG_svd : W₁ᴴ * alg2G hra_n A U_B V2 * W₂ =
      rectDiagonal (m - r_a) (n - r_a) fun i ↦ (σ_G i : ℂ)) (hB_rank : dualRank B ≤ k) :
    let A_k := dualSvdTruncSub hk_m hk_n (alg2V hra_m hra_n A U_B σ_B V2 W₁)
      (alg2Sigma hra_m hra_n σ_B σ_G) (alg2U hra_n U_B W₂)
    dualRank A_k ≤ k ∧ dualFrobNorm (A - A_k) ≤ dualFrobNorm (A - B) := by
  have hsv := alg2_singularValues_eq hra_m hra_n hU_B hB hσ_anti hpos hzero hV hW₁ hW₂
    hσG_anti hσG_nn hG_svd
  have hA := alg2_svd_eq hra_m hra_n hU_B hB hpos hzero hV hW₁ hW₂ hG_svd
  have hVU := isDualUnitary_alg2V hra_m hra_n hV hW₁
  have hUU := isDualUnitary_alg2U hra_n hU_B hW₂
  have hSig : alg2Sigma hra_m hra_n σ_B σ_G =
      rectDiagonal m n (ofReal ∘ dualSingularValues A) := by rw [alg2Sigma_def, hsv]
  rw [hSig] at hA ⊢
  exact ⟨dualRank_dualSvdTruncSub_le A hk_m hk_n hVU hUU,
    dualFrobNorm_sub_dualSvdTruncSub_le_of_dualRank_le hk_m hk_n hVU hUU hA hB_rank⟩

end Alg2Theorems

/-- Existence of a complete SVD algorithm execution for every dual complex matrix `A`. -/
theorem exists_alg2_execution (A : Matrix (Fin m) (Fin n) ℂ[ε]) :
    let r_a := dualARank A
    let hra_m : r_a ≤ m := (dualARank_le_min A).trans (min_le_left m n)
    let hra_n : r_a ≤ n := (dualARank_le_min A).trans (min_le_right m n)
    ∃ (U_B : Matrix (Fin n) (Fin n) ℂ[ε]) (σ_B : Fin n → ℝ[ε])
      (V2 : Matrix (Fin m) (Fin (m - r_a)) ℂ[ε]) (W₁ : Matrix (Fin (m - r_a)) (Fin (m - r_a)) ℂ)
      (W₂ : Matrix (Fin (n - r_a)) (Fin (n - r_a)) ℂ) (σ_G : Fin (min (m - r_a) (n - r_a)) → ℝ),
      IsDualUnitary U_B ∧ Aᴴ * A = U_B * diagonal (ofReal ∘ σ_B) * U_Bᴴ ∧
      Antitone σ_B ∧ (∀ j, 0 ≤ σ_B j) ∧
      (∀ i : Fin r_a, 0 < (σ_B (Fin.castLE hra_n i)).fst) ∧
      (∀ j : Fin (n - r_a), σ_B ⟨r_a + j, by omega⟩ = 0) ∧
      IsDualUnitary (extendDualCols hra_m (alg2V1 hra_n A U_B σ_B) V2) ∧
      W₁ᴴ * W₁ = 1 ∧ W₂ᴴ * W₂ = 1 ∧ Antitone σ_G ∧ (∀ i, 0 ≤ σ_G i) ∧
      W₁ᴴ * alg2G hra_n A U_B V2 * W₂ =
        rectDiagonal (m - r_a) (n - r_a) (fun i ↦ (σ_G i : ℂ)) ∧
      A = alg2V hra_m hra_n A U_B σ_B V2 W₁ * alg2Sigma hra_m hra_n σ_B σ_G *
        (alg2U hra_n U_B W₂)ᴴ ∧
      alg2SingularValues hra_m hra_n σ_B σ_G = dualSingularValues A := by
  intro r_a hra_m hra_n
  obtain ⟨r, k, lam, d, e, S, V, _, _, _, _, _, _, _, _, _, _, hU_B, hσ_anti, hσ_nn, hσ_eq,
    hB⟩ := exists_alg1_decomposition A
  set U_B := alg1Unitary e lam S (Sᴴ * (Aᴴ * A).map snd * S) V
  set σ_B := alg1Eigenvalues e lam d
  have hpos : ∀ i : Fin r_a, 0 < (σ_B (Fin.castLE hra_n i)).fst := fun i ↦ by
    have hi_min : (i : ℕ) < min m n := lt_of_lt_of_le i.2 (dualARank_le_min A)
    rw [hσ_eq, dualEigenvalues_conjTranspose_mul_self_eq_dualSingularValues_sq,
      dite_eq_left (by simpa using hi_min), fst_pow]
    exact sq_pos_of_pos ((lt_dualARank_iff_fst_pos A ⟨i, hi_min⟩).mp i.2)
  have hzero : ∀ j : Fin (n - r_a), σ_B ⟨r_a + j, by omega⟩ = 0 := fun j ↦ by
    rw [hσ_eq, dualEigenvalues_conjTranspose_mul_self_eq_dualSingularValues_sq]
    split_ifs with hlt
    · have hfst0 := (fst_dualSingularValues_eq_zero_iff_dualARank_le A ⟨r_a + j, hlt⟩).mpr
        (by simp [r_a])
      ext <;> simp [sq, hfst0]
    · rfl
  obtain ⟨V2, hV⟩ :=
    (isPartiallyDualUnitary_alg2V1 hra_n hU_B hB hpos).exists_extendDualCols_isDualUnitary hra_m
  set G := alg2G hra_n A U_B V2
  obtain ⟨W₁, W₂, hW₁_mem, hW₂_mem, hG⟩ := exists_ordered_svd_rclike G
  have hW₁ : W₁ᴴ * W₁ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW₁_mem
  have hW₂ : W₂ᴴ * W₂ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW₂_mem
  set σ_G : Fin (min (m - r_a) (n - r_a)) → ℝ := fun i ↦ (toEuclideanLin G).singularValues i
  have hG_svd : W₁ᴴ * G * W₂ = rectDiagonal (m - r_a) (n - r_a) (fun i ↦ (σ_G i : ℂ)) := by
    calc W₁ᴴ * G * W₂
        = (W₁ᴴ * W₁) * rectDiagonal (m - r_a) (n - r_a) (fun i ↦ (σ_G i : ℂ)) * (W₂ᴴ * W₂) := by
            conv_lhs => rw [hG]
            simp only [Matrix.mul_assoc]; rfl
      _ = _ := by rw [hW₁, hW₂, Matrix.one_mul, Matrix.mul_one]
  have hσG_anti : Antitone σ_G := fun _ _ hij ↦ (toEuclideanLin G).singularValues_antitone hij
  have hσG_nn : ∀ i, 0 ≤ σ_G i := fun i ↦ (toEuclideanLin G).singularValues_nonneg i
  exact ⟨U_B, σ_B, V2, W₁, W₂, σ_G, hU_B, hB, hσ_anti, hσ_nn, hpos, hzero, hV, hW₁, hW₂,
    hσG_anti, hσG_nn, hG_svd, alg2_svd_eq hra_m hra_n hU_B hB hpos hzero hV hW₁ hW₂ hG_svd,
    alg2_singularValues_eq hra_m hra_n hU_B hB hσ_anti hpos hzero hV hW₁ hW₂ hσG_anti hσG_nn
      hG_svd⟩

end Algorithm2

/-! ### 2. Section 8.2, Example 8.4: Exact Frobenius-norm and relative-error identities -/

section Example84RelativeError

variable {m n k : ℕ} {A B : Matrix (Fin m) (Fin n) ℂ[ε]} {V : Matrix (Fin m) (Fin m) ℂ[ε]}
  {U : Matrix (Fin n) (Fin n) ℂ[ε]}

private lemma dualFrobNorm_fst_pos_of_map_fst_ne_zero (hA : A.map fst ≠ 0) :
    0 < (dualFrobNorm A).fst := by
  rw [fst_dualFrobNorm, Real.sqrt_pos]
  have ⟨i, j, hij⟩ : ∃ i j, (A i j).fst ≠ 0 := by
    by_contra hall; push Not at hall; exact hA (Matrix.ext fun i j ↦ hall i j)
  exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨j, Finset.mem_univ j, sq_pos_of_pos (norm_pos_iff.mpr hij)⟩⟩

private lemma dualFrobNorm_sub_comm : dualFrobNorm (B - A) = dualFrobNorm (A - B) := by
  rw [show B - A = -(A - B) by abel, dualFrobNorm_neg]

/-- Total Frobenius-norm formula: whenever `A.map fst ≠ 0`,
`dualFrobNorm A = dualSqrt (∑ i, dualAbs (ofReal (dualSingularValues A i)) ^ 2)`. -/
theorem dualFrobNorm_eq_dualSqrt_sum_sq_of_map_fst_ne_zero (hA : A.map fst ≠ 0) :
    dualFrobNorm A =
      dualSqrt (∑ i : Fin (min m n), dualAbs (ofReal (dualSingularValues A i)) ^ 2) := by
  rw [dualFrobNorm_eq_dualVecNorm_dualSingularValues, dualVecNorm_def]
  have har_pos : 0 < dualARank A :=
    Nat.pos_of_ne_zero (mt (dualARank_eq_zero_iff_map_fst_eq_zero A).mp hA)
  have hne : (fun i : Fin (min m n) ↦ ((ofReal ∘ dualSingularValues A) i).fst) ≠ 0 := fun h0 ↦ by
    have hpos := (lt_dualARank_iff_fst_pos A ⟨0, lt_of_lt_of_le har_pos (dualARank_le_min A)⟩).mp
      har_pos
    have hval := congrFun h0 ⟨0, lt_of_lt_of_le har_pos (dualARank_le_min A)⟩
    simp only [Function.comp_apply, fst_ofReal, Pi.zero_apply, Complex.ofReal_eq_zero] at hval
    exact hpos.ne' hval
  exact ite_eq_left_iff.mpr fun h ↦ absurd hne h

/-- Residual Frobenius-norm identity (`dualVecNorm` form): `dualFrobNorm (A_k - A)` equals the dual
`2`-norm of the trailing singular values (`i ≥ k`). -/
theorem dualFrobNorm_trunc_sub_eq_dualVecNorm (hk_m : k ≤ m) (hk_n : k ≤ n) (hV : IsDualUnitary V)
    (hU : IsDualUnitary U) (hA : A = V * rectDiagonal m n (ofReal ∘ dualSingularValues A) * Uᴴ) :
    dualFrobNorm (dualSvdTruncSub hk_m hk_n V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U - A) =
      dualVecNorm (fun i : Fin (min m n) ↦
        if (i : ℕ) < k then 0 else ofReal (dualSingularValues A i)) := by
  rw [dualFrobNorm_sub_comm]; exact dualFrobNorm_sub_dualSvdTruncSub hk_m hk_n hV hU hA

/-- Residual Frobenius-norm `dualSqrt` sum-of-squares formula when `k < dualARank A`. -/
theorem dualFrobNorm_trunc_sub_eq_dualSqrt_sum_sq_of_lt_dualARank (hk_ar : k < dualARank A)
    (hV : IsDualUnitary V) (hU : IsDualUnitary U)
    (hA : A = V * rectDiagonal m n (ofReal ∘ dualSingularValues A) * Uᴴ) :
    dualFrobNorm (dualSvdTruncSub (hk_ar.le.trans ((dualARank_le_min A).trans (min_le_left m n)))
        (hk_ar.le.trans ((dualARank_le_min A).trans (min_le_right m n))) V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U - A) =
      dualSqrt (∑ i ∈ Finset.univ.filter (fun i : Fin (min m n) ↦ k ≤ (i : ℕ)),
        dualAbs (ofReal (dualSingularValues A i)) ^ 2) := by
  rw [dualFrobNorm_trunc_sub_eq_dualVecNorm _ _ hV hU hA, dualVecNorm_def]
  have hk_min : k < min m n := lt_of_lt_of_le hk_ar (dualARank_le_min A)
  have hne : (fun i : Fin (min m n) ↦
      (if (i : ℕ) < k then (0 : ℂ[ε]) else ofReal (dualSingularValues A i)).fst) ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 ⟨k, hk_min⟩
    simp only [lt_irrefl, ↓reduceIte, fst_ofReal, Pi.zero_apply, Complex.ofReal_eq_zero] at hval
    exact ((lt_dualARank_iff_fst_pos A ⟨k, hk_min⟩).mp hk_ar).ne' hval
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]; congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (min m n) ↦ k ≤ (i : ℕ))]
  have hhead : ∑ i ∈ Finset.univ.filter (fun i : Fin (min m n) ↦ ¬k ≤ (i : ℕ)),
      dualAbs (if (i : ℕ) < k then 0 else ofReal (dualSingularValues A i)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (not_le.mp (Finset.mem_filter.mp hi).2) h),
        dualAbs_zero, zero_pow two_ne_zero]
  rw [hhead, add_zero]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (Finset.mem_filter.mp hi).2))]

/-- Nonnegativity of the relative Frobenius error when `A.map fst ≠ 0`. -/
theorem dualTruncRelErr_nonneg (hA_fst : A.map fst ≠ 0) (hk_m : k ≤ m) (hk_n : k ≤ n) :
    0 ≤ dualFrobNorm (dualSvdTruncSub hk_m hk_n V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U - A) * (dualFrobNorm A)⁻¹ :=
  dualMul_nonneg (dualFrobNorm_nonneg _)
    (inv_pos_of_fst_pos (dualFrobNorm_fst_pos_of_map_fst_ne_zero hA_fst)).le

/-- Upper bound `≤ 1` on the relative Frobenius error when `A.map fst ≠ 0`. -/
theorem dualTruncRelErr_le_one (hA_fst : A.map fst ≠ 0) (hk_m : k ≤ m) (hk_n : k ≤ n)
    (hV : IsDualUnitary V) (hU : IsDualUnitary U)
    (hA : A = V * rectDiagonal m n (ofReal ∘ dualSingularValues A) * Uᴴ) :
    dualFrobNorm (dualSvdTruncSub hk_m hk_n V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U - A) * (dualFrobNorm A)⁻¹ ≤ 1 := by
  have hpos := dualFrobNorm_fst_pos_of_map_fst_ne_zero hA_fst
  have hle : dualFrobNorm (dualSvdTruncSub hk_m hk_n V
      (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U - A) ≤ dualFrobNorm A := by
    rw [dualFrobNorm_sub_comm]
    simpa only [sub_zero] using dualFrobNorm_sub_dualSvdTruncSub_le_of_dualRank_le hk_m hk_n
      hV hU hA (B := 0) (by rw [dualRank_zero]; exact Nat.zero_le k)
  calc dualFrobNorm (dualSvdTruncSub hk_m hk_n V _ U - A) * (dualFrobNorm A)⁻¹
      ≤ dualFrobNorm A * (dualFrobNorm A)⁻¹ :=
        dualMul_le_mul_of_nonneg_right hle (inv_pos_of_fst_pos hpos).le
    _ = 1 := TrivSqZeroExt.mul_inv_cancel hpos.ne'

/-- Zero characterization of the relative Frobenius error: `relErr = 0 ↔ dualRank A ≤ k`. -/
theorem dualTruncRelErr_eq_zero_iff (hA_fst : A.map fst ≠ 0) (hk_m : k ≤ m) (hk_n : k ≤ n)
    (hV : IsDualUnitary V) (hU : IsDualUnitary U)
    (hA : A = V * rectDiagonal m n (ofReal ∘ dualSingularValues A) * Uᴴ) :
    dualFrobNorm (dualSvdTruncSub hk_m hk_n V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U - A) * (dualFrobNorm A)⁻¹ = 0 ↔
      dualRank A ≤ k := by
  have hpos := dualFrobNorm_fst_pos_of_map_fst_ne_zero hA_fst
  have hmul0 : dualFrobNorm (dualSvdTruncSub hk_m hk_n V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U - A) * (dualFrobNorm A)⁻¹ = 0 ↔
      dualFrobNorm (dualSvdTruncSub hk_m hk_n V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U - A) = 0 :=
    ⟨fun h ↦ by
      have h' := congrArg (· * dualFrobNorm A) h
      rwa [mul_assoc, TrivSqZeroExt.inv_mul_cancel hpos.ne', mul_one, zero_mul] at h',
      fun h ↦ by rw [h, zero_mul]⟩
  rw [hmul0, dualFrobNorm_trunc_sub_eq_dualVecNorm hk_m hk_n hV hU hA, dualVecNorm_eq_zero_iff,
    funext_iff]
  constructor
  · intro h0; by_contra hlt; push Not at hlt
    have hk_min : k < min m n := lt_of_lt_of_le hlt (dualRank_le_min A)
    have hval := h0 ⟨k, hk_min⟩
    simp only [lt_irrefl, ↓reduceIte, Pi.zero_apply] at hval
    exact ((lt_dualRank_iff_ne_zero A ⟨k, hk_min⟩).mp hlt) (ofReal_injective (by simpa using hval))
  · intro hle i; simp only [Pi.zero_apply]
    split_ifs with hi
    · rfl
    · rw [(dualSingularValues_eq_zero_iff_dualRank_le A i).mpr (hle.trans (not_lt.mp hi)), map_zero]

/-- Monotonicity of the relative Frobenius error in the truncation rank `k`. -/
theorem dualTruncRelErr_antitone (hA_fst : A.map fst ≠ 0) {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂)
    (hk₁_m : k₁ ≤ m) (hk₁_n : k₁ ≤ n) (hk₂_m : k₂ ≤ m) (hk₂_n : k₂ ≤ n)
    (hV : IsDualUnitary V) (hU : IsDualUnitary U)
    (hA : A = V * rectDiagonal m n (ofReal ∘ dualSingularValues A) * Uᴴ) :
    dualFrobNorm (dualSvdTruncSub hk₂_m hk₂_n V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U - A) * (dualFrobNorm A)⁻¹ ≤
      dualFrobNorm (dualSvdTruncSub hk₁_m hk₁_n V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U - A) * (dualFrobNorm A)⁻¹ := by
  refine dualMul_le_mul_of_nonneg_right ?_
    (inv_pos_of_fst_pos (dualFrobNorm_fst_pos_of_map_fst_ne_zero hA_fst)).le
  rw [dualFrobNorm_sub_comm, dualFrobNorm_sub_comm (A := A)]
  exact dualFrobNorm_sub_dualSvdTruncSub_le_of_dualRank_le hk₂_m hk₂_n hV hU hA
    ((dualRank_dualSvdTruncSub_le A hk₁_m hk₁_n hV hU).trans hk₁₂)

/-- Eckart–Young optimality of the relative Frobenius error over all `B` with `dualRank B ≤ k`. -/
theorem dualTruncRelErr_le_of_dualRank_le (hA_fst : A.map fst ≠ 0) (hk_m : k ≤ m) (hk_n : k ≤ n)
    (hV : IsDualUnitary V) (hU : IsDualUnitary U)
    (hA : A = V * rectDiagonal m n (ofReal ∘ dualSingularValues A) * Uᴴ)
    (hB : dualRank B ≤ k) :
    dualFrobNorm (dualSvdTruncSub hk_m hk_n V
        (rectDiagonal m n (ofReal ∘ dualSingularValues A)) U - A) * (dualFrobNorm A)⁻¹ ≤
      dualFrobNorm (B - A) * (dualFrobNorm A)⁻¹ := by
  refine dualMul_le_mul_of_nonneg_right ?_
    (inv_pos_of_fst_pos (dualFrobNorm_fst_pos_of_map_fst_ne_zero hA_fst)).le
  rw [dualFrobNorm_sub_comm, dualFrobNorm_sub_comm (A := A)]
  exact dualFrobNorm_sub_dualSvdTruncSub_le_of_dualRank_le hk_m hk_n hV hU hA hB

end Example84RelativeError

/-! ### 3. Concrete non-diagonal benchmark witness -/

section BenchmarkWitness

/-- Concrete non-diagonal `Fin 3 × Fin 3` dual complex matrix `A` with singular values
`![⟨4, 2⟩, ⟨3, 0⟩, ⟨0, 5⟩]` (`dualARank A = 2 < dualRank A = 3`), exercising the spectral
decomposition algorithm, the SVD algorithm (with nontrivial permutation `S`, perturbation `P_I`,
and infinitesimal block `G = !![5]`), and exact relative Frobenius error
`dualFrobNorm (A₁ - A) * (dualFrobNorm A)⁻¹ = ⟨3 / 5, -24 / 125⟩`. -/
theorem exists_fin_three_sec8_benchmark_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ[ε]) (S : Matrix (Fin 3) (Fin 3) ℂ)
      (V2 : Matrix (Fin 3) (Fin 1) ℂ[ε]),
      let lam : Fin 3 → ℝ := ![16, 9, 0]
      let d : (i : Fin 3) → Fin 1 → ℝ := fun i _ ↦ (![16, 0, 0] : Fin 3 → ℝ) i
      let e : (Σ _ : Fin 3, Fin 1) ≃ Fin 3 :=
        { toFun := fun p ↦ p.1, invFun := fun i ↦ ⟨i, 0⟩,
          left_inv := fun ⟨_, j⟩ ↦ by fin_cases j; rfl, right_inv := fun _ ↦ rfl }
      let M := Sᴴ * (Aᴴ * A).map snd * S
      let U_B := alg1Unitary e lam S M (fun _ ↦ 1)
      let σ_B := alg1Eigenvalues e lam d
      let σ_G : Fin (min (3 - 2) (3 - 2)) → ℝ := ![5]
      let V_out := alg2V (by decide : 2 ≤ 3) (by decide : 2 ≤ 3) A U_B σ_B V2 1
      let U_out := alg2U (by decide : 2 ≤ 3) U_B 1
      let Sig_out := alg2Sigma (by decide : 2 ≤ 3) (by decide : 2 ≤ 3) σ_B σ_G
      let A₁ := dualSvdTruncSub (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) V_out Sig_out U_out
      (A 0 1).fst ≠ 0 ∧ (A 0 0).snd ≠ 0 ∧
      IsDualUnitary U_B ∧ Aᴴ * A = U_B * diagonal (ofReal ∘ σ_B) * U_Bᴴ ∧
      IsDualUnitary V_out ∧ IsDualUnitary U_out ∧ A = V_out * Sig_out * U_outᴴ ∧
      dualSingularValues A = ![⟨4, 2⟩, ⟨3, 0⟩, ⟨0, 5⟩] ∧
      dualFrobNorm A = ⟨5, 8 / 5⟩ ∧
      dualFrobNorm (A₁ - A) * (dualFrobNorm A)⁻¹ = ⟨3 / 5, -24 / 125⟩ := by
  let S : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
  let K : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]
  let U₀ : Matrix (Fin 3) (Fin 3) ℂ[ε] := S.map inl + (S * Kᴴ).map inr
  let σ : Fin 3 → ℝ[ε] := ![inl 4 + inr 2, inl 3, inr 5]
  let D : Matrix (Fin 3) (Fin 3) ℂ[ε] := rectDiagonal 3 3 (ofReal ∘ σ)
  let A : Matrix (Fin 3) (Fin 3) ℂ[ε] := D * U₀ᴴ
  let V2 : Matrix (Fin 3) (Fin 1) ℂ[ε] := Matrix.of ![![0], ![0], ![1]]
  let E1 : Matrix (Fin 3) (Fin 2) ℂ[ε] := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let E2 : Matrix (Fin 3) (Fin 1) ℂ[ε] := Matrix.of ![![0], ![0], ![1]]
  refine ⟨A, S, V2, ?_⟩
  intro lam d e M U_B σ_B σ_G V_out U_out Sig_out A₁
  have hS : Sᴴ * S = 1 := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply]
  have hK_skew : Kᴴ = -K := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [K, conjTranspose_apply]
  have hU₀ : IsDualUnitary U₀ := isDualUnitary_of_fst_and_snd
    (by simpa [U₀, map_fst_inl_add_inr] using hS)
    (by
      rw [map_fst_inl_add_inr, map_snd_inl_add_inr, conjTranspose_mul, conjTranspose_conjTranspose]
      calc Sᴴ * (S * Kᴴ) + K * Sᴴ * S = (Sᴴ * S) * Kᴴ + K * (Sᴴ * S) := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hS, Matrix.one_mul, Matrix.mul_one, hK_skew, neg_add_cancel])
  have hB_eq : Aᴴ * A = U₀ * diagonal (ofReal ∘ σ_B) * U₀ᴴ := by
    have hD2 : Dᴴ * D = diagonal (ofReal ∘ σ_B) := by
      rw [conjTranspose_rectDiagonal_mul_rectDiagonal]
      refine congrArg diagonal (funext fun i ↦ ?_)
      fin_cases i <;> (ext <;> simp [σ, σ_B, e, lam, d, alg1Eigenvalues_apply] <;> norm_num)
    calc Aᴴ * A = U₀ * (Dᴴ * D) * U₀ᴴ := by
          simp only [A, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = _ := by rw [hD2]
  have hM_val : M = Matrix.of ![![16, 7, 0], ![7, 0, 0], ![0, 0, 0]] := by
    set X : Matrix (Fin 3) (Fin 3) ℂ :=
      diagonal (fun a : Fin 3 ↦ (d (e.symm a).1 (e.symm a).2 : ℂ)) +
      diagonal (fun a : Fin 3 ↦ (lam (e.symm a).1 : ℂ)) * K +
      Kᴴ * diagonal (fun a : Fin 3 ↦ (lam (e.symm a).1 : ℂ))
    have hB_snd : (Aᴴ * A).map snd = S * X * Sᴴ := by
      have hDf : (diagonal (ofReal ∘ σ_B)).map fst =
          diagonal (fun a : Fin 3 ↦ (lam (e.symm a).1 : ℂ)) := Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [σ_B, alg1Eigenvalues_apply, e, lam]
      have hDs : (diagonal (ofReal ∘ σ_B)).map snd =
          diagonal (fun a : Fin 3 ↦ (d (e.symm a).1 (e.symm a).2 : ℂ)) := Matrix.ext fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [σ_B, alg1Eigenvalues_apply, e, d]
      rw [hB_eq, map_snd_mul, map_fst_mul, map_snd_mul, map_fst_conjTranspose,
        map_snd_conjTranspose, map_fst_inl_add_inr, map_snd_inl_add_inr, hDf, hDs,
        conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [X, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
    have hM1 : M = X := by
      change Sᴴ * (Aᴴ * A).map snd * S = X; rw [hB_snd]
      calc Sᴴ * (S * X * Sᴴ) * S = (Sᴴ * S) * X * (Sᴴ * S) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hS, Matrix.one_mul, Matrix.mul_one]
    rw [hM1]; refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [X, e, lam, d, K, diagonal_mul, mul_diagonal, conjTranspose_apply] <;> norm_num
  have hUB_eq : U_B = U₀ := by
    have hP : alg1SkewPerturb e lam M = K := Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [alg1SkewPerturb_apply, e, lam, hM_val, K] <;> norm_num
    have hbd1 : alg1BlockDiag e (fun _ : Fin 3 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 := by
      rw [alg1BlockDiag_def, show (fun _ : Fin 3 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 1 from rfl,
        blockDiagonal'_one, reindex_one_eq]
    simp only [U_B, alg1Unitary_def, hbd1, Matrix.mul_one, hP, U₀]
  have hU_B : IsDualUnitary U_B := hUB_eq ▸ hU₀
  have hB_UB : Aᴴ * A = U_B * diagonal (ofReal ∘ σ_B) * U_Bᴴ := hUB_eq ▸ hB_eq
  have hσ_anti : Antitone σ_B := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (simp [σ_B, alg1Eigenvalues_apply, e, lam, d, le_iff]; done)
      | (simp [σ_B, alg1Eigenvalues_apply, e, lam, d, le_iff]; norm_num)
  have hpos : ∀ i : Fin 2, 0 < (σ_B (Fin.castLE (by decide) i)).fst := fun i ↦ by
    fin_cases i <;> simp [σ_B, alg1Eigenvalues_apply, e, lam]
  have hzero : ∀ j : Fin (3 - 2), σ_B ⟨2 + j, by omega⟩ = 0 := fun j ↦ by
    fin_cases j; ext <;> simp [σ_B, alg1Eigenvalues_apply, e, lam, d]
  have hs16 : √(16 : ℝ) = 4 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  have hs9 : √(9 : ℝ) = 3 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  have hs25 : √(25 : ℝ) = 5 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  have hds0 : dualSqrt (σ_B 0) = inl 4 + inr 2 := by
    have hp0 : 0 < (σ_B 0).fst := hpos 0
    rw [dualSqrt_of_fst_pos hp0]; ext <;> simp [σ_B, alg1Eigenvalues_apply, e, lam, d, hs16]
    norm_num
  have hds1 : dualSqrt (σ_B 1) = inl 3 := by
    have hp1 : 0 < (σ_B 1).fst := hpos 1
    rw [dualSqrt_of_fst_pos hp1]; ext <;> simp [σ_B, alg1Eigenvalues_apply, e, lam, d, hs9]
  have hV1_eq : alg2V1 (by decide : 2 ≤ 3) A U_B σ_B = E1 := by
    have hU₀_U1 : U₀ᴴ * alg2U1 (by decide : 2 ≤ 3) U₀ = E1 := Matrix.ext fun i j ↦ by
      have h := congr_fun₂ ((isDualUnitary_def U₀).mp hU₀) i (Fin.castLE (by decide) j)
      fin_cases i <;> fin_cases j <;>
        simpa [E1, alg2U1_def, Matrix.mul_apply, Matrix.one_apply] using h
    have hS1_eq : alg2Sigma1 (by decide : 2 ≤ 3) σ_B =
        diagonal ![ofReal (inl 4 + inr 2), ofReal (inl 3)] := by
      rw [alg2Sigma1_eq_diagonal_dualSqrt (by decide) hpos]
      refine congrArg diagonal (funext fun i ↦ ?_)
      fin_cases i
      · exact congrArg ofReal hds0
      · exact congrArg ofReal hds1
    have hD_proj : D * E1 = E1 * alg2Sigma1 (by decide : 2 ≤ 3) σ_B := by
      rw [hS1_eq]; ext i j : 2 <;> fin_cases i <;> fin_cases j <;>
        simp [D, E1, σ, rectDiagonal_def, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    rw [alg2V1_eq_mul, hUB_eq, show A * alg2U1 (by decide : 2 ≤ 3) U₀ =
      D * (U₀ᴴ * alg2U1 (by decide : 2 ≤ 3) U₀) by simp only [A, Matrix.mul_assoc], hU₀_U1,
      hD_proj, Matrix.mul_assoc, (alg2Sigma1_mul_inv (by decide) hpos).1, Matrix.mul_one]
  have hV_unit : IsDualUnitary
      (extendDualCols (by decide : 2 ≤ 3) (alg2V1 (by decide : 2 ≤ 3) A U_B σ_B) V2) := by
    rw [show extendDualCols (by decide : 2 ≤ 3) (alg2V1 (by decide : 2 ≤ 3) A U_B σ_B) V2 = 1 from
      by rw [hV1_eq]; ext i j : 2 <;> fin_cases i <;> fin_cases j <;>
        simp [extendDualCols_def, E1, V2]]
    exact isDualUnitary_one
  have hG_svd : (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ * alg2G (by decide : 2 ≤ 3) A U_B V2 * 1 =
      rectDiagonal (3 - 2) (3 - 2) (fun i ↦ (σ_G i : ℂ)) := by
    have hU₀_U2 : U₀ᴴ * alg2U2 (by decide : 2 ≤ 3) U₀ = E2 := Matrix.ext fun i j ↦ by
      fin_cases j
      have h := congr_fun₂ ((isDualUnitary_def U₀).mp hU₀) i 2
      fin_cases i <;> simpa [E2, alg2U2_def, Matrix.mul_apply, Matrix.one_apply] using h
    have hAU2 : A * alg2U2 (by decide : 2 ≤ 3) U_B = D * E2 := by
      rw [hUB_eq, ← hU₀_U2]; simp only [A, Matrix.mul_assoc]
    have hAU2_fst : (A * alg2U2 (by decide : 2 ≤ 3) U_B).map fst = 0 := by
      rw [hAU2]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, E2, σ, rectDiagonal_def, Matrix.mul_apply, Fin.sum_univ_three]
    have hV2_A_U2 : V2ᴴ * A * alg2U2 (by decide : 2 ≤ 3) U_B =
        (rectDiagonal 1 1 (fun i ↦ (σ_G i : ℂ))).map inr := by
      rw [Matrix.mul_assoc, hAU2]
      ext i j : 2 <;> fin_cases i <;> fin_cases j <;>
        simp [V2, D, E2, σ, σ_G, rectDiagonal_def, Matrix.mul_apply, Fin.sum_univ_three,
          conjTranspose_apply]
    have hsnd := congrArg (Matrix.map · snd) hV2_A_U2
    rw [Matrix.mul_assoc, map_snd_mul, map_fst_conjTranspose, hAU2_fst, Matrix.mul_zero,
      add_zero, map_snd_mul, Matrix.mul_add] at hsnd
    simpa [alg2G_def, Matrix.mul_assoc, conjTranspose_one] using hsnd
  have hV_out : IsDualUnitary V_out := isDualUnitary_alg2V _ _ hV_unit (by simp)
  have hU_out : IsDualUnitary U_out := isDualUnitary_alg2U _ hU_B (by simp)
  have hA_svd : A = V_out * Sig_out * U_outᴴ :=
    alg2_svd_eq _ _ hU_B hB_UB hpos hzero hV_unit (by simp) (by simp) hG_svd
  have hσ_G_anti : Antitone σ_G := fun i j _ ↦ by fin_cases i; fin_cases j; exact le_rfl
  have hσ_G_nn : ∀ i, 0 ≤ σ_G i := fun i ↦ by fin_cases i; norm_num [σ_G]
  have halg_sv : alg2SingularValues (by decide : 2 ≤ 3) (by decide : 2 ≤ 3) σ_B σ_G =
      dualSingularValues A := alg2_singularValues_eq _ _ hU_B hB_UB hσ_anti hpos hzero hV_unit
    (by simp) (by simp) hσ_G_anti hσ_G_nn hG_svd
  have hsv_eq : dualSingularValues A = σ := by
    rw [← halg_sv]; funext i; fin_cases i
    · rw [alg2SingularValues_apply, dite_eq_left (by decide)]; exact hds0
    · rw [alg2SingularValues_apply, dite_eq_left (by decide)]; exact hds1
    · rw [alg2SingularValues_apply, dite_eq_right (by decide)]; ext <;> simp [σ, σ_G]
  have hA01 : (A 0 1).fst ≠ 0 := by
    have : (A 0 1).fst = 4 := by
      simp [A, D, U₀, S, K, σ, rectDiagonal_def, Matrix.mul_apply, Fin.sum_univ_three,
        conjTranspose_apply]
    rw [this]; norm_num
  have hA00 : (A 0 0).snd ≠ 0 := by
    have : (A 0 0).snd = 4 := by
      simp [A, D, U₀, S, K, σ, rectDiagonal_def, Matrix.mul_apply, Fin.sum_univ_three,
        conjTranspose_apply, Matrix.vecMul, dotProduct]
    rw [this]; norm_num
  have habs : ∀ i : Fin 3, dualAbs (ofReal (σ i)) = σ i := fun i ↦
    dualAbs_ofReal_of_nonneg (by fin_cases i <;> simp [σ, le_iff])
  have hfrob_A : dualFrobNorm A = inl 5 + inr (8 / 5) := by
    rw [dualFrobNorm_eq_dualSqrt_sum_sq_of_map_fst_ne_zero
        (fun h0 ↦ hA01 (by simpa using congr_fun₂ h0 0 1)), hsv_eq]
    have hsum : (∑ i : Fin (min 3 3), dualAbs (ofReal (σ i)) ^ 2) = inl 25 + inr 16 := by
      change (∑ i : Fin 3, dualAbs (ofReal (σ i)) ^ 2) = _
      rw [Fin.sum_univ_three, habs, habs, habs]; ext <;> simp [σ, sq] <;> norm_num
    rw [hsum, dualSqrt_of_fst_pos (by simp)]; ext <;> simp [hs25]; norm_num
  have hrel : dualFrobNorm (A₁ - A) * (dualFrobNorm A)⁻¹ = inl (3 / 5) + inr (-24 / 125) := by
    have hSig_eq : Sig_out = rectDiagonal 3 3 (ofReal ∘ dualSingularValues A) := by
      rw [show Sig_out = alg2Sigma _ _ σ_B σ_G from rfl, alg2Sigma_def, halg_sv]
    have h1_lt : 1 < dualARank A := by
      rw [dualARank_def, hsv_eq, show (Finset.univ.filter fun i : Fin (min 3 3) ↦ 0 < (σ i).fst) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} from by ext i; fin_cases i <;> simp [σ]]
      decide
    have hres : dualFrobNorm (A₁ - A) = inl 3 := by
      rw [show A₁ = dualSvdTruncSub (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) V_out
          (rectDiagonal 3 3 (ofReal ∘ dualSingularValues A)) U_out from by rw [← hSig_eq],
        dualFrobNorm_trunc_sub_eq_dualSqrt_sum_sq_of_lt_dualARank h1_lt hV_out hU_out
          (by rwa [← hSig_eq]), hsv_eq,
        show Finset.univ.filter (fun i : Fin (min 3 3) ↦ 1 ≤ (i : ℕ)) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} from by ext i; fin_cases i <;> simp,
        Finset.sum_pair (by decide)]
      change dualSqrt (dualAbs (ofReal (σ 1)) ^ 2 + dualAbs (ofReal (σ 2)) ^ 2) = inl 3
      rw [habs, habs, show σ 1 ^ 2 + σ 2 ^ 2 = inl 9 by ext <;> simp [σ, sq]; norm_num,
        dualSqrt_of_fst_pos (by simp)]
      ext <;> simp [hs9]
    rw [hres, hfrob_A]; ext
    · simp; norm_num
    · rw [DualNumber.snd_mul, snd_inv]; simp; norm_num
  have hmk : ∀ a b : ℝ, (inl a + inr b : ℝ[ε]) = ⟨a, b⟩ := fun a b ↦ by ext <;> simp
  have hσ_mk : σ = ![⟨4, 2⟩, ⟨3, 0⟩, ⟨0, 5⟩] := funext fun i ↦ by
    fin_cases i <;> (ext <;> simp [σ])
  exact ⟨hA01, hA00, hU_B, hB_UB, hV_out, hU_out, hA_svd, hsv_eq.trans hσ_mk,
    hfrob_A.trans (hmk _ _), hrel.trans (hmk _ _)⟩

end BenchmarkWitness

end Papers.arxiv_2201_12781
