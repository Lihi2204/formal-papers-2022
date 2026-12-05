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

public import Papers.arxiv_2210_00374.OddMoments

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Power Series Expansion of `V^{(2n)}(z)` and `\widetilde V_r^{(n)}(z)` at `z = 0`

Appendix A of `arXiv:2210.00374`: power series expansions in
powers of `z` around `z = 0` for the Kovalishina resolvent `\widetilde V_r^{(n)}(z)` (`r = 1..4`)
and the odd-moment resolvent `V^{(2n)}(z)`.

## Main declarations

- `Papers.arxiv_2210_00374.kovAlpha_eq_sum`, `kovBeta_eq_sum`, `kovGamma_eq_sum`,
  `kovDelta_eq_sum`: block power series expansions of `\widetilde V_r^{(n)}(z)`.
- `Papers.arxiv_2210_00374.kovalishinaResolventCoeff`, `kovalishinaResolvent_eq_sum`: power
  series expansion of `\widetilde V_r^{(n)}(z)` in powers of `z`.
- `Papers.arxiv_2210_00374.coeffBTilde`, `coeffBTilde_zero`, `coeffBTilde_of_one_le`,
  `coeffBTilde_eq_zero_of_gt`, `resolventZeroOdd_eq_sum`: coefficients `\widetilde B_j` and
  expansion `V^{(2n)}(z) = ∑_{j=0}^{n+1} z^j \widetilde B_j`.

## Source correspondence

- `TWO-submitted-2022-10-01.tex`:
  - Introduction (lines 345–349): .
  - Appendix A (lines 2629–2671): .

## Formalization Notes

- None.
-/

@[expose] public section

open Complex Matrix
open scoped ComplexConjugate ComplexOrder

namespace Papers.arxiv_2210_00374

section KovalishinaExpansion

variable {q : ℕ}

private lemma conjTranspose_blockShift_pow_eq_zero_of_le (j q ℓ : ℕ) (hℓ : j + 1 ≤ ℓ) :
    ((blockShift j q)ᴴ) ^ ℓ = 0 := by
  rw [← Matrix.conjTranspose_pow, blockShift_pow_eq_zero_of_le j q ℓ hℓ,
    Matrix.conjTranspose_zero]

private lemma z_smul_conjTranspose_blockShiftResolvent_eq_sum (j q : ℕ) (z : ℂ) :
    z • (blockShiftResolvent j q (star z))ᴴ =
      ∑ ℓ ∈ Finset.Icc 1 (j + 1), z ^ ℓ • ((blockShift j q)ᴴ) ^ (ℓ - 1) := by
  rw [conjTranspose_blockShiftResolvent_conj, Finset.smul_sum]
  symm
  refine Finset.sum_bij (fun ℓ _ ↦ ℓ - 1) ?_ ?_ ?_ ?_
  · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; rw [Finset.mem_range]; omega
  · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ h; rw [Finset.mem_Icc] at hℓ₁ hℓ₂; omega
  · intro k hk; rw [Finset.mem_range] at hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
  · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ
    rw [smul_smul, show z * z ^ (ℓ - 1) = z ^ ((ℓ - 1) + 1) from (pow_succ' z (ℓ - 1)).symm,
      Nat.sub_add_cancel hℓ.1]

/-- Power series expansion of `\widetilde\alpha_r^{(n)}(z)` (, line 2657). -/
theorem kovAlpha_eq_sum (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (n : ℕ)
    (z : ℂ) :
    kovAlpha a b s r n z =
      1 + (blockUnitVec n q)ᴴ *
        (∑ j ∈ Finset.Icc 1 (n + 1), z ^ j • ((blockShift n q)ᴴ) ^ (j - 1)) *
        (hankelMat a b s r n)⁻¹ * uVecR a b s r n := by
  rw [kovAlpha_def, ← z_smul_conjTranspose_blockShiftResolvent_eq_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

/-- Power series expansion of `\widetilde\beta_r^{(n)}(z)` (, line 2661). -/
theorem kovBeta_eq_sum (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (n : ℕ)
    (z : ℂ) :
    kovBeta a b s r n z =
      -((blockUnitVec n q)ᴴ *
        (∑ j ∈ Finset.Icc 1 (n + 1), z ^ j • ((blockShift n q)ᴴ) ^ (j - 1)) *
        (hankelMat a b s r n)⁻¹ * blockUnitVec n q) := by
  rw [kovBeta_def, ← z_smul_conjTranspose_blockShiftResolvent_eq_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

/-- Power series expansion of `\widetilde\gamma_r^{(n)}(z)` (, line 2665). -/
theorem kovGamma_eq_sum (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (n : ℕ)
    (z : ℂ) :
    kovGamma a b s r n z =
      (uVecR a b s r n)ᴴ *
        (∑ j ∈ Finset.Icc 1 (n + 1), z ^ j • ((blockShift n q)ᴴ) ^ (j - 1)) *
        (hankelMat a b s r n)⁻¹ * uVecR a b s r n := by
  rw [kovGamma_def, ← z_smul_conjTranspose_blockShiftResolvent_eq_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

/-- Power series expansion of `\widetilde\delta_r^{(n)}(z)` (, line 2669). -/
theorem kovDelta_eq_sum (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (r : MomentKind) (n : ℕ)
    (z : ℂ) :
    kovDelta a b s r n z =
      1 - (uVecR a b s r n)ᴴ *
        (∑ j ∈ Finset.Icc 1 (n + 1), z ^ j • ((blockShift n q)ᴴ) ^ (j - 1)) *
        (hankelMat a b s r n)⁻¹ * blockUnitVec n q := by
  rw [kovDelta_def, ← z_smul_conjTranspose_blockShiftResolvent_eq_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

/-- `j`-th power series coefficient of `\widetilde V_r^{(n)}(z)` around `z = 0`. -/
noncomputable def kovalishinaResolventCoeff (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n j : ℕ) : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  match j with
  | 0 => 1
  | j' + 1 =>
    Matrix.fromBlocks ((blockUnitVec n q)ᴴ * ((blockShift n q)ᴴ) ^ j') 0 0
        ((uVecR a b s r n)ᴴ * ((blockShift n q)ᴴ) ^ j') *
      Matrix.fromBlocks (1 : Matrix (Fin (n + 1) × Fin q) (Fin (n + 1) × Fin q) ℂ) (-1) 1 (-1) *
      Matrix.fromBlocks ((hankelMat a b s r n)⁻¹ * uVecR a b s r n) 0 0
        ((hankelMat a b s r n)⁻¹ * blockUnitVec n q)

/-- Explicit `2 × 2` block evaluation of `kovalishinaResolventCoeff` for `1 ≤ j`. -/
theorem kovalishinaResolventCoeff_of_one_le (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    kovalishinaResolventCoeff a b s r n j =
      Matrix.fromBlocks
        ((blockUnitVec n q)ᴴ * ((blockShift n q)ᴴ) ^ (j - 1) * (hankelMat a b s r n)⁻¹ *
          uVecR a b s r n)
        (-((blockUnitVec n q)ᴴ * ((blockShift n q)ᴴ) ^ (j - 1) * (hankelMat a b s r n)⁻¹ *
          blockUnitVec n q))
        ((uVecR a b s r n)ᴴ * ((blockShift n q)ᴴ) ^ (j - 1) * (hankelMat a b s r n)⁻¹ *
          uVecR a b s r n)
        (-((uVecR a b s r n)ᴴ * ((blockShift n q)ᴴ) ^ (j - 1) * (hankelMat a b s r n)⁻¹ *
          blockUnitVec n q)) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [kovalishinaResolventCoeff]
  simp only [Nat.add_sub_cancel, Matrix.fromBlocks_multiply, Matrix.mul_one,
    Matrix.mul_zero, neg_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

private lemma sum_Icc_one_succ_shift {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (n : ℕ) (z : ℂ) (f : ℕ → E) :
    ∑ j ∈ Finset.Icc 1 (n + 1), z ^ j • f (j - 1) =
      ∑ k ∈ Finset.range (n + 1), z ^ (k + 1) • f k := by
  refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
  · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
  · intro k hk; rw [Finset.mem_range] at hk
    exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
  · intro j hj; rw [Finset.mem_Icc] at hj; rw [Nat.sub_add_cancel hj.1]

/-- Power series expansion of `\widetilde V_r^{(n)}(z)` around `z = 0`:
`\widetilde V_r^{(n)}(z) = ∑_{j=0}^{n+1} z^j C_{r,j}`. -/
theorem kovalishinaResolvent_eq_sum (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ)
    (r : MomentKind) (n : ℕ) (z : ℂ) :
    kovalishinaResolvent a b s r n z =
      ∑ j ∈ Finset.range (n + 2), z ^ j • kovalishinaResolventCoeff a b s r n j := by
  have h1_11 : (1 : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ).toBlocks₁₁ = 1 := by
    rw [← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁]
  have h1_12 : (1 : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ).toBlocks₁₂ = 0 := by
    rw [← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₂]
  have h1_21 : (1 : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ).toBlocks₂₁ = 0 := by
    rw [← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₂₁]
  have h1_22 : (1 : Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ).toBlocks₂₂ = 1 := by
    rw [← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₂₂]
  have h11 :
      kovAlpha a b s r n z =
        ∑ j ∈ Finset.range (n + 2), z ^ j • (kovalishinaResolventCoeff a b s r n j).toBlocks₁₁ := by
    rw [kovAlpha_eq_sum, Finset.sum_range_succ', kovalishinaResolventCoeff]
    simp only [pow_zero, one_smul, h1_11, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
    rw [add_comm (1 : Matrix (Fin q) (Fin q) ℂ),
      sum_Icc_one_succ_shift n z (fun k ↦ (blockUnitVec n q)ᴴ *
        (((blockShift n q)ᴴ) ^ k * ((hankelMat a b s r n)⁻¹ * uVecR a b s r n)))]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [kovalishinaResolventCoeff_of_one_le a b s r n (by omega), Matrix.toBlocks_fromBlocks₁₁]
    simp only [Nat.add_sub_cancel, Matrix.mul_assoc]
  have h12 :
      kovBeta a b s r n z =
        ∑ j ∈ Finset.range (n + 2), z ^ j • (kovalishinaResolventCoeff a b s r n j).toBlocks₁₂ := by
    rw [kovBeta_eq_sum, Finset.sum_range_succ', kovalishinaResolventCoeff]
    simp only [pow_zero, h1_12, smul_zero, add_zero, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← Finset.sum_neg_distrib, ← smul_neg]
    rw [sum_Icc_one_succ_shift n z (fun k ↦ -((blockUnitVec n q)ᴴ *
      (((blockShift n q)ᴴ) ^ k * ((hankelMat a b s r n)⁻¹ * blockUnitVec n q))))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [kovalishinaResolventCoeff_of_one_le a b s r n (by omega), Matrix.toBlocks_fromBlocks₁₂]
    simp only [Nat.add_sub_cancel, smul_neg, Matrix.mul_assoc]
  have h21 :
      kovGamma a b s r n z =
        ∑ j ∈ Finset.range (n + 2), z ^ j • (kovalishinaResolventCoeff a b s r n j).toBlocks₂₁ := by
    rw [kovGamma_eq_sum, Finset.sum_range_succ', kovalishinaResolventCoeff]
    simp only [pow_zero, h1_21, smul_zero, add_zero, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [sum_Icc_one_succ_shift n z (fun k ↦ (uVecR a b s r n)ᴴ *
      (((blockShift n q)ᴴ) ^ k * ((hankelMat a b s r n)⁻¹ * uVecR a b s r n)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [kovalishinaResolventCoeff_of_one_le a b s r n (by omega), Matrix.toBlocks_fromBlocks₂₁]
    simp only [Nat.add_sub_cancel, Matrix.mul_assoc]
  have h22 :
      kovDelta a b s r n z =
        ∑ j ∈ Finset.range (n + 2), z ^ j • (kovalishinaResolventCoeff a b s r n j).toBlocks₂₂ := by
    rw [kovDelta_eq_sum, Finset.sum_range_succ', kovalishinaResolventCoeff]
    simp only [pow_zero, one_smul, h1_22, sub_eq_add_neg, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← Finset.sum_neg_distrib, ← smul_neg]
    rw [add_comm (1 : Matrix (Fin q) (Fin q) ℂ),
      sum_Icc_one_succ_shift n z (fun k ↦ -((uVecR a b s r n)ᴴ *
        (((blockShift n q)ᴴ) ^ k * ((hankelMat a b s r n)⁻¹ * blockUnitVec n q))))]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [kovalishinaResolventCoeff_of_one_le a b s r n (by omega), Matrix.toBlocks_fromBlocks₂₂]
    simp only [Nat.add_sub_cancel, smul_neg, Matrix.mul_assoc]
  rw [kovalishinaResolvent_eq_fromBlocks]
  ext (i | i) (j | j)
  · have h := congrFun (congrFun h11 i) j
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.toBlocks₁₁] using h
  · have h := congrFun (congrFun h12 i) j
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.toBlocks₁₂] using h
  · have h := congrFun (congrFun h21 i) j
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.toBlocks₂₁] using h
  · have h := congrFun (congrFun h22 i) j
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.toBlocks₂₂] using h

end KovalishinaExpansion

section ExpansionZeroOdd

variable {q : ℕ}

/-- Coefficient matrix `\widetilde B_j` in the power series expansion  of
`V^{(2n)}(z)` around `z = 0`. -/
noncomputable def coeffBTilde (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n j : ℕ) :
    Matrix (Fin q ⊕ Fin q) (Fin q ⊕ Fin q) ℂ :=
  match j with
  | 0 => matCOdd a b s n * matDOdd a b s n
  | j' + 1 =>
    Matrix.fromBlocks ((blockUnitVec n q)ᴴ * ((blockShift n q)ᴴ) ^ j') 0 0
        ((uVec1 s n)ᴴ * ((blockShift n q)ᴴ) ^ j') *
      Matrix.fromBlocks (1 : Matrix (Fin (n + 1) × Fin q) (Fin (n + 1) × Fin q) ℂ) (-1) 1 (-1) *
      Matrix.fromBlocks ((hankelMat a b s .one n)⁻¹ * uVec1 s n) 0 0
        ((hankelMat a b s .one n)⁻¹ * blockUnitVec n q) *
      (matCOdd a b s n * matDOdd a b s n)

/-- Explicit formula for `\widetilde B_0 = C_1^{(2n)} D_1^{(2n)}` (,
line 2635). -/
theorem coeffBTilde_zero (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) :
    coeffBTilde a b s n 0 = matCOdd a b s n * matDOdd a b s n := rfl

/-- Factored `2 × 2` block formula for `\widetilde B_j` for all `1 ≤ j` (covering `1 ≤ j ≤ n + 1`
in , lines 2637–2651). -/
theorem coeffBTilde_of_one_le (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) {j : ℕ}
    (hj : 1 ≤ j) :
    coeffBTilde a b s n j =
      Matrix.fromBlocks ((blockUnitVec n q)ᴴ * ((blockShift n q)ᴴ) ^ (j - 1)) 0 0
          ((uVec1 s n)ᴴ * ((blockShift n q)ᴴ) ^ (j - 1)) *
        Matrix.fromBlocks (1 : Matrix (Fin (n + 1) × Fin q) (Fin (n + 1) × Fin q) ℂ)
          (-1) 1 (-1) *
        Matrix.fromBlocks ((hankelMat a b s .one n)⁻¹ * uVec1 s n) 0 0
          ((hankelMat a b s .one n)⁻¹ * blockUnitVec n q) *
        (matCOdd a b s n * matDOdd a b s n) := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rfl

/-- Higher coefficients vanish: `\widetilde B_j = 0` for `n + 1 < j`. -/
theorem coeffBTilde_eq_zero_of_gt (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) {n j : ℕ}
    (hj : n + 1 < j) : coeffBTilde a b s n j = 0 := by
  rw [coeffBTilde_of_one_le a b s n (by omega),
    conjTranspose_blockShift_pow_eq_zero_of_le n q (j - 1) (by omega)]
  simp only [Matrix.mul_zero, Matrix.fromBlocks_zero, Matrix.zero_mul]

/-- Power series representation  of `resolventZeroOdd` around `z = 0`:
`V^{(2n)}(z) = ∑_{j=0}^{n+1} z^j \widetilde B_j`. -/
theorem resolventZeroOdd_eq_sum (a b : ℝ) (s : ℕ → Matrix (Fin q) (Fin q) ℂ) (n : ℕ) (z : ℂ) :
    resolventZeroOdd a b s n z =
      ∑ j ∈ Finset.range (n + 2), z ^ j • coeffBTilde a b s n j := by
  rw [resolventZeroOdd_def, Matrix.mul_assoc, kovalishinaResolvent_eq_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mul]
  congr 1
  cases j with
  | zero =>
    rw [kovalishinaResolventCoeff, Matrix.one_mul, coeffBTilde_zero]
  | succ j' =>
    rw [kovalishinaResolventCoeff, uVecR_one, coeffBTilde]

end ExpansionZeroOdd

end Papers.arxiv_2210_00374
