/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharat Kumar, Deepmala, A. Dutta, A. K.
   Das, "Error Bound for the Linear Complementarity Problem using Plus Function",
   arXiv:2209.00377, https://arxiv.org/abs/2209.00377. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.ErrorBoundExt

/-!
# Plus-Function Residual and Global Error Bounds for P-Matrix LCPs

This module formalizes the scalar and vector plus functions, the plus-function residual
`d - (d - (A *ᵥ d + q))_+`, the Mathias–Pang solution norm bounds, and the main absolute and
relative global error bounds for linear complementarity problems `LCP(A, q)` with a P-matrix `A`
from Kumar, Deepmala, Dutta, and Das (`arXiv:2209.00377`).

## Main declarations

- `Papers.arxiv_2209_00377.plusScalar`, `Papers.arxiv_2209_00377.plusVec`: scalar and
  componentwise plus functions `z_+ = max(0, z)`.
- `Papers.arxiv_2209_00377.lcpPlusResidual`: the residual map `p(d) = d - (d - (A *ᵥ d + q))_+`.
- `Papers.arxiv_2209_00377.lcpPlusResidual_eq_zero_iff_isLCPSolution`: residual characterization
  `‖lcpPlusResidual A q d‖ = 0 ↔ IsLCPSolution A q d`.
- `Papers.arxiv_2209_00377.mathias_pang_solution_norm_bounds`: two-sided Mathias–Pang norm
  bounds `β(A⁻¹) * ‖(-q)_+‖ ≤ ‖z‖ ≤ β(A)⁻¹ * ‖(-q)_+‖`.
- `Papers.arxiv_2209_00377.plus_residual_error_bound`: global two-sided absolute error bound
  `(1 + ‖A‖_∞)⁻¹ * ‖p(d)‖ ≤ ‖z - d‖ ≤ ((1 + ‖A‖_∞) / β(A)) * ‖p(d)‖`.
- `Papers.arxiv_2209_00377.plus_residual_relative_error_bound`: global two-sided relative error
  bound when `(-q)_+ ≠ 0`.
- `Papers.arxiv_2209_00377.counterexample_entrywise_max_norm_error_bound`: `2 × 2` P-matrix
  counterexample showing why `‖A‖_∞` must be the induced `ℓ∞` operator norm rather than the
  entrywise maximum norm.

## Source correspondence

- `main.tex` (`arXiv:2209.00377`):
  - Section 1 (`main.tex:189-191`): `lcpPlusResidual_eq_zero_iff_isLCPSolution`.
  - Section 2, Definition 2.1 (`main.tex:214-218`): `plusScalar`, `plusVec`, `plusVec_nonneg`.
  - Section 2, Lemma 2.1 (`main.tex:226-232`): `mathias_pang_solution_norm_bounds`.
  - Section 3, Theorem 3.1 (`main.tex:236-372`): `plus_residual_error_bound`.
  - Section 3, Remark 3.1 (`main.tex:373-378`): `lcpPlusResidual`, `lcpPlusResidual_zero`.
  - Section 3, Theorem 3.2 (`main.tex:379-411`): `plus_residual_relative_error_bound`.
-/

public section

open Matrix Complementarity

namespace Papers.arxiv_2209_00377

/-! ### 1. Plus function and LCP residual -/

section PlusFunction

/-- Scalar plus function `z_+ = max(0, z)` (`main.tex:214-216`). -/
@[expose] def plusScalar (z : ℝ) : ℝ := max 0 z

/-- Definitional expansion of `plusScalar`. -/
theorem plusScalar_def (z : ℝ) : plusScalar z = max 0 z := rfl

/-- `plusScalar z` is always nonnegative. -/
theorem plusScalar_nonneg (z : ℝ) : 0 ≤ plusScalar z := le_max_left 0 z

/-- When `0 ≤ z`, `plusScalar z = z`. -/
@[simp]
theorem plusScalar_of_nonneg {z : ℝ} (hz : 0 ≤ z) : plusScalar z = z :=
  max_eq_right hz

/-- When `z ≤ 0`, `plusScalar z = 0`. -/
@[simp]
theorem plusScalar_of_nonpos {z : ℝ} (hz : z ≤ 0) : plusScalar z = 0 :=
  max_eq_left hz

/-- `plusScalar z = 0` iff `z ≤ 0`. -/
@[simp]
theorem plusScalar_eq_zero_iff {z : ℝ} : plusScalar z = 0 ↔ z ≤ 0 :=
  max_eq_left_iff

/-- Fundamental identity `d - plusScalar (d - y) = min d y`. -/
theorem sub_plusScalar_sub_eq_min (d y : ℝ) : d - plusScalar (d - y) = min d y := by
  unfold plusScalar
  rcases le_total d y with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), sub_zero, min_eq_left h]
  · rw [max_eq_right (sub_nonneg.mpr h), min_eq_right h]; ring

/-- Componentwise plus function `(z_+)_i = max(0, z_i)` (`main.tex:217-218`). -/
@[expose] def plusVec {ι : Type*} (z : ι → ℝ) : ι → ℝ := fun i ↦ plusScalar (z i)

/-- Definitional expansion of `plusVec`. -/
theorem plusVec_def {ι : Type*} (z : ι → ℝ) : plusVec z = fun i ↦ plusScalar (z i) := rfl

/-- Coordinate evaluation of `plusVec`. -/
@[simp]
theorem plusVec_apply {ι : Type*} (z : ι → ℝ) (i : ι) : plusVec z i = plusScalar (z i) := rfl

/-- Componentwise nonnegativity `0 ≤ (z_+)_i` (`main.tex:218`). -/
theorem plusVec_nonneg {ι : Type*} (z : ι → ℝ) (i : ι) : 0 ≤ plusVec z i :=
  plusScalar_nonneg (z i)

/-- Componentwise identity `(d - plusVec (d - y)) i = min (d i) (y i)`. -/
theorem sub_plusVec_sub_apply_eq_min {ι : Type*} (d y : ι → ℝ) (i : ι) :
    (d - plusVec (d - y)) i = min (d i) (y i) :=
  sub_plusScalar_sub_eq_min (d i) (y i)

end PlusFunction

section Residual

variable {ι : Type*} [Fintype ι]

/-- Plus-function residual vector `p(d) = d - (d - (A *ᵥ d + q))_+` (`main.tex:245`, `374`). -/
@[expose] noncomputable def lcpPlusResidual (A : Matrix ι ι ℝ) (q d : ι → ℝ) : ι → ℝ :=
  d - plusVec (d - (A *ᵥ d + q))

/-- Definitional expansion of `lcpPlusResidual`. -/
theorem lcpPlusResidual_def (A : Matrix ι ι ℝ) (q d : ι → ℝ) :
    lcpPlusResidual A q d = d - plusVec (d - (A *ᵥ d + q)) := rfl

/-- Coordinate formula `(lcpPlusResidual A q d) i = min (d i) ((A *ᵥ d + q) i)`. -/
theorem lcpPlusResidual_apply_eq_min (A : Matrix ι ι ℝ) (q d : ι → ℝ) (i : ι) :
    lcpPlusResidual A q d i = min (d i) ((A *ᵥ d + q) i) :=
  sub_plusVec_sub_apply_eq_min d (A *ᵥ d + q) i

/-- At `d = 0`, the residual norm equals `‖(-q)_+‖` (`main.tex:375-376`). -/
theorem norm_lcpPlusResidual_zero (A : Matrix ι ι ℝ) (q : ι → ℝ) :
    ‖lcpPlusResidual A q 0‖ = ‖plusVec (-q)‖ := by
  have heq : lcpPlusResidual A q 0 = -plusVec (-q) := by
    ext i
    simp [lcpPlusResidual_def]
  rw [heq, norm_neg]

/-- Residual characterization (`main.tex:189-191`): `‖lcpPlusResidual A q d‖ = 0` iff `d` solves
`LCP(A, q)`. -/
theorem norm_lcpPlusResidual_eq_zero_iff_isLCPSolution (A : Matrix ι ι ℝ) (q d : ι → ℝ) :
    ‖lcpPlusResidual A q d‖ = 0 ↔ IsLCPSolution A q d := by
  rw [norm_eq_zero, funext_iff, isLCPSolution_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi := h i
      rw [Pi.zero_apply, lcpPlusResidual_apply_eq_min] at hi
      exact hi ▸ min_le_left _ _
    · have hi := h i
      rw [Pi.zero_apply, lcpPlusResidual_apply_eq_min] at hi
      exact hi ▸ min_le_right _ _
    · have hi := h i
      rw [Pi.zero_apply, lcpPlusResidual_apply_eq_min] at hi
      rcases min_cases (d i) ((A *ᵥ d + q) i) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin] at hi; simp [hi]
      · rw [hmin] at hi; simp [hi]
  · rintro ⟨hd, hAdq, hcomp⟩ i
    rw [Pi.zero_apply, lcpPlusResidual_apply_eq_min]
    rcases mul_eq_zero.mp (hcomp i) with hd0 | hAdq0
    · exact le_antisymm ((min_le_left _ _).trans_eq hd0) (le_min hd0.symm.le (hAdq i))
    · exact le_antisymm ((min_le_right _ _).trans_eq hAdq0) (le_min (hd i) hAdq0.symm.le)

end Residual

/-! ### 2. Mathias–Pang lemma and main plus-function error bounds -/

section MainBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Two-sided Mathias–Pang solution norm bounds (`main.tex:226-232`): for a P-matrix `A` and
the unique solution `z` of `LCP(A, q)`,
`β(A⁻¹) * ‖(-q)_+‖ ≤ ‖z‖ ≤ β(A)⁻¹ * ‖(-q)_+‖`. -/
theorem mathias_pang_solution_norm_bounds {A : Matrix ι ι ℝ} (hA : A.IsPMatrix)
    {q z : ι → ℝ} (hz : IsLCPSolution A q z) :
    A⁻¹.pMatrixConstant * ‖plusVec (-q)‖ ≤ ‖z‖ ∧
      ‖z‖ ≤ A.pMatrixConstant⁻¹ * ‖plusVec (-q)‖ := by
  have hvec : plusVec (-q) = fun i ↦ max 0 (-q i) := rfl
  rw [hvec]
  exact ⟨hz.pMatrixConstant_inv_mul_le_norm hA, hz.norm_le_pMatrixConstant_inv_mul hA⟩

/-- Global two-sided plus-residual error bound (`main.tex:236-372`): for a P-matrix `A`, the unique
solution `z` of `LCP(A, q)`, and any vector `d : ι → ℝ`,
`(1 + ‖A‖_∞)⁻¹ * ‖p(d)‖ ≤ ‖z - d‖ ≤ ((1 + ‖A‖_∞) / β(A)) * ‖p(d)‖`,
where `p(d) = lcpPlusResidual A q d` and `‖A‖_∞ = A.linftyOpNorm`. -/
theorem plus_residual_error_bound {A : Matrix ι ι ℝ} (hA : A.IsPMatrix)
    {q z : ι → ℝ} (hz : IsLCPSolution A q z) (d : ι → ℝ) :
    (1 / (1 + A.linftyOpNorm)) * ‖lcpPlusResidual A q d‖ ≤ ‖z - d‖ ∧
      ‖z - d‖ ≤ ((1 + A.linftyOpNorm) / A.pMatrixConstant) * ‖lcpPlusResidual A q d‖ := by
  set p : ι → ℝ := lcpPlusResidual A q d
  set l : ι → ℝ := A *ᵥ z + q
  set s : ι → ℝ := plusVec (d - (A *ᵥ d + q))
  set c : ι → ℝ := A *ᵥ d + q - p
  have hnorm_pos : 0 < 1 + A.linftyOpNorm := by linarith [A.linftyOpNorm_nonneg]
  have hβ_pos : 0 < A.pMatrixConstant := A.pMatrixConstant_pos_of_isPMatrix hA
  have hdiff_norm : ‖d - z‖ = ‖z - d‖ := norm_sub_rev d z
  constructor
  · -- Lower bound: `‖p‖ ≤ (1 + A.linftyOpNorm) * ‖z - d‖`
    have hp_le : ‖p‖ ≤ (1 + A.linftyOpNorm) * ‖z - d‖ := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hnorm_pos.le (norm_nonneg _))]
      intro i
      rw [Real.norm_eq_abs, abs_le]
      have hp_min : p i = min (d i) ((A *ᵥ d + q) i) := lcpPlusResidual_apply_eq_min A q d i
      have hdz_i : |d i - z i| ≤ ‖z - d‖ := by
        rw [← hdiff_norm]
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (d - z) i
      have hAdz_i : |(A *ᵥ (d - z)) i| ≤ A.linftyOpNorm * ‖z - d‖ := by
        rw [← hdiff_norm]
        exact A.abs_mulVec_apply_le_linftyOpNorm (d - z) i
      have hAdq_split : (A *ᵥ d + q) i = (A *ᵥ (d - z)) i + l i := by
        simp only [l, Pi.add_apply, mulVec_sub, Pi.sub_apply]
        ring
      constructor
      · -- Lower bound on `p i`: `-((1 + A.linftyOpNorm) * ‖z - d‖) ≤ p i`
        have hd_ge : -((1 + A.linftyOpNorm) * ‖z - d‖) ≤ d i := by
          have h1 : -‖z - d‖ ≤ d i - z i := (abs_le.mp hdz_i).1
          have h2 : 0 ≤ z i := hz.nonneg i
          have h3 : 0 ≤ A.linftyOpNorm * ‖z - d‖ :=
            mul_nonneg A.linftyOpNorm_nonneg (norm_nonneg _)
          linarith
        have hAdq_ge : -((1 + A.linftyOpNorm) * ‖z - d‖) ≤ (A *ᵥ d + q) i := by
          have h1 : -(A.linftyOpNorm * ‖z - d‖) ≤ (A *ᵥ (d - z)) i := (abs_le.mp hAdz_i).1
          have h2 : 0 ≤ l i := hz.map_nonneg i
          have h3 : 0 ≤ ‖z - d‖ := norm_nonneg _
          linarith
        rw [hp_min]
        exact le_min hd_ge hAdq_ge
      · -- Upper bound on `p i`: `p i ≤ (1 + A.linftyOpNorm) * ‖z - d‖`
        rw [hp_min]
        rcases mul_eq_zero.mp (hz.mul_eq_zero i) with hzi0 | hli0
        · refine (min_le_left _ _).trans ?_
          have h1 : d i - z i ≤ ‖z - d‖ := (le_abs_self _).trans hdz_i
          have h2 : 0 ≤ A.linftyOpNorm * ‖z - d‖ :=
            mul_nonneg A.linftyOpNorm_nonneg (norm_nonneg _)
          linarith
        · refine (min_le_right _ _).trans ?_
          have h1 : (A *ᵥ (d - z)) i ≤ A.linftyOpNorm * ‖z - d‖ := (le_abs_self _).trans hAdz_i
          have h2 : 0 ≤ ‖z - d‖ := norm_nonneg _
          linarith
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hnorm_pos, mul_comm]
    exact hp_le
  · -- Upper bound: complementarity decomposition `(s, c)` vs `(z, l)` (`main.tex:245-313`)
    have hs_eq : s = d - p := by
      ext i; simp [s, p, lcpPlusResidual_def]
    have hs_nonneg : ∀ i, 0 ≤ s i := fun i ↦ plusVec_nonneg _ i
    have hc_nonneg : ∀ i, 0 ≤ c i := by
      intro i
      simp only [c, Pi.sub_apply, p, lcpPlusResidual_apply_eq_min]
      linarith [min_le_right (d i) ((A *ᵥ d + q) i)]
    have hsc_comp : ∀ i, s i * c i = 0 := by
      intro i
      have hsi : s i = max 0 (d i - (A *ᵥ d + q) i) := rfl
      have hci : c i = (A *ᵥ d + q) i - min (d i) ((A *ᵥ d + q) i) := by
        simp [c, p, lcpPlusResidual_apply_eq_min]
      rcases le_total (d i) ((A *ᵥ d + q) i) with h | h
      · rw [hsi, max_eq_left (sub_nonpos.mpr h), zero_mul]
      · rw [hci, min_eq_right h, sub_self, mul_zero]
    have hquad_le : A.quadMax (d - z) ≤ (1 + A.linftyOpNorm) * ‖p‖ * ‖z - d‖ := by
      rw [quadMax_le_iff]
      intro i
      have hcross_nonpos : (s i - z i) * (c i - l i) ≤ 0 := by
        have h1 : (s i - z i) * (c i - l i) =
            s i * c i + z i * l i - s i * l i - z i * c i := by ring
        rw [h1, hsc_comp i, hz.mul_eq_zero i]
        have hsl : 0 ≤ s i * l i := mul_nonneg (hs_nonneg i) (hz.map_nonneg i)
        have hzc : 0 ≤ z i * c i := mul_nonneg (hz.nonneg i) (hc_nonneg i)
        linarith
      have hsz : s i - z i = (d - z) i - p i := by
        have hsi : s i = d i - p i := congrFun hs_eq i
        simp [hsi]; ring
      have hcl : c i - l i = (A *ᵥ (d - z)) i - p i := by
        simp only [c, l, Pi.sub_apply, Pi.add_apply, mulVec_sub]
        ring
      have hprod_ge : (d - z) i * (A *ᵥ (d - z)) i ≤
          p i * ((d - z) i + (A *ᵥ (d - z)) i) := by
        rw [hsz, hcl] at hcross_nonpos
        nlinarith [sq_nonneg (p i)]
      have hp_abs : |p i| ≤ ‖p‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm p i
      have hdz_abs : |(d - z) i| ≤ ‖z - d‖ := by
        rw [← hdiff_norm]
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (d - z) i
      have hAdz_abs : |(A *ᵥ (d - z)) i| ≤ A.linftyOpNorm * ‖z - d‖ := by
        rw [← hdiff_norm]
        exact A.abs_mulVec_apply_le_linftyOpNorm (d - z) i
      have hsum_abs : |(d - z) i + (A *ᵥ (d - z)) i| ≤ (1 + A.linftyOpNorm) * ‖z - d‖ := by
        calc
          |(d - z) i + (A *ᵥ (d - z)) i| ≤ |(d - z) i| + |(A *ᵥ (d - z)) i| := abs_add_le _ _
          _ ≤ ‖z - d‖ + A.linftyOpNorm * ‖z - d‖ := add_le_add hdz_abs hAdz_abs
          _ = (1 + A.linftyOpNorm) * ‖z - d‖ := by ring
      calc
        (d - z) i * (A *ᵥ (d - z)) i ≤ p i * ((d - z) i + (A *ᵥ (d - z)) i) := hprod_ge
        _ ≤ |p i * ((d - z) i + (A *ᵥ (d - z)) i)| := le_abs_self _
        _ = |p i| * |(d - z) i + (A *ᵥ (d - z)) i| := abs_mul _ _
        _ ≤ ‖p‖ * ((1 + A.linftyOpNorm) * ‖z - d‖) :=
          mul_le_mul hp_abs hsum_abs (abs_nonneg _) (norm_nonneg p)
        _ = (1 + A.linftyOpNorm) * ‖p‖ * ‖z - d‖ := by ring
    have hmain : A.pMatrixConstant * ‖z - d‖ ^ 2 ≤ (1 + A.linftyOpNorm) * ‖p‖ * ‖z - d‖ := by
      rw [← hdiff_norm] at hquad_le ⊢
      exact (A.pMatrixConstant_mul_norm_sq_le_quadMax (d - z)).trans hquad_le
    by_cases hzd0 : z - d = 0
    · rw [hzd0, norm_zero]
      exact mul_nonneg (div_nonneg hnorm_pos.le hβ_pos.le) (norm_nonneg p)
    · have hzd_pos : 0 < ‖z - d‖ := norm_pos_iff.mpr hzd0
      have hlin : A.pMatrixConstant * ‖z - d‖ ≤ (1 + A.linftyOpNorm) * ‖p‖ := by
        nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hβ_pos, mul_comm]
      exact hlin

/-- Relative plus-residual error bound for `LCP(A, q)` when `(-q)_+ ≠ 0` (`main.tex:379-411`):
`(β(A) / (1 + ‖A‖_∞)) * (‖p(d)‖ / ‖(-q)_+‖) ≤ ‖z - d‖ / ‖z‖` and
`‖z - d‖ / ‖z‖ ≤ ((1 + ‖A‖_∞) / (β(A⁻¹) * β(A))) * (‖p(d)‖ / ‖(-q)_+‖)`. -/
theorem plus_residual_relative_error_bound {A : Matrix ι ι ℝ} (hA : A.IsPMatrix)
    {q z : ι → ℝ} (hz : IsLCPSolution A q z) (hq : plusVec (-q) ≠ 0) (d : ι → ℝ) :
    (A.pMatrixConstant / (1 + A.linftyOpNorm)) *
        (‖lcpPlusResidual A q d‖ / ‖plusVec (-q)‖) ≤ ‖z - d‖ / ‖z‖ ∧
      ‖z - d‖ / ‖z‖ ≤
        ((1 + A.linftyOpNorm) / (A⁻¹.pMatrixConstant * A.pMatrixConstant)) *
          (‖lcpPlusResidual A q d‖ / ‖plusVec (-q)‖) := by
  have hβ_pos : 0 < A.pMatrixConstant := A.pMatrixConstant_pos_of_isPMatrix hA
  have hβinv_pos : 0 < A⁻¹.pMatrixConstant := A⁻¹.pMatrixConstant_pos_of_isPMatrix hA.inv
  have hnorm_pos : 0 < 1 + A.linftyOpNorm := by linarith [A.linftyOpNorm_nonneg]
  have hq_pos : 0 < ‖plusVec (-q)‖ := norm_pos_iff.mpr hq
  obtain ⟨hz_lo, hz_hi⟩ := mathias_pang_solution_norm_bounds hA hz
  obtain ⟨herr_lo, herr_hi⟩ := plus_residual_error_bound hA hz d
  have hz_pos : 0 < ‖z‖ := (mul_pos hβinv_pos hq_pos).trans_le hz_lo
  constructor
  · have hnum : (1 / (1 + A.linftyOpNorm)) * ‖lcpPlusResidual A q d‖ ≤ ‖z - d‖ := herr_lo
    have hden : ‖z‖ ≤ A.pMatrixConstant⁻¹ * ‖plusVec (-q)‖ := hz_hi
    have hstep1 : ((1 / (1 + A.linftyOpNorm)) * ‖lcpPlusResidual A q d‖) /
        (A.pMatrixConstant⁻¹ * ‖plusVec (-q)‖) ≤ ‖z - d‖ / ‖z‖ :=
      div_le_div₀ (norm_nonneg _) hnum hz_pos hden
    have hid : (A.pMatrixConstant / (1 + A.linftyOpNorm)) *
        (‖lcpPlusResidual A q d‖ / ‖plusVec (-q)‖) =
        ((1 / (1 + A.linftyOpNorm)) * ‖lcpPlusResidual A q d‖) /
          (A.pMatrixConstant⁻¹ * ‖plusVec (-q)‖) := by
      field_simp
    rw [hid]
    exact hstep1
  · have hnum : ‖z - d‖ ≤ ((1 + A.linftyOpNorm) / A.pMatrixConstant) * ‖lcpPlusResidual A q d‖ :=
      herr_hi
    have hden : A⁻¹.pMatrixConstant * ‖plusVec (-q)‖ ≤ ‖z‖ := hz_lo
    have hstep1 : ‖z - d‖ / ‖z‖ ≤
        (((1 + A.linftyOpNorm) / A.pMatrixConstant) * ‖lcpPlusResidual A q d‖) /
          (A⁻¹.pMatrixConstant * ‖plusVec (-q)‖) :=
      div_le_div₀ (mul_nonneg (div_nonneg hnorm_pos.le hβ_pos.le) (norm_nonneg _))
        hnum (mul_pos hβinv_pos hq_pos) hden
    have hid : (((1 + A.linftyOpNorm) / A.pMatrixConstant) * ‖lcpPlusResidual A q d‖) /
        (A⁻¹.pMatrixConstant * ‖plusVec (-q)‖) =
        ((1 + A.linftyOpNorm) / (A⁻¹.pMatrixConstant * A.pMatrixConstant)) *
          (‖lcpPlusResidual A q d‖ / ‖plusVec (-q)‖) := by
      field_simp
    rwa [← hid]

end MainBounds

/-! ### 3. Counterexample to the entrywise-max matrix norm formula -/

section Counterexample

/-- Entrywise maximum norm `max_{i,j} |A_{ij}|` as written in `main.tex:202`. -/
@[expose] def entrywiseMaxNorm {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    Finset.univ.sup' Finset.univ_nonempty fun j ↦ |A i j|

/-- Definitional expansion of `entrywiseMaxNorm`. -/
theorem entrywiseMaxNorm_def {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℝ) :
    entrywiseMaxNorm A = Finset.univ.sup' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ |A i j| := rfl

/-- Errata counterexample (`main.tex:202` vs `main.tex:241`): for the `2 × 2` P-matrix
`Matrix.of ![![2, 2], ![1, 2]]`, `q = ![-12, -9]`, unique LCP solution `z = ![3, 3]`, and
`d = ![4, 4]`, the entrywise maximum norm is `2` and `‖p(d)‖ = 4`, so
`(1 / (1 + entrywiseMaxNorm A)) * ‖p(d)‖ = 4 / 3 > 1 = ‖z - d‖`,
violating the lower bound unless `‖A‖_∞` is the induced `ℓ∞` operator norm. -/
theorem counterexample_entrywise_max_norm_error_bound :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (q z d : Fin 2 → ℝ),
      A.IsPMatrix ∧ IsLCPSolution A q z ∧
        ‖z - d‖ < (1 / (1 + entrywiseMaxNorm A)) * ‖lcpPlusResidual A q d‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 2], ![1, 2]]
  let q : Fin 2 → ℝ := ![-12, -9]
  let z : Fin 2 → ℝ := ![3, 3]
  let d : Fin 2 → ℝ := ![4, 4]
  have hP : A.IsPMatrix := by
    rw [isPMatrix_iff]
    intro s hs
    have hsub : s ⊆ ({0, 1} : Finset (Fin 2)) := fun x _ ↦ by fin_cases x <;> simp
    have hcases : s = {0} ∨ s = {1} ∨ s = {0, 1} := by
      have : s ∈ ({0, 1} : Finset (Fin 2)).powerset := Finset.mem_powerset.mpr hsub
      fin_cases this
      · exact absurd hs Finset.not_nonempty_empty
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hcases with rfl | rfl | rfl
    · simp [principalMinor_def, A]
    · simp [principalMinor_def, A]
    · have hdet : A.principalMinor ({0, 1} : Finset (Fin 2)) = A.det := by
        have huniv : ({0, 1} : Finset (Fin 2)) = Finset.univ := by ext x; fin_cases x <;> simp
        rw [huniv, principalMinor_univ]
      rw [hdet, Matrix.det_fin_two]
      norm_num [A]
  have hsol : IsLCPSolution A q z := by
    rw [isLCPSolution_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [z],
      fun i ↦ by fin_cases i <;> simp [A, q, z] <;> norm_num,
      fun i ↦ by fin_cases i <;> simp [A, q, z] <;> norm_num⟩
  have hzd : ‖z - d‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i <;> norm_num [z, d]
    · exact le_trans (by norm_num [z, d]) (norm_le_pi_norm (z - d) 0)
  have hmax : entrywiseMaxNorm A = 2 := by
    unfold entrywiseMaxNorm
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro i _; rw [Finset.sup'_le_iff]; intro j _
      fin_cases i <;> fin_cases j <;> norm_num [A]
    · exact le_trans (by norm_num [A])
        (le_trans (Finset.le_sup' (fun j ↦ |A 0 j|) (Finset.mem_univ (0 : Fin 2)))
          (Finset.le_sup' (fun i ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ |A i j|)
            (Finset.mem_univ (0 : Fin 2))))
  have hp : ‖lcpPlusResidual A q d‖ = 4 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i; fin_cases i <;> simp [lcpPlusResidual_apply_eq_min, A, q, d] <;> norm_num
    · refine le_trans ?_ (norm_le_pi_norm (lcpPlusResidual A q d) 0)
      simp [lcpPlusResidual_apply_eq_min, A, q, d]
      norm_num
  refine ⟨A, q, z, d, hP, hsol, ?_⟩
  rw [hzd, hmax, hp]
  norm_num

end Counterexample

end Papers.arxiv_2209_00377
