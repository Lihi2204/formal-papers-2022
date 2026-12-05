module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Eising, Shenyu Liu, Sonia Martinez,
   Jorge Cortes, "Using data informativity for online stabilization of unknown switched linear
   systems", arXiv:2207.14767, https://arxiv.org/abs/2207.14767. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.Matrix.MetricEquivalence
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Optimization.Conic.SProcedure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Mode-Detection LMI, Spectral Jump Factors, and Eigenvalue Bounds

Formalization of the mode-detection linear matrix inequality (`\label{LMI_for_MD}`) and its
one-step quadratic growth bound, the mode-switching jump factor (`\label{def:mu}`), the
trigger-step jump factor, and the extremal eigenvalue bounds for positive-definite multiple Lyapunov
matrices from Section 4 of Eising, Liu, Martínez, and Cortés (`arXiv:2207.14767v2`).

## Main declarations

- **Mode-detection LMI and quadratic growth**: `Papers.arxiv_2207_14767.mdLMI`,
  `Papers.arxiv_2207_14767.md_quad_le_of_mdLMI`,
  `Papers.arxiv_2207_14767.exists_mdLMI_feasible`.
- **Spectral quadratic bounds, jump factors, and extremal eigenvalues**:
  `Papers.arxiv_2207_14767.quad_le_l2OpNorm_mul_inv_mul`,
  `Papers.arxiv_2207_14767.modeJumpFactor`,
  `Papers.arxiv_2207_14767.one_le_modeJumpFactor`,
  `Papers.arxiv_2207_14767.quad_le_modeJumpFactor_mul`,
  `Papers.arxiv_2207_14767.triggerJumpFactor`,
  `Papers.arxiv_2207_14767.one_le_triggerJumpFactor`,
  `Papers.arxiv_2207_14767.quad_trigger_le_triggerJumpFactor_mul`,
  `Papers.arxiv_2207_14767.minEigenvalue`,
  `Papers.arxiv_2207_14767.maxEigenvalue`,
  `Papers.arxiv_2207_14767.minEigenvalue_pos`,
  `Papers.arxiv_2207_14767.maxEigenvalue_pos`,
  `Papers.arxiv_2207_14767.minEigenvalue_mul_norm_sq_le`,
  `Papers.arxiv_2207_14767.quad_le_maxEigenvalue_mul_norm_sq`.

## Source correspondence

- `\label{LMI_for_MD}` and quadratic growth bound: `Papers.arxiv_2207_14767.mdLMI`,
  `Papers.arxiv_2207_14767.md_quad_le_of_mdLMI`,
  `Papers.arxiv_2207_14767.exists_mdLMI_feasible`.
- `\label{def:mu}` and Section 4 eigenvalue bounds:
  `Papers.arxiv_2207_14767.modeJumpFactor`,
  `Papers.arxiv_2207_14767.quad_le_modeJumpFactor_mul`,
  `Papers.arxiv_2207_14767.triggerJumpFactor`,
  `Papers.arxiv_2207_14767.quad_trigger_le_triggerJumpFactor_mul`,
  `Papers.arxiv_2207_14767.minEigenvalue`,
  `Papers.arxiv_2207_14767.maxEigenvalue`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped MatrixOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2207_14767

/-! ### Mode-Detection LMI and One-Step Growth Bound -/

section ModeDetectionLMI

/-- Block LMI bounding the one-step Lyapunov growth during mode detection:
`fromBlocks P⁻¹ (fromCols A B) (fromCols A B)ᵀ (fromBlocks (lam_u • P) 0 0 (k • 1))`. -/
def mdLMI {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (lam_u k : ℝ) :
    Matrix (Fin n ⊕ (Fin n ⊕ Fin m)) (Fin n ⊕ (Fin n ⊕ Fin m)) ℝ :=
  fromBlocks P⁻¹ (fromCols A B) (fromCols A B)ᵀ (fromBlocks (lam_u • P) 0 0 (k • 1))

/-- Definitional expansion of `Papers.«arxiv-2207.14767».mdLMI`. -/
lemma mdLMI_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (lam_u k : ℝ) :
    mdLMI A B P lam_u k =
      fromBlocks P⁻¹ (fromCols A B) (fromCols A B)ᵀ (fromBlocks (lam_u • P) 0 0 (k • 1)) := rfl

/-- Schur-complement one-step Lyapunov growth inequality: if `P.PosDef` and
`0 ≤ mdLMI A B P lam_u k`, then `(A *ᵥ x + B *ᵥ u) ⬝ᵥ P *ᵥ (A *ᵥ x + B *ᵥ u) ≤
lam_u * (x ⬝ᵥ P *ᵥ x) + k * ‖WithLp.toLp 2 u‖ ^ 2`. -/
theorem md_quad_le_of_mdLMI {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {lam_u k : ℝ}
    (hP : P.PosDef) (hLMI : 0 ≤ mdLMI A B P lam_u k) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (A *ᵥ x + B *ᵥ u) ⬝ᵥ P *ᵥ (A *ᵥ x + B *ᵥ u) ≤
      lam_u * (x ⬝ᵥ P *ᵥ x) + k * ‖WithLp.toLp 2 u‖ ^ 2 := by
  let _ : Invertible P := hP.isUnit.invertible
  have hPinv : P⁻¹.PosDef := hP.inv
  have hLMI_psd : (mdLMI A B P lam_u k).PosSemidef := Matrix.nonneg_iff_posSemidef.mp hLMI
  rw [mdLMI_def, ← conjTranspose_eq_transpose_of_trivial] at hLMI_psd
  have hquad :
      quadOverLin (fromCols A B) P⁻¹ ≤ fromBlocks (lam_u • P) 0 0 (k • (1 : Matrix (Fin m) _ ℝ)) :=
    (hPinv.posSemidef_fromBlocks_iff_quadOverLin_le _ _).mp hLMI_psd
  have hdiff_psd :
      (fromBlocks (lam_u • P) 0 0 (k • (1 : Matrix (Fin m) (Fin m) ℝ)) -
        (fromCols A B)ᵀ * P * (fromCols A B)).PosSemidef := by
    have hq : quadOverLin (fromCols A B) P⁻¹ = (fromCols A B)ᵀ * P * (fromCols A B) := by
      rw [Matrix.quadOverLin_def, conjTranspose_eq_transpose_of_trivial,
        Matrix.inv_inv_of_invertible]
    rw [← hq]
    exact Matrix.le_iff.mp hquad
  have hnonneg := hdiff_psd.dotProduct_mulVec_nonneg (x ⊕ᵥ u)
  simp only [star_trivial, sub_mulVec, dotProduct_sub] at hnonneg
  have hdiag :
      (x ⊕ᵥ u) ⬝ᵥ fromBlocks (lam_u • P) 0 0 (k • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ (x ⊕ᵥ u) =
        lam_u * (x ⬝ᵥ P *ᵥ x) + k * ‖WithLp.toLp 2 u‖ ^ 2 := by
    have hu_sq : u ⬝ᵥ u = ‖WithLp.toLp 2 u‖ ^ 2 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
        real_inner_self_eq_norm_sq (WithLp.toLp 2 u)
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero,
      zero_mulVec, zero_add, sumElim_dotProduct_sumElim, smul_mulVec, smul_mulVec, one_mulVec,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hu_sq]
  have hcross :
      (x ⊕ᵥ u) ⬝ᵥ ((fromCols A B)ᵀ * P * (fromCols A B)) *ᵥ (x ⊕ᵥ u) =
        (A *ᵥ x + B *ᵥ u) ⬝ᵥ P *ᵥ (A *ᵥ x + B *ᵥ u) := by
    have hAB : (fromCols A B) *ᵥ (x ⊕ᵥ u) = A *ᵥ x + B *ᵥ u := by
      rw [fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, hAB]
  rw [hdiag, hcross] at hnonneg
  linarith

/-- Feasibility of `Papers.«arxiv-2207.14767».mdLMI`: for any finite family `(A i, B i, P i)` with
`(P i).PosDef` and any `lam : ℝ`, there exist `lam_u > 0` (`lam ≤ lam_u`) and `k > 0` satisfying
`0 ≤ mdLMI (A i) (B i) (P i) lam_u k` for all `i : Fin p`. -/
theorem exists_mdLMI_feasible {n m p : ℕ}
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (P : Fin p → Matrix (Fin n) (Fin n) ℝ) (hP : ∀ i, (P i).PosDef) (lam : ℝ) :
    ∃ lam_u k : ℝ, 0 < lam_u ∧ 0 < k ∧ lam ≤ lam_u ∧
      ∀ i : Fin p, 0 ≤ mdLMI (A i) (B i) (P i) lam_u k := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine ⟨max 1 lam, 1, by positivity, one_pos, le_max_right 1 lam, fun i ↦ Fin.elim0 i⟩
  · have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
    let lam_u : ℝ := max 1 (max lam
      (2 * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖P i‖ * ‖A i‖ ^ 2 * ‖(P i)⁻¹‖)))
    let k : ℝ := max 1
      (2 * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖P i‖ * ‖B i‖ ^ 2))
    refine ⟨lam_u, k, by positivity, by positivity, (le_max_left _ _).trans (le_max_right _ _),
      fun i ↦ ?_⟩
    let _ : Invertible (P i) := (hP i).isUnit.invertible
    have hPinv : (P i)⁻¹.PosDef := (hP i).inv
    rw [Matrix.nonneg_iff_posSemidef, mdLMI_def, ← conjTranspose_eq_transpose_of_trivial,
      hPinv.posSemidef_fromBlocks_iff_quadOverLin_le _ _, Matrix.quadOverLin_def,
      conjTranspose_eq_transpose_of_trivial, Matrix.inv_inv_of_invertible]
    rw [Matrix.le_iff]
    have hsymm :
        (fromBlocks (lam_u • P i) 0 0 (k • (1 : Matrix (Fin m) (Fin m) ℝ)) -
          (fromCols (A i) (B i))ᵀ * P i * fromCols (A i) (B i)).IsHermitian := by
      have hPsym : (P i)ᵀ = P i := (isHermitian_iff_isSymm.mp (hP i).isHermitian).eq
      rw [isHermitian_iff_isSymm, IsSymm, transpose_sub, fromBlocks_transpose, transpose_smul,
        transpose_smul, transpose_one, hPsym, transpose_mul, transpose_mul, transpose_transpose,
        hPsym, Matrix.mul_assoc]
      simp only [transpose_zero]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
    let x : Fin n → ℝ := v ∘ Sum.inl
    let u : Fin m → ℝ := v ∘ Sum.inr
    have hv : v = x ⊕ᵥ u := (Sum.elim_comp_inl_inr v).symm
    rw [hv, star_trivial, sub_mulVec, dotProduct_sub]
    have hdiag :
        (x ⊕ᵥ u) ⬝ᵥ fromBlocks (lam_u • P i) 0 0 (k • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ
            (x ⊕ᵥ u) =
          lam_u * (x ⬝ᵥ P i *ᵥ x) + k * ‖WithLp.toLp 2 u‖ ^ 2 := by
      have hu_sq : u ⬝ᵥ u = ‖WithLp.toLp 2 u‖ ^ 2 := by
        simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
          real_inner_self_eq_norm_sq (WithLp.toLp 2 u)
      rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero,
        zero_mulVec, zero_add, sumElim_dotProduct_sumElim, smul_mulVec, smul_mulVec, one_mulVec,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hu_sq]
    have hcross :
        (x ⊕ᵥ u) ⬝ᵥ ((fromCols (A i) (B i))ᵀ * P i * fromCols (A i) (B i)) *ᵥ (x ⊕ᵥ u) =
          (A i *ᵥ x + B i *ᵥ u) ⬝ᵥ P i *ᵥ (A i *ᵥ x + B i *ᵥ u) := by
      have hAB : fromCols (A i) (B i) *ᵥ (x ⊕ᵥ u) = A i *ᵥ x + B i *ᵥ u := by
        rw [fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose, hAB]
    have hpar :
        (A i *ᵥ x + B i *ᵥ u) ⬝ᵥ P i *ᵥ (A i *ᵥ x + B i *ᵥ u) ≤
          2 * ((A i *ᵥ x) ⬝ᵥ P i *ᵥ (A i *ᵥ x)) + 2 * ((B i *ᵥ u) ⬝ᵥ P i *ᵥ (B i *ᵥ u)) := by
      have hsub_nn : 0 ≤ (A i *ᵥ x - B i *ᵥ u) ⬝ᵥ P i *ᵥ (A i *ᵥ x - B i *ᵥ u) := by
        simpa only [star_trivial] using (hP i).posSemidef.dotProduct_mulVec_nonneg _
      have hcomm : (B i *ᵥ u) ⬝ᵥ P i *ᵥ (A i *ᵥ x) = (A i *ᵥ x) ⬝ᵥ P i *ᵥ (B i *ᵥ u) := by
        rw [dotProduct_mulVec]
        nth_rw 1 [← (isHermitian_iff_isSymm.mp (hP i).isHermitian).eq, vecMul_transpose,
          dotProduct_comm]
      simp only [mulVec_sub, mulVec_add, dotProduct_sub, dotProduct_add, sub_dotProduct,
        add_dotProduct, hcomm] at hsub_nn ⊢
      linarith
    have hx_bd :
        (A i *ᵥ x) ⬝ᵥ P i *ᵥ (A i *ᵥ x) ≤
          (‖P i‖ * ‖A i‖ ^ 2 * ‖(P i)⁻¹‖) * (x ⬝ᵥ P i *ᵥ x) := by
      let axE : EuclideanSpace ℝ (Fin n) := (A i).toEuclideanLin (WithLp.toLp 2 x)
      let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
      have h1 : (A i *ᵥ x) ⬝ᵥ P i *ᵥ (A i *ᵥ x) ≤ ‖P i‖ * ‖axE‖ ^ 2 := by
        have hw := weightedNorm_sq_le_l2_opNorm_mul_norm_sq (hP i).posSemidef axE
        rw [weightedNorm_sq_of_posSemidef (hP i).posSemidef axE,
          Matrix.inner_toEuclideanLin_eq_dotProduct] at hw
        exact hw
      have h2 : ‖axE‖ ^ 2 ≤ ‖A i‖ ^ 2 * ‖xE‖ ^ 2 := by
        have hn := norm_toEuclideanLin_le (A i) xE
        calc ‖axE‖ ^ 2 ≤ (‖A i‖ * ‖xE‖) ^ 2 := by
              nlinarith [norm_nonneg axE, norm_nonneg (A i), norm_nonneg xE]
          _ = ‖A i‖ ^ 2 * ‖xE‖ ^ 2 := by ring
      have h3 : ‖xE‖ ^ 2 ≤ ‖(P i)⁻¹‖ * (x ⬝ᵥ P i *ᵥ x) := by
        have hw := norm_sq_le_l2_opNorm_inv_mul_weightedNorm_sq (hP i) xE
        rw [weightedNorm_sq_of_posSemidef (hP i).posSemidef xE,
          Matrix.inner_toEuclideanLin_eq_dotProduct] at hw
        exact hw
      calc (A i *ᵥ x) ⬝ᵥ P i *ᵥ (A i *ᵥ x)
          ≤ ‖P i‖ * (‖A i‖ ^ 2 * ‖xE‖ ^ 2) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ ≤ ‖P i‖ * (‖A i‖ ^ 2 * (‖(P i)⁻¹‖ * (x ⬝ᵥ P i *ᵥ x))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) (norm_nonneg _)
        _ = (‖P i‖ * ‖A i‖ ^ 2 * ‖(P i)⁻¹‖) * (x ⬝ᵥ P i *ᵥ x) := by ring
    have hu_bd :
        (B i *ᵥ u) ⬝ᵥ P i *ᵥ (B i *ᵥ u) ≤ (‖P i‖ * ‖B i‖ ^ 2) * ‖WithLp.toLp 2 u‖ ^ 2 := by
      let buE : EuclideanSpace ℝ (Fin n) := (B i).toEuclideanLin (WithLp.toLp 2 u)
      let uE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 u
      have h1 : (B i *ᵥ u) ⬝ᵥ P i *ᵥ (B i *ᵥ u) ≤ ‖P i‖ * ‖buE‖ ^ 2 := by
        have hw := weightedNorm_sq_le_l2_opNorm_mul_norm_sq (hP i).posSemidef buE
        rw [weightedNorm_sq_of_posSemidef (hP i).posSemidef buE,
          Matrix.inner_toEuclideanLin_eq_dotProduct] at hw
        exact hw
      have h2 : ‖buE‖ ^ 2 ≤ ‖B i‖ ^ 2 * ‖uE‖ ^ 2 := by
        have hn := norm_toEuclideanLin_le (B i) uE
        calc ‖buE‖ ^ 2 ≤ (‖B i‖ * ‖uE‖) ^ 2 := by
              nlinarith [norm_nonneg buE, norm_nonneg (B i), norm_nonneg uE]
          _ = ‖B i‖ ^ 2 * ‖uE‖ ^ 2 := by ring
      calc (B i *ᵥ u) ⬝ᵥ P i *ᵥ (B i *ᵥ u)
          ≤ ‖P i‖ * (‖B i‖ ^ 2 * ‖uE‖ ^ 2) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ = (‖P i‖ * ‖B i‖ ^ 2) * ‖uE‖ ^ 2 := by ring
    have hlam_ge : 2 * (‖P i‖ * ‖A i‖ ^ 2 * ‖(P i)⁻¹‖) ≤ lam_u := by
      refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j ↦ ‖P j‖ * ‖A j‖ ^ 2 * ‖(P j)⁻¹‖) (Finset.mem_univ i)) (by norm_num)
    have hk_ge : 2 * (‖P i‖ * ‖B i‖ ^ 2) ≤ k := by
      refine le_trans ?_ (le_max_right _ _)
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j ↦ ‖P j‖ * ‖B j‖ ^ 2) (Finset.mem_univ i)) (by norm_num)
    have hx_nn : 0 ≤ x ⬝ᵥ P i *ᵥ x := by
      simpa only [star_trivial] using (hP i).posSemidef.dotProduct_mulVec_nonneg x
    rw [hdiag, hcross]
    nlinarith [sq_nonneg ‖WithLp.toLp 2 u‖]

end ModeDetectionLMI

/-! ### Spectral Quadratic Bounds, Jump Factors, and Extremal Eigenvalues -/

section JumpFactorsAndEigenvalues

/-- Spectral similarity bound for quadratic forms: if `M.PosSemidef` and `P.PosDef`, then
`x ⬝ᵥ M *ᵥ x ≤ ‖M * P⁻¹‖ * (x ⬝ᵥ P *ᵥ x)` for every `x : Fin n → ℝ`. -/
theorem quad_le_l2OpNorm_mul_inv_mul {n : ℕ} {M P : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hP : P.PosDef) (x : Fin n → ℝ) :
    x ⬝ᵥ M *ᵥ x ≤ ‖M * P⁻¹‖ * (x ⬝ᵥ P *ᵥ x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hx0 : x = 0 := funext fun i ↦ Fin.elim0 i
    simp [hx0]
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
    let L : Matrix (Fin n) (Fin n) ℝ := hP.posSemidef.choleskyLower
    have hLT_L : Lᵀ * L = P := hP.posSemidef.transpose_choleskyLower_mul_self
    have hL_unit : IsUnit L := isUnit_choleskyLower_of_posDef hP
    let _ : Invertible L := hL_unit.invertible
    let _ : Invertible Lᵀ := invertibleOfRightInverse Lᵀ (L⁻¹)ᵀ
      (by rw [← transpose_mul, Matrix.inv_mul_of_invertible, transpose_one])
    let Q : Matrix (Fin n) (Fin n) ℝ := (L⁻¹)ᵀ * M * L⁻¹
    have hQ_psd : Q.PosSemidef := by
      simpa only [Q, conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
        hM.mul_mul_conjTranspose_same (L⁻¹)ᵀ
    have hPinv : P⁻¹ = L⁻¹ * (Lᵀ)⁻¹ := by
      apply Matrix.inv_eq_right_inv
      calc P * (L⁻¹ * (Lᵀ)⁻¹) = (Lᵀ * L) * (L⁻¹ * (Lᵀ)⁻¹) := by rw [hLT_L]
        _ = Lᵀ * ((L * L⁻¹) * (Lᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 := by simp only [Matrix.mul_inv_of_invertible, Matrix.one_mul]
    have hQ_norm : ‖Q‖ ≤ ‖M * P⁻¹‖ := by
      have heig_norm := hQ_psd.isHermitian.l2_opNorm_eq_norm_eigenvalues
      have hsup : ‖hQ_psd.isHermitian.eigenvalues‖ =
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hQ_psd.isHermitian.eigenvalues i|) := by
        have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
            (fun i ↦ |hQ_psd.isHermitian.eigenvalues i|) :=
          (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |hQ_psd.isHermitian.eigenvalues i|)
            (Finset.mem_univ ⟨0, hn_pos⟩))
        refine le_antisymm ((pi_norm_le_iff_of_nonneg hnn).mpr fun i ↦ ?_)
          (Finset.sup'_le _ _ fun i _ ↦ ?_)
        · exact Finset.le_sup' (fun j ↦ |hQ_psd.isHermitian.eigenvalues j|) (Finset.mem_univ i)
        · exact norm_le_pi_norm hQ_psd.isHermitian.eigenvalues i
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i ↦ |hQ_psd.isHermitian.eigenvalues i|)
      have hlam_nn : 0 ≤ hQ_psd.isHermitian.eigenvalues i₀ := hQ_psd.eigenvalues_nonneg i₀
      have hlam_eq : hQ_psd.isHermitian.eigenvalues i₀ = ‖Q‖ := by
        rw [heig_norm, hsup, hi₀, abs_of_nonneg hlam_nn]
      let v : EuclideanSpace ℝ (Fin n) := hQ_psd.isHermitian.eigenvectorBasis i₀
      have hv_norm : ‖v‖ = 1 := hQ_psd.isHermitian.eigenvectorBasis.norm_eq_one i₀
      have hv_eig : Q.toEuclideanLin v = ‖Q‖ • v := by
        have he := Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hQ_psd.isHermitian i₀
        simpa only [RCLike.ofReal_real_eq_id, id_eq, hlam_eq] using he
      let w : EuclideanSpace ℝ (Fin n) := Lᵀ.toEuclideanLin v
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hmv : Lᵀ *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp hw0
        have hv0 : v.ofLp = 0 := by
          calc v.ofLp = ((Lᵀ)⁻¹ * Lᵀ) *ᵥ v.ofLp := by
                rw [Matrix.inv_mul_of_invertible, one_mulVec]
            _ = (Lᵀ)⁻¹ *ᵥ (Lᵀ *ᵥ v.ofLp) := by rw [← mulVec_mulVec]
            _ = 0 := by rw [hmv, mulVec_zero]
        have hv0' : v = 0 := WithLp.equiv 2 (Fin n → ℝ) |>.injective hv0
        rw [hv0', norm_zero] at hv_norm
        exact zero_ne_one hv_norm
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      have hsim : (M * P⁻¹) * Lᵀ = Lᵀ * Q := by
        calc (M * P⁻¹) * Lᵀ = M * (L⁻¹ * ((Lᵀ)⁻¹ * Lᵀ)) := by
              rw [hPinv, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = M * L⁻¹ := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]
          _ = (Lᵀ * (Lᵀ)⁻¹) * (M * L⁻¹) := by rw [Matrix.mul_inv_of_invertible, Matrix.one_mul]
          _ = Lᵀ * Q := by
              dsimp only [Q]
              rw [← Matrix.transpose_nonsing_inv, Matrix.mul_assoc, Matrix.mul_assoc]
      have hw_eig : (M * P⁻¹).toEuclideanLin w = ‖Q‖ • w := by
        dsimp [w]
        rw [← Matrix.mul_toEuclideanLin_apply, hsim, Matrix.mul_toEuclideanLin_apply, hv_eig,
          map_smul]
      have hnorm_le : ‖Q‖ * ‖w‖ ≤ ‖M * P⁻¹‖ * ‖w‖ := by
        calc ‖Q‖ * ‖w‖ = ‖‖Q‖ • w‖ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg Q)]
          _ = ‖(M * P⁻¹).toEuclideanLin w‖ := by rw [hw_eig]
          _ ≤ ‖M * P⁻¹‖ * ‖w‖ := norm_toEuclideanLin_le (M * P⁻¹) w
      exact le_of_mul_le_mul_right hnorm_le hw_pos
    let yE : EuclideanSpace ℝ (Fin n) := L.toEuclideanLin (WithLp.toLp 2 x)
    have hy_norm : ‖yE‖ ^ 2 = x ⬝ᵥ P *ᵥ x := by
      have hw : weightedNorm P (WithLp.toLp 2 x) = ‖yE‖ :=
        weightedNorm_eq_norm_toEuclideanLin hLT_L (WithLp.toLp 2 x)
      rw [← hw, weightedNorm_sq_of_posSemidef hP.posSemidef (WithLp.toLp 2 x),
        Matrix.inner_toEuclideanLin_eq_dotProduct]
    have hx_eq_Q : x ⬝ᵥ M *ᵥ x = ⟪yE, Q.toEuclideanLin yE⟫_ℝ := by
      have hLinv : L⁻¹ *ᵥ yE.ofLp = x := by
        change L⁻¹ *ᵥ (L *ᵥ x) = x
        rw [mulVec_mulVec, Matrix.inv_mul_of_invertible, one_mulVec]
      rw [Matrix.inner_toEuclideanLin_eq_dotProduct]
      change x ⬝ᵥ M *ᵥ x = yE.ofLp ⬝ᵥ ((L⁻¹)ᵀ * M * L⁻¹) *ᵥ yE.ofLp
      conv_rhs =>
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          vecMul_transpose, hLinv]
    have hQ_inner : ⟪yE, Q.toEuclideanLin yE⟫_ℝ ≤ ‖Q‖ * ‖yE‖ ^ 2 := by
      calc ⟪yE, Q.toEuclideanLin yE⟫_ℝ ≤ ‖yE‖ * ‖Q.toEuclideanLin yE‖ :=
            (abs_le.mp (abs_real_inner_le_norm yE _)).2
        _ ≤ ‖yE‖ * (‖Q‖ * ‖yE‖) :=
            mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le Q yE) (norm_nonneg _)
        _ = ‖Q‖ * ‖yE‖ ^ 2 := by ring
    have hP_nn : 0 ≤ x ⬝ᵥ P *ᵥ x := by
      simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg x
    calc x ⬝ᵥ M *ᵥ x = ⟪yE, Q.toEuclideanLin yE⟫_ℝ := hx_eq_Q
      _ ≤ ‖Q‖ * ‖yE‖ ^ 2 := hQ_inner
      _ = ‖Q‖ * (x ⬝ᵥ P *ᵥ x) := by rw [hy_norm]
      _ ≤ ‖M * P⁻¹‖ * (x ⬝ᵥ P *ᵥ x) := mul_le_mul_of_nonneg_right hQ_norm hP_nn

/-- Mode-switching jump factor `μ := max_{i,j} ‖P i * (P j)⁻¹‖` for a family of positive definite
Lyapunov matrices `P : Fin p → Matrix (Fin n) (Fin n) ℝ` (equal to `1` in degenerate empty-dimension
cases). -/
def modeJumpFactor {n p : ℕ} (P : Fin p → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : 0 < n ∧ 0 < p then
    have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp h.2
    (Finset.univ : Finset (Fin p × Fin p)).sup' Finset.univ_nonempty
      (fun q ↦ ‖P q.1 * (P q.2)⁻¹‖)
  else 1

/-- Definitional expansion of `Papers.«arxiv-2207.14767».modeJumpFactor`. -/
lemma modeJumpFactor_def {n p : ℕ} (P : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    modeJumpFactor P =
      if h : 0 < n ∧ 0 < p then
        have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp h.2
        (Finset.univ : Finset (Fin p × Fin p)).sup' Finset.univ_nonempty
          (fun q ↦ ‖P q.1 * (P q.2)⁻¹‖)
      else 1 := rfl

/-- For any positive-definite family `P`, `1 ≤ modeJumpFactor P`. -/
theorem one_le_modeJumpFactor {n p : ℕ} {P : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ i, (P i).PosDef) :
    1 ≤ modeJumpFactor P := by
  by_cases h : 0 < n ∧ 0 < p
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp h.1
    have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp h.2
    let i₀ : Fin p := ⟨0, h.2⟩
    let _ : Invertible (P i₀) := (hP i₀).isUnit.invertible
    have h1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = 1 := by
      have hdiag : (1 : Matrix (Fin n) (Fin n) ℝ) = diagonal (fun _ ↦ 1) := by
        ext i j
        by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
      rw [hdiag, l2_opNorm_diagonal]
      simp
    have hle := Finset.le_sup' (s := (Finset.univ : Finset (Fin p × Fin p)))
      (fun q ↦ ‖P q.1 * (P q.2)⁻¹‖) (Finset.mem_univ (i₀, i₀))
    rw [Matrix.mul_inv_of_invertible, h1] at hle
    rw [modeJumpFactor_def, dite_eq_left_of_eq_true (eq_true h)]
    exact hle
  · rw [modeJumpFactor_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Pairwise quadratic switching bound `x ⬝ᵥ P j *ᵥ x ≤ modeJumpFactor P * (x ⬝ᵥ P i *ᵥ x)`. -/
theorem quad_le_modeJumpFactor_mul {n p : ℕ} {P : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ k, (P k).PosDef) (i j : Fin p) (x : Fin n → ℝ) :
    x ⬝ᵥ P j *ᵥ x ≤ modeJumpFactor P * (x ⬝ᵥ P i *ᵥ x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hx0 : x = 0 := funext fun a ↦ Fin.elim0 a
    subst hx0
    simp
  · have hp : 0 < p := Fin.pos i
    have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
    have hnorm : ‖P j * (P i)⁻¹‖ ≤ modeJumpFactor P := by
      rw [modeJumpFactor_def, dite_eq_left_of_eq_true (eq_true ⟨hn, hp⟩)]
      exact Finset.le_sup' (s := (Finset.univ : Finset (Fin p × Fin p)))
        (fun q ↦ ‖P q.1 * (P q.2)⁻¹‖) (Finset.mem_univ (j, i))
    have hq := quad_le_l2OpNorm_mul_inv_mul (hP j).posSemidef (hP i) x
    have hx_nn : 0 ≤ x ⬝ᵥ P i *ᵥ x := by
      simpa only [star_trivial] using (hP i).posSemidef.dotProduct_mulVec_nonneg x
    exact hq.trans (mul_le_mul_of_nonneg_right hnorm hx_nn)

/-- Repaired trigger-step jump factor bounding `(A j + B j * K i)ᵀ * P l * (A j + B j * K i)`
relative to `P i` across all controller/plant/next-mode triples `(i, j, l)`, floored at `1`. -/
def triggerJumpFactor {n m p : ℕ}
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (K : Fin p → Matrix (Fin m) (Fin n) ℝ) (P : Fin p → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  max 1
    (if h : 0 < p then
      have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp h
      (Finset.univ : Finset (Fin p × Fin p × Fin p)).sup' Finset.univ_nonempty
        (fun t ↦
          ‖((A t.2.1 + B t.2.1 * K t.1)ᵀ * P t.2.2 * (A t.2.1 + B t.2.1 * K t.1)) * (P t.1)⁻¹‖)
    else 1)

/-- Definitional expansion of `Papers.«arxiv-2207.14767».triggerJumpFactor`. -/
lemma triggerJumpFactor_def {n m p : ℕ}
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (K : Fin p → Matrix (Fin m) (Fin n) ℝ) (P : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    triggerJumpFactor A B K P =
      max 1
        (if h : 0 < p then
          have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp h
          (Finset.univ : Finset (Fin p × Fin p × Fin p)).sup' Finset.univ_nonempty
            (fun t ↦
              ‖((A t.2.1 + B t.2.1 * K t.1)ᵀ * P t.2.2 * (A t.2.1 + B t.2.1 * K t.1)) *
                (P t.1)⁻¹‖)
        else 1) := rfl

/-- `Papers.«arxiv-2207.14767».triggerJumpFactor` is always at least `1`. -/
theorem one_le_triggerJumpFactor {n m p : ℕ}
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (K : Fin p → Matrix (Fin m) (Fin n) ℝ) (P : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    1 ≤ triggerJumpFactor A B K P :=
  le_max_left _ _

/-- One-step quadratic jump bound across a trigger step with stale gain `K i`, active plant mode
`(A j, B j)`, and post-trigger Lyapunov matrix `P l`. -/
theorem quad_trigger_le_triggerJumpFactor_mul {n m p : ℕ}
    {A : Fin p → Matrix (Fin n) (Fin n) ℝ} {B : Fin p → Matrix (Fin n) (Fin m) ℝ}
    {K : Fin p → Matrix (Fin m) (Fin n) ℝ} {P : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ r, (P r).PosDef) (i j l : Fin p) (x : Fin n → ℝ) :
    (A j *ᵥ x + B j *ᵥ (K i *ᵥ x)) ⬝ᵥ P l *ᵥ (A j *ᵥ x + B j *ᵥ (K i *ᵥ x)) ≤
      triggerJumpFactor A B K P * (x ⬝ᵥ P i *ᵥ x) := by
  have hp : 0 < p := Fin.pos i
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  let F : Matrix (Fin n) (Fin n) ℝ := A j + B j * K i
  let M : Matrix (Fin n) (Fin n) ℝ := Fᵀ * P l * F
  have hM_psd : M.PosSemidef := by
    have h1 : Fᴴ * P l * F = M := by
      simp [M, conjTranspose_eq_transpose_of_trivial]
    rw [← h1]
    exact (hP l).posSemidef.conjTranspose_mul_mul_same F
  have hnorm : ‖M * (P i)⁻¹‖ ≤ triggerJumpFactor A B K P := by
    rw [triggerJumpFactor_def, dite_eq_left_of_eq_true (eq_true hp)]
    refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_sup' (s := (Finset.univ : Finset (Fin p × Fin p × Fin p)))
      (fun t ↦
        ‖((A t.2.1 + B t.2.1 * K t.1)ᵀ * P t.2.2 * (A t.2.1 + B t.2.1 * K t.1)) * (P t.1)⁻¹‖)
      (Finset.mem_univ (i, j, l))
  have hq := quad_le_l2OpNorm_mul_inv_mul hM_psd (hP i) x
  have hx_nn : 0 ≤ x ⬝ᵥ P i *ᵥ x := by
    simpa only [star_trivial] using (hP i).posSemidef.dotProduct_mulVec_nonneg x
  have hquad :
      (A j *ᵥ x + B j *ᵥ (K i *ᵥ x)) ⬝ᵥ P l *ᵥ (A j *ᵥ x + B j *ᵥ (K i *ᵥ x)) =
        x ⬝ᵥ M *ᵥ x := by
    have hcl : A j *ᵥ x + B j *ᵥ (K i *ᵥ x) = F *ᵥ x := by
      simp [F, add_mulVec, mulVec_mulVec]
    rw [hcl]
    nth_rw 1 [← vecMul_transpose]
    rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  rw [hquad]
  exact hq.trans (mul_le_mul_of_nonneg_right hnorm hx_nn)

/-- Minimum eigenvalue `\underline{λ}` across `{P i}_{i : Fin p}` (equal to `1` in degenerate
empty-dimension cases). -/
def minEigenvalue {n p : ℕ} (P : Fin p → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : 0 < n ∧ 0 < p then
    have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp h.2
    (Finset.univ : Finset (Fin p)).inf' Finset.univ_nonempty (fun i ↦ Matrix.minEig (P i))
  else 1

/-- Definitional expansion of `Papers.«arxiv-2207.14767».minEigenvalue`. -/
lemma minEigenvalue_def {n p : ℕ} (P : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    minEigenvalue P =
      if h : 0 < n ∧ 0 < p then
        have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp h.2
        (Finset.univ : Finset (Fin p)).inf' Finset.univ_nonempty (fun i ↦ Matrix.minEig (P i))
      else 1 := rfl

/-- Maximum eigenvalue `\overline{λ}` across `{P i}_{i : Fin p}` (equal to `1` in degenerate
empty-dimension cases). -/
def maxEigenvalue {n p : ℕ} (P : Fin p → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : 0 < n ∧ 0 < p then
    have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp h.2
    (Finset.univ : Finset (Fin p)).sup' Finset.univ_nonempty (fun i ↦ ‖P i‖)
  else 1

/-- Definitional expansion of `Papers.«arxiv-2207.14767».maxEigenvalue`. -/
lemma maxEigenvalue_def {n p : ℕ} (P : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    maxEigenvalue P =
      if h : 0 < n ∧ 0 < p then
        have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp h.2
        (Finset.univ : Finset (Fin p)).sup' Finset.univ_nonempty (fun i ↦ ‖P i‖)
      else 1 := rfl

/-- Strict positivity of `Papers.«arxiv-2207.14767».minEigenvalue` for positive-definite `P`. -/
theorem minEigenvalue_pos {n p : ℕ} {P : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ i, (P i).PosDef) : 0 < minEigenvalue P := by
  by_cases h : 0 < n ∧ 0 < p
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp h.1
    have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp h.2
    rw [minEigenvalue_def, dite_eq_left_of_eq_true (eq_true h), Finset.lt_inf'_iff]
    intro i _
    exact Matrix.minEig_pos (hP i)
  · rw [minEigenvalue_def, dite_eq_right_of_eq_false (eq_false h)]
    exact one_pos

/-- Strict positivity of `Papers.«arxiv-2207.14767».maxEigenvalue` for positive-definite `P`. -/
theorem maxEigenvalue_pos {n p : ℕ} {P : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ i, (P i).PosDef) : 0 < maxEigenvalue P := by
  by_cases h : 0 < n ∧ 0 < p
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp h.1
    have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp h.2
    rw [maxEigenvalue_def, dite_eq_left_of_eq_true (eq_true h)]
    let i₀ : Fin p := ⟨0, h.2⟩
    have hpos : 0 < ‖P i₀‖ := by
      have hmin := Matrix.minEig_pos (hP i₀)
      let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, h.1⟩ (1 : ℝ)
      have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
      have h1 : Matrix.minEig (P i₀) ≤ ‖P i₀‖ := by
        calc Matrix.minEig (P i₀) = Matrix.minEig (P i₀) * ‖e‖ ^ 2 := by rw [he]; ring
          _ ≤ ⟪e, (P i₀).toEuclideanLin e⟫_ℝ :=
              Matrix.minEig_mul_norm_sq_le_inner (hP i₀).isHermitian e
          _ ≤ ‖P i₀‖ * ‖e‖ ^ 2 := by
              rw [← Matrix.weightedNorm_sq_of_posSemidef (hP i₀).posSemidef e]
              exact Matrix.weightedNorm_sq_le_l2_opNorm_mul_norm_sq (hP i₀).posSemidef e
          _ = ‖P i₀‖ := by rw [he]; ring
      exact hmin.trans_le h1
    exact hpos.trans_le (Finset.le_sup' (s := (Finset.univ : Finset (Fin p)))
      (fun i ↦ ‖P i‖) (Finset.mem_univ i₀))
  · rw [maxEigenvalue_def, dite_eq_right_of_eq_false (eq_false h)]
    exact one_pos

/-- Lower Euclidean-norm bound in terms of `Papers.«arxiv-2207.14767».minEigenvalue`. -/
theorem minEigenvalue_mul_norm_sq_le {n p : ℕ} {P : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ k, (P k).PosDef) (i : Fin p) (x : Fin n → ℝ) :
    minEigenvalue P * ‖WithLp.toLp 2 x‖ ^ 2 ≤ x ⬝ᵥ P i *ᵥ x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hx0 : x = 0 := funext fun a ↦ Fin.elim0 a
    have hnorm0 : ‖WithLp.toLp 2 x‖ = 0 := by
      rw [Subsingleton.elim (WithLp.toLp 2 x) 0, norm_zero]
    rw [hnorm0, hx0]
    simp
  · have hp_pos : 0 < p := Fin.pos i
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
    have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp_pos
    have hmin_le : minEigenvalue P ≤ Matrix.minEig (P i) := by
      rw [minEigenvalue_def, dite_eq_left_of_eq_true (eq_true ⟨hn_pos, hp_pos⟩)]
      exact Finset.inf'_le (s := (Finset.univ : Finset (Fin p)))
        (fun k ↦ Matrix.minEig (P k)) (Finset.mem_univ i)
    have hray := Matrix.minEig_mul_norm_sq_le_inner (hP i).isHermitian (WithLp.toLp 2 x)
    rw [Matrix.inner_toEuclideanLin_eq_dotProduct] at hray
    exact (mul_le_mul_of_nonneg_right hmin_le (sq_nonneg _)).trans hray

/-- Upper quadratic bound in terms of `Papers.«arxiv-2207.14767».maxEigenvalue`. -/
theorem quad_le_maxEigenvalue_mul_norm_sq {n p : ℕ} {P : Fin p → Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ k, (P k).PosDef) (i : Fin p) (x : Fin n → ℝ) :
    x ⬝ᵥ P i *ᵥ x ≤ maxEigenvalue P * ‖WithLp.toLp 2 x‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hx0 : x = 0 := funext fun a ↦ Fin.elim0 a
    have hnorm0 : ‖WithLp.toLp 2 x‖ = 0 := by
      rw [Subsingleton.elim (WithLp.toLp 2 x) 0, norm_zero]
    rw [hnorm0, hx0]
    simp
  · have hp_pos : 0 < p := Fin.pos i
    have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp_pos
    have hmax_ge : ‖P i‖ ≤ maxEigenvalue P := by
      rw [maxEigenvalue_def, dite_eq_left_of_eq_true (eq_true ⟨hn_pos, hp_pos⟩)]
      exact Finset.le_sup' (s := (Finset.univ : Finset (Fin p)))
        (fun k ↦ ‖P k‖) (Finset.mem_univ i)
    have hupper := Matrix.weightedNorm_sq_le_l2_opNorm_mul_norm_sq
      (hP i).posSemidef (WithLp.toLp 2 x)
    rw [Matrix.weightedNorm_sq_of_posSemidef (hP i).posSemidef,
      Matrix.inner_toEuclideanLin_eq_dotProduct] at hupper
    exact hupper.trans (mul_le_mul_of_nonneg_right hmax_ge (sq_nonneg _))

end JumpFactorsAndEigenvalues

end Papers.arxiv_2207_14767
