module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh, Cristian Conde, Hamid
   Reza Moradi, "Further numerical radius inequalities", arXiv:2204.12045,
   https://arxiv.org/abs/2204.12045. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.Basic

import Mathlib.Analysis.Normed.Ring.Units

/-!
# Preliminaries for Numerical Radius Inequalities (`arXiv:2204.12045`)

Block-operator norm and numerical-radius identities together with background operator norm and
numerical-radius bounds cited in Section 1 of Sababheh, Conde, and Moradi (`arXiv:2204.12045`).

## Main declarations

- `Papers.arxiv_2204_12045.opNorm_blockOp_diag_eq_max`,
  `Papers.arxiv_2204_12045.opNorm_blockOp_offDiag_eq_max`: exact operator norms of diagonal and
  off-diagonal `2 × 2` Hilbert block operators.
- `Papers.arxiv_2204_12045.numericalRadius_blockOp_offDiag_swap`,
  `Papers.arxiv_2204_12045.numericalRadius_blockOp_offDiag_neg`,
  `Papers.arxiv_2204_12045.numericalRadius_blockOp_offDiag_self_eq`,
  `Papers.arxiv_2204_12045.numericalRadius_blockOp_offDiag_le_half_add`: symmetries and bounds for
  the numerical radius of off-diagonal `2 × 2` block operators.
- `Papers.arxiv_2204_12045.opNorm_add_le_max_add_opNorm_rpow_half_mul`: Kittaneh's norm inequality
  for the sum of two positive operators.
- `Papers.arxiv_2204_12045.numericalRadius_add_adjoint_mul_le`: Fong–Holbrook bound
  `w(A B + B† A) ≤ 2 w(A) ‖B‖` (`\eqref{12}`).
- `Papers.arxiv_2204_12045.opNorm_add_le_of_isSelfAdjoint`,
  `Papers.arxiv_2204_12045.numericalRadius_add_le_abuOmar_kittaneh`: Abu-Omar–Kittaneh sum
  numerical-radius refinement.

## Source correspondence

- `main.tex` (`arXiv:2204.12045`, Section 1):
  - `\eqref{12}`: `numericalRadius_add_adjoint_mul_le`.
  - `\label{11}`: `opNorm_add_le_max_add_opNorm_rpow_half_mul`.
  - `\label{6}`: `numericalRadius_add_le_abuOmar_kittaneh`.
  - `\label{lem_block}`: `numericalRadius_blockOp_offDiag_swap`,
    `numericalRadius_blockOp_offDiag_neg`.
- Also proves the block-operator identities `numericalRadius_blockOp_offDiag_self_eq` (used in
  Theorem `\label{8}`) and `numericalRadius_blockOp_offDiag_le_half_add` (used in Corollary 2.2).

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule

namespace Papers.arxiv_2204_12045

open ContinuousLinearMap
open PaperLib.ContinuousLinearMap

/-! ### Block-Operator Norms and Off-Diagonal Numerical Radii -/

section BlockOperators

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The operator norm of a diagonal `2 × 2` block operator `[[A, 0], [0, D]]` equals
`max ‖A‖ ‖D‖`. -/
theorem opNorm_blockOp_diag_eq_max (A : E →L[ℂ] E) (D : F →L[ℂ] F) :
    ‖blockOp A (0 : F →L[ℂ] E) (0 : E →L[ℂ] F) D‖ = max ‖A‖ ‖D‖ := by
  set M : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) := blockOp A 0 0 D
  refine le_antisymm ?_ ?_
  · refine M.opNorm_le_bound (le_max_of_le_left (norm_nonneg A)) fun x ↦ ?_
    have hsq : ‖M x‖ ^ 2 ≤ (max ‖A‖ ‖D‖ * ‖x‖) ^ 2 := by
      rw [blockOp_apply, zero_apply, zero_apply, add_zero, zero_add,
        WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      have hA : ‖A x.fst‖ ^ 2 ≤ max ‖A‖ ‖D‖ ^ 2 * ‖x.fst‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((A.le_opNorm x.fst).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) 2
      have hD : ‖D x.snd‖ ^ 2 ≤ max ‖A‖ ‖D‖ ^ 2 * ‖x.snd‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((D.le_opNorm x.snd).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) 2
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_max_of_le_left (norm_nonneg A))
      (norm_nonneg x))).mp hsq
  · refine max_le ?_ ?_
    · have h := M.opNorm_blockEntry11_le
      simpa [M] using h
    · have h := M.opNorm_blockEntry22_le
      simpa [M] using h

/-- The operator norm of an off-diagonal `2 × 2` block operator `[[0, B], [C, 0]]` equals
`max ‖B‖ ‖C‖`. -/
theorem opNorm_blockOp_offDiag_eq_max (B : F →L[ℂ] E) (C : E →L[ℂ] F) :
    ‖blockOp (0 : E →L[ℂ] E) B C (0 : F →L[ℂ] F)‖ = max ‖B‖ ‖C‖ := by
  set M : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) := blockOp 0 B C 0
  refine le_antisymm ?_ ?_
  · refine M.opNorm_le_bound (le_max_of_le_left (norm_nonneg B)) fun x ↦ ?_
    have hsq : ‖M x‖ ^ 2 ≤ (max ‖B‖ ‖C‖ * ‖x‖) ^ 2 := by
      rw [blockOp_apply, zero_apply, zero_apply, zero_add, add_zero,
        WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      have hB : ‖B x.snd‖ ^ 2 ≤ max ‖B‖ ‖C‖ ^ 2 * ‖x.snd‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((B.le_opNorm x.snd).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) 2
      have hC : ‖C x.fst‖ ^ 2 ≤ max ‖B‖ ‖C‖ ^ 2 * ‖x.fst‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((C.le_opNorm x.fst).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) 2
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_max_of_le_left (norm_nonneg B))
      (norm_nonneg x))).mp hsq
  · refine max_le ?_ ?_
    · have h := M.opNorm_blockEntry12_le
      simpa [M] using h
    · have h := M.opNorm_blockEntry21_le
      simpa [M] using h

private noncomputable def swapLp2 :
    WithLp 2 (E × F) ≃ₗᵢ[ℂ] WithLp 2 (F × E) where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 ℂ (E × F)).trans
      ((LinearEquiv.prodComm ℂ E F).trans (WithLp.linearEquiv 2 ℂ (F × E)).symm)
  norm_map' x := by
    change ‖WithLp.toLp 2 (x.snd, x.fst)‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (x.snd, x.fst)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, add_comm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def mulISndLp2 :
    WithLp 2 (E × F) ≃ₗᵢ[ℂ] WithLp 2 (E × F) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 (x.fst, Complex.I • x.snd)
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (by simp) (by simp [smul_add])
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (by simp) (by simp [smul_comm c Complex.I x.snd])
      invFun := fun x ↦ WithLp.toLp 2 (x.fst, (-Complex.I) • x.snd)
      left_inv := fun x ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (by simp) (by simp [smul_smul, Complex.I_mul_I])
      right_inv := fun x ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (by simp) (by simp [smul_smul, Complex.I_mul_I]) }
  norm_map' x := by
    change ‖WithLp.toLp 2 (x.fst, Complex.I • x.snd)‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (x.fst, Complex.I • x.snd)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Complex.norm_I, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Swapping the off-diagonal blocks `X` and `Y` preserves the numerical radius of
`[[0, X], [Y, 0]]` (`\label{lem_block}`, first identity). -/
theorem numericalRadius_blockOp_offDiag_swap (X : F →L[ℂ] E) (Y : E →L[ℂ] F) :
    (blockOp (0 : E →L[ℂ] E) X Y (0 : F →L[ℂ] F)).numericalRadius =
      (blockOp (0 : F →L[ℂ] F) Y X (0 : E →L[ℂ] E)).numericalRadius := by
  let U : WithLp 2 (E × F) ≃ₗᵢ[ℂ] WithLp 2 (F × E) := swapLp2
  have hU_apply : ∀ y : WithLp 2 (E × F), U y = WithLp.toLp 2 (y.snd, y.fst) := fun _ ↦ rfl
  have hconj : ((U.symm : WithLp 2 (F × E) →L[ℂ] WithLp 2 (E × F)) ∘L
      blockOp (0 : F →L[ℂ] F) Y X (0 : E →L[ℂ] E) ∘L
      (U : WithLp 2 (E × F) →L[ℂ] WithLp 2 (F × E))) =
      blockOp (0 : E →L[ℂ] E) X Y (0 : F →L[ℂ] F) := by
    ext x
    have hinner : (blockOp (0 : F →L[ℂ] F) Y X (0 : E →L[ℂ] E)) (U x) =
        U (WithLp.toLp 2 (X x.snd, Y x.fst)) := by
      rw [hU_apply, hU_apply]
      refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp [WithLp.toLp_fst, WithLp.toLp_snd]
    change U.symm ((blockOp (0 : F →L[ℂ] F) Y X (0 : E →L[ℂ] E)) (U x)) = _
    rw [hinner, U.symm_apply_apply]
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp
  rw [← hconj]
  exact numericalRadius_linearIsometryEquiv_conj U _

/-- Negating the lower-left block `Y` preserves the numerical radius of `[[0, X], [Y, 0]]`
(`\label{lem_block}`, second identity). -/
theorem numericalRadius_blockOp_offDiag_neg (X : F →L[ℂ] E) (Y : E →L[ℂ] F) :
    (blockOp (0 : E →L[ℂ] E) X (-Y) (0 : F →L[ℂ] F)).numericalRadius =
      (blockOp (0 : E →L[ℂ] E) X Y (0 : F →L[ℂ] F)).numericalRadius := by
  let U : WithLp 2 (E × F) ≃ₗᵢ[ℂ] WithLp 2 (E × F) := mulISndLp2
  have hU_apply : ∀ y : WithLp 2 (E × F), U y = WithLp.toLp 2 (y.fst, Complex.I • y.snd) :=
    fun _ ↦ rfl
  have hconj : ((U.symm : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)) ∘L
      blockOp (0 : E →L[ℂ] E) X Y (0 : F →L[ℂ] F) ∘L
      (U : WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F))) =
      Complex.I • blockOp (0 : E →L[ℂ] E) X (-Y) (0 : F →L[ℂ] F) := by
    ext x
    have hinner : (blockOp (0 : E →L[ℂ] E) X Y (0 : F →L[ℂ] F)) (U x) =
        U (WithLp.toLp 2 (Complex.I • X x.snd, (-Complex.I) • Y x.fst)) := by
      rw [hU_apply, hU_apply]
      refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
      · simp [WithLp.toLp_fst, WithLp.toLp_snd]
      · simp [WithLp.toLp_fst, WithLp.toLp_snd, smul_smul, Complex.I_mul_I]
    change U.symm ((blockOp (0 : E →L[ℂ] E) X Y (0 : F →L[ℂ] F)) (U x)) = _
    rw [hinner, U.symm_apply_apply]
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp
  have hw := numericalRadius_linearIsometryEquiv_conj U (blockOp (0 : E →L[ℂ] E) X Y 0)
  rw [hconj, numericalRadius_smul, Complex.norm_I, one_mul] at hw
  exact hw

/-- The `2 × 2` off-diagonal block operator `[[0, X], [X, 0]]` has the same numerical radius as
`X`. -/
theorem numericalRadius_blockOp_offDiag_self_eq (X : E →L[ℂ] E) :
    (blockOp (0 : E →L[ℂ] E) X X (0 : E →L[ℂ] E)).numericalRadius = X.numericalRadius := by
  set M : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E) := blockOp 0 X X 0
  refine le_antisymm ?_ ?_
  · rw [numericalRadius_le_iff X.numericalRadius_nonneg]
    intro z hz
    have hzsq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 = 1 := by
      rw [← WithLp.prod_norm_sq_eq_of_L2, hz, one_pow]
    have hinner : (2 : ℂ) * ⟪z, M z⟫_ℂ =
        ⟪z.fst + z.snd, X (z.fst + z.snd)⟫_ℂ - ⟪z.fst - z.snd, X (z.fst - z.snd)⟫_ℂ := by
      rw [inner_blockOp_apply]
      simp only [zero_apply, inner_zero_right, zero_add, add_zero, map_add, map_sub,
        inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      ring
    have hnorm2 : 2 * ‖⟪z, M z⟫_ℂ‖ ≤ 2 * X.numericalRadius := by
      calc 2 * ‖⟪z, M z⟫_ℂ‖
          = ‖(2 : ℂ) * ⟪z, M z⟫_ℂ‖ := by rw [norm_mul, Complex.norm_ofNat]
        _ ≤ ‖⟪z.fst + z.snd, X (z.fst + z.snd)⟫_ℂ‖ +
              ‖⟪z.fst - z.snd, X (z.fst - z.snd)⟫_ℂ‖ := by
            rw [hinner]; exact norm_sub_le _ _
        _ ≤ X.numericalRadius * ‖z.fst + z.snd‖ ^ 2 + X.numericalRadius * ‖z.fst - z.snd‖ ^ 2 :=
            add_le_add (X.norm_inner_apply_self_le_numericalRadius _)
              (X.norm_inner_apply_self_le_numericalRadius _)
        _ = X.numericalRadius * (‖z.fst + z.snd‖ ^ 2 + ‖z.fst - z.snd‖ ^ 2) := by ring
        _ = 2 * X.numericalRadius := by
            rw [parallelogram_law_with_norm ℂ z.fst z.snd, hzsq]; ring
    linarith
  · rw [numericalRadius_le_iff M.numericalRadius_nonneg]
    intro u hu
    let z : WithLp 2 (E × E) := ((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (u, u)
    have hz : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg 2)),
          mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, hu]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp (by rw [hsq, one_pow])
    have hinner : ⟪z, M z⟫_ℂ = ⟪u, X u⟫_ℂ := by
      have hcoef : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) * 2 = 1 := by
        rw [← Complex.ofReal_mul, ← sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
        push_cast; ring
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_blockOp_apply]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, inner_zero_right, zero_add,
        add_zero]
      calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (⟪u, X u⟫_ℂ + ⟪u, X u⟫_ℂ))
          = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) * 2) * ⟪u, X u⟫_ℂ := by
            ring
        _ = ⟪u, X u⟫_ℂ := by rw [hcoef, one_mul]
    rw [← hinner]
    simpa [hz] using M.norm_inner_apply_self_le_numericalRadius z

/-- Numerical radius bound for `2 × 2` block-diagonal operators:
`w([[A, 0], [0, D]]) ≤ max w(A) w(D)`. -/
theorem numericalRadius_blockOp_diag_le_max (A : E →L[ℂ] E) (D : F →L[ℂ] F) :
    (blockOp A (0 : F →L[ℂ] E) (0 : E →L[ℂ] F) D).numericalRadius ≤
      max A.numericalRadius D.numericalRadius := by
  have hnn : 0 ≤ max A.numericalRadius D.numericalRadius :=
    le_max_of_le_left A.numericalRadius_nonneg
  rw [numericalRadius_le_iff hnn]
  intro z hz
  have hzsq : ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 = 1 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2, hz, one_pow]
  rw [inner_blockOp_apply]
  simp only [zero_apply, inner_zero_right, add_zero]
  calc ‖⟪z.fst, A z.fst⟫_ℂ + ⟪z.snd, D z.snd⟫_ℂ‖
      ≤ ‖⟪z.fst, A z.fst⟫_ℂ‖ + ‖⟪z.snd, D z.snd⟫_ℂ‖ := norm_add_le _ _
    _ ≤ A.numericalRadius * ‖z.fst‖ ^ 2 + D.numericalRadius * ‖z.snd‖ ^ 2 :=
        add_le_add (A.norm_inner_apply_self_le_numericalRadius _)
          (D.norm_inner_apply_self_le_numericalRadius _)
    _ ≤ max A.numericalRadius D.numericalRadius * ‖z.fst‖ ^ 2 +
          max A.numericalRadius D.numericalRadius * ‖z.snd‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    _ = max A.numericalRadius D.numericalRadius := by
        rw [← mul_add, hzsq, mul_one]

private noncomputable def hadamardLp2 :
    WithLp 2 (E × E) ≃ₗᵢ[ℂ] WithLp 2 (E × E) where
  toLinearEquiv :=
    let f : WithLp 2 (E × E) → WithLp 2 (E × E) := fun x ↦
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd)
    have h_invol : ∀ x : WithLp 2 (E × E), f (f x) = x := by
      intro x
      dsimp only [f]
      have hcoef : ((1 / Real.sqrt 2 : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (2 : ℂ)) = 1 := by
        rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
        push_cast; ring
      refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
      · change (((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2
            ((((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd)).fst +
              (((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd)).snd,
              (((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd)).fst -
              (((1 / Real.sqrt 2 : ℝ) : ℂ) •
                WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd)).snd)).fst = x.fst
        simp only [WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd,
          ← smul_add, add_add_sub_cancel, ← two_smul ℂ x.fst, smul_smul, hcoef, one_smul]
      · change (((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2
            ((((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd)).fst +
              (((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd)).snd,
              (((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd)).fst -
              (((1 / Real.sqrt 2 : ℝ) : ℂ) •
                WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd)).snd)).snd = x.snd
        simp only [WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd,
          ← smul_sub, add_sub_sub_cancel, ← two_smul ℂ x.snd, smul_smul, hcoef, one_smul]
    { toFun := f
      map_add' := fun x y ↦ by
        dsimp only [f]
        rw [← smul_add]
        congr 1
        refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
        · change (WithLp.toLp 2 ((x + y).fst + (x + y).snd, (x + y).fst - (x + y).snd)).fst =
            (WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd) +
              WithLp.toLp 2 (y.fst + y.snd, y.fst - y.snd)).fst
          simp only [WithLp.toLp_fst, WithLp.add_fst, WithLp.add_snd]; abel
        · change (WithLp.toLp 2 ((x + y).fst + (x + y).snd, (x + y).fst - (x + y).snd)).snd =
            (WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd) +
              WithLp.toLp 2 (y.fst + y.snd, y.fst - y.snd)).snd
          simp only [WithLp.toLp_snd, WithLp.add_fst, WithLp.add_snd]; abel
      map_smul' := fun c x ↦ by
        dsimp only [f]
        simp only [RingHom.id_apply]
        rw [smul_comm]
        congr 1
        refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
        · simp [smul_add]
        · simp [smul_sub]
      invFun := f
      left_inv := h_invol
      right_inv := h_invol }
  norm_map' x := by
    have hsq : ‖((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd)‖ ^ 2 =
        ‖x‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg 2)), mul_pow,
        WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      rw [parallelogram_law_with_norm ℂ x.fst x.snd, WithLp.prod_norm_sq_eq_of_L2]
      norm_num; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Hirzallah–Kittaneh–Shebrawi off-diagonal block numerical radius inequality:
`w([[0, A], [C, 0]]) ≤ (1 / 2) * (w(A + C) + w(A - C))`. -/
theorem numericalRadius_blockOp_offDiag_le_half_add (A C : E →L[ℂ] E) :
    (blockOp (0 : E →L[ℂ] E) A C (0 : E →L[ℂ] E)).numericalRadius ≤
      (1 / 2) * ((A + C).numericalRadius + (A - C).numericalRadius) := by
  let U : WithLp 2 (E × E) ≃ₗᵢ[ℂ] WithLp 2 (E × E) := hadamardLp2
  have hcoef : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
    push_cast; ring
  have hconj : ((U.symm : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)) ∘L
      blockOp (0 : E →L[ℂ] E) A C (0 : E →L[ℂ] E) ∘L
      (U : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E))) =
      (1 / 2 : ℂ) • blockOp (A + C) 0 0 (-(A + C)) +
        (1 / 2 : ℂ) • blockOp 0 (C - A) (A - C) 0 := by
    ext x
    have hUsymm : ∀ y : WithLp 2 (E × E), U.symm y = U y := fun y ↦ by
      rw [← U.symm_apply_apply (U y)]
      exact congrArg U.symm (U.left_inv y).symm
    let f : WithLp 2 (E × E) → WithLp 2 (E × E) := fun y ↦
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (y.fst + y.snd, y.fst - y.snd)
    have hU_apply : ∀ y : WithLp 2 (E × E), U y = f y := fun _ ↦ rfl
    change U.symm (blockOp (0 : E →L[ℂ] E) A C (0 : E →L[ℂ] E) (U x)) = _
    rw [hUsymm, hU_apply, hU_apply]
    dsimp only [f]
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · change (((1 / Real.sqrt 2 : ℝ) : ℂ) •
          WithLp.toLp 2
            ((blockOp (0 : E →L[ℂ] E) A C (0 : E →L[ℂ] E)
              (((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd))).fst +
            (blockOp (0 : E →L[ℂ] E) A C (0 : E →L[ℂ] E)
              (((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd))).snd,
            (blockOp (0 : E →L[ℂ] E) A C (0 : E →L[ℂ] E)
              (((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd))).fst -
            (blockOp (0 : E →L[ℂ] E) A C (0 : E →L[ℂ] E)
              (((1 / Real.sqrt 2 : ℝ) : ℂ) •
                WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd))).snd)).fst =
        (((1 / 2 : ℂ) • blockOp (A + C) 0 0 (-(A + C)) +
          (1 / 2 : ℂ) • blockOp 0 (C - A) (A - C) 0) x).fst
      simp only [blockOp_apply, zero_apply, zero_add, add_zero, WithLp.smul_fst,
        WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.add_fst, map_smul, map_add,
        map_sub, smul_add, smul_sub, smul_smul, hcoef, smul_apply, neg_apply,
        add_apply, sub_apply]
      abel
    · change (((1 / Real.sqrt 2 : ℝ) : ℂ) •
          WithLp.toLp 2
            ((blockOp (0 : E →L[ℂ] E) A C (0 : E →L[ℂ] E)
              (((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd))).fst +
            (blockOp (0 : E →L[ℂ] E) A C (0 : E →L[ℂ] E)
              (((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd))).snd,
            (blockOp (0 : E →L[ℂ] E) A C (0 : E →L[ℂ] E)
              (((1 / Real.sqrt 2 : ℝ) : ℂ) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd))).fst -
            (blockOp (0 : E →L[ℂ] E) A C (0 : E →L[ℂ] E)
              (((1 / Real.sqrt 2 : ℝ) : ℂ) •
                WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd))).snd)).snd =
        (((1 / 2 : ℂ) • blockOp (A + C) 0 0 (-(A + C)) +
          (1 / 2 : ℂ) • blockOp 0 (C - A) (A - C) 0) x).snd
      simp only [blockOp_apply, zero_apply, zero_add, add_zero, WithLp.smul_fst,
        WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.add_snd, map_smul, map_add,
        map_sub, smul_add, smul_sub, smul_neg, smul_smul, hcoef, smul_apply, neg_apply,
        add_apply, sub_apply]
      abel
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hdiag : (blockOp (A + C) 0 0 (-(A + C))).numericalRadius ≤ (A + C).numericalRadius := by
    have h := numericalRadius_blockOp_diag_le_max (A + C) (-(A + C))
    rw [numericalRadius_neg, max_self] at h
    exact h
  have hoff : (blockOp 0 (C - A) (A - C) 0).numericalRadius ≤ (A - C).numericalRadius := by
    have hneg : blockOp (0 : E →L[ℂ] E) (C - A) (A - C) 0 =
        -blockOp (0 : E →L[ℂ] E) (A - C) (C - A) 0 := by
      rw [← blockOp_neg]; simp [neg_sub]
    rw [hneg, numericalRadius_neg, ← neg_sub A C, numericalRadius_blockOp_offDiag_neg]
    exact (numericalRadius_blockOp_offDiag_self_eq (A - C)).le
  calc (blockOp (0 : E →L[ℂ] E) A C (0 : E →L[ℂ] E)).numericalRadius
      = (((U.symm : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)) ∘L
          blockOp (0 : E →L[ℂ] E) A C (0 : E →L[ℂ] E) ∘L
          (U : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)))).numericalRadius :=
        (numericalRadius_linearIsometryEquiv_conj U _).symm
    _ ≤ ((1 / 2 : ℂ) • blockOp (A + C) 0 0 (-(A + C))).numericalRadius +
          ((1 / 2 : ℂ) • blockOp 0 (C - A) (A - C) 0).numericalRadius := by
        rw [hconj]; exact numericalRadius_add_le _ _
    _ = (1 / 2) * (blockOp (A + C) 0 0 (-(A + C))).numericalRadius +
          (1 / 2) * (blockOp 0 (C - A) (A - C) 0).numericalRadius := by
        rw [numericalRadius_smul, numericalRadius_smul, hhalf]
    _ ≤ (1 / 2) * (A + C).numericalRadius + (1 / 2) * (A - C).numericalRadius := by
        gcongr
    _ = (1 / 2) * ((A + C).numericalRadius + (A - C).numericalRadius) := by ring

end BlockOperators

/-! ### Kittaneh Positive-Sum Bound and Fong–Holbrook Product-Commutator Bound -/

section PositiveAndProductBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Kittaneh's norm inequality for the sum of two positive operators:
`‖A + B‖ ≤ max ‖A‖ ‖B‖ + ‖(|A| ^ (1 / 2 : ℝ)) ∘L (|B| ^ (1 / 2 : ℝ))‖`. -/
theorem opNorm_add_le_max_add_opNorm_rpow_half_mul {A B : E →L[ℂ] E}
    (hA : A.IsPositive) (hB : B.IsPositive) :
    ‖A + B‖ ≤ max ‖A‖ ‖B‖ +
      ‖(A.modulus ^ (1 / 2 : ℝ)) ∘L (B.modulus ^ (1 / 2 : ℝ))‖ := by
  set A12 : E →L[ℂ] E := A.modulus ^ (1 / 2 : ℝ)
  set B12 : E →L[ℂ] E := B.modulus ^ (1 / 2 : ℝ)
  have hA12_sa : IsSelfAdjoint A12 := (CFC.rpow_nonneg (a := A.modulus) (y := 1 / 2)).isSelfAdjoint
  have hB12_sa : IsSelfAdjoint B12 := (CFC.rpow_nonneg (a := B.modulus) (y := 1 / 2)).isSelfAdjoint
  have hhalf : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hA12_sq : A12 ∘L A12 = A := by
    rw [← rpow_add_of_nonneg A.modulus_nonneg (by norm_num) (by norm_num), hhalf,
      CFC.rpow_one A.modulus A.modulus_nonneg, hA.modulus_eq]
  have hB12_sq : B12 ∘L B12 = B := by
    rw [← rpow_add_of_nonneg B.modulus_nonneg (by norm_num) (by norm_num), hhalf,
      CFC.rpow_one B.modulus B.modulus_nonneg, hB.modulus_eq]
  set X : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E) := blockOp A12 0 B12 0
  have hXX_star : X† ∘L X = blockOp (A + B) 0 0 0 := by
    rw [adjoint_blockOp, blockOp_comp_blockOp, blockOp_eq_iff]
    refine ⟨?_, by simp, by simp, by simp⟩
    simp only [hA12_sa.adjoint_eq, hB12_sa.adjoint_eq, hA12_sq, hB12_sq]
  have hX_starX : X ∘L X† = blockOp A 0 0 B + blockOp 0 (A12 ∘L B12) (B12 ∘L A12) 0 := by
    rw [adjoint_blockOp, blockOp_comp_blockOp, ← blockOp_add, blockOp_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [hA12_sa.adjoint_eq, hB12_sa.adjoint_eq, hA12_sq, hB12_sq]
  have hnorm_sum : ‖A + B‖ = ‖X† ∘L X‖ := by
    rw [hXX_star, opNorm_blockOp_diag_eq_max, norm_zero, max_eq_left (norm_nonneg _)]
  have hnorm_adj : ‖B12 ∘L A12‖ = ‖A12 ∘L B12‖ := by
    calc ‖B12 ∘L A12‖
        = ‖(B12 ∘L A12)†‖ := (adjoint.norm_map _).symm
      _ = ‖A12 ∘L B12‖ := by rw [adjoint_comp, hA12_sa.adjoint_eq, hB12_sa.adjoint_eq]
  have hX_star_norm : ‖X†‖ = ‖X‖ := LinearIsometryEquiv.norm_map _ _
  calc ‖A + B‖
      = ‖X† ∘L X‖ := hnorm_sum
    _ = ‖X‖ ^ 2 := by rw [norm_adjoint_comp_self, sq]
    _ = ‖X†‖ ^ 2 := by rw [hX_star_norm]
    _ = ‖X ∘L X†‖ := by
        have h := norm_adjoint_comp_self (X†)
        rw [adjoint_adjoint] at h
        rw [h, sq]
    _ ≤ ‖blockOp A 0 0 B‖ + ‖blockOp 0 (A12 ∘L B12) (B12 ∘L A12) 0‖ := by
        rw [hX_starX]; exact norm_add_le _ _
    _ = max ‖A‖ ‖B‖ + max ‖A12 ∘L B12‖ ‖B12 ∘L A12‖ := by
        rw [opNorm_blockOp_diag_eq_max, opNorm_blockOp_offDiag_eq_max]
    _ = max ‖A‖ ‖B‖ + ‖A12 ∘L B12‖ := by rw [hnorm_adj, max_self]

/-- Fong–Holbrook numerical-radius bound (`\eqref{12}`):
`w(A B + B† A) ≤ 2 w(A) ‖B‖`. -/
theorem numericalRadius_add_adjoint_mul_le (A B : E →L[ℂ] E) :
    (A ∘L B + B† ∘L A).numericalRadius ≤ 2 * A.numericalRadius * ‖B‖ := by
  by_cases hB : B = 0
  · simp [hB]
  · have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB
    have hA_nn : 0 ≤ A.numericalRadius := A.numericalRadius_nonneg
    rw [numericalRadius_le_iff (by positivity)]
    intro x hx
    let S : E →L[ℂ] E := ((‖B‖⁻¹ : ℝ) : ℂ) • B
    have hS_norm : ‖S‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hB_pos.le),
        inv_mul_cancel₀ hB_pos.ne']
    have hpol : (2 : ℂ) * ⟪x, (A ∘L S + S† ∘L A) x⟫_ℂ =
        ⟪x + S x, A (x + S x)⟫_ℂ - ⟪x - S x, A (x - S x)⟫_ℂ := by
      simp only [add_apply, comp_apply, inner_add_right, adjoint_inner_right, map_add, map_sub,
        inner_add_left, inner_sub_left, inner_sub_right]
      ring
    have hS_bound : ‖⟪x, (A ∘L S + S† ∘L A) x⟫_ℂ‖ ≤ 2 * A.numericalRadius := by
      have h2 : 2 * ‖⟪x, (A ∘L S + S† ∘L A) x⟫_ℂ‖ ≤ 4 * A.numericalRadius := by
        calc 2 * ‖⟪x, (A ∘L S + S† ∘L A) x⟫_ℂ‖
            = ‖(2 : ℂ) * ⟪x, (A ∘L S + S† ∘L A) x⟫_ℂ‖ := by rw [norm_mul, Complex.norm_ofNat]
          _ ≤ ‖⟪x + S x, A (x + S x)⟫_ℂ‖ + ‖⟪x - S x, A (x - S x)⟫_ℂ‖ := by
              rw [hpol]; exact norm_sub_le _ _
          _ ≤ A.numericalRadius * ‖x + S x‖ ^ 2 + A.numericalRadius * ‖x - S x‖ ^ 2 :=
              add_le_add (A.norm_inner_apply_self_le_numericalRadius _)
                (A.norm_inner_apply_self_le_numericalRadius _)
          _ = A.numericalRadius * (‖x + S x‖ ^ 2 + ‖x - S x‖ ^ 2) := by ring
          _ = A.numericalRadius * (2 * (‖x‖ ^ 2 + ‖S x‖ ^ 2)) := by
              rw [parallelogram_law_with_norm ℂ x (S x)]
          _ ≤ A.numericalRadius * (2 * (1 + 1)) := by
              have hSx : ‖S x‖ ^ 2 ≤ 1 := by
                have hle := (S.le_opNorm x).trans_eq (by rw [hS_norm, hx, mul_one])
                nlinarith [norm_nonneg (S x)]
              rw [hx, one_pow]
              gcongr
          _ = 4 * A.numericalRadius := by ring
      linarith
    have hscale : A ∘L B + B† ∘L A = (‖B‖ : ℂ) • (A ∘L S + S† ∘L A) := by
      have hB_eq : B = (‖B‖ : ℂ) • S := by
        simp only [S, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hB_pos.ne',
          Complex.ofReal_one, one_smul]
      conv_lhs => rw [hB_eq]
      rw [comp_smul, map_smulₛₗ, Complex.conj_ofReal, smul_comp, smul_add]
    rw [hscale, smul_apply, inner_smul_right, norm_mul, Complex.norm_real, norm_norm]
    calc ‖B‖ * ‖⟪x, (A ∘L S + S† ∘L A) x⟫_ℂ‖
        ≤ ‖B‖ * (2 * A.numericalRadius) :=
          mul_le_mul_of_nonneg_left hS_bound (norm_nonneg B)
      _ = 2 * A.numericalRadius * ‖B‖ := by ring

end PositiveAndProductBounds

/-! ### Abu-Omar–Kittaneh Numerical Radius Sum Bound -/

section AbuOmarKittaneh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma abuOmar_kittaneh_quad_identity (a b c : ℝ) (hc : 0 ≤ c) :
    let R := (1 / 2) * ((a + b) + √((a - b) ^ 2 + 4 * c))
    (R - a) * (R - b) = c := by
  intro R
  have hdisc : 0 ≤ (a - b) ^ 2 + 4 * c := by positivity
  have hsq : √((a - b) ^ 2 + 4 * c) ^ 2 = (a - b) ^ 2 + 4 * c := Real.sq_sqrt hdisc
  have hR : 2 * R - (a + b) = √((a - b) ^ 2 + 4 * c) := by dsimp [R]; ring
  have hR2 : (2 * R - (a + b)) ^ 2 = (a - b) ^ 2 + 4 * c := by rw [hR, hsq]
  linarith

private lemma abuOmar_kittaneh_mono {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂)
    (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) :
    (1 / 2) * ((a₁ + b₁) + √((a₁ - b₁) ^ 2 + 4 * c₁)) ≤
      (1 / 2) * ((a₂ + b₂) + √((a₂ - b₂) ^ 2 + 4 * c₂)) := by
  have hstep : ∀ x y z w : ℝ, 0 ≤ x → x ≤ y → 0 ≤ z → 0 ≤ w →
      x + z + √((x - z) ^ 2 + 4 * w) ≤ y + z + √((y - z) ^ 2 + 4 * w) := by
    intro x y z w hx hxy hz hw
    have hd1 : 0 ≤ (x - z) ^ 2 + 4 * w := by positivity
    have hd2 : 0 ≤ (y - z) ^ 2 + 4 * w := by positivity
    set s1 : ℝ := √((x - z) ^ 2 + 4 * w)
    set s2 : ℝ := √((y - z) ^ 2 + 4 * w)
    have hs1_nn : 0 ≤ s1 := Real.sqrt_nonneg _
    have hs2_nn : 0 ≤ s2 := Real.sqrt_nonneg _
    have hs1_sq : s1 ^ 2 = (x - z) ^ 2 + 4 * w := Real.sq_sqrt hd1
    have hs2_sq : s2 ^ 2 = (y - z) ^ 2 + 4 * w := Real.sq_sqrt hd2
    have hdiff_sq : s1 ^ 2 - s2 ^ 2 = (x - y) * (x + y - 2 * z) := by
      rw [hs1_sq, hs2_sq]; ring
    have h1 : z - x ≤ s1 := by
      have hle : -(x - z) ≤ s1 := (neg_le_abs _).trans <| by
        simpa [Real.sqrt_sq_eq_abs] using
          Real.sqrt_le_sqrt (show (x - z) ^ 2 ≤ (x - z) ^ 2 + 4 * w by linarith)
      linarith
    have h2 : z - y ≤ s2 := by
      have hle : -(y - z) ≤ s2 := (neg_le_abs _).trans <| by
        simpa [Real.sqrt_sq_eq_abs] using
          Real.sqrt_le_sqrt (show (y - z) ^ 2 ≤ (y - z) ^ 2 + 4 * w by linarith)
      linarith
    have hsum_ge : 2 * z - x - y ≤ s1 + s2 := by linarith
    have hprod : (s1 - s2) * (s1 + s2) ≤ (y - x) * (s1 + s2) := by
      have heq : (s1 - s2) * (s1 + s2) = (y - x) * (2 * z - x - y) := by
        linarith [show (s1 - s2) * (s1 + s2) = s1 ^ 2 - s2 ^ 2 by ring, hdiff_sq]
      rw [heq]
      nlinarith [sub_nonneg.mpr hxy]
    by_cases h0 : s1 + s2 = 0
    · have hs10 : s1 = 0 := by linarith
      have hs20 : s2 = 0 := by linarith
      nlinarith [sq_nonneg (x - z), sq_nonneg (y - z)]
    · have hpos : 0 < s1 + s2 := lt_of_le_of_ne (add_nonneg hs1_nn hs2_nn) (Ne.symm h0)
      have hsub : s1 - s2 ≤ y - x := le_of_mul_le_mul_right hprod hpos
      linarith
  have h1 := hstep a₁ a₂ b₁ c₁ ha₁ ha hb₁ hc₁
  have ha₂ : 0 ≤ a₂ := ha₁.trans ha
  have h2 := hstep b₁ b₂ a₂ c₁ hb₁ hb ha₂ hc₁
  have hsq_eq : (b₁ - a₂) ^ 2 + 4 * c₁ = (a₂ - b₁) ^ 2 + 4 * c₁ := by ring
  have hsq_eq2 : (b₂ - a₂) ^ 2 + 4 * c₁ = (a₂ - b₂) ^ 2 + 4 * c₁ := by ring
  rw [hsq_eq, hsq_eq2] at h2
  have h3 : √((a₂ - b₂) ^ 2 + 4 * c₁) ≤ √((a₂ - b₂) ^ 2 + 4 * c₂) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

private lemma isUnit_scalar_sub_of_norm_lt {T : E →L[ℂ] E} {r : ℝ} (hr : ‖T‖ < |r|) :
    IsUnit ((r : ℂ) • (1 : E →L[ℂ] E) - T) := by
  have hr_abs : 0 < |r| := (norm_nonneg T).trans_lt hr
  have hr_ne : (r : ℂ) ≠ 0 := by
    intro h0
    have hr0 : r = 0 := Complex.ofReal_eq_zero.mp h0
    rw [hr0, abs_zero] at hr_abs
    exact lt_irrefl 0 hr_abs
  have hlt1 : ‖((r : ℂ)⁻¹) • T‖ < 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← div_eq_inv_mul,
      div_lt_one hr_abs]
    exact hr
  have hu : IsUnit ((1 : E →L[ℂ] E) - ((r : ℂ)⁻¹) • T) := isUnit_one_sub_of_norm_lt_one hlt1
  have heq : (r : ℂ) • (1 : E →L[ℂ] E) - T =
      (algebraMap ℂ (E →L[ℂ] E) r) * ((1 : E →L[ℂ] E) - ((r : ℂ)⁻¹) • T) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub, smul_smul,
      mul_inv_cancel₀ hr_ne, one_smul]
  rw [heq]
  exact IsUnit.mul (RingHom.isUnit_map _ (Ne.isUnit hr_ne)) hu

private lemma norm_inv_scalar_sub_le {T : E →L[ℂ] E} {r : ℝ} (hr : ‖T‖ < |r|)
    (u : (E →L[ℂ] E)ˣ) (hu : (u : E →L[ℂ] E) = (r : ℂ) • (1 : E →L[ℂ] E) - T) :
    ‖((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)‖ ≤ (|r| - ‖T‖)⁻¹ := by
  set uInv : E →L[ℂ] E := ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)
  have hmul : (u : E →L[ℂ] E) * uInv = 1 := u.mul_inv
  rw [hu] at hmul
  have h1 : (r : ℂ) • uInv = 1 + T * uInv := by
    have hsub : (r : ℂ) • uInv - T * uInv = 1 := by
      simpa [sub_mul, smul_mul_assoc] using hmul
    exact sub_eq_iff_eq_add.mp hsub
  have h2 : |r| * ‖uInv‖ ≤ 1 + ‖T‖ * ‖uInv‖ := by
    have hn := congrArg norm h1
    rw [norm_smul, Complex.norm_real] at hn
    have h1_norm : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc |r| * ‖uInv‖
        = ‖1 + T * uInv‖ := hn
      _ ≤ ‖(1 : E →L[ℂ] E)‖ + ‖T * uInv‖ := norm_add_le _ _
      _ ≤ 1 + ‖T‖ * ‖uInv‖ := add_le_add h1_norm (norm_mul_le _ _)
  have hsub_pos : 0 < |r| - ‖T‖ := sub_pos.mpr hr
  have hmul_le : (|r| - ‖T‖) * ‖uInv‖ ≤ 1 := by linarith
  calc ‖uInv‖
      = (|r| - ‖T‖)⁻¹ * ((|r| - ‖T‖) * ‖uInv‖) := by
        rw [inv_mul_cancel_left₀ hsub_pos.ne']
    _ ≤ (|r| - ‖T‖)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hsub_pos.le)
    _ = (|r| - ‖T‖)⁻¹ := mul_one _

/-- Operator-norm bound for the sum of two self-adjoint operators:
`‖H + K‖ ≤ (1 / 2) * ((‖H‖ + ‖K‖) + √((‖H‖ - ‖K‖) ^ 2 + 4 * ‖H ∘L K‖))`. -/
theorem opNorm_add_le_of_isSelfAdjoint {H K : E →L[ℂ] E}
    (hH : IsSelfAdjoint H) (hK : IsSelfAdjoint K) :
    ‖H + K‖ ≤ (1 / 2) * ((‖H‖ + ‖K‖) + √((‖H‖ - ‖K‖) ^ 2 + 4 * ‖H ∘L K‖)) := by
  set R : ℝ := (1 / 2) * ((‖H‖ + ‖K‖) + √((‖H‖ - ‖K‖) ^ 2 + 4 * ‖H ∘L K‖))
  have hR_nonneg : 0 ≤ R := by
    have := Real.sqrt_nonneg ((‖H‖ - ‖K‖) ^ 2 + 4 * ‖H ∘L K‖)
    dsimp [R]; positivity
  have hH_le_R : ‖H‖ ≤ R := by
    have habs : ‖H‖ - ‖K‖ ≤ √((‖H‖ - ‖K‖) ^ 2 + 4 * ‖H ∘L K‖) :=
      (le_abs_self _).trans <| by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [norm_nonneg (H ∘L K)])
    dsimp [R]; linarith
  have hK_le_R : ‖K‖ ≤ R := by
    have habs : ‖K‖ - ‖H‖ ≤ √((‖H‖ - ‖K‖) ^ 2 + 4 * ‖H ∘L K‖) :=
      (le_abs_self _).trans <| by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [norm_nonneg (H ∘L K)])
    dsimp [R]; linarith
  have hquad : (R - ‖H‖) * (R - ‖K‖) = ‖H ∘L K‖ :=
    abuOmar_kittaneh_quad_identity ‖H‖ ‖K‖ ‖H ∘L K‖ (norm_nonneg _)
  rw [← cfc_id' ℝ (H + K) (hH.add hK)]
  refine norm_cfc_le hR_nonneg fun r hr ↦ ?_
  rw [Real.norm_eq_abs]
  by_contra hgt
  push Not at hgt
  have hH_lt : ‖H‖ < |r| := hH_le_R.trans_lt hgt
  have hK_lt : ‖K‖ < |r| := hK_le_R.trans_lt hgt
  have hr_ne : (r : ℂ) ≠ 0 := by
    intro h0
    have hr0 : r = 0 := Complex.ofReal_eq_zero.mp h0
    rw [hr0, abs_zero] at hgt
    linarith
  set rI : E →L[ℂ] E := (r : ℂ) • (1 : E →L[ℂ] E)
  obtain ⟨uA, huA⟩ := isUnit_scalar_sub_of_norm_lt (T := H) hH_lt
  set uAInv : E →L[ℂ] E := ((uA⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)
  have huA_norm : ‖uAInv‖ ≤ (|r| - ‖H‖)⁻¹ :=
    norm_inv_scalar_sub_le hH_lt uA huA
  have hcomm_uA : Commute H (uA : E →L[ℂ] E) := by
    rw [huA, Commute, SemiconjBy]
    ext x
    simp [sub_apply, smul_apply, mul_def]
  have hcomm_inv : Commute H uAInv := hcomm_uA.units_inv_right
  set W : E →L[ℂ] E := K + H ∘L uAInv ∘L K
  have hW_lt : ‖W‖ < |r| := by
    have hcomp_eq : H ∘L uAInv ∘L K = uAInv ∘L (H ∘L K) := by
      have h1 : H * uAInv = uAInv * H := hcomm_inv.eq
      rw [← mul_def, ← mul_def, ← mul_def, ← mul_def, ← mul_assoc, h1, mul_assoc]
    have hr1 : R - ‖H‖ < |r| - ‖H‖ := sub_lt_sub_right hgt ‖H‖
    have hr2 : R - ‖K‖ < |r| - ‖K‖ := sub_lt_sub_right hgt ‖K‖
    have hprod_gt : ‖H ∘L K‖ < (|r| - ‖H‖) * (|r| - ‖K‖) := by
      rw [← hquad]
      exact mul_lt_mul'' hr1 hr2 (sub_nonneg.mpr hH_le_R) (sub_nonneg.mpr hK_le_R)
    have hstep1 : ‖W‖ ≤ ‖K‖ + ‖H ∘L uAInv ∘L K‖ := norm_add_le K (H ∘L uAInv ∘L K)
    rw [hcomp_eq] at hstep1
    have hstep2 : ‖uAInv ∘L (H ∘L K)‖ ≤ ‖uAInv‖ * ‖H ∘L K‖ := opNorm_comp_le uAInv (H ∘L K)
    have hstep3 : ‖uAInv‖ * ‖H ∘L K‖ ≤ (|r| - ‖H‖)⁻¹ * ‖H ∘L K‖ :=
      mul_le_mul_of_nonneg_right huA_norm (norm_nonneg (H ∘L K))
    have hstep4 : (|r| - ‖H‖)⁻¹ * ‖H ∘L K‖ < (|r| - ‖H‖)⁻¹ * ((|r| - ‖H‖) * (|r| - ‖K‖)) :=
      mul_lt_mul_of_pos_left hprod_gt (inv_pos.mpr (sub_pos.mpr hH_lt))
    have hstep5 : (|r| - ‖H‖)⁻¹ * ((|r| - ‖H‖) * (|r| - ‖K‖)) = |r| - ‖K‖ := by
      rw [inv_mul_cancel_left₀ (sub_pos.mpr hH_lt).ne']
    linarith
  have huS : IsUnit (opSchurComplement11 uAInv (-K) (-H) (rI - K)) := by
    have hschur_eq : opSchurComplement11 uAInv (-K) (-H) (rI - K) = rI - W := by
      rw [opSchurComplement11_def]
      ext x
      simp [W, sub_eq_add_neg, add_assoc]
      abel
    rw [hschur_eq]
    exact isUnit_scalar_sub_of_norm_lt hW_lt
  have hM : IsUnit (blockOp (rI - H) (-K) (-H) (rI - K)) := by
    have hA1 : (rI - H) ∘L uAInv = 1 := by
      rw [← mul_def, ← huA]; exact uA.mul_inv
    have hA2 : uAInv ∘L (rI - H) = 1 := by
      rw [← mul_def, ← huA]; exact uA.inv_mul
    exact (isUnit_blockOp_iff_of_inverse11 (-K) (-H) (rI - K) hA1 hA2).mpr huS
  have htri : (lowerBlockShear (-1 : E →L[ℂ] E)).toContinuousLinearMap ∘L
      blockOp (rI - H) (-K) (-H) (rI - K) ∘L
      (lowerBlockShear (1 : E →L[ℂ] E)).toContinuousLinearMap =
      blockOp (rI - (H + K)) (-K) 0 rI := by
    rw [toContinuousLinearMap_lowerBlockShear, toContinuousLinearMap_lowerBlockShear,
      blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;> simp [sub_eq_add_neg] <;> abel
  have hu_tri : IsUnit (blockOp (rI - (H + K)) (-K) 0 rI) := by
    have hu1 : IsUnit (lowerBlockShear (-1 : E →L[ℂ] E)).toContinuousLinearMap :=
      ⟨(lowerBlockShear (-1 : E →L[ℂ] E)).toUnit, rfl⟩
    have hu2 : IsUnit (lowerBlockShear (1 : E →L[ℂ] E)).toContinuousLinearMap :=
      ⟨(lowerBlockShear (1 : E →L[ℂ] E)).toUnit, rfl⟩
    rw [← htri, ← mul_def, ← mul_def]
    exact (hu1.mul hM).mul hu2
  have hrI_unit : IsUnit rI := by
    rw [show rI = algebraMap ℂ (E →L[ℂ] E) r by rw [Algebra.algebraMap_eq_smul_one]]
    exact RingHom.isUnit_map _ (Ne.isUnit hr_ne)
  obtain ⟨uR, huR⟩ := hrI_unit
  set uRInv : E →L[ℂ] E := ((uR⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)
  have hD1 : rI ∘L uRInv = 1 := by
    rw [← mul_def, ← huR]; exact uR.mul_inv
  have hD2 : uRInv ∘L rI = 1 := by
    rw [← mul_def, ← huR]; exact uR.inv_mul
  have hu_final : IsUnit (rI - (H + K)) := by
    have hsc := (isUnit_blockOp_iff_of_inverse22 (rI - (H + K)) (-K) 0 hD1 hD2).mp hu_tri
    simpa [opSchurComplement22_def] using hsc
  apply hr
  rw [resolventSet, Set.mem_ofPred_eq, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
  exact hu_final

/-- Abu-Omar–Kittaneh numerical-radius sum inequality:
`w(A + B) ≤ (1 / 2) * ((w(A) + w(B)) + √((w(A) - w(B)) ^ 2 + 4 * sup_θ ‖ℜ(e^{iθ} A) ℜ(e^{iθ} B)‖))`.
-/
theorem numericalRadius_add_le_abuOmar_kittaneh (A B : E →L[ℂ] E) :
    (A + B).numericalRadius ≤
      (1 / 2) * ((A.numericalRadius + B.numericalRadius) +
        √((A.numericalRadius - B.numericalRadius) ^ 2 +
          4 * sSup (Set.range fun θ : ℝ ↦
            ‖(ℜ (Complex.exp (θ * Complex.I) • A) : E →L[ℂ] E) ∘L
              (ℜ (Complex.exp (θ * Complex.I) • B) : E →L[ℂ] E)‖))) := by
  set S : Set ℝ := Set.range fun θ : ℝ ↦
    ‖(ℜ (Complex.exp (θ * Complex.I) • A) : E →L[ℂ] E) ∘L
      (ℜ (Complex.exp (θ * Complex.I) • B) : E →L[ℂ] E)‖
  have hbdd : BddAbove S := by
    refine ⟨‖A‖ * ‖B‖, ?_⟩
    rintro _ ⟨θ, rfl⟩
    have hreA : ‖(ℜ (Complex.exp (θ * Complex.I) • A) : E →L[ℂ] E)‖ ≤ ‖A‖ := by
      have hEq : (ℜ (Complex.exp (θ * Complex.I) • A) : E →L[ℂ] E) = cartesianSlice A (-θ) := by
        rw [← realPart_exp_neg_mul_I_smul A (-θ)]; congr 2; push_cast; ring_nf
      rw [hEq]
      exact (norm_cartesianSlice_le_numericalRadius A (-θ)).trans A.numericalRadius_le_opNorm
    have hreB : ‖(ℜ (Complex.exp (θ * Complex.I) • B) : E →L[ℂ] E)‖ ≤ ‖B‖ := by
      have hEq : (ℜ (Complex.exp (θ * Complex.I) • B) : E →L[ℂ] E) = cartesianSlice B (-θ) := by
        rw [← realPart_exp_neg_mul_I_smul B (-θ)]; congr 2; push_cast; ring_nf
      rw [hEq]
      exact (norm_cartesianSlice_le_numericalRadius B (-θ)).trans B.numericalRadius_le_opNorm
    exact (opNorm_comp_le _ _).trans (mul_le_mul hreA hreB (norm_nonneg _) (norm_nonneg A))
  have hsSup_nonneg : 0 ≤ sSup S :=
    Real.sSup_nonneg (by rintro _ ⟨θ, rfl⟩; exact norm_nonneg _)
  have hA_nn : 0 ≤ A.numericalRadius := A.numericalRadius_nonneg
  have hB_nn : 0 ≤ B.numericalRadius := B.numericalRadius_nonneg
  have hsqrt_nn : 0 ≤ √((A.numericalRadius - B.numericalRadius) ^ 2 + 4 * sSup S) :=
    Real.sqrt_nonneg _
  rw [numericalRadius_eq_sSup_norm_cartesianSlice (A + B)]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨θ, rfl⟩
  dsimp only
  have hslice_add : cartesianSlice (A + B) θ =
      (ℜ (Complex.exp ((-θ : ℝ) * Complex.I) • A) : E →L[ℂ] E) +
        (ℜ (Complex.exp ((-θ : ℝ) * Complex.I) • B) : E →L[ℂ] E) := by
    rw [cartesianSlice_add, ← realPart_exp_neg_mul_I_smul A θ, ← realPart_exp_neg_mul_I_smul B θ]
    congr 2 <;> push_cast <;> ring_nf
  set H : E →L[ℂ] E := (ℜ (Complex.exp ((-θ : ℝ) * Complex.I) • A) : E →L[ℂ] E)
  set K : E →L[ℂ] E := (ℜ (Complex.exp ((-θ : ℝ) * Complex.I) • B) : E →L[ℂ] E)
  have hH_sa : IsSelfAdjoint H := (ℜ _).2
  have hK_sa : IsSelfAdjoint K := (ℜ _).2
  have hH_le : ‖H‖ ≤ A.numericalRadius := by
    have hEq : H = cartesianSlice A θ := by
      dsimp [H]; rw [← realPart_exp_neg_mul_I_smul A θ]; congr 2; push_cast; ring_nf
    rw [hEq]; exact norm_cartesianSlice_le_numericalRadius A θ
  have hK_le : ‖K‖ ≤ B.numericalRadius := by
    have hEq : K = cartesianSlice B θ := by
      dsimp [K]; rw [← realPart_exp_neg_mul_I_smul B θ]; congr 2; push_cast; ring_nf
    rw [hEq]; exact norm_cartesianSlice_le_numericalRadius B θ
  have hHK_le : ‖H ∘L K‖ ≤ sSup S :=
    le_csSup hbdd ⟨-θ, by dsimp [H, K]⟩
  rw [hslice_add]
  exact (opNorm_add_le_of_isSelfAdjoint hH_sa hK_sa).trans
    (abuOmar_kittaneh_mono (norm_nonneg H) hH_le (norm_nonneg K) hK_le (norm_nonneg _) hHK_le)

end AbuOmarKittaneh

end Papers.arxiv_2204_12045
