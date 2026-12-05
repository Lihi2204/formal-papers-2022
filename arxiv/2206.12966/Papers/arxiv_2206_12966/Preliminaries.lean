module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuad Kittaneh, Hamid Reza Moradi, Mohammad
   Sababheh, "Norm and numerical radius inequalities for operator matrices", arXiv:2206.12966,
   https://arxiv.org/abs/2206.12966. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.PDE.WaveguideScattering.CayleyImpedance
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Complex.Module

import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.Basic
import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Preliminaries: Operator Matrices, Cartesian Decompositions, and Positivity

Formalization of Section 1 (Introduction and Preliminaries) of Fuad Kittaneh, Hamid Reza Moradi,
and Mohammad Sababheh, *"Norm and numerical radius inequalities for operator matrices"*
(`arXiv:2206.12966`), proved under standard Lean axioms.

## Main declarations

* `numericalRadius_eq_half_opNorm_of_sq_eq_zero`, `numericalRadius_eq_opNorm_of_isStarNormal`:
  equality cases `w(T) = ‖T‖ / 2` when `T ^ 2 = 0` and `w(T) = ‖T‖` when `T` is normal.
* `norm_realPart_le_numericalRadius`, `norm_imaginaryPart_le_numericalRadius`:
  Cartesian part bounds `‖ℜ T‖ ≤ w(T)` and `‖ℑ T‖ ≤ w(T)`.
* `IsAccretive`, `isAccretive_iff_realPart_nonneg`, `IsAccretiveDissipative`,
  `isAccretiveDissipative_def`, `isAccretiveDissipative_iff`,
  `IsAccretiveDissipative.realPart_nonneg`, `IsAccretiveDissipative.imaginaryPart_nonneg`,
  `IsAccretiveDissipative.isAccretive`, `isAccretiveDissipative_iff_re_im_inner_nonneg`,
  `exists_isAccretiveDissipative_blockOp`:
  characterization of accretive operators (`IsAccretive T ↔ 0 ≤ ℜ T`) and definition of
  accretive-dissipative Hilbert space operators with an explicit non-self-adjoint block witness on
  `WithLp 2 (ℂ × ℂ)`.
* `isSelfAdjoint_blockEntry11_realPart`, `isSelfAdjoint_blockEntry22_realPart`,
  `isSelfAdjoint_blockEntry11_imaginaryPart`, `isSelfAdjoint_blockEntry22_imaginaryPart`,
  `blockEntry12_realPart_eq_adjoint_blockEntry21`,
  `blockEntry12_imaginaryPart_eq_adjoint_blockEntry21`,
  `blockEntry11_realPart`--`blockEntry22_imaginaryPart`,
  `blockEntry12_eq_realPart_add_I_imaginaryPart`,
  `adjoint_blockEntry21_eq_realPart_sub_I_imaginaryPart`, `blockOp_realPart_add_I_imaginaryPart`:
  `2 × 2` block Cartesian decomposition.
* `numericalRadius_blockOp_diag_le`, `numericalRadius_blockOp_offDiag_le`:
  pinching inequalities for diagonal and off-diagonal `2 × 2` block operators.
* `numericalRadius_blockOp_diag_eq_max`, `numericalRadius_blockOp_antiDiag_eq`,
  `numericalRadius_blockOp_skewAntiDiag_eq`, `max_le_numericalRadius_blockOp`,
  `numericalRadius_blockOp_le`: two-sided numerical radius bounds for `2 × 2` block operators.
* `mat2x2`, `numericalRadius_toEuclideanCLM_finTwo_real`,
  `numericalRadius_toEuclideanCLM_finTwo_complex_of_nonneg_mul`, `exists_counterexample_lemma_01`:
  exact `2 × 2` matrix numerical radius formula over `ℝ` and over `ℂ` when `0 ≤ b * c`, together
  with a complex counterexample when `b * c < 0`.
* `blockOp_nonneg_iff_norm_inner_sq_le_right`, `exists_counterexample_lemma_011`:
  corrected `2 × 2` block positivity criterion and counterexamples to both directions of the
  un-adjointed formulation.
* `nonneg_blockOp_scale`: congruence scaling of positive `2 × 2` block operators.

## Source correspondence

Cites `main.tex` (Section 1):
* Equation `\eqref{14}`: `ContinuousLinearMap.half_opNorm_le_numericalRadius` and
  `ContinuousLinearMap.numericalRadius_le_opNorm`, with equality cases
  `numericalRadius_eq_half_opNorm_of_sq_eq_zero` and `numericalRadius_eq_opNorm_of_isStarNormal`.
* Lemma `\ref{lem_shebr}`: `max_le_numericalRadius_blockOp`, `numericalRadius_blockOp_le`.
* Lemma `\ref{lem_w_diag}`: `numericalRadius_blockOp_diag_le`,
  `numericalRadius_blockOp_offDiag_le`.
* Lemma `\ref{01}`: `numericalRadius_toEuclideanCLM_finTwo_real`,
  `numericalRadius_toEuclideanCLM_finTwo_complex_of_nonneg_mul`, `exists_counterexample_lemma_01`.
* Lemma `\ref{011}`: `blockOp_nonneg_iff_norm_inner_sq_le_right`,
  `exists_counterexample_lemma_011`.
* Lemma `\ref{5}`: `nonneg_blockOp_scale`.
* Equation `\eqref{eq_real}`: `norm_realPart_le_numericalRadius`,
  `norm_imaginaryPart_le_numericalRadius`.
* Section 1 definitions (line 137): `IsAccretive` (bridged by
  `isAccretive_iff_realPart_nonneg`), `IsAccretiveDissipative`.
* Equation `\eqref{05}`: `blockEntry11_realPart`--`blockEntry22_imaginaryPart`,
  `isSelfAdjoint_blockEntry11_realPart`--`isSelfAdjoint_blockEntry22_imaginaryPart`,
  `blockEntry12_realPart_eq_adjoint_blockEntry21`,
  `blockEntry12_imaginaryPart_eq_adjoint_blockEntry21`,
  `blockEntry12_eq_realPart_add_I_imaginaryPart`,
  `adjoint_blockEntry21_eq_realPart_sub_I_imaginaryPart`.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped ComplexConjugate ComplexStarModule InnerProduct InnerProductSpace

namespace Papers.arxiv_2206_12966

/-! ### 1. Numerical Radius Equality Cases, Cartesian Bounds, and Accretive-Dissipative Operators -/

section NilpotentNumericalRadius

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- When `T ^ 2 = 0`, the lower bound `‖T‖ / 2 ≤ w(T)` is attained: `w(T) = ‖T‖ / 2`. -/
theorem numericalRadius_eq_half_opNorm_of_sq_eq_zero {T : H →L[ℂ] H} (hT : T ^ 2 = 0) :
    T.numericalRadius = ‖T‖ / 2 := by
  refine le_antisymm ?_ T.half_opNorm_le_numericalRadius
  rw [numericalRadius_le_iff (div_nonneg (norm_nonneg T) zero_le_two)]
  intro x hx
  by_cases hTx0 : T x = 0
  · rw [hTx0, inner_zero_right, norm_zero]
    positivity
  let α : ℂ := ⟪x, T x⟫_ℂ
  let z : H := T x - α • x
  have hTTx : T (T x) = 0 := by
    change (T * T) x = 0
    rw [← sq, hT, zero_apply]
  have hTz : T z = -α • T x := by
    simp only [z, map_sub, map_smul, hTTx, zero_sub, neg_smul]
  have hxz : ⟪x, z⟫_ℂ = 0 := by
    simp only [z, α, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx,
      RCLike.ofReal_one, one_pow, mul_one, sub_self]
  have hTx_eq : T x = α • x + z := by simp [z]
  have hTx_sq : ‖T x‖ ^ 2 = ‖α‖ ^ 2 + ‖z‖ ^ 2 := by
    have horth : ⟪α • x, z⟫_ℂ = 0 := by rw [inner_smul_left, hxz, mul_zero]
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (α • x) z horth
    rw [← hTx_eq, norm_smul, hx, mul_one] at hpy
    nlinarith
  let y : H := ((‖z‖ ^ 2 : ℝ) : ℂ) • x - (star α) • z
  have hTy_eq : T y = ((‖T x‖ ^ 2 : ℝ) : ℂ) • T x := by
    simp only [y, map_sub, map_smul, hTz]
    rw [smul_smul, mul_neg, neg_smul, sub_neg_eq_add, ← add_smul, mul_comm (star α) α,
      Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_add,
      add_comm (‖z‖ ^ 2), ← hTx_sq]
  have hy_sq : ‖y‖ ^ 2 = ‖z‖ ^ 2 * ‖T x‖ ^ 2 := by
    have horth : ⟪((‖z‖ ^ 2 : ℝ) : ℂ) • x, -(star α • z)⟫_ℂ = 0 := by
      rw [inner_neg_right, inner_smul_left, inner_smul_right, hxz, mul_zero, mul_zero, neg_zero]
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (((‖z‖ ^ 2 : ℝ) : ℂ) • x) (-(star α • z)) horth
    rw [← sub_eq_add_neg] at hpy
    change ‖y‖ * ‖y‖ = ‖((‖z‖ ^ 2 : ℝ) : ℂ) • x‖ * ‖((‖z‖ ^ 2 : ℝ) : ℂ) • x‖ +
      ‖-(star α • z)‖ * ‖-(star α • z)‖ at hpy
    rw [norm_neg, norm_smul, norm_smul, hx, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), norm_star] at hpy
    rw [hTx_sq]
    nlinarith
  have hy_norm : ‖y‖ = ‖z‖ * ‖T x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg y) (mul_nonneg (norm_nonneg z) (norm_nonneg (T x)))).mp ?_
    rw [hy_sq, mul_pow]
  have hTy_norm : ‖T y‖ = ‖T x‖ ^ 3 := by
    rw [hTy_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    ring
  have hbound : ‖T x‖ ^ 3 ≤ ‖T‖ * (‖z‖ * ‖T x‖) := by
    rw [← hTy_norm, ← hy_norm]
    exact T.le_opNorm y
  have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx0
  have hle_mul : ‖T x‖ ^ 2 ≤ ‖T‖ * ‖z‖ := by
    nlinarith [hbound, hTx_pos]
  have h4 : (2 * ‖α‖) ^ 2 ≤ ‖T‖ ^ 2 := by
    nlinarith [sq_nonneg (2 * ‖z‖ - ‖T‖), hTx_sq, hle_mul]
  have h2 : 2 * ‖α‖ ≤ ‖T‖ :=
    (sq_le_sq₀ (mul_nonneg zero_le_two (norm_nonneg α)) (norm_nonneg T)).mp h4
  change ‖α‖ ≤ ‖T‖ / 2
  linarith

end NilpotentNumericalRadius

section CartesianAndAccretive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- When `T` is normal (`IsStarNormal T`), the upper bound `w(T) ≤ ‖T‖` is attained:
`w(T) = ‖T‖`. -/
theorem numericalRadius_eq_opNorm_of_isStarNormal {T : H →L[ℂ] H} (hT : IsStarNormal T) :
    T.numericalRadius = ‖T‖ := by
  refine le_antisymm T.numericalRadius_le_opNorm ?_
  have hsr := congrArg ENNReal.toReal (IsStarNormal.spectralRadius_eq_nnNorm T)
  rw [ENNReal.coe_toReal, coe_nnNorm] at hsr
  exact hsr.symm.trans_le T.toReal_spectralRadius_le_numericalRadius

/-- The operator norm of the real part `ℜ T` is bounded above by the numerical radius of `T`. -/
theorem norm_realPart_le_numericalRadius (T : H →L[ℂ] H) :
    ‖(ℜ T : H →L[ℂ] H)‖ ≤ T.numericalRadius := by
  rw [← (ℜ T).2.numericalRadius_eq_opNorm, numericalRadius_le_iff T.numericalRadius_nonneg]
  intro x hx
  have h1 : ‖⟪x, T x⟫_ℂ‖ ≤ T.numericalRadius := by
    simpa [hx] using T.norm_inner_apply_self_le_numericalRadius x
  have h2 : ‖⟪T x, x⟫_ℂ‖ ≤ T.numericalRadius := by
    rwa [norm_inner_symm]
  rw [realPart_apply_coe, star_eq_adjoint, smul_apply, add_apply, ← Complex.coe_smul,
    inner_smul_right, inner_add_right, adjoint_inner_right, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]
  calc (2 : ℝ)⁻¹ * ‖⟪x, T x⟫_ℂ + ⟪T x, x⟫_ℂ‖
      ≤ (2 : ℝ)⁻¹ * (‖⟪x, T x⟫_ℂ‖ + ‖⟪T x, x⟫_ℂ‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ (2 : ℝ)⁻¹ * (T.numericalRadius + T.numericalRadius) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)
    _ = T.numericalRadius := by ring

/-- The operator norm of the imaginary part `ℑ T` is bounded above by the numerical radius of
`T`. -/
theorem norm_imaginaryPart_le_numericalRadius (T : H →L[ℂ] H) :
    ‖(ℑ T : H →L[ℂ] H)‖ ≤ T.numericalRadius := by
  rw [← (ℑ T).2.numericalRadius_eq_opNorm, numericalRadius_le_iff T.numericalRadius_nonneg]
  intro x hx
  have h1 : ‖⟪x, T x⟫_ℂ‖ ≤ T.numericalRadius := by
    simpa [hx] using T.norm_inner_apply_self_le_numericalRadius x
  have h2 : ‖⟪T x, x⟫_ℂ‖ ≤ T.numericalRadius := by
    rwa [norm_inner_symm]
  rw [imaginaryPart_apply_coe, star_eq_adjoint, smul_apply, smul_apply, sub_apply,
    inner_smul_right, ← Complex.coe_smul, inner_smul_right, inner_sub_right,
    adjoint_inner_right, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  calc (2 : ℝ)⁻¹ * ‖⟪x, T x⟫_ℂ - ⟪T x, x⟫_ℂ‖
      ≤ (2 : ℝ)⁻¹ * (‖⟪x, T x⟫_ℂ‖ + ‖⟪T x, x⟫_ℂ‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ (2 : ℝ)⁻¹ * (T.numericalRadius + T.numericalRadius) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)
    _ = T.numericalRadius := by ring

/-- A bounded complex-linear operator `T : H →L[ℂ] H` is *accretive-dissipative* if both its
real and imaginary parts are positive in the Loewner order (`0 ≤ ℜ T` and `0 ≤ ℑ T`). -/
def IsAccretiveDissipative (T : H →L[ℂ] H) : Prop :=
  0 ≤ (ℜ T : H →L[ℂ] H) ∧ 0 ≤ (ℑ T : H →L[ℂ] H)

/-- Definitional equality for `IsAccretiveDissipative`. -/
theorem isAccretiveDissipative_def (T : H →L[ℂ] H) :
    IsAccretiveDissipative T = (0 ≤ (ℜ T : H →L[ℂ] H) ∧ 0 ≤ (ℑ T : H →L[ℂ] H)) := rfl

/-- Characterization of `IsAccretiveDissipative` in terms of Loewner positivity of `ℜ T` and
`ℑ T`. -/
@[simp, grind =] theorem isAccretiveDissipative_iff (T : H →L[ℂ] H) :
    IsAccretiveDissipative T ↔ 0 ≤ (ℜ T : H →L[ℂ] H) ∧ 0 ≤ (ℑ T : H →L[ℂ] H) := Iff.rfl

/-- The real part of an accretive-dissipative operator is positive in the Loewner order. -/
theorem IsAccretiveDissipative.realPart_nonneg {T : H →L[ℂ] H} (hT : IsAccretiveDissipative T) :
    0 ≤ (ℜ T : H →L[ℂ] H) :=
  hT.1

/-- The imaginary part of an accretive-dissipative operator is positive in the Loewner order. -/
theorem IsAccretiveDissipative.imaginaryPart_nonneg {T : H →L[ℂ] H}
    (hT : IsAccretiveDissipative T) :
    0 ≤ (ℑ T : H →L[ℂ] H) :=
  hT.2

private lemma re_realPart_inner_eq (T : H →L[ℂ] H) (x : H) :
    RCLike.re ⟪(ℜ T : H →L[ℂ] H) x, x⟫_ℂ = (⟪x, T x⟫_ℂ).re := by
  have hsym : (⟪T x, x⟫_ℂ).re = (⟪x, T x⟫_ℂ).re := by
    simpa using inner_re_symm (𝕜 := ℂ) (T x) x
  rw [realPart_apply_coe, star_eq_adjoint, smul_apply, add_apply, ← Complex.coe_smul,
    inner_smul_left, Complex.conj_ofReal, inner_add_left, adjoint_inner_left]
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.add_re]
  rw [hsym]
  ring

private lemma re_imaginaryPart_inner_eq (T : H →L[ℂ] H) (x : H) :
    RCLike.re ⟪(ℑ T : H →L[ℂ] H) x, x⟫_ℂ = (⟪x, T x⟫_ℂ).im := by
  have hconj : ⟪T x, x⟫_ℂ = conj ⟪x, T x⟫_ℂ := (inner_conj_symm (T x) x).symm
  rw [imaginaryPart_apply_coe, star_eq_adjoint, smul_apply, smul_apply, sub_apply,
    inner_smul_left, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, map_neg,
    Complex.conj_I, neg_neg, inner_sub_left, adjoint_inner_left, hconj, RCLike.re_to_complex]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub,
    Complex.im_ofReal_mul, Complex.sub_im, Complex.conj_im]
  ring

/-- A bounded complex-linear operator `T : H →L[ℂ] H` is *accretive* if `0 ≤ (⟪x, T x⟫_ℂ).re`
for all `x : H` (equivalently `0 ≤ ℜ T`). -/
def IsAccretive (T : H →L[ℂ] H) : Prop :=
  ∀ x : H, 0 ≤ (⟪x, T x⟫_ℂ).re

/-- A complex Hilbert space operator `T` is accretive (`IsAccretive T`) if and
only if its real part `ℜ T` is positive in the Loewner order. -/
theorem isAccretive_iff_realPart_nonneg (T : H →L[ℂ] H) :
    IsAccretive T ↔ 0 ≤ (ℜ T : H →L[ℂ] H) := by
  have hsa : IsSelfAdjoint (ℜ T : H →L[ℂ] H) := (ℜ T).2
  rw [nonneg_iff_isPositive, isPositive_def', and_iff_right hsa]
  refine forall_congr' fun x ↦ ?_
  change (0 ≤ (⟪x, T x⟫_ℂ).re) ↔ 0 ≤ RCLike.re ⟪(ℜ T : H →L[ℂ] H) x, x⟫_ℂ
  rw [re_realPart_inner_eq]

/-- Every accretive-dissipative operator is accretive (`IsAccretive`). -/
theorem IsAccretiveDissipative.isAccretive {T : H →L[ℂ] H}
    (hT : IsAccretiveDissipative T) : IsAccretive T :=
  (isAccretive_iff_realPart_nonneg T).mpr hT.1

/-- An operator `T` is accretive-dissipative if and only if both `(⟪x, T x⟫_ℂ).re` and
`(⟪x, T x⟫_ℂ).im` are nonnegative for all `x`. -/
theorem isAccretiveDissipative_iff_re_im_inner_nonneg (T : H →L[ℂ] H) :
    IsAccretiveDissipative T ↔ ∀ x : H, 0 ≤ (⟪x, T x⟫_ℂ).re ∧ 0 ≤ (⟪x, T x⟫_ℂ).im := by
  have hre : IsSelfAdjoint (ℜ T : H →L[ℂ] H) := (ℜ T).2
  have him : IsSelfAdjoint (ℑ T : H →L[ℂ] H) := (ℑ T).2
  rw [isAccretiveDissipative_iff, nonneg_iff_isPositive, nonneg_iff_isPositive, isPositive_def',
    isPositive_def', and_iff_right hre, and_iff_right him, ← forall_and]
  refine forall_congr' fun x ↦ ?_
  change (0 ≤ RCLike.re ⟪(ℜ T : H →L[ℂ] H) x, x⟫_ℂ ∧
      0 ≤ RCLike.re ⟪(ℑ T : H →L[ℂ] H) x, x⟫_ℂ) ↔
    0 ≤ (⟪x, T x⟫_ℂ).re ∧ 0 ≤ (⟪x, T x⟫_ℂ).im
  rw [re_realPart_inner_eq, re_imaginaryPart_inner_eq]

/-- Non-degenerate witness on `WithLp 2 (ℂ × ℂ)`: the `2 × 2` block operator with diagonal
entries `1 + I` and off-diagonal entries `1 - I` is nonzero, non-self-adjoint, and
accretive-dissipative. -/
theorem exists_isAccretiveDissipative_blockOp :
    ∃ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ),
      T ≠ 0 ∧ ¬ IsSelfAdjoint T ∧ IsAccretiveDissipative T := by
  let a : ℂ →L[ℂ] ℂ := (1 + Complex.I) • (1 : ℂ →L[ℂ] ℂ)
  let b : ℂ →L[ℂ] ℂ := (1 - Complex.I) • (1 : ℂ →L[ℂ] ℂ)
  let T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) := blockOp a b b a
  have hT_ne : T ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : WithLp 2 (ℂ × ℂ) ↦ z.fst)
      (DFunLike.congr_fun h0 (WithLp.toLp 2 (1, 0)))
    simp only [T, a, b, blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, smul_apply,
      one_apply_eq_self, smul_eq_mul, mul_one, mul_zero, add_zero, zero_apply] at h1
    have hre := congrArg Complex.re h1
    norm_num at hre
  have hT_nsa : ¬ IsSelfAdjoint T := by
    intro hsa
    have h1 := congrArg (fun z : WithLp 2 (ℂ × ℂ) ↦ z.fst)
      (DFunLike.congr_fun hsa.adjoint_eq (WithLp.toLp 2 (1, 0)))
    simp only [T, a, b, adjoint_blockOp, blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      map_smulₛₗ, adjoint_one, smul_apply, one_apply_eq_self, smul_eq_mul, mul_one, mul_zero,
      add_zero] at h1
    have him := congrArg Complex.im h1
    norm_num at him
  refine ⟨T, hT_ne, hT_nsa, (isAccretiveDissipative_iff_re_im_inner_nonneg T).mpr fun x ↦ ?_⟩
  have hquad : ⟪x, T x⟫_ℂ =
      ((‖x.fst + x.snd‖ ^ 2 : ℝ) : ℂ) + Complex.I * ((‖x.fst - x.snd‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_blockOp_apply]
    simp only [a, b, smul_apply, one_apply_eq_self, RCLike.inner_apply, smul_eq_mul]
    have hnormSq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z := by
      rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    rw [hnormSq (x.fst + x.snd), hnormSq (x.fst - x.snd)]
    simp only [map_add, map_sub]
    ring
  rw [hquad]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    one_mul, zero_add]
  exact ⟨sq_nonneg _, sq_nonneg _⟩

end CartesianAndAccretive

/-! ### 2. Block Cartesian Decomposition -/

section BlockCartesianHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma blockEntry11_add (S T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (S + T).blockEntry11 = S.blockEntry11 + T.blockEntry11 := by
  ext; simp [blockEntry11_apply]

private lemma blockEntry12_add (S T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (S + T).blockEntry12 = S.blockEntry12 + T.blockEntry12 := by
  ext; simp [blockEntry12_apply]

private lemma blockEntry21_add (S T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (S + T).blockEntry21 = S.blockEntry21 + T.blockEntry21 := by
  ext; simp [blockEntry21_apply]

private lemma blockEntry22_add (S T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (S + T).blockEntry22 = S.blockEntry22 + T.blockEntry22 := by
  ext; simp [blockEntry22_apply]

private lemma blockEntry11_smul_real (r : ℝ)
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (r • T).blockEntry11 = r • T.blockEntry11 := by
  ext; simp [blockEntry11_apply]

private lemma blockEntry12_smul_real (r : ℝ)
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (r • T).blockEntry12 = r • T.blockEntry12 := by
  ext; simp [blockEntry12_apply]

private lemma blockEntry21_smul_real (r : ℝ)
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (r • T).blockEntry21 = r • T.blockEntry21 := by
  ext; simp [blockEntry21_apply]

private lemma blockEntry22_smul_real (r : ℝ)
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (r • T).blockEntry22 = r • T.blockEntry22 := by
  ext; simp [blockEntry22_apply]

private lemma blockEntry11_smul_complex (c : ℂ)
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (c • T).blockEntry11 = c • T.blockEntry11 := by
  ext; simp [blockEntry11_apply]

private lemma blockEntry12_smul_complex (c : ℂ)
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (c • T).blockEntry12 = c • T.blockEntry12 := by
  ext; simp [blockEntry12_apply]

private lemma blockEntry21_smul_complex (c : ℂ)
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (c • T).blockEntry21 = c • T.blockEntry21 := by
  ext; simp [blockEntry21_apply]

private lemma blockEntry22_smul_complex (c : ℂ)
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (c • T).blockEntry22 = c • T.blockEntry22 := by
  ext; simp [blockEntry22_apply]

end BlockCartesianHelpers

section BlockCartesian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma blockEntry11_adjoint (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (T†).blockEntry11 = (T.blockEntry11)† := by
  conv_lhs => rw [← blockOp_blockEntries T, adjoint_blockOp]
  simp

private lemma blockEntry12_adjoint (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (T†).blockEntry12 = (T.blockEntry21)† := by
  conv_lhs => rw [← blockOp_blockEntries T, adjoint_blockOp]
  simp

private lemma blockEntry21_adjoint (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (T†).blockEntry21 = (T.blockEntry12)† := by
  conv_lhs => rw [← blockOp_blockEntries T, adjoint_blockOp]
  simp

private lemma blockEntry22_adjoint (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (T†).blockEntry22 = (T.blockEntry22)† := by
  conv_lhs => rw [← blockOp_blockEntries T, adjoint_blockOp]
  simp

/-- The `(1, 1)` block of `ℜ T` is self-adjoint. -/
theorem isSelfAdjoint_blockEntry11_realPart (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    IsSelfAdjoint (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11 := by
  have hsa : IsSelfAdjoint (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) := (ℜ T).2
  rw [← blockOp_blockEntries (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)),
    isSelfAdjoint_blockOp_iff] at hsa
  exact hsa.1

/-- The `(2, 2)` block of `ℜ T` is self-adjoint. -/
theorem isSelfAdjoint_blockEntry22_realPart (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    IsSelfAdjoint (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22 := by
  have hsa : IsSelfAdjoint (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) := (ℜ T).2
  rw [← blockOp_blockEntries (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)),
    isSelfAdjoint_blockOp_iff] at hsa
  exact hsa.2.1

/-- The `(1, 1)` block of `ℑ T` is self-adjoint. -/
theorem isSelfAdjoint_blockEntry11_imaginaryPart (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    IsSelfAdjoint (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11 := by
  have hsa : IsSelfAdjoint (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) := (ℑ T).2
  rw [← blockOp_blockEntries (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)),
    isSelfAdjoint_blockOp_iff] at hsa
  exact hsa.1

/-- The `(2, 2)` block of `ℑ T` is self-adjoint. -/
theorem isSelfAdjoint_blockEntry22_imaginaryPart (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    IsSelfAdjoint (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22 := by
  have hsa : IsSelfAdjoint (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) := (ℑ T).2
  rw [← blockOp_blockEntries (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)),
    isSelfAdjoint_blockOp_iff] at hsa
  exact hsa.2.1

/-- The `(1, 2)` block of `ℜ T` equals the adjoint of the `(2, 1)` block of `ℜ T`. -/
theorem blockEntry12_realPart_eq_adjoint_blockEntry21
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12 =
      ((ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry21)† := by
  have hsa : IsSelfAdjoint (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) := (ℜ T).2
  rw [← blockOp_blockEntries (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)),
    isSelfAdjoint_blockOp_iff] at hsa
  exact hsa.2.2

/-- The `(1, 2)` block of `ℑ T` equals the adjoint of the `(2, 1)` block of `ℑ T`. -/
theorem blockEntry12_imaginaryPart_eq_adjoint_blockEntry21
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12 =
      ((ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry21)† := by
  have hsa : IsSelfAdjoint (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) := (ℑ T).2
  rw [← blockOp_blockEntries (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)),
    isSelfAdjoint_blockOp_iff] at hsa
  exact hsa.2.2

/-- The `(1, 1)` block of `ℜ T` is `ℜ (T.blockEntry11)`. -/
theorem blockEntry11_realPart (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11 =
      (ℜ T.blockEntry11 : H →L[ℂ] H) := by
  rw [realPart_apply_coe, star_eq_adjoint, blockEntry11_smul_real, blockEntry11_add,
    blockEntry11_adjoint, realPart_apply_coe, star_eq_adjoint]

/-- The `(2, 2)` block of `ℜ T` is `ℜ (T.blockEntry22)`. -/
theorem blockEntry22_realPart (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22 =
      (ℜ T.blockEntry22 : H →L[ℂ] H) := by
  rw [realPart_apply_coe, star_eq_adjoint, blockEntry22_smul_real, blockEntry22_add,
    blockEntry22_adjoint, realPart_apply_coe, star_eq_adjoint]

/-- Formula for the `(1, 2)` block of `ℜ T`. -/
theorem blockEntry12_realPart (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12 =
      (2 : ℝ)⁻¹ • (T.blockEntry12 + (T.blockEntry21)†) := by
  rw [realPart_apply_coe, star_eq_adjoint, blockEntry12_smul_real, blockEntry12_add,
    blockEntry12_adjoint]

/-- Formula for the `(2, 1)` block of `ℜ T`. -/
theorem blockEntry21_realPart (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry21 =
      (2 : ℝ)⁻¹ • (T.blockEntry21 + (T.blockEntry12)†) := by
  rw [realPart_apply_coe, star_eq_adjoint, blockEntry21_smul_real, blockEntry21_add,
    blockEntry21_adjoint]

/-- The `(1, 1)` block of `ℑ T` is `ℑ (T.blockEntry11)`. -/
theorem blockEntry11_imaginaryPart (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11 =
      (ℑ T.blockEntry11 : H →L[ℂ] H) := by
  rw [imaginaryPart_apply_coe, star_eq_adjoint, blockEntry11_smul_complex,
    blockEntry11_smul_real, sub_eq_add_neg, blockEntry11_add,
    show (-T†).blockEntry11 = -(T†).blockEntry11 by ext; simp [blockEntry11_apply],
    blockEntry11_adjoint, ← sub_eq_add_neg, imaginaryPart_apply_coe, star_eq_adjoint]

/-- The `(2, 2)` block of `ℑ T` is `ℑ (T.blockEntry22)`. -/
theorem blockEntry22_imaginaryPart (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22 =
      (ℑ T.blockEntry22 : H →L[ℂ] H) := by
  rw [imaginaryPart_apply_coe, star_eq_adjoint, blockEntry22_smul_complex,
    blockEntry22_smul_real, sub_eq_add_neg, blockEntry22_add,
    show (-T†).blockEntry22 = -(T†).blockEntry22 by ext; simp [blockEntry22_apply],
    blockEntry22_adjoint, ← sub_eq_add_neg, imaginaryPart_apply_coe, star_eq_adjoint]

/-- Formula for the `(1, 2)` block of `ℑ T`. -/
theorem blockEntry12_imaginaryPart (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12 =
      -Complex.I • (2 : ℝ)⁻¹ • (T.blockEntry12 - (T.blockEntry21)†) := by
  rw [imaginaryPart_apply_coe, star_eq_adjoint, blockEntry12_smul_complex,
    blockEntry12_smul_real, sub_eq_add_neg, blockEntry12_add,
    show (-T†).blockEntry12 = -(T†).blockEntry12 by ext; simp [blockEntry12_apply],
    blockEntry12_adjoint, ← sub_eq_add_neg]

/-- Formula for the `(2, 1)` block of `ℑ T`. -/
theorem blockEntry21_imaginaryPart (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry21 =
      -Complex.I • (2 : ℝ)⁻¹ • (T.blockEntry21 - (T.blockEntry12)†) := by
  rw [imaginaryPart_apply_coe, star_eq_adjoint, blockEntry21_smul_complex,
    blockEntry21_smul_real, sub_eq_add_neg, blockEntry21_add,
    show (-T†).blockEntry21 = -(T†).blockEntry21 by ext; simp [blockEntry21_apply],
    blockEntry21_adjoint, ← sub_eq_add_neg]

/-- Cartesian decomposition of the `(1, 2)` block entry:
`T.blockEntry12 = (ℜ T).blockEntry12 + Complex.I • (ℑ T).blockEntry12`. -/
theorem blockEntry12_eq_realPart_add_I_imaginaryPart
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    T.blockEntry12 = (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12 +
      Complex.I • (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12 := by
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart T]
  rw [blockEntry12_add, blockEntry12_smul_complex]

/-- Cartesian decomposition of the `(2, 1)` block entry's adjoint:
`(T.blockEntry21)† = (ℜ T).blockEntry12 - Complex.I • (ℑ T).blockEntry12`. -/
theorem adjoint_blockEntry21_eq_realPart_sub_I_imaginaryPart
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (T.blockEntry21)† = (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12 -
      Complex.I • (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12 := by
  have h21 : T.blockEntry21 =
      (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry21 +
        Complex.I • (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry21 := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart T]
    rw [blockEntry21_add, blockEntry21_smul_complex]
  rw [h21, map_add, map_smulₛₗ, Complex.conj_I, neg_smul, ← sub_eq_add_neg,
    ← blockEntry12_realPart_eq_adjoint_blockEntry21 T,
    ← blockEntry12_imaginaryPart_eq_adjoint_blockEntry21 T]

/-- Full `2 × 2` block Cartesian decomposition of `T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)`. -/
theorem blockOp_realPart_add_I_imaginaryPart (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    T = blockOp (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11
          (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12
          ((ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12†)
          (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22 +
        Complex.I • blockOp (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11
          (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12
          ((ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12†)
          (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22 := by
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart T]
  have hre : (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry21 =
      ((ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12)† := by
    rw [blockEntry12_realPart_eq_adjoint_blockEntry21 T, adjoint_adjoint]
  have him : (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry21 =
      ((ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12)† := by
    rw [blockEntry12_imaginaryPart_eq_adjoint_blockEntry21 T, adjoint_adjoint]
  congr 1
  · conv_lhs => rw [← blockOp_blockEntries (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)), hre]
  · congr 1
    conv_lhs => rw [← blockOp_blockEntries (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)), him]

end BlockCartesian

/-! ### 3. Pinching and Two-Sided Numerical Radius Inequalities for Block Operators -/

section BlockNumericalRadius

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def signFlipIso : WithLp 2 (H × H) ≃ₗᵢ[ℂ] WithLp 2 (H × H) where
  toFun x := WithLp.toLp 2 (x.fst, -x.snd)
  invFun x := WithLp.toLp 2 (x.fst, -x.snd)
  left_inv x := WithLp.ofLp_injective 2 <| Prod.ext rfl (neg_neg x.snd)
  right_inv x := WithLp.ofLp_injective 2 <| Prod.ext rfl (neg_neg x.snd)
  map_add' x y := WithLp.ofLp_injective 2 <| Prod.ext rfl (neg_add x.snd y.snd)
  map_smul' c x := WithLp.ofLp_injective 2 <| Prod.ext rfl (smul_neg c x.snd).symm
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp

private lemma signFlipIso_apply (x : WithLp 2 (H × H)) :
    signFlipIso x = WithLp.toLp 2 (x.fst, -x.snd) := rfl

private lemma signFlipIso_symm_apply (x : WithLp 2 (H × H)) :
    (signFlipIso (H := H)).symm x = WithLp.toLp 2 (x.fst, -x.snd) := rfl

private lemma signFlipIso_conj_blockOp (A₁ A₂ A₃ A₄ : H →L[ℂ] H) :
    (((signFlipIso (H := H)).symm : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ∘L
        blockOp A₁ A₂ A₃ A₄ ∘L
        (signFlipIso (H := H) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))) =
      blockOp A₁ (-A₂) (-A₃) A₄ := by
  ext x
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp [signFlipIso_apply, signFlipIso_symm_apply, blockOp_apply]
  · simp [signFlipIso_apply, signFlipIso_symm_apply, blockOp_apply, add_comm]

/-- Diagonal pinching inequality for the numerical radius of a `2 × 2` block operator:
`w(blockOp A₁ 0 0 A₄) ≤ w(blockOp A₁ A₂ A₃ A₄)`. -/
theorem numericalRadius_blockOp_diag_le (A₁ A₂ A₃ A₄ : H →L[ℂ] H) :
    (blockOp A₁ 0 0 A₄).numericalRadius ≤ (blockOp A₁ A₂ A₃ A₄).numericalRadius := by
  let T := blockOp A₁ A₂ A₃ A₄
  let S := ((signFlipIso (H := H)).symm : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ∘L
    T ∘L (signFlipIso (H := H) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
  have hS : S.numericalRadius = T.numericalRadius :=
    numericalRadius_linearIsometryEquiv_conj (signFlipIso (H := H)) T
  have hdiag : blockOp A₁ 0 0 A₄ = (2 : ℂ)⁻¹ • (T + S) := by
    rw [show S = blockOp A₁ (-A₂) (-A₃) A₄ from signFlipIso_conj_blockOp A₁ A₂ A₃ A₄]
    ext x
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · change A₁ x.fst + 0 = (2 : ℂ)⁻¹ • ((A₁ x.fst + A₂ x.snd) + (A₁ x.fst + -A₂ x.snd))
      rw [add_zero, show (A₁ x.fst + A₂ x.snd) + (A₁ x.fst + -A₂ x.snd) = (2 : ℂ) • A₁ x.fst by
        rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    · change 0 + A₄ x.snd = (2 : ℂ)⁻¹ • ((A₃ x.fst + A₄ x.snd) + (-A₃ x.fst + A₄ x.snd))
      rw [zero_add, show (A₃ x.fst + A₄ x.snd) + (-A₃ x.fst + A₄ x.snd) = (2 : ℂ) • A₄ x.snd by
        rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  rw [hdiag, numericalRadius_smul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
  have hadd := numericalRadius_add_le T S
  rw [hS] at hadd
  linarith

/-- Off-diagonal pinching inequality for the numerical radius of a `2 × 2` block operator:
`w(blockOp 0 A₂ A₃ 0) ≤ w(blockOp A₁ A₂ A₃ A₄)`. -/
theorem numericalRadius_blockOp_offDiag_le (A₁ A₂ A₃ A₄ : H →L[ℂ] H) :
    (blockOp 0 A₂ A₃ 0).numericalRadius ≤ (blockOp A₁ A₂ A₃ A₄).numericalRadius := by
  let T := blockOp A₁ A₂ A₃ A₄
  let S := ((signFlipIso (H := H)).symm : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ∘L
    T ∘L (signFlipIso (H := H) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
  have hS : S.numericalRadius = T.numericalRadius :=
    numericalRadius_linearIsometryEquiv_conj (signFlipIso (H := H)) T
  have hoff : blockOp 0 A₂ A₃ 0 = (2 : ℂ)⁻¹ • (T + (-S)) := by
    rw [show S = blockOp A₁ (-A₂) (-A₃) A₄ from signFlipIso_conj_blockOp A₁ A₂ A₃ A₄]
    ext x
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · change 0 + A₂ x.snd = (2 : ℂ)⁻¹ • ((A₁ x.fst + A₂ x.snd) + -(A₁ x.fst + -A₂ x.snd))
      rw [zero_add, show (A₁ x.fst + A₂ x.snd) + -(A₁ x.fst + -A₂ x.snd) =
        (2 : ℂ) • A₂ x.snd by rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ (by norm_num),
        one_smul]
    · change A₃ x.fst + 0 = (2 : ℂ)⁻¹ • ((A₃ x.fst + A₄ x.snd) + -(-A₃ x.fst + A₄ x.snd))
      rw [add_zero, show (A₃ x.fst + A₄ x.snd) + -(-A₃ x.fst + A₄ x.snd) =
        (2 : ℂ) • A₃ x.fst by rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ (by norm_num),
        one_smul]
  rw [hoff, numericalRadius_smul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
  have hadd := numericalRadius_add_le T (-S)
  rw [numericalRadius_neg, hS] at hadd
  linarith

/-- The numerical radius of a block-diagonal operator `blockOp X 0 0 W` equals
`max X.numericalRadius W.numericalRadius`. -/
theorem numericalRadius_blockOp_diag_eq_max (X W : H →L[ℂ] H) :
    (blockOp X 0 0 W).numericalRadius = max X.numericalRadius W.numericalRadius := by
  refine le_antisymm ?_ ?_
  · rw [numericalRadius_le_iff (le_max_of_le_left X.numericalRadius_nonneg)]
    intro v hv
    have hvsq : ‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2 = 1 := by
      rw [← WithLp.prod_norm_sq_eq_of_L2, hv, one_pow]
    have hinner : ⟪v, blockOp X 0 0 W v⟫_ℂ = ⟪v.fst, X v.fst⟫_ℂ + ⟪v.snd, W v.snd⟫_ℂ := by
      rw [inner_blockOp_apply]; simp
    calc ‖⟪v, blockOp X 0 0 W v⟫_ℂ‖
        ≤ ‖⟪v.fst, X v.fst⟫_ℂ‖ + ‖⟪v.snd, W v.snd⟫_ℂ‖ := by
          rw [hinner]; exact norm_add_le _ _
      _ ≤ X.numericalRadius * ‖v.fst‖ ^ 2 + W.numericalRadius * ‖v.snd‖ ^ 2 :=
          add_le_add (X.norm_inner_apply_self_le_numericalRadius v.fst)
            (W.norm_inner_apply_self_le_numericalRadius v.snd)
      _ ≤ max X.numericalRadius W.numericalRadius * ‖v.fst‖ ^ 2 +
            max X.numericalRadius W.numericalRadius * ‖v.snd‖ ^ 2 := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max X.numericalRadius W.numericalRadius := by
          rw [← mul_add, hvsq, mul_one]
  · refine max_le ?_ ?_
    · rw [numericalRadius_le_iff (blockOp X 0 0 W).numericalRadius_nonneg]
      intro x hx
      let v : WithLp 2 (H × H) := WithLp.inlLi 2 ℂ H H x
      have hv : ‖v‖ = 1 := by simpa [v] using hx
      have hinner : ⟪v, blockOp X 0 0 W v⟫_ℂ = ⟪x, X x⟫_ℂ := by
        rw [inner_blockOp_apply]
        simp [v]
      have hq := (blockOp X 0 0 W).norm_inner_apply_self_le_numericalRadius v
      rwa [hv, one_pow, mul_one, hinner] at hq
    · rw [numericalRadius_le_iff (blockOp X 0 0 W).numericalRadius_nonneg]
      intro y hy
      let v : WithLp 2 (H × H) := WithLp.inrLi 2 ℂ H H y
      have hv : ‖v‖ = 1 := by simpa [v] using hy
      have hinner : ⟪v, blockOp X 0 0 W v⟫_ℂ = ⟪y, W y⟫_ℂ := by
        rw [inner_blockOp_apply]
        simp [v]
      have hq := (blockOp X 0 0 W).norm_inner_apply_self_le_numericalRadius v
      rwa [hv, one_pow, mul_one, hinner] at hq

private def hadamardIso : WithLp 2 (H × H) ≃ₗᵢ[ℂ] WithLp 2 (H × H) where
  toFun x := ((Real.sqrt 2 : ℂ)⁻¹) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd)
  invFun x := ((Real.sqrt 2 : ℂ)⁻¹) • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd)
  left_inv x := by
    have hc2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · change (Real.sqrt 2 : ℂ)⁻¹ •
          ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst + x.snd) + (Real.sqrt 2 : ℂ)⁻¹ • (x.fst - x.snd)) =
        x.fst
      rw [← smul_add, smul_smul, hc2, show (x.fst + x.snd) + (x.fst - x.snd) = (2 : ℂ) • x.fst by
        rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    · change (Real.sqrt 2 : ℂ)⁻¹ •
          ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst + x.snd) - (Real.sqrt 2 : ℂ)⁻¹ • (x.fst - x.snd)) =
        x.snd
      rw [← smul_sub, smul_smul, hc2, show (x.fst + x.snd) - (x.fst - x.snd) = (2 : ℂ) • x.snd by
        rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  right_inv x := by
    have hc2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · change (Real.sqrt 2 : ℂ)⁻¹ •
          ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst + x.snd) + (Real.sqrt 2 : ℂ)⁻¹ • (x.fst - x.snd)) =
        x.fst
      rw [← smul_add, smul_smul, hc2, show (x.fst + x.snd) + (x.fst - x.snd) = (2 : ℂ) • x.fst by
        rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    · change (Real.sqrt 2 : ℂ)⁻¹ •
          ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst + x.snd) - (Real.sqrt 2 : ℂ)⁻¹ • (x.fst - x.snd)) =
        x.snd
      rw [← smul_sub, smul_smul, hc2, show (x.fst + x.snd) - (x.fst - x.snd) = (2 : ℂ) • x.snd by
        rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  map_add' x y := by
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · change (Real.sqrt 2 : ℂ)⁻¹ • ((x.fst + y.fst) + (x.snd + y.snd)) =
        (Real.sqrt 2 : ℂ)⁻¹ • (x.fst + x.snd) + (Real.sqrt 2 : ℂ)⁻¹ • (y.fst + y.snd)
      rw [← smul_add, show (x.fst + y.fst) + (x.snd + y.snd) =
        (x.fst + x.snd) + (y.fst + y.snd) by abel]
    · change (Real.sqrt 2 : ℂ)⁻¹ • ((x.fst + y.fst) - (x.snd + y.snd)) =
        (Real.sqrt 2 : ℂ)⁻¹ • (x.fst - x.snd) + (Real.sqrt 2 : ℂ)⁻¹ • (y.fst - y.snd)
      rw [← smul_add, show (x.fst + y.fst) - (x.snd + y.snd) =
        (x.fst - x.snd) + (y.fst - y.snd) by abel]
  map_smul' c x := by
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · change (Real.sqrt 2 : ℂ)⁻¹ • (c • x.fst + c • x.snd) =
        c • ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst + x.snd))
      rw [← smul_add, smul_comm]
    · change (Real.sqrt 2 : ℂ)⁻¹ • (c • x.fst - c • x.snd) =
        c • ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst - x.snd))
      rw [← smul_sub, smul_comm]
  norm_map' x := by
    change ‖(Real.sqrt 2 : ℂ)⁻¹ • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd)‖ = ‖x‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    change (√2)⁻¹ ^ 2 * (‖x.fst + x.snd‖ ^ 2 + ‖x.fst - x.snd‖ ^ 2) = ‖x‖ ^ 2
    rw [parallelogram_law_with_norm ℂ x.fst x.snd, ← WithLp.prod_norm_sq_eq_of_L2, inv_pow,
      Real.sq_sqrt zero_le_two]
    ring

private lemma hadamardIso_apply (x : WithLp 2 (H × H)) :
    hadamardIso x = (Real.sqrt 2 : ℂ)⁻¹ • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd) := rfl

private lemma hadamardIso_symm_apply (x : WithLp 2 (H × H)) :
    (hadamardIso (H := H)).symm x =
      (Real.sqrt 2 : ℂ)⁻¹ • WithLp.toLp 2 (x.fst + x.snd, x.fst - x.snd) := rfl

private def phaseFlipIso : WithLp 2 (H × H) ≃ₗᵢ[ℂ] WithLp 2 (H × H) where
  toFun x := WithLp.toLp 2 (x.fst, Complex.I • x.snd)
  invFun x := WithLp.toLp 2 (x.fst, (-Complex.I) • x.snd)
  left_inv x := WithLp.ofLp_injective 2 <| Prod.ext rfl (by simp [smul_smul])
  right_inv x := WithLp.ofLp_injective 2 <| Prod.ext rfl (by simp [smul_smul])
  map_add' x y := WithLp.ofLp_injective 2 <| Prod.ext rfl (smul_add Complex.I x.snd y.snd)
  map_smul' c x := WithLp.ofLp_injective 2 <| Prod.ext rfl (by simp [smul_comm c Complex.I])
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [norm_smul]

private lemma phaseFlipIso_apply (x : WithLp 2 (H × H)) :
    phaseFlipIso x = WithLp.toLp 2 (x.fst, Complex.I • x.snd) := rfl

private lemma phaseFlipIso_symm_apply (x : WithLp 2 (H × H)) :
    (phaseFlipIso (H := H)).symm x = WithLp.toLp 2 (x.fst, (-Complex.I) • x.snd) := rfl

private def swapIso : WithLp 2 (H × H) ≃ₗᵢ[ℂ] WithLp 2 (H × H) where
  toFun x := WithLp.toLp 2 (x.snd, x.fst)
  invFun x := WithLp.toLp 2 (x.snd, x.fst)
  left_inv x := WithLp.ofLp_injective 2 rfl
  right_inv x := WithLp.ofLp_injective 2 rfl
  map_add' x y := WithLp.ofLp_injective 2 rfl
  map_smul' c x := WithLp.ofLp_injective 2 rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp [add_comm]

private lemma swapIso_apply (x : WithLp 2 (H × H)) :
    swapIso x = WithLp.toLp 2 (x.snd, x.fst) := rfl

private lemma swapIso_symm_apply (x : WithLp 2 (H × H)) :
    (swapIso (H := H)).symm x = WithLp.toLp 2 (x.snd, x.fst) := rfl

/-- The numerical radius of `blockOp 0 A A 0` equals `A.numericalRadius`. -/
theorem numericalRadius_blockOp_antiDiag_eq (A : H →L[ℂ] H) :
    (blockOp 0 A A 0).numericalRadius = A.numericalRadius := by
  have hconj : (((hadamardIso (H := H)).symm : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ∘L
      blockOp A 0 0 (-A) ∘L
      (hadamardIso (H := H) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))) =
      blockOp 0 A A 0 := by
    have hc2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
    ext x
    simp only [comp_apply, LinearIsometryEquiv.coe_coe'', hadamardIso_apply,
      hadamardIso_symm_apply, blockOp_apply, zero_apply, add_zero, zero_add, neg_apply]
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · change (Real.sqrt 2 : ℂ)⁻¹ •
          (A ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst + x.snd)) +
            (-(A ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst - x.snd))))) = A x.snd
      rw [map_smul, map_smul, ← smul_neg, ← smul_add, smul_smul, hc2,
        show A (x.fst + x.snd) + -(A (x.fst - x.snd)) = (2 : ℂ) • A x.snd by
          rw [map_add, map_sub, two_smul]; abel,
        smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    · change (Real.sqrt 2 : ℂ)⁻¹ •
          (A ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst + x.snd)) -
            (-(A ((Real.sqrt 2 : ℂ)⁻¹ • (x.fst - x.snd))))) = A x.fst
      rw [map_smul, map_smul, ← smul_neg, ← smul_sub, smul_smul, hc2,
        show A (x.fst + x.snd) - -(A (x.fst - x.snd)) = (2 : ℂ) • A x.fst by
          rw [map_add, map_sub, two_smul]; abel,
        smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  rw [← hconj, numericalRadius_linearIsometryEquiv_conj, numericalRadius_blockOp_diag_eq_max,
    numericalRadius_neg, max_self]

/-- The numerical radius of `blockOp 0 B (-B) 0` equals `B.numericalRadius`. -/
theorem numericalRadius_blockOp_skewAntiDiag_eq (B : H →L[ℂ] H) :
    (blockOp 0 B (-B) 0).numericalRadius = B.numericalRadius := by
  have hconj : (((phaseFlipIso (H := H)).symm : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ∘L
      blockOp 0 B (-B) 0 ∘L
      (phaseFlipIso (H := H) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))) =
      Complex.I • blockOp 0 B B 0 := by
    ext x
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · simp [phaseFlipIso_apply, phaseFlipIso_symm_apply, blockOp_apply]
    · simp [phaseFlipIso_apply, phaseFlipIso_symm_apply, blockOp_apply]
  have h := numericalRadius_linearIsometryEquiv_conj (phaseFlipIso (H := H)) (blockOp 0 B (-B) 0)
  rw [hconj, numericalRadius_smul, Complex.norm_I, one_mul,
    numericalRadius_blockOp_antiDiag_eq] at h
  exact h.symm

/-- Lower bound for the numerical radius of a `2 × 2` block operator:
`max (max w(X) w(W)) (max (w(Y + Z) / 2) (w(Y - Z) / 2)) ≤ w(blockOp X Y Z W)`. -/
theorem max_le_numericalRadius_blockOp (X Y Z W : H →L[ℂ] H) :
    max (max X.numericalRadius W.numericalRadius)
      (max ((Y + Z).numericalRadius / 2) ((Y - Z).numericalRadius / 2)) ≤
      (blockOp X Y Z W).numericalRadius := by
  have hswap : (((swapIso (H := H)).symm : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ∘L
      blockOp 0 Y Z 0 ∘L
      (swapIso (H := H) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))) =
      blockOp 0 Z Y 0 := by
    ext x
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;>
    · simp [swapIso_apply, swapIso_symm_apply, blockOp_apply]
  have hswap_r : (blockOp 0 Z Y 0).numericalRadius = (blockOp 0 Y Z 0).numericalRadius := by
    rw [← hswap, numericalRadius_linearIsometryEquiv_conj]
  have hdiag : max X.numericalRadius W.numericalRadius ≤ (blockOp X Y Z W).numericalRadius := by
    rw [← numericalRadius_blockOp_diag_eq_max]
    exact numericalRadius_blockOp_diag_le X Y Z W
  have hoff_add : (Y + Z).numericalRadius / 2 ≤ (blockOp X Y Z W).numericalRadius := by
    have hsplit : blockOp 0 (Y + Z) (Y + Z) 0 = blockOp 0 Y Z 0 + blockOp 0 Z Y 0 := by
      ext x
      refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp [blockOp_apply, add_comm]
    calc (Y + Z).numericalRadius / 2
        = (blockOp 0 (Y + Z) (Y + Z) 0).numericalRadius / 2 := by
          rw [numericalRadius_blockOp_antiDiag_eq]
      _ ≤ ((blockOp 0 Y Z 0).numericalRadius + (blockOp 0 Z Y 0).numericalRadius) / 2 := by
          gcongr; rw [hsplit]; exact numericalRadius_add_le _ _
      _ = (blockOp 0 Y Z 0).numericalRadius := by rw [hswap_r]; ring
      _ ≤ (blockOp X Y Z W).numericalRadius := numericalRadius_blockOp_offDiag_le X Y Z W
  have hoff_sub : (Y - Z).numericalRadius / 2 ≤ (blockOp X Y Z W).numericalRadius := by
    have hsplit : blockOp 0 (Y - Z) (-(Y - Z)) 0 = blockOp 0 Y Z 0 + (-blockOp 0 Z Y 0) := by
      ext x
      refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;>
        simp [blockOp_apply, sub_eq_add_neg, add_comm]
    calc (Y - Z).numericalRadius / 2
        = (blockOp 0 (Y - Z) (-(Y - Z)) 0).numericalRadius / 2 := by
          rw [numericalRadius_blockOp_skewAntiDiag_eq]
      _ ≤ ((blockOp 0 Y Z 0).numericalRadius + (-blockOp 0 Z Y 0).numericalRadius) / 2 := by
          gcongr; rw [hsplit]; exact numericalRadius_add_le _ _
      _ = (blockOp 0 Y Z 0).numericalRadius := by
          rw [numericalRadius_neg, hswap_r]; ring
      _ ≤ (blockOp X Y Z W).numericalRadius := numericalRadius_blockOp_offDiag_le X Y Z W
  exact max_le hdiag (max_le hoff_add hoff_sub)

/-- Upper bound for the numerical radius of a `2 × 2` block operator:
`w(blockOp X Y Z W) ≤ max w(X) w(W) + (w(Y + Z) + w(Y - Z)) / 2`. -/
theorem numericalRadius_blockOp_le (X Y Z W : H →L[ℂ] H) :
    (blockOp X Y Z W).numericalRadius ≤
      max X.numericalRadius W.numericalRadius +
        ((Y + Z).numericalRadius + (Y - Z).numericalRadius) / 2 := by
  have hsplit : blockOp X Y Z W =
      blockOp X 0 0 W +
        ((2 : ℂ)⁻¹ • blockOp 0 (Y + Z) (Y + Z) 0 +
          (2 : ℂ)⁻¹ • blockOp 0 (Y - Z) (-(Y - Z)) 0) := by
    ext x
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · change X x.fst + Y x.snd =
        (X x.fst + 0) + ((2 : ℂ)⁻¹ • (0 + (Y x.snd + Z x.snd)) +
          (2 : ℂ)⁻¹ • (0 + (Y x.snd - Z x.snd)))
      rw [add_zero, zero_add, zero_add, ← smul_add,
        show (Y x.snd + Z x.snd) + (Y x.snd - Z x.snd) = (2 : ℂ) • Y x.snd by
          rw [two_smul]; abel,
        smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    · change Z x.fst + W x.snd =
        (0 + W x.snd) + ((2 : ℂ)⁻¹ • ((Y x.fst + Z x.fst) + 0) +
          (2 : ℂ)⁻¹ • (-(Y x.fst - Z x.fst) + 0))
      rw [zero_add, add_zero, add_zero, ← smul_add,
        show (Y x.fst + Z x.fst) + -(Y x.fst - Z x.fst) = (2 : ℂ) • Z x.fst by
          rw [two_smul]; abel,
        smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, add_comm]
  have h1 := numericalRadius_add_le (blockOp X 0 0 W)
    ((2 : ℂ)⁻¹ • blockOp 0 (Y + Z) (Y + Z) 0 + (2 : ℂ)⁻¹ • blockOp 0 (Y - Z) (-(Y - Z)) 0)
  have h2 := numericalRadius_add_le
    ((2 : ℂ)⁻¹ • blockOp 0 (Y + Z) (Y + Z) 0) ((2 : ℂ)⁻¹ • blockOp 0 (Y - Z) (-(Y - Z)) 0)
  rw [← hsplit] at h1
  rw [numericalRadius_smul, numericalRadius_smul,
    show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num,
    numericalRadius_blockOp_antiDiag_eq, numericalRadius_blockOp_skewAntiDiag_eq] at h2
  rw [numericalRadius_blockOp_diag_eq_max] at h1
  linarith

end BlockNumericalRadius

/-! ### 4. Two-by-Two Matrix Numerical Radius Formula and Complex Counterexample -/

section MatrixTwoByTwo

/-- Explicit `2 × 2` matrix constructor avoiding nested matrix literals. -/
def mat2x2 {𝕜 : Type*} (a b c d : 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜 :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 => a
  | 0, 1 => b
  | 1, 0 => c
  | 1, 1 => d

/-- Definitional equality for `mat2x2`. -/
theorem mat2x2_def {𝕜 : Type*} (a b c d : 𝕜) :
    mat2x2 a b c d = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => c
      | 1, 1 => d := rfl

/-- Entrywise evaluation of `mat2x2`. -/
@[simp, grind =] theorem mat2x2_apply {𝕜 : Type*} (a b c d : 𝕜) (i j : Fin 2) :
    mat2x2 a b c d i j = match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => c
      | 1, 1 => d := rfl

@[simp] theorem mat2x2_zero_zero {𝕜 : Type*} (a b c d : 𝕜) : mat2x2 a b c d 0 0 = a := rfl
@[simp] theorem mat2x2_zero_one {𝕜 : Type*} (a b c d : 𝕜) : mat2x2 a b c d 0 1 = b := rfl
@[simp] theorem mat2x2_one_zero {𝕜 : Type*} (a b c d : 𝕜) : mat2x2 a b c d 1 0 = c := rfl
@[simp] theorem mat2x2_one_one {𝕜 : Type*} (a b c d : 𝕜) : mat2x2 a b c d 1 1 = d := rfl

private lemma inner_toEuclideanCLM_mat2x2 {𝕜 : Type*} [RCLike 𝕜] (a b c d : 𝕜)
    (x : EuclideanSpace 𝕜 (Fin 2)) :
    ⟪x, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := 𝕜) (mat2x2 a b c d) x⟫_𝕜 =
      a * (star (x 0) * x 0) + b * (star (x 0) * x 1) +
        c * (star (x 1) * x 0) + d * (star (x 1) * x 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, mat2x2_zero_zero, mat2x2_zero_one, mat2x2_one_zero, mat2x2_one_one,
    ← RCLike.star_def]
  ring

private lemma euclideanSpace_finTwo_norm_sq {𝕜 : Type*} [RCLike 𝕜]
    (x : EuclideanSpace 𝕜 (Fin 2)) :
    ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

private lemma abs_sum_le_half_formula {a b c d u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    |(a + d) / 2 + ((a - d) / 2 * u + (b + c) / 2 * v)| ≤
      (|a + d| + √((a - d) ^ 2 + (b + c) ^ 2)) / 2 := by
  have hcs : ((a - d) * u + (b + c) * v) ^ 2 ≤ (a - d) ^ 2 + (b + c) ^ 2 := by
    nlinarith [sq_nonneg ((a - d) * v - (b + c) * u), huv]
  have hsqrt : |(a - d) * u + (b + c) * v| ≤ √((a - d) ^ 2 + (b + c) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs
  have h1 : |(a - d) / 2 * u + (b + c) / 2 * v| ≤ √((a - d) ^ 2 + (b + c) ^ 2) / 2 := by
    rw [show (a - d) / 2 * u + (b + c) / 2 * v = ((a - d) * u + (b + c) * v) / 2 by ring,
      abs_div, show |(2 : ℝ)| = 2 by norm_num]
    exact div_le_div_of_nonneg_right hsqrt zero_le_two
  calc |(a + d) / 2 + ((a - d) / 2 * u + (b + c) / 2 * v)|
      ≤ |(a + d) / 2| + |(a - d) / 2 * u + (b + c) / 2 * v| := abs_add_le _ _
    _ ≤ |a + d| / 2 + √((a - d) ^ 2 + (b + c) ^ 2) / 2 := by
        rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
        gcongr
    _ = (|a + d| + √((a - d) ^ 2 + (b + c) ^ 2)) / 2 := by ring

/-- Exact numerical radius formula for real `2 × 2` matrices acting on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem numericalRadius_toEuclideanCLM_finTwo_real (a b c d : ℝ) :
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (mat2x2 a b c d)).numericalRadius =
      (|a + d| + √((a - d) ^ 2 + (b + c) ^ 2)) / 2 := by
  set M := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (mat2x2 a b c d)
  set R : ℝ := √((a - d) ^ 2 + (b + c) ^ 2)
  set rhs : ℝ := (|a + d| + R) / 2
  have hrhs_nn : 0 ≤ rhs := by positivity
  refine le_antisymm ?_ ?_
  · rw [numericalRadius_le_iff hrhs_nn]
    intro x hx
    have hxsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      simpa [euclideanSpace_finTwo_norm_sq, hx] using (euclideanSpace_finTwo_norm_sq x).symm
    have hinner : ⟪x, M x⟫_ℝ =
        (a + d) / 2 + ((a - d) / 2 * (x 0 ^ 2 - x 1 ^ 2) + (b + c) / 2 * (2 * x 0 * x 1)) := by
      rw [inner_toEuclideanCLM_mat2x2]
      simp only [star_trivial]
      linear_combination ((a + d) / 2) * hxsq
    have huv : (x 0 ^ 2 - x 1 ^ 2) ^ 2 + (2 * x 0 * x 1) ^ 2 = 1 := by
      nlinarith [hxsq]
    rw [hinner, Real.norm_eq_abs]
    exact abs_sum_le_half_formula huv
  · by_cases hR0 : R = 0
    · have hRsq : (a - d) ^ 2 + (b + c) ^ 2 = 0 := by
        have h := congrArg (· ^ 2) hR0
        rwa [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at h
      have had : a = d := by nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
      let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 0
      have hx : ‖x‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [euclideanSpace_finTwo_norm_sq]
        simp [x]
      have hq := M.norm_inner_apply_self_le_numericalRadius x
      rw [inner_toEuclideanCLM_mat2x2] at hq
      simp only [x, ↓reduceIte, Fin.isValue, one_ne_zero, star_trivial,
        mul_one, mul_zero, add_zero, hx, one_pow] at hq
      have ha_eq : |a| = (|a + d| + R) / 2 := by
        rw [hR0, add_zero, ← had]
        simp only [← two_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        ring
      simpa [Real.norm_eq_abs, ha_eq] using hq
    · have hRpos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hR0)
      let s : ℝ := if 0 ≤ a + d then 1 else -1
      have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
      have hs_mul : s * (a + d) = |a + d| := by
        dsimp only [s]
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · push Not at h
          rw [neg_one_mul, abs_of_neg h]
      let u : ℝ := s * (a - d) / R
      let v : ℝ := s * (b + c) / R
      have hR2 : R ^ 2 = (a - d) ^ 2 + (b + c) ^ 2 := Real.sq_sqrt (by positivity)
      have huv : u ^ 2 + v ^ 2 = 1 := by
        dsimp only [u, v]
        field_simp [hR0]
        nlinarith [hs_sq, hR2]
      have hu_sq : u ^ 2 ≤ (1 : ℝ) ^ 2 := by rw [one_pow]; nlinarith [sq_nonneg v, huv]
      obtain ⟨hu_ge, hu_le⟩ := abs_le_of_sq_le_sq' hu_sq zero_le_one
      have h1u : 0 ≤ (1 + u) / 2 := by linarith
      have h1mu : 0 ≤ (1 - u) / 2 := by linarith
      let x₀ : ℝ := √((1 + u) / 2)
      let σ : ℝ := if 0 ≤ v then 1 else -1
      let x₁ : ℝ := σ * √((1 - u) / 2)
      have hx0_sq : x₀ ^ 2 = (1 + u) / 2 := Real.sq_sqrt h1u
      have hx1_sq : x₁ ^ 2 = (1 - u) / 2 := by
        rw [mul_pow, Real.sq_sqrt h1mu]
        have hσ2 : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
        rw [hσ2, one_mul]
      have hx0x1 : 2 * x₀ * x₁ = v := by
        have hprod_sq : (2 * x₀ * x₁) ^ 2 = v ^ 2 := by
          rw [show (2 * x₀ * x₁) ^ 2 = 4 * (x₀ ^ 2) * (x₁ ^ 2) by ring, hx0_sq, hx1_sq]
          nlinarith [huv]
        rcases eq_or_eq_neg_of_sq_eq_sq _ _ hprod_sq with h | h
        · exact h
        · by_cases hv : 0 ≤ v
          · have hnn : 0 ≤ 2 * x₀ * x₁ := by
              simp only [x₀, x₁, σ, hv, ↓reduceIte]; positivity
            have hle : 2 * x₀ * x₁ ≤ 0 := by linarith
            linarith [le_antisymm hle hnn]
          · push Not at hv
            have hv' : ¬ 0 ≤ v := hv.not_ge
            have hnp : 2 * x₀ * x₁ ≤ 0 := by
              simp only [x₀, x₁, σ, hv', ↓reduceIte]
              nlinarith [Real.sqrt_nonneg ((1 + u) / 2), Real.sqrt_nonneg ((1 - u) / 2)]
            have hge : 0 ≤ 2 * x₀ * x₁ := by linarith
            linarith [le_antisymm hnp hge]
      let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then x₀ else x₁
      have hx : ‖x‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [euclideanSpace_finTwo_norm_sq]
        simp only [x, ↓reduceIte, Fin.isValue, one_ne_zero, Real.norm_eq_abs, sq_abs]
        linarith
      have hinner : ⟪x, M x⟫_ℝ = s * rhs := by
        rw [inner_toEuclideanCLM_mat2x2]
        simp only [x, ↓reduceIte, Fin.isValue, one_ne_zero, star_trivial]
        have hstep1 : a * (x₀ * x₀) + b * (x₀ * x₁) + c * (x₁ * x₀) + d * (x₁ * x₁) =
            (a + d) / 2 * (x₀ ^ 2 + x₁ ^ 2) + (a - d) / 2 * (x₀ ^ 2 - x₁ ^ 2) +
              (b + c) / 2 * (2 * x₀ * x₁) := by ring
        rw [hstep1, show x₀ ^ 2 + x₁ ^ 2 = 1 by linarith, show x₀ ^ 2 - x₁ ^ 2 = u by linarith,
          hx0x1, mul_one]
        have hmul : s * (a - d) * u + s * (b + c) * v = R := by
          dsimp only [u, v]
          field_simp [hR0]
          nlinarith [hs_sq, hR2]
        have h1 : s * ((a - d) / 2 * u + (b + c) / 2 * v) = R / 2 := by
          linear_combination hmul / 2
        calc (a + d) / 2 + (a - d) / 2 * u + (b + c) / 2 * v
            = s ^ 2 * ((a + d) / 2 + ((a - d) / 2 * u + (b + c) / 2 * v)) := by
              rw [hs_sq, one_mul]; ring
          _ = s * (s * (a + d) / 2 + s * ((a - d) / 2 * u + (b + c) / 2 * v)) := by ring
          _ = s * rhs := by rw [hs_mul, h1]; dsimp only [rhs]; ring
      have hq := M.norm_inner_apply_self_le_numericalRadius x
      rw [hinner, hx, one_pow, mul_one, norm_mul,
        show ‖s‖ = 1 by dsimp only [s]; split_ifs <;> norm_num, one_mul,
        Real.norm_of_nonneg hrhs_nn] at hq
      exact hq

/-- Exact numerical radius formula for real `2 × 2` matrices acting on
`EuclideanSpace ℂ (Fin 2)` under the hypothesis `0 ≤ b * c`. -/
theorem numericalRadius_toEuclideanCLM_finTwo_complex_of_nonneg_mul
    {a b c d : ℝ} (hbc : 0 ≤ b * c) :
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (mat2x2 (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ))).numericalRadius =
      (|a + d| + √((a - d) ^ 2 + (b + c) ^ 2)) / 2 := by
  set M_C := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
    (mat2x2 (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ))
  set M_R := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (mat2x2 a b c d)
  set rhs : ℝ := (|a + d| + √((a - d) ^ 2 + (b + c) ^ 2)) / 2
  have hrhs_nn : 0 ≤ rhs := by positivity
  refine le_antisymm ?_ ?_
  · rw [numericalRadius_le_iff hrhs_nn]
    intro z hz
    let r₀ : ℝ := ‖z 0‖
    let r₁ : ℝ := ‖z 1‖
    have hnormsq : r₀ ^ 2 + r₁ ^ 2 = 1 := by
      simpa [r₀, r₁, euclideanSpace_finTwo_norm_sq, hz] using
        (euclideanSpace_finTwo_norm_sq z).symm
    let w : ℂ := star (z 0) * z 1
    let p : ℝ := w.re
    let q : ℝ := w.im
    have hw_sq : p ^ 2 + q ^ 2 = (r₀ * r₁) ^ 2 := by
      have h1 : p * p + q * q = Complex.normSq w := (Complex.normSq_apply w).symm
      rw [show w = starRingEnd ℂ (z 0) * z 1 from rfl, map_mul, Complex.normSq_conj,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h1
      nlinarith [h1]
    have hstar0 : star (z 0) * z 0 = ((r₀ ^ 2 : ℝ) : ℂ) := by
      dsimp only [r₀]
      rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    have hstar1 : star (z 1) * z 1 = ((r₁ ^ 2 : ℝ) : ℂ) := by
      dsimp only [r₁]
      rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    have hconj_w : star (z 1) * z 0 = star w := by
      simp [w, mul_comm]
    have hinner : ⟪z, M_C z⟫_ℂ =
        (((a * r₀ ^ 2 + d * r₁ ^ 2 + (b + c) * p : ℝ) : ℂ)) +
          Complex.I * (((b - c) * q : ℝ) : ℂ) := by
      have hw_re_im : w = (p : ℂ) + (q : ℂ) * Complex.I := (Complex.re_add_im w).symm
      have hwc_re_im : star w = (p : ℂ) - (q : ℂ) * Complex.I := by
        rw [Complex.star_def, hw_re_im, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
          Complex.conj_I]
        ring
      rw [inner_toEuclideanCLM_mat2x2, hstar0, hstar1, hconj_w, hwc_re_im,
        show (star (z 0) * z 1 : ℂ) = w from rfl, hw_re_im]
      push_cast
      ring
    have hnorm_inner_sq : ‖⟪z, M_C z⟫_ℂ‖ ^ 2 =
        (a * r₀ ^ 2 + d * r₁ ^ 2 + (b + c) * p) ^ 2 + ((b - c) * q) ^ 2 := by
      rw [hinner, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
        one_mul]
      ring
    let M₀ : ℝ := a * r₀ ^ 2 + d * r₁ ^ 2
    let R₀ : ℝ := r₀ * r₁
    have hp_le : |p| ≤ R₀ := by
      have hp2 : p ^ 2 ≤ R₀ ^ 2 := by nlinarith [sq_nonneg q, hw_sq]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hp2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    have hcross : M₀ * (b + c) * p ≤ |M₀| * |b + c| * R₀ :=
      (le_abs_self _).trans <| by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left hp_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hbound1 : ‖⟪z, M_C z⟫_ℂ‖ ^ 2 ≤ (|M₀| + |b + c| * R₀) ^ 2 := by
      have hdiff : (|M₀| + |b + c| * R₀) ^ 2 -
          ((M₀ + (b + c) * p) ^ 2 + ((b - c) * q) ^ 2) =
          2 * (|M₀| * |b + c| * R₀ - M₀ * (b + c) * p) + 4 * (b * c) * q ^ 2 := by
        have hpq : q ^ 2 = R₀ ^ 2 - p ^ 2 := by linarith [hw_sq]
        rw [add_pow_two, mul_pow |b + c| R₀ 2, mul_pow (b - c) q 2, sq_abs, sq_abs, hpq]
        ring
      have hnn : 0 ≤ 2 * (|M₀| * |b + c| * R₀ - M₀ * (b + c) * p) + 4 * (b * c) * q ^ 2 :=
        add_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hcross))
          (mul_nonneg (mul_nonneg (by norm_num) hbc) (sq_nonneg q))
      rw [hnorm_inner_sq]
      linarith
    have hbound2 : ‖⟪z, M_C z⟫_ℂ‖ ≤ |M₀| + |b + c| * R₀ :=
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))).mp hbound1
    have hM0 : M₀ = (a + d) / 2 + (a - d) / 2 * (r₀ ^ 2 - r₁ ^ 2) := by
      dsimp only [M₀]
      linear_combination ((a + d) / 2) * hnormsq
    have huv : (r₀ ^ 2 - r₁ ^ 2) ^ 2 + (2 * R₀) ^ 2 = 1 := by
      dsimp only [R₀]
      nlinarith [hnormsq]
    have hcs : (|a - d| * |r₀ ^ 2 - r₁ ^ 2| + |b + c| * (2 * R₀)) ^ 2 ≤
        (a - d) ^ 2 + (b + c) ^ 2 := by
      have h1 := sq_nonneg (|a - d| * (2 * R₀) - |b + c| * |r₀ ^ 2 - r₁ ^ 2|)
      have h2 : (|a - d| * |r₀ ^ 2 - r₁ ^ 2| + |b + c| * (2 * R₀)) ^ 2 ≤
          (|a - d| ^ 2 + |b + c| ^ 2) * (|r₀ ^ 2 - r₁ ^ 2| ^ 2 + (2 * R₀) ^ 2) := by
        nlinarith [h1]
      rw [sq_abs, sq_abs, sq_abs] at h2
      rwa [huv, mul_one] at h2
    have hcs_sqrt := Real.le_sqrt_of_sq_le hcs
    calc ‖⟪z, M_C z⟫_ℂ‖
        ≤ |M₀| + |b + c| * R₀ := hbound2
      _ ≤ |a + d| / 2 + (|a - d| / 2 * |r₀ ^ 2 - r₁ ^ 2| + |b + c| / 2 * (2 * R₀)) := by
          rw [hM0]
          have htri := abs_add_le ((a + d) / 2) ((a - d) / 2 * (r₀ ^ 2 - r₁ ^ 2))
          rw [abs_div, abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num] at htri
          linarith
      _ = |a + d| / 2 + (|a - d| * |r₀ ^ 2 - r₁ ^ 2| + |b + c| * (2 * R₀)) / 2 := by ring
      _ ≤ |a + d| / 2 + √((a - d) ^ 2 + (b + c) ^ 2) / 2 := by gcongr
      _ = rhs := by ring
  · dsimp only [rhs]
    rw [← numericalRadius_toEuclideanCLM_finTwo_real a b c d]
    rw [numericalRadius_le_iff M_C.numericalRadius_nonneg]
    intro x hx
    let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i ↦ (x i : ℂ)
    have hz : ‖z‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      have hxsq := euclideanSpace_finTwo_norm_sq x
      rw [hx, one_pow] at hxsq
      rw [euclideanSpace_finTwo_norm_sq]
      simpa [z, Complex.norm_real] using hxsq.symm
    have hinner : ⟪z, M_C z⟫_ℂ = (⟪x, M_R x⟫_ℝ : ℂ) := by
      rw [inner_toEuclideanCLM_mat2x2, inner_toEuclideanCLM_mat2x2]
      simp [z]
    have hq := M_C.norm_inner_apply_self_le_numericalRadius z
    rw [hinner, hz, one_pow, mul_one, Complex.norm_real] at hq
    exact hq

private lemma numericalRadius_skew_mat2x2_complex :
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (mat2x2 (0 : ℂ) 1 (-1) 0)).numericalRadius =
      1 := by
  set M := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (mat2x2 (0 : ℂ) 1 (-1) 0)
  refine le_antisymm ?_ ?_
  · refine M.numericalRadius_le_opNorm.trans (opNorm_le_bound _ zero_le_one fun x ↦ ?_)
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [one_mul, euclideanSpace_finTwo_norm_sq, euclideanSpace_finTwo_norm_sq]
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm]
  · let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    let x : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 fun i ↦ if i = 0 then c else c * Complex.I
    have hx : ‖x‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [euclideanSpace_finTwo_norm_sq]
      simp only [x, ↓reduceIte, Fin.isValue, one_ne_zero, norm_mul, Complex.norm_I, mul_one, c,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
        Real.sq_sqrt zero_le_two]
      norm_num
    have hinner : ⟪x, M x⟫_ℂ = Complex.I := by
      rw [inner_toEuclideanCLM_mat2x2]
      simp only [x, c, ↓reduceIte, Fin.isValue, one_ne_zero, zero_mul, zero_add, add_zero, one_mul,
        neg_mul, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
      have hc2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_inv,
          Complex.ofReal_ofNat]
      calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I) +
            -((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * -Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * Complex.I +
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * Complex.I := by ring
        _ = Complex.I := by rw [hc2]; ring
    have hq := M.norm_inner_apply_self_le_numericalRadius x
    rw [hinner, hx, one_pow, mul_one, Complex.norm_I] at hq
    exact hq

/-- Explicit complex counterexample showing that the unrestricted real `2 × 2` numerical radius
formula can fail over `ℂ` when `b * c < 0`: for `mat2x2 (0 : ℂ) 1 (-1) 0`, the formula gives `0`
while the complex numerical radius is `1`. -/
theorem exists_counterexample_lemma_01 :
    ∃ a b c d : ℝ,
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (mat2x2 (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ))).numericalRadius = 1 ∧
      (|a + d| + √((a - d) ^ 2 + (b + c) ^ 2)) / 2 = 0 ∧
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (mat2x2 (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ))).numericalRadius ≠
        (|a + d| + √((a - d) ^ 2 + (b + c) ^ 2)) / 2 := by
  refine ⟨0, 1, -1, 0, ?_, by norm_num, ?_⟩
  · simpa [Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg] using
      numericalRadius_skew_mat2x2_complex
  · simp [Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg,
      numericalRadius_skew_mat2x2_complex]

end MatrixTwoByTwo

/-! ### 5. Block Positivity Characterization and Congruence Scaling -/

section BlockPositivityAndScaling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A `2 × 2` block operator `blockOp A C (C†) B` with `0 ≤ A` and `0 ≤ B` is positive if and only
if `‖⟪x, C y⟫_ℂ‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫_ℂ * RCLike.re ⟪y, B y⟫_ℂ` for all `x, y : H`. -/
theorem blockOp_nonneg_iff_norm_inner_sq_le_right {A B : H →L[ℂ] H}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (C : H →L[ℂ] H) :
    0 ≤ blockOp A C (C†) B ↔
      ∀ x y : H, ‖⟪x, C y⟫_ℂ‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫_ℂ * RCLike.re ⟪y, B y⟫_ℂ := by
  have h := blockOp_nonneg_iff_norm_inner_sq_le hA hB (C†)
  rw [adjoint_adjoint] at h
  refine h.trans (forall₂_congr fun x y ↦ ?_)
  rw [adjoint_inner_left, inner_re_symm (A x) x, inner_re_symm (B y) y]

/-- Counterexamples on `EuclideanSpace ℂ (Fin 2)` showing that both directions of
`0 ≤ blockOp A C (C†) B ↔ ∀ x y, ‖⟪C x, y⟫_ℂ‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫_ℂ * RCLike.re ⟪y, B y⟫_ℂ`
fail without replacing `⟪C x, y⟫_ℂ` by `⟪x, C y⟫_ℂ`. -/
theorem exists_counterexample_lemma_011 :
    (∃ A B C : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ blockOp A C (C†) B ∧
        ¬ ∀ x y : EuclideanSpace ℂ (Fin 2),
          ‖⟪C x, y⟫_ℂ‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫_ℂ * RCLike.re ⟪y, B y⟫_ℂ) ∧
    (∃ A B C : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      0 ≤ A ∧ 0 ≤ B ∧
        (∀ x y : EuclideanSpace ℂ (Fin 2),
          ‖⟪C x, y⟫_ℂ‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫_ℂ * RCLike.re ⟪y, B y⟫_ℂ) ∧
        ¬ 0 ≤ blockOp A C (C†) B) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let P₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  let P₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₁ e₁
  let C : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₁
  have hP0_pos : 0 ≤ P₀ := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
  have hP1_pos : 0 ≤ P₁ := nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₁)
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by simp [e₁]
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hP0_quad (x : EuclideanSpace ℂ (Fin 2)) :
      RCLike.re ⟪x, P₀ x⟫_ℂ = ‖⟪x, e₀⟫_ℂ‖ ^ 2 := by
    rw [show P₀ x = ⟪e₀, x⟫_ℂ • e₀ from rfl, inner_smul_right]
    conv_lhs =>
      rw [← inner_conj_symm x e₀, Complex.mul_conj', ← Complex.ofReal_pow]
    rw [RCLike.re_to_complex, Complex.ofReal_re, norm_inner_symm]
  have hP1_quad (x : EuclideanSpace ℂ (Fin 2)) :
      RCLike.re ⟪x, P₁ x⟫_ℂ = ‖⟪x, e₁⟫_ℂ‖ ^ 2 := by
    rw [show P₁ x = ⟪e₁, x⟫_ℂ • e₁ from rfl, inner_smul_right]
    conv_lhs =>
      rw [← inner_conj_symm x e₁, Complex.mul_conj', ← Complex.ofReal_pow]
    rw [RCLike.re_to_complex, Complex.ofReal_re, norm_inner_symm]
  constructor
  · refine ⟨P₀, P₁, C, hP0_pos, hP1_pos, ?_, ?_⟩
    · rw [blockOp_nonneg_iff_norm_inner_sq_le_right hP0_pos hP1_pos C]
      intro x y
      rw [hP0_quad, hP1_quad, show C y = ⟪e₁, y⟫_ℂ • e₀ from rfl, inner_smul_right, norm_mul,
        mul_pow, norm_inner_symm y e₁, mul_comm]
    · intro h
      have h10_ineq := h e₁ e₀
      rw [show C e₁ = ⟪e₁, e₁⟫_ℂ • e₀ from rfl, h11, one_smul, h00,
        show P₀ e₁ = ⟪e₀, e₁⟫_ℂ • e₀ from rfl, h01, zero_smul,
        show P₁ e₀ = ⟪e₁, e₀⟫_ℂ • e₁ from rfl, h10, zero_smul] at h10_ineq
      norm_num at h10_ineq
  · refine ⟨P₁, P₀, C, hP1_pos, hP0_pos, ?_, ?_⟩
    · intro x y
      rw [hP1_quad, hP0_quad, show C x = ⟪e₁, x⟫_ℂ • e₀ from rfl, inner_smul_left, norm_mul,
        mul_pow, RCLike.norm_conj, norm_inner_symm x e₁, norm_inner_symm y e₀]
    · intro hpos
      have h01_ineq :=
        (blockOp_nonneg_iff_norm_inner_sq_le_right hP1_pos hP0_pos C).mp hpos e₀ e₁
      rw [show C e₁ = ⟪e₁, e₁⟫_ℂ • e₀ from rfl, h11, one_smul, h00,
        show P₁ e₀ = ⟪e₁, e₀⟫_ℂ • e₁ from rfl, h10, zero_smul,
        show P₀ e₁ = ⟪e₀, e₁⟫_ℂ • e₀ from rfl, h01, zero_smul] at h01_ineq
      norm_num at h01_ineq

/-- Congruence scaling of positive `2 × 2` block operators: if `0 ≤ blockOp T₁ T₂ (T₂†) T₃`
and `0 < t`, then `0 ≤ blockOp ((t : ℂ) • T₁) T₂ (T₂†) ((t⁻¹ : ℂ) • T₃)`. -/
theorem nonneg_blockOp_scale {T₁ T₂ T₃ : H →L[ℂ] H}
    (h : 0 ≤ blockOp T₁ T₂ (T₂†) T₃) {t : ℝ} (ht : 0 < t) :
    0 ≤ blockOp ((t : ℂ) • T₁) T₂ (T₂†) ((t⁻¹ : ℂ) • T₃) := by
  let s : ℝ := Real.sqrt t
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
  let D : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    blockOp (s • (1 : H →L[ℂ] H)) 0 0 (s⁻¹ • (1 : H →L[ℂ] H))
  have hD_conj : D† ∘L blockOp T₁ T₂ (T₂†) T₃ ∘L D =
      blockOp ((t : ℂ) • T₁) T₂ (T₂†) ((t⁻¹ : ℂ) • T₃) := by
    have hadj_real (r : ℝ) : (r • (1 : H →L[ℂ] H))† = r • (1 : H →L[ℂ] H) := by
      conv_lhs =>
        rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul,
          (IsSelfAdjoint.one (H →L[ℂ] H)).adjoint_eq]
    have hD_adj : D† = D := by
      simp only [D, adjoint_blockOp, map_zero, hadj_real]
    rw [hD_adj]
    dsimp only [D]
    rw [blockOp_comp_blockOp, blockOp_comp_blockOp, blockOp_eq_iff]
    have hss : s * s = t := Real.mul_self_sqrt ht.le
    have hinv_ss : s⁻¹ * s⁻¹ = t⁻¹ := by rw [← mul_inv, hss]
    have hs_inv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs_pos.ne'
    have hinv_s : s⁻¹ * s = 1 := inv_mul_cancel₀ hs_pos.ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext x; simp [smul_smul, hss]
    · ext x; simp [smul_smul, hinv_s]
    · ext x; simp [smul_smul, hs_inv]
    · ext x; rw [← Complex.ofReal_inv, Complex.coe_smul]; simp [smul_smul, hinv_ss]
  rw [← hD_conj]
  exact nonneg_iff_isPositive.mpr ((nonneg_iff_isPositive.mp h).adjoint_conj D)

end BlockPositivityAndScaling

end Papers.arxiv_2206_12966
