module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoya Ozaki, Stefano Campagnola, and Ryu
   Funase, "Tube Stochastic Optimal Control for Nonlinear Constrained Trajectory Optimization
   Problems", arXiv:2202.12158 (v1), https://arxiv.org/abs/2202.12158 (DOI:
   https://doi.org/10.2514/1.G004363). Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.StateRollout
public import Papers.arxiv_2202_12158.DoubleIntegrator
public import Papers.arxiv_2202_12158.LowThrust

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Order DDP Backward Pass, Line-Search Forward Sweep, and Riccati Bridge

This module formalizes the second-order expansion of the Bellman equation underlying Differential
Dynamic Programming (DDP) / Tube Stochastic Differential Dynamic Programming (TSDDP), the backward
Riccati/Newton sweep, the forward line-search rollout, and the algebraic identification with
discrete-time LQR/Riccati recursion (`PaperLib.Optimization.Control.Riccati.Basic`) from
Section 3.7 of Ozaki, Campagnola, and Funase (`arXiv:2202.12158v1`).

## Main declarations

* `Papers.arxiv_2202_12158.ddpQExpansion`, `Papers.arxiv_2202_12158.ddpFeedforward`,
  `Papers.arxiv_2202_12158.ddpFeedbackGain`, `Papers.arxiv_2202_12158.ddpOptimalDeltaU`,
  `Papers.arxiv_2202_12158.ddpDeltaV`, `Papers.arxiv_2202_12158.ddpUpdatedVx`,
  `Papers.arxiv_2202_12158.ddpUpdatedVxx`.
* `Papers.arxiv_2202_12158.ddpQExpansion_completion_of_squares`,
  `Papers.arxiv_2202_12158.ddpOptimalDeltaU_is_unique_minimizer`,
  `Papers.arxiv_2202_12158.ddpDeltaV_nonpos`, `Papers.arxiv_2202_12158.ddpDeltaV_neg_iff`,
  `Papers.arxiv_2202_12158.posSemidef_fromBlocks_iff_ddpUpdatedVxx`,
  `Papers.arxiv_2202_12158.ddpUpdatedVxx_posSemidef`.
* `Papers.arxiv_2202_12158.ddpStageQExpansion_eq`,
  `Papers.arxiv_2202_12158.posSemidef_ddpUpdatedVxx_of_stage`,
  `Papers.arxiv_2202_12158.ddpForwardTrajectory`, `Papers.arxiv_2202_12158.ddpForwardControl`,
  `Papers.arxiv_2202_12158.ddpQExpansion_lineSearch_lt`.
* `Papers.arxiv_2202_12158.ddpQuu_lqr_eq`, `Papers.arxiv_2202_12158.ddpFeedbackGain_lqr_eq`,
  `Papers.arxiv_2202_12158.ddpUpdatedVxx_lqr_eq`,
  `Papers.arxiv_2202_12158.ddpQExpansion_lqr_completion_of_squares`.

## Source correspondence

Anchored to `arXiv:2202.12158v1`, `contents/3_tsoc_by_ut.tex` (Section 3.7, TSDDP solving
–).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_12158

open Matrix PaperLib

/-! ### Private matrix and vector quadratic-form helpers -/

section PrivateHelpers

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_pos {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) {v : m → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_pos hv

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) (v : m → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma dotProduct_mulVec_comm_transpose {n m : Type*} [Fintype n] [Fintype m]
    (x : n → ℝ) (M : Matrix n m ℝ) (y : m → ℝ) :
    y ⬝ᵥ (Mᵀ *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_mulVec y Mᵀ x, vecMul_transpose, dotProduct_comm]

end PrivateHelpers

/-! ### Section 2: Second-Order Bellman Expansion and DDP Backward Pass -/

section DDPQuadraticExpansion

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Second-order Taylor expansion of the Bellman Q-function in perturbations `(δx, δu)`:
`q₀ + Qx · δx + Qu · δu + (1 / 2) * (δx · Qxx δx + 2 (δx · Qxu δu) + δu · Quu δu)`. -/
noncomputable def ddpQExpansion (q₀ : ℝ) (Qx : n → ℝ) (Qu : m → ℝ) (Qxx : Matrix n n ℝ)
    (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ) (δx : n → ℝ) (δu : m → ℝ) : ℝ :=
  q₀ + Qx ⬝ᵥ δx + Qu ⬝ᵥ δu +
    (1 / 2) * (δx ⬝ᵥ (Qxx *ᵥ δx) + 2 * (δx ⬝ᵥ (Qxu *ᵥ δu)) + δu ⬝ᵥ (Quu *ᵥ δu))

/-- Definitional formula for `ddpQExpansion`. -/
theorem ddpQExpansion_def (q₀ : ℝ) (Qx : n → ℝ) (Qu : m → ℝ) (Qxx : Matrix n n ℝ)
    (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ) (δx : n → ℝ) (δu : m → ℝ) :
    ddpQExpansion q₀ Qx Qu Qxx Qxu Quu δx δu =
      q₀ + Qx ⬝ᵥ δx + Qu ⬝ᵥ δu +
        (1 / 2) * (δx ⬝ᵥ (Qxx *ᵥ δx) + 2 * (δx ⬝ᵥ (Qxu *ᵥ δu)) + δu ⬝ᵥ (Quu *ᵥ δu)) :=
  rfl

/-- Evaluation of `ddpQExpansion` at perturbations `(δx, δu)`. -/
@[simp, grind =]
lemma ddpQExpansion_apply (q₀ : ℝ) (Qx : n → ℝ) (Qu : m → ℝ) (Qxx : Matrix n n ℝ)
    (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ) (δx : n → ℝ) (δu : m → ℝ) :
    ddpQExpansion q₀ Qx Qu Qxx Qxu Quu δx δu =
      q₀ + Qx ⬝ᵥ δx + Qu ⬝ᵥ δu +
        (1 / 2) * (δx ⬝ᵥ (Qxx *ᵥ δx) + 2 * (δx ⬝ᵥ (Qxu *ᵥ δu)) + δu ⬝ᵥ (Quu *ᵥ δu)) :=
  rfl

/-- At zero perturbations `(0, 0)`, `ddpQExpansion` evaluates to `q₀`. -/
@[grind =]
lemma ddpQExpansion_zero_zero (q₀ : ℝ) (Qx : n → ℝ) (Qu : m → ℝ) (Qxx : Matrix n n ℝ)
    (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ) :
    ddpQExpansion q₀ Qx Qu Qxx Qxu Quu 0 0 = q₀ := by
  simp

end DDPQuadraticExpansion

section DDPBackwardPass

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- DDP feedforward control step `k = -Quu⁻¹ Qu`. -/
noncomputable def ddpFeedforward (Qu : m → ℝ) (Quu : Matrix m m ℝ) : m → ℝ :=
  -(Quu⁻¹ *ᵥ Qu)

/-- Definitional formula for `ddpFeedforward`. -/
theorem ddpFeedforward_def (Qu : m → ℝ) (Quu : Matrix m m ℝ) :
    ddpFeedforward Qu Quu = -(Quu⁻¹ *ᵥ Qu) :=
  rfl

/-- Coordinatewise evaluation of `ddpFeedforward`. -/
@[simp, grind =]
lemma ddpFeedforward_apply (Qu : m → ℝ) (Quu : Matrix m m ℝ) (i : m) :
    ddpFeedforward Qu Quu i = -(Quu⁻¹ *ᵥ Qu) i :=
  rfl

/-- At zero gradient `Qu = 0`, the DDP feedforward step vanishes. -/
@[simp, grind =]
lemma ddpFeedforward_zero (Quu : Matrix m m ℝ) :
    ddpFeedforward (0 : m → ℝ) Quu = 0 := by
  simp [ddpFeedforward_def]

/-- DDP linear feedback gain matrix `K = -Quu⁻¹ Qxuᵀ`. -/
noncomputable def ddpFeedbackGain (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ) : Matrix m n ℝ :=
  -(Quu⁻¹ * Qxuᵀ)

omit [Fintype n] in
/-- Definitional formula for `ddpFeedbackGain`. -/
theorem ddpFeedbackGain_def (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ) :
    ddpFeedbackGain Qxu Quu = -(Quu⁻¹ * Qxuᵀ) :=
  rfl

omit [Fintype n] in
/-- Entrywise evaluation of `ddpFeedbackGain`. -/
@[simp, grind =]
lemma ddpFeedbackGain_apply (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ) (i : m) (j : n) :
    ddpFeedbackGain Qxu Quu i j = -(Quu⁻¹ * Qxuᵀ) i j :=
  rfl

/-- Optimal affine control perturbation
`δu⋆(δx) = ddpFeedforward Qu Quu + ddpFeedbackGain Qxu Quu *ᵥ δx` minimizing the quadratic Bellman
Q-expansion. -/
noncomputable def ddpOptimalDeltaU (Qu : m → ℝ) (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ)
    (δx : n → ℝ) : m → ℝ :=
  ddpFeedforward Qu Quu + ddpFeedbackGain Qxu Quu *ᵥ δx

/-- Definitional formula for `ddpOptimalDeltaU`. -/
theorem ddpOptimalDeltaU_def (Qu : m → ℝ) (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ)
    (δx : n → ℝ) :
    ddpOptimalDeltaU Qu Qxu Quu δx = ddpFeedforward Qu Quu + ddpFeedbackGain Qxu Quu *ᵥ δx :=
  rfl

/-- Pointwise evaluation of `ddpOptimalDeltaU`. -/
@[simp, grind =]
lemma ddpOptimalDeltaU_apply (Qu : m → ℝ) (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ)
    (δx : n → ℝ) (i : m) :
    ddpOptimalDeltaU Qu Qxu Quu δx i =
      (ddpFeedforward Qu Quu + ddpFeedbackGain Qxu Quu *ᵥ δx) i :=
  rfl

/-- At zero state perturbation `δx = 0`, `ddpOptimalDeltaU` reduces to `ddpFeedforward`. -/
@[simp, grind =]
lemma ddpOptimalDeltaU_zero (Qu : m → ℝ) (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ) :
    ddpOptimalDeltaU Qu Qxu Quu (0 : n → ℝ) = ddpFeedforward Qu Quu := by
  simp [ddpOptimalDeltaU_def]

/-- Expected zero-order value change `ΔV = -(1 / 2) * Qu · (Quu⁻¹ Qu)` in the DDP backward
pass. -/
noncomputable def ddpDeltaV (Qu : m → ℝ) (Quu : Matrix m m ℝ) : ℝ :=
  -(1 / 2) * (Qu ⬝ᵥ (Quu⁻¹ *ᵥ Qu))

/-- Definitional formula for `ddpDeltaV`. -/
theorem ddpDeltaV_def (Qu : m → ℝ) (Quu : Matrix m m ℝ) :
    ddpDeltaV Qu Quu = -(1 / 2) * (Qu ⬝ᵥ (Quu⁻¹ *ᵥ Qu)) :=
  rfl

/-- Evaluation of `ddpDeltaV`. -/
@[simp, grind =]
lemma ddpDeltaV_eq (Qu : m → ℝ) (Quu : Matrix m m ℝ) :
    ddpDeltaV Qu Quu = -(1 / 2) * (Qu ⬝ᵥ (Quu⁻¹ *ᵥ Qu)) :=
  rfl

/-- At zero control gradient `Qu = 0`, `ddpDeltaV` vanishes. -/
@[grind =]
lemma ddpDeltaV_zero_qu (Quu : Matrix m m ℝ) :
    ddpDeltaV (0 : m → ℝ) Quu = 0 := by
  simp

/-- Updated value-function gradient `Vx = Qx - Qxu (Quu⁻¹ Qu)` in the DDP backward pass. -/
noncomputable def ddpUpdatedVx (Qx : n → ℝ) (Qu : m → ℝ) (Qxu : Matrix n m ℝ)
    (Quu : Matrix m m ℝ) : n → ℝ :=
  Qx - Qxu *ᵥ (Quu⁻¹ *ᵥ Qu)

omit [Fintype n] in
/-- Definitional formula for `ddpUpdatedVx`. -/
theorem ddpUpdatedVx_def (Qx : n → ℝ) (Qu : m → ℝ) (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ) :
    ddpUpdatedVx Qx Qu Qxu Quu = Qx - Qxu *ᵥ (Quu⁻¹ *ᵥ Qu) :=
  rfl

omit [Fintype n] in
/-- Coordinatewise evaluation of `ddpUpdatedVx`. -/
@[simp, grind =]
lemma ddpUpdatedVx_apply (Qx : n → ℝ) (Qu : m → ℝ) (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ)
    (i : n) :
    ddpUpdatedVx Qx Qu Qxu Quu i = (Qx - Qxu *ᵥ (Quu⁻¹ *ᵥ Qu)) i :=
  rfl

/-- Updated value-function Hessian `Vxx = Qxx - Qxu Quu⁻¹ Qxuᵀ` (the Schur complement of `Quu` in
the block Hessian) in the DDP backward pass. -/
noncomputable def ddpUpdatedVxx (Qxx : Matrix n n ℝ) (Qxu : Matrix n m ℝ)
    (Quu : Matrix m m ℝ) : Matrix n n ℝ :=
  Qxx - Qxu * Quu⁻¹ * Qxuᵀ

omit [Fintype n] in
/-- Definitional formula for `ddpUpdatedVxx`. -/
theorem ddpUpdatedVxx_def (Qxx : Matrix n n ℝ) (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ) :
    ddpUpdatedVxx Qxx Qxu Quu = Qxx - Qxu * Quu⁻¹ * Qxuᵀ :=
  rfl

omit [Fintype n] in
/-- Entrywise evaluation of `ddpUpdatedVxx`. -/
@[simp, grind =]
lemma ddpUpdatedVxx_apply (Qxx : Matrix n n ℝ) (Qxu : Matrix n m ℝ) (Quu : Matrix m m ℝ)
    (i j : n) :
    ddpUpdatedVxx Qxx Qxu Quu i j = (Qxx - Qxu * Quu⁻¹ * Qxuᵀ) i j :=
  rfl

omit [Fintype n] in
/-- `ddpUpdatedVxx` preserves symmetry whenever `Qxx` and `Quu` are symmetric. -/
theorem isSymm_ddpUpdatedVxx {Qxx : Matrix n n ℝ} (Qxu : Matrix n m ℝ) {Quu : Matrix m m ℝ}
    (hQxx : Qxx.IsSymm) (hQuu : Quu.IsSymm) :
    (ddpUpdatedVxx Qxx Qxu Quu).IsSymm := by
  rw [ddpUpdatedVxx_def]
  refine hQxx.sub ?_
  have htr : (Qxuᵀ)ᵀ = Qxu := transpose_transpose Qxu
  simpa [htr, Matrix.mul_assoc] using isSymm_transpose_mul_mul Qxuᵀ hQuu.inv

/-- **Exact completion-of-squares identity for the DDP Q-expansion**: whenever `Quu` is positive
definite, `ddpQExpansion` decomposes into the updated quadratic value function in `δx` plus the
exact `Quu`-norm penalty `(1 / 2) * (δu - δu⋆) · (Quu (δu - δu⋆))`. -/
theorem ddpQExpansion_completion_of_squares (q₀ : ℝ) (Qx : n → ℝ) (Qu : m → ℝ)
    (Qxx : Matrix n n ℝ) (Qxu : Matrix n m ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef)
    (δx : n → ℝ) (δu : m → ℝ) :
    ddpQExpansion q₀ Qx Qu Qxx Qxu Quu δx δu =
      (q₀ + ddpDeltaV Qu Quu) + (ddpUpdatedVx Qx Qu Qxu Quu) ⬝ᵥ δx +
        (1 / 2) * (δx ⬝ᵥ (ddpUpdatedVxx Qxx Qxu Quu *ᵥ δx)) +
        (1 / 2) * ((δu - ddpOptimalDeltaU Qu Qxu Quu δx) ⬝ᵥ
          (Quu *ᵥ (δu - ddpOptimalDeltaU Qu Qxu Quu δx))) := by
  have hQuuSymm : Quu.IsSymm := hQuu.isHermitian.isSymm
  have hQuuUnit : IsUnit Quu := hQuu.isUnit
  have hMulInv : Quu * Quu⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Quu ((isUnit_iff_isUnit_det Quu).mp hQuuUnit)
  have hInvSymm : (Quu⁻¹).IsSymm := hQuuSymm.inv
  let v := ddpOptimalDeltaU Qu Qxu Quu δx
  have hQuu_v : Quu *ᵥ v = -(Qu + Qxuᵀ *ᵥ δx) := by
    dsimp only [v]
    rw [ddpOptimalDeltaU_def, ddpFeedforward_def, ddpFeedbackGain_def, mulVec_add,
      mulVec_neg, mulVec_mulVec, hMulInv, Matrix.one_mulVec,
      neg_mulVec, mulVec_neg, ← mulVec_mulVec,
      mulVec_mulVec (M := Quu) (N := Quu⁻¹) (v := Qxuᵀ *ᵥ δx),
      hMulInv, Matrix.one_mulVec, neg_add]
  have h_diff_quad : (δu - v) ⬝ᵥ (Quu *ᵥ (δu - v)) =
      δu ⬝ᵥ (Quu *ᵥ δu) - 2 * (δu ⬝ᵥ (Quu *ᵥ v)) + v ⬝ᵥ (Quu *ᵥ v) := by
    simp only [sub_eq_add_neg, mulVec_add, mulVec_neg, dotProduct_add, add_dotProduct,
      dotProduct_neg, neg_dotProduct, Matrix.IsSymm.dotProduct_mulVec_comm hQuuSymm]
    ring
  have h_cross : δu ⬝ᵥ (Quu *ᵥ v) = -(Qu ⬝ᵥ δu + δx ⬝ᵥ (Qxu *ᵥ δu)) := by
    rw [hQuu_v, dotProduct_neg, dotProduct_add, dotProduct_comm δu Qu,
      dotProduct_mulVec_comm_transpose]
  have h_vv : v ⬝ᵥ (Quu *ᵥ v) =
      Qu ⬝ᵥ (Quu⁻¹ *ᵥ Qu) + 2 * ((Qxu *ᵥ (Quu⁻¹ *ᵥ Qu)) ⬝ᵥ δx) +
        δx ⬝ᵥ ((Qxu * Quu⁻¹ * Qxuᵀ) *ᵥ δx) := by
    dsimp only [v]
    rw [hQuu_v, ddpOptimalDeltaU_def, ddpFeedforward_def, ddpFeedbackGain_def]
    simp only [add_dotProduct, dotProduct_add, neg_dotProduct, dotProduct_neg]
    have h1 : (Quu⁻¹ *ᵥ Qu) ⬝ᵥ Qu = Qu ⬝ᵥ (Quu⁻¹ *ᵥ Qu) := dotProduct_comm _ _
    have h2 : (Quu⁻¹ *ᵥ Qu) ⬝ᵥ (Qxuᵀ *ᵥ δx) = (Qxu *ᵥ (Quu⁻¹ *ᵥ Qu)) ⬝ᵥ δx :=
      (dotProduct_mulVec_comm_transpose δx Qxu (Quu⁻¹ *ᵥ Qu)).trans (dotProduct_comm _ _)
    have h3 : (-(Quu⁻¹ * Qxuᵀ) *ᵥ δx) ⬝ᵥ Qu = -((Qxu *ᵥ (Quu⁻¹ *ᵥ Qu)) ⬝ᵥ δx) := by
      rw [neg_mulVec, neg_dotProduct, ← mulVec_mulVec, dotProduct_comm,
        Matrix.IsSymm.dotProduct_mulVec_comm hInvSymm, dotProduct_comm (Qxuᵀ *ᵥ δx),
        dotProduct_mulVec_comm_transpose, dotProduct_comm]
    have h4 : (-(Quu⁻¹ * Qxuᵀ) *ᵥ δx) ⬝ᵥ (Qxuᵀ *ᵥ δx) =
        -(δx ⬝ᵥ ((Qxu * Quu⁻¹ * Qxuᵀ) *ᵥ δx)) := by
      rw [neg_mulVec, neg_dotProduct, ← mulVec_mulVec,
        dotProduct_mulVec_comm_transpose δx Qxu (Quu⁻¹ *ᵥ (Qxuᵀ *ᵥ δx))]
      simp only [mulVec_mulVec, ← Matrix.mul_assoc]
    rw [h1, h2, h3, h4]
    ring
  have h_vx : ddpUpdatedVx Qx Qu Qxu Quu ⬝ᵥ δx =
      Qx ⬝ᵥ δx - (Qxu *ᵥ (Quu⁻¹ *ᵥ Qu)) ⬝ᵥ δx := by
    rw [ddpUpdatedVx_def, sub_dotProduct]
  have h_vxx : δx ⬝ᵥ (ddpUpdatedVxx Qxx Qxu Quu *ᵥ δx) =
      δx ⬝ᵥ (Qxx *ᵥ δx) - δx ⬝ᵥ ((Qxu * Quu⁻¹ * Qxuᵀ) *ᵥ δx) := by
    rw [ddpUpdatedVxx_def, sub_mulVec, dotProduct_sub]
  rw [ddpQExpansion_def, ddpDeltaV_def, h_vx, h_vxx, h_diff_quad, h_cross, h_vv]
  ring

/-- Value of `ddpQExpansion` at the optimal perturbation `ddpOptimalDeltaU Qu Qxu Quu δx`. -/
theorem ddpQExpansion_optimal (q₀ : ℝ) (Qx : n → ℝ) (Qu : m → ℝ) (Qxx : Matrix n n ℝ)
    (Qxu : Matrix n m ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) (δx : n → ℝ) :
    ddpQExpansion q₀ Qx Qu Qxx Qxu Quu δx (ddpOptimalDeltaU Qu Qxu Quu δx) =
      (q₀ + ddpDeltaV Qu Quu) + (ddpUpdatedVx Qx Qu Qxu Quu) ⬝ᵥ δx +
        (1 / 2) * (δx ⬝ᵥ (ddpUpdatedVxx Qxx Qxu Quu *ᵥ δx)) := by
  rw [ddpQExpansion_completion_of_squares q₀ Qx Qu Qxx Qxu hQuu]
  simp

/-- Pointwise lower bound: `ddpOptimalDeltaU Qu Qxu Quu δx` minimizes `ddpQExpansion` over all
control perturbations `δu : m → ℝ`. -/
theorem ddpQExpansion_ge (q₀ : ℝ) (Qx : n → ℝ) (Qu : m → ℝ) (Qxx : Matrix n n ℝ)
    (Qxu : Matrix n m ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) (δx : n → ℝ) (δu : m → ℝ) :
    ddpQExpansion q₀ Qx Qu Qxx Qxu Quu δx (ddpOptimalDeltaU Qu Qxu Quu δx) ≤
      ddpQExpansion q₀ Qx Qu Qxx Qxu Quu δx δu := by
  rw [ddpQExpansion_optimal q₀ Qx Qu Qxx Qxu hQuu δx,
    ddpQExpansion_completion_of_squares q₀ Qx Qu Qxx Qxu hQuu δx δu]
  exact le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (posSemidef_quad_nonneg hQuu.posSemidef _))

/-- Strict descent for any non-optimal control perturbation `δu ≠ ddpOptimalDeltaU Qu Qxu Quu δx`
when `Quu` is positive definite. -/
theorem ddpQExpansion_lt_of_ne (q₀ : ℝ) (Qx : n → ℝ) (Qu : m → ℝ) (Qxx : Matrix n n ℝ)
    (Qxu : Matrix n m ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) (δx : n → ℝ) {δu : m → ℝ}
    (hne : δu ≠ ddpOptimalDeltaU Qu Qxu Quu δx) :
    ddpQExpansion q₀ Qx Qu Qxx Qxu Quu δx (ddpOptimalDeltaU Qu Qxu Quu δx) <
      ddpQExpansion q₀ Qx Qu Qxx Qxu Quu δx δu := by
  rw [ddpQExpansion_optimal q₀ Qx Qu Qxx Qxu hQuu δx,
    ddpQExpansion_completion_of_squares q₀ Qx Qu Qxx Qxu hQuu δx δu]
  exact lt_add_of_pos_right _
    (mul_pos (by norm_num) (posDef_quad_pos hQuu (sub_ne_zero.mpr hne)))

/-- **Global quadratic optimality and uniqueness of the DDP control update**: when `Quu.PosDef`,
`ddpOptimalDeltaU Qu Qxu Quu δx` is the unique global minimizer of `δu ↦ ddpQExpansion ... δx δu`
over all `δu : m → ℝ`. -/
theorem ddpOptimalDeltaU_is_unique_minimizer (q₀ : ℝ) (Qx : n → ℝ) (Qu : m → ℝ)
    (Qxx : Matrix n n ℝ) (Qxu : Matrix n m ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef)
    (δx : n → ℝ) :
    (∀ δu : m → ℝ,
      ddpQExpansion q₀ Qx Qu Qxx Qxu Quu δx (ddpOptimalDeltaU Qu Qxu Quu δx) ≤
        ddpQExpansion q₀ Qx Qu Qxx Qxu Quu δx δu) ∧
    (∀ δu : m → ℝ,
      ddpQExpansion q₀ Qx Qu Qxx Qxu Quu δx δu =
        ddpQExpansion q₀ Qx Qu Qxx Qxu Quu δx (ddpOptimalDeltaU Qu Qxu Quu δx) ↔
          δu = ddpOptimalDeltaU Qu Qxu Quu δx) := by
  refine ⟨fun δu ↦ ddpQExpansion_ge q₀ Qx Qu Qxx Qxu hQuu δx δu, fun δu ↦ ?_⟩
  rw [ddpQExpansion_completion_of_squares q₀ Qx Qu Qxx Qxu hQuu δx δu,
    ddpQExpansion_optimal q₀ Qx Qu Qxx Qxu hQuu δx, add_eq_left, mul_eq_zero,
    or_iff_right (by norm_num), posDef_quad_eq_zero_iff hQuu, sub_eq_zero]

/-- Nonpositivity of the DDP value-function reduction `ddpDeltaV Qu Quu ≤ 0` when `Quu` is
positive definite. -/
theorem ddpDeltaV_nonpos (Qu : m → ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) :
    ddpDeltaV Qu Quu ≤ 0 := by
  rw [ddpDeltaV_def]
  have hnn : 0 ≤ Qu ⬝ᵥ (Quu⁻¹ *ᵥ Qu) := posSemidef_quad_nonneg hQuu.inv.posSemidef Qu
  linarith

/-- Exact characterization of strict DDP cost descent: when `Quu` is positive definite,
`ddpDeltaV Qu Quu < 0` if and only if `Qu ≠ 0`. -/
theorem ddpDeltaV_neg_iff (Qu : m → ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) :
    ddpDeltaV Qu Quu < 0 ↔ Qu ≠ 0 := by
  rw [ddpDeltaV_def]
  constructor
  · intro h h0
    subst h0
    simp at h
  · intro hne
    have hpos : 0 < Qu ⬝ᵥ (Quu⁻¹ *ᵥ Qu) := posDef_quad_pos hQuu.inv hne
    linarith

/-- Strict descent in the DDP backward pass whenever `Quu` is positive definite and `Qu ≠ 0`. -/
theorem ddpDeltaV_neg_of_ne_zero {Qu : m → ℝ} {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef)
    (hQu : Qu ≠ 0) :
    ddpDeltaV Qu Quu < 0 :=
  (ddpDeltaV_neg_iff Qu hQuu).mpr hQu

omit [Fintype n] in
/-- **Schur-complement equivalence for the DDP backward pass**: when `Quu` is positive definite,
the joint block Hessian `Matrix.fromBlocks Qxx Qxu Qxuᵀ Quu` is positive semidefinite if and only if
the updated value Hessian `ddpUpdatedVxx Qxx Qxu Quu` is positive semidefinite. -/
theorem posSemidef_fromBlocks_iff_ddpUpdatedVxx [Finite n] (Qxx : Matrix n n ℝ)
    (Qxu : Matrix n m ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef) :
    (Matrix.fromBlocks Qxx Qxu Qxuᵀ Quu).PosSemidef ↔
      (ddpUpdatedVxx Qxx Qxu Quu).PosSemidef := by
  cases nonempty_fintype n
  let instInvQuu : Invertible Quu := hQuu.isUnit.invertible
  simpa only [ddpUpdatedVxx_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.fromBlocks₂₂ Qxx Qxu hQuu

omit [Fintype n] in
/-- **Schur-complement positive-semidefiniteness preservation**: if the joint Q-function Hessian
`Matrix.fromBlocks Qxx Qxu Qxuᵀ Quu` is positive semidefinite and `Quu` is positive definite, then
the DDP updated value Hessian `ddpUpdatedVxx Qxx Qxu Quu` is positive semidefinite. -/
theorem ddpUpdatedVxx_posSemidef [Finite n] {Qxx : Matrix n n ℝ} {Qxu : Matrix n m ℝ}
    {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef)
    (hH : (Matrix.fromBlocks Qxx Qxu Qxuᵀ Quu).PosSemidef) :
    (ddpUpdatedVxx Qxx Qxu Quu).PosSemidef :=
  (posSemidef_fromBlocks_iff_ddpUpdatedVxx Qxx Qxu hQuu).mp hH

end DDPBackwardPass

/-! ### Section 3: Affine-Stage Backward Propagation, Forward Rollout, and Riccati Bridge -/

section DDPStageAndForward

variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Second-order DDP stage propagation identity**: substituting linearized dynamics
`δx' = A *ᵥ δx + B *ᵥ δu` into the next-stage quadratic value expansion
`V'₀ + V'x · δx' + (1 / 2) (δx' · V'xx δx')` (with symmetric `V'xx`) and adding the stage
expansion `(ℓ₀, ℓx, ℓu, ℓxx, ℓxu, ℓuu)` produces `ddpQExpansion` with coefficients
`(ℓ₀ + V'₀, ℓx + Aᵀ V'x, ℓu + Bᵀ V'x, ℓxx + Aᵀ V'xx A, ℓxu + Aᵀ V'xx B, ℓuu + Bᵀ V'xx B)`. -/
theorem ddpStageQExpansion_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (ℓ₀ : ℝ) (ℓx : n → ℝ) (ℓu : m → ℝ) (ℓxx : Matrix n n ℝ) (ℓxu : Matrix n m ℝ)
    (ℓuu : Matrix m m ℝ) (V'₀ : ℝ) (V'x : n → ℝ) {V'xx : Matrix n n ℝ}
    (hV'xx : V'xx.IsSymm) (δx : n → ℝ) (δu : m → ℝ) :
    ddpQExpansion (ℓ₀ + V'₀) (ℓx + Aᵀ *ᵥ V'x) (ℓu + Bᵀ *ᵥ V'x)
        (ℓxx + Aᵀ * V'xx * A) (ℓxu + Aᵀ * V'xx * B) (ℓuu + Bᵀ * V'xx * B) δx δu =
      ddpQExpansion ℓ₀ ℓx ℓu ℓxx ℓxu ℓuu δx δu +
        (V'₀ + V'x ⬝ᵥ (A *ᵥ δx + B *ᵥ δu) +
          (1 / 2) * ((A *ᵥ δx + B *ᵥ δu) ⬝ᵥ (V'xx *ᵥ (A *ᵥ δx + B *ᵥ δu)))) := by
  have h1 : (Aᵀ *ᵥ V'x) ⬝ᵥ δx = V'x ⬝ᵥ (A *ᵥ δx) := by
    rw [dotProduct_comm, dotProduct_mulVec_comm_transpose]
  have h2 : (Bᵀ *ᵥ V'x) ⬝ᵥ δu = V'x ⬝ᵥ (B *ᵥ δu) := by
    rw [dotProduct_comm, dotProduct_mulVec_comm_transpose]
  have h3 : δx ⬝ᵥ ((Aᵀ * V'xx * B) *ᵥ δu) = (A *ᵥ δx) ⬝ᵥ (V'xx *ᵥ (B *ᵥ δu)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec δx Aᵀ (V'xx *ᵥ (B *ᵥ δu)), vecMul_transpose]
  have hquad :
      (A *ᵥ δx + B *ᵥ δu) ⬝ᵥ (V'xx *ᵥ (A *ᵥ δx + B *ᵥ δu)) =
        (A *ᵥ δx) ⬝ᵥ (V'xx *ᵥ (A *ᵥ δx)) + 2 * ((A *ᵥ δx) ⬝ᵥ (V'xx *ᵥ (B *ᵥ δu))) +
          (B *ᵥ δu) ⬝ᵥ (V'xx *ᵥ (B *ᵥ δu)) := by
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      Matrix.IsSymm.dotProduct_mulVec_comm hV'xx (x := B *ᵥ δu) (y := A *ᵥ δx)]
    ring
  rw [ddpQExpansion_def, ddpQExpansion_def, add_dotProduct, add_dotProduct,
    add_mulVec, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, dotProduct_add,
    dotProduct_add, h1, h2, h3, dotProduct_transpose_mul_mul_mulVec A V'xx δx,
    dotProduct_transpose_mul_mul_mulVec B V'xx δu, hquad]
  ring

omit [Fintype m] in
/-- Joint block-Hessian positive semidefiniteness for a second-order DDP stage whenever the stage
cost Hessian `Matrix.fromBlocks ℓxx ℓxu ℓxuᵀ ℓuu` and propagated value Hessian `V'xx` are positive
semidefinite. -/
theorem posSemidef_ddpStageHessian [Finite m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {ℓxx : Matrix n n ℝ} {ℓxu : Matrix n m ℝ} {ℓuu : Matrix m m ℝ} {V'xx : Matrix n n ℝ}
    (hStage : (Matrix.fromBlocks ℓxx ℓxu ℓxuᵀ ℓuu).PosSemidef) (hV'xx : V'xx.PosSemidef) :
    (Matrix.fromBlocks (ℓxx + Aᵀ * V'xx * A) (ℓxu + Aᵀ * V'xx * B)
      (ℓxu + Aᵀ * V'xx * B)ᵀ (ℓuu + Bᵀ * V'xx * B)).PosSemidef := by
  cases nonempty_fintype m
  have hV'xxSymm : V'xx.IsSymm := hV'xx.isHermitian.isSymm
  have hStageSymm := Matrix.isSymm_fromBlocks_iff.mp hStage.isHermitian.isSymm
  have htr : (ℓxu + Aᵀ * V'xx * B)ᵀ = ℓxuᵀ + Bᵀ * V'xx * A := by
    rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hV'xxSymm.eq,
      Matrix.mul_assoc]
  have hsymm :
      (Matrix.fromBlocks (ℓxx + Aᵀ * V'xx * A) (ℓxu + Aᵀ * V'xx * B)
        (ℓxu + Aᵀ * V'xx * B)ᵀ (ℓuu + Bᵀ * V'xx * B)).IsHermitian := by
    rw [Matrix.isHermitian_fromBlocks_iff]
    refine ⟨?_, ?_, ?_⟩
    · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hStageSymm.1.add (isSymm_transpose_mul_mul A hV'xxSymm)
    · simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hStageSymm.2.2.2.add (isSymm_transpose_mul_mul B hV'xxSymm)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun z ↦ ?_
  rw [Matrix.dotProduct_block]
  simp only [star_trivial]
  have h3 : (z ∘ Sum.inl) ⬝ᵥ ((Aᵀ * V'xx * B) *ᵥ (z ∘ Sum.inr)) =
      (A *ᵥ (z ∘ Sum.inl)) ⬝ᵥ (V'xx *ᵥ (B *ᵥ (z ∘ Sum.inr))) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec (z ∘ Sum.inl) Aᵀ (V'xx *ᵥ (B *ᵥ (z ∘ Sum.inr))), vecMul_transpose]
  have h4 : (z ∘ Sum.inr) ⬝ᵥ ((Bᵀ * V'xx * A) *ᵥ (z ∘ Sum.inl)) =
      (A *ᵥ (z ∘ Sum.inl)) ⬝ᵥ (V'xx *ᵥ (B *ᵥ (z ∘ Sum.inr))) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec (z ∘ Sum.inr) Bᵀ (V'xx *ᵥ (A *ᵥ (z ∘ Sum.inl))), vecMul_transpose,
      Matrix.IsSymm.dotProduct_mulVec_comm hV'xxSymm]
  have hquad :
      (A *ᵥ (z ∘ Sum.inl) + B *ᵥ (z ∘ Sum.inr)) ⬝ᵥ
          (V'xx *ᵥ (A *ᵥ (z ∘ Sum.inl) + B *ᵥ (z ∘ Sum.inr))) =
        (A *ᵥ (z ∘ Sum.inl)) ⬝ᵥ (V'xx *ᵥ (A *ᵥ (z ∘ Sum.inl))) +
          2 * ((A *ᵥ (z ∘ Sum.inl)) ⬝ᵥ (V'xx *ᵥ (B *ᵥ (z ∘ Sum.inr)))) +
          (B *ᵥ (z ∘ Sum.inr)) ⬝ᵥ (V'xx *ᵥ (B *ᵥ (z ∘ Sum.inr))) := by
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      Matrix.IsSymm.dotProduct_mulVec_comm hV'xxSymm
        (x := B *ᵥ (z ∘ Sum.inr)) (y := A *ᵥ (z ∘ Sum.inl))]
    ring
  have h1nonneg :
      0 ≤ (z ∘ Sum.inl) ⬝ᵥ (ℓxx *ᵥ (z ∘ Sum.inl)) + (z ∘ Sum.inl) ⬝ᵥ (ℓxu *ᵥ (z ∘ Sum.inr)) +
        ((z ∘ Sum.inr) ⬝ᵥ (ℓxuᵀ *ᵥ (z ∘ Sum.inl)) + (z ∘ Sum.inr) ⬝ᵥ (ℓuu *ᵥ (z ∘ Sum.inr))) := by
    simpa [star_trivial, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.fromBlocks_mulVec,
      Matrix.dotProduct_block, dotProduct_add] using
      hStage.dotProduct_mulVec_nonneg (Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr))
  have h2nonneg := posSemidef_quad_nonneg hV'xx (A *ᵥ (z ∘ Sum.inl) + B *ᵥ (z ∘ Sum.inr))
  have hsplit := Matrix.fromBlocks_mulVec (ℓxx + Aᵀ * V'xx * A) (ℓxu + Aᵀ * V'xx * B)
    (ℓxu + Aᵀ * V'xx * B)ᵀ (ℓuu + Bᵀ * V'xx * B) z
  rw [hsplit]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [htr, add_mulVec, add_mulVec, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_add,
    dotProduct_transpose_mul_mul_mulVec A V'xx (z ∘ Sum.inl),
    dotProduct_transpose_mul_mul_mulVec B V'xx (z ∘ Sum.inr), h3, h4]
  linarith

/-- Preservation of positive semidefiniteness of `ddpUpdatedVxx` across a full second-order DDP
stage whenever `Matrix.fromBlocks ℓxx ℓxu ℓxuᵀ ℓuu` and `V'xx` are positive semidefinite and
`ℓuu + Bᵀ * V'xx * B` is positive definite. -/
theorem posSemidef_ddpUpdatedVxx_of_stage [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {ℓxx : Matrix n n ℝ} {ℓxu : Matrix n m ℝ} {ℓuu : Matrix m m ℝ} {V'xx : Matrix n n ℝ}
    (hStage : (Matrix.fromBlocks ℓxx ℓxu ℓxuᵀ ℓuu).PosSemidef) (hV'xx : V'xx.PosSemidef)
    (hQuu : (ℓuu + Bᵀ * V'xx * B).PosDef) :
    (ddpUpdatedVxx (ℓxx + Aᵀ * V'xx * A) (ℓxu + Aᵀ * V'xx * B)
      (ℓuu + Bᵀ * V'xx * B)).PosSemidef :=
  ddpUpdatedVxx_posSemidef hQuu (posSemidef_ddpStageHessian A B hStage hV'xx)

/-- Closed-loop DDP forward rollout trajectory starting from `x₀` with step size `α : ℝ`,
nominal state trajectory `xNom`, nominal control sequence `uNom`, feedforward corrections `kFF`, and
feedback gains `KFB`, built via `Dynamics.stateRollout`. -/
def ddpForwardTrajectory (F : ℕ → (n → ℝ) → (m → ℝ) → (n → ℝ))
    (xNom : ℕ → n → ℝ) (uNom : ℕ → m → ℝ) (kFF : ℕ → m → ℝ)
    (KFB : ℕ → Matrix m n ℝ) (α : ℝ) (x₀ : n → ℝ) : ℕ → n → ℝ :=
  Dynamics.stateRollout
    (fun t x (_ : Unit) ↦ F t x (uNom t + α • kFF t + KFB t *ᵥ (x - xNom t))) x₀ (fun _ ↦ ())

omit [Fintype m] in
/-- Definitional characterization of `ddpForwardTrajectory`. -/
theorem ddpForwardTrajectory_def (F : ℕ → (n → ℝ) → (m → ℝ) → (n → ℝ))
    (xNom : ℕ → n → ℝ) (uNom : ℕ → m → ℝ) (kFF : ℕ → m → ℝ)
    (KFB : ℕ → Matrix m n ℝ) (α : ℝ) (x₀ : n → ℝ) :
    ddpForwardTrajectory F xNom uNom kFF KFB α x₀ =
      Dynamics.stateRollout
        (fun t x (_ : Unit) ↦ F t x (uNom t + α • kFF t + KFB t *ᵥ (x - xNom t)))
        x₀ (fun _ ↦ ()) :=
  rfl

omit [Fintype m] in
/-- At step `0`, `ddpForwardTrajectory` equals the initial state `x₀`. -/
@[simp, grind =]
lemma ddpForwardTrajectory_zero (F : ℕ → (n → ℝ) → (m → ℝ) → (n → ℝ))
    (xNom : ℕ → n → ℝ) (uNom : ℕ → m → ℝ) (kFF : ℕ → m → ℝ)
    (KFB : ℕ → Matrix m n ℝ) (α : ℝ) (x₀ : n → ℝ) :
    ddpForwardTrajectory F xNom uNom kFF KFB α x₀ 0 = x₀ :=
  rfl

omit [Fintype m] in
/-- One-step recursion for `ddpForwardTrajectory`. -/
@[simp, grind =]
lemma ddpForwardTrajectory_succ (F : ℕ → (n → ℝ) → (m → ℝ) → (n → ℝ))
    (xNom : ℕ → n → ℝ) (uNom : ℕ → m → ℝ) (kFF : ℕ → m → ℝ)
    (KFB : ℕ → Matrix m n ℝ) (α : ℝ) (x₀ : n → ℝ) (t : ℕ) :
    ddpForwardTrajectory F xNom uNom kFF KFB α x₀ (t + 1) =
      F t (ddpForwardTrajectory F xNom uNom kFF KFB α x₀ t)
        (uNom t + α • kFF t +
          KFB t *ᵥ (ddpForwardTrajectory F xNom uNom kFF KFB α x₀ t - xNom t)) :=
  rfl

/-- Updated control sequence produced along `ddpForwardTrajectory`:
`uNom t + α • kFF t + KFB t *ᵥ (xNew t - xNom t)`. -/
def ddpForwardControl (F : ℕ → (n → ℝ) → (m → ℝ) → (n → ℝ))
    (xNom : ℕ → n → ℝ) (uNom : ℕ → m → ℝ) (kFF : ℕ → m → ℝ)
    (KFB : ℕ → Matrix m n ℝ) (α : ℝ) (x₀ : n → ℝ) (t : ℕ) : m → ℝ :=
  uNom t + α • kFF t + KFB t *ᵥ (ddpForwardTrajectory F xNom uNom kFF KFB α x₀ t - xNom t)

omit [Fintype m] in
/-- Definitional formula for `ddpForwardControl`. -/
theorem ddpForwardControl_def (F : ℕ → (n → ℝ) → (m → ℝ) → (n → ℝ))
    (xNom : ℕ → n → ℝ) (uNom : ℕ → m → ℝ) (kFF : ℕ → m → ℝ)
    (KFB : ℕ → Matrix m n ℝ) (α : ℝ) (x₀ : n → ℝ) (t : ℕ) :
    ddpForwardControl F xNom uNom kFF KFB α x₀ t =
      uNom t + α • kFF t +
        KFB t *ᵥ (ddpForwardTrajectory F xNom uNom kFF KFB α x₀ t - xNom t) :=
  rfl

omit [Fintype m] in
/-- Pointwise evaluation of `ddpForwardControl`. -/
@[simp, grind =]
lemma ddpForwardControl_apply (F : ℕ → (n → ℝ) → (m → ℝ) → (n → ℝ))
    (xNom : ℕ → n → ℝ) (uNom : ℕ → m → ℝ) (kFF : ℕ → m → ℝ)
    (KFB : ℕ → Matrix m n ℝ) (α : ℝ) (x₀ : n → ℝ) (t : ℕ) (i : m) :
    ddpForwardControl F xNom uNom kFF KFB α x₀ t i =
      (uNom t + α • kFF t +
        KFB t *ᵥ (ddpForwardTrajectory F xNom uNom kFF KFB α x₀ t - xNom t)) i :=
  rfl

omit [Fintype m] in
/-- At zero line-search step size `α = 0`, `ddpForwardTrajectory` and `ddpForwardControl` leave
the nominal rollout `Dynamics.stateRollout F x₀ uNom` and `uNom` fixed. -/
theorem ddpForwardTrajectory_zero_step (F : ℕ → (n → ℝ) → (m → ℝ) → (n → ℝ))
    (uNom : ℕ → m → ℝ) (kFF : ℕ → m → ℝ) (KFB : ℕ → Matrix m n ℝ) (x₀ : n → ℝ) (t : ℕ) :
    ddpForwardTrajectory F (Dynamics.stateRollout F x₀ uNom) uNom kFF KFB 0 x₀ t =
        Dynamics.stateRollout F x₀ uNom t ∧
      ddpForwardControl F (Dynamics.stateRollout F x₀ uNom) uNom kFF KFB 0 x₀ t = uNom t := by
  have htraj : ∀ s : ℕ,
      ddpForwardTrajectory F (Dynamics.stateRollout F x₀ uNom) uNom kFF KFB 0 x₀ s =
        Dynamics.stateRollout F x₀ uNom s := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [ddpForwardTrajectory_succ, ih, sub_self, mulVec_zero, zero_smul, add_zero, add_zero,
        Dynamics.stateRollout_succ]
  refine ⟨htraj t, ?_⟩
  rw [ddpForwardControl_def, htraj t, sub_self, mulVec_zero, zero_smul, add_zero, add_zero]

/-- Exact quadratic cost formula along the DDP backtracking line-search step
`α • ddpFeedforward Qu Quu` at `δx = 0` when `Quu` is positive definite:
`ddpQExpansion q₀ Qx Qu Qxx Qxu Quu 0 (α • ddpFeedforward Qu Quu) =
  q₀ - α * (1 - α / 2) * (Qu ⬝ᵥ (Quu⁻¹ *ᵥ Qu))`. -/
theorem ddpQExpansion_lineSearch_eq [DecidableEq m] (q₀ : ℝ) (Qx : n → ℝ) (Qu : m → ℝ)
    (Qxx : Matrix n n ℝ) (Qxu : Matrix n m ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef)
    (α : ℝ) :
    ddpQExpansion q₀ Qx Qu Qxx Qxu Quu 0 (α • ddpFeedforward Qu Quu) =
      q₀ - α * (1 - α / 2) * (Qu ⬝ᵥ (Quu⁻¹ *ᵥ Qu)) := by
  have hMulInv : Quu * Quu⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Quu ((isUnit_iff_isUnit_det Quu).mp hQuu.isUnit)
  rw [ddpQExpansion_def, ddpFeedforward_def]
  simp only [dotProduct_zero, zero_dotProduct, mulVec_zero, zero_add, add_zero, mul_zero]
  rw [dotProduct_smul, dotProduct_neg, mulVec_smul, mulVec_neg, dotProduct_smul, smul_dotProduct,
    mulVec_mulVec, hMulInv, Matrix.one_mulVec, dotProduct_neg, neg_dotProduct,
    dotProduct_comm (Quu⁻¹ *ᵥ Qu) Qu]
  simp only [smul_eq_mul]
  ring

/-- **Line-search strict descent guarantee**: for `Quu.PosDef`, `Qu ≠ 0`, and any step size
`α ∈ (0, 2)` (in particular all standard backtracking steps `α ∈ (0, 1]`), the quadratic model
strictly decreases: `ddpQExpansion q₀ Qx Qu Qxx Qxu Quu 0 (α • ddpFeedforward Qu Quu) < q₀`. -/
theorem ddpQExpansion_lineSearch_lt [DecidableEq m] (q₀ : ℝ) (Qx : n → ℝ) (Qu : m → ℝ)
    (Qxx : Matrix n n ℝ) (Qxu : Matrix n m ℝ) {Quu : Matrix m m ℝ} (hQuu : Quu.PosDef)
    (hQu : Qu ≠ 0) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ddpQExpansion q₀ Qx Qu Qxx Qxu Quu 0 (α • ddpFeedforward Qu Quu) < q₀ := by
  rw [ddpQExpansion_lineSearch_eq q₀ Qx Qu Qxx Qxu hQuu α]
  have hpos : 0 < Qu ⬝ᵥ (Quu⁻¹ *ᵥ Qu) := posDef_quad_pos hQuu.inv hQu
  have h1 : 0 < 1 - α / 2 := by linarith
  have hterm : 0 < α * (1 - α / 2) * (Qu ⬝ᵥ (Quu⁻¹ *ᵥ Qu)) := mul_pos (mul_pos hα0 h1) hpos
  linarith

section RiccatiBridge

variable [DecidableEq m]

omit [Fintype m] [DecidableEq m] in
/-- Identification of the LQ DDP control Hessian `R + Bᵀ Vxx B` with
`Matrix.lqrControlHessian B R Vxx`. -/
theorem ddpQuu_lqr_eq (B : Matrix n m ℝ) (R : Matrix m m ℝ) (Vxx : Matrix n n ℝ) :
    R + Bᵀ * Vxx * B = Matrix.lqrControlHessian B R Vxx :=
  (Matrix.lqrControlHessian_def B R Vxx).symm

/-- Identification of the LQ DDP feedback gain `ddpFeedbackGain (Aᵀ * Vxx * B) (R + Bᵀ * Vxx * B)`
with `-Matrix.lqrGain A B R Vxx` when `Vxx` is symmetric. -/
theorem ddpFeedbackGain_lqr_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    {Vxx : Matrix n n ℝ} (hVxx : Vxx.IsSymm) :
    ddpFeedbackGain (Aᵀ * Vxx * B) (R + Bᵀ * Vxx * B) = -(Matrix.lqrGain A B R Vxx) := by
  rw [ddpFeedbackGain_def, Matrix.lqrGain_def, ddpQuu_lqr_eq, transpose_mul, transpose_mul,
    transpose_transpose, hVxx.eq]
  simp only [Matrix.mul_assoc]

/-- Identification of the LQ DDP optimal control perturbation with
`-(Matrix.lqrGain A B R Vxx *ᵥ x)`
when `Vxx` is symmetric. -/
theorem ddpOptimalDeltaU_lqr_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    {Vxx : Matrix n n ℝ} (hVxx : Vxx.IsSymm) (x : n → ℝ) :
    ddpOptimalDeltaU 0 (Aᵀ * Vxx * B) (R + Bᵀ * Vxx * B) x =
      -(Matrix.lqrGain A B R Vxx *ᵥ x) := by
  rw [ddpOptimalDeltaU_def, ddpFeedforward_zero, zero_add, ddpFeedbackGain_lqr_eq A B R hVxx,
    neg_mulVec]

/-- Identification of the LQ DDP value-Hessian update
`ddpUpdatedVxx (Q + Aᵀ * Vxx * A) (Aᵀ * Vxx * B) (R + Bᵀ * Vxx * B)` with
`Matrix.riccatiStep A B Q R Vxx` when `Vxx` is symmetric. -/
theorem ddpUpdatedVxx_lqr_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) {Vxx : Matrix n n ℝ} (hVxx : Vxx.IsSymm) :
    ddpUpdatedVxx (Q + Aᵀ * Vxx * A) (Aᵀ * Vxx * B) (R + Bᵀ * Vxx * B) =
      Matrix.riccatiStep A B Q R Vxx := by
  rw [ddpUpdatedVxx_def, Matrix.riccatiStep_def, ddpQuu_lqr_eq, ddpQuu_lqr_eq, transpose_mul,
    transpose_mul, transpose_transpose, hVxx.eq]
  simp only [Matrix.mul_assoc]

omit [DecidableEq m] in
/-- Identification of the LQ DDP Q-expansion with half the one-step LQR Bellman objective when
`Vxx` is symmetric. -/
theorem ddpQExpansion_lqr_eq (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) {Vxx : Matrix n n ℝ} (hVxx : Vxx.IsSymm) (x : n → ℝ) (u : m → ℝ) :
    ddpQExpansion 0 0 0 (Q + Aᵀ * Vxx * A) (Aᵀ * Vxx * B) (R + Bᵀ * Vxx * B) x u =
      (1 / 2) * (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
        (A *ᵥ x + B *ᵥ u) ⬝ᵥ (Vxx *ᵥ (A *ᵥ x + B *ᵥ u))) := by
  have hstage := ddpStageQExpansion_eq A B 0 0 0 Q 0 R 0 0 hVxx x u
  simp only [add_zero, zero_add, Matrix.zero_mulVec, mulVec_zero, ddpQExpansion_def,
    zero_dotProduct, dotProduct_zero] at hstage ⊢
  rw [hstage]
  ring

/-- Equivalence between `ddpQExpansion_completion_of_squares` and
`Matrix.lqr_step_completion_of_squares` on linear-quadratic stages. -/
theorem ddpQExpansion_lqr_completion_of_squares (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (Q : Matrix n n ℝ) {R : Matrix m m ℝ} {Vxx : Matrix n n ℝ}
    (hR : R.PosDef) (hVxx : Vxx.PosSemidef) (x : n → ℝ) (u : m → ℝ) :
    ddpQExpansion 0 0 0 (Q + Aᵀ * Vxx * A) (Aᵀ * Vxx * B) (R + Bᵀ * Vxx * B) x u =
      (1 / 2) * (x ⬝ᵥ (Matrix.riccatiStep A B Q R Vxx *ᵥ x) +
        (u + Matrix.lqrGain A B R Vxx *ᵥ x) ⬝ᵥ
          (Matrix.lqrControlHessian B R Vxx *ᵥ (u + Matrix.lqrGain A B R Vxx *ᵥ x))) := by
  classical
  have hQuu : (R + Bᵀ * Vxx * B).PosDef := by
    rw [ddpQuu_lqr_eq]; exact Matrix.posDef_lqrControlHessian B hR hVxx
  have hVxxSymm : Vxx.IsSymm := hVxx.isHermitian.isSymm
  rw [ddpQExpansion_completion_of_squares 0 0 0 (Q + Aᵀ * Vxx * A) (Aᵀ * Vxx * B) hQuu x u,
    ddpDeltaV_zero_qu, ddpUpdatedVx_def, ddpUpdatedVxx_lqr_eq A B Q R hVxxSymm,
    ddpOptimalDeltaU_lqr_eq A B R hVxxSymm x, sub_neg_eq_add, ddpQuu_lqr_eq]
  simp only [mulVec_zero, sub_zero, zero_dotProduct, add_zero, zero_add]
  ring

omit [Fintype m] [DecidableEq m] in
/-- The joint LQ block Hessian
`Matrix.fromBlocks (Q + Aᵀ * Vxx * A) (Aᵀ * Vxx * B) (Aᵀ * Vxx * B)ᵀ (R + Bᵀ * Vxx * B)`
is positive semidefinite whenever `Q.PosSemidef`, `R.PosSemidef`, and `Vxx.PosSemidef`. -/
theorem posSemidef_fromBlocks_lqr [Finite m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Vxx : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (hR : R.PosSemidef) (hVxx : Vxx.PosSemidef) :
    (Matrix.fromBlocks (Q + Aᵀ * Vxx * A) (Aᵀ * Vxx * B) (Aᵀ * Vxx * B)ᵀ
      (R + Bᵀ * Vxx * B)).PosSemidef := by
  cases nonempty_fintype m
  have hStage : (Matrix.fromBlocks Q (0 : Matrix n m ℝ) (0 : Matrix n m ℝ)ᵀ R).PosSemidef := by
    have hdiag : (Matrix.fromBlocks Q 0 (0 : Matrix n m ℝ)ᵀ R).IsHermitian := by
      rw [Matrix.isHermitian_fromBlocks_iff]
      exact ⟨hQ.isHermitian, by simp, by simp, hR.isHermitian⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hdiag fun z ↦ ?_
    rw [← Sum.elim_comp_inl_inr z, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [star_trivial, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.zero_mulVec, Matrix.transpose_zero, add_zero, zero_add]
    exact add_nonneg (posSemidef_quad_nonneg hQ _) (posSemidef_quad_nonneg hR _)
  simpa only [zero_add] using posSemidef_ddpStageHessian A B hStage hVxx

end RiccatiBridge

end DDPStageAndForward

end Papers.arxiv_2202_12158
