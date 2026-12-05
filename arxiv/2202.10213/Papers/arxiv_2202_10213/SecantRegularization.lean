module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Michiel E. Hochstenbach,
   Natasa Krejic, "A harmonic framework for stepsize selection in gradient methods",
   arXiv:2202.10213, https://arxiv.org/abs/2202.10213. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10213.Defs
public import PaperLib.Analysis.Matrix.WeightedNorm
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Secant Conditions, Hessian Regularization, and Target Strategies

This module formalizes Sections 3.4–3.7 of Ferrandi, Hochstenbach, and Krejić (`arXiv:2202.10213`):

- **Section 3.4 (`prop:bbsec-shift`, `lemma:min-norm`)**: Shifted secant equation interpretation
  of `tbbInvStep s y τ`, canonical weighted Euclidean norms
  `Matrix.weightedNorm W x = √⟪x, W.toEuclideanLin x⟫` (`PaperLib.Analysis.Matrix.WeightedNorm`),
  and weighted secant least-squares minimization with specializations to `W = I`, `W = A`,
  `W = A - τ I`, and `W = τ I - A`.
- **Section 3.5 (Hessian regularization)**: Monotonicity on `(-∞, λ₁)` and `(λₙ, +∞)` (non-strict
  unconditionally, strict for `λ₁ < λₙ`), asymptotic limits as `τ → -∞` and `τ → +∞`, first-order
  expansion at `τ = 0` (`HasDerivAt` and `O(τ²)` remainder), and the right-branch reflection
  `κ(A - (λₙ + λ₁) I) = κ(A)`.
- **Sections 3.6–3.7 (Target selection strategies)**: Realization of the Dai–Zhang–Liu convex
  combination stepsize `β^{CON}(ζ)` via `convexCombTarget`, affine combination identity for
  `posTarget` (`IBB2 ρ`), cosine-angle formula and spectral bounds for `ρ > 1`, and spectral
  bounds for `iterTarget` (`ITER`).
-/

public section

open Filter Set Topology Asymptotics
open scoped InnerProductSpace Real

namespace Papers.arxiv_2202_10213

section SecantConditions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem inner_sub_smul_ne_zero_of_ne_bb1InvStep {s y : H} (hs : s ≠ 0) {τ : ℝ}
    (hτ : τ ≠ bb1InvStep s y) :
    ⟪s, y - τ • s⟫_ℝ ≠ 0 := by
  have hss : ⟪s, s⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hs).ne'
  rw [inner_sub_right, inner_smul_right]
  intro hzero
  apply hτ
  rw [bb1InvStep_def, eq_div_iff hss]
  linarith

private theorem sub_smul_ne_zero_of_ne_bb1InvStep {s y : H} (hs : s ≠ 0) {τ : ℝ}
    (hτ : τ ≠ bb1InvStep s y) :
    y - τ • s ≠ 0 := by
  have hss : ⟪s, s⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hs).ne'
  intro hzero
  have hy : y = τ • s := sub_eq_zero.mp hzero
  apply hτ
  rw [bb1InvStep_def, hy, inner_smul_right, mul_div_cancel_right₀ _ hss]

/-- For `s ≠ 0` and `τ ≠ α^{BB1}(s, y)`, the shifted TBB inverse stepsize `α(s, y, τ)` differs
from `τ` (Section 3.4, Proposition `prop:bbsec-shift`). -/
theorem tbbInvStep_ne_target {s y : H} (hs : s ≠ 0) {τ : ℝ} (hτ : τ ≠ bb1InvStep s y) :
    tbbInvStep s y τ ≠ τ := by
  have hden : ⟪s, y - τ • s⟫_ℝ ≠ 0 := inner_sub_smul_ne_zero_of_ne_bb1InvStep hs hτ
  have hw : y - τ • s ≠ 0 := sub_smul_ne_zero_of_ne_bb1InvStep hs hτ
  intro heq
  rw [tbbInvStep_def, div_eq_iff hden] at heq
  have hnorm : ⟪y - τ • s, y - τ • s⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_smul_left, conj_trivial]
    linarith
  exact hw (inner_self_eq_zero.mp hnorm)

private theorem inv_tbbInvStep_sub_eq {s y : H} (hs : s ≠ 0) {τ : ℝ}
    (hτ : τ ≠ bb1InvStep s y) :
    (tbbInvStep s y τ - τ)⁻¹ =
      ⟪s, y - τ • s⟫_ℝ / ⟪y - τ • s, y - τ • s⟫_ℝ := by
  have hden : ⟪s, y - τ • s⟫_ℝ ≠ 0 := inner_sub_smul_ne_zero_of_ne_bb1InvStep hs hτ
  have hsub : tbbInvStep s y τ - τ =
      ⟪y - τ • s, y - τ • s⟫_ℝ / ⟪s, y - τ • s⟫_ℝ := by
    rw [tbbInvStep_def]
    field_simp [hden]
    rw [inner_sub_left, inner_smul_left, conj_trivial]
    ring
  rw [hsub, inv_div]

private theorem norm_sub_smul_sq_decomp {s w : H} (hw : w ≠ 0) (u : ℝ) :
    ‖s - u • w‖ ^ 2 =
      ‖s - (⟪s, w⟫_ℝ / ⟪w, w⟫_ℝ) • w‖ ^ 2 +
        (⟪s, w⟫_ℝ / ⟪w, w⟫_ℝ - u) ^ 2 * ‖w‖ ^ 2 := by
  have hww : ⟪w, w⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr hw).ne'
  let u₀ : ℝ := ⟪s, w⟫_ℝ / ⟪w, w⟫_ℝ
  have horth1 : ⟪s - u₀ • w, w⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_smul_left, conj_trivial]
    dsimp [u₀]
    field_simp [hww]
    ring
  have horth2 : ⟪w, s - u₀ • w⟫_ℝ = 0 := by
    rw [real_inner_comm, horth1]
  have hsplit : s - u • w = (s - u₀ • w) + (u₀ - u) • w := by
    rw [sub_smul]
    abel
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    hsplit, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, conj_trivial, horth1, horth2]
  dsimp [u₀]
  ring

/-- Shifted secant equation least-squares characterization: `α(s, y, τ)` minimizes
`‖s - (α - τ)⁻¹ (y - τ s)‖` over `α ≠ τ` (Section 3.4, Proposition `prop:bbsec-shift`). -/
theorem isMinOn_shifted_secant_tbbInvStep {s y : H} (hs : s ≠ 0) {τ : ℝ}
    (hτ : τ ≠ bb1InvStep s y) :
    IsMinOn (fun α : ℝ ↦ ‖s - (α - τ)⁻¹ • (y - τ • s)‖)
      {α : ℝ | α ≠ τ} (tbbInvStep s y τ) := by
  intro α _
  have hw : y - τ • s ≠ 0 := sub_smul_ne_zero_of_ne_bb1InvStep hs hτ
  have huStar := inv_tbbInvStep_sub_eq hs hτ
  have hsq : ‖s - (tbbInvStep s y τ - τ)⁻¹ • (y - τ • s)‖ ^ 2 ≤
      ‖s - (α - τ)⁻¹ • (y - τ • s)‖ ^ 2 := by
    rw [norm_sub_smul_sq_decomp hw ((α - τ)⁻¹), ← huStar]
    have hnonneg : 0 ≤ ((tbbInvStep s y τ - τ)⁻¹ - (α - τ)⁻¹) ^ 2 * ‖y - τ • s‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Uniqueness of the shifted secant least-squares minimizer `α(s, y, τ)` over `α ≠ τ`
(Section 3.4, Proposition `prop:bbsec-shift`). -/
theorem eq_tbbInvStep_of_le_shifted_secant {s y : H} (hs : s ≠ 0) {τ : ℝ}
    (hτ : τ ≠ bb1InvStep s y) {α : ℝ}
    (hle : ‖s - (α - τ)⁻¹ • (y - τ • s)‖ ≤
      ‖s - (tbbInvStep s y τ - τ)⁻¹ • (y - τ • s)‖) :
    α = tbbInvStep s y τ := by
  have hw : y - τ • s ≠ 0 := sub_smul_ne_zero_of_ne_bb1InvStep hs hτ
  have huStar := inv_tbbInvStep_sub_eq hs hτ
  have hsq : ‖s - (α - τ)⁻¹ • (y - τ • s)‖ ^ 2 ≤
      ‖s - (tbbInvStep s y τ - τ)⁻¹ • (y - τ • s)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [norm_sub_smul_sq_decomp hw ((α - τ)⁻¹), ← huStar] at hsq
  have hterm_le : ((tbbInvStep s y τ - τ)⁻¹ - (α - τ)⁻¹) ^ 2 * ‖y - τ • s‖ ^ 2 ≤ 0 := by
    linarith
  have hw_pos : 0 < ‖y - τ • s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hdiff_sq : ((tbbInvStep s y τ - τ)⁻¹ - (α - τ)⁻¹) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_left hterm_le hw_pos
  have hinv_eq : (α - τ)⁻¹ = (tbbInvStep s y τ - τ)⁻¹ := by
    nlinarith [sq_nonneg ((tbbInvStep s y τ - τ)⁻¹ - (α - τ)⁻¹)]
  linarith [inv_inj.mp hinv_eq]

theorem one_div_bb1Step_eq_bb1InvStep (s y : H) :
    1 / bb1Step s y = bb1InvStep s y := by
  rw [one_div, bb1Step_def, bb1InvStep_def, inv_div]

theorem inv_bb2InvStep_eq_bb2Step (s y : H) :
    (bb2InvStep s y)⁻¹ = bb2Step s y := by
  rw [bb2InvStep_def, bb2Step_def, inv_div]

/-- Standard BB1 secant least-squares minimization: `α^{BB1}(s, y)` minimizes `‖y - α s‖` over
`α ∈ ℝ` (`Optimization.bbStepLong_minimizes_secant`, Section 3.4, Eq. (8)). -/
theorem isMinOn_bb1InvStep_secant (s y : H) :
    IsMinOn (fun α : ℝ ↦ ‖y - α • s‖) Set.univ (bb1InvStep s y) := by
  intro α _
  have hsq : ‖(1 / bb1Step s y) • s - y‖ ^ 2 ≤ ‖(1 / (1 / α)) • s - y‖ ^ 2 :=
    Optimization.bbStepLong_minimizes_secant s y (1 / α)
  rw [one_div_bb1Step_eq_bb1InvStep, one_div_one_div, norm_sub_rev _ y, norm_sub_rev _ y] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Standard BB2 inverse-secant least-squares minimization: for `⟪s, y⟫_ℝ ≠ 0`, `α^{BB2}(s, y)`
minimizes `‖s - α⁻¹ y‖` over `α ≠ 0` (Section 3.4, Eq. (8)). -/
theorem isMinOn_bb2InvStep_invSecant {s y : H} (hsy : ⟪s, y⟫_ℝ ≠ 0) :
    IsMinOn (fun α : ℝ ↦ ‖s - α⁻¹ • y‖) {α : ℝ | α ≠ 0} (bb2InvStep s y) := by
  intro α _
  have hy : y ≠ 0 := fun h0 ↦ hsy (by simp [h0])
  have hu : ⟪s, y⟫_ℝ / ⟪y, y⟫_ℝ = (bb2InvStep s y)⁻¹ := by
    rw [bb2InvStep_def, inv_div]
  have hsq : ‖s - (bb2InvStep s y)⁻¹ • y‖ ^ 2 ≤ ‖s - α⁻¹ • y‖ ^ 2 := by
    rw [norm_sub_smul_sq_decomp hy α⁻¹, hu]
    have hnonneg : 0 ≤ ((bb2InvStep s y)⁻¹ - α⁻¹) ^ 2 * ‖y‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end SecantConditions

section WeightedSecant

variable {n : ℕ}

private theorem weighted_inner_sub_smul_decomp {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) (y : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    ⟪y - α • s, matOp W (y - α • s)⟫_ℝ =
      ⟪y - (⟪y, matOp W s⟫_ℝ / ⟪s, matOp W s⟫_ℝ) • s,
        matOp W (y - (⟪y, matOp W s⟫_ℝ / ⟪s, matOp W s⟫_ℝ) • s)⟫_ℝ +
        (⟪y, matOp W s⟫_ℝ / ⟪s, matOp W s⟫_ℝ - α) ^ 2 * ⟪s, matOp W s⟫_ℝ := by
  have hsWs : ⟪s, matOp W s⟫_ℝ ≠ 0 := ((matOp_isSPD hW).inner_pos hs).ne'
  have hadj : ∀ u v : EuclideanSpace ℝ (Fin n), ⟪u, matOp W v⟫_ℝ = ⟪v, matOp W u⟫_ℝ := by
    intro u v
    rw [← ContinuousLinearMap.adjoint_inner_left,
      (matOp_isSelfAdjoint hW.isHermitian).adjoint_eq, real_inner_comm]
  let α₀ : ℝ := ⟪y, matOp W s⟫_ℝ / ⟪s, matOp W s⟫_ℝ
  have horth1 : ⟪y - α₀ • s, matOp W s⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_smul_left, conj_trivial]
    dsimp only [α₀]
    rw [div_mul_cancel₀ _ hsWs, sub_self]
  have horth2 : ⟪s, matOp W (y - α₀ • s)⟫_ℝ = 0 := by
    rw [hadj, horth1]
  have hsplit : y - α • s = (y - α₀ • s) + (α₀ - α) • s := by
    rw [sub_smul]
    abel
  rw [hsplit, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial,
    horth1, horth2]
  dsimp [α₀]
  ring

/-- Weighted secant least-squares minimization: for SPD `W` and `s ≠ 0`,
`α* = ⟪y, W s⟫ / ⟪s, W s⟫` minimizes `Matrix.weightedNorm W (y - α s)` over `α ∈ ℝ`
(Section 3.4, Proposition `lemma:min-norm`). -/
theorem isMinOn_weighted_secant {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) (y : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun α : ℝ ↦ Matrix.weightedNorm W (y - α • s)) Set.univ
      (⟪y, matOp W s⟫_ℝ / ⟪s, matOp W s⟫_ℝ) := by
  intro α _
  have hsWs_nonneg : 0 ≤ ⟪s, matOp W s⟫_ℝ := ((matOp_isSPD hW).inner_pos hs).le
  have hsq : Matrix.weightedNorm W (y - (⟪y, matOp W s⟫_ℝ / ⟪s, matOp W s⟫_ℝ) • s) ^ 2 ≤
      Matrix.weightedNorm W (y - α • s) ^ 2 := by
    rw [Matrix.weightedNorm_sq_of_posSemidef hW.posSemidef,
      Matrix.weightedNorm_sq_of_posSemidef hW.posSemidef]
    change ⟪y - (⟪y, matOp W s⟫_ℝ / ⟪s, matOp W s⟫_ℝ) • s,
        matOp W (y - (⟪y, matOp W s⟫_ℝ / ⟪s, matOp W s⟫_ℝ) • s)⟫_ℝ ≤
      ⟪y - α • s, matOp W (y - α • s)⟫_ℝ
    rw [weighted_inner_sub_smul_decomp hW hs y α]
    have hnonneg : 0 ≤ (⟪y, matOp W s⟫_ℝ / ⟪s, matOp W s⟫_ℝ - α) ^ 2 * ⟪s, matOp W s⟫_ℝ :=
      mul_nonneg (sq_nonneg _) hsWs_nonneg
    linarith
  exact (sq_le_sq₀ (Matrix.weightedNorm_nonneg W _) (Matrix.weightedNorm_nonneg W _)).mp hsq

/-- Uniqueness of the weighted secant least-squares minimizer `α* = ⟪y, W s⟫ / ⟪s, W s⟫`
(Section 3.4, Proposition `lemma:min-norm`). -/
theorem eq_of_weightedNorm_sub_smul_le {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) (y : EuclideanSpace ℝ (Fin n)) {α : ℝ}
    (hle : Matrix.weightedNorm W (y - α • s) ≤
      Matrix.weightedNorm W (y - (⟪y, matOp W s⟫_ℝ / ⟪s, matOp W s⟫_ℝ) • s)) :
    α = ⟪y, matOp W s⟫_ℝ / ⟪s, matOp W s⟫_ℝ := by
  have hsWs_pos : 0 < ⟪s, matOp W s⟫_ℝ := (matOp_isSPD hW).inner_pos hs
  have hsq : Matrix.weightedNorm W (y - α • s) ^ 2 ≤
      Matrix.weightedNorm W (y - (⟪y, matOp W s⟫_ℝ / ⟪s, matOp W s⟫_ℝ) • s) ^ 2 :=
    pow_le_pow_left₀ (Matrix.weightedNorm_nonneg W _) hle 2
  rw [Matrix.weightedNorm_sq_of_posSemidef hW.posSemidef,
    Matrix.weightedNorm_sq_of_posSemidef hW.posSemidef] at hsq
  change ⟪y - α • s, matOp W (y - α • s)⟫_ℝ ≤
    ⟪y - (⟪y, matOp W s⟫_ℝ / ⟪s, matOp W s⟫_ℝ) • s,
      matOp W (y - (⟪y, matOp W s⟫_ℝ / ⟪s, matOp W s⟫_ℝ) • s)⟫_ℝ at hsq
  rw [weighted_inner_sub_smul_decomp hW hs y α] at hsq
  have hterm_le : (⟪y, matOp W s⟫_ℝ / ⟪s, matOp W s⟫_ℝ - α) ^ 2 * ⟪s, matOp W s⟫_ℝ ≤ 0 := by
    linarith
  have hdiff_sq : (⟪y, matOp W s⟫_ℝ / ⟪s, matOp W s⟫_ℝ - α) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_left hterm_le hsWs_pos
  nlinarith [sq_nonneg (⟪y, matOp W s⟫_ℝ / ⟪s, matOp W s⟫_ℝ - α)]

/-- Weight `W = I` recovers `α^{BB1}(s, y)` (Section 3.4). -/
theorem weightedMinimizer_one (s y : EuclideanSpace ℝ (Fin n)) :
    ⟪y, matOp (1 : Matrix (Fin n) (Fin n) ℝ) s⟫_ℝ /
      ⟪s, matOp (1 : Matrix (Fin n) (Fin n) ℝ) s⟫_ℝ =
      bb1InvStep s y := by
  have hone : matOp (1 : Matrix (Fin n) (Fin n) ℝ) s = s := by
    ext i
    simp [matOp_apply, Matrix.toEuclideanLin]
  rw [hone, real_inner_comm, bb1InvStep_def]

/-- Weight `W = A` with `y = A s` recovers `α^{BB2}_A(s)` (Section 3.4). -/
theorem weightedMinimizer_matOp (A : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) :
    ⟪matOp A s, matOp A s⟫_ℝ / ⟪s, matOp A s⟫_ℝ = quadBB2InvStep A s := rfl

private theorem posDef_of_eig_pos {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < ⟪x, matOp M x⟫_ℝ) :
    M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hM, fun v hv ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hx : x ≠ 0 := by
    intro h0
    apply hv
    ext i
    exact congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) h0
  have hinner := hpos x hx
  simpa [x, matOp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
    dotProduct, mul_comm] using hinner

private theorem sum_weighted_repr_sq_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {c : Fin n → ℝ} (hc : ∀ i : Fin n, 0 < c i) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < ∑ i : Fin n, c i * ((sortedEigenvectorBasis hA).repr x i) ^ 2 := by
  let b := sortedEigenvectorBasis hA
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ c i * (b.repr x i) ^ 2 :=
    fun i _ ↦ mul_nonneg (hc i).le (sq_nonneg _)
  refine lt_of_le_of_ne (Finset.sum_nonneg hnonneg) fun heq ↦ hx ?_
  symm at heq
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at heq
  apply b.repr.injective
  ext i
  have hterm := heq i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hterm with hci | hxi
  · exact absurd hci (hc i).ne'
  · simp [b, sq_eq_zero_iff.mp hxi]

/-- For `τ < λ₁`, the shifted matrix `A - τ I` is symmetric positive definite (Section 3.4). -/
theorem posDef_sub_smul_one {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {τ : ℝ} (hτ : τ < lambdaMin hA) :
    (A - τ • 1).PosDef := by
  refine posDef_of_eig_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hA.isHermitian.eq, star_trivial]
  · let b := sortedEigenvectorBasis hA.isHermitian
    have hsub : matOp (A - τ • 1) x = matOp A x - τ • x := by
      ext i
      simp [matOp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hinner_eq : ⟪x, matOp (A - τ • 1) x⟫_ℝ =
        ∑ i : Fin n, (sortedEigenvalues hA.isHermitian i - τ) * (b.repr x i) ^ 2 := by
      rw [hsub, inner_sub_right, inner_smul_right,
        ← (sortedEigenvectorBasis hA.isHermitian).repr.inner_map_map x (matOp A x),
        ← (sortedEigenvectorBasis hA.isHermitian).repr.inner_map_map x x,
        PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrepr : b.repr (matOp A x) i = sortedEigenvalues hA.isHermitian i * b.repr x i := by
        rw [OrthonormalBasis.repr_apply_apply, ← (matOp_isSelfAdjoint hA.isHermitian).adjoint_eq,
          ContinuousLinearMap.adjoint_inner_right, matOp_sortedEigenvectorBasis,
          inner_smul_left, conj_trivial, OrthonormalBasis.repr_apply_apply]
      dsimp [b] at hrepr ⊢
      rw [hrepr]
      simp only [conj_trivial]
      ring
    rw [hinner_eq]
    exact sum_weighted_repr_sq_pos hA.isHermitian
      (fun i ↦ sub_pos.mpr (lt_of_lt_of_le hτ (lambdaMin_le_sortedEigenvalues hA i))) hx

/-- Weight `W = A - τ I` with `y = A s` recovers `α_A(s, τ)` (Section 3.4). -/
theorem weightedMinimizer_sub_smul_one (A : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    ⟪matOp A s, matOp (A - τ • 1) s⟫_ℝ / ⟪s, matOp (A - τ • 1) s⟫_ℝ =
      quadTBBInvStep A s τ := by
  have hsub : matOp (A - τ • 1) s = matOp A s - τ • s := by
    ext i
    simp [matOp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hsub, quadTBBInvStep_def]

/-- For `λₙ < τ`, the shifted matrix `τ I - A` is symmetric positive definite (Section 3.4). -/
theorem posDef_smul_one_sub {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {τ : ℝ} (hτ : lambdaMax hA < τ) :
    (τ • 1 - A).PosDef := by
  refine posDef_of_eig_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hA.isHermitian.eq, star_trivial]
  · let b := sortedEigenvectorBasis hA.isHermitian
    have hsub : matOp (τ • 1 - A) x = τ • x - matOp A x := by
      ext i
      simp [matOp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hinner_eq : ⟪x, matOp (τ • 1 - A) x⟫_ℝ =
        ∑ i : Fin n, (τ - sortedEigenvalues hA.isHermitian i) * (b.repr x i) ^ 2 := by
      rw [hsub, inner_sub_right, inner_smul_right,
        ← (sortedEigenvectorBasis hA.isHermitian).repr.inner_map_map x (matOp A x),
        ← (sortedEigenvectorBasis hA.isHermitian).repr.inner_map_map x x,
        PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrepr : b.repr (matOp A x) i = sortedEigenvalues hA.isHermitian i * b.repr x i := by
        rw [OrthonormalBasis.repr_apply_apply, ← (matOp_isSelfAdjoint hA.isHermitian).adjoint_eq,
          ContinuousLinearMap.adjoint_inner_right, matOp_sortedEigenvectorBasis,
          inner_smul_left, conj_trivial, OrthonormalBasis.repr_apply_apply]
      dsimp [b] at hrepr ⊢
      rw [hrepr]
      simp only [conj_trivial]
      ring
    rw [hinner_eq]
    exact sum_weighted_repr_sq_pos hA.isHermitian
      (fun i ↦ sub_pos.mpr (lt_of_le_of_lt (sortedEigenvalues_le_lambdaMax hA i) hτ)) hx

/-- Weight `W = τ I - A` with `y = A s` recovers `α_A(s, τ)` (Section 3.4). -/
theorem weightedMinimizer_smul_one_sub (A : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    ⟪matOp A s, matOp (τ • 1 - A) s⟫_ℝ / ⟪s, matOp (τ • 1 - A) s⟫_ℝ =
      quadTBBInvStep A s τ := by
  have hsub : matOp (τ • 1 - A) s = -(matOp A s - τ • s) := by
    ext i
    simp [matOp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hsub, inner_neg_right, inner_neg_right, neg_div_neg_eq, quadTBBInvStep_def]

/-- Weight `W = I` realizes `α^{BB1}(s, y)` as the `‖·‖_I`-weighted secant least-squares
minimizer (Section 3.4, `harmstep.tex:446`). -/
theorem isMinOn_weightedNorm_one {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun α : ℝ ↦ Matrix.weightedNorm (1 : Matrix (Fin n) (Fin n) ℝ) (y - α • s))
      Set.univ (bb1InvStep s y) := by
  have hone : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef :=
    posDef_of_eig_pos Matrix.isHermitian_one fun x hx ↦ by
      have h1 : matOp (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
        ext i; simp [matOp_apply, Matrix.toEuclideanLin]
      simpa only [h1] using real_inner_self_pos.mpr hx
  simpa only [weightedMinimizer_one] using isMinOn_weighted_secant hone hs y

/-- Weight `W = A` with `y = A s` realizes `α^{BB2}_A(s)` as the `‖·‖_A`-weighted secant
least-squares minimizer (Section 3.4, `harmstep.tex:446`). -/
theorem isMinOn_weightedNorm_matOp {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) :
    IsMinOn (fun α : ℝ ↦ Matrix.weightedNorm A (matOp A s - α • s))
      Set.univ (quadBB2InvStep A s) := by
  simpa only [weightedMinimizer_matOp] using isMinOn_weighted_secant hA hs (matOp A s)

/-- Weight `W = A - τ I` (`τ < λ₁`) with `y = A s` realizes `α_A(s, τ)` as the
`‖·‖_{A - τ I}`-weighted secant least-squares minimizer (Section 3.4, `harmstep.tex:446`). -/
theorem isMinOn_weightedNorm_sub_smul_one {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) {τ : ℝ} (hτ : τ < lambdaMin hA) :
    IsMinOn (fun α : ℝ ↦ Matrix.weightedNorm (A - τ • 1) (matOp A s - α • s))
      Set.univ (quadTBBInvStep A s τ) := by
  simpa only [weightedMinimizer_sub_smul_one] using
    isMinOn_weighted_secant (posDef_sub_smul_one hA hτ) hs (matOp A s)

/-- Weight `W = τ I - A` (`λₙ < τ`) with `y = A s` realizes `α_A(s, τ)` as the
`‖·‖_{τ I - A}`-weighted secant least-squares minimizer (Section 3.4, `harmstep.tex:446`). -/
theorem isMinOn_weightedNorm_smul_one_sub {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) {τ : ℝ} (hτ : lambdaMax hA < τ) :
    IsMinOn (fun α : ℝ ↦ Matrix.weightedNorm (τ • 1 - A) (matOp A s - α • s))
      Set.univ (quadTBBInvStep A s τ) := by
  simpa only [weightedMinimizer_smul_one_sub] using
    isMinOn_weighted_secant (posDef_smul_one_sub hA hτ) hs (matOp A s)

end WeightedSecant

section Regularization

variable {n : ℕ}

/-- Unconditionally for any SPD `A`, the shifted condition number `κ(A - τ I)` is monotone
nondecreasing on `(-∞, λ₁)` (Section 3.5; note `harmstep.tex:459` mistakenly states "strictly
monotonically decreasing" on `(-∞, 0]`, whereas the function is nondecreasing and strictly
increasing whenever `λ₁ < λₙ`). -/
theorem shiftedCondNumber_monotoneOn_Iio {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] :
    MonotoneOn (shiftedCondNumber hA) (Set.Iio (lambdaMin hA)) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hleτ
  rw [shiftedCondNumber_of_lt hA hτ₁, shiftedCondNumber_of_lt hA hτ₂,
    div_le_div_iff₀ (sub_pos.mpr hτ₁) (sub_pos.mpr hτ₂)]
  nlinarith [mul_nonneg (sub_nonneg.mpr (lambdaMin_le_lambdaMax hA)) (sub_nonneg.mpr hleτ)]

/-- Unconditionally for any SPD `A` and `τ ≤ 0`, `κ(A - τ I) ≤ Matrix.l2CondNumber A`
(Section 3.5). -/
theorem shiftedCondNumber_le_condNumber_of_nonpos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] {τ : ℝ} (hτ : τ ≤ 0) :
    shiftedCondNumber hA τ ≤ A.l2CondNumber := by
  have h0 : (0 : ℝ) ∈ Set.Iio (lambdaMin hA) := lambdaMin_pos hA
  have hτ' : τ ∈ Set.Iio (lambdaMin hA) := lt_of_le_of_lt hτ h0
  simpa using shiftedCondNumber_monotoneOn_Iio hA hτ' h0 hτ

/-- When `λ₁ < λₙ` (non-scalar SPD `A`), the shifted condition number
`κ(A - τ I) = (λₙ - τ) / (λ₁ - τ)` is strictly monotone increasing on `(-∞, λ₁)` (repaired from
the reversed wording in `harmstep.tex:459`, Section 3.5). -/
theorem shiftedCondNumber_strictMonoOn_Iio {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] (hlt : lambdaMin hA < lambdaMax hA) :
    StrictMonoOn (shiftedCondNumber hA) (Set.Iio (lambdaMin hA)) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hltτ
  rw [shiftedCondNumber_of_lt hA hτ₁, shiftedCondNumber_of_lt hA hτ₂,
    div_lt_div_iff₀ (sub_pos.mpr hτ₁) (sub_pos.mpr hτ₂)]
  nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hltτ)]

/-- For any negative target `τ < 0` and non-scalar SPD `A` (`λ₁ < λₙ`),
`κ(A - τ I) < Matrix.l2CondNumber A` (Section 3.5). -/
theorem shiftedCondNumber_lt_condNumber_of_neg {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] (hlt : lambdaMin hA < lambdaMax hA) {τ : ℝ} (hτ : τ < 0) :
    shiftedCondNumber hA τ < A.l2CondNumber := by
  have h0 : (0 : ℝ) ∈ Set.Iio (lambdaMin hA) := lambdaMin_pos hA
  have hτ' : τ ∈ Set.Iio (lambdaMin hA) := lt_trans hτ h0
  simpa using shiftedCondNumber_strictMonoOn_Iio hA hlt hτ' h0 hτ

/-- As `τ → -∞`, `κ(A - τ I) → 1` (Section 3.5). -/
theorem tendsto_shiftedCondNumber_atBot {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] :
    Tendsto (shiftedCondNumber hA) atBot (nhds 1) := by
  have hev : ∀ᶠ τ : ℝ in atBot,
      shiftedCondNumber hA τ = 1 + (lambdaMax hA - lambdaMin hA) / (lambdaMin hA - τ) := by
    filter_upwards [eventually_lt_atBot (lambdaMin hA)] with τ hτ
    have hden : lambdaMin hA - τ ≠ 0 := (sub_pos.mpr hτ).ne'
    rw [shiftedCondNumber_of_lt hA hτ]
    field_simp [hden]
    ring
  rw [tendsto_congr' hev]
  have hden_tendsto : Tendsto (fun τ : ℝ ↦ lambdaMin hA - τ) atBot atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_const_nhds (x := lambdaMin hA)).add_atTop tendsto_neg_atBot_atTop
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden_tendsto)

private theorem shiftedCondNumber_sub_linear_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] {τ : ℝ} (hτ : τ < lambdaMin hA) :
    shiftedCondNumber hA τ -
      (A.l2CondNumber + ((lambdaMax hA - lambdaMin hA) / lambdaMin hA ^ 2) * τ) =
      ((lambdaMax hA - lambdaMin hA) / (lambdaMin hA ^ 2 * (lambdaMin hA - τ))) * τ ^ 2 := by
  have h1 : lambdaMin hA ≠ 0 := (lambdaMin_pos hA).ne'
  have h2 : lambdaMin hA - τ ≠ 0 := (sub_pos.mpr hτ).ne'
  rw [shiftedCondNumber_of_lt hA hτ, l2CondNumber_eq_lambdaMax_div_lambdaMin hA]
  field_simp [h1, h2]
  ring

/-- Derivative of `τ ↦ κ(A - τ I)` at `τ = 0` is `(λₙ - λ₁) / λ₁²` (Section 3.5). -/
theorem hasDerivAt_shiftedCondNumber_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] :
    HasDerivAt (shiftedCondNumber hA)
      ((lambdaMax hA - lambdaMin hA) / lambdaMin hA ^ 2) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add]
  have h1 : lambdaMin hA ≠ 0 := (lambdaMin_pos hA).ne'
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      t⁻¹ • (shiftedCondNumber hA t - shiftedCondNumber hA 0) =
        (lambdaMax hA - lambdaMin hA) / (lambdaMin hA * (lambdaMin hA - t)) := by
    have hmem : Set.Iio (lambdaMin hA) ∈ nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ :=
      nhdsWithin_le_nhds (Iio_mem_nhds (lambdaMin_pos hA))
    filter_upwards [hmem, self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    have h2 : lambdaMin hA - t ≠ 0 := (sub_pos.mpr ht).ne'
    rw [smul_eq_mul, shiftedCondNumber_zero, shiftedCondNumber_of_lt hA ht,
      l2CondNumber_eq_lambdaMax_div_lambdaMin hA]
    field_simp [ht0', h1, h2]
    ring
  rw [tendsto_congr' hev]
  have hcont : ContinuousAt
      (fun t : ℝ ↦ (lambdaMax hA - lambdaMin hA) / (lambdaMin hA * (lambdaMin hA - t))) 0 := by
    refine ContinuousAt.div continuousAt_const ?_ (by simp [h1])
    exact continuousAt_const.mul (continuousAt_const.sub continuousAt_id)
  simpa [sq] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- First-order Taylor approximation `κ(A - τ I) = κ(A) + ((λₙ - λ₁) / λ₁²) τ + O(τ²)` as
`τ → 0` (Section 3.5). -/
theorem isBigO_shiftedCondNumber_zero {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] :
    (fun τ : ℝ ↦ shiftedCondNumber hA τ -
      (A.l2CondNumber + ((lambdaMax hA - lambdaMin hA) / lambdaMin hA ^ 2) * τ))
      =O[nhds 0] (fun τ : ℝ ↦ τ ^ 2) := by
  have hpos : 0 < lambdaMin hA := lambdaMin_pos hA
  let C : ℝ := |lambdaMax hA - lambdaMin hA| / (lambdaMin hA ^ 2 * (lambdaMin hA / 2))
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hpos)] with τ hτ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hτ
  have hlt : τ < lambdaMin hA := by linarith
  have hhalf : lambdaMin hA / 2 < lambdaMin hA - τ := by linarith
  have hden_pos : 0 < lambdaMin hA ^ 2 * (lambdaMin hA - τ) :=
    mul_pos (sq_pos_of_pos hpos) (sub_pos.mpr hlt)
  have hden_half_pos : 0 < lambdaMin hA ^ 2 * (lambdaMin hA / 2) :=
    mul_pos (sq_pos_of_pos hpos) (half_pos hpos)
  rw [shiftedCondNumber_sub_linear_eq hA hlt, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_div, abs_of_pos hden_pos]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine div_le_div_of_nonneg_left (abs_nonneg _) hden_half_pos ?_
  exact mul_le_mul_of_nonneg_left hhalf.le (sq_nonneg _)

/-- Reflection point on the right branch: `κ(A - (λₙ + λ₁) I) = Matrix.l2CondNumber A`
(Section 3.5). -/
theorem shiftedCondNumber_add_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n] :
    shiftedCondNumber hA (lambdaMax hA + lambdaMin hA) = A.l2CondNumber := by
  have hgt : lambdaMax hA < lambdaMax hA + lambdaMin hA :=
    lt_add_of_pos_right _ (lambdaMin_pos hA)
  rw [shiftedCondNumber_of_gt hA hgt, add_sub_cancel_right, add_sub_cancel_left,
    l2CondNumber_eq_lambdaMax_div_lambdaMin hA]

/-- Unconditionally for any SPD `A`, `κ(A - τ I)` is antitone (nonincreasing) on `(λₙ, ∞)`
(Section 3.5). -/
theorem shiftedCondNumber_antitoneOn_Ioi {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] :
    AntitoneOn (shiftedCondNumber hA) (Set.Ioi (lambdaMax hA)) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hleτ
  rw [shiftedCondNumber_of_gt hA hτ₁, shiftedCondNumber_of_gt hA hτ₂,
    div_le_div_iff₀ (sub_pos.mpr hτ₂) (sub_pos.mpr hτ₁)]
  nlinarith [mul_nonneg (sub_nonneg.mpr (lambdaMin_le_lambdaMax hA)) (sub_nonneg.mpr hleτ)]

/-- Unconditionally for any SPD `A` and `λₙ + λ₁ ≤ τ`, `κ(A - τ I) ≤ Matrix.l2CondNumber A`
(Section 3.5). -/
theorem shiftedCondNumber_le_condNumber_of_ge_add {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] {τ : ℝ} (hτ : lambdaMax hA + lambdaMin hA ≤ τ) :
    shiftedCondNumber hA τ ≤ A.l2CondNumber := by
  have hadd : lambdaMax hA + lambdaMin hA ∈ Set.Ioi (lambdaMax hA) :=
    lt_add_of_pos_right _ (lambdaMin_pos hA)
  have hτ' : τ ∈ Set.Ioi (lambdaMax hA) := lt_of_lt_of_le hadd hτ
  simpa [shiftedCondNumber_add_eq hA] using shiftedCondNumber_antitoneOn_Ioi hA hadd hτ' hτ

/-- When `λ₁ < λₙ` (non-scalar SPD `A`), `κ(A - τ I)` is strictly antitone on `(λₙ, ∞)`
(Section 3.5). -/
theorem shiftedCondNumber_strictAntiOn_Ioi {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] (hlt : lambdaMin hA < lambdaMax hA) :
    StrictAntiOn (shiftedCondNumber hA) (Set.Ioi (lambdaMax hA)) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hltτ
  rw [shiftedCondNumber_of_gt hA hτ₁, shiftedCondNumber_of_gt hA hτ₂,
    div_lt_div_iff₀ (sub_pos.mpr hτ₂) (sub_pos.mpr hτ₁)]
  nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hltτ)]

/-- For any target `τ > λₙ + λ₁` and non-scalar SPD `A` (`λ₁ < λₙ`),
`κ(A - τ I) < Matrix.l2CondNumber A` (Section 3.5). -/
theorem shiftedCondNumber_lt_condNumber_of_gt_add {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] (hlt : lambdaMin hA < lambdaMax hA) {τ : ℝ}
    (hτ : lambdaMax hA + lambdaMin hA < τ) :
    shiftedCondNumber hA τ < A.l2CondNumber := by
  have hadd : lambdaMax hA + lambdaMin hA ∈ Set.Ioi (lambdaMax hA) :=
    lt_add_of_pos_right _ (lambdaMin_pos hA)
  have hτ' : τ ∈ Set.Ioi (lambdaMax hA) := lt_trans hadd hτ
  simpa [shiftedCondNumber_add_eq hA] using
    shiftedCondNumber_strictAntiOn_Ioi hA hlt hadd hτ' hτ

/-- As `τ → +∞`, `κ(A - τ I) → 1` (Section 3.5). -/
theorem tendsto_shiftedCondNumber_atTop {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] :
    Tendsto (shiftedCondNumber hA) atTop (nhds 1) := by
  have hev : ∀ᶠ τ : ℝ in atTop,
      shiftedCondNumber hA τ = 1 + (lambdaMax hA - lambdaMin hA) / (τ - lambdaMax hA) := by
    filter_upwards [eventually_gt_atTop (lambdaMax hA)] with τ hτ
    have hden : τ - lambdaMax hA ≠ 0 := (sub_pos.mpr hτ).ne'
    rw [shiftedCondNumber_of_gt hA hτ]
    field_simp [hden]
    ring
  rw [tendsto_congr' hev]
  have hden_tendsto : Tendsto (fun τ : ℝ ↦ τ - lambdaMax hA) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden_tendsto)

end Regularization

section TargetStrategies

section GenericTargetIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

@[simp]
theorem convexCombStep_zero (s y : H) :
    convexCombStep s y 0 = bb2Step s y := by
  simp [convexCombStep_def]

@[simp]
theorem convexCombStep_one (s y : H) :
    convexCombStep s y 1 = bb1Step s y := by
  simp [convexCombStep_def]

/-- Choosing `τ(ζ) = -(ζ / (1 - ζ)) α^{BB2}` realizes the Dai–Zhang–Liu convex combination
stepsize `β^{CON}(ζ)` as a TBB stepsize (Section 3.7, Eq. (13)). -/
theorem tbbStep_convexCombTarget {s y : H} (hyy : ⟪y, y⟫_ℝ ≠ 0)
    (hsy : ⟪s, y⟫_ℝ ≠ 0) {ζ : ℝ} (hζ : ζ ≠ 1) :
    tbbStep s y (convexCombTarget s y ζ) = convexCombStep s y ζ := by
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm hζ)
  have hcomm : ⟪y, s⟫_ℝ = ⟪s, y⟫_ℝ := real_inner_comm s y
  rw [tbbStep_def, convexCombTarget_def, convexCombStep_def, bb1Step_def, bb2Step_def,
    bb2InvStep_def, inner_sub_right, inner_smul_right, inner_sub_right, inner_smul_right]
  simp only [hcomm]
  have hden : ⟪y, y⟫_ℝ - -(ζ / (1 - ζ)) * (⟪y, y⟫_ℝ / ⟪s, y⟫_ℝ) * ⟪s, y⟫_ℝ ≠ 0 := by
    have heq : ⟪y, y⟫_ℝ - -(ζ / (1 - ζ)) * (⟪y, y⟫_ℝ / ⟪s, y⟫_ℝ) * ⟪s, y⟫_ℝ =
        ⟪y, y⟫_ℝ / (1 - ζ) := by
      rw [mul_assoc, div_mul_cancel₀ _ hsy]
      field_simp [h1ζ]
      ring
    rw [heq]
    exact div_ne_zero hyy h1ζ
  rw [div_eq_iff hden]
  field_simp [hsy, h1ζ]
  ring

/-- Choosing `τ = ρ α^{BB2}` for `ρ ≠ 1` expresses `β(s, y, ρ α^{BB2})` as the affine
combination `(ρ / (ρ - 1)) β^{BB1} - (1 / (ρ - 1)) β^{BB2}` (Section 3.7). -/
theorem tbbStep_posTarget_eq_affine {s y : H} (hyy : ⟪y, y⟫_ℝ ≠ 0)
    (hsy : ⟪s, y⟫_ℝ ≠ 0) {ρ : ℝ} (hρ : ρ ≠ 1) :
    tbbStep s y (posTarget s y ρ) =
      (ρ / (ρ - 1)) * bb1Step s y - (1 / (ρ - 1)) * bb2Step s y := by
  have hρ1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ
  have hcomm : ⟪y, s⟫_ℝ = ⟪s, y⟫_ℝ := real_inner_comm s y
  rw [tbbStep_def, posTarget_def, bb1Step_def, bb2Step_def, bb2InvStep_def,
    inner_sub_right, inner_smul_right, inner_sub_right, inner_smul_right]
  simp only [hcomm]
  have hden : ⟪y, y⟫_ℝ - ρ * (⟪y, y⟫_ℝ / ⟪s, y⟫_ℝ) * ⟪s, y⟫_ℝ ≠ 0 := by
    have heq : ⟪y, y⟫_ℝ - ρ * (⟪y, y⟫_ℝ / ⟪s, y⟫_ℝ) * ⟪s, y⟫_ℝ = (1 - ρ) * ⟪y, y⟫_ℝ := by
      rw [mul_assoc, div_mul_cancel₀ _ hsy]
      ring
    rw [heq]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hρ)) hyy
  rw [div_eq_iff hden]
  field_simp [hsy, hρ1]
  ring

end GenericTargetIdentities

section QuadraticTargetBounds

variable {n : ℕ}

/-- For `ζ ∈ [0, 1]`, the convex combination stepsize satisfies
`β^{BB2}_A(s) ≤ β^{CON}(ζ) ≤ β^{BB1}_A(s)` (Section 3.7, `harmstep.tex:512`). -/
theorem convexCombStep_bounds {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) {ζ : ℝ}
    (hζ : ζ ∈ Set.Icc (0 : ℝ) 1) :
    quadBB2Step A s ≤ convexCombStep s (matOp A s) ζ ∧
      convexCombStep s (matOp A s) ζ ≤ quadBB1Step A s := by
  have hle : quadBB2Step A s ≤ quadBB1Step A s :=
    bb2Step_le_bb1Step ((matOp_isSPD hA).inner_pos hs).le
  rw [convexCombStep_def]
  change quadBB2Step A s ≤ ζ * quadBB1Step A s + (1 - ζ) * quadBB2Step A s ∧
    ζ * quadBB1Step A s + (1 - ζ) * quadBB2Step A s ≤ quadBB1Step A s
  constructor <;> nlinarith [hζ.1, hζ.2]

/-- Positive target `τ = ρ α^{BB2}_A(s)` with `ρ > 1` (`IBB2 ρ`): exact angle formula
`α_A(s, ρ α^{BB2}_A(s)) = ((ρ - 1) / (ρ - cos² ∠(s, A s))) α^{BB1}_A(s)` and two-sided
spectral bounds (Section 3.7). -/
theorem quadTBBInvStep_posTarget_eq_and_bounds {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) {ρ : ℝ}
    (hρ : 1 < ρ) :
    quadTBBInvStep A s (posTarget s (matOp A s) ρ) =
      ((ρ - 1) / (ρ - Real.cos (InnerProductGeometry.angle s (matOp A s)) ^ 2)) *
        quadBB1InvStep A s ∧
    ((ρ - 1) / ρ) * quadBB1InvStep A s ≤
      quadTBBInvStep A s (posTarget s (matOp A s) ρ) ∧
    quadTBBInvStep A s (posTarget s (matOp A s) ρ) ≤ quadBB1InvStep A s ∧
    ((ρ - 1) / ρ) * lambdaMin hA ≤
      quadTBBInvStep A s (posTarget s (matOp A s) ρ) ∧
    quadTBBInvStep A s (posTarget s (matOp A s) ρ) ≤ lambdaMax hA := by
  have hss : 0 < ⟪s, s⟫_ℝ := real_inner_self_pos.mpr hs
  have hsy_pos : 0 < ⟪s, matOp A s⟫_ℝ := (matOp_isSPD hA).inner_pos hs
  have hsy : ⟪s, matOp A s⟫_ℝ ≠ 0 := hsy_pos.ne'
  have hAs_ne : matOp A s ≠ 0 := fun h0 ↦ by simp [h0] at hsy_pos
  have hyy : 0 < ⟪matOp A s, matOp A s⟫_ℝ := real_inner_self_pos.mpr hAs_ne
  have hcs : ⟪s, matOp A s⟫_ℝ ^ 2 ≤ ⟪s, s⟫_ℝ * ⟪matOp A s, matOp A s⟫_ℝ := by
    rw [sq]
    exact real_inner_mul_inner_self_le s (matOp A s)
  have hcos : Real.cos (InnerProductGeometry.angle s (matOp A s)) ^ 2 =
      ⟪s, matOp A s⟫_ℝ ^ 2 / (⟪s, s⟫_ℝ * ⟪matOp A s, matOp A s⟫_ℝ) := by
    rw [← bb1InvStep_div_bb2InvStep_eq_cos_sq hs hAs_ne hsy, bb1InvStep_def, bb2InvStep_def]
    field_simp [hss.ne', hyy.ne', hsy]
  have hcos_nonneg : 0 ≤ Real.cos (InnerProductGeometry.angle s (matOp A s)) ^ 2 := sq_nonneg _
  have hcos_le_one : Real.cos (InnerProductGeometry.angle s (matOp A s)) ^ 2 ≤ 1 := by
    rw [hcos, div_le_one (mul_pos hss hyy)]
    exact hcs
  have hden_pos : 0 < ρ - Real.cos (InnerProductGeometry.angle s (matOp A s)) ^ 2 := by
    linarith
  have hlt : ⟪s, matOp A s⟫_ℝ ^ 2 < ρ * ⟪matOp A s, matOp A s⟫_ℝ * ⟪s, s⟫_ℝ := by
    calc
      ⟪s, matOp A s⟫_ℝ ^ 2 ≤ ⟪s, s⟫_ℝ * ⟪matOp A s, matOp A s⟫_ℝ := hcs
      _ < ρ * (⟪s, s⟫_ℝ * ⟪matOp A s, matOp A s⟫_ℝ) :=
        lt_mul_of_one_lt_left (mul_pos hss hyy) hρ
      _ = ρ * ⟪matOp A s, matOp A s⟫_ℝ * ⟪s, s⟫_ℝ := by ring
  have hden_tbb : ⟪s, matOp A s⟫_ℝ -
      ρ * (⟪matOp A s, matOp A s⟫_ℝ / ⟪s, matOp A s⟫_ℝ) * ⟪s, s⟫_ℝ ≠ 0 := by
    intro hzero
    have hmul : (⟪s, matOp A s⟫_ℝ -
        ρ * (⟪matOp A s, matOp A s⟫_ℝ / ⟪s, matOp A s⟫_ℝ) * ⟪s, s⟫_ℝ) * ⟪s, matOp A s⟫_ℝ = 0 := by
      rw [hzero, zero_mul]
    have hcancel : (⟪matOp A s, matOp A s⟫_ℝ / ⟪s, matOp A s⟫_ℝ) * ⟪s, matOp A s⟫_ℝ =
        ⟪matOp A s, matOp A s⟫_ℝ := div_mul_cancel₀ _ hsy
    have hquad : ⟪s, matOp A s⟫_ℝ ^ 2 - ρ * ⟪matOp A s, matOp A s⟫_ℝ * ⟪s, s⟫_ℝ = 0 := by
      linear_combination hmul + ρ * ⟪s, s⟫_ℝ * hcancel
    linarith [hlt]
  have hden_num : ρ * ⟪matOp A s, matOp A s⟫_ℝ * ⟪s, s⟫_ℝ - ⟪s, matOp A s⟫_ℝ ^ 2 ≠ 0 :=
    (sub_pos.mpr hlt).ne'
  have hcomm : ⟪matOp A s, s⟫_ℝ = ⟪s, matOp A s⟫_ℝ := real_inner_comm s (matOp A s)
  have heq : quadTBBInvStep A s (posTarget s (matOp A s) ρ) =
      ((ρ - 1) / (ρ - Real.cos (InnerProductGeometry.angle s (matOp A s)) ^ 2)) *
        quadBB1InvStep A s := by
    rw [quadTBBInvStep_eq_shifted_quad, posTarget_def, bb2InvStep_def, quadBB1InvStep_def]
    simp only [hcomm]
    rw [div_eq_iff hden_tbb, hcos]
    field_simp [hss.ne', hyy.ne', hsy, hden_pos.ne']
    have hden_num2 : ⟪matOp A s, matOp A s⟫_ℝ * ρ * ⟪s, s⟫_ℝ - ⟪s, matOp A s⟫_ℝ ^ 2 ≠ 0 := by
      intro h0
      apply hden_num
      linarith
    rw [eq_div_iff hden_num2]
    ring
  have hbb1_pos : 0 < quadBB1InvStep A s := div_pos hsy_pos hss
  have hρ_pos : 0 < ρ := by linarith
  have hρ1_pos : 0 < ρ - 1 := sub_pos.mpr hρ
  have hlow_bb1 : ((ρ - 1) / ρ) * quadBB1InvStep A s ≤
      quadTBBInvStep A s (posTarget s (matOp A s) ρ) := by
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ hbb1_pos.le
    exact div_le_div_of_nonneg_left hρ1_pos.le hden_pos (by linarith)
  have hhigh_bb1 : quadTBBInvStep A s (posTarget s (matOp A s) ρ) ≤ quadBB1InvStep A s := by
    rw [heq]
    have hle1 : (ρ - 1) / (ρ - Real.cos (InnerProductGeometry.angle s (matOp A s)) ^ 2) ≤ 1 := by
      rw [div_le_one hden_pos]
      linarith
    nlinarith
  have hlow_lam : ((ρ - 1) / ρ) * lambdaMin hA ≤
      quadTBBInvStep A s (posTarget s (matOp A s) ρ) := by
    have h1 : ((ρ - 1) / ρ) * lambdaMin hA ≤ ((ρ - 1) / ρ) * quadBB1InvStep A s :=
      mul_le_mul_of_nonneg_left (lambdaMin_le_quadBB1InvStep hA hs)
        (div_nonneg hρ1_pos.le hρ_pos.le)
    exact le_trans h1 hlow_bb1
  have hhigh_lam : quadTBBInvStep A s (posTarget s (matOp A s) ρ) ≤ lambdaMax hA :=
    le_trans hhigh_bb1 (quadBB1InvStep_le_lambdaMax hA hs)
  exact ⟨heq, hlow_bb1, hhigh_bb1, hlow_lam, hhigh_lam⟩

/-- Iteration-dependent target `τ_k = k α^{BB2}_A(s)` (`ITER`): for `1 < ρ ≤ k`,
`((ρ - 1) / ρ) α^{BB1}_A(s) ≤ α_A(s, τ_k)` and
`((ρ - 1) / ρ) λ₁ ≤ α_A(s, τ_k) ≤ λₙ` (Section 3.7, Eq. (15)). -/
theorem quadTBBInvStep_iterTarget_bounds {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    [NeZero n] {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) {ρ : ℝ}
    (hρ : 1 < ρ) {k : ℕ} (hk : ρ ≤ k) :
    ((ρ - 1) / ρ) * quadBB1InvStep A s ≤ quadTBBInvStep A s (iterTarget s (matOp A s) k) ∧
    ((ρ - 1) / ρ) * lambdaMin hA ≤ quadTBBInvStep A s (iterTarget s (matOp A s) k) ∧
    quadTBBInvStep A s (iterTarget s (matOp A s) k) ≤ lambdaMax hA := by
  have hk1 : (1 : ℝ) < (k : ℝ) := lt_of_lt_of_le hρ hk
  have hpos := quadTBBInvStep_posTarget_eq_and_bounds hA hs hk1
  have hiter_eq : iterTarget s (matOp A s) k = posTarget s (matOp A s) (k : ℝ) := rfl
  rw [hiter_eq]
  have hρ_pos : 0 < ρ := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hratio : (ρ - 1) / ρ ≤ ((k : ℝ) - 1) / (k : ℝ) := by
    rw [div_le_div_iff₀ hρ_pos hk_pos]
    nlinarith
  refine ⟨?_, ?_, hpos.2.2.2.2⟩
  · exact le_trans
      (mul_le_mul_of_nonneg_right hratio
        ((lambdaMin_pos hA).le.trans (lambdaMin_le_quadBB1InvStep hA hs)))
      hpos.2.1
  · exact le_trans
      (mul_le_mul_of_nonneg_right hratio (lambdaMin_pos hA).le)
      hpos.2.2.2.1

theorem quadBB1InvStep_le_quadBB2InvStep {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) :
    quadBB1InvStep A s ≤ quadBB2InvStep A s := by
  have hss : 0 < ⟪s, s⟫_ℝ := real_inner_self_pos.mpr hs
  have hsAs : 0 < ⟪s, matOp A s⟫_ℝ := (matOp_isSPD hA).inner_pos hs
  have hcs : ⟪s, matOp A s⟫_ℝ ^ 2 ≤ ⟪s, s⟫_ℝ * ⟪matOp A s, matOp A s⟫_ℝ := by
    rw [sq]
    exact real_inner_mul_inner_self_le s (matOp A s)
  rw [quadBB1InvStep_def, quadBB2InvStep_def, div_le_div_iff₀ hss hsAs]
  linarith

/-- Lower bound `k λ₁ ≤ τ_k = k α^{BB2}_A(s)` for the `ITER` target (`s ≠ 0`, Section 3.7,
`harmstep.tex:534`). -/
theorem mul_lambdaMin_le_iterTarget {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) (k : ℕ) :
    (k : ℝ) * lambdaMin hA ≤ iterTarget s (matOp A s) k := by
  rw [iterTarget_def]
  have hle : lambdaMin hA ≤ bb2InvStep s (matOp A s) :=
    (lambdaMin_le_quadBB1InvStep hA hs).trans (quadBB1InvStep_le_quadBB2InvStep hA hs)
  exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)

/-- Divergence `τ_k = k α^{BB2}_k → +∞` for any sequence of nonzero steps `s_k ≠ 0` under the
`ITER` target (Section 3.7, `harmstep.tex:534`). -/
theorem tendsto_iterTarget_atTop {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) [NeZero n]
    (s : ℕ → EuclideanSpace ℝ (Fin n)) (hs : ∀ k : ℕ, s k ≠ 0) :
    Tendsto (fun k : ℕ ↦ iterTarget (s k) (matOp A (s k)) k) atTop atTop := by
  refine tendsto_atTop_mono (fun k ↦ mul_lambdaMin_le_iterTarget hA (hs k) k) ?_
  exact tendsto_natCast_atTop_atTop.atTop_mul_const (lambdaMin_pos hA)

/-- Two-sided `α^{BB1}` bound for `IBB2 ρ` (`ρ > 1`) valid for ALL `s ≠ 0`, covering both
non-eigenvectors and eigenvectors (Section 3.7). -/
theorem quadTBBInvStep_posTarget_between_bb1InvStep {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) [NeZero n] {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) {ρ : ℝ}
    (hρ : 1 < ρ) :
    ((ρ - 1) / ρ) * quadBB1InvStep A s ≤ quadTBBInvStep A s (posTarget s (matOp A s) ρ) ∧
      quadTBBInvStep A s (posTarget s (matOp A s) ρ) ≤ quadBB1InvStep A s := by
  have hb := quadTBBInvStep_posTarget_eq_and_bounds hA hs hρ
  exact ⟨hb.2.1, hb.2.2.1⟩

/-- Asymptotic tracking `α_A(s_k, τ_k) - α^{BB1}_A(s_k) → 0` as `k → ∞` for the `ITER` target
`τ_k = k α^{BB2}_A(s_k)` (`s_k ≠ 0`, Section 3.7, `harmstep.tex:534`). -/
theorem tendsto_quadTBBInvStep_iterTarget_sub_bb1InvStep {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) [NeZero n] (s : ℕ → EuclideanSpace ℝ (Fin n)) (hs : ∀ k : ℕ, s k ≠ 0) :
    Tendsto
      (fun k : ℕ ↦
        quadTBBInvStep A (s k) (iterTarget (s k) (matOp A (s k)) k) - quadBB1InvStep A (s k))
      atTop (nhds 0) := by
  have hlim : Tendsto (fun k : ℕ ↦ lambdaMax hA / (k : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by omega) hk
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by omega) hk
  have hb := quadTBBInvStep_posTarget_between_bb1InvStep hA (hs k) hk1
  have hiter : iterTarget (s k) (matOp A (s k)) k = posTarget (s k) (matOp A (s k)) k := rfl
  rw [hiter, Real.norm_eq_abs]
  have hbb1_le : quadBB1InvStep A (s k) ≤ lambdaMax hA :=
    quadBB1InvStep_le_lambdaMax hA (hs k)
  have hbb1_nonneg : 0 ≤ quadBB1InvStep A (s k) :=
    (lambdaMin_pos hA).le.trans (lambdaMin_le_quadBB1InvStep hA (hs k))
  have hdiff_nonpos :
      quadTBBInvStep A (s k) (posTarget (s k) (matOp A (s k)) k) - quadBB1InvStep A (s k) ≤ 0 :=
    sub_nonpos.mpr hb.2
  have hdiff_low :
      -(quadBB1InvStep A (s k) / (k : ℝ)) ≤
        quadTBBInvStep A (s k) (posTarget (s k) (matOp A (s k)) k) -
          quadBB1InvStep A (s k) := by
    have heq : ((k : ℝ) - 1) / (k : ℝ) * quadBB1InvStep A (s k) - quadBB1InvStep A (s k) =
        -(quadBB1InvStep A (s k) / (k : ℝ)) := by
      field_simp [hk_pos.ne']
      ring
    linarith [hb.1]
  rw [abs_of_nonpos hdiff_nonpos]
  calc
    -(quadTBBInvStep A (s k) (posTarget (s k) (matOp A (s k)) k) - quadBB1InvStep A (s k))
        ≤ quadBB1InvStep A (s k) / (k : ℝ) := by linarith
    _ ≤ lambdaMax hA / (k : ℝ) := div_le_div_of_nonneg_right hbb1_le hk_pos.le

end QuadraticTargetBounds

end TargetStrategies

end Papers.arxiv_2202_10213

end
