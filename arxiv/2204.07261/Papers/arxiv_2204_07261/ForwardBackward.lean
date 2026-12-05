module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rama Cont, Alain Rossier, RenYuan Xu,
   "Convergence and Implicit Regularization Properties of Gradient Descent for Deep Residual
   Networks", arXiv:2204.07261 (v1), https://arxiv.org/abs/2204.07261. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07261.Calculus

import Mathlib.Algebra.Order.Chebyshev

/-!
# Forward and Backward Propagation Bounds and Loss/Gradient Upper Estimates

Uniform upper and lower bounds on hidden states, operator-norm bounds on single-layer and backward
product Jacobians, backpropagation sensitivity bounds, MSE loss upper bound, and layerwise/total
gradient norm upper bounds.

## Main declarations

- `Papers.arxiv_2204_07261.norm_hiddenState_le`,
  `Papers.arxiv_2204_07261.norm_hiddenState_ge`,
  `Papers.arxiv_2204_07261.l2OpNorm_jacobianMat_le`,
  `Papers.arxiv_2204_07261.norm_jacobianMat_mulVec_single_le`,
  `Papers.arxiv_2204_07261.norm_backpropSens_le`:
  forward and backward propagation bounds (Lemma `lem:3_4_bounded_forward`).
- `Papers.arxiv_2204_07261.mseLoss_le_of_bounded`:
  MSE loss upper bound (Corollary `app:bound_loss_fct` with unit-norm data).
- `Papers.arxiv_2204_07261.norm_grad_layer_mseLoss_sq_le_two_exp`,
  `Papers.arxiv_2204_07261.norm_grad_layer_mseLoss_sq_le`,
  `Papers.arxiv_2204_07261.norm_grad_mseLoss_sq_le_two_exp`,
  `Papers.arxiv_2204_07261.norm_grad_mseLoss_sq_le`:
  layerwise and total gradient upper bounds (Lemma `lemma:gradient-upper` with unit-norm input
  data, plus sharp dimension-free variants).

## Source correspondence

Corresponds to `arXiv:2204.07261v1`:
- `sec/appendix.tex`: Lemma `\ref{lem:3_4_bounded_forward}`, Corollary `\ref{app:bound_loss_fct}`,
  and Lemma `\ref{lemma:gradient-upper}`.

## Formalization Notes

- Corollary `\ref{app:bound_loss_fct}` and Lemma `\ref{lemma:gradient-upper}` state only
  Assumption `\ref{3_4_assumptions_1}` `(i)`--`(ii)`, omitting the unit-norm data bounds
  `‖x_i‖ ≤ 1`, `‖y_i‖ ≤ 1` from Assumption `\ref{3_4_assumptions_1}` `(iii)` used in their proofs;
  we include these hypotheses explicitly.
-/

public section

noncomputable section

open Matrix
open scoped Gradient Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2204_07261

/-! ### 1. Pointwise Contraction and Exponential Power Helpers -/

/-- Coordinatewise multiplication by `c` with `|c_m| ≤ 1` is non-expansive in `ℓ₂`. -/
theorem norm_pointwise_mul_le_of_abs_le_one {d : ℕ} (c w : Fin d → ℝ)
    (hc : ∀ m, |c m| ≤ 1) :
    ‖WithLp.toLp 2 (fun m ↦ c m * w m)‖ ≤ ‖WithLp.toLp 2 w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have h1 : (c m) ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hc m) 2
  nlinarith [sq_nonneg (w m)]

/-- Under Assumption 1(i), `sigmaCoordwise σ` is norm-nonincreasing. -/
theorem norm_sigmaCoordwise_le {d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    (v : EuclideanSpace ℝ (Fin d)) : ‖sigmaCoordwise σ v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.real_norm_sq_eq, sigmaCoordwise_apply]
  exact Finset.sum_le_sum fun m _ ↦ by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hσ.abs_le _) 2

/-- Standard compound-interest bound `(1 + c_α / L) ^ k ≤ exp c_α` for `0 ≤ c_α` and `k ≤ L`. -/
theorem pow_one_add_div_le_exp {c_α : ℝ} (hc : 0 ≤ c_α) {k L : ℕ} (hk : k ≤ L) :
    (1 + c_α / L) ^ k ≤ Real.exp c_α := by
  have h1 : 1 ≤ 1 + c_α / L := le_add_of_nonneg_right (div_nonneg hc (Nat.cast_nonneg L))
  refine (pow_le_pow_right₀ h1 hk).trans ?_
  by_cases hL : L = 0
  · subst hL; simpa using Real.one_le_exp hc
  · have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    have hexp1 : 1 + c_α / L ≤ Real.exp (c_α / L) := by
      simpa [add_comm] using Real.add_one_le_exp (c_α / (L : ℝ))
    calc
      (1 + c_α / L) ^ L ≤ (Real.exp (c_α / L)) ^ L := pow_le_pow_left₀ (by positivity) hexp1 L
      _ = Real.exp ((L : ℝ) * (c_α / L)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp c_α := by rw [mul_div_cancel₀ _ hLpos.ne']

/-! ### 2. Forward and Backward Propagation Bounds (`lem:3_4_bounded_forward`) -/

/-- For `weightMaxFrobNorm α ≤ c_α * deltaScale L`, `‖layerJac_j - I‖₂ ≤ c_α / L`. -/
theorem l2OpNorm_layerJac_sub_one_le {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin L) :
    l2OpNorm (layerJac σ (deltaScale L) α x j - 1) ≤ c_α / L := by
  have hL : 0 < L := Nat.pos_of_ne_zero (Fin.pos j).ne'
  rw [layerJac_def, add_sub_cancel_left, l2OpNorm_smul, abs_of_nonneg (deltaScale_nonneg L)]
  have hmul : l2OpNorm (Matrix.diagonal
      (fun m ↦ deriv σ ((weightLayer α j *ᵥ (hiddenState σ (deltaScale L) α x j.1).ofLp) m)) *
        weightLayer α j) ≤ c_α * deltaScale L := by
    refine (l2OpNorm_mul_le _ _).trans ?_
    have hdiag : l2OpNorm (Matrix.diagonal
        (fun m : Fin d ↦
          deriv σ ((weightLayer α j *ᵥ (hiddenState σ (deltaScale L) α x j.1).ofLp) m))) ≤ 1 :=
      l2OpNorm_diagonal_le zero_le_one fun m ↦ hσ.abs_deriv_le _
    have hw : l2OpNorm (weightLayer α j) ≤ c_α * deltaScale L :=
      (l2OpNorm_le_frobenius _).trans ((norm_weightLayer_le_weightMaxFrobNorm α j).trans hα)
    exact (mul_le_mul hdiag hw (l2OpNorm_nonneg _) zero_le_one).trans_eq (one_mul _)
  calc
    deltaScale L * l2OpNorm (Matrix.diagonal _ * weightLayer α j)
        ≤ deltaScale L * (c_α * deltaScale L) :=
          mul_le_mul_of_nonneg_left hmul (deltaScale_nonneg L)
    _ = c_α * deltaScale L ^ 2 := by ring
    _ = c_α / L := by rw [deltaScale_sq hL, div_eq_mul_inv]

/-- Single-layer Jacobian operator norm bound: `‖layerJac_j‖₂ ≤ 1 + c_α / L`. -/
theorem l2OpNorm_layerJac_le {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin L) :
    l2OpNorm (layerJac σ (deltaScale L) α x j) ≤ 1 + c_α / L := by
  rw [← add_sub_cancel 1 (layerJac σ (deltaScale L) α x j)]
  exact (l2OpNorm_add_le _ _).trans
    (add_le_add l2OpNorm_one_le (l2OpNorm_layerJac_sub_one_le hσ hα x j))

/-- One-step forward hidden-state bound: `‖h_{k+1}‖ ≤ (1 + c_α / L) ‖h_k‖` for `k < L`. -/
theorem norm_hiddenState_succ_le {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < L) :
    ‖hiddenState σ (deltaScale L) α x (k + 1)‖ ≤
      (1 + c_α / L) * ‖hiddenState σ (deltaScale L) α x k‖ := by
  have hL : 0 < L := Nat.pos_of_ne_zero (by omega)
  rw [hiddenState_succ _ _ _ _ hk]
  have hmv :
      ‖WithLp.toLp 2 (weightLayer α ⟨k, hk⟩ *ᵥ (hiddenState σ (deltaScale L) α x k).ofLp)‖ ≤
        (c_α * deltaScale L) * ‖hiddenState σ (deltaScale L) α x k‖ :=
    (norm_toLp_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right
      ((l2OpNorm_le_frobenius _).trans
        ((norm_weightLayer_le_weightMaxFrobNorm α ⟨k, hk⟩).trans hα)) (norm_nonneg _))
  have htri : ‖hiddenState σ (deltaScale L) α x k +
      deltaScale L • sigmaCoordwise σ (WithLp.toLp 2
        (weightLayer α ⟨k, hk⟩ *ᵥ (hiddenState σ (deltaScale L) α x k).ofLp))‖ ≤
      ‖hiddenState σ (deltaScale L) α x k‖ +
        deltaScale L * ((c_α * deltaScale L) * ‖hiddenState σ (deltaScale L) α x k‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (deltaScale_nonneg L)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((norm_sigmaCoordwise_le hσ _).trans hmv) (deltaScale_nonneg L))
  refine htri.trans_eq ?_
  rw [show ‖hiddenState σ (deltaScale L) α x k‖ +
      deltaScale L * ((c_α * deltaScale L) * ‖hiddenState σ (deltaScale L) α x k‖) =
      (1 + c_α * deltaScale L ^ 2) * ‖hiddenState σ (deltaScale L) α x k‖ by ring,
    deltaScale_sq hL, div_eq_mul_inv]

/-- Power-form upper bound on hidden states: `‖h_k‖ ≤ (1 + c_α / L) ^ k * ‖x‖` for `k ≤ L`. -/
theorem norm_hiddenState_le_pow {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≤ L) :
    ‖hiddenState σ (deltaScale L) α x k‖ ≤ (1 + c_α / L) ^ k * ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < L := hk
    have hL : 0 < L := Nat.pos_of_ne_zero (by omega)
    have hc : 0 ≤ c_α := nonneg_of_mul_nonneg_left
      ((weightMaxFrobNorm_nonneg α).trans hα) (by rw [deltaScale_of_pos hL]; positivity)
    exact ((norm_hiddenState_succ_le hσ hα x hlt).trans
      (mul_le_mul_of_nonneg_left (ih hlt.le) (by positivity))).trans_eq (by ring)

private lemma hiddenState_eq_of_le {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (α : ParamSpace L d)
    (x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : L ≤ k) :
    hiddenState σ δ α x k = hiddenState σ δ α x L := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [← add_assoc, hiddenState_succ_of_le _ _ _ _ (Nat.le_add_right L r)]
    exact ih (Nat.le_add_right L r)

/-- Sharp exponential upper bound on hidden states: `‖h_k‖ ≤ ‖x‖ * exp c_α`. -/
theorem norm_hiddenState_le_exp {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ‖hiddenState σ (deltaScale L) α x k‖ ≤ ‖x‖ * Real.exp c_α := by
  rcases le_total k L with hk | hk
  · exact (norm_hiddenState_le_pow hσ hα x hk).trans
      ((mul_le_mul_of_nonneg_right (pow_one_add_div_le_exp hc hk) (norm_nonneg x)).trans_eq
        (mul_comm _ _))
  · rw [hiddenState_eq_of_le σ (deltaScale L) α x hk]
    exact (norm_hiddenState_le_pow hσ hα x le_rfl).trans
      ((mul_le_mul_of_nonneg_right (pow_one_add_div_le_exp hc le_rfl) (norm_nonneg x)).trans_eq
        (mul_comm _ _))

/-- Upper bound in Lemma `lem:3_4_bounded_forward`: `‖h_k‖ ≤ ‖x‖ * exp (1.1 * c_α)`. -/
theorem norm_hiddenState_le {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ‖hiddenState σ (deltaScale L) α x k‖ ≤ ‖x‖ * Real.exp (1.1 * c_α) :=
  (norm_hiddenState_le_exp hσ hc hα x k).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg x))

/-- Lower bound in Lemma `lem:3_4_bounded_forward`: for `L ≥ 5 c_α`,
`‖x‖ * exp (-2 * c_α) ≤ ‖h_k‖`. -/
theorem norm_hiddenState_ge {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) (hL : 5 * c_α ≤ L) {α : ParamSpace L d}
    (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ‖x‖ * Real.exp (-2 * c_α) ≤ ‖hiddenState σ (deltaScale L) α x k‖ := by
  suffices hmain : ∀ m ≤ L,
      ‖x‖ * Real.exp (-2 * c_α) ≤ ‖hiddenState σ (deltaScale L) α x m‖ by
    rcases le_total k L with hk | hk
    · exact hmain k hk
    · rw [hiddenState_eq_of_le σ (deltaScale L) α x hk]; exact hmain L le_rfl
  intro m hm
  have hsq_step : ∀ j < L,
      Real.exp (-4 * c_α / L) * ‖hiddenState σ (deltaScale L) α x j‖ ^ 2 ≤
        ‖hiddenState σ (deltaScale L) α x (j + 1)‖ ^ 2 := fun j hj ↦ by
    have hLpos : 0 < L := Nat.pos_of_ne_zero (by omega)
    have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hLpos
    set t : ℝ := c_α / L
    have ht0 : 0 ≤ t := div_nonneg hc hLr.le
    have ht5 : t ≤ 1 / 5 := (div_le_iff₀ hLr).mpr (by linarith)
    have hexp_poly : 1 ≤ (1 - 2 * t) * Real.exp (4 * t) := by
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 4 * t by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial,
        Nat.cast_one, div_one, pow_one] at hsum
      have hpoly : 1 + 4 * t + 8 * t ^ 2 ≤ Real.exp (4 * t) := by norm_num at hsum; linarith
      have h1 : (1 : ℝ) ≤ (1 - 2 * t) * (1 + 4 * t + 8 * t ^ 2) := by
        nlinarith [sq_nonneg t, mul_nonneg ht0 (sq_nonneg (1 / 5 - t))]
      exact h1.trans (mul_le_mul_of_nonneg_left hpoly (by linarith))
    have hexp_le : Real.exp (-4 * c_α / L) ≤ 1 - 2 * t := by
      rw [show -4 * c_α / (L : ℝ) = -(4 * t) by ring, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr hexp_poly
    let h := hiddenState σ (deltaScale L) α x j
    let s := sigmaCoordwise σ (WithLp.toLp 2 (weightLayer α ⟨j, hj⟩ *ᵥ h.ofLp))
    have hs_le : ‖s‖ ≤ (c_α * deltaScale L) * ‖h‖ :=
      (norm_sigmaCoordwise_le hσ _).trans ((norm_toLp_mulVec_le _ _).trans
        (mul_le_mul_of_nonneg_right ((l2OpNorm_le_frobenius _).trans
          ((norm_weightLayer_le_weightMaxFrobNorm α ⟨j, hj⟩).trans hα)) (norm_nonneg h)))
    have hcs : -((c_α * deltaScale L) * ‖h‖ ^ 2) ≤ @inner ℝ (EuclideanSpace ℝ (Fin d)) _ h s := by
      have h1 := neg_le_of_abs_le (abs_real_inner_le_norm h s)
      have h2 := neg_le_neg (mul_le_mul_of_nonneg_left hs_le (norm_nonneg h))
      linarith
    have hnorm_sq :
        ‖hiddenState σ (deltaScale L) α x (j + 1)‖ ^ 2 =
          ‖h‖ ^ 2 + 2 * deltaScale L * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ h s +
            deltaScale L ^ 2 * ‖s‖ ^ 2 := by
      rw [hiddenState_succ _ _ _ _ hj, norm_add_sq_real, norm_smul,
        Real.norm_of_nonneg (deltaScale_nonneg L), real_inner_smul_right]
      dsimp only [h, s]; ring
    have h2δ : -(2 * deltaScale L * ((c_α * deltaScale L) * ‖h‖ ^ 2)) ≤
        2 * deltaScale L * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ h s := by
      have hnonneg : 0 ≤ 2 * deltaScale L := mul_nonneg zero_le_two (deltaScale_nonneg L)
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hcs hnonneg
    have ht_eq : 2 * deltaScale L * ((c_α * deltaScale L) * ‖h‖ ^ 2) = 2 * t * ‖h‖ ^ 2 := by
      calc
        2 * deltaScale L * ((c_α * deltaScale L) * ‖h‖ ^ 2)
            = 2 * c_α * deltaScale L ^ 2 * ‖h‖ ^ 2 := by ring
        _ = 2 * c_α * (L : ℝ)⁻¹ * ‖h‖ ^ 2 := by rw [deltaScale_sq hLpos]
        _ = 2 * t * ‖h‖ ^ 2 := by dsimp [t]; ring
    have hge_lin : (1 - 2 * t) * ‖h‖ ^ 2 ≤ ‖hiddenState σ (deltaScale L) α x (j + 1)‖ ^ 2 := by
      rw [hnorm_sq]
      have hsq_s : 0 ≤ deltaScale L ^ 2 * ‖s‖ ^ 2 :=
        mul_nonneg (sq_nonneg (deltaScale L)) (sq_nonneg ‖s‖)
      linarith
    exact (mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)).trans hge_lin
  have hsq_pow : ∀ r ≤ L,
      Real.exp (-4 * c_α / L) ^ r * ‖x‖ ^ 2 ≤ ‖hiddenState σ (deltaScale L) α x r‖ ^ 2 := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      calc
        Real.exp (-4 * c_α / L) ^ (r + 1) * ‖x‖ ^ 2
            = Real.exp (-4 * c_α / L) * (Real.exp (-4 * c_α / L) ^ r * ‖x‖ ^ 2) := by ring
        _ ≤ Real.exp (-4 * c_α / L) * ‖hiddenState σ (deltaScale L) α x r‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hr)) (Real.exp_pos _).le
        _ ≤ ‖hiddenState σ (deltaScale L) α x (r + 1)‖ ^ 2 := hsq_step r hr
  have hexp_sq : (‖x‖ * Real.exp (-2 * c_α)) ^ 2 ≤
      Real.exp (-4 * c_α / L) ^ m * ‖x‖ ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_comm (‖x‖ ^ 2)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    by_cases hL0 : L = 0
    · subst hL0; obtain rfl := Nat.eq_zero_of_le_zero hm; simp; linarith
    · have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL0)
      calc
        (2 : ℝ) * (-2 * c_α) = (-4 * c_α / L) * L := by field_simp [hLr.ne']; ring
        _ ≤ (-4 * c_α / L) * m := mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hm)
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hLr.le)
        _ = (m : ℝ) * (-4 * c_α / L) := mul_comm _ _
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (hexp_sq.trans (hsq_pow m hm))

/-- Power-form upper bound on `jacobianMat`: `‖M_k‖₂ ≤ (1 + c_α / L) ^ (L - k)`. -/
theorem l2OpNorm_jacobianMat_le_pow {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    l2OpNorm (jacobianMat σ (deltaScale L) α x k) ≤ (1 + c_α / L) ^ (L - k) := by
  suffices haux : ∀ r k', r = L - k' →
      l2OpNorm (jacobianMat σ (deltaScale L) α x k') ≤ (1 + c_α / L) ^ r from haux (L - k) k rfl
  intro r
  induction r with
  | zero =>
    intro k' hr
    have hk' : L ≤ k' := Nat.sub_eq_zero_iff_le.mp hr.symm
    rw [jacobianMat_of_le _ _ _ _ hk']
    simpa using l2OpNorm_one_le
  | succ r ih =>
    intro k' hr
    have hk' : k' < L := by omega
    rw [jacobianMat_lt _ _ _ _ hk']
    have h1 : 0 ≤ 1 + c_α / L := add_nonneg zero_le_one (div_nonneg hc (Nat.cast_nonneg L))
    have ih_succ := ih (k' + 1) (by omega)
    exact ((l2OpNorm_mul_le _ _).trans (mul_le_mul ih_succ
      (l2OpNorm_layerJac_le hσ hα x ⟨k', hk'⟩) (l2OpNorm_nonneg _) (pow_nonneg h1 r))).trans_eq
      (pow_succ _ _).symm

/-- Exponential upper bound on `jacobianMat`: `‖M_k‖₂ ≤ exp c_α`. -/
theorem l2OpNorm_jacobianMat_le {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    l2OpNorm (jacobianMat σ (deltaScale L) α x k) ≤ Real.exp c_α :=
  (l2OpNorm_jacobianMat_le_pow hσ hc hα x k).trans (pow_one_add_div_le_exp hc (Nat.sub_le L k))

/-- Column bound in Lemma `lem:3_4_bounded_forward`: `‖M_k e_m‖₂ ≤ exp c_α`. -/
theorem norm_jacobianMat_mulVec_single_le {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) (m : Fin d) :
    ‖WithLp.toLp 2 ((jacobianMat σ (deltaScale L) α x k) *ᵥ Pi.single m 1)‖ ≤
      Real.exp c_α := by
  have h : WithLp.toLp 2 ((jacobianMat σ (deltaScale L) α x k) *ᵥ Pi.single m 1) =
      WithLp.toLp 2 ((jacobianMat σ (deltaScale L) α x k) *ᵥ
        (EuclideanSpace.single m (1 : ℝ)).ofLp) := by ext i; simp
  rw [h]
  exact (norm_toLp_mulVec_le _ _).trans (by simpa using l2OpNorm_jacobianMat_le hσ hc hα x k)

/-- Sensitivity norm bound: `‖G_k‖₂ ≤ exp c_α * ‖ŷ - y‖`. -/
theorem norm_backpropSens_le {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (x y : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ‖backpropSens σ (deltaScale L) α x y k‖ ≤
      Real.exp c_α * ‖resnetOutput σ (deltaScale L) α x - y‖ :=
  (norm_backpropSens_le_l2OpNorm σ (deltaScale L) α x y k).trans
    (mul_le_mul_of_nonneg_right (l2OpNorm_jacobianMat_le hσ hc hα x k) (norm_nonneg _))

/-! ### 3. Loss and Gradient Upper Bounds (`app:bound_loss_fct`, `lemma:gradient-upper`) -/

/-- Corollary `app:bound_loss_fct` (with unit-norm data): `J_L(α) ≤ 1 + exp (2.2 * c_α)`. -/
theorem mseLoss_le_of_bounded {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) {x y : Fin N → EuclideanSpace ℝ (Fin d)}
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) :
    mseLoss σ (deltaScale L) x y α ≤ 1 + Real.exp (2.2 * c_α) := by
  by_cases hN : N = 0
  · subst hN
    rw [mseLoss_def]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    positivity
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [mseLoss_def]
    have hitem : ∀ i : Fin N,
        sampleLoss (y i) (resnetOutput σ (deltaScale L) α (x i)) ≤
          1 + Real.exp (2.2 * c_α) := fun i ↦ by
      rw [sampleLoss_def, resnetOutput_def]
      have hyhat : ‖hiddenState σ (deltaScale L) α (x i) L‖ ≤ Real.exp (1.1 * c_α) := by
        simpa using (norm_hiddenState_le hσ hc hα (x i) L).trans
          (mul_le_mul_of_nonneg_right (hx i) (Real.exp_pos _).le)
      have hdiff := pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (hy i) hyhat)) 2
      have h2 : (Real.exp (1.1 * c_α)) ^ 2 = Real.exp (2.2 * c_α) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      nlinarith [sq_nonneg (1 - Real.exp (1.1 * c_α))]
    calc
      (N : ℝ)⁻¹ * ∑ i : Fin N, sampleLoss (y i) (resnetOutput σ (deltaScale L) α (x i))
          ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (1 + Real.exp (2.2 * c_α)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ hitem i) (inv_nonneg.mpr hNpos.le)
      _ = 1 + Real.exp (2.2 * c_α) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hNpos.ne', one_mul]

/-- Sharp layerwise gradient bound with `exp (2 * c_α)` via telescoping forward/backward powers.
-/
theorem norm_grad_layer_mseLoss_sq_le_two_exp {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) {x y : Fin N → EuclideanSpace ℝ (Fin d)}
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (hx : ∀ i, ‖x i‖ ≤ 1) (k : Fin L) :
    ‖weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k‖ ^ 2 ≤
      2 * Real.exp (2 * c_α) * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α := by
  by_cases hN : N = 0
  · subst hN
    rw [frobenius_norm_weightLayer_sq, mseLoss_def]
    simp [gradient_mseLoss_apply σ (deltaScale L) hσ.contDiff x y α k]
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hL : 0 < L := Nat.pos_of_ne_zero (Fin.pos k).ne'
    rw [frobenius_norm_weightLayer_sq]
    simp_rw [gradient_mseLoss_apply σ (deltaScale L) hσ.contDiff x y α k]
    let f : Fin d → Fin d → Fin N → ℝ := fun m n i ↦
      hiddenState σ (deltaScale L) α (x i) k.1 n *
        deriv σ ((weightLayer α k *ᵥ (hiddenState σ (deltaScale L) α (x i) k.1).ofLp) m) *
        backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1) m
    have hcs : ∀ m n : Fin d, ((deltaScale L / (N : ℝ)) * ∑ i : Fin N, f m n i) ^ 2 ≤
        (L : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ i : Fin N,
          (hiddenState σ (deltaScale L) α (x i) k.1 n) ^ 2 *
            (backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1) m) ^ 2 := fun m n ↦ by
      have hsq_sum : (∑ i : Fin N, f m n i) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, (f m n i) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f m n)
      have hcoeff : (deltaScale L / (N : ℝ)) ^ 2 * (N : ℝ) = (L : ℝ)⁻¹ * (N : ℝ)⁻¹ := by
        rw [div_pow, deltaScale_sq hL]; field_simp [hNpos.ne']
      rw [mul_pow]
      calc
        (deltaScale L / (N : ℝ)) ^ 2 * (∑ i : Fin N, f m n i) ^ 2
            ≤ (deltaScale L / (N : ℝ)) ^ 2 * ((N : ℝ) * ∑ i : Fin N, (f m n i) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq_sum (sq_nonneg _)
        _ = (L : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ i : Fin N, (f m n i) ^ 2 := by rw [← mul_assoc, hcoeff]
        _ ≤ (L : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ i : Fin N,
              (hiddenState σ (deltaScale L) α (x i) k.1 n) ^ 2 *
                (backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1) m) ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
              have hd1 : (deriv σ ((weightLayer α k *ᵥ
                  (hiddenState σ (deltaScale L) α (x i) k.1).ofLp) m)) ^ 2 ≤ 1 := by
                simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hσ.abs_deriv_le _) 2
              dsimp only [f]
              have hprod_nonneg : 0 ≤ (hiddenState σ (deltaScale L) α (x i) k.1 n) ^ 2 *
                  (backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1) m) ^ 2 := by positivity
              nlinarith
    have hsum_le :
        ∑ m : Fin d, ∑ n : Fin d, ((deltaScale L / (N : ℝ)) * ∑ i : Fin N, f m n i) ^ 2 ≤
          (L : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖hiddenState σ (deltaScale L) α (x i) k.1‖ ^ 2 *
              ‖backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1)‖ ^ 2 := by
      let ha_sq : Fin N → Fin d → ℝ := fun i n ↦ (hiddenState σ (deltaScale L) α (x i) k.1 n) ^ 2
      let hb_sq : Fin N → Fin d → ℝ :=
        fun i m ↦ (backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1) m) ^ 2
      calc
        ∑ m : Fin d, ∑ n : Fin d, ((deltaScale L / (N : ℝ)) * ∑ i : Fin N, f m n i) ^ 2
            ≤ ∑ m : Fin d, ∑ n : Fin d, (L : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ i : Fin N,
                ha_sq i n * hb_sq i m :=
              Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ hcs m n
        _ = (L : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ i : Fin N,
              (∑ n : Fin d, ha_sq i n) * (∑ m : Fin d, hb_sq i m) := by
            simp_rw [← Finset.mul_sum]; congr 1
            calc
              ∑ m : Fin d, ∑ n : Fin d, ∑ i : Fin N, ha_sq i n * hb_sq i m
                  = ∑ m : Fin d, ∑ i : Fin N, ∑ n : Fin d, ha_sq i n * hb_sq i m :=
                    Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
              _ = ∑ i : Fin N, ∑ m : Fin d, ∑ n : Fin d, ha_sq i n * hb_sq i m := Finset.sum_comm
              _ = ∑ i : Fin N, (∑ n : Fin d, ha_sq i n) * (∑ m : Fin d, hb_sq i m) := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [Finset.sum_comm, Finset.sum_mul]
                    exact Finset.sum_congr rfl fun n _ ↦ (Finset.mul_sum _ _ _).symm
        _ = (L : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ i : Fin N,
              ‖hiddenState σ (deltaScale L) α (x i) k.1‖ ^ 2 *
                ‖backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1)‖ ^ 2 := by
            simp_rw [EuclideanSpace.real_norm_sq_eq]; rfl
    refine hsum_le.trans ?_
    have htele : ∀ i : Fin N,
        ‖hiddenState σ (deltaScale L) α (x i) k.1‖ ^ 2 *
          ‖backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1)‖ ^ 2 ≤
          2 * Real.exp (2 * c_α) * sampleLoss (y i) (resnetOutput σ (deltaScale L) α (x i)) :=
      fun i ↦ by
        have hh := (norm_hiddenState_le_pow hσ hα (x i) k.isLt.le).trans
          (mul_le_mul_of_nonneg_left (hx i) (pow_nonneg (by positivity) _))
        rw [mul_one] at hh
        have hG := (norm_backpropSens_le_l2OpNorm σ (deltaScale L) α (x i) (y i) (k.1 + 1)).trans
          (mul_le_mul_of_nonneg_right
            (l2OpNorm_jacobianMat_le_pow hσ hc hα (x i) (k.1 + 1)) (norm_nonneg _))
        have hpow_exp : (1 + c_α / L) ^ k.1 * (1 + c_α / L) ^ (L - (k.1 + 1)) ≤ Real.exp c_α := by
          rw [← pow_add]
          exact pow_one_add_div_le_exp hc (by omega)
        have hprod :
            ‖hiddenState σ (deltaScale L) α (x i) k.1‖ *
              ‖backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1)‖ ≤
              Real.exp c_α * ‖resnetOutput σ (deltaScale L) α (x i) - y i‖ := by
          refine (mul_le_mul hh hG (norm_nonneg _) (pow_nonneg (by positivity) _)).trans ?_
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hpow_exp (norm_nonneg _)
        have hsq := pow_le_pow_left₀ (by positivity) hprod 2
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul] at hsq
        have hsl : ‖resnetOutput σ (deltaScale L) α (x i) - y i‖ ^ 2 =
            2 * sampleLoss (y i) (resnetOutput σ (deltaScale L) α (x i)) := by
          rw [sampleLoss_def, norm_sub_rev]; ring
        rw [hsl] at hsq
        have he2 : Real.exp ((2 : ℕ) * c_α) = Real.exp (2 * c_α) := by norm_num
        rw [he2] at hsq
        linarith
    calc
      (L : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖hiddenState σ (deltaScale L) α (x i) k.1‖ ^ 2 *
            ‖backpropSens σ (deltaScale L) α (x i) (y i) (k.1 + 1)‖ ^ 2
          ≤ (L : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ i : Fin N,
              (2 * Real.exp (2 * c_α) *
                sampleLoss (y i) (resnetOutput σ (deltaScale L) α (x i))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ htele i) (by positivity)
      _ = 2 * Real.exp (2 * c_α) * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α := by
          rw [mseLoss_def, ← Finset.mul_sum]; ring

/-- Dimension-free layerwise gradient bound with `exp (4.2 * c_α)`. -/
theorem norm_grad_layer_mseLoss_sq_le_sharp {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) {x y : Fin N → EuclideanSpace ℝ (Fin d)}
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (hx : ∀ i, ‖x i‖ ≤ 1) (k : Fin L) :
    ‖weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k‖ ^ 2 ≤
      2 * Real.exp (4.2 * c_α) * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α := by
  refine (norm_grad_layer_mseLoss_sq_le_two_exp hσ hc hα hx k).trans ?_
  have hexp : Real.exp (2 * c_α) ≤ Real.exp (4.2 * c_α) := Real.exp_le_exp.mpr (by linarith)
  have hm := mseLoss_nonneg σ (deltaScale L) x y α
  gcongr

/-- Lemma `lemma:gradient-upper` (with unit-norm input data):
`‖∇_{α_k} J_L(α)‖_F² ≤ 2 d exp (4.2 c_α) L⁻¹ J_L(α)`. -/
theorem norm_grad_layer_mseLoss_sq_le {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) {x y : Fin N → EuclideanSpace ℝ (Fin d)}
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (hx : ∀ i, ‖x i‖ ≤ 1) (k : Fin L) :
    ‖weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k‖ ^ 2 ≤
      2 * (d : ℝ) * Real.exp (4.2 * c_α) * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α := by
  by_cases hd : d = 0
  · subst hd
    have hzero : weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k = 0 := by
      ext m; exact Fin.elim0 m
    simp [hzero]
  · have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd)
    have hm := mseLoss_nonneg σ (deltaScale L) x y α
    refine (norm_grad_layer_mseLoss_sq_le_sharp hσ hc hα hx k).trans ?_
    calc
      2 * Real.exp (4.2 * c_α) * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α
          = 2 * 1 * Real.exp (4.2 * c_α) * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α := by ring
      _ ≤ 2 * (d : ℝ) * Real.exp (4.2 * c_α) * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α := by
          gcongr

/-- Sharp total gradient norm bound with `exp (2 * c_α)`. -/
theorem norm_grad_mseLoss_sq_le_two_exp {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) {x y : Fin N → EuclideanSpace ℝ (Fin d)}
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖∇ (mseLoss σ (deltaScale L) x y) α‖ ^ 2 ≤
      2 * Real.exp (2 * c_α) * mseLoss σ (deltaScale L) x y α := by
  rw [norm_paramSpace_sq]
  by_cases hL : L = 0
  · subst hL
    have hm := mseLoss_nonneg σ (deltaScale 0) x y α
    simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  · have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    calc
      ∑ k : Fin L, ‖weightLayer (∇ (mseLoss σ (deltaScale L) x y) α) k‖ ^ 2
          ≤ ∑ _k : Fin L,
              (2 * Real.exp (2 * c_α) * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α) :=
            Finset.sum_le_sum fun k _ ↦ norm_grad_layer_mseLoss_sq_le_two_exp hσ hc hα hx k
      _ = (L : ℝ) *
            (2 * Real.exp (2 * c_α) * (L : ℝ)⁻¹ * mseLoss σ (deltaScale L) x y α) := by simp
      _ = 2 * Real.exp (2 * c_α) * mseLoss σ (deltaScale L) x y α := by field_simp [hLpos.ne']

/-- Dimension-free total gradient norm bound `‖∇ J_L(α)‖² ≤ 2 exp (4.2 c_α) J_L(α)`. -/
theorem norm_grad_mseLoss_sq_le {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) {x y : Fin N → EuclideanSpace ℝ (Fin d)}
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖∇ (mseLoss σ (deltaScale L) x y) α‖ ^ 2 ≤
      2 * Real.exp (4.2 * c_α) * mseLoss σ (deltaScale L) x y α := by
  refine (norm_grad_mseLoss_sq_le_two_exp hσ hc hα hx).trans ?_
  have hexp : Real.exp (2 * c_α) ≤ Real.exp (4.2 * c_α) := Real.exp_le_exp.mpr (by linarith)
  have hm := mseLoss_nonneg σ (deltaScale L) x y α
  gcongr

/-- Total gradient norm bound with dimension factor: `‖∇ J_L(α)‖² ≤ 2 d exp (4.2 c_α) J_L(α)`. -/
theorem norm_grad_mseLoss_sq_le_mul_dim {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 ≤ c_α) {x y : Fin N → EuclideanSpace ℝ (Fin d)}
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖∇ (mseLoss σ (deltaScale L) x y) α‖ ^ 2 ≤
      2 * (d : ℝ) * Real.exp (4.2 * c_α) * mseLoss σ (deltaScale L) x y α := by
  by_cases hd : d = 0
  · subst hd
    have hzero : ∇ (mseLoss σ (deltaScale L) x y) α = 0 := by ext p; exact Fin.elim0 p.2.1
    simp [hzero]
  · have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd)
    have hm := mseLoss_nonneg σ (deltaScale L) x y α
    refine (norm_grad_mseLoss_sq_le hσ hc hα hx).trans ?_
    calc
      2 * Real.exp (4.2 * c_α) * mseLoss σ (deltaScale L) x y α
          = 2 * 1 * Real.exp (4.2 * c_α) * mseLoss σ (deltaScale L) x y α := by ring
      _ ≤ 2 * (d : ℝ) * Real.exp (4.2 * c_α) * mseLoss σ (deltaScale L) x y α := by gcongr

end Papers.arxiv_2204_07261
