module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rama Cont, Alain Rossier, RenYuan Xu,
   "Convergence and Implicit Regularization Properties of Gradient Descent for Deep Residual
   Networks", arXiv:2204.07261 (v4), https://arxiv.org/abs/2204.07261. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07261.Hessian

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Source Discrepancies: Counterexamples and Symmetric Hessian Taylor Repair

Constructive counterexamples on genuine carriers (`Real.tanh`, `ParamSpace L d`,
`EuclideanSpace ℝ (Fin d)`) demonstrating each source statement discrepancy in `arXiv:2204.07261v4`,
together with the symmetric right-endpoint Hessian Taylor repair.

## Main declarations

- `Papers.arxiv_2204_07261.counterexample_bound_loss_fct_without_unit_data`:
  disproof of the unguarded loss bound without unit-norm data hypotheses.
- `Papers.arxiv_2204_07261.counterexample_gradient_upper_without_unit_data`:
  disproof of the unguarded layerwise gradient upper bound without unit-norm input hypotheses.
- `Papers.arxiv_2204_07261.counterexample_hessian_without_unit_data`:
  disproof of the unguarded Hessian spectral norm bound without unit-norm data hypotheses.
- `Papers.arxiv_2204_07261.counterexample_bound_loss_function_without_unit_data`:
  disproof of the unguarded one-step loss decrease estimate without unit-norm data hypotheses.
- `Papers.arxiv_2204_07261.counterexample_neighbour_grad`:
  disproof of the neighboring-layer gradient difference decomposition under all standing
  assumptions.
- `Papers.arxiv_2204_07261.counterexample_lemma_g`:
  disproof of the multiplicative-plus-error update bound on neighboring-layer weight differences
  under all standing assumptions.
- `Papers.arxiv_2204_07261.counterexample_hessian_lemma_without_ball`,
  `Papers.arxiv_2204_07261.abs_sub_sub_inner_gradient_right_le_of_hessian_bound`:
  disproof of the Hessian Taylor bound when `‖x₀‖ < R` and `‖x - x₀‖ < R` without `‖x‖ < R`
  (violating both left- and right-endpoint bounds), and the repaired right-endpoint bound.
- `Papers.arxiv_2204_07261.counterexample_gronwall_sqrt_typo`:
  disproof of the square-root discrete Grönwall bound with the printed constant-index factor `u_n`.

## Source correspondence

Corresponds to `arXiv:2204.07261v4`:
- `sec/3_results.tex`: `\ref{lemma-g}`.
- `sec/appendix.tex`: `\ref{app:bound_loss_fct}`, `\ref{lemma:gradient-upper}`,
  `\ref{app:hessian}`, `\ref{lem:neighbour-grad}`, `\ref{bound-loss-function}`,
  `\ref{hessian-lemma}`, and `\ref{lemma:gronwall}` `(ii)`.

## Formalization Notes

- Corollary `\ref{app:bound_loss_fct}`, Lemma `\ref{lemma:gradient-upper}`, Lemma
  `\ref{app:hessian}`, and Lemma `\ref{bound-loss-function}` omit the unit-norm data hypotheses
  `‖x_i‖ ≤ 1` and `‖y_i‖ ≤ 1` from Assumption `\ref{3_4_assumptions_1}` `(iii)` that are used in
  their proofs.
- Lemma `\ref{lem:neighbour-grad}` drops a `δ_L²`-order cross term involving column sums of
  `α_{k+1}` when expanding `M_k - M_{k+1}`, making the stated norm bound on `ξ_{k,mn}` fail even
  when `α_{k+1} = α_k` and row `n` of `α_k` vanishes.
- Lemma `\ref{lemma-g}` omits the pure `O(δ_L²)` second-order contribution in `S_2(α)` that does
  not vanish when `g_k(α) = 0`.
- Lemma `\ref{hessian-lemma}` bounds `∇² f` only on `{z : ‖z‖ < R}` while assuming only
  `‖x - x₀‖ < R` (failing even when `‖x₀‖ < R` and `‖x - x₀‖ < R`, where both left- and
  right-endpoint bounds fail), and writes `∇ f(x)` rather than `∇ f(x₀)`; adding `‖x₀‖ < R` and
  `‖x‖ < R` validates both the left- and right-endpoint forms.
- Lemma `\ref{lemma:gronwall}` `(ii)` prints `u_n^{1/2}` instead of `u_{n'}^{1/2}` inside the
  product over `n' < n`.
-/

public section

noncomputable section

open Matrix
open scoped Gradient Matrix.Norms.Frobenius NNReal RealInnerProductSpace

namespace Papers.arxiv_2204_07261

/-! ### 1. Elementary Exponential, Hyperbolic, Norm, and Zero-Parameter Helpers -/

private lemma exp_three_quarters_le : Real.exp (3 / 4 : ℝ) ≤ 4 := by
  have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 4)
    (by linarith [Real.add_one_le_exp (-(3 / 4 : ℝ))] : (1 / 4 : ℝ) ≤ Real.exp (-(3 / 4 : ℝ)))
  rw [Real.exp_neg, one_div, inv_inv] at hinv; linarith

private lemma exp_le_four_pow {c : ℝ} {k : ℕ} (hc : c ≤ (k : ℝ) * (3 / 4 : ℝ)) :
    Real.exp c ≤ (4 : ℝ) ^ k :=
  calc Real.exp c ≤ Real.exp ((k : ℝ) * (3 / 4 : ℝ)) := Real.exp_le_exp.mpr hc
    _ = (Real.exp (3 / 4 : ℝ)) ^ k := by rw [Real.exp_nat_mul]
    _ ≤ 4 ^ k := pow_le_pow_left₀ (Real.exp_pos _).le exp_three_quarters_le k

private lemma four_pow_inv_le_exp_neg {c : ℝ} {k : ℕ} (hc : c ≤ (k : ℝ) * (3 / 4 : ℝ)) :
    ((4 : ℝ) ^ k)⁻¹ ≤ Real.exp (-c) := by
  rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (exp_le_four_pow hc)

private lemma tanh_half_ge_one_third : (1 / 3 : ℝ) ≤ Real.tanh (1 / 2 : ℝ) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h12 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  have htanh : Real.tanh (1 / 2 : ℝ) = (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne']; rw [h12]; ring
  rw [htanh, le_div_iff₀ (by linarith)]; linarith

private lemma abs_coord_le_norm {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) (m : ι) :
    |v m| ≤ ‖v‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)

private lemma norm_euclideanSingle_fin1 (a : ℝ) :
    ‖(EuclideanSpace.single (0 : Fin 1) a : EuclideanSpace ℝ (Fin 1))‖ = |a| :=
  (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by rw [EuclideanSpace.real_norm_sq_eq]; simp)

private lemma single_sub_single_fin1 (a b : ℝ) :
    (EuclideanSpace.single (0 : Fin 1) a : EuclideanSpace ℝ (Fin 1)) -
      EuclideanSpace.single 0 b = EuclideanSpace.single 0 (a - b) := by
  ext m; fin_cases m; simp

private lemma mseLoss_fin1 {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ)
    (x y : Fin 1 → EuclideanSpace ℝ (Fin d)) (α : ParamSpace L d) :
    mseLoss σ δ x y α = sampleLoss (y 0) (resnetOutput σ δ α (x 0)) := by
  rw [mseLoss_def, Finset.univ_unique, Finset.sum_singleton]; norm_num

private lemma gradient_mseLoss_fin1_apply {L d : ℕ} (σ : ℝ → ℝ) (δ : ℝ) (hσ : ContDiff ℝ 2 σ)
    (x y : Fin 1 → EuclideanSpace ℝ (Fin d)) (α : ParamSpace L d) (k : Fin L) (m n : Fin d) :
    ∇ (mseLoss σ δ x y) α (k, m, n) =
      δ * hiddenState σ δ α (x 0) k.1 n *
        deriv σ ((weightLayer α k *ᵥ (hiddenState σ δ α (x 0) k.1).ofLp) m) *
        backpropSens σ δ α (x 0) (y 0) (k.1 + 1) m := by
  rw [gradient_mseLoss_apply σ δ hσ x y α k m n, Finset.univ_unique, Finset.sum_singleton]
  simp; ring

private lemma hiddenState_zero_param {L d : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    hiddenState Real.tanh δ (0 : ParamSpace L d) x k = x := by
  induction k with
  | zero => rw [hiddenState_zero]
  | succ k ih =>
    by_cases hk : k < L
    · rw [hiddenState_succ _ _ _ _ hk, ih, weightLayer_zero, Matrix.zero_mulVec]
      ext m; simp [Real.tanh_zero]
    · rw [hiddenState_succ_of_le _ _ _ _ (not_lt.mp hk), ih]

private lemma jacobianMat_zero_param {L d : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    jacobianMat Real.tanh δ (0 : ParamSpace L d) x k = 1 := by
  suffices haux : ∀ r m, r = L - m →
      jacobianMat Real.tanh δ (0 : ParamSpace L d) x m = 1 from haux (L - k) k rfl
  intro r; induction r with
  | zero => intro m hm; exact jacobianMat_of_le _ _ _ _ (Nat.sub_eq_zero_iff_le.mp hm.symm)
  | succ r ih =>
    intro m hm; have hlt : m < L := by omega
    rw [jacobianMat_lt _ _ _ _ hlt, ih (m + 1) (by omega), one_mul,
      layerJac_def, weightLayer_zero, Matrix.mul_zero, smul_zero, add_zero]

private lemma weightMaxFrobNorm_zero {L d : ℕ} :
    weightMaxFrobNorm (0 : ParamSpace L d) = 0 :=
  le_antisymm (weightMaxFrobNorm_le_of_forall le_rfl fun k ↦ by simp) (weightMaxFrobNorm_nonneg _)

/-! ### 2. Unguarded Loss, Gradient, Hessian, and GD Step Bounds Without Unit-Norm Data -/

/-- Counterexample showing that without unit-norm data bounds, the empirical MSE loss at
`α = 0` with depth `L = 5` and `c_α = 1` can strictly exceed `1 + exp (2.2 * c_α)`. -/
theorem counterexample_bound_loss_fct_without_unit_data :
    ∃ (N L d : ℕ) (c_α : ℝ) (x y : Fin N → EuclideanSpace ℝ (Fin d)) (α : ParamSpace L d),
      0 < N ∧ 0 < d ∧ 0 < c_α ∧ 5 * c_α ≤ L ∧ weightMaxFrobNorm α ≤ c_α * deltaScale L ∧
      mseLoss Real.tanh (deltaScale L) x y α > 1 + Real.exp (2.2 * c_α) := by
  let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let y : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (20 : ℝ)
  refine ⟨1, 5, 1, 1, x, y, 0, by decide, by decide, zero_lt_one, by norm_num, ?_, ?_⟩
  · rw [weightMaxFrobNorm_zero, one_mul]; exact deltaScale_nonneg 5
  · have hres : resnetOutput Real.tanh (deltaScale 5) (0 : ParamSpace 5 1) (x 0) = 0 := by
      rw [resnetOutput_def]; exact hiddenState_zero_param (deltaScale 5) 0 5
    have hmse : mseLoss Real.tanh (deltaScale 5) x y (0 : ParamSpace 5 1) = 200 := by
      rw [mseLoss_fin1, sampleLoss_def, hres]; simp [y]; norm_num
    have hexp := exp_le_four_pow (c := 2.2 * 1) (k := 3) (by norm_num)
    rw [hmse]; norm_num at hexp; linarith

/-- Counterexample showing that without unit-norm input data, the layerwise squared gradient
Frobenius norm can strictly exceed `2 * d * exp (4.2 * c_α) * L⁻¹ * J_L(α)`. -/
theorem counterexample_gradient_upper_without_unit_data :
    ∃ (N L d : ℕ) (c_α : ℝ) (x y : Fin N → EuclideanSpace ℝ (Fin d)) (α : ParamSpace L d)
      (k : Fin L),
      0 < N ∧ 0 < d ∧ 0 < c_α ∧ 5 * c_α ≤ L ∧ weightMaxFrobNorm α ≤ c_α * deltaScale L ∧
      ‖weightLayer (∇ (mseLoss Real.tanh (deltaScale L) x y) α) k‖ ^ 2 >
        2 * (d : ℝ) * Real.exp (4.2 * c_α) * (L : ℝ)⁻¹ *
          mseLoss Real.tanh (deltaScale L) x y α := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1000 : ℝ)
  let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ x₀
  let y : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let k0 : Fin 5 := ⟨0, by decide⟩
  refine ⟨1, 5, 1, 1, x, y, 0, k0, by decide, by decide, zero_lt_one, by norm_num, ?_, ?_⟩
  · rw [weightMaxFrobNorm_zero, one_mul]; exact deltaScale_nonneg 5
  · have hres : resnetOutput Real.tanh (deltaScale 5) (0 : ParamSpace 5 1) x₀ = x₀ := by
      rw [resnetOutput_def]; exact hiddenState_zero_param (deltaScale 5) x₀ 5
    have hsens : backpropSens Real.tanh (deltaScale 5) (0 : ParamSpace 5 1) x₀ 0 1 0 = 1000 := by
      rw [backpropSens_apply, hres, jacobianMat_zero_param]; simp [x₀]
    have hgrad : ∇ (mseLoss Real.tanh (deltaScale 5) x y) (0 : ParamSpace 5 1) (k0, 0, 0) =
        deltaScale 5 * 1000000 := by
      dsimp [x, y]
      have hk0 : k0.1 = 0 := rfl
      rw [gradient_mseLoss_fin1_apply Real.tanh (deltaScale 5) Real.contDiff_tanh _ _ 0 k0 0 0,
        hk0, hiddenState_zero_param, hsens]; simp [x₀, Real.deriv_tanh]; ring
    have hlhs : ‖weightLayer (∇ (mseLoss Real.tanh (deltaScale 5) x y) (0 : ParamSpace 5 1))
        k0‖ ^ 2 = 200000000000 := by
      rw [frobenius_norm_weightLayer_sq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Finset.sum_singleton, hgrad, mul_pow,
        deltaScale_sq (by decide : 0 < 5)]; norm_num
    have hmse : mseLoss Real.tanh (deltaScale 5) x y (0 : ParamSpace 5 1) = 500000 := by
      rw [mseLoss_fin1, sampleLoss_def, hres, zero_sub, norm_neg]; simp [x₀]; norm_num
    have hexp := exp_le_four_pow (c := 4.2 * 1) (k := 6) (by norm_num)
    rw [hlhs, hmse]; norm_num at hexp; nlinarith

/-- Counterexample showing that without unit-norm data bounds, the Hessian spectral norm can
strictly exceed `5 * d * exp (4.3 * c_α)`. -/
theorem counterexample_hessian_without_unit_data :
    ∃ (N L d : ℕ) (c_α : ℝ) (x y : Fin N → EuclideanSpace ℝ (Fin d)) (α : ParamSpace L d),
      0 < N ∧ 0 < d ∧ 0 < c_α ∧ 5 * c_α ≤ L ∧ weightMaxFrobNorm α ≤ c_α * deltaScale L ∧
      ‖fderiv ℝ (∇ (mseLoss Real.tanh (deltaScale L) x y)) α‖ >
        5 * (d : ℝ) * Real.exp (4.3 * c_α) := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1000 : ℝ)
  let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ x₀
  let y : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let k0 : Fin 5 := ⟨0, by decide⟩
  let U : ParamSpace 5 1 := singleLayerParam k0 1
  refine ⟨1, 5, 1, 1, x, y, 0, by decide, by decide, zero_lt_one, by norm_num, ?_, ?_⟩
  · rw [weightMaxFrobNorm_zero, one_mul]; exact deltaScale_nonneg 5
  · have hU_norm : ‖U‖ = 1 := by
      have hsq : ‖U‖ ^ 2 = 1 := by
        rw [norm_paramSpace_sq]
        have hw : ∀ j : Fin 5, ‖weightLayer U j‖ ^ 2 = if j = k0 then (1 : ℝ) else 0 :=
          fun j ↦ by
            rw [frobenius_norm_weightLayer_sq]
            simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, U,
              singleLayerParam_apply]
            split_ifs <;> simp
        simp [hw]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    have hw_layer0 : ∀ t : ℝ, weightLayer (t • U) k0 = t • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
      fun t ↦ by ext m n; simp [U, k0]
    have hw_layer_ne : ∀ (t : ℝ) (j : Fin 5), j ≠ k0 → weightLayer (t • U) j = 0 :=
      fun t j hj ↦ by ext m n; simp [U, hj]
    have hhid1 : ∀ t : ℝ, hiddenState Real.tanh (deltaScale 5) (t • U) x₀ 1 =
        EuclideanSpace.single 0 (1000 + deltaScale 5 * Real.tanh (t * 1000)) := fun t ↦ by
      rw [hiddenState_succ _ _ _ _ (by decide : 0 < 5), hiddenState_zero, hw_layer0]
      ext m; fin_cases m; simp [x₀]
    have hhid_ge1 : ∀ (t : ℝ) (r : ℕ), 1 ≤ r →
        hiddenState Real.tanh (deltaScale 5) (t • U) x₀ r =
          hiddenState Real.tanh (deltaScale 5) (t • U) x₀ 1 := fun t r hr ↦ by
      induction r with
      | zero => omega
      | succ r ih =>
        rcases eq_or_lt_of_le hr with h1 | h1
        · cases h1; rfl
        · by_cases hr5 : r < 5
          · have hjne : (⟨r, hr5⟩ : Fin 5) ≠ k0 := by simp [k0, Fin.ext_iff]; omega
            rw [hiddenState_succ _ _ _ _ hr5, hw_layer_ne t _ hjne, Matrix.zero_mulVec]
            have hzt : sigmaCoordwise Real.tanh (WithLp.toLp 2 (0 : Fin 1 → ℝ)) = 0 := by
              ext m; simp [Real.tanh_zero]
            rw [hzt, smul_zero, add_zero]; exact ih (by omega)
          · rw [hiddenState_succ_of_le _ _ _ _ (not_lt.mp hr5)]; exact ih (by omega)
    have hjac1 : ∀ t : ℝ, jacobianMat Real.tanh (deltaScale 5) (t • U) x₀ 1 = 1 := fun t ↦ by
      suffices haux : ∀ s m, s = 5 - m → 1 ≤ m →
          jacobianMat Real.tanh (deltaScale 5) (t • U) x₀ m = 1 from
        haux 4 1 (by decide) le_rfl
      intro s; induction s with
      | zero => intro m hm _; exact jacobianMat_of_le _ _ _ _ (Nat.sub_eq_zero_iff_le.mp hm.symm)
      | succ s ih =>
        intro m hsm hm1; have hlt : m < 5 := by omega
        have hjne : (⟨m, hlt⟩ : Fin 5) ≠ k0 := fun h ↦ by
          have : m = 0 := by simpa [k0, Fin.ext_iff] using h
          omega
        rw [jacobianMat_lt _ _ _ _ hlt, ih (m + 1) (by omega) (by omega), one_mul,
          layerJac_def, hw_layer_ne t _ hjne, Matrix.mul_zero, smul_zero, add_zero]
    let J : ParamSpace 5 1 → ℝ := mseLoss Real.tanh (deltaScale 5) x y
    have hcurve : ∀ t : ℝ, ∇ J (t • U) (k0, 0, 0) =
        deltaScale 5 * 1000 * (1 - Real.tanh (t * 1000) ^ 2) *
          (1000 + deltaScale 5 * Real.tanh (t * 1000)) := fun t ↦ by
      dsimp [J, x, y]
      have hk0 : k0.1 = 0 := rfl
      rw [gradient_mseLoss_fin1_apply Real.tanh (deltaScale 5) Real.contDiff_tanh _ _ (t • U)
        k0 0 0, hk0]
      have hres : resnetOutput Real.tanh (deltaScale 5) (t • U) x₀ =
          EuclideanSpace.single 0 (1000 + deltaScale 5 * Real.tanh (t * 1000)) := by
        rw [resnetOutput_def, hhid_ge1 t 5 (by decide), hhid1 t]
      have hsens : backpropSens Real.tanh (deltaScale 5) (t • U) x₀ 0 1 0 =
          1000 + deltaScale 5 * Real.tanh (t * 1000) := by
        rw [backpropSens_apply, hres, hjac1 t]; simp
      have hpre : (weightLayer (t • U) k0 *ᵥ
          (hiddenState Real.tanh (deltaScale 5) (t • U) x₀ 0).ofLp) 0 = t * 1000 := by
        rw [hiddenState_zero, hw_layer0]; simp [x₀]
      rw [hpre, Real.deriv_tanh, Real.one_sub_tanh_sq, hsens, hiddenState_zero]; simp [x₀]
    have hg_deriv : HasDerivAt (fun t : ℝ ↦ ∇ J (t • U) (k0, 0, 0)) 200000 0 := by
      rw [show (fun t : ℝ ↦ ∇ J (t • U) (k0, 0, 0)) =
          fun t ↦ deltaScale 5 * 1000 * (1 - Real.tanh (t * 1000) ^ 2) *
            (1000 + deltaScale 5 * Real.tanh (t * 1000)) from funext hcurve]
      have hlin : HasDerivAt (fun t : ℝ ↦ t * 1000) 1000 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (1000 : ℝ)
      have ht : HasDerivAt (fun t : ℝ ↦ Real.tanh (t * 1000)) 1000 0 := by
        simpa [Function.comp_def] using (Real.hasDerivAt_tanh (0 * 1000)).comp 0 hlin
      have hpow : HasDerivAt (fun t : ℝ ↦ 1 - Real.tanh (t * 1000) ^ 2) 0 0 := by
        simpa [Real.tanh_zero] using (HasDerivAt.pow ht 2).const_sub 1
      have hprod := (hpow.const_mul (deltaScale 5 * 1000)).mul
        ((ht.const_mul (deltaScale 5)).const_add 1000)
      convert hprod using 1
      simp only [zero_mul, Real.tanh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero, mul_one, mul_zero, zero_add]
      rw [show deltaScale 5 * 1000 * (deltaScale 5 * 1000) = deltaScale 5 ^ 2 * 1000000 by ring,
        deltaScale_sq (by decide : 0 < 5)]
      norm_num
    have hgrad_diff : HasFDerivAt (∇ J) (fderiv ℝ (∇ J) 0) ((0 : ℝ) • U) := by
      rw [zero_smul]
      exact (((contDiff_mseLoss Real.contDiff_tanh (deltaScale 5) x y).gradient_right
        (m := 1) le_rfl).differentiable one_ne_zero 0).hasFDerivAt
    have hcomp_grad : HasDerivAt (fun t : ℝ ↦ ∇ J (t • U)) (fderiv ℝ (∇ J) 0 U) 0 := by
      simpa [Function.comp_def] using hgrad_diff.comp_hasDerivAt (0 : ℝ)
        (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const U)
    have hcoord_deriv : HasDerivAt (fun t : ℝ ↦ ∇ J (t • U) (k0, 0, 0))
        ((fderiv ℝ (∇ J) 0 U) (k0, 0, 0)) 0 := by
      simpa [Function.comp_def, paramCoordCLM_apply] using
        (paramCoordCLM k0 0 0).hasFDerivAt.comp_hasDerivAt 0 hcomp_grad
    have hcoord_le := abs_coord_le_norm (fderiv ℝ (∇ J) 0 U) (k0, 0, 0)
    have hnorm_le : ‖fderiv ℝ (∇ J) 0 U‖ ≤ ‖fderiv ℝ (∇ J) 0‖ := by
      simpa [hU_norm, mul_one] using (fderiv ℝ (∇ J) 0).le_opNorm U
    have hexp := exp_le_four_pow (c := 4.3 * 1) (k := 6) (by norm_num)
    rw [hcoord_deriv.unique hg_deriv] at hcoord_le; norm_num at hcoord_le hexp
    linarith [hcoord_le.trans hnorm_le]

/-- Counterexample showing that without unit-norm data bounds, a single gradient descent step can
strictly violate the one-step loss decrease inequality even when all parameter-norm, PL-like
gradient lower bound, and learning-rate hypotheses hold. -/
theorem counterexample_bound_loss_function_without_unit_data :
    ∃ (N L d T : ℕ) (x y : Fin N → EuclideanSpace ℝ (Fin d)) (α₀ : ParamSpace L d)
      (c_α c_under c_bar η : ℕ → ℝ),
      0 < N ∧ 0 < L ∧ 0 < d ∧ 0 < T ∧
      (∀ t, 0 < c_α t ∧ 0 < c_under t ∧ 0 < c_bar t ∧ 0 < η t) ∧
      (∀ t < T, 5 * c_α t ≤ L) ∧
      (∀ t < T,
        weightMaxFrobNorm (gdTrajectory Real.tanh (deltaScale L) x y η α₀ t) ≤
          c_α t * deltaScale L) ∧
      (∀ t < T,
        ‖∇ (mseLoss Real.tanh (deltaScale L) x y)
            (gdTrajectory Real.tanh (deltaScale L) x y η α₀ t)‖ ^ 2 ≥
          c_under t * mseLoss Real.tanh (deltaScale L) x y
            (gdTrajectory Real.tanh (deltaScale L) x y η α₀ t) -
            c_bar t * (L : ℝ)⁻¹) ∧
      (∀ t < T,
        η t < min ((1 / 2 : ℝ) * c_α t * Real.exp (-3.2 * c_α t))
          ((1 / 10 : ℝ) * c_under t * (d : ℝ)⁻¹ * Real.exp (-8.5 * c_α t))) ∧
      mseLoss Real.tanh (deltaScale L) x y (gdTrajectory Real.tanh (deltaScale L) x y η α₀ T) >
        Real.exp (-(1 / 2 : ℝ) * ∑ t' ∈ Finset.range T, c_under t' * η t') *
          mseLoss Real.tanh (deltaScale L) x y α₀ +
          (L : ℝ)⁻¹ * ∑ t' ∈ Finset.range T, c_bar t' * η t' := by
  let η0 : ℝ := (1 / 20 : ℝ) * Real.exp (-1.7)
  have hη0_pos : 0 < η0 := by positivity
  let M : ℝ := 1000
  let ε : ℝ := 1 / (2 * M ^ 2 * η0)
  have hε_pos : 0 < ε := by positivity
  let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 M
  let y : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (M - ε)
  let c_α : ℕ → ℝ := fun _ ↦ 1 / 5
  let c_under : ℕ → ℝ := fun _ ↦ 1
  let c_bar : ℕ → ℝ := fun _ ↦ 1 / 1000000
  let η : ℕ → ℝ := fun _ ↦ η0
  have hres0 : resnetOutput Real.tanh (deltaScale 1) (0 : ParamSpace 1 1) (x 0) = x 0 := by
    rw [resnetOutput_def]; exact hiddenState_zero_param (deltaScale 1) (x 0) 1
  have hsens0 :
      backpropSens Real.tanh (deltaScale 1) (0 : ParamSpace 1 1) (x 0) (y 0) 1 0 = ε := by
    rw [backpropSens_apply, hres0, jacobianMat_zero_param]; simp [x, y]
  have hgrad0 :
      ∇ (mseLoss Real.tanh (deltaScale 1) x y) (0 : ParamSpace 1 1) (0, 0, 0) = M * ε := by
    rw [gradient_mseLoss_fin1_apply Real.tanh (deltaScale 1) Real.contDiff_tanh x y 0 0 0 0,
      Fin.val_zero, hiddenState_zero_param, hsens0, deltaScale_of_pos one_pos]
    simp [x, Real.deriv_tanh]
  have hmse0 : mseLoss Real.tanh (deltaScale 1) x y (0 : ParamSpace 1 1) = (1 / 2 : ℝ) * ε ^ 2 := by
    rw [mseLoss_fin1, sampleLoss_def, hres0]
    simp only [x, y, single_sub_single_fin1, norm_euclideanSingle_fin1]; rw [sq_abs]; ring
  refine ⟨1, 1, 1, 1, x, y, 0, c_α, c_under, c_bar, η,
    by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; exact ⟨by norm_num [c_α], by norm_num [c_under], by norm_num [c_bar], hη0_pos⟩
  · intro t _; norm_num [c_α]
  · intro t ht; obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    rw [gdTrajectory_zero, weightMaxFrobNorm_zero, deltaScale_of_pos one_pos]; norm_num [c_α]
  · intro t ht; obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
    rw [gdTrajectory_zero, show ‖∇ (mseLoss Real.tanh (deltaScale 1) x y) (0 : ParamSpace 1 1)‖ ^ 2
      = (M * ε) ^ 2 by
      rw [norm_paramSpace_sq, Finset.univ_unique, Finset.sum_singleton,
        frobenius_norm_weightLayer_sq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Finset.sum_singleton, hgrad0], hmse0]
    dsimp [c_under, c_bar]; nlinarith [sq_nonneg ε]
  · intro t _
    have hexp_le : Real.exp (-1.7 : ℝ) ≤ Real.exp (-0.64) := Real.exp_le_exp.mpr (by norm_num)
    have hpos : 0 < Real.exp (-1.7 : ℝ) := Real.exp_pos _
    exact lt_min (by dsimp [η, η0, c_α]; norm_num; linarith)
      (by dsimp [η, η0, c_under, c_α]; norm_num; linarith)
  · have hexp_lb := four_pow_inv_le_exp_neg (c := 1.7) (k := 3) (by norm_num)
    have hη0_lb : (1 / 1280 : ℝ) ≤ η0 := by dsimp [η0]; norm_num at hexp_lb; linarith
    have hη0_ub : η0 ≤ 1 / 20 := by
      dsimp [η0]; have := Real.exp_le_one_iff.mpr (by norm_num : (-1.7 : ℝ) ≤ 0); linarith
    have hε_ub : ε ≤ 1 / 1000 := by
      dsimp [ε, M]; rw [one_div, inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
    let α₁ : ParamSpace 1 1 := gdTrajectory Real.tanh (deltaScale 1) x y η 0 1
    have hα₁_entry : α₁ (0, 0, 0) = -(1 / (2 * M)) := by
      change (gdTrajectory Real.tanh (deltaScale 1) x y η 0 1) (0, 0, 0) = _
      rw [gdTrajectory_succ, gdTrajectory_zero, gradStep_def]
      simp only [zero_sub, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, η]
      rw [hgrad0]; dsimp [ε]; field_simp [hη0_pos.ne']
    have hres1 : resnetOutput Real.tanh (deltaScale 1) α₁ (x 0) =
        EuclideanSpace.single 0 (M - Real.tanh (1 / 2 : ℝ)) := by
      rw [resnetOutput_def, hiddenState_succ _ _ _ _ one_pos, hiddenState_zero,
        deltaScale_of_pos one_pos]
      ext m; fin_cases m
      have harg : (weightLayer α₁ 0 *ᵥ (x 0).ofLp) 0 = -(1 / 2 : ℝ) := by
        simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, weightLayer_apply, hα₁_entry, x, PiLp.single_apply, ↓reduceIte]
        field_simp [show M ≠ 0 by norm_num [M]]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sigmaCoordwise_apply]
      rw [show (⟨0, one_pos⟩ : Fin 1) = 0 by rfl, harg, Real.tanh_neg]; simp [x]; ring
    have hmse1 : mseLoss Real.tanh (deltaScale 1) x y α₁ =
        (1 / 2 : ℝ) * (Real.tanh (1 / 2 : ℝ) - ε) ^ 2 := by
      rw [mseLoss_fin1, sampleLoss_def, hres1]
      simp only [y, single_sub_single_fin1, norm_euclideanSingle_fin1]; rw [sq_abs]; ring
    have hlhs : (1 / 32 : ℝ) < mseLoss Real.tanh (deltaScale 1) x y α₁ := by
      rw [hmse1]; have ht := tanh_half_ge_one_third; nlinarith
    have hrhs_exp : Real.exp (-(1 / 2 : ℝ) * ∑ t' ∈ Finset.range 1, c_under t' * η t') ≤ 1 :=
      Real.exp_le_one_iff.mpr (by simp [c_under, η]; linarith)
    have hm0_le : mseLoss Real.tanh (deltaScale 1) x y (0 : ParamSpace 1 1) ≤
        (1 / 2 : ℝ) * (1 / 1000 : ℝ) ^ 2 := by rw [hmse0]; gcongr
    have hterm1 := mul_le_mul hrhs_exp hm0_le
      (mseLoss_nonneg Real.tanh (deltaScale 1) x y 0) zero_le_one
    have hterm2 :
        ((1 : ℕ) : ℝ)⁻¹ * ∑ t' ∈ Finset.range 1, c_bar t' * η t' ≤ (1 / 1000000 : ℝ) := by
      simp [c_bar, η]; linarith
    change mseLoss Real.tanh (deltaScale 1) x y α₁ > _; linarith

/-! ### 3. Diagonal Witness Under Standing Assumptions for Neighboring-Layer Lemmas -/

private def diagWitnessU : ℝ := 1 / 10000000
private def diagWitnessEps : ℝ := 1 / 1000000

private def diagWitnessX : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)

private def diagWitnessY : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦
    EuclideanSpace.single 0 ((1 - diagWitnessU ^ 2) / (1 + diagWitnessU ^ 2)) +
      EuclideanSpace.single 1 ((2 * diagWitnessU) / (1 + diagWitnessU ^ 2))

private def diagWitnessAlpha : ParamSpace 5 2 :=
  WithLp.toLp 2 fun p : Fin 5 × Fin 2 × Fin 2 ↦ if p.2 = (1, 1) then diagWitnessEps else 0

private lemma diagWitness_layer_eq :
    weightLayer diagWitnessAlpha ⟨1, by decide⟩ =
      weightLayer diagWitnessAlpha ⟨0, by decide⟩ := by
  ext a b; simp [diagWitnessAlpha]

private lemma diagWitness_mulVec_x (j : Fin 5) :
    weightLayer diagWitnessAlpha j *ᵥ (diagWitnessX 0).ofLp = 0 := by
  ext m; fin_cases m <;> simp [Matrix.mulVec, dotProduct, diagWitnessAlpha, diagWitnessX]

private lemma diagWitness_hidden (r : ℕ) :
    hiddenState Real.tanh (deltaScale 5) diagWitnessAlpha (diagWitnessX 0) r = diagWitnessX 0 := by
  induction r with
  | zero => rw [hiddenState_zero]
  | succ r ih =>
    by_cases hr : r < 5
    · rw [hiddenState_succ _ _ _ _ hr, ih, diagWitness_mulVec_x]; ext m; simp [Real.tanh_zero]
    · rw [hiddenState_succ_of_le _ _ _ _ (not_lt.mp hr), ih]

private lemma diagWitness_preact_zero (k : Fin 5) (m : Fin 2) :
    (weightLayer diagWitnessAlpha k *ᵥ
      (hiddenState Real.tanh (deltaScale 5) diagWitnessAlpha (diagWitnessX 0) k.1).ofLp) m =
      0 := by
  rw [diagWitness_hidden, diagWitness_mulVec_x]; rfl

private lemma diagWitness_layerJac (j : Fin 5) :
    layerJac Real.tanh (deltaScale 5) diagWitnessAlpha (diagWitnessX 0) j =
      Matrix.diagonal
        (fun m : Fin 2 ↦ if m = 0 then 1 else 1 + deltaScale 5 * diagWitnessEps) := by
  ext m n
  rw [layerJac_apply, diagWitness_preact_zero]
  fin_cases m <;> fin_cases n <;> simp [diagWitnessAlpha, Real.deriv_tanh]

private lemma diagWitness_jacobianMat {r : ℕ} (hr : r ≤ 5) :
    jacobianMat Real.tanh (deltaScale 5) diagWitnessAlpha (diagWitnessX 0) r =
      Matrix.diagonal (fun m : Fin 2 ↦
        if m = 0 then 1 else (1 + deltaScale 5 * diagWitnessEps) ^ (5 - r)) := by
  suffices haux : ∀ s k, s = 5 - k → k ≤ 5 →
      jacobianMat Real.tanh (deltaScale 5) diagWitnessAlpha (diagWitnessX 0) k =
        Matrix.diagonal (fun m : Fin 2 ↦
          if m = 0 then 1 else (1 + deltaScale 5 * diagWitnessEps) ^ s) from
    haux (5 - r) r rfl hr
  intro s; induction s with
  | zero =>
    intro k hsk _; rw [jacobianMat_of_le _ _ _ _ (Nat.sub_eq_zero_iff_le.mp hsk.symm)]
    ext m n; fin_cases m <;> fin_cases n <;> simp
  | succ s ih =>
    intro k hsk _; have hk : k < 5 := by omega
    rw [jacobianMat_lt _ _ _ _ hk, ih (k + 1) (by omega) hk, diagWitness_layerJac]
    ext m n; fin_cases m <;> fin_cases n <;> simp [pow_succ]

private lemma diagWitness_assumptions :
    IsSeparatedUnitData 1 diagWitnessX diagWitnessY ∧
    HasSmallInitWeights 1 1 diagWitnessAlpha ∧
    HasSmallInitialLoss Real.tanh 1 diagWitnessX diagWitnessY diagWitnessAlpha ∧
    weightMaxFrobNorm diagWitnessAlpha ≤ 1 * deltaScale 5 := by
  refine ⟨⟨?_, ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [EuclideanSpace.real_norm_sq_eq]; simp [diagWitnessX, PiLp.single_apply])
  · intro i; fin_cases i
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      simp [diagWitnessY, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, diagWitnessU,
        PiLp.single_apply]; norm_num)
  · rw [hasSmallInitWeights_def]
    intro k m; fin_cases m
    · have h0 : WithLp.toLp 2 (weightLayer diagWitnessAlpha k 0) = 0 := by
        ext n; fin_cases n <;> simp [diagWitnessAlpha]
      dsimp; rw [h0, norm_zero]; positivity
    · have hnorm : ‖WithLp.toLp 2 (weightLayer diagWitnessAlpha k 1)‖ = diagWitnessEps :=
        (sq_eq_sq₀ (norm_nonneg _) (by norm_num [diagWitnessEps])).mp
          (by simp [EuclideanSpace.real_norm_sq_eq, diagWitnessAlpha])
      dsimp; rw [hnorm]
      have hrpow : (2 : ℝ) ^ (-(9 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 32 := by
        rw [← Real.rpow_add zero_lt_two]; norm_num
      have hexp := four_pow_inv_le_exp_neg (c := 4.2 * 1) (k := 6) (by norm_num)
      rw [show -(4.2 * 1 : ℝ) = -4.2 * 1 by norm_num] at hexp
      have hnum : diagWitnessEps ≤ ((1 : ℝ) / 32) * ((4 : ℝ) ^ 6)⁻¹ * (5 : ℝ)⁻¹ := by
        norm_num [diagWitnessEps]
      refine hnum.trans ?_
      calc ((1 : ℝ) / 32) * ((4 : ℝ) ^ 6)⁻¹ * (5 : ℝ)⁻¹
          ≤ ((1 : ℝ) / 32) * Real.exp (-4.2 * 1) * (5 : ℝ)⁻¹ := by gcongr
        _ = _ := by rw [← hrpow]; simp only [Nat.cast_one, Real.one_rpow, mul_one]
  · rw [hasSmallInitialLoss_def]
    have hres : resnetOutput Real.tanh (deltaScale 5) diagWitnessAlpha (diagWitnessX 0) =
        diagWitnessX 0 := by rw [resnetOutput_def]; exact diagWitness_hidden 5
    have hmse : mseLoss Real.tanh (deltaScale 5) diagWitnessX diagWitnessY diagWitnessAlpha ≤
        2 / 10 ^ 14 := by
      rw [mseLoss_fin1, hres, sampleLoss_def]
      simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply,
        diagWitnessX, diagWitnessY, PiLp.single_apply, Fin.isValue, diagWitnessU]
      norm_num
    have hexp := four_pow_inv_le_exp_neg (c := 8.2 * 1) (k := 11) (by norm_num)
    rw [show -(8.2 * 1 : ℝ) = -8.2 * 1 by norm_num] at hexp
    have hnum : (2 : ℝ) / 10 ^ 14 ≤
        (2 : ℝ) ^ (-(15 : ℤ)) * (3 : ℝ) ^ (-(2 : ℤ)) * ((1 : ℕ) : ℝ) ^ (-(2 : ℤ)) *
          ((2 : ℕ) : ℝ) ^ (-(1 : ℤ)) * (1 : ℝ) ^ 2 * ((4 : ℝ) ^ 11)⁻¹ := by norm_num
    exact hmse.trans (hnum.trans (by gcongr))
  · refine weightMaxFrobNorm_le_of_forall (by rw [one_mul]; exact deltaScale_nonneg 5) fun k ↦ ?_
    have hfk : ‖weightLayer diagWitnessAlpha k‖ = diagWitnessEps :=
      (sq_eq_sq₀ (norm_nonneg _) (by norm_num [diagWitnessEps])).mp
        (by rw [frobenius_norm_weightLayer_sq]; simp [Fin.sum_univ_two, diagWitnessAlpha])
    rw [hfk, one_mul, deltaScale_of_pos (by decide : 0 < 5),
      le_inv_comm₀ (by norm_num [diagWitnessEps]) (Real.sqrt_pos.mpr (by norm_num))]
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num [diagWitnessEps])).mp ?_
    rw [Real.sq_sqrt (by norm_num)]; norm_num [diagWitnessEps]

private lemma diagWitness_grad_diff_ne :
    ∇ (mseLoss Real.tanh (deltaScale 5) diagWitnessX diagWitnessY) diagWitnessAlpha
        (⟨0, by decide⟩, 1, 0) -
      ∇ (mseLoss Real.tanh (deltaScale 5) diagWitnessX diagWitnessY) diagWitnessAlpha
        (⟨1, by decide⟩, 1, 0) ≠ 0 := by
  have hres : resnetOutput Real.tanh (deltaScale 5) diagWitnessAlpha (diagWitnessX 0) =
      diagWitnessX 0 := by rw [resnetOutput_def]; exact diagWitness_hidden 5
  have hgrad_k : ∀ k : Fin 5,
      ∇ (mseLoss Real.tanh (deltaScale 5) diagWitnessX diagWitnessY) diagWitnessAlpha (k, 1, 0) =
        deltaScale 5 *
          ((1 + deltaScale 5 * diagWitnessEps) ^ (5 - (k.1 + 1)) * -(diagWitnessY 0 1)) :=
    fun k ↦ by
      rw [gradient_mseLoss_fin1_apply Real.tanh (deltaScale 5) Real.contDiff_tanh
        diagWitnessX diagWitnessY diagWitnessAlpha k 1 0,
        diagWitness_preact_zero, diagWitness_hidden, backpropSens_apply,
        diagWitness_jacobianMat k.isLt, hres]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, diagWitnessX, PiLp.single_apply,
        Real.deriv_tanh]
  rw [hgrad_k ⟨0, by decide⟩, hgrad_k ⟨1, by decide⟩]
  have hdiff : deltaScale 5 * ((1 + deltaScale 5 * diagWitnessEps) ^ 4 * -(diagWitnessY 0 1)) -
      deltaScale 5 * ((1 + deltaScale 5 * diagWitnessEps) ^ 3 * -(diagWitnessY 0 1)) =
      -(deltaScale 5 ^ 2 * diagWitnessEps * (1 + deltaScale 5 * diagWitnessEps) ^ 3 *
        diagWitnessY 0 1) := by ring
  have h0 : 5 - ((⟨0, by decide⟩ : Fin 5).1 + 1) = 4 := rfl
  have h1 : 5 - ((⟨1, by decide⟩ : Fin 5).1 + 1) = 3 := rfl
  rw [h0, h1, hdiff, neg_ne_zero]
  have hδ : 0 < deltaScale 5 := by rw [deltaScale_of_pos (by decide : 0 < 5)]; positivity
  have hε : 0 < diagWitnessEps := by norm_num [diagWitnessEps]
  have hy1 : 0 < diagWitnessY 0 1 := by simp [diagWitnessY, diagWitnessU]; norm_num
  positivity

/-! ### 4. Neighboring-Layer Gradient and Update Counterexamples Under Standing Assumptions -/

/-- Counterexample showing that under all standing assumptions, the neighboring-layer gradient
difference decomposition fails at `k = 0, m = 1, n = 0` on the diagonal weight witness because a
`δ_L²` cross term persists even when `α_{k+1} = α_k` and row `n` of `α_k` vanishes. -/
theorem counterexample_neighbour_grad :
    ∃ (N L d : ℕ) (c₀ : ℝ) (x y : Fin N → EuclideanSpace ℝ (Fin d)) (α : ParamSpace L d)
      (k : Fin L) (hk : k.1 + 1 < L) (m n : Fin d),
      0 < N ∧ 0 < d ∧ 0 < c₀ ∧ 5 * c₀ ≤ L ∧ 4 * c₀ ^ 2 ≤ L ∧
      weightMaxFrobNorm α ≤ c₀ * deltaScale L ∧
      IsSeparatedUnitData c₀ x y ∧ HasSmallInitWeights N c₀ α ∧
      HasSmallInitialLoss Real.tanh c₀ x y α ∧
      ∀ ξ : Fin N → EuclideanSpace ℝ (Fin d),
        (∀ i : Fin N,
          ‖ξ i‖ ^ 2 ≤
            2 * (hiddenState Real.tanh (deltaScale L) α (x i) k.1 n) ^ 2 *
              ‖weightLayer α ⟨k.1 + 1, hk⟩ - weightLayer α k‖ ^ 2 +
            2 * ‖WithLp.toLp 2 (weightLayer α k n)‖ ^ 4 *
              ‖hiddenState Real.tanh (deltaScale L) α (x i) k.1‖ ^ 4) →
        ∇ (mseLoss Real.tanh (deltaScale L) x y) α (k, m, n) -
          ∇ (mseLoss Real.tanh (deltaScale L) x y) α (⟨k.1 + 1, hk⟩, m, n) ≠
          (deltaScale L / (N : ℝ)) * ∑ i : Fin N,
            hiddenState Real.tanh (deltaScale L) α (x i) k.1 n *
              (deriv Real.tanh
                  ((weightLayer α k *ᵥ
                    (hiddenState Real.tanh (deltaScale L) α (x i) k.1).ofLp) m) -
                deriv Real.tanh
                  ((weightLayer α ⟨k.1 + 1, hk⟩ *ᵥ
                    (hiddenState Real.tanh (deltaScale L) α (x i) (k.1 + 1)).ofLp) m)) *
              backpropSens Real.tanh (deltaScale L) α (x i) (y i) (k.1 + 2) m +
            (deltaScale L ^ 2 / (N : ℝ)) * ∑ i : Fin N,
              @inner ℝ (EuclideanSpace ℝ (Fin d)) _
                (backpropSens Real.tanh (deltaScale L) α (x i) (y i) (k.1 + 2)) (ξ i) := by
  obtain ⟨hsep, hinit, hloss, hmax⟩ := diagWitness_assumptions
  refine ⟨1, 5, 2, 1, diagWitnessX, diagWitnessY, diagWitnessAlpha, ⟨0, by decide⟩, by decide,
    1, 0, by decide, by decide, zero_lt_one, by norm_num, by norm_num, hmax, hsep, hinit, hloss, ?_⟩
  intro ξ hξ
  have hrow0 : WithLp.toLp 2 (weightLayer diagWitnessAlpha ⟨0, by decide⟩ 0) = 0 := by
    ext b; fin_cases b <;> simp [diagWitnessAlpha]
  have hξ0 : ξ 0 = 0 := by
    have h0 := hξ 0
    rw [diagWitness_layer_eq, sub_self, norm_zero, hrow0, norm_zero] at h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      add_zero] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _)))
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.zero_add]
  rw [diagWitness_preact_zero ⟨0, by decide⟩ 1, diagWitness_preact_zero ⟨1, by decide⟩ 1, hξ0]
  simp only [sub_self, mul_zero, zero_mul, inner_zero_right, add_zero]
  exact diagWitness_grad_diff_ne

/-- Counterexample showing that under all standing assumptions, the update bound on
`g_k(α) = (1/2) L² ‖α_{k+1} - α_k‖_F²` fails for every big-O constant `C_O` when
`α_{k+1} = α_k` (so `g_k(α) = 0` while `g_k(α̃) > 0`). -/
theorem counterexample_lemma_g :
    ∃ (N L d : ℕ) (c₀ c_α η : ℝ) (x y : Fin N → EuclideanSpace ℝ (Fin d))
      (α : ParamSpace L d) (k : Fin L) (hk : k.1 + 1 < L),
      0 < N ∧ 0 < d ∧ 0 < c₀ ∧ 0 < c_α ∧ 0 < η ∧ 5 * c_α ≤ L ∧ 5 * c₀ ≤ L ∧ 4 * c₀ ^ 2 ≤ L ∧
      weightMaxFrobNorm α ≤ c_α * deltaScale L ∧
      IsSeparatedUnitData c₀ x y ∧ HasSmallInitWeights N c₀ α ∧
      HasSmallInitialLoss Real.tanh c₀ x y α ∧
      ∀ C_O : ℝ,
        let g : ParamSpace L d → ℝ := fun β ↦
          (1 / 2 : ℝ) * (L : ℝ) ^ 2 * ‖weightLayer β ⟨k.1 + 1, hk⟩ - weightLayer β k‖ ^ 2
        let α' := gradStep Real.tanh (deltaScale L) x y η α
        g α' > g α * (1 + deltaScale L * η * (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖hiddenState Real.tanh (deltaScale L) α (x i) k.1‖ ^ 2 *
            ‖(backpropSens Real.tanh (deltaScale L) α (x i) (y i) (k.1 + 2)).ofLp‖) ^ 2 +
          C_O * (c_α * Real.exp (2.1 * c_α) * (c_α * Real.exp (1.1 * c_α) * (L : ℝ)⁻¹ +
            2 * deltaScale L) * η * Real.sqrt (g α) *
              Real.sqrt (mseLoss Real.tanh (deltaScale L) x y α)) := by
  obtain ⟨hsep, hinit, hloss, hmax⟩ := diagWitness_assumptions
  refine ⟨1, 5, 2, 1, 1, 1, diagWitnessX, diagWitnessY, diagWitnessAlpha, ⟨0, by decide⟩,
    by decide, by decide, by decide, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num,
    by norm_num, by norm_num, hmax, hsep, hinit, hloss, ?_⟩
  intro C_O
  have hg0 : (1 / 2 : ℝ) * ((5 : ℕ) : ℝ) ^ 2 *
      ‖weightLayer diagWitnessAlpha ⟨1, by decide⟩ -
        weightLayer diagWitnessAlpha ⟨0, by decide⟩‖ ^ 2 = 0 := by
    rw [diagWitness_layer_eq, sub_self, norm_zero]; ring
  let α' := gradStep Real.tanh (deltaScale 5) diagWitnessX diagWitnessY 1 diagWitnessAlpha
  have hne_mat : weightLayer α' ⟨1, by decide⟩ - weightLayer α' ⟨0, by decide⟩ ≠ 0 := by
    intro heq
    have hcomp := congrFun (congrFun heq 1) 0
    have hα_entry : diagWitnessAlpha (⟨1, by decide⟩, 1, 0) =
        diagWitnessAlpha (⟨0, by decide⟩, 1, 0) := by simp [diagWitnessAlpha]
    simp only [α', gradStep_def, weightLayer_sub, one_smul, Matrix.sub_apply,
      weightLayer_apply, Matrix.zero_apply] at hcomp
    exact diagWitness_grad_diff_ne (by linarith)
  have hnorm_pos : 0 < ‖weightLayer α' ⟨1, by decide⟩ - weightLayer α' ⟨0, by decide⟩‖ :=
    norm_pos_iff.mpr hne_mat
  dsimp only
  rw [hg0]
  simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero, gt_iff_lt]
  positivity

/-! ### 5. Hessian Taylor Lemma Counterexample and Symmetric Right-Endpoint Repair -/

/-- Counterexample showing that bounding `‖∇² f(z)‖ ≤ H_∞` only on `{z : ‖z‖ < R}` does not
yield the second-order Taylor error bound even when `‖x₀‖ < R` and `‖x - x₀‖ < R` (violating
both the right- and left-endpoint bounds when `‖x‖ ≥ R`). -/
theorem counterexample_hessian_lemma_without_ball :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (R Hinf : ℝ) (x₀ x : EuclideanSpace ℝ (Fin 1)),
      0 < R ∧ 0 < Hinf ∧ ContDiff ℝ 2 f ∧
      (∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ < R → ‖fderiv ℝ (∇ f) z‖ ≤ Hinf) ∧
      ‖x₀‖ < R ∧ ‖x - x₀‖ < R ∧
      |f x - f x₀ - @inner ℝ (EuclideanSpace ℝ (Fin 1)) _ (∇ f x) (x - x₀)| >
        (Hinf / 2) * ‖x - x₀‖ ^ 2 ∧
      |f x - f x₀ - @inner ℝ (EuclideanSpace ℝ (Fin 1)) _ (∇ f x₀) (x - x₀)| >
        (Hinf / 2) * ‖x - x₀‖ ^ 2 := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ (v 0) ^ 30
  let R : ℝ := 1
  let Hinf : ℝ := 870
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (5 / 4 : ℝ)
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 1),
      ∇ f z = (30 * (z 0) ^ 29) • EuclideanSpace.single 0 (1 : ℝ) := fun z ↦ by
    have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
        ((30 * (z 0) ^ 29) • EuclideanSpace.single 0 (1 : ℝ)) = (30 * (z 0) ^ 29) • proj0 := by
      ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left, proj0]
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt, heq]
    simpa [f, proj0, smul_eq_mul, Function.comp_def] using
      (hasDerivAt_pow 30 (z 0)).comp_hasFDerivAt z proj0.hasFDerivAt
  have hhess : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ < R → ‖fderiv ℝ (∇ f) z‖ ≤ Hinf :=
    fun z hz ↦ by
      have hscalar : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ 30 * (w 0) ^ 29)
          ((870 * (z 0) ^ 28) • proj0) z := by
        have h :=
          ((hasDerivAt_pow 29 (z 0)).const_mul (30 : ℝ)).comp_hasFDerivAt z proj0.hasFDerivAt
        simpa [proj0, Function.comp_def, smul_eq_mul,
          show (30 : ℝ) * (29 * (z 0) ^ 28) = 870 * (z 0) ^ 28 by ring] using h
      let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
        ((870 * (z 0) ^ 28) • proj0).smulRight (EuclideanSpace.single 0 (1 : ℝ))
      have hfd : HasFDerivAt (∇ f) D z := by
        rw [show ∇ f = fun w ↦ (30 * (w 0) ^ 29) • EuclideanSpace.single 0 (1 : ℝ) from
          funext hgrad]
        exact hscalar.smul_const (EuclideanSpace.single 0 (1 : ℝ))
      rw [hfd.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num [Hinf]) fun v ↦ ?_
      rw [show D v = (870 * (z 0) ^ 28 * v 0) • EuclideanSpace.single 0 (1 : ℝ) by
          simp [D, proj0, mul_assoc],
        norm_smul, norm_euclideanSingle_fin1, abs_one, mul_one, Real.norm_eq_abs]
      have hz0 : |z 0| ≤ 1 := (abs_coord_le_norm z 0).trans (by dsimp [R] at hz; exact hz.le)
      have hv0 : |v 0| ≤ ‖v‖ := abs_coord_le_norm v 0
      have hz_nonneg : 0 ≤ (z 0) ^ 28 := Even.pow_nonneg (by decide) _
      have hz_pow : (z 0) ^ 28 ≤ 1 := by
        have h1 : |z 0| ^ 28 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hz0 28
        rwa [← abs_pow, abs_of_nonneg hz_nonneg] at h1
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hz_nonneg]
      dsimp [Hinf]
      nlinarith [norm_nonneg v]
  have hx₀_norm : ‖x₀‖ < R := by
    rw [norm_euclideanSingle_fin1]; norm_num [R]
  have hdiff : ‖x - x₀‖ = 3 / 4 := by
    rw [single_sub_single_fin1, norm_euclideanSingle_fin1]; norm_num
  refine ⟨f, R, Hinf, x₀, x, zero_lt_one, by norm_num, proj0.contDiff.pow 30, hhess,
    hx₀_norm, by rw [hdiff]; norm_num [R], ?_, ?_⟩
  · have hin : @inner ℝ (EuclideanSpace ℝ (Fin 1)) _ (∇ f x) (x - x₀) =
        30 * (5 / 4 : ℝ) ^ 29 * (3 / 4) := by
      rw [hgrad x, inner_smul_left]; simp [x, x₀, EuclideanSpace.inner_single_left]; norm_num
    rw [hdiff, hin]; simp only [f, x, x₀, PiLp.single_apply, Fin.isValue]; norm_num [Hinf]
  · have hin : @inner ℝ (EuclideanSpace ℝ (Fin 1)) _ (∇ f x₀) (x - x₀) =
        30 * (1 / 2 : ℝ) ^ 29 * (3 / 4) := by
      rw [hgrad x₀, inner_smul_left]; simp [x, x₀, EuclideanSpace.inner_single_left]; norm_num
    rw [hdiff, hin]; simp only [f, x, x₀, PiLp.single_apply, Fin.isValue]; norm_num [Hinf]

/-- Symmetric right-endpoint Hessian Taylor bound under open-ball membership of both `x₀` and `x`:
if `f ∈ C²(E)` satisfies `‖D²f(z)‖ ≤ H_∞` on `{z : ‖z‖ < R}` and `‖x₀‖ < R`, `‖x‖ < R`, then
`|f(x) - f(x₀) - ⟪∇f(x), x - x₀⟫| ≤ (H_∞ / 2) ‖x - x₀‖²`. -/
theorem abs_sub_sub_inner_gradient_right_le_of_hessian_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {R Hinf : ℝ} (hhess : ∀ z : E, ‖z‖ < R → ‖fderiv ℝ (∇ f) z‖ ≤ Hinf)
    {x₀ x : E} (hx₀ : ‖x₀‖ < R) (hx : ‖x‖ < R) :
    |f x - f x₀ - @inner ℝ E _ (∇ f x) (x - x₀)| ≤ (Hinf / 2) * ‖x - x₀‖ ^ 2 := by
  have heq : f x - f x₀ - @inner ℝ E _ (∇ f x) (x - x₀) =
      -(f x₀ - f x - @inner ℝ E _ (∇ f x) (x₀ - x)) := by
    rw [show x₀ - x = -(x - x₀) by abel, inner_neg_right]; ring
  rw [heq, abs_neg, norm_sub_rev]
  exact abs_sub_sub_inner_gradient_le_of_hessian_bound hf hhess hx hx₀

/-! ### 6. Discrete Square-Root Grönwall Index-Typo Counterexample -/

/-- Counterexample showing that the printed discrete square-root Grönwall inequality with
constant-index factor `u_n` (instead of `u_k`) inside the product over `k < n` is false at
`n = 1`. -/
theorem counterexample_gronwall_sqrt_typo :
    ∃ (u w g : ℕ → ℝ) (n : ℕ),
      (∀ k, 0 < u k) ∧ (∀ k, 0 < w k) ∧ (∀ k, 0 < g k) ∧
      (∀ k, g (k + 1) ≤ u k * g k + w k * Real.sqrt (g k)) ∧
      Real.sqrt (g n) >
        (∏ _k ∈ Finset.range n, Real.sqrt (u n)) * Real.sqrt (g 0) +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.range n,
            (∏ j ∈ Finset.Ico (k + 1) n, Real.sqrt (u j)) * (w k / Real.sqrt (u k)) := by
  let u : ℕ → ℝ := fun k ↦ if k = 0 then 4 else 1
  let w : ℕ → ℝ := fun _ ↦ 1
  let g : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 4
  have hs4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  refine ⟨u, w, g, 1, fun k ↦ by dsimp [u]; split_ifs <;> norm_num, fun _ ↦ zero_lt_one,
    fun k ↦ by dsimp [g]; split_ifs <;> norm_num, fun k ↦ ?_, by simp [u, w, g, hs4]; norm_num⟩
  rcases k with _ | k
  · norm_num [u, w, g]
  · simp [u, w, g, hs4]

end Papers.arxiv_2204_07261
