module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guang Lin, Christian Moya, and Zecheng Zhang, "Learning the Dynamical Response of Nonlinear
Non-Autonomous Dynamical Systems with Deep Operator Learning Neural Networks" (arXiv title:
"On Learning the Dynamical Response of Nonlinear Control Systems with Deep Operator Networks"),
arXiv:2206.06536, https://arxiv.org/abs/2206.06536. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Approximation.BarronRidge
public import Papers.arxiv_2206_06536.Basic
public import Papers.arxiv_2206_06536.Benchmarks

import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.ODE.Gronwall

/-!
# Error Bounds for the Recursive DeepONet Prediction Scheme

Formalizes the cumulative error analysis of Guang Lin, Christian Moya, and Zecheng Zhang,
*Learning the Dynamical Response of Nonlinear Non-Autonomous Dynamical Systems with Deep Operator
Learning Neural Networks* (`arXiv:2206.06536`): multi-step approximate rollouts, single-step and
global Grönwall input-discretization bounds, vector-valued universal approximation for two-layer
neural networks, cumulative DeepONet rollout bounds, total trajectory error bounds and `t e^{c t}`
horizon comparison, and joint non-vacuity on the nonlinear pendulum swing-up control system.

## Main declarations

- **Approximate rollout & constants**: `Papers.arxiv_2206_06536.approxRollout`,
  `Papers.arxiv_2206_06536.eq_approxRollout_of_integral`, `Papers.arxiv_2206_06536.barC`,
  `Papers.arxiv_2206_06536.localInputErrorTerm`,
  `Papers.arxiv_2206_06536.maxLocalInputError`, `Papers.arxiv_2206_06536.tildeC`,
  `Papers.arxiv_2206_06536.checkC`, `Papers.arxiv_2206_06536.tildeC_eq_geomCoeff`,
  `Papers.arxiv_2206_06536.checkC_eq_geomCoeff`,
  `Papers.arxiv_2206_06536.tendsto_maxLocalInputError_zero`.
- **Input-discretization Grönwall bounds**:
  `Papers.arxiv_2206_06536.norm_exactSolutionOp_sub_localFlow_le`,
  `Papers.arxiv_2206_06536.norm_exactSolutionOp_sub_approxRollout_step_le`,
  `Papers.arxiv_2206_06536.norm_exactSolutionOp_sub_approxRollout_le_geomCoeff`,
  `Papers.arxiv_2206_06536.norm_exactSolutionOp_sub_approxRollout_le`.
- **Universal approximation**: `Papers.arxiv_2206_06536.exists_twoLayerNet_norm_sub_lt`,
  `Papers.arxiv_2206_06536.exists_twoLayerNet_tanh_norm_sub_lt`,
  `Papers.arxiv_2206_06536.exists_twoLayerNet_relu_norm_sub_lt`,
  `Papers.arxiv_2206_06536.exists_twoLayerNet_localSolutionOp_lt`,
  `Papers.arxiv_2206_06536.exists_twoLayerNet_tanh_localSolutionOp_lt`,
  `Papers.arxiv_2206_06536.exists_twoLayerNet_relu_localSolutionOp_lt`.
- **Network-approximation rollout bounds**:
  `Papers.arxiv_2206_06536.norm_deeponetRollout_sub_le_geomCoeff`,
  `Papers.arxiv_2206_06536.norm_deeponetRollout_sub_le`,
  `Papers.arxiv_2206_06536.norm_deeponetRollout_sub_approxRollout_le`,
  `Papers.arxiv_2206_06536.norm_deeponetRollout_sub_approxRollout_of_lipschitzControl`.
- **Total DeepONet error & tightness**:
  `Papers.arxiv_2206_06536.norm_exactSolutionOp_sub_deeponetRollout_le`,
  `Papers.arxiv_2206_06536.norm_exactSolutionOp_sub_deeponetRollout_le_geomCoeff`,
  `Papers.arxiv_2206_06536.norm_exactSolutionOp_sub_deeponetRollout_ode_le`,
  `Papers.arxiv_2206_06536.exists_twoLayerNet_uniformRollout_error_le`,
  `Papers.arxiv_2206_06536.tildeC_mul_localInputErrorTerm_lt_horizon_mul_exp`,
  `Papers.arxiv_2206_06536.tildeC_mul_localInputErrorTerm_le_const_mul_exp`.
- **Pendulum non-vacuity**: `Papers.arxiv_2206_06536.constSensorRecon`,
  `Papers.arxiv_2206_06536.isLipschitzControlField_pendulumField`,
  `Papers.arxiv_2206_06536.pendulum_deeponet_nonvacuity`.

## Source correspondence

From `main.tex` (`arXiv:2206.06536`, ):
- , , : `approxRollout`,
  `eq_approxRollout_of_integral`, `barC`, `localInputErrorTerm`, `maxLocalInputError`, `tildeC`,
  `norm_exactSolutionOp_sub_approxRollout_step_le`, `norm_exactSolutionOp_sub_approxRollout_le`,
  `tendsto_maxLocalInputError_zero`.
- , :
  `exists_twoLayerNet_norm_sub_lt`, `exists_twoLayerNet_tanh_norm_sub_lt`,
  `exists_twoLayerNet_relu_norm_sub_lt`, `exists_twoLayerNet_localSolutionOp_lt`,
  `exists_twoLayerNet_tanh_localSolutionOp_lt`, `exists_twoLayerNet_relu_localSolutionOp_lt`.
-  and cumulative total error theorem: `checkC`,
  `norm_deeponetRollout_sub_approxRollout_le`, `norm_exactSolutionOp_sub_deeponetRollout_le`,
  `norm_exactSolutionOp_sub_deeponetRollout_ode_le`, `exists_twoLayerNet_uniformRollout_error_le`,
  `tildeC_mul_localInputErrorTerm_lt_horizon_mul_exp`,
  `tildeC_mul_localInputErrorTerm_le_const_mul_exp`, `pendulum_deeponet_nonvacuity`.

## Formalization Notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BigOperators ContDiff InnerProductSpace NNReal

namespace Papers.arxiv_2206_06536

open ODE NeuralNetwork

/-! ### 1. Multi-Step Approximate Rollout and Error Constants -/

section ApproxRolloutAndConstants
/-- Multi-step approximate state sequence `x̃` on a time partition `P`, generated by recursively
applying `localSolutionOp f recon` with local sensor vectors `u_vec`. -/
@[expose] noncomputable def approxRollout {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M n_s : ℕ} (f : E → U → E) (recon : (Fin n_s → ℝ) → ℝ → U)
    (P : TimePartition M) (u_vec : Fin M → Fin n_s → ℝ) (x₀ : E) : Fin (M + 1) → E :=
  deeponetRollout (localSolutionOp f recon) P u_vec x₀
lemma approxRollout_def {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M n_s : ℕ} (f : E → U → E) (recon : (Fin n_s → ℝ) → ℝ → U)
    (P : TimePartition M) (u_vec : Fin M → Fin n_s → ℝ) (x₀ : E) :
    approxRollout f recon P u_vec x₀ = deeponetRollout (localSolutionOp f recon) P u_vec x₀ := rfl
@[simp, grind =] theorem approxRollout_zero {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M n_s : ℕ} (f : E → U → E) (recon : (Fin n_s → ℝ) → ℝ → U)
    (P : TimePartition M) (u_vec : Fin M → Fin n_s → ℝ) (x₀ : E) :
    approxRollout f recon P u_vec x₀ 0 = x₀ := rfl
@[simp, grind =] theorem approxRollout_succ {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M n_s : ℕ} (f : E → U → E) (recon : (Fin n_s → ℝ) → ℝ → U)
    (P : TimePartition M) (u_vec : Fin M → Fin n_s → ℝ) (x₀ : E) (k : Fin M) :
    approxRollout f recon P u_vec x₀ k.succ =
      localSolutionOp f recon (approxRollout f recon P u_vec x₀ k.castSucc)
        (u_vec k) (P.stepSize k) := by simp [approxRollout]
/-- Any continuous piecewise trajectory `x_tilde` starting at `x_tilde P.leftEnd = x₀` and
satisfying the local approximate integral equation on every subinterval `[t_k, t_{k+1}]` agrees
at all partition nodes `P.nodes i` with `approxRollout f recon P u_vec x₀ i`. -/
theorem eq_approxRollout_of_integral {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup U] {M n_s : ℕ} {f : E → U → E} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) {recon : (Fin n_s → ℝ) → ℝ → U}
    (hrecon : ∀ v, Continuous (recon v))
    (P : TimePartition M) (u_vec : Fin M → Fin n_s → ℝ) {x₀ : E} {x_tilde : ℝ → E}
    (hx_init : x_tilde P.leftEnd = x₀)
    (hx_cont : ∀ k : Fin M, ContinuousOn x_tilde (Icc (P.nodes k.castSucc) (P.nodes k.succ)))
    (hx_int : ∀ k : Fin M, ∀ t ∈ Icc (P.nodes k.castSucc) (P.nodes k.succ),
      x_tilde t = x_tilde (P.nodes k.castSucc) +
        ∫ s in P.nodes k.castSucc..t, f (x_tilde s) (recon (u_vec k) (s - P.nodes k.castSucc)))
    (i : Fin (M + 1)) : x_tilde (P.nodes i) = approxRollout f recon P u_vec x₀ i := by
  refine Fin.induction (by simpa [TimePartition.leftEnd_def] using hx_init) (fun k ih ↦ ?_) i
  rw [lemma_functional_form hf hrecon P u_vec x_tilde hx_cont hx_int k, ih, approxRollout_succ]
/-- Single-step exponential amplification factor `C̄ = exp (C₁ * h)`. -/
@[expose] noncomputable def barC (C₁ h : ℝ) : ℝ := Real.exp (C₁ * h)
lemma barC_def (C₁ h : ℝ) : barC C₁ h = Real.exp (C₁ * h) := rfl
/-- Local subinterval input-approximation error term
`ē_k(u_m) = C₁ * h_k * κ_k * exp (C₁ * h_k)`. -/
@[expose] noncomputable def localInputErrorTerm (C₁ h_k κ_k : ℝ) : ℝ :=
  C₁ * h_k * κ_k * Real.exp (C₁ * h_k)
lemma localInputErrorTerm_def (C₁ h_k κ_k : ℝ) :
    localInputErrorTerm C₁ h_k κ_k = C₁ * h_k * κ_k * Real.exp (C₁ * h_k) := rfl
/-- Worst-case local input-approximation error `ē(u_m) = max_{k : Fin M} ē_k(u_m)` across the
partition `P` (totalized to `0` when `M = 0`). -/
@[expose] noncomputable def maxLocalInputError {M : ℕ} (C₁ : ℝ) (P : TimePartition M)
    (κ : Fin M → ℝ) : ℝ :=
  if hM : 0 < M then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
      (fun k ↦ localInputErrorTerm C₁ (P.stepSize k) (κ k)) else 0
lemma maxLocalInputError_def {M : ℕ} (C₁ : ℝ) (P : TimePartition M) (κ : Fin M → ℝ) :
    maxLocalInputError C₁ P κ = if hM : 0 < M then
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
        (fun k ↦ localInputErrorTerm C₁ (P.stepSize k) (κ k)) else 0 := rfl
/-- Cumulative input-error geometric factor `C̃ = (1 - C̄ ^ n) / (1 - C̄)`. -/
@[expose] noncomputable def tildeC (C₁ h : ℝ) (n : ℕ) : ℝ :=
  (1 - (barC C₁ h) ^ n) / (1 - barC C₁ h)
lemma tildeC_def (C₁ h : ℝ) (n : ℕ) :
    tildeC C₁ h n = (1 - (barC C₁ h) ^ n) / (1 - barC C₁ h) := rfl
/-- Cumulative network-error geometric factor `Č = (1 - C₂ ^ n) / (1 - C₂)`. -/
@[expose] noncomputable def checkC (C₂ : ℝ) (n : ℕ) : ℝ := (1 - C₂ ^ n) / (1 - C₂)
lemma checkC_def (C₂ : ℝ) (n : ℕ) : checkC C₂ n = (1 - C₂ ^ n) / (1 - C₂) := rfl
@[simp, grind =] theorem tildeC_zero (C₁ h : ℝ) : tildeC C₁ h 0 = 0 := by simp [tildeC_def]
@[simp, grind =] theorem checkC_zero (C₂ : ℝ) : checkC C₂ 0 = 0 := by simp [checkC_def]
/-- Positivity of `barC C₁ h` for all `C₁, h : ℝ`. -/
theorem barC_pos (C₁ h : ℝ) : 0 < barC C₁ h := Real.exp_pos _
/-- Lower bound `1 ≤ barC C₁ h` whenever `0 ≤ C₁` and `0 ≤ h`. -/
theorem one_le_barC {C₁ h : ℝ} (hC₁ : 0 ≤ C₁) (hh : 0 ≤ h) : 1 ≤ barC C₁ h :=
  Real.one_le_exp (mul_nonneg hC₁ hh)
/-- Strict inequality `1 < barC C₁ h` whenever `0 < C₁` and `0 < h`. -/
theorem one_lt_barC {C₁ h : ℝ} (hC₁ : 0 < C₁) (hh : 0 < h) : 1 < barC C₁ h :=
  Real.one_lt_exp_iff.mpr (mul_pos hC₁ hh)
/-- On any nonempty partition (`0 < M`) with `0 < C₁`, `1 < barC C₁ P.maxStep`. -/
theorem one_lt_barC_maxStep {M : ℕ} {C₁ : ℝ} (hC₁ : 0 < C₁) (P : TimePartition M) (hM : 0 < M) :
    1 < barC C₁ P.maxStep := one_lt_barC hC₁ (P.maxStep_pos hM)
/-- Equivalence `tildeC C₁ h n = geomCoeff (barC C₁ h) n` whenever `0 < C₁` and `0 < h`. -/
theorem tildeC_eq_geomCoeff {C₁ h : ℝ} (hC₁ : 0 < C₁) (hh : 0 < h) (n : ℕ) :
    tildeC C₁ h n = geomCoeff (barC C₁ h) n :=
  (geomCoeff_eq_one_sub_div (one_lt_barC hC₁ hh).ne' n).symm
/-- On a nonempty partition (`0 < M`) with `0 < C₁`, `tildeC C₁ P.maxStep n` equals
`geomCoeff (barC C₁ P.maxStep) n`. -/
theorem tildeC_maxStep_eq_geomCoeff {M : ℕ} {C₁ : ℝ} (hC₁ : 0 < C₁) (P : TimePartition M)
    (hM : 0 < M) (n : ℕ) : tildeC C₁ P.maxStep n = geomCoeff (barC C₁ P.maxStep) n :=
  tildeC_eq_geomCoeff hC₁ (P.maxStep_pos hM) n
/-- Equivalence `checkC C₂ n = geomCoeff C₂ n` whenever `C₂ ≠ 1`. -/
theorem checkC_eq_geomCoeff {C₂ : ℝ} (hC₂ : C₂ ≠ 1) (n : ℕ) : checkC C₂ n = geomCoeff C₂ n :=
  (geomCoeff_eq_one_sub_div hC₂ n).symm
/-- Nonnegativity of `tildeC C₁ h n` for all `C₁, h : ℝ` and `n : ℕ`. -/
theorem tildeC_nonneg (C₁ h : ℝ) (n : ℕ) : 0 ≤ tildeC C₁ h n := by
  by_cases hbar : barC C₁ h = 1
  · simp [tildeC_def, hbar]
  · rw [tildeC_def, ← geomCoeff_eq_one_sub_div hbar]; exact geomCoeff_nonneg (barC_pos C₁ h).le n
/-- Nonnegativity of `checkC C₂ n` whenever `0 ≤ C₂`. -/
theorem checkC_nonneg {C₂ : ℝ} (hC₂ : 0 ≤ C₂) (n : ℕ) : 0 ≤ checkC C₂ n := by
  by_cases h1 : C₂ = 1
  · simp [checkC_def, h1]
  · rw [checkC_eq_geomCoeff h1]; exact geomCoeff_nonneg hC₂ n
/-- Nonnegativity of `localInputErrorTerm C₁ h_k κ_k` for nonnegative arguments. -/
theorem localInputErrorTerm_nonneg {C₁ h_k κ_k : ℝ} (hC₁ : 0 ≤ C₁) (hh : 0 ≤ h_k)
    (hκ : 0 ≤ κ_k) : 0 ≤ localInputErrorTerm C₁ h_k κ_k := by
  rw [localInputErrorTerm_def]; positivity
/-- Every subinterval input-error term is bounded above by `maxLocalInputError C₁ P κ`. -/
theorem localInputErrorTerm_le_maxLocalInputError {M : ℕ} (C₁ : ℝ) (P : TimePartition M)
    (κ : Fin M → ℝ) (k : Fin M) :
    localInputErrorTerm C₁ (P.stepSize k) (κ k) ≤ maxLocalInputError C₁ P κ := by
  rw [maxLocalInputError_def, dite_eq_left (Fin.pos k)]
  exact Finset.le_sup' (fun j ↦ localInputErrorTerm C₁ (P.stepSize j) (κ j)) (Finset.mem_univ k)
/-- Nonnegativity of `maxLocalInputError C₁ P κ` when `0 ≤ C₁` and `0 ≤ κ k` for all `k`. -/
theorem maxLocalInputError_nonneg {M : ℕ} {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (P : TimePartition M)
    {κ : Fin M → ℝ} (hκ : ∀ k : Fin M, 0 ≤ κ k) : 0 ≤ maxLocalInputError C₁ P κ := by
  by_cases hM : 0 < M
  · exact (localInputErrorTerm_nonneg hC₁ (P.stepSize_nonneg ⟨0, hM⟩) (hκ ⟨0, hM⟩)).trans
      (localInputErrorTerm_le_maxLocalInputError C₁ P κ ⟨0, hM⟩)
  · rw [maxLocalInputError_def, dite_eq_right hM]
/-- Sensor-refinement convergence: if each local input error `κ m k ≥ 0` tends to `0` along a
filter `l` (for instance `atTop` as the number of sensors `m → ∞`), then
`maxLocalInputError C₁ P (κ m)` tends to `0` along `l`. -/
theorem tendsto_maxLocalInputError_zero {ι : Type*} {l : Filter ι} {M : ℕ} {C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (P : TimePartition M) {κ : ι → Fin M → ℝ}
    (hκ_nn : ∀ m k, 0 ≤ κ m k) (hκ_lim : ∀ k : Fin M, Tendsto (fun m ↦ κ m k) l (𝓝 0)) :
    Tendsto (fun m ↦ maxLocalInputError C₁ P (κ m)) l (𝓝 0) := by
  by_cases hM : 0 < M
  · refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun m ↦
      ha.trans_le (maxLocalInputError_nonneg hC₁ P (hκ_nn m)), fun b hb ↦ ?_⟩
    have hk : ∀ k : Fin M, ∀ᶠ m in l,
        localInputErrorTerm C₁ (P.stepSize k) (κ m k) < b := fun k ↦ by
      have hlin : Tendsto (fun m ↦ C₁ * P.stepSize k * Real.exp (C₁ * P.stepSize k) * κ m k)
          l (𝓝 (C₁ * P.stepSize k * Real.exp (C₁ * P.stepSize k) * 0)) := (hκ_lim k).const_mul _
      rw [mul_zero] at hlin
      simpa [localInputErrorTerm_def, mul_right_comm] using (tendsto_order.mp hlin).2 b hb
    filter_upwards [eventually_all.mpr hk] with m hm
    rw [maxLocalInputError_def, dite_eq_left hM, Finset.sup'_lt_iff]
    exact fun k _ ↦ hm k
  · simp only [maxLocalInputError_def, hM, ↓reduceDIte]; exact tendsto_const_nhds
end ApproxRolloutAndConstants

/-! ### 2. Error Between Exact and Approximate Trajectories -/

section DiscretizationError
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {U : Type*} [NormedAddCommGroup U]
/-- Subinterval Grönwall estimate between `exactSolutionOp` and `localFlow` on `[0, h_k]`: for
every `τ ∈ [0, P.stepSize k]`, `‖x(t_k + τ) - localFlow f recon y_k (u_vec k) h_k τ‖` is at most
`(‖x(t_k) - y_k‖ + C₁ * h_k * κ_k) * exp (C₁ * τ)`. -/
theorem norm_exactSolutionOp_sub_localFlow_le {M n_s : ℕ} {f : E → U → E} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) (P : TimePartition M) (x₀ : E)
    {u : ℝ → U} (hu : ContinuousOn u (Icc P.leftEnd P.rightEnd))
    {recon : (Fin n_s → ℝ) → ℝ → U} {u_vec : Fin M → Fin n_s → ℝ}
    {k : Fin M} (hrecon : ContinuousOn (recon (u_vec k)) (Icc 0 (P.stepSize k)))
    (y_k : E) {κ_k : ℝ}
    (hκ : ∀ s ∈ Icc (P.nodes k.castSucc) (P.nodes k.succ),
      ‖u s - recon (u_vec k) (s - P.nodes k.castSucc)‖ ≤ κ_k)
    {τ : ℝ} (hτ : τ ∈ Icc 0 (P.stepSize k)) :
    ‖exactSolutionOp f P.leftEnd P.rightEnd x₀ u (P.nodes k.castSucc + τ) -
        localFlow f recon y_k (u_vec k) (P.stepSize k) τ‖ ≤
      (‖exactSolutionOp f P.leftEnd P.rightEnd x₀ u (P.nodes k.castSucc) - y_k‖ +
        C₁ * P.stepSize k * κ_k) * Real.exp (C₁ * τ) := by
  set t_k := P.nodes k.castSucc; set h_k := P.stepSize k
  have hh_nn : 0 ≤ h_k := P.stepSize_nonneg k
  have hIcc_eq : Icc (min 0 h_k) (max 0 h_k) = Icc 0 h_k := by
    rw [min_eq_left hh_nn, max_eq_right hh_nn]
  have ht_succ : t_k + h_k = P.nodes k.succ := (P.node_succ_eq_add_stepSize k).symm
  have hshift_sub : ∀ r ∈ Icc 0 h_k, t_k + r ∈ Icc t_k (P.nodes k.succ) := fun r hr ↦
    ⟨by linarith [hr.1], by linarith [hr.2, ht_succ]⟩
  have hshift_all : ∀ r ∈ Icc 0 h_k, t_k + r ∈ Icc P.leftEnd P.rightEnd := fun r hr ↦
    P.subinterval_subset k (hshift_sub r hr)
  have hκ_nn : 0 ≤ κ_k :=
    (norm_nonneg _).trans (hκ t_k ⟨le_rfl, (P.strictMono k.castSucc_lt_succ).le⟩)
  set x := exactSolutionOp f P.leftEnd P.rightEnd x₀ u
  set γ := localFlow f recon y_k (u_vec k) h_k
  let φ : ℝ → ℝ := fun r ↦ ‖x (t_k + r) - γ r‖
  have hx_cont : ContinuousOn (fun r ↦ x (t_k + r)) (Icc 0 h_k) :=
    (continuousOn_exactSolutionOp P.leftEnd_le_rightEnd hf hu x₀).comp
      (continuous_const.add continuous_id).continuousOn hshift_all
  have hγ_cont : ContinuousOn γ (Icc 0 h_k) :=
    hIcc_eq ▸ continuousOn_localFlow hf (hIcc_eq.symm ▸ hrecon) y_k
  have hφ_cont : ContinuousOn φ (Icc 0 h_k) := (hx_cont.sub hγ_cont).norm
  have hu_shift_cont : ContinuousOn (fun r ↦ u (t_k + r)) (Icc 0 h_k) :=
    hu.comp (continuous_const.add continuous_id).continuousOn hshift_all
  have hfx_cont : ContinuousOn (fun r ↦ f (x (t_k + r)) (u (t_k + r))) (Icc 0 h_k) :=
    (hf.continuousOn_comp hu_shift_cont).comp
      (continuousOn_id.prodMk hx_cont) fun r hr ↦ ⟨hr, mem_univ _⟩
  have hfγ_cont : ContinuousOn (fun r ↦ f (γ r) (recon (u_vec k) r)) (Icc 0 h_k) :=
    (hf.continuousOn_comp hrecon).comp
      (continuousOn_id.prodMk hγ_cont) fun r hr ↦ ⟨hr, mem_univ _⟩
  have hbound : ∀ r ∈ Icc 0 h_k,
      φ r ≤ (‖x t_k - y_k‖ + C₁ * h_k * κ_k) + C₁ * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr
    have hsub_Icc : uIcc 0 r ⊆ Icc 0 h_k := by
      rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2
    have hx_eq : x (t_k + r) = x t_k + ∫ s in (0 : ℝ)..r, f (x (t_k + s)) (u (t_k + s)) := by
      have hstep := exactSolutionOp_step_integral P.leftEnd_le_rightEnd hf hu x₀
        (P.node_mem_Icc k.castSucc) (hshift_all r hr)
      have hchg := intervalIntegral.integral_comp_add_left
        (f := fun s ↦ f (x s) (u s)) t_k (a := 0) (b := r)
      simp only [add_zero] at hchg; exact hstep.trans (congrArg (x t_k + ·) hchg.symm)
    have hγ_eq : γ r = y_k + ∫ s in (0 : ℝ)..r, f (γ s) (recon (u_vec k) s) :=
      localFlow_eq_integral hf (hIcc_eq.symm ▸ hrecon) y_k (hIcc_eq.symm ▸ hr)
    have hint1 : IntervalIntegrable (fun s ↦ f (x (t_k + s)) (u (t_k + s))) volume 0 r :=
      (hfx_cont.mono hsub_Icc).intervalIntegrable
    have hint2 : IntervalIntegrable (fun s ↦ f (γ s) (recon (u_vec k) s)) volume 0 r :=
      (hfγ_cont.mono hsub_Icc).intervalIntegrable
    have hφ_int : IntervalIntegrable φ volume 0 r := (hφ_cont.mono hsub_Icc).intervalIntegrable
    have hdiff : x (t_k + r) - γ r = (x t_k - y_k) +
        ∫ s in (0 : ℝ)..r, (f (x (t_k + s)) (u (t_k + s)) - f (γ s) (recon (u_vec k) s)) := by
      rw [hx_eq, hγ_eq, add_sub_add_comm, ← intervalIntegral.integral_sub hint1 hint2]
    have hpt : ∀ s ∈ Ioc 0 r,
        ‖f (x (t_k + s)) (u (t_k + s)) - f (γ s) (recon (u_vec k) s)‖ ≤
          C₁ * κ_k + C₁ * φ s := fun s hs ↦ by
      have hu_bd : ‖u (t_k + s) - recon (u_vec k) s‖ ≤ κ_k := by
        simpa [add_sub_cancel_left] using hκ (t_k + s) (hshift_sub s ⟨hs.1.le, hs.2.trans hr.2⟩)
      calc ‖f (x (t_k + s)) (u (t_k + s)) - f (γ s) (recon (u_vec k) s)‖
          ≤ C₁ * (φ s + ‖u (t_k + s) - recon (u_vec k) s‖) := hf.norm_sub_le _ _ _ _
        _ ≤ C₁ * (φ s + κ_k) := mul_le_mul_of_nonneg_left (by gcongr) hf.pos.le
        _ = C₁ * κ_k + C₁ * φ s := by ring
    have hint_norm : ‖∫ s in (0 : ℝ)..r,
        (f (x (t_k + s)) (u (t_k + s)) - f (γ s) (recon (u_vec k) s))‖ ≤
        C₁ * κ_k * r + C₁ * ∫ s in (0 : ℝ)..r, φ s := by
      calc ‖∫ s in (0 : ℝ)..r, (f (x (t_k + s)) (u (t_k + s)) - f (γ s) (recon (u_vec k) s))‖
          ≤ ∫ s in (0 : ℝ)..r, (C₁ * κ_k + C₁ * φ s) :=
            intervalIntegral.norm_integral_le_of_norm_le hr.1 (Eventually.of_forall hpt)
              (intervalIntegrable_const.add (hφ_int.const_mul C₁))
        _ = C₁ * κ_k * r + C₁ * ∫ s in (0 : ℝ)..r, φ s := by
            rw [intervalIntegral.integral_add intervalIntegrable_const (hφ_int.const_mul C₁),
              intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
              sub_zero, smul_eq_mul, mul_comm r (C₁ * κ_k)]
    have hκr : C₁ * κ_k * r ≤ C₁ * h_k * κ_k := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2 hf.pos.le) hκ_nn
    calc φ r ≤ ‖x t_k - y_k‖ +
          ‖∫ s in (0 : ℝ)..r, (f (x (t_k + s)) (u (t_k + s)) - f (γ s) (recon (u_vec k) s))‖ := by
            dsimp only [φ]; rw [hdiff]; exact norm_add_le _ _
      _ ≤ ‖x t_k - y_k‖ + (C₁ * κ_k * r + C₁ * ∫ s in (0 : ℝ)..r, φ s) := by gcongr
      _ ≤ (‖x t_k - y_k‖ + C₁ * h_k * κ_k) + C₁ * ∫ s in (0 : ℝ)..r, φ s := by linarith
  simpa [φ, sub_zero] using TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hf.pos.le hbound τ hτ
/-- Single-step Grönwall error estimate between `exactSolutionOp` and `approxRollout`: on
subinterval `k`,
`‖x(t_{k+1}) - x̃_{k+1}‖ ≤ ‖x(t_k) - x̃_k‖ * exp (C₁ * h_k) + localInputErrorTerm C₁ h_k κ_k`. -/
theorem norm_exactSolutionOp_sub_approxRollout_step_le {M n_s : ℕ} {f : E → U → E} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) (P : TimePartition M) (x₀ : E)
    {u : ℝ → U} (hu : ContinuousOn u (Icc P.leftEnd P.rightEnd))
    {recon : (Fin n_s → ℝ) → ℝ → U} {u_vec : Fin M → Fin n_s → ℝ}
    {k : Fin M} (hrecon : ContinuousOn (recon (u_vec k)) (Icc 0 (P.stepSize k))) {κ_k : ℝ}
    (hκ : ∀ s ∈ Icc (P.nodes k.castSucc) (P.nodes k.succ),
      ‖u s - recon (u_vec k) (s - P.nodes k.castSucc)‖ ≤ κ_k) :
    ‖exactSolutionOp f P.leftEnd P.rightEnd x₀ u (P.nodes k.succ) -
        approxRollout f recon P u_vec x₀ k.succ‖ ≤
      ‖exactSolutionOp f P.leftEnd P.rightEnd x₀ u (P.nodes k.castSucc) -
        approxRollout f recon P u_vec x₀ k.castSucc‖ * Real.exp (C₁ * P.stepSize k) +
        localInputErrorTerm C₁ (P.stepSize k) κ_k := by
  have h := norm_exactSolutionOp_sub_localFlow_le hf P x₀ hu hrecon
    (approxRollout f recon P u_vec x₀ k.castSucc) hκ ⟨P.stepSize_nonneg k, le_rfl⟩
  rw [← P.node_succ_eq_add_stepSize k, ← localSolutionOp_def, ← approxRollout_succ] at h
  exact h.trans_eq (by rw [localInputErrorTerm_def]; ring)
/-- Global nodewise input-discretization error bound between `exactSolutionOp` and `approxRollout`
on any time partition `P`, expressed via `geomCoeff (barC C₁ P.maxStep) i.val`. -/
theorem norm_exactSolutionOp_sub_approxRollout_le_geomCoeff {M n_s : ℕ} {f : E → U → E} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) (P : TimePartition M) (x₀ : E)
    {u : ℝ → U} (hu : ContinuousOn u (Icc P.leftEnd P.rightEnd))
    {recon : (Fin n_s → ℝ) → ℝ → U} {u_vec : Fin M → Fin n_s → ℝ}
    (hrecon : ∀ k : Fin M, ContinuousOn (recon (u_vec k)) (Icc 0 (P.stepSize k))) {κ : Fin M → ℝ}
    (hκ : ∀ k : Fin M, ∀ s ∈ Icc (P.nodes k.castSucc) (P.nodes k.succ),
      ‖u s - recon (u_vec k) (s - P.nodes k.castSucc)‖ ≤ κ k) (i : Fin (M + 1)) :
    ‖exactSolutionOp f P.leftEnd P.rightEnd x₀ u (P.nodes i) -
        approxRollout f recon P u_vec x₀ i‖ ≤
      geomCoeff (barC C₁ P.maxStep) i.val * maxLocalInputError C₁ P κ := by
  let e : Fin (M + 1) → ℝ := fun j ↦
    ‖exactSolutionOp f P.leftEnd P.rightEnd x₀ u (P.nodes j) - approxRollout f recon P u_vec x₀ j‖
  have he0 : e 0 = 0 := by
    dsimp only [e]
    rw [← TimePartition.leftEnd_def, exactSolutionOp_init _ P.leftEnd_le_rightEnd,
      approxRollout_zero, sub_self, norm_zero]
  refine linear_recurrence_le he0 (barC_pos C₁ P.maxStep).le (fun k ↦ ?_) i
  have hstep := norm_exactSolutionOp_sub_approxRollout_step_le hf P x₀ hu (hrecon k) (hκ k)
  have hexp : Real.exp (C₁ * P.stepSize k) ≤ barC C₁ P.maxStep :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (P.stepSize_le_maxStep k) hf.pos.le)
  calc e k.succ
      ≤ e k.castSucc * Real.exp (C₁ * P.stepSize k) +
          localInputErrorTerm C₁ (P.stepSize k) (κ k) := hstep
    _ ≤ e k.castSucc * barC C₁ P.maxStep + maxLocalInputError C₁ P κ :=
        add_le_add (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
          (localInputErrorTerm_le_maxLocalInputError C₁ P κ k)
    _ = barC C₁ P.maxStep * e k.castSucc + maxLocalInputError C₁ P κ := by ring
/-- Cumulative input-discretization error bound for every node `t_i` of `P`:
`‖x(t_i) - x̃_i‖ ≤ tildeC C₁ P.maxStep i.val * maxLocalInputError C₁ P κ`. -/
theorem norm_exactSolutionOp_sub_approxRollout_le {M n_s : ℕ} {f : E → U → E} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) (P : TimePartition M) (x₀ : E)
    {u : ℝ → U} (hu : ContinuousOn u (Icc P.leftEnd P.rightEnd))
    {recon : (Fin n_s → ℝ) → ℝ → U} {u_vec : Fin M → Fin n_s → ℝ}
    (hrecon : ∀ k : Fin M, ContinuousOn (recon (u_vec k)) (Icc 0 (P.stepSize k))) {κ : Fin M → ℝ}
    (hκ : ∀ k : Fin M, ∀ s ∈ Icc (P.nodes k.castSucc) (P.nodes k.succ),
      ‖u s - recon (u_vec k) (s - P.nodes k.castSucc)‖ ≤ κ k) (i : Fin (M + 1)) :
    ‖exactSolutionOp f P.leftEnd P.rightEnd x₀ u (P.nodes i) -
        approxRollout f recon P u_vec x₀ i‖ ≤
      tildeC C₁ P.maxStep i.val * maxLocalInputError C₁ P κ := by
  by_cases hM : 0 < M
  · rw [tildeC_maxStep_eq_geomCoeff hf.pos P hM]
    exact norm_exactSolutionOp_sub_approxRollout_le_geomCoeff hf P x₀ hu hrecon hκ i
  · have hM0 := Nat.eq_zero_of_not_pos hM; subst hM0
    have hi := Fin.eq_zero i; subst hi
    simp [← TimePartition.leftEnd_def, exactSolutionOp_init _ P.leftEnd_le_rightEnd]
end DiscretizationError

/-! ### 3. Vector-Valued Universal Approximation for Two-Layer Networks -/

section UniversalApproximation
private def packStateInput {d n_s : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × (Fin n_s → ℝ)) : EuclideanSpace ℝ (Fin (d + n_s)) :=
  WithLp.toLp 2 (concatStateInput p.1 p.2)
private def unpackStateInput {d n_s : ℕ} (z : EuclideanSpace ℝ (Fin (d + n_s))) :
    EuclideanSpace ℝ (Fin d) × (Fin n_s → ℝ) :=
  (WithLp.toLp 2 (fun i : Fin d ↦ z.ofLp (Fin.castAdd n_s i)),
    fun i : Fin n_s ↦ z.ofLp (Fin.natAdd d i))
private lemma continuous_packStateInput {d n_s : ℕ} :
    Continuous (packStateInput (d := d) (n_s := n_s)) :=
  (PiLp.continuous_toLp 2 _).comp continuous_concatStateInput
private lemma continuous_unpackStateInput {d n_s : ℕ} :
    Continuous (unpackStateInput (d := d) (n_s := n_s)) :=
  Continuous.prodMk
    ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ ↦ (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)))
    (continuous_pi fun _ ↦ (continuous_apply _).comp (PiLp.continuous_ofLp 2 _))
private lemma unpack_packStateInput {d n_s : ℕ}
    (p : EuclideanSpace ℝ (Fin d) × (Fin n_s → ℝ)) :
    unpackStateInput (packStateInput p) = p := by
  rcases p with ⟨y, u⟩; ext i <;> simp [unpackStateInput, packStateInput, concatStateInput_def]
private lemma inner_eq_sum_concatStateInput {d n_s : ℕ}
    (w : EuclideanSpace ℝ (Fin (d + n_s))) (y : EuclideanSpace ℝ (Fin d)) (u : Fin n_s → ℝ) :
    ⟪w, packStateInput (y, u)⟫_ℝ = ∑ l : Fin (d + n_s), w.ofLp l * concatStateInput y u l := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [packStateInput, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private def ofCoordNetworks {d n_s N : ℕ} (c : Fin d → Fin N → ℝ)
    (w : Fin d → Fin N → EuclideanSpace ℝ (Fin (d + n_s)))
    (b : Fin d → Fin N → ℝ) (bias : Fin d → ℝ) : TwoLayerNet d n_s (d * N) where
  W₁ r l := (w (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2).ofLp l
  b₁ r := b (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
  W₂ j r := if (finProdFinEquiv.symm r).1 = j then c j (finProdFinEquiv.symm r).2 else 0
  b₂ := bias
private lemma ofCoordNetworks_eval_ofLp {d n_s N : ℕ} (σ : ℝ → ℝ)
    (c : Fin d → Fin N → ℝ) (w : Fin d → Fin N → EuclideanSpace ℝ (Fin (d + n_s)))
    (b : Fin d → Fin N → ℝ) (bias : Fin d → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (u : Fin n_s → ℝ) (j : Fin d) :
    ((ofCoordNetworks c w b bias).eval σ y u).ofLp j =
      bias j + ∑ i : Fin N, c j i * σ (⟪w j i, packStateInput (y, u)⟫_ℝ + b j i) := by
  rw [TwoLayerNet.eval_def]
  change (∑ r : Fin (d * N), (ofCoordNetworks c w b bias).W₂ j r *
      σ ((∑ l : Fin (d + n_s),
        (ofCoordNetworks c w b bias).W₁ r l * concatStateInput y u l) +
        (ofCoordNetworks c w b bias).b₁ r)) + bias j = _
  rw [add_comm _ (bias j)]; congr 1; rw [← finProdFinEquiv.sum_comp]
  simp only [ofCoordNetworks, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]; simp_rw [← inner_eq_sum_concatStateInput]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hj']
  · intro hj; exact absurd (Finset.mem_univ j) hj
private lemma norm_lt_of_coord_abs_lt {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hε : 0 < ε) (hv : ∀ j : Fin d, |v.ofLp j| < ε / (Real.sqrt d + 1)) : ‖v‖ < ε := by
  set δ : ℝ := ε / (Real.sqrt d + 1)
  have hden : 0 < Real.sqrt d + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hsq : ‖v‖ ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : Fin d, ‖v.ofLp j‖ ^ 2
        ≤ ∑ _j : Fin d, δ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv j).le 2
      _ = (d : ℝ) * δ ^ 2 := by simp
  have hnorm : ‖v‖ ≤ Real.sqrt d * δ := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg v), Real.sqrt_mul (Nat.cast_nonneg d),
      Real.sqrt_sq hδ.le] at h1
  calc ‖v‖ ≤ Real.sqrt d * δ := hnorm
    _ < (Real.sqrt d + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
    _ = ε := mul_div_cancel₀ ε hden.ne'
private lemma exists_twoLayerNet_of_scalar_ridge {d n_s : ℕ} (σ : ℝ → ℝ)
    (hscalar : ∀ {K : Set (EuclideanSpace ℝ (Fin (d + n_s)))} (_ : IsCompact K)
      {f : EuclideanSpace ℝ (Fin (d + n_s)) → ℝ} (_ : ContinuousOn f K) {δ : ℝ} (_ : 0 < δ),
      ∃ (N : ℕ) (c : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin (d + n_s)))
        (b : Fin N → ℝ) (bias : ℝ),
        ∀ z ∈ K, |f z - (bias + ∑ i : Fin N, c i * σ (⟪w i, z⟫_ℝ + b i))| < δ)
    {S : Set (EuclideanSpace ℝ (Fin d) × (Fin n_s → ℝ))} (hS : IsCompact S)
    {φ : EuclideanSpace ℝ (Fin d) × (Fin n_s → ℝ) → EuclideanSpace ℝ (Fin d)}
    (hφ : ContinuousOn φ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (net : TwoLayerNet d n_s K), ∀ p ∈ S, ‖φ p - net.eval σ p.1 p.2‖ < ε := by
  let K_set : Set (EuclideanSpace ℝ (Fin (d + n_s))) := packStateInput '' S
  have hK_comp : IsCompact K_set := hS.image continuous_packStateInput
  have hδ : 0 < ε / (Real.sqrt d + 1) := div_pos hε (by positivity)
  have hcoord : ∀ j : Fin d,
      ∃ (N : ℕ) (c : Fin N → ℝ) (w : Fin N → EuclideanSpace ℝ (Fin (d + n_s)))
        (b : Fin N → ℝ) (bias : ℝ),
        ∀ z ∈ K_set, |(φ (unpackStateInput z)).ofLp j -
          (bias + ∑ i : Fin N, c i * σ (⟪w i, z⟫_ℝ + b i))| < ε / (Real.sqrt d + 1) := fun j ↦ by
    have hmaps : MapsTo unpackStateInput K_set S := by
      rintro _ ⟨p, hp, rfl⟩; rwa [unpack_packStateInput]
    exact hscalar hK_comp (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn
      (hφ.comp continuous_unpackStateInput.continuousOn hmaps)) hδ
  choose N_j c_j w_j b_j bias_j h_j using hcoord
  let N_max : ℕ := Finset.univ.sup N_j
  let c_pad : Fin d → Fin N_max → ℝ := fun j i ↦
    if hi : i.val < N_j j then c_j j ⟨i.val, hi⟩ else 0
  let w_pad : Fin d → Fin N_max → EuclideanSpace ℝ (Fin (d + n_s)) := fun j i ↦
    if hi : i.val < N_j j then w_j j ⟨i.val, hi⟩ else 0
  let b_pad : Fin d → Fin N_max → ℝ := fun j i ↦
    if hi : i.val < N_j j then b_j j ⟨i.val, hi⟩ else 0
  let net : TwoLayerNet d n_s (d * N_max) := ofCoordNetworks c_pad w_pad b_pad bias_j
  refine ⟨d * N_max, net, fun p hp ↦ norm_lt_of_coord_abs_lt hε fun j ↦ ?_⟩
  have hle : N_j j ≤ N_max := Finset.le_sup (Finset.mem_univ j)
  have heval : (net.eval σ p.1 p.2).ofLp j = bias_j j +
      ∑ i : Fin (N_j j), c_j j i * σ (⟪w_j j i, packStateInput p⟫_ℝ + b_j j i) := by
    rw [show p = (p.1, p.2) from rfl, ofCoordNetworks_eval_ofLp]; congr 1
    have hsub :
        ∑ i ∈ Finset.univ.map (Fin.castLEEmb hle),
          c_pad j i * σ (⟪w_pad j i, packStateInput (p.1, p.2)⟫_ℝ + b_pad j i) =
        ∑ i : Fin N_max, c_pad j i * σ (⟪w_pad j i, packStateInput (p.1, p.2)⟫_ℝ + b_pad j i) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hge : ¬ i.val < N_j j := fun hlt ↦
        hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [c_pad, hge]
    rw [← hsub, Finset.sum_map]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change c_pad j (Fin.castLE hle i) *
        σ (⟪w_pad j (Fin.castLE hle i), packStateInput (p.1, p.2)⟫_ℝ +
          b_pad j (Fin.castLE hle i)) = _
    simp [c_pad, w_pad, b_pad]
  have hj := h_j j (packStateInput p) ⟨p, hp, rfl⟩
  rw [unpack_packStateInput] at hj; simpa [PiLp.sub_apply, heval] using hj
/-- Vector-valued universal approximation theorem: for any continuous, bounded, non-constant scalar
activation `σ : ℝ → ℝ`, compact `S ⊆ EuclideanSpace ℝ (Fin d) × (Fin n_s → ℝ)`, map `φ` continuous
on `S`, and `ε > 0`, there exist `K : ℕ` and `net : TwoLayerNet d n_s K` such that
`‖φ p - net.eval σ p.1 p.2‖ < ε` for all `p ∈ S`. -/
theorem exists_twoLayerNet_norm_sub_lt {d n_s : ℕ} {σ : ℝ → ℝ}
    (hσ_cont : Continuous σ) (hσ_bdd : ∃ B : ℝ, ∀ t : ℝ, |σ t| ≤ B)
    (hσ_nc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂)
    {S : Set (EuclideanSpace ℝ (Fin d) × (Fin n_s → ℝ))} (hS : IsCompact S)
    {φ : EuclideanSpace ℝ (Fin d) × (Fin n_s → ℝ) → EuclideanSpace ℝ (Fin d)}
    (hφ : ContinuousOn φ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (net : TwoLayerNet d n_s K), ∀ p ∈ S, ‖φ p - net.eval σ p.1 p.2‖ < ε := by
  refine exists_twoLayerNet_of_scalar_ridge σ (fun {K} hK {f} hf {δ} hδ ↦ ?_) hS hφ hε
  let fK : C(K, ℝ) := ⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨g, hg⟩ := fK.exists_restrict_eq hK.isClosed
  obtain ⟨N, P, hP⟩ := ShallowNetwork.exists_eval_iteratedFDeriv_sub_lt (k := 0)
    (contDiff_zero.mpr hσ_cont) hσ_bdd hσ_nc hK (contDiff_zero.mpr g.continuous) hδ
  refine ⟨N, P.weights, P.dirs, P.biases, 0, fun z hz ↦ ?_⟩
  have hgz : g z = f z := congr_arg (fun h : C(K, ℝ) ↦ h ⟨z, hz⟩) hg
  have h0 := hP 0 le_rfl z hz
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, hgz, abs_sub_comm, ShallowNetwork.eval_def] at h0
  simpa [ShallowNetwork.ridgeAtom_def] using h0
/-- **`Real.tanh` specialization of the vector-valued universal approximation theorem.** -/
theorem exists_twoLayerNet_tanh_norm_sub_lt {d n_s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d) × (Fin n_s → ℝ))} (hS : IsCompact S)
    {φ : EuclideanSpace ℝ (Fin d) × (Fin n_s → ℝ) → EuclideanSpace ℝ (Fin d)}
    (hφ : ContinuousOn φ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (net : TwoLayerNet d n_s K), ∀ p ∈ S, ‖φ p - net.eval Real.tanh p.1 p.2‖ < ε :=
  exists_twoLayerNet_norm_sub_lt ShallowNetwork.contDiff_tanh.continuous
    ⟨1, ShallowNetwork.abs_tanh_le_one⟩ ⟨0, 1, ShallowNetwork.tanh_nonconstant⟩ hS hφ hε
/-- **`Real.relu` vector-valued universal approximation theorem** for `TwoLayerNet` on compact
subsets of `EuclideanSpace ℝ (Fin d) × (Fin n_s → ℝ)`. -/
theorem exists_twoLayerNet_relu_norm_sub_lt {d n_s : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d) × (Fin n_s → ℝ))} (hS : IsCompact S)
    {φ : EuclideanSpace ℝ (Fin d) × (Fin n_s → ℝ) → EuclideanSpace ℝ (Fin d)}
    (hφ : ContinuousOn φ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (net : TwoLayerNet d n_s K), ∀ p ∈ S, ‖φ p - net.eval Real.relu p.1 p.2‖ < ε :=
  exists_twoLayerNet_of_scalar_ridge Real.relu
    (fun {_K} hK {_f} hf {_δ} hδ ↦ Real.exists_reluRidgeNet_abs_sub_lt_of_isCompact hK hf hδ)
    hS hφ hε
/-- Universal approximation of `localSolutionOp`: for any globally Lipschitz control vector field
`f` on `EuclideanSpace ℝ (Fin d)`, jointly continuous `recon`, step size `h_step ≥ 0`, continuous
bounded non-constant activation `σ`, compact state-input domain `S`, and tolerance `e_bar > 0`,
there exists `net : TwoLayerNet d n_s K` uniformly approximating `localSolutionOp` within `e_bar`
on `S`. -/
theorem exists_twoLayerNet_localSolutionOp_lt {d n_s : ℕ} {U : Type*} [NormedAddCommGroup U]
    {f : EuclideanSpace ℝ (Fin d) → U → EuclideanSpace ℝ (Fin d)} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) {recon : (Fin n_s → ℝ) → ℝ → U}
    (hrecon : Continuous (uncurry recon)) {h_step : ℝ} (hh : 0 ≤ h_step)
    {σ : ℝ → ℝ} (hσ_cont : Continuous σ) (hσ_bdd : ∃ B : ℝ, ∀ t : ℝ, |σ t| ≤ B)
    (hσ_nc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂)
    {S : Set (EuclideanSpace ℝ (Fin d) × (Fin n_s → ℝ))} (hS : IsCompact S)
    {e_bar : ℝ} (he : 0 < e_bar) :
    ∃ (K : ℕ) (net : TwoLayerNet d n_s K),
      ∀ p ∈ S, ‖localSolutionOp f recon p.1 p.2 h_step - net.eval σ p.1 p.2‖ < e_bar :=
  exists_twoLayerNet_norm_sub_lt hσ_cont hσ_bdd hσ_nc hS
    (continuous_localSolutionOp_state_input hf hrecon hh).continuousOn he
/-- **`Real.tanh` universal approximation of `localSolutionOp`** on compact state-input sets. -/
theorem exists_twoLayerNet_tanh_localSolutionOp_lt {d n_s : ℕ} {U : Type*} [NormedAddCommGroup U]
    {f : EuclideanSpace ℝ (Fin d) → U → EuclideanSpace ℝ (Fin d)} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) {recon : (Fin n_s → ℝ) → ℝ → U}
    (hrecon : Continuous (uncurry recon)) {h_step : ℝ} (hh : 0 ≤ h_step)
    {S : Set (EuclideanSpace ℝ (Fin d) × (Fin n_s → ℝ))} (hS : IsCompact S)
    {e_bar : ℝ} (he : 0 < e_bar) :
    ∃ (K : ℕ) (net : TwoLayerNet d n_s K),
      ∀ p ∈ S, ‖localSolutionOp f recon p.1 p.2 h_step - net.eval Real.tanh p.1 p.2‖ < e_bar :=
  exists_twoLayerNet_tanh_norm_sub_lt hS
    (continuous_localSolutionOp_state_input hf hrecon hh).continuousOn he
/-- **`Real.relu` universal approximation of `localSolutionOp`** on compact state-input sets. -/
theorem exists_twoLayerNet_relu_localSolutionOp_lt {d n_s : ℕ} {U : Type*} [NormedAddCommGroup U]
    {f : EuclideanSpace ℝ (Fin d) → U → EuclideanSpace ℝ (Fin d)} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) {recon : (Fin n_s → ℝ) → ℝ → U}
    (hrecon : Continuous (uncurry recon)) {h_step : ℝ} (hh : 0 ≤ h_step)
    {S : Set (EuclideanSpace ℝ (Fin d) × (Fin n_s → ℝ))} (hS : IsCompact S)
    {e_bar : ℝ} (he : 0 < e_bar) :
    ∃ (K : ℕ) (net : TwoLayerNet d n_s K),
      ∀ p ∈ S, ‖localSolutionOp f recon p.1 p.2 h_step - net.eval Real.relu p.1 p.2‖ < e_bar :=
  exists_twoLayerNet_relu_norm_sub_lt hS
    (continuous_localSolutionOp_state_input hf hrecon hh).continuousOn he
end UniversalApproximation

/-! ### 4. Cumulative Network Rollout Error vs Approximate System -/

section NetworkRolloutError
/-- Abstract cumulative rollout error bound (`geomCoeff` form): if a reference step map `Φ` is
`C₂`-Lipschitz in the state (`0 ≤ C₂`) at each rollout step and `F_net` approximates `Φ` within
`e_bar` along its rollout, then
`‖deeponetRollout F_net P u_vec x₀ i - deeponetRollout Φ P u_vec x₀ i‖ ≤
geomCoeff C₂ i.val * e_bar` for all `i : Fin (M + 1)`. -/
theorem norm_deeponetRollout_sub_le_geomCoeff {E : Type*} [SeminormedAddCommGroup E] {M n_s : ℕ}
    {F_net Φ : E → (Fin n_s → ℝ) → ℝ → E} {P : TimePartition M} {u_vec : Fin M → Fin n_s → ℝ}
    {x₀ : E} {C₂ e_bar : ℝ} (hC₂_nn : 0 ≤ C₂)
    (hΦ_lip : ∀ k : Fin M, ∀ x₁ x₂ : E,
      ‖Φ x₁ (u_vec k) (P.stepSize k) - Φ x₂ (u_vec k) (P.stepSize k)‖ ≤ C₂ * ‖x₁ - x₂‖)
    (hnet : ∀ k : Fin M, ‖F_net (deeponetRollout F_net P u_vec x₀ k.castSucc) (u_vec k)
      (P.stepSize k) - Φ (deeponetRollout F_net P u_vec x₀ k.castSucc) (u_vec k)
      (P.stepSize k)‖ ≤ e_bar) (i : Fin (M + 1)) :
    ‖deeponetRollout F_net P u_vec x₀ i - deeponetRollout Φ P u_vec x₀ i‖ ≤
      geomCoeff C₂ i.val * e_bar := by
  let e : Fin (M + 1) → ℝ := fun j ↦
    ‖deeponetRollout F_net P u_vec x₀ j - deeponetRollout Φ P u_vec x₀ j‖
  have he0 : e 0 = 0 := by
    dsimp only [e]; rw [deeponetRollout_zero, deeponetRollout_zero, sub_self, norm_zero]
  refine linear_recurrence_le he0 hC₂_nn (fun k ↦ ?_) i
  dsimp only [e]; rw [deeponetRollout_succ, deeponetRollout_succ]
  set y_k := deeponetRollout F_net P u_vec x₀ k.castSucc
  set z_k := deeponetRollout Φ P u_vec x₀ k.castSucc
  calc ‖F_net y_k (u_vec k) (P.stepSize k) - Φ z_k (u_vec k) (P.stepSize k)‖
      ≤ ‖F_net y_k (u_vec k) (P.stepSize k) - Φ y_k (u_vec k) (P.stepSize k)‖ +
        ‖Φ y_k (u_vec k) (P.stepSize k) - Φ z_k (u_vec k) (P.stepSize k)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ e_bar + C₂ * ‖y_k - z_k‖ := add_le_add (hnet k) (hΦ_lip k _ _)
    _ = C₂ * ‖y_k - z_k‖ + e_bar := by ring
/-- Abstract cumulative rollout error bound (`checkC` form) when `C₂ ≠ 1`. -/
theorem norm_deeponetRollout_sub_le {E : Type*} [SeminormedAddCommGroup E] {M n_s : ℕ}
    {F_net Φ : E → (Fin n_s → ℝ) → ℝ → E} {P : TimePartition M} {u_vec : Fin M → Fin n_s → ℝ}
    {x₀ : E} {C₂ e_bar : ℝ} (hC₂_nn : 0 ≤ C₂) (hC₂_ne : C₂ ≠ 1)
    (hΦ_lip : ∀ k : Fin M, ∀ x₁ x₂ : E,
      ‖Φ x₁ (u_vec k) (P.stepSize k) - Φ x₂ (u_vec k) (P.stepSize k)‖ ≤ C₂ * ‖x₁ - x₂‖)
    (hnet : ∀ k : Fin M, ‖F_net (deeponetRollout F_net P u_vec x₀ k.castSucc) (u_vec k)
      (P.stepSize k) - Φ (deeponetRollout F_net P u_vec x₀ k.castSucc) (u_vec k)
      (P.stepSize k)‖ ≤ e_bar) (i : Fin (M + 1)) :
    ‖deeponetRollout F_net P u_vec x₀ i - deeponetRollout Φ P u_vec x₀ i‖ ≤
      checkC C₂ i.val * e_bar := by
  rw [checkC_eq_geomCoeff hC₂_ne]; exact norm_deeponetRollout_sub_le_geomCoeff hC₂_nn hΦ_lip hnet i
/-- Cumulative network rollout error vs `approxRollout`:
`‖x̌_i - x̃_i‖ ≤ checkC C₂ i.val * e_bar` whenever `0 ≤ C₂` and `C₂ ≠ 1`. -/
theorem norm_deeponetRollout_sub_approxRollout_le {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M n_s : ℕ} {f : E → U → E} {recon : (Fin n_s → ℝ) → ℝ → U}
    {F_net : E → (Fin n_s → ℝ) → ℝ → E} {P : TimePartition M} {u_vec : Fin M → Fin n_s → ℝ}
    {x₀ : E} {C₂ e_bar : ℝ} (hC₂_nn : 0 ≤ C₂) (hC₂_ne : C₂ ≠ 1)
    (hΦ_lip : ∀ k : Fin M, ∀ x₁ x₂ : E, ‖localSolutionOp f recon x₁ (u_vec k) (P.stepSize k) -
      localSolutionOp f recon x₂ (u_vec k) (P.stepSize k)‖ ≤ C₂ * ‖x₁ - x₂‖)
    (hnet : ∀ k : Fin M, ‖F_net (deeponetRollout F_net P u_vec x₀ k.castSucc) (u_vec k)
      (P.stepSize k) - localSolutionOp f recon (deeponetRollout F_net P u_vec x₀ k.castSucc)
      (u_vec k) (P.stepSize k)‖ ≤ e_bar) (i : Fin (M + 1)) :
    ‖deeponetRollout F_net P u_vec x₀ i - approxRollout f recon P u_vec x₀ i‖ ≤
      checkC C₂ i.val * e_bar :=
  norm_deeponetRollout_sub_le hC₂_nn hC₂_ne hΦ_lip hnet i
/-- Self-contained ODE specialization of the network rollout error bound: for any
`IsLipschitzControlField f C₁`, `localSolutionOp f recon` automatically satisfies the
state-Lipschitz condition with `C₂ = barC C₁ P.maxStep` (requiring no external `C₂` or `C₂ ≠ 1`
assumption). -/
theorem norm_deeponetRollout_sub_approxRollout_of_lipschitzControl {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup U]
    {M n_s : ℕ} {f : E → U → E} {C₁ : ℝ} (hf : IsLipschitzControlField f C₁)
    {recon : (Fin n_s → ℝ) → ℝ → U} {F_net : E → (Fin n_s → ℝ) → ℝ → E} (P : TimePartition M)
    {u_vec : Fin M → Fin n_s → ℝ}
    (hrecon : ∀ k : Fin M, ContinuousOn (recon (u_vec k)) (Icc 0 (P.stepSize k))) (x₀ : E)
    {e_bar : ℝ} (hnet : ∀ k : Fin M, ‖F_net (deeponetRollout F_net P u_vec x₀ k.castSucc) (u_vec k)
      (P.stepSize k) - localSolutionOp f recon (deeponetRollout F_net P u_vec x₀ k.castSucc)
      (u_vec k) (P.stepSize k)‖ ≤ e_bar) (i : Fin (M + 1)) :
    ‖deeponetRollout F_net P u_vec x₀ i - approxRollout f recon P u_vec x₀ i‖ ≤
      checkC (barC C₁ P.maxStep) i.val * e_bar := by
  by_cases hM : 0 < M
  · refine norm_deeponetRollout_sub_approxRollout_le (barC_pos C₁ P.maxStep).le
      (one_lt_barC_maxStep hf.pos P hM).ne' (fun k x₁ x₂ ↦ ?_) hnet i
    exact (norm_localSolutionOp_sub_le_of_nonneg hf (P.stepSize_nonneg k) (hrecon k) x₁ x₂).trans
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (P.stepSize_le_maxStep k) hf.pos.le))
        (norm_nonneg _))
  · have hM0 := Nat.eq_zero_of_not_pos hM; subst hM0
    have hi := Fin.eq_zero i; subst hi; simp
end NetworkRolloutError

/-! ### 5. Total DeepONet Scheme Error Bound and `t e^{c t}` Comparison -/

section TotalDeepONetError
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {U : Type*} [NormedAddCommGroup U]
/-- Total nodewise error bound (`geomCoeff` form) between `exactSolutionOp` and
`deeponetRollout F_net`, valid unconditionally for any `C₂ ≥ 0` (including `C₂ = 1`). -/
theorem norm_exactSolutionOp_sub_deeponetRollout_le_geomCoeff {M n_s : ℕ} {f : E → U → E}
    {C₁ C₂ : ℝ} (hf : IsLipschitzControlField f C₁) (P : TimePartition M) (x₀ : E)
    {u : ℝ → U} (hu : ContinuousOn u (Icc P.leftEnd P.rightEnd))
    {recon : (Fin n_s → ℝ) → ℝ → U} {u_vec : Fin M → Fin n_s → ℝ}
    (hrecon : ∀ k : Fin M, ContinuousOn (recon (u_vec k)) (Icc 0 (P.stepSize k))) {κ : Fin M → ℝ}
    (hκ : ∀ k : Fin M, ∀ s ∈ Icc (P.nodes k.castSucc) (P.nodes k.succ),
      ‖u s - recon (u_vec k) (s - P.nodes k.castSucc)‖ ≤ κ k)
    {F_net : E → (Fin n_s → ℝ) → ℝ → E} (hC₂_nn : 0 ≤ C₂)
    (hΦ_lip : ∀ k : Fin M, ∀ x₁ x₂ : E, ‖localSolutionOp f recon x₁ (u_vec k) (P.stepSize k) -
      localSolutionOp f recon x₂ (u_vec k) (P.stepSize k)‖ ≤ C₂ * ‖x₁ - x₂‖)
    (hnet : ∀ k : Fin M, ‖F_net (deeponetRollout F_net P u_vec x₀ k.castSucc) (u_vec k)
        (P.stepSize k) - localSolutionOp f recon (deeponetRollout F_net P u_vec x₀ k.castSucc)
        (u_vec k) (P.stepSize k)‖ ≤ maxLocalInputError C₁ P κ) (i : Fin (M + 1)) :
    ‖exactSolutionOp f P.leftEnd P.rightEnd x₀ u (P.nodes i) - deeponetRollout F_net P u_vec x₀ i‖ ≤
      geomCoeff (barC C₁ P.maxStep) i.val * maxLocalInputError C₁ P κ +
        geomCoeff C₂ i.val * maxLocalInputError C₁ P κ := by
  have h1 := norm_exactSolutionOp_sub_approxRollout_le_geomCoeff hf P x₀ hu hrecon hκ i
  have h2 := norm_deeponetRollout_sub_le_geomCoeff hC₂_nn hΦ_lip hnet i; rw [norm_sub_rev] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (approxRollout f recon P u_vec x₀ i) _).trans
    (add_le_add h1 h2)
/-- Total DeepONet cumulative error bound: for every partition node `t_i`,
`‖x(t_i) - x̌_i‖ ≤ tildeC C₁ P.maxStep i.val * ē(u_m) + checkC C₂ i.val * ē(u_m)`. -/
theorem norm_exactSolutionOp_sub_deeponetRollout_le {M n_s : ℕ} {f : E → U → E}
    {C₁ C₂ : ℝ} (hf : IsLipschitzControlField f C₁) (P : TimePartition M) (x₀ : E)
    {u : ℝ → U} (hu : ContinuousOn u (Icc P.leftEnd P.rightEnd))
    {recon : (Fin n_s → ℝ) → ℝ → U} {u_vec : Fin M → Fin n_s → ℝ}
    (hrecon : ∀ k : Fin M, ContinuousOn (recon (u_vec k)) (Icc 0 (P.stepSize k))) {κ : Fin M → ℝ}
    (hκ : ∀ k : Fin M, ∀ s ∈ Icc (P.nodes k.castSucc) (P.nodes k.succ),
      ‖u s - recon (u_vec k) (s - P.nodes k.castSucc)‖ ≤ κ k)
    {F_net : E → (Fin n_s → ℝ) → ℝ → E} (hC₂_nn : 0 ≤ C₂) (hC₂_ne : C₂ ≠ 1)
    (hΦ_lip : ∀ k : Fin M, ∀ x₁ x₂ : E, ‖localSolutionOp f recon x₁ (u_vec k) (P.stepSize k) -
      localSolutionOp f recon x₂ (u_vec k) (P.stepSize k)‖ ≤ C₂ * ‖x₁ - x₂‖)
    (hnet : ∀ k : Fin M, ‖F_net (deeponetRollout F_net P u_vec x₀ k.castSucc) (u_vec k)
        (P.stepSize k) - localSolutionOp f recon (deeponetRollout F_net P u_vec x₀ k.castSucc)
        (u_vec k) (P.stepSize k)‖ ≤ maxLocalInputError C₁ P κ) (i : Fin (M + 1)) :
    ‖exactSolutionOp f P.leftEnd P.rightEnd x₀ u (P.nodes i) - deeponetRollout F_net P u_vec x₀ i‖ ≤
      tildeC C₁ P.maxStep i.val * maxLocalInputError C₁ P κ +
        checkC C₂ i.val * maxLocalInputError C₁ P κ := by
  have h1 := norm_exactSolutionOp_sub_approxRollout_le hf P x₀ hu hrecon hκ i
  have h2 := norm_deeponetRollout_sub_approxRollout_le hC₂_nn hC₂_ne hΦ_lip hnet i
  rw [norm_sub_rev] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (approxRollout f recon P u_vec x₀ i) _).trans
    (add_le_add h1 h2)
/-- Self-contained ODE cumulative DeepONet error bound: eliminates the auxiliary parameter `C₂` by
using the canonical `C₂ = barC C₁ P.maxStep` Lipschitz bound of `localSolutionOp f recon`. -/
theorem norm_exactSolutionOp_sub_deeponetRollout_ode_le {M n_s : ℕ} {f : E → U → E} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) (P : TimePartition M) (x₀ : E)
    {u : ℝ → U} (hu : ContinuousOn u (Icc P.leftEnd P.rightEnd))
    {recon : (Fin n_s → ℝ) → ℝ → U} {u_vec : Fin M → Fin n_s → ℝ}
    (hrecon : ∀ k : Fin M, ContinuousOn (recon (u_vec k)) (Icc 0 (P.stepSize k))) {κ : Fin M → ℝ}
    (hκ : ∀ k : Fin M, ∀ s ∈ Icc (P.nodes k.castSucc) (P.nodes k.succ),
      ‖u s - recon (u_vec k) (s - P.nodes k.castSucc)‖ ≤ κ k)
    {F_net : E → (Fin n_s → ℝ) → ℝ → E}
    (hnet : ∀ k : Fin M, ‖F_net (deeponetRollout F_net P u_vec x₀ k.castSucc) (u_vec k)
        (P.stepSize k) - localSolutionOp f recon (deeponetRollout F_net P u_vec x₀ k.castSucc)
        (u_vec k) (P.stepSize k)‖ ≤ maxLocalInputError C₁ P κ) (i : Fin (M + 1)) :
    ‖exactSolutionOp f P.leftEnd P.rightEnd x₀ u (P.nodes i) - deeponetRollout F_net P u_vec x₀ i‖ ≤
      tildeC C₁ P.maxStep i.val * maxLocalInputError C₁ P κ +
        checkC (barC C₁ P.maxStep) i.val * maxLocalInputError C₁ P κ := by
  have h1 := norm_exactSolutionOp_sub_approxRollout_le hf P x₀ hu hrecon hκ i
  have h2 := norm_deeponetRollout_sub_approxRollout_of_lipschitzControl hf P hrecon x₀ hnet i
  rw [norm_sub_rev] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (approxRollout f recon P u_vec x₀ i) _).trans
    (add_le_add h1 h2)
end TotalDeepONetError

section UniformRolloutAndTightness
/-- End-to-end existence of a `TwoLayerNet` satisfying the cumulative DeepONet error bound on a
constant-step partition: for any globally Lipschitz control system on `EuclideanSpace ℝ (Fin d)`
and partition `P` with constant step size `h > 0` (`∀ k, P.stepSize k = h`) and
`0 < maxLocalInputError C₁ P κ`, an *a priori* rollout-radius bootstrap constructs
`net : TwoLayerNet d n_s K` whose recursive rollout stays inside its compact approximation ball at
every step and satisfies the total error bound. -/
theorem exists_twoLayerNet_uniformRollout_error_le {U : Type*} [NormedAddCommGroup U] {d M n_s : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → U → EuclideanSpace ℝ (Fin d)} {C₁ : ℝ}
    (hf : IsLipschitzControlField f C₁) (P : TimePartition M) {h : ℝ} (hh : 0 < h)
    (hP : ∀ k : Fin M, P.stepSize k = h) (x₀ : EuclideanSpace ℝ (Fin d))
    {u : ℝ → U} (hu : ContinuousOn u (Icc P.leftEnd P.rightEnd))
    {recon : (Fin n_s → ℝ) → ℝ → U} (hrecon : Continuous (uncurry recon))
    (u_vec : Fin M → Fin n_s → ℝ) {κ : Fin M → ℝ}
    (hκ : ∀ k : Fin M, ∀ s ∈ Icc (P.nodes k.castSucc) (P.nodes k.succ),
      ‖u s - recon (u_vec k) (s - P.nodes k.castSucc)‖ ≤ κ k)
    (he_pos : 0 < maxLocalInputError C₁ P κ)
    {σ : ℝ → ℝ} (hσ_cont : Continuous σ) (hσ_bdd : ∃ B : ℝ, ∀ t : ℝ, |σ t| ≤ B)
    (hσ_nc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) :
    ∃ (K : ℕ) (net : TwoLayerNet d n_s K),
      (∀ k : Fin M,
        ‖net.eval σ (deeponetRollout (fun y v _ ↦ net.eval σ y v) P u_vec x₀ k.castSucc) (u_vec k) -
          localSolutionOp f recon (deeponetRollout (fun y v _ ↦ net.eval σ y v) P u_vec x₀
            k.castSucc) (u_vec k) (P.stepSize k)‖ < maxLocalInputError C₁ P κ) ∧
      (∀ i : Fin (M + 1),
        ‖exactSolutionOp f P.leftEnd P.rightEnd x₀ u (P.nodes i) -
            deeponetRollout (fun y v _ ↦ net.eval σ y v) P u_vec x₀ i‖ ≤
          tildeC C₁ P.maxStep i.val * maxLocalInputError C₁ P κ +
            checkC (barC C₁ P.maxStep) i.val * maxLocalInputError C₁ P κ) := by
  let e_bar := maxLocalInputError C₁ P κ
  let R_tilde : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin (M + 1) ↦ ‖approxRollout f recon P u_vec x₀ i‖)
  let R_x : ℝ := R_tilde + geomCoeff (barC C₁ h) M * e_bar
  have hS_comp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) R_x ×ˢ range u_vec) :=
    (isCompact_closedBall 0 R_x).prod (finite_range u_vec).isCompact
  obtain ⟨K, net, hnet_S⟩ := exists_twoLayerNet_localSolutionOp_lt hf hrecon hh.le
    hσ_cont hσ_bdd hσ_nc hS_comp he_pos
  have hin_ball : ∀ {i : Fin (M + 1)}, i.val ≤ M →
      ‖deeponetRollout (fun y v _ ↦ net.eval σ y v) P u_vec x₀ i -
        approxRollout f recon P u_vec x₀ i‖ ≤ geomCoeff (barC C₁ h) i.val * e_bar →
      deeponetRollout (fun y v _ ↦ net.eval σ y v) P u_vec x₀ i ∈ closedBall 0 R_x :=
    fun {i} hi_le hbd ↦ by
      set y_i := deeponetRollout (fun y v _ ↦ net.eval σ y v) P u_vec x₀ i
      set z_i := approxRollout f recon P u_vec x₀ i
      have hgeom_le : geomCoeff (barC C₁ h) i.val ≤ geomCoeff (barC C₁ h) M :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi_le)
          fun _ _ _ ↦ pow_nonneg (barC_pos C₁ h).le _
      have hx_le : ‖z_i‖ ≤ R_tilde := Finset.le_sup'
        (fun j : Fin (M + 1) ↦ ‖approxRollout f recon P u_vec x₀ j‖) (Finset.mem_univ i)
      rw [mem_closedBall, dist_zero_right]
      calc ‖y_i‖ ≤ ‖y_i - z_i‖ + ‖z_i‖ := norm_le_norm_sub_add _ _
        _ ≤ geomCoeff (barC C₁ h) i.val * e_bar + R_tilde := add_le_add hbd hx_le
        _ ≤ geomCoeff (barC C₁ h) M * e_bar + R_tilde :=
            add_le_add_left (mul_le_mul_of_nonneg_right hgeom_le he_pos.le) _
        _ = R_x := add_comm _ _
  have hboot : ∀ i : Fin (M + 1),
      ‖deeponetRollout (fun y v _ ↦ net.eval σ y v) P u_vec x₀ i -
        approxRollout f recon P u_vec x₀ i‖ ≤ geomCoeff (barC C₁ h) i.val * e_bar := by
    refine Fin.induction ?_ fun k ih ↦ ?_
    · rw [deeponetRollout_zero, approxRollout_zero, sub_self, norm_zero, Fin.val_zero,
        geomCoeff_zero, zero_mul]
    · set y_k := deeponetRollout (fun y v _ ↦ net.eval σ y v) P u_vec x₀ k.castSucc
      set z_k := approxRollout f recon P u_vec x₀ k.castSucc
      have hball : y_k ∈ closedBall 0 R_x := hin_ball (Nat.le_of_lt_succ k.castSucc.isLt) ih
      have hnet_k : ‖net.eval σ y_k (u_vec k) - localSolutionOp f recon y_k (u_vec k) h‖ < e_bar :=
        by rw [norm_sub_rev]; exact hnet_S (y_k, u_vec k) ⟨hball, ⟨k, rfl⟩⟩
      have hrecon_k : ContinuousOn (recon (u_vec k)) (Icc 0 h) :=
        (hrecon.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hlip_k := norm_localSolutionOp_sub_le_of_nonneg hf hh.le hrecon_k y_k z_k
      rw [deeponetRollout_succ, approxRollout_succ, hP k]
      calc ‖net.eval σ y_k (u_vec k) - localSolutionOp f recon z_k (u_vec k) h‖
          ≤ ‖net.eval σ y_k (u_vec k) - localSolutionOp f recon y_k (u_vec k) h‖ +
            ‖localSolutionOp f recon y_k (u_vec k) h -
              localSolutionOp f recon z_k (u_vec k) h‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ e_bar + barC C₁ h * ‖y_k - z_k‖ := add_le_add hnet_k.le hlip_k
        _ ≤ e_bar + barC C₁ h * (geomCoeff (barC C₁ h) k.castSucc.val * e_bar) :=
            add_le_add_right (mul_le_mul_of_nonneg_left ih (barC_pos C₁ h).le) _
        _ = (barC C₁ h * geomCoeff (barC C₁ h) k.val + 1) * e_bar := by rw [Fin.val_castSucc]; ring
        _ = geomCoeff (barC C₁ h) k.succ.val * e_bar := by
            rw [Fin.val_succ, geomCoeff_succ_eq_mul_add_one]
  have hnet_lt : ∀ k : Fin M,
      ‖net.eval σ (deeponetRollout (fun y v _ ↦ net.eval σ y v) P u_vec x₀ k.castSucc) (u_vec k) -
        localSolutionOp f recon (deeponetRollout (fun y v _ ↦ net.eval σ y v) P u_vec x₀
          k.castSucc) (u_vec k) (P.stepSize k)‖ < e_bar := fun k ↦ by
    set y_k := deeponetRollout (fun y v _ ↦ net.eval σ y v) P u_vec x₀ k.castSucc
    have hball : y_k ∈ closedBall 0 R_x :=
      hin_ball (Nat.le_of_lt_succ k.castSucc.isLt) (hboot k.castSucc)
    rw [hP k, norm_sub_rev]; exact hnet_S (y_k, u_vec k) ⟨hball, ⟨k, rfl⟩⟩
  have hrecon_on : ∀ k : Fin M, ContinuousOn (recon (u_vec k)) (Icc 0 (P.stepSize k)) :=
    fun _ ↦ (hrecon.comp (continuous_const.prodMk continuous_id)).continuousOn
  exact ⟨K, net, hnet_lt, fun i ↦ norm_exactSolutionOp_sub_deeponetRollout_ode_le
    (F_net := fun y v _ ↦ net.eval σ y v) hf P x₀ hu hrecon_on hκ (fun k ↦ (hnet_lt k).le) i⟩
/-- Strict horizon tightness for `2 ≤ n`: for every multi-step horizon `n ≥ 2` with `0 < C₁`,
`0 < h`, and `0 < κ`, the geometric-sum bound is strictly smaller than the linear-exponential
expression `C₁ * (n * h) * exp (C₁ * (n * h)) * κ`. -/
theorem tildeC_mul_localInputErrorTerm_lt_horizon_mul_exp {C₁ h κ : ℝ}
    (hC₁ : 0 < C₁) (hh : 0 < h) (hκ : 0 < κ) {n : ℕ} (hn : 2 ≤ n) :
    tildeC C₁ h n * localInputErrorTerm C₁ h κ <
      C₁ * ((n : ℝ) * h) * Real.exp (C₁ * ((n : ℝ) * h)) * κ := by
  rw [tildeC_eq_geomCoeff hC₁ hh, geomCoeff_def, localInputErrorTerm_def, Finset.sum_mul]
  calc ∑ j ∈ Finset.range n, (barC C₁ h) ^ j * (C₁ * h * κ * Real.exp (C₁ * h))
      < ∑ _j ∈ Finset.range n, C₁ * h * κ * Real.exp (C₁ * ((n : ℝ) * h)) := by
        refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        · have hj1 : ((j : ℝ) + 1) ≤ (n : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
          have hexp_eq : (barC C₁ h) ^ j * Real.exp (C₁ * h) =
              Real.exp (((j : ℝ) + 1) * (C₁ * h)) := by
            rw [barC_def, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
          have hexp_le : Real.exp (((j : ℝ) + 1) * (C₁ * h)) ≤ Real.exp (C₁ * ((n : ℝ) * h)) :=
            Real.exp_le_exp.mpr (by nlinarith [mul_pos hC₁ hh])
          calc (barC C₁ h) ^ j * (C₁ * h * κ * Real.exp (C₁ * h))
              = C₁ * h * κ * Real.exp (((j : ℝ) + 1) * (C₁ * h)) := by rw [← hexp_eq]; ring
            _ ≤ C₁ * h * κ * Real.exp (C₁ * ((n : ℝ) * h)) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
        · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hexp_lt : Real.exp (C₁ * h) < Real.exp (C₁ * ((n : ℝ) * h)) :=
            Real.exp_lt_exp.mpr (by nlinarith [mul_pos hC₁ hh])
          simpa only [pow_zero, one_mul] using
            mul_lt_mul_of_pos_left hexp_lt (by positivity : 0 < C₁ * h * κ)
    _ = C₁ * ((n : ℝ) * h) * Real.exp (C₁ * ((n : ℝ) * h)) * κ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
/-- **Pure-exponential growth without linear time prefactor**: for fixed `h > 0`,
`tildeC C₁ h n * localInputErrorTerm C₁ h κ` is bounded by a time-independent multiple of
`exp (C₁ * (n * h)) * κ` (no linear `(n * h)` prefactor). -/
theorem tildeC_mul_localInputErrorTerm_le_const_mul_exp {C₁ h κ : ℝ}
    (hC₁ : 0 < C₁) (hh : 0 < h) (hκ : 0 ≤ κ) (n : ℕ) :
    tildeC C₁ h n * localInputErrorTerm C₁ h κ ≤
      (C₁ * h * Real.exp (C₁ * h) / (Real.exp (C₁ * h) - 1)) *
        Real.exp (C₁ * ((n : ℝ) * h)) * κ := by
  have hden : 0 < Real.exp (C₁ * h) - 1 := sub_pos.mpr (one_lt_barC hC₁ hh)
  have htilde : tildeC C₁ h n ≤ Real.exp (C₁ * ((n : ℝ) * h)) / (Real.exp (C₁ * h) - 1) := by
    rw [tildeC_def, barC_def, ← Real.exp_nat_mul]
    have hnum : (1 - Real.exp ((n : ℝ) * (C₁ * h))) / (1 - Real.exp (C₁ * h)) =
        (Real.exp (C₁ * ((n : ℝ) * h)) - 1) / (Real.exp (C₁ * h) - 1) := by
      rw [show (n : ℝ) * (C₁ * h) = C₁ * ((n : ℝ) * h) by ring, ← neg_div_neg_eq, neg_sub, neg_sub]
    rw [hnum]; exact div_le_div_of_nonneg_right (by linarith) hden.le
  calc tildeC C₁ h n * localInputErrorTerm C₁ h κ
      ≤ (Real.exp (C₁ * ((n : ℝ) * h)) / (Real.exp (C₁ * h) - 1)) *
          localInputErrorTerm C₁ h κ :=
        mul_le_mul_of_nonneg_right htilde (localInputErrorTerm_nonneg hC₁.le hh.le hκ)
    _ = (C₁ * h * Real.exp (C₁ * h) / (Real.exp (C₁ * h) - 1)) *
          Real.exp (C₁ * ((n : ℝ) * h)) * κ := by rw [localInputErrorTerm_def]; ring
end UniformRolloutAndTightness

/-! ### 6. Intended-Domain Non-Vacuity on the Nonlinear Pendulum Swing-Up System -/

section PendulumNonVacuity
/-- Zero-order-hold (piecewise-constant) local input reconstruction for a single sensor (`n_s = 1`),
returning the sampled scalar input `v 0` across the subinterval. -/
@[expose] def constSensorRecon (v : Fin 1 → ℝ) (_τ : ℝ) : ℝ := v 0
lemma constSensorRecon_def (v : Fin 1 → ℝ) (τ : ℝ) : constSensorRecon v τ = v 0 := rfl
/-- Joint continuity of `uncurry constSensorRecon`. -/
theorem continuous_uncurry_constSensorRecon : Continuous (uncurry constSensorRecon) :=
  (continuous_apply 0).comp continuous_fst
/-- Global `IsLipschitzControlField` instance for the nonlinear pendulum swing-up vector field
`pendulumField m l I g b` whenever `0 < pendulumInertia m l I`. -/
theorem isLipschitzControlField_pendulumField {m l I g b : ℝ} (hJ : 0 < pendulumInertia m l I) :
    IsLipschitzControlField (pendulumField m l I g b)
      (max (pendulumStateLipschitzConst m l I g b) (pendulumInputLipschitzConst m l I)) where
  pos := lt_of_lt_of_le (inv_pos.mpr hJ) (le_max_right _ _)
  lip_state x₁ x₂ u := (norm_pendulumField_sub_state_le hJ x₁ x₂ u).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  lip_input x u₁ u₂ := by
    rw [Real.norm_eq_abs]
    exact (norm_pendulumField_sub_input_le hJ x u₁ u₂).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
/-- Intended-domain joint non-vacuity on the nonlinear pendulum swing-up system: for `m = 1`,
`l = 1`, `I = 1 / 12`, `g = 981 / 100`, `b = 1 / 100`, oscillatory torque `pendulumOscInput`
(`sin (t / 2)`), uniform partition of `[0, 10]` into `M = 100` steps of size `h = 1 / 10`, and
single-sensor piecewise-constant reconstruction `constSensorRecon`, all cumulative error hypotheses
hold jointly with `κ = 1 / 20`, and for every initial state `x₀` there exists a concrete
`Real.tanh` `TwoLayerNet 2 1 K` achieving the total error bound. -/
theorem pendulum_deeponet_nonvacuity :
    let f := pendulumField 1 1 (1 / 12) (981 / 100) (1 / 100)
    let C₁ : ℝ := max (pendulumStateLipschitzConst 1 1 (1 / 12) (981 / 100) (1 / 100))
      (pendulumInputLipschitzConst 1 1 (1 / 12))
    let P : TimePartition 100 := TimePartition.uniformPartition 0 (1 / 10) (by norm_num)
    let u_vec : Fin 100 → Fin 1 → ℝ := fun k _ ↦ pendulumOscInput (P.nodes k.castSucc)
    let κ : Fin 100 → ℝ := fun _ ↦ 1 / 20
    (P.leftEnd = 0 ∧ P.rightEnd = 10 ∧ P.maxStep = 1 / 10) ∧
    IsLipschitzControlField f C₁ ∧
    ContinuousOn pendulumOscInput (Icc P.leftEnd P.rightEnd) ∧
    (∀ k : Fin 100, ∀ s ∈ Icc (P.nodes k.castSucc) (P.nodes k.succ),
      ‖pendulumOscInput s - constSensorRecon (u_vec k) (s - P.nodes k.castSucc)‖ ≤ κ k) ∧
    0 < maxLocalInputError C₁ P κ ∧
    (∀ x₀ : EuclideanSpace ℝ (Fin 2), ∃ (K : ℕ) (net : TwoLayerNet 2 1 K),
      (∀ k : Fin 100,
        ‖net.eval Real.tanh
            (deeponetRollout (fun y v _ ↦ net.eval Real.tanh y v) P u_vec x₀ k.castSucc) (u_vec k) -
          localSolutionOp f constSensorRecon
            (deeponetRollout (fun y v _ ↦ net.eval Real.tanh y v) P u_vec x₀ k.castSucc)
            (u_vec k) (P.stepSize k)‖ < maxLocalInputError C₁ P κ) ∧
      (∀ i : Fin 101,
        ‖exactSolutionOp f P.leftEnd P.rightEnd x₀ pendulumOscInput (P.nodes i) -
            deeponetRollout (fun y v _ ↦ net.eval Real.tanh y v) P u_vec x₀ i‖ ≤
          tildeC C₁ P.maxStep i.val * maxLocalInputError C₁ P κ +
            checkC (barC C₁ P.maxStep) i.val * maxLocalInputError C₁ P κ)) := by
  intro f C₁ P u_vec κ
  have hP_left : P.leftEnd = 0 := TimePartition.uniformPartition_leftEnd _ _ _
  have hP_right : P.rightEnd = 10 := by rw [TimePartition.uniformPartition_rightEnd]; norm_num
  have hP_max : P.maxStep = 1 / 10 :=
    TimePartition.uniformPartition_maxStep (by omega) 0 (1 / 10) (by norm_num)
  have hJ : 0 < pendulumInertia 1 1 (1 / 12) := by rw [pendulumInertia_paper]; norm_num
  have hf : IsLipschitzControlField f C₁ := isLipschitzControlField_pendulumField hJ
  have hu : ContinuousOn pendulumOscInput (Icc P.leftEnd P.rightEnd) :=
    contDiff_pendulumOscInput.continuous.continuousOn
  have hκ : ∀ k : Fin 100, ∀ s ∈ Icc (P.nodes k.castSucc) (P.nodes k.succ),
      ‖pendulumOscInput s - constSensorRecon (u_vec k) (s - P.nodes k.castSucc)‖ ≤ κ k := by
    intro k s hs; rw [Real.norm_eq_abs]
    have hstep : P.nodes k.succ - P.nodes k.castSucc = 1 / 10 := by
      rw [← P.stepSize_def]; exact TimePartition.uniformPartition_stepSize _ _ _ k
    have hsin : |pendulumOscInput s - constSensorRecon (u_vec k) (s - P.nodes k.castSucc)| ≤
        |s / 2 - P.nodes k.castSucc / 2| := Real.abs_sin_sub_sin_le _ _
    have hlin : |s / 2 - P.nodes k.castSucc / 2| ≤ 1 / 20 := by
      rw [show s / 2 - P.nodes k.castSucc / 2 = (s - P.nodes k.castSucc) / 2 by ring,
        abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.2, hstep]
    exact hsin.trans hlin
  have he_pos : 0 < maxLocalInputError C₁ P κ := by
    have hC₁_pos : 0 < C₁ := hf.pos
    have hk0 : (0 : ℝ) < localInputErrorTerm C₁ (P.stepSize ⟨0, by omega⟩) (κ ⟨0, by omega⟩) := by
      rw [localInputErrorTerm_def, TimePartition.uniformPartition_stepSize]
      dsimp only [κ]; positivity
    exact hk0.trans_le (localInputErrorTerm_le_maxLocalInputError C₁ P κ ⟨0, by omega⟩)
  refine ⟨⟨hP_left, hP_right, hP_max⟩, hf, hu, hκ, he_pos, fun x₀ ↦ ?_⟩
  exact exists_twoLayerNet_uniformRollout_error_le hf P (by norm_num)
    (TimePartition.uniformPartition_stepSize 0 (1 / 10) (by norm_num)) x₀ hu
    continuous_uncurry_constSensorRecon u_vec hκ he_pos
    ShallowNetwork.contDiff_tanh.continuous ⟨1, ShallowNetwork.abs_tanh_le_one⟩
    ⟨0, 1, ShallowNetwork.tanh_nonconstant⟩
end PendulumNonVacuity

end Papers.arxiv_2206_06536
