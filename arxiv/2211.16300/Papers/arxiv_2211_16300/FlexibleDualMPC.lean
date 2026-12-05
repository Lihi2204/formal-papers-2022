module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Anilkumar Parsi, Diyou Liu, Andrea Iannelli, Roy S. Smith,
  "Dual adaptive MPC using an exact set-membership reformulation",
  arXiv:2211.16300 (v1), https://arxiv.org/abs/2211.16300.
Original paper copyright (c) 2022 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2211_16300.DualAdaptiveMPC
public import Papers.arxiv_2211_16300.FlexibleTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flexible Dual Adaptive MPC Optimization Problem, Algorithm 2, and Theorem 1 (FT)

This module formalizes Section 5.0.2 (Flexible tube dual adaptive MPC, Equations (42)–(43) and
Algorithm 2) and the exact flexible tube branch of Section 5.1 (Theorem 1 and Equation (46)) of
Anilkumar Parsi, Diyou Liu, Andrea Iannelli, and Roy S. Smith, *"Dual adaptive MPC using an exact
set-membership reformulation"* (`arXiv:2211.16300v1`).

## Main declarations

* `FTOptVariables`: decision variable bundle $\gamma_k^F$ for Equation (42).
* `ftTotalCost`, `ftTotalCost_nonneg`, `mpcHorizonCost_le_ftTotalCost`: flexible tube objective
  and overestimation bound (Equation (43), `eq:FT_OptProb`).
* `IsFeasibleFTOptProblem`, `IsOptimalFTOptProblem`, `isFeasibleFTOptProblem_causalHistory_iff`,
  `isOptimalFTOptProblem_congr_hist`, `isOptimalFTOptProblem_causalHistory_iff`: feasibility,
  optimality, and causal prefix invariance for Problem (43).
* `ftAppliedControl`, `ftAppliedControl_eq_u_hat_zero`,
  `ftAppliedControl_mem_constraints_of_feasible`: Algorithm 2 control law and one-step soundness.
* `ftTerminalRHSShift`, `flexibleTubeSet_ftTerminalRHSShift_eq`, `shiftFTStateRHS`,
  `shiftFTFeedforward`, `shiftFTOptVariables`, `ft_step_recursive_feasibility`: Equation (46)
  terminal tube shift and single-step recursive feasibility.
* `IsFTClosedLoopCommon`, `IsFTClosedLoopPrefix`, `FTClosedLoopStep`, `ft_closedLoop_general`,
  `ft_closedLoop_controller_general`, `ft_dual_adaptive_mpc_recursive_feasibility_and_safety`,
  `ft_dual_adaptive_mpc_of_rightInverse`, `ft_mpc_controller_recursive_feasibility_and_safety`,
  `ft_mpc_controller_of_rightInverse`: **Theorem 1 (Flexible Tubes)** — recursive feasibility,
  arbitrary causal feasible online MPC controller formulations (subsuming optimal solvers via
  `IsOptimalFTOptProblem.to_isFeasible`), **Lemma 1** set-membership consistency, projected LMS
  updates (Equation (10)), Assumptions 1–2 preservation, and closed-loop safety
  $(x_k, u_k) \in \mathbb{Z}$ for $k \ge 0$ (with Remark 3 cumulative dual theorems exported in
  `Papers.arxiv_2211_16300.FlexibleDualMPCApprox`).

## Formalization notes

* In Equation (43) (`main_ESM.tex:510`), the summation lower limit is printed as
  $\sum_{l-0}^{N-1}$ with a hyphen for $\sum_{l=0}^{N-1}$.
* In the proof of Theorem 1 (`main_ESM.tex:566`), the shifted terminal feedforward input is
  written as $v_{N-1|k+1} = v_{N|k+1} = v_{N|k}$, which assumes a constant terminal reference
  $r_{k+1+N} = r_{k+N}$. For general time-varying reference trajectories $r$, `shiftFTFeedforward`
  uses $v_{N|k+1} = v_{N|k} + K(r_{k+1+N} - r_{k+N})$ so that the shifted terminal feedback law
  $K(x - r_{k+1+N}) + v_{N|k+1}$ coincides identically with $K(x - r_{k+N}) + v_{N|k}$.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_16300

/-! ### Section 5.0.2: Flexible Tube Dual Adaptive MPC (Equations (42)–(45), Algorithm 2) -/

/-- Online optimization decision variables $\gamma_k^F$ for the flexible tube (FT) dual adaptive
MPC problem at time step $k$ (Equation (42), `main_ESM.tex:504–506`), bundled together with the
predicted measurement trajectory $(\hat{x}_{\cdot|k}, \hat{u}_{\cdot|k})$ of Equation (27). -/
@[ext]
structure FTOptVariables (n m n_x n_θ τ n_w N N_p : ℕ) where
  /-- Robust state tube hyperplane offset vectors $\{h_{x_{l|k}}\}_{l=0}^N$. -/
  hx : Fin (N + 1) → Fin n_x → ℝ
  /-- Predicted state tube hyperplane offset vectors $\{\hat{h}_{x_{l|k}}\}_{l=0}^N$. -/
  hxHat : Fin (N + 1) → Fin n_x → ℝ
  /-- Estimated reference-tracking input setpoints $\{\bar{u}_{l|k}\}_{l=0}^N$. -/
  uBar : Fin (N + 1) → Fin m → ℝ
  /-- Feedforward control offsets $\{v_{l|k}\}_{l=0}^N$ (including terminal $v_{N|k}$). -/
  v : Fin (N + 1) → Fin m → ℝ
  /-- Dual set-membership prior block multipliers $\{\hat{\Psi}_{\theta, l|k}\}_{l=1}^{N_p}$. -/
  Ψθ : Fin N_p → Matrix (Fin n_θ) (Fin n_θ) ℝ
  /-- Dual set-membership measurement block multipliers
  $\{\hat{\Psi}_{\Delta, l|k}\}_{l=1}^{N_p}$. -/
  ΨΔ : Fin N_p → Matrix (Fin n_θ) (Fin (τ * n_w)) ℝ
  /-- Predicted parameter uncertainty right-hand side bounds
  $\{\hat{h}_{\theta_{l|k}}\}_{l=0}^N$. -/
  hθHat : Fin (N + 1) → Fin n_θ → ℝ
  /-- Predicted nominal state measurements $\{\hat{x}_{l|k}\}_{l=0}^{N_p}$ (Equation (27)). -/
  xHat : Fin (N_p + 1) → Fin n → ℝ
  /-- Predicted nominal control inputs $\{\hat{u}_{l|k}\}_{l=0}^{N_p-1}$ (Equation (27)). -/
  uHat : Fin N_p → Fin m → ℝ

/-- The online optimization objective function
$J_{\mathcal{T}}^F(\hat{\mathbb{X}}_{N|k}^F, k) + \sum_{l=0}^{N-1}
J_{\mathcal{S}}^F(\hat{\mathbb{X}}_{l|k}^F, v_{l|k})$
of the flexible tube dual adaptive MPC problem (Equation (43), `eq:FT_OptProb`), evaluated using
the separated stage cost $J_{\mathcal{S}}^F$ of Equation (39). -/
noncomputable def ftTotalCost {n m n_x n_θ τ n_w N N_p : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (lam_c : ℝ) (T k : ℕ) (r : ℕ → Fin n → ℝ)
    (γ : FTOptVariables n m n_x n_θ τ n_w N N_p) : ℝ :=
  terminalScalingBeta lam_c T (k + N) *
      ftSeparatedStageCost Q R K (r (k + N)) (γ.uBar (Fin.last N))
        (flexibleTubeSet H_x (r (k + N)) (γ.hxHat (Fin.last N))) (γ.uBar (Fin.last N)) +
    ∑ l : Fin N,
      ftSeparatedStageCost Q R K (r (k + l.val)) (γ.uBar l.castSucc)
        (flexibleTubeSet H_x (r (k + l.val)) (γ.hxHat l.castSucc)) (γ.v l.castSucc)

theorem ftTotalCost_def {n m n_x n_θ τ n_w N N_p : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (lam_c : ℝ) (T k : ℕ) (r : ℕ → Fin n → ℝ)
    (γ : FTOptVariables n m n_x n_θ τ n_w N N_p) :
    ftTotalCost Q R K H_x lam_c T k r γ =
      terminalScalingBeta lam_c T (k + N) *
          ftSeparatedStageCost Q R K (r (k + N)) (γ.uBar (Fin.last N))
            (flexibleTubeSet H_x (r (k + N)) (γ.hxHat (Fin.last N))) (γ.uBar (Fin.last N)) +
        ∑ l : Fin N,
          ftSeparatedStageCost Q R K (r (k + l.val)) (γ.uBar l.castSucc)
            (flexibleTubeSet H_x (r (k + l.val)) (γ.hxHat l.castSucc)) (γ.v l.castSucc) := by
  rfl

/-- Whenever $\lambda_c \ge 0$, the flexible tube objective `ftTotalCost` is nonnegative. -/
theorem ftTotalCost_nonneg {n m n_x n_θ τ n_w N N_p : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) {lam_c : ℝ} (hlam : 0 ≤ lam_c) (T k : ℕ)
    (r : ℕ → Fin n → ℝ) (γ : FTOptVariables n m n_x n_θ τ n_w N N_p) :
    0 ≤ ftTotalCost Q R K H_x lam_c T k r γ := by
  rw [ftTotalCost_def]
  exact add_nonneg
    (mul_nonneg (terminalScalingBeta_nonneg hlam T (k + N))
      (ftSeparatedStageCost_nonneg Q R K _ _ _ _))
    (Finset.sum_nonneg fun _ _ ↦ ftSeparatedStageCost_nonneg Q R K _ _ _ _)

/-- Under boundedness of $\hat{\mathbb{X}}_{l|k}^F$ and $\lambda_c \ge 0$, `ftTotalCost`
(Equations (39) and (43)) upper-bounds the coupled MPC objective of Equation (37)
(`main_ESM.tex:465`). -/
theorem mpcHorizonCost_le_ftTotalCost {n m n_x n_θ τ n_w N N_p : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) {lam_c : ℝ} (hlam : 0 ≤ lam_c) (T k : ℕ)
    (r : ℕ → Fin n → ℝ) (γ : FTOptVariables n m n_x n_θ τ n_w N N_p)
    (hbddQ : ∀ l : Fin (N + 1),
      BddAbove ((fun x ↦ vecInfNorm (Q *ᵥ (x - r (k + l.val)))) ''
        flexibleTubeSet H_x (r (k + l.val)) (γ.hxHat l)))
    (hbddR : ∀ (l : Fin (N + 1)) (v_l : Fin m → ℝ),
      BddAbove ((fun x ↦
        vecInfNorm (R *ᵥ (tubeControlLaw K (r (k + l.val)) v_l x - γ.uBar l))) ''
        flexibleTubeSet H_x (r (k + l.val)) (γ.hxHat l))) :
    mpcTerminalCost Q R K lam_c T N k (r (k + N)) (γ.uBar (Fin.last N))
        (flexibleTubeSet H_x (r (k + N)) (γ.hxHat (Fin.last N))) +
      ∑ l : Fin N,
        mpcStageCost Q R K (r (k + l.val)) (γ.uBar l.castSucc)
          (flexibleTubeSet H_x (r (k + l.val)) (γ.hxHat l.castSucc)) (γ.v l.castSucc) ≤
      ftTotalCost Q R K H_x lam_c T k r γ := by
  rw [ftTotalCost_def, mpcTerminalCost_def]
  refine add_le_add (mul_le_mul_of_nonneg_left
      (mpcStageCost_le_ftSeparatedStageCost Q R K (r (k + N)) (γ.uBar (Fin.last N))
        (γ.uBar (Fin.last N)) (hbddQ (Fin.last N)) (hbddR (Fin.last N) (γ.uBar (Fin.last N))))
      (terminalScalingBeta_nonneg hlam T (k + N)))
    (Finset.sum_le_sum fun l _ ↦
      mpcStageCost_le_ftSeparatedStageCost Q R K (r (k + l.val)) (γ.uBar l.castSucc)
        (γ.v l.castSucc) (hbddQ l.castSucc) (hbddR l.castSucc (γ.v l.castSucc)))

/-- Whenever $H_x.\mathrm{halfspacePolyhedron}\ \mathbf{1}$ is bounded and $\lambda_c \ge 0$,
`ftTotalCost` upper-bounds the coupled MPC objective of Equation (37). -/
theorem mpcHorizonCost_le_ftTotalCost_of_isBounded_base {n m n_x n_θ τ n_w N N_p : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    (hbdd : Bornology.IsBounded (H_x.halfspacePolyhedron (onesVec n_x)))
    {lam_c : ℝ} (hlam : 0 ≤ lam_c) (T k : ℕ) (r : ℕ → Fin n → ℝ)
    (γ : FTOptVariables n m n_x n_θ τ n_w N N_p) :
    mpcTerminalCost Q R K lam_c T N k (r (k + N)) (γ.uBar (Fin.last N))
        (flexibleTubeSet H_x (r (k + N)) (γ.hxHat (Fin.last N))) +
      ∑ l : Fin N,
        mpcStageCost Q R K (r (k + l.val)) (γ.uBar l.castSucc)
          (flexibleTubeSet H_x (r (k + l.val)) (γ.hxHat l.castSucc)) (γ.v l.castSucc) ≤
      ftTotalCost Q R K H_x lam_c T k r γ :=
  mpcHorizonCost_le_ftTotalCost Q R K H_x hlam T k r γ
    (fun l ↦ bddAbove_vecInfNorm_Q_of_isBounded Q (r (k + l.val))
      (isBounded_flexibleTubeSet_of_isBounded_base (r (k + l.val)) (γ.hxHat l) hbdd))
    (fun l v_l ↦ bddAbove_vecInfNorm_R_of_isBounded R K (r (k + l.val)) (γ.uBar l) v_l
      (isBounded_flexibleTubeSet_of_isBounded_base (r (k + l.val)) (γ.hxHat l) hbdd))

section FTOptProb

variable {n m p n_c n_x n_θ q_θ τ n_w N N_p : ℕ} (hNp : N_p ≤ N)
  (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
  (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
  (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
  (H_x : Matrix (Fin n_x) (Fin n) ℝ) (w_bar : Fin n_x → ℝ) (H_θ : Matrix (Fin n_θ) (Fin p) ℝ)
  (h_θ_k : Fin n_θ → ℝ) (vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ)
  (Λ₁ : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
  (Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
  (Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ) (Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
  (θ_bar_k : Fin p → ℝ) (x_hist : ℤ → Fin n → ℝ) (u_hist : ℤ → Fin m → ℝ) (lam_c : ℝ)
  (T k : ℕ) (x_k : Fin n → ℝ) (r : ℕ → Fin n → ℝ) (γ : FTOptVariables n m n_x n_θ τ n_w N N_p)

/-- Full constraint feasibility predicate for the flexible tube dual adaptive MPC online
optimization problem at time step $k$ (Equation (43), `eq:FT_OptProb`), requiring simultaneous
satisfaction of Equations (12), (19), (25), (27), (31), and (36) with
$\mathbb{W} = H_w.\mathrm{halfspacePolyhedron}\ h_w$. -/
def IsFeasibleFTOptProblem : Prop :=
  let x_comb := combinedPredState x_hist (extendFinState γ.xHat) (k : ℤ)
  let u_comb := combinedPredInput u_hist (extendFinInput γ.uHat) (k : ℤ)
  SatisfiesSetpointSubspace sys θ_bar_k N k r γ.uBar ∧
  SatisfiesFTRSTConstraints sys Z K H_x w_bar (vertexMap h_θ_k) Λ₁ Λ₂ k x_k r
    γ.hx (fun l : Fin N ↦ γ.v l.castSucc) ∧
  SatisfiesFTTerminalConstraints sys Z K H_x w_bar (vertexMap h_θ_k) Λ₁_N Λ₂_N
    (r (k + N)) (γ.hx (Fin.last N)) (γ.v (Fin.last N)) ∧
  SatisfiesPredictedMeasurements sys K θ_bar_k N_p k x_k r
    (fun l : Fin N_p ↦ γ.v ⟨l.val, by omega⟩) γ.xHat γ.uHat ∧
  SatisfiesEPPSDualHorizon hNp H_θ h_θ_k
    (fun l : Fin N_p ↦ predictedDeltaMatrix sys H_w x_comb u_comb τ ((l.val : ℤ) + 1))
    (fun l : Fin N_p ↦ predictedDeltaRHS sys H_w h_w x_comb u_comb τ ((l.val : ℤ) + 1))
    γ.Ψθ γ.ΨΔ γ.hθHat ∧
  SatisfiesFTPSTConstraints sys K H_x w_bar
    (fun l : Fin N ↦ vertexMap (γ.hθHat l.castSucc)) Λ₂ k x_k r
    γ.hxHat (fun l : Fin N ↦ γ.v l.castSucc)

theorem isFeasibleFTOptProblem_def :
    IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
      Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist k x_k r γ ↔
      let x_comb := combinedPredState x_hist (extendFinState γ.xHat) (k : ℤ)
      let u_comb := combinedPredInput u_hist (extendFinInput γ.uHat) (k : ℤ)
      SatisfiesSetpointSubspace sys θ_bar_k N k r γ.uBar ∧
      SatisfiesFTRSTConstraints sys Z K H_x w_bar (vertexMap h_θ_k) Λ₁ Λ₂ k x_k r
        γ.hx (fun l : Fin N ↦ γ.v l.castSucc) ∧
      SatisfiesFTTerminalConstraints sys Z K H_x w_bar (vertexMap h_θ_k) Λ₁_N Λ₂_N
        (r (k + N)) (γ.hx (Fin.last N)) (γ.v (Fin.last N)) ∧
      SatisfiesPredictedMeasurements sys K θ_bar_k N_p k x_k r
        (fun l : Fin N_p ↦ γ.v ⟨l.val, by omega⟩) γ.xHat γ.uHat ∧
      SatisfiesEPPSDualHorizon hNp H_θ h_θ_k
        (fun l : Fin N_p ↦ predictedDeltaMatrix sys H_w x_comb u_comb τ ((l.val : ℤ) + 1))
        (fun l : Fin N_p ↦ predictedDeltaRHS sys H_w h_w x_comb u_comb τ ((l.val : ℤ) + 1))
        γ.Ψθ γ.ΨΔ γ.hθHat ∧
      SatisfiesFTPSTConstraints sys K H_x w_bar
        (fun l : Fin N ↦ vertexMap (γ.hθHat l.castSucc)) Λ₂ k x_k r
        γ.hxHat (fun l : Fin N ↦ γ.v l.castSucc) := by rfl

/-- Optimality condition for the flexible tube dual adaptive MPC online optimization problem
(Equation (43), `eq:FT_OptProb`, solved at step 3 of Algorithm 2): $\gamma$ is feasible and
minimizes `ftTotalCost` among all feasible candidates $\gamma'$. -/
def IsOptimalFTOptProblem : Prop :=
  IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
    Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist k x_k r γ ∧
  ∀ γ' : FTOptVariables n m n_x n_θ τ n_w N N_p,
    IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
      Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist k x_k r γ' →
    ftTotalCost Q R K H_x lam_c T k r γ ≤ ftTotalCost Q R K H_x lam_c T k r γ'

theorem isOptimalFTOptProblem_def :
    IsOptimalFTOptProblem hNp sys Z H_w h_w Q R K H_x w_bar H_θ h_θ_k vertexMap
      Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist lam_c T k x_k r γ ↔
      IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
        Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist k x_k r γ ∧
      ∀ γ' : FTOptVariables n m n_x n_θ τ n_w N N_p,
        IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
          Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist k x_k r γ' →
        ftTotalCost Q R K H_x lam_c T k r γ ≤ ftTotalCost Q R K H_x lam_c T k r γ' := by rfl

end FTOptProb

/-- Every optimal flexible tube MPC decision variable bundle is feasible. -/
theorem IsOptimalFTOptProblem.to_isFeasible {n m p n_c n_x n_θ q_θ τ n_w N N_p : ℕ}
    {hNp : N_p ≤ N} {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {w_bar : Fin n_x → ℝ} {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ_k : Fin n_θ → ℝ}
    {vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ}
    {Λ₁ : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ}
    {Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ} {Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {θ_bar_k : Fin p → ℝ} {x_hist : ℤ → Fin n → ℝ} {u_hist : ℤ → Fin m → ℝ} {lam_c : ℝ}
    {T k : ℕ} {x_k : Fin n → ℝ} {r : ℕ → Fin n → ℝ} {γ : FTOptVariables n m n_x n_θ τ n_w N N_p}
    (hOpt : IsOptimalFTOptProblem hNp sys Z H_w h_w Q R K H_x w_bar H_θ h_θ_k vertexMap
      Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist lam_c T k x_k r γ) :
    IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
      Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist k x_k r γ := hOpt.1

/-- Control action $\hat{u}_{k,0}^* = K(x_k - r_k) + v_{0|k}^*$ applied to the plant at time step
$k$ by Algorithm 2 (`Alg:FT_DAMPC`, `main_ESM.tex:527`). -/
def ftAppliedControl {n m n_x n_θ τ n_w N N_p : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ) (r_k x_k : Fin n → ℝ)
    (γ : FTOptVariables n m n_x n_θ τ n_w N N_p) : Fin m → ℝ :=
  tubeControlLaw K r_k (γ.v 0) x_k

theorem ftAppliedControl_def {n m n_x n_θ τ n_w N N_p : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ) (r_k x_k : Fin n → ℝ)
    (γ : FTOptVariables n m n_x n_θ τ n_w N N_p) :
    ftAppliedControl K r_k x_k γ = tubeControlLaw K r_k (γ.v 0) x_k := by rfl

/-- Whenever $N_p \ge 1$ and $\gamma_k^F$ satisfies `IsFeasibleFTOptProblem`, `ftAppliedControl`
coincides with $\hat{u}_{0|k}$ of Equation (27) (`main_ESM.tex:527`). -/
theorem ftAppliedControl_eq_u_hat_zero {n m p n_c n_x n_θ q_θ τ n_w N N_p : ℕ}
    (hNp0 : 0 < N_p) (hNp : N_p ≤ N) {sys : UncertainLinearSystem n m p}
    {Z : StateInputConstraints n m n_c} {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ} {w_bar : Fin n_x → ℝ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ_k : Fin n_θ → ℝ}
    {vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ}
    {Λ₁ : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ}
    {Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ} {Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {θ_bar_k : Fin p → ℝ} {x_hist : ℤ → Fin n → ℝ} {u_hist : ℤ → Fin m → ℝ} {k : ℕ}
    {x_k : Fin n → ℝ} {r : ℕ → Fin n → ℝ} {γ : FTOptVariables n m n_x n_θ τ n_w N N_p}
    (hFeas : IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
      Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist k x_k r γ) :
    ftAppliedControl K (r k) x_k γ = γ.uHat ⟨0, hNp0⟩ := by
  have hPred := hFeas.2.2.2.1; rw [satisfiesPredictedMeasurements_def] at hPred
  rcases hPred with ⟨hx0, hu, _⟩
  rw [hu ⟨0, hNp0⟩, show (⟨0, hNp0⟩ : Fin N_p).castSucc = (0 : Fin (N_p + 1)) from rfl, hx0,
    show (⟨(⟨0, hNp0⟩ : Fin N_p).val, by omega⟩ : Fin (N + 1)) = 0 from rfl,
    Nat.add_zero, ftAppliedControl_def]

/-- One-step joint state-input constraint satisfaction and next-step flexible tube inclusion
derived from `SatisfiesFTRSTConstraints` (`ft_rst_sound`). -/
lemma ft_rst_one_step_of_constraints {n m p n_c n_x n_θ q_θ n_w N : ℕ} (hN : 0 < N)
    {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {w_bar : Fin n_x → ℝ} {H_θ : Matrix (Fin n_θ) (Fin p) ℝ}
    {h_θ_k : Fin n_θ → ℝ} {vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ}
    {Λ₁ : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ}
    {Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ} {k : ℕ} {x_k : Fin n → ℝ}
    {r : ℕ → Fin n → ℝ} {h_x : Fin (N + 1) → Fin n_x → ℝ} {v : Fin (N + 1) → Fin m → ℝ}
    (hw_bar : IsSupportBoundW (H_w.halfspacePolyhedron h_w) H_x w_bar)
    (hΛ₁ : ∀ l : Fin N, IsFeasibleFTConstraintMultiplier Z K H_x (Λ₁ l))
    (hΛ₂ : ∀ (l : Fin N) (i : Fin n_x),
      IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap h_θ_k) i (Λ₂ l i))
    (hΘ_hull : H_θ.halfspacePolyhedron h_θ_k ⊆ convexHull ℝ (Set.range (vertexMap h_θ_k)))
    (hRST : SatisfiesFTRSTConstraints sys Z K H_x w_bar (vertexMap h_θ_k) Λ₁ Λ₂ k x_k r
      h_x (fun l : Fin N ↦ v l.castSucc)) :
    (x_k, tubeControlLaw K (r k) (v 0) x_k) ∈ Z.carrier ∧
      ∀ θ_star ∈ H_θ.halfspacePolyhedron h_θ_k, ∀ w_k ∈ H_w.halfspacePolyhedron h_w,
        sys.step θ_star x_k (tubeControlLaw K (r k) (v 0) x_k) w_k ∈
          flexibleTubeSet H_x (r (k + 1)) (h_x ⟨1, by omega⟩) := by
  rw [isSupportBoundW_def] at hw_bar
  have hTube := ft_rst_sound hw_bar hΛ₁ hΛ₂ hΘ_hull hRST; rw [isRobustStateTube_def] at hTube
  let l0 : Fin N := ⟨0, hN⟩
  have hx0 : x_k ∈ flexibleTubeSet H_x (r (k + l0.val)) (h_x l0.castSucc) := by
    simpa [l0] using hTube.1
  have hZ := hTube.2.1 l0 x_k hx0; simp only [l0, Nat.add_zero] at hZ
  exact ⟨hZ, fun θ_star hθ w_k hw ↦ by simpa [l0] using hTube.2.2 l0 x_k hx0 θ_star hθ w_k hw⟩

/-- One-step soundness of Algorithm 2 (`Alg:FT_DAMPC`): if $N \ge 1$ and $\gamma_k^F$ is feasible
for Problem (43) at time step $k$, then $(x_k, \hat{u}_{k,0}^*) \in \mathbb{Z}$ (Equation (6))
and every successor state under $\theta^* \in \Theta_k$ and $w_k \in \mathbb{W}$ lies in
$\mathbb{X}_{1|k}^F$. -/
theorem ftAppliedControl_mem_constraints_of_feasible
    {n m p n_c n_x n_θ q_θ τ n_w N N_p : ℕ} (hN : 0 < N) (hNp : N_p ≤ N)
    {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {w_bar : Fin n_x → ℝ} {H_θ : Matrix (Fin n_θ) (Fin p) ℝ}
    {h_θ_k : Fin n_θ → ℝ} {vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ}
    {Λ₁ : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ}
    {Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ} {Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {θ_bar_k : Fin p → ℝ} {x_hist : ℤ → Fin n → ℝ} {u_hist : ℤ → Fin m → ℝ} {k : ℕ}
    {x_k : Fin n → ℝ} {r : ℕ → Fin n → ℝ} {γ : FTOptVariables n m n_x n_θ τ n_w N N_p}
    (hw_bar : IsSupportBoundW (H_w.halfspacePolyhedron h_w) H_x w_bar)
    (hΛ₁ : ∀ l : Fin N, IsFeasibleFTConstraintMultiplier Z K H_x (Λ₁ l))
    (hΛ₂ : ∀ (l : Fin N) (i : Fin n_x),
      IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap h_θ_k) i (Λ₂ l i))
    (hΘ_hull : H_θ.halfspacePolyhedron h_θ_k ⊆ convexHull ℝ (Set.range (vertexMap h_θ_k)))
    (hFeas : IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
      Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist k x_k r γ) :
    (x_k, ftAppliedControl K (r k) x_k γ) ∈ Z.carrier ∧
      ∀ θ_star ∈ H_θ.halfspacePolyhedron h_θ_k, ∀ w_k ∈ H_w.halfspacePolyhedron h_w,
        sys.step θ_star x_k (ftAppliedControl K (r k) x_k γ) w_k ∈
          flexibleTubeSet H_x (r (k + 1)) (γ.hx ⟨1, by omega⟩) :=
  ft_rst_one_step_of_constraints hN hw_bar hΛ₁ hΛ₂ hΘ_hull hFeas.2.1

/-! ### Section 5.1: Convexity Transfer, Equation (46), and Theorem 1 for Flexible Tubes -/

/-- Any affine propagation inequality of the form in Equations (19), (25), and (36) holding at all
vertices $\{\theta_k^j\}_{j=1}^{q_\theta}$ transfers to every parameter vector
$\theta \in \mathrm{co}\{\theta_k^1, \dots, \theta_k^{q_\theta}\}$. -/
theorem ft_propagation_ineq_of_mem_convexHull {n m p n_x q_θ : ℕ}
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (w_bar : Fin n_x → ℝ) (θ_vert : Fin q_θ → Fin p → ℝ)
    (Λ₂_i : Matrix (Fin (p + 1)) (Fin n_x) ℝ) (i : Fin n_x)
    (r_l r_next : Fin n → ℝ) (h_x_l h_x_next : Fin n_x → ℝ) (v_l : Fin m → ℝ)
    (hVerts : ∀ j : Fin q_θ,
      dotProduct (Matrix.vecMul (extParamVec (θ_vert j)) Λ₂_i) (h_x_l + H_x *ᵥ r_l) -
        (H_x *ᵥ r_next) i -
        (H_x *ᵥ (sys.systemB (θ_vert j) *ᵥ (K *ᵥ r_l - v_l))) i + w_bar i ≤ h_x_next i)
    {θ : Fin p → ℝ} (hθ : θ ∈ convexHull ℝ (Set.range θ_vert)) :
    dotProduct (Matrix.vecMul (extParamVec θ) Λ₂_i) (h_x_l + H_x *ᵥ r_l) -
      (H_x *ᵥ r_next) i -
      (H_x *ᵥ (sys.systemB θ *ᵥ (K *ᵥ r_l - v_l))) i + w_bar i ≤ h_x_next i := by
  let S : Set (Fin p → ℝ) :=
    {θ' | dotProduct (Matrix.vecMul (extParamVec θ') Λ₂_i) (h_x_l + H_x *ᵥ r_l) -
      (H_x *ᵥ r_next) i - (H_x *ᵥ (sys.systemB θ' *ᵥ (K *ᵥ r_l - v_l))) i +
      w_bar i ≤ h_x_next i}
  have hS_conv : Convex ℝ S := by
    intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
    change dotProduct (Matrix.vecMul (extParamVec (a • θ₁ + b • θ₂)) Λ₂_i) (h_x_l + H_x *ᵥ r_l) -
      (H_x *ᵥ r_next) i - (H_x *ᵥ (sys.systemB (a • θ₁ + b • θ₂) *ᵥ (K *ᵥ r_l - v_l))) i +
      w_bar i ≤ h_x_next i
    have h_ext : dotProduct (Matrix.vecMul (extParamVec (a • θ₁ + b • θ₂)) Λ₂_i)
        (h_x_l + H_x *ᵥ r_l) =
        a * dotProduct (Matrix.vecMul (extParamVec θ₁) Λ₂_i) (h_x_l + H_x *ᵥ r_l) +
          b * dotProduct (Matrix.vecMul (extParamVec θ₂) Λ₂_i) (h_x_l + H_x *ᵥ r_l) := by
      rw [extParamVec_affine_comb hab θ₁ θ₂, Matrix.add_vecMul, Matrix.smul_vecMul,
        Matrix.smul_vecMul, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
        smul_eq_mul]
    have hB_aff : sys.systemB (a • θ₁ + b • θ₂) *ᵥ (K *ᵥ r_l - v_l) =
        a • (sys.systemB θ₁ *ᵥ (K *ᵥ r_l - v_l)) + b • (sys.systemB θ₂ *ᵥ (K *ᵥ r_l - v_l)) := by
      have hs := fun θ ↦ sys.systemA_mulVec_add_systemB_mulVec θ 0 (K *ᵥ r_l - v_l)
      simp only [Matrix.mulVec_zero, zero_add] at hs
      rw [hs, hs, hs, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -((sys.B₀ *ᵥ (K *ᵥ r_l - v_l)) s) * hab
    have h_B : (H_x *ᵥ (sys.systemB (a • θ₁ + b • θ₂) *ᵥ (K *ᵥ r_l - v_l))) i =
        a * (H_x *ᵥ (sys.systemB θ₁ *ᵥ (K *ᵥ r_l - v_l))) i +
          b * (H_x *ᵥ (sys.systemB θ₂ *ᵥ (K *ᵥ r_l - v_l))) i := by
      rw [hB_aff, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [h_ext, h_B]
    have hadd := add_le_add (mul_le_mul_of_nonneg_left hθ₁ ha) (mul_le_mul_of_nonneg_left hθ₂ hb)
    linear_combination hadd + (h_x_next i + (H_x *ᵥ r_next) i - w_bar i) * hab
  exact convexHull_min (by rintro _ ⟨j, rfl⟩; exact hVerts j) hS_conv hθ

/-- Feasibility of the flexible-tube propagation Lagrange multiplier $\Lambda_2$ (Equation (21))
is preserved whenever the updated parameter vertices $\{\theta_{k+1}^j\}_{j=1}^{q_\theta}$ lie in
the convex hull of the previous vertices $\{\theta_k^j\}_{j=1}^{q_\theta}$. -/
theorem isFeasibleFTPropagationMultiplier_of_mem_convexHull {n m p n_x q_θ : ℕ}
    {sys : UncertainLinearSystem n m p} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {θ_vert θ_vert_next : Fin q_θ → Fin p → ℝ}
    {i : Fin n_x} {Λ₂ : Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    (hΛ₂ : IsFeasibleFTPropagationMultiplier sys K H_x θ_vert i Λ₂)
    (hsub : ∀ j : Fin q_θ, θ_vert_next j ∈ convexHull ℝ (Set.range θ_vert)) :
    IsFeasibleFTPropagationMultiplier sys K H_x θ_vert_next i Λ₂ :=
  hΛ₂.of_subset_convexHull hsub

/-- Every nonempty coordinate hyperbox `(hyperboxMatrix p).halfspacePolyhedron h` equals the convex
hull of its $2^p$ vertices `hyperboxVertices p h`. -/
theorem hyperboxVertices_eq_convexHull_of_nonempty (p : ℕ) (h : Fin (p + p) → ℝ)
    (hne : ((hyperboxMatrix p).halfspacePolyhedron h).Nonempty) :
    (hyperboxMatrix p).halfspacePolyhedron h = convexHull ℝ (Set.range (hyperboxVertices p h)) :=
  hyperboxMatrix_halfspacePolyhedron_eq_convexHull
    (hyperboxMatrix_halfspacePolyhedron_nonempty_iff.mp hne)

/-- Terminal flexible tube right-hand side shift
$h_{x_{N|k+1}} = h_{x_{N|k}} + H_x r_{k+N} - H_x r_{k+N+1}$ (Equation (46), `main_ESM.tex:573`),
which keeps $\mathbb{X}_{N|k+1}^F = \mathbb{X}_{N|k}^F$ invariant. -/
def ftTerminalRHSShift {n n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (h_x_N : Fin n_x → ℝ) (r_kN r_kN1 : Fin n → ℝ) : Fin n_x → ℝ :=
  h_x_N + H_x *ᵥ r_kN - H_x *ᵥ r_kN1

theorem ftTerminalRHSShift_def {n n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (h_x_N : Fin n_x → ℝ) (r_kN r_kN1 : Fin n → ℝ) :
    ftTerminalRHSShift H_x h_x_N r_kN r_kN1 = h_x_N + H_x *ᵥ r_kN - H_x *ᵥ r_kN1 := by
  rfl

@[simp]
theorem ftTerminalRHSShift_add_mulVec {n n_x : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (h_x_N : Fin n_x → ℝ) (r_kN r_kN1 : Fin n → ℝ) :
    ftTerminalRHSShift H_x h_x_N r_kN r_kN1 + H_x *ᵥ r_kN1 = h_x_N + H_x *ᵥ r_kN := by
  rw [ftTerminalRHSShift_def, sub_add_cancel]

/-- Under Equation (46) (`ftTerminalRHSShift`), $\mathbb{X}_{N|k+1}^F = \mathbb{X}_{N|k}^F$
(Section 5.1, `main_ESM.tex:571`). -/
theorem flexibleTubeSet_ftTerminalRHSShift_eq {n n_x : ℕ}
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (h_x_N : Fin n_x → ℝ) (r_kN r_kN1 : Fin n → ℝ) :
    flexibleTubeSet H_x r_kN1 (ftTerminalRHSShift H_x h_x_N r_kN r_kN1) =
      flexibleTubeSet H_x r_kN h_x_N := by
  ext x
  rw [mem_flexibleTubeSet_iff_mulVec_le, mem_flexibleTubeSet_iff_mulVec_le,
    ftTerminalRHSShift_add_mulVec]

/-- Shifted flexible tube hyperplane offset vectors $\{h_{x_{l|k+1}}\}_{l=0}^N$, using
Equation (46) (`ftTerminalRHSShift`) at $l = N$. -/
def shiftFTStateRHS {n n_x N : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (k : ℕ) (r : ℕ → Fin n → ℝ) (h_x : Fin (N + 1) → Fin n_x → ℝ)
    (l : Fin (N + 1)) : Fin n_x → ℝ :=
  if h : l.val < N then h_x ⟨l.val + 1, by omega⟩
  else ftTerminalRHSShift H_x (h_x (Fin.last N)) (r (k + N)) (r (k + 1 + N))

theorem shiftFTStateRHS_def {n n_x N : ℕ} (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (k : ℕ) (r : ℕ → Fin n → ℝ) (h_x : Fin (N + 1) → Fin n_x → ℝ) :
    shiftFTStateRHS H_x k r h_x = fun l ↦
      if h : l.val < N then h_x ⟨l.val + 1, by omega⟩
      else ftTerminalRHSShift H_x (h_x (Fin.last N)) (r (k + N)) (r (k + 1 + N)) := by rfl

/-- Shifted flexible tube feedforward offsets $\{v_{l|k+1}\}_{l=0}^N$, adjusting $v_{N|k+1}$
by $K(r_{k+1+N} - r_{k+N})$ so the terminal control law matches $K(x - r_{k+N}) + v_{N|k}$
for arbitrary time-varying references (`main_ESM.tex:566`). -/
def shiftFTFeedforward {n m N : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) (r : ℕ → Fin n → ℝ) (v : Fin (N + 1) → Fin m → ℝ)
    (l : Fin (N + 1)) : Fin m → ℝ :=
  if h : l.val < N then v ⟨l.val + 1, by omega⟩
  else v (Fin.last N) + K *ᵥ (r (k + 1 + N) - r (k + N))

theorem shiftFTFeedforward_def {n m N : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) (r : ℕ → Fin n → ℝ) (v : Fin (N + 1) → Fin m → ℝ) :
    shiftFTFeedforward K k r v = fun l ↦
      if h : l.val < N then v ⟨l.val + 1, by omega⟩
      else v (Fin.last N) + K *ᵥ (r (k + 1 + N) - r (k + N)) := by rfl

/-- Shifted flexible tube optimization candidate $\gamma_{k+1}^F$ at time step $k + 1$ constructed
from a feasible solution $\gamma_k^F$ at time step $k$ (Section 5.1, `main_ESM.tex:563–575` and
Equation (46)). -/
def shiftFTOptVariables {n m p n_x n_θ τ n_w N N_p : ℕ} (hNp : N_p ≤ N)
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (k : ℕ) (x_next : Fin n → ℝ) (θ_bar_next : Fin p → ℝ)
    (h_θ_next : Fin n_θ → ℝ) (r : ℕ → Fin n → ℝ) (u_bar_next : Fin (N + 1) → Fin m → ℝ)
    (γ : FTOptVariables n m n_x n_θ τ n_w N N_p) : FTOptVariables n m n_x n_θ τ n_w N N_p :=
  let h_x_next := shiftFTStateRHS H_x k r γ.hx
  let v_next := shiftFTFeedforward K k r γ.v
  let v_pred : Fin N_p → Fin m → ℝ := fun l ↦ v_next ⟨l.val, by omega⟩
  { hx := h_x_next, hxHat := h_x_next, uBar := u_bar_next, v := v_next
    Ψθ := fun _ ↦ 1, ΨΔ := fun _ ↦ 0, hθHat := fun _ ↦ h_θ_next
    xHat := predictedStateRollout sys K θ_bar_next N_p (k + 1) x_next r v_pred
    uHat := predictedInputRollout sys K θ_bar_next N_p (k + 1) x_next r v_pred }

/-- Shifted offline constraint Lagrange multipliers $\Lambda_{1,l|k+1}^F$ at time step $k + 1$. -/
def shiftFTLambda1 {n_c n_x N : ℕ} (Λ₁ : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
    (Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ) (l : Fin N) : Matrix (Fin n_c) (Fin n_x) ℝ :=
  if h : l.val + 1 < N then Λ₁ ⟨l.val + 1, h⟩ else Λ₁_N

/-- Shifted offline propagation Lagrange multipliers $\Lambda_{2,l|k+1}^{F,i}$ at time step
$k + 1$. -/
def shiftFTLambda2 {p n_x N : ℕ} (Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
    (Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
    (l : Fin N) (i : Fin n_x) : Matrix (Fin (p + 1)) (Fin n_x) ℝ :=
  if h : l.val + 1 < N then Λ₂ ⟨l.val + 1, h⟩ i else Λ₂_N i

section FTOptHist

variable {n m p n_c n_x n_θ q_θ τ n_w N N_p : ℕ} {hNp : N_p ≤ N}
  {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
  {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ}
  {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
  {H_x : Matrix (Fin n_x) (Fin n) ℝ} {w_bar : Fin n_x → ℝ} {H_θ : Matrix (Fin n_θ) (Fin p) ℝ}
  {h_θ_k : Fin n_θ → ℝ} {vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ}
  {Λ₁ : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ}
  {Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
  {Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ} {Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
  {θ_bar_k : Fin p → ℝ} {x_hist x_hist' : ℤ → Fin n → ℝ} {u_hist u_hist' : ℤ → Fin m → ℝ}
  {lam_c : ℝ} {T k : ℕ} {x_k : Fin n → ℝ} {r : ℕ → Fin n → ℝ}
  {γ : FTOptVariables n m n_x n_θ τ n_w N N_p}

/-- Transport of `IsFeasibleFTOptProblem` along any history agreement strictly before time $k$. -/
theorem isFeasibleFTOptProblem_congr_hist
    (hx : ∀ t : ℤ, t < (k : ℤ) → x_hist t = x_hist' t)
    (hu : ∀ t : ℤ, t < (k : ℤ) → u_hist t = u_hist' t) :
    IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
        Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist k x_k r γ ↔
      IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
        Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist' u_hist' k x_k r γ := by
  have hx_eq := combinedPredState_eq_of_lt (extendFinState γ.xHat) k hx
  have hu_eq := combinedPredInput_eq_of_lt (extendFinInput γ.uHat) k hu
  simp only [isFeasibleFTOptProblem_def, hx_eq, hu_eq]

/-- Evaluating `IsFeasibleFTOptProblem` on `causalHistory` truncated at $k$ is equivalent to
evaluating it on the untruncated history `(x_hist, u_hist)`. -/
theorem isFeasibleFTOptProblem_causalHistory_iff :
    IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
        Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k (causalHistory x_hist k) (causalHistory u_hist k) k x_k r γ ↔
      IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
        Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist k x_k r γ :=
  isFeasibleFTOptProblem_congr_hist
    (fun _ ht ↦ causalHistory_of_lt x_hist k ht) (fun _ ht ↦ causalHistory_of_lt u_hist k ht)

/-- Transport of `IsOptimalFTOptProblem` along any history agreement strictly before time $k$. -/
theorem isOptimalFTOptProblem_congr_hist
    (hx : ∀ t : ℤ, t < (k : ℤ) → x_hist t = x_hist' t)
    (hu : ∀ t : ℤ, t < (k : ℤ) → u_hist t = u_hist' t) :
    IsOptimalFTOptProblem hNp sys Z H_w h_w Q R K H_x w_bar H_θ h_θ_k vertexMap
        Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist lam_c T k x_k r γ ↔
      IsOptimalFTOptProblem hNp sys Z H_w h_w Q R K H_x w_bar H_θ h_θ_k vertexMap
        Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist' u_hist' lam_c T k x_k r γ := by
  simp only [isOptimalFTOptProblem_def, isFeasibleFTOptProblem_congr_hist hx hu]

/-- Evaluating `IsOptimalFTOptProblem` on `causalHistory` truncated at $k$ is equivalent to
evaluating it on the untruncated history `(x_hist, u_hist)`. -/
theorem isOptimalFTOptProblem_causalHistory_iff :
    IsOptimalFTOptProblem hNp sys Z H_w h_w Q R K H_x w_bar H_θ h_θ_k vertexMap
        Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k (causalHistory x_hist k) (causalHistory u_hist k)
        lam_c T k x_k r γ ↔
      IsOptimalFTOptProblem hNp sys Z H_w h_w Q R K H_x w_bar H_θ h_θ_k vertexMap
        Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist lam_c T k x_k r γ :=
  isOptimalFTOptProblem_congr_hist
    (fun _ ht ↦ causalHistory_of_lt x_hist k ht) (fun _ ht ↦ causalHistory_of_lt u_hist k ht)

end FTOptHist

/-- Shifted robust state tube, terminal, and predicted state tube constraint propagation for
flexible tubes (Section 5.1, Equation (46)). -/
lemma ft_shifted_rst_terminal_pst
    {n m p n_c n_x n_θ q_θ N : ℕ} (hN : 0 < N)
    {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ} {w_bar : Fin n_x → ℝ}
    {h_θ_k h_θ_next : Fin n_θ → ℝ} {vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ}
    {Λ₁ : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ}
    {Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ} {Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {k : ℕ} {x_k x_next : Fin n → ℝ} {r : ℕ → Fin n → ℝ}
    {h_x : Fin (N + 1) → Fin n_x → ℝ} {v : Fin (N + 1) → Fin m → ℝ}
    (hRST : SatisfiesFTRSTConstraints sys Z K H_x w_bar (vertexMap h_θ_k) Λ₁ Λ₂ k x_k r
      h_x (fun l : Fin N ↦ v l.castSucc))
    (hTerm : SatisfiesFTTerminalConstraints sys Z K H_x w_bar (vertexMap h_θ_k) Λ₁_N Λ₂_N
      (r (k + N)) (h_x (Fin.last N)) (v (Fin.last N)))
    (hx_next : x_next ∈ flexibleTubeSet H_x (r (k + 1)) (h_x ⟨1, by omega⟩))
    (hVert_sub : ∀ j : Fin q_θ,
      vertexMap h_θ_next j ∈ convexHull ℝ (Set.range (vertexMap h_θ_k))) :
    let h_x_next := shiftFTStateRHS H_x k r h_x
    let v_next := shiftFTFeedforward K k r v
    SatisfiesFTRSTConstraints sys Z K H_x w_bar (vertexMap h_θ_next)
      (shiftFTLambda1 Λ₁ Λ₁_N) (shiftFTLambda2 Λ₂ Λ₂_N) (k + 1) x_next r
      h_x_next (fun l : Fin N ↦ v_next l.castSucc) ∧
    SatisfiesFTTerminalConstraints sys Z K H_x w_bar (vertexMap h_θ_next)
      Λ₁_N Λ₂_N (r (k + 1 + N)) (h_x_next (Fin.last N)) (v_next (Fin.last N)) ∧
    SatisfiesFTPSTConstraints sys K H_x w_bar
      (fun _ : Fin N ↦ vertexMap h_θ_next) (shiftFTLambda2 Λ₂ Λ₂_N) (k + 1) x_next r
      h_x_next (fun l : Fin N ↦ v_next l.castSucc) := by
  rw [satisfiesFTRSTConstraints_def] at hRST; rw [satisfiesFTTerminalConstraints_def] at hTerm
  rcases hRST with ⟨h19a, _, h19c⟩; rcases hTerm with ⟨h25a, h25b⟩
  set h_x_next := shiftFTStateRHS H_x k r h_x; set v_next := shiftFTFeedforward K k r v
  have h_succ_eq : ∀ l : Fin N, ¬(l.val + 1 < N) →
      (⟨l.val + 1, by omega⟩ : Fin (N + 1)) = Fin.last N := fun l _ ↦ Fin.ext (by simp; omega)
  have h_term_j := fun i j ↦ ft_propagation_ineq_of_mem_convexHull sys K H_x w_bar
    (vertexMap h_θ_k) (Λ₂_N i) i (r (k + N)) (r (k + N)) (h_x (Fin.last N)) (h_x (Fin.last N))
    (v (Fin.last N)) (h25b i) (hVert_sub j)
  have h19b' : H_x *ᵥ (x_next - r (k + 1)) ≤ h_x_next 0 := by
    rw [show h_x_next 0 = h_x ⟨1, by omega⟩ from dite_eq_left hN]
    exact (mem_flexibleTubeSet_iff H_x (r (k + 1)) (h_x ⟨1, by omega⟩) x_next).mp hx_next
  have h19a' : ∀ l : Fin N, shiftFTLambda1 Λ₁ Λ₁_N l *ᵥ
      (h_x_next l.castSucc + H_x *ᵥ r (k + 1 + l.val)) +
      Z.G *ᵥ (v_next l.castSucc - K *ᵥ r (k + 1 + l.val)) ≤ onesVec n_c := fun l ↦ by
    by_cases h1 : l.val + 1 < N
    · let l' : Fin N := ⟨l.val + 1, h1⟩
      rw [show shiftFTLambda1 Λ₁ Λ₁_N l = Λ₁ l' from dite_eq_left h1,
        show h_x_next l.castSucc = h_x l'.castSucc from dite_eq_left l.isLt,
        show v_next l.castSucc = v l'.castSucc from dite_eq_left l.isLt,
        show k + 1 + l.val = k + l'.val by dsimp [l']; omega]; exact h19a l'
    · have hl := h_succ_eq l h1
      rw [show shiftFTLambda1 Λ₁ Λ₁_N l = Λ₁_N from dite_eq_right h1,
        show h_x_next l.castSucc =
          h_x (Fin.last N) from (dite_eq_left l.isLt).trans (congrArg h_x hl),
        show v_next l.castSucc = v (Fin.last N) from (dite_eq_left l.isLt).trans (congrArg v hl),
        show k + 1 + l.val = k + N by omega]; exact h25a
  have h19c' : ∀ (l : Fin N) (i : Fin n_x) (j : Fin q_θ),
      dotProduct (Matrix.vecMul (extParamVec (vertexMap h_θ_next j))
          (shiftFTLambda2 Λ₂ Λ₂_N l i)) (h_x_next l.castSucc + H_x *ᵥ r (k + 1 + l.val)) -
        (H_x *ᵥ r (k + 1 + l.val + 1)) i - (H_x *ᵥ (sys.systemB (vertexMap h_θ_next j) *ᵥ
          (K *ᵥ r (k + 1 + l.val) - v_next l.castSucc))) i + w_bar i ≤ h_x_next l.succ i := by
    intro l i j; by_cases h1 : l.val + 1 < N
    · let l' : Fin N := ⟨l.val + 1, h1⟩
      rw [show shiftFTLambda2 Λ₂ Λ₂_N l i = Λ₂ l' i from dite_eq_left h1,
        show h_x_next l.castSucc = h_x l'.castSucc from dite_eq_left l.isLt,
        show h_x_next l.succ = h_x l'.succ from dite_eq_left h1,
        show v_next l.castSucc = v l'.castSucc from dite_eq_left l.isLt,
        show k + 1 + l.val = k + l'.val by dsimp [l']; omega]
      exact ft_propagation_ineq_of_mem_convexHull sys K H_x w_bar (vertexMap h_θ_k) (Λ₂ l' i) i
        (r (k + l'.val)) (r (k + l'.val + 1)) (h_x l'.castSucc) (h_x l'.succ) (v l'.castSucc)
        (h19c l' i) (hVert_sub j)
    · have hl := h_succ_eq l h1
      rw [show shiftFTLambda2 Λ₂ Λ₂_N l i = Λ₂_N i from dite_eq_right h1,
        show h_x_next l.castSucc =
          h_x (Fin.last N) from (dite_eq_left l.isLt).trans (congrArg h_x hl),
        show h_x_next l.succ = ftTerminalRHSShift H_x (h_x (Fin.last N)) (r (k + N))
          (r (k + 1 + N)) from dite_eq_right h1,
        show v_next l.castSucc = v (Fin.last N) from (dite_eq_left l.isLt).trans (congrArg v hl),
        show k + 1 + l.val + 1 = k + 1 + N by omega, show k + 1 + l.val = k + N by omega,
        ftTerminalRHSShift_def]
      have htj := h_term_j i j; simp only [Pi.sub_apply, Pi.add_apply] at htj ⊢; linarith
  have hTerm' : SatisfiesFTTerminalConstraints sys Z K H_x w_bar (vertexMap h_θ_next)
      Λ₁_N Λ₂_N (r (k + 1 + N)) (h_x_next (Fin.last N)) (v_next (Fin.last N)) := by
    rw [satisfiesFTTerminalConstraints_def,
      show h_x_next (Fin.last N) = ftTerminalRHSShift H_x (h_x (Fin.last N)) (r (k + N))
        (r (k + 1 + N)) from dite_eq_right (Nat.lt_irrefl N),
      show v_next (Fin.last N) = v (Fin.last N) + K *ᵥ (r (k + 1 + N) - r (k + N)) from
        dite_eq_right (Nat.lt_irrefl N), ftTerminalRHSShift_add_mulVec]
    have hv1 : v (Fin.last N) + K *ᵥ (r (k + 1 + N) - r (k + N)) - K *ᵥ r (k + 1 + N) =
        v (Fin.last N) - K *ᵥ r (k + N) := by
      ext s; simp only [Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]; ring
    have hv2 : K *ᵥ r (k + 1 + N) - (v (Fin.last N) + K *ᵥ (r (k + 1 + N) - r (k + N))) =
        K *ᵥ r (k + N) - v (Fin.last N) := by
      ext s; simp only [Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]; ring
    refine ⟨by rw [hv1]; exact h25a, fun i j ↦ ?_⟩
    rw [hv2, ftTerminalRHSShift_def]
    have htj := h_term_j i j; simp only [Pi.sub_apply, Pi.add_apply] at htj ⊢; linarith
  exact ⟨by rw [satisfiesFTRSTConstraints_def]; exact ⟨h19a', h19b', h19c'⟩, hTerm',
    by rw [satisfiesFTPSTConstraints_def]; exact ⟨h19b', h19c'⟩⟩

/-- **Single-Step Recursive Feasibility for Flexible Tubes** (Theorem 1, FT case, Section 5.1,
`main_ESM.tex:556–578`): If Problem (43) (`IsFeasibleFTOptProblem`) is feasible at time step $k$,
$x_{k+1} \in \mathbb{X}_{1|k}^F$, the updated parameter vertices `vertexMap h_θ_next` lie in
$\mathrm{co}(\mathrm{range}(\mathrm{vertexMap}\ h_{\theta_k}))$, and `u_bar_next` satisfies
Equation (12) at $\bar{\theta}_{k+1}$, then `shiftFTOptVariables` is feasible at $k + 1$. -/
theorem ft_step_recursive_feasibility {n m p n_c n_x n_θ q_θ τ n_w N N_p : ℕ} (hN : 0 < N)
    (hNp : N_p ≤ N) {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {w_bar : Fin n_x → ℝ} {H_θ : Matrix (Fin n_θ) (Fin p) ℝ}
    {h_θ_k h_θ_next : Fin n_θ → ℝ} {vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ}
    {Λ₁ : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ}
    {Λ₂ : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ} {Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {θ_bar_k θ_bar_next : Fin p → ℝ} {x_hist x_hist_next : ℤ → Fin n → ℝ}
    {u_hist u_hist_next : ℤ → Fin m → ℝ} {k : ℕ} {x_k x_next : Fin n → ℝ}
    {r : ℕ → Fin n → ℝ} {u_bar_next : Fin (N + 1) → Fin m → ℝ}
    {γ : FTOptVariables n m n_x n_θ τ n_w N N_p}
    (hFeas : IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_k vertexMap
      Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar_k x_hist u_hist k x_k r γ)
    (hx_next : x_next ∈ flexibleTubeSet H_x (r (k + 1)) (γ.hx ⟨1, by omega⟩))
    (hVert_sub : ∀ j : Fin q_θ, vertexMap h_θ_next j ∈ convexHull ℝ (Set.range (vertexMap h_θ_k)))
    (hu_bar_next : SatisfiesSetpointSubspace sys θ_bar_next N (k + 1) r u_bar_next) :
    IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ_next vertexMap
      (shiftFTLambda1 Λ₁ Λ₁_N) (shiftFTLambda2 Λ₂ Λ₂_N) Λ₁_N Λ₂_N
      θ_bar_next x_hist_next u_hist_next (k + 1) x_next r
      (shiftFTOptVariables hNp sys K H_x k x_next θ_bar_next h_θ_next r u_bar_next γ) := by
  rcases hFeas with ⟨_, hRST, hTerm, _, _, _⟩
  rcases ft_shifted_rst_terminal_pst hN hRST hTerm hx_next hVert_sub with ⟨hRST', hTerm', hPST'⟩
  exact ⟨hu_bar_next, hRST', hTerm',
    satisfiesPredictedMeasurements_rollout sys K θ_bar_next N_p (k + 1) x_next r _,
    satisfiesEPPSDualHorizon_const hNp H_θ h_θ_next _ _, hPST'⟩

/-- Agreement between an inductively spliced state history sequence `x_hist_seq` and the full
closed-loop trajectory `closedLoopStateTrajectory x_pre x_seq` at all times $t \le k$. -/
lemma closedLoop_x_hist_agree {n : ℕ} (x_pre : ℤ → Fin n → ℝ) (x₀ : Fin n → ℝ)
    (x_hist_seq : ℕ → ℤ → Fin n → ℝ) (hx0 : x_hist_seq 0 = fun t ↦ if t = 0 then x₀ else x_pre t)
    (hx_succ : ∀ k : ℕ, x_hist_seq (k + 1) = fun t ↦
      if t = ((k + 1 : ℕ) : ℤ) then x_hist_seq (k + 1) ((k + 1 : ℕ) : ℤ) else x_hist_seq k t) :
    let x_seq : ℕ → Fin n → ℝ := fun k ↦ x_hist_seq k (k : ℤ)
    x_seq 0 = x₀ ∧ ∀ k : ℕ, ∀ t : ℤ, t ≤ (k : ℤ) →
      x_hist_seq k t = closedLoopStateTrajectory x_pre x_seq t := by
  intro x_seq; refine ⟨by simp [x_seq, hx0], fun k ↦ ?_⟩; induction k with
  | zero => intro t ht; rcases eq_or_lt_of_le ht with rfl | hlt
            · exact (closedLoopStateTrajectory_nat x_pre x_seq 0).symm
            · rw [hx0]; exact (ite_eq_right (ne_of_lt hlt)).trans
                (closedLoopStateTrajectory_of_lt_zero x_pre x_seq hlt).symm
  | succ k ih => intro t ht; rcases eq_or_lt_of_le ht with rfl | hlt
                 · exact (closedLoopStateTrajectory_nat x_pre x_seq (k + 1)).symm
                 · rw [hx_succ k]; exact (ite_eq_right (by omega)).trans (ih t (by omega))

/-- Agreement between an inductively spliced input history sequence `u_hist_seq` and the full
closed-loop input trajectory `closedLoopInputTrajectory u_pre u_seq` at all times $t < k$. -/
lemma closedLoop_u_hist_agree {m : ℕ} (u_pre : ℤ → Fin m → ℝ) (u_seq : ℕ → Fin m → ℝ)
    (u_hist_seq : ℕ → ℤ → Fin m → ℝ) (hu0 : u_hist_seq 0 = u_pre)
    (hu_succ : ∀ k : ℕ, u_hist_seq (k + 1) =
      fun t ↦ if t = (k : ℤ) then u_seq k else u_hist_seq k t) :
    ∀ k : ℕ, ∀ t : ℤ, t < (k : ℤ) →
      u_hist_seq k t = closedLoopInputTrajectory u_pre u_seq t := by
  intro k; induction k with
  | zero => intro t ht; rw [hu0]; exact (closedLoopInputTrajectory_of_lt_zero u_pre u_seq ht).symm
  | succ k ih => intro t ht; rcases eq_or_lt_of_le (show t ≤ (k : ℤ) by omega) with rfl | hlt
                 · rw [hu_succ k]; exact (ite_eq_left rfl).trans
                     (closedLoopInputTrajectory_nat u_pre u_seq k).symm
                 · rw [hu_succ k]; exact (ite_eq_right (ne_of_lt hlt)).trans (ih t hlt)

/-- Window-bounded closed-loop plant dynamics for $i \ge 1 - \tau$ combining pre-initial history
`hdyn_pre` ($i < 0$) and closed-loop steps `hx_step` ($i \ge 0$). -/
lemma closedLoop_dyn_full {n m p n_w : ℕ} (sys : UncertainLinearSystem n m p)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ) (τ : ℕ) (θ_star : Fin p → ℝ)
    (x_pre : ℤ → Fin n → ℝ) (u_pre : ℤ → Fin m → ℝ) (x_seq : ℕ → Fin n → ℝ)
    (u_seq : ℕ → Fin m → ℝ) (w_seq : ℕ → Fin n → ℝ) (x₀ : Fin n → ℝ) (hx0 : x_seq 0 = x₀)
    (hw_mem : ∀ k : ℕ, w_seq k ∈ H_w.halfspacePolyhedron h_w)
    (hdyn_pre : ∀ i : ℤ, 1 - (τ : ℤ) ≤ i → i < 0 → ∃ w_i ∈ H_w.halfspacePolyhedron h_w,
      (if i + 1 = 0 then x₀ else x_pre (i + 1)) = sys.step θ_star (x_pre i) (u_pre i) w_i)
    (hx_step : ∀ k : ℕ, x_seq (k + 1) = sys.step θ_star (x_seq k) (u_seq k) (w_seq k)) :
    ∀ i : ℤ, 1 - (τ : ℤ) ≤ i → ∃ w_i ∈ H_w.halfspacePolyhedron h_w,
      closedLoopStateTrajectory x_pre x_seq (i + 1) = sys.step θ_star
        (closedLoopStateTrajectory x_pre x_seq i)
          (closedLoopInputTrajectory u_pre u_seq i) w_i := by
  intro i hi; by_cases hi0 : i < 0
  · obtain ⟨w_i, hw_i, hstep⟩ := hdyn_pre i hi hi0; refine ⟨w_i, hw_i, ?_⟩
    rw [closedLoopStateTrajectory_of_lt_zero _ _ hi0, closedLoopInputTrajectory_of_lt_zero _ _ hi0]
    by_cases hi1 : i + 1 = 0
    · rw [hi1, show closedLoopStateTrajectory x_pre x_seq 0 = x₀ from
        (closedLoopStateTrajectory_nat x_pre x_seq 0).trans hx0]; simpa [hi1] using hstep
    · rw [closedLoopStateTrajectory_of_lt_zero _ _ (by omega)]; simpa [hi1] using hstep
  · have hi_eq : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg (le_of_not_gt hi0)
    have hi1_eq : ((i.toNat + 1 : ℕ) : ℤ) = i + 1 := by omega
    refine ⟨w_seq i.toNat, hw_mem i.toNat, ?_⟩
    rw [← hi1_eq, closedLoopStateTrajectory_nat, ← hi_eq, closedLoopStateTrajectory_nat,
      closedLoopInputTrajectory_nat]; exact hx_step i.toNat

/-- Single-step row-wise set-membership LP update and convex-hull vertex inclusion step for
flexible tubes. -/
lemma ft_sm_lp_and_hull_step {n m p n_θ q_θ n_w : ℕ}
    (sys : UncertainLinearSystem n m p) (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ)
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ)
    (hVertexHull : ∀ h : Fin n_θ → ℝ, (H_θ.halfspacePolyhedron h).Nonempty →
      H_θ.halfspacePolyhedron h = convexHull ℝ (Set.range (vertexMap h)))
    (τ : ℕ) (θ_star : Fin p → ℝ) (x_full : ℤ → Fin n → ℝ) (u_full : ℤ → Fin m → ℝ)
    (hdyn_full : ∀ i : ℤ, 1 - (τ : ℤ) ≤ i → ∃ w_i ∈ H_w.halfspacePolyhedron h_w,
      x_full (i + 1) = sys.step θ_star (x_full i) (u_full i) w_i)
    (k : ℕ) (h_θ_k : Fin n_θ → ℝ) (x_hist_next : ℤ → Fin n → ℝ) (u_hist_next : ℤ → Fin m → ℝ)
    (hx_agree : ∀ t : ℤ, t ≤ ((k + 1 : ℕ) : ℤ) → x_hist_next t = x_full t)
    (hu_agree : ∀ t : ℤ, t < ((k + 1 : ℕ) : ℤ) → u_hist_next t = u_full t)
    (hθ_k : θ_star ∈ H_θ.halfspacePolyhedron h_θ_k) :
    let h_θ_next :=
      smRowwiseLPUpdate sys (H_w.halfspacePolyhedron h_w) H_θ h_θ_k x_hist_next u_hist_next τ k
    IsRowwiseSetMembershipLPUpdate sys (H_w.halfspacePolyhedron h_w) H_θ h_θ_k
        x_full u_full τ k h_θ_next ∧ h_θ_next ≤ h_θ_k ∧ θ_star ∈ H_θ.halfspacePolyhedron h_θ_next ∧
      (∀ j : Fin q_θ, vertexMap h_θ_next j ∈ convexHull ℝ (Set.range (vertexMap h_θ_k))) ∧
      (H_θ.halfspacePolyhedron h_θ_next ⊆ convexHull ℝ (Set.range (vertexMap h_θ_next))) := by
  intro h_θ_next
  have h_lp_eq := smRowwiseLPUpdate_eq_of_hist_eq sys (H_w.halfspacePolyhedron h_w) H_θ h_θ_k
    τ k hx_agree (fun t ht ↦ hu_agree t (by omega))
  have hΔ_k1 := true_param_mem_nonFalsifiedSet_of_ge sys (H_w.halfspacePolyhedron h_w)
    x_full u_full τ θ_star hdyn_full k
  have hrow_k : IsRowwiseSetMembershipLPUpdate sys (H_w.halfspacePolyhedron h_w) H_θ h_θ_k
      x_full u_full τ k h_θ_next := by
    dsimp only [h_θ_next]; rw [h_lp_eq]; exact smRowwiseLPUpdate_isRowwise ⟨θ_star, hθ_k, hΔ_k1⟩
  have hsub_k := rowwiseLPUpdate_subset_of_isRowwise hrow_k
  have hθ_next : θ_star ∈ H_θ.halfspacePolyhedron h_θ_next := hsub_k.1 ⟨hθ_k, hΔ_k1⟩
  have hVert_sub : ∀ j : Fin q_θ,
      vertexMap h_θ_next j ∈ convexHull ℝ (Set.range (vertexMap h_θ_k)) := fun j ↦ by
    rw [← hVertexHull h_θ_k ⟨θ_star, hθ_k⟩]; apply halfspacePolyhedron_mono hsub_k.2.1
    rw [hVertexHull h_θ_next ⟨θ_star, hθ_next⟩]; exact subset_convexHull ℝ _ ⟨j, rfl⟩
  exact ⟨hrow_k, hsub_k.2.1, hθ_next, hVert_sub, le_of_eq (hVertexHull h_θ_next ⟨θ_star, hθ_next⟩)⟩

/-- Common closed-loop step invariants shared across exact and Remark 3 approximate flexible tube
dual adaptive MPC trajectories at time step $k$ (Theorem 1, Section 5.1). -/
def IsFTClosedLoopCommon {n m p n_c n_x n_θ q_θ n_w N : ℕ} (τ : ℕ)
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (H_θ : Matrix (Fin n_θ) (Fin p) ℝ)
    (vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ)
    (Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ) (μ_lms lam_c : ℝ)
    (θ_star : Fin p → ℝ) (w_seq : ℕ → Fin n → ℝ) (x_full : ℤ → Fin n → ℝ)
    (u_full : ℤ → Fin m → ℝ) (x_seq : ℕ → Fin n → ℝ) (u_seq : ℕ → Fin m → ℝ)
    (h_θ_seq : ℕ → Fin n_θ → ℝ) (θ_bar_seq : ℕ → Fin p → ℝ)
    (Λ₁_seq : ℕ → Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
    (Λ₂_seq : ℕ → Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ) (k : ℕ) : Prop :=
  x_seq (k + 1) = sys.step θ_star (x_seq k) (u_seq k) (w_seq k) ∧
  IsRowwiseSetMembershipLPUpdate sys (H_w.halfspacePolyhedron h_w) H_θ (h_θ_seq k)
    x_full u_full τ k (h_θ_seq (k + 1)) ∧
  h_θ_seq (k + 1) ≤ h_θ_seq k ∧ θ_star ∈ H_θ.halfspacePolyhedron (h_θ_seq k) ∧
  θ_bar_seq (k + 1) = lmsUpdate sys μ_lms (H_θ.halfspacePolyhedron (h_θ_seq (k + 1)))
    (θ_bar_seq k) (x_seq k) (u_seq k) (x_seq (k + 1)) ∧
  θ_bar_seq k ∈ H_θ.halfspacePolyhedron (h_θ_seq k) ∧
  (∀ l : Fin N, IsFeasibleFTConstraintMultiplier Z K H_x (Λ₁_seq k l)) ∧
  (∀ (l : Fin N) (i : Fin n_x),
    IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap (h_θ_seq k)) i (Λ₂_seq k l i)) ∧
  (∀ i : Fin n_x,
    IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap (h_θ_seq k)) i (Λ₂_N i)) ∧
  (x_seq k, u_seq k) ∈ Z.carrier ∧
  IsAsymptoticallyStabilizingGain sys (H_θ.halfspacePolyhedron (h_θ_seq k)) K ∧
  IsContractiveTubeMatrix sys (H_θ.halfspacePolyhedron (h_θ_seq k)) K H_x lam_c

/-- Initial boundary conditions and set-membership LP sequence invariant shared across closed-loop
flexible tube dual adaptive MPC trajectories (**Theorem 1**, Section 5.1). -/
structure IsFTClosedLoopPrefix {n m p n_c n_x n_θ n_w N : ℕ} (τ : ℕ)
    (sys : UncertainLinearSystem n m p) (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ)
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ₀ : Fin n_θ → ℝ) (x₀ : Fin n → ℝ)
    (θ_bar₀ : Fin p → ℝ) (Λ₁_0 : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
    (Λ₂_0 : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
    (x_pre : ℤ → Fin n → ℝ) (u_pre : ℤ → Fin m → ℝ) (x_seq : ℕ → Fin n → ℝ)
    (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ) (θ_bar_seq : ℕ → Fin p → ℝ)
    (Λ₁_seq : ℕ → Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
    (Λ₂_seq : ℕ → Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ) : Prop where
  /-- Initial state $x_0$. -/
  x_zero : x_seq 0 = x₀
  /-- Initial set-membership bound $h_{\theta_0}$. -/
  h_theta_zero : h_θ_seq 0 = h_θ₀
  /-- Initial parameter estimate $\bar{\theta}_0$. -/
  theta_bar_zero : θ_bar_seq 0 = θ_bar₀
  /-- Initial offline constraint multipliers $\Lambda_{1, \cdot | 0}$. -/
  lambda1_zero : Λ₁_seq 0 = Λ₁_0
  /-- Initial offline propagation multipliers $\Lambda_{2, \cdot | 0}$. -/
  lambda2_zero : Λ₂_seq 0 = Λ₂_0
  /-- Monotone row-wise set-membership LP sequence along the closed-loop trajectory. -/
  sm_seq : IsSetMembershipSequence sys (H_w.halfspacePolyhedron h_w) H_θ h_θ₀
    (closedLoopStateTrajectory x_pre x_seq) (closedLoopInputTrajectory u_pre u_seq) τ h_θ_seq

/-- Per-step closed-loop invariant for exact flexible tube dual adaptive MPC (**Theorem 1**,
Section 5.1, Problem (43) and Algorithm 2) at time step $k \ge 0$. -/
structure FTClosedLoopStep {n m p n_c n_x n_θ q_θ τ n_w N N_p : ℕ} (hNp : N_p ≤ N)
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (w_bar : Fin n_x → ℝ) (H_θ : Matrix (Fin n_θ) (Fin p) ℝ)
    (vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ)
    (Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ) (Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
    (μ_lms lam_c : ℝ) (θ_star : Fin p → ℝ) (w_seq : ℕ → Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (x_full : ℤ → Fin n → ℝ) (u_full : ℤ → Fin m → ℝ) (x_seq : ℕ → Fin n → ℝ)
    (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ) (θ_bar_seq : ℕ → Fin p → ℝ)
    (Λ₁_seq : ℕ → Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
    (Λ₂_seq : ℕ → Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
    (γ_seq : ℕ → FTOptVariables n m n_x n_θ τ n_w N N_p) (k : ℕ) : Prop where
  /-- Applied control law $u_k = \hat{u}_{k,0}^* = K(x_k - r_k) + v_{0|k}$ from `γ_seq k`. -/
  u_eq : u_seq k = ftAppliedControl K (r k) (x_seq k) (γ_seq k)
  /-- Exact flexible tube Problem (43) feasibility at time step $k$. -/
  feas : IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ (h_θ_seq k) vertexMap
    (Λ₁_seq k) (Λ₂_seq k) Λ₁_N Λ₂_N (θ_bar_seq k) x_full u_full k (x_seq k) r (γ_seq k)
  /-- Shared closed-loop dynamics, set-membership LP, LMS, multiplier, safety, and
  Assumptions 1–2 invariants at time step $k$. -/
  common : IsFTClosedLoopCommon τ sys Z H_w h_w K H_x H_θ vertexMap Λ₂_N μ_lms lam_c θ_star w_seq
    x_full u_full x_seq u_seq h_θ_seq θ_bar_seq Λ₁_seq Λ₂_seq k

section FTClosedLoopControllers

variable {n m p n_c n_x n_θ q_θ τ n_w N N_p : ℕ} (hN : 0 < N) (hNp : N_p ≤ N)
  {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
  {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ}
  {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
  {H_x : Matrix (Fin n_x) (Fin n) ℝ} {w_bar : Fin n_x → ℝ} {H_θ : Matrix (Fin n_θ) (Fin p) ℝ}
  {h_θ₀ : Fin n_θ → ℝ} {lam_c : ℝ} {vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ} {T : ℕ}
  (hw_bar : IsSupportBoundW (H_w.halfspacePolyhedron h_w) H_x w_bar)
  (hVertexHull : ∀ h : Fin n_θ → ℝ, (H_θ.halfspacePolyhedron h).Nonempty →
    H_θ.halfspacePolyhedron h = convexHull ℝ (Set.range (vertexMap h)))
  {Λ₁_0 : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ}
  {Λ₂_0 : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
  {Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ} {Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
  (hΛ₁_0 : ∀ l : Fin N, IsFeasibleFTConstraintMultiplier Z K H_x (Λ₁_0 l))
  (hΛ₁_N : IsFeasibleFTConstraintMultiplier Z K H_x Λ₁_N)
  (hΛ₂_0 : ∀ (l : Fin N) (i : Fin n_x),
    IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap h_θ₀) i (Λ₂_0 l i))
  (hΛ₂_N : ∀ i : Fin n_x, IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap h_θ₀) i (Λ₂_N i))
  (hAs1 : IsAsymptoticallyStabilizingGain sys (H_θ.halfspacePolyhedron h_θ₀) K)
  (hAs2 : IsContractiveTubeMatrix sys (H_θ.halfspacePolyhedron h_θ₀) K H_x lam_c)
  (μ_lms : ℝ) {x_pre : ℤ → Fin n → ℝ} {u_pre : ℤ → Fin m → ℝ} {θ_star θ_bar₀ : Fin p → ℝ}
  (hθ₀ : θ_star ∈ H_θ.halfspacePolyhedron h_θ₀)
  (hθ_bar₀ : θ_bar₀ ∈ H_θ.halfspacePolyhedron h_θ₀) {w_seq : ℕ → Fin n → ℝ}
  (hw_mem : ∀ k : ℕ, w_seq k ∈ H_w.halfspacePolyhedron h_w) {x₀ : Fin n → ℝ}
  (hdyn_pre : ∀ i : ℤ, 1 - (τ : ℤ) ≤ i → i < 0 → ∃ w_i ∈ H_w.halfspacePolyhedron h_w,
    (if i + 1 = 0 then x₀ else x_pre (i + 1)) = sys.step θ_star (x_pre i) (u_pre i) w_i)
  {r : ℕ → Fin n → ℝ}

section FTGeneral

variable
  (hSetpoint : ∀ θ_bar ∈ H_θ.halfspacePolyhedron h_θ₀, ∀ t : ℕ,
    ∃ u_bar : Fin (N + 1) → Fin m → ℝ, SatisfiesSetpointSubspace sys θ_bar N t r u_bar)
  {Cand : Type} (getHx1 : Cand → Fin n_x → ℝ) (getV0 : Cand → Fin m → ℝ)
  (Feas : (Fin n_θ → ℝ) → (Fin N → Matrix (Fin n_c) (Fin n_x) ℝ) →
    (Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ) →
    (Fin p → ℝ) → (ℤ → Fin n → ℝ) → (ℤ → Fin m → ℝ) → ℕ → (Fin n → ℝ) → Cand → Prop)
  (shiftCand : ℕ → (Fin n → ℝ) → (Fin p → ℝ) → (Fin n_θ → ℝ) →
    (Fin (N + 1) → Fin m → ℝ) → Cand → Cand)
  (hCongr : ∀ {h_θ Λ₁ Λ₂ θ_bar x_h x_h' u_h u_h'} {k : ℕ} {x_k c},
    (∀ t : ℤ, t < (k : ℤ) → x_h t = x_h' t) → (∀ t : ℤ, t < (k : ℤ) → u_h t = u_h' t) →
    (Feas h_θ Λ₁ Λ₂ θ_bar x_h u_h k x_k c ↔ Feas h_θ Λ₁ Λ₂ θ_bar x_h' u_h' k x_k c))
  (hSafeStep : ∀ {h_θ Λ₁ Λ₂ θ_bar x_h u_h} {k : ℕ} {x_k c},
    (∀ l : Fin N, IsFeasibleFTConstraintMultiplier Z K H_x (Λ₁ l)) →
    (∀ (l : Fin N) (i : Fin n_x),
      IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap h_θ) i (Λ₂ l i)) →
    (H_θ.halfspacePolyhedron h_θ ⊆ convexHull ℝ (Set.range (vertexMap h_θ))) →
    Feas h_θ Λ₁ Λ₂ θ_bar x_h u_h k x_k c →
    (x_k, tubeControlLaw K (r k) (getV0 c) x_k) ∈ Z.carrier ∧
      ∀ θ' ∈ H_θ.halfspacePolyhedron h_θ, ∀ w_k ∈ H_w.halfspacePolyhedron h_w,
        sys.step θ' x_k (tubeControlLaw K (r k) (getV0 c) x_k) w_k ∈
          flexibleTubeSet H_x (r (k + 1)) (getHx1 c))
  (hShiftStep : ∀ {h_θ h_θ' Λ₁ Λ₂ θ_bar θ_bar' x_h x_h' u_h u_h'} {k : ℕ}
    {x_k x_next u_bar' c},
    Feas h_θ Λ₁ Λ₂ θ_bar x_h u_h k x_k c →
    x_next ∈ flexibleTubeSet H_x (r (k + 1)) (getHx1 c) →
    (∀ j : Fin q_θ, vertexMap h_θ' j ∈ convexHull ℝ (Set.range (vertexMap h_θ))) →
    SatisfiesSetpointSubspace sys θ_bar' N (k + 1) r u_bar' →
    Feas h_θ' (shiftFTLambda1 Λ₁ Λ₁_N) (shiftFTLambda2 Λ₂ Λ₂_N) θ_bar'
      x_h' u_h' (k + 1) x_next (shiftCand k x_next θ_bar' h_θ' u_bar' c))

include hVertexHull hΛ₁_0 hΛ₁_N hΛ₂_0 hΛ₂_N hAs1 hAs2 hθ₀ hθ_bar₀ hw_mem hdyn_pre
  hSetpoint hCongr hSafeStep hShiftStep

private theorem ft_closedLoop_engine
    {c₀ : Cand} (hFeas₀ : Feas h_θ₀ Λ₁_0 Λ₂_0 θ_bar₀ x_pre u_pre 0 x₀ c₀)
    (stepCand : (Fin n_θ → ℝ) → (Fin N → Matrix (Fin n_c) (Fin n_x) ℝ) →
      (Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ) → (Fin p → ℝ) →
      (ℤ → Fin n → ℝ) → (ℤ → Fin m → ℝ) → ℕ → (Fin n → ℝ) → Cand → Cand)
    (hStepCand : ∀ {h_θ Λ₁ Λ₂ θ_bar x_h u_h k x_k c_cand},
      Feas h_θ Λ₁ Λ₂ θ_bar x_h u_h k x_k c_cand →
      Feas h_θ Λ₁ Λ₂ θ_bar x_h u_h k x_k (stepCand h_θ Λ₁ Λ₂ θ_bar x_h u_h k x_k c_cand)) :
    ∃ (x_seq : ℕ → Fin n → ℝ) (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ)
      (θ_bar_seq : ℕ → Fin p → ℝ) (Λ₁_seq : ℕ → Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
      (Λ₂_seq : ℕ → Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ) (c_seq : ℕ → Cand),
      let x_full := closedLoopStateTrajectory x_pre x_seq
      let u_full := closedLoopInputTrajectory u_pre u_seq
      x_seq 0 = x₀ ∧ h_θ_seq 0 = h_θ₀ ∧ θ_bar_seq 0 = θ_bar₀ ∧
      Λ₁_seq 0 = Λ₁_0 ∧ Λ₂_seq 0 = Λ₂_0 ∧ c_seq 0 = c₀ ∧
      IsSetMembershipSequence sys (H_w.halfspacePolyhedron h_w) H_θ h_θ₀ x_full u_full τ h_θ_seq ∧
      (∀ k : ℕ, ∃ u_bar_next,
        SatisfiesSetpointSubspace sys (θ_bar_seq (k + 1)) N (k + 1) r u_bar_next ∧
        c_seq (k + 1) = stepCand (h_θ_seq (k + 1)) (Λ₁_seq (k + 1)) (Λ₂_seq (k + 1))
          (θ_bar_seq (k + 1)) (causalHistory x_full (k + 1)) (causalHistory u_full (k + 1))
          (k + 1) (x_seq (k + 1)) (shiftCand k (x_seq (k + 1)) (θ_bar_seq (k + 1))
            (h_θ_seq (k + 1)) u_bar_next (c_seq k))) ∧
      (∀ k : ℕ,
        u_seq k = tubeControlLaw K (r k) (getV0 (c_seq k)) (x_seq k) ∧
        Feas (h_θ_seq k) (Λ₁_seq k) (Λ₂_seq k) (θ_bar_seq k) x_full u_full k (x_seq k)
          (c_seq k) ∧
        IsFTClosedLoopCommon τ sys Z H_w h_w K H_x H_θ vertexMap Λ₂_N μ_lms lam_c θ_star w_seq
          x_full u_full x_seq u_seq h_θ_seq θ_bar_seq Λ₁_seq Λ₂_seq k) := by
  classical
  let pickSetpoint (θ_bar : Fin p → ℝ) (t : ℕ) : Fin (N + 1) → Fin m → ℝ :=
    if h : θ_bar ∈ H_θ.halfspacePolyhedron h_θ₀ then Classical.choose (hSetpoint θ_bar h t) else 0
  have hPick : ∀ θ_bar ∈ H_θ.halfspacePolyhedron h_θ₀, ∀ t : ℕ,
      SatisfiesSetpointSubspace sys θ_bar N t r (pickSetpoint θ_bar t) := fun θ_bar h t ↦ by
    dsimp only [pickSetpoint]; rw [dite_eq_left h]; exact Classical.choose_spec (hSetpoint _ h t)
  let seq : ℕ → (ℤ → Fin n → ℝ) × (ℤ → Fin m → ℝ) × (Fin n_θ → ℝ) × (Fin p → ℝ) ×
      (Fin N → Matrix (Fin n_c) (Fin n_x) ℝ) ×
      (Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ) × Cand :=
    Nat.rec (fun t ↦ if t = 0 then x₀ else x_pre t, u_pre, h_θ₀, θ_bar₀, Λ₁_0, Λ₂_0, c₀)
      (fun k prev ↦
        let x_k := prev.1 (k : ℤ); let u_k := tubeControlLaw K (r k) (getV0 prev.2.2.2.2.2.2) x_k
        let u_hn : ℤ → Fin m → ℝ := fun t ↦ if t = (k : ℤ) then u_k else prev.2.1 t
        let x_next := sys.step θ_star x_k u_k (w_seq k)
        let x_hn : ℤ → Fin n → ℝ := fun t ↦ if t = ((k + 1 : ℕ) : ℤ) then x_next else prev.1 t
        let h_θ_next :=
          smRowwiseLPUpdate sys (H_w.halfspacePolyhedron h_w) H_θ prev.2.2.1 x_hn u_hn τ k
        let θ_bar_next :=
          lmsUpdate sys μ_lms (H_θ.halfspacePolyhedron h_θ_next) prev.2.2.2.1 x_k u_k x_next
        let Λ₁_next := shiftFTLambda1 prev.2.2.2.2.1 Λ₁_N
        let Λ₂_next := shiftFTLambda2 prev.2.2.2.2.2.1 Λ₂_N
        (x_hn, u_hn, h_θ_next, θ_bar_next, Λ₁_next, Λ₂_next,
          stepCand h_θ_next Λ₁_next Λ₂_next θ_bar_next (causalHistory x_hn (k + 1))
            (causalHistory u_hn (k + 1)) (k + 1) x_next (shiftCand k x_next θ_bar_next h_θ_next
              (pickSetpoint θ_bar_next (k + 1)) prev.2.2.2.2.2.2)))
  let x_seq := fun k ↦ (seq k).1 (k : ℤ); let h_θ_seq := fun k ↦ (seq k).2.2.1
  let u_seq : ℕ → Fin m → ℝ := fun k ↦ tubeControlLaw K (r k) (getV0 (seq k).2.2.2.2.2.2) (x_seq k)
  let θ_bar_seq := fun k ↦ (seq k).2.2.2.1; let Λ₁_seq := fun k ↦ (seq k).2.2.2.2.1
  let Λ₂_seq := fun k ↦ (seq k).2.2.2.2.2.1; let c_seq := fun k ↦ (seq k).2.2.2.2.2.2
  let x_full := closedLoopStateTrajectory x_pre x_seq
  let u_full := closedLoopInputTrajectory u_pre u_seq
  have hx_step : ∀ k : ℕ, x_seq (k + 1) = sys.step θ_star (x_seq k) (u_seq k) (w_seq k) :=
    fun _ ↦ dite_eq_left rfl
  have hθ_bar_step (k : ℕ) : θ_bar_seq (k + 1) = lmsUpdate sys μ_lms
      (H_θ.halfspacePolyhedron (h_θ_seq (k + 1))) (θ_bar_seq k) (x_seq k) (u_seq k)
      (x_seq (k + 1)) := by rw [hx_step k]
  have hc_step (k : ℕ) : c_seq (k + 1) = stepCand (h_θ_seq (k + 1)) (Λ₁_seq (k + 1))
      (Λ₂_seq (k + 1)) (θ_bar_seq (k + 1)) (causalHistory (seq (k + 1)).1 (k + 1))
      (causalHistory (seq (k + 1)).2.1 (k + 1)) (k + 1) (x_seq (k + 1))
      (shiftCand k (x_seq (k + 1)) (θ_bar_seq (k + 1)) (h_θ_seq (k + 1))
        (pickSetpoint (θ_bar_seq (k + 1)) (k + 1)) (c_seq k)) := by rw [hx_step k]
  obtain ⟨hx0', hx_agree⟩ := closedLoop_x_hist_agree x_pre x₀ (fun k ↦ (seq k).1) rfl
    (fun k ↦ funext fun t ↦ by
      change (if t = ((k + 1 : ℕ) : ℤ) then sys.step θ_star (x_seq k) (u_seq k) (w_seq k)
        else (seq k).1 t) = _; rw [← hx_step k])
  have hx0 : x_seq 0 = x₀ := hx0'
  have hu_agree := closedLoop_u_hist_agree u_pre u_seq (fun k ↦ (seq k).2.1) rfl (fun _ ↦ rfl)
  have hdyn_full := closedLoop_dyn_full sys H_w h_w τ θ_star x_pre u_pre x_seq u_seq w_seq x₀
    hx0 hw_mem hdyn_pre hx_step
  have hInv : ∀ k : ℕ, θ_star ∈ H_θ.halfspacePolyhedron (h_θ_seq k) ∧ h_θ_seq k ≤ h_θ₀ ∧
      θ_bar_seq k ∈ H_θ.halfspacePolyhedron (h_θ_seq k) ∧
      (∀ l : Fin N, IsFeasibleFTConstraintMultiplier Z K H_x (Λ₁_seq k l)) ∧
      (∀ (l : Fin N) (i : Fin n_x),
        IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap (h_θ_seq k)) i (Λ₂_seq k l i)) ∧
      (∀ i : Fin n_x,
        IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap (h_θ_seq k)) i (Λ₂_N i)) ∧
      Feas (h_θ_seq k) (Λ₁_seq k) (Λ₂_seq k) (θ_bar_seq k) x_full u_full k (x_seq k) (c_seq k) ∧
      (x_seq k, u_seq k) ∈ Z.carrier := by
    intro k; induction k with
    | zero =>
        have hF0 : Feas (h_θ_seq 0) (Λ₁_seq 0) (Λ₂_seq 0) (θ_bar_seq 0)
            x_full u_full 0 (x_seq 0) (c_seq 0) := by
          change Feas h_θ₀ Λ₁_0 Λ₂_0 θ_bar₀ x_full u_full 0 (x_seq 0) c₀; rw [hx0]
          exact (hCongr (fun _ ht ↦ (closedLoopStateTrajectory_of_lt_zero x_pre x_seq ht).symm)
            (fun _ ht ↦ (closedLoopInputTrajectory_of_lt_zero u_pre u_seq ht).symm)).mp hFeas₀
        exact ⟨hθ₀, le_rfl, hθ_bar₀, hΛ₁_0, hΛ₂_0, hΛ₂_N, hF0,
          (hSafeStep hΛ₁_0 hΛ₂_0 (le_of_eq (hVertexHull h_θ₀ ⟨θ_star, hθ₀⟩)) hF0).1⟩
    | succ k ih =>
        rcases ih with ⟨hθ_k, hhle_k, _, hΛ₁_k, hΛ₂_k, hΛ₂_Nk, hFeas_k, _⟩
        have hx_next : x_seq (k + 1) ∈ flexibleTubeSet H_x (r (k + 1)) (getHx1 (c_seq k)) := by
          rw [hx_step k]
          exact (hSafeStep hΛ₁_k hΛ₂_k (le_of_eq (hVertexHull _ ⟨θ_star, hθ_k⟩))
            hFeas_k).2 θ_star hθ_k (w_seq k) (hw_mem k)
        obtain ⟨_, hh_step_le, hθ_next, hVert_sub_k, hΘ_hull_next⟩ :=
          ft_sm_lp_and_hull_step sys H_w h_w H_θ vertexMap hVertexHull τ θ_star x_full u_full
            hdyn_full k (h_θ_seq k) (seq (k + 1)).1 (seq (k + 1)).2.1
            (hx_agree (k + 1)) (hu_agree (k + 1)) hθ_k
        have hhle_next : h_θ_seq (k + 1) ≤ h_θ₀ := le_trans hh_step_le hhle_k
        have hθ_bar_next : θ_bar_seq (k + 1) ∈ H_θ.halfspacePolyhedron (h_θ_seq (k + 1)) :=
          hθ_bar_step k ▸ lmsUpdate_mem_halfspacePolyhedron sys μ_lms ⟨θ_star, hθ_next⟩ _ _ _ _
        have hΛ₁_next : ∀ l : Fin N, IsFeasibleFTConstraintMultiplier Z K H_x (Λ₁_seq (k + 1) l) :=
          fun l ↦ by
            dsimp [Λ₁_seq, seq, shiftFTLambda1]; split_ifs with h; exacts [hΛ₁_k ⟨l.val +
              1, h⟩, hΛ₁_N]
        have hΛ₂_N_next : ∀ i : Fin n_x,
            IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap (h_θ_seq (k + 1))) i (Λ₂_N i) :=
          fun i ↦ isFeasibleFTPropagationMultiplier_of_mem_convexHull (hΛ₂_Nk i) hVert_sub_k
        have hΛ₂_next : ∀ (l : Fin N) (i : Fin n_x), IsFeasibleFTPropagationMultiplier sys K H_x
            (vertexMap (h_θ_seq (k + 1))) i (Λ₂_seq (k + 1) l i) := fun l i ↦ by
          dsimp [Λ₂_seq, seq, shiftFTLambda2]; split_ifs with h
          exacts [(hΛ₂_k ⟨l.val + 1, h⟩ i).of_subset_convexHull hVert_sub_k, hΛ₂_N_next i]
        have hFc := hStepCand (hShiftStep (x_h' := causalHistory (seq (k + 1)).1 (k + 1))
          (u_h' := causalHistory (seq (k + 1)).2.1 (k + 1)) hFeas_k hx_next hVert_sub_k
          (hPick _ (halfspacePolyhedron_mono hhle_next hθ_bar_next) _))
        rw [← hc_step k] at hFc
        have hFeas_next := (hCongr
          (fun t ht ↦ (causalHistory_of_lt _ (k + 1) ht).trans (hx_agree (k + 1) t (by omega)))
          (fun t ht ↦ (causalHistory_of_lt _ (k + 1) ht).trans (hu_agree (k + 1) t ht))).mp hFc
        exact ⟨hθ_next, hhle_next, hθ_bar_next, hΛ₁_next, hΛ₂_next, hΛ₂_N_next, hFeas_next,
          (hSafeStep hΛ₁_next hΛ₂_next hΘ_hull_next hFeas_next).1⟩
  have hRowwise_all : ∀ k : ℕ, IsRowwiseSetMembershipLPUpdate sys (H_w.halfspacePolyhedron h_w)
      H_θ (h_θ_seq k) x_full u_full τ k (h_θ_seq (k + 1)) := fun k ↦
    (ft_sm_lp_and_hull_step sys H_w h_w H_θ vertexMap hVertexHull τ θ_star x_full u_full
      hdyn_full k (h_θ_seq k) (seq (k + 1)).1 (seq (k + 1)).2.1
      (hx_agree (k + 1)) (hu_agree (k + 1)) (hInv k).1).1
  have hSMSeq : IsSetMembershipSequence sys (H_w.halfspacePolyhedron h_w) H_θ h_θ₀
      x_full u_full τ h_θ_seq := by
    rw [isSetMembershipSequence_def]; exact ⟨rfl, fun k ↦
      let h := rowwiseLPUpdate_subset_of_isRowwise (hRowwise_all k); ⟨h.1, h.2.2⟩⟩
  refine ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, Λ₁_seq, Λ₂_seq, c_seq,
    hx0, rfl, rfl, rfl, rfl, rfl, hSMSeq, fun k ↦ ⟨pickSetpoint (θ_bar_seq (k + 1)) (k + 1),
      hPick _ (halfspacePolyhedron_mono (hInv (k + 1)).2.1 (hInv (k + 1)).2.2.1) _, by
      rw [hc_step k, causalHistory_eq_of_lt (fun t ht ↦ hx_agree (k + 1) t (by omega)),
        causalHistory_eq_of_lt (hu_agree (k + 1))]⟩, fun k ↦ ?_⟩
  rcases hInv k with ⟨_, hhle_k, hθ_bar_k, hΛ₁_k, hΛ₂_k, hΛ₂_Nk, hFeas_k, hSafe_k⟩
  have hθ_lem1 := true_param_mem_setMembership_of_ge sys (H_w.halfspacePolyhedron h_w) H_θ h_θ₀
    x_full u_full τ h_θ_seq θ_star hθ₀ hdyn_full hSMSeq k
  have hsub_k := rowwiseLPUpdate_subset_of_isRowwise (hRowwise_all k)
  refine ⟨rfl, hFeas_k, hx_step k, hRowwise_all k, hsub_k.2.1, hθ_lem1, hθ_bar_step k,
    hθ_bar_k, hΛ₁_k, hΛ₂_k, hΛ₂_Nk, hSafe_k,
    by rw [isAsymptoticallyStabilizingGain_def] at hAs1 ⊢
       exact fun θ hθ ↦ hAs1 θ (halfspacePolyhedron_mono hhle_k hθ),
    by rw [isContractiveTubeMatrix_def] at hAs2 ⊢; exact ⟨hAs2.1, hAs2.2.1,
      fun θ hθ ↦ hAs2.2.2 θ (halfspacePolyhedron_mono hhle_k hθ)⟩⟩

/-- Shared closed-loop inductive trajectory engine for exact and Remark 3 approximate flexible
tube dual adaptive MPC (Theorem 1, Section 5.1). -/
lemma ft_closedLoop_general
    {c₀ : Cand} (hFeas₀ : Feas h_θ₀ Λ₁_0 Λ₂_0 θ_bar₀ x_pre u_pre 0 x₀ c₀) :
    ∃ (x_seq : ℕ → Fin n → ℝ) (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ)
      (θ_bar_seq : ℕ → Fin p → ℝ) (Λ₁_seq : ℕ → Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
      (Λ₂_seq : ℕ → Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ) (c_seq : ℕ → Cand),
      let x_full := closedLoopStateTrajectory x_pre x_seq
      let u_full := closedLoopInputTrajectory u_pre u_seq
      x_seq 0 = x₀ ∧ h_θ_seq 0 = h_θ₀ ∧ θ_bar_seq 0 = θ_bar₀ ∧
      Λ₁_seq 0 = Λ₁_0 ∧ Λ₂_seq 0 = Λ₂_0 ∧ c_seq 0 = c₀ ∧
      IsSetMembershipSequence sys (H_w.halfspacePolyhedron h_w) H_θ h_θ₀ x_full u_full τ h_θ_seq ∧
      (∀ k : ℕ,
        u_seq k = tubeControlLaw K (r k) (getV0 (c_seq k)) (x_seq k) ∧
        Feas (h_θ_seq k) (Λ₁_seq k) (Λ₂_seq k) (θ_bar_seq k) x_full u_full k (x_seq k)
          (c_seq k) ∧
        IsFTClosedLoopCommon τ sys Z H_w h_w K H_x H_θ vertexMap Λ₂_N μ_lms lam_c θ_star w_seq
          x_full u_full x_seq u_seq h_θ_seq θ_bar_seq Λ₁_seq Λ₂_seq k) := by
  obtain ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, Λ₁_seq, Λ₂_seq, c_seq, hx0, hh0, htb0, hL10, hL20,
    hc0, hSMSeq, _, hAll⟩ := ft_closedLoop_engine hVertexHull hΛ₁_0 hΛ₁_N hΛ₂_0 hΛ₂_N hAs1 hAs2
    μ_lms hθ₀ hθ_bar₀ hw_mem hdyn_pre hSetpoint getHx1 getV0 Feas shiftCand hCongr hSafeStep
    hShiftStep hFeas₀ (fun _ _ _ _ _ _ _ _ c_cand ↦ c_cand) (fun h ↦ h)
  exact ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, Λ₁_seq, Λ₂_seq, c_seq,
    hx0, hh0, htb0, hL10, hL20, hc0, hSMSeq, hAll⟩

/-- Shared closed-loop controller engine for arbitrary online causal solvers `mpcStep` across
both exact and Remark 3 approximate flexible tube dual adaptive MPC (Theorem 1, Section 5.1). -/
lemma ft_closedLoop_controller_general
    (hFeas₀ : ∃ c₀ : Cand, Feas h_θ₀ Λ₁_0 Λ₂_0 θ_bar₀ x_pre u_pre 0 x₀ c₀)
    (mpcStep : (Fin n_θ → ℝ) → (Fin N → Matrix (Fin n_c) (Fin n_x) ℝ) →
      (Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ) → (Fin p → ℝ) →
      (ℤ → Fin n → ℝ) → (ℤ → Fin m → ℝ) → ℕ → (Fin n → ℝ) → Cand)
    (hMpc : ∀ h_θ Λ₁ Λ₂ θ_bar x_hist u_hist k x_k,
      (∃ c : Cand, Feas h_θ Λ₁ Λ₂ θ_bar x_hist u_hist k x_k c) →
      Feas h_θ Λ₁ Λ₂ θ_bar x_hist u_hist k x_k
        (mpcStep h_θ Λ₁ Λ₂ θ_bar x_hist u_hist k x_k)) :
    ∃ (x_seq : ℕ → Fin n → ℝ) (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ)
      (θ_bar_seq : ℕ → Fin p → ℝ) (Λ₁_seq : ℕ → Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
      (Λ₂_seq : ℕ → Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ) (c_seq : ℕ → Cand),
      let x_full := closedLoopStateTrajectory x_pre x_seq
      let u_full := closedLoopInputTrajectory u_pre u_seq
      x_seq 0 = x₀ ∧ h_θ_seq 0 = h_θ₀ ∧ θ_bar_seq 0 = θ_bar₀ ∧
      Λ₁_seq 0 = Λ₁_0 ∧ Λ₂_seq 0 = Λ₂_0 ∧
      IsSetMembershipSequence sys (H_w.halfspacePolyhedron h_w) H_θ h_θ₀ x_full u_full τ h_θ_seq ∧
      (∀ k : ℕ,
        c_seq k = mpcStep (h_θ_seq k) (Λ₁_seq k) (Λ₂_seq k) (θ_bar_seq k)
          (causalHistory x_full k) (causalHistory u_full k) k (x_seq k) ∧
        u_seq k = tubeControlLaw K (r k) (getV0 (c_seq k)) (x_seq k) ∧
        Feas (h_θ_seq k) (Λ₁_seq k) (Λ₂_seq k) (θ_bar_seq k) x_full u_full k (x_seq k)
          (c_seq k) ∧
        IsFTClosedLoopCommon τ sys Z H_w h_w K H_x H_θ vertexMap Λ₂_N μ_lms lam_c θ_star w_seq
          x_full u_full x_seq u_seq h_θ_seq θ_bar_seq Λ₁_seq Λ₂_seq k) := by
  have hFeas0_c₀ : Feas h_θ₀ Λ₁_0 Λ₂_0 θ_bar₀ x_pre u_pre 0 x₀
      (mpcStep h_θ₀ Λ₁_0 Λ₂_0 θ_bar₀ (causalHistory x_pre 0) (causalHistory u_pre 0) 0 x₀) :=
    (hCongr (fun _ ht ↦ causalHistory_of_lt x_pre 0 ht)
      (fun _ ht ↦ causalHistory_of_lt u_pre 0 ht)).mp
      (hMpc h_θ₀ Λ₁_0 Λ₂_0 θ_bar₀ (causalHistory x_pre 0) (causalHistory u_pre 0) 0 x₀
        (let ⟨c, hc⟩ := hFeas₀
         ⟨c, (hCongr (fun _ ht ↦ causalHistory_of_lt x_pre 0 ht)
           (fun _ ht ↦ causalHistory_of_lt u_pre 0 ht)).mpr hc⟩))
  obtain ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, Λ₁_seq, Λ₂_seq, c_seq, hx0, hh0, htb0, hL10, hL20,
    hc0, hSMSeq, hStepEq, hAll⟩ := ft_closedLoop_engine hVertexHull hΛ₁_0 hΛ₁_N hΛ₂_0 hΛ₂_N hAs1
    hAs2 μ_lms hθ₀ hθ_bar₀ hw_mem hdyn_pre hSetpoint getHx1 getV0 Feas shiftCand hCongr hSafeStep
    hShiftStep hFeas0_c₀ (fun h_θ Λ₁ Λ₂ θ_bar x_h u_h k x_k _ ↦ mpcStep h_θ Λ₁ Λ₂ θ_bar x_h u_h
    k x_k) (fun h ↦ hMpc _ _ _ _ _ _ _ _ ⟨_, h⟩)
  refine ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, Λ₁_seq, Λ₂_seq, c_seq,
    hx0, hh0, htb0, hL10, hL20, hSMSeq, fun k ↦ ⟨?_, hAll k⟩⟩
  cases k with
  | zero =>
      rw [hc0, hh0, hL10, hL20, htb0, hx0,
        causalHistory_eq_of_lt (fun _ ht ↦
          (closedLoopStateTrajectory_of_lt_zero x_pre x_seq ht).symm),
        causalHistory_eq_of_lt (fun _ ht ↦
          (closedLoopInputTrajectory_of_lt_zero u_pre u_seq ht).symm)]
  | succ k => rcases hStepEq k with ⟨_, _, hc_eq⟩; exact hc_eq

end FTGeneral

section FTController

include hN hw_bar hVertexHull hΛ₁_0 hΛ₁_N hΛ₂_0 hΛ₂_N hAs1 hAs2 hθ₀ hθ_bar₀ hw_mem hdyn_pre

/-- **Theorem 1 (Flexible Tubes)** (Section 5.1, `main_ESM.tex:553–578`):
Under Assumptions 1–2 on $\Theta_0 = H_\theta.\mathrm{halfspacePolyhedron}\ h_{\theta_0}$, vertex
reconstruction `vertexMap`, offline multiplier feasibility on $\Theta_0$,
$\theta^*, \bar{\theta}_0 \in \Theta_0$, pre-initial dynamics ($1 - \tau \le i < 0$), setpoint
subspace feasibility (Equation (12)), and initial feasibility of Problem (43)
(`IsFeasibleFTOptProblem`) at $k = 0$ with `(x₀, γ₀)`, the closed-loop trajectories
`(x_seq, u_seq)`, row-wise LP bounds `h_θ_seq`, projected LMS estimates `θ_bar_seq` (Equation (10)),
shifted multipliers `(Λ₁_seq, Λ₂_seq)`, and online decision variables `γ_seq` (Algorithm 2 and
Equation (46)) satisfy recursive feasibility, **Lemma 1** ($\theta^* \in \Theta_k$),
Assumptions 1–2, and $(x_k, u_k) \in \mathbb{Z}$ for all $k \ge 0$. -/
theorem ft_dual_adaptive_mpc_recursive_feasibility_and_safety
    (hSetpoint : ∀ θ_bar ∈ H_θ.halfspacePolyhedron h_θ₀, ∀ t : ℕ,
      ∃ u_bar : Fin (N + 1) → Fin m → ℝ, SatisfiesSetpointSubspace sys θ_bar N t r u_bar)
    {γ₀ : FTOptVariables n m n_x n_θ τ n_w N N_p}
    (hFeas₀ : IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ₀ vertexMap
      Λ₁_0 Λ₂_0 Λ₁_N Λ₂_N θ_bar₀ x_pre u_pre 0 x₀ r γ₀) :
    ∃ (x_seq : ℕ → Fin n → ℝ) (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ)
      (θ_bar_seq : ℕ → Fin p → ℝ) (Λ₁_seq : ℕ → Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
      (Λ₂_seq : ℕ → Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
      (γ_seq : ℕ → FTOptVariables n m n_x n_θ τ n_w N N_p),
      let x_full := closedLoopStateTrajectory x_pre x_seq
      let u_full := closedLoopInputTrajectory u_pre u_seq
      x_seq 0 = x₀ ∧ h_θ_seq 0 = h_θ₀ ∧ θ_bar_seq 0 = θ_bar₀ ∧
      Λ₁_seq 0 = Λ₁_0 ∧ Λ₂_seq 0 = Λ₂_0 ∧ γ_seq 0 = γ₀ ∧
      IsSetMembershipSequence sys (H_w.halfspacePolyhedron h_w) H_θ h_θ₀ x_full u_full τ h_θ_seq ∧
      (∀ k : ℕ,
        u_seq k = ftAppliedControl K (r k) (x_seq k) (γ_seq k) ∧
        x_seq (k + 1) = sys.step θ_star (x_seq k) (u_seq k) (w_seq k) ∧
        IsRowwiseSetMembershipLPUpdate sys (H_w.halfspacePolyhedron h_w) H_θ (h_θ_seq k)
          x_full u_full τ k (h_θ_seq (k + 1)) ∧
        h_θ_seq (k + 1) ≤ h_θ_seq k ∧ θ_star ∈ H_θ.halfspacePolyhedron (h_θ_seq k) ∧
        θ_bar_seq (k + 1) = lmsUpdate sys μ_lms (H_θ.halfspacePolyhedron (h_θ_seq (k + 1)))
          (θ_bar_seq k) (x_seq k) (u_seq k) (x_seq (k + 1)) ∧
        θ_bar_seq k ∈ H_θ.halfspacePolyhedron (h_θ_seq k) ∧
        (∀ l : Fin N, IsFeasibleFTConstraintMultiplier Z K H_x (Λ₁_seq k l)) ∧
        (∀ (l : Fin N) (i : Fin n_x), IsFeasibleFTPropagationMultiplier sys K H_x
          (vertexMap (h_θ_seq k)) i (Λ₂_seq k l i)) ∧
        (∀ i : Fin n_x,
          IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap (h_θ_seq k)) i (Λ₂_N i)) ∧
        IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ (h_θ_seq k) vertexMap
          (Λ₁_seq k) (Λ₂_seq k) Λ₁_N Λ₂_N (θ_bar_seq k) x_full u_full k (x_seq k) r
          (γ_seq k) ∧
        (x_seq k, u_seq k) ∈ Z.carrier ∧
        IsAsymptoticallyStabilizingGain sys (H_θ.halfspacePolyhedron (h_θ_seq k)) K ∧
        IsContractiveTubeMatrix sys (H_θ.halfspacePolyhedron (h_θ_seq k)) K H_x lam_c) := by
  obtain ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, Λ₁_seq, Λ₂_seq, γ_seq, hx0, hh0, htb0, hL10, hL20,
    hc0, hSMSeq, hAll⟩ := ft_closedLoop_general hVertexHull hΛ₁_0 hΛ₁_N hΛ₂_0 hΛ₂_N hAs1 hAs2
    μ_lms hθ₀ hθ_bar₀ hw_mem hdyn_pre hSetpoint
    (fun γ : FTOptVariables n m n_x n_θ τ n_w N N_p ↦ γ.hx ⟨1, by omega⟩) (fun γ ↦ γ.v 0)
    (fun h_θ Λ₁ Λ₂ θ_bar x_h u_h k x_k γ ↦ IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar
      H_θ h_θ vertexMap Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar x_h u_h k x_k r γ)
    (fun k x_next θ_bar' h_θ' u_bar' γ ↦
      shiftFTOptVariables hNp sys K H_x k x_next θ_bar' h_θ' r u_bar' γ)
    (fun hx hu ↦ isFeasibleFTOptProblem_congr_hist hx hu)
    (fun hΛ₁ hΛ₂ hHull hFeas ↦ ftAppliedControl_mem_constraints_of_feasible hN hNp hw_bar hΛ₁ hΛ₂
      hHull hFeas)
    (fun hFeas hx_next hVert hu_bar ↦ ft_step_recursive_feasibility hN hNp hFeas hx_next hVert
      hu_bar) hFeas₀
  exact ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, Λ₁_seq, Λ₂_seq, γ_seq, hx0, hh0, htb0, hL10, hL20,
    hc0, hSMSeq, fun k ↦ let s := (hAll k).2.2; ⟨(hAll k).1, s.1, s.2.1, s.2.2.1, s.2.2.2.1,
      s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.1,
      (hAll k).2.1, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- **Theorem 1 (Flexible Tubes, Closed-Loop Controller Formulation)** (Algorithm 2 and
Section 5.1, `main_ESM.tex:504–528, 553–578`): for any online causal solver `mpcStep` returning a
feasible decision bundle for Problem (43) (`IsFeasibleFTOptProblem`) whenever one exists, initial
feasibility at $k = 0$ guarantees closed-loop recursive feasibility of Problem (43), **Lemma 1**,
Assumptions 1–2, and $(x_k, u_k) \in \mathbb{Z}$ for all $k \ge 0$. -/
theorem ft_mpc_controller_recursive_feasibility_and_safety
    (hSetpoint : ∀ θ_bar ∈ H_θ.halfspacePolyhedron h_θ₀, ∀ t : ℕ,
      ∃ u_bar : Fin (N + 1) → Fin m → ℝ, SatisfiesSetpointSubspace sys θ_bar N t r u_bar)
    (hFeas₀ : ∃ γ₀ : FTOptVariables n m n_x n_θ τ n_w N N_p,
      IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ₀ vertexMap
        Λ₁_0 Λ₂_0 Λ₁_N Λ₂_N θ_bar₀ x_pre u_pre 0 x₀ r γ₀)
    (mpcStep : (Fin n_θ → ℝ) → (Fin N → Matrix (Fin n_c) (Fin n_x) ℝ) →
      (Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ) → (Fin p → ℝ) →
      (ℤ → Fin n → ℝ) → (ℤ → Fin m → ℝ) → ℕ → (Fin n → ℝ) →
      FTOptVariables n m n_x n_θ τ n_w N N_p)
    (hMpc : ∀ h_θ Λ₁ Λ₂ θ_bar x_hist u_hist k x_k,
      (∃ γ : FTOptVariables n m n_x n_θ τ n_w N N_p,
        IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ vertexMap
          Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar x_hist u_hist k x_k r γ) →
      IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ vertexMap
        Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar x_hist u_hist k x_k r
        (mpcStep h_θ Λ₁ Λ₂ θ_bar x_hist u_hist k x_k)) :
    ∃ (x_seq : ℕ → Fin n → ℝ) (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ)
      (θ_bar_seq : ℕ → Fin p → ℝ) (Λ₁_seq : ℕ → Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
      (Λ₂_seq : ℕ → Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
      (γ_seq : ℕ → FTOptVariables n m n_x n_θ τ n_w N N_p),
      IsFTClosedLoopPrefix τ sys H_w h_w H_θ h_θ₀ x₀ θ_bar₀ Λ₁_0 Λ₂_0
        x_pre u_pre x_seq u_seq h_θ_seq θ_bar_seq Λ₁_seq Λ₂_seq ∧
      (∀ k : ℕ,
        γ_seq k = mpcStep (h_θ_seq k) (Λ₁_seq k) (Λ₂_seq k) (θ_bar_seq k)
          (causalHistory (closedLoopStateTrajectory x_pre x_seq) k)
          (causalHistory (closedLoopInputTrajectory u_pre u_seq) k) k (x_seq k) ∧
        FTClosedLoopStep hNp sys Z H_w h_w K H_x w_bar H_θ vertexMap Λ₁_N Λ₂_N μ_lms lam_c
          θ_star w_seq r (closedLoopStateTrajectory x_pre x_seq)
          (closedLoopInputTrajectory u_pre u_seq) x_seq u_seq h_θ_seq θ_bar_seq
          Λ₁_seq Λ₂_seq γ_seq k) := by
  obtain ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, Λ₁_seq, Λ₂_seq, γ_seq, hx0, hh0, htb0, hL10, hL20,
    hSMSeq, hAll⟩ := ft_closedLoop_controller_general hVertexHull hΛ₁_0 hΛ₁_N hΛ₂_0 hΛ₂_N hAs1
    hAs2 μ_lms hθ₀ hθ_bar₀ hw_mem hdyn_pre hSetpoint
    (fun γ : FTOptVariables n m n_x n_θ τ n_w N N_p ↦ γ.hx ⟨1, by omega⟩) (fun γ ↦ γ.v 0)
    (fun h_θ Λ₁ Λ₂ θ_bar x_h u_h k x_k γ ↦ IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar
      H_θ h_θ vertexMap Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar x_h u_h k x_k r γ)
    (fun k x_next θ_bar' h_θ' u_bar' γ ↦
      shiftFTOptVariables hNp sys K H_x k x_next θ_bar' h_θ' r u_bar' γ)
    (fun hx hu ↦ isFeasibleFTOptProblem_congr_hist hx hu)
    (fun hΛ₁ hΛ₂ hHull hFeas ↦ ftAppliedControl_mem_constraints_of_feasible hN hNp hw_bar hΛ₁ hΛ₂
      hHull hFeas)
    (fun hFeas hx_next hVert hu_bar ↦ ft_step_recursive_feasibility hN hNp hFeas hx_next hVert
      hu_bar) hFeas₀ mpcStep hMpc
  exact ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, Λ₁_seq, Λ₂_seq, γ_seq, ⟨hx0, hh0, htb0, hL10, hL20,
    hSMSeq⟩, fun k ↦ ⟨(hAll k).1, ⟨(hAll k).2.1, (hAll k).2.2.1, (hAll k).2.2.2⟩⟩⟩

/-- Right-inverse corollary of the closed-loop controller **Theorem 1 (Flexible Tubes)** deriving
setpoint subspace feasibility (Equation (12)) on all $\theta \in \Theta_0$ via
`exists_setpointSubspace_of_rightInverse` (Section 3.2, `main_ESM.tex:210`). -/
theorem ft_mpc_controller_of_rightInverse
    (hB_right : ∀ θ ∈ H_θ.halfspacePolyhedron h_θ₀,
      ∃ B_right : Matrix (Fin m) (Fin n) ℝ, sys.systemB θ * B_right = 1)
    (hFeas₀ : ∃ γ₀ : FTOptVariables n m n_x n_θ τ n_w N N_p,
      IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ₀ vertexMap
        Λ₁_0 Λ₂_0 Λ₁_N Λ₂_N θ_bar₀ x_pre u_pre 0 x₀ r γ₀)
    (mpcStep : (Fin n_θ → ℝ) → (Fin N → Matrix (Fin n_c) (Fin n_x) ℝ) →
      (Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ) → (Fin p → ℝ) →
      (ℤ → Fin n → ℝ) → (ℤ → Fin m → ℝ) → ℕ → (Fin n → ℝ) →
      FTOptVariables n m n_x n_θ τ n_w N N_p)
    (hMpc : ∀ h_θ Λ₁ Λ₂ θ_bar x_hist u_hist k x_k,
      (∃ γ : FTOptVariables n m n_x n_θ τ n_w N N_p,
        IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ vertexMap
          Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar x_hist u_hist k x_k r γ) →
      IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ vertexMap
        Λ₁ Λ₂ Λ₁_N Λ₂_N θ_bar x_hist u_hist k x_k r
        (mpcStep h_θ Λ₁ Λ₂ θ_bar x_hist u_hist k x_k)) :
    ∃ (x_seq : ℕ → Fin n → ℝ) (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ)
      (θ_bar_seq : ℕ → Fin p → ℝ) (Λ₁_seq : ℕ → Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
      (Λ₂_seq : ℕ → Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
      (γ_seq : ℕ → FTOptVariables n m n_x n_θ τ n_w N N_p),
      IsFTClosedLoopPrefix τ sys H_w h_w H_θ h_θ₀ x₀ θ_bar₀ Λ₁_0 Λ₂_0
        x_pre u_pre x_seq u_seq h_θ_seq θ_bar_seq Λ₁_seq Λ₂_seq ∧
      (∀ k : ℕ,
        γ_seq k = mpcStep (h_θ_seq k) (Λ₁_seq k) (Λ₂_seq k) (θ_bar_seq k)
          (causalHistory (closedLoopStateTrajectory x_pre x_seq) k)
          (causalHistory (closedLoopInputTrajectory u_pre u_seq) k) k (x_seq k) ∧
        FTClosedLoopStep hNp sys Z H_w h_w K H_x w_bar H_θ vertexMap Λ₁_N Λ₂_N μ_lms lam_c
          θ_star w_seq r (closedLoopStateTrajectory x_pre x_seq)
          (closedLoopInputTrajectory u_pre u_seq) x_seq u_seq h_θ_seq θ_bar_seq
          Λ₁_seq Λ₂_seq γ_seq k) :=
  ft_mpc_controller_recursive_feasibility_and_safety hN hNp hw_bar hVertexHull
    hΛ₁_0 hΛ₁_N hΛ₂_0 hΛ₂_N hAs1 hAs2 μ_lms hθ₀ hθ_bar₀ hw_mem hdyn_pre
    (fun θ_bar hθ t ↦ let ⟨_, hB⟩ := hB_right θ_bar hθ
      exists_setpointSubspace_of_rightInverse sys θ_bar N t r hB)
    hFeas₀ mpcStep hMpc

end FTController

end FTClosedLoopControllers

/-- Right-inverse corollary of **Theorem 1 (Flexible Tubes)** deriving setpoint subspace
feasibility (Equation (12)) on all $\theta \in \Theta_0$ via
`exists_setpointSubspace_of_rightInverse` (Section 3.2, `main_ESM.tex:210`). -/
theorem ft_dual_adaptive_mpc_of_rightInverse
    {n m p n_c n_x n_θ q_θ τ n_w N N_p : ℕ} (hN : 0 < N) (hNp : N_p ≤ N)
    {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {w_bar : Fin n_x → ℝ} {H_θ : Matrix (Fin n_θ) (Fin p) ℝ}
    {h_θ₀ : Fin n_θ → ℝ} {lam_c : ℝ} {vertexMap : (Fin n_θ → ℝ) → Fin q_θ → Fin p → ℝ}
    (hw_bar : IsSupportBoundW (H_w.halfspacePolyhedron h_w) H_x w_bar)
    (hVertexHull : ∀ h : Fin n_θ → ℝ, (H_θ.halfspacePolyhedron h).Nonempty →
      H_θ.halfspacePolyhedron h = convexHull ℝ (Set.range (vertexMap h)))
    {Λ₁_0 : Fin N → Matrix (Fin n_c) (Fin n_x) ℝ}
    {Λ₂_0 : Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    {Λ₁_N : Matrix (Fin n_c) (Fin n_x) ℝ} {Λ₂_N : Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ}
    (hΛ₁_0 : ∀ l : Fin N, IsFeasibleFTConstraintMultiplier Z K H_x (Λ₁_0 l))
    (hΛ₁_N : IsFeasibleFTConstraintMultiplier Z K H_x Λ₁_N)
    (hΛ₂_0 : ∀ (l : Fin N) (i : Fin n_x),
      IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap h_θ₀) i (Λ₂_0 l i))
    (hΛ₂_N : ∀ i : Fin n_x, IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap h_θ₀) i (Λ₂_N i))
    (hAs1 : IsAsymptoticallyStabilizingGain sys (H_θ.halfspacePolyhedron h_θ₀) K)
    (hAs2 : IsContractiveTubeMatrix sys (H_θ.halfspacePolyhedron h_θ₀) K H_x lam_c)
    (hB_right : ∀ θ ∈ H_θ.halfspacePolyhedron h_θ₀,
      ∃ B_right : Matrix (Fin m) (Fin n) ℝ, sys.systemB θ * B_right = 1)
    (μ_lms : ℝ) {x_pre : ℤ → Fin n → ℝ} {u_pre : ℤ → Fin m → ℝ} {θ_star θ_bar₀ : Fin p → ℝ}
    (hθ₀ : θ_star ∈ H_θ.halfspacePolyhedron h_θ₀)
    (hθ_bar₀ : θ_bar₀ ∈ H_θ.halfspacePolyhedron h_θ₀) {w_seq : ℕ → Fin n → ℝ}
    (hw_mem : ∀ k : ℕ, w_seq k ∈ H_w.halfspacePolyhedron h_w) {x₀ : Fin n → ℝ}
    (hdyn_pre : ∀ i : ℤ, 1 - (τ : ℤ) ≤ i → i < 0 → ∃ w_i ∈ H_w.halfspacePolyhedron h_w,
      (if i + 1 = 0 then x₀ else x_pre (i + 1)) = sys.step θ_star (x_pre i) (u_pre i) w_i)
    {r : ℕ → Fin n → ℝ} {γ₀ : FTOptVariables n m n_x n_θ τ n_w N N_p}
    (hFeas₀ : IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ h_θ₀ vertexMap
      Λ₁_0 Λ₂_0 Λ₁_N Λ₂_N θ_bar₀ x_pre u_pre 0 x₀ r γ₀) :
    ∃ (x_seq : ℕ → Fin n → ℝ) (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ)
      (θ_bar_seq : ℕ → Fin p → ℝ) (Λ₁_seq : ℕ → Fin N → Matrix (Fin n_c) (Fin n_x) ℝ)
      (Λ₂_seq : ℕ → Fin N → Fin n_x → Matrix (Fin (p + 1)) (Fin n_x) ℝ)
      (γ_seq : ℕ → FTOptVariables n m n_x n_θ τ n_w N N_p),
      let x_full := closedLoopStateTrajectory x_pre x_seq
      let u_full := closedLoopInputTrajectory u_pre u_seq
      x_seq 0 = x₀ ∧ h_θ_seq 0 = h_θ₀ ∧ θ_bar_seq 0 = θ_bar₀ ∧
      Λ₁_seq 0 = Λ₁_0 ∧ Λ₂_seq 0 = Λ₂_0 ∧ γ_seq 0 = γ₀ ∧
      IsSetMembershipSequence sys (H_w.halfspacePolyhedron h_w) H_θ h_θ₀ x_full u_full τ h_θ_seq ∧
      (∀ k : ℕ,
        u_seq k = ftAppliedControl K (r k) (x_seq k) (γ_seq k) ∧
        x_seq (k + 1) = sys.step θ_star (x_seq k) (u_seq k) (w_seq k) ∧
        IsRowwiseSetMembershipLPUpdate sys (H_w.halfspacePolyhedron h_w) H_θ (h_θ_seq k)
          x_full u_full τ k (h_θ_seq (k + 1)) ∧
        h_θ_seq (k + 1) ≤ h_θ_seq k ∧ θ_star ∈ H_θ.halfspacePolyhedron (h_θ_seq k) ∧
        θ_bar_seq (k + 1) = lmsUpdate sys μ_lms (H_θ.halfspacePolyhedron (h_θ_seq (k + 1)))
          (θ_bar_seq k) (x_seq k) (u_seq k) (x_seq (k + 1)) ∧
        θ_bar_seq k ∈ H_θ.halfspacePolyhedron (h_θ_seq k) ∧
        (∀ l : Fin N, IsFeasibleFTConstraintMultiplier Z K H_x (Λ₁_seq k l)) ∧
        (∀ (l : Fin N) (i : Fin n_x), IsFeasibleFTPropagationMultiplier sys K H_x
          (vertexMap (h_θ_seq k)) i (Λ₂_seq k l i)) ∧
        (∀ i : Fin n_x,
          IsFeasibleFTPropagationMultiplier sys K H_x (vertexMap (h_θ_seq k)) i (Λ₂_N i)) ∧
        IsFeasibleFTOptProblem hNp sys Z H_w h_w K H_x w_bar H_θ (h_θ_seq k) vertexMap
          (Λ₁_seq k) (Λ₂_seq k) Λ₁_N Λ₂_N (θ_bar_seq k) x_full u_full k (x_seq k) r
          (γ_seq k) ∧
        (x_seq k, u_seq k) ∈ Z.carrier ∧
        IsAsymptoticallyStabilizingGain sys (H_θ.halfspacePolyhedron (h_θ_seq k)) K ∧
        IsContractiveTubeMatrix sys (H_θ.halfspacePolyhedron (h_θ_seq k)) K H_x lam_c) :=
  ft_dual_adaptive_mpc_recursive_feasibility_and_safety hN hNp hw_bar hVertexHull
    hΛ₁_0 hΛ₁_N hΛ₂_0 hΛ₂_N hAs1 hAs2 μ_lms hθ₀ hθ_bar₀ hw_mem hdyn_pre
    (fun θ_bar hθ t ↦ let ⟨_, hB⟩ := hB_right θ_bar hθ
      exists_setpointSubspace_of_rightInverse sys θ_bar N t r hB)
    hFeas₀

end Papers.arxiv_2211_16300
