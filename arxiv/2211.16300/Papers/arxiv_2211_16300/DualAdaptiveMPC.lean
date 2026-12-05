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

public import Papers.arxiv_2211_16300.HomotheticTube
public import Papers.arxiv_2211_16300.PredictedIdentification
public import Papers.arxiv_2211_16300.StageCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homothetic Dual Adaptive MPC Optimization Problem, Algorithm 1, and Theorem 1 (HT)

This module formalizes Section 5.0.1 (Homothetic tube dual adaptive MPC, Equations (40)–(41) and
Algorithm 1) and the homothetic tube branch of Section 5.1 (Theorem 1) of Anilkumar Parsi,
Diyou Liu, Andrea Iannelli, and Roy S. Smith, *"Dual adaptive MPC using an exact set-membership
reformulation"* (`arXiv:2211.16300v1`), together with causal closed-loop history splicing and
online row-wise set-membership LP update helpers shared with the flexible-tube formulation.

## Main declarations

* `Papers.arxiv_2211_16300.HTOptVariables`: decision variable bundle $\gamma_k^H$ for the
  homothetic tube dual adaptive MPC optimization problem (Equation (40)).
* `Papers.arxiv_2211_16300.htTotalCost`,
  `Papers.arxiv_2211_16300.htTotalCost_nonneg`,
  `Papers.arxiv_2211_16300.htTotalCost_eq_mpcHorizonCost`: homothetic tube total MPC objective
  $J_{\mathcal{T}}^H(\hat{\mathbb{X}}_{N|k}^H, k) + \sum_{l=0}^{N-1}
  J_{\mathcal{S}}^H(\hat{\mathbb{X}}_{l|k}^H, v_{l|k})$ and its exact equality with the supremum
  tube objective (Equation (41), `eq:HT_OptProb`).
* `Papers.arxiv_2211_16300.IsFeasibleHTOptProblem`,
  `Papers.arxiv_2211_16300.IsOptimalHTOptProblem`: feasibility and optimality predicates for the
  homothetic tube online optimization problem (Equation (41), `eq:HT_OptProb`).
* `Papers.arxiv_2211_16300.htAppliedControl`,
  `Papers.arxiv_2211_16300.htAppliedControl_eq_u_hat_zero`,
  `Papers.arxiv_2211_16300.htAppliedControl_mem_constraints_of_feasible`: online control law
  $\hat{u}_{k,0}^* = K(x_k - r_k) + v_{0|k}^*$ applied in Algorithm 1 (`Alg:HT_DAMPC`) and
  one-step state-input constraint satisfaction.
* `Papers.arxiv_2211_16300.closedLoopStateTrajectory`,
  `Papers.arxiv_2211_16300.closedLoopInputTrajectory`,
  `Papers.arxiv_2211_16300.causalHistory`,
  `Papers.arxiv_2211_16300.true_param_mem_setMembership_of_ge`,
  `Papers.arxiv_2211_16300.smRowwiseLPUpdate`,
  `Papers.arxiv_2211_16300.isOptimalHTOptProblem_congr_hist`: causal closed-loop trajectory
  splicing, causal prefix truncation, Lemma 1 on window-bounded dynamics, and deterministic
  row-wise set-membership LP updates.
* `Papers.arxiv_2211_16300.shiftHTFeedforward`,
  `Papers.arxiv_2211_16300.shiftHTOptVariables`,
  `Papers.arxiv_2211_16300.ht_step_recursive_feasibility`,
  `Papers.arxiv_2211_16300.HTClosedLoopStep`,
  `Papers.arxiv_2211_16300.ht_dual_adaptive_mpc_recursive_feasibility_and_safety`,
  `Papers.arxiv_2211_16300.ht_dual_adaptive_mpc_of_rightInverse`,
  `Papers.arxiv_2211_16300.ht_mpc_controller_recursive_feasibility_and_safety`,
  `Papers.arxiv_2211_16300.ht_mpc_controller_of_rightInverse`: **Theorem 1 (Homothetic
  Tubes)** — closed-loop recursive feasibility (for both shifted trajectories and arbitrary causal
  feasible online MPC controllers, subsuming optimal solvers via
  `IsOptimalHTOptProblem.to_isFeasible`), set-membership consistency (Lemma 1), projected LMS
  updates (Equation (10)), preservation of Assumptions 1–2, and robust constraint satisfaction
  $(x_k, u_k) \in \mathbb{Z}$ for all $k \ge 0$.

## Source correspondence

* Section 5.0.1, Equation (40), `eq:HT_OptProb` (Equation (41)), and Algorithm 1 (`Alg:HT_DAMPC`):
  `HTOptVariables`, `htTotalCost`, `htTotalCost_nonneg`, `htTotalCost_eq_mpcHorizonCost`,
  `IsFeasibleHTOptProblem`, `IsOptimalHTOptProblem`, `htAppliedControl`,
  `htAppliedControl_eq_u_hat_zero`, `htAppliedControl_mem_constraints_of_feasible`.
* Section 3.1 Equations (7)–(10) and Lemma 1 in closed loop: `closedLoopStateTrajectory`,
  `closedLoopInputTrajectory`, `causalHistory`, `true_param_mem_nonFalsifiedSet_of_ge`,
  `true_param_mem_setMembership_of_ge`, `smRowwiseLPUpdate`, `smRowwiseLPUpdate_isRowwise`.
* Section 5.1, Theorem 1 (HT case): `shiftHTFeedforward`, `shiftHTOptVariables`,
  `ht_step_recursive_feasibility`, `HTClosedLoopStep`,
  `ht_dual_adaptive_mpc_recursive_feasibility_and_safety`,
  `ht_dual_adaptive_mpc_of_rightInverse`,
  `ht_mpc_controller_recursive_feasibility_and_safety`,
  `ht_mpc_controller_of_rightInverse`.

## Formalization notes

* None in Section 5.0.1 or Section 5.1 (HT case). (In Equation (41), `main_ESM.tex:482`, the
  summation lower limit is printed as $\sum_{l-0}^{N-1}$ with a hyphen for $\sum_{l=0}^{N-1}$.)
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_16300

/-! ### Section 5.0.1: Homothetic Tube Dual Adaptive MPC (Equations (40)–(41), Algorithm 1) -/

/-- Online optimization decision variables $\gamma_k^H$ for the homothetic tube (HT) dual adaptive
MPC problem at time step $k$ (Equation (40), `main_ESM.tex:473–478`), bundled together with the
predicted measurement trajectory $(\hat{x}_{\cdot|k}, \hat{u}_{\cdot|k})$ of Equation (27). -/
@[ext]
structure HTOptVariables (n m n_x n_θ q τ n_w N N_p : ℕ) where
  /-- Robust state tube centers $\{z_{l|k}\}_{l=0}^N$. -/
  z : Fin (N + 1) → Fin n → ℝ
  /-- Robust state tube scaling factors $\{\alpha_{l|k}\}_{l=0}^N$. -/
  α : Fin (N + 1) → ℝ
  /-- Feedforward control offsets $\{v_{l|k}\}_{l=0}^N$ (including terminal $v_{N|k}$). -/
  v : Fin (N + 1) → Fin m → ℝ
  /-- Estimated reference-tracking input setpoints $\{\bar{u}_{l|k}\}_{l=0}^N$. -/
  uBar : Fin (N + 1) → Fin m → ℝ
  /-- Predicted state tube centers $\{\hat{z}_{l|k}\}_{l=0}^N$. -/
  zHat : Fin (N + 1) → Fin n → ℝ
  /-- Predicted state tube scaling factors $\{\hat{\alpha}_{l|k}\}_{l=0}^N$. -/
  αHat : Fin (N + 1) → ℝ
  /-- Robust state tube dual multipliers $\{\Lambda_{l|k}^{H,j}\}_{l=0, j=1}^{N-1, q}$. -/
  Λ : Fin N → Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ
  /-- Terminal set dual multipliers $\{\Lambda_{N|k}^{H,j}\}_{j=1}^q$. -/
  ΛTerm : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ
  /-- Predicted state tube dual multipliers $\{\hat{\Lambda}_{l|k}^{H,j}\}_{l=0, j=1}^{N-1, q}$. -/
  ΛHat : Fin N → Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ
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
$J_{\mathcal{T}}^H(\hat{\mathbb{X}}_{N|k}^H, k) + \sum_{l=0}^{N-1}
J_{\mathcal{S}}^H(\hat{\mathbb{X}}_{l|k}^H, v_{l|k})$
of the homothetic tube dual adaptive MPC problem (Equation (41), `eq:HT_OptProb`), evaluated using
the vertex stage cost $J_{\mathcal{S}}^H$ of Equation (38). -/
noncomputable def htTotalCost {n m n_x n_θ q τ n_w N N_p : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_vert : Fin q → Fin n → ℝ)
    (lam_c : ℝ) (T k : ℕ) (r : ℕ → Fin n → ℝ)
    (γ : HTOptVariables n m n_x n_θ q τ n_w N N_p) : ℝ :=
  terminalScalingBeta lam_c T (k + N) *
      htVertexStageCost Q R K (r (k + N))
        (γ.uBar (Fin.last N)) (γ.uBar (Fin.last N))
        (htVertexState x_vert (γ.zHat (Fin.last N)) (γ.αHat (Fin.last N))) +
    ∑ l : Fin N,
      htVertexStageCost Q R K (r (k + l.val))
        (γ.uBar l.castSucc) (γ.v l.castSucc)
        (htVertexState x_vert (γ.zHat l.castSucc) (γ.αHat l.castSucc))

theorem htTotalCost_def {n m n_x n_θ q τ n_w N N_p : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_vert : Fin q → Fin n → ℝ)
    (lam_c : ℝ) (T k : ℕ) (r : ℕ → Fin n → ℝ)
    (γ : HTOptVariables n m n_x n_θ q τ n_w N N_p) :
    htTotalCost Q R K x_vert lam_c T k r γ =
      terminalScalingBeta lam_c T (k + N) *
          htVertexStageCost Q R K (r (k + N))
            (γ.uBar (Fin.last N)) (γ.uBar (Fin.last N))
            (htVertexState x_vert (γ.zHat (Fin.last N)) (γ.αHat (Fin.last N))) +
        ∑ l : Fin N,
          htVertexStageCost Q R K (r (k + l.val))
            (γ.uBar l.castSucc) (γ.v l.castSucc)
            (htVertexState x_vert (γ.zHat l.castSucc) (γ.αHat l.castSucc)) := by
  rfl

/-- Whenever $\lambda_c \ge 0$, the homothetic tube objective `htTotalCost` is nonnegative. -/
theorem htTotalCost_nonneg {n m n_x n_θ q τ n_w N N_p : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_vert : Fin q → Fin n → ℝ)
    {lam_c : ℝ} (hlam : 0 ≤ lam_c) (T k : ℕ) (r : ℕ → Fin n → ℝ)
    (γ : HTOptVariables n m n_x n_θ q τ n_w N N_p) :
    0 ≤ htTotalCost Q R K x_vert lam_c T k r γ := by
  rw [htTotalCost_def]
  exact add_nonneg
    (mul_nonneg (terminalScalingBeta_nonneg hlam T (k + N))
      (htVertexStageCost_nonneg Q R K _ _ _ _))
    (Finset.sum_nonneg fun _ _ ↦ htVertexStageCost_nonneg Q R K _ _ _ _)

/-- Under `IsHTBasePolytope` and $\hat{\alpha}_{l|k} \ge 0$, the vertex-based homothetic total
cost `htTotalCost` (Equations (38) and (41)) equals the exact supremum MPC cost
$J_{\mathcal{T}}(\hat{\mathbb{X}}_{N|k}^H, k) + \sum_{l=0}^{N-1}
J_{\mathcal{S}}(\hat{\mathbb{X}}_{l|k}^H, v_{l|k})$ of Equation (37). -/
theorem htTotalCost_eq_mpcHorizonCost {n m n_x n_θ q τ n_w N N_p : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (H_x : Matrix (Fin n_x) (Fin n) ℝ)
    (x_vert : Fin q → Fin n → ℝ) (lam_c : ℝ) (T k : ℕ) (r : ℕ → Fin n → ℝ)
    (γ : HTOptVariables n m n_x n_θ q τ n_w N N_p)
    (hbase : IsHTBasePolytope H_x x_vert)
    (hα_hat : ∀ l : Fin (N + 1), 0 ≤ γ.αHat l) :
    htTotalCost Q R K x_vert lam_c T k r γ =
      mpcTerminalCost Q R K lam_c T N k (r (k + N)) (γ.uBar (Fin.last N))
        (homotheticPolyhedralSet H_x (γ.zHat (Fin.last N)) (γ.αHat (Fin.last N))) +
      ∑ l : Fin N,
        mpcStageCost Q R K (r (k + l.val)) (γ.uBar l.castSucc)
          (homotheticPolyhedralSet H_x (γ.zHat l.castSucc) (γ.αHat l.castSucc))
          (γ.v l.castSucc) := by
  rw [htTotalCost_def, mpcTerminalCost_homotheticPolyhedralSet_eq Q R K hbase lam_c T N k
    (r (k + N)) (γ.zHat (Fin.last N)) (hα_hat (Fin.last N)) (γ.uBar (Fin.last N))]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
  exact (mpcStageCost_homotheticPolyhedralSet_eq_htVertexStageCost Q R K hbase
    (r (k + l.val)) (γ.zHat l.castSucc) (hα_hat l.castSucc)
    (γ.uBar l.castSucc) (γ.v l.castSucc)).symm

/-- Full constraint feasibility predicate for the homothetic tube dual adaptive MPC online
optimization problem at time step $k$ (Equation (41), `eq:HT_OptProb`), requiring simultaneous
satisfaction of Equations (12), (17a)–(17d), (24), (27), (31), and (34) with disturbance set
$\mathbb{W} = H_w.\mathrm{halfspacePolyhedron}\ h_w$. -/
def IsFeasibleHTOptProblem {n m p n_c n_x n_θ q τ n_w N N_p : ℕ} (hNp : N_p ≤ N)
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (x_vert : Fin q → Fin n → ℝ)
    (f_bar : Fin n_c → ℝ) (w_bar : Fin n_x → ℝ)
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (θ_bar_k : Fin p → ℝ) (x_hist : ℤ → Fin n → ℝ) (u_hist : ℤ → Fin m → ℝ)
    (k : ℕ) (x_k : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (γ : HTOptVariables n m n_x n_θ q τ n_w N N_p) : Prop :=
  let x_comb := combinedPredState x_hist (extendFinState γ.xHat) (k : ℤ)
  let u_comb := combinedPredInput u_hist (extendFinInput γ.uHat) (k : ℤ)
  SatisfiesSetpointSubspace sys θ_bar_k N k r γ.uBar ∧
  SatisfiesHTRSTConstraints sys Z K H_x x_vert f_bar w_bar H_θ h_θ_k N k x_k r
    γ.z γ.α (fun l : Fin N ↦ γ.v l.castSucc) γ.Λ ∧
  SatisfiesHTTerminalConstraints sys Z K H_x x_vert f_bar w_bar H_θ h_θ_k
    (γ.z (Fin.last N)) (γ.α (Fin.last N)) (γ.v (Fin.last N)) γ.ΛTerm ∧
  SatisfiesPredictedMeasurements sys K θ_bar_k N_p k x_k r
    (fun l : Fin N_p ↦ γ.v ⟨l.val, by omega⟩) γ.xHat γ.uHat ∧
  SatisfiesEPPSDualHorizon hNp H_θ h_θ_k
    (fun l : Fin N_p ↦ predictedDeltaMatrix sys H_w x_comb u_comb τ ((l.val : ℤ) + 1))
    (fun l : Fin N_p ↦ predictedDeltaRHS sys H_w h_w x_comb u_comb τ ((l.val : ℤ) + 1))
    γ.Ψθ γ.ΨΔ γ.hθHat ∧
  SatisfiesHTPSTConstraints sys K H_x x_vert w_bar H_θ N k x_k r
    (fun l : Fin N ↦ γ.v l.castSucc) (fun l : Fin N ↦ γ.hθHat l.castSucc)
    γ.zHat γ.αHat γ.ΛHat

theorem isFeasibleHTOptProblem_def {n m p n_c n_x n_θ q τ n_w N N_p : ℕ} (hNp : N_p ≤ N)
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (x_vert : Fin q → Fin n → ℝ) (f_bar : Fin n_c → ℝ)
    (w_bar : Fin n_x → ℝ) (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (θ_bar_k : Fin p → ℝ) (x_hist : ℤ → Fin n → ℝ) (u_hist : ℤ → Fin m → ℝ)
    (k : ℕ) (x_k : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (γ : HTOptVariables n m n_x n_θ q τ n_w N N_p) :
    IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ_k θ_bar_k
      x_hist u_hist k x_k r γ ↔
      let x_comb := combinedPredState x_hist (extendFinState γ.xHat) (k : ℤ)
      let u_comb := combinedPredInput u_hist (extendFinInput γ.uHat) (k : ℤ)
      SatisfiesSetpointSubspace sys θ_bar_k N k r γ.uBar ∧
      SatisfiesHTRSTConstraints sys Z K H_x x_vert f_bar w_bar H_θ h_θ_k N k x_k r
        γ.z γ.α (fun l : Fin N ↦ γ.v l.castSucc) γ.Λ ∧
      SatisfiesHTTerminalConstraints sys Z K H_x x_vert f_bar w_bar H_θ h_θ_k
        (γ.z (Fin.last N)) (γ.α (Fin.last N)) (γ.v (Fin.last N)) γ.ΛTerm ∧
      SatisfiesPredictedMeasurements sys K θ_bar_k N_p k x_k r
        (fun l : Fin N_p ↦ γ.v ⟨l.val, by omega⟩) γ.xHat γ.uHat ∧
      SatisfiesEPPSDualHorizon hNp H_θ h_θ_k
        (fun l : Fin N_p ↦ predictedDeltaMatrix sys H_w x_comb u_comb τ ((l.val : ℤ) + 1))
        (fun l : Fin N_p ↦ predictedDeltaRHS sys H_w h_w x_comb u_comb τ ((l.val : ℤ) + 1))
        γ.Ψθ γ.ΨΔ γ.hθHat ∧
      SatisfiesHTPSTConstraints sys K H_x x_vert w_bar H_θ N k x_k r
        (fun l : Fin N ↦ γ.v l.castSucc) (fun l : Fin N ↦ γ.hθHat l.castSucc)
        γ.zHat γ.αHat γ.ΛHat := by
  rfl

/-- Optimality condition for the homothetic tube dual adaptive MPC online optimization problem
(Equation (41), `eq:HT_OptProb`, solved at step 3 of Algorithm 1): $\gamma$ is feasible and
minimizes `htTotalCost` among all feasible candidates $\gamma'$. -/
def IsOptimalHTOptProblem {n m p n_c n_x n_θ q τ n_w N N_p : ℕ} (hNp : N_p ≤ N)
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (x_vert : Fin q → Fin n → ℝ) (f_bar : Fin n_c → ℝ)
    (w_bar : Fin n_x → ℝ) (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (θ_bar_k : Fin p → ℝ) (x_hist : ℤ → Fin n → ℝ) (u_hist : ℤ → Fin m → ℝ)
    (lam_c : ℝ) (T k : ℕ) (x_k : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (γ : HTOptVariables n m n_x n_θ q τ n_w N N_p) : Prop :=
  IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ_k θ_bar_k
    x_hist u_hist k x_k r γ ∧
  ∀ γ' : HTOptVariables n m n_x n_θ q τ n_w N N_p,
    IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ_k θ_bar_k
      x_hist u_hist k x_k r γ' →
    htTotalCost Q R K x_vert lam_c T k r γ ≤ htTotalCost Q R K x_vert lam_c T k r γ'

theorem isOptimalHTOptProblem_def {n m p n_c n_x n_θ q τ n_w N N_p : ℕ} (hNp : N_p ≤ N)
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (x_vert : Fin q → Fin n → ℝ) (f_bar : Fin n_c → ℝ)
    (w_bar : Fin n_x → ℝ) (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (θ_bar_k : Fin p → ℝ) (x_hist : ℤ → Fin n → ℝ) (u_hist : ℤ → Fin m → ℝ)
    (lam_c : ℝ) (T k : ℕ) (x_k : Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (γ : HTOptVariables n m n_x n_θ q τ n_w N N_p) :
    IsOptimalHTOptProblem hNp sys Z H_w h_w Q R K H_x x_vert f_bar w_bar H_θ h_θ_k θ_bar_k
      x_hist u_hist lam_c T k x_k r γ ↔
      IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ_k θ_bar_k
        x_hist u_hist k x_k r γ ∧
      ∀ γ' : HTOptVariables n m n_x n_θ q τ n_w N N_p,
        IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ_k θ_bar_k
          x_hist u_hist k x_k r γ' →
        htTotalCost Q R K x_vert lam_c T k r γ ≤ htTotalCost Q R K x_vert lam_c T k r γ' := by
  rfl

/-- Every optimal homothetic tube MPC decision variable bundle is feasible. -/
theorem IsOptimalHTOptProblem.to_isFeasible {n m p n_c n_x n_θ q τ n_w N N_p : ℕ}
    {hNp : N_p ≤ N} {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {x_vert : Fin q → Fin n → ℝ} {f_bar : Fin n_c → ℝ}
    {w_bar : Fin n_x → ℝ} {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ_k : Fin n_θ → ℝ}
    {θ_bar_k : Fin p → ℝ} {x_hist : ℤ → Fin n → ℝ} {u_hist : ℤ → Fin m → ℝ}
    {lam_c : ℝ} {T k : ℕ} {x_k : Fin n → ℝ} {r : ℕ → Fin n → ℝ}
    {γ : HTOptVariables n m n_x n_θ q τ n_w N N_p}
    (hOpt : IsOptimalHTOptProblem hNp sys Z H_w h_w Q R K H_x x_vert f_bar w_bar H_θ h_θ_k
      θ_bar_k x_hist u_hist lam_c T k x_k r γ) :
    IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ_k θ_bar_k
      x_hist u_hist k x_k r γ :=
  hOpt.1

/-- Control action $\hat{u}_{k,0}^* = K(x_k - r_k) + v_{0|k}^*$ applied to the plant at time step
$k$ by Algorithm 1 (`Alg:HT_DAMPC`, `main_ESM.tex:498`). -/
def htAppliedControl {n m n_x n_θ q τ n_w N N_p : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ) (r_k x_k : Fin n → ℝ)
    (γ : HTOptVariables n m n_x n_θ q τ n_w N N_p) : Fin m → ℝ :=
  tubeControlLaw K r_k (γ.v 0) x_k

theorem htAppliedControl_def {n m n_x n_θ q τ n_w N N_p : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ) (r_k x_k : Fin n → ℝ)
    (γ : HTOptVariables n m n_x n_θ q τ n_w N N_p) :
    htAppliedControl K r_k x_k γ = tubeControlLaw K r_k (γ.v 0) x_k := by
  rfl

/-- Whenever $N_p \ge 1$ and $\gamma_k^H$ satisfies `IsFeasibleHTOptProblem`, the applied control
`htAppliedControl` coincides with the initial predicted input $\hat{u}_{0|k}$ of Equation (27)
(Algorithm 1, `main_ESM.tex:486`). -/
theorem htAppliedControl_eq_u_hat_zero {n m p n_c n_x n_θ q τ n_w N N_p : ℕ}
    (hNp0 : 0 < N_p) (hNp : N_p ≤ N) {sys : UncertainLinearSystem n m p}
    {Z : StateInputConstraints n m n_c} {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {x_vert : Fin q → Fin n → ℝ} {f_bar : Fin n_c → ℝ} {w_bar : Fin n_x → ℝ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ_k : Fin n_θ → ℝ} {θ_bar_k : Fin p → ℝ}
    {x_hist : ℤ → Fin n → ℝ} {u_hist : ℤ → Fin m → ℝ} {k : ℕ} {x_k : Fin n → ℝ}
    {r : ℕ → Fin n → ℝ} {γ : HTOptVariables n m n_x n_θ q τ n_w N N_p}
    (hFeas : IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ_k
      θ_bar_k x_hist u_hist k x_k r γ) :
    htAppliedControl K (r k) x_k γ = γ.uHat ⟨0, hNp0⟩ := by
  have hPred := hFeas.2.2.2.1
  rw [satisfiesPredictedMeasurements_def] at hPred
  rcases hPred with ⟨hx0, hu, _⟩
  have hu0 := hu ⟨0, hNp0⟩
  have hcast : (⟨0, hNp0⟩ : Fin N_p).castSucc = (0 : Fin (N_p + 1)) := rfl
  have hv0 : (⟨(⟨0, hNp0⟩ : Fin N_p).val, by omega⟩ : Fin (N + 1)) = 0 := rfl
  rw [hu0, hcast, hx0, hv0, Nat.add_zero, htAppliedControl_def]

/-- One-step soundness of Algorithm 1 (`Alg:HT_DAMPC`): if $N \ge 1$ and $\gamma_k^H$ is feasible
for Problem (41) at time step $k$, then:
1. the current state and applied control satisfy the joint constraints
   $(x_k, \hat{u}_{k,0}^*) \in \mathbb{Z}$ (Equation (6)); and
2. for every true parameter $\theta^* \in \Theta_k$ and disturbance $w_k \in \mathbb{W}$, the
   successor state $x_{k+1} = A(\theta^*) x_k + B(\theta^*) \hat{u}_{k,0}^* + w_k$ lies in the
   first tube cross-section $\mathbb{X}_{1|k}^H$. -/
theorem htAppliedControl_mem_constraints_of_feasible {n m p n_c n_x n_θ q τ n_w N N_p : ℕ}
    (hN : 0 < N) (hNp : N_p ≤ N) {sys : UncertainLinearSystem n m p}
    {Z : StateInputConstraints n m n_c} {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {x_vert : Fin q → Fin n → ℝ} {f_bar : Fin n_c → ℝ} {w_bar : Fin n_x → ℝ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ_k : Fin n_θ → ℝ} {θ_bar_k : Fin p → ℝ}
    {x_hist : ℤ → Fin n → ℝ} {u_hist : ℤ → Fin m → ℝ} {k : ℕ} {x_k : Fin n → ℝ}
    {r : ℕ → Fin n → ℝ} {γ : HTOptVariables n m n_x n_θ q τ n_w N N_p}
    (hbase : IsHTBasePolytope H_x x_vert) (hf_bar : IsSupportBoundF Z K H_x f_bar)
    (hw_bar : IsSupportBoundW (H_w.halfspacePolyhedron h_w) H_x w_bar)
    (hFeas : IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ_k
      θ_bar_k x_hist u_hist k x_k r γ) :
    (x_k, htAppliedControl K (r k) x_k γ) ∈ Z.carrier ∧
      ∀ θ_star ∈ H_θ.halfspacePolyhedron h_θ_k,
        ∀ w_k ∈ H_w.halfspacePolyhedron h_w,
          sys.step θ_star x_k (htAppliedControl K (r k) x_k γ) w_k ∈
            homotheticPolyhedralSet H_x (γ.z ⟨1, by omega⟩) (γ.α ⟨1, by omega⟩) := by
  have hRST := ht_rst_sound hbase hf_bar hw_bar hFeas.2.1
  rw [isRobustStateTube_def] at hRST
  let l0 : Fin N := ⟨0, hN⟩
  have hl0_cast : l0.castSucc = (0 : Fin (N + 1)) := rfl
  have hl0_succ : l0.succ = (⟨1, by omega⟩ : Fin (N + 1)) := rfl
  have hx0 : x_k ∈ homotheticPolyhedralSet H_x (γ.z l0.castSucc) (γ.α l0.castSucc) := by
    rw [hl0_cast]; exact hRST.1
  have hZ := hRST.2.1 l0 x_k hx0
  simp only [l0, Nat.add_zero, hl0_cast] at hZ
  refine ⟨hZ, fun θ_star hθ w_k hw ↦ ?_⟩
  have hStep := hRST.2.2 l0 x_k hx0 θ_star hθ w_k hw
  simpa [l0, Nat.add_zero, hl0_cast, hl0_succ, htAppliedControl_def] using hStep

/-! ### Shared Closed-Loop History, Window-Bounded Lemma 1, and Row-Wise LP Updates -/

/-- Closed-loop state trajectory over $\mathbb{Z}$ formed by splicing pre-initial history
`x_pre` ($t < 0$) with the online closed-loop trajectory `x_seq` ($t \ge 0$). -/
def closedLoopStateTrajectory {n : ℕ} (x_pre : ℤ → Fin n → ℝ)
    (x_seq : ℕ → Fin n → ℝ) (t : ℤ) : Fin n → ℝ :=
  if 0 ≤ t then x_seq t.toNat else x_pre t

theorem closedLoopStateTrajectory_def {n : ℕ} (x_pre : ℤ → Fin n → ℝ)
    (x_seq : ℕ → Fin n → ℝ) (t : ℤ) :
    closedLoopStateTrajectory x_pre x_seq t =
      if 0 ≤ t then x_seq t.toNat else x_pre t := by
  rfl

@[simp]
theorem closedLoopStateTrajectory_nat {n : ℕ} (x_pre : ℤ → Fin n → ℝ)
    (x_seq : ℕ → Fin n → ℝ) (t : ℕ) :
    closedLoopStateTrajectory x_pre x_seq (t : ℤ) = x_seq t := by
  simp [closedLoopStateTrajectory]

@[simp]
theorem closedLoopStateTrajectory_of_lt_zero {n : ℕ} (x_pre : ℤ → Fin n → ℝ)
    (x_seq : ℕ → Fin n → ℝ) {t : ℤ} (ht : t < 0) :
    closedLoopStateTrajectory x_pre x_seq t = x_pre t := by
  simp [closedLoopStateTrajectory, not_le.mpr ht]

/-- Closed-loop control input trajectory over $\mathbb{Z}$ formed by splicing pre-initial input
history `u_pre` ($t < 0$) with the online MPC control sequence `u_seq` ($t \ge 0$). -/
def closedLoopInputTrajectory {m : ℕ} (u_pre : ℤ → Fin m → ℝ)
    (u_seq : ℕ → Fin m → ℝ) (t : ℤ) : Fin m → ℝ :=
  if 0 ≤ t then u_seq t.toNat else u_pre t

theorem closedLoopInputTrajectory_def {m : ℕ} (u_pre : ℤ → Fin m → ℝ)
    (u_seq : ℕ → Fin m → ℝ) (t : ℤ) :
    closedLoopInputTrajectory u_pre u_seq t =
      if 0 ≤ t then u_seq t.toNat else u_pre t := by
  rfl

@[simp]
theorem closedLoopInputTrajectory_nat {m : ℕ} (u_pre : ℤ → Fin m → ℝ)
    (u_seq : ℕ → Fin m → ℝ) (t : ℕ) :
    closedLoopInputTrajectory u_pre u_seq (t : ℤ) = u_seq t := by
  simp [closedLoopInputTrajectory]

@[simp]
theorem closedLoopInputTrajectory_of_lt_zero {m : ℕ} (u_pre : ℤ → Fin m → ℝ)
    (u_seq : ℕ → Fin m → ℝ) {t : ℤ} (ht : t < 0) :
    closedLoopInputTrajectory u_pre u_seq t = u_pre t := by
  simp [closedLoopInputTrajectory, not_le.mpr ht]

/-- Causal prefix truncation of a history signal `hist : ℤ → α` strictly before time step $k$:
agrees with `hist t` for $t < k$ and equals $0$ for $t \ge k$. -/
def causalHistory {α : Type*} [Zero α] (hist : ℤ → α) (k : ℕ) (t : ℤ) : α :=
  if t < (k : ℤ) then hist t else 0

theorem causalHistory_def {α : Type*} [Zero α] (hist : ℤ → α) (k : ℕ) :
    causalHistory hist k = fun t ↦ if t < (k : ℤ) then hist t else 0 := by rfl

theorem causalHistory_apply {α : Type*} [Zero α] (hist : ℤ → α) (k : ℕ) (t : ℤ) :
    causalHistory hist k t = if t < (k : ℤ) then hist t else 0 := by rfl

@[simp] theorem causalHistory_of_lt {α : Type*} [Zero α] (hist : ℤ → α) (k : ℕ) {t : ℤ}
    (ht : t < (k : ℤ)) : causalHistory hist k t = hist t := by simp [causalHistory_apply, ht]

@[simp] theorem causalHistory_of_ge {α : Type*} [Zero α] (hist : ℤ → α) (k : ℕ) {t : ℤ}
    (ht : (k : ℤ) ≤ t) : causalHistory hist k t = 0 := by
  simp [causalHistory_apply, not_lt.mpr ht]

theorem causalHistory_eq_of_lt {α : Type*} [Zero α] {hist hist' : ℤ → α} {k : ℕ}
    (h : ∀ t : ℤ, t < (k : ℤ) → hist t = hist' t) :
    causalHistory hist k = causalHistory hist' k := by
  ext t; by_cases ht : t < (k : ℤ)
  · simp [ht, h t ht]
  · simp [not_lt.mp ht]

/-- Replacing `x_hist` and `u_hist` with trajectories that agree strictly before time step `k`
leaves `combinedPredState` unchanged. -/
theorem combinedPredState_eq_of_lt {n : ℕ} {x_hist x_hist' : ℤ → Fin n → ℝ}
    (x_hat : ℕ → Fin n → ℝ) (k : ℕ)
    (hx : ∀ t : ℤ, t < (k : ℤ) → x_hist t = x_hist' t) :
    combinedPredState x_hist x_hat (k : ℤ) =
      combinedPredState x_hist' x_hat (k : ℤ) := by
  ext i s
  by_cases hi : 0 ≤ i
  · simp [combinedPredState_of_nonneg, hi]
  · have hlt : i < 0 := lt_of_not_ge hi
    rw [combinedPredState_of_lt_zero _ _ _ hlt, combinedPredState_of_lt_zero _ _ _ hlt]
    exact congrFun (hx ((k : ℤ) + i) (by omega)) s

/-- Replacing `u_hist` with a trajectory agreeing strictly before time step `k` leaves
`combinedPredInput` unchanged. -/
theorem combinedPredInput_eq_of_lt {m : ℕ} {u_hist u_hist' : ℤ → Fin m → ℝ}
    (u_hat : ℕ → Fin m → ℝ) (k : ℕ)
    (hu : ∀ t : ℤ, t < (k : ℤ) → u_hist t = u_hist' t) :
    combinedPredInput u_hist u_hat (k : ℤ) =
      combinedPredInput u_hist' u_hat (k : ℤ) := by
  ext i s
  by_cases hi : 0 ≤ i
  · simp [combinedPredInput_of_nonneg, hi]
  · have hlt : i < 0 := lt_of_not_ge hi
    rw [combinedPredInput_of_lt_zero _ _ _ hlt, combinedPredInput_of_lt_zero _ _ _ hlt]
    exact congrFun (hu ((k : ℤ) + i) (by omega)) s

/-- Window-bounded version of `true_param_mem_nonFalsifiedSet` (Equations (7)–(8)): if the system
dynamics hold for all $i \ge 1 - \tau$ with $w_i \in \mathbb{W}$, then for every $k \in \mathbb{N}$
the true parameter satisfies $\theta^* \in \Delta_{k+1}$. (For $\tau \le 1$, $1 - \tau \ge 0$, so
this requires only nonnegative time dynamics $i \ge 0$.) -/
theorem true_param_mem_nonFalsifiedSet_of_ge {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (W : Set (Fin n → ℝ))
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (τ : ℕ) (θ_star : Fin p → ℝ)
    (hdyn : ∀ i : ℤ, 1 - (τ : ℤ) ≤ i →
      ∃ w_i ∈ W, x (i + 1) = sys.step θ_star (x i) (u i) w_i)
    (k : ℕ) :
    θ_star ∈ nonFalsifiedSet sys W x u τ ((k : ℤ) + 1) := by
  rw [mem_nonFalsifiedSet_iff]
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hi_ge : 1 - (τ : ℤ) ≤ i := by omega
  rcases hdyn i hi_ge with ⟨w_i, hw_i, hstep⟩
  have h_eq : x (i + 1) - sys.systemA θ_star *ᵥ x i - sys.systemB θ_star *ᵥ u i = w_i := by
    rw [hstep, UncertainLinearSystem.step_def]
    ext row
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rwa [h_eq]

/-- Window-bounded **Lemma 1** (Section 3.1, citing Lorenzen et al. 2019, Theorem 14(ii)): under
any valid set-membership sequence `IsSetMembershipSequence`, if $\theta^* \in \Theta_0$ and the
true dynamics hold for all $i \ge 1 - \tau$, then $\theta^* \in \Theta_k$ for all $k \ge 0$. -/
theorem true_param_mem_setMembership_of_ge {n m p n_θ : ℕ}
    (sys : UncertainLinearSystem n m p) (W : Set (Fin n → ℝ))
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_θ₀ : Fin n_θ → ℝ)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (τ : ℕ)
    (h_θ_seq : ℕ → Fin n_θ → ℝ) (θ_star : Fin p → ℝ)
    (hθ₀ : θ_star ∈ H_θ.halfspacePolyhedron h_θ₀)
    (hdyn : ∀ i : ℤ, 1 - (τ : ℤ) ≤ i →
      ∃ w_i ∈ W, x (i + 1) = sys.step θ_star (x i) (u i) w_i)
    (hseq : IsSetMembershipSequence sys W H_θ h_θ₀ x u τ h_θ_seq) :
    ∀ k : ℕ, θ_star ∈ H_θ.halfspacePolyhedron (h_θ_seq k) := by
  rw [isSetMembershipSequence_def] at hseq
  intro k
  induction k with
  | zero =>
      rw [hseq.1]
      exact hθ₀
  | succ k ih =>
      have hΔ := true_param_mem_nonFalsifiedSet_of_ge sys W x u τ θ_star hdyn k
      exact (hseq.2 k).1 ⟨ih, hΔ⟩

/-- Explicit row-wise linear programming set-membership update
$[h_{\theta_{k+1}}]_i = \sup \{[H_\theta \theta]_i \mid \theta \in \Theta_k \cap \Delta_{k+1}\}$
at time step $k \to k + 1$ (Section 3.1, Equations (7) and (9)). -/
noncomputable def smRowwiseLPUpdate {n m p n_θ : ℕ}
    (sys : UncertainLinearSystem n m p) (W : Set (Fin n → ℝ))
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_prev : Fin n_θ → ℝ)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (τ k : ℕ) : Fin n_θ → ℝ :=
  fun i ↦ sSup ((fun θ ↦ (H_θ *ᵥ θ) i) ''
    (H_θ.halfspacePolyhedron h_prev ∩ nonFalsifiedSet sys W x u τ ((k : ℤ) + 1)))

theorem smRowwiseLPUpdate_def {n m p n_θ : ℕ}
    (sys : UncertainLinearSystem n m p) (W : Set (Fin n → ℝ))
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_prev : Fin n_θ → ℝ)
    (x : ℤ → Fin n → ℝ) (u : ℤ → Fin m → ℝ) (τ k : ℕ) :
    smRowwiseLPUpdate sys W H_θ h_prev x u τ k =
      fun i ↦ sSup ((fun θ ↦ (H_θ *ᵥ θ) i) ''
        (H_θ.halfspacePolyhedron h_prev ∩ nonFalsifiedSet sys W x u τ ((k : ℤ) + 1))) := by
  rfl

/-- Whenever $\Theta_k \cap \Delta_{k+1}$ is nonempty, `smRowwiseLPUpdate` satisfies
`IsRowwiseSetMembershipLPUpdate`. -/
theorem smRowwiseLPUpdate_isRowwise {n m p n_θ : ℕ}
    {sys : UncertainLinearSystem n m p} {W : Set (Fin n → ℝ)}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_prev : Fin n_θ → ℝ}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ} {τ k : ℕ}
    (hne : (H_θ.halfspacePolyhedron h_prev ∩
      nonFalsifiedSet sys W x u τ ((k : ℤ) + 1)).Nonempty) :
    IsRowwiseSetMembershipLPUpdate sys W H_θ h_prev x u τ k
      (smRowwiseLPUpdate sys W H_θ h_prev x u τ k) := by
  rw [isRowwiseSetMembershipLPUpdate_def]
  intro i
  rw [smRowwiseLPUpdate_def]
  refine isLUB_csSup (hne.image _) ?_
  exact ⟨h_prev i, by rintro _ ⟨θ, hθ, rfl⟩; exact hθ.1 i⟩

/-- Window-bounded `nonFalsifiedSet` equality when two histories agree up to $k + 1$ (for states)
and $k$ (for inputs). -/
theorem nonFalsifiedSet_succ_eq_of_hist_eq {n m p : ℕ}
    (sys : UncertainLinearSystem n m p) (W : Set (Fin n → ℝ))
    {x x' : ℤ → Fin n → ℝ} {u u' : ℤ → Fin m → ℝ} (τ k : ℕ)
    (hx : ∀ t : ℤ, t ≤ (k : ℤ) + 1 → x t = x' t)
    (hu : ∀ t : ℤ, t ≤ (k : ℤ) → u t = u' t) :
    nonFalsifiedSet sys W x u τ ((k : ℤ) + 1) =
      nonFalsifiedSet sys W x' u' τ ((k : ℤ) + 1) := by
  ext θ
  simp only [mem_nonFalsifiedSet_iff]
  refine forall₂_congr fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [hx (i + 1) (by omega), hx i (by omega), hu i (by omega)]

/-- Causality of `smRowwiseLPUpdate`: the update at step $k \to k+1$ depends only on states at
times $\le k + 1$ and inputs at times $\le k$. -/
theorem smRowwiseLPUpdate_eq_of_hist_eq {n m p n_θ : ℕ}
    (sys : UncertainLinearSystem n m p) (W : Set (Fin n → ℝ))
    (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (h_prev : Fin n_θ → ℝ)
    {x x' : ℤ → Fin n → ℝ} {u u' : ℤ → Fin m → ℝ} (τ k : ℕ)
    (hx : ∀ t : ℤ, t ≤ (k : ℤ) + 1 → x t = x' t)
    (hu : ∀ t : ℤ, t ≤ (k : ℤ) → u t = u' t) :
    smRowwiseLPUpdate sys W H_θ h_prev x u τ k =
      smRowwiseLPUpdate sys W H_θ h_prev x' u' τ k := by
  ext i
  simp [smRowwiseLPUpdate_def, nonFalsifiedSet_succ_eq_of_hist_eq sys W τ k hx hu]

/-- Transport of `IsFeasibleHTOptProblem` along any history agreement strictly before time $k$. -/
theorem isFeasibleHTOptProblem_congr_hist {n m p n_c n_x n_θ q τ n_w N N_p : ℕ} {hNp : N_p ≤ N}
    {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {x_vert : Fin q → Fin n → ℝ} {f_bar : Fin n_c → ℝ}
    {w_bar : Fin n_x → ℝ} {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ_k : Fin n_θ → ℝ}
    {θ_bar_k : Fin p → ℝ} {x_hist x_hist' : ℤ → Fin n → ℝ} {u_hist u_hist' : ℤ → Fin m → ℝ}
    {k : ℕ} {x_k : Fin n → ℝ} {r : ℕ → Fin n → ℝ} {γ : HTOptVariables n m n_x n_θ q τ n_w N N_p}
    (hx : ∀ t : ℤ, t < (k : ℤ) → x_hist t = x_hist' t)
    (hu : ∀ t : ℤ, t < (k : ℤ) → u_hist t = u_hist' t) :
    IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ_k θ_bar_k
        x_hist u_hist k x_k r γ ↔
      IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ_k θ_bar_k
        x_hist' u_hist' k x_k r γ := by
  have hx_eq := combinedPredState_eq_of_lt (extendFinState γ.xHat) k hx
  have hu_eq := combinedPredInput_eq_of_lt (extendFinInput γ.uHat) k hu
  simp only [isFeasibleHTOptProblem_def, hx_eq, hu_eq]

/-- Evaluating `IsFeasibleHTOptProblem` on `causalHistory` truncated at $k$ is equivalent to
evaluating it on the untruncated history `(x_hist, u_hist)`. -/
theorem isFeasibleHTOptProblem_causalHistory_iff {n m p n_c n_x n_θ q τ n_w N N_p : ℕ}
    {hNp : N_p ≤ N} {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {x_vert : Fin q → Fin n → ℝ} {f_bar : Fin n_c → ℝ}
    {w_bar : Fin n_x → ℝ} {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ_k : Fin n_θ → ℝ}
    {θ_bar_k : Fin p → ℝ} {x_hist : ℤ → Fin n → ℝ} {u_hist : ℤ → Fin m → ℝ} {k : ℕ}
    {x_k : Fin n → ℝ} {r : ℕ → Fin n → ℝ} {γ : HTOptVariables n m n_x n_θ q τ n_w N N_p} :
    IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ_k θ_bar_k
        (causalHistory x_hist k) (causalHistory u_hist k) k x_k r γ ↔
      IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ_k θ_bar_k
        x_hist u_hist k x_k r γ :=
  isFeasibleHTOptProblem_congr_hist
    (fun _ ht ↦ causalHistory_of_lt x_hist k ht)
    (fun _ ht ↦ causalHistory_of_lt u_hist k ht)

/-- Transport of `IsOptimalHTOptProblem` along any history agreement strictly before time $k$. -/
theorem isOptimalHTOptProblem_congr_hist {n m p n_c n_x n_θ q τ n_w N N_p : ℕ} {hNp : N_p ≤ N}
    {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {x_vert : Fin q → Fin n → ℝ} {f_bar : Fin n_c → ℝ}
    {w_bar : Fin n_x → ℝ} {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ_k : Fin n_θ → ℝ}
    {θ_bar_k : Fin p → ℝ} {x_hist x_hist' : ℤ → Fin n → ℝ} {u_hist u_hist' : ℤ → Fin m → ℝ}
    {lam_c : ℝ} {T k : ℕ} {x_k : Fin n → ℝ} {r : ℕ → Fin n → ℝ}
    {γ : HTOptVariables n m n_x n_θ q τ n_w N N_p}
    (hx : ∀ t : ℤ, t < (k : ℤ) → x_hist t = x_hist' t)
    (hu : ∀ t : ℤ, t < (k : ℤ) → u_hist t = u_hist' t) :
    IsOptimalHTOptProblem hNp sys Z H_w h_w Q R K H_x x_vert f_bar w_bar H_θ h_θ_k θ_bar_k
        x_hist u_hist lam_c T k x_k r γ ↔
      IsOptimalHTOptProblem hNp sys Z H_w h_w Q R K H_x x_vert f_bar w_bar H_θ h_θ_k θ_bar_k
        x_hist' u_hist' lam_c T k x_k r γ := by
  simp only [isOptimalHTOptProblem_def, isFeasibleHTOptProblem_congr_hist hx hu]

/-- Evaluating `IsOptimalHTOptProblem` on `causalHistory` truncated at $k$ is equivalent to
evaluating it on the untruncated history `(x_hist, u_hist)`. -/
theorem isOptimalHTOptProblem_causalHistory_iff {n m p n_c n_x n_θ q τ n_w N N_p : ℕ}
    {hNp : N_p ≤ N} {sys : UncertainLinearSystem n m p} {Z : StateInputConstraints n m n_c}
    {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {H_x : Matrix (Fin n_x) (Fin n) ℝ} {x_vert : Fin q → Fin n → ℝ} {f_bar : Fin n_c → ℝ}
    {w_bar : Fin n_x → ℝ} {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ_k : Fin n_θ → ℝ}
    {θ_bar_k : Fin p → ℝ} {x_hist : ℤ → Fin n → ℝ} {u_hist : ℤ → Fin m → ℝ}
    {lam_c : ℝ} {T k : ℕ} {x_k : Fin n → ℝ} {r : ℕ → Fin n → ℝ}
    {γ : HTOptVariables n m n_x n_θ q τ n_w N N_p} :
    IsOptimalHTOptProblem hNp sys Z H_w h_w Q R K H_x x_vert f_bar w_bar H_θ h_θ_k θ_bar_k
        (causalHistory x_hist k) (causalHistory u_hist k) lam_c T k x_k r γ ↔
      IsOptimalHTOptProblem hNp sys Z H_w h_w Q R K H_x x_vert f_bar w_bar H_θ h_θ_k θ_bar_k
        x_hist u_hist lam_c T k x_k r γ :=
  isOptimalHTOptProblem_congr_hist
    (fun _ ht ↦ causalHistory_of_lt x_hist k ht)
    (fun _ ht ↦ causalHistory_of_lt u_hist k ht)

/-! ### Section 5.1: Shifted Candidate and Theorem 1 for Homothetic Tubes -/

/-- Shifted feedforward control sequence $\{v_{l|k+1}\}_{l=0}^N$ constructed from a feasible HT
solution at time $k$:
* for $0 \le l < N - 1$, $v_{l|k+1} = v_{l+1|k}$;
* for $l = N - 1$, $v_{N-1|k+1} = v_{N|k} + K(r_{k+N} - z_{N|k})$ so that the stage-$(N-1)$
  control law $K(x - r_{k+N}) + v_{N-1|k+1}$ matches the terminal control law
  $K(x - z_{N|k}) + v_{N|k}$ of Proposition 3(a);
* for $l = N$, $v_{N|k+1} = v_{N|k}$. -/
def shiftHTFeedforward {n m N : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (r_kN z_N : Fin n → ℝ) (v : Fin (N + 1) → Fin m → ℝ) (l : Fin (N + 1)) : Fin m → ℝ :=
  if h1 : l.val + 1 < N then
    v ⟨l.val + 1, by omega⟩
  else if l.val < N then
    v (Fin.last N) + K *ᵥ (r_kN - z_N)
  else
    v (Fin.last N)

theorem shiftHTFeedforward_def {n m N : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (r_kN z_N : Fin n → ℝ) (v : Fin (N + 1) → Fin m → ℝ) (l : Fin (N + 1)) :
    shiftHTFeedforward K r_kN z_N v l =
      if h1 : l.val + 1 < N then
        v ⟨l.val + 1, by omega⟩
      else if l.val < N then
        v (Fin.last N) + K *ᵥ (r_kN - z_N)
      else
        v (Fin.last N) := by
  rfl

/-- Shifted homothetic tube optimization candidate $\gamma_{k+1}^H$ at time step $k + 1$
constructed from a feasible solution $\gamma_k^H$ at time step $k$ (Theorem 1, HT case). -/
def shiftHTOptVariables {n m p n_x n_θ q τ n_w N N_p : ℕ} (hNp : N_p ≤ N)
    (sys : UncertainLinearSystem n m p) (K : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) (x_next : Fin n → ℝ) (θ_bar_next : Fin p → ℝ)
    (h_θ_next : Fin n_θ → ℝ) (r : ℕ → Fin n → ℝ)
    (u_bar_next : Fin (N + 1) → Fin m → ℝ)
    (γ : HTOptVariables n m n_x n_θ q τ n_w N N_p) :
    HTOptVariables n m n_x n_θ q τ n_w N N_p :=
  let z_next : Fin (N + 1) → Fin n → ℝ := fun l ↦
    if h : l.val < N then γ.z ⟨l.val + 1, by omega⟩ else γ.z (Fin.last N)
  let α_next : Fin (N + 1) → ℝ := fun l ↦
    if h : l.val < N then γ.α ⟨l.val + 1, by omega⟩ else γ.α (Fin.last N)
  let v_next : Fin (N + 1) → Fin m → ℝ :=
    shiftHTFeedforward K (r (k + N)) (γ.z (Fin.last N)) γ.v
  let Λ_next : Fin N → Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ := fun l ↦
    if h : l.val + 1 < N then γ.Λ ⟨l.val + 1, h⟩ else γ.ΛTerm
  let v_pred : Fin N_p → Fin m → ℝ := fun l ↦ v_next ⟨l.val, by omega⟩
  { z := z_next
    α := α_next
    v := v_next
    uBar := u_bar_next
    zHat := z_next
    αHat := α_next
    Λ := Λ_next
    ΛTerm := γ.ΛTerm
    ΛHat := Λ_next
    Ψθ := fun _ ↦ 1
    ΨΔ := fun _ ↦ 0
    hθHat := fun _ ↦ h_θ_next
    xHat := predictedStateRollout sys K θ_bar_next N_p (k + 1) x_next r v_pred
    uHat := predictedInputRollout sys K θ_bar_next N_p (k + 1) x_next r v_pred }

/-- **Single-Step Recursive Feasibility for Homothetic Tubes** (Theorem 1, HT case, Section 5.1):
If Problem (41) (`IsFeasibleHTOptProblem`) is feasible at time step $k$ with solution $\gamma_k^H$,
the successor state satisfies $x_{k+1} \in \mathbb{X}_{1|k}^H$, the parameter uncertainty bound
updates to $h_{\theta_{k+1}} \le h_{\theta_k}$, and `u_bar_next` satisfies the setpoint subspace
condition (Equation (12)) at $\bar{\theta}_{k+1}$, then `shiftHTOptVariables` is a feasible
solution to Problem (41) at time step $k + 1$ for any updated state-input history `(x_hist_next,
u_hist_next)`. -/
theorem ht_step_recursive_feasibility {n m p n_c n_x n_θ q τ n_w N N_p : ℕ}
    (hN : 0 < N) (hNp : N_p ≤ N) {sys : UncertainLinearSystem n m p}
    {Z : StateInputConstraints n m n_c} {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {x_vert : Fin q → Fin n → ℝ} {f_bar : Fin n_c → ℝ} {w_bar : Fin n_x → ℝ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ_k h_θ_next : Fin n_θ → ℝ}
    {θ_bar_k θ_bar_next : Fin p → ℝ} {x_hist x_hist_next : ℤ → Fin n → ℝ}
    {u_hist u_hist_next : ℤ → Fin m → ℝ} {k : ℕ} {x_k x_next : Fin n → ℝ}
    {r : ℕ → Fin n → ℝ} {u_bar_next : Fin (N + 1) → Fin m → ℝ}
    {γ : HTOptVariables n m n_x n_θ q τ n_w N N_p}
    (hFeas : IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ_k
      θ_bar_k x_hist u_hist k x_k r γ)
    (hx_next : x_next ∈ homotheticPolyhedralSet H_x (γ.z ⟨1, by omega⟩) (γ.α ⟨1, by omega⟩))
    (hh_le : h_θ_next ≤ h_θ_k)
    (hu_bar_next : SatisfiesSetpointSubspace sys θ_bar_next N (k + 1) r u_bar_next) :
    IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ_next
      θ_bar_next x_hist_next u_hist_next (k + 1) x_next r
      (shiftHTOptVariables hNp sys K k x_next θ_bar_next h_θ_next r u_bar_next γ) := by
  rcases hFeas with ⟨_, hRST, hTerm, _, _, _⟩
  rw [satisfiesHTRSTConstraints_def] at hRST; rw [satisfiesHTTerminalConstraints_def] at hTerm
  rcases hRST with ⟨hα, hΛ_nonneg, h17a, _, h17c, h17d⟩
  rcases hTerm with ⟨hα_N, hΛ_N, h24a, h24b, h24c⟩
  set γ' := shiftHTOptVariables hNp sys K k x_next θ_bar_next h_θ_next r u_bar_next γ
  have hα' : ∀ l : Fin (N + 1), 0 ≤ γ'.α l := fun l ↦ by
    dsimp [γ', shiftHTOptVariables]; split_ifs; exacts [hα ⟨l.val + 1, by omega⟩, hα_N]
  have hΛ'_nonneg : ∀ (l : Fin N) (j : Fin q) (i : Fin n_x) (s : Fin n_θ), 0 ≤ γ'.Λ l j i s :=
    fun l j i s ↦ by
      dsimp [γ', shiftHTOptVariables]; split_ifs with h
      exacts [hΛ_nonneg ⟨l.val + 1, h⟩ j i s, hΛ_N j i s]
  have h17b' : -(H_x *ᵥ γ'.z 0) - γ'.α 0 • onesVec n_x ≤ -(H_x *ᵥ x_next) := by
    have hz0 : γ'.z 0 = γ.z ⟨1, by omega⟩ := by dsimp [γ', shiftHTOptVariables]; simp [hN]
    have hα0 : γ'.α 0 = γ.α ⟨1, by omega⟩ := by dsimp [γ', shiftHTOptVariables]; simp [hN]
    rw [hz0, hα0]; rw [mem_homotheticPolyhedralSet_iff] at hx_next
    intro i; have hi := hx_next i; rw [Matrix.mulVec_sub] at hi
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply,
      mul_one] at hi ⊢
    linarith
  have h_succ_eq (l : Fin N) (h1 : ¬ (l.val + 1 < N)) :
      (⟨l.val + 1, by omega⟩ : Fin (N + 1)) = Fin.last N := by
    ext; simp only [Fin.val_last]; omega
  have hz_lt (l : Fin N) (h1 : l.val + 1 < N) :
      γ'.z l.castSucc = γ.z (⟨l.val + 1, h1⟩ : Fin N).castSucc := by
    dsimp [γ', shiftHTOptVariables]; simp
  have hα_lt (l : Fin N) (h1 : l.val + 1 < N) :
      γ'.α l.castSucc = γ.α (⟨l.val + 1, h1⟩ : Fin N).castSucc := by
    dsimp [γ', shiftHTOptVariables]; simp
  have hv_lt (l : Fin N) (h1 : l.val + 1 < N) :
      γ'.v l.castSucc = γ.v (⟨l.val + 1, h1⟩ : Fin N).castSucc := by
    dsimp [γ', shiftHTOptVariables, shiftHTFeedforward]; simp [h1]
  have hz_last (l : Fin N) (h1 : ¬ (l.val + 1 < N)) : γ'.z l.castSucc = γ.z (Fin.last N) := by
    dsimp [γ', shiftHTOptVariables]; simp [h_succ_eq l h1]
  have hα_last (l : Fin N) (h1 : ¬ (l.val + 1 < N)) : γ'.α l.castSucc = γ.α (Fin.last N) := by
    dsimp [γ', shiftHTOptVariables]; simp [h_succ_eq l h1]
  have hv_last (l : Fin N) (h1 : ¬ (l.val + 1 < N)) :
      γ'.v l.castSucc = γ.v (Fin.last N) + K *ᵥ (r (k + N) - γ.z (Fin.last N)) := by
    dsimp [γ', shiftHTOptVariables, shiftHTFeedforward]; simp [h1]
  have hu_term (j : Fin q) :
      htVertexInput K x_vert (γ.z (Fin.last N)) (γ.α (Fin.last N)) (r (k + N))
          (γ.v (Fin.last N) + K *ᵥ (r (k + N) - γ.z (Fin.last N))) j =
        htVertexInput K x_vert (γ.z (Fin.last N)) (γ.α (Fin.last N))
          (γ.z (Fin.last N)) (γ.v (Fin.last N)) j := by
    ext s; simp only [htVertexInput_def, tubeControlLaw_def, Matrix.mulVec_sub,
      Pi.add_apply, Pi.sub_apply]; ring
  have h17a' : ∀ l : Fin N, (Z.F + Z.G * K) *ᵥ γ'.z l.castSucc +
      Z.G *ᵥ (γ'.v l.castSucc - K *ᵥ r (k + 1 + l.val)) + γ'.α l.castSucc • f_bar ≤
        onesVec n_c := fun l ↦ by
    by_cases h1 : l.val + 1 < N
    · let l' : Fin N := ⟨l.val + 1, h1⟩
      rw [hz_lt l h1, hα_lt l h1, hv_lt l h1, show k + 1 + l.val = k + l'.val by dsimp [l']; omega]
      exact h17a l'
    · rw [hz_last l h1, hα_last l h1, hv_last l h1, show k + 1 + l.val = k + N by omega]
      have h_alg : (Z.F + Z.G * K) *ᵥ γ.z (Fin.last N) + Z.G *ᵥ (γ.v (Fin.last N) +
            K *ᵥ (r (k + N) - γ.z (Fin.last N)) - K *ᵥ r (k + N)) + γ.α (Fin.last N) • f_bar =
          Z.F *ᵥ γ.z (Fin.last N) + Z.G *ᵥ γ.v (Fin.last N) + γ.α (Fin.last N) • f_bar := by
        ext s; simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
          Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]; ring
      rw [h_alg]; exact h24a
  have h17d' : ∀ (l : Fin N) (j : Fin q),
      H_x * htVertexD sys K x_vert (γ'.z l.castSucc) (γ'.α l.castSucc)
        (r (k + 1 + l.val)) (γ'.v l.castSucc) j = γ'.Λ l j * H_θ := fun l j ↦ by
    by_cases h1 : l.val + 1 < N
    · let l' : Fin N := ⟨l.val + 1, h1⟩
      have hΛ_eq : γ'.Λ l = γ.Λ l' := by dsimp [γ', shiftHTOptVariables, l']; simp [h1]
      rw [hz_lt l h1, hα_lt l h1, hv_lt l h1, hΛ_eq,
        show k + 1 + l.val = k + l'.val by dsimp [l']; omega]
      exact h17d l' j
    · have hΛ_eq : γ'.Λ l = γ.ΛTerm := by dsimp [γ', shiftHTOptVariables]; simp [h1]
      rw [hz_last l h1, hα_last l h1, hv_last l h1, hΛ_eq, show k + 1 + l.val = k + N by omega,
        htVertexD_def, hu_term j, ← htVertexD_def]
      exact h24c j
  have h17c' : ∀ (l : Fin N) (j : Fin q),
      γ'.Λ l j *ᵥ h_θ_next + H_x *ᵥ htVertexResidual sys K x_vert (γ'.z l.castSucc)
          (γ'.α l.castSucc) (r (k + 1 + l.val)) (γ'.v l.castSucc) (γ'.z l.succ) j -
        γ'.α l.succ • onesVec n_x ≤ -w_bar := fun l j ↦ by
    have hΛ_le := mulVec_mono_of_nonneg (hΛ'_nonneg l j) hh_le
    by_cases h1 : l.val + 1 < N
    · let l' : Fin N := ⟨l.val + 1, h1⟩
      have hz_s : γ'.z l.succ = γ.z l'.succ := by dsimp [γ', shiftHTOptVariables, l']; simp [h1]
      have hα_s : γ'.α l.succ = γ.α l'.succ := by dsimp [γ', shiftHTOptVariables, l']; simp [h1]
      have hΛ_eq : γ'.Λ l = γ.Λ l' := by dsimp [γ', shiftHTOptVariables, l']; simp [h1]
      intro i; have h_prev := h17c l' j i; have h_mon := hΛ_le i
      rw [hz_lt l h1, hα_lt l h1, hz_s, hα_s, hv_lt l h1, hΛ_eq,
        show k + 1 + l.val = k + l'.val by dsimp [l']; omega]
      rw [hΛ_eq] at h_mon; simp only [Pi.add_apply, Pi.sub_apply] at h_prev ⊢; linarith
    · have hz_s : γ'.z l.succ = γ.z (Fin.last N) := by dsimp [γ', shiftHTOptVariables]; simp [h1]
      have hα_s : γ'.α l.succ = γ.α (Fin.last N) := by dsimp [γ', shiftHTOptVariables]; simp [h1]
      have hΛ_eq : γ'.Λ l = γ.ΛTerm := by dsimp [γ', shiftHTOptVariables]; simp [h1]
      have hd_vert :
          htVertexResidual sys K x_vert (γ.z (Fin.last N)) (γ.α (Fin.last N)) (r (k + N))
              (γ.v (Fin.last N) + K *ᵥ (r (k + N) - γ.z (Fin.last N))) (γ.z (Fin.last N)) j =
            htVertexResidual sys K x_vert (γ.z (Fin.last N)) (γ.α (Fin.last N))
              (γ.z (Fin.last N)) (γ.v (Fin.last N)) (γ.z (Fin.last N)) j := by
        rw [htVertexResidual_def, hu_term j, ← htVertexResidual_def]
      intro i; have h_prev := h24b j i; have h_mon := hΛ_le i
      rw [hz_last l h1, hα_last l h1, hz_s, hα_s, hv_last l h1, hΛ_eq,
        show k + 1 + l.val = k + N by omega, hd_vert]
      rw [hΛ_eq] at h_mon; simp only [Pi.add_apply, Pi.sub_apply] at h_prev ⊢; linarith
  refine ⟨hu_bar_next, ?_, ?_,
    satisfiesPredictedMeasurements_rollout sys K θ_bar_next N_p (k + 1) x_next r _,
    satisfiesEPPSDualHorizon_const hNp H_θ h_θ_next _ _, ?_⟩
  · rw [satisfiesHTRSTConstraints_def]; exact ⟨hα', hΛ'_nonneg, h17a', h17b', h17c', h17d'⟩
  · rw [satisfiesHTTerminalConstraints_def]
    have hzN : γ'.z (Fin.last N) = γ.z (Fin.last N) := by dsimp [γ', shiftHTOptVariables]; simp
    have hαN : γ'.α (Fin.last N) = γ.α (Fin.last N) := by dsimp [γ', shiftHTOptVariables]; simp
    have hvN : γ'.v (Fin.last N) = γ.v (Fin.last N) := by
      dsimp [γ', shiftHTOptVariables, shiftHTFeedforward]; simp
    have hΛN : γ'.ΛTerm = γ.ΛTerm := rfl
    rw [hzN, hαN, hvN, hΛN]; refine ⟨hα_N, hΛ_N, h24a, fun j i ↦ ?_, h24c⟩
    have h_mon := mulVec_mono_of_nonneg (hΛ_N j) hh_le i; have h_prev := h24b j i
    simp only [Pi.add_apply, Pi.sub_apply] at h_prev ⊢; linarith
  · rw [satisfiesHTPSTConstraints_def]; exact ⟨hα', hΛ'_nonneg, h17b', h17d', h17c'⟩

private lemma ht_closedLoop_x_hist_agree {n : ℕ} (x_pre : ℤ → Fin n → ℝ) (x₀ : Fin n → ℝ)
    (x_hist_seq : ℕ → ℤ → Fin n → ℝ) (hx0 : x_hist_seq 0 = fun t ↦ if t = 0 then x₀ else x_pre t)
    (hx_succ : ∀ k : ℕ, x_hist_seq (k + 1) = fun t ↦
      if t = ((k + 1 : ℕ) : ℤ) then x_hist_seq (k + 1) ((k + 1 : ℕ) : ℤ) else x_hist_seq k t) :
    let x_seq : ℕ → Fin n → ℝ := fun k ↦ x_hist_seq k (k : ℤ)
    x_seq 0 = x₀ ∧ ∀ k : ℕ, ∀ t : ℤ, t ≤ (k : ℤ) →
      x_hist_seq k t = closedLoopStateTrajectory x_pre x_seq t := by
  intro x_seq; refine ⟨by simp [x_seq, hx0], fun k ↦ ?_⟩; induction k with
  | zero =>
      intro t ht; rcases eq_or_lt_of_le ht with rfl | hlt
      · exact (closedLoopStateTrajectory_nat x_pre x_seq 0).symm
      · rw [hx0]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hlt)).trans
          (closedLoopStateTrajectory_of_lt_zero x_pre x_seq hlt).symm
  | succ k ih =>
      intro t ht; rcases eq_or_lt_of_le ht with rfl | hlt
      · exact (closedLoopStateTrajectory_nat x_pre x_seq (k + 1)).symm
      · rw [hx_succ k]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)).trans (ih t (by omega))

private lemma ht_closedLoop_u_hist_agree {m : ℕ} (u_pre : ℤ → Fin m → ℝ) (u_seq : ℕ → Fin m → ℝ)
    (u_hist_seq : ℕ → ℤ → Fin m → ℝ) (hu0 : u_hist_seq 0 = u_pre)
    (hu_succ : ∀ k : ℕ, u_hist_seq (k + 1) =
      fun t ↦ if t = (k : ℤ) then u_seq k else u_hist_seq k t) :
    ∀ k : ℕ, ∀ t : ℤ, t < (k : ℤ) →
      u_hist_seq k t = closedLoopInputTrajectory u_pre u_seq t := by
  intro k; induction k with
  | zero =>
      intro t ht; rw [hu0]; exact (closedLoopInputTrajectory_of_lt_zero u_pre u_seq ht).symm
  | succ k ih =>
      intro t ht; rcases eq_or_lt_of_le (show t ≤ (k : ℤ) by omega) with rfl | hlt
      · rw [hu_succ k]; exact (ite_eq_left_iff.mpr fun h ↦ absurd rfl h).trans
          (closedLoopInputTrajectory_nat u_pre u_seq k).symm
      · rw [hu_succ k]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hlt)).trans
          (ih t hlt)

private lemma ht_closedLoop_dyn_full {n m p n_w : ℕ} (sys : UncertainLinearSystem n m p)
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
    rw [closedLoopStateTrajectory_of_lt_zero _ _ hi0,
      closedLoopInputTrajectory_of_lt_zero _ _ hi0]
    by_cases hi1 : i + 1 = 0
    · have h1 : closedLoopStateTrajectory x_pre x_seq (i + 1) = x₀ := by
        rw [hi1]; change closedLoopStateTrajectory x_pre x_seq ((0 : ℕ) : ℤ) = x₀
        rw [closedLoopStateTrajectory_nat, hx0]
      rw [h1]; simpa [hi1] using hstep
    · rw [closedLoopStateTrajectory_of_lt_zero _ _ (by omega)]; simpa [hi1] using hstep
  · have hi_eq : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg (le_of_not_gt hi0)
    have hi1_eq : ((i.toNat + 1 : ℕ) : ℤ) = i + 1 := by omega
    refine ⟨w_seq i.toNat, hw_mem i.toNat, ?_⟩
    rw [← hi1_eq, closedLoopStateTrajectory_nat, ← hi_eq, closedLoopStateTrajectory_nat,
      closedLoopInputTrajectory_nat]; exact hx_step i.toNat

private lemma ht_sm_lp_step {n m p n_θ n_w : ℕ} (sys : UncertainLinearSystem n m p)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ) (H_θ : Matrix (Fin n_θ) (Fin p) ℝ)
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
        x_full u_full τ k h_θ_next ∧ h_θ_next ≤ h_θ_k ∧
      θ_star ∈ H_θ.halfspacePolyhedron h_θ_next := by
  intro h_θ_next
  have hΔ := true_param_mem_nonFalsifiedSet_of_ge sys (H_w.halfspacePolyhedron h_w)
    x_full u_full τ θ_star hdyn_full k
  have hrow : IsRowwiseSetMembershipLPUpdate sys (H_w.halfspacePolyhedron h_w) H_θ h_θ_k
      x_full u_full τ k h_θ_next := by
    dsimp only [h_θ_next]
    rw [smRowwiseLPUpdate_eq_of_hist_eq sys (H_w.halfspacePolyhedron h_w) H_θ h_θ_k
      τ k hx_agree (fun t ht ↦ hu_agree t (by omega))]
    exact smRowwiseLPUpdate_isRowwise ⟨θ_star, hθ_k, hΔ⟩
  have hsub := rowwiseLPUpdate_subset_of_isRowwise hrow
  exact ⟨hrow, hsub.2.1, hsub.1 ⟨hθ_k, hΔ⟩⟩

/-- Per-step closed-loop invariant of **Theorem 1 (Homothetic Tubes)** at time step $k \ge 0$,
bundling Algorithm 1's applied control, plant transition, row-wise LP set-membership update,
**Lemma 1** ($\theta^* \in \Theta_k$), projected LMS estimate update (Equation (10)), Problem (41)
feasibility, joint state-input constraint satisfaction, and Assumptions 1–2 preservation on
$\Theta_k$. -/
structure HTClosedLoopStep {n m p n_c n_x n_θ q τ n_w N N_p : ℕ} (hNp : N_p ≤ N)
    (sys : UncertainLinearSystem n m p) (Z : StateInputConstraints n m n_c)
    (H_w : Matrix (Fin n_w) (Fin n) ℝ) (h_w : Fin n_w → ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (H_x : Matrix (Fin n_x) (Fin n) ℝ) (x_vert : Fin q → Fin n → ℝ) (f_bar : Fin n_c → ℝ)
    (w_bar : Fin n_x → ℝ) (H_θ : Matrix (Fin n_θ) (Fin p) ℝ) (lam_c μ_lms : ℝ)
    (θ_star : Fin p → ℝ) (w_seq : ℕ → Fin n → ℝ) (r : ℕ → Fin n → ℝ)
    (x_full : ℤ → Fin n → ℝ) (u_full : ℤ → Fin m → ℝ) (x_seq : ℕ → Fin n → ℝ)
    (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ) (θ_bar_seq : ℕ → Fin p → ℝ)
    (γ_seq : ℕ → HTOptVariables n m n_x n_θ q τ n_w N N_p) (k : ℕ) : Prop where
  /-- Applied control law $u_k = K(x_k - r_k) + v_{0|k}$ from `γ_seq k`. -/
  input_eq : u_seq k = htAppliedControl K (r k) (x_seq k) (γ_seq k)
  /-- True plant state transition $x_{k+1} = A(\theta^*) x_k + B(\theta^*) u_k + w_k$. -/
  state_step : x_seq (k + 1) = sys.step θ_star (x_seq k) (u_seq k) (w_seq k)
  /-- Row-wise set-membership LP parameter update (Equations (7) and (9)). -/
  rowwise_lp : IsRowwiseSetMembershipLPUpdate sys (H_w.halfspacePolyhedron h_w) H_θ (h_θ_seq k)
    x_full u_full τ k (h_θ_seq (k + 1))
  /-- Non-increasing polyhedral bound $h_{\theta_{k+1}} \le h_{\theta_k}$. -/
  h_theta_mono : h_θ_seq (k + 1) ≤ h_θ_seq k
  /-- **Lemma 1** membership of the true parameter $\theta^* \in \Theta_k$. -/
  true_param_mem : θ_star ∈ H_θ.halfspacePolyhedron (h_θ_seq k)
  /-- Projected LMS parameter estimate update (Equation (10)). -/
  lms_step : θ_bar_seq (k + 1) = lmsUpdate sys μ_lms (H_θ.halfspacePolyhedron (h_θ_seq (k + 1)))
    (θ_bar_seq k) (x_seq k) (u_seq k) (x_seq (k + 1))
  /-- Parameter estimate inclusion $\bar{\theta}_k \in \Theta_k$. -/
  theta_bar_mem : θ_bar_seq k ∈ H_θ.halfspacePolyhedron (h_θ_seq k)
  /-- Online optimization Problem (41) feasibility at step $k$. -/
  feasible : IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ (h_θ_seq k)
    (θ_bar_seq k) x_full u_full k (x_seq k) r (γ_seq k)
  /-- Closed-loop state-input constraint satisfaction $(x_k, u_k) \in \mathbb{Z}$. -/
  safe : (x_seq k, u_seq k) ∈ Z.carrier
  /-- Preservation of Assumption 1 (`As:Feedback`) on $\Theta_k$. -/
  stabilizing : IsAsymptoticallyStabilizingGain sys (H_θ.halfspacePolyhedron (h_θ_seq k)) K
  /-- Preservation of Assumption 2 (`As:Hx`) on $\Theta_k$. -/
  contractive : IsContractiveTubeMatrix sys (H_θ.halfspacePolyhedron (h_θ_seq k)) K H_x lam_c

private theorem ht_closedLoop_engine {n m p n_c n_x n_θ q τ n_w N N_p : ℕ}
    (hN : 0 < N) (hNp : N_p ≤ N) {sys : UncertainLinearSystem n m p}
    {Z : StateInputConstraints n m n_c} {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {x_vert : Fin q → Fin n → ℝ} {f_bar : Fin n_c → ℝ} {w_bar : Fin n_x → ℝ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ₀ : Fin n_θ → ℝ} {lam_c : ℝ}
    (hbase : IsHTBasePolytope H_x x_vert) (hf_bar : IsSupportBoundF Z K H_x f_bar)
    (hw_bar : IsSupportBoundW (H_w.halfspacePolyhedron h_w) H_x w_bar)
    (hAs1 : IsAsymptoticallyStabilizingGain sys (H_θ.halfspacePolyhedron h_θ₀) K)
    (hAs2 : IsContractiveTubeMatrix sys (H_θ.halfspacePolyhedron h_θ₀) K H_x lam_c)
    (μ_lms : ℝ) {x_pre : ℤ → Fin n → ℝ} {u_pre : ℤ → Fin m → ℝ} {θ_star θ_bar₀ : Fin p → ℝ}
    (hθ₀ : θ_star ∈ H_θ.halfspacePolyhedron h_θ₀)
    (hθ_bar₀ : θ_bar₀ ∈ H_θ.halfspacePolyhedron h_θ₀) {w_seq : ℕ → Fin n → ℝ}
    (hw_mem : ∀ k : ℕ, w_seq k ∈ H_w.halfspacePolyhedron h_w) {x₀ : Fin n → ℝ}
    (hdyn_pre : ∀ i : ℤ, 1 - (τ : ℤ) ≤ i → i < 0 → ∃ w_i ∈ H_w.halfspacePolyhedron h_w,
      (if i + 1 = 0 then x₀ else x_pre (i + 1)) = sys.step θ_star (x_pre i) (u_pre i) w_i)
    {r : ℕ → Fin n → ℝ} (hSetpoint : ∀ θ_bar ∈ H_θ.halfspacePolyhedron h_θ₀, ∀ t : ℕ,
      ∃ u_bar : Fin (N + 1) → Fin m → ℝ, SatisfiesSetpointSubspace sys θ_bar N t r u_bar)
    {γ₀ : HTOptVariables n m n_x n_θ q τ n_w N N_p}
    (hFeas₀ : IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ₀
      θ_bar₀ x_pre u_pre 0 x₀ r γ₀)
    (stepGamma : (Fin n_θ → ℝ) → (Fin p → ℝ) → (ℤ → Fin n → ℝ) → (ℤ → Fin m → ℝ) → ℕ →
      (Fin n → ℝ) → HTOptVariables n m n_x n_θ q τ n_w N N_p →
      HTOptVariables n m n_x n_θ q τ n_w N N_p)
    (hStepGamma : ∀ {h_θ θ_bar x_hist u_hist k x_k γ_cand}, IsFeasibleHTOptProblem hNp sys Z H_w
        h_w K H_x x_vert f_bar w_bar H_θ h_θ θ_bar x_hist u_hist k x_k r γ_cand →
      IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ θ_bar
        x_hist u_hist k x_k r (stepGamma h_θ θ_bar x_hist u_hist k x_k γ_cand)) :
    ∃ (x_seq : ℕ → Fin n → ℝ) (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ)
      (θ_bar_seq : ℕ → Fin p → ℝ) (γ_seq : ℕ → HTOptVariables n m n_x n_θ q τ n_w N N_p),
      let x_full := closedLoopStateTrajectory x_pre x_seq
      let u_full := closedLoopInputTrajectory u_pre u_seq
      x_seq 0 = x₀ ∧ h_θ_seq 0 = h_θ₀ ∧ θ_bar_seq 0 = θ_bar₀ ∧ γ_seq 0 = γ₀ ∧
      IsSetMembershipSequence sys (H_w.halfspacePolyhedron h_w) H_θ h_θ₀ x_full u_full τ h_θ_seq ∧
      (∀ k : ℕ, ∃ u_bar_next,
        SatisfiesSetpointSubspace sys (θ_bar_seq (k + 1)) N (k + 1) r u_bar_next ∧
        γ_seq (k + 1) = stepGamma (h_θ_seq (k + 1)) (θ_bar_seq (k + 1))
          (causalHistory x_full (k + 1)) (causalHistory u_full (k + 1)) (k + 1) (x_seq (k + 1))
          (shiftHTOptVariables hNp sys K k (x_seq (k + 1)) (θ_bar_seq (k + 1)) (h_θ_seq (k + 1)) r
            u_bar_next (γ_seq k))) ∧
      (∀ k : ℕ, HTClosedLoopStep hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ lam_c μ_lms
        θ_star w_seq r x_full u_full x_seq u_seq h_θ_seq θ_bar_seq γ_seq k) := by
  classical
  let pickSetpoint : (Fin p → ℝ) → ℕ → Fin (N + 1) → Fin m → ℝ := fun θ_bar t ↦
    if h : θ_bar ∈ H_θ.halfspacePolyhedron h_θ₀ then Classical.choose (hSetpoint θ_bar h t) else 0
  let State := (ℤ → Fin n → ℝ) × (ℤ → Fin m → ℝ) × (Fin n_θ → ℝ) × (Fin p → ℝ) ×
    HTOptVariables n m n_x n_θ q τ n_w N N_p
  let seq : ℕ → State :=
    Nat.rec (fun t ↦ if t = 0 then x₀ else x_pre t, u_pre, h_θ₀, θ_bar₀, γ₀) (fun k prev ↦
      let x_k := prev.1 (k : ℤ); let u_k := htAppliedControl K (r k) x_k prev.2.2.2.2
      let u_hist_next : ℤ → Fin m → ℝ := fun t ↦ if t = (k : ℤ) then u_k else prev.2.1 t
      let x_next := sys.step θ_star x_k u_k (w_seq k)
      let x_hist_next : ℤ → Fin n → ℝ :=
        fun t ↦ if t = ((k + 1 : ℕ) : ℤ) then x_next else prev.1 t
      let h_θ_next := smRowwiseLPUpdate sys (H_w.halfspacePolyhedron h_w) H_θ prev.2.2.1
        x_hist_next u_hist_next τ k
      let θ_bar_next := lmsUpdate sys μ_lms (H_θ.halfspacePolyhedron h_θ_next) prev.2.2.2.1
        x_k u_k x_next
      let γ_cand := shiftHTOptVariables hNp sys K k x_next θ_bar_next h_θ_next r
        (pickSetpoint θ_bar_next (k + 1)) prev.2.2.2.2
      (x_hist_next, u_hist_next, h_θ_next, θ_bar_next,
        stepGamma h_θ_next θ_bar_next (causalHistory x_hist_next (k + 1))
          (causalHistory u_hist_next (k + 1)) (k + 1) x_next γ_cand))
  let x_seq : ℕ → Fin n → ℝ := fun k ↦ (seq k).1 (k : ℤ)
  let u_seq : ℕ → Fin m → ℝ := fun k ↦ htAppliedControl K (r k) (x_seq k) (seq k).2.2.2.2
  let h_θ_seq : ℕ → Fin n_θ → ℝ := fun k ↦ (seq k).2.2.1
  let θ_bar_seq : ℕ → Fin p → ℝ := fun k ↦ (seq k).2.2.2.1
  let γ_seq : ℕ → HTOptVariables n m n_x n_θ q τ n_w N N_p := fun k ↦ (seq k).2.2.2.2
  let x_full := closedLoopStateTrajectory x_pre x_seq
  let u_full := closedLoopInputTrajectory u_pre u_seq
  have hx_step : ∀ k : ℕ, x_seq (k + 1) = sys.step θ_star (x_seq k) (u_seq k) (w_seq k) :=
    fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hθ_bar_step : ∀ k : ℕ, θ_bar_seq (k + 1) =
      lmsUpdate sys μ_lms (H_θ.halfspacePolyhedron (h_θ_seq (k + 1))) (θ_bar_seq k)
        (x_seq k) (u_seq k) (x_seq (k + 1)) := fun k ↦ by rw [hx_step k]
  have hγ_step : ∀ k : ℕ, γ_seq (k + 1) = stepGamma (h_θ_seq (k + 1)) (θ_bar_seq (k + 1))
      (causalHistory (seq (k + 1)).1 (k + 1)) (causalHistory (seq (k + 1)).2.1 (k + 1))
      (k + 1) (x_seq (k + 1)) (shiftHTOptVariables hNp sys K k (x_seq (k + 1))
        (θ_bar_seq (k + 1)) (h_θ_seq (k + 1)) r (pickSetpoint (θ_bar_seq (k + 1)) (k + 1))
        (γ_seq k)) := fun k ↦ by rw [hx_step k]
  obtain ⟨hx0_eq, hx_agree⟩ := ht_closedLoop_x_hist_agree x_pre x₀ (fun k ↦ (seq k).1) rfl
    (fun k ↦ funext fun t ↦ by
      change (if t = ((k + 1 : ℕ) : ℤ) then sys.step θ_star (x_seq k) (u_seq k) (w_seq k)
        else (seq k).1 t) = _; rw [← hx_step k])
  have hx0' : x_seq 0 = x₀ := hx0_eq
  have hu_agree := ht_closedLoop_u_hist_agree u_pre u_seq (fun k ↦ (seq k).2.1) rfl (fun _ ↦ rfl)
  have hdyn_full := ht_closedLoop_dyn_full sys H_w h_w τ θ_star x_pre u_pre x_seq u_seq w_seq x₀
    hx0' hw_mem hdyn_pre hx_step
  have hInv : ∀ k : ℕ, θ_star ∈ H_θ.halfspacePolyhedron (h_θ_seq k) ∧ h_θ_seq k ≤ h_θ₀ ∧
      θ_bar_seq k ∈ H_θ.halfspacePolyhedron (h_θ_seq k) ∧
      IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ (h_θ_seq k)
        (θ_bar_seq k) x_full u_full k (x_seq k) r (γ_seq k) ∧
      (x_seq k, u_seq k) ∈ Z.carrier := by
    intro k; induction k with
    | zero =>
        have hFeas0_full := (isFeasibleHTOptProblem_congr_hist
          (fun _ ht ↦ (closedLoopStateTrajectory_of_lt_zero x_pre x_seq ht).symm)
          (fun _ ht ↦ (closedLoopInputTrajectory_of_lt_zero u_pre u_seq ht).symm)).mp hFeas₀
        change IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ
          (h_θ_seq 0) (θ_bar_seq 0) x_full u_full 0 x₀ r (γ_seq 0) at hFeas0_full
        rw [← hx0'] at hFeas0_full
        exact ⟨hθ₀, le_rfl, hθ_bar₀, hFeas0_full,
          (htAppliedControl_mem_constraints_of_feasible hN hNp hbase hf_bar hw_bar hFeas0_full).1⟩
    | succ k ih =>
        rcases ih with ⟨hθ_k, hhle_k, _, hFeas_k, _⟩
        have hx_next := (htAppliedControl_mem_constraints_of_feasible hN hNp hbase hf_bar hw_bar
          hFeas_k).2 θ_star hθ_k (w_seq k) (hw_mem k)
        rw [← hx_step k] at hx_next
        obtain ⟨_, hh_step_le, hθ_next⟩ := ht_sm_lp_step sys H_w h_w H_θ τ θ_star
          x_full u_full hdyn_full k (h_θ_seq k) (seq (k + 1)).1 (seq (k + 1)).2.1
          (hx_agree (k + 1)) (hu_agree (k + 1)) hθ_k
        have hhle_next : h_θ_seq (k + 1) ≤ h_θ₀ := le_trans hh_step_le hhle_k
        have hθ_bar_next : θ_bar_seq (k + 1) ∈ H_θ.halfspacePolyhedron (h_θ_seq (k + 1)) := by
          rw [hθ_bar_step k]
          exact lmsUpdate_mem_halfspacePolyhedron sys μ_lms ⟨θ_star, hθ_next⟩ _ _ _ _
        have hθ_bar_next₀ := halfspacePolyhedron_mono hhle_next hθ_bar_next
        have hu_bar_next : SatisfiesSetpointSubspace sys (θ_bar_seq (k + 1)) N (k + 1) r
            (pickSetpoint (θ_bar_seq (k + 1)) (k + 1)) := by
          dsimp only [pickSetpoint]; split_ifs
          exact Classical.choose_spec (hSetpoint _ hθ_bar_next₀ _)
        have hFeas_causal := hStepGamma (ht_step_recursive_feasibility hN hNp
          (x_hist_next := causalHistory (seq (k + 1)).1 (k + 1))
          (u_hist_next := causalHistory (seq (k + 1)).2.1 (k + 1))
          hFeas_k hx_next hh_step_le hu_bar_next)
        rw [← hγ_step k] at hFeas_causal
        have hFeas_next := (isFeasibleHTOptProblem_congr_hist
          (fun t ht ↦ hx_agree (k + 1) t (by omega)) (hu_agree (k + 1))).mp
          (isFeasibleHTOptProblem_causalHistory_iff.mp hFeas_causal)
        exact ⟨hθ_next, hhle_next, hθ_bar_next, hFeas_next,
          (htAppliedControl_mem_constraints_of_feasible hN hNp hbase hf_bar hw_bar hFeas_next).1⟩
  have hRowwise_all : ∀ k : ℕ, IsRowwiseSetMembershipLPUpdate sys (H_w.halfspacePolyhedron h_w)
      H_θ (h_θ_seq k) x_full u_full τ k (h_θ_seq (k + 1)) := fun k ↦
    (ht_sm_lp_step sys H_w h_w H_θ τ θ_star x_full u_full hdyn_full k (h_θ_seq k)
      (seq (k + 1)).1 (seq (k + 1)).2.1 (hx_agree (k + 1)) (hu_agree (k + 1)) (hInv k).1).1
  have hSMSeq : IsSetMembershipSequence sys (H_w.halfspacePolyhedron h_w) H_θ h_θ₀
      x_full u_full τ h_θ_seq := by
    rw [isSetMembershipSequence_def]
    exact ⟨rfl, fun k ↦
      let h := rowwiseLPUpdate_subset_of_isRowwise (hRowwise_all k); ⟨h.1, h.2.2⟩⟩
  have hStepEq : ∀ k : ℕ, ∃ u_bar_next,
      SatisfiesSetpointSubspace sys (θ_bar_seq (k + 1)) N (k + 1) r u_bar_next ∧
      γ_seq (k + 1) = stepGamma (h_θ_seq (k + 1)) (θ_bar_seq (k + 1))
        (causalHistory x_full (k + 1)) (causalHistory u_full (k + 1)) (k + 1) (x_seq (k + 1))
        (shiftHTOptVariables hNp sys K k (x_seq (k + 1)) (θ_bar_seq (k + 1)) (h_θ_seq (k + 1)) r
          u_bar_next (γ_seq k)) := fun k ↦ by
    have hθ_bar_next₀ := halfspacePolyhedron_mono (hInv (k + 1)).2.1 (hInv (k + 1)).2.2.1
    refine ⟨pickSetpoint (θ_bar_seq (k + 1)) (k + 1), by
      dsimp only [pickSetpoint]; split_ifs
      exact Classical.choose_spec (hSetpoint _ hθ_bar_next₀ _),
      by rw [hγ_step k, causalHistory_eq_of_lt (fun t ht ↦ hx_agree (k + 1) t (by omega)),
        causalHistory_eq_of_lt (hu_agree (k + 1))]⟩
  refine ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, γ_seq, hx0', rfl, rfl, rfl, hSMSeq, hStepEq,
    fun k ↦ ?_⟩
  rcases hInv k with ⟨_, hhle_k, hθ_bar_k, hFeas_k, hSafe_k⟩
  have hθ_lem1 := true_param_mem_setMembership_of_ge sys (H_w.halfspacePolyhedron h_w) H_θ h_θ₀
    x_full u_full τ h_θ_seq θ_star hθ₀ hdyn_full hSMSeq k
  have hsub_k := rowwiseLPUpdate_subset_of_isRowwise (hRowwise_all k)
  have hΘ_sub₀ : H_θ.halfspacePolyhedron (h_θ_seq k) ⊆ H_θ.halfspacePolyhedron h_θ₀ :=
    halfspacePolyhedron_mono hhle_k
  exact ⟨rfl, hx_step k, hRowwise_all k, hsub_k.2.1, hθ_lem1, hθ_bar_step k, hθ_bar_k,
    hFeas_k, hSafe_k,
    by rw [isAsymptoticallyStabilizingGain_def] at hAs1 ⊢; exact fun θ hθ x ↦ hAs1 θ (hΘ_sub₀ hθ) x,
    by rw [isContractiveTubeMatrix_def] at hAs2 ⊢
       exact ⟨hAs2.1, hAs2.2.1, fun θ hθ x hx ↦ hAs2.2.2 θ (hΘ_sub₀ hθ) x hx⟩⟩

/-- **Theorem 1 (Homothetic Tubes)** (Section 5.1, `main_ESM.tex:553–555`):
Assume **Assumption 1** (`As:Feedback`, `IsAsymptoticallyStabilizingGain`) and **Assumption 2**
(`As:Hx`, `IsContractiveTubeMatrix`) hold for `(K, H_x, lam_c)` on $\Theta_0 =
H_\theta.\mathrm{halfspacePolyhedron}\ h_{\theta_0}$, that $\theta^*, \bar{\theta}_0 \in \Theta_0$,
that the pre-initial measurement history satisfies the dynamics for $1 - \tau \le i < 0$, that
the setpoint subspace (Equation (12)) admits solutions for all estimates in $\Theta_0$, and that
Problem (41) (`IsFeasibleHTOptProblem`) is feasible at $k = 0$ with `(x₀, γ₀)`. Then there exist
closed-loop state and applied-control sequences `(x_seq, u_seq)`, row-wise LP set-membership
bounds `h_θ_seq`, Euclidean-projected LMS estimates `θ_bar_seq` (Equation (10)), and MPC
decision variables `γ_seq` evolving according to Algorithm 1 such that at every $k \ge 0$:
1. $u_k = \hat{u}_{k,0}^*$ and $x_{k+1} = A(\theta^*) x_k + B(\theta^*) u_k + w_k$;
2. `{h_θ_seq}` satisfies `IsRowwiseSetMembershipLPUpdate` and `IsSetMembershipSequence`, whence
   $\theta^* \in \Theta_k$ by **Lemma 1**;
3. $\bar{\theta}_{k+1}$ is updated by `lmsUpdate` (Equation (10)) onto $\Theta_{k+1}$ with
   $\bar{\theta}_k \in \Theta_k$;
4. Problem (41) (`IsFeasibleHTOptProblem`) is feasible at time $k$ along the closed-loop history;
5. the closed-loop system satisfies $(x_k, u_k) \in \mathbb{Z}$ (Equation (6)); and
6. Assumptions 1 and 2 continue to hold on the shrunk parameter set $\Theta_k$. -/
theorem ht_dual_adaptive_mpc_recursive_feasibility_and_safety {n m p n_c n_x n_θ q τ n_w N N_p : ℕ}
    (hN : 0 < N) (hNp : N_p ≤ N) {sys : UncertainLinearSystem n m p}
    {Z : StateInputConstraints n m n_c} {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {x_vert : Fin q → Fin n → ℝ} {f_bar : Fin n_c → ℝ} {w_bar : Fin n_x → ℝ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ₀ : Fin n_θ → ℝ} {lam_c : ℝ}
    (hbase : IsHTBasePolytope H_x x_vert) (hf_bar : IsSupportBoundF Z K H_x f_bar)
    (hw_bar : IsSupportBoundW (H_w.halfspacePolyhedron h_w) H_x w_bar)
    (hAs1 : IsAsymptoticallyStabilizingGain sys (H_θ.halfspacePolyhedron h_θ₀) K)
    (hAs2 : IsContractiveTubeMatrix sys (H_θ.halfspacePolyhedron h_θ₀) K H_x lam_c)
    (μ_lms : ℝ) {x_pre : ℤ → Fin n → ℝ} {u_pre : ℤ → Fin m → ℝ} {θ_star θ_bar₀ : Fin p → ℝ}
    (hθ₀ : θ_star ∈ H_θ.halfspacePolyhedron h_θ₀)
    (hθ_bar₀ : θ_bar₀ ∈ H_θ.halfspacePolyhedron h_θ₀) {w_seq : ℕ → Fin n → ℝ}
    (hw_mem : ∀ k : ℕ, w_seq k ∈ H_w.halfspacePolyhedron h_w) {x₀ : Fin n → ℝ}
    (hdyn_pre : ∀ i : ℤ, 1 - (τ : ℤ) ≤ i → i < 0 → ∃ w_i ∈ H_w.halfspacePolyhedron h_w,
      (if i + 1 = 0 then x₀ else x_pre (i + 1)) = sys.step θ_star (x_pre i) (u_pre i) w_i)
    {r : ℕ → Fin n → ℝ} (hSetpoint : ∀ θ_bar ∈ H_θ.halfspacePolyhedron h_θ₀, ∀ t : ℕ,
      ∃ u_bar : Fin (N + 1) → Fin m → ℝ, SatisfiesSetpointSubspace sys θ_bar N t r u_bar)
    {γ₀ : HTOptVariables n m n_x n_θ q τ n_w N N_p}
    (hFeas₀ : IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ₀
      θ_bar₀ x_pre u_pre 0 x₀ r γ₀) :
    ∃ (x_seq : ℕ → Fin n → ℝ) (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ)
      (θ_bar_seq : ℕ → Fin p → ℝ) (γ_seq : ℕ → HTOptVariables n m n_x n_θ q τ n_w N N_p),
      let x_full := closedLoopStateTrajectory x_pre x_seq
      let u_full := closedLoopInputTrajectory u_pre u_seq
      x_seq 0 = x₀ ∧ h_θ_seq 0 = h_θ₀ ∧ θ_bar_seq 0 = θ_bar₀ ∧ γ_seq 0 = γ₀ ∧
      IsSetMembershipSequence sys (H_w.halfspacePolyhedron h_w) H_θ h_θ₀ x_full u_full τ h_θ_seq ∧
      (∀ k : ℕ,
        u_seq k = htAppliedControl K (r k) (x_seq k) (γ_seq k) ∧
        x_seq (k + 1) = sys.step θ_star (x_seq k) (u_seq k) (w_seq k) ∧
        IsRowwiseSetMembershipLPUpdate sys (H_w.halfspacePolyhedron h_w) H_θ (h_θ_seq k)
          x_full u_full τ k (h_θ_seq (k + 1)) ∧
        h_θ_seq (k + 1) ≤ h_θ_seq k ∧ θ_star ∈ H_θ.halfspacePolyhedron (h_θ_seq k) ∧
        θ_bar_seq (k + 1) = lmsUpdate sys μ_lms (H_θ.halfspacePolyhedron (h_θ_seq (k + 1)))
          (θ_bar_seq k) (x_seq k) (u_seq k) (x_seq (k + 1)) ∧
        θ_bar_seq k ∈ H_θ.halfspacePolyhedron (h_θ_seq k) ∧
        IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ (h_θ_seq k)
          (θ_bar_seq k) x_full u_full k (x_seq k) r (γ_seq k) ∧
        (x_seq k, u_seq k) ∈ Z.carrier ∧
        IsAsymptoticallyStabilizingGain sys (H_θ.halfspacePolyhedron (h_θ_seq k)) K ∧
        IsContractiveTubeMatrix sys (H_θ.halfspacePolyhedron (h_θ_seq k)) K H_x lam_c) := by
  obtain ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, γ_seq, hx0, hh0, htb0, hγ0, hSMSeq, _, hAll⟩ :=
    ht_closedLoop_engine hN hNp hbase hf_bar hw_bar hAs1 hAs2 μ_lms hθ₀ hθ_bar₀
      hw_mem hdyn_pre hSetpoint hFeas₀ (fun _ _ _ _ _ _ γ_cand ↦ γ_cand) (fun h ↦ h)
  exact ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, γ_seq, hx0, hh0, htb0, hγ0, hSMSeq, fun k ↦
    let s := hAll k
    ⟨s.input_eq, s.state_step, s.rowwise_lp, s.h_theta_mono, s.true_param_mem, s.lms_step,
      s.theta_bar_mem, s.feasible, s.safe, s.stabilizing, s.contractive⟩⟩

/-- Right-inverse corollary of **Theorem 1 (Homothetic Tubes)** deriving setpoint subspace
feasibility (Equation (12)) on all $\theta \in \Theta_0$ via
`exists_setpointSubspace_of_rightInverse` (Section 3.2, `main_ESM.tex:210`). -/
theorem ht_dual_adaptive_mpc_of_rightInverse {n m p n_c n_x n_θ q τ n_w N N_p : ℕ}
    (hN : 0 < N) (hNp : N_p ≤ N) {sys : UncertainLinearSystem n m p}
    {Z : StateInputConstraints n m n_c} {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {x_vert : Fin q → Fin n → ℝ} {f_bar : Fin n_c → ℝ} {w_bar : Fin n_x → ℝ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ₀ : Fin n_θ → ℝ} {lam_c : ℝ}
    (hbase : IsHTBasePolytope H_x x_vert) (hf_bar : IsSupportBoundF Z K H_x f_bar)
    (hw_bar : IsSupportBoundW (H_w.halfspacePolyhedron h_w) H_x w_bar)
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
    {r : ℕ → Fin n → ℝ} {γ₀ : HTOptVariables n m n_x n_θ q τ n_w N N_p}
    (hFeas₀ : IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ₀
      θ_bar₀ x_pre u_pre 0 x₀ r γ₀) :
    ∃ (x_seq : ℕ → Fin n → ℝ) (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ)
      (θ_bar_seq : ℕ → Fin p → ℝ) (γ_seq : ℕ → HTOptVariables n m n_x n_θ q τ n_w N N_p),
      let x_full := closedLoopStateTrajectory x_pre x_seq
      let u_full := closedLoopInputTrajectory u_pre u_seq
      x_seq 0 = x₀ ∧ h_θ_seq 0 = h_θ₀ ∧ θ_bar_seq 0 = θ_bar₀ ∧ γ_seq 0 = γ₀ ∧
      IsSetMembershipSequence sys (H_w.halfspacePolyhedron h_w) H_θ h_θ₀ x_full u_full τ h_θ_seq ∧
      (∀ k : ℕ,
        u_seq k = htAppliedControl K (r k) (x_seq k) (γ_seq k) ∧
        x_seq (k + 1) = sys.step θ_star (x_seq k) (u_seq k) (w_seq k) ∧
        IsRowwiseSetMembershipLPUpdate sys (H_w.halfspacePolyhedron h_w) H_θ (h_θ_seq k)
          x_full u_full τ k (h_θ_seq (k + 1)) ∧
        h_θ_seq (k + 1) ≤ h_θ_seq k ∧ θ_star ∈ H_θ.halfspacePolyhedron (h_θ_seq k) ∧
        θ_bar_seq (k + 1) = lmsUpdate sys μ_lms (H_θ.halfspacePolyhedron (h_θ_seq (k + 1)))
          (θ_bar_seq k) (x_seq k) (u_seq k) (x_seq (k + 1)) ∧
        θ_bar_seq k ∈ H_θ.halfspacePolyhedron (h_θ_seq k) ∧
        IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ (h_θ_seq k)
          (θ_bar_seq k) x_full u_full k (x_seq k) r (γ_seq k) ∧
        (x_seq k, u_seq k) ∈ Z.carrier ∧
        IsAsymptoticallyStabilizingGain sys (H_θ.halfspacePolyhedron (h_θ_seq k)) K ∧
        IsContractiveTubeMatrix sys (H_θ.halfspacePolyhedron (h_θ_seq k)) K H_x lam_c) :=
  ht_dual_adaptive_mpc_recursive_feasibility_and_safety hN hNp hbase hf_bar hw_bar
    hAs1 hAs2 μ_lms hθ₀ hθ_bar₀ hw_mem hdyn_pre
    (fun θ_bar hθ t ↦ let ⟨_, hB⟩ := hB_right θ_bar hθ
      exists_setpointSubspace_of_rightInverse sys θ_bar N t r hB)
    hFeas₀

/-- **Theorem 1 (Homothetic Tubes, Closed-Loop Controller Formulation)** (Algorithm 1 and
Section 5.1, `main_ESM.tex:494–498, 553–555`): for any online causal solver `mpcStep` returning a
feasible decision bundle for Problem (41) (`IsFeasibleHTOptProblem`) whenever one exists, if
Problem (41) is initially feasible at $k = 0$, then in the resulting closed-loop system driven at
every step $k \ge 0$ by `mpcStep` on `(h_θ_seq k, θ_bar_seq k, causalHistory x_full k,
causalHistory u_full k, k, x_seq k)`, Problem (41) remains feasible at all $k \ge 0$, **Lemma 1**
and Assumptions 1–2 hold for all $k \ge 0$, and $(x_k, u_k) \in \mathbb{Z}$ for all $k \ge 0$. -/
theorem ht_mpc_controller_recursive_feasibility_and_safety {n m p n_c n_x n_θ q τ n_w N N_p : ℕ}
    (hN : 0 < N) (hNp : N_p ≤ N) {sys : UncertainLinearSystem n m p}
    {Z : StateInputConstraints n m n_c} {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {x_vert : Fin q → Fin n → ℝ} {f_bar : Fin n_c → ℝ} {w_bar : Fin n_x → ℝ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ₀ : Fin n_θ → ℝ} {lam_c : ℝ}
    (hbase : IsHTBasePolytope H_x x_vert) (hf_bar : IsSupportBoundF Z K H_x f_bar)
    (hw_bar : IsSupportBoundW (H_w.halfspacePolyhedron h_w) H_x w_bar)
    (hAs1 : IsAsymptoticallyStabilizingGain sys (H_θ.halfspacePolyhedron h_θ₀) K)
    (hAs2 : IsContractiveTubeMatrix sys (H_θ.halfspacePolyhedron h_θ₀) K H_x lam_c)
    (μ_lms : ℝ) {x_pre : ℤ → Fin n → ℝ} {u_pre : ℤ → Fin m → ℝ} {θ_star θ_bar₀ : Fin p → ℝ}
    (hθ₀ : θ_star ∈ H_θ.halfspacePolyhedron h_θ₀)
    (hθ_bar₀ : θ_bar₀ ∈ H_θ.halfspacePolyhedron h_θ₀) {w_seq : ℕ → Fin n → ℝ}
    (hw_mem : ∀ k : ℕ, w_seq k ∈ H_w.halfspacePolyhedron h_w) {x₀ : Fin n → ℝ}
    (hdyn_pre : ∀ i : ℤ, 1 - (τ : ℤ) ≤ i → i < 0 → ∃ w_i ∈ H_w.halfspacePolyhedron h_w,
      (if i + 1 = 0 then x₀ else x_pre (i + 1)) = sys.step θ_star (x_pre i) (u_pre i) w_i)
    {r : ℕ → Fin n → ℝ} (hSetpoint : ∀ θ_bar ∈ H_θ.halfspacePolyhedron h_θ₀, ∀ t : ℕ,
      ∃ u_bar : Fin (N + 1) → Fin m → ℝ, SatisfiesSetpointSubspace sys θ_bar N t r u_bar)
    (hFeas₀ : ∃ γ₀ : HTOptVariables n m n_x n_θ q τ n_w N N_p, IsFeasibleHTOptProblem hNp sys Z H_w
      h_w K H_x x_vert f_bar w_bar H_θ h_θ₀ θ_bar₀ x_pre u_pre 0 x₀ r γ₀)
    (mpcStep : (Fin n_θ → ℝ) → (Fin p → ℝ) → (ℤ → Fin n → ℝ) → (ℤ → Fin m → ℝ) → ℕ →
      (Fin n → ℝ) → HTOptVariables n m n_x n_θ q τ n_w N N_p)
    (hMpc : ∀ h_θ θ_bar x_hist u_hist k x_k, (∃ γ : HTOptVariables n m n_x n_θ q τ n_w N N_p,
        IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ θ_bar
          x_hist u_hist k x_k r γ) →
      IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ θ_bar
        x_hist u_hist k x_k r (mpcStep h_θ θ_bar x_hist u_hist k x_k)) :
    ∃ (x_seq : ℕ → Fin n → ℝ) (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ)
      (θ_bar_seq : ℕ → Fin p → ℝ) (γ_seq : ℕ → HTOptVariables n m n_x n_θ q τ n_w N N_p),
      let x_full := closedLoopStateTrajectory x_pre x_seq
      let u_full := closedLoopInputTrajectory u_pre u_seq
      x_seq 0 = x₀ ∧ h_θ_seq 0 = h_θ₀ ∧ θ_bar_seq 0 = θ_bar₀ ∧
      IsSetMembershipSequence sys (H_w.halfspacePolyhedron h_w) H_θ h_θ₀ x_full u_full τ h_θ_seq ∧
      (∀ k : ℕ,
        γ_seq k = mpcStep (h_θ_seq k) (θ_bar_seq k) (causalHistory x_full k)
          (causalHistory u_full k) k (x_seq k) ∧
        HTClosedLoopStep hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ lam_c μ_lms
          θ_star w_seq r x_full u_full x_seq u_seq h_θ_seq θ_bar_seq γ_seq k) := by
  have hFeas0_γ₀ := isFeasibleHTOptProblem_causalHistory_iff.mp
    (hMpc h_θ₀ θ_bar₀ (causalHistory x_pre 0) (causalHistory u_pre 0) 0 x₀
      (let ⟨γ, hγ⟩ := hFeas₀; ⟨γ, isFeasibleHTOptProblem_causalHistory_iff.mpr hγ⟩))
  obtain ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, γ_seq, hx0, hh0, htb0, hγ0, hSMSeq, hStepEq, hAll⟩ :=
    ht_closedLoop_engine hN hNp hbase hf_bar hw_bar hAs1 hAs2 μ_lms hθ₀ hθ_bar₀ hw_mem hdyn_pre
      hSetpoint hFeas0_γ₀ (fun h_θ θ_bar x_h u_h k x_k _ ↦ mpcStep h_θ θ_bar x_h u_h k x_k)
      (fun h ↦ hMpc _ _ _ _ _ _ ⟨_, h⟩)
  refine ⟨x_seq, u_seq, h_θ_seq, θ_bar_seq, γ_seq, hx0, hh0, htb0, hSMSeq, fun k ↦ ⟨?_, hAll k⟩⟩
  cases k with
  | zero =>
      rw [hγ0, hh0, htb0, hx0,
        causalHistory_eq_of_lt
          (fun _ ht ↦ (closedLoopStateTrajectory_of_lt_zero x_pre x_seq ht).symm),
        causalHistory_eq_of_lt
          (fun _ ht ↦ (closedLoopInputTrajectory_of_lt_zero u_pre u_seq ht).symm)]
  | succ k => rcases hStepEq k with ⟨_, _, hγ_eq⟩; exact hγ_eq

/-- Right-inverse corollary of the closed-loop controller **Theorem 1 (Homothetic Tubes)**
deriving setpoint subspace feasibility (Equation (12)) on all $\theta \in \Theta_0$ via
`exists_setpointSubspace_of_rightInverse` (Section 3.2, `main_ESM.tex:210`). -/
theorem ht_mpc_controller_of_rightInverse {n m p n_c n_x n_θ q τ n_w N N_p : ℕ}
    (hN : 0 < N) (hNp : N_p ≤ N) {sys : UncertainLinearSystem n m p}
    {Z : StateInputConstraints n m n_c} {H_w : Matrix (Fin n_w) (Fin n) ℝ} {h_w : Fin n_w → ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {H_x : Matrix (Fin n_x) (Fin n) ℝ}
    {x_vert : Fin q → Fin n → ℝ} {f_bar : Fin n_c → ℝ} {w_bar : Fin n_x → ℝ}
    {H_θ : Matrix (Fin n_θ) (Fin p) ℝ} {h_θ₀ : Fin n_θ → ℝ} {lam_c : ℝ}
    (hbase : IsHTBasePolytope H_x x_vert) (hf_bar : IsSupportBoundF Z K H_x f_bar)
    (hw_bar : IsSupportBoundW (H_w.halfspacePolyhedron h_w) H_x w_bar)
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
    {r : ℕ → Fin n → ℝ} (hFeas₀ : ∃ γ₀ : HTOptVariables n m n_x n_θ q τ n_w N N_p,
      IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ₀ θ_bar₀
        x_pre u_pre 0 x₀ r γ₀)
    (mpcStep : (Fin n_θ → ℝ) → (Fin p → ℝ) → (ℤ → Fin n → ℝ) → (ℤ → Fin m → ℝ) → ℕ →
      (Fin n → ℝ) → HTOptVariables n m n_x n_θ q τ n_w N N_p)
    (hMpc : ∀ h_θ θ_bar x_hist u_hist k x_k, (∃ γ : HTOptVariables n m n_x n_θ q τ n_w N N_p,
        IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ θ_bar
          x_hist u_hist k x_k r γ) →
      IsFeasibleHTOptProblem hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ h_θ θ_bar
        x_hist u_hist k x_k r (mpcStep h_θ θ_bar x_hist u_hist k x_k)) :
    ∃ (x_seq : ℕ → Fin n → ℝ) (u_seq : ℕ → Fin m → ℝ) (h_θ_seq : ℕ → Fin n_θ → ℝ)
      (θ_bar_seq : ℕ → Fin p → ℝ) (γ_seq : ℕ → HTOptVariables n m n_x n_θ q τ n_w N N_p),
      let x_full := closedLoopStateTrajectory x_pre x_seq
      let u_full := closedLoopInputTrajectory u_pre u_seq
      x_seq 0 = x₀ ∧ h_θ_seq 0 = h_θ₀ ∧ θ_bar_seq 0 = θ_bar₀ ∧
      IsSetMembershipSequence sys (H_w.halfspacePolyhedron h_w) H_θ h_θ₀ x_full u_full τ h_θ_seq ∧
      (∀ k : ℕ,
        γ_seq k = mpcStep (h_θ_seq k) (θ_bar_seq k) (causalHistory x_full k)
          (causalHistory u_full k) k (x_seq k) ∧
        HTClosedLoopStep hNp sys Z H_w h_w K H_x x_vert f_bar w_bar H_θ lam_c μ_lms
          θ_star w_seq r x_full u_full x_seq u_seq h_θ_seq θ_bar_seq γ_seq k) :=
  ht_mpc_controller_recursive_feasibility_and_safety hN hNp hbase hf_bar hw_bar hAs1 hAs2
    μ_lms hθ₀ hθ_bar₀ hw_mem hdyn_pre
    (fun θ_bar hθ t ↦ let ⟨_, hB⟩ := hB_right θ_bar hθ
      exists_setpointSubspace_of_rightInverse sys θ_bar N t r hB)
    hFeas₀ mpcStep hMpc

end Papers.arxiv_2211_16300
