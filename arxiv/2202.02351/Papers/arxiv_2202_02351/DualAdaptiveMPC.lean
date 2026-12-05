module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anilkumar Parsi, Andrea Iannelli, Roy S.
   Smith, "An explicit dual control approach for constrained reference tracking of uncertain
   linear systems", arXiv:2202.02351 (v1), https://arxiv.org/abs/2202.02351. Original paper
   copyright (c) 2022 Anilkumar Parsi, Andrea Iannelli, Roy S. Smith, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02351.RobustTubeTerminal
public import Papers.arxiv_2202_02351.PredictedTubeCost

/-!
# Dual Adaptive MPC Formulation and Closed-Loop Recursive Feasibility

This module formalizes under standard Lean axioms Sections IV.A and IV.B of Parsi, Iannelli, and
Smith (`arXiv:2202.02351v1`): the full nonconvex bilinear MPC optimization problem, $\varepsilon$-
optimal exploration-aware decision existence, universal closed-loop recursive feasibility and
robust constraint satisfaction across arbitrary online MPC solvers (Theorem 1), existential
closed-loop trajectory realizations with Chebyshev QP updates, and initial feasibility in a
neighborhood of the origin under $\lambda$-contractivity. (Section IV.C's vertex-free tube
inclusion approximations live in `Papers.arxiv_2202_02351.TubeApproximations`.)

## Main declarations

- **Decision variables, MPC problem, and literal counterparts**: `DualMPCDecisionVars`,
  `DualMPCDecisionVars.objective`, `DualMPCDecisionVars.controlInput`, `IsDualMPCFeasible`,
  `SatisfiesLiteralOpt1Constraint`, `SatisfiesLiteralOpt9Constraint`,
  `IsLiteralOpt12DualMPCFeasible`, `IsLiteralOpt13DualMPCFeasible`.
- **Recursive feasibility and closed-loop execution**:
  `IsDualMPCFeasible.controlInput_mem_constraintSet`, `exists_dualMPCFeasible_succ`,
  `exists_eps_optimal_dualMPCFeasible`, `dualMPC_closedLoop_forall_trajectory`,
  `dualMPC_closedLoop_forall_trajectory_le`, `dualMPC_closedLoop_forall_trajectory_chebyshev`,
  `dualMPC_closedLoop_forall_trajectory_of_isContractiveTubeShape`,
  `dualMPC_closedLoop_recursive_feasibility`, `dualMPC_closedLoop_recursive_feasibility_le`,
  `exists_initial_dualMPCFeasible_of_isContractiveTubeShape`,
  `exists_initial_dualMPCFeasible_zero_of_isContractiveTubeShape`,
  `dualMPC_closedLoop_of_isContractiveTubeShape`.

## Source correspondence

- Section IV.A (`eq:decisionVariables`, `eq:OptimizationProblem`, Algorithm `Alg:AMPC`, Remark 6,
  `main.tex` lines 844–917): `DualMPCDecisionVars`, `objective`, `controlInput`,
  `IsDualMPCFeasible`, `exists_eps_optimal_dualMPCFeasible`, and literal constraint predicates.
- Section IV.B (`Th:RecFeas`, `eq:RecFeas1`–`eq:RecFeas4`, Remark 7, `main.tex` lines 919–956):
  `IsDualMPCFeasible.controlInput_mem_constraintSet`, `exists_dualMPCFeasible_succ`,
  `dualMPC_closedLoop_forall_trajectory`, `dualMPC_closedLoop_forall_trajectory_le`,
  `dualMPC_closedLoop_forall_trajectory_chebyshev`,
  `dualMPC_closedLoop_forall_trajectory_of_isContractiveTubeShape`,
  `dualMPC_closedLoop_recursive_feasibility`, and origin-neighborhood initial feasibility.

## Formalization Notes

- In Section IV.A (`Opt1` in `eq:OptimizationProblem`, `main.tex` line 861 of `arXiv:2202.02351v1`),
  $(F+GK)z_{l|k} + G v_{l|k} + \alpha_{l|k}\bar{f} \le \mathbf{1}$ omits the term
  $-G K \bar{x}_{l|k,k}$ present in `eq:lambdaConstraints` (`SatisfiesLiteralOpt1Constraint`).
- In Section IV.A (`Opt9` in `eq:OptimizationProblem`, `main.tex` line 876 of `arXiv:2202.02351v1`),
  $(F+GK)\tilde{x}_{N|k} + G\tilde{u}_{N|k} + \tilde{\alpha}_{N|k}\bar{f} \le \mathbf{1}$ uses
  $F+GK$ instead of $F$ as in `eq:RPI1` (`SatisfiesLiteralOpt9Constraint`).
- In Section IV.A (`Opt12` in `eq:OptimizationProblem`, `main.tex` line 879 of
  `arXiv:2202.02351v1`), $z_{N|k} = \bar{x}_{N|k,k}$ links $z_{N|k}$ to the nominal setpoint instead
  of $\tilde{x}_{N|k}$ as in `eq:OnlineTerminalConstraints` and Remark 7
  (`IsLiteralOpt12DualMPCFeasible`).
- In Section IV.A (`Opt13` in `eq:OptimizationProblem`, `main.tex` line 884 of
  `arXiv:2202.02351v1`), $\tilde{x}_{N|k,k}$ appears in place of $\bar{x}_{N|k,k}$ from
  `eq:SetpointSubspaceTerm` (`IsLiteralOpt13DualMPCFeasible`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2202_02351

/-! ### 1. Decision variables, MPC optimization problem, and online controller (Section IV.A) -/

/-- Decision-variable tuple $\gamma_k$ of the dual adaptive MPC optimization problem. -/
@[ext]
structure DualMPCDecisionVars (n m n_θ n_w n_x q N N_θ : ℕ) where
  /-- Robust state-tube centers $\{z_{l|k}\}_{l=0}^{N}$. -/
  z : Fin (N + 1) → Fin n → ℝ
  /-- Robust state-tube scaling factors $\{\alpha_{l|k}\}_{l=0}^{N}$. -/
  α : Fin (N + 1) → ℝ
  /-- Predicted state-tube centers $\{\hat{z}_{l|k}\}_{l=0}^{N}$. -/
  z_hat : Fin (N + 1) → Fin n → ℝ
  /-- Predicted state-tube scaling factors $\{\hat{\alpha}_{l|k}\}_{l=0}^{N}$. -/
  α_hat : Fin (N + 1) → ℝ
  /-- Feedforward perturbation inputs $\{v_{l|k}\}_{l=0}^{N-1}$. -/
  v : Fin N → Fin m → ℝ
  /-- Robust tube dual multiplier matrices $\{\Lambda_{l|k}^j\}$. -/
  Λ : Fin N → Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ
  /-- Predicted tube dual multiplier matrices $\{\hat{\Lambda}_{l|k}^j\}$. -/
  Λ_hat : ∀ l : Fin N, Fin q → Matrix (Fin n_x) (Fin n_θ ⊕ (Fin (min l.val N_θ) × Fin n_w)) ℝ
  /-- Nominal state setpoint trajectory $\{\bar{x}_{l|k,k}\}_{l=0}^{N}$. -/
  x_bar : Fin (N + 1) → Fin n → ℝ
  /-- Nominal input setpoint trajectory $\{\bar{u}_{l|k,k}\}_{l=0}^{N}$. -/
  u_bar : Fin (N + 1) → Fin m → ℝ
  /-- Online terminal invariant-set center $\tilde{x}_{N|k}$. -/
  x_tilde_N : Fin n → ℝ
  /-- Online terminal invariant-set feedforward input $\tilde{u}_{N|k}$. -/
  u_tilde_N : Fin m → ℝ
  /-- Online terminal invariant-set scaling $\tilde{\alpha}_{N|k}$. -/
  α_tilde_N : ℝ
  /-- Online terminal invariant-set dual multiplier matrices $\{\tilde{\Lambda}_{N|k}^j\}$. -/
  Λ_tilde_N : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ

namespace DualMPCDecisionVars

variable {n m p n_y n_θ n_w n_c n_x q N N_θ : ℕ}

/-- MPC worst-case predicted cost $\Omega$ evaluated at decision tuple `γ`. -/
noncomputable def objective (γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ)
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (X0 : TubePolytope n n_x q)
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (lam_c : ℝ) (T k : ℕ) (r : ℕ → Fin n_y → ℝ) : ℝ :=
  predictedTotalCost sys X0 Q R K lam_c T k N r γ.z_hat γ.α_hat γ.x_bar γ.u_bar γ.v γ.u_tilde_N

lemma objective_def (γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ)
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (X0 : TubePolytope n n_x q)
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (lam_c : ℝ) (T k : ℕ) (r : ℕ → Fin n_y → ℝ) :
    γ.objective sys X0 Q R K lam_c T k r =
      predictedTotalCost sys X0 Q R K lam_c T k N r γ.z_hat γ.α_hat γ.x_bar γ.u_bar γ.v
        γ.u_tilde_N := rfl

/-- Applied closed-loop control input $u_k = K(x_k - \bar{x}_{0|k,k}) + v_{0|k}$. -/
def controlInput (γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ)
    (K : Matrix (Fin m) (Fin n) ℝ) (hN : 0 < N) (x_k : Fin n → ℝ) : Fin m → ℝ :=
  affineControlLaw K (γ.x_bar 0) (γ.v ⟨0, hN⟩) x_k

lemma controlInput_def (γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ)
    (K : Matrix (Fin m) (Fin n) ℝ) (hN : 0 < N) (x_k : Fin n → ℝ) :
    γ.controlInput K hN x_k = affineControlLaw K (γ.x_bar 0) (γ.v ⟨0, hN⟩) x_k := rfl

@[simp, grind =] lemma controlInput_apply (γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ)
    (K : Matrix (Fin m) (Fin n) ℝ) (hN : 0 < N) (x_k : Fin n → ℝ) :
    γ.controlInput K hN x_k = K *ᵥ (x_k - γ.x_bar 0) + γ.v ⟨0, hN⟩ := rfl

end DualMPCDecisionVars

section FeasibilityPredicates

variable {n m p n_y n_θ n_w n_c n_x q : ℕ}

/-- Repaired feasibility predicate for the dual adaptive MPC optimization problem: combines
nonnegative tube scalings, robust and predicted tube LP constraints, stage and terminal nominal
setpoints, online terminal invariance LP constraints, and the terminal tube inclusion link
$z_{N|k} = \tilde{x}_{N|k}$, $\alpha_{N|k} \le \tilde{\alpha}_{N|k}$. -/
def IsDualMPCFeasible (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (N N_θ k : ℕ) (x_k : Fin n → ℝ)
    (h_θ_k : Fin n_θ → ℝ) (θ_bar_k : Fin p → ℝ) (r : ℕ → Fin n_y → ℝ)
    (γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ) : Prop :=
  (∀ l : Fin (N + 1), 0 ≤ γ.α l) ∧ (∀ l : Fin (N + 1), 0 ≤ γ.α_hat l) ∧
    SatisfiesRobustTubeLP sys X0 K N x_k h_θ_k γ.x_bar γ.z γ.α γ.v γ.Λ ∧
    SatisfiesPredictedTubeLP sys X0 K N N_θ x_k h_θ_k θ_bar_k γ.x_bar γ.z_hat γ.α_hat γ.v
      γ.Λ_hat ∧ (∀ l : Fin N, sys.IsStageSetpoint θ_bar_k (γ.x_bar l.castSucc) (γ.x_bar l.succ)
      (γ.u_bar l.castSucc) (r (k + l.val))) ∧
    SatisfiesOnlineTerminalLP sys X0 K h_θ_k γ.x_tilde_N γ.u_tilde_N γ.α_tilde_N γ.Λ_tilde_N ∧
    (γ.z (Fin.last N) = γ.x_tilde_N ∧ γ.α (Fin.last N) ≤ γ.α_tilde_N) ∧
    sys.IsTerminalSetpoint θ_bar_k (γ.x_bar (Fin.last N)) (γ.u_bar (Fin.last N)) (r (k + N))

lemma isDualMPCFeasible_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (N N_θ k : ℕ) (x_k : Fin n → ℝ)
    (h_θ_k : Fin n_θ → ℝ) (θ_bar_k : Fin p → ℝ) (r : ℕ → Fin n_y → ℝ)
    (γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ) :
    IsDualMPCFeasible sys X0 K N N_θ k x_k h_θ_k θ_bar_k r γ =
      ((∀ l : Fin (N + 1), 0 ≤ γ.α l) ∧ (∀ l : Fin (N + 1), 0 ≤ γ.α_hat l) ∧
        SatisfiesRobustTubeLP sys X0 K N x_k h_θ_k γ.x_bar γ.z γ.α γ.v γ.Λ ∧
        SatisfiesPredictedTubeLP sys X0 K N N_θ x_k h_θ_k θ_bar_k γ.x_bar γ.z_hat γ.α_hat γ.v
          γ.Λ_hat ∧ (∀ l : Fin N, sys.IsStageSetpoint θ_bar_k (γ.x_bar l.castSucc)
          (γ.x_bar l.succ) (γ.u_bar l.castSucc) (r (k + l.val))) ∧
        SatisfiesOnlineTerminalLP sys X0 K h_θ_k γ.x_tilde_N γ.u_tilde_N γ.α_tilde_N
          γ.Λ_tilde_N ∧ (γ.z (Fin.last N) = γ.x_tilde_N ∧ γ.α (Fin.last N) ≤ γ.α_tilde_N) ∧
        sys.IsTerminalSetpoint θ_bar_k (γ.x_bar (Fin.last N)) (γ.u_bar (Fin.last N))
          (r (k + N))) := rfl

@[simp, grind =] lemma isDualMPCFeasible_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N N_θ k : ℕ} {x_k : Fin n → ℝ} {h_θ_k : Fin n_θ → ℝ}
    {θ_bar_k : Fin p → ℝ} {r : ℕ → Fin n_y → ℝ}
    {γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ} :
    IsDualMPCFeasible sys X0 K N N_θ k x_k h_θ_k θ_bar_k r γ ↔
      (∀ l : Fin (N + 1), 0 ≤ γ.α l) ∧ (∀ l : Fin (N + 1), 0 ≤ γ.α_hat l) ∧
        SatisfiesRobustTubeLP sys X0 K N x_k h_θ_k γ.x_bar γ.z γ.α γ.v γ.Λ ∧
        SatisfiesPredictedTubeLP sys X0 K N N_θ x_k h_θ_k θ_bar_k γ.x_bar γ.z_hat γ.α_hat γ.v
          γ.Λ_hat ∧ (∀ l : Fin N, sys.IsStageSetpoint θ_bar_k (γ.x_bar l.castSucc)
          (γ.x_bar l.succ) (γ.u_bar l.castSucc) (r (k + l.val))) ∧
        SatisfiesOnlineTerminalLP sys X0 K h_θ_k γ.x_tilde_N γ.u_tilde_N γ.α_tilde_N
          γ.Λ_tilde_N ∧ (γ.z (Fin.last N) = γ.x_tilde_N ∧ γ.α (Fin.last N) ≤ γ.α_tilde_N) ∧
        sys.IsTerminalSetpoint θ_bar_k (γ.x_bar (Fin.last N)) (γ.u_bar (Fin.last N))
          (r (k + N)) := Iff.rfl

/-- Literal printed form of the first MPC constraint, omitting $-G K \bar{x}_{l|k,k}$. -/
def SatisfiesLiteralOpt1Constraint (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) {N N_θ : ℕ}
    (γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ) : Prop := ∀ l : Fin N,
  (sys.F + sys.G * K) *ᵥ γ.z l.castSucc + sys.G *ᵥ γ.v l + γ.α l.castSucc • supportFBar sys X0 K ≤ 1

lemma satisfiesLiteralOpt1Constraint_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) {N N_θ : ℕ}
    (γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ) :
    SatisfiesLiteralOpt1Constraint sys X0 K γ = (∀ l : Fin N,
      (sys.F + sys.G * K) *ᵥ γ.z l.castSucc + sys.G *ᵥ γ.v l +
        γ.α l.castSucc • supportFBar sys X0 K ≤ 1) := rfl

@[simp, grind =] lemma satisfiesLiteralOpt1Constraint_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N N_θ : ℕ}
    {γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ} :
    SatisfiesLiteralOpt1Constraint sys X0 K γ ↔ ∀ l : Fin N, (sys.F + sys.G * K) *ᵥ γ.z l.castSucc +
      sys.G *ᵥ γ.v l + γ.α l.castSucc • supportFBar sys X0 K ≤ 1 := Iff.rfl

/-- Literal printed form of the terminal state-input MPC constraint, using $F + GK$ on
$\tilde{x}_{N|k}$. -/
def SatisfiesLiteralOpt9Constraint (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) {N N_θ : ℕ}
    (γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ) : Prop :=
  (sys.F + sys.G * K) *ᵥ γ.x_tilde_N + sys.G *ᵥ γ.u_tilde_N + γ.α_tilde_N • supportFBar sys X0 K ≤ 1

lemma satisfiesLiteralOpt9Constraint_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) {N N_θ : ℕ}
    (γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ) :
    SatisfiesLiteralOpt9Constraint sys X0 K γ = ((sys.F + sys.G * K) *ᵥ γ.x_tilde_N +
      sys.G *ᵥ γ.u_tilde_N + γ.α_tilde_N • supportFBar sys X0 K ≤ 1) := rfl

@[simp, grind =] lemma satisfiesLiteralOpt9Constraint_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N N_θ : ℕ}
    {γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ} :
    SatisfiesLiteralOpt9Constraint sys X0 K γ ↔ (sys.F + sys.G * K) *ᵥ γ.x_tilde_N +
      sys.G *ᵥ γ.u_tilde_N + γ.α_tilde_N • supportFBar sys X0 K ≤ 1 := Iff.rfl

/-- Literal counterpart of `IsDualMPCFeasible` using the printed terminal center equality
$z_{N|k} = \bar{x}_{N|k,k}$ instead of $z_{N|k} = \tilde{x}_{N|k}$. -/
def IsLiteralOpt12DualMPCFeasible (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (N N_θ k : ℕ) (x_k : Fin n → ℝ)
    (h_θ_k : Fin n_θ → ℝ) (θ_bar_k : Fin p → ℝ) (r : ℕ → Fin n_y → ℝ)
    (γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ) : Prop :=
  (∀ l : Fin (N + 1), 0 ≤ γ.α l) ∧ (∀ l : Fin (N + 1), 0 ≤ γ.α_hat l) ∧
    SatisfiesRobustTubeLP sys X0 K N x_k h_θ_k γ.x_bar γ.z γ.α γ.v γ.Λ ∧
    SatisfiesPredictedTubeLP sys X0 K N N_θ x_k h_θ_k θ_bar_k γ.x_bar γ.z_hat γ.α_hat γ.v
      γ.Λ_hat ∧ (∀ l : Fin N, sys.IsStageSetpoint θ_bar_k (γ.x_bar l.castSucc) (γ.x_bar l.succ)
      (γ.u_bar l.castSucc) (r (k + l.val))) ∧
    SatisfiesOnlineTerminalLP sys X0 K h_θ_k γ.x_tilde_N γ.u_tilde_N γ.α_tilde_N γ.Λ_tilde_N ∧
    (γ.z (Fin.last N) = γ.x_bar (Fin.last N) ∧ γ.α (Fin.last N) ≤ γ.α_tilde_N) ∧
    sys.IsTerminalSetpoint θ_bar_k (γ.x_bar (Fin.last N)) (γ.u_bar (Fin.last N)) (r (k + N))

lemma isLiteralOpt12DualMPCFeasible_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (N N_θ k : ℕ) (x_k : Fin n → ℝ)
    (h_θ_k : Fin n_θ → ℝ) (θ_bar_k : Fin p → ℝ) (r : ℕ → Fin n_y → ℝ)
    (γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ) :
    IsLiteralOpt12DualMPCFeasible sys X0 K N N_θ k x_k h_θ_k θ_bar_k r γ =
      ((∀ l : Fin (N + 1), 0 ≤ γ.α l) ∧ (∀ l : Fin (N + 1), 0 ≤ γ.α_hat l) ∧
        SatisfiesRobustTubeLP sys X0 K N x_k h_θ_k γ.x_bar γ.z γ.α γ.v γ.Λ ∧
        SatisfiesPredictedTubeLP sys X0 K N N_θ x_k h_θ_k θ_bar_k γ.x_bar γ.z_hat γ.α_hat γ.v
          γ.Λ_hat ∧ (∀ l : Fin N, sys.IsStageSetpoint θ_bar_k (γ.x_bar l.castSucc)
          (γ.x_bar l.succ) (γ.u_bar l.castSucc) (r (k + l.val))) ∧
        SatisfiesOnlineTerminalLP sys X0 K h_θ_k γ.x_tilde_N γ.u_tilde_N γ.α_tilde_N
          γ.Λ_tilde_N ∧ (γ.z (Fin.last N) = γ.x_bar (Fin.last N) ∧ γ.α (Fin.last N) ≤ γ.α_tilde_N) ∧
        sys.IsTerminalSetpoint θ_bar_k (γ.x_bar (Fin.last N)) (γ.u_bar (Fin.last N))
          (r (k + N))) := rfl

@[simp, grind =] lemma isLiteralOpt12DualMPCFeasible_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N N_θ k : ℕ} {x_k : Fin n → ℝ} {h_θ_k : Fin n_θ → ℝ}
    {θ_bar_k : Fin p → ℝ} {r : ℕ → Fin n_y → ℝ}
    {γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ} :
    IsLiteralOpt12DualMPCFeasible sys X0 K N N_θ k x_k h_θ_k θ_bar_k r γ ↔
      (∀ l : Fin (N + 1), 0 ≤ γ.α l) ∧ (∀ l : Fin (N + 1), 0 ≤ γ.α_hat l) ∧
        SatisfiesRobustTubeLP sys X0 K N x_k h_θ_k γ.x_bar γ.z γ.α γ.v γ.Λ ∧
        SatisfiesPredictedTubeLP sys X0 K N N_θ x_k h_θ_k θ_bar_k γ.x_bar γ.z_hat γ.α_hat γ.v
          γ.Λ_hat ∧ (∀ l : Fin N, sys.IsStageSetpoint θ_bar_k (γ.x_bar l.castSucc)
          (γ.x_bar l.succ) (γ.u_bar l.castSucc) (r (k + l.val))) ∧
        SatisfiesOnlineTerminalLP sys X0 K h_θ_k γ.x_tilde_N γ.u_tilde_N γ.α_tilde_N
          γ.Λ_tilde_N ∧ (γ.z (Fin.last N) = γ.x_bar (Fin.last N) ∧ γ.α (Fin.last N) ≤ γ.α_tilde_N) ∧
        sys.IsTerminalSetpoint θ_bar_k (γ.x_bar (Fin.last N)) (γ.u_bar (Fin.last N))
          (r (k + N)) := Iff.rfl

/-- Literal counterpart of `IsDualMPCFeasible` using $\tilde{x}_{N|k}$ in the terminal setpoint
equation instead of $\bar{x}_{N|k,k}$. -/
def IsLiteralOpt13DualMPCFeasible (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (N N_θ k : ℕ) (x_k : Fin n → ℝ)
    (h_θ_k : Fin n_θ → ℝ) (θ_bar_k : Fin p → ℝ) (r : ℕ → Fin n_y → ℝ)
    (γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ) : Prop :=
  (∀ l : Fin (N + 1), 0 ≤ γ.α l) ∧ (∀ l : Fin (N + 1), 0 ≤ γ.α_hat l) ∧
    SatisfiesRobustTubeLP sys X0 K N x_k h_θ_k γ.x_bar γ.z γ.α γ.v γ.Λ ∧
    SatisfiesPredictedTubeLP sys X0 K N N_θ x_k h_θ_k θ_bar_k γ.x_bar γ.z_hat γ.α_hat γ.v
      γ.Λ_hat ∧ (∀ l : Fin N, sys.IsStageSetpoint θ_bar_k (γ.x_bar l.castSucc) (γ.x_bar l.succ)
      (γ.u_bar l.castSucc) (r (k + l.val))) ∧
    SatisfiesOnlineTerminalLP sys X0 K h_θ_k γ.x_tilde_N γ.u_tilde_N γ.α_tilde_N γ.Λ_tilde_N ∧
    (γ.z (Fin.last N) = γ.x_tilde_N ∧ γ.α (Fin.last N) ≤ γ.α_tilde_N) ∧
    sys.IsTerminalSetpoint θ_bar_k γ.x_tilde_N (γ.u_bar (Fin.last N)) (r (k + N))

lemma isLiteralOpt13DualMPCFeasible_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (N N_θ k : ℕ) (x_k : Fin n → ℝ)
    (h_θ_k : Fin n_θ → ℝ) (θ_bar_k : Fin p → ℝ) (r : ℕ → Fin n_y → ℝ)
    (γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ) :
    IsLiteralOpt13DualMPCFeasible sys X0 K N N_θ k x_k h_θ_k θ_bar_k r γ =
      ((∀ l : Fin (N + 1), 0 ≤ γ.α l) ∧ (∀ l : Fin (N + 1), 0 ≤ γ.α_hat l) ∧
        SatisfiesRobustTubeLP sys X0 K N x_k h_θ_k γ.x_bar γ.z γ.α γ.v γ.Λ ∧
        SatisfiesPredictedTubeLP sys X0 K N N_θ x_k h_θ_k θ_bar_k γ.x_bar γ.z_hat γ.α_hat γ.v
          γ.Λ_hat ∧ (∀ l : Fin N, sys.IsStageSetpoint θ_bar_k (γ.x_bar l.castSucc)
          (γ.x_bar l.succ) (γ.u_bar l.castSucc) (r (k + l.val))) ∧
        SatisfiesOnlineTerminalLP sys X0 K h_θ_k γ.x_tilde_N γ.u_tilde_N γ.α_tilde_N
          γ.Λ_tilde_N ∧ (γ.z (Fin.last N) = γ.x_tilde_N ∧ γ.α (Fin.last N) ≤ γ.α_tilde_N) ∧
        sys.IsTerminalSetpoint θ_bar_k γ.x_tilde_N (γ.u_bar (Fin.last N)) (r (k + N))) := rfl

@[simp, grind =] lemma isLiteralOpt13DualMPCFeasible_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N N_θ k : ℕ} {x_k : Fin n → ℝ} {h_θ_k : Fin n_θ → ℝ}
    {θ_bar_k : Fin p → ℝ} {r : ℕ → Fin n_y → ℝ}
    {γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ} :
    IsLiteralOpt13DualMPCFeasible sys X0 K N N_θ k x_k h_θ_k θ_bar_k r γ ↔
      (∀ l : Fin (N + 1), 0 ≤ γ.α l) ∧ (∀ l : Fin (N + 1), 0 ≤ γ.α_hat l) ∧
        SatisfiesRobustTubeLP sys X0 K N x_k h_θ_k γ.x_bar γ.z γ.α γ.v γ.Λ ∧
        SatisfiesPredictedTubeLP sys X0 K N N_θ x_k h_θ_k θ_bar_k γ.x_bar γ.z_hat γ.α_hat γ.v
          γ.Λ_hat ∧ (∀ l : Fin N, sys.IsStageSetpoint θ_bar_k (γ.x_bar l.castSucc)
          (γ.x_bar l.succ) (γ.u_bar l.castSucc) (r (k + l.val))) ∧
        SatisfiesOnlineTerminalLP sys X0 K h_θ_k γ.x_tilde_N γ.u_tilde_N γ.α_tilde_N
          γ.Λ_tilde_N ∧ (γ.z (Fin.last N) = γ.x_tilde_N ∧ γ.α (Fin.last N) ≤ γ.α_tilde_N) ∧
        sys.IsTerminalSetpoint θ_bar_k γ.x_tilde_N (γ.u_bar (Fin.last N)) (r (k + N)) := Iff.rfl

end FeasibilityPredicates

/-! ### 2. Recursive feasibility, closed-loop execution, and initial feasibility (Section IV.B) -/

section RecursiveFeasibility

variable {n m p n_y n_θ n_w n_c n_x q : ℕ}

/-- **Current-step constraint satisfaction**: any feasible decision tuple `γ_k` for the dual
adaptive MPC problem produces a control input satisfying `(x_k, u_k) ∈ sys.constraintSet`. -/
theorem IsDualMPCFeasible.controlInput_mem_constraintSet
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N N_θ k : ℕ} {x_k : Fin n → ℝ} {h_θ_k : Fin n_θ → ℝ}
    {θ_bar_k : Fin p → ℝ} {r : ℕ → Fin n_y → ℝ}
    {γ_k : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ}
    (hX0 : X0.IsValidPolytope) (hθ_ne : (sys.paramSetOf h_θ_k).Nonempty)
    (hw_ne : sys.disturbanceSet.Nonempty) (hw_comp : IsCompact sys.disturbanceSet) (hN : 0 < N)
    (hfeas : IsDualMPCFeasible sys X0 K N N_θ k x_k h_θ_k θ_bar_k r γ_k) :
    (x_k, γ_k.controlInput K hN x_k) ∈ sys.constraintSet := by
  rw [isDualMPCFeasible_iff] at hfeas; rcases hfeas with ⟨hα, _, hrlp, _⟩
  have hsem := (robustTubeSemantics_iff_exists_dual hX0 hθ_ne hw_ne hw_comp K N x_k
    γ_k.x_bar γ_k.z hα γ_k.v).mpr ⟨γ_k.Λ, hrlp⟩
  rw [γ_k.controlInput_def K hN x_k]; exact hsem.initial_mem_constraintSet hN

private lemma predTubeRegressorVertex_eq_tubeRegressorVertex
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) (z x_bar : Fin n → ℝ) (α : ℝ) (v : Fin m → ℝ) (j : Fin q) :
    predTubeRegressorVertex sys X0 K z x_bar α v j =
      tubeRegressorVertex sys X0 K z x_bar α v j := by
  rw [predTubeRegressorVertex_def, tubeRegressorVertex_def, predTubeInputVertex_def,
    tubeInputVertex_def, predTubeVertex_def, tubeVertex_def]

private lemma predTubeResidualVertex_eq_tubeResidualVertex
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) (z_cur z_next x_bar : Fin n → ℝ) (α_cur : ℝ)
    (v : Fin m → ℝ) (j : Fin q) :
    predTubeResidualVertex sys X0 K z_cur z_next x_bar α_cur v j =
      tubeResidualVertex sys X0 K z_cur z_next x_bar α_cur v j := by
  rw [predTubeResidualVertex_def, tubeResidualVertex_def, predTubeInputVertex_def,
    tubeInputVertex_def, predTubeVertex_def, tubeVertex_def]

/-- **One-step recursive feasibility**: given MPC feasibility at step `k`, any tightened parameter
bound `h_θ_next ≤ h_θ_k` still containing `θ_star` and any next parameter estimate
`θ_bar_next ∈ sys.paramSet` yield a feasible decision tuple `γ_next` at the realized successor
state `sys.step θ_star x_k u_k w_k`. -/
theorem exists_dualMPCFeasible_succ
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N N_θ k : ℕ} {x_k : Fin n → ℝ} {h_θ_k : Fin n_θ → ℝ}
    {θ_bar_k : Fin p → ℝ} {r : ℕ → Fin n_y → ℝ}
    {γ_k : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ}
    {θ_star : Fin p → ℝ} {w_k : Fin n → ℝ} {h_θ_next : Fin n_θ → ℝ} {θ_bar_next : Fin p → ℝ}
    (hX0 : X0.IsValidPolytope)
    (hw_ne : sys.disturbanceSet.Nonempty) (hw_comp : IsCompact sys.disturbanceSet) (hN : 0 < N)
    (hrank : sys.SatisfiesFullRankSetpoint N)
    (hfeas : IsDualMPCFeasible sys X0 K N N_θ k x_k h_θ_k θ_bar_k r γ_k)
    (hθ_star_k : θ_star ∈ sys.paramSetOf h_θ_k) (hw_k : w_k ∈ sys.disturbanceSet)
    (hle_θ : h_θ_next ≤ h_θ_k) (hθ_star_next : θ_star ∈ sys.paramSetOf h_θ_next)
    (hθ_bar_next : θ_bar_next ∈ sys.paramSet) :
    (x_k, γ_k.controlInput K hN x_k) ∈ sys.constraintSet ∧
      ∃ γ_next : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ,
        IsDualMPCFeasible sys X0 K N N_θ (k + 1)
          (sys.step θ_star x_k (γ_k.controlInput K hN x_k) w_k) h_θ_next θ_bar_next r γ_next := by
  have hθ_ne_k : (sys.paramSetOf h_θ_k).Nonempty := ⟨θ_star, hθ_star_k⟩
  have hθ_ne_next : (sys.paramSetOf h_θ_next).Nonempty := ⟨θ_star, hθ_star_next⟩
  refine ⟨hfeas.controlInput_mem_constraintSet hX0 hθ_ne_k hw_ne hw_comp hN, ?_⟩
  rw [isDualMPCFeasible_iff] at hfeas
  rcases hfeas with ⟨hα, _, hrlp, _, _, htermlp, ⟨hz_last, hα_last⟩, _⟩
  have hsem := (robustTubeSemantics_iff_exists_dual hX0 hθ_ne_k hw_ne hw_comp K N x_k
    γ_k.x_bar γ_k.z hα γ_k.v).mpr ⟨γ_k.Λ, hrlp⟩
  have hx_next : sys.step θ_star x_k (γ_k.controlInput K hN x_k) w_k ∈
      X0.homotheticSet (γ_k.z ⟨1, Nat.succ_lt_succ hN⟩) (γ_k.α ⟨1, Nat.succ_lt_succ hN⟩) := by
    rw [γ_k.controlInput_def K hN x_k]; exact hsem.step_zero_mem_homotheticSet hN hθ_star_k hw_k
  have htermlp_next := htermlp.mono_paramBound hle_θ
  have hα_tilde_nn : 0 ≤ γ_k.α_tilde_N := (satisfiesOnlineTerminalLP_iff.mp htermlp_next).1
  have hinv_next := (isRobustlyInvariantFor_homotheticSet_iff_exists_onlineTerminalLP hX0
    hθ_ne_next hw_ne hw_comp K γ_k.x_tilde_N γ_k.u_tilde_N hα_tilde_nn).mpr
    ⟨γ_k.Λ_tilde_N, htermlp_next⟩
  obtain ⟨x_bar_next, u_bar_next, hspt_next, hterm_spt_next⟩ :=
    sys.exists_setpoint_sequence_of_satisfiesFullRankSetpoint hrank hθ_bar_next r (k + 1)
  let z_next : Fin (N + 1) → Fin n → ℝ := Fin.snoc (fun l : Fin N ↦ γ_k.z l.succ) γ_k.x_tilde_N
  let α_next : Fin (N + 1) → ℝ := Fin.snoc (fun l : Fin N ↦ γ_k.α l.succ) γ_k.α_tilde_N
  let v_next : Fin N → Fin m → ℝ := fun l ↦
    if hl : l.val + 1 < N then
      γ_k.v ⟨l.val + 1, hl⟩ + K *ᵥ (x_bar_next l.castSucc - γ_k.x_bar l.succ)
    else γ_k.u_tilde_N + K *ᵥ (x_bar_next l.castSucc - γ_k.x_tilde_N)
  have hα_next_nn : ∀ l : Fin (N + 1), 0 ≤ α_next l := fun l ↦ by
    induction l using Fin.lastCases with
    | last => simpa [α_next] using hα_tilde_nn
    | cast i => simpa [α_next] using hα i.succ
  have h0_eq : (0 : Fin (N + 1)) = (⟨0, hN⟩ : Fin N).castSucc := by ext; rfl
  have hz0 : z_next 0 = γ_k.z ⟨1, Nat.succ_lt_succ hN⟩ := by
    dsimp [z_next]; rw [h0_eq, Fin.snoc_castSucc]; rfl
  have hα0 : α_next 0 = γ_k.α ⟨1, Nat.succ_lt_succ hN⟩ := by
    dsimp [α_next]; rw [h0_eq, Fin.snoc_castSucc]; rfl
  have hl_law_lt : ∀ (l : Fin N) (hl : l.val + 1 < N) (x : Fin n → ℝ),
      affineControlLaw K (x_bar_next l.castSucc) (v_next l) x =
        affineControlLaw K (γ_k.x_bar (⟨l.val + 1, hl⟩ : Fin N).castSucc)
          (γ_k.v ⟨l.val + 1, hl⟩) x := fun l hl x ↦ by
    have hcast : (⟨l.val + 1, hl⟩ : Fin N).castSucc = l.succ := by ext; rfl
    rw [hcast, affineControlLaw_apply, affineControlLaw_apply]; dsimp [v_next]
    split_ifs; ext i; simp only [Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]; ring
  have hl_law_eq : ∀ (l : Fin N) (hl : ¬ (l.val + 1 < N)) (x : Fin n → ℝ),
      affineControlLaw K (x_bar_next l.castSucc) (v_next l) x =
        affineControlLaw K γ_k.x_tilde_N γ_k.u_tilde_N x := fun l hl x ↦ by
    rw [affineControlLaw_apply, affineControlLaw_apply]; dsimp [v_next]
    split_ifs; ext i; simp only [Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]; ring
  have hsem_next : SatisfiesRobustTubeSemantics sys X0 K N
      (sys.step θ_star x_k (γ_k.controlInput K hN x_k) w_k)
      h_θ_next x_bar_next z_next α_next v_next := by
    rw [satisfiesRobustTubeSemantics_iff]; refine ⟨?_, fun l x hx ↦ ?_, fun l x hx θ hθ w hw ↦ ?_⟩
    · rw [hz0, hα0]; exact hx_next
    · have hcur_z : z_next l.castSucc = γ_k.z l.succ := by simp [z_next]
      have hcur_α : α_next l.castSucc = γ_k.α l.succ := by simp [α_next]
      rw [hcur_z, hcur_α] at hx
      by_cases hl : l.val + 1 < N
      · have hcast : (⟨l.val + 1, hl⟩ : Fin N).castSucc = l.succ := by ext; rfl
        rw [hl_law_lt l hl x]
        exact (satisfiesRobustTubeSemantics_iff.mp hsem).2.1 ⟨l.val + 1, hl⟩ x (hcast.symm ▸ hx)
      · have hlast : l.succ = Fin.last N := by ext; simp; omega
        have hx_term : x ∈ X0.homotheticSet γ_k.x_tilde_N γ_k.α_tilde_N := by
          rw [hlast, hz_last] at hx
          exact X0.homotheticSet_mono γ_k.x_tilde_N (hlast ▸ hα l.succ) (hlast ▸ hα_last) hx
        rw [hl_law_eq l hl x]; exact (hinv_next x hx_term).1
    · have hcur_z : z_next l.castSucc = γ_k.z l.succ := by simp [z_next]
      have hcur_α : α_next l.castSucc = γ_k.α l.succ := by simp [α_next]
      rw [hcur_z, hcur_α] at hx
      by_cases hl : l.val + 1 < N
      · let l' : Fin N := ⟨l.val + 1, hl⟩
        have hcast' : l'.castSucc = l.succ := by ext; rfl
        have hsucc_z : z_next l.succ = γ_k.z l'.succ := by
          rw [← hcast']; dsimp [z_next]; rw [Fin.snoc_castSucc]
        have hsucc_α : α_next l.succ = γ_k.α l'.succ := by
          rw [← hcast']; dsimp [α_next]; rw [Fin.snoc_castSucc]
        rw [hl_law_lt l hl x, hsucc_z, hsucc_α]
        exact (satisfiesRobustTubeSemantics_iff.mp hsem).2.2 l' x (hcast'.symm ▸ hx) θ
          (sys.paramSetOf_mono hle_θ hθ) w hw
      · have hlast : l.succ = Fin.last N := by ext; simp; omega
        have hx_term : x ∈ X0.homotheticSet γ_k.x_tilde_N γ_k.α_tilde_N := by
          rw [hlast, hz_last] at hx
          exact X0.homotheticSet_mono γ_k.x_tilde_N (hlast ▸ hα l.succ) (hlast ▸ hα_last) hx
        have hsucc_z : z_next l.succ = γ_k.x_tilde_N := by rw [hlast]; simp [z_next]
        have hsucc_α : α_next l.succ = γ_k.α_tilde_N := by rw [hlast]; simp [α_next]
        rw [hl_law_eq l hl x, hsucc_z, hsucc_α]
        exact (hinv_next x hx_term).2 θ hθ w hw
  obtain ⟨Λ_next, hrlp_next⟩ :=
    (robustTubeSemantics_iff_exists_dual hX0 hθ_ne_next hw_ne hw_comp K N
      (sys.step θ_star x_k (γ_k.controlInput K hN x_k) w_k) x_bar_next z_next hα_next_nn
      v_next).mp hsem_next
  rcases satisfiesRobustTubeLP_iff.mp hrlp_next with ⟨hΛ_nn, _, hx0_next, hineq_next, heq_next⟩
  have hpred_next : SatisfiesPredictedTubeLP sys X0 K N N_θ
      (sys.step θ_star x_k (γ_k.controlInput K hN x_k) w_k) h_θ_next θ_bar_next x_bar_next
      z_next α_next v_next (fun l j ↦ Matrix.fromCols (Λ_next l j) 0) :=
    satisfiesPredictedTubeLP_fromCols_zero sys X0 K N N_θ _ h_θ_next θ_bar_next x_bar_next z_next
      α_next v_next Λ_next hΛ_nn hx0_next
      (fun l j ↦ by rw [predTubeResidualVertex_eq_tubeResidualVertex]; exact hineq_next l j)
      (fun l j ↦ by rw [predTubeRegressorVertex_eq_tubeRegressorVertex]; exact heq_next l j)
  refine ⟨⟨z_next, α_next, z_next, α_next, v_next, Λ_next,
    fun l j ↦ Matrix.fromCols (Λ_next l j) 0, x_bar_next, u_bar_next,
    γ_k.x_tilde_N, γ_k.u_tilde_N, γ_k.α_tilde_N, γ_k.Λ_tilde_N⟩, ?_⟩
  rw [isDualMPCFeasible_iff]
  refine ⟨hα_next_nn, hα_next_nn, hrlp_next, hpred_next, hspt_next, htermlp_next, ⟨?_, ?_⟩, ?_⟩
  · simp [z_next]
  · simp [α_next]
  · simpa [add_assoc] using hterm_spt_next

private lemma nonFalsifiedSet_congr {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c}
    {x₁ x₂ : ℕ → Fin n → ℝ} {u₁ u₂ : ℕ → Fin m → ℝ} {τ t : ℕ}
    (hx : ∀ i ∈ Finset.Ico (t - τ) t, x₁ i = x₂ i ∧ x₁ (i + 1) = x₂ (i + 1))
    (hu : ∀ i ∈ Finset.Ico (t - τ) t, u₁ i = u₂ i) :
    sys.nonFalsifiedSet x₁ u₁ τ t = sys.nonFalsifiedSet x₂ u₂ τ t := by
  ext θ; simp only [UncertainLinearSystem.mem_nonFalsifiedSet_iff]
  refine forall₂_congr fun i hi ↦ ?_; rw [(hx i hi).1, (hx i hi).2, hu i hi]

private structure ClosedLoopPrefix (n m p n_θ n_w n_x q N N_θ : ℕ) where
  x_hist : ℕ → Fin n → ℝ
  h_θ_cur : Fin n_θ → ℝ
  θ_bar_cur : Fin p → ℝ
  θ_bar_prev : Fin p → ℝ
  r_opt_cur : ℝ
  γ_hist : ℕ → DualMPCDecisionVars n m n_θ n_w n_x q N N_θ

private def ClosedLoopInv (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) {N N_θ : ℕ} (μ : ℝ)
    (hN : 0 < N) (θ_star : Fin p → ℝ) (w_seq : ℕ → Fin n → ℝ) (r : ℕ → Fin n_y → ℝ) (k : ℕ)
    (s : ClosedLoopPrefix n m p n_θ n_w n_x q N N_θ) : Prop :=
  IsDualMPCFeasible sys X0 K N N_θ k (s.x_hist k) s.h_θ_cur s.θ_bar_cur r (s.γ_hist k) ∧
    θ_star ∈ sys.paramSetOf s.h_θ_cur ∧ s.h_θ_cur ≤ sys.h_θ ∧ s.θ_bar_cur ∈ sys.paramSet ∧
    (0 < k → sys.IsChebyshevFeasible s.h_θ_cur s.r_opt_cur s.θ_bar_cur ∧
      ∀ r_c θ_c, sys.IsChebyshevFeasible s.h_θ_cur r_c θ_c →
        chebyshevObjective μ s.θ_bar_prev r_c θ_c ≤
          chebyshevObjective μ s.θ_bar_prev s.r_opt_cur s.θ_bar_cur) ∧
    ∀ i < k, s.x_hist (i + 1) =
      sys.step θ_star (s.x_hist i) ((s.γ_hist i).controlInput K hN (s.x_hist i)) (w_seq i)

private noncomputable def closedLoopNextStep
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) {N N_θ : ℕ} (τ_win : ℕ) (μ : ℝ) (hp : 0 < p) (hN : 0 < N)
    (hθ_comp : IsCompact sys.paramSet) (hw_ne : sys.disturbanceSet.Nonempty)
    (hw_comp : IsCompact sys.disturbanceSet) (hX0 : X0.IsValidPolytope)
    (hrank : sys.SatisfiesFullRankSetpoint N) {θ_star : Fin p → ℝ} (w_seq : ℕ → Fin n → ℝ)
    (hw_seq : ∀ k, w_seq k ∈ sys.disturbanceSet) (r : ℕ → Fin n_y → ℝ) (k : ℕ)
    (st : { s : ClosedLoopPrefix n m p n_θ n_w n_x q N N_θ //
      ClosedLoopInv sys X0 K μ hN θ_star w_seq r k s }) :
    { s : ClosedLoopPrefix n m p n_θ n_w n_x q N N_θ //
      ClosedLoopInv sys X0 K μ hN θ_star w_seq r (k + 1) s } :=
  let s := st.1
  let hinv := st.2
  let x_next := sys.step θ_star (s.x_hist k) ((s.γ_hist k).controlInput K hN (s.x_hist k))
    (w_seq k)
  let x_hist_next : ℕ → Fin n → ℝ := fun i ↦ if i ≤ k then s.x_hist i else x_next
  let u_hist_cur : ℕ → Fin m → ℝ := fun i ↦ (s.γ_hist i).controlInput K hN (x_hist_next i)
  let Δ_next := sys.nonFalsifiedSet x_hist_next u_hist_cur (min (k + 1) τ_win) (k + 1)
  let h_θ_next := sys.updateParamBound s.h_θ_cur Δ_next
  have htraj_lt : ∀ i < k + 1, x_hist_next (i + 1) =
      sys.step θ_star (x_hist_next i) (u_hist_cur i) (w_seq i) := fun i hi ↦ by
    have hik : i ≤ k := Nat.lt_succ_iff.mp hi
    have hxi : x_hist_next i = s.x_hist i := by simp [x_hist_next, hik]
    have hui : u_hist_cur i = (s.γ_hist i).controlInput K hN (s.x_hist i) := by
      simp [u_hist_cur, hxi]
    rw [hxi, hui]
    by_cases hlt : i < k
    · have hi1 : i + 1 ≤ k := hlt
      have hx1 : x_hist_next (i + 1) = s.x_hist (i + 1) := by simp [x_hist_next, hi1]
      rw [hx1]; exact hinv.2.2.2.2.2 i hlt
    · have hik_eq : i = k := le_antisymm hik (not_lt.mp hlt)
      have hx1 : x_hist_next (i + 1) = x_next := by rw [hik_eq]; simp [x_hist_next]
      rw [hx1, hik_eq]
  have hθ_star_Δ : θ_star ∈ Δ_next := sys.mem_nonFalsifiedSet_of_trajectory
    (fun i hi ↦ htraj_lt i (Finset.mem_Ico.mp hi).2) (fun i _ ↦ hw_seq i)
  have hθ_inter : (sys.paramSetOf s.h_θ_cur ∩ Δ_next).Nonempty := ⟨θ_star, hinv.2.1, hθ_star_Δ⟩
  have hθ_star_next : θ_star ∈ sys.paramSetOf h_θ_next :=
    sys.inter_subset_paramSetOf_updateParamBound s.h_θ_cur Δ_next ⟨hinv.2.1, hθ_star_Δ⟩
  have hle_θ : h_θ_next ≤ s.h_θ_cur := sys.updateParamBound_le_self hθ_inter
  have hle_θ0 : h_θ_next ≤ sys.h_θ := le_trans hle_θ hinv.2.2.1
  have hcomp_next : IsCompact (sys.paramSetOf h_θ_next) :=
    sys.isCompact_paramSetOf_of_le hle_θ0 hθ_comp
  have hcheb : ∃ p_opt : ℝ × (Fin p → ℝ), sys.IsChebyshevFeasible h_θ_next p_opt.1 p_opt.2 ∧
      ∀ r_c θ_c, sys.IsChebyshevFeasible h_θ_next r_c θ_c →
        chebyshevObjective μ s.θ_bar_cur r_c θ_c ≤
          chebyshevObjective μ s.θ_bar_cur p_opt.1 p_opt.2 := by
    obtain ⟨r_opt, θ_opt, hcf, hcm⟩ :=
      sys.exists_chebyshev_maximizer hp μ s.θ_bar_cur ⟨θ_star, hθ_star_next⟩ hcomp_next
    exact ⟨(r_opt, θ_opt), hcf, hcm⟩
  let r_opt_next := (Classical.choose hcheb).1
  let θ_bar_next := (Classical.choose hcheb).2
  have hcheb_spec := Classical.choose_spec hcheb
  have hθ_bar_next_mem : θ_bar_next ∈ sys.paramSet :=
    sys.paramSetOf_mono hle_θ0 (sys.mem_paramSetOf_of_isChebyshevFeasible hcheb_spec.1)
  have hex_γ : ∃ γ_next : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ,
      IsDualMPCFeasible sys X0 K N N_θ (k + 1) x_next h_θ_next θ_bar_next r γ_next :=
    (exists_dualMPCFeasible_succ hX0 hw_ne hw_comp hN hrank hinv.1 hinv.2.1 (hw_seq k)
      hle_θ hθ_star_next hθ_bar_next_mem).2
  let γ_next := Classical.choose hex_γ
  let γ_hist_next : ℕ → DualMPCDecisionVars n m n_θ n_w n_x q N N_θ :=
    fun i ↦ if i ≤ k then s.γ_hist i else γ_next
  ⟨⟨x_hist_next, h_θ_next, θ_bar_next, s.θ_bar_cur, r_opt_next, γ_hist_next⟩, by
    refine ⟨?_, hθ_star_next, hle_θ0, hθ_bar_next_mem, fun _ ↦ hcheb_spec, fun i hi ↦ ?_⟩
    · have hx_cur : x_hist_next (k + 1) = x_next := by simp [x_hist_next]
      have hγ_cur : γ_hist_next (k + 1) = γ_next := by simp [γ_hist_next]
      dsimp only; rw [hx_cur, hγ_cur]; exact Classical.choose_spec hex_γ
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hi
      have hγi : γ_hist_next i = s.γ_hist i := by simp [γ_hist_next, hik]
      dsimp only; rw [hγi]; exact htraj_lt i hi⟩

private lemma closedLoopNextStep_props
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N N_θ : ℕ} (τ_win : ℕ) (μ : ℝ) (hp : 0 < p) (hN : 0 < N)
    (hθ_comp : IsCompact sys.paramSet) (hw_ne : sys.disturbanceSet.Nonempty)
    (hw_comp : IsCompact sys.disturbanceSet) (hX0 : X0.IsValidPolytope)
    (hrank : sys.SatisfiesFullRankSetpoint N) {θ_star : Fin p → ℝ} (w_seq : ℕ → Fin n → ℝ)
    (hw_seq : ∀ k, w_seq k ∈ sys.disturbanceSet) (r : ℕ → Fin n_y → ℝ) (k : ℕ)
    (st : { s : ClosedLoopPrefix n m p n_θ n_w n_x q N N_θ //
      ClosedLoopInv sys X0 K μ hN θ_star w_seq r k s }) :
    let next := closedLoopNextStep sys X0 K τ_win μ hp hN hθ_comp hw_ne hw_comp hX0 hrank
      w_seq hw_seq r k st
    (∀ i ≤ k, next.1.x_hist i = st.1.x_hist i ∧ next.1.γ_hist i = st.1.γ_hist i) ∧
      next.1.h_θ_cur = sys.updateParamBound st.1.h_θ_cur
        (sys.nonFalsifiedSet next.1.x_hist
          (fun i ↦ (st.1.γ_hist i).controlInput K hN (next.1.x_hist i))
          (min (k + 1) τ_win) (k + 1)) ∧
      next.1.θ_bar_prev = st.1.θ_bar_cur :=
  ⟨fun i hik ↦ ⟨by change (if i ≤ k then st.1.x_hist i else _) = _; simp [hik],
    by change (if i ≤ k then st.1.γ_hist i else _) = _; simp [hik]⟩, rfl, rfl⟩

/-- **Full closed-loop recursive feasibility**: under full-rank setpoint solvability,
nonempty/compact parameter and disturbance domains, valid base polytope `X0`, and initial
feasibility at `k = 0`, the online dual adaptive MPC controller admits a causally coupled
closed-loop trajectory `(x_traj, h_θ_traj, θ_bar_traj, γ_traj)` across all `k : ℕ` satisfying
state transitions, set-membership updates, Chebyshev parameter estimation, MPC feasibility,
state-input constraints, and monotonic parameter-set containment. -/
theorem dualMPC_closedLoop_recursive_feasibility
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ)
    {N N_θ : ℕ} (τ_win : ℕ) (μ : ℝ) (hp : 0 < p) (hN : 0 < N)
    (hθ_comp : IsCompact sys.paramSet) (hw_ne : sys.disturbanceSet.Nonempty)
    (hw_comp : IsCompact sys.disturbanceSet) (hX0 : X0.IsValidPolytope)
    (hrank : sys.SatisfiesFullRankSetpoint N) {θ_star θ_bar₀ : Fin p → ℝ}
    (hθ_star : θ_star ∈ sys.paramSet) (hθ_bar₀ : θ_bar₀ ∈ sys.paramSet)
    {w_seq : ℕ → Fin n → ℝ} (hw_seq : ∀ k, w_seq k ∈ sys.disturbanceSet)
    {r : ℕ → Fin n_y → ℝ} {x₀ : Fin n → ℝ}
    {γ₀ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ}
    (hfeas₀ : IsDualMPCFeasible sys X0 K N N_θ 0 x₀ sys.h_θ θ_bar₀ r γ₀) :
    ∃ (x_traj : ℕ → Fin n → ℝ) (h_θ_traj : ℕ → Fin n_θ → ℝ) (θ_bar_traj : ℕ → Fin p → ℝ)
      (γ_traj : ℕ → DualMPCDecisionVars n m n_θ n_w n_x q N N_θ),
      x_traj 0 = x₀ ∧ h_θ_traj 0 = sys.h_θ ∧ θ_bar_traj 0 = θ_bar₀ ∧ γ_traj 0 = γ₀ ∧
      (∀ k : ℕ,
        x_traj (k + 1) =
          sys.step θ_star (x_traj k) ((γ_traj k).controlInput K hN (x_traj k)) (w_seq k) ∧
        h_θ_traj (k + 1) = sys.updateParamBound (h_θ_traj k)
          (sys.nonFalsifiedSet x_traj (fun i ↦ (γ_traj i).controlInput K hN (x_traj i))
            (min (k + 1) τ_win) (k + 1)) ∧
        (∃ r_opt : ℝ, sys.IsChebyshevFeasible (h_θ_traj (k + 1)) r_opt (θ_bar_traj (k + 1)) ∧
          ∀ r_c θ_c, sys.IsChebyshevFeasible (h_θ_traj (k + 1)) r_c θ_c →
            chebyshevObjective μ (θ_bar_traj k) r_c θ_c ≤
              chebyshevObjective μ (θ_bar_traj k) r_opt (θ_bar_traj (k + 1))) ∧
        IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r (γ_traj k) ∧
        (x_traj k, (γ_traj k).controlInput K hN (x_traj k)) ∈ sys.constraintSet ∧
        θ_star ∈ sys.paramSetOf (h_θ_traj k) ∧
        sys.paramSetOf (h_θ_traj (k + 1)) ⊆ sys.paramSetOf (h_θ_traj k) ∧
        sys.paramSetOf (h_θ_traj k) ⊆ sys.paramSet ∧
        θ_bar_traj k ∈ sys.paramSet) := by
  classical
  let seq : (k : ℕ) → { s : ClosedLoopPrefix n m p n_θ n_w n_x q N N_θ //
      ClosedLoopInv sys X0 K μ hN θ_star w_seq r k s } :=
    Nat.rec
      ⟨⟨fun _ ↦ x₀, sys.h_θ, θ_bar₀, θ_bar₀, 0, fun _ ↦ γ₀⟩,
        ⟨hfeas₀, hθ_star, le_rfl, hθ_bar₀, fun h0 ↦ absurd h0 (Nat.lt_irrefl 0),
          fun i hi ↦ False.elim (Nat.not_lt_zero i hi)⟩⟩
      (fun k cur ↦ closedLoopNextStep sys X0 K τ_win μ hp hN hθ_comp hw_ne hw_comp hX0 hrank
        w_seq hw_seq r k cur)
  let x_traj : ℕ → Fin n → ℝ := fun k ↦ (seq k).1.x_hist k
  let h_θ_traj : ℕ → Fin n_θ → ℝ := fun k ↦ (seq k).1.h_θ_cur
  let θ_bar_traj : ℕ → Fin p → ℝ := fun k ↦ (seq k).1.θ_bar_cur
  let γ_traj : ℕ → DualMPCDecisionVars n m n_θ n_w n_x q N N_θ := fun k ↦ (seq k).1.γ_hist k
  have hhist_eq : ∀ {i k : ℕ}, i ≤ k →
      (seq k).1.x_hist i = x_traj i ∧ (seq k).1.γ_hist i = γ_traj i := by
    intro i k hik
    induction k, hik using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ k' hk' ih =>
      have hp' := (closedLoopNextStep_props τ_win μ hp hN hθ_comp hw_ne hw_comp hX0 hrank
        w_seq hw_seq r k' (seq k')).1 i hk'
      exact ⟨hp'.1.trans ih.1, hp'.2.trans ih.2⟩
  refine ⟨x_traj, h_θ_traj, θ_bar_traj, γ_traj, rfl, rfl, rfl, rfl, fun k ↦ ?_⟩
  have hk_inv := (seq k).2
  have hk1_inv := (seq (k + 1)).2
  have hprops := closedLoopNextStep_props τ_win μ hp hN hθ_comp hw_ne hw_comp hX0 hrank
    w_seq hw_seq r k (seq k)
  have hx_step : x_traj (k + 1) =
      sys.step θ_star (x_traj k) ((γ_traj k).controlInput K hN (x_traj k)) (w_seq k) := by
    have hstep := hk1_inv.2.2.2.2.2 k (Nat.lt_succ_self k)
    change (seq (k + 1)).1.x_hist (k + 1) = _
    rw [hstep, (hhist_eq (Nat.le_succ k)).1, (hhist_eq (Nat.le_succ k)).2]
  have hΔ_eq :
      sys.nonFalsifiedSet (seq (k + 1)).1.x_hist
        (fun i ↦ ((seq k).1.γ_hist i).controlInput K hN ((seq (k + 1)).1.x_hist i))
        (min (k + 1) τ_win) (k + 1) =
      sys.nonFalsifiedSet x_traj (fun i ↦ (γ_traj i).controlInput K hN (x_traj i))
        (min (k + 1) τ_win) (k + 1) := by
    refine nonFalsifiedSet_congr (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · have hi1 : i + 1 ≤ k + 1 := (Finset.mem_Ico.mp hi).2
      have hik : i ≤ k := Nat.le_of_lt_succ hi1
      exact ⟨(hhist_eq (hik.trans (Nat.le_succ k))).1, (hhist_eq hi1).1⟩
    · have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_Ico.mp hi).2
      rw [(hhist_eq hik).2, (hhist_eq (hik.trans (Nat.le_succ k))).1]
  have hh_θ_step : h_θ_traj (k + 1) = sys.updateParamBound (h_θ_traj k)
      (sys.nonFalsifiedSet x_traj (fun i ↦ (γ_traj i).controlInput K hN (x_traj i))
        (min (k + 1) τ_win) (k + 1)) := by
    change (seq (k + 1)).1.h_θ_cur = _; rw [hprops.2.1, hΔ_eq]
  have hcheb_k1 : ∃ r_opt : ℝ, sys.IsChebyshevFeasible (h_θ_traj (k + 1)) r_opt
      (θ_bar_traj (k + 1)) ∧ ∀ r_c θ_c, sys.IsChebyshevFeasible (h_θ_traj (k + 1)) r_c θ_c →
        chebyshevObjective μ (θ_bar_traj k) r_c θ_c ≤
          chebyshevObjective μ (θ_bar_traj k) r_opt (θ_bar_traj (k + 1)) := by
    have hcheb' := hk1_inv.2.2.2.2.1 (Nat.succ_pos k)
    rw [hprops.2.2] at hcheb'
    exact ⟨(seq (k + 1)).1.r_opt_cur, hcheb'⟩
  have hcon_k : (x_traj k, (γ_traj k).controlInput K hN (x_traj k)) ∈ sys.constraintSet :=
    hk_inv.1.controlInput_mem_constraintSet hX0 ⟨θ_star, hk_inv.2.1⟩ hw_ne hw_comp hN
  have hsub_step : sys.paramSetOf (h_θ_traj (k + 1)) ⊆ sys.paramSetOf (h_θ_traj k) := by
    rw [hh_θ_step]
    have hΔ_star : θ_star ∈ sys.nonFalsifiedSet x_traj
        (fun i ↦ (γ_traj i).controlInput K hN (x_traj i)) (min (k + 1) τ_win) (k + 1) := by
      rw [← hΔ_eq]
      exact sys.mem_nonFalsifiedSet_of_trajectory
        (fun i hi ↦ by
          have hi_lt : i < k + 1 := (Finset.mem_Ico.mp hi).2
          have hstep := hk1_inv.2.2.2.2.2 i hi_lt
          have hγ_i := (hprops.1 i (Nat.le_of_lt_succ hi_lt)).2
          change (seq (k + 1)).1.x_hist (i + 1) =
            sys.step θ_star ((seq (k + 1)).1.x_hist i)
              (((seq k).1.γ_hist i).controlInput K hN ((seq (k + 1)).1.x_hist i)) (w_seq i)
          rw [← hγ_i]; exact hstep)
        (fun i _ ↦ hw_seq i)
    exact sys.paramSetOf_updateParamBound_subset ⟨θ_star, hk_inv.2.1, hΔ_star⟩
  exact ⟨hx_step, hh_θ_step, hcheb_k1, hk_inv.1, hcon_k, hk_inv.2.1, hsub_step,
    sys.paramSetOf_mono hk_inv.2.2.1, hk_inv.2.2.2.1⟩

/-- Horizon-bounded specialization of `dualMPC_closedLoop_recursive_feasibility` for `k ≤ T`. -/
theorem dualMPC_closedLoop_recursive_feasibility_le
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ)
    {N N_θ : ℕ} (T τ_win : ℕ) (μ : ℝ) (hp : 0 < p) (hN : 0 < N)
    (hθ_comp : IsCompact sys.paramSet) (hw_ne : sys.disturbanceSet.Nonempty)
    (hw_comp : IsCompact sys.disturbanceSet) (hX0 : X0.IsValidPolytope)
    (hrank : sys.SatisfiesFullRankSetpoint N) {θ_star θ_bar₀ : Fin p → ℝ}
    (hθ_star : θ_star ∈ sys.paramSet) (hθ_bar₀ : θ_bar₀ ∈ sys.paramSet)
    {w_seq : ℕ → Fin n → ℝ} (hw_seq : ∀ k, w_seq k ∈ sys.disturbanceSet)
    {r : ℕ → Fin n_y → ℝ} {x₀ : Fin n → ℝ}
    {γ₀ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ}
    (hfeas₀ : IsDualMPCFeasible sys X0 K N N_θ 0 x₀ sys.h_θ θ_bar₀ r γ₀) :
    ∃ (x_traj : ℕ → Fin n → ℝ) (h_θ_traj : ℕ → Fin n_θ → ℝ) (θ_bar_traj : ℕ → Fin p → ℝ)
      (γ_traj : ℕ → DualMPCDecisionVars n m n_θ n_w n_x q N N_θ),
      x_traj 0 = x₀ ∧ h_θ_traj 0 = sys.h_θ ∧ θ_bar_traj 0 = θ_bar₀ ∧ γ_traj 0 = γ₀ ∧
      (∀ k ≤ T, x_traj (k + 1) =
        sys.step θ_star (x_traj k) ((γ_traj k).controlInput K hN (x_traj k)) (w_seq k) ∧
        h_θ_traj (k + 1) = sys.updateParamBound (h_θ_traj k) (sys.nonFalsifiedSet x_traj
          (fun i ↦ (γ_traj i).controlInput K hN (x_traj i)) (min (k + 1) τ_win) (k + 1)) ∧
        IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r (γ_traj k) ∧
        (x_traj k, (γ_traj k).controlInput K hN (x_traj k)) ∈ sys.constraintSet ∧
        θ_star ∈ sys.paramSetOf (h_θ_traj k) ∧
        sys.paramSetOf (h_θ_traj (k + 1)) ⊆ sys.paramSetOf (h_θ_traj k) ∧
        sys.paramSetOf (h_θ_traj k) ⊆ sys.paramSet) := by
  obtain ⟨x_traj, h_θ_traj, θ_bar_traj, γ_traj, hx0, hh0, hθ0, hγ0, hall⟩ :=
    dualMPC_closedLoop_recursive_feasibility sys X0 K τ_win μ hp hN hθ_comp hw_ne hw_comp
      hX0 hrank hθ_star hθ_bar₀ hw_seq hfeas₀
  refine ⟨x_traj, h_θ_traj, θ_bar_traj, γ_traj, hx0, hh0, hθ0, hγ0, fun k _ ↦ ?_⟩
  rcases hall k with ⟨hx, hh, _, hf, hc, hth, hsub, hsub0, _⟩
  exact ⟨hx, hh, hf, hc, hth, hsub, hsub0⟩

/-- **Origin-neighborhood initial feasibility**: under `IsContractiveTubeShape` and
`SatisfiesFullRankSetpoint`, any initial state
`x₀ ∈ X0.homotheticSet 0 (1 / maxSupportFBar sys X0 K)` admits an initially feasible decision
tuple `γ₀` at `k = 0` for any reference trajectory `r` and lookahead horizon `N_θ`. -/
theorem exists_initial_dualMPCFeasible_of_isContractiveTubeShape
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N : ℕ} (N_θ : ℕ) {lam_c : ℝ} {θ_bar₀ : Fin p → ℝ}
    (r : ℕ → Fin n_y → ℝ) {x₀ : Fin n → ℝ} (hn : 0 < n) (hdom : sys.IsWellPosedDomains)
    (hX0 : X0.IsValidPolytope) (hrank : sys.SatisfiesFullRankSetpoint N)
    (hshape : IsContractiveTubeShape sys X0 K lam_c) (hθ_bar₀ : θ_bar₀ ∈ sys.paramSet)
    (hx₀ : x₀ ∈ X0.homotheticSet 0 (1 / maxSupportFBar sys X0 K)) :
    ∃ γ₀ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ,
      IsDualMPCFeasible sys X0 K N N_θ 0 x₀ sys.h_θ θ_bar₀ r γ₀ := by
  have hθ_ne : (sys.paramSetOf sys.h_θ).Nonempty := hdom.1
  have hw_ne : sys.disturbanceSet.Nonempty := ⟨0, hdom.2.2.1⟩
  have hw_comp : IsCompact sys.disturbanceSet := hdom.2.2.2.1
  have hZ : IsCompact sys.constraintSet := hdom.2.2.2.2
  have hf_pos : 0 < maxSupportFBar sys X0 K := maxSupportFBar_pos hn hX0 hZ K
  let α₀ : ℝ := 1 / maxSupportFBar sys X0 K
  have hα₀ : 0 ≤ α₀ := div_nonneg zero_le_one hf_pos.le
  obtain ⟨Λ_tilde, hterm_lp⟩ := exists_onlineTerminalLP_of_isContractiveTubeShape hn hX0 hZ hw_ne
    hw_comp hθ_ne (by rw [sys.paramSet_def]) hshape
  have hinv := (isRobustlyInvariantFor_homotheticSet_iff_exists_onlineTerminalLP hX0 hθ_ne hw_ne
    hw_comp K 0 0 hα₀).mpr ⟨Λ_tilde, hterm_lp⟩
  obtain ⟨x_bar, u_bar, hspt, hterm_spt⟩ :=
    sys.exists_setpoint_sequence_of_satisfiesFullRankSetpoint hrank hθ_bar₀ r 0
  let z : Fin (N + 1) → Fin n → ℝ := fun _ ↦ 0
  let α : Fin (N + 1) → ℝ := fun _ ↦ α₀
  let v : Fin N → Fin m → ℝ := fun l ↦ K *ᵥ x_bar l.castSucc
  have hlaw : ∀ (l : Fin N) (x : Fin n → ℝ),
      affineControlLaw K (x_bar l.castSucc) (v l) x = affineControlLaw K 0 0 x := fun l x ↦ by
    rw [affineControlLaw_apply, affineControlLaw_apply]; dsimp [v]; rw [Matrix.mulVec_sub]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, sub_zero, add_zero]; ring
  have hsem : SatisfiesRobustTubeSemantics sys X0 K N x₀ sys.h_θ x_bar z α v := by
    rw [satisfiesRobustTubeSemantics_iff]
    refine ⟨hx₀, fun l x hx ↦ ?_, fun l x hx θ hθ w hw ↦ ?_⟩
    · rw [hlaw l x]; exact (hinv x hx).1
    · rw [hlaw l x]; exact (hinv x hx).2 θ hθ w hw
  obtain ⟨Λ, hrlp⟩ := (robustTubeSemantics_iff_exists_dual hX0 hθ_ne hw_ne hw_comp K N x₀ x_bar
    z (fun _ ↦ hα₀) v).mp hsem
  rcases satisfiesRobustTubeLP_iff.mp hrlp with ⟨hΛ_nn, _, hx0_ineq, hineq, heq⟩
  have hplp : SatisfiesPredictedTubeLP sys X0 K N N_θ x₀ sys.h_θ θ_bar₀ x_bar z α v
      (fun l j ↦ Matrix.fromCols (Λ l j) 0) :=
    satisfiesPredictedTubeLP_fromCols_zero sys X0 K N N_θ x₀ sys.h_θ θ_bar₀ x_bar z α v Λ hΛ_nn
      hx0_ineq
      (fun l j ↦ by rw [predTubeResidualVertex_eq_tubeResidualVertex]; exact hineq l j)
      (fun l j ↦ by rw [predTubeRegressorVertex_eq_tubeRegressorVertex]; exact heq l j)
  refine ⟨⟨z, α, z, α, v, Λ, fun l j ↦ Matrix.fromCols (Λ l j) 0, x_bar, u_bar,
    0, 0, α₀, Λ_tilde⟩, ?_⟩
  rw [isDualMPCFeasible_iff]
  refine ⟨fun _ ↦ hα₀, fun _ ↦ hα₀, hrlp, hplp, fun l ↦ ?_, hterm_lp, ⟨rfl, le_rfl⟩, ?_⟩
  · simpa [Nat.zero_add] using hspt l
  · simpa [Nat.zero_add] using hterm_spt

/-- Initial feasibility at `x₀ = 0` under `IsContractiveTubeShape` and `SatisfiesFullRankSetpoint`.
-/
theorem exists_initial_dualMPCFeasible_zero_of_isContractiveTubeShape
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N : ℕ} (N_θ : ℕ) {lam_c : ℝ} {θ_bar₀ : Fin p → ℝ}
    (r : ℕ → Fin n_y → ℝ) (hn : 0 < n) (hdom : sys.IsWellPosedDomains) (hX0 : X0.IsValidPolytope)
    (hrank : sys.SatisfiesFullRankSetpoint N) (hshape : IsContractiveTubeShape sys X0 K lam_c)
    (hθ_bar₀ : θ_bar₀ ∈ sys.paramSet) :
    ∃ γ₀ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ,
      IsDualMPCFeasible sys X0 K N N_θ 0 0 sys.h_θ θ_bar₀ r γ₀ :=
  exists_initial_dualMPCFeasible_of_isContractiveTubeShape N_θ r hn hdom hX0 hrank hshape hθ_bar₀
    (X0.center_mem_homotheticSet 0 (1 / maxSupportFBar sys X0 K))

/-- **End-to-end closed-loop recursive feasibility from an origin neighborhood**: under well-posed
domains, `SatisfiesFullRankSetpoint`, and `IsContractiveTubeShape` (which also implies
`sys.IsRobustlyStabilizing K`), any `x₀ ∈ X0.homotheticSet 0 (1 / maxSupportFBar sys X0 K)` admits
a globally recursively feasible closed-loop dual adaptive MPC trajectory. -/
theorem dualMPC_closedLoop_of_isContractiveTubeShape
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) {N : ℕ} (N_θ τ_win : ℕ) (μ : ℝ) {lam_c : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hN : 0 < N) (hdom : sys.IsWellPosedDomains)
    (hX0 : X0.IsValidPolytope) (hrank : sys.SatisfiesFullRankSetpoint N)
    (hshape : IsContractiveTubeShape sys X0 K lam_c) {θ_star θ_bar₀ : Fin p → ℝ}
    (hθ_star : θ_star ∈ sys.paramSet) (hθ_bar₀ : θ_bar₀ ∈ sys.paramSet)
    {w_seq : ℕ → Fin n → ℝ} (hw_seq : ∀ k, w_seq k ∈ sys.disturbanceSet)
    (r : ℕ → Fin n_y → ℝ) {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ X0.homotheticSet 0 (1 / maxSupportFBar sys X0 K)) :
    sys.IsRobustlyStabilizing K ∧
      ∃ (x_traj : ℕ → Fin n → ℝ) (h_θ_traj : ℕ → Fin n_θ → ℝ) (θ_bar_traj : ℕ → Fin p → ℝ)
        (γ_traj : ℕ → DualMPCDecisionVars n m n_θ n_w n_x q N N_θ),
        x_traj 0 = x₀ ∧ h_θ_traj 0 = sys.h_θ ∧ θ_bar_traj 0 = θ_bar₀ ∧
        (∀ k : ℕ, x_traj (k + 1) =
          sys.step θ_star (x_traj k) ((γ_traj k).controlInput K hN (x_traj k)) (w_seq k) ∧
          h_θ_traj (k + 1) = sys.updateParamBound (h_θ_traj k) (sys.nonFalsifiedSet x_traj
            (fun i ↦ (γ_traj i).controlInput K hN (x_traj i)) (min (k + 1) τ_win) (k + 1)) ∧
          IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r (γ_traj k) ∧
          (x_traj k, (γ_traj k).controlInput K hN (x_traj k)) ∈ sys.constraintSet ∧
          θ_star ∈ sys.paramSetOf (h_θ_traj k) ∧
          sys.paramSetOf (h_θ_traj (k + 1)) ⊆ sys.paramSetOf (h_θ_traj k) ∧
          sys.paramSetOf (h_θ_traj k) ⊆ sys.paramSet) := by
  obtain ⟨γ₀, hfeas₀⟩ := exists_initial_dualMPCFeasible_of_isContractiveTubeShape N_θ r hn hdom
    hX0 hrank hshape hθ_bar₀ hx₀
  obtain ⟨x_traj, h_θ_traj, θ_bar_traj, γ_traj, hx_0, hh_0, hθ_0, _, hall⟩ :=
    dualMPC_closedLoop_recursive_feasibility sys X0 K τ_win μ hp hN hdom.2.1 ⟨0, hdom.2.2.1⟩
      hdom.2.2.2.1 hX0 hrank hθ_star hθ_bar₀ hw_seq hfeas₀
  refine ⟨hshape.1.isRobustlyStabilizing hX0,
    x_traj, h_θ_traj, θ_bar_traj, γ_traj, hx_0, hh_0, hθ_0, fun k ↦ ?_⟩
  rcases hall k with ⟨hx, hh, _, hf, hc, hth, hsub, hsub0, _⟩
  exact ⟨hx, hh, hf, hc, hth, hsub, hsub0⟩

/-- **Existence of $\varepsilon$-optimal active exploratory MPC solutions**: whenever the dual
adaptive MPC problem is feasible at step `k` and `0 ≤ lam_c < 1`, the exploration-aware objective
`DualMPCDecisionVars.objective` is bounded below by `0` on the feasible set and admits a feasible
$\varepsilon$-minimizer for every `ε > 0`. -/
theorem exists_eps_optimal_dualMPCFeasible
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    (hX0 : X0.IsValidPolytope) (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) {lam_c : ℝ} (hlam0 : 0 ≤ lam_c) (hlam1 : lam_c < 1)
    (T N N_θ k : ℕ) {x_k : Fin n → ℝ} {h_θ_k : Fin n_θ → ℝ} {θ_bar_k : Fin p → ℝ}
    (r : ℕ → Fin n_y → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hfeas : ∃ γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ,
      IsDualMPCFeasible sys X0 K N N_θ k x_k h_θ_k θ_bar_k r γ) :
    let S := {γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ |
      IsDualMPCFeasible sys X0 K N N_θ k x_k h_θ_k θ_bar_k r γ}
    let obj := fun γ : DualMPCDecisionVars n m n_θ n_w n_x q N N_θ ↦
      γ.objective sys X0 Q R K lam_c T k r
    0 ≤ sInf (obj '' S) ∧
      ∃ γ_opt ∈ S, obj γ_opt < sInf (obj '' S) + ε := by
  intro S obj
  have hS_ne : S.Nonempty := hfeas
  have hne : (obj '' S).Nonempty := hS_ne.image obj
  have hnn : 0 ≤ sInf (obj '' S) := by
    refine le_csInf hne fun _ ⟨γ, _, hγ⟩ ↦ ?_
    rw [← hγ]; dsimp only [obj]; rw [DualMPCDecisionVars.objective_def]
    exact predictedTotalCost_nonneg sys hX0 Q R K hlam0 hlam1 T k N r γ.z_hat γ.α_hat γ.x_bar
      γ.u_bar γ.v γ.u_tilde_N
  obtain ⟨val, ⟨γ_opt, hγ_opt, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf (obj '' S)) hε)
  exact ⟨hnn, γ_opt, hγ_opt, hlt⟩

private lemma dualMPC_closedLoop_forall_aux
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N N_θ : ℕ} (τ_win : ℕ) (hN : 0 < N)
    (hw_ne : sys.disturbanceSet.Nonempty) (hw_comp : IsCompact sys.disturbanceSet)
    (hX0 : X0.IsValidPolytope) (hrank : sys.SatisfiesFullRankSetpoint N)
    {θ_star : Fin p → ℝ} (hθ_star : θ_star ∈ sys.paramSet)
    {w_seq : ℕ → Fin n → ℝ} (hw_seq : ∀ k, w_seq k ∈ sys.disturbanceSet)
    {r : ℕ → Fin n_y → ℝ} {x₀ : Fin n → ℝ}
    {x_traj : ℕ → Fin n → ℝ} {h_θ_traj : ℕ → Fin n_θ → ℝ} {θ_bar_traj : ℕ → Fin p → ℝ}
    {γ_traj : ℕ → DualMPCDecisionVars n m n_θ n_w n_x q N N_θ}
    (hx0 : x_traj 0 = x₀) (hh0 : h_θ_traj 0 = sys.h_θ)
    (hθ_bar_step : ∀ k, h_θ_traj (k + 1) ≤ sys.h_θ → θ_bar_traj (k + 1) ∈ sys.paramSet)
    (hstep : ∀ k, x_traj (k + 1) =
      sys.step θ_star (x_traj k) ((γ_traj k).controlInput K hN (x_traj k)) (w_seq k))
    (hupd : ∀ k, h_θ_traj (k + 1) = sys.updateParamBound (h_θ_traj k)
      (sys.nonFalsifiedSet x_traj (fun i ↦ (γ_traj i).controlInput K hN (x_traj i))
        (min (k + 1) τ_win) (k + 1)))
    (hsolve : ∀ k,
      (∃ γ, IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r γ) →
        IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r (γ_traj k))
    (hfeas₀ : ∃ γ₀, IsDualMPCFeasible sys X0 K N N_θ 0 x₀ sys.h_θ (θ_bar_traj 0) r γ₀) :
    ∀ k : ℕ,
      (∃ γ, IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r γ) ∧
        IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r (γ_traj k) ∧
        (x_traj k, (γ_traj k).controlInput K hN (x_traj k)) ∈ sys.constraintSet ∧
        θ_star ∈ sys.paramSetOf (h_θ_traj k) ∧
        sys.paramSetOf (h_θ_traj (k + 1)) ⊆ sys.paramSetOf (h_θ_traj k) ∧
        sys.paramSetOf (h_θ_traj k) ⊆ sys.paramSet := by
  have hθ_star₀ : θ_star ∈ sys.paramSetOf sys.h_θ := by rwa [← sys.paramSet_def]
  have hinv : ∀ k : ℕ,
      (∃ γ, IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r γ) ∧
        θ_star ∈ sys.paramSetOf (h_θ_traj k) ∧ h_θ_traj k ≤ sys.h_θ := by
    intro k
    induction k with
    | zero =>
      rw [hx0, hh0]
      exact ⟨hfeas₀, hθ_star₀, le_rfl⟩
    | succ k ih =>
      rcases ih with ⟨hex_k, hθ_k, hle_k⟩
      have hfeas_k := hsolve k hex_k
      have hΔ : θ_star ∈ sys.nonFalsifiedSet x_traj
          (fun i ↦ (γ_traj i).controlInput K hN (x_traj i)) (min (k + 1) τ_win) (k + 1) :=
        sys.mem_nonFalsifiedSet_of_trajectory (fun i _ ↦ hstep i) (fun i _ ↦ hw_seq i)
      have hθ_next : θ_star ∈ sys.paramSetOf (h_θ_traj (k + 1)) := by
        rw [hupd k]
        exact sys.inter_subset_paramSetOf_updateParamBound (h_θ_traj k) _ ⟨hθ_k, hΔ⟩
      have hle_step : h_θ_traj (k + 1) ≤ h_θ_traj k := by
        rw [hupd k]; exact sys.updateParamBound_le_self ⟨θ_star, hθ_k, hΔ⟩
      have hle_next : h_θ_traj (k + 1) ≤ sys.h_θ := le_trans hle_step hle_k
      have hθ_bar_next : θ_bar_traj (k + 1) ∈ sys.paramSet := hθ_bar_step k hle_next
      have hex_next : ∃ γ_next, IsDualMPCFeasible sys X0 K N N_θ (k + 1)
          (x_traj (k + 1)) (h_θ_traj (k + 1)) (θ_bar_traj (k + 1)) r γ_next := by
        rw [hstep k]
        exact (exists_dualMPCFeasible_succ hX0 hw_ne hw_comp hN hrank hfeas_k hθ_k (hw_seq k)
          hle_step hθ_next hθ_bar_next).2
      exact ⟨hex_next, hθ_next, hle_next⟩
  intro k
  rcases hinv k with ⟨hex_k, hθ_k, hle_k⟩
  have hfeas_k := hsolve k hex_k
  have hcon_k := hfeas_k.controlInput_mem_constraintSet hX0 ⟨θ_star, hθ_k⟩ hw_ne hw_comp hN
  have hΔ : θ_star ∈ sys.nonFalsifiedSet x_traj
      (fun i ↦ (γ_traj i).controlInput K hN (x_traj i)) (min (k + 1) τ_win) (k + 1) :=
    sys.mem_nonFalsifiedSet_of_trajectory (fun i _ ↦ hstep i) (fun i _ ↦ hw_seq i)
  have hsub_step : sys.paramSetOf (h_θ_traj (k + 1)) ⊆ sys.paramSetOf (h_θ_traj k) := by
    rw [hupd k]; exact sys.paramSetOf_updateParamBound_subset ⟨θ_star, hθ_k, hΔ⟩
  have hsub0 : sys.paramSetOf (h_θ_traj k) ⊆ sys.paramSet := by
    rw [sys.paramSet_def]; exact sys.paramSetOf_mono hle_k
  exact ⟨hex_k, hfeas_k, hcon_k, hθ_k, hsub_step, hsub0⟩

/-- **Universal closed-loop recursive feasibility and constraint satisfaction**: for *every*
closed-loop trajectory `(x_traj, h_θ_traj, θ_bar_traj, γ_traj)` driven by any sound online MPC
solver (including active dual-control solvers minimizing `DualMPCDecisionVars.objective`), initial
feasibility at `k = 0` implies recursive feasibility, robust state-input constraint satisfaction,
true-parameter non-falsification, and monotone parameter-set shrinking at every step `k : ℕ`. -/
theorem dualMPC_closedLoop_forall_trajectory
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N N_θ : ℕ} (τ_win : ℕ) (hN : 0 < N)
    (hw_ne : sys.disturbanceSet.Nonempty) (hw_comp : IsCompact sys.disturbanceSet)
    (hX0 : X0.IsValidPolytope) (hrank : sys.SatisfiesFullRankSetpoint N)
    {θ_star : Fin p → ℝ} (hθ_star : θ_star ∈ sys.paramSet)
    {w_seq : ℕ → Fin n → ℝ} (hw_seq : ∀ k, w_seq k ∈ sys.disturbanceSet)
    {r : ℕ → Fin n_y → ℝ} {x₀ : Fin n → ℝ}
    {x_traj : ℕ → Fin n → ℝ} {h_θ_traj : ℕ → Fin n_θ → ℝ} {θ_bar_traj : ℕ → Fin p → ℝ}
    {γ_traj : ℕ → DualMPCDecisionVars n m n_θ n_w n_x q N N_θ}
    (hx0 : x_traj 0 = x₀) (hh0 : h_θ_traj 0 = sys.h_θ)
    (hθ_bar : ∀ k, θ_bar_traj k ∈ sys.paramSet)
    (hstep : ∀ k, x_traj (k + 1) =
      sys.step θ_star (x_traj k) ((γ_traj k).controlInput K hN (x_traj k)) (w_seq k))
    (hupd : ∀ k, h_θ_traj (k + 1) = sys.updateParamBound (h_θ_traj k)
      (sys.nonFalsifiedSet x_traj (fun i ↦ (γ_traj i).controlInput K hN (x_traj i))
        (min (k + 1) τ_win) (k + 1)))
    (hsolve : ∀ k,
      (∃ γ, IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r γ) →
        IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r (γ_traj k))
    (hfeas₀ : ∃ γ₀, IsDualMPCFeasible sys X0 K N N_θ 0 x₀ sys.h_θ (θ_bar_traj 0) r γ₀) :
    ∀ k : ℕ,
      (∃ γ, IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r γ) ∧
        IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r (γ_traj k) ∧
        (x_traj k, (γ_traj k).controlInput K hN (x_traj k)) ∈ sys.constraintSet ∧
        θ_star ∈ sys.paramSetOf (h_θ_traj k) ∧
        sys.paramSetOf (h_θ_traj (k + 1)) ⊆ sys.paramSetOf (h_θ_traj k) ∧
        sys.paramSetOf (h_θ_traj k) ⊆ sys.paramSet :=
  dualMPC_closedLoop_forall_aux τ_win hN hw_ne hw_comp hX0 hrank hθ_star hw_seq hx0 hh0
    (fun k _ ↦ hθ_bar (k + 1)) hstep hupd hsolve hfeas₀

/-- Horizon-bounded universal closed-loop recursive feasibility and constraint satisfaction for all
`k ≤ T`. -/
theorem dualMPC_closedLoop_forall_trajectory_le
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N N_θ : ℕ} (T τ_win : ℕ) (hN : 0 < N)
    (hw_ne : sys.disturbanceSet.Nonempty) (hw_comp : IsCompact sys.disturbanceSet)
    (hX0 : X0.IsValidPolytope) (hrank : sys.SatisfiesFullRankSetpoint N)
    {θ_star : Fin p → ℝ} (hθ_star : θ_star ∈ sys.paramSet)
    {w_seq : ℕ → Fin n → ℝ} (hw_seq : ∀ k, w_seq k ∈ sys.disturbanceSet)
    {r : ℕ → Fin n_y → ℝ} {x₀ : Fin n → ℝ}
    {x_traj : ℕ → Fin n → ℝ} {h_θ_traj : ℕ → Fin n_θ → ℝ} {θ_bar_traj : ℕ → Fin p → ℝ}
    {γ_traj : ℕ → DualMPCDecisionVars n m n_θ n_w n_x q N N_θ}
    (hx0 : x_traj 0 = x₀) (hh0 : h_θ_traj 0 = sys.h_θ)
    (hθ_bar : ∀ k, θ_bar_traj k ∈ sys.paramSet)
    (hstep : ∀ k, x_traj (k + 1) =
      sys.step θ_star (x_traj k) ((γ_traj k).controlInput K hN (x_traj k)) (w_seq k))
    (hupd : ∀ k, h_θ_traj (k + 1) = sys.updateParamBound (h_θ_traj k)
      (sys.nonFalsifiedSet x_traj (fun i ↦ (γ_traj i).controlInput K hN (x_traj i))
        (min (k + 1) τ_win) (k + 1)))
    (hsolve : ∀ k,
      (∃ γ, IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r γ) →
        IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r (γ_traj k))
    (hfeas₀ : ∃ γ₀, IsDualMPCFeasible sys X0 K N N_θ 0 x₀ sys.h_θ (θ_bar_traj 0) r γ₀) :
    ∀ k ≤ T,
      (∃ γ, IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r γ) ∧
        IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r (γ_traj k) ∧
        (x_traj k, (γ_traj k).controlInput K hN (x_traj k)) ∈ sys.constraintSet ∧
        θ_star ∈ sys.paramSetOf (h_θ_traj k) ∧
        sys.paramSetOf (h_θ_traj (k + 1)) ⊆ sys.paramSetOf (h_θ_traj k) ∧
        sys.paramSetOf (h_θ_traj k) ⊆ sys.paramSet :=
  fun k _ ↦ dualMPC_closedLoop_forall_trajectory τ_win hN hw_ne hw_comp hX0 hrank hθ_star hw_seq
    hx0 hh0 hθ_bar hstep hupd hsolve hfeas₀ k

/-- **Universal closed-loop recursive feasibility with Chebyshev parameter updates**: when
`θ_bar_traj 0 ∈ sys.paramSet` and each updated parameter estimate `θ_bar_traj (k + 1)` is Chebyshev-
feasible for `h_θ_traj (k + 1)` (as in the online Chebyshev center QP), every closed-loop
trajectory driven by any sound online MPC solver satisfies recursive feasibility, state-input
constraints, and `θ_bar_traj k ∈ sys.paramSet` at all steps `k : ℕ`. -/
theorem dualMPC_closedLoop_forall_trajectory_chebyshev
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N N_θ : ℕ} (τ_win : ℕ) (hN : 0 < N)
    (hw_ne : sys.disturbanceSet.Nonempty) (hw_comp : IsCompact sys.disturbanceSet)
    (hX0 : X0.IsValidPolytope) (hrank : sys.SatisfiesFullRankSetpoint N)
    {θ_star : Fin p → ℝ} (hθ_star : θ_star ∈ sys.paramSet)
    {w_seq : ℕ → Fin n → ℝ} (hw_seq : ∀ k, w_seq k ∈ sys.disturbanceSet)
    {r : ℕ → Fin n_y → ℝ} {x₀ : Fin n → ℝ}
    {x_traj : ℕ → Fin n → ℝ} {h_θ_traj : ℕ → Fin n_θ → ℝ} {θ_bar_traj : ℕ → Fin p → ℝ}
    {γ_traj : ℕ → DualMPCDecisionVars n m n_θ n_w n_x q N N_θ}
    (hx0 : x_traj 0 = x₀) (hh0 : h_θ_traj 0 = sys.h_θ)
    (hθ_bar₀ : θ_bar_traj 0 ∈ sys.paramSet)
    (hcheb : ∀ k, ∃ r_c : ℝ, sys.IsChebyshevFeasible (h_θ_traj (k + 1)) r_c (θ_bar_traj (k + 1)))
    (hstep : ∀ k, x_traj (k + 1) =
      sys.step θ_star (x_traj k) ((γ_traj k).controlInput K hN (x_traj k)) (w_seq k))
    (hupd : ∀ k, h_θ_traj (k + 1) = sys.updateParamBound (h_θ_traj k)
      (sys.nonFalsifiedSet x_traj (fun i ↦ (γ_traj i).controlInput K hN (x_traj i))
        (min (k + 1) τ_win) (k + 1)))
    (hsolve : ∀ k,
      (∃ γ, IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r γ) →
        IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r (γ_traj k))
    (hfeas₀ : ∃ γ₀, IsDualMPCFeasible sys X0 K N N_θ 0 x₀ sys.h_θ (θ_bar_traj 0) r γ₀) :
    ∀ k : ℕ,
      (∃ γ, IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r γ) ∧
        IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r (γ_traj k) ∧
        (x_traj k, (γ_traj k).controlInput K hN (x_traj k)) ∈ sys.constraintSet ∧
        θ_star ∈ sys.paramSetOf (h_θ_traj k) ∧
        θ_bar_traj k ∈ sys.paramSet ∧
        sys.paramSetOf (h_θ_traj (k + 1)) ⊆ sys.paramSetOf (h_θ_traj k) ∧
        sys.paramSetOf (h_θ_traj k) ⊆ sys.paramSet := by
  have hall := dualMPC_closedLoop_forall_aux τ_win hN hw_ne hw_comp hX0 hrank hθ_star hw_seq
    hx0 hh0 (fun k hle ↦ by
      obtain ⟨r_c, hcf⟩ := hcheb k
      rw [sys.paramSet_def]
      exact sys.paramSetOf_mono hle (sys.mem_paramSetOf_of_isChebyshevFeasible hcf))
    hstep hupd hsolve hfeas₀
  intro k
  rcases hall k with ⟨hex_k, hfeas_k, hcon_k, hθ_k, hsub_step, hsub0⟩
  have hθ_bar_k : θ_bar_traj k ∈ sys.paramSet := by
    cases k with
    | zero => exact hθ_bar₀
    | succ k' =>
      obtain ⟨r_c, hcf⟩ := hcheb k'
      exact hsub0 (sys.mem_paramSetOf_of_isChebyshevFeasible hcf)
  exact ⟨hex_k, hfeas_k, hcon_k, hθ_k, hθ_bar_k, hsub_step, hsub0⟩

/-- **Universal closed-loop recursive feasibility from the contractive origin neighborhood**: under
well-posed domains, `SatisfiesFullRankSetpoint`, and `IsContractiveTubeShape`, initial feasibility
at `k = 0` holds automatically for any `x₀ ∈ X0.homotheticSet 0 (1 / maxSupportFBar sys X0 K)`, so
every closed-loop trajectory driven by any sound online MPC solver remains feasible and satisfies
state-input constraints across all `k : ℕ`. -/
theorem dualMPC_closedLoop_forall_trajectory_of_isContractiveTubeShape
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N N_θ : ℕ} (τ_win : ℕ) {lam_c : ℝ}
    (hn : 0 < n) (hN : 0 < N) (hdom : sys.IsWellPosedDomains) (hX0 : X0.IsValidPolytope)
    (hrank : sys.SatisfiesFullRankSetpoint N) (hshape : IsContractiveTubeShape sys X0 K lam_c)
    {θ_star : Fin p → ℝ} (hθ_star : θ_star ∈ sys.paramSet)
    {w_seq : ℕ → Fin n → ℝ} (hw_seq : ∀ k, w_seq k ∈ sys.disturbanceSet)
    {r : ℕ → Fin n_y → ℝ} {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ X0.homotheticSet 0 (1 / maxSupportFBar sys X0 K))
    {x_traj : ℕ → Fin n → ℝ} {h_θ_traj : ℕ → Fin n_θ → ℝ} {θ_bar_traj : ℕ → Fin p → ℝ}
    {γ_traj : ℕ → DualMPCDecisionVars n m n_θ n_w n_x q N N_θ}
    (hx0 : x_traj 0 = x₀) (hh0 : h_θ_traj 0 = sys.h_θ)
    (hθ_bar : ∀ k, θ_bar_traj k ∈ sys.paramSet)
    (hstep : ∀ k, x_traj (k + 1) =
      sys.step θ_star (x_traj k) ((γ_traj k).controlInput K hN (x_traj k)) (w_seq k))
    (hupd : ∀ k, h_θ_traj (k + 1) = sys.updateParamBound (h_θ_traj k)
      (sys.nonFalsifiedSet x_traj (fun i ↦ (γ_traj i).controlInput K hN (x_traj i))
        (min (k + 1) τ_win) (k + 1)))
    (hsolve : ∀ k,
      (∃ γ, IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r γ) →
        IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r (γ_traj k)) :
    sys.IsRobustlyStabilizing K ∧
      ∀ k : ℕ,
        (∃ γ, IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r γ) ∧
          IsDualMPCFeasible sys X0 K N N_θ k (x_traj k) (h_θ_traj k) (θ_bar_traj k) r (γ_traj k) ∧
          (x_traj k, (γ_traj k).controlInput K hN (x_traj k)) ∈ sys.constraintSet ∧
          θ_star ∈ sys.paramSetOf (h_θ_traj k) ∧
          sys.paramSetOf (h_θ_traj (k + 1)) ⊆ sys.paramSetOf (h_θ_traj k) ∧
          sys.paramSetOf (h_θ_traj k) ⊆ sys.paramSet := by
  have hfeas₀ := exists_initial_dualMPCFeasible_of_isContractiveTubeShape N_θ r hn hdom hX0 hrank
    hshape (hθ_bar 0) hx₀
  exact ⟨hshape.1.isRobustlyStabilizing hX0,
    dualMPC_closedLoop_forall_trajectory τ_win hN ⟨0, hdom.2.2.1⟩ hdom.2.2.2.1 hX0 hrank hθ_star
      hw_seq hx0 hh0 hθ_bar hstep hupd hsolve hfeas₀⟩

end RecursiveFeasibility

end Papers.arxiv_2202_02351
