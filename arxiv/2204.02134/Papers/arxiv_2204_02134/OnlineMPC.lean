module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anilkumar Parsi, Andrea Iannelli, and Roy S. Smith, "Scalable tube model predictive control of
uncertain linear systems using ellipsoidal sets", arXiv:2204.02134 (v3),
https://arxiv.org/abs/2204.02134. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2204_02134.TerminalCostDesign

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Ellipsoidal Tube MPC Optimization and Closed-Loop Execution (`arXiv:2204.02134v3`)

Formalization of Section 4 (equations `\eqref{eq:OnlOptiVar}`, `\eqref{eq:OnlOptiProb}`, and
Algorithm `\ref{Alg:ETMPC}`) and the recursive-feasibility and geometric structure of the feasible
initial set `\mathbb{X}_N(\mathcal{X}_T)` of *Scalable tube model predictive control of uncertain
linear systems using ellipsoidal sets* (`arXiv:2204.02134v3`):

1. **Online semidefinite program (`\eqref{eq:OnlOptiVar}`–`\eqref{eq:OnlOptiProb}`)**:
   `Papers.«arxiv-2204.02134».OnlineSolution`, `Papers.«arxiv-2204.02134».OnlineSolution.cost`,
   `Papers.«arxiv-2204.02134».IsOnlineFeasible`, open-loop tube containment, polytopic constraint
   satisfaction, terminal inclusion, and worst-case stage/terminal cost guarantees.
2. **Feasible initial condition set `\mathbb{X}_N(\mathcal{X}_T)`**:
   `Papers.«arxiv-2204.02134».feasibleInitialSet`, containment of the terminal ellipsoid
   `baseEllipsoid sol.P ⊆ feasibleInitialSet` (hence `0 ∈ interior feasibleInitialSet`),
   containment in the state projection of `plant.constraintPolytope` for `N ≥ 1`, and boundedness
   when `plant.constraintPolytope` is compact.
3. **Constructive recursive feasibility transition**:
   `Papers.«arxiv-2204.02134».exists_onlineFeasible_next` proving that for any feasible online
   solution at state `x_k` and any admissible LFT transition `(Δ_k, w_k)` under
   `u_k = K (x_k - z_{0|k}) + v_{0|k}`, the next state `x_{k+1}` admits an explicit feasible
   `OnlineSolution` (shifting `0, …, N - 1` and resetting step `N` to `(0, 1)` via Proposition 4).
4. **Algorithm 1 (`\ref{Alg:ETMPC}`) closed-loop rollout**:
   `Papers.«arxiv-2204.02134».etmpcControl` and `Papers.«arxiv-2204.02134».etmpcRollout` defined via
   canonical `Dynamics.stateRollout`, together with `etmpcRollout_zero` and `etmpcRollout_succ`.

## Main declarations

- `Papers.«arxiv-2204.02134».OnlineSolution`, `Papers.«arxiv-2204.02134».OnlineSolution.cost`,
  `Papers.«arxiv-2204.02134».OnlineSolution.appliedInput`,
  `Papers.«arxiv-2204.02134».IsOnlineFeasible`.
- `Papers.«arxiv-2204.02134».feasibleInitialSet`,
  `Papers.«arxiv-2204.02134».baseEllipsoid_subset_feasibleInitialSet`,
  `Papers.«arxiv-2204.02134».zero_mem_interior_feasibleInitialSet`,
  `Papers.«arxiv-2204.02134».feasibleInitialSet_subset_fst_constraintPolytope`,
  `Papers.«arxiv-2204.02134».isBounded_feasibleInitialSet_of_isCompact`.
- `Papers.«arxiv-2204.02134».exists_onlineFeasible_next`,
  `Papers.«arxiv-2204.02134».etmpcControl`, `Papers.«arxiv-2204.02134».etmpcRollout`.

## Source correspondence

- `\eqref{eq:OnlOptiVar}`–`\eqref{eq:OnlOptiProb}` (`main.tex`,
  lines 756--772): `Papers.«arxiv-2204.02134».OnlineSolution`,
  `Papers.«arxiv-2204.02134».IsOnlineFeasible`, `Papers.«arxiv-2204.02134».feasibleInitialSet`.
- Algorithm 1 (`\label{Alg:ETMPC}`, lines 774--793):
  `Papers.«arxiv-2204.02134».etmpcControl`, `Papers.«arxiv-2204.02134».etmpcRollout`.

## Formalization notes

- **Positivity of `\alpha_{N|k}` in `\eqref{eq:OnlOptiProb}`**: `\eqref{eq:TubeParameterization}`
  (line 228) declares `\alpha_{l|k} ∈ ℝ_{>0}` for all `l ∈ ℕ_0^N`, whereas `\eqref{eq:OnlOptiProb}`
  (line 767) lists `∀ l ∈ ℕ_0^{N-1}` on the same line as `γ_{l|k}` and `T_{2,l|k}`. Consistent
  with `\eqref{eq:TubeParameterization}` and Appendix A.2 (line 1037), `IsOnlineFeasible` requires
  `0 < α l` for all `l : Fin (N + 1)` and `0 < τ₃ l`, `0 < τ₄ l` for all `l : Fin N`.
-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped MatrixOrder

namespace Papers.arxiv_2204_02134

section OnlineProgram

variable {nx nu nw nc : Type*} {δ : ℕ} {nΔ : Fin δ → Type*}

/-- Decision variable bundle `R_k` of the online ETMPC optimization problem `\eqref{eq:OnlOptiVar}`
over prediction horizon `N`. -/
@[ext]
structure OnlineSolution (nx nu : Type*) (δ N : ℕ) where
  /-- Tube centers `{z_{l|k}}_{l=0}^N`. -/
  z : Fin (N + 1) → nx → ℝ
  /-- Tube scalings `{α_{l|k}}_{l=0}^N`. -/
  α : Fin (N + 1) → ℝ
  /-- Feedforward control offsets `{v_{l|k}}_{l=0}^{N-1}`. -/
  v : Fin N → nu → ℝ
  /-- State S-procedure multipliers `{τ_{1,l|k}}_{l=0}^{N-1}`. -/
  τ₁ : Fin N → ℝ
  /-- Perturbation S-procedure multipliers `{τ_{2,l|k,j}}_{l=0, j=1}^{N-1, δ}`. -/
  τ₂ : Fin N → Fin δ → ℝ
  /-- Disturbance S-procedure multipliers `{τ_{3,l|k}}_{l=0}^{N-1}`. -/
  τ₃ : Fin N → ℝ
  /-- Stage cost S-procedure multipliers `{τ_{4,l|k}}_{l=0}^{N-1}`. -/
  τ₄ : Fin N → ℝ
  /-- Worst-case stage cost upper bounds `{γ_{l|k}}_{l=0}^{N-1}`. -/
  γ : Fin N → ℝ
  /-- Terminal set S-procedure multiplier `τ_{1,T}`. -/
  τ₁T : ℝ
  /-- Terminal cost S-procedure multiplier `τ_{2,T}`. -/
  τ₂T : ℝ
  /-- Worst-case terminal cost upper bound `γ_T`. -/
  γT : ℝ

/-- Online objective `\sum_{l=0}^{N-1} γ_{l|k} + γ_T` of `\eqref{eq:OnlOptiProb}`. -/
def OnlineSolution.cost {N : ℕ} (R : OnlineSolution nx nu δ N) : ℝ :=
  (∑ l : Fin N, R.γ l) + R.γT

/-- Definitional expansion of `Papers.«arxiv-2204.02134».OnlineSolution.cost`. -/
lemma onlineSolution_cost_def {N : ℕ} (R : OnlineSolution nx nu δ N) :
    R.cost = (∑ l : Fin N, R.γ l) + R.γT :=
  rfl

/-- Control input `u_k = K (x_k - z_{0|k}) + v_{0|k}` applied at step `k` in Algorithm 1
(`\ref{Alg:ETMPC}`, line 789) when `N ≥ 1`, and terminal feedback `K x_k` when `N = 0`. -/
def OnlineSolution.appliedInput [Fintype nx] {N : ℕ} (K : Matrix nu nx ℝ)
    (R : OnlineSolution nx nu δ N) (xk : nx → ℝ) : nu → ℝ :=
  if hN : 0 < N then
    tubeControlLaw K (R.z 0) (R.v ⟨0, hN⟩) xk
  else
    K *ᵥ xk

/-- Definitional expansion of `Papers.«arxiv-2204.02134».OnlineSolution.appliedInput`. -/
lemma onlineSolution_appliedInput_def [Fintype nx] {N : ℕ} (K : Matrix nu nx ℝ)
    (R : OnlineSolution nx nu δ N) (xk : nx → ℝ) :
    R.appliedInput K xk =
      if hN : 0 < N then tubeControlLaw K (R.z 0) (R.v ⟨0, hN⟩) xk else K *ᵥ xk :=
  rfl

@[simp]
lemma onlineSolution_appliedInput_succ [Fintype nx] {m : ℕ} (K : Matrix nu nx ℝ)
    (R : OnlineSolution nx nu δ (m + 1)) (xk : nx → ℝ) :
    R.appliedInput K xk = tubeControlLaw K (R.z 0) (R.v 0) xk := by
  simp [OnlineSolution.appliedInput]

/-- Feasibility predicate for the online semidefinite program `\eqref{eq:OnlOptiProb}` at measured
state `xk`, parameterized by `(P, K, P_C)` and Cholesky factor `L` (`P = Lᵀ * L`). -/
def IsOnlineFeasible
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [DecidableEq nu] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ)
    (P L : Matrix nx nx ℝ) (K : Matrix nu nx ℝ) (PC : Matrix nx nx ℝ)
    (N : ℕ) (xk : nx → ℝ) (R : OnlineSolution nx nu δ N) : Prop :=
  0 < R.τ₁T ∧ 0 < R.τ₂T ∧ 0 < R.γT ∧
  (∀ l : Fin (N + 1), 0 < R.α l) ∧
  (∀ l : Fin N,
    0 < R.τ₁ l ∧ (∀ j : Fin δ, 0 < R.τ₂ l j) ∧ 0 < R.τ₃ l ∧ 0 < R.τ₄ l ∧ 0 < R.γ l) ∧
  initCondConstraint L xk (R.z 0) (R.α 0) ∧
  (∀ l : Fin N, ∀ i : nc,
    (plant.F *ᵥ R.z l.castSucc + plant.G *ᵥ R.v l) i +
      R.α l.castSucc * stateInputTightening plant P K i ≤ 1) ∧
  termConsLMI P (R.z (Fin.last N)) (R.α (Fin.last N)) R.τ₁T ≤ 0 ∧
  termCostLMI P PC (R.z (Fin.last N)) (R.α (Fin.last N)) R.γT R.τ₂T ≤ 0 ∧
  (∀ l : Fin N,
    inclusionLMI plant P K (R.z l.castSucc) (R.z l.succ) (R.v l)
      (R.α l.castSucc) (R.α l.succ) (R.τ₁ l) (R.τ₂ l) (R.τ₃ l) ≤ 0) ∧
  (∀ l : Fin N,
    stageCostLMI plant P K (R.z l.castSucc) (R.v l) (R.α l.castSucc) (R.γ l) (R.τ₄ l) ≤ 0)

/-- Definitional expansion of `Papers.«arxiv-2204.02134».IsOnlineFeasible`. -/
lemma isOnlineFeasible_def
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [DecidableEq nu] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ)
    (P L : Matrix nx nx ℝ) (K : Matrix nu nx ℝ) (PC : Matrix nx nx ℝ)
    (N : ℕ) (xk : nx → ℝ) (R : OnlineSolution nx nu δ N) :
    IsOnlineFeasible plant P L K PC N xk R =
      (0 < R.τ₁T ∧ 0 < R.τ₂T ∧ 0 < R.γT ∧
        (∀ l : Fin (N + 1), 0 < R.α l) ∧
        (∀ l : Fin N,
          0 < R.τ₁ l ∧ (∀ j : Fin δ, 0 < R.τ₂ l j) ∧ 0 < R.τ₃ l ∧ 0 < R.τ₄ l ∧ 0 < R.γ l) ∧
        initCondConstraint L xk (R.z 0) (R.α 0) ∧
        (∀ l : Fin N, ∀ i : nc,
          (plant.F *ᵥ R.z l.castSucc + plant.G *ᵥ R.v l) i +
            R.α l.castSucc * stateInputTightening plant P K i ≤ 1) ∧
        termConsLMI P (R.z (Fin.last N)) (R.α (Fin.last N)) R.τ₁T ≤ 0 ∧
        termCostLMI P PC (R.z (Fin.last N)) (R.α (Fin.last N)) R.γT R.τ₂T ≤ 0 ∧
        (∀ l : Fin N,
          inclusionLMI plant P K (R.z l.castSucc) (R.z l.succ) (R.v l)
            (R.α l.castSucc) (R.α l.succ) (R.τ₁ l) (R.τ₂ l) (R.τ₃ l) ≤ 0) ∧
        (∀ l : Fin N,
          stageCostLMI plant P K (R.z l.castSucc) (R.v l) (R.α l.castSucc) (R.γ l) (R.τ₄ l) ≤ 0)) :=
  rfl

namespace IsOnlineFeasible

variable [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)]
  [DecidableEq nx] [DecidableEq nu] [∀ j, DecidableEq (nΔ j)]
  {plant : LFTPlant nx nu nw nc δ nΔ}
  {P L : Matrix nx nx ℝ} {K : Matrix nu nx ℝ} {PC : Matrix nx nx ℝ}
  {N : ℕ} {xk : nx → ℝ} {R : OnlineSolution nx nu δ N}

/-- Initial state containment `xk ∈ tubeEllipsoid P (R.z 0) (R.α 0)` from `\eqref{eq:InitCond}`. -/
theorem mem_initial_tube (hL : P = Lᵀ * L)
    (h : IsOnlineFeasible plant P L K PC N xk R) :
    xk ∈ tubeEllipsoid P (R.z 0) (R.α 0) :=
  (initCondConstraint_iff_mem_tubeEllipsoid hL xk (R.z 0) (h.2.2.2.1 0).le).mp h.2.2.2.2.2.1

/-- Terminal tube containment
`tubeEllipsoid P (R.z (Fin.last N)) (R.α (Fin.last N)) ⊆ baseEllipsoid P` from
`\eqref{eq:TermConsRefo}`. -/
theorem terminal_tube_subset (hP : P.PosDef)
    (h : IsOnlineFeasible plant P L K PC N xk R) :
    tubeEllipsoid P (R.z (Fin.last N)) (R.α (Fin.last N)) ⊆ baseEllipsoid P :=
  (subset_baseEllipsoid_iff_termConsLMI hP (R.z (Fin.last N)) (h.2.2.2.1 (Fin.last N))).mpr
    ⟨R.τ₁T, h.1, h.2.2.2.2.2.2.2.1⟩

/-- State-input polytopic constraint satisfaction along every predicted tube slice `l : Fin N`. -/
theorem step_mem_constraintPolytope (hP : P.PosDef)
    (h : IsOnlineFeasible plant P L K PC N xk R) (l : Fin N)
    {x : nx → ℝ} (hx : x ∈ tubeEllipsoid P (R.z l.castSucc) (R.α l.castSucc)) :
    (x, tubeControlLaw K (R.z l.castSucc) (R.v l) x) ∈ plant.constraintPolytope :=
  constraintPolytope_of_tightening plant hP K (R.z l.castSucc) (R.v l)
    (h.2.2.2.1 l.castSucc).le (h.2.2.2.2.2.2.1 l) x hx

/-- Applied control `(xk, R.appliedInput K xk)` satisfies `(xk, u_k) ∈ plant.constraintPolytope`
for any `N ≥ 1` (and also for `N = 0` under offline constraint feasibility). -/
theorem applied_mem_constraintPolytope (hP : P.PosDef) (hL : P = Lᵀ * L)
    (hTermCons : ∀ x ∈ baseEllipsoid P, (x, K *ᵥ x) ∈ plant.constraintPolytope)
    (h : IsOnlineFeasible plant P L K PC N xk R) :
    (xk, R.appliedInput K xk) ∈ plant.constraintPolytope := by
  by_cases hN : 0 < N
  · simp only [OnlineSolution.appliedInput, hN, ↓reduceDIte]
    have h0 : (⟨0, hN⟩ : Fin N).castSucc = 0 := rfl
    have hmem : xk ∈ tubeEllipsoid P (R.z (⟨0, hN⟩ : Fin N).castSucc)
        (R.α (⟨0, hN⟩ : Fin N).castSucc) := by
      rw [h0]
      exact h.mem_initial_tube hL
    simpa only [h0] using h.step_mem_constraintPolytope hP ⟨0, hN⟩ hmem
  · simp only [OnlineSolution.appliedInput, hN, ↓reduceDIte]
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos hN
    subst hN0
    exact hTermCons xk (h.terminal_tube_subset hP (h.mem_initial_tube hL))

/-- One-step tube propagation along the prediction horizon from `\eqref{eq:InclusionRefo}`. -/
theorem step_tube_inclusion [Fintype nw] (hP : P.PosDef)
    (h : IsOnlineFeasible plant P L K PC N xk R) (l : Fin N)
    {x : nx → ℝ} (hx : x ∈ tubeEllipsoid P (R.z l.castSucc) (R.α l.castSucc))
    {Δ : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ} (hΔ : Δ ∈ plant.deltaSet)
    {w : nw → ℝ} (hw : w ∈ plant.disturbanceSet) :
    plant.closedLoopStep Δ x (tubeControlLaw K (R.z l.castSucc) (R.v l) x) w ∈
      tubeEllipsoid P (R.z l.succ) (R.α l.succ) := by
  have hl := h.2.2.2.2.1 l
  exact inclusionLMI_sound_delta plant hP K (R.z l.castSucc) (R.z l.succ) (R.v l)
    (h.2.2.2.1 l.castSucc).le (h.2.2.2.1 l.succ) hl.1.le (R.τ₂ l)
    (fun j ↦ (hl.2.1 j).le) hl.2.2.1.le (h.2.2.2.2.2.2.2.2.2.1 l) hx hΔ hw

/-- Stage cost upper bound `xᵀ Q_x x + uᵀ Q_u u ≤ γ_{l|k}` on slice `l`. -/
theorem step_stageCost_le (hP : P.PosDef)
    (h : IsOnlineFeasible plant P L K PC N xk R) (l : Fin N)
    {x : nx → ℝ} (hx : x ∈ tubeEllipsoid P (R.z l.castSucc) (R.α l.castSucc)) :
    x ⬝ᵥ plant.Qx *ᵥ x +
        tubeControlLaw K (R.z l.castSucc) (R.v l) x ⬝ᵥ
          plant.Qu *ᵥ tubeControlLaw K (R.z l.castSucc) (R.v l) x ≤
      R.γ l := by
  have hl := h.2.2.2.2.1 l
  exact stageCost_le_of_stageCostLMI plant hP K (R.z l.castSucc) (R.v l)
    hl.2.2.2.2.le hl.2.2.2.1.le (h.2.2.2.2.2.2.2.2.2.2 l) hx

/-- Terminal cost upper bound `xᵀ P_C x ≤ γ_T` on the terminal predicted slice `N`. -/
theorem terminalCost_le (hP : P.PosDef) (hPC : PC.PosDef)
    (h : IsOnlineFeasible plant P L K PC N xk R)
    {x : nx → ℝ} (hx : x ∈ tubeEllipsoid P (R.z (Fin.last N)) (R.α (Fin.last N))) :
    x ⬝ᵥ PC *ᵥ x ≤ R.γT :=
  termCost_le_of_termCostLMI hP hPC (R.z (Fin.last N)) h.2.2.1.le h.2.1.le
    h.2.2.2.2.2.2.2.2.1 hx

end IsOnlineFeasible

/-- Feasible initial condition region `\mathbb{X}_N(\mathcal{X}_T)` for the online optimization
problem `\eqref{eq:OnlOptiProb}`. -/
def feasibleInitialSet
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [DecidableEq nu] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ)
    (P L : Matrix nx nx ℝ) (K : Matrix nu nx ℝ) (PC : Matrix nx nx ℝ)
    (N : ℕ) : Set (nx → ℝ) :=
  { x₀ | ∃ R : OnlineSolution nx nu δ N, IsOnlineFeasible plant P L K PC N x₀ R }

/-- Membership characterization for `Papers.«arxiv-2204.02134».feasibleInitialSet`. -/
@[simp, grind =]
lemma mem_feasibleInitialSet_iff
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [DecidableEq nu] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ)
    (P L : Matrix nx nx ℝ) (K : Matrix nu nx ℝ) (PC : Matrix nx nx ℝ)
    (N : ℕ) (x₀ : nx → ℝ) :
    x₀ ∈ feasibleInitialSet plant P L K PC N ↔
      ∃ R : OnlineSolution nx nu δ N, IsOnlineFeasible plant P L K PC N x₀ R :=
  Iff.rfl

/-- Every state in `feasibleInitialSet` lies in the state projection of
`plant.constraintPolytope`. -/
theorem feasibleInitialSet_subset_fst_constraintPolytope
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [DecidableEq nu] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ)
    {P L : Matrix nx nx ℝ} (hP : P.PosDef) (hL : P = Lᵀ * L)
    (K : Matrix nu nx ℝ) (PC : Matrix nx nx ℝ)
    (hTermCons : ∀ x ∈ baseEllipsoid P, (x, K *ᵥ x) ∈ plant.constraintPolytope)
    (N : ℕ) :
    feasibleInitialSet plant P L K PC N ⊆ Prod.fst '' plant.constraintPolytope := by
  rintro x₀ ⟨R, hR⟩
  exact ⟨(x₀, R.appliedInput K x₀), hR.applied_mem_constraintPolytope hP hL hTermCons, rfl⟩

/-- Boundedness of `feasibleInitialSet` whenever `plant.constraintPolytope` is compact. -/
theorem isBounded_feasibleInitialSet_of_isCompact
    [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [DecidableEq nu] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ)
    (hC : IsCompact plant.constraintPolytope)
    {P L : Matrix nx nx ℝ} (hP : P.PosDef) (hL : P = Lᵀ * L)
    (K : Matrix nu nx ℝ) (PC : Matrix nx nx ℝ)
    (hTermCons : ∀ x ∈ baseEllipsoid P, (x, K *ᵥ x) ∈ plant.constraintPolytope)
    (N : ℕ) :
    Bornology.IsBounded (feasibleInitialSet plant P L K PC N) :=
  (hC.image continuous_fst).isBounded.subset
    (feasibleInitialSet_subset_fst_constraintPolytope plant hP hL K PC hTermCons N)

/-- The terminal ellipsoid `baseEllipsoid sol.P` is contained in `feasibleInitialSet` for every
horizon `N` whenever `sol` is offline-feasible and `PC ≻ 0` (via the stationary tube
`z_{l|0} = 0, α_{l|0} = 1, v_{l|0} = 0`). -/
theorem baseEllipsoid_subset_feasibleInitialSet
    [Fintype nx] [Fintype nu] [Finite nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [DecidableEq nu] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ)
    {sol : OfflineSolution nx nu δ} (hOff : IsOfflineFeasible plant sol)
    {L : Matrix nx nx ℝ} (hL : sol.P = Lᵀ * L)
    {PC : Matrix nx nx ℝ} (hPC : PC.PosDef) (N : ℕ) :
    baseEllipsoid sol.P ⊆ feasibleInitialSet plant sol.P L sol.K PC N := by
  intro x₀ hx₀
  have hP : sol.P.PosDef := hOff.p_posDef
  have hLMI_inv : invarianceLMI plant sol.P⁻¹ (sol.K * sol.P⁻¹) sol.τ₁O sol.τ₂O sol.τ₃O ≤ 0 := by
    rw [hOff.k_mul_p_inv_eq, hOff.p_inv_eq]
    exact hOff.2.2.2.2.1
  obtain ⟨τ₁_inc, τ₂_inc, τ₃_inc, hτ₁_inc, hτ₂_inc, hτ₃_inc, hInc⟩ :=
    candidate_inclusionLMI_of_invarianceLMI plant hP sol.K sol.τ₁O hOff.2.2.1 sol.τ₂O hOff.2.1
      sol.τ₃O hOff.2.2.2.1 hLMI_inv hOff.2.2.2.2.2.1 0 zero_lt_one
      (by simp only [tubeEllipsoid_zero_one, Subset.rfl])
  obtain ⟨τ₁T, hτ₁T_pos, hTermCons⟩ :=
    (subset_baseEllipsoid_iff_termConsLMI hP 0 zero_lt_one).mp
      (by simp only [tubeEllipsoid_zero_one, Subset.rfl])
  obtain ⟨γ_st, τ₄_st, hγ_st, hτ₄_st, hStageCost⟩ :=
    exists_stageCostLMI_of_posDef plant hP sol.K 0 zero_lt_one
  obtain ⟨γT, τ₂T, hγT_pos, hτ₂T_pos, hTermCost⟩ :=
    exists_termCostLMI_of_posDef hP hPC 0 zero_lt_one
  let R : OnlineSolution nx nu δ N :=
    { z := fun _ ↦ 0
      α := fun _ ↦ 1
      v := fun _ ↦ 0
      τ₁ := fun _ ↦ τ₁_inc
      τ₂ := fun _ ↦ τ₂_inc
      τ₃ := fun _ ↦ τ₃_inc
      τ₄ := fun _ ↦ τ₄_st
      γ := fun _ ↦ γ_st
      τ₁T := τ₁T
      τ₂T := τ₂T
      γT := γT }
  refine ⟨R, hτ₁T_pos, hτ₂T_pos, hγT_pos, fun _ ↦ zero_lt_one,
    fun _ ↦ ⟨hτ₁_inc, hτ₂_inc, hτ₃_inc, hτ₄_st, hγ_st⟩, ?_, ?_, hTermCons, hTermCost,
    fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [initCondConstraint_iff_mem_tubeEllipsoid hL x₀ 0 zero_le_one]
    simpa only [tubeEllipsoid_zero_one] using hx₀
  · intro l i
    have hTight_all :=
      (mem_constraintPolytope_iff_tightening plant hP sol.K 0 0 zero_le_one).mp (by
        intro x hx
        rw [tubeEllipsoid_zero_one] at hx
        simpa [tubeControlLaw_def] using hOff.terminal_constraints x hx) i
    simpa [R] using hTight_all
  · simpa [R] using hInc
  · simpa [R] using hStageCost

/-- Zero lies in the topological interior of `feasibleInitialSet` for every feasible offline design
and positive definite terminal cost matrix `P_C`. -/
theorem zero_mem_interior_feasibleInitialSet
    [Fintype nx] [Fintype nu] [Finite nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [DecidableEq nu] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ)
    {sol : OfflineSolution nx nu δ} (hOff : IsOfflineFeasible plant sol)
    {L : Matrix nx nx ℝ} (hL : sol.P = Lᵀ * L)
    {PC : Matrix nx nx ℝ} (hPC : PC.PosDef) (N : ℕ) :
    (0 : nx → ℝ) ∈ interior (feasibleInitialSet plant sol.P L sol.K PC N) :=
  interior_mono (baseEllipsoid_subset_feasibleInitialSet plant hOff hL hPC N)
    (zero_mem_interior_baseEllipsoid sol.P)

/-- **Constructive one-step recursive feasibility transition**: if `R` is online-feasible at `xk`
under an offline-feasible design `sol` and `PC ≻ 0`, then for any `Δ ∈ plant.deltaSet` and
`w ∈ plant.disturbanceSet`, the closed-loop successor
`x_next = plant.closedLoopStep Δ xk (R.appliedInput sol.K xk) w` admits an explicit feasible
`OnlineSolution` at step `k + 1`. -/
theorem exists_onlineFeasible_next
    [Fintype nx] [Fintype nu] [Fintype nw] [∀ j, Fintype (nΔ j)]
    [DecidableEq nx] [DecidableEq nu] [∀ j, DecidableEq (nΔ j)]
    (plant : LFTPlant nx nu nw nc δ nΔ)
    {sol : OfflineSolution nx nu δ} (hOff : IsOfflineFeasible plant sol)
    {L : Matrix nx nx ℝ} (hL : sol.P = Lᵀ * L)
    {PC : Matrix nx nx ℝ} (hPC : PC.PosDef)
    {N : ℕ} {xk : nx → ℝ} {R : OnlineSolution nx nu δ N}
    (hFeas : IsOnlineFeasible plant sol.P L sol.K PC N xk R)
    {Δ : Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ} (hΔ : Δ ∈ plant.deltaSet)
    {w : nw → ℝ} (hw : w ∈ plant.disturbanceSet) :
    ∃ R_next : OnlineSolution nx nu δ N,
      IsOnlineFeasible plant sol.P L sol.K PC N
        (plant.closedLoopStep Δ xk (R.appliedInput sol.K xk) w) R_next := by
  have hP : sol.P.PosDef := hOff.p_posDef
  cases N with
  | zero =>
    have hxk_base : xk ∈ baseEllipsoid sol.P :=
      hFeas.terminal_tube_subset hP (hFeas.mem_initial_tube hL)
    have hxn_base :
        plant.closedLoopStep Δ xk (R.appliedInput sol.K xk) w ∈ baseEllipsoid sol.P := by
      simpa [OnlineSolution.appliedInput] using hOff.terminalInvariant xk hxk_base Δ hΔ w hw
    exact baseEllipsoid_subset_feasibleInitialSet plant hOff hL hPC 0 hxn_base
  | succ m =>
    have hxk_mem : xk ∈ tubeEllipsoid sol.P (R.z 0) (R.α 0) := hFeas.mem_initial_tube hL
    have hxn_mem :
        plant.closedLoopStep Δ xk (R.appliedInput sol.K xk) w ∈
          tubeEllipsoid sol.P (R.z 1) (R.α 1) := by
      rw [onlineSolution_appliedInput_succ]
      exact hFeas.step_tube_inclusion hP 0 hxk_mem hΔ hw
    set zN := R.z (Fin.last (m + 1))
    set αN := R.α (Fin.last (m + 1))
    have hαN_pos : 0 < αN := hFeas.2.2.2.1 (Fin.last (m + 1))
    have hSubN : tubeEllipsoid sol.P zN αN ⊆ baseEllipsoid sol.P :=
      hFeas.terminal_tube_subset hP
    have hLMI_inv :
        invarianceLMI plant sol.P⁻¹ (sol.K * sol.P⁻¹) sol.τ₁O sol.τ₂O sol.τ₃O ≤ 0 := by
      rw [hOff.k_mul_p_inv_eq, hOff.p_inv_eq]
      exact hOff.2.2.2.2.1
    obtain ⟨τ₁_end, τ₂_end, τ₃_end, hτ₁_end, hτ₂_end, hτ₃_end, hInc_end⟩ :=
      candidate_inclusionLMI_of_invarianceLMI plant hP sol.K sol.τ₁O hOff.2.2.1 sol.τ₂O hOff.2.1
        sol.τ₃O hOff.2.2.2.1 hLMI_inv hOff.2.2.2.2.2.1 zN hαN_pos hSubN
    obtain ⟨γ_end, τ₄_end, hγ_end, hτ₄_end, hStage_end⟩ :=
      exists_stageCostLMI_of_posDef plant hP sol.K zN hαN_pos
    obtain ⟨τ₁T_new, hτ₁T_new, hTermCons_new⟩ :=
      (subset_baseEllipsoid_iff_termConsLMI hP 0 zero_lt_one).mp
        (by simp only [tubeEllipsoid_zero_one, Subset.rfl])
    obtain ⟨γT_new, τ₂T_new, hγT_new, hτ₂T_new, hTermCost_new⟩ :=
      exists_termCostLMI_of_posDef hP hPC 0 zero_lt_one
    let z_next : Fin (m + 2) → nx → ℝ := fun l ↦
      if hl : l.val < m + 1 then R.z ⟨l.val + 1, Nat.succ_lt_succ hl⟩ else 0
    let α_next : Fin (m + 2) → ℝ := fun l ↦
      if hl : l.val < m + 1 then R.α ⟨l.val + 1, Nat.succ_lt_succ hl⟩ else 1
    let v_next : Fin (m + 1) → nu → ℝ := fun l ↦
      if hl : l.val < m then R.v ⟨l.val + 1, Nat.succ_lt_succ hl⟩ else sol.K *ᵥ zN
    let τ₁_next : Fin (m + 1) → ℝ := fun l ↦
      if hl : l.val < m then R.τ₁ ⟨l.val + 1, Nat.succ_lt_succ hl⟩ else τ₁_end
    let τ₂_next : Fin (m + 1) → Fin δ → ℝ := fun l ↦
      if hl : l.val < m then R.τ₂ ⟨l.val + 1, Nat.succ_lt_succ hl⟩ else τ₂_end
    let τ₃_next : Fin (m + 1) → ℝ := fun l ↦
      if hl : l.val < m then R.τ₃ ⟨l.val + 1, Nat.succ_lt_succ hl⟩ else τ₃_end
    let τ₄_next : Fin (m + 1) → ℝ := fun l ↦
      if hl : l.val < m then R.τ₄ ⟨l.val + 1, Nat.succ_lt_succ hl⟩ else τ₄_end
    let γ_next : Fin (m + 1) → ℝ := fun l ↦
      if hl : l.val < m then R.γ ⟨l.val + 1, Nat.succ_lt_succ hl⟩ else γ_end
    let R_next : OnlineSolution nx nu δ (m + 1) :=
      { z := z_next
        α := α_next
        v := v_next
        τ₁ := τ₁_next
        τ₂ := τ₂_next
        τ₃ := τ₃_next
        τ₄ := τ₄_next
        γ := γ_next
        τ₁T := τ₁T_new
        τ₂T := τ₂T_new
        γT := γT_new }
    have hz_last : R_next.z (Fin.last (m + 1)) = 0 := by
      simp [R_next, z_next, Fin.last]
    have hα_last : R_next.α (Fin.last (m + 1)) = 1 := by
      simp [R_next, α_next, Fin.last]
    refine ⟨R_next, hτ₁T_new, hτ₂T_new, hγT_new, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro l
      dsimp only [R_next, α_next]
      split_ifs with hl
      · exact hFeas.2.2.2.1 ⟨l.val + 1, Nat.succ_lt_succ hl⟩
      · exact zero_lt_one
    · intro l
      dsimp only [R_next, τ₁_next, τ₂_next, τ₃_next, τ₄_next, γ_next]
      split_ifs with hl
      · exact hFeas.2.2.2.2.1 ⟨l.val + 1, Nat.succ_lt_succ hl⟩
      · exact ⟨hτ₁_end, hτ₂_end, hτ₃_end, hτ₄_end, hγ_end⟩
    · have hz0 : R_next.z 0 = R.z 1 := by
        simp [R_next, z_next]
      have hα0 : R_next.α 0 = R.α 1 := by
        simp [R_next, α_next]
      rw [hz0, hα0, initCondConstraint_iff_mem_tubeEllipsoid hL _ (R.z 1) (hFeas.2.2.2.1 1).le]
      exact hxn_mem
    · intro l i
      by_cases hl : l.val < m
      · let l' : Fin (m + 1) := ⟨l.val + 1, Nat.succ_lt_succ hl⟩
        have hz_eq : R_next.z l.castSucc = R.z l'.castSucc := by
          have hlt : l.castSucc.val < m + 1 := Nat.lt_succ_of_lt hl
          simp only [R_next, z_next, hlt, ↓reduceDIte]
          rfl
        have hα_eq : R_next.α l.castSucc = R.α l'.castSucc := by
          have hlt : l.castSucc.val < m + 1 := Nat.lt_succ_of_lt hl
          simp only [R_next, α_next, hlt, ↓reduceDIte]
          rfl
        have hv_eq : R_next.v l = R.v l' := by
          simp only [R_next, v_next, hl, ↓reduceDIte, l']
        rw [hz_eq, hv_eq, hα_eq]
        exact hFeas.2.2.2.2.2.2.1 l' i
      · have hlm : l.val = m := Nat.eq_of_lt_succ_of_not_lt l.isLt hl
        have hz_eq : R_next.z l.castSucc = zN := by
          have hlt : l.castSucc.val < m + 1 := by simp [hlm]
          simp only [R_next, z_next, hlt, ↓reduceDIte]
          congr 1
          ext
          simp [hlm, Fin.last]
        have hα_eq : R_next.α l.castSucc = αN := by
          have hlt : l.castSucc.val < m + 1 := by simp [hlm]
          simp only [R_next, α_next, hlt, ↓reduceDIte]
          congr 1
          ext
          simp [hlm, Fin.last]
        have hv_eq : R_next.v l = sol.K *ᵥ zN := by
          simp only [R_next, v_next, hl, ↓reduceDIte]
        rw [hz_eq, hv_eq, hα_eq]
        refine (mem_constraintPolytope_iff_tightening plant hP sol.K zN (sol.K *ᵥ zN)
          hαN_pos.le).mp (fun x hx ↦ ?_) i
        have hctrl : tubeControlLaw sol.K zN (sol.K *ᵥ zN) x = sol.K *ᵥ x := by
          rw [tubeControlLaw_def, mulVec_sub, sub_add_cancel]
        rw [hctrl]
        exact hOff.terminal_constraints x (hSubN hx)
    · rw [hz_last, hα_last]
      exact hTermCons_new
    · rw [hz_last, hα_last]
      exact hTermCost_new
    · intro l
      by_cases hl : l.val < m
      · let l' : Fin (m + 1) := ⟨l.val + 1, Nat.succ_lt_succ hl⟩
        have hz_cs : R_next.z l.castSucc = R.z l'.castSucc := by
          have hlt : l.castSucc.val < m + 1 := Nat.lt_succ_of_lt hl
          simp only [R_next, z_next, hlt, ↓reduceDIte]
          rfl
        have hz_s : R_next.z l.succ = R.z l'.succ := by
          have hlt : l.succ.val < m + 1 := Nat.succ_lt_succ hl
          simp only [R_next, z_next, hlt, ↓reduceDIte]
          rfl
        have hα_cs : R_next.α l.castSucc = R.α l'.castSucc := by
          have hlt : l.castSucc.val < m + 1 := Nat.lt_succ_of_lt hl
          simp only [R_next, α_next, hlt, ↓reduceDIte]
          rfl
        have hα_s : R_next.α l.succ = R.α l'.succ := by
          have hlt : l.succ.val < m + 1 := Nat.succ_lt_succ hl
          simp only [R_next, α_next, hlt, ↓reduceDIte]
          rfl
        have hv_eq : R_next.v l = R.v l' := by simp only [R_next, v_next, hl, ↓reduceDIte, l']
        have hτ₁_eq : R_next.τ₁ l = R.τ₁ l' := by simp only [R_next, τ₁_next, hl, ↓reduceDIte, l']
        have hτ₂_eq : R_next.τ₂ l = R.τ₂ l' := by simp only [R_next, τ₂_next, hl, ↓reduceDIte, l']
        have hτ₃_eq : R_next.τ₃ l = R.τ₃ l' := by simp only [R_next, τ₃_next, hl, ↓reduceDIte, l']
        rw [hz_cs, hz_s, hv_eq, hα_cs, hα_s, hτ₁_eq, hτ₂_eq, hτ₃_eq]
        exact hFeas.2.2.2.2.2.2.2.2.2.1 l'
      · have hlm : l.val = m := Nat.eq_of_lt_succ_of_not_lt l.isLt hl
        have hz_cs : R_next.z l.castSucc = zN := by
          have hlt : l.castSucc.val < m + 1 := by simp [hlm]
          simp only [R_next, z_next, hlt, ↓reduceDIte]
          congr 1; ext; simp [hlm, Fin.last]
        have hz_s : R_next.z l.succ = 0 := by
          have hnlt : ¬l.succ.val < m + 1 := by simp [hlm]
          simp only [R_next, z_next, hnlt, ↓reduceDIte]
        have hα_cs : R_next.α l.castSucc = αN := by
          have hlt : l.castSucc.val < m + 1 := by simp [hlm]
          simp only [R_next, α_next, hlt, ↓reduceDIte]
          congr 1; ext; simp [hlm, Fin.last]
        have hα_s : R_next.α l.succ = 1 := by
          have hnlt : ¬l.succ.val < m + 1 := by simp [hlm]
          simp only [R_next, α_next, hnlt, ↓reduceDIte]
        have hv_eq : R_next.v l = sol.K *ᵥ zN := by simp only [R_next, v_next, hl, ↓reduceDIte]
        have hτ₁_eq : R_next.τ₁ l = τ₁_end := by simp only [R_next, τ₁_next, hl, ↓reduceDIte]
        have hτ₂_eq : R_next.τ₂ l = τ₂_end := by simp only [R_next, τ₂_next, hl, ↓reduceDIte]
        have hτ₃_eq : R_next.τ₃ l = τ₃_end := by simp only [R_next, τ₃_next, hl, ↓reduceDIte]
        rw [hz_cs, hz_s, hv_eq, hα_cs, hα_s, hτ₁_eq, hτ₂_eq, hτ₃_eq]
        exact hInc_end
    · intro l
      by_cases hl : l.val < m
      · let l' : Fin (m + 1) := ⟨l.val + 1, Nat.succ_lt_succ hl⟩
        have hz_cs : R_next.z l.castSucc = R.z l'.castSucc := by
          have hlt : l.castSucc.val < m + 1 := Nat.lt_succ_of_lt hl
          simp only [R_next, z_next, hlt, ↓reduceDIte]
          rfl
        have hα_cs : R_next.α l.castSucc = R.α l'.castSucc := by
          have hlt : l.castSucc.val < m + 1 := Nat.lt_succ_of_lt hl
          simp only [R_next, α_next, hlt, ↓reduceDIte]
          rfl
        have hv_eq : R_next.v l = R.v l' := by simp only [R_next, v_next, hl, ↓reduceDIte, l']
        have hγ_eq : R_next.γ l = R.γ l' := by simp only [R_next, γ_next, hl, ↓reduceDIte, l']
        have hτ₄_eq : R_next.τ₄ l = R.τ₄ l' := by simp only [R_next, τ₄_next, hl, ↓reduceDIte, l']
        rw [hz_cs, hv_eq, hα_cs, hγ_eq, hτ₄_eq]
        exact hFeas.2.2.2.2.2.2.2.2.2.2 l'
      · have hlm : l.val = m := Nat.eq_of_lt_succ_of_not_lt l.isLt hl
        have hz_cs : R_next.z l.castSucc = zN := by
          have hlt : l.castSucc.val < m + 1 := by simp [hlm]
          simp only [R_next, z_next, hlt, ↓reduceDIte]
          congr 1; ext; simp [hlm, Fin.last]
        have hα_cs : R_next.α l.castSucc = αN := by
          have hlt : l.castSucc.val < m + 1 := by simp [hlm]
          simp only [R_next, α_next, hlt, ↓reduceDIte]
          congr 1; ext; simp [hlm, Fin.last]
        have hv_eq : R_next.v l = sol.K *ᵥ zN := by simp only [R_next, v_next, hl, ↓reduceDIte]
        have hγ_eq : R_next.γ l = γ_end := by simp only [R_next, γ_next, hl, ↓reduceDIte]
        have hτ₄_eq : R_next.τ₄ l = τ₄_end := by simp only [R_next, τ₄_next, hl, ↓reduceDIte]
        rw [hz_cs, hv_eq, hα_cs, hγ_eq, hτ₄_eq]
        exact hStage_end

/-! ### Algorithm 1 (`\ref{Alg:ETMPC}`): Receding-Horizon Closed-Loop Rollout -/

/-- Receding-horizon feedback control law of Algorithm 1 (`\ref{Alg:ETMPC}`, lines 788–789)
given any online solver `solver : (nx → ℝ) → OnlineSolution nx nu δ N`. -/
def etmpcControl [Fintype nx] {N : ℕ} (K : Matrix nu nx ℝ)
    (solver : (nx → ℝ) → OnlineSolution nx nu δ N) (xk : nx → ℝ) : nu → ℝ :=
  (solver xk).appliedInput K xk

/-- Definitional expansion of `Papers.«arxiv-2204.02134».etmpcControl`. -/
lemma etmpcControl_def [Fintype nx] {N : ℕ} (K : Matrix nu nx ℝ)
    (solver : (nx → ℝ) → OnlineSolution nx nu δ N) (xk : nx → ℝ) :
    etmpcControl K solver xk = (solver xk).appliedInput K xk :=
  rfl

/-- Closed-loop state trajectory generated by Algorithm 1 (`\ref{Alg:ETMPC}`), defined via
canonical `Dynamics.stateRollout` under LFT uncertainty `Δ` and disturbance `w`. -/
def etmpcRollout [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [Fintype nw] {N : ℕ}
    (plant : LFTPlant nx nu nw nc δ nΔ) (K : Matrix nu nx ℝ)
    (solver : (nx → ℝ) → OnlineSolution nx nu δ N)
    (x₀ : nx → ℝ)
    (Δ : ℕ → Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ) (w : ℕ → nw → ℝ) : ℕ → nx → ℝ :=
  Dynamics.stateRollout
    (fun _ x dw ↦ plant.closedLoopStep dw.1 x (etmpcControl K solver x) dw.2)
    x₀
    (fun k ↦ (Δ k, w k))

/-- Initial state of `Papers.«arxiv-2204.02134».etmpcRollout`. -/
@[simp, grind =]
lemma etmpcRollout_zero [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [Fintype nw] {N : ℕ}
    (plant : LFTPlant nx nu nw nc δ nΔ) (K : Matrix nu nx ℝ)
    (solver : (nx → ℝ) → OnlineSolution nx nu δ N)
    (x₀ : nx → ℝ)
    (Δ : ℕ → Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ) (w : ℕ → nw → ℝ) :
    etmpcRollout plant K solver x₀ Δ w 0 = x₀ :=
  rfl

/-- One-step transition of `Papers.«arxiv-2204.02134».etmpcRollout`. -/
@[simp, grind =]
lemma etmpcRollout_succ [Fintype nx] [Fintype nu] [∀ j, Fintype (nΔ j)] [Fintype nw] {N : ℕ}
    (plant : LFTPlant nx nu nw nc δ nΔ) (K : Matrix nu nx ℝ)
    (solver : (nx → ℝ) → OnlineSolution nx nu δ N)
    (x₀ : nx → ℝ)
    (Δ : ℕ → Matrix (Σ j, nΔ j) (Σ j, nΔ j) ℝ) (w : ℕ → nw → ℝ) (k : ℕ) :
    etmpcRollout plant K solver x₀ Δ w (k + 1) =
      plant.closedLoopStep (Δ k) (etmpcRollout plant K solver x₀ Δ w k)
        (etmpcControl K solver (etmpcRollout plant K solver x₀ Δ w k)) (w k) :=
  rfl

end OnlineProgram

end Papers.arxiv_2204_02134
