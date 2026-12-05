module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Leung, Frank Permenter, Ilya
   Kolmanovsky, "A Computationally Governed Log-domain Interior-point Method for Model
   Predictive Control", arXiv:2205.05648, https://arxiv.org/abs/2205.05648. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05648.NominalStability
public import PaperLib.Optimization.InteriorPoint.LogDomainConvergence

import Papers.arxiv_2205_05648.CondensedPolyhedron

/-!
# Suboptimal MPC Stability and LDIPM Warm-Starting (`arXiv:2205.05648`, Section IV)

This module formalizes Section IV of Jordan Leung, Frank Permenter, and Ilya V. Kolmanovsky,
*A Computationally Governed Log-domain Interior-point Method for Model Predictive Control*
(`arXiv:2205.05648`):

- One-step suboptimal Bellman inequality
  $V_N(A x + B \tilde{\mu}_0, v) \le J_N(x, v, \tilde{\mu}) - \lVert x - \bar{x}_v \rVert_Q^2$.
- **Theorem 4**: Recursive feasibility, pointwise constraint
  satisfaction, strict Lyapunov decrease under `\label{eq:costBoundForStab}`, asymptotic
  convergence $\lim_{k \to \infty} x_k = \bar{x}_v$, and Lyapunov + asymptotic stability under
  the positive-margin suboptimality bound
  $J_N(x, v, \tilde{\mu}(x, v)) \le V_N(x, v) + (1 - \alpha) \lVert x - \bar{x}_v \rVert_Q^2$
  ($\alpha \in (0, 1]$), together with a 1D counterexample showing why an unguarded strict
  inequality without margin or continuity permits $x_k = 1 + 2^{-k} \to 1 \ne 0$.
- **Corollary 1 & Assumption 5**:
  Selection of the LDIPM truncation tolerance $m \eta_{f,k} < \lVert x_k - \bar{x}_v \rVert_Q^2$
  guarantees `\label{eq:costBoundForStab}` for the finitely
  terminated output of the guarded Algorithm 1
  (`Optimization.InteriorPoint.longstepGuardedIter` at `longstepGuardedStopIter`), while a
  positive-margin tolerance yields full closed-loop stability
  (`closedLoop_stability_of_longstep_margin`) and a 1D counterexample shows why
  `\label{eq:eta_f_select}` alone without uniform margin is insufficient.
- **Primal and Log-Domain Warm-Start (`\label{eq:primalWS}` and `\label{eq:warmStartGamma}`)**:
  Feasibility of $\bar{\mu}_k = (\mu_{1,k-1}, \dots, \mu_{N-1,k-1},
  \bar{u}_v - K(\xi_{N,k-1} - \bar{x}_v))$, nonnegativity of the warm-started slack $\bar{s}_k$,
  and positivity $\exp(-\bar{\gamma}_k) = \max(\bar{s}_k / \sqrt{\eta_{k-1}}, \epsilon_s) > 0$.

## Main declarations

- `Papers.arxiv_2205_05648.suboptimal_mpcOptimalValue_step_le`,
  `Papers.arxiv_2205_05648.suboptimal_strict_decrease_of_costBound`,
  `Papers.arxiv_2205_05648.stabilityUnderSuboptimalMPC`,
  `Papers.arxiv_2205_05648.suboptimalMPC_strict_ineq_counterexample`,
  `Papers.arxiv_2205_05648.cor_eta_f_select_strict_ineq_counterexample`.
- `Papers.arxiv_2205_05648.IsAssumption5`,
  `Papers.arxiv_2205_05648.cor_eta_f_select`,
  `Papers.arxiv_2205_05648.cor_eta_f_select_margin`,
  `Papers.arxiv_2205_05648.longstepMPCFeedback`,
  `Papers.arxiv_2205_05648.closedLoop_stability_of_longstep_margin`.
- `Papers.arxiv_2205_05648.primalWarmStart`,
  `Papers.arxiv_2205_05648.isMPCFeasible_primalWarmStart`,
  `Papers.arxiv_2205_05648.nonneg_condensedSlack_primalWarmStart`,
  `Papers.arxiv_2205_05648.logDomainWarmStart`,
  `Papers.arxiv_2205_05648.exp_neg_logDomainWarmStart`.

## Source correspondence

Compiled TeX `main.tex` (`arXiv:2205.05648`):
- `\label{thm:stabUnderSubopt}`, `\label{eq:closedLoopSubopt}`
  (lines 393–406).
- `\label{cor:eta_f_select}`, `\label{ass:etaf_tolerance}`
  (lines 408–422).
- `\label{eq:primalWS}`, `\label{eq:warmStartGamma}` (lines 428–438).

## Formalization Notes

See `Papers/arxiv_2205_05648/README.md` (`## Formalization Notes`) for full details on
discrepancies with `main.tex`:

1. In `\label{thm:stabUnderSubopt}` (lines 393–403), the strict inequality
   $J(x, v, \tilde{\mu}(x, v)) < V(x, v) + \lVert x - \bar{x}_v \rVert_Q^2$ without continuity
   of $\tilde{\mu}$ or a positive margin $\alpha \in (0, 1]$ allows $x_k = 1 + 2^{-k} \to 1 \ne 0$
   (`suboptimalMPC_strict_ineq_counterexample`, and
   `cor_eta_f_select_strict_ineq_counterexample` for `\label{eq:eta_f_select}`).
   `stabilityUnderSuboptimalMPC` formalizes both the unguarded strict Lyapunov decrease and
   asymptotic stability with margin $\alpha \in (0, 1]$.
2. In `\label{thm:convergenceOfLDIPM}` (line 308), the paper writes $W$ instead of $H$ in the
   condensed objective; `cor_eta_f_select` uses the condensed Hessian $H$.
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace Papers.arxiv_2205_05648

/-! ### 1. Suboptimal MPC Stability -/

section SuboptimalStability

variable {ιx ιu ιy ιz ιv ιc : Type*}

/-- **One-step suboptimal Bellman inequality**: for any feasible control sequence $\tilde{\mu}$ of
$\mathcal{P}_N(x, v)$ ($N \ge 1$) under the DARE,
$$V_N(A x + B \tilde{\mu}_0, v) \le J_N(x, v, \tilde{\mu}) - \lVert x - \bar{x}_v \rVert_Q^2.$$ -/
theorem suboptimal_mpcOptimalValue_step_le [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [DecidableEq ιu] [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {E : Matrix ιz ιx ℝ} {F : Matrix ιz ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιz ιv ℝ}
    (hEq : IsEquilibriumBasis A B E F Gx Gu Gz)
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R P = P)
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} {N : ℕ} (hN : 1 ≤ N)
    {x : ιx → ℝ} {v : ιv → ℝ} {μTilde : Fin N → (ιu → ℝ)}
    (hFeas : IsMPCFeasible A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N x v μTilde) :
    mpcOptimalValue A B C D Q R P Gx Gu (Matrix.lqrGain A B R P) Y h N
        (A *ᵥ x + B *ᵥ μTilde ⟨0, hN⟩) v ≤
      mpcCost A B Q R P Gx Gu x v μTilde -
        ((x - eqState Gx v) ⬝ᵥ (Q *ᵥ (x - eqState Gx v))) := by
  set K := Matrix.lqrGain A B R P
  have hShiftFeas := isMPCFeasible_shiftedControlSeq hEq K hN hFeas
  have hValLe := mpcOptimalValue_le_mpcCost hQ hR.posSemidef hP Gx Gu K Y h hShiftFeas
  have hCostEq := mpcCost_shiftedControlSeq_eq hEq hR hP hdare hN x v μTilde
  have hRNonneg : 0 ≤ (μTilde ⟨0, hN⟩ - eqControl Gu v) ⬝ᵥ
      (R *ᵥ (μTilde ⟨0, hN⟩ - eqControl Gu v)) := by
    simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg _
  linarith

/-- Under the paper's strict suboptimality inequality
$J_N(x, v, \tilde{\mu}(x, v)) < V_N(x, v) + \lVert x - \bar{x}_v \rVert_Q^2$ on
$\Gamma_N \setminus \{(\bar{x}_v, v)\}$, closed-loop trajectories
enjoy recursive feasibility $(x_k, v) \in \Gamma_N$, pointwise output constraint satisfaction
$y_k \in \mathcal{Y}$, and strict Lyapunov decrease $V_N(x_{k+1}, v) < V_N(x_k, v)$ whenever
$x_k \ne \bar{x}_v$. -/
theorem suboptimal_strict_decrease_of_costBound [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [DecidableEq ιu] [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {E : Matrix ιz ιx ℝ} {F : Matrix ιz ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιz ιv ℝ}
    (hEq : IsEquilibriumBasis A B E F Gx Gu Gz)
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R P = P)
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} {N : ℕ} [NeZero N]
    {μTilde : (ιx → ℝ) → (ιv → ℝ) → Fin N → (ιu → ℝ)}
    (hFeas : ∀ x v, (x, v) ∈ feasibleParamSet A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N →
      IsMPCFeasible A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N x v (μTilde x v))
    (hSubopt : ∀ x v, (x, v) ∈ feasibleParamSet A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N →
      x ≠ eqState Gx v →
      mpcCost A B Q R P Gx Gu x v (μTilde x v) <
        mpcOptimalValue A B C D Q R P Gx Gu (Matrix.lqrGain A B R P) Y h N x v +
          ((x - eqState Gx v) ⬝ᵥ (Q *ᵥ (x - eqState Gx v))))
    {x₀ : ιx → ℝ} {v : ιv → ℝ}
    (hx₀ : (x₀, v) ∈ feasibleParamSet A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N) :
    let K := Matrix.lqrGain A B R P
    let uTilde : (ιx → ℝ) → (ιv → ℝ) → (ιu → ℝ) :=
      fun x v ↦ firstControlSelector N *ᵥ (fun p : Fin N × ιu ↦ μTilde x v p.1 p.2)
    (∀ k : ℕ, (closedLoopTrajectory A B uTilde x₀ v k, v) ∈
      feasibleParamSet A B C D Gx Gu K Y h N) ∧
    (∀ k : ℕ, constrainedOutput C D (closedLoopTrajectory A B uTilde x₀ v k)
      (uTilde (closedLoopTrajectory A B uTilde x₀ v k) v) ∈ constraintSet Y h) ∧
    (∀ k : ℕ, closedLoopTrajectory A B uTilde x₀ v k ≠ eqState Gx v →
      mpcOptimalValue A B C D Q R P Gx Gu K Y h N
          (closedLoopTrajectory A B uTilde x₀ v (k + 1)) v <
        mpcOptimalValue A B C D Q R P Gx Gu K Y h N
          (closedLoopTrajectory A B uTilde x₀ v k) v) := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  set K := Matrix.lqrGain A B R P
  set uTilde : (ιx → ℝ) → (ιv → ℝ) → (ιu → ℝ) :=
    fun x v ↦ firstControlSelector N *ᵥ (fun p : Fin N × ιu ↦ μTilde x v p.1 p.2)
  have huTildeEq : ∀ x v, uTilde x v = μTilde x v ⟨0, hN⟩ := fun x v ↦ by
    simpa [uTilde] using firstControlSelector_mulVec N (μTilde x v)
  have hFeasK : ∀ k : ℕ,
      (closedLoopTrajectory A B uTilde x₀ v k, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N := by
    intro k
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      rw [closedLoopTrajectory_succ, huTildeEq]
      exact feasibleParamSet_step_of_feasible hEq K hN (hFeas _ v ih)
  refine ⟨hFeasK, fun k ↦ ?_, fun k hNe ↦ ?_⟩
  · rw [huTildeEq]
    exact zero_output_mem_constraintSet_of_feasible Gx Gu K hN (hFeas _ v (hFeasK k))
  · rw [closedLoopTrajectory_succ, huTildeEq]
    have hStep := suboptimal_mpcOptimalValue_step_le hEq hQ hR hP hdare hN (hFeas _ v (hFeasK k))
    have hSub := hSubopt _ v (hFeasK k) hNe
    linarith

/-- **Theorem 4**: Under Assumptions 1–3, the DARE
$P = \mathrm{riccatiStep}\ A\ B\ Q\ R\ P$ ($P \succ 0$), horizon $N \ge 1$, and a suboptimal
feedback law $\tilde{\mu}(x, v)$ that is feasible on $\Gamma_N$ and satisfies the positive-margin
suboptimality bound
$$J_N(x, v, \tilde{\mu}(x, v)) \le V_N(x, v) + (1 - \alpha) \lVert x - \bar{x}_v \rVert_Q^2$$
for $\alpha \in (0, 1]$ (which implies `\label{eq:costBoundForStab}` on
$\Gamma_N \setminus \{(\bar{x}_v, v)\}$):
1. $(x_k, v) \in \Gamma_N$ for all $k \in \mathbb{N}$;
2. $y_k = C x_k + D \Xi \tilde{\mu}(x_k, v) \in \mathcal{Y}$ for all $k \in \mathbb{N}$;
3. $\lim_{k \to \infty} x_k = \bar{x}_v$;
4. If additionally $v \in \mathrm{Int}\,\mathcal{V}$, then $\bar{x}_v$ is Lyapunov and
   asymptotically stable. -/
theorem stabilityUnderSuboptimalMPC [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιy] [Fintype ιv] [DecidableEq ιv] [Finite ιc]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {E : Matrix ιv ιx ℝ} {F : Matrix ιv ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιv ιv ℝ}
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ}
    (hAss1 : IsAssumption1 A B Y h)
    (hEq : IsEquilibriumBasis A B E F Gx Gu Gz)
    (_hAss2 : IsAssumption2 Gz)
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hAss3 : IsAssumption3 Q R) (hP : P.PosDef)
    (hdare : Matrix.IsStabilizingDARE A B Q R P)
    {N : ℕ} [NeZero N]
    {α : ℝ} (hαPos : 0 < α)
    {μTilde : (ιx → ℝ) → (ιv → ℝ) → Fin N → (ιu → ℝ)}
    (hFeas : ∀ x v, (x, v) ∈ feasibleParamSet A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N →
      IsMPCFeasible A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N x v (μTilde x v))
    (hSuboptMargin : ∀ x v, (x, v) ∈ feasibleParamSet A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N →
      mpcCost A B Q R P Gx Gu x v (μTilde x v) ≤
        mpcOptimalValue A B C D Q R P Gx Gu (Matrix.lqrGain A B R P) Y h N x v +
          (1 - α) * ((x - eqState Gx v) ⬝ᵥ (Q *ᵥ (x - eqState Gx v)))) :
    let K := Matrix.lqrGain A B R P
    let uTilde : (ιx → ℝ) → (ιv → ℝ) → (ιu → ℝ) :=
      fun x v ↦ firstControlSelector N *ᵥ (fun p : Fin N × ιu ↦ μTilde x v p.1 p.2)
    (∀ x₀ v, (x₀, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N →
      (∀ k : ℕ, (closedLoopTrajectory A B uTilde x₀ v k, v) ∈
        feasibleParamSet A B C D Gx Gu K Y h N) ∧
      (∀ k : ℕ, constrainedOutput C D (closedLoopTrajectory A B uTilde x₀ v k)
        (uTilde (closedLoopTrajectory A B uTilde x₀ v k) v) ∈ constraintSet Y h) ∧
      Tendsto (closedLoopTrajectory A B uTilde x₀ v) atTop (𝓝 (eqState Gx v))) ∧
    (∀ v, v ∈ interior (admissibleRefSet C D Gx Gu Y h) →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ : ιx → ℝ, ‖x₀ - eqState Gx v‖ < δ →
        (x₀, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N ∧
        (∀ k : ℕ, ‖closedLoopTrajectory A B uTilde x₀ v k - eqState Gx v‖ < ε) ∧
        Tendsto (closedLoopTrajectory A B uTilde x₀ v) atTop (𝓝 (eqState Gx v))) := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  set K := Matrix.lqrGain A B R P
  set uTilde : (ιx → ℝ) → (ιv → ℝ) → (ιu → ℝ) :=
    fun x v ↦ firstControlSelector N *ᵥ (fun p : Fin N × ιu ↦ μTilde x v p.1 p.2)
  have huTildeEq : ∀ x v, uTilde x v = μTilde x v ⟨0, hN⟩ := fun x v ↦ by
    simpa [uTilde] using firstControlSelector_mulVec N (μTilde x v)
  obtain ⟨cQ, hcQPos, hQlb⟩ := exists_pos_lower_bound_of_posDef hAss3.1
  have hStepAlpha : ∀ x v, (x, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N →
      mpcOptimalValue A B C D Q R P Gx Gu K Y h N (A *ᵥ x + B *ᵥ uTilde x v) v ≤
        mpcOptimalValue A B C D Q R P Gx Gu K Y h N x v -
          α * ((x - eqState Gx v) ⬝ᵥ (Q *ᵥ (x - eqState Gx v))) := by
    intro x v hx
    rw [huTildeEq]
    have hStep := suboptimal_mpcOptimalValue_step_le hEq hAss3.1.posSemidef hAss3.2 hP.posSemidef
      hdare.2.1 hN (hFeas x v hx)
    have hSub := hSuboptMargin x v hx
    linarith
  have hTrajProp : ∀ x₀ v, (x₀, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N →
      (∀ k : ℕ, (closedLoopTrajectory A B uTilde x₀ v k, v) ∈
        feasibleParamSet A B C D Gx Gu K Y h N) ∧
      (∀ k : ℕ, constrainedOutput C D (closedLoopTrajectory A B uTilde x₀ v k)
        (uTilde (closedLoopTrajectory A B uTilde x₀ v k) v) ∈ constraintSet Y h) ∧
      Tendsto (closedLoopTrajectory A B uTilde x₀ v) atTop (𝓝 (eqState Gx v)) := by
    intro x₀ v hx₀
    have hFeasK : ∀ k : ℕ,
        (closedLoopTrajectory A B uTilde x₀ v k, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N := by
      intro k
      induction k with
      | zero => exact hx₀
      | succ k ih =>
        rw [closedLoopTrajectory_succ, huTildeEq]
        exact feasibleParamSet_step_of_feasible hEq K hN (hFeas _ v ih)
    refine ⟨hFeasK, fun k ↦ ?_, ?_⟩
    · rw [huTildeEq]
      exact zero_output_mem_constraintSet_of_feasible Gx Gu K hN (hFeas _ v (hFeasK k))
    · set V : ℕ → ℝ := fun k ↦
        mpcOptimalValue A B C D Q R P Gx Gu K Y h N (closedLoopTrajectory A B uTilde x₀ v k) v
      set qStage : ℕ → ℝ := fun k ↦
        α * ((closedLoopTrajectory A B uTilde x₀ v k - eqState Gx v) ⬝ᵥ
          (Q *ᵥ (closedLoopTrajectory A B uTilde x₀ v k - eqState Gx v)))
      have hStepDec : ∀ k : ℕ, V (k + 1) ≤ V k - qStage k := fun k ↦
        hStepAlpha _ v (hFeasK k)
      have hVNonneg : ∀ k : ℕ, 0 ≤ V k := fun k ↦
        mpcOptimalValue_nonneg hAss3.1.posSemidef hAss3.2.posSemidef hP.posSemidef
          Gx Gu K Y h (hFeasK k)
      have hTeleSum : ∀ T : ℕ, ∑ k ∈ Finset.range T, qStage k ≤ V 0 := by
        intro T
        have hDiff : ∀ M : ℕ, (∑ k ∈ Finset.range M, qStage k) ≤ V 0 - V M := by
          intro M
          induction M with
          | zero => simp
          | succ M ihM =>
            rw [Finset.sum_range_succ]
            have hStep := hStepDec M
            linarith
        have hM := hDiff T
        have hNonneg := hVNonneg T
        linarith
      have hStageNonneg : ∀ k : ℕ, 0 ≤ qStage k := fun k ↦ by
        dsimp only [qStage]
        refine mul_nonneg (le_of_lt hαPos) ?_
        simpa only [star_trivial] using hAss3.1.posSemidef.dotProduct_mulVec_nonneg _
      have hSummable : Summable qStage := summable_of_sum_range_le hStageNonneg hTeleSum
      have hStageZero : Tendsto qStage atTop (𝓝 0) := hSummable.tendsto_atTop_zero
      rw [Metric.tendsto_nhds] at hStageZero ⊢
      intro ε hε
      have hTolPos : 0 < α * (cQ * (ε / 2) ^ 2) := by positivity
      refine (hStageZero (α * (cQ * (ε / 2) ^ 2)) hTolPos).mono fun k hk ↦ ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hStageNonneg k)] at hk
      have hLb := hQlb (closedLoopTrajectory A B uTilde x₀ v k - eqState Gx v)
      have hQuadLt : (closedLoopTrajectory A B uTilde x₀ v k - eqState Gx v) ⬝ᵥ
          (Q *ᵥ (closedLoopTrajectory A B uTilde x₀ v k - eqState Gx v)) < cQ * (ε / 2) ^ 2 := by
        nlinarith
      have hSqLt : ‖closedLoopTrajectory A B uTilde x₀ v k - eqState Gx v‖ ^ 2 < (ε / 2) ^ 2 := by
        nlinarith
      have hNormLt : ‖closedLoopTrajectory A B uTilde x₀ v k - eqState Gx v‖ < ε / 2 := by
        nlinarith [norm_nonneg (closedLoopTrajectory A B uTilde x₀ v k - eqState Gx v)]
      rw [dist_eq_norm]
      linarith
  refine ⟨hTrajProp, ?_⟩
  intro v hv ε hε
  have hInt : eqState Gx v ∈ interior (maxAdmissibleSetSlice A B C D Gx Gu K Y h v) :=
    eqState_mem_interior_maxAdmissibleSetSlice hdare.2.2 hAss1.2.2 hv
  obtain ⟨δ₀, hδ₀Pos, hBallOInf⟩ := Metric.isOpen_iff.mp isOpen_interior (eqState Gx v) hInt
  set CP : ℝ := ∑ i : ιx, ∑ j : ιx, |P i j|
  have hCPNonneg : 0 ≤ CP :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set δ₁ : ℝ := Real.sqrt (cQ * (ε / 2) ^ 2 / (CP + 1))
  have hδ₁Pos : 0 < δ₁ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨min δ₀ δ₁, lt_min hδ₀Pos hδ₁Pos, fun x₀ hx₀ ↦ ?_⟩
  have hx₀Lt0 : ‖x₀ - eqState Gx v‖ < δ₀ := lt_of_lt_of_le hx₀ (min_le_left _ _)
  have hx₀Lt1 : ‖x₀ - eqState Gx v‖ < δ₁ := lt_of_lt_of_le hx₀ (min_le_right _ _)
  have hx₀OInf : (x₀, v) ∈ maxAdmissibleSet A B C D Gx Gu K Y h := by
    have hx₀Slice : x₀ ∈ maxAdmissibleSetSlice A B C D Gx Gu K Y h v :=
      interior_subset (hBallOInf (by simpa [Metric.mem_ball, dist_eq_norm] using hx₀Lt0))
    exact hx₀Slice
  obtain ⟨hFeasLQR, hV0LeP⟩ := mpcOptimalValue_le_quad_P_of_mem_maxAdmissibleSet
    hEq hAss3.1.posSemidef hAss3.2 hP.posSemidef hdare.2.1 N hx₀OInf
  have hx₀Gamma : (x₀, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N := ⟨_, hFeasLQR⟩
  obtain ⟨hFeasK, _, hConv⟩ := hTrajProp x₀ v hx₀Gamma
  refine ⟨hx₀Gamma, fun k ↦ ?_, hConv⟩
  have hVkLeV0 : mpcOptimalValue A B C D Q R P Gx Gu K Y h N
      (closedLoopTrajectory A B uTilde x₀ v k) v ≤
      mpcOptimalValue A B C D Q R P Gx Gu K Y h N x₀ v := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [closedLoopTrajectory_succ]
      have hStep := hStepAlpha _ v (hFeasK k)
      have hStageNonneg : 0 ≤ α * ((closedLoopTrajectory A B uTilde x₀ v k - eqState Gx v) ⬝ᵥ
          (Q *ᵥ (closedLoopTrajectory A B uTilde x₀ v k - eqState Gx v))) := by
        refine mul_nonneg (le_of_lt hαPos) ?_
        simpa only [star_trivial] using hAss3.1.posSemidef.dotProduct_mulVec_nonneg _
      linarith
  have hStageLeVk : (closedLoopTrajectory A B uTilde x₀ v k - eqState Gx v) ⬝ᵥ
      (Q *ᵥ (closedLoopTrajectory A B uTilde x₀ v k - eqState Gx v)) ≤
      mpcOptimalValue A B C D Q R P Gx Gu K Y h N
        (closedLoopTrajectory A B uTilde x₀ v k) v :=
    stageZero_le_mpcOptimalValue hAss3.1.posSemidef hAss3.2.posSemidef hP.posSemidef
      Gx Gu K Y h hN (hFeasK k)
  have hP0Le : (x₀ - eqState Gx v) ⬝ᵥ (P *ᵥ (x₀ - eqState Gx v)) ≤
      (CP + 1) * ‖x₀ - eqState Gx v‖ ^ 2 := by
    have hAbs := abs_dotProduct_mulVec_le P (x₀ - eqState Gx v)
    have hLeAbs := le_abs_self ((x₀ - eqState Gx v) ⬝ᵥ (P *ᵥ (x₀ - eqState Gx v)))
    nlinarith [sq_nonneg ‖x₀ - eqState Gx v‖]
  have hNorm0Sq : ‖x₀ - eqState Gx v‖ ^ 2 < cQ * (ε / 2) ^ 2 / (CP + 1) := by
    have hSq : ‖x₀ - eqState Gx v‖ ^ 2 < δ₁ ^ 2 := by
      nlinarith [norm_nonneg (x₀ - eqState Gx v)]
    rw [Real.sq_sqrt (by positivity)] at hSq
    exact hSq
  have hLbK := hQlb (closedLoopTrajectory A B uTilde x₀ v k - eqState Gx v)
  have hRHS : (CP + 1) * ‖x₀ - eqState Gx v‖ ^ 2 < cQ * (ε / 2) ^ 2 := by
    have hMul := mul_lt_mul_of_pos_left hNorm0Sq (by positivity : 0 < CP + 1)
    have hCancel : (CP + 1) * (cQ * (ε / 2) ^ 2 / (CP + 1)) = cQ * (ε / 2) ^ 2 := by
      field_simp [ne_of_gt (by positivity : 0 < CP + 1)]
    linarith
  have hSqK : ‖closedLoopTrajectory A B uTilde x₀ v k - eqState Gx v‖ ^ 2 < (ε / 2) ^ 2 := by
    nlinarith
  nlinarith [norm_nonneg (closedLoopTrajectory A B uTilde x₀ v k - eqState Gx v)]

private lemma posDef_singleton_of_pos {c : ℝ} (hc : 0 < c) : (!![c]).PosDef := by
  have hEq : (!![c] : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal ![c] := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hEq, Matrix.posDef_diagonal_iff]; intro i; fin_cases i; exact hc

private abbrev canon1DA : Matrix (Fin 1) (Fin 1) ℝ := !![1]
private abbrev canon1DB : Matrix (Fin 1) (Fin 1) ℝ := !![1]
private abbrev canon1DC : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
private abbrev canon1DD : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
private abbrev canon1DE : Matrix (Fin 1) (Fin 1) ℝ := !![1]
private abbrev canon1DF : Matrix (Fin 1) (Fin 1) ℝ := 0
private abbrev canon1DGx : Matrix (Fin 1) (Fin 1) ℝ := !![1]
private abbrev canon1DGu : Matrix (Fin 1) (Fin 1) ℝ := 0
private abbrev canon1DGz : Matrix (Fin 1) (Fin 1) ℝ := !![1]
private abbrev canon1DY : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; -1, 0; 0, -1]
private abbrev canon1Dh : Fin 4 → ℝ := fun _ ↦ 4
private abbrev canon1DQ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
private abbrev canon1DR : Matrix (Fin 1) (Fin 1) ℝ := !![2]
private abbrev canon1DP : Matrix (Fin 1) (Fin 1) ℝ := !![2]

private lemma canon1D_lqrGain :
    Matrix.lqrGain canon1DA canon1DB canon1DR canon1DP = !![(1 / 2 : ℝ)] := by
  have hHess : Matrix.lqrControlHessian canon1DB canon1DR canon1DP = !![(4 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.lqrControlHessian_def]; simp [Matrix.mul_apply]; norm_num
  have hInv : (!![(4 : ℝ)])⁻¹ = !![(1 / 4 : ℝ)] := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  ext i j; fin_cases i; fin_cases j
  rw [Matrix.lqrGain_def, hHess, hInv]; simp [Matrix.mul_apply]; norm_num

private lemma canon1D_assumptions :
    IsAssumption1 canon1DA canon1DB canon1DY canon1Dh ∧
    IsEquilibriumBasis canon1DA canon1DB canon1DE canon1DF canon1DGx canon1DGu canon1DGz ∧
    IsAssumption2 canon1DGz ∧
    IsAssumption3 canon1DQ canon1DR ∧
    canon1DP.PosDef ∧
    Matrix.IsStabilizingDARE canon1DA canon1DB canon1DQ canon1DR canon1DP ∧
    (0 : Fin 1 → ℝ) ∈ interior (admissibleRefSet canon1DC canon1DD canon1DGx canon1DGu
      canon1DY canon1Dh) := by
  have hClosedSchur : (canon1DA - canon1DB * !![(1 / 2 : ℝ)]).IsSchurStable := by
    have hMat : canon1DA - canon1DB * !![(1 / 2 : ℝ)] =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    rw [hMat, Matrix.isSchurStable_iff]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    fin_cases i; fin_cases j; simp only [Fin.zero_eta, Matrix.zero_apply]
    have hPow : (fun k : ℕ ↦ (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ k) 0 0) =
        fun k : ℕ ↦ (1 / 2 : ℝ) ^ k := by
      ext k; rw [smul_pow, one_pow, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [hPow]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hYEq : constraintSet canon1DY canon1Dh =
      Set.Icc (fun _ : Fin 2 ↦ (-4 : ℝ)) (fun _ : Fin 2 ↦ 4) := by
    ext y; rw [mem_constraintSet_iff]; simp only [Set.mem_Icc, Pi.le_def]
    constructor
    · intro hy
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one]
      · have h2 := hy 2; simp [Matrix.mulVec, dotProduct] at h2; linarith
      · have h3 := hy 3; simp [Matrix.mulVec, dotProduct] at h3; linarith
      · have h0 := hy 0; simp [Matrix.mulVec, dotProduct] at h0; linarith
      · have h1 := hy 1; simp [Matrix.mulVec, dotProduct] at h1; linarith
    · rintro ⟨hLo, hHi⟩ i
      have := hLo 0; have := hLo 1; have := hHi 0; have := hHi 1
      fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> linarith
  have hZeroInt : (0 : Fin 2 → ℝ) ∈ interior (constraintSet canon1DY canon1Dh) := by
    have hPi : constraintSet canon1DY canon1Dh =
        Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-4 : ℝ) 4 := by
      rw [hYEq]; ext y; simp [Set.mem_Icc, Pi.le_def]
    rw [hPi, interior_pi_set Set.finite_univ]
    simp only [Set.mem_pi, Set.mem_univ, interior_Icc, Set.mem_Ioo, forall_true_left]
    intro i; fin_cases i <;> norm_num
  have hEqBasis : IsEquilibriumBasis canon1DA canon1DB canon1DE canon1DF
      canon1DGx canon1DGu canon1DGz := by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hGzUnit : IsUnit canon1DGz := by
    have h1 : canon1DGz = 1 := by ext i j; fin_cases i; fin_cases j; simp
    rw [h1]; exact isUnit_one
  have hRiccati : Matrix.riccatiStep canon1DA canon1DB canon1DQ canon1DR canon1DP = canon1DP := by
    have hHess : Matrix.lqrControlHessian canon1DB canon1DR canon1DP = !![(4 : ℝ)] := by
      ext i j; fin_cases i; fin_cases j; rw [Matrix.lqrControlHessian_def]
      simp [Matrix.mul_apply]; norm_num
    have hInv : (!![(4 : ℝ)])⁻¹ = !![(1 / 4 : ℝ)] := by
      refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.riccatiStep_def, hHess, hInv]; simp [Matrix.mul_apply]; norm_num
  have hVSet : admissibleRefSet canon1DC canon1DD canon1DGx canon1DGu canon1DY canon1Dh =
      Set.Icc (fun _ : Fin 1 ↦ (-4 : ℝ)) (fun _ : Fin 1 ↦ 4) := by
    ext v; rw [mem_admissibleRefSet_iff, mem_constraintSet_iff, eqOutput_def]
    simp only [Set.mem_Icc, Pi.le_def]
    constructor
    · intro hv; refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
      · have h2 := hv 2; simp [Matrix.mulVec, dotProduct] at h2; simp; linarith
      · have h0 := hv 0; simp [Matrix.mulVec, dotProduct] at h0; simp; linarith
    · rintro ⟨hLo, hHi⟩ i; have := hLo 0; have := hHi 0
      fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> linarith
  have hVInt : (0 : Fin 1 → ℝ) ∈ interior (admissibleRefSet canon1DC canon1DD canon1DGx canon1DGu
      canon1DY canon1Dh) := by
    have hPi : admissibleRefSet canon1DC canon1DD canon1DGx canon1DGu canon1DY canon1Dh =
        Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-4 : ℝ) 4 := by
      rw [hVSet]; ext v; simp [Set.mem_Icc, Pi.le_def]
    rw [hPi, interior_pi_set Set.finite_univ]
    simp only [Set.mem_pi, Set.mem_univ, interior_Icc, Set.mem_Ioo, forall_true_left]
    intro i; fin_cases i; norm_num
  exact ⟨⟨⟨!![(1 / 2 : ℝ)], hClosedSchur⟩, by rw [hYEq]; exact isCompact_Icc, hZeroInt⟩,
    hEqBasis, hGzUnit,
    ⟨posDef_singleton_of_pos (by norm_num), posDef_singleton_of_pos (by norm_num)⟩,
    posDef_singleton_of_pos (by norm_num),
    by rw [Matrix.isStabilizingDARE_iff, canon1D_lqrGain]
       exact ⟨(posDef_singleton_of_pos (by norm_num)).posSemidef, hRiccati, hClosedSchur⟩,
    hVInt⟩

private lemma canon1D_singleton_mulVec (c : ℝ) (x : Fin 1 → ℝ) :
    !![c] *ᵥ x = fun _ ↦ c * x 0 := by
  ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]

private lemma canon1D_out_eq (x u : Fin 1 → ℝ) :
    constrainedOutput canon1DC canon1DD x u = ![x 0, u 0] := by
  ext i; fin_cases i <;> simp [constrainedOutput_def, dotProduct]

private lemma canon1D_Y_mem_iff (y₀ y₁ : ℝ) :
    ![y₀, y₁] ∈ constraintSet canon1DY canon1Dh ↔
      (-4 ≤ y₀ ∧ y₀ ≤ 4) ∧ (-4 ≤ y₁ ∧ y₁ ≤ 4) := by
  rw [mem_constraintSet_iff]
  have h0 : (canon1DY *ᵥ ![y₀, y₁]) 0 = y₀ := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (canon1DY *ᵥ ![y₀, y₁]) 1 = y₁ := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : (canon1DY *ᵥ ![y₀, y₁]) 2 = -y₀ := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h3 : (canon1DY *ᵥ ![y₀, y₁]) 3 = -y₁ := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · intro h; refine ⟨⟨by linarith [h 2], by linarith [h 0]⟩, ⟨by linarith [h 3], by linarith [h 1]⟩⟩
  · rintro ⟨⟨hx1, hx2⟩, ⟨hu1, hu2⟩⟩ i
    fin_cases i
    · change (canon1DY *ᵥ ![y₀, y₁]) 0 ≤ canon1Dh 0; rw [h0]; exact hx2
    · change (canon1DY *ᵥ ![y₀, y₁]) 1 ≤ canon1Dh 1; rw [h1]; exact hu2
    · change (canon1DY *ᵥ ![y₀, y₁]) 2 ≤ canon1Dh 2; rw [h2]; linarith
    · change (canon1DY *ᵥ ![y₀, y₁]) 3 ≤ canon1Dh 3; rw [h3]; linarith

private lemma canon1D_acl_pow (k : ℕ) :
    (canon1DA - canon1DB * !![(1 / 2 : ℝ)]) ^ k = !![(1 / 2 : ℝ) ^ k] := by
  have hBase : canon1DA - canon1DB * !![(1 / 2 : ℝ)] = !![(1 / 2 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j; simp; norm_num
  rw [hBase]
  induction k with
  | zero => ext i j; fin_cases i; fin_cases j; simp
  | succ k ih =>
    rw [pow_succ, ih]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, pow_succ]

private lemma canon1D_quad_Q (x v : Fin 1 → ℝ) :
    ((x - eqState canon1DGx v) ⬝ᵥ (canon1DQ *ᵥ (x - eqState canon1DGx v))) = (x 0 - v 0) ^ 2 := by
  rw [eqState_def, canon1D_singleton_mulVec, canon1D_singleton_mulVec]
  simp only [dotProduct, Fin.sum_univ_one, Pi.sub_apply, one_mul]; ring

private lemma canon1D_mpcCost_eq (x v : Fin 1 → ℝ) (μ : Fin 1 → (Fin 1 → ℝ)) :
    mpcCost canon1DA canon1DB canon1DQ canon1DR canon1DP canon1DGx canon1DGu x v μ =
      2 * (x 0 - v 0) ^ 2 + (2 * μ 0 0 + (x 0 - v 0)) ^ 2 := by
  have hStep1 : mpcStateSeq canon1DA canon1DB x μ 1 = canon1DA *ᵥ x + canon1DB *ᵥ μ 0 := by
    simpa using mpcStateSeq_succ_fin canon1DA canon1DB x μ 0
  rw [mpcCost_def, hStep1, Fin.sum_univ_one, Fin.val_zero, mpcStateSeq_zero, eqState_def,
    eqControl_def, canon1D_singleton_mulVec, canon1D_singleton_mulVec, canon1D_singleton_mulVec,
    canon1D_singleton_mulVec, canon1D_singleton_mulVec, canon1D_singleton_mulVec]
  simp only [dotProduct, Fin.sum_univ_one, Pi.add_apply, Pi.sub_apply, Matrix.zero_mulVec,
    Pi.zero_apply, sub_zero, one_mul]
  ring

private lemma canon1D_isMPCFeasible_iff (x v : Fin 1 → ℝ) (μ : Fin 1 → (Fin 1 → ℝ)) :
    IsMPCFeasible canon1DA canon1DB canon1DC canon1DD canon1DGx canon1DGu
        (Matrix.lqrGain canon1DA canon1DB canon1DR canon1DP) canon1DY canon1Dh 1 x v μ ↔
      (-4 ≤ x 0 ∧ x 0 ≤ 4) ∧ (-4 ≤ μ 0 0 ∧ μ 0 0 ≤ 4) ∧
      ∀ k : ℕ,
        (-4 ≤ v 0 + (1 / 2 : ℝ) ^ k * (x 0 + μ 0 0 - v 0) ∧
          v 0 + (1 / 2 : ℝ) ^ k * (x 0 + μ 0 0 - v 0) ≤ 4) ∧
        (-4 ≤ -((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (x 0 + μ 0 0 - v 0))) ∧
          -((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (x 0 + μ 0 0 - v 0))) ≤ 4) := by
  rw [canon1D_lqrGain]
  have hStep1 : mpcStateSeq canon1DA canon1DB x μ 1 = canon1DA *ᵥ x + canon1DB *ᵥ μ 0 := by
    simpa using mpcStateSeq_succ_fin canon1DA canon1DB x μ 0
  have hStageIff : (∀ i : Fin 1, constrainedOutput canon1DC canon1DD
      (mpcStateSeq canon1DA canon1DB x μ i.val) (μ i) ∈ constraintSet canon1DY canon1Dh) ↔
      (-4 ≤ x 0 ∧ x 0 ≤ 4) ∧ (-4 ≤ μ 0 0 ∧ μ 0 0 ≤ 4) := by
    refine ⟨fun hS ↦ ?_, fun hBnd i ↦ ?_⟩
    · have h0 := hS 0; rwa [Fin.val_zero, mpcStateSeq_zero, canon1D_out_eq, canon1D_Y_mem_iff] at h0
    · fin_cases i
      change constrainedOutput canon1DC canon1DD (mpcStateSeq canon1DA canon1DB x μ 0) (μ 0) ∈
        constraintSet canon1DY canon1Dh
      rwa [mpcStateSeq_zero, canon1D_out_eq, canon1D_Y_mem_iff]
  have hTermIff : ∀ k : ℕ, constrainedOutput canon1DC canon1DD
      (lqrTraj canon1DA canon1DB canon1DGx !![(1 / 2 : ℝ)]
        (mpcStateSeq canon1DA canon1DB x μ 1) v k)
      (lqrTrackingFeedback canon1DGx canon1DGu !![(1 / 2 : ℝ)]
        (lqrTraj canon1DA canon1DB canon1DGx !![(1 / 2 : ℝ)]
          (mpcStateSeq canon1DA canon1DB x μ 1) v k) v) ∈ constraintSet canon1DY canon1Dh ↔
      (-4 ≤ v 0 + (1 / 2 : ℝ) ^ k * (x 0 + μ 0 0 - v 0) ∧
        v 0 + (1 / 2 : ℝ) ^ k * (x 0 + μ 0 0 - v 0) ≤ 4) ∧
      (-4 ≤ -((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (x 0 + μ 0 0 - v 0))) ∧
        -((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (x 0 + μ 0 0 - v 0))) ≤ 4) := by
    intro k
    rw [lqrTraj_def, lqrTrackingFeedback_def, eqState_def, eqControl_def, hStep1,
      canon1D_acl_pow, canon1D_singleton_mulVec, canon1D_singleton_mulVec,
      canon1D_singleton_mulVec, canon1D_singleton_mulVec, canon1D_singleton_mulVec,
      canon1D_out_eq, canon1D_Y_mem_iff]
    simp only [Pi.add_apply, Pi.sub_apply, Matrix.zero_mulVec, Pi.zero_apply, one_mul,
      add_sub_cancel_left, zero_sub]
  rw [isMPCFeasible_iff, mem_maxAdmissibleSet_iff, hStageIff, and_assoc]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' hTermIff

private lemma canon1D_bounds_of_feasibleParamSet {x v : Fin 1 → ℝ}
    (hx : (x, v) ∈ feasibleParamSet canon1DA canon1DB canon1DC canon1DD canon1DGx canon1DGu
      (Matrix.lqrGain canon1DA canon1DB canon1DR canon1DP) canon1DY canon1Dh 1) :
    (-4 ≤ x 0 ∧ x 0 ≤ 4) ∧ (-4 ≤ v 0 ∧ v 0 ≤ 4) := by
  obtain ⟨μ, hFeas⟩ := hx; rw [canon1D_isMPCFeasible_iff] at hFeas
  obtain ⟨hxBnd, _, hAll⟩ := hFeas
  have hLim : Tendsto (fun k : ℕ ↦ v 0 + (1 / 2 : ℝ) ^ k * (x 0 + μ 0 0 - v 0))
      atTop (𝓝 (v 0 + 0 * (x 0 + μ 0 0 - v 0))) :=
    tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _)
  rw [zero_mul, add_zero] at hLim
  exact ⟨hxBnd, ge_of_tendsto hLim (Filter.Eventually.of_forall fun k ↦ (hAll k).1.1),
    le_of_tendsto hLim (Filter.Eventually.of_forall fun k ↦ (hAll k).1.2)⟩

private lemma canon1D_isMPCFeasible_opt {x v : Fin 1 → ℝ}
    (hxBnd : -4 ≤ x 0 ∧ x 0 ≤ 4) (hvBnd : -4 ≤ v 0 ∧ v 0 ≤ 4) :
    IsMPCFeasible canon1DA canon1DB canon1DC canon1DD canon1DGx canon1DGu
      (Matrix.lqrGain canon1DA canon1DB canon1DR canon1DP) canon1DY canon1Dh 1 x v
      (fun _ _ ↦ -((x 0 - v 0) / 2)) := by
  rw [canon1D_isMPCFeasible_iff]
  refine ⟨hxBnd, ⟨by linarith, by linarith⟩, fun k ↦ ?_⟩
  have ht0 : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  have ht1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 : v 0 + (1 / 2 : ℝ) ^ k * (x 0 + -((x 0 - v 0) / 2) - v 0) =
      (1 - (1 / 2 : ℝ) ^ k / 2) * v 0 + ((1 / 2 : ℝ) ^ k / 2) * x 0 := by ring
  have h2 : -((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (x 0 + -((x 0 - v 0) / 2) - v 0))) =
      -((1 / 2 : ℝ) ^ k / 4) * (x 0 - v 0) := by ring
  rw [h1, h2]; exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

private lemma canon1D_mpcOptimalValue_eq {x v : Fin 1 → ℝ}
    (hx : (x, v) ∈ feasibleParamSet canon1DA canon1DB canon1DC canon1DD canon1DGx canon1DGu
      (Matrix.lqrGain canon1DA canon1DB canon1DR canon1DP) canon1DY canon1Dh 1) :
    mpcOptimalValue canon1DA canon1DB canon1DC canon1DD canon1DQ canon1DR canon1DP
        canon1DGx canon1DGu (Matrix.lqrGain canon1DA canon1DB canon1DR canon1DP)
        canon1DY canon1Dh 1 x v = 2 * (x 0 - v 0) ^ 2 := by
  obtain ⟨hxBnd, hvBnd⟩ := canon1D_bounds_of_feasibleParamSet hx
  have hOptFeas := canon1D_isMPCFeasible_opt hxBnd hvBnd
  have hLe := mpcOptimalValue_le_mpcCost (posDef_singleton_of_pos (c := 1) (by norm_num)).posSemidef
    (posDef_singleton_of_pos (c := 2) (by norm_num)).posSemidef
    (posDef_singleton_of_pos (c := 2) (by norm_num)).posSemidef
    canon1DGx canon1DGu (Matrix.lqrGain canon1DA canon1DB canon1DR canon1DP)
    canon1DY canon1Dh hOptFeas
  rw [canon1D_mpcCost_eq] at hLe
  have hZero : (2 * -((x 0 - v 0) / 2) + (x 0 - v 0)) ^ 2 = 0 := by ring
  rw [hZero, add_zero] at hLe
  refine le_antisymm hLe (le_csInf ⟨mpcCost canon1DA canon1DB canon1DQ canon1DR canon1DP
    canon1DGx canon1DGu x v (fun _ _ ↦ -((x 0 - v 0) / 2)), _, hOptFeas, rfl⟩ ?_)
  rintro val ⟨μ, _, rfl⟩; rw [canon1D_mpcCost_eq]
  linarith [sq_nonneg (2 * μ 0 0 + (x 0 - v 0))]

private noncomputable def canon1DMuTilde :
    (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 1 → (Fin 1 → ℝ) := by
  classical
  exact fun x v _ _ ↦
    if v 0 = 0 ∧ 1 < x 0 ∧ x 0 ≤ 4 then -((x 0 - 1) / 2) else -((x 0 - v 0) / 2)

private lemma canon1D_muTilde_feasible :
    ∀ x v, (x, v) ∈ feasibleParamSet canon1DA canon1DB canon1DC canon1DD canon1DGx canon1DGu
      (Matrix.lqrGain canon1DA canon1DB canon1DR canon1DP) canon1DY canon1Dh 1 →
      IsMPCFeasible canon1DA canon1DB canon1DC canon1DD canon1DGx canon1DGu
        (Matrix.lqrGain canon1DA canon1DB canon1DR canon1DP) canon1DY canon1Dh 1 x v
        (canon1DMuTilde x v) := by
  classical
  intro x v hx; obtain ⟨hxBnd, hvBnd⟩ := canon1D_bounds_of_feasibleParamSet hx
  by_cases hCond : v 0 = 0 ∧ 1 < x 0 ∧ x 0 ≤ 4
  · have hEq : canon1DMuTilde x v = fun _ _ ↦ -((x 0 - 1) / 2) := by
      ext i j; simp [canon1DMuTilde, hCond]
    rw [hEq, canon1D_isMPCFeasible_iff]
    refine ⟨hxBnd, ⟨by linarith [hCond.2.1, hCond.2.2], by linarith [hCond.2.1, hCond.2.2]⟩,
      fun k ↦ ?_⟩
    have ht0 : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
    have ht1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 : v 0 + (1 / 2 : ℝ) ^ k * (x 0 + -((x 0 - 1) / 2) - v 0) =
        (1 / 2 : ℝ) ^ k * ((x 0 + 1) / 2) := by rw [hCond.1]; ring
    have h2 : -((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * (x 0 + -((x 0 - 1) / 2) - v 0))) =
        -((1 / 2 : ℝ) ^ k / 2) * ((x 0 + 1) / 2) := by rw [hCond.1]; ring
    rw [h1, h2]
    exact ⟨⟨by nlinarith [hCond.2.1, hCond.2.2], by nlinarith [hCond.2.1, hCond.2.2]⟩,
      ⟨by nlinarith [hCond.2.1, hCond.2.2], by nlinarith [hCond.2.1, hCond.2.2]⟩⟩
  · have hEq : canon1DMuTilde x v = fun _ _ ↦ -((x 0 - v 0) / 2) := by
      ext i j; simp [canon1DMuTilde, hCond]
    rw [hEq]; exact canon1D_isMPCFeasible_opt hxBnd hvBnd

private lemma canon1D_muTilde_traj :
    let x₀ : Fin 1 → ℝ := fun _ ↦ 2
    let v₀ : Fin 1 → ℝ := 0
    let uTilde : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
      fun x v ↦ firstControlSelector 1 *ᵥ fun p ↦ canon1DMuTilde x v p.1 p.2
    Tendsto (closedLoopTrajectory canon1DA canon1DB uTilde x₀ v₀) atTop (𝓝 (fun _ ↦ 1)) ∧
    ¬ Tendsto (closedLoopTrajectory canon1DA canon1DB uTilde x₀ v₀) atTop
      (𝓝 (eqState canon1DGx v₀)) := by
  classical
  intro x₀ v₀ uTilde
  have hxSeq : ∀ k : ℕ,
      closedLoopTrajectory canon1DA canon1DB uTilde x₀ v₀ k = fun _ ↦ 1 + (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => ext i; simp [x₀]; norm_num
    | succ k ih =>
      rw [closedLoopTrajectory_succ, ih]
      have hHalfPos : 0 < (1 / 2 : ℝ) ^ k := by positivity
      have hHalfLe : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hCond : v₀ 0 = 0 ∧ 1 < (1 + (1 / 2 : ℝ) ^ k) ∧ (1 + (1 / 2 : ℝ) ^ k) ≤ 4 :=
        ⟨rfl, by linarith, by linarith⟩
      have hu : uTilde (fun _ ↦ 1 + (1 / 2 : ℝ) ^ k) v₀ =
          fun _ ↦ -((1 + (1 / 2 : ℝ) ^ k - 1) / 2) := by
        dsimp only [uTilde]
        rw [firstControlSelector_mulVec 1 (canon1DMuTilde (fun _ ↦ 1 + (1 / 2 : ℝ) ^ k) v₀)]
        ext i; simp only [canon1DMuTilde, ite_eq_left hCond]
      rw [hu, canon1D_singleton_mulVec, canon1D_singleton_mulVec]
      ext i; fin_cases i; simp only [Pi.add_apply, one_mul]; rw [pow_succ]; ring
  have hLim : Tendsto (closedLoopTrajectory canon1DA canon1DB uTilde x₀ v₀)
      atTop (𝓝 (fun _ ↦ 1)) := by
    have hPow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hPi : Tendsto (fun k : ℕ ↦ fun _ : Fin 1 ↦ 1 + (1 / 2 : ℝ) ^ k)
        atTop (𝓝 (fun _ : Fin 1 ↦ 1)) :=
      tendsto_pi_nhds.mpr fun _ ↦ by simpa using tendsto_const_nhds.add hPow
    exact hPi.congr fun k ↦ (hxSeq k).symm
  refine ⟨hLim, fun hEqLim ↦ ?_⟩
  have h0 := congrFun (tendsto_nhds_unique hLim hEqLim) 0
  rw [eqState_def, canon1D_singleton_mulVec] at h0; simp [v₀] at h0

private noncomputable abbrev canon1DM : Matrix (Fin 8) (Fin 1 × Fin 1) ℝ :=
  Matrix.of fun i _ ↦ ![0, -1, 0, 1, -1, 1 / 2, 1, -(1 / 2)] i

private noncomputable abbrev canon1DL : Matrix (Fin 8) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.of fun i q ↦ match q with
    | Sum.inl _ => ![-1, 0, 1, 0, -1, 1 / 2, 1, -(1 / 2)] i
    | Sum.inr _ => ![0, 0, 0, 0, 0, -(1 / 2), 0, 1 / 2] i

private noncomputable abbrev canon1Db : Fin 8 → ℝ := fun _ ↦ 4

private lemma canon1D_condensed_slack (x v : Fin 1 → ℝ) (μ : Fin 1 → (Fin 1 → ℝ)) :
    (canon1DM *ᵥ (fun p : Fin 1 × Fin 1 ↦ μ p.1 p.2) + (canon1DL *ᵥ Sum.elim x v + canon1Db)) =
      ![4 - x 0, 4 - μ 0 0, 4 + x 0, 4 + μ 0 0, 4 - (x 0 + μ 0 0),
        4 + (1 / 2) * (x 0 + μ 0 0 - v 0), 4 + (x 0 + μ 0 0),
        4 - (1 / 2) * (x 0 + μ 0 0 - v 0)] := by
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  fin_cases i <;> simp <;> ring

private lemma canon1D_condensed_iff (x : Fin 1 → ℝ) (μ : Fin 1 → (Fin 1 → ℝ)) :
    IsMPCFeasible canon1DA canon1DB canon1DC canon1DD canon1DGx canon1DGu
        (Matrix.lqrGain canon1DA canon1DB canon1DR canon1DP) canon1DY canon1Dh 1 x 0 μ ↔
      ∀ i : Fin 8, 0 ≤ (canon1DM *ᵥ (fun p : Fin 1 × Fin 1 ↦ μ p.1 p.2) +
        (canon1DL *ᵥ Sum.elim x 0 + canon1Db)) i := by
  rw [canon1D_isMPCFeasible_iff, canon1D_condensed_slack]
  constructor
  · rintro ⟨⟨hxLo, hxHi⟩, ⟨huLo, huHi⟩, hAll⟩ i
    have h0 := hAll 0; simp only [pow_zero, one_mul, Pi.zero_apply, sub_zero] at h0
    fin_cases i <;> simp <;> linarith [h0.1.1, h0.1.2, h0.2.1, h0.2.2]
  · intro hM
    have h0 := hM 0; have h1 := hM 1; have h2 := hM 2
    have h3 := hM 3; have h4 := hM 4; have h6 := hM 6
    simp at h0 h1 h2 h3 h4 h6
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun k ↦ ?_⟩
    have ht0 : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
    have ht1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [Pi.zero_apply, zero_add, sub_zero]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- **1D canonical-carrier counterexample to unguarded strict suboptimality**: On the
controllable 1D tracking system
$x_{k+1} = x_k + u_k$, $y_k = (x_k, u_k) \in [-4, 4]^2$, $Q = 1$, $R = 2$, $P = 2$, $N = 1$
satisfying Assumptions 1–3 and `Matrix.IsStabilizingDARE`, with
$v_0 = 0 \in \mathrm{Int}\,\mathcal{V}$ and $(x_0, v_0) = (2, 0) \in \Gamma_1$, the feasible
feedback policy
$\tilde{\mu}(x, v) = -\frac{1}{2}(x - 1)$ for $v = 0, 1 < x \le 4$ (and $-\frac{1}{2}(x - v)$
otherwise) satisfies the unguarded strict inequality
$J_1(x, v, \tilde{\mu}(x, v)) < V_1(x, v) + \lVert x - \bar{x}_v \rVert_Q^2$ for all
$(x, v) \in \Gamma_1$ with $x \ne \bar{x}_v$, yet the closed-loop iterates from $x_0 = 2$
converge to $1 \ne 0 = \bar{x}_{v_0}$. -/
theorem suboptimalMPC_strict_ineq_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let B : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let C : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let D : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let E : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let F : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Gx : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let Gu : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Gz : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let Y : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; -1, 0; 0, -1]
    let h : Fin 4 → ℝ := fun _ ↦ 4
    let Q : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let R : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let P : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let K := Matrix.lqrGain A B R P
    let x₀ : Fin 1 → ℝ := fun _ ↦ 2
    let v₀ : Fin 1 → ℝ := 0
    IsAssumption1 A B Y h ∧ IsEquilibriumBasis A B E F Gx Gu Gz ∧ IsAssumption2 Gz ∧
    IsAssumption3 Q R ∧ P.PosDef ∧ Matrix.IsStabilizingDARE A B Q R P ∧
    v₀ ∈ interior (admissibleRefSet C D Gx Gu Y h) ∧
    (x₀, v₀) ∈ feasibleParamSet A B C D Gx Gu K Y h 1 ∧
    ∃ μTilde : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 1 → (Fin 1 → ℝ),
      (∀ x v, (x, v) ∈ feasibleParamSet A B C D Gx Gu K Y h 1 →
        IsMPCFeasible A B C D Gx Gu K Y h 1 x v (μTilde x v)) ∧
      (∀ x v, (x, v) ∈ feasibleParamSet A B C D Gx Gu K Y h 1 → x ≠ eqState Gx v →
        mpcCost A B Q R P Gx Gu x v (μTilde x v) <
          mpcOptimalValue A B C D Q R P Gx Gu K Y h 1 x v +
            ((x - eqState Gx v) ⬝ᵥ (Q *ᵥ (x - eqState Gx v)))) ∧
      Tendsto (closedLoopTrajectory A B
          (fun x v ↦ firstControlSelector 1 *ᵥ fun p ↦ μTilde x v p.1 p.2) x₀ v₀)
        atTop (𝓝 (fun _ ↦ 1)) ∧
      ¬ Tendsto (closedLoopTrajectory A B
          (fun x v ↦ firstControlSelector 1 *ᵥ fun p ↦ μTilde x v p.1 p.2) x₀ v₀)
        atTop (𝓝 (eqState Gx v₀)) := by
  classical
  intro A B C D E F Gx Gu Gz Y h Q R P K x₀ v₀
  obtain ⟨hA1, hEq, hA2, hA3, hP, hDARE, hVInt⟩ := canon1D_assumptions
  have hx₀ : (x₀, v₀) ∈ feasibleParamSet A B C D Gx Gu K Y h 1 :=
    ⟨_, canon1D_isMPCFeasible_opt (x := x₀) (v := v₀) (by norm_num [x₀]) (by norm_num [v₀])⟩
  refine ⟨hA1, hEq, hA2, hA3, hP, hDARE, hVInt, hx₀, canon1DMuTilde,
    canon1D_muTilde_feasible, ?_, canon1D_muTilde_traj⟩
  intro x v hx hNe
  rw [canon1D_mpcOptimalValue_eq hx, canon1D_mpcCost_eq, canon1D_quad_Q]
  have hxNe : x 0 ≠ v 0 := fun h0 ↦ hNe (by
    ext i; fin_cases i; rw [eqState_def, canon1D_singleton_mulVec]; simp [h0])
  by_cases hCond : v 0 = 0 ∧ 1 < x 0 ∧ x 0 ≤ 4
  · have hMu : canon1DMuTilde x v 0 0 = -((x 0 - 1) / 2) := by simp [canon1DMuTilde, hCond]
    rw [hMu, hCond.1]
    have hSq : 1 < x 0 ^ 2 := by nlinarith [hCond.2.1]
    have hId : 2 * (x 0 - 0) ^ 2 + (2 * -((x 0 - 1) / 2) + (x 0 - 0)) ^ 2 = 2 * x 0 ^ 2 + 1 := by
      ring
    linarith
  · have hMu : canon1DMuTilde x v 0 0 = -((x 0 - v 0) / 2) := by simp [canon1DMuTilde, hCond]
    rw [hMu]
    have hZero : (2 * -((x 0 - v 0) / 2) + (x 0 - v 0)) ^ 2 = 0 := by ring
    have hSqPos : 0 < (x 0 - v 0) ^ 2 := sq_pos_iff.mpr (sub_ne_zero.mpr hxNe)
    linarith

/-- **1D canonical-carrier counterexample to unguarded Corollary 1**:
On the same 1D system with condensed representation `(M, L, b)` of dimension $m = 8$, the
truncation tolerance $\eta_f(x) = \frac{1 + x^2}{16}$ satisfies $\eta_f(x) > 0$,
$8 \eta_f(x) < \lVert x - \bar{x}_{v_0} \rVert_Q^2$, and
$J_1(x, v_0, \tilde{\mu}(x, v_0)) \le V_1(x, v_0) + 8 \eta_f(x)$ for all $1 < x \le 4$,
yet the closed-loop trajectory from $x_0 = 2$ converges to $1 \ne 0 = \bar{x}_{v_0}$,
demonstrating why the uniform positive margin `cor_eta_f_select_margin` is required for
closed-loop stability. -/
theorem cor_eta_f_select_strict_ineq_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let B : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let C : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let D : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]
    let E : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let F : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Gx : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let Gu : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Gz : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let Y : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; -1, 0; 0, -1]
    let h : Fin 4 → ℝ := fun _ ↦ 4
    let Q : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let R : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let P : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let K := Matrix.lqrGain A B R P
    let x₀ : Fin 1 → ℝ := fun _ ↦ 2
    let v₀ : Fin 1 → ℝ := 0
    let ηf : (Fin 1 → ℝ) → ℝ := fun x ↦ (1 + (x 0) ^ 2) / 16
    IsAssumption1 A B Y h ∧ IsEquilibriumBasis A B E F Gx Gu Gz ∧ IsAssumption2 Gz ∧
    IsAssumption3 Q R ∧ P.PosDef ∧ Matrix.IsStabilizingDARE A B Q R P ∧
    v₀ ∈ interior (admissibleRefSet C D Gx Gu Y h) ∧
    (x₀, v₀) ∈ feasibleParamSet A B C D Gx Gu K Y h 1 ∧
    ∃ (M : Matrix (Fin 8) (Fin 1 × Fin 1) ℝ) (L : Matrix (Fin 8) (Fin 1 ⊕ Fin 1) ℝ)
      (b : Fin 8 → ℝ),
      (∀ x μ, IsMPCFeasible A B C D Gx Gu K Y h 1 x v₀ μ ↔
        ∀ i : Fin 8, 0 ≤ (M *ᵥ (fun p : Fin 1 × Fin 1 ↦ μ p.1 p.2) +
          (L *ᵥ Sum.elim x v₀ + b)) i) ∧
      ∃ μTilde : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 1 → (Fin 1 → ℝ),
        (∀ x v, (x, v) ∈ feasibleParamSet A B C D Gx Gu K Y h 1 →
          IsMPCFeasible A B C D Gx Gu K Y h 1 x v (μTilde x v)) ∧
        (∀ x : Fin 1 → ℝ, 1 < x 0 → x 0 ≤ 4 →
          0 < ηf x ∧
          (Fintype.card (Fin 8) : ℝ) * ηf x <
            ((x - eqState Gx v₀) ⬝ᵥ (Q *ᵥ (x - eqState Gx v₀))) ∧
          mpcCost A B Q R P Gx Gu x v₀ (μTilde x v₀) ≤
            mpcOptimalValue A B C D Q R P Gx Gu K Y h 1 x v₀ +
              (Fintype.card (Fin 8) : ℝ) * ηf x) ∧
        Tendsto (closedLoopTrajectory A B
            (fun x v ↦ firstControlSelector 1 *ᵥ fun p ↦ μTilde x v p.1 p.2) x₀ v₀)
          atTop (𝓝 (fun _ ↦ 1)) ∧
        ¬ Tendsto (closedLoopTrajectory A B
            (fun x v ↦ firstControlSelector 1 *ᵥ fun p ↦ μTilde x v p.1 p.2) x₀ v₀)
          atTop (𝓝 (eqState Gx v₀)) := by
  classical
  intro A B C D E F Gx Gu Gz Y h Q R P K x₀ v₀ ηf
  obtain ⟨hA1, hEq, hA2, hA3, hP, hDARE, hVInt⟩ := canon1D_assumptions
  have hx₀ : (x₀, v₀) ∈ feasibleParamSet A B C D Gx Gu K Y h 1 :=
    ⟨_, canon1D_isMPCFeasible_opt (x := x₀) (v := v₀) (by norm_num [x₀]) (by norm_num [v₀])⟩
  refine ⟨hA1, hEq, hA2, hA3, hP, hDARE, hVInt, hx₀, canon1DM, canon1DL, canon1Db,
    canon1D_condensed_iff, canon1DMuTilde, canon1D_muTilde_feasible, ?_, canon1D_muTilde_traj⟩
  intro x hxGt hxLe
  have hxMem : (x, v₀) ∈ feasibleParamSet A B C D Gx Gu K Y h 1 :=
    ⟨_, canon1D_isMPCFeasible_opt (x := x) (v := v₀) ⟨by linarith, hxLe⟩ (by norm_num [v₀])⟩
  rw [canon1D_mpcOptimalValue_eq hxMem, canon1D_mpcCost_eq, canon1D_quad_Q]
  have hCondTrue : v₀ 0 = 0 ∧ 1 < x 0 ∧ x 0 ≤ 4 := ⟨rfl, hxGt, hxLe⟩
  have hMu : canon1DMuTilde x v₀ 0 0 = -((x 0 - 1) / 2) := by simp [canon1DMuTilde, hCondTrue]
  rw [hMu]
  have hSq : 1 < x 0 ^ 2 := by nlinarith
  have hCard : (Fintype.card (Fin 8) : ℝ) = 8 := by norm_num
  have hId : 2 * (x 0 - v₀ 0) ^ 2 + (2 * -((x 0 - 1) / 2) + (x 0 - v₀ 0)) ^ 2 =
      2 * x 0 ^ 2 + 1 := by simp only [v₀, Pi.zero_apply]; ring
  simp only [ηf, hCard, v₀, Pi.zero_apply, sub_zero] at hId ⊢
  refine ⟨by positivity, by linarith, ?_⟩
  linarith

end SuboptimalStability

/-! ### 2. Truncation Tolerance Selection and Warm-Start -/

section ToleranceAndWarmStart

variable {ιx ιu ιy ιz ιv ιc ιm : Type*}

/-- **Assumption 5**: At every timestep $k$, the LDIPM truncation
tolerance $\eta_{f,k} > 0$ satisfies $m \eta_{f,k} < \lVert x_k - \bar{x}_v \rVert_Q^2$. -/
def IsAssumption5 [Fintype ιx] [Fintype ιv]
    (Q : Matrix ιx ιx ℝ) (Gx : Matrix ιx ιv ℝ)
    (m : ℕ) (xSeq : ℕ → (ιx → ℝ)) (v : ιv → ℝ) (ηfSeq : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 0 < ηfSeq k ∧
    (m : ℝ) * ηfSeq k < (xSeq k - eqState Gx v) ⬝ᵥ (Q *ᵥ (xSeq k - eqState Gx v))

private lemma condensedQP_assumptions [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [Fintype ιv] [Fintype ιm]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (N : ℕ)
    (x : ιx → ℝ) (v : ιv → ℝ) (M : Matrix ιm (Fin N × ιu) ℝ) (b' : ιm → ℝ)
    (hSlater : ∃ μ₀ : Fin N → (ιu → ℝ),
      ∀ i : ιm, 0 < (M *ᵥ (fun p : Fin N × ιu ↦ μ₀ p.1 p.2) + b') i) :
    let H := condensedHessian A B Q R P N
    let c' := condensedCrossMatrix A B Q R P Gx Gu N *ᵥ Sum.elim x v
    H.PosSemidef ∧
    (∃ z₀ : Fin N × ιu → ℝ, ∀ i : ιm, 0 < (M *ᵥ z₀ + b') i) ∧
    (∀ β : ℝ, Bornology.IsBounded
      { z : Fin N × ιu → ℝ | (1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)) + c' ⬝ᵥ z ≤ β ∧
        ∀ i : ιm, 0 ≤ (M *ᵥ z + b') i }) ∧
    (Mᵀ * M + H).PosDef := by
  intro H c'
  have hHPos : H.PosDef := posDef_condensedHessian A B hQ hR hP N
  have hNormalPos : (Mᵀ * M + H).PosDef := by
    rw [add_comm]
    refine hHPos.add_posSemidef ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self M
  obtain ⟨μ₀, hμ₀⟩ := hSlater
  refine ⟨hHPos.posSemidef, ⟨fun p ↦ μ₀ p.1 p.2, hμ₀⟩, ?_, hNormalPos⟩
  intro β
  obtain ⟨cH, hcHPos, hHlb⟩ := exists_pos_lower_bound_of_posDef hHPos
  set C_c : ℝ := ∑ p : Fin N × ιu, |c' p|
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin N × ιu → ℝ)]
  refine ⟨max 1 (2 * (C_c + |β| + 1) / cH), fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hGt
  push Not at hGt
  have hNormGtOne : 1 < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hGt
  have hNormGtDiv : 2 * (C_c + |β| + 1) / cH < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hGt
  have hLinLt : C_c + |β| + 1 < (cH / 2) * ‖z‖ := by
    have h1 := (div_lt_iff₀ hcHPos).mp hNormGtDiv
    linarith
  have hDot : |c' ⬝ᵥ z| ≤ C_c * ‖z‖ := by
    calc |c' ⬝ᵥ z|
        ≤ ∑ p, |c' p * z p| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p, |c' p| * |z p| := Finset.sum_congr rfl fun p _ ↦ abs_mul _ _
      _ ≤ ∑ p, |c' p| * ‖z‖ := Finset.sum_le_sum fun p _ ↦
            mul_le_mul_of_nonneg_left (norm_le_pi_norm z p) (abs_nonneg _)
      _ = C_c * ‖z‖ := (Finset.sum_mul _ _ _).symm
  have hNegDot : -(C_c * ‖z‖) ≤ c' ⬝ᵥ z := (abs_le.mp hDot).1
  have hQuadLb := hHlb z
  have hBeta : (1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)) + c' ⬝ᵥ z ≤ β := hz.1
  have hUpper : (cH / 2) * ‖z‖ ^ 2 ≤ |β| + C_c * ‖z‖ := by
    have := le_abs_self β
    linarith
  have hProd : (C_c + |β| + 1) * ‖z‖ < (cH / 2) * ‖z‖ ^ 2 := by
    have hM := mul_lt_mul_of_pos_right hLinLt (by linarith : 0 < ‖z‖)
    nlinarith
  have hB1 : |β| ≤ (|β| + 1) * ‖z‖ := by nlinarith [abs_nonneg β]
  linarith

private lemma longstepGuardedStopIter_mpc_bound [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [DecidableEq ιu] [Fintype ιy] [Fintype ιv] [Fintype ιm] [DecidableEq ιm]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ)
    (N : ℕ) (x : ιx → ℝ) (v : ιv → ℝ)
    (M : Matrix ιm (Fin N × ιu) ℝ) (L : Matrix ιm (ιx ⊕ ιv) ℝ) (b : ιm → ℝ)
    (hCondFeas : ∀ μ : Fin N → (ιu → ℝ),
      IsMPCFeasible A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N x v μ ↔
        ∀ i : ιm, 0 ≤ (M *ᵥ (fun p : Fin N × ιu ↦ μ p.1 p.2) + (L *ᵥ Sum.elim x v + b)) i)
    {γ₀ : ιm → ℝ} {η₀ ηf : ℝ} (hη₀ : 0 < η₀) (hηf : 0 < ηf)
    (hSlater : ∃ μ₀ : Fin N → (ιu → ℝ),
      ∀ i : ιm, 0 < (M *ᵥ (fun p : Fin N × ιu ↦ μ₀ p.1 p.2) + (L *ᵥ Sum.elim x v + b)) i)
    {μStar : Fin N → (ιu → ℝ)}
    (hOpt : IsMPCOptimal A B C D Q R P Gx Gu (Matrix.lqrGain A B R P) Y h N x v μStar) :
    let st := Optimization.InteriorPoint.longstepGuardedIter (condensedHessian A B Q R P N)
      (condensedCrossMatrix A B Q R P Gx Gu N *ᵥ Sum.elim x v) M (L *ᵥ Sum.elim x v + b)
      ηf γ₀ η₀ (Optimization.InteriorPoint.longstepGuardedStopIter
        (condensedHessian A B Q R P N)
        (condensedCrossMatrix A B Q R P Gx Gu N *ᵥ Sum.elim x v)
        M (L *ᵥ Sum.elim x v + b) ηf γ₀ η₀)
    let μOut : Fin N → (ιu → ℝ) := fun i a ↦
      Optimization.InteriorPoint.logDomainNewtonPrimal (condensedHessian A B Q R P N)
        (condensedCrossMatrix A B Q R P Gx Gu N *ᵥ Sum.elim x v)
        M (L *ᵥ Sum.elim x v + b) st.2 st.1 (i, a)
    0 < st.2 ∧ st.2 ≤ ηf ∧
      IsMPCFeasible A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N x v μOut ∧
      mpcCost A B Q R P Gx Gu x v μOut ≤
        mpcOptimalValue A B C D Q R P Gx Gu (Matrix.lqrGain A B R P) Y h N x v +
          (Fintype.card ιm : ℝ) * ηf := by
  intro st μOut
  set H := condensedHessian A B Q R P N
  set c := condensedCrossMatrix A B Q R P Gx Gu N *ᵥ Sum.elim x v
  set b' := L *ᵥ Sum.elim x v + b
  set z := Optimization.InteriorPoint.logDomainNewtonPrimal H c M b' st.2 st.1
  obtain ⟨hHSd, hStrict, hSub, hHA⟩ :=
    condensedQP_assumptions A B hQ hR hP Gx Gu N x v M b' hSlater
  obtain ⟨hPos, hLe, _, hFeasM, hSubAll⟩ :=
    Optimization.InteriorPoint.longstepGuardedStopIter_spec
      hHSd hStrict hSub hHA hη₀ hηf γ₀
  have hStarFeas : ∀ i : ιm, 0 ≤ (M *ᵥ (fun p : Fin N × ιu ↦ μStar p.1 p.2) + b') i :=
    (hCondFeas μStar).mp hOpt.1
  have hSubQP := hSubAll (fun p ↦ μStar p.1 p.2) hStarFeas
  dsimp only [st, z, H, c, b'] at hPos hLe hFeasM hSubQP
  have hUOutEq : (fun p : Fin N × ιu ↦ μOut p.1 p.2) = z := by ext ⟨i, a⟩; rfl
  have hFeasOut : IsMPCFeasible A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N x v μOut :=
    (hCondFeas μOut).mpr (by simpa only [hUOutEq] using hFeasM)
  refine ⟨hPos, hLe, hFeasOut, ?_⟩
  have hQuadOut := mpcCost_eq_condensed_quad A B hQ hR hP Gx Gu N x v μOut
  have hQuadStar := mpcCost_eq_condensed_quad A B hQ hR hP Gx Gu N x v μStar
  dsimp only at hQuadOut hQuadStar
  have hEtaLe : (Fintype.card ιm : ℝ) * st.2 ≤ (Fintype.card ιm : ℝ) * ηf :=
    mul_le_mul_of_nonneg_left hLe (Nat.cast_nonneg _)
  rw [hUOutEq, dotProduct_comm z c] at hQuadOut
  rw [dotProduct_comm (fun p : Fin N × ιu ↦ μStar p.1 p.2) c] at hQuadStar
  have hStarCost := hOpt.2
  linarith

/-- **Corollary 1**: When the guarded Algorithm 1
(`Optimization.InteriorPoint.longstepGuardedIter`) is applied to a strictly feasible condensed QP
(`hSlater`) representing $\mathcal{P}_N(x, v)$ with positive initial/truncation tolerances
$\eta_0, \eta_f > 0$ satisfying $m \eta_f < \lVert x - \bar{x}_v \rVert_Q^2$, it terminates in
finitely many steps $K$ with $0 < \eta_K \le \eta_f$
and a feasible control sequence $\mu_{\mathrm{out}}$ satisfying
$J_N(x, v, \mu_{\mathrm{out}}) < V_N(x, v) + \lVert x - \bar{x}_v \rVert_Q^2$. -/
theorem cor_eta_f_select [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιy] [Fintype ιv] [Fintype ιm] [DecidableEq ιm]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ)
    (N : ℕ) (x : ιx → ℝ) (v : ιv → ℝ)
    (M : Matrix ιm (Fin N × ιu) ℝ) (L : Matrix ιm (ιx ⊕ ιv) ℝ) (b : ιm → ℝ)
    (hCondFeas : ∀ μ : Fin N → (ιu → ℝ),
      IsMPCFeasible A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N x v μ ↔
        ∀ i : ιm, 0 ≤ (M *ᵥ (fun p : Fin N × ιu ↦ μ p.1 p.2) + (L *ᵥ Sum.elim x v + b)) i)
    {γ₀ : ιm → ℝ} {η₀ ηf : ℝ} (hη₀ : 0 < η₀) (hηf : 0 < ηf)
    (hSlater : ∃ μ₀ : Fin N → (ιu → ℝ),
      ∀ i : ιm, 0 < (M *ᵥ (fun p : Fin N × ιu ↦ μ₀ p.1 p.2) + (L *ᵥ Sum.elim x v + b)) i)
    (hTol : (Fintype.card ιm : ℝ) * ηf < (x - eqState Gx v) ⬝ᵥ (Q *ᵥ (x - eqState Gx v)))
    {μStar : Fin N → (ιu → ℝ)}
    (hOpt : IsMPCOptimal A B C D Q R P Gx Gu (Matrix.lqrGain A B R P) Y h N x v μStar) :
    ∃ K : ℕ,
      let H := condensedHessian A B Q R P N
      let c := condensedCrossMatrix A B Q R P Gx Gu N *ᵥ Sum.elim x v
      let b' := L *ᵥ Sum.elim x v + b
      let state := Optimization.InteriorPoint.longstepGuardedIter H c M b' ηf γ₀ η₀ K
      let z := Optimization.InteriorPoint.logDomainNewtonPrimal H c M b' state.2 state.1
      let μOut : Fin N → (ιu → ℝ) := fun i a ↦ z (i, a)
      0 < state.2 ∧ state.2 ≤ ηf ∧
        IsMPCFeasible A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N x v μOut ∧
        mpcCost A B Q R P Gx Gu x v μOut <
          mpcOptimalValue A B C D Q R P Gx Gu (Matrix.lqrGain A B R P) Y h N x v +
            ((x - eqState Gx v) ⬝ᵥ (Q *ᵥ (x - eqState Gx v))) := by
  refine ⟨Optimization.InteriorPoint.longstepGuardedStopIter
    (condensedHessian A B Q R P N)
    (condensedCrossMatrix A B Q R P Gx Gu N *ᵥ Sum.elim x v)
    M (L *ᵥ Sum.elim x v + b) ηf γ₀ η₀, ?_⟩
  obtain ⟨hPos, hLe, hFeas, hCost⟩ :=
    longstepGuardedStopIter_mpc_bound A B C D hQ hR hP Gx Gu Y h N x v M L b
      hCondFeas hη₀ hηf hSlater hOpt
  exact ⟨hPos, hLe, hFeas, by linarith⟩

/-- **Positive-margin Corollary 1**: When the truncation tolerance satisfies $\eta_f > 0$ and
$m \eta_f \le (1 - \alpha) \lVert x - \bar{x}_v \rVert_Q^2$ ($\alpha > 0$) under strict primal
feasibility (`hSlater`), the guarded Algorithm 1 terminates in finitely many steps $K$ and
satisfies the uniform decrease margin required by `stabilityUnderSuboptimalMPC`. -/
theorem cor_eta_f_select_margin [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιy] [Fintype ιv] [Fintype ιm] [DecidableEq ιm]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (C : Matrix ιy ιx ℝ) (D : Matrix ιy ιu ℝ)
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ)
    (Y : Matrix ιc ιy ℝ) (h : ιc → ℝ)
    (N : ℕ) (x : ιx → ℝ) (v : ιv → ℝ)
    (M : Matrix ιm (Fin N × ιu) ℝ) (L : Matrix ιm (ιx ⊕ ιv) ℝ) (b : ιm → ℝ)
    (hCondFeas : ∀ μ : Fin N → (ιu → ℝ),
      IsMPCFeasible A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N x v μ ↔
        ∀ i : ιm, 0 ≤ (M *ᵥ (fun p : Fin N × ιu ↦ μ p.1 p.2) + (L *ᵥ Sum.elim x v + b)) i)
    {γ₀ : ιm → ℝ} {η₀ ηf α : ℝ} (hη₀ : 0 < η₀) (hηf : 0 < ηf)
    (hSlater : ∃ μ₀ : Fin N → (ιu → ℝ),
      ∀ i : ιm, 0 < (M *ᵥ (fun p : Fin N × ιu ↦ μ₀ p.1 p.2) + (L *ᵥ Sum.elim x v + b)) i)
    (hTolMargin : (Fintype.card ιm : ℝ) * ηf ≤
      (1 - α) * ((x - eqState Gx v) ⬝ᵥ (Q *ᵥ (x - eqState Gx v))))
    {μStar : Fin N → (ιu → ℝ)}
    (hOpt : IsMPCOptimal A B C D Q R P Gx Gu (Matrix.lqrGain A B R P) Y h N x v μStar) :
    ∃ K : ℕ,
      let H := condensedHessian A B Q R P N
      let c := condensedCrossMatrix A B Q R P Gx Gu N *ᵥ Sum.elim x v
      let b' := L *ᵥ Sum.elim x v + b
      let state := Optimization.InteriorPoint.longstepGuardedIter H c M b' ηf γ₀ η₀ K
      let z := Optimization.InteriorPoint.logDomainNewtonPrimal H c M b' state.2 state.1
      let μOut : Fin N → (ιu → ℝ) := fun i a ↦ z (i, a)
      0 < state.2 ∧ state.2 ≤ ηf ∧
        IsMPCFeasible A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N x v μOut ∧
        mpcCost A B Q R P Gx Gu x v μOut ≤
          mpcOptimalValue A B C D Q R P Gx Gu (Matrix.lqrGain A B R P) Y h N x v +
            (1 - α) * ((x - eqState Gx v) ⬝ᵥ (Q *ᵥ (x - eqState Gx v))) := by
  refine ⟨Optimization.InteriorPoint.longstepGuardedStopIter
    (condensedHessian A B Q R P N)
    (condensedCrossMatrix A B Q R P Gx Gu N *ᵥ Sum.elim x v)
    M (L *ᵥ Sum.elim x v + b) ηf γ₀ η₀, ?_⟩
  obtain ⟨hPos, hLe, hFeas, hCost⟩ :=
    longstepGuardedStopIter_mpc_bound A B C D hQ hR hP Gx Gu Y h N x v M L b
      hCondFeas hη₀ hηf hSlater hOpt
  exact ⟨hPos, hLe, hFeas, by linarith⟩

/-- Closed-loop LDIPM feedback policy: returns the steady-state equilibrium control sequence
$(\bar{u}_v, \dots, \bar{u}_v)$ at $x = \bar{x}_v$, and the primal output
`logDomainNewtonPrimal` of guarded Algorithm 1 at the stopping time `longstepGuardedStopIter`
away from the equilibrium. -/
noncomputable def longstepMPCFeedback [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [DecidableEq ιu] [Fintype ιv] [Fintype ιm] [DecidableEq ιm]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Q : Matrix ιx ιx ℝ) (R : Matrix ιu ιu ℝ) (P : Matrix ιx ιx ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (N : ℕ)
    (M : Matrix ιm (Fin N × ιu) ℝ) (L : Matrix ιm (ιx ⊕ ιv) ℝ) (b : ιm → ℝ)
    (γ₀ : (ιx → ℝ) → (ιm → ℝ)) (η₀ ηf : (ιx → ℝ) → ℝ)
    (x : ιx → ℝ) (v : ιv → ℝ) : Fin N → (ιu → ℝ) := by
  classical
  exact if x = eqState Gx v then
    fun _ ↦ eqControl Gu v
  else
    let H := condensedHessian A B Q R P N
    let c := condensedCrossMatrix A B Q R P Gx Gu N *ᵥ Sum.elim x v
    let b' := L *ᵥ Sum.elim x v + b
    let K := Optimization.InteriorPoint.longstepGuardedStopIter H c M b' (ηf x) (γ₀ x) (η₀ x)
    let state :=
      Optimization.InteriorPoint.longstepGuardedIter H c M b' (ηf x) (γ₀ x) (η₀ x) K
    let z :=
      Optimization.InteriorPoint.logDomainNewtonPrimal H c M b' state.2 state.1
    fun i a ↦ z (i, a)

/-- Definitional formula for `longstepMPCFeedback`. -/
theorem longstepMPCFeedback_def [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [DecidableEq ιu] [Fintype ιv] [Fintype ιm] [DecidableEq ιm]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Q : Matrix ιx ιx ℝ) (R : Matrix ιu ιu ℝ) (P : Matrix ιx ιx ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (N : ℕ)
    (M : Matrix ιm (Fin N × ιu) ℝ) (L : Matrix ιm (ιx ⊕ ιv) ℝ) (b : ιm → ℝ)
    (γ₀ : (ιx → ℝ) → (ιm → ℝ)) (η₀ ηf : (ιx → ℝ) → ℝ)
    (x : ιx → ℝ) (v : ιv → ℝ) :
    longstepMPCFeedback A B Q R P Gx Gu N M L b γ₀ η₀ ηf x v =
      (by classical
        exact if x = eqState Gx v then
          fun _ ↦ eqControl Gu v
        else
          let H := condensedHessian A B Q R P N
          let c := condensedCrossMatrix A B Q R P Gx Gu N *ᵥ Sum.elim x v
          let b' := L *ᵥ Sum.elim x v + b
          let K :=
            Optimization.InteriorPoint.longstepGuardedStopIter H c M b' (ηf x) (γ₀ x) (η₀ x)
          let state :=
            Optimization.InteriorPoint.longstepGuardedIter H c M b' (ηf x) (γ₀ x) (η₀ x) K
          let z :=
            Optimization.InteriorPoint.logDomainNewtonPrimal H c M b' state.2 state.1
          fun i a ↦ z (i, a)) := rfl

/-- **Closed-loop stability of positive-margin LDIPM-MPC**: Composes
`longstepGuardedStopIter_spec` with `stabilityUnderSuboptimalMPC` for any reference
$v \in \mathrm{Int}\,\mathcal{V}$ and strictly feasible condensed representation $(M, L, b)$ of
$\mathcal{P}_N(\cdot, v)$ to establish full closed-loop recursive feasibility
$(x_k, v) \in \Gamma_N$, pointwise output constraint satisfaction $y_k \in \mathcal{Y}$,
convergence $\lim_{k \to \infty} x_k = \bar{x}_v$,
and Lyapunov + asymptotic stability of $\bar{x}_v$. -/
theorem closedLoop_stability_of_longstep_margin [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [DecidableEq ιu] [Fintype ιy] [Fintype ιv] [DecidableEq ιv]
    [Finite ιc] [Fintype ιm] [DecidableEq ιm]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {E : Matrix ιv ιx ℝ} {F : Matrix ιv ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιv ιv ℝ}
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ}
    (hAss1 : IsAssumption1 A B Y h)
    (hEq : IsEquilibriumBasis A B E F Gx Gu Gz)
    (hAss2 : IsAssumption2 Gz)
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hAss3 : IsAssumption3 Q R) (hP : P.PosDef)
    (hdare : Matrix.IsStabilizingDARE A B Q R P)
    {N : ℕ} [NeZero N]
    {v : ιv → ℝ} (hv : v ∈ interior (admissibleRefSet C D Gx Gu Y h))
    (M : Matrix ιm (Fin N × ιu) ℝ) (L : Matrix ιm (ιx ⊕ ιv) ℝ) (b : ιm → ℝ)
    (hCondFeas : ∀ (x : ιx → ℝ) (μ : Fin N → (ιu → ℝ)),
      IsMPCFeasible A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N x v μ ↔
        ∀ i : ιm, 0 ≤ (M *ᵥ (fun p : Fin N × ιu ↦ μ p.1 p.2) + (L *ᵥ Sum.elim x v + b)) i)
    {α : ℝ} (hαPos : 0 < α)
    (γ₀ : (ιx → ℝ) → (ιm → ℝ)) (η₀ ηf : (ιx → ℝ) → ℝ)
    (hη₀ : ∀ x : ιx → ℝ, x ≠ eqState Gx v →
      (x, v) ∈ feasibleParamSet A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N → 0 < η₀ x)
    (hηf : ∀ x : ιx → ℝ, x ≠ eqState Gx v →
      (x, v) ∈ feasibleParamSet A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N → 0 < ηf x)
    (hSlater : ∀ x : ιx → ℝ, x ≠ eqState Gx v →
      (x, v) ∈ feasibleParamSet A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N →
      ∃ μ₀ : Fin N → (ιu → ℝ),
        ∀ i : ιm, 0 < (M *ᵥ (fun p : Fin N × ιu ↦ μ₀ p.1 p.2) + (L *ᵥ Sum.elim x v + b)) i)
    (hTolMargin : ∀ x : ιx → ℝ, x ≠ eqState Gx v →
      (x, v) ∈ feasibleParamSet A B C D Gx Gu (Matrix.lqrGain A B R P) Y h N →
      (Fintype.card ιm : ℝ) * ηf x ≤
        (1 - α) * ((x - eqState Gx v) ⬝ᵥ (Q *ᵥ (x - eqState Gx v)))) :
    let K := Matrix.lqrGain A B R P
    let uOut : (ιx → ℝ) → (ιv → ℝ) → (ιu → ℝ) := fun x w ↦
      firstControlSelector N *ᵥ
        (fun p : Fin N × ιu ↦ longstepMPCFeedback A B Q R P Gx Gu N M L b γ₀ η₀ ηf x w p.1 p.2)
    (∀ x₀ : ιx → ℝ, (x₀, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N →
      (∀ k : ℕ, (closedLoopTrajectory A B uOut x₀ v k, v) ∈
        feasibleParamSet A B C D Gx Gu K Y h N) ∧
      (∀ k : ℕ, constrainedOutput C D (closedLoopTrajectory A B uOut x₀ v k)
        (uOut (closedLoopTrajectory A B uOut x₀ v k) v) ∈ constraintSet Y h) ∧
      Tendsto (closedLoopTrajectory A B uOut x₀ v) atTop (𝓝 (eqState Gx v))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ : ιx → ℝ, ‖x₀ - eqState Gx v‖ < δ →
      (x₀, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N ∧
      (∀ k : ℕ, ‖closedLoopTrajectory A B uOut x₀ v k - eqState Gx v‖ < ε) ∧
      Tendsto (closedLoopTrajectory A B uOut x₀ v) atTop (𝓝 (eqState Gx v))) := by
  classical
  intro K uOut
  set μOut := longstepMPCFeedback A B Q R P Gx Gu N M L b γ₀ η₀ ηf
  have hSeqEq : ∀ k ≤ N,
      mpcStateSeq A B (eqState Gx v) (fun _ : Fin N ↦ eqControl Gu v) k = eqState Gx v := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hkLt : k < N := Nat.lt_of_succ_le hk
      have hStep := mpcStateSeq_succ_fin A B (eqState Gx v)
        (fun _ : Fin N ↦ eqControl Gu v) ⟨k, hkLt⟩
      rw [hStep, ih (Nat.le_of_succ_le hk)]
      exact (eqState_fixed (C := C) (D := D) hEq v).1
  have hEqFeas : IsMPCFeasible A B C D Gx Gu K Y h N (eqState Gx v) v (fun _ ↦ eqControl Gu v) := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [hSeqEq i.val (Nat.le_of_lt i.isLt), (eqState_fixed (C := C) (D := D) hEq v).2.2]
      exact mem_admissibleRefSet_iff.mp (interior_subset hv)
    · rw [hSeqEq N le_rfl]
      exact eqState_mem_maxAdmissibleSet_of_mem_admissibleRefSet K (interior_subset hv)
  have hEqCost : mpcCost A B Q R P Gx Gu (eqState Gx v) v (fun _ : Fin N ↦ eqControl Gu v) = 0 := by
    rw [mpcCost_def (N :=
      N), hSeqEq N le_rfl, sub_self, Matrix.mulVec_zero, dotProduct_zero, zero_add]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [hSeqEq i.val (Nat.le_of_lt i.isLt)]; simp
  have hFeasAtV : ∀ x, (x, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N →
      IsMPCFeasible A B C D Gx Gu K Y h N x v (μOut x v) := by
    intro x hx
    by_cases hEqX : x = eqState Gx v
    · subst hEqX; simpa [μOut, longstepMPCFeedback_def] using hEqFeas
    · obtain ⟨μStar, hOpt⟩ := exists_isMPCOptimal_of_mem_feasibleParamSet
        hAss3.1.posSemidef hAss3.2 hP.posSemidef hx
      obtain ⟨_, _, hFeas, _⟩ := longstepGuardedStopIter_mpc_bound A B C D
        hAss3.1.posSemidef hAss3.2 hP.posSemidef Gx Gu Y h N x v M L b (hCondFeas x)
        (hη₀ x hEqX hx) (hηf x hEqX hx) (hSlater x hEqX hx) hOpt
      simpa [μOut, longstepMPCFeedback_def, hEqX] using hFeas
  have hMarginAtV : ∀ x, (x, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N →
      mpcCost A B Q R P Gx Gu x v (μOut x v) ≤
        mpcOptimalValue A B C D Q R P Gx Gu K Y h N x v +
          (1 - α) * ((x - eqState Gx v) ⬝ᵥ (Q *ᵥ (x - eqState Gx v))) := by
    intro x hx
    by_cases hEqX : x = eqState Gx v
    · subst hEqX
      have hV0 := mpcOptimalValue_nonneg hAss3.1.posSemidef hAss3.2.posSemidef hP.posSemidef
        Gx Gu K Y h hx
      simpa [μOut, longstepMPCFeedback_def, hEqCost] using hV0
    · obtain ⟨μStar, hOpt⟩ := exists_isMPCOptimal_of_mem_feasibleParamSet
        hAss3.1.posSemidef hAss3.2 hP.posSemidef hx
      obtain ⟨_, _, _, hCost⟩ := longstepGuardedStopIter_mpc_bound A B C D
        hAss3.1.posSemidef hAss3.2 hP.posSemidef Gx Gu Y h N x v M L b (hCondFeas x)
        (hη₀ x hEqX hx) (hηf x hEqX hx) (hSlater x hEqX hx) hOpt
      have hMargin := hTolMargin x hEqX hx
      have hEqFb : μOut x v = fun i a ↦ (Optimization.InteriorPoint.logDomainNewtonPrimal
          (condensedHessian A B Q R P N)
          (condensedCrossMatrix A B Q R P Gx Gu N *ᵥ Sum.elim x v)
          M (L *ᵥ Sum.elim x v + b)
          (Optimization.InteriorPoint.longstepGuardedIter (condensedHessian A B Q R P N)
            (condensedCrossMatrix A B Q R P Gx Gu N *ᵥ Sum.elim x v)
            M (L *ᵥ Sum.elim x v + b) (ηf x) (γ₀ x) (η₀ x)
            (Optimization.InteriorPoint.longstepGuardedStopIter (condensedHessian A B Q R P N)
              (condensedCrossMatrix A B Q R P Gx Gu N *ᵥ Sum.elim x v)
              M (L *ᵥ Sum.elim x v + b) (ηf x) (γ₀ x) (η₀ x))).2
          (Optimization.InteriorPoint.longstepGuardedIter (condensedHessian A B Q R P N)
            (condensedCrossMatrix A B Q R P Gx Gu N *ᵥ Sum.elim x v)
            M (L *ᵥ Sum.elim x v + b) (ηf x) (γ₀ x) (η₀ x)
            (Optimization.InteriorPoint.longstepGuardedStopIter (condensedHessian A B Q R P N)
              (condensedCrossMatrix A B Q R P Gx Gu N *ᵥ Sum.elim x v)
              M (L *ᵥ Sum.elim x v + b) (ηf x) (γ₀ x) (η₀ x))).1) (i, a) := by
        simp [μOut, longstepMPCFeedback_def, hEqX]
      rw [hEqFb]
      linarith
  by_cases hαLe : α ≤ 1
  · let μFull : (ιx → ℝ) → (ιv → ℝ) → Fin N → (ιu → ℝ) := fun x w ↦
      if w = v then μOut x v
      else if hx : (x, w) ∈ feasibleParamSet A B C D Gx Gu K Y h N then
        Classical.choose (exists_isMPCOptimal_of_mem_feasibleParamSet
          hAss3.1.posSemidef hAss3.2 hP.posSemidef hx)
      else 0
    have hFullFeas : ∀ x w, (x, w) ∈ feasibleParamSet A B C D Gx Gu K Y h N →
        IsMPCFeasible A B C D Gx Gu K Y h N x w (μFull x w) := by
      intro x w hx
      by_cases hw : w = v
      · subst hw; simpa [μFull] using hFeasAtV x hx
      · have hOpt := Classical.choose_spec (exists_isMPCOptimal_of_mem_feasibleParamSet
          hAss3.1.posSemidef hAss3.2 hP.posSemidef hx)
        simpa [μFull, hw, hx] using hOpt.1
    have hFullMargin : ∀ x w, (x, w) ∈ feasibleParamSet A B C D Gx Gu K Y h N →
        mpcCost A B Q R P Gx Gu x w (μFull x w) ≤
          mpcOptimalValue A B C D Q R P Gx Gu K Y h N x w +
            (1 - α) * ((x - eqState Gx w) ⬝ᵥ (Q *ᵥ (x - eqState Gx w))) := by
      intro x w hx
      by_cases hw : w = v
      · subst hw; simpa [μFull] using hMarginAtV x hx
      · have hOpt := Classical.choose_spec (exists_isMPCOptimal_of_mem_feasibleParamSet
          hAss3.1.posSemidef hAss3.2 hP.posSemidef hx)
        have hQNonneg : 0 ≤ (x - eqState Gx w) ⬝ᵥ (Q *ᵥ (x - eqState Gx w)) := by
          simpa only [star_trivial] using hAss3.1.posSemidef.dotProduct_mulVec_nonneg _
        have hBonus : 0 ≤ (1 - α) * ((x - eqState Gx w) ⬝ᵥ (Q *ᵥ (x - eqState Gx w))) :=
          mul_nonneg (sub_nonneg.mpr hαLe) hQNonneg
        have hCost : mpcCost A B Q R P Gx Gu x w (μFull x w) =
            mpcOptimalValue A B C D Q R P Gx Gu K Y h N x w := by
          simpa [μFull, hw, hx] using hOpt.2
        linarith
    have hStab := stabilityUnderSuboptimalMPC hAss1 hEq hAss2 hAss3 hP hdare hαPos
      hFullFeas hFullMargin
    have hTrajEq : ∀ x₀ k, closedLoopTrajectory A B
        (fun x w ↦ firstControlSelector N *ᵥ (fun p : Fin N × ιu ↦ μFull x w p.1 p.2))
        x₀ v k = closedLoopTrajectory A B uOut x₀ v k := by
      intro x₀ k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [closedLoopTrajectory_succ, ih]
        have huEq : (firstControlSelector N *ᵥ (fun p : Fin N × ιu ↦
            μFull (closedLoopTrajectory A B uOut x₀ v k) v p.1 p.2)) =
            uOut (closedLoopTrajectory A B uOut x₀ v k) v := by
          congr 1; ext p; simp [μFull, μOut]
        rw [huEq]
    refine ⟨fun x₀ hx₀ ↦ ?_, fun ε hε ↦ ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hStab.1 x₀ v hx₀
      refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_⟩
      · simpa only [hTrajEq] using h1 k
      · have huEq : uOut (closedLoopTrajectory A B uOut x₀ v k) v =
            firstControlSelector N *ᵥ (fun p : Fin N × ιu ↦
              μFull (closedLoopTrajectory A B uOut x₀ v k) v p.1 p.2) := by
          dsimp only [uOut]
          congr 1; ext p; simp [μFull, μOut]
        rw [huEq]
        have h2k := h2 k
        rw [← hTrajEq x₀ k]
        exact h2k
      · exact h3.congr (fun k ↦ hTrajEq x₀ k)
    · obtain ⟨δ, hδ, hBall⟩ := hStab.2 v hv ε hε
      refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_⟩
      obtain ⟨hG, hB, hC⟩ := hBall x₀ hx₀
      exact ⟨hG, fun k ↦ by simpa only [hTrajEq] using hB k, hC.congr fun k ↦ hTrajEq x₀ k⟩
  · have hAllEq : ∀ x, (x, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N → x = eqState Gx v := by
      intro x hx
      by_contra hNe
      have hVLe := mpcOptimalValue_le_mpcCost hAss3.1.posSemidef hAss3.2.posSemidef
        hP.posSemidef Gx Gu K Y h (hFeasAtV x hx)
      have hM := hMarginAtV x hx
      have hQPos : 0 < (x - eqState Gx v) ⬝ᵥ (Q *ᵥ (x - eqState Gx v)) := by
        simpa only [star_trivial] using hAss3.1.dotProduct_mulVec_pos (sub_ne_zero.mpr hNe)
      nlinarith
    have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hEqTraj : ∀ k : ℕ, closedLoopTrajectory A B uOut (eqState Gx v) v k = eqState Gx v := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [closedLoopTrajectory_succ, ih]
        have huEq : uOut (eqState Gx v) v = eqControl Gu v := by
          have hFb : μOut (eqState Gx v) v = fun _ ↦ eqControl Gu v := by
            simp [μOut, longstepMPCFeedback_def]
          dsimp only [uOut]; rw [show (fun p : Fin N × ιu ↦
            longstepMPCFeedback A B Q R P Gx Gu N M L b γ₀ η₀ ηf
              (eqState Gx v) v p.1 p.2) = fun p : Fin N × ιu ↦ eqControl Gu v p.2 from by
            ext p; exact congrFun (congrFun hFb p.1) p.2]
          exact firstControlSelector_mulVec N (fun _ ↦ eqControl Gu v)
        rw [huEq]; exact (eqState_fixed (C := C) (D := D) hEq v).1
    have hEqOutMem : constrainedOutput C D (eqState Gx v) (uOut (eqState Gx v) v) ∈
        constraintSet Y h := by
      have hFb : μOut (eqState Gx v) v = fun _ ↦ eqControl Gu v := by
        simp [μOut, longstepMPCFeedback_def]
      have hUOut : uOut (eqState Gx v) v = eqControl Gu v := by
        have h1 : uOut (eqState Gx v) v = μOut (eqState Gx v) v ⟨0, hN⟩ := by
          simpa [uOut] using firstControlSelector_mulVec N (μOut (eqState Gx v) v)
        rw [h1, hFb]
      rw [hUOut]
      simpa using hEqFeas.1 ⟨0, hN⟩
    refine ⟨fun x₀ hx₀ ↦ ?_, fun ε hε ↦ ?_⟩
    · have hx0Eq := hAllEq x₀ hx₀; subst hx0Eq
      refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_⟩
      · rw [hEqTraj]; exact hx₀
      · rw [hEqTraj]; exact hEqOutMem
      · have hFun : closedLoopTrajectory A B uOut (eqState Gx v) v = fun _ ↦ eqState Gx v :=
            funext hEqTraj
        rw [hFun]; exact tendsto_const_nhds
    · obtain ⟨δ₀, hδ₀, hBall⟩ := Metric.isOpen_iff.mp isOpen_interior (eqState Gx v)
        (eqState_mem_interior_maxAdmissibleSetSlice hdare.2.2 hAss1.2.2 hv)
      refine ⟨δ₀, hδ₀, fun x₀ hx₀ ↦ ?_⟩
      have hx₀Slice : x₀ ∈ maxAdmissibleSetSlice A B C D Gx Gu K Y h v :=
        interior_subset (hBall (by simpa [Metric.mem_ball, dist_eq_norm] using hx₀))
      have hx₀OInf : (x₀, v) ∈ maxAdmissibleSet A B C D Gx Gu K Y h := hx₀Slice
      have hx₀Gamma : (x₀, v) ∈ feasibleParamSet A B C D Gx Gu K Y h N :=
        ⟨_, (mpcOptimalValue_le_quad_P_of_mem_maxAdmissibleSet hEq hAss3.1.posSemidef hAss3.2
          hP.posSemidef hdare.2.1 N hx₀OInf).1⟩
      have hx0Eq := hAllEq x₀ hx₀Gamma; subst hx0Eq
      refine ⟨hx₀Gamma, fun k ↦ ?_, ?_⟩
      · rw [hEqTraj, sub_self, norm_zero]; exact hε
      · have hFun : closedLoopTrajectory A B uOut (eqState Gx v) v = fun _ ↦ eqState Gx v :=
            funext hEqTraj
        rw [hFun]; exact tendsto_const_nhds

/-- **Primal warm-start candidate** at timestep $k$:
$\bar{\mu}_k = (\mu_{1,k-1}, \dots, \mu_{N-1,k-1}, \bar{u}_v - K(\xi_{N,k-1} - \bar{x}_v))$. -/
def primalWarmStart [Fintype ιx] [Fintype ιu] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (K : Matrix ιu ιx ℝ)
    (xPrev : ιx → ℝ) (v : ιv → ℝ) (N : ℕ) (μPrev : Fin N → (ιu → ℝ)) :
    Fin N → (ιu → ℝ) :=
  shiftedControlSeq A B Gx Gu K xPrev v N μPrev

/-- Feasibility of the primal warm-start $\bar{\mu}_k$ for $\mathcal{P}_N(x_k, v)$
whenever $x_k = A x_{k-1} + B \mu_{0,k-1}$ and $\mu_{k-1}$ is feasible for
$\mathcal{P}_N(x_{k-1}, v)$. -/
theorem isMPCFeasible_primalWarmStart [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {E : Matrix ιz ιx ℝ} {F : Matrix ιz ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιz ιv ℝ}
    (hEq : IsEquilibriumBasis A B E F Gx Gu Gz) (K : Matrix ιu ιx ℝ)
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} {N : ℕ} (hN : 1 ≤ N)
    {xPrev : ιx → ℝ} {v : ιv → ℝ} {μPrev : Fin N → (ιu → ℝ)}
    (hFeas : IsMPCFeasible A B C D Gx Gu K Y h N xPrev v μPrev) :
    IsMPCFeasible A B C D Gx Gu K Y h N (A *ᵥ xPrev + B *ᵥ μPrev ⟨0, hN⟩) v
      (primalWarmStart A B Gx Gu K xPrev v N μPrev) :=
  isMPCFeasible_shiftedControlSeq hEq K hN hFeas

/-- Nonnegativity of the condensed QP slack $\bar{s}_k = M \bar{\mu}_k + L \theta_k + b \ge 0$
(`main.tex`, line 433) for the primal warm-start $\bar{\mu}_k$ at $\theta_k = (x_k, v)$ whenever
$\mu_{k-1}$ is feasible for $\mathcal{P}_N(x_{k-1}, v)$ and $x_k = A x_{k-1} + B \mu_{0,k-1}$. -/
theorem nonneg_condensedSlack_primalWarmStart [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [Fintype ιy] [Fintype ιv]
    {A : Matrix ιx ιx ℝ} {B : Matrix ιx ιu ℝ}
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {E : Matrix ιz ιx ℝ} {F : Matrix ιz ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ} {Gz : Matrix ιz ιv ℝ}
    (hEq : IsEquilibriumBasis A B E F Gx Gu Gz) (K : Matrix ιu ιx ℝ)
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ} {N : ℕ} (hN : 1 ≤ N)
    {xPrev : ιx → ℝ} {v : ιv → ℝ} {μPrev : Fin N → (ιu → ℝ)}
    (hFeas : IsMPCFeasible A B C D Gx Gu K Y h N xPrev v μPrev)
    (M : Matrix ιm (Fin N × ιu) ℝ) (L : Matrix ιm (ιx ⊕ ιv) ℝ) (b : ιm → ℝ)
    (hCondFeas : ∀ (x : ιx → ℝ) (μ : Fin N → (ιu → ℝ)),
      IsMPCFeasible A B C D Gx Gu K Y h N x v μ ↔
        ∀ i : ιm, 0 ≤ (M *ᵥ (fun p : Fin N × ιu ↦ μ p.1 p.2) + (L *ᵥ Sum.elim x v + b)) i)
    (i : ιm) :
    let x := A *ᵥ xPrev + B *ᵥ μPrev ⟨0, hN⟩
    (M *ᵥ (fun p : Fin N × ιu ↦ primalWarmStart A B Gx Gu K xPrev v N μPrev p.1 p.2) +
      (L *ᵥ Sum.elim x v + b)) i ≥ 0 :=
  (hCondFeas _ (primalWarmStart A B Gx Gu K xPrev v N μPrev)).mp
    (isMPCFeasible_primalWarmStart hEq K hN hFeas) i

/-- **Log-domain warm-start initialization**:
$$\bar{\gamma}_{k, i} = -\log\!\left(\max\!\left\{ \frac{\bar{s}_{k, i}}{\sqrt{\eta_{k-1}}},
  \epsilon_s \right\}\right), \qquad \epsilon_s > 0.$$ -/
noncomputable def logDomainWarmStart (sBar : ιm → ℝ) (ηPrev εs : ℝ) : ιm → ℝ :=
  fun i ↦ -Real.log (max (sBar i / Real.sqrt ηPrev) εs)

/-- Entrywise positivity of the exponential map $\exp(-\bar{\gamma}_{k, i}) =
\max(\bar{s}_{k, i} / \sqrt{\eta_{k-1}}, \epsilon_s) \ge \epsilon_s > 0$ for $\epsilon_s > 0$. -/
theorem exp_neg_logDomainWarmStart {sBar : ιm → ℝ} {ηPrev εs : ℝ} (hεs : 0 < εs) (i : ιm) :
    Real.exp (-logDomainWarmStart sBar ηPrev εs i) = max (sBar i / Real.sqrt ηPrev) εs ∧
      εs ≤ Real.exp (-logDomainWarmStart sBar ηPrev εs i) := by
  have hMaxPos : 0 < max (sBar i / Real.sqrt ηPrev) εs := lt_of_lt_of_le hεs (le_max_right _ _)
  rw [logDomainWarmStart, neg_neg, Real.exp_log hMaxPos]
  exact ⟨rfl, le_max_right _ _⟩

end ToleranceAndWarmStart

end Papers.arxiv_2205_05648
