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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2202_02351.DualAdaptiveMPC
public import Papers.arxiv_2202_02351.TubeApproximations
public import Papers.arxiv_2202_02351.SimulationModels

/-!
# Closed-Loop Benchmark Instantiations and Section IV Errata Witnesses

This module formalizes under standard Lean axioms the end-to-end closed-loop benchmark
instantiations and vertex-free multiplier precomputations of Section V, together with
standing-assumption-compliant counterexamples on `twoStateSystem` for the remaining literal
typographical discrepancies in Section IV of Parsi, Iannelli, and Smith (`arXiv:2202.02351v1`):

1. **Two-state closed-loop benchmark (Section V.A, `main.tex` lines 1057–1112)**: concrete
   true-parameter realization $\theta^* = [-0.06, 0.07]^\top$, five-setpoint piecewise-constant
   reference trajectory over $T = 100$, initial dual adaptive MPC feasibility for $N = 8$ across
   the full invariant origin neighborhood $\|x_0\|_\infty \le 3$ and arbitrary lookahead horizon
   $N_\theta$ (including $N_\theta \in \{2, 5, 8\}$), both universal and existential closed-loop
   recursive feasibility and explicit coordinatewise state-input box bounds ($\|x_k\|_\infty \le 3$,
   $\|u_k\|_\infty \le 2$), and specialization to the $N = 8, N_\theta = 8, T = 100$ trajectory
   realization.
2. **Precomputed vertex multipliers and tube-inclusion approximations (Sections IV.C and V,
   `main.tex` lines 967–1051 and 1159–1162)**: explicit entrywise-nonnegative vertex multipliers
   `twoStatePrecomputedMultiplier` on `twoStateSystem` with uniform vertex bound
   $\bar{\lambda}_k \le \lambda_c \mathbf{1}$ ($\lambda_c = 24 / 25$), concrete inhabitation of
   `SatisfiesApproxTubeStep` and `SatisfiesApproxTerminalLP` (Proposition 4), and existence of
   precomputed vertex multipliers `sixState_exists_precomputedVertexMultiplier` on `sixStateSystem`
   for arbitrary offline tube polytopes and prestabilizing gains.
3. **Section IV source-errata counterexamples on `twoStateSystem`**: concrete witnesses separating
   repaired dual adaptive MPC constraints from the literal printed forms of `Opt1` (line 861),
   `Opt9` (line 876), `Opt12` (line 879), `Opt13` (line 884), `eq:LambdaN_approx`
   (lines 1004–1012), and `eq:Lambda_hat_approx2` (line 1032).

## Main declarations

- **Section V.A closed-loop benchmark**: `twoStateRealizationThetaStar`,
  `twoStateRealizationThetaStar_mem_paramSet`, `twoStatePiecewiseRef`,
  `twoStatePiecewiseRef_card_setpoints`, `twoState_initial_dualMPCFeasible_N8`,
  `twoState_closedLoop_benchmark`, `twoState_closedLoop_realization_N8_T100`,
  `twoState_closedLoop_forall_trajectory`.
- **Sections IV.C & V precomputed multipliers**: `twoStatePrecomputedMultiplier`,
  `twoStatePrecomputedMultiplier_nonneg`,
  `twoStatePrecomputedMultiplier_isPrecomputedVertexMultiplier`,
  `maxVertexBound_twoStatePrecomputedMultiplier_le`,
  `twoState_satisfiesPrecomputedMultiplierOpt`,
  `twoState_satisfiesApproxTerminalLP_origin`, `twoState_satisfiesApproxTubeStep_origin`,
  `sixState_exists_precomputedVertexMultiplier`.
- **Section IV errata witnesses on `twoStateSystem`**:
  `twoState_erratum_literalOpt1Constraint`, `twoState_erratum_literalOpt9Constraint`,
  `twoStateStepRef9`, `twoState_erratum_literalOpt12_and_Opt13`,
  `twoState_erratum_literalApproxTerminalLP`, `SatisfiesLiteralApproxPredictedStep`,
  `twoState_erratum_literalApproxPredictedStep`.

## Source correspondence

- Section V.A (`Sec:2StateEx`, Fig. 6 / `fig:traj`, `main.tex` lines 1057–1112) and Section IV.B
  (Theorem `Th:RecFeas`, lines 919–956): `twoStateRealizationThetaStar` through
  `twoState_closedLoop_forall_trajectory`.
- Section IV.C (`Sec:TubeIncl_apx`, Proposition `Prop:Lambda_apx`, `eq:Lambdaj_apx`–`eq:Lambda_Opt`,
  `main.tex` lines 959–1052) and Section V.B (`Sec:6StateEx`, lines 1159–1162):
  `twoStatePrecomputedMultiplier` through `sixState_exists_precomputedVertexMultiplier`.
- Section IV.A (`Opt1` line 861, `Opt9` line 876, `Opt12` line 879, `Opt13` line 884) and
  Section IV.C (`eq:LambdaN_approx` lines 1003–1011, `eq:Lambda_hat_approx2` line 1032):
  `twoState_erratum_literalOpt1Constraint` through `twoState_erratum_literalApproxPredictedStep`.

## Formalization Notes

- `twoState_erratum_literalOpt1Constraint` (`Opt1`, `main.tex` line 861 of `arXiv:2202.02351v1`):
  omitting $-G K \bar{x}_{l|k,k}$ both rejects genuinely feasible nonzero-setpoint tracking
  solutions ($r_t \equiv [3, 0]^\top$) and admits constraint-violating control inputs
  ($u_0 = [12 / 5, 0]^\top \notin [-2, 2]^2$).
- `twoState_erratum_literalOpt9Constraint` (`Opt9`, `main.tex` line 876 of `arXiv:2202.02351v1`):
  writing $(F + G K)\tilde{x}_{N|k}$ instead of $F \tilde{x}_{N|k}$ both rejects genuinely
  robustly invariant terminal sets ($\tilde{x}_{N|k} = [-2, -2]^\top$,
  $\tilde{u}_{N|k} = [25 / 26, -17 / 26]^\top$, $\tilde{\alpha}_{N|k} = 1 / 2$) and admits
  constraint-violating terminal centers ($\tilde{x}_{N|k} = [2, 0]^\top$,
  $\tilde{u}_{N|k} = [11 / 5, 0]^\top$).
- `twoState_erratum_literalOpt12_and_Opt13` (`Opt12` and `Opt13`, `main.tex` lines 879 and 884 of
  `arXiv:2202.02351v1`): under the step reference $r_t = 0$ ($t < 9$), $r_t = [10, 0]^\top$
  ($t \ge 9$), both literal formulations are feasible at $k = 0$ yet become globally infeasible at
  $k = 1$ while repaired `IsDualMPCFeasible` remains recursively feasible.
- `twoState_erratum_literalApproxTerminalLP` (`eq:LambdaN_approx`, `main.tex` lines 1003–1011 of
  `arXiv:2202.02351v1`): writing $\alpha_{N|k}$ in place of $\tilde{\alpha}_{N|k}$ makes the literal
  approximation infeasible at $\alpha_{N|k} = 0 \le \tilde{\alpha}_{N|k} = 3$ for every multiplier
  choice, whereas repaired `SatisfiesApproxTerminalLP` is feasible at the origin with
  $\tilde{\alpha}_{N|k} = 3$.
- `twoState_erratum_literalApproxPredictedStep` (`eq:Lambda_hat_approx2`, `main.tex` line 1032 of
  `arXiv:2202.02351v1`): replacing $\hat{e}_{l|k}$ with a horizon-end vector $\hat{e}_{N|k}$ allows
  zero multipliers to satisfy the literal condition at stage $l = 0$ while failing both the vertex
  multiplier equality and semantic predicted-tube inclusion on `twoStateSystem`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2202_02351

/-! ### 1. Local coordinate helpers on `twoStateSystem` and `twoStatePolytope` -/

section TwoStateLocalHelpers

private lemma twoStateSystem_C_eq_one : twoStateSystem.C = 1 :=
  congrArg UncertainLinearSystem.C twoStateSystem_def

private lemma twoStateSystem_H_θ_eq_box2Normal : twoStateSystem.H_θ = box2Normal :=
  congrArg UncertainLinearSystem.H_θ twoStateSystem_def

private lemma twoStateSystem_h_θ_eq : twoStateSystem.h_θ = ![1, 1, 1, 1] :=
  congrArg UncertainLinearSystem.h_θ twoStateSystem_def

private lemma twoStatePolytope_H_x_eq_box2Normal : twoStatePolytope.H_x = box2Normal :=
  congrArg TubePolytope.H_x twoStatePolytope_def

private lemma box2Normal_mulVec_apply (v : Fin 2 → ℝ) (r : Fin 4) :
    (box2Normal *ᵥ v) r = (![v 0, -v 0, v 1, -v 1] : Fin 4 → ℝ) r := by
  fin_cases r <;>
    simp [box2Normal_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mem_twoStatePolytope_halfspaceSet_iff {x : Fin 2 → ℝ} :
    x ∈ twoStatePolytope.halfspaceSet ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
  rw [twoStatePolytope.mem_halfspaceSet_iff, twoStatePolytope_H_x_eq_box2Normal]
  constructor
  · intro h
    have h0 : x 0 ≤ 1 := by simpa [box2Normal_mulVec_apply] using h 0
    have h1 : -x 0 ≤ 1 := by simpa [box2Normal_mulVec_apply] using h 1
    have h2 : x 1 ≤ 1 := by simpa [box2Normal_mulVec_apply] using h 2
    have h3 : -x 1 ≤ 1 := by simpa [box2Normal_mulVec_apply] using h 3
    exact ⟨abs_le.mpr ⟨by linarith, h0⟩, abs_le.mpr ⟨by linarith, h2⟩⟩
  · rintro ⟨hx0, hx1⟩ r
    rcases abs_le.mp hx0 with ⟨h0l, h0u⟩
    rcases abs_le.mp hx1 with ⟨h1l, h1u⟩
    rw [box2Normal_mulVec_apply]
    fin_cases r <;> simp <;> linarith

private lemma mem_twoStatePolytope_homotheticSet_zero_three_iff {x : Fin 2 → ℝ} :
    x ∈ twoStatePolytope.homotheticSet 0 3 ↔ |x 0| ≤ 3 ∧ |x 1| ≤ 3 := by
  rw [twoStatePolytope.mem_homotheticSet_iff_halfspace twoStatePolytope_isValidPolytope
    (by norm_num), sub_zero, twoStatePolytope_H_x_eq_box2Normal]
  constructor
  · intro h
    have h0 : x 0 ≤ 3 := by simpa [box2Normal_mulVec_apply] using h 0
    have h1 : -x 0 ≤ 3 := by simpa [box2Normal_mulVec_apply] using h 1
    have h2 : x 1 ≤ 3 := by simpa [box2Normal_mulVec_apply] using h 2
    have h3 : -x 1 ≤ 3 := by simpa [box2Normal_mulVec_apply] using h 3
    exact ⟨abs_le.mpr ⟨by linarith, h0⟩, abs_le.mpr ⟨by linarith, h2⟩⟩
  · rintro ⟨hx0, hx1⟩ r
    rcases abs_le.mp hx0 with ⟨h0l, h0u⟩
    rcases abs_le.mp hx1 with ⟨h1l, h1u⟩
    rw [box2Normal_mulVec_apply]
    fin_cases r <;> simp <;> linarith

private lemma twoState_F_mulVec_apply (x : Fin 2 → ℝ) (i : Fin 8) :
    (twoStateSystem.F *ᵥ x) i =
      (![(1 / 3) * x 0, -(1 / 3) * x 0, (1 / 3) * x 1, -(1 / 3) * x 1, 0, 0, 0, 0] :
        Fin 8 → ℝ) i := by
  have hF : twoStateSystem.F = blockBoxConstraintF 2 2 (1 / 3) :=
    congrArg UncertainLinearSystem.F twoStateSystem_def
  rw [hF, blockBoxConstraintF_def]
  fin_cases i <;>
    simp [hyperboxMat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma twoState_G_mulVec_apply (u : Fin 2 → ℝ) (i : Fin 8) :
    (twoStateSystem.G *ᵥ u) i =
      (![0, 0, 0, 0, (1 / 2) * u 0, -(1 / 2) * u 0, (1 / 2) * u 1, -(1 / 2) * u 1] :
        Fin 8 → ℝ) i := by
  have hG : twoStateSystem.G = blockBoxConstraintG 2 2 (1 / 2) :=
    congrArg UncertainLinearSystem.G twoStateSystem_def
  rw [hG, blockBoxConstraintG_def]
  fin_cases i <;>
    simp [hyperboxMat_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma twoStateGain_mulVec_apply (x : Fin 2 → ℝ) (c : Fin 2) :
    (twoStateGain *ᵥ x) c = -(3 / 5 : ℝ) * x c := by
  rw [twoStateGain_def, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl

private lemma twoState_F_add_GK_mulVec_apply (x : Fin 2 → ℝ) (i : Fin 8) :
    ((twoStateSystem.F + twoStateSystem.G * twoStateGain) *ᵥ x) i =
      (![(1 / 3) * x 0, -(1 / 3) * x 0, (1 / 3) * x 1, -(1 / 3) * x 1,
        -(3 / 10) * x 0, (3 / 10) * x 0, -(3 / 10) * x 1, (3 / 10) * x 1] :
        Fin 8 → ℝ) i := by
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply, twoState_F_mulVec_apply,
    twoState_G_mulVec_apply]
  fin_cases i <;> simp [twoStateGain_mulVec_apply] <;> ring

private lemma twoState_stateMat_mulVec_entry (θ x : Fin 2 → ℝ) :
    (twoStateSystem.stateMat θ *ᵥ x) 0 = (17 / 20 + (1 / 10) * θ 0) * x 0 + (1 / 2) * x 1 ∧
    (twoStateSystem.stateMat θ *ᵥ x) 1 = (1 / 5) * x 0 + (7 / 10 + (1 / 5) * θ 0) * x 1 := by
  refine ⟨?_, ?_⟩ <;>
    simp [-mul_eq_mul_right_iff, UncertainLinearSystem.stateMat_apply, Fin.sum_univ_two,
      twoStateSystem_def, Matrix.mulVec, dotProduct] <;> ring

private lemma twoState_inputMat_mulVec_entry (θ u : Fin 2 → ℝ) :
    (twoStateSystem.inputMat θ *ᵥ u) 0 = u 0 + (2 / 5 + (1 / 5) * θ 1) * u 1 ∧
    (twoStateSystem.inputMat θ *ᵥ u) 1 = (1 / 5) * u 0 + (3 / 5 + (7 / 20) * θ 1) * u 1 := by
  refine ⟨?_, ?_⟩ <;>
    simp [-mul_eq_mul_right_iff, UncertainLinearSystem.inputMat_apply, Fin.sum_univ_two,
      twoStateSystem_def, Matrix.mulVec, dotProduct] <;> ring

end TwoStateLocalHelpers

/-! ### 2. End-to-end closed-loop benchmark instantiations (Section V.A) -/

section TwoStateClosedLoopBenchmark

/-- Representative true parameter vector $\theta^* = [-0.06, 0.07]^\top$ for the two-state
benchmark system. -/
noncomputable def twoStateRealizationThetaStar : Fin 2 → ℝ := ![-(3 / 50), 7 / 100]

lemma twoStateRealizationThetaStar_def :
    twoStateRealizationThetaStar = ![-(3 / 50), 7 / 100] := rfl

/-- The representative true parameter `twoStateRealizationThetaStar` lies inside
`twoStateSystem.paramSet`. -/
theorem twoStateRealizationThetaStar_mem_paramSet :
    twoStateRealizationThetaStar ∈ twoStateSystem.paramSet := by
  rw [mem_twoStateSystem_paramSet_iff, twoStateRealizationThetaStar_def]
  simp; norm_num

/-- Five-setpoint piecewise-constant output reference trajectory over a `100`-step horizon,
switching every `20` steps across `0`, `[1, 1]ᵀ`, `[-1, 1]ᵀ`, `[-1, -1]ᵀ`, and `[1/2, -1/2]ᵀ`. -/
noncomputable def twoStatePiecewiseRef (t : ℕ) : Fin 2 → ℝ :=
  if t < 20 then 0
  else if t < 40 then ![1, 1]
  else if t < 60 then ![-1, 1]
  else if t < 80 then ![-1, -1]
  else ![1 / 2, -(1 / 2)]

lemma twoStatePiecewiseRef_def (t : ℕ) :
    twoStatePiecewiseRef t =
      if t < 20 then 0
      else if t < 40 then ![1, 1]
      else if t < 60 then ![-1, 1]
      else if t < 80 then ![-1, -1]
      else ![1 / 2, -(1 / 2)] := rfl

@[simp, grind =] lemma twoStatePiecewiseRef_apply (t : ℕ) :
    twoStatePiecewiseRef t =
      if t < 20 then 0
      else if t < 40 then ![1, 1]
      else if t < 60 then ![-1, 1]
      else if t < 80 then ![-1, -1]
      else ![1 / 2, -(1 / 2)] := rfl

/-- The five reference plateaus of `twoStatePiecewiseRef` at steps `0, 20, 40, 60, 80` are pairwise
distinct, yielding a set of cardinality `5`. -/
theorem twoStatePiecewiseRef_card_setpoints :
    ({twoStatePiecewiseRef 0, twoStatePiecewiseRef 20, twoStatePiecewiseRef 40,
      twoStatePiecewiseRef 60, twoStatePiecewiseRef 80} : Set (Fin 2 → ℝ)).ncard = 5 := by
  have hne01 : twoStatePiecewiseRef 0 ≠ twoStatePiecewiseRef 20 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0
  have hne02 : twoStatePiecewiseRef 0 ≠ twoStatePiecewiseRef 40 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0
  have hne03 : twoStatePiecewiseRef 0 ≠ twoStatePiecewiseRef 60 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0
  have hne04 : twoStatePiecewiseRef 0 ≠ twoStatePiecewiseRef 80 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0
  have hne12 : twoStatePiecewiseRef 20 ≠ twoStatePiecewiseRef 40 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0; norm_num at h0
  have hne13 : twoStatePiecewiseRef 20 ≠ twoStatePiecewiseRef 60 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0; norm_num at h0
  have hne14 : twoStatePiecewiseRef 20 ≠ twoStatePiecewiseRef 80 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0
  have hne23 : twoStatePiecewiseRef 40 ≠ twoStatePiecewiseRef 60 := fun h ↦ by
    have h1 := congrFun h 1; simp at h1; norm_num at h1
  have hne24 : twoStatePiecewiseRef 40 ≠ twoStatePiecewiseRef 80 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0; norm_num at h0
  have hne34 : twoStatePiecewiseRef 60 ≠ twoStatePiecewiseRef 80 := fun h ↦ by
    have h0 := congrFun h 0; simp at h0; norm_num at h0
  rw [Set.ncard_insert_of_notMem (by
      rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      push Not; exact ⟨hne01, hne02, hne03, hne04⟩),
    Set.ncard_insert_of_notMem (by
      rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      push Not; exact ⟨hne12, hne13, hne14⟩),
    Set.ncard_insert_of_notMem (by
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      push Not; exact ⟨hne23, hne24⟩),
    Set.ncard_insert_of_notMem (by
      rw [Set.mem_singleton_iff]; exact hne34),
    Set.ncard_singleton]

/-- **Initial dual adaptive MPC feasibility on `twoStateSystem` for `N = 8`**: for every lookahead
horizon `N_θ`, every output reference `r`, and every initial state `x₀` satisfying
`|x₀ 0| ≤ 3 ∧ |x₀ 1| ≤ 3`, the dual adaptive MPC problem is feasible at `k = 0`. -/
theorem twoState_initial_dualMPCFeasible_N8 (N_θ : ℕ) (r : ℕ → Fin 2 → ℝ)
    {x₀ : Fin 2 → ℝ} (hx₀ : |x₀ 0| ≤ 3 ∧ |x₀ 1| ≤ 3) :
    ∃ γ₀ : DualMPCDecisionVars 2 2 4 4 4 4 8 N_θ,
      IsDualMPCFeasible twoStateSystem twoStatePolytope twoStateGain 8 N_θ 0 x₀
        twoStateSystem.h_θ twoStateInitialThetaBar r γ₀ := by
  have hx₀_mem : x₀ ∈ twoStatePolytope.homotheticSet 0
      (1 / maxSupportFBar twoStateSystem twoStatePolytope twoStateGain) := by
    rw [maxSupportFBar_twoState, show (1 / (1 / 3 : ℝ)) = 3 by norm_num]
    exact mem_twoStatePolytope_homotheticSet_zero_three_iff.mpr hx₀
  exact exists_initial_dualMPCFeasible_of_isContractiveTubeShape N_θ r (by decide)
    twoStateSystem_isWellPosedDomains twoStatePolytope_isValidPolytope
    (twoStateSystem_satisfiesFullRankSetpoint 8) twoStateSystem_isContractiveTubeShape
    twoStateInitialThetaBar_mem_paramSet hx₀_mem

/-- **Closed-loop recursive feasibility and box-constraint satisfaction on `twoStateSystem`
(`N = 8`)**: for any true parameter `θ_star ∈ twoStateSystem.paramSet`, any disturbance sequence
with `‖w_k‖_∞ ≤ 1 / 10`, any reference `r`, any lookahead horizon `N_θ`, window `τ_win`,
regularization weight `μ`, and initial state with `‖x₀‖_∞ ≤ 3`, the dual adaptive MPC closed-loop
system admits a globally feasible trajectory satisfying `‖x_k‖_∞ ≤ 3` and `‖u_k‖_∞ ≤ 2` at all
time steps `k : ℕ`. -/
theorem twoState_closedLoop_benchmark {θ_star : Fin 2 → ℝ}
    (hθ_star : θ_star ∈ twoStateSystem.paramSet) {w_seq : ℕ → Fin 2 → ℝ}
    (hw_seq : ∀ k, |w_seq k 0| ≤ 1 / 10 ∧ |w_seq k 1| ≤ 1 / 10)
    (r : ℕ → Fin 2 → ℝ) (N_θ τ_win : ℕ) (μ : ℝ) {x₀ : Fin 2 → ℝ}
    (hx₀ : |x₀ 0| ≤ 3 ∧ |x₀ 1| ≤ 3) :
    twoStateSystem.IsRobustlyStabilizing twoStateGain ∧
      ∃ (x_traj : ℕ → Fin 2 → ℝ) (h_θ_traj : ℕ → Fin 4 → ℝ) (θ_bar_traj : ℕ → Fin 2 → ℝ)
        (γ_traj : ℕ → DualMPCDecisionVars 2 2 4 4 4 4 8 N_θ),
        x_traj 0 = x₀ ∧ h_θ_traj 0 = twoStateSystem.h_θ ∧
        θ_bar_traj 0 = twoStateInitialThetaBar ∧
        (∀ k : ℕ,
          x_traj (k + 1) = twoStateSystem.step θ_star (x_traj k)
            ((γ_traj k).controlInput twoStateGain (by decide) (x_traj k)) (w_seq k) ∧
          h_θ_traj (k + 1) = twoStateSystem.updateParamBound (h_θ_traj k)
            (twoStateSystem.nonFalsifiedSet x_traj
              (fun i ↦ (γ_traj i).controlInput twoStateGain (by decide) (x_traj i))
              (min (k + 1) τ_win) (k + 1)) ∧
          IsDualMPCFeasible twoStateSystem twoStatePolytope twoStateGain 8 N_θ k
            (x_traj k) (h_θ_traj k) (θ_bar_traj k) r (γ_traj k) ∧
          (|x_traj k 0| ≤ 3 ∧ |x_traj k 1| ≤ 3 ∧
            |(γ_traj k).controlInput twoStateGain (by decide) (x_traj k) 0| ≤ 2 ∧
            |(γ_traj k).controlInput twoStateGain (by decide) (x_traj k) 1| ≤ 2) ∧
          θ_star ∈ twoStateSystem.paramSetOf (h_θ_traj k) ∧
          twoStateSystem.paramSetOf (h_θ_traj (k + 1)) ⊆
            twoStateSystem.paramSetOf (h_θ_traj k) ∧
          twoStateSystem.paramSetOf (h_θ_traj k) ⊆ twoStateSystem.paramSet) := by
  have hw_mem : ∀ k, w_seq k ∈ twoStateSystem.disturbanceSet := fun k ↦
    mem_twoStateSystem_disturbanceSet_iff.mpr (hw_seq k)
  have hx₀_mem : x₀ ∈ twoStatePolytope.homotheticSet 0
      (1 / maxSupportFBar twoStateSystem twoStatePolytope twoStateGain) := by
    rw [maxSupportFBar_twoState, show (1 / (1 / 3 : ℝ)) = 3 by norm_num]
    exact mem_twoStatePolytope_homotheticSet_zero_three_iff.mpr hx₀
  obtain ⟨hstab, x_traj, h_θ_traj, θ_bar_traj, γ_traj, hx0, hh0, hθ0, hall⟩ :=
    dualMPC_closedLoop_of_isContractiveTubeShape twoStateSystem twoStatePolytope twoStateGain
      (N := 8) N_θ τ_win μ (by decide) (by decide) (by decide) twoStateSystem_isWellPosedDomains
      twoStatePolytope_isValidPolytope (twoStateSystem_satisfiesFullRankSetpoint 8)
      twoStateSystem_isContractiveTubeShape hθ_star twoStateInitialThetaBar_mem_paramSet hw_mem
      r hx₀_mem
  refine ⟨hstab, x_traj, h_θ_traj, θ_bar_traj, γ_traj, hx0, hh0, hθ0, fun k ↦ ?_⟩
  rcases hall k with ⟨hx_step, hh_step, hfeas, hcon, hθ_k, hsub_step, hsub0⟩
  exact ⟨hx_step, hh_step, hfeas, mem_twoStateSystem_constraintSet_iff.mp hcon,
    hθ_k, hsub_step, hsub0⟩

/-- **Unconditional `N = 8, N_θ = 8, T = 100` closed-loop trajectory realization on
`twoStateSystem`**: starting from `x₀ = 0` under `θ_star = twoStateRealizationThetaStar`,
`r = twoStatePiecewiseRef`, and `w_seq = 0`, all standing assumptions, recursive MPC feasibility,
and state-input box bounds hold simultaneously across every step `k ≤ 100`. -/
theorem twoState_closedLoop_realization_N8_T100 (τ_win : ℕ) (μ : ℝ) :
    ∃ (x_traj : ℕ → Fin 2 → ℝ) (h_θ_traj : ℕ → Fin 4 → ℝ) (θ_bar_traj : ℕ → Fin 2 → ℝ)
      (γ_traj : ℕ → DualMPCDecisionVars 2 2 4 4 4 4 8 8),
      x_traj 0 = 0 ∧ h_θ_traj 0 = twoStateSystem.h_θ ∧
      θ_bar_traj 0 = twoStateInitialThetaBar ∧
      (∀ k ≤ 100,
        x_traj (k + 1) = twoStateSystem.step twoStateRealizationThetaStar (x_traj k)
          ((γ_traj k).controlInput twoStateGain (by decide) (x_traj k)) 0 ∧
        h_θ_traj (k + 1) = twoStateSystem.updateParamBound (h_θ_traj k)
          (twoStateSystem.nonFalsifiedSet x_traj
            (fun i ↦ (γ_traj i).controlInput twoStateGain (by decide) (x_traj i))
            (min (k + 1) τ_win) (k + 1)) ∧
        IsDualMPCFeasible twoStateSystem twoStatePolytope twoStateGain 8 8 k
          (x_traj k) (h_θ_traj k) (θ_bar_traj k) twoStatePiecewiseRef (γ_traj k) ∧
        (|x_traj k 0| ≤ 3 ∧ |x_traj k 1| ≤ 3 ∧
          |(γ_traj k).controlInput twoStateGain (by decide) (x_traj k) 0| ≤ 2 ∧
          |(γ_traj k).controlInput twoStateGain (by decide) (x_traj k) 1| ≤ 2) ∧
        twoStateRealizationThetaStar ∈ twoStateSystem.paramSetOf (h_θ_traj k) ∧
        twoStateSystem.paramSetOf (h_θ_traj (k + 1)) ⊆
          twoStateSystem.paramSetOf (h_θ_traj k) ∧
        twoStateSystem.paramSetOf (h_θ_traj k) ⊆ twoStateSystem.paramSet) := by
  obtain ⟨_, x_traj, h_θ_traj, θ_bar_traj, γ_traj, hx0, hh0, hθ0, hall⟩ :=
    twoState_closedLoop_benchmark twoStateRealizationThetaStar_mem_paramSet
      (w_seq := 0) (fun _ ↦ by simp) twoStatePiecewiseRef 8 τ_win μ
      (x₀ := 0) (by simp)
  exact ⟨x_traj, h_θ_traj, θ_bar_traj, γ_traj, hx0, hh0, hθ0, fun k _ ↦ hall k⟩

/-- **Universal closed-loop recursive feasibility and box-constraint satisfaction on
`twoStateSystem` (`N = 8`)**: for *every* closed-loop trajectory `(x_traj, h_θ_traj, θ_bar_traj,
γ_traj)` starting in `‖x₀‖_∞ ≤ 3` and driven by any sound online MPC solver, the MPC problem
remains feasible and satisfies `‖x_k‖_∞ ≤ 3` and `‖u_k‖_∞ ≤ 2` at all time steps `k : ℕ`. -/
theorem twoState_closedLoop_forall_trajectory {θ_star : Fin 2 → ℝ}
    (hθ_star : θ_star ∈ twoStateSystem.paramSet) {w_seq : ℕ → Fin 2 → ℝ}
    (hw_seq : ∀ k, |w_seq k 0| ≤ 1 / 10 ∧ |w_seq k 1| ≤ 1 / 10)
    (r : ℕ → Fin 2 → ℝ) (N_θ τ_win : ℕ) {x₀ : Fin 2 → ℝ}
    (hx₀ : |x₀ 0| ≤ 3 ∧ |x₀ 1| ≤ 3)
    {x_traj : ℕ → Fin 2 → ℝ} {h_θ_traj : ℕ → Fin 4 → ℝ} {θ_bar_traj : ℕ → Fin 2 → ℝ}
    {γ_traj : ℕ → DualMPCDecisionVars 2 2 4 4 4 4 8 N_θ}
    (hx0 : x_traj 0 = x₀) (hh0 : h_θ_traj 0 = twoStateSystem.h_θ)
    (hθ_bar : ∀ k, θ_bar_traj k ∈ twoStateSystem.paramSet)
    (hstep : ∀ k, x_traj (k + 1) = twoStateSystem.step θ_star (x_traj k)
      ((γ_traj k).controlInput twoStateGain (by decide) (x_traj k)) (w_seq k))
    (hupd : ∀ k, h_θ_traj (k + 1) = twoStateSystem.updateParamBound (h_θ_traj k)
      (twoStateSystem.nonFalsifiedSet x_traj
        (fun i ↦ (γ_traj i).controlInput twoStateGain (by decide) (x_traj i))
        (min (k + 1) τ_win) (k + 1)))
    (hsolve : ∀ k,
      (∃ γ, IsDualMPCFeasible twoStateSystem twoStatePolytope twoStateGain 8 N_θ k
        (x_traj k) (h_θ_traj k) (θ_bar_traj k) r γ) →
        IsDualMPCFeasible twoStateSystem twoStatePolytope twoStateGain 8 N_θ k
          (x_traj k) (h_θ_traj k) (θ_bar_traj k) r (γ_traj k)) :
    ∀ k : ℕ,
      (∃ γ, IsDualMPCFeasible twoStateSystem twoStatePolytope twoStateGain 8 N_θ k
        (x_traj k) (h_θ_traj k) (θ_bar_traj k) r γ) ∧
        IsDualMPCFeasible twoStateSystem twoStatePolytope twoStateGain 8 N_θ k
          (x_traj k) (h_θ_traj k) (θ_bar_traj k) r (γ_traj k) ∧
        (|x_traj k 0| ≤ 3 ∧ |x_traj k 1| ≤ 3 ∧
          |(γ_traj k).controlInput twoStateGain (by decide) (x_traj k) 0| ≤ 2 ∧
          |(γ_traj k).controlInput twoStateGain (by decide) (x_traj k) 1| ≤ 2) ∧
        θ_star ∈ twoStateSystem.paramSetOf (h_θ_traj k) ∧
        twoStateSystem.paramSetOf (h_θ_traj (k + 1)) ⊆
          twoStateSystem.paramSetOf (h_θ_traj k) ∧
        twoStateSystem.paramSetOf (h_θ_traj k) ⊆ twoStateSystem.paramSet := by
  have hw_mem : ∀ k, w_seq k ∈ twoStateSystem.disturbanceSet := fun k ↦
    mem_twoStateSystem_disturbanceSet_iff.mpr (hw_seq k)
  have hx₀_mem : x₀ ∈ twoStatePolytope.homotheticSet 0
      (1 / maxSupportFBar twoStateSystem twoStatePolytope twoStateGain) := by
    rw [maxSupportFBar_twoState, show (1 / (1 / 3 : ℝ)) = 3 by norm_num]
    exact mem_twoStatePolytope_homotheticSet_zero_three_iff.mpr hx₀
  have hall := (dualMPC_closedLoop_forall_trajectory_of_isContractiveTubeShape τ_win
    (by decide) (by decide) twoStateSystem_isWellPosedDomains twoStatePolytope_isValidPolytope
    (twoStateSystem_satisfiesFullRankSetpoint 8) twoStateSystem_isContractiveTubeShape hθ_star
    hw_mem hx₀_mem hx0 hh0 hθ_bar hstep hupd hsolve).2
  intro k
  rcases hall k with ⟨hex_k, hfeas_k, hcon_k, hθ_k, hsub_step, hsub0⟩
  exact ⟨hex_k, hfeas_k, mem_twoStateSystem_constraintSet_iff.mp hcon_k,
    hθ_k, hsub_step, hsub0⟩

end TwoStateClosedLoopBenchmark

/-! ### 3. Precomputed vertex multipliers and tube inclusion approximations (Sections IV.C & V) -/

section PrecomputedMultipliersBenchmark

private lemma max_zero_sub_max_neg_zero (a : ℝ) : max a 0 - max (-a) 0 = a := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), sub_zero]
  · rw [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha), zero_sub, neg_neg]

private lemma max_zero_add_max_neg_zero (a : ℝ) : max a 0 + max (-a) 0 = |a| := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), add_zero, abs_of_nonneg ha]
  · rw [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha), zero_add, abs_of_nonpos ha]

private lemma max_pair_add_eq_abs_add (a b : ℝ) :
    max a 0 + max (-a) 0 + max b 0 + max (-b) 0 = |a| + |b| := by
  rw [max_zero_add_max_neg_zero, add_assoc, max_zero_add_max_neg_zero]

/-- Explicit entrywise-nonnegative precomputed vertex-multiplier family
$\Lambda_k^j \in \mathbb{R}_{\ge 0}^{4 \times 4}$ for `(twoStateSystem, twoStatePolytope,
twoStateGain)`, constructed by splitting positive and negative parts of each column of
$H_x D(x^j, K x^j)$ across `box2Normal`. -/
noncomputable def twoStatePrecomputedMultiplier (j : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let M := twoStatePolytope.H_x *
    twoStateSystem.regressorMat (twoStatePolytope.vertices j)
      (twoStateGain *ᵥ twoStatePolytope.vertices j)
  Matrix.of fun r c ↦ match c with
    | ⟨0, _⟩ => max (M r 0) 0
    | ⟨1, _⟩ => max (-M r 0) 0
    | ⟨2, _⟩ => max (M r 1) 0
    | ⟨3, _⟩ => max (-M r 1) 0

lemma twoStatePrecomputedMultiplier_def (j : Fin 4) :
    twoStatePrecomputedMultiplier j =
      let M := twoStatePolytope.H_x *
        twoStateSystem.regressorMat (twoStatePolytope.vertices j)
          (twoStateGain *ᵥ twoStatePolytope.vertices j)
      Matrix.of fun r c ↦ match c with
        | ⟨0, _⟩ => max (M r 0) 0
        | ⟨1, _⟩ => max (-M r 0) 0
        | ⟨2, _⟩ => max (M r 1) 0
        | ⟨3, _⟩ => max (-M r 1) 0 := rfl

/-- Every entry of `twoStatePrecomputedMultiplier` is nonnegative. -/
theorem twoStatePrecomputedMultiplier_nonneg (j : Fin 4) (r c : Fin 4) :
    0 ≤ twoStatePrecomputedMultiplier j r c := by
  rw [twoStatePrecomputedMultiplier_def]
  fin_cases c <;> simp

/-- `twoStatePrecomputedMultiplier` satisfies `IsPrecomputedVertexMultiplier` on
`(twoStateSystem, twoStatePolytope, twoStateGain)`. -/
theorem twoStatePrecomputedMultiplier_isPrecomputedVertexMultiplier :
    IsPrecomputedVertexMultiplier twoStateSystem twoStatePolytope twoStateGain
      twoStatePrecomputedMultiplier := by
  rw [isPrecomputedVertexMultiplier_iff]
  intro j
  ext r c
  rw [twoStatePrecomputedMultiplier_def, twoStateSystem_H_θ_eq_box2Normal, box2Normal_def]
  let M := twoStatePolytope.H_x *
    twoStateSystem.regressorMat (twoStatePolytope.vertices j)
      (twoStateGain *ᵥ twoStatePolytope.vertices j)
  fin_cases c
  · change ∑ k : Fin 4,
        (Matrix.of fun r' (c' : Fin 4) ↦ match c' with
          | ⟨0, _⟩ => max (M r' 0) 0
          | ⟨1, _⟩ => max (-M r' 0) 0
          | ⟨2, _⟩ => max (M r' 1) 0
          | ⟨3, _⟩ => max (-M r' 1) 0) r k *
        (!![1, 0; -1, 0; 0, 1; 0, -1] : Matrix (Fin 4) (Fin 2) ℝ) k 0 = M r 0
    rw [Fin.sum_univ_four]
    simpa [sub_eq_add_neg] using max_zero_sub_max_neg_zero (M r 0)
  · change ∑ k : Fin 4,
        (Matrix.of fun r' (c' : Fin 4) ↦ match c' with
          | ⟨0, _⟩ => max (M r' 0) 0
          | ⟨1, _⟩ => max (-M r' 0) 0
          | ⟨2, _⟩ => max (M r' 1) 0
          | ⟨3, _⟩ => max (-M r' 1) 0) r k *
        (!![1, 0; -1, 0; 0, 1; 0, -1] : Matrix (Fin 4) (Fin 2) ℝ) k 1 = M r 1
    rw [Fin.sum_univ_four]
    simpa [sub_eq_add_neg] using max_zero_sub_max_neg_zero (M r 1)

/-- The vertex supremum bound `maxVertexBound` of `twoStatePrecomputedMultiplier` at the initial
parameter bound `twoStateSystem.h_θ` is bounded entrywise by `twoStateLambda = 24 / 25`. -/
theorem maxVertexBound_twoStatePrecomputedMultiplier_le :
    maxVertexBound twoStateSystem twoStatePolytope twoStateGain (by decide) twoStateSystem.h_θ
      twoStatePrecomputedMultiplier ≤ fun _ ↦ twoStateLambda := by
  intro r
  rw [maxVertexBound_apply]
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  let M := twoStatePolytope.H_x *
    twoStateSystem.regressorMat (twoStatePolytope.vertices j)
      (twoStateGain *ᵥ twoStatePolytope.vertices j)
  have hΛ : (twoStatePrecomputedMultiplier j *ᵥ twoStateSystem.h_θ) r = |M r 0| + |M r 1| := by
    rw [twoStatePrecomputedMultiplier_def, twoStateSystem_h_θ_eq]
    change ∑ k : Fin 4,
      (Matrix.of fun r' (c' : Fin 4) ↦ match c' with
        | ⟨0, _⟩ => max (M r' 0) 0
        | ⟨1, _⟩ => max (-M r' 0) 0
        | ⟨2, _⟩ => max (M r' 1) 0
        | ⟨3, _⟩ => max (-M r' 1) 0) r k * (![1, 1, 1, 1] : Fin 4 → ℝ) k = |M r 0| + |M r 1|
    rw [Fin.sum_univ_four]
    simpa using max_pair_add_eq_abs_add (M r 0) (M r 1)
  simp only [Pi.add_apply, hΛ, twoStateLambda_def]
  dsimp only [M]
  fin_cases j <;> fin_cases r <;>
    simp [twoStatePolytope_def, twoStateSystem_def, twoStateGain_def, box2Normal_def,
      UncertainLinearSystem.regressorMat_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> norm_num

/-- `twoStatePrecomputedMultiplier` and its `maxVertexBound` satisfy the precomputation optimization
constraints `SatisfiesPrecomputedMultiplierOpt` on `twoStateSystem`. -/
theorem twoState_satisfiesPrecomputedMultiplierOpt :
    SatisfiesPrecomputedMultiplierOpt twoStateSystem twoStatePolytope twoStateGain
      twoStateSystem.h_θ
      (maxVertexBound twoStateSystem twoStatePolytope twoStateGain (by decide) twoStateSystem.h_θ
        twoStatePrecomputedMultiplier)
      twoStatePrecomputedMultiplier :=
  satisfiesPrecomputedMultiplierOpt_maxVertexBound (by decide) twoStateSystem.h_θ
    twoStatePrecomputedMultiplier_isPrecomputedVertexMultiplier

private lemma stackedTubeVec_zero_zero_zero :
    stackedTubeVec (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) = 0 := by
  ext idx
  rcases idx with (i | i) | j <;> simp

/-- **Concrete inhabitation of `SatisfiesApproxTerminalLP` on `twoStateSystem`**: at the origin
$(\tilde{x}_N, \tilde{u}_N, \tilde{\alpha}_N) = (0, 0, 3)$ with base multiplier `0` and
`twoStatePrecomputedMultiplier`, the vertex-free terminal LP approximation holds. -/
theorem twoState_satisfiesApproxTerminalLP_origin :
    SatisfiesApproxTerminalLP twoStateSystem twoStatePolytope twoStateGain (by decide)
      twoStateSystem.h_θ 0 0 3 twoStatePrecomputedMultiplier 0 := by
  rw [satisfiesApproxTerminalLP_iff]
  refine ⟨fun r c ↦ ?_, ?_, fun r ↦ ?_⟩
  · simp only [Matrix.zero_apply, zero_add, minVertexMultiplier_apply]
    exact mul_nonneg (by norm_num)
      (Finset.le_inf' _ _ fun j _ ↦ twoStatePrecomputedMultiplier_nonneg j r c)
  · rw [stackedTubeVec_zero_zero_zero]
    ext r c
    simp [coupledRegressorMat_apply, Matrix.mul_apply]
  · rw [stackedTubeVec_zero_zero_zero]
    have hmax := maxVertexBound_twoStatePrecomputedMultiplier_le r
    rw [twoStateLambda_def] at hmax
    simp only [Matrix.zero_mulVec, Matrix.mulVec_zero, zero_add, add_zero, sub_zero,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, Pi.neg_apply,
      supportWBar_twoState r]
    linarith

/-- **Concrete inhabitation of `SatisfiesApproxTubeStep` on `twoStateSystem`**: the constant
radius-`3` origin tube satisfies the vertex-free stagewise tube inclusion approximation with
`twoStatePrecomputedMultiplier` and base multiplier `0`. -/
theorem twoState_satisfiesApproxTubeStep_origin :
    SatisfiesApproxTubeStep twoStateSystem twoStatePolytope twoStateGain (by decide)
      twoStateSystem.h_θ 0 0 0 3 3 0 twoStatePrecomputedMultiplier 0 :=
  satisfiesApproxTubeStep_iff.mpr
    (satisfiesApproxTerminalLP_iff.mp twoState_satisfiesApproxTerminalLP_origin)

/-- **Existence of precomputed vertex multipliers on `sixStateSystem`**: for any offline tube
polytope `X0 : TubePolytope 6 n_x q` (including the 24-hyperplane, 322-vertex polytope) and any
feedback gain `K`, `sixStateSystem` admits precomputed vertex multipliers satisfying
`IsPrecomputedVertexMultiplier`. -/
theorem sixState_exists_precomputedVertexMultiplier {n_x q : ℕ}
    (X0 : TubePolytope 6 n_x q) (K : Matrix (Fin 3) (Fin 6) ℝ) :
    ∃ Λ_k : Fin q → Matrix (Fin n_x) (Fin 10) ℝ,
      IsPrecomputedVertexMultiplier sixStateSystem X0 K Λ_k := by
  have hwp := sixStateSystem.isWellPosedDomains_iff.mp sixStateSystem_isWellPosedDomains
  exact exists_precomputedVertexMultiplier hwp.1 hwp.2.1 X0 K

end PrecomputedMultipliersBenchmark

/-! ### 4. Section IV source-errata counterexamples on `twoStateSystem` -/

section TwoStateSectionIVErrata

private lemma predTubeRegressorVertex_eq_tubeRegressorVertex_local
    (z x_bar : Fin 2 → ℝ) (α : ℝ) (v : Fin 2 → ℝ) (j : Fin 4) :
    predTubeRegressorVertex twoStateSystem twoStatePolytope twoStateGain z x_bar α v j =
      tubeRegressorVertex twoStateSystem twoStatePolytope twoStateGain z x_bar α v j := by
  rw [predTubeRegressorVertex_def, tubeRegressorVertex_def, predTubeInputVertex_def,
    tubeInputVertex_def, predTubeVertex_def, tubeVertex_def]

private lemma predTubeResidualVertex_eq_tubeResidualVertex_local
    (z_cur z_next x_bar : Fin 2 → ℝ) (α_cur : ℝ) (v : Fin 2 → ℝ) (j : Fin 4) :
    predTubeResidualVertex twoStateSystem twoStatePolytope twoStateGain z_cur z_next x_bar α_cur
        v j =
      tubeResidualVertex twoStateSystem twoStatePolytope twoStateGain z_cur z_next x_bar α_cur
        v j := by
  rw [predTubeResidualVertex_def, tubeResidualVertex_def, predTubeInputVertex_def,
    tubeInputVertex_def, predTubeVertex_def, tubeVertex_def]

/-- Helper constructing an origin-centered `IsDualMPCFeasible` witness on `twoStateSystem` (`N = 8,
N_θ = 8, k = 0, x_0 = 0`) for any stage/terminal setpoint pair `(x_bar, u_bar)` of reference `r`,
exposing `z = 0, α = fun _ ↦ 3, v = fun l ↦ twoStateGain *ᵥ x_bar l.castSucc, x_tilde_N = 0,
α_tilde_N = 3`. -/
private lemma exists_origin_dualMPCFeasible_with_setpoints (r : ℕ → Fin 2 → ℝ)
    (x_bar u_bar : Fin 9 → Fin 2 → ℝ)
    (hspt : ∀ l : Fin 8, twoStateSystem.IsStageSetpoint twoStateInitialThetaBar
      (x_bar l.castSucc) (x_bar l.succ) (u_bar l.castSucc) (r l.val))
    (hterm_spt : twoStateSystem.IsTerminalSetpoint twoStateInitialThetaBar
      (x_bar (Fin.last 8)) (u_bar (Fin.last 8)) (r 8)) :
    ∃ γ₀ : DualMPCDecisionVars 2 2 4 4 4 4 8 8,
      γ₀.z = 0 ∧ γ₀.α = (fun _ ↦ 3) ∧
      γ₀.v = (fun l : Fin 8 ↦ twoStateGain *ᵥ x_bar l.castSucc) ∧
      γ₀.x_bar = x_bar ∧ γ₀.u_bar = u_bar ∧
      γ₀.x_tilde_N = 0 ∧ γ₀.u_tilde_N = 0 ∧ γ₀.α_tilde_N = 3 ∧
      IsDualMPCFeasible twoStateSystem twoStatePolytope twoStateGain 8 8 0 0
        twoStateSystem.h_θ twoStateInitialThetaBar r γ₀ := by
  have hwp := twoStateSystem.isWellPosedDomains_iff.mp twoStateSystem_isWellPosedDomains
  have hX0 := twoStatePolytope_isValidPolytope
  have hθ_ne : (twoStateSystem.paramSetOf twoStateSystem.h_θ).Nonempty := by
    rw [← twoStateSystem.paramSet_def]; exact hwp.1
  have hw_ne : twoStateSystem.disturbanceSet.Nonempty := ⟨0, hwp.2.2.1⟩
  obtain ⟨Λ_tilde, hterm_lp⟩ := exists_onlineTerminalLP_of_isContractiveTubeShape (n := 2)
    (by decide) hX0 hwp.2.2.2.2 hw_ne hwp.2.2.2.1 hθ_ne
    (by rw [twoStateSystem.paramSet_def]) twoStateSystem_isContractiveTubeShape
  rw [maxSupportFBar_twoState, show (1 / (1 / 3 : ℝ)) = 3 by norm_num] at hterm_lp
  have hinv := (isRobustlyInvariantFor_homotheticSet_iff_exists_onlineTerminalLP hX0 hθ_ne hw_ne
    hwp.2.2.2.1 twoStateGain 0 0 (by norm_num : (0 : ℝ) ≤ 3)).mpr ⟨Λ_tilde, hterm_lp⟩
  let z : Fin 9 → Fin 2 → ℝ := 0
  let α : Fin 9 → ℝ := fun _ ↦ 3
  let v : Fin 8 → Fin 2 → ℝ := fun l ↦ twoStateGain *ᵥ x_bar l.castSucc
  have hlaw : ∀ (l : Fin 8) (x : Fin 2 → ℝ),
      affineControlLaw twoStateGain (x_bar l.castSucc) (v l) x =
        affineControlLaw twoStateGain 0 0 x := fun l x ↦ by
    rw [affineControlLaw_apply, affineControlLaw_apply]
    dsimp only [v]; rw [Matrix.mulVec_sub]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, sub_zero, add_zero]; ring
  have hsem : SatisfiesRobustTubeSemantics twoStateSystem twoStatePolytope twoStateGain 8 0
      twoStateSystem.h_θ x_bar z α v := by
    rw [satisfiesRobustTubeSemantics_iff]
    refine ⟨twoStatePolytope.center_mem_homotheticSet 0 3,
      fun l x hx ↦ ?_, fun l x hx θ hθ w hw ↦ ?_⟩
    · rw [hlaw l x]; exact (twoStateSystem.isRobustlyInvariantFor_iff.mp hinv x hx).1
    · rw [hlaw l x]; exact (twoStateSystem.isRobustlyInvariantFor_iff.mp hinv x hx).2 θ hθ w hw
  have hα_nn : ∀ _ : Fin 9, (0 : ℝ) ≤ 3 := fun _ ↦ by norm_num
  obtain ⟨Λ, hrlp⟩ := (robustTubeSemantics_iff_exists_dual hX0 hθ_ne hw_ne hwp.2.2.2.1
    twoStateGain 8 0 x_bar z hα_nn v).mp hsem
  rcases satisfiesRobustTubeLP_iff.mp hrlp with ⟨hΛ_nn, _, hx0_ineq, hineq, heq⟩
  have hplp : SatisfiesPredictedTubeLP twoStateSystem twoStatePolytope twoStateGain 8 8 0
      twoStateSystem.h_θ twoStateInitialThetaBar x_bar z α v
      (fun l j ↦ Matrix.fromCols (Λ l j) 0) :=
    satisfiesPredictedTubeLP_fromCols_zero twoStateSystem twoStatePolytope twoStateGain 8 8 0
      twoStateSystem.h_θ twoStateInitialThetaBar x_bar z α v Λ hΛ_nn hx0_ineq
      (fun l j ↦ by rw [predTubeResidualVertex_eq_tubeResidualVertex_local]; exact hineq l j)
      (fun l j ↦ by rw [predTubeRegressorVertex_eq_tubeRegressorVertex_local]; exact heq l j)
  refine ⟨⟨z, α, z, α, v, Λ, fun l j ↦ Matrix.fromCols (Λ l j) 0, x_bar, u_bar,
    0, 0, 3, Λ_tilde⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [isDualMPCFeasible_iff]
  refine ⟨hα_nn, hα_nn, hrlp, hplp, fun l ↦ ?_, hterm_lp, ⟨rfl, le_rfl⟩, ?_⟩
  · simpa [Nat.zero_add] using hspt l
  · simpa [Nat.zero_add] using hterm_spt

/-- **Separation of repaired stage constraint from `SatisfiesLiteralOpt1Constraint`**: on
`twoStateSystem` (`N = 8, N_θ = 8`), (a) for the constant reference `r_t = [3, 0]ᵀ` at `x_0 = 0`,
there exists a genuinely feasible decision tuple `γ₀` satisfying `IsDualMPCFeasible` that violates
`SatisfiesLiteralOpt1Constraint`, and (b) there exists a decision tuple `γ_bad` satisfying
`SatisfiesLiteralOpt1Constraint` whose applied control input at `x_0 = 0` violates
`twoStateSystem.constraintSet`. -/
theorem twoState_erratum_literalOpt1Constraint :
    (∃ γ₀ : DualMPCDecisionVars 2 2 4 4 4 4 8 8,
      IsDualMPCFeasible twoStateSystem twoStatePolytope twoStateGain 8 8 0 0
        twoStateSystem.h_θ twoStateInitialThetaBar (fun _ ↦ ![3, 0]) γ₀ ∧
      ¬ SatisfiesLiteralOpt1Constraint twoStateSystem twoStatePolytope twoStateGain γ₀) ∧
    (∃ γ_bad : DualMPCDecisionVars 2 2 4 4 4 4 8 8,
      SatisfiesLiteralOpt1Constraint twoStateSystem twoStatePolytope twoStateGain γ_bad ∧
      ((0 : Fin 2 → ℝ), γ_bad.controlInput twoStateGain (by decide) 0) ∉
        twoStateSystem.constraintSet) := by
  constructor
  · obtain ⟨x_bar, u_bar, hspt, hterm_spt⟩ :=
      twoStateSystem.exists_setpoint_sequence_of_satisfiesFullRankSetpoint
        (twoStateSystem_satisfiesFullRankSetpoint 8) twoStateInitialThetaBar_mem_paramSet
        (fun _ ↦ ![3, 0]) 0
    have hspt' : ∀ l : Fin 8, twoStateSystem.IsStageSetpoint twoStateInitialThetaBar
        (x_bar l.castSucc) (x_bar l.succ) (u_bar l.castSucc) ![3, 0] := fun l ↦ by
      simpa using hspt l
    have hterm_spt' : twoStateSystem.IsTerminalSetpoint twoStateInitialThetaBar
        (x_bar (Fin.last 8)) (u_bar (Fin.last 8)) ![3, 0] := by
      simpa using hterm_spt
    obtain ⟨γ₀, hz, hα, hv, _, _, _, _, _, hfeas⟩ :=
      exists_origin_dualMPCFeasible_with_setpoints (fun _ ↦ ![3, 0]) x_bar u_bar hspt' hterm_spt'
    refine ⟨γ₀, hfeas, fun hlit ↦ ?_⟩
    have hx_bar0 : x_bar 0 = ![3, 0] := by
      have hC := (twoStateSystem.isStageSetpoint_iff.mp (hspt' 0)).2
      rwa [Fin.castSucc_zero, twoStateSystem_C_eq_one, Matrix.one_mulVec] at hC
    have hv0 : γ₀.v 0 = ![-(9 / 5), 0] := by
      rw [hv]
      dsimp only
      rw [Fin.castSucc_zero, hx_bar0]
      ext c; fin_cases c <;> simp [twoStateGain_mulVec_apply]; norm_num
    have hf5 : (3 / 10 : ℝ) ≤ supportFBar twoStateSystem twoStatePolytope twoStateGain 5 := by
      have hx_mem : (![1, 0] : Fin 2 → ℝ) ∈ twoStatePolytope.halfspaceSet :=
        mem_twoStatePolytope_halfspaceSet_iff.mpr (by simp)
      have hle := le_supportFBar twoStateSystem twoStatePolytope_isValidPolytope twoStateGain
        hx_mem 5
      have heval : ((twoStateSystem.F + twoStateSystem.G * twoStateGain) *ᵥ ![1, 0]) 5 =
          3 / 10 := by
        rw [twoState_F_add_GK_mulVec_apply]; simp
      linarith
    have hrow5 := satisfiesLiteralOpt1Constraint_iff.mp hlit 0 5
    have hz0 : γ₀.z (0 : Fin 8).castSucc = 0 := by rw [hz]; rfl
    have hα0 : γ₀.α (0 : Fin 8).castSucc = 3 := by rw [hα]
    have hg5 : (twoStateSystem.G *ᵥ ![-(9 / 5), 0]) 5 = 9 / 10 := by
      rw [twoState_G_mulVec_apply]; simp; norm_num
    rw [hz0, hα0, hv0] at hrow5
    simp only [Matrix.mulVec_zero, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.one_apply, hg5] at hrow5
    linarith
  · let γ_bad : DualMPCDecisionVars 2 2 4 4 4 4 8 8 :=
      ⟨0, 0, 0, 0, 0, 0, fun _ _ ↦ 0, fun _ ↦ ![4, 0], 0, 0, 0, 0, 0⟩
    refine ⟨γ_bad, ?_, ?_⟩
    · rw [satisfiesLiteralOpt1Constraint_iff]
      intro l i
      simp [γ_bad]
    · rw [mem_twoStateSystem_constraintSet_iff]
      have hu0 : γ_bad.controlInput twoStateGain (by decide) 0 0 = 12 / 5 := by
        simp [γ_bad, twoStateGain_mulVec_apply]
        norm_num
      rw [hu0]
      norm_num

private lemma opt9_err0_abs_le {y₀ y₁ θ₀ θ₁ w₀ : ℝ}
    (hy₀ : |y₀| ≤ 1) (hy₁ : |y₁| ≤ 1) (hθ₀ : |θ₀| ≤ 1 / 10) (hθ₁ : |θ₁| ≤ 1 / 10)
    (hw₀ : |w₀| ≤ 1 / 10) :
    |(1 / 8 + (1 / 20) * θ₀) * y₀ + (13 / 100 - (3 / 50) * θ₁) * y₁ -
      (1 / 5) * θ₀ - (17 / 130) * θ₁ + w₀| ≤ 1 / 2 := by
  rcases abs_le.mp hθ₀ with ⟨ht0l, ht0u⟩
  rcases abs_le.mp hθ₁ with ⟨ht1l, ht1u⟩
  rcases abs_le.mp hw₀ with ⟨hw0l, hw0u⟩
  have ha : |(1 / 8 + (1 / 20) * θ₀) * y₀| ≤ (13 / 100) * 1 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hy₀ (abs_nonneg _) (by norm_num)
  have hb : |(13 / 100 - (3 / 50) * θ₁) * y₁| ≤ (34 / 250) * 1 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hy₁ (abs_nonneg _) (by norm_num)
  rcases abs_le.mp ha with ⟨hal, hau⟩
  rcases abs_le.mp hb with ⟨hbl, hbu⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma opt9_err1_abs_le {y₀ y₁ θ₀ θ₁ w₁ : ℝ}
    (hy₀ : |y₀| ≤ 1) (hy₁ : |y₁| ≤ 1) (hθ₀ : |θ₀| ≤ 1 / 10) (hθ₁ : |θ₁| ≤ 1 / 10)
    (hw₁ : |w₁| ≤ 1 / 10) :
    |(1 / 25) * y₀ + (17 / 100 + (1 / 10) * θ₀ - (21 / 200) * θ₁) * y₁ -
      (2 / 5) * θ₀ - (119 / 520) * θ₁ + w₁| ≤ 1 / 2 := by
  rcases abs_le.mp hy₀ with ⟨hy0l, hy0u⟩
  rcases abs_le.mp hθ₀ with ⟨ht0l, ht0u⟩
  rcases abs_le.mp hθ₁ with ⟨ht1l, ht1u⟩
  rcases abs_le.mp hw₁ with ⟨hw1l, hw1u⟩
  have hb : |(17 / 100 + (1 / 10) * θ₀ - (21 / 200) * θ₁) * y₁| ≤ (381 / 2000) * 1 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hy₁ (abs_nonneg _) (by norm_num)
  rcases abs_le.mp hb with ⟨hbl, hbu⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma twoState_opt9_witness_isRobustlyInvariantFor :
    twoStateSystem.IsRobustlyInvariantFor
      (twoStateSystem.paramSetOf ((1 / 10 : ℝ) • twoStateSystem.h_θ))
      (affineControlLaw twoStateGain ![-2, -2] ![25 / 26, -(17 / 26)])
      (twoStatePolytope.homotheticSet ![-2, -2] (1 / 2)) := by
  rw [twoStateSystem.isRobustlyInvariantFor_iff]
  intro x hx
  rcases twoStatePolytope.mem_homotheticSet_iff.mp hx with ⟨y, hy, rfl⟩
  obtain ⟨hy0, hy1⟩ := mem_twoStatePolytope_halfspaceSet_iff.mp hy
  have hlaw_y : affineControlLaw twoStateGain ![-2, -2] ![25 / 26, -(17 / 26)]
      (![-2, -2] + (1 / 2 : ℝ) • y) =
      ![-(3 / 10 : ℝ) * y 0 + 25 / 26, -(3 / 10 : ℝ) * y 1 - 17 / 26] := by
    rw [affineControlLaw_apply, add_sub_cancel_left]
    ext c; fin_cases c <;> simp [twoStateGain_mulVec_apply] <;> ring
  refine ⟨?_, fun θ hθ w hw ↦ ?_⟩
  · rcases abs_le.mp hy0 with ⟨hy0l, hy0u⟩
    rcases abs_le.mp hy1 with ⟨hy1l, hy1u⟩
    rw [mem_twoStateSystem_constraintSet_iff, hlaw_y]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · have hθ_box : |θ 0| ≤ 1 / 10 ∧ |θ 1| ≤ 1 / 10 := by
      rw [twoStateSystem.mem_paramSetOf_iff, twoStateSystem_H_θ_eq_box2Normal] at hθ
      have h0 : θ 0 ≤ 1 / 10 := by
        simpa [box2Normal_mulVec_apply, twoStateSystem_h_θ_eq] using hθ 0
      have h1 : -θ 0 ≤ 1 / 10 := by
        simpa [box2Normal_mulVec_apply, twoStateSystem_h_θ_eq] using hθ 1
      have h2 : θ 1 ≤ 1 / 10 := by
        simpa [box2Normal_mulVec_apply, twoStateSystem_h_θ_eq] using hθ 2
      have h3 : -θ 1 ≤ 1 / 10 := by
        simpa [box2Normal_mulVec_apply, twoStateSystem_h_θ_eq] using hθ 3
      exact ⟨abs_le.mpr ⟨by linarith, h0⟩, abs_le.mpr ⟨by linarith, h2⟩⟩
    obtain ⟨hw0, hw1⟩ := mem_twoStateSystem_disturbanceSet_iff.mp hw
    rw [twoStatePolytope.mem_homotheticSet_iff_halfspace twoStatePolytope_isValidPolytope
      (by norm_num), twoStatePolytope_H_x_eq_box2Normal]
    obtain ⟨hs0, hs1⟩ := twoState_stateMat_mulVec_entry θ (![-2, -2] + (1 / 2 : ℝ) • y)
    obtain ⟨hi0, hi1⟩ := twoState_inputMat_mulVec_entry θ
      ![-(3 / 10 : ℝ) * y 0 + 25 / 26, -(3 / 10 : ℝ) * y 1 - 17 / 26]
    have herr0 : (twoStateSystem.step θ (![-2, -2] + (1 / 2 : ℝ) • y)
        (affineControlLaw twoStateGain ![-2, -2] ![25 / 26, -(17 / 26)]
          (![-2, -2] + (1 / 2 : ℝ) • y)) w) 0 + 2 =
        (1 / 8 + (1 / 20) * θ 0) * y 0 + (13 / 100 - (3 / 50) * θ 1) * y 1 -
          (1 / 5) * θ 0 - (17 / 130) * θ 1 + w 0 := by
      rw [hlaw_y, twoStateSystem.step_def]
      simp only [Pi.add_apply, hs0, hi0]
      simp; ring
    have herr1 : (twoStateSystem.step θ (![-2, -2] + (1 / 2 : ℝ) • y)
        (affineControlLaw twoStateGain ![-2, -2] ![25 / 26, -(17 / 26)]
          (![-2, -2] + (1 / 2 : ℝ) • y)) w) 1 + 2 =
        (1 / 25) * y 0 + (17 / 100 + (1 / 10) * θ 0 - (21 / 200) * θ 1) * y 1 -
          (2 / 5) * θ 0 - (119 / 520) * θ 1 + w 1 := by
      rw [hlaw_y, twoStateSystem.step_def]
      simp only [Pi.add_apply, hs1, hi1]
      simp; ring
    have hbnd0 := herr0.symm ▸ opt9_err0_abs_le hy0 hy1 hθ_box.1 hθ_box.2 hw0
    have hbnd1 := herr1.symm ▸ opt9_err1_abs_le hy0 hy1 hθ_box.1 hθ_box.2 hw1
    rcases abs_le.mp hbnd0 with ⟨he0l, he0u⟩
    rcases abs_le.mp hbnd1 with ⟨he1l, he1u⟩
    intro r
    rw [box2Normal_mulVec_apply]
    fin_cases r
    · change (twoStateSystem.step θ (![-2, -2] + (1 / 2 : ℝ) • y)
        (affineControlLaw twoStateGain ![-2, -2] ![25 / 26, -(17 / 26)]
          (![-2, -2] + (1 / 2 : ℝ) • y)) w) 0 - (-2) ≤ 1 / 2 * 1
      linarith
    · change -((twoStateSystem.step θ (![-2, -2] + (1 / 2 : ℝ) • y)
        (affineControlLaw twoStateGain ![-2, -2] ![25 / 26, -(17 / 26)]
          (![-2, -2] + (1 / 2 : ℝ) • y)) w) 0 - (-2)) ≤ 1 / 2 * 1
      linarith
    · change (twoStateSystem.step θ (![-2, -2] + (1 / 2 : ℝ) • y)
        (affineControlLaw twoStateGain ![-2, -2] ![25 / 26, -(17 / 26)]
          (![-2, -2] + (1 / 2 : ℝ) • y)) w) 1 - (-2) ≤ 1 / 2 * 1
      linarith
    · change -((twoStateSystem.step θ (![-2, -2] + (1 / 2 : ℝ) • y)
        (affineControlLaw twoStateGain ![-2, -2] ![25 / 26, -(17 / 26)]
          (![-2, -2] + (1 / 2 : ℝ) • y)) w) 1 - (-2)) ≤ 1 / 2 * 1
      linarith

/-- **Separation of repaired terminal constraint from `SatisfiesLiteralOpt9Constraint`**: on
`twoStateSystem` (`N = 8, N_θ = 8`), (a) at the tightened parameter bound
`h_θ_k = (1 / 10) • twoStateSystem.h_θ`, the terminal homothetic set with center
`x_tilde_N = [-2, -2]ᵀ`, input `u_tilde_N = [25 / 26, -17 / 26]ᵀ`, and scaling `α_tilde_N = 1 / 2`
is genuinely robustly invariant (and admits an online terminal LP multiplier `Λ_tilde_N`), yet any
decision tuple `γ` carrying `(x_tilde_N, u_tilde_N, α_tilde_N)` violates
`SatisfiesLiteralOpt9Constraint`; and (b) there exists `γ_bad` satisfying
`SatisfiesLiteralOpt9Constraint` whose terminal center and input violate
`twoStateSystem.constraintSet`. -/
theorem twoState_erratum_literalOpt9Constraint :
    ((0 : Fin 2 → ℝ) ∈ twoStateSystem.paramSetOf ((1 / 10 : ℝ) • twoStateSystem.h_θ) ∧
      twoStateSystem.paramSetOf ((1 / 10 : ℝ) • twoStateSystem.h_θ) ⊆
        twoStateSystem.paramSet ∧
      twoStateSystem.IsRobustlyInvariantFor
        (twoStateSystem.paramSetOf ((1 / 10 : ℝ) • twoStateSystem.h_θ))
        (affineControlLaw twoStateGain ![-2, -2] ![25 / 26, -(17 / 26)])
        (twoStatePolytope.homotheticSet ![-2, -2] (1 / 2)) ∧
      (∃ Λ_tilde_N : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ,
        SatisfiesOnlineTerminalLP twoStateSystem twoStatePolytope twoStateGain
          ((1 / 10 : ℝ) • twoStateSystem.h_θ) ![-2, -2] ![25 / 26, -(17 / 26)] (1 / 2)
          Λ_tilde_N) ∧
      (∀ γ : DualMPCDecisionVars 2 2 4 4 4 4 8 8,
        γ.x_tilde_N = ![-2, -2] → γ.u_tilde_N = ![25 / 26, -(17 / 26)] →
          γ.α_tilde_N = 1 / 2 →
          ¬ SatisfiesLiteralOpt9Constraint twoStateSystem twoStatePolytope twoStateGain γ)) ∧
    (∃ γ_bad : DualMPCDecisionVars 2 2 4 4 4 4 8 8,
      SatisfiesLiteralOpt9Constraint twoStateSystem twoStatePolytope twoStateGain γ_bad ∧
      (γ_bad.x_tilde_N,
        affineControlLaw twoStateGain γ_bad.x_tilde_N γ_bad.u_tilde_N γ_bad.x_tilde_N) ∉
          twoStateSystem.constraintSet) := by
  have hθ0 : (0 : Fin 2 → ℝ) ∈
      twoStateSystem.paramSetOf ((1 / 10 : ℝ) • twoStateSystem.h_θ) := by
    rw [twoStateSystem.mem_paramSetOf_iff, Matrix.mulVec_zero]
    intro r; fin_cases r <;> simp [twoStateSystem_h_θ_eq]
  have hsub : twoStateSystem.paramSetOf ((1 / 10 : ℝ) • twoStateSystem.h_θ) ⊆
      twoStateSystem.paramSet := by
    rw [twoStateSystem.paramSet_def]
    refine twoStateSystem.paramSetOf_mono fun r ↦ ?_
    simp only [twoStateSystem_h_θ_eq, Pi.smul_apply, smul_eq_mul]
    fin_cases r <;> norm_num
  have hwp := twoStateSystem.isWellPosedDomains_iff.mp twoStateSystem_isWellPosedDomains
  have hlp : ∃ Λ_tilde_N : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ,
      SatisfiesOnlineTerminalLP twoStateSystem twoStatePolytope twoStateGain
        ((1 / 10 : ℝ) • twoStateSystem.h_θ) ![-2, -2] ![25 / 26, -(17 / 26)] (1 / 2)
        Λ_tilde_N :=
    (isRobustlyInvariantFor_homotheticSet_iff_exists_onlineTerminalLP
      twoStatePolytope_isValidPolytope ⟨0, hθ0⟩ ⟨0, hwp.2.2.1⟩ hwp.2.2.2.1 twoStateGain
      ![-2, -2] ![25 / 26, -(17 / 26)] (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
      twoState_opt9_witness_isRobustlyInvariantFor
  refine ⟨⟨hθ0, hsub, twoState_opt9_witness_isRobustlyInvariantFor, hlp,
    fun γ hx hu hα hlit ↦ ?_⟩, ?_⟩
  · have hf4 : (3 / 10 : ℝ) ≤ supportFBar twoStateSystem twoStatePolytope twoStateGain 4 := by
      have hx_mem : (![-1, 0] : Fin 2 → ℝ) ∈ twoStatePolytope.halfspaceSet :=
        mem_twoStatePolytope_halfspaceSet_iff.mpr (by simp)
      have hle := le_supportFBar twoStateSystem twoStatePolytope_isValidPolytope twoStateGain
        hx_mem 4
      have heval : ((twoStateSystem.F + twoStateSystem.G * twoStateGain) *ᵥ ![-1, 0]) 4 =
          3 / 10 := by
        rw [twoState_F_add_GK_mulVec_apply]; simp
      linarith
    have hrow4 := satisfiesLiteralOpt9Constraint_iff.mp hlit 4
    have hfgk4 : ((twoStateSystem.F + twoStateSystem.G * twoStateGain) *ᵥ ![-2, -2]) 4 =
        3 / 5 := by
      rw [twoState_F_add_GK_mulVec_apply]; simp; norm_num
    have hg4 : (twoStateSystem.G *ᵥ ![25 / 26, -(17 / 26)]) 4 = 25 / 52 := by
      rw [twoState_G_mulVec_apply]; simp; norm_num
    rw [hx, hu, hα] at hrow4
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, hfgk4, hg4] at hrow4
    linarith
  · let γ_bad : DualMPCDecisionVars 2 2 4 4 4 4 8 8 :=
      ⟨0, 0, 0, 0, 0, 0, fun _ _ ↦ 0, 0, 0, ![2, 0], ![11 / 5, 0], 0, 0⟩
    refine ⟨γ_bad, ?_, ?_⟩
    · rw [satisfiesLiteralOpt9Constraint_iff]
      intro i
      simp only [γ_bad, zero_smul, Pi.add_apply, Pi.one_apply, twoState_F_add_GK_mulVec_apply,
        twoState_G_mulVec_apply]
      fin_cases i <;> simp <;> norm_num
    · rw [mem_twoStateSystem_constraintSet_iff]
      simp [γ_bad]
      norm_num

/-- Step reference trajectory switching from `0` on `t < 9` to `[10, 0]ᵀ` on `t ≥ 9`. -/
noncomputable def twoStateStepRef9 (t : ℕ) : Fin 2 → ℝ :=
  if t < 9 then 0 else ![10, 0]

lemma twoStateStepRef9_def (t : ℕ) :
    twoStateStepRef9 t = if t < 9 then 0 else ![10, 0] := rfl

@[simp, grind =] lemma twoStateStepRef9_apply (t : ℕ) :
    twoStateStepRef9 t = if t < 9 then 0 else ![10, 0] := rfl

/-- **Recursive-feasibility breakdown of `IsLiteralOpt12DualMPCFeasible` and
`IsLiteralOpt13DualMPCFeasible` on `twoStateSystem` (`N = 8, N_θ = 8`)**: for `twoStateStepRef9`,
(a) at `k = 0, x_0 = 0`, there exists `γ₀` that simultaneously satisfies `IsDualMPCFeasible`,
`IsLiteralOpt12DualMPCFeasible`, and `IsLiteralOpt13DualMPCFeasible`; (b) at `k = 1`, repaired
`IsDualMPCFeasible` remains feasible at the realized successor state under `θ_star = 0, w_0 = 0`;
yet (c) for every `x_1`, every `h_θ_1` with `0 ∈ twoStateSystem.paramSetOf h_θ_1`, and every
`θ_bar_1`, both `IsLiteralOpt13DualMPCFeasible` and `IsLiteralOpt12DualMPCFeasible` are infeasible
at `k = 1`. -/
theorem twoState_erratum_literalOpt12_and_Opt13 :
    (∃ γ₀ : DualMPCDecisionVars 2 2 4 4 4 4 8 8,
      IsDualMPCFeasible twoStateSystem twoStatePolytope twoStateGain 8 8 0 0
        twoStateSystem.h_θ twoStateInitialThetaBar twoStateStepRef9 γ₀ ∧
      IsLiteralOpt12DualMPCFeasible twoStateSystem twoStatePolytope twoStateGain 8 8 0 0
        twoStateSystem.h_θ twoStateInitialThetaBar twoStateStepRef9 γ₀ ∧
      IsLiteralOpt13DualMPCFeasible twoStateSystem twoStatePolytope twoStateGain 8 8 0 0
        twoStateSystem.h_θ twoStateInitialThetaBar twoStateStepRef9 γ₀ ∧
      ∃ γ₁ : DualMPCDecisionVars 2 2 4 4 4 4 8 8,
        IsDualMPCFeasible twoStateSystem twoStatePolytope twoStateGain 8 8 1
          (twoStateSystem.step 0 0 (γ₀.controlInput twoStateGain (by decide) 0) 0)
          twoStateSystem.h_θ twoStateInitialThetaBar twoStateStepRef9 γ₁) ∧
    (∀ (x_1 : Fin 2 → ℝ) (h_θ_1 : Fin 4 → ℝ) (θ_bar_1 : Fin 2 → ℝ),
      (0 : Fin 2 → ℝ) ∈ twoStateSystem.paramSetOf h_θ_1 →
        (¬ ∃ γ₁ : DualMPCDecisionVars 2 2 4 4 4 4 8 8,
          IsLiteralOpt13DualMPCFeasible twoStateSystem twoStatePolytope twoStateGain 8 8 1
            x_1 h_θ_1 θ_bar_1 twoStateStepRef9 γ₁) ∧
        (¬ ∃ γ₁ : DualMPCDecisionVars 2 2 4 4 4 4 8 8,
          IsLiteralOpt12DualMPCFeasible twoStateSystem twoStatePolytope twoStateGain 8 8 1
            x_1 h_θ_1 θ_bar_1 twoStateStepRef9 γ₁)) := by
  constructor
  · have hspt0 : ∀ l : Fin 8, twoStateSystem.IsStageSetpoint twoStateInitialThetaBar
        0 0 0 (twoStateStepRef9 l.val) := fun l ↦ by
      have hlt : l.val < 9 := by omega
      simp [hlt]
    have hterm0 : twoStateSystem.IsTerminalSetpoint twoStateInitialThetaBar
        0 0 (twoStateStepRef9 8) := by
      simp
    obtain ⟨γ₀, _, _, _, hx_bar, _, hx_tilde, _, _, hfeas0⟩ :=
      exists_origin_dualMPCFeasible_with_setpoints twoStateStepRef9 0 0 hspt0 hterm0
    have hxb_eq_xt : γ₀.x_bar (Fin.last 8) = γ₀.x_tilde_N := by
      rw [hx_bar, hx_tilde]; rfl
    rcases isDualMPCFeasible_iff.mp hfeas0 with
      ⟨hc1, hc2, hc3, hc4, hc5, hc6, ⟨hz_last, hα_last⟩, hc8⟩
    have hfeas12 : IsLiteralOpt12DualMPCFeasible twoStateSystem twoStatePolytope twoStateGain
        8 8 0 0 twoStateSystem.h_θ twoStateInitialThetaBar twoStateStepRef9 γ₀ :=
      isLiteralOpt12DualMPCFeasible_iff.mpr
        ⟨hc1, hc2, hc3, hc4, hc5, hc6, ⟨hz_last.trans hxb_eq_xt.symm, hα_last⟩, hc8⟩
    have hfeas13 : IsLiteralOpt13DualMPCFeasible twoStateSystem twoStatePolytope twoStateGain
        8 8 0 0 twoStateSystem.h_θ twoStateInitialThetaBar twoStateStepRef9 γ₀ :=
      isLiteralOpt13DualMPCFeasible_iff.mpr
        ⟨hc1, hc2, hc3, hc4, hc5, hc6, ⟨hz_last, hα_last⟩, hxb_eq_xt ▸ hc8⟩
    have hwp := twoStateSystem.isWellPosedDomains_iff.mp twoStateSystem_isWellPosedDomains
    have hθ0_init : (0 : Fin 2 → ℝ) ∈ twoStateSystem.paramSetOf twoStateSystem.h_θ := by
      rw [← twoStateSystem.paramSet_def]
      exact mem_twoStateSystem_paramSet_iff.mpr (by simp)
    obtain ⟨_, γ₁, hfeas1⟩ := exists_dualMPCFeasible_succ twoStatePolytope_isValidPolytope
      ⟨0, hwp.2.2.1⟩ hwp.2.2.2.1 (by decide) (twoStateSystem_satisfiesFullRankSetpoint 8)
      hfeas0 hθ0_init hwp.2.2.1 le_rfl hθ0_init twoStateInitialThetaBar_mem_paramSet
    exact ⟨γ₀, hfeas0, hfeas12, hfeas13, γ₁, hfeas1⟩
  · intro x_1 h_θ_1 θ_bar_1 hθ0
    constructor
    · rintro ⟨γ₁, h13⟩
      rcases isLiteralOpt13DualMPCFeasible_iff.mp h13 with ⟨_, _, _, _, _, htermlp, _, hterm_spt⟩
      have hC := (twoStateSystem.isTerminalSetpoint_iff.mp hterm_spt).2
      rw [twoStateSystem_C_eq_one, Matrix.one_mulVec, show (1 + 8 : ℕ) = 9 from rfl,
        twoStateStepRef9_apply] at hC
      have hx0 : γ₁.x_tilde_N 0 = 10 := by
        have h := congrFun hC 0; simpa using h
      rcases satisfiesOnlineTerminalLP_iff.mp htermlp with ⟨hα_nn, _, hopt9, _⟩
      have hrow0 := hopt9 0
      have hf0_nn := supportFBar_nonneg twoStateSystem twoStatePolytope_isValidPolytope
        twoStateGain 0
      have hprod_nn : 0 ≤ γ₁.α_tilde_N *
          supportFBar twoStateSystem twoStatePolytope twoStateGain 0 := mul_nonneg hα_nn hf0_nn
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, twoState_F_mulVec_apply,
        twoState_G_mulVec_apply, Matrix.cons_val_zero, hx0] at hrow0
      linarith
    · rintro ⟨γ₁, h12⟩
      rcases isLiteralOpt12DualMPCFeasible_iff.mp h12 with
        ⟨hα, _, hrlp, _, _, htermlp, ⟨hz_last, hα_last⟩, hterm_spt⟩
      have hC := (twoStateSystem.isTerminalSetpoint_iff.mp hterm_spt).2
      rw [twoStateSystem_C_eq_one, Matrix.one_mulVec, show (1 + 8 : ℕ) = 9 from rfl,
        twoStateStepRef9_apply] at hC
      have hz8_0 : γ₁.z (Fin.last 8) 0 = 10 := by
        rw [hz_last]
        have h := congrFun hC 0; simpa using h
      rcases satisfiesOnlineTerminalLP_iff.mp htermlp with ⟨hα_tilde_nn, _, hopt9, _⟩
      have hf0 : (1 / 3 : ℝ) ≤ supportFBar twoStateSystem twoStatePolytope twoStateGain 0 := by
        have hx_mem : (![1, 0] : Fin 2 → ℝ) ∈ twoStatePolytope.halfspaceSet :=
          mem_twoStatePolytope_halfspaceSet_iff.mpr (by simp)
        have hle := le_supportFBar twoStateSystem twoStatePolytope_isValidPolytope twoStateGain
          hx_mem 0
        have heval : ((twoStateSystem.F + twoStateSystem.G * twoStateGain) *ᵥ ![1, 0]) 0 =
            1 / 3 := by
          rw [twoState_F_add_GK_mulVec_apply]; simp
        linarith
      have hf1 : (1 / 3 : ℝ) ≤ supportFBar twoStateSystem twoStatePolytope twoStateGain 1 := by
        have hx_mem : (![-1, 0] : Fin 2 → ℝ) ∈ twoStatePolytope.halfspaceSet :=
          mem_twoStatePolytope_halfspaceSet_iff.mpr (by simp)
        have hle := le_supportFBar twoStateSystem twoStatePolytope_isValidPolytope twoStateGain
          hx_mem 1
        have heval : ((twoStateSystem.F + twoStateSystem.G * twoStateGain) *ᵥ ![-1, 0]) 1 =
            1 / 3 := by
          rw [twoState_F_add_GK_mulVec_apply]; simp
        linarith
      have hα_tilde_le3 : γ₁.α_tilde_N ≤ 3 := by
        have hr0 := hopt9 0
        have hr1 := hopt9 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
          twoState_F_mulVec_apply, twoState_G_mulVec_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, add_zero] at hr0 hr1
        have hm0 := mul_le_mul_of_nonneg_left hf0 hα_tilde_nn
        have hm1 := mul_le_mul_of_nonneg_left hf1 hα_tilde_nn
        linarith
      have hα8_le3 : γ₁.α (Fin.last 8) ≤ 3 := hα_last.trans hα_tilde_le3
      have hwp := twoStateSystem.isWellPosedDomains_iff.mp twoStateSystem_isWellPosedDomains
      have hsem := (robustTubeSemantics_iff_exists_dual twoStatePolytope_isValidPolytope
        ⟨0, hθ0⟩ ⟨0, hwp.2.2.1⟩ hwp.2.2.2.1 twoStateGain 8 x_1 γ₁.x_bar γ₁.z hα γ₁.v).mpr
        ⟨γ₁.Λ, hrlp⟩
      let l7 : Fin 8 := ⟨7, by decide⟩
      let z7 : Fin 2 → ℝ := γ₁.z l7.castSucc
      let u7 : Fin 2 → ℝ := affineControlLaw twoStateGain (γ₁.x_bar l7.castSucc) (γ₁.v l7) z7
      have hz7_mem : z7 ∈ twoStatePolytope.homotheticSet z7 (γ₁.α l7.castSucc) :=
        twoStatePolytope.center_mem_homotheticSet z7 (γ₁.α l7.castSucc)
      have hcon7 := (satisfiesRobustTubeSemantics_iff.mp hsem).2.1 l7 z7 hz7_mem
      obtain ⟨hz7_0, hz7_1, hu7_0, hu7_1⟩ := mem_twoStateSystem_constraintSet_iff.mp hcon7
      have hstep7 := (satisfiesRobustTubeSemantics_iff.mp hsem).2.2 l7 z7 hz7_mem 0 hθ0 0
        hwp.2.2.1
      have hl7_succ : l7.succ = Fin.last 8 := by ext; rfl
      rw [hl7_succ, twoStatePolytope.mem_homotheticSet_iff_halfspace
        twoStatePolytope_isValidPolytope (hα (Fin.last 8)),
        twoStatePolytope_H_x_eq_box2Normal] at hstep7
      have hrow1 := hstep7 1
      simp only [box2Normal_mulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply,
        mul_one, Matrix.cons_val_one, Matrix.cons_val_zero, hz8_0] at hrow1
      have hstep_val : (twoStateSystem.step 0 z7 u7 0) 0 =
          (17 / 20) * z7 0 + (1 / 2) * z7 1 + u7 0 + (2 / 5) * u7 1 := by
        rw [twoStateSystem.step_def]
        simp [twoStateSystem_def, dotProduct, Fin.sum_univ_two]
        ring
      change -((twoStateSystem.step 0 z7 u7 0) 0 - 10) ≤ γ₁.α (Fin.last 8) at hrow1
      rw [hstep_val] at hrow1
      linarith [le_abs_self (z7 0), le_abs_self (z7 1), le_abs_self (u7 0), le_abs_self (u7 1)]

/-- **Separation of `SatisfiesApproxTerminalLP` from `SatisfiesLiteralApproxTerminalLP` on
`twoStateSystem`**: at the origin `(x_tilde_N, u_tilde_N, α_tilde_N) = (0, 0, 3)`, repaired
`SatisfiesApproxTerminalLP` holds with `twoStatePrecomputedMultiplier` and yields a valid
`SatisfiesOnlineTerminalLP` witness, whereas at `α_N = 0` (`0 ≤ α_N ≤ α_tilde_N = 3`),
`SatisfiesLiteralApproxTerminalLP` is infeasible for every precomputed family `Λ_k` and every base
matrix `Λ_tilde_base`. -/
theorem twoState_erratum_literalApproxTerminalLP :
    SatisfiesApproxTerminalLP twoStateSystem twoStatePolytope twoStateGain (by decide)
      twoStateSystem.h_θ 0 0 3 twoStatePrecomputedMultiplier 0 ∧
    SatisfiesOnlineTerminalLP twoStateSystem twoStatePolytope twoStateGain
      twoStateSystem.h_θ 0 0 3 (fun j ↦ (3 : ℝ) • twoStatePrecomputedMultiplier j) ∧
    ∀ (Λ_k : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (Λ_tilde_base : Matrix (Fin 4) (Fin 4) ℝ),
      ¬ SatisfiesLiteralApproxTerminalLP twoStateSystem twoStatePolytope twoStateGain (by decide)
        twoStateSystem.h_θ 0 0 0 Λ_k Λ_tilde_base := by
  have hopt9 : twoStateSystem.F *ᵥ 0 + twoStateSystem.G *ᵥ 0 +
      (3 : ℝ) • supportFBar twoStateSystem twoStatePolytope twoStateGain ≤ 1 := fun i ↦ by
    have hf := supportFBar_le_maxSupportFBar twoStateSystem twoStatePolytope twoStateGain i
    rw [maxSupportFBar_twoState] at hf
    simp only [Matrix.mulVec_zero, add_zero, zero_add, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
    linarith
  have honline := approxTerminalLP_implies_onlineTerminalLP (by norm_num : (0 : ℝ) ≤ 3) hopt9
    twoStatePrecomputedMultiplier_isPrecomputedVertexMultiplier
    twoState_satisfiesApproxTerminalLP_origin
  simp only [zero_add] at honline
  refine ⟨twoState_satisfiesApproxTerminalLP_origin, honline, fun Λ_k Λ_tilde_base hlit ↦ ?_⟩
  rcases satisfiesLiteralApproxTerminalLP_iff.mp hlit with ⟨hnn, _, hineq⟩
  have hbase_nn : ∀ c : Fin 4, 0 ≤ Λ_tilde_base 0 c := fun c ↦ by
    have hc := hnn 0 c; simpa using hc
  have hmul_nn : 0 ≤ (Λ_tilde_base *ᵥ twoStateSystem.h_θ) 0 := by
    rw [twoStateSystem_h_θ_eq]
    change 0 ≤ ∑ c : Fin 4, Λ_tilde_base 0 c * (![1, 1, 1, 1] : Fin 4 → ℝ) c
    refine Finset.sum_nonneg fun c _ ↦ mul_nonneg (hbase_nn c) ?_
    fin_cases c <;> simp
  have hr0 := hineq 0
  rw [stackedTubeVec_zero_zero_zero] at hr0
  simp only [zero_smul, add_zero, Matrix.mulVec_zero, sub_zero, Pi.neg_apply,
    supportWBar_twoState 0] at hr0
  linarith

/-- Literal stagewise predicted-tube approximation replacing the stage stacked vector with a
horizon-end stacked vector `e_hat_N` in the multiplier equality. -/
def SatisfiesLiteralApproxPredictedStep {n m p n_y n_θ n_w n_c n_x q : ℕ}
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (hq : 0 < q) {N : ℕ} (s : ℕ)
    (x_k : Fin n → ℝ) (h_θ_k : Fin n_θ → ℝ) (θ_bar_k : Fin p → ℝ)
    (x_bar : Fin (N + 1) → Fin n → ℝ) (v : Fin N → Fin m → ℝ)
    (z_hat_cur z_hat_next x_bar_cur : Fin n → ℝ) (α_hat_cur α_hat_next : ℝ) (v_cur : Fin m → ℝ)
    (e_hat_N : (Fin n ⊕ Fin n) ⊕ Fin m → ℝ)
    (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) (Λ_hat_base : Matrix (Fin n_x) (Fin n_θ) ℝ)
    (Λ_hat_delta : Matrix (Fin n_x) (Fin s × Fin n_w) ℝ) : Prop :=
  (∀ r c, 0 ≤ Λ_hat_base r c + α_hat_cur * minVertexMultiplier hq Λ_k r c) ∧
    (∀ r c, 0 ≤ Λ_hat_delta r c) ∧
    Matrix.fromCols Λ_hat_base Λ_hat_delta * predictedParamMat sys K θ_bar_k x_k x_bar v s =
      X0.H_x * coupledRegressorMat sys K e_hat_N ∧
    Matrix.fromCols Λ_hat_base Λ_hat_delta *ᵥ
        predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v s +
      α_hat_cur • maxVertexBound sys X0 K hq h_θ_k Λ_k +
      X0.H_x *ᵥ (coupledNominalMat sys K *ᵥ stackedTubeVec z_hat_cur x_bar_cur v_cur) -
      X0.H_x *ᵥ z_hat_next - α_hat_next • 1 ≤ -supportWBar sys X0

lemma satisfiesLiteralApproxPredictedStep_def {n m p n_y n_θ n_w n_c n_x q : ℕ}
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (hq : 0 < q) {N : ℕ} (s : ℕ)
    (x_k : Fin n → ℝ) (h_θ_k : Fin n_θ → ℝ) (θ_bar_k : Fin p → ℝ)
    (x_bar : Fin (N + 1) → Fin n → ℝ) (v : Fin N → Fin m → ℝ)
    (z_hat_cur z_hat_next x_bar_cur : Fin n → ℝ) (α_hat_cur α_hat_next : ℝ) (v_cur : Fin m → ℝ)
    (e_hat_N : (Fin n ⊕ Fin n) ⊕ Fin m → ℝ)
    (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) (Λ_hat_base : Matrix (Fin n_x) (Fin n_θ) ℝ)
    (Λ_hat_delta : Matrix (Fin n_x) (Fin s × Fin n_w) ℝ) :
    SatisfiesLiteralApproxPredictedStep sys X0 K hq s x_k h_θ_k θ_bar_k x_bar v z_hat_cur
        z_hat_next x_bar_cur α_hat_cur α_hat_next v_cur e_hat_N Λ_k Λ_hat_base Λ_hat_delta =
      ((∀ r c, 0 ≤ Λ_hat_base r c + α_hat_cur * minVertexMultiplier hq Λ_k r c) ∧
        (∀ r c, 0 ≤ Λ_hat_delta r c) ∧
        Matrix.fromCols Λ_hat_base Λ_hat_delta * predictedParamMat sys K θ_bar_k x_k x_bar v s =
          X0.H_x * coupledRegressorMat sys K e_hat_N ∧
        Matrix.fromCols Λ_hat_base Λ_hat_delta *ᵥ
            predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v s +
          α_hat_cur • maxVertexBound sys X0 K hq h_θ_k Λ_k +
          X0.H_x *ᵥ (coupledNominalMat sys K *ᵥ stackedTubeVec z_hat_cur x_bar_cur v_cur) -
          X0.H_x *ᵥ z_hat_next - α_hat_next • 1 ≤ -supportWBar sys X0) := rfl

@[simp, grind =] lemma satisfiesLiteralApproxPredictedStep_iff
    {n m p n_y n_θ n_w n_c n_x q N s : ℕ}
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {hq : 0 < q} {x_k : Fin n → ℝ}
    {h_θ_k : Fin n_θ → ℝ} {θ_bar_k : Fin p → ℝ} {x_bar : Fin (N + 1) → Fin n → ℝ}
    {v : Fin N → Fin m → ℝ} {z_hat_cur z_hat_next x_bar_cur : Fin n → ℝ}
    {α_hat_cur α_hat_next : ℝ} {v_cur : Fin m → ℝ}
    {e_hat_N : (Fin n ⊕ Fin n) ⊕ Fin m → ℝ}
    {Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ} {Λ_hat_base : Matrix (Fin n_x) (Fin n_θ) ℝ}
    {Λ_hat_delta : Matrix (Fin n_x) (Fin s × Fin n_w) ℝ} :
    SatisfiesLiteralApproxPredictedStep sys X0 K hq s x_k h_θ_k θ_bar_k x_bar v z_hat_cur
        z_hat_next x_bar_cur α_hat_cur α_hat_next v_cur e_hat_N Λ_k Λ_hat_base Λ_hat_delta ↔
      (∀ r c, 0 ≤ Λ_hat_base r c + α_hat_cur * minVertexMultiplier hq Λ_k r c) ∧
        (∀ r c, 0 ≤ Λ_hat_delta r c) ∧
        Matrix.fromCols Λ_hat_base Λ_hat_delta * predictedParamMat sys K θ_bar_k x_k x_bar v s =
          X0.H_x * coupledRegressorMat sys K e_hat_N ∧
        Matrix.fromCols Λ_hat_base Λ_hat_delta *ᵥ
            predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v s +
          α_hat_cur • maxVertexBound sys X0 K hq h_θ_k Λ_k +
          X0.H_x *ᵥ (coupledNominalMat sys K *ᵥ stackedTubeVec z_hat_cur x_bar_cur v_cur) -
          X0.H_x *ᵥ z_hat_next - α_hat_next • 1 ≤ -supportWBar sys X0 := Iff.rfl

/-- **Separation of `SatisfiesApproxPredictedStep` from `SatisfiesLiteralApproxPredictedStep` on
`twoStateSystem`**: at stage `s = 0` (`N = 2`) with `z_hat_0 = x_bar_0 = ![1, 0], v_0 = 0,
α_hat_0 = 0, z_hat_1 = ![17 / 20, 1 / 5]` and horizon-end vector `e_hat_N = stackedTubeVec 0 0 0`,
(a) `SatisfiesLiteralApproxPredictedStep` holds with `α_hat_1 = 1 / 10` and zero multipliers, yet
both the vertex multiplier equality and semantic predicted-tube inclusion fail for
`θ = ![1, 0] ∈ predictedParamSet ... 0` and `w = ![1 / 10, 0] ∈ disturbanceSet`; whereas
(b) repaired `SatisfiesApproxPredictedStep` holds at `α_hat_1 = 1 / 5`. -/
theorem twoState_erratum_literalApproxPredictedStep :
    let x_bar : Fin 3 → Fin 2 → ℝ := fun l ↦ if l = 0 then ![1, 0] else 0
    SatisfiesLiteralApproxPredictedStep twoStateSystem twoStatePolytope twoStateGain (by decide)
      (N := 2) 0 ![1, 0] twoStateSystem.h_θ twoStateInitialThetaBar x_bar 0 ![1, 0]
      ![17 / 20, 1 / 5] ![1, 0] 0 (1 / 10) 0 (stackedTubeVec 0 0 0)
      twoStatePrecomputedMultiplier 0 0 ∧
    twoStatePolytope.H_x * predTubeRegressorVertex twoStateSystem twoStatePolytope twoStateGain
        ![1, 0] ![1, 0] 0 0 0 ≠
      Matrix.fromCols (0 + (0 : ℝ) • twoStatePrecomputedMultiplier 0) 0 *
        predictedParamMat twoStateSystem twoStateGain twoStateInitialThetaBar ![1, 0] x_bar 0 0 ∧
    (![1, 0] ∈ predictedParamSet twoStateSystem twoStateSystem.h_θ twoStateGain
        twoStateInitialThetaBar ![1, 0] x_bar 0 0 ∧
      ![1 / 10, 0] ∈ twoStateSystem.disturbanceSet ∧
      ![1, 0] ∈ twoStatePolytope.homotheticSet ![1, 0] 0 ∧
      twoStateSystem.step ![1, 0] ![1, 0] (affineControlLaw twoStateGain ![1, 0] 0 ![1, 0])
          ![1 / 10, 0] ∉
        twoStatePolytope.homotheticSet ![17 / 20, 1 / 5] (1 / 10)) ∧
    (∃ Λ_hat_base : Matrix (Fin 4) (Fin 4) ℝ,
      SatisfiesApproxPredictedStep twoStateSystem twoStatePolytope twoStateGain (by decide)
        (N := 2) 0 ![1, 0] twoStateSystem.h_θ twoStateInitialThetaBar x_bar 0 ![1, 0]
        ![17 / 20, 1 / 5] ![1, 0] 0 (1 / 5) 0 twoStatePrecomputedMultiplier Λ_hat_base 0) := by
  intro x_bar
  have hvtx0 : tubeVertex twoStatePolytope ![1, 0] 0 0 = ![1, 0] := by
    rw [tubeVertex_def, zero_smul, add_zero]
  have hu0 : tubeInputVertex twoStatePolytope twoStateGain ![1, 0] ![1, 0] 0 0 0 = 0 := by
    rw [tubeInputVertex_def, hvtx0, affineControlLaw_apply, sub_self, Matrix.mulVec_zero, add_zero]
  have hnom_diff : coupledNominalMat twoStateSystem twoStateGain *ᵥ
      stackedTubeVec ![1, 0] ![1, 0] 0 - ![17 / 20, 1 / 5] = 0 := by
    have hres := tubeResidualVertex_eq_coupledNominalMat_sub_add twoStateSystem twoStatePolytope
      twoStateGain ![1, 0] ![17 / 20, 1 / 5] ![1, 0] 0 0 0
    rw [zero_smul, add_zero] at hres
    rw [← hres, tubeResidualVertex_def, hvtx0, hu0, twoStateSystem.nominalResidual_def,
      Matrix.mulVec_zero, add_zero]
    ext c; fin_cases c <;> simp [twoStateSystem_def]
  have hnom_eq : coupledNominalMat twoStateSystem twoStateGain *ᵥ
      stackedTubeVec ![1, 0] ![1, 0] 0 = ![17 / 20, 1 / 5] := sub_eq_zero.mp hnom_diff
  have hreg_eq : coupledRegressorMat twoStateSystem twoStateGain
      (stackedTubeVec ![1, 0] ![1, 0] 0) =
      twoStateSystem.regressorMat ![1, 0] 0 := by
    have hreg := tubeRegressorVertex_eq_coupledRegressorMat_add twoStateSystem twoStatePolytope
      twoStateGain ![1, 0] ![1, 0] 0 0 0
    rw [zero_smul, add_zero, tubeRegressorVertex_def, hvtx0, hu0] at hreg
    exact hreg.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [satisfiesLiteralApproxPredictedStep_iff]
    refine ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, ?_, ?_⟩
    · rw [stackedTubeVec_zero_zero_zero]
      ext r c
      simp [Matrix.mul_apply, coupledRegressorMat_apply]
    · have hzero_fromCols : Matrix.fromCols (0 : Matrix (Fin 4) (Fin 4) ℝ)
          (0 : Matrix (Fin 4) (Fin 0 × Fin 4) ℝ) *ᵥ
          predictedParamRhs twoStateSystem twoStateSystem.h_θ twoStateGain
            twoStateInitialThetaBar ![1, 0] x_bar 0 0 = 0 := by
        ext r'; simp [Matrix.mulVec, dotProduct]
      rw [hzero_fromCols, hnom_eq, zero_smul, add_zero, zero_add, sub_self, zero_sub]
      intro r
      rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, Pi.neg_apply,
        supportWBar_twoState r]
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    have hlhs : (twoStatePolytope.H_x * predTubeRegressorVertex twoStateSystem twoStatePolytope
        twoStateGain ![1, 0] ![1, 0] 0 0 0) 0 0 = 1 / 10 := by
      simp [predTubeRegressorVertex_apply, predTubeVertex_apply, predTubeInputVertex_apply,
        twoStatePolytope_def, twoStateSystem_def, box2Normal_def, Matrix.mul_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
    have hrhs : (Matrix.fromCols
        ((0 : Matrix (Fin 4) (Fin 4) ℝ) + (0 : ℝ) • twoStatePrecomputedMultiplier 0)
        (0 : Matrix (Fin 4) (Fin 0 × Fin 4) ℝ) *
        predictedParamMat twoStateSystem twoStateGain twoStateInitialThetaBar ![1, 0] x_bar 0 0)
        0 0 = 0 := by
      rw [zero_smul, add_zero]
      simp [Matrix.mul_apply]
    rw [hlhs, hrhs] at h00; norm_num at h00
  · refine ⟨?_, ?_, twoStatePolytope.center_mem_homotheticSet _ _, fun hmem ↦ ?_⟩
    · rw [predictedParamSet_zero]
      exact mem_twoStateSystem_paramSet_iff.mpr (by simp)
    · exact mem_twoStateSystem_disturbanceSet_iff.mpr (by simp)
    · rw [twoStatePolytope.mem_homotheticSet_iff_halfspace twoStatePolytope_isValidPolytope
        (by norm_num), twoStatePolytope_H_x_eq_box2Normal] at hmem
      have hr0 := hmem 0
      rw [box2Normal_mulVec_apply] at hr0
      have hstep0 : (twoStateSystem.step ![1, 0] ![1, 0]
          (affineControlLaw twoStateGain ![1, 0] 0 ![1, 0]) ![1 / 10, 0]) 0 = 21 / 20 := by
        rw [affineControlLaw_apply, sub_self, Matrix.mulVec_zero, add_zero, twoStateSystem.step_def]
        obtain ⟨hs0, _⟩ := twoState_stateMat_mulVec_entry ![1, 0] ![1, 0]
        simp only [Matrix.mulVec_zero, add_zero, Pi.add_apply, hs0]
        simp; norm_num
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
        Matrix.cons_val_zero, hstep0] at hr0
      norm_num at hr0
  · let Λ_base : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun r c ↦ if (r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 1) then (1 / 10 : ℝ) else 0
    have hfrom_mul : Matrix.fromCols Λ_base (0 : Matrix (Fin 4) (Fin 0 × Fin 4) ℝ) *
        predictedParamMat twoStateSystem twoStateGain twoStateInitialThetaBar ![1, 0] x_bar 0 0 =
        Λ_base * twoStateSystem.H_θ := by
      rw [predictedParamMat_def, Matrix.fromCols_mul_fromRows, Matrix.zero_mul, add_zero]
    have hfrom_mulVec : Matrix.fromCols Λ_base (0 : Matrix (Fin 4) (Fin 0 × Fin 4) ℝ) *ᵥ
        predictedParamRhs twoStateSystem twoStateSystem.h_θ twoStateGain twoStateInitialThetaBar
          ![1, 0] x_bar 0 0 = Λ_base *ᵥ twoStateSystem.h_θ := by
      rw [predictedParamRhs_def, Matrix.fromCols_mulVec, Sum.elim_comp_inl, Matrix.zero_mulVec,
        add_zero]
    refine ⟨Λ_base, ?_⟩
    rw [satisfiesApproxPredictedStep_iff]
    refine ⟨fun r c ↦ ?_, fun _ _ ↦ by simp, ?_, ?_⟩
    · simp only [zero_mul, add_zero, Λ_base, Matrix.of_apply]
      split_ifs <;> norm_num
    · rw [hfrom_mul, hreg_eq, twoStateSystem_H_θ_eq_box2Normal, twoStatePolytope_H_x_eq_box2Normal]
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [Λ_base, Matrix.mul_apply, Fin.sum_univ_two, box2Normal_def,
          UncertainLinearSystem.regressorMat_apply, twoStateSystem_def, Matrix.mulVec, dotProduct]
    · rw [hfrom_mulVec, hnom_eq, zero_smul, add_zero, add_sub_cancel_right, twoStateSystem_h_θ_eq]
      intro r
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, Pi.neg_apply,
        supportWBar_twoState r]
      fin_cases r <;> simp [Λ_base, Matrix.mulVec, dotProduct] <;> norm_num

end TwoStateSectionIVErrata

end Papers.arxiv_2202_02351
