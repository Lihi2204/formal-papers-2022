module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruigang Wang, Armaghan Zafar, Ian R.
   Manchester, "Model Predictive Control of Spreading Processes via Sparse Resource Allocation",
   arXiv:2210.15798v1, https://arxiv.org/abs/2210.15798. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15798.RelaxedOcp
public import Papers.arxiv_2210_15798.SpectralResolvent

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Loop Recursive Feasibility and Asymptotic Stability of Sparse MPC

This module formalizes closed-loop MPC execution, recursive feasibility, and Theorem 9
(`theory.tex:62, 88-95`, `proof.tex:160-206`) of Wang, Zafar, and Manchester
(`arXiv:2210.15798v1`):

## Main declarations
- `initial_relaxedOcp_feasible`: feasibility of Eq. (12) at `k = 0` via the stationary resolvent
  priority vector `C (I - \alpha A_{\mathrm{prev}})^{-1}`.
- `recursive_feasibility_step`: one-step shifted schedule preserving `IsRelaxedOcpFeasible`.
- `ClosedLoopMpcRun`, `IsClosedLoopMpcRun`: closed-loop receding-horizon MPC rollout.
- `closedLoopMpcRun_mem_unitCube_and_admissible`: invariance of `[0, 1]^ι` and admissibility of
  closed-loop applied rates at every time step `k \in \mathbb{N}`.
- `opt_p0_le_resolvent`, `opt_p1_le_p0`: componentwise upper and monotonicity bounds on the
  optimal priority vectors.
- `closedLoop_cumulative_cost_eq`, `gammaM`, `stabilizationStep`,
  `gammaM_nonneg_and_le_resourceCost`, `gammaM_le_of_isGammaMEcpFeasible`, `gammaM_eq_sInf_ecp`,
  `stabilizationStep_le_ceil_resourceCost`, `closedLoop_eq_low_of_ge`,
  `closedLoop_mem_stabilizingSet_of_ge`: cumulative resource telescoping, `\Gamma_M` bounds and
  exact ECP infimum characterization, finite-time arrival at `(\underline{\beta},
  \overline{\delta})`, and entry into `\mathcal{A}`.
- `resolvent_row_le_of_bellman_le`, `closedLoop_p0_eq_resolvent_of_eq_low`,
  `closedLoop_lyapunov_decrease_of_stabilizing`: Bellman-inequality resolvent lower bound,
  stationary resolvent identification at `(\underline{\beta}, \overline{\delta})`, one-step
  strict decrease of `\bar{R}_\epsilon`, and discrete Lyapunov inequality for `\bar{R}` inside
  `\mathcal{A}`.
- `thm1_recursive_feasibility_and_stability`: Theorem 9, establishing
  recursive feasibility at all `k`, arrival at `(\underline{\beta}, \overline{\delta}) \in
  \mathcal{A}` for `k \ge \lceil \Gamma(\overline{A}, \underline{A}) / \overline{\Gamma} \rceil`,
  and unconditional strict decrease of both `\bar{R}_\epsilon` and `riskBound` (`\bar{R}`).

## Source correspondence
- `theory.tex` (Section III-B, lines 62, 88--95, and Section III-C, lines 127--144).
- `proof.tex` (Section IV, lines 160--206).

## Formalization Notes
- In `theory.tex:89` and `proof.tex:200-201`, the Lyapunov step compares `\bar{R}(x(k))` with
  `\bar{R}(x(k+1))` using the optimal solution of the `\epsilon`-regularized objective
  `\bar{R}_\epsilon(p, x) = p(0) x + \epsilon \sum_i p_i(0)` (Eq. (12)). For arbitrary steps
  inside `\mathcal{A}`, `\bar{R}_\epsilon` decreases strictly unconditionally while `\bar{R}`
  decreases strictly whenever `\sum_i p^*_i(0|k+1) \le \sum_i p^*_i(0|k)`
  (`closedLoop_lyapunov_decrease_of_stabilizing`, `Papers/arxiv_2210_15798/Errata.lean`).
  Once `k \ge \lceil \Gamma(\overline{A}, \underline{A}) / \overline{\Gamma} \rceil`, the
  applied rates lock at `(\underline{\beta}, \overline{\delta})` (`closedLoop_eq_low_of_ge`)
  for both `k` and `k + 1`, so `p^*(0|k) = C (I - \alpha \underline{A})^{-1}`
  (`closedLoop_p0_eq_resolvent_of_eq_low`), yielding unconditional strict decrease of both
  `\bar{R}_\epsilon` and `riskBound` in `thm1_recursive_feasibility_and_stability`.
- In `theory.tex:89` and `proof.tex:194`, exceeding `\Gamma_M = \inf_{A \in \mathcal{A}}
  \Gamma(\overline{A}, A)` alone does not imply `A^*(0|k) \in \mathcal{A}` or decrease of
  `\bar{R}` (`erratum3_thm1_riskBound_increases_at_K`), whereas reaching
  `K = \lceil \Gamma(\overline{A}, \underline{A}) / \overline{\Gamma} \rceil` guarantees
  `A^*(0|k) = \underline{A} \in \mathcal{A}` for all `k \ge K` (`closedLoop_eq_low_of_ge`,
  `closedLoop_mem_stabilizingSet_of_ge`).
- `gammaM_eq_sInf_ecp` characterizes `\Gamma_M` as the infimum of the ECP objective
  (`theory.tex:128-136`) over all `\epsilon_2 > 0`, while `gammaM_le_of_isGammaMEcpFeasible`
  upper-bounds `\Gamma_M` at any fixed `\epsilon_2 > 0`; `closedLoop_eq_low_of_ge`,
  `closedLoop_mem_stabilizingSet_of_ge`, and `thm1_recursive_feasibility_and_stability` assume
  only nonnegative resource weights `0 ≤ W i j` on `{i = j} ∪ E`.
-/

public section

namespace Papers.arxiv_2210_15798

open scoped Matrix

section RecursiveFeasibility

variable {ι : Type*} [Fintype ι]

/-- Initial feasibility of the relaxed OCP (Eq. (12), `proof.tex:162`) at `k = 0`: the constant
control schedule `(\beta_{\mathrm{prev}}, \delta_{\mathrm{prev}})` together with the stationary
priority vector `p(\ell) = C (I - \alpha A_{\mathrm{prev}})^{-1}` is `IsRelaxedOcpFeasible`. -/
theorem initial_relaxedOcp_feasible {E : Finset (ι × ι)}
    (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {W : ι → ι → ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {α Γ_bar : ℝ} (hα : 0 ≤ α) (hΓ : 0 ≤ Γ_bar)
    (hasmp1 : SatisfiesAssumption1 E h β_high δ_low α) {L : ℕ} (hL : 1 ≤ L)
    {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev) :
    ∃ (p : ℕ → ι → ℝ) (β_plan : ℕ → ι → ι → ℝ) (δ_plan : ℕ → ι → ℝ),
      IsRelaxedOcpFeasible E h W Δ_bar β_low δ_high c α Γ_bar L
        β_prev δ_prev p β_plan δ_plan := by
  classical
  let A_prev := sysMatrix E h β_prev δ_prev
  let M_prev := α • A_prev
  let R_prev := (1 - M_prev)⁻¹
  let p₀ : ι → ℝ := fun j ↦ ∑ i : ι, c i * R_prev i j
  have hM_nn : EntrywiseLe 0 M_prev := fun r s ↦ mul_nonneg hα (sysMatrix_nonneg hb hprev r s)
  have hr := realSpectralRadius_smul_sysMatrix_lt_one hE hb hα hasmp1 hprev
  have hR_nn : EntrywiseLe 0 R_prev := inv_one_sub_smul_nonneg hE hb hα hasmp1 hprev
  refine ⟨fun _ ↦ p₀, fun _ ↦ β_prev, fun _ ↦ δ_prev, ?_, ?_⟩
  · refine ⟨fun ℓ _ i j hij ↦ hprev.2.1 i j hij, fun ℓ _ e he ↦ ?_, fun ℓ _ i ↦ ?_, fun ℓ _ ↦ ?_⟩
    · split_ifs <;> exact ⟨le_rfl, (hprev.1 e he).1⟩
    · split_ifs <;> exact ⟨le_rfl, (hprev.2.2 i).2⟩
    · split_ifs
      · rw [resourceCost_self E W (fun e he ↦ lt_of_lt_of_le (hb.2.1 e he).1 (hprev.1 e he).1)
          (fun i ↦ lt_of_le_of_lt (hprev.2.2 i).2 (hb.2.2.2.1 i).2.2.1)]
        exact hΓ
      · rw [resourceCost_self E W (fun e he ↦ lt_of_lt_of_le (hb.2.1 e he).1 (hprev.1 e he).1)
          (fun i ↦ lt_of_le_of_lt (hprev.2.2 i).2 (hb.2.2.2.1 i).2.2.1)]
        exact hΓ
  · refine ⟨hL, fun _ _ i ↦ Finset.sum_nonneg fun m _ ↦ mul_nonneg (hc m) (hR_nn m i),
      fun _ _ j ↦ ?_, rfl⟩
    have hmulR : R_prev * (1 - M_prev) = 1 := by
      rw [show R_prev = neumannSeries M_prev from inv_one_sub_eq_neumannSeries hM_nn hr]
      exact neumannSeries_mul_one_sub hM_nn hr
    have hbell_eq : c j + α * ∑ i : ι, p₀ i * A_prev i j = p₀ j := by
      have h1 (m : ι) := congr_fun (congr_fun hmulR m) j
      have hsum : (∑ m : ι, c m * (1 : Matrix ι ι ℝ) m j) =
          ∑ m : ι, c m * ((R_prev * (1 - M_prev)) m j) :=
        Finset.sum_congr rfl fun m _ ↦ by rw [h1 m]
      simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, Matrix.sub_apply, M_prev,
        Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at hsum
      have hrearr : α * ∑ i : ι, p₀ i * A_prev i j =
          ∑ m : ι, ∑ i : ι, c m * (R_prev m i * (α * A_prev i j)) := by
        dsimp only [p₀]
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      dsimp only [p₀] at hrearr ⊢
      linarith
    exact hbell_eq.le

/-- **One-step recursive feasibility shift** (`proof.tex:164-179`): if `(p, \beta, \delta)` is
`IsRelaxedOcpFeasible` at step `k`, then the one-step shifted candidate
`(\tilde{p}, \tilde{\beta}, \tilde{\delta})` with `\tilde{A}(\ell) = A(\ell+1)` (`\ell \le L-2`),
`\tilde{A}(L-1) = A(L-1)`, and `\tilde{p}(\ell) = p(\ell+1)` (`\ell \le L-2`),
`\tilde{p}(L-1) = p(L-1)` is `IsRelaxedOcpFeasible` at step `k+1` starting from `(β 0, δ 0)`. -/
theorem recursive_feasibility_step {E : Finset (ι × ι)}
    {h : ℝ} {W : ι → ι → ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} {α Γ_bar : ℝ} (hΓ : 0 ≤ Γ_bar) {L : ℕ}
    {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev)
    {p : ℕ → ι → ℝ} {β_plan : ℕ → ι → ι → ℝ} {δ_plan : ℕ → ι → ℝ}
    (hfeas : IsRelaxedOcpFeasible E h W Δ_bar β_low δ_high c α Γ_bar L
      β_prev δ_prev p β_plan δ_plan) :
    let β_shift : ℕ → ι → ι → ℝ := fun ℓ ↦ if ℓ + 1 < L then β_plan (ℓ + 1) else β_plan (L - 1)
    let δ_shift : ℕ → ι → ℝ := fun ℓ ↦ if ℓ + 1 < L then δ_plan (ℓ + 1) else δ_plan (L - 1)
    let p_shift : ℕ → ι → ℝ := fun ℓ ↦ if ℓ + 1 ≤ L then p (ℓ + 1) else p L
    IsRelaxedOcpFeasible E h W Δ_bar β_low δ_high c α Γ_bar L
      (β_plan 0) (δ_plan 0) p_shift β_shift δ_shift := by
  dsimp only
  rcases hfeas with ⟨hocp, hbell⟩
  have h1L : 1 ≤ L := hbell.1
  have hadm := (isOcpFeasible_admissible hprev hocp).1
  have hidx_adm : ∀ ℓ : ℕ, IsAdmissibleRate E β_low β_high δ_low δ_high
      (if ℓ + 1 < L then β_plan (ℓ + 1) else β_plan (L - 1))
      (if ℓ + 1 < L then δ_plan (ℓ + 1) else δ_plan (L - 1)) := fun ℓ ↦ by
    split_ifs with hlt
    · exact hadm (ℓ + 1) hlt
    · exact hadm (L - 1) (Nat.sub_lt h1L zero_lt_one)
  refine ⟨⟨fun ℓ _ i j hij ↦ (hidx_adm ℓ).2.1 i j hij, fun ℓ hℓ e he ↦ ?_,
      fun ℓ hℓ i ↦ ?_, fun ℓ hℓ ↦ ?_⟩, ?_⟩
  · refine ⟨?_, ((hidx_adm ℓ).1 e he).1⟩
    by_cases h0 : ℓ = 0
    · subst h0; simp only [↓reduceIte, zero_add]
      split_ifs with h1lt
      · simpa using (hocp.2.1 1 h1lt e he).1
      · have hL1 : L - 1 = 0 := by omega
        rw [hL1]
    · have hsub : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
      simp only [h0, ↓reduceIte, hsub,
        ite_eq_left_iff.mpr (fun hn ↦ absurd hℓ hn)]
      split_ifs with h1lt
      · have hstep := (hocp.2.1 (ℓ + 1) h1lt e he).1
        rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn (Nat.succ_ne_zero ℓ)),
          Nat.add_sub_cancel] at hstep
        exact hstep
      · have heq : ℓ = L - 1 := by omega
        rw [heq]
  · refine ⟨?_, ((hidx_adm ℓ).2.2 i).2⟩
    by_cases h0 : ℓ = 0
    · subst h0; simp only [↓reduceIte, zero_add]
      split_ifs with h1lt
      · simpa using (hocp.2.2.1 1 h1lt i).1
      · have hL1 : L - 1 = 0 := by omega
        rw [hL1]
    · have hsub : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
      simp only [h0, ↓reduceIte, hsub,
        ite_eq_left_iff.mpr (fun hn ↦ absurd hℓ hn)]
      split_ifs with h1lt
      · have hstep := (hocp.2.2.1 (ℓ + 1) h1lt i).1
        rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn (Nat.succ_ne_zero ℓ)),
          Nat.add_sub_cancel] at hstep
        exact hstep
      · have heq : ℓ = L - 1 := by omega
        rw [heq]
  · by_cases h0 : ℓ = 0
    · subst h0; simp only [↓reduceIte, zero_add]
      split_ifs with h1lt
      · simpa using hocp.2.2.2 1 h1lt
      · have hL1 : L - 1 = 0 := by omega
        rw [hL1, resourceCost_self E W
          (fun e he ↦ lt_of_lt_of_le (hb.2.1 e he).1 ((hadm 0 h1L).1 e he).1)
          (fun i ↦ lt_of_le_of_lt ((hadm 0 h1L).2.2 i).2 (hb.2.2.2.1 i).2.2.1)]
        exact hΓ
    · have hsub : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
      simp only [h0, ↓reduceIte, hsub,
        ite_eq_left_iff.mpr (fun hn ↦ absurd hℓ hn)]
      split_ifs with h1lt
      · have hstep := hocp.2.2.2 (ℓ + 1) h1lt
        rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn (Nat.succ_ne_zero ℓ)),
          Nat.add_sub_cancel] at hstep
        exact hstep
      · have heq : ℓ = L - 1 := by omega
        rw [heq, resourceCost_self E W
          (fun e he ↦ lt_of_lt_of_le (hb.2.1 e he).1
            ((hadm (L - 1) (Nat.sub_lt h1L zero_lt_one)).1 e he).1)
          (fun i ↦ lt_of_le_of_lt ((hadm (L - 1) (Nat.sub_lt h1L zero_lt_one)).2.2 i).2
            (hb.2.2.2.1 i).2.2.1)]
        exact hΓ
  · refine ⟨h1L, fun ℓ _ i ↦ ?_, fun ℓ hℓ j ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hle
      · exact hbell.2.1 (ℓ + 1) hle i
      · exact hbell.2.1 L le_rfl i
    · dsimp only
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd (Nat.succ_le_of_lt hℓ) hnot)]
      by_cases h1lt : ℓ + 1 < L
      · simp only [ite_eq_left_iff.mpr (fun hnot ↦ absurd (Nat.succ_le_of_lt h1lt) hnot),
          ite_eq_left_iff.mpr (fun hnot ↦ absurd h1lt hnot)]
        exact hbell.2.2.1 (ℓ + 1) h1lt j
      · have heq : ℓ = L - 1 := by omega
        subst heq
        rw [Nat.sub_add_cancel h1L,
          ite_eq_right_iff.mpr (fun hle ↦ by omega),
          ite_eq_right_iff.mpr (fun hlt ↦ by omega),
          ite_eq_right_iff.mpr (fun hlt ↦ by omega),
          hbell.2.2.2]
        have hbell_last := hbell.2.2.1 (L - 1) (Nat.sub_lt h1L zero_lt_one) j
        rw [Nat.sub_add_cancel h1L, hbell.2.2.2] at hbell_last
        exact hbell_last
    · dsimp only
      rw [ite_eq_right_iff.mpr (fun hle ↦ by omega),
        ite_eq_left_iff.mpr (fun hnot ↦ absurd (by omega : L - 1 + 1 ≤ L) hnot),
        Nat.sub_add_cancel h1L]

/-- Bundled state and receding-horizon plan trajectories for a closed-loop MPC execution
(`theory.tex:62`). -/
structure ClosedLoopMpcRun (ι : Type*) where
  /-- Closed-loop infection state `x(k)` at time step `k`. -/
  x : ℕ → ι → ℝ
  /-- Receding-horizon priority sequence `p(·|k)` solved at time step `k`. -/
  p : ℕ → ℕ → ι → ℝ
  /-- Receding-horizon transmission rate plan `\beta(·|k)` solved at time step `k`. -/
  β : ℕ → ℕ → ι → ι → ℝ
  /-- Receding-horizon recovery rate plan `\delta(·|k)` solved at time step `k`. -/
  δ : ℕ → ℕ → ι → ℝ

attribute [nolint defsWithUnderscore]
  ClosedLoopMpcRun.x ClosedLoopMpcRun.p ClosedLoopMpcRun.β ClosedLoopMpcRun.δ

/-- Closed-loop MPC rollout predicate (`theory.tex:62`): at each step `k`, `(p(·|k), \beta(·|k),
\delta(·|k))` solves the relaxed OCP Eq. (12) given `x(k)` and previous rates
`(β(0|k-1), δ(0|k-1))`, and the first-step rates `(β(0|k), δ(0|k))` advance `x(k)` to `x(k+1)`
via `nlStep`. -/
@[nolint defsWithUnderscore]
def IsClosedLoopMpcRun (E : Finset (ι × ι)) (h : ℝ) (W : ι → ι → ℝ)
    (Δ_bar : ι → ℝ) (β_low : ι → ι → ℝ) (δ_high : ι → ℝ) (c : ι → ℝ) (α ε Γ_bar : ℝ) (L : ℕ)
    (β_init : ι → ι → ℝ) (δ_init : ι → ℝ) (x₀ : ι → ℝ) (run : ClosedLoopMpcRun ι) : Prop :=
  run.x 0 = x₀ ∧
  (∀ k : ℕ, run.x (k + 1) = nlStep E h (run.β k 0) (run.δ k 0) (run.x k)) ∧
  (∀ k : ℕ, IsRelaxedOcpOptimal E h W Δ_bar β_low δ_high c α ε Γ_bar L
    (if k = 0 then β_init else run.β (k - 1) 0)
    (if k = 0 then δ_init else run.δ (k - 1) 0)
    (run.x k) (run.p k) (run.β k) (run.δ k))

/-- Definitional characterization of `IsClosedLoopMpcRun`. -/
lemma isClosedLoopMpcRun_iff (E : Finset (ι × ι)) (h : ℝ) (W : ι → ι → ℝ)
    (Δ_bar : ι → ℝ) (β_low : ι → ι → ℝ) (δ_high : ι → ℝ) (c : ι → ℝ) (α ε Γ_bar : ℝ) (L : ℕ)
    (β_init : ι → ι → ℝ) (δ_init : ι → ℝ) (x₀ : ι → ℝ) (run : ClosedLoopMpcRun ι) :
    IsClosedLoopMpcRun E h W Δ_bar β_low δ_high c α ε Γ_bar L β_init δ_init x₀ run ↔
      run.x 0 = x₀ ∧
      (∀ k : ℕ, run.x (k + 1) = nlStep E h (run.β k 0) (run.δ k 0) (run.x k)) ∧
      (∀ k : ℕ, IsRelaxedOcpOptimal E h W Δ_bar β_low δ_high c α ε Γ_bar L
        (if k = 0 then β_init else run.β (k - 1) 0)
        (if k = 0 then δ_init else run.δ (k - 1) 0)
        (run.x k) (run.p k) (run.β k) (run.δ k)) := by rfl

/-- Along any closed-loop MPC run starting from `x₀ ∈ [0, 1]^ι` and admissible initial rates,
every state `run.x k` remains in `[0, 1]^ι` and every applied rate pair `(run.β k 0, run.δ k 0)`
is admissible and monotone non-increasing in transition matrix. -/
lemma closedLoopMpcRun_mem_unitCube_and_admissible {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {W : ι → ι → ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} {α ε Γ_bar : ℝ} {L : ℕ}
    {β_init : ι → ι → ℝ} {δ_init : ι → ℝ}
    (hinit : IsAdmissibleRate E β_low β_high δ_low δ_high β_init δ_init)
    {x₀ : ι → ℝ} (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1)
    {run : ClosedLoopMpcRun ι}
    (hrun : IsClosedLoopMpcRun E h W Δ_bar β_low δ_high c α ε Γ_bar L β_init δ_init x₀ run)
    (k : ℕ) :
    (∀ i, run.x k i ∈ Set.Icc (0 : ℝ) 1) ∧
      IsAdmissibleRate E β_low β_high δ_low δ_high (run.β k 0) (run.δ k 0) ∧
      (∀ e ∈ E, run.β k 0 e.1 e.2 ≤
        (if k = 0 then β_init else run.β (k - 1) 0) e.1 e.2) ∧
      (∀ i, (if k = 0 then δ_init else run.δ (k - 1) 0) i ≤ run.δ k 0 i) := by
  induction k with
  | zero =>
    have hopt0 := hrun.2.2 0
    simp only [↓reduceIte] at hopt0
    have h1L : 1 ≤ L := hopt0.1.2.1
    have hadm0 := (isOcpFeasible_admissible hinit hopt0.1.1).1 0 h1L
    refine ⟨fun i ↦ by rw [hrun.1]; exact hx₀ i, hadm0, fun e he ↦ ?_, fun i ↦ ?_⟩
    · simpa using (hopt0.1.1.2.1 0 h1L e he).1
    · simpa using (hopt0.1.1.2.2.1 0 h1L i).1
  | succ k ih =>
    have hopt1 := hrun.2.2 (k + 1)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at hopt1
    have h1L : 1 ≤ L := hopt1.1.2.1
    have hadm1 := (isOcpFeasible_admissible ih.2.1 hopt1.1.1).1 0 h1L
    refine ⟨fun i ↦ ?_, hadm1, fun e he ↦ ?_, fun i ↦ ?_⟩
    · rw [hrun.2.1 k]
      exact nlStep_mem_unitCube hE hb ih.2.1 ih.1 i
    · simpa using (hopt1.1.1.2.1 0 h1L e he).1
    · simpa using (hopt1.1.1.2.2.1 0 h1L i).1

end RecursiveFeasibility

section Theorem1Stability

variable {ι : Type*} [Fintype ι]

/-- Any optimal priority vector sequence `p^*` of Eq. (12) is bounded elementwise at `ℓ = 0` by the
stationary resolvent priority vector `C (I - \alpha A^*(0|k))^{-1}`. -/
lemma opt_p0_le_resolvent [DecidableEq ι] {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {W : ι → ι → ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {α ε Γ_bar : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hasmp1 : SatisfiesAssumption1 E h β_high δ_low α) {L : ℕ}
    {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {p : ℕ → ι → ℝ} {β_plan : ℕ → ι → ι → ℝ} {δ_plan : ℕ → ι → ℝ}
    (hopt : IsRelaxedOcpOptimal E h W Δ_bar β_low δ_high c α ε Γ_bar L
      β_prev δ_prev x p β_plan δ_plan) :
    VecLe (p 0) (fun j ↦ ∑ i : ι, c i * (1 - α • sysMatrix E h (β_plan 0) (δ_plan 0))⁻¹ i j) := by
  rcases hopt.1 with ⟨hocp, hbell⟩
  have h1L : 1 ≤ L := hbell.1
  have hadm := (isOcpFeasible_admissible hprev hocp).1
  have hbell_eq := prop2_bellman_eq hb hc hα hε hprev hx hopt
  let A₀ := sysMatrix E h (β_plan 0) (δ_plan 0)
  let M₀ := α • A₀
  let R₀ := (1 - M₀)⁻¹
  let p_stat : ι → ℝ := fun j ↦ ∑ i : ι, c i * R₀ i j
  have hM₀_nn : EntrywiseLe 0 M₀ :=
    fun r s ↦ mul_nonneg hα.le (sysMatrix_nonneg hb (hadm 0 h1L) r s)
  have hr₀ := realSpectralRadius_smul_sysMatrix_lt_one hE hb hα.le hasmp1 (hadm 0 h1L)
  have hR₀_nn : EntrywiseLe 0 R₀ := inv_one_sub_smul_nonneg hE hb hα.le hasmp1 (hadm 0 h1L)
  have hA_le_A₀ : ∀ ℓ < L, EntrywiseLe (sysMatrix E h (β_plan ℓ) (δ_plan ℓ)) A₀ := by
    intro ℓ hℓ
    induction ℓ with
    | zero => exact EntrywiseLe.refl _
    | succ m ih =>
      have hm_le : EntrywiseLe (sysMatrix E h (β_plan (m + 1)) (δ_plan (m + 1)))
          (sysMatrix E h (β_plan m) (δ_plan m)) := by
        rw [sysMatrix_le_iff hE hb.1]
        refine ⟨fun e he ↦ ?_, fun i ↦ ?_⟩
        · have h1 := (hocp.2.1 (m + 1) hℓ e he).1
          rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn (Nat.succ_ne_zero m)),
            Nat.add_sub_cancel] at h1
          exact h1
        · have h1 := (hocp.2.2.1 (m + 1) hℓ i).1
          rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn (Nat.succ_ne_zero m)),
            Nat.add_sub_cancel] at h1
          exact h1
      exact hm_le.trans (ih (Nat.lt_of_succ_lt hℓ))
  have hp_stat_eq : ∀ j : ι, p_stat j = c j + α * ∑ i : ι, p_stat i * A₀ i j := by
    intro j
    have hmulR : R₀ * (1 - M₀) = 1 := by
      rw [show R₀ = neumannSeries M₀ from inv_one_sub_eq_neumannSeries hM₀_nn hr₀]
      exact neumannSeries_mul_one_sub hM₀_nn hr₀
    have h1 (m : ι) := congr_fun (congr_fun hmulR m) j
    have hsum : (∑ m : ι, c m * (1 : Matrix ι ι ℝ) m j) =
        ∑ m : ι, c m * ((R₀ * (1 - M₀)) m j) :=
      Finset.sum_congr rfl fun m _ ↦ by rw [h1 m]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, Matrix.sub_apply, M₀,
      Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at hsum
    have hrearr : α * ∑ i : ι, p_stat i * A₀ i j =
        ∑ m : ι, ∑ i : ι, c m * (R₀ m i * (α * A₀ i j)) := by
      dsimp only [p_stat]
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp only [p_stat] at hrearr ⊢
    linarith
  have hp_last : VecLe (p (L - 1)) p_stat := by
    have hLm1 : L - 1 < L := Nat.sub_lt h1L zero_lt_one
    have hstep_last : ∀ m : ι, (∑ i : ι, p (L - 1) i * (1 - M₀) i m) ≤ c m := by
      intro m
      have hbell_m := hbell_eq (L - 1) hLm1 m
      rw [Nat.sub_add_cancel h1L, hbell.2.2.2] at hbell_m
      have hsum_le : (∑ i : ι, p (L - 1) i * sysMatrix E h (β_plan (L - 1)) (δ_plan (L - 1)) i m) ≤
          ∑ i : ι, p (L - 1) i * A₀ i m :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (hA_le_A₀ (L - 1) hLm1 i m) (hbell.2.1 (L - 1) (Nat.sub_le L 1) i)
      have h1M : (∑ i : ι, p (L - 1) i * (1 - M₀) i m) =
          p (L - 1) m - α * ∑ i : ι, p (L - 1) i * A₀ i m := by
        simp only [Matrix.sub_apply, Matrix.one_apply, M₀, Matrix.smul_apply, smul_eq_mul,
          mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        rw [Finset.mul_sum]
        refine congrArg (p (L - 1) m - ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
      rw [h1M, hbell_m]
      have hmul_le := mul_le_mul_of_nonneg_left hsum_le hα.le
      linarith
    intro j
    have hmulR : (1 - M₀) * R₀ = 1 := by
      rw [show R₀ = neumannSeries M₀ from inv_one_sub_eq_neumannSeries hM₀_nn hr₀]
      exact one_sub_mul_neumannSeries hM₀_nn hr₀
    calc
      p (L - 1) j
        = ∑ i : ι, p (L - 1) i * (1 : Matrix ι ι ℝ) i j := by simp [Matrix.one_apply]
      _ = ∑ i : ι, p (L - 1) i * (∑ m : ι, (1 - M₀) i m * R₀ m j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 := congr_fun (congr_fun hmulR i) j
          rw [Matrix.mul_apply] at h1
          rw [h1]
      _ = ∑ m : ι, (∑ i : ι, p (L - 1) i * (1 - M₀) i m) * R₀ m j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ m : ι, c m * R₀ m j :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hstep_last m) (hR₀_nn m j)
  have hback : ∀ d : ℕ, d ≤ L - 1 → VecLe (p (L - 1 - d)) p_stat := by
    intro d
    induction d with
    | zero => intro _; simpa using hp_last
    | succ d ih =>
      intro hd j
      have hidx : L - 1 - (d + 1) < L := by omega
      have hsucc : L - 1 - (d + 1) + 1 = L - 1 - d := by omega
      have hbell_j := hbell_eq (L - 1 - (d + 1)) hidx j
      rw [hsucc] at hbell_j
      have hsum_le : (∑ i : ι, p (L - 1 - d) i *
          sysMatrix E h (β_plan (L - 1 - (d + 1))) (δ_plan (L - 1 - (d + 1))) i j) ≤
          ∑ i : ι, p_stat i * A₀ i j := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul (ih (by omega) i) (hA_le_A₀ (L - 1 - (d + 1)) hidx i j)
          (sysMatrix_nonneg hb (hadm (L - 1 - (d + 1)) hidx) i j)
          (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hc m) (hR₀_nn m i))
      rw [hp_stat_eq j, hbell_j]
      have hmul_le := mul_le_mul_of_nonneg_left hsum_le hα.le
      linarith
  simpa using hback (L - 1) le_rfl

/-- Weak monotonicity `p^*(1|k) \le p^*(0|k)` along any globally optimal solution of Eq. (12). -/
lemma opt_p1_le_p0 {E : Finset (ι × ι)}
    {h : ℝ} {W : ι → ι → ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {α ε Γ_bar : ℝ} (hα : 0 < α) (hε : 0 < ε) {L : ℕ}
    {β_prev : ι → ι → ℝ} {δ_prev : ι → ℝ}
    (hprev : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {p_star : ℕ → ι → ℝ} {β_star : ℕ → ι → ι → ℝ} {δ_star : ℕ → ι → ℝ}
    (hopt : IsRelaxedOcpOptimal E h W Δ_bar β_low δ_high c α ε Γ_bar L
      β_prev δ_prev x p_star β_star δ_star) :
    VecLe (p_star 1) (p_star 0) := by
  have hocp := hopt.1.1; have hbell := hopt.1.2; have h1L : 1 ≤ L := hbell.1
  rcases eq_or_lt_of_le h1L with hL1 | h2L
  · subst hL1; rw [hbell.2.2.2]; exact VecLe.refl _
  · have hadm := (isOcpFeasible_admissible hprev hocp).1
    have hbell_eq := prop2_bellman_eq hb hc hα hε hprev hx hopt
    have hA_mono : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ < L →
        EntrywiseLe (sysMatrix E h (β_star ℓ) (δ_star ℓ))
          (sysMatrix E h (β_star (ℓ - 1)) (δ_star (ℓ - 1))) := by
      intro ℓ h1 hlt i j
      simp only [sysMatrix_apply]
      split_ifs with hij hmem
      · subst hij
        have hδ := (hocp.2.2.1 ℓ hlt i).1
        rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn (by omega))] at hδ
        have := mul_le_mul_of_nonneg_left hδ hb.1.le
        linarith
      · have hβ := (hocp.2.1 ℓ hlt (i, j) hmem).1
        rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn (by omega))] at hβ
        exact mul_le_mul_of_nonneg_left hβ hb.1.le
      · exact le_rfl
    have hback : ∀ d : ℕ, d ≤ L - 2 → VecLe (p_star (L - 1 - d)) (p_star (L - 1 - d - 1)) := by
      intro d
      induction d with
      | zero =>
        intro _ j
        have hLm1 : L - 1 < L := Nat.sub_lt h1L zero_lt_one
        have hLm2 : L - 2 < L := by omega
        simp only [Nat.sub_zero, show L - 1 - 1 = L - 2 by omega]
        rw [hbell_eq (L - 1) hLm1 j, hbell_eq (L - 2) hLm2 j, Nat.sub_add_cancel h1L,
          hbell.2.2.2, show L - 2 + 1 = L - 1 by omega]
        refine add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hα.le) _
        exact mul_le_mul_of_nonneg_left (hA_mono (L - 1) (by omega) hLm1 i j)
          (hbell.2.1 (L - 1) (Nat.sub_le L 1) i)
      | succ d ih =>
        intro hd j
        have hidx1 : L - 1 - (d + 1) < L := by omega
        have hidx0 : L - 1 - (d + 1) - 1 < L := by omega
        have hsucc1 : L - 1 - (d + 1) + 1 = L - 1 - d := by omega
        have hsucc0 : L - 1 - (d + 1) - 1 + 1 = L - 1 - (d + 1) := by omega
        rw [hbell_eq (L - 1 - (d + 1)) hidx1 j, hbell_eq (L - 1 - (d + 1) - 1) hidx0 j,
          hsucc1, hsucc0]
        refine add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hα.le) _
        exact le_trans
          (mul_le_mul_of_nonneg_right (ih (by omega) i)
            (sysMatrix_nonneg hb (hadm (L - 1 - (d + 1)) hidx1) i j))
          (mul_le_mul_of_nonneg_left (hA_mono (L - 1 - (d + 1)) (by omega) hidx1 i j)
            (hbell.2.1 (L - 1 - d - 1) (by omega) i))
    have h1 := hback (L - 2) le_rfl
    rw [show L - 1 - (L - 2) = 1 by omega, show (1 : ℕ) - 1 = 0 by omega] at h1
    exact h1

/-- Telescoping cumulative resource allocation along a closed-loop MPC run (`proof.tex:194`). -/
lemma closedLoop_cumulative_cost_eq {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {W : ι → ι → ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} {α ε Γ_bar : ℝ} {L : ℕ}
    {β_init : ι → ι → ℝ} {δ_init : ι → ℝ}
    (hinit : IsAdmissibleRate E β_low β_high δ_low δ_high β_init δ_init)
    {x₀ : ι → ℝ} (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1)
    {run : ClosedLoopMpcRun ι}
    (hrun : IsClosedLoopMpcRun E h W Δ_bar β_low δ_high c α ε Γ_bar L β_init δ_init x₀ run)
    (k : ℕ) :
    (∑ t ∈ Finset.range (k + 1),
      resourceCost E W Δ_bar
        (if t = 0 then β_init else run.β (t - 1) 0)
        (if t = 0 then δ_init else run.δ (t - 1) 0)
        (run.β t 0) (run.δ t 0)) =
    resourceCost E W Δ_bar β_init δ_init (run.β k 0) (run.δ k 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hadm_k := (closedLoopMpcRun_mem_unitCube_and_admissible hE hb hinit hx₀ hrun k).2.1
    have hadm_k1 :=
      (closedLoopMpcRun_mem_unitCube_and_admissible hE hb hinit hx₀ hrun (k + 1)).2.1
    exact resourceCost_add E W
      (fun e he ↦ lt_of_lt_of_le (hb.2.1 e he).1 (hinit.1 e he).1)
      (fun e he ↦ lt_of_lt_of_le (hb.2.1 e he).1 (hadm_k.1 e he).1)
      (fun e he ↦ lt_of_lt_of_le (hb.2.1 e he).1 (hadm_k1.1 e he).1)
      (fun i ↦ lt_of_le_of_lt (hinit.2.2 i).2 (hb.2.2.2.1 i).2.2.1)
      (fun i ↦ lt_of_le_of_lt (hadm_k.2.2 i).2 (hb.2.2.2.1 i).2.2.1)
      (fun i ↦ lt_of_le_of_lt (hadm_k1.2.2 i).2 (hb.2.2.2.1 i).2.2.1)

/-- Minimum resource `\Gamma_M = \inf_{A \in \mathcal{A}} \Gamma(\overline{A}, A)` required to
enter the stabilizing rate set `\mathcal{A}` (`theory.tex:89, 94`). -/
@[nolint defsWithUnderscore]
noncomputable def gammaM (E : Finset (ι × ι)) (W : ι → ι → ℝ) (Δ_bar : ι → ℝ)
    (β_low β_high : ι → ι → ℝ) (δ_low δ_high : ι → ℝ) (c : ι → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (β_A : ι → ι → ℝ) (δ_A : ι → ℝ),
    (β_A, δ_A) ∈ stabilizingSet E β_low β_high δ_low δ_high c ∧
      r = resourceCost E W Δ_bar β_high δ_low β_A δ_A}

/-- Definitional formula for `gammaM`. -/
lemma gammaM_def (E : Finset (ι × ι)) (W : ι → ι → ℝ) (Δ_bar : ι → ℝ)
    (β_low β_high : ι → ι → ℝ) (δ_low δ_high : ι → ℝ) (c : ι → ℝ) :
    gammaM E W Δ_bar β_low β_high δ_low δ_high c =
      sInf {r : ℝ | ∃ (β_A : ι → ι → ℝ) (δ_A : ι → ℝ),
        (β_A, δ_A) ∈ stabilizingSet E β_low β_high δ_low δ_high c ∧
          r = resourceCost E W Δ_bar β_high δ_low β_A δ_A} := by rfl

/-- Stabilization step threshold `K = \lceil \Gamma_M / \overline{\Gamma} \rceil` from
Theorem 9 (`theory.tex:89`). -/
@[nolint defsWithUnderscore]
noncomputable def stabilizationStep (E : Finset (ι × ι)) (W : ι → ι → ℝ) (Δ_bar : ι → ℝ)
    (β_low β_high : ι → ι → ℝ) (δ_low δ_high : ι → ℝ) (c : ι → ℝ) (Γ_bar : ℝ) : ℕ :=
  Nat.ceil (gammaM E W Δ_bar β_low β_high δ_low δ_high c / Γ_bar)

/-- Definitional formula for `stabilizationStep`. -/
lemma stabilizationStep_def (E : Finset (ι × ι)) (W : ι → ι → ℝ) (Δ_bar : ι → ℝ)
    (β_low β_high : ι → ι → ℝ) (δ_low δ_high : ι → ℝ) (c : ι → ℝ) (Γ_bar : ℝ) :
    stabilizationStep E W Δ_bar β_low β_high δ_low δ_high c Γ_bar =
      Nat.ceil (gammaM E W Δ_bar β_low β_high δ_low δ_high c / Γ_bar) := by rfl

private lemma resourceCost_nonneg_of_support {E : Finset (ι × ι)} {W : ι → ι → ℝ}
    (hW : ∀ i j : ι, (i = j ∨ (i, j) ∈ E) → 0 ≤ W i j)
    {Δ_bar : ι → ℝ} {β₁ β₂ : ι → ι → ℝ} {δ₁ δ₂ : ι → ℝ}
    (hβ : ∀ e ∈ E, 0 < β₂ e.1 e.2 ∧ β₂ e.1 e.2 ≤ β₁ e.1 e.2)
    (hδ : ∀ i, δ₁ i ≤ δ₂ i ∧ δ₂ i < Δ_bar i) :
    0 ≤ resourceCost E W Δ_bar β₁ δ₁ β₂ δ₂ := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  by_cases hij : i = j
  · exact mul_nonneg (hW i j (Or.inl hij)) (resourceAlloc_nonneg hβ hδ i j)
  · by_cases hm : (i, j) ∈ E
    · exact mul_nonneg (hW i j (Or.inr hm)) (resourceAlloc_nonneg hβ hδ i j)
    · simp [resourceAlloc_apply, hij, hm]

private lemma gammaM_set_bddBelow {E : Finset (ι × ι)}
    {h : ℝ} {W : ι → ι → ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    (hW : ∀ i j : ι, (i = j ∨ (i, j) ∈ E) → 0 ≤ W i j)
    (c : ι → ℝ) :
    BddBelow {r : ℝ | ∃ (β_A : ι → ι → ℝ) (δ_A : ι → ℝ),
      (β_A, δ_A) ∈ stabilizingSet E β_low β_high δ_low δ_high c ∧
        r = resourceCost E W Δ_bar β_high δ_low β_A δ_A} := by
  refine ⟨0, ?_⟩
  rintro r ⟨β_A, δ_A, hmem, rfl⟩
  have hadm := (mem_stabilizingSet_iff.mp hmem).1
  exact resourceCost_nonneg_of_support hW
    (fun e he ↦ ⟨lt_of_lt_of_le (hb.2.1 e he).1 (hadm.1 e he).1, (hadm.1 e he).2⟩)
    (fun i ↦ ⟨(hadm.2.2 i).1, lt_of_le_of_lt (hadm.2.2 i).2 (hb.2.2.2.1 i).2.2.1⟩)

/-- Under `SatisfiesAssumption2`, the minimum stabilizing resource `\Gamma_M` is nonnegative
and bounded above by the full intervention cost `\Gamma(\overline{A}, \underline{A})`. -/
theorem gammaM_nonneg_and_le_resourceCost {E : Finset (ι × ι)}
    {h : ℝ} {W : ι → ι → ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    (hW : ∀ i j : ι, (i = j ∨ (i, j) ∈ E) → 0 ≤ W i j)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hasmp2 : SatisfiesAssumption2 E β_low β_high δ_low δ_high c) :
    0 ≤ gammaM E W Δ_bar β_low β_high δ_low δ_high c ∧
      gammaM E W Δ_bar β_low β_high δ_low δ_high c ≤
        resourceCost E W Δ_bar β_high δ_low β_low δ_high := by
  have hlow_mem := low_mem_stabilizingSet_of_assumption2 hb hc hasmp2
  have hmem : resourceCost E W Δ_bar β_high δ_low β_low δ_high ∈
      {r : ℝ | ∃ (β_A : ι → ι → ℝ) (δ_A : ι → ℝ),
        (β_A, δ_A) ∈ stabilizingSet E β_low β_high δ_low δ_high c ∧
          r = resourceCost E W Δ_bar β_high δ_low β_A δ_A} :=
    ⟨β_low, δ_high, hlow_mem, rfl⟩
  refine ⟨le_csInf ⟨_, hmem⟩ ?_, csInf_le (gammaM_set_bddBelow hb hW c) hmem⟩
  rintro r ⟨β_A, δ_A, hstab, rfl⟩
  have hadm := (mem_stabilizingSet_iff.mp hstab).1
  exact resourceCost_nonneg_of_support hW
    (fun e he ↦ ⟨lt_of_lt_of_le (hb.2.1 e he).1 (hadm.1 e he).1, (hadm.1 e he).2⟩)
    (fun i ↦ ⟨(hadm.2.2 i).1, lt_of_le_of_lt (hadm.2.2 i).2 (hb.2.2.2.1 i).2.2.1⟩)

/-- Every feasible solution `U` of the `\Gamma_M` exponential cone program with positive slack
`0 < ε₂` provides an upper bound `\Gamma_M \le \sum_{ij} W_{ij} U_{ij}` (`theory.tex:137-144`).
-/
theorem gammaM_le_of_isGammaMEcpFeasible {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {W : ι → ι → ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    (hW : ∀ i j : ι, (i = j ∨ (i, j) ∈ E) → 0 ≤ W i j)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {ε₂ : ℝ} (hε₂ : 0 < ε₂) {U : Matrix ι ι ℝ}
    (hfeas : IsGammaMEcpFeasible E Δ_bar β_low β_high δ_low δ_high c ε₂ U) :
    gammaM E W Δ_bar β_low β_high δ_low δ_high c ≤ ∑ i : ι, ∑ j : ι, W i j * U i j := by
  let res := applyResource E Δ_bar β_high δ_low U
  obtain ⟨_, _, _, hU_off, _⟩ :=
    (gammaMEcp_feasible_expCone_form E Δ_bar β_low β_high δ_low δ_high c hε₂.le U).mp hfeas
  have hmem_stab : res ∈ stabilizingSet E β_low β_high δ_low δ_high c :=
    gammaMEcp_mem_stabilizingSet hE hb hc hε₂ hfeas
  have halloc : resourceAlloc E Δ_bar β_high δ_low res.1 res.2 = U :=
    resourceAlloc_applyResource E
      (fun e he ↦ lt_of_lt_of_le (hb.2.1 e he).1 (hb.2.1 e he).2)
      (fun i ↦ lt_of_le_of_lt (hb.2.2.2.1 i).2.1 (hb.2.2.2.1 i).2.2.1)
      hU_off
  have hcost_eq : resourceCost E W Δ_bar β_high δ_low res.1 res.2 =
      ∑ i : ι, ∑ j : ι, W i j * U i j := by
    simp only [resourceCost_def, halloc]
  exact csInf_le (gammaM_set_bddBelow hb hW c) ⟨res.1, res.2, hmem_stab, hcost_eq.symm⟩

/-- Exact characterization of `\Gamma_M` as the infimum of the `\Gamma_M` exponential cone program
(Eqs. (20a)--(20b), `theory.tex:127-144`) over positive slacks `0 < \varepsilon_2`. -/
theorem gammaM_eq_sInf_ecp {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {W : ι → ι → ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    (hW : ∀ i j : ι, (i = j ∨ (i, j) ∈ E) → 0 ≤ W i j)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hasmp2 : SatisfiesAssumption2 E β_low β_high δ_low δ_high c) :
    gammaM E W Δ_bar β_low β_high δ_low δ_high c =
      sInf {r : ℝ | ∃ (ε₂ : ℝ) (U : Matrix ι ι ℝ), 0 < ε₂ ∧
        IsGammaMEcpFeasible E Δ_bar β_low β_high δ_low δ_high c ε₂ U ∧
        r = ∑ i : ι, ∑ j : ι, W i j * U i j} := by
  have hlow_mem := low_mem_stabilizingSet_of_assumption2 hb (fun i ↦ (hc i).le) hasmp2
  have hgm_nn : 0 ≤ gammaM E W Δ_bar β_low β_high δ_low δ_high c :=
    (gammaM_nonneg_and_le_resourceCost hb hW (fun i ↦ (hc i).le) hasmp2).1
  refine le_antisymm ?_ ?_
  · obtain ⟨ε₂, hε₂, hfeas⟩ := exists_isGammaMEcpFeasible_of_mem_stabilizingSet hE hb hc hlow_mem
    refine le_csInf ⟨_, ε₂, resourceAlloc E Δ_bar β_high δ_low β_low δ_high, hε₂, hfeas, rfl⟩ ?_
    rintro r ⟨ε, U, hε, hfeas_U, rfl⟩
    exact gammaM_le_of_isGammaMEcpFeasible hE hb hW hc hε hfeas_U
  · have hbdd : BddBelow {r : ℝ | ∃ (ε₂ : ℝ) (U : Matrix ι ι ℝ), 0 < ε₂ ∧
        IsGammaMEcpFeasible E Δ_bar β_low β_high δ_low δ_high c ε₂ U ∧
        r = ∑ i : ι, ∑ j : ι, W i j * U i j} := by
      refine ⟨0, ?_⟩
      rintro r ⟨ε, U, hε, hfeas_U, rfl⟩
      exact le_trans hgm_nn (gammaM_le_of_isGammaMEcpFeasible hE hb hW hc hε hfeas_U)
    refine le_csInf ⟨_, β_low, δ_high, hlow_mem, rfl⟩ ?_
    rintro r ⟨β_A, δ_A, hmem, rfl⟩
    obtain ⟨ε₂, hε₂, hfeas⟩ := exists_isGammaMEcpFeasible_of_mem_stabilizingSet hE hb hc hmem
    exact csInf_le hbdd ⟨ε₂, resourceAlloc E Δ_bar β_high δ_low β_A δ_A, hε₂, hfeas,
      resourceCost_def E W Δ_bar β_high δ_low β_A δ_A⟩

/-- The `\Gamma_M`-based stabilization step threshold `K = \lceil \Gamma_M / \overline{\Gamma}
\rceil` is bounded above by `\lceil \Gamma(\overline{A}, \underline{A}) / \overline{\Gamma}
\rceil`. -/
theorem stabilizationStep_le_ceil_resourceCost {E : Finset (ι × ι)}
    {h : ℝ} {W : ι → ι → ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    (hW : ∀ i j : ι, (i = j ∨ (i, j) ∈ E) → 0 ≤ W i j)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {Γ_bar : ℝ} (hΓ : 0 < Γ_bar)
    (hasmp2 : SatisfiesAssumption2 E β_low β_high δ_low δ_high c) :
    stabilizationStep E W Δ_bar β_low β_high δ_low δ_high c Γ_bar ≤
      Nat.ceil (resourceCost E W Δ_bar β_high δ_low β_low δ_high / Γ_bar) :=
  Nat.ceil_le_ceil (div_le_div_of_nonneg_right
    (gammaM_nonneg_and_le_resourceCost hb hW hc hasmp2).2 hΓ.le)

/-- Once `k \ge \lceil \Gamma(\overline{A}, \underline{A}) / \overline{\Gamma} \rceil`, the
closed-loop applied rate pair `(run.β k 0, run.δ k 0)` reaches the lower rate bound
`(\underline{\beta}, \overline{\delta})` (`proof.tex:192-196`). -/
theorem closedLoop_eq_low_of_ge {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {W : ι → ι → ℝ} (hW : ∀ i j : ι, (i = j ∨ (i, j) ∈ E) → 0 ≤ W i j)
    {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {α ε Γ_bar : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hΓ : 0 < Γ_bar) {L : ℕ}
    {x₀ : ι → ℝ} (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1)
    {run : ClosedLoopMpcRun ι}
    (hrun : IsClosedLoopMpcRun E h W Δ_bar β_low δ_high c α ε Γ_bar L β_high δ_low x₀ run)
    {k : ℕ} (hk : Nat.ceil (resourceCost E W Δ_bar β_high δ_low β_low δ_high / Γ_bar) ≤ k) :
    run.β k 0 = β_low ∧ run.δ k 0 = δ_high := by
  have hinit := isAdmissibleRate_high hb
  have hstep_props := closedLoopMpcRun_mem_unitCube_and_admissible hE hb hinit hx₀ hrun
  have htot_lt : resourceCost E W Δ_bar β_high δ_low β_low δ_high < ((k + 1 : ℕ) : ℝ) * Γ_bar := by
    have hceil := Nat.le_ceil (resourceCost E W Δ_bar β_high δ_low β_low δ_high / Γ_bar)
    rw [div_le_iff₀ hΓ] at hceil
    have hk_cast : (Nat.ceil (resourceCost E W Δ_bar β_high δ_low β_low δ_high / Γ_bar) : ℝ) ≤
        (k : ℝ) := Nat.cast_le.mpr hk
    push_cast
    nlinarith
  by_cases hex : ∃ t ≤ k,
      resourceCost E W Δ_bar
        (if t = 0 then β_high else run.β (t - 1) 0)
        (if t = 0 then δ_low else run.δ (t - 1) 0)
        β_low δ_high ≤ Γ_bar
  · rcases hex with ⟨t, htk, hbud_t⟩
    let β_prev_t := if t = 0 then β_high else run.β (t - 1) 0
    let δ_prev_t := if t = 0 then δ_low else run.δ (t - 1) 0
    have hprev_adm : IsAdmissibleRate E β_low β_high δ_low δ_high β_prev_t δ_prev_t := by
      dsimp only [β_prev_t, δ_prev_t]
      split_ifs with h0
      · exact hinit
      · exact (hstep_props (t - 1)).2.1
    have hopt_t := hrun.2.2 t
    have h1L : 1 ≤ L := hopt_t.1.2.1
    have hlow_ocp : IsOcpFeasible E W Δ_bar β_low δ_high Γ_bar L
        β_prev_t δ_prev_t (fun _ ↦ β_low) (fun _ ↦ δ_high) := by
      refine ⟨fun _ _ i j hij ↦ (hb.2.2.1 i j hij).1, fun ℓ _ e he ↦ ?_,
        fun ℓ _ i ↦ ?_, fun ℓ _ ↦ ?_⟩
      · split_ifs
        · exact ⟨(hprev_adm.1 e he).1, le_rfl⟩
        · exact ⟨le_rfl, le_rfl⟩
      · split_ifs
        · exact ⟨(hprev_adm.2.2 i).2, le_rfl⟩
        · exact ⟨le_rfl, le_rfl⟩
      · split_ifs
        · exact hbud_t
        · rw [resourceCost_self E W (fun e he ↦ (hb.2.1 e he).1)
            (fun i ↦ (hb.2.2.2.1 i).2.2.1)]
          exact hΓ.le
    have hlow_le_t : ∀ ℓ < L,
        EntrywiseLe (sysMatrix E h β_low δ_high) (sysMatrix E h (run.β t ℓ) (run.δ t ℓ)) := by
      intro ℓ hℓ
      rw [sysMatrix_le_iff hE hb.1]
      exact ⟨fun e he ↦ (hopt_t.1.1.2.1 ℓ hℓ e he).2, fun i ↦ (hopt_t.1.1.2.2.1 ℓ hℓ i).2⟩
    have ht_eq : run.β t 0 = β_low ∧ run.δ t 0 = δ_high := by
      by_contra hne
      have hlt0 : EntrywiseLt (sysMatrix E h β_low δ_high)
          (sysMatrix E h (run.β t 0) (run.δ t 0)) := by
        refine ⟨hlow_le_t 0 h1L, ?_⟩
        by_contra hnot_lt
        have heq_mat : sysMatrix E h β_low δ_high = sysMatrix E h (run.β t 0) (run.δ t 0) := by
          ext i j
          refine le_antisymm (hlow_le_t 0 h1L i j) ?_
          by_contra hgt
          exact hnot_lt ⟨i, j, lt_of_not_ge hgt⟩
        have hadm_t0 := (hstep_props t).2.1
        have hβ_eq : run.β t 0 = β_low := funext fun i ↦ funext fun j ↦ by
          by_cases hm : (i, j) ∈ E
          · have h1 := congr_fun (congr_fun heq_mat i) j
            simp only [sysMatrix_apply, hE (i, j) hm, ↓reduceIte, hm] at h1
            exact (mul_left_cancel₀ hb.1.ne' h1).symm
          · rw [hadm_t0.2.1 i j hm, (hb.2.2.1 i j hm).1]
        have hδ_eq : run.δ t 0 = δ_high := funext fun i ↦ by
          have h1 := congr_fun (congr_fun heq_mat i) i
          simp only [sysMatrix_apply, ↓reduceIte] at h1
          have h2 : h * δ_high i = h * run.δ t 0 i := by linarith
          exact (mul_left_cancel₀ hb.1.ne' h2).symm
        exact hne ⟨hβ_eq, hδ_eq⟩
      obtain ⟨p_low, hlow_rel, hobj_lt⟩ := exists_smaller_regRiskBound_of_entrywiseLt
        hb hc hα hε hprev_adm (fun i ↦ ((hstep_props t).1 i).1) hopt_t.1 hlow_ocp
        hlow_le_t ⟨0, h1L, hlt0⟩
      have hle_opt := hopt_t.2 p_low (fun _ ↦ β_low) (fun _ ↦ δ_high) hlow_rel
      linarith
    have hk_ind : ∀ d : ℕ, run.β (t + d) 0 = β_low ∧ run.δ (t + d) 0 = δ_high := by
      intro d
      induction d with
      | zero => simpa using ht_eq
      | succ d ih =>
        obtain ⟨hβd, hδd⟩ := ih
        have hadm_s := (hstep_props (t + d + 1)).2.1
        have hβ_step := (hstep_props (t + d + 1)).2.2.1
        have hδ_step := (hstep_props (t + d + 1)).2.2.2
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at hβ_step hδ_step
        rw [← Nat.add_assoc]
        refine ⟨funext fun i ↦ funext fun j ↦ ?_, funext fun i ↦ ?_⟩
        · by_cases hm : (i, j) ∈ E
          · exact le_antisymm (le_trans (hβ_step (i, j) hm) (by rw [hβd])) (hadm_s.1 (i, j) hm).1
          · rw [hadm_s.2.1 i j hm, (hb.2.2.1 i j hm).1]
        · exact le_antisymm (hadm_s.2.2 i).2 (le_trans (by rw [hδd]) (hδ_step i))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htk
    exact hk_ind d
  · push Not at hex
    have hall_in : ∀ t ∈ Finset.range (k + 1),
        resourceCost E W Δ_bar
          (if t = 0 then β_high else run.β (t - 1) 0)
          (if t = 0 then δ_low else run.δ (t - 1) 0)
          (run.β t 0) (run.δ t 0) = Γ_bar := by
      intro t ht
      have htk : t ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
      have hprev_adm : IsAdmissibleRate E β_low β_high δ_low δ_high
          (if t = 0 then β_high else run.β (t - 1) 0)
          (if t = 0 then δ_low else run.δ (t - 1) 0) := by
        split_ifs with h0
        · exact hinit
        · exact (hstep_props (t - 1)).2.1
      exact prop4_all_in_policy hE hW hb hc hα hε hprev_adm
        (fun i ↦ ((hstep_props t).1 i).1) (hrun.2.2 t) (hex t htk)
    have hsum_eq : resourceCost E W Δ_bar β_high δ_low (run.β k 0) (run.δ k 0) =
        ((k + 1 : ℕ) : ℝ) * Γ_bar := by
      rw [← closedLoop_cumulative_cost_eq hE hb hinit hx₀ hrun k,
        Finset.sum_congr rfl hall_in, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hadm_k := (hstep_props k).2.1
    have htele := resourceCost_add E W
      (fun e he ↦ lt_of_lt_of_le (hb.2.1 e he).1 (hinit.1 e he).1)
      (fun e he ↦ lt_of_lt_of_le (hb.2.1 e he).1 (hadm_k.1 e he).1)
      (fun e he ↦ (hb.2.1 e he).1)
      (fun i ↦ lt_of_le_of_lt (hinit.2.2 i).2 (hb.2.2.2.1 i).2.2.1)
      (fun i ↦ lt_of_le_of_lt (hadm_k.2.2 i).2 (hb.2.2.2.1 i).2.2.1)
      (fun i ↦ (hb.2.2.2.1 i).2.2.1)
    have hrem_nn : 0 ≤ resourceCost E W Δ_bar (run.β k 0) (run.δ k 0) β_low δ_high :=
      resourceCost_nonneg_of_support hW
        (fun e he ↦ ⟨(hb.2.1 e he).1, (hadm_k.1 e he).1⟩)
        (fun i ↦ ⟨(hadm_k.2.2 i).2, (hb.2.2.2.1 i).2.2.1⟩)
    linarith

/-- Under `SatisfiesAssumption2`, once `k \ge \lceil \Gamma(\overline{A}, \underline{A}) /
\overline{\Gamma} \rceil`, the closed-loop applied rate pair `(run.β k 0, run.δ k 0)` belongs to
the stabilizing set `\mathcal{A}` (`proof.tex:192-196`). -/
theorem closedLoop_mem_stabilizingSet_of_ge {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {W : ι → ι → ℝ} (hW : ∀ i j : ι, (i = j ∨ (i, j) ∈ E) → 0 ≤ W i j)
    {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {α ε Γ_bar : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hΓ : 0 < Γ_bar)
    (hasmp2 : SatisfiesAssumption2 E β_low β_high δ_low δ_high c) {L : ℕ}
    {x₀ : ι → ℝ} (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1)
    {run : ClosedLoopMpcRun ι}
    (hrun : IsClosedLoopMpcRun E h W Δ_bar β_low δ_high c α ε Γ_bar L β_high δ_low x₀ run)
    {k : ℕ} (hk : Nat.ceil (resourceCost E W Δ_bar β_high δ_low β_low δ_high / Γ_bar) ≤ k) :
    (run.β k 0, run.δ k 0) ∈ stabilizingSet E β_low β_high δ_low δ_high c := by
  obtain ⟨hβ, hδ⟩ := closedLoop_eq_low_of_ge hE hW hb hc hα hε hΓ hx₀ hrun hk
  rw [hβ, hδ]
  exact low_mem_stabilizingSet_of_assumption2 hb (fun i ↦ (hc i).le) hasmp2

/-- Any vector `q` satisfying the stationary Bellman inequality `c + \alpha q A \le q`
componentwise bounds the stationary resolvent priority vector `C (I - \alpha A)^{-1}` from
above. -/
lemma resolvent_row_le_of_bellman_le [DecidableEq ι] {E : Finset (ι × ι)}
    (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hasmp1 : SatisfiesAssumption1 E h β_high δ_low α)
    {β : ι → ι → ℝ} {δ : ι → ℝ}
    (hadm : IsAdmissibleRate E β_low β_high δ_low δ_high β δ)
    {q : ι → ℝ} (hq_bell : ∀ j : ι, c j + α * ∑ i : ι, q i * sysMatrix E h β δ i j ≤ q j)
    (j : ι) :
    (∑ i : ι, c i * (1 - α • sysMatrix E h β δ)⁻¹ i j) ≤ q j := by
  let A := sysMatrix E h β δ
  let M := α • A
  let R := (1 - M)⁻¹
  have hM_nn : EntrywiseLe 0 M := fun r s ↦ mul_nonneg hα (sysMatrix_nonneg hb hadm r s)
  have hr := realSpectralRadius_smul_sysMatrix_lt_one hE hb hα hasmp1 hadm
  have hR_nn : EntrywiseLe 0 R := inv_one_sub_smul_nonneg hE hb hα hasmp1 hadm
  have hmulR : (1 - M) * R = 1 := by
    rw [show R = neumannSeries M from inv_one_sub_eq_neumannSeries hM_nn hr]
    exact one_sub_mul_neumannSeries hM_nn hr
  have hstep : ∀ m : ι, c m ≤ ∑ i : ι, q i * (1 - M) i m := fun m ↦ by
    have h1M : (∑ i : ι, q i * (1 - M) i m) = q m - α * ∑ i : ι, q i * A i m := by
      simp only [Matrix.sub_apply, Matrix.one_apply, M, Matrix.smul_apply, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [Finset.mul_sum]
      refine congrArg (q m - ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
    linarith [hq_bell m]
  calc
    (∑ m : ι, c m * R m j)
      ≤ ∑ m : ι, (∑ i : ι, q i * (1 - M) i m) * R m j :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hstep m) (hR_nn m j)
    _ = ∑ i : ι, q i * (∑ m : ι, (1 - M) i m * R m j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ∑ i : ι, q i * (1 : Matrix ι ι ℝ) i j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 := congr_fun (congr_fun hmulR i) j
        rw [Matrix.mul_apply] at h1
        rw [h1]
    _ = q j := by simp [Matrix.one_apply]

/-- Whenever the closed-loop applied rate pair at step `k` equals the lower rate bound
`(\underline{\beta}, \overline{\delta})`, the entire optimal horizon schedule locks at
`(\underline{\beta}, \overline{\delta})` for `ℓ < L` and `run.p k 0` equals the stationary
resolvent priority vector `C (I - \alpha \underline{A})^{-1}`. -/
lemma closedLoop_p0_eq_resolvent_of_eq_low [DecidableEq ι] {E : Finset (ι × ι)}
    (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {W : ι → ι → ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {α ε Γ_bar : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hasmp1 : SatisfiesAssumption1 E h β_high δ_low α) {L : ℕ}
    {β_init : ι → ι → ℝ} {δ_init : ι → ℝ}
    (hinit : IsAdmissibleRate E β_low β_high δ_low δ_high β_init δ_init)
    {x₀ : ι → ℝ} (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1)
    {run : ClosedLoopMpcRun ι}
    (hrun : IsClosedLoopMpcRun E h W Δ_bar β_low δ_high c α ε Γ_bar L β_init δ_init x₀ run)
    {k : ℕ} (hk_low : run.β k 0 = β_low ∧ run.δ k 0 = δ_high) :
    run.p k 0 = fun j ↦ ∑ i : ι, c i * (1 - α • sysMatrix E h β_low δ_high)⁻¹ i j := by
  have hstep_props := closedLoopMpcRun_mem_unitCube_and_admissible hE hb hinit hx₀ hrun
  have hprev_k : IsAdmissibleRate E β_low β_high δ_low δ_high
      (if k = 0 then β_init else run.β (k - 1) 0)
      (if k = 0 then δ_init else run.δ (k - 1) 0) := by
    split_ifs with h0
    · exact hinit
    · exact (hstep_props (k - 1)).2.1
  have hopt_k := hrun.2.2 k
  rcases hopt_k.1 with ⟨hocp, hbell⟩
  have h1L : 1 ≤ L := hbell.1
  have hadm := (isOcpFeasible_admissible hprev_k hocp).1
  have h_all_low : ∀ ℓ < L, run.β k ℓ = β_low ∧ run.δ k ℓ = δ_high := by
    intro ℓ hℓ
    induction ℓ with
    | zero => exact hk_low
    | succ m ih =>
      obtain ⟨hβm, hδm⟩ := ih (Nat.lt_of_succ_lt hℓ)
      have hadm_s := hadm (m + 1) hℓ
      refine ⟨funext fun i ↦ funext fun j ↦ ?_, funext fun i ↦ ?_⟩
      · by_cases hm : (i, j) ∈ E
        · have h1 := (hocp.2.1 (m + 1) hℓ (i, j) hm).1
          have h2 := (hocp.2.1 (m + 1) hℓ (i, j) hm).2
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, hβm] at h1
          exact le_antisymm h1 h2
        · rw [hadm_s.2.1 i j hm, (hb.2.2.1 i j hm).1]
      · have h1 := (hocp.2.2.1 (m + 1) hℓ i).1
        have h2 := (hocp.2.2.1 (m + 1) hℓ i).2
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, hδm] at h1
        exact le_antisymm h2 h1
  let A_low := sysMatrix E h β_low δ_high
  let M_low := α • A_low
  let R_low := (1 - M_low)⁻¹
  let p_stat : ι → ℝ := fun j ↦ ∑ i : ι, c i * R_low i j
  have hp_le : VecLe (run.p k 0) p_stat := by
    have hopt_le := opt_p0_le_resolvent hE hb hc hα hε hasmp1 hprev_k
      (fun i ↦ ((hstep_props k).1 i).1) hopt_k
    rwa [hk_low.1, hk_low.2] at hopt_le
  have hadm_low := isAdmissibleRate_low hb
  have hM_nn : EntrywiseLe 0 M_low := fun r s ↦ mul_nonneg hα.le (sysMatrix_nonneg hb hadm_low r s)
  have hr := realSpectralRadius_smul_sysMatrix_lt_one hE hb hα.le hasmp1 hadm_low
  have hp_stat_eq : ∀ j : ι, p_stat j = c j + α * ∑ i : ι, p_stat i * A_low i j := by
    intro j
    have hmulR : R_low * (1 - M_low) = 1 := by
      rw [show R_low = neumannSeries M_low from inv_one_sub_eq_neumannSeries hM_nn hr]
      exact neumannSeries_mul_one_sub hM_nn hr
    have h1 (m : ι) := congr_fun (congr_fun hmulR m) j
    have hsum : (∑ m : ι, c m * (1 : Matrix ι ι ℝ) m j) =
        ∑ m : ι, c m * ((R_low * (1 - M_low)) m j) :=
      Finset.sum_congr rfl fun m _ ↦ by rw [h1 m]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, Matrix.sub_apply, M_low,
      Matrix.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at hsum
    have hrearr : α * ∑ i : ι, p_stat i * A_low i j =
        ∑ m : ι, ∑ i : ι, c m * (R_low m i * (α * A_low i j)) := by
      dsimp only [p_stat]
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp only [p_stat] at hrearr ⊢
    linarith
  have hLm1 : L - 1 < L := Nat.sub_lt h1L zero_lt_one
  have hp_last : VecLe p_stat (run.p k (L - 1)) := by
    intro j
    refine resolvent_row_le_of_bellman_le hE hb hα.le hasmp1 hadm_low (fun m ↦ ?_) j
    have hbell_m := hbell.2.2.1 (L - 1) hLm1 m
    obtain ⟨hβ_last, hδ_last⟩ := h_all_low (L - 1) hLm1
    rwa [Nat.sub_add_cancel h1L, hbell.2.2.2, hβ_last, hδ_last] at hbell_m
  have hback : ∀ d : ℕ, d ≤ L - 1 → VecLe p_stat (run.p k (L - 1 - d)) := by
    intro d
    induction d with
    | zero => intro _; simpa using hp_last
    | succ d ih =>
      intro hd j
      have hidx : L - 1 - (d + 1) < L := by omega
      have hsucc : L - 1 - (d + 1) + 1 = L - 1 - d := by omega
      have hbell_j := hbell.2.2.1 (L - 1 - (d + 1)) hidx j
      obtain ⟨hβ_idx, hδ_idx⟩ := h_all_low (L - 1 - (d + 1)) hidx
      rw [hsucc, hβ_idx, hδ_idx] at hbell_j
      have hsum_le : (∑ i : ι, p_stat i * A_low i j) ≤
          ∑ i : ι, run.p k (L - 1 - d) i * A_low i j :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (ih (by omega) i) (sysMatrix_nonneg hb hadm_low i j)
      rw [hp_stat_eq j]
      linarith [mul_le_mul_of_nonneg_left hsum_le hα.le]
  have hp_ge : VecLe p_stat (run.p k 0) := by
    simpa using hback (L - 1) le_rfl
  exact funext fun j ↦ le_antisymm (hp_le j) (hp_ge j)

/-- **One-step Lyapunov decrease in `\mathcal{A}`** (`theory.tex:89`, `proof.tex:197-205`):
whenever `(run.β k 0, run.δ k 0) \in \mathcal{A}` and `run.x k \gneqq 0`:
1. The regularized objective `\bar{R}_\epsilon` decreases strictly unconditionally for all
   `0 < \alpha \le 1` and `0 < \epsilon`;
2. The discrete Lyapunov inequality
   `\bar{R}(x(k+1)) + \epsilon (\sum_i p^*_i(0|k+1) - \sum_i p^*_i(0|k)) < \bar{R}(x(k))` holds,
   implying `\bar{R}(x(k+1)) < \bar{R}(x(k))` whenever `\sum_i p^*_i(0|k+1) \le \sum_i p^*_i(0|k)`.
-/
theorem closedLoop_lyapunov_decrease_of_stabilizing {E : Finset (ι × ι)}
    (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {W : ι → ι → ℝ} {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {α ε Γ_bar : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) (hΓ : 0 ≤ Γ_bar)
    (hasmp1 : SatisfiesAssumption1 E h β_high δ_low α) {L : ℕ}
    {β_init : ι → ι → ℝ} {δ_init : ι → ℝ}
    (hinit : IsAdmissibleRate E β_low β_high δ_low δ_high β_init δ_init)
    {x₀ : ι → ℝ} (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1)
    {run : ClosedLoopMpcRun ι}
    (hrun : IsClosedLoopMpcRun E h W Δ_bar β_low δ_high c α ε Γ_bar L β_init δ_init x₀ run)
    {k : ℕ} (hstab : (run.β k 0, run.δ k 0) ∈ stabilizingSet E β_low β_high δ_low δ_high c)
    (hx_pos : VecLt 0 (run.x k)) :
    regRiskBound ε (run.p (k + 1)) (run.x (k + 1)) < regRiskBound ε (run.p k) (run.x k) ∧
      riskBound (run.p (k + 1)) (run.x (k + 1)) +
        ε * ((∑ i : ι, run.p (k + 1) 0 i) - ∑ i : ι, run.p k 0 i) <
          riskBound (run.p k) (run.x k) := by
  classical
  have hstep_props := closedLoopMpcRun_mem_unitCube_and_admissible hE hb hinit hx₀ hrun
  have hprev_k : IsAdmissibleRate E β_low β_high δ_low δ_high
      (if k = 0 then β_init else run.β (k - 1) 0)
      (if k = 0 then δ_init else run.δ (k - 1) 0) := by
    split_ifs with h0
    · exact hinit
    · exact (hstep_props (k - 1)).2.1
  have hopt_k := hrun.2.2 k
  have hopt_k1 := hrun.2.2 (k + 1)
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel] at hopt_k1
  have h1L : 1 ≤ L := hopt_k.1.2.1
  have hshift_feas := recursive_feasibility_step hb hΓ hprev_k hopt_k.1
  have hopt_le : regRiskBound ε (run.p (k + 1)) (run.x (k + 1)) ≤
      regRiskBound ε (fun ℓ ↦ if ℓ + 1 ≤ L then run.p k (ℓ + 1) else run.p k L)
        (run.x (k + 1)) :=
    hopt_k1.2 _ _ _ hshift_feas
  simp only [regRiskBound_def, Nat.zero_add, h1L, ↓reduceIte] at hopt_le
  have hp0_le_stat := opt_p0_le_resolvent hE hb (fun i ↦ (hc i).le) hα hε hasmp1 hprev_k
    (fun i ↦ ((hstep_props k).1 i).1) hopt_k
  have hp1_le_p0 := opt_p1_le_p0 hb (fun i ↦ (hc i).le) hα hε hprev_k
    (fun i ↦ ((hstep_props k).1 i).1) hopt_k
  have hlyap_coeff : ∀ j : ι, 0 < c j - (1 - α) * run.p k 0 j := fun j ↦ by
    have h1 := stabilizingSet_lyapunov_pos hE hb hα hasmp1 hstab j
    have h2 : (1 - α) * run.p k 0 j ≤
        (1 - α) * ∑ i : ι, c i * (1 - α • sysMatrix E h (run.β k 0) (run.δ k 0))⁻¹ i j :=
      mul_le_mul_of_nonneg_left (hp0_le_stat j) (sub_nonneg.mpr hα1)
    linarith
  have hx1_le : ∀ j : ι, run.x (k + 1) j ≤
      (sysMatrix E h (run.β k 0) (run.δ k 0) *ᵥ run.x k) j := by
    intro j
    rw [hrun.2.1 k, nlStep_def, Matrix.sub_mulVec, Pi.sub_apply]
    have hB_nn : 0 ≤ (nlMatrix E h (run.β k 0) (run.x k) *ᵥ run.x k) j := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      simp only [nlMatrix_apply]
      split_ifs with hm
      · have hβ_nn : 0 ≤ run.β k 0 j i :=
          le_trans (hb.2.1 (j, i) hm).1.le (((hstep_props k).2.1).1 (j, i) hm).1
        exact mul_nonneg (mul_nonneg (mul_nonneg hb.1.le ((hstep_props k).1 j).1) hβ_nn)
          ((hstep_props k).1 i).1
      · simp
    linarith
  have hbell0 := prop2_bellman_eq hb (fun i ↦ (hc i).le) hα hε hprev_k
    (fun i ↦ ((hstep_props k).1 i).1) hopt_k 0 h1L
  simp only [Nat.zero_add] at hbell0
  have hinner_le : α * ∑ j : ι, run.p k 1 j * run.x (k + 1) j ≤
      ∑ i : ι, (run.p k 0 i - c i) * run.x k i := by
    calc
      α * ∑ j : ι, run.p k 1 j * run.x (k + 1) j
        ≤ α * ∑ j : ι, run.p k 1 j * (sysMatrix E h (run.β k 0) (run.δ k 0) *ᵥ run.x k) j := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hα.le
          exact mul_le_mul_of_nonneg_left (hx1_le j) (hopt_k.1.2.2.1 1 h1L j)
      _ = ∑ i : ι, (α * ∑ j : ι, run.p k 1 j * sysMatrix E h (run.β k 0) (run.δ k 0) j i) *
            run.x k i := by
          simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : ι, (run.p k 0 i - c i) * run.x k i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi := hbell0 i
          rw [hi]
          ring
  have hquad_pos : 0 < ∑ i : ι, (c i - (1 - α) * run.p k 0 i) * run.x k i := by
    rcases hx_pos with ⟨hx_nn, i₀, hi₀⟩
    exact lt_of_lt_of_le (mul_pos (hlyap_coeff i₀) hi₀)
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hlyap_coeff i).le (hx_nn i))
        (Finset.mem_univ i₀))
  have hrisk_strict : ∑ j : ι, run.p k 1 j * run.x (k + 1) j <
      ∑ i : ι, run.p k 0 i * run.x k i := by
    have hdiff : α * ((∑ i : ι, run.p k 0 i * run.x k i) -
        ∑ j : ι, run.p k 1 j * run.x (k + 1) j) ≥
        ∑ i : ι, (c i - (1 - α) * run.p k 0 i) * run.x k i := by
      have hid : α * (∑ i : ι, run.p k 0 i * run.x k i) -
          ∑ i : ι, (run.p k 0 i - c i) * run.x k i =
          ∑ i : ι, (c i - (1 - α) * run.p k 0 i) * run.x k i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    nlinarith
  have hsum_p1_le : ∑ j : ι, run.p k 1 j ≤ ∑ i : ι, run.p k 0 i :=
    Finset.sum_le_sum fun i _ ↦ hp1_le_p0 i
  have hreg_lt : regRiskBound ε (run.p (k + 1)) (run.x (k + 1)) <
      regRiskBound ε (run.p k) (run.x k) := by
    have hshift_lt : (∑ j : ι, run.p k 1 j * (run.x (k + 1) j + ε)) <
        regRiskBound ε (run.p k) (run.x k) := by
      rw [regRiskBound_eq_riskBound_add, riskBound_def]
      have h1 : (∑ j : ι, run.p k 1 j * (run.x (k + 1) j + ε)) =
          (∑ j : ι, run.p k 1 j * run.x (k + 1) j) + ε * ∑ j : ι, run.p k 1 j := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
      rw [h1]
      nlinarith
    exact lt_of_le_of_lt hopt_le hshift_lt
  refine ⟨hreg_lt, ?_⟩
  rw [regRiskBound_eq_riskBound_add, regRiskBound_eq_riskBound_add] at hreg_lt
  linarith

/-- **Theorem 9** (`theory.tex:88-91`, `proof.tex:160-206`):
1. Under Assumption 5 (`SatisfiesAssumption1`), the relaxed optimal control problem Eq. (12) is
   recursively feasible at every closed-loop time step `k \in \mathbb{N}` via the one-step shifted
   policy;
2. Under Assumption 7 (`SatisfiesAssumption2`), once `k \ge \lceil \Gamma(\overline{A},
   \underline{A}) / \overline{\Gamma} \rceil`, the applied rate pair reaches
   `(\underline{\beta}, \overline{\delta}) \in \mathcal{A}` and for every nonzero state
   `x(k) \gneqq 0` both the regularized objective `\bar{R}_\epsilon` and the unregularized risk
   bound `\bar{R}` decrease strictly at every step (`\bar{R}_\epsilon(p(\cdot|k+1), x(k+1)) <
   \bar{R}_\epsilon(p(\cdot|k), x(k))` and `\bar{R}(p(\cdot|k+1), x(k+1)) <
   \bar{R}(p(\cdot|k), x(k))`). -/
theorem thm1_recursive_feasibility_and_stability {E : Finset (ι × ι)} (hE : ∀ e ∈ E, e.1 ≠ e.2)
    {h : ℝ} {W : ι → ι → ℝ} (hW : ∀ i j : ι, (i = j ∨ (i, j) ∈ E) → 0 ≤ W i j)
    {β_low β_high : ι → ι → ℝ} {δ_low δ_high Δ_bar : ι → ℝ}
    (hb : IsValidRateBounds E h β_low β_high δ_low δ_high Δ_bar)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {α ε Γ_bar : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) (hΓ : 0 < Γ_bar)
    (hasmp1 : SatisfiesAssumption1 E h β_high δ_low α)
    (hasmp2 : SatisfiesAssumption2 E β_low β_high δ_low δ_high c) {L : ℕ} (hL : 1 ≤ L)
    {x₀ : ι → ℝ} (hx₀ : ∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) :
    (∃ (p : ℕ → ι → ℝ) (β_plan : ℕ → ι → ι → ℝ) (δ_plan : ℕ → ι → ℝ),
      IsRelaxedOcpFeasible E h W Δ_bar β_low δ_high c α Γ_bar L
        β_high δ_low p β_plan δ_plan) ∧
    (∀ (β_prev : ι → ι → ℝ) (δ_prev : ι → ℝ)
       (p : ℕ → ι → ℝ) (β_plan : ℕ → ι → ι → ℝ) (δ_plan : ℕ → ι → ℝ),
      IsAdmissibleRate E β_low β_high δ_low δ_high β_prev δ_prev →
      IsRelaxedOcpFeasible E h W Δ_bar β_low δ_high c α Γ_bar L
        β_prev δ_prev p β_plan δ_plan →
      ∃ (p_next : ℕ → ι → ℝ) (β_next : ℕ → ι → ι → ℝ) (δ_next : ℕ → ι → ℝ),
        IsRelaxedOcpFeasible E h W Δ_bar β_low δ_high c α Γ_bar L
          (β_plan 0) (δ_plan 0) p_next β_next δ_next) ∧
    (∀ (run : ClosedLoopMpcRun ι),
      IsClosedLoopMpcRun E h W Δ_bar β_low δ_high c α ε Γ_bar L β_high δ_low x₀ run →
      ∀ k : ℕ, Nat.ceil (resourceCost E W Δ_bar β_high δ_low β_low δ_high / Γ_bar) ≤ k →
        (run.β k 0 = β_low ∧ run.δ k 0 = δ_high) ∧
        (run.β k 0, run.δ k 0) ∈ stabilizingSet E β_low β_high δ_low δ_high c ∧
        (VecLt 0 (run.x k) →
          regRiskBound ε (run.p (k + 1)) (run.x (k + 1)) < regRiskBound ε (run.p k) (run.x k) ∧
          riskBound (run.p (k + 1)) (run.x (k + 1)) < riskBound (run.p k) (run.x k))) := by
  classical
  have hinit := isAdmissibleRate_high hb
  refine ⟨initial_relaxedOcp_feasible hE hb (fun i ↦ (hc i).le) hα.le hΓ.le hasmp1 hL hinit,
    fun β_prev δ_prev p β_plan δ_plan hprev hfeas ↦
      ⟨_, _, _, recursive_feasibility_step hb hΓ.le hprev hfeas⟩,
    fun run hrun k hk ↦ ?_⟩
  have hk_low := closedLoop_eq_low_of_ge hE hW hb hc hα hε hΓ hx₀ hrun hk
  have hk1_low :=
    closedLoop_eq_low_of_ge hE hW hb hc hα hε hΓ hx₀ hrun (Nat.le_succ_of_le hk)
  have hstab : (run.β k 0, run.δ k 0) ∈ stabilizingSet E β_low β_high δ_low δ_high c := by
    rw [hk_low.1, hk_low.2]
    exact low_mem_stabilizingSet_of_assumption2 hb (fun i ↦ (hc i).le) hasmp2
  refine ⟨hk_low, hstab, fun hx_pos ↦ ?_⟩
  obtain ⟨hreg_lt, hlyap⟩ := closedLoop_lyapunov_decrease_of_stabilizing
    hE hb hc hα hα1 hε hΓ.le hasmp1 hinit hx₀ hrun hstab hx_pos
  have hp_k := closedLoop_p0_eq_resolvent_of_eq_low hE hb (fun i ↦ (hc i).le) hα hε
    hasmp1 hinit hx₀ hrun hk_low
  have hp_k1 := closedLoop_p0_eq_resolvent_of_eq_low hE hb (fun i ↦ (hc i).le) hα hε
    hasmp1 hinit hx₀ hrun hk1_low
  have hp_eq : run.p (k + 1) 0 = run.p k 0 := hp_k1.trans hp_k.symm
  rw [hp_eq, sub_self, mul_zero, add_zero] at hlyap
  exact ⟨hreg_lt, hlyap⟩

end Theorem1Stability

end Papers.arxiv_2210_15798
