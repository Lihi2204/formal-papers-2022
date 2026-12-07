module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick, "Distributionally Robust Model Predictive
Control with Total Variation Distance", arXiv:2203.12062 (v3), https://arxiv.org/abs/2203.12062.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Control.InvariantSet
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import PaperLib.Probability.Decision.TotalVariationAmbiguity
public import PaperLib.Probability.ProbabilityMassFunction.Subdistribution

import Mathlib.Tactic.Linarith

/-!
# Problem Formulation and Batch Trajectory Unwinding (`arXiv:2203.12062v3`)

Formalization of Section 3 (`Problem formulation`) and Appendix A (`Batch matrices`) of
Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick, *"Distributionally Robust Model
Predictive Control with Total Variation Distance"* (`arXiv:2203.12062v3`,
`main.tex`).

## Main declarations

- **System, polyhedral state constraints, and scenario trajectories**:
  `Papers.arxiv_2203_12062.stateConstraintSet`, `Papers.arxiv_2203_12062.stateTrajectory`,
  `Papers.arxiv_2203_12062.nominalTrajectory`, `Papers.arxiv_2203_12062.jointPmf`,
  `Papers.arxiv_2203_12062.scenarioDisturbance`, `Papers.arxiv_2203_12062.scenarioState`,
  `Papers.arxiv_2203_12062.neZero_of_isProbDist`,
  `Papers.arxiv_2203_12062.nonempty_scenarioFin`,
  `Papers.arxiv_2203_12062.isProbDist_jointPmf`,
  `Papers.arxiv_2203_12062.jointPmf_eq_iidPMF`,
  `Papers.arxiv_2203_12062.toPMF_jointPmf_eq_iidPMF`,
  `Papers.arxiv_2203_12062.scenarioState_prefix_eq`.
- **Batch matrices and trajectory unwinding**:
  `Papers.arxiv_2203_12062.stackedControl`, `Papers.arxiv_2203_12062.batchB`,
  `Papers.arxiv_2203_12062.batchD`, `Papers.arxiv_2203_12062.stackedDisturbance`,
  `Papers.arxiv_2203_12062.nominalTrajectory_eq_pow_add_batchB`,
  `Papers.arxiv_2203_12062.scenarioState_eq_nominal_add_batchD`,
  `Papers.arxiv_2203_12062.scenarioState_eq_batch`.
- **Distributionally robust chance constraints and Problem 1**:
  `Papers.arxiv_2203_12062.unsafeIndicator`,
  `Papers.arxiv_2203_12062.sum_safe_indicator_eq_one_sub`,
  `Papers.arxiv_2203_12062.drcc_iff_tvRisk_unsafeIndicator_le`,
  `Papers.arxiv_2203_12062.forall_mem_tvAmbiguitySet_safe_iff_tvRisk_unsafeIndicator_le`,
  `Papers.arxiv_2203_12062.problem1Objective`,
  `Papers.arxiv_2203_12062.problem1Objective_eq_sum_scenarioState`,
  `Papers.arxiv_2203_12062.IsProblem1Feasible`,
  `Papers.arxiv_2203_12062.exists_isProblem1Feasible_fin2`.

## Source correspondence

-  (discrete-time linear system with additive disturbance):
  `Papers.arxiv_2203_12062.stateTrajectory`, `Papers.arxiv_2203_12062.nominalTrajectory`.
-  (discrete i.i.d. process noise pmf):
  `Papers.arxiv_2203_12062.jointPmf`, `Papers.arxiv_2203_12062.neZero_of_isProbDist`,
  `Papers.arxiv_2203_12062.nonempty_scenarioFin`,
  `Papers.arxiv_2203_12062.isProbDist_jointPmf`,
  `Papers.arxiv_2203_12062.jointPmf_eq_iidPMF`.
-  (polyhedral state constraint set and DRCC equivalence):
  `Papers.arxiv_2203_12062.stateConstraintSet`,
  `Papers.arxiv_2203_12062.unsafeIndicator`,
  `Papers.arxiv_2203_12062.sum_safe_indicator_eq_one_sub`,
  `Papers.arxiv_2203_12062.drcc_iff_tvRisk_unsafeIndicator_le`.
-  (distributionally robust MPC problem):
  `Papers.arxiv_2203_12062.problem1Objective`,
  `Papers.arxiv_2203_12062.problem1Objective_eq_sum_scenarioState`,
  `Papers.arxiv_2203_12062.IsProblem1Feasible`.
-  (batch state-update matrices and trajectory unwinding):
  `Papers.arxiv_2203_12062.stackedControl`, `Papers.arxiv_2203_12062.batchB`,
  `Papers.arxiv_2203_12062.batchD`, `Papers.arxiv_2203_12062.stackedDisturbance`,
  `Papers.arxiv_2203_12062.nominalTrajectory_eq_pow_add_batchB`,
  `Papers.arxiv_2203_12062.scenarioState_eq_nominal_add_batchD`,
  `Papers.arxiv_2203_12062.scenarioState_eq_batch`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2203_12062

/-! ### State constraints, trajectories, and i.i.d. scenario distributions -/

section SystemAndScenarios

/-- Polyhedral state constraint set $\{x \in \mathbb{R}^{n_x} \mid F_x x \le g_x\}$ defined by
`F_x : Matrix (Fin r) (Fin n_x) ℝ` and `g_x : Fin r → ℝ`. -/
def stateConstraintSet {r n_x : ℕ} (F_x : Matrix (Fin r) (Fin n_x) ℝ) (g_x : Fin r → ℝ) :
    Set (Fin n_x → ℝ) :=
  Matrix.matrixPolyhedron F_x g_x

/-- Definitional equality for `Papers.arxiv_2203_12062.stateConstraintSet`. -/
lemma stateConstraintSet_def {r n_x : ℕ} (F_x : Matrix (Fin r) (Fin n_x) ℝ) (g_x : Fin r → ℝ) :
    stateConstraintSet F_x g_x = Matrix.matrixPolyhedron F_x g_x :=
  rfl

/-- Membership in `Papers.arxiv_2203_12062.stateConstraintSet F_x g_x` holds if and only if
`F_x *ᵥ x ≤ g_x`. -/
@[simp, grind =]
lemma mem_stateConstraintSet_iff {r n_x : ℕ} {F_x : Matrix (Fin r) (Fin n_x) ℝ}
    {g_x : Fin r → ℝ} {x : Fin n_x → ℝ} :
    x ∈ stateConstraintSet F_x g_x ↔ F_x *ᵥ x ≤ g_x :=
  Matrix.mem_matrixPolyhedron_iff

/-- Decidable membership instance for `Papers.arxiv_2203_12062.stateConstraintSet`. -/
noncomputable instance instDecidableMemStateConstraintSet {r n_x : ℕ}
    (F_x : Matrix (Fin r) (Fin n_x) ℝ) (g_x : Fin r → ℝ) :
    DecidablePred (· ∈ stateConstraintSet F_x g_x) :=
  fun x ↦ decidable_of_iff (F_x *ᵥ x ≤ g_x) mem_stateConstraintSet_iff.symm

/-- Discrete-time linear state trajectory $x_{k+1} = A x_k + B u_k + D \delta_k$ starting at
`x₀ : Fin n_x → ℝ` under control sequence `u` and disturbance sequence `δ`. -/
def stateTrajectory {n_x n_u n_d : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (D : Matrix (Fin n_x) (Fin n_d) ℝ)
    (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) (δ : ℕ → Fin n_d → ℝ) :
    ℕ → Fin n_x → ℝ :=
  Matrix.disturbanceTrajectory A B D x₀ u δ

/-- Definitional equality for `Papers.arxiv_2203_12062.stateTrajectory`. -/
lemma stateTrajectory_def {n_x n_u n_d : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (D : Matrix (Fin n_x) (Fin n_d) ℝ)
    (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) (δ : ℕ → Fin n_d → ℝ) :
    stateTrajectory A B D x₀ u δ = Matrix.disturbanceTrajectory A B D x₀ u δ :=
  rfl

/-- At step `0`, `Papers.arxiv_2203_12062.stateTrajectory` evaluates to the initial state
`x₀`. -/
@[simp, grind =]
lemma stateTrajectory_zero {n_x n_u n_d : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (D : Matrix (Fin n_x) (Fin n_d) ℝ)
    (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) (δ : ℕ → Fin n_d → ℝ) :
    stateTrajectory A B D x₀ u δ 0 = x₀ :=
  rfl

/-- One-step transition identity for `Papers.arxiv_2203_12062.stateTrajectory`. -/
@[simp, grind =]
lemma stateTrajectory_succ {n_x n_u n_d : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (D : Matrix (Fin n_x) (Fin n_d) ℝ)
    (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) (δ : ℕ → Fin n_d → ℝ) (k : ℕ) :
    stateTrajectory A B D x₀ u δ (k + 1) =
      A *ᵥ stateTrajectory A B D x₀ u δ k + B *ᵥ u k + D *ᵥ δ k :=
  rfl

/-- Disturbance-free nominal state trajectory $\tilde{x}_{k+1} = A \tilde{x}_k + B u_k$ starting
at `x₀ : Fin n_x → ℝ`. -/
def nominalTrajectory {n_x n_u : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) :
    ℕ → Fin n_x → ℝ :=
  Matrix.controlTrajectory A B x₀ u

/-- Definitional equality for `Papers.arxiv_2203_12062.nominalTrajectory`. -/
lemma nominalTrajectory_def {n_x n_u : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) :
    nominalTrajectory A B x₀ u = Matrix.controlTrajectory A B x₀ u :=
  rfl

/-- At step `0`, `Papers.arxiv_2203_12062.nominalTrajectory` evaluates to the initial state
`x₀`. -/
@[simp, grind =]
lemma nominalTrajectory_zero {n_x n_u : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) :
    nominalTrajectory A B x₀ u 0 = x₀ :=
  rfl

/-- One-step transition identity for `Papers.arxiv_2203_12062.nominalTrajectory`. -/
@[simp, grind =]
lemma nominalTrajectory_succ {n_x n_u : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) (k : ℕ) :
    nominalTrajectory A B x₀ u (k + 1) = A *ᵥ nominalTrajectory A B x₀ u k + B *ᵥ u k :=
  rfl

/-- Joint probability mass function $p_k(j) = \prod_{t=0}^{k-1} p(j_t)$ of $k$ i.i.d. samples from
a discrete distribution `p : Fin J → ℝ`. -/
def jointPmf {J : ℕ} (p : Fin J → ℝ) (k : ℕ) : (Fin k → Fin J) → ℝ :=
  fun j ↦ ∏ t : Fin k, p (j t)

/-- Definitional equality for `Papers.arxiv_2203_12062.jointPmf`. -/
lemma jointPmf_def {J : ℕ} (p : Fin J → ℝ) (k : ℕ) :
    jointPmf p k = fun j ↦ ∏ t : Fin k, p (j t) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2203_12062.jointPmf`. -/
@[simp, grind =]
lemma jointPmf_apply {J : ℕ} (p : Fin J → ℝ) (k : ℕ) (j : Fin k → Fin J) :
    jointPmf p k j = ∏ t : Fin k, p (j t) :=
  rfl

/-- Infinite disturbance sequence on `ℕ` realized by a finite-horizon scenario `j : Fin k → Fin J`
over support atoms `δ_vals : Fin J → Fin n_d → ℝ`, padded with `0` for `t ≥ k`. -/
def scenarioDisturbance {J n_d : ℕ} (δ_vals : Fin J → Fin n_d → ℝ) {k : ℕ}
    (j : Fin k → Fin J) : ℕ → Fin n_d → ℝ :=
  fun t ↦ if ht : t < k then δ_vals (j ⟨t, ht⟩) else 0

/-- Definitional equality for `Papers.arxiv_2203_12062.scenarioDisturbance`. -/
lemma scenarioDisturbance_def {J n_d : ℕ} (δ_vals : Fin J → Fin n_d → ℝ) {k : ℕ}
    (j : Fin k → Fin J) :
    scenarioDisturbance δ_vals j = fun t ↦ if ht : t < k then δ_vals (j ⟨t, ht⟩) else 0 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2203_12062.scenarioDisturbance`. -/
@[simp, grind =]
lemma scenarioDisturbance_apply {J n_d : ℕ} (δ_vals : Fin J → Fin n_d → ℝ) {k : ℕ}
    (j : Fin k → Fin J) (t : ℕ) :
    scenarioDisturbance δ_vals j t = if ht : t < k then δ_vals (j ⟨t, ht⟩) else 0 :=
  rfl

/-- State at horizon `k` along disturbance scenario `j : Fin k → Fin J`. -/
def scenarioState {n_x n_u n_d J : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (D : Matrix (Fin n_x) (Fin n_d) ℝ)
    (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) (δ_vals : Fin J → Fin n_d → ℝ)
    (k : ℕ) (j : Fin k → Fin J) : Fin n_x → ℝ :=
  stateTrajectory A B D x₀ u (scenarioDisturbance δ_vals j) k

/-- Definitional equality for `Papers.arxiv_2203_12062.scenarioState`. -/
lemma scenarioState_def {n_x n_u n_d J : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (D : Matrix (Fin n_x) (Fin n_d) ℝ)
    (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) (δ_vals : Fin J → Fin n_d → ℝ)
    (k : ℕ) (j : Fin k → Fin J) :
    scenarioState A B D x₀ u δ_vals k j =
      stateTrajectory A B D x₀ u (scenarioDisturbance δ_vals j) k :=
  rfl

/-- At horizon `0`, `Papers.arxiv_2203_12062.scenarioState` equals the initial state `x₀`. -/
@[simp, grind =]
lemma scenarioState_zero {n_x n_u n_d J : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (D : Matrix (Fin n_x) (Fin n_d) ℝ)
    (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) (δ_vals : Fin J → Fin n_d → ℝ)
    (j : Fin 0 → Fin J) :
    scenarioState A B D x₀ u δ_vals 0 j = x₀ :=
  rfl

/-- Any finite support `Fin J` carrying a probability distribution has `NeZero J`. -/
theorem neZero_of_isProbDist {J : ℕ} {p : Fin J → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) : NeZero J := by
  obtain ⟨i⟩ := hp.nonempty
  exact ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩

/-- For `NeZero J`, the scenario index type `Fin k → Fin J` is nonempty for every `k : ℕ`. -/
theorem nonempty_scenarioFin (J k : ℕ) [NeZero J] : Nonempty (Fin k → Fin J) :=
  ⟨fun _ ↦ ⟨0, NeZero.pos J⟩⟩

/-- If `p : Fin J → ℝ` is a probability distribution, then `jointPmf p k` is a probability
distribution on `Fin k → Fin J`. -/
theorem isProbDist_jointPmf {J : ℕ} {p : Fin J → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (k : ℕ) :
    ProbabilityTheory.IsProbDist (jointPmf p k) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun j ↦ Finset.prod_nonneg fun t _ ↦ hp.nonneg (j t), ?_⟩
  simp_rw [jointPmf_apply]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ ↦ hp.sum_eq_one

/-- The `PMF` induced by `jointPmf p k` equals the `k`-fold i.i.d. product
`PMF.iidPMF k hp.toPMF`. -/
theorem toPMF_jointPmf_eq_iidPMF {J : ℕ} {p : Fin J → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (k : ℕ) :
    (isProbDist_jointPmf hp k).toPMF = PMF.iidPMF k hp.toPMF := by
  ext j
  rw [ProbabilityTheory.IsProbDist.toPMF_apply, jointPmf_apply, PMF.iidPMF_apply,
    ENNReal.ofReal_prod_of_nonneg fun t _ ↦ hp.nonneg (j t)]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  exact (hp.toPMF_apply (j t)).symm

/-- The real-valued distribution `jointPmf p k` equals `(PMF.iidPMF k hp.toPMF).toProbDist`. -/
theorem jointPmf_eq_iidPMF {J : ℕ} {p : Fin J → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (k : ℕ) :
    jointPmf p k = (PMF.iidPMF k hp.toPMF).toProbDist := by
  rw [← toPMF_jointPmf_eq_iidPMF hp k, ProbabilityTheory.IsProbDist.toProbDist_toPMF]

/-- Strict causality prefix property: for `k ≤ N`, the state at step `k` along a horizon-`N`
scenario `j : Fin N → Fin J` depends only on the length-`k` prefix `j ∘ Fin.castLE hk`. -/
theorem scenarioState_prefix_eq {n_x n_u n_d J : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (D : Matrix (Fin n_x) (Fin n_d) ℝ)
    (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) (δ_vals : Fin J → Fin n_d → ℝ)
    {k N : ℕ} (hk : k ≤ N) (j : Fin N → Fin J) :
    scenarioState A B D x₀ u δ_vals k (j ∘ Fin.castLE hk) =
      stateTrajectory A B D x₀ u (scenarioDisturbance δ_vals j) k := by
  rw [scenarioState_def, stateTrajectory_def, stateTrajectory_def]
  refine Matrix.disturbanceTrajectory_congr (fun _ _ ↦ rfl) fun t ht ↦ ?_
  have htN : t < N := lt_of_lt_of_le ht hk
  rw [scenarioDisturbance_apply, scenarioDisturbance_apply,
    dite_eq_left ht, dite_eq_left htN]
  rfl

/-- One-step transition identity for `Papers.arxiv_2203_12062.scenarioState`. -/
@[simp, grind =]
lemma scenarioState_succ {n_x n_u n_d J : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (D : Matrix (Fin n_x) (Fin n_d) ℝ)
    (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) (δ_vals : Fin J → Fin n_d → ℝ)
    (k : ℕ) (j : Fin (k + 1) → Fin J) :
    scenarioState A B D x₀ u δ_vals (k + 1) j =
      A *ᵥ scenarioState A B D x₀ u δ_vals k (j ∘ Fin.castSucc) + B *ᵥ u k +
        D *ᵥ δ_vals (j (Fin.last k)) := by
  rw [scenarioState_def, stateTrajectory_succ]
  have hpre : stateTrajectory A B D x₀ u (scenarioDisturbance δ_vals j) k =
      scenarioState A B D x₀ u δ_vals k (j ∘ Fin.castSucc) :=
    (scenarioState_prefix_eq A B D x₀ u δ_vals (Nat.le_succ k) j).symm
  have hlast : scenarioDisturbance δ_vals j k = δ_vals (j (Fin.last k)) := by
    rw [scenarioDisturbance_apply, dite_eq_left (Nat.lt_succ_self k)]
    rfl
  rw [hpre, hlast]

end SystemAndScenarios

/-! ### Batch matrices and trajectory unwinding -/

section BatchMatrices

/-- Horizon-`k` stacked control vector $\bar{u}_k \in \mathbb{R}^{k n_u}$ indexed by
`Fin k × Fin n_u`. -/
def stackedControl {n_u : ℕ} (u : ℕ → Fin n_u → ℝ) (k : ℕ) : Fin k × Fin n_u → ℝ :=
  fun ⟨t, l⟩ ↦ u t.1 l

/-- Definitional equality for `Papers.arxiv_2203_12062.stackedControl`. -/
lemma stackedControl_def {n_u : ℕ} (u : ℕ → Fin n_u → ℝ) (k : ℕ) :
    stackedControl u k = fun ⟨t, l⟩ ↦ u t.1 l :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2203_12062.stackedControl`. -/
@[simp, grind =]
lemma stackedControl_apply {n_u : ℕ} (u : ℕ → Fin n_u → ℝ) (k : ℕ) (p : Fin k × Fin n_u) :
    stackedControl u k p = u p.1.1 p.2 :=
  rfl

/-- Batch control matrix $\boldsymbol{B}_k = [A^{k-1} B \ \cdots \ B] \in
\mathbb{R}^{n_x \times k n_u}$. -/
def batchB {n_x n_u : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (k : ℕ) : Matrix (Fin n_x) (Fin k × Fin n_u) ℝ :=
  Matrix.of fun i ⟨t, l⟩ ↦ (A ^ (k - 1 - t.1) * B) i l

/-- Definitional equality for `Papers.arxiv_2203_12062.batchB`. -/
lemma batchB_def {n_x n_u : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (k : ℕ) :
    batchB A B k = Matrix.of fun i ⟨t, l⟩ ↦ (A ^ (k - 1 - t.1) * B) i l :=
  rfl

/-- Entry evaluation of `Papers.arxiv_2203_12062.batchB`. -/
@[simp, grind =]
lemma batchB_apply {n_x n_u : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B : Matrix (Fin n_x) (Fin n_u) ℝ) (k : ℕ) (i : Fin n_x) (p : Fin k × Fin n_u) :
    batchB A B k i p = (A ^ (k - 1 - p.1.1) * B) i p.2 :=
  rfl

/-- Batch disturbance matrix $\boldsymbol{D}_k = [A^{k-1} D \ \cdots \ D] \in
\mathbb{R}^{n_x \times k n_d}$. -/
def batchD {n_x n_d : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (k : ℕ) : Matrix (Fin n_x) (Fin k × Fin n_d) ℝ :=
  Matrix.of fun i ⟨t, l⟩ ↦ (A ^ (k - 1 - t.1) * D) i l

/-- Definitional equality for `Papers.arxiv_2203_12062.batchD`. -/
lemma batchD_def {n_x n_d : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (k : ℕ) :
    batchD A D k = Matrix.of fun i ⟨t, l⟩ ↦ (A ^ (k - 1 - t.1) * D) i l :=
  rfl

/-- Entry evaluation of `Papers.arxiv_2203_12062.batchD`. -/
@[simp, grind =]
lemma batchD_apply {n_x n_d : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (k : ℕ) (i : Fin n_x) (p : Fin k × Fin n_d) :
    batchD A D k i p = (A ^ (k - 1 - p.1.1) * D) i p.2 :=
  rfl

/-- Horizon-`k` stacked disturbance realization $\bar{\delta}_k^j \in \mathbb{R}^{k n_d}$ for a
scenario `j : Fin k → Fin J`. -/
def stackedDisturbance {J n_d : ℕ} (δ_vals : Fin J → Fin n_d → ℝ) (k : ℕ)
    (j : Fin k → Fin J) : Fin k × Fin n_d → ℝ :=
  fun ⟨t, l⟩ ↦ δ_vals (j t) l

/-- Definitional equality for `Papers.arxiv_2203_12062.stackedDisturbance`. -/
lemma stackedDisturbance_def {J n_d : ℕ} (δ_vals : Fin J → Fin n_d → ℝ) (k : ℕ)
    (j : Fin k → Fin J) :
    stackedDisturbance δ_vals k j = fun ⟨t, l⟩ ↦ δ_vals (j t) l :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2203_12062.stackedDisturbance`. -/
@[simp, grind =]
lemma stackedDisturbance_apply {J n_d : ℕ} (δ_vals : Fin J → Fin n_d → ℝ) (k : ℕ)
    (j : Fin k → Fin J) (p : Fin k × Fin n_d) :
    stackedDisturbance δ_vals k j p = δ_vals (j p.1) p.2 :=
  rfl

private lemma batch_mulVec_eq_sum {n_x m : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ)
    (M : Matrix (Fin n_x) (Fin m) ℝ) (k : ℕ) (v : ℕ → Fin m → ℝ) :
    (Matrix.of (fun i (p : Fin k × Fin m) ↦ (A ^ (k - 1 - p.1.1) * M) i p.2)) *ᵥ
        (fun p : Fin k × Fin m ↦ v p.1.1 p.2) =
      ∑ t ∈ Finset.range k, (A ^ (k - 1 - t) * M) *ᵥ v t := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_apply]
  exact Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ ∑ l : Fin m, (A ^ (k - 1 - t) * M) i l * v t l) k

/-- Batch unwinding of the nominal state trajectory:
$\tilde{x}_k = A^k x_0 + \boldsymbol{B}_k \bar{u}_k$. -/
theorem nominalTrajectory_eq_pow_add_batchB {n_x n_u : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) (k : ℕ) :
    nominalTrajectory A B x₀ u k = (A ^ k) *ᵥ x₀ + batchB A B k *ᵥ stackedControl u k := by
  rw [nominalTrajectory_def, Matrix.controlTrajectory_eq_pow_add_sum, batchB_def,
    stackedControl_def]
  congr 1
  exact (batch_mulVec_eq_sum A B k u).symm

/-- Decomposition of a scenario state into nominal state plus batch disturbance response:
$x_k^j = \tilde{x}_k + \boldsymbol{D}_k \bar{\delta}_k^j$. -/
theorem scenarioState_eq_nominal_add_batchD {n_x n_u n_d J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) (δ_vals : Fin J → Fin n_d → ℝ)
    (k : ℕ) (j : Fin k → Fin J) :
    scenarioState A B D x₀ u δ_vals k j =
      nominalTrajectory A B x₀ u k + batchD A D k *ᵥ stackedDisturbance δ_vals k j := by
  rw [scenarioState_def, stateTrajectory_def, nominalTrajectory_def,
    Matrix.disturbanceTrajectory_eq_controlTrajectory_add_controlTrajectory]
  congr 1
  rw [Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add]
  have hstack : stackedDisturbance δ_vals k j =
      fun p : Fin k × Fin n_d ↦ scenarioDisturbance δ_vals j p.1.1 p.2 := by
    ext ⟨t, l⟩
    rw [stackedDisturbance_apply, scenarioDisturbance_apply, dite_eq_left t.isLt]
  rw [batchD_def, hstack, batch_mulVec_eq_sum A D k (scenarioDisturbance δ_vals j)]

/-- Full batch unwinding of a scenario state:
$x_k^j = A^k x_0 + \boldsymbol{B}_k \bar{u}_k + \boldsymbol{D}_k \bar{\delta}_k^j$. -/
theorem scenarioState_eq_batch {n_x n_u n_d J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) (δ_vals : Fin J → Fin n_d → ℝ)
    (k : ℕ) (j : Fin k → Fin J) :
    scenarioState A B D x₀ u δ_vals k j =
      (A ^ k) *ᵥ x₀ + batchB A B k *ᵥ stackedControl u k +
        batchD A D k *ᵥ stackedDisturbance δ_vals k j := by
  rw [scenarioState_eq_nominal_add_batchD, nominalTrajectory_eq_pow_add_batchB]

end BatchMatrices

/-! ### Distributionally robust chance constraints and Problem 1 -/

section ProblemFormulation

/-- Indicator of constraint violation $\mathbb{1}_{x \notin S}$, taking value `0` on `S` and `1`
outside `S`. -/
def unsafeIndicator {X : Type*} (S : Set X) [DecidablePred (· ∈ S)] (x : X) : ℝ :=
  if x ∈ S then 0 else 1

/-- Definitional equality for `Papers.arxiv_2203_12062.unsafeIndicator`. -/
lemma unsafeIndicator_def {X : Type*} (S : Set X) [DecidablePred (· ∈ S)] :
    unsafeIndicator S = fun x ↦ if x ∈ S then (0 : ℝ) else 1 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2203_12062.unsafeIndicator`. -/
@[simp, grind =]
lemma unsafeIndicator_apply {X : Type*} (S : Set X) [DecidablePred (· ∈ S)] (x : X) :
    unsafeIndicator S x = if x ∈ S then 0 else 1 :=
  rfl

/-- Complement probability identity: for any probability distribution `p` on a finite space `Ω`,
the probability of `x ω ∈ S` equals `1 - ∑ ω, p ω * unsafeIndicator S (x ω)`. -/
theorem sum_safe_indicator_eq_one_sub {Ω X : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (S : Set X) [DecidablePred (· ∈ S)]
    (x : Ω → X) :
    (∑ ω : Ω, {ω | x ω ∈ S}.indicator p ω) =
      1 - ∑ ω : Ω, p ω * unsafeIndicator S (x ω) := by
  have hpt : ∀ ω : Ω, {ω | x ω ∈ S}.indicator p ω + p ω * unsafeIndicator S (x ω) = p ω :=
    fun ω ↦ by
      by_cases hx : x ω ∈ S
      · rw [Set.indicator_of_mem (show ω ∈ {ω | x ω ∈ S} from hx), unsafeIndicator_apply,
          ite_eq_left hx, mul_zero, add_zero]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | x ω ∈ S} from hx), unsafeIndicator_apply,
          ite_eq_right hx, mul_one, zero_add]
  have hsum : (∑ ω : Ω, {ω | x ω ∈ S}.indicator p ω) +
      (∑ ω : Ω, p ω * unsafeIndicator S (x ω)) = 1 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hpt, hp.sum_eq_one]
  exact eq_sub_iff_add_eq.mpr hsum

/-- Distributionally robust chance constraint equivalence (universal form):
$\inf_{p \in \mathcal{Q}_{\mathrm{TV}}} \mathbb{P}_p(x \in S) \ge 1 - \epsilon$ holds across all
distributions in `tvAmbiguitySet q α` if and only if
$\mathrm{TVD}_{1-\alpha}(\mathbb{1}_{x \notin S}) \le \epsilon$. -/
theorem forall_mem_tvAmbiguitySet_safe_iff_tvRisk_unsafeIndicator_le
    {Ω X : Type*} [Fintype Ω] [Nonempty Ω] {q : Ω → ℝ}
    (hq : ProbabilityTheory.IsProbDist q) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (S : Set X) [DecidablePred (· ∈ S)]
    (x : Ω → X) (ε : ℝ) :
    (∀ p ∈ ProbabilityTheory.tvAmbiguitySet q α,
      1 - ε ≤ ∑ ω : Ω, {ω | x ω ∈ S}.indicator p ω) ↔
      ProbabilityTheory.tvRisk q α (fun ω ↦ unsafeIndicator S (x ω)) ≤ ε := by
  let Z : Ω → ℝ := fun ω ↦ unsafeIndicator S (x ω)
  obtain ⟨p₀, hp₀, hsum₀⟩ := (ProbabilityTheory.isGreatest_sum_mul_tvAmbiguitySet hq hα Z).1
  dsimp only at hsum₀
  have hub := (ProbabilityTheory.isGreatest_sum_mul_tvAmbiguitySet hq hα Z).2
  refine ⟨fun hsafe ↦ ?_, fun hrisk p hp ↦ ?_⟩
  · have h1 := hsafe p₀ hp₀
    rw [sum_safe_indicator_eq_one_sub hp₀.1 S x] at h1
    change 1 - ε ≤ 1 - ∑ ω : Ω, p₀ ω * Z ω at h1
    rw [hsum₀] at h1
    linarith
  · rw [sum_safe_indicator_eq_one_sub hp.1 S x]
    have hle : ∑ ω : Ω, p ω * Z ω ≤ ProbabilityTheory.tvRisk q α Z := hub ⟨p, hp, rfl⟩
    linarith

/-- Distributionally robust chance constraint equivalence:
$1 - \epsilon \le \inf_{p \in \mathcal{Q}_{\mathrm{TV}}} \mathbb{P}_p(x \in S)$ if and only if
$\mathrm{TVD}_{1-\alpha}(\mathbb{1}_{x \notin S}) \le \epsilon$. -/
theorem drcc_iff_tvRisk_unsafeIndicator_le {Ω X : Type*} [Fintype Ω] [Nonempty Ω]
    {q : Ω → ℝ} (hq : ProbabilityTheory.IsProbDist q) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (S : Set X) [DecidablePred (· ∈ S)]
    (x : Ω → X) (ε : ℝ) :
    1 - ε ≤ sInf ((fun p : Ω → ℝ ↦ ∑ ω : Ω, {ω | x ω ∈ S}.indicator p ω) ''
      ProbabilityTheory.tvAmbiguitySet q α) ↔
      ProbabilityTheory.tvRisk q α (fun ω ↦ unsafeIndicator S (x ω)) ≤ ε := by
  let Z : Ω → ℝ := fun ω ↦ unsafeIndicator S (x ω)
  let T : Set ℝ := (fun p : Ω → ℝ ↦ ∑ ω : Ω, {ω | x ω ∈ S}.indicator p ω) ''
    ProbabilityTheory.tvAmbiguitySet q α
  obtain ⟨p₀, hp₀, hsum₀⟩ := (ProbabilityTheory.isGreatest_sum_mul_tvAmbiguitySet hq hα Z).1
  dsimp only at hsum₀
  have hub := (ProbabilityTheory.isGreatest_sum_mul_tvAmbiguitySet hq hα Z).2
  have hleast : IsLeast T (1 - ProbabilityTheory.tvRisk q α Z) := by
    refine ⟨⟨p₀, hp₀, ?_⟩, ?_⟩
    · dsimp only
      rw [sum_safe_indicator_eq_one_sub hp₀.1 S x]
      exact congrArg (1 - ·) hsum₀
    · rintro y ⟨p, hp, rfl⟩
      dsimp only
      rw [sum_safe_indicator_eq_one_sub hp.1 S x]
      have hle : ∑ ω : Ω, p ω * Z ω ≤ ProbabilityTheory.tvRisk q α Z := hub ⟨p, hp, rfl⟩
      linarith
  change 1 - ε ≤ sInf T ↔ ProbabilityTheory.tvRisk q α Z ≤ ε
  rw [hleast.csInf_eq]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Worst-case total-variation expected stage-cost objective
$\mathcal{J}(x_0, u) = \mathrm{TVD}_{1-\alpha}\!\left(\sum_{k=0}^{N-1} c(x_k, u_k)\right)$
over the horizon-`N` i.i.d. disturbance distribution `jointPmf p N`. -/
noncomputable def problem1Objective {n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α : ℝ) (c : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) : ℝ :=
  let _ := nonempty_scenarioFin J N
  ProbabilityTheory.tvRisk (jointPmf p N) α fun j : Fin N → Fin J ↦
    ∑ k ∈ Finset.range N,
      c (stateTrajectory A B D x₀ u (scenarioDisturbance δ_vals j) k) (u k)

/-- Definitional equality for `Papers.arxiv_2203_12062.problem1Objective`. -/
lemma problem1Objective_def {n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α : ℝ) (c : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) :
    problem1Objective A B D δ_vals p α c N x₀ u =
      let _ := nonempty_scenarioFin J N
      ProbabilityTheory.tvRisk (jointPmf p N) α fun j : Fin N → Fin J ↦
        ∑ k ∈ Finset.range N,
          c (stateTrajectory A B D x₀ u (scenarioDisturbance δ_vals j) k) (u k) :=
  rfl

/-- Expression of `Papers.arxiv_2203_12062.problem1Objective` in terms of `scenarioState`
prefixes. -/
theorem problem1Objective_eq_sum_scenarioState {n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α : ℝ) (c : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ)
    (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) :
    problem1Objective A B D δ_vals p α c N x₀ u =
      let _ := nonempty_scenarioFin J N
      ProbabilityTheory.tvRisk (jointPmf p N) α fun j : Fin N → Fin J ↦
        ∑ k : Fin N,
          c (scenarioState A B D x₀ u δ_vals k.1 (j ∘ Fin.castLE k.isLt.le)) (u k.1) := by
  let _ := nonempty_scenarioFin J N
  rw [problem1Objective_def]
  refine congrArg (ProbabilityTheory.tvRisk (jointPmf p N) α) (funext fun j ↦ ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    c (stateTrajectory A B D x₀ u (scenarioDisturbance δ_vals j) k) (u k)) N]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [scenarioState_prefix_eq A B D x₀ u δ_vals k.isLt.le j]

/-- Feasibility predicate for the distributionally robust MPC problem over horizon `N`:
`u k ∈ U` and $\mathrm{TVD}_{1-\alpha}(\mathbb{1}_{x_k \notin \mathcal{X}}) \le \epsilon$
for every `k < N`. -/
def IsProblem1Feasible {r n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (F_x : Matrix (Fin r) (Fin n_x) ℝ)
    (g_x : Fin r → ℝ) (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) : Prop :=
  (∀ k < N, u k ∈ U) ∧
    ∀ k < N,
      let _ := nonempty_scenarioFin J k
      ProbabilityTheory.tvRisk (jointPmf p k) α
        (fun j : Fin k → Fin J ↦
          unsafeIndicator (stateConstraintSet F_x g_x)
            (scenarioState A B D x₀ u δ_vals k j)) ≤ ε

/-- Definitional equality for `Papers.arxiv_2203_12062.IsProblem1Feasible`. -/
lemma isProblem1Feasible_def {r n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (F_x : Matrix (Fin r) (Fin n_x) ℝ)
    (g_x : Fin r → ℝ) (U : Set (Fin n_u → ℝ)) (δ_vals : Fin J → Fin n_d → ℝ)
    (p : Fin J → ℝ) (α ε : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ)
    (u : ℕ → Fin n_u → ℝ) :
    IsProblem1Feasible A B D F_x g_x U δ_vals p α ε N x₀ u =
      ((∀ k < N, u k ∈ U) ∧
        ∀ k < N,
          let _ := nonempty_scenarioFin J k
          ProbabilityTheory.tvRisk (jointPmf p k) α
            (fun j : Fin k → Fin J ↦
              unsafeIndicator (stateConstraintSet F_x g_x)
                (scenarioState A B D x₀ u δ_vals k j)) ≤ ε) :=
  rfl

/-- Characterization of `Papers.arxiv_2203_12062.IsProblem1Feasible`. -/
@[simp, grind =]
lemma isProblem1Feasible_iff {r n_x n_u n_d J : ℕ} [NeZero J]
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {F_x : Matrix (Fin r) (Fin n_x) ℝ}
    {g_x : Fin r → ℝ} {U : Set (Fin n_u → ℝ)} {δ_vals : Fin J → Fin n_d → ℝ}
    {p : Fin J → ℝ} {α ε : ℝ} {N : ℕ} {x₀ : Fin n_x → ℝ}
    {u : ℕ → Fin n_u → ℝ} :
    IsProblem1Feasible A B D F_x g_x U δ_vals p α ε N x₀ u ↔
      (∀ k < N, u k ∈ U) ∧
        ∀ k < N,
          let _ := nonempty_scenarioFin J k
          ProbabilityTheory.tvRisk (jointPmf p k) α
            (fun j : Fin k → Fin J ↦
              unsafeIndicator (stateConstraintSet F_x g_x)
                (scenarioState A B D x₀ u δ_vals k j)) ≤ ε :=
  Iff.rfl

end ProblemFormulation

/-! ### Non-vacuity witness on a 2-state linear system -/

section Witnesses

/-- Non-vacuity witness: a non-diagonal 2-state discrete-time linear system with 2 disturbance
support atoms, ambiguity radius `1 / 2`, and horizon `2` admits a feasible control sequence
satisfying `Papers.arxiv_2203_12062.IsProblem1Feasible` and the DRCC equivalence. -/
theorem exists_isProblem1Feasible_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (D : Matrix (Fin 2) (Fin 1) ℝ) (F_x : Matrix (Fin 2) (Fin 2) ℝ)
      (g_x : Fin 2 → ℝ) (U : Set (Fin 1 → ℝ)) (δ_vals : Fin 2 → Fin 1 → ℝ)
      (p : Fin 2 → ℝ) (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ),
      ProbabilityTheory.IsProbDist p ∧
        IsProblem1Feasible A B D F_x g_x U δ_vals p (1 / 2) (1 / 5) 2 x₀ u := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 1 / 2
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let D : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 / 4 else -(1 / 4)
  let F_x : Matrix (Fin 2) (Fin 2) ℝ := 1
  let g_x : Fin 2 → ℝ := fun _ ↦ 1
  let U : Set (Fin 1 → ℝ) := {v | v 0 ≤ 1}
  let δ_vals : Fin 2 → Fin 1 → ℝ := fun j _ ↦ if j = 0 then -1 else 1
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hp : ProbabilityTheory.IsProbDist p :=
    ProbabilityTheory.isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [p]⟩
  refine ⟨A, B, D, F_x, g_x, U, δ_vals, p, 0, 0, hp, fun k _ ↦ ?_, fun k hk ↦ ?_⟩
  · simp [U]
  · dsimp only
    let _ := nonempty_scenarioFin 2 k
    have hzero : (fun j : Fin k → Fin 2 ↦
        unsafeIndicator (stateConstraintSet F_x g_x)
          (scenarioState A B D 0 0 δ_vals k j)) = 0 := by
      ext j
      have hmem : scenarioState A B D 0 0 δ_vals k j ∈ stateConstraintSet F_x g_x := by
        rw [mem_stateConstraintSet_iff]
        intro i
        interval_cases k
        · rw [scenarioState_zero]
          simp [F_x, g_x]
        · rw [scenarioState_succ, scenarioState_zero]
          have hj : j 0 = 0 ∨ j 0 = 1 := Fin.exists_fin_two.mp ⟨j 0, rfl⟩
          rcases hj with h0 | h0 <;> fin_cases i <;>
            simp [A, B, D, F_x, g_x, δ_vals, h0, Matrix.mulVec, dotProduct] <;> norm_num
      change unsafeIndicator (stateConstraintSet F_x g_x) (scenarioState A B D 0 0 δ_vals k j) = 0
      rw [unsafeIndicator_apply, ite_eq_left hmem]
    rw [hzero, (ProbabilityTheory.isCoherentRiskMeasure_tvRisk
      (isProbDist_jointPmf hp k) (by constructor <;> norm_num)).map_zero]
    norm_num

end Witnesses

end Papers.arxiv_2203_12062
