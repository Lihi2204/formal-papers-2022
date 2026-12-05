module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick, "Distributionally Robust Model Predictive
Control with Total Variation Distance", arXiv:2203.12062 (v1), https://arxiv.org/abs/2203.12062.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2203_12062.ProblemAndBatch
public import Papers.arxiv_2203_12062.Preliminaries

/-!
# Quadratic Stage-Cost Reformulation (`arXiv:2203.12062v1`)

Formalization of Section 4 (`MPC reformulation`: Lemma , equations
–) and Appendix C of
Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick, *Distributionally Robust Model Predictive
Control with Total Variation Distance* (`arXiv:2203.12062v1`,
`main.tex`).

## Main declarations

- **Quadratic stage cost and batch disturbance cost increment**:
  `Papers.arxiv_2203_12062.quadStageCost`,
  `Papers.arxiv_2203_12062.scenarioCostIncrement`,
  `Papers.arxiv_2203_12062.quadStageCost_scenario_eq`,
  `Papers.arxiv_2203_12062.sum_quadStageCost_scenario_eq`,
  `Papers.arxiv_2203_12062.problem1Objective_quad_eq_nominal_add_tvRisk`.
- **Epigraph linear-programming reformulation of the TVD objective (Lemma 3)**:
  `Papers.arxiv_2203_12062.IsCostEpigraphFeasible`,
  `Papers.arxiv_2203_12062.costEpigraphObj`,
  `Papers.arxiv_2203_12062.costEpigraphObj_eq_expanded`,
  `Papers.arxiv_2203_12062.lemma3_cost_reformulation`,
  `Papers.arxiv_2203_12062.problem1Objective_quad_eq_sInf`,
  `Papers.arxiv_2203_12062.problem1Objective_quad_le_costEpigraphObj`,
  `Papers.arxiv_2203_12062.exists_costEpigraphFeasible_eq`,
  `Papers.arxiv_2203_12062.exists_lemma3_cost_reformulation_fin2`.

## Source correspondence

-  and – (Section 4 & Appendix C,
  quadratic stage-cost expansion and epigraph LP reformulation):
  `Papers.arxiv_2203_12062.quadStageCost`,
  `Papers.arxiv_2203_12062.scenarioCostIncrement`,
  `Papers.arxiv_2203_12062.quadStageCost_scenario_eq`,
  `Papers.arxiv_2203_12062.sum_quadStageCost_scenario_eq`,
  `Papers.arxiv_2203_12062.problem1Objective_quad_eq_nominal_add_tvRisk`,
  `Papers.arxiv_2203_12062.IsCostEpigraphFeasible`,
  `Papers.arxiv_2203_12062.costEpigraphObj`,
  `Papers.arxiv_2203_12062.lemma3_cost_reformulation`,
  `Papers.arxiv_2203_12062.problem1Objective_quad_eq_sInf`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2203_12062

/-! ### Quadratic stage cost and disturbance cost increment -/

section QuadraticExpansion

/-- Quadratic stage cost $c(x, u) = x^T Q x + u^T R u$. -/
def quadStageCost {n_x n_u : ℕ}
    (Q : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) : ℝ :=
  x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)

/-- Definitional equality for `Papers.arxiv_2203_12062.quadStageCost`. -/
lemma quadStageCost_def {n_x n_u : ℕ}
    (Q : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    quadStageCost Q R x u = x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2203_12062.quadStageCost`. -/
@[simp, grind =]
lemma quadStageCost_apply {n_x n_u : ℕ}
    (Q : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (x : Fin n_x → ℝ) (u : Fin n_u → ℝ) :
    quadStageCost Q R x u = x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) :=
  rfl

/-- Scenario-dependent quadratic cost increment
$\sum_{k=0}^{N-1} (\boldsymbol{D}_k \bar{\delta}_k^j + 2 A^k x_0 + 2 \boldsymbol{B}_k \bar{u}_k)^T
Q \boldsymbol{D}_k \bar{\delta}_k^j$ along horizon-`N` disturbance scenario `j : Fin N → Fin J`. -/
def scenarioCostIncrement {n_x n_u n_d J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ)
    (δ_vals : Fin J → Fin n_d → ℝ) (N : ℕ) (j : Fin N → Fin J) : ℝ :=
  ∑ k : Fin N,
    let w := batchD A D k.1 *ᵥ stackedDisturbance δ_vals k.1 (j ∘ Fin.castLE k.isLt.le)
    (w + 2 • ((A ^ k.1) *ᵥ x₀) + 2 • (batchB A B k.1 *ᵥ stackedControl u k.1)) ⬝ᵥ (Q *ᵥ w)

/-- Definitional equality for `Papers.arxiv_2203_12062.scenarioCostIncrement`. -/
lemma scenarioCostIncrement_def {n_x n_u n_d J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ)
    (δ_vals : Fin J → Fin n_d → ℝ) (N : ℕ) (j : Fin N → Fin J) :
    scenarioCostIncrement A B D Q x₀ u δ_vals N j =
      ∑ k : Fin N,
        let w := batchD A D k.1 *ᵥ stackedDisturbance δ_vals k.1 (j ∘ Fin.castLE k.isLt.le)
        (w + 2 • ((A ^ k.1) *ᵥ x₀) + 2 • (batchB A B k.1 *ᵥ stackedControl u k.1)) ⬝ᵥ
          (Q *ᵥ w) :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2203_12062.scenarioCostIncrement`. -/
@[simp, grind =]
lemma scenarioCostIncrement_apply {n_x n_u n_d J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ)
    (δ_vals : Fin J → Fin n_d → ℝ) (N : ℕ) (j : Fin N → Fin J) :
    scenarioCostIncrement A B D Q x₀ u δ_vals N j =
      ∑ k : Fin N,
        let w := batchD A D k.1 *ᵥ stackedDisturbance δ_vals k.1 (j ∘ Fin.castLE k.isLt.le)
        (w + 2 • ((A ^ k.1) *ᵥ x₀) + 2 • (batchB A B k.1 *ᵥ stackedControl u k.1)) ⬝ᵥ
          (Q *ᵥ w) :=
  rfl

private lemma quadForm_add_eq_of_isSymm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (x w : Fin n → ℝ) :
    (x + w) ⬝ᵥ (Q *ᵥ (x + w)) = x ⬝ᵥ (Q *ᵥ x) + (w + 2 • x) ⬝ᵥ (Q *ᵥ w) := by
  have hcross : w ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Q *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq, dotProduct_comm]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross,
    add_dotProduct, smul_dotProduct, nsmul_eq_mul]
  norm_num
  ring

/-- Single-step quadratic cost expansion around the nominal trajectory: for symmetric `Q`,
$c(x_k^j, u_k) = c(\tilde{x}_k, u_k) +
(\boldsymbol{D}_k \bar{\delta}_k^j + 2 A^k x_0 + 2 \boldsymbol{B}_k \bar{u}_k)^T Q
\boldsymbol{D}_k \bar{\delta}_k^j$. -/
theorem quadStageCost_scenario_eq {n_x n_u n_d J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQ : Q.IsSymm) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ)
    (δ_vals : Fin J → Fin n_d → ℝ) (k : ℕ) (j : Fin k → Fin J) :
    quadStageCost Q R (scenarioState A B D x₀ u δ_vals k j) (u k) =
      quadStageCost Q R (nominalTrajectory A B x₀ u k) (u k) +
        (batchD A D k *ᵥ stackedDisturbance δ_vals k j +
          2 • ((A ^ k) *ᵥ x₀) + 2 • (batchB A B k *ᵥ stackedControl u k)) ⬝ᵥ
          (Q *ᵥ (batchD A D k *ᵥ stackedDisturbance δ_vals k j)) := by
  let x_nom := nominalTrajectory A B x₀ u k
  let w := batchD A D k *ᵥ stackedDisturbance δ_vals k j
  have hx : scenarioState A B D x₀ u δ_vals k j = x_nom + w :=
    scenarioState_eq_nominal_add_batchD A B D x₀ u δ_vals k j
  have hnom : x_nom = (A ^ k) *ᵥ x₀ + batchB A B k *ᵥ stackedControl u k :=
    nominalTrajectory_eq_pow_add_batchB A B x₀ u k
  rw [quadStageCost_apply, hx, quadForm_add_eq_of_isSymm hQ x_nom w, quadStageCost_apply]
  have h2 : w + 2 • x_nom =
      w + 2 • ((A ^ k) *ᵥ x₀) + 2 • (batchB A B k *ᵥ stackedControl u k) := by
    rw [hnom, smul_add, add_assoc]
  rw [h2]
  ring

/-- Horizon-`N` cumulative quadratic cost decomposition into deterministic nominal stage cost plus
`scenarioCostIncrement`. -/
theorem sum_quadStageCost_scenario_eq {n_x n_u n_d J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQ : Q.IsSymm) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ)
    (δ_vals : Fin J → Fin n_d → ℝ) (N : ℕ) (j : Fin N → Fin J) :
    (∑ k : Fin N,
      quadStageCost Q R
        (scenarioState A B D x₀ u δ_vals k.1 (j ∘ Fin.castLE k.isLt.le)) (u k.1)) =
      (∑ k ∈ Finset.range N, quadStageCost Q R (nominalTrajectory A B x₀ u k) (u k)) +
        scenarioCostIncrement A B D Q x₀ u δ_vals N j := by
  simp_rw [quadStageCost_scenario_eq A B D hQ R x₀ u δ_vals, Finset.sum_add_distrib,
    Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ quadStageCost Q R (nominalTrajectory A B x₀ u k) (u k)) N,
    scenarioCostIncrement_apply]

/-- Translational-invariance decomposition of the Problem 1 quadratic objective:
$\mathcal{J}(x_0, u) = \sum_{k=0}^{N-1} c(\tilde{x}_k, u_k) +
\mathrm{TVD}_{1-\alpha}(\Delta C)$. -/
theorem problem1Objective_quad_eq_nominal_add_tvRisk {n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQ : Q.IsSymm) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (δ_vals : Fin J → Fin n_d → ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) :
    problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ u =
      (∑ k ∈ Finset.range N, quadStageCost Q R (nominalTrajectory A B x₀ u k) (u k)) +
        let _ := nonempty_scenarioFin J N
        tvRiskAtLevel (jointPmf p N) α (scenarioCostIncrement A B D Q x₀ u δ_vals N) := by
  let _ := nonempty_scenarioFin J N
  rw [problem1Objective_eq_sum_scenarioState]
  simp_rw [sum_quadStageCost_scenario_eq A B D hQ R x₀ u δ_vals N]
  rw [← tvRiskAtLevel_apply, tvRiskAtLevel_const_add (isProbDist_jointPmf hp N) hα]

end QuadraticExpansion

/-! ### Epigraph linear-programming reformulation of the cost (Lemma 3) -/

section EpigraphReformulation

/-- Epigraph feasibility predicate for the quadratic cost reformulation (`eq:cost_con1`,
`eq:cost_con2`, `eq:cost_con3`):
`scenarioCostIncrement ... j ≤ m`, `scenarioCostIncrement ... j ≤ s j + z`, and `0 ≤ s j` for
every horizon-`N` scenario `j : Fin N → Fin J`. -/
def IsCostEpigraphFeasible {n_x n_u n_d J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ)
    (δ_vals : Fin J → Fin n_d → ℝ) (N : ℕ)
    (m z : ℝ) (s : (Fin N → Fin J) → ℝ) : Prop :=
  (∀ j : Fin N → Fin J, scenarioCostIncrement A B D Q x₀ u δ_vals N j ≤ m) ∧
    CVaRLPFeasible (scenarioCostIncrement A B D Q x₀ u δ_vals N) z s

/-- Definitional equality for `Papers.arxiv_2203_12062.IsCostEpigraphFeasible`. -/
lemma isCostEpigraphFeasible_def {n_x n_u n_d J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) (Q : Matrix (Fin n_x) (Fin n_x) ℝ)
    (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ)
    (δ_vals : Fin J → Fin n_d → ℝ) (N : ℕ)
    (m z : ℝ) (s : (Fin N → Fin J) → ℝ) :
    IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s =
      ((∀ j : Fin N → Fin J, scenarioCostIncrement A B D Q x₀ u δ_vals N j ≤ m) ∧
        CVaRLPFeasible (scenarioCostIncrement A B D Q x₀ u δ_vals N) z s) :=
  rfl

/-- Characterization of `Papers.arxiv_2203_12062.IsCostEpigraphFeasible` in terms of explicit
scenario inequalities (`eq:cost_con1`–`eq:cost_con3`). -/
@[simp, grind =]
lemma isCostEpigraphFeasible_iff {n_x n_u n_d J : ℕ}
    {A : Matrix (Fin n_x) (Fin n_x) ℝ} {B : Matrix (Fin n_x) (Fin n_u) ℝ}
    {D : Matrix (Fin n_x) (Fin n_d) ℝ} {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    {x₀ : Fin n_x → ℝ} {u : ℕ → Fin n_u → ℝ}
    {δ_vals : Fin J → Fin n_d → ℝ} {N : ℕ}
    {m z : ℝ} {s : (Fin N → Fin J) → ℝ} :
    IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s ↔
      (∀ j : Fin N → Fin J, scenarioCostIncrement A B D Q x₀ u δ_vals N j ≤ m) ∧
        (∀ j : Fin N → Fin J, 0 ≤ s j) ∧
        (∀ j : Fin N → Fin J, scenarioCostIncrement A B D Q x₀ u δ_vals N j ≤ s j + z) := by
  rw [isCostEpigraphFeasible_def, cvarLPFeasible_iff]

/-- Reformulated objective function
$\sum_{k=0}^{N-1} c(\tilde{x}_k, u_k) + \alpha m +
(1 - \alpha) \sum_j p_N(j) (z + s(j) / (1 - \alpha))$
appearing in Lemma 3 (`eq:cost_new_val`) and Theorem 1 (`eq:cost_new`). -/
noncomputable def costEpigraphObj {n_x n_u J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (Q : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (p : Fin J → ℝ) (α : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ)
    (m z : ℝ) (s : (Fin N → Fin J) → ℝ) : ℝ :=
  (∑ k ∈ Finset.range N, quadStageCost Q R (nominalTrajectory A B x₀ u k) (u k)) +
    α * m + (1 - α) * cvarLPObj (jointPmf p N) α z s

/-- Definitional equality for `Papers.arxiv_2203_12062.costEpigraphObj`. -/
lemma costEpigraphObj_def {n_x n_u J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (Q : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (p : Fin J → ℝ) (α : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ)
    (m z : ℝ) (s : (Fin N → Fin J) → ℝ) :
    costEpigraphObj A B Q R p α N x₀ u m z s =
      (∑ k ∈ Finset.range N, quadStageCost Q R (nominalTrajectory A B x₀ u k) (u k)) +
        α * m + (1 - α) * cvarLPObj (jointPmf p N) α z s :=
  rfl

/-- Evaluation formula for `Papers.arxiv_2203_12062.costEpigraphObj`. -/
@[simp, grind =]
lemma costEpigraphObj_apply {n_x n_u J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (Q : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (p : Fin J → ℝ) (α : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ)
    (m z : ℝ) (s : (Fin N → Fin J) → ℝ) :
    costEpigraphObj A B Q R p α N x₀ u m z s =
      (∑ k ∈ Finset.range N, quadStageCost Q R (nominalTrajectory A B x₀ u k) (u k)) +
        α * m + (1 - α) * cvarLPObj (jointPmf p N) α z s :=
  rfl

/-- Expanded form of `costEpigraphObj` matching equation `(12a)`. -/
theorem costEpigraphObj_eq_expanded {n_x n_u J : ℕ}
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (Q : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (p : Fin J → ℝ) (α : ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ)
    (m z : ℝ) (s : (Fin N → Fin J) → ℝ) :
    costEpigraphObj A B Q R p α N x₀ u m z s =
      (∑ k ∈ Finset.range N, quadStageCost Q R (nominalTrajectory A B x₀ u k) (u k)) +
        α * m +
        (1 - α) * ∑ j : Fin N → Fin J, jointPmf p N j * (z + s j / (1 - α)) := by
  rw [costEpigraphObj_apply, cvarLPObj_apply]

/-- Linear-programming equivalence for quadratic MPC cost (Lemma 3):
when `p` is a probability distribution, `α ∈ (0, 1)`, and `Q` is symmetric, the TVD objective
`problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ u` is the least value of
`costEpigraphObj A B Q R p α N x₀ u m z s` over all `(m, z, s)` satisfying
`IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s`. -/
theorem lemma3_cost_reformulation {n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQ : Q.IsSymm) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (δ_vals : Fin J → Fin n_d → ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) :
    IsLeast
      {r : ℝ | ∃ (m z : ℝ) (s : (Fin N → Fin J) → ℝ),
        IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s ∧
          costEpigraphObj A B Q R p α N x₀ u m z s = r}
      (problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ u) := by
  let _ := nonempty_scenarioFin J N
  have hpN : ProbabilityTheory.IsProbDist (jointPmf p N) := isProbDist_jointPmf hp N
  let ΔC : (Fin N → Fin J) → ℝ := scenarioCostIncrement A B D Q x₀ u δ_vals N
  have hsup := isLeast_supEpigraph ΔC
  have hcvar := isLeast_cvarLPObj hpN hα ΔC
  obtain ⟨z₀, s₀, hs₀_feas, hs₀_eq⟩ := hcvar.1
  let m₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty ΔC
  refine ⟨⟨m₀, z₀, s₀, ⟨hsup.1, hs₀_feas⟩, ?_⟩, ?_⟩
  · rw [costEpigraphObj_apply, hs₀_eq,
      problem1Objective_quad_eq_nominal_add_tvRisk A B D hQ R hp ⟨hα.1.le, hα.2.le⟩ δ_vals N x₀ u,
      tvRiskAtLevel_eq_sup_add_cvar (jointPmf p N) α ΔC, add_assoc]
  · rintro r ⟨m, z, s, ⟨hm_feas, hzs_feas⟩, rfl⟩
    have hm_le : Finset.univ.sup' Finset.univ_nonempty ΔC ≤ m := hsup.2 hm_feas
    have hcvar_le : cvarAtLevel (jointPmf p N) α ΔC ≤ cvarLPObj (jointPmf p N) α z s :=
      hcvar.2 ⟨z, s, hzs_feas, rfl⟩
    rw [problem1Objective_quad_eq_nominal_add_tvRisk A B D hQ R hp ⟨hα.1.le, hα.2.le⟩ δ_vals N x₀ u,
      tvRiskAtLevel_eq_sup_add_cvar (jointPmf p N) α ΔC, costEpigraphObj_apply, add_assoc]
    have h1 : 0 ≤ α := hα.1.le
    have h2 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2.le
    gcongr

/-- Infimum formulation of Lemma 3 (`eq:cost_new_val`): `problem1Objective` equals the infimum of
`costEpigraphObj` over `IsCostEpigraphFeasible`. -/
theorem problem1Objective_quad_eq_sInf {n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQ : Q.IsSymm) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (δ_vals : Fin J → Fin n_d → ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) :
    problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ u =
      sInf {r : ℝ | ∃ (m z : ℝ) (s : (Fin N → Fin J) → ℝ),
        IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s ∧
          costEpigraphObj A B Q R p α N x₀ u m z s = r} :=
  (lemma3_cost_reformulation A B D hQ R hp hα δ_vals N x₀ u).csInf_eq.symm

/-- Weak-duality upper bound for Lemma 3: any `(m, z, s)` satisfying `IsCostEpigraphFeasible`
provides an upper bound `problem1Objective ... u ≤ costEpigraphObj ... u m z s`. -/
theorem problem1Objective_quad_le_costEpigraphObj {n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQ : Q.IsSymm) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (δ_vals : Fin J → Fin n_d → ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ)
    {m z : ℝ} {s : (Fin N → Fin J) → ℝ}
    (hfeas : IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s) :
    problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ u ≤
      costEpigraphObj A B Q R p α N x₀ u m z s :=
  (lemma3_cost_reformulation A B D hQ R hp hα δ_vals N x₀ u).2 ⟨m, z, s, hfeas, rfl⟩

/-- Exact attainment of `problem1Objective` by an epigraph-feasible triple `(m, z, s)`. -/
theorem exists_costEpigraphFeasible_eq {n_x n_u n_d J : ℕ} [NeZero J]
    (A : Matrix (Fin n_x) (Fin n_x) ℝ) (B : Matrix (Fin n_x) (Fin n_u) ℝ)
    (D : Matrix (Fin n_x) (Fin n_d) ℝ) {Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hQ : Q.IsSymm) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (δ_vals : Fin J → Fin n_d → ℝ) (N : ℕ) (x₀ : Fin n_x → ℝ) (u : ℕ → Fin n_u → ℝ) :
    ∃ (m z : ℝ) (s : (Fin N → Fin J) → ℝ),
      IsCostEpigraphFeasible A B D Q x₀ u δ_vals N m z s ∧
        costEpigraphObj A B Q R p α N x₀ u m z s =
          problem1Objective A B D δ_vals p α (quadStageCost Q R) N x₀ u :=
  (lemma3_cost_reformulation A B D hQ R hp hα δ_vals N x₀ u).1

end EpigraphReformulation

/-! ### Non-vacuity witness on a 2-state linear system -/

section Witnesses

/-- Non-vacuity witness: a coupled 2-state linear system with positive-definite quadratic stage
cost `Q = 1, R = 1`, 2 disturbance support atoms, ambiguity radius `1 / 4`, and horizon `2`
attains the exact Lemma 3 epigraph minimum. -/
theorem exists_lemma3_cost_reformulation_fin2 :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (D : Matrix (Fin 2) (Fin 1) ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
      (R : Matrix (Fin 1) (Fin 1) ℝ) (x₀ : Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ)
      (δ_vals : Fin 2 → Fin 1 → ℝ) (p : Fin 2 → ℝ) (m z : ℝ)
      (s : (Fin 2 → Fin 2) → ℝ),
      Q.IsSymm ∧ ProbabilityTheory.IsProbDist p ∧
        IsCostEpigraphFeasible A B D Q x₀ u δ_vals 2 m z s ∧
        costEpigraphObj A B Q R p (1 / 4) 2 x₀ u m z s =
          problem1Objective A B D δ_vals p (1 / 4) (quadStageCost Q R) 2 x₀ u := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 1 / 2
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let D : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 / 4 else -(1 / 4)
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let δ_vals : Fin 2 → Fin 1 → ℝ := fun j _ ↦ if j = 0 then -1 else 1
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hQ : Q.IsSymm := Matrix.isSymm_one
  have hp : ProbabilityTheory.IsProbDist p :=
    ProbabilityTheory.isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [p]⟩
  obtain ⟨m, z, s, hfeas, heq⟩ :=
    exists_costEpigraphFeasible_eq A B D hQ R hp (α := 1 / 4) (by constructor <;> norm_num)
      δ_vals 2 0 0
  exact ⟨A, B, D, Q, R, 0, 0, δ_vals, p, m, z, s, hQ, hp, hfeas, heq⟩

end Witnesses

end Papers.arxiv_2203_12062
