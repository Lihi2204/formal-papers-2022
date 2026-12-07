# Distributionally Robust Model Predictive Control with Total Variation Distance (`arXiv:2203.12062v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick, *Distributionally Robust Model Predictive Control with Total Variation Distance* (`arXiv:2203.12062v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations below refer to the compiled LaTeX source of Anushri Dixit, Mohamadreza Ahmadi, and Joel W. Burdick, *Distributionally Robust Model Predictive Control with Total Variation Distance* (`arXiv:2203.12062v3`, `main.tex`). In `arXiv:2203.12062v3`, Lemma 1 simplifies the dual LP bound of Eq. (8c) directly to $\alpha$ in Eq. (6); our formalization retains the dual LP definition `zetaStar` and proves `zetaStar_eq_alpha : zetaStar p α k = α`, matching the `v3` simplification.

### 1. Multi-Row Polyhedral State Constraints in Lemma 2 and Theorem 4

- **Source location**: Section 4, Lemma 2 (Eq. (9) and its inline proof) and Theorem 4 (Eq. (12) and Eq. (12c)) of `arXiv:2203.12062v3`.
- **Note**: For a polyhedral state constraint set $\mathcal{X} = \{ \boldsymbol{x} \in \mathbb{R}^{n_x} \mid F_x \boldsymbol{x} \le g_x \}$ with $r$ linear rows ($F_x \in \mathbb{R}^{r \times n_x}$, $g_x \in \mathbb{R}^r$), the violation event $\{ \boldsymbol{x}_k \notin \mathcal{X} \} = \bigcup_{m=1}^r \{ (F_x \boldsymbol{x}_k)_m > (g_x)_m \}$ is the union of the $r$ row-wise violation events. When $r = 1$, componentwise CVaR tightening
  $$F_x \tilde{\boldsymbol{x}}_k + \mathrm{CVaR}_{\epsilon - \alpha}(F_x \boldsymbol{D}_k \bar{\boldsymbol{\delta}}_k) \le g_x$$
  implies $\mathbb{P}(\boldsymbol{x}_k \notin \mathcal{X}) \le \epsilon - \alpha$ (equivalently $\epsilon - \zeta^*_k$ via `zetaStar_eq_alpha`). When $r > 1$, applying $\mathrm{CVaR}_{\epsilon - \alpha}$ separately to each row $m \in \{1, \dots, r\}$ only bounds each individual row's violation probability by $\epsilon - \alpha$, allowing the union violation probability $\mathbb{P}(\boldsymbol{x}_k \notin \mathcal{X})$ to exceed $\epsilon - \alpha$ (up to $r(\epsilon - \alpha)$), and correspondingly allowing solutions to the componentwise-constrained quadratic program in Theorem 4 (Eq. (12)) to violate the distributionally robust chance constraint (Eq. (5c)) of Problem 1 (Eq. (5)).
- **Lean counterexamples**: `Papers.arxiv_2203_12062.counterexample_lemma2_multirow` and `Papers.arxiv_2203_12062.counterexample_theorem1_multirow` in `Papers/arxiv_2203_12062/ErrataCounterexamples.lean` construct an explicit 2-state, 2-row ($r = 2$, $F_x = I_2$, $g_x = 0$), 4-outcome ($J = 4$) linear system with uniform strictly positive pmf $p = [1/4, 1/4, 1/4, 1/4]^T$, $\alpha = 1/12 \in (0, 1)$, and $\epsilon = 5/12 \in (0, 1)$ ($\epsilon - \alpha = \epsilon - \zeta^*_1 = 1/3 \in (0, 1)$) in which both rows satisfy the componentwise CVaR bound at tail level $1/3$, yet $\mathbb{P}(\boldsymbol{x}_1 \notin \mathcal{X}) = 1/2 > 1/3$ and $\mathrm{TVD}_{1-\alpha}(\mathbbm{1}_{\boldsymbol{x}_1 \notin \mathcal{X}}) \ge 1/2 > \epsilon$.
- **Amended formalization**:
  - For $r = 1$, the unmodified componentwise statement is proved in `lemma2_scalar_cvar_tighten` (`ConstraintTightening.lean`), `theorem1_scalar_feasible` (`MainTheorem.lean`), and `theorem1_scalar_optimal` (`OptimalityEquivalence.lean`).
  - For general $r$ (`NeZero r`), two sound multi-row formulations are proved: (i) the worst-row maximum formulation $\mathrm{CVaR}_{\epsilon - \alpha}(\max_{m} (F_x \boldsymbol{x}_k - g_x)_m) \le 0$ (`lemma2_worst_row_cvar_tighten`, `theorem1_worstRow_feasible`), and (ii) the Bonferroni row-wise formulation at tail level $(\epsilon - \alpha) / r$ (`lemma2_bonferroni_cvar_tighten`, `theorem1_bonferroni_feasible`, `theorem1_bonferroni_optimal`).

### 2. Multi-Step Disturbance Norm Accumulation in Remark 2

- **Source location**: Section 4, Remark 2 (Eq. (10)) of `arXiv:2203.12062v3`.
- **Note**: Remark 2 writes the offline norm-tightened state constraint at horizon step $k$ (Eq. (10)) as
  $$F_x \tilde{\boldsymbol{x}}_k + \lVert F_x D \rVert_1 \mathrm{CVaR}_{\epsilon - \alpha}(|\delta|) \le g_x,$$
  including only the single-step matrix $F_x D$. By the batch unwinding identity (Section 4 and Appendix A), the horizon-$k$ disturbance perturbation is $F_x \boldsymbol{D}_k \bar{\boldsymbol{\delta}}_k = \sum_{i=0}^{k-1} F_x A^i D \delta_{k-1-i}$. The single-step coefficient $\lVert F_x D \rVert_1$ matches $k = 1$, whereas for $k \ge 2$ the earlier propagation matrices $F_x A^i D$ ($1 \le i \le k - 1$) also contribute to $F_x \boldsymbol{D}_k \bar{\boldsymbol{\delta}}_k$.
- **Lean counterexample**: `Papers.arxiv_2203_12062.counterexample_remark2_multistep` in `Papers/arxiv_2203_12062/ErrataCounterexamples.lean` constructs an explicit 1-state, 1-row ($r = 1$), 2-outcome ($J = 2$) system with $A = [[3]]$, $D = [[1]]$, $F_x = [[1]]$, $g_x = [0]$, $x_0 = [-1/9]$, $\delta \in \{-1, 1\}$ with $p = [1/2, 1/2]^T$, $\alpha = 1/4 \in (0, 1)$, and $\epsilon = 1/2 \in (0, 1)$ at horizon $k = 2$, showing that the single-step norm inequality holds ($-1 + 1 \cdot 1 = 0 \le 0$) while the total-variation chance constraint is violated ($3/4 > 1/2$).
- **Amended formalization**: `remark2_one_step_scalar_tighten` (`ConstraintTightening.lean`) proves the single-step formula for $r = 1$ at $k = 1$, and `remark2_offline_horizon_tighten` (`ConstraintTightening.lean`) together with `theorem1_tightDRMPC_feasible` (`MainTheorem.lean`) proves the general-$k$, general-$r$ bound using $\sum_{i=0}^{k-1} \lVert (F_x A^i D)_m \rVert_1 \cdot \mathrm{CVaR}_{(\epsilon - \alpha)/r}(\lVert \delta \rVert_\infty)$.

## Source & Attribution

- **Title**: Distributionally Robust Model Predictive Control with Total Variation Distance
- **Authors**: Anushri Dixit, Mohamadreza Ahmadi, Joel W. Burdick
- **arXiv Identifier & Version**: [arXiv:2203.12062v3](https://arxiv.org/abs/2203.12062) (submitted 2022-03-22; updated 2022-06-24; pinned arXiv version `v3`)
- **Copyright & License**: Original paper copyright (c) 2022 the authors, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), provided without warranties (see [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation Notice**: All mathematical definitions, lemmas, theorems, remarks, and proofs in `Papers/arxiv_2203_12062.lean` and `Papers/arxiv_2203_12062/` are adapted and formalized in Lean 4 from the original LaTeX source (`main.tex`). No endorsement by the original authors is implied.

## Scope

- **Mathematical Coverage**:
  - **Section 2** (`Preliminaries.lean`): Coherent risk measures (Definitions 1–2), Value-at-Risk (`varAtLevel`), Conditional Value-at-Risk (`cvarAtLevel`, `cvarTailRisk`), Total Variation Distance risk (`tvRiskAtLevel`), dual ambiguity-ball representation, and the Rockafellar–Uryasev LP reformulation (Section 2.1, Eq. (1)).
  - **Section 3 & Appendix A** (`ProblemAndBatch.lean`): Discrete-time linear system dynamics (Eq. (3)), i.i.d. product disturbance distribution (`jointPmf`, Assumption 1), batch trajectory unwinding (`batchB`, `batchD`), distributionally robust chance constraints (`drcc_iff_tvRisk_unsafeIndicator_le`, Eq. (4)), and Problem 1 (Eq. (5)).
  - **Section 4 — Risk Reformulation** (`RiskReformulation.lean`): Dual Lagrangian reformulation of the TVD chance constraint (Eq. (7)–Eq. (8)), exact evaluation `zetaStar p α k = α` (`zetaStar_eq_alpha`, matching the `v3` simplification in Eq. (6)), Lemma 1 (Eq. (6)), and Remark 1's infeasibility condition when `ε < α` (equivalently `ε < zetaStar p α k`).
  - **Section 4 — Constraint Tightening** (`ConstraintTightening.lean`): Lemma 2 (Eq. (9)) for scalar (`r = 1`), worst-row, and Bonferroni multi-row CVaR tightening, together with Remark 2 (Eq. (10)) offline batch-norm tightening.
  - **Section 4 & Appendix B — Cost Reformulation** (`CostReformulation.lean`): Quadratic stage-cost expansion around the nominal trajectory and Lemma 3 (Eq. (11)) epigraph LP reformulation.
  - **Section 4 — Reformulated QP & Optimality** (`MainTheorem.lean`, `OptimalityEquivalence.lean`): Theorem 4's reformulated quadratic program (Eq. (12)), feasibility and DRCC guarantees across scalar, worst-row, Bonferroni, and offline batch-norm tightenings (`theorem1_scalar_feasible`, `theorem1_bonferroni_feasible`, `theorem1_tightDRMPC_feasible`), and min-min global optimality equivalence (`isLeast_problem2Obj_iff`, `theorem1_scalar_optimal`, `theorem1_bonferroni_optimal`).
  - **Section 5 — Numerical Experiments** (`NumericalExample.lean`): Baseline SMPC and CMPC comparison problems, comparison bounds against Problem 1, the concrete 2-state benchmark system, formal infeasibility check illustrating Remark 1 for the parameter pair `(ε = 0.09, α = 0.1)` (where `α > ε`), and concrete DRMPC / tight-DRMPC feasibility witnesses. Monte Carlo empirical violation counts reported in Table 1 and Fig. 2 are simulation statistics rather than mathematical theorems and are outside formal theorem scope.
  - **Source Discrepancy Counterexamples** (`ErrataCounterexamples.lean`): Explicit Lean counterexamples on genuine discrete-time linear systems and strictly positive distributions documenting the multi-row (`r > 1`) and multi-step (`k > 1`) conditions detailed in `## Formalization Notes`.

## Module Inventory

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2203_12062.lean` | All | Root module re-exporting all formalization submodules |
| `Papers/arxiv_2203_12062/Preliminaries.lean` | Section 2 (Definitions 1–2, Eq. (1)–Eq. (2)) | `varAtLevel`, `cvarAtLevel`, `cvarTailRisk`, `tvRiskAtLevel`, `isLeast_cvarLPObj`, `tvRiskAtLevel_eq_sup_add_cvar` |
| `Papers/arxiv_2203_12062/ProblemAndBatch.lean` | Section 3 (Assumption 1, Problem 1, Eq. (3)–Eq. (5)), Appendix A | `jointPmf`, `batchB`, `batchD`, `scenarioState_eq_batch`, `drcc_iff_tvRisk_unsafeIndicator_le`, `IsProblem1Feasible` |
| `Papers/arxiv_2203_12062/RiskReformulation.lean` | Section 4 (Lemma 1 / Eq. (6), Eq. (7)–Eq. (8), Remark 1) | `zetaStar`, `zetaStar_eq_alpha`, `lemma1_risk_reformulation`, `lemma1_drcc_reformulation`, `not_prob_add_zetaStar_le_of_lt` |
| `Papers/arxiv_2203_12062/ConstraintTightening.lean` | Section 4 (Lemma 2 / Eq. (9), Remark 2 / Eq. (10)) | `lemma2_scalar_cvar_tighten`, `lemma2_worst_row_cvar_tighten`, `lemma2_bonferroni_cvar_tighten`, `remark2_offline_horizon_tighten` |
| `Papers/arxiv_2203_12062/CostReformulation.lean` | Section 4 (Lemma 3 / Eq. (11)), Appendix B | `quadStageCost`, `scenarioCostIncrement`, `IsCostEpigraphFeasible`, `lemma3_cost_reformulation` |
| `Papers/arxiv_2203_12062/MainTheorem.lean` | Section 4 (Theorem 4 / Eq. (12)) | `problem2Obj`, `IsProblem2ScalarFeasible`, `IsProblem2BonferroniFeasible`, `IsTightDRMPCFeasible`, `theorem1_scalar_feasible`, `theorem1_bonferroni_feasible`, `theorem1_tightDRMPC_feasible` |
| `Papers/arxiv_2203_12062/OptimalityEquivalence.lean` | Section 4 (Proof of Theorem 4) | `isLeast_problem2Obj_iff`, `theorem1_scalar_optimal`, `theorem1_bonferroni_optimal`, `exists_theorem1_optimal_fin2` |
| `Papers/arxiv_2203_12062/NumericalExample.lean` | Section 5 (SMPC & CMPC comparisons, 2-state benchmark) | `IsSMPCFeasible`, `IsCVaRMPCFeasible`, `exampleA`, `example_infeasible_eps_009_alpha_010`, `exists_example_drmpc_feasible` |
| `Papers/arxiv_2203_12062/ErrataCounterexamples.lean` | Section 4 (Lemma 2 / Eq. (9), Remark 2 / Eq. (10), Theorem 4 / Eq. (12)) | `counterexample_lemma2_multirow`, `counterexample_theorem1_multirow`, `counterexample_remark2_multistep` |
