# Penalized Proximal Policy Optimization for Safe Reinforcement Learning (`arXiv:2205.11814v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, and theorems in
Linrui Zhang, Li Shen, Long Yang, Shixiang Chen, Bo Yuan, Xueqian Wang, and Dacheng Tao,
*Penalized Proximal Policy Optimization for Safe Reinforcement Learning* (`arXiv:2205.11814v2`).

## Formalization Notes

1. **Boundary Penalty Threshold in Lemma 3 and Theorem 1**
   - **Source location**: `arXiv:2205.11814v2`, Section 4 (`content/4_methdology.tex:48-53`, Theorem 1) and Appendix Section 2 (`content/7_appendix.tex:138-169`, Lemma 3 and the unnumbered appendix restatement of Theorem 1).
   - **Note**: The source states that for a KKT optimum $\bar\theta$ of the constrained Problem (P) with Lagrange multiplier vector $\bar\lambda$, any penalty factor satisfying the weak inequality $\kappa \ge \|\bar\lambda\|_\infty$ ensures that every minimizer $\widetilde\theta$ of the penalized objective in Problem (Q) is feasible and optimal for Problem (P) (so the two problems share the same optimal solution set). At the equality boundary $\kappa = \|\bar\lambda\|_\infty$, the inequality chain in `content/7_appendix.tex:152-158` yields only $\mathcal{L}(\bar\theta) \le \mathcal{L}(\widetilde\theta)$ rather than a strict inequality, allowing infeasible points $\widetilde\theta$ to achieve the same penalized objective value as $\bar\theta$.
   - **Counterexample**: On the two-state, two-action, single-constraint CMDP `Papers.arxiv_2205_11814.counterexampleCMDP` ($\gamma = 0$, initial state `false`, safe action `false` with reward $0$ and cost $0$, risky action `true` with reward $1$ and cost $1$, cost limit $d_0 = 0$) with Bernoulli policy family $\pi_\theta$ on $\Theta = [0, 1]$ and reference policy $\pi_{1/2}$, the constrained objectives are $\mathcal{L}_R(\theta) = \frac{1}{2} - \theta$ and $\mathcal{L}_{C_0}(\theta) = \theta$. The unique constrained optimum is $\bar\theta = 0$ with unique multiplier $\bar\lambda_0 = 1$ ($\|\bar\lambda\|_\infty = 1$), and at $\kappa = 1$ the penalized objective $\frac{1}{2} - \theta + \max\{0, \theta\} = \frac{1}{2}$ is constant on $[0, 1]$, so $\widetilde\theta = 1$ minimizes Problem (Q) while violating $\mathcal{L}_{C_0}(1) = 1 > 0$. Formalized in `Papers.arxiv_2205_11814.counterexample_exact_penalty_boundary_failure` (`Papers/arxiv_2205_11814/Errata.lean`).
   - **Formalization**: Lemma 2 holds under the weak inequality $\kappa \ge \|\bar\lambda\|_\infty$ (`isPenalizedMinimizer_of_isKKTSaddlePoint_ge`), while Lemma 3 (`isConstrainedOptimal_of_isPenalizedMinimizer_gt`) and Theorem 1 (`isPenalizedMinimizer_iff_isConstrainedOptimal`, `CMDP.penalizedParamObj_minimizer_iff_constrained_optimal`) hold under the strict threshold $\kappa > \|\bar\lambda\|_\infty$.

## Source & Attribution

- **Title**: *Penalized Proximal Policy Optimization for Safe Reinforcement Learning*
- **Author(s)**: Linrui Zhang, Li Shen, Long Yang, Shixiang Chen, Bo Yuan, Xueqian Wang, Dacheng Tao
- **Copyright**: Copyright © 2022 Linrui Zhang, Li Shen, Long Yang, Shixiang Chen, Bo Yuan, Xueqian Wang, Dacheng Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.11814 (`arXiv:2205.11814v2`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalized theorem, lemma, proposition, and counterexample is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.
- The formalization covers all theoretical results in Sections 3–4 (`content/3_preliminaries.tex`, `content/4_methdology.tex`) and Appendix Sections 1–4 (`content/7_appendix.tex`):
  - **Preliminaries & Surrogate Iteration (Section 3, Section 4 surrogate and importance-sampled problems, Proposition 1, Appendix Section 1 Lemma 1 & unnumbered restatement of Proposition 1)**: finite-state, finite-action discounted CMDPs, transition-dependent Performance Difference Lemma, exact equivalence between the surrogate policy iteration problem and the CMDP safe policy problem, monotonic return improvement with hard constraint satisfaction, and importance-sampling reformulation.
  - **Exact $\ell_1$ Penalty Method & Adaptive Schedule (Section 4 exact-penalty problem, Theorem 1, Algorithm 2, Appendix Section 2 Problems (P)–(Q), Lemmas 2–3 & unnumbered restatement of Theorem 1)**: KKT/Lagrangian exact penalty equivalence under the sharp threshold $\kappa > \|\bar\lambda\|_\infty$ (see `## Formalization Notes` for the boundary case $\kappa = \|\bar\lambda\|_\infty$), convex differentiable KKT bridge, and finite-step threshold attainment for the geometric penalty update $\kappa_{n+1} = \min\{\rho\kappa_n, \kappa_{\max}\}$.
  - **Proximal Approximation Error, Clipped P3O & Multi-Agent P3O (Section 4 sample-trajectory and clipped P3O objectives, Theorem 2, Appendix Section 3 Problems (M)–(N), Lemma 4 & unnumbered restatement of Theorem 2, Appendix Section 4)**: surrogate policy-difference bounds via Pinsker's inequality, non-asymptotic $(1 + \kappa m)\frac{\gamma\varepsilon_{\max}\sqrt{2\delta}}{1 - \gamma}$ discrepancy bound between Problem (M) and Problem (N), clipped P3O surrogate majorization and anchor-feasibility vanishing, and the Decentralized Partially Observed CMDP (`DEC-POCMDP`) extension (`MAP3O`).
- Empirical neural-network benchmarks, Mujoco/SafetyGym/MPE environment simulations, and training curves in Section 5 (`content/5_experiments.tex`) and Appendix Section 5 (`content/7_appendix.tex:321-418`) are outside the scope of this formalization.

## Module Map

- `Papers/arxiv_2205_11814.lean`: root umbrella importing all modules below.
- `Papers/arxiv_2205_11814/Defs.lean`: `CMDP`, value/advantage/occupancy operators, surrogate objectives, exact penalty objectives, clipped P3O loss, geometric penalty schedule, and `DecPOCMDP`.
- `Papers/arxiv_2205_11814/PolicyImprovement.lean`: Lemma 1 (Performance Difference Lemma), Proposition 1 (problem equivalence, monotonic improvement, and hard constraint satisfaction), and importance-sampling equivalence.
- `Papers/arxiv_2205_11814/ExactPenalty.lean`: Lemma 2 ($\kappa \ge \|\bar\lambda\|_\infty$), sharp Lemma 3 and Theorem 1 ($\kappa > \|\bar\lambda\|_\infty$), convex KKT bridge, and geometric penalty schedule threshold attainment.
- `Papers/arxiv_2205_11814/ProximalError.lean`: Lemma 4 (surrogate policy-difference bounds), Theorem 2 (proximal approximation error bound), clipped P3O majorization and anchor properties, and `DecPOCMDP` (`MAP3O`) theorems.
- `Papers/arxiv_2205_11814/Errata.lean`: explicit two-state, two-action, single-constraint CMDP counterexample at the boundary $\kappa = \|\bar\lambda\|_\infty$.
