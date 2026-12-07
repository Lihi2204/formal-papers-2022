# Existence of Solutions to a Generalized Self-Dual Chern–Simons Equation on Finite Graphs

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yuanyang Hu, *"Existence of solutions to a generalized self-dual
Chern-Simons equation on finite graphs"* (`arXiv:2202.02525v3`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on statement discrepancies between `main.tex` (`arXiv:2202.02525v3`,
submitted 2022-02-05, v2 updated 2022-05-01) and the formalized Lean 4 statements.

### 1. Discrete Maximum Principle Hypothesis $K \ge 0$ vs. $K > 0$ (Section 2, Lemma 2.3)

- **Source statement (`main.tex`, lines 147–149)**:
  > Let $G=(V,E)$, where $V$ is a finite set, and $K \ge 0$ is constant. Suppose a real function
  > $u(x): V \to \mathbb{R}$ satisfies $(\Delta - K)u(x) \ge 0$ for all $x \in \mathbb{R}$, then $u(x) \le 0$
  > for all $x \in V$.
- **Note**: In addition to the typographical slip $x \in \mathbb{R}$ for $x \in V$, when $K = 0$,
  every constant function $u \equiv c$ with $c > 0$ satisfies
  $(\Delta - 0)u(x) = \Delta u(x) = 0 \ge 0$ for all $x \in V$, while $u(x) = c > 0$.
- **Formalization & Counterexample**:
  - `Papers.arxiv_2202_02525.maxPrinciple_zero_counterexample` (`Papers/arxiv_2202_02525/GraphCalculus.lean`)
    constructs an explicit counterexample at $K = 0$ on the connected complete graph $K_2$
    (`SimpleGraph (Fin 2)`) with unit edge weights $w \equiv 1$, unit vertex measure $\mu \equiv 1$,
    and $u \equiv 1$, showing `IsPositiveWeightedGraph G w μ`, `0 ≤ K`,
    `∀ x, 0 ≤ graphLaplacian G w μ u x - K * u x`, and `∃ x, 0 < u x`.
  - `Papers.arxiv_2202_02525.maxPrinciple_of_pos` (`Papers/arxiv_2202_02525/GraphCalculus.lean`)
    formalizes the sharp valid maximum principle under the strict positivity hypothesis `0 < K`.
    All applications of Lemma 2.3 in Section 3 of the paper use $K \ge \lambda > 0$ or
    $\hat{\lambda} > 0$, where $0 < K$ holds unconditionally.

## Source & Attribution

- **Title**: *Existence of solutions to a generalized self-dual Chern-Simons equation on finite graphs*
- **Author(s)**: Yuanyang Hu
- **Copyright**: Copyright © 2022 Yuanyang Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.02525v3 (`arXiv:2202.02525v3`; submitted 2022-02-05, v2 updated 2022-05-01); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Summary

Let $G = (V, E)$ be a connected finite simple graph equipped with symmetric strictly positive
edge weights $w_{xy} = w_{yx} > 0$ along edges $x \sim y$ and a strictly positive vertex measure
$\mu : V \to (0, +\infty)$ with total volume $\mathrm{Vol}(V) = \sum_{x \in V} \mu(x)$. For
$\lambda > 0$ and vertices $p_1, \dots, p_N \in V$ ($N \ge 1$), the generalized self-dual
Chern–Simons equation on $V$ is
$$\Delta u = \lambda e^u (e^u - 1)^5 + 4\pi \sum_{s=1}^N \delta_{p_s},$$
where $\Delta u(x) = \frac{1}{\mu(x)} \sum_{y \sim x} w_{yx}(u(y) - u(x))$ is the negative-semidefinite
discrete Laplacian and $\delta_p(x) = \mu(p)^{-1} \mathbf{1}_{\{x = p\}}$.

Theorem 1.1 (`Papers.arxiv_2202_02525.theorem_1_1`) establishes the existence of a critical
threshold
$$\hat{\lambda} \ge \frac{6^6}{5^5}\frac{4\pi N}{\mathrm{Vol}(V)}$$
such that:
1. When $\lambda > \hat{\lambda}$, the equation admits at least two distinct solutions $u_1 \neq u_2$;
2. When $\lambda = \hat{\lambda}$, the equation admits at least one solution;
3. When $0 < \lambda < \hat{\lambda}$, the equation admits no solution.

All statements and proofs are proved unconditionally under standard Lean axioms. For Lemma 2.3,
the source preprint writes $K \ge 0$ in the discrete maximum principle for $(\Delta - K)u \ge 0$;
see `## Formalization Notes` for the $K = 0$ counterexample and sharp $K > 0$ statement.

## Module Map

| Module | Source correspondence (`main.tex`) | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2202_02525.lean` | Umbrella export | Re-exports all modules below |
| `Papers/arxiv_2202_02525/GraphCalculus.lean` | Sections 1–2 (Eq. (1.3), Eq. (2.1), Lemmas 2.2, 2.3, 2.4), Section 3 (Eq. (3.2), Definition 3.1) | `IsPositiveWeightedGraph`, `graphLaplacian`, `carreDuChamp`, `poincare_inequality`, `maxPrinciple_of_pos`, `maxPrinciple_zero_counterexample`, `lpNorm_le_gradNorm` |
| `Papers/arxiv_2202_02525/GraphSobolev.lean` | Section 2 ($W^{1,2}(V)$, Lemma 2.1), Section 3 (Eq. (3.1), Eq. (3.3)) | `GraphSobolevSpace`, `sobolevSpace_precompact`, `exists_shiftedLaplacian_eq`, `exists_graphLaplacian_eq_of_integral_zero`, `exists_backgroundPotential` |
| `Papers/arxiv_2202_02525/MonotoneMethod.lean` | Section 3 ($F(y) \ge -5^5/6^6$, Eq. (3.3), Lemmas 3.1, 3.2, 3.3, 3.4) | `csNonlinearity`, `necessary_lambda_ge_criticalLowerBound`, `monotoneSeq`, `monotoneSeq_antitone`, `subsolution_le_monotoneSeq`, `exists_reducedSolution_of_large_lambda`, `solution_lt_zero`, `criticalLambda`, `exists_critical_lambda` |
| `Papers/arxiv_2202_02525/VariationalFunctional.lean` | Section 3 (Eq. (3.11), Lemma 3.5) | `energyFunctional`, `energyFunctionalH1`, `contDiff_energyFunctionalH1`, `fderiv_energyFunctionalH1_eq_zero_iff`, `exists_localMin_reducedSolution` |
| `Papers/arxiv_2202_02525/PalaisSmale.lean` | Section 3 (Lemma 3.6, Eq. (3.30)) | `palaisSmale_energyFunctionalH1`, `energyFunctionalH1_sub_const_le`, `exists_sub_const_energyFunctionalH1_lt` |
| `Papers/arxiv_2202_02525/MainTheorem.lean` | Section 3 (`main.tex:424-452`), Section 1 (Theorem 1.1) | `exists_two_reducedSolutions_of_gt_criticalLambda`, `theorem_1_1`, `theorem_1_1_complete_graph_fin2_witness` |
