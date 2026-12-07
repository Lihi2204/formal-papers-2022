# Formalization of arXiv:2202.05039 — *Existence and uniqueness of solutions to Bogomol'nyi equations on graphs*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All definitions, lemmas, propositions, theorems, and the Section 4 unit-measure specialization in `BKMStouairxiv.tex` (`arXiv:2202.05039v2`) are formalized unconditionally using standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no mathematical divergences from the source statements. Minor strict generalizations—such as allowing arbitrary `k : ℕ`, `z : Fin k → V`, and `n : Fin k → ℕ` in the Bogomol'nyi equation, arbitrary `N : ℝ` in the reduced-equation lemmas, and omitting connectedness where it is not mathematically required (Lemmas 2.1, 2.2, 3.3, 3.4, and 3.7)—strictly strengthen the corresponding source statements.

## Source & Attribution

- **Title**: *Existence and uniqueness of solutions to Bogomol'nyi equations on graphs*
- **Author**: Yuanyang Hu
- **Copyright**: Copyright © 2022 Yuanyang Hu (the staged LaTeX source also carries the journal-class header `\copyrightinfo{}{Korean Mathematical Society}`), retained under the source license below.
- **Source**: [arXiv:2202.05039v2](https://arxiv.org/abs/2202.05039v2) (staged source `BKMStouairxiv.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind as described in Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2202_05039/` (together with `Papers/arxiv_2202_05039.lean` and `README.md`) constitute an AI-generated formalization adapted and translated from the source preprint into Lean 4. No endorsement by or affiliation with the original author or copyright holders is implied.

## Scope

This directory provides a complete, unconditional, `sorry`-free Lean 4 (`v4.36.0`) formalization of every definition, lemma, proposition, theorem, and concluding unit-measure specialization in `BKMStouairxiv.tex` (`arXiv:2202.05039v2`).

- **Root umbrella**: `Papers/arxiv_2202_05039.lean` (`Papers.arxiv_2202_05039`)
- **Reused foundations**: `Mathlib` (`SimpleGraph`, `InnerProductSpace`, `IsCoercive.continuousLinearEquivOfBilin` Lax–Milgram theorem, `IsCompactOperator.hasEigenvalue_or_mem_resolventSet` Fredholm alternative) and `PaperLib.Combinatorics.WeightedGraph` (`DifferentialCalculus`, `Laplacian`, `Metric`).

## Mathematical Overview

On a connected finite graph $G = (V, E)$ equipped with symmetric edge weights $w : V \times V \to [0, \infty)$ satisfying $w_{xy} > 0 \iff x \sim y$ and a positive vertex measure $\mu : V \to (0, \infty)$ of total volume $|V| = \sum_{x \in V} \mu(x)$, the discrete Bogomol'nyi multivortex equation is

$$\Delta u = \mathrm{e}^u - 1 + 4\pi \sum_{s=1}^k n_s \delta_{z_s} \quad \text{on } G,$$

where $\Delta u(x) = \mu(x)^{-1} \sum_{y \sim x} w_{yx} (u(y) - u(x))$ and $\delta_z(x) = \mu(z)^{-1} \mathbf{1}_{x = z}$.

1. **Weighted Graph Calculus & Function Spaces (`Defs.lean`)**:
   - Models compatible edge weights (`Papers.arxiv_2202_05039.IsEdgeWeight`), vertex volume (`Papers.arxiv_2202_05039.measureVol`), discrete integration (`Papers.arxiv_2202_05039.measureIntegral`), Dirac masses (`Papers.arxiv_2202_05039.diracDelta`), the $\mu$-weighted graph Laplacian (`Papers.arxiv_2202_05039.measureLaplacian`), the carré du champ bilinear form $\Gamma(u, v)$ (`Papers.arxiv_2202_05039.gradForm`), and gradient length $|\nabla u|$ (`Papers.arxiv_2202_05039.gradLength`), bridged directly to `WeightedGraph.graphLaplacian` and `WeightedGraph.edgeInner`.
   - Equips $L^2(V, \mu)$ (`Papers.arxiv_2202_05039.MeasureL2`) and the discrete Sobolev space $W^{1,2}(V) = H^1(V)$ (`Papers.arxiv_2202_05039.SobolevW12`) with genuine real Hilbert-space structures, isometric bridge to `SimpleGraph.WeightedL2`, and continuous Sobolev embedding `Papers.arxiv_2202_05039.sobolevToL2`.
2. **Discrete Elliptic Preliminaries (`Preliminaries.lean`)**:
   - Proves sequential precompactness of bounded sequences in $W^{1,2}(V)$ (Lemma 2.1), the discrete maximum principle for $(\Delta - K) u \ge 0$ and bijectivity of $\Delta - K$ for $K > 0$ (Lemma 2.2), the uniform mean-zero Poincaré inequality on connected finite weighted graphs (Lemma 2.3), and the zero-integral solvability and uniqueness-up-to-constants characterization of $-\Delta u = f$ together with the vortex Poisson background decomposition (Lemma 2.4).
3. **Lax–Milgram Bijectivity, Compact Inverse & Fredholm Step (`LinearOperator.lean`)**:
   - Constructs the continuous coercive bilinear form $B(u, v) = \int_V (\Gamma(u, v) + (\mathrm{e}^{u_0} + 1) u v) \, \mathrm{d}\mu$ (`Papers.arxiv_2202_05039.bogomolnyiBilin`) and linearized operator $P = \Delta - \mathrm{e}^{u_0} - 1 : W^{1,2}(V) \to L^2(V)$ (`Papers.arxiv_2202_05039.bogomolnyiLinOp`), proving bijectivity via Mathlib's Lax–Milgram theorem (Proposition 3.1), $L^2 \to H^1$ energy estimates and operator compactness of $P^{-1}$ (Proposition 3.2), and Fredholm alternative solvability of $(\Delta - \mathrm{e}^{u_0}) U = g$.
4. **Upper/Lower Solutions, Monotone Iteration & Main Characterization (`Bogomolnyi.lean`)**:
   - Proves the necessary volume bound $4\pi N < |V|$ (Lemma 3.3), uniqueness for the reduced equation (Lemma 3.4), existence of ordered sub- and supersolutions $Z \le U$ when $|V| > 4\pi N$ (Lemma 3.5), monotone convergence of the iterative scheme $(\Delta - K) w_{n+1} = \mathrm{e}^{u_0 + w_n} - K w_n + 4\pi N f - 1$ to the unique reduced solution (Lemma 3.6), uniqueness for the Bogomol'nyi equation (Lemma 3.7), the main necessary and sufficient condition $N < |V| / (4\pi)$ (`Papers.arxiv_2202_05039.existsUnique_isBogomolnyiSol_iff`, Theorem 2.5), the unit-measure specialization $\mu \equiv 1$ (Section 4), and concrete multi-vertex subcritical, critical, and supercritical multivortex witnesses on $C_4$, $K_{33}$, and $K_4$.

## Source-to-Lean Correspondence

| Paper Item (`BKMStouairxiv.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 & 2, Bogomol'nyi eq. (1) (lines 67–73) | `Defs.lean` | `diracDelta`, `vortexSource`, `IsBogomolnyiSol` |
| Sec. 2, Weighted graph, $\Delta$ (3), $\Gamma$ (4), $\lvert\nabla u\rvert$ (5), $L^p$, $W^{1,2}$ (lines 80–104) | `Defs.lean` | `IsEdgeWeight`, `measureVol`, `measureIntegral`, `measureLaplacian`, `gradForm`, `gradLength`, `measureLpNorm`, `MeasureL2`, `SobolevW12`, `sobolevToL2` |
| Sec. 2, Lemma 2.1 (lines 107–109) | `Preliminaries.lean` | `isCompact_closedBall_sobolevW12`, `exists_tendsto_subseq_of_isBounded_sobolevW12`, `exists_tendsto_subseq_of_norm_le_sobolevW12` |
| Sec. 2, Lemma 2.2 (lines 111–113) | `Preliminaries.lean` | `nonpos_of_measureLaplacian_sub_mul_nonneg`, `shiftedLaplacianLinearEquiv` |
| Sec. 2, Lemma 2.3 (lines 115–118) | `Preliminaries.lean` | `exists_poincare_const` |
| Sec. 2, Eq. (6) & Lemma 2.4 (lines 120–203) | `Preliminaries.lean` | `exists_neg_measureLaplacian_eq_iff`, `exists_const_sub_of_neg_measureLaplacian_eq`, `existsUnique_zero_mean_neg_measureLaplacian_eq` |
| Sec. 2 & 3, Theorem 2.5 (lines 208–213, 437–439) | `Bogomolnyi.lean` | `existsUnique_isBogomolnyiSol_iff`, `exists_isBogomolnyiSol_iff` |
| Sec. 3, Poisson background & reduced eq. (lines 216–227) | `Defs.lean`, `Preliminaries.lean` | `IsReducedBogomolnyiSol`, `isBogomolnyiSol_iff_isReducedBogomolnyiSol`, `exists_poissonBackground` |
| Sec. 3, Proposition 3.1 (lines 229–274) | `LinearOperator.lean` | `bogomolnyiBilin`, `isCoercive_bogomolnyiBilin`, `bogomolnyiLinOp`, `bijective_bogomolnyiLinOp`, `bogomolnyiLinEquiv` |
| Sec. 3, Proposition 3.2 (lines 276–299) | `LinearOperator.lean` | `bogomolnyiLinInv`, `exists_pos_norm_sq_bogomolnyiLinInv_le`, `isCompactOperator_bogomolnyiLinInv` |
| Sec. 3, Lemma 3.3 (lines 302–310) | `Bogomolnyi.lean` | `four_pi_mul_lt_measureVol_of_isReducedBogomolnyiSol`, `lt_measureVol_div_four_pi_of_isReducedBogomolnyiSol` |
| Sec. 3, Lemma 3.4 (lines 313–325) | `Bogomolnyi.lean` | `eq_of_isReducedBogomolnyiSol`, `subsingleton_isReducedBogomolnyiSol` |
| Sec. 3, Lemma 3.5 (lines 327–355) | `LinearOperator.lean`, `Bogomolnyi.lean` | `exists_measureLaplacian_sub_exp_mul_eq`, `exists_upper_lower_reducedBogomolnyi` |
| Sec. 3, Lemma 3.6 (lines 357–418) | `Bogomolnyi.lean` | `bogomolnyiIter`, `exists_tendsto_bogomolnyiIter`, `existsUnique_isReducedBogomolnyiSol` |
| Sec. 3, Lemma 3.7 (lines 420–435) | `Bogomolnyi.lean` | `eq_of_isBogomolnyiSol`, `subsingleton_isBogomolnyiSol` |
| Sec. 4, Unit measure $\mu \equiv 1$ (lines 443–448) | `Bogomolnyi.lean` | `existsUnique_isBogomolnyiSol_unitMeasure_iff`, `exists_isBogomolnyiSol_unitMeasure_iff` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2202_05039/Defs.lean` | 988 |
| `Papers/arxiv_2202_05039/Preliminaries.lean` | 523 |
| `Papers/arxiv_2202_05039/LinearOperator.lean` | 795 |
| `Papers/arxiv_2202_05039/Bogomolnyi.lean` | 754 |
| `Papers/arxiv_2202_05039.lean` | 86 |
| **Total (`Papers/arxiv_2202_05039*`)** | **3,146** |
