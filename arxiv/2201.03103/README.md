# Dual Seminorms, Ergodic Coefficients and Semicontraction Theory (`arXiv:2201.03103`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giulia De Pasquale, Kevin D. Smith, Francesco Bullo, and Maria Elena
Valcher, *"Dual Seminorms, Ergodic Coefficients and Semicontraction Theory"*,
[arXiv:2201.03103](https://arxiv.org/abs/2201.03103) (`arXiv:2201.03103v3`, 2022-12-20; compiled TeX
source `main.tex` and `header.tex`, with `\includeversion{arxiv}`
active and `\excludeversion{tac}` / `\begin{comment}` / orphan `nomenclature.tex` excluded). All
declarations live inside `namespace Papers.arxiv_2201_03103`.

## Source & Attribution

- **Title**: *Dual Seminorms, Ergodic Coefficients and Semicontraction Theory*
- **Author(s)**: Giulia De Pasquale, Kevin D. Smith, Francesco Bullo, Maria Elena Valcher
- **Copyright**: Copyright © 2022 Giulia De Pasquale, Kevin D. Smith, Francesco Bullo, Maria Elena
  Valcher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.03103 (`arXiv:2201.03103v3`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Every discrepancy between the compiled `arXiv:2201.03103v3` TeX statements (`main.tex`) and the
verified Lean 4 theorems is documented below together with its counterexample and sharp repair:

1. **Missing $1/2$ factor in $\ell_2$ consensus seminorms (Example 10, `main.tex:498, 505`,
   `arXiv:2201.03103v3`):**
   With ordered double summation $\sum_{i,j} (x_i - x_j)^2$, the paper omits a factor of $1/2$:
   at $n = 2$ and $x = (1, 0)$, $|\!|\!|x|\!|\!|_{\mathrm{proj}, 2} = |\!|\!|x|\!|\!|_{\mathrm{dist}, 2} = 1/\sqrt{2}$
   while $(\frac{1}{n} \sum_{i,j} (x_i - x_j)^2)^{1/2} = 1$. Refuted by
   `Papers.arxiv_2201_03103.exists_not_consensus_proj_two_without_half` and
   `Papers.arxiv_2201_03103.exists_not_consensus_dist_two_without_half`, and repaired with the
   factor $1/(2n)$ in `Papers.arxiv_2201_03103.projSeminorm_two_consensus_eq` and
   `Papers.arxiv_2201_03103.distSeminorm_two_consensus_eq`.

2. **Column-stochastic $\ell_2$-projection formula and $2 \le n$ index guard (Corollary 19,
   `main.tex:1002–1003, 1008–1012`, `arXiv:2201.03103v3`):**
   For column-stochastic $A$, eq. (18) writes $|\!|\!|A|\!|\!|_{\mathrm{proj}, 2} =
   \|\Pi_n A\|_2 = \min\{b \ge 0 : A^\top \Pi_n A \preceq b^2 \Pi_n\}$. This fails on the
   column-stochastic matrix $A = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ (`n = 2`), where
   $|\!|\!|A|\!|\!|_{\mathrm{proj}, 2} = 0$, $\|\Pi_2 A\|_2 = 1$, and $A^\top \Pi_2 A \preceq b^2 \Pi_2$
   is infeasible for all $b \ge 0$. Refuted by
   `Papers.arxiv_2201_03103.exists_not_ind_norm_pi2_literal`, and repaired via duality in
   `Papers.arxiv_2201_03103.inducedSeminorm_proj_two_colStochastic` as
   $|\!|\!|A|\!|\!|_{\mathrm{proj}, 2} = \|A \Pi_n\|_2 = \min\{b \ge 0 : A \Pi_n A^\top \preceq b^2 \Pi_n\}$.
   Additionally, the off-diagonal $\max_{i \ne j}$ / $\min_{i \ne j}$ formulas
   eqs. (16) and (17) require $2 \le n$ so the off-diagonal
   index set is nonempty (`inducedSeminorm_dist_top_rowStochastic`,
   `inducedSeminorm_proj_one_colStochastic`).

3. **Projection logarithmic seminorms of $-L$ (Corollary 24,
   `main.tex:1286–1298`, `arXiv:2201.03103v3`):**
   The $p = 2$ LMI formula holds unconditionally for $2 \le n$
   (`Papers.arxiv_2201_03103.logSeminorm_proj_two_neg_laplacian_eq_isLeast`), because
   $|\!|\!|\cdot|\!|\!|_{\mathrm{proj}, 2} = |\!|\!|\cdot|\!|\!|_{\mathrm{dist}, 2}$ and $\Pi_n L + L^\top \Pi_n$
   vanishes on $\mathrm{span}\{\mathbf{1}_n\}$. However, the explicit formulas for
   $\mu_{\mathrm{proj}, 1}(-L)$ (`main.tex:1291`) and $\mu_{\mathrm{proj}, \infty}(-L)$ (`main.tex:1296`) fail on
   general non-weight-balanced graphs: on the $3 \times 3$ zero-diagonal positive-off-diagonal
   adjacency matrix $A = \begin{pmatrix} 0 & 10 & 1 \\ 1 & 0 & 1 \\ 1 & 1/2 & 0 \end{pmatrix}$, both
   $\mu_{\mathrm{proj}, 1}(-L) \ge 2/3 > 0$ and $\mu_{\mathrm{proj}, \infty}(-L) \ge 2/3 > 0$, whereas the stated
   formulas yield $-5/2 < 0$ and $-2 < 0$. Refuted by
   `Papers.arxiv_2201_03103.exists_not_logSeminorm_proj_one_neg_laplacian` and
   `Papers.arxiv_2201_03103.exists_not_logSeminorm_proj_top_neg_laplacian`, and repaired under
   the weight-balance condition $A \mathbf{1}_n = A^\top \mathbf{1}_n$ in
   `Papers.arxiv_2201_03103.logSeminorm_proj_one_neg_laplacian_of_balanced` and
   `Papers.arxiv_2201_03103.logSeminorm_proj_top_neg_laplacian_of_balanced`.

4. **Domain invariance and $m$-step vs. one-step discrete semicontractivity (Lemma 26,
   Definition 27, Theorem 29, Theorem 30, and Lemma 32,
   `main.tex:1330–1334, 1389–1400, 1540–1656, 1870–1890`, `arXiv:2201.03103v3`):**
   - For Lemma 26, the differential condition $Df(x) V \subseteq V$ on $C$ implies
     $f(x + v) - f(x) \in V$ for all $x \in C, v \in V$ when $C$ is $V$-translation invariant
     (in particular $C = \mathbb{R}^n$), whereas on a general open set $C$ it can fail: proved under
     $V$-translation invariance (`Papers.arxiv_2201_03103.isSubspaceInvariantOn_iff_fderiv`,
     `isSubspaceInvariantOn_univ_iff_contDiffOn`) with a disconnected-domain counterexample
     (`Papers.arxiv_2201_03103.exists_not_lem_invariance_without_domain_invariant`).
   - Definition 27 allows an arbitrary contraction step $m \ge 1$ with
     rate $\rho^{1/m}$, while Theorems 29 and 30
     state single-step ($k = 1$) bounds with rate $\rho$ and trajectory contraction at every
     step $k$. At $m = 2$, $f(k, x) = \begin{pmatrix} 0 & 2 \\ 0 & 0 \end{pmatrix} x$ has $f^2 = 0$
     (witnessed with rate $\rho = 1/4$) yet single-step expansion $2 > 0$, refuted by
     `Papers.arxiv_2201_03103.exists_not_contrperpdy_step_one_of_two_step`. The single-step
     conclusions hold under $m = 1$ (`dt_invariance_perp_contraction`, `dt_semicontracting_invariance`,
     `dt_semicontracting_conservation`), and for general $m \ge 1$ along $m$-step subsequences
     $k \mapsto m k$ (`dt_invariance_trajectory_bound`).
   - For continuous-time affine flow systems (Lemma 32 part 2,
     `main.tex:1870–1878, 1885–1890`), invariance of $\mathcal{K}^\perp$ and the contraction bound
     can fail when $t \mapsto A(t)$ is unbounded near $0$: with $m(t) = 2 / t$ ($t \neq 0$,
     $m(0) = 0$) in dimension $2$ and $\mu_{\mathrm{dist}, 2}(A(t)) \le -2$, a differentiable solution
     starting in $\mathcal{K}^\perp$ exits $\mathcal{K}^\perp$ and grows in
     $|\!|\!|\cdot|\!|\!|_{\mathrm{proj}, 2}$, refuted by
     `Papers.arxiv_2201_03103.exists_not_ct_affine_flow_without_bounded`. Invariance and
     contraction hold sharply under local entrywise boundedness of $A$ on compact intervals
     $[0, t]$ (`Papers.arxiv_2201_03103.ct_affine_flow_semicontracting`,
     `Papers.arxiv_2201_03103.ct_affine_semicontracting`), and unconditionally whenever
     $x(t) - y(t) \in \mathcal{K}^\perp$ (`ct_affine_flow_semicontracting_of_mem`).

5. **Differentiability of $\|\cdot\|_p$ at the origin (Lemma 37, `main.tex:2177–2186`,
   `arXiv:2201.03103v3`):**
   Part 1 claims $\|x\|_p$ is differentiable on all of $\mathbb{R}^n$ for $p \in (1, \infty)$,
   which fails at $x = 0$ for every $n \ge 1$ (`Papers.arxiv_2201_03103.exists_not_differentiableAt_lpNorm_zero`).
   The derivative and gradient formulas hold on $\mathbb{R}^n \setminus \{0\}$
   (`Papers.arxiv_2201_03103.hasFDerivAt_lpNorm_of_ne_zero`, `dotProduct_lpNormGrad_eq`,
   `lpNorm_lpNormGrad_eq_one`).

6. **Resolution of Conjecture 40 (`main.tex:2387–2393`, `arXiv:2201.03103v3`):**
   Conjecture 40 asks whether $|A|_p = |\!|\!|A|\!|\!|_{\mathrm{dist}, p}$ holds for every
   row-stochastic matrix $A$ and $p \in [1, \infty]$. The equality holds at $p = 1$
   (`Papers.arxiv_2201_03103.deflatedInducedNorm_one_eq_inducedSeminorm_dist`) and $p = 2$
   (`Papers.arxiv_2201_03103.deflatedInducedNorm_two_eq_inducedSeminorm_dist`), and is **false** at
   $p = \infty$ (`Papers.arxiv_2201_03103.exists_not_conj_distdefl`), where a $4 \times 4$
   strictly positive primitive row-stochastic matrix satisfies $|\!|\!|A|\!|\!|_{\mathrm{dist}, \infty} =
   \tau_1(A) = 2/5 < 1/2 \le |A|_\infty$.

## Architecture & Source Mapping

Root export module: [`Papers/arxiv_2201_03103.lean`](Papers/arxiv_2201_03103/).

1. [`Papers/arxiv_2201_03103/Defs.lean`](Papers/arxiv_2201_03103/Defs.lean) (`Papers.arxiv_2201_03103.Defs`) — Notation and basic objects (`main.tex:245–420, 1041–1046, 1163–1184`):
   - Vectors & projectors: `onesVec`, `avgVec`, `orthProjVec`, `centeringProj`, `completeIncidenceMatrix`, `orthProjMap`, `orthProjMatrix`, `adjacencyLaplacian`.
   - Seminorms & ergodicity: `seminormKernel`, `orthComplement`, `exists_orth_decomp`, `IsKernelInvariant`, `weightedSeminorm`, `inducedSeminorm`, `exists_isMaxOn_inducedSeminorm`, `lpMatrixNorm`, `ergodicityCoeffLpSubspace`, `ergodicityCoeffLp`, `stochErgodicityCoeffLp`, `deflatedInducedNorm`.
2. [`Papers/arxiv_2201_03103/SeminormCore.lean`](Papers/arxiv_2201_03103/SeminormCore.lean) (`Papers.arxiv_2201_03103.SeminormCore`) — Projectors, quotient normed space, projection/distance/log seminorms, and LMI (`main.tex:258–344, 412–483`):
   - Orthogonal projector API (`orthProjMatrix_mulVec`, `orthProjMatrix_transpose`, `orthProjMatrix_mul_self`, `orthProjMatrix_span_onesVec`, `forall_mem_orthComplement_mulVec_iff`).
   - Lemma 2 (`seminorm_orthProjMatrix_mulVec`), conditional submultiplicativity (`inducedSeminorm_mulVec_le`), Remark 3 (`OrthSpace`, `projRestrictCLM`, `inducedSeminorm_eq_opNorm`, `projNormSeminorm`).
   - Definition 8, eqs. (7)–(8) (`projSeminorm`, `distSeminorm`), Lemma 9 (`seminormKernel_projSeminorm`, `seminormKernel_distSeminorm`, `distSeminorm_le_min_norm_projSeminorm`).
   - Definition 5 (`logSeminorm`, `tendsto_logSeminorm`, `logSeminorm_proj_orthProjMatrix`) and Lemma 7 (`lpMatrixNorm_two_eq_isLeast`).
3. [`Papers/arxiv_2201_03103/Preliminary.lean`](Papers/arxiv_2201_03103/Preliminary.lean) (`Papers.arxiv_2201_03103.Preliminary`) — Induced matrix seminorm properties & ergodicity coefficients (`main.tex:372–389, 811–858`):
   - Lemma 17 parts (ii)–(v): `inducedSeminorm_mul_le_of_transpose_invariant` (part (ii)), `inducedSeminorm_eq_sSup_unconstrained` (part (iii)), `inducedSeminorm_mulVec_le_of_isKernelInvariant` (part (iv)), `inducedSeminorm_mul_le` (part (v)), and sharpness counterexamples (`exists_not_inducedSeminorm_mul_le_left`, `exists_not_inducedSeminorm_mul_le`).
   - Unit-sphere ergodicity characterization (`ergodicityCoeffLpSubspace_eq_sSup_unitSphere`), rank-one deflation bound (`ergodicityCoeffLp_le_lpMatrixNorm_transpose_sub_vecMulVec`), and Dobrushin identities (`stochErgodicityCoeffLp_one_eq`, `weightedSeminorm_infty_completeIncidence_eq_spanSeminorm`, `inducedSeminorm_weightedSeminorm_infty_completeIncidence_le`).
4. [`Papers/arxiv_2201_03103/Duality.lean`](Papers/arxiv_2201_03103/Duality.lean) (`Papers.arxiv_2201_03103.Duality`) — Consensus/TV examples, duality theorems, and Appendix lemmas (`main.tex:489–670, 912–942, 1141–1160, 2177–2384`):
   - Consensus examples (Example 10: `projSeminorm_one_consensus_eq`, `projSeminorm_two_consensus_eq`, `projSeminorm_top_consensus_eq`, `distSeminorm_one_consensus_eq`, `distSeminorm_two_consensus_eq`, `distSeminorm_top_consensus_eq` + missing-`1/2` counterexamples).
   - Total variation example (Example 11: `finTvDist_eq_half_projSeminorm_one` via `ProbabilityTheory.finTvDist` and `Optimization.probSimplex`).
   - Dual seminorms (Definition 12, Lemma 13): `dualSeminormOn`, `dualSeminorm`, `seminormKernel_dualSeminorm`.
   - Hölder & Markov contraction inequality (Lemma 14, Remark 15): `abs_dotProduct_le_lpNorm_mul`, `lpNorm_eq_sSup_dotProduct`, `markov_contraction_ineq`, `markov_contraction_ineq_le_proj`.
   - Appendix Lemmas 37, 38, and 39: `exists_not_differentiableAt_lpNorm_zero`, `hasFDerivAt_lpNorm_of_ne_zero`, `dotProduct_lpNormGrad_eq`, `lpNorm_lpNormGrad_eq_one`, `exists_distCoefMap`, `exists_projCoefMap`.
   - Duality theorems: Theorem 16 (`distSeminorm_eq_dualSeminorm_projSeminorm`, `projSeminorm_eq_dualSeminorm_distSeminorm`), Theorem 18 (`inducedSeminorm_proj_transpose_eq_dist`, `ergodicityCoeffLpSubspace_eq_inducedSeminorm_dist`), Theorem 22 (`logSeminorm_dist_eq_proj_transpose`).
5. [`Papers/arxiv_2201_03103/InvarianceAndNL.lean`](Papers/arxiv_2201_03103/InvarianceAndNL.lean) (`Papers.arxiv_2201_03103.InvarianceAndNL`) — Nonlinear invariance, conservation, and semicontraction (`main.tex:1326–1400, 1540–1656, 1838–1846, 1908–1984`):
   - Subspace invariance (Definition 25, Lemma 26): `IsSubspaceInvariantOn`, `isSubspaceInvariantOn_iff_fderiv`, `exists_not_lem_invariance_without_domain_invariant`.
   - Discrete-time semicontraction (Definition 27, Theorem 29, Theorem 30): `dtFlow`, `IsStronglySemicontractingDT`, `IsStronglyOneStepSemicontractingDT`, `dt_semicontracting_invariance`, `dt_invariance_trajectory_bound`, `dt_semicontracting_conservation`, and `exists_not_contrperpdy_step_one_of_two_step`.
   - Continuous-time semicontraction (Definition 31, Theorem 33, Theorem 34): `IsCTSystemTrajectory`, `IsStronglySemicontractingCT`, `ct_semicontracting_invariance`, `ct_semicontracting_conservation`.
6. [`Papers/arxiv_2201_03103/MainEquivalence.lean`](Papers/arxiv_2201_03103/MainEquivalence.lean) (`Papers.arxiv_2201_03103.MainEquivalence`) — Explicit stochastic matrix seminorms, optimal deflation, and Conjecture 40 (`main.tex:902–908, 984–1077, 2387–2393`):
   - Hölder matrix duality (`lpMatrixNorm_transpose_eq`) and rank-one $p=2$ equivalence (`ergodicityCoeffLp_top_eq_deflatedInducedNorm_one`, `main_the_two`).
   - Corollary 19 (Formulas for induced matrix seminorms): `inducedSeminorm_dist_one_rowStochastic`, `inducedSeminorm_dist_two_rowStochastic`, `inducedSeminorm_dist_top_rowStochastic`, `inducedSeminorm_proj_one_colStochastic`, `inducedSeminorm_proj_two_colStochastic`, `inducedSeminorm_proj_top_colStochastic`, `exists_not_ind_norm_pi2_literal`.
   - Lemma 21: `inducedSeminorm_dist_le_deflatedInducedNorm_le_lpMatrixNorm`.
   - Conjecture 40: `deflatedInducedNorm_one_eq_inducedSeminorm_dist`, `deflatedInducedNorm_two_eq_inducedSeminorm_dist`, `exists_not_conj_distdefl`.
7. [`Papers/arxiv_2201_03103/AffineSemicontraction.lean`](Papers/arxiv_2201_03103/AffineSemicontraction.lean) (`Papers.arxiv_2201_03103.AffineSemicontraction`) — Discrete- and continuous-time affine averaging and flow systems (`main.tex:1411–1464, 1849–1903`):
   - Lemma 28: `dt_affine_averaging_semicontracting`, `dt_affine_flow_semicontracting`, `dt_affine_semicontracting`.
   - Lemma 32: `ct_affine_averaging_semicontracting`, `ct_affine_flow_semicontracting_of_mem`, `ct_affine_flow_semicontracting`, `ct_affine_semicontracting`, `exists_not_ct_affine_flow_without_bounded`.
   - Joint standing-hypothesis witnesses: `exists_dt_affine_semicontracting_witness`, `exists_ct_affine_semicontracting_witness`.
8. [`Papers/arxiv_2201_03103/LogSeminorms.lean`](Papers/arxiv_2201_03103/LogSeminorms.lean) (`Papers.arxiv_2201_03103.LogSeminorms`) — Explicit Laplacian logarithmic seminorms (`main.tex:1163–1299`):
   - Theorem 23: `logSeminorm_dist_one_neg_laplacian`, `logSeminorm_dist_two_neg_laplacian_eq_isLeast`, `logSeminorm_dist_top_neg_laplacian`.
   - Corollary 24: `logSeminorm_proj_two_neg_laplacian_eq_isLeast`, `exists_not_logSeminorm_proj_one_neg_laplacian`, `exists_not_logSeminorm_proj_top_neg_laplacian`, `logSeminorm_proj_one_neg_laplacian_of_balanced`, `logSeminorm_proj_top_neg_laplacian_of_balanced`, `exists_balanced_digraph_witness`.
9. [`Papers/arxiv_2201_03103/GraphConditions.lean`](Papers/arxiv_2201_03103/GraphConditions.lean) (`Papers.arxiv_2201_03103.GraphConditions`) — Graph-theoretic averaging semicontractivity (`main.tex:2038–2125`):
   - Lemma 35: `dt_averaging_dist_one_of_primitive`, `dt_averaging_dist_two_of_weaklyConnected`, `dt_averaging_dist_top_of_globallyReachable`.
   - Lemma 36: `ct_averaging_dist_one_of_inDeg`, `ct_averaging_dist_two_of_weaklyConnected`, `ct_averaging_dist_top_of_commonOutNeighbor`.
   - Joint standing-hypothesis witnesses: `exists_dt_averaging_witness`, `exists_ct_averaging_witness`.
