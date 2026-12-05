# Higher-Order Interaction Model from Geometric Measurements (`arXiv:2211.13001v1`)

Lean 4 formalization of Dohyun Kim, Hansol Park, and Woojoo Shim, *Higher-order interaction model
from geometric measurements* (`arXiv:2211.13001v1`), built on Mathlib, TauCeti, and reusable
`PaperLib` geometry and semialgebraic Łojasiewicz gradient-flow libraries under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`). All sound compiled definitions,
propositions, lemmas, theorems, remarks, and examples from
`multi-interaction-Final_22-11-20_.tex` are formalized; **Corollary 4.1**
(`multi-interaction-Final_22-11-20_.tex:478-486`, `arXiv:2211.13001v1`), which asserts global
$(n - 1)$-affine alignment for generic initial data, is formally refuted on a nonempty open ball of
initial configurations
(`Papers.arxiv_2211_13001.exists_open_ball_noncollinear_limit_reducedSimplicesTwo`,
`Papers.arxiv_2211_13001.not_dense_limit_in_affineSubspaces_reducedSimplicesTwo`) and repaired a
posteriori under limit basepoint nondegeneracy (see `## Refuted Key Results` and
`## Formalization Notes`).

## Source & Attribution

- **Title**: *Higher-order interaction model from geometric measurements*
- **Author(s)**: Dohyun Kim, Hansol Park, Woojoo Shim
- **Copyright**: Copyright © 2022 Dohyun Kim, Hansol Park, Woojoo Shim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.13001 (`arXiv:2211.13001v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Corollary 4.1 (`multi-interaction-Final_22-11-20_.tex:478-486`, `arXiv:2211.13001v1`)**:
  Disproved by `Papers.arxiv_2211_13001.exists_open_ball_noncollinear_limit_reducedSimplicesTwo` and
  `Papers.arxiv_2211_13001.not_dense_limit_in_affineSubspaces_reducedSimplicesTwo` (with standing-hypothesis
  non-vacuity witness `Papers.arxiv_2211_13001.reducedSimplicesTwo_collinear_nonvacuity_witness`; see
  `## Formalization Notes`, Item 5). Even after correcting the ODE reference Eq. (4.1) to
  Eq. (4.2) (and the true reduced gradient flow) and imposing all standing and Theorem 4.1 hypotheses
  ($1 \le n \le d + 1$, $\kappa_n > 0$, permutation symmetry of $\mathcal{S}$, nonempty fibers $\mathcal{S}_i \ne \emptyset$,
  and strictly increasing basepoint indices $(j_1, \dots, j_n)$), global $(n - 1)$-affine alignment fails for every
  initial configuration in a nonempty open ball $U \subset \mathrm{Config}\,2\,4$ around $(0, 0, e_0, e_1)$ on
  $\mathcal{S} = \mathcal{S}_2$, so the aligning initial-data set is neither dense, open dense, comeager, nor full
  Lebesgue measure. The exact a-posteriori alignment theorem under limit basepoint nondegeneracy
  ($\mathrm{Vol}_{n-1}(x_{j_1}^\infty, \dots, x_{j_n}^\infty) \ne 0$) and unconditional consensus for $n = 1$ are
  proved in `Papers.arxiv_2211_13001.exists_affineSubspace_tendsto_of_basepoint_nondeg_gradient`,
  `Papers.arxiv_2211_13001.exists_affineSubspace_tendsto_of_basepoint_nondeg_weighted`,
  `Papers.arxiv_2211_13001.exists_consensus_tendsto_of_isReducedGradientFlowSolution_one`, and
  `Papers.arxiv_2211_13001.exists_consensus_tendsto_of_isReducedWeightedFlowSolution_one`.
  All subsequent compiled items in the paper—including Example 4.1
  (`multi-interaction-Final_22-11-20_.tex:500-513`), which defines $\mathcal{S}_2$ and $\mathcal{S}_3$
  independently, and its a-posteriori basepoint-nondegeneracy specializations—are formalized in
  `Papers/arxiv_2211_13001/ReducedExamples.lean` (no strictly dependent downstream claims are omitted).

## Formalization Notes

1. **Normalization denominator in Eq. (4.2) (`multi-interaction-Final_22-11-20_.tex:425-435`, `arXiv:2211.13001v1`)**:
   Differentiating $\mathcal{V}_n^R(\mathcal{X})$ in Eq. (4.1) with respect to $x_i$ using permutation
   symmetry of $\mathcal{S}$ gives $\nabla_{x_i}\mathcal{V}_n^R(\mathcal{X}) = \frac{\kappa_n}{2|\mathcal{S}|} \sum_{(j_1,\dots,j_n) \in \mathcal{S}_i} \nabla_{x_i}\mathrm{Vol}_n(x_{j_1},\dots,x_{j_n}, x_i)^2$
   with global denominator $2|\mathcal{S}|$ rather than the particle-dependent denominator $2|\mathcal{S}_i|$
   printed on the right-hand side of Eq. (4.2). `Papers.arxiv_2211_13001.reducedWeightedField_ne_gradient_reducedPotential_witness`
   verifies on $\mathcal{S} = \mathcal{S}_2$ ($N = 4$, $n = 2$, $\kappa = 1$) that the two vector fields differ
   by a factor of $6$ on particle $2$. Both the true reduced gradient flow (`IsReducedGradientFlowSolution`) and
   the fiber-weighted system (`IsReducedWeightedFlowSolution`) are formalized in full via `reducedWeightEquiv`.
2. **Coupling positivity ($\kappa_n > 0$) and dimension bound ($n \le d + 1$) in Theorems 3.1 and 4.1 (`multi-interaction-Final_22-11-20_.tex:343-347, 451-457`, `arXiv:2211.13001v1`)**:
   Section 1 (`multi-interaction-Final_22-11-20_.tex:128`) introduces $\kappa_1 \ge 0$, and when $\kappa_n = 0$
   the potential vanishes identically so every constant configuration is stationary
   (`Papers.arxiv_2211_13001.kappa_zero_stationary_noncollinear_witness`); when $n > d + 1$,
   `affineSubspaces d (n - 1)` is empty (`affineSubspaces_eq_empty_of_lt`). Theorems 3.1 and 4.1 are
   formalized with explicit hypotheses $1 \le n$, $n \le d + 1$, and $0 < \kappa$.
3. **Particle-count threshold ($m + 1 \le N$) in Remark 3.1(2) (`multi-interaction-Final_22-11-20_.tex:364-367`, `arXiv:2211.13001v1`)**:
   Any $N$ points in $\mathbb{R}^d$ span an affine subspace of dimension at most $N - 1$, so
   $\mathcal{E}_2 = \mathcal{E}_3$ when $N = 2$ in $\mathbb{R}^2$
   (`Papers.arxiv_2211_13001.affineEquilibriumSet_not_ssubset_of_two_particles`). Strict inclusion
   `affineEquilibriumSet_ssubset` is proved under $1 \le m < n \le d + 1$ and $m + 1 \le N$.
4. **Shared-vertex distinctness in the four-point collinearity implication (`multi-interaction-Final_22-11-20_.tex:441-448`, `arXiv:2211.13001v1`)**:
   If $x_2 = x_3$, both $\mathrm{Vol}_2(x_1, x_2, x_3)$ and $\mathrm{Vol}_2(x_2, x_3, x_4)$ vanish even when
   $\{x_1, x_2, x_4\}$ is non-collinear (`Papers.arxiv_2211_13001.collinear_four_counterexample_of_eq`).
   `Papers.arxiv_2211_13001.collinear_four_of_simplexVol_two_eq_zero_of_ne` proves the sharp implication
   under $x_2 \ne x_3$.
5. **Equation reference (Eq. (4.1) vs. Eq. (4.2)) and non-density failure in Corollary 4.1 (`multi-interaction-Final_22-11-20_.tex:478-486`, `arXiv:2211.13001v1`)**:
   Eq. (4.1) is the algebraic definition of $\mathcal{V}_n^R$, whereas the intended ODE is Eq. (4.2).
   Moreover, around the collapsed equilibrium $X_\star = (0, 0, e_0, e_1) \in (\mathbb{R}^2)^4$ on
   $\mathcal{S} = \mathcal{S}_2$, Łojasiewicz arc-length stability traps every trajectory starting in a nonempty
   open ball $U = B(X_\star, \delta)$ near $X_\star$, keeping $\mathrm{Vol}_2(x_0^\infty, x_2^\infty, x_3^\infty) > 0$.
   This refutes generic-initial-data alignment for both flows
   (`Papers.arxiv_2211_13001.exists_open_ball_noncollinear_limit_reducedSimplicesTwo`,
   `Papers.arxiv_2211_13001.not_dense_limit_in_affineSubspaces_reducedSimplicesTwo`, with standing-hypothesis
   non-vacuity witness `Papers.arxiv_2211_13001.reducedSimplicesTwo_collinear_nonvacuity_witness`); the exact
   a-posteriori condition $\mathrm{Vol}_{n-1}(x_{j_1}^\infty, \dots, x_{j_n}^\infty) \ne 0$ and the $n = 1$
   unconditional case are formalized in `Papers/arxiv_2211_13001/ReducedConvergence.lean`.
6. **Orbit cardinality factor $(n + 1)!$ vs. $n!$ and tuple-length typo in Example 4.1(2) (`multi-interaction-Final_22-11-20_.tex:468-471, 508-511`, `arXiv:2211.13001v1`)**:
   Permuting all $n + 1$ coordinates of $(j_1, \dots, j_n, i)$ with distinct entries yields $(n + 1)!$ tuples per
   choice of $i \notin \{j_1, \dots, j_n\}$, giving $|\mathcal{S}| \le B \cdot (n + 1)! \cdot (N - n)$
   (`Papers.arxiv_2211_13001.card_basepointClosureSimplices_two_three_ne`,
   `Papers.arxiv_2211_13001.card_basepointClosureSimplices_le`,
   `Papers.arxiv_2211_13001.card_basepointClosureSimplices_singleton`). In Example 4.1(2), the left-hand side
   3-tuple $(i, j, k)$ in $(i, j, k) = (1, 2, 3, \ell)$ is formalized as the 4-tuple
   $(i, j, k, m) = (1, 2, 3, \ell)$ in `reducedSimplicesThree`.

## Scope & Mathematical Content

All sound compiled definitions, equations, propositions, lemmas, theorems, remarks, and examples
from `multi-interaction-Final_22-11-20_.tex` (excluding numerical Runge–Kutta simulation plots in
Figures 1–4) are formalized under **standard Lean axioms**, together with the machine-checked
refutation of Corollary 4.1 on generic initial data and its sharp a-posteriori repair:

- **Linear consensus baseline & configuration spaces (Section 1)**: `Config d N`
  (`PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))`), the set `affineSubspaces d k` of
  $k$-dimensional affine subspaces, center-of-mass conservation, explicit exponential solution, and
  asymptotic consensus for Eqs. (1.3)–(1.4).
- **$n$-simplex potential & Cayley–Menger / Heron formulas (Section 2)**:
  `simplexPotential` (Eq. (2.2)), the Cayley–Menger bordered determinant identity (Proposition
  2.1), Heron's triangle area formula and the $n = 3$ tetrahedron formula (Example 2.1), exact
  partial gradients, Euler homogeneity, energy dissipation, and global existence and uniqueness on
  $[0, \infty)$ for the gradient flow Eq. (2.3).
- **Emergent behaviors & equilibrium hierarchy (Section 3 and Appendices A–C)**:
  conservation of center of mass (Proposition 3.1), monotonicity of pairwise squared distances
  (Lemma 3.1, Appendix A) and distances to the center of mass (Lemma 3.2, Appendix B),
  finite-arc-length Łojasiewicz convergence and clustering onto a common $(n - 1)$-dimensional
  affine subspace (Theorem 3.1, Appendix C, under $1 \le n \le d + 1$ and $0 < \kappa$), and
  characterization and strict inclusion hierarchy of equilibrium sets (Remark 3.1).
- **Reduced models, convergence, & sparse simplex families (Section 4)**:
  permutation-symmetric simplex families $\mathcal{S}$ and vertex fibers $\mathcal{S}_i$, the
  reduced potential $\mathcal{V}_n^R$ (Eq. (4.1)), the fiber-weighted vector field (Eq. (4.2)) and
  diagonal coordinate equivalence `reducedWeightEquiv`, global existence and Łojasiewicz convergence
  for both flows, four-point collinearity ($x_2 \ne x_3$), per-simplex affine collapse (Theorem
  4.1), open-ball and non-density refutation of Corollary 4.1 on generic initial data alongside
  global $(n - 1)$-affine alignment under limit basepoint nondegeneracy and unconditional $n = 1$
  consensus, permutation-orbit cardinality bounds $B \cdot (n + 1)! \cdot (N - n)$, and Example 4.1
  ($\mathcal{S}_2$ and $\mathcal{S}_3$).

## Module Structure

- `Papers/arxiv_2211_13001.lean`: top-level umbrella module exporting all paper modules.
- `Papers/arxiv_2211_13001/Basic.lean`: Sections 1 and 2 (`Config`, `affineSubspaces`, linear
  consensus, `simplexPotential`, Cayley–Menger and Heron formulas, partial gradients, global flow).
- `Papers/arxiv_2211_13001/Emergent.lean`: Section 3 and Appendices A–C (Proposition 3.1, Lemma 3.1,
  Lemma 3.2, Theorem 3.1, Remark 3.1).
- `Papers/arxiv_2211_13001/Reduced.lean`: Section 4 potentials, fibers, gradients, and weighted
  coordinate equivalence (`reducedPotential`, `reducedWeightedField`, `reducedWeightEquiv`).
- `Papers/arxiv_2211_13001/ReducedFlow.lean`: global existence, uniqueness, conservation laws, and
  monotonicity for reduced gradient and fiber-weighted flows.
- `Papers/arxiv_2211_13001/ReducedConvergence.lean`: polynomial representations, Łojasiewicz
  convergence, four-point collinearity, Theorem 4.1, a-posteriori basepoint-nondegeneracy
  alignment and $n = 1$ consensus, and orbit cardinality bounds.
- `Papers/arxiv_2211_13001/ReducedExamples.lean`: Example 4.1 ($\mathcal{S}_2$, $\mathcal{S}_3$),
  specialized basepoint alignment corollaries, non-equilibrium joint non-vacuity witnesses, and
  machine-checked counterexamples (including the open-ball and non-density refutation of Corollary
  4.1).
- `Papers/arxiv_2211_13001/formalization.yaml`: `v0.4` formalization provenance and axiom metadata.

## Reusable `PaperLib` Modules

- `PaperLib/Geometry/Euclidean/SimplexVolume.lean`: Cayley–Menger determinant formula for the
  $n$-dimensional volume of an arbitrary $(n + 1)$-tuple in a real inner product space, polynomial
  representation, orthogonal-projection height identity, and exact partial gradients.
- `PaperLib/Analysis/AnalyticOMinimality/SemialgebraicLojasiewicz/Basic.lean`: `o`-minimal
  definable choice and semialgebraic selection infrastructure on $\mathbb{R}^N$.
- `PaperLib/Analysis/AnalyticOMinimality/SemialgebraicLojasiewicz/GradientInequality.lean`:
  multivariate o-minimal, semialgebraic, and polynomial Łojasiewicz gradient inequalities.
- `PaperLib/Analysis/AnalyticOMinimality/SemialgebraicLojasiewicz/GradientFlow.lean`:
  finite-arc-length trajectory convergence and Lyapunov open-ball trapping stability near local
  minima for Łojasiewicz and polynomial pullback gradient flows.
