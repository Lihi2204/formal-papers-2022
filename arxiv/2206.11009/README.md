# An Interior-Point-Inspired Algorithm for Linear Programs Arising in Discrete Optimal Transport

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the mathematical definitions, constructions, theorems,
and proofs in Filippo Zanetti and Jacek Gondzio, *An Interior-Point-Inspired algorithm for Linear
Programs arising in Discrete Optimal Transport*, `arXiv:2206.11009v2`
([`DOI: 10.1287/ijoc.2022.0184`](https://doi.org/10.1287/ijoc.2022.0184)).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified while formalizing
`main.tex` (`arXiv:2206.11009v2`), together with compiling
counterexamples in `Papers.arxiv_2206_11009` and the repaired Lean formulations.

### 1. Theorem 2 (Section 4.1, lines 413–461)

- **Printed statement**: Consider an arbitrary real matrix $\mathcal{M} \in \mathbb{R}^{m \times n}$
  and the bipartite graph for which $\mathcal{M}$ is the biadjacency matrix; if every cycle of
  length at least $8$ in the bipartite graph has a chord, then $\mathcal{M}\mathcal{M}^T$ has a
  chordal sparsity pattern (asserting in the proof at line 425 that $\mathcal{M}\mathcal{M}^T$
  has the same off-diagonal sparsity pattern as the secondary graph $\mathcal{SG}$).
- **Note**: For general signed matrices $\mathcal{M} \in \mathbb{R}^{m \times n}$, two
  distinct rows sharing two nonzero columns can still have zero inner product by orthogonal sign
  cancellation. Deleting edges present in $\mathcal{SG}$ from the sparsity graph of
  $\mathcal{M}\mathcal{M}^T$ can turn a clique of $\mathcal{SG}$ into a chordless $4$-cycle.
- **Counterexample (`ChordalMatrix.lean`)**:
  `Papers.arxiv_2206_11009.signedCounterexample_eight_cycle_chord_not_hasChordalSparsity` uses the
  $4 \times 2$ signed matrix `signedCounterexampleMatrix` with rows
  $(1, 1), (1, 2), (1, -1), (2, -1)$. Its primary bipartite graph is $K_{4,2}$, whose simple cycles
  all have length at most $4$ (so the eight-cycle chord hypothesis holds vacuously), yet
  $(\mathcal{M}\mathcal{M}^T)_{0,2} = 0$ and $(\mathcal{M}\mathcal{M}^T)_{1,3} = 0$, making the
  sparsity graph of $\mathcal{M}\mathcal{M}^T$ isomorphic to the chordless $4$-cycle $C_4$.
- **Amended formalization (`ChordalMatrix.lean`)**: The graph-level conclusion that
  $\mathcal{SG}(\mathcal{M})$ is chordal holds unconditionally
  (`isChordal_secondaryGraph_of_eight_cycle_chord`,
  `isChordal_secondaryGraph_of_exists_isChord`). At the matrix level, `HasChordalSparsity` holds for
  both $\mathcal{M}\mathcal{M}^T$ and $\mathcal{M}^T\mathcal{M}$ whenever $\mathcal{M}$ is
  entrywise nonnegative (`hasChordalSparsity_mul_transpose_of_nonneg`,
  `hasChordalSparsity_transpose_mul_of_nonneg`, covering all optimal-transport scaling matrices $V$
  and $\hat{\mathcal{V}}$ in the paper) or whenever the primary bipartite graph is acyclic
  (`hasChordalSparsity_mul_transpose_of_isAcyclic`,
  `hasChordalSparsity_transpose_mul_of_isAcyclic`).

### 2. Section 3.4 Flat $1$-Indexed Pricing Formula (lines 297–302)

- **Printed statement**: In the flat $1$-indexed column-major notation, the reduced cost is written
  $(\mathbf{c} - A^T \mathbf{y})_j = \mathbf{c}_j - \mathbf{y}_{k_{1j}} - \mathbf{y}_{k_{2j}}$
  with $k_{1j} \in \{1, \dots, m\}$ (and line 301 writes `(j mod k) = 0` in the second branch of
  $k_{1j}$) and $k_{2j} = \lceil j / m \rceil \in \{1, \dots, n\}$.
- **Note**: In Equation (4), the stacked dual vector $\mathbf{y} \in \mathbb{R}^{m + n}$
  places the $m$ source multipliers first and the $n$ sink multipliers in positions
  $m + 1, \dots, m + n$. Thus column $\mathbf{a}_j$ of
  $A = [\mathbf{e}_n^T \otimes I_m;\; I_n \otimes \mathbf{e}_m^T]$ pairs with
  $\mathbf{y}_{k_{1j}} + \mathbf{y}_{m + k_{2j}}$, not $\mathbf{y}_{k_{1j}} + \mathbf{y}_{k_{2j}}$
  (and the zero-remainder branch in $k_{1j}$ uses $j \bmod m = 0$).
- **Counterexample (`SparseIPM.lean`)**:
  `Papers.arxiv_2206_11009.otFlatPricing_unshifted_counterexample` constructs an $m = n = 2$
  central-path instance ($\mu = 1/2$) with positive marginals $\mathbf{a} = \mathbf{b} = (1, 1)$,
  cost $\mathcal{C}_{ij} = 2$, coupling $\mathcal{P}_{ij} = 1/2$, and dual vector
  $\mathbf{y} = (0, 0, 1, 1)$. For edge $j = 1$ ($k_{1,1} = 1$, $k_{2,1} = 1$), the true reduced
  cost is $(\mathbf{c} - A^T \mathbf{y})_1 = 2 - 0 - 1 = 1$, whereas the unshifted formula
  $\mathbf{c}_1 - \mathbf{y}_{k_{1,1}} - \mathbf{y}_{k_{2,1}}$ evaluates to $2 - 0 - 0 = 2$.
- **Amended formalization (`SparseIPM.lean`)**: `pricingSource1Idx` uses `j % m = 0`, and
  `otFlatReducedCost_eq` proves the exact identity using the shifted sink index $m + k_{2j}$.

### 3. Section 4 First Schur-Complement Elimination Formula (line 368)

- **Printed statement**: For the block linear system
  $\begin{bmatrix} M & V \\ V^T & N \end{bmatrix} \begin{bmatrix} \alpha_1 \\ \alpha_2 \end{bmatrix} = \begin{bmatrix} \beta_1 \\ \beta_2 \end{bmatrix}$
  with $S_N = M - V N^{-1} V^T$, the first elimination display prints
  $\alpha_1 = S_N^{-1}(\beta_1 - V M^T \beta_2)$, $\alpha_2 = N^{-1}(\beta_2 - V^T \alpha_1)$.
- **Note**: Substituting $\alpha_2 = N^{-1}(\beta_2 - V^T \alpha_1)$ into
  $M \alpha_1 + V \alpha_2 = \beta_1$ yields $S_N \alpha_1 = \beta_1 - V N^{-1} \beta_2$, so the
  factor $M^T$ is a misprint for $N^{-1}$. When $m \neq n$, the product $V M^T \beta_2$ for
  $V \in \mathbb{R}^{m \times n}$, $M \in \mathbb{R}^{m \times m}$, and $\beta_2 \in \mathbb{R}^n$
  is also dimensionally non-conformable.
- **Counterexample (`SchurComplement.lean`)**:
  `Papers.arxiv_2206_11009.otSchurN_printed_formula_counterexample` exhibits on $m = n = 2$ with
  strictly positive $V = \begin{bmatrix} 2 & 1 \\ 1 & 2 \end{bmatrix}$ that: (1) for the exact
  normal-equations solution $\alpha_1 = (1, -1)^T$, $\alpha_2 = (0, 0)^T$
  ($\beta_1 = (3, -3)^T$, $\beta_2 = (1, -1)^T$), $S_N \alpha_1 = \beta_1 - V N^{-1} \beta_2 = (8/3, -8/3)^T$
  while $\beta_1 - V M^T \beta_2 = (0, 0)^T$; and (2) for the invertible positive definite shifted
  block system with $M' = M + I$, $N$, $\beta_1' = (4, -4)^T$, and $\beta_2' = (1, -1)^T$, the
  printed formula produces $\alpha_{1,\mathrm{bad}} = (0, 0)^T$,
  $\alpha_{2,\mathrm{bad}} = (1/3, -1/3)^T$, which fails to solve the block linear system.
- **Amended formalization (`SchurComplement.lean`)**: `fromBlocks_mulVec_eq_iff_otSchurN`,
  `fromBlocks_mulVec_eq_iff_otSchurN_inv`, and `otNormalBlockMatrix_mulVec_eq_iff_otNormalSchurN`
  prove the exact block elimination equivalences with $\beta_1 - V N^{-1} \beta_2$.

## Source & Attribution

- **Title**: *An Interior-Point-Inspired algorithm for Linear Programs arising in Discrete Optimal Transport*
- **Author(s)**: Filippo Zanetti, Jacek Gondzio
- **Copyright**: Copyright © 2022 Filippo Zanetti, Jacek Gondzio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.11009 (`arXiv:2206.11009v2`); DOI: https://doi.org/10.1287/ijoc.2022.0184; Published (math.OC, DOI 10.1287/ijoc.2022.0184)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes all mathematical formulations, algebraic/graph-theoretic
  claims, theorems, corollaries, scaling identities, and stopping/switching criteria in Sections
  1–5 of `main.tex` (`arXiv:2206.11009v2`). Three minor statement
  discrepancies in the compiled source are documented with compiling counterexamples and repaired
  theorems in `## Formalization Notes`.
- **Empirical benchmark data**: Sections 5.2–5.4 runtime/memory comparison tables and plots across
  MATLAB, IBM CPLEX, and LEMON on the DOTmark image suite are empirical experimental benchmarks
  rather than mathematical theorems and are outside the scope of deductive proof; the mathematical
  problem dimensions, grid cost metrics (`1`-, `2`-, and `∞`-distances), linear diameter bounds,
  resolution-doubling scaling (`16×` variables, `4×` constraints and nonzero support bound, `2/res²`
  density decay), and relative Wasserstein error (`RWE`) from Section 5 are formalized in Lean.

## Module Map

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2206_11009.lean`](Papers/arxiv_2206_11009/) | All | Root re-export of all six modules |
| [`KantorovichLP.lean`](Papers/arxiv_2206_11009/KantorovichLP.lean) | §§1.1, 2, 2.1, 2.2, 5.1, 5.3 | Coupling polytope `couplingRegion`, $W_q$, Kronecker constraint matrix `otConstraintMatrix`, incidence matrix, matrix-free products, rank deficiency by `1`, DOTmark grid costs, `relWassersteinError` |
| [`ChordalMatrix.lean`](Papers/arxiv_2206_11009/ChordalMatrix.lean) | §§2.2, 4.1 (Thms. 1–2) | Sparsity graphs, Rose's chordal Cholesky zero-fill-in theorem, primary/secondary bipartite graphs, forest sparsity bound, 8-cycle chord theorem (graph level, nonnegative, acyclic), `Fin 4 × Fin 2` signed cancellation counterexample |
| [`BipartiteTransport.lean`](Papers/arxiv_2206_11009/BipartiteTransport.lean) | §§2.2, 4.1 (Cor. 1), 5.1, 5.4 | Extreme-point acyclicity characterization, cycle-cancelling purification to sparse optimal vertices (`nnz ≤ m + n - 1`), `optimalPatternMatrix` chordal Gram sparsity, pixel-grid scaling, `Fin 4 × Fin 4` optimal-face sharpness |
| [`SparseIPM.lean`](Papers/arxiv_2206_11009/SparseIPM.lean) | §3 (§§3.1–3.5) | Barrier Lagrangian & central path equivalence, full Newton system & normal equations reduction, outer-product truncation, active-support reduction & monotonicity, `√μ` warm-start complementarity invariance, stopping optimality reconstruction, column-major pricing (with `+ m` offset repair & counterexample), normal equations `2 × 2` block form |
| [`SchurComplement.lean`](Papers/arxiv_2206_11009/SchurComplement.lean) | §4 | Schur complements `otSchurN`/`otSchurM`/`otNormalSchurN`/`otNormalSchurM`, block elimination (with `Fin 2 × Fin 2` counterexample to the printed `V Mᵀ β₂` term), row-sum identity, weak diagonal dominance, PSD quadratic form, and exact rank deficiency by `1` under connected support |
| [`CholeskySwitching.lean`](Papers/arxiv_2206_11009/CholeskySwitching.lean) | §§4.1–4.3 | Schur vs Gram sparsity-graph identity, diagonal shift regularization `shiftedSchurM`/`shiftedSchurN`, strict diagonal dominance margin `δ`, positive definiteness & zero-fill-in Cholesky on optimal couplings, 5-step relative support-drop switching criterion, and `Fin 3 × Fin 3` spanning-tree optimal witness |

## Verification

All modules compile cleanly under Lean `v4.36.0` and pass scoped `lake build`,
`lake exe runLinter --no-build`, `lake exe module-system`, `lake exe axioms --module`, and all
static/statement hygiene checks. See `## Formalization Notes` for compiled-source discrepancies
and their formalized repairs.
