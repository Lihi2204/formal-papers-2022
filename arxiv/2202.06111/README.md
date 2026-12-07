# An Efficient Implementation of Graph-Based Invariant Set Algorithm for Constrained Nonlinear Dynamical Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Benjamin Decardi-Nelson and Jinfeng Liu, *An efficient implementation of
graph-based invariant set algorithm for constrained nonlinear dynamical systems*
(`arXiv:2202.06111v1`), verified in Lean with standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and zero `sorry`s.

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of
Benjamin Decardi-Nelson and Jinfeng Liu, *An efficient implementation of graph-based invariant set
algorithm for constrained nonlinear dynamical systems* (`arXiv:2202.06111v1`, CC BY 4.0), together
with their compiling Lean 4 counterexamples and amended statements.

---

### 1. Codomain of the System Map $f$ in Section 2

- **Source location**: `arXiv:2202.06111v1`, Section 2, line 100 (immediately following Equation (1)).
- **Note**: Section 2 states that *"the sets $X$ and $U$ are compact, and the function
  $f : X \times U \to X$ is a sufficiently smooth vector field in $X$"*. Specifying $X$ rather than
  ambient $\mathbb{R}^n$ as the codomain of $f$ implies that $f(x, u) \in X$ for every $(x, u) \in
  X \times U$. Whenever $U \neq \emptyset$, any constant control sequence $u_k = u_0 \in U$ keeps
  every initial state $x_0 \in X$ inside $X$ for all future steps, forcing the largest control
  invariant set to collapse to $R_X = X$ identically and preventing any trajectory from exiting $X$.
  In contrast, Section 2.3 (line 206, zero-out-degree exit) and Section 4.1 (Equations (3a)–(3b),
  the discretized CSTR model on $X = [0, 1] \times [345, 355]$ and $U = [285, 315]$) require $f$
  to map into $\mathbb{R}^n$ so that states near the boundary of $X$ can leave $X$ under admissible
  controls and $R_X \subsetneq X$.
- **Lean witness**: `Papers.arxiv_2202_06111.largestControlInvariantSet_eq_self_of_mapsTo` in
  `Papers/arxiv_2202_06111/Defs.lean` proves that `∀ x ∈ X, ∀ u ∈ U, f x u ∈ X` with `U` nonempty
  implies `largestControlInvariantSet f X U = X`. On the paper's CSTR model,
  `Papers.arxiv_2202_06111.cstrExitState_mem_diff_largestControlInvariantSet` in
  `Papers/arxiv_2202_06111/CSTRModel.lean` proves that $(0, 345) \in X$ exits $X$ in one step for
  every $u \in U$ and therefore lies in $X \setminus R_X$.
- **Formalization repair**: The system transition map is modeled with ambient codomain
  `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)` (with
  continuity/smoothness assumed on $X \times U$), matching Section 2.3 and Section 4.1.

---

### 2. Single-Largest-SCC Definition of Non-Leaving Cells $I^+(G)$

- **Source location**: `arXiv:2202.06111v1`, Section 2.3, Definition 6 and Proposition 1(i)–(iii)
  (lines 214–230).
- **Note**: Definition 6 defines the set $I^+(G)$ of vertices of the symbolic image
  $G = (V, E)$ admitting infinite admissible paths as the union of the vertices of *the largest
  strongly connected component subgraph* $G_s = (V_s, E_s)$ of $G$ and all vertices in $V \setminus
  V_s$ having a directed path to $G_s$. Proposition 1 then asserts that (i) every vertex of $G_s$
  has an infinite admissible path, (ii) every vertex with a path to $G_s$ has an infinite
  admissible path, and (iii) $R_X \subseteq I^+(G)$. This single-largest-SCC formula is false in
  two distinct regimes:
  1. *Acyclic symbolic images (Proposition 1(i))*: When $G$ has no directed cycles (for example,
     under $f(x, u) = x + 2$ on $X = [0, 1]$ with single-cell covering $\{[0, 1]\}$), every strongly
     connected component of $G$ is a loop-free singleton of cardinality $1$. The unique (hence
     largest) SCC $G_s$ has no self-loop and no outgoing path to any cycle, so **no** vertex of
     $G_s$ admits an infinite admissible path.
  2. *Multiple nontrivial SCCs of unequal cardinalities (Definition 6 and Proposition 1(iii))*:
     When $G$ has two or more disjoint nontrivial SCCs of different cardinalities, a unique largest
     SCC $G_s$ excludes all smaller nontrivial SCCs. Any vertex in or reaching a smaller nontrivial
     SCC still admits an infinite admissible path (contrary to Definition 6) and can cover points
     of $R_X$ outside $I^+(G)$ (contrary to Proposition 1(iii)).
- **Lean witnesses**: Both regimes are formalized in `Papers/arxiv_2202_06111/SymbolicImage.lean`:
  - `Papers.arxiv_2202_06111.counterexample_literal_largestSCC_no_infinite_path` constructs an explicit
    smooth 1D system on $X = [0, 1]$ whose unique SCC $K_s$ has no infinite admissible path.
  - `Papers.arxiv_2202_06111.counterexample_literal_nonLeaving_smooth` constructs an explicit $C^\infty$
    degree-4 polynomial system `quarticTwoSCCMap` on $X = [0, 4]$ and $U = [0, 1]$ with 4 unit
    cells $\{[0, 1], [1, 2], [2, 3], [3, 4]\}$ where $K_s = \{[0, 1], [1, 2]\}$ is the unique
    maximum-size SCC (cardinality $2$), while $\{[3, 4]\}$ is a disjoint fixed-point SCC
    (cardinality $1$) containing the fixed point $7/2 \in R_X$ and admitting an infinite admissible
    path yet lying outside the single-SCC set `nonLeavingCellsOfSCC`.
- **Formalization repair**: Define `Papers.arxiv_2202_06111.nonLeavingCells f U C` as the set of cells in
  `C` that admit a directed path in `symbolicImage f U C` to at least one *nontrivial* SCC
  (`Papers.arxiv_2202_06111.IsNontrivialSCC`, i.e., an SCC containing at least one directed arc). Under
  this definition:
  - `mem_nonLeavingCells_iff_exists_isNontrivial` proves exact equivalence between membership in
    `nonLeavingCells f U C` and admitting an infinite admissible path (`IsAdmissiblePath`).
  - `subset_coveringUnion_nonLeavingCells`, `coveringUnion_nonLeavingCells_mem_nhdsSet_within`,
    and `coveringUnion_nonLeavingCells_mem_nhdsSet_of_subset_interior` prove $R_X \subseteq
    \bigcup_{B \in I^+(G)} B$ and the closed-neighborhood property unconditionally.
  - `nonLeavingCells_eq_nonLeavingCellsOfSCC_of_unique` proves that `nonLeavingCells f U C`
    agrees identically with `nonLeavingCellsOfSCC f U C K_s` whenever `G` has a unique nontrivial
    SCC `K_s`.

---

### 3. Terminology in Proposition 1(iii): Forward Invariance vs. Control Invariance

- **Source location**: `arXiv:2202.06111v1`, Section 2.3, Proposition 1(iii) (line 225).
- **Note**: Line 225 refers to $R_X$ as *"the largest forward invariant set $R_X$ of System
  (1) in $X$"*, whereas throughout the rest of the paper (Abstract, Section 1, Section 2, Section 3,
  and Section 4) $R_X$ is the largest *control invariant set* of the controlled system $x^+ =
  f(x, u)$, $u \in U$. A set $\Omega \subseteq X$ is forward invariant only if $f(x, u) \in \Omega$
  for *all* $u \in U$, whereas control invariance requires only that for each $x \in \Omega$ there
  exists *some* $u \in U$ with $f(x, u) \in \Omega$.
- **Formalization repair**: Proposition 1(iii) is stated and proved for
  `Papers.arxiv_2202_06111.largestControlInvariantSet f X U` in `Papers/arxiv_2202_06111/SymbolicImage.lean`.

---

### 4. Convergence Claim for Boundary-Only Adaptive Subdivision ($N = 0$)

- **Source location**: `arXiv:2202.06111v1`, Section 3.3 (lines 428–433) and Section 5 (line 508).
- **Note**: Section 3.3 asserts that subdividing only a subset of cells *"does not affect the
  convergence of the algorithm other than the speed of convergence"*, arguing that if only boundary
  cells are selected and subdivided ($N = 0$, as used in Section 4.2, Figure 6), outer non-invariant
  cells are progressively refined and removed until any interior boundary of $R_X$ is exposed.
  However, if $R_X$ contains an outer invariant region (such as an invariant annulus surrounding an
  interior hole, illustrated in the middle panel of Figure 2 of the preprint) that covers all
  vertices of the $\delta$-enlargement of an interior cell $B_{\mathrm{int}}$, then:
  1. None of the outer cells covering the invariant annulus are ever pruned by the non-leaving cell
     filter.
  2. Every vertex of the $\delta$-enlargement of $B_{\mathrm{int}}$ intersects a retained neighboring
     cell, so $B_{\mathrm{int}}$ is never selected by `boundaryCells`.
  3. When $N = 0$ (and more generally for any fixed $N \ge 0$ when $B_{\mathrm{int}}$ lies strictly
     beyond the $N$-nearest neighbors of every boundary cell) and $B_{\mathrm{int}}$ retains a
     self-loop (for instance, from an interior equilibrium), $B_{\mathrm{int}}$ is never subdivided
     and never removed. Consequently, $\mathrm{diam}(\mathcal{C}_k) \ge \mathrm{diam}(B_{\mathrm{int}})
     > 0$ for all $k \ge 0$ and $\bigcap_{k=0}^\infty R_k$ strictly contains $R_X$.
- **Lean witness**: `Papers.arxiv_2202_06111.counterexample_adaptive_zero_neighbors_nonconvergent` in
  `Papers/arxiv_2202_06111/AdaptiveCounterexample.lean` constructs an explicit 2D $C^\infty$ system
  `holeCounterMap` on the $3 \times 3$ unit-square partition of $X = [0, 3]^2$ with $U = [0, 1]^2$,
  enlargement factor $\delta = 1/2$, and $N = 0$. The outer annulus
  $\{x \in X \mid \max(|x_0 - 3/2|, |x_1 - 3/2|) \ge 3/5\}$ is positively invariant (hence contained
  in $R_X$) and covers all four enlarged vertices of the central cell $B_{1,1} = [1, 2]^2$ at every
  iteration, while $(3/2, 3/2)$ is a fixed point keeping $B_{1,1}$ non-leaving and $(5/4, 3/2) \in
  B_{1,1}$ exits $X$ in one step. Thus $B_{1,1} \in \mathcal{C}_k$ and $\mathrm{diam}(\mathcal{C}_k)
  \ge \sqrt{2}$ for all $k \in \mathbb{N}$, with $(5/4, 3/2) \in (\bigcap_{k \in \mathbb{N}} R_k)
  \setminus R_X$.
- **Formalization repair**: Exact set-theoretic convergence $\bigcap_{k=0}^\infty R_k = R_X$ and
  open-neighborhood convergence are proved for the standard (uniform cyclic) GIS algorithm
  `gisSubdivideIter` in `iInter_coveringUnion_gisSubdivideIter_eq` and
  `exists_coveringUnion_gisSubdivideIter_subset_of_isOpen`
  (`Papers/arxiv_2202_06111/AdaptiveSubdivision.lean`), while outer-approximation preservation
  $R_X \subseteq R_k$ is proved for `adaptiveGisIter` for all $\delta > 0$, $N \in \mathbb{N}$, and
  $k \in \mathbb{N}$ (`subset_coveringUnion_nonLeavingCells_adaptive` and
  `largestControlInvariantSet_cstr_subset_adaptiveGisIter`).

## Source & Attribution

- **Title**: *An efficient implementation of graph-based invariant set algorithm for constrained
  nonlinear dynamical systems*
- **Authors**: Benjamin Decardi-Nelson and Jinfeng Liu (Department of Chemical & Materials
  Engineering, University of Alberta)
- **Copyright**: Copyright © 2022 the authors (retained under the Creative Commons Attribution 4.0
  International license)
- **Source Preprint**: [https://arxiv.org/abs/2202.06111](https://arxiv.org/abs/2202.06111)
  (`arXiv:2202.06111v1`, submitted 2022-02-12)
- **Source Paper License**: Creative Commons Attribution 4.0 International
  ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); legal code at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of the CC BY 4.0 license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)),
  the source work is provided on an "as-is" and "as-available" basis without warranties or
  representations of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation
  (`Papers/arxiv_2202_06111.lean`, `Papers/arxiv_2202_06111/*.lean`, and `README.md`)
  are an AI-generated formalization adapted from `arXiv:2202.06111v1`, translating and formalizing
  the mathematical definitions, algorithms, models, and proofs into Lean 4. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

- **Axioms & Verification**: All declarations under `Papers.arxiv_2202_06111` are proved in Lean
  with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
  custom axioms.
- **Formalized Content**:
  - Controlled discrete-time dynamical systems on `EuclideanSpace ℝ (Fin n)`, largest control
    invariant set $R_X$, `IsGreatest` maximality, infinite viable trajectory characterization, closed
    box cells (`BoxIntegral.Box`), compactness, convexity, exact Euclidean diameter, finite
    coverings, and cyclic coordinate bisection ($d_k < d_{k-1}$ and $d_k \to 0$).
  - Set-valued difference inclusion $F(x) = f(x, U)$, symbolic image digraph $G = (V, E)$,
    infinite and finite maximal admissible paths, out-degree characterization, $\varepsilon$-orbit
    correspondence ($|f(x_k, u_k) - x_{k+1}| \le \mathrm{diam}(z_{k+1}) < \varepsilon$), zero
    out-degree exit, nontrivial strongly connected component characterization of non-leaving cells
    $I^+(G)$, closed-neighborhood outer approximation $R_X \subseteq I^+(G)$, and explicit $C^\infty$
    counterexamples to single-largest-SCC and loop-free readings.
  - Adaptive boundary selection ($\delta$-enlargement `enlargeBox` and vertex test `boundaryCells`),
    topological interiority on convex coverings, $N$-nearest neighbor boundary neighborhood
    (`IsNNearestNeighbors` and canonical `nNearestNeighbors`), exact verification on the 24-cell
    $5 \times 5 \setminus \{B_{25}\}$ grid ($N = 3$ and $N = 7$ around $B_1$) and the missing-$B_4$
    edge case, adaptive subdivision cell-growth bound ($|C'| \le |C| + |C \cap \mathrm{targets}|$)
    and outer-approximation invariance, parallel batch worker subdigraph decomposition
    (`⨆ i, workerSubgraph ... = symbolicImage ...` and arc-count summation), exact convergence
    $\bigcap_{k \in \mathbb{N}} R_k = R_X$ and open-neighborhood convergence of the standard GIS
    algorithm, and an explicit 2D $C^\infty$ counterexample showing non-convergence of adaptive
    subdivision when $N = 0$.
  - Section 4 exothermic CSTR two-state ODE, forward Euler discretization ($h = 0.1$), state and
    input box constraints $X = [0, 1] \times [345, 355]$ and $U = [285, 315]$, $C^\infty$
    regularity on $X \times U$, nontrivial steady-state control invariance, one-step exit from
    $(0, 345)$, and instantiation of standard and adaptive GIS convergence on the CSTR model.
- **Scope Boundaries**:
  - Asymptotic complexity results in Section 2.4 (`O(n_c)`, `O(n_c log n_c + |E|)`,
    `O(|V| + |E|)`) are formalized as Big-$O$ bounds on explicit operation-count functions
    (`subdivideWork`, `graphConstructionCost`, `graphAnalysisCost`) parameterized by R*-tree query
    complexity.
  - Empirical CPU/GPU wall-clock timings and 20-iteration numerical trajectory plots in Section 4
    (Figures 7–11) are experimental simulation benchmarks in the preprint rather than mathematical
    theorems; the underlying CSTR dynamical system, invariant set properties, and GIS convergence
    theorems are formally proved in Lean.
  - Four mathematical discrepancies in `arXiv:2202.06111v1` are documented with compiling Lean
    counterexamples and repairs in `## Formalization Notes`.

## Module Map

| Source Section (`arXiv:2202.06111v1`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Umbrella export | [Papers/arxiv_2202_06111.lean](Papers/arxiv_2202_06111/) | Re-exports all paper submodules |
| Sections 1 & 2.1 (Controlled systems, $R_X$, box coverings, cyclic bisection, Fig. 1) | [Defs.lean](Papers/arxiv_2202_06111/Defs.lean) | `largestControlInvariantSet`, `isGreatest_largestControlInvariantSet`, `mem_largestControlInvariantSet_iff_exists_trajectory`, `closedBoxSet`, `diam_closedBoxSet_eq`, `coveringUnion`, `coveringDiam`, `cyclicSubdivide`, `tendsto_coveringDiam_cyclicSubdivide` |
| Sections 2.2–2.4 (Symbolic image, admissible paths, $\varepsilon$-orbits, non-leaving cells, Prop. 1, Table 1) | [SymbolicImage.lean](Papers/arxiv_2202_06111/SymbolicImage.lean) | `stepImage`, `cellImage`, `symbolicImage`, `IsAdmissiblePath`, `IsFiniteAdmissiblePath`, `IsEpsOrbit`, `exists_epsOrbit_of_isAdmissiblePath`, `nonLeavingCells`, `subset_coveringUnion_nonLeavingCells`, `coveringUnion_nonLeavingCells_mem_nhdsSet_of_subset_interior`, `counterexample_literal_nonLeaving_smooth`, `graphConstructionCost_isBigO`, `graphAnalysisCost_isBigO` |
| Sections 3.1–3.3 (Boundary selection, Alg. 1, Remark 1, $N$-NN, Figs. 2–5, GPU worker subgraphs, GIS convergence) | [AdaptiveSubdivision.lean](Papers/arxiv_2202_06111/AdaptiveSubdivision.lean) | `enlargeBox`, `boxVertex`, `boundaryCells`, `boundaryCells_grid24_witnesses`, `boundaryCells_grid24_missing4_edge_case`, `IsNNearestNeighbors`, `nNearestNeighbors`, `nNearestNeighbors_grid24_three`, `nNearestNeighbors_grid24_seven`, `adaptiveSubdivide`, `workerSubgraph`, `iSup_workerSubgraph_eq`, `gisSubdivideIter`, `iInter_coveringUnion_gisSubdivideIter_eq`, `exists_coveringUnion_gisSubdivideIter_subset_of_isOpen`, `adaptiveGisIter` |
| Sections 3.3 & 4.2 ($N = 0$ adaptive subdivision non-convergence witness, Fig. 6) | [AdaptiveCounterexample.lean](Papers/arxiv_2202_06111/AdaptiveCounterexample.lean) | `holeGridBox`, `holeCounterRadial`, `holeCounterMap`, `counterexample_adaptive_zero_neighbors_nonconvergent` |
| Sections 4.1–4.3 (Exothermic CSTR model, Eq. 3a–3b, Table 2, CSTR GIS convergence) | [CSTRModel.lean](Papers/arxiv_2202_06111/CSTRModel.lean) | `cstrContRhs`, `cstrEulerStep`, `cstrStateSet`, `cstrInputSet`, `contDiffOn_cstrEulerStep`, `cstrSteadyState_mem_largestControlInvariantSet`, `cstrExitState_mem_diff_largestControlInvariantSet`, `iInter_coveringUnion_gisSubdivideIter_cstr_eq` |
| Formalization notes & repairs | `## Formalization Notes` | 4 documented discrepancies with compiling Lean witnesses |
