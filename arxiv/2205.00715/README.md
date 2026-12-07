# Adjacency Spectra of Semigraphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Pralhad M. Shinde, *Adjacency Spectra of Semigraphs* (`arXiv:2205.00715v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Pralhad M. Shinde, *Adjacency Spectra of Semigraphs* (`arXiv:2205.00715v1`), together with their machine-checked counterexamples and adjusted formulations in Lean 4.

### 1. Connectedness Definition (Definition 1.3, p. 3, line 132)

- **Source statement**: Definition 1.3 defines a semigraph $G = (V, E)$ to be connected if "for any two vertices $u, v \in E$, there exist a sequence of edges $e_{i_1}, \dots, e_{i_p}$..."
- **Formalization note**: Writing $u, v \in E$ is a typographical slip for $u, v \in V$ (or vertices belonging to edges of $G$ when $|V| \ge 2$). We formalize `Semigraph.Connected` (`Papers/arxiv_2205_00715/Semigraph.lean`) for all pairs of vertices $u, v \in V$ on a nonempty vertex type $V$, which excludes isolated vertices and agrees with connectedness of the graph skeleton `G.skeleton.Connected` whenever `[Nontrivial V]`.

### 2. Pure-Middle Vertex Characterization (Section 2.1, Property 4, p. 8, line 450)

- **Source statement**: "$v_i$ is pure middle vertex iff whenever $a_{ij} = 1$, $\exists k$ such that $a_{kj} = 2$ and $a_{ki} = 1$."
- **Note**:
  1. **Forward direction**: When $v_i$ is a pure middle vertex with consecutive neighbor $v_j$ ($a_{ij} = 1$) and the vertex $v_k$ at distance $2$ from $v_j$ on the same edge is a middle-end vertex, the entry between $v_k$ and $v_i$ is $a_{ki} = 1/2$ rather than $1$. Moreover, if $v_i$ has a consecutive middle-end neighbor $v_j$ on one side, then $a_{ij} = 1/2$ rather than $1$, so that neighbor must also be checked.
     - *Counterexample*: `propFourForwardCounterexample` and `propFourForwardCounterexample_spec` (`Papers/arxiv_2205_00715/SemigraphExamples.lean`) construct the connected 5-vertex semigraph with edges $(0,1,2)$ and $(3,0,4)$, where vertex $1$ is a pure middle vertex with $a_{12} = 1$, the unique vertex $k$ satisfying $a_{k2} = 2$ is $k = 0$, and $a_{01} = 1/2 \ne 1$.
  2. **Backward direction**: Even when $v_i$ is a pure end vertex, the printed condition can hold if $v_i$ belongs to two length-2 edges whose opposite endpoints are joined at distance $2$ inside a third edge (forming a Berge triangle).
     - *Counterexample*: `nonUniqueSemigraph₁` and `nonUniqueSemigraph_counterexample` (`Papers/arxiv_2205_00715/SemigraphExamples.lean`) construct the connected 4-vertex semigraph $G_1 = \{(0,1,2), (0,3), (3,2)\}$, where pure end vertex $3$ satisfies $a_{30} = a_{32} = 1$ and $a_{02} = 2$, yet $3$ is not a pure middle vertex.
- **Formalization**: Allowing weights in $\{1, 1/2\}$ gives the valid forward implication (`Semigraph.isPureMiddleVertex_matrix_forward` and `Semigraph.prop_four_forward_repaired` in `Papers/arxiv_2205_00715/Semigraphical.lean`). For Berge-triangle-free semigraphs (`Semigraph.IsBergeTriangleFree`), adding non-isolation ($\exists j,\, a_{vj} \ne 0$) and absence of quarter-edge entries ($\forall j,\, a_{vj} \ne 1/4$) yields a true equivalence (`Semigraph.isPureMiddleVertex_iff_adjMatrix_of_isBergeTriangleFree` in `Papers/arxiv_2205_00715/SemigraphReconstruction.lean`).

### 3. Middle-End Vertex Characterization (Section 2.1, Property 5, p. 8, lines 451–456)

- **Source statement**: "$v_i$ is a middle end vertex iff it satisfies **exactly one** of: (a) $a_{ij} = 1/4$ for some $j$; (b) $a_{ij} = 1/2$ and $a_{ik} = 2$ with $a_{jk} = 1$ for some $j$; (c) $a_{ij} = 1/2$ and $\nexists k$ such that $a_{ki} = 2$ and $a_{kj} = 1$."
- **Note**:
  1. **Backward direction of (c)**: Every pure end vertex $v_i$ of a length-2 half edge $(v_i, v_j)$ incident to a middle-end vertex $v_j$ has $a_{ij} = 1/2$ and no $k$ with $a_{ki} = 2$.
     - *Counterexample*: `propFiveCounterexample` and `propFiveCounterexample_spec` (`Papers/arxiv_2205_00715/SemigraphExamples.lean`) construct the connected 4-vertex semigraph with edges $(0,1)$ and $(2,1,3)$, where pure end vertex $0$ satisfies $a_{01} = 1/2$ and $\nexists k,\, a_{k0} = 2 \wedge a_{k1} = 1$.
  2. **Mutually exclusive / "exactly one" phrasing and $a_{jk}$ weight in (b)**: A middle-end vertex incident to both a quarter edge and a length-2 half edge satisfies both (a) and (c) simultaneously, and in (b) the entry $a_{jk}$ can equal $1/2$ when $v_k$ is also a middle-end endpoint of a length-3 edge.
- **Formalization**: Replacing "exactly one" by the disjunction of (a), (b') ($a_{ij} = 1/2 \wedge a_{ik} = 2 \wedge a_{jk} \in \{1, 1/2\}$), and (c') (a length-2 half edge $(v_i, v_j)$ where $v_i$ is middle-end and $v_j$ is pure-end) gives the exact forward characterization (`Semigraph.isMiddleEndVertex_matrix_forward` and `Semigraph.prop_five_forward` in `Papers/arxiv_2205_00715/Semigraphical.lean`). Under `Semigraph.IsBergeTriangleFree`, condition (b') suffices to imply that $v_i$ is a middle-end vertex (`Semigraph.isMiddleEndVertex_of_half_and_two` in `Papers/arxiv_2205_00715/SemigraphReconstruction.lean`).

### 4. Global Endpoint-Weight Consistency in Theorem 2.9 (pp. 8–9, lines 470–482) and Section 2.2 Uniqueness (p. 10, line 509)

- **Source statement**: Theorem 2.9 states that an $n \times n$ matrix $A$ is semigraphical iff (1) $a_{ij} \in \{0, 1/4, 1/2, 1, 2, \dots, n-1\}$, $a_{ij} = a_{ji}$, $a_{ii} = 0$, and (2) $X = \bigcup_{i=1}^m e_i$ with $|e_i| \ge 2$, $|e_i \cap e_j| \le 1$, and each submatrix $A_i$ on $e_i$ has the form of Property 1. Section 2.2 (line 509) further states that the reconstructed semigraph is unique.
- **Note**:
  1. **Global middle-end consistency in Theorem 2.9**: In the converse of Theorem 2.9, checking Property 1 locally on each submatrix $A_i$ for *independent* choices of endpoint weights $\mu_1, \mu_2 \in \{1, 1/2\}$ is insufficient: an entry $1/4$ on a length-2 edge requires both endpoints to be middle-end vertices globally across the edge cover, and an entry $1/2$ at an endpoint requires that endpoint to be a middle-end vertex globally. Additionally, off-edge entries outside $\bigcup_{i=1}^m (e_i \times e_i)$ must be $0$, and isolated vertices require allowing $X \supseteq \bigcup_{i=1}^m e_i$.
     - *Counterexample*: `thmOneCounterexampleMatrix` and `thmOneCounterexample_not_isSemigraphical` (`Papers/arxiv_2205_00715/SemigraphExamples.lean`) exhibit a $4 \times 4$ symmetric zero-diagonal matrix with entries in $\{0, 1/4, 1, 2\}$ and edge cover $\{(0,1,2), (1,3)\}$ whose submatrices match local Property 1 templates, yet which is not semigraphical because vertex $3$ has only one incident nonzero entry ($a_{13} = 1/4$).
  2. **Non-uniqueness without Berge-triangle-freeness**: Without excluding Berge triangles, two distinct (and even non-isomorphic) connected semigraphs can share the exact same adjacency matrix.
     - *Counterexamples*: `nonUniqueSemigraph_counterexample` (`Papers/arxiv_2205_00715/SemigraphExamples.lean`) exhibits two distinct connected 4-vertex semigraphs with identical adjacency matrices, and `nonIsoCospectralMatrix_counterexample` (`Papers/arxiv_2205_00715/SemigraphReconstruction.lean`) exhibits two non-isomorphic connected 7-vertex semigraphs (`nonIsoCospectralMatrix₁` and `nonIsoCospectralMatrix₂`) with identical adjacency matrices.
- **Formalization**: Requiring global middle-end consistency of the endpoint weights across the tuple cover gives the exact matrix-intrinsic equivalence `isSemigraphical_iff_semigraphicalTupleCover` (and `exists_noIsolated_adjMatrix_iff_semigraphicalTupleCover` for isolate-free semigraphs) in `Papers/arxiv_2205_00715/Semigraphical.lean`. Under `Semigraph.IsBergeTriangleFree`, explicit matrix-only extraction `algoReconstruct` recovers `G.edges` and establishes uniqueness (`algoReconstruct_adjMatrix_eq` and `eq_of_adjMatrix_eq_of_isBergeTriangleFree` in `Papers/arxiv_2205_00715/SemigraphReconstruction.lean`).

### 5. Half-Edge Coefficients in the Degree Sum and Eigenvalue Square Sum (Section 3, Lemmas 3.2 and 3.3, pp. 11–12, lines 554–613)

- **Source statements**:
  - Lemma 3.2 (line 555): $\sum_{i=1}^n d_i = \frac{1}{3}\sum_{i=1}^m r_i(r_i^2 - 1) - \frac{3}{2}m_2 - \frac{1}{2}m_3 - m_4$.
  - Lemma 3.3 (line 587): $\sum_{i=1}^n \lambda_i^2 = \frac{1}{6}\sum_{i=1}^m r_i^2(r_i^2 - 1) - \frac{15}{8}m_2 - \frac{3}{4}m_3 - \frac{1}{2}m_4$.
- **Note**: In a half edge $e = (v_{i_1}, \dots, v_{i_r})$ of length $r \ge 3$ where $v_{i_1}$ is a middle-end vertex, *both* off-diagonal entries $a_{i_1, i_2}$ and $a_{i_2, i_1}$ change from $1$ to $1/2$.
  1. In the degree sum $\sum_{v} d(v) = \sum_{u,v} a_{uv}$, each partial half edge reduces the total by $2(1 - 1/2) = 1$ (rather than $1/2$), so $m_3$ edges with one partial half edge contribute $-m_3$ and $m_4$ edges with two partial half edges contribute $-2m_4$.
  2. In $\sum_{i=1}^n \lambda_i^2 = \mathrm{tr}(A^2) = \sum_{u,v} a_{uv}^2$, each partial half edge reduces the total by $2(1^2 - (1/2)^2) = 3/2$ (rather than $3/4$), so $m_3$ edges contribute $-\frac{3}{2}m_3$ and $m_4$ edges contribute $-3m_4$.
- **Counterexample and formalization**:
  - `degree_sum_printed_formula_counterexample` (`Papers/arxiv_2205_00715/EigenvalueBounds.lean`) verifies on the connected 4-vertex semigraph $S^3_{2,1}$ ($m_1 = 1$, $m_2 = 0$, $m_3 = 1$, $m_4 = 0$) that $\sum_v d(v) = 9$, whereas the printed formula evaluates to $19/2$. The sharp identity is proved in `Semigraph.sum_degree_eq`.
  - `eigenvalues_sq_sum_printed_formula_counterexample` (`Papers/arxiv_2205_00715/EigenvalueBounds.lean`) verifies on $S^3_{2,1}$ that $\sum_{i=1}^4 \lambda_i^2 = 25/2$, whereas the printed formula evaluates to $53/4$. The sharp identity is proved in `Semigraph.sum_eigenvalues_sq_eq`.
  - Because $-\frac{3}{2}m_3 - 3m_4 \le -\frac{3}{4}m_3 - \frac{1}{2}m_4$ for all $m_3, m_4 \ge 0$, both the sharp upper bound (`Semigraph.largestEigenvalue_le_sqrt_sharp`) and the printed upper bound in Theorem 3.4 (`Semigraph.largestEigenvalue_le_sqrt`) hold unconditionally.

### 6. Typographical Omission and Root-Coalescence Multiplicities in Star Semigraph Spectra (Section 4, pp. 13–14, lines 791–792 and 880)

- **Source statements**:
  - Section 4.1 (lines 791–792) displays the spectrum of $S^3_{2,n}$ with eigenvalue $0$ of multiplicity $n - 1$ and states that $\lambda_1, \lambda_2, \lambda_3$ are roots of "$\lambda^3 - 2\lambda^2 - \frac{n+8}{4} + \frac{n}{2}$".
  - Section 4.2 (line 880) displays the spectrum of $S^3_n$ with $-2$ of multiplicity $n$, $2$ of multiplicity $n - 1$, and $1 \pm \sqrt{2n+1}$ of multiplicity $1$.
- **Discrepancy & formalization notes**:
  1. Line 792 omits the factor $\lambda$ after $\frac{n+8}{4}$; Lemma 4.2 (line 711) gives the correct cubic polynomial $\lambda^3 - 2\lambda^2 - \frac{n+8}{4}\lambda + \frac{n}{2}$.
  2. Both multiplicity tables assume $n \ge 1$ (since $n - 1$ appears as a multiplicity; at $n = 0$, $P_0(\lambda) = \lambda^3 - 6\lambda - 4$ has no root at $0$).
  3. At $n = 12$ in $S^3_{2,n}$, the cubic factor $\lambda^3 - 2\lambda^2 - 5\lambda + 6 = (\lambda + 2)(\lambda - 1)(\lambda - 3)$ shares the root $\lambda = -2$, so the algebraic multiplicity of $-2$ is $2$ rather than $1$ (`eigenvalueMultiplicity_starSemigraphTypeI_twelve_neg_two` in `Papers/arxiv_2205_00715/StarSemigraphs.lean`).
  4. At $n = 4$ in $S^3_n$, $1 - \sqrt{2n+1} = -2$, so the algebraic multiplicity of $-2$ is $5$ rather than $4$ (`eigenvalueMultiplicity_starSemigraphTypeII_four_neg_two` in `Papers/arxiv_2205_00715/StarSemigraphs.lean`).

## Source & Attribution

- **Title**: *Adjacency Spectra of Semigraphs*
- **Author(s)**: Pralhad M. Shinde
- **Copyright**: Copyright © 2022 Pralhad M. Shinde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.00715 (`arXiv:2205.00715v1`); arXiv math.SP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, examples, lemmas, propositions, and theorems from `arXiv:2205.00715v1`, proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

1. **Preliminaries (`SemigraphEdge.lean`, `Semigraph.lean`)**: Unoriented semigraph edges modulo list reversal (`SemigraphEdge`), internal path distance $d_e(u, v)$, graph skeleton $G^S$ (`Semigraph.skeleton`), the four-way classifications of vertices (pure end, pure middle, middle end, isolated) and edges (full, quarter, half with one partial half edge, half with two partial half edges), connectedness (`Semigraph.Connected`), and semigraph isomorphisms (`Semigraph.Iso`).
2. **Adjacency Matrix, Characterization, and Reconstruction (`SemigraphMatrix.lean`, `Semigraphical.lean`, `SemigraphReconstruction.lean`, `SemigraphExamples.lean`)**: The symmetric real adjacency matrix $A(G)$, skeleton adjacency matrix $A^S(G)$, excess adjacency matrix $A^E(G) = A(G) - A^S(G)$, graph degree $d^S(v)$ and excess degree $d^E(v)$, edge submatrix templates and vertex-type characterizations (Section 2.1 Properties 1–6), the matrix-intrinsic necessary and sufficient conditions for a matrix to be semigraphical (`theorem_two_one` and `isSemigraphical_iff_semigraphicalTupleCover`, Theorem 2.9), explicit matrix-only edge extraction and uniqueness for Berge-triangle-free semigraphs (`algoReconstruct_adjMatrix_eq` and `eq_of_adjMatrix_eq_of_isBergeTriangleFree`, Section 2.2), concrete examples (Figs. 1–7), and machine-checked counterexamples for the Section 2 statement discrepancies documented in `## Formalization Notes`.
3. **Bounds on Eigenvalues (`EigenvalueBounds.lean`)**: Rayleigh quotient characterization of the largest adjacency eigenvalue $\lambda_1$, the rank–skeleton upper bound $\lambda_1 \le \frac{r(r-1)}{2}\Delta^S$ and minimum-degree lower bound $\delta \le \lambda_1$ (Theorem 3.1), exact degree-sum and eigenvalue-square-sum identities across $(m_1, m_2, m_3, m_4)$ (Lemmas 3.2 and 3.3, together with counterexamples to the printed $m_3, m_4$ coefficients), and the square-root upper bound on $\lambda_1$ (Theorem 3.4, in both sharp and printed forms, plus ordinary-graph specializations).
4. **Spectra of Star Semigraphs (`StarSemigraphs.lean`)**: Exact adjacency matrices, characteristic polynomials, eigenvalue multisets, and multiplicities (including root-coalescence cases at $n = 12$ and $n = 4$) for Type I star semigraphs $S^3_{2,n}$ (Lemma 4.2) and Type II $3$-uniform star semigraphs $S^3_n$ (Lemma 4.3).

## Module Map

- [`Papers/arxiv_2205_00715.lean`](Papers/arxiv_2205_00715/): Umbrella module importing all components below.
- [`Papers/arxiv_2205_00715/SemigraphEdge.lean`](Papers/arxiv_2205_00715/SemigraphEdge.lean): Unoriented semigraph edges, internal path distance, ordered enumerations, and 1D path distance sums.
- [`Papers/arxiv_2205_00715/Semigraph.lean`](Papers/arxiv_2205_00715/Semigraph.lean): Semigraph structure, skeleton graph, vertex/edge classifications, connectedness, and isomorphisms.
- [`Papers/arxiv_2205_00715/SemigraphMatrix.lean`](Papers/arxiv_2205_00715/SemigraphMatrix.lean): Adjacency, skeleton, and excess adjacency matrices; vertex degrees; ordered eigenvalues and spectrum multiset.
- [`Papers/arxiv_2205_00715/Semigraphical.lean`](Papers/arxiv_2205_00715/Semigraphical.lean): Section 2.1 submatrix properties and Theorem 2.9 matrix-intrinsic characterization (`SemigraphicalTupleCover`).
- [`Papers/arxiv_2205_00715/SemigraphReconstruction.lean`](Papers/arxiv_2205_00715/SemigraphReconstruction.lean): Section 2.2 matrix-only reconstruction (`algoReconstruct`), Berge-triangle-free uniqueness, and 7-vertex non-isomorphic counterexample.
- [`Papers/arxiv_2205_00715/SemigraphExamples.lean`](Papers/arxiv_2205_00715/SemigraphExamples.lean): Formalized paper examples (Figs. 1–7) and Section 2 counterexamples.
- [`Papers/arxiv_2205_00715/EigenvalueBounds.lean`](Papers/arxiv_2205_00715/EigenvalueBounds.lean): Section 3 spectral bounds (Theorems 3.1 and 3.4) and degree/eigenvalue-square sum identities (Lemmas 3.2 and 3.3).
- [`Papers/arxiv_2205_00715/StarSemigraphs.lean`](Papers/arxiv_2205_00715/StarSemigraphs.lean): Section 4 characteristic polynomials and spectra of $S^3_{2,n}$ and $S^3_n$ (Lemmas 4.2 and 4.3).
- `## Formalization Notes`: Statement discrepancies identified during formalization, with machine-checked counterexamples and adjusted formulations.
