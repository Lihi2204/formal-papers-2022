# The Inverse of the Incidence Matrix of a Unicyclic Graph

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ryan Hessert and Sudipta Mallik, *"The Inverse of the Incidence Matrix
of a Unicyclic Graph"*, `arXiv:2201.02580v1`.

## Formalization Notes

All formal statements are checked against the compiled text of Ryan Hessert and Sudipta Mallik,
*"The Inverse of the Incidence Matrix of a Unicyclic Graph"*, `arXiv:2201.02580v1`
(`main.tex`, lines 48–605). None of the paper's main numbered
theorems, propositions, lemmas, or corollaries are affected; the three items below are
localized index/sign discrepancies inside proof steps and prose of `arXiv:2201.02580v1`, each
accompanied by a compiling counterexample and a proved amended statement in
`Papers/arxiv_2201_02580/Errata.lean` (`namespace Papers.arxiv_2201_02580`, under standard Lean
axioms).

### 1. Distance of the First Edge on a Shortest Path to the Cycle

- **Source location (`arXiv:2201.02580v1`)**: `main.tex`, Section 2,
  Proof of Theorem 2.5, part (b), $i \neq j$, Case 3 ($i \notin C$ and
  $j \in C$), line 438.
- **Note**: On line 374, $e_{p_1}$ is chosen to lie on a shortest $i$–$j$ path. On line 438
  the text states that $d(e_{p_1}, j) = 1 + d(i, j)$ and $d(e_{p_t}, j) = d(i, j)$ for
  $t = 2, \ldots, k$. Since $e_{p_1} = \{i, u\}$ is incident with $i$ and steps toward $j$ along a
  shortest $i$–$j$ path, $d(u, j) = d(i, j) - 1$, so the edge-to-vertex distance is
  $d(e_{p_1}, j) = \min(d(i, j), d(u, j)) = d(i, j) - 1$ rather than $1 + d(i, j)$. The two values
  have the same parity, so the resulting sign $(-1)^{d(e_{p_1}, j)} = -(-1)^{d(i, j)}$ on line 440
  and the proof's conclusion remain valid.
- **Counterexample**: `Papers.arxiv_2201_02580.erratum_line438_counterexample` in
  `Papers/arxiv_2201_02580/Errata.lean` verifies on the Figure 1 graph (with $i = 0$
  [paper vertex $1$], $j = 4$ [paper vertex $5$], and $e_{p_1} = s(0, 1)$) that
  $d(e_{p_1}, j) = 1 \neq 3 = 1 + d(i, j)$.
- **Formalized statement**: `Papers.arxiv_2201_02580.edgeDist_first_edge_shortest_path_to_cycle`
  proves for any finite unicyclic graph that $1 \le d(i, j)$, $d(s(i, u), j) = d(i, j) - 1$,
  $(-1)^{d(s(i, u), j)} = -(-1)^{d(i, j)}$, and every other incident edge $s(i, w)$ ($w \neq u$)
  satisfies $d(s(i, w), j) = d(i, j)$.

### 2. Subgraph Index and Starred Vertex Typo in Cycle-Edge Off-Diagonal Entry Sum

- **Source location (`arXiv:2201.02580v1`)**: `main.tex`, Section 2,
  Proof of Theorem 2.6, Case 2 ($i \neq j$), Subcase (b) ($e_i \in C$ and $e_j \in C$),
  lines 504–505, 507, and 509–512.
- **Note**: In expanding $(HM)_{i, j} = h_{i, r_j} + h_{i, s_j}$, the branch-weighted sums
  on lines 504–505 and 509–512 are written with $d_{G \setminus e_j}(r_i, t)$ instead of
  $d_{G \setminus e_i}(r_i, t)$. (Additionally, line 507 writes $r_i^* = r_i$ and $s_i^* = s_i$ where
  $r_j^* = r_j$ and $s_j^* = s_j$ are substituted into $h_{i, r_j}$ and $h_{i, s_j}$.) Because the
  two opposite-sign sums still cancel once the same edge is used in both terms, the final value
  $(HM)_{i, j} = (-1)^{d(e_i, e_j)} / |C|$ holds, though individual summands with
  $d_{G \setminus e_j}(r_i, t)$ do not match $h_{i, r_j}$ and $h_{i, s_j}$.
- **Counterexample**: `Papers.arxiv_2201_02580.erratum_lines504_512_counterexample` in
  `Papers/arxiv_2201_02580/Errata.lean` evaluates on Figure 1 with $e_i = e_6 = \{5, 7\}$,
  $r_i = 5$, and $e_j = e_7 = \{4, 9\}$ ($r_j = 4, s_j = 9$ in 1-based vertex numbering): the
  branch-weighted sum in $G \setminus e_6$ is $10$, whereas in $G \setminus e_7$ it is $8 \neq 10$,
  giving $-10/36 \neq -8/36 = h_{6, 4}$.
- **Formalized statement**:
  `Papers.arxiv_2201_02580.unicyclicPinvCandidate_add_endpoints_of_cycle_edges` proves the exact
  formulas for $h_{i, r_j}$, $h_{i, s_j}$, and their sum $(-1)^d / |C|$ using
  $d_{G \setminus e_i}(r_i, t)$ and $r_j^* = r_j$, $s_j^* = s_j$.

### 3. Signless Laplacian and Signless Edge-Laplacian Definitions in Section 3 Prose

- **Source location (`arXiv:2201.02580v1`)**: `main.tex`, Section 3
  (*Open Problems*), line 550.
- **Note**: Line 550 writes "signless Laplacian $Q = MM^+$ and signless edge-Laplacian
  $S = M^+M$" immediately before line 551 correctly writes $Q^+ = (M M^T)^+ = (M^+)^T M^+$ and
  $S^+ = (M^T M)^+ = M^+ (M^+)^T$. For any graph, the signless Laplacian is
  $Q = M M^T = G.\mathrm{signlessLapMatrix}\;\mathbb{R}$ (diagonal entries equal vertex degrees
  $\ge 1$ on connected graphs with $|V| \ge 2$) and the signless edge-Laplacian is $S = M^T M$
  (diagonal entries equal $2$). By contrast, $M M^+$ and $M^+ M$ are orthogonal projection matrices
  whose diagonal entries on every even unicyclic graph are $(n - 1)/n < 1$ and $(|C| - 1)/|C| < 1$
  (on cycle edges), respectively.
- **Counterexamples**:
  - `Papers.arxiv_2201_02580.erratum_line550_counterexample` checks on Figure 1 that
    $M M^T \neq M M^+$, $M^T M \neq M^+ M$, $(M M^+)^+ \neq (M M^T)^+$, and
    $(M^+ M)^+ \neq (M^T M)^+$.
  - `Papers.arxiv_2201_02580.edgeIncMatrix_mul_conjTranspose_ne_mul_pinv` and
    `Papers.arxiv_2201_02580.conjTranspose_mul_edgeIncMatrix_ne_pinv_mul` prove that both
    inequalities hold on *every* even unicyclic graph.
- **Amended statements**: `Papers.arxiv_2201_02580.edgeIncMatrix_mul_conjTranspose_eq_signlessLapMatrix`,
  `Papers.arxiv_2201_02580.pinv_mul_conjTranspose_edgeIncMatrix`,
  `Papers.arxiv_2201_02580.pinv_conjTranspose_mul_edgeIncMatrix`,
  `Papers.arxiv_2201_02580.pinv_signlessLaplacian_of_even_unicyclic`,
  `Papers.arxiv_2201_02580.pinv_signlessLapMatrix_of_even_unicyclic`, and
  `Papers.arxiv_2201_02580.pinv_signlessEdgeLaplacian_of_even_unicyclic` verify $Q = M M^T =
  G.\mathrm{signlessLapMatrix}\;\mathbb{R}$ and line 551's pseudoinverse identities in general and
  on every even unicyclic graph.

## Source & Attribution

- **Title**: *The Inverse of the Incidence Matrix of a Unicyclic Graph*
- **Author(s)**: Ryan Hessert, Sudipta Mallik
- **Copyright**: Copyright © 2022 Ryan Hessert, Sudipta Mallik (retained under CC BY 4.0;
  supplied metadata in `SOURCE_LICENSE.txt` and preprint source
  `main.tex`).
- **Source**: <https://arxiv.org/abs/2201.02580> (`arXiv:2201.02580v1`, submitted 2022-01-06;
  arXiv math.CO (2022))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2201_02580.lean`,
  `Papers/arxiv_2201_02580/*.lean`) and companion `README.md` are an AI-generated
  mathematical formalization adapted from the compiled LaTeX source of `arXiv:2201.02580v1`
  (`main.tex`). Definitions, theorem statements, and proofs were
  translated and formalized in Lean 4, with three localized proof-step/prose discrepancies
  documented and repaired in `## Formalization Notes`. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable mathematical statements in the compiled body of
`arXiv:2201.02580v1` (`main.tex`, lines 48–605):

- All Section 1 observations and theorems on the vertex-edge incidence matrix `M = G.edgeIncMatrix ℝ`,
  the distance-sign matrix `[(-1)^{d(i, j)}]`, `M * M.pinv`, invertibility of unicyclic incidence
  matrices, and the combinatorial inverse of an odd unicyclic graph.
- All Section 2 definitions, lemmas, propositions, theorems, the nine-vertex Figure 1 worked
  example, and the main Moore–Penrose inverse theorem and corollary for even unicyclic graphs.
- The Section 3 identities for the Moore–Penrose inverses of the signless Laplacian
  `Q = M * Mᴴ = G.signlessLapMatrix ℝ` and signless edge-Laplacian `S = Mᴴ * M` (the prose
  remarks in Section 3 describing open problems for compact combinatorial formulas and oriented
  incidence/Laplacian matrices are non-theorem open questions and are not formalized as theorems).

Every theorem in `Papers.arxiv_2201_02580` is proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Mathematical Overview

For a finite connected simple graph $G$ on vertex set $V$ with $|V| = n$ and edge finset $E(G)$,
let $M = G.\mathrm{edgeIncMatrix}\;\mathbb{R} \in \mathbb{R}^{V \times E(G)}$ be the vertex-edge
incidence matrix and let $S = [(-1)^{d(i, j)}] \in \mathbb{R}^{V \times V}$ be the distance-sign
matrix (`Papers.arxiv_2201_02580.distSignMatrix`).

1. When $G$ is bipartite, $S M = 0$; more generally, $M M^+ = I_n$ when $G$ is non-bipartite and
   $M M^+ = I_n - \frac{1}{n} S$ when $G$ is bipartite. Consequently, for a unicyclic graph $G$,
   $M$ is invertible if and only if the unique cycle $C$ has odd length.
2. When $G$ is odd unicyclic, the entry $(M^{-1})_{e_i, j}$ (`oddUnicyclicInvCandidate`) equals
   $(-1)^{d(e_i, j)} / 2$ if $e_i \in C$, $0$ if $e_i \notin C$ and $j \in G \setminus e_i[C]$,
   and $(-1)^{d(e_i, j)}$ if $e_i \notin C$ and $j \in G \setminus e_i(C)$.
3. When $G$ is even unicyclic with unique cycle $C$, each vertex $j$ has a unique closest cycle
   vertex $j^* \in C$ (`closestCycleVertex`) and each cycle vertex $t \in C$ has a branch size
   $n_t$ (`branchSize`) satisfying $\sum_{t \in C} n_t = n$. Defining $H \in \mathbb{R}^{E(G) \times V}$
   by `Papers.arxiv_2201_02580.unicyclicPinvCandidate`:
   - $(-1)^{d(e_i, j)} |G \setminus e_i[C]| / n$ when $e_i \notin C$ and $j \in G \setminus e_i(C)$,
   - $(-1)^{d(e_i, j)} |G \setminus e_i(C)| / n$ when $e_i \notin C$ and $j \in G \setminus e_i[C]$,
   - $\frac{(-1)^{d_{G \setminus e_i}(r_i, j)}}{n |C|} \bigl(-n \, d_{G \setminus e_i}(r_i, j^*) + \sum_{t \in C} n_t \, d_{G \setminus e_i}(r_i, t)\bigr)$ when $e_i = \{r_i, s_i\} \in C$,

   the cycle-edge expression is independent of the choice of endpoint $r_i \in e_i$, satisfies
   $H S = 0$, $M H = I_n - \frac{1}{n} S$, and the explicit symmetry formula for $H M$, and hence
   $H = M^+$ by the four Moore–Penrose equations. As corollaries, $M^+_{e_i, j} = \frac{n - 1}{n}$
   if and only if $e_i$ is a pendant edge incident with pendant vertex $j$, and
   $(M^+ M)_{e_i, e_i} = \frac{|C| - 1}{|C|}$ if and only if $e_i \in C$.

## Source-to-Lean Correspondence

All Lean 4 declarations below live in `namespace Papers.arxiv_2201_02580`, using canonical
upstream carriers `SimpleGraph.edgeIncMatrix`, `SimpleGraph.edgeDist`,
`SimpleGraph.signlessLapMatrix`, `SimpleGraph.IsUnicyclic`, `SimpleGraph.SimpleCycle`,
`SimpleGraph.IsTree`, `SimpleGraph.IsBipartite`, `SimpleGraph.dist`,
`Matrix.IsMoorePenroseInverse`, and `Matrix.pinv`.

| Compiled Source Item (`arXiv:2201.02580v1`) | Location (`main.tex`) | Lean 4 Module & Declarations (`Papers.arxiv_2201_02580.*`) |
|:--- |:--- |:--- |
| Moore–Penrose inverse, incidence matrix $M$, $d(i,j)$ | Sec. 1, lines 63–67 | `Preliminaries`: `edgeIncMatrix_eq_incMatrix_submatrix`, `distSignMatrix`, `edgeEdgeDist` |
| Observation 1.1: $[(-1)^{d(i,j)}] M = O$ | Sec. 1, lines 68–75 | `Preliminaries`: `distSignMatrix_mul_edgeIncMatrix_eq_zero` |
| Theorem 1.2: $MM^+ = I_n$ / $I_n - \frac{1}{n}[(-1)^{d(i,j)}]$ | Sec. 1, lines 79–86 | `Preliminaries`: `edgeIncMatrix_mul_pinv_of_not_isBipartite`, `edgeIncMatrix_mul_pinv_of_isBipartite` |
| Observation 1.3: $M$ invertible $\iff G$ odd unicyclic | Sec. 1, lines 89–93 | `Preliminaries`: `isUnit_edgeIncMatrix_reindex_iff_not_isBipartite`, `exists_mul_eq_one_edgeIncMatrix_iff_not_isBipartite`; `OddUnicyclicInv`: `isUnit_edgeIncMatrix_reindex_iff_odd_unicyclicCycle_length` |
| Theorem 1.4: $M^{-1}$ for odd unicyclic graphs | Sec. 1, lines 97–106 | `OddUnicyclicInv`: `oddUnicyclicInvCandidate`, `oddUnicyclicInvCandidate_mul_edgeIncMatrix`, `edgeIncMatrix_mul_oddUnicyclicInvCandidate`, `pinv_edgeIncMatrix_of_odd_unicyclic`, `inv_edgeIncMatrix_reindex_of_odd_unicyclic` |
| Edge-deletion components $G \setminus e[C], G \setminus e(C)$, $j^*$, $n_t$, $\sum n_t = n$ | Sec. 2, lines 112–125 | `CycleComponents`: `unicyclicCycle`, `cycleCompVerts`, `nonCycleCompVerts`; `CycleForest`: `unicyclicForest`, `closestCycleVertex`, `branchSize`, `sum_branchSize_eq_card` |
| Equation (2.1): matrix $H$ | Sec. 2, lines 114–122 | `EvenPinvCandidate`: `unicyclicPinvCandidate` |
| Example 2.1 & Figure 1: 9-vertex graph, $M$, $H$, $n_t$ check | Sec. 2, lines 127–184 | `ExampleFigureOne`: `figOneGraph`, `figOneGraph_branchSize`, `figOneGraph_sum_branchSize`, `figOnePaperM`, `figOnePaperH`, `figOneGraph_incMatrix_eq`, `figOneGraph_pinv_eq`, `figOneGraph_unicyclicPinvCandidate_eq` |
| Proposition 2.2: endpoint independence of cycle entries of $H$ | Sec. 2, lines 189–194 | `EvenPinvCandidate`: `unicyclicPinvCycleNumerator_indep`, `unicyclicPinvCandidate_cycleEntry_indep`, `unicyclicPinvCandidate_apply_of_mem` |
| Lemma 2.3: opposite parities of $d_{G \setminus e_i}(r_i, j^*)$ and $d_{G \setminus e_i}(r_i, j)$ | Sec. 2, lines 197–206 | `EvenPinvCandidate`: `deleteEdge_dist_closestCycleVertex_opposite_parity`, `odd_add_deleteEdge_dist`, `deleteEdge_dist_opposite_parity` |
| Lemma 2.4: parity and weighted branch-sum identities | Sec. 2, lines 241–258 | `EvenPinvCandidate`: `parity1_nonCycle_nonCycle`, `parity1_nonCycle_cycle`, `parity1_cycle`, `parity1_weighted_sum` |
| Theorem 2.5: $H S = 0$ and $M H = I_n - \frac{1}{n} S$ | Sec. 2, lines 288–295 | `EvenPinvProducts`: `unicyclicPinvCandidate_mul_distSignMatrix`, `edgeIncMatrix_mul_unicyclicPinvCandidate` |
| Theorem 2.6, Equation (2.2): combinatorial formula for $H M$ | Sec. 2, lines 453–462 | `EvenPinvMain`: `unicyclicPinvCandidate_mul_edgeIncMatrix`, `isHermitian_unicyclicPinvCandidate_mul_edgeIncMatrix` |
| Theorem 2.7: $H = M^+$ | Sec. 2, lines 528–530 | `EvenPinvMain`: `isMoorePenroseInverse_unicyclicPinvCandidate`, `pinv_edgeIncMatrix_eq_unicyclicPinvCandidate` |
| Corollary 2.8: pendant characterization of $M^+_{i,j} = \frac{n-1}{n}$ and cycle characterization of $(M^+M)_{i,i} = \frac{\lvert C\rvert - 1}{\lvert C\rvert}$ | Sec. 2, lines 540–547 | `EvenPinvMain`: `pinv_edgeIncMatrix_eq_sub_one_div_iff`, `pinv_mul_edgeIncMatrix_diag_eq_iff` |
| Signless Laplacian & signless edge-Laplacian pseudoinverse identities | Sec. 3, lines 550–551 | `Errata`: `edgeIncMatrix_mul_conjTranspose_eq_signlessLapMatrix`, `pinv_mul_conjTranspose_edgeIncMatrix`, `pinv_conjTranspose_mul_edgeIncMatrix`, `pinv_signlessLaplacian_of_even_unicyclic`, `pinv_signlessLapMatrix_of_even_unicyclic`, `pinv_signlessEdgeLaplacian_of_even_unicyclic` |
