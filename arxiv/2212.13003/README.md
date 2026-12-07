# The structure connectivity of Data Center Networks (`arXiv:2212.13003v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lina Ba and Heping Zhang, *The structure connectivity of Data Center
Networks* (`arXiv:2212.13003v1`, 2022-12-25), from `arxiv.tex`.

All results are formally verified **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero additional literature or conjecture axioms. All 26
valid compiled definitions, lemmas, and theorems in Sections 3 and 4 are proved verbatim as stated;
for **Lemma 4.3** (`arxiv.tex:435-444`, citing Lv et al. 2020), the general `g`-extra connectivity
formula is refuted at `(n, g) = (5, 2)` (`extraVertexConnectivity_bcdcGraph_five_two_le`,
`not_lemma_four_three_general`), and the sharp repair for `g ≤ min 1 (n - 3)`
(`extraVertexConnectivity_bcdcGraph_sharp_repair`) is proved and supplies everything required for
all downstream theorems in Section 4. See [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *The structure connectivity of Data Center Networks*
- **Author(s)**: Lina Ba, Heping Zhang
- **Copyright**: Copyright © 2022 Lina Ba, Heping Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.13003 (`arXiv:2212.13003`, formalized version `arXiv:2212.13003v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Axioms**: Every theorem and definition relies solely on standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- **Discrepancy handling**: Lemma 4.3 (`arxiv.tex:435-444`) asserts a general formula for
  $\kappa_g(B_n)$ across $0 \le g \le n - 3$ that fails for $g \ge 2$ (`n = 5, g = 2` yields
  $\kappa_2(B_5) \le 12 < 14$). Both the explicit counterexample/refutation and the sharp repair
  ($g \in \{0, 1\}$, $g \le n - 3$) are formalized in `BCDCNeighborhood.lean` and documented in
  [Formalization Notes](#formalization-notes).
- **Figures & Section 5**: Source diagrams (`SS1.eps`, `D14.eps`, `F31.eps`--`F34.eps`, `Star.eps`,
  `complete.eps`, `SS.eps`, `CQ3.eps`, `B3.eps`, `NB9.eps`) illustrate the graph definitions and
  cut constructions formalized in Sections 3--4. Section 5 (`Conclusion`, `arxiv.tex:775-781`) is
  expository prose summarizing the paper and listing open problems ($\kappa(D_{m,n}; P_k)$,
  $\kappa(D_{m,n}; C_k)$, and other structures) with no additional theorems.

## Module Map

### Paper Formalization Modules

- [Papers/arxiv_2212_13003.lean](Papers/arxiv_2212_13003/) — umbrella re-export of all paper and
  graph-invariant modules.
- [DCellStar.lean](Papers/arxiv_2212_13003/DCellStar.lean) — Lemmas 3.3--3.4 and Theorem 3.5 ($\kappa(D_{m,n}; K_{1,t})$
  and $\kappa^s(D_{m,n}; K_{1,t})$).
- [DCellClique.lean](Papers/arxiv_2212_13003/DCellClique.lean) — Lemmas 3.6--3.7 and Theorem 3.8 ($\kappa(D_{m,n}; K_s)$).
- [BCDCNeighborhood.lean](Papers/arxiv_2212_13003/BCDCNeighborhood.lean) — Lemma 4.3 erratum (counterexample and sharp
  repair), Lemma 4.4 ($B_n[N_{B_n}(u)] \cong K_{n-1} \sqcup K_{n-1}$), Theorem 4.5
  ($\kappa(B_n; K_{1,1}) = \kappa^s(B_n; K_{1,1})$), and reusable $B_n$ base/bridge helpers.
- [BCDCStar.lean](Papers/arxiv_2212_13003/BCDCStar.lean) — Lemmas 4.6--4.7 and Theorem 4.8 ($\kappa(B_n; K_{1,t})$ and
  $\kappa^s(B_n; K_{1,t})$ for $2 \le t \le 2n - 3$).
- [BCDCPath.lean](Papers/arxiv_2212_13003/BCDCPath.lean) — Lemmas 4.9--4.10 and Theorems 4.11--4.12 ($\kappa(B_n; P_k)$,
  $\kappa^s(B_n; P_k)$, and $\kappa^s(B_n; C_k)$ for $4 \le k \le 2n - 1$).
- [BCDCCycleLower.lean](Papers/arxiv_2212_13003/BCDCCycleLower.lean) — Lemma 4.13 (lower bound on $\kappa(B_n; C_k)$ for
  $3 \le k \le 2n$).
- [BCDCCycle.lean](Papers/arxiv_2212_13003/BCDCCycle.lean) — Lemma 4.14 and Theorem 4.15 (upper bound and exact value of
  $\kappa(B_n; C_k)$ for $6 \le k \le 2n$).
- [Formalization Notes](#formalization-notes) — detailed documentation of Lemma 4.3 discrepancy and proof notes.

### Shared Graph-Theory Modules (`PaperLib`)

- [StructureConnectivity.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/StructureConnectivity.lean)
  — `SimpleGraph.structureConnectivity`, `SimpleGraph.substructureConnectivity`,
  `SimpleGraph.extraVertexConnectivity`, and general cut/isomorphism/covering bounds.
- [DCell.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/DCell.lean) — `SimpleGraph.dcellOrder`,
  `SimpleGraph.DCellVertex`, `SimpleGraph.dcellGraph`, regularity, unique cross-subcell edges,
  vertex connectivity, and order bounds (Definition 1, Lemmas 3.1--3.2).
- [CrossedCube.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CrossedCube.lean) —
  `SimpleGraph.pairRelated` and `SimpleGraph.crossedCubeGraph`, regularity, triangle-freeness, and
  connectedness (Definitions 2--3, Lemma 4.1).
- [CrossedCubeIsoperimetry.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/CrossedCubeIsoperimetry.lean)
  — small-set edge-isoperimetric lower bounds on `SimpleGraph.crossedCubeGraph`.
- [BCDCGraph.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/BCDCGraph.lean) —
  `SimpleGraph.BCDCVertex`, `SimpleGraph.bcdcGraph`, line-graph identification
  `bcdcGraphIsoLineGraph`, invariants and $\kappa(B_n)$ (Definition 4, Lemma 4.2), plus
  $\kappa_0(B_n)$ and $\kappa_1(B_n)$.

## Correspondence Table

| Source Item (`arxiv.tex`) | Content | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Def 1 (`145-157`) | Recursive $D_{m,n}$ definition | `SimpleGraph.dcellOrder`, `SimpleGraph.DCellVertex`, `SimpleGraph.dcellGraph` | `DCell.lean` |
| Lem 3.1 (`174-181`) | Regularity, order, unique cross-edges | `SimpleGraph.isRegularOfDegree_dcellGraph`, `SimpleGraph.card_dcellVertex`, `SimpleGraph.existsUnique_crossEdge_dcellGraph` | `DCell.lean` |
| Lem 3.2 (`188-190`) | $\kappa(D_{m,n})$ and order lower bound | `SimpleGraph.vertexConnectivity_dcellGraph`, `SimpleGraph.dcellOrder_ge_pow_two_pow` | `DCell.lean` |
| Lem 3.3 (`192-264`) | Lower bound on $\kappa^s(D_{m,n}; K_{1,t})$ | `Papers.arxiv_2212_13003.substructureConnectivity_dcellGraph_star_ge` | `DCellStar.lean` |
| Lem 3.4 (`274-290`) | Upper bound on $\kappa(D_{m,n}; K_{1,t})$ | `Papers.arxiv_2212_13003.structureConnectivity_dcellGraph_star_le` | `DCellStar.lean` |
| Thm 3.5 (`293-294`) | Exact $\kappa(D_{m,n}; K_{1,t})$ and $\kappa^s$ | `Papers.arxiv_2212_13003.structureConnectivity_dcellGraph_star_eq`, `substructureConnectivity_dcellGraph_star_eq` | `DCellStar.lean` |
| Lem 3.6 (`296-351`) | Lower bound on $\kappa(D_{m,n}; K_s)$ | `Papers.arxiv_2212_13003.structureConnectivity_dcellGraph_clique_ge` | `DCellClique.lean` |
| Lem 3.7 (`353-373`) | Upper bound on $\kappa(D_{m,n}; K_s)$ | `Papers.arxiv_2212_13003.structureConnectivity_dcellGraph_clique_le` | `DCellClique.lean` |
| Thm 3.8 (`381-382`) | Exact $\kappa(D_{m,n}; K_s)$ | `Papers.arxiv_2212_13003.structureConnectivity_dcellGraph_clique_eq` | `DCellClique.lean` |
| Def 2 (`386-388`) | Pair relation $\sim$ on $2$-bit strings | `SimpleGraph.pairRelated` | `CrossedCube.lean` |
| Def 3 (`389-398`) | Crossed cube $CQ_n$ | `SimpleGraph.crossedCubeGraph` | `CrossedCube.lean` |
| Def 4 (`406-416`) | Recursive BCDC network $B_n$ | `SimpleGraph.BCDCVertex`, `SimpleGraph.bcdcGraph` | `BCDCGraph.lean` |
| Lem 4.1 (`425-426`) | $CQ_n$ is $n$-regular & triangle-free | `SimpleGraph.isRegularOfDegree_crossedCubeGraph`, `SimpleGraph.cliqueFree_three_crossedCubeGraph` | `CrossedCube.lean` |
| Lem 4.2 (`427-433`) | $B_n$ invariants, $\kappa(B_n)$, $L(CQ_n)$ iso | `SimpleGraph.isRegularOfDegree_bcdcGraph`, `card_bcdcVertex`, `card_edgeFinset_bcdcGraph`, `vertexConnectivity_bcdcGraph`, `bcdcGraphIsoLineGraph` | `BCDCGraph.lean` |
| Lem 4.3 (`435-444`) | $\kappa_g(B_n)$ (refuted for $g \ge 2$; repaired for $g \le \min(1, n-3)$) | `Papers.arxiv_2212_13003.extraVertexConnectivity_bcdcGraph_five_two_le`, `not_lemma_four_three_general`, `extraVertexConnectivity_bcdcGraph_sharp_repair` | `BCDCNeighborhood.lean` |
| Lem 4.4 (`446-450`) | $B_n[N_{B_n}(u)] \cong K_{n-1} \sqcup K_{n-1}$ | `Papers.arxiv_2212_13003.bcdcGraph_induce_neighborSet_iso`, `exists_neighborSet_split_bcdcGraph` | `BCDCNeighborhood.lean` |
| Thm 4.5 (`456-483`) | Exact $\kappa(B_n; K_{1,1})$ and $\kappa^s$ | `Papers.arxiv_2212_13003.structureConnectivity_bcdcGraph_K11_eq`, `substructureConnectivity_bcdcGraph_K11_eq` | `BCDCNeighborhood.lean` |
| Lem 4.6 (`486-506`) | Lower bound on $\kappa^s(B_n; K_{1,t})$ | `Papers.arxiv_2212_13003.substructureConnectivity_bcdcGraph_star_ge` | `BCDCStar.lean` |
| Lem 4.7 (`508-557`) | Upper bound on $\kappa(B_n; K_{1,t})$ | `Papers.arxiv_2212_13003.structureConnectivity_bcdcGraph_star_le` | `BCDCStar.lean` |
| Thm 4.8 (`559-569`) | Exact $\kappa(B_n; K_{1,t})$ and $\kappa^s$ | `Papers.arxiv_2212_13003.structureConnectivity_bcdcGraph_star_eq`, `substructureConnectivity_bcdcGraph_star_eq` | `BCDCStar.lean` |
| Lem 4.9 (`570-586`) | Lower bound on $\kappa^s(B_n; P_k)$ | `Papers.arxiv_2212_13003.substructureConnectivity_bcdcGraph_path_ge` | `BCDCPath.lean` |
| Lem 4.10 (`588-610`) | Upper bound on $\kappa(B_n; P_k)$ | `Papers.arxiv_2212_13003.structureConnectivity_bcdcGraph_path_le` | `BCDCPath.lean` |
| Thm 4.11 (`612-622`) | Exact $\kappa(B_n; P_k)$ and $\kappa^s$ | `Papers.arxiv_2212_13003.structureConnectivity_bcdcGraph_path_eq`, `substructureConnectivity_bcdcGraph_path_eq` | `BCDCPath.lean` |
| Thm 4.12 (`624-635`) | Exact $\kappa^s(B_n; C_k)$ | `Papers.arxiv_2212_13003.substructureConnectivity_bcdcGraph_cycle_eq` | `BCDCPath.lean` |
| Lem 4.13 (`637-662`) | Lower bound on $\kappa(B_n; C_k)$ | `Papers.arxiv_2212_13003.structureConnectivity_bcdcGraph_cycle_ge` | `BCDCCycleLower.lean` |
| Lem 4.14 (`664-761`) | Upper bound on $\kappa(B_n; C_k)$ | `Papers.arxiv_2212_13003.structureConnectivity_bcdcGraph_cycle_le` | `BCDCCycle.lean` |
| Thm 4.15 (`763-774`) | Exact $\kappa(B_n; C_k)$ | `Papers.arxiv_2212_13003.structureConnectivity_bcdcGraph_cycle_eq` | `BCDCCycle.lean` |

## Verification

All modules compile without warnings or `sorry` under standard Lean axioms:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2212_13003'
```

## Formalization Notes

This document records statement discrepancies found while formalizing Lina Ba and Heping Zhang,
*The structure connectivity of Data Center Networks* (`arXiv:2212.13003v1`,
`arxiv.tex`), together with the corresponding Lean 4 disproofs,
sharp repairs, and notes on constructive proof details.

### Lemma 4.3 (`arxiv.tex:435-444`, `arXiv:2212.13003v1`) — Statement Discrepancy & Sharp Repair

### Published Claim

Citing Lv et al. (*Comput. J.*, 2020, `[17]`), Lemma 4.3 (`arxiv.tex:435-444`)
states that for all integers $n \ge 3$ and $0 \le g \le n - 3$, the $g$-extra vertex
connectivity $\kappa_g(B_n)$ of the $n$-dimensional BCDC graph $B_n$ satisfies:
$$
\kappa_g(B_n) =
\begin{cases}
4, & \text{if } n = 3, \\
2n + g(n - 2) - 2, & \text{if } n \ge 4.
\end{cases}
$$

### Discrepancy and Counterexample ($n = 5$, $g = 2$)

The formula is false for $g \ge 2$ within the stated range $0 \le g \le n - 3$. Specifically, for
$n = 5$ and $g = 2$ (where $g = 2 \le 5 - 3$), the claimed value is
$$
2(5) + 2(5 - 2) - 2 = 14.
$$
However, consider the $4$-cycle $A = \{00000, 10000, 11000, 01000\} \subseteq V(CQ_5)$ and let
$S \subseteq V(B_5) = E(CQ_5)$ be the set of edges in $CQ_5$ with one endpoint in $A$ and one
endpoint outside $A$. Since $CQ_5$ is $5$-regular and $CQ_5[A] \cong C_4$ is $2$-regular, $A$ has
$5 \cdot 4 - 2 \cdot 4 = 12$ cut edges, so $|S| = 12$. Deleting $S$ from $B_5$ yields a $2$-extra
vertex cut:

1. The $4$ internal edges of $A$ form a connected $4$-cycle component of $B_5 - S$ of size $4 \ge 3$.
2. Every vertex $x \in V(CQ_5) \setminus A$ has at most one neighbor in $A$ (any two distinct
   dimensions $d_1 < d_2$ mapping $x$ into $A$ would require both $x_{d_1} = 1$ and $x_{d_2} = 1$
   with all higher coordinates $0$, contradiction), hence at least $5 - 1 = 4$ neighbors outside
   $A$; thus every edge outside $A$ has degree at least $3$ inside $B_5 - S$ and lies in a
   component of size at least $3$.

Therefore $\kappa_2(B_5) \le 12 < 14$, refuting Lemma 4.3 at $(n, g) = (5, 2)$.

### Formalized Disproof and Sharp Repair

All three theorems below are proved in `Papers/arxiv_2212_13003/BCDCNeighborhood.lean` strictly
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `Papers.arxiv_2212_13003.extraVertexConnectivity_bcdcGraph_five_two_le`: proves
  `(bcdcGraph 5).extraVertexConnectivity 2 ≤ 12`.
- `Papers.arxiv_2212_13003.not_lemma_four_three_general`: proves the negation of the universally
  quantified formula for `n ≥ 3` and `g ≤ n - 3`.
- `Papers.arxiv_2212_13003.extraVertexConnectivity_bcdcGraph_sharp_repair`: proves the sharp
  repaired identity for all `n ≥ 3` and `g ≤ min 1 (n - 3)` (i.e. $g = 0$ for $n \ge 3$, and
  $g = 1$ for $n \ge 4$), built on `SimpleGraph.extraVertexConnectivity_bcdcGraph_zero` and
  `SimpleGraph.extraVertexConnectivity_bcdcGraph_one` in
  `PaperLib/Combinatorics/SimpleGraph/BCDCGraph.lean`.

Every downstream result in Section 4 (Theorems 4.5, 4.8, 4.11, 4.12, Lemma 4.13, and Theorem 4.15)
uses only $\kappa_0(B_n) = 2n - 2$ ($n \ge 3$) and $\kappa_1(B_n) = 3n - 4$ ($n \ge 4$), so all
subsequent theorems hold without modification.

### Notes on Constructive Proofs (Non-Statement Adjustments)

All other 26 compiled definitions, lemmas, and theorems in `arXiv:2212.13003v1` hold verbatim as
stated. In several explicit upper-bound cut constructions, minor typographical index-range typos in
the source proofs were adjusted in the formal witnesses while proving the exact published theorem
statements:

- **Lemma 3.4** (`arxiv.tex:276-286`, `DCellStar.lean`): for $t \ge n - 1$ (within
  $1 \le t \le m + n - 2$), the formula $n - t - 1 \le k \le n - 2$ in the source construction
  underflows $0$; the Lean construction uniformly supplies $t$-leaf stars covering
  $N_{D_{m,n}}(u_0)$ using neighbors from outside-cell coordinates when needed.
- **Theorem 4.5** (`arxiv.tex:479`, `BCDCNeighborhood.lean`): for even $n \ge 4$, the unpaired
  neighbors $[v, v^{n-2}]$ and $[w, w^{n-2}]$ are covered cleanly using the bridge vertex
  $[v^{n-2}, w^{n-2}]$ (`bcdcBridgeLast`).
- **Lemma 4.7** (`arxiv.tex:549-555`, `BCDCStar.lean`): for $2 \le t \le n - 3$ and $r \ge 2$,
  $S''_1$ and $S''_2$ require $t - (r - 1) = t - r + 1$ external leaves (matching lines 549--550
  rather than $t - r$ in lines 554--555).
- **Lemma 4.10** (`arxiv.tex:605-606`, `BCDCPath.lean`) and **Lemma 4.14**
  (`arxiv.tex:715, 732, 740-747`, `BCDCCycle.lean`): minor path/detour index typos (such as
  $P_{n-1}(v)$ printed for $P_{n-1}(w)$ at `arxiv.tex:605` and detour index bounds colliding with
  already-traversed vertices at `arxiv.tex:715, 740-747`) are corrected inside the formalized
  subgraph cut families.
