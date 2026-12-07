# On the Wiener Index of Orientations of Graphs (`arXiv:2209.08946v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below apply strictly to compiled LaTeX in `main.tex` (`arXiv:2209.08946v1`, 2022-09-19). Both discrepancies are intermediate algebraic slips in Section 2 that do not affect the validity of Theorem 2 for sufficiently large $k$ (specifically $k \ge 33$ divisible by $3$).

### 1. Intermediate Upper Bound in Claim 4 (`main.tex` lines 470–479)

- **Source location**: `arXiv:2209.08946v1`, Section 2, proof of Theorem 2, Claim 4 (`main.tex` lines 470–479).
- **Statement in source**: Assuming $\overrightarrow{x_1 w_2} \in E(D)$ on an orientation $D$ of $D_k'$, the preprint subtracts only $W^{\max}_{D_k'}(U, X) = \frac{25}{9} k^2$ from $W^{\max}(D_k')$ to obtain
  $$W^{\max}(D) \le \frac{1}{18} k^4 + \frac{2}{9} k^3 + \frac{31}{9} k^2 + \frac{35}{6} k + 61$$
  and deduces $W^{\max}(D) < W^{\max}(D_k)$ for sufficiently large $k$.
- **Note**: Because $\frac{31}{9} = \frac{62}{18} > \frac{59}{18}$ (comparing against the $k^2$ coefficient in \eqref{eq:value-of-W(Dk)}), the stated intermediate upper bound actually exceeds $W(D_k)$ by
  $$\frac{1}{6} k^2 + \frac{15}{2} k + 5 > 0$$
  for every $k \ge 3$ divisible by $3$ (`claim4_paper_rhs_eq`, `claim4_paper_rhs_gt_wienerIndex_orientDk` in `Papers/arxiv_2209_08946/ErrataWitnesses.lean`). Moreover, for $k = 24$, the orientation `orientDkClaim4Counterexample24` (which extends $D_{24}'$ and satisfies $\overrightarrow{x_1 w_2} \in E(D)$, orienting $x_5 \to x_4 \to x_3 \to x_2 \to x_1 \to w_2$ and $w_3 \to y_1$) strictly outperforms $D_{24}$, with $W = 23417 > 23408 = W(D_{24})$.
- **Counterexample in Lean**: `Papers.arxiv_2209_08946.claim4_paper_rhs_gt_wienerIndex_orientDk`, `Papers.arxiv_2209_08946.orientDkClaim4Counterexample24`, and `Papers.arxiv_2209_08946.wienerIndex_orientDk_lt_claim4Counterexample24` in `Papers/arxiv_2209_08946/ErrataWitnesses.lean` (plus the threshold characterization `wienerIndex_orientDk_lt_orientDkRevX_iff` showing $W(D_k) < W(\mathrm{orientDkRevX}\ k) \iff k \le 24$).
- **Formalization**: Depending on the orientation of the edge $y_1 w_3$, when $\overrightarrow{x_1 w_2} \in E(D)$ on an orientation $D$ of $D_k'$, one additionally loses either $(U \cup \{w_1, w_2\}, \{y_1\})$ (when $\overrightarrow{y_1 w_3}$) or $(\{y_1\}, W \setminus \{w_1, w_2, w_3\})$ (when $\overrightarrow{w_3 y_1}$), giving a second disjoint cut in Lemma 1(d) (`wienerMax_add_two_wienerMaxBetween_le`). Claim 4 holds unconditionally for all multiples $k \ge 27$ of $3$ (`claim4_adj_w1_x0`, `claim4_x_directed`, `claim4_isPartialOrientationOf_doublePrime` in `Papers/arxiv_2209_08946/CounterexampleOptimality.lean`).

### 2. Difference Formula in Claim 5 (`main.tex` lines 494–498)

- **Source location**: `arXiv:2209.08946v1`, Section 2, proof of Theorem 2, Claim 5 (`main.tex` lines 494–498).
- **Statement in source**: Comparing $D_k$ against $D_k'''$ (which orients $\overrightarrow{w_3 y_1}$ instead of $\overrightarrow{y_1 w_3}$), the preprint evaluates
  $$W^{\max}(D_k) - W^{\max}(D_k''') = \Bigl(\frac{1}{2} k^2 - 2k + \frac{3}{2}\Bigr) - \Bigl(\frac{4}{9} k^2 - 6\Bigr).$$
- **Note**: The two sums over $v \in \{w_3, \dots, w_k\}$ and $v \in U \cup X \cup \{w_1, w_2, w_3\}$ are in fact
  $$\sum_{j=3}^k d_{D_k}(y_1, w_j) = \sum_{j=3}^k (j - 2) = \frac{1}{2} k^2 - \frac{3}{2} k + 1, \qquad \sum_{v \in U \cup X \cup \{w_1, w_2, w_3\}} d_{D_k'''}(v, y_1) = \frac{4}{9} k^2 + 6,$$
  so the exact difference is
  $$W(D_k) - W(D_k''') = \frac{1}{18} k^2 - \frac{3}{2} k - 5 = \frac{(k - 30)(k + 3)}{18}$$
  (`wienerIndex_orientDk_diff_triplePrime` in `Papers/arxiv_2209_08946/CounterexampleTree.lean`), rather than $\frac{1}{18} k^2 - 2k + \frac{15}{2}$ (which is not an integer when $6 \mid k$). In particular, at $k = 30$ ($3 \mid 30$), $D_{30}'''$ is distinct from both $D_{30}$ and its converse yet satisfies $W(D_{30}) = W(D_{30}''') = 53956$, and for $3 \le k \le 27$ with $3 \mid k$ one has $W(D_k) < W(D_k''')$.
- **Counterexample in Lean**: `Papers.arxiv_2209_08946.claim5_tie_at_30`, `Papers.arxiv_2209_08946.wienerIndex_orientDk_lt_orientDkTriplePrime`, and `Papers.arxiv_2209_08946.wienerIndex_orientDk_eq_orientDkTriplePrime_iff` in `Papers/arxiv_2209_08946/ErrataWitnesses.lean`.
- **Formalization**: Among multiples $k \ge 3$ of $3$, $W(D_k''') < W(D_k)$ holds strictly if and only if $k \ge 33$ (`wienerIndex_orientDkTriplePrime_lt_orientDk_iff` in `Papers/arxiv_2209_08946/ErrataWitnesses.lean`), yielding $K_0 = 33$ (`|V(T_{33})| = 160`) for Claim 5 and Theorem 2 (`claim5_eq_orientDk`, `theo_counterexample_to_conjecture1`, `counterexample_fin_160`).

## Source & Attribution

- **Title**: *On the Wiener Index of Orientations of Graphs*
- **Author(s)**: Peter Dankelmann
- **Copyright**: Copyright © 2022 Peter Dankelmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.08946 (`arXiv:2209.08946v1`, 2022-09-19); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2209.08946v1` (`main.tex`).
- **Scope**:
  - **Sections 1–2**: Conjecture 1 (`\label{conj:core-vertex}` and its zig-zag formulation), the Henning–Oellermann reachable-pair theorem, Lemma 1, the counterexample tree family $T_k$, exact Wiener-index polynomials for $T_k, D_k, D_k', D_k'''$, Claims 1–5 (with the sharp amended thresholds $k \ge 27$ for Claim 4 and $k \ge 33$ for Claim 5 documented in `## Formalization Notes`), Theorem 2 (`\label{theo:counter-example-to-Conjecture1}` for all multiples $k \ge 33$ of $3$), and unconditional disproofs of Conjecture 1 (via $T_{33}$ on $160$ vertices, across `Fin n`, arbitrary finite vertex types `Type u`, and zig-zag formulations) are all formalized.
  - **Section 3**: Cut-sum machinery, Lemma 2 (`\label{la:Hamilton-if-large-W}` with explicit threshold $N_0 = 4$ and $M(n) = n^7 + 3n^6 + 2n^4 + 4n^3 + n + 1$), polynomial-time `ArrayMachine` reduction from $(s, t)$-Hamiltonian path, $\mathrm{NP}$ membership (`wienerOrientationLanguage_inNP`), and $\mathrm{NP}$-completeness of `Wiener-Orientation` (`wienerOrientationLanguage_isNPComplete`) are proved under standard Lean axioms.
  - **Section 4**: Observation 1, the edge-count lower bound $W(D) \ge |E(G)|$, exact comparability-graph equivalence (`minWienerOrientationLanguage = {I | I.2.IsComparabilityGraph}`), unconditional $\mathrm{NP}$ membership (`minWienerOrientationLanguage_inNP`), concrete yes/no witnesses (`P_4`, `K_3`, `C_5`), and `InDTIME` / `InP` reduction equivalence with comparability-graph recognition are formalized. Explicit $O(n^2)$ modular-decomposition recognition of comparability graphs (cited from Spinrad 1983 in `main.tex` line 705) is out of scope and left as the explicit comparability equivalence (`inDTIME_minWienerOrientationLanguage_iff`, `inP_minWienerOrientationLanguage_iff`).

## Paper-to-Module Mapping

| Source Section / Result | Lean Declarations | Module |
|:--- |:--- |:--- |
| Conjecture 1 (`\label{conj:core-vertex}`, §1–§2) | `knorSkrekovskiTepehConjecture`, `knorSkrekovskiTepehConjectureUniv`, `knorSkrekovskiTepehZigZagFormulation`, `knorSkrekovskiTepehConjecture_iff_zigZag` | `Papers.arxiv-2209.08946.Defs` |
| Henning–Oellermann Theorem (§2, lines 167–172) | `henning_oellermann_core_vertex` | `Papers.arxiv-2209.08946.Defs` |
| Lemma 1 (`\label{la:Wmax}`, §2, lines 335–385) | `wienerMax`, `wienerMaxBetween`, `wienerMax_ofSimpleGraph`, `wienerMax_orientation_eq_wienerIndex`, `wienerMax_partialOrientation_mono`, `wienerMax_add_wienerMaxBetween_le`, `wienerMax_le_sub_wienerMaxBetween` | `Papers.arxiv-2209.08946.Defs` |
| Counterexample family $T_k, D_k, D_k', D_k'', D_k'''$ (§2) | `TkVert`, `treeTk`, `orientDk`, `partialDkPrime`, `partialDkDoublePrime`, `orientDkTriplePrime`, `treeTk_isTree`, `wienerIndex_treeTk`, `wienerIndex_orientDk`, `wienerMax_partialDkPrime`, `wienerIndex_orientDkTriplePrime`, `orientDk_not_hasCoreVertex`, `orientDk_isZigZag` | `Papers.arxiv-2209.08946.Defs`, `Papers.arxiv-2209.08946.CounterexampleTree` |
| Intermediate bound & tie witnesses (§2, lines 470–499) | `claim4_paper_rhs_gt_wienerIndex_orientDk`, `orientDkRevX`, `orientDkClaim4Counterexample24`, `claim5_tie_at_30`, `wienerIndex_orientDkTriplePrime_lt_orientDk_iff` | `Papers.arxiv-2209.08946.ErrataWitnesses` |
| Claims 1–5 & Theorem 2 | `claim1_adj_w0_w3`, `claim2_spine_directed_of_max`, `claim3_u_directed_to_w0_of_max`, `claim4_x_directed`, `claim5_eq_orientDk`, `orientDk_maximal_and_unique`, `theo_counterexample_to_conjecture1` | `Papers.arxiv-2209.08946.CounterexampleOptimality` |
| Disproof of Conjecture 1 (§2, lines 502–505) | `counterexample_fin_160`, `not_knorSkrekovskiTepehConjecture`, `not_knorSkrekovskiTepehConjectureUniv`, `not_knorSkrekovskiTepehZigZagFormulation` | `Papers.arxiv-2209.08946.CounterexampleOptimality` |
| Reduction graph $G^{a,b}$ & Lemma 2 | `GabVert`, `graphGab`, `wienerThresholdM`, `la_hamilton_iff_large_wiener`, `exists_nat_hasHamiltonianPathBetween_iff_large_wiener`, `hamSTToWienerOrientation`, `hamSTToWienerOrientation_mem_iff` | `Papers.arxiv-2209.08946.Defs`, `Papers.arxiv-2209.08946.GabReduction` |
| Theorem 3 (`Wiener-Orientation` is NP-complete, §3) | `wienerOrientationLanguage_inNP`, `computableInPolyTime_hamSTToWienerOrientation`, `polyTimeManyOneReducible_hamST_wienerOrientation`, `wienerOrientationLanguage_isNPHard`, `wienerOrientationLanguage_isNPComplete` | `Papers.arxiv-2209.08946.Complexity` |
| Section 4 minimum Wiener index & Observation 1 | `obs_loopless_wienerIndex_ge_and_eq_arcCount_iff`, `obs_oriented_wienerIndex_ge_and_eq_arcCount_iff`, `obs_transitive_orientation_iff_min_wiener`, `minWienerOrientationLanguage_eq_comparability`, `inP_minWienerOrientationLanguage_iff`, `minWienerOrientationLanguage_inNP` | `Papers.arxiv-2209.08946.Complexity` |
| Root export module | Re-exports all paper modules | `Papers.arxiv-2209.08946` |

## Reusable Library Modules

The paper-independent foundations developed alongside this formalization live in:

- `PaperLib.Combinatorics.Digraph.WienerIndex`: directed Wiener index, transitivity-equality characterization, comparability-graph equivalence, core vertices, zig-zag tree orientations, and Henning–Oellermann reachable-pair theorem.
- `PaperLib.Combinatorics.MixedGraph.PartialOrientation`: partial orientations of mixed graphs, directed distances, and geodesic distance monotonicity along partial-orientation chains on trees.
- `PaperLib.Computability.Complexity.HamiltonianPath.{Basic,SipserReduction,Reduction}`: $(s, t)$-Hamiltonian path problems, unconditional $\mathrm{NP}$ membership, Sipser reduction, and $\mathrm{NP}$-completeness via three-vertex splitting.
