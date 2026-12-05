# A Mixed Graph Achieving a Moore-like Bound

This directory contains a Lean 4 formalization of the preprint:

> Geoffrey Exoo, *A Mixed Graph Achieving a Moore-like Bound*, `arXiv:2206.07153v1` (2022-06-14).

The formalization proves Theorem 1 (the AHM lower bound), Theorem 2 ($f(3, 1, 6) = 30$), the algebraic construction and $(3, 1)$-regularity of Exoo's $30$-vertex mixed graph, its mixed girth $6$, and the $\mathbb{Z}_2 \times \mathbb{Z}_{10}$ automorphism group from the Figure 1 caption, together with formal witnesses and repairs for the compiled source discrepancies documented under [Formalization Notes](#formalization-notes). All proofs rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported megatheorems, and zero open-conjecture hypotheses.

## Source & Attribution

- **Title**: *A Mixed Graph Achieving A Moore-like Bound*
- **Author(s)**: Geoffrey Exoo
- **Copyright**: Copyright © 2022 Geoffrey Exoo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.07153 (`arXiv:2206.07153v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Overview

A **mixed graph** $X = (V, E, A)$ (`MixedGraph V` in `PaperLib.Combinatorics.MixedGraph.Basic`) combines an undirected simple graph `X.digon` of edges with an asymmetric oriented relation `X.arc` disjoint from `X.digon`. Its mixed cycle, girth, and mixed-cage theory (`PaperLib.Combinatorics.MixedGraph.Girth`, `PaperLib.Combinatorics.MixedGraph.MixedCage`) defines simple mixed cycles (`MixedGraph.IsMixedCycle`, equivalently simple directed cycles in `X.toDigraph` of length at least $3$), extended/natural-number mixed girths `X.mixedEgirth : ℕ∞` and `X.mixedGirth : ℕ`, mixed regularity (`MixedGraph.IsMixedRegular`), $(r, z, g)$-graphs (`MixedGraph.IsMixedRegularOfGirth`), minimum mixed-cage order (`MixedGraph.mixedCageOrder : ℕ`), and mixed cages (`MixedGraph.IsMixedCage`). While `note.tex` (lines 69–70) notes $1$-cycles (loops) and $2$-cycles in general mixed graphs, `MixedGraph` models simple loopless mixed graphs without parallel edges or opposing arcs (`3 ≤ X.mixedEgirth`); consequently `ahm_bound` carries `3 ≤ g`, whereas for every $g \ge 3$ and $z = 1$ (including Theorem 2 at $(3, 1, 6)$) girth $\ge 3$ and out-degree $1$ rule out loops, $2$-cycles, and parallel edges anyway, so the $(r, 1, g)$-graph class coincides bijectively with `note.tex`.

1. **Definitions, regularity handshaking, and AHM sum** (`Defs.lean`): defines $(r, z)$-regular nonempty finite mixed graphs (`IsRegularParams`, proving by directed handshaking in `IsRegularParams.inArcDegree_eq` that constant in-degree necessarily equals $z$, and equivalence with canonical `MixedGraph.IsMixedRegular` in `isRegularParams_iff_isMixedRegular`), delegates $(r, z, g)$-graphs (`IsRZG`), order existence (`ExistsRZGOrder`), minimum cage order `mixedCageOrder r z g : ℕ`, and cage extremality (`IsMixedCage`) directly to `PaperLib.Combinatorics.MixedGraph.MixedCage` in `(r, z, g)` parameter order, defines the AHM lower-bound sum `ahmBound r g` using `SimpleGraph.mooreBoundOdd`, verifies `ahmBound 3 6 = 30`, `ahmBound 6 6 = 90`, the Equation (1) algebraic bridge `mul_mooreBoundOdd_eq_sub_two` and `mooreBoundOdd_rat_eq_div`, and recalls the repaired degree/diameter Moore upper bound (`moore_bound_degree_diameter`, `moore_bound_degree_diameter_rat`) from `PaperLib.Combinatorics.SimpleGraph.DegreeDiameter`.
2. **Existence of `(r, 1, g)`-graphs via cyclic prisms** (`PrismExistence.lean`): constructs an $(r, 1, g)$-graph for every $r \in \mathbb{N}$ and $g \ge 3$ via `SimpleGraph.exists_erdos_sachs` and the cyclic prism `H □ C_g` (`exists_isRZG_one`), ensuring `mixedCageOrder r 1 g` is taken over a nonempty set of positive orders without infimum truncation artifacts.
3. **Theorem 1 — The AHM lower bound** (`AHMBound.lean`): given any finite nonempty $(r, 1)$-regular mixed graph $X$ with $(g : \mathbb{N}_\infty) \le X.\mathrm{mixedEgirth}$, follows a directed arc-walk $v_0 \to v_1 \to \dots \to v_{g-1}$, proves that the undirected Moore balls of radius $\min(i, g - 1 - i)$ in `X.digon` are pairwise disjoint and each contain at least $n(r, \min(i, g - 1 - i))$ vertices (`ahm_bound_of_mixedGraph`), deduces `ahmBound r g ≤ n` for every realized order (`ahm_bound_of_existsRZGOrder`), and combines this with `exists_isRZG_one` to conclude `ahmBound r g ≤ mixedCageOrder r 1 g` for all $r \in \mathbb{N}$ and $g \ge 3$ (`ahm_bound`).
4. **Exoo's $30$-vertex mixed graph and automorphism group** (`ExooGraph.lean`): constructs `exooGraph` on `Fin 3 × ZMod 10`, proves $|V| = 30$ (`card_exooVertex`) and $(3, 1)$-regularity (`isRegularParams_exooGraph`), and explicitly determines its automorphism group via the commuting generators `exooRot` and `exooSwap` (`exooRot_pow_ten`, `exooSwap_sq`, `exooRot_trans_exooSwap`), establishing the group isomorphism `exooAutEquiv : Multiplicative (ZMod 2 × ZMod 10) ≃* exooGraph.Iso exooGraph` with generator images `exooAutEquiv_ofAdd_one_zero` and `exooAutEquiv_ofAdd_zero_one` and cardinality `20` (`card_exooAut`).
5. **Theorem 2 — Girth $6$, optimality $f(3, 1, 6) = 30$, and source discrepancy witnesses** (`Cage316.lean`): proves `exooGraph.mixedEgirth = 6` (`mixedEgirth_exooGraph`) and `exooGraph.mixedGirth = 6` (`mixedGirth_exooGraph`) by symmetry reduction to two base vertices and finite exclusion of cycles of length $3, 4, 5$, establishes `IsRZG exooGraph 3 1 6` (`isRZG_exooGraph`), proves Theorem 2 (`mixedCageOrder_three_one_six`, `exooGraph_isMixedCage`), and supplies formal witnesses for the source discrepancies (`not_isRZG_literalExooGraph`, `antipodal_of_digon_zero_of_six_le_mixedEgirth`, `exooGraph_satisfies_antipodal_hyps`, `k33_diameter_two_lt_mooreBoundOdd`, `not_eq_one_ge_bound`).

### Notes on Unbundled Auxiliary Source Items

- **External figure and matrix file**: the staged source bundle (`arXiv:2206.07153`) contains `note.tex` (`arXiv:2206.07153v1`, `2022-06-14`). The external figure `notefig.png` and adjacency-matrix URL `g90.txt` (mentioned in the closing `Note`, `note.tex`, lines 161–170, for the $(6, 1, 6)$ case) are not bundled in the TeX source; the arithmetic AHM bound value `ahmBound 6 6 = 90` is proved in `Defs.lean`.
- **Figure 1 caption remark on uniqueness**: line 176 of `note.tex` refers to *"The unique smallest $(3, 1, 6)$-graph of order $30$"* in the caption of Figure 1 without stating or proving a uniqueness theorem up to graph isomorphism anywhere in the paper; uniqueness up to isomorphism is an unproved caption remark in the preprint.

## Formalization Notes

Two minor typographical discrepancies in the compiled source `note.tex` (`arXiv:2206.07153v1`) were identified, witnessed formally under standard Lean axioms, and repaired so all downstream results hold cleanly:

1. **Specification items `(a)–(e)` of `exooGraph` (`note.tex:148-154`, `arXiv:2206.07153v1`)**:
   After stating *"Each $V_i$ induces a directed $10$-cycle"* (`note.tex:137`), the enumerated list (`note.tex:148-154`) prints item `(a)` as `arc(v(0, j), v(0, j + 1))` (for layer `i = 0` only, rather than all `0 ≤ i < 3`) and lists inter-layer edges `(b)–(e)` while omitting the five antipodal chords `edge(v(0, j), v(0, j + 5))` inside $V_0$. Taking `(a)–(e)` literally gives `literalExooGraph`, in which vertices of $V_0$ have undirected degree $2$ and vertices of $V_1, V_2$ have out-degree $0$ (`Papers.arxiv_2206_07153.not_isRZG_literalExooGraph`). Moreover, `Papers.arxiv_2206_07153.antipodal_of_digon_zero_of_six_le_mixedEgirth` proves that any undirected edge within $V_0$ in a mixed graph containing the directed $10$-cycle on $V_0$ with mixed girth at least $6$ is forced to join antipodal pairs $v(0, j)$ and $v(0, j + 5)$ (otherwise a directed path of length $1$–$4$ combined with the edge yields a mixed cycle of length at most $5$; witnessed non-vacuously by `exooGraph` in `Papers.arxiv_2206_07153.exooGraph_satisfies_antipodal_hyps`). Incorporating both repairs yields `exooGraph`, attaining $(3, 1)$-regularity (`isRegularParams_exooGraph`), mixed girth $6$ (`mixedEgirth_exooGraph`), optimality $f(3, 1, 6) = 30$ (`mixedCageOrder_three_one_six`, `exooGraph_isMixedCage`), and automorphism group $\mathbb{Z}_2 \times \mathbb{Z}_{10}$ (`exooAutEquiv`).
2. **Inequality direction in Equation (1) (`note.tex:83-87`, `arXiv:2206.07153v1`)**:
   Citing Miller and Širáň (*Electron. J. Combin.* DS14, 2013) for the degree/diameter Moore bound of an $r$-regular graph of diameter $d$, Equation (1) prints $n(r, d) \ge (r(r - 1)^d - 2) / (r - 2)$ with $\ge$ rather than $\le$ (the opposite $\ge$ direction holds instead for the *girth* Moore bound $n \ge M_{\mathrm{odd}}(r, d)$ when girth is at least $2d + 1$, which Theorem 1 sums in the AHM bound). The complete bipartite graph $K_{3,3}$ is connected, $3$-regular, and has diameter $2$, yet has order $6 < 10 = (3(3 - 1)^2 - 2)/(3 - 2)$ (`Papers.arxiv_2206_07153.k33_diameter_two_lt_mooreBoundOdd`, yielding the direct disproof `Papers.arxiv_2206_07153.not_eq_one_ge_bound`). The sharp upper bound $n \le n(r, d)$ is formalized in `Papers.arxiv_2206_07153.moore_bound_degree_diameter` and `Papers.arxiv_2206_07153.moore_bound_degree_diameter_rat`, while `mul_mooreBoundOdd_eq_sub_two` and `mooreBoundOdd_rat_eq_div` link `SimpleGraph.mooreBoundOdd r d` to $(r(r - 1)^d - 2)/(r - 2)$ for all $r \ge 3$ and keep `ahmBound` well-defined for all $r \in \mathbb{N}$.

## Section-to-Module Mapping

| Paper section (`note.tex`) | Source items | Lean module | Key declarations |
| :--- | :--- | :--- | :--- |
| Section 1 (lines 56–79) | Mixed graphs, $(r, z)$-regularity, $(r, z, g)$-graph, cage, $f(r, z, g)$ | `Papers/arxiv_2206_07153/Defs.lean` (delegating to `PaperLib/Combinatorics/MixedGraph/MixedCage.lean`) | `IsRegularParams`, `IsRegularParams.inArcDegree_eq`, `isRegularParams_iff_isMixedRegular`, `IsRZG`, `ExistsRZGOrder`, `mixedCageOrder`, `IsMixedCage` |
| Section 1, Eq. (1) (lines 83–87) | Moore bound formula, repaired upper bound, and $K_{3,3}$ counterexample to `≥` | `Papers/arxiv_2206_07153/Defs.lean`, `Papers/arxiv_2206_07153/Cage316.lean` | `mul_mooreBoundOdd_eq_sub_two`, `mooreBoundOdd_rat_eq_div`, `moore_bound_degree_diameter`, `moore_bound_degree_diameter_rat`, `k33_diameter_two_lt_mooreBoundOdd`, `not_eq_one_ge_bound` |
| Section 1, Theorem 1 (lines 89–112) | AHM lower bound sum, cyclic-prism existence, and disjoint Moore-tree proof | `Papers/arxiv_2206_07153/Defs.lean`, `Papers/arxiv_2206_07153/PrismExistence.lean`, `Papers/arxiv_2206_07153/AHMBound.lean` | `ahmBound`, `exists_isRZG_one`, `ahm_bound_of_mixedGraph`, `ahm_bound_of_existsRZGOrder`, `ahm_bound` |
| Section 1, Theorem 2 (lines 116–124) | $f(3, 1, 6) = 30$ and $(3, 1, 6)$-cage | `Papers/arxiv_2206_07153/Defs.lean`, `Papers/arxiv_2206_07153/Cage316.lean` | `ahmBound_three_six`, `mixedCageOrder_three_one_six`, `exooGraph_isMixedCage` |
| Section 1 (lines 126–159) | Construction of $G$ on `Fin 3 × ZMod 10` and specification discrepancy witnesses | `Papers/arxiv_2206_07153/ExooGraph.lean`, `Papers/arxiv_2206_07153/Cage316.lean` | `exooGraph`, `isRegularParams_exooGraph`, `mixedEgirth_exooGraph`, `literalExooGraph`, `not_isRZG_literalExooGraph`, `antipodal_of_digon_zero_of_six_le_mixedEgirth`, `exooGraph_satisfies_antipodal_hyps` |
| Section 1, Note (lines 161–170) | AHM bound `90` for `(6, 1, 6)` (`g90.txt` unbundled) | `Papers/arxiv_2206_07153/Defs.lean` | `ahmBound_six_six` |
| Figure 1 caption (lines 173–183) | Commuting generators and automorphism group $\mathbb{Z}_2 \times \mathbb{Z}_{10}$ | `Papers/arxiv_2206_07153/ExooGraph.lean` | `exooRot`, `exooSwap`, `exooRot_trans_exooSwap`, `exooAutEquiv`, `card_exooAut` |

## Verification

From the repository root, build, lint, and verify axioms and module-system scoping for the paper umbrella module with:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2206_07153'
```
