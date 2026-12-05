# Approximation Algorithms for Node-Weighted Steiner Problems: Digraphs with Additive Prizes and Graphs with Submodular Prizes

Lean 4 formalization of `arXiv:2211.03653` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

All problem formulations, linear programming equivalences, rounding guarantees, tree-trimming
decompositions, and approximation theorems in Sections 2, 3.1, 4, 5, 6.1, and 6.2 (Lemma 6.1,
Theorem 6.1, and Lemmas 6.2–6.4), together with Appendices A and B, are proved under standard Lean
axioms in `namespace Papers.arxiv_2211_03653`, building on reusable hypergraph, polymatroid, and
directed out-tree modules in `PaperLib`. Theorem 6.2 (`th:urst:tree-ratio`) in Section 6.2
does not hold as stated for `(Const-URST)` and is refuted under standard Lean axioms in
`Papers.arxiv_2211_03653.not_urst_tree_ratio`; its strictly dependent downstream corollaries
(Theorems 3.4 and 3.5) are therefore omitted.

## Source & Attribution

- **Title**: *Approximation algorithms for Node-weighted Steiner Problems: Digraphs with Additive Prizes and Graphs with Submodular Prizes*
- **Author(s)**: Gianlorenzo D'Angelo, Esmaeil Delfaraz
- **Copyright**: Copyright © 2022 Gianlorenzo D'Angelo, Esmaeil Delfaraz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.03653 (`arXiv:2211.03653`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Paper Modules (`Papers/arxiv_2211_03653/`)

- `Papers/arxiv_2211_03653.lean`: Top-level umbrella re-exporting all modules of the formalization.
- `Papers/arxiv_2211_03653/Defs.lean`: Section 2 problem formulations (`DSteinerTInstance`,
  `BDRATInstance`, `QDRATInstance`, `BURSTInstance`, `QURSTInstance`, `UndirRootedTree`), simple
  directed paths and node-weighted distances (`SimpleDirPath`, `nodeEdist`, `IsBoundedRootDist`,
  `IsBProper`), out-subtree merging/attachment (`merge_outSubtrees`, `attach_path_to_outSubtree`,
  `exists_outSubtree_of_paths_and_local`), and path-flow LP relaxations (`IsFeasibleDSTLP`,
  `IsFeasibleConstDRAT`, `IsFeasibleConstURST`).
- `Papers/arxiv_2211_03653/FlowEquivalence.lean`: Appendix A (`apx:lp`,
  `Appendix.tex:7-34`) equivalence between path-flow constraints `(Const1)` (`SatisfiesConst1`) and
  polynomial-size arc-flow constraints `(Const2)` (`SatisfiesConst2`) via directed cycle
  cancellation and simple-path flow decomposition (`exists_const1_iff_exists_const2`).
- `Papers/arxiv_2211_03653/DirectedSteinerTree.lean`: Section 4 and Appendix B for Node-Weighted
  Directed Steiner Tree (`D-SteinerT`): LP relaxation feasibility (`dst_tree_induces_feasible_lp`),
  geometric guessing (`dst_guess_bound`), cheap-terminal spanning (`clSpanning_cheap_terminals`,
  Lemma 4.1), frontier cardinality (`clBound_X_t`, Claim 4.1), greedy hitting-set bounds
  (`clHittingSet`, `clHittingSet_two_le`, Claim 4.2), expensive-terminal spanning
  (`clSpanning_expensive_terminals`, Lemma 4.2), the `(3 + 3ε)√n ln n`-approximation guarantee
  (`thDSteinerTree`, Theorem 3.1), boundary witnesses (`not_clHittingSet_at_one`,
  `not_clSpanning_expensive_at_card_one`), and joint non-vacuity witness (`dst_nonvacuous_fin4`).
- `Papers/arxiv_2211_03653/DirectedAdditiveTree.lean`: Section 5 for `B-DRAT` and `Q-DRAT`: LP
  relaxation validity (`lmAdditiveLPOptimality`, `qdrat_lp_le_opt`, `bdrat_opt_le_lp`, Lemma 5.1),
  frontier lower bound (`clBoundXv`, Claim 5.1), high-capacity spanning (`thSpanning_Sz`,
  Lemma 5.2), cost-prize tradeoff (`th_tree_ratio`, Theorem 5.1), directed and undirected Bateni–
  Hajiaghayi–Liaghat trimming (`coTrimmingProcess`, Lemma 5.4; `lmBateniTrimmingProcess`,
  Lemma 5.3), the `(6(1 + ε)n^{2/3} ln n, 2)` bicriteria approximation for `Q-DRAT`
  (`thDQuotaTree`, Theorem 3.3), the `(1 + ε, 96 n^{2/3} ln n / ε²)` bicriteria approximation for
  `B-DRAT` (`thMainDBudget`, Theorem 3.2), and joint non-vacuity witness (`drat_nonvacuous_fin4`).
- `Papers/arxiv_2211_03653/UndirectedSubmodularTree.lean`: Section 6 for `B-URST` and `Q-URST`:
  polymatroid tight-set closure (`lmClosedUnderIntersectionAndUnion`, Lemma 6.1), submodular flow
  LP validity (`th_undirectedLPOptimality`, `qurst_lp_le_opt`, `burst_opt_le_lp`, Theorem 6.1),
  out-tree cover extension (`lmClaimKuoExtension`, Lemma 6.4), submodular tree trimming
  (`trimmingProcess`, Lemma 6.2; `lmNewtrimmingProcess`, Lemma 6.3), standing-hypothesis witness
  (`urst_standing_hypotheses_nonvacuous`), and standard-Lean-axioms disproof (`not_urst_tree_ratio`)
  of Theorem 6.2.

### Shared `PaperLib` Modules

- `PaperLib/Combinatorics/Hypergraph/GreedyHittingSet.lean`: Deterministic greedy hitting-set
  construction (`PaperLib.Hypergraph.greedyHittingSet`) and harmonic/logarithmic cardinality bounds
  for `d`-lower-bounded set families.
- `PaperLib/Optimization/Submodular/PolymatroidTightness.lean`: Finite-union subadditivity,
  submodular cover averaging, tight-set lattice uncrossing, and lower-bounded tight polymatroid
  vector existence (`PaperLib.Submodular.exists_tight_weightedPolymatroid_vec`) built on
  `TauCeti.IsSubmodular` and `Cslib.Algorithms.Lean.Submodular.IsSubmodular`.
- `PaperLib/Combinatorics/Digraph/OutSubtree.lean`: Finite rooted out-subtrees (`OutSubtree D r`),
  shortest-distance spanning extraction, child/descendant surgery, and bidirectional bridge to
  undirected trees in `SimpleGraph V`.
- `PaperLib/Combinatorics/Digraph/OutTreeDecomposition.lean`: Node-weighted Bateni–Hajiaghayi–
  Liaghat `[θ/2, θ]` subtree partitioning (`PaperLib.Digraph.exists_bhl_partition`) and Kuo–Lin–
  Tsai `5⌊c(T)/m⌋₊` induced out-subtree covers (`PaperLib.Digraph.exists_outSubtree_cover_card_le`).

## Source-to-Lean Correspondence

| Paper Claim | Source Location (`arXiv:2211.03653`) | Lean Declaration (`Papers.arxiv_2211_03653`) |
|---|---|---|
| Theorem 3.1 (`thDSteinerTree`) | `Contribution/Summary-Contribution.tex:77`, `Contribution/DST.tex:20` | `thDSteinerTree` |
| Theorem 3.2 (`thMainDBudget`) | `Contribution/Summary-Contribution.tex:83`, `Contribution/DRAT+QDRAT.tex:248` | `thMainDBudget` |
| Theorem 3.3 (`thDQuotaTree`) | `Contribution/Summary-Contribution.tex:89`, `Contribution/DRAT+QDRAT.tex:218` | `thDQuotaTree` |
| Lemma 4.1 (`clSpanning-Cheap-Terminals`) | `Contribution/DST.tex:75` | `clSpanning_cheap_terminals` |
| Claim 4.1 (`clBound-X-t`) | `Contribution/DST.tex:105` | `clBound_X_t` |
| Claim 4.2 (`clHittingSet`) | `Contribution/DST.tex:127`, `Appendix.tex:61-94` | `clHittingSet`, `clHittingSet_two_le` (`not_clHittingSet_at_one`) |
| Lemma 4.2 (`clSpanning-Expensive-Terminals`) | `Contribution/DST.tex:92` | `clSpanning_expensive_terminals` (`not_clSpanning_expensive_at_card_one`) |
| Lemma 5.1 (`lmAdditiveLPOtimpality`) | `Contribution/DRAT+QDRAT.tex:71` | `lmAdditiveLPOptimality`, `qdrat_lp_le_opt`, `bdrat_opt_le_lp` |
| Claim 5.1 (`clBoundXv`) | `Contribution/DRAT+QDRAT.tex:127` | `clBoundXv` |
| Lemma 5.2 (`thSpanning-Sz`) | `Contribution/DRAT+QDRAT.tex:107` | `thSpanning_Sz` |
| Theorem 5.1 (`th:tree-ratio`) | `Contribution/DRAT+QDRAT.tex:93` | `th_tree_ratio` |
| Lemma 5.3 (`lmBateniTrimmingProcess`) | `Contribution/DRAT+QDRAT.tex:231` | `lmBateniTrimmingProcess` |
| Lemma 5.4 (`coTrimmingProcess`) | `Contribution/DRAT+QDRAT.tex:237` | `coTrimmingProcess` |
| Lemma 6.1 (`lmClosedUnsderIntersectionAndUnion`) | `Contribution/URST+QURST.tex:104` | `lmClosedUnderIntersectionAndUnion` |
| Theorem 6.1 (`th-UndirectedLPOtimpality`) | `Contribution/URST+QURST.tex:76` | `th_undirectedLPOptimality`, `qurst_lp_le_opt`, `burst_opt_le_lp` |
| Theorem 6.2 (`th:urst:tree-ratio`) | `Contribution/URST+QURST.tex:133` | Refuted: `not_urst_tree_ratio` (+ `urst_standing_hypotheses_nonvacuous`) |
| Lemma 6.2 (`trimmingProcess`) | `Contribution/URST+QURST.tex:176` | `trimmingProcess` |
| Lemma 6.3 (`lmNewtrimmingProcess`) | `Contribution/URST+QURST.tex:183` | `lmNewtrimmingProcess` |
| Lemma 6.4 (`lmClaimKuoExtension`) | `Contribution/URST+QURST.tex:189` | `lmClaimKuoExtension` |
| Appendix A `(Const1) ↔ (Const2)` (`apx:lp`) | `Appendix.tex:7` | `exists_const1_iff_exists_const2` |

## Refuted Key Results

- **Theorem 6.2 (`th:urst:tree-ratio`, `main.tex:172`, `arXiv:2211.03653`; Section 6.2 `Contribution/URST+QURST.tex:133`)**:
  Refuted under standard Lean axioms in `Papers.arxiv_2211_03653.not_urst_tree_ratio` (with
  standing-hypothesis witness `Papers.arxiv_2211_03653.urst_standing_hypotheses_nonvacuous`).
  Downstream results not formalized (depend on refuted Theorem 6.2): Theorem 3.4
  (`thMainUBudget`, `Contribution/Summary-Contribution.tex:97`) and Theorem 3.5
  (`thUQuotaTree`, `Contribution/Summary-Contribution.tex:103`).

## Formalization Notes

1. **Node-capacity relaxation in `(Const-URST)` and Theorem 6.2 (`main.tex:172`, `arXiv:2211.03653`; Section 6 `Contribution/URST+QURST.tex:58, 133-136, 149`)**:
   In `(Const-URST)` (`Contribution/URST+QURST.tex:58`, compiled via `main.tex:172`), the
   per-node flow-capacity constraint is relaxed by a factor of `n = |V|` to
   `∑_{P ∈ P_{r,v} : w ∈ V(P)} f^v_P ≤ n · x_w` so that Theorem 6.1
   (`Contribution/URST+QURST.tex:76-124`, `Papers.arxiv_2211_03653.th_undirectedLPOptimality`)
   can initialize `x_w ≥ 1 / n` on the optimal tree while preserving the polymatroid constraints
   `∑_{v ∈ S} x_v p({v}) ≤ p(S)`. In the proof of Theorem 6.2 (`Contribution/URST+QURST.tex:149`),
   however, scaling `x` by `√n` only bounds the capacity of a vertex `w` by `n · x_w` rather than
   `x_w`, so `√n · x` need not have unit vertex-cut capacity toward `S₁ = {v : x_v ≥ 1/√n}`. On the
   subdivided-star family `urstGraph k` (`n = 2k + 1` vertices: root of cost `1`, `k` bridge
   vertices of cost `n²` with `x = 1/n`, and `k` unit-prize leaf terminals of cost `1` with `x = 1`,
   budget `B = F = n² + 2`, and quota `Q = k`), `(x, f)` satisfies `(Const-URST)` and `B`-properness
   (`Papers.arxiv_2211_03653.urst_standing_hypotheses_nonvacuous`), yet any tree collecting
   `≥ k / 2` prize has cost `Ω(n³)` while any tree of cost `≤ F` collects prize `≤ 1 < k / (2√n)`.
   Theorem `Papers.arxiv_2211_03653.not_urst_tree_ratio` proves that no universal constant `C > 0`
   satisfies Theorem 6.2. Theorems 3.4 and 3.5 (`Contribution/Summary-Contribution.tex:97-105`,
   `Contribution/URST+QURST.tex:170, 219`) invoke Theorem 6.2 directly and are therefore omitted,
   while all valid components of Section 6 (Lemma 6.1, Theorem 6.1, and Lemmas 6.2–6.4) are proved
   in full.
2. **Single-subset boundary `N = 1` in Claim 4.2 (`Contribution/DST.tex:127-130`, `Appendix.tex:94`, `arXiv:2211.03653`)**:
   In the proof of Claim 4.2 (`Appendix.tex:94`), the inequality `(1 - d / |X|)ᵗ < 1 / N` yields
   `t = 0` when `N = 1`, where a single nonempty target subset still requires `1` hitting element
   while `N / d · ln N = 0` (`Papers.arxiv_2211_03653.not_clHittingSet_at_one`). Formalizing the
   exact telescoping bound `N / d · ln N + 1` for all `N ≥ 1`
   (`Papers.arxiv_2211_03653.clHittingSet`) together with the two-last-elements sharpening
   `N / d · ln(N / 2) + 2` for `N ≥ 2` (`Papers.arxiv_2211_03653.clHittingSet_two_le`) establishes
   the literal unmodified bound `|X'| ≤ √n ln n` of Lemma 4.2 (`Contribution/DST.tex:121`) for all
   `n ≥ 1`.
3. **Degenerate `|V| = 1` boundary in Lemma 4.2 (`Contribution/DST.tex:92-95`, `arXiv:2211.03653`)**:
   When `|V| = 1`, `ln |V| = 0` whereas any out-tree rooted at `r` with `c(r) > 0` has positive
   cost (`Papers.arxiv_2211_03653.not_clSpanning_expensive_at_card_one`). Under the standard
   nontriviality condition `2 ≤ |V|` (shared with Theorems 3.1–3.3, Theorem 5.1, and Lemma 5.2),
   `Papers.arxiv_2211_03653.clSpanning_expensive_terminals` proves the exact bound
   `c(T^{EX}) ≤ 2(1 + ε)√n ln n · c(T*)`.
