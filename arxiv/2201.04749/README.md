# Formalization of `arXiv:2201.04749`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Avah Banerjee, *"An adjacency labeling scheme based on a tree-decomposition"* (`arXiv:2201.04749`), under `namespace Papers.arxiv_2201_04749`. All definitions and proofs are verified under standard Lean axioms with zero `sorry`s.

## Source & Attribution

- **Title**: *An adjacency labeling scheme based on a tree-decomposition*
- **Author(s)**: Avah Banerjee
- **Copyright**: Copyright © 2022 Avah Banerjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.04749 (`arXiv:2201.04749v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2201_04749.lean` — Top-level umbrella re-exporting all submodules.
- `Papers/arxiv_2201_04749/Defs.lean` — Adjacency labeling schemes (`AdjacencyLabelingScheme`, `HasAdjacencyLabeling`, `HasEfficientAdjacencyLabeling`), hereditary graph properties (`IsHereditary`), induced-universal graphs (`IsInducedUniversal`), bounded clique-width (`cliqueWidthFamily`), decorated binary union trees (`DecoratorOp`, `UnionTree`, `UnionTree.IsProper`), `w`-probe graphs and `F`-width (`IsProbeGraph`, `fWidth`, `probeCliqueWidthFamily`), rooted caterpillars (`IsCaterpillar`), and the recursive caterpillar hierarchy (`InLeafClass`, `InCaterpillarClass`).
- `Papers/arxiv_2201_04749/CaterpillarDecomp.lean` — Balanced caterpillar-type decomposition of rooted trees (Section 2): ancestor-closed subtrees, leaf counts, `ℒ_3 ⊆ 𝒞_0`, Lemma 7, and Theorem 2.
- `Papers/arxiv_2201_04749/UnionTree.lean` — Hereditary closure of bounded clique-width, conversion of any `k`-expression into an isomorphic proper union tree, counterexample to the literal initial-color phrasing of Lemma 9 (`diamondUnionTree`), and its sharp subtree-exit-color repair.
- `Papers/arxiv_2201_04749/SuperBush.lean` — Heavy-spine extraction, super-bush contraction preserving properness, cross-adjacency tables (`crossTable`), and balanced 3-way splitting of proper union trees (`SuperBushSplit`, `exists_superBushSplit`).
- `Papers/arxiv_2201_04749/LabelingScheme.lean` — Recursive bit-packed adjacency labeling scheme (`cliqueWidthLabelBits`), Theorem 1 (upper bound, efficiency, and matching `Ω(log n)` optimality lower bounds), Corollary 1 (`w`-probe clique-width labeling scheme), the `cw(G) ≤ k * 2^w` bound for `w`-probe `𝒞_k`-graphs, the polynomial induced-universal graph characterization, and unconditional non-degenerate joint-hypothesis witnesses.

## Upstream Declarations Used

- `Mathlib.Combinatorics.SimpleGraph.*` (`SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.Iso`, `SimpleGraph.Embedding`, `SimpleGraph.induce`, `SimpleGraph.dist`, `SimpleGraph.sum`)
- `Cslib.Foundations.Data.BitString` (`Cslib.BitString`, `Fin L → Bool`)
- `PaperLib.Combinatorics.StructuralDecomposition.CliqueWidth` (`SimpleGraph.CwExpr`, `SimpleGraph.HasCliqueWidth`, `SimpleGraph.cliqueWidth`, `SimpleGraph.HasCliqueWidth.mono`, `SimpleGraph.HasCliqueWidth.sum`, `SimpleGraph.cliqueWidth_le_iff`)
- `PaperLib.Combinatorics.SimpleGraph.RootedTree` & `RootedTreeAut` (`SimpleGraph.IsTree.uniquePath`, `SimpleGraph.IsTree.IsAncestor`, `SimpleGraph.IsTree.IsChild`, `SimpleGraph.IsTree.IsLeaf`, `SimpleGraph.IsTree.children`, `SimpleGraph.IsTree.sector`, `SimpleGraph.IsTree.sectorGraph`, `SimpleGraph.IsTree.sectorRoot`, `SimpleGraph.IsTree.isTree_sectorGraph`)

## Main Results & Source Mapping

All compiled definitions and results in `main.tex` are formalized. Remarks 8 (`main.tex:372-377`) and 10 (`main.tex:555-558`) are informal linear-time algorithmic observations without formal theorem statements; four draft blocks in `main.tex` enclosed in `\ifx false ... \fi` are uncompiled and excluded from scope.

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2201_04749` | Notes |
| :--- | :--- | :--- |
| Definition 1 (`def: labeling`, L137-141) | `AdjacencyLabelingScheme`, `HasAdjacencyLabeling`, `HasEfficientAdjacencyLabeling` | Exact `L`-bit labels over `Cslib.BitString L` with symmetric decidability. |
| Definition 2 (hereditary, L157-159) | `IsHereditary`, `isHereditary_hasCliqueWidth` | Closed under induced subgraphs (`SimpleGraph.Embedding`). |
| Definition 3 & prose (induced-universal, L160-165) | `IsInducedUniversal`, `exists_poly_inducedUniversal_of_efficient_labeling` | Efficient labeling implies polynomial-size induced-universal graphs. |
| Definition 4 (`def: clique-width`, L169-177) | `CwExpr`, `HasCliqueWidth`, `cliqueWidthFamily` | Directly reuses `PaperLib` `CwExpr` / `HasCliqueWidth`. |
| Proper union tree normal form (L179-201) | `DecoratorOp`, `UnionTree`, `UnionTree.IsProper`, `exists_properUnionTree_of_hasCliqueWidth` | Every nonempty `k`-clique-width graph admits an isomorphic proper union tree. |
| Definition 5 (`def: f width`, L210-224) | `IsProbeGraph`, `fWidth`, `probeCliqueWidthFamily`, `IsProbeGraph.hasCliqueWidth_mul_two_pow` | Includes the prose bound `cw(G) ≤ k * 2^w` (`main.tex:223`). |
| Theorem 1 (`thm: clique width tree`, L234-237) | `exists_adjacencyLabeling_cliqueWidth`, `cliqueWidthLabelBits_le_three_mul_log`, `cliqueWidthLabelBits_le_three_mul_log_k_log`, `isEfficient_cliqueWidthFamily`, `adjacencyLabeling_cliqueWidth_lower_bound`, `adjacencyLabeling_cliqueWidth_log_lower_bound` | Proves both the `O(k log k log n)`-bit upper bound (specifically `≤ 3 k log₂ n` and `≤ 3 k log₂ k log₂ n` for all `k ≥ 1`, `n ≥ 1`) and the matching `Ω(log n)` optimality lower bound (`(n/2)! ≤ 2^(n*L)` and `(1/15) log₂ n ≤ L` for `k ≥ 2`, `n ≥ 16`). |
| Corollary 1 (L241-244) | `probe_adj_iff`, `exists_adjacencyLabeling_probe_cliqueWidth`, `probeCliqueWidthLabelBits_bound` | `cliqueWidthLabelBits k n + w ≤ 3 k log₂ k log₂ n + w` bits for `w`-probe `𝒞_k`-graphs. |
| Definition 6 & `ℒ_n`, `𝒞_p` (L285-333) | `NoUnaryNonRoot`, `InLeafClass`, `IsCaterpillar`, `InCaterpillarClass`, `isCaterpillar_of_numLeaves_le_three` | Includes `ℒ_3 ⊆ 𝒞_0` (`main.tex:304`) and strictness witness `witness_nonCaterpillar_inCaterpillarClass` (`ℒ_4 ⊈ 𝒞_0`). |
| Lemma 7 (`lmm: cater`, L339-364) | `exists_rPath_components_leaves_le_half` | Every rooted tree with `n ≥ 1` leaves has a root-to-leaf path whose off-path components each have `≤ ⌊n / 2⌋` leaves. |
| Theorem 2 (`thm: cater`, L334-370) | `inCaterpillarClass_log2_of_numLeaves_le`, `inCaterpillarClass_of_inLeafClass` | `ℒ_n ⊆ 𝒞_p` for `p = ⌊log₂ n⌋` (for every `n ≥ 1`). |
| Lemma 9 (`lmm: node encoding`, L419-444) | `not_node_encoding_from_initial_labels` (counterexample), `node_encoding_of_subtree_exit_label` (repair), `crossTable`, `crossTable_eq_adjBool`, `exists_superBushSplit` | Repaired local encoding using subtree-exit colors; see `## Formalization Notes`. |
| Non-degenerate witnesses | `witness_probe_cliqueWidth`, `witness_nonCaterpillar_inCaterpillarClass`, `isProper_diamondUnionTree`, `cliqueWidth_diamondUnionTree` | Confirm joint satisfiability on concrete non-trivial graphs and trees. |

## Formalization Notes

- **Lemma 9 (`main.tex:419-444`, `arXiv:2201.04749`)**:
  The statement of Lemma 9 asserts that for a proper union tree $T$ of a clique-width-$k$ graph $G$ and an internal node $x$ with children $y$ and $z$, adjacency between $u \in T_y$ and $v \in T_z$ can be determined from $x$, the initial labels $c_0(u)$ and $c_0(v)$, and $O(k \log k)$ bits of information stored at $u$; the proof (`main.tex:442`) remarks that knowing $v$'s initial color $c_0(v)$ suffices to compute $v$'s color entering $x$.

  In a proper union tree, however, two distinct leaves $v_1, v_2$ in the sibling subtree $T_z$ may share the same initial color $c_0(v_1) = c_0(v_2)$ while traversing different relabeling paths inside $T_z$, causing them to enter $x$ with different colors and opposite adjacencies to the same leaf $u \in T_y$.
  - **Compiling counterexample**: `Papers.arxiv_2201_04749.not_node_encoding_from_initial_labels` proves under standard Lean axioms that on the 4-vertex diamond graph $K_4 - e$ represented by the proper width-$2$ union tree `Papers.arxiv_2201_04749.diamondUnionTree` (verified proper by `isProper_diamondUnionTree` and of exact clique-width $2$ by `cliqueWidth_diamondUnionTree`), no function $f : \mathrm{Fin}\ 2 \to \mathrm{Bool}$ of the initial color $c_0(v)$ alone—even allowing arbitrary information depending on $u$ and $x$—can decide adjacency between the left leaf and leaves in the right subtree.
  - **Sharp repair and downstream recovery**: `Papers.arxiv_2201_04749.node_encoding_of_subtree_exit_label` proves that for any node $w$ in $T_z$, a $k$-bit table stored at $u$ (recording which exit colors of $T_w$ are joined to $u$'s color along the path from $x$ to the root) decides adjacency between $u$ and every leaf $v \in T_w$ from $v$'s subtree-exit color $T_w.\mathrm{color}(v)$ (which equals $c_0(v)$ whenever $T_w$ is a single leaf). In the recursive labeling scheme (`SuperBush.lean` and `LabelingScheme.lean`), each vertex stores its exit color in its current contracted block along with the $k$-bit cross-adjacency table `crossTable` (`crossTable_eq_adjBool`) against the heavy-spine side, proving Theorem 1 and Corollary 1 unconditionally within the claimed $O(k \log k \log n)$ and $O(k \log k \log n + w)$ bit bounds.
