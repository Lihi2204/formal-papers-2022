# Iterated Jump Graphs (`arXiv:2205.01796`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fran Herr and Legrand Jones II, *"Iterated Jump Graphs"* (`arXiv:2205.01796`), built on canonical `SimpleGraph` carriers from `Mathlib` and supporting modules in `PaperLib`.

All declarations in `Papers/arxiv_2205_01796/` live inside `namespace Papers.arxiv_2205_01796`, are completely `sorry`-free, and depend solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems. All compiled definitions, constructions, lemmas, propositions, theorems, corollaries, and figure classifications from `Paper.tex` are formalized faithfully under the paper's standing assumptions (`Paper.tex:201`: simple, finite, nonempty graphs, considered up to isolated vertices before taking `J`), with empty-vertex and isolated-vertex support boundaries also handled explicitly (`## Formalization Notes`: `None.`).

## Source & Attribution

- **Title**: *Iterated Jump Graphs*
- **Author(s)**: Fran Herr, Legrand Jones
- **Copyright**: Copyright © 2022 Fran Herr, Legrand Jones (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.01796 (`arXiv:2205.01796v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Standing assumptions and isolated vertices**: Section 2 (`Paper.tex:201`) restricts attention to finite nonempty simple graphs, identifying graphs differing only by isolated vertices prior to applying `J`. In Lean, `SimpleGraph.jumpGraphSupportIso` and `dissipationNumber_support_eq` formalize isolated-vertex invariance directly, while `SimpleGraph.nonempty_jumpGraph_iso_self_of_isEmpty` records the empty-vertex boundary case `V = Empty`.
- **Minor proof-prose display typos in the source**: Two typographical details in the paper's proof prose do not affect any compiled theorem statement (`## Formalization Notes`: `None.`): at `Paper.tex:1942`, the prose writes `(iii)` instead of `(viii)` when referring to `fig:diam2_C3`; at `Paper.tex:2015`, the final step of the displayed chain in the `C_5` edge-growth induction writes `=` in place of `\geq`.

## Module Map

### Upstream `PaperLib` Foundations

| Module | Summary |
|:--- |:--- |
| `PaperLib/Combinatorics/SimpleGraph/LineGraphIso.lean` | Connectedness of nonempty line graphs, claw–triangle exception (`L(C_3) ≃g L(S_3)` while `C_3 ≄ S_3`), Whitney's line graph isomorphism theorem (`SimpleGraph.whitney_lineGraph_iso`), injectivity away from `C_3`, and `SimpleGraph.isContained_of_isIndContained_lineGraph`. |
| `PaperLib/Combinatorics/SimpleGraph/JumpGraph.lean` | `SimpleGraph.jumpGraph` (`L(G)ᶜ`), disjoint-edge adjacency, finite degree identity, functoriality (`Copy.jumpGraph`, `IsContained.jumpGraph`, `Iso.jumpGraph`), support invariance (`jumpGraphSupportIso`), fixed points (`C_5`, `N`), and Aigner's theorem (`SimpleGraph.nonempty_jumpGraph_iso_self_iff`). |

### Paper Modules (`Papers.arxiv_2205_01796`)

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2205_01796.lean` | Root umbrella re-exporting all 11 paper modules. |
| `Papers/arxiv_2205_01796/Defs.lean` | `iteratedJumpGraph`, `Dissipates`, `dissipationNumber`, `IsQuotientGraph` (via `SimpleGraph.quotientGraph`), `IsSnippedSubgraph`, `Accumulates`, backward subgraph lemma, snipped-subgraph monotonicity, and `fig:snipped_example`. |
| `Papers/arxiv_2205_01796/UsefulGraphs.lean` | Aigner corollaries, support-restriction characterizations for `C_5` and `N`, and Section 4.2 useful `d = ⊤` graphs (`bugGraph`, `stickmanGraph`, `pendulumGraph`, `gammaGraph`, `graphIV`, `graphVIII`, `K_{2,3}`, `P_6`, `P_n`, `C_n`). |
| `Papers/arxiv_2205_01796/DissipatingGraphs.lean` | Transport along jump embeddings and exact dissipation numbers for finite graphs (`K_1`–`K_4`, `twoK2`, `threeK2`, `P_3`–`P_5`, `C_3`–`C_4`, `diamondGraph`, `hShape`, `bowtieGraph`, `c4PlusK2`), infinite families (`starGraph`, `broomGraph`, `triStarLeaves`), and diameter-case graphs. |
| `Papers/arxiv_2205_01796/DissipatingTreeExamples.lean` | Remaining Section 3 `fig:dissipating_graphs` entries (`fourK2`, `p4PlusK2`, `pawPlusK2`, `p3PlusTwoK2`, `twoP3`, `k3PlusK2`, `weirdGraph4`, `otherDiagSquareLeaf`) and the `starPlusK2 n` (`S_n + K_2`) family. |
| `Papers/arxiv_2205_01796/DiameterFourFive.lean` | Shortest-path isometric embeddings, `diam ≥ 5` (`infinite_and_accumulates_of_five_le_diam`), and `diam = 4` (`diam_four_tfae` and corollaries). |
| `Papers/arxiv_2205_01796/DiameterTwo.lean` | `IsDissipatingDiam2` family predicate (`fig:dissipate_diam2`) and full `diam = 2` dichotomy (`diam_two_dichotomy`, `diam_two_infinite_accumulates`, `diam_two_dissipates_classification`). |
| `Papers/arxiv_2205_01796/DiameterThreeFin6.lean` | Six-vertex diameter-`3` classification (`fin6_diam_three_classify`), graphs `(h)` and `(j)` from `fig:diam3-6edges`, and shared distance/reindexing helpers. |
| `Papers/arxiv_2205_01796/DiameterThreeSmall.lean` | Small-edge (`#E ≤ 6`) diameter-`3` classification (`diam_three_six_edges_classification`, `diam_three_le_six_edges_dichotomy`). |
| `Papers/arxiv_2205_01796/DiameterThree.lean` | Seven-edge diameter-`3` classification (`diam_three_seven_edges_infinite_or_broom`) and Lemma 4.5 (`diam_three_infinite_accumulates`). |
| `Papers/arxiv_2205_01796/ExplosionLemmas.lean` | Edge-count containment/strictness, `cycleGraph 5` vertex-cover avoidance, `gammaGraph` edge explosion, `\ref{Lemma: c5-P_strict_subgraph}`, and support-propagation corollaries. |
| `Papers/arxiv_2205_01796/CulminatingResults.lean` | Accumulation Theorem (`accumulation_theorem`), Exploding Graph Theorem (`exploding_graph_theorem`), and Periodicity Characterization (`iteratedJumpGraph_eq_self_tfae`, `iteratedJumpGraph_exists_iso_self_iff`, `iteratedJumpGraph_ne_self_of_ne`). |

## Source Correspondence

| Source Reference (`Paper.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Def `\ref{mypick}` (`Paper.tex:203`) & `fig:jump_ex` (`L207`) | `SimpleGraph.jumpGraph`, `dissipationNumber_c4PlusK2` |
| Lemma `\ref{Lemma: J(H)_subgraph_of_J(G)}` (`L261`) | `isIndContained_jumpGraph_of_isContained` (`IsContained.jumpGraph`) |
| Lemma `\ref{Lemma: H_subgraph_of_G}` (`L270`) | `isContained_of_isIndContained_jumpGraph` |
| Iterated jump, `Dissipates`, `d(G)` (`L280, L287`) | `iteratedJumpGraph`, `Dissipates`, `dissipationNumber` |
| Quotient & Def `\ref{defn:snipped}` (`L299, L342`) | `IsQuotientGraph`, `IsSnippedSubgraph` |
| `fig:snipped_example` (`L366`) | `figSnippedG`, `figSnippedH1`–`figSnippedH3`, `isSnippedSubgraph_figSnippedH1`–`H3` |
| Lemma `\ref{Lemma: baby}` (`L358`) | `exists_le_card_edgeFinset_quotientGraph` |
| Lemma `\ref{Lemma: H_snipped_of_G, J(H)_in_J(G)}` (`L466`) | `isContained_jumpGraph_of_isSnippedSubgraph` |
| Prop `\ref{Prop: subgraph-d-value}` (`L503`) | `dissipationNumber_le_of_isSnippedSubgraph` |
| Cor `\ref{Corollary: snipped_d=infinity}` (`L519`) | `dissipationNumber_eq_top_of_isSnippedSubgraph` |
| Sec 3 `fig:dissipating_graphs` (`L625`) | `DissipatingGraphs` and `DissipatingTreeExamples` (`dissipationNumber_*`, `dissipates_*`) |
| Thm `\ref{Theorem: C5_P_first_jump}` (`L688`) | `SimpleGraph.nonempty_jumpGraph_iso_self_iff`, `jumpGraph_iso_self_iff_of_nonempty` |
| Cor `J^k(G) = G ∀ k ≥ 0` (`L694`) | `iteratedJumpCycleFiveIso`, `iteratedJumpNetGraphIso`, `iteratedJumpGraph_iso_self_forall_iff` |
| Def `Accumulates` (`L745`) | `Accumulates`, `accumulates_iff` |
| Sec 4.2 `fig:K_2,3`–`fig:Pendulum` (`L751`) | `UsefulGraphs` (`dissipationNumber_*`, `accumulates_*`, `infinite_and_accumulates_of_isSnipped_*`) |
| Lemma `\ref{Lemma: diam>=5}` (`L946`) | `infinite_and_accumulates_of_five_le_diam`, `infinite_and_accumulates_of_five_le_ediam` |
| Lemma `\ref{Lemma: diam=4}` (`L954`) | `diam_four_tfae`, `diam_four_dissipationNumber_eq_top_iff_accumulates` |
| Lemma `\ref{Lemma: diam=3}` (`L1220`) | `diam_three_seven_edges_infinite_or_broom`, `diam_three_infinite_accumulates` |
| Lemma `\ref{Lemma: diam=2}` (`L1630`) | `diam_two_dichotomy`, `diam_two_infinite_accumulates`, `diam_two_dissipates_classification` |
| Thm `\ref{Theorem: accumulating}` (`L1952`) | `accumulation_theorem` |
| Lemma `\ref{Lemma: c5-P_strict_subgraph}` (`L1968`) | `strict_cycleFive_or_netGraph_tendsto` |
| Cor (`L2090`) | `snipped_cycleFive_or_netGraph_tendsto` |
| Thm `\ref{Theorem: Exploding graph}` (`L2098`) | `exploding_graph_theorem` |
| Thm `\ref{Theorem: J^k(G)=G}` (`L2106`) | `iteratedJumpGraph_eq_self_tfae`, `iteratedJumpGraph_exists_iso_self_iff` |
| Cor (`L2121`) | `iteratedJumpGraph_ne_self_of_ne` |

## Verification

Run the scoped build, linter, module-system check, and axiom audit from the repository root:

```bash
lake build \
  PaperLib.Combinatorics.SimpleGraph.LineGraphIso \
  PaperLib.Combinatorics.SimpleGraph.JumpGraph
lake exe runLinter --no-build \
  PaperLib.Combinatorics.SimpleGraph.LineGraphIso \
  PaperLib.Combinatorics.SimpleGraph.JumpGraph
lake exe module-system 'Papers.arxiv_2205_01796' \
  PaperLib.Combinatorics.SimpleGraph.LineGraphIso \
  PaperLib.Combinatorics.SimpleGraph.JumpGraph
lake exe axioms --module 'Papers.arxiv_2205_01796' \
  --module PaperLib.Combinatorics.SimpleGraph.LineGraphIso \
  --module PaperLib.Combinatorics.SimpleGraph.JumpGraph
```
