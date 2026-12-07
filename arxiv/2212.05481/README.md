# On Strong Shift Equivalence for Row-Finite Graphs and $C^*$-Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *On strong shift equivalence for row-finite graphs and $C^*$-algebras* by Kevin Aguyar Brix and Pete Gautam (`arXiv:2212.05481v1`, *Involve* **17** (2024), 293–309).

## Formalization Notes

### 1. Out-Split Boundary Convention and Subscript in Definition 5.1 and Lemma 5.2

- **Source location**: `main.tex` (`arXiv:2212.05481v1`), Section 5 (*Out-splits*), Definition 5.1 (lines 594–601) and Lemma 5.2 (line 614).
- **Note**:
  1. **Sinks vs. sources in $m(v)$ (line 594 and line 614)**: Following Raeburn's edge convention ($s_1^{-1}(v)$ denotes outgoing edges from $v$ and $r_1^{-1}(v)$ denotes incoming edges to $v$), an out-split partitions each outgoing edge fiber $s_1^{-1}(v)$ into non-empty sets $\mathcal{E}_v^1, \dots, \mathcal{E}_v^{m(v)}$. Line 594 states *"(if $v$ is a source, then $m(v) = 0$), and let $\mathcal{P}$ be the generated partition of $E_1^1$ (including $s^{-1}(v)$ for $v$ source, without partitioning)"*, and line 614 correspondingly writes *"if $m(w) = 0$, then we have an edge $\eta \in E_{21}^1$ such that $s_3(\eta) = w$ and $r_3(\eta) = \overline{w}$"* (referring back to line 594's assignment $m(v) = 0$ on sources, alongside the typo $m(v)$ for $m(w)$ in the subsequent clause). Literally taking $m(v) = 0$ on a non-sink source $v$ ($r_1^{-1}(v) = \varnothing$, $s_1^{-1}(v) \ne \varnothing$) omits $\overline{v}^i$ from $E_2^0$ even though $s_2(\overline{e}) = \overline{s_1(e)}^i$ in line 600 requires an index $i$ for every outgoing edge $e \in s_1^{-1}(v)$; conversely, taking $m(v) \ge 1$ on a non-source sink $v$ ($r_1^{-1}(v) \ne \varnothing$, $s_1^{-1}(v) = \varnothing$) asks for a partition of $s_1^{-1}(v) = \varnothing$ into non-empty sets, and splitting a source with $m(v) \ge 2$ violates Condition 4 of Definition 3.1 ($s_3^{-1}(v) = \{\eta\}$) in $E_3$.
  2. **Source vs. range subscript in $s_2$ (line 600)**: Line 600 writes $s_2(\overline{e}) = \overline{s_1(e)}^i$ and $s_2(\overline{e}^j) = \overline{s_1(e)}^i$ *"with $e \in \mathcal{E}^i_{r_1(e)}$"*. Because $\mathcal{E}_v^i$ partitions $s_1^{-1}(v)$ rather than $s_1^{-1}(r_1(e))$, the block containing $e$ is $\mathcal{E}^i_{s_1(e)}$ (which is the formula used in the proof of Lemma 5.2 on line 614).
- **Minimal example**: Consider the 2-vertex, 1-edge graph $E_1 = (\{u, v\}, \{e\}, s_1(e) = u, r_1(e) = v)$, where $u$ is a source ($r_1^{-1}(u) = \varnothing$, $s_1^{-1}(u) = \{e\}$) and $v$ is a sink ($r_1^{-1}(v) = \{e\}$, $s_1^{-1}(v) = \varnothing$). Under the intended out-split convention ($m(w) = 0 \iff s_1^{-1}(w) = \varnothing$, and $m(w) = 1$ with unpartitioned $s_1^{-1}(w)$ whenever $r_1^{-1}(w) = \varnothing$ and $s_1^{-1}(w) \ne \varnothing$), $u$ has $m(u) = 1$ (vertex $\overline{u}^1$), $v$ has $m(v) = 0$ (vertex $\overline{v}$), and the single edge $\overline{e} \in E_2^1$ has $s_2(\overline{e}) = \overline{u}^1$ and $r_2(\overline{e}) = \overline{v}$.
- **Formalization**: `OutSplit` in [`Papers/arxiv_2212_05481/OutSplits.lean`](Papers/arxiv_2212_05481/OutSplits.lean) incorporates the corrected boundary conditions (`numParts_eq_zero_iff : numParts v = 0 ↔ E₁.IsSink v`, `numParts_eq_one_of_isSource`, and `part : ∀ e : E₁.Edge, Fin (numParts (E₁.source e))`), with `literalOutSplitCounterexampleE₁` and `literalOutSplitCounterexample` formally witnessing the minimal counterexample above, under which Lemma 5.2 (`OutSplit.isElementarySSEVia`, `OutSplit.exists_weightPreserving`) and Corollary 5.3 (`triple_morita_equivalence_out_split`) hold unconditionally for all row-finite graphs.

## Source & Attribution

- **Title**: *On strong shift equivalence for row-finite graphs and C*-algebras*
- **Author(s)**: Kevin Aguyar Brix, Pete Gautam
- **Copyright**: Copyright © 2022 Kevin Aguyar Brix, Pete Gautam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.05481 (`arXiv:2212.05481v1`); DOI: https://doi.org/10.2140/involve.2024.17.293; Involve 17 (2024) 293–309
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, lemmas, theorems, corollaries, and worked graph examples from Sections 2–5 of `arXiv:2212.05481v1` are formalized in Lean 4 and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Open questions raised in Remarks 4.6 and 5.6 (characterizing strong shift equivalence and in-split equivalence via Morita equivalence or isomorphisms intertwining weighted gauge actions) are recorded in the module documentation and not assumed as axioms.

## Module Overview

- **[`Morita.lean`](Papers/arxiv_2212_05481/Morita.lean)** (Section 2, Subsection *Morita equivalence*, lines 149–157):
  - Corner Morita equivalence (`AreCornerMoritaEquivalent`) via complementary full projections $P_1, P_2 \in M(C)$ and corner $*$-isomorphisms $A_i \simeq_{\star} P_i C P_i$, equivalence with Rieffel's strong Morita equivalence (`AreCornerMoritaEquivalent.isMoritaEquivalent`), and topological simplicity invariance (`AreCornerMoritaEquivalent.isTopologicallySimple_iff`).
  - Equivariant corner Morita equivalence (`AreEquivariantCornerMoritaEquivalent`) for circle actions $\mathbb{T} \curvearrowright A_i$.
  - Diagonal-preserving corner Morita equivalence (`AreDiagonalCornerMoritaEquivalent`) and equality of $P_i \mathcal{D}(C)$ with $P_i \mathcal{D}(C) P_i$ when $P_i$ commutes with $\mathcal{D}(C)$ (`fst_image_eq_compressCLM_image_of_commute`).
- **[`TripleMorita.lean`](Papers/arxiv_2212_05481/TripleMorita.lean)** (Section 2, Subsection *Morita equivalence*, lines 158–163):
  - Triple Morita equivalence (`AreTripleMoritaEquivalent`) for triples $(A_i, \alpha_i, \mathcal{D}_i)$, $2 \times 2$ matrix linking algebras, reflexivity, symmetry, and invariance under equivariant diagonal-preserving $*$-isomorphisms (`AreTripleMoritaEquivalent.of_starAlgEquiv`).
- **[`StrongShiftEquivalence.lean`](Papers/arxiv_2212_05481/StrongShiftEquivalence.lean)** (Section 3, lines 165–333):
  - Definition 3.1 (`IsElementarySSEVia`, `AreElementarySSE`, `AreStrongShiftEquivalent`): elementary strong shift equivalence and strong shift equivalence on row-finite directed graphs possibly containing sources, with reflexivity, symmetry, and equivalence-relation properties.
  - Example 3.3 (`example32_isElementarySSEVia`): concrete 4-vertex and 5-vertex graphs with source vertices connected by a 9-vertex bipartite graph.
  - Theorem 3.4 (`morita_equivalence_sse`, `IsElementarySSEVia.areTripleMoritaEquivalent`): existence of complementary full vertex-subset projections $P_1, P_2 \in M(C^*(E_3))$, a continuous circle action $\alpha$ on $C^*(E_3)$, and equivariant diagonal-preserving $*$-isomorphisms $\pi_i : C^*(E_i) \simeq_{\star} P_i C^*(E_3) P_i$, establishing Morita equivalence of $(C^*(E_1), \gamma^{E_1}, \mathcal{D}(E_1))$ and $(C^*(E_2), \gamma^{E_2}, \mathcal{D}(E_2))$.
- **[`WeightedGaugeSSE.lean`](Papers/arxiv_2212_05481/WeightedGaugeSSE.lean)** (Section 3, lines 335–406):
  - Definition 3.5 (`IsWeightPreservingLeft`, `IsWeightPreservingRight`, `IsWeightPreserving`): weight-preserving length-2 path bijections $\theta_1, \theta_2$.
  - Lemma 3.6 (`isWeightPreserving_iff_gaugeAction`, `IsWeightPreserving.areTripleMoritaEquivalent`): equivalence between weight preservation and intertwining $\pi_i \circ \gamma_z^{E_i, f_i} = \gamma_z^{E_3, h} \circ \pi_i$ for all $z \in \mathbb{T}$, inducing Morita equivalence of the weighted triples.
  - Remark 3.7 (`isWeightPreservingRight_of_comp`) and Propositions 3.8–3.9 (`exists_weightPreserving_of_bijection_second`, `exists_weightPreserving_of_bijection_first`).
- **[`InSplits.lean`](Papers/arxiv_2212_05481/InSplits.lean)** (Section 4, lines 408–586):
  - Definition 4.1 (`InSplit`, `InSplit.IsProper`, `InSplit.graph`, `InSplit.isRowFinite_graph`): in-splits and proper in-splits.
  - Lemma 4.2 (`InSplit.isElementarySSEVia`, `InSplit.exists_weightPreserving`, `InSplit.areTripleMoritaEquivalent_weighted`): proper in-splits induce elementary strong shift equivalences and weight-preserving edge functions.
  - Theorem 4.3 (`InSplit.cstarEquiv`, `InSplit.map_diagonal_cstarEquiv`, `InSplit.cstarEquiv_weightedGaugeAction`, `gauge_action_star_iso_in_split`): explicit $*$-isomorphism $\pi : C^*(E_1) \simeq_{\star} C^*(E_2)$ preserving diagonals and intertwining $\gamma^{E_1, f}$ with $\gamma^{E_2, g}$.
  - Examples 4.4 and 4.5 (`example44_weight`, `example45_not_exists_edgeWeight_left`): weighted in-split construction and counterexample showing reverse edge-potential transfer can fail.
- **[`OutSplits.lean`](Papers/arxiv_2212_05481/OutSplits.lean)** (Section 5, lines 587–761):
  - Definition 5.1 (`OutSplit`, `OutSplit.IsProper`, `OutSplit.graph`, `OutSplit.isRowFinite_graph`, `literalOutSplitCounterexample`): out-splits and proper out-splits (see `## Formalization Notes` for boundary notation clarifications).
  - Lemma 5.2 (`OutSplit.isElementarySSEVia`, `OutSplit.exists_weightPreserving`) and Corollary 5.3 (`triple_morita_equivalence_out_split`): proper out-splits induce elementary strong shift equivalences and Morita equivalence of weighted triples $(C^*(E_1), \gamma^{E_1, f}, \mathcal{D}(E_1))$ and $(C^*(E_2), \gamma^{E_2, g}, \mathcal{D}(E_2))$.
  - Example 5.4 and Remark 5.5 (`example54_weights`, `example55Weight`, `example55_no_solution`, `example55_no_edge_bijection`): weighted out-split construction, non-existence of edge bijection, and weight-preservation obstruction to reversing edge weights.
- **`## Formalization Notes`**: Statement and notation clarifications identified during formalization.
