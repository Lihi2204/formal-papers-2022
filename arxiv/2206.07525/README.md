# Homotopy and the Homomorphism Threshold of Odd Cycles (`arXiv:2206.07525v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maya Sankar, *Homotopy and the Homomorphism Threshold of Odd Cycles*,
`arXiv:2206.07525v1` (2022). Every definition, lemma, proposition, theorem, corollary, and proof in
the paper is formalized inside `namespace Papers.arxiv_2206_07525` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with open conjectures and questions stated as
`Prop` predicates.

## Formalization Notes

**Paper**: Maya Sankar, *Homotopy and the Homomorphism Threshold of Odd Cycles*, `arXiv:2206.07525v1` (`https://arxiv.org/abs/2206.07525`).

The main results of the paper — Theorem 1.1 (Section 1.1), Theorem 1.2 (Section 1.2), Theorem 1.3 (Section 1.2), Theorem 5.7 (Section 5), Corollary 5.8 (Section 5), Proposition 6.3 (Section 6), Corollary 6.4 (Section 6), and Theorem 7.3 (Section 7.2) — hold as stated (with the standard algebraic-topology nonemptiness convention made explicit in the definition of $k$-connectedness for Theorem 1.2). During formalization we recorded two boundary-case qualifications in auxiliary statements of `arXiv:2206.07525v1` and one convention clarification, together with formal counterexamples and witnesses:

1. **Upper bound $\varepsilon \le \pi$ in Proposition 5.2 (Section 5, lines 742–754 of `main.tex`, `arXiv:2206.07525v1`)**:
   - *Statement in `arXiv:2206.07525v1`*: For $n \ge 1$ and $0 < \delta < \varepsilon / 2$, if $G$ is a $\delta$-approximation to $\mathrm{BG}(n, \varepsilon)$, then $\chi(G) \ge n + 2$.
   - *Boundary issue*: The proof maps each $x \in S^n$ to a nearest vertex $\phi(x) \in V(G)$ and concludes from $d(\phi(x), -\phi(y)) < \varepsilon$ that $\phi(x)$ and $\phi(y)$ are adjacent in $G$. Because simple graphs are loopless, adjacency in $\mathrm{BG}(n, \varepsilon)$ also requires $\phi(x) \ne \phi(y)$. When $\varepsilon \le \pi$, $d(\phi(x), -\phi(x)) = \pi \not< \varepsilon$ excludes $\phi(x) = \phi(y)$ automatically; when $\varepsilon > \pi$, however, distinct adjacent vertices $x \ne y$ of $\mathrm{BG}(n, \varepsilon - 2\delta)$ can satisfy $\phi(x) = \phi(y)$.
   - *Formal counterexample and repair* (`Papers/arxiv_2206_07525/BorsukGraph.lean`): At $n = 2$, $\varepsilon = 2\pi$, $\delta = 3\pi / 4 < \varepsilon / 2$, and $V = \{e_0, -e_0\} \subseteq S^2$, every point of $S^2$ lies within geodesic angle $\pi / 2 < \delta$ of $V$, so $G = \mathrm{BG}(2, 2\pi)[V] \cong K_2$ is a $\delta$-approximation to $\mathrm{BG}(2, 2\pi)$, while $\chi(G) = 2 < n + 2 = 4$ (`Papers.arxiv_2206_07525.prop_approx_chi_counterexample_of_two_pi`). Adding $\varepsilon \le \pi$ — which holds wherever Proposition 5.2 is applied in the paper, where $\varepsilon = \pi / (2r + 1)$ — yields the full bound $\chi(G) \ge n + 2$ (`Papers.arxiv_2206_07525.isBorsukApprox_not_colorable` and `Papers.arxiv_2206_07525.isBorsukApprox_chromaticNumber_ge`).

2. **Isolated vertices in the connectedness characterization of $\lvert \mathcal{N}(G) \rvert$ (Section 6, line 936 of `main.tex`, `arXiv:2206.07525v1`)**:
   - *Statement in `arXiv:2206.07525v1`*: The neighborhood complex $\mathcal{N}(G)$ is a connected topological space if and only if $G$ is connected and non-bipartite.
   - *Boundary issue*: A nonempty subset $W \subseteq V(G)$ is a face of $\mathcal{N}(G)$ when its vertices share a common neighbor in $G$. An isolated vertex of $G$ has no neighbors, so it neither belongs to any nonempty face of $\mathcal{N}(G)$ nor witnesses any common-neighbor relation. Adding an isolated vertex to a connected non-bipartite graph therefore leaves $\lvert \mathcal{N}(G) \rvert$ up to homeomorphism unchanged while making $G$ disconnected.
   - *Formal counterexample and repair* (`Papers/arxiv_2206_07525/EdgePathComplex.lean`): For $G = K_3 \sqcup K_1$ (`Papers.arxiv_2206_07525.witnessK3DisjointK1`), the realization $\lvert \mathcal{N}(G) \rvert \cong \lvert \mathcal{N}(K_3) \rvert$ is connected even though $G$ is disconnected (`Papers.arxiv_2206_07525.connectedSpace_neighborhoodPrecomplex_witnessK3DisjointK1`). The forward implication required in Section 6 (if $G$ is connected and non-bipartite, then $\lvert \mathcal{N}(G) \rvert$ is path-connected and connected) holds unconditionally (`Papers.arxiv_2206_07525.pathConnectedSpace_neighborhoodComplex_of_connected_of_not_isBipartite` and `Papers.arxiv_2206_07525.connectedSpace_neighborhoodPrecomplex_of_connected_of_not_isBipartite`), and under the hypothesis that $G$ has no isolated vertices (`∀ v, ∃ w, G.Adj v w`), $\lvert \mathcal{N}(G) \rvert$ is connected if and only if $G$ is connected and non-bipartite (`Papers.arxiv_2206_07525.connectedSpace_neighborhoodPrecomplex_iff`).

3. **Nonemptiness in $k$-connectedness (Section 1.2, lines 205–209 of `main.tex`, `arXiv:2206.07525v1`)**:
   - *Statement in `arXiv:2206.07525v1`*: A topological space $X$ is defined to be $k$-connected if for each $\ell = 0, 1, \ldots, k$, every continuous map $S^\ell \to X$ extends continuously to $B^{\ell+1}$; Theorem 1.2 then states that if $\mathcal{N}(G)$ is $k$-connected, $\chi(G) \ge k + 3$.
   - *Convention clarification*: Because $S^\ell$ is nonempty for every $\ell \ge 0$, an empty space $X = \emptyset$ satisfies the sphere-to-ball extension property vacuously for every $k \ge 0$ (`Papers.arxiv_2206_07525.sphereExtension_vacuous_of_isEmpty`). In particular, for an edgeless graph such as $G = \overline{K_2}$ (`⊥ : SimpleGraph (Fin 2)`), $\lvert \mathcal{N}(G) \rvert$ is empty while $\chi(G) = 1 < k + 3$ (`Papers.arxiv_2206_07525.neighborhoodPrecomplex_bot_isEmpty_and_colorable`). Following standard algebraic topology convention (where $k$-connectedness for $k \ge 0$ includes $(-1)$-connectedness / nonemptiness), `Papers.arxiv_2206_07525.IsKConnected` (`Papers/arxiv_2206_07525/Lovasz.lean`) explicitly includes `Nonempty X`.

## Source & Attribution

- **Title**: *Homotopy and the Homomorphism Threshold of Odd Cycles*
- **Author(s)**: Maya Sankar
- **Copyright**: Copyright © 2022 Maya Sankar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.07525 (`arXiv:2206.07525v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Graph homomorphisms (`SimpleGraph.Hom`), walks/cycles
  (`SimpleGraph.Walk`), chromatic number (`SimpleGraph.chromaticNumber`), minimum-degree
  chromatic and homomorphism thresholds (`SimpleGraph.chromaticThreshold`,
  `SimpleGraph.homThreshold` from `PaperLib.Combinatorics.MinDegreeThreshold.Basic`), abstract
  simplicial complexes and weak geometric realizations
  (`AbstractSimplicialComplex.Realization`), Euclidean unit spheres (`Metric.sphere`), spherical
  caps and geodesic SLERP (`Metric.openSphericalCap`, `Metric.slerp`), and uniform spherical
  probability measure (`TauCeti.Probability.uniformSphereMeasure`).
- **Open conjectures and questions**: Conjecture 7.1 (`StrongMainConjecture`), Question 7.2
  (`BorsukCapThresholdQuestion`, `BorsukCapThresholdSharpQuestion`), and the cyclic fundamental
  group threshold $\delta_{\mathrm{cyc}}(H)$ of Question 7.4 (`cycThreshold`) are formalized as
  explicit predicates/definitions, together with the sharpness constructions in Section 7.
- **Boundary qualifications**: Two boundary-case qualifications in auxiliary claims (the upper
  bound $\varepsilon \le \pi$ in Proposition 5.2 and the no-isolated-vertices hypothesis in the
  backward direction of the neighborhood-complex connectedness remark in Section 6) and the
  standard `Nonempty X` requirement in $k$-connectedness (`IsKConnected` for Theorem 1.2) are
  documented with formal counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Paper Section(s) | Main Formalized Results |
|:--- |:--- |:--- |
| `Homotopy.lean` | §1, §2 | Edge multisets (`edgeMultiset`, `multisetInter`), Definition 2.1 (`HomotopicStep`, `Homotopic`, `FreeHomotopic`), Example 2.2 (`exampleGraph`, `exampleGraph_triangles_homotopic`), and Proposition 2.3 (`FreeHomotopic.endpoints_eq`, `Homotopic.length_mod_two_eq`) |
| `Invariants.lean` | §2 | $C_4$-closure (`c4Closure`), $\phi$-stable sets and $\phi$-closures (`IsPhiStable`, `phiClosure`), Definition 2.4 (`IsIntersectionInvariant`), Proposition 2.5 (`IsIntersectionInvariant.map_add`, `IsIntersectionInvariant.walkInv_eq_zero_of_length_eq_two`, `IsIntersectionInvariant.walkInv_eq_zero_of_length_eq_four`), Corollary 2.6 (`IsIntersectionInvariant.walkInv_eq_of_homotopic`), Definition 2.7 (`IsSimplyConnected`), and Proposition 2.8 (`IsSimplyConnected.walkInv_eq_of_odd`, `IsSimplyConnected.isBipartite_deleteEdges`, `IsSimplyConnected.isBipartite_deleteEdges_of_odd`) |
| `ClosureBound.lean` | §3 | Lemma 3.1 (`exists_edge_odd_cycle_chromaticNumber_le_max_c4Closure`, `exists_edge_odd_cycle_chromaticNumber_le_max_c4Closure_of_isCycle`), Lemma 3.2 (`exists_edge_odd_cycle_and_phiClosure_inv`), and Lemma 3.3 (`chromaticNumber_le_fromEdgeSet_of_isPhiStable_partition`) |
| `OddCycleEars.lean` | §4, §4.1 | Lemma 4.1 (`exists_short_odd_cycle_of_mem_c4Closure`), Definition 4.4 (`CyclePrec`), Proposition 4.6 (`length_le_add_two_mul_sdiff_of_odd_cycle`), Proposition 4.7 (`ncard_le_add_two_mul_sdiff_of_isEulerianEdgeSet`), Proposition 4.8 (`exists_isCEar_of_adj_mem_union`), and Proposition 4.9 (`exists_isCEar_of_mem_c4_disjoint`) |
| `DegenerateRadius.lean` | §4, §4.2 | Lemma 4.2 (`colorable_induce_distBall`, `chromaticNumber_induce_distBall_le`), Definition 4.10 (`IsKDegenerate`), and Lemma 4.11 (`isKDegenerate_induce_distSphere`) |
| `Lovasz.lean` | §1.2 | Topological $k$-connectedness (`IsKConnected`), bipartite poset complex (`BipartitePoset`), and Theorem 1.2 (`lovasz_chromaticNumber_ge`, `lovasz_chromaticNumber_ge_of_neighborhoodComplex`) |
| `BorsukGraph.lean` | §1.2, §5 | Borsuk graphs $\mathrm{BG}(n, \varepsilon)$ (`borsukGraph`), Definition 5.1 (`IsBorsukApproxSet`), Proposition 5.2 (`isBorsukApprox_chromaticNumber_ge`, plus counterexample `prop_approx_chi_counterexample_of_two_pi`), and Definition 5.3 (`borsukWalk`, `unflipWalk`) |
| `BorsukCap.lean` | §5 | Spherical geodesic balls and normalized cap measure (`sphericalAngleBall`, `capMeasure`), rotational invariance (`measureReal_sphericalAngleBall_eq_capMeasure`), and Proposition 5.5 (`exists_delta_isBorsukApprox_not_injOn_cycle`) |
| `PiecewiseSlerp.lean` | §5 | Complete-graph simple connectedness for $\lvert V \rvert \ne 3$ (`isSimplyConnected_top_of_card_ne_three`), piecewise geodesic SLERP paths (`piecewiseSlerp`), cross-step ladder homotopies, parity-preserving contractions, and refined unit-interval grids |
| `BorsukApprox.lean` | §5 | Proposition 5.6 (`isBorsukApprox_isSimplyConnected`) |
| `RandomBorsuk.lean` | §5 | Random $N$-antipodal-pair construction on $S^n$ with sub-Gaussian degree concentration (`exists_isBorsukApproxSet_minDegree_ge`, `exists_fin_borsukApprox_minDegree_ge`) |
| `MainTheorem.lean` | §1.2, §4, §5 | Theorem 1.3 (`mainthm_colorable`, `mainthm`), odd-cycle freeness of Borsuk graphs (`borsukGraph_cycleGraph_free`), and Theorem 5.7 (`not_exists_finite_cycleFree_hom_of_borsukApprox_seq`, `not_all_nonempty_hom_of_tendsto_borsukApprox`) |
| `HomThreshold.lean` | §1.1, §5, §7.1 | Universal inequality $\delta_\chi(H) \le \delta_{\mathrm{hom}}(H)$ (`chromaticThreshold_le_homThreshold_any`), Corollary 5.8 (`capMeasure_le_homThreshold_cycleGraph`), Theorem 1.1 (`homThreshold_cycleGraph_pos`), and Question 7.2 (`BorsukCapThresholdQuestion`, `BorsukCapThresholdSharpQuestion`) |
| `EdgePathComplex.lean` | §6 | Simplicial edge-path group (`EdgePathGroup`), isomorphism $\mathcal{E}(X, v_0) \simeq \pi_1(\lvert X \rvert, v_0)$ (`edgePathGroupMulEquiv`), Lovász's neighborhood complex (`neighborhoodPrecomplex`, `neighborhoodComplex`), and connectedness characterization (`connectedSpace_neighborhoodPrecomplex_iff`, plus witness `witnessK3DisjointK1`) |
| `FundamentalGroup.lean` | §6 | Discrete fundamental group $\pi_1(G, v_0)$ and even subgroup $\pi_1^{\mathrm{even}}(G, v_0)$ (`DiscreteFundamentalGroup`, `evenDiscreteFundamentalGroup`), Proposition 6.1 (`discreteFundamentalGroup_equiv_of_connected`), Proposition 6.2 (`isSimplyConnected_iff_subsingleton_evenDiscreteFundamentalGroup`), Proposition 6.3 (`fundamentalGroupNeighborhoodPrecomplexMulEquiv`, `fundamentalGroupNeighborhoodComplexMulEquiv`), and Corollary 6.4 (`isSimplyConnected_iff_simplyConnectedSpace_neighborhoodPrecomplex`, `isSimplyConnected_iff_subsingleton_fundamentalGroup_neighborhoodPrecomplex`) |
| `Generalizations.lean` | §7 | Conjecture 7.1 (`StrongMainConjecture`) and $K_{2r}$ sharpness (`exists_simplyConnected_chromaticNumber_eq_two_mul_witness`), cyclic discrete fundamental group (`HasCyclicFundamentalGroup`), Theorem 7.3 (`mainthm_gen`), Question 7.4 threshold $\delta_{\mathrm{cyc}}(H)$ (`cycThreshold`), and balanced $C_5$ blowups (`balancedBlowupC5`, `discreteFundamentalGroupBalancedBlowupC5MulEquiv`) |
