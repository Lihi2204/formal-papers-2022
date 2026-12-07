# Rainbow Spanning Trees in Randomly Coloured $G_{k\text{-out}}$ (`arXiv:2210.01327v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Rainbow spanning trees in randomly coloured $G_{k-out}$*
- **Author(s)**: Deepak Bal, Alan Frieze, Pawel Pralat
- **Copyright**: Copyright © 2022 Deepak Bal, Alan Frieze, Pawel Pralat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.01327 (`arXiv:2210.01327v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled definitions, constructions, lemmas, Theorem 1, and sharpness bounds ($q \le n - 2$ and $k = 1$) of `arXiv:2210.01327v2` (`Rkout.tex`). Where the preprint relies on false intermediate claims (Section 2.1 multi-subset colour monotonicity, Section 2.2 contiguity of $\Gamma_2$ with $M_1 \oplus M_2$, the multigraph bridgeless component bound in `\eqref{eq3}`, and the Section 3.3 $\Psi$-ratio bound), this formalization proves explicit counterexamples in Lean 4 and establishes repaired arguments directly.

## Module Map

- `Papers/arxiv_2210_01327.lean`: Root umbrella exporting all submodules of `Papers.arxiv_2210_01327`.
- `Papers/arxiv_2210_01327/Defs.lean`: Configuration spaces (`OutChoice`, `OutInjChoice`), multigraph realizations (`outGraph`, `outGraphInj`), uniform probability measures (`kOutProb`, `kOutInjProb`, `colouredOutProb`, `colouredOutInjProb`), equitable colourings (`equitableColor`, `colouredOutColoring`), and `Whp`.
- `Papers/arxiv_2210_01327/OutGraphProb.lean`: Edge-inclusion probabilities, coupling projections, and w.h.p. connectedness of $G_{k\text{-out}}(n)$ for $k \ge 2$ (`outGraph_connected_whp`).
- `Papers/arxiv_2210_01327/Monotonicity.lean`: Section 2.1 single-subset colour monotonicity (`prob_rainbow_single_subset_mono`), deterministic colour-merging reductions (`prob_rainbowSpanningTree_ge_of_color_map`, `prob_rainbowSpanningTree_two_ge_of_n_le_two_mul_n`, `prob_rainbowSpanningTree_ge_of_le_mul`), and counterexamples (`section2_1_case2_counterexample`, `section2_1_case1_counterexample`).
- `Papers/arxiv_2210_01327/GammaTwo.lean`: Auxiliary random $2$-regular bipartite graph $\Gamma_2(n)$ and w.h.p. cycle bound (`gamma2_componentCount_le_log_sq_whp`, Lemma ).
- `Papers/arxiv_2210_01327/DegreeMonotonicity.lean`: Sum of two random matchings $M_1 \oplus M_2$, cycle-count variance bound (`variance_totalCycleCount_uniformMeasure_le`), and non-contiguity disproving Section 2.2 (`section2_2_not_contiguous`).
- `Papers/arxiv_2210_01327/BadColorEvents.lean`: FFMS bad colour events $\mathcal{A}_\ell$ (`badColorEvent`), sufficiency of avoiding $\bigcup_{\ell = 0}^q \mathcal{A}_\ell$ (`rainbowSpanningTree_of_not_mem_badColorEvent`), and w.h.p. vanishing of $\mathcal{A}_0, \mathcal{A}_1, \mathcal{A}_2, \mathcal{A}_3, \mathcal{A}_q$.
- `Papers/arxiv_2210_01327/CyclesAndStructure.lean`: Vertex-disjoint cycle bound in $G_{k\text{-out}}(n)$ (`disjoint_cycles_bound_whp`, Lemma ).
- `Papers/arxiv_2210_01327/ExpansionSmall.lean` & `Papers/arxiv_2210_01327/Expansion.lean`: Cut expansion in $G_{k\text{-out}}(n)$ (`mZero`, `expansion_small_sets_whp`, Lemma ).
- `Papers/arxiv_2210_01327/SmallBadColors.lean`: Bridge-freeness of minimal bad-colour subgraphs (`no_bridges_of_min_badColorEvent`, Claim ), parallel-pair count bound (`parallelPairCount_le_log_whp`), repaired vertex-count bounds (`ncard_nonTrivialVerts_le_of_bridgeless`), and `\eqref{eq3}` counterexample (`section3_eq3_counterexample`).
- `Papers/arxiv_2210_01327/SmallRegime.lean`: Small bad-colour regime for $k = 2$ (`not_mem_badColorEvent_small_two_whp`) and general $k \ge 3$ (`not_mem_badColorEvent_small_general_whp`).
- `Papers/arxiv_2210_01327/MediumRegimeTwo.lean`: Medium bad-colour regime for $k = 2$ (`not_mem_badColorEvent_medium_two_whp`).
- `Papers/arxiv_2210_01327/LargeRegimeBounds.lean`, `LargeRegimeTwo.lean`, `LargeRegimeTwoMain.lean`: Analytic bounds, composition domination, geometric ratio (`sec33ConstA`, `sec33ConstB`), Section 3.3 $\Psi$-ratio counterexample (`section3_3_psi_ratio_counterexample`), and large bad-colour regime for $k = 2$ (`not_mem_badColorEvent_large_two_whp`).
- `Papers/arxiv_2210_01327/MediumRegimeGeneral.lean` & `LargeRegimeGeneral.lean`: Direct $k \ge 3$ medium and large bad-colour regimes (`not_mem_badColorEvent_medium_general_whp`, `not_mem_badColorEvent_large_general_whp`).
- `Papers/arxiv_2210_01327/Theorem1.lean`: Main Theorem 1 (`theorem1`), deterministic $q \le n - 2$ sharpness (`not_hasRainbowSpanningTree_of_le_sub_two`, `colouredOutProb_hasRST_eq_zero_of_le_sub_two`), and $k = 1$ w.h.p. disconnectedness / non-RST sharpness (`outGraph_one_connected_tendsto_zero`, `colouredOut_one_hasRST_tendsto_zero`).
- `PaperLib/Combinatorics/Graph/RainbowSpanningTreeExt.lean`: Reusable multigraph rainbow spanning tree definitions and Fenner–Frieze–McKay–Suzuki criterion (`Graph.hasRainbowSpanningTree_iff`, `Graph.hasRainbowSpanningTree_iff_fintype`).

## Formalization Notes

This note documents mathematically false statements and proof steps encountered while formalizing Deepak Bal, Alan Frieze, and Paweł Prałat, *Rainbow spanning trees in randomly coloured $G_{k-out}$* (`arXiv:2210.01327v2`, `Rkout.tex`) under its standing assumptions, together with the verified Lean 4 counterexamples and repairs used in `Papers.arxiv_2210_01327`.

1. **Section 2.1 (`Rkout.tex:264–274`): Multi-subset colour monotonicity fails.**
   - *False claim*: Section 2.1 claims that for any family of edge subsets $X_1, X_2, \dots \subseteq X$, the probability that *at least one* $X_i$ is rainbow under a uniformly random bijection from an equitable $(q+1)$-colouring is at least the corresponding probability under an equitable $q$-colouring, asserting Case 1 and Case 2 couplings directly compare completion probabilities across all subsets simultaneously.
   - *Counterexample*:
     - **Case 2** (`section2_1_case2_counterexample` in `Papers/arxiv_2210_01327/Monotonicity.lean`): Take $|X| = N = 6$, $q = 2$ (colour class sizes $(3, 3)$) versus $q + 1 = 3$ (colour class sizes $(2, 2, 2)$), and $\mathcal{X} = \{\{0, 1\}, \{2, 3\}, \{4, 5\}\}$. Any $2$-colouring of three disjoint pairs with three copies of each colour forces at least one rainbow pair (probability $1$), whereas with $3$ colours of size $2$ all three pairs can be monochromatic (probability $\le 1 - (6!)^{-1} < 1$).
     - **Case 1** (`section2_1_case1_counterexample` in `Papers/arxiv_2210_01327/Monotonicity.lean`): Take $|X| = N = 8$, $q = 3$ (class sizes $(3, 3, 2)$) versus $q + 1 = 4$ (class sizes $(2, 2, 2, 2)$), and $\mathcal{X} = \{\{0, 1\}, \{2, 3\}, \{4, 5\}, \{6, 7\}\}$. Odd colour-class sizes force a rainbow pair with probability $1$ for $q = 3$, whereas for $q + 1 = 4$ all four pairs can be monochromatic (probability $\le 1 - (8!)^{-1} < 1$).
   - *Repair*: Single-subset colour monotonicity (`prob_rainbow_single_subset_mono`) holds and is proved via elementary symmetric polynomials and Robin Hood transfers. For rainbow spanning trees with $q \ge kn$, or $k = 2$ and $n \le q \le 2n$, colour-merging maps (`prob_rainbowSpanningTree_ge_of_color_map`, `prob_rainbowSpanningTree_two_ge_of_n_le_two_mul_n`, `prob_rainbowSpanningTree_ge_of_le_mul`) yield deterministic monotone reductions; for general $q \in [n - 1, kn - 1]$, the Fenner–Frieze–McKay–Suzuki analysis is carried out directly across the whole interval.

2. **Section 2.2 (`Rkout.tex:287`): $\Gamma_2$ is not contiguous to $M_1 \oplus M_2$.**
   - *False claim*: Section 2.2 states that the random $2$-regular bipartite multigraph $\Gamma_2$ (formed from the configuration/assignment model) is contiguous to the sum $M_1 \oplus M_2$ of two independent random perfect matchings, citing Wormald's survey on simple random regular graphs.
   - *Counterexample* (`section2_2_not_contiguous` in `Papers/arxiv_2210_01327/DegreeMonotonicity.lean`): In the $2$-regular bipartite multigraph $\Gamma_2$ (`bipartite2RegProb n`), the expected number of cycles is $\frac{1}{2}\log n + O(1)$, so $\mathrm{componentCount} \le \frac{3}{4}\log n$ holds w.h.p. In the sum $M_1 \oplus M_2$ (`sumTwoMatchingsProb n`), $M_2^{-1} M_1$ is a uniformly random permutation in $S_n$ whose cycle count has expectation $H_n \ge \log(n+1)$ and variance at most $H_n$, so $\mathrm{componentCount} \le \frac{3}{4}\log n$ has probability tending to $0$. Hence neither distribution dominates the other up to any constant $C$.
   - *Repair*: Instead of deducing Theorem 1 for $k \ge 3$ from $k = 2$ by bipartite contiguity, the formalization proves the bad-colour regime bounds directly for all $k \ge 3$ and $n - 1 \le q < kn$ (`MediumRegimeGeneral.lean`, `LargeRegimeGeneral.lean`), reducing $q \ge kn$ to connectivity via `prob_rainbowSpanningTree_ge_of_le_mul`.

3. **Section 3 Preamble (`Rkout.tex:349–368`, eq. `\eqref{eq3}`): Bridgeless multigraph components can have size $2$.**
   - *False claim*: Claim  asserts that a minimal bad-colour subgraph $G_S$ has no bridges, and lines 349–368 conclude that every non-trivial component of $G_S$ has at least $3$ vertices, yielding $|T| \le \frac{3}{2}(\ell - 1)$ and $\mathcal{A}_\ell \subseteq \mathcal{B}_\ell$.
   - *Counterexample* (`section3_eq3_counterexample` in `Papers/arxiv_2210_01327/SmallBadColors.lean`): In a multigraph $G_{k\text{-out}}(n)$, parallel edges between two vertices form a $2$-vertex bridgeless component. Explicitly, for $n = 14$, $k = 2$, $q = 13$, and $\ell = 8$, there exists a connected $2$-out configuration avoiding monochromatic and $3$-colour parallel pairs and avoiding $\mathcal{A}_0, \dots, \mathcal{A}_7$, yet admitting an $8$-colour minimal witness $I$ of $\mathcal{A}_8$ whose bridgeless subgraph $G_{C_I}$ has at least $7 = q - \ell + 2$ components and $|T| = 11 > \frac{21}{2} = \frac{3}{2}(\ell - 1)$ non-trivial vertices (using $2$-vertex parallel-edge components), refuting `\eqref{eq3}` and $\mathcal{A}_\ell \subseteq \mathcal{B}_\ell$.
   - *Repair*: Using the parallel-pair count $\mathrm{parallelPairCount}(S) \le \log n$ w.h.p. (`parallelPairCount_le_log_whp`), we prove `ncard_nonTrivialVerts_le_of_bridgeless`: $|T| \le 2(\ell' - 1)$ deterministically and $2|T| \le 3(\ell' - 1) + \mathrm{parallelPairCount}(S)$ w.h.p., which suffices in `SmallRegime.lean`.

4. **Section 3.3 (`Rkout.tex:615–617`, unnumbered display for $\Psi$ ratio): $\Psi(a, n_2, \dots) / \Psi(a + 1, \dots) \le 2$ fails.**
   - *False claim*: Section 3.3 asserts that increasing the largest part $a$ by $1$ and decreasing a part $b > 1$ by $1$ satisfies
     \[
       \frac{\Psi(a, n_2, \dots, n_{i-1}, b, n_{i+1}, \dots, n_p)}{\Psi(a+1, n_2, \dots, n_{i-1}, b-1, n_{i+1}, \dots, n_p)} \le 2.
     \]
   - *Counterexample* (`section3_3_psi_ratio_counterexample` in `Papers/arxiv_2210_01327/LargeRegimeBounds.lean`): For any $a \ge 4$ and $(a, 2, 2, 2)$, moving one unit from $b = 2$ to $a$ gives $\Psi(a, 2, 2, 2) = 3! = 6$ and $\Psi(a + 1, 1, 2, 2) = 2! = 2$, so the ratio is $6 / 2 = 3 > 2$. (More generally, splitting a block of $r$ equal parts $b$ yields ratio $r > 2$ for $r \ge 3$.)
   - *Repair*: Instead of comparing single transfers term-by-term with factor $2$, `LargeRegimeBounds.lean` (`partition_sum_le`) bounds the entire weighted partition sum directly over compositions/blocks and absorbs the resulting factor into the $(m/n)$ geometric ratio, avoiding the false $\Psi$-ratio inequality.
