# Formalization of `arXiv:2211.15477v2`: *On digraphs without onion star immersions*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Łukasz Bożyk, Oscar Defrain, Karolina Okrasa, and
Michał Pilipczuk, *On digraphs without onion star immersions* (`arXiv:2211.15477v2`,
`main-onion.tex`).

## Source & Attribution

- **Title**: *On digraphs without onion star immersions*
- **Author(s)**: Łukasz Bożyk, Oscar Defrain, Karolina Okrasa, Michał Pilipczuk
- **Copyright**: Copyright © 2022 Łukasz Bożyk, Oscar Defrain, Karolina Okrasa, Michał Pilipczuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.15477 (`arXiv:2211.15477v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Carrier Design

- **Canonical `TauCeti` and `Mathlib` carriers**: Directed multidigraphs (supporting parallel and
  antiparallel arcs) are modeled directly on `TauCeti`'s canonical arrow family `Q : V → V → Type*`
  and `TauCeti.ArrowWalk Q s t`; undirected graphs in Wollan's lemma, Thomason's theorem, and
  Kővári–Sós–Turán are modeled directly on `SimpleGraph V` and `Graph α β`.
- **Reusable `PaperLib` foundations**:
  - `PaperLib.Combinatorics.Network.DirectedImmersion`: looplessness
    (`TauCeti.IsLoopless`), trails (`TauCeti.ArrowWalk.IsTrail`), strict arc order
    (`TauCeti.ArrowWalk.ArcLt`), canonical walk splitting (`prefixBefore`, `prefixThrough`,
    `suffixAfter`, `suffixFrom`, `subwalkBetween`), arrow reversal (`TauCeti.ReverseHom`,
    `TauCeti.ArrowWalk.reverse`), directed immersions (`TauCeti.IsDirectedImmersion`,
    `TauCeti.HasDirectedImmersion`), and cut-size Menger duality (`TauCeti.maxArcDisjointPaths`,
    `TauCeti.cutSize`, `TauCeti.exists_cut_cutSize_eq_maxArcDisjointPaths`,
    `TauCeti.le_maxArcDisjointPaths_iff_forall_cutSize`).
  - `PaperLib.Combinatorics.Ramsey.BipartiteRamsey`: diagonal bipartite Ramsey
    predicate and numbers (`SimpleGraph.IsBipartiteRamsey`, `SimpleGraph.bipartiteRamsey`) and
    Thomason's theorem $b(n) \le 2^n(n - 1) + 1$
    (`SimpleGraph.isBipartiteRamsey_two_pow_mul_pred_add_one`, `SimpleGraph.bipartiteRamsey_le`,
    `SimpleGraph.exists_complete_or_anticomplete_of_card_ge`).
- **Paper-specific `Papers/arxiv_2211_15477/` modules** (all declarations strictly in
  `namespace Papers.arxiv_2211_15477`):
  - `Defs.lean`: shared definitions and quantitative threshold functions (`onionHom`,
    `IsOnionTrails`, `HasOnionImmersionWith`, `OnionStarVertex`, `onionStarHom`,
    `IsWellCrossingPair`, `IsSafeCrossing`, `IsDangerousCrossing`, `singleOutAux`,
    `singleOutThird`, `singleOutBound`, `onionHarvestingBound`, `uncrossingBound`, `noCutBound`).
  - `GridCounterexample.lean`: the $k \times k$ crossing counterexample (`fig:counterex`).
  - `OnionStar.lean`: directed onions, $t$-onion stars, leaf-pair onion subgraphs (`prelim.tex:66`),
    Observation 1.1 (`obs:rich-onion`), Menger's theorem (`thm:menger`), Theorem 1.2
    (`lem:Wollan-no-cut`), Thomason's theorem (`thm:thomasen`), and Theorem 2.3 (`thm:kst`).
  - `SafeCrossing.lean`: well-crossing pairs, safe/dangerous crossings, suffix cut-point lemma,
    Claim 3.3 (`cla:same-paths`), and the sharp repaired Claim 3.4 (`cla:paths`, via pure-`ℕ`
    `Finset.powersetCard` double-counting).
  - `SingleOnion.lean`: Lemma 3.2 (`lem:single-out`, single-onion harvesting).
  - `ClaimCounterexampleDefs.lean` & `ClaimCounterexample.lean`: counterexample family refuting the
    literal untrimmed formulation of Claim 3.4 (`cla:paths`) for all $k \ge 2$ and $n \ge 1$.
  - `OnionHarvesting.lean`: Corollaries 3.5 (`cor:multiple-out`) and 3.6 (`cor:multiple-in`) and
    Lemma 3.1 (`lem:wc`, Onion Harvesting Lemma).
  - `MainTheorems.lean`: Theorem 4.1 (`lem:onion-harvesting`), Theorem 1.4
    (`thm:onion-harvesting`), Theorem 1.3 (`thm:no-cut`), and non-vacuity witnesses.

## Source-to-Lean Correspondence

| Source item | Location | Lean declaration(s) in `Papers.arxiv_2211_15477` |
| :--- | :--- | :--- |
| Directed immersion & Menger's theorem | `prelim.tex:35-50` | `exists_cut_cutSize_eq_maxArcDisjointPaths`, `le_maxArcDisjointPaths_iff_forall_cutSize` (from `TauCeti`) |
| Onion & $t$-onion star | `prelim.tex:52-67` | `onionHom`, `IsOnionTrails`, `HasOnionImmersionWith`, `OnionStarVertex`, `onionStarHom`, `onionStarHom_leaves_empty`, `hasOnionImmersionWith_onionStar_outLeaf`, `hasOnionImmersionWith_onionStar_inLeaf` |
| Observation 1.1 | `intro.tex:21-23` | `hasDirectedImmersion_onionStar_of_degree_le` |
| Theorem 1.2 — Wollan | `intro.tex:29-31` | `hasCliqueImmersion_of_isEdgeReachable_sq` |
| Crossing counterexample | `intro.tex:46-52` | `gridCounterexampleHom`, `le_maxArcDisjointPaths_gridCounterexample_src_dst`, `le_maxArcDisjointPaths_gridCounterexample_dst_src`, `not_disjoint_arrows_gridCounterexample` |
| Theorem 2.2 — Thomason | `prelim.tex:80-82` | `isBipartiteRamsey_two_pow_mul_pred_add_one`, `bipartiteRamsey_le` (from `SimpleGraph`) |
| Theorem 2.3 — Kővári–Sós–Turán | `prelim.tex:86-88` | `exists_kovari_sos_turan`, `exists_complete_bipartite_of_rel_card_gt` |
| Well-crossing pairs & safe/dangerous crossings | `wc-lemma.tex:5-24` | `IsWellCrossingPair`, `IsSafeCrossing`, `IsDangerousCrossing` |
| Claim 3.3 | `wc-lemma.tex:90-92` | `exists_wellCrossing_trimmed_safe` |
| Claim 3.4 (`\label{cla:paths}`, repaired + counterexample) | `wc-lemma.tex:135-137` | `exists_pair_trimmed_wellCrossing`, `untrimmedClaimCounterexample_refutes_claim` |
| Lemma 3.2 | `wc-lemma.tex:27-34` | `exists_onion_and_wellCrossing_of_card_eq_singleOutBound`, `exists_onion_and_wellCrossing_of_wellCrossing` |
| Corollary 3.5 | `wc-lemma.tex:186-190` | `exists_outOnions_and_wellCrossing` |
| Corollary 3.6 | `wc-lemma.tex:203-207` | `exists_inOnions_and_wellCrossing` |
| Lemma 3.1 — Onion Harvesting | `wc-lemma.tex:14-16` | `hasDirectedImmersion_onionStar_of_wellCrossing`, `exists_onionHarvesting_bound` |
| Theorem 4.1 | `proof.tex:8-17` | `onionStar_or_disjoint_subfamilies_of_card_ge`, `exists_uncrossing_bound_set` |
| Theorem 1.4 | `intro.tex:54-61` | `onionStar_or_arcDisjoint_both_ways_of_hasArcDisjointPaths`, `onionStar_or_arcDisjoint_both_ways`, `exists_onionStar_or_arcDisjoint_both_ways` |
| Theorem 1.3 | `intro.tex:35-38` | `hasDirectedImmersion_onionStar_of_le_maxArcDisjointPaths`, `exists_noCut_onionStar_bound` |

## Formalization Notes

### Case-1 repair of Claim 3.4 (`\label{cla:paths}`, `wc-lemma.tex:128-137`, `arXiv:2211.15477v2`)

1. **Source statement (`wc-lemma.tex:128-137`)**:
   Lines 128–132 define $\mathcal{S}' \subseteq \mathcal{S}$ as the untrimmed paths from which
   $\overline{\mathcal{S}}'$ originates and, for distinct $P_1, P_2 \in \mathcal{S}'$, define
   $\overline{\mathcal{Q}}'(P_1, P_2) \coloneqq \{ R(\max_{<_R}\{A(\{P_1, P_2\}) \cap A(R)\} \to) \mid R \in \mathcal{Q}' \}$.
   Claim `\label{cla:paths}` (lines 135–137) asserts that there exist distinct $P_1, P_2 \in \mathcal{S}'$
   and subfamilies $\mathcal{P}^\circ \subseteq \overline{\mathcal{S}}'$, $\mathcal{Q}^\circ \subseteq \overline{\mathcal{Q}}'(P_1, P_2)$
   of cardinality $2n$ each such that $(\mathcal{P}^\circ, \mathcal{Q}^\circ)$ is well-crossing.
2. **Mathematical explanation & counterexample**:
   Nothing in the setup prevents the post-$\overline{Q}$ suffix $P_i(e_i \to)$ of *every*
   $P_i \in \mathcal{S}'$ from intersecting *every* path $R \in \mathcal{Q}'$ strictly after (closer
   to the root $x$ along $<_R$) all crossings between $\overline{\mathcal{S}}'$ and $R$. Whenever this
   occurs, for every choice of $P_1, P_2 \in \mathcal{S}'$ and every $R \in \mathcal{Q}'$, the
   $<_R$-latest arc of $A(\{P_1, P_2\}) \cap A(R)$ lies in the post-$\overline{Q}$ suffix region,
   so the trimmed suffix $R(\max_{<_R}\{A(\{P_1, P_2\}) \cap A(R)\} \to)$ shares no arcs with any
   $\overline{P} \in \overline{\mathcal{S}}'$.
   We formalize this counterexample on the finite loopless multidigraph family
   `Papers.arxiv_2211_15477.untrimmedCounterexHom k` in `ClaimCounterexample.lean`:
   - `Papers.arxiv_2211_15477.untrimmedClaimCounterexample_disjoint_suffix`
   - `Papers.arxiv_2211_15477.untrimmedClaimCounterexample_exists_max_disjoint`
   - `Papers.arxiv_2211_15477.not_exists_trimmedOutWalk_crossing_suffix`
   - `Papers.arxiv_2211_15477.untrimmedClaimCounterexample_refutes_claim` (for all $k \ge 2$ and $n \ge 1$).
3. **Sharp repair & downstream proofs**:
   Line 144 of the paper's proof of `\label{cla:paths}` already works exclusively with
   $a(P) = \max_{<_R}\{A(P) \cap A(R)\}$ for the *trimmed* paths $P \in \overline{\mathcal{S}}'$,
   and the onion constructed in lines 173–177 uses only $\overline{P}_2$, $\overline{P}_1 e_1$, and
   subwalks of $\overline{Q}$ (all disjoint from $\mathcal{Q}' \subseteq \mathcal{Q} \setminus \{Q\}$).
   In `SafeCrossing.lean`, `Papers.arxiv_2211_15477.exists_pair_trimmed_wellCrossing` trims each
   $R \in \mathcal{Q}'$ strictly after its $<_R$-latest crossing with the trimmed paths
   $\overline{P}_1, \overline{P}_2 \in \overline{\mathcal{S}}'$, and all downstream results
   (`lem:single-out`, `cor:multiple-out`, `cor:multiple-in`, `lem:wc`, `lem:onion-harvesting`,
   `thm:onion-harvesting`, `thm:no-cut`) are proved unconditionally without extra hypotheses.

### Minor proof-precision notes (statements unchanged)

- **`wc-lemma.tex:50-52` (order of $d'$ and $e'$)**: Line 50 defines $d'$ in terms of $\overline{Q}(e' \to)$
  before line 52 defines $e'$; defining $e'$ first and then $d'$ resolves the forward reference without
  altering Case 1 of `\label{lem:single-out}`.
- **`wc-lemma.tex:95` (intersection graph in `\label{cla:same-paths}`)**: Line 91 requires
  $\mathcal{Q}' \subseteq \mathcal{Q} \setminus \{Q\}$, whereas line 95 forms the intersection graph on
  $(\overline{\mathcal{S}}, \mathcal{Q})$. Forming it on $(\overline{\mathcal{S}}, \mathcal{Q} \setminus \{Q\})$
  preserves all degree lower bounds and guarantees $Q \notin \mathcal{Q}'$ (`exists_wellCrossing_trimmed_safe`).
- **`proof.tex:12, 58` (`>` vs `≥` in `\label{lem:onion-harvesting}`)**: Line 12 states
  `\label{lem:onion-harvesting}` with strict inequalities $|\mathcal{P}| > g(t,k)$ and $|\mathcal{Q}| > g(t,k)$,
  whereas lines 20–25 prove the non-strict threshold $g(t,k) = 2^N(N - 1) + 1$ and line 58 invokes it
  with equality at step $p = 1$. `MainTheorems.lean` proves the sharper non-strict bound
  `onionStar_or_disjoint_subfamilies_of_card_ge` and deduces the strict-inequality statement
  `exists_uncrossing_bound_set` directly from it.
