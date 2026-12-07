# Interval Colorings of Graphs — Coordinated and Unstable No-Wait Schedules

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Maria Axenovich and Michael Zheng, *"Interval colorings of graphs --
coordinated and unstable no-wait schedules"* (`arXiv:2205.05947v1`).

## Formalization Notes

All citations refer to the compiled LaTeX source
(`Interval-thickness-2022-5-12.tex`, strictly before
`\end{document}`) of Maria Axenovich and Michael Zheng, *"Interval colorings of graphs --
coordinated and unstable no-wait schedules"*, `arXiv:2205.05947v1`.

### Note

#### 1. Missing `Even d` hypothesis in Lemma `\label{F}` (`Interval-thickness-2022-5-12.tex`, lines 352 and 364–366, `arXiv:2205.05947v1`)

- **Compiled text**: Line 352 introduces the construction `${\bf F}(k, d)$` for *"positive integers
  $k, d$ where $d$ is even and $d \geq 24$"*. Two paragraphs later, Lemma `\label{F}` (lines
  364–366) omits the parity condition on $d$, stating:
  > For any positive integers $k, d$, $d \geq 24$, the graph ${\bf F} = {\bf F}(k, d)$ is interval
  > colorable and has exactly $k$ gaps, each of size at least $d$, in its spectrum.
- **Note**: In ${\bf F}(k, d)$, the base gadget is $F_0 = F(k, 3k^2 d + 1)$, which has
  $D_0 = T_0 - 25 = 3k^2 d - 24$. Whenever both $k$ and $d$ are odd (for instance $k = 1, d = 25$),
  $D_0$ is odd. As observed in Section 3.1 (line 304), the alternating vertex-$V_0$ coloring of
  $F(b, T)$ requires $D$ to be even; in fact, no interval coloring exists at all when $D$ is odd
  (`not_isIntIntervalEdgeColoring_sevastianovF_of_odd` in `SevastianovRigidity.lean`). Since any
  interval coloring of ${\bf F}(k, d)$ restricts to an interval coloring of its base gadget $F_0$
  (`isIntIntervalEdgeColoring_pullback_boldF0`), ${\bf F}(k, d)$ is not interval colorable
  whenever $k$ and $d \geq 24$ are both odd.
- **Counterexample witness (`SpectralGaps.lean` / `SevastianovRigidity.lean`)**:
  - `Papers.arxiv_2205_05947.not_isIntervalColorable_sevastianovF_of_odd` proves `¬ (sevastianovF b D).IsIntervalColorable` whenever `1 ≤ b ≤ D` and `Odd D`.
  - `Papers.arxiv_2205_05947.not_isIntervalColorable_boldF_of_odd` proves `¬ (boldF k d).IsIntervalColorable` whenever `1 ≤ k`, `24 ≤ d`, `Odd k`, and `Odd d`.
  - `Papers.arxiv_2205_05947.erratum_boldF_one_twentyFive_not_isIntervalColorable` proves
    `1 ≤ 1 ∧ 24 ≤ 25 ∧ ¬ (boldF 1 25).IsIntervalColorable`.
- **Amended theorem (`SpectralGaps.lean`)**: `Papers.arxiv_2205_05947.boldF_lemma_F` proves
  Lemma `\label{F}` with the intended hypotheses `1 ≤ k`, `24 ≤ d`, and `Even d` from line 352.
  Theorem `\label{spectral-gaps}` (`exists_graph_spectral_gaps`) is unaffected because for arbitrary
  `k ≥ 1` and `d : ℕ` one selects the even parameter `d' = max 24 (2 * d)`.

### Formalization Notes (Non-Blocking Source Calculations and Clarifications)

The following minor inaccuracies and conventions appear in intermediate proof lines or construction
prose of `Interval-thickness-2022-5-12.tex` without affecting any theorem statement:

1. **Order parameter vs. block size in Theorem `\label{gamma}` (`Interval-thickness-2022-5-12.tex`,
   line 207)**: In the proof of Theorem `\label{gamma}`, the regular bipartite subgraph degree bound is
   written with the total vertex order $n$ as $q_{i,j} \geq (d_{i,j} - \varepsilon - 2(3\varepsilon)) n$,
   whereas Alon–Rödl–Ruciński is applied to a subpair of size $\ell' > (1 - \varepsilon)\ell$ inside
   parts of size $\ell = |V_1|$ (not $n$). The subsequent edge-deficit calculation on lines 233–234
   uses the intended factor $\ell' = (1 - \varepsilon)\ell$ and $(d - 7\varepsilon)(\ell(1 - \varepsilon))^2$,
   and Theorem `\label{gamma}` itself (`exists_subgraph_intervalThickness_le_and_edge_diff_le`) holds
   unconditionally.
2. **Unreferenced set `U_l` in Section 3.1 (line 270)**: Line 270 lists pairwise disjoint sets
   "$V_0, V_l, V_r, U_l, U_r,$ and $U_d$", although `U_l` is never used in the graph construction or
   proofs (`x` and `w_l` connect directly to `u` and `v', v_l`).
3. **Gap-size estimate in Section 3.2 (line 392)**: Between `{T_0 + 1}` and the first branch
   interval (`j = 1`, where `T_1 = 2dk + 1`) the gap size is
   `(T_0 + T_1 - 22 - k) - (T_0 + 1) - 1 = 2dk - k - 23 ≥ d` (since `k ≥ 1` and `d ≥ 24`), while
   between consecutive branch intervals (`j` and `j + 1`) the gap size is
   `(T_0 + T_{j+1} - 22 - k) - (T_0 + T_j - 23) - 1 = 2dk - k ≥ d`.
4. **Non-`{0}` and `k = 0` conventions**: The source implicitly treats $\mathbb{N} = \{1, 2, \dots\}$
   in Theorem `\label{spectral-gaps}` (lines 121–123) and requires `d ≥ 1` implicitly in lines 352
   and 419–421 (`d` is doubled and bounded below by `24`). In Lean (`Nat`), `exists_graph_spectral_gaps`
   proves the statement for all `k, d : ℕ` (including `k = 0` via `K₂` and `d < 24` via
   `d' = max 24 (2 * d)`).

## Source & Attribution

- **Title**: *Interval colorings of graphs—Coordinated and unstable no‐wait schedules*
- **Author(s)**: Maria Axenovich, Michael Zheng
- **Copyright**: Copyright © 2023 Maria Axenovich, Michael Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.05947 (`arXiv:2205.05947v1`); DOI: https://doi.org/10.1002/jgt.23003; Journal of Graph Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source**: `arXiv:2205.05947v1` (all compiled content strictly before `\end{document}`
  in Interval-thickness-2022-5-12.tex).
- **Discrepancies and repairs**: One compiled statement discrepancy (`Lemma \label{F}`, which omits
  the `Even d` hypothesis assumed in the construction paragraph two paragraphs earlier) and minor
  non-blocking proof-calculation/convention notes are documented with compiling counterexamples
  and adjusted formulations in `## Formalization Notes`.
- **Scope note on Theorem `\label{spectral-gaps}`**: The paper handles `k ≥ 1` and `d ≥ 1` via
  `${\bf F}(k, d')$` for an even `d' ≥ max(24, d)`; the Lean formalization (`exists_graph_spectral_gaps`)
  proves the theorem for all `k, d : ℕ`, adding the `k = 0` boundary witness `K₂` (`S(K₂) = {1}`)
  and verifying exact `d' := max 24 (2 * d)` parity/gap-size separation.

## Module Map

| Module | Paper sections & results | Key declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2205_05947/Defs.lean) | Sec 1 defs: `ℤ`-interval colorings, connected palettes, spectrum `S(G)`, gaps, `K₂` base case | `IsIntIntervalEdgeColoring`, `isIntIntervalColorable_iff_isIntervalColorable`, `mem_intervalColorableSet_iff_exists_int`, `IsSpectrumGap`, `gapsOfSizeAtLeast`, `ncard_gapsOfSizeAtLeast_example`, `exists_isProperEdgeColoring_top_fin`, `ncard_gapsOfSizeAtLeast_top_fin_two` |
| [RegularityThickness.lean](Papers/arxiv_2205_05947/RegularityThickness.lean) | Sec 1 observations, Thm `\label{basic}` (`[ACP]`), Sec 2 regularity (`\label{thm:szemeredi}`, Thm `\label{gamma}`), Sec 4 Thm `\label{reg-bound}` (`θ(n) = o(n)`) | `isIntervalColorable_of_isAcyclic`, `isIntervalColorable_of_regular_bipartite`, `not_isIntervalColorable_of_class_two`, `intervalThickness_le_arboricity_bound`, `maxIntervalThickness_acp_bounds`, `szemeredi_regularity_partition`, `alon_rodl_rucinski_regular_subgraph`, `exists_superRegular_subpair`, `exists_subgraph_intervalThickness_le_and_edge_diff_le`, `maxIntervalThickness_isLittleO` |
| [SevastianovGadget.lean](Papers/arxiv_2205_05947/SevastianovGadget.lean) | Sec 3.1 graph `F(b, T)` (`T = D + 25`), adjacency, degrees, connectedness, bipartiteness, planarity | `SevastianovVertex`, `sevastianovY`, `sevastianovF`, `pendantEdge`, `pendantColorSet`, `connected_sevastianovF`, `isBipartite_sevastianovF`, `isTopologicallyPlanar_sevastianovF`, `isWagnerPlanar_sevastianovF` |
| [SevastianovColoring.lean](Papers/arxiv_2205_05947/SevastianovColoring.lean) | Sec 3.1 explicit `ℤ`-interval coloring of `F(b, T)`, pendant permutations, shift/reflection builders | `sevastianovStdColoring`, `isIntIntervalEdgeColoring_sevastianovStdColoring`, `range_sevastianovStdColoring`, `isIntervalColorable_sevastianovF`, `sevastianovPermAuto`, `exists_type1_coloring_sevastianovF`, `exists_single_pendant_type1_coloring`, `exists_single_pendant_type2_coloring` |
| [SevastianovRigidity.lean](Papers/arxiv_2205_05947/SevastianovRigidity.lean) | Sec 3.1 extreme-neighbor Claim, Lemma `\label{s}`, Remark & `{3..40}` example, odd-`D` non-colorability | `sevastianov_extreme_neighbors_claim`, `sevastianovF_rigidity`, `sevastianov_lemma_s`, `sevastianovF_single_pendant_range_dichotomy`, `intervalColorableSet_sevastianovF`, `pendantColorSet_sevastianovF_example_three_to_forty`, `exists_sevastianovF_example_three_to_forty_both_cases`, `not_isIntervalColorable_sevastianovF_of_odd` |
| [BoldFConstruction.lean](Papers/arxiv_2205_05947/BoldFConstruction.lean) | Sec 3.2 graph `F(k, d)` gluing `F_0, F_1, ..., F_k`, embeddings, bipartiteness, restriction/gluing | `boldFD0`, `boldFT0`, `boldFDj`, `boldFTj`, `BoldFVertex`, `boldF`, `boldFGraphEmb0`, `boldFGraphEmbJ`, `connected_boldF`, `isBipartite_boldF`, `isIntIntervalEdgeColoring_pullback_boldF0`, `isIntIntervalEdgeColoring_pullback_boldFJ`, `exists_glued_boldF_coloring` |
| [SpectralGaps.lean](Papers/arxiv_2205_05947/SpectralGaps.lean) | Sec 3.2 exact spectrum `S(F(k, d))`, Lemma `\label{F}`, `(1, 25)` formalization note witness, Sec 4 Thm `\label{spectral-gaps}` | `boldFExpectedSpectrum`, `intervalColorableSet_boldF_eq`, `gapsOfSizeAtLeast_boldF_eq`, `boldF_lemma_F`, `not_isIntervalColorable_boldF_of_odd`, `erratum_boldF_one_twentyFive_not_isIntervalColorable`, `exists_boldF_spectral_gaps`, `exists_graph_spectral_gaps` |
| [../arxiv-2205.05947.lean](Papers/arxiv_2205_05947/) | Umbrella module re-exporting all submodules | Imports all seven submodules |

## Reusable Library Infrastructure

Foundational graph-theoretic definitions and results developed alongside this paper reside in
canonical `PaperLib` domain modules under standard Lean axioms:
- `PaperLib.Combinatorics.ForestArboricity.EdgeCountBound`: Dean–Hutchinson–Scheinerman
  edge-count arboricity bound `G.arboricity ≤ ⌈√(|E(G)| / 2)⌉₊`.
- `PaperLib.Combinatorics.IntervalEdgeColoring.BipartiteSmallPart`: interval colorability of
  finite bipartite graphs with one part of size at most `3`.
- `PaperLib.Combinatorics.IntervalEdgeColoring.Thickness.Basic` and
  `PaperLib.Combinatorics.IntervalEdgeColoring.Thickness.ExtremalBound`: interval thickness
  `θ(G)`, extremal function `θ(n)`, forest colorability, `θ(G) ≤ γ(G)`, and the
  Asratian–Casselgren–Petrosyan upper and lower bounds.
- `PaperLib.Combinatorics.Regularity.SuperRegular`: balanced `ε`-super-regular pairs, Diestel's
  regularity partition with garbage set `V₀`, super-regular subpair extraction, and the
  Alon–Rödl–Ruciński regular bipartite spanning subgraph lemma.
