# Formalising Szemerédi's Regularity Lemma and Roth's Theorem on Arithmetic Progressions (`arXiv:2207.07499`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Formalising Szemerédi's Regularity Lemma and Roth's Theorem on Arithmetic Progressions in Isabelle/HOL*
- **Author(s)**: Chelsea Edmonds, Angeliki Koutsoukou-Argyraki, Lawrence C. Paulson
- **Copyright**: Copyright © 2022 Chelsea Edmonds, Angeliki Koutsoukou-Argyraki, Lawrence C. Paulson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.07499 (`arXiv:2207.07499v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes in Lean 4 (`v4.36.0`) the mathematical definitions, intermediate lemmas, and main theorems of Chelsea Edmonds, Angeliki Koutsoukou-Argyraki, and Lawrence C. Paulson (`arXiv:2207.07499`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The development follows the paper's own proof architecture throughout:

1. **Non-equitable Szemerédi Regularity Lemma** (`Regularity.lean`, Section 2): uses non-strict `ε`-regular pairs, size-weighted mean square density (bridged to TauCeti's `SimpleGraph.weightedEnergy`) with diagonal pairs `(R, R)` included, the degenerate-safe binary partition `P2`, the Energy Boost Lemma, simultaneous refinement via `Finpartition.atomise` with the exact `k * 2 ^ (k + 1)` part bound, and the tower inequality `k * 2 ^ (k + 1) ≤ 2 ^ (2 ^ k)`.
2. **Triangle Counting and Triangle Removal Lemmas** (`TriangleRemoval.lean`, Section 3): proves the exact `(1 - 2 * ε) * (d(X, Y) - ε) * (d(X, Z) - ε) * (d(Y, Z) - ε) * |X| * |Y| * |Z|` Triangle Counting Lemma, the `1 / 6` conversion from ordered triangle triples to unordered `3`-cliques, and the Triangle Removal Lemma via Zhao's Partition–Clean–Count strategy (`IsRegularGraph`, `IsDenseGraph`, `IsDecentGraph`).
3. **Diamond-Free Lemma and Roth's Theorem** (`Roth.lean`, Section 4): proves the Ruzsa–Szemerédi Diamond-Free Lemma on `SimpleGraph.LocallyLinear` graphs, builds the tripartite graph on `Fin 3 × ZMod (2 * N + 1)` for a 3-AP-free set `A ⊆ {0, ..., N - 1}`, establishes that it is locally linear with `3 * (2 * N + 1) * |A|` edges, derives the finite form of Roth's theorem (`roth_arithmetic_progressions_aux`), and concludes the upper-asymptotic-density formulations of Roth's theorem on both `ℕ` and `ℤ`.
4. **Background and comparison results** (`Regularity.lean`, `Roth.lean`, Sections 1 and 6): proves van der Waerden's theorem unconditionally from `Mathlib.Combinatorics.HalesJewett`, proves the equitable Szemerédi Regularity Lemma (Section 6, Theorem `\ref{equitable}`) from Mathlib's `szemeredi_regularity`, and recalls the Corners Theorem from `Mathlib.Combinatorics.Additive.Corner.Roth`.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2207_07499.lean](Papers/arxiv_2207_07499/) | Top-level entrypoint re-exporting all submodules |
| [Defs.lean](Papers/arxiv_2207_07499/Defs.lean) | Upper asymptotic density (`ℤ`, `ℕ`), `progression3` and `ThreeAPFree` equivalence, `IsRegularPair`, `irregularPairs`, `IsRegularPartition`, `subsetEnergy`, `partitionPairEnergy`, `meanSquareDensity`, `binaryPartition` (`P2`), triangle predicates, cleaned-graph predicates, `LocallyLinear` equivalence |
| [Regularity.lean](Papers/arxiv_2207_07499/Regularity.lean) | Energy boundedness and monotonicity, `energy_boost`, `exists_refinement`, `le_tower_two`, `towerTwo`, `szemeredi_regularity_lemma`, `szemeredi_regularity_equitable` |
| [TriangleRemoval.lean](Papers/arxiv_2207_07499/TriangleRemoval.lean) | `regular_pair_neighbor_bound`, `all_edges_between_neighbor_sets_lower_bound`, `triangle_counting_lemma`, `card_convert_triangle_rep`, `triangle_removal_lemma` |
| [Roth.lean](Papers/arxiv_2207_07499/Roth.lean) | `diamond_free`, `rothTripartiteGraph`, `rothTripartiteGraph_locallyLinear`, `card_edgeFinset_rothTripartiteGraph`, `roth_arithmetic_progressions_aux`, `roth_arithmetic_progressions_nat`, `roth_theorem`, `van_der_waerden_theorem`, `corners_theorem`, and non-vacuity witnesses |

## Correspondence to Source (`main.tex`)

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2207_07499.*`) |
| :--- | :--- |
| Theorem 1 (van der Waerden, `main.tex:89-90`) | `van_der_waerden_theorem` |
| Definition (Upper asymptotic density, `main.tex:96-98`, `868`) | `upperAsymptoticDensity`, `upperAsymptoticDensityNat` |
| Theorem `\ref{RothTh}` (Roth, `main.tex:108-109`, `868-871`) | `roth_theorem`, `roth_arithmetic_progressions_nat` |
| Definition `\ref{def:edge-density}` (`main.tex:122-125`, `186-188`) | `SimpleGraph.edgeDensity` (Mathlib) |
| Definition `\ref{def:regular-pair}` (`main.tex:127-130`, `197-200`) | `IsRegularPair` |
| Definition `\ref{def:regular-partition}` (`main.tex:138-142`, `208-219`) | `irregularPairs`, `IsRegularPartition` |
| Energy definitions (`main.tex:227-245`) | `subsetEnergy`, `partitionPairEnergy`, `meanSquareDensity` (`meanSquareDensity_eq_weightedEnergy`) |
| Elementary lemmas (`main.tex:254-318`) | `sum_partition_le`, `mean_square_density_bounded`, `edge_density_partition`, `energy_graph_partition_half`, `energy_graph_partition_increase`, `energy_graph_partitions_increase`, `mean_square_density_increase` |
| `P2` and `energy_boost` (`main.tex:331-351`) | `binaryPartition`, `energy_boost` |
| `exists_refinement` (`main.tex:362-369`) | `exists_refinement` |
| `le_tower_2` (Fig. 1, `main.tex:406-430`) | `le_tower_two` |
| Theorem `\ref{SzemerediRegularity}` (`main.tex:144-146`, `398-402`) | `szemeredi_regularity_lemma` |
| Triangle definitions (`main.tex:518-538`) | `IsTriangle`, `triangleTriples`, `SimpleGraph.cliqueFinset 3`, `SimpleGraph.CliqueFree 3` |
| Triangle Counting Lemma (`main.tex:543-545`, `557-603`) | `regular_pair_neighbor_bound`, `all_edges_between_neighbor_sets_lower_bound`, `triangle_counting_lemma` |
| Cleaned-graph defs & conversion (`main.tex:631-657`) | `IsRegularGraph`, `IsEdgeDense`, `IsDenseGraph`, `IsDecentPair`, `IsDecentGraph`, `card_convert_triangle_rep` |
| Triangle Removal Lemma (`main.tex:610-611`, `662-670`) | `triangle_removal_lemma` |
| `unique_triangles` & Corollary `\ref{Diamond_free}` (`main.tex:692-710`) | `locallyLinear_iff_unique_triangle`, `diamond_free` |
| `progression3` & finite Roth's Theorem (`main.tex:737-860`) | `progression3`, `rothTripartiteGraph`, `rothTripartiteGraph_locallyLinear`, `card_edgeFinset_rothTripartiteGraph`, `roth_arithmetic_progressions_aux` |
| Theorem `\ref{equitable}` (`main.tex:941-943`) | `szemeredi_regularity_equitable` |
| Corners Theorem (`main.tex:965-968`) | `corners_theorem` |

## Scope and Formalization Notes

- **Historical background theorem omitted from scope**: Theorem `\ref{SzemerediTheorem}` (`main.tex:92-94`, Szemerédi's 1975 theorem for arbitrary `k`-term arithmetic progressions) is cited in Section 1 purely as historical context for Roth's theorem (`k = 3`) and is not proved in `arXiv:2207.07499`; accordingly, it is not formalized in this package.
- **Equitable Regularity Lemma vertex-count condition**: In Theorem `\ref{equitable}` (`main.tex:941-943`), `szemeredi_regularity_equitable` includes the standard condition `m₀ ≤ Fintype.card V` needed for a partition into `k ≥ m₀` nonempty parts to exist, matching Mathlib's `szemeredi_regularity`.
- **Upstream reuse**: Core graph-theoretic and combinatorial carriers are reused directly from `Mathlib` (`SimpleGraph`, `SimpleGraph.edgeDensity`, `SimpleGraph.interedges`, `SimpleGraph.cliqueFinset`, `SimpleGraph.CliqueFree`, `SimpleGraph.LocallyLinear`, `Finpartition`, `ThreeAPFree`, `szemeredi_regularity`, `Combinatorics.Line.exists_mono_in_high_dimension`, `corners_theorem_nat`) and `TauCeti` (`SimpleGraph.weightedEnergy`, `SimpleGraph.card_mul_card_mul_edgeDensity_real`, `Finpartition.splitPartition`, `Finpartition.bind_le`, `Finpartition.bind_restrict`, `Finpartition.subset_or_disjoint_of_mem_atomise`).
