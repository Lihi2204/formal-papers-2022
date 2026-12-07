# Euler Numbers and Diametral Paths in Fibonacci Cubes, Lucas Cubes and Alternate Lucas Cubes (`arXiv:2210.13849`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"Euler numbers and diametral paths in Fibonacci cubes, Lucas cubes and Alternate Lucas cubes"* by Ömer Eğecioğlu, Elif Saygı, and Zülfükar Saygı (`arXiv:2210.13849`, staged preprint dated `2022-10-25`).

## Source & Attribution

- **Title**: *Euler numbers and diametral paths in Fibonacci cubes, Lucas cubes and Alternate Lucas cubes*
- **Author(s)**: Ömer Eğecioğlu, Elif Saygı, Zülfükar Saygı
- **Source**: https://arxiv.org/abs/2210.13849 (`arXiv:2210.13849v1`, staged preprint `main.tex`, publication date `2022-10-25`; no separate version metadata file is staged)
- **Copyright**: Copyright © 2022 Ömer Eğecioğlu, Elif Saygı, Zülfükar Saygı
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/, https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: Provided without warranties (CC BY 4.0 Section 5).
- **Modifications**: AI-generated Lean 4 formalization (`Papers/arxiv_2210_13849.lean`, `Papers/arxiv_2210_13849/*.lean`, `Papers/arxiv_2210_13849/README.md`, and supporting circular alternating permutation extensions in `PaperLib.Combinatorics.AlternatingPerm.Circular`) adapted from the source preprint; no endorsement by the original authors is implied.

## Scope & Verification

All definitions, propositions, remarks, and theorems from the compiled preprint (`main.tex`, Sections 1–5) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms. All paper-specific declarations live inside `namespace Papers.arxiv_2210_13849` and build directly on the canonical `PaperLib` carriers `SimpleGraph.hypercubeGraph`, `SimpleGraph.fibonacciCube`, `SimpleGraph.lucasCube`, and `Nat.eulerZigzag`.

## Formalization Notes

None.

## Section-to-Module Mapping

| Paper Section | Source Labels / Statements | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| **Section 1** (*Introduction*) | Diameter, diametral pairs, $c(u, v; G)$, $c(u, v; Q_n) = n!$ | `Papers/arxiv_2210_13849/Defs.lean`, `Papers/arxiv_2210_13849/HypercubeGeodesics.lean` | `Papers.arxiv_2210_13849.IsDiametralPair`, `Papers.arxiv_2210_13849.diametralPairs`, `Papers.arxiv_2210_13849.shortestPathCount`, `Papers.arxiv_2210_13849.shortestPathCount_hypercubeGraph_eq_factorial` |
| **Section 2** (*Preliminaries*) | $\Gamma_n$, $\Lambda_n$, $\mathcal{L}_n$, decompositions of $Q_n, \Gamma_n, \Lambda_n, \mathcal{L}_n$ | `Papers/arxiv_2210_13849/Defs.lean`, `Papers/arxiv_2210_13849/CubeDecompositions.lean` | `SimpleGraph.fibonacciCube`, `SimpleGraph.lucasCube`, `Papers.arxiv_2210_13849.altLucasCube`, `Papers.arxiv_2210_13849.hypercubeGraphZeroIsoTopUnit`, `Papers.arxiv_2210_13849.fibonacciCubeZeroIsoTopUnit`, `Papers.arxiv_2210_13849.lucasCubeZeroIsoTopUnit`, `Papers.arxiv_2210_13849.hypercubeGraph_decomposition`, `Papers.arxiv_2210_13849.fibonacciCube_decomposition`, `Papers.arxiv_2210_13849.lucasCube_decomposition`, `Papers.arxiv_2210_13849.altLucasCube_decomposition` |
| **Section 2.1** (*Euler numbers*) | Alternating / reverse alternating permutations, André's recurrence, $\sec x + \tan x$, $E_0, \dots, E_6$ | `PaperLib.Combinatorics.AlternatingPerm.{Basic,Circular}`, `PaperLib.Combinatorics.FelPolynomial.Identities`, `Papers/arxiv_2210_13849/HypercubeGeodesics.lean` | `Nat.eulerZigzag`, `Papers.arxiv_2210_13849.card_downUpPerms_eq_eulerZigzag`, `Papers.arxiv_2210_13849.card_upDownPerms_eq_eulerZigzag`, `Papers.arxiv_2210_13849.andre_recurrence`, `Papers.arxiv_2210_13849.eulerZigzagSeries_eq_sec_add_tan`, `Papers.arxiv_2210_13849.eulerZigzag_small_values` |
| **Section 3** (*Fibonacci cubes*) | $\mathrm{diam}(\Gamma_n) = n$, `prop.Fibo.max.distance.vertices`, `theorem_cn_Fibo`, Table 1 & small checks | `Papers/arxiv_2210_13849/FibonacciCubes.lean` | `Papers.arxiv_2210_13849.diam_fibonacciCube`, `Papers.arxiv_2210_13849.fiboDiamU`, `Papers.arxiv_2210_13849.fiboDiamV`, `Papers.arxiv_2210_13849.isDiametralPair_fibonacciCube_iff`, `Papers.arxiv_2210_13849.prop_fibo_max_distance_vertices_even`, `Papers.arxiv_2210_13849.prop_fibo_max_distance_vertices_odd`, `Papers.arxiv_2210_13849.shortestPathCount_fibonacciCube`, `Papers.arxiv_2210_13849.shortestPathCount_fibonacciCube_one`..`five` |
| **Section 4** (*Lucas cubes*) | $\mathrm{diam}(\Lambda_n)$, `prop.Lucas.max.distance.vertices`, Remark 1, Kreweras circular permutations, `theorem_cn_Lucas` | `PaperLib.Combinatorics.AlternatingPerm.Circular`, `Papers/arxiv_2210_13849/LucasCubePairs.lean`, `Papers/arxiv_2210_13849/LucasCubePaths.lean` | `Papers.arxiv_2210_13849.diam_lucasCube`, `Papers.arxiv_2210_13849.lucasCubeCyclicShiftIso`, `Papers.arxiv_2210_13849.diametralPairs_lucasCube_even`, `Papers.arxiv_2210_13849.diametralPairs_lucasCube_odd`, `Papers.arxiv_2210_13849.ncard_diametralPairs_lucasCube`, `Papers.arxiv_2210_13849.ncard_diametralPairs_lucasCube_odd_ne_sub_one`, `Equiv.Perm.card_circularDownUpPerms_two_mul`, `Papers.arxiv_2210_13849.shortestPathCount_lucasCube` |
| **Section 5** (*Alternate Lucas cubes*) | $\mathrm{diam}(\mathcal{L}_n) = n - 1$, `prop.ALucas.max.distance.vertices`, `theorem_cn_ALucas` | `Papers/arxiv_2210_13849/AlternateLucasWords.lean`, `Papers/arxiv_2210_13849/AlternateLucasCubePairs.lean`, `Papers/arxiv_2210_13849/AlternateLucasCubePaths.lean` | `Papers.arxiv_2210_13849.altLucasWord`, `Papers.arxiv_2210_13849.diam_altLucasCube`, `Papers.arxiv_2210_13849.diametralPairs_altLucasCube`, `Papers.arxiv_2210_13849.ncard_diametralPairs_altLucasCube`, `Papers.arxiv_2210_13849.shortestPathCount_altLucasCube_pair1`..`pair4`, `Papers.arxiv_2210_13849.altLucasCube_four_witness` |
