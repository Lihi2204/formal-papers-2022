# Formalization: *Further Collapses in TFNP* (`lipics-ccc-2022-33`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.CCC.2022.33`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"Further Collapses in TFNP"* by Mika Göös, Alexandros Hollender, Siddhartha Jain, Gilbert Maystre, William Pires, Robert Robere, and Ran Tao (37th Computational Complexity Conference, CCC 2022, LIPIcs, Article No. 33, pp. 33:1–33:15).

## Source & Attribution

- **Title**: *Further Collapses in TFNP*
- **Author(s)**: Mika Göös, Alexandros Hollender, Siddhartha Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao
- **Copyright**: Copyright © Mika Göös, Alexandros Hollender, Siddhartha Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao (retained under CC BY 4.0).
- **Source**: `lipics-ccc-2022-33`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.33; LIPIcs CCC 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

Every compiled definition, remark, lemma, equation, theorem, and Section 6 extension from `main.tex` is formalized in `namespace Papers.lipics_ccc_2022_33`:

| Paper Item | Description | Lean Declaration(s) |
|---|---|---|
| Section 1 (`A ⋏ B`) | Meet of two search problems | `Papers.lipics_ccc_2022_33.searchMeet`, `searchMeet_mem_FNP`, `searchReducible_searchMeet`, `subset_of_searchMeet_reducible` |
| Theorem 1 | `EOPL = PLS ∩ PPAD` | `Papers.lipics_ccc_2022_33.theorem_1_eopl_eq_pls_inter_ppad` |
| Theorem 2 | `SOPL = PLS ∩ PPADS` | `Papers.lipics_ccc_2022_33.theorem_2_sopl_eq_pls_inter_ppads` |
| Equation (2) | `SoD ⋏ EoL ≤ EoPL` | `Papers.lipics_ccc_2022_33.eq_2_sod_meet_endOfLine_reducible_eoPL` |
| Equation (3) | `SoD ⋏ SoL ≤ SoPL` | `Papers.lipics_ccc_2022_33.eq_3_sod_meet_soL_reducible_soPL` (via `SinkOfLine`, `SinkOfLine_searchComplete`) |
| Definition 3 | Unified `Grid` problem and restrictions | `Papers.lipics_ccc_2022_33.GridInstance`, `GridSolution`, `IsGridSolution`, `Grid`, `SoD`, `SoPL`, `EoPL`, `InjPHP`, `BijPHP` |
| Remark 4 | `PLS`/`SOPL`/`EOPL`-completeness of `SoD`, `SoPL`, `EoPL` | `Papers.lipics_ccc_2022_33.SoD_searchComplete`, `SoPL_searchComplete`, `EoPL_searchComplete` |
| Lemma 5 | `PPADS`/`PPAD`-completeness of `INJ-PHP`, `BIJ-PHP` | `Papers.lipics_ccc_2022_33.InjPHP_searchComplete`, `BijPHP_searchComplete` |
| Section 3 | Path-pigeonhole problems `Path-INJ-PHP_f`, `Path-BIJ-PHP_f` | `Papers.lipics_ccc_2022_33.PathInjPHP`, `PathBijPHP` |
| Lemma 6 | `INJ-PHP ≤ Path-INJ-PHP_f`, `BIJ-PHP ≤ Path-BIJ-PHP_f`, `Pigeon-Circuit ≤ Path-Pigeon-Circuit_f` | `Papers.lipics_ccc_2022_33.lemma_6_injPHP`, `lemma_6_bijPHP`, `lemma_6_pigeonCircuit` |
| Lemma 7 | `SoD ⋏ INJ-PHP ≤ SoPL` | `Papers.lipics_ccc_2022_33.lemma_7_sod_meet_injPHP_reducible_soPL` |
| Section 5 | `PLS ∩ PPAD = SOPL ∩ PPAD` | `Papers.lipics_ccc_2022_33.pls_inter_ppad_eq_sopl_inter_ppad` |
| Lemma 8 | `SoPL ⋏ BIJ-PHP ≤ EoPL` | `Papers.lipics_ccc_2022_33.lemma_8_sopl_meet_bijPHP_reducible_eoPL` |
| Section 6 (Path-PHP) | `Path-INJ-PHP_f` `PPADS`-complete; `Path-BIJ-PHP_f` `PPAD`-hard | `Papers.lipics_ccc_2022_33.pathInjPHP_searchReducible_injPHP`, `PathInjPHP_searchComplete`, `PathBijPHP_searchHard` |
| Section 6 (`PPP`) | Extended `Grid` with collision bit `c`, `Pigeon-Circuit` `PPP`-complete, `CollidingGrid ∈ PPP` | `Papers.lipics_ccc_2022_33.ExtGrid`, `CollidingGrid_mem_PPP`, `PigeonCircuit_searchComplete` |
| Section 6 (`SoD` no merge) | `SoDNoMerge` is `PLS ∩ PPP`-complete | `Papers.lipics_ccc_2022_33.SoDNoMerge_mem_PLS`, `SoDNoMerge_mem_PPP`, `sod_meet_pigeonCircuit_reducible_soDNoMerge`, `SoDNoMerge_searchComplete_PLS_inter_PPP` |
| Non-degenerate witnesses | Unconditional `N ≥ 2, M ≥ 2` instances with verified solutions | `Papers.lipics_ccc_2022_33.exists_witness_SoD`, `exists_witness_SoPL`, `exists_witness_EoPL`, `exists_witness_InjPHP`, `exists_witness_BijPHP`, `exists_witness_PigeonCircuit`, `exists_witness_SoDNoMerge` |

## Module Overview

- `Papers/lipics-ccc-2022-33.lean`: Umbrella export module for the package.
- `Papers/lipics-ccc-2022-33/Defs.lean`: Core definitions (`searchMeet`, `Grid`, `ExtGrid`, and all canonical subproblems).
- `Papers/lipics-ccc-2022-33/GridBasics.lean`: Polynomial-time circuit compilation, solution encoders/decoders, `FNP` membership, totality, and meet properties.
- `Papers/lipics-ccc-2022-33/GridCompleteness.lean`: `PLS`, `SOPL`, and `EOPL` completeness of `SoD`, `SoPL`, and `EoPL` (Remark 4).
- `Papers/lipics-ccc-2022-33/PHPCompleteness.lean`: `PPADS` and `PPAD` completeness of `InjPHP` and `BijPHP` (Lemma 5).
- `Papers/lipics-ccc-2022-33/SinkOfLine.lean`: Canonical circuit `SinkOfLine` problem (`SoL`) and its `PPADS`-completeness.
- `Papers/lipics-ccc-2022-33/PathPigeonhole.lean`: Lemma 6 reductions (`INJ-PHP`, `BIJ-PHP`, `Pigeon-Circuit` to path-pigeonhole problems).
- `Papers/lipics-ccc-2022-33/PathPigeonholeSec6.lean`: Section 6 reverse reduction `Path-INJ-PHP_f ≤ INJ-PHP`, `PPADS`-completeness, and `PPAD`-hardness.
- `Papers/lipics-ccc-2022-33/EOPLCollapseDefs.lean` & `EOPLCollapse.lean`: Lemma 8 (`SoPL ⋏ BIJ-PHP ≤ EoPL`).
- `Papers/lipics-ccc-2022-33/SOPLCollapseDefs.lean` & `SOPLCollapse.lean`: Lemma 7 (`SoD ⋏ INJ-PHP ≤ SoPL`).
- `Papers/lipics-ccc-2022-33/PPPExtensionsBase.lean` & `PPPExtensions.lean`: Section 6 `PPP` and `PLS ∩ PPP` completeness proofs.
- `Papers/lipics-ccc-2022-33/Witnesses.lean`: Unconditional non-degenerate witnesses (`N ≥ 2, M ≥ 2`) for all canonical Grid problems.
- `Papers/lipics-ccc-2022-33/Main.lean`: Top-level Theorem 1, Theorem 2, Equations (2)–(3), Section 5, and Section 6 summary theorems.
