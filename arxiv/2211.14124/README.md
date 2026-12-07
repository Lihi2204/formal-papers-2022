# Group Divisible Designs with Block Size Five: Direct Constructions (`arXiv:2211.14124`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Anthony D. Forbes, *Group divisible designs with block size five:
direct constructions* (`arXiv:2211.14124`, submitted 2022-11-25, source TeX header `version 2.1`),
verifying all 233 direct component-wise cyclic-shift constructions of Theorem 1.1 under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Mathematical Content

In Section 1 of the paper, a $5$-GDD of type $g_1^{u_1} \cdots g_r^{u_r}$ is defined as an ordered
triple $(V, \mathcal{G}, \mathcal{B})$ where $|V| = \sum_{i=1}^r u_i g_i$, $\mathcal{G}$ partitions
$V$ into $u_i$ groups of size $g_i$, $\mathcal{B}$ is a nonempty family of $5$-subsets of $V$, and
every pair of points from distinct groups lies in a unique block while no pair from the same group
lies in any block.

This formalization models $k$-GDDs and their type multisets directly on the canonical carriers
`BlockDesign.IsPairwiseGDD`, `BlockDesign.IsGDDOfType`, `BlockDesign.ExistsGDD`, and
`BlockDesign.gddType` in `PaperLib.Combinatorics.BlockDesign.PairwiseGroupDivisible`, and
verifies all 233 explicit residue-class interval partitions, component-wise cyclic shifts, and base
blocks from the proof of Theorem 1.1 via the certified single-family and two-family cyclic GDD
validators in `PaperLib.Combinatorics.BlockDesign.CyclicGroupDivisible`:

- **231 single-family designs**: verified via `BlockDesign.existsGDD_of_verifyCyclicGDD` and
  `BlockDesign.existsGDD_of_verifyCyclicGDD_eq`.
- **2 two-family designs** ($8^{15} 16^1$ and $12^5 8^1$): verified via
  `BlockDesign.existsGDD_of_verifyTwoFamilyCyclicGDD` using shift-invariant prefix modular
  separators (`prefixModSep 120 24` and `prefixModSep 60 12`, respectively).

Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no `sorry`s, no `native_decide`, and no external axioms.

## Section-to-Module Mapping

| Paper Section / Results | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1, Theorem 1.1 (`1^{48} 9^1` – `1^{132} 37^1`, 24 designs) | `Papers.arxiv_2211_14124.TypeOneLow` | `exists_5GDD_1_48_9_1` … `exists_5GDD_1_132_37_1`, `exists_5GDD_of_mem_typeOneLowSpecs` |
| Section 1, Theorem 1.1 (`1^{136} 25^1` – `1^{196} 45^1`, 24 designs) | `Papers.arxiv_2211_14124.TypeOneHigh` | `exists_5GDD_1_136_25_1` … `exists_5GDD_1_196_45_1`, `exists_5GDD_of_mem_typeOneHighSpecs` |
| Section 1, Theorem 1.1 (`g ∈ {2, 3, 5, 6}`, 19 designs) | `Papers.arxiv_2211_14124.TypeTwoToSix` | `exists_5GDD_2_32_14_1` … `exists_5GDD_6_16_10_1`, `exists_5GDD_of_mem_typeTwoToSixSpecs` |
| Section 1, Theorem 1.1 (`g = 8`, 23 designs; incl. two-family `8^{15} 16^1`) | `Papers.arxiv_2211_14124.TypeEight` | `exists_5GDD_8_8_12_1` … `exists_5GDD_8_28_12_1`, `exists_5GDD_of_mem_typeEightSpecs` |
| Section 1, Theorem 1.1 (`g ∈ {9, 10, 11}`, 12 designs) | `Papers.arxiv_2211_14124.TypeNineToEleven` | `exists_5GDD_9_8_1_1` … `exists_5GDD_11_20_19_1`, `exists_5GDD_of_mem_typeNineToElevenSpecs` |
| Section 1, Theorem 1.1 (`12^5 8^1` – `12^{17} 44^1`, 20 designs; incl. two-family `12^5 8^1`) | `Papers.arxiv_2211_14124.TypeTwelveLow` | `exists_5GDD_12_5_8_1` … `exists_5GDD_12_17_44_1`, `exists_5GDD_of_mem_typeTwelveLowSpecs` |
| Section 1, Theorem 1.1 (`12^{18} 8^1` – `12^{27} 4^1`, 19 designs) | `Papers.arxiv_2211_14124.TypeTwelveHigh` | `exists_5GDD_12_18_8_1` … `exists_5GDD_12_27_4_1`, `exists_5GDD_of_mem_typeTwelveHighSpecs` |
| Section 1, Theorem 1.1 (`g ∈ {13, 14, 16}`, 30 designs) | `Papers.arxiv_2211_14124.TypeThirteenToSixteen` | `exists_5GDD_13_8_17_1` … `exists_5GDD_16_17_12_1`, `exists_5GDD_of_mem_typeThirteenToSixteenSpecs` |
| Section 1, Theorem 1.1 (`g ∈ {17, 20, 21, 23, 24}`, 26 designs) | `Papers.arxiv_2211_14124.TypeSeventeenToTwentyFour` | `exists_5GDD_17_8_13_1` … `exists_5GDD_24_11_20_1`, `exists_5GDD_of_mem_typeSeventeenToTwentyFourSpecs` |
| Section 1, Theorem 1.1 (`g ∈ {25, 28, 29}`, 15 designs) | `Papers.arxiv_2211_14124.TypeTwentyFiveToTwentyNine` | `exists_5GDD_25_8_5_1` … `exists_5GDD_29_8_21_1`, `exists_5GDD_of_mem_typeTwentyFiveToTwentyNineSpecs` |
| Section 1, Theorem 1.1 (`g ≥ 32` & `1^{16} 9^5`, `1^{46} 5^3`, `4^5 8^5`, 21 designs) | `Papers.arxiv_2211_14124.TypeThirtyTwoToMixed` | `exists_5GDD_32_6_20_1` … `exists_5GDD_4_5_8_5`, `exists_5GDD_of_mem_typeThirtyTwoToMixedSpecs` |
| Section 1, Theorem 1.1 (full 233-type aggregation) | `Papers.arxiv_2211_14124.MainTheorem` | `fiveGDDTypeSpecs`, `fiveGDDTypes`, `fiveGDDTypes_length`, `fiveGDDTypes_nodup`, `exists_5GDD_of_mem_fiveGDDTypes` |
| Entrypoint | `Papers.arxiv_2211_14124` | Public re-export of all 233 design theorems and `MainTheorem` |

## Reusable Library Support

Supporting general mixed-type GDD definitions, bridges, counting characterizations, residue-class
interval partitions, shift-orbit invariants, and certified cyclic GDD validators live in:

- `PaperLib.Combinatorics.BlockDesign.PairwiseGroupDivisible`
- `PaperLib.Combinatorics.BlockDesign.ResiduePartition`
- `PaperLib.Combinatorics.BlockDesign.CyclicShiftOrbit`
- `PaperLib.Combinatorics.BlockDesign.CyclicGroupDivisible`

## Source & Attribution

- **Title**: *Group divisible designs with block size five: direct constructions*
- **Author(s)**: Anthony D. Forbes
- **Copyright**: Copyright © 2022 Anthony D. Forbes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.14124 (`arXiv:2211.14124v3`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
