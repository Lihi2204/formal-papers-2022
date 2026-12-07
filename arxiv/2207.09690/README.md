# Formalization of `arXiv:2207.09690v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xianzhang Wu, Minquan Cheng, Li Chen, Congduan Li, and Zifan Shi, *Design of Coded Caching Schemes with Linear Subpacketizations Based on Injective Arc Coloring of Regular Digraphs* (`arXiv:2207.09690v1`).

## Source & Attribution

- **Title**: *Design of Coded Caching Schemes with Linear Subpacketizations Based on Injective Arc Coloring of Regular Digraphs*
- **Author(s)**: Xianzhang Wu, Minquan Cheng, Li Chen, Congduan Li, Zifan Shi
- **Copyright**: Copyright © 2022 Xianzhang Wu, Minquan Cheng, Li Chen, Congduan Li, Zifan Shi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.09690 (`arXiv:2207.09690v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem and construction in `Papers.arxiv_2207_09690` is proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and zero external theorem axioms. In particular, the cited external result Lemma 3 (strong chromatic index of unitary Cayley graphs [556]) and Lemma 4 (MDS coded placement via useless stars [24]) are proved directly from first principles.
- **Namespace**: All declarations reside inside `namespace Papers.arxiv_2207_09690`.
- **Compiled Scope**: Formalizes every compiled definition, construction, example, mathematical figure (Figures 2, 3, and 4), lemma, proposition, theorem, corollary, analytical reduction, and Tables I–IV benchmark comparison in `PDA_1_.tex` (`arXiv:2207.09690v1`). Purely prose-level remarks (such as the packet bit-length remark $(F - Z') \log_2 F$ after Lemma 4 and the schematic architecture diagram Figure 1) are contextual exposition and do not state theorems; see [Formalization Notes](#formalization-notes) for verified numerical and parameter discrepancies in Tables II–IV.

## Module Map

| Module | Source Sections | Key Formalized Content |
| :--- | :--- | :--- |
| [CodedCaching.lean](Papers/arxiv_2207_09690/CodedCaching.lean) | Section II, Section V-B | `IsPDA`, `IsFinPDA`, `IsParamPDA`, `CodedCachingScheme` (`servedUsers`, `codingGain`, `toInformationTheoryCachingScheme`), Algorithm 1 / Lemma 1 (`pdaScheme`, `lemma1_codedCaching_of_pda`), Example 1, `IsUsefulStar`, `IsUselessStar`, `IsMDSGeneratorMatrix`, `vandermondeGeneratorMatrix`, Lemma 4 (`mdsCodedCachingScheme`, `lemma4_codedCaching_of_useless_stars`, `lemma4_codedCaching_of_useless_stars_exists_prime`, `memoryRatio_mds_lt`, `subpacketization_mds_lt`). |
| [ArcColoring.lean](Papers/arxiv_2207_09690/ArcColoring.lean) | Sections III, IV, V-A | `isRegularOfDegree_toDigraph_iff`, `chromaticIndex`, `chromaticIndex_eq_toNat_simpleGraph_chromaticIndex`, `IsStrongEdgeColoring`, `strongChromaticIndex`, `natCast_strongChromaticIndex_eq_simpleGraph_strongChromaticIndex`, `IsInjectiveEdgeColoring`, `injectiveChromaticIndex`, `IsInjectiveArcColoring`, `digraphInjectiveChromaticIndex`, `mixedHammingDigraph` ($\hat{D}$), Eq. (3), Proposition 1, Example 4, Theorem 2, `uniformHammingDigraph` ($\overline{D}$), Corollary 1, Lemma 2, Theorem 3. |
| [UnitaryCayley.lean](Papers/arxiv_2207_09690/UnitaryCayley.lean) | Section V-A | Regularity and edge count of `SimpleGraph.unitaryCayleyGraph n`, Chinese Remainder graph isomorphism (`unitaryCayleyGraphProdIso`), explicit strong edge coloring (`unitaryCayleyStrongEdgeLabeling`), multilinear rank lower bound over $\mathbb{Q}$, and full proof of Lemma 3 (`strongChromaticIndex_unitaryCayleyGraph`). |
| [Schemes.lean](Papers/arxiv_2207_09690/Schemes.lean) | Sections III, V-A | Equation (2) (`pdaOfArcColoring`), Theorem 1, Example 3 (Figure 2, `example3_pdaOfArcColoring_eq`), Figure 4 (`fig4Graph`, `fig4EdgeColoring`, `fig4_isParamPDA`), Lemma 3 bridges (`lemma3_strongChromaticIndex_unitaryCayleyGraph_eq`, `lemma3_simpleGraph_strongChromaticIndex_unitaryCayleyGraph_eq`), Theorem 4, Theorem 5, Corollary 2, and Corollary 3 (`corollary3_codedCaching`, `corollary3_codedCaching_unrestricted`). |
| [CodedPlacement.lean](Papers/arxiv_2207_09690/CodedPlacement.lean) | Section V-B | Exact open Hamming ball characterization of useless stars in `pdaTheorem5` (`isUselessStar_pdaTheorem5_iff`), Theorem 6 (`theorem6_codedCaching`, `theorem6_codedCaching_exists_prime`), and Corollary 4 (`corollary4_codedCaching`, `corollary4_codedCaching_exists_prime`). |
| [PerformanceAnalysis.lean](Papers/arxiv_2207_09690/PerformanceAnalysis.lean) | Sections I, VI | Table I baseline parameter functions (`qBinomOne`, `chittoorParams`, `yanStrongBipartiteParams`, `aravindLiftingParams`, `zhongChengWeiParams`), Section VI-C exact reduction to [50] (`corollary4_binary_eq_zhongChengWei`), and Table II–IV exact rational comparisons and Table III–IV errata proofs. |

## Detailed Source Correspondence

| Compiled Source Item | Lean Declaration(s) |
| :--- | :--- |
| Definition 1 (`PDA_1_.tex:261–285`) | `IsPDA`, `IsFinPDA`, `IsParamPDA` |
| Algorithm 1 & Lemma 1 (`PDA_1_.tex:299–334`) | `pdaPlacement`, `pdaDelivery`, `pdaDecode`, `pdaServedUsers`, `pdaScheme`, `pdaDecode_correct`, `lemma1_codedCaching_of_pda`, `CodedCachingScheme.toInformationTheoryCachingScheme` |
| Example 1 (`PDA_1_.tex:339–364`) | `example1PDA`, `isFinPDA_example1PDA`, `example1_memoryRatio_and_rate`, `example1_delivery_signals` |
| Definitions 2–5 (`PDA_1_.tex:396–420`) | `chromaticIndex`, `chromaticIndex_eq_toNat_simpleGraph_chromaticIndex`, `IsStrongEdgeColoring`, `strongChromaticIndex`, `natCast_strongChromaticIndex_eq_simpleGraph_strongChromaticIndex`, `IsInjectiveEdgeColoring`, `injectiveChromaticIndex`, `IsInjectiveArcColoring`, `digraphInjectiveChromaticIndex` |
| Strong $\implies$ injective coloring (`PDA_1_.tex:413, 712`) | `IsStrongEdgeColoring.isInjectiveEdgeColoring`, `exists_isInjectiveEdgeColoring_not_isStrongEdgeColoring`, `isInjectiveArcColoring_of_isStrongEdgeColoring` |
| Examples 2 & 3, Fig. 2 (`PDA_1_.tex:426–473`) | `example3PDA`, `isFinPDA_example3PDA`, `example3VertexEquiv`, `example3_pdaOfArcColoring_eq` |
| Eq. (2) & Theorem 1 (`PDA_1_.tex:440–489`) | `pdaOfArcColoring`, `isPDA_pdaOfArcColoring`, `theorem1_isParamPDA_pdaOfArcColoring`, `theorem1_codedCaching_of_injectiveArcColoring` |
| Definition 6 & Eq. (3) (`PDA_1_.tex:508–536`) | `BlockCoord`, `MixedVertex`, `mixedHammingDigraph`, `isRegularOfDegree_mixedHammingDigraph`, `MixedArcColor`, `mixedArcColoring` |
| Proposition 1 (`PDA_1_.tex:541–559`) | `prop1_hammingDist_gt_w_of_same_color`, `prop1_isInjectiveArcColoring_mixedArcColoring` |
| Example 4 & Fig. 3 (`PDA_1_.tex:560–613`) | `example4_card_mixedVertex`, `example4_mixedSphereCard`, `example4_isRegularOfDegree`, `example4_card_mixedArcColor` |
| Theorem 2 (`PDA_1_.tex:625–632`) | `card_mixedArcColor`, `theorem2_injectiveChromaticIndex_mixedHammingDigraph_le` |
| Uniform digraph $\overline{D}$ & Corollary 1 (`PDA_1_.tex:635–647`) | `uniformHammingDigraph`, `uniformHammingDigraphIso`, `isRegularOfDegree_uniformHammingDigraph`, `corollary1_injectiveChromaticIndex_uniformHammingDigraph_le` |
| Lemma 2 (`PDA_1_.tex:654–672`) | `lemma2_hammingDist_lt_w_of_merged`, `binaryMergedArcColoring`, `isInjectiveArcColoring_binaryMergedArcColoring`, `surjective_binaryMergedArcColoring`, `lemma2_isInjectiveArcColoring_of_code_partition`, `lemma2_isInjectiveArcColoring_of_uniform_code_partition` |
| Theorem 3 (`PDA_1_.tex:677–707`) | `theorem3_injectiveChromaticIndex_binary_eq`, `theorem3_injectiveChromaticIndex_binary_lt`, `theorem3_injectiveChromaticIndex_binary_le` |
| Figure 4 (`PDA_1_.tex:713–728`) | `fig4Graph`, `fig4EdgeColoring`, `isRegularOfDegree_fig4Graph`, `isStrongEdgeColoring_fig4EdgeColoring`, `fig4_isParamPDA` |
| Lemma 3 (`PDA_1_.tex:766–772`) | `isRegularOfDegree_unitaryCayleyGraph`, `card_edgeFinset_unitaryCayleyGraph`, `strongChromaticIndex_unitaryCayleyGraph`, `lemma3_strongChromaticIndex_unitaryCayleyGraph_eq`, `lemma3_simpleGraph_strongChromaticIndex_unitaryCayleyGraph_eq` |
| Theorem 4 (`PDA_1_.tex:777–779`) | `pdaTheorem4`, `theorem4_isParamPDA`, `theorem4_codedCaching` |
| Theorem 5 (`PDA_1_.tex:807–826`) | `pdaTheorem5`, `theorem5_isParamPDA`, `theorem5_codedCaching` |
| Corollary 2 (`PDA_1_.tex:849–856`) | `corollary2_isParamPDA`, `corollary2_codedCaching` |
| Corollary 3 (`PDA_1_.tex:861–868`) | `corollary3_codedCaching`, `corollary3_codedCaching_unrestricted` |
| Lemma 4 (`PDA_1_.tex:873–888`) | `IsUsefulStar`, `IsUselessStar`, `IsMDSGeneratorMatrix`, `isMDSGeneratorMatrix_of_isMDS`, `vandermondeGeneratorMatrix`, `mdsCodedCachingScheme`, `lemma4_codedCaching_of_useless_stars`, `lemma4_codedCaching_of_useless_stars_exists_prime`, `memoryRatio_mds_lt`, `subpacketization_mds_lt` |
| Theorem 6 (`PDA_1_.tex:895–908`) | `isUselessStar_pdaTheorem5_iff`, `card_mixedBallLtFinset`, `theorem6_codedCaching`, `theorem6_codedCaching_exists_prime`, `theorem6_transmissionRate_eq_sum` |
| Corollary 4 (`PDA_1_.tex:1022–1025`) | `corollary4_codedCaching`, `corollary4_codedCaching_exists_prime` |
| Section VI-C ($p_0 = 2$ vs. [50], `PDA_1_.tex:1177–1183`) | `sum_choose_Ico_eq_sum_range_sub`, `corollary4_binary_eq_zhongChengWei` |
| Tables I–IV (`PDA_1_.tex:158–194, 1087–1215`) | `chittoorParams`, `yanStrongBipartiteParams`, `aravindLiftingParams`, `zhongChengWeiParams`, `table2_row1_n105`–`table2_row4_n63`, `erratum_table3_13_7_disproof`, `table3_row1_repair_12_7`–`table3_row4_23_15`, `table4_row1_7_6_6`–`table4_row4_6_4_5` |

## Upstream Carrier Reuse

- `PaperLib.InformationTheory.CodedCaching.Basic`: `InformationTheory.CachingScheme`, `InformationTheory.CachingScheme.rate`, `InformationTheory.CachingScheme.peakRate`
- `PaperLib.InformationTheory.Coding.SingletonBound`: `TauCeti.LinearCode`, `TauCeti.IsMDS`, `LinearCode.IsGeneratorMatrix`, `Matrix.generatedBy`
- `PaperLib.Combinatorics.Digraph.Basic`: `Digraph`, `Digraph.arcSet`, `Digraph.inDegree`, `Digraph.outDegree`, `Digraph.IsLoopless`, `Digraph.IsSymmetric`, `SimpleGraph.toDigraph`, `Digraph.Iso`
- `PaperLib.Combinatorics.Digraph.ExpanderMixing`: `Digraph.IsRegularOfDegree`, `Digraph.Iso.isRegularOfDegree_iff`
- `PaperLib.Combinatorics.EdgeColoring.Criticality`: `SimpleGraph.chromaticIndex`
- `PaperLib.Combinatorics.EdgeColoring.Vizing`: `SimpleGraph.IsProperEdgeColoring`
- `PaperLib.Combinatorics.SimpleGraph.Degeneracy`: `SimpleGraph.IsSubgraphDegenerate`
- `PaperLib.Combinatorics.SimpleGraph.InducedMatching`: `SimpleGraph.IsInducedMatching`
- `PaperLib.Combinatorics.SimpleGraph.StrongClique`: `SimpleGraph.strongChromaticIndex`
- `PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley`: `SimpleGraph.unitaryCayleyGraph`
- `PaperLib.Data.ZMod.LocalStructure`: `ZMod.card_isUnit`, `ZMod.ker_castHom_eq_span`
- `Mathlib.InformationTheory.Hamming`: `hammingDist`, `hammingNorm`

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2207_09690'
```

## Formalization Notes

Reference source: `PDA_1_.tex` (`arXiv:2207.09690v1`, Wu, Cheng, Chen, Li, Shi). All theorems and parameter evaluations below are proved in `Papers.arxiv_2207_09690` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Verified Numerical & Parameter Discrepancies in Tables II–IV

1. **Table III, Row 1 (`PDA_1_.tex:1128`) — `Corollary 3` parameters `(n₀, w) = (13, 7)` vs. `(12, 7)`**
   - **Printed statement**: The first comparison block lists `(n₀, w) = (13, 7)` for `Corollary 3` alongside `K = 4096`, `F = 4096`, `M/N = 0.81`, and `R = 23.2`.
   - **Disproof (`erratum_table3_13_7_disproof` in [PerformanceAnalysis.lean](Papers/arxiv_2207_09690/PerformanceAnalysis.lean))**: Under the formulas of `Corollary 3` (`corollary3_codedCaching`), `(n₀, w) = (13, 7)` satisfies `n₀ = 2w - 1` and gives `K = F = 2^{13} = 8192 ≠ 4096`, `M/N = 1 - \binom{13}{7}/8192 = 1619/2048 < 4/5` ($\approx 0.7905$), and `R = \binom{13}{7}/2^7 = 429/32 = 13.40625 ≠ 23.2`.
   - **Repair (`table3_row1_repair_12_7` in [PerformanceAnalysis.lean](Papers/arxiv_2207_09690/PerformanceAnalysis.lean))**: Taking `(n₀, w) = (12, 7)` (where `n₀ < 2w - 1`) yields `K = F = 2^{12} = 4096`, `M/N = 1 - \binom{12}{7}/4096 = 413/512 ≈ 0.8066` (rounding to `0.81`), and `R = \binom{12}{7}(1 + \sum_{i=1}^{5}\binom{7}{i})/4096 = 1485/64 = 23.203125` (rounding to `23.2`).

2. **Table III, Row 4 (`PDA_1_.tex:1140`) — `Corollary 3` transmission rate at `(n₀, w) = (23, 15)`**
   - **Printed statement**: Lists transmission rate `R = 1338.0` for `Corollary 3` at `(n₀, w) = (23, 15)`.
   - **Disproof and exact value (`table3_row4_23_15` in [PerformanceAnalysis.lean](Papers/arxiv_2207_09690/PerformanceAnalysis.lean))**: Using $\binom{23}{15} = 490314$ and $1 + \sum_{i=1}^{8}\binom{15}{i} = 22819$, `corollary3_codedCaching` gives `K = F = 8388608`, `M/N = 3949147/4194304 ≈ 0.9416`, and exact transmission rate `R = 5594237583/4194304 = 11188475166/8388608` (`1333.77 < R < 1333.78`, `R ≠ 1338`).

3. **Table IV, Row 2 (`PDA_1_.tex:1206`) — `Corollary 4` transmission rate at `(n₀, w, p₀) = (8, 7, 6)`**
   - **Printed statement**: Lists transmission rate `R = 172270.0` for `Corollary 4` at `(n₀, w, p₀) = (8, 7, 6)`.
   - **Disproof and exact value (`table4_row2_8_7_6` in [PerformanceAnalysis.lean](Papers/arxiv_2207_09690/PerformanceAnalysis.lean))**: `corollary4_codedCaching_exists_prime` gives `K = 6^8 = 1679616`, `F = 6^8 - \sum_{i=0}^{6}\binom{8}{i}5^i = 1015625`, `M/N = 5/13 ≈ 0.3846`, and exact transmission rate `R = 2239488/13 ≈ 172268.31` (`R ≠ 172270`).

4. **Baseline comparison entries in Tables II–IV (`PDA_1_.tex:1100, 1127, 1138, 1207`)**
   - Evaluating the paper's own Table I formulas for the comparison baselines (`chittoorParams`, `aravindLiftingParams`, `yanStrongBipartiteParams` in [PerformanceAnalysis.lean](Papers/arxiv_2207_09690/PerformanceAnalysis.lean)) reveals four minor transcription differences in the comparison rows:
     - Table II, Row 4 (`PDA_1_.tex:1100`), `[22]` at `(n, m, k, q) = (1, 5, 6, 2)`: `table2_row4_n63` proves `F = 5249664` (printed `5249660`).
     - Table III, Row 1 (`PDA_1_.tex:1127`), `[80000]` at `(r, k, z) = (5, 256, 1)`: `table3_row1_repair_12_7` proves `aravindLiftingParams 5 256 1 = (8192, 8192, 6661/8192, 1531/32)` (`≈ (8192, 8192, 0.813, 47.84)`, printed `(4096, 4096, 0.81, 95.7)`); the qualitative rate advantage `23.203 < 47.844` remains valid.
     - Table III, Row 4 (`PDA_1_.tex:1138`), `[14]` at `(m, a, b, λ) = (26, 16, 12, 5)`: `table3_row4_23_15` proves `K = \binom{26}{16} = 5311735` (printed `5311700`).
     - Table IV, Row 2 (`PDA_1_.tex:1207`), `[14]` at `(m, a, b, λ) = (54, 50, 48, 44)`: `table4_row2_8_7_6` proves `(K, F) = (\binom{54}{50}, \binom{54}{48}) = (316251, 25827165)` (printed `(31625, 2587165)`).
