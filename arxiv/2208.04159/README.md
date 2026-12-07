# Formalization of arXiv:2208.04159v2 — *Constructing MSR codes with subpacketization $2^{n/3}$ for $k+1$ helper nodes*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Ningning Wang, Guodong Li, Sihuang Hu, and Min Ye, *Constructing MSR codes with subpacketization $2^{n/3}$ for $k+1$ helper nodes* ([arXiv:2208.04159v2](https://arxiv.org/abs/2208.04159), IEEE Trans. Inform. Theory, 2023)
- **Source**: `main.tex` (`arXiv:2208.04159v2`)
- **Root umbrella**: `Papers/arxiv_2208_04159.lean` (`Papers.arxiv_2208_04159`)
- **Shared `PaperLib` foundation used**:
  - `PaperLib.InformationTheory.Coding.ArrayCode`: `TauCeti.LinearArrayCode`, `TauCeti.IsMDSArrayCode`, `TauCeti.HasExactRepair`, `TauCeti.HasLinearRepair`, Dimakis et al. cut-set bounds (`TauCeti.IsMDSArrayCode.linear_cutSet_bound`, `TauCeti.IsMDSArrayCode.cutSet_bound`), `TauCeti.IsMSRCode`, `TauCeti.IsMSRCode.optimal_of_hasExactRepair`, and uniform-download node shortening (`TauCeti.IsMDSArrayCode.arrayShorten_isMSRCode_of_uniform`).

## Source & Attribution

- **Title**: *Constructing MSR codes with subpacketization $2^{n/3}$ for $k+1$ helper nodes*
- **Author(s)**: Ningning Wang, Guodong Li, Sihuang Hu, Min Ye
- **Copyright**: Copyright © 2022 Ningning Wang, Guodong Li, Sihuang Hu, Min Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.04159 (`arXiv:2208.04159v2`); DOI: https://doi.org/10.1109/TIT.2023.3238759; IEEE Transactions on Information Theory (Volume: 69, Issue: 6, June 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

All paper-specific declarations live inside `namespace Papers.arxiv_2208_04159` and build directly on `Mathlib`, `TauCeti`, and `PaperLib.InformationTheory.Coding.ArrayCode`.

1. **Parameters, Bit Indexing & `Lemma \ref{lm:1q}` (`Parameters.lean`)**:
   - Formalizes `w`-bit coordinate representations `msrBitAt` / `msrBitsEquiv`, bit insertion/dropping (`msrInsertBitAt`, `msrDropBitAt`), LSB/MSB/arbitrary-bit splits (`msrLsbSplitEquiv`, `msrMsbSplitEquiv`, `msrSplitEquiv`), bit-coordinate permutations (`msrBitPermEquiv`), Vandermonde column linear independence (`det_of_vandermondeCol`, `linearIndependent_vandermondeCol`), the cross-ratio parameters `msrGamma`, and `Lemma \ref{lm:1q}` proving existence of `6 * m` (or `2 * n` when `3 ∣ n`) distinct `λ_i` satisfying `msrGamma lam i false ≠ msrGamma lam i true` over any finite field with `|F| ≥ 6 * m + 1 = 2 * n + 1` (`exists_injective_msrGamma_ne`, `exists_injective_msrGamma_ne_of_three_dvd`) and any infinite field (`exists_injective_msrGamma_ne_of_infinite`).
2. **Code Construction, Prefix Splitting, Hybrid System & Group Permutations (`ConstructionBase.lean`, `Construction.lean`)**:
   - Defines the parity-check block vectors `msrBlockVec` (`\eqref{pcmt}`), `msrParityMatrix`, the $(3w, 3w - r)$ code `msrCode` (`\eqref{eq:pc}`), its length-`n` reindexing `msrCodeN` (`3 ∣ n`), prefix block decomposition `msrBlockVec_msrLowHighEquiv_symm` (`\eqref{eq:a2u}`), and the unified hybrid parity-check system `hybridCode` combining `3 * w` MSR nodes with `s` scalar-diagonal Vandermonde nodes (`ConstructionBase.lean`).
   - Establishes `Appendix \ref{permutation}` group-exchange equivalence (`msrCode_permute`, `msrCode_swap`, `hybridCode_permute`, `exists_groupPerm_swap_canonical`, `exists_groupPerm_swap_first`), verifies the concrete $(9, 5)$ matrices `A_0`–`A_8` (`msrBlockVec_example_0`–`8`), and defines the shortened code `msrShortenedCode` for arbitrary `n` (`Construction.lean`).
3. **Characteristic-Free Multivariate Factorization & `Lemma \ref{lm:det}` (`PolyDiv.lean`, `QbarDefs.lean`, `DetLemma.lean`)**:
   - Develops multivariate polynomial divisibility, partial-degree determinant bounds, and unique top-weighted-monomial tracking (`HasUniqueTopMonomial`) over arbitrary commutative rings and domains (`PolyDiv.lean`).
   - Defines the normalized matrix $\overline{Q}$ (`qbarMatrix`), its generic integer polynomial lift `qbarSquarePoly` over `MvPolynomial (QbarVar z₁) ℤ`, and the base cases `z₁ = 0, 1` (`QbarDefs.lean`).
   - Proves the exact factorization `det_qbarPoly` up to a sign `c ∈ {1, -1}` and deduces characteristic-free invertibility `det_qbarMatrix_ne_zero` and `eq_zero_of_qbarMatrix_mulVec_eq_zero` (`DetLemma.lean`).
4. **Block Reduction, `Lemma \ref{lm:idt}`, Case 1 & `Example \ref{ex:1}` (`BlockReduction.lean`, `CaseOne.lean`)**:
   - Proves the unlabeled block reduction (`submatrix_msrParityMatrix_injective_iff_canonBlockMat`, lines 827–829), the general single-root Vandermonde peeling lemmas (`hybridSubmatrix_mulVec_eq_zero_snoc`, `hybridSubmatrix_mulVec_eq_zero_two`, `hybridSubmatrix_mulVec_eq_zero_snoc_tail`), and `Lemma \ref{lm:idt}` (`case2Q_mulVec_eq_zero_of_canonBlockMat`, `det_case2Q_reindex_ne_zero`).
   - Formalizes Case 1 polynomial annihilation (`case1Annihilator`, `case1Q_eq_diag_mul_qbarMatrix`, `case1Q_mulVec_eq_zero`, `det_case1Q_reindex_ne_zero`, `canonBlockMat_case1_mulVec_eq_zero`) and verifies `Example \ref{ex:1}` (`case1_example_annihilator_mul`, `case1_example_Q`).
5. **Erasure Classification, Cases 2–7 & MDS Theorems (`MDS.lean`, `ExampleMDS.lean`)**:
   - Formalizes `Definition \ref{erasurepattern}` (`erasureGroupSet`, `IsErasurePatternType`, `exists_isErasurePatternType_groupPerm_canonical`), completes Cases 2–7 by induction (`canonBlockMat_case2_step`–`canonBlockMat_case7_step`, `canonBlockMat_mulVec_eq_zero`), and proves `TauCeti.IsMDSArrayCode` for `msrCode`, `msrCodeN`, `msrShortenedCode`, and `hybridCode` (`isMDSArrayCode_msrCode`, `isMDSArrayCode_msrCodeN`, `isMDSArrayCode_msrShortenedCode`, `isMDSArrayCode_hybridCode`).
   - Proves the two concrete $(9, 5)$ erasure cases of `Section \ref{subsect:MDS}` (`msrCode_example_recover_0135`, `msrCode_example_recover_0125`, `isMDSArrayCode_msrCode_example` in `ExampleMDS.lean`).
6. **Single-Node Optimal Repair & Main MSR Theorems (`RepairReduction.lean`, `Repair.lean`)**:
   - Formalizes the repair reduction equations `\eqref{eq:repair0}`, `\eqref{eq:repair1}`, `\eqref{eq:repair2}` and concrete $(9, 5)$ systems `\eqref{eq:pceq0}`, `\eqref{eq:pceq8}` (`RepairReduction.lean`).
   - Proves `TauCeti.IsMDSArrayCode` for the repair hybrid codes, constructs linear exact-repair schemes downloading $2^{n/3 - 1}$ symbols per helper (`hasLinearRepair_msrCode`), proves `TauCeti.IsMSRCode` for `msrCode`, `msrCodeN` (`exists_isMSRCode_of_three_dvd` for `|F| ≥ 2n + 1`), and `msrShortenedCode` (`exists_isMSRCode` for arbitrary `n` and `|F| ≥ 6 * ((n + 2) / 3) + 1 ≤ 2n + 5`), and verifies joint intended-domain non-vacuity and cut-set optimality via concrete `ZMod 19` witnesses (`exists_concrete_msrCode_nine_five_zmod_nineteen`, `exists_concrete_msrCode_shortened_seven_four_zmod_nineteen`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1, Cut-set bound, MSR definition, Thms. for `3 ∣ n` and `3 ∤ n` (lines 35–55) | `PaperLib.InformationTheory.Coding.ArrayCode`, `Repair.lean` | `TauCeti.IsMDSArrayCode.cutSet_bound`, `TauCeti.IsMSRCode`, `exists_isMSRCode_of_three_dvd`, `isMSRCode_msrShortenedCode`, `exists_isMSRCode` |
| Sec. 2, `\eqref{eq:pc}`–`\eqref{pcmt}`, `Lemma \ref{lm:1q}` (lines 58–142) | `Parameters.lean`, `ConstructionBase.lean` | `msrGamma`, `vandermondeCol`, `exists_injective_msrGamma_ne`, `exists_injective_msrGamma_ne_of_three_dvd`, `msrBlockVec`, `msrParityMatrix`, `msrCode`, `msrCodeN` |
| Sec. 3, Concrete $(9, 5)$ code `A_0`–`A_8`, Sec. 3.1, Sec. 3.2 (`\eqref{eq:pceq0}`, `\eqref{eq:pceq8}`) (lines 154–733) | `Construction.lean`, `ExampleMDS.lean`, `RepairReduction.lean`, `Repair.lean` | `msrBlockVec_example_0`–`8`, `msrCode_example_recover_0135`, `msrCode_example_recover_0125`, `isMDSArrayCode_msrCode_example`, `mem_hybridCode_repairZeroMap_example`, `mem_hybridCode_repairEightMap`, `hasLinearRepair_msrCode_example_zero`, `hasLinearRepair_msrCode_example_eight`, `isMSRCode_msrCode_example` |
| Sec. 4, `Definition \ref{erasurepattern}`, unlabeled Lemma (lines 827–829), `Example \ref{ex:1}`, `Lemma \ref{lm:det}`, Case 1 (lines 735–1338) | `PolyDiv.lean`, `QbarDefs.lean`, `DetLemma.lean`, `BlockReduction.lean`, `CaseOne.lean`, `MDS.lean` | `erasureGroupSet`, `IsErasurePatternType`, `submatrix_msrParityMatrix_injective_iff_canonBlockMat`, `case1_example_Q`, `det_qbarPoly`, `det_qbarMatrix_ne_zero`, `det_case1Q_reindex_ne_zero`, `canonBlockMat_case1_mulVec_eq_zero` |
| Sec. 4, `Lemma \ref{lm:idt}`, Cases 2–7, MDS Theorem (lines 1422–1764) | `BlockReduction.lean`, `MDS.lean` | `case2Q_mulVec_eq_zero_of_canonBlockMat`, `det_case2Q_reindex_ne_zero`, `canonBlockMat_case2_step`–`canonBlockMat_case7_step`, `canonBlockMat_mulVec_eq_zero`, `isMDSArrayCode_msrCode`, `isMDSArrayCode_msrCodeN`, `isMDSArrayCode_msrShortenedCode` |
| Sec. 5, `\eqref{eq:repair0}`–`\eqref{eq:repair2}` & MSR Theorem (lines 1768–1995) | `RepairReduction.lean`, `MDS.lean`, `Repair.lean` | `repairZeroMap`, `repairOneMap`, `repairTwoMap`, `isMDSArrayCode_hybridCode`, `hasLinearRepair_msrCode_zero`–`two`, `hasLinearRepair_msrCode`, `isMSRCode_msrCode`, `isMSRCode_msrCodeN` |
| Appendix `\ref{permutation}`, Group-exchange equivalence (lines 2105–2331) | `Parameters.lean`, `Construction.lean`, `MDS.lean`, `Repair.lean` | `msrBitPermEquiv`, `msrNodePerm`, `msrPermuteLam`, `msrCode_permute`, `hybridCode_permute`, `exists_groupPerm_swap_canonical`, `exists_groupPerm_swap_first` |

## Formalization Notes

None. See [Formalization Notes](#formalization-notes).

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `Papers/arxiv_2208_04159/Parameters.lean` | 1,006 |
| `Papers/arxiv_2208_04159/PolyDiv.lean` | 593 |
| `Papers/arxiv_2208_04159/ConstructionBase.lean` | 707 |
| `Papers/arxiv_2208_04159/Construction.lean` | 863 |
| `Papers/arxiv_2208_04159/QbarDefs.lean` | 334 |
| `Papers/arxiv_2208_04159/DetLemma.lean` | 1,240 |
| `Papers/arxiv_2208_04159/BlockReduction.lean` | 916 |
| `Papers/arxiv_2208_04159/CaseOne.lean` | 855 |
| `Papers/arxiv_2208_04159/RepairReduction.lean` | 1,376 |
| `Papers/arxiv_2208_04159/MDS.lean` | 1,219 |
| `Papers/arxiv_2208_04159/ExampleMDS.lean` | 343 |
| `Papers/arxiv_2208_04159/Repair.lean` | 560 |
| `Papers/arxiv_2208_04159.lean` | 200 |
| **Total (`Papers/arxiv-2208.04159*`)** | **10,212** |
