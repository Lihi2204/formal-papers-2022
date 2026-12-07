# Formalization of *The Integer-Magic Spectra of Trees* (`arXiv:2202.09477`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Integer-Magic Spectra of Trees* (listed as *"The Inter-magic Spectra of Trees"* in source archive metadata)
- **Author(s)**: Alvaro Carbonero, Dylan Obata (University of Nevada, Las Vegas)
- **Copyright**: Copyright © 2022 Alvaro Carbonero, Dylan Obata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.09477 (`arXiv:2202.09477v1`); arXiv math.CO (2022-02-18; staged source metadata carries unversioned identifier `arXiv:2202.09477`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This project formalizes all definitions, lemmas, theorems, and corollaries of Sections 1–4 of `main.tex` in Lean 4 (`v4.36.0`, `module` system) on canonical `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.center`, `SimpleGraph.EdgeLabeling`, `SimpleGraph.IsMagic`, and `SimpleGraph.intMagicSpectrum` types. All formalized results are proved unconditionally in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two source scope notes:
- **Illustrative figures**: `main.tex` references four `.JPG` figure files (`new examples/Example1.JPG` through `Example4.JPG`) that are absent from the staged source archive. To complement the abstract theorems, `Examples.lean` verifies concrete finite trees of diameter $0$, $6$, and $7$ exercising every branch of the main classification theorem.
- **Zero-diameter pendant edge edge case**: in Section 3 (`\ref{cor2}`), speaking of "the label $x$ of the pendant edges" presupposes that pendant edges exist (`0 < k` when diameter is `2 * k`). `cor_even_of_isMagicLabeling` makes `0 < k` explicit, while `cor_even_of_weightedDegree_const` holds for all `k` (including `k = 0`) using the constant weighted degree `x`. Likewise, `intMagicSpectrum_eq_of_diam_eq_two_mul` and `intMagicSpectrum_eq_of_isTree` hold for all finite trees including `k = 0` ($K_1$).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`A`-magic, non-magic, fully magic, `IM(G)`) | `PaperLib/Combinatorics/SimpleGraph/MagicLabeling.lean` | `SimpleGraph.EdgeLabeling.IsMagicLabeling`, `SimpleGraph.IsMagic`, `SimpleGraph.IsNonMagic`, `SimpleGraph.IsFullyMagic`, `SimpleGraph.intMagicSpectrum` |
| Section 2 prerequisites (Jordan center theorem & layers) | `PaperLib/Combinatorics/SimpleGraph/TreeCenterLayer.lean` | `SimpleGraph.IsTree.center_eq_singleton_or_pair_adj`, `SimpleGraph.IsTree.two_le_ncard_dist_eq_of_diam_eq_two_mul`, `SimpleGraph.IsTree.two_le_ncard_min_dist_eq_of_diam_eq_two_mul_add_one` |
| Section 2 (`D_i`, `\delta`, `B^u`, `D^u_m`, `\ref{genthm}`, `\ref{lem1}`) | `Papers/arxiv_2202_09477/TreeBranches.lean` | `centerDist`, `centerLayer`, `branchVerts`, `branch`, `branchLayer`, `sum_ncard_branchLayer_eq`, `sum_ncard_branchLayer_succ_eq` |
| Section 3 (`f`, `\ref{mainlem}`, `\ref{main}`, `\ref{cor2}`) | `Papers/arxiv_2202_09477/ForcedLabeling.lean` | `forcedWeight`, `forcedLabeling`, `eq_mul_forcedLabeling_of_isMagicLabeling`, `eq_int_mul_forcedLabeling_of_isMagicLabeling`, `isMagic_zmod_iff_even`, `isMagic_zmod_iff_odd`, `cor_even_of_weightedDegree_const`, `cor_even_of_isMagicLabeling`, `cor_odd_of_weightedDegree_const`, `cor_odd_of_isMagicLabeling` |
| Section 4 (`C`, `\sigma`, `D`, `\ref{mainmain}`) | `Papers/arxiv_2202_09477/Spectrum.lean` | `forcedDivisors`, `sigmaEven`, `sigmaOdd`, `spectrumDivisors`, `treeSpectrumFormula`, `intMagicSpectrum_eq_of_diam_eq_two_mul`, `intMagicSpectrum_eq_of_diam_eq_two_mul_add_one`, `treeSigma`, `treeForcedDivisors`, `intMagicSpectrum_eq_of_isTree` |
| Concrete witnesses (diameters `0`, `6`, `7`) | `Papers/arxiv_2202_09477/Examples.lean` | `pathGraph_one_spectrum_witness`, `pathGraph_seven_spectrum_witness`, `diam_six_no_zero_empty_witness`, `diam_six_binary_spectrum_witness`, `diam_seven_symmetric_spectrum_witness` |
| Public paper umbrella | `Papers/arxiv_2202_09477.lean` | Re-exports `TreeBranches`, `ForcedLabeling`, `Spectrum`, and `Examples` |

## Verification

Build and inspect the formalization with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2202_09477'
```
