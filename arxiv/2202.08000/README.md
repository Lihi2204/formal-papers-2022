# An Elementary Example of Sard's Theorem Sharpness (`arXiv:2202.08000`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Juan Ferrera's paper *"An elementary example of Sard's Theorem sharpness"*.

## Source & Attribution

- **Title**: *An elementary example of Sard's Theorem sharpness*
- **Author(s)**: Juan Ferrera
- **Copyright**: Copyright © 2022 Juan Ferrera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.08000 (`arXiv:2202.08000v1`, 2022-02-16); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For maps $F : \mathbb{R}^2 \to \mathbb{R}$, Sard's theorem requires $F \in C^2(\mathbb{R}^2)$ to guarantee that the set of critical values has Lebesgue measure zero. This note constructs an explicit $C^{1, 1/2}$ function $F : [0, M]^2 \to [0, 2]$ (and, more generally, a $C^{1, \alpha}$ family $F_\alpha$ for every $0 < \alpha < \frac{\log(3/2)}{\log 2}$) whose set of critical values is the entire interval $[0, 2]$, which has Lebesgue measure $2 > 0$.

Every definition, proposition, lemma, example, and remark in the preprint (`arXiv:2202.08000`) is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and connected directly to `TauCeti.C1HolderSpace` and Sard's theorem (`ContDiff.addHaar_image_criticalPoints_eq_zero`).

## Mathematical Summary & Section-to-Module Mapping

| Source item (`main.tex`) | Mathematical content | Lean module | Main Lean declarations |
|:--- |:--- |:--- |:--- |
| Proposition 1 | Sumset $C + C = [0, 2]$ of the ternary Cantor set | `Papers.arxiv_2202_08000.TernaryCantor` | `exists_add_eq_of_mem_Icc_two`, `cantorSet_add_cantorSet` |
| Proposition 2 | Prefix gap-length sum $x = \sum_{\sup I_n^k \le x} \mathcal{L}(I_n^k)$ for $x \in C$ | `Papers.arxiv_2202_08000.TernaryCantor` | `tsum_volume_ternaryGap_of_mem_cantorSet`, `hasSum_ternaryGap_length_of_mem_cantorSet`, `tsum_ternaryGap_length_of_mem_cantorSet` |
| Rescaled Cantor set $A \subset [0, M]$ | Total span $M = \frac{1}{3^{2/3} - 2}$ (and general $M_\rho = \frac{\rho}{1 - 2\rho}$), pairwise-disjoint gaps $J_n^k$, and $\mathcal{L}(A) = 0$ | `Papers.arxiv_2202_08000.RescaledCantor` | `cantorSpan`, `cantorSpan_inv_eq`, `cantorSpan_three_rpow_neg_two_thirds`, `rescaledGap`, `rescaledCantorSet`, `volume_rescaledGapLevel`, `volume_rescaledGapUnion`, `volume_rescaledCantorSet` |
| Lemma 3 | Tent derivative $g_\alpha(x) = \frac{4}{\mathcal{L}(J_n^k)^{1-\alpha}} \mathrm{dist}(x, \partial J_n^k)$ on $J_n^k$: maximum $2\mathcal{L}(J_n^k)^\alpha$, zero locus $A_\alpha$, gap integrals $\frac{1}{3^n}$, total integral $1$, and global $\alpha$-Hölder continuity | `Papers.arxiv_2202_08000.HolderBridge` | `bridgeDeriv`, `bridgeDeriv_midpoint_eq`, `bridgeDeriv_nonneg`, `bridgeDeriv_eq_zero_iff`, `intervalIntegral_bridgeDeriv_rescaledGap`, `integral_bridgeDeriv_span`, `holderWith_bridgeDeriv`, `bridgeDerivHolderSpace` |
| Lemma 4 | Antiderivative $f_\alpha(x) = \int_0^x g_\alpha(t)\,dt$: $C^1$ regularity, critical locus $f_\alpha'(x) = 0 \iff x \in A_\alpha$, and images $f_\alpha(J_n^k) = I_n^k$, $f_\alpha(A_\alpha) = C$ | `Papers.arxiv_2202_08000.HolderBridge` | `bridgeAntideriv`, `hasDerivAt_bridgeAntideriv`, `contDiff_one_bridgeAntideriv`, `deriv_bridgeAntideriv_eq_zero_iff`, `strictMonoOn_bridgeAntideriv`, `bridgeAntideriv_image_rescaledGap`, `bridgeAntideriv_image_rescaledCantorSet` |
| Example | $F(x, y) = f(x) + f(y)$ is $C^{1, 1/2}$ with critical points $A \times A$ and critical values $C + C = [0, 2]$ of measure $2 > 0$ | `Papers.arxiv_2202_08000.SardSharpness` | `sardExampleHalf`, `sardExampleHalfC1Holder`, `criticalValues_sardExampleHalf`, `volume_criticalValues_sardExampleHalf_pos`, `not_contDiff_two_sardExampleHalf` |
| Remark | Generalization $F_\alpha \in C^{1, \alpha}$ for all $0 < \alpha < \frac{\log(3/2)}{\log 2}$ (both on $\mathbb{R} \times \mathbb{R}$ and on $\mathbb{R}^2$ Euclidean space) and failure of $C^2$ regularity via Sard's theorem | `Papers.arxiv_2202_08000.SardSharpness` | `half_lt_log_three_halves_div_log_two`, `sardExample`, `holderWith_fderiv_sardExample`, `sardExampleC1Holder`, `criticalValues_sardExample_on_square`, `criticalValues_sardExample`, `volume_criticalValues_sardExample_pos`, `not_contDiff_two_sardExample`, `sardExampleEuclid`, `sardExampleEuclidC1Holder`, `criticalValues_sardExampleEuclid`, `not_contDiff_two_sardExampleEuclid` |

## Module Layout

- Top-level module: `Papers.arxiv_2202_08000` (`Papers/arxiv_2202_08000.lean`)
- Submodules: `RescaledCantor`, `TernaryCantor`, `HolderBridge`, `SardSharpness`
