# Metric Entropy of Causal, Discrete-Time LTI Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Proof of Lemma 3.3, auxiliary ceiling–logarithm inequality (`main.tex:451`, `arXiv:2211.15466v1`)**:
   - **Original claim**: To justify the ceiling–logarithm inequality step in the proof of Lemma 3.3
     (`main.tex:447–451`), the proof states
     $\log_2(\lceil x \rceil) \le \lceil \log_2(x) \rceil$ for all $x > 0$.
   - **Counterexample**: For $x \in (0, 1/2]$, such as $x = 1/2 > 0$, we have
     $\lceil 1/2 \rceil = 1$ and $\log_2(\lceil 1/2 \rceil) = 0$, whereas
     $\lceil \log_2(1/2) \rceil = \lceil -1 \rceil = -1 < 0$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2211_15466.not_logb_ceil_le_ceil_logb_forall_pos`
     (`Papers/arxiv-2211.15466/CoveringBound.lean`, proved under standard Lean axioms).
   - **Adjusted formulation and downstream impact**: For $x > 0$, the inequality
     $\log_2(\lceil x \rceil) \le \lceil \log_2(x) \rceil$ holds if and only if $x > 1/2$
     (`Papers.arxiv_2211_15466.logb_ceil_le_ceil_logb_iff_gt_half` and
     `Papers.arxiv_2211_15466.logb_ceil_le_ceil_logb_of_gt_half`). In the proof of Lemma 3.3,
     the argument $x = \frac{2 a e^{-b t}}{\delta}$ satisfies $x \ge 1 > 1/2$ for all
     $0 \le t \le C_2$ (established in `CoveringBound.lean`), so the ceiling–logarithm step in
     the proof of Lemma 3.3, Lemma 3.3 itself, Corollary 3.4, and Theorem 2.4 all hold without
     modification.

## Source & Attribution

- **Title**: *Metric entropy of causal, discrete-time LTI systems*
- **Author(s)**: Clemens Hutter, Thomas Allard, Helmut Bölcskei
- **Copyright**: Copyright © 2022 Clemens Hutter, Thomas Allard, Helmut Bölcskei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.15466 (`arXiv:2211.15466v1`, 2022-11-28); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of *Metric entropy of causal, discrete-time LTI systems* (`arXiv:2211.15466v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For parameters $a, b > 0$, let $\mathcal{C}(a, b)$ denote the compact set of causal, discrete-time linear time-invariant (LTI) systems whose real impulse responses $k_{\mathcal{L}} : \mathbb{N} \to \mathbb{R}$ satisfy $|k_{\mathcal{L}}[t]| \le a e^{-bt}$ for all $t \in \mathbb{N}$, equipped with the metric
$$\rho(\mathcal{L}, \mathcal{L}') := \|K - K'\|_{\mathcal{H}^\infty} = \sup_{|z| < 1} |K(z) - K'(z)| = \sup_{\|x\|_{\ell^2(\mathbb{R})} = 1} \|\mathcal{L} x - \mathcal{L}' x\|_{\ell^2(\mathbb{R})},$$
where $K(z) = \sum_{t=0}^\infty k_{\mathcal{L}}[t] z^t$ is the one-sided $\mathcal{Z}$-transform transfer function. The main theorem (`Theorem 2.4`) establishes that as $\epsilon \to 0^+$, the base-2 metric entropy $\mathcal{E}(\epsilon; \mathcal{C}(a, b), \rho) = \log_2 N(\epsilon; \mathcal{C}(a, b), \rho)$ scales as
$$\mathcal{E}(\epsilon; \mathcal{C}(a, b), \rho) \sim \frac{\gamma}{2b}\left(\log\left(\frac{a}{\epsilon}\right)\right)^2, \qquad \gamma := \log_2(e),$$
with refined asymptotic expansion (`Corollary 3.4`)
$$\mathcal{E}(\epsilon; \mathcal{C}(a, b), \rho) = \frac{\gamma}{2b}\left(\log\left(\frac{a}{\epsilon}\right)\right)^2 + \mathcal{O}\!\left(\log\left(\frac{1}{\epsilon}\right)\log\left(\log\left(\frac{1}{\epsilon}\right)\right)\right).$$

One minor auxiliary inequality in the proof of Lemma 3.3 (`main.tex:451`, `arXiv:2211.15466v1`) requires restricting its stated domain from $x > 0$ to $x > 1/2$; this does not affect Lemma 3.3 or any downstream theorem (see `## Formalization Notes`).

## Module Structure

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv-2211.15466/HardyZTransform.lean` | Section 2, Section 3 (`Lemma 3.2`), Appendix B (`Theorem B.1`) | `causalConv`, `causalConvReal`, `zTransform`, `zTransform_causalConv`, `IsInHardyTwo`, `IsInHardyInfty`, `hardyTwoNorm`, `hardyInftyNorm`, `hardyTwoNorm_zTransform_eq_norm_lp`, `hardyInftyNorm_sub_le_tsum_norm`, `ennreal_hardyInftyNorm_sub_le_tsum_norm` |
| `Papers/arxiv-2211.15466/HardyOperatorNorm.lean` | Appendix B (`Theorem B.2`, `Theorem B.3`) | `hardyTwoNorm_mul_le`, `hardyInftyNorm_eq_sSup_hardyTwo_ratio`, `hardyInftyNorm_sub_eq_sSup_lpTwo_unit`, `hardyInftyNorm_sub_eq_sSup_real_lpTwo_unit` |
| `Papers/arxiv-2211.15466/MetricEntropySetup.lean` | Section 2 (`Definition 2.2`, definition of $\mathcal{C}(a, b)$ in `Theorem 2.4`), Section 3 (`Lemma 3.2`), Appendix A (`Definition A.1`, `Lemma A.3`) | `CausalLTISystem`, `CausalLTISystem.edist_le_tsum_abs`, `ltiDecayClass`, `isCompact_ltiDecayClass`, `expDecaySystem`, `metricEntropy`, `metricEntropyReal`, `packingNumber_two_mul_le_coveringNumber`, `coveringNumber_le_packingNumber`, `metricEntropy_sandwiched_of_packing_covering` |
| `Papers/arxiv-2211.15466/PackingBound.lean` | Section 3 (`Lemma 3.1`, non-asymptotic packing bound) | `gammaConst`, `packingCutoff`, `packingSteps`, `packingStepSize`, `packingSet`, `packingSet_subset_ltiDecayClass`, `isSeparated_packingSet`, `encard_packingSet`, `logb_card_packingSet_ge` |
| `Papers/arxiv-2211.15466/CoveringBound.lean` | Section 3 (`Lemma 3.3`, non-asymptotic covering bound) | `coveringCutoff`, `coveringStepSize`, `coveringGridCount`, `coveringGridMap`, `coveringSet`, `coveringSet_subset_ltiDecayClass`, `isCover_coveringSet`, `coveringSystem_injective`, `encard_coveringSet`, `logb_card_coveringSet_le`, `not_logb_ceil_le_ceil_logb_forall_pos`, `logb_ceil_le_ceil_logb_iff_gt_half` |
| `Papers/arxiv-2211.15466/MainTheorem.lean` | Section 2 (`Remark 2.3`, `Theorem 2.4`), Section 3 (`Lemma 3.1`, `Lemma 3.3`, `Corollary 3.4`), Appendix B (`Theorem B.3`) | `CausalLTISystem.dist_eq_sSup_hardyTwo_ratio`, `CausalLTISystem.dist_eq_sSup_real_lpTwo_unit`, `CausalLTISystem.dist_eq_sSup_apply_sub`, `CausalLTISystem.norm_equivalence`, `exists_two_mul_packing_ltiDecayClass`, `exists_covering_ltiDecayClass`, `metricEntropy_ltiDecayClass_sub_isBigO`, `metricEntropy_ltiDecayClass_isEquivalent`, `tendsto_abs_metricEntropy_div`, `nonvacuity_ltiDecayClass_and_entropy` |
| `Papers/arxiv-2211.15466.lean` | Root Entry | Re-exports all modules in `Papers.arxiv_2211_15466` |
