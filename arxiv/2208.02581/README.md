# A Mass Transport Approach to the Optimization of Adapted Couplings of Real Valued Random Variables (`arXiv:2208.02581v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A mass transport approach to the optimization of adapted couplings of real valued random variables*
- **Author(s)**: Rémi Lassalle
- **Copyright**: Copyright © 2022 Rémi Lassalle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.02581 (`arXiv:2208.02581v2`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This repository directory provides a complete, `sorry`-free Lean 4 formalization of Rémi Lassalle's preprint *A mass transport approach to the optimization of adapted couplings of real valued random variables* (`arXiv:2208.02581v2`, compiled source `AdaptedCouplArxivV2.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, lemmas, propositions, theorems, corollaries, remarks, and worked examples from Sections 1–4 and Figures 1–4 of the paper are formalized inside `namespace Papers.arxiv_2208_02581`.

## Module Structure

| Module | Paper Section(s) | Main Formalized Results |
| :--- | :--- | :--- |
| `Papers.arxiv_2208_02581.CausalTransport` | Section 2 | Measure completions $\mathcal{G}^\mu$ (`nullCompletion`), the canonical real-line filtration $(\mathcal{B}_t(\mathbb{R}))_{t \in \mathbb{R}}$ (`stoppedSigma`, `stoppedFiltration`), transport kernels `IsTransportKernel`, kernel evaluations `kernelPhi`, and conditional CDFs `condCdf`. |
| `Papers.arxiv_2208_02581.CausalPlan` | Section 1, Section 3.1, Figure 2 | Waiting-time condition `IsWaitingTimeFor`, adapted couplings `IsAdaptedCoupling` and $Cpl_a(\eta, \nu)$ (`IsAdaptedCouplingOf`), plan-generated filtration `planFiltration`, causal transport plans $\Pi_c(\eta, \nu)$ (`IsCausalPlan`), Lemma 3.1 (`isCausalPlan_tfae`), and the Figure 2 mixture plan (`figure2MixturePlan_eq_sum`, `isCausalPlan_figure2_mixture`). |
| `Papers.arxiv_2208_02581.Deterministic` | Section 3.2, Figure 3 | Deterministic plans $\gamma_T$ (`deterministicPlan`), adapted maps (`IsAdaptedMap`), Lemma 3.2 (`lemma243_part1`–`lemma243_part4`), Theorem 3.1 (`isAdaptedMap_iff_or`), the unnumbered remark after Theorem 3.1 (`isAdaptedMap_case2_iff_exists_nonneg`), Figure 3 examples, Corollary 3.1 (`isAdaptedMap_iff_ae_le_of_noAtoms`), and Example 3.1 (`isAdaptedMap_affine_gaussian`, `isAdaptedMap_affine_exp`). |
| `Papers.arxiv_2208_02581.Coupling` | Section 4 | Equivalence of $\Pi_c(\eta, \nu)$ and $Cpl_a(\eta, \nu)$ (`exists_isAdaptedCouplingOf_of_isCausalPlan`, `isCausalPlan_map_of_isAdaptedCoupling`), weak closedness and compactness of $\Pi_c(\eta, \nu)$, existence and equivalence of optimal adapted couplings (`exists_isMinOn_isCausalPlan`, `exists_isCausalPlan_eq_causalOptimalCost`, `exists_isAdaptedCouplingOf_optimal`), and restricted $c$-cyclical monotonicity from the unnumbered remark after Example 4.2 (`restricted_cyclical_monotonicity_of_isMinOn_isCausalPlan`). |
| `Papers.arxiv_2208_02581.Examples` | Section 4, Figure 4, Examples 4.1–4.2 | Brownian first-passage times $(T_a, T_b)$ (`brownianPassageTime_eq_sInf_eq`, `brownianPassageTime_eq_add_shifted`, `indepFun_brownianPassageTime_shifted`, `isTransportKernel_levyMeasure_brownianPassageTime`, `condCdf_levyMeasure_eq_brownianPassageCondCdf`, `isCausalPlan_brownianPassageTime`), Figure 4 conditional CDF formula (`brownianPassageCondCdf`), and Poisson process jump times $(T_n, T_{n+p})$ with Gamma laws and optimal $|x - y|$ causal transport (`isCausalPlan_poissonJumpTime`, `isMinOn_abs_poissonJumpTime`). |
| `Papers.arxiv_2208_02581` | Umbrella | Re-exports all five modules above. |

## Source Correspondence

| Paper Item (`AdaptedCouplArxivV2.tex`) | Lean Declaration (`Papers.arxiv_2208_02581`) |
| :--- | :--- |
| Definition 1.1 (with Eq. (1.1)) | `IsWaitingTimeFor`, `IsAdaptedCoupling`, `IsAdaptedCouplingOf` |
| Section 1 properties (independence, dominance, censoring, submartingales) | `isAdaptedCoupling_of_indepFun`, `isAdaptedCoupling_of_ae_le`, `isAdaptedCoupling_min_of_isWaitingTimeFor`, `ae_le_condExp_of_ae_le_waitingTime`, `ae_le_condExp_of_waitingTime_le`, `exists_isAdaptedCoupling_not_ae_le_condExp` |
| Section 2 ($\mathcal{G}^\mu$, $\mathcal{B}_t(\mathbb{R})$, $\rho_t$, $Q^x_\gamma$, $F^\gamma_x$) | `nullCompletion`, `stoppedSigma`, `stoppedFiltration`, `stoppedSigma_eq_comap_min`, `IsTransportKernel`, `kernelPhi`, `condCdf` |
| Definition 3.1 | `planRawSigma`, `planFiltration`, `IsCausalPlan` |
| Lemma 3.1 (with Eqs. (3.1)–(3.3)) | `planFiltration_eq_iSup_stoppedSigma`, `isCausalPlan_iff_condExp`, `isCausalPlan_tfae` |
| Figure 2 | `figure2MixtureKernel`, `figure2MixturePlan`, `figure2MixturePlan_eq_sum`, `isCausalPlan_figure2_mixture`, `isCausalPlan_figure2_concrete` |
| Section 3.2 (Eq. (3.4)) | `deterministicPlan`, `detPlanFiltration`, `IsAdaptedMap`, `planFiltration_deterministicPlan_eq`, `isAdaptedMap_iff_isCausalPlan` |
| Lemma 3.2 | `lemma243_part1`, `lemma243_part2`, `lemma243_part3`, `lemma243_part4` |
| Theorem 3.1 | `isAdaptedMap_iff_or` |
| Unnumbered remark after Theorem 3.1 | `isAdaptedMap_case2_iff_exists_nonneg` |
| Figure 3 | `isAdaptedMap_const_700`, `isAdaptedMap_fig2_piecewise`, `isAdaptedMap_fig3_quadratic`, `isAdaptedMap_fig5_cos` |
| Corollary 3.1 | `isAdaptedMap_iff_ae_le_of_noAtoms` |
| Example 3.1 | `isAdaptedMap_affine_gaussian`, `isAdaptedMap_affine_exp` |
| Theorem 4.1 | `exists_isAdaptedCouplingOf_of_isCausalPlan`, `isCausalPlan_map_of_isAdaptedCoupling` |
| Corollary 4.1 (with Eqs. (4.1)–(4.2)) | `causalOptimalCost`, `exists_isMinOn_isCausalPlan`, `exists_isCausalPlan_eq_causalOptimalCost`, `isCausalPlan_attains_iff_exists_isAdaptedCouplingOf`, `exists_isAdaptedCouplingOf_optimal` |
| Example 4.1 & Figure 4 | `brownianPassageTime`, `brownianPassageTime_eq_sInf_eq`, `brownianPassageTime_eq_add_shifted`, `indepFun_brownianPassageTime_shifted`, `isTransportKernel_levyMeasure_brownianPassageTime`, `brownianPassageCondCdf`, `condCdf_levyMeasure_eq_brownianPassageCondCdf`, `isAdaptedCoupling_brownianPassageTime`, `isCausalPlan_brownianPassageTime`, `exists_gluedWiener_brownianPassage_causalPlan` |
| Example 4.2 (Poisson jump times) | `poissonJumpTime`, `hasLaw_poissonJumpTime_n`, `hasLaw_poissonJumpTime_add`, `isCausalPlan_poissonJumpTime`, `isMinOn_abs_poissonJumpTime`, `exists_poissonLaw_jumpTime_optimalCausalPlan` |
| Unnumbered remark after Example 4.2 (with Eq. (4.3)) | `restricted_cyclical_monotonicity_of_isMinOn_isCausalPlan` |

## Formalization Notes

None.
