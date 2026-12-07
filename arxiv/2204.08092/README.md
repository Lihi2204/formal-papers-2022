# The Existence and Uniqueness of Solutions for Kernel-Based System Identification

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohammad Khosravi and Roy S. Smith, *The Existence and Uniqueness of
Solutions for Kernel-Based System Identification* (`arXiv:2204.08092v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Existence and Uniqueness of Solutions for Kernel-Based System Identification*
- **Author(s)**: Mohammad Khosravi, Roy S. Smith
- **Copyright**: Copyright © 2022 Mohammad Khosravi, Roy S. Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.08092 (`arXiv:2204.08092v1`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled mathematical definitions, lemmas, propositions, theorems, and
  corollaries from `main_existence.tex` (Sections 2–4 and
  Appendices A–C) in both discrete time ($\mathbb{Z}_+$) and continuous time ($\mathbb{R}_+$),
  plus infinite-dimensional Tuned/Correlated ($\mathbb{k}_{\mathrm{TC}}$) non-vacuity checks.

## Module Map

| Source Location | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (`sec_02_Notation.tex`) | `Papers/arxiv-2204.08092/Defs.lean` | `TimeCont`, `timeContMeasure`, `discConvApply`, `discConvCLM`, `contConvApply`, `contConvCLM` |
| Section 3, Def. 1 & Thm. 1 (`sec_03_Problem.tex`) | `Papers/arxiv-2204.08092/Defs.lean` | `kernelSection`, `IsDiscMercerKernel`, `IsContMercerKernel`, `IsRKHSWithKernel`, `MercerRKHS`, `FunctionSpaceRKHSStructure`, `existsUnique_functionSpaceRKHS` |
| Section 3, Thm. 2 & Integrable ⇒ Stable | `Papers/arxiv-2204.08092/StabilityAndRepresenter.lean` | `isDiscStableKernel_iff_rkhs_subset_l1`, `isContStableKernel_iff_rkhs_subset_l1`, `IsDiscIntegrableKernel.isDiscStableKernel`, `IsContIntegrableKernel.isContStableKernel` |
| Section 3, Thm. 3 (`thm:kernel_based_IR_identification`) | `Papers/arxiv-2204.08092/StabilityAndRepresenter.lean` | `discOutputKernelMatrix_posSemidef`, `contOutputKernelMatrix_posSemidef`, `strongConvexOn_discIdentObjective`, `strongConvexOn_contIdentObjective`, `discRepresenter_thm`, `contRepresenter_thm` |
| Section 4, Lem. 4, Cor. 5, Lem. 6 & Apps. A–C | `Papers/arxiv-2204.08092/KernelIntegration.lean` | `contKernelIntervalVec`, `existsUnique_mem_rkhs_int_kernel_interval`, `tendsto_dyadicRiemannSum_contKernelIntervalVec`, `inner_contKernelIntervalVec_eq_integrals`, `discKernelIntervalVec`, `existsUnique_mem_rkhs_sum_kernel_interval` |
| Section 4 (`eqn:vn` bounded step approximation) | `Papers/arxiv-2204.08092/StepApproximation.lean` | `ContStepFun`, `exists_contStepFun_seq_ae_tendsto_of_lp_top`, `exists_contStepFun_seq_shift` |
| Section 4, Thm. 7 (`thm:Lu_bounded`) & Cor. 8 (`thm:KRI_existence_uniquenes_solution`) | `Papers/arxiv-2204.08092/ConvolutionContinuity.lean` | `contConvRepresenter`, `contConv_continuous_and_representer`, `discConvRepresenter`, `discConv_continuous_and_representer`, `existsUnique_discIdentObjective_minimizer`, `existsUnique_contIdentObjective_minimizer` |
| Section 1 (`k_TC` examples & non-vacuity) | `Papers/arxiv-2204.08092/TunedCorrelatedWitness.lean` | `discTCKernel`, `contTCKernel`, `not_finiteDimensional_discMercerRKHS_discTCKernel`, `not_finiteDimensional_contMercerRKHS_contTCKernel`, `exists_infiniteDim_discTC_kri_solution`, `exists_infiniteDim_contTC_kri_solution` |
