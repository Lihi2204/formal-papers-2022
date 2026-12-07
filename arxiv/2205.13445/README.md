# Mutual Information Divergence: A Unified Metric for Multimodal Generative Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, identities, and proofs in Jin-Hwa Kim, Yunji Kim, Jiyoung Lee, Kang Min Yoo, and Sang-Woo Lee, *Mutual Information Divergence: A Unified Metric for Multimodal Generative Models* (`arXiv:2205.13445v1`).

## Source & Attribution

- **Title**: *Mutual Information Divergence: A Unified Metric for Multimodal Generative Models*
- **Author(s)**: Jin-Hwa Kim, Yunji Kim, Jiyoung Lee, Kang Min Yoo, Sang-Woo Lee
- **Copyright**: Copyright © 2022 Jin-Hwa Kim, Yunji Kim, Jiyoung Lee, Kang Min Yoo, Sang-Woo Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.13445 (`arXiv:2205.13445v1`); arXiv cs.CV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2205_13445` and are re-exported by [`Papers/arxiv_2205_13445.lean`](Papers/arxiv_2205_13445/):

- [`Papers/arxiv_2205_13445/GaussianMI.lean`](Papers/arxiv_2205_13445/GaussianMI.lean) — Continuous Gaussian mutual information, Gaussian point-wise mutual information (PMI), covariance regularization, and density/moment derivations (`Sections 3.1–3.2`, `Section 4.2`, `Appendix A.1`):
  - `regCovMatrix`, `regCovMatrix_def`, `posDef_regCovMatrix`: diagonal covariance regularization $\tilde{\Sigma} = \Sigma + \varepsilon I$ preserving positive definiteness for $\varepsilon > 0$ (`4_experiment.tex`, Section 4.2, line 103).
  - `gaussianMutualInfo`, `gaussianMutualInfo_def`, `gaussianMutualInfo_nonneg`: closed-form Gaussian continuous mutual information $I(\mathbf{X}; \mathbf{Y}) = \frac{1}{2} \log((\det \Sigma_{\mathbf{x}} \det \Sigma_{\mathbf{y}}) / \det \Sigma_{\mathbf{z}})$ and nonnegativity via Fischer's determinant inequality (`3_method.tex`, Section 3.1, Equation 3; `appendix.tex`, Appendix A.1, Equation 9).
  - `gaussianPMI`, `gaussianPMI_def`, `gaussianPDFReal_eq_paper_formula`, `log_ratio_gaussianPDFReal_eq_gaussianPMI`: Gaussian PMI and its derivation from the log-ratio of multivariate Gaussian densities (`3_method.tex`, Equations 2 & 4; `appendix.tex`, Appendix A.1, Equations 11–12 & 15).
  - `integral_mahalanobisSq_multivariateGaussian`, `sample_mahalanobisSq_centered_eq_card`: population and centered-sample trace derivations that the expected squared Mahalanobis distance equals the ambient dimension $D$ (`appendix.tex`, Appendix A.1, Equation 13).
  - `integrable_gaussianPMI_multivariateGaussian`, `integral_gaussianPMI_self`, `toReal_mutualInfo_multivariateGaussian`: vanishing of the expected Mahalanobis correction under the joint Gaussian law and exact equality with `InformationTheory.mutualInfo` (`3_method.tex`, Equations 1 & 3, line 41; `appendix.tex`, Appendix A.1, Equations 9–10, 12 & 14).

- [`Papers/arxiv_2205_13445/MIDDecomposition.lean`](Papers/arxiv_2205_13445/MIDDecomposition.lean) — Mutual Information Divergence (MID), bias–variance decomposition, and Kullback–Leibler divergence decomposition (`Section 3.3`, `Appendices A.2–A.3`):
  - `gaussianMID`, `gaussianMID_def`, `gaussianMID_eq_mutualInfo_add_half_integral`, `empiricalGaussianMID`, `empiricalGaussianMID_def`, `empiricalGaussianMID_eq_mutualInfo_add_half_avg`: population and finite-sample MID as expected `gaussianPMI` over evaluating samples (`3_method.tex`, Section 3.3, Equation 5, lines 80–82).
  - `integral_mahalanobisSq_eq_bias_variance`, `empirical_mahalanobisSq_eq_bias_variance`, `integral_mahalanobisSq_eq_card_of_same_moments`: population and finite-sample matrix-trace bias–variance decompositions of expected squared Mahalanobis distance (`3_method.tex`, Equation 6, line 64; `appendix.tex`, Appendix A.2, Equations 16–22).
  - `toReal_klDiv_multivariateGaussian_paper_form`, `gaussianMID_eq_klDiv_general`, `gaussianMID_eq_klDiv_same_condition`, `gaussianMID_self_eq_gaussianMutualInfo`: Duchi's Gaussian KL formula, general and shared-condition decompositions of MID into evaluation mutual information plus marginal and joint Gaussian KL divergences, and reduction of MID to mutual information on reference samples (`3_method.tex`, Equation 7, line 46; `4_experiment.tex`, line 69; `appendix.tex`, Appendix A.3, unnumbered Duchi KL formula & Equations 23–25).
  - `nonvacuity_correlated_bivariate_mid`: joint non-vacuity witness on a non-degenerate correlated bivariate normal distribution over `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`.

## Scope

- **Scope**: Formalizes all mathematical definitions, equations, and proofs in `arXiv:2205.13445v1` (`Sections 3.1–3.3`, `Section 4.2`, and `Appendices A.1–A.3`). Empirical benchmark runs, correlation tables, and human-judgment experiments (`Section 4` and `Appendices B–G`) are empirical evaluations rather than mathematical theorems.

## Formalization Notes

- **General finite index types**: While the paper states its formulas for equal-dimensional feature spaces $\mathbb{R}^D \times \mathbb{R}^D$, the Lean formalization generalizes all definitions and theorems to arbitrary finite index types `ι` and `κ` (with joint space `EuclideanSpace ℝ (ι ⊕ κ)`), recovering the paper's setting when `Fintype.card ι = Fintype.card κ = D`.
- **Population vs. empirical expectations**: In Appendix A.1, Equation (13) and Appendix A.2, Equations (16)–(22), the paper moves fluidly between population expectations and finite-sample matrix traces. The formalization makes both explicit and proves both versions: population expectations over square-integrable probability measures `Q` (`integral_mahalanobisSq_multivariateGaussian`, `gaussianMID`, `integral_mahalanobisSq_eq_bias_variance`) and finite-sample identities for $N > 0$ samples (`sample_mahalanobisSq_centered_eq_card`, `empiricalGaussianMID`, `empirical_mahalanobisSq_eq_bias_variance`).
- **Axioms and completeness**: All theorems are proved completely with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
