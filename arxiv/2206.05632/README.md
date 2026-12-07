# Norm Inequalities Related to Heinz and Logarithmic Means (`arXiv:2206.05632v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Guanghua Shi, *"Norm Inequalities Related to Heinz and Logarithmic Means"* (`arXiv:2206.05632v1`).

## Source & Attribution

- **Title**: *Norm Inequalities Related to Heinz and Logarithmic Means*
- **Author**: Guanghua Shi (School of Mathematical Sciences, Yangzhou University, Yangzhou, Jiangsu, China)
- **Copyright**: Copyright © 2022 Guanghua Shi (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2206.05632 (`arXiv:2206.05632v1`, submitted 2022-06-11)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed without warranties of any kind; see Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2206_05632.lean` and `Papers/arxiv_2206_05632/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from `arXiv:2206.05632v1`, translating and formalizing the mathematical definitions, statements, and proofs of the preprint in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Formalization Notes

None.

## Mathematical Scope

All definitions, lemmas, theorems, corollaries, and introductory operator-norm inequalities of `arXiv:2206.05632v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2206_05632`, with no imported `megatheorem`s, no open-conjecture or conditional hypotheses, and no omitted sections.

- **Positive-definite functions and Euler products**: Positive definiteness of complex-valued functions on $\mathbb{R}$ is represented by `TauCeti.IsPositiveDefiniteSub`, whose kernel equivalence `TauCeti.isPositiveDefiniteSub_iff_posSemidef` matches positive semidefiniteness of $[\varphi(x_i - x_j)]$. Removable singularities at $x = 0$ for $\sinh(x)/x$, $\sinh(\alpha x)/\sinh(\beta x)$, $\beta x \cosh(\alpha x)/\sinh(\beta x)$, and $\tanh(x)/x$ are given their standard continuous analytic values at $0$ via `Real.sinhc`, `sinhRatio`, `coshSinhRatio`, and `tanhc`.
- **Scalar means, strong domination, and Drissi's criterion**: The logarithmic mean `Real.logMean` is reused from `PaperLib.Analysis.SpecialFunctions.LogarithmicMean`, and the Heinz mean `heinzMean`, the generalized logarithmic mean `genLogMean`, and the strong domination relation `IsStronglyDominatedBy` ($M \ll N$) are defined together with integral and logarithmic-difference representations and $\lim_{s \to 1/2} L_s(a, b) = a^{1/2} b^{1/2}$. The full necessity-and-sufficiency equivalence `isStronglyDominatedBy_heinzMean_logMean_iff` ($H_t \ll L \iff 1 / 4 \le t \le 3 / 4$) is proved via Bochner/Fourier nonnegativity and the cotangent series.
- **Unitarily invariant matrix norm inequalities**: Unitarily invariant norms are modeled via `TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)` over `[RCLike 𝕜]` ($\mathbb{R}$ or $\mathbb{C}$) for rectangular matrices `X : Matrix m n 𝕜` intertwining `A : Matrix m m 𝕜` and `B : Matrix n n 𝕜` (specializing immediately to square $n \times n$ matrices when `m = n`). Theorems 2.3, 2.4, 2.5, and Corollary 2.6 are proved for positive-definite matrices (`Matrix.PosDef`, covering all real parameters in Theorem 2.5), with positive-semidefinite extensions (`Matrix.PosSemidef`) established via fixed-eigenbasis perturbation for Theorems 2.3, 2.4, 2.5 (`0 ≤ s ≤ 1`), Corollary 2.6, and the classical Bhatia–Davis (1.1), Hiai–Kosaki (1.2), and Drissi (1.3) inequalities. Schur multiplier bounds in arbitrary unitarily invariant seminorms (Horn–Johnson, Theorems 5.5.18–5.5.19) are proved in `PaperLib/Analysis/Matrix/UnitarilyInvariantSchur.lean`.

## Section-to-Module Mapping

All Lean declarations below live in `namespace Papers.arxiv_2206_05632`:

| Paper Section / Result (`arXiv:2206.05632v1`) | Module | Main Lean Declarations |
| :--- | :--- | :--- |
| §1 Heinz mean $H_t$ and classical logarithmic mean $L$ | `Papers/arxiv_2206_05632/Means.lean` | `heinzMean`, `heinzMean_exp`, `Real.logMean` |
| §1 Strong domination $M \ll N$ and Drissi's criterion ($H_t \ll L \iff \frac{1}{4} \le t \le \frac{3}{4}$) | `Papers/arxiv_2206_05632/MeanDomination.lean`, `Papers/arxiv_2206_05632/DrissiCriterion.lean` | `IsStronglyDominatedBy`, `isStronglyDominatedBy_heinzMean_logMean`, `not_isStronglyDominatedBy_heinzMean_logMean_of_half_lt_abs`, `isStronglyDominatedBy_heinzMean_logMean_iff` |
| §1 Display (1.1) (Bhatia–Davis, 1993) | `Papers/arxiv_2206_05632/NormInequalities.lean` | `posSemidef_rpow_half_le_half_heinz`, `posSemidef_heinz_add_le_sylvester`, `posSemidef_heinz_le_sylvester_add` |
| §1 Display (1.2) (Hiai–Kosaki, 1999) | `Papers/arxiv_2206_05632/NormInequalities.lean` | `posSemidef_rpow_half_le_logMean_integral`, `posSemidef_logMean_integral_le_half_sylvester_add` |
| §1 Display (1.3) (Drissi, 2006) | `Papers/arxiv_2206_05632/NormInequalities.lean` | `posSemidef_heinz_le_two_mul_logMean_integral` |
| §2 Lemma 2.1(i)–(iii), Displays (2.1)–(2.2), and hyperbolic kernels | `Papers/arxiv_2206_05632/HyperbolicPosDef.lean` | `tendsto_euler_sinhc_prod`, `tendsto_euler_cosh_prod`, `isPositiveDefiniteSub_cosh_div_cosh_of_lt`, `isPositiveDefiniteSub_sinhRatio`, `isPositiveDefiniteSub_coshSinhRatio`, `isPositiveDefiniteSub_tanhc` |
| §2 Generalized logarithmic mean $L_s$ and Theorem 2.2(i)–(iii) | `Papers/arxiv_2206_05632/Means.lean`, `Papers/arxiv_2206_05632/MeanDomination.lean` | `genLogMean`, `genLogMean_eq_div_log_sub`, `genLogMean_zero`, `tendsto_genLogMean_half`, `isStronglyDominatedBy_heinzMean_genLogMean`, `isStronglyDominatedBy_heinzMean_heinzMean`, `isStronglyDominatedBy_genLogMean_genLogMean` |
| §2 Spectral Hadamard decompositions and perturbation limits | `Papers/arxiv_2206_05632/SpectralIntegral.lean` | `spectral_sandwich_eq`, `spectral_heinz_add_eq`, `spectral_heinz_sub_eq`, `spectral_genLogMean_integral_eq`, `tendsto_unitarilyInvariantSeminorm_of_tendsto_entry`, `tendsto_perturb_sandwich_entry`, `tendsto_perturb_integral_entry` |
| §2 Theorem 2.3 (Display (2.3)), Schur multiplier bound (2.4) | `Papers/arxiv_2206_05632/PosDefNormInequalities.lean`, `Papers/arxiv_2206_05632/NormInequalities.lean`, `PaperLib/Analysis/Matrix/UnitarilyInvariantSchur.lean` | `schur_multiplier_hadamard_le`, `posDef_heinz_le_genLogMean_integral`, `posSemidef_heinz_le_genLogMean_integral`, `Matrix.PosSemidef.unitarilyInvariantSeminorm_hadamard_le_sSup_re_diag_mul` |
| §2 Theorem 2.4 (Display (2.6)) | `Papers/arxiv_2206_05632/PosDefNormInequalities.lean`, `Papers/arxiv_2206_05632/NormInequalities.lean` | `posDef_genLogMean_integral_le_heinz`, `posSemidef_genLogMean_integral_le_heinz` |
| §2 Theorem 2.5 (Display (2.8)) | `Papers/arxiv_2206_05632/PosDefNormInequalities.lean`, `Papers/arxiv_2206_05632/NormInequalities.lean` | `posDef_heinz_sub_le`, `posSemidef_heinz_sub_le` |
| §2 Corollary 2.6 (Display (2.10)) | `Papers/arxiv_2206_05632/PosDefNormInequalities.lean`, `Papers/arxiv_2206_05632/NormInequalities.lean` | `posDef_heinz_sub_le_sylvester`, `posSemidef_heinz_sub_le_sylvester` |

## Verification

Build and audit the umbrella target from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2206_05632'
```
