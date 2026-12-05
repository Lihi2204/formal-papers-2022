# On Disturbance Propagation in Vehicular Platoons with Different Communication Ranges

Formalization in Lean 4 of Chengshuai Wu, Meng Zhang, and Dimos V. Dimarogonas, *On Disturbance Propagation in Vehicular Platoons with Different Communication Ranges* (`arXiv:2212.07927v1`).

## Source & Attribution

- **Title**: *On Disturbance Propagation in Vehicular Platoons with Different Communication Ranges*
- **Author(s)**: Chengshuai Wu, Meng Zhang, Dimos V. Dimarogonas
- **Copyright**: Copyright © 2022 Chengshuai Wu, Meng Zhang, Dimos V. Dimarogonas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.07927 (`arXiv:2212.07927v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The mathematical definitions, lemmas, propositions, theorems, corollaries, and formation witnesses in Sections 2–6 of `arXiv:2212.07927v1` (Proposition 1 , Remark 1 , Lemma 1 , Proposition 2 , Example 1 , Theorem 3 , Corollary 1 , Definition 1 , Section 5 closed-loop cascade and fixed-`n` Theorem 4  results, Remark 7, and the Section 6 nonlinear `tanh`-plus-linear formation model `tanhLinearFormation_isContractiveFormation`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.
As documented below under `## Refuted Key Results`, the uniform-in-`n` hypothesis combination in Theorem 4 (`platoon.tex:889-898`) is unsatisfiable and is refuted in Lean rather than proved conditionally.
The Section 6 numerical plot (`Fig. 1`) is out of scope.

## Formalization Notes

1. **Theorem 4 (, `platoon.tex:889-898`, `arXiv:2212.07927v1`)**: Definition 1 requires the spacing-error bound to hold for all platoon lengths $n \in \mathbb{N}_+$ with platoon-length-independent class-$\mathcal{K}$ gains $\alpha_1, \alpha_2$, while Theorem 4 simultaneously invokes the uniform derivative bound `\eqref{eq:cntj1}` ($\max\{|\partial d_i/\partial x_i|, |\partial d_i/\partial x_{i+1}|\} \le c$) and the telescoping step condition `\eqref{eq:cntjx1}` ($\partial d_1/\partial x_1 + \partial d_1/\partial x_2 \ge \eta > 0$ and $\partial d_{i+1}/\partial x_{i+1} + \partial d_{i+1}/\partial x_{i+2} - (\partial d_i/\partial x_i + \partial d_i/\partial x_{i+1}) \ge \eta$). Since $\partial d_n/\partial x_{n+1} = 0$ (`platoon.tex:382`), telescoping yields $\partial d_n/\partial x_n \ge n \eta$, forcing $n \eta \le c$ (`Papers.arxiv_2212_07927.heterogeneousContractiveFormation_n_mul_le`) and yielding a contradiction at $n = \lfloor c / \eta \rfloor + 2$ (`Papers.arxiv_2212_07927.not_forall_isHeterogeneousContractiveFormation`). Under the fixed-`n` setting (allowing $c$ to depend on $n$), the standing hypotheses are non-vacuous (`isHeterogeneousContractiveFormation_nonvacuous`), and both the matrix measure bound `lpLogNorm_top_jacobianF1_le` and the fixed-`n` Carathéodory $L^\infty$ ISS bound `linfty_iss_bound_of_heterogeneous_protocol` hold without obstruction.
2. **Essential-supremum ($L^\infty$) disturbances and Carathéodory solutions**: Following Section 2 (`platoon.tex:272`), Corollary 1 (`platoon.tex:810`), and Definition 1 (`platoon.tex:864`), `semiGlobal_overshoot_bound`, `overshoot_sqrt_ceil_scaling`, `IsLInftyStringStable`, and `linfty_iss_bound_of_heterogeneous_protocol` are stated for essentially bounded measurable disturbances (`eLpNorm ... ⊤ < ⊤`, `signalEssSupNormOn`) and Carathéodory integral solutions, covering piecewise-constant leader accelerations such as Section 6's `v₀(t)`. `IsClassK` explicitly includes `ContinuousOn α (Ici 0)` in addition to `α 0 = 0` and `StrictMonoOn α (Ici 0)`.
3. **Theorem and remark numbering**: In `platoon.tex` (`\newtheorem{Proposition}[Theorem]{Proposition}` at line 111), `Proposition` and `Theorem` share one counter, so  is **Theorem 3** and  is **Theorem 4**; similarly 's linear protocol remark is **Remark 7**.

## Refuted Key Results

- **Theorem 4 (, `platoon.tex:889-898`, `arXiv:2212.07927v1`)**: Refuted by `Papers.arxiv_2212_07927.heterogeneousContractiveFormation_n_mul_le` (proving `(n : ℝ) * η ≤ c` for any fixed `n ≥ 1`) and `Papers.arxiv_2212_07927.not_forall_isHeterogeneousContractiveFormation` (proving `¬ ∀ (n : ℕ) [NeZero n], IsHeterogeneousContractiveFormation (d n) (e n) η c` for any `η > 0`), with standing-hypothesis non-vacuity for every fixed `n ≥ 1` proved in `Papers.arxiv_2212_07927.isHeterogeneousContractiveFormation_nonvacuous`.

Downstream results not formalized (depend on refuted ): the uniform-in-`n` `IsLInftyStringStable` conclusion (`platoon.tex:889-898`) is omitted; the sound fixed-`n` steps (`lpLogNorm_top_jacobianF1_le` and `linfty_iss_bound_of_heterogeneous_protocol`) and Remark 7 (`linearHeterogeneous_isHeterogeneousContractiveFormation`) are formalized.

## Module Overview

| Source Section | Paper Results | Lean 4 Module | Key Declarations |
| --- | --- | --- | --- |
| Section 2 | Truncation norms, Proposition 1, Remark 1 | `Papers/arxiv_2212_07927/ContractionISS.lean` | `truncUp`, `truncFrom`, `truncIcc`, `signalSupNorm`, `signalSupNormOn`, `signalEssSupNorm`, `signalEssSupNormOn`, `norm_le_exp_add_integral_of_fderiv_logNorm_le`, `norm_le_iss_sharp_of_fderiv_logNorm_le`, `norm_le_iss_of_fderiv_logNorm_le`, `norm_le_iss_of_eq_add_intervalIntegral`, `norm_le_exp_add_split_integral_of_eq_add_intervalIntegral` |
| Section 3 & 4.1 | Platoon model `\eqref{eq:platoon}`, control law `\eqref{eq:placon}`, reformulation `\eqref{eq:xsys}`–`\eqref{eq:ysys}`, Lemma 1 | `Papers/arxiv_2212_07927/PlatoonDynamics.lean` | `IsContractiveFormation`, `spacing`, `controlAccel`, `zCoord`, `hMap`, `yCoord`, `fVec`, `matG`, `matA`, `platoon_closedLoop_reformulation`, `lpLogNorm_top_jacobianF_le`, `logNorm_fderiv_fVec_le` |
| Section 4.1 | Block partition `m = ⌈n / r⌉`, composite `(ℓ^∞, D-ℓ^2)` norm `\eqref{eq:normstar}` | `Papers/arxiv_2212_07927/StarNorm.lean` | `numBlocks`, `numBlocks_eq_ceil`, `blockOf`, `blockIndices`, `ValidStarWeights`, `blockLInfNorm`, `StarNormSpace`, `starNormCLM`, `norm_toStarNorm_le_sqrt_mul_top`, `mul_abs_le_norm_toStarNorm` |
| Section 4.1 | Proposition 2, Example 1 (, `\eqref{eq:mu2b}`) | `Papers/arxiv_2212_07927/FastLayerStability.lean` | `barJacobian`, `exists_starNorm_contraction_rate`, `unitShiftB`, `unitShiftB_sym_eigenvalue`, `lpLogNorm_two_unitShiftB_eq` |
| Section 4.2 & 6 | Mixed norm `‖G‖_{∞,*}`, Theorem 3, Corollary 1, Section 6 nonlinear witness | `Papers/arxiv_2212_07927/MainOvershoot.lean` | `gStarToTopCLM`, `semiGlobal_overshoot_bound`, `overshoot_sqrt_ceil_scaling`, `tanhLinearMap`, `tanhLinearFormation_isContractiveFormation` |
| Section 5 | Definition 1, control law `\eqref{eq:placonv0}`, Theorem 4, Remark 7 | `Papers/arxiv_2212_07927/StringStability.lean` | `lumpedError`, `IsClassK`, `IsLInftyStringStable`, `controlAccelV0`, `fVec1`, `heterogeneous_closedLoop_reformulation`, `IsHeterogeneousContractiveFormation`, `lpLogNorm_top_jacobianF1_le`, `heterogeneousContractiveFormation_n_mul_le`, `not_forall_isHeterogeneousContractiveFormation`, `isHeterogeneousContractiveFormation_nonvacuous`, `linfty_iss_bound_of_heterogeneous_protocol`, `linearHeterogeneous_isHeterogeneousContractiveFormation` |
