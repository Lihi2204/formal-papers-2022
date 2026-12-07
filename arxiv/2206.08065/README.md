# Large-width asymptotics for ReLU neural networks with $\alpha$-Stable initializations (`arXiv:2206.08065v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stefano Favaro, Sandra Fortini, and Stefano Peluchetti, *Large-width asymptotics for ReLU neural networks with $\alpha$-Stable initializations* (`arXiv:2206.08065v3`, `FFP_ntk.tex`).

All numbered theorems and lemmas in the compiled paper are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), incorporating sharp verified repairs for five compiled statement discrepancies documented under `## Formalization Notes` below with explicit genuine-carrier counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2206_08065/ErrataCounterexamples.lean).

## Source & Attribution

- **Title**: *Large-width asymptotics for ReLU neural networks with $\alpha$-Stable initializations*
- **Author(s)**: Stefano Favaro, Sandra Fortini, Stefano Peluchetti
- **Copyright**: Copyright © 2022 Stefano Favaro, Sandra Fortini, Stefano Peluchetti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.08065 (`arXiv:2206.08065v3`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Complete compiled scope (`arXiv:2206.08065v3`)**: covers every compiled theorem (Theorems 1–5 and 17: `teo_priorlimit`, `grad_asy`, `th_grad_asy2`, `teo_ntk0`, `teo_ntk`, `th_clt`) and every compiled appendix lemma (Lemmas 6–16: `grad_asy_1`, `grad_asy_2`, `lem_joint`, `eig_1`, `eig_2`, `eig2`, `eig_3`, `lem_stab3`, `lem_stab4`, `lem_stab5`, `lem_stab6`), together with the coordinate-marginal scale formula (`hasLaw_coord_priorSpectralMeasure`), infinitely divisible and strict-stability equations (`eq_id`, `eq_stable_strict_convolutionPower_iff`, `eq_stable_strict_scaling_iff`, `eq_levy_symmetric`, `eq_levy_domain_of_attraction`), and global gradient-flow existence and linear-convergence witnessing (`exists_isGradientFlowTrajectory_orthonormal`, `teo_ntk_orthonormal_witness`).
- **Generalizations**: `th_grad_asy2`, `teo_ntk0`, and `teo_ntk` require `LinearIndependent ℝ X` (with `[NeZero k]`) without the redundant unit-norm assumption `∀ j, ‖X j‖ = 1` (jointly witnessed on `orthonormalInputs hkd` in `teo_ntk_orthonormal_witness`); `lem_stab6` establishes exit-ball containment along any gradient-flow trajectory without the redundant antecedent gradient bound.
- **Non-theorem content**: Figure 1 (`fig:shapes`, sample-path plots for $\alpha \in \{2.0, 1.5, 1.0, 0.5\}$ with $\tanh$ activation) and Section 4 (`sec4`, open discussion on kernel regression and deep $\alpha$-stable networks) contain no numbered theorems.

## Formalization Notes

Five compiled statements in `FFP_ntk.tex` (`arXiv:2206.08065v3`) require minor repairs under the standing hypotheses; each is counterexampled on genuine carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2206_08065/ErrataCounterexamples.lean) and formalized in sharp form across `Papers.arxiv_2206_08065`:

1. **Leading constants of $\Gamma_1^\ast$ and $\Gamma_2^\ast$ (Theorem 2, Equations (10)–(11), `FFP_ntk.tex:337-366`; Lemmas 6–7, `FFP_ntk.tex:700-714,755-767`, `arXiv:2206.08065v3`)**:
   - In Equation (10), the printed leading constant is $C_{\alpha/2}$ (`twoSidedStableTailConst (α / 2)`), whereas the exact polar tail normalization for the $m^{2/\alpha}$-rescaled sum of squared symmetric $\alpha$-stable weights against $(\alpha / 2)$-stable attraction yields $C_\alpha / C_{\alpha/2}$. Counterexamples `Papers.arxiv_2206_08065.erratum1a_spectralOne_constant_ne` and `Papers.arxiv_2206_08065.erratum1a_printed_spectralOne_not_tendsto` prove at $\alpha = 3 / 2$, $d = 1$, $k = 1$ with $x_0 = e_0$ that $C_{3/2} < C_{3/4}^2$ and `rescaledNTKOne` fails to converge weakly to the $(3 / 4)$-stable law with the printed spectral measure. The exact constant is formalized in `Papers.arxiv_2206_08065.ntkSpectralMeasureOne`, `Papers.arxiv_2206_08065.grad_asy_1`, and `Papers.arxiv_2206_08065.grad_asy`.
   - In Equation (11), the printed leading constant is $C_{\alpha/2}$, omitting both the numerator $C_\alpha$ and the factor $1/2$ from the one-sided positive tail $\mathbb{P}(w_{i0}^{(0)} > r^{1/\alpha}) \sim (C_\alpha / 2) r^{-\alpha}$; the exact leading constant is $C_\alpha / (2 C_{\alpha/2})$. Counterexamples `Papers.arxiv_2206_08065.erratum1b_spectralTwo_constant_ne` and `Papers.arxiv_2206_08065.erratum1b_printed_spectralTwo_not_tendsto` prove at $\alpha = 1$, $d = 1$, $k = 1$ with $x_0 = e_0$ that $C_1 / (2 C_{1/2}) = C_{1/2} / 2 \neq C_{1/2}$ and `rescaledNTKTwo` fails to converge weakly to the $(1 / 2)$-stable law with the printed spectral measure. The exact constant is formalized in `Papers.arxiv_2206_08065.ntkSpectralMeasureTwo`, `Papers.arxiv_2206_08065.grad_asy_2`, and `Papers.arxiv_2206_08065.grad_asy`.
2. **Printed pair in Lemma 8 (`FFP_ntk.tex:873-877`, line `876`, `arXiv:2206.08065v3`)**:
   - Line 876 prints $(\tilde H_m^{(1)}, \tilde H_m^{(1)})$ instead of $(\tilde H_m^{(1)}, \tilde H_m^{(2)})$, whereas the proof (`FFP_ntk.tex:878-950`) studies the joint pair $(\tilde H_m^{(1)}, \tilde H_m^{(2)})$. Counterexample `Papers.arxiv_2206_08065.erratum2_printed_lem_joint_false` proves at $\alpha = 1$, $d = 1$, $k = 1$ with $x_0 = e_0$ that `(rescaledNTKOne, rescaledNTKOne)` does not converge weakly to the independent product of the marginal $(1 / 2)$-stable laws. Theorems `Papers.arxiv_2206_08065.lem_joint_lp` and `Papers.arxiv_2206_08065.lem_joint` formalize the joint convergence of `(rescaledNTKOne, rescaledNTKTwo)`.
3. **Linear-independence hypothesis in Theorem 3 (`FFP_ntk.tex:370-380`, `arXiv:2206.08065v3`)**:
   - Line 371 refers only to the assumptions of Theorem 2 (which places no linear-independence assumption on $x_1, \dots, x_k$), whereas Appendix B.3 (`FFP_ntk.tex:973-1090`) assumes $x_1, \dots, x_k$ are linearly independent as in Theorem 5. Counterexample `Papers.arxiv_2206_08065.erratum3_th_grad_asy2_counterexample` constructs $d = 2$, $k = 2$ with $x_0 = x_1 = e_0$ and proves `minEigenvalue (rescaledNTK α m X W₀) ≤ 0` everywhere, so $\lambda_{\min}(\text{rescaledNTK}) > \lambda$ has probability $0$ for every $\lambda > 0$. Theorem `Papers.arxiv_2206_08065.th_grad_asy2` includes `LinearIndependent ℝ X` (with `[NeZero k]`).
4. **Support subspace of $\Gamma_2^\ast$ in Lemma 11 (`FFP_ntk.tex:1040-1042`, `arXiv:2206.08065v3`)**:
   - Lemma 11 asserts that $\tilde H_2^\ast(\alpha)$ is absolutely continuous on the full cone of $k \times k$ symmetric positive semi-definite matrices (dimension $k(k+1)/2$). Because `ntkSpectralMeasureTwo α X` is supported on at most $2d$ rank-one matrices `reluOuterMat X (± e_i)`, when their linear span has dimension strictly less than $k(k+1)/2$ the limiting law concentrates on a proper linear subspace and is singular with respect to $k(k+1)/2$-dimensional additive Haar measure. Counterexamples `Papers.arxiv_2206_08065.erratum4_eig2_not_absolutelyContinuous` and `Papers.arxiv_2206_08065.erratum4_eig2_ambient_not_absolutelyContinuous` prove this at $d = 2$, $k = 2$ with orthonormal inputs `X = ![e_0, e_1]` on `symmetricMatrixSubmodule 2` and `Matrix (Fin 2) (Fin 2) ℝ`. Theorem `Papers.arxiv_2206_08065.eig2` establishes absolute continuity restricted to `Submodule.span ℝ (ntkSpectralMeasureTwo α X).support`, which together with `Papers.arxiv_2206_08065.eig_3` preserves all downstream spectral and training-dynamics results.
5. **Diverging row-length hypothesis in Theorem 17 (`FFP_ntk.tex:1788-1796`, `arXiv:2206.08065v3`)**:
   - Theorem 17 states the triangular-array CLT equivalence for an i.i.d. array $(\xi_{nj})_{j=1,\dots,m_n}$ without assuming $m_n \to \infty$. Counterexample `Papers.arxiv_2206_08065.erratum5_th_clt_missing_diverging_rowLength` constructs explicit counterexamples at constant row length $m_n = 1$ in both directions. Theorems `Papers.arxiv_2206_08065.th_clt` and `Papers.arxiv_2206_08065.th_clt_self` supply `hm : Tendsto m atTop atTop`.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2206_08065.lean`](Papers/arxiv_2206_08065/) | Umbrella re-export of all paper modules |
| [`Defs.lean`](Papers/arxiv_2206_08065/Defs.lean) | `NNWeights`, `relu`, `reluNNOutput`, `rescaledNNOutput`, `gradW`, `ntkMatrix`, `rescaledNTKOne`, `rescaledNTKTwo`, `rescaledNTK`, positive semi-definiteness, chain rule |
| [`Initialization.lean`](Papers/arxiv_2206_08065/Initialization.lean) | `AlphaStableInit`, neuron/layer independence, `canonicalInit`, `canonicalSharedInit` |
| [`PriorLimit.lean`](Papers/arxiv_2206_08065/PriorLimit.lean) | `priorSpectralMeasure`, coordinate marginal scale, Theorem 1 (`teo_priorlimit`, `teo_priorlimit_shared`) |
| [`NTKSpectral.lean`](Papers/arxiv_2206_08065/NTKSpectral.lean) | `ntkSpectralMeasureOne`, `ntkSpectralMeasureTwo`, `ntkSpectralMeasureJoint`, activation-region equivalence |
| [`NTKLimitsOne.lean`](Papers/arxiv_2206_08065/NTKLimitsOne.lean) | First-layer polar tail and Lemma `grad_asy_1` |
| [`NTKLimitsTwo.lean`](Papers/arxiv_2206_08065/NTKLimitsTwo.lean) | Second-layer polar tail and Lemma `grad_asy_2` |
| [`NTKJointTail.lean`](Papers/arxiv_2206_08065/NTKJointTail.lean) | Joint `(H̃_m^(1), H̃_m^(2))` multivariate stable tail asymptotic |
| [`NTKLimits.lean`](Papers/arxiv_2206_08065/NTKLimits.lean) | Lemma `lem_joint` (`lem_joint_lp`, `lem_joint`) and Theorem 2 (`grad_asy`) |
| [`NTKSpectrum.lean`](Papers/arxiv_2206_08065/NTKSpectrum.lean) | Lemmas `eig_1`, `eig_2`, `eig2`, `eig_3` and Theorem 3 (`th_grad_asy2`) |
| [`GradientFlow.lean`](Papers/arxiv_2206_08065/GradientFlow.lean) | Frobenius/Weyl spectral bridge, `IsGradientFlowTrajectory`, exponential decay (`sq_norm_sub_rescaledNNOutput_le`) |
| [`TrajectoryExistence.lean`](Papers/arxiv_2206_08065/TrajectoryExistence.lean) | Lemma `lem_stab3`, deterministic exit-time bootstrap, global trajectory existence on `orthonormalInputs` |
| [`TrainingDynamics.lean`](Papers/arxiv_2206_08065/TrainingDynamics.lean) | Lemmas `lem_stab4`, `lem_stab5`, `lem_stab6`, Theorem 4 (`teo_ntk0`), Theorem 5 (`teo_ntk`), `teo_ntk_orthonormal_witness` |
| [`AppendixCLT.lean`](Papers/arxiv_2206_08065/AppendixCLT.lean) | Appendix A identities (`eq_id`, `eq_stable_*`, `eq_levy_*`) and Theorem 17 (`th_clt`) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2206_08065/ErrataCounterexamples.lean) | Genuine-carrier counterexamples for the five compiled statement discrepancies |

## Verification

- All modules in `Papers.arxiv_2206_08065` and the companion `PaperLib.Probability` modules compile with zero `sorry` placeholders under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and pass Lean's environment, module-system, and style checks.
