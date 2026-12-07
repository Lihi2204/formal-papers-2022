# Physics Informed Neural Networks for Elliptic Equations with Oscillatory Differential Operators (`arXiv:2212.13531v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the neural tangent kernel (NTK) theory, asymptotic blow-up analysis, spectral eigenvalue bounds, and analytical two-scale benchmarks for physics-informed neural networks (PINNs) applied to elliptic equations with oscillatory differential operators, from Arnav Gangal, Luis Kim, and Sean P. Carney (`arXiv:2212.13531v2`, 2023-10-12).

## Formalization Notes

This document records the compiled-source statement discrepancies identified while formalizing Arnav Gangal, Luis Kim, and Sean P. Carney, *Physics informed neural networks for elliptic equations with oscillatory differential operators*, `arXiv:2212.13531v2` (`2023-10-12`, source staged from `multiscale_pinns.tex`). Each item cites the exact compiled source location, describes the discrepancy under the paper's standing assumptions, points to a formally verified Lean counterexample, and lists the repaired Lean theorem(s) proved under standard Lean axioms.

---

## Source & Attribution

- **Title**: *Physics informed neural networks for elliptic equations with oscillatory differential operators*
- **Author(s)**: Arnav Gangal, Luis Kim, Sean P. Carney
- **Copyright**: Copyright © 2022 Arnav Gangal, Luis Kim, Sean P. Carney (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.13531 (`arXiv:2212.13531`, version `arXiv:2212.13531v2`, submitted 2022-12-27, updated 2023-10-12); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Boundaries

- **Formalized version and compiled TeX scope**: The formalization targets the `arXiv:2212.13531v2` source staged from `multiscale_pinns.tex` (`2023-10-12`) up to `\end{document}`, excluding `%`-commented passages, `\begin{comment}` blocks in `introduction.tex`, `ntk_theory.tex`, and `forcing_functions.tex`, and the un-`\input`ed draft file `hybrid_multigrid.tex`.
- **Amended theorems and empirical exclusions**:
  - Four compiled-source statement discrepancies are recorded in `## Formalization Notes`, each accompanied by a formal Lean counterexample and sharp amended theorem(s). In particular, the 1-layer and multilayer NTK blow-up theorems (Theorem 3.2 and Theorem 3.3) and the spectral-radius corollary (Corollary 3.4) require corrected hypotheses (at least one nonzero collocation point for sequential blow-up, or a uniform positive lower bound on $|a'(x_\alpha / \epsilon)|$ near $0^+$ for the full $\epsilon \downarrow 0$ limit, plus a non-cancellation condition such as consistent per-layer weight signs or width $1$ in the multilayer case).
  - Empirical numerical experiments using DeepXDE, Glorot/normal random initialization, Adam/L-BFGS optimization trajectories, reported generalization errors/variances, and absent `figs/*.pdf` plots (`motivation.tex`, `numerical_results.tex`) lie outside the scope of this formalization; all analytical equations, loss functionals, spectral matrix identities, and eigenvalue bounds referenced in those sections are formalized.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2212_13531` and are re-exported by [`Papers/arxiv_2212_13531.lean`](Papers/arxiv_2212_13531/).

| Module | Source Correspondence | Main Contents |
|:--- |:--- |:--- |
| [`PinnLossesAndOperator.lean`](Papers/arxiv_2212_13531/PinnLossesAndOperator.lean) | `introduction.tex:30–40`, `motivation.tex:25–37`, `ntk_theory.tex:10–58, 150–198` | `genPinnLoss`, `darcyLoss`, `residualPde`, `residualB`, and `ellipticOp1D` with product-rule expansion (`ellipticOp1D_expanded`), scaling, and linearity. |
| [`NtkMatrixAndGradientFlow.lean`](Papers/arxiv_2212_13531/NtkMatrixAndGradientFlow.lean) | `ntk_theory.tex:59–124`, `lemma_proof.tex:1–41` | `coordDeriv`, NTK subblocks `ntkUU`, `ntkBB`, `ntkUB`, `ntkBU`, stacked block matrix `ntkMatrix`, symmetry/PSD of `ntkUU`/`ntkBB`, guarded scaled-transpose identity `ntkBU_eq_scale_transpose_ntkUB`, and `ntk_residual_evolution` (Lemma 3.1). |
| [`NtkGradientFlowWitnesses.lean`](Papers/arxiv_2212_13531/NtkGradientFlowWitnesses.lean) | `ntk_theory.tex:59–124`, `lemma_proof.tex:1–41` | Non-vacuity witness `ntk_residual_evolution_nonvacuity`, Lemma 3.1 `K^\epsilon_{bu}` counterexample `lem_ntk_Kbu_formula_counterexample`, and unscaled-`K_{bb}` sensitivity witness `lem_ntk_Kbb_missing_scale_counterexample`. |
| [`OneLayerArchitecture.lean`](Papers/arxiv_2212_13531/OneLayerArchitecture.lean) | `ntk_theory.tex:231–274` | 1-hidden-layer 1D neural network on `NeuralNetwork.ANN` (`OneLayerParam`, `oneLayerNet`, `oneLayerRealize`, `oneLayerFeature`), smoothness, and spatial/parameter derivatives. |
| [`OneLayerBlowup1D.lean`](Papers/arxiv_2212_13531/OneLayerBlowup1D.lean) | `ntk_theory.tex:231–385` | Periodic non-constant $C^1$ lemmas, guarded asymptotic dominance `IsAsympLargerThanEps`, and sharp repaired 1D blow-up theorems (`oneLayer_ntk_blowup_sequential`, `oneLayer_ntk_blowup_tendsto`, `oneLayer_gradientFlow_ntk_blowup`). |
| [`OneLayerBlowupND.lean`](Papers/arxiv_2212_13531/OneLayerBlowupND.lean) | `ntk_theory.tex:437–462` | $n > 1$ hidden-layer networks (`OneLayerNDParam`, `oneLayerNDRealize`), `ellipticOpND` + `ellipticOpND_expanded`, `nD_oneLayer_ntk_blowup_sequential`, and `nD_oneLayer_ntk_blowup_nonvacuity`. |
| [`OneLayerCounterexamples.lean`](Papers/arxiv_2212_13531/OneLayerCounterexamples.lean) | `ntk_theory.tex:231–274, 381–384` | Non-vacuity witnesses (`oneLayer_ntk_blowup_nonvacuity`, `oneLayer_ntk_blowup_tendsto_nonvacuity`) and Theorem 3.2 counterexamples (`main_thm_zero_collocation_counterexample`, `main_thm_non_sequential_counterexample`). |
| [`MultilayerDefs.lean`](Papers/arxiv_2212_13531/MultilayerDefs.lean) | `ntk_theory.tex:575–595`, `second_thm_proof.tex:1–26` | $\Lambda$-hidden-layer 1D architecture on `NeuralNetwork.ANNChain`/`NeuralNetwork.ANN` (`MultiLayerParam`, `mlAnn`, `mlRealize`, `mlHiddenEval`) and `ContDiff` regularity. |
| [`MultilayerCalculus.lean`](Papers/arxiv_2212_13531/MultilayerCalculus.lean) | `second_thm_proof.tex:27–31, 63–129` | Spatial derivatives (`deriv_mlHiddenEval_succ`), uniform $C^2$ bounds (`exists_uniform_c2_bound_mlHiddenEval`), parameter smoothness, and readout linearity (`coordDeriv_ellipticOp1D_mlOutWeight`). |
| [`MultilayerBlowup.lean`](Papers/arxiv_2212_13531/MultilayerBlowup.lean) | `ntk_theory.tex:575–601`, `second_thm_proof.tex:107–132` | Sharp repaired multilayer blow-up (`ml_ntk_blowup_of_deriv_domination`, `ml_ntk_blowup_consistent_sign`, `ml_ntk_blowup_width_one`, `ml_ntk_blowup_tendsto`, `ml_gradientFlow_ntk_blowup`). |
| [`MultilayerCounterexamples.lean`](Papers/arxiv_2212_13531/MultilayerCounterexamples.lean) | `ntk_theory.tex:575–601`, `second_thm_proof.tex:107–122` | Width-2 depth-2 sign-cancellation counterexample (`second_thm_cancellation_counterexample`) and non-vacuity witnesses (`multilayer_ntk_blowup_nonvacuity`, `ml_gradientFlow_ntk_blowup_nonvacuity`, `ml_ntk_blowup_tendsto_nonvacuity`). |
| [`OneLayerNtkExpansion.lean`](Papers/arxiv_2212_13531/OneLayerNtkExpansion.lean) | `numerical_results.tex:36–54` | Output-bias invariance (`coordDeriv_ellipticOp1D_oneLayerB1`, `coordDeriv_ellipticOp1D_mlOutBias`), corrected 1-layer $K^\epsilon_{uu}$ expansion `ntkUU_oneLayer_eq`, and formalization note counterexample `numerical_ntk_uu_missing_scale_counterexample`. |
| [`NtkSpectralBounds.lean`](Papers/arxiv_2212_13531/NtkSpectralBounds.lean) | `ntk_theory.tex:608–615`, `corollary_proof.tex`, `numerical_results.tex:78–89` | Corollary 3.4 spectral-radius divergence of PSD block $K^\epsilon_{uu}$ (`ml_ntkUU_eigenvalues_sq_blowup`, `tendsto_max_eigenvalue_of_diag_atTop`, `ml_ntkUU_eigenvalues_sq_blowup_nonvacuity`), Frobenius–singular-value–eigenvalue identities, and uniform $K_{bb}$ eigenvalue bounds (`oneLayer_ntkBB_eigenvalues_bounded`, `ml_ntkBB_eigenvalues_bounded`). |
| [`OscillatoryBenchmarks.lean`](Papers/arxiv_2212_13531/OscillatoryBenchmarks.lean) | `numerical_results.tex:57–58, 117–227`, `forcing_functions.tex:1–16` | Section 4.1 conductivity `darcyCoeff1` and Section 4.2 / Appendix C benchmarks (`regressionLoss`, `twoScaleExact`, `twoScalePoissonForcing`, `darcyCoeff2`, `twoScaleDarcyForcing`, `ellipticOp1D_twoScaleExact_eq`). |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2212_13531
lake exe axioms --module Papers.arxiv_2212_13531
```

## 1. Transposed Index Bounds and Scaled-Transpose Degeneracy in $K^\epsilon_{bu}$

- **Compiled source location (`arXiv:2212.13531v2`)**: `ntk_theory.tex:119–123` (Lemma 3.1).
- **Note**: Lemma 3.1 expresses $K^\epsilon_{bu} \in \mathbb{R}^{N_b \times N_c}$ as a scaled transpose of $K^\epsilon_{ub} \in \mathbb{R}^{N_c \times N_b}$ via
  $$(K^\epsilon_{bu})_{ij} = \frac{N_b}{\lambda} \frac{1}{N_c} (K^\epsilon_{ub})_{ji}, \qquad 1 \le i \le N_c, \,\, 1 \le j \le N_b.$$
  Two issues arise relative to the proof in `lemma_proof.tex:33–34`, where $(K^\epsilon_{bu})_{ij} = \frac{1}{N_c} \sum_{l=1}^{N_p} \partial_{\theta_l} u(s_i; \theta) \partial_{\theta_l} L^\epsilon u(x_j; \theta)$:
  1. The printed index ranges are swapped: for $(K^\epsilon_{bu})_{ij}$ and $(K^\epsilon_{ub})_{ji}$, the row index runs over $1 \le i \le N_b$ and the column index over $1 \le j \le N_c$.
  2. Expressing $K^\epsilon_{bu}$ as a scalar multiple of $(K^\epsilon_{ub})^T$ requires $\lambda \ne 0$ (and $N_b \ne 0$). At $\lambda = 0$, $K^\epsilon_{ub}$ vanishes identically whereas the direct inner-product block $K^\epsilon_{bu}$ derived in `lemma_proof.tex:33–34` is independent of $\lambda$ and need not vanish; hence no scalar multiple $c (K^\epsilon_{ub})^T$ can recover $K^\epsilon_{bu}$ or satisfy the residual gradient-flow ODE.
- **Formal counterexample**: `Papers.arxiv_2212_13531.lem_ntk_Kbu_formula_counterexample` in [`NtkGradientFlowWitnesses.lean`](Papers/arxiv_2212_13531/NtkGradientFlowWitnesses.lean), on a width-1 `Real.tanh` network with $N_c = 1$, $N_b = 2$, $\lambda = 0$, $a \equiv 1$, $f \equiv 1$, $g \equiv 0$: `ntkUB = 0` while `ntkBU ≠ 0`, so for every $c \in \mathbb{R}$, $c (K^\epsilon_{ub})^T \ne K^\epsilon_{bu}$ and replacing $K^\epsilon_{bu}$ by $c (K^\epsilon_{ub})^T$ violates the gradient-flow ODE (without any division by zero).
- **Formalized statement**: Direct inner-product definition `ntkBU`, gradient-flow law `ntk_residual_evolution`, and guarded scaled-transpose identity `ntkBU_eq_scale_transpose_ntkUB` (for $1 \le i \le N_b$, $1 \le j \le N_c$, $\lambda \ne 0$, and $N_b \ne 0$) in [`NtkMatrixAndGradientFlow.lean`](Papers/arxiv_2212_13531/NtkMatrixAndGradientFlow.lean).

---

## 2. Omitted Nonzero Collocation Point and Sequential Limit Scope in Theorem 3.2

- **Compiled source location (`arXiv:2212.13531v2`)**: `ntk_theory.tex:231–274, 381–384` (Theorem 3.2).
- **Note**: The stated conclusion claims the full right-hand limit
  $$\lim_{\epsilon \downarrow 0} \|K^\epsilon(t)\|_F = \infty \qquad \forall t \in \Upsilon$$
  without excluding $x_\alpha = 0$ and without requiring $a'(x_\alpha/\epsilon)$ to remain bounded away from $0$ as $\epsilon \downarrow 0$:
  1. **Zero collocation point**: If $N_c = 1$ and the sole collocation point is $x_1 = 0$, then $x_1 / \epsilon = 0$ for all $\epsilon > 0$. In particular, if $a'(0) = 0$ (e.g., $a(y) = 2 + \cos(2\pi y)$), the singular $\epsilon^{-1} a'(x_1/\epsilon)$ term vanishes identically for all $\epsilon > 0$, so $K^\epsilon(t)$ is constant in $\epsilon > 0$ and remains uniformly bounded.
  2. **Non-sequential limit failure**: Even with $x_\alpha \ne 0$, the proof in `ntk_theory.tex:381–384` constructs a specific monotone sequence $\epsilon_k \downarrow 0$ with $a'(x_\alpha/\epsilon_k) \ne 0$. Because any smooth periodic $a$ has critical points where $a' = 0$, along other sequences $\epsilon_k \downarrow 0$ hitting zeros of $a'(x_\alpha/\epsilon)$ (such as $\epsilon_k = 1/(k+1)$ for $a(y) = 2 + \cos(2\pi y)$ and $x_1 = 1$, when $W^{(1)} = 0$), the $1/\epsilon$ term vanishes and $\|K^{\epsilon_k}(t)\|_F$ stays bounded, giving a counterexample to the unqualified continuous limit $\epsilon \downarrow 0$.
- **Formal counterexamples**:
  - `Papers.arxiv_2212_13531.main_thm_zero_collocation_counterexample` in [`OneLayerCounterexamples.lean`](Papers/arxiv_2212_13531/OneLayerCounterexamples.lean) ($x_1 = 0 \in (-\pi, \pi)$, $a(y) = 2 + \cos(2\pi y) \in [1, 3]$, global stationary `tanh` gradient flow $u(x) = \tanh x$ on $[0, 1]$).
  - `Papers.arxiv_2212_13531.main_thm_non_sequential_counterexample` in [`OneLayerCounterexamples.lean`](Papers/arxiv_2212_13531/OneLayerCounterexamples.lean) ($x_1 = 1 \in (-\pi, \pi)$, $a(y) = 2 + \cos(2\pi y) \in [1, 3]$, global stationary gradient flow on $[0, 1]$, $\epsilon_k = 1/(k+1) \to 0^+$).
- **Formalized statement**:
  - Sequential blow-up under `∃ α, pts_c α ≠ 0`: `oneLayer_ntk_blowup_sequential` and `oneLayer_gradientFlow_ntk_blowup` in [`OneLayerBlowup1D.lean`](Papers/arxiv_2212_13531/OneLayerBlowup1D.lean) (using the non-degenerate asymptotic dominance predicate `IsAsympLargerThanEps`, proved equivalent to nonvanishing near $0^+$ plus $\epsilon / W^{(0)}_l(t) \to 0$ in `isAsympLargerThanEps_iff_eps_div`, with non-stationary witness `oneLayer_ntk_blowup_nonvacuity`).
  - Full $\epsilon \downarrow 0$ limit under a uniform lower bound $\delta \le |a'(x_\alpha/\epsilon)|$ near $0^+$ (e.g., $x_\alpha = 0$ with $a'(0) \ne 0$): `oneLayer_ntk_blowup_tendsto` in [`OneLayerBlowup1D.lean`](Papers/arxiv_2212_13531/OneLayerBlowup1D.lean) (witnessed by `oneLayer_ntk_blowup_tendsto_nonvacuity` in [`OneLayerCounterexamples.lean`](Papers/arxiv_2212_13531/OneLayerCounterexamples.lean)).

---

## 3. Hidden-Layer Summand Cancellation in Theorem 3.3 and Corollary 3.4

- **Compiled source location (`arXiv:2212.13531v2`)**: `ntk_theory.tex:575–615` (Theorem 3.3 and Corollary 3.4), `second_thm_proof.tex:107–122`, and `corollary_proof.tex`.
- **Note**: Beyond the two items noted for Theorem 3.2, Theorem 3.3 assumes only that every entry of each hidden weight matrix $W^{(l)}$ ($1 \le l \le \Lambda$) is asymptotically larger than $\epsilon^{1/\Lambda}$. When hidden layer widths exceed $1$, positive-magnitude weights can nevertheless have opposite signs so that the matrix-product chain rule expansion in `second_thm_proof.tex:93–106` cancels identically, forcing $\frac{d}{dx} u^{(\Lambda)}_\gamma \equiv 0$ and preventing NTK blow-up. Corollary 3.4 (`cor:spectral_radius`) inherits the exact same sign-cancellation, zero-collocation, and sequential-limit obstructions as Theorem 3.3.
- **Formal counterexample**: `Papers.arxiv_2212_13531.second_thm_cancellation_counterexample` in [`MultilayerCounterexamples.lean`](Papers/arxiv_2212_13531/MultilayerCounterexamples.lean), with $\Lambda = 2$, widths $d = (1, 2, 1)$, $\sigma = \tanh$, $W^{(1)} = (1, 1)^T$, $W^{(2)} = (1, -1)$, $b^{(1)} = b^{(2)} = 0$, $W^{(3)} = (0)$, $b^{(3)} = 0$, $x_1 = 1 \in (0, 2)$, and $a(y) = 2 + \cos(2\pi y) \in [1, 3]$: the network is stationary under gradient flow on $[0, 1]$, satisfies both $\epsilon^{1/2} / |W^{(l)}_{ij}| \to 0$ and $|W^{(l)}_{ij}| / \epsilon^{1/2} \to \infty$ as $\epsilon \to 0^+$, and strict uniform parameter bounds, yet $u^{(2)}_0 \equiv 0$, $K^\epsilon_{uu} = 0$ (so its spectral radius $\rho(K^\epsilon_{uu}) = 0$), $K^\epsilon_{ub} = 0$, $K^\epsilon_{bu} = 0$, and $\|K^\epsilon(t)\|_F = 1$ for every $\epsilon > 0$.
- **Formalized statement**:
  - Repaired multilayer blow-up theorems: `ml_ntk_blowup_of_deriv_domination` (direct derivative domination $|du^{(\Lambda)}_\gamma/dx|/\epsilon \to \infty$), `ml_ntk_blowup_consistent_sign` (uniform per-layer weight signs), `ml_ntk_blowup_width_one` (width-1 layers where summand cancellation cannot occur), `ml_ntk_blowup_tendsto` (witnessed by `ml_ntk_blowup_tendsto_nonvacuity`), and `ml_gradientFlow_ntk_blowup` (with non-stationary witness `ml_gradientFlow_ntk_blowup_nonvacuity`) in [`MultilayerBlowup.lean`](Papers/arxiv_2212_13531/MultilayerBlowup.lean) and [`MultilayerCounterexamples.lean`](Papers/arxiv_2212_13531/MultilayerCounterexamples.lean).
  - Repaired spectral-radius divergence (Corollary 3.4): `tendsto_max_eigenvalue_of_diag_atTop` and `ml_ntkUU_eigenvalues_sq_blowup` (where `eigenvalues₀ ⟨0, _⟩` equals the spectral radius of the real symmetric PSD block $K^\epsilon_{uu}$, proved via $\sum \lambda_i^2 \le N_c \lambda_{\max}^2$ as in `corollary_proof.tex`), with concrete non-vacuity witness `ml_ntkUU_eigenvalues_sq_blowup_nonvacuity` in [`NtkSpectralBounds.lean`](Papers/arxiv_2212_13531/NtkSpectralBounds.lean).

---

## 4. Missing $1 / N_c$ Factor in the 1-Layer $(K^\epsilon_{uu})_{ij}(t)$ Display

- **Compiled source location (`arXiv:2212.13531v2`)**: `numerical_results.tex:49–53`.
- **Note**: The displayed expansion for a 1-hidden-layer network of width $d$,
  $$(K^\epsilon_{uu})_{ij}(t) = \sum_{k=1}^d \Big( \partial_{W^{(1)}_k} L^\epsilon u(x_i) \partial_{W^{(1)}_k} L^\epsilon u(x_j) + \partial_{W^{(0)}_k} L^\epsilon u(x_i) \partial_{W^{(0)}_k} L^\epsilon u(x_j) + \partial_{b^{(0)}_k} L^\epsilon u(x_i) \partial_{b^{(0)}_k} L^\epsilon u(x_j) \Big),$$
  omits the leading factor $1 / N_c$ present in Lemma 3.1 (`ntk_theory.tex:98`) and noted in `numerical_results.tex:40`.
- **Formal counterexample**: `Papers.arxiv_2212_13531.numerical_ntk_uu_missing_scale_counterexample` (using `ntkUUNoScale`) in [`OneLayerNtkExpansion.lean`](Papers/arxiv_2212_13531/OneLayerNtkExpansion.lean), for $N_c = 2$, $N_b = 2$, $\lambda = 1$, $a \equiv 1$, $f \equiv 1$, $g \equiv 0$, and a width-1 `Real.tanh` network: `ntkUUNoScale ≠ ntkUU` and substituting `ntkUUNoScale` into the NTK block matrix violates the residual gradient-flow ODE.
- **Formalized statement**: `ntkUU_oneLayer_eq` in [`OneLayerNtkExpansion.lean`](Papers/arxiv_2212_13531/OneLayerNtkExpansion.lean).
