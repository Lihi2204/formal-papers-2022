# Theoretical Analysis of Adam Using Hyperparameters Close to One Without Lipschitz Smoothness

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hideaki Iiduka, *"Theoretical analysis of Adam using hyperparameters close to one without Lipschitz smoothness"*, `arXiv:2206.13290v1` (https://arxiv.org/abs/2206.13290).

## Scope

- **Paper coverage**: Covers Section 2 (problem setup, assumptions `(S1)`–`(S3)` and `(A1)`–`(A2)`, stationary-point characterization from Section 1.2.1 line 233 and Section 2.1 line 373, and Algorithm 1), Section 3.1 (Theorem 3.1, upper-bound constant monotonicities and Eq. (3.2), Corollary 3.1, Theorem 3.2, and Corollary 3.2), Section 3.2 (Theorem 3.3, rate decomposition Eq. (3.4), Theorem 3.4, Theorem 3.5, Theorem 3.6, and optimal square-root rate specializations), and Appendix A (Lemmas A.1–A.8). Section 4 (*Conclusion and Future Work*) consists of narrative summary prose with no mathematical statements; the source paper contains no figures or empirical plots.
- **Domain guard note**: In Theorem 3.2, the diminishing momentum parameter $\beta_{1k} = 1 - k^{-b_1}$ vanishes at `k = 1` (`1^{b_1} - 1 = 0` in the denominator of `D_1, D_2, D_3, D_5`), so the finite-step inequalities in `StochasticAdam.thm_d1` are stated for `2 ≤ k` while Corollary 3.2 (`StochasticAdam.cor_2`) holds on `Filter.atTop` as in the source. See Formalization Notes below for two intermediate Appendix A proof-step discrepancies and their repairs.

## Canonical Carriers

- **Euclidean parameter space & `C^1` objective**: `EuclideanSpace ℝ (Fin d)`, `ContDiff ℝ 1 f`, and `gradient f` from `Mathlib`, without assuming convexity or Lipschitz continuity of `gradient f`.
- **Preconditioning matrices & weighted norms**: `Matrix (Fin d) (Fin d) ℝ`, `Matrix.diagonal`, and `⟪x, (Matrix.diagonal w).toEuclideanLin y⟫_ℝ` from `Mathlib`, together with `Matrix.weightedNorm` from `PaperLib.Analysis.Matrix.WeightedNorm`.
- **Probability & stochastic oracle**: `Measure Ω`, `IsProbabilityMeasure μ`, `Integrable`, `MemLp`, and `ProbabilityTheory.iIndepFun` from `Mathlib`.
- **Asymptotic upper limits**: `Filter.limsup ... Filter.atTop`, guarded by explicit `IsBoundedUnder` and `IsCoboundedUnder` proofs in `WithoutMonotoneCond.lean`.
- **Core Adam state transition**: `Optimization.AdamParams`, `Optimization.AdamState`, `Optimization.adamFirstMomentHat`, `Optimization.adamSecondMomentHat`, and `Optimization.adamStep` from `PaperLib.Optimization.FirstOrder.Adam` (`ε = 0` exact Algorithm 1 specialization).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2206_13290/Defs.lean` | Diagonal inner products and norms (bridged to `Matrix.weightedNorm`), `expectedLoss`, `empiricalLoss`, `miniBatchGrad`, `IsStationaryPoint`, `StochasticAdam` (Algorithm 1), `IsMonotoneSecondMomentHat` (Eq. (1.10)), and hyperparameter schedules (`constLr`, `diminishingLr`, `diminishingLrZero`, `diminishingBeta1`, `diminishingBeta2`). |
| `Papers/arxiv_2206_13290/Errata.lean` | Discrete Cesaro power-sum bounds (`sum_rpow_neg_le_one_add_log`, `cesaro_rpow_neg_le_of_log_le`, `cesaro_rpow_neg_le_div_one_sub`), crossover inequality `inv_nat_lt_half_one_sub_of_log_gt`, and machine-checked counterexamples and adjusted formulations for the Appendix A.7 power-sum integral estimate and the Appendix A.4 exponent combination in Theorem 3.2. |
| `Papers/arxiv_2206_13290/StochasticOracle.lean` | Filtration measurability (`pastFiltration`), mini-batch independence (`indepFun_params_batch`), conditional unbiasedness (`integral_inner_param_sub_grad_eq`), variance reduction `σ^2 / b` (`integral_norm_grad_sub_sq_le`), and `L^2` moment bounds (`memLp_firstMoment`, `integral_norm_firstMoment_sq_le_pow`). |
| `Papers/arxiv_2206_13290/AppendixLemmas.lean` | Appendix A one-step recursion and finite-step moment/gradient bounds: Lemmas A.1–A.5. |
| `Papers/arxiv_2206_13290/CesaroLemmas.lean` | Appendix A Cesaro bounds under Eq. (1.10): Lemmas A.6–A.8, and the two-regime power-decay theorems `cesaro_firstMoment_inner_le_of_rpow` and `cesaro_grad_inner_le_of_rpow`. |
| `Papers/arxiv_2206_13290/WithoutMonotoneCond.lean` | Section 3.1 results without Eq. (1.10): constants `constBoundC1`–`constBoundC5`/`constBoundC2Bar`/`constBoundU2` and their monotonicity properties, Theorem 3.1 (`thm_c1`), Corollary 3.1 (`cor_1`), Theorem 3.2 (`thm_d1_grad_repaired`, `thm_d1`), and Corollary 3.2 (`cor_2`). |
| `Papers/arxiv_2206_13290/WithMonotoneCond.lean` | Section 3.2 results with Eq. (1.10): Theorem 3.3 (`thm_c2`), rate decomposition Eq. (3.4) (`thm_c2_rate_decomp`), Theorem 3.4 (`thm_c3`, `thm_c3_opt`), Theorem 3.5 (`thm_d2`, `thm_d2_opt`), and Theorem 3.6 (`thm_d3`, `thm_d3_opt`). |
| `Papers/arxiv_2206_13290/Examples.lean` | Concrete `d = 2`, `b = 1` nonconvex `C^1` (and non-`C^2`) objective `exampleLoss` with stationary point `0` on `Measure.infinitePi` (`σ^2 = 8 > 0`), proving `(S1)`–`(S3)`, `(A1)`–`(A2)`, `0 < v_*`, and Eq. (1.10) across constant and diminishing schedules. |
| `Papers/arxiv_2206_13290/Instantiations.lean` | End-to-end instantiations of all eight main theorems and corollaries (`example_thm_c1_cor_1`, `example_thm_d1_cor_2`, `example_thm_c2`, `example_thm_c3`, `example_thm_d2`, `example_thm_d3`) and live-trajectory witnesses (`example_erratum_int_step`, `example_erratum_d1_step`). |

## Source-to-Lean Correspondence

| Paper item (`iiduka_2022.tex`) | Lean declaration(s) (`Papers.arxiv_2206_13290`) |
|:--- |:--- |
| Appendix A preamble (line 936), matrix/diagonal inner product & norm | `Matrix.weightedNorm` (`PaperLib`), `diagInner`, `diagNormSq`, `diagNorm`, `diagInner_eq_inner_diagonal`, `diagNorm_eq_weightedNorm_diagonal` |
| Section 1.2.1 (line 233) & Section 2.1 (line 373), stationary point iff variational inequality | `IsStationaryPoint`, `isStationaryPoint_iff`, `isStationaryPoint_iff_inner_sub_nonpos` |
| Section 2.2 `(S1)`–`(S3)`, expected/empirical loss & mini-batch gradient | `expectedLoss`, `empiricalLoss`, `empiricalLoss_eq_expectedLoss`, `miniBatchGrad` |
| Algorithm 1 & Eq. (1.10) | `StochasticAdam`, `StochasticAdam.state`, `StochasticAdam.IsMonotoneSecondMomentHat` |
| Theorem 3.1 & Section 3.1.1 monotonicities / Eq. (3.2) | `StochasticAdam.thm_c1_firstMoment`, `StochasticAdam.thm_c1_grad`, `StochasticAdam.thm_c1`, `constBoundC2_le_constBoundU2`, `constBoundC1_antitoneOn_beta1`, `constBoundC2_antitoneOn_beta2`, `constBoundU2_monoOn_beta1` |
| Corollary 3.1 | `StochasticAdam.cor_1_firstMoment`, `StochasticAdam.cor_1_grad`, `StochasticAdam.cor_1` |
| Theorem 3.2 | `StochasticAdam.thm_d1_firstMoment`, `StochasticAdam.thm_d1_grad_repaired`, `StochasticAdam.thm_d1_grad`, `StochasticAdam.thm_d1` |
| Corollary 3.2 | `StochasticAdam.cor_2_firstMoment`, `StochasticAdam.cor_2_grad`, `StochasticAdam.cor_2` |
| Theorem 3.3 & Eq. (3.4) | `StochasticAdam.thm_c2_firstMoment`, `StochasticAdam.thm_c2_grad`, `StochasticAdam.thm_c2`, `StochasticAdam.thm_c2_rate_decomp` |
| Theorem 3.4 & `b₂ = 1` specialization | `StochasticAdam.thm_c3_firstMoment`, `StochasticAdam.thm_c3_grad`, `StochasticAdam.thm_c3`, `min_one_sub_half_le_half`, `StochasticAdam.thm_c3_opt` |
| Theorem 3.5 & `a = 1/2` specialization | `StochasticAdam.thm_d2_firstMoment`, `StochasticAdam.thm_d2_grad`, `StochasticAdam.thm_d2`, `min_one_sub_le_half`, `StochasticAdam.thm_d2_opt` |
| Theorem 3.6 & `a + b₂/2 = 1/2` specialization | `StochasticAdam.thm_d3_firstMoment`, `StochasticAdam.thm_d3_grad`, `StochasticAdam.thm_d3`, `min_one_sub_add_half_le_half`, `StochasticAdam.thm_d3_opt` |
| Lemmas A.1–A.5 | `StochasticAdam.lem_1`, `StochasticAdam.lem_bdd`, `StochasticAdam.lem_2`, `StochasticAdam.lem_2_1_1`, `StochasticAdam.lem_3` |
| Lemmas A.6–A.8 | `StochasticAdam.lem_2_1`, `StochasticAdam.lem_3_1`, `StochasticAdam.lem_4_1` |

## Intended-Domain Non-Vacuity

`Examples.lean` and `Instantiations.lean` construct a genuine two-dimensional (`d = 2`), unit-batch (`b = 1`) stochastic optimization problem with:

- Objective `exampleLoss : EuclideanSpace ℝ (Fin 2) → ℝ` satisfying `ContDiff ℝ 1 exampleLoss` (`contDiff_exampleLoss`), `¬ ContDiff ℝ 2 exampleLoss` (`not_contDiff_two_exampleLoss`), `¬ ConvexOn ℝ Set.univ exampleLoss` (`not_convexOn_exampleLoss`), and `IsStationaryPoint exampleLoss 0` (`isStationaryPoint_exampleLoss_zero`).
- Countably infinite product probability space `(ExampleOmega, exampleMeasure)` built via `Measure.infinitePi` over `ℝ × ℝ`, with independent i.i.d. samples (`iIndepFun_exampleSample`), unbiased stochastic gradients (`unbiased_exampleOracle`), bounded variance `σ = 3` (`variance_exampleOracle`), and strictly positive variance `𝔼[‖G(0, ξ) - ∇f(0)‖^2] = 8` (`pos_variance_exampleOracle_zero`).
- Pathwise bounded iterates `(A2)` (`abs_params_le_of_const_beta1` for arbitrary `β₁ ∈ [0, 1)`, including `β₁ = 0.9`, and `abs_params_le_four_dim` for diminishing `β_{1k}`), strict second-moment floor `0 < v_*`, and Eq. (1.10), instantiating all eight main theorems and corollaries (`example_thm_c1_cor_1`, `example_thm_d1_cor_2`, `example_thm_c2`, `example_thm_c3`, `example_thm_d2`, `example_thm_d3`).

## Formalization Notes

Source paper: Hideaki Iiduka, *"Theoretical analysis of Adam using hyperparameters close to one without Lipschitz smoothness"*, `arXiv:2206.13290v1` (`iiduka_2022.tex`).

All main convergence theorems and corollaries in `arXiv:2206.13290v1` hold as stated (`StochasticAdam.thm_c1`, `StochasticAdam.cor_1`, `StochasticAdam.thm_d1`, `StochasticAdam.cor_2`, `StochasticAdam.thm_c2`, `StochasticAdam.thm_c3`, `StochasticAdam.thm_d2`, and `StochasticAdam.thm_d3`). Two intermediate algebraic/calculus proof steps in Appendix A require local repairs, documented below with machine-checked counterexamples and sharp replacements.

---

### 1. Power-Sum Integral Estimate in Appendix A.7

- **Compiled location**: Appendix A.7 (*Proof of Theorem 3.4*), power-sum integral estimate, `iiduka_2022.tex` lines 1848–1869 (also cited on line 1940 in the proof of Theorem 3.5 and via line 1958 in the proof of Theorem 3.6).
- **Compiled step**: For $b_2 \in (0, 2)$ and $K \geq 1$, the integral estimate in Appendix A.7 writes
  $$\frac{1}{K} \sum_{k=1}^K \frac{1}{k^{b_2 / 2}} \leq \frac{1}{K}\left(1 + \int_1^K \frac{\mathrm{d}t}{t^{b_2 / 2}}\right) = \frac{1}{K}\left\{1 + \left[\left(1 - \frac{b_2}{2}\right) t^{1 - b_2 / 2}\right]_1^K\right\} \leq \frac{2}{K^{b_2 / 2}}.$$
  In evaluating the antiderivative of $t^{-b_2 / 2}$, the factor $(1 - b_2 / 2)$ appears in the numerator rather than the denominator $(1 - b_2 / 2)^{-1}$. When $p := b_2 / 2 \in (1/2, 1)$, the asymptotic average of $k^{-p}$ is $(1 - p)^{-1} K^{-p} > 2 K^{-p}$.
- **Machine-checked counterexamples**:
  - `Papers.arxiv_2206_13290.erratum_antiderivative_counterexample` (`Errata.lean`): at $p = 3/4 \in (0, 1)$ ($b_2 = 3/2 \in (0, 2)$) and $K = 81$, $(1 - p)(K^{1 - p} - 1) = 1/2 < 80/27 \leq \sum_{k=2}^{81} k^{-3/4}$.
  - `Papers.arxiv_2206_13290.erratum_integral_bound_counterexample` (`Errata.lean`): at $p = 3/4 \in (0, 1)$ and $K = 625$, $2 / 625^{3/4} = 2 / 125 < \frac{1}{625} \sum_{k=1}^{625} k^{-3/4}$.
  - `Papers.arxiv_2206_13290.example_erratum_int_step` (`Instantiations.lean`): witnesses the strict inequality $\frac{2 \alpha}{625^{b_2 / 2}} < \frac{1}{625} \sum_{k=1}^{625} \alpha_k \sqrt{1 - \beta_{2k}^{k+1}}$ directly on the `d = 2` nonconvex stochastic trajectory `exampleAdam` under the constant-learning-rate schedule Eq. (3.6) ($\alpha = 1$, $\beta_1 = 9/10$, $b_2 = 3/2$) satisfying `(S1)`–`(S3)`, `(A1)`–`(A2)`, $0 < v_*$, and Eq. (1.10).
- **Adjusted formulation and preservation of Theorems 3.4–3.6**:
  - The sharp integral comparison bound is $\frac{1}{K} \sum_{k=1}^K k^{-p} \leq \frac{1}{(1 - p) K^p}$ for all $p \in (0, 1)$ and $K \geq 1$, proved in `Papers.arxiv_2206_13290.erratum_integral_bound_repaired` (`Errata.lean`).
  - Furthermore, the exact compiled theorem statements of Theorem 3.4, Theorem 3.5, and Theorem 3.6 — without any $(1 - p)^{-1}$ factor — still hold for all $K \geq 1$ (`StochasticAdam.thm_c3`, `StochasticAdam.thm_d2`, `StochasticAdam.thm_d3` in `WithMonotoneCond.lean`). This follows from a two-regime argument in `CesaroLemmas.lean` (`StochasticAdam.cesaro_firstMoment_inner_le_of_rpow` and `StochasticAdam.cesaro_grad_inner_le_of_rpow`): when $1 + \log K \leq \frac{2}{\beta_1(1 - \beta_1)}$, the uncancelled $(1 - \beta_1)^2$ factor from `StochasticAdam.integral_diagNormSq_updateDir_le_of_const_beta1` absorbs the harmonic logarithm via `cesaro_rpow_neg_le_of_log_le`; when $1 + \log K > \frac{2}{\beta_1(1 - \beta_1)}$, $\frac{1}{K} < \frac{1 - \beta_1}{2}$ (`inv_nat_lt_half_one_sub_of_log_gt`) and Abel summation absorbs the boundary term into $C_3 + C_4$.

---

### 2. Diminishing-Schedule Exponent Combination in Appendix A.4 (Theorem 3.2)

- **Compiled location**: Section 3.1.2, Theorem 3.2, line 590, and Appendix A.4 (*Proof of Theorem 3.2*), lines 1718–1728 of `iiduka_2022.tex`.
- **Compiled step**: For $\beta_{1k} = 1 - k^{-b_1}$ ($b_1 > 0$, $k \geq 2$) and $\hat{\beta}_{1k} = 1 - \beta_{1k} = k^{-b_1}$, when rewriting the Lemma A.5 coefficient $\frac{1}{\beta_{1k}} + 2\hat{\beta}_{1k} = \frac{k^{b_1}}{k^{b_1} - 1} + \frac{2}{k^{b_1}}$ over the common denominator $k^{b_1}(k^{b_1} - 1)$, lines 1718–1728 write $(k^{b_1})^2$ as $k^{b_1^2}$ instead of $k^{2 b_1}$ (while also retaining the separate $k^{-b_1}$ term $D_4$ from the first-moment bound):
  $$\frac{1}{k^{b_1}} + \frac{k^{b_1^2} + 2 k^{b_1} - 2}{k^{b_1}(k^{b_1} - 1)}.$$
- **Machine-checked counterexamples**:
  - `Papers.arxiv_2206_13290.erratum_diminishing_exponent_counterexample` (`Errata.lean`): at $b_1 = 1/2$ and $k = 2$, $\frac{k^{b_1^2} + 2 k^{b_1} - 2}{k^{b_1}(k^{b_1} - 1)} < (1 - k^{-b_1})^{-1} + 2 k^{-b_1}$.
  - `Papers.arxiv_2206_13290.erratum_diminishing_sum_counterexample` (`Errata.lean`): at $b_1 = 1/2$ and $k = 16$, even including the extra $k^{-b_1}$ summand gives $16^{-1/2} + \frac{16^{1/4} + 2 \cdot 16^{1/2} - 2}{16^{1/2}(16^{1/2} - 1)} = \frac{11}{12} < \frac{11}{6} = (1 - 16^{-1/2})^{-1} + 2 \cdot 16^{-1/2}$.
  - `Papers.arxiv_2206_13290.example_erratum_d1_step` (`Instantiations.lean`): witnesses this strict inequality at step $k = 16$ directly on the `d = 2` nonconvex stochastic trajectory `exampleAdam` under the diminishing schedule Eq. (3.3) ($a = 2$, $b_1 = 1/2$, $b_2 = 1$, satisfying $a - b_1 + b_2 / 2 = 2 > 0$, `(S1)`–`(S3)`, `(A1)`–`(A2)`, and $0 < v_*$).
- **Adjusted formulation and preservation of Theorem 3.2 and Corollary 3.2**:
  - The exact algebraic identity $(1 - k^{-b_1})^{-1} + 2 k^{-b_1} = \frac{k^{2 b_1} + 2 k^{b_1} - 2}{k^{b_1}(k^{b_1} - 1)}$ for all $b_1 > 0$ and $k \geq 2$ is proved in `Papers.arxiv_2206_13290.erratum_diminishing_exponent_repaired` (`Errata.lean`), yielding the Lemma A.5 derivation `StochasticAdam.thm_d1_grad_repaired` (`WithoutMonotoneCond.lean`) from which Corollary 3.2 (`StochasticAdam.cor_2`) follows as $k \to \infty$.
  - Moreover, the literal compiled bound of Theorem 3.2 (lines 583–591) with $k^{b_1^2}$ also holds for all $k \geq 2$ (`StochasticAdam.thm_d1_grad` and `StochasticAdam.thm_d1` in `WithoutMonotoneCond.lean`), since $v_* \leq M$ (`StochasticAdam.secondMomentInf_le_gradSqSup`), $\frac{k^{b_1}}{k^{b_1} - 1} \geq 1$, and $\sqrt{\sigma^2 / b + G^2} \geq G$ imply $D_1(b_1, b, k) \geq D(\bm{\theta}) G \geq \mathbb{E}[\nabla f(\bm{\theta}_k)^\top (\bm{\theta}_k - \bm{\theta})]$, while $D_2, D_3, D_4, D_5 \geq 0$ for all $k \geq 2$.

## Source & Attribution

- **Title**: *Theoretical analysis of Adam using hyperparameters close to one without Lipschitz smoothness*
- **Author(s)**: Hideaki Iiduka
- **Copyright**: Copyright © 2022 Hideaki Iiduka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.13290 (`arXiv:2206.13290v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
