# Formalization of *Correcting Convexity Bias in Function and Functional Estimate* (`arXiv:2208.07996v2`)

Lean 4 formalization of Chao Ma and Lexing Ying, *"Correcting Convexity Bias in Function and Functional Estimate"* (`arXiv:2208.07996v2`), scoped inside `namespace Papers.arxiv_2208_07996` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

> **Formalization scope & refuted key result**: Theorem 2 (Eq. (11), §3, `main.tex:333–351`) and its two corollaries (Corollary 1 at `main.tex:357–362` and Corollary 2 at `main.tex:364–370`) hold literally as stated in `arXiv:2208.07996v2` and are formalized in `main_shifting_theorem`, `shifting_quadratic_corollary`, and `shifting_limit_corollary`. By contrast, the literal printed scaling debiasing theorem (Theorem 3, Eq. (14), §3, `main.tex:391–406`) is false for dimension $d \ge 2$ even with $\sigma_1, \sigma_2 > 0$ because it misprints the bilinear matrix contraction $\sigma_{12} = \nabla F(\mathbf{x}^*)^T M_2 \nabla^2 F(\mathbf{x}^*) M_2 \nabla F(\mathbf{x}^*)$ as $\sigma_1 \sigma_2$ (`disprove_literal_main_scaling_2d`, `disprove_literal_main_scaling`). The scaling theorem is formalized in repaired form (`main_scaling_theorem_repaired`, `main_scaling_theorem_dim_one`, `informal_main_theorem_repaired`) alongside explicit counterexamples and intended-domain non-vacuity witnesses. See [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *Correcting Convexity Bias in Function and Functional Estimate*
- **Author(s)**: Chao Ma, Lexing Ying
- **Copyright**: Copyright © 2022 Chao Ma, Lexing Ying (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.07996 (`arXiv:2208.07996v2`); arXiv stat.ME (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Literal Theorem 3 (Eq. (14), §3, `main.tex:391–406`, `arXiv:2208.07996v2`) and the §7.2.7 scaling cross-term estimate (Eq. (103) at `main.tex:1635`, combined bound at `main.tex:1641–1642`, and §7.2.8 summary at `main.tex:1649`)**: refuted in dimension $d = 2$ by `Papers.arxiv_2208_07996.disprove_literal_main_scaling_2d` (using `Papers.arxiv_2208_07996.rademacher_2d_scaling_counterexample` in `ScalingCounterexample.lean`) and in full dimension-quantified form by `Papers.arxiv_2208_07996.disprove_literal_main_scaling` (in `ScalingTheorem.lean`), both under standard Lean axioms only. On $d = 2$ with $F(x_0, x_1) = \frac{1}{4} + (x_0 - \frac{3}{2})^2 + 3 x_1^2$, isotropic Rademacher product measure $\mu$, and $C_K = 1$, all standing hypotheses hold with $\sigma_1 = 9 > 0$, $\sigma_2 = 8 > 0$, $\sigma_3 = \sigma_4 = \sigma'_3 = 0$, $F(\mathbf{x}^*) = 5/2$, and $\sigma_{12} = 18 \neq \sigma_1 \sigma_2 = 72$; the printed condition with $+4\,\sigma_1 \sigma_2 / F(\mathbf{x}^*)$ evaluates to $2083/25 > 0$, whereas the scaling estimator's MSE difference is $(77/25) n^{-2} + O(n^{-5/2}) > 0$. The repaired theorems are formalized in `Papers.arxiv_2208_07996.scaling_mse_diff_bound`, `Papers.arxiv_2208_07996.main_scaling_theorem_repaired`, `Papers.arxiv_2208_07996.main_scaling_theorem_dim_one` ($d = 1$ specialization where $\sigma_{12} = \sigma_1 \sigma_2$), and `Papers.arxiv_2208_07996.informal_main_theorem_repaired`.

Downstream results not formalized (depend on refuted Theorem 3): None — all downstream estimates and repaired theorems (general $d$ with $\sigma_{12}$, and $d = 1$ with $\sigma_1 \sigma_2$) are formalized in full; see [Formalization Notes](#formalization-notes).

## Scope

- **Intended-domain non-vacuity witnesses**: `Papers.arxiv_2208_07996.exists_intended_domain_witness` (`IntendedDomain.lean`), `Papers.arxiv_2208_07996.isSymmetricAbout_witnessLaw` (`IntendedDomain.lean`), `Papers.arxiv_2208_07996.exists_shifting_corollaries_witness` (`ShiftingCorollaries.lean`), and `Papers.arxiv_2208_07996.intended_domain_witness_both_improve` (`ScalingTheorem.lean`) construct explicit two-dimensional symmetric witnesses (isotropic Gaussian and two-point symmetric distribution) where all standing regularity, convexity, positivity, symmetry, and moment hypotheses hold jointly alongside $\sigma_1 > 0$, $\sigma_2 > 0$, and simultaneous strict MSE reduction for both estimators and both shifting corollaries.
- **Functionals (§2.4, `main.tex:299–311`)**: `functionalEmpiricalShiftC` and `functionalEmpiricalScaleS` in `Defs.lean` formalize the empirical shifting and scaling estimators for real-valued functionals on `ProbabilityMeasure Ω` via `TauCeti.Probability.empiricalMeasureOfFintype`; the asymptotic MSE theorems in §3 concern functions $F : \mathbb{R}^d \to \mathbb{R}$.
- **Numerical experiments (§4, `main.tex:570–767`, Figures `P1_*`–`P7_*`)**: Section 4 presents numerical simulation experiments (quadratic/polynomial/rational functions, optimization problems, discrete entropy, and Wasserstein distance) whose figures are empirical plots rather than mathematical theorems. All theoretical metrics and analytical benchmark identities appearing in §4 (`relativeRMSE`, `relativeBias`, `concaveOn_ciInf_affine`, `convexOn_ciSup_affine`, `ciInf_quadForm_add_inner_eq`, and the Miller–Madow identity `discreteEntropyCovTrace`) are formalized in `Assumptions.lean` and `AsymptoticIdentities.lean`.

## Module Map

| Module | Role | Source Correspondence (`main.tex`) |
| --- | --- | --- |
| `Papers/arxiv_2208_07996.lean` | Root export module publicly importing 43 modules (covering all 48 files) | Full paper (`arXiv:2208.07996v2`) |
| `Defs.lean` | Sampling/bootstrap laws, Jensen bias, shifting/covariance/scaling & functional estimators | §2, Algorithms 1–2, Eq. (6) |
| `Assumptions.lean` | Derivative tensors, $M_2/M_3/M_4$, $\sigma_1,\sigma_2,\sigma_3,\sigma_4,\sigma'_3,\sigma_{12}$, assumptions, §4 benchmark identities | §3–§4, Assumptions 1–4 |
| `TaylorBounds.lean` | Derivative symmetries, Hessian positivity, $C^4$ Taylor remainder bounds | §6.3, Lemma 1 |
| `ScalingTaylor.lean` | Third-order scaling tensor $B_{abc}$ and quadratic-form Taylor bound for $A(\mathbf{x})$ | §7.2.5 (Taylor expansion of $A(\mathbf{x})$) |
| `ResamplingMoments.lean` | Conditional bootstrap expectations of centered quadratic/trilinear/norm moments and $K$-resample variance | §6.3, Lemmas 2–4 |
| `SampleMoments.lean` | Moment bounds up to order 8 and all orders for population, empirical, and bootstrap deviations | §6.3, §7.3, Lemmas 5–9 |
| `ScalingMoments.lean` | Scaling fluctuations $s_1, s_2$ and all-orders moment bounds for $F(\bar{\mathbf{x}}), F(\tilde{\mathbf{x}}), s_1, s_2$ | §7.2–§7.3, Lemmas 10–11 |
| `AsymptoticIdentities.lean` | Empirical centering decompositions, covariance unbiasedness, unconstrained quadratic infimum | §2.2 Eq. (6), §4.4 Eq. (29) |
| `AsymptoticMoments.lean` | Exact centered third-moment identities ($\sigma_3$, $\sigma_4$, $\sigma'_3$), Cauchy–Schwarz bounds, i.i.d. product expectations | §6.2.1, §6.2.3, §7.2.5 |
| `EmpiricalMoments.lean` | Asymptotic trace and third-moment approximations for empirical quadratic sums | §3.1 Eq. (17), §6.2.1, §6.2–§6.3 |
| `IntendedDomain.lean` | Explicit 2D isotropic Gaussian witness satisfying all standing, symmetry, and asymptotic conditions | §3–§4, Theorems 2–3 |
| `ShiftingIntegrability.lean` | Integrability under `HasFiniteMomentsUpTo8` and shifting MSE expansion | §6.2, Eq. (32) |
| `ShiftingTheorem{Lead,Pointwise,}.lean` | Pointwise $\bar{c}$ Taylor residual and $O(n^{-2}) + O(n^{-5/2})$ bound for $\mathbb{E}[\bar{c}^2]$ | §6.2.1 (estimate of $\mathbb{E}[\bar{c}^2]$) |
| `ShiftingDelta.lean` | Shifting variance bound $\mathbb{E}[\delta^2] \le \frac{\sigma_1}{C_K n^2} + C n^{-5/2}$ | §6.2.2 (estimate of $\mathbb{E}[\delta^2]$) |
| `ShiftingCross{Inner,QuadPt,Quad,Bounds}.lean` | Exact and asymptotic shifting cross-term bounds $\mathbb{E}[\bar{c}(F(\bar{\mathbf{x}})-F(\mathbf{x}^*))]$ | §6.2.3 (estimate of $\mathbb{E}[\bar{c}(F(\bar{\mathbf{x}})-F(\mathbf{x}^*))]$) |
| `ShiftingMain.lean` | Combined shifting MSE difference bound and `main_shifting_theorem` | §3 Theorem 2 (Eq. (11)), §6.2.4 |
| `ShiftingCorollariesMain.lean` | Quadratic-function corollary (`shifting_quadratic_corollary`) and large-$C_K$ limit corollary (`shifting_limit_corollary`) | §3, Corollaries 1–2 |
| `ShiftingCorollaries.lean` | Non-degenerate 2D symmetric joint witness (`exists_shifting_corollaries_witness`) for both corollaries | §3, Corollaries 1–2 |
| `ScalingFluctuations{Base,Defs,MSE,}.lean` | Scaling MSE expansion and bounds for $\mathbb{E}[\delta_2^2]$, $\mathbb{E}[\delta_1 \delta_2]$, $\mathbb{E}[\delta_2(F(\bar{\mathbf{x}})-F(\mathbf{x}^*))]$ | §7.2.1–§7.2.3 (scaling MSE decomposition and $\delta_2$ bounds) |
| `ScalingBias{Helpers,NormBounds,Terms,Pointwise,Bounds}.lean` | Empirical/bootstrap Taylor expansion remainders and derivative growth bounds for $\bar{c}$ | §7.2.5, §7.2.7 |
| `ScalingBias{Rem,Lead,}.lean` | Remainder $L^2$-moment bounds and asymptotic bounds for $\mathbb{E}[\bar{c}^2]$, $\mathbb{E}[\bar{c}\,\delta_2]$, $\mathbb{E}[\bar{c}(F(\bar{\mathbf{x}})-F(\mathbf{x}^*))]$ | §7.2.5–§7.2.7 (estimates for $\mathbb{E}[\bar{c}^2]$, $\mathbb{E}[\bar{c}\,\delta_2]$, $\mathbb{E}[\bar{c}(F(\bar{\mathbf{x}})-F(\mathbf{x}^*))]$) |
| `ScalingDelta1{Helpers,Alpha,Denom,Beta}.lean` | Decomposition $\delta_1^2 = \alpha + \beta$ and $O(n^{-5/2})$ denominator remainder bound $\mathbb{E}[\beta]$ | §7.2.4 (estimate of $\mathbb{E}[\delta_1^2]$) |
| `ScalingDelta1{RemBase,Rem,GSqBounds,GSq,}.lean` | Linearized leading bound $\mathbb{E}[\alpha]$ and $\mathbb{E}[\delta_1^2] \le \frac{\sigma_1}{C_K n^2} + C n^{-5/2}$ | §7.2.4 (estimate of $\mathbb{E}[\delta_1^2]$) |
| `ScalingCounterexample{Base,Alpha,}.lean` | 2D Rademacher-quadratic counterexample `ceF`/`ceLaw`, lower bound on $\mathbb{E}[\alpha]$, and `disprove_literal_main_scaling_2d` | §3, Theorem 3 (Eq. (14)) |
| `ScalingTheorem.lean` | `scaling_mse_diff_bound`, `main_scaling_theorem_repaired`, `main_scaling_theorem_dim_one`, `disprove_literal_main_scaling`, `informal_main_theorem_repaired`, `intended_domain_witness_both_improve` | §1 Theorem 1 (informal main theorem), §3 Theorem 3 (Eq. (14)), §7.2.8 |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2208_07996
```

## Formalization Notes

This section documents mathematical discrepancies and typographical notes observed when formalizing Chao Ma and Lexing Ying, *"Correcting Convexity Bias in Function and Functional Estimate"*, `arXiv:2208.07996v2` (`main.tex`).

### 1. Theorem 3 (Eq. (14), §3, `main.tex:391–406`) and the Scaling Cross-Term Estimate (§7.2.7, Eq. (103) and `main.tex:1641–1642, 1649`)

- **Literal printed claim**: Equation (103) (§7.2.7, `main.tex:1635`) prints the scalar numerator term $\frac{4\sigma_1\sigma_2}{F(\mathbf{x}^*)}$, which combines with the preceding term in §7.2.7 (`main.tex:1613`) to produce $-10\,\sigma_1 \sigma_2 / F(\mathbf{x}^*)$ in the combined cross-term estimate (§7.2.7, `main.tex:1641–1642`), $+4\,\sigma_1 \sigma_2 / F(\mathbf{x}^*)$ in §7.2.8 (`main.tex:1649`), and the asymptotic variance condition Eq. (14) (`main.tex:399`) in Theorem 3:
  $$\frac{\sigma_2^2}{4} + \sigma_3 + \sigma_4 + \frac{2\sigma'_3}{F(\mathbf{x}^*)} + \frac{4\sigma_1 \sigma_2}{F(\mathbf{x}^*)} - \frac{3\sigma_1^2}{F(\mathbf{x}^*)^2} - \frac{\sigma_1}{C_K} > 0.$$
- **Exact asymptotic calculation**: In the expansion of $\mathbb{E}[\bar{c}(F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))]$, the third-order derivative and gradient-Hessian cross terms yield $-2\,\sigma_1 \sigma_2 - 8\,\sigma_{12}$ in the numerator divided by $F(\mathbf{x}^*)$, where
  $$\sigma_{12} := \nabla F(\mathbf{x}^*)^T M_2 \nabla^2 F(\mathbf{x}^*) M_2 \nabla F(\mathbf{x}^*).$$
  In general dimension $d \ge 2$, $\sigma_{12} \neq \sigma_1 \sigma_2$, so the combined $O(n^{-2})$ MSE difference coefficient carries $-4\,\sigma_{12} / F(\mathbf{x}^*)$ (hence $+4\,\sigma_{12} / F(\mathbf{x}^*)$ in the positivity condition) rather than $\sigma_1 \sigma_2$ (`Papers.arxiv_2208_07996.est_expectedScaleC_Fdiff` in `ScalingBias.lean` and `Papers.arxiv_2208_07996.scaling_mse_diff_bound` in `ScalingTheorem.lean`).
- **Counterexample for $d = 2$ (with $\sigma_1, \sigma_2 > 0$)**: Taking $F(x_0, x_1) = \frac{1}{4} + (x_0 - \frac{3}{2})^2 + 3 x_1^2$, the two-dimensional isotropic Rademacher product measure $\mu$ on $\{-1, 1\}^2$, and $C_K = 1$ satisfies every standing regularity, positive lower bound, and all-orders finite-moment hypothesis, with $\sigma_1 = 9 > 0$, $\sigma_2 = 8 > 0$, $\sigma_3 = \sigma_4 = \sigma'_3 = 0$, $F(\mathbf{x}^*) = 5/2$, and $\sigma_{12} = 18 \neq \sigma_1 \sigma_2 = 72$. The literal printed condition Eq. (14) evaluates to $2083/25 > 0$, whereas the asymptotic MSE difference is $\frac{77}{25} n^{-2} + O(n^{-5/2}) > 0$, so the scaling-debiased estimator has strictly larger MSE than the plug-in estimator for all sufficiently large $n$ with $K = n$ (`Papers.arxiv_2208_07996.rademacher_2d_scaling_counterexample` in `ScalingCounterexample.lean`).
- **Formalized disproofs (standard Lean axioms only)**:
  - `Papers.arxiv_2208_07996.disprove_literal_main_scaling_2d` (`ScalingCounterexample.lean`)
  - `Papers.arxiv_2208_07996.disprove_literal_main_scaling` (`ScalingTheorem.lean`)
- **Sharp repairs**:
  - General dimension $d$: replacing $\sigma_1 \sigma_2$ by $\sigma_{12}$ yields `Papers.arxiv_2208_07996.main_scaling_theorem_repaired` and `Papers.arxiv_2208_07996.informal_main_theorem_repaired` in `ScalingTheorem.lean`.
  - Dimension $d = 1$: since $\sigma_{12} = \sigma_1 \sigma_2$ identically for $d = 1$ (`Papers.arxiv_2208_07996.sigma12_eq_mul_of_dim_one` in `Assumptions.lean`), the literal scalar formula holds in dimension $1$ (`Papers.arxiv_2208_07996.main_scaling_theorem_dim_one` in `ScalingTheorem.lean`).

### 2. Minor Typographical Notes in `main.tex` (`arXiv:2208.07996v2`)

- **Index typo in the definition of $\sigma'_3$ (§3, Theorem 3, `main.tex:395`)**: The display defining $\sigma'_3$ prints $\partial_a F(\mathbf{x}^*) \partial_b F(\mathbf{x}^*) \partial_b F(\mathbf{x}^*) (M_3)^{abc}$ with repeated index $b$ instead of $\partial_c F(\mathbf{x}^*)$. Formalized as `sigma3Prime` in `Assumptions.lean` with $\partial_a F(\mathbf{x}^*) \partial_b F(\mathbf{x}^*) \partial_c F(\mathbf{x}^*) (M_3)^{abc}$ matching the third-order expansion term in §7.2.7 (`main.tex:1607–1608`).
- **Lemma 10 proof (§7.3, `main.tex:1725, 1727`)**: Two intermediate Taylor expansion lines omit the square exponent on $\|\tilde{\mathbf{x}} - \bar{\mathbf{x}}\|_{H(\bar{\mathbf{x}})}^2$ and $\|\tilde{\mathbf{x}} - \bar{\mathbf{x}}\|_{H(\mathbf{x}^*)}^2$ (resolved in `ScalingMoments.lean`).
