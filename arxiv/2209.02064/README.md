# GRASP: A Goodness-of-Fit Test for Classification Learning (`arXiv:2209.02064v1`)

Lean 4 (`v4.36.0`) formalization of Adel Javanmard and Mohammad Mehrabi, *GRASP: A Goodness-of-Fit Test for Classification Learning* (`arXiv:2209.02064v1`, original paper in English).

All mathematical results in `Papers/arxiv_2209_02064/` and its reusable statistical dependency `PaperLib/Statistics/GoodnessOfFit/MultinomialChiSq.lean` are proved with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using zero megatheorems and zero open-conjecture axioms. Minor statement discrepancies found in Example 5.1, Section 6 (Proposition 6.1, gradient formulas, and Algorithms 4–5), and Appendices A.3 / B are documented with counterexamples and amended theorems in [Formalization Notes](#formalization-notes).

## Scope Notes

- **Theorem numbering in the source TeX**: All theorem, proposition, lemma, definition, assumption, and example numbers below follow the compiled shared per-section LaTeX counters of `final.tex` (for example, Proposition 3.7 at `final.tex:665`, Proposition 3.8 at `final.tex:710`, Theorem 4.5 at `final.tex:889` which has no explicit label in `final.tex`, Example 5.1 in Section 5 at `final.tex:1081`, and Proposition 6.1 in Section 6 at `final.tex:1435`). The correspondence table below also cites exact `final.tex` line numbers.
- **Section 5 empirical simulations (`final.tex:1071–1399`)**: Section 5 (Examples 5.1–5.6 and figures `plot_linear.pdf`, `curves-DF.pdf`, `curves-model-x.pdf`, `128_bxplot_500.pdf`, `128_trained_500.pdf`, `128_planted_500.pdf`, `128_nominal_500.pdf`, `KL.pdf`, `TV.pdf`, `HLG.pdf`) consists of empirical Monte-Carlo, logistic-regression, and neural-network simulation plots and experimental narrative. The single mathematical identity stated in Section 5 (the $\tau = 0$ formula for $U_0^{\mathrm{finite}}$ in Example 5.1, `final.tex:1081`) is formalized—along with its factor-of-$4$ repair and counterexample—in [`OptimizationAndErrata.lean`](Papers/arxiv_2209_02064/OptimizationAndErrata.lean) and [Formalization Notes](#formalization-notes).
- **Non-vacuity witnesses**: Joint satisfiability of Assumptions 3.3 and 4.2, Proposition 3.2 ($L = 55$), and Theorems 3.5 and 4.4 on a non-degenerate continuous distribution (`𝒳 = ℝ`, `P_X = Unif[0, 1]`, `η = 1/4 ≠ 1/2 = η̂`, `f(t) = (t - 1)^2`) is verified in `distFree_joint_nonvacuity_witness` and `modelX_joint_nonvacuity_witness` in [`EndToEnd.lean`](Papers/arxiv_2209_02064/EndToEnd.lean), alongside the `Fin 2` multinomial chi-squared witness `Statistics.exists_nontrivial_multinomialChiSq_witness` in [`MultinomialChiSq.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/GoodnessOfFit/MultinomialChiSq.lean).

## Module Map

### Reusable `PaperLib` Dependency
- [`PaperLib/Statistics/GoodnessOfFit/MultinomialChiSq.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/GoodnessOfFit/MultinomialChiSq.lean) — Reusable multinomial goodness-of-fit theory in `namespace Statistics`: truncated chi-squared statistic (`truncatedChiSq`), exact Hoeffding U-statistic mean and variance identities, finite-sample Chebyshev tail bound (`measureReal_truncatedChiSq_max_ge_le`), Pearson's $\chi^2_{L-1}$ weak convergence (`tendstoInDistribution_pearsonChiSq_chiSquared`, `limsup_measureReal_pearsonChiSq_ge_quantile_le`), and Laurent–Massart / Birgé chi-squared quantile upper bound (`quantile_chiSquaredMeasure_nat_le`).

### Paper Modules (`Papers.arxiv_2209_02064`)
- [`Papers/arxiv_2209_02064.lean`](Papers/arxiv_2209_02064/) — Root export module re-exporting all submodules below.
- [`Defs.lean`](Papers/arxiv_2209_02064/Defs.lean) — Core definitions: `fDivDensity`, `bernFDiv`, `tvGenerator`, `klGenerator`, `hellingerGenerator`, `expectedBernFDiv`, `crossEntropyLoss`, `realSubdiff`, `realFenchelConj`, `graspCondDensity`, `graspCondLaw`, `graspRank`, `graspLabelOfRank`, `simpleLabel`, `labelCounts`, `bernsteinPoly`, `bernsteinBlock`, `fDivBall`, `fDivBallPos`, `objFinite`, `objAsym`, `uFinite`, `uAsym`, `chiSqQuantile`, `finiteThreshold`, `phiAsym`, `phiFinite`, `pValFinite`, `pValAsym`, `pValCRT`, `tauFinite`, `tauAsym`, `DistFreeCdfAssumption`, `ModelXCdfAssumption`, `distFreeBinProb`, `modelXBinProb`, `linearMinDualObj`, `frankWolfeStep`.
- [`DivergenceAndSampling.lean`](Papers/arxiv_2209_02064/DivergenceAndSampling.lean) — Closed-form Bernoulli $f$-divergences (Lemma 2.2), subdifferential / biconjugation properties (Definitions 2.3–2.4), distribution-free and Model-X sampling laws (Propositions 3.1 and 4.1), variational $f$-divergence representation (Lemma 4.6), achievability (Proposition 4.7), and GAN optimal discriminator (Proposition 4.8).
- [`DecisionRulesAndSize.lean`](Papers/arxiv_2209_02064/DecisionRulesAndSize.lean) — Decision-rule comparison for $L \ge 55$ (Proposition 3.2), finite-sample and asymptotic Type I error control (Theorems 3.6 and 4.5), $p$-value super-uniformity, one-sided confidence intervals (Proposition 3.7), and dataset-level CRT super-uniformity (Proposition 3.9).
- [`BernsteinIdentities.lean`](Papers/arxiv_2209_02064/BernsteinIdentities.lean) — Partition of unity, integrals, derivatives, Beta mean absolute deviation concentration (`beta_mad_le_inv_two_sqrt`), Bernstein antiderivative approximation bounds (`abs_omega_diff_sub_bernsteinBlock_integral_le`), and shared $K, L \to \infty$ limit lemmas.
- [`Discretization.lean`](Papers/arxiv_2209_02064/Discretization.lean) — Multinomial label-count laws (`hasLaw_graspCounts_multinomial`), rank-label Bernstein integrals, distribution-free discretization inequalities and asymptotics (Proposition 3.4, Theorem 3.5, Proposition 3.8), Algorithm 2 simple-score discretization (`simpleScore_discrete_fDiv_le_expectedBernFDiv`), and Model-X discretization (Proposition 4.3, Theorem 4.4).
- [`OptimizationAndErrata.lean`](Papers/arxiv_2209_02064/OptimizationAndErrata.lean) — Convexity and Frank–Wolfe feasibility, Section 6 / Proposition 6.1 duality and repaired KKT optimality, exact partial/Fréchet derivatives and Frank–Wolfe gap bounds, $\tau = 0$ exact statistics, and standard-Lean-axioms counterexamples for all discrepancies in [Formalization Notes](#formalization-notes).
- [`EndToEnd.lean`](Papers/arxiv_2209_02064/EndToEnd.lean) — Discrete multinoulli $f$-divergence (`fDiv_categorical_uniform`), strict-monotone score invariance, simplex constructions, end-to-end composed GRASP pipelines for Algorithms 1–3, and joint non-vacuity witnesses.

## Paper-to-Lean Correspondence

| Paper Reference (`final.tex`) | Mathematical Claim | Lean 4 Declaration(s) |
|---|---|---|
| Def. 2.1 (`321`), Eq. (2) (`332`) | Density $f$-divergence and Bernoulli specialization | `fDivDensity`, `bernFDiv`, `expectedBernFDiv` |
| Lemma 2.2 (`336`) | TV, KL (cross-entropy excess), and Hellinger forms | `bernFDiv_tv`, `expectedBernFDiv_tv`, `bernFDiv_kl`, `bernFDiv_kl_nonneg`, `expectedBernFDiv_kl`, `crossEntropyLoss_le`, `bernFDiv_hellinger`, `expectedBernFDiv_hellinger` |
| Defs. 2.3–2.4 (`362, 371`) | Subdifferential and Fenchel conjugate dual | `realSubdiff`, `realFenchelConj`, `realSubdiff_eq_singleton_of_hasDerivAt`, `realFenchelConj_biconjugate` |
| Eq. (4) (`376`), Prop. 3.1 (`388`) | Distribution-free sampling law `W \| X` and $f$-divergence identity | `graspCondLaw`, `graspCondDensity`, `graspCondLaw_eq_withDensity_uniform`, `fDiv_graspCondLaw_uniform_eq_bernoulli`, `fDiv_graspCondLaw_uniform`, `expected_fDivDensity_graspCond` |
| Alg. 1–3 (`417, 795, 834`) | Ranks, bin labels, counts, simple score | `graspRank`, `graspLabelOfRank`, `simpleLabel`, `labelCounts`, `simpleScoreBinProb`, `hasLaw_graspCounts_multinomial` |
| Eq. (5)–(7) (`506–515`) | $f$-divergence ball, test statistics, decision rules | `fDivBall`, `fDivBallPos`, `objFinite`, `objAsym`, `uFinite`, `uAsym`, `phiFinite`, `phiAsym`, `chiSqQuantile`, `finiteThreshold` |
| Prop. 3.2 (`519`) | Finite vs. asymptotic statistic and decision rule comparison ($L \ge 55$) | `uFinite_le_uAsym`, `chiSqQuantile_le_finiteThreshold`, `phiFinite_eq_one_imp_phiAsym_eq_one`, `phiFinite_le_phiAsym` |
| Assumption 3.3 (`549`) | Distribution-free conditional CDF/density regularity | `DistFreeCdfAssumption`, `distFreeBinProb` |
| Prop. 3.4 (`566`) | Bernstein rank-label multinomial law and data-processing bound | `prob_graspLabel_eq_bernsteinBlock_integral`, `prob_graspLabel_eq_distFreeBinProb`, `distFree_discrete_fDiv_le_score_fDiv` |
| Thm. 3.5 (`598`) | Distribution-free discrete $f$-divergence $\le E[D_f(\mathrm{Bern}(\eta) \| \mathrm{Bern}(\hat{\eta}))]$ | `distFree_score_fDiv_le_bernFDiv`, `distFree_discrete_fDiv_le_expectedBernFDiv`, `simpleScore_discrete_fDiv_le_expectedBernFDiv` |
| Thm. 3.6 (`635`) | Finite-sample and asymptotic Type I error control (DF) | `multinomial_finite_size_le`, `grasp_finite_size_control`, `multinomial_asym_size_le`, `grasp_asym_size_control`, `distFree_endToEnd_finite_size_and_CI`, `distFree_endToEnd_asym_size_and_CI` |
| Sec. 3.4 (`661–662`) | $p$-value formulas and super-uniformity | `pValFinite`, `pValAsym`, `pValFinite_superuniform`, `grasp_pValFinite_superuniform`, `pValAsym_superuniform`, `grasp_pValAsym_superuniform` |
| Prop. 3.7 (`665`) | One-sided confidence interval coverage $\ge 1 - \alpha$ | `tauFinite`, `tauAsym`, `bddAbove_tauFinite_set`, `bddAbove_tauAsym_set`, `propo_CI_finite`, `propo_CI_asym` |
| Prop. 3.8 (`710`) | Convergence of discretized $f$-divergence as $K \to \infty$, $L \to \infty$ | `distFree_discrete_fDiv_tendsto_K`, `distFree_discrete_fDiv_tendsto_L`, `distFree_limit_le_score_fDiv` |
| Prop. 3.9 (`761`), Eq. (10) | Dataset-level CRT $p$-value super-uniformity | `pValCRT`, `pValCRT_superuniform_of_exchangeable`, `pValCRT_superuniform_of_perm_invariant`, `pValCRT_superuniform_of_null` |
| Prop. 4.1 (`784`) | Model-X joint $f$-divergence identity | `graspKernel`, `fDivDensity_joint_grasp_withDensity`, `fDiv_compProd_graspKernel_eq` |
| Assumption 4.2 (`853`) | Model-X unconditional CDF/density regularity | `ModelXCdfAssumption`, `modelXBinProb` |
| Prop. 4.3 (`863`) | Model-X discrete $f$-divergence bound and $K, L \to \infty$ limits | `prob_graspLabel_eq_modelXBinProb`, `modelX_discrete_fDiv_le`, `modelX_discrete_fDiv_tendsto_K`, `modelX_discrete_fDiv_tendsto_L` |
| Thm. 4.4 (`873`) | Model-X discrete $f$-divergence $\le E[D_f(\mathrm{Bern}(\eta) \| \mathrm{Bern}(\hat{\eta}))]$ | `modelX_discrete_fDiv_le_expectedBernFDiv` |
| Thm. 4.5 (`889`) | Finite-sample and asymptotic Type I error control (Model-X) | `modelX_endToEnd_finite_size_and_CI`, `modelX_endToEnd_asym_size_and_CI` |
| Lemma 4.6 (`952`) | Variational representation of $f$-divergence | `fDivDensity_ge_variational`, `sSup_variational_le_fDivDensity`, `fDivDensity_eq_variational_of_mem_realSubdiff`, `sSup_variational_eq_fDivDensity` |
| Prop. 4.7 (`962`) | Achievability via subgradient score `σ ∈ ∂f(p/q)` | `fDiv_map_subgradient_eq`, `fDivDensity_map_subgradient_eq` |
| Monotonicity remark (`994–996`) | Strictly monotone score invariance of ranks, bins, CRT $p$-value | `graspRank_strictMono`, `graspLabelOfRank_strictMono`, `pValCRT_strictMono` |
| Prop. 4.8 (`1042`) | GAN optimal discriminator `p / (p + q)` | `max_weighted_log_prob`, `max_weighted_log_prob_eq_iff`, `gan_optimal_discriminator`, `gan_optimal_discriminator_ratio` |
| Sec. 5, Example 5.1 (`1081`) | $\tau = 0$ closed-form statistics (with factor-of-$4$ repair) | `fDivBall_zero_eq_singleton`, `uAsym_zero_eq`, `uFinite_zero_eq`, `erratum_example1_uFinite_zero` |
| Sec. 6 & Prop. 6.1 (`1435`), Alg. 4–5 (`1454–1488`), App. B (`2434–2438`) | Convexity, Frank–Wolfe steps & gaps, repaired KKT duality, gradient/return formalization notes | `convex_fDivBall`, `frankWolfeStep_mem_fDivBall`, `propo_linear_f_weak_duality`, `propo_linear_f_corrected_sufficient`, `propo_linear_f_strong_duality_pos_lam`, `hasDerivAt_objAsym_coord`, `hasDerivAt_objFinite_coord`, `frankWolfe_gap_objFinite`, `frankWolfe_gap_objAsym`, `erratum_*` |

## Formalization Notes

This note records mathematical statement discrepancies identified while formalizing Adel Javanmard and Mohammad Mehrabi, *GRASP: A Goodness-of-Fit Test for Classification Learning* (`arXiv:2209.02064v1`, `final.tex`). Each item below is verified by a standard-Lean-axioms counterexample and paired with a sharp amended theorem in `Papers.arxiv_2209_02064`.

---

### 1. Proposition 6.1, Algorithms 4–5, and Appendix B — Subgradient Scaling and Dual Formula

- **Source locations (`arXiv:2209.02064v1`)**: `final.tex:1435` (Section 6, Proposition 6.1), `final.tex:1457` (Algorithm 4), `final.tex:1480` (Algorithm 5), `final.tex:2434, 2438` (Appendix B).
- **Note**:
  1. In Proposition 6.1 (`final.tex:1435`), Algorithms 4 and 5 (`final.tex:1457, 1480`), and Appendix B (`final.tex:2438`), the optimality characterization prints
     $$\frac{-x_\ell - \eta^*}{L \lambda^*} \in \partial f(q_\ell^*),$$
     introducing a spurious $1/L$ scaling on the subgradient side and omitting the $L$ factor inside $\partial f(L q_\ell^*)$. The true KKT optimality relation from maximizing $\sum_\ell ((-\eta - x_\ell)/\lambda)(L q_\ell) - \sum_\ell f(L q_\ell)$ is
     $$\frac{-x_\ell - \eta^*}{\lambda^*} \in \partial f(L q_\ell^*).$$
  2. In Appendix B (`final.tex:2434`), the dual expression prints $\frac{\lambda}{L}\sum_{\ell=1}^L f^*\!\left(-\frac{x_\ell + \eta}{L \lambda}\right)$ instead of $\frac{\lambda}{L}\sum_{\ell=1}^L f^*\!\left(\frac{-\eta - x_\ell}{\lambda}\right)$. With the extra factor of $1/L$, the negated dual objective can exceed the primal objective over the $f$-divergence ball, violating weak duality.
- **Counterexamples**:
  - `Papers.arxiv_2209_02064.erratum_propo_linear_f_counterexample` (`Papers/arxiv_2209_02064/OptimizationAndErrata.lean`): for $L = 2$, $f(t) = (t - 1)^2$, $\tau = 1/4$, and $x = (0, 2)$, the unique dual minimizer on $\{\lambda > 0\} \times \mathbb{R}$ is $(\lambda^*, \eta^*) = (1, -1)$; the literal printed condition forces $q_{\text{paper}} = (5/4, 3/4) \notin \mathcal{U}_\tau$ (not even a probability vector, summing to $2$), whereas the corrected condition gives the true primal minimizer $q^* = (3/4, 1/4) \in \mathcal{U}_\tau$.
  - `Papers.arxiv_2209_02064.erratum_appendixB_dual_counterexample` (`Papers/arxiv_2209_02064/OptimizationAndErrata.lean`): on the same instance at $(\lambda, \eta) = (1, -1)$ and $q = (3/4, 1/4) \in \mathcal{U}_\tau$, the negated Appendix B expression evaluates to $11/16 > 1/2 = q^\top x$, violating weak duality.
- **Amended theorems**:
  - `Papers.arxiv_2209_02064.propo_linear_f_weak_duality`
  - `Papers.arxiv_2209_02064.propo_linear_f_corrected_sufficient`
  - `Papers.arxiv_2209_02064.propo_linear_f_saddle_of_slater`
  - `Papers.arxiv_2209_02064.propo_linear_f_strong_duality`
  - `Papers.arxiv_2209_02064.propo_linear_f_strong_duality_pos_lam`

---

### 2. Section 6 and Algorithm 4 — Partial Derivatives $\nabla g^{\mathrm{asym}}$ and $\nabla g^{\mathrm{finite}}$

- **Source locations (`arXiv:2209.02064v1`)**: `final.tex:1444` (Section 6 display for $\nabla g^{\mathrm{asym}}$ and $\nabla g^{\mathrm{finite}}$) and `final.tex:1454` (Algorithm 4 gradient line).
- **Note**:
  1. At `final.tex:1444`, the $\ell$-th partial derivative of $g^{\mathrm{asym}}(p) = \frac{1}{n}\sum_\ell \frac{(V_\ell - n p_\ell)^2}{p_\ell}$ is printed as $n - \frac{V_\ell}{n p_\ell^2}$ (missing the square on $V_\ell$; Algorithm 5 at `final.tex:1477` prints $n - \frac{V_\ell^2}{n p_\ell^2}$ correctly).
  2. At both `final.tex:1444` and `final.tex:1454`, the $\ell$-th partial derivative of $g^{\mathrm{finite}}(p) = \frac{1}{n}\sum_\ell \frac{(V_\ell - n p_\ell)^2}{p_\ell + 1/L}$ omits the square on $(p_\ell + 1/L)^2$ in the denominator, printing $(p_\ell + 1/L)$ instead.
- **Counterexamples**:
  - `Papers.arxiv_2209_02064.erratum_grad_asym_missing_sq` (`Papers/arxiv_2209_02064/OptimizationAndErrata.lean`): at $L = 2$, $n = 2$, $V = (2, 0)$, $p = (1/2, 1/2)$, the true partial derivative of `objAsym` in coordinate $0$ is $-6$, whereas $n - V_0 / (n p_0^2)$ evaluates to $-2$.
  - `Papers.arxiv_2209_02064.erratum_grad_finite_missing_sq` (`Papers/arxiv_2209_02064/OptimizationAndErrata.lean`): at $L = 2$, $n = 2$, $V = (2, 0)$, $p = (1/4, 3/4)$, the true partial derivative of `objFinite` in coordinate $0$ is $-6$, whereas the printed formula with unsquared $(p_0 + 1/L)$ evaluates to $-9/2$.
- **Amended theorems**:
  - `Papers.arxiv_2209_02064.hasDerivAt_objAsym_coord`, `Papers.arxiv_2209_02064.hasFDerivAt_objAsym`
  - `Papers.arxiv_2209_02064.hasDerivAt_objFinite_coord`, `Papers.arxiv_2209_02064.hasFDerivAt_objFinite`
  - `Papers.arxiv_2209_02064.frankWolfe_gap_objAsym`, `Papers.arxiv_2209_02064.frankWolfe_gap_objFinite`

---

### 3. Algorithms 4 and 5 — Return Expressions for $U_\tau^{\mathrm{finite}}$ and $U_\tau^{\mathrm{asym}}$

- **Source locations (`arXiv:2209.02064v1`)**: `final.tex:1465` (Algorithm 4 return line) and `final.tex:1488` (Algorithm 5 return line).
- **Note**: Whereas Equation (5) (`final.tex:506`) defines $U_\tau^{\mathrm{finite}}$ and $U_\tau^{\mathrm{asym}}$ using the unsquared denominators $(p_\ell + 1/L)$ and $p_\ell$, the return lines of Algorithm 4 (`final.tex:1465`) and Algorithm 5 (`final.tex:1488`) print squared denominators $(p_\ell + 1/L)^2$ and $p_\ell^2$.
- **Counterexamples**:
  - `Papers.arxiv_2209_02064.erratum_alg4_return_extra_sq` (`Papers/arxiv_2209_02064/OptimizationAndErrata.lean`): at $L = 2$, $n = 2$, $V = (2, 0)$, $p = (1/4, 3/4)$, `objFinite 2 V p = 12/5`, whereas the Algorithm 4 return formula evaluates to $68/25$.
  - `Papers.arxiv_2209_02064.erratum_alg5_return_extra_sq` (`Papers/arxiv_2209_02064/OptimizationAndErrata.lean`): at $L = 2$, $n = 2$, $V = (2, 0)$, $p = (1/2, 1/2)$, `objAsym 2 V p = 2`, whereas the Algorithm 5 return formula evaluates to $4$.
- **Canonical definitions**: `Papers.arxiv_2209_02064.objFinite`, `Papers.arxiv_2209_02064.objAsym`, `Papers.arxiv_2209_02064.uFinite`, and `Papers.arxiv_2209_02064.uAsym` (`Papers/arxiv_2209_02064/Defs.lean`) match Equation (5) verbatim.

---

### 4. Example 5.1 — Closed-Form $U_0^{\mathrm{finite}}(V)$

- **Source location (`arXiv:2209.02064v1`)**: `final.tex:1081` (Section 5, Example 5.1).
- **Note**: The display at `final.tex:1081` prints
  $$U_0^{\mathrm{finite}}(V) = \frac{2L}{n}\sum_{\ell=1}^L \left(V_\ell - \frac{n}{L}\right)^2,$$
  whereas evaluating `objFinite` at the singleton $p_\ell = 1/L$ of $\mathcal{U}_0$ gives $\frac{1}{n}\sum_\ell \frac{(V_\ell - n/L)^2}{2/L} = \frac{L}{2n}\sum_{\ell=1}^L (V_\ell - n/L)^2$ (off by a factor of $4$).
- **Counterexample**: `Papers.arxiv_2209_02064.erratum_example1_uFinite_zero` (`Papers/arxiv_2209_02064/OptimizationAndErrata.lean`): for $L = 2$, $n = 2$, $V = (2, 0)$, $f(t) = (t - 1)^2$, `uFinite f 2 0 V = 1`, whereas $(2L/n)\sum_\ell (V_\ell - n/L)^2 = 4$.
- **Amended theorems**: `Papers.arxiv_2209_02064.fDivBall_zero_eq_singleton`, `Papers.arxiv_2209_02064.uFinite_zero_eq`, and `Papers.arxiv_2209_02064.uAsym_zero_eq`.

---

### 5. Appendix A.3 Proof of Proposition 3.2 — Minor Expositional Discrepancies

- **Source locations (`arXiv:2209.02064v1`)**: `final.tex:1671, 1679` (Appendix A.3 proof of Proposition 3.2).
- **Note**: Inside the proof text of Proposition 3.2, `final.tex:1671` writes $L \ge 60$ while the numerical calculation at `final.tex:1690` establishes $L \ge 55$, and `final.tex:1679` writes $= \Phi^{\mathrm{asym}}$ instead of $= \Phi^{\mathrm{finite}}$.
- **Impact**: Proposition 3.2 itself (`final.tex:519`) is sound for all $L \ge 55$ and is formalized in `Papers.arxiv_2209_02064.chiSqQuantile_le_finiteThreshold`, `Papers.arxiv_2209_02064.phiFinite_eq_one_imp_phiAsym_eq_one`, and `Papers.arxiv_2209_02064.phiFinite_le_phiAsym` (`Papers/arxiv_2209_02064/DecisionRulesAndSize.lean`), with $L = 55$ verified in `Papers.arxiv_2209_02064.distFree_joint_nonvacuity_witness` (`Papers/arxiv_2209_02064/EndToEnd.lean`).

## Source & Attribution

- **Title**: *GRASP: A Goodness-of-Fit Test for Classification Learning*
- **Author(s)**: Adel Javanmard, Mohammad Mehrabi
- **Copyright**: Copyright © 2022 Adel Javanmard, Mohammad Mehrabi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.02064 (`arXiv:2209.02064v1`); arXiv `stat.ME` (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
