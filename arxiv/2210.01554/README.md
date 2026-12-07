# Higher-Order Stochastic Integration Through Cubic Stratification

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Higher-order stochastic integration through cubic stratification*
- **Author(s)**: Nicolas Chopin, Mathieu Gerber
- **Copyright**: Copyright © 2022 Nicolas Chopin, Mathieu Gerber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.01554 (`arXiv:2210.01554v2`); arXiv stat.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean Namespace**: `Papers.arxiv_2210_01554`
- **Root Module**: `Papers.arxiv_2210_01554` (`Papers/arxiv-2210.01554.lean`)

## Scope

This formalization covers all theoretical definitions, constructions, lemmas, propositions,
theorems, remarks, variance-estimation bounds, and automatic-order-selection identities in
Sections 1–4 and Appendices A and C of `arXiv:2210.01554v2`. Five minor mathematical adjustments
identified during formalization of `arXiv:2210.01554v2` are paired with formal counterexamples in
`Papers/arxiv-2210.01554/Errata.lean` and sharp repaired theorems; see `## Formalization Notes`
below for details.

Section 5 (`sec:numerics`) and Appendix B (`sub:Pima2`) report empirical Monte Carlo benchmarks and
are outside the scope of this formalization.

## Module Overview

| Module | Paper Sections | Contents |
| --- | --- | --- |
| `Papers.arxiv_2210_01554.Basic` | §1.4, §3 | Multi-index derivatives `partialDerivCube`, seminorm `crNorm`, Taylor expansion `taylor_cube`, vanishing class `IsVanishingCr` |
| `Papers.arxiv_2210_01554.Stratification` | §1.5, §2.1 | Grid `gridFinset`, cells `cubeCell`, product measure `stratMeasure`, uniform moments `momentD`, Haber's estimators `haberI`, `haberII` |
| `Papers.arxiv_2210_01554.FiniteDiff` | §2.3 | Vandermonde matrix `vandermondeCoeffMatrix`, weights `fdWeights`, Lemma 1, Remarks 1–2, block-aligned shifts `canonicalShift` |
| `Papers.arxiv_2210_01554.FiniteDiffMultivar` | §2.3, App. C.1 | Multivariate stencils `numDerivStencil`, `numDerivCube`, Lemma 2 (repaired), block invariance |
| `Papers.arxiv_2210_01554.Estimators` | §2.4–2.6, App. C.2 | Estimators `estMain`, `estTilde`, centered cell residuals, Lemma 3 |
| `Papers.arxiv_2210_01554.MainBounds` | §2.1–2.2, §2.4, §2.6 | Haber's and oracle estimator bounds, random-weight rewrite, even-order identity, Theorem 1 (repaired constants) |
| `Papers.arxiv_2210_01554.AsymptoticVariance` | §2.7, App. C.3 | Asymptotic variance formulas `asympVarMain`, `asympVarTilde`, Lemma 5 (block-invariant stencils) |
| `Papers.arxiv_2210_01554.CentralLimit` | §2.7 | Lindeberg–Feller criterion (Lemma 4) and central limit theorem (Theorem 2) |
| `Papers.arxiv_2210_01554.Vanishing` | §3.1–3.2, §4.2, App. C.4 | Zero extension `zeroExt`, Lemma 6 (`lemma_expectation`), vanishing estimator `estVanish`, evaluation count `inCubeEvalCount`, truncated-sum formula |
| `Papers.arxiv_2210_01554.VanishingBounds` | §3.2, §4.1 | Theorem 3 (`thm_main_vanish`, `thm_main_vanish_uniform`), multi-run variance estimator `multiRunVarEst` |
| `Papers.arxiv_2210_01554.Transform.Defs` | App. A | Student-like map `studentMap`, Jacobian `studentJac`, transformed integrand `transIntegrand`, change of variables |
| `Papers.arxiv_2210_01554.Transform` | App. A | Proposition 1 (`prop_Rs_radial`, `prop_Rs_oneDim`) and Remark 3 (`prop_Rs_radial_of_exponent`) |
| `Papers.arxiv_2210_01554.Errata` | §2.3, §2.6–2.7, §3.2, App. A | Formal counterexamples for the five minor adjustments in `arXiv:2210.01554v2` |

## Paper-to-Lean Statement Mapping

| Paper Reference (`arXiv:2210.01554v2`) | Lean Declaration(s) | Notes |
| --- | --- | --- |
| §1.4 Taylor theorem (`eq:Taylor`–`eq:Taylor2`) | `taylor_cube`, `taylor_rn` | Exact Lagrange-form multivariate remainder |
| §2.1 Haber's estimators (`eq:Haber`, `eq:HaberII`) | `haberI`, `haberII`, `integral_haberI`, `integral_haberII`, `rmse_haberI_le`, `rmse_haberII_le` | Unbiasedness and optimal RMSE rates |
| §2.2 Oracle control variate `I^*_{r,k}` | `estOracle`, `integral_estOracle`, `rmse_estOracle_le`, `ae_estOracle_eq_cubeIntegral_of_crNorm_eq_zero` | Exactness on polynomials of degree `< r` |
| Lemma 1 (`lemma:num_deriv`) | `lemma_num_deriv` | Univariate Vandermonde finite-difference error bound |
| Remarks 1–2 (§2.3) | `isUnit_vandermondeCoeffMatrix`, `fdWeights_forward3Kappa`, `fdWeights_central3Kappa`, `forward3_second_deriv_bound`, `central3_second_deriv_bound` | Invertibility and forward/central 3-point schemes |
| Lemma 2 (`lemma:num_deriv2`, `eq:deriv`) | `abs_numDerivCube_sub_partialDerivCube_le`, `numDerivStencil_snd_mem_gridFinset`, `numDerivStencil_snd_dist_le`, `numDerivStencil_snd_eq_of_apply_eq_zero`, `numDerivStencil_fst_eq_prod_weightAlphabet` | Tensor-product stencil construction; counterexample to Condition 3 in `erratum_lemma_num_deriv2` |
| §2.4–2.5 Estimators (`eq:estimator`, `eq:estimator_tilde`) | `estMain`, `estTilde`, `estMainWith_even_eq_pred`, `estMain_eq_haberII_add_sum_weight` | Even-order identity and random-weight representation |
| Lemma 3 (`lemma:main`) | `estMain_sub_cubeIntegral_eq_sum`, `abs_mainCellResidual_le`, `estTilde_sub_cubeIntegral_eq_sum`, `abs_tildeCellResidual_le` | Centered cell-residual decomposition and uniform `O(k^{-r})` bound |
| Theorem 1 (`thm:main`) | `thm_main_estMain`, `thm_main_estTilde`, `integral_estMain`, `rmse_estMain_le`, `ae_abs_estMain_sub_cubeIntegral_le`, `prob_abs_estMain_sub_cubeIntegral_le`, `ae_estMain_eq_cubeIntegral_of_crNorm_eq_zero` (and `estTilde` counterparts) | Explicit `3^{1/2+r/s}` / `2^{1/2+r/s}` conversion factors; counterexample to reused-constant claim in `erratum_thm_main_constant` |
| Lemma 4 (`lemma:CLT`) | `lemma_CLT_estMain`, `lemma_CLT_estMain_tendstoInDistribution`, `lemma_CLT_estTilde`, `lemma_CLT_estTilde_tendstoInDistribution` | Proved via Lindeberg–Feller CLT |
| Lemma 5 (`lemma:var`, `eq:clt_condition`, `eq:lim_var`) | `lemma_var_estMain`, `lemma_var_estTilde`, `asympVarMain`, `asympVarTilde` | Block-invariant stencil family `numDerivStencil`; counterexample to arbitrary block stencils in `erratum_lemma_var_transport` |
| Theorem 2 (`thm:clt`) | `thm_clt_estMain`, `thm_clt_estMain_tendstoInDistribution`, `thm_clt_estTilde`, `thm_clt_estTilde_tendstoInDistribution` | CLT under positive asymptotic variance |
| Lemma 6 (`lemma:expectation`) | `lemma_expectation` | Odd-scale shift expectation identity |
| §3.2 Vanishing estimator (`eq:est_vanish`) | `estVanish`, `estVanish_one_eq_haberI`, `estVanish_two_eq_haberII`, `integral_inCubeEvalCount` | Recovers Haber's estimators for `r = 1, 2`; counterexample to evaluation upper bound in `erratum_vanish_eval_upper_bound` |
| Theorem 3 (`thm:main_vanish`) | `thm_main_vanish`, `thm_main_vanish_uniform`, `estVanish_unbiased` | Unbiasedness, RMSE, a.s., and Hoeffding bounds |
| §4.1 Variance estimation (`sub:variance`) | `multiRunVarEst`, `integral_multiRunVarEst_eq_variance`, `variance_multiRunVarEst_le` | Unbiasedness and `O(n^{-3-4r/s})` variance bound |
| §4.2 Automatic order selection (`sub:compute_all_orders`) | `estVanish_eq_sum_truncated` | Reuse of `r` truncated odd-scale sums across orders `r' ≤ r` |
| Proposition 1 (`prop:Rs`, `eq:f_trans`) & Remark 3 | `cubeIntegral_transIntegrand`, `prop_Rs_radial`, `prop_Rs_radial_of_exponent`, `prop_Rs_oneDim`, `radialDecayExponent_anti` | Repaired under radial decay `(1 + ‖x‖)^c` (exact match for `s = 1`); counterexample to product decay for `s ≥ 2` in `erratum_prop_Rs_product_decay` |

## Formalization Notes

All citations below refer to the compiled LaTeX source `paper.tex`
of Nicolas Chopin and Mathieu Gerber, *Higher-order stochastic integration through cubic
stratification*, `arXiv:2210.01554v2`. Each adjustment is paired with a formal counterexample in
`Papers/arxiv-2210.01554/Errata.lean` and a sharp repaired theorem under standard Lean axioms.

1. **Coordinate-injectivity condition in Lemma 2 (`lemma:num_deriv2`, `paper.tex:752–775`, Condition 3 at `paper.tex:761`, `arXiv:2210.01554v2`):**
   Lemma 2 states that for $k \ge r$, $c \in \mathfrak{C}_{0,k}$, $|\alpha| < r$, and
   $l_{r,\alpha} = \prod_{i=1}^{|\alpha|_0} (r - i + 1)$ grid points
   $\{c^{(q)}\}_{q=1}^{l_{r,\alpha}} \subset \mathfrak{C}_{0,k}$ satisfying
   $\|c - c^{(q)}\|_\infty \le (r-1)/k$ (Condition 1) and pairwise distinctness in every active
   coordinate, $c_j^{(q)} \ne c_j^{(q')}$ for all $q \ne q'$ whenever $\alpha_j \ne 0$ (Condition 3),
   weights $\{w_j\}$ give an order-$k^{-(r-|\alpha|)}$ approximation. For $s = 2$, $r = 3$, and
   $\alpha = (1, 1)$, we have $l_{3,\alpha} = 3 \times 2 = 6$, while any coordinate $j$ admits at
   most $2(r - 1) + 1 = 5$ grid coordinates in $\mathfrak{C}_{0,k}$ within distance $(r-1)/k = 2/k$
   of $c_j$. Thus no $6$-point stencil can simultaneously satisfy Conditions 1 and 3
   (`Papers.arxiv_2210_01554.erratum_lemma_num_deriv2`). Following the constructive tensor-product
   recursion in Appendix C.1 (`paper.tex:1908–2075`), each 1D differentiation step uses pairwise
   distinct offsets along the active coordinate (of sizes $r, r-1, \dots$) rather than global
   injectivity across all $l_{r,\alpha}$ Cartesian-product nodes (`numDerivStencil`, `numDerivCube`,
   `abs_numDerivCube_sub_partialDerivCube_le` in `FiniteDiffMultivar.lean`).

2. **Constant re-use between Lemma 3 (`lemma:main`) and Theorem 1 (`thm:main`, `paper.tex:947–967`, `arXiv:2210.01554v2`):**
   Theorem 1 takes $\widehat{C}_{s,r}$ to be the exact constant from Lemma 3
   (`max_c ‖h_{k,c}‖_∞ ≤ Ĉ_{s,r} ‖f‖_r k^{-r}`) and states bounds in terms of $n = 3 k^s$ (for
   $\widehat{\mathcal{I}}_{r,k}$) and $n = 2 k^s$ (for $\widetilde{\mathcal{I}}_{r,k}$) with the
   same constant $\widehat{C}_{s,r}$ (and $\widetilde{C}_{s,r}$). Substituting $k = (n/3)^{1/s}$ or
   $k = (n/2)^{1/s}$ omits the factor $3^{1/2+r/s}$ (or $2^{1/2+r/s}$) in parts 2 and 4 and
   $3^{r/s}$ (or $2^{r/s}$) in part 3. For $s = 1$, $r = 1$, and $f(u) = u_0$, the constant
   $C = 1/2$ satisfies Lemma 3 for $\widetilde{\mathcal{I}}_{1,k}$, yet for every $k \ge 1$ the
   exact RMSE is $(1/\sqrt{12}) k^{-3/2} > (1/2) (2k)^{-3/2}$
   (`Papers.arxiv_2210_01554.erratum_thm_main_constant`). The formalization includes the explicit
   conversion factors $3^{1/2+r/s}$ and $3^{r/s}$ for $\widehat{\mathcal{I}}_{r,k}$
   (`rmse_estMain_le`, `ae_abs_estMain_sub_cubeIntegral_le`,
   `prob_abs_estMain_sub_cubeIntegral_le`) and $2^{1/2+r/s}$ and $2^{r/s}$ for
   $\widetilde{\mathcal{I}}_{r,k}$ (`rmse_estTilde_le`, `ae_abs_estTilde_sub_cubeIntegral_le`,
   `prob_abs_estTilde_sub_cubeIntegral_le`), and absorbs them into an $(s, r)$-dependent constant in
   `thm_main_estMain` and `thm_main_estTilde` (`MainBounds.lean`).

3. **Block-invariance requirement in Lemma 5 (`lemma:var`, `paper.tex:1096–1114`, `arXiv:2210.01554v2`):**
   Lemma 5 assumes only that for each $c \in \mathfrak{C}_{0,k}$, the numerical derivative
   $\widehat{D}_k^\alpha f(c)$ uses a Lemma 2 stencil whose nodes lie in the $r$-block $B_{q(c)}$,
   without requiring that the local stencil offsets and weights inside each $r$-block agree with
   the fixed reference $r$-block stencil defining $\widehat{\mathcal{I}}_{r,r}(g_\alpha)$ in
   `(eq:clt_condition)`. Because finite-difference schemes of order $r - |\alpha|$ differ in their
   $O(k^{-(r-|\alpha|)})$ leading error terms, different valid stencils inside the same $r$-block
   yield different asymptotic variances; at $k = r = 4$ and $s = 2$, two valid Lemma 2 stencils for
   $\alpha = (1, 1)$ differing only in the coordinate differentiation order produce strictly
   different variances on $f(u) = (u_0 - 1/2)^3 (u_1 - 1/2)$
   (`Papers.arxiv_2210_01554.erratum_lemma_var_transport`). Fixing a block-invariant stencil
   family whose relative offsets and weights depend only on the block-local residue $j \bmod r$
   (`numDerivStencil`, `numDerivStencil_block_invariant` in `FiniteDiffMultivar.lean`) recovers
   Lemma 5 (`lemma_var_estMain`, `lemma_var_estTilde` in `AsymptoticVariance.lean`) and Theorem 2
   (`thm_clt_estMain`, `thm_clt_estTilde` in `CentralLimit.lean`).

4. **Missing factor $r$ in the Section 3.2 evaluation upper bound (`paper.tex:1332–1333`, `arXiv:2210.01554v2`):**
   For the random number $n$ of in-cube evaluations of $f$ used by the vanishing estimator
   $\widehat{\mathcal{I}}_{r,k}^0(f)$, the text states $(k - 2m_r)^s \le n \le (k + 2m_r)^s$ with
   probability one, omitting the factor $r$ (each of the $(k + 2m_r)^s$ cells evaluates $\bar{f}$
   at $r$ scales $\lambda_1, \dots, \lambda_r$, and the preceding line correctly gives
   $\mathbb{E}[n] = r k^s$). For $s = 1$, $r = 2$, and $k = 10$, we have $m_2 = 1$ and
   $(k + 2m_2)^1 = 12$, whereas $n = 20 > 12$ almost surely
   (`Papers.arxiv_2210_01554.erratum_vanish_eval_upper_bound`). The sharp almost-sure upper bound
   is $n \le r(k + 2m_r)^s$ (used in `thm_main_vanish` and `thm_main_vanish_uniform` in
   `VanishingBounds.lean`), with exact expectation $\mathbb{E}[n] = r k^s$
   (`integral_inCubeEvalCount` in `Vanishing.lean`).

5. **Coordinate-product decay condition in Proposition 1 (`prop:Rs`, `eq:cond_g`, `paper.tex:1799–1820`, `arXiv:2210.01554v2`):**
   Condition `(eq:cond_g)` requires
   $\lim_{\|x\| \to \infty} \max_{|\alpha| \le r} D^\alpha g(x) \prod_{i=1}^s |x_i|^c = 0$ for all
   $c > 0$. For $s \ge 2$, the product $\prod_{i=1}^s |x_i|^c$ vanishes identically along every
   coordinate hyperplane $\{x_j = 0\}$, so `(eq:cond_g)` does not prevent $D^\alpha g(x)$ from
   decaying too slowly along coordinate axes as $\|x\| \to \infty$. For $s = 2$, $r = 1$, and
   $\tau = 1$, the smooth integrable function
   $g(x_0, x_1) = \frac{x_1}{1 + x_0^2} \exp(-x_1^2 (1 + x_0^2))$ satisfies `(eq:cond_g)` for every
   $c > 0$, yet $\partial_1 f_{g,\psi}(t, 1/2) \ge 64$ for all $t \in (0, 1)$, so
   $f_{g,\psi} \notin \mathcal{C}_0^1([0, 1]^2)$
   (`Papers.arxiv_2210_01554.erratum_prop_Rs_product_decay`). Replacing the coordinate product
   $\prod_{i=1}^s |x_i|^c$ by the radial polynomial weight $(1 + \|x\|)^c$ (`prop_Rs_radial`), or
   more sharply by the explicit $\tau$-dependent exponent $(s + r)(1 + 1/\tau)$ matching Remark 3
   (`prop_Rs_radial_of_exponent`, `radialDecayExponent_anti` in `Transform.lean` and
   `Transform/Defs.lean`), repairs Proposition 1; for $s = 1$, the original condition coincides
   with radial decay and holds as stated (`prop_Rs_oneDim`).
