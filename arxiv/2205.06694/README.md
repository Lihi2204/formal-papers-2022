# On the use of a local $\hat{R}$ to improve MCMC convergence diagnostic

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Théo Moins, Julyan Arbel, Anne Dutfoy, and Stéphane Girard, *On the use of a local $\hat{R}$ to improve MCMC convergence diagnostic* (`arXiv:2205.06694`).

## Formalization Notes

Notes on compiled-source statement discrepancies encountered while formalizing Théo Moins, Julyan Arbel, Anne Dutfoy, and Stéphane Girard, *On the use of a local $\hat{R}$ to improve MCMC convergence diagnostic* (`arXiv:2205.06694`, `basic_template.tex`; the staged archive does not specify a revision suffix `vN`).

### 1. Continuity and within-chain dependence hypotheses in Proposition 2.3(i) (`prop:asymptotic_R-hat`)

- **Source location**: `content/local_rhat.tex`, Proposition 2.3(i) (`\label{prop:asymptotic_R-hat}`, lines 106–110 of `arXiv:2205.06694`), compared with its proof in `content/appendix.tex` (lines 148–166) and Appendix C.1 (`content/appendix.tex`, line 562).
- **Description of the discrepancy**:
  Proposition 2.3(i) states that if all $m$ chains are mutually independent and have converged to a common marginal distribution $F \coloneqq F_1 = \dots = F_m$, then the finite-sample distribution of $\hat{R}_\infty$ does not depend on the underlying distribution $F$. In the proof (`content/appendix.tex`, line 148), the authors introduce continuity and strict monotonicity of $F$ so that the probability integral transform $F(\theta^{(i,j)})$ has standard uniform marginals, and in Appendix C.1 (`content/appendix.tex`, line 562) they specialize to i.i.d. draws (where $mn$ equals the effective sample size).

  Without continuity of the cumulative distribution function of $F$ (and a shared within-chain dependence / copula structure across the $m$ chains), the finite-sample law of $\hat{R}_\infty$ depends on $F$: atoms in $F$ create positive-probability sample ties across and within chains that alter the distribution of the empirical CDFs $\hat{F}_j(x)$. For example, with $m = 2$ mutually independent i.i.d. chains of length $n = 2$, under $F_1 = \delta_0$ all four draws equal $0$ almost surely and $\hat{R}_\infty = 1$ with probability $1$, whereas under $F_2 = \mathcal{U}(0, 1)$ the event $0 < \theta^{(1,1)} < \frac{1}{4} < \theta^{(2,1)} < \frac{1}{2} < \theta^{(1,2)}, \theta^{(2,2)} < 1$ has strictly positive probability, strictly positive empirical within-chain variance $\hat{W}(\theta^{(1,1)}) = \frac{1}{8} > 0$, and $\hat{R}(\theta^{(1,1)}) = \sqrt{3/2} > 1$, so $\mathbb{P}(\hat{R}_\infty > 1) > 0$.
- **Lean counterexamples**:
  In `Papers/arxiv_2205_06694/ExtendedDiagnostics.lean` (on genuine i.i.d. product laws `Measure.pi` over `Measure.dirac (0 : ℝ)` and `TauCeti.Probability.uniformMeasure (0 : ℝ) 1` for $m = 2$, $n = 2$):
  - `Papers.arxiv_2205_06694.counterexample_empiricalLocalRInf_not_distributionFree` proves that `(Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦ Measure.dirac (0 : ℝ)).map empiricalLocalRInf ≠ (Measure.pi fun _ : Fin 2 ↦ Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1).map empiricalLocalRInf`.
  - `Papers.arxiv_2205_06694.counterexample_empiricalLocalRInfExt_not_distributionFree` proves the same non-equality for the extended $[0, \infty]$-valued supremum `Papers.arxiv_2205_06694.empiricalLocalRInfExt`.
- **Formalized statement**:
  When `cdf F` is continuous (`Continuous (cdf F)`):
  - For any uniform-rank array $U : \Omega \to \mathrm{Fin}\, n \to \mathrm{Fin}\, m \to \mathbb{R}$ (allowing arbitrary within-chain serial dependence / copula structure fixed in rank space) with coordinates almost surely in $(0, 1)$, transforming every draw by `F.quantile` leaves the law of $\hat{R}_\infty$ unchanged (`Papers.arxiv_2205_06694.map_empiricalLocalRInf_comp_quantile` in `SampleAsymptotics.lean` and `Papers.arxiv_2205_06694.map_empiricalLocalRInfExt_comp_quantile` in `ExtendedDiagnostics.lean`).
  - Under i.i.d. product laws `Measure.pi (fun _ : Fin n ↦ Measure.pi (fun _ : Fin m ↦ F))`, the distribution of $\hat{R}_\infty$ coincides with the standard uniform case $\mathcal{U}(0, 1)$ and is identical across all continuous probability distributions $F_1, F_2$ on $\mathbb{R}$ (`Papers.arxiv_2205_06694.map_empiricalLocalRInf_pi_eq_uniform` and `Papers.arxiv_2205_06694.map_empiricalLocalRInf_pi_eq` in `SampleAsymptotics.lean`; `Papers.arxiv_2205_06694.map_empiricalLocalRInfExt_pi_eq_uniform` and `Papers.arxiv_2205_06694.map_empiricalLocalRInfExt_pi_eq` in `ExtendedDiagnostics.lean`).
  - Pointwise for any sample array (including correlated Markov chains), if `cdf F` is strictly increasing (`StrictMono (cdf F)`), applying `cdf F` preserves $\hat{R}_\infty$ identically (`Papers.arxiv_2205_06694.empiricalLocalRInf_comp_cdf_eq`).

### 2. Intermediate formula in Lemma D.4 (`lem:laplace_uniform_proof`)

- **Source location**: `content/appendix.tex`, Lemma D.4 (`\label{lem:laplace_uniform_proof}`, lines 804–825 of `arXiv:2205.06694`), compared with Appendix A.1 (lines 16–22).
- **Description of the discrepancy**:
  In Appendix A.1 (lines 16–22), the authors study the two-chain pair $\mathcal{U}(-2\sigma, 2\sigma)$ vs. $\mathcal{L}(0, \sigma)$ ($\sigma > 0$) and state
  $$
  R_\infty = \sqrt{1 + \frac{1}{2(2e^2 - 1)}}.
  $$
  In Lemma D.4 (lines 804–821), the scale parameter is halved to $F_1 = \mathcal{U}(-\sigma, \sigma)$ and $F_2 = \mathcal{L}(0, \sigma / 2)$ ($\sigma > 0$), and the statement asserts that $R(x) = R_1(x / \sigma)$ with
  $$
  R_1^2(x) =
  \begin{cases}
    1 + \dfrac{e^{-|x|}}{2(2 - e^{-|x|})} & \text{if } |x| \ge 2, \\[6pt]
    1 + \dfrac{1}{2}\dfrac{(|x|/2 - 1 + e^{-|x|})^2}{1 - x^2 / 4 + 2 e^{-|x|}(2 - e^{-|x|})} & \text{if } |x| \le 2,
  \end{cases}
  $$
  and $R_\infty = R(\pm \sigma) = R_1(\pm 1) = \sqrt{1 + \frac{1}{2(2e^2 - 1)}}$.

  While the headline supremum identity $R_\infty = R(\pm \sigma) = \sqrt{1 + \frac{1}{2(2e^2 - 1)}}$ holds for both parametrizations, the printed intermediate formula for $R_1$ has three mismatches:
  1. **Rescaling factor of $2$**: The cutoff $|x| = 2$ and exponential $e^{-|x|}$ in $R_1$ correspond to Appendix A.1's pair $(\mathcal{U}(-2, 2), \mathcal{L}(0, 1))$, not $(\mathcal{U}(-1, 1), \mathcal{L}(0, 1/2))$. For $(\mathcal{U}(-\sigma, \sigma), \mathcal{L}(0, \sigma / 2))$, the standardized argument is $2x / \sigma$ rather than $x / \sigma$ (so $|2x / \sigma| = 2 \iff |x| = \sigma$).
  2. **Extraneous factor of $2$ in the interior denominator**: For $F_1 = \mathcal{U}(-2, 2)$ and $F_2 = \mathcal{L}(0, 1)$ at $x = -u$ with $u \in [0, 2]$, one has $F_1(-u)(1 - F_1(-u)) = \frac{1}{4}(1 - u^2/4)$ and $F_2(-u)(1 - F_2(-u)) = \frac{1}{4} e^{-u}(2 - e^{-u})$, so
     $$
     2\bigl(F_1(-u)(1 - F_1(-u)) + F_2(-u)(1 - F_2(-u))\bigr) = \frac{1}{2}\bigl(1 - u^2 / 4 + e^{-u}(2 - e^{-u})\bigr).
     $$
     The factor $2$ before $e^{-|x|}(2 - e^{-|x|})$ in line 813 is extraneous; removing it makes the two branches agree continuously at $|x| = 2$, whereas the printed formula has a jump discontinuity at $|x| = 2$ ($1 + \frac{1}{4(2e^2 - 1)}$ from $|x| \le 2$ vs. $1 + \frac{1}{2(2e^2 - 1)}$ from $|x| \ge 2$).
  3. **Evaluation argument in line 818**: Line 818 writes $R(\pm \sigma) = R_1(\pm 1)$, whereas the cutoff is at $\pm 2$ (as used in line 824 of the proof, which evaluates $R_1(-2)$).
- **Lean counterexamples**:
  In `Papers/arxiv_2205_06694/ClosedFormExamples.lean` (on the genuine `TauCeti.Probability.uniformMeasure` and `TauCeti.Probability.laplaceMeasure` probability measures):
  - `Papers.arxiv_2205_06694.counterexample_lem_laplace_uniform_at_sigma` proves that for $\sigma = 1$ ($F_1 = \mathcal{U}(-1, 1)$, $F_2 = \mathcal{L}(0, 1/2)$) at $x = 1$,
    $R(1)^2 = 1 + \frac{1}{2(2e^2 - 1)}$, while the printed formula evaluated at $x / \sigma = 1$ satisfies `paperUnifLaplaceR1Sq (1 / 1) ≠ R(1)^2` and `√(paperUnifLaplaceR1Sq 1) ≠ √(1 + 1 / (2 * (2 * Real.exp 2 - 1)))`.
  - `Papers.arxiv_2205_06694.counterexample_lem_laplace_uniform_a1_interior` proves that even under Appendix A.1's scaling ($\sigma = 1$ in $\mathcal{U}(-2\sigma, 2\sigma)$ vs. $\mathcal{L}(0, \sigma)$, i.e. $\mathcal{U}(-2, 2)$ vs. $\mathcal{L}(0, 1)$), at $x = 1$ the true value $R(1)^2$ disagrees with `paperUnifLaplaceR1Sq 1` due to the extra factor of $2$ in the interior denominator.
- **Formalized statement**:
  Define the continuous standardized profile `Papers.arxiv_2205_06694.unifLaplaceProfileSq` by
  $$
  R_{\mathrm{prof}}^2(u) =
  \begin{cases}
    1 + \dfrac{e^{-|u|}}{2(2 - e^{-|u|})} & \text{if } |u| \ge 2, \\[6pt]
    1 + \dfrac{1}{2}\dfrac{(|u|/2 - 1 + e^{-|u|})^2}{1 - u^2 / 4 + e^{-|u|}(2 - e^{-|u|})} & \text{if } |u| \le 2,
  \end{cases}
  $$
  and `Papers.arxiv_2205_06694.unifLaplaceProfile u = √(unifLaplaceProfileSq u)`. Then for every $\sigma > 0$ and $x \in \mathbb{R}$:
  - For $(\mathcal{U}(-\sigma, \sigma), \mathcal{L}(0, \sigma / 2))$: $R(x) = R_{\mathrm{prof}}(2x / \sigma)$ (`Papers.arxiv_2205_06694.localR_unifLaplaceChainCdf`) and $R_\infty = R(\pm \sigma) = R_{\mathrm{prof}}(\pm 2) = \sqrt{1 + \frac{1}{2(2e^2 - 1)}}$ (`Papers.arxiv_2205_06694.localRInf_unifLaplaceChainCdf`).
  - For $(\mathcal{U}(-2\sigma, 2\sigma), \mathcal{L}(0, \sigma))$: $R(x) = R_{\mathrm{prof}}(x / \sigma)$ (`Papers.arxiv_2205_06694.localR_unifLaplaceA1ChainCdf`) and $R_\infty = \sqrt{1 + \frac{1}{2(2e^2 - 1)}}$ (`Papers.arxiv_2205_06694.localRInf_unifLaplaceA1ChainCdf`).

## Source & Attribution

- **Title**: On the use of a local $\hat{R}$ to improve MCMC convergence diagnostic
- **Authors**: Théo Moins, Julyan Arbel, Anne Dutfoy, and Stéphane Girard
- **Copyright**: Copyright © 2022 Théo Moins, Julyan Arbel, Anne Dutfoy, and Stéphane Girard (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2205.06694> (`arXiv:2205.06694v2`, dated 2022-05-13; the staged source archive the source archive does not record a revision suffix `vN` in `SOURCE_LICENSE.txt`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 without warranties (see Section 5, Disclaimer of Warranties and Limitation of Liability, at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2205_06694.lean` and `Papers/arxiv_2205_06694/*.lean`, together with this `README.md`, constitute an AI-generated formalization adapted from the source preprint, translating and formalizing the mathematical definitions, statements, and proofs in Lean 4 (with statement notes and repairs for Proposition 2.3(i) and Lemma D.4 documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or licensors is implied.

## Formalized Scope

The formalization proves all compiled mathematical definitions, propositions, lemmas, corollaries, and closed-form calculations in `basic_template.tex` (following all `\input`ed files in `content/` strictly before `\end{document}`) inside `namespace Papers.arxiv_2205_06694`:

1. **Population local $R(x)$ and $R_\infty$** (Sections 2.1, 3.1; Appendices B.1, D):
   - Law of total variance (`eq:LTV`) on discrete chain conditioning;
   - Univariate and multivariate closed-form identities for $W(x)$, $B(x)$, and $R(x)$ (Proposition 2.1 / `prop-calcul-R`, `eq:R_theorique`, `eq:R_theorique_multi`);
   - Structural properties of $R(x)$ in both $[0, \infty]$ (`ℝ≥0∞`) and $\mathbb{R}$: $R(x) \ge 1$, unconditional equality characterization $R(x) = 1 \ \forall x \in \mathbb{R} \iff F_1 = \dots = F_m$ for arbitrary Borel distributions via `localRExt_cdf_eq_one_iff` (alongside the continuous real-valued form `localR_eq_one_iff_of_continuous` and blowup-guarded form `localR_eq_one_and_no_blowup_iff`), univariate and multivariate tail convergence $R(x) \to 1$, continuity under overlapping supports, and finiteness of $R_\infty = \sup_x R(x)$ (Proposition 2.2 / `prop-first`, Section 3.1);
   - Single-deviant chain identities, symmetry about $0$, and support-endpoint supremum reductions (Lemma D.1 / `lem-support`).
2. **Sample local $\hat{R}(x)$, asymptotic distribution, and threshold elicitation** (Sections 2.2–2.4; Appendices B.1, C.1):
   - Empirical chain and pooled CDFs, both real-valued and $[0, \infty]$-valued sample $\hat{R}(x)$ and $\hat{R}_\infty$ (univariate and multivariate, including $\hat{R}_\infty = \infty$ on separated empirical chains), finite-range cardinality bounds ($\le nm + 1 \le m(n + 1)$), and exact sample-point attainment $\hat{R}_\infty = \max_{i,j} \hat{R}(\theta^{(i,j)})$;
   - Distribution-freeness of $\hat{R}_\infty$ under continuous target distributions via strict monotone invariance, quantile coupling, and i.i.d. product laws, together with compiling counterexamples showing that continuity of $F$ is required when ties occur (Proposition 2.3(i) / `prop:asymptotic_R-hat`; see `## Formalization Notes`);
   - Local effective sample size $\mathrm{ESS}(x)$ (`eq-def-local-ESS`), pooled Markov chain CLT (`eq:CLT_MC`), ANOVA centering quadratic form and its exact $\chi^2_{m-1}$ law via orthogonal projection, asymptotic $\chi^2_{m-1}$ convergence of $\mathrm{ESS}(x)(\hat{R}^2(x) - 1)$ with consistent plug-in estimator corollary and concrete i.i.d. witnesses (Proposition 2.3(ii) / `prop:asymptotic_R-hat`);
   - Threshold $R_{\lim,\alpha}(x)$ (`eq-Rlimite`) and convergence of the Type I error $\mathbb{P}(\hat{R}(x) \ge R_{\lim,\alpha}(x))$ to $\alpha$.
3. **Multivariate copula bounds and directional dependence sensitivity** (Sections 3.1–3.3; Appendix B.2):
   - Standardization of continuous margins $R_\infty(F_1, \dots, F_m) = R_\infty(C_1, \dots, C_m)$ (Lemma B.1 / `lem-invariance`);
   - Two-chain monotonicity under pointwise copula envelopes, including unrestricted $[0, \infty]$-valued monotonicity on all of $[0, 1]^2$ (Lemma 3.1 / `lem:copule_bound`);
   - Global upper bounds $R_\infty(C_1, C_2) \le \sqrt{(d+1)/2}$ with exact attainment $R_\infty(W_d, M_d) = \sqrt{(d+1)/2}$ and planar tightness at $d = 2$ (Proposition 3.1 / `prop:global_bound`), plus the $m$-chain upper bound $R_\infty(C_1, \dots, C_m) \le \sqrt{1 + \frac{m-1}{2}(d-1)}$ (Corollary 3.1 / `cor:global_bound_d`);
   - Positive and negative lower orthant dependence (PLOD / NLOD) characterizations via Sklar copulas, exact planar PLOD bound $R_\infty(\Pi_2, M_2) = \sqrt{\frac{1}{2} + \frac{1}{\sqrt{3}}}$ and asymptotic lower bound $\sqrt{d/(2\log d)}(1+o(1))$ as $d \to \infty$ (Corollary 3.2 / `cor:PLOD_bound`), exact NLOD bound $R_\infty(\Pi_d, W_d) = \sqrt{1 + \frac{1}{2}((1 - 1/d)^{-d} - 1)^{-1}}$ with finite limit $\sqrt{1 + \frac{1}{2(e-1)}}$ as $d \to \infty$ (Corollary 3.3 / `cor:NLOD_bound`), and bivariate directional exchange between $R^+_\infty$ and $R^-_\infty$ (Corollary 3.4 / `cor:changement_bound`).
4. **Closed-form population examples** (Section 2.5; Section 4 Example 6; Appendices A.1, D):
   - Centered uniform chains $\mathcal{U}(-\sigma, \sigma)$ vs. $\mathcal{U}(-\sigma_m, \sigma_m)$ (Example 1, Lemma D.2 / `lem-unif`);
   - Heavy-tailed shifted Pareto chains $\mathrm{Pareto}(\alpha, \eta)$ vs. $\mathrm{Pareto}(\alpha, \eta_m)$ with infinite first moment for $\alpha \le 1$ (Example 2, Lemma D.3 / `lem-pareto`);
   - Uniform vs. Laplace chains (Appendix A.1, Lemma D.4 / `lem:laplace_uniform_proof`), including compiling counterexamples to the printed intermediate formula and a repaired proof of $R_\infty = R(\pm \sigma) = \sqrt{1 + \frac{1}{2(2e^2 - 1)}}$ (see `## Formalization Notes`);
   - Stationary Gaussian AR(1) chains and the shared-median identity $R(0) = 1$ alongside strict detection $1 < R_\infty$ for distinct noise scales (Example 6).
5. **GPD framework and rank-$\hat{R}$ false-negative families** (Section 1.2 L3; Section 2.5 Example 3; Appendices A.1–A.2):
   - Three-parameter shifted generalized Pareto distribution $\mathrm{GPD}(\mu, \sigma, \xi)$, threshold stability, mean over the median, and the general counterexample parametrization (`eq:system`);
   - Realization of $\mathrm{Exp}(1)$ vs. $\mathcal{U}(1 - 2\log 2, 1 + 2\log 2)$ (Example 3, Appendix A.2) and the classical $\mathcal{U}(\mu - 2\sigma, \mu + 2\sigma)$, $\mathcal{N}(\mu, \frac{\pi}{2}\sigma^2)$, and $\mathcal{L}(\mu, \sigma)$ triple sharing mean $\mu$, median $\mu$, and excess mean over the median $\sigma$.
6. **Non-vacuity witnesses and multivariate tail limits**:
   - Concrete non-degenerate intended-domain joint-hypothesis witnesses for the discrete-chain population model (`witness_population_model_uniform`), continuous overlapping-support diagnostics (`witness_overlapping_continuous_localR`), consistent plug-in $\widehat{\mathrm{ESS}}$ and Type I error calibration (`witness_iid_estESS_and_typeIError`), and Sklar margin invariance alongside strictly PLOD/NLOD copulas and random vectors (`witness_plod_nlod_and_sklar_invariance`).

Empirical Monte Carlo simulation studies and numerical tables in Sections 3.4 and 4 (Examples 4–9 executed in R/`rstan`/`localrhat` and Python/OpenTURNS), empirical quantile tables (Table 2 and Table C.1), numerical approximations in Table 1, and external figure PDFs absent from the staged TeX archive are computational experiments rather than mathematical theorems.

## Module Structure

| Module | Paper Sections / Labels | Key Declarations (`namespace Papers.arxiv_2205_06694`) |
|:--- |:--- |:--- |
| `Papers.arxiv_2205_06694` | Umbrella re-export | Re-exports all eight modules below |
| `Papers.arxiv_2205_06694.Population` | Sec. 2.1, 3.1; App. B.1, D (`eq:LTV`, `prop-calcul-R`, `prop-first`, `lem-support`) | `law_of_total_variance`, `popR_indLe_cdf_eq_pairwise_sum`, `popR_indLeVec_eq_pairwise_sum`, `localR_ge_one`, `localR_eq_one_iff_of_continuous`, `tendsto_localR_atTop`, `tendsto_localR_atBot`, `continuous_localR_of_overlapping`, `localR_singleDeviant`, `localRInf_singleDeviant_eq_sSup_Ici`, `localRInf_singleDeviant_eq_sSup_Iic` |
| `Papers.arxiv_2205_06694.ExtendedDiagnostics` | Sec. 2.1–2.3, 3.2; App. B.1–B.2, C.1 (`prop-first`, `prop:asymptotic_R-hat`, `lem:copule_bound`) | `localRExt_ge_one`, `localRExt_cdf_eq_one_iff`, `localR_eq_one_and_no_blowup_iff`, `localRInfExt_eq_ofReal_localRInf`, `tendsto_localRExt_atBot`, `tendsto_localRExt_atTop`, `localRInfExt_lt_top_of_overlapping`, `empiricalLocalRInfExt_eq_sup'_sample`, `empiricalLocalRInfExt_separated_eq_top`, `map_empiricalLocalRInfExt_pi_eq`, `twoChainRValExt_le_of_bounds`, `counterexample_empiricalLocalRInf_not_distributionFree`, `counterexample_empiricalLocalRInfExt_not_distributionFree` |
| `Papers.arxiv_2205_06694.SampleAsymptotics` | Sec. 2.2–2.4; App. B.1 (`eq:CLT_MC`, `eq-def-local-ESS`, `prop:asymptotic_R-hat`, `eq-Rlimite`) | `empiricalLocalRInf_eq_sup'_sample`, `ncard_range_empiricalLocalR_le`, `map_empiricalLocalRInf_comp_quantile`, `map_empiricalLocalRInf_pi_eq_uniform`, `tendstoInDistribution_pooled_empiricalCdf`, `hasLaw_centeringQuadForm_stdNormal`, `tendstoInDistribution_localESS_empiricalLocalR_sq_sub_one`, `tendstoInDistribution_estESS_empiricalLocalR_sq_sub_one`, `tendstoInDistribution_iid_empiricalLocalR_sq_sub_one`, `tendsto_typeIError_localRLim` |
| `Papers.arxiv_2205_06694.CopulaBounds` | Sec. 3.1–3.2; App. B.2 (`lem-invariance`, `lem:copule_bound`, `prop:global_bound`, `cor:global_bound_d`) | `localRInf_eq_copulaRInf_of_sklar`, `copulaRInf2_le_of_le`, `copulaRInf2_frechetLower_frechetUpper`, `copulaRInf2_le_global_bound`, `copulaRInf_le_global_bound` |
| `Papers.arxiv_2205_06694.OrthantDependence` | Sec. 3.3; App. B.2 (`cor:PLOD_bound`, `cor:NLOD_bound`, `cor:changement_bound`) | `isPLODVec_iff_isPLODCopula`, `isNLODVec_iff_isNLODCopula`, `copulaRInf2_le_of_isPLOD`, `copulaRInf2_indep_frechetUpper_two`, `exists_tendsto_zero_le_copulaRInf2_indep_frechetUpper`, `copulaRInf2_le_of_isNLOD`, `copulaRInf2_indep_frechetLower`, `tendsto_copulaRInf2_indep_frechetLower`, `copulaRPlus_indep_frechetUpper_eq_copulaRMinus`, `copulaRPlus_frechetLower_indep_eq_copulaRMinus` |
| `Papers.arxiv_2205_06694.ClosedFormExamples` | Sec. 2.5 Ex. 1–2; Sec. 4 Ex. 6; App. A.1, D (`lem-unif`, `lem-pareto`, `lem:laplace_uniform_proof`) | `localR_uniformChainCdf_sq_of_abs_le`, `localRInf_uniformChainCdf`, `localR_paretoChainCdf_sq_of_between`, `localR_paretoChainCdf_sq_of_ge`, `localRInf_paretoChainCdf`, `not_integrable_id_paretoChain`, `localR_unifLaplaceChainCdf`, `localRInf_unifLaplaceChainCdf`, `counterexample_lem_laplace_uniform_at_sigma`, `counterexample_lem_laplace_uniform_a1_interior`, `ar1_stationary_law_invariant`, `localR_eq_one_of_shared_median`, `one_lt_localRInf_ar1ChainCdf` |
| `Papers.arxiv_2205_06694.GPDFramework` | Sec. 1.2 L3; Sec. 2.5 Ex. 3; App. A.1–A.2 (`eq:system`) | `gpdMeasure`, `cdf_gpdMeasure_eq`, `integral_id_gpdMeasure`, `median_gpdMeasure`, `cond_Ioi_gpdMeasure`, `integral_id_cond_Ioi_median_gpdMeasure`, `gpd_equal_mean_and_mean_over_median_iff`, `gpd_counterexample_parametrization`, `expMeasure_one_and_uniform_example3_eq_mean_and_excess`, `false_negative_triple_uniform_gaussian_laplace` |
| `Papers.arxiv_2205_06694.Witnesses` | Sec. 2.1, 2.3–2.4, 3.1, 3.3; App. B.2 | `tendsto_localR_jointCdf_pi_atTop`, `tendsto_localR_jointCdf_comap_atBot`, `witness_population_model_uniform`, `witness_overlapping_continuous_localR`, `witness_iid_estESS_and_typeIError`, `witness_plod_nlod_and_sklar_invariance` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2205_06694'
lake exe axioms --module 'Papers.arxiv_2205_06694'
```
