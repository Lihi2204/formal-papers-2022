# Formalization of *Generalised Bayesian Inference for Discrete Intractable Likelihood* (`arXiv:2206.08420v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This note documents four discrepancies found while formalizing *Generalised Bayesian Inference for
Discrete Intractable Likelihood* by Takuo Matsubara, Jeremias Knoblauch, François-Xavier Briol,
and Chris. J. Oates (`arXiv:2206.08420v2`). All counterexamples and repaired downstream theorems are
formalized in Lean 4 under standard Lean axioms inside `namespace Papers.arxiv_2206_08420`.

---

### Item 1: Injectivity of $\mu_p = (\nabla^- p) / p$ on unnormalized positive functions (`supplement_text.tex:278-280`)

- **Source location**: Lemma 3 (, `supplement_text.tex:278-280`) in
  `arXiv:2206.08420v2`.
- **Note**: While Lemma 3 opens by considering a probability mass function
  $p : \mathcal{X} \to (0, \infty)$, it states the domain of the injection
  $\mu_p := (\nabla^- p)/p$ broadly as all strictly positive functions
  $\mu : F(\mathcal{X}, (0, \infty)) \to F(\mathcal{X}, \mathbb{R}^d)$. On unnormalized positive
  functions, $\mu_{c p} = \mu_p$ for every $c \neq 0$, so $p$ and $2p$ have the same image. The
  proof (`supplement_text.tex:288`) uses the normalization constraint
  $\sum_{\bm{x} \in \mathcal{X}} p(\bm{x}) = 1$, which restricts the domain to strictly positive
  probability mass functions.
- **Formalized disproof** (`Papers/arxiv_2206_08420/DiscreteFisherDivergence.lean`):
  - `Papers.arxiv_2206_08420.scoreRatio_not_injective_on_pos_functions`
- **Formalization**: `scoreRatio_eq_iff_exists_pos_const_mul` characterizes equality of score ratios on
  positive functions as proportionality by a positive constant, and
  `scoreRatio_injective_on_isPosProbDist` establishes exact injectivity on strictly positive
  probability mass functions (`IsPosProbDist p`), which directly supports
  `discreteFisherDiv_eq_zero_iff` (`prop: dif_sd_1`).

---

### Item 2: Missing separation hypotheses in Generalised Bernstein–von Mises (`supplement_text.tex:358-381`, `main_text.tex:292-305`)

- **Source location**: Theorem 3 (, `supplement_text.tex:358-381`), proof
  Part (2) and Part (6) (`supplement_text.tex:564-568, 637-641, 648`), and Theorem 1
  (, `main_text.tex:292-305`) in `arXiv:2206.08420v2`.
- **Note**: Conditions C1–C5 alone omit two uniform separation requirements needed for
  posterior concentration on $B_\epsilon(\theta_*)$:
  1. *Outside-$U$ separation (when $U \subsetneq \Theta$)*: `supplement_text.tex:637-641` deduces
     $\liminf_n \inf_{\Theta \setminus (U \cup B_\epsilon(\theta_n))} D_n(\theta) > \inf_U D$ from
     $\theta_n \in U$, which fails in the limit if $D(\theta)$ (or $D_n(\theta)$) approaches
     $D(\theta_*)$ along $\Theta \setminus U$ (for instance as $\|\theta\| \to \infty$). Heavy-tailed
     prior mass in $\Theta \setminus U$ can then dominate the posterior, driving posterior mass on
     $B_\epsilon(\theta_*)$ to $0$.
  2. *Uniform $U$-separation near $\partial U$*: `supplement_text.tex:564-568` asserts
     $\inf_{\Theta \setminus B_\epsilon(\theta_*)} D > D(\theta_*)$ from unique attainment at
     $\theta_* \in U$; even when $\Theta = U$, $D(\theta)$ can approach $D(\theta_*)$ arbitrarily
     closely near $\partial U$, again allowing boundary prior mass to capture all posterior mass as
     $n \to \infty$.
  Because Theorem 1 (`thm:bvm`) invokes Theorem 3 (`asmp:general_bvm`) without either separation
  hypothesis, the unguarded statement does not hold as stated.
- **Formalized disproofs** (`Papers/arxiv_2206_08420/GeneralisedBvM.lean`, `Papers/arxiv_2206_08420/DFDBayesCounterexample.lean`):
  - Abstract loss on $\Theta = \mathbb{R}$ satisfying literal C1–C5 and $U$-separation:
    `Papers.arxiv_2206_08420.counterexampleA_satisfies_C1_to_C5_and_U_sep`,
    `counterexampleA_posterior_ball_tendsto_zero`, `counterexampleA_not_tendsto_one`.
  - Abstract loss on $\Theta = U = B_1(0)$ satisfying literal C1–C5 without $U$-separation:
    `Papers.arxiv_2206_08420.counterexampleB_satisfies_literal_C1_to_C5`,
    `counterexampleB_posterior_ball_tendsto_zero`, `counterexampleB_not_tendsto_one`.
  - Full discrete DFD-Bayes counterexample (`threeStatePModel` on `Fin 3` over $\mathbb{R}^2$
    satisfying Standing Assumptions 1–2 with mutual independence `iIndepFun`,
    `HasDerivativeAssumption`, unique population and empirical minimizers in $U = B_1(0)$, and
    nonsingular $H_*$): `Papers.arxiv_2206_08420.thm_bvm_counterexample` and normalized
    probability-prior version `Papers.arxiv_2206_08420.thm_bvm_counterexample_probPrior` (almost
    sure posterior mass on $B_{1/2}(0)$ converges to $0$).
- **Formalization**: `GeneralisedBvM.asmp_general_bvm` and `DFDBayesAsymptotics.thm_bvm` add the sharp
  $U$-separation and almost-sure eventual outside-$U$ separation hypotheses;
  `asmp_general_bvm_of_eq` and `thm_bvm_of_eq` specialize to $\Theta = U$ where only $U$-separation
  is needed.

---

### Item 3: Missing square roots in Cauchy–Schwarz bound for exponential families (`supplement_text.tex:902`)

- **Source location**: Equation `eq: CS appendix` (`supplement_text.tex:900-903`) in Appendix E.1 of
  `arXiv:2206.08420v2`.
- **Note**: `supplement_text.tex:902` states
  $$\mathbb{E}_{X \sim p}[\exp(b_{j+}(X))] \le \mathbb{E}_{X \sim p}\!\left[\frac{p(X^{j-})^2}{p(X)^2}\right] \mathbb{E}_{X \sim p}[\exp(2 b_{j-}(X))],$$
  omitting either the square on the left-hand side or square roots on the right-hand side of the
  Cauchy–Schwarz inequality applied to $\mathbb{E}_{X \sim p}[(p(X^{j-})/p(X))\exp(b_{j-}(X))]$.
- **Formalized disproof** (`Papers/arxiv_2206_08420/ExpFamilyExamples.lean`):
  - `Papers.arxiv_2206_08420.expFamily_cauchySchwarz_literal_false`, witnessed by $p(x) = (1/2)^{x+1}$
    on $\mathbb{N}$ and $b(x) = x \log 10$ (left-hand side equals $1/10$, whereas the right-hand
    product is at most $4/100 < 1/10$).
- **Formalization**: `expFamily_exp_bPlus_integrable` proves the squared Cauchy–Schwarz inequality
  $\left(\mathbb{E}_{X \sim p}[\exp(b_{j+}(X))]\right)^2 \le \mathbb{E}_{X \sim p}[(p(X^{j-})/p(X))^2]\,\mathbb{E}_{X \sim p}[\exp(2 b_{j-}(X))]$
  along with integrability of $\exp(b_{j+}(X))$, completing `expFamilyUnnorm_hasDerivativeAssumption`
  and `expFamilyPMF_hasDerivativeAssumption` (`ex:exp_asmp`, `apx:example`).

---

### Item 4: Conway–Maxwell–Poisson parameter boundary and Appendix E.3 derivative bounds (`main_text.tex:402`, `supplement_text.tex:969, 974-975, 981-982`)

- **Source location**: Section 4.1 (`main_text.tex:402`) and Appendix E.3 (`supplement_text.tex:969,
  974-975, 981-982`) in `arXiv:2206.08420v2`.
- **Discrepancies**:
  1. *Boundary of $\Theta$ (`main_text.tex:402`)*: The text defines the CMP parameter domain as
     $\Theta = (0, \infty)^2 \cup ([0, 1] \times \{0\})$. At $\theta = (1, 0)$, $\tilde{p}_\theta(y)
     = 1$ for all $y \in \mathbb{N}$, so $Z_\theta$ diverges; at $\theta_1 = 0$ (e.g., $\theta = (0,
     0)$), $p_\theta(x) = 0$ for all $x \ge 1$, violating the strict positivity required in
     `def: dif_sd`.
  2. *Missing factor `2` in $\nabla_\theta (r_{j-}(x, \theta)^2)$ (`supplement_text.tex:969`)*: For
     $x \ge 1$, $r_{j-}(x, \theta)^2 = x^{2\theta_2}\theta_1^{-2}$ has gradient
     $(-(2 x^{2\theta_2}/\theta_1^3),\, 2 x^{2\theta_2}\log x / \theta_1^2)$;
     `supplement_text.tex:969` omits the factor `2` in both coordinates.
  3. *Literal equalities in the supremum bounds (`supplement_text.tex:974-975, 981-982`)*: For
     $U \subseteq (M_1, b_1) \times (a_2, M_2)$, the Euclidean supremum
     $\sup_{\theta \in U} \|\nabla_\theta r_{j+}(x, \theta)\|_2$ is strictly smaller than the
     coordinatewise $\ell^1$ bound $|(x+1)^{M_2}/M_1^2| + |(x+1)^{M_2}\log(x+1)/M_1|$ (refuting
     literal `=`), while for $\nabla_\theta (r_{j-}(x, \theta)^2)$ omitting the factor `2` causes
     the right-hand side of `supplement_text.tex:975` to be strictly *less* than the true supremum
     (refuting both `=` and `≤`).
- **Formalized disproofs** (`Papers/arxiv_2206_08420/ConwayMaxwellPoisson.lean`):
  - `Papers.arxiv_2206_08420.cmp_boundary_one_zero_not_summable`
  - `Papers.arxiv_2206_08420.cmp_boundary_zero_not_pos`
  - `Papers.arxiv_2206_08420.cmp_grad_rMinusSq_literal_false`
  - `Papers.arxiv_2206_08420.cmp_sup_norm_grad_rPlus_literal_false`
  - `Papers.arxiv_2206_08420.cmp_sup_norm_grad_rMinusSq_literal_false`
- **Formalization**: `cmpPMF_isPosProbDist` and `cmpPMF_isPosProbDist_zero_disp` establish summability
  and strict positivity on $(0, \infty)^2 \cup ((0, 1) \times \{0\})$; `gradVec_rPlus_cmpPMF`,
  `gradVec_rMinus_sq_cmpPMF_zero`, and `gradVec_rMinus_sq_cmpPMF` establish the exact gradients; and
  `cmp_hasDerivativeAssumption`, `cmp_hasDerivativeAssumption_of_moment`, and
  `cmp_hasDerivativeAssumption_self` verify `HasDerivativeAssumption` via valid $C^3$ upper bounds
  on open rectangles $U \subseteq (a_1, b_1) \times (a_2, b_2)$ with $a_1, a_2 > 0$.

## Source & Attribution

- **Title**: *Generalised Bayesian Inference for Discrete Intractable Likelihood*
- **Author(s)**: Takuo Matsubara, Jeremias Knoblauch, François-Xavier Briol, Chris. J. Oates
- **Copyright**: Copyright © 2022 Takuo Matsubara, Jeremias Knoblauch, François-Xavier Briol, Chris. J. Oates (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.08420 (`arXiv:2206.08420v2`); arXiv stat.ME (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes in Lean 4 all definitions, assumptions, lemmas, propositions, theorems,
examples, remarks, and appendix calculations of Matsubara, Knoblauch, Briol, and Oates
(`arXiv:2206.08420v2`, English LaTeX source), exported via
[`Papers/arxiv_2206_08420.lean`](Papers/arxiv_2206_08420/) under `namespace Papers.arxiv_2206_08420`.

- **Formalization notes & repairs**: Four discrepancies found in `arXiv:2206.08420v2`—covering
  score-ratio injectivity on unnormalized positive functions (`prop: injection`), missing separation
  hypotheses in the generalised Bernstein–von Mises theorems (`asmp:general_bvm`, `thm:bvm`), the
  missing square roots in `eq: CS appendix`, and the Conway–Maxwell–Poisson domain boundary and
  Appendix E.3 derivative formulas—are formally shown not to hold as stated via counterexample and
  repaired with all downstream theorems proved. See [Formalization Notes](#formalization-notes) for
  exact citations and symbol names. In addition, the `1/n` factor in `eq: beta star main text`
  (`main_text.tex:339`) and `1/B` factor in `supplement_text.tex:472` are both formalized
  (`calibrationScoreObj` and `calibrationScoreObjNormalized`) and shown in `Calibration.lean` to
  yield the identical minimizer `optimalBeta`.
- **Empirical experiments & plots**: The empirical Metropolis–Hastings / NUTS MCMC simulations,
  synthetic/real-world datasets (Shmueli sales data, breast-cancer RNA-seq counts), runtime
  comparisons, and numerical posterior plots (`main_text.tex` Figures 1–11 and Appendix D.4
  `fig: robustness`) are non-formalized experimental/plotting artifacts. The statistical models,
  parameterizations (including `cmpGraphicalSqUnnorm` smoothness), summability, and derivative
  assumptions analyzed in Section 4 and Appendix E are formalized.

## Module Map

### Paper Modules (`Papers/arxiv_2206_08420/`)

1. **[`DiscreteOperators.lean`](Papers/arxiv_2206_08420/DiscreteOperators.lean)** (`main_text.tex:138-164`, `supplement_text.tex:212-273`):
   Locally finite discrete product spaces `X`, boundary-extended `XStar`, zero extension `extZero`,
   all four endpoint regimes for axis shifts (`axisPlusX`, `axisPlus`, `axisMinus`), forward/backward
   differences and divergences (`fwdDiff`, `bwdDiff`, `fwdDiv`, `bwdDiv`), invertibility (`prop:invertible`),
   summation by parts `tsum_mul_extZero_coordMinus` (`prop:sumbypart`), and coordinatewise
   order-isomorphism invariances.
2. **[`DiscreteFisherDivergence.lean`](Papers/arxiv_2206_08420/DiscreteFisherDivergence.lean)** (`main_text.tex:170-200`, `supplement_text.tex:278-341`):
   Positive probability mass functions `IsPosProbDist`, `posProbMeasure`, `InL2Vec`, `scoreRatio`,
   positive-scalar counterexample `scoreRatio_not_injective_on_pos_functions` and repaired
   `scoreRatio_injective_on_isPosProbDist` (`prop: injection`, `## Formalization Notes` Item 1),
   `discreteFisherDiv` (`def: dif_sd`), nonnegativity, zero characterization, expansion
   `discreteFisherDiv_eq_expansion` (`prop: dif_sd_1`, `eq:ssd`), empirical DFD loss
   `empiricalDFDLoss` (`eq:dfd_model`, `eq: our fn`), and order-isomorphism invariance.
3. **[`Calibration.lean`](Papers/arxiv_2206_08420/Calibration.lean)** (`main_text.tex:311-362`, `supplement_text.tex:468-508`):
   Generalised Bayesian posterior `generalisedPosterior` (`eq: beta in gen bayes`), score-matching
   calibration objectives (`calibrationScoreObj`, `calibrationScoreObjNormalized`, `posteriorScoreObj`,
   `posteriorScoreObjNormalized`), normalizer independence, quadratic expansion in `β`, and Theorem 2
   `thm_beta_choice`, `thm_beta_choice_normalized`, `thm_beta_choice_posterior`, and
   `thm_beta_choice_posterior_normalized` (`thm:beta_choice`, `eq:beta_optimal`).
4. **[`SteinDiscrepancy.lean`](Papers/arxiv_2206_08420/SteinDiscrepancy.lean)** (`main_text.tex:208-211`, `supplement_text.tex:657-823`):
   General Stein operator predicate `IsSteinOperator`, `steinDiscrepancy` (`eq:SD`), discrete Stein
   operator `discreteSteinOp` (`prop: dif_sp_1`, `eq:SO_s`), $L^2$-ball Stein discrepancy
   `steinDiscrepancy_L2VecUnitBall_eq_sqrt_DFD` (`prop: dif_sp_2`), product RKHS unit ball
   embedding (`prop: dif_sp_pre3`) and discrete KSD bound `kernelSteinDiscrepancy_discrete_le_sqrt_DFD`
   (`prop: dif_sp_3`), and continuous Langevin Stein integration by parts `integral_langevinSteinOp_eq`
   and KSD bound `kernelSteinDiscrepancy_cont_le_sqrt_FD` (`prop: dif_sp_4`).
5. **[`GeneralisedBvM.lean`](Papers/arxiv_2206_08420/GeneralisedBvM.lean)** (`supplement_text.tex:358-381, 509-652`):
   Almost sure uniform convergence `lem_uc_conv`, minimizer strong consistency
   `tendsto_minimizer_of_uniform`, Taylor expansion and Hessian convergence, amended Theorem 3
   `asmp_general_bvm` and `asmp_general_bvm_of_eq` (`asmp:general_bvm`), and Counterexamples A & B
   showing failure of concentration without outside-$U$ or $U$-separation (`## Formalization Notes` Item 2).
6. **[`DFDBayesAsymptotics.lean`](Papers/arxiv_2206_08420/DFDBayesAsymptotics.lean)** (`main_text.tex:202-305, 366-383`, `supplement_text.tex:346-467`):
   DFD-Bayes posterior `dfdBayesPosterior` (`def: dksd-bayes`), normalizer/prior-scaling/order-iso
   invariances, finite-space count aggregation (`rem: cost`), Standing Assumption 2 (`asmp:standing`,
   `HasStandingAssumptions` encoding identical marginal laws `HasLaw` and mutual independence
   `ProbabilityTheory.iIndepFun`), derivative assumption `HasDerivativeAssumption` (`asmp:derivative`),
   well-specified unique minimization (`main_text.tex:264`), Theorem 1 `thm_bvm` and `thm_bvm_of_eq`,
   and mixture-proportion insensitivity on separated component regions (`sec:limitation`).
7. **[`DFDBayesCounterexample.lean`](Papers/arxiv_2206_08420/DFDBayesCounterexample.lean)** (`main_text.tex:292-305`):
   Explicit 3-state discrete exponential-like model `threeStatePModel` on `Fin 3` over $\mathbb{R}^2$
   with heavy-tailed integrable prior `threeStatePrior` and normalized probability density
   `threeStateProbPrior`, proving `thm_bvm_counterexample` and `thm_bvm_counterexample_probPrior`
   (`## Formalization Notes` Item 2).
8. **[`ExpFamilyExamples.lean`](Papers/arxiv_2206_08420/ExpFamilyExamples.lean)** (`main_text.tex:280-285`, `supplement_text.tex:870-906`):
   Discrete exponential families `expFamilyUnnorm`, `expFamilyPartition`, `expFamilyPMF`, forward and
   backward increments (`TPlus`, `bPlus`, `TMinus`, `bMinusExp`), literal counterexample
   `expFamily_cauchySchwarz_literal_false` (`eq: CS appendix`, `## Formalization Notes` Item 3), repaired
   `expFamily_exp_bPlus_integrable`, and `HasDerivativeAssumption` verification
   (`expFamilyUnnorm_hasDerivativeAssumption`, `expFamilyPMF_hasDerivativeAssumption`,
   `expFamilyPMF_hasDerivativeAssumption_of_finite`).
9. **[`NaturalExpFamilyDerivatives.lean`](Papers/arxiv_2206_08420/NaturalExpFamilyDerivatives.lean)** (`supplement_text.tex:910-943`):
   Outer product `vecOuterProd`, exact gradients, Euclidean Hessians, Hessian traces
   `laplacianTrace_empiricalDFDLoss_expFamily`, and closed-form calibration parameter
   `optimalBeta_expFamily` for natural exponential families (`apx:example_2`).
10. **[`WorkedExamples.lean`](Papers/arxiv_2206_08420/WorkedExamples.lean)** (`main_text.tex:475-579`, `supplement_text.tex:947-963, 1096-1102, 1117-1122`):
    Poisson model bridged to `ProbabilityTheory.poissonMeasure` (`poisson_hasDerivativeAssumption`),
    Ising model bridged to `ProbabilityTheory.isingGibbsMeasure` (`isingGraphPMF_isPosProbDist`
    guarded by `θ 0 ≠ 0`, `isingGibbsPMF_hasDerivativeAssumption`,
    `isingGraphPMF_hasDerivativeAssumption`), and multivariate Poisson and Conway–Maxwell–Poisson
    graphical models (`poissonGraphicalUnnorm_summable`, `cmpGraphicalUnnorm_summable`,
    `contDiff_cmpGraphicalSqUnnorm`).
11. **[`ConwayMaxwellPoisson.lean`](Papers/arxiv_2206_08420/ConwayMaxwellPoisson.lean)** (`main_text.tex:396-403`, `supplement_text.tex:964-985`):
    Univariate CMP model `cmpUnnorm`, `cmpPartition`, `cmpPMF`, summability on
    $(0, \infty)^2 \cup ((0, 1) \times \{0\})$, Poisson specialization `cmpPMF_one_eq_poisson`, $C^3$
    regularity of `cmpPartition`, exact ratio gradients, boundary and Appendix E.3 formalization notes disproofs
    (`## Formalization Notes` Item 4), and verification of `HasDerivativeAssumption` (`cmp_hasDerivativeAssumption`,
    `cmp_hasDerivativeAssumption_of_moment`, `cmp_hasDerivativeAssumption_self`).

### Shared Library Contributions (`PaperLib/`)

- **[`PaperLib.Statistics.Bayesian.LaplaceApproximation`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Bayesian/LaplaceApproximation.lean)**:
  Reusable uniform almost-sure convergence under bounded gradients on bounded convex open sets
  (`ProbabilityTheory.ae_uniform_tendsto_of_lipschitz_of_isOpen`), second-order multivariate Taylor
  remainder bounds and Euclidean Hessian symmetry/positive semidefiniteness (`euclideanHessian`,
  `euclideanHessian_isSymm`, `euclideanHessian_posSemidef_of_isLocalMin`), rescaled Gibbs density
  `rescaledGibbsDensity`, and Miller's asymptotic Laplace approximation for rescaled Gibbs
  posteriors (`tendsto_gibbsPosterior_ball_eq_one`,
  `tendsto_integral_abs_rescaledGibbsDensity_sub_gaussian`,
  `tendsto_gibbsPosterior_and_rescaledDensity_of_contDiffOn`).
