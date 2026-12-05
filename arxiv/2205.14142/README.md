# Only Classical Parameterised States have Optimal Measurements under Least Squares Loss

Lean 4 (`v4.36.0`) formalization of Wilfred Salmon, Sergii Strelchuk, and David R. M. Arvidsson-Shukur,
*Only Classical Parameterised States have Optimal Measurements under Least Squares Loss*
(`arXiv:2205.14142`, DOI `10.22331/q-2023-05-11-998`).

All compiled definitions, theorems, lemmas, and examples in the paper are formalized in
`namespace Papers.arxiv_2205_14142` and proved completely (`0` `sorry`s) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with an argument-order discrepancy in Lemma D.1
documented with compiling counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *Only Classical Parameterised States have Optimal Measurements under Least Squares Loss*
- **Author(s)**: Wilfred Salmon, Sergii Strelchuk, David R. M. Arvidsson-Shukur
- **Copyright**: Copyright © 2022 Wilfred Salmon, Sergii Strelchuk, David R. M. Arvidsson-Shukur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.14142 (`arXiv:2205.14142`); DOI: https://doi.org/10.22331/q-2023-05-11-998
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

Root umbrella: `Papers/arxiv_2205_14142.lean` exports all 10 submodules below:

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2205_14142.Defs` | Risk functions, estimator and POVM preorders, optimality, admissibility, classical states, approximate optimality, max-relative entropy, Kraus instruments, Bregman generators, and Bayesian operators |
| `Papers.arxiv_2205_14142.OptimalClassical` | Theorem 3.1 (`thm:clas_optimal`), Section 3 physical examples (thermal states, depolarizing noise, Mach-Zehnder state), and concrete optimality witnesses |
| `Papers.arxiv_2205_14142.ApproxOptimal` | Section 4 and Appendix C (Lemmas 4.1, 4.2, 4.3, and C.1) |
| `Papers.arxiv_2205_14142.BayesianConditions` | Appendix A (Lemma A.1) and Appendix B (Lemmas B.1 and B.2) |
| `Papers.arxiv_2205_14142.FullRankCommute` | Appendix B full-rank perturbation and anticommutator commutativity (Lemmas B.3 and B.4) |
| `Papers.arxiv_2205_14142.KernelBlockDiag` | Subspace isometries, matrix kernels, and block-diagonalization step for Appendix B |
| `Papers.arxiv_2205_14142.BayesianConverse` | Appendix B (Lemmas B.5 and B.6) and Theorem 3.2 (`thm:converse_to_optimality`) |
| `Papers.arxiv_2205_14142.Bregman` | Appendix D (Lemma D.1(i), Lemma D.1(ii) counterexamples and sharp repairs, Lemmas D.3 and D.4) |
| `Papers.arxiv_2205_14142.DistinguishingEstimator` | Appendix D (Lemma D.2 for open-convex Bregman and arbitrary-convex least-squares losses) |
| `Papers.arxiv_2205_14142.Admissibility` | Section 5 (Lemmas 5.1, 5.2, and the Section 5 identity-measurement admissibility characterization) |

## Main Results

Every compiled theorem and lemma in `main.tex` (plus the Section 3
examples and Section 5 corollary) maps to the declarations below (all in
`namespace Papers.arxiv_2205_14142`):

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 3.1 (`thm:clas_optimal`, L110–112) | `basisPOVM_isOptimal_of_classical`, `classical_state_has_optimal_measurement` | `OptimalClassical` |
| Section 3 examples & Theorem 3.1 witnesses (Eq. 7, 8, 9; L125, 131, 150) | `thermalState_isClassical`, `thermalState_has_optimal_measurement_leastSquares`, `depolarizingState_isClassical`, `depolarizingState_basisPOVM_isOptimal`, `depolarizingState_has_optimal_measurement_leastSquares`, `qubitDepolarizing_has_optimal_measurement`, `qubitDepolarizing_computationalBasis_isOptimal`, `machZehnderState_not_classical` | `OptimalClassical` |
| Theorem 3.2 (`thm:converse_to_optimality`, L137–139) | `isClassical_of_optimal_leastSquares`, `not_exists_optimal_of_not_classical` | `BayesianConverse` |
| Lemma 4.1 (L211–213) | `exists_additivelyOptimal_of_traceNorm_le` | `ApproxOptimal` |
| Lemma 4.2 (L221–223) | `exists_multiplicativelyOptimal_of_maxRelativeEntropy` | `ApproxOptimal` |
| Lemma 4.3 (L226–228) | `exists_locallyOptimal_of_classical_on_subset` | `ApproxOptimal` |
| Lemma 5.1 (`lem:refinable_inadmis`, L251–253) | `refineable_inadmissible`, `refineable_inadmissible_leastSquares` | `Admissibility` |
| Lemma 5.2 (`lem:const_prob_inadmis`, L260–262) | `constProb_inadmissible`, `constProb_inadmissible_leastSquares` | `Admissibility` |
| Section 5 corollary (L267) | `identityMeasurement_admissible_iff_const` | `Admissibility` |
| Lemma A.1 (`lem:uniq_bayes_ad`, L295–297) | `uniqueBayesEstimator_isAdmissible` | `BayesianConditions` |
| Lemma B.1 (`lem:optimal_for_Bayes`, L320–322) | `optimalMeasurement_isBayes` | `BayesianConditions` |
| Lemma B.2 (`lem:bayesian_conditions`, L327–337) | `isBayesPair_iff_spectral_and_anticommutator`, `isBayesMeasurement_iff_spectral_and_anticommutator` | `BayesianConditions` |
| Lemma B.3 (`lem:full_rank_case`, L370–375) | `exists_simultaneouslyDiag_anticommutator_of_posDef` | `FullRankCommute` |
| Lemma B.4 (`lem:solutions_commute`, L406–412) | `commute_of_simultaneouslyDiag_anticommutator` | `FullRankCommute` |
| Lemma B.5 (`lem:states_commute`, L437–439) | `states_commute_of_optimal_single_param` | `BayesianConverse` |
| Lemma B.6 (`lem:single_param_case`, L470–472) | `isClassical_of_optimal_single_param` | `BayesianConverse` |
| Lemma C.1 (`lem:meaus_max_true`, L518–523) | `maxRelativeEntropy_eq_log_sSup_effectRatio`, `maxRelativeEntropy_eq_top_iff`, `not_bddAbove_effectRatioSet_of_not_supportLE` | `ApproxOptimal` |
| Lemma D.1 (`lem:Breg_props`, L543–553) | `bregmanDiv_strictConvexOn_left`, `not_posteriorMean_isBayes_bregmanDiv`, `not_bregmanDiv_rev_convexOn_left`, `posteriorMean_unique_bayes_bregmanDiv_rev`, `dualMean_unique_bayes_bregmanDiv` | `Bregman` |
| Lemma D.2 (`lem:non-const_estim`, L557–559) | `exists_admissible_ne_of_nonproportional_open`, `exists_admissible_ne_of_nonproportional_leastSquares` | `DistinguishingEstimator` |
| Lemma D.3 (`lem:same_inadmiss`, L587–589) | `inadmissible_of_same_risk_not_ae_eq` | `Bregman` |
| Lemma D.4 (`lem:const_admissible`, L594–596) | `isAdmissible_iff_const_ae_of_indep` | `Bregman` |

## Upstream Declarations Reused

The formalization builds directly on canonical `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`
carriers and results rather than redefining them:

- `CslibFrontier.Foundations.Quantum.DensityMatrix` (`IsDensityMatrix`, `pureState`,
  `posSemidef_pureState`)
- `CslibFrontier.Foundations.Quantum.POVM` (`POVM`, `POVM.const`) and
  `CslibFrontier.Foundations.Quantum.POVM.Density` (`POVM.densityProb`, `POVM.sum_densityProb`,
  `POVM.densityProb_nonneg`)
- `CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing` (`traceDistance`,
  `helstromPOVM`, `helstromPOVM_densityProb_sub_false`)
- `CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy` (`SupportLE`)
- `CslibFrontier.Foundations.LinearAlgebra.Matrix.{PolarDecomposition,PosSemidefTrace,PosSemidefKernel}`
  (`Matrix.traceNorm`, `Matrix.PosSemidef.trace_mul_nonneg`, `trace_mul_eq_zero_iff`,
  `Matrix.mulVec_sum_smul_eq_zero_iff`)
- `Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv` (via
  `CslibFrontier.MachineLearning.OnlineLearning.OnlineMirrorDescent`)
- `TauCeti.Analysis.Matrix.Normal` (`TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal`)
- `TauCeti.Analysis.Calculus.Gradient` (`TauCeti.hasGradientAt_norm_sq_sub`)

## Formalization Notes

1. **Bregman divergence argument order in Lemma D.1 (`lem:Breg_props`, `main.tex:543–553`, `arXiv:2205.14142`)**:
   The paper defines the Bregman divergence in Eq. (19) (`main.tex:240`) as
   $B_g(\theta_1, \theta_2) = g(\theta_1) - g(\theta_2) - \langle \nabla g(\theta_2), \theta_1 - \theta_2 \rangle$
   and puts the estimate in the first slot of the loss $L(\hat\theta, \theta)$ in Eq. (1). Under
   this convention, Lemma D.1(i) (strict convexity in the first argument) holds
   (`Papers.arxiv_2205_14142.bregmanDiv_strictConvexOn_left`), whereas Lemma D.1(ii) (that the
   Bayes estimator equals the posterior mean $\mathbb{E}_\pi[\theta \mid x]$) does not hold for
   non-quadratic generators: for $g(x) = x^4 + x^2$ on $\mathbb{R}$ and the uniform prior on
   $\{0, 2\}$, the posterior mean $1$ has Bayes risk $10$, strictly larger than the risk $101/16$
   at $3/2$ (`Papers.arxiv_2205_14142.not_posteriorMean_isBayes_bregmanDiv`). Conversely, under
   the reversed argument order $B_g(\theta, \hat\theta)$ of Banerjee–Guo–Wang (2005), the posterior
   mean is indeed the unique Bayes minimizer
   (`Papers.arxiv_2205_14142.posteriorMean_unique_bayes_bregmanDiv_rev`), while convexity in the
   estimate slot fails for the same generator $g(x) = x^4 + x^2$ at $\theta = 10$
   (`Papers.arxiv_2205_14142.not_bregmanDiv_rev_convexOn_left`). Under the Eq. (19) order
   $B_g(\hat\theta, \theta)$, the true Bayes characterization at interior points is the dual-mean
   equation $\nabla g(x^*) = \mathbb{E}_\pi[\nabla g(\theta) \mid x]$
   (`Papers.arxiv_2205_14142.dualMean_unique_bayes_bregmanDiv`). Both properties hold
   simultaneously for the quadratic least-squares generator $g(\theta) = \|\theta\|^2$.

2. **Downstream proofs for Lemmas D.2, 5.1, and 5.2 (`main.tex:557–585`, `main.tex:251–262`, `arXiv:2205.14142`)**:
   Because Lemma D.1(ii) does not yield posterior-mean Bayes estimators for non-quadratic Bregman
   divergences in Eq. (19) order, and because a two-point prior supported on $\{\theta_1, \theta_2\}$
   also leaves Bayes estimators unconstrained on active outcomes $a$ where
   $p_a(\theta_1) = p_a(\theta_2) = 0$, our proof of Lemma D.2 constructs a finitely supported
   prior placing weight on $\{\theta_1, \theta_2\}$ plus one witness parameter per remaining active
   outcome. For general Bregman divergences on an open convex subset $\Theta \subseteq E$ of a
   finite-dimensional real Hilbert space, geometrically decaying prior weights trap each active
   outcome's unique dual-mean minimizer inside a small ball and separate $\hat\theta(a_1) \neq \hat\theta(a_2)$
   (`Papers.arxiv_2205_14142.exists_admissible_ne_of_nonproportional_open`), yielding Lemmas 5.1
   and 5.2 (`refineable_inadmissible`, `constProb_inadmissible`). For least-squares loss, a
   small-$\varepsilon$ perturbation of the uniform prior on $\{\theta_1, \theta_2\}$ establishes
   Lemmas D.2, 5.1, 5.2, and the Section 5 identity-measurement corollary on any convex subset
   $\Theta \subseteq E$ without requiring $\Theta$ to be open or $E$ to be finite-dimensional
   (`exists_admissible_ne_of_nonproportional_leastSquares`, `refineable_inadmissible_leastSquares`,
   `constProb_inadmissible_leastSquares`, `identityMeasurement_admissible_iff_const`).

3. **Minor wording & explicit regularity details (`arXiv:2205.14142`)**:
   - In Lemma 5.2 (`main.tex:261`), the statement begins with a general Bregman divergence loss
     $L$ on $\Theta$ and ends with the phrase "under least-squares loss"; both the general Bregman
     version (`constProb_inadmissible`) and the least-squares version
     (`constProb_inadmissible_leastSquares`) are proved.
   - In Lemma 4.3 (`main.tex:226–228`), `exists_locallyOptimal_of_classical_on_subset` records
     `NullMeasurableSet Γ volume` and `volume Γ ≠ ⊤` so that `volume (Θ \ Γ) = volume Θ - volume Γ`
     is well-defined in `ℝ≥0∞`.
   - In Lemmas B.2–B.6 (`main.tex:327–472`), convexity of $\Theta \subseteq \mathbb{R}$ (the
     standing hypothesis of Theorem 3.2) is stated explicitly so that the optimal Hermitian
     operator $\Lambda$'s spectrum lies in $\Theta$.
