# Mixture Representations of Noncentral Distributions (`arXiv:2206.10236v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source of `arXiv:2206.10236v1` (`main.tex`).

### 1. Section 2.2, Remark 4(b) (lines 238–242): Parameter subscript in the squared hyperbolic secant density

- **Compiled statement**: Remark 4(b) writes $\tilde{f}_\theta$ for the density of $(X + \theta)^2$ and states
  $$\tilde{f}_\theta(x) = \frac{1}{2\sqrt{x}} f_\theta(\sqrt{x}) = \sum_{k=0}^\infty w_\theta(k) \tilde{g}_k(x) \quad \text{for all } x > 0,$$
  where $\theta = \theta(\delta) = 2 / (e^{-\delta} + e^\delta)^2$ is the rescaled parameter defined in Section 2.2 and $f_\delta$ is the density of $|X + \delta|$.
- **Note**: Substituting the rescaled parameter $\theta = \theta(\delta)$ in place of $\delta$ on the left-hand side does not match the right-hand side $\sum_{k=0}^\infty w_{\theta(\delta)}(k) \tilde{g}_k(x) = \frac{1}{2\sqrt{x}} f_\delta(\sqrt{x})$, which is the density of $(X + \delta)^2$ rather than $(X + \theta)^2$.
- **Counterexample**: At $\delta = 3 \neq 0$ and $x = 9 > 0$, we have $\theta(3) \in (0, 1)$, so $f_{\theta(3)}(3) / 6 < (6\pi)^{-1} < f_3(3) / 6 = \sum_{k=0}^\infty w_{\theta(3)}(k) \tilde{g}_k(9)$. This is formalized in `Papers.arxiv_2206_10236.not_hypSecSqFoldedDensityReal_theta_eq_tsum` (`Papers/arxiv-2206.10236/HyperbolicSecant.lean`).
- **Formalized statement**: Replacing the left-hand side by the density $\tilde{f}_\delta(x) = f_\delta(\sqrt{x}) / (2\sqrt{x})$ of $(X + \delta)^2$ recovers the intended identity, proved in `Papers.arxiv_2206_10236.hasSum_hypSecWeight_mul_sqCompDensity` and `Papers.arxiv_2206_10236.map_sq_add_hyperbolicSecantMeasure_eq_bind`.

### 2. Section 2.3, Remark 6 (lines 341–347): Lower summation index in the compound-Poisson representation of $N$

- **Compiled statement**: The compound-Poisson display in Remark 6 writes
  $$N =_{\mathcal{D}} K + \sum_{j=0}^M (L_{j,1} + L_{j,2}),$$
  while lines 343 and 346 index the independent copies $L_{j,1}, L_{j,2}$ over $j \in \mathbb{N} = \{1, 2, \dots\}$.
- **Note**: Summing from $j = 0$ to $M$ inclusive adds $M + 1$ independent copies of $L_{j,1} + L_{j,2}$ rather than the $M$ copies required by the generating function $\frac{v(\theta t)}{v(\theta)} \exp\bigl(\frac{1}{2} u^2(\theta)[\frac{u^2(\theta t)}{u^2(\theta)} - 1]\bigr)$ in lines 336–337.
- **Counterexample**: For the classical Example 7(a) pair $u(t) = t$, $v(t) = 1$ ($t_0 = \infty$) and any $\delta \neq 0$, we have $K = 0$ and $L_{j,1} = L_{j,2} = 1$ almost surely, so $P(N = 0) = e^{-\delta^2/2} > 0$, whereas $K + \sum_{j=0}^M (L_{j,1} + L_{j,2}) \ge 2$ almost surely assigns probability $0$ to $\{0\}$. This is formalized in `Papers.arxiv_2206_10236.not_identDistrib_altNormalIndex_sum_from_zero` (`Papers/arxiv-2206.10236/AltNormal.lean`).
- **Formalized statement**: Summing $M$ independent pairs (i.e. $j = 1, \dots, M$, or `Finset.range (M ω)` in zero-based indexing, with empty sum $0$ when $M = 0$) gives the exact distributional identity, proved in `Papers.arxiv_2206_10236.identDistrib_altNormalIndex_add_compoundPoisson`.

### 3. Section 4.3 (lines 798–801): Laguerre parameter for $L^2((0, \infty), \chi_1^2)$ orthogonality

- **Compiled statement**: Lines 798–801 state that the generalized Laguerre polynomials with parameter $\alpha = 1/2$ can be transformed into an orthonormal basis of $L^2(\mathbb{R}, \mathfrak{B}_+, \chi_1^2)$.
- **Note**: Since $\chi_1^2 = \Gamma(1/2, 1/2)$ has density proportional to $x^{-1/2} e^{-x/2} = x^{1/2 - 1} e^{-x/2}$ on $(0, \infty)$, the generalized Laguerre weight $y^\alpha e^{-y}$ (with $y = x / 2$) matches $\chi_1^2$ at $\alpha = -1/2$ rather than $\alpha = 1/2$.
- **Counterexample**: At $\alpha = 1/2$, $L_0^{(1/2)}(x / 2) = 1$ and $L_1^{(1/2)}(x / 2) = 3/2 - x / 2$ satisfy
  $$\int_0^\infty L_0^{(1/2)}(x / 2) L_1^{(1/2)}(x / 2)\, d\chi_1^2(x) = \frac{3}{2} - \frac{1}{2} \cdot 1 = 1 \neq 0,$$
  so the $\alpha = 1/2$ family is not orthogonal in $L^2(\chi_1^2)$. This is formalized in `Papers.arxiv_2206_10236.integral_genLaguerre_half_zero_mul_one_chiSquared_ne_zero` (`Papers/arxiv-2206.10236/GeometricOutlook.lean`).
- **Formalized statement**: Using the generalized Laguerre orthonormal basis at parameter $\alpha = -1/2$ (`Polynomial.laguerreHilbertBasis ℝ` at shape $r = 1/2$, rate $1/2$) yields the intended $L^2(\chi_1^2)$ completeness of $\{d\chi^2_{2k+1} / d\chi^2_1 : k \in \mathbb{N}_0\}$, proved in `Papers.arxiv_2206_10236.topologicalClosure_span_oddChiSquaredRatio_eq_top`.

### Minor typographical notes (without mathematical impact on the main theorems)

- **Section 3.1 (line 543)**: Prints $|X + \delta| =_{\mathcal{D}} \max(1, \dots, E_N)$ where the context (lines 539 and 548) shows the intended expression is $\max(E_1, \dots, E_N)$, formalized in `Papers.arxiv_2206_10236.identDistrib_abs_add_max_exp`.
- **Section 2.3, Example 7(c) (line 404)**: Notes $L(0, 0) = 0$ for unsigned Lah numbers, whereas the standard combinatorial convention (used by `Nat.lahNumber`) sets $L(0, 0) = 1$; all identities in Example 7(c) evaluate $L(n, 2k)$ only for $n \ge 2$ and $1 \le k \le \lfloor n / 2 \rfloor$, where both conventions coincide.

## Source & Attribution

- **Title**: *Mixture representations of noncentral distributions*
- **Author(s)**: Ludwig Baringhaus and Rudolf Grübel
- **Copyright**: Copyright © 2022 Ludwig Baringhaus and Rudolf Grübel (retained under the Creative Commons license below).
- **Source**: [https://arxiv.org/abs/2206.10236](https://arxiv.org/abs/2206.10236) (`arXiv:2206.10236v1`); published in *Commun. Stat., Theory Methods* 50, No. 24, 5997–6013 (2021).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind; see Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules, this `README.md` constitute an AI-generated formalization adapted from the source preprint by translating its mathematical definitions, statements, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all main theorems, remarks, examples, and proofs of `arXiv:2206.10236v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero open-conjecture assumptions:

- **Section 1 & Sections 2.1, 3.1 (Logistic distribution)**: Theorem 1, Remark 2(a)–(b), the CDF geometric-series expansion, the Rényi–Sukhatme exponential-maximum representation, and the Weibull squaring representation for $|X + \delta|$ and $(X + \delta)^2$.
- **Section 1 & Sections 2.2, 3.2 (Hyperbolic secant distribution)**: Theorem 3, Remark 4(a)–(b), the negative-binomial mixing weights, the `halfArsech` pushforward of $\mathrm{Beta}(1/2, k + 1/2)$, the Gaussian and exponential stochastic representations of $|X + \delta|$ and $(X + \delta)^2$, and the squared density expansion.
- **Section 1 & Sections 2.3, 3.3 (Alternative normal representations)**: The classical Poisson–exponential representation of $\chi^2_1(\delta^2)$, Theorem 5 for general admissible power-series pairs $(p, q, t_0)$, the generalized Appell and even-part polynomial generating functions, and Remark 6 on the PGF and compound-Poisson decomposition of the random index $N$.
- **Section 2.3 & Section 3 (Example 7(a)–(d) and Laguerre generating function)**: All four concrete specializations of Theorem 5—classical Poisson (a), generalized Laguerre / negative-binomial–geometric (b) together with the Laguerre generating function, $\alpha = -1$ / unsigned Lah numbers (c), and logarithmic-series / harmonic-number generating function (d).
- **Sections 2.3 & 3.4 (Poisson mixture representations)**: Forward construction from Poisson mixture representations to noncentral $\chi^2_1(\delta^2)$ mixtures and Theorem 8 proving the converse via analytic coefficient comparison.
- **Section 4 (Statistics, stochastic processes, and geometric outlook)**: Multi-degree noncentral chi-squared Poisson mixtures and the orthogonally invariant multivariate normal test power function (Section 4.1), the two-state generalized second Ray–Knight distributional equality (Section 4.2), and the $L^1$ closed-convex-hull inclusions and equality, $L^2(\chi^2_1)$ completeness of odd chi-squared Radon–Nikodym ratios via Laguerre Hilbert bases, and non-membership of uniform densities on $[0, \theta]$ in the closed convex hull of odd central chi-squared densities (Section 4.3).

Two unproved background literature results cited in passing without proof in the source are not formalized: the Brownian-supremum ratio identity $\frac{2}{\pi} X =_{\mathcal{D}} Z / \sup_{0 \le t \le 1} |W(t)|$ in Remark 4(c) (citing Lévy 1951 and Rogers–Williams 1994), and the general finite-state continuous-time Markov-chain Ray–Knight isomorphism theorem stated as background in Section 4.2 (lines 726–751; its concrete two-state specialization in lines 753–763 is formalized).

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Entry-point module | `Papers/arxiv-2206.10236.lean` | Re-exports all six paper modules |
| Sections 2.1, 3.1 | `Papers/arxiv-2206.10236/Logistic.lean` | `identDistrib_abs_add_logistic_sum`, `identDistrib_sq_add_logistic_max_sq`, `identDistrib_sq_add_logistic_max_weibull`, `logisticMixIndexMeasure_eq_mixture_geometric` |
| Sections 1, 2.2, 3.2 | `Papers/arxiv-2206.10236/HyperbolicSecant.lean` | `hasSum_hypSecWeight_mul_compDensity`, `map_abs_add_hyperbolicSecantMeasure_eq_bind`, `identDistrib_abs_add_hypSec_halfArsech_gaussian`, `identDistrib_sq_add_hypSec_sq_halfArsech`, `hasSum_hypSecWeight_mul_sqCompDensity` |
| Sections 1, 2.3, 3.3 | `Papers/arxiv-2206.10236/AltNormal.lean` | `IsAltNormalPair`, `hasSum_altNormalWeight_mul_density`, `noncentralChiSquaredMeasure_one_eq_bind_altNormal`, `identDistrib_sq_add_altNormal`, `identDistrib_sq_add_classical`, `pgf_altNormalIndexMeasure`, `identDistrib_altNormalIndex_add_compoundPoisson` |
| Section 2.3 (Ex. 7), Section 3 | `Papers/arxiv-2206.10236/Examples.lean` | `altNormalWeight_exA_even`, `sum_seqConvPower_exB_eq_choose`, `hasSum_genLaguerre_neg_mul_pow`, `hasSum_exp_mul_div_one_sub`, `altNormalCoeff_exC_eq_sum_lahNumber`, `tiltedMeasure_exD_p_eq_logarithmicSeries`, `hasSum_half_sq_log_one_sub`, `hasSum_pgf_conv_logarithmicSeries` |
| Sections 2.3, 3.4 | `Papers/arxiv-2206.10236/PoissonMixture.lean` | `IsPoissonMixtureRep`, `hasLaw_comp_poisson_of_poissonMixture`, `identDistrib_sq_add_of_poissonMixture`, `isPoissonMixtureRep_altNormal` |
| Section 4 | `Papers/arxiv-2206.10236/GeometricOutlook.lean` | `noncentralChiSquaredMeasure_eq_poisson_mixture`, `rejectionProb_norm_sq_multivariateGaussian_one`, `identDistrib_twoState_rayKnight`, `noncentralChiSquaredDensityL1_mem_closure_convexHull_odd`, `closure_convexHull_noncentralChiSquaredDensityL1_eq`, `topologicalClosure_span_oddChiSquaredRatio_eq_top`, `uniformDensityL1_not_mem_closure_convexHull_odd` |

Reusable general-purpose foundations extracted alongside this formalization live in `PaperLib/Probability/Distributions/HyperbolicSecant/Basic.lean` (standard hyperbolic secant law and `halfArsech` pushforward of half-integer Beta distributions) and `PaperLib/Probability/Distributions/OrderStatistic/RenyiSukhatme.lean` (Rényi–Sukhatme exponential maximum identity and Weibull squaring of standard exponentials).
