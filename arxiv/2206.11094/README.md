# Discrete Mixture Representations of Parametric Distribution Families: Geometry and Statistics (`arXiv:2206.11094v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, propositions, theorems,
remarks, examples, and proofs of `arXiv:2206.11094v1`.

## Formalization Notes

The notes below record minor typographical and statement discrepancies encountered while formalizing
`BaringhausGruebelEJSfinal.tex` (Ludwig Baringhaus and Rudolf
Grübel, *Discrete mixture representations of parametric distribution families: geometry and
statistics*, `arXiv:2206.11094v1`; *Electron. J. Stat.* 15, No. 1, 37–70, 2021). Each item below is
paired with a compiling Lean counterexample on canonical carriers together with the corresponding
amended statement.

---

### 1. Unnormalized weights in Remark 2 (Eq. (7), line 411)

- **Compiled source (`BaringhausGruebelEJSfinal.tex`, lines 406–413)**: For $\theta \in (0, 1)$
  with binary expansion $\theta = \sum_{k=1}^{K(\theta)} 2^{-j_k(\theta)}$, Eq. (7) writes
  $$\mathrm{unif}(0, \theta) = \sum_{k=1}^{K} 2^{j_k}\,\mathrm{unif}(a_{k-1}, a_k).$$
- **Note**: The coefficients $2^{j_k}$ have positive exponent rather than $-j_k$ and omit division by $\theta$. At $\theta = 3/4 = 2^{-1} + 2^{-2}$ ($j_1 = 1, j_2 = 2$), the printed weights evaluate to $2^1 = 2$ and $2^2 = 4$ (summing to $6 \ne 1$). Section 5.3 (line 1064) later states the intended normalized weights $w_\theta(a_m(\theta)) = 2^{-j_m(\theta)} / \theta$.
- **Lean declarations**:
  - Counterexample: `Papers.arxiv_2206_11094.not_uniformMeasure_zero_three_fourths_unnormalized` (`Papers/arxiv-2206.11094/DyadicUniform.lean`).
  - Amended statement: `Papers.arxiv_2206_11094.uniformMeasure_zero_eq_sum_binary` and `Papers.arxiv_2206_11094.uniformMeasure_zero_three_fourths` (`Papers/arxiv-2206.11094/RaoBlackwellUniform.lean`).

---

### 2. Scale condition for affine dyadic invariance in the Appendix proof of Theorem 1 (lines 1397–1405)

- **Compiled source (`BaringhausGruebelEJSfinal.tex`, lines 1397–1405)**: The final paragraph of the Appendix proof of Theorem 1 states that affine maps $T(x) = 2^k x + r$ with $k \in \mathbb{Z}$ and $r \in \mathbb{Q}_{\mathrm{bin}}$ leave the dyadic endpoint-pair set $E = \{(j 2^m, (j+1) 2^m) : j, m \in \mathbb{Z}\}$ invariant and satisfy $(T(p), T(q)) \in C(T(a), T(b)) \iff (p, q) \in C(a, b)$ for all $(a, b) \in \Theta$ and $(p, q) \in E$.
- **Note**: When the dyadic scale $s$ of $r = j_0 2^s \in \mathbb{Q}_{\mathrm{bin}}$ is finer than the scaled interval length $2^{m+k}$ ($s < m + k$), $T$ shifts endpoints by a half-integer multiple of the interval length and moves $(p, q)$ out of $E$: for $T(x) = x + 1/2$ and $(p, q) = (0, 1) \in E$, $(T(0), T(1)) = (1/2, 3/2) \notin E$. Even when $s = m + k$ so $E$ is preserved (e.g. $T(x) = x + 1$), shifting changes the parity of the integer index in $C(a, b)$: for $(a, b) = (0, 2)$, $(0, 1) \notin C(0, 2)$ whereas $(1, 2) \in C(1, 3)$.
- **Lean declarations**:
  - Counterexamples: `Papers.arxiv_2206_11094.not_dyadicInterval_add_half_mem_range` and `Papers.arxiv_2206_11094.not_dyadicCover_add_one_iff` (`Papers/arxiv-2206.11094/DyadicUniform.lean`).
  - Repaired invariance (under $m + k < s$) and unconditional Theorem 1: `Papers.arxiv_2206_11094.dyadicCover_affine_of_lt`, `Papers.arxiv_2206_11094.dyadicWeight_dyadicCoverAffineEquiv`, `Papers.arxiv_2206_11094.map_uniformMeasure_affine_dyadic`, and `Papers.arxiv_2206_11094.uniformMeasure_eq_sum_dyadic` (`Papers/arxiv-2206.11094/DyadicUniform.lean`).

---

### 3. Subinterval index shift in the Appendix proof of Theorem 11(a) (lines 1549–1561)

- **Compiled source (`BaringhausGruebelEJSfinal.tex`, lines 1549–1561)**: In the proof of Theorem 11(a), a dyadic interval $(k 2^m, (k+1) 2^m)$ is decomposed over $r = 1, 2, \dots$ as
  $$\bigl(k 2^m, (k+1) 2^m\bigr) = \bigsqcup_{r=1}^\infty \bigl((2^{r+1} k + 1) 2^{m - r - 1}, (2^{r+1} k + 2) 2^{m - r - 1}\bigr) \sqcup N.$$
- **Note**: Because the inner exponents use $r + 1$ while the sum starts at $r = 1$, at $(k, m) = (0, 0)$ the intervals are $(1/4, 1/2), (1/8, 1/4), (1/16, 1/8), \dots$, which partition $(0, 1/2)$ up to a countable set and assign zero mass to $(1/2, 1)$. Replacing $r + 1$ by $r$ for $r \ge 1$ (equivalently starting the printed expression at $r = 0$ with weights $2^{-(r+1)}$) partitions the full interval $(k 2^m, (k+1) 2^m)$, and Theorem 11(a) holds as stated.
- **Lean declarations**:
  - Counterexample: `Papers.arxiv_2206_11094.not_dyadicUniformFamily_zero_eq_shifted_subinterval_sum` (`Papers/arxiv-2206.11094/GeometricUniform.lean`).
  - Repaired decomposition and Theorem 11(a): `Papers.arxiv_2206_11094.dyadicUniformFamily_eq_sum_subintervals` and `Papers.arxiv_2206_11094.not_isExtremeMeasure_dyadicUniformMixtureHull` (`Papers/arxiv-2206.11094/GeometricUniform.lean`).

---

### 4. Dyadic step-size exponent in Section 5.3 (line 1062)

- **Compiled source (`BaringhausGruebelEJSfinal.tex`, lines 1061–1062)**: For $t \in E = (0, 1) \cap \mathbb{Q}_{\mathrm{bin}}$, Section 5.3 defines $d(t) := 2^{-K(t)}$, where $K(t)$ is the number of nonzero binary digits in the terminating expansion $t = \sum_{k=1}^{K(t)} 2^{-j_k(t)}$.
- **Note**: The interval length associated with the final partial sum $a_m(\theta) = t$ is $2^{-j_{K(t)}(t)}$ (i.e. $2^{-L}$ when $t = q \cdot 2^{-L}$ with $q$ odd), which is the definition used in the Appendix proof of Proposition 13(b) (line 1787). For $t = 5/8 = 2^{-1} + 2^{-3}$, $K(5/8) = 2$ gives $2^{-K(5/8)} = 1/4 \ne 1/8 = 2^{-j_2(5/8)}$.
- **Lean declarations**:
  - Discrepancy witness: `Papers.arxiv_2206_11094.dyadicStep_five_eighths` (`Papers/arxiv-2206.11094/RaoBlackwellUniform.lean`).
  - Amended definition and Proposition 13: `Papers.arxiv_2206_11094.dyadicStep`, `Papers.arxiv_2206_11094.uniformMeasure_zero_eq_sum_dyadic`, `Papers.arxiv_2206_11094.mse_rbUnifEstimator_eq`, and `Papers.arxiv_2206_11094.tendsto_rbUnifVariance_nhdsLT_dyadic` (`Papers/arxiv-2206.11094/RaoBlackwellUniform.lean`).

---

### 5. Lower summation index in the EM update Eq. (29) (line 1249)

- **Compiled source (`BaringhausGruebelEJSfinal.tex`, lines 1248–1251)**: After defining the conditional probabilities $h_x(k) = p_k(l) g_k(x) / \sum_{j=0}^\infty p_j(l) g_j(x)$ on line 1239, Eq. (29) writes the EM update as
  $$p_k(l+1) = \frac{1}{n} \sum_{i=1}^n \frac{p_k(l)\,g_k(x_i)}{\sum_{j=1}^\infty p_j(l)\,g_j(x_i)} \quad \text{for all } k \in \mathbb{N}_0.$$
- **Note**: Starting the denominator sum at $j = 1$ omits the $j = 0$ component $p_0(l) g_0(x_i)$. For $n = 1$, $x_1 = 1$, and $p(l) = (1/2, 1/2, 0, 0, \dots)$, the $j \ge 1$ denominator is strictly positive ($\frac{1}{2} g_1(1) > 0$), yet since $g_0(1) = g_1(1)$ the printed formula yields $p_0(l+1) + p_1(l+1) = 2 \ne 1$. Using $j = 0$ in the denominator matches line 1239 and preserves the probability simplex.
- **Lean declarations**:
  - Counterexample: `Papers.arxiv_2206_11094.not_isProbSimplex_emStep_printed_lower_index_one` (`Papers/arxiv-2206.11094/NonparametricMLE.lean`).
  - Amended definition and EM monotonicity: `Papers.arxiv_2206_11094.oddChiSqEMStep`, `Papers.arxiv_2206_11094.isProbSimplex_oddChiSqEMStep`, and `Papers.arxiv_2206_11094.oddChiSqLogLikelihood_le_emStep` (`Papers/arxiv-2206.11094/NonparametricMLE.lean`).

---

### 6. Exponential-Poisson deconvolution scaling in Subsection 5.5 (lines 1288–1290)

- **Compiled source (`BaringhausGruebelEJSfinal.tex`, lines 1281–1290)**: For $X = (Y + Z)^2$ with $Y \sim N(0, 1)$ independent of $Z$, lines 1288–1290 set $Z = 2\sqrt{W}$ with $W \sim \mathrm{Exp}(1)$ and state that the corresponding mixed Poisson distribution on $\mathbb{N}_0$ is the geometric distribution with parameter $1/2$.
- **Note**: Conditionally on $Z = z$, $(Y + z)^2 \sim \chi^2_1(z^2)$ has Poisson mixing rate $z^2 / 2$ (cf. Eq. (12) on line 515). Setting $Z = 2\sqrt{W}$ gives rate $Z^2 / 2 = 2W \sim \mathrm{Exp}(1/2)$, whose mixed Poisson weights are $p_k = \frac{1}{3}(2/3)^k$ ($\mathrm{Geo}(1/3)$, with $p_0 = 1/3 \ne 1/2$). Setting $Z = \sqrt{2W}$ gives rate $Z^2 / 2 = W \sim \mathrm{Exp}(1)$ and yields the stated $\mathrm{Geo}(1/2)$ mixing weights $p_k = 2^{-(k+1)}$.
- **Lean declarations**:
  - Counterexample: `Papers.arxiv_2206_11094.mixedPoisson_two_mul_sqrt_expMeasure_ne_geometric` (`Papers/arxiv-2206.11094/NonparametricMLE.lean`).
  - Amended identity: `Papers.arxiv_2206_11094.mixedPoisson_sqrt_two_mul_expMeasure_eq_geometric` and `Papers.arxiv_2206_11094.hasLaw_add_sqrt_two_mul_expMeasure_sq` (`Papers/arxiv-2206.11094/NonparametricMLE.lean`).

## Source & Attribution

- **Title**: *Discrete mixture representations of parametric distribution families: geometry and statistics*
- **Author(s)**: Ludwig Baringhaus, Rudolf Grübel
- **Copyright**: Copyright © 2022 Ludwig Baringhaus, Rudolf Grübel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.11094 (`arXiv:2206.11094v1`); *Electronic Journal of Statistics* 15, No. 1, 37–70 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs have been translated and formalized in Lean 4; minor typographical discrepancies in the source text are documented with counterexamples and repaired statements in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiomatic footprint**: Every declaration in `Papers/arxiv-2206.11094/` is proved under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no
  unproved conjecture or preprint hypotheses.
- **Mathematical coverage**: Covers Sections 1–5 and the Appendix of `arXiv:2206.11094v1`,
  including all numbered theorems, propositions, remarks, examples, and mathematical results stated
  in the prose (discrete and kernel mixture representations, finite-partition filtration
  approximations, dyadic uniform decompositions, Khintchine/Shepp symmetric unimodal and noncentral
  mixtures, Banach-space continuity and $L_\infty$ irregularity counterexamples, Dynkin barycenter
  convexity and extreme-point theory for chi-squared and uniform mixture hulls, enlarged two-stage
  experiments and Neyman sufficiency obstructions, Bayesian priors and filtration trees, closed-form
  noncentral chi-squared Fisher information and Cramér–Rao bounds, uniform Rao–Blackwellization and
  dyadic variance jumps, semiparametric asymptotic efficiency of the odd chi-squared moment
  estimator, and EM monotonicity, truncation, deconvolution, existence, and strong consistency of
  the nonparametric maximum likelihood estimator).
- **Non-theorem plot boundary**: Numerical curve plotting and Monte Carlo simulation histograms in
  Figures 1–3 are empirical illustrations rather than theorems; all analytical formulas, bounds,
  scaling relations, EM iterations, and deconvolution distributions illustrated by those figures are
  formalized.

## Module Map

All declarations reside in `namespace Papers.arxiv_2206_11094` and are re-exported by
[`Papers/arxiv-2206.11094.lean`](Papers/arxiv_2206_11094/):

| Module | Source Coverage (`BaringhausGruebelEJSfinal.tex`) | Highlights |
|:--- |:--- |:--- |
| [`DiscreteMixtures.lean`](Papers/arxiv_2206_11094/DiscreteMixtures.lean) | Sec. 1 (Eqs. (1)–(3)), Sec. 2 filtration & Eqs. (8)–(9) | `HasDiscreteMixtureRepr`, Radon–Nikodym characterization, Dirac non-dominance on `ℝ`, explicit filtration cell-distribution mixtures |
| [`DyadicUniform.lean`](Papers/arxiv_2206_11094/DyadicUniform.lean) | Sec. 2 Theorem 1, Remark 2, Remark 3, Appendix | Dyadic interval cover `dyadicCover`, `uniformMeasure_eq_sum_dyadic`, `hasDiscreteMixtureRepr_uniformMeasure`, affine transport |
| [`NoncentralMixtures.lean`](Papers/arxiv_2206_11094/NoncentralMixtures.lean) | Sec. 2 Theorem 4, Example 5, Appendix Eqs. (31)–(32) | Khintchine/Shepp uniform mixture representation, discrete mixtures for noncentral Laplace and Cauchy families |
| [`Continuity.lean`](Papers/arxiv_2206_11094/Continuity.lean) | Sec. 3 (Eqs. (12)–(13)), Proposition 6, Remark 7(a), Examples 8–9 | Banach-space continuity/Lipschitz criteria, $C_b(\mathbb{R}_+)$ and $C_b([\varepsilon, \infty))$ $\chi^2$ embeddings, $L_\infty$ discontinuity of shifted uniform and noncentral Laplace families |
| [`GeometricChiSquared.lean`](Papers/arxiv_2206_11094/GeometricChiSquared.lean) | Sec. 4 (Eq. (14)), Theorem 10(a)–(c), Appendix | `IsBarycenterConvex`, `mixtureHull`, `discreteMixtureHull`, classical vs. barycentric extreme points, odd/all/parity $\chi^2$ hulls |
| [`BarycenterHull.lean`](Papers/arxiv_2206_11094/BarycenterHull.lean) | Sec. 4 (Eqs. (14)–(15)), Theorem 10(a) barycentric hull & extreme sets | Giry pushforward barycenters, barycentric hull minimality, Eq. (15) hull inclusions, measurable-section criteria, barycenter convexity of odd and noncentral $\chi^2$ hulls |
| [`GeometricUniform.lean`](Papers/arxiv_2206_11094/GeometricUniform.lean) | Sec. 4 Theorem 11(a)–(c), Appendix | Empty extreme set of the dyadic uniform hull, Darboux lower-step inclusion of locally Riemann-integrable densities, fat-Cantor a.c. counterexample |
| [`GeometricExtensions.lean`](Papers/arxiv_2206_11094/GeometricExtensions.lean) | Sec. 4 post-Theorem 10/11 results, Sec. 5 sufficiency converse, Subsec. 5.1 | Dynkin simplex uniqueness for $\mathrm{Mix}\{\chi^2_1(\theta)\}$, decreasing-density hull on $(0, \infty)$, rational uniform $L^1$ hull gap, dense shifted Cauchy span in $L^1(\mathbb{R})$, sufficiency converses, Bayesian priors & filtration trees |
| [`FisherInformation.lean`](Papers/arxiv_2206_11094/FisherInformation.lean) | Subsec. 5.2 Proposition 12, Subsec. 5.3 Cramér–Rao bounds (Eq. (23)), Appendix | Half-order Bessel identities, closed-form Fisher information of $\chi^2_1(2\theta)$, strict monotonicity and limits of $\theta i_{\mathfrak{F}}(\theta)$, 50% Poisson loss bound |
| [`EnlargedExperiments.lean`](Papers/arxiv_2206_11094/EnlargedExperiments.lean) | Sec. 5 (Eq. (16), Neyman obstruction), Subsec. 5.2 (Eqs. (17)–(18)), Subsec. 5.3 ($\chi^2$ MSE) | Enlarged mixture experiments, Blackwell sufficiency of the latent coordinate, countable-sufficiency impossibility for $\chi^2_1(2\theta)$, multivariate Fisher matrix data processing, $\chi^2$ Rao–Blackwell MSE reduction |
| [`RaoBlackwellUniform.lean`](Papers/arxiv_2206_11094/RaoBlackwellUniform.lean) | Sec. 2 Remark 2 (repaired), Sec. 3 Remark 7(b), Subsec. 5.3 Proposition 13(a)–(b), Appendix | One-sided binary uniform mixture, coin-space weight continuity, Rao–Blackwellized uniform MSE series, scaling, càdlàg regularity, and $-\frac{1}{7q} 2^{-2L+1}$ jump formula |
| [`OddChiSqMixture.lean`](Papers/arxiv_2206_11094/OddChiSqMixture.lean) | Subsec. 5.2 (Eq. (19)), Subsec. 5.4 (Eq. (26)) | Odd $\chi^2$ mixture model, mean functional $\kappa(P_p)$, unbiasedness, variance, and CLT for $T_n = (\bar X_n - 1)/2$ |
| [`AsymptoticEfficiency.lean`](Papers/arxiv_2206_11094/AsymptoticEfficiency.lean) | Subsec. 5.4 Theorem 14, Appendix | DQM differentiability of tilted submodels, tangent-space closure of the efficient influence function, semiparametric efficiency of $(T_n)$ |
| [`NonparametricMLE.lean`](Papers/arxiv_2206_11094/NonparametricMLE.lean) | Subsec. 5.5 (Eqs. (27)–(29)) | Observed/complete log-likelihoods, Gibbs M-step, EM monotonicity, support cutoff $K(x_1, \dots, x_n)$, normal-location deconvolution, NPMLE existence, and strong consistency |
