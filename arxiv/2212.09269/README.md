# Generalization of Completely Monotone Conjecture for Tsallis Entropy (`arXiv:2212.09269v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, partial differential equation preliminaries,
systematic integration-by-parts algorithm, polynomial positivity criteria, sum-of-squares
decompositions, and higher-order time-derivative theorems from Li-Chang Hung, *Generalization of
Completely Monotone Conjecture for Tsallis entropy* (`arXiv:2212.09269v1`).

## Formalization Notes

All notes below refer to the compiled LaTeX source (`main.tex`) of
Li-Chang Hung, *Generalization of Completely Monotone Conjecture for Tsallis entropy*
(`arXiv:2212.09269v1`). Every discrepancy below is accompanied by a compiling machine-checked
counterexample on genuine carriers under the paper's standing assumptions.

### 1. Tail Integrability of $u(x, t)^\alpha$ ($\alpha \in (0, 1)$) and $u(x, t)\ln u(x, t)$ ($\alpha = 1$) (`main.tex:369, 394–437, 493–564, 1103–1157, 1333–1387, 1638–1708`)

- **Source statement**: Line 369 sets the standing assumption that $g \in C(\mathbb{R}) \cap L^\infty(\mathbb{R})$
  is a probability density function, and Theorem 1.3 (`\thlabel{thm: CMC conjecture for n=1 to 4}`,
  Table 1), Theorem 2.2 (`\thlabel{thm: First Time Derivative}`), Theorem 4.3
  (`\thlabel{def: Second Time Derivative}`), Theorem 5.3
  (`\thlabel{def: Third Time Derivative}`), and their $\alpha \to 1$ Shannon entropy counterparts
  (`main.tex:437, 512–564, 1113–1157, 1343–1387, 1638–1708`) state finite time derivatives of
  $H_\alpha[u(t)] = \frac{1}{\alpha - 1}\left(1 - \int_{\mathbb{R}} u(x, t)^\alpha\,dx\right)$ on
  subintervals of $\alpha \in (0, 1)$ and $\mathcal{S}[u(t)] = -\int_{\mathbb{R}} u(x, t) \ln u(x, t)\,dx$
  at $\alpha = 1$ without imposing spatial tail decay on $g$.
- **Note**: While boundedness $0 \le u(x, t) \le \|g\|_\infty$ together with $\int_{\mathbb{R}} u(x, t)\,dx = 1$
  automatically ensures $u(\cdot, t)^\alpha \in L^1(\mathbb{R})$ for every $\alpha > 1$, heavy-tailed
  bounded continuous probability densities can fail integrability when $0 < \alpha \le 1$:
  1. **Subcritical regime $\alpha \in (0, 1)$**: For the standard Cauchy probability density
     $g(y) = \frac{1}{\pi(1 + y^2)} \in C(\mathbb{R}) \cap L^\infty(\mathbb{R})$ ($0 < g(y) \le \pi^{-1}$,
     $\int_{\mathbb{R}} g(y)\,dy = 1$) and $\alpha = \frac{1}{2} \in (\alpha_0, 1)$, the heat solution
     satisfies $u(x, t) \ge \frac{c(t)}{\pi(1 + x^2)}$ for large $|x|$, so
     $\int_{\mathbb{R}} u(x, t)^{1/2}\,dx = +\infty$ for every $t > 0$.
  2. **Shannon limit $\alpha = 1$**: Although the Cauchy density has finite Shannon entropy, the
     heavy-tailed density $g(y) = \frac{1}{2(e + |y|)(\ln(e + |y|))^2} \in C(\mathbb{R}) \cap L^\infty(\mathbb{R})$
     ($0 < g(y) \le (2e)^{-1}$, $\int_{\mathbb{R}} g(y)\,dy = 1$) satisfies $u(x, t) \ge c(t) g(x)$
     for large $x > 0$, whence $\int_{\mathbb{R}} |u(x, t) \ln u(x, t)|\,dx = +\infty$ for every
     $t > 0$ (so `InformationTheory.shannonDiffEntropy (heatSolution g t)` vanishes identically via
     Bochner totalization while Fisher information $\frac{1}{2}\int u (u_x / u)^2\,dx$ is strictly positive).
- **Machine-checked counterexamples & adjusted formulation**:
  `not_integrable_rpow_half_heatSolution_cauchy` (`TailIntegrability.lean`) and
  `cauchy_standing_assumptions_and_divergent_half_tsallis` (`MainTheorem.lean`) verify the Cauchy
  counterexample at $\alpha = \frac{1}{2} \in (\alpha_0, 1)$, and
  `not_integrable_mul_log_heatSolution_inv_log_sq` (`TailIntegrability.lean`) verifies the
  `invLogSqDensity` counterexample at $\alpha = 1$. Introducing `HasAlphaHeatDecay α g` — which
  holds unconditionally for all $\alpha > 1$ (`hasAlphaHeatDecay_of_one_lt`), requires all
  polylogarithmic moments $\int_{\mathbb{R}} (\ln(e + |y|))^k g(y)\,dy < \infty$ ($k \in \mathbb{N}$)
  at $\alpha = 1$ (implied by any finite positive power moment via
  `hasAlphaHeatDecay_one_of_rpow_moment`), and requires a finite $q$-th moment with
  $q > (1 - \alpha)/\alpha$ for $0 < \alpha < 1$ — restores uniform $L^1$ domination on compact
  positive-time intervals and proves Theorems 1.3, 2.2, 4.3, 5.3, and all $\alpha = 1$ Shannon
  derivative theorems sharply; Theorems 6.2 and 7.1 ($\alpha > 1$) require no additional
  hypothesis (`iteratedDeriv_four_tsallisDiffEntropy_nonpos`,
  `iteratedDeriv_five_tsallisDiffEntropy_nonneg`).

### 2. Reverse Implications in the Sextic Positivity Lemma (`\thlabel{lem: discriminant for the 6th degree poly corresp. 3rd time derivative}`, `main.tex:1273–1289`)

- **Source statement**: Lemma 5.2 asserts that for $\xi = (\xi_1, \dots, \xi_6) \in \mathbb{R}^6$,
  $$S_\alpha(\xi) = k_1 \xi_1^6 + k_2 \xi_1^4 \xi_2 + k_3 \xi_1^3 \xi_3 + k_4 \xi_1^2 \xi_2^2 + k_5 \xi_1 \xi_2 \xi_3 + k_6 \xi_3^2 + k_7 \xi_2^3 + k_8 \xi_1^2 \xi_4 + k_9 \xi_2 \xi_4 + k_{10} \xi_1 \xi_5 + k_{11} \xi_6 \ge 0$$
  for all $\xi \in \mathbb{R}^6$ if and only if $k_7 = k_8 = k_9 = k_{10} = k_{11} = 0$ and either
  `(2a)` $4 k_4 k_6 - k_5^2 > 0$ and $4 k_1 k_4 k_6 - k_1 k_5^2 - k_2^2 k_6 - k_3^2 k_4 + k_2 k_3 k_5 \ge 0$,
  or `(2b)` $4 k_4 k_6 - k_5^2 = 2 k_2 k_6 - k_3 k_5 = 0$ and $4 k_1 k_6 - k_3^2 \ge 0$.
- **Note**: In the reverse direction ($\Longleftarrow$), omitting $k_6 > 0$ in `(2a)` and
  `(2b)` (as well as omitting the degenerate $k_6 = 0$ branch) allows negative definite and
  indefinite forms:
  1. `(k₁, k₂, k₃, k₄, k₅, k₆) = (0, 0, 0, -1, 0, -1)` satisfies `(1)` and `(2a)`
     ($4 k_4 k_6 - k_5^2 = 4 > 0$ and determinant $0 \ge 0$), yet $S_\alpha(0, 0, 1, 0, 0, 0) = -1 < 0$.
  2. `(k₁, k₂, k₃, k₄, k₅, k₆) = (-1, 0, 0, 0, 0, -1)` satisfies `(1)` and `(2b)`
     ($4 k_1 k_6 - k_3^2 = 4 \ge 0$), yet $S_\alpha(0, 0, 1, 0, 0, 0) = -1 < 0$.
  3. Even with $k_1, k_4, k_6 \ge 0$, `(k₁, k₂, k₃, k₄, k₅, k₆) = (1, 3, 0, 1, 0, 0)` satisfies
     `(1)` and `(2b)` ($4 k_4 k_6 - k_5^2 = 2 k_2 k_6 - k_3 k_5 = 4 k_1 k_6 - k_3^2 = 0$), yet
     $S_\alpha(1, -1, 0, 0, 0, 0) = -1 < 0$.
  (In Section 5's downstream application at lines 1321–1323, $k_6 = 4 > 0$ is fixed, so Theorem 5.3
  itself is unaffected.)
- **Machine-checked counterexamples & adjusted formulation**:
  `sexticForm_published_2a_counterexample`, `sexticForm_published_2b_neg_counterexample`, and
  `sexticForm_published_2b_zero_k6_counterexample` in `ThirdOrder.lean` verify all three
  counterexamples, and `sexticForm_nonneg_iff` proves the exact necessary and sufficient condition
  including $k_6 > 0$ in `(2a)`–`(2b)` and the degenerate $k_6 = 0$ quartic branch.

### 3. Subscript Misprint in the Section 6(a) Fourth-Order Shannon Representation (`main.tex:1656–1657`)

- **Source statement**: In Section 6 item `(a)` (`main.tex:1643–1666`), substituting $\alpha \to 1$
  and $(c_4, c_8, c_{10}, c_{12}, c_{13}, c_{14}, c_{15}) = \left(\frac{9}{5}, \frac{146}{75}, \frac{28}{5}, -\frac{302}{75}, -2, \frac{272}{125}, -\frac{1516}{4375}\right)$
  into eq. (6.7) displays the second squared summand on lines 1656–1657 as
  $$\left(\frac{9}{100}\xi_1^4 - \frac{1}{3}\xi_1^2 \xi_2 + \frac{2}{5}\xi_1 \xi_2\right)^2.$$
- **Note**: Every monomial in the fourth-order representation has differential weight $4$,
  and expanding eq. (6.7) at the stated parameters gives $+\frac{2}{5}\xi_1 \xi_3$ rather than the
  weight-$3$ term $+\frac{2}{5}\xi_1 \xi_2$. Evaluating along the Gaussian heat flow starting from
  $g = \mathcal{N}(0, 1/2)$ at $t = 1/2$ (so $u(\cdot, 1/2) = \mathcal{N}(0, 1)$) yields
  $\frac{d^4}{dt^4}\mathcal{S}[u(t)]\big|_{t=1/2} = -3$, whereas the literal display with
  $+\frac{2}{5}\xi_1 \xi_2$ evaluates to $-\frac{137}{25}$, differing by $-\frac{62}{25} \neq 0$.
- **Machine-checked counterexample & adjusted formulation**:
  `shannon_fourth_deriv_published_6a_discrepancy` (`FourthOrder.lean`) proves the exact $-\frac{62}{25}$
  discrepancy on $g = \mathrm{isotropicGaussianPDF}(1/2)$ at $t = 1/2$ under all standing
  assumptions, and `iteratedDeriv_four_shannonDiffEntropy_eq_sos_a` proves the amended identity with
  $+\frac{2}{5}\xi_1 \xi_3$.

## Source & Attribution

- **Title**: *Generalization of Completely Monotone Conjecture for Tsallis entropy*
- **Author(s)**: Li-Chang Hung
- **Copyright**: Copyright © 2022 Li-Chang Hung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.09269 (`arXiv:2212.09269v1`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled mathematical definition, proposition, lemma, theorem, example, and Shannon limit
representation in `arXiv:2212.09269v1` (Sections 1–7) is formalized and machine-checked under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or
external megatheorems:

- **Section 1 — Tsallis entropy, Cauchy heat flow, and uniqueness (`Basic.lean`, `MainTheorem.lean`)**:
  - Continuous Tsallis differential entropy `tsallisDiffEntropy`, generalized unnormalized Tsallis
    entropy `generalizedTsallisDiffEntropy`, and the parametric Shannon limit as $\alpha \to 1$
    under `w ^ (1 ± δ) ∈ L¹` (`hasDerivAt_integral_rpow_one`, `tendsto_tsallisDiffEntropy_one`;
    `\thlabel{def: Tsallis Entropy}`) together with its heat-flow specialization
    `tendsto_tsallisDiffEntropy_heatSolution_one` in `TailIntegrability.lean`.
  - Cauchy heat solution `heatSolution` solving $u_t = \frac{1}{2} u_{xx}$ via
    `TauCeti.heatCauchyPotential` and `InformationTheory.densityConv`, mass conservation, strict
    positivity, smoothness, and DiBenedetto's uniqueness theorem for bounded classical solutions
    (`dibenedetto_heatSolution_unique`;
    `\thlabel{thm: dibenedetto's convolution formula for the Cauchy problem heat eqn}`).
  - Master alternating-sign theorem $(-1)^{n+1} \frac{d^n}{dt^n} H_\alpha[u(t)] \ge 0$ for
    $n \in \{1, 2, 3, 4, 5\}$ across the Table 1 $\alpha$-intervals
    (`completelyMonotone_tsallisDiffEntropy_one_to_five`,
    `completelyMonotone_tsallisDiffEntropy_one_to_five_of_one_lt`, and Shannon recovery
    `completelyMonotone_shannonDiffEntropy_one_to_four`;
    `\thlabel{thm: CMC conjecture for n=1 to 4}`).
- **Section 2 — Derivative decay, tail integrability, and first-order derivative
  (`HeatKernelDeriv.lean`, `HeatDecay.lean`, `TailIntegrability.lean`, `FirstDerivative.lean`)**:
  - Cheng–Geng logarithmic derivative decay on compact positive-time intervals and asymptotic
    vanishing $\lim_{|x|\to\infty} u_x / u^k = 0$ (`tendsto_deriv_div_rpow_heatSolution_cocompact`;
    `\thlabel{thm: ux/u^k=0 as |x|tends to infty}`).
  - Sharp tail-integrability condition `HasAlphaHeatDecay α g` (automatic for all $\alpha > 1$,
    polylogarithmic moments $\int (\ln(e + |y|))^k g(y)\,dy < \infty$ at $\alpha = 1$, and a
    finite $q$-th moment with $q > (1 - \alpha)/\alpha$ when $0 < \alpha < 1$; accompanied by
    the Cauchy counterexample at $\alpha = 1/2$ and `invLogSqDensity` counterexample at
    $\alpha = 1$ in `## Formalization Notes`) and first-order derivative
    $\frac{d}{dt} H_\alpha[u(t)] = \frac{\alpha}{2} \int u^{\alpha-2} u_x^2\,dx \ge 0$
    (`hasDerivAt_tsallisDiffEntropy_heatSolution`, `hasDerivAt_shannonDiffEntropy_heatSolution`;
    `\thlabel{thm: First Time Derivative}`).
- **Section 3 — Algorithmic construction of entropies (`Algorithm.lean`, `PolyOpSimp.lean`, `BareissSOS.lean`)**:
  - One-dimensional Faà di Bruno formula (`faaDiBruno_1d`;
    `\thlabel{thm: Faa di Bruno's formula use to find general formula for S0}`), general
    integration-by-parts vanishing (`integral_rpow_mul_ibpOp_ibpMonomial_eq_zero`;
    `\thlabel{lem: general formula for ibp in algorithm}`), general $n$-th time-derivative reduction
    (`iteratedDeriv_tsallisDiffEntropy_eq_of_eq_ibp`,
    `iteratedDeriv_shannonDiffEntropy_eq_of_eq_ibp`), and the Xia–Yang positive semidefiniteness
    equivalences (`posSemidef_tfae_xiaYang`;
    `\thlabel{thm: positive semi-definite <=>eigenvalues>=0}`).
  - Computable integer Bernstein positivity and symmetric Bareiss Schur-complement certificate
    engine (`BareissChain`, `posSemidef_border_of_schurBorderMatchZ`).
- **Section 4 — Second-order time derivative (`SecondOrder.lean`)**:
  - Three integration-by-parts identities (`\thlabel{lem: IBP formula for 2nd time derivative}`),
    quartic positivity characterization (`quarticForm_nonneg_iff`;
    `\thlabel{lem: discriminant for quadratic}`), $\frac{d^2}{dt^2} H_\alpha[u(t)] \le 0$ for
    $\alpha \in (0, 1) \cup (1, 3]$ (`iteratedDeriv_two_tsallisDiffEntropy_nonpos`;
    `\thlabel{def: Second Time Derivative}`), and Shannon representations `(a)`, `(b)`, `(c)`.
- **Section 5 — Third-order time derivative (`ThirdOrder.lean`)**:
  - Seven integration-by-parts identities (`\thlabel{lem: IBP formula for 4th time derivative}`),
    repaired sextic positivity characterization `sexticForm_nonneg_iff` (with counterexamples to the
    published reverse implications; `\thlabel{lem: discriminant for the 6th degree poly corresp. 3rd time derivative}`),
    unique real root $\alpha_0 \approx 0.389214$ of $9\alpha^3 - 12\alpha^2 + 29\alpha - 10 = 0$
    (`thirdOrderThreshold`), $\frac{d^3}{dt^3} H_\alpha[u(t)] \ge 0$ for
    $\alpha \in (\alpha_0, 1) \cup (1, 2]$ (`iteratedDeriv_three_tsallisDiffEntropy_nonneg`;
    `\thlabel{def: Third Time Derivative}`), and Shannon representations `(a)` and `(b)`.
- **Section 6 — Fourth-order time derivative (`FourthOrder.lean`)**:
  - Fifteen integration-by-parts identities (`\thlabel{lem: IBP formula for 4th time derivative 2}`),
    exact $5 \times 5$ Bareiss + Bernstein certificate on $\alpha \in [1, 2]$,
    $\frac{d^4}{dt^4} H_\alpha[u(t)] \le 0$ for $\alpha \in (1, 2)$
    (`iteratedDeriv_four_tsallisDiffEntropy_nonpos`; `\thlabel{def: 4th Time Derivative}`), and
    Shannon representations `(a)` (with the repaired $+\frac{2}{5}\xi_1\xi_3$ term and Gaussian
    discrepancy witness) and `(b)`.
- **Section 7 — Fifth-order time derivative and explicit SOS (`FifthOrder.lean`)**:
  - Combinatorial partition counts $\ell = 42$ and $r = 30$, exact $7 \times 7$ Bareiss + Bernstein
    certificate on $\alpha \in [17/11, 2]$ ($17/11 \approx 1.54545 \in (1.54, 1.55)$),
    $\frac{d^5}{dt^5} H_\alpha[u(t)] \ge 0$ (`iteratedDeriv_five_tsallisDiffEntropy_nonneg`,
    `exists_threshold_iteratedDeriv_five_tsallisDiffEntropy_nonneg`;
    `\thlabel{def: 5th Time Derivative}`), and the seven-term radical sum-of-squares identity at
    $\alpha = 9/5$ (`iteratedDeriv_five_tsallisDiffEntropy_nine_fifths_eq_sos`;
    `\thlabel{thm: SOS for the fifth order derivative of the Tsallis entropy along the heat flow}`).

## Module Structure

- `Papers/arxiv_2212_09269.lean`: root umbrella module re-exporting all formalization modules inside
  `namespace Papers.arxiv_2212_09269`.
- `Papers/arxiv_2212_09269/Basic.lean`: Tsallis entropy, parametric Shannon limit, Cauchy heat solution, and DiBenedetto uniqueness.
- `Papers/arxiv_2212_09269/HeatKernelDeriv.lean`: parametric derivatives of the heat solution.
- `Papers/arxiv_2212_09269/HeatDecay.lean`: logarithmic derivative decay and boundary vanishing.
- `Papers/arxiv_2212_09269/TailIntegrability.lean`: `HasAlphaHeatDecay`, uniform `L¹` bounds, heat-flow Shannon limit, and $\alpha = 1/2, 1$ counterexamples.
- `Papers/arxiv_2212_09269/FirstDerivative.lean`: Section 2 first-order time derivative.
- `Papers/arxiv_2212_09269/Algorithm.lean`: Section 3 Faà di Bruno, general IBP, derivative reduction, and Xia–Yang criterion.
- `Papers/arxiv_2212_09269/PolyOpSimp.lean`: symbolic derivation rules and closed-form `dtHatOp` iterates.
- `Papers/arxiv_2212_09269/BareissSOS.lean`: computable Bernstein and Bareiss Schur-complement certificate engine.
- `Papers/arxiv_2212_09269/SecondOrder.lean`: Section 4 second-order time derivative and Shannon limits.
- `Papers/arxiv_2212_09269/ThirdOrder.lean`: Section 5 third-order time derivative, sextic criterion, and Shannon limits.
- `Papers/arxiv_2212_09269/FourthOrder.lean`: Section 6 fourth-order time derivative and Shannon limits.
- `Papers/arxiv_2212_09269/FifthOrder.lean`: Section 7 fifth-order time derivative and $\alpha = 9/5$ SOS example.
- `Papers/arxiv_2212_09269/MainTheorem.lean`: master alternating-sign theorem up to order five and Gaussian non-vacuity.
- `## Formalization Notes`: statement discrepancies and formalization notes with machine-checked counterexamples.
