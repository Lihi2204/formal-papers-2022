# Solvable Random Matrix Ensemble with a Logarithmic Weakly Confining Potential (`arXiv:2211.07594v1`)

Lean 4 formalization of Wouter Buijsman, *"Solvable random matrix ensemble with a logarithmic weakly confining potential"* (`arXiv:2211.07594v1`, *Phys. Rev. E* 107, 034107 (2023)).

## Formalization Notes

The following four statement discrepancies appear in the compiled LaTeX source (`log-ensemble.tex`) of Wouter Buijsman, *"Solvable random matrix ensemble with a logarithmic weakly confining potential"* (`arXiv:2211.07594v1`, *Phys. Rev. E* 107, 034107 (2023)). Each discrepancy is documented below alongside a compiling counterexample and the repaired formalization in `Papers/arxiv-2211.07594/`.

### 1. Two-Point Correlation Determinant Matrix Entry (`log-ensemble.tex`, lines 119–125, Eq. `eq: rho2`)

- **Compiled statement**: In Section 3 (`sec: polynomials`), Eq. (`eq: rho2`) expresses the two-point eigenvalue correlation function as
  $$\rho_N^{(2)}(x_1, x_2) = C_N \det \begin{pmatrix} K_N(x_1, x_1) & K_N(x_1, x_2) \\ K_N(x_2, x_2) & K_N(x_2, x_2) \end{pmatrix}$$
  with $C_N = 1 / [N(N - 1)]$, printing $K_N(x_2, x_2)$ in the $(2, 1)$ matrix entry instead of $K_N(x_2, x_1)$.
- **Note**: With $K_N(x_2, x_2)$ in the $(2, 1)$ entry, the determinant simplifies to $K_N(x_2, x_2)(K_N(x_1, x_1) - K_N(x_1, x_2))$, which is asymmetric in $(x_1, x_2)$, can take negative values (unlike the determinantal correlation function $\det [K_N(x_i, x_j)]_{i,j=1}^2 = K_N(x_1, x_1) K_N(x_2, x_2) - K_N(x_1, x_2) K_N(x_2, x_1) \ge 0$), and does not match the Wigner–Dyson scaling limit $1 - (\sin(\pi x) / (\pi x))^2$ in Eq. (`eq: RMT-rho2`).
- **Counterexample and formalization**: In `Papers/arxiv-2211.07594/GegenbauerCorrelation.lean`, `printedTwoPointY_witness` proves on $N = 2$, $y_1 = 12/13$, $y_2 = 4/5$ that `printedTwoPointY 2 y₁ y₂ ≠ printedTwoPointY 2 y₂ y₁` and `printedTwoPointY 2 y₁ y₂ < 0`. The amended definition `gegenbauerTwoPointY` uses $K_N(y_2, y_1)$ in the $(2, 1)$ entry and satisfies symmetry (`gegenbauerTwoPointY_symm`), diagonal vanishing (`gegenbauerTwoPointY_self`), nonnegativity (`gegenbauerTwoPointY_nonneg`), marginal relation (`integral_gegenbauerTwoPointY_right`), and unit total integral (`integral_integral_gegenbauerTwoPointY`).

### 2. Sign of Pairwise Logarithmic Interaction in Coulomb Gas Potential (`log-ensemble.tex`, line 56, Eq. `eq: pot`)

- **Compiled statement**: In Section 2 (`sec: Coulomb`), Eq. (`eq: pot`) writes
  $$\mathcal{V} = \frac{1}{\beta} \sum_{n=1}^N V(x_n) + \frac{1}{2} \sum_{n,m=1}^N \ln |x_n - x_m|$$
  with a $+$ sign before the logarithmic interaction term (and without explicitly excluding $n = m$).
- **Note**: With a $+$ sign, the Boltzmann factor $e^{-\beta \mathcal{V}}$ produces an attractive factor $\prod_{m < k} |x_m - x_k|^{-\beta}$ rather than the repulsive Vandermonde factor $\prod_{m < k} |x_m - x_k|^{\beta}$ in Eq. (`eq: P-Jacobi`), and the saddle-point condition $\partial \mathcal{V} / \partial x_n = 0$ yields $-\sum_{m \ne n} (x_n - x_m)^{-1} = \beta^{-1} V'(x_n)$, opposite in sign to Eq. (`eq: V-rho`).
- **Counterexample and formalization**: In `Papers/arxiv-2211.07594/CoulombGas.lean`, `printedCoulombEnergy_boltzmann_counterexample` and `printedCoulombEnergy_saddlePoint_counterexample` verify on $N = 2$, $\beta = 2$, $x = (0, 1)$ that `printedCoulombEnergy` produces $|x_0 - x_1|^{-2}$ and partial derivative $-1$, whereas the repaired `coulombEnergy` (with $-\frac{1}{2} \sum_{n \ne m} \ln |x_n - x_m|$) gives $|x_0 - x_1|^2$, partial derivative $+1$, and matches Eq. (`eq: P-Jacobi`) (`coulombBoltzmannWeight_eq_prod`) and Eq. (`eq: V-rho`) (`coulomb_saddlePoint_iff`).

### 3. Quaternionic ($\beta = 4$) Gaussian Entry Normalization Constant (`log-ensemble.tex`, line 173)

- **Compiled statement**: In Section 4 (`sec: matrix`), line 173 lists the probability densities for real ($\beta = 1$), complex ($\beta = 2$), and quaternionic ($\beta = 4$) Gaussian matrix entries as
  $$\frac{1}{\sqrt{2\pi}} e^{-\frac{1}{2} x^2}, \qquad \frac{1}{\pi} e^{-|z|^2}, \qquad \frac{2}{\pi} e^{-2 |w|^2}.$$
- **Note**: Over $\mathbb{H} \cong \mathbb{R}^4$, $\int_{\mathbb{R}^4} e^{-2 |w|^2} \, d^4 w = (\sqrt{\pi / 2})^4 = \pi^2 / 4$, so $\int_{\mathbb{H}} \frac{2}{\pi} e^{-2 |w|^2} \, dw = \frac{\pi}{2} \ne 1$. The normalized probability density on $\mathbb{H}$ is $\frac{4}{\pi^2} e^{-2 |w|^2}$ (squaring the complex normalization factor $2/\pi$ across the two complex components of a quaternion).
- **Counterexample and formalization**: In `Papers/arxiv-2211.07594/DoubleWishart.lean`, `integral_printedQuaternionEntryPDF` and `integral_printedQuaternionEntryPDF_ne_one` prove that `printedQuaternionEntryPDF` integrates to $\pi / 2 \ne 1$, while `integral_quaternionGaussianEntryPDF` proves that `quaternionGaussianEntryPDF` with prefactor $4 / \pi^2$ integrates to $1$.

### 4. Jacobi Exponent Sign in Double-Wishart Construction (`log-ensemble.tex`, lines 175–180)

- **Compiled statement**: In Section 4 (`sec: matrix`), line 175 states that transforming eigenvalues $z_n \in [0, 1]$ of $W = W_1 (W_1 + W_2)^{-1}$ (formed from $M_1 \times N$ and $M_2 \times N$ Gaussian matrices) via $y_n = 1 - 2 z_n$ yields the Jacobi ensemble with parameters $a = N - M_1 + 1 - 2/\beta$ and $b = N - M_2 + 1 - 2/\beta$, and line 180 deduces $a = b = -1$ at $\beta = 2$ by choosing $M_1 = M_2 = N + 1$.
- **Note**: For nonsingular Wishart matrices ($M_1, M_2 \ge N$), the MANOVA/Jacobi exponents are $a = M_1 - N + 1 - 2/\beta$ and $b = M_2 - N + 1 - 2/\beta$ (with $M_i - N$ rather than $N - M_i$), ensuring $a, b > -1$ as required in Eq. (98). At $\beta = 2$ and $M_1 = M_2 = N + 1$, the standard parameters evaluate to $a = b = 1$ (weight $w(y) = 1 - y^2$), whereas $N - M_i + 1 - 2/\beta$ gives $a = b = -1$ at $M_i = N + 1$ and $a = b = -2 < -1$ at $M_i = N + 2$.
- **Counterexample and formalization**: In `Papers/arxiv-2211.07594/DoubleWishart.lean`, `printedJacobiParam_two_succ` and `printedJacobiParam_two_add_two_lt_neg_one` prove that `printedJacobiParam 2 (N + 1) N = -1` and `printedJacobiParam 2 (N + 2) N = -2 < -1`, whereas `neg_one_lt_jacobiParam` and `jacobiParam_two_succ` prove $-1 < \mathrm{jacobiParam}\,\beta\,M\,N$ for $2/\beta < M - N + 2$ and $\mathrm{jacobiParam}\,2\,(N + 1)\,N = 1$.

*(Note: Line 218 of `log-ensemble.tex` also contains a minor prose sign typo writing $(1 + x^2)^{\lambda - 1/2}$ instead of $(1 - x^2)^{\lambda - 1/2}$ for the Gegenbauer orthogonality weight on $[-1, 1]$, which is immediately written with the correct minus sign in Eq. (227).)*

## Source & Attribution

- **Title**: *Solvable random matrix ensemble with a logarithmic weakly confining potential*
- **Author(s)**: Wouter Buijsman
- **Copyright**: Copyright © 2022 Wouter Buijsman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.07594 (`arXiv:2211.07594v1`); DOI: https://doi.org/10.1103/PhysRevE.107.034107; Phys. Rev. E 107, 034107 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, and theorems are formalized inside `namespace Papers.arxiv_2211_07594` and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

- **Formalized mathematical content**: All compiled definitions, identities, integral transforms, orthogonality and completeness results, determinantal correlation kernels, coordinate diffeomorphisms, and double-Wishart matrix spectral constructions across Sections 2–4 and the Appendix of `log-ensemble.tex` (`arXiv:2211.07594v1`).
- **Scope boundary**: Purely numerical histograms and Monte Carlo/finite-$N$ plots (`fig-rho1.pdf`, `fig-rho2.pdf`, `fig-hist.pdf`) illustrating the analytical formulas are not formalized as numerical simulations; all underlying analytical functions and identities (`gegenbauerDensityX`, `wignerDysonTwoPoint`, `doubleWishartMatrix_transformed_eigenvalue`) are formalized.
- **Statement discrepancies**: Four compiled statement discrepancies in `arXiv:2211.07594v1` are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

| Module | Source Section | Mathematical Content |
|:--- |:--- |:--- |
| [`Papers/arxiv-2211.07594.lean`](Papers/arxiv_2211_07594/) | Top-level | Re-exports all three submodules under `Papers.arxiv_2211_07594`. |
| [`Papers/arxiv-2211.07594/CoulombGas.lean`](Papers/arxiv_2211_07594/CoulombGas.lean) | Section 2 (`sec: Coulomb`) | Logarithmic weakly confining potential `logConfiningPotential`, Coulomb gas energy `coulombEnergy`, Boltzmann weight `coulombBoltzmannWeight`, discrete saddle-point condition `coulomb_saddlePoint_iff`, Lorentzian density `lorentzianDensity`, total mass `integral_lorentzianDensity`, and Cauchy principal-value Hilbert transform `pv_integral_lorentzianDensity_eq_saddlePoint`. |
| [`Papers/arxiv-2211.07594/GegenbauerCorrelation.lean`](Papers/arxiv_2211_07594/GegenbauerCorrelation.lean) | Section 3 (`sec: polynomials`) & Appendix (`app: Gegenbauer`) | Classical Gegenbauer–Jacobi bridge and normalization `gegenbauerNormConst`, specialization `gegenbauerNormConst_neg_half` at $\lambda = -1/2$, structural identity `gegenbauerPoly_neg_half_add_two`, orthonormality `integral_nonclassicalGegenbauerOrthonormal_mul`, non-normalizability for $n \in \{0, 1\}$, $L^2$ completeness `ae_eq_zero_on_Ioo_of_forall_integral_gegenbauer_neg_half_eq_zero`, determinantal kernel `gegenbauerKernel`, one- and two-point correlations `gegenbauerDensityY` and `gegenbauerTwoPointY`, Wigner–Dyson sine kernel `wignerDysonTwoPoint`, and diffeomorphic coordinate maps `toJacobiCoord` / `fromJacobiCoord` pushing the arcsine law to `ProbabilityTheory.cauchyPDFReal 0 1`. |
| [`Papers/arxiv-2211.07594/DoubleWishart.lean`](Papers/arxiv_2211_07594/DoubleWishart.lean) | Section 4 (`sec: matrix`) | Normalized Gaussian entry densities for $\beta \in \{1, 2, 4\}$ (`realGaussianEntryPDF`, `complexGaussianEntryPDF`, `quaternionGaussianEntryPDF`), Wishart matrices `wishartMatrix`, double-Wishart matrix `doubleWishartMatrix`, spectral confinement in $[0, 1]$ and $(0, 1)$ (`doubleWishartMatrix_hasEigenvalue_mem_Icc`, `doubleWishartMatrix_hasEigenvalue_mem_Ioo`), Jacobi/Lorentzian spectrum pushforward `doubleWishartMatrix_transformed_eigenvalue`, and MANOVA/Jacobi parameter formulas `jacobiParam`. |

## Key Formalized Results

1. **Coulomb Gas & Lorentzian Equilibrium Density (`CoulombGas.lean`)**:
   - `logConfiningPotential_sub_log_abs` & `tendsto_logConfiningPotential_sub_log_abs`: $V_{N,\beta}(x) - \beta N \ln |x| = \frac{\beta N}{2}\ln(1 + x^{-2}) \to 0$ as $|x| \to \infty$.
   - `coulombBoltzmannWeight_eq_prod` & `coulomb_saddlePoint_iff`: ordered-pair Boltzmann factorization and discrete saddle-point equilibrium $\sum_{m \ne n} (x_n - x_m)^{-1} = \beta^{-1} V'(x_n)$.
   - `lorentzianDensity_eq_mul_cauchyPDFReal`, `integral_lorentzianDensity`, & `pv_integral_lorentzianDensity_eq_saddlePoint`: $\rho_N(x) = \frac{N}{\pi(1 + x^2)} = N \cdot \mathrm{cauchyPDFReal}\,0\,1\,x$ has total mass $N$ and solves $\mathrm{PV} \int_{-\infty}^{\infty} \frac{\rho_N(y)}{x - y} \, dy = \frac{1}{\beta}\frac{dV_{N,\beta}}{dx}$.
2. **Nonclassical Gegenbauer Polynomials & Determinantal Correlations (`GegenbauerCorrelation.lean`)**:
   - `gegenbauerPoly_neg_half_add_two`: $C_{n+2}^{(-1/2)}(X) = \frac{1}{(n+1)(n+2)}(1 - X^2) C_n^{(3/2)}(X)$ in $\mathbb{R}[X]$.
   - `gegenbauerNormConst_neg_half` & `integral_nonclassicalGegenbauerOrthonormal_mul`: $\mathcal{N}_n^{(-1/2)} = \frac{1}{n(n - 1/2)(n - 1)}$ for $n \ge 2$, and orthonormality on $[-1, 1]$ against $(1 - y^2)^{-1}$.
   - `not_integrableOn_nonclassical_zero`, `not_integrableOn_nonclassical_one`, & `ae_eq_zero_on_Ioo_of_forall_integral_gegenbauer_neg_half_eq_zero`: divergence of the weighted $L^2$ norm for $n \in \{0, 1\}$ and completeness of $\{C_n^{(-1/2)}\}_{n \ge 2}$ on $(-1, 1)$.
   - `integral_gegenbauerDensityY`, `gegenbauerTwoPointY_nonneg`, `integral_gegenbauerTwoPointY_right`, & `integral_integral_gegenbauerTwoPointY`: unit/total normalization and nonnegativity of the determinantal one- and two-point correlation functions.
   - `integral_gegenbauerDensityX` & `arcsine_pullback_eq_cauchyPDFReal`: exact Jacobian pushforward of finite-$N$ and arcsine densities between $(-1, 1)$ and $\mathbb{R}$.
3. **Random Matrix Construction via Double-Wishart Matrices (`DoubleWishart.lean`)**:
   - `integral_realGaussianEntryPDF`, `integral_complexGaussianEntryPDF`, & `integral_quaternionGaussianEntryPDF`: unit probability normalization for $\beta \in \{1, 2, 4\}$.
   - `doubleWishartMatrix_hasEigenvalue_mem_Icc` & `doubleWishartMatrix_hasEigenvalue_mem_Ioo`: every eigenvalue $z$ of $W = W_1(W_1 + W_2)^{-1}$ lies in $[0, 1]$ (and in $(0, 1)$ when $W_1, W_2 > 0$).
   - `doubleWishartMatrix_transformed_eigenvalue`: $x = \frac{1 - 2z}{\sqrt{1 - (1 - 2z)^2}} \in \mathbb{R}$ recovers the logarithmic-potential ensemble spectrum.
