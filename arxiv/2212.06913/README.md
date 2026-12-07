# Pseudoprocesses Related to Higher-Order Equations of Vibrations of Rods (`arXiv:2212.06913v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Manfred Marvin Marchione and Enzo Orsingher, *"Pseudoprocesses related to higher-order equations of vibrations of rods"* (`arXiv:2212.06913v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two mathematical discrepancies identified in the compiled LaTeX source `MarchioneOrsingherManuscript.tex` (`arXiv:2212.06913v1`) during formal verification, together with compiling counterexamples and adjusted formulations in [`StableMixtureRepresentation.lean`](Papers/arxiv_2212_06913/StableMixtureRepresentation.lean).

### 1. Domain and Sign Conditions for the Stable Parameter Mapping (Section 4, Eq. (41), Line 368)

- **Compiled source statement (`MarchioneOrsingherManuscript.tex`, lines 365–368)**: For $\alpha > 1$ and $\theta \in (0, 1)$, the subordinated symmetric Fresnel pseudoprocess $Y_{2\alpha, \theta}(t)$ is matched in distribution to the equiprobable sign mixture $Z_\nu(\sigma, \beta, 0; t)$ of an asymmetric $\nu$-stable process with
  $$\nu = \alpha\theta, \qquad \beta = -\frac{\tan\frac{\pi\theta}{2}}{\tan\frac{\pi\alpha\theta}{2}}, \qquad \sigma = \left(\cos\frac{\pi\theta}{2}\right)^{\frac{1}{\nu}}.$$
  Line 368 states: *"Observe that the result (42) holds if the constraints $\nu \in (0, 2]$ and $\beta \in [-1, 1]$ are satisfied. As discussed by Marchione and Orsingher [9], for fixed $\nu \in (0, 2)$ and $\beta \in (-1, 1),\; \beta \neq 0$, it is always possible to choose $\alpha > 1$ and $\theta \in (0, 1)$ such that the relationships (41) are satisfied."*
- **Note**:
  1. **Pole at $\nu = 1$**: At $\nu = 1 \in (0, 2)$, $\tan(\pi\nu/2) = \tan(\pi/2)$ is undefined (a pole of $\tan$), and the stable characteristic function formula (39) explicitly requires $\nu \neq 1$.
  2. **Sign constraint $(\nu - 1)\beta > 0$**: Since $\theta \in (0, 1)$, we have $\tan(\pi\theta/2) > 0$. Consequently, $\beta = -\tan(\pi\theta/2)/\tan(\pi\nu/2) < 0$ whenever $\nu \in (0, 1)$ (where $\tan(\pi\nu/2) > 0$), and $\beta > 0$ whenever $\nu \in (1, 2)$ (where $\tan(\pi\nu/2) < 0$). Thus no $(\alpha, \theta) \in (1, \infty) \times (0, 1)$ can realize $(\nu, \beta) = (1/2, 1/2)$ or any pair with $(\nu - 1)\beta \le 0$.
  3. **Forward skewness bound $|\beta| \le 1$**: Conversely, in the forward direction $(\alpha, \theta) \mapsto (\nu, \beta)$, the constraint $|\beta| \le 1$ requires $(\alpha + 1)\theta \le 2$ (for instance, at $\alpha = 8/5 > 1$ and $\theta = 9/10 \in (0, 1)$, we have $\nu = 36/25 \in (1, 2)$ but $|\beta| = \tan(11\pi/50)/\tan(\pi/20) > 1$).
- **Formalized counterexamples and adjusted formulation (`StableMixtureRepresentation.lean`)**:
  - `Papers.arxiv_2212_06913.erratum_paramvalues_counterexample_nu_one` (pole at $\nu = 1$),
  - `Papers.arxiv_2212_06913.erratum_paramvalues_counterexample_same_sign` (infeasibility at $\nu = 1/2, \beta = 1/2$),
  - `Papers.arxiv_2212_06913.erratum_paramvalues_counterexample_skew_bound` ($|\beta| > 1$ at $\alpha = 8/5, \theta = 9/10$),
  - `Papers.arxiv_2212_06913.erratum_paramvalues_sharp_repair` (proving existence of $(\alpha, \theta) \in (1, \infty) \times (0, 1)$ for every $\nu \in (0, 2) \setminus \{1\}$ and $\beta \in (-1, 1)$ satisfying $(\nu - 1)\beta > 0$).

### 2. Swapped Mixing Weights in the Asymmetric Subordinated Characteristic Function and Mixture Law (Section 5, Eqs. (48) and (50), Lines 397–398 and 405)

- **Compiled source statement (`MarchioneOrsingherManuscript.tex`, lines 397–398 and 405)**: For the asymmetric Fresnel pseudoprocess $F_{2\alpha}^{(p)}(t)$ with pseudo-density (Eq. (45), line 386)
  $$u_{2\alpha, p}(x, t) = \frac{1}{(\alpha t)^{\frac{1}{\alpha}}} \left[ p \cdot \mathrm{Ai}_\alpha\!\left(-\frac{x}{(\alpha t)^{\frac{1}{\alpha}}}\right) + (1 - p) \cdot \mathrm{Ai}_\alpha\!\left(\frac{x}{(\alpha t)^{\frac{1}{\alpha}}}\right) \right],$$
  Eq. (48) writes the characteristic function of $Y_{2\alpha, \theta}^{(p)}(t) = F_{2\alpha}^{(p)}(S_\theta(t))$ as
  $$\mathbb{E}\!\left[e^{\mathrm{i}\gamma Y_{2\alpha, \theta}^{(p)}(t)}\right] = p \cdot e^{-t|\gamma|^{\alpha\theta}\cos\frac{\pi\theta}{2}\left(1 + \mathrm{i}\tan\frac{\pi\theta}{2}\mathrm{sgn}(\gamma)\right)} + (1 - p) \cdot e^{-t|\gamma|^{\alpha\theta}\cos\frac{\pi\theta}{2}\left(1 - \mathrm{i}\tan\frac{\pi\theta}{2}\mathrm{sgn}(\gamma)\right)},$$
  and Eq. (50) correspondingly writes the distributional identity $Y_{2\alpha, \theta}^{(p)}(t) \stackrel{d}{=} Z_\nu^{(p)}(\sigma, \beta, 0; t)$ with weight $p$ on the negative branch $-X_\nu(\sigma, \beta, 0; t)$ and weight $1 - p$ on the positive branch $+X_\nu(\sigma, \beta, 0; t)$.
- **Note**: Under the paper's forward Fourier transform convention $\widehat{f}(\gamma) = \int_{-\infty}^{+\infty} e^{\mathrm{i}\gamma x} f(x)\,\mathrm{d}x$ (lines 188, 277), the shifted term $\mathrm{Ai}_\alpha(-x/(\alpha t)^{1/\alpha})$ with weight $p$ has Fourier transform $p\,e^{\mathrm{i}\mathrm{sgn}(\gamma)|\gamma|^\alpha t}$, which upon Laplace mixing against $S_\theta(t)$ (Eq. (34)) yields $p\,e^{-t|\gamma|^{\alpha\theta}\cos\frac{\pi\theta}{2}(1 - \mathrm{i}\tan\frac{\pi\theta}{2}\mathrm{sgn}(\gamma))}$ (with $-\mathrm{i}$, not $+\mathrm{i}$), and weight $1 - p$ on the $+\mathrm{i}$ branch. Consequently, Eq. (48) swaps $p$ and $1 - p$ relative to both Eq. (45) and the Cauchy density Eq. (51) (line 416) — whose Fourier transform is
  $$p\,e^{-t|\gamma|\left(\cos\frac{\pi}{2\alpha} - \mathrm{i}\sin\frac{\pi}{2\alpha}\mathrm{sgn}(\gamma)\right)} + (1 - p)\,e^{-t|\gamma|\left(\cos\frac{\pi}{2\alpha} + \mathrm{i}\sin\frac{\pi}{2\alpha}\mathrm{sgn}(\gamma)\right)}$$
  — and Eq. (50) inherits the same swapped weights (`stableSignMixtureMeasure ν σ β 0 t (1 - p)` rather than `p`).
- **Formalized counterexample and amended statements (`StableMixtureRepresentation.lean`)**:
  - `Papers.arxiv_2212_06913.erratum_asymm_genuineprob_counterexample` (evaluating at $\alpha = 2, \theta = 1/2, p = 1, t = 1, \gamma = 1$, where the true characteristic function $\exp(-(1 - \mathrm{i})/\sqrt{2})$ has imaginary part $\sin(1/\sqrt{2})e^{-1/\sqrt{2}} > 0$, whereas Eq. (48) gives $\exp(-(1 + \mathrm{i})/\sqrt{2})$ with imaginary part $-\sin(1/\sqrt{2})e^{-1/\sqrt{2}} < 0$),
  - `Papers.arxiv_2212_06913.subordinatedAsymmetricFresnelCharFun_eq`, `Papers.arxiv_2212_06913.subordinatedAsymmetricFresnel_charFun_eq_stableSignMixture`, and `Papers.arxiv_2212_06913.subordinatedAsymmetricFresnel_cauchy_charFun_eq_fourier_cauchyMixturePDF` (proving the exact formulas matching Eq. (45) and Eq. (51)).

## Source & Attribution

- **Title**: *Pseudoprocesses related to higher-order equations of vibrations of rods*
- **Author(s)**: Manfred Marvin Marchione, Enzo Orsingher
- **Copyright**: Copyright © 2022 Manfred Marvin Marchione, Enzo Orsingher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.06913 (`arXiv:2212.06913v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, proposition, lemma, theorem, corollary, and proof in `MarchioneOrsingherManuscript.tex` (`arXiv:2212.06913v1`) is formalized in `namespace Papers.arxiv_2212_06913` and exported through `Papers/arxiv_2212_06913.lean`. All declarations depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Two minor mathematical discrepancies in the source preprint are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [`RieszDerivative.lean`](Papers/arxiv_2212_06913/RieszDerivative.lean) | Section 3 (Riesz derivative & Marchaud–Weyl representation) | Marchaud–Weyl explicit integral representation of the Riesz fractional derivative $\partial^\alpha f / \partial |x|^\alpha$ for $m - 1 < \alpha < m$ and Fourier multiplier calculation on integrable decaying $C^m$ functions. |
| [`RieszFourier.lean`](Papers/arxiv_2212_06913/RieszFourier.lean) | Section 3 (Fourier symbol definition) | Schwartz-space Fourier multiplier identity $\mathcal{F}\{\partial^\alpha \varphi / \partial |x|^\alpha\}(\gamma) = -|\gamma|^\alpha \widehat{\varphi}(\gamma)$, semigroup composition $\partial^{\alpha+\beta}/\partial |x|^{\alpha+\beta}$, and reduction to $(-1)^{m+1} \varphi^{(2m)}$ at even integers. |
| [`FractionalAiry.lean`](Papers/arxiv_2212_06913/FractionalAiry.lean) | Section 1 (Eqs. (7)–(10)), Section 2 (Eqs. (21)–(22)) | Generalized Airy function $\mathrm{Ai}_\alpha(x)$ ($\alpha > 1$), improper oscillatory integral convergence, Abel-damped Mellin–Gamma power series expansion, specialization $\mathrm{Ai}_3 = \mathrm{Ai}$, and symmetric kernel $u_{2\alpha}(x, t)$. |
| [`CauchyMixtureModality.lean`](Papers/arxiv_2212_06913/CauchyMixtureModality.lean) | Section 1 (Eq. (14)), Section 4 (Eq. (44)), Section 5 (Eqs. (51)–(58)) | Two-component Cauchy mixture density $f(x)$ at $\theta = 1/\alpha$, unimodal vs. bimodal transition at $\alpha = 3$ (modes $x = \pm t\sqrt{2\sin(\pi/(2\alpha)) - 1}$ for $1 < \alpha < 3$), and existence of a stationary inflection point at $\alpha^* = \pi / (2 \arccos(1/\sqrt{3}))$, $p = (\sqrt{2} \mp 1)/(2\sqrt{2})$, $x = \pm t/\sqrt{3}$. |
| [`FresnelKernelCalculus.lean`](Papers/arxiv_2212_06913/FresnelKernelCalculus.lean) | Section 1 (Eqs. (4), (11)–(12)), Section 2 (Theorem 2, Eqs. (23)–(28), Remark 1), Section 3 (Eq. (33)), Section 5 (Eqs. (45)–(47)) | Asymmetric fractional Airy kernel $u_{2\alpha, p}(x, t)$, fourth-order Fresnel specialization $u_4(x, t) = (2\sqrt{\pi t})^{-1}\cos(x^2/(4t) - \pi/4)$ and sign-indefiniteness, Weibull expectation representations, unit-exponential identity with independent complex-Gaussian proof, and cylinder-set signed premeasure functional. |
| [`FresnelCauchyProblem.lean`](Papers/arxiv_2212_06913/FresnelCauchyProblem.lean) | Section 2 (Theorem 1, Eqs. (16)–(20)), Section 3 (Theorem 3, Eqs. (29)–(31)), Section 5 (PDE) | Characteristic Fourier multipliers $\widehat{u}_{2\alpha}(\gamma, t)$ and $\widehat{u}_{2\alpha, p}(\gamma, t)$, Abel-damped Fourier inversion limits as $\varepsilon \to 0^+$, and Schwartz-space Cauchy problems for both the space-fractional Riesz equation and the higher-order integer rod equation. |
| [`FresnelVariation.lean`](Papers/arxiv_2212_06913/FresnelVariation.lean) | Section 1 (Eqs. (1)–(6), line 89), Section 2 (Eq. (15)) | Imaginary-time Brownian motion identity and time scaling $u_4(x, t/2) = (2\pi t)^{-1/2}\cos(x^2/(2t) - \pi/4)$, higher-order rod operator symbol factorization, non-integrability of $u_4(\cdot, t)$, infinite total variation on the cylinder algebra $\mathcal{F}$, and asymmetric spatial Abel pairing limit. |
| [`SubordinatedFresnel.lean`](Papers/arxiv_2212_06913/SubordinatedFresnel.lean) | Section 4 (Eq. (34), Theorems 4 & 5, Eqs. (35)–(37)) | Characteristic function $\mathbb{E}[e^{\mathrm{i}\gamma S_\theta(t)}] = \exp(-t|\gamma|^\theta e^{-\mathrm{i}\frac{\pi\theta}{2}\mathrm{sgn}(\gamma)})$ of the $\theta$-stable subordinator, power series representation of the subordinated symmetric Fresnel pseudo-density for $\alpha\theta > 1$ (Theorem 4), and its Weibull expectation representation (Theorem 5). |
| [`StableMixtureRepresentation.lean`](Papers/arxiv_2212_06913/StableMixtureRepresentation.lean) | Section 1 (Eqs. (13)–(14)), Section 4 (Eqs. (38)–(44)), Section 5 (Eqs. (48)–(51)) | Characteristic functions of $Y_{2\alpha, \theta}(t)$ and $Y_{2\alpha, \theta}^{(p)}(t)$, distributional identification with $(p, 1-p)$ sign mixtures of asymmetric Lévy stable processes $Z_\nu(\sigma, \beta, 0; t)$, Cauchy specialization at $\theta = 1/\alpha$, and compiling counterexamples and adjusted formulations for formalization notes. |
