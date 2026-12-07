# Explicit Fixed Points of the Smoothing Transformation (`arXiv:2209.08872v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jacques Peyrière, *Explicit fixed points of the smoothing transformation*,
`arXiv:2209.08872v1` (2022).

## Formalization Notes

This file records four minor algebraic and typographical discrepancies encountered while
formalizing Jacques Peyrière, *Explicit fixed points of the smoothing transformation*,
`arXiv:2209.08872v1` (2022). Each item cites the exact location in
`main.tex` (`arXiv:2209.08872v1`), explains the discrepancy, points
to a compiling Lean counterexample constructed on canonical carriers satisfying every standing and
local assumption of the paper, and references the proved amended statement.

---

### 1. Missing factor `α` in the boundary value `ω(1)` (`main.tex`, line 199)

- **Source location**: Section *"A particular case"*, `main.tex`,
  line 199 (`arXiv:2209.08872v1`).
- **Printed statement**: For
  $$\omega(x) = \frac{\alpha b - 1}{\alpha \varphi(x) - x + 1 - \alpha} + \frac{1}{1 - x},$$
  line 199 states that by continuity at $x = 1$,
  $$\omega(1) = -\frac{\mathbb{E}[N(N - 1)]}{2(\alpha b - 1)}.$$
- **Note**: Expanding $\varphi(x) = 1 + b(x - 1) + \frac{1}{2}\mathbb{E}[N(N - 1)](x - 1)^2 + o((x - 1)^2)$ as $x \to 1^-$ gives
  $$\alpha \varphi(x) - x + 1 - \alpha = (\alpha b - 1)(x - 1) + \frac{\alpha}{2}\mathbb{E}[N(N - 1)](x - 1)^2 + o((x - 1)^2),$$
  so the factor $\alpha$ remains in the quadratic coefficient and the true left-hand limit at $1$ is
  $$\lim_{x \to 1^-} \omega(x) = -\frac{\alpha\,\mathbb{E}[N(N - 1)]}{2(\alpha b - 1)}.$$
  When $\alpha = 1$ the two expressions coincide, whereas for $1/b < \alpha < 1$ and $\mathbb{E}[N(N - 1)] > 0$ they differ by the factor $\alpha$ (note that Example 2 on line 256 evaluates $\omega(1) = -\frac{\alpha\rho}{2\alpha\rho - 1}$, consistent with the factor $\alpha$).
- **Counterexample**: `Papers.arxiv_2209_08872.omega_one_printed_counterexample` in
  `Papers/arxiv_2209_08872/BetaPowerODE.lean` instantiates $\kappa = \delta_2$, $b = 2$, $\alpha = 3/4$, $\gamma = -1$, and $\mu = \mathrm{betaPowerWeightMeasure}\ 2\ (3/4)\ (-1)$, verifying all standing assumptions ($\mathbb{E}[N^2] < \infty$, $b > 1$, $\mathbb{E}[W] = 1$, $\mathbb{E}[W^2] < b$, $\mu(\{0\}^c) = \alpha$) and showing $\lim_{x \to 1^-} \omega(x) = -3/2 \ne -2 = -\mathbb{E}[N(N - 1)] / (2(\alpha b - 1))$.
- **Formalized statement**: `Papers.arxiv_2209_08872.tendsto_smoothingOmega_raw_nhdsLT_one` and
  `Papers.arxiv_2209_08872.continuousOn_smoothingOmega` in `Papers/arxiv_2209_08872/BetaPowerODE.lean`.

---

### 2. Omitted factor `ρ` in the denominator of `Ω(x)` in Example 2 (`main.tex`, line 258)

- **Source location**: Section *"Examples — Example 2"*, `main.tex`,
  line 258 (`arXiv:2209.08872v1`).
- **Printed statement**: For $\varphi(x) = 1 - \rho + \rho x^2$ ($0 < \rho \le 1$, $\alpha > \frac{1}{2\rho}$) and $\omega(x) = -\frac{\alpha\rho}{\alpha\rho x + \alpha\rho - 1}$ (line 256), line 258 displays
  $$\Omega(x) = \frac{2\alpha\rho - 1}{\alpha\rho x + \alpha - 1}.$$
- **Note**: Integrating $\omega(\tau) = -\frac{\alpha\rho}{\alpha\rho\tau + \alpha\rho - 1}$ from $1$ to $x > \frac{1 - \alpha\rho}{\alpha\rho}$ yields
  $$\Omega(x) = \exp\!\left(\int_1^x \omega(\tau)\,\mathrm{d}\tau\right) = \frac{2\alpha\rho - 1}{\alpha\rho x + \alpha\rho - 1}.$$
  The printed denominator omits $\rho$ in the constant term $\alpha\rho - 1$ (so at $x = 1$ the printed ratio equals $\frac{2\alpha\rho - 1}{\alpha\rho + \alpha - 1} \ne 1$ whenever $\rho < 1$). The subsequent formulas for $u(t)$, $g(t)$, and $\nu$ on lines 259–267 use the true expression $\frac{2\alpha\rho - 1}{\alpha\rho x + \alpha\rho - 1}$ and hold without change.
- **Counterexample**: `Papers.arxiv_2209_08872.zeroTwoOffspring_smoothingCapOmega_printed_counterexample`
  in `Papers/arxiv_2209_08872/ExamplesPolynomial.lean` instantiates $\rho = 3/4$ and $\alpha = 1$, verifying all standing and Example 2 hypotheses and showing both $\Omega(1) = 1 \ne 2/3$ and $\Omega(1/2) = 4 \ne 4/3$ for $1/2 \in (u_\infty, 1) = (1/3, 1)$.
- **Formalized statement**: `Papers.arxiv_2209_08872.zeroTwoOffspring_smoothingCapOmega` in
  `Papers/arxiv_2209_08872/ExamplesPolynomial.lean`.

---

### 3. Sign slip in the denominator of `Ω(x)` in the Example 6 specialization (`main.tex`, line 336)

- **Source location**: Section *"Examples — Example 6"*, `main.tex`,
  line 336 (`arXiv:2209.08872v1`).
- **Printed statement**: Specializing $\varphi(x) = \frac{(1 - p)x^2}{1 - p x}$ to $\alpha = -\frac{2p(1 - p)}{2p^2 - 4p + 1}$ with $1/2 < p < 1$, line 336 displays
  $$\Omega(x) = \left(\frac{1 - p}{1 - p(x - 2)}\right)^2.$$
- **Note**: Substituting $\alpha = \frac{2p(1 - p)}{4p - 2p^2 - 1}$ into the general formula on line 330 gives $(\alpha + p - \alpha p)x + \alpha - 1 = \frac{1 + p(x - 2)}{4p - 2p^2 - 1}$ and exponent $-2$, so
  $$\Omega(x) = \left(\frac{1 - p}{1 + p(x - 2)}\right)^2,$$
  matching the specialized $\Omega(x)$ formulas in Examples 4 and 5 (lines 295 and 313). With the minus sign $1 - p(x - 2)$, evaluation at $x = 1$ gives $\left(\frac{1 - p}{1 + p}\right)^2 \ne 1$.
- **Counterexample**: `Papers.arxiv_2209_08872.geomTwo_spec_capOmega_printed_counterexample` in
  `Papers/arxiv_2209_08872/ExamplesGeometric.lean` instantiates $p = 3/4$, verifying all standing and Example 6 assumptions and showing both $\Omega(1) = 1 \ne 1/49$ and $\Omega(5/6) = 4 \ne 4/225$ for $5/6 \in (u_\infty, 1) = (2/3, 1)$.
- **Formalized statement**: `Papers.arxiv_2209_08872.geomTwo_spec_smoothingCapOmega_eq` in
  `Papers/arxiv_2209_08872/ExamplesGeometric.lean`.

---

### 4. Omitted `4p` scaling factor in `u(t)`, `g(t)`, and `ν` in Example 6 (`main.tex`, lines 337–345)

- **Source location**: Section *"Examples — Example 6"*, `main.tex`,
  lines 337–345 (`arXiv:2209.08872v1`).
- **Printed statement**: Lines 337–345 write $u(t)$, $g(t)$, and $\nu(\mathrm{d}s)$ in terms of $\sqrt{\frac{t}{2 - p} + 1}$ and exponential/complementary-error-function rate $2 - p$:
  $$u_{\mathrm{printed}}(t) = \frac{2p - 1}{p} + \frac{2(1 - p)}{p\left(1 + \sqrt{\frac{t}{2 - p} + 1}\right)},$$
  $$g_{\mathrm{printed}}(t) = \frac{(2p - 1)^2}{2p^2} + \frac{1}{2p^2\sqrt{\frac{t}{2 - p} + 1}} - \frac{2(1 - p)^2}{p^2\left(1 + \sqrt{\frac{t}{2 - p} + 1}\right)},$$
  $$\nu_{\mathrm{printed}}(\mathrm{d}s) = \frac{(2p - 1)^2}{2p^2}\delta(\mathrm{d}s) + \frac{(2p - 1)(3 - 2p)}{2p^2}\sqrt{\frac{2 - p}{\pi s}}\,\mathrm{e}^{(-2 + p)s}\,\mathrm{d}s + \frac{2(2 - p)(1 - p)^2}{p^2}\mathrm{erfc}\!\left(\sqrt{(2 - p)s}\right)\mathrm{d}s.$$
- **Note**: Writing $u(t) = \frac{2p - 1}{p} + \frac{2(1 - p)}{p(1 + S)}$ with $S > 1$ and $b = 2 + \frac{p}{1 - p} = \frac{2 - p}{1 - p}$ gives
  $$b(1 - u)\Omega(u) = \frac{2 - p}{1 - p}\cdot\frac{(1 - p)(S - 1)}{p(S + 1)}\cdot\frac{(S + 1)^2}{4} = \frac{(2 - p)(S^2 - 1)}{4p}.$$
  Solving the unit-mean implicit equation $b(1 - u(t))\Omega(u(t)) = t$ (line 222, normalized by $g'(0) = -1$ and $u'(0) = -1/b$) therefore yields $S(t) = \sqrt{\frac{4 p t}{2 - p} + 1}$, i.e. rate parameter $\lambda = \frac{2 - p}{4p}$ rather than $2 - p$, and unit-mean fixed-point law
  $$\nu(\mathrm{d}s) = \frac{(2p - 1)^2}{2p^2}\delta(\mathrm{d}s) + \frac{(2p - 1)(3 - 2p)}{2p^2}\sqrt{\frac{2 - p}{4p\pi s}}\,\mathrm{e}^{-\frac{(2 - p)s}{4p}}\,\mathrm{d}s + \frac{(2 - p)(1 - p)^2}{2p^3}\mathrm{erfc}\!\left(\sqrt{\frac{(2 - p)s}{4p}}\right)\mathrm{d}s.$$
  Because the homogeneous distributional equation $Y \stackrel{\mathsf{d}}{=} b^{-1}\sum_{1 \le j \le N} W_j Y_j$ is invariant under positive scalar multiplication, $\nu_{\mathrm{printed}}$ is the pushforward of the unit-mean Mandelbrot limit law under $s \mapsto \frac{s}{4p}$: it still solves the unnormalized distributional smoothing equation, but has expectation $\frac{1}{4p} \ne 1$ (since $p > 1/2 \implies 4p > 2$) and right Laplace derivative $-g_{\mathrm{printed}}'(0) = \frac{1}{4p} \ne 1$.
- **Counterexample**: `Papers.arxiv_2209_08872.geomTwo_spec_printed_law_counterexample` in
  `Papers/arxiv_2209_08872/ExamplesGeometric.lean` instantiates $p = 3/4$, verifying all standing and Example 6 assumptions and proving $b(1 - u_{\mathrm{printed}}(1))\Omega(u_{\mathrm{printed}}(1)) = 1/3 \ne 1$, $\int s\,\nu_{\mathrm{printed}}(\mathrm{d}s) = 1/3 \ne 1$, right derivative $g_{\mathrm{printed}}'(0^+) = -1/3 \ne -1$, and $\nu_{\mathrm{printed}} \ne \mathrm{mandelbrotLaw}\ \kappa\ \mu\ b$.
- **Amended theorems**: `Papers.arxiv_2209_08872.geomTwo_spec_fixedPoint`,
  `Papers.arxiv_2209_08872.geomTwo_spec_nonnegLaplace`, and
  `Papers.arxiv_2209_08872.geomTwo_spec_printed_dilation` in
  `Papers/arxiv_2209_08872/ExamplesGeometric.lean`.

## Source & Attribution

- **Title**: *Explicit fixed points of the smoothing transformation*
- **Author / Creator**: Jacques Peyrière
- **Source**: [https://arxiv.org/abs/2209.08872](https://arxiv.org/abs/2209.08872) (`arXiv:2209.08872v1`, posted 2022-09-19)
- **Copyright**: Copyright © 2022 Jacques Peyrière (retained from the source preprint)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of `CC BY 4.0`, the source work is provided "as-is" without warranties of any kind, express or implied.
- **Adaptation / Modification Notice**: The Lean 4 modules in `Papers/arxiv_2209_08872/`, the umbrella module `Papers/arxiv_2209_08872.lean`, and the accompanying documentation files `README.md` constitute an AI-generated formalization adapted from `arXiv:2209.08872v1`.
- **Non-Endorsement Notice**: Nothing in this formalization implies endorsement by the original author.

## Mathematical Scope

This formalization is verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no custom axioms, no `sorry`s, and no open-conjecture hypotheses. All public
declarations live in `namespace Papers.arxiv_2209_08872`.

Every mathematical section, functional and differential equation, martingale convergence theorem
under the paper's standing moment hypotheses, and all six explicit fixed-point families of
`arXiv:2209.08872v1` are formalized on canonical measure-theoretic and probabilistic objects:

- **Distributional smoothing equation & Laplace transform** (`main.tex`, lines 41–59, 118–158):
  given a probability law $\kappa$ on $\mathbb{N}$ with $\mathbb{E}[N^2] < \infty$ and $b = \mathbb{E}[N] > 1$, together with a weight probability measure $\mu$ on $[0, \infty)$ satisfying $\int_0^\infty x\,\mu(\mathrm{d}x) = 1$ and $\int_0^\infty x^2\,\mu(\mathrm{d}x) < b$, the smoothing transformation maps a probability law $\nu$ on $[0, \infty)$ to the law of $b^{-1}\sum_{0 \le j < N} W_j Y_j$ for independent $N \sim \kappa$, $(W_j) \stackrel{\mathrm{i.i.d.}}{\sim} \mu$, and $(Y_j) \stackrel{\mathrm{i.i.d.}}{\sim} \nu$. We formalize the boundary calculus and order isomorphism of $\varphi(x) = \mathbb{E}[x^N]$ on $[0, 1]$, the zero-atom fixed-point equation $\beta = \varphi(\alpha\beta + 1 - \alpha)$ and its convexity dichotomy $\alpha b > 1$, the conditional and unconditional Laplace equations $g(t) = \varphi(u(t))$ with $u(t) = \int g(tx/b)\,\mathrm{d}\mu(x)$, initial derivatives at $0^+$, limits at $+\infty$, and Laplace determinacy on $[0, \infty)$.
- **Mandelbrot cascade martingales** (`main.tex`, lines 61–116): we construct the canonical Ulam–Harris random-branching cascade measure on `List ℕ → ℕ × (ℕ → ℝ)`, prove both the multi-index path sum and top-down branching recursion for $Y_n$, establish the martingale property, exact second-moment recurrence, uniform $L^2$-boundedness and uniform integrability under $\mathbb{E}[W^2] < b$, almost-sure and $L^2$ convergence to $Y = \mathrm{mandelbrotLimit}\ \kappa\ \mu\ b$, exact moments $\mathbb{E}[Y] = 1$ and $\mathbb{E}[Y^2] = \frac{\mathbb{E}[N(N - 1)]}{b(b - \mathbb{E}[W^2])}$, and the distributional fixed-point identity $\mathrm{smoothingTransform}\ \kappa\ \mu\ b\ (\mathrm{mandelbrotLaw}\ \kappa\ \mu\ b) = \mathrm{mandelbrotLaw}\ \kappa\ \mu\ b$. Under the paper's standing hypothesis $\mathbb{E}[W^2] < b$, we also prove the strict entropy inequality $\mathbb{E}[W \log W] < \log b$ (`Papers.arxiv_2209_08872.integral_mul_log_lt_log_of_sq_lt`) referenced in the historical remark citing Kahane–Peyrière (1976) and Liu (1997) (`main.tex`, lines 113–116).
- **Beta-power weights & implicit ODE solution** (`main.tex`, lines 160–223): for $\mu = (1 - \alpha)\delta_0 + \alpha(1 - \gamma)b^{\gamma - 1}x^{-\gamma}\mathbf{1}_{(0, b)}(x)\,\mathrm{d}x$ with $1/b < \alpha \le 1$ and $\gamma = 1 - \frac{1}{\alpha b - 1}$, we prove the moment equivalences, derive the first-order ODE $(\alpha b - 1)u'(t) = t^{-1}(\alpha\varphi(u(t)) - u(t) + 1 - \alpha)$, construct $\omega$ and $\Omega(x) = \exp\int_1^x \omega(\tau)\,\mathrm{d}\tau$, establish strict antitonicity and boundary divergence of $(1 - x)\Omega(x)$ on $(u_\infty, 1]$, prove the global implicit characterization $b(1 - u(t))\Omega(u(t)) = t$ for all $t \ge 0$, and deduce uniqueness of unit-mean fixed points on $[0, \infty)$.
- **Six explicit example families & non-injectivity** (`main.tex`, lines 224–346): we formalize all six closed-form examples (identifying every closed-form probability measure directly with $\mathrm{mandelbrotLaw}\ \kappa\ \mu\ b$ and characterizing all unit-mean fixed points), prove non-injectivity of $(N, \mu) \mapsto \nu$ via Example 4, make explicit the parameter intersections $2/3 \le p < 1$ (Example 4) and $1/2 \le p < 1$ (Example 5) imposed by $\alpha \le 1$, and document four minor algebraic/typographical statement discrepancies in `## Formalization Notes` with amended theorems and concrete counterexamples.

## Section-to-Module Mapping

All public declarations live in `namespace Papers.arxiv_2209_08872`.

| Paper section (`main.tex`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| PGF calculus & Laplace determinacy (lines 41–44, 129–158) | `Papers/arxiv_2209_08872/LaplaceTransform.lean` | `pgfOrderIso`, `hasDerivWithinAt_pgf_Iic_one`, `tendsto_pgf_quadratic_remainder_nhdsLT_one`, `nonnegLaplace`, `hasDerivWithinAt_nonnegLaplace_zero`, `tendsto_nonnegLaplace_atTop`, `eq_of_nonnegLaplace_eq` |
| Setup, zero-atom fixed point, & *"Laplace transform"* (lines 41–59, 114, 118–158) | `Papers/arxiv_2209_08872/Smoothing.lean` | `smoothingTransform`, `smoothingAuxU`, `condExp_exp_smoothingSum_given_count_weights`, `condExp_exp_smoothingSum_given_count`, `smoothingTransform_eq_self_iff_nonnegLaplace`, `exists_fixedPoint_pgf_affine_Ico_iff`, `smoothingZeroAtom`, `one_lt_measureReal_compl_zero_mul`, `integral_mul_log_lt_log_of_sq_lt` |
| *"The Mandelbrot martingales"* — cascade tree & recursion (lines 61–92) | `Papers/arxiv_2209_08872/MandelbrotTree.lean` | `mandelbrotTreeMeasure`, `mandelbrotGen`, `mandelbrotAliveWords`, `mandelbrotPathWeight`, `mandelbrotGen_eq_sum_aliveWords`, `mandelbrotGen_succ_eq_sum_aliveWords` |
| *"The Mandelbrot martingales"* — martingale & convergence (lines 74–104) | `Papers/arxiv_2209_08872/Mandelbrot.lean` | `martingale_mandelbrotGen`, `integral_mandelbrotGen_succ_sq`, `uniformIntegrable_mandelbrotGen`, `ae_tendsto_mandelbrotGen`, `tendsto_eLpNorm_two_mandelbrotGen`, `integral_mandelbrotLimit`, `integral_sq_mandelbrotLimit`, `smoothingTransform_mandelbrotLaw` |
| Weight/offspring laws & Laplace kernels (lines 160–179, 230–346) | `Papers/arxiv_2209_08872/Kernels.lean` | `betaPowerWeightMeasure`, `integral_id_betaPowerWeightMeasure_eq_one_iff`, `integral_sq_betaPowerWeightMeasure_lt_iff`, `twoPointOffspringMeasure`, `shiftedGeomOffspringMeasure`, `affineExpMeasure`, `invSqrtExpMeasure`, `integral_exp_neg_mul_erfc_sqrt_Ioi`, `invSqrtErfcMeasure` |
| *"A particular case"* — ODE & implicit equation (lines 177–223) | `Papers/arxiv_2209_08872/BetaPowerODE.lean` | `hasDerivAt_smoothingAuxU_ode`, `smoothingOmega`, `tendsto_smoothingOmega_raw_nhdsLT_one`, `omega_one_printed_counterexample`, `smoothingCapOmega`, `strictAntiOn_one_sub_mul_smoothingCapOmega`, `mul_one_sub_smoothingCapOmega_smoothingAuxU`, `eq_smoothingAuxU_iff_implicit_Ioc`, `unique_unitMean_smoothingFixedPoint_betaPower`, `eq_of_betaPower_laplace_recipe` |
| *"Examples"* — Examples 1–3 (lines 230–283) | `Papers/arxiv_2209_08872/ExamplesPolynomial.lean` | `constOffspring_gammaMeasure_eq_mandelbrotLaw`, `constOffspring_gammaPDFReal`, `zeroTwoOffspring_smoothingCapOmega`, `zeroTwoOffspring_smoothingCapOmega_printed_counterexample`, `zeroTwoOffspring_eq_mandelbrotLaw`, `oneSuccOffspring_eq_mandelbrotLaw` |
| *"Examples"* — Examples 4–6 & non-injectivity (lines 226–228, 284–346) | `Papers/arxiv_2209_08872/ExamplesGeometric.lean` | `geomZero_spec_fixedPoint`, `geomZero_mandelbrotLaw_not_injective`, `geomOne_spec_fixedPoint`, `geomTwo_spec_smoothingCapOmega_eq`, `geomTwo_spec_capOmega_printed_counterexample`, `geomTwo_spec_fixedPoint`, `geomTwo_spec_printed_dilation`, `geomTwo_spec_printed_law_counterexample` |
| Paper umbrella | `Papers/arxiv_2209_08872.lean` | Re-exports all eight modules above |

## Verification

Build and check from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2209_08872
```
