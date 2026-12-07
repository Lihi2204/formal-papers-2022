# A Product Integration Rule on Equispaced Nodes for Highly Oscillating Integrals (`arXiv:2207.08881v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luisa Fermo, Domenico Mezzanotte, and Donatella Occorsio, *"A product integration rule on equispaced nodes for highly oscillating integrals"* (`arXiv:2207.08881v1`, `math.NA`, submitted 2022-07-18; compiled source `FMO2022_2.tex`).

## Scope

Every compiled mathematical definition, algebraic identity, intermediate lemma, theorem, and error estimate in Sections 1–5 of `arXiv:2207.08881v1` is formalized in `Papers.arxiv_2207_08881` with zero `sorry`s on canonical shared `Mathlib` and `PaperLib` carriers:

- `PaperLib.Analysis.Approximation.DitzianTotikBernstein`: Ditzian–Totik step weights $\varphi_{a, b}(x) = \sqrt{(x - a)(b - x)}$, uniform supremum norm $\|f\|_{C([a, b])}$, weighted Sobolev spaces $W_r([a, b])$ ($r \ge 1$) with vector-space closure, $C^r([a, b])$ embedding, and non-constant endpoint-singular witness $f(x) = \sqrt{x - a} \in W_1([a, b]) \setminus C^1([a, b])$, plus iterated Bernstein Boolean sums $B_{m, \ell}^{[a, b]} = I - (I - B_m^{[a, b]})^\ell$, collocation matrix $A$, Boolean sum matrix $C_{m, \ell}$, dyadic recurrences (Equations (2.3)–(2.5)), row-sum stability $\sum_j |C_{m, \ell}(i, j)| \le 2^\ell - 1$, and exact quadratic saturation on $[0, 1]$.
- `PaperLib.Analysis.Approximation.IteratedBernsteinConvergence`: remainder-power identity $I - B_{m, \ell}^{[a, b]} = (I - B_m^{[a, b]})^\ell$, truncated Neumann series $C_{m, \ell} = \sum_{s = 0}^{\ell - 1} (I - A)^s$, affine polynomial reproduction, quadratic rate base case, saturation and $m = 0$ sharpness counterexamples, and exact affine pullback invariance of $W_r([a, b])$ and $B_{m, \ell}^{[a, b]}$.
- `Papers.arxiv_2207_08881.Defs` and `Papers.arxiv_2207_08881.ProductRule`: Euler split of the complex oscillatory integral (Equations (1.1) and (3.1)), iterated Bernstein basis expansion and dyadic recurrences (Equations (2.3)–(2.5)), matrix $\ell^\infty$ operator-norm bound $\|C_{m, \ell}\|_\infty \le 2^\ell - 1$, modified-moment representation (Equation (3.3)), **Theorem 3.1 stability bound** (Equation (3.4)), semi-discrete remainder reduction, composite subinterval decomposition (Equation (3.6)), total error propagation bounds, and empirical difference triangle inequality (Section 4).
- `Papers.arxiv_2207_08881.BernsteinStirling` and `Papers.arxiv_2207_08881.GaussError`: oscillatory kernel higher-derivative bound and binomial-frequency identity, exact interior Bernstein basis maximum $\|\bar{p}_{m, i}\|_{C([-a, a])} = \binom{m}{i}(i / m)^i ((m - i) / m)^{m - i}$, non-asymptotic Stirling bound $\bar{p}_{m, i}(x) \le \sqrt{m / i}$, degree-$(2m - 1)$ exactness of the symmetric $m$-point Gauss–Legendre rule on $[-1, 1]$, and **Theorem 3.2** subinterval Gauss–Legendre error bounds (`abs_subintervalGaussError_le`, `theorem32_subintervalGaussError`, `abs_subintervalGaussError_all_le`, `abs_subintervalGaussError_le_factorial`).
- `Papers.arxiv_2207_08881.Convergence` and `Papers.arxiv_2207_08881.WitnessesAndErrata`: **Theorem 3.1 (Equation (3.5))** Sobolev remainder convergence, the **Section 3.1 combined discrete product-rule error estimate**, uniform convergence as $m \to \infty$, regularity proofs for both Section 4 test integrands $f_1(x) = \tanh(x + 1)$ and $f_2(x) = |x + 1|^{9 / 2}$, and totalization-free counterexamples for the formalization notes documented in `## Formalization Notes`.

Section 4 (`Table 1`, `FMO2022_2.tex:266–333`) reports floating-point numerical quadrature experiments without additional theorem statements; its empirical error quantity $e_{m, \ell}^\omega(f, y)$ and benchmark integrands $f_1(x) = \tanh(x + 1)$ and $f_2(x) = |x + 1|^{9 / 2}$ are formalized in `Defs`, `ProductRule`, and `WitnessesAndErrata`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2207_08881.Defs` | Oscillatory kernels, integrals, iterated Bernstein basis and dyadic recurrences, product rules, modified moments, frequency-adapted subintervals, and symmetric Gauss–Legendre quadrature |
| `Papers.arxiv_2207_08881.ProductRule` | Euler decomposition, matrix $\ell^\infty$ norm bound, Theorem 3.1 stability, moment decomposition, and error propagation |
| `Papers.arxiv_2207_08881.BernsteinStirling` | Kernel derivative bounds, binomial identity, exact Bernstein suprema, Stirling bound, and Gauss–Legendre polynomial exactness |
| `Papers.arxiv_2207_08881.GaussError` | Taylor remainder reduction and Theorem 3.2 subinterval Gauss–Legendre error bounds |
| `Papers.arxiv_2207_08881.Convergence` | Theorem 3.1 Sobolev remainder rate, Section 3.1 combined discrete error bound, and uniform convergence on $[-a, a]$ |
| `Papers.arxiv_2207_08881.WitnessesAndErrata` | Section 4 test integrands ($\tanh(x + 1)$ and $|x + 1|^{9 / 2}$), endpoint-singular witness ($\sqrt{x + 1}$), and formal counterexamples |

## Formalization Notes

The notes below record the mathematical discrepancies and explicit implicit-domain guards in the compiled source `FMO2022_2.tex` of Luisa Fermo, Domenico Mezzanotte, and Donatella Occorsio, *"A product integration rule on equispaced nodes for highly oscillating integrals"* (`arXiv:2207.08881v1`, `math.NA`, 2022-07-18), together with their formal counterexamples and repairs in `Papers.arxiv_2207_08881`.

### 1. Basis Index $i = 0$ in Theorem 3.2 (`FMO2022_2.tex:250`)

- **Compiled statement (`FMO2022_2.tex:249–253`)**:
  > Fixed $y \in [-a, a]$, for any $1 \le h \le N$ and $0 \le i \le m$, we get
  > $$|\varepsilon_m^{i, h}(y)| \le \frac{\mathcal{C}}{\sqrt{2\pi i}}\left(\frac{a}{N}\right)^m \left(m^{\frac{1}{2m}} \cdot \frac{m + \omega}{2m - 1}\right)^m, \quad \mathcal{C} \ne \mathcal{C}(m, f).$$
- **Note**: At $i = 0$, the denominator $\sqrt{2\pi i} = 0$ vanishes so $\mathcal{C} / \sqrt{2\pi i}$ is undefined in $\mathbb{R}$ for every $\mathcal{C} > 0$, whereas $\varepsilon_m^{0, h}(y)$ need not vanish (note that the proof in `FMO2022_2.tex:356` restricts to $1 \le i \le m - 1$ when invoking Stirling's formula $\|\bar{p}_{m, i}\| \sim \sqrt{m / (2\pi i)}$).
- **Formal counterexample & repair**:
  - `Papers.arxiv_2207_08881.theorem32_zero_index_counterexample` (`WitnessesAndErrata.lean`): for $a = 1 > 0$, $\omega = \pi / 2 \ge 0$ ($N = 1$), $m = 1$, $i = 0$, $h = 0$ ($h + 1 = 1$), $y = 0 \in [-1, 1]$, and $\kappa = \sin$, proves $|\varepsilon_1^{0, 1}(0)| = 4 / \pi^2 > 0$ while $\sqrt{2\pi \cdot 0} = 0$ admits no real quotient $q$ with $q \sqrt{2\pi \cdot 0} = \mathcal{C}$ for any $\mathcal{C} > 0$.
  - `Papers.arxiv_2207_08881.abs_subintervalGaussError_le` and `Papers.arxiv_2207_08881.theorem32_subintervalGaussError` (`GaussError.lean`) prove the $1 / \sqrt{2\pi i}$ bound for all $1 \le i \le m$, while `Papers.arxiv_2207_08881.abs_subintervalGaussError_all_le` and `Papers.arxiv_2207_08881.abs_subintervalGaussError_le_factorial` prove uniform bounds valid across every $0 \le i \le m$ (including $i = 0$).

### 2. Kernel Argument in Equation (3.7) (`FMO2022_2.tex:257`)

- **Compiled statement (`FMO2022_2.tex:255–258`)**:
  > Hence, by replacing the approximation (3.6) into (3.3), we have the following product integration rule
  > $$\widetilde{\mathcal{I}}_{m, \ell}^\omega(f, y) = \frac{a}{N}\sum_{j = 0}^m f(t_j)\sum_{i = 0}^m c_{i, j}^{(m, \ell)} \left(\sum_{h = 1}^N \sum_{k = 1}^m \lambda_k \bar{p}_{m, i}\left(\gamma_h^{-1}(z_k)\right) \kappa\left(\omega\left(\gamma_h^{-1}(y - z_k)\right)\right)\right).$$
- **Note**: Substituting Equation (3.6) (`FMO2022_2.tex:246`), which has $\kappa(\omega(y - \gamma_h^{-1}(z_k)))$, into Equation (3.3) (`FMO2022_2.tex:216`) produces $\kappa(\omega(y - \gamma_h^{-1}(z_k)))$ rather than $\kappa(\omega(\gamma_h^{-1}(y - z_k)))$.
- **Formal counterexample & repair**:
  - `Papers.arxiv_2207_08881.formula_prodotto_kernel_arg_counterexample` (`WitnessesAndErrata.lean`): for $a = 1 > 0$, $\omega = 2\pi \ge 0$ ($N = 3$), $m = 1$, $\ell = 1$, $f(x) = (x + 1) / 2 \in W_1([-1, 1])$, $y = 0 \in [-1, 1]$, and $\kappa = \sin$, proves both the pointwise kernel sign reversal at $(h, z_k) = (0, 0)$ ($-\sqrt{3} / 2$ vs. $+\sqrt{3} / 2$) and the assembled quadrature rule discrepancy ($+2\sqrt{3} / 9$ vs. $-2\sqrt{3} / 9$).
  - `Papers.arxiv_2207_08881.discreteProductRule` (`Defs.lean`) uses the consistent kernel evaluation $\kappa(\omega(y - \gamma_h^{-1}(z_k)))$ obtained by substituting Equation (3.6) into Equation (3.3), under which all error propagation and convergence bounds hold.

### 3. Implicit Domain Hypotheses $m \ge 1$ and $\omega \ge 0$ (`FMO2022_2.tex:165, 227–263, 350, 362`)

- **Note**: The source text leaves two standard domain restrictions implicit in Theorems 3.1–3.2 and Section 3.1:
  - **$m \ge 1$**: In Theorem 3.1 (`FMO2022_2.tex:228–230`), the denominator $(\sqrt{m})^r$ ($r > 0$) and grid nodes $t_k = -a + k \frac{2a}{m}$ (`FMO2022_2.tex:165`) require $m \ge 1$ (indeed, `Approximation.not_iteratedBernsteinOp_bound_at_zero_degree` in `PaperLib` shows the Sobolev rate fails at $m = 0$). In Theorem 3.2 and Section 3.1 (`FMO2022_2.tex:246–263, 350`), $m$-point Gauss–Legendre quadrature $\{z_k\}_{k = 1}^m$, the exponent $\frac{1}{2m}$, and the positive denominator $2m - 1$ likewise require $m \ge 1$. Moreover, `Papers.arxiv_2207_08881.discreteProductRule_error_sobolev` proves the Section 3.1 combined estimate (`FMO2022_2.tex:262`) for every $m \ge 1$, strengthening the asymptotic $m > m_0$ phrasing in `FMO2022_2.tex:261`.
  - **$\omega \ge 0$**: In Section 3.1 (`FMO2022_2.tex:236`), the subinterval count $N = \lfloor \omega a / \pi \rfloor + 1$ with partition $\bigcup_{h = 1}^N [x_{h - 1}, x_h]$ and the derivative bound $\|\kappa_y^{(r)}(\omega(\gamma_h^{-1}))\| \le (\omega a / N)^r$ (`FMO2022_2.tex:362`) require $\omega \ge 0$ (so that $N \ge 1$, $m + \omega \ge 0$, and $(\omega a / N)^r \ge 0$). Accordingly, `theorem32_subintervalGaussError` (`GaussError.lean`) and the Section 3.1 discrete convergence results (`Convergence.lean`) include explicit `1 ≤ m` and `0 ≤ ω` hypotheses.

## Source & Attribution

- **Title**: *A product integration rule on equispaced nodes for highly oscillating integrals*
- **Author(s)**: Luisa Fermo, Domenico Mezzanotte, Donatella Occorsio
- **Copyright**: Copyright © 2022 Luisa Fermo, Domenico Mezzanotte, Donatella Occorsio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.08881 (`arXiv:2207.08881v1`, `math.NA`, 2022-07-18)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
