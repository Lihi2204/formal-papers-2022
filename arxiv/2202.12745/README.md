# Delta Family Approach for Stochastic Control Problems of Utility Maximization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical derivations, operator identities, closed-form optimal feedback controls, complementarity projections, and backward Galerkin time-stepping algorithms in:

> Jingtang Ma, Zhengyang Lu, and Zhenyu Cui, *Delta family approach for the stochastic control problems of utility maximization*, `arXiv:2202.12745v1` (2022).

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in `Cui-Ma-HJB-ver8.1.tex` (`arXiv:2202.12745v1`) during formalization in Lean 4.

### 1. Omitted Leading Minus Signs and Swapped Cross-Derivatives in the SLV Optimal Strategy (Section 3.3, Equation (3.36))

- **Source location**: `Cui-Ma-HJB-ver8.1.tex`, lines 936–940 (Equation (3.36)).
- **Note**: Differentiating the SLV infinitesimal generator $\mathcal{L}^\pi[f]$ from the display following Equation (3.24) (lines 873–877) with respect to $\pi$ gives
  $$\frac{\partial \mathcal{L}^\pi[f]}{\partial \pi} = \left(\frac{\omega(s,v)}{s} - r\right) x f_x + \frac{\eta^2(v)\Gamma^2(s)}{s^2} x^2 f_{xx} \pi + \eta^2(v)\Gamma^2(s)\frac{x}{s} f_{xs} + \zeta(v)\eta(v)\Gamma(s)\rho \frac{x}{s} f_{xv} = 0,$$
  whose unique root (for $x, s, \eta(v), \Gamma(s), f_{xx} \neq 0$) is
  $$\pi^* = -\frac{(\omega(s,v) - r s) s f_x}{\eta^2(v)\Gamma^2(s) x f_{xx}} - \frac{s f_{xs}}{x f_{xx}} - \frac{\zeta(v)\rho s f_{xv}}{\eta(v)\Gamma(s) x f_{xx}}.$$
  In Equation (3.36), the three leading minus signs are omitted (compare Equation (3.10) and the unnumbered strategy display in Section 3.2, which include the minus signs), and the partial derivatives $f_{xs}$ and $f_{xv}$ are swapped between the second and third terms (matching $\frac{\zeta(v)\rho s}{\eta(v)\Gamma(s) x f_{xx}}$ with $f_{xs}$ and $\frac{s}{x f_{xx}}$ with $f_{xv}$). When the value function is strictly concave in wealth ($f_{xx} < 0$), $f_{xs} = f_{xv} = 0$, and the risky asset carries a positive excess return ($\omega(s,v) - r s > 0$) with marginal utility $f_x > 0$, the sign-omitted formula yields a negative risky weight and strictly underperforms the true maximizer.
- **Formalization & Counterexample**: In `Papers/arxiv_2202_12745/SLVOptimalStopping.lean`, `slvOptimalStrategy` implements the sign-corrected and derivative-aligned formula and `slvGeneratorCorr_le_optimal` proves that it globally maximizes $\mathcal{L}^\pi[f]$ whenever $f_{xx} < 0$. The theorem `slvUncorrectedStrategy_lt_optimal_val` proves under all standing assumptions that the sign-omitted expression `slvUncorrectedStrategy` attains a strictly smaller generator value than `slvOptimalStrategy`.

### 2. Coordinate Notation and Branch Typographical Slips in Algorithms 3 and 5

- **Source location**: `Cui-Ma-HJB-ver8.1.tex`, Algorithm 3 (lines 515–527, Equations (3.11)–(3.12)) and Algorithm 5 (lines 979, 991, 996, Equations (3.38)–(3.39)).
- **Note**:
  1. In Algorithm 3 (following Equation (3.11), and in Equation (3.12)), the inverse rescaling maps $\hat{x}, \hat{v}$ from $[-1, 1]$ to $[x_{\min}, x_{\max}] \times [v_{\min}, v_{\max}]$ appear in place of the forward rescaling maps $\tilde{x}, \tilde{v}$ to $[-1, 1]$ defined in Equations (3.5)–(3.8) (and used in Equation (3.10)), and Equation (3.12) evaluates $g_{m_1}^{(1)}(\hat{x}(y_1))$ instead of $g_{m_1}^{(1)}(y_1)$ (cf. Equation (3.11)).
  2. In Algorithm 5 line 3 (line 979), the first branch writes $(0, \widetilde{V}^n(\mathbf{v}) - h\psi^n(\mathbf{v}))$ instead of $(0, \widetilde{V}^n(\mathbf{v}) - h\psi^{n+1}(\mathbf{v}))$ as derived in Equation (3.35) (line 906); since $\psi^n(\mathbf{v}) = 0$ in that branch, $\widetilde{V}^n(\mathbf{v}) - h\psi^n(\mathbf{v})$ simplifies to $\widetilde{V}^n(\mathbf{v})$ rather than $\widetilde{V}^n(\mathbf{v}) - h\psi^{n+1}(\mathbf{v})$ when $\psi^{n+1}(\mathbf{v}) \neq 0$.
  3. In Algorithm 5 Equation (3.39) (line 991), the terminal payoff inside the integral is written $U(\hat{v}_0(y_0))$ rather than $G(\hat{v}_0(y_0)) = U(\hat{v}_0(y_0) - L)$ from Equation (3.24) (line 880).
- **Formalization**: `HestonControl.lean` (`hestonBasisOptimalStrategy`, `hestonTerminalCoeffs`) and `SLVOptimalStopping.lean` (`operatorSplittingStep`, `operatorSplittingStep_isComplementaritySolution`, `operatorSplittingStep_unique`, `slvStoppingTerminalCoeffs`, `slvStoppingSingleStep`, `slvStoppingBackwardCoeffs`) formalize the consistent rescaled maps, exact linear complementarity projection, terminal payoff $G(v_0)$, and full backward recursion.

### 3. Risk-Free Drift, Variance Diffusion, Step-Size, and Parameter Repairs

- **Source location**: `Cui-Ma-HJB-ver8.1.tex`, Equations (3.3)–(3.4) (lines 460–467), Section 3.2 generator display (lines 636–640), Section 3.3 generator display following Equation (3.24) (lines 873–877), Example 3.3 (lines 944–951), and Algorithm 5 Equation (3.38) (lines 966–970).
- **Note**:
  1. **Variance diffusion term after Equation (3.24)**: Applying Itô's lemma to $d\mathcal{V}_t = \beta(\mathcal{V}_t)dt + \zeta(\mathcal{V}_t)dW_t^2$ yields $\frac{1}{2}\zeta^2(v) f_{vv}$ (matching $\frac{1}{2}\sigma^2 v f_{vv}$ in the Heston model when $\zeta(v) = \sigma\sqrt{v}$), whereas the displayed generator following Equation (3.24) omits the exponent and prints $\frac{1}{2}\zeta(v) f_{vv}$. In `SLVOptimalStopping.lean`, `slvGenerator` and `slvGeneratorCorr` use `(1 / 2) * m.zeta v ^ 2 * fvv`; `slvGeneratorCorr_sub_uncorrected` records the exact algebraic difference `(1 / 2) * m.zeta v * (m.zeta v - 1) * fvv` from the literal preprint display, and `slvGeneratorCorr_heston_zeta_sq` verifies consistency with the Heston generator.
  2. **Risk-free wealth drift term in Equations (3.3)–(3.4) and Section 3.2**: Substituting $dS_t / S_t = (r + \lambda\mathcal{V}_t)dt + \sqrt{\mathcal{V}_t}dW_t^1$ into $\pi_t dS_t/S_t + (1 - \pi_t)r\,dt$ gives drift $(r + \lambda\pi_t\mathcal{V}_t)dt$ (likewise Equation (3.15) writes $dX_t = X_t[r\,dt + \lambda\pi_t\mathcal{V}_t\,dt + \dots]$), whereas Equations (3.3)–(3.4) and the Section 3.2 generator display omit $r\,dt$ and $r x f_x$. In `HestonControl.lean` and `ReinsuranceRoughHeston.lean`, `hestonGenerator` and `hestonReinsuranceGenerator` restore the `r * x * fx` drift term, while `heston_wealth_drift_identity`, `hestonGenerator_sub_uncorrected`, and `hestonReinsuranceGenerator_sub_uncorrected` document the derivation and literal preprint difference `r * x * fx`.
  3. **Time-step factor $h$ in Algorithm 5 (Equation (3.38))**: The prediction step Equation (3.38) writes $\psi_{\mathbf{m}}^{n+1}$ without a leading step-size factor $h$, whereas the operator-splitting equation (3.32) has $h(\mathcal{L}^\pi[V^{n+1}] + \psi^{n+1})$ so that the continuation branch $\widetilde{V}^n - h\psi^{n+1}$ cancels the slack term. In `SLVOptimalStopping.lean`, `slvStoppingPredictStep` uses `h * psiNext m`, `slvStoppingPredictStep_sub_uncorrected` records the discrepancy `(h - 1) * psiNext m`, and `slvStoppingPredict_splitting_cancel` verifies the continuation-branch cancellation with `operatorSplittingStep`.
  4. **Unspecified market price of risk $\lambda$ in Example 3.3**: For the $4/2$ and $\alpha$-Hypergeometric models, Example 3.3 specifies $\rho, \sigma, \kappa, \theta, r, T, a, b, \gamma, L$ without assigning a numerical value to $\lambda$. Accordingly, `example3FourTwoModel` and `example3AlphaHyperModel` (`SLVOptimalStopping.lean`) are parameterized by `(lam : ℝ)`, while `example3HestonModel` inherits $\lambda = 0.5$ from Example 3.1.

## Source & Attribution

- **Title**: *Delta family approach for the stochastic control problems of utility maximization*
- **Author(s)**: Jingtang Ma, Zhengyang Lu, Zhenyu Cui
- **Copyright**: Copyright © 2022 Jingtang Ma, Zhengyang Lu, Zhenyu Cui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.12745 (`arXiv:2202.12745v1`); arXiv q-fin.MF (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2202_12745/DensityExpansion.lean` | Section 2.1 | Schwartz distributional Dirac-delta sifting and completeness (`Distribution.delta`, `Distribution.ofFun` on test functions `𝓓(Ω, ℝ)`), transition density sifting (`MeasureTheory.HasPDF`), $L^2(\mu)$ Parseval completeness expansions (`HilbertBasis`), Legendre/Hermite/Laguerre normalizations, and $d$-dimensional tensor-product basis expansions (`MeasureTheory.Measure.pi`). |
| `Papers/arxiv_2202_12745/DynamicProgrammingScheme.lean` | Section 2.2 | SDE-derived 1D and multi-D Dynkin formulas (`IsItoProcess`, `IsFilteredIndepPreBrownian`) via $C^2$ Itô calculus, Dynkin generator expansion of conditional expectations, $O(h^2)$ first-order time-stepping error bounds, and 1D / multi-D Galerkin backward recursions (Algorithms 1 and 2) with orthogonality projection and Parseval identities. |
| `Papers/arxiv_2202_12745/HestonControl.lean` | Section 3.1 | Affine interval rescaling $[-1, 1] \leftrightarrow [x_{\min}, x_{\max}]$, Heston wealth drift identity and infinitesimal generator, exact quadratic maximization for the optimal investment strategy $\pi^*$, Algorithm 3, and Example 3.1 power-utility parameter checks. |
| `Papers/arxiv_2202_12745/ReinsuranceRoughHeston.lean` | Section 3.2 | Deterministic shift $D(t)$ reducing the insurer's wealth SDE to homogeneous form, Heston reinsurance-investment generator and quadratic maximization for $(q^*, \pi^*)$, Laplace integral representation $K(t) = \int_0^\infty e^{-\gamma t}\zeta(d\gamma)$ of the rough Heston kernel (`Real.Gamma`), multi-factor Markovian lift, Algorithm 4, and Example 3.2 parameter checks. |
| `Papers/arxiv_2202_12745/SLVOptimalStopping.lean` | Section 3.3 | General stochastic local volatility (SLV) specification with Heston, $4/2$, and $\alpha$-Hypergeometric instances (Remark 3.1), sign-corrected optimal control $\pi^*$, existence and uniqueness of the operator-splitting linear complementarity projection, full multi-step backward Algorithm 5 recursion (`slvStoppingBackwardCoeffs`) with terminal conditions $V^N, \psi^N = 0$, and Example 3.3 parameter specifications. |

## Scope

- All declarations are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- Distributional Dirac delta sifting identities and completeness expansions (Lemmas 2.1–2.2 and Equations (2.1)–(2.5)) are formalized both directly via Schwartz distributions (`Distribution.delta`, `Distribution.ofFun` tested against `𝓓(Ω, ℝ)` without requiring $L^2$ square-integrability) and in $L^2(\mu)$ via Radon–Nikodym densities (`MeasureTheory.HasPDF`) and `HilbertBasis` of `MeasureTheory.Lp ℝ 2 μ`.
- Dynkin's infinitesimal generator formula for conditional expectations is derived directly from continuous 1D and multi-dimensional Brownian Itô SDEs (`IsItoProcess` and `IsFilteredIndepPreBrownian`) via PaperLib's $C^2$ Itô formulas (`itoProcess_dynkin_formula`, `multiItoProcess_dynkin_formula`), discharging the generator expansion hypotheses in `itoProcess_dynkin_expectation_expansion` and `multiItoProcess_dynkin_expectation_expansion`. Numerical simulation plots and CPU-time benchmark tables in Figures 1–3 and Table 1 are outside the formal theorem scope.
- Mathematical and typographical discrepancies identified in `arXiv:2202.12745v1` (including Equation (3.36), Equations (3.3)–(3.4), Section 3.2–3.3 generators, and Algorithms 3 and 5) are repaired with compiling discrepancy/counterexample theorems and documented in `## Formalization Notes`.
