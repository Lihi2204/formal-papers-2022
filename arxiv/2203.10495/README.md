# Formalization of `arXiv:2203.10495`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 formalization of Reza Rastegar and Alexander Roitershtein, *"On a characterization of exponential and double exponential distributions"* (`arXiv:2203.10495`, submitted `2022-03-20`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following minor typographical discrepancies appear in the compiled LaTeX source `main.tex` (`arXiv:2203.10495`, submitted `2022-03-20`). Both are clarified directly in the formalized statements without weakening any mathematical claim.

### 1. Rate parameter sign in Theorem 1.1 (, `main.tex:264`)

- **Source statement**: Theorem 1.1 (, `main.tex:264`) concludes that either $P(X = 0) = 1$ or $E(X) \ne 0$ and
  $$X \cdot \operatorname{sign}(E(X)) \sim \mathcal{E}(\lambda) \quad \text{with } \lambda = 1 / E(X).$$
- **Note**: The exponential distribution $\mathcal{E}(\lambda)$ is parameterized by a strictly positive rate $\lambda > 0$ (`main.tex:236`). When $E(X) < 0$, we have $\operatorname{sign}(E(X)) = -1$, so $Y = X \cdot \operatorname{sign}(E(X)) = -X$ has strictly positive expectation $E(Y) = -E(X) = \lvert E(X) \rvert > 0$, whereas $1 / E(X) < 0$. Indeed, Section 2 (`main.tex:352`) explicitly reduces the case $E(X) < 0$ to $E(-X) > 0$ by switching from $X$ to $-X$, which corresponds to rate $\lambda = 1 / E(-X) = 1 / \lvert E(X) \rvert = 1 / E(X \cdot \operatorname{sign}(E(X))) > 0$.
- **Concrete counterexample to literal $\lambda = 1 / E(X)$**: Take $X = -Z$ with $Z \sim \mathcal{E}(1)$ (`expMeasure 1`). Then $E(X) = -1 < 0$, $\operatorname{sign}(E(X)) = -1$, and $X \cdot \operatorname{sign}(E(X)) = Z \sim \mathcal{E}(1)$ has positive rate $\lambda = 1 = 1 / \lvert E(X) \rvert$, whereas literal $1 / E(X) = -1 < 0$ is not a valid exponential rate parameter.
- **Formalization**: `Papers.arxiv_2203_10495.exponential_characterization` (`Papers/arxiv_2203_10495/ExponentialCharacterization.lean`) states the rate as `|∫ ω, X ω ∂P|⁻¹` (equivalently `(∫ ω, X ω * Real.sign (∫ ω', X ω' ∂P) ∂P)⁻¹ > 0`), matching Section 2 (`main.tex:352`) in both signs of $E(X)$.

### 2. Phase function $\rho(t)$ vs. complex exponential $e^{i\rho(t)}$ (`main.tex:309`)

- **Source statement**: After writing $\varphi(t) = \frac{1}{2}(1 + e^{i\rho(t)})$ with an odd real-valued function $\rho : \mathbb{R} \to \mathbb{R}$ (`main.tex:308`), Section 1 (`main.tex:309`) refers to *"linear fractional $\rho(t) = \frac{\lambda - ti}{\lambda + ti}$, $\rho(t) = \frac{\lambda + ti}{\lambda - ti}$ which correspond to, respectively, $X \in \mathcal{E}(\lambda)$ and $-X \in \mathcal{E}(\lambda)$."*
- **Note**: The rational expressions $\frac{\lambda + ti}{\lambda - ti}$ and $\frac{\lambda - ti}{\lambda + ti}$ take complex values on the unit circle (not real values $\rho(t) \in \mathbb{R}$), and equal $e^{i\rho(t)}$ rather than $\rho(t)$:
  $$\frac{1 + \frac{\lambda + ti}{\lambda - ti}}{2} = \frac{\lambda}{\lambda - ti} = \mathbb{E}[e^{itX}] \quad (X \sim \mathcal{E}(\lambda)), \qquad \frac{1 + \frac{\lambda - ti}{\lambda + ti}}{2} = \frac{\lambda}{\lambda + ti} = \mathbb{E}[e^{-itX}].$$
  The corresponding real-valued odd phase functions $\rho : \mathbb{R} \to \mathbb{R}$ are $\rho(t) = \pm 2 \arctan(t / \lambda)$.
- **Concrete counterexample to literal $\rho(t) = \frac{\lambda + ti}{\lambda - ti}$**: For $\lambda = 1$ and $t = 1$, $\frac{1 + i}{1 - i} = i \notin \mathbb{R}$, and $\frac{1}{2}(1 + e^{i \cdot i}) = \frac{1 + e^{-1}}{2} \ne \frac{1}{1 - i} = \frac{1 + i}{2}$. By contrast, $\rho(1) = 2 \arctan(1) = \pi / 2 \in \mathbb{R}$ gives $\frac{1}{2}(1 + e^{i\pi/2}) = \frac{1 + i}{2} = \frac{1}{1 - i}$.
- **Formalization**: `Papers.arxiv_2203_10495.exp_and_neg_exp_phase_formula` (`Papers/arxiv_2203_10495/ExponentialCharacterization.lean`) and `Complex.half_one_add_exp_I_mul_two_arctan` (`PaperLib/Probability/CharacteristicMoments/CircleLift.lean`) formalize the real odd phases $\rho(t) = \pm 2 \arctan(t / \lambda)$ and prove $\frac{1}{2}(1 + e^{i\rho(t)}) = \frac{\lambda}{\lambda \mp it}$.

## Source & Attribution

- **Title**: *On a characterization of exponential and double exponential distributions*
- **Author(s)**: Reza Rastegar, Alex Roitershtein
- **Copyright**: Copyright © 2022 Reza Rastegar, Alex Roitershtein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10495 (`arXiv:2203.10495v1`); arXiv math.PR (2022), submitted `2022-03-20`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or `sorry`s, stated directly on canonical `ProbabilityTheory.expMeasure`, `TauCeti.Probability.laplaceMeasure`, and `MeasureTheory.charFun`:

1. **Exponential characterization (Theorem 1.1, )**: For $n \ge 2$ and distinct nonzero real coefficients $\mu_0, \dots, \mu_{n-1}$ satisfying the weight non-degeneracy condition `NonDegenerateWeights μ`, any measurable real random variable $X$ whose characteristic function $\varphi(t) = \mathbb{E}[e^{itX}]$ is $C^\infty$ at $0$ and solves
   $$\prod_{k=0}^{n-1} \varphi(\mu_k t) = \sum_{k=0}^{n-1} \theta_k \varphi(\mu_k t), \qquad \theta_k = \prod_{j \ne k} \frac{\mu_k}{\mu_k - \mu_j},$$
   satisfies either $X = 0$ almost surely or $\mathbb{E}[X] \ne 0$ and $X \cdot \operatorname{sign}(\mathbb{E}[X]) \sim \operatorname{Exp}(1 / \lvert\mathbb{E}[X]\rvert)$.
2. **Laplace / double exponential characterization (Theorem 1.2, )**: For $n \ge 2$ and distinct strictly positive coefficients $\mu_0, \dots, \mu_{n-1} > 0$, any measurable real random variable $X$ whose characteristic function $\varphi$ is $C^\infty$ at $0$ and solves the functional equation with Laplace weights $\theta_k = \prod_{j \ne k} \mu_k^2 / (\mu_k^2 - \mu_j^2)$ satisfies either $X = 0$ almost surely or $X$ has a centered Laplace distribution (`isLaplaceLaw P X`).
3. **Symmetric $n = 2$ analysis (`\eqref{phisa}`) & Conjecture**: Complete phase characterization $\varphi(t) = \frac{1}{2}(1 + e^{i\rho(t)})$ with $\rho$ continuous and odd for $\varphi(t)\varphi(-t) = \frac{1}{2}(\varphi(t)+\varphi(-t))$, explicit exponential phases $\rho(t) = \pm 2\arctan(t/\lambda)$, counterexample via a fair Bernoulli variable at $n = 2$, and formal statement of `DropNonDegenerateWeightsConjecture` for $n \ge 3$.

## Module & Theorem Map

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2203_10495`) | Module |
|:--- |:--- |:--- |
| Exponential & Laplace laws, tail mixture (Sec. 1) | `isExponentialLaw`, `isLaplaceLaw`, `isLaplaceLaw_iff_tail` | `Papers/arxiv_2203_10495/Defs.lean` |
| Weights `\eqref{theta}`, simplex `\eqref{wi}`, condition `\eqref{core}` | `expWeight`, `laplaceWeight`, `indexSimplex`, `NonDegenerateWeights` | `Papers/arxiv_2203_10495/Defs.lean` |
| Forward partial-fraction & characteristic-function identities | `prod_inv_one_sub_mul_eq_sum_expWeight`, `charFun_expMeasure_prod_eq_sum`, `charFun_laplaceMeasure_prod_eq_sum`, `charFun_weightedSum_eq_prod` | `Papers/arxiv_2203_10495/Defs.lean` |
| Section 1 Conjecture (`n ≥ 3`) | `DropNonDegenerateWeightsConjecture` | `Papers/arxiv_2203_10495/Defs.lean` |
| Higher-derivative recurrence `\eqref{ida}` (Sec. 2) | `iteratedDeriv_eq_of_functional_eq_step`, `forall_iteratedDeriv_eq_of_first_deriv_eq`, `forall_iteratedDeriv_eq_of_second_deriv_eq` | `Papers/arxiv_2203_10495/DerivativeRecurrence.lean` |
| **Lemma 2.1** & Laplace moment inequalities | `lemma_2_1`, `nonDegenerateWeights_of_pos`, `sum_laplaceWeight_mul_odd_pow_ne_sum_odd_pow`, `sum_laplaceWeight_mul_even_pow_ne_sum_even_pow` | `Papers/arxiv_2203_10495/WeightMoments.lean` |
| **Theorem 1.1** | `exponential_characterization`, `exponential_characterization_of_iid` | `Papers/arxiv_2203_10495/ExponentialCharacterization.lean` |
| Symmetric `n = 2` equation `\eqref{phisa}` & Bernoulli example | `symm_charFun_eq_iff_odd_phase`, `exp_and_neg_exp_phase_formula`, `bernoulli_half_satisfies_symm_eq`, `not_dropNonDegenerateWeights_at_two` | `Papers/arxiv_2203_10495/ExponentialCharacterization.lean` |
| **Theorem 1.2** | `laplace_characterization`, `laplace_characterization_of_iid` | `Papers/arxiv_2203_10495/LaplaceCharacterization.lean` |

## Reusable Library Modules

Two general, paper-independent probability modules were added:

- `PaperLib/Probability/CharacteristicMoments/Basic.lean`: finite moments of all orders from $C^\infty$ regularity of `MeasureTheory.charFun` at $0$, exponential integrability from geometric factorial moment bounds, uniqueness of finite Borel measures on $\mathbb{R}$ from derivatives of `charFun` at $0$, and Dirac-at-$0$ collapse when $\varphi''(0) = 0$.
- `PaperLib/Probability/CharacteristicMoments/CircleLift.lean`: unique continuous and odd real phase lifts for normalized Hermitian maps $\mathbb{R} \to \mathbb{S}^1$ and solution of $\varphi(t)\varphi(-t) = \frac{1}{2}(\varphi(t)+\varphi(-t))$.

## Notes on Formalization Notes

Two minor typographical discrepancies in `main.tex` (`arXiv:2203.10495`, submitted `2022-03-20`) are documented with concrete counterexamples in `## Formalization Notes`.
