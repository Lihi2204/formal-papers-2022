# Information Geometry of Risks and Returns (`arXiv:2206.08753v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Information Geometry of Risks and Returns*
- **Author(s)**: Andrei N. Soklakov
- **Copyright**: Copyright © 2022 Andrei N. Soklakov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.08753 (`arXiv:2206.08753v3`); *Risk*, June (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, geometric identities, and variational optimization results of Andrei N. Soklakov, *Information Geometry of Risks and Returns* (`arXiv:2206.08753v3`), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All measure-theoretic, probabilistic, and information-geometric objects are stated on `Mathlib`, `TauCeti`, and `PaperLib` carriers (`MeasureTheory.Measure`, `MeasureTheory.Measure.rnDeriv`, `MeasureTheory.Measure.tilted`, `MeasureTheory.llr`, `MeasureTheory.SignedMeasure`, `InformationTheory.klDiv`, `InformationTheory.fDiv`, `ProbabilityTheory.cgf`, and `ProbabilityTheory.variance`) over general measurable spaces `(Ω : Type*) [MeasurableSpace Ω]`. Non-mathematical narrative commentary (such as the neuroeconomics discussion of multiple rationality in Section 2.1 and Appendix A.1, and outlook remarks in Section 6) contains no mathematical propositions to formalize.

## Section-to-Module Mapping

| Paper Section / Appendix | Mathematical Content | Lean Module |
| :--- | :--- | :--- |
| Section 2, Appendix A.8.2 | Payoff pricing, likelihood products (including log-utility optimality), investor equivalence ($F \leftrightarrow \beta_F$), Arrow–Pratt relative risk aversion, log-utility coordinates, expected-utility maximization, and the payoff elasticity equation | `Papers/arxiv_2206_08753/Basic.lean`, `Papers/arxiv_2206_08753/Duality.lean`, `Papers/arxiv_2206_08753/CRRA.lean` |
| Section 3, Appendix A.3 | Parametric market measures, score function, explicit CRRA utilities and CRRA-optimal products $F_R^\delta$, risk-neutral limit to the exponential score product $F_0$, specific sensitivity and specific risk as expected-return spreads, and total portfolio risk | `Papers/arxiv_2206_08753/Basic.lean`, `Papers/arxiv_2206_08753/CRRA.lean` |
| Section 4, Figure 1, Appendix A.4, Appendix A.5 | Three-divergence Pythagorean identity for specific risk, acute/right/obtuse risk trigonometry, mixture ($m$) and exponential ($e$) geodesics, proportional portfolio liquidation, relative payoff elasticity and CRRA risk-aversion scaling along the $e$-geodesic, dual tangent vectors, and scalar-product representation of specific risk | `Papers/arxiv_2206_08753/Geometry.lean`, `Papers/arxiv_2206_08753/Duality.lean`, `Papers/arxiv_2206_08753/CRRA.lean` |
| Section 5, Figure 2, Appendix A.6, Appendix A.7 | Tilted-variance derivative and integrated-variance formula along the $e$-geodesic, strict monotonicity and unique root on the $e$-geodesic, $m$-flatness of single and joint iso-risk surfaces, right-angle intersection with the $e$-geodesic, and unique Kullback–Leibler ($e$) projection | `Papers/arxiv_2206_08753/Geometry.lean` |
| Appendix A.2 | Bayesian likelihood, Jeffrey's likelihood (reducing to Bayes at a Dirac observation), and entropic minimum-KL tilting | `Papers/arxiv_2206_08753/Basic.lean` |
| Appendix A.8 (–) | Measure-theoretic Euler–Lagrange multiplier necessity under relative perturbations on $(0, \infty)$ and additive perturbations on $\mathbb{R}$, global convex/concave integral optimality, and $\mu$-a.e. uniqueness | `Papers/arxiv_2206_08753/VariationalCore.lean` |
| Sections 5.1–5.2, Appendices A.8.1, A.8.3, A.8.4 | Instantaneous local transport cost, cost-optimal $c$-projection onto the zero-risk manifold, pure hedging via Csiszár $\phi$-divergence bridged to `InformationTheory.fDiv`, unconstrained minimum at $H=1$, optimal value-function subgradient/envelope derivative ($\mu = d\mathcal{L}_H^*/dr$) and monotonicity in $r$, and Lagrange multiplier sign and payoff monotonicity | `Papers/arxiv_2206_08753/Hedging.lean` |
| Section 5.3, Appendix A.8.4 | Bidirectional hedge–investment duality ($\phi(y) = -U(y) + U(1)$, $S \propto \exp(-1/f)$) | `Papers/arxiv_2206_08753/Duality.lean` |
| Sections 5, 5.3, Figure 2, Appendix A.8.4 | Hedge payoff elasticity, reciprocal risk product $\bar{S}$, risk recycling for positive and negative exposures, portfolio risk neutralization along $m$-geodesics (via $S$, $e$-geodesic products for $t>0$ and $t<0$, and $\bar{S}$), and net hedged exposure cancellation | `Papers/arxiv_2206_08753/RiskRecycling.lean` |
| Section 5.4, Appendix A.8.5 | Partially hedged (risk-constrained) investment products with automatic multiplier positivity, log-utility Euler–Lagrange identity, and modified risk aversion $R^*$ | `Papers/arxiv_2206_08753/PartiallyHedged.lean` |
| Intended-domain non-vacuity witnesses | Concrete non-degenerate joint-hypothesis witnesses across parametric sensitivity, risk geometry, joint iso-risk projection, $c$-projection, pure hedging, value-function envelope, hedge–investment duality, risk recycling, risk neutralization, partially hedged optimization, CRRA optimality, $e$-geodesic RRA scaling, and Euler–Lagrange necessity | `Papers/arxiv_2206_08753/Witnesses.lean` |

## Formalization Notes

None.
