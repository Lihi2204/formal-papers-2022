# Preference Exploration for Efficient Bayesian Optimization with Multiple Outcomes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, acquisition functions, and theoretical
results from *Preference Exploration for Efficient Bayesian Optimization with Multiple Outcomes*
(`arXiv:2203.11382v1`, AISTATS 2022).

## Source & Attribution

- **Title**: *Preference Exploration for Efficient Bayesian Optimization with Multiple Outcomes*
- **Author(s)**: Zhiyuan Jerry Lin, Raul Astudillo, Peter I. Frazier, Eytan Bakshy
- **Copyright**: Copyright © 2022 Zhiyuan Jerry Lin, Raul Astudillo, Peter I. Frazier, Eytan Bakshy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.11382 (`arXiv:2203.11382v1`); AISTATS 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

All theorems and lemmas in this formalization are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical simulation plots and benchmark
tables from Section 5 of the paper and Sections 3–4 of the supplementary material are outside the
scope of formal theorem proving, while the analytical definitions of the acquisition functions and
benchmark utility functions are formalized.

### Module Map

- [`Papers/arxiv_2203_11382.lean`](Papers/arxiv_2203_11382/): top-level export module importing all
  components below.
- [`Defs.lean`](Papers/arxiv_2203_11382/Defs.lean): probit comparison noise constant $C = e^{-1/2}/\sqrt{2}$,
  latent-variable probit pairwise comparison response model $r_\lambda(y_1, y_2)$, Expected
  Utility of the Best Option ($\mathrm{EUBO}_\lambda$), posterior conditional expected utility,
  one-step lookahead expected maximum utility $W_\lambda$, one-step value of information
  $V_\lambda$, maximizer set $\mathrm{argmax}$, and analytic Gaussian $\mathrm{EUBO}$.
- [`GaussianEUBO.lean`](Papers/arxiv_2203_11382/GaussianEUBO.lean): closed-form Gaussian posterior expression for
  $\mathrm{EUBO}_0$ (Supplementary Material Section 2.2.1), joint continuity across $\sigma = 0$,
  and $L^2$-continuity of posterior conditional expected utilities under continuous Gaussian
  process mean and covariance.
- [`ProbitRegret.lean`](Papers/arxiv_2203_11382/ProbitRegret.lean): standard normal upper-tail bound, probit expected-choice
  regret inequality (Lemma 1), noisy-to-noiseless $\mathrm{EUBO}$ comparison (Lemma 2), dominance
  $W_\lambda \ge \mathrm{EUBO}_\lambda$ (Lemma 3), and Theorem 2 bounding the one-step value of
  information loss under probit comparison noise $\lambda > 0$.
- [`OptimalPE.lean`](Papers/arxiv_2203_11382/OptimalPE.lean): equivalence of $\mathrm{argmax}\,V_0$ and
  $\mathrm{argmax}\,W_0$, posterior-action upper bound for $W_0$, and Theorem 1 establishing
  nonemptiness of $\mathrm{argmax}_{\mathcal{S} \times \mathcal{S}} \mathrm{EUBO}_0$ and its
  inclusion in global maximizers of $V_0$.
- [`SingleSamplePE.lean`](Papers/arxiv_2203_11382/SingleSamplePE.lean): single-sample reparameterized lookahead
  approximation $W(y_1, y_2; \tilde{Z})$ and $\mathrm{EUBO}\text{-}\zeta$ optimality/regret
  corollaries (Section 4.3), Monte Carlo acquisition functions $\mathrm{qNEIUU}$ (Algorithm 1) and
  $\mathrm{MC\text{-}BALD}$ (Algorithm 2, using `Real.binEntropy`), synthetic utility functions
  (Supplementary Material Section 4.2, using `TauCeti.Probability.kumaraswamyMeasure` and
  `Real.sigmoid`), and a concrete non-degenerate 2D Gaussian-process non-vacuity witness jointly
  satisfying Theorems 1 and 2.
