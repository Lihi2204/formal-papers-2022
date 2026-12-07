# Analytic Mutual Information in Bayesian Neural Networks

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jae Oh Woo, *Analytic Mutual Information in Bayesian Neural Networks* (`arXiv:2201.09815v3`).

## Formalization Notes

Formalization notes for Jae Oh Woo, *Analytic Mutual Information in Bayesian Neural Networks* (`arXiv:2201.09815v3`, `main.tex`).

None.

## Source & Attribution

- **Title**: *Analytic Mutual Information in Bayesian Neural Networks*
- **Author(s)**: Jae Oh Woo
- **Copyright**: Copyright © 2022 Jae Oh Woo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.09815 (`arXiv:2201.09815v3`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All mathematical definitions, intermediate lemmas, theorems, corollaries, and algorithmic properties from Sections 2–6 of `arXiv:2201.09815v3` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Bayesian Neural Network Channel & Hybrid Entropy (Section 2)**:
  - Encoder–decoder Markov channel (`Figure 1`), Markov-chain mutual information equivalence `I(ω; Y(x, ω)) = I(Φ(x, ω); Y(x, ω))` (`Equations (1)–(4)`), and epistemic–aleatoric decomposition `BALD[x] = H(Y(x, ω)) - 𝔼_ω[H(Y(x, ω) | ω)]`.
  - Hybrid Janossy density `j(p, y = i) = p_i f(p)` (`Equation (5)`), hybrid joint entropy `H(Φ(x, ω), Y(x, ω))` (`Equation (6)`), forward and reverse hybrid chain rules, and both hybrid mutual information identities (`Equation (7)`).
- **Analytic Mutual Information & Aleatoric Uncertainty (Sections 3–4)**:
  - Coordinate-logarithmic moments `𝔼[log X_i]`, weighted cross-logarithmic moments `𝔼[X_i log X_j]` (`Lemma 4.1`), and closed-form differential entropy of the Dirichlet and Beta distributions (reusable library module `PaperLib.Probability.Distributions.DirichletEntropy`).
  - Closed-form Dirichlet marginal output entropy (`Equations (11)–(12)`), hybrid Janossy joint entropy (`Equation (13)`), exact and digamma-simplified analytic mutual information (`Theorem 3.1`), exact and digamma-simplified analytic aleatoric uncertainty (`Equation (8)`, `Corollary 3.2`), and a concrete `C = 2` (`Beta(1, 1)`) joint witness (`BALD = log 2 - 1/2`, `Aleatoric = 1/2`, `Figure 2`).
- **Dirichlet Parameter Estimation & Active Learning (Sections 5–6)**:
  - Sample moments, Dirichlet log-likelihood gradient stationarity (`Equation (14)`), Minka's asymptotic digamma inverse approximation with positivity guarantees, Minka's fixed-point iteration, and method-of-moments initialization (`Section 5`).
  - Marginalized joint entropy (`MJEnt`), the `BalEntAcq` (`BEA`, formalized as `BABA`) acquisition function, deterministic top-`K` pool selection, and iterative pool progression, monotonicity, and budget reachability for `Algorithm 1` (`Section 6`). Empirical neural-network training curves on MNIST and EMNIST (`Figures 3a–3b`) are experimental plots outside the scope of theorem proving.

## Module Map

- [`Papers/arxiv_2201_09815.lean`](Papers/arxiv_2201_09815/): root export module.
- [`Papers/arxiv_2201_09815/Channel.lean`](Papers/arxiv_2201_09815/Channel.lean): categorical Markov channel, `BALD`, and epistemic–aleatoric decomposition (`Section 2`, `Figure 1`, `Equations (1)–(4)`).
- [`Papers/arxiv_2201_09815/JanossyEntropy.lean`](Papers/arxiv_2201_09815/JanossyEntropy.lean): hybrid Janossy density and chain rules (`Section 2`, `Equations (5)–(7)`).
- [`Papers/arxiv_2201_09815/DirichletMoments.lean`](Papers/arxiv_2201_09815/DirichletMoments.lean): Dirichlet encoding, `Lemma 4.1` cross-logarithmic moments, and closed-form hybrid joint entropy (`Section 4`, `Equations (9)–(13)`).
- [`Papers/arxiv_2201_09815/DirichletAnalytic.lean`](Papers/arxiv_2201_09815/DirichletAnalytic.lean): `Theorem 3.1`, `Equation (8)`, `Corollary 3.2`, digamma simplifications, and concrete `C = 2` witness (`Section 3`, `Figure 2`).
- [`Papers/arxiv_2201_09815/MinkaEstimation.lean`](Papers/arxiv_2201_09815/MinkaEstimation.lean): Dirichlet MLE stationarity, Minka's digamma inverse approximation, fixed-point iteration, and moment initialization (`Section 5`, `Equation (14)`).
- [`Papers/arxiv_2201_09815/ActiveLearning.lean`](Papers/arxiv_2201_09815/ActiveLearning.lean): `MJEnt`, `BalEntAcq` (`BEA` / `BABA`), top-`K` selection, and `Algorithm 1` (`Section 6`).
- [`PaperLib/Probability/Distributions/DirichletEntropy.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/DirichletEntropy.lean): reusable coordinate-logarithmic moments and differential entropy of the Dirichlet and Beta distributions.
