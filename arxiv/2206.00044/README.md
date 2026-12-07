# Order Statistics from Exchangeable Random Variables Are Always Sufficient

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nickos Papadatos, *"Order statistics from exchangeable random variables are always sufficient"* (`arXiv:2206.00044v1`).

## Source & Attribution

- **Title**: *Order statistics from exchangeable random variables are always sufficient*
- **Author(s)**: Nickos Papadatos
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2206.00044 (`arXiv:2206.00044v1`); arXiv math.ST (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, identity, theorem, corollary, and concluding non-domination result in the compiled LaTeX source (`main.tex`, lines 1–253) is proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry` placeholders.

## Formalization Notes

None.

## Module Structure

| Module | Source correspondence (`main.tex`) | Main contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2206_00044.lean`](Papers/arxiv_2206_00044/) | Full compiled paper (lines 1–253) | Top-level export module re-exporting all three submodules. |
| [`SymmetricSigmaField.lean`](Papers/arxiv_2206_00044/SymmetricSigmaField.lean) | Lines 125–143, 157–178 | Reuses canonical `ProbabilityTheory.monotoneCone` ($\Gamma_0$) and `TauCeti.IsSymmetricSet`; permutation orbits $B^+$, symmetric Borel sets, continuity and measurability of the order-statistic map $\mathbf{f}$, preimage identity $\mathbf{f}^{-1}(B) = (B \cap \Gamma_0)^+$, symmetric $\sigma$-field $\mathcal{B}^+$, strict coarseness $\mathcal{B}^+ < \mathcal{B}(\mathbb{R}^n)$ ($n \ge 2$), and $\sigma(\mathbf{Y}) = \mathbf{X}^{-1}(\mathcal{B}^+)$. |
| [`ConditionalExpectation.lean`](Papers/arxiv_2206_00044/ConditionalExpectation.lean) | Abstract (lines 99–108), Eq. , Eq. , Theorem , Corollary  (lines 146–230) | Permutation-averaging identity, $\sigma(\mathbf{Y})$ set-integral identity, Theorem 1 ($\mathbb{E}[g(\mathbf{X}) \mid \mathbf{Y}] = \frac{1}{n!}\sum_{\boldsymbol{\pi}} g(Y_{\pi(1)}, \ldots, Y_{\pi(n)})$ a.s.), Corollary 1 ($\mathbb{P}(\mathbf{X} \in B \mid \mathbf{Y}) = \frac{1}{n!}\sum_{\boldsymbol{\pi}} I_B(Y_{\pi(1)}, \ldots, Y_{\pi(n)})$ a.s.), parameter-free Markov kernel `orderStatCondKernel`, disintegration, regular conditional distributions, distribution-freeness (`SharedCondLaw`), and a non-degenerate joint-hypothesis witness. |
| [`SufficiencyAndDomination.lean`](Papers/arxiv_2206_00044/SufficiencyAndDomination.lean) | Abstract (lines 102–106), concluding sufficiency & non-domination analysis (lines 232–245) | Exchangeable family $\mathcal{F}$ and i.i.d. subfamily $\mathcal{F}' \subseteq \mathcal{F}$, regular, conditional-probability, and canonical Markov-kernel (`ProbabilityTheory.IsSufficientStatistic`) sufficiency of order statistics across $\mathcal{F}$ and $\mathcal{F}'$, non-domination of $\mathcal{F}'$ and $\mathcal{F}$ by any $\sigma$-finite measure for $n \ge 1$ via diagonal Dirac measures $\delta_{(x,\ldots,x)}$, $n = 0$ domination and $n \le 1$ family-equality boundaries, an $n \ge 2$ non-product exchangeable witness, and non-sufficiency of constant statistics. |

## Build

```bash
lake build
```
