# A simple proof of the Fundamental Theorem of Algebra (`arXiv:2208.04141v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bikash Chakraborty, *"A simple proof of the Fundamental Theorem of Algebra"*, `arXiv:2208.04141v1` (*Elemente der Mathematik*, 2022).

## Source & Attribution

- **Title**: *A simple proof of the Fundamental Theorem of Algebra*
- **Author(s)**: Bikash Chakraborty
- **Copyright**: Copyright © 2022 Bikash Chakraborty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.04141 (`arXiv:2208.04141v1`); DOI: https://doi.org/10.4171/EM/484; Elemente der Mathematik (Online publised) 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, intermediate step, theorem, and note in `arXiv:2208.04141v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given a monic polynomial $p(z) = z^n + a_1 z^{n-1} + \dots + a_n \in \mathbb{C}[z]$ of positive degree $n \ge 1$, the proof constructs the sequence of rescaled polynomials
$$p_k(z) := \frac{z \cdot p(k z)}{k^n} = z^{n+1} + \frac{a_1}{k} z^n + \dots + \frac{a_n}{k^n} z$$
for $k \ge 1$. Under the contradiction hypothesis that $p$ has no root in $\mathbb{C}$, each $p_k$ has only a simple zero at $0$. On any circle $|z| = r$ ($r > 0$), $p_k(z) \to z^{n+1}$ uniformly and hence $1 / p_k(z) \to 1 / z^{n+1}$ uniformly. Passing to the limit under the circle integral and comparing Cauchy's integral formula $\oint_{|z|=r} \frac{dz}{p_k(z)} = \frac{2\pi i \cdot k^n}{p(0)}$ with $\oint_{|z|=r} \frac{dz}{z^{n+1}} = 0$ yields $\lim_{k \to \infty} k^n = 0$, a contradiction for $n \ge 1$.

## Module Map

- `Papers/arxiv_2208_04141.lean`: Top-level umbrella module.
- `Papers/arxiv_2208_04141/Basic.lean`: Complete formalization of the rescaled polynomial sequence `scaledPoly`, its coefficient expansion and root multiplicity properties under the rootless hypothesis, uniform convergence of $p_k(z)$ and $1 / p_k(z)$ on $|z| = r$, Cauchy's integral formula evaluation, the vanishing contour integral Note, and the main theorem `exists_root_of_monic_pos_natDegree` (together with `exists_root_of_pos_natDegree`).
