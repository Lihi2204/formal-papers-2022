# Markov Kernels in Optimal Transport via Extending $c$-Cyclic Monotonicity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of James G. Ronan, *"Markov Kernels in Optimal Transport via Extending $c$-Cyclic Monotonicity"* (`arXiv:2210.03776v1`).

## Formalization Notes

The notes below record two minor mathematical discrepancies identified while formalizing James G. Ronan, *"Markov Kernels in Optimal Transport via Extending $c$-Cyclic Monotonicity"* (`arXiv:2210.03776v1`), together with compiling counterexamples and sharp amended statements in the Lean 4 formalization.

### 1. Integrability of $c_Y$ in Corollary 3.3 (`corr:rnkernelB`, `main.tex` lines 241–271)

- **Compiled statement**: Assuming $c(x, y) \le c_X(x) + c_Y(y)$ on $X \times Y$ and $c(x, y) \le A c_X(x) + B$ on a $c$-cyclically monotone set $\Gamma$ carrying $\gamma$, Corollary 3.3 concludes both that $\omega(x, y) = f(x)\gamma(x, y)$ is an optimal coupling between $\eta$ and $\zeta = (\mathrm{proj}_Y)_\# \omega$ and that $\zeta$ has finite $c_Y$-integral ($\int_Y c_Y(y)\,\mathrm{d}\zeta(y) < \infty$). In line 267 of the proof, the inequality $c_Y(y) < A c_X(x) + B$ on $\Gamma$ is asserted.
- **Note**: The upper bound $c(x, y) \le c_X(x) + c_Y(y)$ bounds $c_Y$ from *below* ($c_Y(y) \ge c(x, y) - c_X(x)$), so an upper bound on $c$ along $\Gamma$ does not control $c_Y$ from above when $c$ is bounded while $c_Y$ grows along $\Gamma$.
- **Counterexample (`Papers.arxiv_2210_03776.rnKernelB_second_claim_counterexample`)**: Take $X = Y = \mathbb{R}$, $c(x, y) = \min(|x - y|, 1)$, $c_X(x) = |x|$, $c_Y(y) = |y|$, $\mu = \mathscr{L}\restriction_{(0, 1)}$, $T(x) = 3 + |x|^{-1/2}$, $\nu = T_\#\mu$, $\gamma = (\mathrm{id}, T)_\#\mu$, $\Gamma = [0, 1] \times [3, \infty)$, $A = 0$, $B = 1$, and $\mathrm{d}\eta / \mathrm{d}\mu(x) = \frac{1}{2}|x|^{-1/2}$. Every standing and local hypothesis of Corollary 3.3 holds, yet $\int_{\mathbb{R}} |y|\,\mathrm{d}\zeta(y) = \frac{1}{2} \int_0^1 (3 + x^{-1/2}) x^{-1/2}\,\mathrm{d}x = \infty$.
- **Adjusted formulation (`Papers.arxiv_2210_03776.pushedCoupling_snd_mem_probWithMoment`)**: Assuming $|c_Y(y)| \le A c_X(x) + B$ on $\Gamma$, the pushed-forward second marginal $\zeta = (\mathrm{proj}_Y)_\# \omega$ belongs to $\mathscr{P}_c(Y)$.

### 2. Topological Support vs. Measure Concentration in Lemma 5.1 (`lem:monotoneplanstructure`, `main.tex` lines 717–738)

- **Compiled statement**: Given probability measures $\mu, \nu \in \mathscr{P}(\mathbb{R})$ and cut points $c_i, d_i$ ($1 \le i \le N - 1$) with $F_\mu(c_i) = F_\nu(d_i) \ne 0$ (and $c_0 = d_0 = -\infty$, $c_N = d_N = \infty$), Lemma 5.1 concludes $\mathrm{supp}(\gamma_{\mathrm{mon}}) \subset \bigcup_{i=1}^N (c_{i-1}, c_i] \times (d_{i-1}, d_i]$.
- **Note**: The proof establishes that the off-diagonal quadrants $(c_i, \infty) \times (-\infty, d_i]$ and $(-\infty, c_i] \times (d_i, \infty)$ carry zero $\gamma_{\mathrm{mon}}$-mass, so $\gamma_{\mathrm{mon}}$ is concentrated on the half-open diagonal block union $\bigcup_{i=1}^N (c_{i-1}, c_i] \times (d_{i-1}, d_i]$. Because topological support $\mathrm{supp}(\gamma_{\mathrm{mon}})$ is closed while half-open rectangles are not closed, a boundary point $(c_i, d_i')$ with $d_i' > d_i$ can lie in $\mathrm{supp}(\gamma_{\mathrm{mon}})$ when $\nu$ has a zero-mass gap on $(d_i, d_i')$.
- **Counterexample (`Papers.arxiv_2210_03776.monotonePlanStructure_support_counterexample`)**: Take $N = 2$, $c_1 = d_1 = 1$, $\mu = \frac{1}{2}\mathscr{L}\restriction_{(0, 2)}$, and $\nu = \frac{1}{2}(\mathscr{L}\restriction_{(0, 1)} + \mathscr{L}\restriction_{(2, 3)})$. Then $F_\mu(1) = F_\nu(1) = \frac{1}{2} \ne 0$, yet $(1, 2) \in \mathrm{supp}(\gamma_{\mathrm{mon}}) \setminus ((-\infty, 1]^2 \cup (1, \infty)^2)$.
- **Adjusted formulations (`Papers.arxiv_2210_03776.quantileCoupling_compl_halfOpenBlockUnion_eq_zero`, `Papers.arxiv_2210_03776.support_quantileCoupling_subset_closedBlockUnion`)**: Full $\gamma_{\mathrm{mon}}$-measure concentration holds on the half-open block union $\bigcup_{i=1}^N (c_{i-1}, c_i] \times (d_{i-1}, d_i]$ (which is the exact property used in Lemma 5.2 and Theorem 5.4), and topological support inclusion $\mathrm{supp}(\gamma_{\mathrm{mon}}) \subseteq \bigcup_{i=1}^N [c_{i-1}, c_i] \times [d_{i-1}, d_i]$ holds for the closed block union.

## Source & Attribution

- **Title**: *Markov Kernels in Optimal Transport via Extending c-Cyclic Monotonicity*
- **Author(s)**: James G Ronan
- **Copyright**: Copyright © 2022 James G Ronan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.03776 (`arXiv:2210.03776v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, corollaries, and examples from Sections 2, 3, 4, and 5 of `arXiv:2210.03776v1` are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms. All declarations live inside `namespace Papers.arxiv_2210_03776` and are built directly on canonical `Mathlib` and `TauCeti` measure-theoretic, disintegration, and optimal transport libraries.

Two minor statement discrepancies identified in `arXiv:2210.03776v1` (Corollary 3.3 and Lemma 5.1) are documented in `## Formalization Notes`, together with concrete compiling counterexamples and their sharp amended theorems.

## Module Overview

| Module | Paper Section | Summary of Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2210_03776/BackgroundAndAC.lean`](Papers/arxiv_2210_03776/BackgroundAndAC.lean) | Sections 2 & 3 | Kantorovich functional, extended-real optimal couplings, inheritance under restriction (`thm:restriction`), $c$-cyclic monotonicity (`def:cCM`), Kantorovich duality support equivalence (`thm:kantdual`), moment classes $\mathscr{P}_c(X)$, and optimality inheritance for absolutely continuous plans and Radon–Nikodym reweightings (`corr:rnrestriction`, `corr:rnkernelA`, `corr:rnkernelB`, plus counterexample and adjusted formulation). |
| [`Papers/arxiv_2210_03776/DiscreteKernels.lean`](Papers/arxiv_2210_03776/DiscreteKernels.lean) | Subsection 4.1 | Finite transportation matrices, marginalization identities $\gamma \mathbf{1} = \mu$ and $\mathbf{1}^T \gamma = \nu^T$, zero-row/column vanishing, column- and row-stochastic normalizations $S$ and $\tilde{S}$, discrete Radon–Nikodym bounds, and optimality of $\omega_{i,j} = (\gamma_{i,j}/\mu_i)\eta_i$. |
| [`Papers/arxiv_2210_03776/MarkovKernels.lean`](Papers/arxiv_2210_03776/MarkovKernels.lean) | Subsections 4.2 & 4.3 | Transition and Markov kernel pushforwards (`thm:transkernel`), joint composition-product measures (`thm:productmeas`), optimal transport kernels, $c_X$-bounded kernels (Theorem 4.3), bounded-density moment classes $\mathscr{ACP}^b_c(\mu)$ and disintegration kernels $K^\gamma$ (Theorem 4.4), $c$-cyclic monotonic compatibility (Theorem 4.5), joint kernel realization under disjoint $X$-supports (`thm:cCMprod`) and shared middle components (Theorem 4.7), and the Dirac overlap counterexample. |
| [`Papers/arxiv_2210_03776/SignedOptimalTransport.lean`](Papers/arxiv_2210_03776/SignedOptimalTransport.lean) | Subsection 5.1 | Signed measure kernel pushforward $aK$ and joint signed product measure $a \odot K$, net-integral preservation, optimal signed couplings (Definition 5.1), characterization of optimal-transport kernel connectedness via $c$-CM compatible Jordan couplings (`thm:kernelsandsignedmeasures`), and the $\mathbb{R}^2$ non-transitivity example (`ex:kernhigherdims`). |
| [`Papers/arxiv_2210_03776/OneDimOT.lean`](Papers/arxiv_2210_03776/OneDimOT.lean) | Subsection 5.2 | Quantile pushforward (`prop:pseudoinvpush`), monotone coupling $\gamma_{\mathrm{mon}}$ and cumulative rectangle formula, optimality and uniqueness for convex and strictly convex difference costs (`thm:1dot`), half-open and closed diagonal block concentration (`lem:monotoneplanstructure`), and topological support counterexample. |
| [`Papers/arxiv_2210_03776/OneDimSignedOT.lean`](Papers/arxiv_2210_03776/OneDimSignedOT.lean) | Subsection 5.3 | Finite-length alternating signatures (Definition 5.2) and cumulative sum identities, monotone block structure for same-signature measures (`lem:signedmeasuremonotonestructure`), existence of an optimal transport kernel sending $a$ to $b$ for equal signatures (`thm:signedcouplingskernel`), non-existence for distinct signatures (`thm:differentsignatures`), and the Dirac mass-destruction example. |
| [`Papers/arxiv_2210_03776.lean`](Papers/arxiv_2210_03776/) | All | Root umbrella module re-exporting all six formalization modules. |
