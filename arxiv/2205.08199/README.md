# Sharp Asymptotics on the Compression of Two-Layer Neural Networks (`arXiv:2205.08199v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record verified statement discrepancies encountered while formalizing `arxiv_version1.tex` (`arXiv:2205.08199v4`).

### 1. Missing $\sigma_W^2$ Factor in Lemma 4 (`lem:sum squared`, `eq:sum squared`)

- **Compiled location (`arXiv:2205.08199v4`):** `arxiv_version1.tex`, lines 632–648 (, `\eqref{eq:sum squared}`) and proof lines 667–686.
- **Discrepancy:** Lemma 4 states that under assumptions `(A-w)` and `(A-a)`, with probability at least $1 - 2\exp(-d)$,
  $$\sup_{\mathbf{v} \in \mathbb{S}^{d-1}} \frac{1}{N} \sum_{n=1}^N |a_n| \langle \mathbf{v}, \mathbf{w}_n \rangle^2 \le C A \left(\frac{\sigma_W^2}{d} + \frac{1}{N} + \frac{1}{\sqrt{N d}}\right),$$
  where $C$ is described as a numerical constant. When $C$ is required to be a universal constant independent of $\sigma_W$, this statement does not hold: in Vershynin's covariance concentration bound cited in the proof (lines 667–671), the finite-sample deviation terms $1/N$ and $1/\sqrt{Nd}$ scale quadratically with the sub-Gaussian norm parameter $\sigma_W$ of $\sqrt{d}\,\mathbf{w}_n$. Under the paper's standing remark (line 430) treating $\sigma_W$ as a fixed constant independent of $(d, N, M)$, the inequality does hold with a $\sigma_W$-dependent constant $C(\sigma_W) = 288\,\sigma_W^2$. (In addition, line 686 writes $t = d/\sqrt{c_1}$ where $t = \sqrt{d/c_1}$ is intended so that $\exp(-c_1 t^2) = \exp(-d)$.)
- **Counterexample (compiled in Lean):** `Papers.arxiv_2205_08199.not_exists_universal_const_quadratic_term_as_stated` and its sphere-supremum form `Papers.arxiv_2205_08199.not_exists_universal_const_quadratic_term_sSup_as_stated` in [`LinearAndQuadraticTerms.lean`](Papers/arxiv_2205_08199/LinearAndQuadraticTerms.lean) construct, for any universal constant $C > 0$, explicit dimensions $d, N \ge 1$, deterministic unit target coefficients $a_n \equiv 1$ ($A = 1$, $\mu_a = 1 \ne 0$), and i.i.d. centered unit-norm weights $\mathbf{w}_n$ placing mass $p/2$ at $\pm \mathbf{e}_0$ and $(1 - p)/(2(d - 1))$ at $\pm \mathbf{e}_j$ ($1 \le j < d$), satisfying all clauses of `(A-w)` and `(A-a)` with $\sigma_W^2 / d = (\log(1 + (2p)^{-1}))^{-1}$, such that the bound fails with probability strictly exceeding $2\exp(-d)$.
- **Repair:**
  1. **Universal-constant repair:** `quadratic_term_prob_ge`, `exists_quadratic_term_prob_ge`, `quadratic_term_sSup_prob_ge`, and `exists_quadratic_term_sSup_prob_ge` in [`LinearAndQuadraticTerms.lean`](Papers/arxiv_2205_08199/LinearAndQuadraticTerms.lean) restore the $\sigma_W^2$ factor on all three terms:
     $$C A \sigma_W^2 \left(\frac{1}{d} + \frac{1}{N} + \frac{1}{\sqrt{N d}}\right)$$
     with universal constant $C = 288$.
  2. **Fixed-$\sigma_W$ corollary:** `quadratic_term_fixed_sigmaW_prob_ge` and `quadratic_term_fixed_sigmaW_sSup_prob_ge` establish the printed formula with $C(\sigma_W) = 288\,\sigma_W^2$ using the lower bound $1 \le \sigma_W^2$ implied by `(A-w)`.
  3. **Downstream Theorem 1 unaffected:** Combining the amended Lemma 4 with the deterministic bound $\frac{1}{N} \sum_{n=1}^N |a_n| \langle \mathbf{v}, \mathbf{w}_n \rangle^2 \le A$ shows that Theorem 1 (`lem:approx sv`, `eq:approx sv`, `eq:diffloss`) holds in full generality as stated with a universal constant $C$ (`limitLoss_convergence_prob_ge`, `limitLoss_convergence_sSup_prob_ge`, `limitLoss_convergence_uniform_prob_ge`, and `exists_limitLoss_convergence_prob_ge` in [`LimitLossTheorem.lean`](Papers/arxiv_2205_08199/LimitLossTheorem.lean)).

## Source & Attribution

- **Title:** Sharp asymptotics on the compression of two-layer neural networks
- **Authors:** Mohammad Hossein Amani, Simone Bombari, Marco Mondelli, Rattana Pukdee, Stefano Rini
- **Copyright:** Copyright © 2022 the authors, retained under the source license below.
- **Source:** [arXiv:2205.08199](https://arxiv.org/abs/2205.08199) (formalized version: `arXiv:2205.08199v4`; compiled source `arxiv_version1.tex`).
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties:** As provided under Section 5 of CC BY 4.0, the original work and this adapted formalization are provided "as-is" without warranties or representations of any kind, express or implied.
- **Modifications / Adaptation Notice:** The Lean 4 modules in `Papers/arxiv_2205_08199/` (`Papers/arxiv_2205_08199.lean`, `Papers/arxiv_2205_08199/*.lean`) and accompanying documentation (`README.md`) are an AI-generated Lean 4 formalization adapted from `arXiv:2205.08199v4`, translating the mathematical definitions, lemmas, theorems, proofs, and open conjecture statements into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None (the open ETF optimality conjecture of Section V is stated as the explicit predicate `Papers.arxiv_2205_08199.etfOptimalityConjecture`, with the $M = 2$ case proved unconditionally in `Papers.arxiv_2205_08199.etfOptimalityConjecture_two`).

## Scope

- All definitions, lemmas, propositions, and theorems from `arxiv_version1.tex` (`arXiv:2205.08199v4`) are formalized in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — **0** project `sorry`s and **0** non-standard axioms or megatheorems.
- Reusable prerequisite theory formalized under standard Lean axioms in `PaperLib/`:
  - [`PaperLib/Probability/Moments/OrliczSubgaussianMGF.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Moments/OrliczSubgaussianMGF.lean): $\psi_2$-Orlicz/Luxemburg bridges, sharp $(\log 2)\|\cdot\|_{\psi_2}^2$ second-moment bound, Vershynin Prop. 2.5.2 MGF bound for centered $\psi_2$ variables and vectors, and Jin et al. Lemma 1 norm tail bound.
  - [`PaperLib/Statistics/HighDimensional/SubgaussianSecondMoment.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/HighDimensional/SubgaussianSecondMoment.lean): non-asymptotic sample second-moment spectral concentration (Vershynin Remark 5.40) and uniform directional quadratic-form bounds.
  - [`PaperLib/Analysis/Approximation/ReluGaussianKernel.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Approximation/ReluGaussianKernel.lean): scalar ReLU arc-cosine kernel, monotonicity, convergent Taylor expansion, bivariate Gaussian polar-coordinate evaluation, and Gram positive semidefiniteness.
- The **ETF Optimality Conjecture** (`sec: ETF`, Section V) is explicitly left open in the paper (except the proved $M = 2$ case) and is formulated as `etfOptimalityConjecture` (`M = 2` proved unconditionally in `etfOptimalityConjecture_two`).
- Empirical gradient-descent simulation plots (Figures 2–4, `fig:accuracy`, `fig:frobenius`, `fig:error_plot`) report numerical experiments rather than mathematical theorems; the underlying metric `kernelFrobeniusDist` (`eq:distance`) and non-degenerate witnesses are formalized.
- Lemma 4 (`lem:sum squared`) requires a $\sigma_W^2$ factor in the universal-constant formulation (see `## Formalization Notes`); both the repaired universal-constant forms (universal and `sSup`), fixed-$\sigma_W$ corollaries matching the paper's constant-parameter convention, and compiling counterexamples are included, while Theorem 1 (`lem:approx sv`) holds in its exact stated universal-constant form (both pointwise in `b` and uniformly over all `b` satisfying `(A-b)` and all unit-norm `v`).

## Module Map

| File | Mathematical Content |
|:--- |:--- |
| [`Papers/arxiv_2205_08199.lean`](Papers/arxiv_2205_08199/) | Root export umbrella for `Papers.arxiv_2205_08199` |
| [`Defs.lean`](Papers/arxiv_2205_08199/Defs.lean) | Two-layer ReLU networks (`twoLayerNet`), Gaussian population loss (`populationLoss`), ReLU Gaussian correlation matrices (`kernelMatrix`), cross-correlation vector (`crossCorrelationVec`), assumptions `(A-x)`–`(A-b)` (`IsSubgaussianUnitWeights`, `IsBoundedTargetCoeffs`), `optimalScaling`, `limitLoss`, `optimalLimitScaling`, `limitObjective`, `IsUnitETF`, and `etfRegularSimplex_bridge` |
| [`ScalingOptimization.lean`](Papers/arxiv_2205_08199/ScalingOptimization.lean) | Vectorized loss identity (`populationLoss_eq_quadForm`, `eq:vec loss`), range membership `crossCorrelationVec ∈ range G_{VV}`, Lemma 1 (`lem:optimal be`), and Lemma 2 (`lem:expansion`) |
| [`LinearAndQuadraticTerms.lean`](Papers/arxiv_2205_08199/LinearAndQuadraticTerms.lean) | Vector MGF concentration and Lemma 3 (`lem:linear app`), repaired universal-constant and fixed-$\sigma_W$ Lemma 4 (`lem:sum squared`) in both universal and `sSup` forms, and counterexamples refuting the universal-constant form without $\sigma_W^2$ |
| [`LimitLossTheorem.lean`](Papers/arxiv_2205_08199/LimitLossTheorem.lean) | Hoeffding zero-order tail (`eq:bd1`), Taylor remainder bound (`eq:bd3`), Theorem 1 (`lem:approx sv`, `eq:approx sv`, `eq:diffloss`) including uniform-over-`(b, v)` and optimization-gap forms, unconditional $\mathbf{1} \in \mathrm{range}(G_{VV})$, and exact limit-loss minimization (`eq:optimal b when g fixed2`, `eq:vec loss simple2`, `eqn:simpleobj`) |
| [`EquiangularTightFrame.lean`](Papers/arxiv_2205_08199/EquiangularTightFrame.lean) | Lemma 5 (`lem:etf objective`) via Sherman–Morrison, uniform `(A-b)` satisfaction at ETFs (`abs_optimalLimitScaling_le_of_isUnitETF`), Lemma 6 (`lemma:M2`) including collinear boundary, `etfOptimalityConjecture`, `kernelFrobeniusDist` (`eq:distance`), and joint non-degenerate witnesses |
