# *Deepest nodes in marked ordered trees* (`arXiv:2202.05455v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Helmut Prodinger, *"Deepest nodes in marked ordered trees"*, `arXiv:2202.05455v2` (`arXiv:2202.05455`, submitted 2022-02-11).

## Formalization Notes

The notes below record source discrepancies identified while formalizing Helmut Prodinger, *"Deepest nodes in marked ordered trees"* (`arXiv:2202.05455v2`, `arXiv:2202.05455`, source file `deepest-nodes-trees-paths-paper.tex`).

### Section 4 (*Asymptotics*, lines 441–450): Omitted $s = 2$ Mellin Pole Residue in the Intermediate Lambert-Series Expansion

- **Source location**: `arXiv:2202.05455v2`, Section 4 (*Asymptotics*, lines 441–450).
- **Statement in source**: When approximating $\sum_{k \ge 1} \frac{k q^{3k}}{1 - q^k} = \sum_{k \ge 1} \sum_{j \ge 3} k e^{-kjw}$ ($q = e^{-w}$) via the Mellin transform $\Gamma(s)\zeta(s - 1)\bigl(\zeta(s) - 1 - 2^{-s}\bigr)$, the text computes residues left of $\Re s = \frac{3}{2}$ at $s = 1$ and $s = 0$, obtaining $-\frac{1}{2w} + \frac{5}{24}$ and expanding
  $$\frac{(1 - v^2)^2}{(v + 2)v(2v + 1)}\left(\frac{1}{2\log(q)} + \frac{5}{24}\right) = -\frac{1}{3}(1 - v) - \frac{2}{27}(1 - v)^2 + \cdots,$$
  with constant term $0$ at $v = 1$.
- **Note**: For $\Re s > 2$, the Mellin transform $\Gamma(s)\zeta(s - 1)\bigl(\zeta(s) - 1 - 2^{-s}\bigr) w^{-s}$ also has a simple pole at $s = 2$ (coming from $\zeta(s - 1)$) with residue
  $$\Gamma(2)\bigl(\zeta(2) - 1 - 2^{-2}\bigr) w^{-2} = \left(\frac{\pi^2}{6} - \frac{5}{4}\right) w^{-2},$$
  to the right of $\Re s = \frac{3}{2}$. Because $\frac{(1 - v^2)^2}{(v + 2)v(2v + 1)} \cdot w^{-2} \to 1$ as $v \to 1^-$, this omitted $s = 2$ pole contributes a nonzero constant term $\frac{\pi^2}{6} - \frac{5}{4} \approx 0.394934$ to the intermediate expansion of the paper's $q^{3k}$ proxy sum around $v = 1$. Moreover, for the actual sum $\sum_{k \ge 1} \frac{k v^{2k} q^k}{1 - q^k}$, replacing $v^{2k} q^k$ by $q^{3k}$ rather than $q^{4k}$ (since $v^2 q \sim q^4$ as $v \to 1^-$) accounts for an extra $-\frac{1}{9}$ shift (from subtracting the $3^{-2}$ term in the $s = 2$ residue), giving constant term $\frac{\pi^2}{6} - \frac{49}{36}$ (`c₀_exact`) for the Lambert sum and shifting the constant term of $\left.\frac{\partial}{\partial t} G(z, t)\right|_{t=1}$ at $z = \frac{1}{5}$ to `a₀_deepest` $= \frac{1}{5} + \left(\frac{\pi^2}{6} - \frac{49}{36}\right) = \frac{\pi^2}{6} - \frac{209}{180}$. The $(1 - v)^1$ term $-\frac{1}{3}(1 - v)$ and Theorem 2 ($\lim_{n \to \infty} \mathrm{avgDeepestNodes}(n) = \frac{5}{3}$) are unaffected.
- **Formal verification & counterexample**:
  - `Papers.arxiv_2202_05455.section4_lambert_constant_limit` ([`Section4Limit.lean`](Papers/arxiv_2202_05455/DeltaAnalysis/Section4Limit.lean)) proves
    $$\lim_{v \to 1^-} \frac{(1 - v^2)^2}{(v + 2)v(2v + 1)} \sum_{k \ge 1} \frac{k q(v)^{3k}}{1 - q(v)^k} = \frac{\pi^2}{6} - \frac{5}{4} \ne 0.$$
  - `Papers.arxiv_2202_05455.section4_intermediate_expansion_counterexample` ([`Section4Limit.lean`](Papers/arxiv_2202_05455/DeltaAnalysis/Section4Limit.lean)) refutes the $0$ limit at $v = 1^-$ implied by the truncated expansion $-\frac{1}{3}(1 - v) - \frac{2}{27}(1 - v)^2 + \cdots$.
  - `Papers.arxiv_2202_05455.DComplex_delta_expansion` ([`SingularityExpansion.lean`](Papers/arxiv_2202_05455/DeltaAnalysis/SingularityExpansion.lean)) and `Papers.arxiv_2202_05455.tendsto_avgDeepestNodes_atTop` ([`Asymptotics.lean`](Papers/arxiv_2202_05455/Asymptotics.lean)) establish the repaired singular expansion $D(z) = \bigl(\frac{\pi^2}{6} - \frac{209}{180}\bigr) - \frac{\sqrt{5}}{3}(1 - 5z)^{1/2} + o\bigl(|1 - 5z|^{1/2}\bigr)$ on `Δ_opt` and confirm Theorem 2 ($\frac{5}{3}$).

## Source & Attribution

- **Title**: *Deepest nodes in marked ordered trees*
- **Author(s)**: Helmut Prodinger
- **Copyright**: Copyright © 2022 Helmut Prodinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.05455 (`arXiv:2202.05455v2`, `arXiv:2202.05455`); arXiv math.CO (2022), submitted 2022-02-11
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, generating function identities (Theorem 1 and derivations in Sections 1–3), combinatorial bijections, singularity expansions, and asymptotic theorems (Section 4, including Theorem 2) of `arXiv:2202.05455v2` (2022-02-11), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using the shared `Combinatorics.MarkedOrderedTree` and `Combinatorics.SkewDyckPath` carriers and the `Combinatorics.Analytic.isEquivalent_coeff_of_deltaDomain_real` $\Delta$-domain transfer theorem.

In Section 4 (*Asymptotics*), the Mellin transform $\Gamma(s)\zeta(s-1)(\zeta(s) - 1 - 2^{-s}) w^{-s}$ has a simple pole at $s = 2$ omitted in the preprint's intermediate expansion around $v = 1$; this shifts the constant term at $v = 1$ from $0$ to $\pi^2 / 6 - 5 / 4 \ne 0$, while leaving the singular $(1 - 5z)^{1/2}$ coefficient $-\sqrt{5}/3$ and Theorem 2 ($\lim_{n \to \infty} \mathrm{avgDeepestNodes}(n) = 5/3$) unaffected. See `## Formalization Notes` for the exact details and formal counterexample.

## Section-to-Module Mapping

| Paper Section | Content | Lean Modules & Key Declarations |
| --- | --- | --- |
| **Section 1** (*Introduction*, Figs. 1–3, Size-4 Table) | Marked ordered trees, height, deepest nodes, decorated & skew Dyck path bijections, 10 trees of size 4, 16-node `\bigtree` example | `PaperLib/Combinatorics/LatticePath/SkewDyck/{Basic,Bijection}.lean`, [`Trees.lean`](Papers/arxiv_2202_05455/Trees.lean) (`size_four_height_deepest_classification`), [`Asymptotics.lean`](Papers/arxiv_2202_05455/Asymptotics.lean) (`bigtreeExample`, `fig_bigtree_witness`) |
| **Section 2** (*Enumeration*) | Generating functions $A(z)$, $A_h(z)$, $p_h(z, t)$, continued-fraction / rational parameterizations in $v$, $q$, $R$, bivariate $G(z, t)$ | [`GeneratingFunctions/Univariate.lean`](Papers/arxiv_2202_05455/GeneratingFunctions/Univariate.lean), [`GeneratingFunctions/Bivariate.lean`](Papers/arxiv_2202_05455/GeneratingFunctions/Bivariate.lean), [`Trees.lean`](Papers/arxiv_2202_05455/Trees.lean) (`coeff_univariateTreeSeries_eq_card`, `coeff_bivariateDeepestSeries_eq_sum`, `coeff_t_coeff_z_bivariateDeepestSeries_eq_card`) |
| **Section 3** (*Continuing with exact analysis*, Theorem 1) | Partial-fraction & $q$-binomial expansion for $G(z, t)$ (Theorem 1), $t$-derivative at $t = 1$ in $v$ and $z$ | [`GeneratingFunctions.lean`](Papers/arxiv_2202_05455/GeneratingFunctions.lean) (`explicit_deepest_generating_function_vSeries`, `explicit_deepest_generating_function_zSeries`, `derivAtOneT_deepest_vSeries`, `derivAtOneT_deepest_zSeries`), [`Trees.lean`](Papers/arxiv_2202_05455/Trees.lean) (`coeff_evalTRingHom_one_partialDerivT_eq_sum_deepestNodes`) |
| **Section 4** (*Asymptotics*, Theorem 2) | $\Delta$-domain analytic continuation, Laplace integral & Euler–Maclaurin bounds, $(1 - 5z)^{1/2}$ singular expansions, Flajolet–Odlyzko transfer, limit $5/3$, Section 4 Mellin $s = 2$ check | [`DeltaAnalysis/Domain.lean`](Papers/arxiv_2202_05455/DeltaAnalysis/Domain.lean), [`DeltaAnalysis/LambertAsymptotics.lean`](Papers/arxiv_2202_05455/DeltaAnalysis/LambertAsymptotics.lean), [`DeltaAnalysis/SingularityExpansion.lean`](Papers/arxiv_2202_05455/DeltaAnalysis/SingularityExpansion.lean), [`DeltaAnalysis/Section4Limit.lean`](Papers/arxiv_2202_05455/DeltaAnalysis/Section4Limit.lean), [`Asymptotics.lean`](Papers/arxiv_2202_05455/Asymptotics.lean) (`treesOfSize_card_asymptotic`, `skewDyckPath_card_asymptotic`, `sum_deepestNodes_asymptotic`, `tendsto_avgDeepestNodes_atTop`) |
| **Top-level umbrella** | Re-exports all paper modules | [`../arxiv_2202_05455.lean`](Papers/arxiv_2202_05455/) |
