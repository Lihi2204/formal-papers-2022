# Projecting onto Rectangular Hyperbolic Paraboloids in Hilbert Space

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Heinz H. Bauschke, Manish Krishan Lal, and Xianfu Wang, *Projecting onto rectangular hyperbolic paraboloids in Hilbert space* (`arXiv:2206.04878v3`, `submitted.tex`).

## Source & Attribution

- **Title**: *Projecting onto rectangular hyperbolic paraboloids in Hilbert space*
- **Author(s)**: Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang
- **Copyright**: Copyright © 2022 Heinz H. Bauschke, Manish Krishan Lal, Xianfu Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.04878 (`arXiv:2206.04878v3`); DOI: https://doi.org/10.23952/asvao.5.2023.2.04; Applied Set-Valued Analysis and Optimization 5 (2023), No. 2, pp. 163-180
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, propositions, facts, theorems, and numerical examples in `submitted.tex` are formalized and proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatic pillars.

## Module Map

- `Papers/arxiv-2206.04878.lean` — Root export importing all paper modules.
- `Papers/arxiv-2206.04878/Defs.lean` — Weighted product Hilbert space `BetaSpace` (isometric to `WithLp 2 (X × WithLp 2 (X × ℝ))`), `hyperParaboloid` ($C_\alpha$), `stdHyperParaboloid` ($\widetilde{C}_\alpha$), `crossSet` ($C$), `stdCrossSet` ($\widetilde{C}$), `crossProdR`, unitary rotation `rotOp` ($A$), `ConicallyDependent`, `stdProjObj` ($f$), `quinticFun` ($g$), `cubicFun₁` ($g_1$), `cubicFun₂` ($g_2$), and `scalarObj`.
- `Papers/arxiv-2206.04878/Auxiliary.lean` — Proposition 2.1 (closedness, weak density/non-closedness in infinite dimensions, $C^2$ submanifold structure, prox-regularity, and local single-valued Lipschitz projections), Proposition 2.2 (unitary conjugation $P_{C_\alpha} = A P_{\widetilde{C}_\alpha} A^\intercal$), and Proposition 2.3 (projection existence, conical dependence on $\widetilde{C}_\alpha$, reduced scalar minimization bridge, non-vacuity witness, and a supplementary example showing that conical dependence does not hold in general for $C_\alpha$).
- `Papers/arxiv-2206.04878/RootEquations.lean` — Strict monotonicity and unique roots in $(-1, 1)$ for $g$, $g_1$, $g_2$, complete four-case minimization characterizations of `scalarObj` on $[0, \infty)^2$, and numerical root brackets.
- `Papers/arxiv-2206.04878/GraphicalLimits.lean` — Proposition 2.4 ($\widetilde{C}_\alpha \to \widetilde{C} \times \mathbb{R}$ and $C_\alpha \to C \times \mathbb{R}$ as $\alpha \to 0$), Definition 2.5, Fact 2.6, product splitting $P_{S \times \mathbb{R}} = P_S \times \mathrm{Id}$, and Theorem 4.3 ($P_{C_{\alpha_k}} \xrightarrow{g} P_C \times \mathrm{Id}$ and $P_{\widetilde{C}_{\alpha_k}} \xrightarrow{g} P_{\widetilde{C}} \times \mathrm{Id}$ on $\mathbb{R}^n$, $n \ge 1$).
- `Papers/arxiv-2206.04878/StandardParaboloid.lean` — Theorem 3.1 (complete four-case formula and subsingleton criteria for $P_{\widetilde{C}_\alpha}$).
- `Papers/arxiv-2206.04878/NumericalExample.lean` — Example 3.2 (all five numerical projections onto $\{(x, y, z) \in \mathbb{R}^3 \mid x^2 - y^2 = 10z\}$ with verified $5 \times 10^{-6}$ error bounds).
- `Papers/arxiv-2206.04878/MainResults.lean` — Theorem 4.1 (complete four-case formula and subsingleton criteria for $P_{C_\alpha}$).

Companion library generalizations placed in `PaperLib/`:

- `PaperLib/Optimization/VariationalAnalysis/ProxRegularProjection.lean` — Hilbert-space extension of Bernard–Thibault (2005) Proposition 4.4 (local proximal-normal characterization and unique nearest points onto prox-regular sets and $C^2$ submanifolds without finite-dimensionality), plus $\ell^2(\mathbb{N})$ sphere and planar corner witnesses.
- `PaperLib/Optimization/VariationalAnalysis/ProjectionGraphicalLimit.lean` — Painlevé–Kuratowski set convergence (`VariationalAnalysis.IsSetSeqConvergent`), graphical convergence (`VariationalAnalysis.IsGraphicallyConvergent`, Rockafellar–Wets Definition 5.32), Rockafellar–Wets Exercise 5.35 (`P_{S^k} \xrightarrow{g} P_S \iff S^k \to S`), and product projection splitting on `WithLp 2 (E × F)`.

## Formalization Notes

- **Nontriviality hypotheses**: `Proposition 2.4`, `Theorem 3.1(iv)(a),(c)`, and `Theorem 4.1(iv)(a),(c)` require `Nontrivial X` (a sphere of positive radius in $\{0\}$ is empty, and $(0, 0, \gamma)$ with $\gamma \neq 0$ cannot be approximated in $\widetilde{C}_\alpha$ when $X = \{0\}$). The remaining cases (`Theorem 3.1(i)–(iii),(iv)(b)` and `Theorem 4.1(i)–(iii),(iv)(b)`) hold without `[Nontrivial X]`, and `Theorem 4.3` requires `1 \le n` (`[NeZero n]`).
- **Minor presentation notes in `submitted.tex`**:
  - In the proof of Proposition 2.4 (`submitted.tex:956-959`), Cases 2–3 omit the factor $2$ in $2\alpha\gamma$ and write $C_\alpha$ for $\widetilde{C}_\alpha$; the Lean formalization uses the exact defining equation $\|u_\alpha\|^2 - \|v_\alpha\|^2 = 2\alpha\gamma$ of $\widetilde{C}_\alpha$.
  - Example 3.2 (`submitted.tex:1598-1699`) sits in Section 3 before Section 4 (`\section{Further results}` at line `1710`). In `submitted.tex:1665,1684`, the comprehension dummy condition prints `u \in \mathbb{R}` where `x` is the bound variable; the Lean statements quantify over the actual variable.
  - Figure 1 (`submitted.tex:1702-1707`, `screenshot2.png`, absent from the source bundle) is a visualization of the five numerical projections already stated in Example 3.2, and Remarks 4.2 and 4.4 (`submitted.tex:1811-1814,1827-1828`) are historical remarks.
- **Supplementary remark on $C_\alpha$**: Proposition 2.3 in `submitted.tex` establishes projection existence and conical dependence for $\widetilde{C}_\alpha$. As a supplementary remark, `Papers.arxiv_2206_04878.prop2_3_hyperParaboloid_conical_counterexample` (`Papers/arxiv_2206_04878/Auxiliary.lean`) shows that conical dependence does not hold in general for the unrotated set $C_\alpha$.
