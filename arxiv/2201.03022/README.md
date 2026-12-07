# Generalized Bishop Frames on Curves in $\mathbb{E}^4$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Subaru Nomoto and Hiraku Nozawa, *"Generalized Bishop frames on curves on $\mathbb{E}^4$"* (`arXiv:2201.03022v1`, 2022-01-09; `main.tex`, compiled lines 1–1438).

## Formalization Notes

The notes below record statement and proof discrepancies observed in the compiled source `main.tex` (`arXiv:2201.03022v1`, lines 1–1438 up to `\end{document}`) during formalization under standard Lean axioms, together with compiling Lean counterexample witnesses and the verified adjusted formulations used in the formalization.

### 1. Tangent vector of the constant-curvature Type C curve (`main.tex:555`)

- **Source location**: `arXiv:2201.03022v1`, Section 2 (`main.tex`, lines 550–574).
- **Note**: Using the standing convention that moving frames consist of the **row** vectors of $Z : I \to \mathrm{O}(4)$ satisfying $Z' = X Z$ (`main.tex:160`), the source writes that $\exp(sX)$ is a generalized Bishop frame of type C on the explicit curve $\gamma(s)$ of lines 567–574 whose tangent vector is "the first column vector of $\exp(sX)$" (`main.tex:555`). In fact, $\gamma'(s)$ equals the **first row vector** of $\exp(sX)$, whereas column `0` disagrees with $\gamma'(s)$ (at $s = 0$, the second derivative of $\gamma$ is $(0, 2, 1, 0)$ while column `0` of $X$ is $(0, -2, -1, 0)$).
- **Lean witness**: `Papers.arxiv_2201_03022.col_zero_exp_constCurvTypeC_ne_deriv` (`Papers/arxiv_2201_03022/Characterizations.lean`) proves that column `0` of `NormedSpace.exp (s • typeCMatrix 2 1 1)` is not identically equal to `deriv constCurvTypeCCurve s`.
- **Verified repair**: `Papers.arxiv_2201_03022.frameRow_exp_constCurvTypeC_zero` proves that row `0` of `NormedSpace.exp (s • typeCMatrix 2 1 1)` equals `deriv constCurvTypeCCurve s` for all $s \in \mathbb{R}$, and `Papers.arxiv_2201_03022.admitsTypeCFrame_constCurvTypeCCurve` establishes that `constCurvTypeCCurve` is unit-speed, $2$-regular, and admits the constant-curvature Type C frame `typeCMatrix 2 1 1`.

### 2. Vanishing torsion point in the proof of Example 2.6 (`main.tex:590`)

- **Source location**: `arXiv:2201.03022v1`, Section 2, proof of Example 2.6 (`main.tex`, lines 590–592).
- **Note**: In arguing that $(\mathbb{T}, \mathbb{F}_1, \mathbb{F}_2)$ spans the hyperplane $H_+ = \{z = 0\}$ along $\gamma(\mathbb{R}_{\ge 0})$, the proof states that "the curvature and the torsion of the Frenet frame of $\gamma$ does not vanish on $\mathbb{R}_{>0}$." While $\gamma$ is $2$-regular everywhere (`isTwoRegularCurve_nonTypeFExampleCurve`, so curvature is nowhere vanishing), the vectors $(\mathbb{T}(s), \mathbb{T}'(s), \mathbb{T}''(s))$ in $H_+$ fail to remain linearly independent on all of $(0, \infty)$: the determinant of $(\mathbb{T}, \mathbb{T}', \mathbb{T}'')$ in coordinates $(0, 1, 3)$ is negative on $(0, 1/4]$ and positive at $s = 1$, hence vanishes at some $s_* \in (1/4, 1)$ where the torsion in $H_+$ vanishes.
- **Lean witness**: `Papers.arxiv_2201_03022.exists_pos_linearDependent_nonTypeFExampleTangent` (`Papers/arxiv_2201_03022/NonFrenetExample.lean`) exhibits $s \in (1/4, 1)$ at which `nonTypeFExampleTangent s`, `deriv nonTypeFExampleTangent s`, and `deriv (deriv nonTypeFExampleTangent) s` are linearly dependent.
- **Verified repair**: Restricting the linear-independence / nonvanishing-torsion step to $(0, 1/4)$ still forces $\mathbb{T}(s), \mathbb{F}_1(s), \mathbb{F}_2(s) \in H_+$ for all $s \in (0, 1/4)$ and hence at $s = 0$ by continuity (`Papers.arxiv_2201_03022.not_admitsTypeFFrame_nonTypeFExampleCurve` and `exists_twoRegularCurve_not_admitsTypeF`).

### 3. Support interval of $b_3$ vs $b_1$ in the proof of Proposition 4.1 (`main.tex:1175`)

- **Source location**: `arXiv:2201.03022v1`, Section 4, proof of Proposition 4.1 (`main.tex`, line 1175).
- **Note**: The proof writes that ${}^t\bm{b}$ is tangent to $e_1$ for $s < 0$, tangent to $e_2$ for $0 < s < 1$, and tangent to $e_3$ for $s > 1$. Under the explicit formulas for $b_1, b_2, b_3$ (`main.tex:1045–1059`), $\bm{b}(s)$ is tangent to $e_3$ only for $1 < s < 2$, vanishes at $s = 2$, and is tangent to $e_1$ for $s > 2$ (as subsequently used at `main.tex:1183`).
- **Lean witness**: `Papers.arxiv_2201_03022.noTypeCCurvature_two_lt_not_collinear_e3` (`Papers/arxiv_2201_03022/Examples.lean`) proves that for every $s > 2$, `noTypeCCurvature s` is not a scalar multiple of $e_3$.
- **Verified repair**: `Papers.arxiv_2201_03022.not_admitsTypeCFrame_of_noTypeCCurvature` partitions the real line across $(-\infty, 0)$, $(0, 1)$, $(1, 2)$, and $(2, \infty)$, completing Proposition 4.1 and Theorem 1.2 (`exists_regularCurve_not_admitsTypeC`).

## Source & Attribution

- **Title**: *Generalized Bishop frames on curves on $\mathbb{E}^4$* (`Generalized Bishop frames on curves on E^4`)
- **Author(s)**: Subaru Nomoto, Hiraku Nozawa (listed as Hiraku Nozawa, Subaru Nomoto in arXiv source metadata)
- **Copyright**: Copyright © 2022 Subaru Nomoto, Hiraku Nozawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.03022 (`arXiv:2201.03022`, `arXiv:2201.03022v1`); arXiv math.DG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, propositions, lemmas, theorems, corollaries, and separating curve examples in `main.tex` (up to `\end{document}` at line 1438; trailing post-`\end{document}` draft material at lines 1441–1490 is excluded) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

Foundational differential geometry of regular curves, arc-length reparametrization, $\mathbb{S}^1$ smooth angle lifting, orthogonal linear differential equations, adapted moving frames, Bishop's existence theorem, and the $\mathrm{O}(n)$ classification of Bishop frames are shared in `PaperLib.Geometry.DifferentialGeometry.BishopFrame`.

## Module Map

| Module | Contents | Source Correspondence |
|:--- |:--- |:--- |
| `Papers.arxiv-2201.03022` | Public umbrella exporting all paper modules | `main.tex` |
| `Papers.arxiv-2201.03022.Defs` | Generalized Bishop frames, Types B/C/D/F, Frenet frames, $\mathfrak{S}_3$ orbit partition of 16 nondegenerate patterns | Section 1 (Def. 1.1, Def. 1.3), Section 2 (16 patterns) |
| `Papers.arxiv-2201.03022.Characterizations` | Type D & Type C characterizations, Type F/2-regular implications, hyperplane corollary, constant-curvature Type C curve, separating curve `nonTypeDExampleCurve` | Section 1 (Thm. 1.2 first half), Section 2 (Prop. 2.1, Ex. 2.2, Cors. 2.3–2.4, Prop. 2.5) |
| `Papers.arxiv-2201.03022.NonFrenetExample` | Unit-speed $2$-regular curve `nonTypeFExampleCurve` admitting no Type F frame | Section 1 (Thm. 1.5), Section 2 (Ex. 2.6) |
| `Papers.arxiv-2201.03022.Examples` | Smooth Bishop curvature realization, non-Type C curve `noTypeCCurvature`, admissible Type C truncation `admissibleTypeCCurvature` | Section 1 (Thm. 1.2 second half), Section 4 (Prop. 4.1, concluding example) |
| `Papers.arxiv-2201.03022.Transformations` | Gauge ODE $G' = X_1 G - G X_0$, Type F $\to$ Type D and Type B $\to$ Type C transformations, $\mathrm{O}(3)$ Bishop classification, Type C & D existence on all $2$-regular curves, frame hierarchy | Section 1 (Thm. 1.4), Section 3 (Lem. 3.1, Prop. 3.2, Lem. 3.3, Lem. 3.4, Thm. 3.5, Cor. 3.6) |

## Verification

- Built and checked with `lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module` for `'Papers.arxiv_2201_03022'`.
- Three minor statement/proof discrepancies found in `arXiv:2201.03022v1` are documented with Lean counterexample witnesses and adjusted formulations in `## Formalization Notes`.
