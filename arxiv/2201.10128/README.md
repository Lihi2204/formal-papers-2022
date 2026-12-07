# Comparison of Ising Models Under Change of Apriori Measure (`arXiv:2201.10128v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of José Madrid, Barry Simon, and Daniel R. Wells, *Comparison of Ising Models Under Change of Apriori Measure* (`arXiv:2201.10128v1`).

## Formalization Notes

All citations below refer to the compiled LaTeX source of José Madrid, Barry Simon, and Daniel R. Wells, *Comparison of Ising Models Under Change of Apriori Measure*, `arXiv:2201.10128v1` (`main.tex`).

### 1. Endpoint $\lambda = 1$ in Example 3.3 (Eq. (3.15))

- **Compiled source statement**: In Example 3.3, for the three-point family $d\mu_\lambda = \frac{\lambda}{2}(\delta_1 + \delta_{-1}) + (1 - \lambda)\delta_0$ with $0 \le \lambda \le 1$, Eq. (3.15) writes
  $$T_-(\lambda) = \begin{cases} \sqrt{\lambda}, & \text{if } \lambda \le \tfrac{1}{2}, \\ \sqrt{\tfrac{1}{2}}, & \text{if } \lambda \ge \tfrac{1}{2}. \end{cases}$$
- **Note**: At the upper endpoint $\lambda = 1$, the point mass at $0$ vanishes ($1 - \lambda = 0$), so $\mu_1 = b_1 = \frac{1}{2}(\delta_1 + \delta_{-1})$ and the inequality $\langle (x^2 - T^2)^{2m+1} \rangle_1 = (1 - T^2)^{2m+1} \ge 0$ holds for all $0 \le T \le 1$. Thus $T_-(1) = 1 \ne \sqrt{1/2}$. (At the lower endpoint $\lambda = 0$, $\mu_0 = \delta_0$, which is excluded from Theorem 3.1.)
- **Formalization & counterexample**:
  - Endpoint counterexample: `Papers.arxiv_2201_10128.wellsLowerThreshold_threePointMeasure_one` in [`ComparisonTheorem.lean`](Papers/arxiv_2201_10128/ComparisonTheorem.lean) proves `wellsLowerThreshold (threePointMeasure 1) = 1`.
  - Amended statement: `Papers.arxiv_2201_10128.wellsLowerThreshold_threePointMeasure` proves the formula on the open interval $0 < \lambda < 1$.

### 2. Lower Summation Index in Theorem A.1 (Eq. (A.2))

- **Compiled source statement**: Theorem A.1 assumes $N \ge 1$, a non-negative, continuous, strictly monotone increasing, convex function $\psi$ on $[0, 1]$ with grid average $\overline{\psi} = (N+1)^{-1} \sum_{j=0}^N \psi(j/N)$, and a continuous odd function $\Phi$ on $[-\|\psi\|_\infty, \|\psi\|_\infty]$ whose restriction to $[0, \|\psi\|_\infty]$ is convex, and states in Eq. (A.2):
  $$\sum_{j=1}^N \Phi\!\left(\psi\!\left(\tfrac{j}{N}\right) - \overline{\psi}\right) \ge 0.$$
- **Note**: Because $\Phi$ is only required to be odd, continuous, and convex on $[0, M]$ (without requiring $\Phi \ge 0$ on $[0, M]$), the $j = 0$ term $\Phi(\psi(0) - \overline{\psi}) = -\Phi(\overline{\psi} - \psi(0))$ can be strictly positive, making the truncated sum over $j = 1, \dots, N$ strictly negative. For example, taking $N = 1$, $\psi(x) = x$, and $\Phi(t) = -t$ satisfies every hypothesis of Theorem A.1, has $\overline{\psi} = 1/2$, and yields $\sum_{j=1}^1 \Phi(\psi(j/1) - \overline{\psi}) = \Phi(1/2) = -1/2 < 0$, whereas the full $(N+1)$-term sum over $j = 0, \dots, N$ vanishes.
- **Formalization & counterexample**:
  - Counterexample: `Papers.arxiv_2201_10128.majorization_bound_half_grid_pos_counterexample` in [`Majorization.lean`](Papers/arxiv_2201_10128/Majorization.lean) exhibits `N = 1`, `ψ(x) = x`, `Φ(t) = -t`, `M = 1` satisfying all hypotheses of Theorem A.1 with $\sum_{j=1}^N \Phi(\psi(j/N) - \overline{\psi}) < 0$.
  - Amended statements: `Papers.arxiv_2201_10128.majorization_bound_half_grid` proves $\sum_{j=0}^N \Phi(\psi(j/N) - \overline{\psi}) \ge 0$ under the exact hypotheses of Theorem A.1, and `Papers.arxiv_2201_10128.majorization_bound_half_grid_pos` proves the $j = 1, \dots, N$ bound Eq. (A.2) under the mild additional condition $\Phi \ge 0$ on $[0, M]$ (which holds for $\Phi(t) = t^{2m+1}$ used in Section 6).

### 3. Upper Grid-Average Bound in Theorem A.2 (Eq. (A.4))

- **Compiled source statement**: Theorem A.2 considers an integer $N \ge 2$, an even continuous convex function $\psi$ on $[-1, 1]$ with $\overline{\psi} = (2N+1)^{-1} \sum_{j=-N}^N \psi(j/N)$, and an odd continuous function $\Phi$ convex on $[0, \|\psi\|_\infty]$, assuming Eq. (A.4) ($2\psi(1) + \psi(0) + 2\psi(1/N) \ge 5\overline{\psi}$) and, for odd $N$, Eq. (A.5) ($\psi(\frac{1}{2} + \frac{1}{2N}) \le \overline{\psi}$). In the proof of Theorem A.2, the authors write: *"by the second inequality of Eq. (A.16), we have that $w_1 = x_1 \ge y_1$"*, where $x_1 = \psi(1) - \overline{\psi}$ and $y_1 = \overline{\psi} - \psi(0)$.
- **Note**: Inequality Eq. (A.16) ($\overline{\psi} \le \frac{1}{2}(\psi(0) + \psi(1))$) was proved in Proposition A.6 for the $(N+1)$-point half-grid average $(N+1)^{-1}\sum_{j=0}^N \psi(j/N)$, where $j = 0$ and $j = N$ carry equal weight. For the $(2N+1)$-point symmetric grid average $\overline{\psi} = (2N+1)^{-1}\sum_{j=-N}^N \psi(j/N)$, the midpoint $j = 0$ has multiplicity $1$ while each $j \ge 1$ has multiplicity $2$, so $\overline{\psi}$ can exceed $\frac{1}{2}(\psi(0) + \psi(1))$ even when Eq. (A.4) and Eq. (A.5) hold. Taking $N = 2$, $\psi(x) = \max(\frac{4}{5}|x|, \frac{6}{5}|x| - \frac{1}{5})$, and $\Phi(t) = t^5$ gives $\psi(0) = 0$, $\psi(1/2) = 2/5$, $\psi(1) = 1$, and $\overline{\psi} = \frac{1}{5}(0 + \frac{4}{5} + 2) = \frac{14}{25} > \frac{1}{2}$, so $2\psi(1) + \psi(0) + 2\psi(1/2) = \frac{14}{5} = 5\overline{\psi}$ (Eq. (A.4) holds with equality), while $\sum_{j=-2}^2 (\psi(j/2) - \overline{\psi})^5 = -\frac{217770}{9765625} = -\frac{43554}{1953125} < 0$.
- **Formalization & counterexample**:
  - Counterexample: `Papers.arxiv_2201_10128.majorization_bound_symmetric_grid_counterexample` in [`Majorization.lean`](Papers/arxiv_2201_10128/Majorization.lean) exhibits `N = 2`, $\psi(x) = \max(\frac{4}{5}|x|, \frac{6}{5}|x| - \frac{1}{5})$, and $\Phi(t) = t^5$ satisfying all hypotheses of Theorem A.2 with $\sum_{j=-N}^N \Phi(\psi(j/N) - \overline{\psi}) < 0$.
  - Amended statement: `Papers.arxiv_2201_10128.majorization_bound_symmetric_grid` proves Eq. (A.6) under the additional hypothesis $2\overline{\psi} \le \psi(0) + \psi(1)$ (which holds for $\psi(x) = (Sx)^2$, where $\overline{\psi} = \frac{1}{3}S(S+1) \le \frac{1}{2}S^2$ for all $S \ge 2$).

## Source & Attribution

- **Title**: *Comparison of Ising Models Under Change of Apriori Measure*
- **Author(s)**: José Madrid, Barry Simon, Daniel R. Wells
- **Copyright**: Copyright © 2022 José Madrid, Barry Simon, Daniel R. Wells (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.10128 (`arXiv:2201.10128v1`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem, proposition, lemma, corollary, and example in Sections 1–6 and Appendix A of `arXiv:2201.10128v1` (`main.tex`) is formalized and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- All declarations live inside `namespace Papers.arxiv_2201_10128` across the modules under [`Papers/arxiv_2201_10128/`](Papers/arxiv_2201_10128/).
- Three minor statement/proof boundary conditions in `arXiv:2201.10128v1` (the $\lambda = 1$ endpoint in Example 3.3, the $j = 0$ summand in Theorem A.1, and the upper grid-average inequality in Theorem A.2) are documented with sharp amended theorems and compiling Lean counterexamples in `## Formalization Notes`.

## Module Map

| Source Section | Module | Main Formalized Results |
|:--- |:--- |:--- |
| Appendix A (Theorems A.1–A.3, Propositions A.4 & A.6, Lemma A.5, Example A.7) | [`Majorization.lean`](Papers/arxiv_2201_10128/Majorization.lean) | `Majorizes`, `karamata_inequality` (Theorem A.3), `majorizes_of_single_crossing` (Proposition A.4), `convex_symmetric_pair_le` (Lemma A.5), `grid_average_bounds` & `grid_average_strict_bounds` (Proposition A.6), `majorization_bound_half_grid` & `majorization_bound_half_grid_pos` (Theorem A.1), `majorization_bound_symmetric_grid` (Theorem A.2), `example_spin6_majorizes` (Example A.7), plus counterexamples `majorization_bound_half_grid_pos_counterexample` and `majorization_bound_symmetric_grid_counterexample` |
| Sections 1–2 (Theorems 2.1–2.5) | [`GinibreWells.lean`](Papers/arxiv_2201_10128/GinibreWells.lean) | `IsGinibreSystem`, `ginibreCone`, `WellsDominates`, `WellsDominatesReal`, `ginibre_G1`, `ginibre_prod_identity` (Theorem 2.1), `isGinibreSystem_ginibreCone`, `isGinibreSystem_pi` (Theorem 2.2), `gibbsMeasure`, `isGinibreSystem_gibbsMeasure` (Theorem 2.3), `isGinibreSystem_of_even` (Theorem 2.4), `wellsDominates_ginibreCone`, `wellsDominates_pi`, `wellsDominates_gibbsMeasure_ae`, `integral_le_of_wellsDominates` (Theorem 2.5) |
| Corollary 2.6 & Section 3 (Theorem 3.1, Lemma 3.2, Example 3.3) | [`ComparisonTheorem.lean`](Papers/arxiv_2201_10128/ComparisonTheorem.lean) | `IsingDominates`, `isingDominates_of_wellsDominatesReal` (Corollary 2.6), `scaleMeasure`, `bernoulliMeasure`, `integral_mul_ge_of_sign_change_mono` (Lemma 3.2), `wellsLowerThreshold` ($T_-$), `wellsUpperThreshold` ($T_+$), `IsCanonicalLowerBound`, `wells_comparison_theorem` (Theorem 3.1), `threePointMeasure`, `wellsLowerThreshold_threePointMeasure`, `wellsLowerThreshold_threePointMeasure_one`, `not_isCanonicalLowerBound_threePointMeasure_two_thirds`, `isCanonicalLowerBound_threePointMeasure_of_le_half` (Example 3.3) |
| Section 4 (Proposition 4.1, Eqs. (4.1)–(4.6)) | [`TransitionBounds.lean`](Papers/arxiv_2201_10128/TransitionBounds.lean) | `pairFerromagneticNegH`, `pairGibbsMeasure`, `pairGibbsSpinMonomial`, `pairGibbsTwoPoint`, `pairGibbsSpinMonomial_scaleMeasure` (Eq. (4.2)), `pairGibbsSpinMonomial_ge_of_wellsDominatesReal_scaleMeasure` (Eq. (4.3)), `twoPointFreeBC`, `highTempDecaySet`, `criticalTemp` (Eq. (4.1)), `criticalTemp_ge_of_wellsDominatesReal_scaleMeasure` (Eq. (4.4)), `criticalTemp_ge_wellsLowerThreshold_sq_mul` (Eq. (4.5)), `criticalTemp_ge_second_moment_mul` (Eq. (4.6)), `criticalTemp_le_wellsUpperThreshold_sq_mul` |
| Section 5 (Theorem 5.1, Lemmas 5.2–5.3, Eqs. (5.1)–(5.15)) | [`DVectorModel.lean`](Papers/arxiv_2201_10128/DVectorModel.lean) | `dVectorComponentMeasure` ($\mu_D$, Eq. (5.1)), `integral_dVectorComponentMeasure_eq_betaMeasure`, `integral_sq_dVectorComponentMeasure` (Eq. (5.2)), `integral_le_iff_measure_Ici_le` (Lemma 5.2), `integral_odd_mul_skewed_nonneg` (Lemma 5.3), `isCanonicalLowerBound_dVectorComponentMeasure` (Theorem 5.1), `criticalTemp_dVectorComponentMeasure_ge` |
| Section 6 & Theorem 4.2 (Theorems 6.1–6.2, Corollaries 6.3–6.4) | [`SpinS.lean`](Papers/arxiv_2201_10128/SpinS.lean) | `spinMeasure` ($\mu_S$), `normSpinMeasure` ($\tilde{\mu}_S$), `spinMatX`/`spinMatY`/`spinMatZ`, Casimir identity `spinMatX_sq_add_spinMatY_sq_add_spinMatZ_sq` (Eq. (6.3)), `integral_sq_normSpinMeasure` (Theorem 6.1), `sum_spin_odd_moment_nonneg` (Theorem 6.2) and `sum_spinOne_odd_moment_nonpos`, `isCanonicalLowerBound_normSpinMeasure` (Corollary 6.3), `criticalTemp_normSpinMeasure_ge` (Corollary 6.4), `griffiths_criticalTemp_odd_lower_bound`, `griffiths_criticalTemp_bounds`, `criticalTemp_lower_factor_improvements` (Theorem 4.2) |
