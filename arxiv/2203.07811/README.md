# Global Properties of Eigenvalues of Parametric Rank-One Perturbations II (`arXiv:2203.07811`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line references below refer to the compiled LaTeX source
`Erratum_2021_12_13_arXiv_version.tex` of André C.M. Ran and
Michał Wojtylak, *"Global properties of eigenvalues of parametric rank one perturbations for
unstructured and structured matrices II"*, `arXiv:2203.07811` (2022). The main structural results
(Theorem 1 and Corollary 3) hold without modification; the three items below concern minor
indexing, decimal, and arithmetic slips in Remark 2 and Section 4's illustrative examples.

1. **Index $\kappa = 1$ instead of $\kappa = 0$ when $v^* u \neq 0$ (Remark 2, line 149; Example 5, line 375)**:
   - *Source statement*: Remark 2 (line 149) states that when $v^* u \neq 0$, *"in Theorem 1 we have generically $\kappa = 1$"*, and Example 5 (line 375) takes $A = \mathrm{diag}(1, 0.5, 1.5)$ and $u = v = (0, 1, 1)^T$ and writes *"Then $\kappa = 1$ and $p_{uv}(\lambda) = 2(\lambda - 1)^2$."*
   - *Discrepancy*: Under Eq. (3) (line 98) of Theorem 1 — namely $v^* u = \cdots = v^* A^{\kappa - 1} u = 0$ and $v^* A^\kappa u \neq 0$ for $\kappa \in \{0, \dots, l - 1\}$ — the condition $v^* u = v^* A^0 u \neq 0$ corresponds to $\kappa = 0$ rather than $\kappa = 1$ (consistent with Remark 6 on line 385, *"in the generic case, when $\kappa = 0$"*). In Example 5, $v^* u = 2 \neq 0$ and $v^* A u = 2 \neq 0$, so $\kappa = 0$, matching $l = 3$, $\deg p_{uv} = l - \kappa - 1 = 2$, and $\kappa + 1 = 1$ diverging eigenvalue.
   - *Lean verification*: `Papers.arxiv_2203_07811.remark1_kappa_erratum` and `Papers.arxiv_2203_07811.example1_moments_and_perturbPoly` in `Papers/arxiv_2203_07811/Examples.lean` verify on Example 5's genuine $3 \times 3$ matrix carrier that the condition $v^* u = 0$ required for $\kappa = 1$ fails (`v^* u = 2 ≠ 0`), while Theorem 1's hypothesis Eq. (3) holds with $\kappa = 0$ and yields $p_{uv}(\lambda) = 2(\lambda - 1)^2$.

2. **Value of $c_1$ and decimal approximation of $b_2(\zeta_2)$ in Example 7 (Section 4, lines 425, 436–437, 447)**:
   - *Source statement*: For $A = \mathrm{diag}(-1, 0, 1)$, $u = (1, 1, 1)^T$, and $v = (1, 2, 3)^T$:
     - Line 425 reports $b_2(\zeta_2) \approx -0.062$ (and $+0.062 e^{2i\theta}$ in $\Gamma_2(\theta)$) for $\zeta_2 = -\frac{1}{6} - \frac{\sqrt{13}}{6}$.
     - Line 436 reports $c_{-1} = 6$, $c_0 = \frac{1}{3}$, and $c_1 = \frac{23}{216}$ (giving $\frac{23}{216} e^{-i\theta}$ at $t = 1$ on line 437 and $\frac{46}{216} e^{-i\theta}$ at $t = \frac{1}{2}$ on line 447).
   - *Discrepancy*:
     - Evaluating Theorem 1(iv)'s formula $b_2(\zeta_2) = -a_3(\zeta_2) / a_2(\zeta_2)^3$ gives the exact algebraic value $b_2(\zeta_2) = -\frac{7}{1944} - \frac{241\sqrt{13}}{328536} \approx -0.006246$, so a zero after the decimal point was omitted in $-0.062$.
     - Evaluating Theorem 1(iii) (and Remark 6, line 387) with $\kappa = 0$, $v^* u = 6$, $v^* A u = 2$, and $v^* A^2 u = 4$ gives
       $$c_1 = \frac{1}{(v^* u)^2}\left(v^* A^2 u - \frac{(v^* A u)^2}{v^* u}\right) = \frac{1}{36}\left(4 - \frac{4}{6}\right) = \frac{5}{54} = \frac{20}{216}$$
       (and $c_1 t^{-1} = \frac{10}{54} = \frac{40}{216}$ at $t = \frac{1}{2}$) rather than $\frac{23}{216}$ (and $\frac{46}{216}$).
   - *Lean verification*: `Papers.arxiv_2203_07811.example2_root_coefficients` and `Papers.arxiv_2203_07811.example2_infty_coeffs_and_erratum` in `Papers/arxiv_2203_07811/Examples.lean` prove both exact formulas, enclose $b_2(\zeta_2) \in (-0.0063, -0.0062)$ (disproving $|b_2(\zeta_2) - (-0.062)| < 0.05$), and prove $c_1 = \frac{5}{54} \neq \frac{23}{216}$ (and $c_1 / (1/2) = \frac{5}{27} \neq \frac{46}{216}$).

3. **Coefficient $c_1$ and polar correction sign in Example 8 (Section 4, lines 459, 465–466)**:
   - *Source statement*: For $A = \mathrm{diag}(-1, 0, 1)$, $u = (1, 1, 1)^T$, and $v = (1, -\frac{1}{2}, -\frac{1}{2})^T$ (where $v^* u = 0$, $v^* A u = -\frac{3}{2}$, $v^* A^2 u = \frac{1}{2}$, $v^* A^3 u = -\frac{3}{2}$, $\kappa = 1$), line 459 reports $c_1 = \frac{-5\sqrt{2}}{24\sqrt{3}} i$, and lines 465–466 write the two-term polar approximation as
     $$-\frac{1}{6} \pm \left(\sqrt{\frac{3}{2}}\sqrt{t}\bigl(-\sin(\tfrac{1}{2}\theta) + i\cos(\tfrac{1}{2}\theta)\bigr) - \frac{1}{\sqrt{t}}\frac{5\sqrt{2}}{24\sqrt{3}}\bigl(\sin(-\tfrac{1}{2}\theta) - i\cos(-\tfrac{1}{2}\theta)\bigr)\right).$$
   - *Discrepancy*: Substituting $\kappa = 1$, $v^* A u = -\frac{3}{2}$, $v^* A^2 u = \frac{1}{2}$, $v^* A^3 u = -\frac{3}{2}$, and principal root $c_{-1} = (-\frac{3}{2})^{1/2} = \sqrt{\frac{3}{2}} i$ into Theorem 1(iii) gives
     $$v^* A^3 u - \frac{3}{4}\frac{(v^* A^2 u)^2}{v^* A u} = -\frac{3}{2} - \frac{3}{4}\cdot\frac{1/4}{-3/2} = -\frac{3}{2} + \frac{1}{8} = -\frac{11}{8},$$
     and therefore
     $$c_1 = \frac{1}{2}\cdot\frac{1}{(-3/2)(\sqrt{3/2}\,i)}\left(-\frac{11}{8}\right) = -\frac{11\sqrt{2}}{24\sqrt{3}}\,i$$
     rather than $-\frac{5\sqrt{2}}{24\sqrt{3}} i$. Moreover, for any square root $w^{-1} = \pm \sqrt{t} e^{i\theta/2}$ of $\tau = t e^{i\theta}$ ($t > 0$), since $(-i) e^{-i\theta/2} = +(\sin(-\theta/2) - i\cos(-\theta/2))$, the $c_1 w$ correction inside the $\pm(\cdots)$ bracket carries a $+$ sign:
     $$-\frac{1}{6} \pm \left(\sqrt{\frac{3}{2}}\sqrt{t}\bigl(-\sin(\tfrac{1}{2}\theta) + i\cos(\tfrac{1}{2}\theta)\bigr) + \frac{1}{\sqrt{t}}\frac{11\sqrt{2}}{24\sqrt{3}}\bigl(\sin(-\tfrac{1}{2}\theta) - i\cos(-\tfrac{1}{2}\theta)\bigr)\right).$$
   - *Lean verification*: `Papers.arxiv_2203_07811.example3_infty_coeffs_and_erratum` in `Papers/arxiv_2203_07811/Examples.lean` proves $c_1 = -\frac{11\sqrt{2}}{24\sqrt{3}} i \neq -\frac{5\sqrt{2}}{24\sqrt{3}} i$, proves the repaired polar identity for all $t > 0$, $\theta \in \mathbb{R}$, and $w$ satisfying $(t e^{i\theta}) w^2 = 1$, and disproves the source display at $t = 4$, $\theta = 0$ for both sign branches $s = \pm 1$.

## Source & Attribution

- **Title**: *Global properties of eigenvalues of parametric rank one perturbations for unstructured and structured matrices II*
- **Author(s)**: Andre Ran, Michal Wojtylak
- **Copyright**: Copyright © 2022 Andre Ran, Michal Wojtylak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.07811 (`arXiv:2203.07811v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This directory formalizes André C.M. Ran and Michał Wojtylak's preprint `arXiv:2203.07811`
(`Erratum_2021_12_13_arXiv_version.tex`), which studies the
asymptotic behavior as $|\tau| \to \infty$ of the eigenvalues of parametric rank-one matrix
perturbations
$$B(\tau) = A + \tau u v^*, \qquad A \in \mathbb{C}^{n \times n},\quad u, v \in \mathbb{C}^n,$$
in terms of the minimal polynomial $m_A(\lambda)$ of degree $l$, the scalar resolvent form
$Q(\lambda) = v^* (\lambda I_n - A)^{-1} u$, and the perturbation polynomial
$p_{uv}(\lambda) = v^* m_A(\lambda) (\lambda I_n - A)^{-1} u$.

All definitions, propositions, remarks, examples, Theorem 1 (degenerate case and parts (i)–(iv)),
and Corollary 3 of `arXiv:2203.07811` are formalized inside `namespace Papers.arxiv_2203_07811`
on Mathlib's `Matrix n n ℂ`, `spectrum ℂ`, `minpoly ℂ`, `Matrix.charpoly`, `ℂ[X]`, and
`PowerSeries ℂ` carriers, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero external axioms or `megatheorem`s.

Figures 1–5 in Section 4 (`onemoreex`, `plaatje8`, `plaatje9`, `newexample2`, `newexample3a`,
`newexample4a`, `newexample5a`) are numerical illustrations of the concrete $3 \times 3$ diagonal
matrices in Examples 5, 7, and 8; all mathematical statements, algebraic formulas, certified numerical
enclosures, and polar expansions underlying those examples are formalized symbolically in
`Papers/arxiv_2203_07811/Examples.lean`. Minor indexing and arithmetic slips in Remark 2 and
Examples 5, 7, and 8 are documented with compiling counterexamples and exact amended statements in
`## Formalization Notes`.

## Section-to-Module Correspondence

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2203_07811.*`) |
| --- | --- | --- |
| Root export | `Papers/arxiv_2203_07811.lean` | Re-exports all seven submodules |
| §1 Introduction & Preliminaries: $B(\tau)$, $Q(\lambda)$, $p_{uv}(\lambda)$, Eq. (1), Proposition 2 multiplicity criterion & geometric multiplicity $1$, Theorem 1 degenerate case & part (i) | `Papers/arxiv_2203_07811/Preliminaries.lean` | `perturbMatrix`, `resolventForm`, `resolventMoment`, `perturbPoly`, `charpolyCofactor`, `det_sub_perturbMatrix_eq`, `charpoly_perturbMatrix`, `hasFPowerSeriesOnBall_resolventForm`, `rootMultiplicity_charpoly_perturbMatrix_eq_iff`, `finrank_ker_perturbMatrix_eq_one`, `perturbPoly_eq_zero_and_spectrum_eq`, `natDegree_perturbPoly_eq` |
| §2 Theorem 1(iv), alternative $b_2$ formula, finite-root asymptotic curves & monodromy | `Papers/arxiv_2203_07811/PuiseuxRoots.lean` | `puiseuxRootCoeffOne`, `puiseuxRootCoeffTwoWith`, `puiseuxRootCoeffTwo`, `puiseuxRootCoeffTwo_eq_cpow`, `analyticOrderAt_resolventForm_eq`, `resolventMoment_succ_ne_zero`, `exists_puiseux_branch_at_root`, `exists_eigenvalues_puiseux_at_root`, `exists_root_curve_asymptotic`, `polar_monodromy_at_root` |
| §2 Theorem 1(iii) coefficients $c_{-1}, c_0, c_1$ & analytic local Puiseux branch at $\tau = \infty$ | `Papers/arxiv_2203_07811/PuiseuxInftyBranch.lean` | `puiseuxInftyCoeffNegOne`, `puiseuxInftyCoeffZero`, `puiseuxInftyCoeffOneWith`, `puiseuxInftyCoeffOne`, `puiseuxInftyCoeffOne_eq_cpow`, `exists_puiseux_branch_at_infty` |
| §2 Theorem 1(iii) $\kappa + 1$ diverging eigenvalues & Remark 4 polar asymptotic / cyclic monodromy | `Papers/arxiv_2203_07811/PuiseuxInfty.lean` | `exists_eigenvalues_puiseux_at_infty`, `exists_eigenvalues_puiseux_at_infty_roots`, `polar_asymptotic_and_monodromy_at_infty` |
| §2 Theorem 1(ii) convergence of $l - \kappa - 1$ eigenvalues of $B(\tau)$ to roots of $p_{uv}$ | `Papers/arxiv_2203_07811/RootConvergence.lean` | `eventually_countP_roots_minpoly_sub_ball`, `eventually_countP_roots_perturbMatrix_ball`, `tendsto_eigenvalues_roots_perturbPoly` |
| §2 Definition of $\sigma(A, u, v; t)$, Corollary 3, and bundled Theorem 1 | `Papers/arxiv_2203_07811/AsymptoticCurves.lean` | `exists_infty_curve_asymptotic`, `circlePerturbSpectrum`, `cor_curves_circlePerturbSpectrum`, `theorem1_rank_one_perturbation` |
| §4 Remark 6 ($\kappa = 0$, $k = 1$) and Examples 5, 7, and 8 (common root, $\kappa = 0$, $\kappa = 1$) | `Papers/arxiv_2203_07811/Examples.lean` | `remark3_kappa_zero`, `remark3_k_one`, `exampleOneA`, `exampleOneVec`, `example1_moments_and_perturbPoly`, `remark1_kappa_erratum`, `example1_eigenvalues_behavior`, `exampleTwoA`, `exampleTwoU`, `exampleTwoV`, `example2_moments_and_perturbPoly`, `example2_root_coefficients`, `example2_infty_coeffs_and_erratum`, `exampleThreeV`, `example3_moments_and_perturbPoly`, `example3_infty_coeffs_and_erratum` |
