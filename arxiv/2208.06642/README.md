# On the Formalization of the Heat Conduction Problem in HOL

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Elif Deniz, Adnan Rashid, Osman Hasan, and Sofiène Tahar,
*On the Formalization of the Heat Conduction Problem in HOL* (`arXiv:2208.06642`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the Formalization of the Heat Conduction Problem in HOL*
- **Author(s)**: Elif Deniz, Adnan Rashid, Osman Hasan, Sofiène Tahar
- **Copyright**: Copyright © 2022 Elif Deniz, Adnan Rashid, Osman Hasan, Sofiène Tahar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06642 (`arXiv:2208.06642v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Structure

All 14 definitions, 2 lemmas, and 13 theorems of `main.tex` are
formalized inside `namespace Papers.arxiv_2208_06642` on canonical `Mathlib` real calculus,
measure-theoretic interval integration, and infinite-series carriers:

- `Papers/arxiv_2208_06642/Preliminaries.lean` — Section 3 (`main.tex:94-155`): real derivative
  (`deriv`), iterated real derivative (`iteratedDeriv`), ordered infinite series (`RealSums`,
  `RealSummable`, `realInfsum`), and Theorem 1 (`alternative_infsum`).
- `Papers/arxiv_2208_06642/HeatEquation.lean` — Section 4 (`main.tex:157-250`): the
  one-dimensional heat operator (`heatOperator`), homogeneous heat equation (`HeatEquation`),
  additivity (Theorem 2), and scaling (Theorem 3).
- `Papers/arxiv_2208_06642/SeparationOfVariables.lean` — Section 5 (`main.tex:251-405`): separable
  solutions (`separable`), partial-to-ordinary derivative equivalences (Theorems 4–5), spatial and
  temporal ODEs and their general solutions (Theorems 6–7), boundary-condition constants
  (Theorems 8–9), and Fourier sine eigenmodes.
- `Papers/arxiv_2208_06642/GeneralizedSolution.lean` — Section 5 (`main.tex:406-506`): Fourier sine
  coefficients (`fourierSineCoefficient`), generalized series solution (`heatSolution`), dominating
  bound summability (Lemma 1), series summability and convergence (Lemma 2, Theorem 10),
  homogeneous Dirichlet boundary conditions, and analytic PDE satisfaction for arbitrary integrable
  initial data on `[0, L]` with `0 < L`, `0 < c`, `0 < t`.
- `Papers/arxiv_2208_06642/Derivatives.lean` — Section 5 (`main.tex:507-579`): time, first spatial,
  and second spatial derivatives of `heatSolution` (Theorems 11–13) together with concrete
  non-degenerate joint-hypothesis non-vacuity witnesses.
- `Papers/arxiv_2208_06642.lean` — umbrella module re-exporting all five modules.

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2208_06642.*`) |
| :--- | :--- |
| Definition 1 (`DEF:real_deriv`, L98–102) | `realDerivative` (`deriv`) |
| Definition 2 (`DEF:higher_real_deriv`, L105–111) | `higherRealDerivative` (`iteratedDeriv`) |
| Definition 3 (`DEF:real_sums`, L116–121) | `RealSums` |
| Definition 4 (`DEF:real_summability`, L126–130) | `RealSummable` |
| Definition 5 (`DEF:real_infsum`, L134–139) | `realInfsum` |
| Theorem 1 (`THM:alternative_infsum`, L150–155) | `alternative_infsum` |
| Definition 6 (`d6`, L200–203) | `HeatEquation` |
| Definition 7 (`d7`, L206–211) | `heatOperator` |
| Theorem 2 (`THM:linearity`, L215–232) | `heatOperator_add` |
| Theorem 3 (`THM:scalar`, L235–248) | `heatOperator_const_mul` |
| Definition 8 (`Separable`, L260–262) | `separable` |
| Theorem 4 (`THM:equivalence` / `t4`, L274–287) | `deriv_separable_time` |
| Theorem 5 (`THM:eqv_right` / `t5`, L289–303) | `iteratedDeriv_two_separable_space` |
| Definition 9 (`d9`, L336–342) | `FirstEquation` |
| Definition 10 (`d10`, L343–348) | `SecondEquation` |
| Definition 11 (`d11`, L350–354) | `firstEquationSol` |
| Definition 12 (`d12`, L356–360) | `secondEquationSol` |
| Theorem 6 (`THM:sol_diff1` / `t6`, L363–369) | `firstEquation_firstEquationSol` |
| Theorem 7 (`THM:sol_diff2` / `t7`, L372–378) | `secondEquation_secondEquationSol` |
| Theorem 8 (`THM:arb_a` / `t8`, L382–389) | `arb_const_a` |
| Theorem 9 (`THM:arb_b` / `t9`, L391–398) | `firstEquationSol_at_right_endpoint`, `arb_const_b` |
| Definition 13 (`d13`, L421–427) | `fourierSineCoefficient` |
| Definition 14 (`d14`, L437–444) | `heatSolution` |
| Theorem 10 (`THM:conv_gen` / `t10`, L461–474) | `convergence_heatSolution` |
| Lemma 1 (`THM:sum_bound` / `l1`, L476–489) | `summable_heatSolutionBound` |
| Lemma 2 (`THM:sum_gen` / `l2`, L492–504) | `summable_heatSolution` |
| Theorem 11 (`THM:deriv_gen` / `t11`, L508–527) | `deriv_heatSolution_time` |
| Theorem 12 (`THM:first_deriv` / `t12`, L531–549) | `deriv_heatSolution_space` |
| Theorem 13 (`THM:second_der` / `t13`, L551–576) | `second_deriv_heatSolution_space` |

Additional analytic results proved in `GeneralizedSolution.lean` and `Derivatives.lean` establish
directly from `0 < L`, `0 < c`, `0 < t`, and `IntervalIntegrable f volume 0 L` that `heatSolution`
satisfies termwise time and first/second spatial differentiation (`hasDerivAt_heatSolution_time`,
`hasDerivAt_heatSolution_space`, `hasDerivAt_deriv_heatSolution_space`), homogeneous Dirichlet
boundary conditions (`heatSolution_left_boundary`, `heatSolution_right_boundary`), and the
one-dimensional heat equation (`heatEquation_heatSolution`), alongside joint-hypothesis non-vacuity
witnesses (`heatSolution_joint_nonvacuity_witness`, `heatSolution_const_one_witness`).

## Formalization Notes

- **Theorem 9 printed argument-order discrepancy (`THM:arb_b`, `main.tex:396`, `arXiv:2208.06642`)**:
  In the displayed conclusion of Theorem 9, the arguments of `first_equation_sol` appear in
  permuted order `first_equation_sol x b A B = B * sin (b * L)` rather than the defining order
  `first_equation_sol A B x b` (`main.tex:352`). The literal permuted equality does not hold under
  the stated hypotheses; `Papers.arxiv_2208_06642.arb_const_b_literal_arg_order_counterexample`
  exhibits a concrete witness at `A = 0`, `B = 1`, `x = L = π`, `b = 1` where all three hypotheses
  hold while `firstEquationSol π 1 0 1 = π ≠ 0`. With the intended argument order,
  `Papers.arxiv_2208_06642.firstEquationSol_at_right_endpoint` proves
  `firstEquationSol A B x b = B * Real.sin (b * L)` from `x = L` and `A = 0` alone, and
  `Papers.arxiv_2208_06642.arb_const_b` deduces the boundary condition `B * Real.sin (b * L) = 0`
  discussed in the surrounding text (`main.tex:381`).
- **Strictly stronger Lean generalizations**:
  - `separable` omits the unused parameter `u` appearing in `main.tex:261`.
  - Theorems 3, 4, and 5 (`heatOperator_const_mul`, `deriv_separable_time`,
    `iteratedDeriv_two_separable_space`) hold unconditionally in `Mathlib` because scalar
    multiplication commutes with `deriv` and `iteratedDeriv` over `ℝ`.
  - Theorem 2 (`heatOperator_add`) weakens `[A1]`, `[A2]`, `[A5]`, `[A6]` to differentiability at
    the evaluation point `(x, t)` while retaining `[A3]`, `[A4]`.
  - Theorems 11 and 12 (`deriv_heatSolution_time`, `deriv_heatSolution_space`) weaken `[A1]` to
    convergence on a neighborhood of the differentiation point and `[A2]` to convergence at the
    evaluation point, allowing direct instantiation on arbitrary integrable initial data for `t > 0`.
  - Theorem 13 (`second_deriv_heatSolution_space`) omits the redundant assumption `[A3]` because
    pointwise convergence of the second-derivative sine series (`[A4]`) implies `w² |a_w| → 0` via
    the Cantor–Lebesgue lemma, which together with `[A1]` and `[A2]` establishes spatial
    differentiability of `u(·, t)` at every `y ∈ ℝ`.
- **Minor LaTeX typographical slips**: Missing quantifier variables, asterisks, or balancing
  parentheses in the typeset HOL Light displays (`main.tex:118-120, 129, 153, 218, 238, 471,
  523-525, 538-541`) are formalized using the unambiguous formulas from the definitions and prose.
