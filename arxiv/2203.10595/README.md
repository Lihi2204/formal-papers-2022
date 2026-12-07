# On the Fragility of the Basis on the Hamilton-Jacobi-Bellman Equation in Economic Dynamics (`arXiv:2203.10595v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Yuhki Hosoya's *On the Fragility of the Basis on the Hamilton-Jacobi-Bellman Equation in Economic Dynamics* (`arXiv:2203.10595v4`, 2022; published in *Journal of Mathematical Economics*, 2024), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the Fragility of the Basis on the Hamilton-Jacobi-Bellman Equation in Economic Dynamics*
- **Author(s)**: Yuhki Hosoya
- **Copyright**: Copyright © 2022 Yuhki Hosoya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10595 (`arXiv:2203.10595v4`); DOI: https://doi.org/10.1016/j.jmateco.2024.102940; arXiv econ.TH (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, regularity and ODE prerequisites (including scalar concave subdifferentials, Aleksandrov almost-everywhere second differentiability, and the Cauchy–Peano local existence and global forward continuation theorems), and all numbered results (`Proposition 1`, `Theorem 1`, `Lemma 1`, `Theorem 2`, `Theorem 3`, and `Proposition 2`) are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 3's informal textbook heuristic derivation (and why its $o(t)$ interchange fails) is analytical commentary motivating `Theorem 1` rather than a theorem statement.

## Module Structure

- [`Papers/arxiv_2203_10595.lean`](Papers/arxiv_2203_10595/): root module importing all paper submodules.
- [`Papers/arxiv_2203_10595/Defs.lean`](Papers/arxiv_2203_10595/Defs.lean): model assumptions (`AssumptionR`, `AssumptionU`, `AssumptionF`), discounted utility integral (`IntegralDefined`, `discountedUtility`), admissible paths (`IsAdmissible`), value function (`valueFunction`, `valueFunctionReal`), optimal solutions (`IsOptimalSolution`), HJB Hamiltonian (`hjbHamiltonian`), classical solutions (`IsClassicalHJBSolution`), viscosity solutions (`IsViscosityHJBSubsolution`, `IsViscosityHJBSupersolution`, `IsViscosityHJBSolution`), and the differentiability-implies-HJB property (`IsViscosityHJBSolution.hjbHamiltonian_deriv_eq_of_differentiableAt`).
- [`Papers/arxiv_2203_10595/ExampleOne.lean`](Papers/arxiv_2203_10595/ExampleOne.lean): `Proposition 1` (`proposition1_part1`, `proposition1_part2`, `proposition1_part3`, `proposition1`) for $\rho > 0$, $u(c) = c$, and $f(k) = \sqrt{k}$.
- [`Papers/arxiv_2203_10595/Bellman.lean`](Papers/arxiv_2203_10595/Bellman.lean): path concatenation (`concatFun`), dynamic programming evaluations `EVAL6` (`eval6_bellman_ineq`) and `EVAL7` (`eval7_bellman_eq`), and concavity of the finite value function (`valueFunctionReal_concaveOn`).
- [`Papers/arxiv_2203_10595/RegularityHelpers.lean`](Papers/arxiv_2203_10595/RegularityHelpers.lean): concave subgradient bounds, small-time constant-consumption trajectories (`exists_const_c_traj`), and admissibility of interval concatenations.
- [`Papers/arxiv_2203_10595/ValueDifferentiabilityInterior.lean`](Papers/arxiv_2203_10595/ValueDifferentiabilityInterior.lean): interior differentiability of $\bar{V}$ at points where an optimal trajectory has strictly positive consumption (`valueFunctionReal_differentiableAt_of_cstar_pos`).
- [`Papers/arxiv_2203_10595/ValueDifferentiabilityBoundary.lean`](Papers/arxiv_2203_10595/ValueDifferentiabilityBoundary.lean): boundary differentiability of $\bar{V}$ at points where optimal consumption starts at $c^*(0) = 0$ (`valueFunctionReal_differentiableAt_of_cstar_zero`).
- [`Papers/arxiv_2203_10595/ValueRegularity.lean`](Papers/arxiv_2203_10595/ValueRegularity.lean): full interior differentiability (`valueFunctionReal_differentiableAt`) and $C^1$ regularity (`valueFunctionReal_contDiffOn`) of $\bar{V}$ on $(0, \infty)$.
- [`Papers/arxiv_2203_10595/TheoremOne.lean`](Papers/arxiv_2203_10595/TheoremOne.lean): `Theorem 1` (`theorem1`) establishing that existence of continuous-consumption optimal solutions implies $\bar{V}$ is a classical solution to the HJB equation.
- [`Papers/arxiv_2203_10595/ComparisonAndPureAccum.lean`](Papers/arxiv_2203_10595/ComparisonAndPureAccum.lean): `Lemma 1` (`lemma1_comparison_right`, `lemma1_comparison_left`, `lemma1_comparison`), global positive existence of the pure accumulation path $\hat{k}(t, k)$ (`pureAccumPath`, `exists_pureAccumPath`, `pureAccumPath_ge_pos`, `pureAccumPath_le_kPlus`), and monotonicity of $\bar{V}$ (`valueFunctionReal_monoOn`).
- [`Papers/arxiv_2203_10595/FeedbackODE.lean`](Papers/arxiv_2203_10595/FeedbackODE.lean): condition `(i)` (`Theorem2HypI`), inverse marginal utility $(u')^{-1}$ (`uPrimeInv`), asymptotic transversality growth condition (`tendsto_exp_mul_pureAccumPath_zero`, `tendsto_exp_mul_of_bounds`), and strict positivity of $\bar{V}'$ (`deriv_valueFunctionReal_pos`).
- [`Papers/arxiv_2203_10595/TheoremsTwoThree.lean`](Papers/arxiv_2203_10595/TheoremsTwoThree.lean): feedback ODE optimal trajectory construction (`exists_feedback_optimal_of_classical_hjb`), `Theorem 2` (`theorem2`), and `Theorem 3` (`theorem3`).
- [`Papers/arxiv_2203_10595/ExampleTwo.lean`](Papers/arxiv_2203_10595/ExampleTwo.lean): `Proposition 2` (`isOptimalSolution_const_ex2`, `valueFunctionReal_ex2`, `isClassicalHJBSolution_clairautSolEx2`, `clairautPolicy_not_isOptimalSolution`, `proposition2`) for $\rho = 1$, $u(c) = c + \sqrt{c}$, and $f(k) = k$.
- [Formalization Notes](#formalization-notes): formalization notes on the source preprint.

### Supporting Library Modules

- [`PaperLib/Analysis/Convex/ScalarSubdifferential.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Convex/ScalarSubdifferential.lean): scalar concave subdifferentials $\partial G(x) = [D_+ G(x), D_- G(x)]$, intermediate and mean value theorems for subdifferentials, and Aleksandrov almost-everywhere second differentiability (`ConcaveOn.ae_differentiableAt_deriv`).
- [`PaperLib/Analysis/ODE/CauchyPeano.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/CauchyPeano.lean): Cauchy–Peano local existence theorem (`ODE.exists_hasDerivWithinAt_Icc_of_continuousOn`) and global forward continuation on $[t_0, \infty)$ under a priori compact bounds (`ODE.exists_forall_ge_hasDerivWithinAt_Ici_of_bounds`).

## Main Results

| Source Result (`main.tex`) | Lean Declaration (`namespace Papers.arxiv_2203_10595`) |
| :--- | :--- |
| Assumptions R, U, F (`§4`) | `AssumptionR`, `AssumptionU`, `AssumptionF` |
| Problem `(1)` & Value Function $\bar{V}$ (`§2`, `§4`) | `IsAdmissible`, `valueFunction`, `valueFunctionReal`, `IsOptimalSolution` |
| Classical & Viscosity HJB Solutions (`§2`, `Appendix A.1`) | `hjbHamiltonian`, `IsClassicalHJBSolution`, `IsViscosityHJBSolution` |
| Proposition 1 (`§2`) | `proposition1_part1`, `proposition1_part2`, `proposition1_part3`, `proposition1` |
| Evaluations `(6)` & `(7)` (`Appendix B.1`) | `eval6_bellman_ineq`, `eval7_bellman_eq`, `valueFunctionReal_concaveOn` |
| Theorem 1 (`§4`, `Appendix B.2`) | `theorem1` |
| Lemma 1 (`Appendix C.1`) | `lemma1_comparison_right`, `lemma1_comparison_left`, `lemma1_comparison` |
| Pure Accumulation Path $\hat{k}(t, k)$ (`Appendix C.1`) | `pureAccumPath`, `exists_pureAccumPath`, `pureAccumPath_ge_pos` |
| Theorem 2 (`§4`, `Appendix C.3`) | `exists_feedback_optimal_of_classical_hjb`, `theorem2` |
| Theorem 3 (`§4`, `Appendix C.4`) | `theorem3` |
| Proposition 2 (`§4`) | `isOptimalSolution_const_ex2`, `clairautPolicy_not_isOptimalSolution`, `proposition2` |

## Formalization Notes

All mathematical statements in Yuhki Hosoya, *On the Fragility of the Basis on the Hamilton-Jacobi-Bellman Equation in Economic Dynamics* (`arXiv:2203.10595v4`, `main.tex`) hold as stated under the paper's standing assumptions.

Minor typographical slips in the proof exposition of `main.tex` do not affect any theorem statement and are handled directly in the formalization:

1. **Proof of Theorem 1 (`main.tex`, line 384)**: The convex combination of capital trajectories is printed as $k_s(t) = (1 - s)k_0(t) + k_1(t)$ (missing the factor $s$ on $k_1(t)$), whereas line 119 and line 487 correctly write $k_s(t) = (1 - s)k_0(t) + s k_1(t)$.
2. **Proof of Theorem 3 (`main.tex`, lines 580 and 588)**: The transversality limit as $T \to \infty$ is printed with $T \to 0$ ($\bar{V}(k) - e^{-\rho T}\bar{V}(k(T)) \to \bar{V}(k)$ as $T \to 0$), whereas line 548 correctly writes $T \to \infty$.
3. **Subdifferential intermediate value proof (`main.tex`, line 330)**: The auxiliary function $g(x) = G(x) - rx$ is printed as $g(k) = G(x) - rx$.
