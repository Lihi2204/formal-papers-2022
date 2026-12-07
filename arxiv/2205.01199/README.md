# On the maximum of a special random assignment process (`arXiv:2205.01199`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mikhail Lifshits and Arman Tadevosian, *On the maximum of a special random assignment process* (`arXiv:2205.01199`, 2022). All definitions, intermediate lemmas, Theorem 1, all four special-case asymptotic laws, Section 4 quenched/annealed identities, and canonical non-vacuity realizations are proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Scope

Formalizes 100% of the mathematical definitions, constructions, Theorem 1 (Eq. (1)–(2)), the cited general i.i.d. random assignment theorem (Lifshits and Tadevosian, 2022), all four special-case asymptotic regimes of Section 3 (Eq. (3), Eq. (4), Eq. (5), and Eq. (6) together with the uniform asymptotic in `main.tex:324-327`), and the quenched and annealed expectation formulations of Section 4 (including quenched integrability and joint Fubini integrability under finite $\mathbb{E}[\log(1 + \gamma)]$). Section 4 also reports numerical Hungarian-algorithm simulations on $I = \{10k \mid k = 1, \dots, 100\}$ with $m = 300$ trials, which are empirical experiments rather than mathematical theorems.

## Formalization Notes

- **Support at zero in $\Lambda(\rho)$**: `laplaceInv` integrates $\exp(-\rho y^{-1})$ over $(0, \infty)$ (`Set.Ioi 0`), matching the convention $\exp(-\rho \cdot 0^{-1}) = 0$ for $\rho > 0$ so that $\Lambda(\rho)$ and `tailQuantile` remain well-defined even if $\mu$ has an atom at $0$.
- **Positivity in Section 3.1**: For constant $\gamma \equiv c$, the implicit positivity assumption $0 < c$ (needed for $\Lambda(\rho) = \exp(-\rho/c)$ and $g(p) = \log(1 + c|\log p|)$) is stated explicitly in `laplaceInv_dirac`, `tailQuantile_dirac`, and `special_assignment_const_asymp`.

## Source & Attribution

- **Title**: *On the maximum of a special random assignment process*
- **Author(s)**: Mikhail Lifshits, Arman Tadevosian
- **Copyright**: Copyright © 2022 Mikhail Lifshits, Arman Tadevosian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.01199 (`arXiv:2205.01199v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2205_01199.lean`](Papers/arxiv_2205_01199/): Root umbrella module re-exporting all formalization modules.
- [`Papers/arxiv_2205_01199/Defs.lean`](Papers/arxiv_2205_01199/Defs.lean): Permutation assignment sums $R_\pi$ (built on `ProbabilityTheory.matchingCost`), maximum assignment $\mathcal{M}_R$, special weights $w_{ij} = \log(1 + \gamma_{ij} h_{ij})$, Laplace transform $\Lambda(\rho) = \mathbb{E}[\mathbf{1}_{\{\gamma > 0\}} \exp(-\rho \gamma^{-1})]$, and tail quantile function $g(p)$.
- [`Papers/arxiv_2205_01199/TailAndAnnealed.lean`](Papers/arxiv_2205_01199/TailAndAnnealed.lean): Tail probability identity $\mathbb{P}(w \ge r) = \Lambda(e^r - 1)$, tail quantile equivalence $g_W(p) = g(p)$, and Section 4 quenched/annealed expectations with quenched and logarithmic-moment Fubini integrability.
- [`Papers/arxiv_2205_01199/AsymptoticsHelpers.lean`](Papers/arxiv_2205_01199/AsymptoticsHelpers.lean): Slow variation at $0^+$ of $\log |\log p|$ and $|\log p| / c$, and asymptotic inversion lemmas for stretched-exponential and power-law Laplace transforms.
- [`Papers/arxiv_2205_01199/ConstantAndUniform.lean`](Papers/arxiv_2205_01199/ConstantAndUniform.lean): Section 3.1 (constant $\gamma \equiv c > 0$) and Section 3.4 (uniform $\gamma \sim U[0, 1]$, Eq. (6) at `main.tex:320-323`) Laplace transforms and tail quantile asymptotics.
- [`Papers/arxiv_2205_01199/ExponentialCase.lean`](Papers/arxiv_2205_01199/ExponentialCase.lean): Section 3.2 (standard exponential $\gamma \sim \mathrm{Exp}(1)$) saddle-point Laplace asymptotic $\Lambda(\rho) \sim \sqrt{\pi} \rho^{1/4} e^{-2\sqrt{\rho}}$ and tail quantile asymptotic $g(p) \sim 2 \log |\log p|$.
- [`Papers/arxiv_2205_01199/PolynomialTailsCase.lean`](Papers/arxiv_2205_01199/PolynomialTailsCase.lean): Section 3.3 (polynomial-tail density $q(y) \sim a y^{-\alpha}$, $a > 0$, $\alpha > 1$) Laplace asymptotic $\Lambda(\rho) \sim a \Gamma(\alpha - 1) \rho^{-(\alpha - 1)}$ and tail quantile asymptotic $g(p) \sim |\log p| / (\alpha - 1)$.
- [`Papers/arxiv_2205_01199/GeneralAssignmentUpper.lean`](Papers/arxiv_2205_01199/GeneralAssignmentUpper.lean): Quantile–tail inequalities, Potter bound polynomial tail estimate, integrability, and asymptotic upper bound $\mathbb{E}[\mathcal{M}_R] \le (1 + 3\varepsilon) n \, g(1/n)$ for general i.i.d. non-negative weights.
- [`Papers/arxiv_2205_01199/GeneralAssignment.lean`](Papers/arxiv_2205_01199/GeneralAssignment.lean): Greedy matching lower bound, proof of the general i.i.d. random assignment asymptotic (`general_iid_assignment_asymp`), and **Theorem 1** (Eq. (1)–(2), `special_assignment_main`).
- [`Papers/arxiv_2205_01199/SpecialCases.lean`](Papers/arxiv_2205_01199/SpecialCases.lean): End-to-end asymptotic laws across the four distributions of Section 3 (Eq. (3), Eq. (4), Eq. (5), and `main.tex:324-327` following Eq. (6)), concrete canonical product-space realizations, and non-vacuity witnesses for `general_iid_assignment_asymp`, Theorem 1, and Section 4.

## Source Correspondence

| Source (`main.tex`) | Lean Declaration (`Papers.arxiv_2205_01199`) |
| --- | --- |
| Section 1, lines 89–93: $R_\pi$, $\mathcal{M}_R = \max_{\pi \in \mathcal{S}_n} R_\pi$ | `assignmentSum`, `assignmentSum_eq_matchingCost`, `maxAssignment` (`Defs.lean`) |
| Section 1, line 141: $w_{ij} = \log(1 + \gamma_{ij} h_{ij})$ | `specialWeight`, `specialMatrix` (`Defs.lean`) |
| Section 2, line 157: $\Lambda(\rho) = \mathbb{E}[\exp(-\rho \gamma^{-1})]$ | `laplaceInv` (`Defs.lean`) |
| Section 2, lines 171–178: $\mathbb{P}(w \ge r) = \Lambda(e^r - 1)$ | `prob_specialWeight_ge_eq_laplaceInv` (`TailAndAnnealed.lean`) |
| Section 2, lines 179–182: tail quantile $g(p)$ | `tailQuantile`, `rvTailQuantile` (`Defs.lean`), `rvTailQuantile_specialWeight_eq_tailQuantile` (`TailAndAnnealed.lean`) |
| Section 2, line 183 (Lifshits and Tadevosian, 2022): general i.i.d. assignment asymptotic | `expected_maxAssignment_upper_bound` (`GeneralAssignmentUpper.lean`), `general_iid_assignment_asymp` (`GeneralAssignment.lean`), `nonvacuous_general_iid_assignment_asymp` (`SpecialCases.lean`) |
| Section 2, Theorem 1 (Eq. (1)–(2), lines 159–167) | `special_assignment_main`, `special_assignment_main_of_sol` (`GeneralAssignment.lean`), `nonvacuous_special_assignment_main` (`SpecialCases.lean`) |
| Section 3.1, lines 195–207: constant $\gamma \equiv c$ | `laplaceInv_dirac`, `tailQuantile_dirac`, `tailQuantile_dirac_isEquivalent` (`ConstantAndUniform.lean`) |
| Section 3.1, Eq. (3) (lines 209–211) | `special_assignment_const_asymp`, `special_assignment_const_canonical` (`SpecialCases.lean`) |
| Section 3.2, lines 217–249: exponential $\gamma \sim \mathrm{Exp}(1)$ | `laplaceInv_exp_eq_integral`, `laplaceInv_exp_isEquivalent`, `tailQuantile_exp_isEquivalent` (`ExponentialCase.lean`) |
| Section 3.2, Eq. (4) (lines 252–254) | `special_assignment_exp_asymp`, `special_assignment_exp_canonical` (`SpecialCases.lean`) |
| Section 3.3, lines 267–290: polynomial tails $q(y) \sim a y^{-\alpha}$ | `laplaceInv_polyTail_eq_integral`, `laplaceInv_polyTail_isEquivalent`, `tailQuantile_polyTail_isEquivalent` (`PolynomialTailsCase.lean`) |
| Section 3.3, Eq. (5) (lines 292–294) | `special_assignment_polyTail_asymp`, `special_assignment_polyTail_canonical` (`SpecialCases.lean`) |
| Section 3.4, lines 303–323 (Eq. (6) at lines 320–323): uniform $\gamma \sim U[0, 1]$ | `laplaceInv_uniform_eq_integral`, `laplaceInv_uniform_isEquivalent`, `tailQuantile_uniform_isEquivalent` (`ConstantAndUniform.lean`) |
| Section 3.4, lines 324–327 (following Eq. (6)): $\mathbb{E}[\mathcal{M}_R] \sim n \log\log n$ | `special_assignment_uniform_asymp`, `special_assignment_uniform_canonical` (`SpecialCases.lean`) |
| Section 4, lines 342 & 418: annealed vs. quenched expectations | `quenchedExpectedMax`, `integrable_maxAssignment_specialMatrix_quenched`, `annealed_eq_integral_quenchedExpectedMax`, `integrable_maxAssignment_specialMatrix_prod`, `annealed_eq_integral_quenchedExpectedMax_of_integrable_log` (`TailAndAnnealed.lean`), `annealed_eq_integral_quenchedExpectedMax_exp` (`SpecialCases.lean`) |
