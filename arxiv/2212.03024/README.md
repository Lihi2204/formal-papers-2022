# Actionable Three-Phase Infeasibility Optimization with Varying Slack Sources (`arXiv:2212.03024`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of three-phase infeasibility analysis (TPIA) with current, power, and admittance slack sources from Elizabeth Foster, Timothy McNamara, Amritanshu Pandey, and Larry Pileggi (*Actionable Three-Phase Infeasibility Optimization with Varying Slack Sources*, `arXiv:2212.03024v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Actionable Three-Phase Infeasibility Optimization with Varying Slack Sources*
- **Author(s)**: Elizabeth Foster, Timothy McNamara, Amritanshu Pandey, Larry Pileggi
- **Copyright**: © 2023 IEEE (per the copyright notice in `conference_101719.tex`); arXiv preprint distributed under CC BY 4.0.
- **Source**: https://arxiv.org/abs/2212.03024 (`arXiv:2212.03024v3`, submitted 2022-12-06, updated 2023-02-16); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers the mathematical definitions, equations, formulation equivalences, operational voltage and susceptance limits, optimality and KKT/LICQ conditions, homotopy/step-damping properties, and reactive compensation restoration principles in `conference_101719.tex` (`arXiv:2212.03024v3`, Sections II-B, III-A–III-E, and V-B) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical solver benchmarks on the six external PNNL taxonomy feeders (`R1-12.47-3_OV`, `R2-25.00-1_OV`, `R4-12.47-1`, `R1-12.47-1`, `R5-12.47-3`, `R3-12.47-3`) and runtime Newton-Raphson iteration counts in Section IV and Section V-A/V-B are outside the formal mathematical scope, while the reactive power compensation principle in Section V-B is instantiated on an analytical two-bus, three-phase inductive feeder under `[0.95, 1.05]` p.u. operational bounds.

## Module Map

- [`Papers/arxiv_2212_03024.lean`](Papers/arxiv_2212_03024/): Top-level import module re-exporting all formalization components under `Papers.arxiv_2212_03024`.
- [`Papers/arxiv_2212_03024/PowerFlow.lean`](Papers/arxiv_2212_03024/PowerFlow.lean): Three-phase rectangular AC current-voltage (I-V) equations (Section III-A, `(1)`–`(4)`), complex admittance bridges, and steady-state AC power-flow feasibility.
- [`Papers/arxiv_2212_03024/PowerFlowLimits.lean`](Papers/arxiv_2212_03024/PowerFlowLimits.lean): Operational voltage magnitude limits (Section III-B, `(5a)`–`(5b)`), Euclidean compactness of voltage-bounded states, shunt susceptance rating bounds (Section III), and Tx-stepping synthetic parallel admittance homotopy.
- [`Papers/arxiv_2212_03024/SlackFormulations.lean`](Papers/arxiv_2212_03024/SlackFormulations.lean): General TPIA scaled sum-of-squares objective and slack-modified KCL equations (Section III-C, `(6a)`–`(6e)`), TPIA-I (Section III-C, `(7a)`–`(7c)`), reactive-only TPIA-Q and its active+reactive extension TPIA-PQ (Section III-D, `(8a)`–`(8c)`), susceptance-only TPIA-B and its conductance+susceptance extension TPIA-GB (Section III-D, `(9a)`–`(9c)`), shunt-capacitor and DER/STATCOM network upgrades, and dispatched apparent-power $\ell_1$ bounds.
- [`Papers/arxiv_2212_03024/Equivalence.lean`](Papers/arxiv_2212_03024/Equivalence.lean): Fiberwise real-linear equivalences (`slackPowerEquivCurrent`, `slackAdmittanceEquivPower`, `slackAdmittanceEquivCurrent`) on nonvanishing voltages and global feasible-set, optimal-value (`sInf`), and global-minimizer (`IsMinOn`) equivalences across TPIA-I, TPIA-PQ, and TPIA-GB (Section III-D).
- [`Papers/arxiv_2212_03024/ReactiveEquivalence.lean`](Papers/arxiv_2212_03024/ReactiveEquivalence.lean): Reactive-only equivalences across TPIA-Q, TPIA-B (including susceptance-rated TPIA-B), and active-power-constrained TPIA-I (Section III-D), zero-slack AC power-flow feasibility characterizations (Section III), and a zero-voltage sharpness counterexample.
- [`Papers/arxiv_2212_03024/Optimality.lean`](Papers/arxiv_2212_03024/Optimality.lean): Weierstrass global minimum existence under strictly positive lower voltage bounds, canonical `Optimization.NonlinearProgram` formulation, block-triangular linear independence constraint qualification (`HasLICQ`), unique KKT multipliers, perturbed PDIP KKT residual bounds (Section III-E), and diode-inspired primal-dual step-size damping (Section II-B).
- [`Papers/arxiv_2212_03024/Benchmarks.lean`](Papers/arxiv_2212_03024/Benchmarks.lean): Concrete two-bus, three-phase inductive distribution feeder under `[0.95, 1.05]` p.u. operational limits proving AC power-flow infeasibility without compensation, joint non-vacuity of the main equivalence, LICQ, and existence theorems, a strictly positive optimal TPIA cost bound, and zero-slack power-flow restoration after installing TPIA-B shunt capacitors (Section V-B).

## Formalization Notes

- **Voltage bound notation**: In `conference_101719.tex`, Equations `(5a)`–`(5b)` (Section III-B) define $\overline{V_i}$ as the upper voltage magnitude bound and $\underline{V_i}$ as the lower bound, whereas a minor prose slip in Section IV swaps the overline/underline symbols when stating the `[0.95, 1.05]` p.u. utility range. The formalization follows `(5a)`–`(5b)` unambiguously via `VoltageBounds.vLower` and `VoltageBounds.vUpper`.
- **Full and reactive-only slack formulations**: Section III-D of `arXiv:2212.03024v3` focuses on the reactive-only formulations TPIA-Q `(8a)`–`(8c)` and TPIA-B `(9a)`–`(9c)` and notes the straightforward extension to active power slack variables. The formalization covers both the reactive-only family (TPIA-Q, TPIA-B, reactive-constrained TPIA-I) and the full active+reactive / conductance+susceptance family (TPIA-I, TPIA-PQ, TPIA-GB), establishing equivalence across each family on nonvanishing voltages.
