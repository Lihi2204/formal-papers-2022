# Hybrid Quantum-Classical Search Algorithms (`arXiv:2202.11443`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ansis Rosmanis, *Hybrid Quantum-Classical Search Algorithms* (`arXiv:2202.11443`), proved unconditionally under standard Lean axioms with zero `sorry`s.

## Source & Attribution

- **Title**: *Hybrid Quantum-Classical Search Algorithms*
- **Author(s)**: Ansis Rosmanis
- **Copyright**: Copyright © 2022 Ansis Rosmanis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.11443 (`arXiv:2202.11443`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper proves tight query lower bounds and success-probability upper bounds for unstructured search on $n$ items when a quantum algorithm has access to both $\tau_c$ classical (or pseudo-classical) oracle queries and $\tau_q$ quantum oracle queries:

1. **Detection lower bound (Theorem 3)**: distinguishing Hamming weight $0$ from Hamming weight $1$ with probability at least $1 - \varepsilon$ requires $\tau_c + 4\sqrt{n}\,\tau_q \ge n(1 - 4\sqrt{\varepsilon})$.
2. **Constant-success finding lower bound (Theorem 1)**: finding the unique marked index on inputs of Hamming weight $1$ with probability at least $1 - \varepsilon$ requires $\tau_c + 4\sqrt{n}\,\tau_q \ge n(1 - 2\sqrt{\varepsilon} - 4/n^{1/4})$.
3. **Subconstant-success finding upper bound (Theorem 2)**: any hybrid algorithm making $\tau_c$ classical (or pseudo-classical) queries and $\tau_q$ quantum queries finds the unique marked index with probability at most $(2\sqrt{\tau_c} + 2\tau_q + 1)^2 / n$ (in both the average case over $k \in \{0, \dots, n-1\}$ and the worst case).

Every main theorem is proved first for hybrid algorithms using the pseudo-classical oracle $\mathscr{P}_x$ and quantum oracle $\mathscr{Q}_x$, and then transferred directly to classical-oracle $(\mathscr{O}_x, \mathscr{Q}_x)$ algorithms via the exact ancilla-copying simulation (`exists_pseudoClassical_simulating_classical`).

All declarations live inside `namespace Papers.arxiv_2202_11443`, re-exported by `Papers/arxiv_2202_11443.lean`, and build directly on upstream quantum foundations in `CslibFrontier` (`IsDensityMatrix`, `pureState`, `densityConj`, `rootFidelity`, `traceDistance`, `POVM`, `Measurement.IsProjective`, `ket`, `Cslib.Quantum.marked`) and `Mathlib` (`EuclideanSpace`, `Matrix.PosSemidef`, `Matrix.unitaryGroup`, `CFC.sqrt`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2202_11443.lean` | Root export module importing all seven submodules. |
| `Papers/arxiv_2202_11443/Oracles.lean` | Definition 1 ($\mathscr{O}_x, \mathscr{P}_x, \mathscr{Q}_x$), Kraus completeness, unitarity of $Q_x$, CPTP preservation, and the index-dephasing identity $\mathscr{P}_x \circ \mathcal{D} = \mathscr{O}_x$. |
| `Papers/arxiv_2202_11443/Model.lean` | `HybridAlgorithm` model (Section 3.3), classical and pseudo-classical execution (`runState`, `outputProbClassical`, `outputProbPseudoClassical`), and dominant pure components $\psi_0^t, \psi_k^t$ (`runState_pseudoClassical_zero`, `posSemidef_runState_pseudoClassical_sub_pureState`). |
| `Papers/arxiv_2202_11443/Simulation.lean` | Exact simulation of $(\mathscr{O}_x, \mathscr{Q}_x)$ hybrid algorithms by $(\mathscr{P}_x, \mathscr{Q}_x)$ hybrid algorithms with the same query schedule using $\tau_c \lceil \log_2 n \rceil$ ancilla qubits (`exists_pseudoClassical_simulating_classical`). |
| `Papers/arxiv_2202_11443/ConstantSuccess.lean` | Pure-state fidelity lower bound, progress function $H$, Claim 4, Claim 5, and Theorem 3 (both pseudo-classical and classical). |
| `Papers/arxiv_2202_11443/ProgressAB.lean` | Angles $\alpha_k, \theta_k$, progress measures $A, B$, Claim 6, Lemma 7, Theorem 1 (both pseudo-classical and classical), and Claim 8. |
| `Papers/arxiv_2202_11443/SubconstantSuccess.lean` | Auxiliary recurrences $a_t, b_t$, Lemma 9, Claim 10, and Theorem 2 (average-case and worst-case, both pseudo-classical and classical). |
| `Papers/arxiv_2202_11443/Witnesses.lean` | Concrete non-degenerate `n = 2, τ_c = 1, τ_q = 1` joint-hypothesis witnesses for Theorems 1, 2, and 3, plus the Section 5.2 single-Grover-step evaluation $H^{(1)} = 4/n$. |

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2202_11443` |
| :--- | :--- |
| Definition 1 (`main.tex:166-185`) — Oracles $\mathscr{O}_x, \mathscr{P}_x, \mathscr{Q}_x$ | `classicalKraus`, `classicalOracle`, `pseudoClassicalKraus`, `pseudoClassicalOracle`, `quantumOracleMatrix`, `quantumOracle`, `isDensityMatrix_classicalOracle`, `isDensityMatrix_pseudoClassicalOracle`, `isDensityMatrix_quantumOracle`, `pseudoClassicalOracle_dephaseIndex` |
| Section 3.2 & 4 (`main.tex:195, 294`) — Classical-to-pseudo-classical simulation | `exists_pseudoClassical_simulating_classical` |
| Section 3.3 (`main.tex:265-286`) — Hybrid query algorithm model | `HybridAlgorithm`, `HybridAlgorithm.runState`, `HybridAlgorithm.outputProbClassical`, `HybridAlgorithm.outputProbPseudoClassical`, `HybridAlgorithm.psiZero`, `HybridAlgorithm.psiMarked` |
| Theorem 1 (`thm:mainTechA`, `main.tex:302-305`) — Finding query lower bound | `finding_query_lower_bound_pseudoClassical`, `finding_query_lower_bound_classical` |
| Theorem 2 (`thm:mainTechB`, `main.tex:308-311`) — Subconstant finding upper bound | `avgSuccessProbPseudoClassical_le`, `finding_success_prob_le_pseudoClassical`, `avgSuccessProbClassical_le`, `finding_success_prob_le_classical` |
| Theorem 3 (`thm:mainTechADec`, `main.tex:358-361`) — Detection query lower bound | `detection_query_lower_bound_pseudoClassical`, `detection_query_lower_bound_classical` |
| Claim 4 (`clm:progFinal`, `main.tex:377-380`) — Final lower bound on $H^{(\tau)}$ | `progH_final_ge_of_detection` |
| Claim 5 (`clm:progQ`, `main.tex:402-405`) — Single-step upper bounds on $H^{(t)}$ | `progH_step_pseudoClassical`, `progH_step_quantum` |
| Section 5.2 (`main.tex:469-473`) — Single-Grover-step evaluation $H^{(1)} = 4/n$ | `groverOneStepAlg`, `progH_groverOneStepAlg` |
| Claim 6 (`clm:kFailure`, `main.tex:515-518`) — Angular failure bound | `norm_complProj_ge_cos_add` |
| Lemma 7 (`lem:avgFail`, `main.tex:569-572`) — Average-case failure lower bound | `avgFailureProbPseudoClassical_ge` |
| Claim 8 (`clm:ABbound`, `main.tex:637-651`) — Single-step evolution of $A, B$ | `progAB_step_pseudoClassical`, `progAB_step_quantum` |
| Lemma 9 (`lem:SumSqB`, `main.tex:768-771`) — Potential bound on $b_t$ and quantum sum | `sum_sqrt_recB_quantum_le_and_recB_final_le` |
| Claim 10 (unlabeled Claim, `main.tex:793-795`) — Work sum bound over $T_c$ | `sum_sqrt_work_pseudoClassical_le` |
| Non-vacuity witnesses (`n = 2, τ_c = 1, τ_q = 1, ε = 0, p = 1`) | `exists_hybrid_detection_witness`, `exists_hybrid_finding_witness` |

## Verification

Build and verify the package with:

```bash
lake build
lake exe module-system 'Papers.arxiv_2202_11443'
lake exe axioms --module 'Papers.arxiv_2202_11443'
lake exe runLinter --no-build
```
