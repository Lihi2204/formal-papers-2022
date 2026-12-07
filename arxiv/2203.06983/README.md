# Formalization of `arXiv:2203.06983`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Notes 1–2 below document two printed discrepancies in the compiled LaTeX source `paper.tex` (`arXiv:2203.06983`), both affecting Section 3 and incorporated by reference into the Benders master problem in Section 4 (`paper.tex` line 176). Note 3 documents the standard MRCPSP instance conventions made explicit in `Problem.lean`.

### 1. Three-index transitivity cut written as equality (`paper.tex` line 142, Eq. (11), incorporated at line 176)

- **Source statement**: Constraint `(11)` is written as an equality:
  `y_{ij} = y_{ip} + y_{pj} - 1` for all `i, j, p \in V` with `i \neq j \neq p` (meaning pairwise distinct `i, j, p`).
- **Note**: For any instance with at least one non-dummy activity (`1 \le n`), taking `i = n + 1` (the dummy sink), `j = 0` (the dummy source), and any non-dummy activity `p = a` forces `y_{n+1, a} = 0` and `y_{a, 0} = 0` (from acyclic big-M precedence and positive non-dummy durations), whence the equality gives `y_{n+1, 0} = 0 + 0 - 1 = -1`, contradicting `y_{n+1, 0} \in \{0, 1\}`. Even on an instance whose non-renewable constraints are repaired, the verbatim equality makes the compact MILP infeasible.
- **Lean counterexample**:
  - `not_exists_isCompactFeasibleRaw_of_one_le_numActivities` (`Papers/arxiv_2203_06983/CompactFormulation.lean`) proves `¬ ∃ sol, IsCompactFeasibleRaw inst sol` for every `MRCPSPInstance` with `1 ≤ inst.numActivities`.
  - `not_exists_transEq_feasible_on_sample` (`Papers/arxiv_2203_06983/Witnesses.lean`) proves that even with only the equality `y_{ij} = y_{ip} + y_{pj} - 1` (using the repaired non-renewable constraint), no solution exists on the feasible witness `sampleRobustMRCPSPInstance` (which admits `sampleCompactSolution_isCompactFeasible` with optimal makespan `7`).
- **Formalization**: Replace `=` with `\ge`, i.e. `y_{ip} + y_{pj} - 1 \le y_{ij}`, as formalized in `IsCompactTransitive`, `IsCompactFeasible`, and `IsBendersMasterBase.y_trans`, under which `compactOpt_eq_robustMRCPSPOpt` holds.

### 2. Omitted outer sum `\sum_{i \in V}` in the non-renewable resource constraint (`paper.tex` line 147, Eq. (16), incorporated at line 176)

- **Source statement**: Constraint `(16)` is written as:
  `\sum_{m \in M_i} r'_{imk} x_{im} \le R'_k` for all `i \in V, k \in K'`.
- **Note**: Because the outer summation `\sum_{i \in V}` is omitted and `i` is instead universally quantified, the constraint checks only each activity's individual non-renewable resource consumption against `R'_k`, rather than total consumption across all activities over the project horizon. Consequently, an infeasible project whose individual activities each use at most `R'_k` while their sum exceeds `R'_k` satisfies the printed constraint.
- **Lean counterexample**:
  - `nonrenewableErratumInstance` (`Papers/arxiv_2203_06983/Witnesses.lean`) is a single-mode project with `2` non-dummy activities, each consuming `2` units of a single non-renewable resource with total availability `R'_0 = 3`.
  - `nonrenewableErratum_infeasible` proves no mode selection is non-renewable feasible (`2 + 2 = 4 > 3`), and `nonrenewableErratum_not_exists_isCompactFeasible` proves the repaired compact MILP has no feasible solution.
  - `nonrenewableErratum_isCompactFeasiblePerActivity` constructs `nonrenewableErratumSolution`, which satisfies every constraint of the compact MILP with the verbatim per-activity non-renewable constraint (and repaired transitivity inequality).
- **Formalization**: Restore the outer sum `\sum_{i \in V} \sum_{m \in M_i} r'_{imk} x_{im} \le R'_k` for all `k \in K'`, as formalized in `IsCompactFeasibleMinimal.nonrenewable` and `IsBendersMasterBase.nonrenewable`.

### 3. Explicit standard MRCPSP instance conventions (`paper.tex` Sections 2–3, `Problem.lean`)

`MRCPSPInstance` (`Papers/arxiv_2203_06983/Problem.lean`) makes explicit several standard MRCPSP conventions that are left tacit in `paper.tex` Section 2 (`paper.tex:82-104`):

- **Strictly positive nominal durations on non-dummy activities (`dBar_pos_nonDummy`)**: While `paper.tex` leaves the sign of `\bar{d}_{im}` implicit, `MRCPSPInstance` requires `0 < \bar{d}_{im}` for every non-dummy activity `i \notin \{0, n+1\}` and mode `m \in M_i`. This condition is mathematically needed for the paper's claim (`paper.tex:155`) that the transitivity cuts Eq. (10) and Eq. (11) are unnecessary for correctness (`compactCoreOpt_eq_compactOpt`, `compactMinimalOpt_eq_compactOpt`, `isAcyclic_digraphOfCompact`, `isAcyclic_digraphOfMaster`): without strict positivity, zero-duration non-dummy activities can form directed cycles satisfying the big-M precedence constraints with `S \equiv 0` while carrying circulating renewable flow to bypass forbidden-set elimination, and `y_{ii} = 0` for non-dummy `i` would not follow from the big-M constraints alone. It is also used in `not_exists_isCompactFeasibleRaw_of_one_le_numActivities` to separate `S_a` from `S_{n+1}` along `E`.
- **Single-mode, zero-duration dummy source and sink (`numModes_source`, `numModes_sink`, `dBar_source`, `dHat_source`, `dBar_sink`, `dHat_sink`)**: Dummy activities `0` and `n + 1` have a unique processing mode (`numModes 0 = 1`, `numModes (n + 1) = 1`) and zero nominal duration and deviation, matching `paper.tex:91,104` (`\bm{m} = (m_1, \dots, m_n) \in \mathcal{M} \subseteq \mathbb{N}^n`) and `paper.tex:93` (where `\Gamma = n` allows all `n` non-dummy activities to reach their worst-case durations simultaneously).
- **Dummy renewable and non-renewable resource parameters (`r_source`, `r_sink`, `r'_source`, `r'_sink`)**: Dummy source and sink satisfy `r_{0mk} = r_{n+1,mk} = R_k`—the standard resource-flow boundary convention required by Eqs. (13)–(14) (`paper.tex:144-145`) so source emits and sink absorbs the full renewable availability `R_k`—and zero non-renewable demand (`r'_{0mk} = r'_{n+1,mk} = 0`).
- **Source/sink reachability (`E_source_reach`, `E_reach_sink`)**: Every non-source activity is reachable from `0` and every non-sink activity reaches `n + 1` along positive-length paths in the acyclic base precedence network `E`.
- **Integer robustness budget (`gamma : ℕ`)**: Consistent with `paper.tex:93,131,137,299` (`\Gamma + 1` network copies, `\gamma = 0, \dots, \Gamma`, `\Gamma = n`, and experimental values `\Gamma \in \{0, 3, 5, 7, 10, 15\}`), the robustness budget `\Gamma` is modeled as a natural number `gamma : ℕ`.

## Source & Attribution

- **Title**: *A faster exact method for solving the robust multi-mode resource-constrained project scheduling problem*
- **Author(s)**: Matthew Bold, Marc Goerigk
- **Copyright**: Copyright © 2022 Matthew Bold, Marc Goerigk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.06983 (`arXiv:2203.06983v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical models, structural characterizations, exactness results, and algorithm convergence theorems in Sections 2–4 of Matthew Bold and Marc Goerigk, *A faster exact method for solving the robust multi-mode resource-constrained project scheduling problem* (`arXiv:2203.06983`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Section 2 (`Problem.lean`, `ResourceFlow.lean`)**: Multi-mode project network `MRCPSPInstance`, budgeted duration uncertainty set `uncertaintySet` (with extreme regimes `gamma = 0` and `numActivities ≤ gamma`), forbidden sets `IsForbiddenSet`, sufficient selections `IsSufficientSelection`, earliest-start dynamic programming, fractional-knapsack binary worst-case realization (`exists_binary_worstCase_realization`), resource-flow/antichain equivalence (`exists_isSingleResourceFlow_of_no_forbidden_antichain`), and attainment of the two-stage robust optimum `robustMRCPSPOpt`.
- **Section 3 (`CompactFormulation.lean`)**: Repaired compact MILP formulation (`IsCompactFeasible`, `IsCompactFeasibleCore`, `IsCompactFeasibleMinimal`), soundness, completeness via `Γ + 1`-level longest-path DP (`pathDP`), exact equivalence `compactOpt_eq_robustMRCPSPOpt`, transitivity-cut redundancy (`compactCoreOpt_eq_compactOpt`, `compactMinimalOpt_eq_compactOpt`), and infeasibility of the verbatim printed equality transitivity cut (`not_exists_isCompactFeasibleRaw_of_one_le_numActivities`).
- **Section 4 (`BendersCore.lean`, `Benders.lean`)**: Single-level (`Γ = 0`) Benders master problem (`IsBendersMasterFeasible`, `bendersMasterOpt`), longest-path subproblem on the transitive closure (`IsBendersSubproblemFeasible`, `bendersSubproblemOpt_eq_worstCaseMakespan`), strengthened optimality cuts (`bendersCutRHS`, `bendersCut_valid`), nominal equivalence at iteration 1 (`bendersMasterOpt_nil_eq_nominalOpt`), master attainment (`exists_optimal_bendersMaster`), and finite exact convergence of the Benders' decomposition algorithm (Algorithm 1, `paper.tex:252-269`, `bendersTrace_terminates`, `bendersSolve_eq_robustMRCPSPOpt`).
- **Witnesses and Formalization notes (`Witnesses.lean`)**: Non-degenerate multi-mode project instance (`sampleRobustMRCPSPInstance`, 3 non-dummy activities with multiple modes, renewable and non-renewable resources, `gamma = 1`, optimal makespan `7`) verifying joint hypothesis satisfiability, plus Lean counterexamples for the two formalization notes in Sections 3 and 4.
- **Illustrative figure data and Section 5 benchmarks**: The illustrative 5-activity figure PDFs (`mrcpsp_network.pdf`, `mrcpsp_solution.pdf`, `mrcpsp_schedule.pdf`, `paper.tex:84-89,108-124`) are absent from the source archive, so `Witnesses.lean` constructs `sampleRobustMRCPSPInstance` in place of that unrecoverable diagram data. Section 5 (`paper.tex:295-420`) reports empirical MIP solver timing benchmarks on PSPLIB instances and contains no mathematical theorems.

## Module Map

| Source section | Lean module | Key declarations |
|---|---|---|
| Preliminaries (Section 2–3) | `Papers/arxiv_2203_06983/ResourceFlow.lean` | `IsSingleResourceFlow`, `no_forbidden_antichain_of_isSingleResourceFlow`, `exists_isSingleResourceFlow_of_no_forbidden_antichain` |
| Section 2 | `Papers/arxiv_2203_06983/Problem.lean` | `MRCPSPInstance`, `uncertaintySet`, `IsSufficientSelection`, `worstCaseMakespan`, `robustMRCPSPOpt`, `exists_binary_worstCase_realization`, `exists_optimal_robustMRCPSP` |
| Section 3 | `Papers/arxiv_2203_06983/CompactFormulation.lean` | `IsCompactFeasible`, `compactOpt_eq_robustMRCPSPOpt`, `compactCoreOpt_eq_compactOpt`, `compactMinimalOpt_eq_compactOpt`, `not_exists_isCompactFeasibleRaw_of_one_le_numActivities` |
| Section 4.1–4.3 | `Papers/arxiv_2203_06983/BendersCore.lean` | `BendersMasterSolution`, `BendersSubproblemSolution`, `bendersSubproblemOpt_eq_worstCaseMakespan`, `bendersCut_valid` |
| Section 4 | `Papers/arxiv_2203_06983/Benders.lean` | `bendersMasterOpt_nil_eq_nominalOpt`, `exists_optimal_bendersMaster`, `bendersTrace_terminates`, `bendersSolve_eq_robustMRCPSPOpt` |
| Concrete witnesses & formalization notes | `Papers/arxiv_2203_06983/Witnesses.lean` | `sampleRobustMRCPSPInstance`, `sampleCompactSolution_isCompactFeasible`, `sample_robustMRCPSPOpt_eq`, `nonrenewableErratum_isCompactFeasiblePerActivity` |
