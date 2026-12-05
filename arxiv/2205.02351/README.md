# Formalization of *On Preemptive Scheduling of Unrelated Machines Using Linear Programming* (`arXiv:2205.02351`)

This directory contains a Lean 4 (`v4.36.0`) formalization of Nodari Vakhania, *On Preemptive Scheduling of Unrelated Machines Using Linear Programming* (`arXiv:2205.02351`), verified under standard Lean axioms.

## Scope

All well-posed definitions, linear programming relaxations (`LP1`, `LP2`, `LP3`, `MILP`), NP-hardness theorems (Theorem 1, Corollary 1, Corollary 2), Section 4.1 little-preemptive constructions (with sharp repaired preemption bounds and sharpness counterexamples), Section 4.2 positive placement lemma, Sections 5–6 relaxation-weakness theorems and worked examples (Examples 1, 1a, 1b, 2), Section 7 Lawler–Labetoulle scheduling theorem (via Birkhoff–von Neumann) and Example 4 / Table 1, and Section 7.1 extended-procedure feasibility and worked traces (Tables 2, 3, 4) are formalized in full inside `namespace Papers.arxiv_2205_02351`.

Two headline optimality claims in the compiled preprint (`arXiv:2205.02351`) do not hold under all standing hypotheses of the paper — namely the optimality of the Section 4.2 placement procedure for `LP3`/`MILP`-optimal distributions (`main.tex:100-104, 182-186`) and the optimality of the Section 7.1 extended decrementing-set procedure for non-simultaneous release times (`main.tex:107-109, 189-191, 1137-1138, 1723-1725`). Both claims are formally refuted under standard Lean axioms on concrete instances satisfying all standing hypotheses (see `## Refuted Key Results` and `## Formalization Notes`), and claims strictly dependent on them are omitted.

## Source & Attribution

- **Title**: *On Preemptive Scheduling of Unrelated Machines Using Linear Programming*
- **Author(s)**: Nodari Vakhania
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2205.02351 (`arXiv:2205.02351`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Lean Formalization License**: Apache License, Version 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization builds directly on upstream `Mathlib` and `Cslib` foundations:

- `Cslib.Complexity.Partition_npHard` and `Cslib.Computability.TM.MultiTape` for the polynomial-time reductions and NP-hardness proofs of Theorem 1, Corollary 1, and Corollary 2.
- `Mathlib.Analysis.Convex.Birkhoff` (`exists_eq_sum_perm_of_mem_doublyStochastic`) and `Mathlib.Analysis.Convex.DoublyStochasticMatrix` for the Birkhoff–von Neumann proof of the Lawler–Labetoulle theorem (Section 7).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2205_02351.lean` | Public umbrella exporting all submodules |
| `Papers/arxiv_2205_02351/Intervals.lean` | Half-open interval packing, zero-idle covering, clipping, and coalescing |
| `Papers/arxiv_2205_02351/Defs.lean` | Unrelated-machine instances, `Distribution`, `LP1`/`LP2`/`LP3`/`MILP`, `Schedule`, `IsNoSplit`, `preemptions` |
| `Papers/arxiv_2205_02351/ReductionDefs.lean` | Binary encodings, decision languages, reductions, and verified multi-tape TM polynomial-time proofs |
| `Papers/arxiv_2205_02351/ReductionInstance.lean` | Partition reduction instance, makespan lower bound, forced processing times, and joint `LP2`/`LP3`/`MILP` optimality |
| `Papers/arxiv_2205_02351/NPHardness.lean` | Theorem 1, Corollary 1 (both formulations), Corollary 2, and non-vacuity YES/NO witnesses |
| `Papers/arxiv_2205_02351/LittlePreemptive.lean` | Section 4.1 little-preemptive constructions with sharp `2 m - 2` (literal) and `2 m - 3` (right-aligned) bounds |
| `Papers/arxiv_2205_02351/LittlePreemptiveSec42.lean` | Section 4.1 counterexamples (`main.tex:429-430` and `2 m - 4`), Section 4.2 positive lemma, and optimality refutation |
| `Papers/arxiv_2205_02351/ScaledSchedule.lean` | Pure-`ℕ` kernel-decidable schedule verifier and time-cut work-clipping inequalities |
| `Papers/arxiv_2205_02351/LPWeaknesses.lean` | Sections 5–6 `LP2`/`LP3`/`MILP` weakness theorems and Examples 1, 1a, 1b, and 2 |
| `Papers/arxiv_2205_02351/LawlerLabetoulle.lean` | Section 7 decrementing sets, Birkhoff–von Neumann Lawler–Labetoulle theorem, and Example 4 / Table 1 |
| `Papers/arxiv_2205_02351/ExtendedProcedure.lean` | Section 7.1 extended-procedure feasibility, Tables 2–4 traces, and optimality refutation |

## Main Results

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2205_02351.*`) | Status |
| :--- | :--- | :--- |
| Section 2: `LP1`, `LP2`, `LP3`, `MILP` (`main.tex:205-320`) | `Distribution.LP1Feasible`, `LP2Feasible`, `LP3Feasible`, `MILPFeasible`, `LP2Optimal`, `LP3Optimal`, `MILPOptimal` | Formalized |
| Section 3, Theorem 1 (`main.tex:348-350`) | `theorem_1_noSplit_npHard` | Proved |
| Section 3, Corollary 1 (`main.tex:398-401`) | `corollary_1_boundedPreemptions_npHard`, `corollary_1_boundedPreemptions_makespan_npHard` | Proved |
| Section 3, Corollary 2 (`main.tex:407-411`) | `corollary_2_noSplitRespectingOptDist_npHard` | Proved |
| Section 4.1 construction & optimality (`main.tex:417-459`) | `section_4_1_littlePreemptive_feasible`, `section_4_1_littlePreemptive_optimal`, `section_4_1_rightAligned_feasible`, `section_4_1_rightAligned_optimal` | Proved with sharp `2 m - 2` / `2 m - 3` bounds (see notes) |
| Section 4.1 sharpness counterexamples (`main.tex:429-430, 433, 454-458`) | `section_4_1_preemptions_not_imply_atMostOnePerMachine`, `section_4_1_counterexample_two_m_minus_four` | Counterexamples proved |
| Section 4.2 preempted-job completion (`main.tex:482-485`) | `section_4_2_preempted_complete_by_bound` | Proved |
| Section 4.2 optimality claim (`main.tex:100-104, 182-186`) | `section_4_2_optimality_disproof`, `section_4_2_not_optimal_for_lp3_and_milp` | Refuted (see below) |
| Section 5, Example 2 & `LP2`/`LP3` weakness (`main.tex:681-696`) | `ex2DistA_lp2_and_lp3_optimal`, `ex2_makespan_ge_15_of_lp2Optimal`, `ex2_opt_and_milp_optimal`, `exists_instance_no_opt_schedule_respects_lp2_or_lp3_opt` | Proved |
| Section 5, Example 1 (`main.tex:533-641`) | `ex1_makespan_ge_21`, `ex1_lp2Opt_unique_and_admits_opt_schedule`, `ex1Dist1_admits_opt_schedule`, `ex1Dist2_admits_opt_schedule`, `ex1Dist3_admits_opt_schedule`, `ex1Dist4_lp3_milp_optimal_and_splits` | Proved (see notes) |
| Section 6, Example 1a (`main.tex:808-813`) | `ex1a_fig5a_feasible` | Proved |
| Section 6, Example 1b & `MILP` weakness (`main.tex:800-803, 815-824`) | `ex1b_milp_optimal_unique`, `ex1b_makespan_ge_81_div_4_of_milpOpt`, `ex1bOptSchedule_isOptimal`, `exists_instance_no_opt_schedule_respects_milp_opt` | Proved |
| Section 7, Lawler–Labetoulle (`main.tex:863-911`) | `exists_decrementingSet`, `lawlerLabetoulle_exists_schedule`, `lawlerLabetoulle_optimal` | Proved |
| Section 7, Example 4 / Table 1 (`main.tex:951-1054`) | `ex4_table1_optimal_and_splits`, `ex4_no_noSplit_schedule_respecting_dist` | Proved (see notes) |
| Section 7.1, extended procedure feasibility & traces (`main.tex:1057-1706`) | `extendedTraceToSchedule_feasible`, `example3_table2_trace`, `example1_dist3_table4_trace` | Proved |
| Section 7.1, optimality claim & Table 3 (`main.tex:107-109, 189-191, 1137-1138, 1303-1305, 1723-1725`) | `section_7_1_optimality_disproof`, `section_7_1_not_optimal_respecting_distribution`, `section_7_1_table3_suboptimal` | Refuted (see below) |

## Refuted Key Results

All formal numbered environments in `main.tex` (`Theorem 1` at `main.tex:348`, `Corollary 1` at `main.tex:398`, and `Corollary 2` at `main.tex:407`) are true and proved in full. The two refuted headline claims below are unnumbered prose optimality claims presented in the abstract and Sections 4.2 and 7.1 (`arXiv:2205.02351`):

- **Section 4.2 optimality claim (`main.tex:100`, `main.tex:182`, `arXiv:2205.02351`)** — disproved by `Papers.arxiv_2205_02351.section_4_2_optimality_disproof` (supported by the full witness `Papers.arxiv_2205_02351.section_4_2_not_optimal_for_lp3_and_milp`): on a 2-machine, 3-job instance (`r = (0, 5, 5)`, `p_{*,0} = 10`, `p_{0,1} = 5`, `p_{1,2} = 5`), the unique `LP3`- and `MILP`-optimal distribution `d` (`C_max = 10`) has `1 = m - 1` distribution preemption and satisfies `AtMostOnePreemptedPerMachine`, yet the globally optimal makespan is `12.5 > 10` (achieved by a verified schedule) and every feasible schedule extending the Section 4.2 preempted-job placement (`[0, 5)` on M0, `[5, 10)` on M1) has makespan at least `15 > 12.5`. Downstream results not formalized (depend on refuted Section 4.2 optimality claim): the abstract and introduction claims (`main.tex:100-104`, `main.tex:182-186`) that the Section 4.2 construction produces a globally optimal schedule whenever an `LP3`- or `MILP`-optimal distribution has at most `m - 1` preemptions.
- **Section 7.1 optimality claim (`main.tex:107`, `main.tex:189`, `main.tex:1137`, `main.tex:1303`, `main.tex:1723`, `arXiv:2205.02351`)** — disproved by `Papers.arxiv_2205_02351.section_7_1_optimality_disproof` and `Papers.arxiv_2205_02351.section_7_1_table3_suboptimal` (supported by `Papers.arxiv_2205_02351.section_7_1_not_optimal_respecting_distribution`): on Example 1 Distribution 2, Table 3 (`main.tex:1331-1520`) yields makespan `23` while `ex1Dist2_admits_opt_schedule` achieves `21 < 23`; on the 2-machine, 3-job instance `sec71CounterInst` (`r = (0, 4, 4)`, `p_{*,0} = 8`, `p_{0,1} = 10`, `p_{1,2} = 8`) with `LP3`- and `MILP`-optimal distribution `sec71CounterDist` (`T = [[4, 10, 0], [4, 0, 8]]`), the globally optimal makespan respecting `sec71CounterDist` is `15`, yet greedy max-load selection at `τ = 0` (`main.tex:1155-1159`) uniquely forces `D¹ = {(0, 0)}`, where the literal Lawler–Labetoulle jump (`δ¹ = 2`) stalls at `τ = 2` with `δ² = 0` and the non-stalling Table 3/4 jump (`δ¹ = 4`) leaves Machine `1` with load `12` so every valid continuation trace has makespan at least `16 > 15`. Downstream results not formalized (depend on refuted Section 7.1 optimality claim): the claims at `main.tex:107-109`, `main.tex:189-191`, `main.tex:1137-1138`, and `main.tex:1723-1725` that the Section 7.1 extended procedure always returns a minimum-makespan schedule respecting an arbitrary given distribution.

## Formalization Notes

- **Section 4.1 hypothesis and preemption bound (`main.tex:429-430, 433, 454-458`, `arXiv:2205.02351`)**:
  - The prose at `main.tex:429-430` suggests that having at most `m - 1` distribution preemptions implies at most one preempted part per machine. `Papers.arxiv_2205_02351.section_4_1_preemptions_not_imply_atMostOnePerMachine` exhibits an `m = 4` `LP2`-optimal distribution with `distPreemptions = 2 ≤ 3` and `preemptedPartCount = 4 ≤ 4` where Machine 0 carries two distinct preempted jobs. Accordingly, the Section 4.1 theorems take the explicit hypothesis `d.AtMostOnePreemptedPerMachine`.
  - The prose at `main.tex:433, 454-458` states an upper bound of `2 m - 4` preemptions for `m ≥ 3`. `Papers.arxiv_2205_02351.section_4_1_counterexample_two_m_minus_four` proves that for `m = 3`: (i) on a tight `m = 3` instance (`J0` with `p = 10` on all three machines and dedicated jobs of lengths `7, 7, 6`), *every* optimal preemptive schedule has at least `3 = 2 m - 3 > 2 = 2 m - 4` preemptions (matching `section_4_1_rightAligned_feasible`); and (ii) on a second `m = 3` instance (`p = 9` and dedicated jobs `7, 7, 7`), the literal Section 4.1 construction attains `4 = 2 m - 2 > 2` preemptions (matching `section_4_1_littlePreemptive_feasible`).
- **Section 4.2 optimality (`main.tex:100-104, 182-186, 482-485`, `arXiv:2205.02351`)**: The positive claim that preempted jobs complete by `C` under `LP3Feasible d C` and `AtMostOnePreemptedPerMachine` is proved in `section_4_2_preempted_complete_by_bound`, while the stronger optimality claim for `LP3`/`MILP`-optimal distributions is refuted by `Papers.arxiv_2205_02351.section_4_2_optimality_disproof` and `Papers.arxiv_2205_02351.section_4_2_not_optimal_for_lp3_and_milp`.
- **Section 5, Example 1 (`main.tex:596-616`, `arXiv:2205.02351`)**: In the continuous real linear program `LP2`, the unique optimal objective value on `ex1Inst` (`r_4 = 8`) is `35 / 2 = 17.5` rather than the integer-rounded value `18` listed in `main.tex:596-597`; moreover, `ex1LP2OptDist`, `ex1Dist1`, and `ex1Dist2` each admit globally optimal makespan-21 schedules (`ex1_lp2Opt_unique_and_admits_opt_schedule`, `ex1Dist1_admits_opt_schedule`, `ex1Dist2_admits_opt_schedule`). The general weakness statement for `LP2` and `LP3` holds unconditionally via Example 2 (`exists_instance_no_opt_schedule_respects_lp2_or_lp3_opt`).
- **Section 5, Example 2 (`main.tex:684-685`, `arXiv:2205.02351`)**: We follow the prose specification of release times `r = (3, 5, 5, 1)` (`main.tex:682-683`) consistent with Distribution A, Distribution B, and Fig. 3b; the inline formula at `main.tex:684-685` contains minor typographical swaps (`r_4 = 3`, `r_1 = 1`, `r_3 = 5` repeated).
- **Section 6, Example 1b (`main.tex:815-824`, `arXiv:2205.02351`)**: Exact rational analysis (`ex1b_milp_optimal_unique`, `ex1b_makespan_ge_81_div_4_of_milpOpt`, `ex1bOptSchedule_isOptimal`) determines the unique `MILP` optimum `77 / 4 = 19.25` (tighter than the paper's `20`), proves every schedule respecting it has makespan at least `81 / 4 = 20.25`, and constructs a globally optimal makespan-20 schedule, establishing `exists_instance_no_opt_schedule_respects_milp_opt`.
- **Section 7, Example 4 (`main.tex:961-962, 1051-1054`, `arXiv:2205.02351`)**: `ex4_table1_optimal_and_splits` verifies that Table 1 produces an optimal makespan-18 schedule splitting Job 5 on Machine 4; additionally, `ex4_no_noSplit_schedule_respecting_dist` proves that no feasible makespan-18 schedule respecting `ex4Dist` can satisfy `IsNoSplit`.
- **Section 7.1, Tables 2–4 (`main.tex:1274, 1303-1305, 1643-1649`, `arXiv:2205.02351`)**: Minor typographical entries in the printed tables (`3` instead of `1` in Table 2 Q4 at `main.tex:1274`; off-by-1 entries in Table 4 Q6 at `main.tex:1643-1649`) are corrected to match the prose arithmetic (`example3_table2_trace`, `example1_dist3_table4_trace`). The general optimality claim for Section 7.1 is refuted by `Papers.arxiv_2205_02351.section_7_1_optimality_disproof`, `Papers.arxiv_2205_02351.section_7_1_table3_suboptimal`, and `Papers.arxiv_2205_02351.section_7_1_not_optimal_respecting_distribution`.
