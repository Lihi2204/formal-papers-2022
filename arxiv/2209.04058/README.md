# Strategyproof Scheduling with Predictions (`arXiv:2209.04058`)

Lean 4 formalization of Eric Balkanski, Vasilis Gkatzelis, and Xizhi Tan, *"Strategyproof Scheduling with Predictions"* (`arXiv:2209.04058`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Strategyproof Scheduling with Predictions*
- **Author(s)**: Eric Balkanski, Vasilis Gkatzelis, Xizhi Tan
- **Copyright**: Copyright © 2022 Eric Balkanski, Vasilis Gkatzelis, Xizhi Tan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.04058 (`arXiv:2209.04058`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modeling

All declarations live in `namespace Papers.arxiv_2209_04058` and build directly on the canonical unrelated-machine scheduling and mechanism-design carriers from `CslibFrontier`:

- `CslibFrontier.GameTheory.Mechanism.Scheduling.UnrelatedMachines`: `IsNonnegProfile`, `IsPositiveProfile`, `rowLoad`, `load`, `totalWork`, `makespan`, `optMakespan`, `Mechanism`, `Mechanism.utility`, `Mechanism.IsDSIC`, `Mechanism.IsDSICOn`, `Mechanism.IsIR`, `Mechanism.IsDSICOn.rowLoad_sub_le`, `Mechanism.IsDSICOn.alloc_eq_iff_of_lt_of_gt`, `minWorkMechanism`, `minWorkMechanism_isDSIC`, and single-machine/single-job boundary theorems.
- `CslibFrontier.GameTheory.Mechanism.Taxation`: `Cslib.GameTheory.Mechanism.IsCyclicallyMonotoneOn`, `isImplementableOn_iff_isCyclicallyMonotoneOn`, and `isImplementableOn_iff_exists_prices`.

The mechanisms are formalized over `ℝ` (`noncomputable` via real extrema and exact tie-breaking) and parameterized by any `α`-approximation scheduling algorithm `algo` (`IsApproxSchedulingAlg algo IsPositiveProfile α`); polynomial-time runtime complexity (such as the `α = 2` algorithm of Lenstra–Shmoys–Tardos) is not modeled. Multiplicative ratios and prediction error `η(p, p̂)` are stated on strictly positive processing-time profiles (`IsPositiveProfile`), while worst-case robustness upper bounds hold on all nonnegative actual profiles (`IsNonnegProfile`), and strategyproofness (`Mechanism.IsDSIC`) holds across all real profiles.

## Module Overview & Main Results

| Module | Source section (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2209_04058/Defs.lean` | §2 (`sec:prelims`, L241–267) | `AllocRule`, `IsMonotoneOn`, `IsMonotone`, `IsImplementableOn`, `PredictionMechanism`, `IsStrategyproofOn`, `IsConsistentOn`, `IsRobustOn`, `predictionError`, `HasErrorApproxOn`, `IsApproxSchedulingAlg`, `optSchedule`, `weightedMinAlloc`, `weightedMinMechanism`, `weightedMinMechanism_isDSIC`, `weightedMinMechanism_isIR`, `weightedMinAlloc_isMonotone` |
| `Papers/arxiv_2209_04058/Monotonicity.lean` | §2 Lemma 1 (`lem:monotonicity`, L253–255) | `isImplementableOn_iff_isMonotoneOn`, `isImplementable_iff_isMonotone`, `isImplementableOn_pos_iff_isMonotoneOn_pos`, `isImplementableOn_nonneg_iff_isMonotoneOn_nonneg` (complete Saks–Yu + Rochet proof via Goursat triangle subdivision and `Taxation.lean`) |
| `Papers/arxiv_2209_04058/SimpleScaledGreedy.lean` | §3 (`sec:warmup`, L269–386) & App. A (`sec:appwarmuplemma`, L770–814) | `simpleScaledGreedyMechanism`, `simpleScaledGreedy_load_inter_le` (`lem:boundcap`), `simpleScaledGreedy_ratio_eq_card_of_mem_sdiff` (`lem:scalefactorn`), `simpleScaledGreedy_load_sdiff_le` (`lem:boundintersect`), `simpleScaledGreedy_isConsistent` (`lem:wconsistency`), `simpleScaledGreedy_isRobust` & `simpleScaledGreedy_robustness_lowerBound` (`lem:wrobustness`, tight `n(n - 1) ≤ β ≤ n²`), `simpleScaledGreedy_isStrategyproof` (`lem:wstrategyproof`), `simpleScaledGreedy_main` (Theorem L381) |
| `Papers/arxiv_2209_04058/ScaledGreedy.lean` | §4 (`sec:scaledGreedy`, L388–608) | `ScaledGreedyState`, `scaledGreedyRun`, `scaledGreedyMechanism`, `scaledGreedy_ratio_ge_one`, `scaledGreedy_ratio_eq_one_of_ge` (`obs:rbiggerthan1`), `scaledGreedy_load_inter_le` (`lem:boundcap2`), `scaledGreedy_J_eq_sdiff` (`lem:jobassignment`), `scaledGreedy_load_sdiff_lt`, `scaledGreedy_load_sdiff_le` (`lem:upperboundvalforsi`), `scaledGreedy_isConsistent` (`lem:consistency`), `scaledGreedy_decreasingRatio` (`lem:decreasingratio`), `scaledGreedy_setAsideOpt` (`lem:setasideopt`), `scaledGreedy_sumMaxRatio_le` (`lem:sumscalar`), `scaledGreedy_isRobust` (`lem:robustness`), `scaledGreedy_isStrategyproof` (`lem:astrategyproof`), `scaledGreedy_main` (Theorem L602, generalized to all `γ > 0`) |
| `Papers/arxiv_2209_04058/ErrorTolerant.lean` | §5 (`sec:error`, L610–726) | `literalErrorTolerantScaledGreedyMechanism`, `errorTolerantScaledGreedyMechanism`, `errorTolerantScaledGreedy_J_eq_sdiff` (`lem:errorJ`), `errorTolerantScaledGreedy_errApprox_of_le` (`lem:errcons`), `errorTolerantScaledGreedy_isRobust` & `literalErrorTolerantScaledGreedy_isRobust` (`lem:errrobust`), `errorTolerantScaledGreedy_isStrategyproof`, `errorTolerantScaledGreedy_main` (Theorem L721), plus three counterexample theorems below |
| `Papers/arxiv_2209_04058/LowerBound.lean` | §6 (`sec:lower_bound`, L728–766) | `monotonicityApplication_machine` & `monotonicityApplication_eq_of_card_eq_two` (`lem:monotonicityapplication`), `monotonicityApplication_full_alloc_counterexample`, `no_bounded_robustness_of_one_consistent` (Theorem L735, for all `2 ≤ |Machine|` and `2 ≤ |Job|`), `one_consistent_and_one_robust_of_subsingleton_machine`, `one_consistent_and_one_robust_of_subsingleton_job`, `joint_nonvacuity_witness` |

## Formalization Notes

Three statement-level discrepancies in the compiled source (`main.tex`, `arXiv:2209.04058`) were encountered during formalization. Each is documented with a public counterexample theorem proved under standard Lean axioms together with the corresponding sharp repair.

1. **Scalar update scope in Mechanism 3 (`mech:errorversionscaledgreedy`, `main.tex:627-629`), Lemma `lem:errorJ` (`main.tex:645-648`), Lemma `lem:errcons` (`main.tex:663-666`), and Section 5 Theorem (`main.tex:721-723`)**:
   - The literal pseudocode of Mechanism 3 updates `r(i, j*) ← 1 / η̄²` for *every* machine `i` satisfying `p̂(i*, j*) ≤ p̂(i, j*)`. When `η̄ > 1` and `η(p, p̂) ≤ η̄`, setting `r(i, j*) = 1 / η̄²` on machines `i ≠ i*` causes the actual processing time `p(i, j*)` (up to `η̄` times smaller than `p̂(i, j*)`) to beat `p(i*, j*)` (up to `η̄` times larger than `p̂(i*, j*)`), even when `p̂(i*, j*) < p̂(i, j*)`.
   - On literal Mechanism 3 (`literalErrorTolerantScaledGreedyMechanism`), we prove two counterexamples under all standing and local hypotheses (`IsPositiveProfile`, `algo = optSchedule` with `α = 1`, `γ ∈ (0, n / 2 - 1)`, `η̄ = 2 ≥ 1`, `η(p, p̂) ≤ 2`):
     - `Papers.arxiv_2209_04058.literalErrorTolerantScaledGreedy_J_ne_sdiff_counterexample` (`Fin 3` machines, `Fin 2` jobs, `γ = 1 / 4`): shows `J₀ ≠ M₀ \ M̂₀`, refuting literal Lemma `lem:errorJ`.
     - `Papers.arxiv_2209_04058.literalErrorTolerantScaledGreedy_errcons_counterexample` (`Fin 31` machines, `Fin 31` jobs, `γ = 1`): jobs from 15 distinct sets `J_k` collide onto machine `0`, yielding makespan `≥ 24.5 > 24 ≥ (2 + γ) α η² OPT(p)` and refuting literal Lemma `lem:errcons` and the `η ≤ η̄` clause of the Section 5 Theorem.
   - **Repair**: Updating `r(i*, j*) ← 1 / η̄²` only for `i = i*` and `r(i, j*) ← 1` for `i ≠ i*` with `p̂(i*, j*) ≤ p̂(i, j*)` (`errorTolerantScaledGreedyMechanism`, matching the inequality `r(i, j) ≥ 1` for `i ∉ {i*, î_j}` used in the proof of Lemma `lem:errorJ` at `main.tex:650-655`) preserves strategyproofness and robustness while restoring Lemma `lem:errorJ` (`errorTolerantScaledGreedy_J_eq_sdiff`), Lemma `lem:errcons` (`errorTolerantScaledGreedy_errApprox_of_le`), and the Section 5 Theorem (`errorTolerantScaledGreedy_main`).

2. **Error-tolerance lower bound `η̄ > 0` vs `η̄ ≥ 1` in Section 5 (`main.tex:616,692-695,721-723`)**:
   - The source states `η̄ > 0` in Mechanism 3, Lemma `lem:errrobust`, and the Section 5 Theorem. However, the multiplicative error always satisfies `η(p, p̂) ≥ 1`, and the proof of Lemma `lem:errrobust` (`main.tex:697`) uses `1 / η̄² ≤ 1` (equivalently `1 ≤ η̄`). For `0 < η̄ < 1`, `(1 + 1 / γ) η̄² n` can be strictly less than `1`, as witnessed for both repaired and literal Mechanism 3 on `Fin 3` machines, `Fin 1` job, `γ = 1 / 4`, `η̄ = 1 / 10` by `Papers.arxiv_2209_04058.errorTolerantScaledGreedy_errrobust_counterexample_of_lt_one`.
   - **Repair**: Requiring `1 ≤ η̄`, Lemma `lem:errrobust` holds for both repaired (`errorTolerantScaledGreedy_isRobust`) and literal (`literalErrorTolerantScaledGreedy_isRobust`) Mechanism 3.

3. **Full-allocation equality `x' = x` in Lemma `lem:monotonicityapplication` (`main.tex:731-733`)**:
   - Lemma `lem:monotonicityapplication` states that strictly decreasing machine `i`'s processing times on its assigned jobs and strictly increasing them on its unassigned jobs leaves the entire schedule unchanged (`x' = x`). For any number of machines, strategyproofness guarantees invariance of machine `i`'s own job set (`Papers.arxiv_2209_04058.monotonicityApplication_machine`, recalling `Cslib.GameTheory.Scheduling.Mechanism.IsDSICOn.alloc_eq_iff_of_lt_of_gt`), which implies full schedule equality `x' = x` when `Fintype.card Machine = 2` (`Papers.arxiv_2209_04058.monotonicityApplication_eq_of_card_eq_two`, the exact case used in Section 6).
   - For `n ≥ 3`, machine `i`'s report can affect how jobs not assigned to `i` are split among other machines without violating DSIC, witnessed on `Fin 3` machines and `Fin 1` job by `Papers.arxiv_2209_04058.monotonicityApplication_full_alloc_counterexample`.
