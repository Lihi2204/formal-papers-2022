# Worst-Case Analysis of LPT Scheduling on Small Number of Non-Identical Processors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Takuto Mitsunobu, Reiji Suda, and Vorapong Suppakitpaisarn, *"Worst-Case Analysis of LPT Scheduling on Small Number of Non-Identical Processors"* (`arXiv:2203.02724`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Worst-Case Analysis of LPT Scheduling on Small Number of Non-Identical Processors*
- **Author(s)**: Takuto Mitsunobu, Reiji Suda, Vorapong Suppakitpaisarn
- **Copyright**: Copyright © 2022 Takuto Mitsunobu, Reiji Suda, Vorapong Suppakitpaisarn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.02724 (`arXiv:2203.02724v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For `m ≥ 1` uniform (non-identical) processors with positive speeds `s : Fin m → ℝ` and `n` tasks with non-negative sizes `t : Fin n → ℝ`, let `ρ_m` denote the unique positive real root of the characteristic polynomial `2 x^m - x^{m-1} - ⋯ - x - 2 = 0`. This formalization proves **Theorem 3** of `arXiv:2203.02724`: for `m ∈ {3, 4, 5}`, the tight worst-case approximation ratio of Longest Processing Time (LPT) scheduling on `m` uniform processors equals `ρ_m` (both upper-bounded by `ρ_m` across every valid LPT schedule and attained by the `(m, m + 1)` Gonzalez–Ibarra–Sahni family).

All declarations live in `namespace Papers.arxiv_2203_02724` and are exported through `Papers/arxiv_2203_02724.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2203_02724/Poly.lean` | Characteristic polynomials `charPoly`, unique positive roots `rho`, strict monotonicity, numerical bounds (`ρ_2 > 1.28`, `ρ_3 > 4/3`, `ρ_3 > 1.38`, `ρ_4 > 1.43`, `ρ_5 > 1.45`), and positivity criteria |
| `Papers/arxiv_2203_02724/Defs.lean` | Scheduling instances `Instance`, makespan, optimal makespan, non-deterministic LPT schedules (`IsLPTSchedule`), worst-case ratio `approxRatio`, minimality `IsMinimal`, normalization `IsNormalized`, domination `Dominates`, and reduction to canonical minimal instances |
| `Papers/arxiv_2203_02724/Domination.lean` | Lemma 2 (`lemma_sec21`), Principle of Domination (`principle_of_domination`), Lemma 4 (`lemma_sec31_opt`, `lemma_sec31_lpt`), Lemma 5 (`lemma_sec32`), and Lemma 15 (`lemma_lem15`) |
| `Papers/arxiv_2203_02724/NPlusOne.lean` | Gonzalez–Ibarra–Sahni instances `gisInstance`, Theorem 1 (`theorem_thm1`), two-processor tight bound (`approxRatio_le_rho_two`), and Lemma 1 (`lemma_lem1`) |
| `Papers/arxiv_2203_02724/NPlusTwoStructure.lean` | Section 4 structural Lemmas 5–12 (`lemma_sec41`, `exists_lpt_nPlusTwo`, `lemma_sec42`, `exists_opt_nPlusTwo`, `lemma_sec43`, `lemma_pO_lt_tauL`, `lemma_opt_pO_eq`, `lemma_lem11`, `lemma_lem12`, `lemma_lem122`) and pigeonhole speed-task bounds |
| `Papers/arxiv_2203_02724/NPlusTwo.lean` | Lemma 13 (`lemma_lem13`) and Theorem 2 (`theorem_thm2`: no `(m, m + 2)` instance is minimal) |
| `Papers/arxiv_2203_02724/Main.lean` | Tight upper bounds for `m = 3, 4, 5`, Theorem 3 (`theorem_main`, `worstCaseApproxRatio_eq_rho`, `lpt_makespan_le_rho_mul_opt`), and concrete non-degenerate witnesses |

## Paper-to-Lean Correspondence

Every compiled definition, lemma, and theorem in `main.tex` is formalized 1:1 under `namespace Papers.arxiv_2203_02724`:

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Lemma 1 (, L103–105) | `Papers.arxiv_2203_02724.lemma_lem1`, `gisInstance`, `approxRatio_gisInstance`, `approxRatio_le_rho_two` |
| Definition (Minimality, L109–113) | `Papers.arxiv_2203_02724.IsMinimal` |
| Lemma 2 (, L115–118) | `Papers.arxiv_2203_02724.lemma_sec21` |
| Definition (Domination, L122–124) | `Papers.arxiv_2203_02724.Dominates` |
| Lemma 3 (Principle of Domination, L130–132) | `Papers.arxiv_2203_02724.principle_of_domination` |
| Lemma 4 (, L158–163) | `Papers.arxiv_2203_02724.lemma_sec31_opt`, `Papers.arxiv_2203_02724.lemma_sec31_lpt` |
| Lemma 5 (, L167–169) | `Papers.arxiv_2203_02724.lemma_sec32` |
| Theorem 1 (, L176–178) | `Papers.arxiv_2203_02724.theorem_thm1` |
| Lemma 6 (, L192–196) | `Papers.arxiv_2203_02724.lemma_sec41`, `lemma_sec41_strict`, `lemma_sec41_le` |
| Lemma 7 (, L206–208) | `Papers.arxiv_2203_02724.lemma_sec42`, `exists_opt_nPlusTwo` |
| Lemma 8 (, L220–222) | `Papers.arxiv_2203_02724.lemma_sec43` |
| Lemma 9 (unlabeled `p_O < τ_L`, L228–230) | `Papers.arxiv_2203_02724.lemma_pO_lt_tauL` |
| Lemma 10 (unlabeled `T*_I(p_O) = {m+1, m+2}`, L235–237) | `Papers.arxiv_2203_02724.lemma_opt_pO_eq` |
| Lemma 11 (, L243–245) | `Papers.arxiv_2203_02724.lemma_lem11` |
| Lemma 12 (, L254–256) | `Papers.arxiv_2203_02724.lemma_lem12` |
| Lemma 13 (, L261–263) | `Papers.arxiv_2203_02724.lemma_lem122` |
| Lemma 14 (, L269–271) | `Papers.arxiv_2203_02724.lemma_lem13` |
| Theorem 2 (, L318–320) | `Papers.arxiv_2203_02724.theorem_thm2` |
| Lemma 15 (, L363–365) | `Papers.arxiv_2203_02724.lemma_lem15` |
| Theorem 3 (Main Theorem, L373–375) | `Papers.arxiv_2203_02724.theorem_main`, `worstCaseApproxRatio_eq_rho`, `lpt_makespan_le_rho_mul_opt` |

## Conventions & Witnesses

- **Indexing**: Processors and tasks are 0-indexed (`Fin m` and `Fin n`), so 1-indexed processor `1` and final task `n` in `main.tex` correspond to `⟨0, _⟩` and `⟨n - 1, _⟩` in Lean. In `main.tex` line 96, `T'_I(p)` denotes the LPT task set excluding the final task (`lptWithoutLast A p`).
- **Non-deterministic LPT schedules**: `IsLPTSchedule I A` allows arbitrary non-increasing task permutations and arbitrary tie-breaking among processors attaining the minimum tentative completion time; `lptMakespan I` is the supremum of makespans over all valid LPT schedules. Upper bounds hold for every valid LPT schedule, and on `gisInstance m` every valid LPT schedule attains `ρ_m`.
- **Joint non-vacuity witnesses**: `witness_main_attained` exhibits concrete non-degenerate `(m, m + 1)` instances for `m ∈ {3, 4, 5}` attaining `makespan I A = ρ_m * optMakespan I` with `1 < ρ_m`; `isMinimal_gisInstance_two` and `isMinimal_gisInstance_three` certify that `IsMinimal` is non-vacuously inhabited on non-trivial instances.
