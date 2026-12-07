# Formalization of *New heuristic to choose a cylindrical algebraic decomposition variable ordering motivated by complexity analysis* (`arXiv:2206.13480`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *New heuristic to choose a cylindrical algebraic decomposition variable ordering motivated by complexity analysis*
- **Author(s)**: Tereso del Río, Matthew England
- **Copyright**: Copyright © 2022 Tereso del Río, Matthew England (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.13480 (`arXiv:2206.13480v1`); DOI: https://doi.org/10.1007/978-3-031-14788-3_17
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 (`v4.36.0`) package formalizes the mathematical definitions, CAD complexity analysis, variable-ordering heuristics, worked polynomial examples, and evaluation metric properties of Tereso del Río and Matthew England (`arXiv:2206.13480`) in `namespace Papers.arxiv_2206_13480`, building directly on `Mathlib` and `TauCeti.Geometry.RealAlgebraic` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Scope note:** All deductive mathematical definitions, bounds, constructions, worked algebraic examples, and metric properties in Sections 1–6 are formalized without `sorry`. The empirical Maple/SMT-LIB benchmarking experiments, runtime tables, and survival/adversarial plots in Sections 4–5 (Table 1 and Figures 2–4) are experimental measurements outside the scope of deductive formalization.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2206_13480.Defs` | Degree sums (Eq. 1), Brown features, `sotd`, variable-ordered CADs (`IsCADForOrdering`), projection chains (`ProjChain`, `collinsProjChain`, `IsDelineableChain`), `maxCellsBound` (Eq. 2), `modsScore` (Eq. 3), `logmodsScore`/`logmodsScoreBase` (Eq. 4), and `markup`/`rawMarkup`. |
| `Papers.arxiv_2206_13480.ComplexityBound` | Root-count bounds, exact stack and CAD cell counts, existence of sign-invariant CADs satisfying Eq. 2 along Collins and general delineable chains, exact sharpness on coordinate grids, and dominant-term asymptotics for Eq. 2 vs. Eq. 3 (`mods`). |
| `Papers.arxiv_2206_13480.OrderingExample` | Figure 1 (`x^2 - y`): explicit 3-cell sign-invariant CAD under `y ≻ x`, universal 3-cell lower bound, explicit 9-cell sign-invariant CAD under `x ≻ y`, and universal 9-cell lower bound under `x ≻ y`. |
| `Papers.arxiv_2206_13480.Heuristics` | `brown`, `sotd`, `greedy-sotd`, `mods`, `gmods`, and `logmods` selectors and optimality predicates, projection-step complexity counts (`n`, `n(n+1)/2`, `O(n!)`), `logmods` properties, full algebraic verification of the running example `S_3`, formalization-note witnesses, and joint non-vacuity witness. |
| `Papers.arxiv_2206_13480.EvaluationMetrics` | Uniqueness clustering (`cellProfileSetoid`), analytical properties and worked examples of `markup` vs. `rawMarkup`, timeout boundedness, and monotonicity and discrete convexity of survival curves. |
| `Papers.arxiv_2206_13480` | Top-level re-export module. |

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2206_13480.*`) |
| :--- | :--- |
| Section 1.1 (`main.tex:51, 60, 63`): CAD relative to variable ordering; lifting cell counts `2t + 1` and `∑ (2 k_C + 1)` | `IsCADForOrdering`, `ncard_stackCells_eq`, `ncard_biUnion_stackCells_eq_sum`, `exists_isCAD_one_signInvariant_ncard_le` |
| Section 1.2 & Figure 1 (`main.tex:71-79`): `x^2 - y` yields 3 cells under `y ≻ x` vs. 9 cells under `x ≻ y` | `parabolaPoly`, `exists_isCAD_parabola_y_gt_x`, `three_le_ncard_parabola`, `exists_isCAD_parabola_x_gt_y`, `nine_le_ncard_parabola_x_gt_y` |
| Section 2.1 (`main.tex:99-116`): Brown heuristic and running example `S_3` (`x_3 ≻ x_2 ≻ x_1`) | `maxVarDegree`, `maxTotalDegreeContaining`, `numTermsContaining`, `brownKey`, `brownSelect`, `brownKey_exampleS₃`, `brownSelect_exampleS₃`, `brownSelect_exampleS₂` |
| Section 2.2 (`main.tex:124-132`): `sotd`, `greedy-sotd`, projection counts `n(n+1)/2` and `O(n!)`, and `sotd = 43` on `S_3` | `sotdPoly`, `sotdSet`, `sotdChain`, `greedySotdSelect`, `IsSotdOptimal`, `greedySotdProjections_eq`, `singleCADProjections_lt_greedySotdProjections`, `prefixSharedProjections_le_three_mul_factorial`, `sotd_example_sets` |
| Section 3.1 Eq. (1) (`main.tex:154-158`): Degree sum `D_x(S)` and real-root bound | `degreeSum`, `card_roots_biUnion_le_sum_natDegree`, `card_roots_eval_biUnion_le_degreeSum`, `delineation_count_le_degreeSum` |
| Section 3.1 Eq. (2) (`main.tex:160-167`): Final CAD cell upper bound `∏ (2 D_{x_i}(S_i) + 1)` and sharpness | `maxCellsBound`, `exists_isCAD_signInvariant_ncard_le_collins`, `exists_isCAD_signInvariant_ncard_le_of_delineableChain`, `isDelineableChain_collinsProjChain`, `exists_sharp_cad_eq_maxCellsBound`, `delineableChain_nonvacuity_witness` |
| Section 3.1 Eq. (3) (`main.tex:171-181`): Dominant term `mods = ∏ D_{x_i}(S_i)` and `2233` on `S_3` | `modsScore`, `IsModsOptimal`, `maxCellsBoundOfDeg_eq_sum_powerset`, `two_pow_mul_mods_lt_maxCellsBound`, `maxCellsBound_le_three_pow_mul_mods`, `tendsto_maxCellsBound_div_mods`, `modsOfDeg_tie_broken_by_maxCellsBound`, `example_proj_x3_discr`, `example_proj_x1_resultant`, `maxCellsBound_exampleS₃_chain` |
| Section 3.2 (`main.tex:185-191`): Greedy `mods` (`gmods`) and `x_3 ≻ x_1 ≻ x_2` on `S_3` | `gmodsSelect`, `degreeSum_exampleS₃`, `degreeSum_exampleS₂`, `degreeSum_exampleS₁`, `gmodsSelect_exampleS₃`, `gmodsSelect_exampleS₂` |
| Section 3.3 Eq. (4) (`main.tex:194-207`): `logmods` heuristic, `+ 1` shift motivation, and bounds | `logmodsScore`, `logmodsScoreBase`, `IsLogmodsOptimal`, `IsLogmodsBaseOptimal`, `logmods_shift_motivation`, `logmodsOfDeg_pos`, `logmodsOfDeg_mono`, `logmodsOfDeg_le_maxCellsBound`, `logmodsBaseOfDeg_ten_le_maxCellsBound` |
| Section 4.1.3 (`main.tex:233-237`): Uniqueness clustering by cell-count profile | `cellProfileSetoid`, `cellProfileSetoid_of_equiv`, `card_uniqueness_clusters_le`, `card_uniqueness_clusters_lt_of_duplicate` |
| Section 4.2.2–4.2.3 (`main.tex:249-280`): `Markup` metric, timeout penalty `2 * limit`, worked examples | `rawMarkup`, `markup`, `timeoutPenalizedTime`, `markup_eq_sub_div`, `markup_eq_zero_iff`, `markup_strictMono_left`, `markup_strictAnti_base`, `markup_lt_rawMarkup`, `markup_le_excess`, `markup_timeout_le`, `rawMarkup_timeout_unbounded`, `rawMarkup_example_problemA`, `rawMarkup_example_problemB`, `rawMarkup_example_fast`, `markup_example_fast`, `markup_example_fast_bounds` |
| Section 5 (`main.tex:292`): Survival plot cumulative curve | `survivalCurve`, `survivalCurve_mono`, `survivalCurve_succ`, `survivalCurve_convex`, `survivalCurve_le_of_le` |

## Formalization Notes

1. **Degree-sum subscript in Section 3.1 (`main.tex:177-180`, `arXiv:2206.13480`):** The worked calculation on `S_3 = {x_3^3 + x_2^3 + x_2 - x_1^4, x_2^3 - x_1}` reads "The degree sum of $x_1$ in $S_3$ is $D_{x_e}(S_3) = d_{x_e}(x_3^3 + x_2^3 + x_2 - x_1^4) + d_{x_e}(x_2^3 - x_1) = 3 + 0 = 3$." Both $x_1$ and $x_e$ appear to be typographical slips for $x_3$, as confirmed in Section 3.2 (`main.tex:191`), which states $D_{x_1}(S_3) = 5$, $D_{x_2}(S_3) = 6$, and $D_{x_3}(S_3) = 3$. This is recorded in `Papers.arxiv_2206_13480.exampleS₃_degreeSum_x1_ne_three`.
2. **Numerical evaluation of `logmods` in Section 3.3 (`main.tex:202-207`, `arXiv:2206.13480`):** For the degree sums $(D_{x_3}(S_3), D_{x_1}(S_2), D_{x_2}(S_1)) = (3, 5, 14)$, Equation (4) (`∏ (2 log(D + 1) + 1)`) evaluates to approximately `18.89` with base-10 logarithm and `110.95` with the natural logarithm, rather than the printed value `15.43`. The value `15.43` matches the unshifted base-10 product `∏ (2 log_10(D) + 1) ≈ 15.428`. Both the shifted bounds (`18.87 < logmodsBaseOfDeg 10 ![14, 5, 3] < 18.91` and `110 < logmodsOfDeg ![14, 5, 3]`) and the unshifted match (`15.425 < logmodsUnshiftedBaseOfDeg 10 ![14, 5, 3] < 15.435`) are proved in `Papers.arxiv_2206_13480.logmods_exampleChain_bounds`.
3. **Brown tie-breaker feature 3 (`main.tex:108, 116`, `arXiv:2206.13480`):** Item 3 of the Brown heuristic definition (`main.tex:108`) counts the number of terms containing the variable (giving `1` for $x_3$ and `3` for $x_2$ on `S_3`), whereas the walkthrough sentence (`main.tex:116`) notes that $x_3$ reaches the maximum degree in `1` term while $x_2$ does so in `2`. Both counts (`numTermsContaining` and `numMaxTotalDegreeTermsContaining`) are formalized and verified in `Papers.arxiv_2206_13480.brownKey_exampleS₃`; both break the tie in favor of $x_3$.

## Verification

Built and checked against the pinned `FormalPapers` toolchain (`v4.36.0`) using:

```bash
lake build
lake exe module-system Papers.arxiv_2206_13480
lake exe axioms --module Papers.arxiv_2206_13480
lake exe runLinter --no-build
```
