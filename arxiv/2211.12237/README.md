# Reduced CBC-DBD Construction of Lattice Point Sets (`arXiv:2211.12237v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Kritzer and Onyekachi Osisiogu, *"On a reduced digit-by-digit component-by-component construction of lattice point sets"* (`arXiv:2211.12237v1`, submitted 2022-11-22), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All paper declarations live inside `namespace Papers.arxiv_2211_12237`.

## Formalization Notes

All citations below refer to the compiled LaTeX source `Manuscript_Kritzer_Osisiogu.tex` of Peter Kritzer and Onyekachi Osisiogu, *"On a reduced digit-by-digit component-by-component construction of lattice point sets"*, `arXiv:2211.12237v1` (2022-11-22).

### 1. Weight exponent in `\eqref{eq:decay_func}` (Section 2, line 361)

- **Source location**: `Manuscript_Kritzer_Osisiogu.tex`, lines 358–362, with norm lines 372–375 and worst-case error `\eqref{eq:wce-infty}` (lines 387–392), in `arXiv:2211.12237v1`.
- **Note**: Equation `\eqref{eq:decay_func}` prints
  $$r_{\alpha,\boldsymbol{\gamma}}(\boldsymbol{\ell}) := \prod_{j \in \operatorname{supp}(\boldsymbol{\ell})} \gamma_j |\ell_j|^\alpha$$
  with exponent `+1` on $\gamma_j$, whereas the paper's weight convention (Section 1, lines 222–223: smaller $\gamma_j$ yields smaller coordinate influence) and every downstream application of $r_{\alpha,\boldsymbol{\gamma}}(\boldsymbol{\ell})^{-1}$—including Case 1 of Proposition 1 (`\label{prop:trunc_error}`, line 525), Case 2 (line 550), Theorem 1 (`\label{thm:T_target_CBCDBD}`, line 683), and Section 5 (line 1584)—require $\gamma_j$ in the numerator of $r_{\alpha,\boldsymbol{\gamma}}(\boldsymbol{\ell})^{-1}$, i.e. $r_{\alpha,\boldsymbol{\gamma}}(\boldsymbol{\ell}) := \prod_{j \in \operatorname{supp}(\boldsymbol{\ell})} \gamma_j^{-1} |\ell_j|^\alpha$.
- **Lean counterexample**: `Papers.arxiv_2211_12237.erratum_decayWeightLiteral_prop_trunc_error` in [ErrataCounterexamples.lean](Papers/arxiv_2211_12237/ErrataCounterexamples.lean) exhibits valid parameters (`d = 1`, `m = 1`, `α = 2`, `γ_j = 1/10`, `w_j = 0`, `z_0 = 1`) satisfying all assumptions of Proposition 1 under which the literal `+1` exponent violates Proposition 1 (`\label{prop:trunc_error}`, line 488).
- **Amended formalization**: `Papers.arxiv_2211_12237.decayWeight` in [KorobovSpace.lean](Papers/arxiv_2211_12237/KorobovSpace.lean) uses `(γ j.1)⁻¹ * |(ℓ j : ℝ)| ^ α`, under which `worstCaseError_eq_sSup_unitBall`, `worstCaseError_eq_prod`, and `prop_trunc_error` all hold.

### 2. Generating vector interval condition in Theorem 1 (Subsection 3.2, line 662)

- **Source location**: `Manuscript_Kritzer_Osisiogu.tex`, Theorem 1, line 662, in `arXiv:2211.12237v1`.
- **Note**: Theorem 1 assumes $\boldsymbol{z} = (Y_1 z_1, \dots, Y_d z_d) \in \{1, \dots, N - 1\}^d$ with $Y_j = 2^{w_j}$ and all $z_j$ odd ($j \in [d]$). Whenever $d > d^* = \max\{j \in \mathbb{N} : w_j < m\}$, every coordinate $j > d^*$ has $w_j \ge m$ and thus $Y_j = 2^{w_j} \ge N$, so no odd integer $z_j$ can yield $1 \le Y_j z_j \le N - 1$. In particular, Algorithm 1 (`\label{alg:redCBCDBD}`, line 1096) sets $z_j = 1$ for $j > d^*$, giving $Y_j z_j = 2^{w_j} \ge N$. The proof of Theorem 1 uses only oddness of $z_j$ for $j \in [d^*]$ (matching the earlier $\boldsymbol{z} \in \mathbb{Z}^d$ formulation at line 422).
- **Lean counterexample**: `Papers.arxiv_2211_12237.erratum_thm_target_mem_interval_unsatisfiable` and `erratum_redCBCDBD_not_lt_N` in [ErrataCounterexamples.lean](Papers/arxiv_2211_12237/ErrataCounterexamples.lean) verify at `d = 2`, `m = 4`, `w = (0, 4)` (`d* = 1 < d`) that no odd `z` satisfies `1 ≤ 2^{w_j} z_j ≤ N - 1` and that `redCBCDBD 2 4 γ w` produces coordinate `16 > 15`.
- **Amended formalization**: `Papers.arxiv_2211_12237.thm_T_target_CBCDBD` and `thm_T_target_CBCDBD_effectiveDim` in [TargetEstimate.lean](Papers/arxiv_2211_12237/TargetEstimate.lean) drop the contradictory `{1, ..., N - 1}^d` containment requirement and hold for all `2 ≤ m` and odd `z_j`.

### 3. Omitted smoothness exponent $\alpha$ in $F_1(\boldsymbol{\gamma})$ in Corollary 1 Part 2 proof (Subsection 3.3, line 1423)

- **Source location**: `Manuscript_Kritzer_Osisiogu.tex`, proof of Corollary 1, line 1423, in `arXiv:2211.12237v1`.
- **Note**: In Part 2 of the proof of Corollary 1 (line 1423), $F_1(\boldsymbol{\gamma})$ is written as $\prod_{j=1}^\infty (1 + \gamma_j 4 \zeta(\alpha) 2^{w_j})$, omitting the factor $\alpha$ in the exponent of $2^{\alpha w_j}$ coming from Proposition 1 (`\label{prop:trunc_error}`, line 488; compare line 1380 for Part 1, which has $2^{\alpha w_j}$). Because $\sum_{j\ge 1} \gamma_j^{1/\alpha} 2^{w_j} < \infty$ with $\alpha > 1$ implies $\sum_{j\ge 1} \gamma_j 2^{\alpha w_j} < \infty$, the corrected product $F_1(\boldsymbol{\gamma}, \alpha) = \prod_{j=1}^\infty (1 + \gamma_j 4 \zeta(\alpha) 2^{\alpha w_j})$ is finite and bounds $N^\alpha (e_{N,d,\alpha,\boldsymbol{\gamma}}(\widetilde{\boldsymbol{z}}) - T_{\alpha,\boldsymbol{\gamma}}(N, \widetilde{\boldsymbol{z}}, \boldsymbol{w}))$, whereas the printed product with $2^{w_j}$ does not.
- **Lean counterexample**: `Papers.arxiv_2211_12237.erratum_cor_part2_literal_F1_fails` in [ErrataCounterexamples.lean](Papers/arxiv_2211_12237/ErrataCounterexamples.lean) constructs valid weights `γ_j = 2^{-(2j + 10)}`, `w = (0, 10, 10, ...)`, `α = 2` with `∑ γ_j^{1/2} 2^{w_j} < ∞`, and shows `corPart2LiteralF1 < 65 < 256 ≤ (2^10)^2 * (e - T)`.
- **Amended formalization**: `Papers.arxiv_2211_12237.cor_main_result_red_dbd_part2` in [ErrorConvergence.lean](Papers/arxiv_2211_12237/ErrorConvergence.lean) proves the corollary statement by applying `cor_main_result_red_dbd_part1` to weights `γ^{1/α}` with `F₁ = ∏' j, (1 + γ j * (4 * (riemannZeta α).re) * (2 : ℝ) ^ (α * w j))`.

### 4. Loop control and array index in Algorithm 2 (Subsection 4.1, lines 1506–1521)

- **Source location**: `Manuscript_Kritzer_Osisiogu.tex`, Algorithm 2, lines 1506–1521, in `arXiv:2211.12237v1`.
- **Note**:
  1. The `while s ≤ min{d, d*}` loop initializes `s = 1` (lines 1506–1508) and omits an increment `s ← s + 1` before `end while` (line 1521). Without `s ← s + 1`, the loop does not terminate whenever `1 ≤ min{d, d*}`. Starting at `s = 1` also accesses `w_0` outside 1-based `[1..d]` and re-multiplies `u` by the `γ_1` factor already initialized in lines 1500–1504 (whereas Algorithm 1 begins its loop at `s = 2` after fixing `z_1 = 1`).
  2. On line 1516, the vector update reads `u(k 2^{m - w_{s-1} - v})` on the right-hand side instead of `u(k 2^{m - w_s - v})`. By `\eqref{eq:fast-eval-h_sw}` and lines 1473–1484, `r(s - 1, v - w_{s-1} + w_s, k)` was stored at step `s - 1` at index `k 2^{m - w_{s-1} - (v - w_{s-1} + w_s)} = k 2^{m - w_s - v}`. When `w_s > w_{s-1}`, the printed index `k 2^{m - w_{s-1} - v}` exceeds `2^m - 1` (out of bounds for `u ∈ ℝ^{2^m - 1}`), and even when `< 2^m` it reads `r(s - 1, v, k)` instead of `r(s - 1, v - w_{s-1} + w_s, k)`.
- **Lean counterexample**: `Papers.arxiv_2211_12237.erratum_alg2_rhs_index_oob` and `erratum_alg2_rhs_index_mismatch` in [ErrataCounterexamples.lean](Papers/arxiv_2211_12237/ErrataCounterexamples.lean) exhibit `d = 2`, `m = 4`, `w = (0, 1)`, `v = 2`, where `k = 5` gives out-of-bounds index `20 ≥ 16` while `k = 1` gives `4 < 16` holding `r(1, 2, 1) ≠ r(1, 3, 1)`.
- **Amended formalization**: `Papers.arxiv_2211_12237.fastRedCBCDBDVec` and `fastRedCBCDBD` in [FastImplementation.lean](Papers/arxiv_2211_12237/FastImplementation.lean) advance over `s` starting after the `s = 0` (`1`-based `s = 1`) initialization and read `u` at `k * 2 ^ (m - w_s - v)`, and `fastRedCBCDBD_eq_redCBCDBD` proves exact equality with Algorithm 1 (`redCBCDBD`).

## Source & Attribution

- **Title**: *On a reduced digit-by-digit component-by-component construction of lattice point sets*
- **Author(s)**: Peter Kritzer, Onyekachi Osisiogu
- **Copyright**: Copyright © 2022 Peter Kritzer, Onyekachi Osisiogu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.12237 (`arXiv:2211.12237v1`, 2022-11-22); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered material**: All theoretical definitions, lemmas, propositions, theorems, corollaries, and constructive algorithms in Sections 1–4 of `arXiv:2211.12237v1`, together with the product-over-coordinates worst-case error formula in Section 5 (`worstCaseError_eq_prod`) and the weight-summability threshold `p < 2` in Subsection 5.1 (`summable_inv_cube_mul_two_pow_floor_iff`).
- **Out of scope**: Empirical numerical error plots and runtime benchmarks in Section 5 (Figures 1–2, Table 1) and narrative remarks in Section 6.
- **Source discrepancies**: Four discrepancies between the printed `arXiv:2211.12237v1` manuscript and its valid mathematical forms are documented in `## Formalization Notes`, with compiling counterexamples in [ErrataCounterexamples.lean](Papers/arxiv_2211_12237/ErrataCounterexamples.lean).

## Source-to-Module Mapping

| Paper Section / Labels | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1–2 (`sec:intro`, `sec:space`, Def. 1, `eq:decay_func`, `eq:f_space`, `eq:wce-infty`, Sec. 5 product) | [KorobovSpace.lean](Papers/arxiv_2211_12237/KorobovSpace.lean) | `latticePoint`, `latticeRule`, `charInd_eq_avg_cexp`, `dualLattice`, `projectedDualLattice`, `decayWeight`, `IsKorobovFun`, `fourier_error_identity`, `worstCaseError_eq_sSup_unitBall`, `worstCaseError_eq_prod` |
| Subsec. 2.1 (`eq:qual_meas`, Prop. 1 `prop:trunc_error`) | [TruncationError.lean](Papers/arxiv_2211_12237/TruncationError.lean) | `effectiveDim`, `effectiveDim_eq_min`, `truncBox`, `truncQualityT`, `truncQualityTAlpha`, `prop_trunc_error` |
| Subsec. 3.1–3.2 (Lem. 1 `lemma:expr_target_function`, Lem. 2 `lemma:diff_prod`, `H_qty`, Thm. 1 `thm:T_target_CBCDBD`) | [TargetEstimate.lean](Papers/arxiv_2211_12237/TargetEstimate.lean) | `lemma_expr_target_function`, `lemma_diff_prod`, `targetBlockSumH`, `totalTargetH`, `totalTargetH_eq_sum_lt`, `thm_T_target_CBCDBD`, `thm_T_target_CBCDBD_effectiveDim` |
| Subsec. 3.2 (Lem. 3 `avg_sum`, Def. 2 `def:h_rv`, Subsec. 4.1 `qualityFunc_eq_prod`) | [QualityFunction.lean](Papers/arxiv_2211_12237/QualityFunction.lean) | `tailTermS`, `avg_sum`, `qualityFunc`, `qualityFunc_eq_prod`, `avg_totalTargetH_eq_qualityFunc_add_tailTermS`, `qualityFunc_le_iff_avg_totalTargetH_le` |
| Subsec. 3.2–3.3 (Alg. 1 `alg:redCBCDBD`, base `H_{1,N}`) | [ReducedConstruction.lean](Papers/arxiv_2211_12237/ReducedConstruction.lean) | `redCBCDBDPartial`, `redCBCDBDCoeff`, `redCBCDBD`, `odd_redCBCDBDCoeff`, `redCBCDBDCoeff_bounds`, `totalTargetH_one_eq` |
| Subsec. 3.3 (Thm. 2 `theorem:H-induction`) | [ReducedAlgorithm.lean](Papers/arxiv_2211_12237/ReducedAlgorithm.lean) | `theorem_H_induction` |
| Subsec. 3.3 & 5.1 (Thm. 3 `theorem:upper_bound_H`, Thm. 4 `thm:optcoeff-dbd`, Cor. 1 `cor:main-result-red_dbd`, `eqn_cor`) | [ErrorConvergence.lean](Papers/arxiv_2211_12237/ErrorConvergence.lean) | `theorem_upper_bound_H`, `thm_optcoeff_dbd`, `cor_main_result_red_dbd_part1`, `cor_main_result_red_dbd_part2`, `summable_inv_cube_mul_two_pow_floor_iff` |
| Subsec. 4.1 (`eq:fast-eval-h_sw`, Alg. 2 `alg:fast-redcbcdbd`, Thm. 5 `thm:cost-redcbcdbd`) | [FastImplementation.lean](Papers/arxiv_2211_12237/FastImplementation.lean) | `fastKernelR`, `qualityFunc_eq_fastEval`, `fastRedCBCDBD`, `fastRedCBCDBD_eq_redCBCDBD`, `fastRedCBCDBDOps_le`, `thm_cost_redcbcdbd` |
| Formalization notes disproofs for `arXiv:2211.12237v1` | [ErrataCounterexamples.lean](Papers/arxiv_2211_12237/ErrataCounterexamples.lean) | `erratum_decayWeightLiteral_prop_trunc_error`, `erratum_thm_target_mem_interval_unsatisfiable`, `erratum_cor_part2_literal_F1_fails`, `erratum_alg2_rhs_index_oob`, `erratum_alg2_rhs_index_mismatch` |

Supporting reusable quasi-Monte Carlo, trigonometric, and weighted logarithmic product machinery is imported from `PaperLib.NumericalAnalysis.QuasiMonteCarlo.{WalshBasis,UnanchoredSobolev,LogSinFourier,DyadicTrigBounds}`, `TauCeti`, and `Mathlib`.
