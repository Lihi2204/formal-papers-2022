# Within-Cluster Variability Exponent for Identifying Coherent Structures in Dynamical Systems (`arXiv:2212.12647v1`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, properties, clustering algorithms, complexity bounds, and benchmark dynamical systems from Wai Ming Chau and Shingyu Leung, *Within-Cluster Variability Exponent for Identifying Coherent Structures in Dynamical Systems* (`arXiv:2212.12647v1`).

## Formalization Notes

Record of statement discrepancies identified while formalizing the compiled source of Wai Ming Chau and Shingyu Leung, *Within-Cluster Variability Exponent for Identifying Coherent Structures in Dynamical Systems* (`arXiv:2212.12647v1`, staged 2022-12-23, `chaleu22_NonFormat.tex`). Each item below cites the compiled source location, provides a counterexample satisfying the paper's standing assumptions, references the compiling Lean disproof, and states the amended theorem.

### 1. Note

#### Item 1 — Variance vs. Mean Absolute Deviation scaling (Section 3.2, line 194)

1. **Source location**: Section 3.2 ("Within-Cluster Variability Exponent (WCVE)"), fourth property bullet, `chaleu22_NonFormat.tex:194` (`arXiv:2212.12647v1`).
2. **Discrepancy and counterexample**: Line 194 writes *"Since the variance bounds the MAD from above, we expect to see a smaller WCVE in general as we reduce the WCSS."* Empirical variance has squared units whereas MAD has linear units; whenever positive dispersion is below $1$, the raw variance can be strictly smaller than the MAD. Specifically, for the two-trajectory cluster $C = \{0, 1\}$ with $\mathbf{X}_0 = (0, 0)$ and $\mathbf{X}_1 = (1/2, 0)$ in $\mathbb{R}^{1 \times 2}$, the cluster mean is $(1/4, 0)$, giving $\mathrm{MAD}(C) = 1/4$ and $\mathrm{Var}(C) = 1/16 < 1/4 = \mathrm{MAD}(C)$.
3. **Compiling Lean disproof** (`Papers/arxiv_2212_12647/ErrataCounterexamples.lean`, `Papers/arxiv_2212_12647/WCVE.lean`):
   - `Papers.arxiv_2212_12647.exists_clusterVar_lt_clusterMAD`
   - `Papers.arxiv_2212_12647.erratum_variance_not_above_mad`
4. **Amended statements**: By Cauchy–Schwarz, $\mathrm{MAD}(C)^2 \le \mathrm{Var}(C)$ and $\mathrm{MAD}(C) \le \sqrt{\mathrm{Var}(C)} \le \mathrm{SD}(C)$ unconditionally (`Papers.arxiv_2212_12647.clusterMAD_sq_le_clusterVar`, `Papers.arxiv_2212_12647.clusterMAD_le_sqrt_clusterVar`, `Papers.arxiv_2212_12647.clusterMAD_le_clusterSD`, and `Papers.arxiv_2212_12647.repaired_mad_le_sqrt_variance_and_sd`), and for non-degenerate clusters $\mathrm{WCVE}_{\mathrm{MAD}}(C) < \mathrm{WCVE}_{\mathrm{SD}}(C)$ (`Papers.arxiv_2212_12647.wcveMAD_lt_wcveSD`).

#### Item 2 — Limiting behavior of WCVE as $k$ approaches $M$ (Section 3.2, line 194)

1. **Source location**: Section 3.2, fourth property bullet, `chaleu22_NonFormat.tex:194` (`arXiv:2212.12647v1`).
2. **Discrepancy and counterexample**: Line 194 states *"In particular, as $k$ approaches the total number of trajectories (i.e. $M$), the WCSS converges to zero since the centroids of $M$ clusters will precisely equal to $\{\mathbf{X}_1,\mathbf{X}_2,\dots,\mathbf{X}_M\}$. This result implies that the WCVE converges to zero as $k$ approaches $M$."* When $k = M$ ($M \ge 1$) and clusters are singletons $C_l = \{\mathbf{X}_j\}$, each centroid equals $\mathbf{X}_j$ and $\mathrm{WCSS} = 0$, so:
   - In Eq. (5), $\mathrm{card}(C_l) - 1 = 0$, making the sample-SD denominator zero.
   - In Eq. (6), the pre-logarithmic normalized MAD is $\frac{1}{n+1} \mathrm{MAD}(C_l) = 0$ (not $1$, where $\log 1 = 0$), and along any positive dispersion sequence $\delta \to 0^+$, $\log(\delta / (n + 1)) \to -\infty$ rather than $0$. (Note that Lean/Mathlib's `Real.log 0 = 0` is a totalized default rather than a continuous limit.)
3. **Compiling Lean disproof** (`Papers/arxiv_2212_12647/ErrataCounterexamples.lean`, `Papers/arxiv_2212_12647/WCVE.lean`):
   - `Papers.arxiv_2212_12647.tendsto_log_div_atBot`
   - `Papers.arxiv_2212_12647.erratum_wcve_k_eq_M_not_zero`
4. **Amended statements**: `Papers.arxiv_2212_12647.minWCSS_eq_zero_of_le` ($\min\mathrm{WCSS} = 0$ for $k \ge M$) and `Papers.arxiv_2212_12647.repaired_exp_wcve_tendsto_zero` (the pre-logarithmic scale $\exp(\mathrm{WCVE}_{\mathrm{MAD}}) = \frac{1}{n+1} \mathrm{MAD}$ converges to $0$ as dispersion tends to $0^+$).

#### Item 3 — Subsampled trajectory matrix column count $\mathbb{R}^{d \times (n+1)/2^N}$ (Section 3.3, lines 214, 220, 226)

1. **Source location**: Section 3.3, Step 1, `chaleu22_NonFormat.tex:207–228` (`arXiv:2212.12647v1`, specifically lines 214, 220, 226, and 228).
2. **Discrepancy and counterexamples**: Step 1 displays the level-$r$ subsampled trajectory $\mathbf{X}_j^r = (\mathbf{x}_j(t_0)\ \mathbf{x}_j(t_{2^r})\ \dots\ \mathbf{x}_j(t_n)) \in \mathbb{R}^{d \times \frac{n+1}{2^r}}$ ($r = 1, \dots, N$). For $r \ge 1$, both divisibility cases fail to match the displayed endpoint $t_n$ and dimension $(n+1)/2^r$:
   - When $2^r \mid n$ (e.g., $n = 16, r = 1$) so the stride-$2^r$ grid hits $t_n$, $2^r \nmid (n + 1)$ (`(16 + 1) % 2 ≠ 0`), and the retained matrix has $n / 2^r + 1 = 9$ columns rather than $(n + 1) / 2^r$.
   - When $2^r \mid (n + 1)$ (e.g., $n = 15, r = 1$) so $(n + 1) / 2^r = 8$ is an integer, the $8$ stride-$2$ columns $(t_0, t_2, \dots, t_{14})$ end at $t_{14}$ and omit $t_{15} = t_n$.
3. **Compiling Lean disproofs** (`Papers/arxiv_2212_12647/AdaptiveRefinement.lean`, `Papers/arxiv_2212_12647/ErrataCounterexamples.lean`):
   - `Papers.arxiv_2212_12647.erratum_paper_dim_div_fails_at_sixteen`
   - `Papers.arxiv_2212_12647.erratum_subsample_col_count_false`
   - `Papers.arxiv_2212_12647.erratum_subsample_col_count_dichotomy`
4. **Amended definition and theorem**: `Papers.arxiv_2212_12647.subsampleLen n r = n / 2 ^ r + 1` and `Papers.arxiv_2212_12647.repaired_subsample_col_count` (when $2^r \mid n$, the exact column count is $n / 2^r + 1$ and the final column hits `Fin.last n`).

### 2. Formalization Notes (Non-Discrepancy Conventions)

- **Finest-level superscript in Section 3.3**: Line 236 refers to the finest $d \times (n+1)$ data as $\{\mathbf{X}_j^1\}$, whereas lines 209–214 use $\mathbf{X}_j^1$ for stride-$2$ subsampling (`AdaptiveRefinement.lean` uses stride $2^r$ with `r = 0` for the full matrix and `r = 1` for stride $2$).
- **Local Lipschitz growth in Section 4 benchmarks**: Both the double-gyre field (on $[0, 2] \times [0, 1]$) and the Duffing–van der Pol vector field (cubic nonlinearity) are locally Lipschitz on compact boxes rather than globally Lipschitz on all of $\mathbb{R}^2$. `DoubleGyre.lean` and `DuffingVanDerPol.lean` extend them outside the benchmark rectangles via a $1$-Lipschitz box projection and establish exact equivalence with the unclamped ODEs inside the benchmark boxes (unconditionally for all times on the invariant double-gyre box $[0, 2] \times [0, 1]$, and along box-confined orbit intervals for Duffing–van der Pol).
- **Heading typo**: Subsection 4.2 (`chaleu22_NonFormat.tex:554`) spells "Duffing van del Pol" for "Duffing van der Pol".

## Source & Attribution

- **Title**: Within-Cluster Variability Exponent for Identifying Coherent Structures in Dynamical Systems
- **Author(s)**: Wai Ming Chau, Shingyu Leung
- **Copyright**: Copyright © 2022 Wai Ming Chau and Shingyu Leung (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2212.12647](https://arxiv.org/abs/2212.12647) (`arXiv:2212.12647v1`, submitted 2022-12-23, `chaleu22_NonFormat.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (`https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2212_12647.lean`, `Papers/arxiv_2212_12647/*.lean`), along with `README.md`, is an AI-generated adaptation translating and formalizing the mathematical definitions, claims, algorithms, complexity estimates, and benchmark dynamical systems of `arXiv:2212.12647v1` into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled-source coverage**: Formalizes every mathematical definition, property, algorithm, complexity bound, and dynamical-system benchmark in the active compiled LaTeX source (`chaleu22_NonFormat.tex` lines 76–292 and 337–654).
- **Boundaries of formalization**: Section 4's empirical simulation plots and measured CPU-time / WCSS tables (Figures 2–23, Tables 1–2) are numerical experiment outputs outside formal theorem scope (while the underlying ODE systems, parameter choices, spatial mesh counts, WCSS monotonicity, complexity formulas, and concrete non-degenerate trajectories are proved). The `%`-commented subsection  (lines 295–334) is uncompiled draft material and is excluded.
- **Source notes**: Three statement discrepancies in `arXiv:2212.12647v1` are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Structure

Umbrella module: [`Papers/arxiv_2212_12647.lean`](Papers/arxiv_2212_12647/) (`'Papers.arxiv_2212_12647'`, declarations in `namespace Papers.arxiv_2212_12647`).

| Module | Source section (`chaleu22_NonFormat.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`FlowAndFTLE.lean`](Papers/arxiv_2212_12647/FlowAndFTLE.lean) | Sections 1–2 (, , Eqs. (1)–(2), Fig. 1) | `flowMap`, `flowMapGlobal`, `flowDeformationMatrix`, `cauchyGreenTensor`, `isUnit_flowDeformationMatrix`, `posDef_cauchyGreenTensor`, `flowDeformationMatrix_isBigO_sq`, `exists_unit_eigenvector_cauchyGreenTensor`, `ftleFlow`, `exists_unit_eigenvector_exp_ftleFlow`, `ftleFlow_le_of_lipschitz`, `ftleFlow_eq_of_terminal_eqOn`, `ftle_intermediate_blindness_witness` |
| [`TrajectoryClustering.lean`](Papers/arxiv_2212_12647/TrajectoryClustering.lean) | Section 3.1 (, Eqs. (3)–(4)) | `timeStep`, `timeGrid`, `trajectoryMatrix`, `trajectoryMatrixGlobal`, `trajectoryMatrix_step_eq`, `clusterSet`, `clusterMean`, `trajClusterWCSS`, `trajPartitionWCSS`, `lloydAssignConservative`, `lloydStep`, `lloydEnergy`, `lloydEnergy_step_le`, `lloydEnergy_step_lt_of_ne`, `exists_lloydStep_fixed`, `exists_nontrivial_lloydStep_strict_descent` |
| [`WCVE.lean`](Papers/arxiv_2212_12647/WCVE.lean) | Section 3.2 (, , Properties 1–5) | `clusterVar`, `clusterSD`, `clusterMAD`, `wcveSD`, `wcveMAD`, `pointWCVESD`, `pointWCVEMAD`, `wcveL1MAD`, `wcveMAD_le_wcveL1MAD`, `wcveL1MAD_le_wcveMAD_add`, `pointWCVESD_eq_of_assign_eq`, `wcve_discontinuous_in_horizon`, `minWCSS_antitone`, `minWCSS_eq_zero_of_le`, `clusterMAD_sq_le_clusterVar`, `wcveMAD_lt_wcveSD`, `tendsto_log_div_atBot`, `wcveEvalOps_le` |
| [`AdaptiveRefinement.lean`](Papers/arxiv_2212_12647/AdaptiveRefinement.lean) | Section 3.3 & Section 4.1 | `subsampleLen`, `subsampleColIdx`, `subsampleMatrix`, `liftEvenIdx`, `subsampleMatrix_step_eq`, `upsampleInitMeans`, `upsampleInitMeans_even_eq`, `upsampleInitMeansFast_eq`, `adaptiveWCSS_pred_sub_eq`, `adaptiveWCSS_le_pred`, `adaptiveRefineStep`, `adaptiveWCSS_refineStep_le`, `adaptive_differs_from_full_witness` |
| [`OnTheFly.lean`](Papers/arxiv_2212_12647/OnTheFly.lean) | Section 3.4 | `prefixColIdx`, `prefixMatrix`, `prefixInitMeans`, `prefixInitMeans_restrict_eq`, `prefixInitMeansIncremental_eq`, `prefixWCSS_extend_sub_eq`, `prefixWCSS_le_extend`, `onTheFlyStageStep`, `onTheFlySchedule`, `onTheFlySchedule_stage_energy_le`, `onTheFlyOps_eq`, `onTheFlyOps_real_le`, `onTheFlyOne_ops_le`, `onTheFlyLinear_ops_le`, `exists_prefix_optimal_assign_change` |
| [`DoubleGyre.lean`](Papers/arxiv_2212_12647/DoubleGyre.lean) | Section 4.1 | `DoubleGyreParams`, `doubleGyreStdParams`, `doubleGyreStream`, `doubleGyreField`, `contDiff_doubleGyreField`, `divergence_doubleGyreField_eq_zero`, `doubleGyreBox`, `doubleGyreFlow`, `doubleGyreFlow_mem_box`, `hasDerivAt_doubleGyreFlow`, `doubleGyreFlow_corner_eq`, `doubleGyreGrid_card`, `doubleGyreTraj`, `doubleGyre_ftle_le`, `doubleGyreStd_wcve_nondegenerate_and_bounds`, `doubleGyre_benchmark_complexity` |
| [`DuffingVanDerPol.lean`](Papers/arxiv_2212_12647/DuffingVanDerPol.lean) | Section 4.2 | `DuffingVdPParams`, `duffingVdPStdParams`, `duffingVdPField`, `contDiff_duffingVdPField`, `divergence_duffingVdPField_eq`, `duffingVdPBox`, `lipschitzOnWith_duffingVdPField_box`, `duffingVdPFlow`, `hasDerivAt_duffingVdPFlow_of_mem_box`, `duffingVdPField_eq_zero_iff_unforced`, `not_exists_equilibrium_forced`, `duffingVdP_benchmark_specs`, `duffingVdP_unforced_wcve_nondegenerate_and_bounds`, `duffingVdPStd_nondegeneracy` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2212_12647/ErrataCounterexamples.lean) | Sections 3.2–3.3 statement discrepancies | `erratum_variance_not_above_mad`, `repaired_mad_le_sqrt_variance_and_sd`, `erratum_wcve_k_eq_M_not_zero`, `repaired_exp_wcve_tendsto_zero`, `erratum_subsample_col_count_false`, `erratum_subsample_col_count_dichotomy`, `repaired_subsample_col_count` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2212_12647'
lake exe axioms --module 'Papers.arxiv_2212_12647'
```
