# Formalization of arXiv:2206.11464v1 — *Use statistical analysis to approximate integrated order batching problem*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (with standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of:

> Sen Xue and Chuanhou Gao, *Use statistical analysis to approximate integrated order batching problem*, [arXiv:2206.11464v1](https://arxiv.org/abs/2206.11464) (`2022-06-22` LaTeX preprint), including machine-checked counterexamples and mathematical repairs for printed formula discrepancies documented in `## Formalization Notes`.

## Source & Attribution

- **Title**: *Use statistical analysis to approximate integrated order batching problem*
- **Authors**: Sen Xue, Chuanhou Gao
- **Source**: https://arxiv.org/abs/2206.11464 (`arXiv:2206.11464v1`, `2022-06-22` LaTeX preprint; `main.tex`)
- **Copyright**: Copyright © 2022 Sen Xue and Chuanhou Gao (retained under the source license).
- **Source Paper License**: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this formalization are provided "as is" without warranties (Section 5 of CC BY 4.0).
- **Modifications & Non-Endorsement**: This Lean 4 formalization and accompanying documentation (`README.md`) are an AI-generated adaptation derived from the source preprint; no endorsement by the original authors is implied.

## Scope & Verification

Every formalizable mathematical definition, MIP formulation, combinatorial/polyhedral theorem, statistical proposition (with machine-checked counterexamples and repairs documented in `## Formalization Notes` below), local-search algorithm invariant, and non-vacuity witness in `main.tex` (`arXiv:2206.11464v1`, `2022-06-22` LaTeX preprint) is proved in Lean 4 with zero `sorry`s and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized scope vs. empirical benchmarks**: The Monte Carlo Kolmogorov–Smirnov normality tests (Section 3.1), empirical correlation scatter plots (Sections 4.1–4.2), and Python/Gurobi computational runtime experiments (Section 6) are empirical studies outside formal theorem proving.
- **Continuous Gaussian idealization**: Propositions 2 and 3 are proved over general probability spaces with jointly bivariate normal distributions (`Papers.arxiv_2206_11464.condExp_bivarGaussian`, `Papers.arxiv_2206_11464.condDistrib_bivarGaussian_real_Iio_quantile`), while `Papers.arxiv_2206_11464.not_hasLaw_gaussianReal_of_finite` and `Papers.arxiv_2206_11464.exists_sampleWarehouse_rvReturn_not_gaussianReal` prove that nondegenerate Gaussian laws cannot literally occur on the finite discrete sample space of Section 3.1.

To build and verify the formalization:

```bash
lake build
```

## Module Breakdown

| Module (`Papers/arxiv_2206_11464/`) | Role |
| :--- | :--- |
| `Warehouse.lean` | Parallel-aisle `Warehouse` model, incidence sets $I_k, I_b$, furthest position $r_{ib}$, big-$M$ sufficiency, partition polytope $M_{IJ}$, and `sampleWarehouse` |
| `Formulations.lean` | Return MIP ($P^R_{IJKB}$), S-shape MIP ($P^S_{IJKB}$), `Proj_y` equalities, fixed-$y$ attainment, single-item OBP degeneration, upward-closure analysis of the S-shape ordinal constraint (Eq. (14)), and repaired cumulative S-shape MIP |
| `Sampling.lean` | Sample space $\Omega$ (`PartitionedPerm`), Observation 1 bijection with $M_{IJ}$, multinomial/factorial counts via `OrderedTuplePartition`, uniform law & Step 1 permutation pushforward, `X^R`/`X^S`, and finite-space non-Gaussianity |
| `Correlation.lean` | MCRP primitives (`polytopeDim` via `affineSpan`/`convexHull`, `pearsonCorr` via `ProbabilityTheory.pearsonCorr`, `mcrpObj`, `IsMCRPFeasible`), canonical `stdNormalCDF`/`stdNormalQuantile` definitions via `gaussianReal 0 1`, `Statistics.empiricalCdf` bridge, bivariate Gaussian conditional expectation (Prop. 2), repaired conditional quantile bound (Prop. 3), and empirical conditional CDF strong consistency (Prop. 4) |
| `Approximation.lean` | Pattern-aggregated MIP ($P^A_{IJB}$), AP1/AP2 objectives, aggregation surjection & lifting, multinomial fiber cardinalities, objective infimum equivalence, and ambient/polytope dimension reduction bounds |
| `Heuristic.lean` | Per-order aisle sets, $k$-different pairs, Algorithm 1 (`vpgList`) specification & length bound, order-swap feasibility & $k$-bounded aisle perturbation, and VPG local-search convergence via `Optimization.vndLoop` |
| `Errata.lean` | Machine-checked counterexamples and separation theorems for Proposition 3, Proposition 4, S-shape ordinal constraint (Eq. (14)) and objective mismatch, and finite-space/aggregation witnesses |
| `Witnesses.lean` | Joint intended-domain non-vacuity witnesses on `sampleWarehouse`, a nondegenerate bivariate Gaussian, and an i.i.d. process |
| `../arxiv_2206_11464.lean` | Umbrella module re-exporting all submodules |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Module | Key Declarations (`namespace Papers.arxiv_2206_11464`) |
| :--- | :--- | :--- |
| Sec. 2.1–2.2: warehouse parameters & $M_{IJ}$ (Eq. (21)) | `Warehouse` | `Warehouse`, `ordersWithItem`, `ordersInAisle`, `furthestPos`, `IsBatchAssign`, `partitionSet`, `exists_isBatchAssign_of_card_eq` |
| Sec. 2.1–2.2: Return MIP (Eqs. (1)–(8), (22)), `Proj_y(P^R) = M_{IJ}`, single-item OBP reduction | `Formulations` | `returnObj`, `returnFeasible`, `returnFixMinVal`, `projY_returnFeasible`, `isMinOn_returnObj_fixedY`, `exists_isMinOn_returnObj`, `returnFixMinVal_unique_item` |
| Sec. 2.2: S-shape MIP (Eqs. (9)–(20), (23)), `Proj_y(P^S) = M_{IJ}`, repaired formulation | `Formulations` | `sshapeObj`, `sshapeFixObj`, `sshapeFeasible`, `projY_sshapeFeasible`, `sshape_delta_upward_closed`, `sshapeRepairedFeasible`, `existsUnique_qou_of_delta_sshapeRepaired` |
| Sec. 3.1: Observation 1, uniform sampling, Step 1, $X^R, X^S$ | `Sampling` | `PartitionedPerm`, `partitionedPermEquivPartitionSet`, `card_partitionedPerm_eq_multinomial`, `uniformBatchMeasure`, `map_uniformPerm_permToPartitionedPerm`, `rvReturn`, `rvSshape`, `not_hasLaw_gaussianReal_of_finite` |
| Sec. 3.2: MCRP (Eqs. (24)–(26)) | `Correlation` | `polytopeDim`, `pearsonCorr`, `abs_pearsonCorr_le_one`, `mcrpObj`, `IsMCRPFeasible` |
| Sec. 3.2: Proposition 2 (Eq. (27)) | `Correlation` | `bivarGaussianCov`, `condDistrib_bivarGaussian`, `integral_condDistrib_bivarGaussian`, `condExp_bivarGaussian` |
| Sec. 3.2: Proposition 3 (repaired) | `Correlation`, `Errata` | `stdNormalCDF_eq_integral`, `bivarCondStd`, `condDistrib_bivarGaussian_real_Iio_quantile`, `condDistrib_bivarGaussian_real_Iio_quantile_iff`, `exists_counterexample_prop2_condStd_eq`, `not_integrableOn_exp_neg_half_Iic` |
| Sec. 3.2: Proposition 4 (repaired) | `Correlation`, `Errata` | `empJointCDF`, `empMarginalCDF`, `empMarginalCDF_eq_empiricalCDF`, `empJointCDF_div_empMarginalCDF_eq`, `cond_real_le_eq_div`, `tendsto_empJointCDF_div_empMarginalCDF_ae`, `exists_counterexample_prop3_empRatio_ne_condProb` |
| Sec. 4.1–4.2: $P^A_{IJB}$ (Eqs. (28)–(33)), AP1/AP2, dimension reduction | `Approximation` | `aislePattern`, `realizedPatterns`, `patternOrders`, `approxFeasible`, `approxObjOne`, `approxObjTwo`, `aggAssign`, `projX_approxFeasible`, `exists_lift_of_mem_approxFeasible`, `card_aggFiber_eq`, `sInf_approxObjWeighted_eq`, `finrank_approxPoint_lt_returnPoint`, `polytopeDim_approxFeasible_lt_returnFeasible_of_card_patterns_eq_one` |
| Sec. 5: $k$-different pairs, Algorithm 1 (Valuable Pairs Generation), VPG swap search | `Heuristic` | `orderAisles`, `IsKDifferentPair`, `vpgList`, `mem_vpgList_iff`, `length_vpgList_le`, `swapOrderAssign`, `totalVisitedAisles_swap_le`, `vpgSearch`, `exists_vpgSearch_converged` |
| Joint non-vacuity checks | `Witnesses` | `witness_sampleWarehouse_pipeline`, `witness_bivarGaussian_props12`, `witness_empCondCDF_prop3`, `witness_isMCRPFeasible` |

## Formalization Notes

Several compiled formulas and inequalities in `main.tex` (`arXiv:2206.11464v1`, `2022-06-22` LaTeX preprint) do not hold literally under all standing hypotheses; each is accompanied by a machine-checked counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and a proved mathematical repair (with no downstream theorems depending on the un-repaired expressions):

1. **Conditional standard deviation and normal CDF integrand in Proposition 3 (`main.tex:381-427`, `arXiv:2206.11464v1`)**:
   - Line 390 writes $\sigma_{X|Y} = (1 - \rho^2)\sigma_X^2$ (the conditional variance) in place of the conditional standard deviation $\sqrt{1 - \rho^2}\,\sigma_X$. Under standard nondegeneracy and level hypotheses ($\sigma_X > 0$, $\sigma_Y > 0$, $|\rho| < 1$, $\alpha \in (0, 1)$), substituting $(1 - \rho^2)\sigma_X^2$ into $z = \sigma_{X|Y}\Phi^{-1}(1 - \alpha) + \mu_{X|Y}$ (line 384) produces a threshold whose conditional probability differs from $1 - \alpha$ whenever $(1 - \rho^2)\sigma_X^2 \ne \sqrt{1 - \rho^2}\,\sigma_X$ and $\alpha \in (0, 1) \setminus \{1/2\}$ (e.g., $\mu_X = \mu_Y = 0, \sigma_X = 2, \sigma_Y = 1, \rho = 0, \alpha = 1/4$), proved in `Papers.arxiv_2206_11464.exists_counterexample_prop2_condStd_eq` (with `Papers.arxiv_2206_11464.prop2PaperUpperBound`).
   - Line 386 writes $\Phi(z) = \frac{1}{\sqrt{2\pi}} \int_{-\infty}^z e^{-t/2}\,dt$ with $e^{-t/2}$ in place of $e^{-t^2/2}$; since $e^{-t/2} \ge 1$ for $t \le 0$, this integrand is not integrable on $(-\infty, z]$ for any $z \in \mathbb{R}$ (`Papers.arxiv_2206_11464.not_integrableOn_exp_neg_half_Iic`). In the proof, line 403 also prints $\sqrt{1 - \rho}$ for $\sqrt{1 - \rho^2}$ and line 412 prints $\rho \frac{\sigma_Y}{\sigma_X}$ for $\rho \frac{\sigma_X}{\sigma_Y}$.
   - **Repaired formalization**: `Papers.arxiv_2206_11464.stdNormalCDF_eq_integral`, `Papers.arxiv_2206_11464.bivarCondStd`, `Papers.arxiv_2206_11464.bivarCondMean`, `Papers.arxiv_2206_11464.condGaussian_real_Iio_bivarUpperBound`, `Papers.arxiv_2206_11464.condDistrib_bivarGaussian_real_Iio_quantile`, and `Papers.arxiv_2206_11464.condDistrib_bivarGaussian_real_Iio_quantile_iff` (inhabited in `Papers.arxiv_2206_11464.witness_bivarGaussian_props12`).

2. **Population conditional probability vs. finite-sample empirical ratio in Proposition 4 (`main.tex:431-439`, `arXiv:2206.11464v1`)**:
   - Line 438 asserts the exact equality $P(X^{\pi_0} \le z \mid Y^\pi \le Y_0) = \frac{\widehat{F}_n(z, Y_0)}{\widehat{F}_n(Y_0)} = \frac{\sum_{i=1}^n \mathbf{1}_{(X_i \le z,\, Y_i \le Y_0)}}{\sum_{i=1}^n \mathbf{1}_{Y_i \le Y_0}}$. While the second equality ($1/n$ cancellation) holds algebraically, equating the deterministic population conditional probability with the random finite-$n$ empirical ratio fails for fixed finite $n$ (e.g., $n = 1$ with $X_i \sim \mathrm{Bernoulli}(1/2)$ and $Y_i = 0$), proved in `Papers.arxiv_2206_11464.exists_counterexample_prop3_empRatio_ne_condProb`.
   - **Repaired formalization**: `Papers.arxiv_2206_11464.empJointCDF_div_empMarginalCDF_eq` ($1/n$ cancellation), `Papers.arxiv_2206_11464.cond_real_le_eq_div` (exact population conditional ratio), and `Papers.arxiv_2206_11464.tendsto_empJointCDF_div_empMarginalCDF_ae` (almost-sure convergence as $n \to \infty$ by Etemadi's strong law of large numbers, inhabited in `Papers.arxiv_2206_11464.witness_empCondCDF_prop3`).

3. **S-shape ordinal constraint (Eq. (14)) and objective expressions (`main.tex:247`, `main.tex:254-256`, `main.tex:298`, `arXiv:2206.11464v1`)**:
   - Together with Eqs. (12) and (13), constraint (14) ($q_{j(b+1)} - q_{jb} = q_{j(b+1)}(1 - \delta_{jb}) + \delta_{jb}$) forces $\delta_{jb}$ to be upward-closed in $b$ (`Papers.arxiv_2206_11464.sshape_delta_upward_closed`), excluding batches that visit an earlier aisle while skipping a later one (even though `Proj_y(P^S_{IJKB}) = M_{IJ}` still holds via $\delta_{jb} \equiv 1$, `Papers.arxiv_2206_11464.projY_sshapeFeasible`). On the 3-aisle warehouse `Papers.arxiv_2206_11464.errataSshapeWarehouse`, $\delta = ![1, 0, 1]$ is excluded from `sshapeFeasible` (`Papers.arxiv_2206_11464.exists_counterexample_sshape_middleboundw`, `Papers.arxiv_2206_11464.exists_sshapeRepaired_not_sshapeFeasible`) yet admits a unique completion in `Papers.arxiv_2206_11464.sshapeRepairedFeasible`, which replaces Eq. (14) with $q_{jb} = \delta_{jb} \sum_{b' \le b} \delta_{jb'}$ (`Papers.arxiv_2206_11464.sshapeRepaired_eq_cumulative_iff_linearBigM`, `Papers.arxiv_2206_11464.projY_sshapeRepairedFeasible`, `Papers.arxiv_2206_11464.existsUnique_qou_of_delta_sshapeRepaired`).
   - Equation (9) (line 247) writes the S-shape travel term as $\sum_{j, b} 2 l_b o_{jb}$ whereas Eq. (23) (line 298) writes $\sum_{j, b} l_b \delta_{jb}$; both expressions are formalized (`Papers.arxiv_2206_11464.sshapeObj`, `Papers.arxiv_2206_11464.sshapeFixObj`) and shown to differ both pointwise (`17` vs. `13`) and in infimum over `sshapeFeasible errataSshapeWarehouse` (`Papers.arxiv_2206_11464.exists_counterexample_sshapeObj_ne_sshapeFixObj`).

4. **Pattern count inequality and aggregation projection (`main.tex:354`, `main.tex:451-453`, `arXiv:2206.11464v1`)**:
   - Line 451 states $|T| < |I|$ ("The total number of patterns must be less than the total number of orders"), whereas equality $|T| = |I|$ holds whenever all orders have distinct aisle patterns. A concrete 4-order, 3-aisle, 2-batch counterexample satisfying all standing warehouse hypotheses with $|T| = |I| = 4$ is proved in `Papers.arxiv_2206_11464.exists_counterexample_card_realizedPatterns_eq_card_orders`, and the sharp bound $|T| \le |I|$ and strictness equivalence ($|T| < |I|$ iff two distinct orders share an aisle pattern) are proved in `Papers.arxiv_2206_11464.card_realizedPatterns_le_card_orders` and `Papers.arxiv_2206_11464.card_realizedPatterns_lt_iff`.
   - Section 4.1 defines $x_{tj} = \sum_{i \in Q_t} y_{ij}$ (`Papers.arxiv_2206_11464.aggAssign`), which surjects $M_{IJ}$ onto the $x$-projection of $P^A_{IJB}$ (`Papers.arxiv_2206_11464.aggAssign_mem_projX`, `Papers.arxiv_2206_11464.projX_approxFeasible`, `Papers.arxiv_2206_11464.exists_lift_of_mem_approxFeasible`) with exact multinomial fiber cardinalities $\prod_t \binom{|Q_t|}{x_{t1}, \dots, x_{t|J|}}$ (`Papers.arxiv_2206_11464.card_aggFiber_eq`), and is injective iff $|Q_t| \le 1$ for every realized pattern (`Papers.arxiv_2206_11464.injective_aggAssign_of_card_le_one`, `Papers.arxiv_2206_11464.not_injective_aggAssign_of_two_same_pattern`, `Papers.arxiv_2206_11464.exists_sampleWarehouse_aggAssign_distinct_same_image`).
