# A Two-stage Network Data Envelopment Analysis: An Education Sector Application

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Awadh Pratap Singh and Shiv Prasad Yadav, *"A Two-stage Network Data Envelopment Analysis: An Education Sector Application"* (`arXiv:2206.01561v1`, 2022-06-03). All theorems are proved in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

## Formalization Notes

All line numbers below refer to the compiled LaTeX source `Network_DEA_Crisp.tex` in `arXiv:2206.01561v1` (2022-06-03).

1. **Printed Stage 2 efficiency of $D_5$ (IIM Indore) in Table 2 (`Network_DEA_Crisp.tex:408`)**:
   - *Discrepancy*: Table 2 reports $E_5 = 0.0568$, $E_5^1 = 0.6857$, and $E_5^2 = 0.0823$. From the exact LP solution on Table 1 data, $E_5^1 = 7355184093 / 10726619015 \approx 0.685695$, $E_5^2 = 6687571977 / 80737545016 \approx 0.082831$, and $E_5 = E_5^1 \cdot E_5^2 \approx 0.056797$ (consistent with $0.0568 / 0.6857 \approx 0.082835$). Thus `0.0823` is a transcription typo for `0.0828` (off by $> 0.0005$). (Minor 1-ulp 4th-decimal truncations also appear in Table 2 for $D_4$ $E_4^1 = 1869/3380 \approx 0.552959$ printed as `0.5529`, $D_{10}$ $E_{10}^2 \approx 0.034856$ printed as `0.0348`, and $D_{12}$ $E_{12} \approx 0.008252$ printed as `0.0082`.)
   - *Lean witness and verified value*: `Papers.arxiv_2206_01561.iim_d5_stage2_ne_table2` and `Papers.arxiv_2206_01561.iim_d5_stage2_rounding_erratum` (`Papers/arxiv-2206.01561/IIMEducationStudy.lean`) prove both $5/10000 < |E_5^2 - 823/10000|$ and $|E_5^2 - 828/10000| < 5/100000$, and `Papers.arxiv_2206_01561.iim_model8_eq 4` (`Papers/arxiv-2206.01561/IIMDataset.lean`) certifies the exact value `iimStage2Value 4`. Descending Stage 2 ranks are unaffected ($0.082831$ remains rank 4).

2. **Printed conventional CCR score of $D_{13}$ (IIM Ranchi) in Table 3 (`Network_DEA_Crisp.tex:492`)**:
   - *Discrepancy*: Table 3 prints `0052` (omitting the leading `0.`) for $E_{13}^{\mathrm{CCR}}$ (whereas `BarGraph.m:2` uses `0.0052`). The exact `Model 1` CCR efficiency on Table 1 data is $80731941072225 / 15575233796370401 \approx 0.00518335$ (rounding to `0.0052`).
   - *Lean witness and verified value*: `Papers.arxiv_2206_01561.iim_d13_ccr_ne_table3` and `Papers.arxiv_2206_01561.iim_d13_ccr_rounding_erratum` (`Papers/arxiv-2206.01561/IIMEducationStudy.lean`) prove `iimNetwork.overallCcrLinearEfficiency 12 0 ≠ (52 : ℝ)` and $|E_{13}^{\mathrm{CCR}} - 52/10000| < 5/100000$, and `Papers.arxiv_2206_01561.iim_overallCcr_eq 12` (`Papers/arxiv-2206.01561/IIMDataset.lean`) certifies the exact value `iimOverallCcrValue 12` (note also the Table 3 entry `0.01349` for $D_2$ reflects 5-decimal rounding of $0.0134907...$, printed as `0.0135` in Table 2).

3. **Count of IIMs with $E_k$ rank between $E_k^1$ and $E_k^2$ ranks (`Network_DEA_Crisp.tex:446`)**:
   - *Discrepancy*: Section 3.2 writes that out of 13 IIMs, the ranks of 10 IIMs lie between their $E_k^1$ and $E_k^2$ ranks and 3 lie in the neighborhood. Under the closed interval $\min(r_k^1, r_k^2) \le r_k \le \max(r_k^1, r_k^2)$ using Table 2's printed dense ranks for $E_k^1$, 11 of the 13 IIMs satisfy the bound ($D_5$ has $3 \notin [4, 5]$ and $D_{12}$ has $10 \notin [7, 8]$, both adjacent by 1, while 6 boundary IIMs—$D_1, D_3, D_4, D_7, D_8, D_{13}$—attain equality $r_k = r_k^2$ and 5 IIMs satisfy strict interior inequalities); under standard competition ranking (`rankDesc`, assigning rank 4 to $D_9$ behind the 3 tied unit scores $D_7, D_{11}, D_{13}$ at rank 1 and shifting subsequent Stage 1 ranks by $+2$), 12 of the 13 IIMs satisfy the closed interval bound ($D_5$ alone falls outside $[4, 7]$).
   - *Lean witness*: `Papers.arxiv_2206_01561.iim_between_count_eq_eleven_ne_ten` (`Papers/arxiv-2206.01561/IIMEducationStudy.lean`) formally verifies both exact counts (`11` for Table 2's dense ranking and `12` for competition ranking).

4. **Notation typos in compiled LaTeX**:
   - *Quantifier index in `Models 2–8` and `Theorem 1` (`Network_DEA_Crisp.tex:147, 157, 170, 201, 219, 237, 255, 296`)*: Each display writes `$w_{dk} \ge \varepsilon \;\forall p$` (or `$w'_{dk} \ge \varepsilon \;\forall p$`) instead of `$\forall d$` ($d \in \{1, \dots, p\}$). The formalization quantifies over `d : Fin p`.
   - *Input subscript in Section 3.1 (`Network_DEA_Crisp.tex:323`)*: Prints `$x_1$: number of faculty members` instead of `$x_3$`; Fig. 2 and Table 1 identify $x_1$ as financial resources and $x_3$ as number of faculty members.

## Source & Attribution

- **Title**: A Two-stage Network Data Envelopment Analysis: An Education Sector Application
- **Authors**: Awadh Pratap Singh, Shiv Prasad Yadav
- **Source**: [`arXiv:2206.01561v1`](https://arxiv.org/abs/2206.01561) (`2022-06-03`, `Network_DEA_Crisp.tex`)
- **Copyright**: Copyright © 2022 Awadh Pratap Singh and Shiv Prasad Yadav
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)); see Section 5 of the license for the disclaimer of warranties.
- **Adaptation Notice**: The Lean 4 formalization under `Papers/arxiv-2206.01561/` (including `Papers/arxiv-2206.01561.lean`, and `README.md`) is an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: Neither the original authors nor the licensor endorse this formalization or the adaptations made herein.

## Scope

- **Theory (`Models 1–8`, `Definition 1`, `Eqs. (9)–(12)`, `Theorem 1`)**: Formalized over general finite dimensions (`n` DMUs, `m` inputs, `p` intermediate products, `s` outputs) and arbitrary non-Archimedean threshold `ε`, including Charnes–Cooper rescaling, fractional/linear equivalence at `ε = 0` under strictly positive inputs/intermediates, right-hand infinitesimal limits as `ε → 0⁺` (`tendsto_ccrLinearEfficiency_nhdsGT_zero`, `tendsto_ccrEfficiency_nhdsGT_zero`, `tendsto_relationalLinearEfficiency_nhdsGT_zero`, `tendsto_relationalEfficiency_nhdsGT_zero`), compactness attainment on bounded multiplier boxes for `Model 1`, `Model 6`, `Model 7`, and `Model 8`, weak-duality upper bounds, residual stage decompositions (`E_k^2 = E_k / E_k^1`, `E_k^1 = E_k / E_k^2`), and the $E_k = 1 \implies E_k^1 = E_k^2 = 1$ implication (`Theorem 1`).
- **Empirical Evaluation (`Tables 1–3`, 13 Indian Institutes of Management)**: Exact rational LP evaluations for `Models 1, 2, 6, 7, 8`, Table 2 dense Stage 1 and descending Stage 2 ranks, Table 3 descending ranks, extremum and stage dominance properties, and Spearman's rank correlation (`ρ = 167/182 ≈ 0.91758`, bridged to `ProbabilityTheory.pearsonCorr` under `Measure.uniformOfFinset`) are certified at `ε = 0` (the classical infinitesimal limit where linearized and fractional optima coincide), supplemented by explicit strictly positive `ε` feasibility witnesses (`ε = 10⁻¹²` across all 13 IIMs and `ε = 1/100` on both scalar and multi-dimensional `TwoStageNetwork 2 2 2 2` instances for `Theorem 1`).

## Section-to-Module Mapping

| Paper Section | Modules & Main Declarations |
|:--- |:--- |
| Section 2: `Model 1`, `Definition 1` | `Papers/arxiv-2206.01561/CCRModel.lean` (`IsCcrFractionalFeasible`, `ccrEfficiency`, `IsCcrEfficient`, `IsCcrInefficient`, `ccrEfficiency_mem_Ioc`, `IsCcrLinearFeasible`, `ccrLinearEfficiency`, `ccrLinearEfficiency_eq_ccrEfficiency_of_zero`, `tendsto_ccrLinearEfficiency_nhdsGT_zero`, `tendsto_ccrEfficiency_nhdsGT_zero`, `exists_isOptimal_ccrLinear`, `ccrLinearEfficiency_le_of_dualCertificate`) |
| Section 2: `Fig. 1`, `Models 2–4`, `Eqs. (9)–(12)` | `Papers/arxiv-2206.01561/TwoStageProcess.lean` (`TwoStageNetwork`, `stage1Efficiency`, `stage2Efficiency`, `overallCcrEfficiency`, `overallRatio_eq_stage1Ratio_mul_stage2Ratio`, `overallRatio_le_stage1Ratio`, `overallRatio_le_stage2Ratio`) |
| Section 2: `Models 5–6` | `Papers/arxiv-2206.01561/RelationalNetwork.lean` (`IsRelationalFractionalFeasible`, `relationalEfficiency`, `relationalEfficiency_le_overallCcrEfficiency`, `IsRelationalLinearFeasible`, `relationalLinearEfficiency`, `relationalLinearEfficiency_eq_relationalEfficiency_of_zero`, `tendsto_relationalLinearEfficiency_nhdsGT_zero`, `tendsto_relationalEfficiency_nhdsGT_zero`, `exists_isOptimal_relationalLinear`) |
| Section 2: `Models 7–8`, `Theorem 1` | `Papers/arxiv-2206.01561/StagePriorityModels.lean` (`IsModel7Feasible`, `model7Stage1Efficiency`, `IsModel8Feasible`, `model8Stage2Efficiency`, `exists_isOptimal_model7`, `exists_isOptimal_model8`, `model7Stage1Efficiency_mem_Icc`, `model8Stage2Efficiency_mem_Icc`, `model7_residual_mul_eq`, `model8_residual_mul_eq`, `relationalLinearEfficiency_le_stage1_and_stage2`, `model7_eq_one_and_model8_eq_one_of_relationalLinearEfficiency_eq_one`, `relationalLinearEfficiency_singleIO_eq`) |
| Section 3.2 & Section 4: Rank order & Spearman's $\rho$ | `Papers/arxiv-2206.01561/RankCorrelation.lean` (`rankDesc`, `midrankDesc`, `spearmanRhoFromRanks`, `spearmanRankCorr`, `pearsonCorrVec`, `pearsonCorrVec_eq_pearsonCorr_uniformOfFinset`, `spearmanRankCorr_eq_pearsonCorr_uniformOfFinset_of_injective`, `abs_spearmanRankCorr_le_one_of_injective`, `spearmanRhoFromRanks_eq_one_iff`) |
| Section 3 (`Fig. 2`, `Table 1`, exact LP scores) | `Papers/arxiv-2206.01561/IIMDataset.lean` (`iimNetwork`, `iim_stage1_eq`, `iim_relational_model7_model8_eq`, `iim_relational_eq`, `iim_model7_eq`, `iim_model8_eq`, `iim_overallCcr_eq`) |
| Section 3.2 & Section 4 (`Tables 2–3` analysis & witnesses) | `Papers/arxiv-2206.01561/IIMEducationStudy.lean` (`iim_stage1_efficient_iff`, `iim_stage2_efficient_iff`, `iim_no_both_stages_efficient`, `iim_stage2_lt_stage1_of_ne_zero`, `iim_stage1_lt_stage2_iff`, `iim_d1_max_overallRel`, `iim_d13_min_overallRel`, `iim_overallRel_le_stages`, `iim_relational_lt_overallCcr`, `iim_stage1_dense_ranks_eq_table2`, `iim_stage2_ranks_eq_table2`, `iim_relational_ranks_eq_table3`, `iim_ccr_ranks_eq_table3`, `iim_spearmanRankCorr`, `iim_spearmanRankCorr_approx`, `iim_relationalLinear_positive_eps_feasible`, `twoStageTheorem1_positive_eps_witness`, `twoStageTheorem1_multidim_witness`, `iim_d5_stage2_rounding_erratum`, `iim_d13_ccr_rounding_erratum`, `iim_between_count_eq_eleven_ne_ten`) |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2206_01561'
```
