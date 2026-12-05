# Formalization of `arXiv:2202.10904v1` — Near Exact Bin Covering

Formalization in Lean 4 (`v4.36.0`, module system) of Asaf Levin, *"The near exact bin covering problem"* (`arXiv:2202.10904v1`). Every compiled definition, hardness reduction, structural decomposition, linear-grouping analysis, configuration LP duality/rounding argument, separation oracle, and end-to-end AFPTAS bound in `GRBC_arxiv.tex` is formalized in `namespace Papers.arxiv_2202_10904`.

## Source & Attribution

- **Title**: *The near exact bin covering problem*
- **Author(s)**: Asaf Levin
- **Copyright**: Copyright © 2024 Asaf Levin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.10904 (`arXiv:2202.10904v1`); DOI: https://doi.org/10.1007/s00453-024-01224-5; Algorithmica (2024-03-19)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. Modifications include translating statements and proofs into Lean 4, isolating four repairable (Case 1) source discrepancies with formal counterexamples and sharp repairs, and formulating the reductions, partitions, and configuration LPs on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers. No endorsement by or affiliation with the original author or copyright holders is implied.

## Scope

- **Complexity and LP assumptions**:
  - Theorems 1 and 2 (`not_exists_polyTime_asymptotic_approx_mep`, `not_exists_polyTime_asymptotic_approx_nebc` in `Hardness.lean`) carry an explicit hypothesis `hPneNP : ¬ Computability.PEqNP` (defined in `PaperLib.Computability.Complexity`), matching *"Unless P = NP"* in the source paper.
  - Polynomial-time complexity bounds (`afptas_complexity_summary`) track the certificate-grid search space, $I_1$ and $I_2$ configuration LP dimensions, and the explicit transition-count bound for `solveKnapsack2D` / `approxSepOracle`. Basic optimal LP solutions `chosenConfigSolI1` (`SubproblemI1.lean`) and `basicOptPrimalI2` (`SubproblemI2.lean`) are obtained noncomputably from `PaperLib.Optimization.DantzigWolfe.BasicFeasible.exists_isBasicOptimal_of_bddBelow` via strong duality (`PaperLib.Optimization.LinearProgramming.StrongDuality`), while `SubproblemI2.lean` also proves `subproblemI2_approx_of_approxPrimal` and `subproblemI2_approx_of_approxSepOracle` for arbitrary `(1 - ε)`-approximate LP solutions and separation-oracle runs.
- **Errata**: Four repairable (Case 1) source discrepancies were discovered, explicitly counterexampled in Lean 4, and sharply repaired; see [Formalization Notes](#formalization-notes) for full details. Both headline hardness theorems (Theorems 1–2) and the full AFPTAS (`afptas_main_theorem`) hold as stated.

## Module Architecture

Root export: [`Papers/arxiv_2202_10904.lean`](Papers/arxiv_2202_10904/) (imports all 22 modules below).

| Module | Lines | Mathematical Scope |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2202_10904/Defs.lean) | 1137 | $\mathrm{NEBC}$ / $\mathrm{MEP}$ / Bin Covering definitions on `Finpartition`, $\Delta \ge 1$ equivalence, lossless unit-item reduction (`nebcOpt_eq_unitCard_add_strictOpt`), AFPTAS $\delta$, huge classes $\mathcal{H}_\psi$, `Finpartition` combinators |
| [`Hardness.lean`](Papers/arxiv_2202_10904/Hardness.lean) | 1487 | Binary-encoded `MEPInstance` / `NEBCInstance`, Karp reductions from `posPartitionLanguage`, **Theorem 1** & **Theorem 2**, line-134 proof counterexample, YES/NO benchmarks |
| [`LinearGrouping.lean`](Papers/arxiv_2202_10904/LinearGrouping.lean) | 1479 | Balanced $K$-bucket linear grouping, rounded-up/down sizes, distinct-size bounds, subsequence index-shift replacement lemmas |
| [`NiceClassGrid.lean`](Papers/arxiv_2202_10904/NiceClassGrid.lean) | 639 | Non-increasing huge-class ordering (`hugeClassList`), `firstItems`/`lastItems`, `CertPowerGrid`, Definition 1 (`IsNiceSolution`, plus `IsNiceSolutionAsc` for erratum) |
| [`NiceCerts.lean`](Papers/arxiv_2202_10904/NiceCerts.lean) | 243 | Certificate power-grid candidate finset, `validCertFinset`, **Lemma 2** polynomial enumeration bound (`O((log n / ε)^{2|Ψ|})`) |
| [`NiceOrderErratum.lean`](Papers/arxiv_2202_10904/NiceOrderErratum.lean) | 630 | Explicit 24-item counterexample (`counterexampleL158Sizes`) refuting Lemma 1 under literal line-158 non-decreasing huge-class sorting |
| [`NicePruning.lean`](Papers/arxiv_2202_10904/NicePruning.lean) | 465 | Greedy class-wise bin pruning loop capping huge-class item counts below `CertPowerGrid` with total loss `≤ (3/8) * ε * opt` |
| [`NiceRepack.lean`](Papers/arxiv_2202_10904/NiceRepack.lean) | 465 | Non-huge stripping (`step1_initial_partition`) and class-preserving permutation (`exists_perm_on_finset`) |
| [`NiceSolutions.lean`](Papers/arxiv_2202_10904/NiceSolutions.lean) | 622 | **Lemma 1** (`exists_nice_solution`): every feasible partition transforms to a nice solution of reward `≥ (1 - 2ε) * nebcReward` |
| [`ConfigLP_I2.lean`](Papers/arxiv_2202_10904/ConfigLP_I2.lean) | 757 | $I_2$ bin configurations, **Lemma 9** (`≤ 2(n+1)^m`), configuration LP strong duality & sparsity `≤ m + 2`, **Lemma 10**, dual rounding repair & two line-431 counterexamples |
| [`Knapsack2D.lean`](Papers/arxiv_2202_10904/Knapsack2D.lean) | 366 | Constructive 2D bounded knapsack DP (`solveKnapsack2D`), soundness, optimality, and `(m + ∑ ν)(A+1)(B+1)` transition bound |
| [`SeparationOracle.lean`](Papers/arxiv_2202_10904/SeparationOracle.lean) | 704 | Approximate separation oracle (`approxSepOracle`, `fullSepOracle`) via $IP^1, IP^2, IP^3$, soundness, completeness, step bound, weak-duality link |
| [`LinearGroupingI1.lean`](Papers/arxiv_2202_10904/LinearGroupingI1.lean) | 958 | Subproblem $I_1$ set/objective, class-wise rounded-up linear grouping, **Lemma 3** (`lingroup1_sound`, `lingroup1_roundup_ge`) |
| [`SubproblemI1.lean`](Papers/arxiv_2202_10904/SubproblemI1.lean) | 998 | $I_1$ configuration LP (`lpMatrixI1`), **Lemma 4** (`allConfigsI1_card_le`), **Lemma 5** (`lemopt_I1`), constructive packing, **Lemma 6** (`subproblemI1_approx`) |
| [`LinearGroupingI2.lean`](Papers/arxiv_2202_10904/LinearGroupingI2.lean) | 916 | Subproblem $I_2$ set/objective, $L/M/S$ partition of non-huge items, rounded-down grouping (`distinctSizesI2 ≤ ε⁻² k⁴`), large-item trimming |
| [`CanonicalI2.lean`](Papers/arxiv_2202_10904/CanonicalI2.lean) | 411 | Canonical $I_2$ partition predicate (`IsCanonicalI2Partition`) and lossless reduction (`exists_canonical_I2_partition`) |
| [`Lingroup2Step1.lean`](Papers/arxiv_2202_10904/Lingroup2Step1.lean) | 754 | Step 1 of **Lemma 8** (`lingroup2_step1`): shifting items of $\mathcal{H}' = L \cup \bigcup_\psi S(\psi, 2)$ in free bins |
| [`Lingroup2.lean`](Papers/arxiv_2202_10904/Lingroup2.lean) | 617 | Finite selection/slicing combinatorics and Step 2 ($M$-replacement) completing **Lemma 8** (`lingroup2`) |
| [`SubproblemI2.lean`](Papers/arxiv_2202_10904/SubproblemI2.lean) | 853 | **Lemma 7** (`lingroup2a_constructive`: sand-to-$S \cup M$ repacking), basic optimal $I_2$ solver, **Lemma 11** (`subproblemI2_approx`, exact/approx-LP/oracle) |
| [`NiceDecomp.lean`](Papers/arxiv_2202_10904/NiceDecomp.lean) | 533 | Disjointness of $I_1, I_2$, `opt1`/`opt2`, `combineI1I2Partitions`, **Observation 1** under `IsStrictUnitSizes` (`observation1_strictUnitSizes`), optimal nice solution |
| [`Observation1Erratum.lean`](Papers/arxiv_2202_10904/Observation1Erratum.lean) | 532 | Explicit counterexample (`observation1_unit_item_counterexample`) showing `opt-nice ≠ opt₁ + opt₂` when `s j = 1` items exist |
| [`AFPTAS.lean`](Papers/arxiv_2202_10904/AFPTAS.lean) | 735 | End-to-end `afptasStrict`, `liftStrictPartition`, full `afptas`, `afptas_approx`, **Main AFPTAS Theorem** (`afptas_main_theorem`), `afptas_complexity_summary`, non-vacuity witness |

## Paper-to-Lean Correspondence

| Paper Reference (`GRBC_arxiv.tex`) | Formal Declaration(s) | Module |
| --- | --- | --- |
| §1: $\Delta$-NEBC, Bin Covering (`Δ = 1`) | `IsNearExactBin`, `nebcOpt`, `nebcOpt_eq_binCoveringOpt_of_one_le`, `nebcOpt_eq_unitCard_add_strictOpt` | `Defs.lean` |
| §1: Asymptotic approximation ratio | `HasAsymptoticApproxRatioMEP`, `HasAsymptoticApproxRatioNEBC`, `hasAsymptoticApproxRatioNEBC_of_additive_bound` | `Hardness.lean` |
| §2: Theorem 1 ($\mathrm{MEP}$ hardness) | `mepReduction`, `not_exists_polyTime_asymptotic_approx_mep`, `thm1_proof_l134_counterexample` | `Hardness.lean` |
| §2: Theorem 2 ($\Delta$-$\mathrm{NEBC}$ hardness) | `nebcReduction`, `not_exists_polyTime_asymptotic_approx_nebc` | `Hardness.lean` |
| §3.1: Parameter $\delta$, huge classes $\mathcal{H}_\psi$ | `invDeltaNat`, `afptasDelta`, `isHuge`, `hugeClassCount`, `hugeClassFinset`, `hugeClassList` | `Defs.lean`, `NiceClassGrid.lean` |
| §3.2: Definition 1 (nice solutions) | `CertPowerGrid`, `CertificateVec`, `IsValidCert`, `IsNiceSolution` | `NiceClassGrid.lean` |
| §3.2: Lemma 1 (existence of nice solution) | `exists_nice_solution`, `lemma1_nondecreasing_order_counterexample` | `NiceSolutions.lean`, `NiceOrderErratum.lean` |
| §3.3: Lemma 2 (certificate grid count) | `certGridCandidates`, `validCertFinset`, `card_validCertFinset_le`, `two_add_logb_le` | `NiceCerts.lean` |
| §3.3: Observation 1 (`opt-nice = opt₁ + opt₂`) | `observation1_strictUnitSizes`, `exists_optimal_nice_solution`, `observation1_unit_item_counterexample` | `NiceDecomp.lean`, `Observation1Erratum.lean` |
| §4.1: Lemma 3 (`lingroup1`) | `lingroup1_sound`, `lingroup1_roundup_ge` | `LinearGroupingI1.lean` |
| §4.2: Lemma 4 ($I_1$ configurations count) | `BinConfigI1`, `allConfigsI1_card_le`, `allConfigsI1_card_le_poly` | `SubproblemI1.lean` |
| §4.2: Lemma 5 (`lemopt'`) | `lemopt_I1` | `SubproblemI1.lean` |
| §4.2: Lemma 6 ($I_1$ approximation) | `solveSubproblemI1`, `subproblemI1_approx` | `SubproblemI1.lean` |
| §5: $L/M/S$ partition, canonical $I_2$ | `largeFinset`, `medFinset`, `smallFinset`, `IsCanonicalI2Partition`, `exists_canonical_I2_partition` | `LinearGroupingI2.lean`, `CanonicalI2.lean` |
| §5.1: Lemma 7 (`lingroup2a`) | `repackI2OfConfigSol`, `lingroup2a_constructive` | `SubproblemI2.lean` |
| §5.1: Lemma 8 (`lingroup2`) | `lingroup2_step1`, `lingroup2` | `Lingroup2Step1.lean`, `Lingroup2.lean` |
| §5.2: Lemma 9 ($I_2$ configurations count) | `BinConfigI2`, `allConfigsI2_card_le`, `allConfigsI2_card_le_invEps_delta` | `ConfigLP_I2.lean` |
| §5.2: Lemma 10 ($I_2$ LP bound) | `one_sub_eps_mul_packing_le_approx_primal`, `floor_basicOptimal_I2_bound` | `ConfigLP_I2.lean` |
| §5.2: Lemma 11 ($I_2$ approximation) | `solveSubproblemI2`, `subproblemI2_approx`, `exists_subproblemI2_approx` | `SubproblemI2.lean` |
| §5.3: Dual rounding & separation oracle | `roundDualVar`, `isIneqPrimalFeasible_smul_of_roundDualVar`, `solveKnapsack2D`, `approxSepOracle`, `fullSepOracle_sound_complete` | `ConfigLP_I2.lean`, `Knapsack2D.lean`, `SeparationOracle.lean` |
| §1, §3.3, §4–5: End-to-end AFPTAS | `afptas`, `afptas_approx`, `afptas_main_theorem`, `afptas_complexity_summary`, `afptas_nonvacuous_witness` | `AFPTAS.lean` |

## Formalization Notes

This document records the four source discrepancies identified during the formal verification of Asaf Levin, *"The near exact bin covering problem"* (`arXiv:2202.10904v1`, *Algorithmica* 2024, DOI `10.1007/s00453-024-01224-5`), relative to `GRBC_arxiv.tex`.

All four discrepancies are **repairable (Case 1)**: each local claim is refuted by an explicit, `sorry`-free Lean 4 counterexample theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and each downstream proof and headline theorem (Theorems 1 and 2, Lemmas 1–11, Observation 1, and the AFPTAS) is formalized in full under the corresponding sharp repair.

---

### 1. Section 2, Proof of Theorem 1: Size Threshold in Reduction (`GRBC_arxiv.tex:134`)

- **Source statement (`GRBC_arxiv.tex:134`, `arXiv:2202.10904v1`)**:
  > *"Note that $a_{i,j} > 1/2$ if and only if $i = n + 1$ (for all $j$)."*
- **Discrepancy**: For a Partition instance $a_1, \dots, a_n > 0$ with $\sum_{i=1}^n a_i = 2B$, any element $a_i > B$ satisfies $a_{i,1} = a_i / (3B) > 1/3$, and in particular if $a_i > \frac{3}{2} B$ (for example $a = [5, 1]$, $B = 3$), then $a_{1,1} = 5/9 > 1/2$ with $i = 1 \neq n + 1$.
- **Formalized counterexample**: `Papers.arxiv_2202_10904.thm1_proof_l134_counterexample` (`Papers/arxiv_2202_10904/Hardness.lean`), constructing `ds = [5, 1]` with `T = 1` where `(mepReduction 1 [5, 1]).IsValid` holds and item `(1, 1)` has size `5 / 9 > 1 / 2`.
- **Sharp repair and downstream impact**: Theorem 1 (`not_exists_polyTime_asymptotic_approx_mep`) and Theorem 2 (`not_exists_polyTime_asymptotic_approx_nebc`) remain true unconditionally under `¬ PEqNP`. On NO instances, `mepReduction_opt_eq_zero_of_not_mem` only uses $a_{n+1,j} > 1/2$ and $\sum_{j=1}^T \sum_{i=1}^n a_{i,j} < 1$: every near-exact or exact bin must contain at least one $(n + 1, j)$ item (because all $i \le n$ items combined sum to $< 1$) and at most one $(n + 1, j)$ item (because each has size $> 1/2$).

---

### 2. Section 3.1–3.2: Huge-Class Ordering and Definition 1 Type-2 Bound (`GRBC_arxiv.tex:158, 169, 188, 197`)

- **Source statements (`arXiv:2202.10904v1`)**:
  - `GRBC_arxiv.tex:158`: *"Furthermore, we assume that each such class is sorted in a non-decreasing order of sizes of items in this class breaking ties based on decreasing indexes."*
  - `GRBC_arxiv.tex:169` (Definition 1, property 1): *"Every type 2 bin $\mathcal{B}$ in $\text{sol-nice}$ has items of total size at least $1$ and at most $1 + 3\delta$."* (Contrast with `GRBC_arxiv.tex:197`, proving $< 1 + 3\delta$, and `GRBC_arxiv.tex:213`, defining $\mathrm{opt}_2$ over $[1, 1 + 3\delta)$.)
  - `GRBC_arxiv.tex:188`: writes *"up to $2\varepsilon\delta^3$"* when counting deleted bins per class against the $2\varepsilon$ global deletion budget (and lines `241` and `344` in Lemmas 3 and 8 swap the index-replacement directions relative to the inequalities proved at lines `242` and `347`).
- **Discrepancy**: Under the literal non-decreasing sort of huge classes at `GRBC_arxiv.tex:158`, the prefix $S(\psi, 2)$ consists of the *smallest* items in $\mathcal{H}_\psi$ and the suffix $S(\psi, 1)$ consists of the *largest* items, reversing the replacement bounds at `GRBC_arxiv.tex:197` (`1 + 2δ - 2δ²` for type-1 and `1 + 2δ + 2δ²` for type-2) and falsifying Lemma 1 (`GRBC_arxiv.tex:178–198`).
- **Formalized counterexample**: `Papers.arxiv_2202_10904.counterexampleL158Sizes` and `Papers.arxiv_2202_10904.lemma1_nondecreasing_order_counterexample` (`Papers/arxiv_2202_10904/NiceOrderErratum.lean`). For $\Delta = 4/5$ ($\delta = 1/5$, $k = 5$), $\varepsilon = 1/12$, and 24 items ($6$ of size $0.897$, $12$ of size $0.902$, $6$ of size $0.099$), we prove `12 ≤ nebcOpt Δ s` whereas every nice solution under non-decreasing class order (`IsNiceSolutionAsc`) achieves reward at most `9 < 10 = (1 - 2 * ε) * 12`.
- **Sharp repair and downstream impact**:
  - Sort each huge class $\mathcal{H}_\psi$ in **non-increasing** size order (`hugeClassList` in `NiceClassGrid.lean`) so the prefix $S(\psi, 2)$ contains the largest items and the suffix $S(\psi, 1)$ contains the smallest items of $\mathcal{H}_\psi$.
  - Use the strict upper bound `< 1 + 3 * δ` (`IsGoodBinI2`, matching `GRBC_arxiv.tex:197, 213`) and allocate `(3/8) * ε * δ³` deletions per huge class (`NicePruning.lean`), yielding total loss `≤ 2 * ε * opt`.
  - Under this repair, Lemma 1 (`exists_nice_solution` in `NiceSolutions.lean`), Lemma 3 (`LinearGroupingI1.lean`), and Lemma 8 (`Lingroup2Step1.lean`, `Lingroup2.lean`) all hold unconditionally.

---

### 3. Section 3.3, Observation 1: Unit-Size Items (`GRBC_arxiv.tex:214–216`)

- **Source statement (`GRBC_arxiv.tex:214–216`, `arXiv:2202.10904v1`)**:
  > *"Observation 1: The number of near exact covered bins in $\text{opt-nice}$ equals $\mathrm{opt}_1 + \mathrm{opt}_2$."*
- **Discrepancy**: For valid instances $s_j \in (0, 1]$, unit-size items ($s_j = 1$) satisfy $s_j < 1 + \delta$ and therefore cannot form type-1 bins. Whenever $|\mathcal{H}_{\psi_0}| = g + 1$ items all have size $1$, where $g \in \mathrm{CertPowerGrid}(\varepsilon, \delta)$ with $g \ge 4$ and $g - 1, g + 1 \notin \mathrm{CertPowerGrid}(\varepsilon, \delta)$ (such a $g$ exists for every $0 < \Delta \le 1$ and $0 < \varepsilon \le 1/12$), every optimal nice solution has certificate $(0, g)$ and reward $g - 1$: the remaining item outside $S(\psi_0, 2)$ cannot be packed as a singleton nice bin (by `nice3`, as a unit singleton bin has size $1 < 1 + \delta$ and thus must be type 2) and must share a bin with one of the $g$ items of $S(\psi_0, 2)$, spoiling that bin (`size = 2 ≥ 1 + Δ`). Meanwhile, on the isolated subproblems $I_1 = \emptyset$ and $I_2 = S(\psi_0, 2)$, $\mathrm{opt}_1 = 0$ and $\mathrm{opt}_2 = g$, so $\mathrm{opt\text{-}nice} = g - 1 \neq g = \mathrm{opt}_1 + \mathrm{opt}_2$.
- **Formalized counterexample**: `Papers.arxiv_2202_10904.observation1_unit_item_counterexample` (`Papers/arxiv_2202_10904/Observation1Erratum.lean`).
- **Sharp repair and downstream impact**: Pack every unit-size item (`s j = 1`) in its own singleton near-exact bin via `nebcOpt_eq_unitCard_add_strictOpt` (`Defs.lean`), reducing losslessly to `IsStrictUnitSizes s` (`0 < s j < 1`). Under `IsStrictUnitSizes s`, any leftover huge item outside $S(\psi, 1) \cup S(\psi, 2)$ has size $< 1$, so packing leftovers into singletons never creates non-certified near-exact bins, and `observation1_strictUnitSizes` and `exists_optimal_nice_solution` (`NiceDecomp.lean`) hold cleanly. Combined with `liftStrictPartition` (`AFPTAS.lean`), the full AFPTAS holds for all `s j ∈ (0, 1]` and all `0 < Δ`.

---

### 4. Section 5.3: Dual Variable Rounding and Scaling (`GRBC_arxiv.tex:431`)

- **Source statement (`GRBC_arxiv.tex:431`, `arXiv:2202.10904v1`)**:
  > *"We first round up the values of $\tilde{y}_i$ to the next integer multiple of $\frac{\varepsilon}{n}$, and denote the corresponding rounded value by $y'_i$. Since every configuration has at most $n$ items in the multi-set, we observe that if $y', \tilde{z}_1, \tilde{z}_2$ satisfies all the constraints of the form constraint (2) and (3), then $(1 + \varepsilon)\cdot \tilde{y}, \tilde{z}_1, \tilde{z}_2$ also satisfies all these constraints."*
- **Discrepancies**:
  1. **Rounding step $\varepsilon/n$ too coarse (`cons3`)**: Rounding up to $\varepsilon/n$ across at most $n$ items can inflate the LHS by up to $\varepsilon$, whereas multiplying $\tilde{y}$ by $1 + \varepsilon$ only scales by $(1 + \varepsilon)$. With $n = m = 1$, $s^0 = 1$, $\varepsilon = 1/12$, and $\tilde{y}_0 = 11/12 + 1/1000$, we have $y'_0 = 1$ (dual feasible), yet $(1 + \varepsilon)\tilde{y}_0 < 1$, violating constraint `(cons3)`.
  2. **Leaving $\tilde{z}_1, \tilde{z}_2$ unscaled (`cons2`)**: Even when $\tilde{y}$ is rounded to multiples of $\varepsilon/(2n)$, leaving $\tilde{z}_1, \tilde{z}_2$ unscaled breaks `(cons2)`: with $n = m = 1$, $s^0 = 1/2$, $\delta = 1/4$, $\varepsilon = 1/12$, $\tilde{y}_0 = 1/1000$, $\tilde{z}_1 = 1/24$, and $\tilde{z}_2 = 1 - \varepsilon/2$, the rounded point $(y', \tilde{z}_1, \tilde{z}_2)$ is dual feasible, yet $((1+\varepsilon)\tilde{y}, \tilde{z}_1, \tilde{z}_2)$ violates `(cons2)` for $c = (1, \mathrm{useSand} = \text{true})$. (Separately, `GRBC_arxiv.tex:464` writes `c_i^{(ι,ι')}` instead of `c^{(ι,ι')}`.)
- **Formalized counterexamples**: `Papers.arxiv_2202_10904.dualRounding_l450_counterexample` and `Papers.arxiv_2202_10904.dualRounding_unscaled_z_counterexample` (`Papers/arxiv_2202_10904/ConfigLP_I2.lean`).
- **Sharp repair and downstream impact**: Round $\tilde{y}_i$ up to integer multiples of $\varepsilon / (2n)$ (`roundDualVar` in `ConfigLP_I2.lean`) and scale **all** dual variables as $(1 + \varepsilon)(\tilde{y}, \tilde{z}_1, \tilde{z}_2)$ (matching the specification stated at `GRBC_arxiv.tex:427`). Because $(1 + \varepsilon)(1 - \varepsilon/2) \ge 1$ for $0 < \varepsilon \le 1$, `isIneqPrimalFeasible_smul_of_roundDualVar` (`ConfigLP_I2.lean`) and `approxSepOracle_complete` / `fullSepOracle_sound_complete` (`SeparationOracle.lean`) prove full soundness, completeness, and weak-duality correctness of the separation oracle.
