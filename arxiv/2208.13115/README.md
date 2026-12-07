# Percolation of terraces, and enhancements for the orthant model (`arXiv:2208.13115`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two statement discrepancies in intermediate proof steps of Proposition 42 (`prop:modification`) and one boundary-case hypothesis repair in Lemma 44 (`lem:slabboundary`) in the compiled source `Enhancements_Final.tex` (`arXiv:2208.13115`, DOI `10.1090/btran/220`). All other theorem, proposition, and lemma statements in the paper hold without modification under their stated hypotheses.

### 1. Index Selection in Case II of Proposition 42 (`prop:modification`, `Enhancements_Final.tex`, Section 3.2, line 1407)

- **Compiled source claim**: In the proof of Proposition 42 (`prop:modification`) (under the hypotheses $d \ge 2$, $n > \rho_d + 4$, $N > M > n$, $u \in \mathcal{P}_M(\omega_R) \setminus V_d$, $o \notin \bar{Q}$, and $u \notin o_+$ from Case II at line 1339), line 1407 of `Enhancements_Final.tex` asserts that there must exist indices $i \ne j$ with $u + n e_i \in R = Q_N$ and $u - n e_j \in R$, stating that every index has at least one of these properties (since $n < N$) and neither fails for every index (writing verbatim `(as $u \notin \mathbf{1}_+$ and $u \notin S$)` with $S = (-M\mathbf{1})_-$).
- **Note**: While $u \notin \mathbf{1}_+$ ensures some coordinate $i$ satisfies $u_i \le 0$ (and $u \notin o_+$ ensures $u_i < 0$), giving $u + n e_i \in R$ since $u_i \ge -N$ and $n < N$, the condition $u \notin S = (-M\mathbf{1})_-$ only ensures that some coordinate $j$ satisfies $u_j > -M$ (hence $u_j \ge -M + 1 \ge -N + 2$), which yields $u - 2 e_j \in R$ rather than $u - n e_j \in R$ (the latter requiring $u_j \ge -N + n$). For $u = (-9, -8)$ in $R = [-10, 10]^2$ with $n = 8$, $M = 9$, and $N = 10$, every coordinate satisfies $u_k + n \le 10$ (so $u + n e_k \in R$) while neither coordinate satisfies $u_k - n \ge -10$.
- **Compiling Lean counterexample**: `Papers.arxiv_2208_13115.propModification_line1407_counterexample` in `Papers/arxiv-2208.13115/LocalModificationCounterexamples.lean` takes $d = 2$, $n = 8 > \rho_2 + 4 = 7$, $M = 9$, $N = 10$, $u = (-9, -8)$, and $\omega(z) = \mathrm{true} \iff z_0 + z_1 = -17$, and formally verifies $n > \rho_2 + 4$, $N > M > n$, $u \in \mathcal{P}_M(\omega_R) \setminus V_2$, $o \notin \bar{Q}$, $u \notin o_+$, $u \notin \mathbf{1}_+$, and $u \notin S = (-M\mathbf{1})_-$ together with $\neg \exists j : \mathrm{Fin}\,2,\; u - n e_j \in Q_N$.
- **Repair in the formalization**: In `Papers/arxiv-2208.13115/LocalModification.lean`, `exists_axis_indices_of_cubeBox` selects distinct coordinates $i \ne j$ satisfying $u + n e_i \in R$ and $u - 2 e_j \in R$. This suffices to place $u - e_j$ (and $u + e_i - 2 e_j$) inside $\bar{Q} = Q_{n - 2, u, N}$, after which `find_sublatticeVd_along_ray_to_relBoundary` locates $\bar{u} \in \bar{\Delta} \cap V_d \cap \bar{Q}$ along a coordinate ray reaching the relative boundary $\partial_R \bar{Q}$ (whose distance from $u$ along any escaping direction is at least $n - 2 \ge \rho_d$ because $o \notin \bar{Q}$), proving `exists_localModification_pivotal_mem_sublatticeVd` under the exact hypotheses of Proposition 42 (`prop:modification`).

### 2. Membership $v \in \bar{\Delta}$ in Special Case $i = i_1$ of Proposition 42 (`prop:modification`, `Enhancements_Final.tex`, Section 3.2, line 1434)

- **Compiled source claim**: Continuing Case II of Proposition 42 (`prop:modification`) in the subcase $i = i_1$ (written $i = 1$ in 1-based indexing in `Enhancements_Final.tex`, corresponding to $i = i_1$ in 0-based `Fin d` indexing), line 1434 sets $v = u + e_{i_1} - e_j$ and asserts that $v \in A \subset \bar{\Delta}$ (so $v$ can play the role of $u$ on $\bar{\Delta}$).
- **Note**: Because $u + e_{i_1} \in R \setminus \Delta$, $v = u + e_{i_1} - e_j \in R$ does belong to $A$ and hence to $(\bar{\Delta})_+$, yet $v$ need not lie in $\bar{\Delta}$ when every $v - e_k \in R$ already lies in $(\bar{\Delta})_+$.
- **Compiling Lean counterexample**: `Papers.arxiv_2208_13115.propModification_line1434_counterexample` in `Papers/arxiv-2208.13115/LocalModificationCounterexamples.lean` takes $d = 2$, $n = 8$, $M = 9$, $N = 10$, $u = (-8, 5)$, and $\omega(z) = \mathrm{true} \iff z_0 = -8$, and formally verifies all Case II hypotheses of Proposition 42 (`prop:modification`) ($n > \rho_2 + 4$, $N > M > n$, $u \in \mathcal{P}_M(\omega_R) \setminus V_2$, $o \notin \bar{Q}$, $u \notin o_+$), $\Delta = \{z \in R \mid z_0 = -8\}$, that $\Delta$ is the unique iterated push-up `IsIteratedPushUp R Qbar A C Δ` and satisfies $H_\Delta^R = \varnothing$ (so the alternating construction stabilizes at $\bar{\Delta} = \Delta$), the uniqueness of $(i, j) = (0, 1)$ with $u + n e_i \in R$ and $u - n e_j \in R$ (having $i = i_1 = 0$ since $u + e_0 \in R \setminus \Delta$ while $u + e_1 \in \Delta$), and $v = u + e_0 - e_1 = (-7, 4) \in A \setminus \bar{\Delta}$.
- **Repair in the formalization**: In `Papers/arxiv-2208.13115/LocalModification.lean` (`exists_localModification_pivotal_mem_sublatticeVd`, lines 575–636), the $i = i_1$ branch splits on whether $v \in \bar{\Delta}$: when $v \in \bar{\Delta}$, the ray argument runs from $v$ over $n - 3 \ge \rho_d$ points; when $v \notin \bar{\Delta}$, since $v \in A \subset (\bar{\Delta})_+$ and $w := u - e_j = v - e_{i_1} \in \bar{Q}$, the box-terrace property forces $w \in \bar{\Delta}$, $w \notin A_+$, and distance at least $n - 2$ to the positive boundary of $\bar{Q}$, so `find_sublatticeVd_along_ray_to_relBoundary` again locates $\bar{u} \in \bar{\Delta} \cap V_d \cap \bar{Q}$.

### 3. Hypothesis $p < 1$ in Lemma 44 (`lem:slabboundary`, `Enhancements_Final.tex`, Section 3.3)

- **Compiled source claim**: Lemma 44 (`lem:slabboundary`) in `Enhancements_Final.tex` is stated for all $p > p_c^{\{1, 2\}}(d)$.
- **Note**: Allowing $p = 1$ includes the deterministic configuration $\omega \equiv \mathrm{true}$, where only positive steps $\mathcal{E}_+$ are available. Consequently, for any $x \in S^{\{2\}}$, the slab cluster $\mathcal{C}_x^{\{1, 2\}}(1)$ is confined to $S^{\{2\}}$ and disjoint from $S^{\{1\}}$, so it cannot contain a $d$-terrace $\Lambda^1 \subset S^{\{1\}}$ satisfying $\Lambda^1 \subset \mathcal{C}_x^{\{1, 2\}}(1)$ and $\Lambda_+^1 \cap S^{\{1\}} = \mathcal{C}_x^{\{1, 2\}}(1) \cap S^{\{1\}}$.
- **Repair in the formalization**: In `Papers/arxiv-2208.13115/SlabComparison.lean`, `ae_slabBoundary_terraces` adds the hypothesis `hp_lt : (p : ℝ) < 1`, restricting Lemma 44 (`lem:slabboundary`) to $p \in (p_c^{\{1, 2\}}(d), 1)$. The boundary case $p = 1$ is handled separately in the proof of Proposition 39 (`slabstrictinequality`, `disturbedPc_slabEnhancement_le_slabPc`).

## Source & Attribution

- **Title**: *Percolation of terraces, and enhancements for the orthant model*
- **Author(s)**: Mark Holmes, Thomas S. Salisbury
- **Copyright**: Copyright © 2022–2025 Mark Holmes, Thomas S. Salisbury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.13115 (`arXiv:2208.13115v1`); DOI: https://doi.org/10.1090/btran/220; Transactions of the American Mathematical Society, Series B
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all definitions, examples, lemmas, propositions, theorems, and corollaries in Sections 1–3 of `Enhancements_Final.tex` (`arXiv:2208.13115`, staged source file `Enhancements_Final.tex`, 2025-03-04), isolated inside `namespace Papers.arxiv_2208_13115` and proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms:

- **Phase transition (Theorem 1 / `thm:phasetransition`)**: proved directly from scratch under standard Lean axioms (`halfOrthant_phaseTransition`, including $1/12 \le p_c(2)$ via Peierls counting and $p_c(1) = 0$).
- **Strict dimension monotonicity (Theorem 3 / `thm:p_c`)**: proved for both the half-orthant model (`halfOrthantPc_lt_succ`, `halfOrthantPc_strictMono`) and the orthant model (`orthantPc_lt_succ`, `orthantPc_strictMono`), generalizing $d \ge 2$ to all $d \ge 1$.
- **Formalization notes**: two intermediate steps inside the proof of Proposition 42 (`prop:modification`, `Enhancements_Final.tex`, lines 1407 and 1434) do not hold unconditionally under its stated hypotheses; compiling finite counterexamples are committed in [LocalModificationCounterexamples.lean](Papers/arxiv_2208_13115/LocalModificationCounterexamples.lean) and documented in `## Formalization Notes`, while the repaired proof in [LocalModification.lean](Papers/arxiv_2208_13115/LocalModification.lean) establishes the full statement of Proposition 42 (`prop:modification`) with no additional assumptions. Similarly, Lemma 44 (`lem:slabboundary`) adds `(p : ℝ) < 1` in `ae_slabBoundary_terraces` as documented in `## Formalization Notes`.

## Canonical Carriers & Upstream Dependencies

All probabilistic and lattice statements use canonical shared carriers rather than custom duplicates:

- **Integer lattice**: `Fin d → ℤ` and `SimpleGraph.intLatticeGraph d` (`PaperLib.Combinatorics.Grid.IntLattice`).
- **Site configuration space and Bernoulli product laws**: `SiteConfig d := (Fin d → ℤ) → Bool` equipped with `ProbabilityTheory.bernoulliHomMeasure` and `ProbabilityTheory.bernoulliProdMeasure` (`PaperLib.Probability.Percolation.BernoulliProduct`).
- **Percolation tools**: inhomogeneous Russo–Margulis differential formula (`PaperLib.Probability.Percolation.InhomogeneousRusso`), Harris/FKG correlation inequalities (`PaperLib.Probability.Percolation.CorrelationInequality`), and Peierls contour lower bounds (`PaperLib.Probability.Percolation.GraphPercolation`).
- **Line-infimum coordinate**: `infLineCoord` valued in `EReal` (`Mathlib.Data.EReal.Operations`).

## Section-to-Module Mapping

| Source Section / Label | Modules | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1.1 (`exa:orthant`, `exa:horthant`, `thm:phasetransition`) | `OrthantModel.lean`, `PhaseTransition.lean` | `orthantCluster`, `halfOrthantCluster`, `halfOrthantProb`, `halfOrthantPc`, `halfOrthant_phaseTransition` |
| Sec. 1.1 (`thm:percolationofterraces`, `thm:p_c`) | `TerraceCluster.lean`, `SlabComparison.lean` | `orthantPc`, `orthantPc_eq_sInf_ae_exists_terrace`, `halfOrthantPc_lt_succ`, `orthantPc_lt_succ` |
| Sec. 2 (`C_+def`, `+subset`, `def:good`, `def:terrace`, `prop:CoStructure`) | `TerraceBasic.lean`, `TerraceCluster.lean` | `upperClosureZ`, `lowerClosureZ`, `IsGoodSet`, `terraceOf`, `IsTerrace`, `halfOrthantCluster_coStructure_supercritical` |
| Sec. 2.1 (`lem:terrace`, `rem:terrace_neighbour`, `lem:decreasing_terraces`, `lem:minus_terrace`, `standardpath`, `lem:connected`) | `TerraceBasic.lean` | `IsTerrace.isSaturated`–`mem_iff_mem_upperClosureZ_and_exists_sub_notMem`, `isTerrace_iInter_of_antitone`, `IsTerrace.neg_iff_terraceInterior_eq_empty`, `IsTerrace.exists_monotone_path`, `exists_selfAvoiding_path_compl_upperClosureZ` |
| Sec. 2.2 (`pushingup`, `lem:weird`, `lem:irreducible`) | `TerraceCorners.lean` | `IsCorner`, `pushUp`, `IsTerrace.isCorner_or_exists_sub_mem_terraceInterior`, `IsTerrace.exists_irreducibleTerrace_subset` |
| Sec. 2.3 (`def:Qterrace`–`rem:pushup_subset`) | `LocalTerrace.lean` | `IsBoxTerrace`, `upperClosureZ_inter_Icc_eq`, `isBoxTerrace_iInter_of_antitone`, `IsBoxSolidAbove`, `boxTerraceOf`, `boxPushUp`, `boxTerraceInterior`, `boxPushUp_sandwich` |
| Sec. 2.3 (`specialpath`, `pushed_obvious`, `lem:minimalterrace`) | `LocalTerracePushUp.lean` | `IsBoxTerrace.exists_decreasing_axis_path_to_relBoundary`, `IsIteratedPushUp`, `exists_isIteratedPushUp`, `IsIteratedPushUp.inter_upperClosureZ_minimal` |
| Sec. 2.4 (`lem:terraceC`, `NWpaths`, `lem:Qterrace_crossing`–`lem:pivotalsitesandcorners`) | `OrthantModel.lean`, `TerraceCluster.lean` | `ae_originTerraces_nonempty_and_cluster_eq_iInter`, `ae_exists_add_axis_mem_orthantCluster`, `boxCluster_disjoint_of_isBoxTerrace`, `localCoStructure`, `boxTerraceInterior_localCoStructure`, `pivotalSite_mem_boxTerrace_and_nbrs` |
| Sec. 3 (`lem:Vd`, `cpp`, `pc2d`, `slabinequality`, `prp:strictdisturbedinequality`, `slabstrictinequality`, `thm:p_c`) | `Sublattice.lean`, `ZeroOneLaw.lean`, `PhaseTransition.lean`, `Enhancement.lean`, `SlabComparison.lean` | `sublatticeVd`, `existsUnique_mem_sublatticeVd_on_axisIco`, `disturbedPc`, `slabPc`, `halfOrthantPc_le_succ`, `halfOrthantPc_lt_disturbedPc`, `disturbedPc_slabEnhancement_le_slabPc`, `halfOrthantPc_lt_succ` |
| Sec. 3.1 (`lem:01`, `lem:Edspreadout`, `cubeBox`, `localCubeBox`, `prop:modification`, `lem:pivotalinequality`, `double_limit`) | `ZeroOneLaw.lean`, `Sublattice.lean`, `LocalModificationHelpers.lean`, `LocalModification.lean`, `Enhancement.lean` | `ae_halfOrthantCluster_eq_univ_iff_not_isBddBelowZ`, `disturbedProb_halfOrthantFullEvent_eq_zero_or_one`, `disjoint_slabWindow_of_mem_sublatticeVd`, `cubeBox`, `localCubeBox`, `exists_localModification_pivotal_mem_sublatticeVd`, `exists_pivotal_ratio_bound`, `tendsto_betaBox` |
| Sec. 3.2 (`prop:modification` proof, formalization notes & witness) | `LocalModificationHelpers.lean`, `LocalModification.lean`, `LocalModificationCounterexamples.lean` | `pivotal_of_modified_boxTerrace`, `propModification_line1407_counterexample`, `propModification_line1434_counterexample`, `localModification_witness_fin2` |
| Sec. 3.3 (`+d+`, `lem:slabboundary`, `eta`, `zeta`, `slabstrictinequality` proof) | `SlabComparison.lean` | `upperClosureZ_snocLayer_inter_slabLayer`, `ae_slabBoundary_terraces`, `slabEnhancement`, `slabEta`, `slabZeta`, `map_slabZeta_halfOrthantProb`, `disturbedPc_slabEnhancement_le_slabPc` |

## Build & Verification

- Root import module: [Papers/arxiv-2208.13115.lean](Papers/arxiv_2208_13115/) (`Papers.arxiv_2208_13115`).
- Axiom footprint: standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
