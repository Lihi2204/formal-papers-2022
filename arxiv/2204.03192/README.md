# Formalization of `arXiv:2204.03192v1` in Lean 4

## Source & Attribution

- **Title**: *Improved proof-by-contraction method and relative homologous entropy inequalities*
- **Author(s)**: Nan Li, Chuan-Shi Dong, Dong-Hui Du, Fu-Wen Shu
- **Copyright**: Copyright © 2022 Nan Li, Chuan-Shi Dong, Dong-Hui Du, Fu-Wen Shu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.03192 (`arXiv:2204.03192v1`); DOI: https://doi.org/10.1007/JHEP06(2022)153; arXiv hep-th (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axioms**: Verified under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.
- **Scope**: Formalizes all compiled mathematical definitions, constructions, lemmas, theorems, algorithmic derivations, and Section 5 inequality examples from `RHE_revised.tex` (`arXiv:2204.03192v1`), inside `namespace Papers.arxiv_2204_03192`. Theorem 4 (`RHE_revised.tex:937-953`) is resolved via an explicit counterexample to the literal statement together with its sharp repair excluding complementary left subsystems (see [Formalization Notes](#formalization-notes)); all downstream results in Sections 4.3, 4.4, and 5 are proved in full.
- **Canonical Geometric Setup**: Bulk cuts are modelled as open regular subsets `U ⊆ M'` in the intrinsic manifold interior `M'` separated by pairwise disjoint open collar neighborhoods `W_i` enclosing boundary subregions `A_i ⊆ ∂M`, with codimension-1 area measured via `d`-dimensional Hausdorff measure `μH[d]` in `ℝ≥0∞` (`relHomEEntropy`) and guarded real values (`relHomEntropy`). Section 4.2 cut fragments `m_l(x)` use the paper's `O_α(x, l) ∩ (M' \ O_β(x, l)) ∩ \tilde{m}(I_l)` representation (`cutFragment`), avoiding frontier points excluded by open bulk pieces. Joint satisfiability of all hypotheses is constructively witnessed on compact analytic Riemannian manifolds with boundary (`Disk2` and `Interval1`).

## Module Map

| Module | Source Coverage (`RHE_revised.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2204_03192.Defs` | §§1, 2, 3.2, 3.3 | `Bitstring`, `charBitstring`, `flipBit`, `weightedHammingDist`, `IsBoundaryCollar`, `IsRelHomCut`, `IsRegularIn`, `interiorFrontier`, `eArea`, `relHomEEntropy`, `relHomEntropy`, `relHomEntropy_compl`, `bulkPiece`, `surfaceFragment`, `pastedOpenCut`, `isRelHomCut_pastedOpenCut` |
| `Papers.arxiv_2204_03192.Contraction` | §§3.2–3.4, §4.1 (`Def 1`, `Lemma 1`, `Theorem 1`) | `eArea_interiorFrontier_eq_sum_surfaceFragment`, `relHomEntropy_eq_half_sum_surfaceFragment`, `relHomEntropy_le_half_sum_pasted`, `contraction_inequality`, `exclusionMap`, `admissibleBitstrings`, `area_uncrossing_le`, `exists_disjoint_min_cuts_of_disjoint`, `IsUniqueMinCut`, `disjoint_of_disjoint_subsystems`, `empty_bulkPiece_of_exclusionMap_ne_ones` |
| `Papers.arxiv_2204_03192.TopologyConnectivity` | §§4.2–4.4 (`Def 2–4`, `Lemma 2`, `Theorems 2–4`) | `cutTopology`, `IsDirectlyConnected`, `admissiblePairs`, `admissibleGraph`, `IsConnectedPair`, `openAlpha`, `openBeta`, `cutFragment`, `eArea_surfaceFragment_eq_eArea_cutFragment`, `isDirectlyConnected_of_eArea_surfaceFragment_ne_zero`, `contraction_inequality_of_directlyConnected`, `directConnection_cutTopology_invariant`, `admissibleGraph_not_connected_counterexample`, `isConnectedPair_of_ne_compl`, `admissibleGraph_connected_of_ne_compl`, `greedyNarrowPass`, `refineCandidatesIter`, `mem_refineCandidatesIter_of_valid_contraction`, `refineCandidatesIter_stabilizes`, `weightedSum_relHomEntropy_le_perturbed`, `contraction_inequality_of_overlap_perturbation` |
| `Papers.arxiv_2204_03192.Examples` | §§5.1–5.4 (Tables 1–6) | `ssaMap`, `rhe_ssa`, `mmiMap`, `mmi_narrowing_steps`, `rhe_mmi`, `fourRegionMap`, `fourRegion_admissibleBitstrings_card`, `rhe_fourRegion`, `fiveRegionMap`, `fiveRegion_admissibleBitstrings_card`, `rhe_fiveRegion` |
| `Papers.arxiv_2204_03192.DiskWitness` | Canonical Riemannian manifold witnesses | `forall_injective_mvfderiv_subtypeVal_closedBall`, `Disk2`, `instDisk2IsRiemannianManifold`, `disk_isBoundaryCollar`, `relHomEntropy_disk_two` (`√2`), `relHomEntropy_disk_zero_one_two` (`√2`), `relHomEntropy_disk_zero_two` (`2`), `relHomEntropy_disk_one_two` (`2`), `disk2_ssa_joint_nonvacuity`, `Interval1`, `interval1_isUniqueMinCut`, `interval1_lemma1_joint_nonvacuity`, `interval1_theorem1_joint_nonvacuity` |
| `Papers.arxiv_2204_03192` | Root umbrella | Re-exports all five modules above |

## Formalization Notes

Source paper: Nan Li, Chuan-Shi Dong, Dong-Hui Du, and Fu-Wen Shu, *Improved proof-by-contraction method and relative homologous entropy inequalities*, `arXiv:2204.03192v1`, DOI `10.1007/JHEP06(2022)153` (`RHE_revised.tex`).

### 1. Theorem 4 (`RHE_revised.tex:937-953`): Connectivity of $\mathbb{B}$

- **Compiled claim (`RHE_revised.tex:938`)**: *"For all $x, x' \in \mathbb{B}$, $(x, x')$ is connected."*
- **Standing hypotheses (`RHE_revised.tex:351-352`)**: $I_l, J_r \subseteq [n]$ with $L, R > 0$, $I_l \neq I_{l'}$ ($l \neq l'$), $J_r \neq J_{r'}$ ($r \neq r'$), and $I_l \neq J_r$.
- **Discrepancy**: The standing hypotheses allow complementary left subsystems $I_{l'} = [n] \setminus I_l$ ($l \neq l'$). By complement symmetry of relative homologous cuts ($\tilde{m}(I_l) = \tilde{m}([n] \setminus I_l)$), the corresponding bulk regions satisfy $\sigma_{I_{l'}} = \sigma_{I_l}^\complement$, so any continuous bulk path crossing their shared minimal surface flips both coordinates $x_l$ and $x_{l'}$ simultaneously (changing Hamming distance by $2$ rather than $1$). Combinatorially, $I_l^{x_l} \cap I_{l'}^{x_{l'}} \neq \emptyset$ forces $x_{l'} = 1 - x_l$ for every $x \in \mathbb{B}$, which can disconnect the admissibility graph on $\mathbb{B}$.
- **Counterexample (`Papers.arxiv_2204_03192.admissibleGraph_not_connected_counterexample`)**: Take $n = 4$, $L = 2$, $R = 1$, $I_0 = \{0, 1\}$, $I_1 = \{2, 3\} = [4] \setminus I_0$, and $J_0 = \{0\}$. All standing hypotheses (`L, R > 0`, pairwise distinct $I_l$, pairwise distinct $J_r$, $I_l \neq J_r$, and nonempty proper subsets) hold, and $\mathbb{B} = \{10, 01\}$. The admissible bitstrings $10, 01 \in \mathbb{B}$ have Hamming distance $2$ and no intermediate vertex in $\mathbb{B}$, so `admissibleGraph I` is disconnected. (The same disconnectedness is realized geometrically on the 1-manifold witness `Interval1` in `interval1_theorem1_joint_nonvacuity` for $I = [\{0\}, \{1\}]$.)
- **Sharp repair (`Papers.arxiv_2204_03192.isConnectedPair_of_ne_compl`, `admissibleGraph_preconnected_of_ne_compl`, `admissibleGraph_connected_of_ne_compl`)**: Adding the natural non-complementary condition $\forall l \neq l', I_l \neq [n] \setminus I_{l'}$ (alongside $\forall l \neq l', I_l \neq I_{l'}$) makes $\mathbb{B}$ connected—in fact geodetically convex in the Hamming hypercube, so for any distinct $x, y \in \mathbb{B}$ there is a differing coordinate $l$ (chosen to minimize $|I_l^{x_l}|$ among differing bits) whose single-bit flip remains in $\mathbb{B}$. All downstream results in Sections 4.3, 4.4, and 5 remain unaffected and are proved in full.
