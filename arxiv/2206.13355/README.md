# Formalization of `arXiv:2206.13355v1`

Lean 4 formalization of **Tung Nguyen, Sang T. Truong, and Jeffrey Uhlmann**, *"A Simple and Scalable Tensor Completion Algorithm via Latent Invariant Constraint for Recommendation System"*, [`arXiv:2206.13355v1`](https://arxiv.org/abs/2206.13355).

## Scope

All mathematical definitions, algorithms, theorems, and corollaries in Sections 3 and 4 of `arXiv:2206.13355v1` are formalized in Lean 4 with zero `sorry`s. Section 5 of the paper reports empirical experiments and benchmark comparisons (`MovieLens10M`, `MovieLens1M`, `Jester-2` RMSE/MAE plots), which contain no mathematical theorems and are out of scope.

Following the paper's primary convention (Section 3.1 line 123 sentence 2, Example $D = 3, k = 1$ in Eq. (132), Theorem 4 with $k = D - 1$, Definition 3, Corollaries 1 and 3 with $D = 3, k = 2$, and Section 5.2), `SubtensorIdx I k` indexes $k$-dimensional subtensors having $k$ free (`none`) modes and $D - k$ fixed (`some`) modes (note that line 123 sentence 1 and line 272 of `main.tex` accidentally write "$k$ non-null" in prose).

One mathematical discrepancy in Section 3.3.3 (`Theorem 4`) and Section 4 (`Corollaries 1–3`) of `arXiv:2206.13355v1` — the necessity of slice-wide consensus support (`IsSliceConsensusOrdered`) — is resolved with a machine-checked counterexample, universal disproof (`theorem4_unguarded_false`), and repaired statements documented under [`## Formalization Notes`](#formalization-notes) below.

## Formalization Notes

1. **Slice-Wide Consensus Support in Theorem 4 and Corollaries 1–3 (`main.tex:324–407`, `arXiv:2206.13355v1`)**:
   - **Original statement**: Theorem 4 (`\label{consensus ordering}`, `main.tex:324–351`) and Corollaries 1–3 (`\label{RS3D}`, `main.tex:362–407`) assume only that $A$ is strictly positive on observed entries, fully supported, and that the set $I_\gamma^{\mathrm{obs}}$ of observed slices strictly ordered according to $\gamma$ is nonempty, concluding that every unobserved slice $i \in I_\gamma^{\mathrm{unobs}}$ satisfies $\tilde{A}[i, \gamma_{d_a}] < \tilde{A}[i, \gamma_{d_b}]$ for $a < b$ under $\tilde{A} = \mathrm{TCA}(A, D - 1)$.
   - **Why the extra hypothesis is needed**: In the proof (`main.tex:342`), the subtensor normalization constraint
     $$\prod_{[i, \gamma_{d_l}] \in A[\emptyset, \gamma_{d_l}]^{\mathrm{obs}}} A'[i, \gamma_{d_l}] = 1$$
     ranges over **all** observed entries in the $(D - 1)$-dimensional slice $\gamma_{d_l}$, not only those belonging to $I_\gamma^{\mathrm{obs}}$. When a slice contains additional observed entries outside $I_\gamma^{\mathrm{obs}}$ whose values reverse the ordering $\gamma$, the induced latent scaling factors reverse the predicted order on $I_\gamma^{\mathrm{unobs}}$ even when $A$ is strictly positive on observed entries and fully supported.
   - **Counterexample and formal disproof (`Papers.arxiv_2206_13355.consensusOrdering_counterexample` and `Papers.arxiv_2206_13355.theorem4_unguarded_false` in `ConsensusOrdering.lean`)**: For the $3 \times 3$ matrix ($D = 2$, $k = D - 1 = 1$)
     $$A = \begin{pmatrix} 1 & 2 & 1 \\ 0 & 0 & 1 \\ 100 & 1 & 1 \end{pmatrix},$$
     where $0$ denotes unobserved entries and $\gamma = (0, 1)$ is injective, `consensusCounterexampleMatrix_isPosOnObs` and `consensusCounterexampleMatrix_isFullySupported` verify that $A$ is strictly positive on observed entries and fully supported, row $0$ lies in $I_\gamma^{\mathrm{obs}}$ (so $I_\gamma^{\mathrm{obs}} \neq \emptyset$), and row $1$ lies in $I_\gamma^{\mathrm{unobs}}$. Yet row $2$ has $A[2, 0] = 100 > 1 = A[2, 1]$, and `consensusOrdering_counterexample` together with `theorem4_unguarded_false` (proved under standard Lean axioms only) establish $\mathrm{MCA}(A)[1, 1] < \mathrm{MCA}(A)[1, 0]$, refuting the unguarded statement.
   - **Repair**: Introducing `IsSliceConsensusOrdered A d γ` (requiring $I_\gamma^{\mathrm{obs}}$ to be nonempty and every slice observed at any $\gamma_l$ to belong to $I_\gamma^{\mathrm{obs}}$) restricts the subtensor normalization product in `main.tex:342` to $I_\gamma^{\mathrm{obs}}$ and makes Theorem 4 (`consensusOrdering`, `consensusOrdering_lastDim`, `consensusOrdering_all_slices`) for $\mathrm{TCA}(A, D - 1)$ and Corollaries 1–3 (`rs3D_unobs_feature_ordering`, `consensusOrdering2D_products`, `consensusOrdering2D_users`, `consensusOrdering3D_products`, `consensusOrdering3D_users`, `consensusOrdering3D_products_all_users`, `consensusOrdering3D_users_all_products`) for $\mathrm{MCA}(A)$ and $\mathrm{TCA}(A, 2)$ hold cleanly, with joint-hypothesis non-vacuity verified in both 2D and 3D (`consensusOrdering_nonvacuous_2D`, `consensusOrdering_nonvacuous_3D`, `recommendation_2D_nonvacuous`, `recommendation_3D_nonvacuous`).
2. **Subtensor Dimension Convention (`main.tex:123,272`)**: As noted under Scope above, `main.tex:123` sentence 1 and `main.tex:272` write "$k$ non-null" in prose, while `main.tex:123` sentence 2, Eq. (132), Theorem 4, Definition 3, Corollaries 1 and 3, and Section 5.2 consistently treat $k$ as the number of free (`none`) modes (`SubtensorIdx I k`).
3. **Positive Subtensor Dimension and Gauge Choice in Theorems 2 and 3 (`main.tex:240–303`)**:
   - In Theorem 2 (`tcaOfScaling_unique_of_isFullySupported`), we make explicit the tacit assumption $0 < k$ (at least one free mode; for $k = 0$ subtensors are singletons, leaving unobserved entries unconstrained).
   - In Theorem 3, scaling-level unit consistency (`tcaOfScaling_unit_consistent`) and LLI invariance (`lliTensor_latentScale`) hold unconditionally without full support, whereas the canonical operator equality `tca_unit_consistent` (`Z *_k tca hA k = tca hZA k`) assumes $0 < k$ and `IsFullySupported A` so the completed tensor is independent of the choice of gauge representative (without full support, `tcaOfScaling` depends on the gauge choice, as shown in `tcaOfScaling_not_unique_without_fullSupport`).

## Module Map

- [`Papers/arxiv_2206_13355.lean`](Papers/arxiv_2206_13355/): root export module re-exporting all submodules below.
- [`Papers/arxiv_2206_13355/Defs.lean`](Papers/arxiv_2206_13355/Defs.lean):
  - `RTensor`, `IsPosOnObs`, `obsIndices`, `unobsIndices`: $D$-dimensional rectangular tensors $A \in \mathbb{R}^{I_1 \times \cdots \times I_D}$ and observed/unobserved index sets (Section 3.1).
  - `SubtensorIdx`, `SubtensorIdx.exists_coords_eq_none`, `memSubtensor`, `subtensorObsIndices`, `containingSubtensors`: partial multi-indices for $k$-dimensional subtensors leaving $k$ modes free and fixing $D - k$ modes (Section 3.1).
  - `latentScale`, `logLatentShift`, `IsLLISolution`, `IsLogLLISolution`, `isLogLLISolution_iff_isLLISolution`, `IsKernelScaling`: multiplicative latent scaling $Z *_k A$, additive log-space shift, Learning Latent Invariance (LLI) equilibrium constraints, log-space equivalence (Eq. (149)), and kernel scalings (Section 3.1–3.3.1).
  - `cornerIdx`, `IsFullySupported`: hypercube-corner neighbors and full-support tensors (`\label{fully-supported-tensor}`, Section 3.3.1).
- [`Papers/arxiv_2206_13355/Algorithm.lean`](Papers/arxiv_2206_13355/Algorithm.lean):
  - `LLIState`, `lliInit`, `lliResidual`, `lliSubtensorStep`, `lliSweep`, `lliIter`, `lliOutput`: iterative LLI coordinate-descent algorithm (`Algorithm 1`, Section 3.2).
  - `IsLogAffineState`, `lliSubtensorStep_sum_zero`, `lliSubtensorStep_energy_drop`, `lliSweep_energy_le`, `lliIter_variance_sum_le`, `lliIter_terminates`, `lliSweep_var_eq_zero_iff_isLLISolution`: log-affine trajectory invariant, $\ell_2$ residual energy monotonicity, guaranteed Step-2 termination for every $\epsilon > 0$, and fixed-point characterization.
  - `tcaOfScaling`, `mcaOfScaling`, `tcaOfScaling_eq_inv_scale_padded`: Tensor and Matrix Completion Algorithms `TCA` and `MCA` (`Algorithm 2`, Section 3.2).
- [`Papers/arxiv_2206_13355/Uniqueness.lean`](Papers/arxiv_2206_13355/Uniqueness.lean):
  - `lliSolution_unique_tensor`, `exists_lliSolution`, `existsUnique_lliSolution_tensor`, `lliSolution_hadamard_kernel`, `isKernelScaling_div_of_isLLISolution`: existence, uniqueness, and Hadamard gauge-kernel characterization of the LLI-normalized tensor $A'$ (`Theorem 1`, `\label{uniquess_A^{re}}`, Section 3.3.1).
  - `lliTensor`, `lliScaling`, `tca`, `mca`, `lliTensor_latentScale`: canonical LLI, TCA, and MCA operators on positive-observed tensors.
  - `tcaOfScaling_unique_of_isFullySupported`, `tca_eq_tcaOfScaling_of_isFullySupported`, `tcaOfScaling_not_unique_without_fullSupport`: uniqueness of $\mathrm{TCA}(A, k)$ for $0 < k$ on fully supported tensors (`Theorem 2`, Section 3.3.1), plus sharpness without full support.
  - `tcaOfScaling_unit_consistent`, `tca_unit_consistent`, `uniqueness_and_unit_consistency_nonvacuous`: unit consistency $Z *_k \mathrm{TCA}(A, k) = \mathrm{TCA}(Z *_k A, k)$ for strictly positive subtensor scalings $Z$ (`Theorem 3`, Section 3.3.2), plus joint-hypothesis non-vacuity witness.
- [`Papers/arxiv_2206_13355/ConsensusOrdering.lean`](Papers/arxiv_2206_13355/ConsensusOrdering.lean):
  - `singleModeSubtensor`, `SliceIdx`, `obsSliceOrdered`, `unobsSliceOrdered`, `IsSliceConsensusOrdered`: $(D - 1)$-dimensional single-mode slices, observed order-preserving slices $I_\gamma^{\mathrm{obs}}$, unobserved slices $I_\gamma^{\mathrm{unobs}}$ (`Definition 2`), and slice-wide consensus support (Section 3.3.3).
  - `consensusOrdering_of_isLLISolution`, `consensusOrdering`, `consensusOrdering_lastDim`, `consensusOrdering_all_slices`: repaired Consensus Ordering theorem for $\mathrm{TCA}(A, D - 1)$ along any mode $d$ and along the last mode (`Theorem 4`, Section 3.3.3).
  - `consensusCounterexampleMatrix`, `consensusOrdering_counterexample`, `theorem4_unguarded_false`: machine-checked $3 \times 3$ counterexample and universal disproof refuting the unguarded consensus-ordering statement.
  - `consensusOrdering_nonvacuous_2D`, `consensusOrdering_nonvacuous_3D`: unconditional 2D and 3D joint-hypothesis non-vacuity witnesses.
- [`Papers/arxiv_2206_13355/Recommendation.lean`](Papers/arxiv_2206_13355/Recommendation.lean):
  - `recScore2D`, `recScore3D`: 2D recommendation lookup $r_{u, p} = A'[u, p]$ and 3D feature-maximized recommendation score $r_{u, p} = \max_f A'[u, f, p]$ (`Definition 3`, Section 4).
  - `rs3D_obs_feature_ordering`, `rs3D_unobs_feature_ordering`, `rs3D_le_recScore`: 3D feature-ranking preservation for $\mathrm{TCA}(A, 2)$ and max-feature projection bound (`Corollary 1`, Section 4).
  - `consensusOrdering2D_products`, `consensusOrdering2D_users`: 2D consensus ordering across products and across users (`Corollary 2`, Section 4).
  - `consensusOrdering3D_products`, `consensusOrdering3D_users`, `consensusOrdering3D_products_all_users`, `consensusOrdering3D_users_all_products`: 3D consensus ordering for $\mathrm{TCA}(A, 2)$ across products and across users (`Corollary 3`, Section 4).
  - `recommendation_2D_nonvacuous`, `recommendation_3D_nonvacuous`: unconditional non-vacuity witnesses for Corollaries 1–3.

## Source & Attribution

- **Title**: *A Simple and Scalable Tensor Completion Algorithm via Latent Invariant Constraint for Recommendation System*
- **Authors / Creators**: Tung Nguyen, Sang T. Truong, Jeffrey Uhlmann
- **Source Preprint**: [`arXiv:2206.13355v1`](https://arxiv.org/abs/2206.13355) (`cs.IR`, submitted 27 June 2022, updated 3 July 2022)
- **Copyright Notice**: Copyright © 2022 Tung Nguyen, Sang T. Truong, Jeffrey Uhlmann
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of the CC BY 4.0 license, the original work and this adapted formalization are provided "as-is" without warranties or representations of any kind.
- **Adaptation & Modification Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from `arXiv:2206.13355v1`. Mathematical statements and proofs from Sections 3–4 were translated into Lean 4, with the slice-consensus refinement for Theorem 4 and Corollaries 1–3 documented under Formalization Notes above.
- **Non-Endorsement**: No endorsement of this formalization by Tung Nguyen, Sang T. Truong, Jeffrey Uhlmann, or arXiv is implied.
