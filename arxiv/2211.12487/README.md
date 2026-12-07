# An Incremental Tensor Train Decomposition Algorithm (`arXiv:2211.12487`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor statement clarifications encountered while formalizing
`main.tex` (*"An Incremental Tensor Train Decomposition Algorithm"*,
`arXiv:2211.12487`). Neither affects Theorem 3.1, Corollary 3.2, Theorem 3.3, or the prior-stream
preservation properties of `TT-ICE` and `TT-ICE*`.

---

### 1. Inequality vs. Equality in the Residual Truncated SVD (Section 3.1, Eq. (15))

- **Source location**: `main.tex`, Section 3.1, Eq. (15) (`arXiv:2211.12487`):
  $$
    R_i^k = U_{R_i}^k \Sigma_{R_i}^k V_{R_i}^k + E_i^k = U_{R_i}^k V_{R_i}^* + E_i^k,
    \qquad \lVert E_i^k \rVert_F = \epsilon_i.
  $$
- **Mathematical note**: Because a truncated singular value decomposition chooses an integer rank
  $r \in \mathbb{N}$ by discarding singular values tail-wise, the Frobenius norm
  $\lVert E_i^k \rVert_F$ of the discarded tail takes values in the finite discrete set
  $\{\sqrt{\sum_{j > r} \sigma_j(R_i^k)^2} : r \in \mathbb{N}\}$ and therefore satisfies the
  upper bound $\lVert E_i^k \rVert_F \le \epsilon_i$ (as used in the proof of Theorem 3.1 at
  Eq. (25) and Eq. (34)) rather than exact equality $\lVert E_i^k \rVert_F = \epsilon_i$ for
  general tolerances $\epsilon_i > 0$.
- **Lean counterexample**: `Papers.arxiv_2211_12487.errata_svdfirst_equality_counterexample`
  (`Papers/arxiv_2211_12487/Counterexamples.lean`) constructs a left-orthogonal rank-1 accumulation
  `A : AccumTT 2 (fun _ ↦ 2)`, a nonzero `2`-observation batch `Y : BatchTensor (fun _ ↦ 2) 2`,
  and positive tolerance `eps = 1 / 2` whose mode-1 orthogonal residual `R₁` is nonzero with
  `‖R₁‖_F = 1` and `R₁.rank ≤ 1`, so `‖R₁ - R₁.truncatedSVD r‖_F ∈ {0, 1}` for every `r : ℕ` and
  `∀ r : ℕ, ‖R₁ - R₁.truncatedSVD r‖_F ≠ eps`.
- **Amended Lean statement**: `Papers.arxiv_2211_12487.ResidualSVD`,
  `Papers.arxiv_2211_12487.exists_residualSVD_minimal`, and
  `Papers.arxiv_2211_12487.residualSVD` (`Papers/arxiv_2211_12487/ResidualSVD.lean`) formalize the
  minimal truncation rank `r` satisfying `‖R - U * V‖_F ≤ eps`, from which Theorem 3.1
  (`ttIce_error_bound`) and Corollary 3.2 (`ttIce_relative_error_bound`) follow without change.

---

### 2. Mode-1 Truncation Threshold in the Section 3.3 Skip-Update Discussion

- **Source location**: `main.tex`, Section 3.3 (*"Skip updating the first $d$ TT-cores"*),
  Eq. (46) (`arXiv:2211.12487`):
  after defining the batch relative projection error
  $\varepsilon_{k+1} = \lVert \mathcal{Y}^{k+1} - \tilde{\mathcal{Y}}^{k+1} \rVert_F /
  \lVert \mathcal{Y}^{k+1} \rVert_F$ in Eq. (46), the prose remarks:
  *"If $\varepsilon_{k+1} \le \varepsilon_{des}$, then the first $d$ TT-cores of
  $\mathcal{X}_k$ can represent $\mathcal{Y}^{k+1}$ sufficiently accurately and do not need
  updates to meet the desired accuracy. As a result, the error-truncated SVD in Line 13 of
  Algorithm 1 returns empty matrices and TT-ICE will return the first $d$ TT-cores without an
  update."*
- **Mathematical note**: Appending the projected latent representation directly to the $(d+1)$-th
  core (Eq. (47)) whenever $\varepsilon_{k+1} \le \varepsilon_{des}$ indeed achieves relative
  reconstruction error at most $\varepsilon_{des}$ without modifying the first $d$ spatial cores.
  However, in Algorithm 1 (`TT-ICE`) run with the Corollary 3.2 uniform per-mode tolerances
  $\epsilon_i = (\varepsilon_{des} / \sqrt{d}) \lVert \mathcal{Y}^{k+1} \rVert_F$, the first
  mode's orthogonal residual $R_1^k = (I - U_1^k U_1^{k\mathsf{T}}) Y_1$ is truncated at threshold
  $\epsilon_1 = (\varepsilon_{des} / \sqrt{d}) \lVert \mathcal{Y}^{k+1} \rVert_F$. When
  $d \ge 2$ and the projection residual is supported in the orthogonal complement of $U_1^k$,
  $\lVert R_1^k \rVert_F$ can equal $\lVert \mathcal{Y}^{k+1} - \tilde{\mathcal{Y}}^{k+1} \rVert_F =
  \varepsilon_{des} \lVert \mathcal{Y}^{k+1} \rVert_F > \epsilon_1$, so the error-truncated SVD at
  mode $1$ returns a positive rank increment rather than an empty matrix.
- **Lean counterexample**:
  `Papers.arxiv_2211_12487.errata_skip_first_mode_not_guaranteed_counterexample`
  (`Papers/arxiv_2211_12487/Counterexamples.lean`) constructs a rank-1 left-orthogonal accumulation
  `A : AccumTT 2 (fun _ ↦ 2)` (`A.numObs = 1`), a nonzero batch `Y : BatchTensor (fun _ ↦ 2) 2` of
  norm `batchFrobNorm Y = 5` with `batchFrobNorm (Y - A.projectApprox Y) = 4`, and target tolerance
  `epsDes = 4 / 5 > 0`, satisfying `batchRelError A Y ≤ epsDes` (`4 / 5 ≤ 4 / 5`), while
  `uniformTolerance Y epsDes 0 = 4 / √2 < 4 = ‖R₁‖_F` and `ttIceUpdate` strictly increases the
  first TT-rank (`A.rank 1 < A'.rank 1`).
- **Amended Lean statements**:
  1. `Papers.arxiv_2211_12487.ttIce_skip_update_of_batchRelError_le`
     (`Papers/arxiv_2211_12487/Heuristics.lean`) proves that whenever
     `batchRelError A Y ≤ epsDes`, direct projection `A.appendProjected Y` (Eq. (47))
     attains relative reconstruction error at most `epsDes` while keeping all `d` spatial cores and
     all prior observations unchanged.
  2. `Papers.arxiv_2211_12487.ttIceUpdate_rank_eq_of_proj_error_le`
     (`Papers/arxiv_2211_12487/TTIceAlg.lean`) and
     `Papers.arxiv_2211_12487.ttIceUpdate_rank_eq_of_batchRelError_le_div_sqrt`
     (`Papers/arxiv_2211_12487/Heuristics.lean`) prove that the strengthened bound
     `∀ p : Fin d, batchFrobNorm (Y - A.projectApprox Y) ≤ eps p` (in particular
     `batchRelError A Y ≤ epsDes / √d` under uniform tolerances) guarantees zero rank growth at
     every spatial mode of Algorithm 1.

## Source & Attribution

- **Title**: *An Incremental Tensor Train Decomposition Algorithm*
- **Author(s)**: Doruk Aksoy, David J. Gorsich, Shravan Veerapaneni, Alex A. Gorodetsky
- **Copyright**: Copyright © 2024 Doruk Aksoy, David J. Gorsich, Shravan Veerapaneni, Alex A. Gorodetsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.12487 (`arXiv:2211.12487v2`); DOI: https://doi.org/10.1137/22m1537734; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, incremental tensor-train compression
algorithms (`TT-ICE` and `TT-ICE*`), Frobenius-norm error analysis, prior-increment preservation
theorems, heuristic acceleration formulas, and quantitative evaluation metrics of `arXiv:2211.12487`
inside `namespace Papers.arxiv_2211_12487` **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture
hypotheses.

- **Formalized mathematical content**: Section 1 (Problem 1.1 streaming accumulation guarantee),
  Section 2.1 (tensor-train representations, unfoldings, left-orthogonality, and Eckart–Young
  truncation bounds), Section 3.1 (Algorithm 1 `TT-ICE`), Section 3.2 (Theorem 3.1, Corollary 3.2,
  and Theorem 3.3), Section 3.3 (core occupancy, observation subselection with relaxed SVD
  tolerance, skip-update criteria, and Algorithm 2 `TT-ICE*`), Section 4.1 (compression ratio and
  relative reconstruction/prediction error metrics), and Section 5 (preservation of previously
  compressed observations under `TT-ICE*`).
- **Empirical sections outside mathematical scope**: Section 4.2 and Appendices A–B report
  empirical wall-clock timing, compression, and visual reconstruction benchmarks on Atari 2600
  gameplay sequences and 3D self-oscillating gel finite-element simulations, as well as empirical
  comparisons against TT-FOA.

## Canonical Shared Carriers

All tensor-train structures, matrix norms, and SVD operations are stated on canonical `Mathlib` and
`PaperLib` carriers:

- `Matrix.frobeniusNorm` (`PaperLib.LinearAlgebra.TensorProduct.OuterProduct`) for tensor and
  matrix Frobenius norms.
- `Matrix.TTPrefixIdx`, `Matrix.TTSuffixIdx`, `Matrix.ttUnfold`, and `Matrix.IsOrthonormalCols`
  (`PaperLib.LinearAlgebra.TensorProduct.TensorTrain`) for mode unfoldings and left-orthogonal
  tensor-train cores.
- `Matrix.canonicalThinSVD` (`PaperLib.Analysis.Matrix.CompactSVD`) and `Matrix.truncatedSVD`
  (`PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`) for ordered thin singular value
  decompositions and Eckart–Young optimal low-rank matrix truncations.
- `TensorTrain.TTDecomposition` and `TensorTrain.storageCount`
  (`PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain`) for canonical `(d + 1)`-core
  tensor-train evaluations (`AccumTT.toTTDecomposition`) and storage-complexity accounting.

## Section-to-Module Mapping

| Source section / item (`main.tex`) | Lean module | Main declarations (`Papers.arxiv_2211_12487`) |
|:--- |:--- |:--- |
| §2.1 Eq. (3) (truncated SVD / Eckart–Young), §3.1 Eqs. (14), (16)–(17) (residual, core expansion, zero-padding), §3.2 left-orthogonality | `TensorBasis.lean` | `ttUnfold_eckart_young`, `appendCols`, `padMatrixRows`, `padCoreRows`, `isOrthonormalCols_appendCols`, `isOrthonormalCols_padCoreRows`, `orthResidual`, `pythagoras_orthCols_add`, `pythagoras_orthCols_sub` |
| §3.1 Algorithm 1 (truncated SVD steps), Eq. (15) | `ResidualSVD.lean` | `ResidualSVD`, `exists_residualSVD_minimal`, `residualSVD`, `exists_residualSVD`, `residualSVD_rank_eq_zero_of_norm_le` |
| §1 Problem 1.1, §2.1 TT cores (Eqs. (2), (7)), §3.1 Eq. (21), §3.3 Eq. (47) | `AccumTT.lean` | `BatchTensor`, `batchToTensor`, `batchFrobNorm`, `concatBatch`, `AccumTT`, `AccumTT.toTTDecomposition`, `AccumTT.projectLatent`, `AccumTT.projectApprox`, `AccumTT.pythagoras_projectApprox`, `AccumTT.appendProjected` |
| §3.1–3.2 left-to-right mode sweep & telescoped residual recurrence (Eqs. (24)–(34)) | `TTIcePass.lean` | `BatchSuffixIdx`, `ttSuffixStepEquiv`, `reshapeStep`, `initBatchMat`, `TtIceSweep`, `ttIcePassBase`, `ttIcePassStep`, `ttIcePass` |
| §3.1 Algorithm 1 (`TT-ICE`) | `TTIceAlg.lean` | `ttIceLastNew`, `ttIceUpdate`, `ttIceUpdate_coreU_orth`, `ttIceUpdate_slice_castAdd`, `ttIceUpdate_extractOld`, `ttIceUpdate_extractNew_error_sq_le`, `ttIceUpdate_rank_eq_of_proj_error_le`, `ttIceZeroInit`, `ttIceStream` |
| §1 Problem 1.1, §3.2 Theorem 3.1, Corollary 3.2, Theorem 3.3, §4.1 Eqs. (48)–(49) | `Analysis.lean` | `ttIce_error_bound`, `uniformTolerance`, `ttIce_relative_error_bound`, `ttIce_relative_error_div`, `ttIce_maintain_error_bound`, `ttIce_maintain_obs_error_bound`, `ttIce_accum_error_sq_le`, `ttIceUniformStream`, `ttIceUniformStream_extract_error_le`, `ttIceUniformStream_accum_error_le`, `ttIceUniformStream_toTTDecomposition_error_le`, `compressionRatio`, `relativeReconError`, `relativePredError`, `exists_nondegenerate_ttIceUpdate` |
| §3.3 Eqs. (41)–(46) (core occupancy, observation subselection, relaxed tolerances, batch relative error) | `Heuristics.lean` | `coreOccupancy`, `obsRelErrors`, `meanObsRelError`, `batchRelError`, `batchRelError_eq_sqrt_sum`, `selectedSet`, `discardedSet`, `subselectBatch`, `relaxedTol`, `relaxedTol_sq_budget`, `relaxedTolApprox`, `ttIce_skip_update_of_batchRelError_le`, `ttIceUpdate_rank_eq_of_batchRelError_le_div_sqrt` |
| §3.3 Algorithm 2 (`TT-ICE*`) & §5 `TT-ICE*` stream preservation | `TTIceStar.lean` | `TtIceStarSweep`, `ttIceStarPass`, `ttIceStarCores`, `ttIceStarUpdate`, `ttIceStarUpdate_coreU_orth`, `ttIceStarUpdate_of_meanObsRelError_le`, `ttIceStarUpdate_extractOld`, `ttIceStarUpdate_extractNew`, `ttIceStarUpdate_maintain_error_bound`, `ttIceStarUpdate_maintain_obs_error_bound`, `exists_nondegenerate_ttIceStarUpdate` |
| Statement clarifications ([Formalization Notes](#formalization-notes)) | `Counterexamples.lean` | `errata_svdfirst_equality_counterexample`, `errata_skip_first_mode_not_guaranteed_counterexample` |

## Formalization Context

See [Formalization Notes](#formalization-notes) for two minor statement clarifications (the discrete
rank-truncation inequality $\le \epsilon_i$ in Section 3.1, Eq. (15) and the $d \ge 2$ mode-1
threshold comparison in the Section 3.3 skip-update discussion), each accompanied by a compiling
`2 × 2 × 2` counterexample in `Counterexamples.lean` and sharp positive theorems in
`ResidualSVD.lean`, `TTIceAlg.lean`, and `Heuristics.lean`.
