# Optimal Exact Quantum Algorithm for the Promised Element Distinctness Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Guanzhong Li and Lvzhou Li, *Optimal exact quantum algorithm
for the promised element distinctness problem* (`arXiv:2211.05443`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
external axioms.

## Source & Attribution

- **Title**: *Optimal exact quantum algorithm for the promised element distinctness problem*
- **Author(s)**: Guanzhong Li, Lvzhou Li
- **Copyright**: Copyright © 2022 Guanzhong Li, Lvzhou Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.05443 (`arXiv:2211.05443v1`); DOI: https://doi.org/10.1016/j.tcs.2024.114551
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results & 1:1 Correspondence with Source

All declarations live in `namespace Papers.arxiv_2211_05443` and are exported via
`Papers/arxiv_2211_05443.lean`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| **Problem 1** (`problem:at_most_1`, L53–59) | `IsAllDistinct`, `IsUniqueCollidingPair`, `HasUniqueCollision`, `HasAtMostOneCollision`, `PromisedEDOutput`, `IsCorrectOutput`, `promisedEDDecision` | `Defs.lean` |
| **Bitwise-XOR Oracle** (Eq. (2), L113–116) | `BitWord`, `bitEncode`, `xorStep`, `xorStep_apply`, `xorStep_involutive` | `Defs.lean` |
| **Quasi-Johnson Graph & Walk Operators** (§2.1, Eqs. (1), (4)–(8), L101–160) | `QJVertex`, `quasiJohnsonGraph`, `ketA`, `ketB`, `psiZero`, `walkUA`, `walkUB`, `walkStep`, `markOp`, `extUB`, `extMarkOp` | `Defs.lean` |
| **Algorithm 1** (`alg:main_block`, L177–213) | `WalkWork`, `WalkState`, `initWalkState`, `walkReadout`, `alg1Unitaries`, `runValue_alg1Unitaries`, `measureOut_synced_allDistinct`, `measureOut_synced_target` | `Defs.lean`, `AlgorithmSync.lean` |
| **5D Subspace Reduction** (§3.1, Eqs. (14)–(18), L249–321) | `etaClass`, `etaSet`, `card_etaSet`, `etaKet`, `embedH0`, `psiZero5`, `inner_target_psiZero`, `walkUA_embedH0`, `walkUB_embedH0`, `walkStep_embedH0`, `markOp_embedH0` | `SubspaceReduction.lean` |
| **SVD of Discriminant Matrix `D = A† B`** (§3.2, Eqs. (20)–(22), L344–355) | `one_sub_sigmaVal_sq`, `svdW_orthonormal`, `svdV_orthonormal`, `discMat_mulVec_svdV`, `discMat_conjTranspose_mulVec_svdW`, `matA_mulVec_svdW_zero` | `InnerWalkSVD.lean` |
| **Lemma 1** (`lem:inner_effect`, §3.2, Eqs. (19)–(26), L331–399) | `blochRot_pow`, `jordanQ`, `jordanQ_conj_u5`, `u5_pow_eq_phaseRot`, `inner_walk_effect` | `InnerWalk.lean` |
| **Lemma 2** (`thm:inner_exist`, §3.2 & Appendix A, Eqs. (9)–(10), (37)–(42), L406–414, 493–548) | `rParam`, `innerT2`, `exists_inner_angles`, `tendsto_inner_d` | `ParameterExistence.lean` |
| **Lemma 4** (`lem:hx`, Appendix A, L525–531) | `cosRatio`, `strictMonoOn_cosRatio`, `monotoneOn_cosRatio`, `tendsto_cosRatio_zero`, `limit_lt_cosRatio` | `ParameterExistence.lean` |
| **FXR Exact Quantum Search** (§3.3, Eqs. (11)–(13), (27)–(33), L423–458) | `outerIterCount`, `fxr_exact_angles`, `alg1_exact_of_five_le` | `FXRMatrix.lean`, `FXRSearch.lean` |
| **Theorem 1** (`thm:intro`, §1 & §3, L64–66) | `theorem_exact_promised_ed` (exact `O(N^(2/3))` algorithm for all `N ≥ 1`, `M ≥ N`, `M ≤ 2^m`, combining Algorithm 1 for `N ≥ 5` with an exact `N`-query scan for `1 ≤ N ≤ 4`) | `FXRSearch.lean` |
| **Negative-Weight Spectral Adversary Bound** (§3.4, Eqs. (34)–(35), L467–475) | `valueGeneralAdversary`, `one_sub_mul_valueGeneralAdversary_le_boolean`, `valueGeneralAdversary_le_two_mul_exact`, `one_sub_mul_valueGeneralAdversary_le`, `valueGeneralAdversary_mono_embedding` | `ValueSpectralAdversary.lean` |
| **Rosmanis `Ω(N^(2/3))` Adversary Bound** (§3.4, L477–478) | `filtAvg_coordDiff_norm_le`, `sum_swap_diff_norm_sq_le_on_filtSubspace`, `norm_magicOp_le`, `bEntry_collPerm`, `adv_promisedED_ge` (`(1 / 63) N^(2/3) ≤ ADV±(ED_{N, M})` for all `2 ≤ N ≤ M`) | `LowerBoundFiltration.lean`, `LowerBoundOperator.lean`, `LowerBound.lean` |
| **Lemma 3** (`thm:lower`, §3.4, L461–479) | `lemma_lower_bound_decision_bounded`, `lemma_lower_bound_decision_exact`, `lemma_lower_bound_exact` (`(1 / 126) N^(2/3) ≤ T` for all `2 ≤ N ≤ M`) | `LowerBound.lean` |
| **Tight `Θ(N^(2/3))` Optimality** (§1, L93; §4, L483) | `theorem_optimal_promised_ed` | `LowerBound.lean` |

## Upstream Libraries Reused

- **`CslibFrontier`**:
  - `CslibFrontier.Computability.QueryComplexity.Quantum.ValueQuery` (`Cslib.Quantum.ValueState`,
    `Cslib.Quantum.valueOracle`, `Cslib.Quantum.runValue`, `Cslib.Quantum.measureProb`,
    `Cslib.Quantum.measureOut`)
  - `CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary` (`querySlice`,
    `inner_eq_sum_inner_querySlice`, `sum_sq_norm_querySlice`,
    `inner_querySlice_valueOracle_of_eq`)
  - `CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm` (`Matrix.toEuclideanCLM`,
    `Matrix.inner_toEuclideanCLM`, `Matrix.opNorm_toEuclideanCLM_le_of_inner`,
    `Matrix.abs_inner_toEuclideanCLM_le_opNorm`, `Matrix.l2_opNorm_toEuclideanCLM`)
  - `CslibFrontier.Foundations.Quantum.Measurement.Overlap`,
    `CslibFrontier.Foundations.Quantum.Measurement.Restrict`
- **`TauCeti`**:
  - `TauCeti.LinearAlgebra.Matrix.Pauli` (`TauCeti.Pauli.sigmaX`, `sigmaY`, `sigmaZ`,
    `sigmaX_mul_sigmaY`, `sigmaY_mul_sigmaZ`, `sigmaZ_mul_sigmaX`)
- **`Mathlib`**:
  - `SimpleGraph`, `EuclideanSpace`, `LinearIsometryEquiv`, `Submodule.starProjection`,
    `LinearMap.IsSymmetric.eigenvectorBasis`, `Matrix.hadamard`, `Equiv.Perm`, `Equiv.swap`,
    `PMF.pure`, real analysis (`intermediate_value_Icc`, `Real.rpow`, `Real.arcsin`, `Filter.Tendsto`).

## Non-Vacuity & Edge-Case Coverage

- `Papers.arxiv_2211_05443.nonvacuity_promised_ed_five` (`FXRSearch.lean`) exhibits explicit
  all-distinct (`id`) and unique-collision (`![1, 2, 1, 3, 4]`) inputs on the non-degenerate
  intended-domain instance `N = 5, M = 5, m = 3` satisfying every hypothesis of Algorithm 1 and
  Theorem 1.
- Small input sizes are handled cleanly without vacuity: `theorem_exact_promised_ed` covers all
  `N ≥ 1` (using Algorithm 1 for `N ≥ 5` and an exact `N`-query scan for `1 ≤ N ≤ 4`), while
  `adv_promisedED_ge` and `lemma_lower_bound_exact` cover all `N ≥ 2, M ≥ N` (using the
  partial-bijection filtration adversary matrix for `N ≥ 4` and an explicit 1-entry adversary
  matrix for `N ∈ {2, 3}`; for `N = 1`, every string is vacuously all-distinct and requires `0`
  queries).

## Build & Verification

```bash
lake build
lake exe module-system Papers.arxiv_2211_05443
lake exe axioms --module Papers.arxiv_2211_05443
lake exe runLinter --no-build
```
