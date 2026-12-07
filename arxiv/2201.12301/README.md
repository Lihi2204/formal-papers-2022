# Formalization of `arXiv:2201.12301`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the algorithm of best approximation by low rank matrices in the Chebyshev norm*
- **Author(s)**: Stanislav Morozov, Nikolai Zamarashkin, Eugene Tyrtyshnikov
- **Copyright**: Copyright © 2022 Stanislav Morozov, Nikolai Zamarashkin, Eugene Tyrtyshnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.12301 (`arXiv:2201.12301v1`, submitted 2022-01-28, matching `SOURCE_LICENSE.txt`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, lemmas, propositions, theorems, and algorithms in Sections 1–5 of `main.tex` (`arXiv:2201.12301v1`) are formalized in Lean 4 inside `namespace Papers.arxiv_2201_12301` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. Section 6 of the preprint reports C++ numerical experiments and fitted empirical curves (with Figures 1–3), and Section 7 is the narrative conclusion. Mathematical discrepancies, boundary cases, and implicit non-degeneracy hypotheses discovered during formalization—most notably an invalid intermediate inequality in the proof of Theorem 12 (generalized Remez algorithm) and a universal quantifier overclaim in Section 5.1—are documented with compiling Lean counterexamples and repaired formulations in [Formalization Notes](#formalization-notes).

## Canonical Shared Carriers

The formalization operates directly on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- `Matrix m n 𝕜` (`[RCLike 𝕜]`) with `Matrix.Norms.Elementwise` (`‖A‖ = max_{i,j} ‖A i j‖`) and `Pi.normedAddCommGroup` (`‖a‖ = max_i ‖a i‖`)
- `Matrix.spectralNorm` (`PaperLib.Analysis.Matrix.SingularSubspacePerturbation`) and `Matrix.matrixFrobNorm` (`PaperLib.Analysis.Matrix.LowRankTangent`)
- `Matrix.rank_le_iff_exists_eq_mul` (`TauCeti.LinearAlgebra.Matrix.Rank`) and `Matrix.isClosed_setOfPred_rank_le` (`TauCeti.LinearAlgebra.Matrix.Rank.Closed`)
- `ProbabilityTheory.jlGaussianMatrixMeasure` and `gaussianProjectionLinearMap` (`PaperLib.Probability.Concentration.JohnsonLindenstrauss`)
- `NormedSpace.metricProjSet` and `Submodule.isProximinal_of_finiteDimensional` (`PaperLib.Analysis.Normed.BestApproximation`)
- `Convex.helly_theorem'` / `Convex.helly_theorem_compact'` (`Mathlib.Analysis.Convex.Radon`) and `eq_pos_convex_span_of_mem_convexHull` (`Mathlib.Analysis.Convex.Caratheodory`)
- `TauCeti.exists_forall_dual_pos_iff` (`TauCeti.Geometry.Convex.Cone.Alternative`)

## Module Structure & Source Correspondence

| Module | Source section (`main.tex`) | Key Lean declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Sec. 1, 3, 4 (Definitions 1–2, sublevel/extremal sets) | `lowRankChebError`, `matrixApproxError`, `chebApproxError`, `IsBestCoeff`, `exists_isBestCoeff`, `IsChebyshevSystem`, `subsetChebError`, `kSubsetChebError`, `IsCharacteristicSet`, `sublevelAt`, `sublevelSet`, `extremalResidualSet` |
| `Townsend.lean` | Sec. 2, Theorem 1 (Udell–Townsend rank bound) | `townsend_rank_bound_exists`, `townsend_theorem` |
| `ChebyshevHaar.lean` | Sec. 3.1 (Theorem 2: Haar, Statement 2: extremal points, Theorem 3: Nikolsky continuity) | `IsChebyshevSystem.card_extremalResidualSet_ge`, `optimal_solution_has_equal_elements`, `IsChebyshevSystem.unique_isBestCoeff`, `haar_uniqueness_iff`, `bestCoeff`, `isOpen_isChebyshevSystem`, `nikolsky_continuity`, `nikolsky_continuity_bestCoeff` |
| `CharacteristicSets.lean` | Sec. 3.2 (Lemma 1: sublevel sets, Theorem 4: Helly, Theorem 5: Shnirelman, Theorem 6: characteristic set cardinality) | `existance_lemma_matrix`, `isCompact_sublevelSet_univ`, `helly_closed_convex_bounded`, `schnirelman_matrix`, `exists_characteristicSet`, `IsCharacteristicSet.card_ge_of_chebyshev`, `IsCharacteristicSet.card_eq_of_real_chebyshev`, `exists_characteristicSet_chebyshev_real` |
| `Equidistant.lean` | Sec. 3.3 (Def. 3, Theorems 7–8: Dzyadyk equidistant points) | `IsEquidistantPoint`, `IsBestEquidistantPoint`, `deletedRowMatrix`, `deletedRowDet`, `deletedRowSol`, `augMatrix`, `full_equidistant_part1`, `full_equidistant_part2`, `full_equidistant_part3`, `best_equidistant_solution`, `chebApproxError_eq_abs_det_div_sum_of_exists_det_ne_zero` |
| `Optimality.lean` | Sec. 3.4 (Theorem 9: Kolmogorov, Lemma 2 + Note 1: Farkas/Gordan, Theorem 10 + Notes 2–3: Remez) | `kolmogorov_criterion`, `kolmogorov_criterion_inf'`, `complex_farkas_alternative`, `real_farkas_alternative`, `remez_criterion`, `remez_criterion_real_sign`, `remez_caratheodory_support`, `subsetChebError_eq_of_remez_on_subset` |
| `RemezMatrix.lean` | Sec. 4.1–4.3 (Theorem 11: combinatorial formula, Lemma 3: alternating signs, Theorem 12: generalized Remez algorithm) | `submatrixRatio`, `exists_submatrixRatio_eq_chebApproxError`, `chebApproxError_eq_sSup_submatrixRatio`, `solution_formula`, `residual_alternating_signs`, `remezNextSubset`, `remezNextSubset_strict_mono`, `generalizedRemez`, `generalized_remez`, `errata_remez_proof_eps_gt_delta1`, `remezMatrix_intended_domain_nonvacuous` |
| `RankApprox.lean` | Sec. 2 (Statement 1: rank-1 necessary condition), Sec. 5.1–5.2 (low-rank existence, alternance, alternating method) | `exists_bestLowRankApprox`, `simple_necessary_condition`, `exists_row_alternance_of_global_opt`, `exists_col_alternance_of_global_opt`, `exists_row_col_alternance_of_global_opt`, `errata_sec5_universal_row_optimality_false`, `alternatingStepRight`, `alternatingStepLeft`, `alternatingSeq`, `alternatingSeq_antitone`, `alternatingSeq_tendsto`, `rankApprox_intended_domain_nonvacuous` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2201_12301
```

## Formalization Notes

All items below concern `main.tex` (`arXiv:2201.12301v1`, submitted 2022-01-28). Every Lean counterexample is compiled and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Substantive Statement / Proof Discrepancies (with Compiled Counterexamples)

### 1.1 Proof of Theorem 12 (Generalized Remez Algorithm, `main.tex:939–941`): False Intermediate Inequality `ε ≤ δ₁`

- **Source passage**: In the proof of Theorem 12, the paper defines `δ` as the optimal Chebyshev error on the current `(r + 1)`-element set `I_t`, `ε` as the residual magnitude of that solution at the newly selected index `j_t ∉ I_t`, and `δ₁` as the optimal error on the new `(r + 1)`-element set `Î_t ⊂ I_t ∪ {j_t}`. Line 941 asserts `δ < ε ≤ δ₁`.
- **Discrepancy**: While the conclusion `δ < δ₁` is true, the intermediate inequality `ε ≤ δ₁` is false in general. Because the optimal residual of `I_t` at `j_t` is not constrained when approximating `I_t ∪ {j_t}`, `ε` can strictly exceed `δ₁` (and in fact strictly exceed the global Chebyshev error on the entire matrix).
- **Compiled counterexample**: `Papers.arxiv_2201_12301.errata_remez_proof_eps_gt_delta1` in [`RemezMatrix.lean`](Papers/arxiv_2201_12301/RemezMatrix.lean) constructs `V = Matrix.of ![![1], ![1], ![1]] : Matrix (Fin 3) (Fin 1) ℝ`, `a = ![0, 2, 10]`, and `I = {0, 1}`, proving:
  - `IsChebyshevSystem V`,
  - `subsetChebError V a I = 1` (`δ = 1`) with `u = ![1]`,
  - maximal residual at `j_t = 2` has `ε = ‖a 2 - (V *ᵥ u) 2‖ = 9`,
  - the characteristic set `I' = {0, 2}` has `subsetChebError V a I' = 5` (`δ₁ = 5 = chebApproxError V a`), so `1 < 5` holds while `9 ≤ 5` is false.
- **Formalization repair**: `remezNextSubset_strict_mono` (`RemezMatrix.lean`) proves `δ < subsetChebError V a (insert jStar I)` directly via Haar uniqueness (`IsChebyshevSystem.unique_isBestCoeff`) on `I_t` rather than bounding `ε ≤ δ₁`, then applies `exists_characteristicSet_chebyshev_real` on `insert jStar I` to obtain `Î_t` with `δ < subsetChebError V a Î_t`.

### 1.2 Section 5.1 (`main.tex:973–980`): Universal Row/Column Optimality and Alternance Overclaim

- **Source passage**: Lines 973–980 state that if `(Û, V̂)` is a global rank-`r` optimum and `(i, j)` attains `‖A - Û V̂ᵀ‖`, then row `û^i` is an optimal solution to the `i`-th row subproblem `min_u ‖a^i - u V̂ᵀ‖_∞`, and conclude that in *every* row and *every* column containing a maximal-error entry, `r + 1` entries attain the global error with alternating determinant-weighted signs.
- **Discrepancy**: A globally optimal `(Û, V̂)` need not be row-wise optimal in every row containing a maximal-error entry (nor exhibit `r + 1` extremal entries with alternating signs in that row); only **at least one** maximal-error row (and **at least one** maximal-error column) is guaranteed to solve its subproblem and exhibit alternance.
- **Compiled counterexample**: `Papers.arxiv_2201_12301.errata_sec5_universal_row_optimality_false` in [`RankApprox.lean`](Papers/arxiv_2201_12301/RankApprox.lean) constructs `A = Matrix.diagonal ![(1 : ℝ), 1, 1 / 2]`, `U = Matrix.of ![![1], ![1], ![1]]`, `V = Matrix.of ![![1 / 2], ![1 / 2], ![1 / 2]]`, proving:
  - `(U, V)` is globally optimal (`‖A - U * Vᵀ‖ = lowRankChebError A 1 = 1 / 2`), and both `U` and `V` are Chebyshev systems,
  - row `2` attains the global error `1 / 2` at `(2, 0)` and `(2, 1)`,
  - yet `¬ IsBestCoeff V (A 2) (U 2)` (`chebApproxError V (A 2) = 1 / 4 < 1 / 2`, witnessed by `u' = ![1 / 2]`), and the two extremal residuals on row `2` have the same sign (`-1 / 2`, so their determinant-weighted product is strictly positive).
- **Formalization repair**: `exists_row_alternance_of_global_opt`, `exists_col_alternance_of_global_opt`, and `exists_row_col_alternance_of_global_opt` (`RankApprox.lean`) establish optimality and `r + 1`-point determinant-weighted sign alternance for **some** row `i₀` and **some** column `j₀` (using `matrixApproxError_eq_sup`), which suffices for Section 5.1.

### 2. Minor Hypothesis, Index, and Notation Formalization Notes

- **Section 2, Statement 1 (rank-1 necessary condition, `main.tex:254–263`, citing Daugavet 1971)**: Assumes non-exact-fit (`A - u vᵀ ≠ 0`, hypothesis `hR`); in the degenerate exact-fit case `rank A ≤ 1` (`A = u vᵀ`, `R = 0`), every residual entry vanishes so strict sign inequalities `< 0` fail vacuously (`errata_simple_necessary_condition_zero_residual` in [`RankApprox.lean`](Papers/arxiv_2201_12301/RankApprox.lean)). Formalized with explicit `hR` in `simple_necessary_condition` (`RankApprox.lean`).
- **Section 2, Theorem 1 (Udell–Townsend rank bound, `main.tex:225–235`, citing Udell–Townsend 2019)**: Source assumes `m ≥ n`; `townsend_rank_bound_exists` and `townsend_theorem` (`Townsend.lean`) drop this unused restriction since the JL row-norm pruning argument only depends on `n`.
- **Section 3.1, Theorems 2–3 (Haar and Nikolsky theorems, `main.tex:304–326`)**: Source writes `n > r` (using `n` for row count and `r` for column count) and omits the vacuous `r = 0` or `n = r` boundary clarifications; formalized with `Fintype.card n < Fintype.card m` in `haar_uniqueness_iff`, `optimal_solution_has_equal_elements`, and `nikolsky_continuity` (`ChebyshevHaar.lean`), plus `haar_uniqueness_iff_of_le` for `≤`.
- **Section 3.3, Theorems 7 and 8 (Dzyadyk equidistant points, `main.tex:490–537`, citing Dzyadyk 1974)**: Line 500 writes `n + 1` instead of `r + 1`, and the formulas divide by `D_j = det \widehat{V}_j` and `|(v^j, \widehat{u}^j) - a_j|`, implicitly requiring `D_j ≠ 0` for all `j`; formalized with explicit `∀ j, deletedRowDet V j ≠ 0` in `full_equidistant_part1/2/3` and `best_equidistant_solution` (`Equidistant.lean`). For the error formula in Section 4, `chebApproxError_eq_abs_det_div_sum_of_exists_det_ne_zero` weakens this to `∃ j, deletedRowDet V j ≠ 0`.
- **Section 3.4, Kolmogorov (Theorem 9), Farkas (Lemma 2), and Remez (Theorem 10) proofs (`main.tex:564, 632, 647, 661, 693, 697, 703, 707`)**: Line 564 writes `\lambda = \max\{c / M^2, h / (2M)\}` instead of `\min` (and leaves `h` undefined when `E = \{1, \dots, n\}`); lines 632, 647, and 661 omit exponent `2` on `v` or write `m` for `n`; lines 693, 697, 703, and 707 write `\sum_{j \in E}` instead of `\sum_{j=1}^r`. All proofs are formalized cleanly in `Optimality.lean`.
- **Section 4.1, Theorem 11 (combinatorial solution formula, `main.tex:752–776`)**: Source omits `LinearIndependent ℝ V.col` (used implicitly in its proof at line 765 via Theorem 5 and Lemma 1) and `r + 1 ≤ n` (`r + 1 ≤ Fintype.card m`). Linear independence of columns is strictly necessary: when `V` has linearly dependent columns (for example `V = Matrix.of ![![1, 0], ![1, 0], ![1, 0]] : Matrix (Fin 3) (Fin 2) ℝ` and `a = ![0, 1, 2]`), every `(r + 1) × (r + 1)` augmented determinant and `r × r` minor vanishes so every submatrix ratio evaluates to `0 / 0 = 0`, whereas `chebApproxError V a = 1 > 0`; `r + 1 ≤ Fintype.card m` guarantees the `(r + 1)`-row submatrix family is nonempty. Formalized with both hypotheses in `exists_submatrixRatio_eq_chebApproxError`, `chebApproxError_eq_sSup_submatrixRatio_ne_zero`, `chebApproxError_eq_sSup_submatrixRatio`, and `solution_formula` (`RemezMatrix.lean`).
- **Section 4.2, Lemma 3 (alternating signs of residuals, `main.tex:787–905`)**: Writes `n + 1` instead of `r + 1` in the residual-determinant sequence (line 792) and proof; strict `< 0` alternation also requires `a ∉ approxSubspace V` (so `C ≠ 0`) and `∀ j, deletedRowDet V j ≠ 0`. Formalized accurately in `residual_alternating_signs` (`RemezMatrix.lean`).
- **Section 5.2, Alternating method (`main.tex:987`)**: Assumes iterates stay Chebyshev; monotone nonincreasing convergence (`alternatingSeq_antitone`, `alternatingSeq_tendsto` in `RankApprox.lean`) holds unconditionally via `exists_bestMatrixApprox`.
