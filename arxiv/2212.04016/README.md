# Quantum-Inspired Approximations to Constraint Satisfaction Problems (`arXiv:2212.04016`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical theory, Boolean Fourier identities,
orthogonal-projection approximation analysis, and solver algorithms (`AmplificationSAT`,
`MeasureBias`, `ClauseNeighbors`) in S. Andrew Lanham, *Quantum-Inspired Approximations to
Constraint Satisfaction Problems* (`arXiv:2212.04016`).

All definitions, theorems, and algorithmic invariants are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`. The empirical
SATLIB benchmark plots and timing comparisons in Section 4.1 (`sec:res_num`, Figures 2–5) and
the open discussion in Section 4.2 (`sec:future`) are experimental evaluations outside the scope
of formal proof.

## Source & Attribution

- **Title**: *Quantum-Inspired Approximations to Constraint Satisfaction Problems*
- **Author(s)**: S. Andrew Lanham
- **Copyright**: Copyright © 2022 S. Andrew Lanham (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.04016 (`arXiv:2212.04016v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- `CslibFrontier.Foundations.BooleanAnalysis.Fourier` (`Cslib.BitString.chi`,
  `Cslib.BitString.fourierCoeff`, `Cslib.BitString.sum_fourierCoeff_mul_chi`,
  `Cslib.BitString.expect_mul_eq_sum_fourierCoeff_mul`,
  `Cslib.BitString.expect_sq_eq_sum_fourierCoeff_sq`)
- `CslibFrontier.Foundations.BooleanAnalysis.Fibers` (`Cslib.BitString.uniformMass`,
  `Cslib.BitString.sum_uniformMass`)
- `CslibFrontier.Foundations.Data.BitString.Sign` (`Cslib.BitString.signVal`) and
  `CslibFrontier.Foundations.Data.BitString.Flip` (`Cslib.BitString.flipOn`)
- `CslibFrontier.Logics.Propositional.CNF` (`Cslib.Logic.PL.Literal`, `Cslib.Logic.PL.Clause`,
  `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.Clause.eval`, `Cslib.Logic.PL.CNF.eval`,
  `Cslib.Logic.PL.CNF.Satisfiable`)
- `Mathlib.Analysis.InnerProductSpace.PiL2` (`EuclideanSpace`),
  `Mathlib.Analysis.InnerProductSpace.GramMatrix` (`Matrix.gram`),
  `Mathlib.Analysis.InnerProductSpace.Projection.Basic` (`Submodule.starProjection`), and
  `Mathlib.LinearAlgebra.Matrix.PosDef` (`Matrix.PosDef`)

## Modules

- [`Papers/arxiv_2212_04016/Defs.lean`](Papers/arxiv_2212_04016/Defs.lean): spin-to-truth bridge (`truthOfSpin`,
  `spinOfTruth`), proper `k`-CNF predicates (`IsSimpleClause`, `IsProperKClause`,
  `IsProperKCNF`), clause complement indicator `clauseIndicator`, oracle function `oracleFn`,
  uniform distribution `oraclePMF`, Hadamard products, column families (`firstOrderCols`,
  `pairOrderCols`), bit conditioning (`condBit`), bias functionals (`bias1`, `bias2Norm`,
  `bias2Eucl`), and `SolverResult`.
- [`Papers/arxiv_2212_04016/FourierIndicators.lean`](Papers/arxiv_2212_04016/FourierIndicators.lean): Section 2 Boolean
  Fourier identities, exact `k_m` indicator and `2^k`-sparsity, oracle distribution and
  modularity, orthogonality to `ω`, Fourier formulas for `β_i`, `B_{2,i}`, and bit conditioning,
  XOR-convolution of Hadamard products, `2^{kv}` sparsity bound, and the `main.tex:162`
  counterexample.
- [`Papers/arxiv_2212_04016/ProjectionApprox.lean`](Papers/arxiv_2212_04016/ProjectionApprox.lean): Section 3 Plancherel
  Gram matrix, equivalence of `A (Aᵀ A)⁻¹ Aᵀ ω` with `Submodule.starProjection`, least-squares
  `ℓ₂` optimality, maximal inner-product overlap, `Aᵀ ω_pmf = [1, 0, …, 0]ᵀ`, weighted expansion
  and `1 + M 2^k` Fourier sparsity bound, unit-RHS and Plancherel scale proportionality,
  rank-independent basis equivalence, monotone error reduction under column refinement, exact
  full-order convergence, and a 3-SAT non-vacuity witness.
- [`Papers/arxiv_2212_04016/Solver.lean`](Papers/arxiv_2212_04016/Solver.lean): Section 4 formalization of Algorithms 1–3
  (`AmplificationSAT`, `MeasureBias`, `ClauseNeighbors`), positive-scale invariance and exact
  oracle recovery of `MeasureBias`, the Algorithm 2 line 219 vs line 234 witness, monotone error
  reduction across refinement steps, solver soundness, `SolverResult.timeout` guarantees,
  `oraclePMF` vs `oracleFn` trajectory equivalence, and an end-to-end 3-SAT witness.

## Source Correspondence (`main.tex`, `arXiv:2212.04016`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2212_04016` |
| :--- | :--- |
| §2 Eq. (1) Plancherel (`main.tex:76-78`) | `plancherel_sum`, `parseval_sum` |
| §2 Eq. (2) `eq:inv_ind` (`main.tex:82-88`) | `clauseIndicator`, `clauseIndicator_eq_ite`, `fourierCoeff_clauseIndicator`, `card_fourierSupport_clauseIndicator` |
| §2 Eq. (3) Oracle `ω` & uniform PMF (`main.tex:90-94`) | `oracleFn`, `oracleFn_eq_ite`, `sum_oracleFn_eq_card_solutionSet`, `oraclePMF_eq_uniformMass`, `sum_oraclePMF_eq_one` |
| §2.1 Eq. (4) `eq:modular` (`main.tex:98-101`) | `modularity_of_sat` |
| §2.2 Eqs. (5)–(6) `eq:bias1` (`main.tex:109-117`) | `bias1`, `bias1_eq_sum_singleBit`, `bias1_eq_pow_mul_fourierCoeff` |
| §2.2 Eq. (7) `eq:ell2bias` & Parseval (`main.tex:121-125`) | `bias2Norm`, `bias2Eucl`, `bias2Norm_eq_sum_fourierCoeff_sq`, `bias2Norm_eq_four_sum_fourierCoeff`, `bias2Eucl_eq_pow_mul_bias2Norm` |
| §3 Eq. (8) `eq:approximation` (`main.tex:134-138, 164`) | `matrixApprox`, `colProj`, `matrixApprox_eq_colProj`, `colProj_best_l2_approx`, `matrixApprox_best_l2_approx`, `colProj_max_overlap` |
| §3 Eqs. (9)–(10) Orthogonality & `Aᵀ ω` (`main.tex:144-152`) | `sum_clauseIndicator_mul_oracleFn`, `sum_clauseProd_mul_oracleFn`, `firstOrderMatrix_transpose_mulVec_oracleFn`, `firstOrderMatrix_transpose_mulVec_oraclePMF`, `pairOrderMatrix_transpose_mulVec_oraclePMF` |
| §3 Plancherel Gram & Eq. (11) `eq:best_approx` (`main.tex:154-159`) | `plancherelGram`, `gram_eq_pow_mul_plancherelGram`, `plancherelGram_eq_sum_inter`, `firstOrder_matrixApprox_eq_sum`, `fourierCoeff_firstOrder_matrixApprox`, `bias1_firstOrder_matrixApprox`, `card_fourierSupport_firstOrder_matrixApprox_le`, `firstOrder_unitRHSApprox_eq_smul`, `pairOrder_unitRHSApprox_eq_smul`, `unitRHSApprox_eq_colProj_of_basis`, `plancherelUnitRHSApprox_eq_pow_smul` |
| §3 Higher-order Hadamard products & convergence (`main.tex:162-164`) | `fourierCoeff_hadamardProd`, `card_fourierSupport_clauseProd_le`, `hadamard_fourierCoeff_ne_pointwise_mul`, `colSubspace_pairOrderCols_mono`, `colProj_error_antitone`, `oracleFn_eq_alternating_sum_clauseProd`, `fullOrder_colProj_eq_oracleFn` |
| §4 Algorithm 2 `MeasureBias` (`main.tex:210-235`) | `argmaxAbs`, `measureBias`, `fourierCoeff_condBit`, `card_fourierSupport_condBit_le`, `measureBias_scale_invariant`, `measureBias_bias2Eucl_eq_bias2Norm`, `measureBias_oracle_satisfies`, `measureBias_pseudocode_max_without_abs_discrepancy` |
| §4 Algorithm 3 `ClauseNeighbors` (`main.tex:237-257`) | `unsatClauses`, `clauseNeighbors`, `unsatClauses_subset_clauseNeighbors`, `mem_clauseNeighbors_iff`, `clauseNeighbors_eq_empty_iff` |
| §4 Algorithm 1 `AmplificationSAT` (`main.tex:166-195, 282`) | `SolverResult`, `refinePairs`, `amplificationSAT`, `amplificationSAT_step_error_antitone`, `amplificationSAT_sound`, `amplificationSAT_unsat_timeout`, `amplificationSAT_timeout_one_round_eq_localSearch`, `amplificationSAT_oraclePMF_eq_oracleFn` |

## Implementation Notes

- **Normalization conventions for `B_{2,i}` and `Aᵀ A` (`main.tex:121-125, 154`)**: Under the
  normalized Boolean-analysis `L²` norm `𝔼[g²]` cited at `main.tex:121`, the Parseval identity
  `B_{2,i}(f) = ∑_S f̂(S | s_i = 1)² - ∑_S f̂(S | s_i = -1)²` at `main.tex:125` holds exactly
  (`bias2Norm_eq_sum_fourierCoeff_sq`). Under the unnormalized Euclidean sum-of-squares norm
  (`bias2Eucl`), a positive scale factor `2^{n-1}` appears (`bias2Eucl_eq_pow_mul_bias2Norm`);
  likewise `Aᵀ A = 2^n G` (`gram_eq_pow_mul_plancherelGram`). Both
  `measureBias_bias2Eucl_eq_bias2Norm` and `plancherelUnitRHSApprox_eq_pow_smul` verify that
  these positive rescalings leave `MeasureBias` unchanged.
- **Rank-independent projection during second-order refinement (`main.tex:137, 182-187`)**: The
  explicit normal-equation formula `A (Aᵀ A)⁻¹ Aᵀ ω` (`matrixApprox`) requires linearly
  independent columns (`LinearIndependent ℝ cols`), where it coincides with `colProj`
  (`matrixApprox_eq_colProj`), and with `unitRHSApprox` on satisfiable proper `k`-CNF formulas
  (`firstOrder_unitRHSApprox_eq_smul`, `pairOrder_unitRHSApprox_eq_smul`). Because forming all
  pairs `(i, j) ∈ U × U` introduces diagonal duplicates `k_i ⊙ k_i = k_i`
  (`clauseIndicator_hadamard_self`), symmetric pairs, and zero columns for conflicting clauses
  (`clauseIndicator_hadamard_eq_zero_of_conflict`), `amplificationSAT` uses the rank-independent
  orthogonal projection `colProj` onto the column span (`Submodule.starProjection`), which agrees
  with `unitRHSApprox` on any linearly independent basis of the column space
  (`unitRHSApprox_eq_colProj_of_basis`) while preserving monotone `ℓ₂`-error reduction
  unconditionally.

## Formalization Notes

1. **Fourier expansion of Hadamard products (`main.tex:162`, `arXiv:2212.04016`)**: Section 3
   writes that second-order approximations are formed by taking products between Fourier
   coefficients of pairs of indicator vectors (`k̂_m(S) k̂_n(S)`), identifying this with the
   pointwise (Hadamard) product `k_m ⊙ k_n`. On `{-1, 1}^n`, the Fourier transform of a pointwise
   product is the XOR-convolution `(f ⊙ g)̂(S) = ∑_T f̂(T) ĝ(S ∆ T)` (`fourierCoeff_hadamardProd`),
   not the pointwise product of Fourier coefficients; the paper's subsequent `O(2^{kv})`
   multiplication count for `v` clause indicators matches the convolution expansion
   (`card_fourierSupport_clauseProd_le`). The compiling witness
   `Papers.arxiv_2212_04016.hadamard_fourierCoeff_ne_pointwise_mul` exhibits two proper 3-CNF
   clauses `c₀, c₁` on `Fin 4` with
   `(k_{c₀} ⊙ k_{c₁})̂({0, 3}) = 1/16 ≠ 0 = k̂_{c₀}({0, 3}) k̂_{c₁}({0, 3})`.

2. **Selection criterion in Algorithm 2 `MeasureBias` (`main.tex:219` vs `main.tex:234`,
   `arXiv:2212.04016`)**: The prose specification at `main.tex:234` selects the unassigned
   variable maximizing the bias magnitude `|B_i(f̃)|`, whereas the pseudocode in Algorithm 2 at
   `main.tex:219` prints `max_{i ∈ V} f̂(s_i)` without absolute values (and uses `V` for remaining
   variables while line 234 uses `V` for assigned variables). We formalize the magnitude criterion
   `argmax_{i ∈ V} |B_i(f)|` over remaining variables `V`, and
   `Papers.arxiv_2212_04016.measureBias_pseudocode_max_without_abs_discrepancy` verifies on
   `f(s) = -χ_{0}(s) - (1/4) χ_{1}(s)` that maximizing raw `f̂({i})` selects the weaker coordinate
   `1` (`-1/4 > -1`) while maximizing `|f̂({i})|` selects coordinate `0` (`1 > 1/4`).

3. **Deterministic and rank-independent modeling of Algorithm 1 `AmplificationSAT`
   (`main.tex:166-195, 282`, `arXiv:2212.04016`)**:
   - *Rank-independent projection & UNSAT target*: `amplificationSAT` uses the orthogonal
     projection `colProj (pairOrderCols k φ pairs) target` rather than the literal matrix inverse
     `A (Aᵀ A)⁻¹ e₀`, because `U ×ˢ U` immediately creates linearly dependent columns; on
     satisfiable proper `k`-CNF formulas with `target = oraclePMF` (or `oracleFn`), `colProj`
     agrees with `unitRHSApprox` on any linearly independent basis of the column span
     (`pairOrder_unitRHSApprox_eq_smul`, `unitRHSApprox_eq_colProj_of_basis`,
     `amplificationSAT_oraclePMF_eq_oracleFn`). When `φ` is unsatisfiable and
     `target = oraclePMF k φ` (`= 0`), `colProj` projects `0` rather than solving the heuristic
     unit-RHS system, and `amplificationSAT_unsat_timeout` guarantees termination with
     `SolverResult.timeout`.
   - *Deterministic schedule & timeout return*: Wall-clock timeout `T_timeout` and uniform random
     clause sampling `p = rand{0, ..., M-1}` (`main.tex:178, 181`) are modeled deterministically
     via a round budget `maxRounds : ℕ` and fallback schedule `fallback : ℕ → Option (Fin φ.length)`.
     After at least one refinement round, round-budget expiration returns
     `SolverResult.timeout candFinal` (`s_final` from `LocalSearch`, matching `main.tex:191-193`
     and verified by `amplificationSAT_timeout_one_round_eq_localSearch`).
