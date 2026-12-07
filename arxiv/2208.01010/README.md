# *Ramsey numbers of semi-algebraic and semi-linear hypergraphs* (`arXiv:2208.01010`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Zhihan Jin and István Tomon, *Ramsey numbers of semi-algebraic and semi-linear hypergraphs* (`arXiv:2208.01010v2`, published in *Journal of Combinatorial Theory, Series B*, 2023), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2208_01010`.

## Formalization Notes

Clarifications and adjustments between the compiled TeX source (`main.tex`, `arXiv:2208.01010v2`) and the Lean 4 formalization in `Papers/arxiv_2208_01010/`:

1. **Theorem 5 (Section 1.2, proof in Section 3.4) — small-`N` `r = 1` boundary case**:
   - **Source statement**: asserts that for all positive integers `r, d, m, p`, there exists `c > 0` such that any `p`-covering coloring of the complete `r`-uniform hypergraph on `N` vertices with complexity-`(d, 1, m)` semi-linear color classes contains a monochromatic clique of size at least `(log N)^c`.
   - **Note**: when `r = 1` and `N ≤ p` (specifically `r = 1, p = 3, N = 3`), assigning each of the `N` vertices to its own singleton color class yields a `p`-covering coloring of complexity `(1, 1, 1)` in which every color class has clique number `1 < (log 3)^c` for every `c > 0` (counterexample formalized in `Papers.arxiv_2208_01010.thm_multicolor_one_small_counterexample` in `SemiLinearUpper.lean`).
   - **Formalization**: Theorem 5 holds unconditionally for all `N : ℕ` whenever `r ≥ 2` (`Papers.arxiv_2208_01010.thm_multicolor`), and for all `r ≥ 1` whenever `N ≥ p + 1` (`Papers.arxiv_2208_01010.thm_multicolor_large`), together with the sharp `r = 1` pigeonhole bound `p * cliqueNum ≥ N` (`Papers.arxiv_2208_01010.exists_cliqueNum_ge_div_of_coveringColoring_one`).

2. **Lemma 7 (Section 2.2) — complexity tuple in the proof body**:
   - **Source proof text**: constructs a witness of complexity `(d + 1, 5D, m)`.
   - **Note**: deciding whether `δ(α, β) < δ(β, γ)` on ordered triples `(α, β, γ)` requires the additional linear sign-test polynomial `2 y_0 - x_0 - z_0` (`+1` polynomial of degree `1`, so `m + 1` polynomials and degree bound `max (5 * D) 1` when `D = 0`).
   - **Formalization**: the existential statement of Lemma 7 (`IsRobustSemiAlgOrder.stepUpGraph` / `exists_isSemiAlg_stepUpGraph_of_isRobustSemiAlg` in `AlgebraicStepUp.lean`) holds as stated with the tightened bound `(d + 1, max (5 * D) 1, m + 1)`.

3. **Lemma 14 (Section 3.2) — raw endpoint shift when `Δ = 2^z`**:
   - **Source proof text**: takes `z = ⌈log₂ Δ⌉` with endpoint shifts `-x_1` or `-x_N`; when `Δ = 2^z` (for example, on the cup sequence `(0, 4, 6, 7, 8)` at `Δ = 4 = 2^2`), shifting by `-x_1` or `-x_N` yields equality `|x_{z} + δ| = Δ |x_0 + δ|` rather than the strict inequality `<` in Definition 5.
   - **Formalization**: `ExpSubsampling.lean` proves strict `Δ`-exponentiality both explicitly at `z = ⌊log₂ Δ⌋₊ + 1` (`Δ < 2^z`, using the raw endpoint shifts) and unconditionally at `z = ⌈log₂ Δ⌉₊` using a slightly perturbed endpoint shift (`expSubseq_ceil_of_cup_cap`).

4. **Additional minor clarifications**:
   - **Corollary 2 (Section 1.1)**: the higher-uniformity stepping-up proof omitted in the preprint is fully formalized for all `r ≥ 3` via `iterStepUpHigh` and `cor_higher_uniformity` in `AsymmetricLowerBound.lean`.
   - **Lemma 19 (Section 3.5)**: formalized as an upper bound on `α(H)` (`indepNum_altSemiLinearHypergraph_le` in `AlternatingLowerBound.lean`), matching the alternating hypergraph `H` (where the preprint statement has a minor typographical `α(G)`).

## Source & Attribution

- **Title**: *Ramsey numbers of semi-algebraic and semi-linear hypergraphs*
- **Author(s)**: Zhihan Jin, István Tomon
- **Copyright**: Copyright © 2023 Zhihan Jin, István Tomon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.01010 (`arXiv:2208.01010v2`); DOI: https://doi.org/10.1016/j.jctb.2023.07.002; *Journal of Combinatorial Theory, Series B* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Every declaration in `Papers.arxiv_2208_01010` and all supporting `PaperLib/` leaves compiles cleanly with zero `sorry`s under standard Lean axioms.
- **Open conjectures**: Conjecture 20 (`AsymmetricSemiAlgRamseyConjecture`) and Conjecture 22 (`SemiAlgRamseyTowerDepthConjecture`) from `PaperLib/Combinatorics/Hypergraph/SemiAlgebraicRamsey.lean` are stated as named `Prop` definitions, accompanied by unconditional base cases (`s ≤ 3`, `min d D = 0`, and `D = 1`) and forced lower bounds (`4/3 ≤ c` from Theorem 1 and `2 ≤ k 1` from Theorem 4). Problem 23 (`cupCapMaxGuaranteed`) defines `f_q(N)` and connects the Lemma 12 lower bound with `q = 1` sharpness and `N ≤ 2` exactness.
- **Small-parameter clarifications**:
  - **Theorem 5**: disproved at `r = 1, p = 3, N = 3` (`thm_multicolor_one_small_counterexample`), proved unconditionally for all `N` when `r ≥ 2` (`thm_multicolor`) and for all `N ≥ p + 1` when `r ≥ 1` (`thm_multicolor_large`). See [Formalization Notes](#formalization-notes).
  - **Theorem 4**: proved for all `n ≥ 2` (`exists_pow_le_semiAlgRamsey_one_one_one`, since `R_r^{1,1,1}(1, 1) = 1 < 2^c`).
  - **Lemma 9**: proves `ω(G) ≤ 2` for all `m ≥ 1` and `ω(G) = 2` for `2 * m < N` (`lemma_graph_constr`), and unconditionally for `m ≥ 4097` (`lemma_graph_constr_large`).

## Module Map

### `Papers/arxiv_2208_01010/` (`namespace Papers.arxiv_2208_01010`)

| Module | Paper Section / Result | Key Declarations |
| --- | --- | --- |
| `StepUpGraph.lean` | Sec 2.1: Def 1, Lemma 6 | `stepUpGraph`, `cliqueNum_stepUpGraph_le`, `indepNum_stepUpGraph_le` |
| `AlgebraicStepUp.lean` | Sec 2.2: Lemmas 7 & 8 | `stepUpPoint`, `clearStepUpPoly`, `IsRobustSemiAlgOrder.stepUpGraph`, `IsSemiAlg.stepUpGraph` |
| `AsymmetricLowerBound.lean` | Sec 2.3 & 1.1: Lemma 9, Theorem 1, Corollary 2 | `sukTomonGraph`, `lemma_graph_constr`, `thm_construction_sharp`, `thm_construction`, `cor_higher_uniformity` |
| `PrimitiveDecomp.lean` | Sec 1.2 (`r = 3` warmup) & Sec 3.1: Def 2, Lemma 10 | `threeAPSumLtHypergraph`, `exists_exp_le_semiAlgRamsey_three_one_one_one`, `primitiveSemiLinearHypergraph`, `IsSemiLinear.hasPrimitiveComplexity` |
| `CupCap.lean` | Sec 3.2: Defs 3 & 4, Lemmas 11, 12, 13 + `q = 1` sharpness | `rowMonotone_submatrix`, `burkillMirsky_ceil`, `burkillMirsky_sharpness`, `IsCup`, `IsCap`, `IsCupCapMatrix`, `exists_cupCap_submatrix`, `cupCap_one_sharpness`, `cupCapWitnessMatrix` |
| `ExpSubsampling.lean` | Sec 3.2: Def 5, Lemma 14 | `ExpType`, `IsDeltaExpWith`, `IsDeltaExp`, `expSubseqEmb`, `IsCupCapMatrix.exists_deltaExp_shifts`, `exists_deltaExp_submatrix_large` |
| `DominationBase.lean` | Sec 3.3: domination hypergraph & Figure 1 | `dominationColor`, `dominationColorHypergraph`, `IsDominationMonoClique`, `fig1Matrix`, `fig1_domination_edges` |
| `Domination.lean` | Sec 3.3: Lemmas 15 & 16 | `exists_dominationMonoClique_heterogeneous`, `exists_dominationMonoClique` |
| `DominationSharpness.lean` | Sec 3.3: Claim 17 | `sharpnessMatrix`, `sharpnessMatrix_card_lt`, `domination_ramsey_sharpness` |
| `SemiLinearUpper.lean` | Sec 3.4: Theorems 3 & 5 + `k(1) = 3` | `dominationLogMatrix`, `isClique_or_isStrongIndep_of_isDominationMonoClique`, `thm_linear_sharp`, `thm_linear`, `semiAlgRamsey_semiLinear_lt_towerTwo_three`, `thm_multicolor_large`, `thm_multicolor`, `thm_multicolor_one_small_counterexample` |
| `AlternatingClique.lean` | Sec 3.5: alternating construction & Lemma 18 | `altWeights`, `altSemiLinearHypergraph`, `cliqueNum_altSemiLinearHypergraph_le` |
| `AlternatingLowerBound.lean` | Sec 3.5: Lemma 19, padding & Theorem 4 | `indepNum_altSemiLinearHypergraph_le`, `padLastHypergraph`, `exists_primitive_alt_witness`, `exists_pow_le_semiAlgRamsey_one_one_one` |
| `LinearOneOneOne.lean` | Sec 4 helpers: affine deg-1 extraction | `semiAlgEval_fin1_deg1`, `fiber_or_injective_extraction`, `exists_zeroFree_subset_of_linear_injective`, `exists_shift_lt_iff_of_one_poly`, `exists_hom_of_one_poly_ne_signs` |
| `OneOneOneUpper.lean` | Sec 4: complexity-`(1, 1, 1)` upper bound (`2^{O(n^r)}`) | `thm_semiLinear_one_one_one_upper` |
| `FixedDescRamsey.lean` | Sec 4: Theorem 21 & `(r, 1, 1)` lower bound | `exists_constant_sign_subseq_of_deltaExp`, `thm_fixed_desc_one_one_one`, `exists_fixed_desc_r_one_one_lower` |
| `ConcludingRemarks.lean` | Sec 4: Conjectures 20 & 22, Problem 23 | `conjecture_19_s_le_three`, `AsymmetricSemiAlgRamseyConjecture.exists_witness_ge_four_thirds`, `two_le_towerDepth_one_of_conjecture`, `conjecture_21_witnesses`, `cupCapMaxGuaranteed`, `cupCapMaxGuaranteed_ge_rpow_log`, `cupCapMaxGuaranteed_one_le`, `cupCapMaxGuaranteed_eq_of_le_two` |

### Reusable `PaperLib/` Leaves

- `PaperLib/Combinatorics/PlanarIncidence/GridIncidence.lean`: integer-lattice point–line incidence bounds and extremal Szemerédi–Trotter configurations.
- `PaperLib/Order/Monotone/RowMonotone.lean`: row-monotone matrix submatrix extraction (Erdős–Szekeres, Burkill–Mirsky) and sharpness matrix.
- `PaperLib/Geometry/RealAlgebraic/CollinsCADBounds.lean`: sign-invariant bipartite polynomial partitioning (`exists_signInvariant_bipartite`) over `MvPolynomial`.
- `PaperLib/Combinatorics/Hypergraph/CliqueIndep.lean`: cliques, strong independent sets, `cliqueNum`, `indepNum`, and `Pi.firstDiff` on `Lex (I → Fin 2)`.
- `PaperLib/Combinatorics/Hypergraph/SemiAlgebraic.lean`: `semiAlgEval`, `semiAlgSignVec`, `semiAlgHypergraph`, `IsSemiAlg`, `IsSemiLinear`, and Boolean combinations.
- `PaperLib/Combinatorics/Hypergraph/SemiAlgebraicRamsey.lean`: `Real.towerTwo`, `semiAlgRamsey`, `multicolorSemiAlgRamsey`, `semiAlgDescRamsey`, step-down lemma, and open conjecture definitions.
- `PaperLib/Combinatorics/Hypergraph/SemiAlgebraicMulticolor.lean`: multicolor `3`-uniform semi-algebraic Ramsey lower bound (`(log N)^δ`).
- `PaperLib/Combinatorics/Hypergraph/HigherStepUp.lean`: generalized Erdős–Hajnal `stepUpHigh` for `r ≥ 3`.
