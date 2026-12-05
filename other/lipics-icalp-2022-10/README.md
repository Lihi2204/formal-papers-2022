# Low-Degree Polynomials Extract From Local Sources

Lean 4 (`v4.36.0`) formalization of Omar Alrabiah, Eshan Chattopadhyay, Jesse Goodman, Xin Li, and João Ribeiro, *"Low-Degree Polynomials Extract From Local Sources"* (ICALP 2022, LIPIcs vol. 229, Article No. 10), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Low-Degree Polynomials Extract From Local Sources*
- **Author(s)**: Omar Alrabiah, Eshan Chattopadhyay, Jesse Goodman, Xin Li, João Ribeiro
- **Copyright**: Copyright © Omar Alrabiah, Eshan Chattopadhyay, Jesse Goodman, Xin Li, and João Ribeiro (retained under CC BY 4.0).
- **Source**: `lipics-icalp-2022-10`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.10; LIPIcs ICALP 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All public declarations live in `namespace Papers.lipics_icalp_2022_10` and are re-exported by `Papers/lipics_icalp_2022_10.lean`.

| Source Item | Lean Declaration(s) | Module | Notes |
| :--- | :--- | :--- | :--- |
| Definitions (extractors, dispersers, local/NOBF/affine sources, degree metrics) | `IsExtractor`, `IsDisperser`, `InConvexHull`, `DependsOn`, `IsLocalSource`, `IsBiasedLocalNOBFSource`, `IsLocalNOBFSource`, `IsLocalDegreeNOBFSource`, `IsLocalSubspace`, `IsLocalAffineSource`, `polyEval`, `evalZMod`, `hammingWeight`, `cumulativeDegree`, `nonlinearDegree` | `Defs.lean` | Built on `Cslib.BitString`, `CslibFrontier.Probability.MinEntropy`, `CslibFrontier.Foundations.Data.BitString.AffineSubspace`, and `CslibFrontier.Foundations.BooleanAnalysis.LowDegree` |
| Theorem 0 (Affine-convex-hull barrier for 2-local sources) | `theorem_0`, `cliqueSource`, `isLocalSource_two_cliqueSource`, `minEntropy_cliqueSource` | `Barrier.lean` | Clique-edge source has distance `≥ 1 - 2^(2 - ℓ'/2)` from any convex combination of affine sources of dimension `≥ ℓ'` |
| Section 2.1.2 Polynomial decomposition | `higherDegree`, `polynomialDecomposition_section_2_1_2` | `PolyDecomp.lean` | Splits `f(a + b) = f(a) + h` with `h ∈ higherDegree` |
| Lemma 4.5 | `lemma_4_5` | `ReductionLocal.lean` | Reduces a `d`-local source of min-entropy `≥ k` to a convex combination of biased `d`-local NOBF sources with `⌊k / (2d²)⌋` good bits |
| Lemma 4.6 | `lemma_4_6` | `Reduction.lean` | Reduces a `(1 - 2^(-d))`-biased `d`-local NOBF source to distance `2^(-k'/4)` from unbiased `d`-local NOBF sources |
| Theorem 4.1 & Theorem 2 | `theorem_4_1`, `theorem_2` | `Reduction.lean` | Full statistical-distance reduction from `d`-local sources (`d ≥ 1`) to convex combinations of `d`-local NOBF sources |
| Theorem 5.1 (Warning's Second Theorem over `𝔽₂`) | `theorem_5_1` | `LowWeightCW.lean` | `2^(n - D) ≤ #{x | ∀ i, f_i(x) = 0}` |
| Lemma 5.4 & Lemma 5.3 (CLP rank bound & sumsets) | `lemma_5_4`, `lemma_5_3` | `LowWeightCW.lean` | Matrix rank bound for `f(x + y)` and common-solution extraction from weight balls |
| Theorem 5.2 (Binomial low-weight Chevalley-Warning) | `theorem_5_2` | `LowWeightCW.lean` | Existence of nonzero common solution of weight `≤ 2w` when binomial volume dominates |
| Theorem 4 (Low-weight Chevalley-Warning) | `theorem_4_repaired`, `theorem_4_counterexample` | `LowWeightCW.lean`, `LowWeightCWBound.lean` | Explicit bound `24 Δ + 2 D / log₂(n / D) + 2` (see Formalization Notes) |
| Theorem 3 & Theorem 1.2 (Local-source lower bound) | `theorem_3_main`, `theorem_1_2_repaired`, `theorem_3_counterexample_r_eq_one`, `theorem_1_2_counterexample_r_eq_one` | `LowerBound.lean`, `LowerBoundArith.lean` | Proved for `r ≠ 1` (`r = 0 ∨ r ≥ 2`); see Formalization Notes for `r = 1` |
| Reed-Muller bias concentration (BEHL / Wei) | `signBias`, `card_submodule_add_bias_ge_le`, `card_lowDegree_one_add_bias_ge_le`, `finrank_lowDegree_restrict_ge`, `exists_linearIndependent_eval_of_card_ge`, `behl_bias_concentration` | `ReedMullerBias.lean`, `ReedMullerConcentrate.lean` | Full self-contained inductive proof over `𝔽₂` |
| Theorem 4.2 (NOBF extractor upper bound) | `theorem_4_2_all_k`, `theorem_4_2` | `UpperBound.lean` | `99/100` of degree-`≤ r` polynomials extract from `d`-local NOBF sources |
| Theorem 1.1 & Theorem 1 (Local-source upper bound & main dichotomy) | `theorem_1_1`, `theorem_1_upper_repaired`, `theorem_1_counterexample_r_eq_zero`, `theorem_1_repaired` | `UpperBound.lean` | Combined upper bound (`r ≥ 1`) and two-sided theorem (`r ≥ 2`, `d ≥ 1`); see Formalization Notes |
| Remark 1.3 (Random low-degree dispersers) | `remark_1_3_general`, `remark_1_3`, `remark_1_3_r_eq_one`, `remark_1_3_asymp` | `Disperser.lean` | `99/100` of degree-`≤ r` polynomials disperse from `d`-local sources |
| Theorem 3 tightness (Affine extractor upper bound) | `theorem_3_tightness` | `AffineTightness.lean` | Degree-`≤ r` extractors for `d`-local affine sources of dimension `≥ C r (d n log₂ n)^(1/r)` |

## Formalization Notes

1. **Additive `+ 2` offset in Theorem 4 (`theorem_4_repaired`, `theorem_4_counterexample`)**:
   The informal bound `hammingWeight x ≤ 24 Δ + 2 D / log₂(n / D)` in Theorem 4 requires a small constant offset when `2 D / log₂(n / D) < 2` (for instance `Δ = 0` and linear systems with no weight-1 solution). As witnessed by `Papers.lipics_icalp_2022_10.theorem_4_counterexample`, at `n = 5`, `D = 1`, `Δ = 0` with `f(x) = x₀ + x₁ + x₂ + x₃ + x₄`, every nonzero root has Hamming weight at least `2`, while `24 Δ + 2 D / log₂(n / D) = 2 / log₂ 5 < 1`. Adding `+ 2` yields the unconditionally proved bound `theorem_4_repaired`.

2. **Degree guard `r ≠ 1` in Theorem 3 and Theorem 1.2 (`theorem_3_main`, `theorem_1_2_repaired`)**:
   In the stated parameter window `r ≤ c log₂ n` and `d ≤ 2^√(log₂ n)`, setting `r = 1` makes the lower-bound threshold `C r (d n log₂ n)^(1/r) = C d n log₂ n`, which exceeds the ambient dimension `n` whenever `C d log₂ n > 1`. As formalized in `Papers.lipics_icalp_2022_10.theorem_3_counterexample_r_eq_one` and `Papers.lipics_icalp_2022_10.theorem_1_2_counterexample_r_eq_one`, for `r = 1`, `d = 2`, and sufficiently large `n = 2^M`, no affine subspace or distribution on `{0, 1}^n` satisfies the threshold. Excluding `r = 1` (`r = 0 ∨ r ≥ 2`, with `r ≥ 2` in `theorem_1_repaired`) restores validity cleanly across all remaining degrees.

3. **Degree guard `r ≥ 1` and parameter regime in Theorem 1 (`theorem_1_upper_repaired`, `theorem_1_counterexample_r_eq_zero`, `theorem_1_repaired`)**:
   For `r = 0`, the expression `C (n log₂ n)^(1/r)` evaluates under real division by zero to `C`, yet degree-`0` polynomials are constant and cannot extract with error `< 1/2` from any source. `Papers.lipics_icalp_2022_10.theorem_1_counterexample_r_eq_zero` witnesses this impossibility for all `d ≥ 1` and `C, c > 0`. Requiring `1 ≤ r` (`theorem_1_upper_repaired`) and combining with `theorem_1_2_repaired` yields `theorem_1_repaired` for `1 ≤ d` and `2 ≤ r`, carrying over the explicit large-`n` parameter regime `r ≤ lbc log₂ n` and `d ≤ 2^√(log₂ n)` (with `lbc = 1 / 200` from `LowerBoundArith.lean`) from Theorem 1.2.

4. **Asymptotic / binomial regime in Remark 1.3 (`remark_1_3_general`, `remark_1_3`, `remark_1_3_r_eq_one`, `remark_1_3_asymp`)**:
   Using `C(k', ≤ r)` vs `C(d, ≤ r)` in the union bound yields `remark_1_3_general` for all `n ≥ 2`, `d ≥ 1`, `r ≥ 1` down to `k ≥ 64 d² r (n (C(d, ≤ r) + d log₂ n + 1))^(1/r)`. Under the regime condition `C(d, ≤ r) ≤ 2^r d log₂ n` (implicit in the paper's `O(·)` asymptotics for fixed `d, r` and large `n`, and automatic for `r = 1`), `remark_1_3`, `remark_1_3_r_eq_one`, and `remark_1_3_asymp` directly match the `256 d² r (d n log₂ n)^(1/r)` form.

5. **Integer seed length and locality guard in Lemma 4.5, Theorem 4.1, and Theorem 2 (`lemma_4_5`, `theorem_4_1`, `theorem_2`)**:
   In `ReductionLocal.lean`, `lemma_4_5` requires `1 ≤ d` and formalizes the integer number of good bits using `Nat.floor` as `k' = ⌊k / (2 d²)⌋` rather than the paper's `k' ≥ k / (2 d²)` (since `k / (2 d²)` need not be an integer). Correspondingly, in `Reduction.lean`, `theorem_4_1` and `theorem_2` require `1 ≤ d` and express the resulting integer seed length using `Nat.floor` (specifically `k' = ⌊c k / (2^d d²)⌋` with `c = 1 / 32`).
