# Low-Degree Polynomials Extract From Local Sources

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ICALP.2022.10`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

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

All public declarations live in `namespace Papers.lipics_icalp_2022_10` and are re-exported by `Papers/lipics_icalp_2022_10/Umbrella.lean`.

| Source Item | Lean Declaration(s) | Module | Notes |
| :--- | :--- | :--- | :--- |
| Definitions (extractors, dispersers, local/NOBF/affine sources, degree metrics) | `IsExtractor`, `IsDisperser`, `InConvexHull`, `DependsOn`, `IsLocalSource`, `IsBiasedLocalNOBFSource`, `IsLocalNOBFSource`, `IsLocalDegreeNOBFSource`, `IsLocalSubspace`, `IsLocalAffineSource`, `polyEval`, `evalZMod`, `hammingWeight`, `cumulativeDegree`, `nonlinearDegree` | `Defs.lean` | Built on `Cslib.BitString`, `CslibFrontier.Probability.MinEntropy`, `CslibFrontier.Foundations.Data.BitString.AffineSubspace`, and `CslibFrontier.Foundations.BooleanAnalysis.LowDegree` |
| Theorem 0 (Affine-convex-hull barrier for 2-local sources) | `theorem_0`, `cliqueSource`, `isLocalSource_two_cliqueSource`, `minEntropy_cliqueSource` | `Barrier.lean` | Clique-edge source has distance `≥ 1 - 2^(2 - ℓ'/2)` from any convex combination of affine sources of dimension `≥ ℓ'` |
| Section 2.1.2 Polynomial decomposition | `higherDegree`, `polynomialDecomposition_section_2_1_2` | `PolyDecomp.lean` | Splits `f(a + b) = f(a) + h` with `h ∈ higherDegree` |
| Lemma 4.5 | `lemma_4_5` | `ReductionLocal.lean` | Reduces a `d`-local source (`d ≥ 1`) of min-entropy `≥ k` to a convex combination of biased `d`-local NOBF sources with `k' ≥ k / (2d²)` good bits |
| Lemma 4.6 | `lemma_4_6` | `Reduction.lean` | Reduces any `(δ, k')`-biased (`δ ≥ 0`) `d`-local NOBF source to distance `2^(-k''/4)` from unbiased `(0, k'')`-biased `d`-local NOBF sources (`k'' = ⌈(1 - δ) k' / 4⌉₊`) |
| Theorem 4.1 & Theorem 2 | `theorem_4_1`, `theorem_2` | `Reduction.lean` | Full statistical-distance reduction from `d`-local sources (`d ≥ 1`) to convex combinations of `d`-local NOBF sources with `m ≥ k' = c k / (2^d d²)` good bits |
| Theorem 5.1 (Warning's Second Theorem over `𝔽₂`) | `theorem_5_1` | `LowWeightCW.lean` | `2^(n - D) ≤ #{x | ∀ i, f_i(x) = 0}` |
| Lemma 5.4 & Lemma 5.3 (CLP rank bound & sumsets) | `lemma_5_4`, `lemma_5_3` | `LowWeightCW.lean` | Matrix rank bound for `f(x + y)` and common-solution extraction from weight balls |
| Theorem 5.2 (Binomial low-weight Chevalley-Warning) | `theorem_5_2` | `LowWeightCW.lean` | Existence of nonzero common solution of weight `≤ w` when `2^(D + 1) * C(n, ≤ ⌊Δ/2⌋) < C(n, ≤ ⌊w/2⌋)` |
| Theorem 4 (Low-weight Chevalley-Warning) | `theorem_4_repaired`, `theorem_4_counterexample` | `LowWeightCW.lean`, `LowWeightCWBound.lean` | Explicit bound `24 Δ + 2 D / log₂(n / D) + 2` for `1 ≤ D < n` (see Formalization Notes) |
| Theorem 3 & Theorem 1.2 (Local-source lower bound) | `theorem_3_main`, `theorem_1_2_repaired`, `theorem_3_counterexample_r_eq_one`, `theorem_1_2_counterexample_r_eq_one` | `LowerBound.lean`, `LowerBoundArith.lean` | Proved for `d ≥ 1`, `r ≥ 2`; see Formalization Notes for `r = 1` |
| Reed-Muller bias concentration (BEHL / Wei) | `signBias`, `card_submodule_add_bias_ge_le`, `card_lowDegree_one_add_bias_ge_le`, `finrank_lowDegree_restrict_ge`, `exists_linearIndependent_eval_of_card_ge`, `behl_bias_concentration` | `ReedMullerBias.lean`, `ReedMullerConcentrate.lean` | Full self-contained inductive proof over `𝔽₂` |
| Theorem 4.2 (NOBF extractor upper bound) | `theorem_4_2_all_k`, `theorem_4_2` | `UpperBound.lean` | For `r ≥ 1`, `99/100` of degree-`≤ r` polynomials extract from `d`-local NOBF sources |
| Theorem 1.1 & Theorem 1 (Local-source upper bound & main dichotomy) | `theorem_1_1`, `theorem_1_upper_repaired`, `theorem_1_counterexample_r_eq_zero`, `theorem_1_counterexample_r_eq_one`, `theorem_1_counterexample_d_eq_zero`, `theorem_1_repaired` | `UpperBound.lean` | Combined upper bound (`r ≥ 1`, `1 ≤ d` in `theorem_1_1`) and two-sided theorem for all `n : ℕ` (`r ≥ 2`, `d ≥ 1`); see Formalization Notes |
| Remark 1.3 (Random low-degree dispersers) | `remark_1_3_general`, `remark_1_3`, `remark_1_3_r_eq_one`, `remark_1_3_asymp` | `Disperser.lean` | `99/100` of degree-`≤ r` polynomials disperse from `d`-local sources; `remark_1_3` narrows the superconstant-`d` bound to `C(d, ≤ r) ≤ 2^r d log₂ n` (see Formalization Notes) |
| Theorem 3 tightness (Affine extractor upper bound) | `theorem_3_tightness` | `AffineTightness.lean` | For `r ≥ 1`, degree-`≤ r` extractors for `d`-local affine sources of dimension `≥ C r (d n log₂ n)^(1/r)` |

## Formalization Notes

1. **Additive `+ 2` offset and `1 ≤ D` guard in Theorem 4 (`theorem_4_repaired`, `theorem_4_counterexample`)**:
   The informal bound `hammingWeight x ≤ 24 Δ + 2 D / log₂(n / D)` in Theorem 4 requires a small constant offset when `2 D / log₂(n / D) < 2` (for instance `Δ = 0` and linear systems with no weight-1 solution). As witnessed by `Papers.lipics_icalp_2022_10.theorem_4_counterexample`, at `n = 5`, `D = 1`, `Δ = 0` with `f(x) = x₀ + x₁ + x₂ + x₃ + x₄`, every nonzero root has Hamming weight at least `2`, while `24 Δ + 2 D / log₂(n / D) = 2 / log₂ 5 < 1`. Adding `+ 2` and guarding the positive-degree domain `1 ≤ D < n` (for `D = 0`, all polynomials are constant zero and every weight-1 vector is a nonzero common solution) yields the unconditionally proved bound `theorem_4_repaired`.

2. **Degree and locality guards `1 ≤ d`, `2 ≤ r` in Theorem 3 and Theorem 1.2 (`theorem_3_main`, `theorem_1_2_repaired`)**:
   In the stated parameter window `r ≤ c log₂ n` and `d ≤ 2^√(log₂ n)`, `r ≥ 1` is required for `1 / r` to be defined, and setting `r = 1` makes the lower-bound threshold `C r (d n log₂ n)^(1/r) = C d n log₂ n`, which exceeds the ambient dimension `n` whenever `C d log₂ n > 1`. As formalized in `Papers.lipics_icalp_2022_10.theorem_3_counterexample_r_eq_one` and `Papers.lipics_icalp_2022_10.theorem_1_2_counterexample_r_eq_one`, for `r = 1`, `d = 2`, and sufficiently large `n = 2^M`, no affine subspace or distribution on `{0, 1}^n` satisfies the threshold. Guarding `1 ≤ d` and `2 ≤ r` yields `theorem_3_main` and `theorem_1_2_repaired` cleanly across all valid parameters.

3. **Domain guards `1 ≤ d` and `1 ≤ r` / `2 ≤ r` in reductions, upper bounds, and Theorem 1 (`lemma_4_5`, `theorem_4_1`, `theorem_2`, `theorem_4_2`, `theorem_1_1`, `theorem_1_upper_repaired`, `theorem_3_tightness`, `theorem_1_repaired`)**:
   The exponent `1 / r` and denominators `r^3`, `d^2` require the implicit positive parameter domains `1 ≤ r` and `1 ≤ d` (at `r = 0`, `1 / r` is undefined and degree-`0` polynomials are constant and cannot extract with error `< 1/2` from any nonempty `d`-local source family, `theorem_1_counterexample_r_eq_zero`; at `d = 0`, `0`-local sources are point masses of min-entropy `0`, while `c (n log₂ n)^(1/r) > 0` for `n ≥ 2`, `theorem_1_counterexample_d_eq_zero`). Accordingly, `lemma_4_5`, `theorem_4_1`, `theorem_2`, and `theorem_1_1` guard `1 ≤ d`, while `theorem_4_2`, `theorem_1_1`, `theorem_1_upper_repaired`, and `theorem_3_tightness` guard `1 ≤ r`. For `r = 1`, the lower bound `c (n log₂ n)^(1/1) = c n log₂ n` exceeds `n` for sufficiently large `n` (`theorem_1_counterexample_r_eq_one`). Requiring `1 ≤ d`, `2 ≤ r` in `theorem_1_repaired` yields the combined theorem unconditionally for all `n : ℕ`.

4. **Binomial union-bound term and regime narrowing in Remark 1.3 (`remark_1_3_general`, `remark_1_3`, `remark_1_3_r_eq_one`, `remark_1_3_asymp`)**:
   In Section 2.1.2, the union bound over `d`-local degree-`≤ r` NOBF sources uses `|𝒳'| ≤ C(n, k') · (C(k', d) · 2^(C(d, ≤ r)))^(n - k')`, which unconditionally yields `remark_1_3_general` for all `n ≥ 2`, `d ≥ 1`, `r ≥ 1` down to `k ≥ 64 d² r (n (C(d, ≤ r) + d log₂ n + 1))^(1/r)`. Because this Section 2.1.2 union bound incurs an extra `C(d, ≤ r)` term (which grows as `Θ(d^r)` rather than `O(2^r d log₂ n)` when `d` grows with `n` and `r ≥ 2`), `remark_1_3` narrows Remark 1.3's superconstant-`d` claim to the regime `hregime : C(d, ≤ r) ≤ 2^r d log₂ n` in order to obtain the `256 d² r (d n log₂ n)^(1/r)` threshold (`remark_1_3_r_eq_one` covers `r = 1` unconditionally, and `remark_1_3_asymp` covers fixed `d, r` for sufficiently large `n ≥ N₀`).
