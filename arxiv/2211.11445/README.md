# Revisiting a Privacy-Preserving Location-based Service Protocol using Edge Computing (`arXiv:2211.11445`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Santosh Kumar Upadhyaya and Srinivas Vivek, *"Revisiting a Privacy-Preserving Location-based Service Protocol using Edge Computing"* (`arXiv:2211.11445`, ARES 2022).

## Source & Attribution

- **Title**: *Revisiting a Privacy-Preserving Location-based Service Protocol using Edge Computing*
- **Author(s)**: Santosh Kumar Upadhyaya, Srinivas Vivek
- **Copyright**: \copyrightyear{2022}
- **Source**: https://arxiv.org/abs/2211.11445 (`arXiv:2211.11445v1`); DOI: https://doi.org/10.1145/3538969.3544432
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

All compiled mathematical definitions, claims, numerical examples, and cryptanalytic attacks from `main.tex` (`Fact`, `Corollary`, `Example 1`, `Example 2`, the Section 2 protocol recap, the Section 3.1 virtual- and actual-location recovery analysis, and the Section 3.2 multiplicatively masked difference attack) are formalized unconditionally **under standard Lean axioms**, with zero `sorry`s and zero megatheorems.

## Modules

- [`Papers/arxiv_2211_11445.lean`](Papers/arxiv_2211_11445/) — Umbrella module re-exporting the formalization under `namespace Papers.arxiv_2211_11445`.
- [`Protocol.lean`](Papers/arxiv_2211_11445/Protocol.lean) — Section 2 recap of Ma et al.'s protocol: arithmetic Somewhat Homomorphic Encryption (`SheScheme`, `SheScheme.Correct`, and polynomial evaluation witness `polySheScheme`), `t`-window moving-average virtual location `virtualLocation` (Eqs. (1)–(2)), squared Euclidean distance `sqDist` (Eq. (3)), shifted distance difference `shiftedDiff` (Eqs. (4)–(5)), additive masking `wValue` / `wBar` / `rhoBar` (Eqs. (6)–(8)), and the DGK comparison step `dgkCoeff` / `dgkMaskedCoeff` / `dgkHasZero` (Eqs. (9)–(10)) with exact characterization for `ε = -1` and `ε = 1`.
- [`ComparisonFlaw.lean`](Papers/arxiv_2211_11445/ComparisonFlaw.lean) — Section 3 correctness analysis:
  - **Fact 1** (`main.tex:312-314`): `wBar_eq_mod_add`, `wBar_add_two_pow`, `wBar_xor_two_pow_and_testBit`, `obsChannel_eq_of_mod_eq`, `posterior_msb_eq_prior` (with non-vacuity witness `posterior_msb_eq_prior_nonvacuity`), and `uniform_msb_joint_eq_prod`.
  - **Corollary 1** (`main.tex:316-318`): `randomized_decoder_eq_of_mod_eq`, `deterministic_comparison_fails`, `randomized_comparison_fails_half`, `exists_euclidean_poi_comparison_failure`, and `exists_integer_poi_comparison_failure_three`.
  - **Examples 1 & 2** (`main.tex:323-356`): `example1_eval`, `example2_eval`, `examples_same_wBar_rhoBar_diff_msb`, and `example2_maComparisonOutput_false`.
- [`LocationRecovery.lean`](Papers/arxiv_2211_11445/LocationRecovery.lean) — Section 3.1 security analysis when `z` is revealed:
  - Extraction of `d_a - d_b` (`int_diff_of_shiftedDiff`), uniform-shift kernel note (`pairwiseDiff`, `pairwiseDiff_shift_invariant`, `exists_distinct_same_pairwiseDiff`), and direct recovery of `(X_va, Y_va)` and all `d_i` from pairwise squared-distance differences at three non-collinear POIs (`sqDist_sub_sqDist_eq`, `trilaterateFromSqDiff_eq_self`, `eq_of_sqDist_sub_threeAnchors`, `recover_all_sqDists_of_sqDist_sub`, plus collinear ambiguity `exists_collinear_ambiguous_sqDist_sub`).
  - Circle-intersection trilateration (`two_circles_inter_eq_pos_or_neg`, `three_circles_inter_unique`) via `PaperLib.Geometry.Euclidean.AnnulusTrilateration`.
  - Moving-average inversion (`recover_location_of_virtualLocation`, `recover_x_of_virtualLocation`, `recover_y_of_virtualLocation`), elimination of initial random values after `t` queries (`virtualLocation_eq_of_eqOn_pos`), and non-recoverability when initial history is unknown (`exists_distinct_locations_same_virtualLocation`).
- [`MultiplicativeMaskAttack.lean`](Papers/arxiv_2211_11445/MultiplicativeMaskAttack.lean) — Section 3.2 cryptanalysis of `z = (d_a - d_b) · R` (Eq. (11)):
  - Zero-revealing equality (`maskedProduct_eq_zero_iff`), bounded divisor containment (`diff_dvd_maskedProduct_and_bound`, `diff_mem_boundedDivisors`), and exact quotients (`maskedProduct_div_identities`).
  - Multi-pair consistency (`ConsistentDiffMatrix`, `trueDiffMatrix_consistent`), concrete unique recovery witness (`exists_unique_consistent_attack_instance`), and worst-case candidate multiplicity (`exists_multiple_consistent_locations`).

## Formalization Notes

1. **Pairwise-difference linear system (`main.tex:370-373`, `arXiv:2211.11445`)**: Section 3.1 states that collecting all `n(n - 1)/2` equations `d_i - d_j` (`1 ≤ i < j ≤ n`) in the `n` unknowns `d_1, ..., d_n` gives an overdetermined linear system from which the LBS can solve for every `d_i`. Because uniform shifts `d_i ↦ d_i + c` preserve all differences `d_i - d_j` (`Papers.arxiv_2211_11445.pairwiseDiff_shift_invariant`), that linear system alone has a one-dimensional kernel and never uniquely determines `(d_1, ..., d_n)` (`Papers.arxiv_2211_11445.exists_distinct_same_pairwiseDiff`). Incorporating the Euclidean relation `d_i = dist(v, p_i)^2` cancels `‖v‖^2` in `d_i - d_j` (`Papers.arxiv_2211_11445.sqDist_sub_sqDist_eq`), producing a linear system (`Papers.arxiv_2211_11445.trilaterateFromSqDiff`) that uniquely recovers both `(X_va, Y_va)` and all `d_i` whenever three points of interest are non-collinear (`Papers.arxiv_2211_11445.recover_all_sqDists_of_sqDist_sub`), preserving the attack conclusion.
2. **Strict power-of-two distance bound (`main.tex:250-257`, `arXiv:2211.11445`)**: Section 2.4 writes `0 ≤ d_a, d_b ≤ m` and `2^l ≥ m`, stating that `z = 2^l + d_a - d_b` is an `(l + 1)`-bit integer whose `l`-th bit is `0` iff `d_a < d_b`. At the boundary `m = 2^l`, `d_a = 2^l`, `d_b = 0`, one obtains `z = 2^(l + 1)`, whose `l`-th bit is `0` despite `d_b ≤ d_a` (`Papers.arxiv_2211_11445.shiftedDiff_boundary_counterexample`). Under the strict bound `d_a, d_b < 2^l` (e.g., `2^l > m`), `z ∈ [1, 2^(l + 1))` and `z.testBit l = decide (d_b ≤ d_a)` (`Papers.arxiv_2211_11445.testBit_shiftedDiff_eq`).
3. **Bounded factor vs. mask naming and DGK sign convention (`main.tex:286-298, 420-427`, `arXiv:2211.11445`)**: In Section 3.2 (`z = (d_a - d_b) · R`), `main.tex:421-426` refers to the small divisor bounded by `m` as a candidate for `R` and writes `d_a - d_b = z / R`; formally, `|d_a - d_b| ≤ m` places `Δ = d_a - d_b` in `boundedDivisors m z` (`Papers.arxiv_2211_11445.diff_mem_boundedDivisors`), whereas a large random mask `R` exceeds `m` (`Papers.arxiv_2211_11445.large_mask_not_bounded_witness`), with `d_a - d_b = z / R` and `R = z / (d_a - d_b)` (`Papers.arxiv_2211_11445.maskedProduct_div_identities`). In Section 2.6–2.7 (`main.tex:286-298`), DGK zero-presence detects `w̄ > ρ̄` specifically for `ε = -1` with nonzero `ξ_j` (`Papers.arxiv_2211_11445.dgkHasZero_neg_one_iff`), whereas `ε = 1` detects `w̄ < ρ̄` (`Papers.arxiv_2211_11445.exists_dgkCoeff_eq_zero_iff_lt`) and `ε = 0` vanishes whenever the top bits match (`Papers.arxiv_2211_11445.dgkCoeff_zero_at_eps_zero_of_top_eq`); in `main.tex:279`, the index upper bound `t - 1` corresponds to `l - 1` in Equation (8).
