# A Ptolemaic Partitioning Mechanism (`arXiv:2208.09324`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical theory in Richard Connor's *A Ptolemaic
Partitioning Mechanism* (`arXiv:2208.09324v1`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Source & Attribution

- **Title**: *A Ptolemaic Partitioning Mechanism*
- **Author(s)**: Richard Connor
- **Copyright**: Copyright © 2022 Richard Connor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.09324v1 (`arXiv:2208.09324v1`); DOI: https://doi.org/10.1007/978-3-031-17849-8_12
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, metric-space subclass relations, 2D
projection and planar circle–hyperbola geometry, partitioning exclusion proofs, and mechanism
comparisons from Sections 1–4 and Appendix A of `arXiv:2208.09324`. The empirical MATLAB
benchmarks and experimental exclusion plots in Sections 4.1–4.3 are outside the scope of formal
proof, while every mathematical claim underlying those comparisons (including the `τ = 1 / 2`
collapse to hyperplane exclusion, Hilbert dominance over hyperplane exclusion, strict
incomparability of Ptolemaic and Hilbert exclusion, and soundness and strict dominance of the
hybrid and multi-pivot mechanisms) is formally proved.

All public declarations reside in `namespace Papers.arxiv_2208_09324`, exported via
`Papers/arxiv_2208_09324.lean` (with submodules under `Papers/arxiv_2208_09324/`). Following
footnote 3 (`main.tex:202–204`), `proj2D` places `p₀` at `(0, 0)` and `p₁` at `(dist p₀ p₁, 0)`
in the upper half-plane. Exclusion inequalities follow the formal definitions in Table 2
(`main.tex:136`), Section 2.1 (`main.tex:359`), Section 3 (`main.tex:419`), and Appendix A
(`main.tex:619`) (`d(q', p₁) - d(q', p₀) > t / τ`, rather than the typographical
`d(q', p₀) - d(q', p₁) > τ t` printed in the captions of Figures 3 and 7 at `main.tex:341, 610`),
and simultaneous exclusion with `S₃` covers both `S₁` and `S₂`
(`exists_simultaneous_exclude_part3`, clarifying "`S₃` or `S₃`" at `main.tex:425`).

### Module Overview

| Module | Contents | Source Sections |
| :--- | :--- | :--- |
| `Papers.arxiv_2208_09324.MetricClasses` | `IsPtolemaic`, `IsSupermetric`, Ptolemaic filtering lower bound, Hilbert/inner-product embeddability, strict separation via `Tripod4`, CAT(0)/Hadamard spaces being Ptolemaic, Blumenthal's theorem for square-root metrics | Sections 1.2–1.3 (`main.tex:148–174`) |
| `Papers.arxiv_2208_09324.Projection2D` | Upper half-plane 2D projection `proj2D`, distance preservation and uniqueness, four-point lower bound, circle–hyperbola defect identity, co-circular equality, unique closest point on the hyperbola, tangent perpendicularity and negative slope, Appendix A radius/slope bounds and ball–region separation | Sections 1.4, 2.1, Appendix A (`main.tex:187–371`, `604–658`) |
| `Papers.arxiv_2208_09324.PartitionMechanism` | Query solutions and sound exclusion, Table 2 Rows 1–5, Section 3 ternary partition `{S₁, S₂, S₃}` and exclusion rules, `main.tex:420` boundary counterexample and sharp repairs, `τ = 1 / 2` collapse, Hilbert vs. hyperplane dominance, Ptolemaic vs. Hilbert incomparability, hybrid and multi-pivot exclusion | Sections 1.1, 2.1, 3, 4 (`main.tex:42–143`, `357–427`, `537–589`) |

## Main Formalized Results

### Metric Space Hierarchy (`Papers/arxiv_2208_09324/MetricClasses.lean`)

- `Papers.arxiv_2208_09324.IsPtolemaic.ptolemaic_lower_bound`: Ptolemaic filtering lower bound
  `|(A * D - B * C)| / K ≤ dist q s` (`main.tex:165, 193, 206`).
- `Papers.arxiv_2208_09324.isSupermetric_of_innerProductSpace` &
  `Papers.arxiv_2208_09324.isSupermetric_of_isometry_innerProductSpace`: every real inner
  product space, and any metric space isometrically embeddable into one, has the four-point
  property (`main.tex:151, 171`).
- `Papers.arxiv_2208_09324.IsSupermetric.isPtolemaic` &
  `Papers.arxiv_2208_09324.exists_isPtolemaic_not_isSupermetric`: supermetric implies Ptolemaic,
  strictly separated by the four-point star metric `Tripod4` (`main.tex:173`).
- `Papers.arxiv_2208_09324.isPtolemaic_of_completeCAT0Space` &
  `Papers.arxiv_2208_09324.isPtolemaic_of_isCATZeroSpace`: every Hadamard space
  (`Cslib.CompleteCAT0Space`) and every CAT(0) geodesic space (`TauCeti.IsCATZeroSpace`) is
  Ptolemaic (`main.tex:153`).
- `Papers.arxiv_2208_09324.isSupermetric_snowflaking_half` &
  `Papers.arxiv_2208_09324.isPtolemaic_snowflaking_half`: for any pseudometric space `U`, its
  square-root metric `Metric.Snowflaking U (1 / 2)` is supermetric and Ptolemaic (`main.tex:156`).

### 2D Projection and Circle–Hyperbola Geometry (`Papers/arxiv_2208_09324/Projection2D.lean`)

- `Papers.arxiv_2208_09324.dist_proj2D_left`, `dist_proj2D_right`, `eq_proj2D_of_dist_eq`:
  existence, distance preservation, and upper half-plane uniqueness of the 2D projection
  (`main.tex:200–204`).
- `Papers.arxiv_2208_09324.dist_proj2D_le_dist` & `ptolemaic_lower_bound_proj2D`: four-point
  lower bound `dist (proj2D p₀ p₁ q) (proj2D p₀ p₁ s) ≤ dist q s` and planar Ptolemaic bound
  (`main.tex:175–176, 193, 204–206`).
- `Papers.arxiv_2208_09324.dist_eq_tau_mul_sub_of_cocircular` &
  `isUniqueMin_hyperbola_of_cocircular`: co-circular equality `dist q s = τ * (B - A)` and
  unique closest point property of `q` on the left-hand hyperbola branch (`main.tex:283, 312, 321`).
- `Papers.arxiv_2208_09324.fderiv_hyperbolaFn_hyperbolaTangent_eq_zero`,
  `hyperbolaTangent_neg_slope`, & `inner_bisector_sub_hyperbolaTangent_eq_zero`: strict negativity
  of the hyperbola tangent slope and orthogonality of `s - q` to the hyperbola tangent at `q`
  (`main.tex:321–324, 649`).
- `Papers.arxiv_2208_09324.appendixA_radius_lt`, `appendixA_slope_lt`, &
  `appendixA_ball_disjoint_static_region`: Appendix A radius comparison `dist q s < dist p₀ s`,
  chord-slope inequality, and separation of the static region `S` from every open ball `B(q', dist q s)`
  centered on the hyperbola (`main.tex:622–657`), inhabited by the concrete `τ = 1.3` witness
  `exists_cocircular_witness`.

### Partitioning Mechanisms and Hybrid Exclusion (`Papers/arxiv_2208_09324/PartitionMechanism.lean`)

- `Papers.arxiv_2208_09324.pivotInner_exclusion`, `pivotOuter_exclusion`,
  `hyperplane_exclusion`, `hilbert_exclusion`, & `ptolemaic_row5_exclusion`: soundness of all
  five rows of Table 2 (`main.tex:95–143`).
- `Papers.arxiv_2208_09324.ptolemaicPart_union`, pairwise disjointness lemmas,
  `ptolemaicExclude1_sound`, `ptolemaicExclude2_sound`, `ptolemaicExclude3_sound`, &
  `ptolemaicExcluded_sound`: exact ternary partition and soundness of the Section 3 mechanism
  (`main.tex:406–422`), plus simultaneous exclusion witnesses (`exists_simultaneous_exclude_part3`)
  and non-vacuity on the non-supermetric Ptolemaic space `Tripod4`
  (`ptolemaicExcluded_tripod4_witness`).
- `Papers.arxiv_2208_09324.ptolemaicPart3_eq_empty_of_tau_le_half`, `ptolemaicPart1_tau_half`,
  `ptolemaicPart2_tau_half`, `ptolemaicExclude1_tau_half_iff`, `ptolemaicExclude2_tau_half_iff`:
  exact reduction of the ternary Ptolemaic mechanism (including the triangle-inequality branch) to
  traditional hyperplane partitioning at `τ = 1 / 2` (`main.tex:554, 559`).
- `Papers.arxiv_2208_09324.hilbert_dominates_hyperplane`,
  `exists_hilbert_excluded_not_ptolemaic`, `exists_ptolemaic_excluded_not_hilbert`,
  `hybridExcluded_sound`, `exists_hybrid_strictly_larger`, `multiPivotHybridExcluded_sound`,
  `card_pivotPairs_eq_choose`, & `pivotPair_counts_paper`: exact dominance, strict
  incomparability, single-query strict improvement of the hybrid mechanism over both Hilbert and
  Ptolemaic alone, and soundness of multi-pivot aggregation (`main.tex:537–589`).

## Formalization Notes

- **Boundary case in the `S₂` exclusion inequality (`main.tex:420`, `arXiv:2208.09324`)**:
  In Section 3, the printed exclusion condition for
  `S₂ = {s ∈ S | d(s, p₀) < d(s, p₁) ∧ d(s, p₁) ≥ τ K}` uses a non-strict inequality
  `A - B ≥ t / τ` (whereas `S₁` on `main.tex:419` and Table 2 Row 5 on `main.tex:136` use the
  strict inequality `>`). Because `d(s, p₀) < d(s, p₁)` is strict, the non-strict condition
  holds everywhere except at the boundary query `q = p₁` (where `B = d(q, p₁) = 0`) when
  `τ > 1 / 2` and `t = τ K`: in that case any point `s ∈ S₂` with `d(s, p₁) = τ K` satisfies
  `A - B = K = t / τ` yet `d(q, s) = d(p₁, s) = τ K = t`, so `s` is a valid solution to the
  closed-ball range query `{s ∈ S | d(q, s) ≤ t}`.
  - Counterexample (under standard Lean axioms, for every `τ > 1 / 2` in
    `EuclideanSpace ℝ (Fin 2)`): `Papers.arxiv_2208_09324.ptolemaicExclude2Literal_counterexample`.
  - Sharp repairs: replacing `≥` by the symmetric strict inequality `A - B > t / τ`
    (`Papers.arxiv_2208_09324.ptolemaicExclude2_sound`, matching Table 2 Row 5 and `S₁`), or
    retaining the literal weak inequality `A - B ≥ t / τ` under either `0 < dist q p₁`
    (`Papers.arxiv_2208_09324.ptolemaicExclude2Literal_sound_of_dist_pos`) or `0 < τ ≤ 1 / 2`
    (`Papers.arxiv_2208_09324.ptolemaicExclude2Literal_sound_of_tau_le_half`).
