# Formalization of *Efficient Verification of Ground States of Frustration-Free Hamiltonians* (`arXiv:2206.15292v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following three statement discrepancies were identified while formalizing
Huangjun Zhu, Yunting Li, and Tianyi Chen, *"Efficient Verification of Ground States of
Frustration-Free Hamiltonians"*, `arXiv:2206.15292v3` (`EVGS.tex`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Each item below is
paired with a compiling counterexample theorem on genuine mathematical carriers and sharp repaired
theorems in `namespace Papers.arxiv_2206_15292`.

### 1. Positive-Denominator Guard in Lemma 1 (Eq. (9))

- **Source location**: `EVGS.tex:624–635` (`arXiv:2206.15292v3`), Lemma 1 (Eq. (9)).
- **Note**: Lemma 1 assumes `‖φ‖ > 0` for `φ = Q₁ Q₂ ⋯ Q_q ψ` (`‖ψ‖ = 1`) and states
  the chain
  `‖φ‖² ≤ ζ / (ε_φ + ζ) ≤ s² g̃ / (ε_φ + s² g̃) ≤ s² g² / (ε_φ + s² g²) ≤ g² / (ε_φ + g²)`,
  where `ε_φ = ⟨φ | H | φ⟩ / ‖φ‖²`. In the proof (`EVGS.tex:702–709`), the unconditional
  energy inequality `(ε_φ + ζ) ‖φ‖² ≤ ζ` is divided by `ε_φ + ζ`. If all projectors pairwise
  commute and `ψ` lies in the zero-energy ground space (`ker H`), then `φ = ψ ≠ 0`, `‖φ‖² = 1`,
  `ε_φ = 0`, and `ζ = g̃ = g = 0`, so every denominator in Eq. (9) vanishes.
- **Counterexample (`DetectabilityLemma.lean`)**:
  `Papers.arxiv_2206_15292.exists_commuting_groundState_detectability_boundary` exhibits `q = 1`,
  `P₀ = |0⟩⟨0|`, and `ψ = |1⟩` on `ℂ²` (`EuclideanSpace ℂ (Fin 2)`), giving `φ = |1⟩ ≠ 0`,
  `‖φ‖² = 1`, `ε_φ = 0`, `ζ = g̃ = g = 0`, and `ε_φ + g² = 0`.
- **Repairs (`DetectabilityLemma.lean`)**:
  - `detectability_energy_le` and `detectability_energy_le_sub_norm_sq` prove the unconditional
    energy inequality `Re ⟨φ, H φ⟩ ≤ ζ (1 - ‖φ‖²)`.
  - `detectability_lemma_zeta` proves the full four-step chain under `0 < ε_φ + ζ`, and
    `detectability_lemma` proves it under `0 < ε_φ` (which automatically holds in Eq. (12)
    `detectability_orth_groundSpace` and Lemma 2 `norm_sq_prod_reducedComplementProj_le`, where
    `ε_φ ≥ γ > 0`).

### 2. Missing Upper Bound on `γ` in the Linearized `γ / (6 m g²)` Bounds (`EVGS.tex:952`)

- **Source location**: `EVGS.tex:952` (Proof of Lemma 4), and the
  dependent linearized claims in Lemma 4 (Eq. (47), `EVGS.tex:917`), Theorem 1 (Eqs. (31) and (33),
  `EVGS.tex:801, 815`), and Eq. (37) (`EVGS.tex:850`).
- **Note**: At `EVGS.tex:952`, the proof of Lemma 4 asserts unconditionally that `γ ≤ 1` for
  a frustration-free Hamiltonian `H = ∑_{e ∈ E} P_e` of orthogonal projectors, and infers
  `γ / g² ≤ 1` so that `f_m(γ / g²) > γ / (6 g²)`. Because `H` is an unnormalized sum of
  projectors, `γ` can exceed `1` (up to `|E|`). Exact threshold analysis gives `x / 6 ≤ f_2(x)`
  iff `x ≤ 3` (`gapAuxFn_two_ge_div_six_iff`) and, for `m ≥ 3`, `x / 6 ≤ f_m(x)` iff
  `x ≤ 6 - 2√6 ≈ 1.101` (`gapAuxFn_three_ge_div_six_iff`, unified in
  `gapAuxFn_ge_div_six_of_le_threshold`). When `γ / g²` is large, both `f_m(γ / (s² g²)) / m`
  and the actual verification-operator spectral gaps fall strictly below `γ / (6 m g²)`,
  violating the linearized inequalities in Lemma 4, Theorem 1, and (on abstract
  `FrustrationFreeHam` instances) Eq. (37).
- **Counterexamples (`MainTheorems.lean`)**:
  - `Papers.arxiv_2206_15292.exists_highGap_frustrationFree_counterexample` constructs a
    frustration-free Hamiltonian `H` on the star graph `K_{1, 8}` acting on `ℂ³` with `g = 1`,
    `γ > 6`, and an optimal disjoint matching cover of size `m = 8` for which both
    `(1 / m) f_m(γ / (s² g²)) < γ / (6 m g²)` and `(1 / m) f_m(γ / g²) < γ / (6 m g²)`.
  - `Papers.arxiv_2206_15292.exists_highGap_spectralGap_div_six_counterexample` constructs an
    abstract 2-local simple graph `FrustrationFreeHam` of maximum degree `Δ = 2` (`m = 2`,
    `g = 1`, `49 ≤ γ`, `ν_E = 1` on `ℂ⁴`) whose ideal and uniform matching verification operators
    both have spectral gap `≤ 1`, directly refuting the unguarded linearized conclusions of
    Lemma 4 (`< γ / (6 m g²)`), Theorem 1 (`< ν_E γ / (6 m g²)`), and Eq. (37)
    (`< ν_E γ / (24 m (Δ - 1)²)`).
- **Repairs (`MainTheorems.lean`, `TwoLocalTensorProduct.lean`, `AKLTGlobalProtocols.lean`)**:
  - The nonlinear bounds `(1 / m) f_m(γ / (s² g²))` and `(1 / m) f_m(γ / g²)` hold
    unconditionally (`idealMatchingVerificationOp_spectralGap_ge`,
    `matchingVerificationOp_spectralGap_ge`, `aklt_matchingVerificationOp_spectralGap_ge`).
  - The general linearized `γ / (6 m g²)` bounds are proved with explicit `γ ≤ g²`
    (`idealMatchingVerificationOp_spectralGap_ge_div_six`,
    `matchingVerificationOp_spectralGap_ge_div_six`, `matchingVerificationOp_minSampleCount_le`),
    and the abstract 2-local bounds are proved with `2 ≤ Δ(G')` and `γ ≤ (2 Δ(G') - 2)²`
    (`matchingVerificationOp_spectralGap_twoLocal_ge`,
    `matchingVerificationOp_spectralGap_twoLocal_vizing_ge`,
    `exists_optimal_matchingVerificationOp_spectralGap_twoLocal_vizing_ge`).
  - On genuine multi-site tensor-product 2-local Hamiltonians acting on `⨂_{v ∈ V} ℂ^(dim v)`
    whose edge projectors commute with off-edge single-site operators `singleSiteOp v A`
    (`TwoLocalTensorProduct.lean`), `genuine_twoLocal_spectralGap_le_maxDegree` proves
    `γ ≤ Δ(G')` unconditionally (so `γ ≤ (2 Δ(G') - 2)²` for `2 ≤ Δ(G')`), making Eq. (37)
    and its Vizing corollaries unconditional (`matchingVerificationOp_spectralGap_genuineTwoLocal_ge`,
    `matchingVerificationOp_spectralGap_genuineTwoLocal_vizing_ge`,
    `exists_optimal_matchingVerificationOp_spectralGap_genuineTwoLocal_vizing_ge`).
  - For AKLT Hamiltonians `akltHam G'` specifically, `aklt_nonCommuteIndex_eq` proves
    `g(H_G) = 2 S_E - 2` (`EVGS.tex:1128`) unconditionally for all finite simple graphs, and
    `akltHam_spectralGap_le` proves `γ(H_G) ≤ 2 Δ(G') - 1` unconditionally for `1 ≤ Δ(G')` (so
    `γ ≤ (2 Δ(G') - 2)²` when `2 ≤ Δ(G')`, and `γ ≤ 1` when `Δ(G') = 1`), allowing
    `aklt_matchingVerificationOp_spectralGap_eq69` and
    `aklt_exists_matchingVerificationOp_spectralGap_eq69` (Eqs. (69)–(70)) to be proved
    unconditionally for all `1 ≤ Δ(G')`.

### 3. Nonzero Projector Guard in the Two-Projector Equality of Lemma 5 (Eq. (58))

- **Source location**: `EVGS.tex:988–997` (Lemma 5, Eq. (58)) and
  `EVGS.tex:1978` (Appendix B).
- **Note**: For `m = 2`, Eq. (58) states
  `1 - ‖(P₁ + P₂) / 2‖ = (1 - ‖P₁ P₂‖) / 2` for arbitrary orthogonal projectors `P₁, P₂`. When
  `P₁ = P₂ = 0`, the left-hand side equals `1` whereas the right-hand side equals `1 / 2`.
- **Counterexample (`QuantumUnionBound.lean`)**:
  `Papers.arxiv_2206_15292.exists_zero_proj_two_proj_gap_counterexample` witnesses `P₁ = P₂ = 0`
  on `ℂ²`, yielding `1 - ‖(P₁ + P₂) / 2‖ ≠ (1 - ‖P₁ P₂‖) / 2`.
- **Repairs (`QuantumUnionBound.lean`)**:
  - `one_sub_norm_avg_two_proj_ge` proves the lower bound `1 - ‖(P₁ + P₂) / 2‖ ≥ (1 - ‖P₁ P₂‖) / 2`
    unconditionally for all orthogonal projectors.
  - `one_sub_norm_avg_two_proj` proves exact equality under the explicit guard `P₁ ≠ 0 ∨ P₂ ≠ 0`,
    and `one_sub_norm_avg_two_proj_eq_iff` characterizes exact equality as equivalent to
    `P₁ ≠ 0 ∨ P₂ ≠ 0`.

## Source & Attribution

- **Title**: *Efficient Verification of Ground States of Frustration-Free Hamiltonians*
- **Author(s)**: Huangjun Zhu, Yunting Li, Tianyi Chen
- **Copyright**: Copyright © 2022 Huangjun Zhu, Yunting Li, Tianyi Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.15292 (`arXiv:2206.15292v3`); DOI: https://doi.org/10.22331/q-2024-01-10-1221; Quantum 8, 1221 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, lemmas, propositions, theorems,
and corollaries in `EVGS.tex` (`arXiv:2206.15292v3`), inside
`namespace Papers.arxiv_2206_15292`. Every declaration is proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized pillars and no `sorry`s.

Three minor statement discrepancies in `arXiv:2206.15292v3` required explicit domain guards
(positive-energy/denominator guards in Lemma 1, an upper bound on `γ` in the linearized `γ / (6 g²)`
bounds of Lemma 4 and Theorem 1, and excluding `P₁ = P₂ = 0` in the exact two-projector equality of
Lemma 5; for genuine tensor-product 2-local Hamiltonians Eq. (37) holds unconditionally via
`γ ≤ Δ(G')` in `TwoLocalTensorProduct.lean`, and the global AKLT matching bounds Eqs. (69)–(70)
likewise hold unconditionally for `1 ≤ Δ(G')` via `g = 2 S_E - 2` and `γ(H_G) ≤ 2 Δ(G') - 1`);
each is witnessed by a concrete counterexample theorem under standard Lean axioms and documented in
`## Formalization Notes`.

Empirical benchmark plots (`Fig. 2`), historical literature comparisons (`Appendix E`), and
platonic-solid / multi-qubit literature examples cited from prior works (`EVGS.tex:1112–1114`) are
non-theorem comparative prose; ground-state uniqueness on connected graphs (`EVGS.tex:1034`, cited
from `[KiriK09, KoreX10]`) is explicitly remarked at `EVGS.tex:753` as unnecessary for the
verification results, while frustration-freeness of the AKLT Hamiltonian on arbitrary finite simple
graphs (`aklt_nontrivial_groundSpace`) is proved directly from the valence-bond state.

## Module Map

| Module | Paper Sections / Labels | Key Declarations |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2206_15292/Preliminaries.lean) | Sec. 2 (`sec:Pre`, `eq:PassProb`, `eq:PassProbSS`, `eq:TestNum`, `eq:Homo`, `eq:Hamiltonian`) | `loewnerLE`, `IsOrthProj`, `IsSubspaceTest`, `verificationOp`, `subspaceSpectralGap`, `infidelity_passProb_le`, `exists_state_infidelity_passProb_eq`, `minSampleCount_le_div`, `IsHypergraphMatchingCover`, `chromaticIndex_eq_sInf_matchingCover`, `vizing_chromaticIndex_bounds`, `FrustrationFreeHam` |
| [`TwoProjectorBound.lean`](Papers/arxiv_2206_15292/TwoProjectorBound.lean) | Lemma 3 (`lem:PQUB`, `eq:PQUB`), App. A (`app:lem:PQUBproof`) | `nonUnitSingularBound`, `nonUnitSingularBound_lt_one`, `nonUnitSingularBound_eq_sSup_singularValues`, `norm_proj_mul_one_sub_le` |
| [`QuantumUnionBound.lean`](Papers/arxiv_2206_15292/QuantumUnionBound.lean) | Lemma 5 (`lem:GapSumProd`, `eq:GapSumProd`, `eq:GapSumProd2`), App. B (`app:lem:GapSumProdproof`) | `quantumUnionBound_symm`, `one_sub_norm_avg_proj_ge`, `one_sub_norm_avg_two_proj_ge`, `one_sub_norm_avg_two_proj`, `one_sub_norm_avg_two_proj_eq_iff`, `exists_proj_saturation_gapSumProd`, `exists_zero_proj_two_proj_gap_counterexample` |
| [`DetectabilityLemma.lean`](Papers/arxiv_2206_15292/DetectabilityLemma.lean) | Sec. 3 (`sec:DL`), Lemma 1 (`lem:DL`, `eq:DL`), Eq. (12) (`eq:DLO`), Lemma 2 (`lem:DLnorm`, `eq:DLnorm`) | `detectability_energy_le`, `detectability_lemma_zeta`, `detectability_lemma`, `exists_commuting_groundState_detectability_boundary`, `detectability_orth_groundSpace`, `norm_sq_prod_reducedComplementProj_le`, `norm_sq_prod_coarseComplementProj_le` |
| [`VerificationGap.lean`](Papers/arxiv_2206_15292/VerificationGap.lean) | Sec. 4.1 (`sec:EVGS`, `eq:betanue`, `eq:TestMatch`, `eq:Omega0`, `eq:nunup`) | `loewnerLE_prod_le_avg_of_commute`, `IsLocalBondProtocol`, `matchingTestOp`, `matchingTestOp_apply_eq_self_iff`, `uniformMatchingVerificationOp_spectralGap_ge` |
| [`ColoringProtocol.lean`](Papers/arxiv_2206_15292/ColoringProtocol.lean) | Sec. 4.4, Theorem 2 (`thm:SpectralGap2`, `eq:SpectralGapColor`, `eq:SpectralGapColor2`) | `edgeColoringWeights`, `coloringVerificationOp_spectralGap_ge`, `coloringVerificationOp_spectralGap_eq_trivial`, `coloringVerificationOp_spectralGap_twoLocal_ge` |
| [`MainTheorems.lean`](Papers/arxiv_2206_15292/MainTheorems.lean) | Secs. 4.2–4.3, `eq:fx`, Lemma 4 (`lem:SpectralGap`), Theorem 1 (`thm:SpectralGap`, `eq:SpectralGapMat`, `eq:TestNumUB`, `eq:SpectralGapMat2local`) | `gapAuxFn`, `gapAuxFn_two_ge_div_six_iff`, `gapAuxFn_three_ge_div_six_iff`, `gapAuxFn_ge_div_six_of_le_threshold`, `idealMatchingVerificationOp_spectralGap_ge`, `idealMatchingVerificationOp_spectralGap_ge_div_six`, `matchingVerificationOp_spectralGap_ge`, `matchingVerificationOp_spectralGap_ge_div_six`, `matchingVerificationOp_minSampleCount_le`, `exists_highGap_frustrationFree_counterexample`, `exists_highGap_spectralGap_div_six_counterexample`, `matchingVerificationOp_spectralGap_twoLocal_vizing_ge`, `exists_optimal_matchingVerificationOp_spectralGap_twoLocal_vizing_ge` |
| [`TwoLocalTensorProduct.lean`](Papers/arxiv_2206_15292/TwoLocalTensorProduct.lean) | Sec. 2.4 (`EVGS.tex:605`), Sec. 4.2 (`eq:SpectralGapMat2local`, `EVGS.tex:849–857`) | `singleSiteOp`, `invariant_under_singleSiteOp_trivial`, `genuine_twoLocal_spectralGap_le_maxDegree`, `matchingVerificationOp_spectralGap_genuineTwoLocal_ge`, `matchingVerificationOp_spectralGap_genuineTwoLocal_vizing_ge`, `exists_optimal_matchingVerificationOp_spectralGap_genuineTwoLocal_vizing_ge`, `genuine_twoLocal_nonvacuity_witness` |
| [`AKLTDesign.lean`](Papers/arxiv_2206_15292/AKLTDesign.lean) | Sec. 5 & App. C (`eq:pmer`, `eq:f2jmudesign`) | `Sphere3`, `spinCoherentPlus`, `spinCoherentMinus`, `spinOpDir`, `symmetrizeSphereMeasure`, `IsSphericalDesign`, `sphereFramePotential_even_ge`, `isSphericalDesign_symmetrize_iff_even_framePotential` |
| [`AKLTBond.lean`](Papers/arxiv_2206_15292/AKLTBond.lean) | Sec. 5 & App. C, Prop. 1 (`pro:numu`), Eq. (`eq:Omegaiso`), Lemma 6 (`lem:trOmegamu2LB`), Lemma 7 (`lem:ErEsOverlap`) | `BondSpace`, `bondTestProj`, `bondVerificationOp`, `subspaceSpectralGap_bondVerificationOp_concave`, `subspaceSpectralGap_bondVerificationOp_map_orth`, `bondVerificationOp_isotropic`, `subspaceSpectralGap_bondVerificationOp_le_isotropic`, `bondVerificationOp_sub_sq_trace_ge`, `bondTestProj_sub_overlap_trace` |
| [`AKLTTheorem.lean`](Papers/arxiv_2206_15292/AKLTTheorem.lean) | Sec. 5, Theorem 3 (`thm:homoDesignGen`, `eq:MP_e`), `EVGS.tex:1086, 1111, 2061-2065` | `aklt_bond_homogeneous_design_tfae`, `subspaceSpectralGap_bondVerificationOp_eq_iff_isSphericalDesign`, `isSphericalDesign_symmetrize_odd_iff_even`, `GraphSpinSpace`, `liftBondOp`, `trace_bondLowSpinProj`, `trace_bondTestProj_mul` |
| [`AKLTGraphProtocol.lean`](Papers/arxiv_2206_15292/AKLTGraphProtocol.lean) | Sec. 5 (`sec:AKLT`, `H_G = ∑_e P_e`) | `akltEdgeProj`, `akltEdgeBondOp`, `aklt_nontrivial_groundSpace`, `akltHam`, `akltLocalBondProtocol`, `akltEdgeBondOp_subspaceSpectralGap_eq_iff_isSphericalDesign`, `akltEdgeProj_not_commute_of_adj` |
| [`AKLTGlobalProtocols.lean`](Papers/arxiv_2206_15292/AKLTGlobalProtocols.lean) | Sec. 5, Eqs. (69)–(72) (`eq:SpectralGapAKLT`) | `akltMaxTwoEdgeSpin`, `aklt_nonCommuteIndex_le`, `aklt_nonCommuteIndex_eq`, `akltHam_spectralGap_le`, `aklt_minBondSpectralGap_eq`, `aklt_matchingVerificationOp_spectralGap_eq69`, `aklt_exists_matchingVerificationOp_spectralGap_eq69`, `aklt_coloringVerificationOp_spectralGap_eq71`, `aklt_exists_coloringVerificationOp_spectralGap_eq71`, `aklt_triangle_nonvacuity_witness` |

## Canonical Foundations Reused

- **Hypergraphs, edge colorings, and Vizing's theorem**: built on `TauCeti.Combinatorics.Hypergraph.Basic`,
  `PaperLib.Combinatorics.Hypergraph.Defs`, `PaperLib.Combinatorics.Hypergraph.EdgeColoring`,
  and `PaperLib.Combinatorics.EdgeColoring.Vizing` (`SimpleGraph.colorable_lineGraph_maxDegree_add_one`).
- **Isotropic sphere measure and beta integrals**: built on `TauCeti.Probability.Distributions.Uniform.Sphere.Basic`,
  `TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate`, and `TauCeti.Probability.Distributions.Beta.Basic`.
- **Hilbert spaces, orthogonal projections, trace, and Rayleigh quotients**: built on
  `Mathlib.Analysis.InnerProductSpace.*` (`EuclideanSpace`, `WithLp`, `InnerProductSpace.rankOne`,
  `Submodule.starProjection`, `LinearMap.trace`, `IsSelfAdjoint`).

## Intended-Domain Non-Vacuity

- `Papers.arxiv_2206_15292.aklt_triangle_nonvacuity_witness` in [`AKLTGlobalProtocols.lean`](Papers/arxiv_2206_15292/AKLTGlobalProtocols.lean)
  constructs a joint non-degenerate witness on the complete triangle graph `K₃` with the isotropic
  distribution on `S²` (`Δ(K₃) = 2`, `2 S_E = 4`, `ν_E = 2 / 5`, `1 ≤ g ≤ 2`, `0 < γ ≤ 4 = (2 Δ - 2)²`,
  and a 3-edge-coloring achieving both global AKLT matching and coloring bounds simultaneously).
- `Papers.arxiv_2206_15292.genuine_twoLocal_nonvacuity_witness` in [`TwoLocalTensorProduct.lean`](Papers/arxiv_2206_15292/TwoLocalTensorProduct.lean)
  constructs a joint non-degenerate witness for the genuine tensor-product 2-local setting on a
  3-qubit path graph (`Δ = 2`, `1 ≤ g`, `0 < γ ≤ 2`).
