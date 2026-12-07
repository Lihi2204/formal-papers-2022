# Extinction of Multiple Populations and a Team of Die-Out Lyapunov Functions

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Naghmeh Akhavan and James A. Yorke, *"Extinction of multiple populations
and a team of Die-out Lyapunov functions"* (`arXiv:2203.01432`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Extinction of multiple populations and a team of Die-out Lyapunov functions*
- **Author(s)**: Naghmeh Akhavan, James A. Yorke
- **Copyright**: Copyright © 2023 Naghmeh Akhavan, James A. Yorke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.01432 (`arXiv:2203.01432v6`); DOI: https://doi.org/10.1137/22m1500253; *SIAM Journal on Applied Dynamical Systems* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, corollary, theorem, and worked example in the
compiled LaTeX source (`main.tex`, `arXiv:2203.01432`) is
formalized inside `namespace Papers.arxiv_2203_01432` and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms or unproved assumptions.
Numerical trajectory plots in the source figures are complemented by exact analytic proofs
(including an explicit smooth oscillating-resource witness for Figure `fig:3 half planes` Panel D
and concrete intended-domain trophic parameter witnesses for Table 1 and Figure `fg:14-trophic`).

General-purpose autonomous ODE limit-point exclusion theory (first-order and second-order Lyapunov
limit-point exclusion, hypersurface covers, and transverse zero-locus sign invariance) is factored
into reusable `PaperLib.Analysis.ODE.LyapunovLimit.{FirstOrder,HypersurfaceCover,SecondOrder}`
modules built directly on `Mathlib` and `TauCeti`, and minimal-support null vectors are bridged
directly to `Submodule.IsElementaryVector` in `PaperLib.LinearAlgebra.CircuitImbalance.Basic`.

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2203_01432.Defs` | Sections 1–6 definitions | `nonnegOrthant`, `posOrthant`, `lvVectorField`, `IsTrophic`, `IsLVTrajectory`, `IsGloballyAttractingTrappingRegion`, `trappingLyapunov`, `trappingRegion`, `resourceVectorField`, `IsBoundedPosResourceSolution`, `IsBoundedNonnegResourceSolution`, `IsDoublyBoundedSolution`, `DiesOutExponentially`, `IsDieOutLyapunov`, `nullSpace`, `logLyapunov`, `team`, `negTeam`, `kernelCoords` |
| `Papers.arxiv_2203_01432.TrappingRegion` | Section 6, `lem:quadratic`, Proposition `TLF`, Theorem 1 (`thm:trap`), necessity of `(T1)`, 2D predator-prey example | `quadratic_linear_upper_bound`, `trophic_trapping_lyapunov_ineq`, `gronwall_affine_upper_bound`, `trophic_trapping_lyapunov_prop`, `trophic_exists_globallyAttractingTrappingRegion`, `trophic_all_neg_growth_tendsto_zero`, `trophic_exists_global_lvTrajectory`, `trophic_exists_global_pos_lvTrajectory`, `trophic_iff_exists_trappingRegion_of_T2`, `predatorPrey2D_sharpness` |
| `Papers.arxiv_2203_01432.LimitPointExclusion` | Section 3 (`prop1`), Section 7 (`prop V double dot`), 1D `V(x) = sin x` example | `prop_firstOrder_no_limitPoint`, `prop_firstOrder_posOrthant_min_tendsto_zero`, `prop_firstOrder_dieOutLyapunov`, `prop_secondOrder_no_limitPoint`, `prop_secondOrder_posOrthant_min_tendsto_zero`, `example_oneDim_sin_secondLieDeriv_of_first_eq_zero`, `example_oneDim_sin_no_limitPoint`, `example_oneDim_sin_tendsto_atTop_or_atBot` |
| `Papers.arxiv_2203_01432.DieOutTeam` | Section 4 (`Lambda dot`, `fact positivity`, `lemma:die-out`, `cor1`, `fact T is lines`, `fact max a min b`, `fact T`), Theorem 2 (`thm:DieOut1`) | `lieDeriv_logLyapunov_resource`, `coord_eq_zero_or_pos_of_nonnegResourceSolution`, `posPartSum_pos_of_boundedPosSolution`, `lemma_dieOut_lyapunov`, `cor_doublyBounded_dotProduct_eq_zero`, `team_eq_finite_punctured_lines`, `ae_forall_team_dotProduct_ne_zero`, `fact_team_uniform_decay`, `fact_team_exists_disjoint_support`, `thm_dieOut_posOrthant`, `thm_dieOut_nonnegOrthant` |
| `Papers.arxiv_2203_01432.ThreeSpeciesResourceModel` | Section 2 example, Example 2 (`ex specific`, region `G`, Fig. `fig:3 half planes` Panels A, B, C, D) | `ex3x2_nullSpace_eq_span`, `ex3x2_constantZ_regionG_characterization`, `ex3x2_bifurcation_coexistence`, `ex3x2_panelA_x2_diesOut`, `ex3x2_panelB_min_x1_x3_diesOut`, `ex3x2_panelB_two_vertices`, `ex3x2_panelC_only_x2_persists`, `ex3x2_panelD_oscillating_witness` |
| `Papers.arxiv_2203_01432.ResourceExamples` | Example 1 (`ex:4D`), Example 3 (`ex: 2 7D`) | `ex3x1_pair_sign_dichotomy`, `ex3x1_two_fixed_predators_dieOut`, `ex5x2_finrank_ge_three`, `ex5x2_pluckerNullVec_mem_nullSpace`, `ex5x2_generic_ten_team_supports_witness` |
| `Papers.arxiv_2203_01432.TrophicEcosystems` | Bipartite trophic + die-out bridge, Table 1 4-species model (`fg:4-troph c`, `table:Symbol2`), 14-species ecosystem (`ex:26D`, `fg:14-trophic`) | `trophic_bipartite_subsystem_dieOut`, `trophic_bipartite_subsystem_dieOut_ae`, `table1_trophic_and_dieOut_joint_witness`, `table1_predators_1_and_3_dieOut`, `ecosystem14_general_trophic_dieOut`, `ecosystem14_concrete_joint_witness`, `ncard_support_image_team_of_generic`, `ecosystem14_generic_28_team_supports` |

## Formalization Notes

See [Formalization Notes](#formalization-notes). No statement errata were required.

Source: Naghmeh Akhavan and James A. Yorke, *"Extinction of multiple populations and a team of
Die-out Lyapunov functions"* (`arXiv:2203.01432`, *SIAM Journal on Applied Dynamical Systems*,
2023; compiled source `main.tex`).

### Statement Discrepancies

None. All mathematical theorems, propositions, lemmas, corollaries, and worked examples in the
compiled source were formalized directly with their stated hypotheses and conclusions under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
