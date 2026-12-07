# Mardesic factorization theorem for asymptotic dimension (`arXiv:2203.03274v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of **Jerzy Dydak, Michael Levin, and Jeremy Siegert**, *Mardesic factorization theorem for asymptotic dimension* (`arXiv:2203.03274v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: Mardesic factorization theorem for asymptotic dimension
- **Authors**: Jerzy Dydak, Michael Levin, Jeremy Siegert
- **Copyright**: Copyright © 2022 Jerzy Dydak, Michael Levin, and Jeremy Siegert, retained under CC BY 4.0
- **Source**: <https://arxiv.org/abs/2203.03274> (`arXiv:2203.03274v1`, submitted 7 March 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>, legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties as stated in Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2203_03274/` and `Papers/arxiv_2203_03274.lean`, together with `README.md`, are an AI-generated Lean 4 formalization adapted from `arXiv:2203.03274v1`. All mathematical definitions, claims, propositions, and theorems have been translated into formalized Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, lemma, proposition, claim, and theorem in `main.tex` (`arXiv:2203.03274v1`) is formalized in `namespace Papers.arxiv_2203_03274` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Coarse structures, asymptotic dimension (`CoarseSpace.asymptoticDim`, `CoarseSpace.HasAsymptoticDimLE`), topological weight (`TopologicalSpace.topologicalWeight`), and the Urysohn universal metric space (`Metric.UrysohnSpace`) are instantiated directly on canonical `Mathlib` and `PaperLib` types.

## Section-to-Module Mapping

| Paper Section / Result | Label | Lean Module | Main Declarations |
|:--- |:--- |:--- |:--- |
| Section 1: Coarse definitions & equivalences | — | `Papers/arxiv_2203_03274/Defs.lean` | `IsCoarselyContinuous`, `IsCoarselyClose`, `IsCoarseEquiv`, `IsCoarseEmbedding`, `HasAsdimLE`, `isCoarselyContinuous_iff_isBornologous`, `isCoarselyClose_iff`, `isCoarseEquiv_iff`, `isCoarseEmbedding_iff`, `hasAsdimLE_iff_hasAsymptoticDimLE` |
| Section 2, Proposition 2.1: Lebesgue colorings |  | `Papers/arxiv_2203_03274/Defs.lean` | `exists_lebesgue_coloring`, `exists_lebesgue_coloring_pointed` |
| Section 2, Definitions 2.2–2.3 & Proposition 2.4 |  | `Papers/arxiv_2203_03274/Defs.lean` | `WitnessesAsymptoticDimLE`, `RespectsBasepoint`, `DefinesAsymptoticDimLE`, `SeparatesPoints`, `exists_witnessing_sequence`, `exists_witnessing_sequence_pointed`, `WitnessesAsymptoticDimLE.definesAsymptoticDimLE` |
| Section 2, Proposition 2.5: Witness metric $d_{\mathcal{F}}$ |  | `Papers/arxiv_2203_03274/WitnessMetric.lean` | `witnessDistNat`, `witnessMetricSpace`, `witnessMetric_isBoundedCover`, `witnessMetric_hasLebesgueNumberGE`, `witnessMetric_isScaleDisjointFamily`, `witnessMetric_hasAsdimLE`, `witnessMetric_id_isCoarseEquiv` |
| Section 3, Proposition 3.1: Wedge sum $\bigvee_\alpha X^\alpha$ |  | `Papers/arxiv_2203_03274/UniversalSpace.lean` | `Wedge`, `wedgeIncl`, `wedgeCovers`, `wedge_separatesPoints`, `wedge_definesAsymptoticDimLE`, `wedge_isCoarseEmbedding`, `wedge_to_coarselyContinuous` |
| Section 1 & Section 3, Theorem 1.2: Universal separable metric space |  | `Papers/arxiv_2203_03274/UniversalSpace.lean` | `universal_separable_asymptoticDim_space` |
| Section 4, Proposition 4.1: Exact factorization from coarsely close maps |  | `Papers/arxiv_2203_03274/FactorizationSplit.lean` | `factorizationGraph`, `factorization_of_coarselyClose_lift`, `factorization_of_coarselyClose` |
| Section 4, Claim 4.2: Inductive $\dagger$-conditions |  | `Papers/arxiv_2203_03274/DaggerConditions.lean` | `FactorizationSetup.splitSetBy`, `FactorizationSetup.Fp`, `Dagger1`–`Dagger5`, `dagger_conditions` |
| Section 4, Claim 4.3: Stabilized limit covers $\mathcal{F}_{ij}$ |  | `Papers/arxiv_2203_03274/Factorization.lean` | `FactorizationSetup.flimCell`, `FactorizationSetup.Flim`, `FactorizationSetup.Flim_refines`, `FactorizationSetup.Flim_definesAsymptoticDimLE` |
| Section 4, Claim 4.4: Coarsely close factorization on separated subspace |  | `Papers/arxiv_2203_03274/Factorization.lean` | `mardesic_factorization_coarselyClose` |
| Section 1 & Section 4, Theorem 1.1: Mardesic factorization theorem |  | `Papers/arxiv_2203_03274/Factorization.lean` | `mardesic_factorization_of_hasAsdimLE`, `mardesic_factorization` |
