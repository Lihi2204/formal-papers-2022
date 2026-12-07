# An Embedding Theorem for Uniform Measures on Topological Groups

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Pachl, *"An embedding theorem for uniform measures on topological
groups"* (`arXiv:2207.01956v4`, June 5, 2023).

## Source & Attribution

- **Title**: *An embedding theorem for uniform measures on topological groups*
- **Author(s)**: Jan Pachl
- **Copyright**: Copyright © 2022 Jan Pachl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.01956 (`arXiv:2207.01956v4`, dated June 5, 2023; initial submission July 5, 2022; `arXiv math.GR`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, intermediate lemmas, propositions, theorems, equations, and counterexamples in
`arXiv:2207.01956v4` — together with all cited foundational results from Pachl's *Uniform Spaces
and Measures* (2013) and Roelcke and Dierolf's *Uniform Structures on Topological Groups and Their
Quotients* (1981) used in the paper's proofs and completion diagrams — are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or unproved
hypotheses. Introductory/contextual prose remarks outside the theorem chain (specifically the
metrizable motivation citing Pachl `[5.28]` on identifying $\mathfrak{M}_u(X)$ with finite Radon
measures on complete metric spaces, and the remark citing Roelcke–Dierolf `[6.22]` that
$\mathsf{u_\vee} G / H$ may be strictly finer than $Q_\vee$) are motivational context not needed by
any proof. All declarations reside in `namespace Papers.arxiv_2207_01956`.

## Module Structure & Source Correspondence

| Module | Paper Section | Key Formalized Results |
| :--- | :--- | :--- |
| `Papers.arxiv_2207_01956.Pseudometrics` | Sections 2.1–2.2 | `IsPseudometric`, `inducedUniformSpace`, `uniformPseudometrics`, `spikeFun`, `hausdorffPseudometric`, `leftUniformity`, `rightUniformity`, `upperUniformity`, `lowerUniformity`, `IsNeutralSubgroup`, `quotientLeftUniformity`, `quotientRightUniformity`, `quotientSupUniformity`, `quotientInfUniformity`, Roelcke–Dierolf [5.28, 7.6, 7.7] (`quotientLeftUniformity_toTopologicalSpace_eq`, `quotientRightUniformity_eq_induced`, `quotientLeftUniformity_eq_induced`) |
| `Papers.arxiv_2207_01956.UniformMeasures` | Section 2.3 | `BoundedUniformContinuousFunction` ($U_b(X)$), `IsUEB`, `UbDual` ($U_b(X)^*$), Riesz–Kantorovich parts `posPart` and `negPart`, `uebUniformSpace`, `uebTopologicalSpace`, `weakUbTopologicalSpace`, Banach–Alaoglu compactness (`isCompact_nonneg_norm_le_weakUb`), `pointMass`, `molecularSubmodule`, `UniformMeasure` ($\mathfrak{M}_u(X)$), `PositiveUniformMeasure` ($\mathfrak{M}_u(X)^+$), `UniformMeasure.map`, `positiveUniformMeasureMap` |
| `Papers.arxiv_2207_01956.UniformMeasureProperties` | Section 2.3 (Pachl 2013, Ch. 6) | Pointwise continuity characterization on $\mathsf{UEB}(X)$ sets (`mem_uniformMeasureSet_iff_continuousOn_isUEB`), lattice stability (`posPart_mem_uniformMeasureSet`, `negPart_mem_uniformMeasureSet`), density of $\mathsf{Mol}(X)^+$ (`dense_positiveMolecularSet`), coincidence of $U_b(X)$-weak and $\mathsf{UEB}$ topologies on $\mathfrak{M}_u(X)^+$ (`isEmbedding_positiveUniformMeasure_weak_to_ueb`), infimum restriction criterion (`mem_uniformMeasureSet_inf_of_restrictions`) |
| `Papers.arxiv_2207_01956.UniformCompletion` | Sections 1 & 2.3 | Uniform embedding of point masses (`isUniformEmbedding_pointMass`), uniform completion $\widehat{X}$ (`UniformCompletion`), $\mathsf{UEB}$-completeness (`isComplete_uniformMeasureSet`, `completeSpace_uniformCompletion`), solid order-ideal property (`mem_uniformMeasureSet_of_abs_le`), functorial uniqueness (`UniformMeasure.map_unique`), induced completion embeddings and range intersection (`isEmbedding_uniformCompletionMap_of_positive`, `mem_uniformCompletionSet_of_isEmbedding_positive`, `theorem_embedgen_completion`) |
| `Papers.arxiv_2207_01956.GeneralEmbedding` | Section 3 | Lemma 3.1 (`lemma_suffcond`), Theorem 3.2 (`theorem_prep`), Theorem 3.3 (`theorem_embedgen`, `theorem_embedgen_injective`, `theorem_embedgen_isEmbedding_positive`, `theorem_embedgen_range_inter`) |
| `Papers.arxiv_2207_01956.GroupEmbedding` | Sections 1 & 4 | Bridges to `IsTopologicalGroup.twoSidedUniformSpace` and `IsTopologicalGroup.roelckeUniformSpace`, Lemma 4.1 (`lemma_spikef`, `lemma_spikef_right`), Theorem 4.2 and Diagram (1) (`theorem_embedgroup`, `theorem_embedgroup_roelcke`, `theorem_embedgroup_completion`), full-space non-embedding when $\mathsf{u_L} G \neq \mathsf{u_R} G$ (`not_isEmbedding_uniformMeasure_of_left_ne_right`), non-SIN instantiation on `Equiv.Perm ℕ` (`theorem_embedgroup_permNat`, `not_isEmbedding_uniformMeasure_permNat`) |
| `Papers.arxiv_2207_01956.QuotientEmbedding` | Sections 1, 2.2 & 5 | Lemma 5.1 (`lemma_spikefleft`), Lemma 5.2 (`lemma_estima`), Proposition 5.3 (`proposition_neutralequiv`), quotient preuniformity topologies and Hausdorffness [5.21, 5.28, 5.31(c)] (`quotientLowerUniformity_toTopologicalSpace_eq`, `t2Space_quotientRightUniformity`, `t2Space_quotientUpperUniformity`, `t2Space_quotientLeftUniformity`, `t2Space_quotientLowerUniformity`), Theorem 5.4 and Diagram (3) (`theorem_embedquot`, `theorem_embedquot_completion`), necessity of neutrality (`isNeutralSubgroup_iff_isEmbedding_positive_sup_to_left`), neutral and non-neutral closed subgroup witnesses in `Equiv.Perm ℕ` (`permStabilizerZero`, `permFixOddSubgroup`) |
| `Papers.arxiv_2207_01956.FreeUniformMeasures` | Section 6 | `UniformlyContinuousFunction` ($\mathsf{U}(X)$), `IsUE`, `FreeUniformMeasure` ($\mathfrak{M}_F(X)$), `PositiveFreeUniformMeasure` ($\mathfrak{M}_F(X)^+$), linear injection, topology-agreement biconditional, and bounded coincidence (`freeUniformMeasureToUniformMeasure_injective`, `ueTopologicalSpace_eq_induced_uebTopologicalSpace_iff`, `toUniformlyContinuousFunction_bijective_iff`, `freeUniformMeasureToUniformMeasure_bijective_of_forall_bounded`), general counterexample (`not_isEmbedding_positiveFreeUniformMeasureMap_right_to_lower`), Roelcke precompactness of `Equiv.Perm ℕ` (`totallyBounded_lowerUniformity_permNat`) and concrete counterexample (`not_isEmbedding_positiveFreeUniformMeasureMap_perm_nat`) |

## Formalization Notes

None. All definitions, lemmas, propositions, theorems, equations, and counterexamples in
`arXiv:2207.01956v4` are formalized faithfully without source errors.
