# Contradictory Predictions with Multiple Agents (`arXiv:2211.02446v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Contradictory predictions with multiple agents*
- **Author(s)**: Stanisław Cichomski, Adam Osękowski
- **Copyright**: Copyright © 2022 Stanisław Cichomski, Adam Osękowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.02446 (`arXiv:2211.02446v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes Stanisław Cichomski and Adam Osękowski, *"Contradictory predictions with multiple agents"* (`arXiv:2211.02446v1`), inside `namespace Papers.arxiv_2211_02446`. Every definition, proposition, lemma, corollary, example, and theorem in the compiled preprint is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional megatheorem axioms or unproved conditional hypotheses.

For an integer $n \ge 2$, a sequence $(X_1, \dots, X_n)$ of real-valued random variables on a probability space $(\Omega, \mathcal{F}, \mathbb{P})$ is *coherent* (`IsCoherent`) if there exist sub-$\sigma$-algebras $\mathcal{G}_1, \dots, \mathcal{G}_n \le \mathcal{F}$ and a measurable event $A \in \mathcal{F}$ such that $X_j = \mathbb{P}(A \mid \mathcal{G}_j)$ almost surely for all $j$. Both the supremum formulations over probability spaces (`contradictoryProbSup`, `expectedMaxDiffSup`) and the universe-polymorphic individual inequalities on arbitrary probability spaces $(\Omega, \mathbb{P})$ (`prob_maxDiff_ge_le`, `prob_abs_sub_ge_le`, `integral_maxDiff_le_expectedMaxDiffBound`, `expected_abs_sub_le_half`) are established.

## Module & Result Correspondence

| Source item (`arXiv:2211.02446v1`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Coherence eq. (1.1), `\mathcal{C}(n,m)`, `\mathcal{C}'(n,m)`, Bellman `\Phi`, `\Psi` | `maxDiff`, `IsCoherentWitness`, `IsCoherent`, `IsBoundedCardCoherent`, `IsSymmCoherent`, `IsAdmissibleSeq`, `seqWeight`, `bellmanPhi`, `bellmanPsi`, `contradictoryProbSup`, `boundedCardProbSup`, `symmProbSup`, `expectedMaxDiffSup` | `Defs.lean` |
| Step-function classes `\Lambda(k)`, `\Lambda^\delta(k)`, ratio `\phi` | `HalfOpenInterval`, `IsRightContStepFun`, `IsLambdaPair`, `IsLambdaDeltaPair`, `lambdaProbSup`, `lambdaDeltaProbSup`, `centreRatioSup` | `StepFunctions.lean` |
| Theorem 1.1, eq. (1.2) | `thm_contr`, `prob_abs_sub_ge_le` | `MainTheorems.lean` |
| Theorem 1.2, eq. (1.3) | `thm_contrN`, `prob_maxDiff_ge_le`, `exists_boundedCardCoherent_maxDiff_ge_eq` | `MainTheorems.lean` |
| Theorem 1.3, eq. (1.4) & two-agent expectation bound | `expectedMaxDiffBound`, `thm_obj`, `integral_maxDiff_le_expectedMaxDiffBound`, `expected_abs_sub_le_half`, `expectedMaxDiffSup_two` | `ExpectedMaxDiff.lean` |
| Proposition 2.1, eq. (2.1) | `exists_boundedCardCoherent_approx`, `prop_discr` (`Symmetrization.lean`); `boundedCardProbSup_eq` (`MainTheorems.lean`) | `Symmetrization.lean`, `MainTheorems.lean` |
| Lemma 2.2 | `lemma_lemat`, `measureReal_inter_compl_of_ae_condExp` | `Symmetrization.lean` |
| Proposition 2.3 | `symmMeasure`, `symmVar`, `symmEvent`, `symmSigma`, `prop_symm_i`, `prop_symm_ii`, `prop_symm_iii`, `prop_symm_iv`, `isSymmCoherent_symm` | `Symmetrization.lean` |
| Corollary 2.4, eq. (2.2) | `cor_reduction` (`Symmetrization.lean`); `boundedCardProbSup_eq_two_mul_symmProbSup`, `symmProbSup_eq` (`MainTheorems.lean`) | `Symmetrization.lean`, `MainTheorems.lean` |
| Proposition 2.5 | `prop_lamb` | `StepReduction.lean` |
| Proposition 2.6 | `prop_lambDelta` | `StepReduction.lean` |
| Lemma 2.7 | `lemma_centre`, `volume_L_lt_le_of_isLambdaDeltaPair` | `BellmanEvaluation.lean` |
| Forest `\mathcal{T}_{(H,L)}` construction | `BellmanForest`, `BellmanForest.toSimpleGraph`, `BellmanForest.toSimpleGraph_isForest`, `bellmanForest` | `BellmanForest.lean` |
| Example 3.1, eq. (3.1) | `exampleH`, `exampleL`, `example_mem_lambdaDelta`, `exampleBellmanForest`, `example_root_region_eq`, `example_measure_constraint` | `ForestPartition.lean` |
| Proposition 3.1 (forest partition of `\{H > 1/2\}`) | `BellmanForest.pairwiseDisjoint_subtype`, `BellmanForest.volume_symmDiff_eq_zero`, `prop_forest_disjoint_union` | `ForestPartition.lean` |
| Proposition 3.2 (`\phi = \sup_{x \in [\delta,1]} \Phi(x)`) | `prop_centreRatioSup_eq_sup_bellmanPhi` | `BellmanEvaluation.lean` |
| Proposition 3.3, eq. (3.12) & `\Phi = \Psi` | `prop_bellman_recurrence`, `bellmanPhi_eq_bellmanPsi` | `BellmanEvaluation.lean` |
