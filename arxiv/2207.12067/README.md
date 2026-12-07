# Formalization of `arXiv:2207.12067v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor mathematical discrepancies identified in the compiled LaTeX source of Hamza Keurti, Hsiao-Ru Pan, Michel Besserve, Benjamin F. Grewe, and Bernhard Schölkopf, *Homomorphism Autoencoder -- Learning Group Structured Representations from Observed Transitions* (`arXiv:2207.12067v3`), together with compiling Lean counterexamples and sharp amended formulations.

### 1. Definition of Faithful Group Action (Appendix A, `supplement.tex`, lines 168–172)

- **Source statement (`arXiv:2207.12067v3`)**:
  Appendix A (*Background on group theory*, Definition *Faithful Group Action*, `supplement.tex`, lines 168–172) states:
  > The action of $G$ on $X$ is *faithful* if the homomorphism $G \to \mathrm{Sym}(X)$ corresponding to the action is bijective (an isomorphism). In that case, $\forall g_1 \neq g_2 \in G,\; \exists x \in X;\; g_1 \cdot x \neq g_2 \cdot x$.
- **Note**:
  The standard characterization written in the second sentence—injectivity of the induced permutation homomorphism $\tau : G \to \mathrm{Sym}(X)$—is strictly weaker than bijectivity. In particular, on the paper's own 2D toroidal world model $G = W = \mathrm{SO}(2) \times \mathrm{SO}(2) \cong S^1 \times S^1$ acting by translation, $\tau$ is injective (every non-identity element moves every point) yet fails to be surjective onto $\mathrm{Sym}(W)$ (for instance, a transposition swapping two distinct points while fixing a third point cannot arise from a translation).
- **Lean counterexample**:
  `Papers.arxiv_2207_12067.torusAction_toPerm_not_surjective` and `Papers.arxiv_2207_12067.torusAction_faithful_not_bijective` in `Papers/arxiv_2207_12067/ExamplesAndErrata.lean`.
- **Formalized statement**:
  `Papers.arxiv_2207_12067.IsFaithfulAction` (`Papers/arxiv_2207_12067/GroupRepresentations.lean`) defines faithfulness as injectivity of `actionToPerm G W`, matching the second sentence of the source definition (`isFaithfulAction_iff`).

### 2. Non-Triviality Conclusion in Proposition 1 (Section 4, `main.tex`, lines 526–530; Appendix B.1, `supplement.tex`, lines 219–224 and 316)

- **Source statement (`arXiv:2207.12067v3`)**:
  Proposition 1 (`prop:twosteps`, formal version in `supplement.tex`, lines 219–224; informal statement in `main.tex`, lines 526–530) assumes Assumption 1 (`assum:linearworld`), a smooth positive manifold density $\mu$ on $W$, a generative rollout distribution whose $(w_t, g_t, g_{t+1})$-marginal has density $p$ with respect to $\mu \times \mu_G \times \mu_G$ of support $\mathrm{supp}(p) = S_i \times G \times G$ for a $G$-invariant set $S_i$, and $\gamma > 0$. It concludes that if $(\rho, h, d)$ are continuous and minimize $\mathbb{E}[\mathcal{L}_{\mathrm{pred}}^2(\rho, h) + \gamma \mathcal{L}_{\mathrm{rec}}^k(\rho, h, d)]$ ($k \ge 0$), then $\rho$ restricts to a vector subspace $V$ such that $\rho_V : G \to \mathrm{GL}(V)$ is a **non-trivial** group representation and $(\rho_V, h)$ is a symmetry-based representation.
- **Note**:
  In the proof (`supplement.tex`, line 316), injectivity of $h$ on $b(S_i)$ ensures that the latent image $h(b(S_i))$ does not collapse to a single element whenever $|S_i| \ge 2$, but does not prevent $\rho_V$ from being the trivial representation $\rho_V(g) = \mathrm{id}_V$ when $G$ acts trivially on $S_i$. Even when $G$ is a non-trivial compact Lie group acting smoothly, faithfully, and linearly on a compact manifold $W$ satisfying Assumption 1, a $G$-invariant support $S_i \subseteq W$ can consist of fixed points of $G$ while spanning a positive-dimensional latent subspace $V$.
- **Lean counterexample**:
  `Papers.arxiv_2207_12067.prop_twosteps_nontrivial_counterexample` (with Assumption 1 verified in `twoCircle_isLinearWorldAction`) in `Papers/arxiv_2207_12067/ExamplesAndErrata.lean`. Taking the compact Lie group $G = S^1$ acting on the compact 1-manifold $W = S^1 \sqcup S^1$ embedded in $W^* = O = \mathbb{R}^4$ via `twoCircleEmbed` with injective linear representation `firstCircleRotRep` ($R(\theta) \oplus I_2$, rotating the left circle and fixing the right circle), and taking the $G$-invariant support $S_i = \mathrm{range}(\mathrm{inr}) \cong S^1$, all hypotheses of Assumption 1 and Proposition 1 hold (including a finite positive Borel measure on $W$, Haar probability measure on $G$, continuous nonnegative density $p$, and `dim V = 2`), yet for the continuous zero-loss minimizer $(\rho, \mathrm{id}, \mathrm{id})$, every restricted representation $\rho_V : S^1 \to \mathrm{GL}(V)$ on $V = \mathrm{span}(h(b(S_i)))$ satisfies $\rho_V(g) = 1$ for all $g \in S^1$.
- **Formalized statement**:
  - `Papers.arxiv_2207_12067.prop_twosteps` (and `prop_twosteps_general`) in `Papers/arxiv_2207_12067/TwoStepRepresentation.lean` proves under the unaugmented hypotheses of Proposition 1 that $\rho$ restricts to a continuous group representation $\rho_V : G \to \mathrm{GL}(V)$ on $V = \mathrm{span}(h(b(S_i)))$, that $h$ is injective on $b(S_i)$, and that $(\rho_V, h)$ is equivariant on $S_i$.
  - `Papers.arxiv_2207_12067.prop_twosteps_nontrivial` (and `prop_twosteps_nontrivial_general`) proves that adding the sharp hypothesis that $G$ acts non-trivially on $S_i$ ($\exists g \in G,\; \exists w \in S_i,\; g \cdot w \neq w$) guarantees $\exists g \in G,\; \rho_V(g) \neq 1$.
  - `Papers.arxiv_2207_12067.prop_twosteps_faithful` (and `prop_twosteps_faithful_general`) proves that if $G$ acts faithfully on $S_i$, then $\rho_V$ is injective (faithful).

## Source & Attribution

- **Title**: *Homomorphism Autoencoder -- Learning Group Structured Representations from Observed Transitions*
- **Author(s)**: Hamza Keurti, Hsiao-Ru Pan, Michel Besserve, Benjamin F. Grewe, Bernhard Schölkopf
- **Copyright**: Copyright © 2022 Hamza Keurti, Hsiao-Ru Pan, Michel Besserve, Benjamin F. Grewe, Bernhard Schölkopf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.12067 (`arXiv:2207.12067v3`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all theoretical definitions, mathematical constructions, and propositions of `arXiv:2207.12067v3` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with every declaration isolated inside `namespace Papers.arxiv_2207_12067` and exported via `Papers/arxiv_2207_12067.lean`.

- **Formalized**:
  - Group actions, orbits, transitivity, faithfulness, group-structured representations, and disentangled block representations (Section 2.1, Appendix A).
  - Lie-algebra exponential parametrization of linear representations for compact connected Lie groups and the explicit `SO(2)` rotation parametrization (Section 2.2, Appendix A).
  - Single-window and subsequence latent prediction losses, observation reconstruction losses, combined HAE objectives, and Proposition 3 (`prop:trivial`) showing collapse under the 1-step prediction loss (Section 3.2, Section 4, Appendix B.1).
  - Assumption 1 (`assum:linearworld`), generative rollout dynamics, continuous zero-loss competitor construction via Tietze extension, support-vanishing measure theorem, Proposition 4 (`prop:inject`), Proposition 2 (`prop:gmap`), and Proposition 1 (`prop:twosteps`) including its sharp non-triviality and faithfulness refinements (Section 4, Appendix B.1).
  - Strong block-diagonal exponential constraint and soft structured sparsity loss characterization (Section 5.1, Section 5.2, Appendix B.2).
  - Mathematical models behind the experimental sections: the 2D toroidal world model (`Circle × Circle` in `ℝ⁴`), multi-object orbit-quotient factorization under non-transitive actions, and the `SO(3)` conjugation representation with its Kronecker identity and `1 + 3 + 5 = 9` invariant decomposition (Sections 6.1, 6.3, 6.4 and Footnote 1).
  - Intended-domain joint satisfiability on the 2D torus and compiling counterexamples for the two source discrepancies documented in `## Formalization Notes`.
- **Not formalized**: Empirical neural-network architectures, gradient-based optimization, hyperparameter sweeps, dataset generation pipelines, and quantitative experimental plots/tables in Section 6 and Appendices C–D.

## Module Structure & Source Mapping

| Source section / result (`arXiv:2207.12067v3`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sec. 3.2, Sec. 4, App. B.1 (`prop:trivial`) | `Papers/arxiv_2207_12067/Losses.lean` | `prefixProd`, `latentPredLoss`, `reconLoss`, `haeLoss`, `subseqPredLoss`, `subseqReconLoss`, `theoryLoss`, `prop_trivial_pointwise`, `prop_trivial_expectation` |
| Sec. 2.2, App. A (Lie exponential, `SO(2)`) | `Papers/arxiv_2207_12067/LieExponential.lean` | `expGL`, `expRepParam`, `expRepMonoidHom`, `expRepParam_of_compact_connected`, `so2Generator`, `so2RotMatrix`, `matrixExp_smul_so2Generator`, `so2Rot_surjective` |
| Sec. 2.1, Sec. 6.1, App. A (actions, SBDRL, 2D torus) | `Papers/arxiv_2207_12067/GroupRepresentations.lean` | `actionToPerm`, `actionOrbit`, `IsTransitiveAction`, `IsFaithfulAction`, `IsGroupStructured`, `restrictContinuousGL`, `IsDisentangledRep`, `torusAction`, `torusFeatureMap`, `torusBlockRep`, `torusBlockRep_isDisentangledRep`, `torusFeatureMap_equivariant` |
| Sec. 5.1–5.2, App. B.2 (Eqs. 4–5); Sec. 6.3–6.4, Footnote 1 | `Papers/arxiv_2207_12067/DisentanglementAndOrbits.lean` | `blockDiagLie`, `blockDiagExp`, `blockDiagExp_eq`, `cutSparsityTerm`, `matrixSparsityLoss`, `compositeSparsityLoss`, `subset_cutSparsityTerm_eq_zero_iff_blockPartition`, `matrixSparsityLoss_eq_zero_iff_isDiag`, `orbitQuotient`, `factors_through_orbitQuotient_of_trivial_subrep`, `prodOrbitQuotientEquiv`, `so3ConjRep`, `so3ConjCLM_kronecker`, `so3Decomposition_isInternal`, `finrank_so3Decomposition_sum` |
| Sec. 4 (`assum:linearworld`), App. B.1 (`prop:inject`, `prop:gmap`) | `Papers/arxiv_2207_12067/TheoreticalFoundations.lean` | `rolloutStates`, `rolloutObs`, `stepTriple`, `IsLinearWorldAction`, `exists_zero_loss_competitor`, `eq_zero_on_support_of_integral_eq_zero`, `prop_inject_general`, `prop_inject`, `prop_inject_univ`, `prop_gmap`, `prop_gmap_univ` |
| Sec. 4 & App. B.1 (`prop:twosteps`) | `Papers/arxiv_2207_12067/TwoStepRepresentation.lean` | `prop_twosteps_general`, `prop_twosteps`, `prop_twosteps_nontrivial_general`, `prop_twosteps_nontrivial`, `prop_twosteps_faithful_general`, `prop_twosteps_faithful` |
| Intended-domain witness & formalization notes counterexamples | `Papers/arxiv_2207_12067/ExamplesAndErrata.lean` | `torusFeatureMap_isSmoothEmbedding`, `torus_isLinearWorldAction`, `torus_joint_satisfiability`, `torusAction_faithful_not_bijective`, `twoCircle_isLinearWorldAction`, `prop_twosteps_nontrivial_counterexample` |
| Root re-export | `Papers/arxiv_2207_12067.lean` | Re-exports all seven modules |

## Building

```bash
lake build
```
