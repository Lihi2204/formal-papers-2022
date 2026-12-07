# Formalization of `arXiv:2212.09893v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Diagonals separating the square of a continuum** (`arXiv:2212.09893v1`).

## Formalization Notes

None.

All formalizable compiled definitions, lemmas, corollaries, constructions, and theorems in `main.tex` (`arXiv:2212.09893v1`) hold as stated and have been formalized without modification to their mathematical claims.

## Source & Attribution

- **Title**: *Diagonals separating the square of a continuum*
- **Author(s)**: Alejandro Illanes, Verónica Martínez-de-la-Vega, Jorge M. Martínez-Montejano, Daria Michalik
- **Source**: https://arxiv.org/abs/2212.09893 (`arXiv:2212.09893v1`, submitted 2022-12-19)
- **Copyright**: Copyright © 2022 Alejandro Illanes, Verónica Martínez-de-la-Vega, Jorge M. Martínez-Montejano, and Daria Michalik, retained under the license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties (Section 5 of CC BY 4.0).
- **Modifications**: AI-generated Lean 4 formalization and documentation adapted from the source preprint.
- **Non-Endorsement**: No endorsement by the original authors is implied.

## Scope

Every compiled definition, lemma, corollary, construction, and theorem in `main.tex` (`arXiv:2212.09893v1`) is formalized unconditionally with zero `sorry`s, including self-contained Lean proofs of all cited external ingredients used in the paper:

- Brouwer's characterization of Cantor spaces and the existence of a minimal, topologically weakly mixing homeomorphism on the ternary Cantor set (`Dynamics.chaconCantorHomeomorph`, constructed from the binary Chacón substitution subshift `Dynamics.chaconSubshift`);
- Gutek's theorem that the suspension of a minimal homeomorphism of a Cantor set is an indecomposable continuum (`Papers.arxiv_2212_09893.isIndecomposable_cantorSuspension`);
- the implication from colocal connectedness of a subcontinuum in a compact Hausdorff space to continuumwise connectedness of its complement (`TopologicalSpace.IsColocallyConnectedIn.isContinuumwiseConnected_compl`).

Commented-out draft passages in the source TeX (such as the commented-out Proposition 5 on Elsa continua) are excluded per the compiled-TeX scope.

## Mathematical Summary & Module Map

Let $X$ be a metric continuum (a nontrivial compact connected metric space) not homeomorphic to $[0, 1]$, and let $\Delta = \{(x, x) \mid x \in X\} \subseteq X^2$ be the diagonal. Question 2 of Katsuura and Lewis asks whether $X^2 \setminus \Delta$ is continuumwise connected if and only if $X$ is decomposable. The formalization refutes both implications:

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Continuum definitions, colocal connectedness, $\varepsilon$-maps, arc-like spaces | `PaperLib.Topology.Connected.Decomposability` | `TopologicalSpace.IsDecomposable`, `TopologicalSpace.IsIndecomposable`, `TopologicalSpace.IsContinuumwiseConnected`, `TopologicalSpace.IsColocallyConnectedIn`, `Metric.IsArcLike` |
| Minimal weakly mixing Cantor homeomorphism | `PaperLib.Dynamics.SymbolicDynamics.ChaconCantor` | `Dynamics.chaconCantorHomeomorph`, `Dynamics.exists_cantorSet_minimal_weaklyMixing_homeomorph` |
| Section 2: Lemma 2.1, Corollary 2.2, $\sin(1/x)$-curve | `Papers.arxiv_2212_09893.NoSufficiency` | `Papers.arxiv_2212_09893.arcLike_inter_diagonal_nonempty`, `Papers.arxiv_2212_09893.not_isContinuumwiseConnected_compl_diagonal_of_isArcLike`, `Papers.arxiv_2212_09893.TopologistSineSpace`, `Papers.arxiv_2212_09893.no_sufficiency_question_dos` |
| Section 3: Suspension quotient $X = (C \times [0,1])/\sim$ and Gutek indecomposability | `Papers.arxiv_2212_09893.Suspension` | `Papers.arxiv_2212_09893.CantorSuspension`, `Papers.arxiv_2212_09893.phi`, `Papers.arxiv_2212_09893.sigmaMap`, `Papers.arxiv_2212_09893.isIndecomposable_cantorSuspension` |
| Section 3: Claims 1–4 and colocal connectedness of $\Delta$ | `Papers.arxiv_2212_09893.ColocalConnectedness` | `Papers.arxiv_2212_09893.claim_one`–`claim_four`, `Papers.arxiv_2212_09893.isContinuum_sigmaMap_suspensionK`, `Papers.arxiv_2212_09893.section3_theorem`, `Papers.arxiv_2212_09893.section3_theorem_of_forwardOrbit` |
| Section 3 & Question 2 refutation | `Papers.arxiv_2212_09893.NoNecessity` | `Papers.arxiv_2212_09893.ChaconSuspension`, `Papers.arxiv_2212_09893.no_necessity_question_dos`, `Papers.arxiv_2212_09893.question_dos_neither_implication`, `Papers.arxiv_2212_09893.not_question_dos_iff` |
| Umbrella re-export | `Papers.arxiv_2212_09893` | Re-exports all four paper modules |
