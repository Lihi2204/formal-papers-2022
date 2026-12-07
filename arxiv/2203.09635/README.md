# Localized Eigenvectors on Metric Graphs (`arXiv:2203.09635v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical definitions, spectral equations, exact localization
theorems, obstruction theorems, localization criterion $\mathcal{L}_q$, Inverse Participation
Ratio $\mathrm{IPR}_q$, and boundary-condition preservation results of H. Kravitz, M. Brio, and
J.-G. Caputo, *"Localized eigenvectors on metric graphs"* (`arXiv:2203.09635v3`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Localized eigenvectors on metric graphs*
- **Author(s)**: H. Kravitz, M. Brio, J. -G. Caputo
- **Copyright**: Copyright © 2022 H. Kravitz, M. Brio, J. -G. Caputo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.09635 (`arXiv:2203.09635v3`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

- **Formalized results**: Every mathematical definition, identity, theorem, table formula, and
  analytical proof in `arXiv:2203.09635v3` (Sections 2, 3, 4, Appendix A, and Appendix B) is
  formalized on canonical finite rayless metric multigraphs `G : MetricGraph V BEdge Empty`,
  bridged directly to `MetricGraph.InKirchhoffDomain`, `MetricGraph.GraphL2`, and
  `MetricGraph.pointedWedgeRayless`, under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).
- **Omitted numerical experiments**: Floating-point eigenvalue tables and finite-difference wave
  simulations on the 14-edge IEEE 14-bus graph (`G14`, Tables 2–4, Figs. 3–7, 13, 15) and the
  165-arc Buffon's needle graph (Table 5, Figs. 8–10) are numerical illustrations rather than
  analytical theorems and are omitted.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2: Wave & Helmholtz equations (Eqs. (1)–(4)), continuity & Kirchhoff coupling (Eq. (3), `M(k)X = 0`), graph $L^2$ inner product & trigonometric norm (Eqs. (5)–(11)) | `Papers/arxiv_2203_09635/Spectral.lean` | `HarmonicState`, `edgeWave`, `helmholtz_edge`, `wave_equation_edge`, `IsContinuousWith`, `outgoingFluxAt`, `SatisfiesKirchhoff`, `IsHarmonicEigenmode`, `IsHarmonicEigenvector`, `laplacianSystemMap`, `mem_ker_laplacianSystemMap_iff`, `toPointFun`, `inKirchhoffDomain_toPointFun`, `edgeNormSq`, `graphNormSq`, `graphInner_eq_inner_graphL2`, `edgeNormSq_eq_trig`, `edgeNormSq_sin_eq_half_len`, `edgeFourthIntegral_sin_eq` |
| Section 2.1 Definition 2.1, Section 3.1 Triangle 1-2-3 (Theorem 3.1), Section 3.2 Pumpkin (Theorem 3.3, 3-pumpkin) & Connecting eigenvectors (Theorem 3.4), Table 4 (exact configurations), Appendix A.1 (two connected leaves, $L$ leaves) | `Papers/arxiv_2203_09635/ExactConfigurations.lean` | `IsSupportedOn`, `IsLocalized`, `IsEmbeddedTriangle`, `triangleState`, `triangle_exists_localized_eigenvector`, `triangle_localized_imp_resonance`, `IsEmbeddedPumpkin2`, `pumpkin2State`, `pumpkin2_exists_localized_eigenvector`, `pumpkin3_exists_localized_eigenmode`, `IsEmbeddedQuadrilateral`, `quadrilateralState`, `quadrilateral_exists_localized_eigenvector`, `IsTwoConnectedLeaves`, `two_leaves_exists_localized_eigenvector`, `n_leaves_exists_localized_eigenmode`, `wedgeHarmonicState`, `pointedWedge_eigenmode`, `pointedWedge_localized_eigenvector` |
| Section 3.3 Single arc (Theorem 3.5), Table 5 (non-existence configurations), Appendix B.1 Single leaf (Theorem B.1), Appendix B.2 Two connected arcs (Theorem B.2), Appendix B.3 Degree-3 vertex (Theorem B.3) | `Papers/arxiv_2203_09635/Obstructions.lean` | `no_single_arc_localized_eigenvector`, `no_leaf_localized_eigenvector`, `no_two_connected_arcs_localized_eigenvector`, `deg3Submatrix`, `deg3Submatrix_det`, `no_deg3_vertex_localized_eigenvector` |
| Eq. (13), Section 4 Localization criterion $\mathcal{L}_q$ (Eqs. (18)–(19)), upper bound $\mathcal{L}_q \le 1/2$, $\mathrm{IPR}_q$ (Eq. (20)), Table 6 ($\mathcal{L}_q$ and IPR values), Section 4.1 Sommerfeld & Neumann preservation (Eq. (21)) | `Papers/arxiv_2203_09635/CriterionAndExcitation.lean` | `edgeNormRatio`, `edgeEnergyDensity`, `localizationCriterion`, `localizationCriterion_eq_inv_card_of_equal_amplitude`, `localizationCriterion_le_half_of_two_equal_arcs`, `inverseParticipationRatio`, `table6_two_leaves`, `table6_triangle`, `table6_quadrilateral`, `SatisfiesSommerfeldAtEndpoint`, `SatisfiesSommerfeldAtVertex`, `SatisfiesNeumannAtVertex`, `localized_satisfies_sommerfeld_and_neumann` |

## Formalization Notes

- **Standing-wave quantization on active arcs**: In `localizationCriterion_le_half_of_two_equal_arcs` (Section 4), the half-wavelength quantization condition $2 k l_e \in \pi \mathbb{Z}$ is assumed only on active arcs ($A_e \neq 0$), allowing inactive arcs ($A_e = B_e = 0$) in the ambient graph to have arbitrary incommensurable lengths.
- **Two-leaf resonance parametrization**: Following Appendix A.1 (`two_leaves_exists_localized_eigenvector` and `table6_two_leaves`), the odd-integer condition $(2p + 1) l_1 - (2q + 1) l_2 = 0$ ($p, q \in \mathbb{Z}$) is used directly, corresponding to odd integers $n_1 = 2q + 1$ and $n_2 = 2p + 1$ in Table 4.
- **Manuscript typo in proof of Theorem 3.1**: In the proof body of Theorem 3.1 (`arXiv:2203.09635v3`), the ansatz is printed as $V_j = A_j \sin kx + B_j \sin kx$ (typo for $B_j \cos kx$ as in Eq. (6)); the formalization uses the intended ansatz $A_j \sin kx + B_j \cos kx$ (`edgeWave`) throughout.

