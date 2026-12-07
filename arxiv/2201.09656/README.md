# Formalization of `arXiv:2201.09656v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Alessandro Benfenati and Alessio Marta, *A singular Riemannian geometry approach to Deep Neural Networks I. Theoretical foundations* (`arXiv:2201.09656v2`).

## Formalization Notes

All references below are to the compiled source `Manuscript.tex` (`arXiv:2201.09656v2`) by Alessandro Benfenati and Alessio Marta. Every counterexample, repair, and downstream theorem below is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Section 2: Preliminaries & Singular Riemannian Geometry

1. **Spherical metric domain and coordinate ordering (Eq. (6), `Manuscript.tex:371–389`)**:
   - *Discrepancy*: The domain display writes $(0, 2\pi)$ without the $(0, \pi)$ factor for $\theta$, and for the map $\iota(\phi, \theta) = (\sin\theta\cos\phi, \sin\theta\sin\phi, \cos\theta)^T$ the induced metric matrix is written as $\mathrm{diag}(1, \sin^2\theta)$.
   - *Formalization & Repair*: In $(\phi, \theta)$ order on $(0, 2\pi) \times (0, \pi)$, $\partial_\phi \iota$ has squared norm $\sin^2\theta$ and $\partial_\theta \iota$ has squared norm $1$, giving $\mathrm{diag}(\sin^2\theta, 1)$ (`Papers.arxiv_2201_09656.sphericalImmersion_pullback_form`). At $(\pi, \pi/4)$ along $e_0 = (1, 0)$, the $(0, 0)$-entry equals $1/2 \ne 1$ (`Papers.arxiv_2201_09656.sphericalImmersion_diag_swapped_ne`). Ordering the coordinates polar-first as $(\theta, \phi) \in (0, \pi) \times (0, 2\pi)$ recovers $\mathrm{diag}(1, \sin^2\theta)$ (`Papers.arxiv_2201_09656.sphericalImmersionPolarFirst_pullback_form`).

2. **Flat vs. spherical metric notation, curve energy domain/constancy, and two-step pullback indices (`Manuscript.tex:393, 434–439, 480–481`)**:
   - *Discrepancy*: (a) On $(0, 1) \times (0, 1)$, the comparison remark writes $g^P$ when referring to the spherical pullback metric from Eq. (6) (`Manuscript.tex:393`); (b) the curve energy formula writes $\int_a^b$ without noting the constant-speed hypothesis in the energy-vs-length minimization remark (`Manuscript.tex:434–439`); (c) the two-step pullback formula writes $J_{\Lambda_2}^T (\dots) J_{\Lambda_2}$ outer to $J_{\Lambda_1}$ and swaps $\dim(M_1)$ with $\dim(M_2)$ (`Manuscript.tex:480–481`).
   - *Formalization & Repair*: Proved distinctness of Euclidean vs. spherical geometry on $(0, 1)^2$ (`Papers.arxiv_2201_09656.unitSquare_euclidean_ne_spherical`), length-vs-energy equivalence under zero values and constant-speed comparison (`Papers.arxiv_2201_09656.curveEnergy_eq_zero_iff_forall_Icc_eq`, `Papers.arxiv_2201_09656.curveEnergy_le_of_pseudoLength_le_of_const_speed`), and the index-consistent two-step pullback identity (`Papers.arxiv_2201_09656.twoStepPullback_eq`, `Papers.arxiv_2201_09656.metricMatrix_twoStepPullback`).

### Section 3: Manifold Chains and Smooth Neural Networks

3. **Layer matrix transpose convention, openness regime, softplus sign, and softmax injectivity (Definition 15, Example 6, `Manuscript.tex:574–615`)**:
   - *Discrepancy*: (a) The layer definition writes $A \in \mathbb{R}^{n \times m}$ alongside $Ax + b$ for input dimension $n$ and output dimension $m$, and asserts without dimension guard that every full-rank smooth layer is an open map; (b) the activation remark writes softplus as $\ln(1 + e^{-x})$ (`Manuscript.tex:603`) and lists $\mathrm{softmax} : \mathbb{R}^l \to \mathbb{R}^l$ as satisfying Assumption N1 (`Manuscript.tex:612–615`).
   - *Formalization & Repair*: `Papers.arxiv_2201_09656.SmoothLayer` uses the dimensionally consistent $d_{\mathrm{out}} \times d_{\mathrm{in}}$ weight matrix, proves openness in the submersive regime $d_{\mathrm{out}} \le d_{\mathrm{in}}$ (`Papers.arxiv_2201_09656.SmoothLayer.isOpenMap_evalOn_of_le_of_hasFullRank`), standardizes softplus as $\ln(1 + e^x)$ (`softplusDiffeomorph`), and proves that $\mathrm{softmax}$ sums to $1$ on the simplex and is not injective for any $d > 0$ (`Papers.arxiv_2201_09656.sum_softmax_eq_one`, `Papers.arxiv_2201_09656.not_injective_softmax`).

### Section 4 & Appendix A: General Quotient Geometry

4. **Assumption 2 alone does not make $\mathcal{N}_0$ submersive or reflect $\sim_1$ (`Manuscript.tex:689–690, 712`)**:
   - *Discrepancy*: The Section 4 prose before Proposition 4 states that the rank-dichotomy hypothesis (Assumption 2) ensures $\mathcal{N}_i$ is a smooth submersion, that $\dim \ker g^{(0)}$ is constant, and that an embedding layer preserves metric rank and reflects $\sim_1$ back to $\sim_0$.
   - *Formalization & Counterexample*: `Papers.arxiv_2201_09656.nonSubmersionSoftplusNet` is a full-rank $1 \to 2 \to 1$ softplus network satisfying Assumption 2 (`nonSubmersionSoftplusNet_satisfiesAssumption2`) whose composite network map is not a submersion (`nonSubmersionSoftplusNet_not_isSubmersion_networkMap`), whose null space changes rank between $x = 0$ and $x = 1$ (`nonSubmersionSoftplusNet_nullSubspace_finrank_nonconstant`), and whose first embedding layer maps inequivalent points $-1 \not\sim_0 1$ into equivalent hidden points $\Lambda_1(-1) \sim_1 \Lambda_1(1)$ (`nonSubmersionSoftplusNet_layer_indistinguishable_not_iff`).

5. **Disconnected fibers refute Proposition 4, Corollary 2, Proposition 6, and equivalence-class connectedness in Proposition 7 (`Manuscript.tex:713–726, 737–742, 750`)**:
   - *Discrepancy*: These results assert $M_i / {\sim_i} = M_i / {\sim_{\mathcal{N}_i}}$, topological/smooth manifold structure on $M_i / {\sim_i}$, and connectedness of $[p]_i$ whenever $\mathcal{N}_i$ is a smooth submersion (or on full-rank strictly dimension-decreasing networks), without requiring preconnected fibers.
   - *Formalization, Counterexample & Repair*: `Papers.arxiv_2201_09656.disconnectedFiberSigmoidNet` is a full-rank $3 \to 2 \to 1$ sigmoid network on $(0, 1)^3$ with strictly decreasing dimensions (`disconnectedFiberSigmoidNet_hasFullRank`, `disconnectedFiberSigmoidNet_strictlyDecreasingDim`) whose network map is a smooth submersion (`disconnectedFiberSigmoidNet_isSubmersion_networkMap`), yet distinct fiber components have $\delta_0(p, q) = 0$ (`disconnectedFiberSigmoidNet_indistinguishable_not_fiberPathEquiv`), $M_0 / {\sim_{\mathcal{N}}} \to M_0 / {\sim_0}$ fails to be injective (`disconnectedFiberSigmoidNet_not_injective_fiberPathToMetricQuotient`), and $M_0 / {\sim_0}$ has a three-way branching point admitting no manifold chart of any dimension (`disconnectedFiberSigmoidNet_not_isManifold_metricQuotient`). Adding the sharp hypothesis that $\mathcal{N}_i$ is a smooth submersion with preconnected fibers repairs all four results (`indistinguishable_iff_fiberPathEquiv_of_isSubmersion`, `hasQuotientManifoldStructure_metricQuotient_of_isSubmersion`, `metricQuotientDiffeomorph`, `isEmbeddedSubmanifold_equivClass_of_isSubmersion`, `isPathConnected_equivClass_of_isSubmersion`, `isIntegralManifold_equivClass_of_isSubmersion`).

6. **Closed-graph / Hausdorffness in Godement's criterion (Proposition 5, `Manuscript.tex:729–735`)**:
   - *Discrepancy*: Proposition 5 states Godement's quotient manifold criterion requiring the equivalence relation graph $R \subseteq M \times M$ to be a smooth submanifold whose projection is a submersion, omitting closedness of $R$ in $M \times M$.
   - *Formalization & Repair*: `Papers.arxiv_2201_09656.godement_closed_graph_essential` shows via the branching line (`Manifold.nonHausdorffQuotientSetoid`) that closedness of the graph is indispensable even when $R$ is an embedded $1$-dimensional submanifold with submersive second projection; `Papers.arxiv_2201_09656.godement_criterion` and `godement_criterion_tangent` formalize the full characterization including closedness.

7. **Fiber-bundle local triviality (Lemma 1, `Manuscript.tex:745–747`)**:
   - *Discrepancy*: Lemma 1 asserts that $\pi_i : M_i \to M_i / {\sim_i}$ makes $M_i$ a locally trivial fiber bundle under the submersion hypothesis, without compactness/properness or global product structure.
   - *Formalization, Counterexample & Repair*: While the vertical distribution $\mathcal{V}M_i = \ker(d\mathcal{N}_i)$ is always smooth and involutive (`isContMDiffDistribution_verticalSubspace_of_isSubmersion`, `isInvolutiveDistribution_verticalSubspace_of_isSubmersion`), `Papers.arxiv_2201_09656.puncturedDiskSubmersionChain` exhibits a smooth submersion chain with surjective tail map, path-connected fibers, and smooth Hausdorff quotient whose projection fails to be a locally trivial topological fiber bundle (`puncturedDiskSubmersionChain_not_isLocallyTrivialFiberBundle`). In the paper's feedforward setting, full-rank smooth layers on $\mathbb{R}^{d_{\mathrm{in}}}$ are globally $C^\infty$ trivial fiber bundles (`Papers.arxiv_2201_09656.SmoothLayer.trivialSmoothFiberBundle_of_hasFullRank`).

### Section 5: Applications to Equivalence Classes, Level Curves, and Parameters

8. **Connected components of fibers and local vs. global vertical frames (Section 5.1, `Manuscript.tex:783, 786–791`)**:
   - *Discrepancy*: Section 5.1 states that $[p]_0$ equals the connected component of the fiber $\mathcal{N}^{-1}(\mathcal{N}(p))$ (which requires connected fibers for equality; in general only inclusion holds) and writes "basis of $T_x M_0$" (`Manuscript.tex:787`) for a global basis rather than a local smooth frame of $\ker g^{(0)}_x$.
   - *Formalization & Repair*: `Papers.arxiv_2201_09656.ManifoldChain.connectedComponentIn_fiber_subset_equivClass_of_isSubmersion` proves inclusion in general, `fiberPathEquiv_iff_mem_connectedComponentIn_of_isSubmersion` characterizes equality with fiber-path components, and `exists_local_verticalFrame_of_isSubmersion` provides local smooth frames of $\mathcal{V}M_i = \ker g^{(i)}$.

9. **Hidden dimension and asymmetric $(0, 1)$-entry in Eq. (19)–(20) (Section 5.2, `Manuscript.tex:828, 851–860`)**:
   - *Discrepancy*: (a) The prose before Eq. (17) writes $M_1 = \mathbb{R}$, whereas the $2 \times 2$ and $1 \times 2$ matrices in Eq. (18) and the figure require $M_1 = (0, \infty)^2$; (b) Eq. (19)–(20) write the $(0, 1)$-entry of $g^{(0)}$ as $\chi\psi\omega$ instead of $\xi\psi\chi$ (using $\omega$ for $\chi$, where $y$ denotes $(\Lambda_1(x_0, x_1))_0$).
   - *Formalization, Counterexample & Repair*: `Papers.arxiv_2201_09656.levelCurveSoftplusNet_pullbackMetric_matrix` establishes the true symmetric Gram matrix
     $$\begin{pmatrix} \xi \psi^2 & \xi \psi \chi \\ \xi \psi \chi & \xi \psi^2 / 4 \end{pmatrix}$$
     on $M_0 = \mathbb{R}^2$, while `Papers.arxiv_2201_09656.levelCurveSoftplusNet_eq17_asymmetric_ne` proves that at $(0, 0)$ the true $(0, 1)$-entry is $\xi\psi\chi = 2048/289$ whereas the printed expression $\chi\psi\chi$ evaluates to $1/4 \ne 2048/289$.

10. **Parameter-space domain, diagram label, and function arguments (Section 5.3, `Manuscript.tex:894, 897, 901, 914, 948`)**:
    - *Discrepancy*: The prose writes $p \in M_1$ instead of $p \in M_0$, the chain diagram skips $\Lambda_3$ by labelling $M_2 \to \cdots$ as $\Lambda_4$, the text before the diagram repeats $M_1$ in place of $M_0$, the worked example writes $M_1 = \mathbb{R}$ instead of $(0, \infty)$, and the composite formula writes $\mathcal{N}(x_0, y_0)$ instead of $\mathcal{N}(a, b, d)$.
    - *Formalization & Repair*: Formalized with consistent stages and variables in `Papers.arxiv_2201_09656.weightBiasChain`, `paramSoftplusNet`, `paramSoftplusNet_networkMap_apply`, `paramSoftplusNet_cauchy_unique`, and `paramSoftplusNet_equivClass_eq`.

## Source & Attribution

- **Title**: *A singular Riemannian geometry approach to Deep Neural Networks I. Theoretical foundations*
- **Author(s)**: Alessandro Benfenati, Alessio Marta
- **Copyright**: Copyright © 2021 Alessandro Benfenati, Alessio Marta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.09656 (`arXiv:2201.09656v2`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage & Repairs**: The formalization covers all compiled definitions, constructions, lemmas, propositions, corollaries, Appendix A, and worked Section 2–5 examples of `Manuscript.tex` (`arXiv:2201.09656v2`). Several source statement discrepancies and missing geometric hypotheses (such as fiber preconnectedness in Propositions 4, 6, 7 and Corollary 2, closed-graph Hausdorffness in Proposition 5, local triviality limits in Lemma 1, spherical coordinate ordering in Eq. (6), and the asymmetric Eq. (19) entry) are paired with genuine counterexamples and sharp amended theorems; see `## Formalization Notes`.

## Module Map

Root barrel module: `Papers/arxiv-2201.09656.lean` (`Papers.arxiv_2201_09656`).

- [`ChainFramework.lean`](Papers/arxiv_2201_09656/ChainFramework.lean): Section 3.1 manifold chains (`ManifoldChain`), Euclidean models (`eucModel`), Assumptions 1–3 (`SatisfiesAssumption2`), submersion/embedding equivalences, composite transition maps, tail maps $\mathcal{N}_i$, and network map $\mathcal{N}$.
- [`SmoothLayer.lean`](Papers/arxiv_2201_09656/SmoothLayer.lean): Section 3.2 smooth feedforward layers (`SmoothLayer`), full-rank embedding/submersion/open-map theorems, polynomial minor characterization (`minorDetSumSqPoly`) and Lebesgue nullity of rank-deficient matrices (`volume_rank_lt_min_eq_zero`), activation diffeomorphisms (`softplusDiffeomorph`, `sigmoidDiffeomorph`, `softmax`, `relu`), and `SmoothNeuralNetwork`.
- [`SingularExamples.lean`](Papers/arxiv_2201_09656/SingularExamples.lean): Section 2 global coordinate chart examples and circle non-embedding, singular Euclidean metric, zero-length/constancy/energy inequalities, single- and two-step pullback Gram matrices (`jacobianMatrix`, `metricMatrix`, `metricMatrix_twoStepPullback`), polar metric, spherical metric counterexample and polar-first repair (`sphericalImmersion_diag_swapped_ne`, `sphericalImmersionPolarFirst_pullback_form`), and the rank-2 linear pullback example (`linearPullbackMetric`).
- [`QuotientGeometry.lean`](Papers/arxiv_2201_09656/QuotientGeometry.lean): Section 4 pullback metrics $g^{(i)}$, pseudolengths $\ell_i$, pseudodistances $\delta_i$, metric quotients $M_i / {\sim_i}$, Propositions 1–4, Corollaries 1–3, and the repaired connected-fiber submersion equivalence (`indistinguishable_iff_fiberPathEquiv_of_isSubmersion`).
- [`NonSubmersionCounterexample.lean`](Papers/arxiv_2201_09656/NonSubmersionCounterexample.lean): Section 4 counterexample (`nonSubmersionSoftplusNet`) showing Assumption 2 alone fails to ensure submersiveness of $\mathcal{N}_0$, constancy of $\dim \ker g^{(0)}$, or reflection of $\sim_1$ back to $\sim_0$.
- [`DisconnectedFiberSetup.lean`](Papers/arxiv_2201_09656/DisconnectedFiberSetup.lean) & [`DisconnectedFiberCounterexample.lean`](Papers/arxiv_2201_09656/DisconnectedFiberCounterexample.lean): full-rank $3 \to 2 \to 1$ sigmoid submersion counterexample (`disconnectedFiberSigmoidNet`) refuting Proposition 4, Corollary 2, Proposition 6 (via a Y-shaped branching point admitting no manifold structure of any dimension), and equivalence-class connectedness without connected fibers.
- [`SubmersionQuotient.lean`](Papers/arxiv_2201_09656/SubmersionQuotient.lean): Section 4 Propositions 5–9 and Appendix A—Godement's criterion and closed-graph sharpness (`godement_criterion`, `godement_closed_graph_essential`), unconditional 1-Lipschitz continuous descent $\widetilde{\mathcal{N}}_i$ (`tailDescentMetricQuotient`), sharp quotient manifold/diffeomorphism/homeomorphism theorems, vertical/horizontal splittings, Bel'ko rank formulas, smoothness/involutivity of $\mathcal{V}M_i$, and equivalence classes as integral submanifolds.
- [`FiberBundleAppendix.lean`](Papers/arxiv_2201_09656/FiberBundleAppendix.lean): Lemma 1 global trivial smooth fiber-bundle theorem for full-rank smooth layers (`SmoothLayer.trivialSmoothFiberBundle_of_hasFullRank`) and the punctured-disk non-triviality counterexample (`puncturedDiskSubmersionChain_not_isLocallyTrivialFiberBundle`).
- [`LevelCurveApplications.lean`](Papers/arxiv_2201_09656/LevelCurveApplications.lean): Sections 5.1–5.2 Cauchy null-curve theorem (`cauchyNullCurve_tailMap_eq`), local smooth vertical frames (`exists_local_verticalFrame_of_isSubmersion`), disconnectedness of the Ackley level set (`ackleyFunction_disconnected_levelSet`), worked 2D softplus network, Eq. (19) asymmetric entry refutation (`levelCurveSoftplusNet_eq17_asymmetric_ne`), and level-line equivalence characterization.
- [`ParameterSpaceApplications.lean`](Papers/arxiv_2201_09656/ParameterSpaceApplications.lean): Section 5.3 parameter-space manifold chains (`weightBiasChain`), worked 3-parameter softplus network (`paramSoftplusNet`), two-dimensional null plane (`paramSoftplusNet_nullSubspace_eq`), unique parameter-space null curves (`paramSoftplusNet_cauchy_unique`), and affine hyperplane equivalence classes (`paramSoftplusNet_equivClass_eq`).

### Supporting Geometric Dependencies

The formalization uses five paper-independent modules in `PaperLib/`:

- `PaperLib.Geometry.RiemannianMetric.SingularMetric`
- `PaperLib.Geometry.RiemannianMetric.SingularPseudoDist`
- `PaperLib.Geometry.Manifold.GodementQuotient`
- `PaperLib.Geometry.Manifold.SubmersionDescent`
- `PaperLib.Topology.FiberBundle.IntervalTrivial`
