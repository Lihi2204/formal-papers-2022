# Neural network-based, structure-preserving entropy closures for the Boltzmann moment system

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2201.10364` (`main.tex`, submitted 2022-01-25) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorem axioms, and zero open-conjecture axioms.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing `main.tex` (`arXiv:2201.10364`), together with their adjusted formulations and compiling counterexamples under standard Lean axioms in `Papers/arxiv_2201_10364/Witnesses.lean`.

### Amended Statement Discrepancies

#### 1. Strict face inequality and non-degeneracy in Theorem 1 (, `main.tex:625–691`, `arXiv:2201.10364`)

- **Compiled statement / proof**: Theorem 1 (`main.tex:625–627`) assumes only that $f^*$ is convex and differentiable (at $x^* = 0$ and the sample points $x_0, \dots, x_d$) and concludes that $A$ is a bounded polyhedron with $d + 1$ faces $F_i$ and vertices $v_i$. At the end of the proof (`main.tex:688–690`), the paper asserts the strict inequality $0 < (v_j - v_i) \cdot x_i = \nabla f^*(x_i) \cdot x_i - v_i \cdot x_i$, i.e. $v_i \cdot x_i < \nabla f^*(x_i) \cdot x_i$ for all $i$.
- **Note**: Without strict convexity (or strictly positive weighted slack), the strict inequality fails and the polyhedron can degenerate to a single point where all $d + 1$ vertices $v_i$ and facets coincide.
- **Counterexample (`Papers.arxiv_2201_10364.erratum_strict_inequality_counterexample`)**: Using the non-degenerate 2D triangle `witnessTriangle` (`(1, 0)`, `(-1, 1)`, `(-1, -1)`, with $0$ in the interior of its convex hull) and the smooth convex affine function $f^*(v) = 0$, the proof establishes `feasibleSlack = 0`, equality $\langle v_i, x_i \rangle = \langle \nabla f^*(x_i), x_i \rangle$ for all $i \in \{0, 1, 2\}$, $v_0 = v_1 = v_2 = 0$, and $A = \{0\}$.
- **Formalization**: `Papers.arxiv_2201_10364.theorem_feasibleGradientPolyhedron` proves the unconditional bounded convex polyhedron V-representation $A = \operatorname{conv}\{v_0, \dots, v_d\}$ with $v_i \in A$ ($v_i \cdot x_i \le \nabla f^*(x_i) \cdot x_i$) for all differentiable convex $f^*$. `Papers.arxiv_2201_10364.theorem_feasibleGradientPolyhedron_strict` proves the sharp characterization that the strict inequalities $\langle v_i, x_i \rangle < \langle \nabla f^*(x_i), x_i \rangle$, affine independence and distinctness of all $d + 1$ vertices, and distinctness of all $d + 1$ facets hold if and only if $0 < \operatorname{feasibleSlack}(a, x, \nabla f^*(x))$, which follows automatically whenever $f^*$ is strictly convex and $1 \le d$.

#### 2. Linear independence vs. affine independence of $d + 1$ sampling points (`main.tex:631, 653, 657`,  proof, `arXiv:2201.10364`)

- **Compiled proof**: Lines 631, 653, and 657 state that $x^* = 0 \in \operatorname{int}(\mathcal{C}(X_d))$ implies the $d + 1$ points $X_d = \{x_0, \dots, x_d\} \subset \mathbb{R}^d$ are linearly independent (while line 659 simultaneously uses $\sum_{i=0}^d a_i x_i = 0$ with $a_i > 0$).
- **Note**: Any $d + 1$ vectors in $\mathbb{R}^d$ are linearly dependent; the correct property implied by $x^* \in \operatorname{int}(\mathcal{C}(X_d))$ is **affine independence** of $X_d$ together with **linear independence** of every $d$-element subset $\{x_j : j \neq i\}$.
- **Counterexample (`Papers.arxiv_2201_10364.erratum_linearIndependent_counterexample`)**: Verified on `witnessTriangle` in $\mathbb{R}^2$, establishing `(0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (Set.range witnessTriangle))`, `¬ LinearIndependent ℝ witnessTriangle`, `AffineIndependent ℝ witnessTriangle`, and `∀ i : Fin 3, LinearIndependent ℝ (witnessTriangle ∘ i.succAbove)`.
- **Formalization**: Formalized via `affineIndependent_of_mem_interior_convexHull`, `linearIndependent_succAbove_of_zero_mem_interior_convexHull`, and `faceEvalMap_bijective` in `Papers/arxiv_2201_10364/FeasibleGradientPolyhedron.lean`.

#### 3. Unquantified face index pair `(i, j)` in Eq. (95) (`main.tex:744–745`, `arXiv:2201.10364`)

- **Compiled statement**: Immediately after Theorem 2, lines 744–745 state
  $$\lVert \nabla f^*(x) - \nabla \mathcal{N}_\theta(x) \rVert \le \operatorname{diam}(A_{x^*}) \le \bigl(\lVert X_i^{-1} \rVert + \lVert X_j^{-1} \rVert\bigr) C_{x^*}$$
  without binding $(i, j)$ to a pair attaining $\operatorname{diam}(A_{x^*}) = \lVert v_i - v_j \rVert_2$ or taking a maximum over index pairs.
- **Note**: For an arbitrary unquantified pair $(i, j)$, $\operatorname{diam}(A_{x^*})$ can strictly exceed $(\lVert X_i^{-1} \rVert + \lVert X_j^{-1} \rVert) C_{x^*}$.
- **Counterexample (`Papers.arxiv_2201_10364.erratum_arbitrary_pair_diam_counterexample`)**: On the unit-norm triangle `thinTriangle` = `[(399/401, 40/401), (-399/401, 40/401), (0, -1)]` enclosing $x^* = 0$ and $f^*(v) = \frac{1}{2}\lVert v \rVert_2^2$, both inverse operators satisfy $\lVert X_0^{-1} \rVert_{\infty \to 2} \le 2$ and $\lVert X_1^{-1} \rVert_{\infty \to 2} \le 2$ while $C_{x^*} \le 2$, giving $(\lVert X_0^{-1} \rVert + \lVert X_1^{-1} \rVert) C_{x^*} \le 8 < 11 \le \operatorname{diam}(A_0)$.
- **Formalization**: `Papers.arxiv_2201_10364.exists_diam_feasibleGradientSetAt_le` proves that some diameter-attaining pair $(i, j)$ satisfies $\operatorname{diam}(A_{x^*}) = \lVert v_i - v_j \rVert_2 \le (\lVert X_i^{-1} \rVert + \lVert X_j^{-1} \rVert) C_{x^*}$, and `Papers.arxiv_2201_10364.diam_feasibleGradientSetAt_le` / `sobolev_generalization_gap_bound` prove universal upper bounds using $\max_{i,j}(\lVert X_i^{-1} \rVert + \lVert X_j^{-1} \rVert) C_{x^*}$ and $2 (\max_k \lVert X_k^{-1} \rVert) C_{x^*}$.

### Minor Typographical Notes

- `main.tex:659` (Eq. (75)): Upper summation limit is written $N$ where $d$ is intended.
- `main.tex:701`: The third displayed entry of $b_i$ omits $\nabla$ on $f^*(x_{i+1})$.
- `main.tex:722`: Prose writes $X_i v_i$ where $X_i (v_i - \xi)$ is intended (matching Eq. (91) on line 726).
- `main.tex:733` (Eq. (93)): Subscripts are written $X_1^{-1}, X_2^{-1}$ in place of $X_i^{-1}, X_j^{-1}$.
- `main.tex:486–487` (Eq. (60)): ResNet block lines repeat $z_k^1$ and $z_k^2$ in place of $z_k^4$ and $z_k^5$.

## Source & Attribution

- **Title**: *Neural network-based, structure-preserving entropy closures for the Boltzmann moment system*
- **Author(s)**: Steffen Schotthöfer, Tianbai Xiao, Martin Frank, Cory D. Hauck
- **Copyright**: Copyright © 2022 Steffen Schotthöfer, Tianbai Xiao, Martin Frank, Cory D. Hauck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.10364 (`arXiv:2201.10364v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **All analytical and algebraic results formalized**: Every theorem, definition, structural property, optimization formulation, realizability inequality, neural architecture convexity/monotonicity guarantee, feasible gradient polyhedron theorem, vertex distance bound, Sobolev gradient generalization gap bound, boundary blowup estimate, and refinement property in Sections 2, 3, and 4 is proved under standard Lean axioms inside `namespace Papers.arxiv_2201_10364`.
- **Empirical / simulation sections**: Sections 1, 4.1, and 5 discuss PDE discretizations, Keras/TensorFlow network training layouts, runtime timings, and 1D/2D finite-volume experiments containing no mathematical theorems; the pairwise monotonicity loss (Definition 1) and composite monotone training loss (`eq_nwLoss`) are formalized over general vector-valued maps `alphaNet` (noting the ResNet index typo in Eq. (60) at `main.tex:486–487`).
- **Source statement repairs**: Three local statement/proof discrepancies in Section 4.3 (`theo_A` and Eq. (95)) are amended in full and accompanied by compiling counterexamples in `Papers/arxiv_2201_10364/Witnesses.lean`; see `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Key Declarations (`Papers.arxiv_2201_10364.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2201_10364.lean` | Paper root export | Re-exports all seven modules |
| `EntropyClosure.lean` | §§2.2, 3.1 (`eq_entropyOCP`–`eq_derivH`) | `maxwellBoltzmannEntropy`, `fenchel_young_maxwellBoltzmann`, `realizableSet`, `normalizedRealizableSet`, `reducedRealizableSet`, `kineticEntropy_entropyReconstruction_eq_dualObjective`, `ae_eq_entropyReconstruction_of_kineticEntropy_eq`, `gradient_minimalEntropy_eq_multiplier`, `strictConvexOn_minimalEntropy` |
| `RealizabilityAndScaling.lean` | §§3.1, 3.2, 4.2 (`eq_alpha0_recons`, `eq_scaled_alpha`, `eq_kershaw`, `eq_sampling_set`) | `reconstructAlphaZero`, `normalizedMultiplier`, `scaledMultiplier`, `minimalEntropy_scaled_eq`, `entropyOfNormalized`, `convexOn_entropyOfNormalized_iff`, `strictConvexOn_entropyOfNormalized`, `dualHessian_posDef`, `samplingSet`, `kershaw_order1`–`kershaw_order4_upper` |
| `NeuralArchitectures.lean` | §3.2 (`eq_ICnnKons`–`eq_nwLoss`, Definition 1), §4.3 | `contDiff_softplus`, `strictConvexOn_softplus`, `convexOn_iff_isMonotoneOperatorOn_gradient`, `preprocessInput`, `scaleEntropy`, `unscaleEntropy`, `projectNonnegWeights`, `icnnScaledClosure`, `icnnEntropyClosure`, `monotonicityLoss`, `sobolevLoss`, `icnnTrainingLoss`, `monotoneTrainingLoss` |
| `FeasibleGradientPolyhedron.lean` | §4.3 Theorem 1 (`theo_A`) | `feasibleGradientSet`, `feasibleGradientSetAt`, `gradientFaceHyperplane`, `isConvexPolyhedron_feasibleGradientSet`, `affineIndependent_of_mem_interior_convexHull`, `faceEvalEquiv`, `polyhedronVertex`, `feasibleSlack`, `sign_inner_vertex_sub_eq`, `theorem_feasibleGradientPolyhedron`, `theorem_feasibleGradientPolyhedron_strict`, `theorem_feasibleGradientPolyhedronAt` |
| `VertexDistanceBound.lean` | §4.3 (line 696), Theorem 2 (`lem_A`) | `feasibleGradientSet_pos_smul`, `unitRelVec`, `feasibleGradientSetAt_unit`, `faceTargetVec`, `faceNormalizedEquivAt`, `faceNormalizedEquivAt_polyhedronVertexAt`, `xiGradientRadius`, `gradSpread`, `norm_polyhedronVertex_sub_xi_le`, `theorem_vertexDistanceBoundAt` |
| `GeneralizationBound.lean` | §4.3 (Eqs. (94)–(95), lines 747–749), §§2.2 & 3.2 | `diam_feasibleGradientSetAt_le`, `sobolev_generalization_gap_bound`, `icnn_sobolev_generalization_gap_bound`, `opNorm_symm_ge_of_near_linear_dep`, `opNorm_symm_ge_of_near_parallel`, `opNorm_symm_ge_of_near_antiparallel`, `diam_feasibleGradientSetAt_ge_of_slack`, `diam_feasibleGradientSetOf_mono`, `momentVec_collisionInvariant_eq_zero`, `entropyDissipation_entropyReconstruction`, `hTheorem_entropyReconstruction_tfae` |
| `Witnesses.lean` | Non-vacuity & formalization notes witnesses | `witness_feasibleGradientPolyhedron_2D`, `witness_sobolev_generalization_gap_nonzero`, `witness_icnn_sobolev_gap_2D`, `witness_1D_M1_legendre_and_hessian`, `witness_samplingSet_nonempty_1D_M1`, `linearBoltzmannScattering`, `collisionInvariantSubmodule`, `witness_1D_M1_structurePreservation`, `witness_1D_M1_equilibrium_and_nonequilibrium`, `erratum_strict_inequality_counterexample`, `erratum_linearIndependent_counterexample`, `erratum_arbitrary_pair_diam_counterexample` |

## Canonical Foundations & Verification

The formalization builds directly on canonical shared definitions across `Mathlib`, `TauCeti`, and `PaperLib`, including `EuclideanSpace ℝ (Fin d)` and sup-normed `Fin d → ℝ`, `TauCeti.IsConvexPolyhedron`, `TauCeti.laplacePotential`, `TauCeti.realPerspective`, `TauCeti.fenchelConjugate`, `Optimization.Ficnn`, `Real.softplus`, `Real.relu`, `GameTheory.IsMonotoneOperatorOn`, and `Matrix.IsHermitian.eigenvaluesInc`.

Verified under standard Lean axioms via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2201_10364'
lake exe axioms --module 'Papers.arxiv_2201_10364'
```
