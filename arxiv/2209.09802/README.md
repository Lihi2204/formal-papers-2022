# Structural Stability of Invasion Graphs for Lotka–Volterra Systems

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Pablo Almaraz, Piotr Kalita, José A. Langa, and Fernando Soler-Toscano**,
*"Structural stability of invasion graphs for Lotka--Volterra systems"*,
`arXiv:2209.09802v6` (`ecology_v03_03_24_submit_PK.tex`, https://arxiv.org/abs/2209.09802).

All declarations live inside `namespace Papers.«arxiv-2209.09802»` and verify under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axioms and zero
unproved conjecture hypotheses.

---

## Scope & Mathematical Summary

- **Sections 2 & Appendix C (`System.lean`, `Semiflow.lean`, `Attractor.lean`, `Takeuchi.lean`)**:
  Lotka–Volterra ODE `(1)` $u_i' = u_i(b_i + (Au)_i)$ on the nonnegative orthant
  $\overline{C}_+ = [0, \infty)^\iota$; forward and backward invariance of faces $C_+^J$ and
  $\overline{C}_+ \setminus C_+^J$ via the exponential integral identity; Appendix C
  Volterra–Lyapunov matrix stability properties (principal submatrices, Hurwitz stability,
  nonsingularity, strict row diagonal dominance, openness, positive-definite LCP uniqueness,
  and the separation witnesses `appendixC_exists_hurwitz_not_dStable` and
  `appendixC_exists_dStable_not_vlStable`);
  global forward semiflow `lvSemiflow` and compact global attractor `lvGlobalAttractor`
  (Theorem 8); Theorem 5 (`takeuchi_thm_3_2_1`, Takeuchi's GASS theorem) proved from first
  principles via the Goh–Takeuchi logarithmic Lyapunov function; and subcommunity GASS restriction
  (Corollary 6: `subvector_gassOf_eq`, `orderedSubvector_gassOf_eq`).
- **Section 3 (`InvariantManifolds.lean`, `Linearization.lean`)**:
  Local $C^k$ unstable manifold theorem (`local_unstable_manifold_thm`) and Hadamard–Perron
  tangent-splitting theorem (`hadamard_perron_thm`) instantiated from a standalone Lyapunov–Perron
  contraction proof in `PaperLib.Analysis.ODE.UnstableManifold`; admissible communities
  $\mathcal{E}(A, b)$ (Definition 9), unique community equilibria $u^*(I)$, block-triangular
  linearization `(2)`, Hurwitz stability of $B^{11}$ (Lemma 10, `isHurwitzStable_lvBlock11`),
  block characteristic polynomial and spectrum (Lemma 11, `spectrum_lvJacobian_equilibrium`), and
  external invasion-rate characterization of spectral hyperbolicity (Section 4.2, Remark 25,
  `isSpectrallyHyperbolic_lvJacobian_iff`).
- **Section 4 (`InvasionDefs.lean`, `InvasionGraph.lean`)**:
  External invasion rates $r_i(I)$ (Definition 12, Remarks 13–14), invasion scheme
  $\mathbb{IS}(i, I)$, Hofbauer–Schreiber Invasion Graph `invasionDigraph` (Algorithm 15),
  global-attractor heteroclinic connection digraph `attractorConnectionDigraph` (Definition 17),
  and subcommunity-GASS Information Structure `informationStructureDigraph` (Algorithm 19);
  Hofbauer's heteroclinic sign lemma (Lemma 16), absence of homoclinic orbits for
  Volterra–Lyapunov stable systems, unstable-cone heteroclinic existence (Theorem 18,
  `exists_heteroclinic_to_subcommunityGASS`), inclusions $\mathrm{IG} \subseteq \mathrm{IS}
  \subseteq \mathcal{A}$ unconditionally (Corollary 22, Theorem 23) and
  $\mathrm{IG} = \mathrm{IS} = \mathcal{A}$ under spectral hyperbolicity (Corollary 24,
  `invasionDigraph_eq_attractorConnectionDigraph`, `informationStructureDigraph_eq_invasionDigraph`);
  plus the conditional gradient-semiflow global attractor decomposition
  (`lvGlobalAttractor_structure_of_isGradientSystem`) and cooperative acyclicity
  (`acyclic_invasionDigraph_of_offDiag_nonneg`).
- **Section 5 (`StructuralStability.lean`)**:
  Local structural stability under Frobenius/Euclidean perturbations $(A, b)$ around
  $(\overline{A}, \overline{b})$ (Theorem 28, `structural_stability_thm`), preserving
  Volterra–Lyapunov stability, $\mathcal{E}(A, b)$, spectral hyperbolicity, $\mathbb{IS}$,
  `invasionDigraph`, and `attractorConnectionDigraph`; unique maximal open stability neighborhood
  $\mathcal{N}$ (Theorem 29, `existsUnique_maximal_isStabilityNeighborhood`); convexity of
  admissible communities and invasion rates (Lemma 30, `convex_admissibleCommunities_and_invasionRate`);
  equivalence $\mathrm{IG}(A, b) = \mathrm{IG}(A, \overline{b}) \iff \mathbb{IS}(A, b) =
  \mathbb{IS}(A, \overline{b})$ on hyperbolic parameters, open `ConvexCone` structure on
  $\mathcal{N}$ (Theorem 32, `maximalStabilityConvexCone`), finite pairwise-disjoint open convex
  cone decomposition of $\mathbb{R}^n \setminus \mathcal{C}$
  (`exists_finite_open_convexCone_partition`), and containment of the nonhyperbolic locus
  $\mathcal{C}$ in a finite union of $(n - 1)$-dimensional hyperplanes
  (`nonhyperbolicSet_subset_biUnion_ker`, `finrank_ker_nonhyperbolicLinearForm`).
- **Appendices A & B (`MorseSmaleAndSymmetric.lean`, `MorseSmale2D.lean`, `Errata.lean`)**:
  Gradient-like Morse–Smale ODE definition (Definition 33), exact rational verification of the
  3-species example `(4)` (Example 34, including all six admissible communities, exact Jacobians,
  and non-transversality in $\mathbb{R}^3$, yielding `not_isGradientMorseSmaleODE_morseExample`),
  full gradient-like Morse–Smale proof for the 2-species restriction `(5)` (`MorseSmale2D.lean`:
  `admissibleCommunities_and_equilibria_morseExample2D`,
  `isOpen_odeUnstableSet_zero_morseExample2D`, `isGradientMorseSmaleODE_morseExample2D`),
  MacArthur's quadratic Lyapunov function `(6)` for symmetric $A$, strict decrease along `IG` edges
  for symmetric matrices with nonsingular principal minors (Lemma 37,
  `macArthurLyapunov_lt_of_invasionDigraph_adj`), resolved 1D and symmetric special cases of
  Appendix B's open research questions (Questions 35 and 36), and stability synthesis and
  companion examples in `Errata.lean` (`morseExample_structural_stability_nonvacuous`,
  `cyclicCounterexampleA`).

---

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2209.09802/System.lean` | Cones $\overline{C}_+, C_+, C_+^J$, LV vector field `(1)`, exponential integral formula, face invariance, Appendix C matrix/LCP bridges |
| `Papers/arxiv-2209.09802/Semiflow.lean` | Global forward existence/uniqueness `lvSol`, Lipschitz dependence, continuous semigroup `lvSemiflow` |
| `Papers/arxiv-2209.09802/Attractor.lean` | Compact absorbing ball, asymptotic compactness, compact global attractor `lvGlobalAttractor` (Theorem 8) |
| `Papers/arxiv-2209.09802/Takeuchi.lean` | Unique LCP equilibrium `gassOf`, Goh–Takeuchi Lyapunov function, Theorem 5 (`takeuchi_thm_3_2_1`) & Corollary 6 |
| `Papers/arxiv-2209.09802/InvariantManifolds.lean` | Local $C^k$ unstable manifold (`local_unstable_manifold_thm`) and Hadamard–Perron (`hadamard_perron_thm`) |
| `Papers/arxiv-2209.09802/Linearization.lean` | Section 3.1 admissible communities (Definition 9), block linearization `(2)`, Lemmas 10 & 11, Remark 25 |
| `Papers/arxiv-2209.09802/InvasionDefs.lean` | Section 4 invasion rates (Definition 12), invasion scheme $\mathbb{IS}$, `invasionDigraph` (Algorithm 15), `attractorConnectionDigraph` (Definition 17), `subcommunityGASS`, `informationStructureDigraph` (Algorithm 19) |
| `Papers/arxiv-2209.09802/InvasionGraph.lean` | Section 4 equivalence theorems (Lemma 16, Theorem 18, Corollary 22, Theorem 23, Corollary 24), conditional gradient attractor structure, cooperative acyclicity |
| `Papers/arxiv-2209.09802/StructuralStability.lean` | Section 5 local structural stability (Theorem 28), maximal open convex stability cones (Theorems 29 & 32, Lemma 30), hyperplane union for $\mathcal{C}$ |
| `Papers/arxiv-2209.09802/MorseSmaleAndSymmetric.lean` | Appendix A Morse–Smale counterexample (Example 34, `(4)`) & transversal 2D edge `(5)`; Appendix B MacArthur Lyapunov theory (Lemma 37) |
| `Papers/arxiv-2209.09802/MorseSmale2D.lean` | Full Appendix A gradient-like Morse–Smale theorem `isGradientMorseSmaleODE_morseExample2D` for the 2-species restriction `(5)` |
| `Papers/arxiv-2209.09802/Errata.lean` | Joint structural stability synthesis (`morseExample_structural_stability_nonvacuous`), cyclic 3-species example, and companion verifications |
| `Papers/arxiv-2209.09802.lean` | Top-level umbrella re-exporting all modules of `Papers.«arxiv-2209.09802»` |

General paper-independent prerequisites developed alongside this formalization reside in
`PaperLib/LinearAlgebra/Matrix/VolterraLyapunov.lean` and
`PaperLib/Analysis/ODE/UnstableManifold.lean`.

---

## Formalization Notes

The notes below record clarifying conventions and minor numerical rounding observations for
Pablo Almaraz, Piotr Kalita, José A. Langa, and Fernando Soler-Toscano, *"Structural stability of
invasion graphs for Lotka--Volterra systems"*, `arXiv:2209.09802v6`
(`ecology_v03_03_24_submit_PK.tex`), together with the corresponding verifications in
`Papers/arxiv-2209.09802/Errata.lean`.

---

### 1. Nonconstancy Convention in Hofbauer's Heteroclinic Sign Lemma (Section 4.1, Lemma 16)

- **Compiled location**: Section 4.1, Lemma 16 (`ecology_v03_03_24_submit_PK.tex`, lines 430–432;
  see also Algorithm 15 Step 2, line 426).
- **Convention**: Lemma 16 states that if $\gamma(t)$ is a solution of `(1)` with
  $\lim_{t \to -\infty} \|\gamma(t) - u^j\| = 0$ and $\lim_{t \to \infty} \|\gamma(t) - u^k\| = 0$
  between equilibria whose external invasion rates are nonzero, then there exists a directed edge
  $J(u^j) \to J(u^k)$ in the Invasion Graph (`IG`). Because Algorithm 15 Step 2 (line 426)
  requires distinct communities ($I \neq J$), `invasionDigraph` is irreflexive
  (`isLoopless_invasionDigraph`); for a constant equilibrium trajectory $\gamma(t) \equiv u^*$
  (see `hofbauer_constant_trajectory_counterexample` on `Fin 1`), $J(u^j) = J(u^k)$ does not
  form an edge.
- **Formalized resolution**: `hofbauer_lemma_gradient`,
  `hofbauer_lemma_gradient_of_isSpectrallyHyperbolic`, and
  `attractorConnectionDigraph_le_invasionDigraph` explicitly carry the distinctness/nonconstancy
  condition $u_1^* \neq u_2^*$ (or $I_1 \neq I_2$, which follows automatically for nonconstant
  trajectories of Volterra–Lyapunov stable systems by `eq_const_of_homoclinic_vlStable`), while
  `hofbauer_invasion_signs_of_heteroclinic` states the underlying invasion-rate sign implications
  unconditionally.

---

### 2. Rounded GASS Coordinate in the Figure 2 Caption (Appendix A, Example 34)

- **Compiled location**: Appendix A, Example 34, Figure 2 caption
  (`ecology_v03_03_24_submit_PK.tex`, line 754).
- **Observation**: For the 3-species system `(4)`, the Figure 2 caption lists the feasible GASS
  equilibrium as $u^* = (0.2633778, 0.1695335, 0.377100)$. Exact rational arithmetic
  (`admissibleCommunities_and_equilibria_morseExample`) gives
  $$u^* = \left(\frac{76239}{287942},\, \frac{24535}{143971},\, \frac{54789}{143971}\right)
    \approx (0.2647721,\, 0.1704163,\, 0.3805558),$$
  so the third coordinate is approximately $0.380556$ rather than $0.377100$ (a rounding
  difference of $\approx 0.00346$ that does not affect feasibility or any topological/dynamical
  conclusion of Example 34).

## Source & Attribution

- **Title**: *Structural stability of invasion graphs for Lotka--Volterra systems*
- **Author(s)**: Pablo Almaraz, Piotr Kalita, José A. Langa, Fernando Soler-Toscano
- **Copyright**: Copyright © 2022 Pablo Almaraz, Piotr Kalita, José A. Langa, Fernando Soler-Toscano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.09802 (`arXiv:2209.09802v6`); arXiv math.DS (2022; updated 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
