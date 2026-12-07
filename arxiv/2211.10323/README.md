# Möbius Inversion of Surfaces in the Minkowski 3-Space (`arXiv:2211.10323v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Marco Antônio do Couto Fernandes, *"Möbius inversion of surfaces in the Minkowski 3-space"* (`arXiv:2211.10323v1`, `M_bius_Inversion.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Möbius inversion of surfaces in the Minkowski 3-space*
- **Author(s)**: Marco Antônio do Couto Fernandes
- **Copyright**: Copyright © 2022 Marco Antônio do Couto Fernandes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.10323 (`arXiv:2211.10323v1`); arXiv math.DG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, construction, remark, lemma, proposition, theorem, corollary, and concrete example/counterexample in `M_bius_Inversion.tex` (`arXiv:2211.10323v1`, Sections 2–4; Section 1 is introductory motivation) is formalized strictly inside `namespace Papers.arxiv_2211_10323`.
- **Canonical shared carriers**: Built on `EuclideanSpace ℝ (Fin 3)`, `PseudoEuclidean` (`PaperLib.Geometry.PseudoRiemannian.{MinkowskiSpace,LorentzFrenet}`), `Manifold.IsEmbeddedSubmanifold`, `ParametricSurface`, `IsLocalHomeomorph.toHomeomorphOfIsProperMap`, `TauCeti.simplyConnectedSpace_sphere_euclideanSpace`, and Morse indices (`TauCeti.Analysis.Calculus.Morse.{Basic,Index}`).

## Formalization Notes

Two minor statement discrepancies in `arXiv:2211.10323v1` (`M_bius_Inversion.tex`) were identified and resolved with compiled Lean 4 counterexamples and sharp repairs, alongside two proof-body notes where the printed theorem statements hold verbatim:

1. **Action of $i_M$ on the hyperbolic plane $\mathbb{H}^2$** (`M_bius_Inversion.tex:325`, Section 3 following Eq. (3), `arXiv:2211.10323v1`):
   - *Source text*: States that points on $\mathbb{H}^2$ and on $\mathbb{S}^2_1$ are fixed points of $i_M$ (and swaps the quadric names in prose relative to Figure 1, where $\mathbb{S}^2_1 \subset R_1$ and $\mathbb{H}^2 \subset R_2 \cup R_3$; note also that in the left panel of Figure 1 for $i_M : R_1 \to R_1$, the arrow is drawn across the origin even though $\langle p, p \rangle > 0$ keeps $i_M(p)$ on the same ray from the origin as $p$, and the center panel draws $p$ in $z < 0$ while labeling $i_M : R_2 \to R_3$).
   - *Formalization note*: For any $q \in \mathbb{H}^2$, $\langle q, q \rangle = -1$, so $i_M(q) = q / \langle q, q \rangle = -q \neq q$. Thus in $R_1$, $i_M$ fixes $\mathbb{S}^2_1 \subset R_1$ pointwise (`mobiusInv_eq_self_of_mem_deSitterSphere`), while $i_M$ acts antipodally on $\mathbb{H}^2$ (`mobiusInv_eq_neg_of_mem_hyperbolicPlane`), exchanging the two sheets $\mathbb{H}^2 \cap R_2$ and $\mathbb{H}^2 \cap R_3$ and leaving no fixed points in $R_2$ or $R_3$. The counterexample $q = (0, 0, 1) \in \mathbb{H}^2 \cap R_2$ (with $i_M(q) = (0, 0, -1) \in R_3$) is verified by `Papers.arxiv_2211_10323.e2_mem_hyperbolicPlane`, `Papers.arxiv_2211_10323.mobiusInv_e2_ne_e2`, and `Papers.arxiv_2211_10323.not_forall_mobiusInv_eq_self_hyperbolicPlane`.
2. **Omitted $p_0 \neq 0$ hypothesis in Theorem 4.2** (`M_bius_Inversion.tex:490-492`, Section 4, `arXiv:2211.10323v1`):
   - *Source statement*: States that the parabolic set of $S_M(p_0, r)$ is empty if and only if $\sqrt{a^2 + b^2} > 2r + \sqrt{c^2 + r^2}$ or $|c| > 2r + \sqrt{a^2 + b^2 + r^2}$.
   - *Formalization note*: When $p_0 = (0, 0, 0)$ and $r > 0$, neither inequality holds ($\sqrt{0^2 + 0^2} = 0 \le 3r$ and $|0| = 0 \le 3r$), yet the parabolic set of $S_M(0, r)$ is empty: for $p = r w \in S(0, r) \setminus LC$ ($\|w\| = 1$), $f(w) = r^2(1 + 2w_2^2) > 0$ and $g(w) = 3r^2(2w_2^2 - 1) = -3\langle p, p \rangle \neq 0$, giving $\bar{K} \neq 0$ everywhere on $S_M(0, r)$ (for instance, $K_E = -3r^2 < 0$ at the equator $i_M(\pm r, 0, 0) = (\pm 1/r, 0, 0)$ and $K_E = 9r^2 > 0$ at the pole images $i_M(0, 0, \pm r) = (0, 0, \mp 1/r)$). Geometrically, $S(0, r)$ intersects $LC$ along the two circles $z = \pm r / \sqrt{2}$, so $S_M(0, r)$ is unbounded and non-compact, avoiding the intermediate-value sign change that forces parabolic points when $p_0 \neq 0$. This counterexample is verified by `Papers.arxiv_2211_10323.parabolicSet_invertedSphere_zero_empty` and `Papers.arxiv_2211_10323.not_parabolicSet_invertedSphere_empty_iff_all`. Adding `p₀ ≠ 0` yields the sharp characterization `Papers.arxiv_2211_10323.parabolicSet_invertedSphere_empty_iff`. Corollary 4.4 (`isOvaloid_invertedSphere_iff`) holds verbatim without `p₀ ≠ 0` because ovaloids are compact by definition and $S_M(0, r)$ is unbounded.
3. **Proof-body notes (statements valid as printed)**:
   - *Sign in the proof of Theorem 3.2* (`M_bius_Inversion.tex:403`): The proof prints $\bar{l}_M = (\bar{l} + \alpha E) / \langle \varphi, \varphi \rangle^3$ (and analogously for $\bar{m}_M, \bar{n}_M$) with $\alpha = -2\langle N, \tilde{\varphi}\rangle$. Because $\det R_\varphi = -1$ reverses the Minkowski cross product orientation, the exact identities are $\bar{l}_M = (-\bar{l} + \alpha E) / \langle \varphi, \varphi \rangle^3$ (`extL_mobiusInv`, `extM_mobiusInv`, `extN_mobiusInv`). The sign cancels identically in both `extPrincipalCurvatureBDE_mobiusInv` and `extParabolicFun_mobiusInv`, so Theorem 3.2 and Corollary 3.3 hold verbatim.
   - *Diagonal limit in the proof of Lemma 4.5* (`M_bius_Inversion.tex:568-569`): The proof writes $c = \inf\{\cos\theta(q) : q \in S\} > 0$ without excluding $q = p$ (where $\theta(p)$ is undefined and $\cos\theta(q) \to 0$ as $q \to p$ along $S$). The formalization establishes the uniform radius $R > 0$ rigorously in `UniformSphere.lean` by combining a local second-order Taylor quadratic lower bound near the diagonal with compactness off a diagonal neighborhood.

## Module Map

| Module | Source Coverage | Main Declarations |
| :--- | :--- | :--- |
| [Minkowski3.lean](Papers/arxiv_2211_10323/Minkowski3.lean) | Sec. 2, Eq. (3) | `minkowskiBilin`, `minkowskiInner`, `minkowskiNorm`, `IsSpacelike`, `IsTimelike`, `IsLightlike`, `minkowskiCross`, `lightCone`, `deSitterSphere`, `hyperbolicPlane`, `regionR1`, `regionR2`, `regionR3` |
| [MobiusInversion.lean](Papers/arxiv_2211_10323/MobiusInversion.lean) | Sec. 3, Thm. 3.1 | `mobiusInv`, `mobiusInvSet`, `lorentzRefl`, `mobiusInvComplDiffeomorph`, `mobiusInvR1Diffeomorph`, `mobiusInvR23Diffeomorph`, `mobiusInvSet_eq_image_of_isCompact`, `disjoint_mobiusInvSet_lightCone_of_isCompact`, `isBounded_mobiusInvSet_iff_disjoint_lightCone`, `mobiusInv_e2_ne_e2`, `not_forall_mobiusInv_eq_self_hyperbolicPlane` |
| [CurvatureLines.lean](Papers/arxiv_2211_10323/CurvatureLines.lean) | Sec. 2 & Sec. 3, Thm. 3.2, Cor. 3.3 | `minkE`, `minkF`, `minkG`, `extL`, `extM`, `extN`, `extPrincipalCurvatureBDE`, `lightlikePrincipalLocus`, `locusOfDegeneracy`, `extParabolicFun`, `extPrincipalCurvatureBDE_mobiusInv`, `isPrincipalCurvatureLine_mobiusInv_iff`, `mem_locusOfDegeneracy_mobiusInv_iff`, `mem_lightlikePrincipalLocus_mobiusInv_iff` |
| [ParabolicSet.lean](Papers/arxiv_2211_10323/ParabolicSet.lean) | Sec. 4, Thm. 4.1 | `euclidSphere`, `invertedSphere`, `infDist_lightCone`, `disjoint_euclidSphere_lightCone_iff`, `homeomorph_invertedSphere_iff`, `parabolicSet`, `mem_parabolicSet_iff_of_submanifold` |
| [SphereParabolic.lean](Papers/arxiv_2211_10323/SphereParabolic.lean) | Sec. 4, Fig. 2, Thm. 4.2 ($p_0=0$) | `sphereF`, `sphereG`, `parabolicSet_euclidSphere_eq_empty`, `mem_parabolicSet_invertedSphere_iff`, `invSphereExPoint`, `invSphereExPoint_mem_invertedSphere`, `invSphereExPoint_mem_parabolicSet`, `euclidSphere_not_preserve_parabolicSet`, `parabolicSet_invertedSphere_zero_empty`, `not_parabolicSet_invertedSphere_empty_iff_all` |
| [SphereCharacterization.lean](Papers/arxiv_2211_10323/SphereCharacterization.lean) | Sec. 4, Thm. 4.2 ($p_0 \neq 0$) | `parabolicSet_invertedSphere_empty_iff` |
| [ClosedSurfaces.lean](Papers/arxiv_2211_10323/ClosedSurfaces.lean) | Sec. 4 setup | `IsClosedSurface`, `exists_sliceChart_param`, `gaussCurvature_eq_of_submanifold` |
| [Ovaloids.lean](Papers/arxiv_2211_10323/Ovaloids.lean) | Sec. 4, Rem. 4.3, Cor. 4.4 | `HasA1PlusContactAt`, `IsOvaloid`, `isOvaloid_iff_parabolicSet_eq_empty`, `isClosedSurface_euclidSphere`, `isOvaloid_euclidSphere`, `isOvaloid_invertedSphere_iff` |
| [OvaloidConvexity.lean](Papers/arxiv_2211_10323/OvaloidConvexity.lean) | Sec. 4 inward Gauss map $N_E$ | `IsInwardUnitNormal`, `inwardNormal`, `contDiffAt_unitNormal`, `exists_sliceChart_inwardNormal`, `continuous_inwardNormal` |
| [HadamardConvexity.lean](Papers/arxiv_2211_10323/HadamardConvexity.lean) | Sec. 4 Hadamard convexity steps | `inwardNormalHomeomorph`, `strictly_convex_of_isOvaloid`, `tangentPlane_inter_eq_singleton_of_isOvaloid` |
| [UniformSphere.lean](Papers/arxiv_2211_10323/UniformSphere.lean) | Sec. 4, Lem. 4.5 | `exists_uniform_containingSphere_of_isOvaloid`, `isClosedSurface_mobiusInvSet`, `isClosedSurface_translate`, `isOvaloid_translate` |
| [OvaloidsInversion.lean](Papers/arxiv_2211_10323/OvaloidsInversion.lean) | Sec. 4, Thm. 4.6, Figs. 2 & 3 | `exists_translation_isOvaloid_mobiusInvSet`, `isClosedSurface_invertedSphere_example`, `not_isOvaloid_invertedSphere_example`, `isOvaloid_invertedSphere_example` |

The root umbrella module is [../arxiv_2211_10323.lean](Papers/arxiv_2211_10323/).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2211_10323
```
