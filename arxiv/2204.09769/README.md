# Formalization of `arXiv:2204.09769v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Chongyang Deng, Tsung-wei Hu, and Ming-Jun Lai, *"The Harmonic GBC Function Map is a Bijection if the Target Domain is Convex"* (`arXiv:2204.09769v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or external axioms.

## Formalization Notes

All items below refer to the compiled source `DHLpaper.tex` (`arXiv:2204.09769v1`, lines `1`–`1049`). In each case the literal statement in the preprint omits a hypothesis required for mathematical validity, and the formalization proves a sharp amended statement alongside a compiling counterexample on canonical carriers satisfying all literal assumptions.

### 1. Lemma 2.7 (`DHLpaper.tex`, lines 448–451)

- **Compiled statement**: *"If $u$ is non-constant harmonic function, then $C(u)$ is an empty set or a collection of finitely many isolated points."*
- **Note**: Even on a bounded convex Jordan domain `Ω = ball (0 : ℂ) 1` with `u ∈ C⁰(closure Ω)`, the critical set `C(u)` of a non-constant harmonic function need not be finite; isolated zeros of `∂u/∂x - i ∂u/∂y` can form a countably infinite sequence accumulating on `∂Ω`. (Notice that the unnumbered Remark following Lemma 2.7 at lines 464–471 accurately refers to Hausdorff dimension `0`, i.e., discreteness, whereas the lemma statement and proof at lines 457–461 conclude finiteness.)
- **Formalized counterexample**: `Papers.arxiv_2204_09769.isoZeroCounterexample` (`Re((1 - z)^2 cos(log(1 - z)))` on `ball (0 : ℂ) 1`) in `Papers/arxiv_2204_09769/ErrataCriticalExtremaWitnesses.lean` is harmonic on `ball (0 : ℂ) 1` (`harmonicOnNhd_isoZeroCounterexample`), continuous on `closedBall (0 : ℂ) 1` (`continuousOn_isoZeroCounterexample`), and non-constant (`nonconstant_isoZeroCounterexample`), yet has infinitely many interior critical points in `(0, 1)` accumulating at `1` (`infinite_criticalSet_isoZeroCounterexample`).
- **Amended formalization**: `Papers.arxiv_2204_09769.isDiscrete_criticalSet_of_harmonicOnNhd` and `Papers.arxiv_2204_09769.finite_criticalSet_inter_of_isCompact` in `Papers/arxiv_2204_09769/CriticalPoints.lean` establish discreteness of `criticalSet u Ω` in `Ω`, absence of accumulation points in `Ω`, and finiteness of `criticalSet u Ω ∩ K` on every compact subset `K ⊆ Ω`.

### 2. Theorem 2.10 (`DHLpaper.tex`, lines 514–517)

- **Compiled statement**: *"Suppose that $u: \Omega \rightarrow \mathbb{R}^2$ is a harmonic function. If $\# Max_u = \# Min_u = 1$, then $C(u)=\emptyset$."*
- **Note**:
  1. **Codomain typo**: The statement writes $\mathbb{R}^2$, whereas Definition 2.9 of `Max_u` / `Min_u` (lines 503–512) and the proof (lines 518–525) use real-valued $u : \Omega \to \mathbb{R}$.
  2. **Omitted non-constancy**: For constant `u = 0` on `ball (0 : ℂ) 1`, both `Max_u` and `Min_u` equal the connected boundary circle `sphere (0 : ℂ) 1`, yet `criticalSet u (ball 0 1) = ball 0 1 ≠ ∅`.
  3. **Omitted boundedness / continuity on closure**: Even for a non-constant harmonic function smooth (`C^∞`) up to the boundary on a convex (hence simply connected) unbounded domain, or harmonic on `ball (0 : ℂ) 1` and smooth everywhere on `closedBall (0 : ℂ) 1` except at one boundary point, `Max_u` and `Min_u` can each be singletons while `C(u)` is nonempty.
- **Formalized counterexamples**: In `Papers/arxiv_2204_09769/ErrataCriticalExtremaWitnesses.lean`:
  - `cu_const_counterexample` (`u = 0` on `ball (0 : ℂ) 1`).
  - `uhpHarmonic` (`Re(-1 / (z + i) + z / 4)`) on the convex unbounded upper half-plane `uhpDom = {z | 0 < z.im}`: `C^∞` on `closure uhpDom` (`contDiffOn_uhpHarmonic`), non-constant (`nonconstant_uhpHarmonic`), with singleton `boundaryLocalMaxSet_uhpHarmonic` and `boundaryLocalMinSet_uhpHarmonic`, yet `I ∈ criticalSet uhpHarmonic uhpDom` (`mem_criticalSet_uhpHarmonic`).
  - `cayleyHarmonic` on the bounded convex domain `ball (0 : ℂ) 1`: harmonic on `ball (0 : ℂ) 1` (`harmonicOnNhd_cayleyHarmonic`), `C^∞` on `closedBall 0 1 \ {1}` (`contDiffOn_cayleyHarmonic_sdiff_one`), non-constant (`nonconstant_cayleyHarmonic`), with singleton `boundaryLocalMaxSet_cayleyHarmonic` and `boundaryLocalMinSet_cayleyHarmonic`, yet `0 ∈ criticalSet cayleyHarmonic (ball 0 1)` (`mem_criticalSet_cayleyHarmonic`).
- **Amended formalization**: `Papers.arxiv_2204_09769.criticalSet_eq_empty_of_isConnected_boundaryLocalMaxOrMin` in `Papers/arxiv_2204_09769/BoundaryExtrema.lean` proves `criticalSet u Ω = ∅` for non-constant harmonic `u : ℂ → ℝ` continuous on `closure Ω` on a bounded Jordan domain `Ω` whenever either `boundaryLocalMaxSet u Ω` or `boundaryLocalMinSet u Ω` is connected.

### 3. Lemma 2.13 (`DHLpaper.tex`, lines 632–637)

- **Compiled statement**: *"Under the same assumptions in Lemma 2.12, the number of all isolated points in the pre-image set ${\bf F}^{-1}(u,v)$ is a constant overall $(u,v) \in \mathring{W}$."* (Referring to Lemma 2.12, lines 616–621: $F : K \to T$ continuous local homeomorphism on a compact set $K \subset V$ with $T \subset W$ connected.)
- **Note**: Without a boundary-preservation / properness hypothesis (`MapsTo F (frontier V) (frontier W)`), `F` need not be surjective onto `W`, nor must the fiber cardinality over `w ∈ W` be constant.
- **Formalized counterexamples**: In `Papers/arxiv_2204_09769/ErrataCoveringPolygonWitnesses.lean`:
  - `l2_id_counterexample`: `id` on `closedBall (0 : ℂ) 1` into `ball (0 : ℂ) 2` has fiber cardinalities `1` at `0` and `0` at `3 / 2`.
  - `l2_exp_counterexample`: `Complex.exp` on the convex Jordan domain `expStripDom = (-1, 1) × (0, 3π)` into `ball (0 : ℂ) (Real.exp 2)` is harmonic and a local homeomorphism on `closure expStripDom` mapping `closure expStripDom` into `ball 0 (Real.exp 2)`, yet has fiber cardinalities `2` at `I` and `1` at `-1` (both in the interior image).
- **Amended formalization**: `Papers.arxiv_2204_09769.ncard_preimage_eq_const_of_isLocalHomeomorphOn` in `Papers/arxiv_2204_09769/BoundaryAndSurjectivity.lean` proves automatic confinement `MapsTo F V W` and constant finite fiber cardinality across all `w ∈ W` for Jordan domains `V, W` when `F` is a local homeomorphism on `V`, continuous on `closure V`, and maps `frontier V` into `frontier W`.

### 4. Theorem 2.14 (`DHLpaper.tex`, lines 696–701)

- **Compiled statement**: *"Suppose $V$, $W$ are two polygons in $\mathbb{R}^2$. Let ${\bf F}: V \rightarrow W$ be a harmonic GBC map. Then ${\bf F}$ is an injection from $V$ to $W$."*
- **Note**: The statement omits convexity of the target polygon `W` (as well as positive orientation of the polygons so the boundary map is orientation-preserving), even though lines 431–432 earlier note Jacobson's counterexample `[J13]` when `W` is non-convex. Without convexity of `W`, `gbcMap` need not map into `W` and need not be injective.
- **Formalized counterexample**: `Papers.arxiv_2204_09769.thm1_counterexample` in `Papers/arxiv_2204_09769/ErrataCoveringPolygonWitnesses.lean` constructs the positively oriented diamond `diamondPoly = (1, i, -1, -i)` and positively oriented non-convex dart `dartPoly = (2, -2 + i, 0, -2 - i)`, showing `¬ Convex ℝ dartPoly.closedRegion` and proving that for every harmonic GBC family `ϕ` on `diamondPoly`, `gbcMap dartPoly ϕ 0 = -1/2 ∉ dartPoly.closedRegion` and `gbcMap dartPoly ϕ` takes equal values at two distinct points `t₁ ≠ t₂` in `diamondPoly.interiorRegion`.
- **Amended formalization**: `Papers.arxiv_2204_09769.injOn_gbcMap_of_convex` in `Papers/arxiv_2204_09769/PolygonBijectivity.lean` establishes injectivity and single interior preimages for positively oriented simple polygons `Vpoly, Wpoly` when `Wpoly.closedRegion` is convex.

### 5. Theorem 3.1 (`DHLpaper.tex`, Section 3, item 2, lines 781–799)

- **Compiled statement** (quoting Alessandrini–Nesi 2009 `[AN08]`): *"Let $\Phi: \partial B \mapsto \gamma\subset \mathbb{R}^2$ be an orientation preserving diffeomorphism of class $C^1$ onto a simple closed curve $\gamma$. Let $D$ be the bounded domain such that $\partial D = \gamma$. Let ${\bf U} \in C^2(\mathring{B}; \mathbb{R}^2)\cap C^1(\overline{B}; \mathbb{R}^2)$ be the solution to the Dirichlet boundary problem of Laplace equation ... Then the mapping ${\bf U}$ is a diffeomorphism of $B$ onto $D$ if and only if $\det(\nabla {\bf U}) > 0$ everywhere on $\partial B$."* (Equation (7).)
- **Note**: The equivalence cited from Theorem 1.3 of Alessandrini–Nesi (`Ann. Sc. Norm. Super. Pisa Cl. Sci. (5)` 8 (2009), 451–468) requires nonvanishing Jacobian on the *closed* disk $\overline{B}$ (i.e., $U$ is a diffeomorphism of $\overline{B}$ onto $\overline{D}$, or equivalently of $B$ onto $D$ with $\det(\nabla U) \neq 0$ on $\overline{B}$). Without ruling out boundary critical points on $\partial B$, a harmonic mapping can be a diffeomorphism of the open disk $B$ onto $D$ with orientation-preserving $C^1$ boundary parameterization onto $\partial D$ while having $\det(\nabla U) = 0$ at a boundary point of $\partial B$. (Also note minor spelling typos in the heading/author reference: *"Alexssandrini"* and *"C1. Sci."* instead of *"Cl. Sci."*.)
- **Formalized counterexample**: `Papers.arxiv_2204_09769.keycondition_counterexample` in `Papers/arxiv_2204_09769/ErrataCoveringPolygonWitnesses.lean` defines `keyCondMap z = z - z̄ / 2 - z̄^2 / 4` on `closedBall (0 : ℂ) 1` and proves that it is harmonic on `ball (0 : ℂ) 1`, smooth (`C^∞`) on `closedBall (0 : ℂ) 1`, satisfies `IsC1OrientationPreservingBoundary D keyCondMap` for the Jordan domain `D = keyCondMap '' ball (0 : ℂ) 1`, is a bijection `closedBall 0 1 → closure D` and `ball 0 1 → D` with smooth inverse on `D`, yet satisfies `(fderiv ℝ keyCondMap 1).det = 0` at `1 ∈ sphere (0 : ℂ) 1`.
- **Amended formalization**: In `Papers/arxiv_2204_09769/AlessandriniNesi.lean`, `alessandrini_nesi_sufficiency` proves the forward sufficiency direction (including strict interior and boundary Jacobian positivity, bijectivity on `ball 0 1 → D` and `closedBall 0 1 → closure D`, and smooth diffeomorphism on `ball 0 1 → D`), while `alessandrini_nesi_closure_iff` proves the full equivalence `(BijOn U (closedBall 0 1) (closure D) ∧ ∀ z ∈ closedBall 0 1, (fderivWithin ℝ U (closedBall 0 1) z).det ≠ 0) ↔ ∀ z ∈ sphere 0 1, 0 < (fderivWithin ℝ U (closedBall 0 1) z).det`.

## Source & Attribution

- **Title**: *The Harmonic GBC Function Map is a Bijection if the Target Domain is Convex*
- **Author(s)**: Chongyang Deng, Tsung-wei Hu, Ming-Jun Lai
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2204.09769v1 (`arXiv:2204.09769v1`); arXiv math.NA (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source analyzed**: `DHLpaper.tex` (`arXiv:2204.09769v1`, compiled lines `1`–`1049` up to `\end{document}`; uncompiled ancillary `.tex` files `CreditAuthorStatement.tex`, `HarmonicGBC2022.tex`, and `HighLights.tex` and post-`\end{document}` draft lines are outside the compiled paper).
- **Axiom profile**: Verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every cited external theorem used in the paper — including the `C¹` Hopf Umlaufsatz and the Alessandrini–Nesi boundary Jacobian criterion — is proved directly from `Mathlib`, `TauCeti`, and `PaperLib` foundations.
- **Formalized scope**: Every mathematical definition, construction, lemma, theorem, example, and remark construction in `DHLpaper.tex` is formalized inside `namespace Papers.arxiv_2204_09769`, including Equations (1) and (3), inactive collinear vertex insertion (`insertVertex`), Theorems 2.1 and 2.2, Lemmas 2.3, 2.4, 2.8, 2.11, and 2.12, Theorem 2.15, the `expTwistExample` non-injectivity witness (Example 2.5), triangle injectivity, Figure 4 directional extremal geometry (`dirMaxFace`/`dirMinFace`), Figure 5 (`Pic.jpg`) covering-sheet contradiction, the `C¹` Hopf Umlaufsatz and Alessandrini–Nesi criterion (Theorem 3.1, Equation (7), Section 3, item 2), and existence and uniqueness of harmonic GBCs on polygonal domains with a hole (`IsHarmonicGBCFamilyWithHole`, Section 3, item 4), together with adjusted formulations and compiling genuine-carrier counterexamples for five source discrepancies documented in [Formalization Notes](#formalization-notes).
- **Figures, empirical demonstrations, and open problems**: Figures `1`–`3` (`deformTomato2H.jpg`, `frog2moon.jpg`, `bookL2H.jpg`), Figure `6` (`Jtri.jpg`, `Jtri2.jpg`), and Figures `7`–`8` (`gbcEx1.jpg`–`gbcEx16.jpg`) present empirical bivariate-spline image deformations and numerical contour plots illustrating the formalized harmonic GBC theory; Section 3, items 1 and 4 pose open research questions on non-convex boundary arrangements and hole-domain bijectivity (while establishing the non-convex failure witness `thm1_counterexample` and perforated-domain harmonic GBC theory `IsHarmonicGBCFamilyWithHole`), and Section 3, item 5 gives qualitative commentary on $\mathbb{R}^3$.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2204_09769.lean` | Umbrella export re-exporting all 13 paper modules |
| `Papers/arxiv_2204_09769/HarmonicPrelims.lean` | Real Jacobian determinant vs. `Complex.complexJacobian`, harmonic $C^\infty$ regularity and identity principle, `dirProj`, Lemma 2.4, Section 3, item 2 smooth inverse, and Example 2.5 (`expTwistExample`) |
| `Papers/arxiv_2204_09769/BoundaryAndSurjectivity.lean` | Carathéodory boundary orientation (`IsOrientationPreservingOnBoundary`), Lemma 2.3, Lemma 2.12, amended Lemma 2.13, and Theorem 2.15 |
| `Papers/arxiv_2204_09769/CriticalPoints.lean` | `criticalSet` (Definition 2.6), `levelSet`, `boundaryLocalMaxSet` and `boundaryLocalMinSet` (Definition 2.9), amended Lemma 2.7, and Lemma 2.8 |
| `Papers/arxiv_2204_09769/LevelSeparation.lean` | Constancy of continuous-on-closure functions along connected boundary extremum sets and topological separation of superlevel components at critical points |
| `Papers/arxiv_2204_09769/BoundaryExtrema.lean` | Amended Theorem 2.10 (`criticalSet_eq_empty_of_isConnected_boundaryLocalMaxOrMin`) |
| `Papers/arxiv_2204_09769/ConvexBijectivity.lean` | Directional extremal faces `dirMaxFace` / `dirMinFace` (Figure 4), strict interior confinement, Lemma 2.11, interior Jacobian positivity, and Theorem 2.2 |
| `Papers/arxiv_2204_09769/HopfUmlaufsatzC1.lean` | `IsC1OrientationPreservingBoundary` interface and first-principles proof of the `C¹` Hopf Umlaufsatz (`circleDegree_unitTangent_eq_one`) |
| `Papers/arxiv_2204_09769/AlessandriniNesi.lean` | Sufficiency and closure-diffeomorphism equivalence for Theorem 3.1 (Equation (7), Section 3, item 2; Alessandrini–Nesi 2008/2009) |
| `Papers/arxiv_2204_09769/PolygonsAndGBC.lean` | Planar polygon Jordan-domain/convexity bridges, inactive vertex insertion, Equation (1), existence & uniqueness of harmonic GBCs, `gbcMap` (Equation (3)), boundary orientation, and triangle injectivity |
| `Papers/arxiv_2204_09769/HoleGBC.lean` | Perforated-domain continuous Dirichlet solver via Perron's method, `IsGBCFamilyWithHole`, `IsHarmonicGBCFamilyWithHole`, existence & uniqueness of harmonic GBCs on polygonal domains with a hole (Section 3, item 4), and nested-triangle witness |
| `Papers/arxiv_2204_09769/PolygonBijectivity.lean` | Amended Theorem 2.14, Theorem 2.1, Section 3, item 2 smooth diffeomorphism, inactive vertex matching, and non-degenerate quadrilateral joint non-vacuity witness |
| `Papers/arxiv_2204_09769/ErrataCriticalExtremaWitnesses.lean` | Compiling counterexamples to literal Lemma 2.7 and literal Theorem 2.10 |
| `Papers/arxiv_2204_09769/ErrataCoveringPolygonWitnesses.lean` | Compiling counterexamples to literal Lemma 2.13, literal Theorem 2.14, and literal Theorem 3.1 |
