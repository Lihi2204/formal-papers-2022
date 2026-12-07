# Conway's Nightmare: Brahmagupta and Butterflies (`arXiv:2201.07743v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`namespace Papers.arxiv_2201_07743`) of Richard Evan Schwartz's
*Conway's Nightmare: Brahmagupta and Butterflies* (`arXiv:2201.07743v4`,
`brahma.tex`).

## Formalization Notes

Formal discrepancy notes for Richard Evan Schwartz, *Conway's Nightmare: Brahmagupta and
Butterflies* (`arXiv:2201.07743v4`, `brahma.tex`).

### 1. Perpendicular-Diagonal Quad Count in the Marked-Triangle Algorithm (`brahma.tex:343-344`, `arXiv:2201.07743v4`)

#### Compiled Claim

In the Discussion describing the second alternative approach (`brahma.tex`,
lines 338–344 of `arXiv:2201.07743v4`), the paper writes:

> Let $\phi=(d_1^2+d_2^2)/D^2$ where $d_1,d_2$ are the diagonal lengths and $D$ is the diameter of
> the circle containing the vertices. The algorithm produces a finite number of marked triangles,
> increasing $\phi$ by a factor of at least $3/2$ each step, until $\phi>1$. Then we get one or two
> quads with perpendicular diagonals, the last being a square.

#### Note

Once Phase 1 halts with $\phi > 1$, the resulting interior cyclic quadrilateral $q_1$ has
perpendicular diagonals ($a_0 + a_2 = a_1 + a_3 = \pi$), but need not yet satisfy either normal-form
symmetry $a_0 = a_1$ or $a_0 + a_1 = \pi$. One recut-and-angle-maximization step (`perpStep`) brings
any such $q_1$ into a normal-form perpendicular-diagonal quadrilateral $q_2$ (with $a_0 = a_1$ after
recutting along `0–2`, or $a_0 + a_1 = \pi$ after recutting along `1–3`), and a second `perpStep`
then averages its distinct arcs to reach a square $q_3 = (\pi/2, \pi/2, \pi/2, \pi/2)$. Consequently,
the algorithm can visit **three** distinct perpendicular-diagonal quadrilaterals $(q_1, q_2, q_3)$
rather than *"one or two"*.

#### Formal Counterexamples (Standard Lean Axioms)

Both counterexamples are formally proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `Papers/arxiv_2201_07743/MarkedTriangleAlgorithm.lean`:

1. `Papers.arxiv_2201_07743.equilateralMarkedTriangle_three_perpDiag_quads`:
   Starting from the equilateral marked triangle `equilateralMarkedTriangle = (0, 2π/3, 2π/3, 2π/3)`,
   Phase 1 stops at $n = 0$ on $q_1 = (\pi/6, \pi/2, 5\pi/6, \pi/2)$ with $\phi(q_1) = 3/2 > 1$ and
   perpendicular diagonals. Regardless of how diagonal ties are broken, **both** recuts
   `q₁.recut02` and `q₁.recut13` morph to non-square perpendicular-diagonal quads
   $q_{2a} = (\pi/3, \pi/3, 2\pi/3, 2\pi/3)$ and $q_{2b} = (\pi/3, 2\pi/3, 2\pi/3, \pi/3)$ before
   reaching `MarkedTriangle.square` on the third perpendicular-diagonal quad.
2. `Papers.arxiv_2201_07743.nearEquilateralQuad_three_perpDiag_quads`:
   Starting from the strictly interior generic cyclic quadrilateral
   `nearEquilateralQuad = (π/12, 7π/12, 2π/3, 2π/3)` (`CyclicQuadCoords`, realizing
   `IsConvexCyclicQuad nearEquilateralQuad.toPolygon` via
   `CyclicQuadCoords.isConvexCyclicQuad_toPolygon`),
   Phase 1 stops at $n = 0$ on $q_1 = (5\pi/24, 11\pi/24, 19\pi/24, 13\pi/24)$ ($\phi(q_1) > 1$),
   which has a strictly unique longest diagonal (`d₀₂ < d₁₃`), steps to
   $q_2 = (3\pi/8, 5\pi/8, 5\pi/8, 3\pi/8)$ (distinct from $q_1$ and `MarkedTriangle.square`) with a
   strictly unique longest diagonal (`d₁₃ < d₀₂`), and reaches `MarkedTriangle.square` on the third
   quad $q_3$.

#### Adjusted formulation

Replacing *"one or two"* by *"one, two, or three"* repairs the statement sharply:

- `Papers.arxiv_2201_07743.perpDiag_reaches_square_in_at_most_three` proves that from any interior
  perpendicular-diagonal quadrilateral $q$, iterating `perpStep` visits **1, 2, or 3**
  perpendicular-diagonal quadrilaterals before reaching `MarkedTriangle.square`.
- The algorithmic proof of Brahmagupta's formula,
  `Papers.arxiv_2201_07743.brahmaguptaRatio_eq_one_via_algorithm`, holds unconditionally under
  standard Lean axioms.

## Source & Attribution

- **Title**: *Conway's Nightmare: Brahmagupta and Butterflies*
- **Author(s)**: Richard Evan Schwartz
- **Copyright**: Copyright © 2022 Richard Evan Schwartz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.07743 (`arXiv:2201.07743v4`); arXiv math.HO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, constructions, lemmas, theorems, alternative approaches, and figures
(`pic1.eps`, `pic2.eps`, `pic3.eps`) of `brahma.tex` (up to the
first `\end{document}` at line 399) are formalized in `Papers/arxiv_2201_07743/` with zero `sorry`s
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Canonical polygon and planar inner-product infrastructure (`Polygon`, `Polygon.signedArea`,
`Polygon.edgeLength`, `Polygon.semiperimeter`, `Polygon.IsCospherical`,
`Polygon.IsStrictlyPosConvex`, `Polygon.unitSquarePolygon`, `stdPlaneOrientation`) is reused from
`PaperLib.Geometry.Polygon.*` and `TauCeti.Analysis.InnerProductSpace.TwoDim`. All proofs of
Brahmagupta's formula here proceed via Schwartz's own arguments (not by invoking upstream
Bretschneider/Brahmagupta/Heron theorems), and both alternative proofs in the Discussion —
Approach 1 (open-ball reachability + real-analytic continuation) and Approach 2 (marked-triangle
algorithm) — are proved independently of `Papers.arxiv_2201_07743.brahmaguptaRatio_eq_one`.

A minor statement discrepancy in the Discussion (`brahma.tex` lines 343–344) is logged in
`## Formalization Notes`: the paper writes that once $\phi > 1$ the marked-triangle algorithm
visits *"one or two quads with perpendicular diagonals, the last being a square"*, whereas in
general it visits **one, two, or three** such quads before reaching a square. This bound is refuted
by two standard-Lean-axioms counterexamples
(`Papers.arxiv_2201_07743.equilateralMarkedTriangle_three_perpDiag_quads` and
`Papers.arxiv_2201_07743.nearEquilateralQuad_three_perpDiag_quads`) and amended in
`Papers.arxiv_2201_07743.perpDiag_reaches_square_in_at_most_three`, leaving the algorithmic proof
of Brahmagupta's formula (`Papers.arxiv_2201_07743.brahmaguptaRatio_eq_one_via_algorithm`) intact.

## Module Map

- `Papers/arxiv_2201_07743.lean`: Root export module importing all 11 submodules.
- `Papers/arxiv_2201_07743/PythagoreanMorphing.lean`: *Setting the Stage* (`pic2.eps`) — planar
  right triangles (`IsRightTriangle`), geometric altitude subdivision (`altitudeFoot`), fixed-angle
  area scaling (`|area| = λ(T) c²`), Schwartz's morphing proof of the Pythagorean theorem
  (`pythagorean_via_morphing`), and signed distance along a unit vector.
- `Papers/arxiv_2201_07743/CyclicQuad.lean`: *Cyclic Quads & Ratio* (`pic3.eps`) —
  `IsConvexCyclicQuad`, opposite interior-angle characterization `α + γ = β + δ = π`,
  `brahmaguptaB2`, `brahmaguptaRatio`, and invariance under relabelling, isometries, and homotheties.
- `Papers/arxiv_2201_07743/LineArrangement.lean`: *4-Line Arrangements* (`pic1.eps` panels 3–4) —
  the family `L(ρ, σ) ≅ ℝ²`, universal cosphericality, linear signed side lengths, degree-2 signed
  area `A(x, y) ∝ xy`, butterfly degenerations (`xy = 0`), convex chamber geometry, and exact
  interior angles.
- `Papers/arxiv_2201_07743/ArrangementPolynomial.lean`: *Polynomial Root-Multiplicity Argument* —
  bivariate degree bounds (`deg A ≤ 2`, `deg B² ≤ 4`), butterfly divisibility by `X₀ X₁` and
  `(X₀ X₁)²`, polynomial proportionality, and constancy of `brahmaguptaRatio` on each convex
  chamber `L(ρ, σ)`.
- `Papers/arxiv_2201_07743/CircleCoordinates.lean`: *Circle-Arc Coordinates & Hopf Foliations* —
  `CyclicQuadCoords` `(a₀, a₁, a₂, a₃)`, exact similarity representation of any convex cyclic
  quadrilateral, the two codimension-1 Hopf foliations (`SameAlphaGammaLeaf`, `SameBetaDeltaLeaf`),
  7-step open-ball reachability (`coordsReachable_of_close`), global reachability (`coordsReachable_all`,
  `coordsReachable_square`), continuity, and density of generic quads.
- `Papers/arxiv_2201_07743/MorphingAndRecutting.lean`: *Morphing & Recutting Invariance* (`pic1.eps`
  panels 1–2) — geometric diagonal recuts `recutDiag02`/`recutDiag13`, morphing invariance via
  4-case dihedral normal form embedding into `L(ρ, σ)` and generic approximation
  (`brahmaguptaRatio_eq_of_areMorphs`).
- `Papers/arxiv_2201_07743/BrahmaguptaTheorem.lean`: *Main Theorem & Alternate Evaluations* — global
  morph/recut reachability to `Polygon.unitSquarePolygon` (`brahmaguptaRatio_eq_one`,
  `brahmagupta_formula`, `area_eq_sqrt_brahmaguptaB2`), degeneration to triangles and Heron's formula
  (`heron_of_degenerate_brahmagupta`), and Peter Doyle's perpendicular-diagonal identity
  (`doyle_perpDiag_brahmagupta`, `arrangementQuad_perpDiag_brahmagupta`).
- `Papers/arxiv_2201_07743/AnalyticApproach.lean`: *Discussion Approach 1* — open-ball reachability
  around the square extended globally across the connected convex 3-simplex `openArcSimplex` via
  real-analytic continuation (`brahmaguptaRatio_eq_one_via_analytic`).
- `Papers/arxiv_2201_07743/MarkedTriangle.lean`: *Marked Triangles* — degenerate cyclic quadrilaterals
  with at most one zero arc (`MarkedTriangle`), extension of morphing and diagonal recutting to
  the boundary, and preservation of `brahmaguptaRatio` via continuous interior perturbation.
- `Papers/arxiv_2201_07743/DiagonalRatioAlgorithm.lean`: *Diagonal Ratio Control* — normalized sum
  `φ = (d₁² + d₂²) / D²`, perpendicular-diagonal characterization (`HasPerpDiagonals`),
  angle-maximizing morph `morphMaxDiagAngle`, `1 < φ` iff interior (`one_lt_phi_iff_interior_after_morph`),
  and exact post-recut formulas.
- `Papers/arxiv_2201_07743/MarkedTriangleAlgorithm.lean`: *Discussion Approach 2 & Formalization note Repair* —
  longest-diagonal recut iteration multiplying `φ` by at least `3/2` on boundary steps
  (`three_halves_mul_phi_le_phi_recutLongestDiag_of_not_interior`), finite arrival at `φ > 1`
  (`exists_step_phi_gt_one`), sharp `≤ 3` perpendicular-diagonal step bound
  (`perpDiag_reaches_square_in_at_most_three`), independent algorithmic proof
  (`brahmaguptaRatio_eq_one_via_algorithm`), and both counterexamples refuting the `"one or two"`
  bound.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2201_07743'`
- `lake exe axioms --module 'Papers.arxiv_2201_07743'`
