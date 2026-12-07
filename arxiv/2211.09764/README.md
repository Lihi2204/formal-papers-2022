# Formalization of `arXiv:2211.09764v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Rauan Kaldybayev,
*A generalization of Newton's quadrilateral theorem and an elementary proof of Minthorn's
quadrilateral theorem* (`arXiv:2211.09764v1`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Overview & Scope

The paper establishes two main theorems on loci of centers of planar conics associated to a
quadrilateral $Q \subset \mathbb{R}^2$:

1. **Generalized Newton's quadrilateral theorem and converse** (Theorems 3.1, 3.2, and 4.3):
   For any non-parallelogram quadrilateral $Q$ with no three vertices collinear, the centers of
   all ellipses and hyperbolas tangent to the four extended sides of $Q$ form the Newton line
   of $Q$ punctured at the two diagonal midpoints (and, when $Q$ is not a trapezoid, also at the
   third diagonal midpoint).
2. **Minthorn's nine-point conic theorem** (Theorems 3.3 and 4.4, Corollary 4.5):
   For any non-trapezoid quadrilateral $Q$ with non-parallel diagonals and no three vertices
   collinear, the centers of all conics passing through the four vertices of $Q$ form an ellipse
   or hyperbola $H$ centered at the arithmetic mean of the four vertices and passing through the
   six vertex-pair midpoints and the three intersections of opposite vertex-pair lines.

All definitions, lemmas, corollaries, propositions, and theorems from
`main.tex` are formalized on canonical Mathlib, TauCeti, and
PaperLib carriers (`EuclideanSpace ℝ (Fin 2)`, `AffineEquiv`, `AffineSubspace`,
`Polygon (EuclideanSpace ℝ (Fin 2)) 4`, `Polygon.IsSimple`, `Polygon.IsStrictlyPosConvex`,
`gradient`, and `EuclideanGeometry.reflection`).

As documented in [Formalization Notes](#formalization-notes), Theorem 4.4 Part 5 (`main.tex:687-696`) omits the
simplicity hypothesis (`Q.IsSimple ℝ`) assumed in Theorem 3.3 (`main.tex:480`). We formalize a
counterexample on the bowtie quadrilateral (`theorem_2_part5_counterexample_without_isSimple`),
an unconditional version characterizing hyperbolicity by convex vertex position
(`theorem_2_of_convexPosition`), and the repaired Theorem 4.4 restoring `Q.IsSimple ℝ`
(`theorem_2`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2211_09764.lean` | Umbrella module re-exporting all submodules. |
| `Papers/arxiv_2211_09764/Defs.lean` | Core definitions: `quadEval`, `rot90`, `IsLine`, `AreParallelLines`, `AreMultiples`, `IsCenter`, `IsConic`, `IsEllipse`, `IsHyperbola`, `IsParabola`, `IsAsymptote`, `IsAxisOfSymmetry`, `IsDirectedAlong`, `IsTangent`, and quadrilateral predicates (`NoThreeCollinear`, `extSide`, `IsTrapezoid`, `IsParallelogram`, `HasParallelDiagonals`, `IsStrictlyConvexQuad`, `VerticesInConvexPosition`, `IsTangentToQuad`, `PassesThroughQuad`, `IsHiddenVertex02`, `IsHiddenVertex13`, `IsThirdDiagMidpoint`, `stdQuad`). |
| `Papers/arxiv_2211_09764/ConicCenters.lean` | Matrix-vector characterization of affine transformations (Definition 2.1), Lemma 2.3 (`matrix_eq_zero_of_three_vectors`), Lemma 2.4 (`isCenter_iff_gradient_eq_zero`), Corollary 2.5 (`existsUnique_isCenter_of_det_hessian_ne_zero`), and Corollary 2.6 (`exists_centered_form_of_isEllipse_or_isHyperbola`). |
| `Papers/arxiv_2211_09764/QuadGeometry.lean` | Lemma 4.1 (`exists_affineEquiv_stdQuad`), side equations, hidden vertices, strict convexity vs. convex vertex position, simplicity, bowtie/dart witnesses, and affine invariance of quadrilateral predicates. |
| `Papers/arxiv_2211_09764/Asymptotes.lean` | Hyperbola asymptotes, Lemma 2.9 (`isDirectedAlong_of_centered`), parabola axes of symmetry, and affine invariance of `IsDirectedAlong`. |
| `Papers/arxiv_2211_09764/TangencyAffine.lean` | Lemma 2.10 (`isTangent_centered_iff`), Corollary 2.11 (`isTangent_unitCircle_iff`), and Proposition 2.12 (`affineTrans_properties` and component lemmas). |
| `Papers/arxiv_2211_09764/NewtonNormalized.lean` | Theorem 3.1 (`theorem_1_square`) and Theorem 3.2 (`theorem_1_trapezoid_but_not_parallelogram`). |
| `Papers/arxiv_2211_09764/MinthornNormalized.lean` | Nine-point polynomial `ninePointPoly`, nine-point conic `ninePointConic`, and Theorem 3.3 (`theorem_2_square`, `theorem_2_square_of_convexPosition`). |
| `Papers/arxiv_2211_09764/NewtonGeneral.lean` | Uniqueness of hidden vertices and third diagonal midpoint, Theorem 4.3 (`theorem_1`), uniqueness of the Newton line (`theorem_1_unique_line`), and non-vacuity witnesses. |
| `Papers/arxiv_2211_09764/MinthornGeneral.lean` | Theorem 4.4 (`theorem_2`, `theorem_2_of_convexPosition`), locus uniqueness (`theorem_2_unique_locus`), Part 5 counterexample (`theorem_2_part5_counterexample_without_isSimple`), Corollary 4.5 (`corollary_4_5`), and non-vacuity witnesses. |

## Source Correspondence

All declarations live in `namespace Papers.arxiv_2211_09764`:

- **Definition 2.1** (`defn:affine trans`): `affineEquiv_eq_matrix_add`, `affineEquiv_of_matrix_add`, `exists_affineEquiv_iff_exists_matrix_add`
- **Definition 2.2** (`defn:center`): `IsCenter`
- **Lemma 2.3** (`lemma:matrix three vectors zero`): `matrix_eq_zero_of_three_vectors`
- **Lemma 2.4** (`lemma:conic center`): `isCenter_iff_gradient_eq_zero`
- **Corollary 2.5** (`corr:unique center`): `existsUnique_isCenter_of_det_hessian_ne_zero`
- **Corollary 2.6** (`corr:description of ellipses and hyperbolas`): `exists_centered_form_of_isEllipse_or_isHyperbola`
- **Definition 2.7** (`defn:directed along`): `IsDirectedAlong`
- **Definition 2.8** (`defn:tangency`): `IsTangent`
- **Lemma 2.9** (`lemma:hyperbola asymptotes`): `isDirectedAlong_of_centered`
- **Lemma 2.10** (`lemma:conic line tangency condition`): `isTangent_centered_iff`
- **Corollary 2.11** (`main.tex:294-296`): `isTangent_unitCircle_iff`
- **Proposition 2.12** (`prop:affine trans properties`): `affineTrans_properties`
- **Theorem 3.1** (`thm:theorem_1_square`): `theorem_1_square`
- **Theorem 3.2** (`thm:theorem_1_trapezoid_but_not_parallelogram`): `theorem_1_trapezoid_but_not_parallelogram`
- **Theorem 3.3** (`thm:theorem 2 square`): `theorem_2_square`, `theorem_2_square_of_convexPosition`
- **Lemma 4.1** (`lemma:affine reduction to angle quadrilateral`): `exists_affineEquiv_stdQuad`
- **Definition 4.2** (`defn:two hidden vertices, third diag midpoint`): `IsHiddenVertex02`, `IsHiddenVertex13`, `IsThirdDiagMidpoint`
- **Theorem 4.3** (`thm:theorem 1`): `theorem_1`, `theorem_1_unique_line`
- **Theorem 4.4** (`thm:theorem 2`): `theorem_2`, `theorem_2_of_convexPosition`, `theorem_2_part5_counterexample_without_isSimple`
- **Corollary 4.5** (`main.tex:702-704`): `corollary_4_5`

## Source & Attribution

- **Title**: *A generalization of Newton's quadrilateral theorem and an elementary proof of Minthorn's quadrilateral theorem*
- **Author(s)**: Rauan Kaldybayev
- **Copyright**: Copyright © 2022 Rauan Kaldybayev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.09764 (`arXiv:2211.09764v1`); arXiv math.AG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This note documents a minor omission discovered while formalizing Rauan Kaldybayev,
*A generalization of Newton's quadrilateral theorem and an elementary proof of Minthorn's
quadrilateral theorem* (`arXiv:2211.09764v1`, `main.tex`).

### 1. Missing simplicity hypothesis in Theorem 4.4, Part 5 (`thm:theorem 2`, `main.tex:687-696`)

### Compiled statement in `arXiv:2211.09764v1`

Theorem 4.4 (`\label{thm:theorem 2}`, `main.tex:687-696`) states:

> Let $Q$ be a quadrilateral such that $Q$ is not a trapezoid, the diagonals of $Q$ are not
> parallel, and no three vertices of $Q$ lie on a line. There exists a conic section $H$ that
> satisfies the following properties: ...
> 5. $H$ is a hyperbola if and only if $Q$ is strictly convex.

The proof (`main.tex:700`) reduces Theorem 4.4 by an invertible affine transformation to
Theorem 3.3 (`\label{thm:theorem 2 square}`, `main.tex:479-488`), which explicitly assumes that
$Q$ is a **simple** quadrilateral (`main.tex:480`). However, the hypothesis that $Q$ is simple
was inadvertently omitted from the statement of Theorem 4.4.

### Counterexample without simplicity

Consider the non-simple (self-intersecting bowtie) quadrilateral
$Q = ((0, 0), (1, 0), (\tfrac{1}{2}, -1), (0, 1))$
(`Papers.arxiv_2211_09764.bowtieCounterexampleQuad`). It satisfies all stated hypotheses of
Theorem 4.4 (not a trapezoid, non-parallel diagonals, no three vertices collinear). Its four
vertices are in convex position, so the nine-point conic $H$ has Hessian determinant
$-4 p_1 p_2 (p_1 + p_2 - 1) = -4(\tfrac{1}{2})(-1)(-\tfrac{3}{2}) = -3 < 0$ and is therefore a
**hyperbola**. Yet $Q$ is self-intersecting and hence not strictly convex.

This refutation of the literal Part 5 without simplicity is proved under standard Lean axioms in:
- `Papers.arxiv_2211_09764.theorem_2_part5_counterexample_without_isSimple`
  (`Papers/arxiv_2211_09764/MinthornGeneral.lean`).

### Sharp repairs

Parts 1–4 of Theorem 4.4 and Corollary 4.5 hold verbatim without simplicity. Part 5 admits two
sharp repairs, both proved in `Papers/arxiv_2211_09764/MinthornGeneral.lean`:

1. **Without simplicity** (`Papers.arxiv_2211_09764.theorem_2_of_convexPosition`): $H$ is a
   hyperbola if and only if the four vertices of $Q$ are in convex position (no vertex lies in
   the convex hull of the other three).
2. **Restoring simplicity** (`Papers.arxiv_2211_09764.theorem_2`): adding the hypothesis
   `Q.IsSimple ℝ` (matching Theorem 3.3) makes convex vertex position equivalent to strict
   convexity (`Papers.arxiv_2211_09764.isStrictlyConvexQuad_iff_verticesInConvexPosition_of_isSimple`),
   so Part 5 holds verbatim ($H$ is a hyperbola if and only if $Q$ is strictly convex).
