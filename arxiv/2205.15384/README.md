# Proper Symmetries of 3-Dimensional Continued Fractions (`arXiv:2205.15384v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **I. A. Tlyustangelov**, *Proper symmetries of 3-dimensional continued
fractions* (*Собственные симметрии трехмерных цепных дробей.*), `arXiv:2205.15384v1` (submitted
2022-05-30; sole arXiv version).

## Source & Attribution

- **Title**: *Proper symmetries of 3-dimensional continued fractions* (*Собственные симметрии трехмерных цепных дробей.*)
- **Author(s)**: I. A. Tlyustangelov (И. А. Тлюстангелов)
- **Copyright**: Copyright © 2022 I. A. Tlyustangelov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.15384 (`arXiv:2205.15384v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, corollaries, and the main theorem of
`arXiv:2205.15384v1` (Sections 1–7) are formalized inside `namespace Papers.arxiv_2205_15384` and
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems or open-conjecture hypotheses.

## Mathematical Summary & Section Mapping

The paper studies Klein polyhedra and sails as multidimensional continued fractions associated with
hyperbolic operators in $\mathrm{GL}_n(\mathbb{Z})$, focusing on when an algebraic
$(n-1)$-dimensional continued fraction $\mathrm{CF}(l_1, \dots, l_n) \in \mathfrak{A}_{n-1}$ admits
a **proper palindromic symmetry** (an integer symmetry permuting the generating lines
$l_1, \dots, l_n$ nontrivially and fixing at least one point on some sail). After recalling the criteria in ambient dimensions $n = 2$
(Proposition 2) and $n = 3$ (Proposition 3), Tlyustangelov establishes a ten-family algebraic
criterion in ambient dimension $n = 4$ (3-dimensional continued fractions, Theorem 1) in terms of
real embeddings of the totally real quartic field $K = \mathbb{Q}(\alpha, \beta, \gamma)$ and shows
that, unlike dimensions $2$ and $3$, a palindromic 3-dimensional continued fraction can fail to
admit any proper cyclic symmetry because $K / \mathbb{Q}$ need not be Galois (Proposition 4).

| Paper Section | Source Items & Labels | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |:--- |
| §1 | Simplicial cones, irrational cones, Definition 1 | `KleinPolyhedron.lean` | `IsSpanningLineFamily`, `simplicialCones`, `ncard_simplicialCones`, `IsIrrationalSimplicialCone`, `kleinPolyhedron`, `kleinSail`, `continuedFraction` |
| §1 | Hyperbolic operators, Proposition 1 | `HyperbolicOperators.lean`, `Symmetries.lean` | `IsHyperbolicGL`, `IsHyperbolicSL`, `IsEigenspaceFamily`, `exists_totallyReal_basis_iff_exists_isHyperbolicSL`, `exists_eigenbasis_of_isHyperbolicGL` |
| §1 | Definition 2 (`\mathfrak{A}_{n-1}`), Eq. (1) | `LowDimensions.lean` | `IsAlgebraicCF`, `symGroup`, `existsUnique_perm_of_mem_symGroup`, `permOfSym`, `permOfSymHom` |
| §1–§2 | Definitions 3–5, cyclic symmetries, projective `GL_n(\mathbb{Z})` equivalence `~` | `Symmetries.lean` | `IsDirichletSymmetry`, `IsPalindromicSymmetry`, `IsPalindromicCF`, `IsProperSymmetry`, `IsImproperSymmetry`, `IsCyclicSymmetry`, `IsProperCyclicSymmetry`, `VecEquiv`, `IsZLatticeBasis` |
| §1 | Proposition 2 | `LowDimensionsCriteria.lean` | `hasProperPalindromicSymmetry_two_dim_iff` |
| §1 | Proposition 3 | `ThreeDimNormalForm.lean`, `ThreeDimCriterion.lean` | `hasProperPalindromicSymmetry_three_dim_iff` |
| §3 | Lemmas 1–4, Corollaries 1–2 | `ProperSymmetryEigenspaces.lean` | `not_mem_rat_of_eigenvalue_symGroup`, `orderOf_permOfSym_eq_two_or_four`, `reducedPalindromicSym`, `isProperSymmetry_iff_mul_eq_one_of_swap_matrix`, `isProperSymmetry_iff_reducedPalindromicSym`, `exists_rational_eigenlines_of_isProperSymmetry_order_two` |
| §4 | Lemma 5 & Figure 1 | `ProperSymmetryGeometry.lean` | `MainLem2BasisCase`, `exists_int_quadruple_of_isProperSymmetry` |
| §5–§6 | Classes `\widetilde{\mathfrak{A}_3}`, `\mathbf{CF}_1..\mathbf{CF}_{10}`, matrices `G_1..G_{10}`, orbit classes `\overline{\mathbf{CF}}_1..\overline{\mathbf{CF}}_{10}`, Lemma 6, Lemma 7 | `SymmetryMatrices.lean` | `HasQuarticSymmetryEmbeddings`, `IsTildeAlgebraicCF3`, `InCFClass`, `properSymMatrix`, `InCFOrbitClass`, `SatisfiesTheoremProperCond`, `inCFClass_iff_isProperSymmetry_properSymMatrix`, `satisfiesTheoremProperCond_iff_inCFOrbitClass` |
| §2 & §6 | Theorem 1 | `MainTheorem.lean` | `exists_isProperSymmetry_iff_exists_inCFOrbitClass`, `hasProperPalindromicSymmetry_four_dim_iff`, `hasProperPalindromicSymmetry_four_dim_explicit_iff` |
| §2 & §7 | Proposition 4 | `NonCyclicExample.lean` | `normal_of_exists_isCyclicSymmetry`, `exists_palindromic_not_normal_no_proper_cyclic` |
| Umbrella | Re-export of all modules | `Papers/arxiv_2205_15384.lean` | `Papers.arxiv_2205_15384` |
