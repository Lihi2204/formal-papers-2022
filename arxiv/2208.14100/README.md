# Formalization of *On the boundedness of the type of an almost Gorenstein monomial curve in $\mathbb{A}^5$*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the boundedness of the type of an almost Gorenstein monomial curve in $\mathbb{A}^5$*
- **Author(s)**: Alessio Moscariello
- **Copyright**: Copyright © 2022 Alessio Moscariello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14100 (`arXiv:2208.14100v2`); DOI: https://doi.org/10.1080/00927872.2022.2131803; Communications in Algebra (Rank #239)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes Alessio Moscariello, *"On the boundedness of the type of an almost
Gorenstein monomial curve in $\mathbb{A}^5$"*, *Communications in Algebra*
(DOI `10.1080/00927872.2022.2131803`, `arXiv:2208.14100`) in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatized
results.

The main theorem establishes that over any field $k$, the Cohen–Macaulay type of the origin local
ring of any almost Gorenstein monomial curve $\mathcal{C} \subseteq \mathbb{A}^5$ is at most
`473` (both for the affine toric curve `Spec (.of (MvPolynomial (Fin 5) k ⧸ TauCeti.toricIdeal k g))`
at `AddSubmonoid.toricCurveOrigin k g` in `Papers.arxiv_2208_14100.thm_main` /
`thm_main_explicit_bound`, and for `AddSubmonoid.monomialCurveScheme k S` at
`AddSubmonoid.monomialCurveOrigin k S` with `S.embeddingDimension ≤ 5` in
`Papers.arxiv_2208_14100.thm_main_monomialCurve`).

## Module Map

- [`Papers/arxiv_2208_14100.lean`](Papers/arxiv_2208_14100/): top-level paper import module.
- [`Defs.lean`](Papers/arxiv_2208_14100/Defs.lean): RF-matrices (`IsRFMatrix`), extremal non-membership parameters
  (`lambdaVal`, `bigLambdaVal`, `lambdaMultiset`), good and bad pseudo-Frobenius numbers
  (`IsGoodPF`, `goodPF`, `badPF`), properties `(a)` and `(b)` (`HasPropA`,
  `HasTwoPosTwoZeroLines`, `HasPropB`), and $0$-configurations (`HasSameZeroConfig`,
  `zeroConfig`, `IsValidZeroConfig5`).
- [`RFMatrix.lean`](Papers/arxiv_2208_14100/RFMatrix.lean): diagonal characterizations of semigroup membership and
  pseudo-Frobenius elements (`mem_iff_exists_rfMatrix_nonneg_diag`,
  `mem_pseudoFrobeniusSet_iff_exists_rfMatrix`), complementary zero entries (`prop1_mul_eq_zero`,
  `prop1_zero_card_ge`), disproof and sharp repair of $\lambda_{ij} \ge 2$ (`not_two_le_lambdaVal`,
  `one_le_lambdaVal`), uniqueness of realizations in $\Lambda$ (`remark_lambda`), and boundedness
  for embedding dimension `4` (`remark_e4_type_bounded`, `t ≤ 25`).
- [`AlmostSymmetricType.lean`](Papers/arxiv_2208_14100/AlmostSymmetricType.lean): good/bad partition identity
  (`numericalType_eq_ncard_goodPF_add_badPF`), bound `|PF_g(S)| ≤ 40` (`prop_good`), properties
  `(a)` and `(b)` and uniqueness of $0$-configurations for bad pseudo-Frobenius numbers
  (`hasPropA_and_hasPropB_of_badPF`, `hasSameZeroConfig_of_badPF`), structural row and key lemmas
  (`lemma_rows`, `lemma_key`), bound `|PF_b(S)| ≤ 2 N` (`prop_bad`), exact enumeration `N = 216`
  (`card_isValidZeroConfig5_eq`), and `S.numericalType ≤ 473` for `e(S) = 5` (`thm_type`,
  `remark_bound`).
- [`Examples.lean`](Papers/arxiv_2208_14100/Examples.lean): formalizations of all three numerical examples
  (`⟨5, 12, 13⟩`, `⟨64, 67, 91, 138, 150⟩`, and `⟨455, 497, 574, 589, 631, 708⟩`) together with
  disproofs and sharp repairs of the two printed matrix / $0$-configuration discrepancies
  (`not_isRFMatrix_ex2MatrixLiteral`, `not_hasSameZeroConfig_ex3Matrix_zero_one`,
  `no_rfMatrix_3521_sameZeroConfig_one`).
- [`LargeTypeFamilyDefs.lean`](Papers/arxiv_2208_14100/LargeTypeFamilyDefs.lean): Fröberg–Gottlieb–Häggkvist `e = 4`
  family generators, embedding dimension `4`, and candidate pseudo-Frobenius set `fghPFSet`.
- [`LargeTypeFamilyPF.lean`](Papers/arxiv_2208_14100/LargeTypeFamilyPF.lean): forward inclusion `fghPFSet ⊆ PF(S)` and
  `b = 0` classification for the Fröberg–Gottlieb–Häggkvist family.
- [`LargeTypeFamily.lean`](Papers/arxiv_2208_14100/LargeTypeFamily.lean): full proof of the Fröberg–Gottlieb–Häggkvist
  `e = 4` family `fghSemigroup n r` having type `3 * n + 2` (`remark_largetype_fgh_family`).
- [`MonomialCurve.lean`](Papers/arxiv_2208_14100/MonomialCurve.lean): scheme-level main theorem (`thm_main`,
  `thm_main_explicit_bound`, `thm_main_monomialCurve`, `thm_main_semigroup`), `e ≤ 3` bounds
  (`remark_largetype_e3`, `monomialCurve_e3_type_bounds`, `toricCurve_e3_type_bounds`), `e = 4`
  unboundedness (`exists_monomialCurve_embeddingDimension_four_large_type`), affine curve
  realizations of Examples 2 and 3 (`ex2_toricCurve_almostGorenstein_type`,
  `ex3_toricCurve_almostGorenstein_type`), and non-vacuity witness (`nonVacuity_thm_main`).

## Reusable Algebraic Geometry & Semigroup Foundations

- `PaperLib.RingTheory.Gorenstein.LocalTypeLength`: finite residue-surjective length
  identities and ring-isomorphism invariance of Cohen–Macaulay type in Krull dimension `1`.
- `PaperLib.RingTheory.Gorenstein.AlmostGorenstein`: `IsLocalRing.IsAlmostGorenstein` for
  1-dimensional analytically reduced Noetherian Cohen–Macaulay local rings via normalized
  canonical ideals and `ℓ(R / 𝔠) + t(R) = c(R) + 1`.
- `PaperLib.AlgebraicGeometry.Singularity.MonomialCurveNormalization`: normalization
  `R = k[S]_o ↪ V = k[X]_{(X)}`, integrality, 1-dimensionality, Noetherianness, and analytic
  reducedness at the monomial-curve origin.
- `PaperLib.AlgebraicGeometry.Singularity.MonomialCurveConductor`: truncation modulo `X^c`,
  conductor characterization `𝔠 = X^c V ∩ R`, `ℓ(R / 𝔠) = n(S)`, and `ℓ(Rbar / R) = g(S)`.
- `PaperLib.AlgebraicGeometry.Singularity.MonomialCurveType`: identification of toric quotient
  rings `k[X₁, …, X_e] ⧸ I_g` with `semigroupSubalgebra k S` and proof that
  `t(𝒪_{C_S, o}) = t(S)`.
- `PaperLib.AlgebraicGeometry.Singularity.AlmostGorensteinCurve`: Barucci–Fröberg
  equivalence showing that a monomial or affine toric curve is almost Gorenstein at its origin if
  and only if its value semigroup is almost symmetric.

## Scope and Notes

- **Unproved open question and computational heuristic**: `Question `
  (`main.tex:83–86`, asking whether $t(\mathcal{C})$ is bounded by a function of the embedding
  dimension $e$ in general) is an open research problem and is not asserted or axiomatized.
  `Remark ` (`main.tex:252–254`, summarizing a GAP/`NumericalSgps` search by
  P. A. García-Sánchez over more than $7 \cdot 10^6$ almost symmetric semigroups with
  $g_1 < \dots < g_5 \le 200$) reports external computational evidence rather than a proved theorem;
  the formalization proves the unconditional theorem `t ≤ 473`.
- **Source discrepancies**: Three statement discrepancies on `main.tex:139`, `main.tex:176`, and
  `main.tex:280` are formalized with disproofs under standard Lean axioms and sharp repairs; see
  [Formalization Notes](#formalization-notes).

## Formalization Notes

This document records source discrepancies encountered while formalizing Alessio Moscariello,
*"On the boundedness of the type of an almost Gorenstein monomial curve in $\mathbb{A}^5$"*,
*Communications in Algebra* (`arXiv:2208.14100`, DOI `10.1080/00927872.2022.2131803`). All
disproofs and repaired theorems below are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2208_14100`.

1. **Lower bound $\lambda_{ij} \ge 2$ (`main.tex:139`, `arXiv:2208.14100`)**:
   - *Source claim*: For every numerical semigroup $S = \langle g_1, \dots, g_e \rangle$ and
     distinct indices $i \ne j$, the text defines
     $\lambda_{ij} = \max\{k \in \mathbb{N} \mid k g_j - g_i \notin S\} \ge 2$.
   - *Discrepancy*: $\lambda_{ij}$ can equal $1$, even when $S$ is an almost symmetric numerical
     semigroup of embedding dimension $5$ generated minimally by $g_1, \dots, g_5$. For instance,
     in $S = \langle 5, 6, 7, 8, 9 \rangle$ with $g = (5, 6, 7, 8, 9)$, taking $i = 0$ ($g_0 = 5$)
     and $j = 3$ ($g_3 = 8$) yields $1 \cdot 8 - 5 = 3 \notin S$ and $2 \cdot 8 - 5 = 11 = 5 + 6 \in S$,
     so $\lambda_{0,3} = 1 < 2$.
   - *Formal disproof and repair*: Disproved by `Papers.arxiv_2208_14100.not_two_le_lambdaVal` in
     [`RFMatrix.lean`](Papers/arxiv_2208_14100/RFMatrix.lean) (verifying all standing hypotheses including almost symmetry
     and `embeddingDimension = 5`). The sharp general lower bound is $\lambda_{ij} \ge 1$ whenever
     $g$ injects into the minimal generators of $S$, proved in `Papers.arxiv_2208_14100.one_le_lambdaVal`,
     which suffices everywhere $\lambda_{ij}$ is used (`Remark `, `Proposition `).

2. **Example 2 third-row entry (`main.tex:176`, `arXiv:2208.14100`)**:
   - *Source claim*: For $S = \langle 64, 67, 91, 138, 150 \rangle$ and $f = 327$, the third row
     of the printed $5 \times 5$ RF-matrix $A$ is $(0, 4, -1, 0, 2)$.
   - *Discrepancy*: The dot product of the printed third row with the generator tuple is
     $0 \cdot 64 + 4 \cdot 67 - 1 \cdot 91 + 0 \cdot 138 + 2 \cdot 150 = 477 \ne 327$, so the
     literal matrix is not an RF-matrix for $327$.
   - *Formal disproof and repair*: Disproved by
     `Papers.arxiv_2208_14100.not_isRFMatrix_ex2MatrixLiteral` in
     [`Examples.lean`](Papers/arxiv_2208_14100/Examples.lean). Replacing entry $(2, 4)$ (`2`) with `1` gives
     $4 \cdot 67 - 91 + 150 = 327$, yielding a valid RF-matrix `Papers.arxiv_2208_14100.ex2Matrix`
     for $327$ that satisfies properties `(a)` and `(b)` (`Papers.arxiv_2208_14100.rfMatrix_propAB_ex2`).

3. **Example 3 $0$-configuration count and $\lambda = 0$ entry (`main.tex:280`, `arXiv:2208.14100`)**:
   - *Source claim*: After defining $A_{3521}$ and the family $A_{3521 + d\lambda}$ ($d = 134$,
     $\lambda = 0, 1, \dots, 6$) for $S = \langle 455, 497, 574, 589, 631, 708 \rangle$, the text
     states: *"The $5$ pseudo-Frobenius numbers $\{3521, 3655, 3789, 3923, 4057, 4191\}$ (obtained
     for $\lambda = 1, \dots, 5$) all have RF-matrices sharing the same $0$-configuration."*
   - *Discrepancy*: The displayed set lists $6$ elements and includes $3521$ ($\lambda = 0$). In
     $A_{3521}$ entry $(0, 4)$ is $0$, whereas in $A_{3521 + 134\lambda}$ for $\lambda = 1, \dots, 5$
     entry $(0, 4)$ is $\lambda > 0$. Moreover, *no* RF-matrix for $3521$ with respect to
     $\langle 455, 497, 574, 589, 631, 708 \rangle$ can share the $0$-configuration of $A_{3655}$
     (any such matrix would force $a_{00} = -1$ and $a_{01}, a_{04} \ge 1$, making the row sum
     $-455 + 497 a_{01} + 631 a_{04} \ne 3521$).
   - *Formal disproof and repair*: Disproved by
     `Papers.arxiv_2208_14100.not_hasSameZeroConfig_ex3Matrix_zero_one` and
     `Papers.arxiv_2208_14100.no_rfMatrix_3521_sameZeroConfig_one` in
     [`Examples.lean`](Papers/arxiv_2208_14100/Examples.lean). For the $5$ pseudo-Frobenius numbers
     $\{3655, 3789, 3923, 4057, 4191\}$ ($\lambda \in \{1, 2, 3, 4, 5\}$), the matrices
     `ex3Matrix lam` are valid RF-matrices sharing the same $0$-configuration
     (`Papers.arxiv_2208_14100.isRFMatrix_ex3Matrix` and
     `Papers.arxiv_2208_14100.hasSameZeroConfig_ex3Matrix`).
