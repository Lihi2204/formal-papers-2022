# Computing the lines of a smooth cubic surface (`arXiv:2210.13947`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Hossein Movasati's paper *"Computing the lines of a smooth cubic surface"* (`arXiv:2210.13947`,
DOI `10.4310/arkiv.2025.v63.n2.a7`).

## Formalization Notes

Compiled source checked: `main.tex` (`arXiv:2210.13947`, DOI
`10.4310/arkiv.2025.v63.n2.a7`).

### 1. Fixed coordinate indices in equation (2) for $(\mathbf{m}, \mathbf{n}, \mathbf{l}) = (2, 1, 3)$

- **Source location**: Theorem 1, equations (2) (`main.tex`, lines 352–363), and the proof in
  Section 2 (lines 449–459).
- **Note**: Equation (2) states the two linear equations of $\mathbb{P}^1_{k, t}$ using fixed
  row/column indices `(0, 1, 2, 3)`:
  $$c_{0212} x_0 - c_{0202} x_1 + c_{0201} x_2 = 0, \qquad c_{0223} x_0 - c_{0203} x_2 + c_{0202} x_3 = 0,$$
  for all 27 choices of $k = (\mathbf{m}, \mathbf{n}, \mathbf{l}, \zeta_1, \zeta_2)$. This matches the
  block structure of $A(0)$ on lines 450–457 only when $(\mathbf{m}, \mathbf{n}, \mathbf{l}) = (1, 2, 3)$
  (and similarly fails to match the block pivot when $(\mathbf{m}, \mathbf{n}, \mathbf{l}) = (2, 1, 3)$).
  Specifically, for $(\mathbf{m}, \mathbf{n}, \mathbf{l}) = (2, 1, 3)$, the Fermat line is
  $\{x_0 - \zeta_1 x_2 = 0,\; x_1 - \zeta_2 x_3 = 0\}$, so rows $0$ and $2$ of $A(0)$ both lie in
  the $\{0, 2\}$ block and $p_{00}(0) = p_{02}(0) = p_{20}(0) = p_{22}(0) = 0$. Consequently, all
  five coefficients $c_{0212}, c_{0202}, c_{0201}, c_{0223}, c_{0203}$ vanish at $t = 0$, making
  the zero locus of equation (2) all of $\mathbb{P}^3$ rather than a line in $X_0$.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2210_13947.erratum_carolinePilar_literal_zero_at_fermat` in
  `Papers/arxiv-2210.13947/FermatSeries.lean` proves that for every $k$ with
  $k.\mathrm{partition} = \mathrm{twoOneThree}$, all five coefficients vanish at $t = 0$, so
  $[1 : 0 : 0 : 0]$ belongs to `carolinePilarLiteralLocus k 0` while
  $[1 : 0 : 0 : 0] \notin \mathrm{cubicSurface}\;0$.
- **Formalization**: Permuting $(0, 1, 2, 3) \mapsto (0, \mathbf{m}, \mathbf{n}, \mathbf{l})$ in
  equation (2) yields the two equations `permutedCarolinePilarEq₁ k t` and
  `permutedCarolinePilarEq₂ k t`:
  $$c_{0\mathbf{n}\mathbf{m}\mathbf{n}} x_0 - c_{0\mathbf{n}0\mathbf{n}} x_{\mathbf{m}} + c_{0\mathbf{n}0\mathbf{m}} x_{\mathbf{n}} = 0, \qquad c_{0\mathbf{n}\mathbf{n}\mathbf{l}} x_0 - c_{0\mathbf{n}0\mathbf{l}} x_{\mathbf{n}} + c_{0\mathbf{n}0\mathbf{n}} x_{\mathbf{l}} = 0,$$
  which agree verbatim with equation (2) for $(\mathbf{m}, \mathbf{n}, \mathbf{l}) = (1, 2, 3)$,
  specialize to all 27 Fermat lines at $t = 0$ (`permutedCarolinePilarLocus_zero_eq_fermatLine`),
  and cut out 27 pairwise distinct lines inside $X_t$ on an open neighborhood of $t = 0$
  (`exists_open_nhd_main`, `theorem_main_analytic`).

### 2. Convergence domain of the Taylor series $p_{ij}(k, t)$ in equation (3)

- **Source location**: Theorem 1, equations (1) and (3) (`main.tex`, lines 337, 350–396).
- **Note**: In the introduction, the parameter $t$ is introduced in the full smooth locus
  $\mathsf{T} := \mathbb{C}^{20} \setminus \{\Delta = 0\}$, while the paragraph following
  Theorem 1 notes that the power series $p_{ij}$ converge near $0$. As stated in Theorem 1 without
  an explicit smallness condition on $t$, the series (3) does not converge at
  every smooth parameter $t \in \mathsf{T}$. For $\alpha_0 = (0, 0, 0, 3)$ and
  $t_0 = 2 e_{\alpha_0}$ (giving $F_{t_0} = x_0^3 + x_1^3 + x_2^3 - x_3^3$), $X_{t_0}$ is smooth,
  yet the diagonal terms $a = m e_{\alpha_0}$ ($m \ge 1$) of $p_{02}(k, t_0)$ for
  $k = ((1, 2, 3), \zeta_6, \zeta_6)$ satisfy $\|p\mathrm{Term}(k, 0, 2, t_0, m e_{\alpha_0})\| \ge 2/3$,
  so the series diverges.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2210_13947.erratum_pSeries_diverges_on_smoothLocus` in
  `Papers/arxiv-2210.13947/FermatSeries.lean` proves that $t_0 \in \mathrm{cubicSmoothLocus}$,
  each term at $m e_{\alpha_0}$ ($m \ge 1$) has norm $\ge 2/3$, and `¬ Summable (pTerm k 0 2 t₀)`.
- **Formalization**: Restricting to a small polydisc around $t = 0$—specifically `Metric.ball 0 (1 / 20)`
  in `summable_norm_pEval`, `analyticOnNhd_pEval`, `analyticOnNhd_cEval`, and the open
  neighborhood `U ⊆ Metric.ball 0 (1 / 20) ∩ cubicSmoothLocus` in `exists_open_nhd_main` and
  `theorem_main_analytic`—yields absolute convergence, complex analyticity, and unconditional
  containment of all 27 lines.

### 3. Scalar prefactor mismatch between $A(0)$ (line 450) and equation (8) (line 476)

- **Source location**: Section 2, proof of Theorem 1 (`main.tex`,
  displayed matrix $A(0)$ on lines 450–457 versus normalization (8) on lines
  473–484).
- **Note**: For $(\mathbf{m}, \mathbf{n}, \mathbf{l}) = (1, 2, 3)$, evaluating equation (3)
  at $t = 0$ gives $p_{13}(0) = \zeta_1 \zeta_2$, so equation (8),
  $-\frac{6}{2\pi i} \int_{\delta_t} \omega_{x_i x_j} = p_{ij}$, yields
  $A(0)_{13} = -\frac{2\pi i}{6} \zeta_1 \zeta_2$. By contrast, line 450 displays
  $A(0)_{13} = \frac{2\pi i}{9} \zeta_1 \zeta_2$. The two nonzero scalar factors $-\frac{2\pi i}{6}$
  and $\frac{2\pi i}{9}$ differ (their ratio is $-3/2$), although this does not affect the rank,
  kernel, or homogeneous line equations (2).
- **Compiling Lean counterexample**:
  `Papers.arxiv_2210_13947.erratum_periodMatrix_scalar_discrepancy` in
  `Papers/arxiv-2210.13947/MainTheorem.lean` proves that for every $k$ with
  $k.\mathrm{partition} = \mathrm{oneTwoThree}$,
  `fermatLinePeriodMatrixLit k ≠ griffithsPeriodMatrix k 0` while both matrices have the exact
  same kernel `LinearMap.ker (·.mulVecLin)`.
- **Formalization**: Both normalizations yield the identical projective line equations because the
  Cramer $2 \times 2$ minors scale homogeneously by the square of the nonzero scalar prefactor;
  `theorem_main_analytic` and `socle_reconstruction_of_periodEvalMatrix` work with the consistent
  normalization `griffithsPeriodMatrix k t = (-(2 * Real.pi * Complex.I / 6)) • periodEvalMatrix k t`
  from equation (8).

## Source & Attribution

- **Title**: *Computing the lines of a smooth cubic surface*
- **Author(s)**: Hossein Movasati
- **Copyright**: Copyright © 2022 Hossein Movasati (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.13947 (`arXiv:2210.13947v1`); DOI: https://doi.org/10.4310/arkiv.2025.v63.n2.a7; Arkiv för Matematik
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Every theorem in `Papers/arxiv-2210.13947/` and its supporting `PaperLib` modules is proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external
`megatheorem` axioms:

- **Section 1 & Theorem 1 (equations (1)–(4))**:
  universal 20-parameter cubic family $F_t$, smoothness locus `cubicSmoothLocus`, the 27 Fermat
  lines $\mathbb{P}^1_{k, 0}$, formal power series $p_{ij}(k, t)$ and $2 \times 2$ minors $c_{i_1 i_2 j_1 j_2}(k, t)$
  over `CyclotomicField 6 ℚ`, absolute convergence and complex analyticity on
  `Metric.ball 0 (1 / 20)`, formal Hensel deformation of each Fermat line, formal period
  functional satisfying the Griffiths–Dwork Jacobian integration-by-parts and parameter
  differentiation laws, formal rank-2 and formal line containment (`theorem_main_formal`), open
  neighborhood `U ⊆ Metric.ball 0 (1 / 20) ∩ cubicSmoothLocus` around $t = 0$ on which all 27
  key minors are nonvanishing and all 27 lines are pairwise distinct (`exists_open_nhd_main`),
  and complex-analytic containment and rank-2 reconstruction (`theorem_main_analytic`,
  `socle_reconstruction_of_periodEvalMatrix`).
- **Section 2 & Proposition 1 (with period matrix equation (6))**:
  Artinian Gorenstein socle-2 ideal `periodSocleIdeal Λ` and quotient algebra, Griffiths–Jacobian
  line-period kernel `linePeriodKernel F hF L = jacobianPieceTwo F hF ⊔ lineVanishingPieceTwo L`,
  quadric splitting $F = f_1 g_1 + f_2 g_2$ for any line on a smooth cubic surface, existence and
  uniqueness up to nonzero scalar of the canonical line-period functional
  `canonicalLinePeriodFunctional` and period matrix `canonicalLinePeriodMatrix`, complete-intersection
  ideal equality `⟨f₁, f₂, g₁, g₂⟩ = periodSocleIdeal Λ`, rank-2 quadratic Gram matrix, and
  recovery of the line equations from $\ker A$ (`proposition_18102022`).
- **Remark 1 (and affine chart family (9))**:
  degree-27 characteristic polynomial of line periods, Galois $\mathbb{Q}[[t]]$-rationality
  (`exists_rational_formalPeriodCharPoly`) and $\mathbb{R}[X]$-descent on real points of
  `Metric.ball 0 (1 / 20)` (`exists_real_periodCharPoly_on_ball`), the 10-parameter affine chart
  family, $\mathbb{C}^\times$-weighted coordinate/parameter action and surface isomorphism `affineCubicEquiv`,
  discriminant degree 24, and numerator degree $(45 + \deg(x^\beta)) i$ under the pole-order relation
  $\tilde p_i = p_i / \Delta^{2i}$.
- **Statement Discrepancies (`## Formalization Notes`)**:
  Three statement discrepancies in `main.tex` (coordinate index
  permutation in equation (2) for $(\mathbf{m}, \mathbf{n}, \mathbf{l}) = (2, 1, 3)$,
  polydisc convergence domain of $p_{ij}(k, t)$, and scalar prefactor normalization between
  line 450 and equation (8)) are documented with compiling Lean counterexamples and repairs
  in `## Formalization Notes`.

## Module Map

| Source section / item | Lean module | Key declarations |
|:--- |:--- |:--- |
| §1 equations (1), (7) | `Papers/arxiv-2210.13947/FermatLines.lean` | `CubicExponent`, `cubicFamilyPoly`, `cubicSurface`, `cubicSmoothLocus`, `FermatLineIndex`, `fermatLine`, `fermatLine_subset_fermatSurface`, `injective_fermatLine` |
| §1 equations (3), (4), Formalization notes 1 & 2 | `Papers/arxiv-2210.13947/FermatSeries.lean` | `pSeries`, `cSeries`, `pEval`, `cEval`, `analyticOnNhd_pEval`, `analyticOnNhd_cEval`, `isUnit_cSeries_key`, `permutedCarolinePilarLocus_zero_eq_fermatLine`, `erratum_carolinePilar_literal_zero_at_fermat`, `erratum_pSeries_diverges_on_smoothLocus` |
| §2 Formal period functional & derivative identities | `Papers/arxiv-2210.13947/PeriodFunctional.lean` | `SeriesRing`, `periodFunctional`, `periodFunctional_X_mul_X`, `periodFunctional_pderiv_cubicSeries_mul`, `pderiv_periodFunctional` |
| §2 Formal Hensel deformation of Fermat lines | `Papers/arxiv-2210.13947/HenselApprox.lean`, `Papers/arxiv-2210.13947/HenselLineSplit.lean` | `henselParam`, `henselResidual_henselParam`, `f₁Series`, `f₂Series`, `g₁Series`, `g₂Series`, `cubicSeriesPoly_eq_line_split` |
| §2 Formal period vanishing & Cramer containment | `Papers/arxiv-2210.13947/LineDeformation.lean` | `periodSeriesMatrix`, `periodFunctional_f₁Series_mul_X`, `periodFunctional_f₂Series_mul_X`, `periodFunctional_g₁Series`, `periodFunctional_g₂Series`, `cramerVec₁`, `cramerVec₂`, `periodSeriesMatrix_mulVec_cramerVec₁`, `periodSeriesMatrix_mulVec_cramerVec₂`, `aeval_cramerLineParam_cubicSeriesPoly` |
| §2 Convergent power-series evaluation homomorphism | `Papers/arxiv-2210.13947/SeriesEval.lean` | `IsAbsSummableAt`, `seriesEval`, `seriesEval_mul`, `PolyAbsSummableAt`, `polySeriesEval`, `polySeriesEval_cubicSeriesPoly`, `polySeriesEval_aeval`, `seriesEval_periodFunctional_of_isHomogeneous_two` |
| §2 Proposition 1 (eq. (6)) | `Papers/arxiv-2210.13947/SocleReconstruction.lean` | `periodSoclePiece`, `periodSocleIdeal`, `periodGramMatrix`, `jacobianPieceTwo`, `lineVanishingPieceTwo`, `linePeriodKernel`, `periodSocleAlgebra_isGorenstein`, `exists_quadric_split_of_line_subset_cubic`, `lineIdeal_eq_periodSocleIdeal`, `exists_unique_linePeriodFunctional`, `canonicalLinePeriodFunctional`, `canonicalLinePeriodMatrix`, `proposition_18102022` |
| §1–2 Theorem 1, Note 3 | `Papers/arxiv-2210.13947/MainTheorem.lean` | `periodEvalMatrix`, `griffithsPeriodMatrix`, `periodEvalFunctional`, `rank_mapMatrix_periodSeriesMatrix`, `theorem_main_formal`, `rank_periodEvalMatrix_of_mem_ball`, `permutedCarolinePilarLocus_subset_cubicSurface`, `exists_open_nhd_main`, `theorem_main_analytic`, `socle_reconstruction_of_periodEvalMatrix`, `erratum_periodMatrix_scalar_discrepancy` |
| §2 Remark 1 (eq. (9)) | `Papers/arxiv-2210.13947/AffineMonodromyRemark.lean` | `periodCharPoly`, `formalPeriodCharPoly`, `exists_rational_formalPeriodCharPoly`, `exists_real_periodCharPoly_on_ball`, `AffineCubicExponent`, `affineCubicPoly`, `affineCoordScale`, `affineParamAct`, `affineCubicEquiv`, `fermatDiscriminantDegree_two_three`, `numeratorPolyDegree_sub_discriminant` |
| Umbrella entrypoint | `Papers/arxiv-2210.13947.lean` | Re-exports all modules above |

Supporting library modules added in `PaperLib/RingTheory/Gorenstein/`:
- `PaperLib/RingTheory/Gorenstein/SocleIdeal.lean`: graded Macaulay socle-`d` ideals, Artinian Gorenstein quotients, and quadratic Gram matrices.
- `PaperLib/RingTheory/Gorenstein/QuadricSocle.lean`: complete-intersection quadric socle-`2` characterization and `2 × 2`-minor kernel vectors.
