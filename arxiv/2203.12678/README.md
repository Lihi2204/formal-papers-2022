# Piecewise Scalable Frames (`arXiv:2203.12678`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Piecewise scalable frames* by Peter G. Casazza, Laura De Carli, and
Tin T. Tran (`arXiv:2203.12678`).

## Formalization Notes

Source: Peter G. Casazza, Laura De Carli, and Tin T. Tran, *Piecewise scalable frames*,
`arXiv:2203.12678` (`main.tex`), DOI:
https://doi.org/10.1016/j.laa.2024.04.008.

### 1. Theorem 3.2 (, `main.tex` lines 441–463)

#### Source wording
For a frame $\mathcal{X} = \{x_i\}_{i=1}^m$ in $\mathbb{R}^n$ and $0 < k < n$, with
$y_i = \Pi_{[k]}(x_i)$ and $z_i = (I - \Pi_{[k]})(x_i)$:
- Conditions `(2)(a)` (`line 448`) and `(3)(a)` (`line 457`) write that
  $\{a_i y_i\}_{i=1}^m$ and $\{b_i z_i\}_{i=1}^m$ *"are both Parseval frames for their span"*.
- Condition `(2)(b)` (`line 449`) writes *"For every $1 \le j \le k$ and every
  $k + 1 \le \ell \le m$"* for the coordinate sum $\sum_{i=1}^m a_i y_i(j) b_i z_i(\ell) = 0$,
  followed immediately on `line 453` by the equivalent row-orthogonality condition for
  $1 \le j \le k$ and $k + 1 \le \ell \le n$.

#### Mathematical note and counterexample
Theorem 3.2 is introduced on `line 439` as the specialization of Theorem 2.1 to $P = \Pi_{[k]}$, where `(2)(a)` requires $\{a_i y_i\}_{i=1}^m$ and
$\{b_i z_i\}_{i=1}^m$ to be Parseval frames in $\mathrm{ran}(\Pi_{[k]}) = \mathrm{span}\{y_i\}_{i=1}^m$
and $\mathrm{ran}(I - \Pi_{[k]}) = \mathrm{span}\{z_i\}_{i=1}^m$, and where $z_i \in \mathbb{R}^n$
has coordinates indexed by $1 \le \ell \le n$ (as stated on `line 453`).

If *"their span"* in `(2)(a)` and `(3)(a)` is instead read literally as the spans
$\mathrm{span}\{a_i y_i\}_{i=1}^m$ and $\mathrm{span}\{b_i z_i\}_{i=1}^m$ of the scaled families,
setting weights to zero shrinks those subspaces so that `(2)` and `(3)` no longer imply `(1)`, even
when both scaled spans are nontrivial:
- On the frame `exampleE3Frame` of Example 3.4 (, $n = 4$, $m = 4$, $k = 2$,
  $x_1 = (1, 0, 1, 1)$, $x_2 = (0, 1, 1, -1)$, $x_3 = e_3$, $x_4 = e_1$), choosing
  $a = (1, 0, 0, 0)$ and $b = (0, 0, 1, 0)$ yields nontrivial scaled spans
  $\mathrm{span}\{a_i y_i\} = \mathbb{R} e_1$ and $\mathrm{span}\{b_i z_i\} = \mathbb{R} e_3$ on
  which $\{a_i y_i\}$ and $\{b_i z_i\}$ are Parseval frames, with $a_i b_i = 0$ for every $i$ so
  both `(2)(b)` and `(3)(b)` hold identically, while `(1)` fails for every choice of scalars
  (`Papers.arxiv_2203_12678.exampleE3_scaled_span_counterexample` in `StandardUnitary.lean`).

#### Formalized resolution
In `Papers/arxiv_2203_12678/StandardUnitary.lean`:
- `span_range_canonicalProjPrefix_eq` and `span_range_one_sub_canonicalProjPrefix_eq` prove that
  for any frame $\mathcal{X}$, the unscaled spans $\mathrm{span}\{y_i\}_{i=1}^m$ and
  $\mathrm{span}\{z_i\}_{i=1}^m$ coincide with $\mathrm{ran}(\Pi_{[k]})$ and
  $\mathrm{ran}(I - \Pi_{[k]})$.
- `exists_isParseval_canonicalProjPrefix_tfae`,
  `isPiecewiseScalableWith_canonicalProjPrefix_iff_coord_orthog`, and
  `isPiecewiseScalableWith_canonicalProjPrefix_iff_sum_inner_eq_zero` prove the full three-way
  equivalence on $\mathrm{ran}(\Pi_{[k]})$ and $\mathrm{ran}(I - \Pi_{[k]})$ with coordinate range
  $j < k \le \ell < n$ (together with `sum_canonicalProjPrefix_mul_eq_zero_iff_row_orthog` for the
  matrix-row formulation on `lines 452–453`).

## Source & Attribution

- **Title**: *Piecewise scalable frames*
- **Author(s)**: Peter G. Casazza, Laura De Carli, Tin T. Tran
- **Copyright**: Copyright © 2024 Peter G. Casazza, Laura De Carli, Tin T. Tran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.12678 (`arXiv:2203.12678v1`, staged LaTeX source in `main.tex`); DOI: https://doi.org/10.1016/j.laa.2024.04.008; *Linear Algebra and its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, remarks, and examples from Sections
1–5 of `main.tex` are formalized inside
`namespace Papers.arxiv_2203_12678` and exported through `Papers/arxiv_2203_12678.lean`. Every
result is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
no external `megatheorem` axioms and no unproved conjecture hypotheses. In particular, the
two-dimensional open-quadrant scalability characterization of Kutyniok–Okoudjou–Philipp–Tuley cited
in Section 3 and Corollary 4.4 is proved from finite-dimensional conic Farkas duality in
`PaperLib.Analysis.InnerProductSpace.ScalableFrame.Duality`
(`FiniteFrame.isScalable_iff_not_exists_orthonormalBasis_openQuadrant`).

See `## Formalization Notes` for a statement note on Theorem 3.2 and its accompanying counterexample
`Papers.arxiv_2203_12678.exampleE3_scaled_span_counterexample`.

## Module Structure

- **`Papers/arxiv_2203_12678/Defs.lean`** — Section 1 definitions and invariance:
  `IsPiecewiseScalableWith`, `IsPiecewiseScalable`, projected-range restriction `projToRange` and
  `isParseval_smul_projToRange_iff`, complementary-projection, permutation, rescaling, and
  sign-flip invariance, matrix-column equivalence `isPiecewiseScalableWith_iff_matrix_columns`,
  universal piecewise scalability of `2`-vector frames in `2`-dimensional real Hilbert spaces
  (`isPiecewiseScalableWith_of_finTwo`, `isPiecewiseScalable_of_finTwo`), and canonical coordinate
  projections `canonicalProj` and `canonicalProjPrefix`.
- **`Papers/arxiv_2203_12678/Characterizations.lean`** — Section 2 characterizations:
  Theorem 2.1 (, `isPiecewiseScalable_iff_exists_proj_parseval_and_orthog`),
  Corollary 2.2 (, `IsPiecewiseScalableWith.isScalable_sum_elim`), Corollary 2.3
  (, `isPiecewiseScalableWith_of_compl_scalable`), Corollary 2.4 (,
  `isPiecewiseScalableWith_of_orthogonal_card_pred`), Theorem 2.8 (,
  `isParseval_piecewise_iff_projAnalysisOp_eq`), and Corollary 2.9
  (`isPiecewiseScalableWith_iff_proj_parseval_and_colMatrix_orthog`).
- **`Papers/arxiv_2203_12678/ExamplesSec2.lean`** — Section 2 examples and constructions:
  Example 2.5 (, `tiltedBasisVec`,
  `exists_basis_not_isScalable_and_isPiecewiseScalable`), Example 2.6 (`liftedScalableFrame`,
  `isPiecewiseScalableWith_liftedScalableFrame`), and Example 2.7 (`nonZeroPiecewiseFrame`,
  `isParseval_sparseScaleVec_nonZeroPiecewiseFrame`,
  `isParseval_densePiecewiseScale_nonZeroPiecewiseFrame`).
- **`Papers/arxiv_2203_12678/StandardUnitary.lean`** — Section 3 standard piecewise scalable frames
  and unitary invariance: Definition 3.1 (, `IsStandardPiecewiseScalable`), Theorem 3.2
  (, `exists_isParseval_canonicalProjPrefix_tfae`,
  `isPiecewiseScalableWith_canonicalProjPrefix_iff_coord_orthog`), Example 3.4 (,
  `exampleE3Frame`, `not_isPiecewiseScalableWith_exampleE3Frame`,
  `exampleE3_scaled_span_counterexample`), Example 3.5 (,
  `not_isStandardPiecewiseScalable_of_pos`, `positiveOctantBasisFinThree`), Lemma 3.6
  (, `isPiecewiseScalableWith_comp_linearIsometryEquiv_iff`), Theorem 3.7
  (, `isPiecewiseScalable_comp_unitary_iff`,
  `IsPiecewiseScalableWith.exists_unitary_of_finrank_eq`), and Corollary 3.8 (,
  `isPiecewiseScalable_iff_exists_unitary_canonicalProjPrefix`).
- **`Papers/arxiv_2203_12678/LowDimPositive.lean`** — Section 4 positive results:
  Theorem 4.1 (, `isPiecewiseScalable_of_finrank_three`,
  `isPiecewiseScalable_euclideanSpace_finThree`) and Theorem 4.7
  (`isPiecewiseScalable_of_finrank_four_ortho_triple`), together with non-scalable unit-norm
  witnesses in `ℝ³` and `ℝ⁴`.
- **`Papers/arxiv_2203_12678/ClusteredObstructions.lean`** — Section 4 clustered-frame
  obstructions: Lemma 4.2 (, `le_max_inner_proj_one_sub`), Theorem 4.3
  (, `inner_proj_ge_or_inner_one_sub_ge`), Corollary 4.4 (,
  `not_isPiecewiseScalableWith_of_finrank_four_rank_two`), Lemma 4.5 (,
  `norm_normalize_sub_le`), Theorem 4.6 (`not_isPiecewiseScalableWith_of_rank_between`), and the
  clustered unit-norm frame witness `clusteredUnitFrame`.
- **`Papers/arxiv_2203_12678/ScalingConstants.lean`** — Section 5 scaling-constant bounds and
  Section 1 sharpness witnesses: Proposition 5.1 (,
  `sup_scaling_sq_le_one_eq_sum_div_finrank`, `abs_scaling_eq_one_iff_ortho`), Proposition 5.2
  (`finrank_le_sum_max_scaling_sq`), Proposition 5.3
  (`abs_mul_le_sqrt_and_min_abs_le_sqrt_two`), Example 5.4 (,
  `unboundedScalingPair`, `exists_unbounded_piecewise_scaling`), and `ℝ²` witnesses
  (`isPiecewiseScalableWith_nonOrthoPairFinTwo`, `repeatedDiagPairFinTwo`).
