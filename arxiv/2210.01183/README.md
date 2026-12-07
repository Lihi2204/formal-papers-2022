# Formalization of "Notions of Tensor Rank" (`arXiv:2210.01183v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Mandar Juvekar and Arian Nadjimzadah,
*Notions of Tensor Rank* (`arXiv:2210.01183v2`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Every compiled definition,
proposition, lemma, theorem, and corollary in `main.tex` is
formalized under `namespace Papers.arxiv_2210_01183` and exported via
`Papers/arxiv_2210_01183.lean`, with one missing constant factor of $3$ in Theorem 3.4
documented with a counterexample and sharp repair in `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Notions of Tensor Rank*
- **Author(s)**: Mandar Juvekar, Arian Nadjimzadah
- **Copyright**: Copyright © 2022 Mandar Juvekar, Arian Nadjimzadah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.01183 (`arXiv:2210.01183v2`, updated 2023-06-14)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`) (https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Missing factor of $3$ in Theorem 3.4 (`main.tex:355-359`, `arXiv:2210.01183v2`)**:
  The source paper states that if $\mathrm{TR}(\langle k, m, n \rangle) \le r$, then
  $\omega \le \log_{kmn}(r)$ (citing Bläser's monograph on fast matrix multiplication), while
  the immediately following paragraph (`main.tex:361`) applies it with the factor of $3$ as
  $\omega \le 3 \log_8 7 = \log_2 7$. Cyclic symmetrization yields
  $\langle kmn, kmn, kmn \rangle \cong \langle k, m, n \rangle \otimes \langle m, n, k \rangle
  \otimes \langle n, k, m \rangle$, whose rank is bounded by $r^3$ for square matrices of
  dimension $kmn$, giving the sharp bound $\omega \le \log_{kmn}(r^3) = 3 \log_{kmn}(r)$. Without
  the factor of $3$, the literal bound $\omega \le \log_{kmn}(r)$ does not hold: for example,
  for $k = m = n = 2$ and $r = 8$ (or $r = 7$ via Strassen's algorithm),
  $\mathrm{TR}(\langle 2, 2, 2 \rangle) \le 7 \le 8$ while $\log_8(7) < \log_8(8) = 1 < 2 \le \omega$.
  - **Counterexample (standard Lean axioms):**
    `Papers.arxiv_2210_01183.counterexample_mm_tr_ub_literal` (for every field $F$, existentially
    quantifies over $k, m, n, r$ and proves that there exist $k, m, n, r \ge 1$ with $kmn \ge 2$,
    $\mathrm{TR}(\langle k, m, n \rangle) \le r$, and $\log_{kmn}(r) < \omega(F)$, witnessing
    $k = m = n = 2$ and $r = 8$ in its proof; separately,
    `Papers.arxiv_2210_01183.traditionalRank_matMulTensor_two_le_seven` establishes
    $\mathrm{TR}(\langle 2, 2, 2 \rangle) \le 7$).
  - **Repaired theorem and consequence:**
    `Papers.arxiv_2210_01183.matMulExponent_le_three_mul_logb` proves $\omega(F) \le
    3 \log_{kmn}(r)$ for all $k, m, n \ge 1$ with $kmn \ge 2$ and $r \ge 1$ satisfying
    $\mathrm{TR}(\langle k, m, n \rangle) \le r$, and
    `Papers.arxiv_2210_01183.matMulExponent_le_logb_two_seven` deduces Strassen's bound
    $\omega(F) \le \log_2(7)$.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | $d$-tensors, traditional / slice / partition / matrix-space slice rank, Proposition 4.1 |
| `AnalyticRank.lean` | Additive characters, Equation (4), Definition 2.1, Lemma 5.2, Theorem 5.3, Theorem 5.1, Corollary 5.4 ($\mathrm{AR} \le \mathrm{SR}$) |
| `MatrixMultiplicationCircuits.lean` | Straight-line arithmetic circuits, nonscalar complexity, Strassen rank extraction |
| `MatrixMultiplication.lean` | $\omega$, Theorem 3.3, Theorem 3.4 counterexample and repair, $\omega \le \log_2 7$ |
| `WeightedFiltration.lean` | Weighted filtrations, adapted bases, common adapted basis existence |
| `GStableRank.lean` | Derksen's $G$-stable rank and Galois descent $2\,\mathrm{SR}(T) \le 3\,\overline{\mathrm{SR}}(T)$ |
| `AffineVariety.lean` | Affine varieties, vanishing ideals, Krull dimension, codimension, irreducible components |
| `ZariskiTangentSpace.lean` | Directional derivatives, Zariski tangent spaces, Lemma 6.10 (parts 4–5) |
| `GeometricRank.lean` | Definition 2.4, Proposition 2.5 (matrix-rank agreement), Lemma 6.8, attainment of $\mathrm{GR}(T) = r + \mathrm{codim}(X_r)$ |
| `SliceRankGeometricRank.lean` | Lemma 6.10 (parts 1–3), $\mathrm{SR}(T_A M_r) \le 2r$, Lemma 6.9, Theorem 6.1 |
| `HomogeneousHilbert.lean` | Binomial polynomials, homogeneous ideals, Hilbert function, prime filtrations |
| `HilbertPolynomial.lean` | Hilbert–Serre polynomial theorem, homogeneous degree $\deg(P)$ |
| `HilbertBezout.lean` | Homogenization, Krull dimension shift, projective degree, Bézout's hypersurface inequality |
| `BezoutSchwartzZippel.lean` | Point counting, Lemma 6.12, Theorem 6.2, finite-field equivalence chain, witnesses |

## Statement Mapping

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2210_01183.*`) | Notes |
| :--- | :--- | :--- |
| Def. 1.1 ($d$-tensor, `L116`) | `DTensor`, `arrayOfTensor`, `tensorOfArray` | `Defs.lean` |
| Def. 1.2 (Traditional Rank, `L127`) | `traditionalRank` | `Defs.lean` |
| Def. 2.1 (Analytic Rank, `L161`) | `funcBias`, `tensorBias`, `analyticRank` | `AnalyticRank.lean` |
| Def. 2.2 (Slice Rank, `L190`) | `IsSliceRankOne`, `sliceRank` | `Defs.lean` |
| Def. 2.3 (Partition Rank, `L212`) | `IsPartitionRankOne`, `partitionRank` | `Defs.lean` |
| Def. 2.4 (Geometric Rank, `L257`) | `geoRankVariety`, `geometricRank` | `GeometricRank.lean` |
| Prop. 2.5 ($\mathrm{GR}(M) = \mathrm{rank}(M)$, `L271`) | `geometricRank_tensorOfMatrix` | `GeometricRank.lean` |
| Def. 3.2 (Exponent of Matrix Multiplication, `L311`) | `ComputesMatMulPoly`, `matMulExponent` | `MatrixMultiplication*.lean` |
| Thm. 3.3 (`L333`) | `matMulExponent_eq_inf_traditionalRank` | `MatrixMultiplication.lean` |
| Thm. 3.4 (`L355`) | `counterexample_mm_tr_ub_literal`, `matMulExponent_le_three_mul_logb` | See Formalization Notes |
| Prop. 4.1 (`L400`) | `partitionRank_le_sliceRank_le_traditionalRank` | `Defs.lean` |
| Thm. 5.1 (`L414`) | `analyticRank_le_partitionRank` | `AnalyticRank.lean` |
| Lem. 5.2 (`L421`) | `lovett_bias_le` | `AnalyticRank.lean` |
| Thm. 5.3 (`L476`) | `analyticRank_add_le` | `AnalyticRank.lean` |
| Cor. 5.4 ($\mathrm{AR} \le \mathrm{SR}$, `L539`) | `analyticRank_le_sliceRank` | `AnalyticRank.lean` |
| Thm. 6.1 (`L547`) | `sliceRank_le_three_mul_geometricRank` | `SliceRankGeometricRank.lean` |
| Thm. 6.2 (`L554`) | `analyticRank_ge_one_sub_logb_mul_geometricRank` | `BezoutSchwartzZippel.lean` |
| Def. 6.4 (Ideal of a Variety, `L568`) | `varietyIdeal` | `AffineVariety.lean` |
| Def. 6.5 (Tangent Space, `L576`) | `zariskiTangentSpace` | `ZariskiTangentSpace.lean` |
| Def. 6.6 (Dimension / codim, `L583`) | `varietyDim`, `varietyCodim` | `AffineVariety.lean` |
| Lem. 6.8 (`L601`) | `geometricRank_eq_sInf_sliceRank` | `GeometricRank.lean` |
| Field descent (`L629`) | `two_mul_sliceRank_le_three_mul_algClosureSliceRank` | `GStableRank.lean` |
| Lem. 6.9 (`L632`) | `matrixSpaceSliceRank_le_two_mul_add_codim` | `SliceRankGeometricRank.lean` |
| Lem. 6.10 (`L658`) | `matrixSpaceSliceRank_{le_finrank,mono,sup_le}`, `zariskiTangentSpace_inter_le`, `varietyDim_le_finrank_zariskiTangentSpace` | `SliceRankGeometricRank.lean`, `ZariskiTangentSpace.lean` |
| Lem. 6.12 (`L692`) | `schwartzZippel_variety` | `BezoutSchwartzZippel.lean` |
| Eq. (4) (`L715`) | `funcBias_tensor_eq_prob`, `tensorBias_eq_prob` | `AnalyticRank.lean` |
