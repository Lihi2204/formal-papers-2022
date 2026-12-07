# Calculating Gromov–Hausdorff Distance by means of Borsuk Number

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alexander O. Ivanov and Alexey A. Tuzhilin, *Calculating Gromov–Hausdorff Distance by means of Borsuk Number* (`arXiv:2203.04030v1`, submitted 2022-03-08).

## Formalization Notes

The following two minor scalar-factor discrepancies appear in Section 4 of `main.tex` (`arXiv:2203.04030v1`, submitted 2022-03-08).

### 1. Missing factor $1/2$ in Corollary 4.2

- **Source location**: `main.tex`, Section 4, Corollary 4.2 (`arXiv:2203.04030v1`).
- **Source statement**: For any bounded metric space $X$, any real $\lambda \ge \operatorname{diam} X$, and any cardinal $m > \#X$, the preprint writes
  $$d_{GH}(X, \lambda \Delta_m) = \lambda.$$
- **Note**: Throughout the paper, $d_{GH}$ carries the standard factor $1/2$ in the correspondence-distortion formula $d_{GH}(X, Y) = \frac{1}{2} \inf\{\operatorname{dis} R : R \in \mathcal{R}(X, Y)\}$ (Theorem 2.2), giving $d_{GH}(\Delta_1, Y) = \frac{1}{2} \operatorname{diam} Y$ (Example 2.8).
  By Theorem 4.1, $2 d_{GH}(X, Y) = \operatorname{diam} Y$ whenever $\#X < \beta(Y)$ and $\operatorname{diam} X \le \operatorname{diam} Y$; since $\operatorname{diam}(\lambda \Delta_m) = \lambda$ for $m \ge 2$ and $\lambda \ge 0$, applying Theorem 4.1 with $Y = \lambda \Delta_m$ yields $2 d_{GH}(X, \lambda \Delta_m) = \lambda$, i.e.
  $$d_{GH}(X, \lambda \Delta_m) = \frac{\lambda}{2}.$$
  (In Grigor'ev, Ivanov, and Tuzhilin, *Chebyshev. Sbornik* 20(2), 2019, the corresponding identity is stated for $2 d_{GH}$.)
- **Counterexample & repaired declaration**: Taking $X = \Delta_1$ (the one-point metric space, $\#X = 1$, $\operatorname{diam} X = 0$), $\lambda = 1 \ge \operatorname{diam} X$, and $m = 2 > \#X$, all hypotheses hold while $d_{GH}(\Delta_1, 1 \cdot \Delta_2) = 1/2 \neq 1$. Verified in `Papers.arxiv_2203_04030.cor_simplex_counterexample` and formalized in its sharp form as `Papers.arxiv_2203_04030.ghDistReal_dilatedSpace_unitSimplex_eq_half` (`Papers/arxiv_2203_04030/BorsukDistance.lean`).

### 2. Missing factor $\pi/2$ in Corollary 4.5

- **Source location**: `main.tex`, Section 4, Corollary 4.5 (`arXiv:2203.04030v1`).
- **Source statement**: With $S^n(R)$ defined as the standard $n$-dimensional sphere of radius $R$ endowed with its intrinsic metric, the preprint writes that for any finite metric space $X$, any $R \ge (\operatorname{diam} X)/\pi$, and any integer $n$ with $n + 1 \ge \#X$,
  $$d_{GH}\big(X, S^n(R)\big) = R.$$
- **Note**: Under the intrinsic geodesic metric on $S^n(R)$, antipodal points are at distance $\pi R$ and $\operatorname{diam}(S^n(R)) = \pi R$ (which is also used in the hypothesis $R \ge (\operatorname{diam} X)/\pi \iff \operatorname{diam} X \le \pi R$). Because $S^n(R)$ is a $\mathrm{dLS}_{n+1}$-space for $R > 0$, Corollary 4.4 gives $2 d_{GH}(X, S^n(R)) = \operatorname{diam}(S^n(R)) = \pi R$, so
  $$d_{GH}\big(X, S^n(R)\big) = \frac{\pi R}{2}.$$
  (The value $R$ corresponds to the Euclidean chordal diameter $2R$ rather than the intrinsic geodesic diameter $\pi R$.)
- **Counterexample & repaired declaration**: Taking $X = \Delta_1$ ($\#X = 1$, $\operatorname{diam} X = 0$), $n = 1$ ($n + 1 = 2 \ge 1$), and $R = 1 \ge (\operatorname{diam} X)/\pi$, all hypotheses hold while $d_{GH}(\Delta_1, S^1(1)) = \pi / 2 \neq 1$. Verified in `Papers.arxiv_2203_04030.cor_dLSph_counterexample` and formalized in its sharp form as `Papers.arxiv_2203_04030.ghDistReal_intrinsicSphere_eq_pi_mul_div_two` (`Papers/arxiv_2203_04030/BorsukDistance.lean`).

## Source & Attribution

- **Title**: *Calculating Gromov–Hausdorff Distance by means of Borsuk Number*
- **Author(s)**: Alexander O. Ivanov, Alexey A. Tuzhilin
- **Copyright**: Copyright © 2022 Alexander O. Ivanov, Alexey A. Tuzhilin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.04030 (`arXiv:2203.04030v1`, submitted 2022-03-08); arXiv math.MG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All formalizable definitions, propositions, lemmas, examples, theorems, and corollaries in Sections 2–4 of `main.tex` (`arXiv:2203.04030v1`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with every declaration scoped inside `namespace Papers.arxiv_2203_04030`:

- **Section 2**: Equivalent formulas for the Hausdorff distance $d_H$, realization Gromov–Hausdorff distance $d_{GH}(X, Y)$ (Theorem 2.2), relational fibers, irreducible correspondences $\mathcal{R}^0(X, Y)$ (`IsIrreducibleCorrespondence`), fiber-degree characterization (Proposition 2.3), existence of irreducible subcorrespondences (Theorem 2.4), reduction of $d_{GH}(X, Y)$ to irreducible correspondences (Corollary 2.5), canonical partition-product decomposition (Proposition 2.6), partition diameters and set-to-set distances $|AB|, |AB|'$, block-correspondence distortion (Proposition 2.7), dilations $\lambda X$ (`DilatedSpace`), and Examples 2.8–2.12.
- **Section 3**: Single-distance metric spaces $\Delta_m$ (`UnitSimplex`), partitions into subsets of strictly smaller diameter (`IsSmallerDiamPartition`, `HasSmallerDiamPartition`), cardinal refinement of partitions (`exists_indexedPartition_card_of_le`), the generalized Borsuk criterion for $2 d_{GH}(\lambda \Delta_m, X)$ (Theorem 3.1), and the Borsuk number $\beta(X)$ (`borsukNumber`) with $2 \le \beta(X) \le \#X$.
- **Section 4**: Exact Gromov–Hausdorff formula $2 d_{GH}(X, Y) = \operatorname{diam} Y$ under $\#X < \beta(Y)$ and $\operatorname{diam} X \le \operatorname{diam} Y$ (Theorem 4.1), Bacon's equivalence between Borsuk–Ulam maps and closed coverings (Theorem 4.3), diametrical involutions and $\mathrm{dLS}_n$-spaces (`IsDLSSpace`) with $\beta(X) > n$, intrinsic-metric spheres $S^n(R)$ (`IntrinsicSphere`) with their Riemannian geodesic distance bridge, Borsuk–Ulam property, and $\mathrm{dLS}_{n+1}$ structure, and Corollaries 4.2, 4.4, 4.5, and 4.6.

Two minor scalar-factor discrepancies in Corollaries 4.2 and 4.5 of the preprint are documented with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module & Section Map

| Source section / result | Lean module (`Papers.arxiv_2203_04030.*`) | Key declarations |
|:--- |:--- |:--- |
| Section 2, Hausdorff & GH metrics | `IrreducibleCorrespondence` | `hausdorffEDist_eq_max_biSup_infEDist`, `hausdorffEDist_eq_sInf_infEDist_le`, `hausdorffEDist_eq_sInf_infEDist_lt`, `ghDistReal`, `ghDistReal_eq_ghDist` |
| Theorem 2.2 | `IrreducibleCorrespondence` | `realizationEGHDist_eq_half_iInf_edistortion`, `ghDistReal_eq_half_sInf_distortion` |
| Proposition 2.3 | `IrreducibleCorrespondence` | `IsIrreducibleCorrespondence`, `isIrreducibleCorrespondence_iff_min_card_lift_eq_one`, `isIrreducibleCorrespondence_iff_min_card_eq_one` |
| Theorem 2.4 | `IrreducibleCorrespondence` | `exists_isIrreducibleCorrespondence_subset`, `exists_isIrreducibleCorrespondence` |
| Corollary 2.5 | `IrreducibleCorrespondence` | `realizationEGHDist_eq_half_iInf_irreducible`, `ghDistReal_eq_half_sInf_irreducible` |
| Proposition 2.6 | `IrreducibleCorrespondence` | `irreducibleLeftBlocks`, `irreducibleRightBlocks`, `irreducibleBlockEquiv`, `eq_iUnion_irreducibleLeftBlocks`, `existsUnique_equiv_irreducibleLeftBlocks`, `isIrreducibleCorrespondence_iUnion_prod_of_indexedPartition` |
| Section 2 & Proposition 2.7 | `PartitionExamples` | `partitionEDiam`, `partitionDiam`, `setInfDist`, `setSupDist`, `edistortion_iUnion_prod_eq`, `distortion_iUnion_prod_eq_max_offDiag` |
| Examples 2.8–2.12 | `PartitionExamples` | `DilatedSpace`, `realizationEGHDist_punit_left_toReal`, `abs_diam_sub_div_two_le_realizationEGHDist_toReal`, `realizationEGHDist_toReal_le_half_max_diam`, `realizationEGHDist_dilatedSpace_self_toReal`, `eVariationOn_homothety_Icc`, `realizationEGHDist_dilatedSpace_mul` |
| Theorem 4.3, $\mathrm{dLS}_n$, and $S^n(R)$ | `BaconSphere` | `IsFreeContinuousInvolution`, `bacon_antipodal_iff_closed_cover`, `IsDiametricalInvolution`, `IsDLSSpace`, `IntrinsicSphere`, `IntrinsicSphere.edist_eq_mul_riemannianEDist`, `IntrinsicSphere.exists_apply_neg_eq_of_continuous`, `IntrinsicSphere.isDLSSpace_succ` |
| Section 3, Theorem 3.1, $\beta(X)$ | `BorsukDistance` | `UnitSimplex`, `IsSmallerDiamPartition`, `HasSmallerDiamPartition`, `hasSmallerDiamPartition_iff_two_mul_ghDistReal_lt`, `two_mul_ghDistReal_unitSimplex_eq_diam_of_not_hasSmallerDiamPartition`, `borsukNumber`, `borsukNumber_le_card`, `two_le_borsukNumber` |
| Theorem 4.1 & Corollaries 4.2, 4.4–4.6 | `BorsukDistance` | `two_mul_ghDistReal_eq_diam_of_card_lt_borsukNumber`, `ghDistReal_dilatedSpace_unitSimplex_eq_half`, `natCast_lt_borsukNumber_of_isDLSSpace`, `two_mul_ghDistReal_eq_diam_of_isDLSSpace`, `ghDistReal_intrinsicSphere_eq_pi_mul_div_two`, `two_mul_ghDistReal_eq_diam_of_two_mul_ghDistReal_unitSimplex_eq` |
