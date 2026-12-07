# Isometric and Unitary Dilations for $Q$-Commuting Pairs and Brehmer $q$-Commuting Tuples (`arXiv:2210.10617v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer strictly to the compiled text of `main.tex` (`arXiv:2210.10617v1`, up to `\end{document}` at line 1170). Each item is backed by a compiling counterexample in `Papers/arxiv_2210_10617/SzegoPositivity.lean`.

### 1. Missing $i \neq j$ Condition in Doubly $q$-Commuting Tuples

- **Compiled location**: Definition 3.1 (`main.tex` lines 570–572) and equation `(3.4)` in the proof of Proposition 3.3(iv) (`main.tex` line 704).
- **Note**: Definition 3.1 defines $(T_1, \dots, T_n)$ to be *doubly $q$-commuting* by requiring both $T_i T_j = q(i,j) T_j T_i$ and $T_i T_j^* = \overline{q(i,j)} T_j^* T_i$ "for all $i, j = 1, \dots, n$" (omitting $i \neq j$), and equation `(3.4)` repeats $(M_{z_i} R_{[q]_i})(M_{z_j} R_{[q]_j})^* = \overline{q(i,j)} (M_{z_j} R_{[q]_j})^* (M_{z_i} R_{[q]_i})$ for arbitrary $i, j$. Because $q(i,i) = 1$, the diagonal condition $T_i T_i^* = T_i^* T_i$ would force every $T_i$ to be normal. However, for $n = 1$, $q(0,0) = 1$, and $\mathcal{E} = \mathbb{C}$, the rotational shift $M_z$ on $H^2_{\mathbb{C}}(\mathbb{D})$ in Proposition 3.3 is a pure non-unitary isometry and is not normal ($M_z M_z^* \neq M_z^* M_z$).
- **Formalized counterexample**: `Papers.arxiv_2210_10617.erratum_doublyQCommuting_diag_counterexample` (`Papers/arxiv_2210_10617/SzegoPositivity.lean`), showing on $H^2_{\mathbb{C}}(\mathbb{D})$ at the constant function $1$ that $T_0 T_0^* \neq \overline{q(0,0)} T_0^* T_0$ while off-diagonal doubly $q$-commutativity holds.
- **Formalization**: `IsDoublyQCommuting` restricts $T_i T_j^* = \overline{q(i,j)} T_j^* T_i$ to $i \neq j$, under which Propositions 3.2 and 3.3(iv) and Theorems 3.7 and 3.9 hold verbatim.

### 2. Omitted Adjoint in the Norm Limit Formula of Theorem 3.4

- **Compiled location**: Theorem 3.4 (Hardy-space model map and norm limit formula for Szegő-positive tuples, `main.tex` line 737).
- **Note**: The statement of Theorem 3.4 writes
  $$\|\Pi h\|^2 = \lim_{l \to \infty} \sum_{F \subset \{1, \dots, n\}} (-1)^{|F|} \|T_F^l h\|^2,$$
  omitting the adjoint superscript `*` on $T_F^l$ (whereas the end of the proof at `main.tex` line 775, Theorem 3.5 at line 789, and Lemma 3.7 at lines 835 and 863 write $\|T_F^{*l} h\|^2$). When $n = 1$, $q(0,0) = 1$, $T_0 = M_z$ on $H^2_{\mathbb{C}}(\mathbb{D})$, and $h = 1$, $T_0$ is an isometry, so $\|T_{\emptyset}^l h\|^2 = 1$ and $\|T_{\{0\}}^l h\|^2 = \|M_z^l 1\|^2 = 1$ for every $l \ge 0$, making the alternating sum identically $0$, while $\|\Pi h\|^2 = \|h\|^2 = 1$.
- **Formalized counterexample**: `Papers.arxiv_2210_10617.erratum_szego_norm_formula_nonadjoint_counterexample` (`Papers/arxiv_2210_10617/SzegoPositivity.lean`).
- **Formalization**: `tendsto_szegoModelMap_norm_sq` and `exists_coisometry_hardy_dilation` state the norm limit using $\|((T_F)^*)^l h\|^2$.

### 3. Conjugate Symmetry Requirement in the Square Root Choice $q(i,j)^{1/2}$

- **Compiled location**: Definition of $[q]_m$ and rotational shifts (`main.tex` lines 601–616, 626–628, 657–664).
- **Note**: The rotational shifts $M_{z_m} R_{[q]_m}$ and the proof of Proposition 3.3(i) use the relation $\overline{q(j,i)}^{1/2} = q(i,j)^{1/2}$ (so that $q(i,j)^{1/2} \overline{q(j,i)}^{1/2} = q(i,j)$) without specifying which unimodular square root branch is chosen for each unordered pair $\{i, j\}$. If one evaluates the single-valued principal square root $z \mapsto z^{1/2}$ independently at $(i, j)$ and $(j, i)$ for $q(0,1) = q(1,0) = -1$, then $(-1)^{1/2} = i$ for both entries, giving $\overline{q(1,0)^{1/2}} = -i \neq i$, and the resulting operators $M_{z_0} R_{[q]_0}$ and $M_{z_1} R_{[q]_1}$ on $H^2_{\mathbb{C}}(\mathbb{D}^2)$ commute rather than anti-commute.
- **Formalized counterexample**: `Papers.arxiv_2210_10617.erratum_principal_sqrt_not_qCommuting_counterexample` (`Papers/arxiv_2210_10617/SzegoPositivity.lean`), verifying for `antiCommutingSystem 2` that the principal-branch shifts commute and fail `IsQCommuting`.
- **Formalization**: `qSqrt` defines the unimodular square root $q(i,j)^{1/2}$ using the principal branch for $i < j$, its complex conjugate $\overline{q(j,i)^{1/2}}$ for $j < i$, and $1$ on the diagonal $i = j$, ensuring `qSqrt q j i = starRingEnd ℂ (qSqrt q i j)` and validating Propositions 3.3 and Theorems 3.4, 3.5, 3.7, and 3.9.

## Source & Attribution

- **Title**: *A generalization of Ando's dilation, and isometric dilations for a class of tuples of $q$-commuting contractions*
- **Author(s)**: Sibaprasad Barik, Bappa Bisai
- **Copyright**: Copyright © 2022 Sibaprasad Barik, Bappa Bisai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.10617 (`arXiv:2210.10617v1`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and remarks in the compiled text of `main.tex` (`arXiv:2210.10617v1`, up to `\end{document}`), together with the simultaneous skew-commuting unitary extension theorem used in Section 3. All declarations are proved **unconditionally under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

Every module in `Papers/arxiv_2210_10617/` keeps all declarations inside `namespace Papers.arxiv_2210_10617` and builds directly on canonical Hilbert-space, operator-dilation, Hardy-space, Douglas-factorization, and SOT-limit carriers from `Mathlib`, `TauCeti`, and `PaperLib`. Three minor statement discrepancies found in Section 3 of `arXiv:2210.10617v1` are documented with compiling counterexamples in [Formalization Notes](#formalization-notes).

## Module Map

### Supporting Reusable Library Module (`PaperLib`)

- `PaperLib/Analysis/OperatorDilation/SkewCommutingExtension.lean` (`OperatorDilation`): simultaneous $q$-commuting unitary extensions and co-extensions of finite families of $q$-commuting isometries and co-isometries (`IsSkewSystem`, `exists_unitary_extension_with_skewCommuting_family`, `exists_skewCommuting_unitary_extension_fin`, `exists_skewCommuting_unitary_extension_fintype`, `exists_skewCommuting_unitary_coextension_fintype`, plus the Pauli witness `exists_skewCommuting_unitary_extension_witness`).

### Paper Modules (`Papers.arxiv_2210_10617`)

- `Papers/arxiv_2210_10617.lean`: root module exporting the paper formalization.
- `Papers/arxiv_2210_10617/Defs.lean`: Definitions 1.1, 1.2, and 3.1; classes $\mathcal{T}^{q,n}(H)$ (`qContractionClass`) and $\mathfrak{B}^{q,n}(H)$ (`brehmerQClass`); ordered subset products (`orderedSubsetProd`), monomial powers (`orderedTuplePow`), Szegő/Brehmer operators (`szegoInv`, `subtupleSzegoInv`) and defect spaces (`szegoDefectSpace`, `subtupleDefectSpace`); conjugate-symmetric square roots (`qSqrt`); Hardy-space rotations (`hardyRotation`, `rotationalOp`) and rotational shifts (`rotationalShift`).
- `Papers/arxiv_2210_10617/PairIsometricDilation.lean`: Theorem 2.1 (`exists_opQCommuting_isometric_dilation_left`, `exists_opQCommuting_isometric_dilation_mid`, `exists_opQCommuting_isometric_dilation_right`, `exists_opQCommuting_isometric_dilation`).
- `Papers/arxiv_2210_10617/PairUnitaryDilation.lean`: Proposition 2.4 (`exists_opQCommuting_unitary_extension_mid`, `exists_opQCommuting_unitary_extension_left`, `exists_opQCommuting_unitary_extension_right`, `exists_opQCommuting_unitary_extension`, plus `exists_opQCommuting_unitary_extension_witness`).
- `Papers/arxiv_2210_10617/PairQCommutingDilation.lean`: Corollary 2.2 (`exists_qCommuting_pair_isometric_dilation`), Remark 2.3 (`ando_commuting_pair_isometric_dilation`), Theorem 2.5 (`exists_opQCommuting_unitary_dilation`), and non-vacuity witness (`exists_opQCommuting_dilation_witness`).
- `Papers/arxiv_2210_10617/SzegoRotationalShifts.lean`: Proposition 3.2 (`IsDoublyQCommuting.subtupleSzegoInv_nonneg`, `IsDoublyQCommuting.satisfiesBrehmerPositivity`, `IsDoublyQCommuting.satisfiesSzegoPositivity`) and Proposition 3.3 (`rotationalShift_mem_qContractionClass`, `rotationalShift_adjoint_apply_coe`, `isometry_rotationalShift`, `isPure_rotationalShift`, `isDoublyQCommuting_rotationalShift`, `satisfiesSzegoPositivity_rotationalShift`).
- `Papers/arxiv_2210_10617/SzegoPositivity.lean`: Theorems 3.4 (`szegoModelMap`, `szegoModelMap_comp_adjoint`, `tendsto_szegoModelMap_norm_sq`) and 3.5 (`pure_szego_isometric_dilation`), non-vacuity witness (`szego_positivity_nonvacuity_witness`), and the three compiling formalization notes counterexamples.
- `Papers/arxiv_2210_10617/BrehmerReductions.lean`: Lemma 3.6 (`qFugledePutnam`), $q$-commuting ordered-product algebra, diagonal convergence (`antitone_diag_tendsto`), and Lemma 3.8 (`brehmerTailSeq`, `brehmerTailLimit`, `brehmerReductionOp`, `brehmerReductionSpace`, `brehmerReductionToSpace`, `brehmerReducedTuple`, `isometry_adjoint_brehmerReducedTuple`, `isQCommuting_brehmerReducedTuple`, `subtupleSzegoInv_brehmerReducedTuple_nonneg`).
- `Papers/arxiv_2210_10617/CoisometryDilation.lean`: Lemma 3.7 (`exists_coisometry_hardy_dilation`), dilating $q$-commuting tuples with co-isometries outside $G$ and $\mathbb{S}_{|G|}^{-1}(T(G), T(G)^*) \ge 0$ to direct sums of rotational shifts and skew-commuting unitaries.
- `Papers/arxiv_2210_10617/BrehmerDilation.lean`: Theorem 3.9 (`hardySpaceEmptyEquiv`, `brehmer_isometric_dilation`), Remark 3.10 (`brehmer_dilation_mem_brehmerQClass`, `pure_szego_mem_brehmerQClass`, `brehmerReductionOp_of_isPure`), and non-vacuity witness (`brehmer_dilation_witness`).

## Paper-to-Lean Result Index

| Source Result (`arXiv:2210.10617v1`) | Primary Lean Declaration(s) |
|:--- |:--- |
| Definition 1.1 ($q$-commuting and anti-commuting tuples) | `IsQSystem`, `IsQCommuting`, `antiCommutingSystem`, `IsAntiCommuting` |
| Definition 1.2 ($Q$-commuting operator pairs) | `IsOpQCommuting`, `isOpQCommuting_smul_one_iff` |
| Theorem 2.1 (Isometric dilation of $Q$-commuting contraction pairs) | `exists_opQCommuting_isometric_dilation` (`_left`, `_mid`, `_right`) |
| Corollary 2.2 (Isometric dilation of $q$-commuting contraction pairs) | `exists_qCommuting_pair_isometric_dilation` |
| Remark 2.3 (Ando's dilation as the $q = 1$ case) | `ando_commuting_pair_isometric_dilation` |
| Proposition 2.4 (Unitary extension of $Q$-commuting isometries) | `exists_opQCommuting_unitary_extension` (`_left`, `_mid`, `_right`) |
| Theorem 2.5 (Unitary dilation of $Q$-commuting contraction pairs) | `exists_opQCommuting_unitary_dilation` |
| Definition 3.1 (Doubly $q$-commuting tuples) | `IsDoublyQCommuting` (see [Formalization Notes](#formalization-notes)) |
| Proposition 3.2 (Doubly $q$-commuting contractions satisfy Szegő positivity) | `IsDoublyQCommuting.subtupleSzegoInv_nonneg`, `.satisfiesBrehmerPositivity`, `.satisfiesSzegoPositivity` |
| Proposition 3.3 (Properties of $q$-commuting rotational shifts) | `rotationalShift_mem_qContractionClass`, `rotationalShift_adjoint_apply_coe`, `isometry_rotationalShift`, `isPure_rotationalShift`, `isDoublyQCommuting_rotationalShift`, `satisfiesSzegoPositivity_rotationalShift` |
| Theorem 3.4 (Hardy-space model map and norm limit for Szegő-positive tuples) | `szegoModelMap`, `szegoModelMap_comp_adjoint`, `tendsto_szegoModelMap_norm_sq` (see [Formalization Notes](#formalization-notes)) |
| Theorem 3.5 (Isometric dilation for pure Szegő-positive tuples) | `pure_szego_isometric_dilation` |
| Lemma 3.6 ($q$-commuting Fuglede–Putnam lemma) | `qFugledePutnam` |
| Lemma 3.7 (Hardy-space dilation with co-isometric coordinates) | `exists_coisometry_hardy_dilation` |
| Lemma 3.8 (Canonical co-isometry reduction via SOT tail limits) | `brehmerReductionOp`, `brehmerReducedTuple`, `isometry_adjoint_brehmerReducedTuple`, `isQCommuting_brehmerReducedTuple` |
| Theorem 3.9 (Isometric dilation for the Brehmer $q$-commuting class) | `brehmer_isometric_dilation`, `hardySpaceEmptyEquiv` |
| Remark 3.10(1)–(2) | `brehmer_dilation_mem_brehmerQClass`, `pure_szego_mem_brehmerQClass`, `brehmerReductionOp_of_isPure` |
