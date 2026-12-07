# Group testing via residuation and partial geometries (`arXiv:2202.05876v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marcus Greferath and Cornelia Rössing, *Group testing via residuation and partial geometries* (`arXiv:2202.05876v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies observed while formalizing `arXiv:2202.05876v1` (*Group testing via residuation and partial geometries*, Marcus Greferath and Cornelia Rössing, `gref-roessing.tex`).

### 1. Incidence Matrix Orientation in Section 4 and Section 5(f)

- **Source location (`arXiv:2202.05876v1`)**: `gref-roessing.tex`:
  - Definition 4.1 (lines 292–297): defines the incidence matrix $M \in \mathbb{B}_2^{v \times b}$ of an incidence structure $(P, B)$ with $v = |P|$ rows labelled by points $P$ and $b = |B|$ columns labelled by blocks $B$, so $M_{p, c} = 1 \iff p \in c$.
  - Corollary 4.6 (lines 369–371): *"The incidence matrix of a partial linear space of order $(s,t)$ satisfies condition **s--Rev**."*
  - Corollary 4.7 (lines 375–377): *"The incidence matrix of a generalized quadrangle of order $(s,t)$ yields an $(n,k,d)$-group testing scheme where $n=(s+1)(st+1)$, $k=(t+1)(st+1)$, and $d=s$."*
  - Section 5 item (f) (line 393): *"The incidence matrices of partial linear spaces of order $(s,t)$ satisfy **s--Dis** and hence are suitable as testing matrices."*

- **Description of the discrepancy**:
  In Section 2.2 (Definition 2.1, lines 147–151), conditions **d--Rev** and **d--Dis** for an $n \times k$ testing matrix $H$ apply to the **rows** of $H$ (`H.row i`, vectors in $\mathbb{B}_2^k$). Theorem 4.5 (lines 356–360) shows that in a partial linear space $(P, L)$ of order $(s, t)$, no line $\ell \in L$ is contained in the union of $m \le s$ other lines. Since lines index the **columns** of the $v \times b$ point-by-line incidence matrix $M$ of Definition 4.1 (and therefore index the **rows** of $M^\top$), Theorem 4.5 establishes **s--Dis** and **s--Rev** for the **transpose** matrix $M^\top \in \mathbb{B}_2^{b \times v}$ (yielding a $(b, v, s) = ((t+1)(st+1), (s+1)(st+1), s)$-group testing scheme).

  By point–line duality (interchanging points and lines sends order $(s, t)$ to $(t, s)$), the $v \times b$ point-by-line incidence matrix $M$ itself satisfies **t--Dis** and **t--Rev**, yielding an $(n, k, t) = ((s+1)(st+1), (t+1)(st+1), t)$-group testing scheme. When $s \le t$ (including the symmetric case $s = t$, such as $W(2) = GQ(2, 2)$ in Figure 2), monotonicity yields **s--Dis**, **s--Rev**, and an $(n, k, s)$-scheme for $M$. However, whenever $t < s$ and $P$ is nonempty, $M$ fails both **s--Dis** and **s--Rev**, and in general admits no $(n, k, s)$-decoder.

- **Lean counterexamples (`Papers/arxiv_2202_05876/PartialLinearAndGQ.lean`)**:
  - **General partial linear spaces with $t < s$**:
    - `IsPartialLinearSpace.not_isDDis_incidenceMatrix_of_lt`: for any nonempty partial linear space $(P, L)$ of order $(s, t)$ with $t < s$, `¬ IsDDis (Configuration.incidenceMatrix BoolSemifield P L) s`. (Fixing any point $p_0 \in P$ and picking one point $q(\ell) \ne p_0$ on each of the $t + 1 \le s$ lines $\ell$ through $p_0$ covers row $p_0$ by $\le s$ distinct rows.)
    - `IsPartialLinearSpace.not_isDRev_incidenceMatrix_of_lt`: `¬ IsDRev (Configuration.incidenceMatrix BoolSemifield P L) s`.
    - `IsPartialLinearSpace.not_isDDis_incidenceMatrix_succ`: sharpness bound showing `¬ IsDDis (Configuration.incidenceMatrix BoolSemifield P L) (t + 1)` whenever $0 < s$ and $P$ is nonempty (instantiated on $W(2) = GQ(2, 2)$ in `not_isDDis_symplecticW2IncidenceMatrix_three`).
  - **Concrete generalized quadrangle counterexample (`GQ(2, 1)`, $3 \times 3$ grid)**:
    - `gridThreeOneLines` / `instIsGeneralizedQuadrangleGridThreeOne` constructs the standard $(3 \times 3)$-grid generalized quadrangle $GQ(2, 1)$ on `Fin 3 × Fin 3` ($s = 2$, $t = 1$, $n = 9$ points, $k = 6$ lines).
    - `gridThreeOneMatrix_fails_two_properties` proves that its $9 \times 6$ point-by-line incidence matrix `gridThreeOneMatrix` fails `IsDDis _ 2`, `IsDRev _ 2`, and even `2`-separability (`IsDSeparable _ 2`), because the disjoint weight-2 patterns $e_{(0,0)} + e_{(1,1)}$ and $e_{(0,1)} + e_{(1,0)}$ produce the identical all-one syndrome on the 4 grid lines through rows/columns $0, 1$ and $0$ on rows/columns $2$ (likewise `gridThreeOneBlocks_fails_two_properties` for `subsetIncidenceMatrix (Fin 3 × Fin 3) gridThreeOneBlocks`).
    - `not_exists_decoder_gridThreeOne` and `not_exists_decodingScheme_gridThreeOne` prove that `gridThreeOneMatrix` admits no $2$-decoder whatsoever (`¬ ∃ S : DecodingGroupTestingScheme 9 6 2, S.scheme = GroupTestingScheme.ofMatrix gridThreeOneMatrix`).

- **Amended positive statements (`Papers/arxiv_2202_05876/PartialLinearAndGQ.lean`)**:
  - Point-by-line matrix $M$ with parameter $t$: `IsPartialLinearSpace.isDDis_incidenceMatrix`, `IsPartialLinearSpace.isDRev_incidenceMatrix`, `IsGeneralizedQuadrangleConfig.decodingScheme` (`((s+1)(st+1), (t+1)(st+1), t)`-scheme), `IsGeneralizedQuadrangleConfig.exists_decodingScheme`, and `gridThreeOneDecodingScheme_one` (`(9, 6, 1)`-scheme for $GQ(2, 1)$).
  - Point-by-line matrix $M$ when $s \le t$: `IsPartialLinearSpace.isDDis_incidenceMatrix_of_le`, `IsPartialLinearSpace.isDRev_incidenceMatrix_of_le`, `IsGeneralizedQuadrangleConfig.decodingScheme_of_le` (`((s+1)(st+1), (t+1)(st+1), s)`-scheme), and `symplecticW2DecodingScheme` (`(15, 15, 2)`-scheme for $W(2) = GQ(2, 2)$).
  - Transpose line-by-point matrix $M^\top$ with parameter $s$: `IsPartialLinearSpace.isDDis_transpose_incidenceMatrix`, `IsPartialLinearSpace.isDRev_transpose_incidenceMatrix`, `IsGeneralizedQuadrangleConfig.transposeDecodingScheme` (`((t+1)(st+1), (s+1)(st+1), s)`-scheme), `IsGeneralizedQuadrangleConfig.exists_transposeDecodingScheme`, and `gridThreeOneTransposeDecodingScheme_two` (`(6, 9, 2)`-scheme for $GQ(2, 1)^\top$).

## Source & Attribution

- **Title**: *Group testing via residuation and partial geometries*
- **Author(s)**: Marcus Greferath, Cornelia Roessing
- **Copyright**: Copyright © 2022 Marcus Greferath, Cornelia Roessing (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.05876 (`arXiv:2202.05876v1`); arXiv stat.OT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Formalized version**: `arXiv:2202.05876v1` (`gref-roessing.tex`, the latest version on arXiv; figure `GQ1.pdf` inspected and instantiated via `W(2) = GQ(2, 2)`).
- **Axioms**: Every theorem in `Papers.arxiv_2202_05876` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope disclosures & formalization notes**:
  1. **Section 4–5 matrix orientation (`## Formalization Notes`)**: Definition 4.1 defines the incidence matrix `M ∈ 𝔹₂^{v × b}` of `(P, B)` with rows indexed by points `P` (`v`) and columns indexed by blocks/lines `B` (`b`). Corollary 4.6, Corollary 4.7, and Section 5 item (f) assert `s--Rev`, `s--Dis`, and `((s+1)(st+1), (t+1)(st+1), s)`-group testing for this incidence matrix. In fact, the line-covering argument (Theorem 4.5) yields `s--Dis` and `s--Rev` for the transpose `Mᵀ` (yielding `((t+1)(st+1), (s+1)(st+1), s)`-schemes), whereas `M` itself satisfies `t--Dis` and `t--Rev` (yielding `((s+1)(st+1), (t+1)(st+1), t)`-schemes, recovering `d = s` when `s ≤ t`). Both the repaired positive results and explicit counterexamples for `t < s`—including the `(3 × 3)`-grid `GQ(2, 1)`—are formalized in `PartialLinearAndGQ.lean` and documented in `## Formalization Notes`.
  2. **Nonemptiness convention**: Remark 4.4 and existence/refutation results on partial linear spaces and generalized quadrangles explicitly carry `[Nonempty L]` or `[Nonempty P]` hypotheses corresponding to the paper's standing nonemptiness assumption.

## Source-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2202_05876` and are re-exported by `Papers/arxiv_2202_05876.lean`.

| Paper section / item | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Sec. 2.1 & Fig. 1 | `BooleanAlgebra.lean` | `instBooleanAlgebraBoolSemifield`, `instCompleteBooleanAlgebraBoolSemifield`, `boolSemifield_compl_add`, `boolSemifield_compl_mul`, `IsBoolLinearIndep`, `hammingDist_eq_hammingNorm_add_sub_mul`, `hammingBall` |
| Sec. 2.2 (Def. 2.1, Thms. 2.2–2.3) | `Residuation.lean` | `IsDRev`, `IsDDis`, `IsDSeparable`, `IsDDis.isBoolLinearIndep_fin`, `IsDDis.isDRev`, `IsDRev.isDDis`, `isDRev_iff_isDDis` |
| Sec. 2.3 (Def. 2.4, Facts 1–6) | `Residuation.lean` | `IsResiduated`, `IsResidual`, `residualFun`, `existsUnique_residual`, `existsUnique_residuated`, `galoisConnection_iff_monotone_and_bounds`, `galoisClosureOperator`, `closedOrderIsoKernel`, `isResiduated_iff_map_sSup`, `isResidual_iff_map_sInf`, `repMatrix`, `vecMul_repMatrix_eq` |
| Sec. 2.3 (Thm. 2.5, Thm. 2.6 4-way TFAE) | `Residuation.lean` | `galoisConnection_vecMul_compl_transpose`, `residual_vecMul_eq`, `colSpace`, `dRev_tfae_of_galoisConnection`, `vecMul_dRev_tfae`, `dRev_tfae_of_isResiduated` |
| Sec. 3 (Defs. 3.1–3.2, Optimality, Thm. 3.3) | `GroupTesting.lean` | `GroupTestingScheme`, `GroupTestingScheme.testingMatrix`, `GroupTestingScheme.residual`, `IsDecoder`, `DecodingGroupTestingScheme`, `IsOptimalScheme`, `exists_optimal_scheme`, `GroupTestingScheme.isDecoder_residual_of_isDRev`, `DecodingGroupTestingScheme.ofDRev`, `isOptimalScheme_two_two_one`, `sepNotDisMatrix_separates_not_dRev` |
| Sec. 4–5 & Fig. 2 | `PartialLinearAndGQ.lean` | `finIncidenceMatrix`, `finIncidenceMatrixOfEquiv`, `subsetIncidenceMatrix`, `IsPartialLinearSpace`, `IsGeneralizedQuadrangleConfig`, `card_points_eq`, `card_lines_eq`, `exists_mem_of_subset_biUnion`, `isDDis_incidenceMatrix`, `isDDis_transpose_incidenceMatrix`, `decodingScheme`, `transposeDecodingScheme`, `symplecticW2DecodingScheme`, `not_isDDis_incidenceMatrix_of_lt`, `gridThreeOneMatrix_fails_two_properties`, `not_exists_decoder_gridThreeOne` |
