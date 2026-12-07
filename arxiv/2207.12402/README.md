# Moore–Penrose Inverse of Distance Laplacians of Trees are Z-Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **R. Balaji and Vinayak Gupta**, *"Moore-Penrose inverse of distance Laplacians of trees are Z matrices"* (`arXiv:2207.12402` / `arXiv:2207.12402v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: R. Balaji and Vinayak Gupta, *"Moore-Penrose inverse of distance Laplacians of trees are Z matrices"*, `arXiv:2207.12402` (`arXiv:2207.12402v1`, 2022-07-23).

None.

## Source & Attribution

- **Title**: *Moore-Penrose inverse of distance Laplacians of trees are Z matrices*
- **Author(s)**: R. Balaji, Vinayak Gupta
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2207.12402 (`arXiv:2207.12402`, version `arXiv:2207.12402v1`, submitted 2022-07-23); arXiv math.CO (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable definition, lemma, corollary, claim, counterexample, figure benchmark, and theorem in `arXiv:2207.12402v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external pillar axioms, or conditional hypotheses. All paper-specific declarations reside in `namespace Papers.arxiv_2207_12402` and operate on finite simple graphs `T : SimpleGraph V` (`T.IsTree`), positive symmetric edge weights `w : V → V → ℝ` (`T.IsPosEdgeWeight w`), unweighted distance Laplacians `T.distLapMatrix ℝ`, classical graph Laplacians `T.lapMatrix ℝ`, Moore–Penrose pseudoinverses `Matrix.pinv`, and Drazin/group inverses `Matrix.drazinInverse`.

### Headline Results

For any finite vertex type `V` (`[Fintype V] [DecidableEq V]`), tree `T : SimpleGraph V` (`hT : T.IsTree`), and positive symmetric edge weight `w : V → V → ℝ` (`hw : T.IsPosEdgeWeight w`):

- **Main Theorem — Weighted and Unweighted Z-Matrix Property** (`MainTheorem.lean`):
  - `pinv_weightedDistLapMatrix_apply_nonpos`: for distinct vertices `v₁ ≠ v₂`, `(weightedDistLapMatrix T w).pinv v₁ v₂ ≤ 0`.
  - `isZMatrix_pinv_weightedDistLapMatrix`: `(weightedDistLapMatrix T w).pinv.IsZMatrix`.
  - `pinv_distLapMatrix_apply_nonpos` and `isZMatrix_pinv_distLapMatrix`: `(T.distLapMatrix ℝ).pinv.IsZMatrix`.
- **Irreducible Singular M-Matrix and Group-Inverse Corollaries** (`MainTheorem.lean`):
  - `isBlockIrreducible_weightedDistLapMatrix`, `isSingularMMatrix_weightedDistLapMatrix`, `isMMatrix_weightedDistLapMatrix` (and unweighted `distLapMatrix` counterparts).
  - `drazinInverse_weightedDistLapMatrix_eq_pinv`, `drazinInverse_distLapMatrix_eq_pinv`, `drazinInverse_treeConductanceLapMatrix_eq_pinv`, `drazinInverse_lapMatrix_eq_pinv`.
  - `isSingularMMatrix_pinv_weightedDistLapMatrix`, `isMMatrix_pinv_weightedDistLapMatrix`, `isMMatrix_drazinInverse_weightedDistLapMatrix` (and unweighted `distLapMatrix` counterparts).
- **Sharpness Counterexamples and 16-Vertex Tree Benchmark** (`Benchmarks.lean`, `MainTheorem.lean`):
  - `not_isZMatrix_pinv_lapMatrix_pathFour`: the classical Laplacian of the 4-vertex path tree $P_4$ has $((L(P_4))^\dagger)_{1,2} = 1/8 > 0$, so $(L(P_4))^\dagger$ is not a Z-matrix.
  - `not_isZMatrix_pinv_edmFiveDistLap`: the $5 \times 5$ squared Euclidean distance matrix $D_{ij} = (i - j)^2$ of collinear points in $\mathbb{R}^1$ has $((L_D)^\dagger)_{1,5} = 1/810 > 0$, so the theorem does not extend to general Euclidean distance matrices.
  - `tree16`: the 16-vertex tree $T_{16}$ of Figure 1, with machine-checked agreement between the general partition definitions (`compV1Prime`, `setV1`, `setVA`, `setVB`, `setU`, `setQ`, `setW`) and the paper's explicit vertex sets, together with `isZMatrix_pinv_distLapMatrix_tree16` and `isMMatrix_pinv_distLapMatrix_tree16`.

## Proof Architecture & Section-to-Module Mapping

| Module | Paper Sections | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2207_12402/Preliminaries.lean` | Sections 1, 2.1–2.2, 3.1 | Unique tree geodesics (`treePath`), weighted geodesic distance and transmission matrices, `weightedDistLapMatrix`, unit-weight bridges to `SimpleGraph.distLapMatrix`, tree resistance identity `(P1)` and strict negative definiteness of $D$ on $\mathbf{1}^\perp$, triangle and geodesic-additivity characterizations `(P2)`, block-permutation similarity determinant factorizations `(P3)`, rank-one matrix determinant lemma `(P4)`, common properties `(i)`–`(iv)` of $L$ and $L_D$, shifted matrix $S_* = S + J$, cofactor identity, reformulation matrix $R$ (`reformulationMatrix`), and equivalence $s^\dagger_{v_1 v_2} \le 0 \iff \det R \ge 0$. |
| `Papers/arxiv_2207_12402/SubmatrixPosSemidef.lean` | Section 3.2 | Component separation in $T \setminus \{\alpha\}$, symmetry of $R[E, E]$ (Claim 1), pendant-vertex column/off-diagonal identities (Claims 2–3), diagonal lower bound $R_{rr} \ge 2 d_{\delta \alpha}$ (Claim 4), inductive positive semidefiniteness of the constant-diagonal matrix $P$ via pendant pruning (Claim 5), and positive semidefiniteness of $R[E, E]$ for connected subgraphs and components of $T \setminus \{\alpha\}$ avoiding $v_1, v_2$. |
| `Papers/arxiv_2207_12402/BlockFactorization.lean` | Sections 3.3–3.9 | Hierarchical partitions of $V \setminus \{v_1, v_2\}$: root-deletion components $V_1', V_1, \dots, V_m$, geodesic bipartition $V_1 = V_A \sqcup V_B$, internal path vertices $u_1, \dots, u_q$ and nearest-vertex cells $U_1, \dots, U_q$ (each inducing a subtree), sub-components $Q_{ik}$ of $[U_i] \setminus \{u_i\}$ (proved to be full connected components of $T \setminus \{u_i\}$), components $W_1, \dots, W_s$ of $[V_B]$ (proved to be full connected components of $T \setminus \{v_2\}$), and the corresponding block-triangular/block-diagonal determinant product identities. |
| `Papers/arxiv_2207_12402/Benchmarks.lean` | Sections 1, 3.3 (Figure 1), 4 | Explicit $4 \times 4$ path Laplacian counterexample (`pathFour`), $5 \times 5$ collinear Euclidean distance matrix counterexample (`edmFive`), and the 16-vertex illustrative tree $T_{16}$ (`tree16`) with exact distances and partition sets. |
| `Papers/arxiv_2207_12402/MainTheorem.lean` | Sections 1, 3.4, 3.8–3.10 | Assembly of $\det(R[V_j, V_j]) \ge 0$, $\det(R[Q_{ik}, Q_{ik}]) \ge 0$, $\det(R[U_i, U_i]) \ge 0$, $\det(R[V_A, V_A]) \ge 0$, $\det(R[W_\nu, W_\nu]) \ge 0$, $\det(R[V_B, V_B]) \ge 0$, $\det(R[V_1, V_1]) \ge 0$, and $\det R \ge 0$; proof of the main Z-matrix theorem for weighted and unweighted trees; irreducible singular M-matrix and Drazin/group-inverse corollaries; and end-to-end verification on `tree16`. |
| `Papers/arxiv_2207_12402.lean` | All sections | Top-level umbrella module re-exporting all five submodules. |
