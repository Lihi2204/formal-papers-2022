# Spectral Conditions for Spherical Two-Distance Sets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Iliyas Noman and Yuan Yao, *Spectral Conditions for Spherical Two-Distance Sets* (`arXiv:2211.12582v2`, Discrete Mathematics, 2026).

All definitions, theorems, and proofs in Sections 1–6 are formalized strictly inside `namespace Papers.arxiv_2211_12582` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `Set.IsTwoDistanceSet`, `Set.IsSpherical`, `SimpleGraph`, `SimpleGraph.adjEigenvalues`, `Matrix.PosSemidef`, `Matrix.StepInterlaces`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no external axiomatic pillars.

## Source & Attribution

- **Title**: *Spectral conditions for spherical 2-distance sets*
- **Author(s)**: Iliyas Noman, Yuan Yao
- **Copyright**: Copyright © 2026 Iliyas Noman, Yuan Yao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.12582v2 (`arXiv:2211.12582v2`); DOI: https://doi.org/10.1016/j.disc.2025.114795; Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv-2211.12582.lean`](Papers/arxiv_2211_12582/): Root umbrella module exporting all six formalization modules.
- [`Papers/arxiv-2211.12582/Defs.lean`](Papers/arxiv_2211_12582/Defs.lean) (Sections 1–5 definitions):
  - Pairwise distances (`longerDistance`, `shorterDistance`, `distanceRatio`), associated graph (`associatedGraph`), Euclidean and spherical two-distance graph representability (`IsRepresentableWithRatio`, `IsRepresentable`, `IsSphericalTwoDistanceSet`, `IsSphericallyRepresentableWithRatio`, `IsSphericallyRepresentable`).
  - Distance and projection matrices (`schoenbergMatrix`, `onesVec`, `onesOrthSubmodule`, `allOnesMatrix`, `onesOrthProjMatrix`, `distMatrixB`, `pinRightMatrix`, `pinnedMatrixB'`, `shiftedMatrixBBar`, `spectralMatrixBBar`, `projectedAdjMatrix`).
  - Algebraic and positive-semidefinite conditions (`Cond1`–`Cond4`, `Cond3Prime`, `Cond1Bar`–`Cond5Bar`) and spectral invariants (`firstEigenvalue`, `secondEigenvalue`, `maxEigenvalue`, `eigenvalueMultiplicity`, `secondEigenvalueMultExclFirst`).
- [`Papers/arxiv-2211.12582/Representability.lean`](Papers/arxiv_2211_12582/Representability.lean) (Sections 2–3):
  - Congruence and scaling invariance of sphericity (`areCongruent_isSpherical`, `isSpherical_image_smul`).
  - **Lemma 2.2 (Schoenberg 1935)**: Euclidean embedding criterion (`schoenberg_embedding_iff`) and congruence uniqueness (`schoenberg_congruence_unique`).
  - **Proposition 3.1 & Corollary 3.2**: pinned-matrix and symmetric characterizations of representability (`pinnedMatrixB'_posSemidef_iff_cond1`, `isRepresentableWithRatio_iff_pinnedMatrixB'`, `isRepresentableWithRatio_iff_cond1_cond2`), nullspace decomposition (`ker_pinnedMatrixB'_eq`), and rank formula (`rank_pinnedMatrixB'_eq`).
  - **Theorem 2.1 (Einhorn–Schoenberg 1966)**: complete multipartite non-representability and unique ratio `k > 1` otherwise (`einhorn_schoenberg`).
  - **Lemmas 3.3 & 3.4**: spherical conditions `(3)` and `(4)` (`isSphericallyRepresentableWithRatio_iff_cond3_cond4`) and reduction from `(3)` to `(3')` (`detPencilPoly_eq_zero_iff_det_eq_zero_of_cond2Bar`, `cond3_iff_cond3Prime_of_cond2`).
- [`Papers/arxiv-2211.12582/SecondEigenvalue.lean`](Papers/arxiv_2211_12582/SecondEigenvalue.lean) (Section 4):
  - **Proposition 4.1**: shifted-matrix conditions $\overline{(1)}$–$\overline{(4)}$ (`isSphericallyRepresentableWithRatio_iff_condBar`).
  - **Lemma 4.2**: ratio identification $\frac{1}{k^2-1} = \lambda_2$ under $\overline{(1)}$, $\overline{(2)}$, and $\overline{(3)}$ (`shiftedMatrixBBar_eq_spectralMatrixBBar_of_cond1Bar_cond2Bar_cond3Bar`), plus `Fin 11` witness showing $\overline{(1)}$ cannot be omitted (`exists_cond2Bar_cond3Bar_not_distMatrixB_eq`).
  - **Corollary 4.3**: distance ratio formula $\sqrt{1/\lambda_2 + 1}$ and $\lambda_2 > 0$ (`distanceRatio_eq_of_isSphericallyRepresentableWithRatio`, `distanceRatio_eq_of_isSphericallyRepresentable`), and summary reduction (`isSphericallyRepresentable_iff_cond1Bar_cond4Bar`).
  - **Lemma 4.4, Corollary 4.5, & Lemma 4.6**: orthogonal $\lambda_2$-eigenvector (`exists_eigenvector_secondEigenvalue_mem_onesOrth`), eigenspace structure (`mem_onesOrthSubmodule_of_eigenvector_secondEigenvalue`, `exists_orthonormalBasis_eigenspace_secondEigenvalue`, `finrank_eigenspace_secondEigenvalue_inter_onesOrth`), implication $\overline{(1)} \implies \overline{(2)}, \overline{(3)}$ (`cond2Bar_and_cond3Bar_of_cond1Bar`), and $(3')$ under $\lambda_2 > 0$ (`cond3Prime_of_cond1Bar`) with $C_4$ witness (`exists_cond1Bar_not_cond3Prime`).
- [`Papers/arxiv-2211.12582/InterlacingBridge.lean`](Papers/arxiv_2211_12582/InterlacingBridge.lean) (Spectral compression & Section 6 helpers):
  - Isometric compression `projectedAdjReduced` of $P A_G P$ onto $\mathbf{1}^\perp$ (`onesOrthEucl`, `onesOrthIsoMatrix`, `charpoly_projectedAdjMatrix_eq`, `eigenvalueMultiplicity_projectedAdjMatrix_eq`, `maxEigenvalue_projectedAdjMatrix_eq`, `cond1Bar_spectralMatrixBBar_iff_maxEigenvalue_le`, `finrank_projectedNull_eq_eigenvalueMultiplicity`).
  - **Theorem 6.1 (Cauchy interlacing)**: single-step interlacing (`projectedAdjReduced_stepInterlaces_adjMatrix`, `projectedAdjReduced_eigenvalues₀_interlaces`).
  - Regular non-complete-multipartite graph positivity (`firstEigenvalue_eq_degree_of_isRegular`, `projectedAdjReduced_eigenvalues₀_eq_of_isRegular`, `secondEigenvalue_pos_of_isRegular_of_not_isCompleteMultipartite`).
- [`Papers/arxiv-2211.12582/PosSemidefReduction.lean`](Papers/arxiv_2211_12582/PosSemidefReduction.lean) (Section 5):
  - **Lemma 5.1**: subspace quadratic-form bound (`exists_bound_mul_sub_dotProduct_adjMatrix_ge_sq_dotProduct_onesVec`, `exists_bound_of_cond5Bar`).
  - **Lemmas 5.2 & 5.3**: unconditional matrix equivalence (`cond4Bar_spectralMatrixBBar_iff_cond1Bar_cond5Bar`, `cond5Bar_iff_mulVec_eq_zero_of_cond1Bar`), repaired spherical characterizations with `0 < secondEigenvalue G` (`isSphericallyRepresentable_iff_cond1Bar_cond5Bar`, `isSphericallyRepresentable_iff_cond1Bar_ker`), and explicit $K_4$ counterexample (`exists_cond1Bar_cond5Bar_ker_not_isSphericallyRepresentable`).
- [`Papers/arxiv-2211.12582/MainResults.lean`](Papers/arxiv_2211_12582/MainResults.lean) (Sections 1 & 6):
  - **Theorem 1.1**: verbatim spectral characterization (`isSphericallyRepresentable_iff_spectral`).
  - **Proposition 1.2**: lowest representable dimension via multiplicity of $\lambda_2$ (`isSphericallyRepresentable_dim_iff_of_isSphericallyRepresentable`).
  - **Theorem 6.1 (cutoff form) & Corollary 6.2**: repaired reduced-spectrum interlacing cutoff (`isSphericallyRepresentable_iff_interlacing_cutoff`, `lowestRepresentableDim_eq_of_interlacing_cutoff`) with $K_{2,2}$ witness (`exists_interlacing_cutoff_without_pos_not_isSphericallyRepresentable`), regular non-complete-multipartite theorem (`isSphericallyRepresentable_of_isRegular_of_not_isCompleteMultipartite`), and concrete witnesses ($C_5$, the non-regular square pyramid `squarePyramidGraph`, and $K_{2,2}$).
- [Formalization Notes](#formalization-notes): Two statement-level discrepancies identified in the source preprint together with Lean counterexamples and repaired statements.

## Scope & Verification

All definitions, lemmas, propositions, theorems, and corollaries in Sections 1–6 of `arXiv:2211.12582v2` (`main.tex` -> `paper.tex`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Notice:
- Two claims in Sections 5–6 omit the positivity hypothesis $\lambda_2(G) > 0$ needed as stated (see [Formalization Notes](#formalization-notes)) and are formalized in repaired form alongside compiling counterexamples; Theorem 1.1 itself holds verbatim without extra hypotheses.
- `isRepresentableWithRatio_iff_pinnedMatrixB'` assumes the paper's standing two-distance cardinality condition `n + 2 ≤ Fintype.card V` (ruling out degenerate `≤ n + 1`-vertex graphs realizing only a single nonzero distance); `isSphericallyRepresentable_iff_spectral` and `isSphericallyRepresentable_of_isRegular_of_not_isCompleteMultipartite` hold for all `d : ℕ`.
- Section 7 (`Computational Results`, `paper.tex:363–398`) presents computational enumeration tables up to $9$ vertices, random-sampling statistics, and an informal $\Theta(n^\omega)$ complexity note without mathematical theorems or proofs, and is outside the scope of this formalization.

## Formalization Notes

This section records two statement-level discrepancies found during formalization of Iliyas Noman and Yuan Yao, *Spectral Conditions for Spherical Two-Distance Sets* (`arXiv:2211.12582v2`, Discrete Mathematics, DOI `10.1016/j.disc.2025.114795`, `main.tex` -> `paper.tex`), each accompanied by a compiling Lean 4 counterexample and the repaired formal statement.

### 1. Lemmas 5.2 (`paper.tex:277–283`) and 5.3 (`paper.tex:314–316`) omit $\lambda_2(G) > 0$

- **Compiled statements**:
  - **Lemma 5.2**: "A graph $G$ on $d+2$ vertices is spherical if and only if $w^T \overline{B_G} w \ge 0$ for all vectors $w \in \mathbf{1}^\perp$ where $\overline{B_G} = \lambda_2 I - A_G$, and $\overline{(5)}$ $\mathbf{1}^T A_G w = 0$ for all vectors $w \in \mathbf{1}^\perp$ such that $w^T \overline{B_G} w = 0$."
  - **Lemma 5.3**: "Let $G$ be a graph on $d+2$ vertices. Then $G$ has a spherical representation if and only if condition $\overline{(1)}$ holds for $\overline{B_G} = \lambda_2 I - A_G$, and for every vector $w \in \mathbf{1}^\perp$ such that $w^T \overline{B_G} w = 0$ we have $\overline{B_G} w = 0$."
- **Discrepancy**: Both equivalences omit the positivity requirement $\lambda_2(G) > 0$ established in Corollary 4.3 (`paper.tex:199–201`), which is needed to recover a valid distance ratio $k = \sqrt{1/\lambda_2 + 1} > 1$ in the reverse implication. While the matrix equivalences `Cond4Bar (λ₂ I - A_G) ↔ Cond1Bar (λ₂ I - A_G) ∧ Cond5Bar G` and (under `Cond1Bar`) `Cond5Bar G ↔ (∀ w ∈ 1⊥, wᵀ (λ₂ I - A_G) w = 0 → (λ₂ I - A_G) w = 0)` hold unconditionally, spherical representability additionally requires $\lambda_2(G) > 0$.
- **Counterexample (`PosSemidefReduction.lean`: `exists_cond1Bar_cond5Bar_ker_not_isSphericallyRepresentable`)**:
  Take `V = Fin 4` ($d = 2$) and $G = K_4$. Here $\lambda_1 = 3$ and $\lambda_2(K_4) = -1 < 0$, so $(\lambda_2 I - A_{K_4})w = -w - (-w) = 0$ for every $w \in \mathbf{1}^\perp$. Hence $\overline{(1)}$, $\overline{(5)}$, and the nullspace condition all hold, yet $K_4$ is complete multipartite and therefore not representable (nor spherically representable) in $\mathbb{R}^2$.
- **Repaired formalizations**:
  `Papers.arxiv_2211_12582.isSphericallyRepresentable_iff_cond1Bar_cond5Bar` and `Papers.arxiv_2211_12582.isSphericallyRepresentable_iff_cond1Bar_ker` include `0 < secondEigenvalue G _`.

### 2. Section 6 reduced-spectrum interlacing cutoff (`paper.tex:350–351`) omits $\lambda_2(G) > 0$

- **Compiled statement**:
  "In our case, if the eigenvalues of $PA_GP$ are $\mu_1 \ge \mu_2 \ge \dots \ge \mu_{n-1}$, then $\lambda_1 \ge \mu_1 \ge \lambda_2 \ge \mu_2 \ge \dots \ge \lambda_k \ge \mu_k \ge \lambda_{k+1} \ge \dots \ge \lambda_n$. The condition of Theorem 1.1 is therefore equivalent to $\mu_1 = \lambda_2$ and $\mu_k < \lambda_k$, where $k$ is such that $\lambda_{k+1} < \lambda_k = \lambda_2$."
- **Discrepancy**: In Theorem 1.1 (`paper.tex:18–20`), $PA_GP$ is the full $n \times n$ matrix, whose spectrum includes the $0$ eigenvalue on $\mathbf{1}$ alongside $\mu_1 \ge \dots \ge \mu_{n-1}$ on $\mathbf{1}^\perp$; that extra $0$ makes Theorem 1.1 hold without adding $\lambda_2 > 0$. By contrast, the $(n-1)$-eigenvalue interlacing restatement in Section 6 drops the $0$ eigenvalue on $\mathbf{1}$ and consequently admits graphs with $\lambda_2 = 0$.
- **Counterexample (`MainResults.lean`: `cycleGraph_four_counterexample_witness`, `exists_interlacing_cutoff_without_pos_not_isSphericallyRepresentable`)**:
  Take `V = Fin 4` ($d = 2$) and $G = C_4 = K_{2,2}$ (`SimpleGraph.cycleGraph 4`), which has adjacency eigenvalues $(2, 0, 0, -2)$ and reduced projection eigenvalues $(0, 0, -2)$ on $\mathbf{1}^\perp$. Then $\lambda_2 = 0 = \mu_1$, and at cutoff $k = 3$ (1-indexed; `k = 2` in 0-indexed Lean), $\lambda_3 = 0 > -2 = \lambda_4$ and $\mu_3 = -2 < 0 = \lambda_3$. Yet $C_4$ is not spherically representable in $\mathbb{R}^2$, and Theorem 1.1 fails because the multiplicity of $0$ is $2$ in $A_{C_4} \setminus \{\lambda_1\}$ versus $3$ in the full matrix $P A_{C_4} P$.
- **Repaired formalization**:
  `Papers.arxiv_2211_12582.isSphericallyRepresentable_iff_interlacing_cutoff` includes `0 < secondEigenvalue G _`.
