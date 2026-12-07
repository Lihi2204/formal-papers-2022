# Formalization of *Nodal domain theorems of signed hypergraphs* (`arXiv:2207.02664v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, and corollaries of Lei Zhang and Yaoping Hou, *"Nodal domain theorems of signed hypergraphs"*, `arXiv:2207.02664v2` (`111.tex`), proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

This section records statement discrepancies identified while formalizing Lei Zhang and Yaoping Hou, *"Nodal domain theorems of signed hypergraphs"*, `arXiv:2207.02664v2` (`111.tex`). Numbering below follows the compiled LaTeX counters, with parenthetical TeX source labels where the `.tex` label strings differ from the compiled numbers. Each item is paired with a compiling counterexample theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2207_02664.SignedHypergraph`, together with the sharp repaired theorem formalized in this repository.

### 1. Remark 2.13 (`111.tex:150-159`): Jost–Mulas Laplacian vs. $I - D^{-1} A$

- **Source statement**: Remark 2.13 asserts that the Jost–Mulas normalized Laplacian $L$ of Definition 2.6 (`111.tex:137-148`) can be rewritten in matrix form as $L = I - D^{-1} A$, where $A$ is the signed adjacency matrix of Definition 2.4 (`111.tex:113-119`).
- **Discrepancy**: For a hyperedge $e$ of cardinality $|e| \ge 3$ with all incidences `+1`, Definition 2.6 contributes positive off-diagonal entries $+1/\deg(i)$ for $i \neq j$ in $e$, whereas $I - D^{-1} A$ has off-diagonal entries $-\mathrm{sgn}(e)/\deg(i) = (-1)^{|e|}/\deg(i)$ (negative when $|e| = 3$).
- **Counterexample**: On `singleThreeEdgePos` (`{0, 1, 2}` with all incidences `+1`), `jostMulasLaplacian 0 1 = 1` whereas `normLaplacian 0 1 = -1` (`Papers.arxiv_2207_02664.SignedHypergraph.singleThreeEdgePos_jostMulas_ne_normLaplacian`).
- **Scope & repair**: On `2`-uniform signed hypergraphs (signed graphs) with positive vertex degrees, both operators coincide (`Papers.arxiv_2207_02664.SignedHypergraph.jostMulasLaplacian_eq_normLaplacian_of_twoUniform`). The equations and arguments in Section 4 (`111.tex:381-610`) use $L = I - D^{-1} A$ (`normLaplacian`).

### 2. Proposition 3.6 (TeX label `3.8`) and Corollary 3.7 (TeX label `3.9`) (`111.tex:343-376`): Weak Nodal Domains in Rank $\ge 3$

- **Source statement**: Proposition 3.6 (TeX label `3.8`) asserts that $D_1 \cap D_2 \cap D_3 = \emptyset$ for any three distinct weak nodal domains of a nonzero function $f$, and Corollary 3.7 (TeX label `3.9`) asserts that for a zero vertex $x \in D \cap D'$ ($D \neq D'$), $B(x) \subseteq D \cup D'$ and $S_1(x) \subseteq D \cup D'$.
- **Discrepancy**: Under the Section 2 definition of hypergraph paths (distinct vertices and distinct edges, formalized as `SimpleZeroPath`), a zero-interior path cannot reuse a single hyperedge of size $\ge 3$ to link two distinct nonzero vertices inside that edge via an interior zero. As a result, a hyperedge of size $\ge 3$ can place a zero vertex into three or more distinct weak nodal domains.
- **Counterexamples**:
  - Rank `3` (`rank3TripleCounterexample` on `Fin 4` with `{0, 1, 2}` signed `-1`, `{0, 3}` signed `+1`, and `f = ![0, 1, 1, 1]`): `Papers.arxiv_2207_02664.SignedHypergraph.weakDomain_triple_inter_nonempty_rank3` and `Papers.arxiv_2207_02664.SignedHypergraph.adjSet_not_subset_union_rank3`.
  - Rank `4` (`rank4TripleCounterexample` on `Fin 4` with `{0, 1, 2, 3}` signed `-1` and `f = ![0, 1, 1, 1]`): `Papers.arxiv_2207_02664.SignedHypergraph.weakDomain_triple_inter_nonempty_rank4`.
- **Repair**: Both Proposition 3.6 (TeX label `3.8`) and Corollary 3.7 (TeX label `3.9`) hold for all `2`-uniform signed hypergraphs (`Papers.arxiv_2207_02664.SignedHypergraph.weakDomain_triple_inter_empty`, `Papers.arxiv_2207_02664.SignedHypergraph.zeroNeighborBall_subset_union`, `Papers.arxiv_2207_02664.SignedHypergraph.adjSet_subset_union`).

### 3. Theorem 4.1 (`111.tex:381-388`): Laplacian Operator Dependence in Higher Rank

- **Source statement**: Theorem 4.1 states $\mathfrak{S}(f_k) \le k + r - 1$ and $\mathfrak{W}(f_k) \le k + c - 1$ (and $\mathfrak{W}(f_k) \le k$ when connected) for the normalized Laplacian $L$.
- **Note & Counterexample**: Under $L = I - D^{-1} A$ (`normLaplacian`), all inequalities in Theorem 4.1 hold unconditionally across arbitrary finite simple signed hypergraphs with positive vertex degrees (`Papers.arxiv_2207_02664.SignedHypergraph.strongDomainCount_le_add_mult`, `weakDomainCount_le_add_componentCount`, `weakDomainCount_le_of_isConnected`), without requiring Proposition 3.6 (TeX label `3.8`) or Corollary 3.7 (TeX label `3.9`) (via the direct boundary-zero chain proof of Lemma 4.4 in `UniqueContinuation.lean`). For the Jost–Mulas operator `jostMulasLaplacian` of Definition 2.6, however, the weak nodal bound fails on `singleThreeEdgePos` at eigenvalue `0` (`k = 0`, `f = ![1, -1, 0]`, giving `2 > 1` weak nodal domains: `Papers.arxiv_2207_02664.SignedHypergraph.singleThreeEdgePos_jostMulas_weakDomainCount_gt`).

### 4. Lemma 4.2 and Corollary 4.3 (`111.tex:392-443`): Factor of $1/2$ in the Duval–Reiner Identity

- **Source statement**: Lemma 4.2 writes $\langle fg, L(fg) \rangle = \langle fg, fLg \rangle + \sum_{x, y \in e \in E} \deg(x)(-L_{xy}) g(x) g(y) (f(x) - f(y))^2$, and Corollary 4.3 uses the same unhalved sum.
- **Discrepancy**: When summed over ordered pairs $(x, y)$, each unordered edge pair contributes twice, omitting a factor of $1/2$.
- **Counterexample**: On a single positive `2`-edge `{0, 1}` with `f = ![1, 0]` and `g = ![1, 1]`, the quadratic difference equals `1` while the unhalved sum equals `2` (`Papers.arxiv_2207_02664.SignedHypergraph.weightedInner_mul_normLaplacian_mul_unhalved_counterexample`).
- **Repair**: Formalized with the exact `1/2` factor (`Papers.arxiv_2207_02664.SignedHypergraph.weightedInner_mul_normLaplacian_mul_eq`, `weightedInner_mul_normLaplacian_mul_eq_sum_edges`, `weightedInner_diag_normLaplacian_sub_smul`).

### 5. Proposition 5.3(ii) (`111.tex:647-656`) and Remark after Lemma 5.15 (TeX label `5.12`, `111.tex:867`)

- **Source statement**: Proposition 5.3(ii) claims $l(H') = l(H) + \sum_{y \in Y} d_y$ for the subhypergraph $H'$ induced on $V \setminus Y$, where $Y$ is a set of tree-like vertices; the Remark after Lemma 5.15 (TeX label `5.12`) repeats this identity.
- **Discrepancy**: In the proof (`111.tex:653`), deleting $y \in Y$ also removes its $d_y$ incident edges, reducing the edge-cardinality sum rather than keeping $\sum_{e \in E} (|e| - 1)$ unchanged; for `2`-uniform hypergraphs, this $-d_y$ cancels the $+d_y$ term from $c(H \setminus \{y\}) = c(H) + d_y - 1$ and $|V \setminus \{y\}| = |V| - 1$.
- **Counterexample**: On the `3`-vertex path $P_3$ (`{0, 1}, {1, 2}`) with tree-like vertex $y = 1$ ($d_1 = 2$, $l(P_3) = 0$), both the induced subhypergraph on $\{0, 2\}$ and edge deletion give cyclomatic number $0 \neq 0 + 2$ (`Papers.arxiv_2207_02664.SignedHypergraph.cyclomaticNum_induceCompl_counterexample`).
- **Repair**: On `2`-uniform signed hypergraphs, removing tree-like vertices preserves the cyclomatic number, giving $l(H[V \setminus Y]) = l(H)$ (`Papers.arxiv_2207_02664.SignedHypergraph.twoUniform_deleteVertexEdges_cyclomaticNum_eq`, `twoUniform_induceSub_erase_cyclomaticNum_eq`, `twoUniform_induceSub_sdiff_cyclomaticNum_eq`, `twoUniform_induceSub_cyclomaticNum_eq_of_isTreeLikeVertex_compl`).

### 6. Lemma 5.9 (TeX label `5.7`, `111.tex:710-725`): Non-Orthogonality Hypothesis $a^T u \neq 0$

- **Source statement**: Lemma 5.9 (TeX label `5.7`) assumes $B u = 0$ and $a^T \neq 0$ (without assuming $a^T u \neq 0$) and concludes $p_A = p_B + 1$ for $A = \begin{pmatrix} B & a \\ a^T & b \end{pmatrix}$.
- **Discrepancy**: When $a$ is orthogonal to the null vector $u$, bordering need not increase the positive index of inertia.
- **Counterexample**: Taking $B = \mathrm{diag}(0, 1)$, $u = (1, 0)^T \neq 0$, $a = (0, 1)^T \neq 0$, and $b = 0$ yields $p_A = 1 = p_B \neq p_B + 1$ (`Papers.arxiv_2207_02664.SignedHypergraph.fiedler_partitioned_inertia_counterexample`).
- **Repair**: Formalized with the explicit hypothesis `u ⬝ᵥ a ≠ 0` (`Papers.arxiv_2207_02664.SignedHypergraph.fiedler_partitioned_inertia`), which is satisfied in Lemma 5.15 (TeX label `5.12`) via the nonzero neighbor of a vertex in $\mathcal{F}^c$.

### 7. Lemma 5.11 (TeX label `5.9`, `111.tex:739-744`): Weak Vertex Deletion vs. Principal Submatrix Interlacing

- **Source statement**: Lemma 5.11 (TeX label `5.9`) states eigenvalue interlacing $\lambda_k(\Gamma) \le \lambda_k(\hat{\Gamma}) \le \lambda_{k+r}(\Gamma)$ when $\hat{\Gamma}$ is obtained from $\Gamma$ by weak-deleting $r$ vertices as defined in Definition 5.5 (`111.tex:677-685`).
- **Discrepancy**: Weak-deleting a vertex from a hyperedge of size $\ge 3$ alters $|e|$ and hence changes $(-1)^{|e|-1}$ in `edgeSign e`, so the resulting operator need not interlace that of $\Gamma$.
- **Counterexample**: On `Fin 4` with hyperedges `{0, 1, 2}` (`sgn = +1`), `{1, 3}` (`sgn = +1`), and `{2, 3}` (`sgn = +1`), weak-deleting vertex `0` preserves vertex degrees on `{1, 2, 3}` while reversing the sign of `{1, 2}` to `-1`, yielding $\lambda_1(\hat{\Gamma}) = 1/2 < 1 = \lambda_1(\Gamma)$ (`Papers.arxiv_2207_02664.SignedHypergraph.weakDelete_interlace_counterexample`).
- **Repair**: The proof of Theorem 5.8 (TeX label `5.6`) in Section 5 restricts the symmetrized normalized Laplacian to a principal submatrix on $V \setminus \mathcal{F}$, where Cauchy interlacing holds unconditionally across all ranks (`Papers.arxiv_2207_02664.SignedHypergraph.eigenvalues_submatrix_interlace`).

### 8. Lemma 5.12 (TeX label `5.10`), Lemma 5.13 (TeX label `3.5`), Lemma 5.14 (TeX label `5.11`), Lemma 5.15 (TeX label `5.12`), and Theorem 5.8 (TeX label `5.6`) (`111.tex:697-707, 746-951`): `2`-Uniformity Hypothesis

- **Source statement**: Section 5 states Lemma 5.12 (TeX label `5.10`), Lemma 5.13 (TeX label `3.5`), Lemma 5.14 (TeX label `5.11`), Lemma 5.15 (TeX label `5.12`), and Theorem 5.8 (TeX label `5.6`) for general signed hypergraphs without a `2`-uniformity assumption.
- **Discrepancy**: For hyperedges of cardinality $\ge 3$, an edge contributes $|e| - 1 \ge 2$ to the cyclomatic sum even though each pair-difference $(x_i - x_j)^2$ has rank $1$, and an edge can have two vertices in the same strong nodal domain while failing the full-edge strong-subhypergraph condition on a third vertex.
- **Counterexamples** (all on `singleThreeEdgePos`, `{0, 1, 2}` signed `+1`):
  - **Lemma 5.12 (TeX label `5.10`)**: $B(x) = (x_0 - x_1)^2$ has $p_B = 1$, $l(H) = 0$, and $\sum_{e \in H'} (|e| - 1) = 2 > 1 = p_B + l(H)$ (`Papers.arxiv_2207_02664.SignedHypergraph.quadratic_inertia_rank3_counterexample`).
  - **Lemma 5.13 (TeX label `3.5`)**: `f = ![1, 1, -1]` has `0` zeros and $S(f) = 2$, while `supportStrongSubhypergraph f` has no edges, giving $|V| - z - \sum (|e| - 1) = 3 \neq 2$ (`Papers.arxiv_2207_02664.SignedHypergraph.strongDomainCount_lemma35_rank3_counterexample`).
  - **Lemma 5.14 (TeX label `5.11`), Lemma 5.15 (TeX label `5.12`), and Theorem 5.8 (TeX label `5.6`)**: For eigenvalue $\lambda_1 = \lambda_2 = 2$ (0-based `k = 1`, `r = 2`, corresponding to 1-based $k = 2$, $r = 2$), the nowhere-zero eigenfunction `f = ![1, 1, -2]` gives $S(f) = 2 < 3 = (1 + 2) - l' + l_+ - |\mathcal{F}|$ (`Papers.arxiv_2207_02664.SignedHypergraph.strongLowerBound_rank3_counterexample`).
- **Repair**: Under the `2`-uniformity assumption (`∀ e ∈ Γ.edges, e.card = 2`), all five results hold and are formalized in full (`twoUniform_quadratic_inertia_bounds`, `twoUniform_strongDomainCount_eq_card_sub_zeros_sub_sum`, `twoUniform_strongDomainCount_ge_of_ne_zero`, `twoUniform_strongDomainCount_ge_of_zeros_subset_fiedlerComplement`, `twoUniform_strongDomainCount_ge_cyclomaticNum_of_fiedlerCompl`, and `twoUniform_strongDomainCount_ge`), together with exact equality witnesses on `C₄`, `P₃`, and `K_{1,3}` (`strongLowerBound_C4_sharpness_witness`, `strongLowerBound_P3_sharpness_witness`, `strongLowerBound_star3_sharpness_witness`).

## Source & Attribution

- **Title**: *Nodal domain theorem of signed hypergraphs*
- **Author(s)**: Lei Zhang, Yaoping Hou
- **Copyright**: Copyright © 2022 Lei Zhang, Yaoping Hou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.02664 (`arXiv:2207.02664`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: The compiled LaTeX title in `111.tex` is *"Nodal domain theorems of signed hypergraphs"*.)*

## Scope and Statement Notes

- **Standard Lean axioms only**: Every declaration in `Papers.arxiv_2207_02664` is verified solely under `propext`, `Classical.choice`, and `Quot.sound`.
- **Canonical carriers**: `SignedHypergraph V` embeds canonically into Mathlib's `Hypergraph V` (`toHypergraph`) and reuses `PaperLib.Combinatorics.Hypergraph`, `PaperLib.Combinatorics.SimpleGraph.CycleSpace`, `PaperLib.Analysis.Matrix.Interlacing`, and `TauCeti` inner-product/matrix spectral foundations.
- **Unconditional vs. `2`-uniform scope and repaired statements**:
  - Theorem 2.7 (TeX label `2.9`), Proposition 3.5 (TeX label `3.7`), Lemma 4.2 (with the restored `1/2` factor), Corollary 4.3, Lemma 4.4, Theorem 4.1 (for `normLaplacian = I - D⁻¹ A`), Proposition 5.3(i), Proposition 5.7 (Berge's supertree characterization), Lemma 5.9 (TeX label `5.7`, with `u ⬝ᵥ a ≠ 0`), Lemma 5.10 (TeX label `5.8`), and principal-submatrix Cauchy interlacing (Lemma 5.11, TeX label `5.9`) hold unconditionally for arbitrary finite simple signed hypergraphs.
  - Remark 2.13 (`jostMulasLaplacian = normLaplacian`), Proposition 3.6 (TeX label `3.8`), Corollary 3.7 (TeX label `3.9`), the sharp repair $l(H[V \setminus Y]) = l(H)$ of Proposition 5.3(ii), Lemma 5.12 (TeX label `5.10`, generalized to any spanning subhypergraph), Lemma 5.13 (TeX label `3.5`), Lemma 5.14 (TeX label `5.11`), Lemma 5.15 (TeX label `5.12`), and Theorem 5.8 (TeX label `5.6`) require `2`-uniformity (`∀ e ∈ Γ.edges, e.card = 2`); explicit counterexamples on rank-`3`/rank-`4` hypergraphs are proved in Lean and documented in [Formalization Notes](#formalization-notes).
- **Illustrative numerical examples**: Examples 1 and 2 (`111.tex:235-326, 955-966`) refer to Figure 1 (`1.eps` / `1.eps.png`, a `9`-vertex signed hypergraph with positive `3`-edges `{1,2,3}, {3,4,5}, {1,5,6}` and negative `2`-edges `{1,7}, {5,8}, {3,9}`) and present floating-point numerical eigenpairs (`\approx`) alongside display typos (`L_{5,1} = L_{5,3} = 0` instead of `-1/3` at `111.tex:243`, and `l = l_+ = 3` instead of `9 - 9 + 1 = 1` at `111.tex:965`). Exact sharpness and joint satisfiability of Lemma 5.14 (TeX label `5.11`), Lemma 5.15 (TeX label `5.12`), and Theorem 5.8 (TeX label `5.6`) are formally verified on `C₄`, `P₃`, and `K_{1,3}` in `StrongLowerBoundWitnesses.lean`.

## Module Map

- [`Papers/arxiv_2207_02664.lean`](Papers/arxiv_2207_02664/): Root module exporting all paper modules.
- [`SignedHypergraph.lean`](Papers/arxiv_2207_02664/SignedHypergraph.lean): Signed hypergraphs (`SignedHypergraph V`), Mathlib `Hypergraph` bridge, edge signs, degrees, induced subhypergraphs, weak vertex deletion (Definitions 2.1–2.5, 5.5), `normLaplacian = I - D⁻¹ A`, `jostMulasLaplacian` (Definition 2.6, Remark 2.13 + rank-`3` counterexample), and eigenbasis/Courant–Fischer bounds (Theorem 2.7, TeX label `2.9`).
- [`CourantFischer.lean`](Papers/arxiv_2207_02664/CourantFischer.lean): Full subspace min–max/max–min, orthogonal-complement, and global Rayleigh extremum statements of Theorem 2.7 (TeX label `2.9`).
- [`NodalDomains.lean`](Papers/arxiv_2207_02664/NodalDomains.lean): Strong/weak nodal paths and domains (Definitions 3.1–3.4), unconditional Proposition 3.5 (TeX label `3.7`), and `2`-uniform Proposition 3.6 (TeX label `3.8`) & Corollary 3.7 (TeX label `3.9`) with rank-`3`/rank-`4` counterexamples.
- [`DuvalReiner.lean`](Papers/arxiv_2207_02664/DuvalReiner.lean): Duval–Reiner quadratic form identity (Lemma 4.2 with `1/2` factor + counterexample) and Corollary 4.3.
- [`UniqueContinuation.lean`](Papers/arxiv_2207_02664/UniqueContinuation.lean): Unconditional discrete unique continuation across weak nodal domains (Lemma 4.4).
- [`NodalTheorems.lean`](Papers/arxiv_2207_02664/NodalTheorems.lean): Courant strong and weak nodal domain upper bounds for `normLaplacian` (Theorem 4.1) and rank-`3` counterexample for `jostMulasLaplacian`.
- [`HypergraphCyclomatic.lean`](Papers/arxiv_2207_02664/HypergraphCyclomatic.lean): Cyclomatic numbers $l(H)$ and $l_+(H, \sigma, f)$ (Definition 5.1), tree-like vertices (Definition 5.2), Proposition 5.3(i), `P₃` counterexample to Proposition 5.3(ii), Fiedler zero sets (Definition 5.4), supertrees (Definition 5.6) and Berge's supertree characterization (Proposition 5.7), and Lemma 5.10 (TeX label `5.8`).
- [`InducedHypergraph.lean`](Papers/arxiv_2207_02664/InducedHypergraph.lean): Induced, strict, and edge-restricted subhypergraphs and the sharp `2`-uniform repair $l(H[V \setminus Y]) = l(H)$ of Proposition 5.3(ii).
- [`LowerBound.lean`](Papers/arxiv_2207_02664/LowerBound.lean): Hermitian inertia indices, Sylvester's law of inertia, repaired Lemma 5.9 (TeX label `5.7`, + counterexample), and principal-submatrix Cauchy interlacing (Lemma 5.11, TeX label `5.9`, + weak-deletion counterexample).
- [`SpanningHyperforest.lean`](Papers/arxiv_2207_02664/SpanningHyperforest.lean): Tree-likeness in acyclic hypergraphs, `2`-uniform spanning hyperforest existence, and `2`-uniform Lemma 5.13 (TeX label `3.5`, + rank-`3` counterexample).
- [`QuadraticInertia.lean`](Papers/arxiv_2207_02664/QuadraticInertia.lean): Hyperforest edge-difference linear independence and `2`-uniform Lemma 5.12 (TeX label `5.10`, + rank-`3` counterexample).
- [`SupportInertia.lean`](Papers/arxiv_2207_02664/SupportInertia.lean): Shifted Hermitian inertia, Cauchy interlacing inertia count, and quadratic-form bridge on the nonzero support $\Omega = \{v \mid f(v) \neq 0\}$.
- [`StrongLowerBound.lean`](Papers/arxiv_2207_02664/StrongLowerBound.lean): Fiedler zero-complement elimination and `2`-uniform Theorem 5.8 (TeX label `5.6`), Lemma 5.15 (TeX label `5.12`), and Lemma 5.14 (TeX label `5.11`).
- [`StrongLowerBoundWitnesses.lean`](Papers/arxiv_2207_02664/StrongLowerBoundWitnesses.lean): Rank-`3` counterexample (`singleThreeEdgePos`) and exact sharpness witnesses (`C₄`, `P₃`, `K_{1,3}`) for Theorem 5.8 (TeX label `5.6`) and Lemmas 5.14–5.15 (TeX labels `5.11`–`5.12`).
