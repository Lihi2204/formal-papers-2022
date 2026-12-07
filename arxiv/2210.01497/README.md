# On the Distance Spectrum and Distance-Based Topological Indices of Central Vertex-Edge Join of Three Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the preprint:

> Haritha T and Chithra A. V., *On the distance spectrum and distance-based topological indices of central vertex-edge join of three graphs*, `arXiv:2210.01497v1` (2022-10-04).

All definitions, lemmas, theorems, examples, and statement-discrepancy repairs from the compiled LaTeX source (`main.tex`, `arXiv:2210.01497v1`) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported megatheorems, and zero open-conjecture hypotheses.

## Formalization Notes

The notes below record statement boundary conditions and formalization notes encountered when formalizing Haritha T and Chithra A. V., *On the distance spectrum and distance-based topological indices of central vertex-edge join of three graphs*, `arXiv:2210.01497v1` (2022-10-04, `main.tex`).

Throughout Section 1 (`main.tex`, line 102), all graphs considered in the paper are simple, connected, and undirected. All counterexamples below are constructed on finite, connected, simple graphs satisfying every standing and local assumption of the corresponding theorem in `arXiv:2210.01497v1`.

---

### 1. Section 2, Lemma 2.1 (`main.tex`, lines 195–204): Degree Lower Bound $k \ge 2$ for Multiplicity $m - n$

#### Compiled source statement (`arXiv:2210.01497v1`)

Lemma 2.1 (citing Cvetković, Doob, and Sachs, *Spectra of Graphs*, 3rd ed., 1995) states that for a $k$-regular graph $G_n$ of order $n$ and size $m$ with adjacency eigenvalues $\{\theta_1, \theta_2, \ldots, \theta_n\}$,

$$\mathrm{Spec}(L(G_n)) = \begin{pmatrix} 2k - 2 & \theta_2 + k - 2 & \dots & \theta_n + k - 2 & -2 \\ 1 & 1 & \dots & 1 & m - n \end{pmatrix}.$$

#### Note

By the handshaking lemma $2m = nk$, the nonnegativity $m - n \ge 0$ holds for nonempty $k$-regular graphs when $k \ge 2$, whereas for $k = 1$ (specifically $G_2 = K_2$, which is simple, connected, and $1$-regular) one has $n = 2$ and $m = 1$, so $m - n = -1 < 0$. The line graph $L(K_2) \cong K_1$ has order $1$ and single adjacency eigenvalue $0 = 2k - 2$, while $\theta_2 + k - 2 = -1 + 1 - 2 = -2$ does not appear as an eigenvalue of $L(K_2)$ (its $(X + 2)$ factor cancels against $(X + 2)^{m - n} = (X + 2)^{-1}$).

#### Counterexample and amended statements

- **Counterexample (`Papers/arxiv-2210.01497/LineGraphSpectrum.lean`)**:
  - `Papers.arxiv_2210_01497.card_edgeSet_top_fin_two_lt_card_verts` proves $|E(K_2)| = 1 < 2 = |V(K_2)|$ on `K₂ = (⊤ : SimpleGraph (Fin 2))`.
  - `Papers.arxiv_2210_01497.charpoly_lineGraph_top_fin_two` proves that the real adjacency characteristic polynomial of `K₂.lineGraph` is `X` (root `{0}`, so `-2` has multiplicity `0`).
- **Amended statements (`Papers/arxiv-2210.01497/LineGraphSpectrum.lean`)**:
  - `Papers.arxiv_2210_01497.charpoly_lineGraph_mul_X_add_two_pow` establishes the polynomial identity $(X + 2)^n \chi_{A(L(G))}(X) = (X + 2)^m \chi_{A(G)}(X - k + 2)$ unconditionally for every $k \in \mathbb{N}$.
  - `Papers.arxiv_2210_01497.charpoly_lineGraph_of_isRegularOfDegree` and `Papers.arxiv_2210_01497.roots_charpoly_lineGraph_of_isRegularOfDegree` establish the exact characteristic polynomial and eigenvalue multiset of $L(G)$ with explicit hypothesis `2 ≤ k` (and `[Nonempty V]`), while `Papers.arxiv_2210_01497.lineGraph_adjMatrix_mulVec_neg_two_iff` proves the $-2$-eigenvector kernel equivalence $A(L(G)) v = -2 v \iff Q(G) v = 0$ without degree restriction.

---

### 2. Section 2, Theorem 2.2 (`main.tex`, lines 205–215): Degree Lower Bound $k_1 \ge 2$ for $-2$-Multiplicity $m_1 - n_1$

#### Compiled source statement (`arXiv:2210.01497v1`)

Theorem 2.2 states that for $k_i$-regular graphs $G_{n_i}$ ($i = 1, 2, 3$) of order $n_i$ and size $m_i$ with $G_{n_1}$ triangle-free, the distance eigenvalues of $G_{n_1}^C \triangleright (G_{n_2}^V \cup G_{n_3}^E)$ consist of:
- (i) $\frac{-3 + \theta_{1j} \pm \sqrt{(\theta_{1j} + 1)^2 + 4(\theta_{1j} + k_1)}}{2}$ for $j = 2, \ldots, n_1$;
- (ii) $-2$ with multiplicity $m_1 - n_1$;
- (iii) $-\theta_{ij} - 2$ for $i = 2, 3$ and $j = 2, \ldots, n_i$;
- (iv) the $4$ eigenvalues of the equitable quotient matrix $M$.

#### Note

When $k_1 = 1$, the unique connected $1$-regular triangle-free graph is $G_1 = K_2$ ($n_1 = 2$, $m_1 = 1$, $\theta_{11} = 1$, $\theta_{12} = -1$). Substituting $k_1 = 1$ and $\theta_{12} = -1$ into item (i) gives

$$\frac{-3 + (-1) \pm \sqrt{(-1 + 1)^2 + 4(-1 + 1)}}{2} = -2 \quad \text{(with multiplicity } 2\text{)},$$

whereas $m_1 - n_1 = -1$ in item (ii). In the proof (`main.tex`, lines 225–252), for the non-leading eigenvector $U = (1, -1)^T$ of $A(K_2)$ one has $Q(K_2)^T U = 0$, so the two block vectors $\phi_1 = [t U, Q(K_2)^T U, 0, 0]^T$ at $t_1 = t_2 = 0$ vanish identically rather than spanning a $2$-dimensional $-2$-eigenspace. For $G_1 = G_2 = G_3 = K_2$, the $7$-vertex graph $K_2^C \triangleright (K_2^V \cup K_2^E)$ has distance characteristic polynomial $\chi_M(X)(X + 2)(X + 1)^2$ with $\chi_M(-2) = -90 \neq 0$, so $-2$ has algebraic multiplicity $1$ rather than $2$.

#### Counterexample and amended statements

- **Counterexample (`Papers/arxiv-2210.01497/DistanceSpectrum.lean`)**:
  - `Papers.arxiv_2210_01497.counterexample_centralVertexEdgeJoin_top_fin_two` proves on `K₂ = (⊤ : SimpleGraph (Fin 2))` that $K_2$ is connected, $1$-regular, and triangle-free (`CliqueFree 3`), $|E(K_2)| < |V(K_2)|$, both roots in item (i) at $\theta_{12} = -1$ equal $-2$ (`cveQuadPlusRoot 1 (-1) = -2` and `cveQuadMinusRoot 1 (-1) = -2`), and yet `-2` has multiplicity `1` in `((centralVertexEdgeJoin K₂ K₂ K₂).distanceMatrix ℝ).charpoly.roots`.
- **Amended statements (`Papers/arxiv-2210.01497/DistanceSpectrum.lean`)**:
  - `Papers.arxiv_2210_01497.charpoly_distanceMatrix_centralVertexEdgeJoin_mul_X_add_two_pow` proves the cleared polynomial identity multiplying both sides by $(X + 2)^{n_1 - 1}$ for all $k_1 \ge 1$ (which also suffices to prove Theorem 2.3 in `Equienergetic.lean` for all $k_1 \ge 1$, including $k_1 = 1$).
  - `Papers.arxiv_2210_01497.charpoly_distanceMatrix_centralVertexEdgeJoin_of_two_le` and `Papers.arxiv_2210_01497.roots_charpoly_distanceMatrix_centralVertexEdgeJoin_of_two_le` prove the exact characteristic polynomial and distance-eigenvalue multiset under the sharp bound `2 ≤ k₁`.

---

### 3. Section 3, Equation (11) and Theorems 3.2–3.5 (`main.tex`, lines 300–303 and 334–457): Non-Triangle-Free vs. Triangle-Covered Base Graphs

#### Compiled source statement (`arXiv:2210.01497v1`)

In Section 3, Equation (11) states:

> Case 2. If $G_{n_1}$ is a graph which is not triangle free, then $\mathrm{ec}_{\mathcal{G}}(v) = 3$, for every vertex $v \in V(\mathcal{G})$.

Theorems 3.2, 3.3, 3.4, and 3.5 then evaluate the eight eccentricity-based indices $\xi^c(\mathcal{G})$, $\xi^{ce}(\mathcal{G})$, $\tau(\mathcal{G})$, $\mathrm{aveg}(\mathcal{G})$, $M_1(\mathcal{G})$, $M_2(\mathcal{G})$, $GA_4(\mathcal{G})$, and $ABC_5(\mathcal{G})$ in two cases: `"if G_{n_1} is triangle-free"` (using Equation (10)) and `"otherwise"` (substituting $\mathrm{ec}_{\mathcal{G}}(v) = 3$ for every $v \in V(\mathcal{G})$ from Equation (11)).

#### Note

Let $\mathcal{G} = G_1^C \triangleright (G_2^V \cup G_3^E)$ with $V_1, V_2, V_3$ nonempty and $G_1$ having no isolated vertices (in particular, when $G_1, G_2, G_3$ are connected and $|V_1| \ge 2$). Direct calculation of the block distances in $\mathcal{G}$ (`CentralJoin.lean`) shows:
- Every vertex $v \in V(G_2)$ and $w \in V(G_3)$ always has eccentricity $3$ (`toNat_eccent_centralVertexEdgeJoin_inr_inl`, `toNat_eccent_centralVertexEdgeJoin_inr_inr`).
- An original vertex $u \in V(G_1)$ has distance at most $2$ to all vertices in $V(G_1)$, $V(G_2)$, and $V(G_3)$, and has distance $3$ to a subdivision vertex $e = \{x, y\} \in I(G_1)$ if and only if $u \notin e$ and $G_1.\mathrm{Adj}\;u\;x \land G_1.\mathrm{Adj}\;u\;y$, i.e., $\{u, x, y\}$ induces a triangle in $G_1$ (`dist_centralVertexEdgeJoin_inl_inl_inl_inr`). Consequently, $\mathrm{ec}_{\mathcal{G}}(u) = 3$ if and only if **$u$ itself is a vertex of a triangle in $G_1$** (`toNat_eccent_centralVertexEdgeJoin_inl_inl`); otherwise $\mathrm{ec}_{\mathcal{G}}(u) = 2$.
- Symmetrically, a subdivision vertex $e = \{x, y\} \in I(G_1)$ has distance at most $2$ to all of $I(G_1)$, $V(G_2)$, and $V(G_3)$, and reaches distance $3$ to some $u \in V(G_1)$ if and only if **$e$ is an edge of a triangle $\{u, x, y\}$ in $G_1$** (`toNat_eccent_centralVertexEdgeJoin_inl_inr`); otherwise $\mathrm{ec}_{\mathcal{G}}(e) = 2$.

Therefore, $\mathrm{ec}_{\mathcal{G}}(v) = 3$ holds for *every* $v \in V(\mathcal{G})$ if and only if **every vertex and every edge of $G_1$ lies in a triangle of $G_1$** (`Papers.arxiv_2210_01497.IsTriangleCovered G₁`, proved as an exact equivalence in `Papers.arxiv_2210_01497.forall_toNat_eccent_centralVertexEdgeJoin_eq_three_iff`). When $G_1$ contains a triangle together with a pendant vertex/edge outside every triangle—for instance, the connected $4$-vertex, $4$-edge paw graph (`Papers.arxiv_2210_01497.triangleLeafGraph`, consisting of triangle $\{0, 1, 2\}$ plus pendant edge $\{2, 3\}$)—$G_1$ is not triangle-free, yet vertex $3 \in V(G_1)$ and subdivision vertex $\{2, 3\} \in I(G_1)$ have eccentricity $2$ rather than $3$ in $\mathcal{G}$, and all eight `"otherwise"` formulas in Theorems 3.2–3.5 evaluate to values strictly different from the actual topological indices of $\mathcal{G}$.

#### Counterexample and amended statements

- **Counterexample (`Papers/arxiv-2210.01497/TopologicalIndices.lean`)**:
  - `Papers.arxiv_2210_01497.triangleLeafGraph_centralVertexEdgeJoin_erratum_counterexample` sets `G₁ = Papers.arxiv_2210_01497.triangleLeafGraph` on `Fin 4` and `G₂ = G₃ = K₂` on `Fin 2`, proves that `G₁`, `K₂`, and `H = centralVertexEdgeJoin G₁ K₂ K₂` are all connected and `¬G₁.CliqueFree 3`, proves `(H.eccent (.inl (.inl 3))).toNat = 2 ≠ 3` and `(H.eccent (.inl (.inr ⟨s(2, 3), _⟩))).toNat = 2 ≠ 3`, and proves that all eight `"otherwise"` formulas in Theorems 3.2(i)–(ii), 3.3(i)–(ii), 3.4(i)–(ii), and 3.5(i)–(ii) differ from the true indices of `H`.
- **Amended statements (`Papers/arxiv-2210.01497/TopologicalIndices.lean`)**:
  - `Papers.arxiv_2210_01497.toNat_eccent_centralVertexEdgeJoin_inl_inl` and `Papers.arxiv_2210_01497.toNat_eccent_centralVertexEdgeJoin_inl_inr` give the exact unconditional vertex-by-vertex eccentricity (`3` on vertices/edges belonging to a triangle of `G₁`, `2` otherwise).
  - `Papers.arxiv_2210_01497.forall_toNat_eccent_centralVertexEdgeJoin_eq_three_iff` proves that universal eccentricity `3` holds if and only if `IsTriangleCovered G₁`.
  - All eight `"otherwise"` formulas of Theorems 3.2–3.5 are proved under the sharp condition `IsTriangleCovered G₁` (`*_centralVertexEdgeJoin_of_isTriangleCovered`, e.g. satisfied by every $K_n$ with $n \ge 3$ via `Papers.arxiv_2210_01497.isTriangleCovered_top`), alongside all eight triangle-free formulas under `G₁.CliqueFree 3` (`*_centralVertexEdgeJoin_of_cliqueFree`).

*(Minor typographical note on Section 3 prose: in `main.tex` lines 287, 305, 307, 312, 344, 376, 406, and 438, the inline notation writes $G_{n_1}^C \vee (G_{n_2}^V \cup G_{n_2}^E)$ with $G_{n_2}^E$ in the third slot rather than $G_{n_3}^E$, whereas Equations (9)–(11) and all displayed formulas in Theorems 3.1–3.5 use $n_3, m_3, k_3$ from $G_{n_3}$. All Lean theorems take three independent graphs `G₁`, `G₂`, `G₃`.)*

## Source & Attribution

- **Title**: *On the distance spectrum and distance-based topological indices of central vertex-edge join of three graphs*
- **Creators / Authors**: Haritha T and Chithra A. V. (Department of Mathematics, National Institute of Technology Calicut, Kerala, India)
- **Source**: `arXiv:2210.01497v1` (2022-10-04), https://arxiv.org/abs/2210.01497v1
- **Copyright**: Copyright © 2022 Haritha T, Chithra A. V., retained under the source license.
- **Source License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the licensed material is provided "as-is" and "as-available", without warranties of any kind.
- **Adaptation / Modification Notice**: The Lean 4 modules in `Papers/arxiv-2210.01497.lean` and `Papers/arxiv-2210.01497/*.lean`, together with `README.md`, constitute an AI-generated formalization adapted from the `arXiv:2210.01497v1` preprint, expressing its graph operations, spectral identities, and topological-index formulas in Lean 4 on `SimpleGraph` and `Matrix` types (and documenting statement boundary conditions in `## Formalization Notes`).
- **Non-Endorsement Notice**: The original authors do not endorse, sponsor, and are not affiliated with this Lean 4 formalization.

## Mathematical Scope & Overview

Let $G_1, G_2, G_3$ be finite simple graphs of orders $n_1, n_2, n_3$ and sizes $m_1, m_2, m_3$. The **central graph** $C(G_1)$ (`Papers.arxiv_2210_01497.centralGraph`) subdivides every edge $e \in E(G_1)$ by a new vertex in $I(G_1) \simeq G_1.\mathrm{edgeSet}$ and joins every pair of distinct non-adjacent vertices of $G_1$. The **central vertex-edge join**

$$G_1^C \triangleright (G_2^V \cup G_3^E)$$

(`Papers.arxiv_2210_01497.centralVertexEdgeJoin G₁ G₂ G₃` on `(V₁ ⊕ G₁.edgeSet) ⊕ (V₂ ⊕ V₃)`) takes the disjoint union of $C(G_1)$, $G_2$, and $G_3$, joins every vertex of $V_1$ to every vertex of $V_2$, and joins every subdivision vertex of $I(G_1)$ to every vertex of $V_3$.

This formalization covers every section of `arXiv:2210.01497v1` under standard Lean axioms:

1. **Central graph, CVE-join, order, size, degrees, connectedness, and block distances** (`CentralJoin.lean`): defines `Papers.arxiv_2210_01497.centralGraph` and `Papers.arxiv_2210_01497.centralVertexEdgeJoin` with decidable adjacency and graph-isomorphism functoriality (`Papers.arxiv_2210_01497.Iso.centralGraph`, `Papers.arxiv_2210_01497.Iso.centralVertexEdgeJoin`), proves the exact vertex count $n_1 + m_1 + n_2 + n_3$ (`card_verts_centralVertexEdgeJoin`), edge count $m_1 + m_2 + m_3 + n_1 n_2 + m_1 n_3 + n_1(n_1 - 1)/2$ (`card_edgeFinset_centralVertexEdgeJoin`), block vertex degrees from Equation (9) (`degree_centralVertexEdgeJoin_*`), connectedness (`connected_centralVertexEdgeJoin`), and all 10 blockwise shortest-path distance formulas (`dist_centralVertexEdgeJoin_*`), together with the triangle-free specialization `dist_centralVertexEdgeJoin_inl_inl_inl_inr_of_cliqueFree`.
2. **Vertex-edge incidence matrix and line-graph spectrum** (`LineGraphSpectrum.lean`): defines the edge-indexed incidence matrix `Papers.arxiv_2210_01497.edgeIncMatrix` ($Q(G)$ on $V \times G.\mathrm{edgeSet}$), proves $Q Q^T = A(G) + k I$ (for $k$-regular $G$) and $Q^T Q = A(L(G)) + 2 I$, characterizes $-2$-eigenvectors of $A(L(G))$ by $\ker Q(G)$ (`lineGraph_adjMatrix_mulVec_neg_two_iff`), and proves Lemma 2.1 both as an unconditional polynomial identity $(X + 2)^n \chi_{A(L(G))}(X) = (X + 2)^m \chi_{A(G)}(X - k + 2)$ (`charpoly_lineGraph_mul_X_add_two_pow`) and as the explicit root multiset formula for $k \ge 2$ (`charpoly_lineGraph_of_isRegularOfDegree`, `roots_charpoly_lineGraph_of_isRegularOfDegree`).
3. **Distance spectrum, Figure 1.1, and Theorem 2.2** (`DistanceSpectrum.lean`): defines ordered distance eigenvalues `Papers.arxiv_2210_01497.distanceEigenvalues`, distance energy `Papers.arxiv_2210_01497.distanceEnergy`, `D`-cospectrality `Papers.arxiv_2210_01497.IsDistCospectral`, and `D`-equienergeticity `Papers.arxiv_2210_01497.IsDistEquienergetic`; formalizes the $12$-vertex, $28$-edge TikZ graph of Figure 1.1 (`Papers.arxiv_2210_01497.fig11Graph`) and exhibits an explicit graph isomorphism `Papers.arxiv_2210_01497.fig11IsoCentralVertexEdgeJoin : fig11Graph ≃g centralVertexEdgeJoin (cycleGraph 4) (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))`; and proves Theorem 2.2 giving the complete factorization of $\chi_{D(\mathcal{G})}(X)$ into the $4 \times 4$ equitable quotient matrix `Papers.arxiv_2210_01497.cveQuotientMatrix`, the $(m_1 - n_1)$-fold root $-2$ (for $k_1 \ge 2$, alongside the $k_1 \ge 1$ polynomial identity `charpoly_distanceMatrix_centralVertexEdgeJoin_mul_X_add_two_pow`), the quadratic pairs `Papers.arxiv_2210_01497.cveQuadPlusRoot` / `Papers.arxiv_2210_01497.cveQuadMinusRoot`, and the shifted tail eigenvalues $-\theta_{2j} - 2$ and $-\theta_{3j} - 2$ (`charpoly_distanceMatrix_centralVertexEdgeJoin_of_two_le`, `roots_charpoly_distanceMatrix_centralVertexEdgeJoin_of_two_le`), including real splitting of the quotient factor (`splits_charpoly_cveQuotientMatrix`).
4. **Distance-equienergetic families and non-`D`-cospectral witnesses (Theorem 2.3)** (`Equienergetic.lean`): constructs the disjoint union of cycles `Papers.arxiv_2210_01497.cycleUnion P` for any partition `P : List ℕ` into parts $\ge 3$, proves $2$-regularity and eigenvalue bounds in $[-2, 2]$, derives the closed distance-energy formula `distanceEnergy_centralVertexEdgeJoin_eq_of_two_le_adjEigenvalues` valid for all $k_1 \ge 1$, proves Theorem 2.3 (`isDistEquienergetic_centralVertexEdgeJoin_cycleUnion`) and the diameter-$3$ theorem (`diam_centralVertexEdgeJoin_eq_three`), and verifies on $a = 6$ that $C_4^C \triangleright (C_6^V \cup K_2^E)$ and $C_4^C \triangleright ((C_3 \sqcup C_3)^V \cup K_2^E)$ are connected $16$-vertex graphs of diameter $3$ that are `D`-equienergetic yet non-`D`-cospectral and non-isomorphic (`equienergeticWitnesses_nonCospectral`).
5. **Distance- and eccentricity-based topological indices (Section 3)** (`TopologicalIndices.lean`): defines all nine invariants of Equations (1)–(8) (`eccentricConnectivityIndex` $\xi^c$, `connectiveEccentricityIndex` $\xi^{ce}$, `totalEccentricityIndex` $\tau$, `averageEccentricity` $\mathrm{aveg}$, `firstEccentricZagrebIndex` $M_1$, `secondEccentricZagrebIndex` $M_2$, `eccentricGeometricArithmeticIndex` $GA_4$, `eccentricAtomBondConnectivityIndex` $ABC_5$, and `wienerIndex` $W$, with `wienerIndex_eq_half_sum_transmission`), proves exact block eccentricities and shows that universal eccentricity $3$ holds if and only if every vertex and every edge of $G_1$ belongs to a triangle (`Papers.arxiv_2210_01497.IsTriangleCovered`, `forall_toNat_eccent_centralVertexEdgeJoin_eq_three_iff`), proves Theorem 3.1 (`wienerIndex_centralVertexEdgeJoin_of_cliqueFree`), and proves all 16 formulas of Theorems 3.2–3.5 under `G₁.CliqueFree 3` and `IsTriangleCovered G₁`.

See `## Formalization Notes` for a summary of the boundary conditions ($k \ge 2$ in Lemma 2.1, $k_1 \ge 2$ in Theorem 2.2, and `IsTriangleCovered` vs. `¬CliqueFree 3` in Equation (11) and Theorems 3.2–3.5) together with their formalized counterexamples.

## Section-to-Module Mapping

| Paper section (`arXiv:2210.01497v1`) | Source items | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction) | Central graph $C(G)$, Definition 1.1 ($G_1^C \triangleright (G_2^V \cup G_3^E)$), order & size | `Papers/arxiv-2210.01497/CentralJoin.lean` | `Papers.arxiv_2210_01497.centralGraph`, `Papers.arxiv_2210_01497.centralVertexEdgeJoin`, `Papers.arxiv_2210_01497.card_verts_centralVertexEdgeJoin`, `Papers.arxiv_2210_01497.card_edgeFinset_centralVertexEdgeJoin` |
| Section 1 (Introduction) | Incidence matrix $Q(G)$ | `Papers/arxiv-2210.01497/LineGraphSpectrum.lean` | `Papers.arxiv_2210_01497.edgeIncMatrix`, `Papers.arxiv_2210_01497.edgeIncMatrix_mul_transpose`, `Papers.arxiv_2210_01497.edgeIncMatrix_transpose_mul` |
| Section 1 (Introduction) | Distance spectrum, $D$-cospectrality, $D$-energy, $D$-equienergeticity, Figure 1.1 | `Papers/arxiv-2210.01497/DistanceSpectrum.lean` | `Papers.arxiv_2210_01497.distanceEigenvalues`, `Papers.arxiv_2210_01497.distanceEnergy`, `Papers.arxiv_2210_01497.IsDistCospectral`, `Papers.arxiv_2210_01497.IsDistEquienergetic`, `Papers.arxiv_2210_01497.fig11Graph`, `Papers.arxiv_2210_01497.fig11IsoCentralVertexEdgeJoin` |
| Section 1 (Introduction) | Equations (1)–(8): $\xi^c, \xi^{ce}, \tau, \mathrm{aveg}, M_1, M_2, GA_4, ABC_5, W$ | `Papers/arxiv-2210.01497/TopologicalIndices.lean` | `Papers.arxiv_2210_01497.eccentricConnectivityIndex` .. `Papers.arxiv_2210_01497.wienerIndex`, `Papers.arxiv_2210_01497.wienerIndex_eq_half_sum_transmission` |
| Section 2 | Lemma 2.1 (spectrum and $-2$-eigenspace of $L(G_n)$) | `Papers/arxiv-2210.01497/LineGraphSpectrum.lean` | `Papers.arxiv_2210_01497.lineGraph_adjMatrix_mulVec_neg_two_iff`, `Papers.arxiv_2210_01497.charpoly_lineGraph_mul_X_add_two_pow`, `Papers.arxiv_2210_01497.charpoly_lineGraph_of_isRegularOfDegree`, `Papers.arxiv_2210_01497.roots_charpoly_lineGraph_of_isRegularOfDegree` |
| Section 2 | Distance matrix block entries and Theorem 2.2 ($D$-spectrum of CVE-join) | `Papers/arxiv-2210.01497/CentralJoin.lean`, `Papers/arxiv-2210.01497/DistanceSpectrum.lean` | `Papers.arxiv_2210_01497.dist_centralVertexEdgeJoin_*`, `Papers.arxiv_2210_01497.cveQuotientMatrix`, `Papers.arxiv_2210_01497.charpoly_distanceMatrix_centralVertexEdgeJoin_mul_X_add_two_pow`, `Papers.arxiv_2210_01497.charpoly_distanceMatrix_centralVertexEdgeJoin_of_two_le`, `Papers.arxiv_2210_01497.roots_charpoly_distanceMatrix_centralVertexEdgeJoin_of_two_le` |
| Section 2 | Disjoint cycle unions $C_P$, Theorem 2.3 ($D$-equienergetic families), diameter $3$, non-$D$-cospectral witness | `Papers/arxiv-2210.01497/Equienergetic.lean` | `Papers.arxiv_2210_01497.cycleUnion`, `Papers.arxiv_2210_01497.distanceEnergy_centralVertexEdgeJoin_eq_of_two_le_adjEigenvalues`, `Papers.arxiv_2210_01497.isDistEquienergetic_centralVertexEdgeJoin_cycleUnion`, `Papers.arxiv_2210_01497.diam_centralVertexEdgeJoin_eq_three`, `Papers.arxiv_2210_01497.equienergeticWitnesses_nonCospectral` |
| Section 3 | Equation (9) (degrees in $\mathcal{G}$) | `Papers/arxiv-2210.01497/CentralJoin.lean` | `Papers.arxiv_2210_01497.degree_centralVertexEdgeJoin_inl_inl`, `Papers.arxiv_2210_01497.degree_centralVertexEdgeJoin_inl_inr`, `Papers.arxiv_2210_01497.degree_centralVertexEdgeJoin_inr_inl`, `Papers.arxiv_2210_01497.degree_centralVertexEdgeJoin_inr_inr` |
| Section 3 | Equations (10)–(11) (eccentricities in $\mathcal{G}$), Theorem 3.1 ($W(\mathcal{G})$), Theorems 3.2–3.5 ($\xi^c, \xi^{ce}, \tau, \mathrm{aveg}, M_1, M_2, GA_4, ABC_5$) | `Papers/arxiv-2210.01497/TopologicalIndices.lean` | `Papers.arxiv_2210_01497.toNat_eccent_centralVertexEdgeJoin_of_cliqueFree`, `Papers.arxiv_2210_01497.IsTriangleCovered`, `Papers.arxiv_2210_01497.forall_toNat_eccent_centralVertexEdgeJoin_eq_three_iff`, `Papers.arxiv_2210_01497.wienerIndex_centralVertexEdgeJoin_of_cliqueFree`, `Papers.arxiv_2210_01497.*_centralVertexEdgeJoin_of_cliqueFree`, `Papers.arxiv_2210_01497.*_centralVertexEdgeJoin_of_isTriangleCovered` |

## Verification

From the repository root, build and check the umbrella module and its axioms with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2210_01497'
```
