# Isomorphisms and Properties of TAR Reconfiguration Graphs (`arXiv:2205.09668v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Novi H. Bong, Joshua Carlson, Bryan Curtis, Ruth Haas, and Leslie Hogben**, *Isomorphisms and properties of TAR reconfiguration graphs for zero forcing and other $X$-set parameters* (`arXiv:2205.09668v1`).

## Formalization Notes

Source: Novi H. Bong, Joshua Carlson, Bryan Curtis, Ruth Haas, and Leslie Hogben, *Isomorphisms and properties of TAR reconfiguration graphs for zero forcing and other $X$-set parameters*, `arXiv:2205.09668v1` (`main.tex`).

All statements in `arXiv:2205.09668v1` hold as written except for two minor statement discrepancies noted below, each accompanied by a machine-checked counterexample on canonical `SimpleGraph` carriers satisfying the paper's standing assumptions (`main.tex:165`: simple, undirected, finite, nonempty vertex set) and a amended theorem.

### 1. Section 2.2, Proposition 2.17 (`main.tex:577–582`)

- **Compiled statement (`arXiv:2205.09668v1`, `main.tex:577–579`)**:
  > Let $G$ be a graph with no isolated vertices. If there exists an automorphism $\varphi \in \mathrm{aut}(G)$ that does not fix $V(G)$, then $\mathscr{X}^{\mathrm{TAR}}(G)$ has a perfect matching.
- **Note**:
  In the proof (`main.tex:580–582`), Theorem 2.10 is applied to $V(G) \setminus \varphi(V(G))$ as an $X$-irrelevant subset of $V(G)$, treating $V(G)$ as a single vertex of $\mathscr{X}^{\mathrm{TAR}}(G)$ moved by $\varphi \in \mathrm{aut}(\mathscr{X}^{\mathrm{TAR}}(G))$ (parallel to the proof of Theorem 2.18 at `main.tex:597–599`). Writing $\mathrm{aut}(G)$ in place of $\mathrm{aut}(\mathscr{X}^{\mathrm{TAR}}(G))$ is a typographical slip:
  - As a map on subsets, every graph automorphism $\varphi : G \simeq_g G$ satisfies $\varphi '' V(G) = V(G)$ (`Set.univ`), so no $\varphi \in \mathrm{aut}(G)$ moves $V(G)$ setwise.
  - Under the pointwise reading ($\varphi \ne \mathrm{id}_{V(G)}$ in $\mathrm{aut}(G)$), consider $G = K_3$ (`completeGraph (Fin 3)` — simple, finite, nonempty, connected, with no isolated vertices) and the domination parameter $X = \gamma$ (`dominationParam`). The transposition $(0\ 1)$ is a non-identity automorphism of $K_3$, yet every nonempty subset of $V(K_3)$ is dominating, so $|V(\mathscr{D}^{\mathrm{TAR}}(K_3))| = 2^3 - 1 = 7$ is odd and $\mathscr{D}^{\mathrm{TAR}}(K_3)$ admits no perfect matching.
- **Counterexample & amended theorem (`Papers/arxiv_2205_09668/Isomorphisms.lean`)**:
  - Counterexample: `Papers.arxiv_2205_09668.counterexample_dtar_completeGraph_fin_three_no_perfectMatching`.
  - Amended theorem: `Papers.arxiv_2205_09668.XSetParam.exists_isPerfectMatching_xtar_of_ne_univ` (for $\varphi : \mathscr{X}^{\mathrm{TAR}}(G) \simeq_g \mathscr{X}^{\mathrm{TAR}}(G)$ with $(\varphi(V(G))).1 \ne V(G)$).

### 2. Section 3, Proposition 3.1 (`\label{p:upper-con}`, `main.tex:853–858`) and Corollary 3.2 (`\label{c:upper-con-z}`, `main.tex:862–866`)

- **Compiled statement (`arXiv:2205.09668v1`, `main.tex:853–855` and `main.tex:862–866`)**:
  > Let $X$ be an $X$-set parameter and let $G$ be a graph. If $\mathscr{X}_k^{\mathrm{TAR}}(G)$ is connected for some $k > \overline{X}(G)$, then $\mathscr{X}_{k'}^{\mathrm{TAR}}(G)$ is connected for $k' = k, \dots, n$ and $x_0(G) \le k$. If $\mathscr{X}_{\overline{X}(G) + 1}^{\mathrm{TAR}}(G)$ is connected, then $x_0(G) = \overline{X}(G) + 1$. If $\underline{x_0}(G) > \overline{X}(G)$, then $\underline{x_0}(G) = x_0(G)$.
- **Note**:
  The first and third clauses hold for every finite graph $G$. However, the proof of the middle clause (`main.tex:857`) combines $x_0(G) \le \overline{X}(G) + 1$ with the lower bound $\overline{X}(G) + 1 \le x_0(G)$ from Theorem 1.7(3) (`\cite{PD-recon}`), which requires $G$ to have no isolated vertices. Without the isolate-free hypothesis, on the 2-vertex edgeless graph $G = \overline{K_2}$ (`⊥ : SimpleGraph (Fin 2)` — simple, undirected, finite, nonempty) with $X = Z$, $V(G)$ is the unique zero forcing set, so $\overline{Z}(\overline{K_2}) = 2$ and $\mathscr{Z}_3^{\mathrm{TAR}}(\overline{K_2})$ has $1$ vertex and is connected, whereas $\mathscr{Z}_2^{\mathrm{TAR}}(\overline{K_2})$ is already connected and $z_0(\overline{K_2}) = 2 \ne 3 = \overline{Z}(\overline{K_2}) + 1$.
- **Counterexample & amended theorems (`Papers/arxiv_2205_09668/UniversalTar.lean`)**:
  - Counterexample: `Papers.arxiv_2205_09668.counterexample_zConnNumber_bot_fin_two`.
  - Repaired middle-clause theorems (assuming `∀ v, ¬ G.IsIsolated v` on `[Finite V] [Nonempty V]`): `Papers.arxiv_2205_09668.XSetParam.xConnNumber_eq_upperXNumber_add_one` and `Papers.arxiv_2205_09668.zConnNumber_eq_upperZeroForcingNumber_add_one` (with the first and third clauses proved without any isolate-free restriction in `XSetParam.connected_xtarLe_of_connected_of_upperXNumber_lt`, `XSetParam.lowerXConnNumber_eq_xConnNumber_of_upperXNumber_lt`, `connected_ztarLe_of_connected_of_upperZeroForcingNumber_lt`, and `lowerZConnNumber_eq_zConnNumber_of_upperZeroForcingNumber_lt`).

## Source & Attribution

- **Title**: *Isomorphisms and properties of TAR reconfiguration graphs for zero forcing and other $X$-set parameters*
- **Author(s)**: Novi H. Bong, Joshua Carlson, Bryan Curtis, Ruth Haas, and Leslie Hogben
- **Copyright**: Copyright © 2022 Novi H. Bong, Joshua Carlson, Bryan Curtis, Ruth Haas, and Leslie Hogben (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.09668 (`arXiv:2205.09668v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2205.09668v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, observations, remarks, and explicit graph examples across Sections 1–3 of `arXiv:2205.09668v1` are formalized inside `namespace Papers.arxiv_2205_09668` on canonical `Mathlib` `SimpleGraph` carriers and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems or conditional conjecture hypotheses.

- **Non-theorem boundary**: Table 1 in Section 2.4 (`main.tex:824–841`), which tabulates computer-enumerated counts of non-isomorphic isolate-free graphs on $2 \le n \le 8$ vertices having unique zero forcing TAR graphs, is an empirical census table rather than a theorem statement and is not formalized.
- **Documented statement discrepancies (`## Formalization Notes`)**: Two minor statement discrepancies in `arXiv:2205.09668v1` — the typographical $\mathrm{aut}(G)$ for $\mathrm{aut}(\mathscr{X}^{\mathrm{TAR}}(G))$ in Proposition 2.17, and the omitted isolate-free hypothesis in the middle clause of Proposition 3.1 / Corollary 3.2 — are documented in `## Formalization Notes` alongside machine-checked counterexamples and amended theorems.

## Shared `PaperLib` Foundations

Reusable graph-parameter prerequisites developed for this work live in `PaperLib/Combinatorics/PowerDomination/`:

- `PaperLib/Combinatorics/PowerDomination/Reversal.lean`: Upper zero forcing number $\overline{Z}(G)$, connected-component and indexed disjoint-union decompositions of zero forcing, zero forcing counts and the zero forcing polynomial $Z(G; x)$, nonforcing vertex deletion and re-insertion, sequential forcing-chain reversal, first-step neighbor trading, and the Barioli et al. minimum zero forcing set avoidance theorem.
- `PaperLib/Combinatorics/PowerDomination/MinimalSets.lean`: Minimal and minimum power dominating sets, the upper power domination number $\overline{\gamma_P}(G)$, complement-singleton criteria, disjoint-union and connected-component decompositions extending `PaperLib/Combinatorics/PowerDomination/Basic.lean`, closed-form evaluations on standard graph families, and existence of a minimal dominating set containing any prescribed vertex.
- `PaperLib/Combinatorics/PowerDomination/PsdZeroForcing.lean`: Componentwise positive semidefinite (PSD) zero forcing, synchronous step and closure operators, $Z_+(G)$ and $\overline{Z_+}(G)$, component decompositions, and the Ekstrand et al. theorem that every vertex of a finite graph belongs to a minimum PSD zero forcing set.

## Paper Module Map (`Papers/arxiv_2205_09668/`)

- `Papers/arxiv_2205_09668.lean`: Top-level umbrella re-exporting all paper modules.
- `Papers/arxiv_2205_09668/Defs.lean`: Universal $X$-set parameters (`XSetParam`, Definition 1.1), canonical instances (`zeroForcingParam`, `psdZeroForcingParam`, `dominationParam`, `powerDominationParam`), minimal/minimum $X$-sets, `xNumber` and `upperXNumber`, TAR graphs `xtar` and `xtarLe` with specializations (`ztar`, `ztarLe`, `dtar`, `pdtar`, `psdztar`), connectivity thresholds `lowerXConnNumber`, `xConnNumber`, `lowerZConnNumber`, and `zConnNumber` (Definitions 1.2–1.3), isolate-addition isomorphisms, and $\delta(G) \le Z(G)$.
- `Papers/arxiv_2205_09668/Families.lean`: Zero forcing set classifications on stars $K_{1,r}$, paths $P_n$, cycles $C_n$, chorded cycles $C_n + uv$, the paw graph, point-edgeless coronas $H \circ r K_1$, partial clique coronas $G(r, \ell)$, and false-twin set intersection bounds (Observation 3.5).
- `Papers/arxiv_2205_09668/UniversalTar.lean`: Disjoint-union Cartesian product decomposition $\mathscr{X}^{\mathrm{TAR}}(G_1 \sqcup G_2) \cong \mathscr{X}^{\mathrm{TAR}}(G_1) \mathbin{\square} \mathscr{X}^{\mathrm{TAR}}(G_2)$ (Proposition 2.33 & Corollary 2.34), upward connectivity persistence above $\overline{X}(G)$ (Proposition 3.1 & Corollary 3.2, plus $\overline{K_2}$ counterexample), universal TAR degree formulas, connectivity bounds, hypercube embeddings, bipartiteness, hypercube non-isomorphism, and $\mathscr{Z}^{\mathrm{TAR}}(G) \not\cong K_2$ (Theorem 1.7 & Corollary 1.8).
- `Papers/arxiv_2205_09668/PosetIntervals.lean`: Characterization of induced hypercubes $Q_t$ in power-set Hasse diagrams and in $\mathscr{X}^{\mathrm{TAR}}(G)$ as intervals $[S_0, T_0]$ of length $t$, and containment of minimal $X$-sets inside $\varphi(V(G))$ (Lemma 2.1, Remark 2.2, and Lemma 2.3).
- `Papers/arxiv_2205_09668/IrrelevantSets.lean`: $X$-irrelevant vertices and sets (Definition 2.4 & Example 2.5), symmetric-difference automorphisms $\nu_R$ (Definition 2.6, Example 2.7, Theorem 2.8, Corollary 2.9), cardinality-preserving TAR isomorphisms and vertex-bijection inducement (Theorems 2.10 & 2.12, Corollaries 1.9, 2.11, 2.13), and minimal $X$-set mappings (Proposition 2.14, Theorem 2.15, Example 2.16).
- `Papers/arxiv_2205_09668/Isomorphisms.lean`: Perfect matchings induced by TAR automorphisms moving $V(G)$ (Proposition 2.17, plus $K_3$ domination counterexample), generation of $\mathrm{Aut}(\mathscr{X}^{\mathrm{TAR}}(G))$ by $\{\nu_R\} \cup M_X(G)$ (Theorem 2.18 & Example 2.19), irrelevant-set classifications for $Z$, $\gamma_P$, $\gamma$, and $Z_+$ (Propositions 2.20, 2.21, 2.23, 2.25, Remark 2.22, Corollaries 2.24 & 2.26), and zero forcing polynomial invariance and coefficient monotonicity (Corollaries 2.27 & 2.29).
- `Papers/arxiv_2205_09668/Examples.lean`: Explicit TAR graph classifications and connectivity parameters for $K_n$ (Proposition 1.4), $K_{1,r}$ (Proposition 1.5), $C_n$ (Remark 1.6), and $P_n$ (Example 3.3), the 6-vertex equal-polynomial non-isomorphic TAR pair (Example 2.28), and chorded-cycle TAR non-uniqueness $\mathscr{Z}^{\mathrm{TAR}}(C_n) \cong \mathscr{Z}^{\mathrm{TAR}}(C_n + uv)$ (Proposition 2.30).
- `Papers/arxiv_2205_09668/Uniqueness.lean`: Base-graph TAR uniqueness for paths $P_n$ (Proposition 2.31), complete graphs $K_n$ among connected graphs (Proposition 2.32), and stars $K_{1,r}$ via forcing-chain reversal and Cartesian product exclusion (Proposition 2.35 & Example 2.7).
- `Papers/arxiv_2205_09668/MatchedCliques.lean`: Matched cliques $H(r)$ achieving $z_0(H(r)) = \overline{Z}(H(r)) + r = 2r + 2$ (Proposition 3.4), false-twin deletion for $|T| \ge 3$ (Proposition 3.6), double-star sharpness $DS(2, 2)$ at $|T| = 2$ (Example 3.7), and twin TAR connectivity lifting (Lemma 3.8).
- `Papers/arxiv_2205_09668/TwinFamily.lean`: Infinite twin graph family $H_r$ ($r \ge 2$) establishing strict separation $\underline{z_0}(H_r) = r + 3 < r + 5 = z_0(H_r)$ with $Z(H_r) = r + 2$ and $\overline{Z}(H_r) = r + 4$ (Proposition 3.9).
