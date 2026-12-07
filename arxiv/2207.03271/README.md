# Spectral Turán-Type Problems on Cancellative Hypergraphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Zhenyu Ni, Lele Liu, and Liying Kang,
*Spectral Turán-Type Problems on Cancellative Hypergraphs*, `arXiv:2207.03271v2`.

## Formalization Notes

The notes below record statement boundary conditions and formalization notes encountered when
formalizing Zhenyu Ni, Lele Liu, and Liying Kang, *Spectral Turán-Type Problems on Cancellative
Hypergraphs*, `arXiv:2207.03271v2` (`main.tex`).

---

### 1. Section 2, Lemma 2.1 (`main.tex`, lines 238–241): Nonnegative Unit Sphere $\mathbb{S}_{p,+}^{n-1}$ and Nonempty Edge Set

#### Compiled source statement (`arXiv:2207.03271`)

Section 2 (`main.tex`, lines 212–215) defines $\mathbb{S}_{p,+}^{n-1}$ as the set of nonnegative
real vectors $\bm{x} \in \mathbb{R}^n$ with $\|\bm{x}\|_p = 1$, and defines an eigenvector
corresponding to $\lambda^{(p)}(G)$ as any vector $\bm{x} \in \mathbb{R}^n$ with $\|\bm{x}\|_p = 1$
and $P_G(\bm{x}) = \lambda^{(p)}(G)$. Lemma 2.1 (citing Nikiforov,
*Linear Algebra Appl.* **457** (2014), 455–535) states:

> Let $G$ be a uniform hypergraph on $n$ vertices and $u \sim v$. If $p > 1$ and
> $\bm{x} \in \mathbb{S}_p^{n-1}$ is an eigenvector to $\lambda^{(p)}(G)$, then $x_u = x_v$.

#### Formalization note

In Lemma 2.1, the sphere notation $\mathbb{S}_p^{n-1}$ omits the nonnegativity subscript $+$ from
$\mathbb{S}_{p,+}^{n-1}$ (whereas its application in the proof of Lemma 3.3, `main.tex`, line 306,
explicitly takes $\bm{x} \in \mathbb{S}_{p,+}^{n-1}$), and leaves implicit that $G$ has positive
uniformity $r \ge 1$ and at least one hyperedge ($E(G) \neq \emptyset$, so $\lambda^{(p)}(G) > 0$).
On the connected, cancellative, complete $3$-partite $3$-graph $G = T_3(3) = K_3^{(3)}$ on $n = 3$
vertices with single edge $\{0, 1, 2\}$ and $p = 2 > 1$, the signed unit vector
$\bm{x} = (-3^{-1/2}, -3^{-1/2}, 3^{-1/2}) \in \mathbb{S}_2^2$ satisfies $\|\bm{x}\|_2 = 1$,
$P_G(\bm{x}) = 3(-3^{-1/2})(-3^{-1/2})(3^{-1/2}) = 3^{-1/2} = \lambda^{(2)}(G)$, and $0 \sim 2$,
while $x_0 = -3^{-1/2} \neq 3^{-1/2} = x_2$.

#### Counterexample and formalized statements (`Papers/arxiv_2207_03271/Defs.lean`)

- **Counterexample**: `Papers.arxiv_2207_03271.counterexample_lem_equivalent_signed` verifies on
  `balancedTripartite3 3` at $p = 2$ that $0$ and $2$ are transposition-equivalent
  (`AreEquivalent 0 2`) and $\bm{x} = (-3^{-1/2}, -3^{-1/2}, 3^{-1/2})$ lies in `lpSphere 2 (Fin 3)`
  with `IsPEigenvector 2 x`, while `x 0 ≠ x 2`.
- **Formalized statements**:
  - `Papers.arxiv_2207_03271.lem_equivalent` proves $x_u = x_v$ for nonnegative eigenvectors
    `x ∈ lpSphereNonneg p V` whenever `1 ≤ r`, `1 < p`, and `G.edges.Nonempty`.
  - `Papers.arxiv_2207_03271.lem_equivalent_abs` proves $|x_u| = |x_v|$ for arbitrary signed
    eigenvectors `x ∈ lpSphere p V` under `1 ≤ r`, `1 < p`, and `G.edges.Nonempty`.

---

### 2. Subsection 3.2, Lemmas 3.4 and 3.6 (`main.tex`, lines 333–336 and 379–385): Vertex Count $n \ge 3$

#### Compiled source statements (`arXiv:2207.03271`)

- Lemma 3.4 states that for $p > 1$, $G \in \mathrm{Ex}_{sp}(n, \{F_4, F_5\})$,
  and $\bm{x} \in \mathbb{S}_{p,+}^{n-1}$ an eigenvector corresponding to $\lambda^{(p)}(G)$, any
  two non-adjacent vertices $u, v$ satisfy $x_u = x_v$.
- Lemma 3.6 states that for $1 < p \le 3$,
  $G \in \mathrm{Ex}_{sp}(n, \{F_4, F_5\})$, and $\bm{x} \in \mathbb{S}_{p,+}^{n-1}$ an eigenvector
  corresponding to $\lambda^{(p)}(G)$, one has $x_{\min} > (3/4)^{2/(p-1)} x_{\max}$.

#### Formalization note

Both proofs (`main.tex`, lines 346–350 and 408–412) divide by $\lambda^{(p)}(G) > 0$, which holds
for $G \in \mathrm{Ex}_{sp}(n, \{F_4, F_5\})$ whenever $n \ge 3$ (so $t_3(n) \ge 1$ and
$\lambda^{(p)}(G) \ge \lambda^{(p)}(T_3(n)) > 0$). For $n = 2$, no $3$-element hyperedges exist on
$2$ vertices, so $T_3(2) \in \mathrm{Ex}_{sp}(2, \{F_4, F_5\})$ has $\lambda^{(2)}(T_3(2)) = 0$ and
$\bm{x} = (1, 0) \in \mathbb{S}_{2,+}^1$ is a nonnegative eigenvector with non-adjacent vertices
$0, 1$ satisfying $x_0 = 1 \neq 0 = x_1$ and $x_{\min} = 0 \le (3/4)^2 \cdot 1$.

#### Counterexamples and formalized statements (`Papers/arxiv_2207_03271/ExtremalEigenvectors.lean`)

- **Counterexamples**: `Papers.arxiv_2207_03271.counterexample_lem_xu_eq_xv_two` and
  `Papers.arxiv_2207_03271.counterexample_lem_xmin_gt_xmax_two` verify the $n = 2$ boundary case
  on `balancedTripartite3 2` with `x = ![1, 0]` at $p = 2$.
- **Formalized statements**: `Papers.arxiv_2207_03271.lem_xu_eq_xv` and
  `Papers.arxiv_2207_03271.lem_xmin_gt_xmax` (together with coordinate form
  `lem_xmin_gt_xmax_coord`) establish both results for all `3 ≤ n` (while Theorem 3.1, Corollary
  3.1, Theorem 3.2, and Theorem 1.2(1) hold for all $n \in \mathbb{N}$ without order restriction).

---

### 3. Section 1, Theorem 1.2(2) and Subsection 3.2, Theorem 3.3 (`main.tex`, lines 175 and 673–675): Nonempty Edge Set $E(G) \neq \emptyset$

#### Compiled source statements (`arXiv:2207.03271`)

Theorem 1.2(2) and Theorem 3.3 state that for a cancellative $3$-graph $G$,
$\lambda^{(1)}(G) = 1/9$.

#### Formalization note

In the concluding step of the proof of Theorem 3.3 (`main.tex`, lines 706–709), the lower bound
$\lambda^{(1)}(G) \ge \lambda^{(1)}(K_3^{(3)}) = 1/9$ uses that $G$ contains at least one hyperedge
($E(G) \neq \emptyset$). When $E(G) = \emptyset$ (for example on $n = 3$ vertices), $G$ is
vacuously cancellative while $P_G(\bm{x}) = 0$ identically and $\lambda^{(1)}(G) = 0 \neq 1/9$.

#### Counterexample and formalized statements (`Papers/arxiv_2207_03271/CasePEqOne.lean`)

- **Counterexample**: `Papers.arxiv_2207_03271.counterexample_thm_p_eq_one_empty` verifies on
  `empty 3 (Fin 3)` that `(empty 3 (Fin 3)).IsCancellative` holds while
  `(empty 3 (Fin 3)).pSpectralRadius 1 = 0 ≠ 1 / 9`.
- **Formalized statements**:
  - `Papers.arxiv_2207_03271.thm_p_eq_one_le` proves $\lambda^{(1)}(G) \le 1/9$ unconditionally
    for all finite cancellative $3$-graphs (including $E(G) = \emptyset$).
  - `Papers.arxiv_2207_03271.thm_p_eq_one_iff` proves the exact characterization
    $\lambda^{(1)}(G) = 1/9 \iff E(G) \neq \emptyset$ (`G.edges.Nonempty`).
  - `Papers.arxiv_2207_03271.thm_p_eq_one` and `Papers.arxiv_2207_03271.thm_main_p_eq_one`
    prove $\lambda^{(1)}(G) = 1/9$ under `G.edges.Nonempty`.

## Source & Attribution

- **Title**: *Spectral Turán-Type Problems on Cancellative Hypergraphs*
- **Author(s)**: Zhenyu Ni, Lele Liu, Liying Kang
- **Copyright**: Copyright © 2022 Zhenyu Ni, Lele Liu, Liying Kang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.03271 (`arXiv:2207.03271v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, preliminary lemmas, vertex-switching constructions,
intermediate claims, theorems, corollaries, and remarks in Sections 1–3 of `arXiv:2207.03271v2`
(`main.tex`). Every declaration is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no
unproved conjecture hypotheses. Minor boundary conditions on vertex/edge nonemptiness and
nonnegative eigenvector spheres are documented with compiling counterexamples in
`## Formalization Notes`.

Let $G$ be a $3$-uniform hypergraph (`TauCeti.UniformHypergraph 3 V`) on $n$ vertices. Recall that
$G$ is *cancellative* (`TauCeti.UniformHypergraph.IsCancellative`) if no two distinct edges have
symmetric difference contained in a third edge — equivalently, $G$ forbids both
$F_4 = \{abc, abd, bcd\}$ (`tetrahedronMinus3`) and $F_5 = \{abc, abd, cde\}$
(`generalizedTriangle`). Let $T_3(n)$ (`balancedTripartite3 n`) denote the balanced complete
$3$-partite $3$-graph on $n$ vertices with $t_3(n) = \lfloor n/3 \rfloor \lfloor (n+1)/3 \rfloor
\lfloor (n+2)/3 \rfloor$ (`balancedTripartiteCount n`) edges, and let
$\lambda^{(p)}(G) = \sup_{\|\bm{x}\|_p = 1} 3 \sum_{\{i,j,k\} \in E(G)} x_i x_j x_k$
(`TauCeti.UniformHypergraph.pSpectralRadius p G`) denote the Keevash–Lenz–Mubayi / Nikiforov
$p$-spectral radius. The main results proved across the paper modules are:

1. **Spectral Turán theorem for $p = 3$ (`CasePEqThree.lean`, `thm_p_eq_three`)**: for every
   cancellative $3$-graph $G$ on `Fin n`, $\lambda^{(3)}(G) \le \lambda^{(3)}(T_3(n))$, with
   equality if and only if $G \cong T_3(n)$ (`G.IsIso (balancedTripartite3 n)`), together with the
   resulting purely spectral proof of Bollobás's edge-extremal theorem when $3 \mid n$
   (`coro_edge_extremal`).
2. **Spectral Turán theorem for $p > 3$ and $p \ge 3$ (`MainResults.lean`, `thm_p_gt_three`,
   `thm_main_p_ge_three`)**: for all $p \ge 3$ and every cancellative $3$-graph $G$ on `Fin n`,
   $\lambda^{(p)}(G) \le \lambda^{(p)}(T_3(n))$, with equality if and only if $G \cong T_3(n)$.
3. **Exact $1$-spectral radius / Lagrangian (`CasePEqOne.lean`, `thm_p_eq_one`, `thm_p_eq_one_le`,
   `thm_p_eq_one_iff`)**: every finite cancellative $3$-graph satisfies $\lambda^{(1)}(G) \le 1/9$,
   with $\lambda^{(1)}(G) = 1/9$ if and only if $G$ has at least one edge (`G.edges.Nonempty`).

## Module Map

All declarations in `Papers/arxiv_2207_03271/` reside inside `namespace Papers.arxiv_2207_03271`
and are re-exported by [`Papers/arxiv_2207_03271.lean`](Papers/arxiv_2207_03271/):

- [`Papers/arxiv_2207_03271/Defs.lean`](Papers/arxiv_2207_03271/Defs.lean): `{F_4, F_5}`-freeness
  (`cancellativeForbiddenFamily` on canonical `TauCeti.UniformHypergraph.IsFree`) and
  union-cancellation characterizations of cancellativity, link hypergraphs (`linkHypergraph`),
  shadow neighborhoods (`neighborFinset`), eigenequations (`eigenequation`, `eigenequation_three`),
  vertex-equivalence symmetry (`lem_equivalent`, `lem_equivalent_abs`), edge-disjointness of
  adjacent link graphs (`lem_union_triangle_free`), the vertex-switching operator $T_v^u(G)$
  (`transferHypergraph`) and cancellativity preservation (`lem_transfer_cancellative`), the
  $p$-spectral radius of complete $3$-partite $3$-graphs (`lem_complete_tripartite_pSpectralRadius`),
  and the spectral extremal family $\mathrm{Ex}_{sp}(n, \{F_4, F_5\})$
  (`spectralExtremalCancellative`).
- [`Papers/arxiv_2207_03271/ExtremalEigenvectors.lean`](Papers/arxiv_2207_03271/ExtremalEigenvectors.lean):
  strict positivity of nonnegative eigenvectors of extremal cancellative $3$-graphs
  (`eigenvector_pos_of_mem_spectralExtremalCancellative`), equality of eigenvector entries on
  non-adjacent vertices (`lem_xu_eq_xv`), spectral-preserving link-equalization switchings and
  finite saturation chains (`lem_construction_switching`,
  `exists_switching_chain_to_link_saturated`), and the ratio bound
  $x_{\min} > (3/4)^{2/(p-1)} x_{\max}$ for $1 < p \le 3$ (`lem_xmin_gt_xmax`).
- [`Papers/arxiv_2207_03271/CasePEqThree.lean`](Papers/arxiv_2207_03271/CasePEqThree.lean):
  spectral lower bound $\lambda^{(3)}(G^*) > n(n-1)/9$, degree lower bounds (`claim_degree`),
  absence of rainbow $K_{1,3}$ stars (`claim_color`), emptiness of the residual vertex set
  (`claim_emptyset`), backward switching rigidity, the $p = 3$ extremal theorem
  (`thm_p_eq_three`), and the spectral proof of Bollobás's theorem for $n \equiv 0 \pmod 3$
  (`coro_edge_extremal`).
- [`Papers/arxiv_2207_03271/CasePEqOne.lean`](Papers/arxiv_2207_03271/CasePEqOne.lean): Bollobás's
  edge-extremal theorem (`thm_edge_extremal`, `turanNumber_cancellativeForbiddenFamily` on
  canonical `TauCeti.UniformHypergraph.turanNumber`), monotonicity of
  $(\lambda^{(p)}(G) / (r |E(G)|))^p$ (`lem_nonincreasing`), Frankl–Rödl's minimum-support
  pair-covering lemma (`lem_cover`), Steiner-triple structure and exact $1$-spectral radius
  $\lambda^{(1)}(G) = 1/9$ (`thm_p_eq_one`, `thm_p_eq_one_le`, `thm_p_eq_one_iff`), and the
  hypergraph Lagrangian identity (`rem_pSpectralRadius_one_div_eq_lagrangian`).
- [`Papers/arxiv_2207_03271/MainResults.lean`](Papers/arxiv_2207_03271/MainResults.lean): the
  $p > 3$ spectral Turán theorem (`thm_p_gt_three`), the general $p > 1$ spectral Turán
  characterization (`thm_p_gt_one`), full link-equalization lemma (`lem_construction`), main
  theorem (`thm_main_p_ge_three`, `thm_main_p_eq_one`, `thm_main`), and non-vacuity checks on
  `balancedTripartite3 6`.

Shared paper-independent foundations imported from `PaperLib`:

- `PaperLib.Combinatorics.Hypergraph.PSpectralRadius`: `polyForm`, `lpSphere`, `lpSphereNonneg`,
  `pSpectralRadius`, `IsPEigenvector`, `AreEquivalent`, Lagrange eigenequations, Frankl–Rödl
  support pair covering, Nikiforov equivalence symmetry, and power monotonicity.
- `PaperLib.Combinatorics.ExtremalGraphTheory.CompleteTripartiteHypergraph`:
  `IsCompleteTripartite3`, `linkGraph`, `shadowGraph`, and exact $p$-spectral radius of complete
  $3$-partite $3$-graphs.
- `PaperLib.Combinatorics.ExtremalGraphTheory.CancellativeZykov` and
  `PaperLib.Combinatorics.ExtremalGraphTheory.CancellativeTuran`: Zykov symmetrization and
  Bollobás's extremal theorem (1974) for cancellative $3$-uniform hypergraphs.
