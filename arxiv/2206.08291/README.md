# A Geometric Result for Composite Materials with $C^{1,\gamma}$-Boundaries

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results and proofs in Youchan Kim and Pilsoo Shin,
*"A geometric result for composite materials with $C^{1,\gamma}$-boundaries"* (`arXiv:2206.08291v1`).

## Formalization Notes

The notes below record three mathematical statement adjustments identified while formalizing
Youchan Kim and Pilsoo Shin, *"A geometric result for composite materials with
$C^{1,\gamma}$-boundaries"*, `arXiv:2206.08291v1`.
Each item below cites the exact location in the source preprint, explains the mathematical
mechanism, and references both a compiling counterexample on genuine Euclidean/Sobolev carriers
(proved under standard Lean axioms) and the sharp amended theorem proved in
`Papers.arxiv_2206_08291`.

---

### 1. Lemmas 2.3 and 2.4 (Section 2)

#### Compiled source statement
In Section 2 (`main.tex`, lines 920–966), Lemma 2.3 assumes that
$U \cap B_R = U^+ := \{(x^1, x') \in B_R : x^1 > \psi(x')\}$ in the $V$-frame, that
$\varphi : B'_R \to \mathbb{R}$ is a $C^1$ solution of the rotated implicit graph equation
$(\varphi(y'), y') \cdot W_1 = \psi((\varphi(y'), y') \cdot W_2, \dots, (\varphi(y'), y') \cdot W_n)$
with $\{(\varphi(y'), y') : y' \in B'_R\} \subset B_{8R}$, and that $U^+ \cap V^+ \neq \emptyset$
and $U^- \cap V^- \neq \emptyset$, concluding $U^+ = V^+$, $U^0 = V^0$, and $U^- = V^-$.
Step 1 of the proof invokes connectedness of $U^+$ inside $B_R$; Lemma 2.4
(Section 2, lines 1118–1164) states the analogous opposite-orientation identity without
repeating the proof.

#### Mathematical note and Lean counterexamples
While $B_R$ is connected, the intersection $U^+ = \{(x^1, x') \in B_R : x^1 > \psi(x')\}$ of a
smooth epigraph with the Euclidean ball $B_R$ need not be connected: a parabolic graph $U^0$ can
exit and re-enter $B_R$ so that $U^+$ splits into two connected components in $B_R$, while $\varphi$
parameterizes only one branch of $U^0 \cap B_R$ in the rotated frame (giving $V^0 \subsetneq U^0$).

* **Counterexamples** (`Papers/arxiv_2206_08291/FrameGraphTransition.lean`, proved under standard
  Lean axioms):
  * `Papers.arxiv_2206_08291.not_ppp1000_without_zeroLocus_inclusion` ($n = 2$, $R = 1$,
    $V = I_2$, $W = \bigl(\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr) \in \mathrm{SO}(2)$,
    $\psi(x') = 2 - 4(x')^2$, $\varphi(y') = \sqrt{(2 - y')/4}$).
  * `Papers.arxiv_2206_08291.not_ppp7000_without_zeroLocus_inclusion`.

#### Repaired Lean statements
Both natural hypotheses under which the transition holds are formalized in
`Papers/arxiv_2206_08291/FrameGraphTransition.lean` under standard Lean axioms:
1. Under preconnectedness of $U^+$ and $U^-$ (following the four-step argument of Lemma 2.3
   verbatim):
   * `Papers.arxiv_2206_08291.frameGraphUpper_eq_of_isPreconnected_same_orientation`
   * `Papers.arxiv_2206_08291.frameGraphUpper_eq_lower_of_isPreconnected_opposite_orientation`
2. Under the zero-locus inclusion $U^0 \subseteq V^0$ (`frameGraphEq V 0 ψ R ⊆ frameGraphEq (Wᵀ * V) 0 φ R`),
   which is already established by Lemmas 2.2 and 2.7 (via their rotated graph identities on
   $S \cap B_R$) at every downstream call site (Lemmas 2.5 and 2.8), so no downstream theorem
   requires any extra hypothesis:
   * `Papers.arxiv_2206_08291.frameGraphUpper_eq_of_graphSurface_eq_same_orientation`
   * `Papers.arxiv_2206_08291.frameGraphUpper_eq_lower_of_graphSurface_eq_opposite_orientation`

---

### 2. Theorem 1.3, Equation (1.6) (Section 1 and Section 4)

#### Compiled source statement
In Theorem 1.3 (Section 1), Equation (1.6) states:
> Moreover, if $B_R \not\subset W_0$ then $\mathbf{0} \in W_k$, $(\varphi_k(0'), 0') \in B_R$ and
> $D_{y'}\varphi_k(0') = 0'$ for some $k \in \{-m, \dots, l\}$.

Here $W_k$ is shorthand for the chain-indexed component $W_{i_k}$ (cf. the proof of Theorem 1.3 in
Section 4, where $k$ ranges over $\{-m, \dots, l\}$ while $W_j$ is indexed by
$j \in \{0, \dots, K\}$). More substantively, in Step 3 of the proof of Theorem 1.3, when
$k = 0$ and both $\partial U_{i_1} \cap B_R = \emptyset$ and $\partial U_{i_{-1}} \cap B_R = \emptyset$,
the proof deduces $B_R \subset W_{i_0}$ and terminates with $m = l = 0$ (where
$\varphi_{-m} = \varphi_0 \equiv -R$ and $\varphi_{l+1} = \varphi_1 \equiv R$). Whenever $i_0 \neq 0$
— for instance, when $B_R$ is contained entirely inside an inner inclusion $U_1 = W_1$ — one has
$B_R \subset W_1$, so $B_R \not\subset W_0$ holds while $W_0 \cap B_R = \emptyset$ and no interior
interface meets $B_R$.

#### Lean counterexample
* `Papers.arxiv_2206_08291.not_main_theorem1_mmm5600_of_not_subset_W0`
  (`Papers/arxiv_2206_08291/ConcentricCounterexamples.lean`, proved under standard Lean axioms):
  for the curved concentric composite domain $U = B_4(0)$, $U_1 = B_1(0)$ in $\mathbb{R}^2$ at any
  scale $R \in (0, R_0(2, \gamma, \theta, \tau)] \subseteq (0, 1/320]$, one has $B_R(0) \subset U$,
  $B_R(0) \subset W_1 = B_1(0)$ (so $B_R(0) \not\subset W_0 = B_4(0) \setminus B_1(0)$), yet no
  slab stratification of $(W_0, W_1)$ on $B_R(0)$ admits any $k \in \{-m, \dots, l\}$ with
  $(\varphi_k(0'), 0') \in B_R(0)$ (i.e. $|\varphi_k(0')| < R$).

#### Repaired Lean statement
* `Papers.arxiv_2206_08291.composite_interior_slab_coords`
  (`Papers/arxiv_2206_08291/MainTheorems.lean`, proved under standard Lean axioms) states the
  origin-interface tangency conclusion
  `0 ∈ compositeComponent U U_sub (compIdx k) ∧ consCoords (φ k 0) 0 ∈ ball 0 R ∧ tangentialGrad (φ k) 0 = 0`
  under the condition `∀ j : Fin (K + 1), ¬ (ball 0 R ⊆ compositeComponent U U_sub j)` matching
  Step 3 of the proof of Theorem 1.3, and
  `Papers.arxiv_2206_08291.nonvacuous_interior_slab_coords_curved_interface`
  (`Papers/arxiv_2206_08291/CompositeRegularity.lean`) instantiates it on a curved planar disk
  interface passing through the origin.

---

### 3. Corollary 1.5 (Section 1)

#### Compiled source statement
In Corollary 1.5 (the corollary following Theorem 1.4 in Section 1), the statement assumes for
general system dimension $N \ge 1$ that $A_{ij}^{\alpha\beta} : \mathbb{R}^n \to \mathbb{R}$
($1 \le i, j \le N$, $1 \le \alpha, \beta \le n$) satisfies the rank-one Legendre–Hadamard
condition
$$A_{ij}^{\alpha\beta}(x)\, \xi_\alpha \xi_\beta \, \eta^i \eta^j \ge \lambda |\xi|^2 |\eta|^2
\qquad (x \in \mathbb{R}^n,\; \xi \in \mathbb{R}^n,\; \eta \in \mathbb{R}^N)$$
and $\|A_{ij}^{\alpha\beta}\|_{L^\infty(\mathbb{R}^n)} \le \Lambda$, deducing piecewise
$C^{1,\gamma'}$ and interior $L^\infty$ gradient bounds from Theorem 1.3 and Theorem 1.1 of
Y. Y. Li and L. Nirenberg (*Comm. Pure Appl. Math.* **56** (2003), no. 7, 892–925).

In Li and Nirenberg (2003, p. 893, Eq. (1.2)), Theorem 1.1 assumes strong Legendre ellipticity
$$A_{ij}^{\alpha\beta}(x)\, \xi_\alpha^i \xi_\beta^j \ge \lambda |\xi|^2
\qquad (x \in U,\; \xi \in \mathbb{R}^{N \times n}).$$
When $N = 1$, rank-one Legendre–Hadamard ellipticity and strong Legendre ellipticity are equivalent
(`EllipticPDE.isStronglyLegendreElliptic_iff_rankOne_of_scalar`). When $N \ge 2$, piecewise-constant
tensors with jumping null-Lagrangian skew parts can satisfy uniform rank-one Legendre–Hadamard
ellipticity on $\mathbb{R}^n$ while admitting zero-flux interfacial transmission modes whose interior
gradients grow without bound relative to their $L^2$-norm.

#### Lean counterexample
* `Papers.arxiv_2206_08291.not_corollary_1_5_of_rankOneLegendreHadamard`
  (`Papers/arxiv_2206_08291/ConcentricCounterexamples.lean`, proved under standard Lean axioms):
  on the curved concentric composite domain $U = B_4(0)$, $U_1 = B_1(0)$ in $\mathbb{R}^2$ ($n = 2$,
  $N = 2$, $K = 1$) at any scale $R \in (0, R_0(2, \gamma, \theta, 1)]$, the piecewise-constant
  tensor
  $$A_{ij}^{\alpha\beta}(x) = \delta_{ij}\delta_{\alpha\beta}
    + s(x)\, \varepsilon_{ij}\varepsilon_{\alpha\beta}, \qquad
    s(x) = \begin{cases} +1 & \text{if } |x| < 1, \\ -1 & \text{if } |x| \ge 1, \end{cases}$$
  satisfies global rank-one Legendre–Hadamard ellipticity on $\mathbb{R}^2$ with $\lambda = \Lambda = 1$
  and $\|A_{ij}^{\alpha\beta}\|_{C^{\gamma'}(\mathrm{int}(W_k))} \le 1$, yet the exact homogeneous
  $W^{1,2}(B_4(0); \mathbb{R}^2)$ weak solutions
  $$u_m(x) = \begin{cases} (\mathrm{Re}\, z^m,\, -\mathrm{Im}\, z^m) & |x| \le 1, \\
    (\mathrm{Re}\, z^{-m},\, \mathrm{Im}\, z^{-m}) & |x| > 1 \end{cases}
    \qquad (z = x_1 + i x_2)$$
  satisfy $\partial_\alpha(A_{ij}^{\alpha\beta}\partial_\beta u_m^j) = 0$ weakly on $B_4(0)$ with
  uniformly bounded $L^2(B_4(0))$-norm while $|Du_m(x)| = m |x|^{m-1}$ on $B_1(0) \subset U_1$,
  ruling out any uniform interior gradient or piecewise $C^{1,\gamma'}$ bound as $m \to \infty$.

#### Repaired Lean statements
In `Papers/arxiv_2206_08291/CompositeRegularity.lean` (invoking the curated `PaperLib` megatheorem
`PaperLib.EllipticPDE.liNirenberg_piecewise_c1Holder` for Theorem 1.1 of Li and Nirenberg, 2003):
* `Papers.arxiv_2206_08291.composite_piecewise_c1Holder_of_stronglyLegendre` and
  `Papers.arxiv_2206_08291.composite_piecewise_c1Holder_interior_of_stronglyLegendre` establish
  Corollary 1.5 for arbitrary $N \ge 1$ under strong Legendre ellipticity
  (`EllipticPDE.IsStronglyLegendreElliptic`).
* `Papers.arxiv_2206_08291.composite_piecewise_c1Holder_scalar_of_rankOneLegendreHadamard`
  establishes Corollary 1.5 verbatim under rank-one Legendre–Hadamard ellipticity
  (`EllipticPDE.IsRankOneLegendreHadamard`) in the scalar case $N = 1$.

## Source & Attribution

- **Title**: *A geometric result for composite materials with $C^{1,\gamma}$-boundaries*
- **Author(s)**: Youchan Kim, Pilsoo Shin
- **Copyright**: Copyright © 2022 Youchan Kim, Pilsoo Shin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.08291 (`arXiv:2206.08291v1`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2206.08291v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, coordinate-transformation lemmas, remarks, composite
chain decompositions, main interior and boundary $C^{1,\gamma}$ slab-coordinate theorems, and
divergence-form elliptic regularity corollaries of `arXiv:2206.08291v1` inside
`namespace Papers.arxiv_2206_08291`:

1. **Proved under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):
   - **Section 1 & Section 3 geometric theory**: $(C^{1,\gamma}, R, \theta)$-domains
     (`IsC1GammaDomain`), composite $(C^{1,\gamma}, R, \theta)$-domains
     (`IsCompositeC1GammaDomain`), component partitions $U = \bigsqcup_{j=0}^K W_j$, Reifenberg flat
     domains and normal opposition (`PaperLib.Geometry.Euclidean.ReifenbergFlat.Defs`,
     `PaperLib.Geometry.Euclidean.ReifenbergFlat.DisjointNormals`, following Jang and Kim,
     *Calc. Var. Partial Differential Equations* **57** (2018), Art. 63, Lemmas 2.4–2.5),
     two-sided descending subdomain chain decompositions (`CompositeChainDecomp`), the main interior
     and boundary $C^{1,\gamma}$ slab-coordinate theorems (`composite_interior_slab_coords`,
     `composite_boundary_slab_coords`), the almost-everywhere slab-indicator expansion
     (`slab_piecewise_coeff_ae_eq`), and the local $C^{1,\gamma}$ stratification bridge
     (`IsCompositeC1GammaDomain.isLocallyStratifiedC1Gamma`).
   - **Section 2 implicit-graph coordinate theory**: global continuation of local rotated implicit
     graphs (`exists_rotated_graph_of_implicit`, `exists_rotated_graph_of_implicit_full`),
     tangent-frame $C^{1,\gamma}$ graph and epigraph flattening
     (`exists_tangentFrame_graph_of_small_holder`, `exists_tangentFrame_epigraph_of_small_holder`),
     and opposite-normal subgraph alignment (`exists_graph_in_standardFrame_of_close_normal`,
     `exists_subgraph_in_standardFrame_of_opposite_normal`).
   - **Curved intended-domain witnesses and statement-discrepancy counterexamples**: curved planar
     disk $(C^{1,\gamma}, r_0, \theta)$-domains and two-phase composite domains in $\mathbb{R}^2$,
     together with the counterexamples documented in `## Formalization Notes`.

2. **Published external theorem dependency (`PaperLib` megatheorem) for Corollary 1.5**:
   - The elliptic PDE regularity corollaries (`composite_piecewise_c1Holder_of_stronglyLegendre`,
     `composite_piecewise_c1Holder_interior_of_stronglyLegendre`, and
     `composite_piecewise_c1Holder_scalar_of_rankOneLegendreHadamard`) and the PDE non-vacuity
     witness (`nonvacuous_composite_piecewise_c1Holder_curved_inclusion`) in
     `Papers/arxiv_2206_08291/CompositeRegularity.lean` invoke the curated `PaperLib` megatheorem
     `PaperLib.EllipticPDE.liNirenberg_piecewise_c1Holder` (defined in
     `PaperLib/Analysis/PDE/LiNirenbergComposite.lean`), formalizing Theorem 1.1 of Y. Y. Li and
     L. Nirenberg, *"Estimates for elliptic systems from composite material"*,
     *Comm. Pure Appl. Math.* **56** (2003), no. 7, 892–925. All other declarations in
     `Papers/arxiv_2206_08291/` depend only on standard Lean axioms (`propext`,
     `Classical.choice`, `Quot.sound`).

Three statement discrepancies in `arXiv:2206.08291v1` (connectedness vs. zero-locus inclusion
in Lemmas 2.3–2.4, the single-component exclusion condition in Equation (1.6) of
Theorem 1.3, and strong Legendre vs. rank-one Legendre–Hadamard ellipticity for $N \ge 2$ in
Corollary 1.5) are documented with compiling Lean counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Architecture

### Reusable Upstream Prerequisites (`PaperLib/`)
- `PaperLib/Geometry/Euclidean/ReifenbergFlat/Defs.lean`: Euclidean coordinate splitting,
  orthogonal frame coordinates, $(\delta, r_0)$-Reifenberg flat frames and domains, regular openness
  $\partial(\mathbb{R}^n \setminus \overline{U}) = \partial U$, and exterior-closure complementation.
- `PaperLib/Geometry/Euclidean/ReifenbergFlat/DisjointNormals.lean`: universal Reifenberg
  threshold $\delta_1(n) \in (0, 1/16)$, Jang–Kim normal opposition for disjoint Reifenberg flat
  domains, and three-domain ball exclusion.
- `PaperLib/Analysis/PDE/PiecewiseHolder.lean`: guarded subset Hölder and $C^{1,\gamma'}$
  norms, interior margin subdomains $U_\varepsilon$, locally stratified $C^{1,\gamma}$ partitions
  (`EllipticPDE.IsLocallyStratifiedC1Gamma`), topological slab non-crossing, strong Legendre vs.
  rank-one Legendre–Hadamard ellipticity, and weak divergence-form elliptic systems on
  `TauCeti.W1p`.
- `PaperLib/Analysis/PDE/LiNirenbergComposite.lean`: Li–Nirenberg piecewise
  $C^{1,\gamma'}$ regularity pillar (`PaperLib.EllipticPDE.liNirenberg_piecewise_c1Holder`),
  fixed-medium and scalar ($N = 1$) corollaries, affine and constant base cases proved under
  standard Lean axioms, and planar surface-wave counterexample to rank-one Legendre–Hadamard
  ellipticity for $N = 2$.

### Paper Formalization (`Papers/arxiv_2206_08291/`)
- `Papers/arxiv_2206_08291/Defs.lean`: Definitions 1.1–1.2, Remark 3.4, Lemma 3.9, and explicit
  scale thresholds $R_1, R_2, R_3, R_4, R_0$.
- `Papers/arxiv_2206_08291/ImplicitGraph.lean`: Lemmas 2.1 and 2.2.
- `Papers/arxiv_2206_08291/FrameGraphTransition.lean`: Lemmas 2.3–2.8, Remarks 2.6 and 2.9,
  and Lemmas 2.3–2.4 counterexamples.
- `Papers/arxiv_2206_08291/CompositeDecomposition.lean`: Reifenberg-level Lemmas 3.8, 3.10, 3.11,
  3.12, and Remark 3.13.
- `Papers/arxiv_2206_08291/ReifenbergBridge.lean`: Lemmas 3.2, 3.3, 3.5, 3.6, and 3.7, together
  with composite $(C^{1,\gamma}, 80R, \theta)$-domain upgrades of Lemmas 3.8, 3.10–3.12, and
  Remark 3.13.
- `Papers/arxiv_2206_08291/ConcentricCounterexamples.lean`: curved Euclidean disk and two-phase
  composite witnesses in $\mathbb{R}^2$ and counterexamples for Theorem 1.3 (Equation (1.6)) and
  Corollary 1.5.
- `Papers/arxiv_2206_08291/MainTheorems.lean`: Theorems 1.3 and 1.4 and the almost-everywhere
  slab-indicator formula following Theorem 1.4 in Section 1.
- `Papers/arxiv_2206_08291/CompositeRegularity.lean`: stratification bridge
  `IsCompositeC1GammaDomain.isLocallyStratifiedC1Gamma`, Corollary 1.5 ($N \ge 1$ under strong
  Legendre ellipticity and $N = 1$ under rank-one Legendre–Hadamard ellipticity, via
  `PaperLib.EllipticPDE.liNirenberg_piecewise_c1Holder`), and curved intended-domain non-vacuity
  demonstrations.

## Source-to-Lean Correspondence

| Compiled Source Item (`arXiv:2206.08291v1`) | Lean Declaration(s) (`Papers.arxiv_2206_08291`) | Module |
|:--- |:--- |:--- |
| Definition 1.1 (Section 1) | `IsC1GammaDomain` | `Defs.lean` |
| Definition 1.2 & Equations (1.1)–(1.2) (Section 1) | `IsCompositeC1GammaDomain`, `compositeFamily`, `compositeExtendedFamily`, `compositeComponent` | `Defs.lean` |
| Theorem 1.3, Equations (1.3)–(1.6) (Section 1 & Section 4) | `composite_interior_slab_coords`, `radiusR0_mem_Ioc` (counterexample: `not_main_theorem1_mmm5600_of_not_subset_W0`) | `MainTheorems.lean`, `Defs.lean`, `ConcentricCounterexamples.lean` |
| Theorem 1.4, Equations (1.7)–(1.10) (Section 1 & Section 4) | `composite_boundary_slab_coords` | `MainTheorems.lean` |
| Piecewise slab formula (Section 1, following Theorem 1.4) | `slab_piecewise_coeff_ae_eq` | `MainTheorems.lean` |
| Corollary 1.5 (Section 1) | `composite_piecewise_c1Holder_of_stronglyLegendre`, `composite_piecewise_c1Holder_interior_of_stronglyLegendre`, `composite_piecewise_c1Holder_scalar_of_rankOneLegendreHadamard` (counterexample: `not_corollary_1_5_of_rankOneLegendreHadamard`) | `CompositeRegularity.lean`, `ConcentricCounterexamples.lean` |
| Lemma 2.1 (Section 2) | `exists_rotated_graph_of_implicit`, `exists_rotated_graph_of_implicit_full` | `ImplicitGraph.lean` |
| Lemma 2.2 (Section 2) | `exists_tangentFrame_graph_of_small_holder` | `ImplicitGraph.lean` |
| Lemma 2.3 (Section 2) | `frameGraphUpper_eq_of_isPreconnected_same_orientation`, `frameGraphUpper_eq_of_graphSurface_eq_same_orientation` (counterexample: `not_ppp1000_without_zeroLocus_inclusion`) | `FrameGraphTransition.lean` |
| Lemma 2.4 (Section 2) | `frameGraphUpper_eq_lower_of_isPreconnected_opposite_orientation`, `frameGraphUpper_eq_lower_of_graphSurface_eq_opposite_orientation` (counterexample: `not_ppp7000_without_zeroLocus_inclusion`) | `FrameGraphTransition.lean` |
| Lemma 2.5 (Section 2) | `exists_tangentFrame_epigraph_of_small_holder` | `FrameGraphTransition.lean` |
| Remark 2.6 (Section 2) | `exists_tangentFrame_epigraph_of_small_holder_in_frame` | `FrameGraphTransition.lean` |
| Lemma 2.7 (Section 2) | `exists_graph_in_standardFrame_of_close_normal` | `FrameGraphTransition.lean` |
| Lemma 2.8 (Section 2) | `exists_subgraph_in_standardFrame_of_opposite_normal` | `FrameGraphTransition.lean` |
| Remark 2.9 (Section 2) | `exists_subgraph_in_frame_of_opposite_normal` | `FrameGraphTransition.lean` |
| Definition 3.1 (Section 3) | `EuclideanGeometry.IsReifenbergFlatDomain` | `PaperLib/Geometry/Euclidean/ReifenbergFlat/Defs.lean` |
| Lemma 3.2 (Section 3) | `reifenberg_disjoint_normals_almost_opposite` | `ReifenbergBridge.lean` |
| Lemma 3.3 (Section 3) | `three_disjoint_reifenberg_ball_empty` | `ReifenbergBridge.lean` |
| Remark 3.4 (Section 3) | `IsC1GammaDomain.compl_closure` | `Defs.lean` |
| Lemma 3.5 (Section 3) | `exists_tangentFrame_c1Gamma_graph` | `ReifenbergBridge.lean` |
| Lemma 3.6 (Section 3) | `IsC1GammaDomain.isReifenbergFlatDomain`, `IsCompositeC1GammaDomain.isCompositeReifenbergFamily` | `ReifenbergBridge.lean` |
| Lemma 3.7 (Section 3) | `exists_disjoint_c1Gamma_subgraph`, `exists_disjoint_c1Gamma_subgraph_in_frame` | `ReifenbergBridge.lean` |
| Lemma 3.8 (Section 3) | `composite_three_intersect_ball_imp_inter_nonempty` | `ReifenbergBridge.lean` |
| Lemma 3.9 (Section 3) | `pairwise_disjoint_compositeComponent`, `iUnion_compositeComponent_eq` | `Defs.lean` |
| Lemma 3.10 (Section 3) | `composite_proper_subset_decomp` | `ReifenbergBridge.lean` |
| Lemma 3.11 (Section 3) | `composite_minimal_cover_decomp` | `ReifenbergBridge.lean` |
| Lemma 3.12 (Section 3) | `CompositeChainDecomp`, `composite_chain_decomp` | `CompositeDecomposition.lean`, `ReifenbergBridge.lean` |
| Remark 3.13 (Section 3) | `composite_piecewise_coeff_eq`, `CompositeChainDecomp.piecewise_coeff_eq` | `ReifenbergBridge.lean`, `CompositeDecomposition.lean` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --root Papers
```
