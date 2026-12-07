# Discrete Curvature on Graphs from the Effective Resistance (`arXiv:2201.06385v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Karel Devriendt and Renaud Lambiotte, *Discrete curvature on graphs from the effective resistance* (`arXiv:2201.06385v3`, *Journal of Physics: Complexity* **3** (2022) 025008).

## Formalization Notes

- **Paper**: Karel Devriendt and Renaud Lambiotte, *Discrete curvature on graphs from the effective resistance*, `arXiv:2201.06385v3` (`https://arxiv.org/abs/2201.06385`; *J. Phys. Complex.* 3 (2022) 025008, DOI: `10.1088/2632-072x/ac730d`).
- **Compiled TeX source**: `main_arXiv.tex`.

Four statement discrepancies and typographical notes in `main_arXiv.tex` were identified during formalization. Each is accompanied by a compiling counterexample on a finite connected simple graph satisfying all standing assumptions of the paper together with the amended theorem proved under standard Lean axioms.

---

### 1. Equality Condition in Proposition 3 and Section 4.2.3 Summary (`main_arXiv.tex`, lines 411–414 and 421)

- **Compiled statement**: Proposition 3 (lines 411–414) states that the Forman–Ricci curvature with respect to unit weights satisfies $\kappa^{(FR)}_{ij}/\omega_{ij} \le \kappa_{ij}$, *"with equality if and only if $(i,j)$ is a cut link"*, and the Section 4.2.3 Summary display (line 421) writes $\kappa^{(OR)}_{ij} \ge \kappa_{ij} \ge \kappa^{(FR)}_{ij}/\omega_{ij}$ *"with equality for cut links"*.
- **Analysis**: In Appendix D.3 (lines 852–860), the authors evaluate $\kappa^{(FR)}_{ij} = 4 - d_i - d_j$ for unit weights and obtain $\kappa^{(FR)}_{ij}/\omega_{ij} \le \kappa_{ij}$ directly from the lower bound $(4 - d_i - d_j)/\omega_{ij} \le \kappa_{ij}$ of Property 3 (lines 241–244). By Property 3, equality in $(4 - d_i - d_j)/\omega_{ij} \le \kappa_{ij}$ holds if and only if **all links incident to $i$ and $j$** are cut links — whereas $(i,j)$ itself being a cut link suffices for the Ollivier–Ricci equality $\kappa^{(OR)}_{ij} = \kappa_{ij}$ (Proposition 2), it does not suffice for $\kappa^{(FR)}_{ij}/\omega_{ij} = \kappa_{ij}$ when $i$ or $j$ also lies on a cycle.
- **Counterexample (`CurvatureComparison.lean`)**: On the connected $4$-node paw graph on `Fin 4` (triangle $\{0,1,2\}$ together with the pendant bridge $\{2,3\}$ and unit link weights $c = 1$), the link $\{2,3\}$ is a cut link with $\omega_{23} = 1$, $d_2 = 3$, $d_3 = 1$, $p_2 = -1/6$, and $p_3 = 1/2$. Here $\kappa^{(FR)}_{23}/\omega_{23} = (4 - 3 - 1)/1 = 0$, while $\kappa_{23} = 2(-1/6 + 1/2)/1 = 2/3 \ne 0$. Formalized in `Papers.arxiv_2201_06385.not_frcCurvature_div_eq_linkCurvature_iff_isBridge` and `Papers.arxiv_2201_06385.exists_fin4_bridge_curvature_comparison_witness`.
- **Amended statement (`CurvatureComparison.lean`)**: `Papers.arxiv_2201_06385.weightedFormanRicci_div_eq_linkCurvature_iff` and `Papers.arxiv_2201_06385.curvature_comparison_summary` prove that $\kappa^{(FR)}_{ij}/\omega_{ij} = \kappa_{ij}$ holds if and only if every link incident to $i$ and every link incident to $j$ is a cut link.

---

### 2. Off-Diagonal Resistance Velocity in Section 5.2, Example 1 (`main_arXiv.tex`, line 512)

- **Compiled statement**: In Section 5.2, Example 1 (*node transitive graphs*, line 512), substituting $p_i = 1/n$ into the resistance Ricci flow $\frac{d\omega_{ij}}{dt} = -2(p_i + p_j)$ (Equation (13), line 478), the text writes *"from (13) we find that $d\omega_{ij}/dt = -2/n$ is equal for all pairs of nodes"*.
- **Analysis**: On an $n$-node connected vertex-transitive graph with uniform positive link weights, $p_i = p_j = 1/n$ for all $i \ne j$, so $-2(p_i + p_j) = -2(1/n + 1/n) = -4/n$. The immediately following Laplacian Riccati equation $\frac{dQ}{dt} = \frac{2}{n}Q^2$ and closed-form trajectory $Q(t) = [I - \frac{2}{n}t Q_0]^\dagger Q_0$ on lines 512–515 are unaffected, since $2Q\,\mathrm{diag}(\mathbf{p})\,Q = 2Q(\frac{1}{n}I)Q = \frac{2}{n}Q^2$.
- **Counterexample (`RicciFlowSolutions.lean`)**: On the connected vertex-transitive complete graph $K_3$ (`⊤ : SimpleGraph (Fin 3)`, $n = 3$, unit link weights $c = 1$), $p_0 = p_1 = 1/3$ and `resistanceRicciFlowRHS N 0 1 = -4 / 3 ≠ -2 / 3`. Formalized in `Papers.arxiv_2201_06385.not_nodeTransitive_resistanceRicciFlowRHS_eq_neg_two_div_card` and `Papers.arxiv_2201_06385.exists_K3_ricciFlow_and_errata_witness`.
- **Amended statement (`RicciFlowSolutions.lean`)**: `Papers.arxiv_2201_06385.nodeTransitive_resistanceRicciFlowRHS_of_ne` proves `resistanceRicciFlowRHS (weightedResistorNetwork G (fun _ ↦ c)) i j = -4 / (Fintype.card V : ℝ)` for all $i \ne j$.

---

### 3. Transposed Outer Product When Repeating Equation (19) in Appendix B (`main_arXiv.tex`, line 669)

- **Compiled statement**: Appendix A.2 (Equation (19), line 630) states $Q\Omega = -2I + 2\mathbf{p}\mathbf{u}^T$. When Appendix B repeats Equation (19) at line 669, the outer-product factors are written in reverse order as $Q\Omega = -2I + 2\mathbf{u}\mathbf{p}^T$.
- **Analysis**: Since $Q$ and $\Omega$ are symmetric, $\Omega Q = (Q\Omega)^T = -2I + 2\mathbf{u}\mathbf{p}^T$, whereas $Q\Omega = -2I + 2\mathbf{p}\mathbf{u}^T$. Whenever $\mathbf{p}$ is not constant across nodes, $\mathbf{p}\mathbf{u}^T \ne \mathbf{u}\mathbf{p}^T$. Note that the subsequent off-diagonal derivation of Equation (21) on lines 680–682 uses $(Q\Omega)_{ix} = 2p_i$ ($x \ne i$), which corresponds to the Appendix A.2 formula $Q\Omega = -2I + 2\mathbf{p}\mathbf{u}^T$.
- **Counterexample (`HeatAndVariance.lean`)**: On the $3$-node path graph $P_3$ (`Fin 3` with unit-weight links $\{0,1\}$ and $\{1,2\}$), $\mathbf{p} = (1/2, 0, 1/2)^T$, giving $(Q\Omega)_{0,1} = 2p_0 = 1 \ne 0 = 2p_1 = (-2I + 2\mathbf{u}\mathbf{p}^T)_{0,1}$. Formalized in `Papers.arxiv_2201_06385.exists_P3_curvature_and_errata_witness`.
- **Amended statement (`HeatAndVariance.lean`)**: `Papers.arxiv_2201_06385.laplacianMatrix_mul_resistanceMatrix` proves $Q\Omega = -2I + 2\mathbf{p}\mathbf{u}^T$, and `Papers.arxiv_2201_06385.resistanceMatrix_mul_laplacianMatrix` proves $\Omega Q = -2I + 2\mathbf{u}\mathbf{p}^T$.

---

### 4. Summation Domain in the Squared-Distance Expression for $\sigma^2$ (`main_arXiv.tex`, line 691)

- **Compiled statement**: In Appendix B.1 (line 691), left-multiplying Equation (19) by $\Omega$ and using $\Omega\mathbf{p} = 2\sigma^2\mathbf{u}$ (Equation (22)), the unlabelled display writes
  $$\sigma^2 = \frac{1}{4}\sum_{j \sim i} c_{ij}(\omega_{ix} - \omega_{jx})^2 \quad \text{for any } x \ne i,$$
  summing only over neighbors $j$ of a single node $i$, while the immediately following sentence (line 693) explains that *"$\sigma^2$ is related to the (squared) difference in distance from a node $x$ to the two end points of each link in a graph, independent of $x$."*
- **Analysis**: Evaluating $(\Omega Q \Omega)_{xx} = (-2\Omega + 2\Omega\mathbf{p}\mathbf{u}^T)_{xx} = 4\sigma^2$ via $Q = \sum_{(i,j)\in\mathcal{L}} c_{ij}(\mathbf{e}_i - \mathbf{e}_j)(\mathbf{e}_i - \mathbf{e}_j)^T$ sums over **all links** $(i,j) \in \mathcal{L}$ of the graph (for any node $x \in \mathcal{N}$):
  $$\sigma^2 = \frac{1}{4}\sum_{(i,j)\in\mathcal{L}} c_{ij}(\omega_{ix} - \omega_{jx})^2 = \frac{1}{8}\sum_{i,j\in\mathcal{N}} c_{ij}(\omega_{ix} - \omega_{jx})^2.$$
- **Counterexample (`HeatAndVariance.lean`)**: On $P_3$ (`Fin 3` with unit-weight links $\{0,1\}$ and $\{1,2\}$), $\sigma^2 = 1/2$, whereas at $i = 0$ and $x = 2$ the single-vertex incident sum equals $\frac{1}{4} c_{0,1}(\omega_{0,2} - \omega_{1,2})^2 = \frac{1}{4}(2 - 1)^2 = 1/4 \ne 1/2$. Formalized in `Papers.arxiv_2201_06385.exists_P3_curvature_and_errata_witness`.
- **Amended statement (`HeatAndVariance.lean`)**: `Papers.arxiv_2201_06385.sigmaSq_eq_quarter_sum_sym2_sq` and `Papers.arxiv_2201_06385.sigmaSq_eq_eighth_sum_sq` prove both global link-sum and ordered-pair-sum identities for every $x \in \mathcal{N}$.

---

### 5. Domain and Regularity Guards

- `ExamplesAndSymmetry.lean`: `nodeCurvature_of_isEdgeTransitive` includes `[Nontrivial V]` so that the link count $m$ in the denominator $2m$ is nonzero (matching Property 7 on connected edge-transitive graphs with links).
- `EuclideanRandomGraphs.lean`: `sampleHeuristicCurvature` sums over neighbors $y \in \omega \cap \mathbb{D} \cap B(x, r)$ with $y \ne x$, matching simple graphs without self-loops (`main_arXiv.tex`, lines 164, 445, 886).
- `OllivierCurvature.lean`: `resistanceOllivierRicci` and `resistanceLLYCurvature` explicitly evaluate to $0$ on the diagonal $i = j$ (`resistanceOllivierRicci_self`, `resistanceLLYCurvature_self`), and `resistanceOllivierRicci_def` / `resistanceLLYCurvature_def` take $i \ne j$ so the quotient by $\omega_{ij}$ is only formed for distinct vertices where $\omega_{ij} > 0$.

## Source & Attribution

- **Title**: *Discrete curvature on graphs from the effective resistance*
- **Author(s)**: Karel Devriendt, Renaud Lambiotte
- **Copyright**: Copyright © 2022 Karel Devriendt, Renaud Lambiotte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.06385 (`arXiv:2201.06385v3`, staged revision `arXiv:2201.06385v3` in `main_arXiv.tex`); DOI: https://doi.org/10.1088/2632-072x/ac730d; J. Phys. Complex. 3 (2022) 025008
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2201_06385` across the 13 modules in `Papers/arxiv_2201_06385/`. Every mathematical definition, theorem, proposition, property, corollary, analytical example, and appendix proof in `main_arXiv.tex` (`arXiv:2201.06385v3`) is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture or preprint hypotheses.

Non-theorem empirical simulation plots in the paper have the following formalization boundary:
- **Section 3.1, Example 4 & Figure 3 (Erdős–Rényi binned sample plots)**: Figure 3 reports binned empirical averages over $10^4$ sampled Erdős–Rényi graphs on $n = 10^3$ nodes; the analytical extreme and structural regimes explained in Example 4 ($2$-node paths with $\kappa = 2$ and $p = 1/2$, trees with $p_i = 1 - d_i/2$, and the dense limit $K_n$ at $\rho = 1$ with $p_i = 1/n$ and $\kappa_{ij} = 2$) are proved in `ExamplesAndSymmetry.lean`.
- **Section 4.3 & Figures 4–5 (Euclidean random graph empirical histograms)**: Figures 4–5 compare $100$-sample finite-disc empirical histograms against the theoretical heuristic model; the underlying Poisson point process ERG model, circular-segment and flat-boundary overlap geometry, Slivnyak–Mecke expected degree and expected heuristic curvature integral (Equations (11)–(12) and Equations (25)–(27)), and all three boundary-distance regimes (including vanishing expected curvature in the bulk $D \ge 2r$, strict negativity at the near-boundary transition, and strict positivity at $D = 0$) are proved in `EuclideanRandomGraphs.lean`.

## Module Map

| Module | Paper sections | Main formalized content |
|:--- |:--- |:--- |
| `Papers/arxiv_2201_06385/Basic.lean` | §§2.2, 3; App. A.1–A.2 | Weighted simple-graph resistor networks, Laplacian rank/nullity ($\mathrm{null}(Q) = \beta$, $\mathrm{rank}(Q) = n - \beta$), Moore–Penrose quadratic form for $\omega_{ij}$, Theorem 1 (resistance metric), Rayleigh monotonicity, Property 1 ($0 < c_{ij}\omega_{ij} \le 1$, bridge characterization, Foster's theorem), Definitions 1–2 ($p_i$ and $\kappa_{ij}$), Properties 2–3, and conductance scaling. |
| `Papers/arxiv_2201_06385/SpanningTrees.lean` | §2.2 | Weighted random spanning trees and spanning forests, independent component factorization, and Theorem 2 ($c_{ij}\omega_{ij} = \Pr[(i,j) \in \mathbf{T}]$). |
| `Papers/arxiv_2201_06385/CutBoundsAndCombCurvature.lean` | §4.2.1; App. A.1–A.2, D.1 | Cycle bound $\sum_{e \in C} c_e \omega_e \le \lvert C \rvert - 1$, cut/bond bound $\sum_{e \in K} c_e \omega_e \ge 1$ with single-bridge equality criterion, vertex-component cuts, surface combinatorial curvature (with discrete Gauss–Bonnet), and Equation (8) ($p_i = \mathbb{E}[p_i^{(co)}(\mathbf{T})]$). |
| `Papers/arxiv_2201_06385/BoundsAndCutNodes.lean` | §3; App. A.2–A.3 | Lower-bound equality characterizations in Properties 2–3, Property 4 ($1 - d_i/2 \le p_i \le 1 - \beta(G_i \setminus \{i\})/2$ and bridge equality), Property 5 (cut nodes satisfy $p_i \le 0$, with $p_i = 0 \iff d_i = 2$), Corollary 1 (Fiedler's cut-node path-graph dichotomy), and Property 6 (stronger link curvature bounds and equality). |
| `Papers/arxiv_2201_06385/HeatAndVariance.lean` | §3.2, §4.2.3; App. A.2, B.1–B.5 | $Q\Omega = -2I + 2\mathbf{p}\mathbf{u}^T$, distance-difference and neighbor-pair identities, $\sigma^2$ link-sum identity, equilibrium characterization, Bapat's $\Omega^{-1}$, Steinerberger relation, Fiedler's isometric hyperacute simplex embedding and circumsphere ($\lVert\varphi(p) - \varphi(i)\rVert^2 = \sigma^2$), variational maximization of $\frac{1}{2}\mathbf{f}^T\Omega\mathbf{f}$, and Proposition 1 (heat-diffusion average-distance and variance limits). |
| `Papers/arxiv_2201_06385/ExamplesAndSymmetry.lean` | §§3.1, 4.1; App. C | Weighted trees, path graphs, cycle graphs, complete graphs, hypercubes, all five Platonic graphs ($p_i = 1/n > 0$, $\kappa_{ij} = 2\rho > 0$), Biggs's Laplacian automorphism criterion, shifted-Laplacian pseudoinverse equivariance, Godsil–Royle bipartite orbit theorem, Cayley/circulant graphs, and Property 7. |
| `Papers/arxiv_2201_06385/InfiniteCurvature.lean` | §4.1 | Free effective resistance and curvature on locally finite infinite graphs via Rayleigh-monotone finite exhaustions, negative constant curvature on infinite $d$-regular trees ($d > 2$), torus/box resistance bounds, and edge-transitivity of the square, triangular, and hexagonal lattices. |
| `Papers/arxiv_2201_06385/ConstantCurvatureLattices.lean` | §4.1 | Finite periodic square, triangular, and hexagonal tori and zero constant node and link resistance curvature ($c\omega_{ij} = 2/d$, $p_i = 0$, $\kappa_{ij} = 0$) on all three infinite regular planar tilings. |
| `Papers/arxiv_2201_06385/OllivierCurvature.lean` | §4.2.2; App. D.2 | Effective-resistance metric wrapper, lazy and degree-normalized lazy random walks, primal coupling and Kantorovich–Rubinstein bounds for $W_1$, Proposition 2 ($\kappa^{(OR)}_{ij} \ge \kappa_{ij}$ with equality on cut links), and Lin–Lu–Yau curvature ($\kappa^{(LLY)}_{ij} \ge 2(p_i/k_i + p_j/k_j)/\omega_{ij}$). |
| `Papers/arxiv_2201_06385/CurvatureComparison.lean` | §4.2.3; App. D.3 | Weighted Forman–Ricci curvature, Proposition 3 ($\kappa^{(FR)}_{ij}/\omega_{ij} \le \kappa_{ij}$, paw-graph counterexample to single-cut equality, and sharp all-incident-bridges equality), inverse-degree normalization, and two-sided comparison summary. |
| `Papers/arxiv_2201_06385/EuclideanRandomGraphs.lean` | §4.3; App. E | Circular-segment area $A(t)$ and chord derivative, half-plane disk overlap $S(D)$, Poisson point process ERG model, Slivnyak–Mecke expected degree and expected heuristic resistance curvature formula, and bulk ($D \ge 2r$), near-boundary ($r \le D \le 2r$), and boundary ($0 \le D \le r$) regimes. |
| `Papers/arxiv_2201_06385/RicciFlow.lean` | §§5.1–5.2; App. F | Resistance Ricci flow $d\omega_{ij}/dt = -2(p_i + p_j)$, Proposition 4 (structured gradient flow of $\mathrm{tr}(\frac{1}{2}\Omega Q\Omega) = 2n\sigma^2$ on symmetric hollow matrices and strict dissipation), Proposition 5 (equivalence with $dQ/dt = 2Q\,\mathrm{diag}(\mathbf{p})\,Q$), link-weight ODE, and degree-normalized Ricci flow. |
| `Papers/arxiv_2201_06385/RicciFlowSolutions.lean` | §5.2 | Node-transitive Riccati reduction $dQ/dt = \frac{2}{n}Q^2$, closed-form trajectory $Q(t) = [I - \frac{2}{n}t Q_0]^\dagger Q_0$, finite-time blowup at $t = n/(2\mu_{\max})$, and path-graph exact end-link blowup $c(t) = c_0/(1 - c_0 t)$ and effective-resistance collapse $\omega(t) \to 0$. |
