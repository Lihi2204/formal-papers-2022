# Random Graph Embeddings with General Edge Potentials (`arxiv-2205.09049`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Random graph embeddings with general edge potentials*
- **Author(s)**: Jason Cantarella, Tetsuo Deguchi, Clayton Shonkwiler, Erica Uehara
- **Copyright**: Copyright © 2022 Jason Cantarella, Tetsuo Deguchi, Clayton Shonkwiler, Erica Uehara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.09049 (`arXiv:2205.09049v1`); arXiv cond-mat.stat-mech (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, and corollaries of Cantarella, Deguchi, Shonkwiler, and Uehara, *Random graph embeddings with general edge potentials* (`arXiv:2205.09049v1`, compiled source `general-potentials.tex`), including the linear algebra appendix (Appendix A), graph-theoretic chain spaces and inner products (Section 2), Tjur conditional distributions and graph compatibility (Section 3), means and block-Kronecker covariance structure (Section 4), expected radius of gyration for phantom networks, cycle graphs, freely jointed rings, and Gaussian rings (Section 5), chain maps and pushforward expectation identities (Section 6), and graph subdivisions, phantom-network projections, the subdivided $\alpha$-graph ($K_4$), and freely jointed networks (Section 7).

All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture assumptions.

Five minor discrepancies in the source preprint (missing isotropy/nondegeneracy in Corollary 31, reversed asymptotic direction in Corollary 32, missing continuity of $g$ in Lemma 36, missing ambient-dimension factor $d = 3$ in Corollary 53, and a missing non-vanishing condition in Claim 66 / Theorem 65) are documented in [Formalization Notes](#formalization-notes), accompanied by formalized counterexamples and sharp repaired theorems.

The empirical 6-dimensional numerical integration versus Markov-chain Monte Carlo comparison plotted in Figure 4 (`general-potentials.tex:1893–1908`) is an empirical simulation study rather than a mathematical theorem and is not formalized, though the underlying centered $K_4$ parametrization and edge-displacement formulas (`general-potentials.tex:1885–1892`) are formalized in `Applications.lean`.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2205_09049`)

- `Papers/arxiv_2205_09049.lean` — Top-level entry point re-exporting all 12 modules.
- `Papers/arxiv_2205_09049/LinearAlgebra.lean` — Appendix A: `Hom(V, W)` lexicographic basis, induced pullback maps `F*`, Kronecker products and mixed-product identity, annihilators, adjoints, orthogonal decompositions, Frobenius inner products, nonstandard inner products, and Moore–Penrose pseudoinverse identities.
- `Papers/arxiv_2205_09049/Defs.lean` — Section 2: `DirectedMultigraph`, vertex/edge chain spaces `VC` and `EC`, boundary operator `bdy`, `loopSpace`, graph `laplacian`, vertex positions `VP`, edge displacements `ED`, and `bdyStar`.
- `Papers/arxiv_2205_09049/InnerProducts.lean` — Section 2: Laplacian-induced inner product on `VC`, weighted Frobenius inner products on `VP` and `ED`, `centeredSubspace`, inconsistency space `ID`, Moore–Penrose inverse `(bdyStar G d).moorePenroseInverse`, and subspace decompositions (`im ∂* ⊕ ID = ED`).
- `Papers/arxiv_2205_09049/Probability.lean` — Section 3: `IsAdmissibleMeasure`, `IsGraphCompatible`, Tjur conditional measures `condDist` and `condDistZero`, continuous-density disintegration (`disintegration_with_density`), concentration on `im ∂*`, pushforward decomposition (`tjurDecomposition_map`), and `O(d)`-invariance (`disintegration_orthInvariant`).
- `Papers/arxiv_2205_09049/ProbabilityModels.lean` — Section 3: Joint independent edge measures `jointEdgeMeasure`, compatibility for radial densities (`compatibility_for_joint_distributions`), repaired Gaussian phantom network (`compatibility_gaussian_phantom`, `compatibility_stdGaussian_phantom`) and Boltzmann potential (`compatibility_boltzmann`) corollaries, freely jointed arm conditioning (`conditional_probability_for_arms`, `conditional_probability_for_arms_vec`), and freely jointed ring compatibility (`freely_jointed_ring_compatible`).
- `Papers/arxiv_2205_09049/CovarianceTheory.lean` — Sections 4–5: `O(d)`-invariant mean vanishing, block-Kronecker covariance structure (`covMatrix_eq_kronecker_of_isOrthInvariantVP`, `covMatrix_eq_kronecker_of_isOrthInvariantED`), radius of gyration `gyradius`, and Laplacian/trace expectation formulas.
- `Papers/arxiv_2205_09049/MeansVariances.lean` — Section 5: Gaussian phantom network covariance and radius of gyration (`condDistZero_stdGaussian_eq`, `gyradius_phantom_network`), permutation-invariant cycle-graph covariance and radius of gyration (`cycle_graph_gyradius`), freely jointed ring radius of gyration (`freely_jointed_ring_gyradius`), and repaired Gaussian ring radius of gyration (`gaussian_ring_gyradius`, `gaussian_ring_gyradius_three`).
- `Papers/arxiv_2205_09049/ChainMaps.lean` — Section 6: `IsExpressedInTermsOf`, `IsChainMap`, pushforward compatibility (`chainMap_pushforwards`, `chainMap_pushforwards_of_connected`), exact characterization of `f₀*(ker ∂*) = ker (∂')*` (`IsChainMap.map_ker_bdyStar_eq_iff`), repaired chain-map expectation theorem (`chainMaps_and_probability`), and counterexample (`chainMaps_erratum_counterexample`).
- `Papers/arxiv_2205_09049/Subdivisions.lean` — Section 7: `n`-part graph subdivisions (`subdivideGraph`), subdivision chain maps (`subdivideF0`, `subdivideF1`, `isChainMap_subdivide`), cycle-rank preservation, and arm-sum coordinates (`ftc`, `edSubdivideEquiv`).
- `Papers/arxiv_2205_09049/SubdivisionCompatibility.lean` — Section 7: Product Tjur decompositions for subdivided edges and `subdivisions_and_compatibility`.
- `Papers/arxiv_2205_09049/Applications.lean` — Section 7: Flower graph (`flowerGraph`, `isChainMap_flower`), phantom network projection formulas (`phantom_network_edgeChain_sq_norm`, `phantom_network_projections`), subdivided $\alpha$-graph ($K_4$) orthonormal loop basis and edge/junction squared-distance expectations (`alphaSubdiv_phantom_edge_sq_norm`, `alphaSubdiv_phantom_junction_sq_dist`), freely jointed networks (`freely_jointed_network`), and centered $K_4$ parametrization (`alphaCenteredParam`, `range_alphaCenteredParam_eq_centeredSubspace`, `edgeDisp_bdyStar_alphaCenteredParam`).
- `Papers/arxiv_2205_09049/Counterexamples.lean` — Counterexamples to the Gaussian phantom network, Boltzmann potential, Borel-map Tjur pushforward, and Gaussian ring errata (`counterexample_degenerate_gaussian`, `counterexample_anisotropic_gaussian`, `counterexample_boltzmann_cauchy`, `counterexample_tjurDecomposition_borel_map`, `counterexample_gaussian_ring_erratum`), together with the sphere-intersection cycle measure counterexample (`counterexample_sphere_intersection_cycle`).

### Reusable Library Additions (`PaperLib/`)

- `PaperLib/MeasureTheory/Constructions/TjurDecomposition.lean` — Tjur's conditional probability at a point (`IsTjurCondProb`) and Tjur decompositions (`IsTjurDecomposition`), uniqueness, composition, and product properties.
- `PaperLib/MeasureTheory/Constructions/TjurEquivalence.lean` — Equivalence between Tjur decompositions and continuous weak-* disintegration along a map with positive continuous density.
- `PaperLib/Probability/Distributions/RayleighWalk.lean` — Uniform sphere-sum measure (`uniformSphereSumMeasure`), Rayleigh–Treloar piecewise-polynomial density (`rayleighWalkDensity`), continuity, nonnegativity, support, and positivity on $[0, n)$.
- `PaperLib/Probability/Distributions/RayleighWalkFourier.lean` — Fourier inversion proof of Rayleigh's $\operatorname{sinc}$-integral density (`rayleighWalkIntegralDensity`) and identification with `rayleighWalkDensity`.
- `PaperLib/Probability/Distributions/RayleighWalkSubmersion.lean` — Regular-value submersion geometry of the arm-sum map on $(S^2)^n$ over the open ball $B(0, n) \subset \mathbb{R}^3$.
- `PaperLib/Probability/Distributions/RayleighWalkConditioning.lean` — Construction of the conditional measures `rayleighWalkCondMeasure` on $(S^2)^n$ and proof of their Tjur decomposition over $B(0, n)$ for $n \ge 3$.

## Formalization Notes

Below we document five minor mathematical discrepancies identified in the compiled source of Jason Cantarella, Tetsuo Deguchi, Clayton Shonkwiler, and Erica Uehara, *Random graph embeddings with general edge potentials*, `arXiv:2205.09049v1` (`general-potentials.tex`). Each item is repairable: we provide a formalized counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with a sharp repaired theorem used by all downstream results.

---

### 1. Missing isotropy and nondegeneracy in Corollary 31

- **Source location**: Corollary 31 (`general-potentials.tex:793–795`, `arXiv:2205.09049v1`).
- **Source statement**: *"Suppose we have the Gaussian phantom network model of James--Guth, where $\mu$ is the joint distribution of edge displacements distributed according to any mean-zero Gaussians on $\mathbb{R}^d$. Then $\mu$ is admissible and compatible with $G$."*
- **Discrepancy**: The paper's definition of admissibility (Definition 23, `general-potentials.tex:621–635`) requires $O(d)$-invariance of $\mu$, and graph compatibility (Definition 28, `general-potentials.tex:714–716`) requires $\mu_{\mathrm{ID}}$ to have well-defined conditional distributions on an open ball centered at $0$ (in particular, full support around $0$, not singular support at $\{0\}$). Neither holds for arbitrary mean-zero Gaussians on $\mathbb{R}^d$:
  1. A **degenerate** mean-zero Gaussian (e.g., $\delta_0$ with covariance $0$ on each edge of a cycle graph) has $\mu_{\mathrm{ID}} = \delta_0$, which is supported at $\{0\}$ and therefore fails `IsGraphCompatible`.
  2. A **nondegenerate anisotropic** mean-zero Gaussian (e.g., covariance $\operatorname{diag}(1, 2, 1)$ in $\mathbb{R}^3$ on the 3-cycle graph) is not $O(d)$-invariant and therefore fails `IsAdmissibleMeasure`.
- **Formalized counterexamples**:
  - `Papers.arxiv_2205_09049.counterexample_degenerate_gaussian` (`Papers/arxiv_2205_09049/Counterexamples.lean`)
  - `Papers.arxiv_2205_09049.counterexample_anisotropic_gaussian` (`Papers/arxiv_2205_09049/Counterexamples.lean`)
- **Repaired theorems**:
  - `Papers.arxiv_2205_09049.compatibility_gaussian_phantom` (`Papers/arxiv_2205_09049/ProbabilityModels.lean`): holds for independent nondegenerate isotropic mean-zero Gaussians $\mathcal{N}(0, \sigma_e I_d)$ with $\sigma_e > 0$ on every edge $e$.
  - `Papers.arxiv_2205_09049.compatibility_stdGaussian_phantom` (`Papers/arxiv_2205_09049/ProbabilityModels.lean`): special case $\sigma_e = 1$ (standard Gaussian on `ED E d`).

---

### 2. Reversed asymptotic growth condition in Corollary 32 (Boltzmann potentials)

- **Source location**: Corollary 32 (`general-potentials.tex:796–798`, immediately following Corollary 31, `arXiv:2205.09049v1`).
- **Source statement**: *"Suppose that $\mu$ is the joint distribution of independent edge displacements distributed according to any Boltzmann distributions $p_i(x) \sim \exp(-f_i(x))$ where the energy functions $f_i(x)$ are in $O(\|x\|^\alpha)$ for some positive $\alpha$ as $\|x\| \to \infty$. Then $\mu$ is admissible and compatible with $G$."*
- **Discrepancy**: An upper bound $f_i(x) = O(\|x\|^\alpha)$ does not force super-polynomial decay of $\exp(-f_i(x))$ or even integrability/finite first moment. For instance, the radial Cauchy-type energy $f(r) = 2 \log(1 + r^2)$ on $\mathbb{R}^3$ gives a normalized continuous $O(3)$-invariant probability density $p(x) = \pi^{-2}(1 + \|x\|^2)^{-2}$ with $f(r) = O(r^\alpha)$ for every $\alpha > 0$, yet $\int_{\mathbb{R}^3} \|x\| p(x)\,dx = \infty$, so $\mu$ fails the finite first moment condition of admissibility (and also fails rapid decay $o(\|x\|^m)$). The intended hypothesis is a **coercive lower bound** $f_i(r) \ge c_i r^{\alpha_i}$ for large $r$ (i.e., $\Omega(\|x\|^\alpha)$), together with radiality and continuity of $f_i$.
- **Formalized counterexample**:
  - `Papers.arxiv_2205_09049.cauchyEnergy_isBigO` and `Papers.arxiv_2205_09049.counterexample_boltzmann_cauchy` (`Papers/arxiv_2205_09049/Counterexamples.lean`).
- **Repaired theorem**:
  - `Papers.arxiv_2205_09049.compatibility_boltzmann` (`Papers/arxiv_2205_09049/ProbabilityModels.lean`): holds for independent normalized radial Boltzmann distributions $p_e(x) = Z_e^{-1} \exp(-f_e(\|x\|))$ where each $f_e$ is continuous on $[0, \infty)$ and satisfies a coercive lower bound $c_e r^{\alpha_e} \le f_e(r)$ for large $r$ with $c_e > 0$ and $\alpha_e > 0$.

---

### 3. Missing continuity hypothesis on $g$ in Lemma 36

- **Source location**: Lemma 36 (`general-potentials.tex:854–870`, `arXiv:2205.09049v1`).
- **Source statement**: For a continuous map $t : X \to Y$, a decomposition $(\lambda_y, \lambda')$ of $\lambda$ with respect to $t$, a *Borel* map $g : X \to Z$, and a map $s : Z \to Y$ satisfying $s \circ g = t$, the lemma claims that $(g_\sharp \lambda_y, \lambda')$ is a decomposition of $g_\sharp \lambda$ with respect to $s$, asserting in line 860 that $\mu \mapsto g_\sharp \mu$ is weak-$*$ continuous.
- **Discrepancy**: Pushforward $\mu \mapsto g_\sharp \mu$ is weak-$*$ continuous for *continuous* maps $g$, not for arbitrary Borel maps $g$. Taking $X = Y = \mathbb{R}$, $Z = \mathbb{R} \times \mathbb{R}$, $t = \mathrm{id}$, $\lambda = \lambda' = \mathcal{N}(0, 1)$, $\lambda_y = \delta_y$, $g(x) = (x, \mathbf{1}_{\{0\}}(x))$ (Borel measurable), and $s(a, b) = a$ (continuous, with $s \circ g = t$), the pushforward family $y \mapsto g_\sharp \delta_y = \delta_{g(y)}$ fails weak-$*$ continuity at $y = 0$: for a compactly supported continuous bump $f \in \mathcal{K}(\mathbb{R} \times \mathbb{R})$ with $f(0, 1) = 1$ and $f(y, 0) = 0$ for all $y \in \mathbb{R}$, the map $y \mapsto \int f\,d(g_\sharp \delta_y) = \mathbf{1}_{\{0\}}(y)$ is discontinuous at $0$. Every application of the lemma in the paper uses a continuous map $g$ (an orthogonal linear map or linear projection).
- **Formalized counterexample**:
  - `Papers.arxiv_2205_09049.counterexample_tjurDecomposition_borel_map` (`Papers/arxiv_2205_09049/Counterexamples.lean`).
- **Repaired theorems**:
  - `MeasureTheory.IsTjurDecomposition.map_of_continuous` (`PaperLib/MeasureTheory/Constructions/TjurEquivalence.lean`) and `Papers.arxiv_2205_09049.tjurDecomposition_map` (`Papers/arxiv_2205_09049/Probability.lean`): require `Continuous g` and `Continuous s`.

---

### 4. Missing ambient-dimension factor $d = 3$ in Corollary 53

- **Source location**: Corollary 53 (`general-potentials.tex:1189–1198`, `arXiv:2205.09049v1`).
- **Source statement**: For the $e$-edge cycle graph $G$ and the standard Gaussian $\mu$ on $\mathrm{ED} = (\mathbb{R}^3)^e$, the corollary states $\langle R_g^2 \rangle_{\nu_G} = (e^2 - 1)/(12 e)$ with proof claiming $\lambda = \langle \|W(\mathbf{e}_i)\|^2 \rangle_{\mu_G} = (e - 1)/e$.
- **Discrepancy**: Each edge displacement in $\mathbb{R}^3$ has $d = 3$ independent standard normal coordinates, so under the conditional standard Gaussian $\mu_G$ on $\operatorname{im} \partial^* \subset (\mathbb{R}^3)^e$, the expected squared edge length is
  $$\lambda = \mathbb{E}_{\mu_G}[\|W(\mathbf{e}_i)\|^2] = 3 \cdot \frac{e - 1}{e} \quad (\text{more generally } d \cdot \frac{e - 1}{e} \text{ in } \mathbb{R}^d),$$
  not $(e - 1)/e$. Substituting $\lambda = 3(e - 1)/e$ into Proposition 51 (`general-potentials.tex:1152–1157`, proof `1159–1178`, $\langle R_g^2 \rangle_{\nu_G} = \frac{\lambda}{12}(e + 1)$) yields
  $$\langle R_g^2 \rangle_{\nu_G} = \frac{3(e^2 - 1)}{12 e} = \frac{e^2 - 1}{4 e} \quad (\text{and } \frac{d(e^2 - 1)}{12 e} \text{ in } \mathbb{R}^d).$$
  This also matches the general phantom-network formula $\langle R_g^2 \rangle_{\nu_G} = \frac{d}{v} \operatorname{tr} L^+$ (Corollary 50, `general-potentials.tex:1138–1143`), since $\operatorname{tr} L^+(C_e) = (e^2 - 1)/12$.
- **Formalized counterexample**:
  - `Papers.arxiv_2205_09049.counterexample_gaussian_ring_erratum` (`Papers/arxiv_2205_09049/Counterexamples.lean`): explicitly exhibits $e = 3$, $d = 3$, where $\langle R_g^2 \rangle_{\nu_G} = 2/3 \neq 2/9 = (3^2 - 1)/(12 \cdot 3)$.
- **Repaired theorems**:
  - `Papers.arxiv_2205_09049.gaussian_ring_gyradius` (`Papers/arxiv_2205_09049/MeansVariances.lean`): proves $\langle R_g^2 \rangle_{\nu_G} = d(e^2 - 1)/(12 e)$ for all $e \ge 1$ and $d \ge 0$.
  - `Papers.arxiv_2205_09049.gaussian_ring_gyradius_three` (`Papers/arxiv_2205_09049/MeansVariances.lean`): specializes to $d = 3$, giving $\langle R_g^2 \rangle_{\nu_G} = (e^2 - 1)/(4 e)$.

---

### 5. Reversed annihilator inclusion in Claim 66 and Theorem 65

- **Source location**: Theorem 65 and Claim 66 (`general-potentials.tex:1603–1660`, `arXiv:2205.09049v1`).
- **Source statement**: For injective chain maps $f_0 : \mathrm{VC}' \to \mathrm{VC}$ and $f_1 : \mathrm{EC}' \to \mathrm{EC}$ between connected graphs $G$ and $G'$ of the same cycle rank $\xi(G) = \xi(G')$, Claim 66 asserts $f_0^*(\ker \partial^*) = \ker (\partial')^*$, and Theorem 65 concludes both $(\operatorname{proj}_{\operatorname{im} (\partial')^{*+}} f_0^*)_\sharp \nu_G = \nu_{G'}$ and $\mathbb{E}_{\nu_G}[g] = \mathbb{E}_{\nu_{G'}}[g']$ for every $O(d)$- and translation-invariant observable $g = g' \circ f_0^*$.
- **Discrepancy**: From $f_0(\operatorname{im} \partial') \subset \operatorname{im} \partial$, taking annihilators yields the **forward** inclusion $f_0^*(\ker \partial^*) \subset \ker (\partial')^*$, rather than the reverse inclusion $\ker (\partial')^* \subset f_0^*(\ker \partial^*)$ asserted in line 1620. Because $\ker \partial^*$ consists of constant vertex maps ($v \mapsto c$) on the connected graph $G$, its image $f_0^*(\ker \partial^*)$ equals $\ker (\partial')^*$ if and only if $f_0^*(\mathbf{1}_V) \neq 0$, equivalently $\operatorname{im} f_0 \not\subset \operatorname{im} \partial$, equivalently there exists $x' \in \mathrm{VC}'$ whose image $f_0(x')$ has nonzero coordinate sum ($\sum_{v \in V} (f_0 x')_v \neq 0$).
  - When $\operatorname{im} f_0 \subset \operatorname{im} \partial$ (for example, $G'$ is the one-vertex loopless graph $K_1$, $G$ is the two-vertex path $P_2$, and $f_0(e_0) = e_1 - e_0 \in \operatorname{im} \partial$ with $f_1 = 0$), both $f_0$ and $f_1$ are injective chain maps between connected graphs with $\xi(G) = \xi(G') = 0$, yet $f_0^*(\ker \partial^*) = \{0\} \subsetneq \ker (\partial')^*$.
  - While the measure pushforward identity $(\operatorname{proj}_{\operatorname{im} (\partial')^{*+}} f_0^*)_\sharp \nu_G = \nu_{G'}$ holds **unconditionally** (`chainMaps_and_probability_starProjection_map_eq`), the reduced observable $g'$ can fail to be translation-invariant on $\mathrm{VP}'$ and the expectation identity $\mathbb{E}_{\nu_G}[g] = \mathbb{E}_{\nu_{G'}}[g']$ fails for explicit $O(d)$- and translation-invariant $g = g' \circ f_0^*$ (e.g., $g'(X') = \|X'\|^2$, giving $g(X) = \|x_1 - x_0\|^2$, with $\mathbb{E}_{\nu_G}[g] = d > 0 = \mathbb{E}_{\nu_{G'}}[g']$).
- **Formalized counterexample**:
  - `Papers.arxiv_2205_09049.chainMaps_erratum_counterexample` (`Papers/arxiv_2205_09049/ChainMaps.lean`).
- **Repaired theorems**:
  - `Papers.arxiv_2205_09049.IsChainMap.map_ker_bdyStar_eq_iff` and `Papers.arxiv_2205_09049.IsChainMap.map_ker_bdyStar_eq` (`Papers/arxiv_2205_09049/ChainMaps.lean`): characterize $f_0^*(\ker \partial^*) = \ker (\partial')^*$ sharply by `∃ x', ∑ v, f0 x' v ≠ 0` (automatic for all vertex-embedding chain maps such as `subdivideF0` and `flowerF0`).
  - `Papers.arxiv_2205_09049.chainMaps_and_probability_starProjection_map_eq` (`Papers/arxiv_2205_09049/ChainMaps.lean`): proves the measure pushforward identity unconditionally.
  - `Papers.arxiv_2205_09049.chainMaps_and_probability` (`Papers/arxiv_2205_09049/ChainMaps.lean`): proves both the measure identity and the expectation identity $\mathbb{E}_{\nu_G}[g] = \mathbb{E}_{\nu_{G'}}[g']$ under the sharp condition `∃ x', ∑ v, f0 x' v ≠ 0`.
