# Formalization of *Local Max-Entropy and Free Energy Principles Solved by Belief Propagation* (`arXiv:2207.00841v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer strictly to the compiled LaTeX source (`main.tex` through `\end{document}`) of Olivier Peltre, *Local Max-Entropy and Free Energy Principles Solved by Belief Propagation* (`arXiv:2207.00841v1`).

### 1. Sign of $\beta$ in Theorem 2 (`section3.tex`, lines 21–28)

- **Source statement (`arXiv:2207.00841v1`, `section3.tex`, Theorem 2, lines 21–28)**:
  States that for any $\mathcal{U} \in \mathbb{R}$ and $h \in C_0$, Problem 2 under $p = \rho^1(\zeta \bar{v})$ is equivalent to finding $\bar{v} \in [\beta h] \cap \mathrm{Fix}^1$ **for some $\beta > 0$** such that $\langle p, h \rangle = \mathcal{U}$.
- **Note**: Because the Lagrange multiplier constraint $\langle p, h \rangle = \mathcal{U}$ is an equality rather than an inequality (and note also `fig1.tex`, lines 17–18, which explicitly depicts $\beta < 0$), the multiplier $\beta$ can be zero or strictly negative when $\mathcal{U}$ lies at or above the uniform-belief mean energy $\langle p_{\mathrm{unif}}, h \rangle$. (As a minor proof detail in `section3.tex` lines 122–126, the proof also speaks of absorbing $\lambda \in \mathbb{R}^K$ into a single scalar $\lambda' \in \mathbb{R}$ modulo $\delta C_1$, which requires connectivity on $K$, whereas Theorem 2 itself holds on any finite hypergraph because `pairing0_moebiusTransform_regionConst_eq_zero` kills $\mu(\mathbb{R}^K)$ directly against normalized densities.)
- **Counterexample (`Papers.arxiv_2207_00841.thm2_strict_pos_counterexample`)**:
  On the single-vertex binary system $K = \{\{0\}\}$, $E_0 = \mathrm{Bool}$, $h_{\{0\}}(x_0) = \mathbf{1}_{x_0 = \mathrm{true}}$, and $\mathcal{U} = 3/4$, the unique consistent belief $p_{\{0\}}(\mathrm{true}) = 3/4$, $p_{\{0\}}(\mathrm{false}) = 1/4$ satisfies $\langle p, h \rangle = 3/4$ and is critical for Problem 2 (`IsCriticalEntropy K E h (3 / 4) p`), yet any representation $p = \rho^1(\zeta \bar{v})$ with $\bar{v} \in [\beta h] \cap \mathrm{Fix}^1$ forces $e^{-\beta} = 3$, hence $\beta = -\ln 3 < 0$.
- **Amended formalization**:
  - `Papers.arxiv_2207_00841.thm2_repaired` proves the full equivalence over $\beta \in \mathbb{R}$.
  - `Papers.arxiv_2207_00841.thm2_pos_temp` recovers equivalence with $\beta > 0$ when any multiplier $\beta$ representing $p$ satisfies $0 < \beta$ (and `thm2_pos_temp_varFreeEnergy` links those solutions to Problem 1).

### 2. Sign of $F_b^\beta(V_b)$ in the Conjugate Retraction Formula (`section3.tex`, line 192)

- **Source display (`arXiv:2207.00841v1`, `section3.tex`, Eq. (17), lines 188–193)**:
  Displays
  $$R^\beta(V)_b = -\frac{1}{\beta} \ln \sum_{a \supseteq b} c_a \, \pi_*^{a \to b}\!\big(\rho^\beta_a(V_a)\big) - F^\beta_b(V_b).$$
- **Note**: In Eq. (16) (`section3.tex`, line 169) immediately above, the paper writes the correct formula $W_b = -\frac{1}{\beta} \ln(q_b) + F^\beta_b(V_b)$ needed so that $F^\beta_b(W_b) = F^\beta_b(V_b)$ (since $q_b$ is normalized, $-\frac{1}{\beta}\ln\sum_{x_b} e^{-\beta(-\frac{1}{\beta}\ln q_b(x_b) + C)} = C$). With the minus sign $- F^\beta_b(V_b)$ from Eq. (17), $W_b$ shifts by $-2 F^\beta_b(V_b)$, violating both $r^\beta(v) = v$ on $\mathrm{Fix}^\beta$ and preservation of the homology class $[h]$.
- **Counterexample (`Papers.arxiv_2207_00841.thm3_retraction_sign_counterexample`)**:
  On the single-vertex binary system $K = \{\{0\}\}$, $E_0 = \mathrm{Bool}$ at $\beta = 1$, the potential $0 \in [0] \cap \mathrm{Fix}^1$ satisfies `retraction K E 1 0 = 0`, whereas `retractionMinusSign K E 1 0` evaluates to $2 \ln 2 \neq 0$ and does not belong to $[0]$.
- **Amended formalization**:
  `Papers.arxiv_2207_00841.retractionEnergy` and `Papers.arxiv_2207_00841.retraction` use $+ F^\beta_b(V_b)$ matching Eq. (16), and `retraction_mem_consistentManifold`, `retraction_eq_self`, `retraction_mem_homologyClass`, `retraction_maps_onto`, and `gibbsMap_zeta_retraction_isCriticalVarFreeEnergy` establish all retraction properties stated in Theorem 3.

### 3. Degeneracy at $\beta = 0$ on a 2-Loop Graph (`conclusion.tex`, lines 43–46)

- **Source statement (`arXiv:2207.00841v1`, `conclusion.tex`, lines 43–46)**:
  States: *"Figure 1, obtained in the Ising model on a graph with two loops, illustrates a case where $\bar{\mathcal{U}}_h(0)$ and $[0] \cap \mathrm{Fix}$ are degenerate of cardinal $\ge 3$."*
- **Note**: Note first that in `conclusion.tex` line 40 the paper defines $\bar{\mathcal{U}}_h(\beta)$ on $\mathbb{R}_+^*$. At $\beta = 0$, the Gibbs map $\rho^0(\zeta v)$ is identically the uniform belief $p_{\mathrm{unif}}$ regardless of $v$, so $\bar{\mathcal{U}}_h(0) = \{\langle p_{\mathrm{unif}}, h \rangle\}$ always has cardinality $1$. Moreover, on **any** graph hypergraph ($\forall a \in K, |a| \le 2$), any potential $v = \delta \varphi \in [0] \cap \mathrm{Fix}^1$ at $\beta = 1$ induces a product of single-site Gibbs states $\rho^1(\zeta \delta \varphi) = \prod_i q_i$ whose sum of single-site log-probabilities over all vertices is constant by global energy conservation $\sum_a (\delta \varphi)_a(x|_a) = 0$; hence $\rho^1(\zeta v) = p_{\mathrm{unif}}$ uniquely across all $v \in [0] \cap \mathrm{Fix}^1$! Thus while $[0] \cap \mathrm{Fix}^1$ itself is an infinite affine subspace whenever $\delta C_1$ has nontrivial constants/vertex shifts, its belief image and mean-energy image both have cardinality $1$ (not finite of cardinal $\ge 3$). Genuine multiplicity $\ge 3$ in belief and energy space on the 2-loop graph occurs at positive coupling (e.g. $\beta = 1$, as also plotted near $\beta = 1$ in Figure 1(b)).
- **Counterexamples**:
  - `Papers.arxiv_2207_00841.gibbsMap_zeta_eq_uniform_of_mem_homologyClass_zero_graph` proves uniqueness $\rho^\beta(\zeta v) = p_{\mathrm{unif}}$ for all $v \in [0] \cap \mathrm{Fix}^\beta$ ($\beta \neq 0$) on every graph hypergraph (`∀ a ∈ K, a.card ≤ 2`).
  - `Papers.arxiv_2207_00841.conclusion_zero_energy_spectrum_cardinal_counterexample` proves on the 2-loop diamond graph `diamondGraphHypergraph` that `Set.Infinite (homologyClass K E 0 ∩ consistentManifoldOne K E)` while the belief image, the `[0] ∩ Fix^1` energy image, and `energySpectrum K E h 0` all have `ncard = 1`.
- **Amended positive-coupling formalization**:
  `Papers.arxiv_2207_00841.two_loop_ising_three_equilibria` proves that on `diamondGraphHypergraph` with ferromagnetic Ising couplings $J = \ln 16$ and field $B_0 = \ln(11/10)$ at $\beta = 1$, $[h] \cap \mathrm{Fix}^1$ contains at least three distinct equilibria inducing pairwise distinct critical Gibbs beliefs and strictly ordered mean energies $U_3 < U_1 < U_2$ in $\bar{\mathcal{U}}_h(1)$ (`3 ≤ (energySpectrum K E h 1).encard`).

## Source & Attribution

- **Title**: *Local Max-Entropy and Free Energy Principles Solved by Belief Propagation*
- **Author(s)**: Olivier Peltre
- **Copyright**: Copyright © 2022 Olivier Peltre (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2207.00841 (`arXiv:2207.00841v1`); arXiv cond-mat.stat-mech (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, variational problems, correspondence theorems, combinatorial homotopy identities, and illustrative finite statistical systems from the compiled LaTeX source (`main.tex` through `\end{document}` in `arXiv:2207.00841v1`), **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

Three factual statement discrepancies encountered in the compiled preprint (`arXiv:2207.00841v1`) are documented in `## Formalization Notes`, each accompanied by a compiling counterexample on genuine finite statistical systems and an amended theorem.

## Module Organization

| Module | Paper Sections & Content |
|:--- |:--- |
| `Papers.arxiv_2207_00841.SheafComplex` | Section 1 (`section1.tex`): finite microstate sheaf $E_a = \prod_{i \in a} E_i$, observable chain complex $C_0 \xleftarrow{\delta} C_1$, homology classes $[h] = h + \delta C_1$, global energy conservation, local density cochain complex $C_0^* \xrightarrow{d} C_1^*$, marginal projections $\pi_*$, Stokes adjointness, and consistent densities $\mathrm{Ker}(d)$. |
| `Papers.arxiv_2207_00841.RegionComplex` | Section 1 (`section1.tex`, Eqs. 5–6) & Section 3 Lemma 1 (`section3.tex`): global energy characterization of $[h]$ on intersection-closed hypergraphs, zeta/Möbius automorphisms $(\zeta, \mu)$ and adjoints $(\zeta^*, \mu^*)$, Bethe–Kikuchi coefficients $c_b$, global energy identity, and homotopy $c - \mu = \delta \Psi$. |
| `Papers.arxiv_2207_00841.GibbsAndBeliefs` | Section 1 (Eq. 4) & Section 2 (`section2.tex`, Definitions 1–3, Eqs. 7–12, Problems 1–3): Gibbs map $\rho^\beta$, polytopes $\Delta_0$ and $\Gamma_0$, consistent manifold $\mathrm{Fix}^\beta$, projectively faithful/consistent fluxes (GBP flux $\Phi$), local Shannon entropy $S_a$, variational free energy $\mathcal{F}^\beta_a$, Helmholtz free energy $F^\beta_a$, Gibbs variational principle, and Bethe–Kikuchi variational principles (`IsCriticalVarFreeEnergy`, `IsCriticalEntropy`, `IsCriticalFreeEnergy`). |
| `Papers.arxiv_2207_00841.CorrespondenceTheorems` | Section 3 (`section3.tex`, Theorems 1–3, Definition 4, Eqs. 16–17): variational free energy correspondence (`thm1`), constrained entropy correspondence (`thm2_repaired` for $\beta \in \mathbb{R}$ and `thm2_pos_temp` for $\beta > 0$), weakly consistent manifold $\mathrm{Fix}_+^\beta$, Helmholtz free energy correspondence (`thm3_equiv`, `thm3_mem_iff`), and canonical retraction $r^\beta = \mu \circ R^\beta \circ \zeta$. |
| `Papers.arxiv_2207_00841.SpectrumAndExamples` | Section 4 (`conclusion.tex`, `fig1.tex`) & Section 3 formalization notes witnesses: temperature scaling (`scaling_equivalence`), Bethe–Kikuchi energy spectrum $\bar{\mathcal{U}}_h(\beta)$, linearization `D_{\bar{v}}(d \circ \rho^1 \circ \zeta)`, singular potentials (`IsSingularPotential`), graph zero-homology uniformity, nontrivial 2-dimensional CVM witness (`loopyCVMHypergraph`), and compiling counterexamples for Theorem 2 ($\beta < 0$) and Eq. (17) (`retractionMinusSign`). |
| `Papers.arxiv_2207_00841.TwoLoopIsing` | Section 4 (`conclusion.tex`, `fig1.tex`): zero-homology graph cardinality bounds (`conclusion_zero_energy_spectrum_cardinal_counterexample`) and the `2`-loop diamond Ising model (`diamondGraphHypergraph`) proving existence of $\ge 3$ distinct critical equilibria with strictly ordered mean energies in $\bar{\mathcal{U}}_h(1)$ (`two_loop_ising_three_equilibria`). |
| `Papers.arxiv_2207_00841` | Top-level public export module re-exporting all six submodules. |

## Verification

All modules compile without warnings or `sorry` under Lean `v4.36.0`, pass `lake exe runLinter`, pass `lake exe module-system 'Papers.arxiv_2207_00841'`, and depend strictly on standard Lean axioms (`lake exe axioms --module 'Papers.arxiv_2207_00841'`).
