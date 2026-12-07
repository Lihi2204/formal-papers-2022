# A Local Macroscopic Conservative (LoMaC) Low Rank Tensor Method for the Vlasov Dynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Wei Guo and Jing-Mei Qiu**, *"A Local Macroscopic Conservative (LoMaC) low rank tensor method for the Vlasov dynamics"* (`arXiv:2207.00518v1`).

## Formalization Notes

During the formalization of Wei Guo and Jing-Mei Qiu, *"A Local Macroscopic Conservative (LoMaC) low rank tensor method for the Vlasov dynamics"* (`arXiv:2207.00518v1`), four minor, locally repairable statement / typesetting discrepancies were identified in the compiled LaTeX source. In each case, both a concrete counterexample to the literal printed formula and the intended mathematical statement (with all downstream results) are formalized under standard Lean axioms.

---

### 1. Local Total Energy Equation (2.9) (`algorithm.tex:44`)

- **Printed statement (`algorithm.tex:44`, `arXiv:2207.00518v1`)**: The local macroscopic total energy conservation law is written unconditionally as
  $$\partial_t e + \nabla_{\mathbf{x}} \cdot \mathbf{Q} = 0$$
  (whereas line 43 of `algorithm.tex` contains the commented-out general identity `%\partial_{t} e +\nabla_{\bx} \cdot \mathbf{Q} =\bE \cdot\left(\bE_t +\bJ\right)`).
- **Mathematical note**: Multiplying the Vlasov equation (2.1) by $\frac{1}{2}\lvert\mathbf{v}\rvert^2$ and integrating over $\mathbf{v} \in \mathbb{R}^d$ gives $\partial_t \kappa + \nabla_{\mathbf{x}} \cdot \mathbf{Q} = \mathbf{E} \cdot \mathbf{J}$, so $e = \kappa + \frac{1}{2}\lvert\mathbf{E}\rvert^2$ satisfies $\partial_t e + \nabla_{\mathbf{x}} \cdot \mathbf{Q} = \mathbf{E} \cdot (\partial_t \mathbf{E} + \mathbf{J})$. Under electrostatic Poisson coupling alone ($\mathbf{E} = -\nabla_{\mathbf{x}} \phi$, $-\Delta_{\mathbf{x}} \phi = \rho - \rho_0$), Gauss's law and mass conservation imply $\nabla_{\mathbf{x}} \cdot (\partial_t \mathbf{E} + \mathbf{J}) = 0$, so $\int_\Omega \mathbf{E} \cdot (\partial_t \mathbf{E} + \mathbf{J})\,d\mathbf{x} = -\int_\Omega \nabla_{\mathbf{x}}\phi \cdot (\partial_t \mathbf{E} + \mathbf{J})\,d\mathbf{x} = 0$ on any periodic domain (global energy conservation always holds), whereas $\partial_t \mathbf{E} + \mathbf{J}$ can have a nonzero spatially harmonic / constant component when the spatial-mean current is nonzero.
- **Lean witness & amended theorems**:
  - Counterexample & joint hypothesis non-vacuity witness: `Papers.arxiv_2207_00518.accelGaussian_local_energy_balance_ne_zero` (together with `Papers.arxiv_2207_00518.accelGaussian_isClassicalVlasovMomentPoint` and `Papers.arxiv_2207_00518.accelGaussian_isPoissonElectrostatic` in `Benchmarks.lean`) exhibits the smooth strictly positive 1D1V Vlasov–Poisson solution $f(x, v, t) = \exp(-(v - t)^2 / 2)$, $\phi(x, t) = -x$, $E(x, t) = 1$, $\rho_0 = \sqrt{2\pi}$, for which $\partial_t e(0, 1) + \nabla_{\mathbf{x}} \cdot \mathbf{Q}(0, 1) = \sqrt{2\pi} \neq 0$.
  - Repaired balance & conservation theorems: `Papers.arxiv_2207_00518.total_energy_balance_law`, `Papers.arxiv_2207_00518.total_energy_conservation_of_orthogonal_ampere`, `Papers.arxiv_2207_00518.total_energy_conservation_1D_of_zero_mean_current`, and `Papers.arxiv_2207_00518.global_periodic_energy_conservation_1D` in `ContinuousVlasov.lean`.

---

### 2. Quadrature Step $h_v$ Convention in Eq. (3.12) vs. Eq. (3.17) (`algorithm.tex:145-148, 173`)

- **Printed statement (`algorithm.tex:145-148`, `arXiv:2207.00518v1`)**: Section 3.2 writes $w_j = w(v_j) h_v$ alongside $\langle f, g \rangle_{\mathbf{w}} = \sum_j f_j g_j w_j$, while keeping $\langle f, g \rangle = h_v \sum_j f_j g_j$ in Eq. (3.11) (`algorithm.tex:137`) and defining $\mathbf{f}_1 = \mathbf{w} \star (\cdots)$ in Eq. (3.17) (`algorithm.tex:173`). By contrast, Section 4 (`algorithm.tex:480-486`, Eq. (4.5)) writes $w_j = w(v_j)$ without $h_v$ and includes the $h_v$ factor inside the weighted inner product sum.
- **Mathematical note**: Substituting $w_j = w(v_j) h_v$ literally into both Eq. (3.12) and Eq. (3.17) introduces an extra factor of $h_v$ in $\langle \mathbf{f}_1, \mathbf{1}_v \rangle = h_v \boldsymbol{\rho}$ whenever $h_v \neq 1$. Adopting Section 4's consistent convention ($w_j = w(v_j) > 0$ and $\langle f, g \rangle_{\mathbf{w}} = h_v \sum_j f_j g_j w_j = \langle f, \mathbf{w} \star g \rangle$) makes Eq. (3.17), Eq. (3.13), and all conservation identities hold identically for every $h_v > 0$.
- **Lean witness & amended theorems**:
  - Discrepancy witness: `Papers.arxiv_2207_00518.literal_double_hv_f1_rho_ne` in `ConservativeSVD1D1V.lean`.
  - Repaired projection & moment theorems: `Papers.arxiv_2207_00518.f1RankThree1D_moments` and `Papers.arxiv_2207_00518.f1RankThree1D_variational_characterization` in `ConservativeSVD1D1V.lean`.

---

### 3. Duplicate Weight Scaling in Eq. (4.7) (`algorithm.tex:506`)

- **Printed statement (`algorithm.tex:506`, `arXiv:2207.00518v1`)**: Equation (4.7) writes
  $$(\mathbf{U}_1^{(3,4)})_{l_{34}} = \sum_{l_3=1}^3 \sum_{l_4=1}^3 (\mathbf{B}_1^{(3,4)})_{l_3, l_4, l_{34}} \left(\mathbf{w}^{(1)} \star (\mathbf{U}_1^{(3)})_{l_3}\right) \otimes \left(\mathbf{w}^{(2)} \star (\mathbf{U}_1^{(4)})_{l_4}\right),$$
  while Eqs. (4.9)–(4.10) (`algorithm.tex:518-528`) already include $\mathbf{w}^{(1)}$ and $\mathbf{w}^{(2)}$ inside $(\mathbf{U}_1^{(3)})_{l_3}$ and $(\mathbf{U}_1^{(4)})_{l_4}$.
- **Mathematical note**: Applying $\mathbf{w}^{(1)} \star \cdot$ and $\mathbf{w}^{(2)} \star \cdot$ a second time squares the velocity weight factors and disagrees with Eq. (4.8) (`algorithm.tex:510-514`). Contracting $(\mathbf{U}_1^{(3)})_{l_3}$ and $(\mathbf{U}_1^{(4)})_{l_4}$ via the standard HT transfer rule Eq. (4.3) (`algorithm.tex:428`) reproduces Eq. (4.8) and Proposition 4.1 identically.
- **Lean witness & amended theorems**:
  - Discrepancy witness: `Papers.arxiv_2207_00518.double_weight_htd_f1_ne` in `HT2D2V.lean`.
  - Repaired HT frame & Proposition 4.1 theorems: `Papers.arxiv_2207_00518.htProjTensor2D2V_velFrame34_eq`, `Papers.arxiv_2207_00518.prop_2d2v_ht_projection`, and `Papers.arxiv_2207_00518.htProjTensor2D2V_moments` in `HT2D2V.lean`.

---

### 4. Sign of Electric Field $E(x, t)$ in Example 5.1 (`numerical_energy.tex:24`)

- **Printed statement (`numerical_energy.tex:24`, `arXiv:2207.00518v1`)**: Example 5.1 displays the exact electric field for $f(x, v, t) = (2 - \cos(2x - 2\pi t))\exp(-(4v - 1)^2 / 4)$ as
  $$E(x, t) = \frac{\sqrt{\pi}}{4}\sin(2x - 2\pi t).$$
- **Mathematical note**: Since $\int_{\mathbb{R}} \exp(-(4v - 1)^2 / 4)\,dv = \frac{\sqrt{\pi}}{2}$, the exact mass density is $\rho(x, t) = \sqrt{\pi} - \frac{\sqrt{\pi}}{2}\cos(2x - 2\pi t)$, so Poisson's equation $E_x = \rho - \sqrt{\pi} = -\frac{\sqrt{\pi}}{2}\cos(2x - 2\pi t)$ (`numerical_energy.tex:13`) requires the minus sign $E(x, t) = -\frac{\sqrt{\pi}}{4}\sin(2x - 2\pi t)$. With $E(x, t) = -\frac{\sqrt{\pi}}{4}\sin(2x - 2\pi t)$, the printed forcing function $\psi(x, v, t)$ (`numerical_energy.tex:17-18`) and all three printed forced macroscopic equations (`numerical_energy.tex:29-34`) hold verbatim.
- **Lean witness & amended theorems**:
  - Discrepancy witness: `Papers.arxiv_2207_00518.forcedVP_printed_field_not_poisson` in `Benchmarks.lean`.
  - Repaired exact solution & macroscopic PDE theorems: `Papers.arxiv_2207_00518.forcedVP_exact_solution`, `Papers.arxiv_2207_00518.forcedVP_macroscopic_system`, and `Papers.arxiv_2207_00518.forcedVP_periodic_invariants` in `Benchmarks.lean`.

## Source & Attribution

- **Title**: *A Local Macroscopic Conservative (LoMaC) low rank tensor method for the Vlasov dynamics*
- **Author(s)**: Wei Guo, Jing-Mei Qiu
- **Copyright**: Copyright © 2022 Wei Guo, Jing-Mei Qiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.00518 (`arXiv:2207.00518`, formalized version `arXiv:2207.00518v1`); arXiv math.NA; *Journal of Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, algorithms, propositions, and analytical benchmark properties compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Kinetic Vlasov–Poisson System and Macroscopic Conservation Laws)**: Formalizes the $d$-dimensional Vlasov transport operator (`vlasovResidual`), self-consistent electrostatic Poisson coupling (`IsPoissonElectrostatic`), Lebesgue velocity moments (`massDensity`, `currentDensity`, `kineticEnergyDensity`, `totalEnergyDensity`, `momentumFluxTensor`, `energyFluxDensity`), and derives the continuous mass conservation, momentum balance, kinetic energy balance, and total energy balance laws via parametric differentiation under the Lebesgue integral and integration by parts, together with the 1D electrostatic Ampère identity and periodic global total energy conservation.
- **Sections 3.1 & 3.2 (1D1V Low-Rank Conservative SVD Truncation and Algorithm 1)**: Formalizes 1D1V low-rank matrices (`lowRankMatrix1D1V`), the quadrature-weighted velocity inner product (`velWeightedInner`) and linear isometry to `EuclideanSpace`, symmetric positive-weight velocity grids (`IsSymmetricVelGrid`, instantiated on uniform symmetric grids with Gaussian weight $w(v) = \exp(-v^2 / (2 T_0))$), the orthogonal velocity basis of $\mathcal{N} = \mathrm{span}\{\mathbf{1}_v, \mathbf{v}, \mathbf{v}^2\}$, the rank-three projection $\mathbf{f}_1 = P_{\mathcal{N}}(\mathbf{f})$ (`f1RankThree1D`), variational equivalence with `Submodule.starProjection`, finite-dimensional singular-value thresholding (`svdTruncateLin`, `svdTruncate`), the theorem that genuine matrix SVD truncation automatically preserves zero discrete mass, momentum, and kinetic energy densities on row-orthogonal remainders (`weightedSVDTruncate1D_velInner_eq_zero`), and Algorithm 1 (`alg1Step1D1V`).
- **Section 3.3 (1D1V LoMaC Algorithm and Proposition 3.1)**: Formalizes Kinetic Flux Vector Splitting (KFVS) low-rank split fluxes (`kfvsFluxPlus1D`, `kfvsFluxMinus1D`, `kfvsFlux_sum_eq_kineticFlux`), fifth-order upwind flux reconstructions (`upwind5FluxPlus`, `upwind5FluxMinus`) with sharp degree-5 polynomial derivative exactness (`upwind5_exact_on_degree_le_five`, `upwind5_sixth_power_truncation_ne_zero`), second-order two-step SSP macroscopic updates (`macroSSPUpdate1D`) with sharp degree-2 temporal exactness and convex seminorm stability (`sspMultistep2_exact_on_degree_le_two`, `sspMultistep2_seminorm_le`), macroscopic-corrected truncation (`lomacTruncate1D`), Algorithm 2 (`lomacStep1D1V`), and **Proposition 3.1** establishing local cell-wise flux-difference conservation and global periodic conservation of discrete mass, momentum (under skew-symmetric zero-mean Poisson solvers), and total energy.
- **Section 4 (2D2V Hierarchical Tucker Format, Proposition 4.1, and Algorithm 3)**: Formalizes 2D2V Hierarchical Tucker tensors (`HTTensor2D2V`) on the dimension tree $\mathcal{T} = \{\{(1,2)\}, \{3,4\} \to \{3\}, \{4\}\}$, the $O(r^3 + r N_x^2 + r N_v)$ storage bound (`HTTensor2D2V.storageCost_le`), factorized HT moment formulas, the 4-dimensional 2D velocity moment subspace $\mathcal{N}$ (`momentSubspace2D`) and its weighted orthonormal basis $\{\mathbf{V}_1, \dots, \mathbf{V}_4\}$ (`htBasisV_orthonormal`, `htBasisV_span_eq`), **Proposition 4.1** (`prop_2d2v_ht_projection`, `htProjTensor2D2V_moments`, `rescaledCompProj2D_moments_zero`), sequential leaf-to-root HOSVD truncation (`hosvdTruncate2D2V`), post-projected 2D2V LoMaC truncation (`lomacTruncate2D2V`), and Algorithm 3 (`lomacStep2D2V`) local and global 2D2V conservation.
- **Section 5 & Section 6 (Analytical Benchmarks and Empirical Scope)**: Formalizes the exact analytical forced 1D1V Vlasov–Poisson solution of Example 5.1 (`forcedVPDist`, `forcedVPField`, `forcedVPSource`), its Lebesgue velocity moments, satisfaction of the forced Vlasov–Poisson and macroscopic PDEs, time-invariance of periodic total mass, momentum, and total energy, the rank-four discrete LoMaC bound on separable distributions (`lomacTruncate1D_rank_le_four_of_vecMulVec`, `forcedVP_lomacTruncate_rank_le_four`), and the initial distributions, strict positivity, moments, and low-rank / HT factorizations of Examples 5.2–5.6 (1D1V weak and strong Landau damping, bump-on-tail instability, 2D2V weak Landau damping, and 2D2V two-stream instability). Empirical floating-point simulation tables, CPU runtime measurements, and plotted figures in Section 5 (`Table 1`, `Figures 2–8`) and the prose summary in Section 6 carry no additional mathematical theorems beyond these formalized properties.

Four minor typographical / notational discrepancies encountered in the compiled TeX source (`arXiv:2207.00518v1`) are documented collegially in `## Formalization Notes` alongside their counterexample witnesses and amended theorems.

## Module Map

| Module | Source Sections | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2207_00518/ContinuousVlasov.lean` | Section 2 (`algorithm.tex:2-48`) | `vlasovResidual`, `IsPoissonElectrostatic`, `IsClassicalVlasovMomentPoint`, `mass_conservation_law`, `momentum_balance_law`, `kinetic_energy_balance_law`, `total_energy_balance_law`, `total_energy_conservation_of_orthogonal_ampere`, `global_periodic_energy_conservation_1D` |
| `Papers/arxiv_2207_00518/ConservativeSVD1D1V.lean` | Sections 3.1–3.2 (`algorithm.tex:50-272`) | `lowRankMatrix1D1V`, `velWeightedInner`, `IsSymmetricVelGrid`, `isSymmetricVelGrid_uniformGaussian`, `f1RankThree1D`, `f1RankThree1D_variational_characterization`, `svdTruncate`, `conservativeTruncate1D_preserves_moments`, `alg1Step1D1V` |
| `Papers/arxiv_2207_00518/LoMaC1D1V.lean` | Section 3.3 (`algorithm.tex:274-395`) | `kfvsFlux_sum_eq_kineticFlux`, `upwind5_exact_on_degree_le_five`, `sspMultistep2_exact_on_degree_le_two`, `sspMultistep2_seminorm_le`, `lomacTruncate1D_moments`, `lomacStep1D1V_local_conservation`, `lomacStep1D1V_global_mass_energy_conservation`, `lomacStep1D1V_global_momentum_conservation` |
| `Papers/arxiv_2207_00518/HT2D2V.lean` | Section 4 (`algorithm.tex:397-656`) | `HTTensor2D2V`, `htBasisV_orthonormal`, `htBasisV_span_eq`, `htProjTensor2D2V`, `prop_2d2v_ht_projection`, `htProjTensor2D2V_moments`, `hosvdTruncate2D2V`, `lomacStep2D2V_local_conservation`, `lomacStep2D2V_global_mass_energy_conservation`, `lomacStep2D2V_global_momentum_conservation` |
| `Papers/arxiv_2207_00518/Benchmarks.lean` | Sections 2 & 5 (`numerical_energy.tex:10-191`) | `accelGaussian_isClassicalVlasovMomentPoint`, `accelGaussian_local_energy_balance_ne_zero`, `forcedVP_printed_field_not_poisson`, `forcedVP_exact_solution`, `forcedVP_macroscopic_system`, `forcedVP_periodic_invariants`, `forcedVP_lomacTruncate_rank_le_four`, `landau2DInit_htTensor_eval`, `twoStream2DInit_htTensor_eval` |
| `Papers/arxiv_2207_00518.lean` | Umbrella export | Re-exports all five modules under `namespace Papers.arxiv_2207_00518` |
