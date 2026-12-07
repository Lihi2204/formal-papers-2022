# Variationally Mimetic Operator Networks (`arXiv:2209.12871v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, variational discretization, operator-network architecture, stability, generalization, structural inverse-stiffness approximation, nonlinear extension, and MIONet comparison results in *Variationally Mimetic Operator Networks* (`arXiv:2209.12871v3`, submitted 2022-09-26, revised 2023-08-29), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following adjustments relative to the literal text of *Variationally Mimetic Operator Networks* (`arXiv:2209.12871v3`, revised 2023-08-29) are recorded below. For the two substantive constant-definition and residual discrepancies (Notes 2 and 3), compiling counterexamples on genuine carriers are provided in [`Benchmarks.lean`](Papers/arxiv_2209_12871/Benchmarks.lean).

### 1. Sensing-Operator Notation in the Definition of $\hat{\mathcal{E}}_{\mathrm{stab}}$

- **Source location**: Section 4, Eq. (4.5) (immediately preceding the four-term decomposition in Eq. (4.6)).
- **Note**: Eq. (4.5) defines
  $$\hat{\mathcal{E}}_{\mathrm{stab}}[(f, \theta, \eta), (f', \theta', \eta')] := \|\hat{\mathcal{S}} \circ \mathcal{P}(f, \theta, \eta) - \hat{\mathcal{S}} \circ \mathcal{P}(f', \theta', \eta')\|_{L^2(\Omega)},$$
  writing the Galerkin data projector $\mathcal{P}$ instead of the data sensing operator $\hat{\mathcal{P}}$. Both the four-term generalization-error breakup in Eq. (4.6) and the proof of Theorem 4.1 in Eq. (4.17) evaluate $\hat{\mathcal{S}}$ on sensed input vectors via $\hat{\mathcal{S}} \circ \hat{\mathcal{P}}$.
- **Formalization**: `netOpPerturb` ([`StabilityAndTraining.lean`](Papers/arxiv_2209_12871/StabilityAndTraining.lean)) uses the sensed VarMiON operator `M.evalSensed`, matching $\hat{\mathcal{S}} \circ \hat{\mathcal{P}}$.

### 2. Exponent of $C_{\mathcal{T}}$ in the Supremum Bound for $\|\mathbf{D}(\hat{\boldsymbol{\Theta}})\|_2$

- **Source location**: Section 4.4, Eq. (4.18) inside the proof of Theorem 4.1.
- **Note**: Eq. (4.18) writes
  $$\|\mathbf{D}(\hat{\boldsymbol{\Theta}})\|_2 \leq \|\mathbf{D}(\hat{\boldsymbol{\Theta}}_0)\|_2 + 2 L_D \sqrt{k}\, C_{\mathcal{T}}^2,$$
  squaring $C_{\mathcal{T}}$. However, the preceding step applies the $\ell^2$ sensor-vector bound from Eq. (4.13), $\|\hat{\boldsymbol{\Theta}}\|_2 \leq \sqrt{k}\, C_{\mathcal{T}}$, which gives $\|\hat{\boldsymbol{\Theta}} - \hat{\boldsymbol{\Theta}}_0\|_2 \leq 2\sqrt{k}\, C_{\mathcal{T}}$ linearly in $C_{\mathcal{T}}$ (under exact sensor evaluation at interior sensor nodes). Whenever $0 < C_{\mathcal{T}} < 1$ and $L_D > 0$, $2 L_D \sqrt{k}\, C_{\mathcal{T}}^2 < 2 L_D \sqrt{k}\, C_{\mathcal{T}}$, so the stated quadratic upper bound on $\|\mathbf{D}(\hat{\boldsymbol{\Theta}})\|_2$ does not hold in general.
- **Counterexample and formalization**:
  - `erratum_branchD_quadratic_bound_false` ([`Benchmarks.lean`](Papers/arxiv_2209_12871/Benchmarks.lean)) constructs a 1D VarMiON on $\Omega = (0, 1)$ with $k = 1$, $C_{\mathcal{T}} = 1/2$, $L_D = 1$, $\mathcal{T} = \{x \mapsto -1/2, x \mapsto 1/2\}$, and $\mathbf{D}(\hat{\boldsymbol{\Theta}}) = [\hat{\boldsymbol{\Theta}}_0 + 1/2]$, where all hypotheses hold while $\|\mathbf{D}(\hat{\boldsymbol{\Theta}}_1)\|_2 = 1 > 1/2 = \|\mathbf{D}(\hat{\boldsymbol{\Theta}}_0)\|_2 + 2 L_D \sqrt{k}\, C_{\mathcal{T}}^2$.
  - `varmionBranchDBound` and `branchD_spectralNorm_le` ([`StabilityAndTraining.lean`](Papers/arxiv_2209_12871/StabilityAndTraining.lean)) use the linear bound $\|\mathbf{D}(\hat{\boldsymbol{\Theta}}_0)\|_2 + 2 L_D \sqrt{k}\, C_{\mathcal{T}}$ in `varmion_stability`.

### 3. Residual Definition and Explicit Domain Hypotheses in Theorem 4.3

- **Source location**: Section 4.7, Theorem 4.3 (especially items 4 and 5) and Eqs. (4.31)–(4.32) of its proof.
- **Note (item 4 residual and $\mathcal{S} \circ \mathcal{P}$ slip)**: Item 4 literally writes
  $$C_{Q,h} = \sup_{(u^h, u) \in \mathcal{G}} C_Q(u^h - u), \qquad \mathcal{G} = \{(u, u^h) \in \mathcal{V} \times \mathcal{V}^h : u = \mathcal{S}(f, \theta, \eta),\, u^h = \mathcal{S} \circ \mathcal{P}(f, \theta, \eta),\, (f, \theta, \eta) \in \mathbb{X}^h\}.$$
  Here $u^h = \mathcal{S} \circ \mathcal{P}(f, \theta, \eta)$ omits the superscript $h$ on $\mathcal{S}^h$, and the supremum is taken over the PDE-to-discrete difference $u^h - u$ rather than the discrete-to-network residual $u^h - \hat{u} = (\mathcal{S}^h \circ \mathcal{P} - \hat{\mathcal{S}} \circ \hat{\mathcal{P}})(f, \theta, \eta)$ to which the output quadrature inequality Eq. (3.5) is actually applied in Eq. (4.32) of the proof. When $\mathcal{S}^h \circ \mathcal{P} = \mathcal{S}$ on $\mathbb{X}^h$, $\sup_{(u^h, u) \in \mathcal{G}} C_Q(u^h - u) = 0$ even though $C_Q(\mathcal{S}^h \circ \mathcal{P} - \hat{\mathcal{S}} \circ \hat{\mathcal{P}})$ and $\|\mathbf{K}(\theta^h)^{-1} - \mathbf{Q}(\hat{\boldsymbol{\Theta}})\|_2$ can be arbitrarily large.
- **Note (explicit domain hypotheses in `stiffnessInv_approx_bound`)**: The proof of Theorem 4.3 applies Corollary 4.1 and the output quadrature bound Eq. (3.5) at forcing functions $f = \mathbf{F}^\top \boldsymbol{\Phi}$ with $\|\mathbf{F}\|_2 = 1$ and homogeneous boundary flux $\eta = 0$. In `stiffnessInv_approx_bound` ([`GeneralizationAndStructure.lean`](Papers/arxiv_2209_12871/GeneralizationAndStructure.lean)), these implicit conditions are stated explicitly as hypotheses:
  - `hquad_out`: output quadrature accuracy `IsSqQuadApprox` for $(\mathcal{S}^h \circ \mathcal{P} - \hat{\mathcal{S}} \circ \hat{\mathcal{P}})(f, \theta, \eta)$ across $(f, \theta, \eta) \in \mathcal{F} \times \mathcal{T} \times \mathcal{N}$,
  - `hzero_N`: $0 \in \mathcal{N}$ (so $\eta = 0$ lies in the boundary-flux domain of Corollary 4.1), and
  - `hunit`: $\forall \mathbf{F} \in \mathbb{R}^q,\, \|\mathbf{F}\|_2 = 1 \implies \texttt{basisComb}\ \boldsymbol{\Phi}\ \mathbf{F} \in \mathcal{F}$ (making item 5 explicit directly in $\mathcal{F}$ so Corollary 4.1 applies to every unit-sphere forcing vector).
- **Counterexample and formalization**:
  - `erratum_stiffnessInv_exact_residual_false` ([`Benchmarks.lean`](Papers/arxiv_2209_12871/Benchmarks.lean)) exhibits a 1D VarMiON on $\Omega = (0, 1)$ with $\mathbf{K}(1)^{-1} = [1]$ and $\mathbf{Q}(\hat{\boldsymbol{\Theta}}) = 0$ where the exact-to-discrete quadrature constant supremum vanishes identically while $\|\mathbf{K}(1)^{-1} - \mathbf{Q}(\hat{\boldsymbol{\Theta}})\|_2 = 1$ (and the bound in Theorem 4.3 can be made smaller than $1$ by taking $\epsilon_h, \epsilon_s, \epsilon_t, \bar{C}_Q \to 0$).
  - `resQuadConstSup` and `stiffnessInv_approx_bound` ([`GeneralizationAndStructure.lean`](Papers/arxiv_2209_12871/GeneralizationAndStructure.lean)) define $C_{Q,h}$ as the supremum of $C_Q((\mathcal{S}^h \circ \mathcal{P} - \hat{\mathcal{S}} \circ \hat{\mathcal{P}})(f, \theta, \eta))$ over $(f, \theta, \eta) \in \mathcal{F} \times \mathcal{T} \times \mathcal{N}$, and `bench1D_joint_varmion_hypotheses` ([`Benchmarks.lean`](Papers/arxiv_2209_12871/Benchmarks.lean)) confirms joint satisfiability of all hypotheses on the 1D elliptic Neumann benchmark.

## Source & Attribution

- **Title**: *Variationally Mimetic Operator Networks*
- **Author(s)**: Dhruv Patel, Deep Ray, Michael R. A. Abdelmalik, Thomas J. R. Hughes, Assad A. Oberai
- **Copyright**: Copyright © 2022 Dhruv Patel, Deep Ray, Michael R. A. Abdelmalik, Thomas J. R. Hughes, Assad A. Oberai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.12871v3 (`arXiv:2209.12871v3`, submitted 2022-09-26, revised 2023-08-29); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers all theoretical definitions, lemmas, propositions, theorems, and corollaries in Sections 2, 3, 4 (4.1–4.7), 5, 6.1.3, 6.2, and Appendix A, together with a concrete 1D elliptic Neumann boundary value problem in `Benchmarks.lean` establishing joint intended-domain satisfiability of the main theorem hypotheses. Empirical neural-network training experiments in Section 6 (2D steady-state heat conduction and 2D advection-diffusion simulations) are not simulated numerically, while the analytical equations and architectures introduced in Sections 6.1.3 and 6.2 are formalized in `NonlinearAndComparison.lean`.
- **Formalization notes**: Three notation, constant-definition, and hypothesis adjustments in `arXiv:2209.12871v3` are documented (with compiling Lean counterexamples for the two substantive discrepancies) in `## Formalization Notes`.

## Module Map

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Eqs. (2.1)–(2.3)): Weak elliptic BVP on $H^1_g(\Omega)$ | [`VariationalDiscretization.lean`](Papers/arxiv_2209_12871/VariationalDiscretization.lean) | `MemH1ZeroDirichlet`, `h1ZeroDirichletSubmodule`, `IsWeakEllipticSolution` |
| Section 2.1 (Eqs. (2.4)–(2.9), Assumption 2.1, Remark 2.1): Galerkin FEM discretization & data projection | [`VariationalDiscretization.lean`](Papers/arxiv_2209_12871/VariationalDiscretization.lean) | `stiffnessMatrix`, `massMatrix`, `bdryMassMatrix`, `posDef_massMatrix`, `IsInvertibleStiffness`, `stiffnessMatrix_mulVec_eq_iff_discreteSpace`, `l2ProjFun`, `bdryProjFun`, `galerkinDiscreteSol` |
| Section 3 (Eqs. (3.1)–(3.7), Remark 3.1): Sensor sampling, VarMiON architecture, quadrature & training loss | [`Architecture.lean`](Papers/arxiv_2209_12871/Architecture.lean) | `sampleVec`, `dataSensingOp`, `VarMiON`, `VarMiON.eval`, `VarMiON.evalSensed`, `IsSqQuadApprox`, `sampleLoss`, `empiricalLoss` |
| Section 4 & Sections 4.1–4.3 (Eqs. (4.1)–(4.12), Assumptions 4.1–4.3, Definition 4.1, Lemma 4.1): Generalization error decomposition, stability/data assumptions & training-error bound | [`StabilityAndTraining.lean`](Papers/arxiv_2209_12871/StabilityAndTraining.lean) | `genError`, `numApproxError`, `numNetError`, `genError_le_breakup`, `IsSolOpStable`, `IsNumApproxBounded`, `IsDataLinftyBounded`, `IsEpsTrained`, `empiricalLoss_lt_of_isEpsTrained`, `numNetError_train_le`, `numNetError_train_le_epsTrained` |
| Section 4.4 (Eqs. (4.13)–(4.20), Assumption 4.4, Lemma 4.2, Theorem 4.1): Basis `L²` Cauchy–Schwarz bound & VarMiON stability | [`StabilityAndTraining.lean`](Papers/arxiv_2209_12871/StabilityAndTraining.lean) | `l2DomainNorm_basisComb_le`, `IsBranchDLipschitz`, `IsVarMiONBounded`, `varmionBranchDBound`, `branchD_spectralNorm_le`, `varmion_stability_of_sensed_bounds`, `varmion_stability` |
| Section 4.5 (Assumptions 4.5–4.6, Eqs. (4.21)–(4.23), Lemma 4.3): Finite covering net & nodal `ℓ²` quadrature estimates | [`GeneralizationAndStructure.lean`](Papers/arxiv_2209_12871/GeneralizationAndStructure.lean) | `IsDataNetCovered`, `exists_finite_covering_net`, `norm_sampleVec_le_of_isSqQuadApprox`, `norm_sampleVec_domain_le_of_isSqQuadApprox`, `norm_sampleVec_bdry_le_of_isSqQuadApprox` |
| Section 4.6 (Theorem 4.2, Corollary 4.1, Eqs. (4.24)–(4.27)): VarMiON generalization error bounds | [`GeneralizationAndStructure.lean`](Papers/arxiv_2209_12871/GeneralizationAndStructure.lean) | `genErrStabConst`, `genErrQuadConst`, `varmion_generalization_error`, `varmion_num_net_generalization_error` |
| Section 4.7 (Theorem 4.3, Eqs. (4.28)–(4.32)): Inverse Galerkin stiffness matrix approximation | [`GeneralizationAndStructure.lean`](Papers/arxiv_2209_12871/GeneralizationAndStructure.lean) | `sensorBasisMatrix`, `outBasisMatrix`, `outTrunkMatrix`, `coarseStiffnessInvApprox`, `resQuadConstSup`, `tildeQuadConst`, `stiffnessInv_approx_bound` |
| Section 5 (Eqs. (5.4)–(5.12)): Nonlinear Galerkin residual, nonlinear VarMiON & constrained VarMiON-c | [`NonlinearAndComparison.lean`](Papers/arxiv_2209_12871/NonlinearAndComparison.lean) | `nonlinearDiscreteResidual`, `dirichletBoundaryMatrix`, `nonlinearDiscreteSolFromMap`, `NonlinearVarMiON`, `NonlinearVarMiON.eval`, `NonlinearVarMiON.evalConstrained`, `exists_nonlinearVarMiON_eval_zero_ne_zero` |
| Sections 6.1.3 & 6.2: Zero-input consistency comparison with MIONet & single-input Eikonal specialization | [`NonlinearAndComparison.lean`](Papers/arxiv_2209_12871/NonlinearAndComparison.lean) | `MIONet`, `MIONet.eval`, `MIONet.eval_zero_forcing_of_map_zero`, `MIONet.eval_zero_bdry_of_map_zero`, `exists_varmion_avoids_zero_input_inconsistency` |
| Appendix A: Radial basis function trunk layer $\mathrm{RBF}(n, m)$ | [`NonlinearAndComparison.lean`](Papers/arxiv_2209_12871/NonlinearAndComparison.lean) | `rbfLayer`, `rbfLayer_pos`, `rbfLayer_le_one`, `rbfLayer_at_center`, `continuous_rbfLayer` |
| Concrete 1D elliptic Neumann BVP benchmark & formalization notes counterexamples | [`Benchmarks.lean`](Papers/arxiv_2209_12871/Benchmarks.lean) | `bench1D_isWeakEllipticSolution`, `bench1D_discretization_error_pos`, `bench1D_joint_varmion_hypotheses`, `erratum_branchD_quadratic_bound_false`, `erratum_stiffnessInv_exact_residual_false` |
