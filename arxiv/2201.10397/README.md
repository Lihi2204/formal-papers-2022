# Formalization of `arXiv:2201.10397`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wei Guo and Jing-Mei Qiu, *"A conservative low rank tensor method for the
Vlasov dynamics"* (`arXiv:2201.10397v1`).

## Source & Attribution

- **Title**: *A conservative low rank tensor method for the Vlasov dynamics*
- **Author(s)**: Wei Guo, Jing-Mei Qiu
- **Copyright**: Copyright © 2022 Wei Guo, Jing-Mei Qiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.10397 (`arXiv:2201.10397v1`, preprint dated 2022-01-25;
  journal version published in *SIAM Journal on Scientific Computing*, 2024,
  DOI: https://doi.org/10.1137/22m1473960)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and
  `formalization.yaml` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

---

## Overview & Scope

This formalization covers all analytical results, discrete conservative projection and truncation
constructions, hierarchical Tucker (HT) decompositions, local/global conservation theorems,
algorithms, remarks, and continuous initial-condition specifications in `arXiv:2201.10397v1`:

- **Section 2** (continuous Vlasov–Poisson moments, balance laws, Poisson–Ampere compatibility,
  and periodic total energy conservation),
- **Section 3** (1D1V low-rank representation, weighted $L^2_w$ projection and Proposition 3.1,
  discrete weighted projection and Proposition 3.2, conservative weighted SVD truncation and
  Proposition 3.3, Algorithm 1, velocity summation by parts, linear upwind operators, SSP
  multi-step and Shu–Osher Runge–Kutta time integrators, Proposition 3.4, Remark 3.5 nonlinear
  conservative / WENO3 spatial conservation and WENO3 velocity SBP counterexample, and Remark 3.6
  (Remark 3.6) mass/momentum projectors $P_1, P_2, P_3$),
- **Section 4** (4D hierarchical Tucker dimension tree and nestedness, unfolding rank bounds,
  2D2V conservative projection and Proposition 4.1, hierarchical HOSVD and conservative 2D2V
  truncation `consTrunc2D2V` (`(4.38)`), Proposition 4.2, Algorithm 2, naive HOSVD
  non-conservation witness, and Proposition 4.3 on 2D2V local and periodic mass/momentum
  conservation),
- **Section 5** (5th-order linear upwind operator, 2nd-order SSP multi-step scheme `sspML2`, and
  initial-condition definitions and exact moments for Examples 5.1–5.5).

Empirical floating-point simulation plots, conservation history figures, and runtime benchmarks
reported in Section 5 (`numerical.tex`) are not mathematical theorems and are outside the scope
of this formalization.

---

## Formalization Notes

During formalization of `arXiv:2201.10397v1` (`algorithm.tex`),
four substantive source discrepancies (Items 1–4) and two typographical index slips (Item 5)
were identified; each substantive discrepancy has a compiling counterexample under standard Lean
axioms in `Papers/arxiv_2201_10397/ErrataWitnesses.lean` alongside a sharp repaired theorem:

1. **Pointwise energy balance law (Equation `(2.9)`, `algorithm.tex:44`, `arXiv:2201.10397v1`)**:
   - *Source claim*: Equation `(2.9)` prints $\partial_t e + \nabla_{\mathbf{x}} \cdot \mathbf{Q} = 0$.
   - *Counterexample*: For a smooth 1D1V Vlasov–Poisson solution satisfying
     $\partial_x(\partial_t E + J) = 0$, the quantity $\partial_t E + J$ is spatially constant
     rather than zero in general, so $\partial_t e + \partial_x Q = E(\partial_t E + J)$ does not
     vanish pointwise (`Papers.arxiv_2201_10397.erratum_energy_eq_solution_nonzero`).
   - *Repair*: `Papers.arxiv_2201_10397.cont_energy_balance_1d` and
     `Papers.arxiv_2201_10397.cont_energy_balance` prove the exact pointwise identity
     $\partial_t e + \nabla_{\mathbf{x}} \cdot \mathbf{Q} = \mathbf{E} \cdot (\partial_t \mathbf{E} + \mathbf{J})$,
     and `Papers.arxiv_2201_10397.cont_periodic_total_energy_const_1d` proves that spatially
     integrated periodic total energy is conserved when $\varphi(t_0, \cdot)$ is periodic.
2. **Integrability hypothesis in Proposition 3.1 (`algorithm.tex:144–162`, `arXiv:2201.10397v1`)**:
   - *Source claim*: States that every $f \in L^2_w(\mathbb{R})$ with $w(v) = \exp(-v^2/2)$
     admits the orthogonal decomposition $f = w(v)(P_N(\tilde{f}) + (I - P_N)(\tilde{f}))$ with
     $\tilde{f} = f/w$ and finite moments $\rho, J, \kappa$.
   - *Counterexample*: `Papers.arxiv_2201_10397.erratum_prop_f_decomp_constant_not_memLp_rescale`
     shows that $f(x, v) = 1$ lies in $L^2_w(\mathbb{R})$ while $\tilde{f} = 1/w \notin L^2_w(\mathbb{R})$.
   - *Repair*: `Papers.arxiv_2201_10397.prop_f_decomp` assumes $\tilde{f} = f/w \in L^2_w(\mathbb{R})$
     (i.e. $f \in L^2_{1/w}(\mathbb{R})$), yielding finite moments of all polynomial orders and the
     exact decomposition `(3.12)`–`(3.13)`.
3. **Quadrature factor $h_v$ in 1D1V discrete inner product (Equations `(3.15)`, `(3.17)`, `(3.21)`, `algorithm.tex:176–180, 224–225, 253–256`, `arXiv:2201.10397v1`)**:
   - *Source claim*: Absorbs $h_v$ into $w_j = w(v_j) h_v$ in `(3.15)`
     ($\langle \mathbf{f}, \mathbf{g} \rangle_{\mathbf{w}} = \sum_j f_j g_j w_j$) while rescaling by
     $\mathbf{w}^{-1} \star \mathbf{f}$ (`(3.17)`) and dividing by $\|\cdot\|_{\mathbf{w}}^2$
     with $\langle \cdot, \cdot \rangle = h_v \sum_j \cdot$ in `(3.21)`.
   - *Counterexample*: When $h_v \neq 1$, this yields
     $\langle \mathbf{w}^{-1} \star \mathbf{f}, \mathbf{g} \rangle_{\mathbf{w}} = h_v^{-1} \langle \mathbf{f}, \mathbf{g} \rangle$,
     breaking rescaling duality and discrete mass conservation
     (`Papers.arxiv_2201_10397.erratum_discrete_weight_hv_mismatch`).
   - *Repair*: Following `(4.7)` (`algorithm.tex:449`), `Discrete1D1V.lean` keeps
     $w_j = w(v_j) > 0$ pointwise and factors $h_v$ outside the sum in `discWeightedInner hv w`,
     making `prop_f_decomp_d` and `prop_conservation` hold for all $h_v > 0$.
4. **Velocity-grid symmetry and non-degeneracy in Propositions 3.2 and 4.1 (`algorithm.tex:237–265`, `algorithm.tex:468–682`, `arXiv:2201.10397v1`)**:
   - *Source claim*: Omits grid/weight symmetry and non-degeneracy hypotheses for orthogonality
     of $\{\mathbf{1}_v, \mathbf{v}, \mathbf{v}^2 - c\mathbf{1}_v\}$ and positivity of the
     denominators in `(3.21)`.
   - *Counterexamples*:
     - `Papers.arxiv_2201_10397.erratum_discF1_asymmetric_momentum_mismatch` (nonzero
       $\langle \mathbf{1}_v, \mathbf{v} \rangle_{\mathbf{w}}$ breaks momentum conservation),
     - `Papers.arxiv_2201_10397.erratum_discF1_skew_kappa_mismatch` (nonzero
       $\langle \mathbf{v}^2, \mathbf{v} \rangle_{\mathbf{w}}$ breaks kinetic-energy conservation),
     - `Papers.arxiv_2201_10397.erratum_discF1_two_point_v3_degenerate` (a symmetric 2-point
       grid has $\mathbf{V}_3 = 0$).
   - *Repair*: `prop_f_decomp_d` (`DiscreteProjection1D1V.lean`), `prop_conservation`
     (`ConservativeTrunc1D1V.lean`), `prop_2d2v` (`HTFormat2D2V.lean`), and `prop_2d2v_cons`
     (`Conservation2D2V.lean`) explicitly assume positivity of weights and grid spacing,
     odd-moment symmetry ($\langle \mathbf{1}_v, \mathbf{v} \rangle_{\mathbf{w}} = 0$,
     $\langle \mathbf{v}^2, \mathbf{v} \rangle_{\mathbf{w}} = 0$), and non-degeneracy
     ($0 < \|\mathbf{V}_3\|_{\mathbf{w}}^2$ and $0 < \|\mathbf{v}\|_{\mathbf{w}}^2$).
5. **Typographical index slips (Equation `(4.3)`, `algorithm.tex:374`; Algorithm 2, `algorithm.tex:747`)**:
   - In `(4.3)`, the second summation upper bound is printed as $r_{\alpha_l}$
     instead of $r_{\alpha_r}$; `HTNestedness` and `HTTensor4D` use $r_{\alpha_r}$.
   - In Algorithm 2 Step 1 (`algorithm.tex:747`), "$\mathbf{U}_1^{(3)}$ and $\mathbf{U}_1^{(3)}$
     from `(4.15)` and `(4.16)`" refers to $\mathbf{U}_1^{(3)}$ and $\mathbf{U}_1^{(4)}$;
     `htF1` (`HTFormat2D2V.lean`) sets leaf frame `(4)` to the normalized velocity basis vectors
     from `(4.16)`.

---

## Module Map

Entry point: `Papers/arxiv_2201_10397.lean` (re-exports all 25 submodules under
`namespace Papers.arxiv_2201_10397`).

| Module | Source sections & equations | Main results |
| :--- | :--- | :--- |
| `ContinuousBalance.lean` | §2 (`(2.3)`–`(2.9)`) | Continuous 1D1V & multi-D moments; `cont_mass_balance_1d`, `cont_momentum_balance_1d`, `cont_energy_balance_1d`, `cont_ampere_compat_of_poisson_1d`, `cont_periodic_total_energy_const_1d`, Gaussian witness |
| `ContinuousBalanceMultiD.lean` | §2 (`(2.7)`–`(2.9)`) | Multi-D `cont_mass_balance`, `cont_momentum_balance`, `cont_energy_balance`, `d = 2` witness |
| `ContinuousWeightedL2.lean` | §3.2 (`(3.9)`, `(3.10)`) | `gaussianWeight`, `contWeightedInner`, `TauCeti.weightL2Isometry` bridge, Gaussian/Hermite moments |
| `ContinuousProjection.lean` | §3.2 (`(3.11)`–`(3.13)`, Prop. 3.1) | `contProjP1`–`contProjP3`, Hilbert `starProjection` bridge, repaired `prop_f_decomp` |
| `Examples1D1V.lean` | §3.1 (`(3.1)`), §3.2, §5 (Ex. 5.1–5.3) | `contLowRank1D`, 1D1V test initial conditions & moments, nontrivial `contConservPart`/`contNonconservPart` witness |
| `Discrete1D1V.lean` | §3.3 (`(3.14)`–`(3.16)`) | `discInner`, `discWeightedInner`, `lowRankMat`, discrete 1D1V macroscopic moments |
| `DiscreteProjection1D1V.lean` | §3.3 (`(3.17)`–`(3.21)`, Prop. 3.2, Rem. 3.6) | `discOrthoBasisMat`, `discProjP1`–`discProjP3`, `discF1`/`discF2`, repaired `prop_f_decomp_d` |
| `ConservativeTrunc1D1V.lean` | §3.3 (`(3.22)`, `(3.23)`, Prop. 3.3, Rem. 3.6, Alg. 1) | `weightedTruncSvd`, `consTrunc1D` / `consTrunc1DBy`, `prop_conservation`, `alg1ConsTrunc_eq_consTrunc1D`, `Fin 3`/`Fin 4` separation witnesses |
| `DiscreteFluxOps.lean` | §3.1, §3.3 (Prop. 3.4) | `IsPeriodicFluxDiffOp`, `intervalFluxDiff`, `laxFriedrichs1DNumFlux`, `discrete_ampere_compatibility`, `ZMod 4` witnesses |
| `VelocitySBP.lean` | §3.3 (`(3.26)`), §5 | `VanishesOnCollar`, `HasVelSBP`, 1st/5th-order linear upwind (`upwind1*`, `upwind5*`), `Fin 4`/`Fin 7` collar witnesses |
| `FluxAndTimeSBP.lean` | §3.3, §5 (`sspML2`) | `IsSSP`, `linearMultistep_cons_linear_invariant`, `shuOsherTruncStages_cons_linear_invariant`, `sspML2`, `sspML2_witness` |
| `VlasovOp1D.lean` | §3.1 (`(3.6)`), §3.3 (`(3.24)`–`(3.28)`) | `vlasovOp1D`, `lowRankAddBasis1D`, flux-split moments (`discJPos`..`discSigmaNeg`), `vlasovOp1D_moments_eq` |
| `LocalConservation1D1V.lean` | §3.3 (Prop. 3.4, Rem. 3.6) | `prop_cons_forwardEuler`, `prop_cons_linearMultistep`, `prop_cons_sspML2`, `prop_cons_shuOsherTruncStages`, `prop_cons_P1_*`, `prop_cons_P2_*` |
| `LocalConservation1D1VWitness.lean` | §3.3 | `zmod4_fin7_vp_step_witness`, `prop_cons_shuOsherTruncStages_collar_witness` |
| `NonlinearSpatial1D1V.lean` | §3.3 (Rem. 3.5) | `weno3PeriodicPosOp`, `weno3PeriodicNegOp`, `vlasovOp1D_nonlinearDx_moments_eq`, `prop_cons_nonlinearDx_*`, `rem35_weno3_spatial_witness` |
| `HTFormatDefs.lean` | §4.1 (Fig. 4.1, `(4.3)`, `(4.4)`) | `shape4D`, `Tensor4D`, `DimTree`, `DimTree.toDimensionTree`, `HTNestedness`, `HTTensor4D`, `HTTensor4D.eval` |
| `HTInner2D2V.lean` | §4.1–§4.2 (`(4.7)`, `(4.10)`, `(4.25)`) | `HTTensor4D.toTuckerDecomp`, rank bounds, `discWeightedInner2D`, `discInner2D`, 2D2V macroscopic moments |
| `HTFormat2D2V.lean` | §4.2 (Fig. 4.2, Prop. 4.1, `(4.17)`, `(4.19)`) | `htBasisV2D`, `htLiftProj2D2V`, `htF1`, repaired `prop_2d2v` |
| `Conservation2D2V.lean` | §4.2 (`(4.37)`, `(4.38)`, Prop. 4.2, Alg. 2) | `hosvdTrunc4D`, `postProjTrunc2D2V`, `consTrunc2D2V`, `prop_2d2v_cons`, `alg2ConsTrunc_eq_consTrunc2D2V` |
| `Conservation2D2VWitness.lean` | §4.2 | `naive_hosvd_violates_conservation_2d2v` on `Tensor4D 1 1 3 3` |
| `VlasovOp2D2V.lean` | §4 (`(4.1)`), §4.2 | `vlasovOp2D2V`, `divX2D`, 2D2V flux-split moments (`discJ1Pos2D`..`discSigma22Neg2D`), `vlasovOp2D2V_moments_eq` |
| `LocalConservation2D2V.lean` | §4.2 (Prop. 4.3) | `IsFinPeriodicFluxDiffOp`, `prop_cons_2d2v_forwardEuler`, `prop_cons_2d2v_linearMultistep`, `prop_cons_2d2v_sspML2_periodic`, `prop_cons_2d2v_shuOsherTruncStages` |
| `LocalConservation2D2VWitness.lean` | §4.2 | `tensor4d_2_2_7_7_vp_step_witness`, `prop_cons_2d2v_shuOsherTruncStages_collar_witness` |
| `Examples2D2V.lean` | §5 (Ex. 5.4, Ex. 5.5) | `weakLandauInit2D`, `twoStreamInit2D`, `weakLandauInit2D_moments`, `twoStreamInit2D_moments` |
| `ErrataWitnesses.lean` | §2 (`(2.9)`), §3.2 (Prop. 3.1), §3.3 (`(3.15)`, Prop. 3.2, Rem. 3.5 `(3.26)`) | Compiling counterexamples for Source Notes 1–4 (`erratum_*`) and nonlinear WENO3 SBP failure (`weno3UpwindPosOp_violates_sbp`) |
