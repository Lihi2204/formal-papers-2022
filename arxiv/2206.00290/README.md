# Formalization of `arXiv:2206.00290v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Discrete Gradient Flow Approximations of High Dimensional Evolution Partial Differential Equations via Deep Neural Networks*
- **Authors**: Emmanuil H. Georgoulis, Michail Loulakis, and Asterios Tsiourvas
- **Copyright**: Copyright © 2022 Emmanuil H. Georgoulis, Michail Loulakis, and Asterios Tsiourvas (retained under the source license)
- **Source**: <https://arxiv.org/abs/2206.00290> (`arXiv:2206.00290v1`, June 1, 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL: <https://creativecommons.org/licenses/by/4.0/>, full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: The source preprint is provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2206.00290/`, `Papers/arxiv-2206.00290.lean`, and this `README.md` are an AI-generated formalization adapted from the source preprint (`arXiv:2206.00290v1`), translating its mathematical definitions, variational formulations, coercivity estimates, neural-network architecture, and benchmark PDE solutions into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized declarations live in `namespace Papers.arxiv_2206_00290` and are proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no open-conjecture hypotheses.

The source paper is a numerical analysis and computational PDE paper presenting two deep-neural-network discrete gradient flow methods (the Time Deep Nitsche Method and the Deep Wasserstein / JKO Method) together with analytical coercivity derivations and empirical numerical experiments (Tables 1–3). The compiled LaTeX source contains no formal `\begin{theorem}` or `\begin{lemma}` environments; accordingly, this formalization covers every compiled mathematical construction, variational characterization, coercivity estimate, network architecture specification, and exact analytical benchmark solution across Sections 2–5:

- **Variational formulations & `H⁻¹(Ω)` duality (Sections 2–3)**:
  - Continuous Dirichlet energy, Lax–Milgram existence and uniqueness of minimizers on `H¹₀(Ω)`, Deep Ritz excess-energy identity (Eq. (10)), and the Section 3 `H⁻¹(Ω)` dual-norm equivalence `‖∇(u - Ũ)‖²_{L²(Ω)} = ‖ΔŨ + F‖²_{H⁻¹(Ω)}` (`hNegOneNorm_poissonWeakResidual_eq`, `grad_norm_sq_eq_hNegOneNorm_sq`).
  - Backward-Euler `L²`-gradient flow step Euler–Lagrange equivalence and unconditional existence/uniqueness (Eq. (4)) on **both** `H¹₀(Ω)` (`W1p0`) and `H¹(Ω)` (`W1p`, homogeneous Neumann).
- **Space-time least squares & exact benchmark PDE solutions (Sections 2, 4, 5)**:
  - Coupled space-time least-squares functional (Eq. (8)) with nonnegativity and a.e. vanishing equivalence.
  - Exact PDE, initial-condition, boundary-condition, least-squares vanishing, strict positivity, and unit-probability-mass (`∫_{[0, 1]ᵈ} u(t, x) dx = 1`) verification of the Section 4 Dirichlet benchmark `u(t, x) = sin(t) sin(∑ᵢ xᵢ)` and the Section 5 Neumann / JKO benchmark `u(t, x) = (1/2) (exp(-d π² t) ∏ᵢ cos(π xᵢ) + 2)`.
- **DGM / LSTM-style residual neural network architecture (Sections 3.1, 4, 5)**:
  - Full `DgmBlock` and `DgmResNet` specification (Eq. (15)), exact parameter-count comparison with standard dense MLP layers, `Continuous` (`ReLU`) and `ContDiff` / `Differentiable` (`tanh`) regularity on both `Fin d → ℝ` and `EuclideanSpace ℝ (Fin d)`, concrete nonzero-gradient `tanh` network witness (`singleCoordNet`), and Sections 4–5 learning-rate schedules.
- **Continuous & discrete Nitsche coercivity analysis (Sections 3.1–3.2, 4)**:
  - Symmetric uniformly elliptic diffusion tensors (`TauCeti.PDE.UniformlyEllipticOn`, Eq. (13)), continuous Nitsche functional (Eqs. (11) and (14)) boundary consistency, finite-element inverse-trace coercivity (Eq. (16)), continuous backward-Euler Nitsche step coercivity, and an intended-domain non-vacuity witness on `[0, 1]²`.
  - Monte Carlo Nitsche functional `\tilde{N}(w; v)`, indefinite boundary-term inequality (Eq. (18)), sharp `3/8` and paper `1/4` discrete coercivity (Eq. (20)) under the implicit gradient-ratio penalty (Eq. (19)), Section 4 uniform penalty dominance (`practicalMaxPenalty`), Time Deep Nitsche step coercivity (Eq. (21)) specialized directly to smooth `DgmResNet` realizations, and intended-domain non-vacuity witnesses on `(0, 1)²` / `[0, 1]²` for both an affine field and a concrete `tanh`-activated `DgmResNet`.
- **2-Wasserstein JKO scheme & Sinkhorn–Knopp approximation (Sections 2, 5)**:
  - 2-Wasserstein coupling marginal and random-variable infimum characterizations, full strict mixture convexity of the JKO objective for all weights `a, b > 0` with `a + b = 1`, existence and uniqueness (`∃!`) of JKO steps, energy-dissipating discrete gradient flow sequences, and `1/2`-Hölder continuous-time generalized minimizing movement limit curves (`TauCeti.IsGeneralizedMinimizingMovement`) as `τ_k → 0` both on bounded domains (nonzero finite reference measure) and on `ℝᵈ` (full Lebesgue measure via Gaussian tilting).
  - Strict Hilbert projective contraction (`< 1`) and full Sinkhorn–Knopp iterate convergence for the Gaussian Gibbs kernel with `ε > 0`.
- **Computational experiments & cited background**:
  - Empirical SGD training runs, GPU timings, and reported numerical error tables (Tables 1–3 in Sections 4 and 5) are numerical experiments rather than mathematical claims; identification of the continuous-time JKO limit curve with the weak solution of the heat / Fokker–Planck PDE is cited background from Jordan–Kinderlehrer–Otto (1998, Section 2, line 210).

## Section-to-Module Map

| Paper section | Lean module | Main results |
|:--- |:--- |:--- |
| Section 2 (Eqs. (2)–(4)), Section 3 (Eq. (10), `H⁻¹(Ω)`) | `Papers/arxiv-2206.00290/Variational.lean` | `existsUnique_min_dirichletFunctional`, `dirichletFunctional_sub_eq_half_grad_norm_sq`, `hNegOneNorm_poissonWeakResidual_eq`, `grad_norm_sq_eq_hNegOneNorm_sq`, `isGlobalMin_backwardEulerFunctional_iff`, `existsUnique_min_backwardEulerFunctional`, `isGlobalMin_backwardEulerFunctionalH1_iff`, `existsUnique_min_backwardEulerFunctionalH1` |
| Section 2 (Eq. (8)), Sections 4–5 exact solutions | `Papers/arxiv-2206.00290/Benchmarks.lean` | `heatSpaceTimeLeastSquares_eq_zero_iff`, `heatSpaceTimeLeastSquares_dirichletBenchmarkSol_eq_zero`, `heatSpaceTimeLeastSquares_neumannBenchmarkSol_eq_zero`, `dirichletBenchmarkSol_heat_eq`, `neumannBenchmarkSol_heat_eq`, `neumannBenchmarkSol_neumann_zero`, `neumannBenchmarkSol_neumann_one`, `neumannBenchmarkSol_integral_unitCube` |
| Section 3.1 (Eq. (15)), Sections 4–5 schedules | `Papers/arxiv-2206.00290/ResNet.lean` | `DgmBlock`, `DgmResNet`, `DgmBlock.paramCount_eq_four_dense_add`, `DgmBlock.paramCount_eq_eight_dense`, `DgmResNet.continuous_eval_relu`, `DgmResNet.contDiff_eval_tanh`, `DgmResNet.differentiable_evalEuclidScalar_tanh`, `singleCoordNet`, `gradient_singleCoordNet_tanh_ne_zero` |
| Sections 3.1–3.2 (Eqs. (11), (13), (14), (16)) | `Papers/arxiv-2206.00290/NitscheContinuous.lean` | `uniformlyEllipticOn_of_isSymm_quadratic_bounds`, `continuousNitscheEnergy_eq_of_ae_eq_dirichlet`, `continuousNitscheEnergy_coercive_of_inverse_trace`, `continuousTimeNitscheLoss_coercive`, `exists_nondegenerate_continuousNitsche_coercive` |
| Section 3.2 (`\tilde{N}`, Eqs. (18)–(20)), Section 4 (Eq. (21)) | `Papers/arxiv-2206.00290/NitscheDiscrete.lean` | `abs_dirichlet_flux_sum_le`, `discreteNitscheEnergy_coercive_sharp`, `discreteNitscheEnergy_coercive`, `discretePenaltyThreshold_le_practicalMaxPenalty`, `timeDeepNitscheLoss_coercive`, `timeDeepNitscheLoss_coercive_dgmResNet`, `exists_nondegenerate_coercive_discreteNitsche`, `exists_nondegenerate_coercive_timeDeepNitsche_dgmResNet` |
| Sections 2 and 5 (Eq. (5), bounded-domain JKO) | `Papers/arxiv-2206.00290/JKO.lean` | `isCoupling_iff_marginals_eq`, `wassersteinEDist_sq_eq_iInf_coupling_expected_sq`, `mem_moreauYosidaResolvent_iff_isMin_jkoEnergyScaled`, `jkoObjective_convex_mixture_lt_of_integrable_exp`, `existsUnique_jkoStep_of_isFiniteMeasure`, `exists_jkoSequence_of_isFiniteMeasure`, `exists_isGeneralizedMinimizingMovement_jko_of_isFiniteMeasure` |
| Sections 2 and 5 (`ℝᵈ` Lebesgue JKO, Sinkhorn–Knopp) | `Papers/arxiv-2206.00290/JKOEuclidean.lean` | `existsUnique_jkoStep_volume`, `exists_jkoSequence_volume`, `exists_isGeneralizedMinimizingMovement_jko_volume`, `sinkhorn_gibbs_contraction`, `exists_tendsto_sinkhornPlan_gibbs` |
| Umbrella export | `Papers/arxiv-2206.00290.lean` | Public re-export of all seven modules |
