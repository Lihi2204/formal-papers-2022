# Safety Envelope for Orthogonal Collocation Methods in Embedded Optimal Control (`arXiv:2211.14853v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical foundations, safety
envelope theorems, academic benchmark analysis, and curvilinear autonomous valet parking optimal
control formulation from `arXiv:2211.14853v2`, proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). All paper declarations are isolated in
`namespace Papers.arxiv_2211_14853`.

## Source & Attribution

- **Title**: *Safety Envelope for Orthogonal Collocation Methods in Embedded Optimal Control*
- **Authors / Creators**: Jean Pierre Allamaa, Panagiotis Patrinos, Herman Van der Auweraer,
  Tong Duy Son
- **Copyright**: Copyright © 2022 Jean Pierre Allamaa, Panagiotis Patrinos, Herman Van der Auweraer,
  Tong Duy Son (retained under CC BY 4.0)
- **Source**: [arXiv:2211.14853 (v2)](https://arxiv.org/abs/2211.14853) (`arXiv:2211.14853v2`,
  submitted 2022-11-27, updated 2023-07-09; compiled TeX source `ecc23_safetyenvelopecollocation.tex`)
- **License**: Creative Commons Attribution 4.0 International
  ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/);
  [legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of warranties**: The original source work is provided as-is without warranties of any
  kind (see [CC BY 4.0 Section 5](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation notice**: This Lean 4 formalization (`Papers/arxiv_2211_14853/*.lean`
  and this `README.md`) is an AI-generated adaptation and formal verification derived from the
  preprint above, building on `PaperLib.Analysis.Polynomial.BernsteinEnvelope` and
  `PaperLib.Optimization.Control.MaximumPrinciple.Basic`.
- **Non-endorsement**: No endorsement by the original authors, their institutions, or arXiv is
  implied.

## Mathematical Scope

- **Covered in Lean (Sections 2–5.1)**:
  - Sections 2–3.1 (Eqs. (1)–(4)): continuous Bolza OCP, discrete-time OCP transcription,
    single-shooting vs. multiple-shooting equivalence, generic and Lagrange polynomial basis
    expansions, affine time scaling, Legendre–Gauss–Lobatto (LGL) collocation nodes, quadrature
    weights, and polynomial exactness (`2P - 1`) (`OptimalControl.lean`).
  - Section 3.2 (Eqs. (5)–(7) and DOF bound): Legendre polynomial Rodrigues formula, endpoint
    normalization, and orthogonality, Legendre-spline orthogonal collocation, physical-time ODE
    equivalence, and DOF/uniqueness analysis (`Collocation.lean`).
  - Section 4.1 (Eqs. (8)–(13)): Bernstein enclosure and Cargo–Shisha endpoint exactness for
    Legendre splines (`PaperLib.Analysis.Polynomial.BernsteinEnvelope`), vector-valued safety
    envelope box constraints, convexity, SOCSE NLP cost and feasibility bridged to continuous Bolza
    safety, nodal-vs-continuous unsafety witness, and degree-2 SOCSE witness for the academic OCP
    (`SafetyEnvelope.lean`).
  - Section 4.2 (Eq. (14)): exact two-switching Pontryagin optimality and uniqueness among
    continuous-control admissible processes for the constrained academic OCP
    (`AcademicExample.lean`).
  - Section 5.1 (Eqs. (15)–(17)): curvilinear Frenet–Serret error-frame transformation and ODE
    derivation with a curved-track witness, 10-state 3-DoF single-track model and
    velocity-dependent dynamic–kinematic blending, track-limit singularity avoidance, NMPC
    time-varying-reference quadratic/parking stage costs, and AVP SOCSE continuous track safety
    with a concrete 10-state vehicle maneuver witness (`AutonomousValetParking.lean`).
- **Outside formal scope**: empirical numerical solver timings, simulation plots, and hardware
  Vehicle-in-the-Loop (ViL) experiments in Tables 1–2 and Section 5.2.

## Module Structure & Source Correspondence

| Source section / equations | Module | Key Lean declarations |
| :--- | :--- | :--- |
| Reusable Legendre-to-Bernstein theory | `PaperLib/Analysis/Polynomial/BernsteinEnvelope.lean` | `Polynomial.rodrigues_legendre_real`, `Polynomial.monomialToBernsteinMatrix`, `Polynomial.affineUnitToSymmMatrix`, `Polynomial.legendreCoeffMatrix`, `Polynomial.legendreToBernsteinMatrix`, `Polynomial.box_bounds_of_legendreToBernstein_box`, `Polynomial.sInf_image_legendre_eq_inf'_iff`, `Polynomial.sSup_image_legendre_eq_sup'_iff` |
| Sec. 2–3.1 (Eqs. (1)–(4)) | `Papers/arxiv_2211_14853/OptimalControl.lean` | `IsContinuousBolzaFeasible`, `bolzaObjective`, `IsDiscreteOCPFeasible`, `discreteOCPCost`, `isDiscreteDynamics_iff_eq_stateRollout`, `isDiscreteOCPFeasible_iff_singleShooting`, `basisExpansion`, `lagrange_basisExpansion_eval_node`, `eval_eq_lagrange_basisExpansion_of_natDegree_le`, `affineTime`, `invAffineTime`, `bijOn_affineTime`, `integral_affineTime_eq`, `lglQuadrature`, `eval_derivative_legendre_gllRefNodes_interior`, `gllRefWeights_zero`, `gllRefWeights_last`, `lglQuadrature_exact_poly`, `lglQuadrature_affineTime_exact_poly` |
| Sec. 3.2 (Eqs. (5)–(7) & DOF bound) | `Papers/arxiv_2211_14853/Collocation.lean` | `legendre_rodrigues`, `legendre_eval_one`, `legendre_orthogonal`, `legendreSpline`, `legendreSpline_eq_transpose_mulVec`, `legendreSplineDeriv`, `SatisfiesCollocationDynamics`, `NotOverconstrained`, `exists_ne_zero_ker_of_lt_dofCount`, `existsUnique_legendreSpline_collocation_ivp`, `existsUnique_legendreSpline_lgl_ivp`, `exists_nonunique_collocation_of_eq_dofCount` |
| Sec. 4.1 (Eqs. (8)–(13)) & Sec. 4.2 witness | `Papers/arxiv_2211_14853/SafetyEnvelope.lean` | `safetyEnvelopeCoeffs`, `SatisfiesEnvelopeBox`, `continuous_box_safety_of_envelope`, `continuous_box_safety_physical_horizon`, `convex_setOf_satisfiesEnvelopeBox`, `safety_envelope_min_exact_iff`, `safety_envelope_max_exact_iff`, `socseNLPCost`, `socseNLPCost_eq_lglQuadrature`, `socseNLPCost_eq_bolzaObjective_of_poly`, `IsSOCSEFeasible`, `isSOCSEFeasible_continuous_safety`, `exists_nodal_safe_continuously_unsafe`, `exists_academic_socse_feasible_witness` |
| Sec. 4.2 (Eq. (14)) | `Papers/arxiv_2211_14853/AcademicExample.lean` | `academicDyn`, `academicLag`, `academicCost`, `IsAcademicAdmissible`, `exists_academic_optimal_process`, `academic_optimal_unique_of_continuous` |
| Sec. 5.1 (Eqs. (15)–(17) & curvilinear error coordinates) | `Papers/arxiv_2211_14853/AutonomousValetParking.lean` | `curvilinearW`, `curvilinearTheta`, `hasDerivAt_curvilinearError_of_cartesian`, `exists_curvilinearError_curved_track_witness`, `avpDynamicRHS`, `avpFusedRHS`, `avp_curvilinear_singularity_free_of_box`, `avpQuadraticStageCost`, `avpQuadraticStageCost_convex`, `avpParkingWeight`, `avpParkingCost`, `avpFullStageCost`, `avpSOCSENLPCost`, `avp_socse_track_safety_and_cost_nonneg`, `exists_avp_socse_feasible_witness` |

## Formalization Notes

Six minor typographical or statement discrepancies in the compiled source
`ecc23_safetyenvelopecollocation.tex` (`arXiv:2211.14853v2`) were identified and resolved via
repaired formulations (each accompanied by a compiling Lean counterexample proved under standard
Lean axioms only):

1. **Interior LGL quadrature weights (Section 3.1, Eq. (4), `ecc23_safetyenvelopecollocation.tex:172-176`, `arXiv:2211.14853v2`)**:
   The printed formula writes $w_i = 2 / (N(N-1)\mathcal{L}_{N-1}(\tau_i))$ without squaring
   $\mathcal{L}_{N-1}(\tau_i)$ in the denominator. At $N = 3$ ($P = 2$, $\tau_1 = 0$),
   $\mathcal{L}_2(0) = -1/2$, giving $-2/3 < 0$ and weight sum $0 \ne 2 = \int_{-1}^1 1\,\mathrm{d}\tau$
   (`Papers.arxiv_2211_14853.printedLGLWeight_three_interior_eq`,
   `Papers.arxiv_2211_14853.printedLGLWeight_three_sum_ne_two`). The formalization uses the
   standard squared-denominator weights $w_i = 2 / (N(N-1)\mathcal{L}_{N-1}(\tau_i)^2)$
   (`NumericalAnalysis.SummationByParts.gllRefWeights_eq_legendre_sq`,
   `Papers.arxiv_2211_14853.gllRefWeights_two_one`,
   `Papers.arxiv_2211_14853.lglQuadrature_exact_poly`).
2. **Triangularity of $\mathbf{L}_M$ (Section 3.2, Eq. (6), `ecc23_safetyenvelopecollocation.tex:190`, `arXiv:2211.14853v2`)**:
   Under ascending monomial order $v(\tau) = [1, \tau, \dots, \tau^M]^\top$, row $j$ of
   $\mathbf{L}_M$ encodes $\mathcal{L}_j$ (degree $j$), so $\mathbf{L}_M$ is lower triangular
   rather than upper triangular; for every $M \ge 2$, entry $(2, 0)$ equals $-1/2 \ne 0$
   (`Papers.arxiv_2211_14853.not_isUpperTriangular_legendreCoeffMatrix`, repaired by
   `Polynomial.legendreCoeffMatrix_eq_zero_of_lt`).
3. **Uniqueness when the DOF bound is active (Section 3.2, `ecc23_safetyenvelopecollocation.tex:195-201`, `arXiv:2211.14853v2`)**:
   In `ecc23_safetyenvelopecollocation.tex` (`arXiv:2211.14853v2`), the DOF inequality
   $(N_u + N_x)(M + 1) \ge N_x(N + 1)$ appears inline in Section 3.2, while its earlier displayed
   equation and accompanying remark claiming unique determination at active equality are commented
   out (`@removed`). For completeness, the formalization clarifies that equality
   $(N_u + N_x)(M + 1) = N_x(N + 1)$ does not guarantee uniqueness when $N_u > 0$: for
   $N_x = N_u = M = 1$ and $N = 3$ LGL nodes $\{-1, 0, 1\}$, both sides equal $4$, yet $\dot{x} = u$
   on $[0, 1]$ with $x(-1) = 0$ admits multiple distinct degree-$1$ spline solutions
   (`Papers.arxiv_2211_14853.exists_nonunique_collocation_of_eq_dofCount`). Unique determination
   holds in the fixed-control / autonomous IVP setting $N_u = 0$, $M = N$ on any $N$ pairwise
   distinct nodes (`Papers.arxiv_2211_14853.existsUnique_legendreSpline_collocation_ivp`,
   `Papers.arxiv_2211_14853.existsUnique_legendreSpline_lgl_ivp`).
4. **Summation index in Bernstein coefficients (Section 4.1, Eq. (9a), `ecc23_safetyenvelopecollocation.tex:227`, `arXiv:2211.14853v2`)**:
   The printed sum writes $b_j = \sum_{k=0}^M a_j \binom{j}{k} / \binom{M}{k}$ with $a_j$ in place
   of $a_k$. For $M = 1$ and $P(t) = t$ ($a = [0, 1]$), this evaluates to $b_1^{\mathrm{prt}} = 2$
   instead of $P(1) = 1$ (`Papers.arxiv_2211_14853.printedBernsteinCoeff_one_ne_eval`). The
   formalization uses the intended index $a_k$ (`Polynomial.monomialToBernsteinMatrix`).
5. **Triangularity of $\mathcal{E}$ (Section 4.1, Eq. (10b), `ecc23_safetyenvelopecollocation.tex:239-243`, `arXiv:2211.14853v2`)**:
   Under ascending monomial order $v(\tau) = \mathcal{E} v(\tau_*)$ with $\tau = 2\tau_* - 1$, row
   $j$ contains the binomial coefficients of $(2\tau_* - 1)^j$, so $\mathcal{E}$ is lower triangular
   with $\mathcal{E}_{1, 0} = -1 \ne 0$ for all $M \ge 1$
   (`Papers.arxiv_2211_14853.not_isUpperTriangular_affineUnitToSymmMatrix`, repaired by
   `Polynomial.affineUnitToSymmMatrix_eq_zero_of_lt` while preserving
   $\mathcal{C} = \mathcal{B} \mathcal{E}^\top \mathbf{L}_M^\top$).
6. **Bracketing of the Mayer terminal cost (Section 4.1, Eq. (13), `ecc23_safetyenvelopecollocation.tex:258-259`, `arXiv:2211.14853v2`)**:
   The printed objective brackets $\phi(\alpha_x^\top \mathbf{L}_M v(1))$ inside the factor $t_f / 2$
   scaling the quadrature sum, whereas only the running integral scales by $(t_f - t_0) / 2$ under
   the change of variables from Eq. (1). On $[0, 1]$ with $\phi \equiv 1$ and $l \equiv 0$, the
   bracketed expression evaluates to $1/2 \ne 1$
   (`Papers.arxiv_2211_14853.socseNLPCost_ne_bracketed_terminal`). The formalization leaves the
   terminal cost unscaled in `Papers.arxiv_2211_14853.socseNLPCost`, matching
   `Papers.arxiv_2211_14853.bolzaObjective` via
   `Papers.arxiv_2211_14853.socseNLPCost_eq_bolzaObjective_of_poly`.
