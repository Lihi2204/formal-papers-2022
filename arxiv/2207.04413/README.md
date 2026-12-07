# Formalization of `arXiv:2207.04413v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, variational theory, Hessian rank and slice reductions, analytic continuation results, and symmetry properties from the preprint *A numerical analysis of planar central and balanced configurations in the $(n+1)$-body problem with a small mass* (`AlgorithmNmasZeroFinal.tex`).

## Formalization Notes

All notes below refer strictly to the compiled LaTeX source `AlgorithmNmasZeroFinal.tex` of `arXiv:2207.04413v1`. Every discrepancy is accompanied by a repaired formalization in the main modules and a compiling Lean counterexample on genuine planar $n$-body configurations in [`ErrataCounterexamples.lean`](Papers/arxiv_2207_04413/ErrataCounterexamples.lean).

---

### 1. Relative coordinate box $B_\delta(\mathbf{q}_0^{(k,l)})$ in Algorithm 2 (Step 3 and Property 3)

- **Source location**: Section 3, `Algorithm 2` (lines 788–816), Step 3 (lines 807–814) and Property 3 (lines 854–859) of `AlgorithmNmasZeroFinal.tex` (`arXiv:2207.04413v1`).
- **Note**: Step 3 searches for the $(n+1)$-body configuration in the componentwise relative box
  $$B_\delta(\mathbf{q}_0^{(k,l)}) = \{\mathbf{q} \mid |x_i - x_{0i}| \le \delta |x_{0i}|,\; |y_i - y_{0i}| \le \delta |y_{0i}|,\; i = 1,\dots,n+1\}.$$
  Whenever any coordinate of the unperturbed configuration vanishes ($x_{0i} = 0$ or $y_{0i} = 0$), the corresponding inequality forces $x_i = 0$ or $y_i = 0$ identically for every $\delta$. An analytic continuation branch moving away from a coordinate axis cannot remain in $B_\delta(\mathbf{q}_0^{(k,l)})$ for $m_{n+1} > 0$.
- **Lean counterexample**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2207_04413/ErrataCounterexamples.lean), for the equal-mass $(2+1)$ equilateral witness `(m2Eq, q0Pair, q0L4)` (where `q0Pair 0 1 = 0`), `erratum1_eq_y_neg` proves `qEq t 0 1 < 0` for all $t > 0$, `erratum1_relBoxNeighborhood_eq_fails` proves `(qEq t, qNextEq t) ∉ relBoxNeighborhood δ q0Pair q0L4` for every $\delta \in \mathbb{R}$, and `erratum1_relBoxNeighborhood_fails` establishes the same failure for any rotational-slice analytic continuation branch near $m_3 = 0$.
- **Formalized statement**: Replace the relative tolerance box with the absolute coordinate box `absBoxNeighborhood δ q₀ q₀Next` ($|x_i - x_{0i}| \le \delta$, $|y_i - y_{0i}| \le \delta$). `alg1_mem_absBoxNeighborhood_eventually` ([`AnalyticContinuation.lean`](Papers/arxiv_2207_04413/AnalyticContinuation.lean)) and `erratum1_absBoxNeighborhood_holds` verify box containment for every $\delta > 0$, while `alg1_mem_relBoxNeighborhood_eventually` proves eventual containment in `relBoxNeighborhood` when all initial coordinates of `q₀` and `q₀Next` are nonzero.

---

### 2. Summation range in the radial RMS error $\Delta R_m$

- **Source location**: Section 4, definitions of $(k_0, l_0)$ and $\Delta R_m$ (lines 922–935) of `AlgorithmNmasZeroFinal.tex` (`arXiv:2207.04413v1`).
- **Note**: Both the nearest-neighbor matching objective $(k_0, l_0)$ and the radial RMS deviation
  $$\Delta R_m = \sqrt{\frac{1}{\mathcal{N}} \sum_{1 \le i < j \le n} |\widehat{R}_{ij}^{(m)} - R_{ij}^{(k_0, l_0)}|^2}$$
  sum over $1 \le i < j \le n$ ($n(n-1)/2$ primary pairs) while dividing by $\mathcal{N} = n(n+1)/2$, which is the pair count for $n+1$ bodies. Omitting pairs involving the $(n+1)$-th body undercounts both the matching distance and the RMS deviation, and assigns zero error to configurations whose primary geometry agrees while their $(n+1)$-th body differs.
- **Lean counterexample**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2207_04413/ErrataCounterexamples.lean):
  - `erratum2_card_ne_n_succ` proves `(Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).card ≠ n * (n + 1) / 2` for every $n \ge 1$.
  - `erratum2_positive_mass_cc_underestimate` constructs two distinct normalized equal-mass ($m = (1/2, 1/2, 1/2)$) central configurations — the collinear Euler configuration `appendConfig q0Pair 0` (verified in `eulerCollinear3_isNormalizedBalancedConfig`) and the Lagrange equilateral configuration `appendConfig (qEq (1/2)) (qNextEq (1/2))` — showing `0 < rmsRadialErrorWrong Q₁ Q₂ < rmsRadialError Q₁ Q₂`.
  - `erratum2_zero_wrong_positive_true` shows `rmsRadialErrorWrong` vanishes between `appendConfig q0Pair 0` and `appendConfig q0Pair q0L4` while `rmsRadialError` is strictly positive.
- **Formalized statement**: `rmsRadialError` ([`SymmetryAndExamples.lean`](Papers/arxiv_2207_04413/SymmetryAndExamples.lean)) sums over all $1 \le i < j \le n + 1$, recovering metric definiteness (`rmsRadialError_eq_zero_iff`) and convergence (`tendsto_rmsRadialError`).

---

### 3. Symmetry inheritance omits invariance of the restricted equilibrium $\mathbf{q}_{0,n+1}$

- **Source location**: Section 4.1(1) (lines 978–980), Section 4.2(1) (lines 1126–1130), and Section 5(1) (lines 1243–1245) of `AlgorithmNmasZeroFinal.tex` (`arXiv:2207.04413v1`).
- **Note**: These items state that if the $n$-body primary configuration $\mathbf{q}_0^{(k)}$ has a reflection symmetry (with respect to an axis, or specifically the $x$- or $y$-axis) or origin symmetry, then the continued $(n+1)$-body configuration $\mathbf{q}^{(k,l)}$ inherits the same symmetry. When $\mathbf{q}_{0,n+1}^{(k,l)}$ is not fixed by that symmetry, the limit configuration $(\mathbf{q}_0^{(k)}, \mathbf{q}_{0,n+1}^{(k,l)})$ itself fails the symmetry, and nearby branches for $m_{n+1} > 0$ also fail it modulo every permutation in $S_{n+1}$.
- **Lean counterexample**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2207_04413/ErrataCounterexamples.lean), `q0Pair = [(-1, 0), (1, 0)]` is invariant under both $x$-axis reflection and origin inversion (`q0Pair_reflectXConfig`, `q0Pair_rotPiConfig`). However, at the off-axis restricted equilibria `q0L4 = (0, √3)` (isotropic case) and `q0AnisoL4` (anisotropic case $\mathrm{diag}(1, 3/10)$), `erratum3_central_symmetry_broken`, `erratum3_eq_branch_symmetry_broken`, and `erratum3_aniso_symmetry_broken` prove that the analytic continuation branches near $m_3 = 0$ fail both `reflectXConfig` and `rotPiConfig` modulo every permutation $\sigma \in S_3$.
- **Formalized statement**: Adding the invariance hypothesis $O \mathbf{q}_{0,n+1} = \mathbf{q}_{0,n+1}$ yields sharp individual-branch symmetry inheritance (`symm_inheritance_of_analytic_branch`, `prop4_analyticContinuation_reflectX`, `prop4_analyticContinuation_reflectY`, `prop4_analyticContinuation_rotPi`, and `prop4_analyticContinuation_central_symm` in [`SymmetryAndExamples.lean`](Papers/arxiv_2207_04413/SymmetryAndExamples.lean)).

---

### 4. Intermediate proof steps in the proof of Proposition 4

- **Source location**: Section 3, proof of `Proposition 4` (compiled counter Proposition 6, lines 620–774): fixed-$\lambda$ formulation (line 648), restricted-equation scaling (line 699, Eq. (3.16) on lines 711–717), and weighted variational derivatives (Eqs. (3.18)–(3.19) on lines 745–764) of `AlgorithmNmasZeroFinal.tex` (`arXiv:2207.04413v1`). Note that the statement of `Proposition 4` itself is mathematically sound and is proved unconditionally in [`AnalyticContinuation.lean`](Papers/arxiv_2207_04413/AnalyticContinuation.lean).
- **Note**:
  1. *Fixing $\lambda = U_n(\mathbf{m}, \mathbf{q})$*: Holding $\lambda$ equal to the $n$-body potential rather than $U_{n+1}(\mathbf{m}, m_{n+1}, \mathbf{q}, \mathbf{q}_{n+1})$ produces solutions to the fixed-$\lambda$ residual (`fixedLamRelEqVec`) that generally fail the normalization $I_{\mathbf{S}} = 1$ (and thus fail the normalized relative equilibrium equations for $m_{n+1} > 0$).
  2. *Zero-mass degeneracy of Eq. (3.16) and mass-weight mismatch in Eqs. (3.18)–(3.19)*: Multiplying $\nabla_{\mathbf{q}_{n+1}} V$ by $m_{n+1}$ gives $\nabla_{\mathbf{q}_{n+1}} \mathfrak{f} = 0$ identically at $m_{n+1} = 0$ everywhere, including non-equilibrium positions. Likewise, differentiating $\mathfrak{f} = U_{n+1} + (\lambda / 2) I_{n+1}$ with respect to $\mathbf{q}$ includes mass weights $m_i$ (i.e., $m_i \mathbf{f}_i^{(n+1)}$ at fixed $\lambda$, plus $\partial \lambda / \partial \mathbf{q}$ if $\lambda$ varies), so $\nabla_{\mathbf{q}} \mathfrak{f}$ and $D_{\mathbf{q}}^2 \mathfrak{f}$ differ from $\mathbf{f}$ and $D_{\mathbf{q}} \mathbf{f}$ whenever $m_i \ne 1$.
- **Lean counterexamples**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2207_04413/ErrataCounterexamples.lean):
  - `erratum4_fixed_lam_not_normalized` exhibits the equilateral family `(triConfig (√(1+t)) t, triNext (√(1+t)) t)` satisfying `fixedLamRelEqVec = 0` for all $t > 0$ and converging to `(q0Pair, q0L4)`, while `matInertiaOrigin = 1 + 4t ≠ 1` and `relEqVec ≠ 0`.
  - `erratum4_eq_1_2_degenerate_at_zero` shows both `fderiv` and second `fderiv` of `scriptF m2Eq 0 lam q0Pair` vanish at `!₂[1/2, 0]`, whereas `extLast ≠ 0`.
  - `erratum4_weighted_grad_primary_differs` and `erratum4_weighted_hessian_primary_differs` show the gradient discrepancy at `2 • q0Pair` and the Hessian discrepancy (`1/16` vs `1/8` along translation `constConfig !₂[1, 0]`) at `(m2Eq, q0Pair)`.
- **Amended proof**: [`AnalyticContinuation.lean`](Papers/arxiv_2207_04413/AnalyticContinuation.lean) proves `Proposition 4` (`prop4_analyticContinuation`, `prop4_analyticContinuation_unique`) directly via the $m_{n+1}$-dependent potential $U_{n+1}$, Euler homogeneity normalization (`isNormalizedBalancedConfig_append_of_relEq_eq_zero`), and the analytic implicit function theorem on `(J \mathbf{q}_0)^{\perp_M}` via Noether rotational cancellation (`slice_relEq_zero_of_proj_eq_zero`).

---

### 5. Implicit $n \ge 2$ domain hypothesis in Section 2 multiplier and normalization equivalences

- **Source location**: Section 2, Eqs. (2.9) and (2.11) and normalization discussion (lines 259–281, 354–390) of `AlgorithmNmasZeroFinal.tex` (`arXiv:2207.04413v1`).
- **Note**: The source paper implicitly works in the $n$-body regime $n \ge 2$ so that $U_n(\mathbf{m}, \mathbf{q}) > 0$ and $I_{\mathbf{S}}(\mathbf{m}, \mathbf{q}) > 0$. For $n \le 1$, the barycenter satisfies $\mathbf{q}_1 - \mathbf{c} = \mathbf{0}$ and there are no distinct body pairs, so $U_n = 0$ and $I_{\mathbf{S}} = 0$ identically; any $\lambda \ne 0$ satisfies Eq. (2.4), `normalizeConfig` produces $0$ with $I_{\mathbf{S}} = 0 \ne 1$, and `relEqVec = 0` with $I_{\mathbf{S}}^{(0)} = 1$ does not enforce $\mathbf{c} = \mathbf{0}$.
- **Lean counterexamples**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2207_04413/ErrataCounterexamples.lean), for $n = 1$ with `m₁ = ![1]` and `q₁ = ![!₂[1, 0]]`, `n1_isBalancedConfig_neg_one`, `n1_normalizeConfig_not_normalized`, and `n1_relEqVec_eq_zero_not_normalized` verify that all three unguarded Section 2 claims fail at $n = 1$.
- **Formalized statement**: Section 2 theorems in [`Basic.lean`](Papers/arxiv_2207_04413/Basic.lean) (`IsBalancedConfig.lam_eq_div_matInertia`, `IsBalancedConfig.lam_pos`, `isNormalizedBalancedConfig_normalizeConfig_iff`, `relEqVec_eq_zero_imp_matInertiaOrigin_eq_one`, `isNormalizedBalancedConfig_iff_relEqVec`) explicitly carry `(hn : 2 ≤ n)`, whereas `IsNormalizedBalancedConfig.lam_eq_newtonianPotential` and `Proposition 4` infer `2 ≤ n` automatically from `IsNormalizedBalancedConfig` / `normalizedConfigSet`.

## Source & Attribution

- **Title**: *A numerical analysis of planar central and balanced configurations in the (n+1)-body problem with a small mass*
- **Author(s)**: Alexandru Doicu, Lei Zhao, Adrian Doicu
- **Copyright**: Copyright © 2022 Alexandru Doicu, Lei Zhao, Adrian Doicu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.04413 (`arXiv:2207.04413v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: Exact match to `arXiv:2207.04413v1` (the latest version recorded in `arxiv_metadata.json`).
- **What is formalized**: All analytical content across Sections 2–5: planar $S$-balanced and central configurations, $\mathrm{O}(2)$ equivariance and diagonal reduction, normalized relative equilibrium equations, coordinate box bounds, discrete symmetries, the deterministic Minfinder loop invariants, variational equivalence on $\mathcal{N}(m, S)$, Hessian operators and Moczurad–Zgliczynski rank criteria, rotational slice reduction, a full proof of `Proposition 4` (both $\sigma_x \ne \sigma_y$ and $\sigma_x = \sigma_y$, with local uniqueness), `Algorithm 2` box/dimension/count/continuation/convergence properties, Section 4 RMS error convergence, sharp $\mathrm{O}(2)$ symmetry inheritance, non-degenerate joint-satisfiability witnesses for $n = 2$ and $n = 3$, and compiling counterexamples for the five notes in `## Formalization Notes`.
- **What lies outside scope**: External stochastic sampling and local optimization solvers in Algorithm 1 (`Minfinder` is modeled abstractly via transition functions on `AlgMinFinderState`) and empirical numerical experiments, Grace figure plots (`FigNmas*` for Figs. 4.1–4.9), and runtime benchmarks (`Tables 4.1–4.2`) from Section 4.

## Section-to-Module Mapping

| Source Section / Content | Module(s) | Key Formalized Declarations |
|:--- |:--- |:--- |
| General $S$-balanced $N$-body framework & $\mathrm{O}(d)$ diagonalization | [`PaperLib.Dynamics.NBody.Balanced`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/NBody/Balanced.lean) | `Dynamics.IsBalancedConfigWith`, `Dynamics.IsBalancedConfig`, `Dynamics.IsNormalizedBalancedConfig`, `Dynamics.exists_orthogonal_diagonal_isBalancedConfig` |
| Potential analyticity, derivatives, Euler & Noether identities | [`Papers.arxiv_2207_04413.Calculus`](Papers/arxiv_2207_04413/Calculus.lean) | `PlanarVec`, `PlanarConfig`, `rot90`, `analyticAt_newtonianPotential`, `hasFDerivAt_newtonianGrad`, `newtonianGradFDeriv_rotConfig`, `sum_mass_inner_newtonianGrad_rot90`, `restrictedPotential`, `restrictedGrad`, `restrictedHessianLin` |
| Section 2: Balanced/central configurations, $\mathrm{O}(2)$ equivariance, bounds, Minfinder | [`Papers.arxiv_2207_04413.Basic`](Papers/arxiv_2207_04413/Basic.lean) | `IsBalancedConfig`, `IsCentralConfig`, `IsNormalizedBalancedConfig`, `exists_ortho_diagMat2_isBalancedConfig`, `normalizedConfigSet`, `normalizeConfig`, `relEqVec`, `coordBoundX`, `coordBoundY`, `permuteConfig`, `rotAngleConfig`, `reflectXConfig`, `reflectYConfig`, `bcLeastSquaresObj`, `AlgMinFinderState`, `algMinFinderRun_normalizedBalanced_sound` |
| Section 2 & Section 3: Variational equivalence, Hessian rank, quotient & slice reduction | [`Papers.arxiv_2207_04413.Hessian`](Papers/arxiv_2207_04413/Hessian.lean) | `isNormalizedBalancedConfig_iff_isNormalizedCriticalPoint`, `bcHessianLin`, `tangentHessianBilin`, `ccQuotHessianBilin`, `IsNondegenerateNormalizedBC`, `rem_moczurad_cc`, `rem_moczurad_bc`, `rotSliceSubmodule`, `rotSliceProj`, `rotSliceProj_relEqMapFDeriv_isInvertible_of_nondegenerate`, `IsRestrictedBC`, `IsNondegenerateRestrictedBC` |
| Section 3: $(n+1)$-body continuation (`Proposition 4`) & `Algorithm 2` | [`Papers.arxiv_2207_04413.AnalyticContinuation`](Papers/arxiv_2207_04413/AnalyticContinuation.lean) | `appendMass`, `appendConfig`, `extPrimary`, `extLast`, `isNormalizedBalancedConfig_append_of_relEq_eq_zero`, `prop4_analyticContinuation`, `prop4_analyticContinuation_unique`, `restrictedCoordBoundX`, `relBoxNeighborhood`, `absBoxNeighborhood`, `alg1_batch_continuation`, `alg1_mem_absBoxNeighborhood_eventually`, `alg1_mem_relBoxNeighborhood_eventually`, `alg1_tendsto_zero` |
| Section 4 & Section 5: RMS metrics, convergence, & symmetry inheritance | [`Papers.arxiv_2207_04413.SymmetryAndExamples`](Papers/arxiv_2207_04413/SymmetryAndExamples.lean) | `rmsCoordError`, `tendsto_rmsCoordError`, `avgRmsCoordError`, `rmsRadialErrorWrong`, `rmsRadialError`, `tendsto_rmsRadialError`, `avgRmsRadialError`, `symm_inheritance_of_analytic_branch`, `prop4_analyticContinuation_reflectX`, `prop4_analyticContinuation_reflectY`, `prop4_analyticContinuation_rotPi`, `prop4_analyticContinuation_central_symm` |
| Concrete non-degenerate witnesses ($n = 2$ CC/BC, $n = 3$ $\mathbb{Z}/3\mathbb{Z}$) | [`Papers.arxiv_2207_04413.ConcreteWitnesses`](Papers/arxiv_2207_04413/ConcreteWitnesses.lean) | `witness1_primary_nondegenerate`, `witness1_restricted_nondegenerate`, `witness1_equilateral_branch`, `witness2_primary_nondegenerate`, `witness2_anisoL4_restricted_nondegenerate`, `witness3_primary_nondegenerate`, `witness3_origin_restricted_nondegenerate`, `witness3_last_body_identically_zero` |
| Formalized discrepancy counterexamples | [`Papers.arxiv_2207_04413.ErrataCounterexamples`](Papers/arxiv_2207_04413/ErrataCounterexamples.lean) | `erratum1_relBoxNeighborhood_fails`, `erratum2_positive_mass_cc_underestimate`, `erratum3_central_symmetry_broken`, `erratum3_aniso_symmetry_broken`, `erratum4_fixed_lam_not_normalized`, `erratum4_eq_1_2_degenerate_at_zero`, `erratum4_weighted_grad_primary_differs`, `erratum4_weighted_hessian_primary_differs`, `n1_isBalancedConfig_neg_one`, `n1_relEqVec_eq_zero_not_normalized` |
