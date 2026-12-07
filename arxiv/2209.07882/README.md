# Solving Stochastic PDEs Using FEniCS and UQTk (`arXiv:2209.07882`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, spectral expansions, deterministic and
intrusive stochastic finite element formulations, and Smolyak Gauss–Hermite non-intrusive
projection methods from Ajit Desai's preprint *Solving Stochastic PDEs Using FEniCS and UQTk*.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled source text
`myArxivTemplate.tex` (`arXiv:2209.07882`, 2022-09-16) of Ajit
Desai, *Solving Stochastic PDEs Using FEniCS and UQTk*, together with compiling Lean 4
counterexamples and the corresponding amended statements.

1. **Missing fourth root in the 1D exponential covariance table**
   - **Source location**: `myArxivTemplate.tex`, Section 2.1,
     , lines 237–252 (`arXiv:2209.07882`).
   - **Note**: For $a = 0.5$, $b = 1$, and $\sigma = 1$, the $\omega_i$ row omits the fourth
     positive root $\omega_4 \approx 9.6317 \in (9.63, 9.64)$ of the even-branch transcendental
     equation $\omega + \tan(\omega / 2) = 0$, shifting
     $\omega_5 \approx 12.723$, $\omega_6 \approx 15.834$, $\omega_7 \approx 18.955$, and
     $\omega_8 \approx 22.082$ left into columns $i = 4, 5, 6, 7$, while the eigenvalue row
     $\lambda_i^x$ retains the unshifted values $0.0213, 0.0123, 0.0079, 0.0056$ for
     $i = 4, 5, 6, 7$. In particular, $12.723$ does not satisfy the even-branch equation and gives
     $2 / (1 + 12.723^2) < 0.013$ rather than $0.0213$.
   - **Counterexample**: `Papers.arxiv_2209_07882.table_eigen1D_i4_discrepancy`
     (in `Papers/arxiv_2209_07882/KarhunenLoeve.lean`).
   - **Formalized statement**: `Papers.arxiv_2209_07882.exists_root_first_four` (and
     `Papers.arxiv_2209_07882.exists_omega4_mem_Ioo`), establishing
     $\omega_4 \in (9.63, 9.64)$ with $\lambda_4^x \in (0.0212, 0.0214)$.

2. **Omitted Gaussian normalization factor in the lognormal PCE integral**
   - **Source location**: `myArxivTemplate.tex`, Section 2.3,
     , lines 435–438 (`arXiv:2209.07882`).
   - **Note**: The expectation $\langle l(\boldsymbol{x}, \theta) \Psi_i(\boldsymbol{\xi}) \rangle$
     is written as $\int_{\mathbb{R}^L} \exp[g_0(\boldsymbol{x}) + \sum_{j=1}^L g_j(\boldsymbol{x}) \xi_j]
     \Psi_i(\boldsymbol{\xi}) \exp[-\tfrac{1}{2} \sum_{j=1}^L \xi_j^2]\,d\boldsymbol{\xi}$
     without the $L$-dimensional standard Gaussian density normalization factor $(2\pi)^{-L/2}$.
     At $L = 1$, $g_0 = 0$, $g_1 = 0$, and $i = 0$ ($\Psi_0 = 1$), the unnormalized Lebesgue
     integral evaluates to $\sqrt{2\pi} \ne 1 = l_0$.
   - **Counterexample**: `Papers.arxiv_2209_07882.erratum_lognormal_gaussian_norm`
     (in `Papers/arxiv_2209_07882/Errata.lean`).
   - **Formalized statement**: `Papers.arxiv_2209_07882.integral_lognormalProcess_mul_multiHermite_volume`
     (in `Papers/arxiv_2209_07882/PolynomialChaos.lean`), including the prefactor
     $(\sqrt{2\pi})^{-L}$.

3. **Sign of the shift in the lognormal Galerkin numerator**
   - **Source location**: `myArxivTemplate.tex`, Section 2.3,
      and , lines 440–449 (`arXiv:2209.07882`).
   - **Note**: Completing the square with $\eta_j = \xi_j - g_j(\boldsymbol{x}) \sim \mathcal{N}(0, 1)$
     substitutes $\xi_j = \eta_j + g_j(\boldsymbol{x})$ into $\Psi_i(\boldsymbol{\xi})$, giving
     expectation $\langle \Psi_i(\boldsymbol{\eta} + \boldsymbol{g}) \rangle = \prod_k g_k^{\alpha_k}$
     (which agrees with  and ). Lines 440–449 instead
     write $\langle \Psi_j(\boldsymbol{\eta}) \rangle$ with $\eta_j = \xi_j - g_j(\boldsymbol{x})$
     (as well as index $j$ instead of $i$); evaluating $\Psi_i(\boldsymbol{\xi} - \boldsymbol{g})$
     under $\boldsymbol{\xi} \sim \mathcal{N}(0, I_L)$ flips the sign of every odd-degree term
     (e.g. $-g_k \ne g_k$ at first order when $g_k \ne 0$).
   - **Counterexample**: `Papers.arxiv_2209_07882.erratum_lognormal_shift_sign`
     (in `Papers/arxiv_2209_07882/Errata.lean`).
   - **Formalized statement**: `Papers.arxiv_2209_07882.integral_multiHermite_add_gaussianPi` and
     `Papers.arxiv_2209_07882.integral_lognormalProcess_mul_multiHermite`
     (in `Papers/arxiv_2209_07882/PolynomialChaos.lean`).

4. **Finite summation bound written as an exact equality for the 1D lognormal PCE**
   - **Source location**: `myArxivTemplate.tex`, Section 2.3,
     , lines 498–501 (`arXiv:2209.07882`).
   - **Note**: Equation  writes an exact equality
     $l(\boldsymbol{x}, \theta) = \mu_l \sum_{i=0}^L (\sigma_g^i / i!) \Psi_i(\xi)$ with a finite
     upper bound $L$ (used for truncation order, whereas earlier $L$ denotes stochastic dimension),
     even though the line immediately below shows trailing terms ($+\dots$). Whenever $\sigma_g \ne 0$,
     no finite partial sum equals $\exp(\mu_g + \sigma_g \xi)$ in $L^2(\gamma)$, as the $(L+1)$-st
     Hermite coordinate is nonzero.
   - **Counterexample**: `Papers.arxiv_2209_07882.erratum_logPCE2_finite_sum`
     (in `Papers/arxiv_2209_07882/Errata.lean`).
   - **Formalized statement**: `Papers.arxiv_2209_07882.hasSum_lognormal1DLp`
     (in `Papers/arxiv_2209_07882/PolynomialChaos.lean`), proving unconditional $L^2(\gamma)$
     convergence of the infinite series.

5. **Summation index $\hat{\mathbf{u}}_k$ instead of $\hat{\mathbf{u}}_j$ in the intrusive Galerkin sum**
   - **Source location**: `myArxivTemplate.tex`, Section 3.1,
      and , lines 584 and 594 (`arXiv:2209.07882`).
   - **Note**: After correctly deriving
     $\sum_{j=0}^{P_u} \sum_{i=0}^{P_A} \mathbfcal{C}_{ijk} \hat{\mathbf{A}}_i \hat{\mathbf{u}}_j = f_k$
     in  (line 579), equations  and  write
     $\hat{\mathbf{u}}_k$ inside the sum over $j$, yielding $(\sum_j A_{jk}) \hat{\mathbf{u}}_k = f_k$
     instead of $\sum_j A_{jk} \hat{\mathbf{u}}_j = f_k$. On a 1-DOF two-mode SPD system
     ($\hat{A}_0 = 2, \hat{A}_1 = 1, f = 1$), the true Galerkin solution
     $(\hat{u}_0, \hat{u}_1) = (2/3, -1/3)$ satisfies the Galerkin projection and
     $\mathcal{A}\mathcal{U} = \mathcal{F}$ while giving $(\sum_{j,i} C_{ij1} \hat{A}_i)\hat{u}_1 = -1 \ne 0 = f_1$.
   - **Counterexample**: `Papers.arxiv_2209_07882.erratum_intrusive_sum_index`
     (in `Papers/arxiv_2209_07882/Errata.lean`).
   - **Formalized statement**: `Papers.arxiv_2209_07882.galerkin_projection_iff_ssfemBlockMatrix`
     (in `Papers/arxiv_2209_07882/IntrusiveSSFEM.lean`).

## Source & Attribution

- **Title**: *Solving Stochastic PDEs Using FEniCS and UQtk*
- **Author(s)**: Ajit Desai
- **Copyright**: Copyright © 2022 Ajit Desai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.07882 (`arXiv:2209.07882v2`, 2022-09-16); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using genuine measure-theoretic, polynomial-chaos, Hilbert-space, conforming
Lagrange finite-element, and Gauss–Hermite quadrature structures.

- **Formalized mathematical scope**: Sections 2.1–2.3 and Sections 3–3.2 of the compiled LaTeX
  source (`myArxivTemplate.tex`, lines 1–1005).
- **Outside formal scope**: Appendix A external MATLAB and
  Python/FEniCS source listings (`codes/*.m`, `codes/*.py`) and figure image files (`plots/*.jpg`),
  which are absent from the staged source directory and represent software execution/plotting
  artifacts rather than mathematical statements.

## Section-to-Module Mapping

| Source Section | Labels Covered | Lean Module |
|:--- |:--- |:--- |
| Section 2.1: Karhunen–Loève Expansion | `apn:kle`, `eq:apnKLE`–`eq:apn_2D_omegas`, `table:eigenTensor`, `table:eigen1D`, `table:eigen2D` | [`Papers/arxiv_2209_07882/KarhunenLoeve.lean`](Papers/arxiv_2209_07882/KarhunenLoeve.lean) |
| Section 2.2: Polynomial Chaos Expansion | `apn:pce`, `eq:polc`–`eq:moment`, `apn:nPCE`, `table:hpoly` | [`Papers/arxiv_2209_07882/PolynomialChaos.lean`](Papers/arxiv_2209_07882/PolynomialChaos.lean) |
| Section 2.3: Lognormal Stochastic Process | `apn:lnp`, `eq:lxgx`–`eq:logPCE2`, `table:logNoraml` | [`Papers/arxiv_2209_07882/PolynomialChaos.lean`](Papers/arxiv_2209_07882/PolynomialChaos.lean) |
| Section 3: Deterministic FEM | `sec:ssfem`, `eq:sspe`, `eq:dFEM`, `fig:mean_SSFEM`, `alg:smap_local` (`assemble_local`) | [`Papers/arxiv_2209_07882/DeterministicFEM.lean`](Papers/arxiv_2209_07882/DeterministicFEM.lean) |
| Section 3.1: Intrusive SSFEM | `sec:intrusive`, `eq:apn_pceinout`–`eq:sFEM`, `alg:smap_local` | [`Papers/arxiv_2209_07882/IntrusiveSSFEM.lean`](Papers/arxiv_2209_07882/IntrusiveSSFEM.lean) |
| Section 3.2: Non-Intrusive SSFEM | `sec:nisp`, `eq:apn_NISPpce`–`eq:sparseNodes`, `table:sparseGrid`, `table:l2d2sparseGrid`, `alg:nisp_algo` | [`Papers/arxiv_2209_07882/NonIntrusiveSSFEM.lean`](Papers/arxiv_2209_07882/NonIntrusiveSSFEM.lean) |
| Source discrepancy counterexamples | `table:eigen1D`, `eq:lpce_int`, `eq:lpce_num`, `eq:logPCE2`, `eq:cijkkuf`, `eq:Gakuf` | [`Papers/arxiv_2209_07882/Errata.lean`](Papers/arxiv_2209_07882/Errata.lean) (and `KarhunenLoeve.lean`) |

## Mathematical Highlights

- **Karhunen–Loève eigenstructure (`KarhunenLoeve.lean`)**: Exact mean and covariance identities
  for truncated KLEs (`kleApprox`), existence and uniqueness of positive odd/even roots of the
  exponential covariance transcendental equations, explicit $L^2([-a, a])$ orthonormality and
  Fredholm integral equations in 1D and on $[-a, a]^2$, and rigorous root localization and 2D
  eigenvalue sorting (`unitSquare_eigen2D_order`) for the unit-square benchmark
  ($a = 1/2, b = 1, \sigma = 1$).
- **Hermite PCE and lognormal chaos (`PolynomialChaos.lean`)**: Multidimensional tensor-product
  Hermite basis `multiHermite`, total-degree cardinality $\binom{L + p}{p}$, product-moment
  factorization across coordinates, Stein-type shifted Gaussian integral formulas, exact
  verification of the $L = 3, p = 2$ expansion, and $L^2$ convergence of lognormal PCEs in 1D
  and $L$ dimensions.
- **Deterministic FEM (`DeterministicFEM.lean`)**: Conforming Lagrange finite-element spaces with
  homogeneous Dirichlet boundary conditions on conforming simplicial meshes (`DirichletScalarFE`),
  coercivity and unique solvability of the elliptic diffusion problem (`diffusionBilin`,
  `existsUnique_detFEM_solution`), SPD Galerkin stiffness matrices (`detStiffnessMatrix`) with
  element-level assembly decomposition, and concrete $2 \times 2$ unit-square Courant hat and
  quartic bubble witnesses (`unitSquareDiffusionWitness`, `unitSquareBubbleDirichletFE`).
- **Intrusive SSFEM (`IntrusiveSSFEM.lean`)**: Triple-product chaos tensor $C_{ijk}$, equivalence
  between the stochastic Galerkin projection and the block matrix equation
  $\mathcal{A} \mathcal{U} = \mathcal{F}$, symmetry/positive definiteness/unique solvability of
  $\mathcal{A}$, equivalence with Algorithm 1 (`assembleStochasticMatrixAlg`), and the direct
  FEM-to-SSFEM bridge (`posDef_ssfemBlockMatrix_fem`, `existsUnique_ssfem_fem_solution`,
  `assembleStochasticMatrixAlg_fem_eq_ssfemBlockMatrix`, `unitSquareIntrusiveSSFEMWitness`).
- **Non-intrusive SSFEM and Smolyak quadrature (`NonIntrusiveSSFEM.lean`)**: $L^2$ Galerkin
  projection recovery of PCE coefficients, 1D probabilists' Gauss–Hermite quadrature with exactness
  for degree $< 2l$ and symbolic verification for levels $l = 1, 2, 3$, Smolyak sparse grid
  combination weights and exactness for multivariate polynomials of total degree $\le 2l - 1$,
  exact 13-point verification and sublevel agreement (`smolyakSubLevelSet_biUnion_two_three_eq`)
  at $d = 2, l = 3$, and exact NISP recovery (`nispCoeff_eq_coeff`).

## Notation and Formalization Notes

- **Term-count parameterization**: The compiled source writes PCE sums from $0$ to $P_A$ and
  $0$ to $P_u$ (giving $P_A + 1$ and $P_u + 1$ terms, matching $\binom{L + p}{p}$ in
  ), while prose on lines 558 and 672 refers to $P_A$ and $P_u$ as term counts.
  The Lean formalization parameterizes sums directly by term counts `PA` and `Pu : ℕ`
  (`Fin PA`, `Fin Pu`).
- **Smolyak sublevel vs. active-level union**: Equation
   writes the index condition as $|l'| \le l + d - 1$ (`smolyakSubLevelSet`),
  whereas the expanded union in lines 788–791 and the Smolyak combination formula range over
  $l \le |l'| \le l + d - 1$ (`smolyakLevelSet`). Theorem `smolyakSubLevelSet_biUnion_two_three_eq`
  verifies that for $d = 2, l = 3$ the sublevel union over $|l'| \le 4$ agrees with
  `smolyakNodes 2 3` because the single extra sublevel node `![0, 0]` from $(1, 1)$ already lies
  in $\Theta_1^{(1)} \times \Theta_3^{(1)}$.
- **Exact symbolic quadrature nodes and weights**: Tables  and
   display 3- or 4-digit decimal roundings (such as $\pm 1.7321$,
  $0.167$, $0.667$, and $1.333$, whose printed weights sum to $1.001$); the formalization uses the
  exact algebraic values $\pm\sqrt{3}$, $1/6$, $2/3$, and $4/3$. In ,
  the column headers print $\Theta_2^{(2)}$ and $\mathcal{W}_2^{(2)}$ where the caption and text
  specify level $l = 3$ ($\Theta_3^{(2)}$ and $\mathcal{W}_3^{(2)}$).
- **Typographical table slips**: Row $j = 2$ of  and row 2 of
   print $\xi_1$ instead of $\xi_2$, row 3 of 
  prints $g_i(\boldsymbol{x})$ instead of $g_3(\boldsymbol{x})$, and 
  omits the constant $j = 0$ row (included in ). In ,
  the middle denominator prints $\langle \Psi_j \Psi_k \rangle$ rather than $\langle \Psi_k^2 \rangle$.
