# Current Correlations, Drude Weights and Large Deviations in a Box-Ball System

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Atsuo Kuniba, Grégoire Misguich, and Vincent Pasquier**, *"Current correlations, Drude weights and large deviations in a box-ball system"*, `arXiv:2201.13126` (DOI: `10.1088/1751-8121/ac6d8c`), inside `namespace Papers.arxiv_2201_13126` (with domain subnamespace `BoxBallSystem`).

## Formalization Notes

Paper: Atsuo Kuniba, Grégoire Misguich, and Vincent Pasquier, *"Current correlations, Drude weights and large deviations in a box-ball system"*, `arXiv:2201.13126` (DOI: `10.1088/1751-8121/ac6d8c`).

Two minor sign/domain slips in the compiled LaTeX source (`bbs_current_fluctuations.tex`) are recorded below with genuine-carrier counterexamples and adjusted formulations proved under standard Lean axioms.

### 1. Extremum Direction of the Large-Deviation Rate Function $G^{(l)}(j)$ (`arXiv:2201.13126`, Section 3.2, lines 1299–1300)

- **Source statement**: In Section 3.2 (lines 1299–1300), following $P_t(N) \sim \exp(-t G(N/t))$ and $G(j) = j \lambda(j) - F(\lambda(j))$, the text states that $G(j)$ is a convex function *"reaching its maximum zero at the mean current $j = F'(0)$"* (and refers in line 1300 to *"the vicinity of its maximum"*).
- **Mathematical issue**: Because $P_t(N) \sim \exp(-t G(N/t))$ carries a minus sign in the exponent, the rate function $G^{(l)}(j) = \sup_{\lambda \in \mathbb{R}} (j \lambda - F^{(l)}(\lambda))$ satisfies $G^{(l)}(j) \ge 0$ across $[0, l]$ and vanishes uniquely at $j = (F^{(l)})'(0)$, so $0$ is the unique global *minimum* of $G^{(l)}$ (corresponding to the maximum of $\exp(-t G^{(l)}(j))$), whereas $\max_{j \in [0, l]} G^{(l)}(j) = \max(G^{(l)}(0), G^{(l)}(l)) > 0$ for every $l \ge 1$ and $z > 0$.
- **Counterexample & adjusted formulation in Lean**:
  - Counterexample (`Papers.arxiv_2201_13126.BoxBallSystem.rateFun1T_counterexample_not_max_zero` in `Papers/arxiv_2201_13126/TwoTempLDF.lean`): at $l = 1$ and $z = 1/2$, $G^{(1)}((F^{(1)})'(0)) = 0 < \ln(3/2) = G^{(1)}(0)$.
  - Adjusted formulation (`Papers.arxiv_2201_13126.BoxBallSystem.rateFun1T_nonneg` and `Papers.arxiv_2201_13126.BoxBallSystem.rateFun1T_deriv_zero_iff` in `Papers/arxiv_2201_13126/LargeDeviations.lean`): for all $l \in \mathbb{N}$, $z > 0$, and $j \in [0, l]$, $0 \le G^{(l)}(j)$, and $G^{(l)}(j) = 0 \iff j = (F^{(l)})'(0)$.

### 2. Physical Domain of the Soliton Current $\mathscr{J}_1$ in $G^{(\infty)}(\mathscr{J}_\infty, \mathscr{J}_1)$ (`arXiv:2201.13126`, Appendix C, lines 1756–1792)

- **Source statement**: In Appendix C (, lines 1756–1792), the saddle-point equations $(\partial_\lambda F^{(\infty)}, \partial_\mu F^{(\infty)}) = (\mathscr{J}_\infty, \mathscr{J}_1)$ and the closed-form 2D rate function $G^{(\infty)}(\mathscr{J}_\infty, \mathscr{J}_1)$ (, lines 1779–1786) are accompanied on lines 1790–1792 by the domain specification $\mathscr{J}_\infty > \mathscr{J}_1$ and $\mathscr{J}_1 < 1$ (*"from (`\ref{sj}`) with $l \to \infty$, one should suppose $\mathscr{J}_1 < 1$"*).
- **Mathematical issue**: On the convergent two-temperature regime $a, z \in (0, 1)$ and $\zeta = z e^\lambda < 1$, the tilted fugacity $\alpha(\lambda, \mu) > 0$ solving  (`\frac{\alpha^{1/2} - \alpha^{-1/2}}{\zeta^{1/2} - \zeta^{-1/2}} = e^{(\beta_1 - \mu)/2} > 0`) necessarily satisfies $0 < \alpha < 1$ because $\zeta^{1/2} - \zeta^{-1/2} < 0$. Consequently, the soliton current (`\ref{sj2}`) satisfies $j^{(l)}_1(\alpha, \zeta) = \frac{\alpha(1 - \zeta^l)}{(1 + \alpha)(1 - \alpha \zeta^l)} \le \frac{\alpha}{1 + \alpha} < \frac{1}{2}$ for every capacity $l$ and $\partial_\mu F^{(\infty)}(\lambda, \mu) = \frac{\alpha}{1 + \alpha} \in (0, 1/2)$ (reflecting the hard-core spacing of at least one empty box between successive solitons). For any $\mathscr{J}_1 \in (1/2, 1)$, no real tilt $(\lambda, \mu)$ with $z e^\lambda < 1$ solves $\partial_\mu F^{(\infty)}(\lambda, \mu) = \mathscr{J}_1$, the saddle-point parameter $\alpha_\ast = \mathscr{J}_1 / (1 - \mathscr{J}_1)$ exceeds $1$, and the argument $\frac{(1 - a)(1 - \mathscr{J}_1)}{1 - 2\mathscr{J}_1}$ of the third logarithm in  (line 1785) is strictly negative.
- **Counterexample & adjusted formulation in Lean**:
  - Counterexample (`Papers.arxiv_2201_13126.BoxBallSystem.scgfInf2T_solitonCurrent_lt_half_and_counterexample` in `Papers/arxiv_2201_13126/TwoTempLDF.lean`): proves $\partial_\mu F^{(\infty)}(\lambda, \mu) < 1/2$ and $j^{(l)}_1(\alpha, \zeta) < 1/2$ across the entire convergent domain, and exhibits $(a, z, \mathscr{J}_\infty, \mathscr{J}_1) = (1/3, 1/2, 1, 3/5)$ (satisfying $\mathscr{J}_\infty > \mathscr{J}_1$ and $0 < \mathscr{J}_1 < 1$) where no $(\lambda, \mu)$ with $z e^\lambda < 1$ satisfies $\partial_\mu F^{(\infty)} = 3/5$, $\alpha_\ast(3/5) = 3/2 > 1$, and $(1 - a)(1 - \mathscr{J}_1)/(1 - 2\mathscr{J}_1) = -4/3 < 0$.
  - Adjusted formulation (`Papers.arxiv_2201_13126.BoxBallSystem.scgfInf2T_saddlePoint_spec`, `Papers.arxiv_2201_13126.BoxBallSystem.fenchelConjugate_scgfInf2T_eq_rateFunInf2T`, and `Papers.arxiv_2201_13126.BoxBallSystem.tendsto_rateFunInf2T_nhdsLT_half` in `Papers/arxiv_2201_13126/TwoTempLDF.lean`): establishes unique saddle-point attainment and exact Legendre--Fenchel duality (`TauCeti.fenchelConjugate`) with  on the sharp open physical domain $0 < \mathscr{J}_1 < 1/2$ and $\mathscr{J}_1 < \mathscr{J}_\infty$, together with the finite boundary limit as $\mathscr{J}_1 \to (1/2)^-$ noted on lines 1793–1794.

## Source & Attribution

- **Title**: *Current correlations, Drude weights and large deviations in a box-ball system*
- **Author(s)**: Atsuo Kuniba, Grégoire Misguich, Vincent Pasquier
- **Copyright**: Copyright © 2022 Atsuo Kuniba, Grégoire Misguich, Vincent Pasquier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.13126 (`arXiv:2201.13126v2`); DOI: https://doi.org/10.1088/1751-8121/ac6d8c; IOP Mathematics (Nonlinearity / Inverse Problems)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, constructions, lemmas, propositions, theorems, corollaries, and proofs across Sections 1–3 and Appendices A–D of `arXiv:2201.13126` are formalized in `Papers/arxiv_2201_13126/` and exported via `Papers/arxiv_2201_13126.lean` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations, zero external megatheorems, and zero unproved conjecture hypotheses.
- Note that the paper's conjectured general-$l$ closed form for the equal-time spatially integrated current correlation $f^{(l)}(z)$ (`eq:conjectured_f`, Section 2.7 / Table 3 / Appendix B) is proved in full for all capacities $l \ge 1$ (`deriv_two_log_perronRootY_exp_zero` in `TransferMatrix.lean`, with algebraic formula `eqTimeCurrentVarTM`) via explicit rank-two resolvent inversion of $\mathbb{L}^z(1)$.
- Symbolic and point benchmarks proved analytically include $D^{(1..5)}$ (`drudeWeight1T_one`..`five`, Section 2.3), $f^{(1)}$ (`eqTimeCurrentVarTM_one`, Section 2.7 / Table 3), the $4 \times 4$ matrix $\mathbb{L}^z(y)$ at $l = 3$ (`transferMatrix_three_eq`, Appendix B), exact Table 3 rational checks for $D^{(2,5,10)}$ (`drudeWeight1T_table3_checks`) and $f^{(2)}$ (`eqTimeCurrentVarTM_two_quarter`, `eqTimeCurrentVarTM_two_two_thirds`) at $p = 0.2, 0.4$, the Table 1 / Figure 8 point benchmark $(l = 10, p = 0.3)$ (`table1_fig8_benchmark_ten_three_sevenths`), and the deterministic/schematic diagrams in Figures 1, 3, 7, and 10 (`fig:dyn`, `fig:eta`, `fig:schema`, `fig:vertices`). Figures 2 and 9 display analytical TBA and rate-function curves (whose closed-form formulas are proved in `DrudeWeights.lean` and `LargeDeviations.lean`), whereas the numerical simulation columns in Tables 1–2 and the finite-time / Monte Carlo plots in Figures 4–6 and Figure 8 are empirical illustrations rather than mathematical theorems.
- Two minor sign/domain slips in the source text (Section 3.2 lines 1299–1300 and Appendix C lines 1756–1792) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Summary |
|---|---|---|
| `CombinatorialR.lean` | Sec. 2.4, App. B, App. D | Crystal $B_l$, affine crystal $\mathrm{Aff}(B_l)$, energy $H$, combinatorial $R$-matrix $R_{l,m}$, inversion, energy symmetry, affine Yang--Baxter equation, local carrier step |
| `PeriodicDynamics.lean` | Sec. 1, Sec. 2.4–2.5, App. B, App. D | Periodic BBS configurations, off-half-filling carrier existence/uniqueness, commuting time evolutions $T_l$, conserved energies $E_k$, microscopic generalized currents $\hat{\eta}^{(l)}_i(x) = \hat{\eta}^{(i)}_l(x)$, continuity equations, Fig. 3 benchmark |
| `TBADressing.lean` | Sec. 2.1–2.2, Sec. 2.4, Sec. 2.6.1 | Single-temperature TBA densities $\rho_k, \sigma_k$, fugacity $y_k$, pseudoenergies, kernel $M$, effective velocities $v^{(l)}_k$, and infinite-sum current/observable evaluations |
| `TransferMatrix.lean` | Sec. 2.2.2, Sec. 2.7, Table 3, App. B | Vertex transfer matrix $\mathbb{L}^z(y)$, finite-$L$ trace identity, stationary carrier law $\pi_z$, Perron--Frobenius eigenvalue $\Lambda_0(z, y)$, cumulant derivatives $j^{(l)}, c^{(l)}_2, f^{(l)}$, proof of `eq:conjectured_f` for all $l \ge 1$, Table 3 checks |
| `DomainWallDynamics.lean` | Sec. 1, Sec. 3.1 | Infinite-line multi-pass carrier dynamics, empty-block synchronization, domain-wall transfer equivalence, Fig. 1 benchmark |
| `StationaryBurke.lean` | Sec. 2.2.2, Sec. 3.1, App. B | Left-boundary stationary carrier / Burke theorem (i.i.d. $\pi_z$ temporal loads across $\mathbb{Z}$) |
| `SumRulesAndSpohn.lean` | Sec. 2.2.1, Sec. 2.3–2.4, Sec. 2.7, Table 3, App. A | Discrete Abel sum rules relating $c_2, D, f$, $n$-independence of $\mathcal{C}^{m,l,n}_{i,j}$ for $1 \in \{m, l, i, j\}$, Spohn inequality $f_L \ge D_{L,t}$ and $l = 1$ equality |
| `DressingOperator.lean` | Sec. 2.2.3 | $\ell^2$ positivity of $I + K$, Woodbury inverse dressing operator $G = (1 + M\hat{y})^{-1}$, resolvent relation, symmetry $(GM)^t = GM$ |
| `DressingDerivatives.lean` | Sec. 2.2.3, Sec. 2.6.1 | Identity $(GM)_{i,j} = 2\sigma_i v^{(j)}_i$ and partial / Fréchet derivatives with respect to $y_m$ and bare pseudoenergies $\bar{\epsilon}_i$ |
| `DrudeWeights.lean` | Sec. 2.2.3, Sec. 2.3, Table 3 | Closed-form Drude weights $D^{(l)}(z)$, polynomial $A_l(z)$, $c^{(l)}_2 = D^{(l)} + R^{(l)}$, $D^{(1..5)}$ & Table 3 checks, $D^{(l)} = p + 11p^2 + O(p^3)$, half-filling limit $(l(l+2)/6)^2$ |
| `GeneralizedCorrelations.lean` | Sec. 2.4 | Generalized correlations $C^{l,m}_{i,j}$ on $\mathbb{N}_\infty$, $\mathfrak{S}_4$ permutation invariance, hydrodynamic projections, specializations to $(c_2, D, R)$, finite-sum rational reductions |
| `NormalModes.lean` | Sec. 2.6.1 | General-profile dressed hole densities/currents, equation of state, tridiagonal inverse $M^{-1}$, normal-mode equivalence of the Euler conservation PDE |
| `FluxJacobian.lean` | Sec. 2.6.2 | Flux Jacobians $A^{(l)}$, eigenvector diagonalization $A^{(l)} V = V V^{(l)}_d$, commutativity $[A^{(l)}, A^{(l')}] = 0$, $A^{(1)} = I$, block structure, explicit $\mathscr{A}^{(3)}$ |
| `CovarianceMatrices.lean` | Sec. 2.6.3 | Covariance $C$, cross-correlation $B^{(l)}$, Drude $D^{(l)}$, and $C^{(l,m)}$ matrices, flux-Jacobian factorization (`AMM`), hydrodynamic relations (`ABCD`), dressing factorizations (`Cus`, `Bus`, `Dus`) |
| `LargeDeviations.lean` | Sec. 3, Table 1 | SCGF $F^{(l)}(\lambda)$, Burke CGF & cumulants, causal decoupling & flow equation, Legendre--Fenchel rate function $G^{(l)}(j)$ (`TauCeti.fenchelConjugate`), Cramér `HasLDP`, Table 1 / Fig. 8 benchmark, $l = \infty$ limits, $z \to 1^-$ divergence |
| `TwoTempTBA.lean` | Appendix C | Two-temperature GGE $(\beta_1, \beta_\infty) \leftrightarrow (a, z)$ bijection, chain-rule operators, closed-form $\sigma_k, \rho_k, v_k, v^{(l)}_k, j^{(l)}_\infty, j^{(l)}_1, \eta^{(l)}_j$, TBA sum rules |
| `TwoTempDrude.lean` | Appendix C | Polynomial $A_l(a, z)$, closed-form & infinite-sum Drude weights $D^{(1)}, D^{(l)}$, second cumulant $c^{(l)}_2 = -\partial_{\beta_\infty} j^{(l)}_\infty$, tail sum, $D^{(1)}(a, z) \ne p(1 - p)$ for $a \ne z$ |
| `TwoTempLDF.lean` | Appendix C | Tilted $(\zeta, \alpha)$, joint SCGF $F(\lambda, \mu)$, Maxwell consistency, second cumulants, $l = \infty$ $F^{(\infty)}$ & 2D rate function $G^{(\infty)}(\mathscr{J}_\infty, \mathscr{J}_1)$, $\mathscr{J}_1 \to (1/2)^-$ limit, $a = z$ reduction, formalization notes counterexamples |
