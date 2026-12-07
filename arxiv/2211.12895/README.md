# Formalization of `arXiv:2211.12895v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aleksandr O. Smirnov and Aleksandra A. Caplieva, *The vector form of Kundu-Eckhaus equation and its simplest solutions*, `arXiv:2211.12895v2` (`Ufa Mathematical Journal`, 2023, Vol. 15, Issue 3, pp. 148–163, DOI [`10.13108/2023-15-3-148`](https://doi.org/10.13108/2023-15-3-148)), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All entries below document discrepancies observed in the compiled TeX of `manres.tex` (`arXiv:2211.12895v2`) together with the corresponding Lean 4 disproof or witness theorems and amended statements (all formalized inside `namespace Papers.arxiv_2211_12895` under standard Lean axioms).

### 1. Scalar NLS-to-Kundu–Eckhaus gauge boundary flux (Introduction, `manres.tex:152`)

- **Source text**: After the scalar Kundu–Eckhaus equation (`eq.Kundu`), the gauge phase is written as an indefinite integral $\theta = \alpha \int |p|^2 \, dt$ without specifying a $z$-dependent boundary or integration term.
- **Note**: Fixing the lower limit at $t = 0$ via $\theta(t, z) = \alpha \int_0^t |\widehat{p}(\tau, z)|^2 \, d\tau$ leaves a $-2\alpha \operatorname{Im}(\widehat{p}(0, z)\overline{\widehat{p}_t(0, z)})$ boundary contribution in $\theta_z$, so $p = \widehat{p} e^{-i\theta}$ solves the Kundu–Eckhaus equation if and only if the probability current at $t = 0$ vanishes.
- **Lean 4 counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2211_12895.scalarKunduGauge_nls_counterexample` (`ScalarGauge.lean`) exhibits the scalar NLS plane wave $\widehat{p}(t, z) = e^{i(t - z)}$ ($\sigma = 0, \alpha = 1$).
  - Sharp theorems: `Papers.arxiv_2211_12895.isScalarKunduEckhausSolution_of_isScalarNLSSolution` (when the $t = 0$ flux vanishes) and `Papers.arxiv_2211_12895.isScalarKunduEckhausSolution_fullGauge_of_isScalarNLSSolution` (unconditionally via `scalarKunduFullPhase`, adding the $z$-boundary integral $2\alpha \int_0^z \operatorname{Im}(\widehat{p}(0, \zeta)\overline{\widehat{p}_t(0, \zeta)}) \, d\zeta`).

### 2. Typographical derivative `\partial_r r` in `\mathbf{G}_3` and vmKdV (`manres.tex:289, 378`)

- **Source text**: Both the formula for $\mathbf{G}_3$ (`manres.tex:289`) and the second equation of the vector modified KdV system (`eq.mkdv`, `manres.tex:378`) print $3ir\partial_r r$ / $3r\partial_r r$ in place of $3ir\partial_t r$ / $3r\partial_t r$.
- **Formalization**: Formalized with `deriv r t` (`dt r t z`) in `Papers.arxiv_2211_12895.g_three_eq`, `canonicalG_three_eq` (`Monodromy.lean`), and `isHierarchyEquation_two_iff` (`KunduEckhausHierarchy.lean`).

### 3. Involution constraints on stationary constants require linear independence (`manres.tex:325`)

- **Source text**: From $\mathbf{q} = \sigma \mathbf{p}^\ast$, `manres.tex:325` concludes $c_k \in \mathbb{R}$ ($1 \le k \le n + 2$) and $c_{n+4} = c_{n+3}^\ast$ without restating the linear-independence condition on $p_1, p_2$ from Section 1 (`manres.tex:189`).
- **Lean 4 counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2211_12895.stationary_constants_involution_counterexample` (`Hierarchy.lean`) constructs a nowhere-vanishing constant-amplitude $n = 1$ solution $\mathbf{p}(t) = (1, i)^t$, $\mathbf{q} = \mathbf{p}^\ast = (1, -i)^t$ ($\sigma = 1$), $r = 0$ solving `IsStationaryEquation` with $c_1 = 0$, $c_2 = c_3 = \frac{-4 + i}{3} \notin \mathbb{R}$, $c_4 = 1$, and $c_5 = -1 \neq c_4^\ast$.
  - Sharp theorem: `Papers.arxiv_2211_12895.stationary_constants_of_involution` (`Hierarchy.lean`) proves the reality and conjugation identities under `ℂ`-linear independence of $(p_1, p_2)$.

### 4. Common single phase `\theta` in elliptic families (`sol.1`–`sol.3`) and rotated family (`sol.wtp`) (`manres.tex:580–665, 982–987`)

- **Source text**: Each elliptic family (`sol.1` with `dn`, `cn`; `sol.2` with `dn`, `sn`; `sol.3` with `cn`, `sn`) and the rotated family (`sol.wtp`) prints a single phase factor $e^{i\theta}$ for both vector components $(p_1, p_2)$.
- **Note**: Because $c_2 \neq c_3$, the $z_1$-linear dispersion rates in the vector Kundu–Eckhaus system (`eq.man.new`) differ between the two components by $(c_2 - c_3) z_1$, so component-wise phases $(\theta_1, \theta_2)$ differing by $(c_2 - c_3) z_1$ are required whenever both components are nonzero.
- **Lean 4 counterexample and formalization**:
  - Counterexamples: `ellipticSol1_printed_singlePhase_counterexample`, `ellipticSol2_printed_singlePhase_counterexample`, `ellipticSol3_printed_singlePhase_counterexample` (`EllipticSolutions.lean`), and `orthoEllipticSol1_printed_singlePhase_counterexample` (`OrthogonalElliptic.lean`, for every rotation angle $\varphi \in \mathbb{R}$).
  - Repaired two-phase solutions: `isKunduEckhausSolution_ellipticSol{1,2,3}` (`EllipticSolutions.lean`) and `isKunduEckhausSolution_orthoEllipticSol1` (`OrthogonalElliptic.lean`).

### 5. Missing factor `a` in the nonlinear phase integrand of the hyperbolic solution (`sol.4`, `manres.tex:717`)

- **Source text**: Equation (`sol.4`) prints the phase integral as $\alpha \int \bigl(a \tanh^2(at - a c_1 z_1) + \frac{k_1^2 + k_2^2}{2a}\bigr) \, dt$.
- **Note**: Since $\mathbf{p}^t \mathbf{q} = a^2 \tanh^2(a(t - c_1 z_1)) + \frac{k_1^2 + k_2^2}{2}$, integrating against $dt$ (rather than $d\xi = a\,dt$) requires $a^2 \tanh^2(a(t - c_1 z_1)) + \frac{k_1^2 + k_2^2}{2}$. The two integrands coincide when $a = 1$ (including Fig. 2) and diverge whenever $a \neq 1, \alpha \neq 0$.
- **Lean 4 counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2211_12895.hyperbolicSol4_printed_integrand_counterexample` (`HyperbolicSolutions.lean`) refutes the printed $1/a$-scaled formula at $a = 2, k_1 = 1, k_2 = 0, c_1 = 0, \alpha = 1$.
  - Agreement and amended theorem: `hyperbolicPrinted_eq_hyperbolicSol4_of_one` and `isKunduEckhausSolution_hyperbolicSol4` (`HyperbolicSolutions.lean`).

### 6. Typographical exponent `4c_3^3` for `4c_3^2` in the two-gap fourth-order ODE (`u.t4`, `manres.tex:755`)

- **Source text**: Equation (`u.t4`) prints $8(4c_2^2 + 10c_2c_3 + 4c_3^3 - C_1 c_2 + C_1 c_3) u$.
- **Note**: Expanding the two-gap stationary equation (`eq.stat.g2`) gives $(A^2 - 4B^2 + 8C_1 B) u = (c_1^4 - 12c_1^2(c_2+c_3) + 8(4c_2^2 + 10c_2c_3 + 4c_3^2 - C_1c_2 + C_1c_3)) u$, so $4c_3^3$ should be $4c_3^2$.
- **Lean 4 counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2211_12895.twoGapODE_printed_c3_cube_counterexample` (`OnePhaseReduction.lean`) and `Papers.arxiv_2211_12895.twoSoliton_printed_c3_cube_counterexample` (`TwoGapSolutions.lean`, on the non-constant two-soliton `twoSolitonU 1 2`).
  - Sharp theorem: `Papers.arxiv_2211_12895.isTwoGapODE_expanded_iff` (`OnePhaseReduction.lean`).

### 7. Two-soliton branch-point polynomial `\nu^2(E_{1,2})` and sign of `B` (`manres.tex:867–876`)

- **Source text**: Lines 867–868 write $\nu^2(E_{1,2}) = \frac{1}{32}(a^2 + b^2 \mp B)\bigl((a^2 - b^2)^2 - B^2\bigr)$, and line 873 states "If $B = b^2 - a^2$ then $E_1 = b^2, E_2 = a^2$" alongside $c_2 = \frac{1}{12}(c_1^2 + 8b^2 - 4a^2), c_3 = \frac{1}{12}(c_1^2 + 8a^2 - 4b^2)$ (`manres.tex:876`).
- **Discrepancies**:
  1. Evaluating $\nu^2(E) = E(E - a^2)^2(E - b^2)^2$ at $E_{1,2} = \frac{a^2 + b^2 \mp B}{2}$ produces the squared factor $\bigl((a^2 - b^2)^2 - B^2\bigr)^2$, not $\bigl((a^2 - b^2)^2 - B^2\bigr)$.
  2. Under $B = c_3 - c_2$ (`manres.tex:766`) and $E_1 = -(A + 2B)/4$, line 876's $(c_2, c_3)$ corresponds to $B = a^2 - b^2$ (giving $E_1 = b^2, E_2 = a^2$), whereas $B = b^2 - a^2$ gives $E_1 = a^2, E_2 = b^2$. (Additionally, `manres.tex:911` refers to (`sol.1`) where Caption Fig. 3 correctly refers to (`sol.g2`).)
- **Lean 4 counterexample and formalization**:
  - Counterexamples: `twoSoliton_nu_sq_printed_missing_sq_counterexample` and `twoSoliton_printed_B_sign_counterexample` (`TwoGapSolutions.lean`).
  - Sharp theorems: `twoSoliton_nu_sq_at_spectral_points`, `twoSoliton_nu_sq_nonpos_iff`, and `twoSoliton_spectral_points_sign` (`TwoGapSolutions.lean`).

### 8. Typographical slips in the multiphase transport equations (`manres.tex:1037–1038`)

- **Source text**: Lines 1037–1038 print $c_n r_n$ in the coefficient of $\mathbf{p}$ and $\mathbf{q}$ instead of $c_n r$, and $-c_n \partial_t \mathbf{p}$ instead of $-c_n \partial_t \mathbf{q}$ in the $\partial_{z_n} \mathbf{q}$ equation.
- **Lean 4 counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2211_12895.multiphase_transport_printed_typos_counterexample` (`MultiphaseTransport.lean`) constructs an explicit `n = 1` plane wave solving the hierarchy where both $c_n r_n$-shifted equations and the $-c_n \partial_t \mathbf{p}$ substitution fail.
  - Sharp theorem: `Papers.arxiv_2211_12895.multiphase_transport_pde` (`MultiphaseTransport.lean`).

### 9. Leading coefficient of the cubic discriminant (`eq.disc`) for off-diagonal `C_n` (`manres.tex:1062–1068`)

- **Source text**: Equation (`eq.disc`) states for $n \le 3$ that $\Delta(\lambda) = (c_{n+1} - c_{n+2})^2 \lambda^{4n+4} + \sum_{j=1}^{4n+4} D_j \lambda^{4n+4-j}$, and notes that the equality might also hold for higher $n$.
- **Discrepancy / Resolution**: For all $n \ge 1$ and general $C_n$, the exact coefficient of $\lambda^{4n+4}$ is $(c_{n+1} - c_{n+2})^2 + 4 c_{n+3} c_{n+4}$. When $C_n$ is diagonal ($c_{n+3} c_{n+4} = 0$, the standing case in Section 3), the formula `(c_{n+1} - c_{n+2})^2` indeed holds unconditionally for **all** $n \ge 1$, affirmatively answering the paper's question; when $c_{n+3} c_{n+4} \neq 0$ (as happens after a general gauge rotation), the $+4 c_{n+3} c_{n+4}$ term contributes to the leading coefficient.
- **Lean 4 counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2211_12895.monodromyDisc_printed_offdiag_counterexample` (`SpectralCurveGenus.lean`) exhibits a genuine `C^\infty`, nowhere-vanishing, `ℂ`-linearly independent `n = 1` stationary solution — the $\varphi = \pi / 4$ rotated `(dn, cn)` family (`k = 7/10`, `c_1 = 1`, `\alpha = 0`, $c_2 = c_3 = 199/600$, $c_4 = c_5 = -51/200$) — where $(c_2 - c_3)^2 = 0$ while the $\lambda^8$ coefficient of $\Delta(\lambda)$ equals $4 c_4 c_5 = 2601/10000 \neq 0$.
  - Sharp theorem: `Papers.arxiv_2211_12895.monodromyDisc_natDegree_le_and_coeff` (`SpectralCurveGenus.lean`) proves $\deg \Delta \le 4n + 4$ and the exact coefficient $(c_{n+1} - c_{n+2})^2 + 4 c_{n+3} c_{n+4}$ for all $n \ge 1$.

## Source & Attribution

- **Title**: *The vector form of Kundu-Eckhaus equation and its simplest solutions*
- **Author(s)**: Aleksandr O. Smirnov, Aleksandra A. Caplieva
- **Copyright**: Copyright © 2022 Aleksandr O. Smirnov, Aleksandra A. Caplieva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.12895 (`arXiv:2211.12895v2`); DOI: https://doi.org/10.13108/2023-15-3-148; Ufa Mathematical Journal, 2023, Volume 15, Issue 3, Pages 148-163
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations reside inside `namespace Papers.arxiv_2211_12895` and compile with zero `sorry`, using **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only (zero custom axioms or external axiomatized theorems).
- Canonical carriers from `Mathlib` and `TauCeti` are used directly: `ℂ`, `ℝ`, `Fin 2 → ℂ`, `Matrix (Fin 2) (Fin 2) ℂ`, `Matrix (Fin 3) (Fin 3) ℂ`, `ContDiff ℝ n`, `intervalIntegral`, `Polynomial ℂ`, `MvPolynomial (Fin 2) ℂ`, `RatFunc ℂ`, `Matrix.charpoly`, `Polynomial.discr`, `IsPicardLindelof`, `ODE_solution_unique_of_mem_Ioo`, `TauCeti.Place`, `TauCeti.Divisor`, `TauCeti.genus`, `TauCeti.hurwitz_genus_formula_ratFunc`, and `TauCeti.Real.{jacobiSn, jacobiCn, jacobiDn, legendreK}` / `TauCeti.Analysis.SpecialFunctions.Hyperbolic`.
- Every compiled definition, recurrence, PDE hierarchy identity, conservation law, one-phase reduction, elliptic/hyperbolic/two-soliton solution family, orthogonal gauge invariance, multiphase transport reduction, trigonal spectral curve coefficient/discriminant theorem, uniform rank-1 curve splitting (`charpoly_monodromyMatrix_of_rankOne`, `charpoly_monodromyPoly_of_rankOne`), and the Riemann–Hurwitz genus formula `g = 2n` (`monodromyCurve_genus_eq`, `exists_functionField_monodromyCurve_genus_eq`) — proved over `RatFunc ℂ` under `n ≥ 1`, irreducibility of `spectralCurveMvPoly`, squarefreeness of `monodromyDisc`, and `(c_{n+1} - c_{n+2})^2 + 4 c_{n+3} c_{n+4} ≠ 0`, together with a non-degenerate `C^∞` `n = 1` genus-2 witness (`exists_nondegenerate_genus_two_spectralCurve`) — is formalized from `manres.tex`.
- Discrepancies in compiled formulas (such as the omitted boundary flux in the scalar gauge integral, single-phase notation in the elliptic/rotated families, `1 / a` integrand scaling in the hyperbolic solution, `4c₃³` typo in the expanded two-gap ODE, missing outer square and `B`-sign mismatch in two-soliton branch-point values, off-diagonal `4 c_{n+3} c_{n+4}` discriminant term, and typographical derivatives/labels) are proven via concrete counterexample theorems on canonical carriers and repaired directly inside the formalization; see `## Formalization Notes`.
- Numerical plots (`figsol.1`, `figsol.2`, `figsol.3`) are illustrative parameter choices whose underlying algebraic and PDE properties are proven symbolically; commented-out source fragments (such as the `%`-commented `T₂` remark at `manres.tex:990–994`) are outside the compiled paper.

## Module Map

| Module | Source Coverage (`manres.tex`, `arXiv:2211.12895v2`) | Main Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2211_12895` ([`Papers/arxiv-2211.12895.lean`](Papers/arxiv_2211_12895/)) | Full compiled preprint | Entry point re-exporting all 22 leaf modules |
| [`Equations.lean`](Papers/arxiv_2211_12895/Equations.lean) | Intro, §§1–3 | Differential operators, scalar NLS/KE, `3 × 3` Lax matrices `U, V_k, W_k, M`, `IsLaxRecurrence`, `IsStationaryEquation`, `IsHierarchyEquation`, `IsKunduEckhausSolution`, `IsManakovSolution`, `IsReducedLinearODE`, `IsAppellSystem`, `IsUVSystem`, `IsWeierstrassODE`, `IsTwoGapODE` |
| [`ScalarGauge.lean`](Papers/arxiv_2211_12895/ScalarGauge.lean) | Intro (`eq.Kundu` display) | Scalar NLS-to-Kundu–Eckhaus differential identity, boundary-flux-corrected gauge theorem, and `t = 0` flux counterexample |
| [`DressingRecurrence.lean`](Papers/arxiv_2211_12895/DressingRecurrence.lean) | §1 (`lax.1`–`eq.rec`) | Formal dressing series `W_m, D_m, W_m⁻¹`, Laurent coefficients `C_m`, proof of `IsLaxRecurrence` for `(canonicalH, canonicalG, canonicalF)` |
| [`Monodromy.lean`](Papers/arxiv_2211_12895/Monodromy.lean) | §§1–2 (`eq.rec`–`eq.stat`) | Low-order explicit `H_1..H_3, G_1..G_3, F_1..F_3, \mathcal{F}_1..\mathcal{F}_3` (Manakov limit `r = 0`), Lax commutator `i M_t + [U, M] = 0 ⇔ IsStationaryEquation` |
| [`Hierarchy.lean`](Papers/arxiv_2211_12895/Hierarchy.lean) | §2 (`eq.stat`, `lax.2`–`eq.rtz`) | Involution symmetry `q = σ p^*`, reality/conjugation on `c_k` under linear independence (with dependent counterexample), zero-curvature equivalence, compatibility potentials `ϕ` |
| [`KunduEckhausHierarchy.lean`](Papers/arxiv_2211_12895/KunduEckhausHierarchy.lean) | Intro, §2 (`eq.Man`, `eq.man`–`eq.man.new`) | Explicit `k = 1` vDNLS & `k = 2` vmKdV systems, matrix & trace conservation laws `\partial_z F_1 = \partial_t F_{k+1}`, `r = α \mathrm{Tr}\, F_1` closure, diagonal & Manakov reductions |
| [`OnePhaseReduction.lean`](Papers/arxiv_2211_12895/OnePhaseReduction.lean) | §3.1 (`n1.stat.GH`–`eq.ut.n1`), §3.3 (`v.u`–`eq.whp.g2`) | Bidirectional `n = 1` reduction chain: stationary equations ↔ `IsReducedLinearODE` ↔ Appell ↔ `(u, v)` ↔ Weierstrass cubic / two-gap fourth-order ODE & Schrödinger equations (with `4c₃³` vs `4c₃²` repair) |
| [`TravelingWave.lean`](Papers/arxiv_2211_12895/TravelingWave.lean) | §3 (phase-amplitude ansatz) | Wronskian conservation, real phase-amplitude correspondence, unconditional traveling-wave PDE theorems, single-phase obstruction lemma |
| [`EllipticSolutions.lean`](Papers/arxiv_2211_12895/EllipticSolutions.lean) | §3.1 (`sol.1`–`sol.3`) | Three Jacobi elliptic families `(dn, cn)`, `(dn, sn)`, `(cn, sn)` with repaired two-angle phases `θ₁, θ₂`, linear independence, and single-phase counterexamples |
| [`HyperbolicSolutions.lean`](Papers/arxiv_2211_12895/HyperbolicSolutions.lean) | §3.2 (`whp.tt.th`–`sol.4`) | Hyperbolic `tanh²` dark-soliton solutions, repaired `a²` phase integrand, coincidence at `a = 1`, counterexample at `a = 2, α = 1` |
| [`TwoGapSpectralCurve.lean`](Papers/arxiv_2211_12895/TwoGapSpectralCurve.lean) | §3.3 (`eq.stat.g2`–`eq.whp.g2`) | Two-gap `C^∞` bootstrap, Ermakov polynomial `Ψ(E, t)` & invariant `(C₃, C₄)` curve, Baker–Akhiezer eigenfunctions & boundedness for `Re(ν(E_j)) = 0` |
| [`TwoGapSolutions.lean`](Papers/arxiv_2211_12895/TwoGapSolutions.lean) | §3.3 (`u.twosol`–`sol.g2`) | Hyperbolic two-soliton potential `u(T)`, denominator positivity, degenerate curve `E(E-a²)²(E-b²)²`, repaired `ν²(E_{1,2})` & `B` sign, PDE proof, linear independence |
| [`OrthogonalGauge.lean`](Papers/arxiv_2211_12895/OrthogonalGauge.lean) | §4 (`lax.1T`–`eq.TS`, `M̃ = T̃ M T̃⁻¹`) | Linear `T` gauge invariance of `q = S p^*`, dressing series, hierarchy, Kundu–Eckhaus, Manakov, stationary constants `orthoTransformC`, and monodromy `charpoly` |
| [`OrthogonalElliptic.lean`](Papers/arxiv_2211_12895/OrthogonalElliptic.lean) | §4 (`T₁(φ)`, `sol.wtp`, `C̃₁`, `c̃_{2..5}`) | Double-angle formulas for `C̃₁` and `c̃_{2..5}`, repaired rotated `(dn, cn)` family, linear independence, spectral-curve preservation, single-phase disproof |
| [`MultiphaseTransport.lean`](Papers/arxiv_2211_12895/MultiphaseTransport.lean) | Discussions (lines 1031–1048) | Corrected `n`-phase transport PDE (plus counterexample to printed typos), forward & converse global phase-amplitude characteristic representation |
| [`SpectralCurve.lean`](Papers/arxiv_2211_12895/SpectralCurve.lean) | Discussions (`eq.curve.mu`) | Polynomial monodromy matrix `monodromyPoly`, tracelessness, depressed cubic `\mu^3 + \mathcal{A}\mu + \mathcal{B}`, exact degrees & top two leading coefficients for all `n ≥ 1` |
| [`SpectralCurveGenus.lean`](Papers/arxiv_2211_12895/SpectralCurveGenus.lean) | Discussions (`eq.disc`, lines 1062–1068) | Polynomial dressing conjugation proof of `\deg \Delta ≤ 4n + 4` and exact `(c_{n+1} - c_{n+2})² + 4c_{n+3}c_{n+4}` for all `n ≥ 1`, shifted cubic `\lambda^{n+1}` asymptotics, and rotated elliptic `n = 1` off-diagonal counterexample |
| [`SpectralCurveSplitting.lean`](Papers/arxiv_2211_12895/SpectralCurveSplitting.lean) | Intro (line 189), Discussions (line 1029) | Aligned `(2 × 2) ⊕ (1 × 1)` splitting, uniform `(λ, t)`-independent gauge splitting (`charpoly_monodromyMatrix_of_rankOne`), and `(ℂ[X])[Y]` curve factorization (`charpoly_monodromyPoly_of_rankOne`) for rank-1 potentials |
| [`SpectralCurveFunctionField.lean`](Papers/arxiv_2211_12895/SpectralCurveFunctionField.lean) | Discussions (`eq.curve.mu`–`eq.disc`, lines 1049–1081) | Bivariate `spectralCurveMvPoly`, affine Jacobian smoothness under squarefree discriminant, degree-3 function-field finrank, finite-place different formula, and Möbius-shifted `\lambda = \infty` valuation bounds |
| [`SpectralCurveInfinity.lean`](Papers/arxiv_2211_12895/SpectralCurveInfinity.lean) | Discussions (`eq.curve.mu`–`eq.disc`, lines 1068–1081) | Local Möbius coordinate `w = (y' - c₀)⁻¹`, proof of 3 unramified places over `\lambda = \infty` with unique zero of order `n + 1` whenever `(c_{n+1} - c_{n+2})² + 4 c_{n+3} c_{n+4} ≠ 0` |
| [`SpectralCurveRiemannHurwitz.lean`](Papers/arxiv_2211_12895/SpectralCurveRiemannHurwitz.lean) | Discussions (`eq.curve.mu`–`eq.disc`, lines 1062–1081) | Riemann–Hurwitz genus theorem `monodromyCurve_genus_eq` and `exists_functionField_monodromyCurve_genus_eq` (`TauCeti.genus ℂ F = 2n`) via `TauCeti.hurwitz_genus_formula_ratFunc` under irreducibility, squarefree discriminant, and non-degeneracy |
| [`SpectralCurveWitness.lean`](Papers/arxiv_2211_12895/SpectralCurveWitness.lean) | Discussions (`eq.disc`–genus `2n`, `n = 1`) | Global `C^∞` nowhere-vanishing `ℂ`-linearly independent `n = 1` stationary Manakov witness (`exists_nondegenerate_genus_two_spectralCurve`) jointly satisfying all hypotheses of `monodromyCurve_genus_eq` with `TauCeti.genus ℂ F = 2` |
