# Formalization of `arXiv:2211.07192v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *On a charged spinless point particle minimally coupled to a constant magnetic field in a noncommutative plane*
- **Authors**: S. Hasibul Hassan Chowdhury, Talal Ahmed Chowdhury
- **Publication**: *Annals of Physics* **453** (2023) 169308 (`arXiv:2211.07192v3`)
- **Source formalized**: `main.tex` (compiled body from `\begin{document}` at line 107 through `\end{document}` at line 999)

## Source & Attribution

- **Title**: *On a charged spinless point particle minimally coupled to a constant magnetic field in a noncommutative plane*
- **Author(s)**: S. Hasibul Hassan Chowdhury, Talal Ahmed Chowdhury
- **Copyright**: Copyright © 2022 S. Hasibul Hassan Chowdhury, Talal Ahmed Chowdhury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.07192 (`arXiv:2211.07192v3`); DOI: https://doi.org/10.1016/j.aop.2023.169308; Annals of Physics 453 (2023) 169308
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Coverage

This formalization covers **Sections 1–4** and **Section 6 (Appendix)** of `arXiv:2211.07192v3` using genuine analytic, operator-theoretic, and algebraic spaces inside `namespace Papers.arxiv_2211_07192`:

- Configuration and Hilbert spaces are modeled on `Plane2D := EuclideanSpace ℝ (Fin 2)`, planar Schwartz space `𝓢(Plane2D, ℂ)`, and `Lp ℂ 2 (volume : Measure Plane2D)`, with unbounded minimal-coupling and naive Landau Hamiltonians realized as densely defined partial linear maps (`→ₗ.[ℂ]`) and verified essentially self-adjoint on the Schwartz core.
- Smooth planar observables are modeled on `SmoothPlane := SmoothMap (⊤ : Opens Plane2D) ℂ` with commuting coordinate derivations `smoothPartialX`, `smoothPartialY` and formal deformation rings `FormalStarSeries (ncPlaneStarCoeffs r)` and `PowerSeries (FormalStarSeries (ncPlaneStarCoeffs r))`, including all-orders formal power series for $\bar{B}$, $\mathbf{A}^{\mathrm{nc}}_x$, $\mathbf{A}^{\mathrm{nc}}_y$, $\mathfrak{B}$, and $F^{\mathrm{nc}}_{xy}$ in `FormalGaugeSeries.lean`.
- The polynomial Bopp-star representation `(3.7)` and its Bayen–Flato intertwining `(3.30)` on `𝓢(Plane2D, ℂ)` are formalized on bivariate complex polynomials `PlaneStarPoly r ϑ` (`MvPolynomial (Fin 2) ℂ`), which contains all coordinate and gauge-field observables `(3.3)–(3.4)` and `(3.11)–(3.19)`.
- Full unitary equivalence across arbitrary two-parameter gauge pairs $(r, s) \leftrightarrow (r', s')$ for the representation `(2.1)` is constructed explicitly on `𝓢(Plane2D, ℂ)` and `Lp ℂ 2 (volume : Measure Plane2D)` in `TwoParamEquivalence.lean`.
- **Section 5 (`Conclusion and Future Perspectives`, `(5.1)–(5.2)`)** outlines prospective future research directions on deformed principal $U(1)$-bundles following Waldmann and higher-dimensional / non-uniform magnetic fields rather than proved results.

## Module Map

| Source section | Lean module | Main formalized content |
| :--- | :--- | :--- |
| Sections 1–4 (scalars) | `AlgebraicCoeffs.lean` | `ncDisc`, `ncDenom`, `lambdaBar`, `effMass`, `effCharge`, `bBar`, `swMagField`, `swInverseBBar_eq_bBar`, `swInverseBBar_fieldStrength_eq`, `lambdaBar_mul_bBar`, `eff_cyclotron_energy_eq`, `effCharge_sq_mul_b_sq_div_effMass`, `swFieldStrengthNC_eq_magField`, `exists_nondegenerate_parameters` |
| Sections 1–3 (`(1.1)–(1.7)`, `(2.2)–(2.14)`, `(3.1)–(3.5)`, `(3.11)–(3.19)`) | `SchwartzOperators.lean` | `posXOp`/`posYOp`, `momXOp`/`momYOp`, `ncPosXOp`/`ncPosYOp`, `ncGaugeOpX`/`ncGaugeOpY`, `kinMomXOp`/`kinMomYOp`, repaired `(1.4)` + counterexample `kinMom_comm_counterexample`, `(1.5)` bounds + boundary equalities, `(3.5)` gauge-commutator identities, curvature `(2.14)`, naive coupling `(1.6)–(1.7)`, deformed Hamiltonian `(3.19)`, formal $L^2$ symmetries |
| Sections 1, 3 (`(1.8)`, `(3.5)–(3.10)`) | `StarProduct.lean` | `SmoothPlane`, `smoothPartialX`/`Y`, `expCoordX_ne_mvPolynomial`, `ncStarCoeffs`, `ncPlaneStarCoeffs`, `starComm_coordX_coordY`, `ncStarCEquiv`, `ncPlaneStarCEquiv`, Moyal weights at $r = 1/2$ |
| Sections 3–4, 6 (`(3.20)–(3.21)`, `(3.38)–(3.39)`, `(4.1)–(4.20)`, `(6.1)–(6.12)`) | `SeibergWitten.lean` | `ncThetaMatrix`, `swFieldStrengthMatrix`, `swCommGaugeX`/`Y`, `ncGaugePlaneX`/`Y`, `ncGaugePlane_fieldStrength_eq`, `ncGaugePlane_kinMom_comm_eq`, `ncGaugeSeriesX`/`Y`, `swGaugeSeriesX`/`Y`, `finiteGaugeTransform_coeff_one_eq_infinitesimal`, `appendix_gaugeVar_x`/`y`, `(3.38)–(3.39)` counterexample `starExp_inv_mul_rPrime_ne_one`, and $O(\vartheta^2)$ `Asymptotics.IsBigO` expansions (including symmetric-gauge tensor form `ncGaugePlane_sw_half_isBigO_sq`) |
| Sections 1, 3–4 (`(1.8)`, `(3.20)–(3.21)`, `(4.1)–(4.4)`, `(4.9)`, `(4.19)`) | `FormalGaugeSeries.lean` | All-orders formal power series `bBarSeries`, `ncGaugeFullSeriesX`/`Y`, `swMagFieldSeries`, `swBBarSeries`, `swGaugeFullSeriesX`/`Y`, `swFieldStrengthSeries`, Catalan/binomial convolution proofs of `ncGaugeFullSeries_fieldStrength_eq`, `ncGaugeFullSeries_kinMom_comm_eq`, and `swGaugeFullSeries_fieldStrength_eq` |
| Section 3 (`(3.22)–(3.23)`, `(3.32)–(3.35)`) | `LandauReduction.lean` | `planeHermiteBasis`, self-adjoint model oscillator `oscXOperator`, unitary Schwartz and $L^2$ gauge-phase, linear-rescaling (`dilationEquiv`, `shearEquiv`, `xScaleEquiv`), and partial Fourier (`partialFourierYSchwartz`/`partialFourierYL2`) transformations |
| Section 3 (`(3.22)–(3.23)`, `(3.32)–(3.35)`) | `LandauSpectrum.lean` | `landauHamiltonian`, `isSelfAdjoint_landauHamiltonian`, essential self-adjointness on Schwartz core (`isEssentiallySelfAdjoint_landauCore`, `landauCore_closure_eq_landauHamiltonian`), exact spectrum `landauHamiltonian_spectrum_eq`, empty continuous spectrum, infinite degeneracy `landauHamiltonian_eigenspace_infinite`, gauge/`ϑ`-invariance, `landauHamiltonian_unitaryConj_eq`, `landauCore_closure_unitaryConj_eq`, covariant eigenvector intertwining `landauCore_closure_unitaryIntertwiner_eigen`, scalar `naiveLandauEnergyLevel_half_ne_one` |
| Section 1 (`(1.6)–(1.7)`) | `NaiveLandauSpectrum.lean` | Unbounded naive minimal-coupling Hamiltonian `naiveLandauSchwartzOp`, `naiveLandauHamiltonian`, `naiveLandauCore`, essential self-adjointness (`isEssentiallySelfAdjoint_naiveLandauCore`), exact spectrum `naiveLandauHamiltonian_spectrum_eq`, empty continuous spectrum, infinite degeneracy, and operator-level spectral gauge dependence `naiveLandauHamiltonian_spectrum_half_ne_one` / `naiveLandauCore_closure_spectrum_half_ne_one` |
| Section 3 (`(3.1)`, `(3.5)–(3.9)`) | `PolynomialStar.lean` | Finite polynomial star product `polyStarMul`, associativity, `PlaneStarPoly r ϑ`, `polyStar_induction`, `polyStarTransition`, `polyStarTransitionAlgEquiv` |
| Sections 2–3 (`(2.1)`, `(3.1)–(3.4)`, `(3.13)–(3.19)`) | `BoppRepresentation.lean` | Two-parameter `(r, s)` operators (`twoParamPosXOp`/`Y`, `twoParamKinMomXOp`/`Y`), CCRs, $L^2$ symmetry, parameter separation, `evalPolyCLM`, `starActionPoly`, `starActionPolyAlgHom`, `landauSchwartzOp_eq_starActionPoly`, `landauSchwartzOp_eq_lambdaBar_starActionPoly`, `(3.2)` no-go theorems (`no_smoothPlane_starZero_momXOp`/`Y`, `no_poly_starAction_momXOp`/`Y`) |
| Section 3 (`(3.9)–(3.10)`, `(3.30)–(3.31)`) | `StarRepresentation.lean` | Bayen–Flato Fourier multiplier `bayenFlatoSchwartzEquiv` and unitary $L^2$ extension `bayenFlatoL2Equiv`, Bopp-star intertwining `bayenFlatoSchwartzEquiv_starActionPoly`, kinetic-momentum and Hamiltonian covariance `bayenFlatoSchwartzEquiv_landau_covariant`, non-vacuity witness `exists_nondegenerate_starRep_witness` |
| Section 2 (`(2.1)`) | `TwoParamEquivalence.lean` | Quadratic phase unitary equivalences `quadPhaseSchwartz`/`quadPhaseL2`, Bayen–Flato `s ↦ s'` and `r ↦ r'` intertwining, full unitary equivalence `twoParamSchwartzEquiv` / `twoParamL2Equiv` across arbitrary `(r, s) ↔ (r', s')` for all four operators `(X̂^s, Ŷ^s, Π̂^{r,s}_x, Π̂^{r,s}_y)`, non-vacuity witness `exists_nondegenerate_twoParamEquiv_witness` |

## Highlighted Theorems

- **Minimal-coupling commutators and gauge invariance (`SchwartzOperators.lean`, `AlgebraicCoeffs.lean`)**:
  `Papers.arxiv_2211_07192.kinMomXOp_comm_kinMomYOp` proves $[\hat{\Pi}^r_x, \hat{\Pi}^r_y] = i e \hbar B \hat{\mathbb{I}}$; `Papers.arxiv_2211_07192.ncGaugeOp_curvature_eq` establishes the noncommutative curvature equation `(2.14)`; `Papers.arxiv_2211_07192.effCharge_sq_mul_b_sq_div_effMass` and `Papers.arxiv_2211_07192.eff_cyclotron_energy_eq` prove gauge invariance of $e_*^2 B^2 / m_*$ and $\hbar |e_* \bar{B}| / m_*$ for all $r \in \mathbb{R}$.
- **Essential self-adjointness, exact spectrum, and unitary gauge equivalence (`LandauSpectrum.lean`, `NaiveLandauSpectrum.lean`)**:
  `Papers.arxiv_2211_07192.isEssentiallySelfAdjoint_landauCore` and `Papers.arxiv_2211_07192.landauCore_closure_eq_landauHamiltonian` show that $\hat{H}^r$ on $\mathcal{S}(\mathbb{R}^2)$ is essentially self-adjoint; `Papers.arxiv_2211_07192.landauHamiltonian_spectrum_eq`, `Papers.arxiv_2211_07192.landauHamiltonian_continuousSpectrum_eq`, `Papers.arxiv_2211_07192.landauHamiltonian_eigenspace_infinite`, `Papers.arxiv_2211_07192.landauHamiltonian_spectrum_eq_independent`, and `Papers.arxiv_2211_07192.landauCore_closure_unitaryConj_eq` prove that the spectrum equals $\{ \frac{\hbar |e B|}{m}(n + \frac{1}{2}) \mid n \in \mathbb{N} \}$ with infinite degeneracy at every level, independent of $r$ and $\vartheta$, and realized by explicit unitary conjugation across gauges. In contrast, `Papers.arxiv_2211_07192.naiveLandauHamiltonian_spectrum_eq` and `Papers.arxiv_2211_07192.naiveLandauCore_closure_spectrum_half_ne_one` prove that the unbounded naive minimal-coupling Hamiltonian `(1.6)–(1.7)` is essentially self-adjoint on $\mathcal{S}(\mathbb{R}^2)$ with gauge-dependent spectrum differing between $r = 1/2$ and $r = 1$.
- **Two-parameter `(r, s)` unitary equivalence & Bayen–Flato intertwining (`TwoParamEquivalence.lean`, `StarProduct.lean`, `PolynomialStar.lean`, `StarRepresentation.lean`)**:
  `Papers.arxiv_2211_07192.twoParamL2Equiv` and `Papers.arxiv_2211_07192.twoParamSchwartzEquiv_twoParamKinMomXOp`/`Y` establish full unitary equivalence across arbitrary $(r, s) \leftrightarrow (r', s')$ for `(2.1)`. `Papers.arxiv_2211_07192.ncPlaneStarCEquiv`, `Papers.arxiv_2211_07192.polyStarTransitionAlgEquiv`, `Papers.arxiv_2211_07192.bayenFlatoSchwartzEquiv_starActionPoly`, and `Papers.arxiv_2211_07192.bayenFlatoSchwartzEquiv_landau_covariant` verify $T(F *^r G) = T(F) *^{r'} T(G)$ on both $C^\infty(\mathbb{R}^2)[\![\vartheta]\!]$ and $\mathbb{C}[x, y]$, together with unitary $L^2$ intertwining of the Bopp-star Schwartz representation.
- **1-parameter Seiberg–Witten maps and all-orders $U(1)_\star$ gauge theory (`SeibergWitten.lean`, `FormalGaugeSeries.lean`)**:
  `Papers.arxiv_2211_07192.finiteGaugeTransform_coeff_one_eq_infinitesimal`, `Papers.arxiv_2211_07192.appendix_gaugeVar_x`, `Papers.arxiv_2211_07192.appendix_gaugeVar_y`, `Papers.arxiv_2211_07192.ncGaugePlane_sw_isBigO_sq`, `Papers.arxiv_2211_07192.ncGaugePlane_sw_half_isBigO_sq`, `Papers.arxiv_2211_07192.ncLambdaPlane_isBigO_sq`, `Papers.arxiv_2211_07192.ncGaugeFullSeries_fieldStrength_eq`, and `Papers.arxiv_2211_07192.swGaugeFullSeries_fieldStrength_eq` formalize both the all-orders formal power series and the analytic $O(\vartheta^2)$ Seiberg–Witten expansions for $\mathbf{A}^{\mathrm{nc}}$, $F^{\mathrm{nc}}_{xy}$, and $\lambda^{\mathrm{nc}}$ across all $r \in \mathbb{R}$.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2211_07192'
```

## Formalization Notes

All line numbers below refer to the compiled source `main.tex` (`arXiv:2211.07192v3`, `\begin{document}` at line 107 through `\end{document}` at line 999). Four minor statement discrepancies were verified with explicit Lean counterexamples and repaired statements (with all downstream results proved):

1. **Omitted coupling factor `e` in `(1.4)` (`main.tex:145`, `arXiv:2211.07192v3`)**:
   Equation `(1.4)` prints $[\hat{\Pi}^r_x, \hat{\Pi}^r_y] = i \hbar B \hat{\mathbb{I}}$, omitting the coupling factor `e` that appears in `(2.8)` (`main.tex:244`), `(3.5)` (`main.tex:328`), and `(1.7)` (`main.tex:157`).
   - Counterexample: `Papers.arxiv_2211_07192.kinMom_comm_counterexample` (`SchwartzOperators.lean`) constructs $(r, e, \hbar, \vartheta, B) = (1/2, 2, 1, 1, 1)$ satisfying $0 < \hbar$ and $0 \le \Delta$ on $\psi_0 = \mathrm{hermitePiSchwartz}\ 2\ 0 \in \mathcal{S}(\mathbb{R}^2, \mathbb{C})$, proving $[\hat{\Pi}^r_x, \hat{\Pi}^r_y] \neq i \hbar B \hat{\mathbb{I}}$.
   - Sharp repair: `Papers.arxiv_2211_07192.kinMomXOp_comm_kinMomYOp` proves $[\hat{\Pi}^r_x, \hat{\Pi}^r_y] = i e \hbar B \hat{\mathbb{I}}$ whenever $0 < \hbar$ and $0 \le \mathrm{ncDisc}\ r\ e\ \hbar\ \vartheta\ B$.

2. **Boundary exclusions in `(1.5)` (`main.tex:149`, `arXiv:2211.07192v3`)**:
   Equation `(1.5)` states unconditionally that $[\hat{X}^r, \hat{\Pi}^r_x] \neq i \hbar \hat{\mathbb{I}}$ and $[\hat{Y}^r, \hat{\Pi}^r_y] \neq i \hbar \hat{\mathbb{I}}$. By `(2.8)` (`main.tex:245–246`), the first inequality fails at the Landau gauge $r = 1$, the second fails at $r = 0$, and both fail whenever $e = 0$, $\vartheta = 0$, or $B = 0$.
   - Counterexamples: `Papers.arxiv_2211_07192.ncPosXOp_comm_kinMomXOp_one` and `Papers.arxiv_2211_07192.ncPosYOp_comm_kinMomYOp_zero` (`SchwartzOperators.lean`) prove exact equality at $r = 1$ and $r = 0$ respectively.
   - Sharp repairs: `Papers.arxiv_2211_07192.ncPosXOp_comm_kinMomXOp_ne` (assuming $0 < \hbar$, $0 \le \Delta$, $e \neq 0$, $\vartheta \neq 0$, $B \neq 0$, $r \neq 1$) and `Papers.arxiv_2211_07192.ncPosYOp_comm_kinMomYOp_ne` (with $r \neq 0$) prove the strict inequalities, alongside exact `(2.8)` formulas `ncPosXOp_comm_kinMomXOp` and `ncPosYOp_comm_kinMomYOp`.

3. **Literal smooth-function / polynomial realization in `(3.2)` (`main.tex:307–310`, `arXiv:2211.07192v3`)**:
   The prose introduces $p_x, p_y$ as smooth functions in $C^\infty(\mathbb{R}^2)$ satisfying $p_x * \psi = -i \hbar \partial_x \psi$ and $p_y * \psi = -i \hbar \partial_y \psi$. Literally interpreted via pointwise multiplication on `SmoothPlane` or via the polynomial Bopp-star action `starActionPoly r ϑ`, no such smooth function or polynomial exists when $\hbar \neq 0$ (in `(3.4)` and `(3.13)`, the paper replaces $p_i *^r$ symbolically by $\hat{p}_i$ while applying $*^r$ to the polynomial gauge potentials $\mathbf{A}^{\mathrm{nc}}_i$).
   - Counterexamples: `Papers.arxiv_2211_07192.no_smoothPlane_starZero_momXOp`, `no_smoothPlane_starZero_momYOp`, `no_poly_starAction_momXOp`, and `no_poly_starAction_momYOp` (`BoppRepresentation.lean`).
   - Repaired formulation: `Papers.arxiv_2211_07192.kinMomXOp_eq_starActionPoly`, `kinMomYOp_eq_starActionPoly`, `kinMomXOp_eq_lambdaBar_starActionPoly`, `kinMomYOp_eq_lambdaBar_starActionPoly`, and `landauSchwartzOp_eq_starActionPoly` combine $\hat{p}_i$ with `starActionPoly r ϑ (ncGaugePoly*)`.

4. **Mismatched-parameter star inverse cancellation between `(3.38)` and `(3.39)` (`main.tex:518–534`, `arXiv:2211.07192v3`)**:
   Assuming a $*^r$-unit $U$ with $U^{-1} *^r U = \mathbb{I}$, line 530 cancels $U^{-1} *^{r'} U = \mathbb{I}$ to pass from `(3.38)` to `(3.39)`. Because $U^{-1}$ is the inverse for $*^r$ rather than $*^{r'}$, the identity $U^{-1} *^{r'} U = \mathbb{I}$ fails in general when $r \neq r'$.
   - Counterexample: `Papers.arxiv_2211_07192.starExp_inv_mul_rPrime_coeff_three` and `Papers.arxiv_2211_07192.starExp_inv_mul_rPrime_ne_one` (`SeibergWitten.lean`) construct $U = \exp_\star(\vartheta \cdot xy)$ with $*^r$-inverse $U^{-1} = \exp_\star(-\vartheta \cdot xy)$ and prove that $U^{-1} *^{r'} U$ has nonzero $\vartheta^3$-coefficient $-2 i (r - r') x y$ whenever $r \neq r'$.
   - Repaired proof path: covariance `(3.30)–(3.35)` of the Schrödinger equation and Landau spectrum follows directly from the Bayen–Flato isomorphism $T(F *^r G) = T(F) *^{r'} T(G)$ (`ncPlaneStarCEquiv`, `polyStarTransitionAlgEquiv`, `bayenFlatoSchwartzEquiv_starActionPoly`, `bayenFlatoSchwartzEquiv_landau_covariant`) and the explicit unitary $L^2$ intertwiner (`landauHamiltonian_unitaryConj_eq`, `landauCore_closure_unitaryConj_eq`, `landauCore_closure_unitaryIntertwiner_eigen`), without invoking $U^{-1} *^{r'} U = \mathbb{I}$.

Minor typographical slips in `main.tex` that do not affect the surrounding mathematics: duplicate  on `(2.3)` and `(2.4)` (`main.tex:199, 206`); superscript $\hat{\Pi}^2_y$ for $\hat{\Pi}^1_y$ in `(2.12)` (`main.tex:273`); missing minus sign in the first line of `(3.10)` (`main.tex:363`, corrected at line 364); $\lambda^r$ for $\lambda^n$ in the outlook formula `(5.1)` (`main.tex:673–675`); and a stray `x` in the middle line of `(6.8)` (`main.tex:743`, omitted at lines 744 and 766).
