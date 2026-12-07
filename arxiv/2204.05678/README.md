# First Integrals for Finsler Metrics with Vanishing $\chi$-Curvature (`arXiv:2204.05678`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ioan Bucataru, Oana Constantinescu, and Georgeta Crețu,
*First integrals for Finsler metrics with vanishing $\chi$-curvature* (`arXiv:2204.05678`,
*Annals of Global Analysis and Geometry* **62** (2022), no. 4, 815–827,
DOI: `10.1007/s10455-022-09872-y`).

## Source & Attribution

- **Title**: *First integrals for Finsler metrics with vanishing $\chi$-curvature*
- **Author(s)**: Ioan Bucataru, Oana Constantinescu, Georgeta Cretu
- **Copyright**: Copyright © 2022 Ioan Bucataru, Oana Constantinescu, Georgeta Cretu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.05678 (`arXiv:2204.05678v1`); DOI: https://doi.org/10.1007/s10455-022-09872-y; Annals of Global Analysis and Geometry, 62 (2022), no. 4, 815–827
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules and Main Results

Paper-specific declarations live in `namespace Papers.arxiv_2204_05678` and are exported through
`Papers/arxiv_2204_05678.lean`:

- **`Papers.arxiv_2204_05678.Defs`**: Paper-level notation (`meanBerwaldTensorEndo`,
  `meanBerwaldTensorMatrix`, `powerTraceIntegral`, `charpolyCoeff`, `dualSymmetryAlpha`,
  `invariantSphereForm`, `invariantBundleForm`, `cartanLandsbergHalfTrace`,
  `cartanLandsbergTrace`) on canonical `PaperLib.Geometry.Finsler` and
  `PaperLib.LinearAlgebra.Matrix` carriers.
- **`Papers.arxiv_2204_05678.Lemmas`**:
  - Section 2 structure identities: `finsler_geodesic_and_horizontal_invariance`,
    `symplectic_two_form_decomposition`, `symplectic_volume_form_det`,
    `volume_forms_relation_repaired`, `volume_forms_sign_counterexample_dim_three`,
    `dynamical_cov_deriv_metric_eq_zero`, and `mean_berwald_from_s_curvature`.
  - **Lemma 3.1**: `lemma_lemcfi` ($\nabla E_{ij} = 0 \iff d_h d_J S$ is basic
    $\iff \exists$ basic $2$-form $\omega$ with $2\chi = i_G\omega$).
  - **Lemma 3.2**: `lemma_lemchi` ($\chi = 0 \iff \mathcal{L}_G\alpha = 0
    \iff d_h d_J S = 0 \iff d\alpha = 2E_{ij}\,\delta y^i \wedge dx^j$), plus `alpha_contractions`
    and `alpha_lie_and_ext_deriv`.
  - Non-degenerate joint-hypothesis witness: `lemmas_nondegenerate_witness`.
- **`Papers.arxiv_2204_05678.MainTheorem`**:
  - Characteristic polynomial and homogeneity properties: `charpoly_structure`,
    `firstIntegrals_zero_homogeneous`.
  - **Theorem 1.1**: `theorem_mainthm`, proved by both the dynamical covariant
    derivative route (`theorem_mainthm_first_proof`) and the invariant $(2n-1)$-forms route
    (`invariant_forms_proportionality_and_reeb_invariance`, `theorem_mainthm_second_proof`), plus
    geodesic constancy (`theorem_mainthm_geodesic_constancy`) and manifold-level lifting
    (`theorem_mainthm_manifold`).
  - **Newton's determinant identities**: `newton_identities`.
  - Non-degenerate joint-hypothesis witness: `theorem_mainthm_nondegenerate_witness`.
- **`Papers.arxiv_2204_05678.ParticularCases`**:
  - **Corollary 4.1**: `corollary_const` and `corollary_const_sprayDeriv`, with
    non-degenerate witness `corollary_const_nondegenerate_witness`.
  - Section 4.1 determinant and bordered-determinant formulas for $g_{n-1}$:
    `eq_g_n_sub_one_det`, `eq_g_n_sub_one_borderedDet`.
  - Section 4.2 Cartan–Landsberg formulas: `eq_eCL` (`\eqref{eCL}`), `eq_f1_repaired` (sharp
    repaired `\eqref{f1}`), `eq_f1_paper_ratio`, and `eq_f1_paper_counterexample`.
  - Section 4.3 integration: `berwaldExampleF_charpolyCoeffs`.
- **`Papers.arxiv_2204_05678.BerwaldExample`**:
  - Complete formalization of the $3$-dimensional Berwald metric `berwaldExampleF` on the open unit
    ball $B^3 \subset \mathbb{R}^3$: smooth Finsler structure
    (`isSmoothFinslerMetricOn_berwaldExampleF`), Funk projective factor `funkFactorP` and spray
    coefficients (`sprayCoeff_berwaldExampleF`), constant zero flag curvature
    (`isConstantFlagCurvatureOn_berwaldExampleF`), exact characteristic polynomial coefficients
    `trueG1` and `trueG2` (`trace_berwaldExampleEndoMat`, `det_add_smul_berwaldExampleEndoMat`,
    `det_rankOne_berwaldExample`), geodesic invariance (`sprayDeriv_trueG1`, `sprayDeriv_trueG2`),
    Poisson commutation with respect to both the Euclidean and Berwald metrics
    (`finslerPoissonBracket_trueG1_trueG2_euclidean`,
    `finslerPoissonBracket_trueG1_trueG2_berwald`), and explicit counterexamples to the paper's
    displayed Section 4.3 formulas.

General paper-independent theory was formalized in reusable `PaperLib` modules:
`PaperLib.LinearAlgebra.Matrix.NewtonHessenberg`, `PaperLib.Geometry.Finsler.ChiCurvature`,
`PaperLib.Geometry.Finsler.HilbertForms`, `PaperLib.Geometry.Finsler.SprayExteriorAlgebra`,
and `PaperLib.Geometry.Finsler.FirstIntegrals`.

## Formalization Notes

Three minor computational/sign slips in the source preprint (`arXiv:2204.05678`) were identified
during formalization; each leaves all main theorems (Lemmas 3.1–3.2, Theorem 1.1, Corollary 4.1,
and the qualitative properties of the Section 4.3 example) intact, and in each case both an
explicit counterexample to the printed display and the sharp repaired statement are formally proved:

1. **Volume-form sign relation (`main.tex:187`, `main.tex:371`, `main.tex:385`)**:
   The preprint displays $\Omega'_F = (-1)^{n-1} F^{n-1} dF \wedge \Omega_F$ and
   $\Omega_F = (-1)^{n-1} F^{-n} i_{\mathcal{C}}\Omega'_F$ (and similarly
   $\Omega'_a = (-1)^{n-1} F^{n-1} dF \wedge \Omega_a$ in `\eqref{o'a}`). Because
   $\frac{n(n+1)}{2} - \frac{(n-1)(n-2)}{2} = 2n - 1$ is odd for every $n \ge 1$, the exact sign
   factor is $-1$ rather than $(-1)^{n-1}$.
   - Counterexample at $n = 3$ on the Euclidean metric:
     `Papers.arxiv_2204_05678.volume_forms_sign_counterexample_dim_three`.
   - Repaired identities for all $n \ge 1$:
     `Papers.arxiv_2204_05678.volume_forms_relation_repaired`,
     `Papers.arxiv_2204_05678.invariant_forms_proportionality_and_reeb_invariance`, and
     `Papers.arxiv_2204_05678.theorem_mainthm_second_proof`.

2. **Missing factor $2F$ in Section 4.2 equation `\eqref{f1}` (`main.tex:458`)**:
   Substituting $E_{ij} = \frac{1}{2}(I_{j;i} + J_{i\cdot j})$ (`\eqref{eCL}`) into
   $\mathcal{E}^i_j = 2 F g^{ik} E_{kj}$ yields $g_1 = f_1 = \mathrm{Tr}(\mathcal{E}) =
   F g^{ij}(I_{j;i} + J_{i\cdot j})$. The display at `main.tex:458` writes
   $g_1 = f_1 = \frac{1}{2} g^{ij}(I_{j;i} + J_{i\cdot j})$, omitting the factor $2F$ (which is
   also needed for $0$-homogeneity in $y$).
   - Counterexample on the Section 4.3 Berwald metric at $(0, e_0)$ (where $F = 1$,
     $g_1 = f_1 = 8$, and the printed RHS evaluates to $4$):
     `Papers.arxiv_2204_05678.eq_f1_paper_counterexample` (and exact ratio
     `Papers.arxiv_2204_05678.eq_f1_paper_ratio`).
   - Repaired identity: `Papers.arxiv_2204_05678.eq_f1_repaired`.

3. **Displayed rational formulas in the Section 4.3 Berwald example (`main.tex:487`, `main.tex:492`,
   `main.tex:497`)**:
   For the $3$-dimensional Berwald metric on $B^3$ in Section 4.3, writing
   $u = |x|^2 - \langle x, y\rangle^2 / |y|^2 \in [0, 1)$, direct computation gives the exact
   characteristic polynomial $\det(\mathcal{E} + \Lambda I) = \Lambda^3 + g_1^{\mathrm{true}}
   \Lambda^2 + g_2^{\mathrm{true}} \Lambda$ with
   $$g_1^{\mathrm{true}} = \frac{8(1 - u^2)}{1 + 2u}, \qquad
     g_2^{\mathrm{true}} = \frac{16(1 - u)^2}{1 + 2u}.$$
   The displayed software-generated formulas `paperExampleG1` (`main.tex:487`) and `paperExampleG2`
   (`main.tex:492`) disagree with $g_1^{\mathrm{true}}$ and $g_2^{\mathrm{true}}$, `paperExampleG1`
   is not a first integral of the geodesic spray (at $x = (\frac{3}{5}, 0, 0)$, $y = (3, 5, 0)$ we
   have $G(g_1^{\mathrm{paper}}) = -\frac{703125}{1295044} \neq 0$), and the Poisson bracket
   $\{g_1^{\mathrm{paper}}, g_2^{\mathrm{paper}}\}$ does not vanish with respect to either the
   Euclidean or the Berwald metric.
   - Counterexamples to the printed formulas:
     `Papers.arxiv_2204_05678.paperExampleG1_witness0_ne_trace`,
     `Papers.arxiv_2204_05678.paperExampleG2_witness0_ne_trueG2`,
     `Papers.arxiv_2204_05678.paperExampleG1_witness1_ne_trace`,
     `Papers.arxiv_2204_05678.paperExampleG2_witness1_ne_trueG2`,
     `Papers.arxiv_2204_05678.paperExampleG1_not_firstIntegral`,
     `Papers.arxiv_2204_05678.paperPoissonBracket_euclidean_ne_zero`, and
     `Papers.arxiv_2204_05678.paperPoissonBracket_berwald_ne_zero`.
   - Sharp repaired formulas and verification of all claimed properties (characteristic polynomial,
     geodesic invariance, and Poisson commutation with respect to both metrics):
     `Papers.arxiv_2204_05678.berwaldExampleF_charpolyCoeffs`,
     `Papers.arxiv_2204_05678.sprayDeriv_trueG1`,
     `Papers.arxiv_2204_05678.sprayDeriv_trueG2`,
     `Papers.arxiv_2204_05678.finslerPoissonBracket_trueG1_trueG2_euclidean`, and
     `Papers.arxiv_2204_05678.finslerPoissonBracket_trueG1_trueG2_berwald`.
