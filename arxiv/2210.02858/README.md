# Analytical Expressions for the Exact Curved Surface Area of a Hemiellipsoid (`arXiv:2210.02858v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Analytical expressions for the exact curved surface area of a hemiellipsoid via Mellin-Barnes type contour integration*
- **Author(s)**: M. A. Pathan, M. I. Qureshi, Javid Majid
- **Copyright**: Copyright © 2022 M. A. Pathan, M. I. Qureshi, Javid Majid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.02858 (`arXiv:2210.02858v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all definitions, definite integral evaluations, hemiellipsoid closed-form curved surface area theorems, formula equivalences, and special cases in `ellipsoid.tex` (`arXiv:2210.02858v1`), proven unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Canonical Carriers**: Appell's double hypergeometric function $F_1(a; b_1, b_2; c; x, y)$ uses the canonical universe-polymorphic `Hypergeometric.appellF1` from `PaperLib.Analysis.SpecialFunctions.Hypergeometric.AppellF1` (identified with `Hypergeometric.kampeDeFeriet` from `PaperLib.Analysis.SpecialFunctions.Hypergeometric.Appell`); Gauss hypergeometric functions ${}_2F_1(a, b; c; z)$ use `ordinaryHypergeometric` from `Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric`; curved surface areas are defined directly via the Fréchet derivative `fderiv` and Bochner integral $\iint_\Omega \sqrt{1 + (\partial_1 f)^2 + (\partial_2 f)^2}\,du\,dv$.
- **Section 1 Preliminaries**: Identification of `Hypergeometric.appellF1` with `Hypergeometric.kampeDeFeriet`, iterated ${}_2F_1$ series expansions, polynomial termination for negative integer parameters, the complex and real Euler–Wallis trigonometric Beta integrals, and closed-form evaluations of ${}_2F_1(\frac{1}{2}, 2; \frac{3}{2}; z)$ and ${}_2F_1(\frac{3}{2}, 2; \frac{5}{2}; z)$ in terms of $\tanh^{-1}(\sqrt{z}) / \sqrt{z}$ for $0 < z < 1$.
- **Section 2 Definite Integrals (Theorems 1–3)**: Complex-parameter ($s \in \mathbb{C}$, $|\mathrm{Re}(s)| < 1$) and real-parameter ($s \in \mathbb{R}$, $|s| < 1$) trigonometric quadratic-form integrals  ($\beta \ge \lambda > 0$) and  ($\lambda \ge \beta > 0$), and the radial Beta integral .
- **Section 3 Hemiellipsoid Surface Areas (Theorems 4–6 & Remark)**:
  - Unified scaling and polar-coordinate single-integral reduction (`hemiellipsoidGraphArea_eq_single_integral`).
  - **Theorem 4**: Hemiellipsoid $z = c\sqrt{1 - x^2/a^2 - y^2/b^2}$ above $z = 0$ for $a \ge b \ge c > 0$.
  - **Theorem 5**: Hemiellipsoid $y = b\sqrt{1 - x^2/a^2 - z^2/c^2}$ above $y = 0$ for $a \ge b \ge c > 0$.
  - **Theorem 6, Case I**: Hemiellipsoid $x = a\sqrt{1 - y^2/b^2 - z^2/c^2}$ above $x = 0$ for $a \ge b \ge c > 0$ with $a^2 / b^2 < 2$.
  - **Theorem 6, Case II**: Analytic continuation two-term $F_1$ formula for $x = a\sqrt{1 - y^2/b^2 - z^2/c^2}$ above $x = 0$ for $a > b \ge c > 0$ with $a^2 / b^2 > 2$.
  - **Equivalence Remark**: Geometric equality `hemiellipsoidAreaZ a b c = hemiellipsoidAreaX a b c` for all $a, b, c > 0$, yielding $\hat{S}_1 = \hat{S}_2$ in Case I and $\hat{S}_1 = \hat{S}_3$ in Case II.
- **Section 4 Special Cases (, `(i)`–`(vi)`)**: Total curved surface areas of complete triaxial ellipsoids, oblate spheroids (, , and logarithmic form), prolate spheroids (, , , inverse sine form, , , ), and spheres ($4\pi a^2$), together with explicit non-degenerate triaxial witnesses `(5, 4, 3)` and `(3, 2, 1)`.

## Section-to-Module Map

| Paper Section & Labels | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1 (, , convergence `(iv)`–`(v)`), Section 3 | `Papers/arxiv_2210_02858/Defs.lean` | `appellF1Coeff_eq_div`, `appellF1Coeff_eq_kampeDeFerietCoeff`, `appellF1_eq_kampeDeFeriet`, `appellF1_eq_tsum_ordinaryHypergeometric_right`, `appellF1_eq_tsum_ordinaryHypergeometric_left`, `appellF1_neg_natCast_first`, `appellF1_neg_natCast_second_third`, `graphSurfaceArea`, `hemiellipsoidZ`, `hemiellipsoidY`, `hemiellipsoidX`, `hemiellipsoidAreaZ`, `hemiellipsoidAreaY`, `hemiellipsoidAreaX`, `ellipsoidTotalArea`, `ellipsoidAreaFormS1`, `ellipsoidAreaFormS2`, `ellipsoidAreaFormS3` |
| Section 1, Section 2, Theorems 1–3 | `Papers/arxiv_2210_02858/DefiniteIntegrals.lean` | `integral_sin_cpow_mul_cos_cpow`, `integral_sin_rpow_mul_cos_rpow`, `integral_trig_quad_form_cpow_of_ge`, `integral_trig_quad_form_rpow_of_ge`, `integral_trig_quad_form_cpow_of_le`, `integral_trig_quad_form_rpow_of_le`, `integral_radial_beta_cpow`, `integral_radial_beta_rpow` |
| Section 3 | `Papers/arxiv_2210_02858/HemiellipsoidArea.lean` | `hemiellipsoidGraphArea_eq_single_integral` |
| Section 3, Theorems 4, 5, 6 Case I | `Papers/arxiv_2210_02858/HemiellipsoidClosedForms.lean` | `hemiellipsoidGraphArea_eq_appellF1`, `hemiellipsoidAreaZ_eq`, `hemiellipsoidAreaY_eq`, `hemiellipsoidAreaZ_eq_hemiellipsoidAreaY`, `hemiellipsoidAreaX_eq_caseOne` |
| Section 3, Theorem 6 Case II auxiliary recurrence | `Papers/arxiv_2210_02858/ParameterIntegrals.lean` | `intI`, `intJ`, `polyP`, `integrableOn_intI_integrand`, `two_mul_succ_mul_intI` |
| Section 3, Theorem 6 Case II | `Papers/arxiv_2210_02858/AnalyticContinuation.lean` | `hemiellipsoidAreaX_eq_caseTwo` |
| Section 3, Remark following  | `Papers/arxiv_2210_02858/FormulaEquivalences.lean` | `hemiellipsoidAreaZ_eq_hemiellipsoidAreaX`, `hemiellipsoidAreaX_eq_S1`, `ellipsoidAreaFormS1_eq_S2`, `ellipsoidAreaFormS1_eq_S3` |
| Section 1, Section 4 `(i)`–`(vi)` | `Papers/arxiv_2210_02858/SpecialCases.lean` | `ordinaryHypergeometric_half_two_three_half_eq_artanh`, `ordinaryHypergeometric_three_half_two_five_half_eq_artanh`, `complexArtanh`, `ellipsoidTotalArea_eq_S1`, `oblateSpheroidTotalArea_eq_hypergeom`, `oblateSpheroidTotalArea_eq_artanh`, `oblateSpheroidTotalArea_eq_log`, `ellipsoidTotalArea_eq_S2`, `ellipsoidTotalArea_eq_S3`, `prolateSpheroidTotalArea_eq_hypergeom_caseOne`, `prolateSpheroidFormS2_eq_artanh_complex`, `prolateSpheroidTotalArea_eq_arctan`, `prolateSpheroidTotalArea_eq_arcsin`, `prolateSpheroidTotalArea_eq_hypergeom_caseTwo`, `prolateSpheroidFormS3_eq_artanh_complex`, `prolateSpheroidTotalArea_eq_arctan_caseTwo`, `sphereTotalArea_eq`, `witness_caseOne_nondegenerate`, `witness_caseTwo_nondegenerate` |
