# Brezis–Kato Type Regularity Results for Higher Order Elliptic Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jakub Siemianowski, *"Brezis--Kato Type Regularity Results for Higher Order Elliptic Operators"*, `arXiv:2202.11408` (`arXiv:2202.11408v1`, 2022), anchored to `main.tex`.

## Mathematical Overview

Siemianowski extends the classical Brezis–Kato local $L^q$ regularity theorem from $-\Delta$ to general $2m$-th order linear strongly elliptic operators
$$L = (-1)^m \sum_{|\alpha| \le 2m} a_\alpha(x) D^\alpha$$
with variable complex-valued coefficients ($a_\alpha \in L^\infty_{\mathrm{loc}}(\Omega)$ for $|\alpha| \le 2m$ and $a_\alpha \in C(\Omega)$ for $|\alpha| = 2m$) on arbitrary open subsets $\Omega \subset \mathbb{R}^N$ ($N > 2m$), coupled to Carathéodory nonlinearities $g : \Omega \times \mathbb{C} \to \mathbb{C}$ satisfying either the critical Brezis–Kato potential bound $|g(x, u(x))| \le V(x)(1 + |u(x)|)$ with $V \in L^{N/(2m)}_{\mathrm{loc}}(\Omega)$ or critical Sobolev polynomial growth. Section 2 establishes local $L^q$, $W^{2m, q}_{\mathrm{loc}}$, and $C^{2m-1, h}_{\mathrm{loc}}$ regularity for $W^{2m, p}_{\mathrm{loc}}$ strong solutions ($p > 1$) via small-norm potential splittings, Kato perturbation of Browder's Dirichlet ball resolvent, and Agmon's interior $L^p$ bootstrap. Section 3 transfers the regularity theory to $L^p_{\mathrm{loc}}$ very weak solutions ($p > N/(N - 2m)$), $W^{m, p}_{\mathrm{loc}}$ divergence-form weak solutions ($p > N/(N - m)$), and $W^{m, 2}_{\mathrm{loc}}$ weak solutions of the polyharmonic equation $(-\Delta)^m u = g(x, u)$.

## Module Map

All declarations reside in `namespace Papers.arxiv_2202_11408` across five modules under `Papers/arxiv_2202_11408/`:

- `Papers/arxiv_2202_11408/Defs.lean`: Multi-index monomials, `characteristicForm`, `IsStronglyElliptic`, `IsCaratheodoryOn`, coefficient regularity predicates (`HasStandingCoeffAssumptions`, `HasSmoothCoeffAssumptions`, `HasDivFormCoeffAssumptions`), strong / very weak / divergence-form weak / polyharmonic weak solution definitions (`IsStrongSolution`, `IsVeryWeakSolution`, `IsDivFormWeakSolution`, `IsPolyharmonicWeakSolution`), `HasBrezisKatoPotentialBound`, `HasPolynomialGrowth`, and `not_exists_divForm_elliptic_two_mul_degree`.
- `Papers/arxiv_2202_11408/UnconditionalLemmas.lean`: Kato's perturbation invertibility lemma (`kato_thm_iv_1_16_bijective`), Proposition 2.3 (`prop2_memComplexLpLoc_comp`), Lemma 2.4 (`lem1_exists_lp_linfty_decomp`), polynomial-to-Brezis–Kato potential reductions (`polynomialGrowth_implies_brezisKatoPotential`, `polynomialGrowth_veryWeak_implies_brezisKatoPotential`, `polynomialGrowth_divForm_implies_brezisKatoPotential`), and local Sobolev/Morrey embedding wrappers.
- `Papers/arxiv_2202_11408/StrongRegularity.lean`: Proposition 2.6 (`prop_observation_dirichlet_ball`), Lemma 2.5 (`lem2_strongSolution_subcritical`, `lem2_strongSolution_supercritical`, `lem2_strongSolution_integrability`), Proposition 2.7 (`prop_strong_lp_bootstrap`), Theorem 2.1 (`thm1_brezis_kato_strong`, `thm1_polynomial_growth_strong`), and `exists_nondegenerate_strongSolution_witness`.
- `Papers/arxiv_2202_11408/WeakReductions.lean`: Lemma 3.1 (`lem_weak_memComplexWkpRealLoc`), distributional upgrade from very weak to strong solutions (`isStrongSolution_of_isVeryWeakSolution`), expansion of divergence-form operators into non-divergence form (`nondivCoeffsOfDivForm`, `isStronglyElliptic_nondivCoeffsOfDivForm`, `isVeryWeakSolution_nondivCoeffsOfDivForm`), and polyharmonic-to-divergence representation (`polyharmonicDivCoeffs`, `isDivFormWeakSolution_polyharmonic`).
- `Papers/arxiv_2202_11408/WeakRegularity.lean`: Theorem 3.2 (`thm2_brezis_kato_veryWeak`, `thm2_polynomial_growth_veryWeak`), Theorem 3.3 (`thm3_brezis_kato_divForm`, `thm3_polynomial_growth_divForm`), Corollary 3.4 (`cor_polyharmonic_brezis_kato`, `cor_polyharmonic_polynomial_growth`), and `exists_nondegenerate_polyharmonic_witness`.

Reusable higher-order complex Sobolev embeddings, differential operator realizations, and classical $L^p$ elliptic regularity declarations live in `PaperLib/Analysis/HigherOrderElliptic/{MultiIndexDeriv,ComplexSobolev,ComplexSobolevCalculus,SobolevEmbeddings,EllipticOperator,LpRegularity}.lean`.

## Scope Notes

The declarations `lem2_strongSolution_*` and `thm1_*` (`StrongRegularity.lean`) slightly strengthen Section 2 by omitting `(hg : IsCaratheodoryOn Ω g)`, because local strong measurability of `x ↦ g(x, u(x))` follows directly from `Lu = g(·, u)` a.e. via `IsStrongSolution.aestronglyMeasurable_comp` (Section 3 retains `IsCaratheodoryOn Ω g`).

## Formalization Notes

Notes on `main.tex` (Jakub Siemianowski, *"Brezis--Kato Type Regularity Results for Higher Order Elliptic Operators"*, `arXiv:2202.11408v1`, 2022):

### 1. Summation Index in Divergence-Form Ellipticity (`main.tex:855`)

- **Compiled location**: Section 3, unnumbered display immediately preceding Theorem 3.3 (`main.tex`, line 855).
- **Statement in `arXiv:2202.11408v1`**: For the $2m$-th order divergence-form operator
  $$Lu = (-1)^m \sum_{|\alpha|,\, |\beta| \le m} D^\beta\bigl(a_{\alpha\beta}(x) D^\alpha u\bigr)$$
  defined in `(3.4)` (`main.tex:849–850`), ellipticity is written on line 855 as
  $$\operatorname{Re}\!\left(\sum_{|\alpha| = |\beta| = 2m} a_{\alpha\beta}(x) \xi^{\alpha + \beta}\right) \ge \lambda |\xi|^{2m}, \quad \text{for } \xi \in \mathbb{R}^N.$$
- **Mathematical observation**: First, `(3.4)` only introduces coefficients $a_{\alpha\beta}$ for multi-indices $|\alpha|, |\beta| \le m$, and the proof of Theorem 3.3 (`main.tex:891`) explicitly uses the intended sum $\sum_{|\alpha| = |\beta| = m} a_{\alpha\beta}(x) \xi^{\alpha + \beta}$ of total degree $2m$. Second, a double sum over $|\alpha| = |\beta| = 2m$ is homogeneous of degree $4m$ in $\xi$, so for $N \ge 1$ and $m \ge 1$ no complex array $(z_{\alpha\beta})$ can satisfy $\operatorname{Re}(\sum_{|\alpha| = |\beta| = 2m} z_{\alpha\beta} \xi^{\alpha + \beta}) \ge \lambda |\xi|^{2m}$ for all $\xi \in \mathbb{R}^N$ with $\lambda > 0$ (rescaling $\xi = t e_0$ as $t \to 0^+$ yields $\lambda \le c\, t^{2m}$).
- **Lean 4 counterexample and formalization**:
  - Disproof of the literal $|\alpha| = |\beta| = 2m$ inequality for every $N \ge 1$, $m \ge 1$, and coefficient array: `Papers.arxiv_2202_11408.not_exists_divForm_elliptic_two_mul_degree` (`Papers/arxiv_2202_11408/Defs.lean`).
  - Amended definition matching `main.tex:891`: `Papers.arxiv_2202_11408.IsDivFormElliptic` sums over `|\alpha| = m` and `|\beta| = m`, under which `Papers.arxiv_2202_11408.thm3_brezis_kato_divForm`, `Papers.arxiv_2202_11408.thm3_polynomial_growth_divForm`, `Papers.arxiv_2202_11408.cor_polyharmonic_brezis_kato`, and `Papers.arxiv_2202_11408.cor_polyharmonic_polynomial_growth` (`Papers/arxiv_2202_11408/WeakRegularity.lean`) are proved.

## Source & Attribution

- **Title**: *Brezis--Kato Type Regularity Results for Higher Order Elliptic Operators*
- **Author(s)**: Jakub Siemianowski
- **Copyright**: Copyright © 2022 Jakub Siemianowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.11408 (`arXiv:2202.11408`, `arXiv:2202.11408v1`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
