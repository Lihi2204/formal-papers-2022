# Explicit Solution for a Non-Classical One-Phase Stefan Problem with Variable Thermal Coefficients and Two Different Heat Source Terms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in Julieta Bollati, María F. Natale, José A. Semitiel, and Domingo A. Tarzia, *Explicit solution for non-classical one-phase Stefan problem with variable thermal coefficients and two different heat source terms* (`arXiv:2201.04436v1`).

## Formalization Notes

The notes below record five mathematical discrepancies and regularity clarifications identified while formalizing Julieta Bollati, María F. Natale, José A. Semitiel, and Domingo A. Tarzia, *Explicit solution for non-classical one-phase Stefan problem with variable thermal coefficients and two different heat source terms* (`arXiv:2201.04436v1`), together with compiling Lean counterexamples and the formal statements in `Papers/arxiv_2201_04436/`.

---

### 1. Sign of $\lambda \exp(\lambda^2)$ in the Kirchhoff Integral Formula (Section 2.1)

- **Source location**: `arXiv:2201.04436v1`, Section 2.1, Lemma 2.1 (equation (2.8); initial-slope equation (2.12)) and Lemma 2.2.
- **Note**: Integrating $(1 + \delta) y'(0) = -\frac{2}{\mathrm{Ste}}\left(2 \int_0^\lambda \beta(\xi) e^{\xi^2}\,d\xi + \lambda e^{\lambda^2}\right)$ (note also that (2.12) prints a prefactor of $4$ instead of $2$) gives
  $$y(\eta)\left(1 + \frac{\delta}{p + 1} y^p(\eta)\right) = 1 + \frac{\delta}{p + 1} - \frac{\sqrt{\pi}\,\mathrm{erf}(\eta)}{\mathrm{Ste}}\left(2 \int_0^\lambda \beta(\xi) e^{\xi^2}\,d\xi + \lambda e^{\lambda^2}\right) + \frac{2\sqrt{\pi}}{\mathrm{Ste}}\int_0^\eta \beta(\xi) e^{\xi^2} (\mathrm{erf}(\eta) - \mathrm{erf}(\xi))\,d\xi.$$
  In (2.8) and Lemma 2.2, the term inside the first parentheses is written with a minus sign ($2\int_0^\lambda \beta(\xi) e^{\xi^2}\,d\xi - \lambda e^{\lambda^2}$).
- **Counterexample**: Take the admissible zero source $\beta = 0$ with $\delta = 1$, $p = 1$, $\mathrm{Ste} = 1$, and $\lambda > 0$ solving $\frac{\sqrt{\pi}}{\mathrm{Ste}} \lambda\,\mathrm{erf}(\lambda) e^{\lambda^2} = 1 + \frac{\delta}{p + 1} = \frac{3}{2}$. At $\eta = \lambda$, where $y(\lambda) = 0$, the left-hand side of (2.8) is $0$, whereas the literal right-hand side with $-\lambda e^{\lambda^2}$ evaluates to $\frac{3}{2} + \frac{3}{2} = 3 \ne 0$ (proved in `Papers.arxiv_2201_04436.PDE.not_literal_similaritySource_kirchhoff_eq`).
- **Corrected formalization**: Formalized with $+\lambda e^{\lambda^2}$ in `similaritySourcePsi` and `isReducedStefanODESol_similaritySource_iff`.

---

### 2. Signs in the Exponential-Source Equations and $p = 1$ Formula (Section 2.2)

- **Source location**: `arXiv:2201.04436v1`, Section 2.2, Theorem 2.5 (equations (2.16) and (2.17)) and Remark 2.6 for $p = 1$.
- **Note**: Substituting $\beta(\eta) = \frac{1}{2} \exp(-\eta^2)$ (so $\beta(\xi) e^{\xi^2} = \frac{1}{2}$) and $\int_0^x \mathrm{erf}(\xi)\,d\xi = x\,\mathrm{erf}(x) + \frac{e^{-x^2} - 1}{\sqrt{\pi}}$ into the true Section 2.1 equations yields
  $$\frac{1}{\mathrm{Ste}}\left(\exp(-x^2) - 1\right) + \frac{\sqrt{\pi}}{\mathrm{Ste}} x\,\mathrm{erf}(x)\left(\exp(x^2) + 1\right) = 1 + \frac{\delta}{p + 1}$$
  and
  $$y(\eta)\left(1 + \frac{\delta}{p + 1} y^p(\eta)\right) = 1 + \frac{\delta}{p + 1} + \frac{1}{\mathrm{Ste}}\left(1 - \exp(-\eta^2)\right) - \frac{\sqrt{\pi}}{\mathrm{Ste}} \lambda\,\mathrm{erf}(\eta)\left(1 + \exp(\lambda^2)\right),$$
  with the $p = 1$ quadratic root $y(\eta) = \frac{1}{\delta}\left(\sqrt{1 + 2\delta \Psi_{1,\exp}(\eta)} - 1\right)$. In (2.16), the overall sign of $\exp(-x^2) - 1$ is reversed to $1 - \exp(-x^2)$ and only the constant $+1$ inside $\exp(x^2) + 1$ flips to $\exp(x^2) - 1$; in (2.17), $1 - \exp(-\eta^2)$ is reversed to $\exp(-\eta^2) - 1$ and $-\frac{\sqrt{\pi}}{\mathrm{Ste}} \lambda\,\mathrm{erf}(\eta)(1 + \exp(\lambda^2))$ is printed as $+\frac{\sqrt{\pi}}{\mathrm{Ste}} \lambda\,\mathrm{erf}(\eta)(1 - \exp(\lambda^2))$ (only the sign of the $1$ flips, while $-\exp(\lambda^2)$ retains its sign); and Remark 2.6 retains those sign typos in (2.17) while printing $1 + 4\left(1 + \frac{\delta}{2}\right) + \dots$ instead of $1 + 2\delta\Psi_{1,\exp}(\eta)$.
- **Counterexample**: At $\delta = 1$, $p = 1$, $\mathrm{Ste} = 1$, and the unique positive root $\lambda > 0$ of the true characteristic equation, the literal left-hand side of (2.16) differs from $1 + \frac{\delta}{p + 1}$ by $2(1 - e^{-\lambda^2}) - 2\sqrt{\pi}\lambda\,\mathrm{erf}(\lambda) = -2\sqrt{\pi}\int_0^\lambda \mathrm{erf}(\xi)\,d\xi < 0$ (proved in `Papers.arxiv_2201_04436.PDE.not_literal_expSimilarity_char_eq`).
- **Corrected formalization**: Formalized in `expSimilarityCharFn`, `expSimilarityPsi`, `exists_unique_expSimilarity_stefan_sol`, and `expSimilarityProfile_one_eq_sqrt`.

---

### 3. Far-Field Integrability Clause of $H_\beta$ for $\beta(\eta) = \frac{1}{2} \exp(-\eta^2)$ (Section 2)

- **Source location**: `arXiv:2201.04436v1`, Section 2.1 (hypothesis $H_\beta$) and Section 2.2.
- **Note**: Hypothesis $H_\beta$ requires $\beta(\eta)\exp(\eta^2)$ to be integrable on $(M, +\infty)$ for all $M > 0$. For the exponential specialization $\beta(\eta) = \frac{1}{2} \exp(-\eta^2)$ in Section 2.2, $\beta(\eta)\exp(\eta^2) = \frac{1}{2}$ is constant and therefore not integrable on $(M, +\infty)$. Because the free boundary restricts the reduced ODE to $[0, \lambda]$, only local integrability of $\beta(\xi)\exp(\xi^2)$ on $[0, x]$ for every $x > 0$ is used in Section 2.
- **Counterexample**: `Papers.arxiv_2201_04436.PDE.not_integrableOn_Ioi_expSimilarityBeta_mul_exp` proves that $\eta \mapsto \beta_{\exp}(\eta) \exp(\eta^2)$ is not integrable on $(M, +\infty)$.
- **Corrected formalization**: `IsAdmissibleSimilaritySource` formalizes $H_\beta$ verbatim and implies local integrability on $[0, x]$ (`IsAdmissibleSimilaritySource.intervalIntegrable_mul_exp`), while the Section 2 theorems assume local integrability on $[0, x]$ for all $x > 0$ so they apply directly to both $H_\beta$-admissible sources and $\beta(\eta) = \frac{1}{2} \exp(-\eta^2)$.

---

### 4. Endpoint Regularity on $[0, \lambda]$ for Non-Integer Exponents $p > 0$ (Sections 2 and 3)

- **Source location**: `arXiv:2201.04436v1`, Section 2.1 (Lemma 2.1 and Lemma 2.2), Section 2.2 (Theorem 2.5), and Section 3 (Lemma 3.1 and Lemma 3.2).
- **Note**: The lemmas state $y \in C^\infty[0, \lambda]$ for arbitrary real $p > 0$. Because $\Phi(y) = y + \frac{\delta}{p + 1} y^{p + 1}$ has singular higher derivatives at $y = 0$ when $p \notin \mathbb{N}$ while $y(\lambda) = 0$ and $y'(\lambda) = -\frac{2\lambda}{\mathrm{Ste}} < 0$, the profile $y = \Phi^{-1} \circ \Psi_i$ ($i \in \{1, 2\}$) is $C^1([0, \lambda]) \cap C^\infty([0, \lambda))$ for all $p > 0$ (assuming $\beta \in C^\infty([0, \lambda))$ in Section 2), and $C^\infty([0, \lambda])$ when $p \in \mathbb{N}_{>0}$ (assuming $\beta \in C^\infty([0, \lambda])$ in Section 2), but fails to be $C^2([0, \lambda])$ for $0 < p < 1$.
- **Counterexamples**: Proved at $p = 1/2$ in `Papers.arxiv_2201_04436.PDE.not_contDiffOn_two_similaritySourceProfile_zero_half` and `not_contDiffOn_infty_similaritySourceProfile_zero_half` (Section 2), and `Papers.arxiv_2201_04436.PDE.not_contDiffOn_two_boundaryFluxProfile_half` and `not_contDiffOn_infty_boundaryFluxProfile_half` (Section 3).
- **Corrected formalization**: All existence, uniqueness, and ODE–functional equivalence theorems are proved with the sharp $C^1([0, \lambda])$ regularity class for arbitrary $p > 0$, alongside explicit $C^\infty([0, \lambda))$ half-open smoothness theorems (`contDiffOn_infty_similaritySourceProfile_Ico`, `contDiffOn_infty_expSimilarityProfile_Ico`, `contDiffOn_infty_boundaryFluxProfile_Ico`) and $C^\infty([0, \lambda])$ smoothness for positive integer exponents (`contDiffOn_infty_similaritySourceProfile_nat`, `contDiffOn_infty_boundaryFluxProfile_nat`).

---

### 5. Pointwise Continuity of $\beta$ for Classical ODE/PDE Solvability (Section 2.1)

- **Source location**: `arXiv:2201.04436v1`, Section 1 (after (1.11)) and Section 2.1 (hypothesis $H_\beta$, Lemma 2.1, and Theorem 2.3).
- **Note**: While Section 1 mentions informally that $\beta$ has "appropriate regularity properties", hypothesis $H_\beta$ in Section 2.1 states only integrability conditions. However, classical pointwise solutions of the reduced ODE (2.3) and Stefan PDE (1.1) require the nonlinear flux $(1 + \delta y^p) y'$ to be differentiable at every $\eta \in (0, \lambda)$ and the differential equation to hold pointwise everywhere. Without continuity of $\beta$ on $(0, \lambda)$, modifying an admissible source at a single interior point preserves $H_\beta$ and the integral equations (2.7)–(2.8) while breaking pointwise ODE/PDE solvability.
- **Counterexample**: `Papers.arxiv_2201_04436.PDE.not_isReducedStefanODESol_of_discontinuous_beta` takes $\beta(\eta) = \mathbf{1}_{\{\lambda_0/2\}}(\eta)$ (with $\lambda_0$ the zero-source characteristic root), proves `IsAdmissibleSimilaritySource β`, and proves that the zero-source solution fails both `IsReducedStefanODESol` and `IsOnePhaseStefanSol` for $\beta$.
- **Formalization**: The coupled functional existence and uniqueness theorem (`exists_unique_similaritySource_functional_sol`, Lemma 2.2) makes no continuity assumption on $\beta$; the pointwise ODE–functional equivalence (`isReducedStefanODESol_similaritySource_iff`, Lemma 2.1) assumes `ContinuousOn β (Set.Ioo 0 lam)`, and the pointwise classical PDE theorems (`isOnePhaseStefanSol_similaritySourceProfile`, `exists_unique_similaritySource_stefan_sol`, Theorem 2.3) assume `ContinuousOn β (Set.Ioi 0)`.

## Source & Attribution

- **Title**: *Explicit solution for non-classical one-phase Stefan problem with variable thermal coefficients and two different heat source terms*
- **Author(s)**: Julieta Bollati, María F. Natale, José A. Semitiel, Domingo A. Tarzia
- **Copyright**: Copyright © 2022 Julieta Bollati, María F. Natale, José A. Semitiel, Domingo A. Tarzia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.04436 (`arXiv:2201.04436v1`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2201.04436v1` (all compiled content across Sections 1–3).
- **Scope**: Complete formalization of the nonlinear one-phase Stefan PDE with power-law thermal coefficients, Boltzmann similarity reduction, Kirchhoff functional representation, existence and uniqueness of similarity solutions, liquid-phase temperature bounds, and concrete non-degenerate parameter instantiations for both heat source models ($H_1$ in Section 2 and $H_2$ in Section 3).

## Module Overview

| Paper Section | Lean Module | Key Declarations (`Papers.arxiv_2201_04436.PDE`) |
|:--- |:--- |:--- |
| Section 1 (Governing Stefan PDE, variable thermal coefficients, similarity variables) | `Papers/arxiv_2201_04436/StefanProblem.lean` | `thermalConductivity`, `specificHeat`, `IsOnePhaseStefanSol`, `similarityEta`, `similarityFreeBoundary`, `similarityTemp`, `IsReducedStefanODESol`, `isOnePhaseStefanSol_similarity_iff`, `kirchhoffPhi`, `kirchhoffPhiInv`, `isReducedStefanODESol_iff_kirchhoffPhi_eq` |
| Section 2.1 (General similarity-type heat source $H_1$) | `Papers/arxiv_2201_04436/SimilaritySource.lean` | `similarityHeatSource`, `IsAdmissibleSimilaritySource`, `isOnePhaseStefanSol_similaritySource_iff`, `isReducedStefanODESol_similaritySource_iff`, `existsUnique_similaritySourceLambda`, `exists_unique_similaritySource_functional_sol`, `contDiffOn_infty_similaritySourceProfile_Ico`, `exists_unique_similaritySource_stefan_sol`, `similaritySource_temp_bounds` |
| Section 2.2 (Exponential heat source $\beta(\eta) = \frac{1}{2} e^{-\eta^2}$) | `Papers/arxiv_2201_04436/SimilaritySource.lean` | `expSimilarityBeta`, `expSimilarityCharFn`, `expSimilarityPsi`, `exists_unique_expSimilarity_stefan_sol`, `expSimilarityProfile_one_eq_sqrt`, `contDiffOn_infty_expSimilarityProfile_Ico`, `exists_concrete_expSimilarity_stefan_witness`, `exists_concrete_smooth_expSimilarity_stefan_witness` |
| Section 3 (Fixed-face boundary-flux heat source $H_2$) | `Papers/arxiv_2201_04436/BoundaryFluxSource.lean` | `boundaryFluxHeatSource`, `isOnePhaseStefanSol_boundaryFluxSource_iff`, `isReducedStefanODESol_boundaryFlux_iff`, `existsUnique_boundaryFluxLambda`, `exists_unique_boundaryFlux_functional_sol`, `contDiffOn_infty_boundaryFluxProfile_Ico`, `exists_unique_boundaryFlux_stefan_sol`, `boundaryFlux_temp_bounds`, `exists_concrete_boundaryFlux_stefan_witness`, `exists_concrete_smooth_boundaryFlux_stefan_witness` |
