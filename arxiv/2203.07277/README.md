# arXiv:2203.07277v1 — Antilinear ODE Reductions in Physical Contexts

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dmitry Ponomarev, *"A short note on the appearance of the simplest
antilinear ODE in several physical contexts"* (`arXiv:2203.07277v1`, `math-ph`, `math.MP`),
carried out strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A short note on the appearance of the simplest antilinear ODE in several physical contexts*
- **Author(s)**: Dmitry Ponomarev
- **Copyright**: Copyright © 2022 Dmitry Ponomarev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.07277 (`arXiv:2203.07277v1`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All mathematical claims, transformations, Picard series identities, ODE reductions, inverse
recoveries, and uniqueness results across Sections 1–4 of `arXiv:2203.07277v1` are formalized
under standard Lean axioms with zero `sorry`s and zero external axioms.

In Section 3.2 (Helmholtz equation), the printed integrand of `g₁(x)` in
`main.tex:640` evaluates `(αβ)' / (4αβ)` at the upper endpoint `x`
instead of the integration variable `τ`. We formalize both a counterexample refuting the printed
formula (`Papers.arxiv_2203_07277.helmholtz_printed_g1_counterexample`) and the sharp repaired
reduction (`Papers.arxiv_2203_07277.helmG1`, `helm_reduces_to_antilinear`); see
[Formalization Notes](#formalization-notes).

## Module Map

| Module | Source section | Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2203_07277.lean`](Papers/arxiv_2203_07277/) | All | Public umbrella re-exporting all paper modules |
| [`GeneralSystems.lean`](Papers/arxiv_2203_07277/GeneralSystems.lean) | Section 1 (`sec:intro`), `eq:P_matr_def` | `pqrsMatrix`, `antidiagMatrix`, `expDiagTransform`, strong `cosh`/`sinh` and weak conjugate-antidiagonal reductions, diagonalizer `P`, ODE uniqueness |
| [`HomogeneousTransform.lean`](Papers/arxiv_2203_07277/HomogeneousTransform.lean) | Section 2.1 (`subsec:transform_hom`) | Linear warmup Picard series (`exp`, `sinh`, `cosh`), alternating series `Sf`/`Cf`, Picard convergence to `homFundamentalMatrix`, `ZPlusHom`/`ZMinusHom` decoupling and reconstruction |
| [`NonhomogeneousTransform.lean`](Papers/arxiv_2203_07277/NonhomogeneousTransform.lean) | Section 2.2 (`subsec:transform_inhom`) | Alternating series `Sfh`/`Cfh`, forcing primitives `inhomH1`/`inhomH2`, Picard convergence, symmetry under `eq:f_U0_cond`, `ZPlusInhom`/`ZMinusInhom` decoupling and reconstruction |
| [`Schrodinger.lean`](Papers/arxiv_2203_07277/Schrodinger.lean) | Section 3.1 (`subsec:cont_Schr`) | 1D linear Schrödinger `u'' + a u = 0` reduction to `HomogeneousTransform`, recovery, uniqueness, real-valued specialization, nonzero check |
| [`Helmholtz.lean`](Papers/arxiv_2203_07277/Helmholtz.lean) | Section 3.2 (`subsec:cont_Helmh`) | Complex-to-real splitting, variable-coefficient Helmholtz `(α u')' + β u = f` reduction to `NonhomogeneousTransform`, recovery, uniqueness, repaired `helmG1`, printed-`g₁` counterexample |
| [`ZakharovShabatAndKubelkaMunk.lean`](Papers/arxiv_2203_07277/ZakharovShabatAndKubelkaMunk.lean) | Sections 3.3, 3.4, 4 | Zakharov-Shabat reduction/recovery/uniqueness, Kubelka-Munk reduction/recovery/uniqueness, Section 4 constant-`K, S` closed-form solution, nonzero checks |

## Formalization Notes

Formalization notes comparing `main.tex` (`arXiv:2203.07277v1`,
Dmitry Ponomarev, *"A short note on the appearance of the simplest antilinear ODE in several
physical contexts"*) against the Lean 4 formalization under standard Lean axioms.

### 1. Typographical variable evaluation in Helmholtz forcing `g₁(x)` (`main.tex:640`)

- **Source location**: Section 3.2 (`subsec:cont_Helmh`), display following `eq:Helm_W_eq`,
  `main.tex:640` (`arXiv:2203.07277v1`).
- **Printed formula**:
  $$g_1(x) := \frac{f(x)}{2^{1/2}} \exp\left(-\int_0^x \left[i\left(\frac{\beta(\tau)}{\alpha(\tau)}\right)^{1/2} + \frac{[\alpha(x)\beta(x)]'}{4\alpha(x)\beta(x)}\right]\mathrm{d}\tau\right).$$
  The integrand evaluates the logarithmic derivative $[\alpha\beta]' / (4\alpha\beta)$ at the
  outer evaluation point $x$ rather than the integration dummy variable $\tau$, which does not
  match $\exp\bigl(-\int_0^x b_1(\tau)\,\mathrm{d}\tau\bigr) F_{1,0}(x)$ with $b_1$ defined at
  `main.tex:608` when $[\alpha\beta]' / (4\alpha\beta)$ is nonconstant.
- **Disproof theorem (`0` `sorry`, standard Lean axioms)**:
  `Papers.arxiv_2203_07277.helmholtz_printed_g1_counterexample` (in
  [`Helmholtz.lean`](Papers/arxiv_2203_07277/Helmholtz.lean)) exhibits genuine smooth positive coefficients on `[0, 1]`
  satisfying every standing and regularity assumption of Section 3.2:
  $$\alpha(x) = 1, \quad \beta(x) = (1 + x)^2, \quad u(x) = 1, \quad f(x) = (1 + x)^2,$$
  and proves that at $x = 1/2 \in (0, 1)$, the ODE $W'(x) = C(x) W(x) + G(x)$ holds for the
  repaired forcing `helmG1` but fails for the verbatim printed formula `helmPrintedG1` (since
  $\frac{1}{2}\ln(3/2) \ne \frac{1}{6}$, equivalent to $e \ne 27/8$).
- **Sharp repair**:
  `Papers.arxiv_2203_07277.helmG1` replaces the integrand by `helmB1 α α' β β' τ`, i.e.,
  $$g_1(x) := \frac{f(x)}{2^{1/2}} \exp\left(-\int_0^x b_1(\tau)\,\mathrm{d}\tau\right) = \frac{f(x)}{2^{1/2}} \exp\left(-\int_0^x \left[i\left(\frac{\beta(\tau)}{\alpha(\tau)}\right)^{1/2} + \frac{[\alpha(\tau)\beta(\tau)]'}{4\alpha(\tau)\beta(\tau)}\right]\mathrm{d}\tau\right).$$
  All downstream Section 3.2 theorems (`hasDerivAt_helmVecW`, `hasDerivWithinAt_helmVecW`,
  `helm_reduces_to_antilinear`, `helm_reduces_to_antilinear_of_contDiffOn`, `helm_solution_unique`,
  and `helm_complex_reduces_to_antilinear`) are proved in full using `helmG1`.
