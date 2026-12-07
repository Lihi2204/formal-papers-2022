# `arxiv-2201.09272` — An Antimaximum Principle for Periodic Solutions of a Forced Oscillator

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Alain Albouy and Antonio J. Ureña, *An antimaximum principle for periodic solutions of a forced
> oscillator*, *Communications in Contemporary Mathematics*, 25 (2023) no 2250041,
> `arXiv:2201.09272v1`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s, covering all main theorems, propositions, lemmas, and
constructive remarks in Sections 1–4 of `main.tex`.

## Formalization Notes

All formal statements in `main.tex` (Alain Albouy and Antonio J. Ureña, *An antimaximum principle
for periodic solutions of a forced oscillator*, `arXiv:2201.09272v1`) hold verbatim as stated.
Minor proofreading typos in intermediate prose and proof displays were resolved transparently
during formalization without affecting any lemma, proposition, or theorem:

1. In the proof of Lemma 2.3 (`main.tex`, Section 2, line 192), the inequality for the case
   $z_2 = -z_1$ reads $\rho(z_2, 1) > \rho(-z_2, -1)$ instead of
   $\rho(z_2, 1) > -\rho(-z_2, -1)$ as required by the necessary condition $\rho(z) + \rho(-z) > 0$.
2. In the first remark of Section 4 (`main.tex`, line 306), $u_* * \varphi$ is printed as
   $u_* \circ \varphi$ and $(u_* \circ \varphi)'' + u_* \circ \varphi$ omits the frequency factor
   $\omega^2 = 9$ (the symmetry argument itself holds verbatim for
   $h = (u_* * \varphi)'' + \omega^2 (u_* * \varphi)$).

## Source & Attribution

- **Title**: *An antimaximum principle for periodic solutions of a forced oscillator*
- **Author(s)**: Alain Albouy, Antonio J. Ureña
- **Copyright**: Copyright © 2022 Alain Albouy, Antonio J. Ureña (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.09272 (`arXiv:2201.09272v1`); DOI: https://doi.org/10.1142/S0219199722500419; Communications in Contemporary Mathematics, 25 (2023) no 2250041
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**:
  - Section 1: forced linear oscillator ODE (`u'' + ω^2 u = h`), variation-of-constants formula
    (Remark (iii)), solution space characterization, and the Fredholm alternative for integer and
    non-integer frequencies `ω`.
  - Section 2: supporting and strictly supporting linear forms, subadditivity characterization,
    necessary strict positivity condition, Lemmas 2.2–2.3, and Proposition 2.1 on arbitrary
    finite-dimensional real normed spaces.
  - Section 3: planar positively homogeneous `C^2` space `PosHomC2Plane` ($\mathcal{H}$) on
    `EuclideanSpace ℝ (Fin 2)`, `2π`-periodic `C^2` space `PeriodicC2Fun` ($\mathcal{F}$),
    explicit linear equivalence `polarToPeriodic` ($\Phi$), polar Hessian formula, Lemma 3.1,
    Theorem 1.1, and Remark (i).
  - Section 4: `2π`-periodic piecewise-$C^2$ profile $u_*$, smooth bump mollification
    $u_\varepsilon = \varphi_\varepsilon * u_*$, Proposition 4.1 for every integer $\omega \ge 3$,
    subharmonic nonresonance at frequency $1$ for $\omega = 3$, and the explicit trigonometric
    polynomial counterexample $1 - 2\cos(2\theta) - \cos(4\theta)$ for $\omega = 3$.
- **Unformalized external background remarks**: literature citations in Section 1 to external
  non-integer antimaximum results (`0 < ω ≤ 1/2` vs `ω > 1/2`) and the open status of `ω = 2`
  (Final Remark 3) are expository remarks in the source and are not formal statements.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2201_09272.lean` | Public re-export umbrella for all 6 leaf modules. |
| `OscillatorODE.lean` | `IsNonresonant`, `IsOscillatorSolution`, `variationOfConstantsSol`, homogeneous/affine solution structure, and Fredholm alternative at integer and non-integer frequencies. |
| `SupportingLinearForms.lean` | Subadditivity characterization, `IsSupportingLinearForm`, `IsStrictlySupportingLinearForm`, `isConstant_of_convexOn_tendsto_div_norm_zero`, Lemma 2.2 (`add_neg_pos_of_differentiableAt`), Lemma 2.3 (`exists_isStrictlySupportingLinearForm_of_add_neg_pos`), Proposition 2.1 (`exists_isStrictlySupportingLinearForm`), and 2D norm witness. |
| `PolarCorrespondence.lean` | Orthonormal polar frame (`polarVec`, `unitCircleVec`, `tangentCircleVec`), `PosHomC2Plane`, `PeriodicC2Fun`, `polarLift`, `polarToPeriodic`, second directional derivative and Hessian (`deriv2_comp_polarLine`, `fderiv_fderiv_polarVec`), Lemma 3.1 (`convexOn_iff_deriv2_add_nonneg`), and linearity bridge. |
| `MainTheorem.lean` | Theorem 1.1 (`exists_pos_oscillatorSolution_of_nonresonant`), Remark (i) (`exists_pos_oscillatorSolution_of_exists_periodic`), and explicit non-vacuity witness (`antimaximum_one_nonvacuity_witness`). |
| `PiecewiseCounterexample.lean` | Section 4 piecewise-$C^2$ globally-$C^1$ profile `piecewiseCounterexample`, derivative `piecewiseCounterexampleDeriv` (global $\omega^2$-Lipschitz), a.e. second derivative `piecewiseCounterexampleSecondDeriv` with lower bound $\omega^2 / 2$, and $\pi/2$-symmetry at $\omega = 3$. |
| `HigherEigenvalues.lean` | Smooth symmetric bump `mollifierKernel`, mollified profile and forcing (`mollifiedCounterexample`, `mollifiedForcing`), Proposition 4.1 (`exists_smooth_pos_nonresonant_no_pos_solution`), $\omega = 3$ subharmonic nonresonance (`exists_smooth_pos_nonresonant_subharmonic_three`), and explicit trigonometric polynomial counterexample (`trigPolyCounterexampleU`, `trigPolyCounterexampleH`). |

## Source Correspondence Table

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1, oscillator equation & nonresonance | `Papers.arxiv_2201_09272.Oscillator.IsOscillatorSolution`, `Papers.arxiv_2201_09272.Oscillator.IsNonresonant` | `OscillatorODE.lean` |
| Section 1, Remark (iii) variation of constants | `Papers.arxiv_2201_09272.Oscillator.variationOfConstantsSol`, `Papers.arxiv_2201_09272.Oscillator.variationOfConstantsSol_one`, `Papers.arxiv_2201_09272.Oscillator.isOscillatorSolution_variationOfConstantsSol` | `OscillatorODE.lean` |
| Section 1, Fredholm alternative (`ω ∉ ℤ` and `ω ∈ ℤ`) | `Papers.arxiv_2201_09272.Oscillator.existsUnique_periodic_oscillatorSolution_of_not_int`, `Papers.arxiv_2201_09272.Oscillator.isNonresonant_iff_exists_periodic_oscillatorSolution`, `Papers.arxiv_2201_09272.Oscillator.periodic_of_isOscillatorSolution_of_isNonresonant` | `OscillatorODE.lean` |
| Section 1, Theorem 1.1, Remark (i) | `Papers.arxiv_2201_09272.Oscillator.exists_pos_oscillatorSolution_of_nonresonant`, `Papers.arxiv_2201_09272.Oscillator.exists_pos_oscillatorSolution_of_exists_periodic` | `MainTheorem.lean` |
| Section 2, subadditivity & strictly supporting linear forms | `Papers.arxiv_2201_09272.Convex.isPositivelyHomogeneous_convexOn_iff_subadditive`, `Papers.arxiv_2201_09272.Convex.IsSupportingLinearForm`, `Papers.arxiv_2201_09272.Convex.IsStrictlySupportingLinearForm` | `SupportingLinearForms.lean` |
| Section 2, necessary strict positivity condition | `Papers.arxiv_2201_09272.Convex.IsStrictlySupportingLinearForm.add_neg_pos` | `SupportingLinearForms.lean` |
| Section 2, Lemma 2.2 | `Papers.arxiv_2201_09272.Convex.add_neg_pos_of_differentiableAt` | `SupportingLinearForms.lean` |
| Section 2, Lemma 2.3 | `Papers.arxiv_2201_09272.Convex.exists_isStrictlySupportingLinearForm_of_add_neg_pos` | `SupportingLinearForms.lean` |
| Section 2, Proposition 2.1 | `Papers.arxiv_2201_09272.Convex.exists_isStrictlySupportingLinearForm` | `SupportingLinearForms.lean` |
| Section 3, polar correspondence ($\mathcal{H}, \mathcal{F}, \Phi, \Phi^{-1}$) | `Papers.arxiv_2201_09272.Oscillator.PosHomC2Plane`, `Papers.arxiv_2201_09272.Oscillator.PeriodicC2Fun`, `Papers.arxiv_2201_09272.Oscillator.polarLift`, `Papers.arxiv_2201_09272.Oscillator.polarToPeriodic` | `PolarCorrespondence.lean` |
| Section 3, Lemma 3.1 & polar Hessian | `Papers.arxiv_2201_09272.Oscillator.deriv2_comp_polarLine`, `Papers.arxiv_2201_09272.Oscillator.fderiv_fderiv_polarVec`, `Papers.arxiv_2201_09272.Oscillator.convexOn_iff_deriv2_add_nonneg` | `PolarCorrespondence.lean` |
| Section 4, Proposition 4.1 | `Papers.arxiv_2201_09272.Oscillator.piecewiseCounterexample`, `Papers.arxiv_2201_09272.Oscillator.mollifiedCounterexample`, `Papers.arxiv_2201_09272.Oscillator.mollifiedForcing`, `Papers.arxiv_2201_09272.Oscillator.exists_smooth_pos_nonresonant_no_pos_solution` | `PiecewiseCounterexample.lean`, `HigherEigenvalues.lean` |
| Section 4, Final Remark 1 ($\omega = 3$ symmetry) | `Papers.arxiv_2201_09272.Oscillator.piecewiseCounterexample_three_pi_div_two_symm`, `Papers.arxiv_2201_09272.Oscillator.mollifiedForcing_three_subharmonic_nonresonant`, `Papers.arxiv_2201_09272.Oscillator.exists_smooth_pos_nonresonant_subharmonic_three` | `PiecewiseCounterexample.lean`, `HigherEigenvalues.lean` |
| Section 4, Final Remark 2 ($\omega = 3$ trig polynomial) | `Papers.arxiv_2201_09272.Oscillator.trigPolyCounterexampleU`, `Papers.arxiv_2201_09272.Oscillator.trigPolyCounterexampleH`, `Papers.arxiv_2201_09272.Oscillator.trigPolyCounterexampleH_nonresonant_three`, `Papers.arxiv_2201_09272.Oscillator.trigPolyCounterexampleH_nonresonant_one`, `Papers.arxiv_2201_09272.Oscillator.trigPolyCounterexampleH_no_pos_solution` | `HigherEigenvalues.lean` |
