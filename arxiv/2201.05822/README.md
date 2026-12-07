# The functional equation for $\zeta$ (`arXiv:2201.05822v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Keith Ball, *The functional equation for $\zeta$* (`arXiv:2201.05822v1`, `2022-01-15`).

## Formalization Notes

Source: Keith Ball, *The functional equation for $\zeta$*, `arXiv:2201.05822v1` (`2022-01-15`, `main.tex`).

None.

## Source & Attribution

- **Title**: The functional equation for $\zeta$
- **Author**: Keith Ball (Mathematics Institute, University of Warwick)
- **Source**: `arXiv:2201.05822v1` ([https://arxiv.org/abs/2201.05822v1](https://arxiv.org/abs/2201.05822v1)), publication date `2022-01-15` (`main.tex`)
- **Copyright**: Copyright © 2022 Keith Ball (retained by the author under the license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is and without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2201_05822.lean`, `Papers/arxiv_2201_05822/*.lean`, and `README.md`) is an AI-generated adaptation translating and proving the preliminary lemma, contour construction, and functional equation theorem from `main.tex` in Lean 4.
- **Non-Endorsement**: No endorsement of this formalization by Keith Ball or the licensor is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or unproven conjectures.
- **Coverage**: Formalizes the full mathematical content of `main.tex`:
  - **Preliminary Lemma**: The Bose–Einstein Mellin representation $\Gamma(s)\zeta(s) = \int_0^\infty \frac{t^{s-1}}{e^t - 1}\,dt$ and integration by parts to $\Gamma(s)\zeta(s) = \frac{1}{4s} \int_0^\infty \frac{t^s}{\sinh^2(t/2)}\,dt$ for $\mathrm{Re}(s) > 1$ (`gamma_mul_zeta_eq_integral_of_one_lt_re`) and real $s > 1$ (`gamma_mul_zeta_eq_integral`).
  - **Ball's Contour Integral & Residue Evaluation**: The vertical-line integral $I(s) = \frac{1}{2\pi i} \int_{\mathrm{Re}(z) = 1/2} \frac{\pi^2 z^{1-s}}{\sin^2(\pi z)}\,dz$, entireness (`differentiable_ballIntegral`), vertical-line contour invariance on $(0, 1)$ (`ballIntegral_eq_vertical_line`), double-pole residues $(1 - s)/n^s$ at positive integers $n \ge 1$ (`residue_ballIntegrand_natCast`), and evaluation $I(s) = (s - 1)\zeta(s)$ for $\mathrm{Re}(s) > 1$ (`ballIntegral_eq_sub_one_mul_zeta_of_one_lt_re`).
  - **Analytic Continuation & Functional Equation**: Entire continuation of $(s - 1)\zeta(s)$ from $(1, \infty)$ to $\mathbb{C}$ matching $I(s)$ on $\mathbb{C} \setminus \{1\}$ with $I(1) = 1$ (`exists_entire_continuation_sub_one_mul_zeta`), shifting the contour to the imaginary axis for $\mathrm{Re}(s) < 0$ via dominated convergence (`ballIntegral_eq_functional_rhs_of_re_lt_zero`), analytic continuation of Riemann's functional equation to $\mathbb{C} \setminus \mathbb{N}$ (`riemannZeta_eq_functional`), removable-singularity limits (`tendsto_functional_rhs_eq_riemannZeta` for $s_0 \neq 1$, and `tendsto_sub_one_mul_functional_rhs` for all $s_0 \in \mathbb{C}$), and concrete values at $s = -1$ and negative even integers.
- **Formalization notes**: None (see `## Formalization Notes`).

## Section-to-Module Mapping

| Source Section | `main.tex` | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Umbrella export | Entire paper | `Papers.arxiv_2201_05822` | Re-exports `Lemma`, `BallIntegral`, `FunctionalEquation` |
| Preliminary Lemma (Bose–Einstein integral and integration by parts) | Lines 67–76 | `Papers.arxiv_2201_05822.Lemma` | `Papers.arxiv_2201_05822.integrableOn_cpow_div_sinh_half_sq`, `Papers.arxiv_2201_05822.gamma_mul_zeta_eq_integral_exp_sub_one`, `Papers.arxiv_2201_05822.gamma_mul_zeta_eq_integral_of_one_lt_re`, `Papers.arxiv_2201_05822.gamma_mul_zeta_eq_integral` |
| Theorem proof part 1 (contour integral, entireness, vertical strip invariance, and right half-plane residue evaluation) | Lines 85–92 | `Papers.arxiv_2201_05822.BallIntegral` | `Papers.arxiv_2201_05822.ballIntegrand`, `Papers.arxiv_2201_05822.ballIntegral`, `Papers.arxiv_2201_05822.ballIntegral_eq_half_pi_mul_integral_cosh`, `Papers.arxiv_2201_05822.integrable_ballIntegrand_vertical`, `Papers.arxiv_2201_05822.differentiable_ballIntegral`, `Papers.arxiv_2201_05822.analyticOnNhd_ballIntegral`, `Papers.arxiv_2201_05822.ballIntegral_eq_vertical_line`, `Papers.arxiv_2201_05822.residue_ballIntegrand_natCast`, `Papers.arxiv_2201_05822.ballIntegral_eq_sub_one_mul_zeta_of_one_lt_re` |
| Theorem statement and proof part 2 (entire continuation, imaginary-axis contour shift for $\mathrm{Re}(s) < 0$, functional equation, and removable singularities) | Lines 80–101 | `Papers.arxiv_2201_05822.FunctionalEquation` | `Papers.arxiv_2201_05822.ballIntegral_eq_sub_one_mul_zeta`, `Papers.arxiv_2201_05822.ballIntegral_one`, `Papers.arxiv_2201_05822.ballIntegral_zero`, `Papers.arxiv_2201_05822.exists_entire_continuation_sub_one_mul_zeta`, `Papers.arxiv_2201_05822.ballIntegral_eq_functional_rhs_of_re_lt_zero`, `Papers.arxiv_2201_05822.ballIntegral_eq_functional_rhs`, `Papers.arxiv_2201_05822.riemannZeta_eq_functional`, `Papers.arxiv_2201_05822.tendsto_functional_rhs_eq_riemannZeta`, `Papers.arxiv_2201_05822.tendsto_sub_one_mul_functional_rhs`, `Papers.arxiv_2201_05822.riemannZeta_neg_one_via_functional`, `Papers.arxiv_2201_05822.riemannZeta_neg_two_mul_nat_add_one_via_functional` |
