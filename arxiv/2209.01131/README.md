# A Generalization of Iseki's Formula and the Transformation of $\theta_1(z, \tau)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Maher Me'meh and Ali Saraeb, *"A generalization of Iseki Formula and the transformation of $\theta_1(z, \tau)$"*, *Hardy-Ramanujan Journal* 45 (2022) 10912 (`arXiv:2209.01131v1`).

## Scope

All definitions, lemmas, and theorems in this formalization are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Generalized Iseki functional equation (Section 2, Theorem 1, Eqs. 2–12):** defines the four-variable series $\Lambda(\alpha, \beta, w, \theta)$ (`isekiGenLambda`) and Bernoulli correction $g_0(\alpha, \beta, w, \theta)$ (`isekiGenG0`), establishes absolute convergence and the Lambert-series expansion (Eq. 8), proves the Fourier partial-fraction identities (Eqs. 5–7), and proves Theorem 1 via Fourier uniqueness on the circle for $\mathrm{Re}(w) > 0$, $0 < \alpha < 1$, $\theta \in \mathbb{R}$, and $0 < \beta + \theta < 1$, together with its three-variable specialization at $\theta = 0$ and the $\beta = 0, \alpha \to 1^-$ boundary identity (Eq. 20).
- **Modular transformation law of $\theta_1(z, \tau)$ (Section 3, Theorem 2, Eqs. 1, 13–29):** defines Jacobi's first theta function $\theta_1(z, \tau)$ (`jacobiThetaOne`) via its triple product (Eq. 1) and modular multiplier $\epsilon_1(\gamma) = -i\,\epsilon(\gamma)^3$ (`thetaOneMultiplier`), proves the Dedekind $\eta$-product factorization (Eq. 15), periodicity and quasi-periodicity identities (Eqs. 27–29), and global entirety in $z \in \mathbb{C}$, deduces Theorem 2 on the strip $0 < z < 1/c$ ($c = \gamma_{1,0} > 0$) from Theorem 1, Eq. 20, and Dedekind's $\eta$-multiplier law (`ModularForm.eta_SL_smul_of_pos`), extends Theorem 2 to all $z \in \mathbb{C}$ by analytic continuation and to all $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ (accounting for the principal square-root branch cut when $c < 0$ and $\mathrm{Re}(c\tau + d) > 0$), and includes the direct endpoint derivations at $z = 0$ and $z = 1/c$ (Eqs. 26–29).

## Module Map

| Source Section / Equation | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Eqs. 3–8 | `Papers.arxiv_2209_01131.GeneralizedIsekiBasic` | `isekiGenLambda`, `isekiGenG0`, `isekiGenLambda_eq_lambert`, `fourier_partial_fraction`, `fourier_partial_fraction_neg`, `partial_fraction_kernel_decomp` |
| Section 2, Theorem 1 (Eqs. 2, 9–12), Eq. 20 | `Papers.arxiv_2209_01131.GeneralizedIseki` | `theorem_1`, `iseki_three_var_specialization`, `isekiGenLambda_boundary_eq_20`, `theorem_1_nonvacuous` |
| Introduction & Section 3, Eqs. 1, 15, 27–29 | `Papers.arxiv_2209_01131.ThetaTransformationBasic` | `jacobiThetaOne`, `thetaOneMultiplier`, `thetaOneMultiplier_of_pos`, `jacobiThetaOne_eq_eta_mul_tprod`, `jacobiThetaOne_add_two`, `jacobiThetaOne_add_tau`, `jacobiThetaOne_add_nat_mul_tau`, `jacobiThetaOne_two_mul_tau_add_inv_eq`, `differentiable_jacobiThetaOne`, `analyticOnNhd_jacobiThetaOne` |
| Section 3, Theorem 2 (Eqs. 13, 16–29) | `Papers.arxiv_2209_01131.ThetaTransformation` | `thetaOne_eq_of_pos_of_mem_Ioo`, `theorem_2_of_pos`, `theorem_2_of_nonneg`, `theorem_2`, `theorem_2_endpoint_zero`, `theorem_2_endpoint_inv_c`, `theorem_2_nonvacuous_S_I_half` |
| Umbrella export | `Papers.arxiv_2209_01131` | Re-exports all four paper modules above |

Shared background prerequisites used by these modules:
- `PaperLib.NumberTheory.ModularForms.IsekiFunctionalEquation` (classical three-variable Iseki functional equation, Apostol Ch. 3, Theorem 3.4)
- `PaperLib.NumberTheory.ModularForms.DedekindEtaMultiplier` (Dedekind $\eta$-multiplier $\epsilon(\gamma)$ and transformation law $\eta(\gamma \cdot \tau) = \epsilon(\gamma)(-i(c\tau+d))^{1/2}\eta(\tau)$)

## Source & Attribution

- **Title:** A generalization of Iseki Formula and the transformation of $\theta_1(z, \tau)$
- **Authors:** Maher Me'meh, Ali Saraeb
- **Publication:** *Hardy-Ramanujan Journal* 45 (2022) 10912, DOI: `10.46298/hrj.2023.10912`
- **Source Preprint:** [https://arxiv.org/abs/2209.01131](https://arxiv.org/abs/2209.01131) (`arXiv:2209.01131v1`)
- **Copyright Notice:** Copyright © 2022 the author(s), retained under the Creative Commons Attribution 4.0 International License.
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties:** Provided as-is without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification / Adaptation Notice:** The Lean 4 files in `Papers/arxiv-2209.01131/` (`Papers/arxiv-2209.01131.lean`, `GeneralizedIsekiBasic.lean`, `GeneralizedIseki.lean`, `ThetaTransformationBasic.lean`, `ThetaTransformation.lean`) and the accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint by translating its definitions, theorems, and proofs into Lean 4.
- **Non-Endorsement Notice:** No endorsement of this formalization by the original authors, journal, or publisher is implied.
