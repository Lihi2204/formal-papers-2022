# Transformation Laws of Jacobi Theta Functions (`arXiv:2207.12806`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Maher Me'meh and Ali Saraeb, *A New Proof for The Transformation Laws Of Jacobi Theta Functions* (`arXiv:2207.12806`).

## Formalization Notes

Reference source: Maher Me'meh and Ali Saraeb, *A New Proof for The Transformation Laws Of Jacobi Theta Functions*, `arXiv:2207.12806` (`OnTheTransformationLawOfThetaFunctions.tex`).

Both **Theorem 1**, **Theorem 2** (for all three functions $\theta_2, \theta_3, \theta_4$), and **Lemmas 1, 2, and 5** hold verbatim under the stated hypotheses (`0 < c`, with `A ∈ SL(2, ℤ)` in Theorem 1 and `A ∈ Γ(2)` in Theorem 2). Two intermediate lemmas in Section 3 contain statement discrepancies relative to their proofs and usage; both are documented below together with compiling counterexamples and proved repairs.

### 1. Lemma 3 (`OnTheTransformationLawOfThetaFunctions.tex`, line 228)

- **Printed statement**: $\epsilon_1(A T^m) = \epsilon(A) e^{\pi i m / 2}$.
- **Note**:
  1. The right-hand multiplier writes $\epsilon(A)$ (the Dedekind eta multiplier, `etaEpsilon`) rather than the $\theta_3$ multiplier $\epsilon_1(A) = e^{-3\pi i / 4} \exp\bigl(3\pi i ((a+d)/(12c) - s(d,c))\bigr)$ defined on line 213 (`theta3Multiplier`).
  2. The matrix shift writes $A T^m$ instead of $A T^{2m}$ (note that $T^m \notin \Gamma(2)$ for odd $m$, and the proof on lines 229–232 explicitly computes with $A T^{2m}$ and $\epsilon_1$).
- **Amended statement (`Multipliers.lean`)**: `theta3Multiplier_mul_T_two_mul`:
  $$\text{theta3Multiplier}(A \cdot T^{2m}) = \text{theta3Multiplier}(A)\, e^{\pi i m / 2} \qquad (0 < A_{1,0},\; m \in \mathbb{Z}).$$
- **Compiling counterexample (`Multipliers.lean`)**: `lemma3_literal_counterexample`, evaluated at $A = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix} \in \Gamma(2)$ (`ModularGroup.lowerShearTwo`, where $0 < A_{1,0} = 2$), shows:
  - for $m = 1$, $\text{theta3Multiplier}(A T^1) \neq \text{etaEpsilon}(A)\, e^{\pi i / 2}$ and $\text{theta3Multiplier}(A T^1) \neq \text{theta3Multiplier}(A)\, e^{\pi i / 2}$;
  - for $m = 0$, $\text{theta3Multiplier}(A T^0) \neq \text{etaEpsilon}(A)$.

### 2. Lemma 4 (`OnTheTransformationLawOfThetaFunctions.tex`, lines 235–260)

- **Printed statement**:
  $$\epsilon_1(A S) = \begin{cases} \epsilon(A) e^{-\pi i / 2} & \text{if } c + 2d > 0, \\ \epsilon(A) & \text{if } c + 2d < 0, \end{cases}$$
  where $S = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}$ (`ModularGroup.lowerShearTwo`) and in the $c + 2d < 0$ branch the proof (lines 257–259) replaces $A S$ by $-(A S) = \begin{pmatrix} -a - 2b & -b \\ -c - 2d & -d \end{pmatrix}$ so that the lower-left entry remains positive.
- **Discrepancies**:
  1. Both right-hand branches write $\epsilon(A)$ instead of the $\theta_3$ multiplier $\epsilon_1(A)$ (`theta3Multiplier A`).
  2. In the $c + 2d < 0$ branch (with the sign-normalized matrix $-(A S_2)$ whose lower-left entry is $-(c + 2d) > 0$), the multiplier picks up a factor of $-1$: the true identity is $\epsilon_1(-(A S_2)) = -\epsilon_1(A)$ rather than $+\epsilon_1(A)$. Tracing the two applications of Dedekind reciprocity with negative entries shows that the constant shift changes from $-1/6$ (giving $3\pi i (-1/6) = -\pi i / 2$) to $+1/3$ (giving $3\pi i (1/3) = +\pi i$, hence $e^{\pi i} = -1$).
- **Amended statements (`Multipliers.lean`)**:
  - `theta3Multiplier_mul_lowerShearTwo_of_pos`: for $0 < A_{1,0}$ and $0 < A_{1,0} + 2 A_{1,1}$,
    `theta3Multiplier (A * lowerShearTwo) = theta3Multiplier A * exp (-π i / 2)`.
  - `theta3Multiplier_mul_neg_lowerShearTwo_of_neg`: for $0 < A_{1,0}$ and $A_{1,0} + 2 A_{1,1} < 0$,
    `theta3Multiplier (-(A * lowerShearTwo)) = -theta3Multiplier A`.
- **Compiling counterexample (`Multipliers.lean`)**: `lemma4_counterexample`, using $A = \begin{pmatrix} 1 & -2 \\ 2 & -3 \end{pmatrix} \in \Gamma(2)$ (`lemma4CounterexampleMatrix`), verifies $A \in \Gamma(2)$, $0 < A_{1,0} = 2$, $A_{1,0} + 2 A_{1,1} = -4 < 0$, `theta3Multiplier A = -1`, and `theta3Multiplier (-(A * lowerShearTwo)) = 1`, yielding both `theta3Multiplier (-(A * lowerShearTwo)) ≠ theta3Multiplier A` and `theta3Multiplier (-(A * lowerShearTwo)) ≠ etaEpsilon A`.
- **Interaction with Theorem 2**: Theorem 2 itself remains valid verbatim. In the $c + 2d < 0$ branch of its proof (lines 329–332), the principal branch cut gives $\left(-\frac{-(c+2d)\tau - d}{2\tau + 1}\right)^{1/2} (2\tau + 1)^{1/2} = i \bigl(-(c+2d)\tau - d\bigr)^{1/2}$, the corrected Lemma 4 contributes $-1$, and the phase shift satisfies $\alpha(-(A S_2)) = -i\,\alpha(A)$, with product $(+i)(-1)(-i) = +1$.

### Minor Typographical Notes in Proofs

The following minor typographical slips appear in displayed equations inside proofs and do not affect any theorem or lemma statement:

- Line 65: `(check [1-X])` placeholder citation.
- Line 90: writes $\epsilon(A T^m)$ on the left-hand side of the display for $\epsilon_1(A T^m)$.
- Lines 167–168: omits the exponent `^{1/2}` on $(-i(d\tau - c))$ and writes $\epsilon(AS)$ for $\epsilon_1(AS)$.
- Line 253: prints `=` instead of `+` between $\frac{c}{12d}$ and $\frac{d}{12c}$ in the Dedekind reciprocity formula.
- Line 300: prints $\epsilon_1(AS)$ for $\epsilon_1(A T^{2m})$.
- Line 329: prints $c + 2 < d$ for $c + 2d < 0$.

## Source & Attribution

- **Title**: *A New Proof For The Transformation Laws of Theta Functions*
- **Author(s)**: Maher Me'meh, Ali Saraeb
- **Copyright**: Copyright © 2022 Maher Me'meh, Ali Saraeb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.12806 (`arXiv:2207.12806v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate identities, lemmas, theorems, and counterexamples are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no external axiomatized theorems.

Both **Theorem 1** ($\theta_1$ under $\mathrm{SL}_2(\mathbb{Z})$ with $c > 0$) and **Theorem 2** ($\theta_2, \theta_3, \theta_4$ under $\Gamma(2)$ with $c > 0$), together with **Lemmas 1, 2, and 5**, are formalized verbatim as stated. The literal printed statements of **Lemma 3** and **Lemma 4** contain statement discrepancies (see `## Formalization Notes`); their amended statements are proved and accompanied by explicit compiling counterexamples on $\Gamma(2)$ matrices.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2207_12806.lean](Papers/arxiv_2207_12806/) | Umbrella module re-exporting all submodules |
| [ThetaFunctions.lean](Papers/arxiv_2207_12806/ThetaFunctions.lean) | Definitions of `theta1`, `theta2`, `theta3` (`jacobiTheta₂`), `theta4`; half-period shifts; summability; sine series; eqs. `(1)`, `(2)`, `(*)`; lattice quasi-periodicity |
| [Multipliers.lean](Papers/arxiv_2207_12806/Multipliers.lean) | Dedekind sum formula bridge `dedekindSum_eq_sum_Ico`; multipliers `etaEpsilon`, `theta1Multiplier`, `theta3Multiplier`; piecewise Jacobi-symbol formulas; Lemmas 1–4; counterexamples to literal Lemmas 3 & 4 |
| [Theta1Transformation.lean](Papers/arxiv_2207_12806/Theta1Transformation.lean) | Gordon propagation lemmas (eqs. `(4)`–`(7)`) and **Theorem 1** (`theta1_SL_smul`, `theta1_SL_smul_eq_div`, `theta1_SL_smul_of_odd_c`, `theta1_SL_smul_of_odd_d`) |
| [Theta3Transformation.lean](Papers/arxiv_2207_12806/Theta3Transformation.lean) | **Lemma 5** (`theta3_lowerShearTwo`, `theta3_lowerShearTwo_eq`), base `-lowerShearTwo⁻¹` law, `theta3Alpha`, and **Theorem 2** for $\theta_3$ (`theta3_gamma2_smul`, `theta3_gamma2_smul_eq_div`) |
| [Theta24Transformation.lean](Papers/arxiv_2207_12806/Theta24Transformation.lean) | `theta2Alpha`, `theta4Alpha`, **Theorem 2** for $\theta_2$ and $\theta_4$, unified `theorem2_gamma2_smul` / `theorem2_gamma2_smul_eq_div`, and non-vacuity specializations |

## Source Correspondence

| Source item (`OnTheTransformationLawOfThetaFunctions.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1: $\theta_1, \theta_2, \theta_3, \theta_4$ definitions (L26–29) | `theta1`, `theta2`, `theta3`, `theta4`, `theta4_eq_shift_theta3`, `theta2_eq_shift_theta3`, `theta1_eq_shift_theta3` |
| Section 2: eqs. `(1)`, `(2)` (L49–50) | `theta1_add_right_int`, `theta1_inv_tau` |
| Section 2: sine series & oddness of $\theta_1$ (L183–185) | `theta1_eq_two_mul_tsum_sin`, `theta1_neg_left`, `theta1_zero` |
| Section 2: **Theorem 1** & Dedekind sum definition (L57–74) | `dedekindSum_eq_sum_Ico`, `etaEpsilon`, `theta1Multiplier`, `theta1Multiplier_eq_odd_c`, `theta1Multiplier_eq_odd_d`, `theta1_SL_smul`, `theta1_SL_smul_eq_div`, `theta1_SL_smul_of_odd_c`, `theta1_SL_smul_of_odd_d` |
| Section 2: **Lemma 1** (L78–93) | `theta1Multiplier_mul_T_zpow` |
| Section 2: **Lemma 2** (L96–133) | `theta1Multiplier_mul_S_of_d_pos`, `theta1Multiplier_mul_neg_S_of_d_neg` |
| Section 3: **Theorem 2** for $\theta_2, \theta_3, \theta_4$ (L201–213) | `theta3Multiplier`, `theta2Alpha`, `theta3Alpha`, `theta4Alpha`, `theta2_gamma2_smul`, `theta3_gamma2_smul`, `theta4_gamma2_smul`, `theorem2_gamma2_smul`, `theorem2_gamma2_smul_eq_div` |
| Section 3: **Lemma 3** (L228–232; repaired) | `theta3Multiplier_mul_T_two_mul`, `lemma3_literal_counterexample` |
| Section 3: **Lemma 4** (L235–260; repaired) | `theta3Multiplier_mul_lowerShearTwo_of_pos`, `theta3Multiplier_mul_neg_lowerShearTwo_of_neg`, `lemma4_counterexample` |
| Section 3: **Lemma 5** & eq. `(*)` (L263–276) | `theta3_inv_tau`, `theta3_lowerShearTwo`, `theta3_lowerShearTwo_eq` |
| Section 3: quasi-periodicity of $\theta_3$ (L270, L284) | `theta3_neg_left`, `theta3_add_right_two`, `theta3_add_right_two_mul`, `theta3_add_left_one`, `theta3_add_left_int_tau_add_int` |
