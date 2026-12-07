# Operator Inequalities via Accretive Transforms (`arXiv:2204.07618v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Operator inequalities via accretive transforms* by Ibrahim Halil Gümüş, Hamid Reza Moradi, and Mohammad Sababheh (`arXiv:2204.07618v2`, math.FA, 2022).

## Source & Attribution

- **Title**: *Operator inequalities via accretive transforms*
- **Author(s)**: Ibrahim Halil Gümüş, Hamid Reza Moradi, and Mohammad Sababheh
- **Copyright**: Copyright © 2022 Ibrahim Halil Gümüş, Hamid Reza Moradi, and Mohammad Sababheh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.07618 (`arXiv:2204.07618v2`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and `formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

For real parameters $0 < m < M$ and a bounded linear operator $A \in \mathcal{B}(\mathcal{H})$ on a complex Hilbert space $\mathcal{H}$, Dragomir's quadratic transform is
$$C_{M,m}(A) = (MI - A^*)(A - mI).$$
Writing $\mathfrak{R}A = \frac{1}{2}(A + A^*)$, $\mathfrak{I}A = \frac{1}{2\mathrm{i}}(A - A^*)$, and $|A| = (A^*A)^{1/2}$, an operator $X \in \mathcal{B}(\mathcal{H})$ is *accretive* if $\mathfrak{R}X \ge 0$ (equivalently $\mathrm{Re}\langle x, Xx\rangle \ge 0$ for all $x \in \mathcal{H}$, `ContinuousLinearMap.IsAccretive`), *dissipative* if $\mathfrak{I}X \ge 0$, and *accretive-dissipative* if both hold. Under accretivity assumptions on $C_{M,m}(A)$, $C_{M,m}(\mathrm{i}A^*)$, $C_{M,m}(A^{-1})$, or $C_{M,m}(|A|)$, the paper establishes inequalities comparing $|A|, |A^*|$ with $\mathfrak{R}A, \mathfrak{I}A$ via the square-root Kantorovich factor $\frac{M+m}{2\sqrt{Mm}}$, and derives numerical radius bounds for $\omega(A)$.

Every proposition, lemma, theorem, corollary, remark, and numerical example in `arXiv:2204.07618v2` is formalized on bounded operators `H →L[ℂ] H` over an arbitrary complete complex Hilbert space `H` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Four statement discrepancies in the source preprint are repaired in the main modules and accompanied by explicit machine-checked counterexamples on `WithLp 2 (ℂ × ℂ)` in [`Counterexamples.lean`](Papers/arxiv_2204_07618/Counterexamples.lean) (detailed under `## Formalization Notes` below).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Formalized Results |
| :--- | :--- | :--- |
| Root Umbrella | [`Papers/arxiv_2204_07618.lean`](Papers/arxiv_2204_07618/) | Re-exports all modules in `namespace Papers.arxiv_2204_07618` |
| Section 1 (Introduction) | [`Basic.lean`](Papers/arxiv_2204_07618/Basic.lean) | `accretiveTransform`, `isAccretive_iff_realPart_nonneg`, `IsDissipative`, `IsAccretiveDissipative`, identities `(1.5)` & `(2.3)`, Proposition 1.1(1)–(7) |
| Section 2 (Operator Inequalities, Part 1) | [`OperatorInequalities.lean`](Papers/arxiv_2204_07618/OperatorInequalities.lean) | Theorems 2.1–2.4 and repaired Corollary 2.1 |
| Section 2 (Operator Inequalities, Part 2) | [`ReverseOperatorInequalities.lean`](Papers/arxiv_2204_07618/ReverseOperatorInequalities.lean) | Lemmas 2.1–2.2, Corollary 2.2, Bhatia–Kittaneh inequality `(1.9)`, valid Remark 2.1 inequalities, Theorem 2.5, repaired Corollary 2.3 |
| Section 3 (Numerical Radius Inequalities) | [`NumericalRadius.lean`](Papers/arxiv_2204_07618/NumericalRadius.lean) | Remark 3.1 (`(3.3)`–`(3.4)` and $2 \times 2$ witness), Halmos's mixed Schwarz inequality, Theorems 3.1–3.3, Corollaries 3.1–3.2, Remarks 3.2–3.3, Example 3.1 |
| Counterexamples & Vacuity Check | [`Counterexamples.lean`](Papers/arxiv_2204_07618/Counterexamples.lean) | Counterexamples on `WithLp 2 (ℂ × ℂ)` for Corollaries 2.1, 2.3, 3.2, Theorem 3.3(ii), and Remark 2.1 (following Corollary 2.2, Eq. (2.4)), plus Theorem 2.2 vacuity check |

## Main Declarations

### Section 1 ([`Basic.lean`](Papers/arxiv_2204_07618/Basic.lean))

- `accretiveTransform`: $C_{M,m}(A) = (MI - A^*)(A - mI)$.
- `isAccretive_iff_realPart_nonneg`, `IsDissipative`, `IsAccretiveDissipative`: positivity predicates on $\mathcal{B}(\mathcal{H})$ bridged to `ContinuousLinearMap.IsAccretive`.
- `realPart_accretiveTransform_add_modulus_sq`, `smul_realPart_eq_realPart_accretiveTransform_add`: operator identities `(1.5)` and `(2.3)`.
- `accretiveTransform_adjoint_eq_adjoint_iff`, `accretiveTransform_eq_adjoint_iff`, `isAccretive_accretiveTransform_modulus_iff`, `realPart_accretiveTransform_le`, `realPart_accretiveTransform_I_smul_adjoint_le`, `isDissipative_accretiveTransform_iff`, `isAccretive_of_isAccretive_accretiveTransform`, `isAccretiveDissipative_of_isAccretiveDissipative_accretiveTransform`: Proposition 1.1(1)–(7).

### Section 2, Part 1 ([`OperatorInequalities.lean`](Papers/arxiv_2204_07618/OperatorInequalities.lean))

- `modulus_le_kantorovich_realPart`, `adjoint_modulus_le_kantorovich_imaginaryPart`, `modulus_inv_le_kantorovich_realPart_inv`: Theorem 2.1(i)–(iii).
- `norm_add_norm_add_abs_sub_le`: Theorem 2.2 (reverse triangle inequality via $2 \times 2$ off-diagonal block operators).
- `modulus_sub_realPart_le`, `adjoint_modulus_sub_imaginaryPart_le`, `modulus_inv_sub_realPart_inv_le`: repaired upper bounds of Corollary 2.1(i)–(iii).
- `convex_comb_adjoint_modulus_modulus_le`: Theorem 2.3.
- `modulus_sq_le_kantorovich_realPart_sq`, `adjoint_modulus_sq_le_kantorovich_imaginaryPart_sq`, `modulus_inv_sq_le_kantorovich_realPart_inv_sq`: Theorem 2.4(i)–(iii).

### Section 2, Part 2 ([`ReverseOperatorInequalities.lean`](Papers/arxiv_2204_07618/ReverseOperatorInequalities.lean))

- `le_smul_iff_norm_sqrt_comp_inv_sqrt_le`: Lemma 2.1.
- `modulus_anticommutator_realPart_inv_le`, `selfAdjoint_anticommutator_realPart_inv_le`, `modulus_anticommutator_imaginaryPart_inv_le`, `selfAdjoint_anticommutator_imaginaryPart_inv_le`: Corollary 2.2(i)–(ii).
- `bhatia_kittaneh_opNorm_comp_le`: Bhatia–Kittaneh inequality $\|AB\| \le \frac{1}{4}\|A+B\|^2$ for $A, B \ge 0$ (Eq. (2.4)).
- `remark_ned_bhakit_chain_one`, `remark_ned_bhakit_chain_two`, `remark_ned_bhakit_chain_three`: valid inequalities in Remark 2.1 (following Corollary 2.2).
- `sqrt_unitalPositiveMap_modulus_sq_le`: Lemma 2.2.
- `realPart_le_kantorovich_modulus`, `imaginaryPart_le_kantorovich_adjoint_modulus`, `realPart_inv_le_kantorovich_modulus_inv`: Theorem 2.5(i)–(iii).
- `realPart_sub_modulus_le`, `imaginaryPart_sub_adjoint_modulus_le`: repaired Corollary 2.3(i)–(ii).

### Section 3 ([`NumericalRadius.lean`](Papers/arxiv_2204_07618/NumericalRadius.lean))

- `opNorm_le_kantorovich_opNorm_realPart`, `opNorm_sub_opNorm_realPart_le`, `numericalRadius_le_kantorovich_opNorm_realPart`, `numericalRadius_sub_opNorm_realPart_le`, `opNorm_le_kantorovich_numericalRadius`, `opNorm_sub_numericalRadius_le`, `remark_3_1_ratio_gt_half`, `remark_3_1_improvement`: Remark 3.1.
- `norm_inner_apply_self_le_sqrt_modulus`, `numericalRadius_le_kantorovich_sqrt_realPart_imaginaryPart`: Halmos's mixed Schwarz inequality and Theorem 3.1.
- `kantorovich_norm_modulus_sq_add_le_numericalRadius_sq`, `remark_3_2_improvement_iff`, `remark_3_2_improvement_iff_ratio`, `remark_3_2_func_properties`: Theorem 3.2 and Remark 3.2.
- `numericalRadius_comp_le`, `remark_3_3_improvement_iff`: Corollary 3.1 and Remark 3.3.
- `numericalRadius_comp_sub_comp_adjoint_le`, `numericalRadius_sub_comp_adjoint_le`, `numericalRadius_add_comp_adjoint_le`, `example_3_1_improvement`, `numericalRadius_comp_add_half_abs_diff_le`: Fong–Holbrook inequality, Theorem 3.3(i)–(ii), Example 3.1, and Corollary 3.2.

### Counterexamples & Vacuity Check ([`Counterexamples.lean`](Papers/arxiv_2204_07618/Counterexamples.lean))

- `erratum_cor_2_1_part_i_counterexample`, `erratum_cor_2_1_part_ii_counterexample`, `erratum_cor_2_1_part_iii_counterexample`: counterexamples to the left-hand `0 ≤` bound in Corollary 2.1(i)–(iii).
- `erratum_remark_ned_bhakit_counterexample`: counterexample to the middle norm comparison in Remark 2.1 (following Corollary 2.2, Eq. (2.4)).
- `erratum_cor_2_3_part_i_counterexample`, `erratum_cor_2_3_part_ii_counterexample`: counterexamples to the printed `(M - m)^2` numerator in Corollary 2.3(i)–(ii).
- `erratum_thm_3_3_part_ii_and_cor_3_2_counterexample`: counterexample to the printed `B^* A` factor in Theorem 3.3(ii) and Corollary 3.2.
- `not_isAccretive_accretiveTransform_offDiag`: vacuity check for the off-diagonal block hypothesis of Theorem 2.2 under `0 < m, M` on nontrivial Hilbert spaces.

## Formalization Notes

This section records four mathematical statement discrepancies in the compiled LaTeX source `main.tex` (`arXiv:2204.07618v2`), together with machine-checked counterexamples in [`Counterexamples.lean`](Papers/arxiv_2204_07618/Counterexamples.lean), repaired theorems in [`OperatorInequalities.lean`](Papers/arxiv_2204_07618/OperatorInequalities.lean), [`ReverseOperatorInequalities.lean`](Papers/arxiv_2204_07618/ReverseOperatorInequalities.lean), and [`NumericalRadius.lean`](Papers/arxiv_2204_07618/NumericalRadius.lean), and notes on standing hypotheses and arithmetic displays.

### 1. Left-Hand Lower Bound `0 ≤` in Corollary 2.1(i)–(iii)

- **Source location**: `main.tex`, Section 2, Corollary 2.1 (lines 187–199, `arXiv:2204.07618v2`).
- **Printed statement**: Under $0 < m < M$ and accretivity of $C_{M,m}(A)$ (respectively $C_{M,m}(\mathrm{i}A^*)$ and $C_{M,m}(A^{-1})$), the corollary states
  $$0 \le |A| - \mathfrak{R}A \le \frac{(\sqrt{M}-\sqrt{m})^2}{M+m}\|A\|I,$$
  with analogous double inequalities for $|A^*| - \mathfrak{I}A$ and $|A^{-1}| - \mathfrak{R}(A^{-1})$.
- **Discrepancy**: While the right-hand upper bound holds as proved in the text, the left-hand Loewner lower bound $0 \le |A| - \mathfrak{R}A$ (i.e. $\mathfrak{R}A \le |A|$) does not hold in general for non-normal operators.
- **Counterexample**: On $\mathcal{H} = \mathbb{C}^2$ (`WithLp 2 (ℂ × ℂ)`), take
  $$A = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}, \qquad m = \frac{1}{5}, \qquad M = 3.$$
  Then $0 < m < M$, $A$ is invertible, and $\mathfrak{R}C_{3, 1/5}(A) = \begin{bmatrix} 8/5 & 3/5 \\ 3/5 & 3/5 \end{bmatrix} > 0$, so $C_{3, 1/5}(A)$ is strictly accretive. However, $|A| = \frac{1}{\sqrt{5}}\begin{bmatrix} 2 & 1 \\ 1 & 3 \end{bmatrix}$ and $\mathfrak{R}A = \begin{bmatrix} 1 & 1/2 \\ 1/2 & 1 \end{bmatrix}$, so on $e_1 = (1, 0)$ we obtain
  $$\langle (|A| - \mathfrak{R}A)e_1, e_1 \rangle = \frac{2}{\sqrt{5}} - 1 < 0.$$
  Setting $B = \mathrm{i}A^*$ and $D = A^{-1}$ refutes the corresponding left-hand bounds in parts (ii) and (iii).
- **Lean formalization**:
  - Counterexamples: `erratum_cor_2_1_part_i_counterexample`, `erratum_cor_2_1_part_ii_counterexample`, `erratum_cor_2_1_part_iii_counterexample` in [`Counterexamples.lean`](Papers/arxiv_2204_07618/Counterexamples.lean).
  - Repaired theorems: `modulus_sub_realPart_le`, `adjoint_modulus_sub_imaginaryPart_le`, `modulus_inv_sub_realPart_inv_le` in [`OperatorInequalities.lean`](Papers/arxiv_2204_07618/OperatorInequalities.lean).

### 2. Middle Norm Comparison in Remark 2.1 (Following Corollary 2.2, Eq. (2.4))

- **Source location**: `main.tex`, Section 2, Remark 2.1 (following Corollary 2.2, Eq. (2.4), lines 315–338, `arXiv:2204.07618v2`).
- **Printed statement**: Following Corollary 2.2, Remark 2.1 invokes the Bhatia–Kittaneh inequality (Eq. (2.4)) $\|XY\| \le \frac{1}{4}\|X+Y\|^2$ (for positive $X, Y \ge 0$) with $X = |A|(\mathfrak{R}A)^{-1}$ and $Y = (\mathfrak{R}A)^{-1}|A|$ to write
  $$4|A|(\mathfrak{R}A)^{-2}|A| \le 4\big\||A|(\mathfrak{R}A)^{-2}|A|\big\| I \le \big\||A|(\mathfrak{R}A)^{-1} + (\mathfrak{R}A)^{-1}|A|\big\|^2 I \le \left(\frac{M+m}{\sqrt{Mm}}\right)^2 I,$$
  and deduces intermediate bounds involving $\big\|\frac{|A|(\mathfrak{R}A)^{-1} + (\mathfrak{R}A)^{-1}|A|}{2}\big\|^2 |A|^{-2}$ and $\big\|\frac{|A|(\mathfrak{R}A)^{-1} + (\mathfrak{R}A)^{-1}|A|}{2}\big\|^{-2} |A|^2$.
- **Discrepancy**: Although $XY = |A|(\mathfrak{R}A)^{-2}|A|$ and $\big\||A|(\mathfrak{R}A)^{-2}|A|\big\| = \big\||A|(\mathfrak{R}A)^{-1}\big\|^2$, the product $X = |A|(\mathfrak{R}A)^{-1}$ is not self-adjoint or positive unless $|A|$ and $\mathfrak{R}A$ commute, so Bhatia–Kittaneh's inequality does not apply to $(X, Y)$. The outer bounds against $\big(\frac{M+m}{\sqrt{Mm}}\big)^2$ and $\big(\frac{2\sqrt{Mm}}{M+m}\big)^2$ remain valid (and still strictly improve Theorem 2.4(i)), whereas the middle comparison against $\big\||A|(\mathfrak{R}A)^{-1} + (\mathfrak{R}A)^{-1}|A|\big\|^2$ fails in general.
- **Counterexample**: On $\mathcal{H} = \mathbb{C}^2$ (`WithLp 2 (ℂ × ℂ)`), take
  $$A = \begin{bmatrix} 1 & -4 \\ 4 & 5 \end{bmatrix}, \qquad m = \frac{1}{4}, \qquad M = 100.$$
  Then $A$ and $\mathfrak{R}A = \mathrm{diag}(1, 5)$ are invertible, $C_{100, 1/4}(A)$ is strictly accretive, and $|A| = \frac{1}{5}\begin{bmatrix} 19 & 8 \\ 8 & 31 \end{bmatrix}$. Direct computation gives
  $$4\big\||A|(\mathfrak{R}A)^{-2}|A|\big\| = \frac{1764}{25} = \frac{44100}{625} > \frac{42436}{625} = \left(\frac{206}{25}\right)^2 = \big\||A|(\mathfrak{R}A)^{-1} + (\mathfrak{R}A)^{-1}|A|\big\|^2,$$
  and evaluating at $e_1 = (1, 0)$ also refutes the corresponding middle Loewner inequalities for $(\mathfrak{R}A)^{-2}$ and $(\mathfrak{R}A)^2$.
- **Lean formalization**:
  - Counterexample: `erratum_remark_ned_bhakit_counterexample` in [`Counterexamples.lean`](Papers/arxiv_2204_07618/Counterexamples.lean).
  - Valid inequalities: `bhatia_kittaneh_opNorm_comp_le`, `remark_ned_bhakit_chain_one`, `remark_ned_bhakit_chain_two`, `remark_ned_bhakit_chain_three` in [`ReverseOperatorInequalities.lean`](Papers/arxiv_2204_07618/ReverseOperatorInequalities.lean).

### 3. Numerator `(M - m)^2` Instead of `(√M - √m)^2` in Corollary 2.3(i)–(ii)

- **Source location**: `main.tex`, Section 2, Corollary 2.3 (lines 384–395, `arXiv:2204.07618v2`).
- **Printed statement**: Under $0 < m < M$ and accretivity of $C_{M,m}(|A|)$ (respectively $C_{M,m}(|\mathrm{i}A^*|)$), the corollary states
  $$\mathfrak{R}A - |A| \le \frac{(M - m)^2}{2\sqrt{Mm}}\|A\|I \quad \text{and} \quad \mathfrak{I}A - |A^*| \le \frac{(M - m)^2}{2\sqrt{Mm}}\|A\|I.$$
- **Discrepancy**: Subtracting $|A|$ from Theorem 2.5(i) ($\mathfrak{R}A \le \frac{M+m}{2\sqrt{Mm}}|A|$) yields the coefficient
  $$\frac{M + m}{2\sqrt{Mm}} - 1 = \frac{(\sqrt{M} - \sqrt{m})^2}{2\sqrt{Mm}},$$
  whose numerator is $(\sqrt{M} - \sqrt{m})^2$ rather than $(M - m)^2$. Since $M - m = (\sqrt{M} - \sqrt{m})(\sqrt{M} + \sqrt{m})$, the printed numerator $(M - m)^2$ is strictly smaller than $(\sqrt{M} - \sqrt{m})^2$ whenever $\sqrt{M} + \sqrt{m} < 1$.
- **Counterexample**: On $\mathcal{H} = \mathbb{C}^2$ (`WithLp 2 (ℂ × ℂ)`), take
  $$A = \begin{bmatrix} 0 & 4/100 \\ 1/100 & 0 \end{bmatrix}, \qquad m = \frac{1}{100}, \qquad M = \frac{4}{100}.$$
  Then $|A| = \mathrm{diag}(1/100, 4/100)$ satisfies $mI \le |A| \le MI$, so $C_{M,m}(|A|)$ is accretive and $\|A\| = \frac{4}{100}$. Evaluating at $x = (2, 1)$ ($\|x\|^2 = 5$) gives
  $$\langle (\mathfrak{R}A - |A|)x, x \rangle = \frac{2}{100} > \frac{9}{2000} = \frac{(M - m)^2}{2\sqrt{Mm}}\|A\|\|x\|^2.$$
  Setting $B = \mathrm{i}A^*$ gives the corresponding counterexample for part (ii).
- **Lean formalization**:
  - Counterexamples: `erratum_cor_2_3_part_i_counterexample`, `erratum_cor_2_3_part_ii_counterexample` in [`Counterexamples.lean`](Papers/arxiv_2204_07618/Counterexamples.lean).
  - Repaired theorems: `realPart_sub_modulus_le`, `imaginaryPart_sub_adjoint_modulus_le` in [`ReverseOperatorInequalities.lean`](Papers/arxiv_2204_07618/ReverseOperatorInequalities.lean).

### 4. Factor `B^* A` Instead of `B A^*` in Theorem 3.3(ii) and Corollary 3.2

- **Source location**: `main.tex`, Section 3, Theorem 3.3(ii) (lines 509–511) and Corollary 3.2 (lines 545–562, `arXiv:2204.07618v2`).
- **Printed statement**:
  - Theorem 3.3(ii): If $C_{M,m}(\mathrm{i}A)$ is accretive, then $\omega(AB + B^*A) \le (M - m)\omega(B)$.
  - Corollary 3.2: If $C_{M,m}(A)$ and $C_{M,m}(\mathrm{i}A)$ are accretive, then
    $$\omega(AB) + \frac{1}{2}\big|\omega(AB + B^*A) - \omega(AB - B^*A)\big| \le (M - m)\omega(B).$$
- **Discrepancy**: Substituting $\mathrm{i}A$ for $A$ in Theorem 3.3(i) ($\omega(AB - BA^*) \le (M - m)\omega(B)$) yields
  $$(\mathrm{i}A)B - B(\mathrm{i}A)^* = \mathrm{i}(AB + BA^*),$$
  which has $BA^*$ rather than $B^*A$. Similarly, the proof of Corollary 3.2 relies on $2AB = (AB + BA^*) + (AB - BA^*)$ together with the upper bound $(M - m)\omega(B)$ on both $\omega(AB + BA^*)$ and $\omega(AB - BA^*)$. With $B^*A$ as printed, both inequalities fail even when $A$ and $B$ are scalar multiples of the identity.
- **Counterexample**: On $\mathcal{H} = \mathbb{C}^2$ (`WithLp 2 (ℂ × ℂ)`), take
  $$A = (5 - 5\mathrm{i})I, \qquad B = I, \qquad m = \frac{3}{2}, \qquad M = \frac{25}{2}.$$
  Then $0 < m < M$, $M - m = 11$, $\omega(B) = 1$, and $\mathfrak{R}C_{M,m}(A) = \mathfrak{R}C_{M,m}(\mathrm{i}A) = \frac{5}{4}I > 0$, so both $C_{M,m}(A)$ and $C_{M,m}(\mathrm{i}A)$ are strictly accretive. However, $AB + B^*A = (10 - 10\mathrm{i})I$ and $AB - B^*A = 0$, giving
  $$\omega(AB + B^*A) = 10\sqrt{2} > 11 = (M - m)\omega(B)$$
  and
  $$\omega(AB) + \frac{1}{2}\big|\omega(AB + B^*A) - \omega(AB - B^*A)\big| = 5\sqrt{2} + 5\sqrt{2} = 10\sqrt{2} > 11 = (M - m)\omega(B).$$
- **Lean formalization**:
  - Counterexample: `erratum_thm_3_3_part_ii_and_cor_3_2_counterexample` in [`Counterexamples.lean`](Papers/arxiv_2204_07618/Counterexamples.lean).
  - Repaired theorems: `numericalRadius_add_comp_adjoint_le` and `numericalRadius_comp_add_half_abs_diff_le` in [`NumericalRadius.lean`](Papers/arxiv_2204_07618/NumericalRadius.lean).

### 5. Standing Hypotheses and Arithmetic Displays

- **Standing positivity hypotheses in Proposition 1.1(6)–(7)**: In Section 1 (`main.tex` line 52), $C_{M,m}$ is introduced with predefined real parameters $M > m > 0$ (and Section 2, line 121, reiterates that $m, M > 0$), whereas Proposition 1.1 (`main.tex` line 63) writes only "Let $m < M$ be given real numbers." Parts (1)–(5) of Proposition 1.1 require only $m < M$ (and parts (1) and (4) hold for all $m, M \in \mathbb{R}$), while parts (6)–(7) require $m \ge 0$ (as $C_{-1,-2}(-3I/2) = \frac{1}{4}I \ge 0$ while $\mathfrak{R}(-3I/2) < 0$). In [`Basic.lean`](Papers/arxiv_2204_07618/Basic.lean), parts (6)–(7) (`isAccretive_of_isAccretive_accretiveTransform` and `isAccretiveDissipative_of_isAccretiveDissipative_accretiveTransform`) are formalized under `0 ≤ m` and `m < M`.
- **Accretivity of off-diagonal block operators in Theorem 2.2**: In Theorem 2.2 (`main.tex` lines 155–162, `norm_add_norm_add_abs_sub_le` in [`OperatorInequalities.lean`](Papers/arxiv_2204_07618/OperatorInequalities.lean)), the implication holds universally via the paper's block-norm argument, while under the standing condition $m, M > 0$ the hypothesis that $C_{M,m}\big(\begin{bmatrix} 0 & S \\ T^* & 0 \end{bmatrix}\big)$ is accretive cannot be satisfied on any nontrivial Hilbert space $\mathcal{H}$: evaluating at $(x, 0)$ with $x \ne 0$ gives $\mathrm{Re}\langle (x, 0), C_{M,m}(A)(x, 0)\rangle = -Mm\|x\|^2 - \|T^*x\|^2 < 0$ (`not_isAccretive_accretiveTransform_offDiag` in [`Counterexamples.lean`](Papers/arxiv_2204_07618/Counterexamples.lean)).
- **Numerical displays in Remark 3.1 and Example 3.1**: In Remark 3.1 (`main.tex` line 437), for $A = \begin{bmatrix} 5 - 4\mathrm{i} & 2\mathrm{i} \\ 1 + \mathrm{i} & 6 \end{bmatrix}$, $m = 4$, $M = 50$, the matrix displayed for $\mathfrak{R}C_{50,4}(A)$ is $2\mathfrak{R}C_{50,4}(A) = C_{50,4}(A) + C_{50,4}(A)^* = \begin{bmatrix} 54 & 58 + 46\mathrm{i} \\ 58 - 46\mathrm{i} & 168 \end{bmatrix}$ (with a typographical `54 + 46i` in the `(1,2)` entry), which is strictly positive definite (`remark_3_1_improvement` in [`NumericalRadius.lean`](Papers/arxiv_2204_07618/NumericalRadius.lean)). Similarly, in Example 3.1 (`main.tex` lines 533–536), for $A = \begin{bmatrix} 2 & 0 \\ -1 & 4 \end{bmatrix}$, $M = 8$, $m = \frac{1}{100}$, the exact real part is $\mathfrak{R}C_{8, 1/100}(A) = \begin{bmatrix} 547/50 & -1/200 \\ -1/200 & 399/25 \end{bmatrix} > 0$, confirming strict positive definiteness and the improvement $M - m < 2\|A\|$ (`example_3_1_improvement` in [`NumericalRadius.lean`](Papers/arxiv_2204_07618/NumericalRadius.lean)).
