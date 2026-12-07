# Adequacy of Nonsingular Matrices over Commutative Principal Ideal Domains

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of V. Bovdi and V. Shchedryk, *Adequacy of nonsingular matrices over commutative principal ideal domains*.

## Source & Attribution

- **Title**: *Adequacy of nonsingular matrices over commutative principal ideal domains*
- **Author(s)**: V. Bovdi, V. Shchedryk
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2209.01408 (`arXiv:2209.01408v2`); arXiv math.RA (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results in this formalization are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero unproven conjecture hypotheses. Every definition, equation, fact, lemma, theorem, and worked example in `arXiv:2209.01408v2` is formalized across six modules inside `namespace Papers.arxiv_2209_01408`:

- **`Papers/arxiv_2209_01408/Adequacy.lean`**: Strong associates (`IsStrongAssociate`), principal left and right ideals (`leftIdeal`, `rightIdeal`), Helmer's adequacy for commutative Bézout rings and principal ideal domains (`IsRelativelyPrimePart`, `IsHelmerAdequatePart`, `IsHelmerAdequateRing`, `isHelmerAdequateRing_of_isPrincipalIdealRing`, uniqueness up to strong associates), Bovdi–Shchedryk left/right/two-sided adequacy on noncommutative rings (`IsLeftAdequateDecomp`, `IsLeftAdequatePart`, `IsLeftAdequateTo`, `IsRightAdequateDecomp`, `IsRightAdequatePart`, `IsRightAdequateTo`, `IsLeftAdequateSet`, `IsRightAdequateSet`, `IsAdequateSet` with nonzero-target quantification matching `main.tex`), `MulOpposite` and matrix-transpose duality, coincidence with Helmer's definition on commutative Bézout rings and PIDs, Gatalevych left adequacy (`IsGatalevychLeftAdequateDecomp`, `IsGatalevychLeftAdequateTo`), and boundary counterexamples on $\mathbb{Z}$ and $\mathbb{Z}^{2 \times 2}$.
- **`Papers/arxiv_2209_01408/SmithNormalForm.lean`**: Normalized associate representatives $R^*$ (`nonAssocSet`), rectangular and $2 \times 2$ Smith forms and Smith normal forms (`IsSmithForm`, `IsSmithNormalForm`, `IsElementaryDivisorRing`, `isBezout_of_isElementaryDivisorRing`, `exists_smithNormalForm_of_isElementaryDivisorRing`, `exists_isSmithTransform_of_isElementaryDivisorRing`, `isElementaryDivisorRing_of_isPrincipalIdealRing`), canonical transforming matrices $A = P_A^{-1} \mathrm{diag}(\alpha_1, \alpha_2) Q_A^{-1}$ (`IsSmithTransform`, `snfPair`, `snfMatrix`), strong right associates (`IsStrongRightAssociate`), left divisibility (`IsLeftDivisor`), left GCDs (`IsLeftCommonDivisor`, `IsLeftGCD`, `IsLeftCoprime`), left and right Bézout property of $R^{n \times n}$ over commutative Bézout domains (`matrix_isBezout`), uniqueness of nonsingular left GCDs up to strong right associates, left divisibility by matrices of irreducible determinant (`lemma1`), and element and matrix spectra (`elemSpectrum`, `matrixSpectrum`, together with the unit-excluding `properElemSpectrum`, `properMatrixSpectrum`).
- **`Papers/arxiv_2209_01408/TransformationSets.lean`**: Subgroup-stable transformation sets $\mathbf{L}_{\alpha_1, \beta_2} \subseteq \mathrm{GL}_2(R)$ (`LSet`, `quotGCD`), left transforming matrix comparison (`property_two_two`), left divisibility criteria (`fact2_dvd_mul` over commutative rings with normalization, `fact2` over Bézout domains, `fact2_of_isElementaryDivisorRing`, `fact2_iff_exists_mul`), parameterization of left divisors with prescribed Smith normal form (`fact3`, `fact3_of_isElementaryDivisorRing`, `fact3_snfPair`), invariant factors and left coprimality of $(A, B)_l$ over commutative elementary divisor domains (`fact1_part1`, `fact1_part2`, `fact1`, `fact1_part1_snfPair`), and the integer counterexample for the literal $(1, 2)$-coupled transformation set (`LSetLiteral`, `erratum_LSet_l12_counterexample_int`).
- **`Papers/arxiv_2209_01408/DivisorStructure.lean`**: Matrix right-ideal to left-divisibility/coprimality dictionary, characterization of matrices whose non-unit left divisors all share a non-unit left common divisor with $A$ (`theorem2_iff_dvd`, `theorem2`, `theorem2_transform_indep`), spectral containment $\Sigma(S) \subseteq \Sigma((A, B)_l)$ (`lemma2`), compatibility criterion and constructive existence for left divisors $S$ of $B$ (`lemma3_iff_dvd`, `lemma3`, `lemma3_exists_leftDivisor`, `lemma3_transform_indep`), and boundary/kernel witnesses on $\mathbb{Z}^{2 \times 2}$ (`unit_leftDivisor_isLeftCoprime_int`, `lemma3_witness_and_break_int`).
- **`Papers/arxiv_2209_01408/MatrixAdequacy.lean`**: Invariant-factor criterion for left-adequate decompositions (`isLeftAdequateDecomp_of_invariant_conditions`, `isLeftAdequatePart_of_invariant_conditions`), constructive existence of left and right adequate parts (`exists_isLeftAdequateDecomp_of_isSmithTransform`, `exists_isLeftAdequateDecomp_nonsingular_of_det_ne_zero`, `isLeftAdequateTo_of_det_ne_zero`, `isRightAdequateTo_of_det_ne_zero`), and two-sided adequacy of nonsingular $2 \times 2$ matrices over every commutative PID (`theorem1`).
- **`Papers/arxiv_2209_01408/Examples.lean`**: Parametric PID and integer instantiations of Section 3, Example 1 (`example1`, `example1_properMatrixSpectrum`, `example1_int`), non-uniqueness up to strong right associates in Section 3, Example 2 (`example2_int`), and comparison with Gatalevych adequacy (`IsGatalevychLeftAdequateDecomp`, `IsGatalevychLeftAdequateTo`) and right-coset instability in Section 4, Example 3 (`example3`, `example3_int`, `erratum_example3_cofactor`).

## Source Correspondence

| Source Reference (`main.tex`, `arXiv:2209.01408v2`) | Lean Declaration(s) |
| :--- | :--- |
| Section 1, strong associates & $R^*$ | `IsStrongAssociate`, `isStrongAssociate_iff_associated`, `nonAssocSet` |
| Section 1, Eq. (1), Smith form & elementary divisor ring | `IsSmithForm`, `IsSmithNormalForm`, `IsElementaryDivisorRing`, `isBezout_of_isElementaryDivisorRing`, `isElementaryDivisorRing_of_isPrincipalIdealRing` |
| Section 1, Helmer adequacy & PID adequacy | `IsRelativelyPrimePart`, `IsHelmerAdequatePart`, `IsHelmerAdequateRing`, `isHelmerAdequateRing_of_isPrincipalIdealRing` |
| Section 1, Bovdi–Shchedryk adequacy & coincidence with Helmer on PIDs | `IsLeftAdequateDecomp`, `IsLeftAdequatePart`, `IsLeftAdequateTo`, `IsRightAdequateDecomp`, `IsRightAdequatePart`, `IsRightAdequateTo`, `IsLeftAdequateSet`, `IsRightAdequateSet`, `IsAdequateSet`, `isLeftAdequateTo_iff_exists_isRelativelyPrimePart` |
| Section 1, Theorem 1 | `isLeftAdequateSet_nonsingular_matrix`, `isRightAdequateSet_nonsingular_matrix`, `theorem1` |
| Section 1, spectra & left GCDs | `elemSpectrum`, `matrixSpectrum`, `properElemSpectrum`, `properMatrixSpectrum`, `IsStrongRightAssociate`, `IsLeftDivisor`, `IsLeftCommonDivisor`, `IsLeftGCD`, `IsLeftCoprime`, `matrix_isStrongRightAssociate_of_isLeftGCD` |
| Section 1, Eq. (2) | `IsSmithTransform`, `snfPair`, `snfMatrix`, `exists_isSmithTransform`, `exists_isSmithTransform_of_isElementaryDivisorRing` |
| Section 1, Theorem 2 | `theorem2_iff_dvd`, `theorem2`, `theorem2_transform_indep` |
| Section 2, Eq. (3) | `quotGCD`, `LSet`, `one_mem_LSet`, `mul_mem_LSet`, `inv_mem_LSet` |
| Section 2, Fact 1 | `fact1_part1`, `fact1_part2`, `fact1`, `fact1_part1_snfPair` |
| Section 2, Fact 2 | `fact2_dvd_mul`, `fact2`, `fact2_of_isElementaryDivisorRing`, `fact2_iff_exists_mul` |
| Section 2, Fact 3 | `fact3`, `fact3_of_isElementaryDivisorRing`, `fact3_snfPair` |
| Section 2, Lemma 1 | `lemma1` |
| Section 2, Lemma 2 | `lemma2` |
| Section 2, Lemma 3 & Eq. (6) | `lemma3_iff_dvd`, `lemma3`, `lemma3_exists_leftDivisor`, `lemma3_transform_indep` |
| Section 3, Example 1 | `example1`, `example1_properMatrixSpectrum`, `example1_int` |
| Section 3, Example 2 & uniqueness remark | `isHelmerAdequatePart_isStrongAssociate`, `isRelativelyPrimePart_isStrongAssociate`, `example2_int` |
| Section 4, Gatalevych adequacy & Example 3 | `IsGatalevychLeftAdequateDecomp`, `IsGatalevychLeftAdequateTo`, `example3`, `example3_int`, `erratum_example3_cofactor` |

## Formalization Notes

This section records the boundary clarifications, typographical corrections, and formalization conventions relative to V. Bovdi and V. Shchedryk, *Adequacy of nonsingular matrices over commutative principal ideal domains* (`arXiv:2209.01408v2`, updated `2025-05-29`), together with explicit Lean witnesses.

---

### 1. Condition (ii) Boundary Qualification and Notation in the Definition of Left Adequacy

- **Source location**: `main.tex` (v2), Section 1, Definition of Left Adequacy.
- **Discrepancy**:
  1. Condition (ii) writes "there exists a decomposition $s t' = p q$ such that $p K + a K = K$" without requiring $p \notin U(K)$. Without $\neg\,\mathrm{IsUnit}\ p$, choosing $p = 1$ and $q = s t'$ makes $1 K + a K = K$ hold identically, rendering condition (ii) vacuous and allowing $(s, t) = (2, 2)$ for $b = 4$, $a = 2$ in $\mathbb{Z}$, even though $2$ is not a Helmer adequate part of $4$ with respect to $2$.
  2. Following standard Russian/Ukrainian algebraic notation, the symbol $\subset$ in $s K \subset s' K \ne K$ and $t K \subset t' K \ne K$ denotes non-strict ideal inclusion $\subseteq$.
  3. The v2 manuscript splits on $a K + b K = K$ (written $aR + bR = R$) vs $a K + b K \ne K$ and quantifies over unrestricted $s$ (with $b = s t$); `IsLeftAdequateDecomp` uses the unified existential over $s, t \in K$, which is equivalent to the v2 split via $(s, t) = (1, b)$ when $a K + b K = K$.
- **Lean witnesses & formalization (`Papers/arxiv_2209_01408/Adequacy.lean`)**:
  - `erratum_unit_p_counterexample_int` exhibits $b = 4$, $a = 2$, $s = 2$, $t = 2$ in $\mathbb{Z}$ where the unguarded condition holds with $p = 1$ while `IsHelmerAdequatePart 4 2 2` is false.
  - `not_exists_mul_nonunits_one_matrix_int` and `not_exists_mul_nonunits_diag_one_two_int` verify that $I_2$ and $\mathrm{diag}(1, 2)$ in $\mathbb{Z}^{2 \times 2}$ have no factorization into two non-invertible matrices, confirming that $s, t$ must be allowed to range over all of $K$.
  - `IsLeftAdequateDecomp` quantifies over $s, t \in K$ with $\neg\,\mathrm{IsUnit}\ p$ in condition (ii) and $\subseteq$ for ideal inclusions, and `IsLeftAdequateSet` / `IsRightAdequateSet` quantify over nonzero $b \in S$ (`b ≠ 0`), under which `isLeftAdequateTo_iff_exists_isRelativelyPrimePart` and `theorem1` hold unconditionally.

---

### 2. Entry Index in the Transformation Set $\mathbf{L}_{\alpha_1, \beta_2}$

- **Source location**: `main.tex` (v2), Section 2, Equation (3), and the inline displays in the proof of Theorem 2.
- **Discrepancy**: Equation (3) displays
  $$\boldsymbol{\mathrm{L}}_{\alpha_1, \beta_2} := \left\{ \begin{bmatrix} l_{11} & l_{12} \\ \frac{\beta_2}{(\beta_2, \alpha_1)} l_{12} & l_{22} \end{bmatrix} \in \mathrm{GL}_2(R) \;\middle|\; l_{ij} \in R \right\},$$
  coupling the $(2, 1)$-entry to the $(1, 2)$-entry $l_{12}$ rather than an independent element $l_{21} \in R$ (so that $\frac{\beta_2}{(\beta_2, \alpha_1)}$ divides the $(2, 1)$-entry). Under the literal $l_{12}$-coupled set, the "only if" direction of Fact 2 fails whenever a left divisor has $l_{12} = 0$ and nonzero $(2, 1)$-entry divisible by $\frac{\beta_2}{(\beta_2, \alpha_1)}$.
- **Lean witness & formalization (`Papers/arxiv_2209_01408/TransformationSets.lean`)**:
  - `erratum_LSet_l12_counterexample_int` exhibits $A = \mathrm{diag}(2, 2)$ and $B = \begin{pmatrix} 1 & 0 \\ -1 & 2 \end{pmatrix}$ in $\mathbb{Z}^{2 \times 2}$ satisfying `IsLeftDivisor B A` for which $P_B P_A^{-1} = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ lies in `LSet 2 2` but not in `LSetLiteral 2 2`.
  - `LSet` defines $\mathbf{L}_{\alpha_1, \beta_2} = \{L \in \mathrm{GL}_2(R) \mid (\beta_2 / (\beta_2, \alpha_1)) \mid L_{1,0}\}$, under which `fact2`, `fact3`, and `theorem2` hold as stated.

---

### 3. Non-Unit Qualification on Left Divisors in Theorem 2, Lemma 2, and Lemma 3

- **Source location**: `main.tex` (v2), Section 1, Theorem 2; Section 2, Lemma 2 and Lemma 3.
- **Discrepancy**: The statements read "each left divisor of the matrix $S$ has a nontrivial left common divisor with the matrix $A$", leaving implicit that the left divisor $L$ of $S$ is non-invertible ($L \notin \mathrm{GL}_2(R)$; compare the proof of Theorem 2: "let $S = L M$, in which the nontrivial divisor $L$..."). Every invertible matrix $U \in \mathrm{GL}_2(R)$ is a left divisor of $S$ and satisfies $(A, U)_l = I_2$.
- **Lean witness & formalization (`Papers/arxiv_2209_01408/DivisorStructure.lean`)**:
  - `unit_leftDivisor_isLeftCoprime_int` verifies on $A = \mathrm{diag}(2, 2) \in \mathbb{Z}^{2 \times 2}$ that $I_2$ is a left divisor of $A$ with `IsLeftCoprime A 1`.
  - `theorem2_iff_dvd`, `theorem2`, `lemma2`, `lemma3_iff_dvd`, and `lemma3` explicitly quantify over non-unit left divisors $\neg\,\mathrm{IsUnit}\ L$.

---

### 4. Right Cofactor Entry in Section 4, Example 3

- **Source location**: `main.tex` (v2), Section 4, Example 3.
- **Discrepancy**: For $S = \mathrm{diag}(1, d)$ and $S_1 = \begin{pmatrix} 1 & 0 \\ d^3 + d & d^3 \end{pmatrix}$, `main.tex` writes
  $$S_1 = S \begin{bmatrix} 1 & 0 \\ 1 & d^2 \end{bmatrix},$$
  omitting the $d^2$ term in the $(2, 1)$-entry of the right cofactor; the product $S \begin{pmatrix} 1 & 0 \\ 1 & d^2 \end{pmatrix}$ equals $\begin{pmatrix} 1 & 0 \\ d & d^3 \end{pmatrix} \ne S_1$ whenever $d^3 \ne 0$. The exact right cofactor satisfying $S_1 = S C$ is $\begin{pmatrix} 1 & 0 \\ d^2 + 1 & d^2 \end{pmatrix}$.
- **Lean verification & formalization (`Papers/arxiv_2209_01408/Examples.lean`)**:
  - `erratum_example3_cofactor` verifies $S_1 = S \begin{pmatrix} 1 & 0 \\ d^2 + 1 & d^2 \end{pmatrix}$ over any commutative ring $R$ and proves $S_1 \ne S \begin{pmatrix} 1 & 0 \\ 1 & d^2 \end{pmatrix}$ whenever $d^3 \ne 0$.

---

### 5. Preliminary Facts 1–3, Spectrum Convention, and Split Formulation of Lemma 3

- **Source location**: `main.tex` (v2), Section 1 (definition of $\Sigma(a)$), Section 2 (Facts 1–3, Lemma 3), and Section 3 (Example 1).
- **Adjustments**:
  1. In `main.tex` (v2), Facts 1–3 are stated over a commutative elementary divisor ring $R$ (or domain with well-defined quotients and normalized invariant factors). Over a ring with zero divisors (such as $\mathbb{Z}/12\mathbb{Z}$), quotients such as $4 / \gcd(4, 2)$ are not uniquely determined up to units ($2 \cdot 2 = 4 = 2 \cdot 8$ with $(2) \ne (8)$), so the `quotGCD` equivalence `quotGCD β₂ α₁ ∣ x ↔ β₂ ∣ x * α₁` in `LSet` requires cancellation (`[IsDomain R]`). In `Papers/arxiv_2209_01408/TransformationSets.lean`, `fact2_dvd_mul` states the underlying divisibility condition $\beta_2 \mid (P_B P_A^{-1})_{2,1} \alpha_1$ over any commutative ring `[CommRing R] [NormalizationMonoid R]`, `fact2` and `fact3` hold over any Bézout domain with normalized GCDs (with `fact2_of_isElementaryDivisorRing`, `fact3_of_isElementaryDivisorRing`, and `fact1` / `fact1_part1` / `fact1_part2` stated directly over any commutative elementary divisor domain with `[IsDomain R] [NormalizedGCDMonoid R]`).
  2. In `main.tex` (v2), the spectrum $\Sigma(a)$ is defined as a subset of $R^* \setminus \{1\}$, whereas `elemSpectrum` in `Papers/arxiv_2209_01408/SmithNormalForm.lean` retains the convention $\Sigma(a) \subseteq R^*$ with $1 \in \Sigma(a)$ (`one_mem_elemSpectrum`, `one_mem_matrixSpectrum`, `isCoprime_iff_elemSpectrum_inter_eq_singleton_one`, and `example1` proving `matrixSpectrum A = {1, a, b, c, f, m}` and `matrixSpectrum B = {1, a, b, c, f, n}`), while `properElemSpectrum` and `properMatrixSpectrum` formalize $\Sigma(a) \setminus \{1\} \subseteq R^* \setminus \{1\}$ directly (`one_notMem_properElemSpectrum`, `properElemSpectrum_one`, `isCoprime_iff_properElemSpectrum_inter_eq_empty`, and `example1_properMatrixSpectrum` proving `properMatrixSpectrum A = {a, b, c, f, m}` and `properMatrixSpectrum B = {a, b, c, f, n}`). All spectral inclusions $\Sigma(\sigma_i) \subseteq \Sigma(\alpha_i)$, $\Sigma(S) \subseteq \Sigma((A, S T)_l)$, and set differences $\Sigma(\sigma_2) \setminus \Sigma(\alpha_1)$ in Theorems 1–2 and Lemmas 2–3 are mathematically equivalent under both conventions.
  3. In `main.tex` (v2), Lemma 3 is stated as a single biconditional combining $B = S T$ with the condition that every non-unit left divisor of $S$ has a nontrivial left common divisor with $A$. In `Papers/arxiv_2209_01408/DivisorStructure.lean`, this is factored into `lemma3` / `lemma3_iff_dvd` (assuming `IsLeftDivisor S B`), `lemma3_exists_leftDivisor` (the existential biconditional for a left divisor $S$ of $B$ with prescribed Smith normal form $(\sigma_1, \sigma_2)$, matching the paper's Sufficiency proof), and `lemma3_transform_indep` (invariance under the choice of $P_A, P_B$). Both are verified on $\mathbb{Z}^{2 \times 2}$ by `lemma3_witness_and_break_int`.
