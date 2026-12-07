# Formalization of *On a conjecture of Deaconescu* (`arXiv:2206.10355`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Elchin Hasanalizade, *On a conjecture of Deaconescu* (`arXiv:2206.10355`), built on canonical `Mathlib` and `PaperLib` carriers and proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On a conjecture of Deaconescu*
- **Author(s)**: Elchin Hasanalizade
- **Copyright**: Copyright © 2022 Elchin Hasanalizade (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.10355 (`arXiv:2206.10355v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, intermediate lemma, and theorem in `main.tex` (Sections 1–3) is formalized under `namespace Papers.arxiv_2206_10355` using standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms:

- **Open conjecture**: `DeaconescuConjecture` is defined as an explicit `Prop` (`∀ n : ℕ, 2 ≤ n → (n.unitShiftTotient ∣ n.totient - 1 ↔ n.Prime)`), matching equation `(1.1)` of the paper.
- **Canonical carriers**: Euler's totient $\phi(n)$ uses `Nat.totient`, Schemmel's totient $S_2(n)$ uses `Nat.unitShiftTotient` (`PaperLib.NumberTheory.ArithmeticFunction.UnitShiftTotient`), exceptional units in $\mathbb{Z}/n\mathbb{Z}$ use `Ring.exceptionalUnitSet (ZMod n)` (`PaperLib.NumberTheory.UnitEquation.ExceptionalUnit`), and analytic/multiplicative bounds reuse `Nat.div_totient_le_const_mul_log_log` (`PaperLib.NumberTheory.ArithmeticFunction.NormalOrder`), `Nat.le_totient_sq_of_odd` (`PaperLib.NumberTheory.Cyclotomic.Evaluation`), and `Nat.div_totient_eq_prod_primeFactors` (`PaperLib.NumberTheory.SmoothNumbers.DivisorTotient`).
- **Formalization notes**: Two mathematical discrepancies in Section 2 (the omitted hypothesis $n > 2$ in `(2.1)`, and the prime-power / $p_1 = 2$ omissions in the proof of Lemma 2.1) are documented in [Formalization Notes](#formalization-notes) with compiling counterexample witnesses and exact repaired proofs in [`Defs.lean`](Papers/arxiv_2206_10355/Defs.lean).

## Module Map

| File | Contents |
| :--- | :--- |
| [`../arxiv-2206.10355.lean`](Papers/arxiv_2206_10355/) | Top-level re-export umbrella for the paper formalization |
| [`Defs.lean`](Papers/arxiv_2206_10355/Defs.lean) | `DeaconescuConjecture`, `DeaconescuSet`, `IsDeaconescuNumber`, Harrington–Jones exceptional-unit identity, parity remark, Lemma 2.1 (`mem_deaconescuSet_one_iff`), `(2.1)` ratio bound, and Section 2 counterexample witnesses |
| [`NielsenSplit.lean`](Papers/arxiv_2206_10355/NielsenSplit.lean) | Prefix products, base cases, and threshold-splitting induction steps for Nielsen's inequality |
| [`NielsenDefectBounds.lean`](Papers/arxiv_2206_10355/NielsenDefectBounds.lean) | Algebraic defect estimates on $D_r = (a + 1) U_r - a V_r$ for Case 2B of Nielsen's inequality |
| [`NielsenCase2B.lean`](Papers/arxiv_2206_10355/NielsenCase2B.lean) | Case 2B decrement analysis for Nielsen's inequality |
| [`NielsenLemma.lean`](Papers/arxiv_2206_10355/NielsenLemma.lean) | Complete proof of Lemma 2.2 (`nielsen_product_bound`) and sharpness witness `nielsen_product_bound_sharpness_witness` |
| [`MainTheorems.lean`](Papers/arxiv_2206_10355/MainTheorems.lean) | `theorem_1_1`, `theorem_1_2`, `yip_unitShiftTotient_lower_bound`, `theorem_1_3`, and non-vacuity check `theorem_1_3_monic_witness` |
| [Formalization Notes](#formalization-notes) | Mathematical discrepancies, compiling witnesses, and repaired formalizations |

## Source Correspondence

| Source Location (`main.tex`) | Lean Declaration (`Papers.arxiv_2206_10355.`) | Module |
| :--- | :--- | :--- |
| Sec. 1, (1.1) | `DeaconescuConjecture`, `DeaconescuSet`, `IsDeaconescuNumber`, `deaconescuConjecture_iff_forall_deaconescuSet` | `Defs.lean` |
| Sec. 2, Definition 1 & Harrington–Jones identity | `mem_exceptionalUnitSet_zmod_iff`, `natCard_exceptionalUnitSet_zmod`, `unitShiftTotient_eq_mul_prod_real` | `Defs.lean` |
| Sec. 2, parity remark | `odd_of_mem_deaconescuSet` | `Defs.lean` |
| Sec. 2, Lemma 2.1 | `mem_deaconescuSet_one_iff` | `Defs.lean` |
| Sec. 2, (2.1) ($n > 2$) | `exists_three_le_mem_deaconescuSet_of_isDeaconescuNumber`, `three_le_and_lt_totient_div_unitShiftTotient` | `Defs.lean` |
| Sec. 2, Lemma 2.2 (equations (2.2)–(2.3)) | `nielsen_product_bound`, `nielsen_product_bound_real`, `nielsen_product_bound_sharpness_witness` | `NielsenLemma.lean` |
| Sec. 1 & 3, Theorem 1.1 | `theorem_1_1` | `MainTheorems.lean` |
| Sec. 1 & 3, Theorem 1.2 | `theorem_1_2` | `MainTheorems.lean` |
| Sec. 3, lower bound on $S_2(n)$ | `yip_unitShiftTotient_lower_bound` | `MainTheorems.lean` |
| Sec. 1 & 3, Theorem 1.3 | `theorem_1_3`, `theorem_1_3_monic_witness` | `MainTheorems.lean` |

## Formalization Notes

This section records the mathematical statement discrepancies found while formalizing Elchin
Hasanalizade, *On a conjecture of Deaconescu* (`https://arxiv.org/abs/2206.10355`, `arXiv:2206.10355`),
together with compiling counterexamples and exact repaired statements in
`Papers/arxiv_2206_10355/Defs.lean`. All statements refer to the compiled LaTeX source
`main.tex` up to `\end{document}`.

### 1. Boundary condition $n > 2$ omitted in `(2.1)`

- **Location**: `main.tex`, Section 2, lines 175–179, equation `(2.1)`.
- **Original text**: "From now on we assume that $M > 1$, $n$ always denotes an integer greater
  than $1$ in $D_M$ for some $M > 1$. Then we have $\frac{\phi(n)}{S_2(n)} > M \ge 3$."
- **Discrepancy**: The standing assumptions $n > 1$, $M > 1$, and $n \in D_M$ do not exclude
  $n = 2$ and $M = 2$. At $n = 2$ and $M = 2$, we have $2 > 1$, $2 > 1$, and
  $2 \cdot S_2(2) = 2 \cdot 0 = 0 = 1 - 1 = \phi(2) - 1$, so $2 \in D_2$; however $M = 2 < 3$ and
  $S_2(2) = 0$.
- **Compiling witness**: `Papers.arxiv_2206_10355.two_mem_deaconescuSet_two_and_not_three_le`
  in `Papers/arxiv_2206_10355/Defs.lean` proves
  `2 ∈ DeaconescuSet 2 ∧ ¬ (3 ≤ 2) ∧ (2 : ℕ).unitShiftTotient = 0`.
- **Repaired formalization**: Adding the hypothesis $2 < n$ (which holds for every composite
  Deaconescu number, as all composite integers exceeding $2$ have even totient) restores both
  $3 \le M$ and $\phi(n) / S_2(n) > M$, proved in
  `Papers.arxiv_2206_10355.three_le_and_lt_totient_div_unitShiftTotient`.

### 2. Omitted prime-power case and invalid unit claim in the proof of Lemma 2.1

- **Location**: `main.tex`, Section 2, Lemma 2.1, lines 167–173.
- **Original text**: The proof considers $n = p_1^{\alpha_1} \cdots p_r^{\alpha_r}$ ($r > 1$) with
  $p_1 < p_2 < \dots < p_r$ and asserts "$p_1 + 1 \in \mathbb{Z}_n^*$".
- **Discrepancy**:
  1. The prime-power composite case $r = 1$, $\alpha_1 \ge 2$ (for example $n = 9 = 3^2$) is not
     covered by the assumption $r > 1$.
  2. When $p_1 = 2$ (for example $n = 6 = 2 \cdot 3$, which satisfies $r = 2 > 1$), the element
     $p_1 + 1 = 3$ satisfies $\gcd(3, 6) = 3 \ne 1$, so $p_1 + 1 \notin \mathbb{Z}_6^*$.
- **Compiling witnesses**:
  - `Papers.arxiv_2206_10355.not_isUnit_prime_add_one_zmod_six` proves
    `¬ IsUnit (((2 : ℕ) + 1 : ℕ) : ZMod 6)`.
  - `Papers.arxiv_2206_10355.nine_not_prime_and_primeFactors_card_eq_one` proves
    `2 ≤ 9 ∧ ¬ Nat.Prime 9 ∧ (9 : ℕ).primeFactors.card = 1 ∧ 9 ∉ DeaconescuSet 1`.
- **Repaired formalization**: The statement of Lemma 2.1 itself is true as stated and is proved
  unconditionally for all $n \in \mathbb{N}$ in
  `Papers.arxiv_2206_10355.mem_deaconescuSet_one_iff` in `Papers/arxiv_2206_10355/Defs.lean`,
  treating even $n$, prime powers $p^k$ ($k \ge 2$), and numbers with $r \ge 2$ distinct prime
  factors separately.
