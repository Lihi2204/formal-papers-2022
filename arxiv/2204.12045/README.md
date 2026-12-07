# Further Numerical Radius Inequalities (`arXiv:2204.12045v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohammad Sababheh, Cristian Conde, and Hamid Reza Moradi, *Further numerical radius inequalities* (`arXiv:2204.12045v2`, 2022).

## Formalization Notes

The notes below record mathematical adjustments and boundary-case clarifications identified while formalizing Mohammad Sababheh, Cristian Conde, and Hamid Reza Moradi, *Further numerical radius inequalities* (`arXiv:2204.12045v2`, `main.tex`).

### 1. Adjoint Order in Theorem 2.2 and Remark 2.1

- **Source location**: `main.tex`, Section 2, Theorem 2.2 and Remark 2.1.
- **Note**: In the proof of Theorem 2.2, the positive block entry is $P_L = A|B^*|^{2(1-t)}A^* + D|E^*|^{2(1-t)}D^*$, matching $(A|B^*|^{1-t})(A|B^*|^{1-t})^* + (D|E^*|^{1-t})(D|E^*|^{1-t})^*$. However, in the statement of Theorem 2.2 (and in the specialization to $t = \frac{1}{2}$ in Remark 2.1), the first numerical radius on the right-hand side instead writes $A^*|B^*|^{2(1-t)}A + D^*|E^*|^{2(1-t)}D$ (and $|A|^2 + |D|^2$ in Remark 2.1). In general, replacing $A|B^*|^{2(1-t)}A^*$ by $A^*|B^*|^{2(1-t)}A$ does not preserve the inequality.
- **Lean counterexample**: `Papers.arxiv_2204_12045.thm1_adjoint_order_counterexample` in [AluthgeBounds.lean](Papers/arxiv_2204_12045/AluthgeBounds.lean), taking $A = e_0 \otimes e_1^*$, $C = e_1 \otimes e_0^*$, $B = E = I$, $D = F = 0$, and $t = \frac{1}{2}$ on $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`), for which $\omega(ABC + DEF)^2 = \omega(e_0 \otimes e_0^*)^2 = 1$ while $\frac{1}{2}\omega((A^*A)(C^*C)) + \frac{1}{2}\|C^*C\|\|AA^*\| = \frac{1}{2}(0) + \frac{1}{2}(1)(1) = \frac{1}{2} < 1$.
- **Amended formalization**: `Papers.arxiv_2204_12045.numericalRadius_sq_mul_mul_add_le` and `Papers.arxiv_2204_12045.numericalRadius_sq_mul_mul_add_le_half_min` in [SixOperatorBounds.lean](Papers/arxiv_2204_12045/SixOperatorBounds.lean) prove Theorem 2.2 with $A|B^*|^{2(1-t)}A^* + D|E^*|^{2(1-t)}D^*$, and `numericalRadius_sq_mul_add_le_of_one` / `numericalRadius_sq_mul_mul_le_half_min` prove the corresponding repaired Remark 2.1 inequalities.

### 2. Endpoint `t = 1` in the Proof of Theorem 2.4

- **Source location**: `main.tex`, Section 2, proof of Theorem 2.4.
- **Note**: For $T = U|T|$ with partial isometry $U$, the identity $|T|^{1-t} U^* U |T|^{1-t} = |T|^{2(1-t)}$ holds for $0 \le t < 1$ because $1 - t > 0$ implies $\operatorname{ran}(|T|^{1-t}) \subseteq (\ker T)^\perp$, where $U^* U$ acts as the identity. At the endpoint $t = 1$, $|T|^{1-t} = |T|^0 = I$ while $U^* U = P_{(\ker T)^\perp}$, which differs from $I$ when $\ker T \ne \{0\}$. Nevertheless, Theorem 2.4 (`Papers.arxiv_2204_12045.numericalRadius_le_generalizedAluthgeTransform_bound` in [AluthgeBounds.lean](Papers/arxiv_2204_12045/AluthgeBounds.lean)) holds unconditionally for all $t \in [0, 1]$ and all $T \in \mathcal{B}(\mathcal{H})$, because $(U^* U)\widetilde{T}_1 = \widetilde{T}_1 = \widetilde{T}_1(U^* U)$ and $\| \|T\| U^* U + \|T\|^{-1}|T|^2 \| \le 2\|T\|$ whenever $T \ne 0$.

## Source & Attribution

- **Title**: *Further numerical radius inequalities*
- **Author(s)**: Mohammad Sababheh, Cristian Conde, Hamid Reza Moradi
- **Copyright**: Copyright © 2022 Mohammad Sababheh, Cristian Conde, Hamid Reza Moradi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.12045 (`arXiv:2204.12045v2`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, background lemmas, main theorems, corollaries, identities, and remarks from Sections 1 and 2 of `main.tex` (`arXiv:2204.12045v2`), proved unconditionally for bounded linear operators on arbitrary complete complex Hilbert spaces under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in the namespace `Papers.arxiv_2204_12045` and are re-exported by [Papers/arxiv_2204_12045.lean](Papers/arxiv_2204_12045/). The adjoint-order adjustment in Theorem 2.2 / Remark 2.1 (with a compiling Lean counterexample witness) and the endpoint `t = 1` argument for Theorem 2.4 are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Eq. (1.6), Lemmas 1.2, 1.5, 1.6) | [Preliminaries.lean](Papers/arxiv_2204_12045/Preliminaries.lean) | `numericalRadius_blockOp_offDiag_swap`, `numericalRadius_blockOp_offDiag_neg`, `numericalRadius_blockOp_offDiag_self_eq`, `numericalRadius_blockOp_offDiag_le_half_add`, `opNorm_add_le_max_add_opNorm_rpow_half_mul`, `numericalRadius_add_adjoint_mul_le`, `numericalRadius_add_le_abuOmar_kittaneh` |
| Section 2 (Theorem 2.1, Corollary 2.1 / Eqs. (2.1)–(2.2), Corollary 2.2) | [BlockSumBounds.lean](Papers/arxiv_2204_12045/BlockSumBounds.lean) | `numericalRadius_mul_add_mul_le_sup_opNorm_sq`, `numericalRadius_mul_add_mul_le_opNorm_sq`, `numericalRadius_mul_add_mul_le_two_numericalRadius_sq`, `numericalRadius_add_le_blockOp`, `numericalRadius_sub_le_blockOp`, `numericalRadius_add_le_sub_add_sqrt`, `abs_opNorm_realPart_sub_imaginaryPart_sq_le`, `opNorm_realPart_eq_imaginaryPart_of_sq_eq_zero`, `numericalRadius_le_inv_sqrt_two_mul_sqrt_sq_add` |
| Sections 1–2 (Lemma 1.1 / Eqs. (1.2)–(1.3), Theorem 2.2, Remark 2.1, Corollaries 2.3–2.4) | [SixOperatorBounds.lean](Papers/arxiv_2204_12045/SixOperatorBounds.lean) | `numericalRadius_sq_mul_mul_add_le`, `numericalRadius_sq_mul_mul_add_le_half_min`, `numericalRadius_sq_mul_add_le_of_one`, `numericalRadius_sq_mul_mul_le_half_min`, `numericalRadius_mul_le_half_min`, `numericalRadius_mul_sq_le_half_opNorm_add`, `numericalRadius_mul_le_half_opNorm_modulus_sq_add`, `numericalRadius_le_half_min_rpow_modulus_add`, `numericalRadius_le_half_opNorm_add_sqrt_sq` |
| Sections 1–2 (Generalized Aluthge transform, Eq. (1.4), Theorem 2.3 / Eq. (2.3), Theorem 2.4 / Eq. (2.4), Remarks 2.2–2.4, witnesses) | [AluthgeBounds.lean](Papers/arxiv_2204_12045/AluthgeBounds.lean) | `generalizedAluthgeTransform`, `numericalRadius_mul_le_sqrt_quarter_opNorm_sq_add`, `numericalRadius_mul_le_scaled_sqrt`, `opNorm_rpow_opNorm_smul_rpow_modulus_add_eq_two_mul`, `numericalRadius_le_generalizedAluthgeTransform_bound`, `numericalRadius_generalizedAluthgeTransform_bound_le_half_add`, `numericalRadius_le_generalizedAluthgeTransform_unscaled_bound`, `half_opNorm_eq_numericalRadius_of_generalizedAluthgeTransform_eq_zero`, `exists_nondegenerate_numericalRadius_bounds`, `cor_wAB_counterexample`, `thm8_proof_step_counterexample`, `thm1_adjoint_order_counterexample` |
