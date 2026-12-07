# Generalized Numerical Radius Inequalities for Schatten p-Norms (`arXiv:2204.02469`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Generalized Numerical Radius Inequalities for Schatten p-Norms*
- **Author(s)**: Jana Hamza, Hassan Issa
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2204.02469 (`arXiv:2204.02469v1`, submitted 2022-04-05); arXiv math.FA (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This Lean 4 formalization covers every definition, property, lemma, proposition, theorem, corollary, and remark in Jana Hamza and Hassan Issa's preprint `main.tex` (`arXiv:2204.02469v1`), working on complex `n × n` matrices (`Matrix n n ℂ`, matching Section 1's restriction to `M_n(ℂ)`, with rectangular `m₁ × m₂` off-diagonal generalizations in Section 2).

Key scope and exponent-regime details:

- **Norm vs. quasinorm regimes**: Statements whose proofs rely on the triangle inequality for the Schatten `p`-norm `‖·‖_p` or generalized numerical radius `ω_p` explicitly require `1 ≤ p` (`pNumericalRadius_eq_seminormNumericalRadius`, `bhatia_kittaneh_block_two_le`, `bhatia_kittaneh_block_le_two`, `pNumericalRadius_rpow_fromBlocks_le_two_le`, `pNumericalRadius_rpow_fromBlocks_le_one_to_two`, `pNumericalRadius_fromBlocks_offDiag_bounds`, `pNumericalRadius_cartesian_offDiag_bounds`, `pNumericalRadius_fromBlocks_skewSymm_le`, `pNumericalRadius_fromBlocks_offDiag_le_min`, and `schattenNorm_add_refine_triangle`). Results valid in the full quasinorm regime `0 < p` require only `0 < p`, and algebraic/seminorm identities hold for arbitrary `p : ℝ` or general `Seminorm ℂ (Matrix n n ℂ)`.
- **Finite `p` exponents**: Where the source writes `2 ≤ p ≤ ∞` or `1 ≤ p ≤ ∞`, the formalization treats finite real exponents `p : ℝ` (`Matrix.schattenNorm p` is defined via `rpow`).
- **Unused binder in Lemma 1.3**: `main.tex` (line 179) introduces `Let A, B ∈ M_n(ℂ)` although `A` does not occur in the identity; `pNumericalRadius_fromBlocks_offDiag_self` omits the unused `A`.
- **Statement discrepancies**: Discrepancies in the `2 ≤ p` block-bound constant (Theorem 2.3, Eq. (2.1)) and two intermediate proof equalities (Remark 3.2 and Remark 4.1), together with sharpness counterexamples at `0 < p < 1`, are documented with compiling Lean proofs in [Formalization Notes](#formalization-notes).

## Module and Section Mapping

- **Top-level module**: [`Papers/arxiv_2204_02469.lean`](Papers/arxiv_2204_02469/) exports all four modules below.
- **Section 1–2 (`Papers.arxiv_2204_02469.BlockDiagonal`, [`BlockDiagonal.lean`](Papers/arxiv_2204_02469/BlockDiagonal.lean))**:
  - Section 1 unitary invariance of `‖·‖_p`: `schattenNorm_unitary_mul_unitary`
  - Eq. (1.1): `unitarilyInvariantSeminorm_fromBlocks_diag_conjTranspose`, `schattenNorm_fromBlocks_diag_conjTranspose`
  - Eq. (1.2): `unitarilyInvariantSeminorm_fromBlocks_offDiag`, `schattenNorm_fromBlocks_offDiag`
  - Eqs. (1.3)–(1.4): `schattenNorm_fromBlocks_diag`, `schattenNorm_fromBlocks_diag_self`
  - Section 1 definitions of `ω_N` and `ω_p`: `seminormNumericalRadius_l2Op_eq_numericalRadius`, `pNumericalRadius_eq_seminormNumericalRadius`, `seminormNumericalRadius_eq_sSup_exp_angle`, `pNumericalRadius_eq_sSup_exp_angle`
  - Property 1.1: `property_seminormNumericalRadius_selfAdjoint`, `property_pNumericalRadius_selfAdjoint`, `property_seminormNumericalRadius_weaklyUnitarilyInvariant`, `property_pNumericalRadius_weaklyUnitarilyInvariant`, `property_seminormNumericalRadius_eq_zero_iff`
  - Theorem 1.2 (Eqs. (1.5)–(1.6), Bhatia–Kittaneh): `bhatia_kittaneh_block_two_le`, `bhatia_kittaneh_block_le_two`
  - Lemma 1.3: `pNumericalRadius_fromBlocks_offDiag_self`
  - Lemma 2.1: `pNumericalRadius_fromBlocks_offDiag_eq_sSup`
  - Proposition 2.2: `pNumericalRadius_fromBlocks_diag_le`
  - Theorem 2.3 (Eqs. (2.1)–(2.2)): `pNumericalRadius_rpow_fromBlocks_le_two_le` (with corrected factor `2^(p - 2)`), `pNumericalRadius_rpow_fromBlocks_le_one_to_two`
  - Section 2 witnesses: `pNumericalRadius_rpow_fromBlocks_two_le_eq_witness`, `pNumericalRadius_fromBlocks_nontrivial_witness`
- **Section 3–4 (`Papers.arxiv_2204_02469.OffDiagonal`, [`OffDiagonal.lean`](Papers/arxiv_2204_02469/OffDiagonal.lean))**:
  - Lemma 3.1: `pNumericalRadius_fromBlocks_offDiag_exp_mul`, `pNumericalRadius_fromBlocks_offDiag_swap`
  - Theorem 3.2: `pNumericalRadius_fromBlocks_offDiag_bounds`
  - Corollary 3.3: `pNumericalRadius_cartesian_offDiag_bounds`
  - Remark 3.1: `pNumericalRadius_eq_sSup_imaginaryPart_exp`
  - Remark 3.2: `pNumericalRadius_fromBlocks_skewSymm_le`
  - Theorem 3.4: `pNumericalRadius_fromBlocks_offDiag_le_min`
  - Remark 4.1: `pNumericalRadius_eq_sSup_real_linComb`, `schattenNorm_add_conjTranspose_le_two_mul_pNumericalRadius`
  - Theorem 4.1: `schattenNorm_add_le_pNumericalRadius_offDiag`, `schattenNorm_add_refine_triangle`
- **Counterexamples and Disproofs (`Papers.arxiv_2204_02469.ErrataCounterexamples`, [`ErrataCounterexamples.lean`](Papers/arxiv_2204_02469/ErrataCounterexamples.lean))**:
  - Theorem 2.3 (Eq. (2.1)) literal constant: `thm_2_3_literal_bound_counterexample`, `thm_2_3_literal_bound_disproof`
  - Remark 3.2 intermediate identity: `rk2_intermediate_eq_counterexample`, `rk2_intermediate_eq_disproof`
  - Remark 4.1 intermediate identity: `rk3_intermediate_eq_counterexample`, `rk3_intermediate_eq_disproof`
- **Sharpness Counterexamples and Non-Commuting Witnesses (`Papers.arxiv_2204_02469.SharpnessWitnesses`, [`SharpnessWitnesses.lean`](Papers/arxiv_2204_02469/SharpnessWitnesses.lean))**:
  - `0 < p < 1` sharpness counterexamples: `theorem_3_2_lt_one_counterexamples`, `thm_4_2_lt_one_counterexample`
  - Non-Hermitian, non-commuting `Fin 2` witness: `offDiagonal_nontrivial_witness`

## Verification

Build and check the complete formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2204_02469
```

## Formalization Notes

All source locations below refer to `main.tex` (`arXiv:2204.02469v1`, submitted 2022-04-05).

### 1. Constant in the `2 × 2` Block Inequality for `2 ≤ p` (Theorem 2.3, Eq. (2.1))

- **Source location**: Section 2, Theorem 2.3 (Eq. (2.1)), `main.tex` lines 281–346 (specifically lines 284 and 322–343).
- **Statement discrepancy**: For `2 ≤ p ≤ ∞` and a `2 × 2` block matrix `A = [A_{ij}]`, the source states
  $$\omega_p^p(A) \le \frac{1}{2^{p-2}} \sum_{i,j=1}^2 \omega_p^p(a_{ij}).$$
  When inverting Bhatia–Kittaneh's lower bound (Theorem 1.2, Eq. (1.5), `main.tex` lines 161–165, with `n = 2`), $2^{2-p} \|T\|_p^p \le \sum_{i,j=1}^2 \|T_{ij}\|_p^p$ rearranges to $\|T\|_p^p \le 2^{p-2} \sum_{i,j=1}^2 \|T_{ij}\|_p^p$, so the factor is $2^{p-2} = 1 / 2^{2-p}$ rather than $1 / 2^{p-2}$. For $p > 2$, $1 / 2^{p-2} < 1 < 2^{p-2}$.
- **Lean counterexample and disproof**: [`thm_2_3_literal_bound_counterexample`](Papers/arxiv_2204_02469/ErrataCounterexamples.lean) instantiates `A = [[I₂, 0], [0, 0]]` on `Fin 2 ⊕ Fin 2` at `p = 4` and proves `ω_4(A)^4 = 2`, whereas `(1 / 2^(4 - 2)) * ∑_{i,j} ω_4(a_{ij})^4 = 1 / 2 < 2`; [`thm_2_3_literal_bound_disproof`](Papers/arxiv_2204_02469/ErrataCounterexamples.lean) derives the formal negation of the universal literal inequality.
- **Repaired statement and equality witness**: [`pNumericalRadius_rpow_fromBlocks_le_two_le`](Papers/arxiv_2204_02469/BlockDiagonal.lean) proves the corrected bound `ω_p(A)^p ≤ 2^(p - 2) * ∑_{i,j} ω_p(a_{ij})^p` for `2 ≤ p`, and [`pNumericalRadius_rpow_fromBlocks_two_le_eq_witness`](Papers/arxiv_2204_02469/BlockDiagonal.lean) verifies exact equality `2^(p + 1)` on `A = [[I₂, I₂], [I₂, I₂]]` for every `p ≥ 2`.

### 2. Missing Factor `i` in the Proof of the Skew-Symmetric Remark (Remark 3.2)

- **Source location**: Section 3, Remark 3.2, `main.tex` lines 632–649 (intermediate step on lines 640–644).
- **Proof discrepancy**: The proof writes
  $$\omega_p\begin{bmatrix} X & X \\ -X & -X \end{bmatrix} = \sup_{\theta \in \mathbb{R}} \left\| \begin{bmatrix} \mathrm{Re}(e^{i\theta} X) & \mathrm{Im}(e^{i\theta} X) \\ -\mathrm{Im}(e^{i\theta} X) & -\mathrm{Re}(e^{i\theta} X) \end{bmatrix} \right\|_p.$$
  Because $\mathrm{Im}(e^{i\theta} X) = \frac{1}{2i}(e^{i\theta} X - e^{-i\theta} X^*)$, the off-diagonal blocks of $\mathrm{Re}(e^{i\theta} [[X, X], [-X, -X]])$ are $\frac{1}{2}(e^{i\theta} X - e^{-i\theta} X^*) = i\,\mathrm{Im}(e^{i\theta} X)$ and $-i\,\mathrm{Im}(e^{i\theta} X)$, omitting the factor $i$. Since $\|i\,\mathrm{Im}(e^{i\theta} X)\|_p = \|\mathrm{Im}(e^{i\theta} X)\|_p$, the subsequent norm estimate on line 645 and the theorem conclusion $\omega_p([[X, X], [-X, -X]]) \le 2\omega_p(X)$ remain valid.
- **Lean counterexample and disproof**: [`rk2_intermediate_eq_counterexample`](Papers/arxiv_2204_02469/ErrataCounterexamples.lean) proves at `X = I₂` on `Fin 2` and `p = 4` that `ω_4([[I₂, I₂], [-I₂, -I₂]]) = 4^(1 / 4)`, whereas the supremum without the factor `i` achieves `8^(1 / 4) > 4^(1 / 4)` at `θ = π / 4`; [`rk2_intermediate_eq_disproof`](Papers/arxiv_2204_02469/ErrataCounterexamples.lean) proves the formal negation.
- **Formalized inequality**: [`pNumericalRadius_fromBlocks_skewSymm_le`](Papers/arxiv_2204_02469/OffDiagonal.lean) proves `ω_p([[X, X], [-X, -X]]) ≤ 2 * ω_p(X)` for `2 ≤ p`.

### 3. Missing Factor `1 / 2` in the Proof of Yamazaki's Remark (Remark 4.1)

- **Source location**: Section 4, Remark 4.1, `main.tex` lines 746–772 (intermediate step on line 762).
- **Proof discrepancy**: Line 761 equals $\frac{1}{2}\sup_{\theta\in\mathbb{R}} \|e^{i\theta}T + e^{-i\theta}T^*\|_p$, and line 762 expands $e^{\pm i\theta}$ as $\sup_{\theta\in\mathbb{R}} \|\cos\theta\, T + i\sin\theta\, T + \cos\theta\, T^* - i\sin\theta\, T^*\|_p$ without carrying the factor $\frac{1}{2}$. Restoring $\frac{1}{2}$ matches line 763 and establishes both displayed inequalities of Remark 4.1.
- **Lean counterexample and disproof**: [`rk3_intermediate_eq_counterexample`](Papers/arxiv_2204_02469/ErrataCounterexamples.lean) proves at `T = I₂` on `Fin 2` and `p = 2` that `ω_2(I₂) = √2 < 2√2 = sup_{θ ∈ ℝ} ‖(cos θ + i sin θ) I₂ + (cos θ - i sin θ) I₂ᴴ‖_2`; [`rk3_intermediate_eq_disproof`](Papers/arxiv_2204_02469/ErrataCounterexamples.lean) proves the formal negation.
- **Formalized results**: [`pNumericalRadius_eq_sSup_real_linComb`](Papers/arxiv_2204_02469/OffDiagonal.lean) and [`schattenNorm_add_conjTranspose_le_two_mul_pNumericalRadius`](Papers/arxiv_2204_02469/OffDiagonal.lean).

### 4. Formalization Notes on the Standing `1 ≤ p` Norm Assumption

- **Off-diagonal bounds (Theorem 3.2, `main.tex` lines 438–448) and triangle refinement (Theorem 4.1, `main.tex` lines 777–786)**: Although the displayed statements write `"for all p"`, the paper studies the Schatten `p`-norm (`1 ≤ p`), and the proofs explicitly invoke the triangle inequality for `ω_p` (`main.tex` lines 475 and 546) and `‖·‖_p` (`main.tex` line 830). Extending `p` into the quasinorm range `0 < p < 1` violates both bounds of Theorem 3.2 and the upper bound of Theorem 4.1, as proved by [`theorem_3_2_lt_one_counterexamples`](Papers/arxiv_2204_02469/SharpnessWitnesses.lean) (at `p = 1 / 2`) and [`thm_4_2_lt_one_counterexample`](Papers/arxiv_2204_02469/SharpnessWitnesses.lean) (for every `0 < p < 1`; the declaration name preserves an earlier numbering of Theorem 4.1). The lower bound of Theorem 4.1 ([`schattenNorm_add_le_pNumericalRadius_offDiag`](Papers/arxiv_2204_02469/OffDiagonal.lean)) holds for all `0 < p`. Accordingly, [`pNumericalRadius_fromBlocks_offDiag_bounds`](Papers/arxiv_2204_02469/OffDiagonal.lean), [`pNumericalRadius_cartesian_offDiag_bounds`](Papers/arxiv_2204_02469/OffDiagonal.lean), and [`schattenNorm_add_refine_triangle`](Papers/arxiv_2204_02469/OffDiagonal.lean) explicitly assume `1 ≤ p`.
- **Unused variable in Lemma 1.3 (`main.tex`, line 179)**: `A` is bound alongside `B` without appearing in the statement; [`pNumericalRadius_fromBlocks_offDiag_self`](Papers/arxiv_2204_02469/BlockDiagonal.lean) omits the unused `A`.
