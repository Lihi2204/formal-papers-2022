# New Formulas for the Riemann Zeta Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aditya Akula and Ghaith Hiary, *"New Formulas for the Riemann Zeta Function"* (`arXiv:2207.06552v1`, submitted 13 July 2022).

## Source & Attribution

- **Title**: *New Formulas for the Riemann Zeta Function*
- **Author(s)**: Aditya Akula, Ghaith Hiary
- **Copyright**: Copyright © 2022 Aditya Akula, Ghaith Hiary (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.06552 (`arXiv:2207.06552v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized theorems are proved in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

The formalization covers all mathematical constructions, theorems, proofs, and concrete parameter families in Sections 1–4.1 of `arXiv:2207.06552v1`:

- **Core definitions and algebraic reduction** (`Defs.lean`): increasing divisor enumeration `d_1 < ... < d_{d(m)}` (`divisorOrderEmb`, `divisorAt`), `m`-periodic divisor-sum weights `b_k = ∑_{d_j ∣ k} a_j` (`divisorSumWeights`, `divisorWeightsVec`) together with injectivity `divisorWeightsVec_injective`, the `d(m) × m` moment-vanishing matrix `B` (`vanishingMatrix`, `VanishesLowMoments`, `vanishesLowMoments_iff_nonpos_int`), the `d(m) × d(m)` Akula–Hiary matrix `A` (`akulaHiaryMatrix`), the identity `B *ᵥ b(a) = A *ᵥ a`, the block inner sum (`innerBlockSum`), the continued series `Z_m(s)` (`akulaHiarySeries`), the finite divisor Dirichlet polynomial `∑ a_j d_j^{-s}` (`divisorDirichletPoly`), and the truncation tail bound `𝒯(s, N)` (`truncationTailBound`).
- **Binomial Taylor expansion** (`BinomialTaylor.lean`): exact power series expansion of `(1 + z)^{-s}` on `‖z‖ < 1`, uniform geometric decay bounds on closed discs, vanishing at nonpositive integers, and arithmetic-geometric tail estimates.
- **Singularity classification of `A`** (`MatrixSingularity.lean`, Section 2.4): closed-form power-sum formulas for the first four rows of `A`, the explicit left-kernel vector `[0, m^2, -3m, 2, 0, ...]` when `d(m) ≥ 4`, existence of nonzero `a` and `b = divisorWeightsVec m a` when `d(m) ≥ 4`, and the full classification `det(A) = 0 ↔ d(m) ≥ 4` over characteristic-zero fields via explicit `1 × 1`, `2 × 2` (`m = p`), and `3 × 3` (`m = p^2`) determinant formulas and kernel triviality for `d(m) < 4`.
- **Convergence, analytic continuation, and pole cancellation** (`Convergence.lean`, Sections 2.1–2.3): polynomial vanishing of inner blocks at nonpositive integers `s = -r` (`0 ≤ r < d(m)`), absolute convergence and analyticity of `Z_m(s)` on `{s : ℂ | 2 - d(m) < s.re}` when low moments vanish (`Theorem 2.1`), Dirichlet series rearrangement on `{s : ℂ | 1 < s.re}`, the analytic continuation identity `ζ(s) · ∑ a_j d_j^{-s} = Z_m(s)` on `{s : ℂ | 2 - d(m) < s.re} \ {1}` (recording the explicit `s ≠ 1` pole guard), the division formula for `ζ(s)` away from zeros of the divisor Dirichlet polynomial (plus eventual non-vanishing for large real `s`), pole cancellation at `s = 1` yielding `Z_m(1) = -∑ a_j (log d_j) / d_j`, and the removable-singularity extension across `s = 1`.
- **Truncation error analysis and main existence formula** (`ErrorAnalysis.lean`, Sections 2.4 and 4.1): improper integral evaluation matching `𝒯(s, N)`, strict integral-sum comparisons, exact norm factorization of the leading Taylor term, upper bounds for both the leading Taylor sum and higher-order Taylor remainder in terms of `𝒯(s, N)`, critical-line (`Re(s) = 1/2`) specializations and scaling exponent identity `κ^{d(m) - 1/2} = η`, and the unified existence theorem `exists_akulaHiary_formula_of_four_le` for all `1 ≤ m` with `4 ≤ d(m)`.
- **Concrete examples and critical-line non-vacuity** (`Examples.lean`, Sections 1, 2.1, 3, and 4):
  - `m = 2`: bridge to the Dirichlet eta series (`Re(s) > 0`, `Z_2(1) = log 2`, and `det(A_2) = 1 ≠ 0`);
  - `m = 6`: explicit 2-dimensional kernel basis of `B_6`, `a_6 = [1, -5, 5, -1]^T`, `Z_6(s)` on `Re(s) > -2`, exact pole value `Z_6(1) = (8/3) log 2 - (3/2) log 3 ≠ 0`, critical-line non-vanishing at `s = 1/2`, scaling exponent `2/7`, and unconditional joint-hypothesis critical-line non-vacuity witness `nonvacuous_akulaHiary_critical_line_witness`;
  - `m = 24`: explicit `8 × 8` matrix `A_{24}`, exact row-reduced echelon form via an explicit invertible left multiplier, Lean counterexample for the `(2, 6)` sign discrepancy in the displayed RREF (see `## Formalization Notes` below), `b_{16} = -868`, all 24 weights, `Z_{24}(s)` on `Re(s) > -6`, and scaling exponent `2/15`;
  - `m = 60`: kernel verification `A_{60} a_{60} = 0`, all 60 weights, `Z_{60}(s)` on `Re(s) > -10`, and scaling exponent `2/23`.

**Excluded empirical material**: The Mathematica timing/accuracy tables (Tables 1–4) and log-log plots (Figure 1) in Sections 1 and 4 are empirical numerical experiment outputs and are not formalized.

## Formalization Notes

- **Displayed RREF of `A_{24}`, entry `(2, 6)` sign (`main.tex:471-480`, `arXiv:2207.06552v1`, Section 3)**: In the displayed row-reduced echelon form of the `8 × 8` matrix `A_{24}` over `ℚ`, the `(2, 6)` entry (1-indexed; row `1`, column `5` in 0-indexed `Fin 8 × Fin 8`) is printed as `+91/4`, whereas exact row reduction over `ℚ` yields `-91/4`. All remaining entries of the displayed RREF—including columns `7` and `8` and the resulting kernel vector `c = [56, -407, 792, -517, 77, 0, -1, 0]^T`—are unaffected and exact. In `Papers/arxiv_2207_06552/Examples.lean`:
  - `Papers.arxiv_2207_06552.rref24Paper` encodes the displayed matrix (`+91 / 4`), and `Papers.arxiv_2207_06552.rref24Exact` encodes the exact RREF (`-91 / 4`).
  - `Papers.arxiv_2207_06552.rref24LeftMultiplier_mul_akulaHiaryMatrix24` (with invertible multiplier `rref24LeftMultiplier` and inverse `rref24LeftMultiplierInv`, `isUnit_rref24LeftMultiplier`) verifies `rref24LeftMultiplier * A_24 = rref24Exact`.
  - Under standard Lean axioms, `Papers.arxiv_2207_06552.not_exists_isUnit_mul_akulaHiaryMatrix24_eq_rref24Paper` proves that no invertible rational matrix `E` satisfies `E * A_24 = rref24Paper`, witnessed by `Papers.arxiv_2207_06552.w24Erratum = ![-3, -91 / 4, -47, 67 / 2, -29 / 4, 1, 0, 0]` (`rref24Paper_mulVec_w24Erratum`, `rref24Exact_mulVec_w24Erratum_ne_zero`, and `akulaHiaryMatrix_twentyFour_mulVec_w24Erratum_ne_zero`).
- **Minor index notes in Section 2.4 (`main.tex:402,429`, `arXiv:2207.06552v1`)**: Line `402` writes `j = 1, ..., m` for column indexing `j = 1, ..., d(m)` (formalized for all `j : Fin (Nat.divisors m).card` in `singularityLeftKernelVec_vecMul_akulaHiaryMatrix`), and line `429` lists `m = p` and `m = p^2` under `d(m) < 4` while omitting `m = 1` (`d(1) = 1`), which is included in `card_divisors_lt_four_iff` and `akulaHiaryMatrix_one_det_ne_zero`.

## Module Structure

| Module | Paper Section(s) | Key Declarations |
| :--- | :--- | :--- |
| [BinomialTaylor.lean](Papers/arxiv_2207_06552/BinomialTaylor.lean) | Section 2.2 | `taylorCoeff`, `hasSum_taylorCoeff_mul_pow`, `exists_const_norm_taylorCoeff_mul_pow_le`, `two_mul_sqrt_le_add_half` |
| [Defs.lean](Papers/arxiv_2207_06552/Defs.lean) | Sections 1, 2.1–2.3, 4.1 | `divisorAt`, `divisorSumWeights`, `divisorWeightsVec_injective`, `VanishesLowMoments`, `vanishesLowMoments_iff_nonpos_int`, `vanishingMatrix`, `akulaHiaryMatrix`, `akulaHiarySeries`, `divisorDirichletPoly`, `truncationTailBound` |
| [MatrixSingularity.lean](Papers/arxiv_2207_06552/MatrixSingularity.lean) | Section 2.4 | `singularityLeftKernelVec`, `singularityLeftKernelVec_vecMul_akulaHiaryMatrix`, `exists_ne_zero_divisorWeightsVec_vanishesLowMoments_of_four_le`, `card_divisors_lt_four_iff`, `akulaHiaryMatrix_det_eq_zero_iff` |
| [Convergence.lean](Papers/arxiv_2207_06552/Convergence.lean) | Sections 2.1–2.3 | `innerBlockSum_neg_nat_eq_zero`, `akulaHiarySeries_converges_and_analyticOnNhd`, `akulaHiarySeries_eq_riemannZeta_mul_divisorDirichletPoly`, `akulaHiarySeries_eq_riemannZeta_mul_divisorDirichletPoly_update`, `akulaHiarySeries_one_eq`, `exists_forall_ge_divisorDirichletPoly_ne_zero` |
| [ErrorAnalysis.lean](Papers/arxiv_2207_06552/ErrorAnalysis.lean) | Sections 2.4, 4.1 | `integral_Ioi_add_half_rpow_sub_one_eq_truncationTailBound`, `tsum_add_half_rpow_lt_truncationTailBound`, `norm_tsum_leading_taylorRemainderTerm_le`, `norm_riemannZeta_sub_partialSum_le`, `truncationTailBound_criticalLine_eq`, `exists_akulaHiary_formula_of_four_le` |
| [Examples.lean](Papers/arxiv_2207_06552/Examples.lean) | Sections 1, 2.1, 3, 4 | `akulaHiarySeries_two_eta_eq`, `ker_mulVecLin_vanishingMatrix_six_eq`, `divisorDirichletPoly_six_a6Vec_half_ne_zero`, `akulaHiarySeries_six_one_eq`, `nonvacuous_akulaHiary_critical_line_witness`, `rref24LeftMultiplier_mul_akulaHiaryMatrix24`, `not_exists_isUnit_mul_akulaHiaryMatrix24_eq_rref24Paper`, `divisorWeightsVec_twentyFour_a24Vec`, `divisorWeightsVec_sixty_a60Vec` |

## Verification

- Build: `lake build`
- Linter and axiom check: `lake exe runLinter --no-build`
- Module system check: `lake env .lake/build/bin/module-system 'Papers.arxiv_2207_06552'`
