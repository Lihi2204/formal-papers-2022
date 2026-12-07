# Formalization of `arXiv:2208.14354v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Philipp Sibbertsen, Timm Lampert, Karsten Müller, and Michael Taktikos,
*"Roth's Theorem implies a Weakened Version of the ABC Conjecture for Special Cases"*
(`arXiv:2208.14354v1`), proved in full under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using `Mathlib` and `TauCeti` (including `TauCeti`'s formalization of Roth's
theorem, `TauCeti.AbcConjecture`, and `Real.convergent`). Compiled source coverage spans
`main.tex` lines 1–498 (`\end{document}` at line 498). Three
minor claim/table discrepancies (witnessed and repaired in Lean) and one proof-text sign-label swap
observed in the source preprint are documented under [`## Formalization Notes`](#formalization-notes).

## Source & Attribution

- **Title**: *Roth's Theorem implies a Weakened Version of the ABC Conjecture for Special Cases*
- **Author(s)**: Philipp Sibbertsen, Timm Lampert, Karsten Müller, Michael Taktikos
- **Copyright**: Copyright © 2022 Philipp Sibbertsen, Timm Lampert, Karsten Müller, Michael Taktikos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14354 (`arXiv:2208.14354v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Notes on minor statement and typographic discrepancies observed while formalizing the compiled
source `main.tex` (lines 1–498, `arXiv:2208.14354v1`) under
standard Lean axioms:

1. **Quadratic discrepancy `dₙ = k qₙ² - pₙ²` need not equal `±1` (`main.tex:281-308`, `arXiv:2208.14354v1`)**
   - *Source text*: In the proof illustration for quadratic irrationals `√k`, `main.tex:281` states:
     *"In these cases all $d_n$ are 1 or -1."*
   - *Counterexample*: For general non-square integers `k ≥ 2`, `dₙ` need not lie in `{1, -1}`.
     Taking `k = 3` (`Papers.arxiv_2208_14354.quadratic_sqrtThree_irrational`), the `0`-th
     convergent of `√3` is `p₀ / q₀ = 1 / 1`, giving `d₀ = 3 · 1² - 1² = 2`
     (`Papers.arxiv_2208_14354.quadratic_sqrtThree_n0`), refuting the universal claim in
     `Papers.arxiv_2208_14354.quadratic_discriminantTerm_pm_one_false`.
   - *Repair*: Every irrational quadratic root `√k` (`k ≥ 2`) satisfies the uniform bound
     `1 ≤ |dₙ| < 2 √k + 1` (`Papers.arxiv_2208_14354.abs_discriminantTerm_quadratic_lt`), from
     which `secondQuality 2 k n → 1` (`Papers.arxiv_2208_14354.tendsto_secondQuality_quadratic_one`)
     and `WNEABCForRoot 2 k` (`Papers.arxiv_2208_14354.wneabcForRoot_quadratic`) follow without
     assuming `|dₙ| = 1`.

2. **Reyssat's ABC equation (`main.tex:230`, `main.tex:251`, Table 1, `arXiv:2208.14354v1`)**
   - *Source text*: Both `main.tex:230` and Table 1 (`main.tex:251`) print `$2 + 23^5 = 9^5 \cdot 109$`.
   - *Discrepancy and repair*: `2 + 23^5 = 6436345 ≠ 6436341 = 9^5 · 109`
     (`Papers.arxiv_2208_14354.reyssat_printed_eq_false`). The second and third terms are swapped;
     the true identity is `2 + 9^5 · 109 = 23^5` (`Papers.arxiv_2208_14354.reyssat_true_eq`,
     matching `Papers.arxiv_2208_14354.reyssat_isAbcHit` and the `3`-rd convergent `23 / 9` of
     `109 ^ (1 / 5)` with `d₃ = -2` in `Papers.arxiv_2208_14354.reyssat_convergent_three`).

3. **Bonse's ABC equation (`main.tex:252`, Table 1, `arXiv:2208.14354v1`)**
   - *Source text*: Table 1 (`main.tex:252`) prints
     `$5^{56} \cdot 245983 = 2^{15} 3^{77} \cdot 11 \cdot 173 + 2543^4 \cdot 182587 \cdot 2802983$`.
   - *Discrepancy and repair*: As printed, the right-hand side is strictly smaller than the
     left-hand side (`Papers.arxiv_2208_14354.bonse_printed_eq_false`) because the prime factor
     `85813163` was omitted from the second summand. Restoring this factor yields the exact
     identity `5^56 · 245983 = 2^15 · 3^77 · 11 · 173 + 2543^4 · 182587 · 2802983 · 85813163`
     (`Papers.arxiv_2208_14354.bonse_true_eq`).

4. **Transposed sign cases in proof text for `2 ^ (1 / 3)` (`main.tex:345-354`, `main.tex:402-403`, `arXiv:2208.14354v1`)**
   - *Source text*: At `main.tex:345-354`, the proof assumes `dₙ > 0` while writing
     `ln(pₙ³) / ln(2 pₙ qₙ dₙ) > 1` (using `pₙ³` rather than `2 qₙ³`); at `main.tex:402-403`,
     the inequalities `2 qₙ³ < 2 L pₙ qₙ |dₙ|` and `pₙ³ < 2 L pₙ qₙ dₙ` have the `dₙ < 0` and
     `dₙ > 0` labels swapped relative to the definition of resulting equations (`main.tex:239-241`).
   - *Resolution*: Both formal theorems (`Papers.arxiv_2208_14354.cubeRootTwo_isSecondQualityAbcHit_of_partQuot_gt_six`
     and `Papers.arxiv_2208_14354.cubeRootTwo_wneabc`) hold for both signs of `dₙ`, and their
     formalized proofs treat both branches directly under the exact definition of `resultingSum`
     and `secondQuality`.

## Module Map

- [`Papers/arxiv_2208_14354.lean`](Papers/arxiv_2208_14354/): root export module.
- [`Defs.lean`](Papers/arxiv_2208_14354/Defs.lean): radicals (`rad`), strict/weakened ABC formulations
  (`AbcConjectureStrict`, `WEABCAt`, `WEABC`, `WNEABC`), hit qualities (`firstQuality`,
  `secondQuality`, `thirdQualitySqrtTwo`), convergents (`convNum`, `convDen`, `partQuot`,
  `completeQuot`), and resulting equations (`discriminantTerm`, `resultingTriple`,
  `resultingBaseProd`, `resultingSum`, `WNEABCForRoot`).
- [`BasicInequalities.lean`](Papers/arxiv_2208_14354/BasicInequalities.lean): equivalence `AbcConjectureStrict ↔
  TauCeti.AbcConjecture`, Fermat's Last Theorem for `n ≥ 6` from `WEABCAt 1 1`, rational-bound
  extraction from Roth's theorem (`roth_theorem_rational_bound`,
  `roth_theorem_irrational_bound`), `secondQuality ≤ firstQuality`, and the `limsup`
  characterization `wneabcForRoot_iff_limsup_secondQuality_le_one`.
- [`ContinuedFractionIdentities.lean`](Papers/arxiv_2208_14354/ContinuedFractionIdentities.lean): continuant
  recurrences, exact error formulas (`sub_convergent_eq_completeQuot`), alternating sign
  properties (`sign_sub_convergent`, `sign_discriminantTerm`), and Roth lower bounds on
  `qₙ^ε / bₙ₊₁` and `pₙ^ε / bₙ₊₁` (`roth_den_ratio_bounded_below`, `roth_ratio_bounded_below`,
  `roth_ratio_add_two_bounded_below`).
- [`BombieriVanDerPoorten.lean`](Papers/arxiv_2208_14354/BombieriVanDerPoorten.lean): general polynomial `O(1 / qₙ²)`
  Bombieri–van der Poorten bound (`bombieri_van_der_poorten_poly_bound`), explicit root bound
  (`bombieri_van_der_poorten_rootVal_bound`), and sharp `2 ^ (1 / 3)` continued-fraction
  estimates (`cubeRootTwo_partQuot_lt_of_pos`, `cubeRootTwo_three_mul_sq_div_lt_add_two`).
- [`QuadraticAndSqrtTwo.lean`](Papers/arxiv_2208_14354/QuadraticAndSqrtTwo.lean): quadratic case `s = 2` (including the
  `k = 3` counterexample to `dₙ ∈ {1, -1}` and the sharp bound `|dₙ| < 2√k + 1` yielding
  `secondQuality 2 k n → 1` and `WNEABCForRoot 2 k`), plus the `√2` recurrences, parity,
  coprime Pell triples, and strict monotonic convergence of `thirdQualitySqrtTwo` to `1` from
  `ln 9 / ln 6 ∈ (1.226, 1.227)`.
- [`MainTheorem.lean`](Papers/arxiv_2208_14354/MainTheorem.lean): second-quality ABC hit criterion `bₙ₊₁ > 6` for
  `2 ^ (1 / 3)` (and explicit witness at `n = 8`), `WNEABCForRoot 3 2` (both the conditional
  `ε = 0` bounded-quotient case and the unconditional `ε > 0` proof), the general main theorem
  (`maintheorem`, `maintheorem_resultingTriple`) for all `s ≥ 2` and non-`s`-th-power `k`, and
  verification witnesses for the Table 1 equations (Reyssat, Bonse, De Weger).
