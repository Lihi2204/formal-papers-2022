# Fast Number Parsing Without Fallback (`arXiv:2212.06644v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of:

> Noble Mushtak and Daniel Lemire, *Fast Number Parsing Without Fallback*, Software: Practice and
> Experience 53(7), 1467–1471 (2023), `arXiv:2212.06644v2`.
> Informal source: `shortfastfloat.tex`.

## Source & Attribution

- **Title**: *Fast Number Parsing Without Fallback*
- **Author(s)**: Noble Mushtak, Daniel Lemire
- **Copyright**: Copyright © 2023 Noble Mushtak, Daniel Lemire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.06644 (`arXiv:2212.06644v2`); DOI: https://doi.org/10.1002/spe.3198; Software: Practice and Experience 53 (7), 1467-1471, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

Lemire's `fast_float` decimal-to-binary floating-point parser normalizes an integer decimal
significand $w \in [1, 2^{64})$ (covering all positive integers with at most 19 decimal digits,
$w < 10^{19} < 2^{64}$) to $v = 2^l w \in [2^{63}, 2^{64})$ and computes the upper 128 bits
$z = \lfloor (T[q] \cdot v) / 2^{64} \rfloor$ of its 192-bit product with a precomputed 128-bit
power or reciprocal of five $T[q]$ for $q \in [-342, 308]$. Originally, `fast_float` guarded against
potential rounding ambiguity via a fallback branch triggered when $q \notin [-27, 55]$ and the
bottom 73 bits (for 64-bit IEEE-754 floats) or bottom 102 bits (for 32-bit IEEE-754 floats) of $z$
are all `1` bits.

This formalization proves every mathematical claim, lemma, proposition, theorem, and exhaustive
continued-fraction verification in the paper under standard Lean axioms (`namespace
Papers.arxiv_2212_06644`, backed by canonical `PaperLib` foundations in
`PaperLib.NumericalAnalysis.FloatingPoint.BinaryDecimalConversion` and
`PaperLib.Algebra.ContinuedFractions.RationalConvergent`):

1. **Decimal Range, IEEE-754 Formats & Bitwise Fallback Reductions (`Defs.lean`, `AlgorithmTable.lean`)**:
   - Proves the 19-digit bound $10^{19} < 2^{64}$ (`ten_pow_19_lt_two_pow_64`), the decimal
     underflow bounds $w \times 10^{-343} < 2^{-1075} = \tfrac{1}{2} \mathrm{smallestSubnormal}(\mathrm{binary64})$
     for all $w < 2^{64}$ (`mul_ten_zpow_neg_343_lt`,
     `mul_ten_zpow_neg_343_lt_half_smallestSubnormal_binary64`,
     `eq_zero_of_isFiniteBinaryFloat_binary64_le_mul_ten_zpow`,
     `dist_zero_lt_dist_of_isFiniteBinaryFloat_binary64_ne_zero`), the overflow bound for
     $q > 308$ (`largestFinite_binary64_lt_mul_ten_zpow_of_gt`,
     `not_isFiniteBinaryFloat_mul_ten_zpow_of_gt`), and the factoring identity
     $m \times 10^q = (m \times 5^q) \times 2^q$ (`mul_ten_zpow_eq_mul_five_zpow_mul_two_zpow`).
   - Formalizes Algorithm 1 (`leadingZeros64`, `normalizeSignificand64`, `truncatedProduct128`,
     `binarySignificand64`, `binarySignificand32`, `needsFallback64`, `needsFallback32`,
     `computeSignificandWithFallback64`, `computeSignificandNoFallback64`,
     `computeSignificandWithFallback32`, `computeSignificandNoFallback32`) on canonical
     `FloatingPoint.BinaryFormat` carriers (`binary64Format`, `binary32Format`).
   - Proves that the 32-bit fallback check implies the 64-bit fallback check
     (`needsFallback32_imp_needsFallback64`) and that $z \bmod 2^{73} = 2^{73} - 1$ is equivalent to
     $(T[q] \cdot v) \bmod 2^{137} \ge 2^{137} - 2^{64}$
     (`truncatedProduct128_emod_two_pow_73_eq_iff`).
   - Exports both Lemire's rounded 128-bit table `lemireTable` (Lemire 2021, Appendix B) and the
     unrounded floor-truncated table `truncatedPowerFiveTable`.

2. **Continued-Fraction Reduction & Modulo-$2^{137}$ Rescaling (`ConvergentRescale.lean`)**:
   - Proves Theorem 1 (Legendre's rational-approximation theorem) for arbitrary (possibly unreduced)
     integer fractions $p / q$ with $q > 0$ (`exists_convs_eq_div_of_abs_sub_lt`,
     `exists_convergent_eq_div_of_abs_sub_lt`).
   - Proves Lemma 2 (`exists_convs_of_emod_two_pow_ge`,
     `exists_convs_real_floor_of_emod_two_pow_ge`), showing that any $0 < v < 2^{64}$ satisfying
     $(t \cdot v) \bmod 2^{137} \ge 2^{137} - 2^{64}$ yields a continued-fraction convergent
     $(1 + \lfloor t v / 2^{137} \rfloor) / v$ of $t / 2^{137}$.
   - Proves Lemma 3 (`mul_ediv_gcd_emod_two_pow`, `mul_ediv_gcd_emod_two_pow_rat`) and its
     rescaling lower bounds (`sub_ediv_gcd_le_mul_ediv_gcd_emod`,
     `two_pow_sub_le_mul_ediv_gcd_emod`).
   - Proves Proposition 4 (`exists_pos_lt_two_pow_emod_ge_iff`,
     `exists_pos_lt_two_pow_emod_ge_iff_convs_den`), reducing the search over all $2^{64}$
     significands to simplified continued-fraction convergents $p' / q'$ of $t / 2^{137}$ with
     $0 < q' < 2^{64}$.
   - Proves soundness and completeness of the executable Euclidean convergent denominator checker
     `noFallbackConvergentCheck` (`noFallbackConvergentCheck_eq_true_iff`) and verifies joint
     intended-domain satisfiability with nontrivial rescaling factor $d = 2^{54}$
     (`fallback_witness_example`).

3. **Exhaustive Standard Lean Axioms No-Fallback Proof (`NoFallback.lean`)**:
   - Certifies via kernel `decide` (with fuel-bounded `fastPow` and `fastLog2` proved equal to
     standard exponentiation and `Nat.log2`, zero `native_decide`) that across all 651 exponents
     $q \in [-342, 308]$:
     - `lemireTable q < 2 ^ 128` (`lemireTable_lt_two_pow_128`);
     - no convergent of `lemireTable q / 2 ^ 137` with denominator $< 2^{64}$ hits
       $[2^{137} - 2^{64}, 2^{137})$ (`lemireTable_no_bad_convergent`), so
       `(lemireTable q * v) % 2 ^ 137 < 2 ^ 137 - 2 ^ 64` for all $1 \le v < 2^{64}$
       (`lemireTable_mul_emod_lt`), even inside $[-27, 55]$;
     - the unrounded `truncatedPowerFiveTable` satisfies the same bound on
       $[-342, 308] \setminus [-27, -1]$ (`truncatedPowerFiveTable_mul_emod_lt`);
     - consequently, for both `lemireTable` and `truncatedPowerFiveTable`, neither the 64-bit nor
       the 32-bit fallback branch of Algorithm 1 is ever entered for any $1 \le w < 2^{64}$ (and
       in particular any 19-digit integer $1 \le w < 10^{19}$) and $-342 \le q \le 308$
       (`not_needsFallback64_lemireTable`, `not_needsFallback32_lemireTable`,
       `computeSignificandWithFallback64_lemireTable`,
       `computeSignificandWithFallback32_lemireTable`, their `*_of_lt_ten_pow_19` specializations,
       and their `truncatedPowerFiveTable` counterparts).

## Formalization Notes

All mathematical claims in `shortfastfloat.tex`—Algorithm 1, Theorem 1 (Legendre's theorem),
Lemma 2 (modular convergent criterion), Lemma 3 (gcd rescaling identity), Proposition 4 (reduction
to simplified convergents), and the exhaustive continued-fraction verification over
$q \in [-342, 308]$—are formalized directly without substantive adjustments or source discrepancies.
Table 1 in `shortfastfloat.tex` reports empirical CPU instruction and cycle benchmarks from
`simple_fastfloat_benchmark`, which is non-mathematical experimental data outside the scope of
formal proof.
