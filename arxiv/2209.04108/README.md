# The Binary Two-Up Sequence (`arXiv:2209.04108v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following minor typographic discrepancies appear in the compiled LaTeX source
(`A354169_11.tex`, `arXiv:2209.04108v1`) and are documented with Lean 4 counterexamples
and amended statements in `Papers/arxiv_2209_04108/`:

### 1. Theorem 6.1 (atoms of type `U`, lines 1093–1095): exponent `r` for `k ≥ 4`, `s = 7` at `k = 1`, `a(n + 2)`/`a(n + 3)`, and `u`

- **Source statement (`arXiv:2209.04108v1`, `A354169_11.tex` line 1095)**:
  For `k > 0`, `U(k)` begins at `n = 12 μ(k + 1) - 3` with `a(n) = 2^r + 2^s`, where
  `r = 2 μ(k + 1) - 1` and `s = 11` (`k` even) or `15` (`k` odd);
  `a(n + 1) = 2^t` (`t = 8 μ(k + 1) - 1`), `a(n + 2) = a(n + 1) + 1`, `a(n + 3) = a(n + 1) + 2`;
  and the next term is `2^u + 2^v` with `u = 2 μ(k + 3) - 1`, `v = 2 μ(k + 3) + 1`.
- **Note**:
  1. While `r = 2 μ(k + 1) - 1` holds for `k ∈ {1, 2, 3}` (giving `r = 3, 5, 7`, which matches the
     paper's own worked example `a(45) = 2^{15} + 2^7` for `k = 3` on line 1101), for all `k ≥ 4`
     the exponent `r` is `4 μ(k + 1) - 1` (giving `r = 23, 31, 47, 63, ...` for `k = 4, 5, 6, 7, ...`).
     Since `μ(k + 1) = 2 μ(k - 1)` for `k ≥ 4`, the step preceding `n_U = 12 μ(k + 1) - 3` is
     `n_U - 1 = 12 μ(k + 1) - 4 = 2 (12 μ(k - 1) - 2)`, so bit `r = 8 μ(k - 1) - 1 = 4 μ(k + 1) - 1`
     is freed at `n_U - 1` from `a(12 μ(k - 1) - 2) = 2^{8 μ(k - 1) - 1}`, the second term of
     `U(k - 2)`. For `k ≥ 10` (with `x = μ(k - 1) - 1`), `8x + 7 = 8 μ(k - 1) - 1 = 4 μ(k + 1) - 1`,
     matching the next-term formula `[s, 8x + 7]` after `X(k)` in Theorem 6.2. Meanwhile,
     `2 μ(k + 1) - 1` equals `s` for `k ∈ {4, 5}` (`11` and `15`) and `4 μ(k - 1) - 1` (already
     used as the upper bit `r` of `U(k - 2)`) for `k ≥ 6`.
     As a direct consequence (affecting Section 6.5, line 1213), `U(k)` has no point on the
     `log₂ a(n) ≈ n / 6` line: for all `k ≥ 1`, `a(n)` lies on `n / 3` (`n / 3 ≤ log₂ a(n) < n / 3 + 1`)
     and `a(n + 1), a(n + 2), a(n + 3)` lie on `2n / 3` (`atom_U_log_slope_bounds`).
  2. At `k = 1`, `s = 7` rather than `15` (`a(21) = 2^3 + 2^7 = 136`, matching Table 7 in the
     paper).
  3. The terms `a(n + 2)` and `a(n + 3)` are `2^{t + 1}` and `2^{t + 2}` (the source omits the
     exponentiation, writing `a(n + 1) + 1` and `a(n + 1) + 2`).
  4. The lower exponent of the next term `a(n + 4)` is `u = 2 μ(k + 3)` rather than
     `2 μ(k + 3) - 1` (matching `a(49) = 2^{16} + 2^{17}` in the paper's `k = 3` example).
- **Lean witness & repair (`Papers/arxiv_2209_04108/Spectra.lean`)**:
  - `erratum_thU_counterexample_k1` witnesses all four discrepancies at `k = 1` (`n = 21`):
    `a(21) = 2^3 + 2^7 = 136 ≠ 2^3 + 2^{15}`, `a(23) = 2^{16} ≠ a(22) + 1`,
    `a(24) = 2^{17} ≠ a(22) + 2`, and `a(25) = 2^8 + 2^9 = 768 ≠ 2^7 + 2^9 = 640`.
  - `erratum_thU_counterexample_k4` shows that at `k = 4` (`n = 69`), `a(69) = 2^{23} + 2^{11}`,
    whereas `2 μ(5) - 1 = 11` would give `2^{11} + 2^{11} = 2^{12}`.
  - `theorem_6_2_atom_U` (Lean identifier retains `6_2`) formalizes the amended formula with
    `r = if k ≤ 3 then 2 * muSeq (k + 1) - 1 else 4 * muSeq (k + 1) - 1`,
    `s = if k = 1 then 7 else if k % 2 = 0 then 11 else 15`, `a(n + 2) = 2^{t + 1}`,
    `a(n + 3) = 2^{t + 2}`, and `u = 2 * muSeq (k + 3)`, and `atom_U_log_slope_bounds` proves the
    resulting `1/3` and `2/3` log-plot slopes for `U(k)`.

### 2. Theorem 6.2 (atoms of type `X`, lines 1117–1119): `a(n + 5) = [16x + 13]` and `a(n + 7) = [16x + 14]`

- **Source statement (`arXiv:2209.04108v1`, `A354169_11.tex` line 1119)**:
  For `k ≥ 10` (`n = 12 μ(k + 1) - 11`, `x = μ(k - 1) - 1`), the text writes
  `a(n + 4) = [x, 8x + 6]`, `a(n + 5) = [16x + 14]`, `a(n + 6) = [2x + 1, 4x + 3]`,
  `a(n + 7) = [16x + 15]`.
- **Note**:
  Every weight-`1` term in `X(k)` advances the running power of `2` by `1`:
  `a(n + 1) = [16x + 10]`, `a(n + 2) = [16x + 11]`, `a(n + 3) = [16x + 12]`, so
  `a(n + 5) = [16x + 13]` and `a(n + 7) = [16x + 14]` (and `U(k)` immediately following at
  `n + 8` continues with `[16x + 15]`, `[16x + 16]`, `[16x + 17]`). The paper's own worked
  example for `X(10)` (`n = 565`, `x = 23`, lines 1125–1127) confirms the true values:
  `a(570) = [381] = [16·23 + 13]` and `a(572) = [382] = [16·23 + 14]`.
- **Lean witness & repair (`Papers/arxiv_2209_04108/Spectra.lean`)**:
  - `erratum_thX_counterexample` proves at `k = 10` (`n = 565`, `x = 23`) that
    `a(570) = 2^{381} ≠ 2^{382}` and `a(572) = 2^{382} ≠ 2^{383}`.
  - `theorem_6_3_atom_X` (Lean identifier retains `6_3`) formalizes the amended formula with
    `a(n + 5) = [16x + 13]` and `a(n + 7) = [16x + 14]`.

### 3. Theorem 7.1 (generating function of weight-2 indices, line 1253): exponent of `x` multiplying `P_{XU}`

- **Source statement (`arXiv:2209.04108v1`, `A354169_11.tex` line 1253)**:
  Inside the `k`-th summand of Theorem 7.1, the term multiplying `P_{XU}` is printed as
  `x^{12 \cdot 2^{k-1} - 1} P_{XU}`.
- **Note**:
  The `k`-th block `R(k)` (`k ≥ 1`) has `2^{k-1} - 1` copies of `V W` (each of length `12`)
  before `X U` in each half-block, so the relative offset of `X U` inside the half-block is
  `12(2^{k-1} - 1) = 12 \cdot 2^{k-1} - 12`, not `12 \cdot 2^{k-1} - 1`. The paper's own worked
  expansions for `k = 1` and `k = 2` on lines 1287 and 1293 confirm this: at `k = 1` the factor
  before `P_{XU}` is `1 = x^0` (not `x^{11}`), and at `k = 2` it is `x^{12}` (not `x^{23}`).
- **Lean witness & repair (`Papers/arxiv_2209_04108/SubsidiarySequences.lean`)**:
  - `erratum_theorem_7_1_counterexample` proves that at `x = 1/2` (`|x| < 1`), the unamended
    `k = 1` summand differs from the true `k = 1` block sum `((weightTwoBlockR 1).map (x ^ ·)).sum`,
    and `erratum_theorem_7_1_series_counterexample` proves that the full unamended infinite series
    differs from `P(1/2) = ∑_{n=1}^{∞} (1/2)^{τ(n)}`.
  - `theorem_7_1_generating_function_real` and `theorem_7_1_generating_function_powerSeries`
    formalize the amended identity with exponent `12 * (2 ^ (k - 1) - 1)`.

## Source & Attribution

- **Title**: *The Binary Two-Up Sequence*
- **Author(s)**: Michael De Vlieger, Thomas Scheuerle, Rémy Sigrist, N. J. A. Sloane, Walter Trump
- **Copyright**: Copyright © 2022 Michael De Vlieger, Thomas Scheuerle, Rémy Sigrist, N. J. A. Sloane, Walter Trump (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.04108 (`arXiv:2209.04108`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of
*The Binary Two-Up Sequence* (`arXiv:2209.04108v1`, compiled source `A354169_11.tex`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The Binary Two-Up Sequence `A = (a(0), a(1), a(2), ...)` (OEIS `A354169`) is defined by
`a(0) = 0`, `a(1) = 1`, `a(2) = 2`, and for `n ≥ 3`, `a(n)` is the smallest positive integer not
already in `{a(0), ..., a(n - 1)}` whose binary expansion shares no `1`-bits (`BinPerp`) with
`a(⌈n / 2⌉), ..., a(n - 1)`. Using the log-file decomposition (`Aw` / `Fw`), the five atom words
`T, U, V, W, X`, and the three local inflation rules `V → V W`, `W → V W`, and `X U → V W X U`,
the formalization proves:

1. **Main Structure Theorem (Theorem 4.1) and Corollary 4.2**:
   `A` decomposes into the infinite concatenation of atom blocks `S R(1) R(2) R(3) ⋯` where
   `S = T U V W U` (`24` terms) and `R(k) = ((V W)^{2^{k-1} - 1} X U)^2` (`12 · 2^k` terms).
   Consequently every term `a(n)` (`n ≥ 1`) has Hamming weight `1` or `2`, weight-`2` terms occur
   only at odd indices and never consecutively, and after `a(4)` at most three weight-`1` terms
   occur consecutively.
2. **Explicit Atom Spectra (Theorems 6.1–6.4, for `U`, `X`, `V`, and `W`)**:
   Exact closed-form exponent formulas for every term of `U(k)`, `X(k)`, `V(k, j)`, and `W(k, j)`,
   including the fifth-term recursion for `W(k, j)` and the two-line asymptotic log-plot behavior
   (`log₂ a(n) ≈ n / 3` and `2n / 3`, with isolated points from `X(k)` at `a(n + 6)` along `n / 6`,
   while all terms of `U(k)` lie on `n / 3` and `2n / 3`).
3. **Generating Functions for Subsidiary Sequences (Theorem 7.1, Corollary 7.2, Corollary 7.3)**:
   Both formal power series (`PowerSeries ℤ`) and convergent real-analytic (`|x| < 1`) generating
   functions for `τ(n)` (`A354798`, indices of weight-`2` terms), `σ(n)` (`A354767`, indices of
   weight-`1` terms), and `ω(n)` (`A355150`, Hamming weights), as well as the exponent sequences
   `e(i)` (`A354773`) and `f(i)` (`A354774`).

Three minor formula typos in the compiled LaTeX source (`Theorem 6.1`, `Theorem 6.2`, and
`Theorem 7.1`) are documented in `## Formalization Notes` together with formal Lean counterexamples
and amended theorems.

## Module Structure

All declarations are encapsulated inside `namespace Papers.arxiv_2209_04108.BinaryTwoUp` and
organized across the modules under [Papers/arxiv_2209_04108/](Papers/arxiv_2209_04108/):

| Paper Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Section 1 & Definition 4 (`A354169`) | [Defs.lean](Papers/arxiv_2209_04108/Defs.lean) | `BinPerp`, `binaryTwoUp`, `binaryTwoUp_injective` |
| Section 3.1–3.2 (Construction Log & Free Bits) | [Defs.lean](Papers/arxiv_2209_04108/Defs.lean) | `LogEntry`, `freeBitsAfter`, `nextExp`, `IsNewFreeSum` |
| Section 3.3 (Atoms & Codes) | [Defs.lean](Papers/arxiv_2209_04108/Defs.lean) | `AtomType` (`T, U, V, W, X`), `IsAtomAt`, `MatchesAtomWord` |
| Section 1 & 4 (`A029744`) | [MuSeq.lean](Papers/arxiv_2209_04108/MuSeq.lean) | `muSeq`, `muSeq_add_two`, `muSeq_two_mul`, `muSeq_two_mul_add_one` |
| Section 3.2–3.3 & 4.2 (Base Prefix `a(0)..a(96)`) | [BasePrefix.lean](Papers/arxiv_2209_04108/BasePrefix.lean) | `wordS`, `wordR`, `matchesAtomWord_wordPrefix_one`, `matchesAtomWord_wordPrefix_two` |
| Section 4.1–4.2 & Appendix (`V → VW`, `W → VW`, `XU → VWXU`) | [LocalRules.lean](Papers/arxiv_2209_04108/LocalRules.lean) | `local_six_to_VW`, `local_XU_to_VWXU`, `LocalBoundaryAt` |
| Theorem 4.1, Corollary 4.2, Section 5 | [MainTheorem.lean](Papers/arxiv_2209_04108/MainTheorem.lean) | `matchesAtomWord_wordPrefix`, `atomType`, `atomStart`, `cor1_weight_one_or_two`, `cor1_weight_two_odd`, `cor1_at_most_three_consecutive_weight_one` |
| Section 6 (Block-Level Spectral Induction) | [BlockSpectra.lean](Papers/arxiv_2209_04108/BlockSpectra.lean) | `XUSpectrumAt`, `HalfBlockSpectra`, `BlockSpectra`, `blockSpectra` |
| Theorems 6.1–6.4 (`U`, `X`, `V`, `W` Spectra) | [Spectra.lean](Papers/arxiv_2209_04108/Spectra.lean) | `theorem_6_2_atom_U`, `theorem_6_3_atom_X`, `theorem_6_4_atom_V_zero`, `theorem_6_4_atom_V_pos`, `theorem_6_5_fifth_term_origin`, `theorem_6_5_atom_W`, `atom_X_sixth_term_log_ratio`, `atom_U_log_slope_bounds` |
| Section 7 (Theorem 7.1, Corollaries 7.2 & 7.3) | [SubsidiarySequences.lean](Papers/arxiv_2209_04108/SubsidiarySequences.lean) | `tauSeq`, `sigmaSeq`, `omegaSeq`, `wt2LowerExp`, `wt2UpperExp`, `theorem_7_1_generating_function_real`, `theorem_7_1_generating_function_powerSeries`, `corollary_7_2_weight_one_gf`, `corollary_7_3_weights_gf` |
