# On the $c$-Differential Spectrum of Power Functions over Finite Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source of K. Zhang and H. D. Yan, *On the $c$-differential spectrum of power functions over finite fields* (`arXiv:2201.06172v1`), using the compiled PDF's shared numbering across theorems and lemmas (Lemmas 1–3, Theorem 4, Lemmas 5–6, Theorems 7–12, Lemma 13, Theorem 14, Lemma 15, Theorem 16).

### 1. Small-Parameter and Boundary Conditions

1. **Lemma 5(i) — dimension bound $n \ge 2$ for $c = 0$**:
   - *Source statement*: States that for a positive integer $n$, $F(x) = x^{2^n - 2}$ over $\mathbb{F}_{2^n}$ is $\mathrm{P}c\mathrm{N}$ when $c = 0$.
   - *Discrepancy*: When $n = 1$, $2^1 - 2 = 0$, so $F(x) = x^0 = 1$ is constant on $\mathbb{F}_2$ and has $0$-differential uniformity $2$ rather than $1$.
   - *Repair*: Theorem `isPcN_inv_charTwo_zero` in [`Papers/arxiv_2201_06172/InverseCharTwo.lean`](Papers/arxiv_2201_06172/InverseCharTwo.lean) includes the hypothesis `2 ≤ n`.

2. **Lemma 5(ii) and Theorem 7, case (i) — dimension bound $n \ge 3$ in characteristic $2$**:
   - *Source statement*: States that for $0, 1 \ne c \in \mathbb{F}_{2^n}$ with $\operatorname{Tr}_n(c) = \operatorname{Tr}_n(c^{-1}) = 1$, the inverse function $F(x) = x^{2^n - 2}$ is $\mathrm{AP}c\mathrm{N}$ (${}_c\Delta_F = 2$) with $c$-differential spectrum $\mathbb{S} = \{{}_c\omega_0 = 2^{n-1} - 2,\; {}_c\omega_1 = 4,\; {}_c\omega_2 = 2^{n-1} - 2\}$.
   - *Discrepancy*: When $n = 2$, $2^2 - 2 = 2$, so $F(x) = x^2$ is $\mathbb{F}_2$-linear (the Frobenius map), hence $\mathrm{P}c\mathrm{N}$ (${}_c\Delta_F = 1 \ne 2$), and the formulas give ${}_c\omega_0 = {}_c\omega_2 = 2^{2-1} - 2 = 0$, which do not appear in the positive-multiplicity spectrum multiset $\mathbb{S}$.
   - *Repair*: Theorems `isAPcN_inv_charTwo` and `cDiffSpectrum_inv_charTwo_case1` in [`Papers/arxiv_2201_06172/InverseCharTwo.lean`](Papers/arxiv_2201_06172/InverseCharTwo.lean) include the hypothesis `3 ≤ n` (while the individual count identity `cDiffSpectrumCount_inv_charTwo_case1` and cases (ii)–(iii) hold without this extra bound).

3. **Lemma 6(iii) — quadratic character condition $\chi(-15) \ne 1$ for $c \in \{4, 4^{-1}\}$**:
   - *Source statement*: States that for an odd prime $p$ and $c \in \{4, 4^{-1}\}$ ($c \ne 1$), $F(x) = x^{p^n - 2}$ over $\mathbb{F}_{p^n}$ has $c$-differential uniformity ${}_c\Delta_F = 2$.
   - *Discrepancy*: For $c = 4$ at $b = 4$ (and $c = 4^{-1}$ at $b = 1$), the reduced quadratic equation $4x^2 + 7x + 4 = 0$ has discriminant $7^2 - 4 \cdot 4 \cdot 4 = -15$. When $\chi(-15) = 1$, this quadratic has two distinct roots in $\mathbb{F}_{p^n} \setminus \{0, -1\}$ in addition to $x = -1$, yielding ${}_c\Delta_F = 3$ rather than $2$.
   - *Counterexample & repair*: Over $\mathbb{F}_{17}$ (`ZMod 17`), $-15 \equiv 2 \equiv 6^2$ is a square and ${}_4\delta_F(1, 4) = 3$ (verified in `Papers.arxiv_2201_06172.errata_lem5_iii_c_eq_four_counterexample` in [`Papers/arxiv_2201_06172/Errata.lean`](Papers/arxiv_2201_06172/Errata.lean)). Theorem `isAPcN_inv_odd_four` in [`Papers/arxiv_2201_06172/InverseOdd.lean`](Papers/arxiv_2201_06172/InverseOdd.lean) includes the sharp hypothesis `quadraticChar F (-15) ≠ 1`.

4. **Lemma 6(iv) — field-size bound $5 < p^n$**:
   - *Source statement*: States that for an odd prime $p$, $n \ge 1$, and $c \ne 0, 1$ with $\chi(c^2 - 4c) = \chi(1 - 4c) = -1$, $F(x) = x^{p^n - 2}$ over $\mathbb{F}_{p^n}$ has $c$-differential uniformity ${}_c\Delta_F = 2$.
   - *Discrepancy*: Across the $\chi(c) = -1$ and $\chi(c) = 1$ branches, the multiplicity of $2$ is ${}_c\omega_2 = (p^n - 3)/2$ or $(p^n - 5)/2$, respectively; the formula $(p^n - 5)/2$ vanishes for $p^n \le 5$.
   - *Repair*: Theorem `isAPcN_inv_odd_of_chi_neg_one` in [`Papers/arxiv_2201_06172/InverseOdd.lean`](Papers/arxiv_2201_06172/InverseOdd.lean) includes the uniform bound `5 < p ^ n` ensuring ${}_c\omega_2 > 0$ in both branches.

5. **Theorem 8 — positivity bound $9 < p^n$ in the explicit multiset spectra**:
   - *Source statement*: Lists six cases for the $c$-differential spectrum multiset $\mathbb{S}$ of $F(x) = x^{p^n - 2}$ over $\mathbb{F}_{p^n}$ ($0, 1, 4, 4^{-1} \ne c$), with ${}_c\omega_2 \in \{(p^n - 3)/2,\; (p^n - 5)/2,\; (p^n - 7)/2,\; (p^n - 9)/2\}$.
   - *Discrepancy*: By Definition 2, the spectrum multiset $\mathbb{S}$ includes only strictly positive multiplicities (${}_c\omega_i > 0$), whereas ${}_c\omega_2$ can be $0$ for small prime powers $p^n \le 9$ (e.g., $(p^n - 9)/2 = 0$ at $p^n = 9$).
   - *Repair*: In [`Papers/arxiv_2201_06172/InverseOdd.lean`](Papers/arxiv_2201_06172/InverseOdd.lean), the individual multiplicity theorems (`cDiffSpectrumCount_inv_odd_case1`–`case6`) and the filtered spectrum identity (`cDiffSpectrum_inv_odd_eq_filter`) hold for all $1 \le n$, while the explicit multiset spectrum theorems `cDiffSpectrum_inv_odd_case1`–`case6` include the uniform positivity hypothesis `9 < p ^ n`.

6. **Theorem 9 — standing parity hypothesis $n$ even**:
   - *Source statement*: The prose immediately preceding Theorem 9 states that $x^{(3^n + 3)/2}$ over $\mathbb{F}_{3^n}$ is $\mathrm{AP}c\mathrm{N}$ when $n$ is even, while the theorem statement itself prints only $n \ge 2$.
   - *Discrepancy*: For odd $n \ge 3$, $x^{(3^n + 3)/2} = \chi(x) x^2$ satisfies $\Delta_{-1}(-x - 1) = -\Delta_{-1}(x)$, so ${}_{-1}\delta_G(1, 1) = {}_{-1}\delta_G(1, -1) = 1$ and ${}_{-1}\omega_1 \ge 2 \ne 1$.
   - *Counterexample & repair*: Over $\mathbb{F}_{3^3}$ (`GaloisField 3 3`), `errata_thm4_odd_n_counterexample` in [`Papers/arxiv_2201_06172/Errata.lean`](Papers/arxiv_2201_06172/Errata.lean) proves ${}_{-1}\omega_1 \ne 1$. Theorems `isAPcN_ternaryHalfAddThree_neg_one`, `cDiffUniformity_ternaryHalfAddThree_neg_one`, and `cDiffSpectrum_ternaryHalfAddThree_neg_one` in [`Papers/arxiv_2201_06172/TernarySpectrum.lean`](Papers/arxiv_2201_06172/TernarySpectrum.lean) include `Even n` and `2 ≤ n`.

7. **Theorem 10 — dimension bound $n \ge 2$, exact formula for ${}_{-1}\omega_0$ when $4 \mid n$, and $n = 2$ uniformity**:
   - *Source statement*: States the $(-1)$-differential uniformity and spectrum of $H(x) = x^{3^n - 3}$ over $\mathbb{F}_{3^n}$ without explicitly restricting $n \ge 2$, and writes ${}_{-1}\omega_0 = (5 \cdot 3^n - 3)/8$ in the $n \equiv 0 \pmod 4$ case.
   - *Discrepancy*: When $n = 1$ ($1 \equiv 1 \pmod 4$), $3^1 - 3 = 0$, so $H(x) = x^0 = 1$ has ${}_{-1}\Delta_H = 3 \ne 4$ and ${}_{-1}\omega_4 = 0$ (proved in `errata_thm5_n_eq_one_counterexample` in [`Papers/arxiv_2201_06172/Errata.lean`](Papers/arxiv_2201_06172/Errata.lean)). Additionally, for $n \equiv 0 \pmod 4$, $5 \cdot 3^n \equiv 5 \pmod 8$, so the exact numerator divisible by $8$ is $5 \cdot 3^n - 5$ (the integer-division quotient $\lfloor (5 \cdot 3^n - 3)/8 \rfloor = (5 \cdot 3^n - 5)/8$ agrees in natural-number division, and for $n = 2$ we have ${}_{-1}\omega_4 = 0$ so ${}_{-1}\Delta_H = 2$ while ${}_{-1}\Delta_H = 4$ for $n \ge 3$ with $4 \nmid n$).
   - *Repair*: Formalized for all $2 \le n$ in [`Papers/arxiv_2201_06172/TernarySpectrum.lean`](Papers/arxiv_2201_06172/TernarySpectrum.lean) (`cDiffUniformity_ternarySubThree_neg_one_of_dvd_four`, `cDiffUniformity_ternarySubThree_neg_one_of_not_dvd_four`, `cDiffSpectrum_ternarySubThree_neg_one_mod4_zero`, `cDiffSpectrum_ternarySubThree_neg_one_mod4_two`, `cDiffSpectrum_ternarySubThree_neg_one_odd`).

8. **Theorem 11 — dimension bound $n \ge 2$ for the odd-$n$ multiset spectrum and uniformity**:
   - *Source statement*: For $p \equiv 1 \pmod 4$, $\gcd(n, k) = 1$, $2n / \gcd(2n, k)$ even, and $n$ odd, states the $(-1)$-differential spectrum of $F(x) = x^{(p^k + 1)/2}$ with ${}_{-1}\omega_{(p+1)/2} = (p^n - p)/(p + 1)$.
   - *Discrepancy*: When $n = 1$, ${}_{-1}\omega_{(p+1)/2} = (p - p)/(p + 1) = 0$, so that entry is absent from the positive-multiplicity spectrum multiset $\mathbb{S}$ and the $(-1)$-differential uniformity is $(p + 3)/4$ rather than $(p + 1)/2$.
   - *Repair*: In [`Papers/arxiv_2201_06172/HalfPowerSpectrum.lean`](Papers/arxiv_2201_06172/HalfPowerSpectrum.lean), `cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_one_of_odd` holds for all $1 \le n$, `cDiffUniformity_halfPow_neg_one_mod_four_eq_one` explicitly handles $n = 1$ versus $2 \le n$, and the odd-$n$ multiset spectrum theorem `cDiffSpectrum_halfPow_neg_one_mod_four_eq_one_of_odd` includes `2 ≤ n` so that $(p^n - p)/(p + 1) > 0$.

9. **Theorem 12 — dimension bound $n \ge 2$ for the odd-$n$ multiset spectrum and uniformity**:
   - *Source statement*: For $p > 7$, $p \equiv 3 \pmod 4$, $\gcd(n, k) = 1$, $2n / \gcd(2n, k)$ even, and $n$ odd, states the $(-1)$-differential spectrum of $F(x) = x^{(p^k + 1)/2}$ with ${}_{-1}\omega_{(p+1)/2} = (p^n - p)/(p + 1)$.
   - *Discrepancy*: As in Theorem 11, when $n = 1$ we have ${}_{-1}\omega_{(p+1)/2} = 0$, so that entry is omitted from $\mathbb{S}$ and the $(-1)$-differential uniformity is $(p + 5)/4$ rather than $(p + 1)/2$.
   - *Repair*: In [`Papers/arxiv_2201_06172/HalfPowerSpectrum.lean`](Papers/arxiv_2201_06172/HalfPowerSpectrum.lean), `cDiffSpectrumCount_halfPow_neg_one_mod_four_eq_three_of_odd` holds for all $1 \le n$, `cDiffUniformity_halfPow_neg_one_mod_four_eq_three` explicitly handles $n = 1$ versus $2 \le n$, and the odd-$n$ multiset spectrum theorem `cDiffSpectrum_halfPow_neg_one_mod_four_eq_three_of_odd` includes `2 ≤ n` so that $(p^n - p)/(p + 1) > 0$.

10. **Theorems 14 and 16 — dimension bound $n \ge 2$**:
    - *Source statement*: States that $F(x) = x^{(5^n - 3)/2}$ over $\mathbb{F}_{5^n}$ is $\mathrm{AP}c\mathrm{N}$ for $c = -1$ with the given $(-1)$-differential spectrum without explicitly excluding $n = 1$.
    - *Discrepancy*: When $n = 1$, $d = (5^1 - 3)/2 = 1$, so $F(x) = x$ is $\mathrm{P}c\mathrm{N}$ (${}_{-1}\Delta_F = 1 \ne 2$) with spectrum $\mathbb{S} = \{{}_{-1}\omega_1 = 5\}$ rather than $\{{}_{-1}\omega_0 = 0,\; {}_{-1}\omega_1 = 4,\; {}_{-1}\omega_2 = 0\}$.
    - *Counterexample & repair*: Over $\mathbb{F}_5$ (`ZMod 5`), `errata_thm8_thm9_n_eq_one_counterexample` in [`Papers/arxiv_2201_06172/Errata.lean`](Papers/arxiv_2201_06172/Errata.lean) proves ${}_{-1}\Delta_F = 1$, `¬ IsAPcN F (-1)`, and ${}_{-1}\omega_1 = 5$. Theorems `cDiffUniformity_quinaryHalf` and `isAPcN_quinaryHalf` in [`Papers/arxiv_2201_06172/QuinaryAPcN.lean`](Papers/arxiv_2201_06172/QuinaryAPcN.lean) and `cDiffSpectrum_quinaryHalf` in [`Papers/arxiv_2201_06172/QuinarySpectrum.lean`](Papers/arxiv_2201_06172/QuinarySpectrum.lean) state the amended hypothesis `2 ≤ n`.

### 2. Standing Conventions and Additional Proof Details

- **Lemma 1** (`gcd_pow_add_one_pow_sub_one` in [`Papers/arxiv_2201_06172/Lemmas.lean`](Papers/arxiv_2201_06172/Lemmas.lean)): explicitly records the standing finite-field characteristic hypothesis `p = 2 ∨ Odd p` (satisfied by every prime $p$).
- **Theorem 12 and Lemma 13**: where the source omits proofs by analogy with earlier results, the formalization supplies complete standalone proofs in [`Papers/arxiv_2201_06172/HalfPowerSpectrum.lean`](Papers/arxiv_2201_06172/HalfPowerSpectrum.lean) and [`Papers/arxiv_2201_06172/QuinaryAPcN.lean`](Papers/arxiv_2201_06172/QuinaryAPcN.lean).
- **Counterexample declaration names**: the four counterexample theorem identifiers in [`Papers/arxiv_2201_06172/Errata.lean`](Papers/arxiv_2201_06172/Errata.lean) (`errata_lem5_iii_c_eq_four_counterexample`, `errata_thm4_odd_n_counterexample`, `errata_thm5_n_eq_one_counterexample`, `errata_thm8_thm9_n_eq_one_counterexample`) correspond to compiled PDF Lemma 6(iii), Theorem 9, Theorem 10, and Theorems 14 and 16, respectively.

## Source & Attribution

- **Title**: *On the c-differential spectrum of power functions over finite fields*
- **Author(s)**: K. Zhang, H. D. Yan
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2201.06172 (`arXiv:2201.06172v1`); arXiv cs.IT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, preliminary lemmas, structural spectrum identities, and main theorems of K. Zhang and H. D. Yan, *On the $c$-differential spectrum of power functions over finite fields* (`arXiv:2201.06172v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

All declarations are isolated inside `namespace Papers.arxiv_2201_06172` and stated over canonical finite-field carriers (`[Field F] [Finite F]`, `[Algebra (ZMod p) F]`, `quadraticChar F`, `Algebra.trace (ZMod 2) F`, `TauCeti.CurveX3SubX`, and `WeierstrassCurve.frobeniusPowTrace`). Exact small-parameter boundary hypotheses required by the statements are documented with compiling counterexamples on finite fields in `## Formalization Notes` and [`Papers.arxiv_2201_06172.Errata`](Papers/arxiv_2201_06172/Errata.lean).

## Section-to-Module Mapping

| Paper Section | Compiled Source Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 & Section 2 | Definitions 1–2, power-function scaling, $S_{i,j}$ | [`Papers/arxiv_2201_06172/Defs.lean`](Papers/arxiv_2201_06172/Defs.lean) | `cDiffEntry`, `cDiffUniformity`, `IsPcN`, `IsAPcN`, `cDiffSpectrumCount`, `cDiffSpectrum`, `cDiffEntry_pow_eq_one`, `chiPairSet` |
| Section 2 | Lemmas 1–3 | [`Papers/arxiv_2201_06172/Lemmas.lean`](Papers/arxiv_2201_06172/Lemmas.lean) | `gcd_pow_add_one_pow_sub_one`, `card_quadratic_eq_zero_charTwo`, `card_quadratic_eq_zero_odd`, `sum_quadraticChar_quadratic` |
| Section 3 | Theorem 4 (Eqs. (1)–(3)) | [`Papers/arxiv_2201_06172/SpectrumProperties.lean`](Papers/arxiv_2201_06172/SpectrumProperties.lean) | `cN4`, `cPairCount`, `sum_cDiffSpectrumCount_eq_card`, `sum_mul_cDiffSpectrumCount_eq_card`, `cN4_eq_sum_sq_cDiffSpectrumCount`, `sum_sq_mul_cDiffSpectrumCount_eq` |
| Section 4.1 ($p = 2$) | Lemma 5, Theorem 7 | [`Papers/arxiv_2201_06172/InverseCharTwo.lean`](Papers/arxiv_2201_06172/InverseCharTwo.lean) | `isPcN_inv_charTwo_zero`, `isAPcN_inv_charTwo`, `cDiffUniformity_inv_charTwo_eq_three`, `cDiffSpectrum_inv_charTwo_case1`–`case3` |
| Section 4.1 ($p$ odd) | Lemma 6, Theorem 8 | [`Papers/arxiv_2201_06172/InverseOdd.lean`](Papers/arxiv_2201_06172/InverseOdd.lean) | `isPcN_inv_odd_zero`, `isAPcN_inv_odd_of_chi_neg_one`, `isAPcN_inv_odd_four`, `cDiffSpectrum_inv_odd_case1`–`case6` |
| Section 4.2 ($p = 3$) | Theorems 9–10 | [`Papers/arxiv_2201_06172/TernarySpectrum.lean`](Papers/arxiv_2201_06172/TernarySpectrum.lean) | `isAPcN_ternaryHalfAddThree_neg_one`, `cDiffSpectrum_ternaryHalfAddThree_neg_one`, `cDiffSpectrum_ternarySubThree_neg_one_mod4_zero`–`odd` |
| Section 4.2 ($x^{(p^k+1)/2}$) | $\theta$-parameterization & Theorems 11–12 | [`Papers/arxiv_2201_06172/HalfPowerImage.lean`](Papers/arxiv_2201_06172/HalfPowerImage.lean), [`Papers/arxiv_2201_06172/HalfPowerSpectrum.lean`](Papers/arxiv_2201_06172/HalfPowerSpectrum.lean) | `halfPow`, `four_mul_cDiffEntry_eq`, `cDiffSpectrum_halfPow_neg_one_mod_four_eq_one_of_odd`–`even`, `cDiffSpectrum_halfPow_neg_one_mod_four_eq_three_of_odd`–`even` |
| Section 5 ($p = 5$) | Lemma 13, Theorem 14 | [`Papers/arxiv_2201_06172/QuinaryAPcN.lean`](Papers/arxiv_2201_06172/QuinaryAPcN.lean) | `quinary_quadraticChar_root_mul_add_one`, `cDiffUniformity_quinaryHalf`, `isAPcN_quinaryHalf` |
| Section 5 ($p = 5$ spectrum) | Eq. (19) ($\Gamma_{5,n}$), Lemma 15, Theorem 16 | [`Papers/arxiv_2201_06172/QuinarySpectrum.lean`](Papers/arxiv_2201_06172/QuinarySpectrum.lean) | `quinaryCubicCharSum`, `quinaryCubicCharSum_eq`, `cN4_quinaryHalf`, `cDiffSpectrumCount_quinaryHalf_zero`–`two`, `cDiffSpectrum_quinaryHalf` |
| Small-parameter boundary checks | Lemma 6(iii), Theorems 9, 10, 14, 16 | [`Papers/arxiv_2201_06172/Errata.lean`](Papers/arxiv_2201_06172/Errata.lean) | `errata_lem5_iii_c_eq_four_counterexample`, `errata_thm4_odd_n_counterexample`, `errata_thm5_n_eq_one_counterexample`, `errata_thm8_thm9_n_eq_one_counterexample` |
