# Sequences, Series and Uniform Distribution of Square-Prime Numbers (`arXiv:2210.04622`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Raghavendra N. Bhat, *Sequences, Series and Uniform distribution of Square-Prime numbers* (`arXiv:2210.04622`, dated 2022-10-04). All declarations live in `namespace Papers.arxiv_2210_04622`.

## Formalization Notes

Notes on Raghavendra N. Bhat, *Sequences, Series and Uniform distribution of Square-Prime numbers* (`arXiv:2210.04622`, dated 2022-10-04, `main.tex`). All Lean declarations below are in `namespace Papers.arxiv_2210_04622`.

### 1. Last-Digit-1 SP Asymptotic Constant (`- 4` vs `- 100`)

- **Source location**: Section 1 (`main.tex`, line 40).
- **Note**: Line 40 summarizes a result from the predecessor note by writing that the number of SP numbers ending in $1$ approaches
  $$\frac{1}{400}\frac{n}{\log n}\bigl(\zeta(2, 1/10) + \zeta(2, 9/10) + \zeta(2, 3/10) + \zeta(2, 7/10) - 4\bigr).$$
  Splitting the Dirichlet series by congruence class modulo $10$ gives
  $$\zeta(2, 1/10) + \zeta(2, 9/10) + \zeta(2, 3/10) + \zeta(2, 7/10) = 100 \sum_{\substack{a \ge 1 \\ \gcd(a, 10) = 1}} \frac{1}{a^2} = 12\pi^2,$$
  so removing the $a = 1$ term multiplies by $100$ rather than $1$: the inner bracket must subtract $100$ rather than $4$, giving a density of $\frac{1}{400}(12\pi^2 - 100) = \frac{3\pi^2 - 25}{100} \approx 0.04609$. The printed expression with $- 4$ yields $\frac{3\pi^2 - 1}{100} \approx 0.28609$, which exceeds the density $\frac{3\pi^2}{25} - 1 \approx 0.18435$ of all SP numbers coprime to $10$ (`tendsto_spBelowCoprime10Count_div`).
- **Lean counterexample**: `not_tendsto_spBelowLastDigitOneCount_paper_formula` in `Papers/arxiv_2210_04622/LastDigit.lean`.
- **Amended formalization**: `tendsto_spBelowLastDigitOneCount_div` proves the convergence of `spBelowLastDigitOneCount x / (x / Real.log x)` to $\frac{1}{400}\bigl(\mathrm{Re}(\zeta(2,1/10)+\zeta(2,9/10)+\zeta(2,3/10)+\zeta(2,7/10)) - 100\bigr) = \frac{3\pi^2 - 25}{100}$.

### 2. Missing Normalization Denominator in Uniform Distribution Definition

- **Source location**: Section 2 (`main.tex`, line 43).
- **Note**: Line 43 defines a sequence $U = \{U_1, U_2, \dots\}$ of finite sets in $(0, 1)$ to be uniformly distributed when $\lim_{j \to \infty} \#\{k \in (\alpha, \beta) \mid k \in U_j\} = \beta - \alpha$. Without dividing by $\# U_j = SP(j)$, for $(\alpha, \beta) = (0, 1)$ the cardinality $\#(U_j \cap (0, 1)) = SP(j)$ tends to $+\infty$ rather than $1$. The proof of Theorem 2.1 immediately supplies the intended normalization on line 48 by dividing by $SP(j) = \# U_j$.
- **Lean counterexample**: `not_isUnnormalizedUniformlyDistributed_spScaledFinset` in `Papers/arxiv_2210_04622/Equidistribution.lean`.
- **Amended formalization**: `IsNormalizedUniformlyDistributed` and `isNormalizedUniformlyDistributed_spScaledFinset` formalize the normalized definition $\#(U_j \cap (\alpha, \beta)) / \# U_j \to \beta - \alpha$ (along with the closed-interval counterpart `tendsto_spScaledFinset_ncard_Icc_div`).

### 3. Leading Coefficient of `SPFarey(x)`

- **Source location**: Section 3 (`main.tex`, lines 66–70, inside the proof of Theorem 3.1).
- **Note**: Theorem 3.1's Big-$O$ bound $\mathrm{SPFarey}(x) = O(x^2 / \log(x^2))$ on line 62 is true (`spFareyCard_isBigO_sq_div_log_sq_literal`). However, the heuristic derivation on lines 66–70 multiplies $\frac{1}{2} SP(x)^2$ by the probability $1 / \zeta(2) = 6 / \pi^2$ that two uniformly random positive integers are coprime, obtaining the leading coefficient
  $$\frac{(\zeta(2) - 1)^2}{2\zeta(2)} = \frac{(\pi^2 / 6 - 1)^2}{\pi^2 / 3} \approx 0.12643.$$
  Because every SP number $p \cdot a^2$ already carries a square factor $a^2$ ($a \ge 2$), the event $d \mid s$ correlates strongly with $d^2 \mid s$: for $d \ge 2$ squarefree, the density of SP numbers divisible by $d$ relative to $x / \log x$ is $\zeta(2) / d^2$ rather than $(\zeta(2) - 1) / d$. Möbius inversion $2\,\mathrm{SPFarey}(x) = \sum_{d \le x} \mu(d)\,SP_d(x)^2$ therefore yields the exact coefficient
  $$\frac{1}{2}\Bigl((\zeta(2) - 1)^2 + \zeta(2)^2 \sum_{d=2}^{\infty} \frac{\mu(d)}{d^4}\Bigr) = \frac{1}{2}\Bigl((\zeta(2) - 1)^2 + \zeta(2)^2\Bigl(\frac{1}{\zeta(4)} - 1\Bigr)\Bigr) = \frac{7}{4} - \frac{\pi^2}{6} \approx 0.10507.$$
- **Lean counterexample**: `not_tendsto_spFareyCard_paper_formula` in `Papers/arxiv_2210_04622/SPFareyAsymptotic.lean`.
- **Amended formalization**: `two_mul_spFareyCard_eq_sum_moebius`, `tsum_moebius_div_pow_four`, and `tendsto_spFareyCard_div` prove $\mathrm{SPFarey}(x) / (x / \log x)^2 \to \frac{7}{4} - \frac{\pi^2}{6}$.

## Source & Attribution

- **Title**: Sequences, Series and Uniform distribution of Square-Prime numbers (recorded as *Sequences, Series and Uniform distribution of SP Numbers* in `SOURCE_LICENSE.txt`)
- **Author**: Raghavendra N. Bhat (University of Illinois, Urbana–Champaign)
- **Source**: `arXiv:2210.04622v4` ([https://arxiv.org/abs/2210.04622](https://arxiv.org/abs/2210.04622)), `arXiv math.NT (2022)`, publication date `2022-10-04`
- **Copyright**: Copyright © 2022 Raghavendra N. Bhat (retained by the author under the license)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is and without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2210_04622.lean`, `Papers/arxiv_2210_04622/*.lean`, and `README.md`) is an AI-generated adaptation derived from `main.tex`.
- **Non-Endorsement**: No endorsement of this formalization by Raghavendra N. Bhat or the licensor is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or unproven conjectures.
- **Conventions**: Square-Prime (SP) numbers are defined on `ℕ` as $n = p \cdot a^2$ with $p$ prime and $a > 1$ (`IsSquarePrime`), so the smallest SP number is $8 = 2 \cdot 2^2$. Both strict (`spCountLT`, counting $s < x$ as stated in Section 1) and inclusive (`spCountLE`, counting $s \le x$ as used in Sections 3–5) counting functions are formalized and proved to differ by at most $1$.
- **Section 5 numerical table**: The row $X = 100$ (`0.6375 < spHarmonicSum 100 < 0.6376`) is verified formally in Lean (`spHarmonicSum_100_bounds`). The larger rows ($X \in \{1000, 10000, 100000, 250000\}$) and the floating-point values of $(\pi^2/6 - 1)\log\log X$ are not formally evaluated in Lean.
- **Section 6 open question**: Convergence of the SP twin harmonic series $\sum_{s, s+1 \in \mathrm{SP}} (1/s + 1/(s+1))$ is left open as in Section 6; Lean formalizes its partial sum `spTwinHarmonicSum`, monotonicity, step recurrences, explicit `(27, 28)` lower bound, and consecutive-triple duplicate-counting identity at `(242, 243, 244)`.
- **Statement discrepancies (`## Formalization Notes`)**: Three quantitative or notational discrepancies in the compiled source are formally refuted and repaired: `- 4` vs `- 100` in the last-digit-1 SP asymptotic (Section 1), the missing denominator `#U_j` in the uniform distribution definition (Section 2), and the leading coefficient of `SPFarey(x)` (Section 3). See [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

All declarations below are in `namespace Papers.arxiv_2210_04622`.

| Source Section | `main.tex` | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Umbrella export | Entire paper | `Papers.arxiv_2210_04622` | Re-exports all eleven submodules |
| Abstract & §1 (Definition, examples, first 25 SP numbers, double sum, SP twins) | Lines 34–39 | `Papers.arxiv_2210_04622.Basic` | `IsSquarePrime`, `IsSquarePrime.eq_of_prime_mul_sq`, `spBelowFinset`, `spLEFinset`, `spCountLT`, `spCountLE`, `spCountLE_eq_sum_primeCounting`, `spLEFinset_117_eq`, `card_spLEFinset_117`, `infinite_setOf_isSquarePrime`, `isSquarePrime_twin_27`, `infinite_setOf_isSquarePrime_twin` |
| §1 (Tail & prime-counting error bounds) | Line 38 | `Papers.arxiv_2210_04622.CountingTail` | `tsum_one_div_sq_from_two`, `tsum_one_div_sq_from_one`, `abs_sum_primeCounting_div_sq_pnt_err`, `abs_sum_primeCounting_div_sq_log_err`, `abs_sum_primeCounting_div_sq_tail_err` |
| §1 ($SP(n)$ asymptotic & comparison $SP(n) < \pi(n)$) | Line 38 | `Papers.arxiv_2210_04622.Counting` | `exists_abs_sum_primeCounting_div_sq_sub_le`, `spCountLE_sub_asymptotic_isBigO`, `spCountLT_sub_asymptotic_isBigO`, `spCountLT_eq_zeta_two_sub_one_asymptotic`, `tendsto_spCountLT_div_div_log`, `spCountLT_eventually_lt_primeCounting` |
| §1 (Hurwitz zeta sum & coprime-to-10 prime limits) | Line 40 | `Papers.arxiv_2210_04622.LastDigitZeta` | `hurwitzZeta_ten_units_sum_re`, `tendsto_primeCounting_div_div_log`, `tendsto_primesCongruent_card_div`, `tendsto_coprime10_sum_div` |
| §1 (Last-digit-1 asymptotic & `- 4` vs `- 100` refutation) | Line 40 | `Papers.arxiv_2210_04622.LastDigit` | `spBelowCoprime10Count`, `spBelowLastDigitOneCount`, `tendsto_spBelowCoprime10Count_div`, `tendsto_spBelowLastDigitOneCount_div`, `not_tendsto_spBelowLastDigitOneCount_paper_formula` |
| §2 (Uniform distribution definition & Theorem 2.1) | Lines 41–59 | `Papers.arxiv_2210_04622.Equidistribution` | `spScaledFinset`, `IsUnnormalizedUniformlyDistributed`, `not_isUnnormalizedUniformlyDistributed_spScaledFinset`, `IsNormalizedUniformlyDistributed`, `isNormalizedUniformlyDistributed_spScaledFinset`, `tendsto_spScaledFinset_ncard_Icc_div` |
| §3 ($\mathrm{SPFarey}_{50}$, Theorem 3.1 Big-O bound, Möbius inversion identity) | Lines 60–65 | `Papers.arxiv_2210_04622.SPFarey` | `spFareyFinset`, `spFareyCard`, `spFareyFinset_50_eq`, `spFareyCard_50_eq`, `spFareyCard_isBigO_sq_div_log_sq`, `spFareyCard_isBigO_sq_div_log_sq_literal`, `two_mul_spFareyCard_eq_sum_moebius`, `tsum_moebius_div_pow_four` |
| §3 (Uniform Möbius tail bound) | Lines 66–71 | `Papers.arxiv_2210_04622.SPFareyTail` | `exists_tail_bound_spDivCount_sq` |
| §3 (Sharp asymptotic density of $\mathrm{SPFarey}(x)$ & heuristic constant refutation) | Lines 66–71 | `Papers.arxiv_2210_04622.SPFareyAsymptotic` | `tendsto_spFareyCard_div`, `not_tendsto_spFareyCard_paper_formula` |
| §4 & §5 (Divergence Theorem 2.1, growth Theorem 2.2, Eq. (2), `X = 100` table row) | Lines 72–134 | `Papers.arxiv_2210_04622.SPHarmonic` | `spHarmonicSum`, `tendsto_sum_inv_spNth_atTop`, `not_summable_inv_spNth`, `spHarmonicSum_eq_sum_mertensSecondSum`, `spHarmonicSum_sub_asymptotic_isBigO_inv_log`, `spHarmonicSum_sub_asymptotic_isBigO_paper`, `spHarmonicSum_isBigO_log_log`, `tendsto_spHarmonicSum_div_log_log`, `spHarmonicSum_100_bounds` |
| §6 (SP twin harmonic partial sum & triple duplicate counting) | Lines 135–138 | `Papers.arxiv_2210_04622.SPTwinHarmonic` | `spTwinHarmonicSum`, `spTwinHarmonicSum_triple_sub`, `spTwinHarmonicSum_27_eq`, `spTwinHarmonicSum_ge_of_ge_27`, `spTwinHarmonicSum_triple_242` |
