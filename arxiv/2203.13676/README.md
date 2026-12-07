# Differential and Integral Calculus of Sequence (`arXiv:2203.13676v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yusuke Imai, *Differential and Integral Calculus of Sequence*, covering all
compiled mathematical definitions, propositions, theorems, remarks, and sequence identities from
Sections 1–9 and the Appendix of `main.tex` (excluding commented-out
`\begin{comment}...\end{comment}` draft blocks).

## Formalization Notes

Formalization notes for compiled LaTeX equations in Yusuke Imai, *Differential and Integral
Calculus of Sequence* (`arXiv:2203.13676v4`, `main.tex`). Every
discrepancy below is backed by a compiling Lean counterexample or guard explanation proved under
standard Lean axioms alongside the corresponding amended statement. Commented-out
`\begin{comment}...\end{comment}` draft blocks in `main.tex` are excluded from the compiled
document and from these notes.

### 1. Boundary Term in $\mathcal{S}_1 \mathcal{I}_L^\alpha \mathcal{D}_L \{a_n\}$ (Section 2.4, `main.tex:553`)

- **Source statement (`main.tex:553`, Section 2.4)**: Prints
  $\mathcal{S}_1 \mathcal{I}_L^\alpha \mathcal{D}_L \{a_n\} = \{a_n\} - a_0 + \alpha$.
- **Note**: Because $(\mathcal{D}_L \{a_n\})_0 = a_0 - a_{-1}$, the telescoping sum
  $\sum_{k=0}^n (a_k - a_{k-1})$ evaluates to $a_n - a_{-1}$, not $a_n - a_0$.
- **Lean counterexample**: `Papers.arxiv_2203_13676.shift_one_leftIntegral_leftDiff_counterexample`
  in [Defs.lean](Papers/arxiv_2203_13676/Defs.lean) evaluates the paper's own Figure 4 sequence
  $\{a_n\} = 1, 3, 2, 5, 6, 4, \dots$ with $a_{-1} = 0$ and $\alpha = 0$ at $n = 0$, obtaining
  $1 \neq 0 = a_0 - a_0 + 0$.
- **Formalized statement**: `shift_one_leftIntegral_leftDiff` proves
  $\mathcal{S}_1 \mathcal{I}_L^\alpha \mathcal{D}_L \{a_n\} = \{a_n\} - a_{-1} + \alpha$.

### 2. Exponent Laws for $\{n^a\}$ at $n = 0$ (Proposition 1, Section 4, `main.tex:712-725`)

- **Source statement (Proposition 1, `main.tex:712-725`, Section 4)**: Prints the additive
  (`714-716`), subtractive (`718-720`), and multiplicative (`722-724`) exponent laws for $\{n^a\}$
  for all real numbers $a, b$ and all $n \ge 0$.
- **Note**: At $n = 0$, negative real exponents $0^c$ ($c < 0$) are singular (outside the
  standing convention $0^0 = 1$ at `main.tex:1135`), and $0^b = 0$ for $b > 0$ violates the
  nonzero-denominator condition of Section 2.3:
  1. For `714-716` ($\{n^{a+b}\} = \{n^a\}\{n^b\}$), at $n = 0, a = 1, b = -1$ we have
     $0^{1+(-1)} = 0^0 = 1$ while $0^1 \cdot 0^{-1}$ fails (and evaluates to $0 \neq 1$ under
     totalized real powers).
  2. For `718-720` ($\{n^{a-b}\} = \{n^a\}/\{n^b\}$), at $n = 0, a = b = 1$ we have
     $0^{1-1} = 0^0 = 1$ while the denominator $0^1 = 0$ vanishes (yielding $1 \neq 0$).
  3. For `722-724` ($\{n^{ab}\} = \{n^a\}^b$), negative exponents at $n = 0$ form singular $0^c$
     ($c < 0$) unless $0 \le a \land 0 \le b$ or $a = 0$.
- **Lean counterexamples** in [Defs.lean](Papers/arxiv_2203_13676/Defs.lean):
  - `Papers.arxiv_2203_13676.seqRpow_add_counterexample_zero` ($a = 1, b = -1, n = 0$).
  - `Papers.arxiv_2203_13676.seqRpow_sub_counterexample_zero` ($a = b = 1, n = 0$).
- **Amended theorems**: For all $1 \le n$, `seqRpow_add_of_pos`, `seqRpow_sub_of_pos`, and
  `seqRpow_mul_of_pos` hold unconditionally for all $a, b \in \mathbb{R}$; at $n = 0$,
  non-singular cases are captured in `seqRpow_add_zero_of_nonneg` ($0 \le a, 0 \le b$),
  `seqRpow_sub_zero_of_eq_zero` ($0 \le a, b = 0$), and `seqRpow_mul_zero`
  ($(0 \le a \land 0 \le b) \lor a = 0$).

### 3. Right Maclaurin Series for $\{a_n[e^{-x}]\}_L$ (Proposition 11, Section 5.2, `main.tex:1049-1056`)

- **Source statement (Proposition 11, `main.tex:1049-1056`, Section 5.2)**: Prints
  $\{a_n[e^{-x}]\}_L = \{a_n[1]\} - \{a_n[x]\} + \frac{1}{2^2} \mathcal{I}_L^0 \{a_n[x]\} -
  \mathcal{I}_L^0 \mathcal{I}_L^0 \{a_n[x]\} + \cdots$, using $\mathcal{I}_L^0$ and a stray
  coefficient $\frac{1}{2^2}$ on the quadratic term (compare Proposition 12 and Figure 10, whose
  figure pairing is also swapped with Figure 11 at `main.tex:1090`).
- **Lean counterexample**: `Papers.arxiv_2203_13676.prop_exponential3_neg_counterexample` in
  [Exponential.lean](Papers/arxiv_2203_13676/Exponential.lean) shows that at $m = 2$ the printed finite-support series
  sums (both ordinarily and via Abel summation) to $-3/4 \neq 1/4 = \{a_n[e^{-x}]\}_L(2)$.
- **Formalized statement**: `seqExpNegL_abelSum_rightMaclaurin` proves the Abel-summable right
  Maclaurin series using $\mathcal{I}_R^0$ (`seqXDivFactR`) without the $\frac{1}{2^2}$ factor.

### 4. Convergence & Borel Summability Domains (Propositions 16–17 and 22–23, Section 5.3, `main.tex:1231-1235, 1301-1316`)

- **Source statements (`main.tex:1231-1235`, Section 5.3.1; `main.tex:1301-1316`, Section 5.3.2)**:
  1. Line 1231 states ordinary convergence for $1 + \frac{\alpha}{1+\alpha} +
     \left(\frac{\alpha}{1+\alpha}\right)^2 + \cdots = 1 + \alpha$ when $|\alpha| < 1$. Since
     $|\alpha/(1+\alpha)| < 1 \iff \alpha > -1/2$, the series diverges for $-1 < \alpha \le -1/2$.
  2. Line 1235 claims Borel summability of the right Maclaurin series for $\{a_n[e^{\alpha x}]\}_R$
     holds for all $\alpha \neq -1$. Since $\alpha/(1+\alpha) < 1 \iff \alpha > -1$, Borel
     summability fails for $\alpha < -1$ (where the Borel transform $e^{z\xi}$ grows faster than
     $e^\xi$). Likewise, the right Maclaurin series for $\{a_n[e^{\alpha x}]\}_L$ (Section 5.3.2,
     heading $\alpha \neq 1$) converges ordinarily only for $|\alpha| < 1$ and is Borel summable
     only for $\alpha < 1$.
- **Lean counterexamples** in [GeneralExponential.lean](Papers/arxiv_2203_13676/GeneralExponential.lean):
  - `seqGenExpR_rightMaclaurin_not_summable_neg_two_thirds` ($\alpha = -2/3$, $|-2/3| < 1$, $m = 1$:
    divergent series $1 - 2 + 4 - 8 + \cdots$).
  - `seqGenExpR_rightMaclaurin_not_hasBorelSum_neg_two` ($\alpha = -2 \neq -1$, $m = 1$:
    $\sum_{k=0}^\infty 2^k$ admits no Borel transform $B$ and sum $S$).
  - `seqGenExpL_rightMaclaurin_not_hasBorelSum_two` ($\alpha = 2 \neq 1$, $m = 1$).
- **Amended theorems**: Sharp characterizations `abs_div_one_add_lt_one_iff`,
  `div_one_add_lt_one_iff`, `seqGenExpR_rightMaclaurin_hasSum` ($\alpha > -1/2$),
  `seqGenExpR_rightMaclaurin_hasBorelSum` ($\alpha > -1$), `seqGenExpL_rightMaclaurin_hasSum`
  ($|\alpha| < 1$), and `seqGenExpL_rightMaclaurin_hasBorelSum` ($\alpha < 1$).

### 5. Coefficient in Left Maclaurin Series for $\{a_n[e^{\alpha x}]\}_L$ (Proposition 20, Section 5.3.2, `main.tex:1288`)

- **Source statement (Proposition 20, `main.tex:1288`, Section 5.3.2)**: Prints
  $\left(\frac{\alpha+1}{\alpha}\right)^4$ instead of $\left(\frac{\alpha}{1-\alpha}\right)^4$ in
  the fourth-degree term (prose at `main.tex:1294,1302,1312` also prints $\{a_n[e^{\alpha x}]\}_R$
  in place of $\{a_n[e^{\alpha x}]\}_L$).
- **Lean counterexample**: `prop_genExpL_leftMaclaurin_l1288_counterexample` in
  [GeneralExponential.lean](Papers/arxiv_2203_13676/GeneralExponential.lean) at $\alpha = 1/2, m = 4$ sums to
  $96 \neq 16 = \{a_n[e^{(1/2)x}]\}_L(4)$.
- **Formalized statement**: `seqGenExpL_hasSum_seqXDivFactL`.

### 6. Appendix Initial Entry for $\{a_n[\sinh x]\}$ (`main.tex:2203`)

- **Source statement (`main.tex:2203`, Appendix)**: Lists
  $\{a_n[\sinh x]\} = 1, \frac{3}{4}, \frac{15}{8}, \frac{63}{16}, \dots$, misprinting the $n = 0$
  value as $1$ instead of $0$ as defined in Eq. (160) (Section 6, `main.tex:1348`). (Minor prose
  typographical slips also occur at `main.tex:1425,1572,1627`.)
- **Lean counterexample**: `seqSinh_zero_ne_one` in [HyperbolicTrig.lean](Papers/arxiv_2203_13676/HyperbolicTrig.lean)
  proves `seqSinh (R := ℝ) 0 ≠ 1`.

### 7. $(P, Q)$-Fibonacci Maclaurin Series (Proposition 28, Section 8.2, `main.tex:1813-1819`)

- **Source statement (Proposition 28, `main.tex:1813-1819`, Section 8.2)**: Prints
  $\{F_n(P, Q)\} = \sum_{k=0}^\infty I_0^{k+1} Q^k [\{a_n[x^k/k!]\} \times \{P^n\}]$, omitting the
  $k$-shift on $\{a_n[x^k/k!]\}_L$ (or equivalently $I_0^k$ on $\{P^n\}$) and the additional $k$
  leading zeros visible in the numeric arrays of the $(P, Q)$-Fibonacci, Pell, and Jacobsthal
  figures in Section 8.2.
- **Lean counterexample**: `pqFib_maclaurin_counterexample` in [Fibonacci.lean](Papers/arxiv_2203_13676/Fibonacci.lean)
  shows that at $P = 2, Q = 1, n = 3$, the printed formula sums to $6 \neq 5 = F_3(2, 1)$.
- **Amended theorems**: `pqFib_maclaurin` uses
  $I_0^{2k+1} (Q^k (\mathcal{S}_k \{a_m[x^k/k!]\}_L \times \{P^m\}))$, and
  `pqFib_maclaurin_insertZero` gives the equivalent form
  $I_0^{k+1} (Q^k (\{a_m[x^k/k!]\}_L \times I_0^k \{P^m\}))$.

### 8. Tribonacci Deformed Integral Subscript (Section 8.3, `main.tex:1911`)

- **Source statement (`main.tex:1911`, Section 8.3, and the Tribonacci figure)**: Writes
  $\tilde{\mathcal{I}}_2 I_0^3 \{a_n[1]\}$ in the $k = 3$ Tribonacci example while expanding
  $\mathcal{I}_L^0 [I_0^3 \{a_n[1]\} + I_0^4 \{a_n[1]\}] = 0, 0, 0, 0, 1, 3, 5, 7, \dots$, which
  corresponds to $\tilde{\mathcal{I}}_3$ rather than $\tilde{\mathcal{I}}_2 = \mathcal{I}_L^0$.
- **Lean counterexample**: `deformedIntegral_two_tribonacci_misprint_ne` in
  [Fibonacci.lean](Papers/arxiv_2203_13676/Fibonacci.lean) proves
  `deformedIntegral (R := ℕ) 2 (insertZero^[3] (seqOne (R := ℕ))) 5 ≠ 3` (it equals `2`), while
  `deformedIntegral_three_tribonacci_values` verifies $\tilde{\mathcal{I}}_3 I_0^3 \{a_n[1]\}$ yields
  `[0, 0, 0, 0, 1, 3, 5, 7]`.

### 9. Sequence Dual of Factorial & Wilson's Theorem (Proposition 31 and Theorem 4, Section 9.1, `main.tex:137-143, 1989, 2012-2015, 2031`)

- **Off-by-one shift in Proposition 31 (`main.tex:1987-1993`)**:
  Prints $\mathcal{S}_1 \{a_n\langle n!\rangle\} = 2 \left\{ \sum_{k=0}^n S(n,k) k! \right\}$. Both
  sides evaluate to $2 B_n^{\mathrm{ord}}$ without shifting $\{a_n\langle n!\rangle\}$.
  - **Lean counterexample**: `prop_factorial_Stirling_counterexample` in
    [FactorialBell.lean](Papers/arxiv_2203_13676/FactorialBell.lean) at $n = 1$ gives $6 \neq 2$.
  - **Amended theorems**: `seqDualFact_eq_two_mul_sum_stirlingSecond` and
    `seqDualFact_eq_two_mul_orderedBell`.
- **Prime-sum helper at $p = 2$ (`main.tex:2010-2015`)**:
  Lines 2012–2015 state $k! S_{n-1,k} \equiv -(-1)^k \pmod n$ (for $1 \le k \le n - 1$, matching
  the Section 9.1 prime-congruence figure) and $\sum_{k=1}^{n-1} k! S_{n-1,k} \equiv 0 \pmod n$ for
  any prime $n$. At $n = 2$, the sum is $1! S(1, 1) = 1 \not\equiv 0 \pmod 2$.
  - **Lean counterexample**: `sum_factorial_mul_stirlingSecond_two_not_dvd` in
    [FactorialBell.lean](Papers/arxiv_2203_13676/FactorialBell.lean) proves `¬ (2 ∣ ∑ k ∈ Finset.Icc 1 1, k! * S(1, k))`.
  - **Formalized statement**: `sum_factorial_mul_stirlingSecond_dvd_prime` requires `Odd p`, while
    `seqDualFact_prime_dvd` ($(n+1) \mid 2 B_n^{\mathrm{ord}}$) still holds for all primes $n+1$
    including $n + 1 = 2$.
- **Biconditional Wilson edge case $p = 1$ (`main.tex:137-143`)**:
  Because `ZMod 1` is the trivial zero ring, $(1 - 1)! = 1 \equiv -1 \pmod 1$ holds even though $1$
  is not prime (`intro_Wilson_one_degenerate`), so `intro_Wilson_iff` requires $p \neq 1$.
- **Even-modulus remark (`main.tex:2031`)**:
  Line 2031 states that $\{a_{m-1}\langle n!\rangle\} \equiv 0 \pmod m$ fails for *all* even $m$.
  At $m = 2$, `two_dvd_two_mul_orderedBell_one` proves $2 \mid a_1\langle n!\rangle = 2$. For all
  $4 \mid m$, `not_dvd_two_mul_orderedBell_of_four_dvd` proves $m \nmid a_{m-1}\langle n!\rangle$;
  for all even $m$, `not_dvd_orderedBell_of_even` proves the parity obstruction
  $m \nmid B_{m-1}^{\mathrm{ord}}$ on the underlying ordered Bell number (the case
  $m \equiv 2 \pmod 4$, $m > 2$ is not asserted unconditionally).

### 10. Bell Number Recurrence Binomial Index (`main.tex:2058`, Section 9.2)

- **Source statement (`main.tex:2058`, Section 9.2)**: Prints
  $B_n = \sum_{k=0}^{n-1} \binom{n}{k} B_k$.
- **Note**: The upper index of the binomial coefficient should be $n - 1$, i.e.
  $B_n = \sum_{k=0}^{n-1} \binom{n-1}{k} B_k$ (equivalently $B_{n+1} = \sum_{k=0}^n \binom{n}{k} B_k$).
- **Lean counterexample**: `bell_recurrence_counterexample` in
  [FactorialBell.lean](Papers/arxiv_2203_13676/FactorialBell.lean) shows at $n = 2$ that
  $B_2 = 2 \neq 3 = \sum_{k=0}^1 \binom{2}{k} B_k$.
- **Formalized statement**: `bell_eq_sum_choose_sub_one`.

### 11. Stray Subtraction in Modular Congruence for `seqDualBell` (`main.tex:2125`, Section 9.2)

- **Source statement (`main.tex:2125`, Section 9.2)**: Prints
  $a_{m+1}\langle B_n\rangle - a_1\langle B_n\rangle \equiv a_1\langle B_n\rangle \pmod m \equiv 2 \pmod m$.
- **Note**: Subtracting $a_1\langle B_n\rangle = 2$ yields $0 \pmod m$, not $2 \pmod m$; the
  intended base congruence actually derived and used in `main.tex:2133-2136` is
  $a_{m+1}\langle B_n\rangle \equiv 2 \pmod m$.
- **Lean counterexample**: `seqDualBell_succ_sub_one_mod_counterexample` in
  [FactorialBell.lean](Papers/arxiv_2203_13676/FactorialBell.lean) proves at $m = 3$ that
  $a_4\langle B_n\rangle - a_1\langle B_n\rangle = 209 - 2 = 207 \equiv 0 \not\equiv 2 \pmod 3$.
- **Formalized statement**: `seqDualBell_succ_mod_self` proves `seqDualBell (m + 1) ≡ 2 [MOD m]`.

## Source & Attribution

- **Title**: *Differential and Integral Calculus of Sequence*
- **Author(s)**: Yusuke Imai
- **Copyright**: Copyright © 2022 Yusuke Imai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.13676 (`arXiv:2203.13676v4`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: Every declaration lives strictly inside `namespace Papers.arxiv_2203_13676`.
- **Canonical upstream reuse**: Sequences are modeled on `ℕ → R` (`Mathlib`), forward differences
  bridge to `fwdDiff`, Eulerian/Worpitzky identities reuse `Nat.eulerianNumber` and
  `Nat.worpitzky_identity` (`PaperLib`), Borel summation reuses `Asymptotics.HasBorelSum`
  (`PaperLib`), Fibonacci/Pell/Jacobsthal/$(P, Q)$-Lucas/$k$-bonacci results bridge to
  `Nat.fib`, `Int.fib`, `Nat.pell`, `Nat.jacobsthal`, `lucasSeqInt`, `Nat.kBonacci`, and
  `Nat.tribonacci`, and factorial/Bell results build directly on `Nat.stirlingFirst`,
  `Nat.stirlingSecond`, `Nat.signedStirlingFirst`, `Nat.bell`, `Nat.orderedBell`,
  `Real.hasSum_choose_add_mul_pow`, `PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries`,
  and `ZMod.wilsons_lemma`.
- **Source discrepancies**: Several printed equations and convergence-domain claims in
  `arXiv:2203.13676v4` require boundary or index corrections; each is documented with a compiling
  Lean counterexample and proved in amended form (see `## Formalization Notes`).

## Module Inventory

| Module | Paper Coverage | Key Formalized Results |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2203_13676/Defs.lean) | Sec. 2, Sec. 3, Sec. 4, Intro binomial | `shift`, `insertSeq`, `insertZero`, `rightDiff`, `leftDiff`, `rightIntegral`, `leftIntegral`, fundamental calculus identities (including repaired `shift_one_leftIntegral_leftDiff` & Fig. 4), `seqZero`/`seqOne`/`seqConst`, `seqX`, `seqRpow`, `seqPowNat`, `seq_binomial` |
| [Exponential.lean](Papers/arxiv_2203_13676/Exponential.lean) | Sec. 5.1 ($e^x$), Sec. 5.2 ($e^{-x}$) | `seqExpR`, `seqXDivFactL`, `seqXDivFactR`, `eulerianNumber_eq_alternating_sum`, Worpitzky expansions (`seqPowNat_eq_sum_eulerianNumber_*`), `seqExpNegL`, `HasAbelSum`, `seqExpNegL_abelSum_rightMaclaurin`, `grandi_abelSum`, `alternating_nat_abelSum`, `seqExpNegNat` |
| [GeneralExponential.lean](Papers/arxiv_2203_13676/GeneralExponential.lean) | Sec. 5.3 ($e^{\alpha x}$) | `seqGenExpR`, `seqGenExpL`, differential uniqueness, modified exponent laws, inverse relation, finite left Maclaurin series, sharp right Maclaurin ordinary convergence (`-1/2 < α` / `|α| < 1`), and Borel summation (`-1 < α` / `α < 1`) via `genExpBorelTransform` & `hasBorelSum_choose_add_mul_pow` |
| [HyperbolicTrig.lean](Papers/arxiv_2203_13676/HyperbolicTrig.lean) | Intro Euler's identity, Sec. 6, Sec. 7 | `euler_intro`, `seqCosh`, `seqSinh`, `seqCoshNat`, `seqSinhNat`, `seqCosR`, `seqSinR`, `seqTanR`, `seqTanR_EReal`, `seqCosL`, `seqSinL`, `seqTanL_EReal`, `seq_euler_identity` (on `seqGenExpR`/`seqGenExpL`), `seqCosPer`, `seqSinPer` (`Real.cos (n * π / 4)`, `Real.sin (n * π / 4)`) |
| [Fibonacci.lean](Papers/arxiv_2203_13676/Fibonacci.lean) | Sec. 8 | `fib_ratio_tendsto_goldenRatio`, `fib_maclaurin`, `negaFib`, Cassini identity, `pqFib`, `pqFib_int_eq_lucasSeqInt`, repaired `pqFib_maclaurin`, `pell_ratio_tendsto_silverRatio`, `pqFib_jacobsthal_closed_form`, `deformedIntegral`, `kBonacci_maclaurin`, `kBonacci_shift_tendsto_seqExpR` |
| [FactorialBell.lean](Papers/arxiv_2203_13676/FactorialBell.lean) | Intro (Wilson's theorem, Touchard's congruence), Sec. 9 | `intro_Wilson`, `intro_Bell`, `seqDualFact`, `seqDualFact_eq_two_mul_orderedBell`, `seqDualFact_eq_two_mul_sum_stirlingSecond`, `seqDualFact_prime_dvd`, `seqDualBell`, `egf_seqDualBell_eq`, `seqDualBell_hasSum_egf`, `seqDualBell_rec`, `seqDualBell_mod_eq` |
