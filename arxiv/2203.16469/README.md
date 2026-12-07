# Factorials and Legendre's Three-Square Theorem: II (`arXiv:2203.16469`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source inspected: `factorial-Part2.tex` (Rob Burns, *Factorials and Legendre's three-square theorem: II*, `arXiv:2203.16469v1`, dated 2022-03-30).

All five theorems, the corollary in Section 2, the three lemmas in Section 5, and the claims in the Remarks of Section 3 are true as stated (with the implicit domain condition $k \ge 2$ in Lemma 5.2 so that the subregion endpoints $2^{k-2}, 2^{k-1}, 3 \cdot 2^{k-2}$ in Eq. (12) are integers). During formalization, we noted four minor display/proof discrepancies in the compiled TeX, each verified in Lean 4:

1. **Complex factorization of $h(x)$ in the proof of Theorem 4.1 (`factorial-Part2.tex`, lines 304–308).**
   - *Source text*: After displaying the degree-20 minimal polynomial $h(x)$ on lines 302–303, lines 303–308 display a product of 16 linear factors times $x^4$, including the real linear factor $(x - \frac{1}{2}\sqrt{2}\sqrt{3} + \frac{1}{2}\sqrt{2})$ on line 305.
   - *Discrepancy*: Eight of the linear factors (corresponding to $(x^4 - 2x^2 + 4)(x^4 - 2x^3 + 2x^2 - 4x + 4)$) contain missing or transposed imaginary units $i$. In particular, the real value $r = \frac{\sqrt{6} - \sqrt{2}}{2}$ is not a root of $h(x)$, verified in `Papers.arxiv_2203_16469.printed_hPoly_root_counterexample`.
   - *Resolution*: The expanded polynomial $h(x)$ on lines 302–303 is exact. Its integer factorization `hPoly_factorization` shows cleanly that every complex root $\lambda \notin \{0, 1, 2\}$ satisfies $\lambda^{24} = 4096$ (`hPoly_root_pow_24`), so the proof of Theorem 4.1 is unaffected.

2. **Value of $c_1$ in the proof of Theorem 4.2 (`factorial-Part2.tex`, line 385).**
   - *Source text*: Solving the $3 \times 3$ linear system on lines 380–382 for $\bar{S}(3 \cdot 2^3) = 3$, $\bar{S}(3 \cdot 2^{27}) = 50327553$, and $\bar{S}(3 \cdot 2^{51}) = 844424913354753$, line 385 writes "$c_0 = 3/8$, $c_1 = 0$ and $\tau = -1$".
   - *Discrepancy*: The linear system uniquely implies $c_0 = 3/8$, $c_1 = 1$, and $\tau = -1$, verified in `Papers.arxiv_2203_16469.proof_three_two_pow_linear_system_solution`.
   - *Resolution*: Eq. (8) on line 389 and the statement of Theorem 4.2 already use the correct constant $+1$.

3. **Main term in the third line of Eq. (11) (`factorial-Part2.tex`, line 445).**
   - *Source text*: Line 445 writes $\bar{S}_{(x,y,z)}(3 \cdot 2^{k-2}, 2^k) = \frac{1}{8} \cdot 2^k + \mathcal{O}(\sqrt{2^k})$.
   - *Discrepancy*: The interval $(3 \cdot 2^{k-2}, 2^k]$ has length $2^{k-2}$, so its main term is $\frac{1}{8} \cdot 2^{k-2}$, not $\frac{1}{8} \cdot 2^k$. The difference $\frac{3}{32} \cdot 2^k$ is not $\mathcal{O}(\sqrt{2^k})$, verified in `Papers.arxiv_2203_16469.errata_sbarsubreg_third_line`.
   - *Resolution*: The paper itself states and uses the correct main term $\frac{1}{8} \cdot 2^{k-2}$ in Eq. (13) on line 536; our formalization proves this exact bound in `sbarTripleIntervalCount_three_quarter_bound`.

4. **Side remark $t < 2^{f_l}$ in the proof of Theorem 5.4 (`factorial-Part2.tex`, line 548).**
   - *Source text*: Writing $2^{f_1} + \dots + 2^{f_l} = t \cdot 2^{f_l}$ for the binary decomposition $n = \sum_{i=1}^j 2^{f_i}$ ($f_1 > \dots > f_j \ge 0$), line 548 asserts "$t < 2^{f_l}$ is odd" in order to apply Lemma 5.3.
   - *Discrepancy*: Whenever $f_1 \ge 2 f_l$, the odd quotient $t$ exceeds $2^{f_l}$; for example, $2^{10} + 2^1 = 513 \cdot 2^1$ has $t = 513 \ge 2^1$, verified in `Papers.arxiv_2203_16469.errata_binary_decomp_t_bound_counterexample`.
   - *Resolution*: The bound of Lemma 5.3 holds uniformly for all $0 \le r < s$ and all $t \in \mathbb{N}$ without requiring $t < 2^s$ (`sbarIntervalCount_shifted_two_pow_bound`), so the proof of Theorem 5.4 goes through unconditionally.

### Minor Notational Slips in Proofs

For completeness, we note several harmless notational slips in intermediate prose that do not affect any statements:
- Section 2 (line 185) states that the automaton `factauto` has $33$ states, whereas Figure 4 (`factauto.png`) displays $35$ states ($0$ through $34$), matching the $35$-state LSD-2 automaton `thetaDFAO` / `factDFA` (`card_thetaState`).
- Section 5 uses $s$ in Eq. (12) (lines 462–465) and $k$ in Lemma 5.2 (lines 471–475), and in the proof of Lemma 5.3 (lines 507, 510, 517) writes $d_1, d_2$ for $d_2, d_3$ and $k$ for $s$.
- In the proof of Lemma 5.3 (line 491), replacing the half-open interval $(t \cdot 2^s, t \cdot 2^s + 2^r]$ by $[t \cdot 2^s, t \cdot 2^s + 2^r)$ shifts the count by at most $1$, which is absorbed into $\mathcal{O}(\sqrt{2^r})$.
- In Section 4, Theorem 4.1 is stated for $k \ge 2$, where $k = 2$ gives $2^{-1} - 2^{-1} = 0 = \bar{S}(4)$ in $\mathbb{Q}$ or $\mathbb{R}$ (`sbarCount_two_pow_formula`), while all exponents are nonnegative integers for $k \ge 5$ (`sbarCount_two_pow_formula_nat`).
- In the proof of Theorem 5.4 (lines 546, 550), the indices $f_{l-1}, f_j$ and exponent $f_l + 1$ stand for $f_l, f_{l+1}$.

## Source & Attribution

- **Title**: *Factorials and Legendre's three-square theorem: II*
- **Author(s)**: Rob Burns
- **Copyright**: Copyright © 2022 Rob Burns (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.16469 (`arXiv:2203.16469v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Rob Burns, *Factorials and Legendre's three-square theorem: II* (`arXiv:2203.16469v1`, source file `factorial-Part2.tex`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All definitions and theorems are stated on canonical upstream carriers:
- `Nat.IsSumThreeSquares` and Legendre's three-square theorem `Nat.isSumThreeSquares_iff_not_isThreeSquareExceptional` from `PaperLib.NumberTheory.QuadraticForm.ThreeSquares`,
- `TauCeti.DFAO` and `TauCeti.IsAutomatic` from `TauCeti.Computability.AutomaticSequence`,
- `padicValNat` from `Mathlib.Data.Nat.PadicValNat`, and
- `Asymptotics.IsBigO` from `Mathlib.Analysis.Asymptotics.Defs`.

Where the source paper invokes the external software packages Walnut and SageMath for automaton minimization, gap enumeration, and linear-representation matrix algebra, this formalization proves every underlying assertion directly inside Lean 4 by:
1. constructing the explicit 35-state LSD-2 automaton for $\Theta(n) = (\gamma(n) \bmod 2, \alpha_3(n) \bmod 2, \alpha_5(n) \bmod 2)$ and proving its exact correctness on all bit strings,
2. decomposing $\Theta$ on length-$64$ blocks with a 128-pair adjacent-block transition invariant to classify all gaps and runs in $S$, $\bar{S}$, and every fiber $\bar{S}_{(x,y,z)}$, and
3. block-diagonalizing the binary transition operator via discrete Fourier analysis on $(\mathbb{Z}/2\mathbb{Z})^3$ into eight $4 \times 4$ integer transfer matrices $A_\chi$, proving both the minimal polynomial $h(x)$ and the period-$24$ dyadic error recurrences across all eight fibers.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2203_16469/Defs.lean` | Core sets `S`, `SBar`, counting functions `sCount`, `sbarCount`, `sbarIntervalCount`, $2$-adic valuation `gamma`, $3$-bit window counts `alpha3`, `alpha5`, parity triple `Theta`, fiber counts `sbarTripleCount`, and gap/run predicates `IsGap`, `IsRun`. |
| `Papers/arxiv_2203_16469/ThreeSquaresAutomaton.lean` | Odd-part congruence $n! = 2^{\gamma(n)} Z$ with $Z \equiv 3^{\alpha_3(n)} (-1)^{\alpha_5(n)} \pmod{8}$, parity criterion for $\bar{S}$, explicit LSD-2 DFAO `thetaDFAO` and DFAs `gammaDFA`, `alpha3DFA`, `alpha5DFA`, `factDFA`, and $2$-automaticity (`isAutomatic_Theta`, `isAutomatic_SBar`). |
| `Papers/arxiv_2203_16469/FourierTransfer.lean` | Fourier $4 \times 4$ transfer matrices `fourierMat`, exact counting formulas for $8 \bar{S}^0_{(x,y,z)}(2^k)$ and $8 \bar{S}^0_{(x,y,z)}(3 \cdot 2^k)$, and period-$24$ dyadic error recurrences (`sbarTripleCount0_two_pow_add_24`, `sbarTripleCount0_three_mul_two_pow_add_24`). |
| `Papers/arxiv_2203_16469/GapsAndRuns.lean` | Complete classification of gap lengths in $S$ and $\bar{S}$ (`isGap_s_iff`, `isGap_sbar_iff`), maximal run lengths in $\bar{S}$ (`isRun_sbar_iff`), exact first-occurrence theorems for gaps $42$ at $n = 23268$ and $33$ at $n = 153828$, and the uniform fiber gap bound $g \le 42$ (`isGap_sbarTriple_le_42`). |
| `Papers/arxiv_2203_16469/ExactPowerTwoFormulas.lean` | Minimal polynomial `hPoly`, exact $\mathbb{Z}[x]$-factorization `hPoly_factorization`, root power theorem `hPoly_root_pow_24`, matrix annihilation `fourierMat_aeval_hPoly`, and exact closed-form formulas for $\bar{S}(2^k)$ ($k \ge 2$) and $\bar{S}(3 \cdot 2^k)$ ($k \ge 5$). |
| `Papers/arxiv_2203_16469/AsymptoticBound.lean` | Uniform $\mathcal{O}(\sqrt{2^k})$ fiber and subinterval bounds, Hajdu–Papp Lemmas 3.1 and 3.3 (`lemma_hp3_1`, `lemma_hp3_3`), uniform shifted dyadic interval bound (`sbarIntervalCount_shifted_two_pow_bound`), and $\bar{S}(n) = \frac{1}{8} n + \mathcal{O}(\sqrt{n})$ (`sbarCount_bound`, `sbarCount_asymptotic`, `sCount_asymptotic`). |
| `Papers/arxiv_2203_16469.lean` | Public umbrella re-exporting all six modules. |

## Main Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2203_16469`.

| Source item (`factorial-Part2.tex`) | Lean declaration(s) |
|:--- |:--- |
| Theorem 2.1 (Section 2) | `factorial_mod_eight_representation`, `oddPartFactorial_mod_eight` |
| Corollary 2.2 (Section 2) | `not_isSumThreeSquares_factorial_iff`, `mem_sbar_iff_parity`, `mem_sbar_iff_Theta` |
| Section 2, Automata (Figures 1–4) | `thetaDFAO`, `gammaDFA`, `alpha3DFA`, `alpha5DFA`, `factDFA`, `isAutomatic_Theta`, `isAutomatic_SBar` |
| Theorem 3.1 (Section 3) | `isGap_s_iff`, `isGap_sbar_iff`, `isRun_sbar_iff` |
| Section 3, Remarks | `gap_42_starts_at_23268`, `first_gap_42_eq_23268`, `gap_33_starts_at_153828`, `digits_two_153828`, `first_gap_33_eq_153828`, `forall_other_sbar_gap_occurs_before_23268`, `isGap_sbarTriple_le_42` |
| Theorem 4.1 (Section 4) | `sbarCount_two_pow_formula`, `sbarCount_two_pow_formula_real`, `sbarCount_two_pow_formula_nat`, `hPoly_factorization`, `hPoly_root_pow_24` |
| Theorem 4.2 (Section 4) | `sbarCount_three_mul_two_pow_formula`, `sbarCount_three_mul_two_pow_formula_rat`, `sbarCount_three_mul_two_pow_formula_real` |
| Section 5, Eqs. (10), (11), and (13) | `sbarTripleCount_two_pow_isBigO`, `sbarTripleCount_three_mul_two_pow_isBigO`, `sbarTripleIntervalCount_two_pow_bound`, `sbarTripleIntervalCount_two_pow_succ_three_bound`, `sbarTripleIntervalCount_three_quarter_bound` |
| Lemma 5.1 (Hajdu–Papp Lemma 3.1, Section 5) | `lemma_hp3_1`, `gamma_mul_two_pow_add` |
| Lemma 5.2 (Hajdu–Papp Lemma 3.3, Section 5) | `lemma_hp3_3` |
| Lemma 5.3 (Section 5) | `sbarIntervalCount_shifted_two_pow_bound` |
| Theorem 5.4 (Section 5) | `sbarCount_asymptotic`, `sbarCount_bound`, `sCount_asymptotic` |

See `## Formalization Notes` for minor display and proof typos noted during formalization (none of which affect the truth of the main theorems).
