# On Pillai's problem involving two linear recurrent sequences : Padovan and Fibonacci

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Pagdame Tiebekabe and Serge Adonsou, *On Pillai's problem involving two linear recurrent sequences: Padovan and Fibonacci* (`arXiv:2207.11331v2`, 2022; Malaya J. Mat. 10(03)(2022), DOI: `10.26637/mjm1003/003`).

## Main Result

The main result (Theorem 1.1) proves that an integer $c \in \mathbb{Z}$ admits at least two distinct representations of the form
$$\mathcal{P}_m - F_n = c \quad (m > 3,\ n > 1),$$
where $\{\mathcal{P}_k\}_{k \ge 0}$ is the Padovan sequence ($\mathcal{P}_0 = \mathcal{P}_1 = \mathcal{P}_2 = 1$, $\mathcal{P}_{k+3} = \mathcal{P}_{k+1} + \mathcal{P}_k$) and $\{F_k\}_{k \ge 0}$ is the Fibonacci sequence ($F_0 = 0$, $F_1 = 1$, $F_{k+2} = F_{k+1} + F_k$), if and only if
$$c \in \{-226, -82, -52, -30, -27, -18, -9, -6, -5, -4, -3, -1, 0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 13, 15, 16, 20, 25, 31, 32, 36, 44, 52, 62, 111, 262\}.$$

This is formalized as `Papers.arxiv_2207_11331.theorem_principal` and `Papers.arxiv_2207_11331.theorem_principal_set`, together with `Papers.arxiv_2207_11331.pillai_all_representations_eq_table`, which establishes that Table 1 lists the exact set of all representations $(m, n)$ with $m > 3$ and $n > 1$ for every one of the 35 integers $c$.

## Scope

The formalization covers all Padovan/Fibonacci recurrence properties, Cardano root identities, Binet formulas, numerical enclosures, algebraic number field constructions ($\mathbb{K} = \mathbb{Q}(\sqrt{5}, \alpha)$ of degree $6$), Mahler-measure height evaluations, linear-form nonvanishing proofs, the three-stage Matveev linear-forms-in-logarithms lower bound (Lemma 2.1 and Section 3.1, specializing `PaperLib.Real.matveev_linearForm_log`, which is derived from the registered `PaperLib` megatheorem `PaperLib.NumberField.matveev_reducedDegree_linearForm_log`), generalized Baker–Davenport continued-fraction reductions (Lemma 2.2), Legendre convergent identifications, certified 448-bit logarithm enclosures, the four-stage continued-fraction reduction ($n < 7 \cdot 10^{47} \Rightarrow n \le 317$), and the certified finite search ($n \le 317$, $m \le 550$). All components other than Matveev's theorem are proved under standard Lean axioms.

Five intermediate arithmetic and typographical slips in Section 3 and Section 3.1 of `arXiv:2207.11331v2` do not affect Theorem 1.1 or Table 1 and are documented with formal counterexamples and repairs in `## Formalization Notes`.

## Module Map

All declarations live inside `namespace Papers.arxiv_2207_11331` across the modules in `Papers/arxiv_2207_11331/`, with `Papers/arxiv_2207_11331/MainTheorem.lean` assembling the final classification.

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2207_11331/PadovanFibonacci.lean` | Sections 1, 2.1 | `padovan`, `padovan_binet`, `fib_binet`, `padovanAlpha`, `padovanCoeffA`, `padovan_exp_bounds`, `fib_exp_bounds` |
| `Papers/arxiv_2207_11331/TranscendentalTools.lean` | Sections 2.2, 2.3 | `absLogHeight_eq_mahler_formula`, `matveev_lower_bound`, `bakerDavenport_lemma`, `bakerDavenport_abs`, `exists_convergent_of_abs_sub_lt` |
| `Papers/arxiv_2207_11331/AnalyticBound.lean` | Sections 3, 3.1 | `pillai_bound_n`, `padovanFibField`, `finrank_padovanFibField`, `pillai_lambda_ne_zero`–`pillai_lambda3_ne_zero`, `pillai_step1_min_lt`, `pillai_step2_max_lt`, `pillai_step3_log_bound`, `pillai_analytic_bound` |
| `Papers/arxiv_2207_11331/ConvergentBounds.lean` | Section 3.2 | `logDelta_bounds_lit`, `logAlpha_bounds_lit`, `logGamma_bounds_lit`, `convP1`, `convQ1`, `tau_convergent_eq`, `tau_distInt_bound` |
| `Papers/arxiv_2207_11331/BakerDavenportReduction.lean` | Section 3.2 | `pillai_bakerDavenport_reduction` ($n < 7 \cdot 10^{47} \Rightarrow n \le 317$) |
| `Papers/arxiv_2207_11331/FiniteSearch.lean` | Section 3, Table 1 | `pillaiValues`, `pillaiTable`, `pillaiTable_sound`, `pillaiValues_has_two_reps`, `pillai_padovan_le_550_of_fib_le_317`, `pillai_finite_search_le_317` |
| `Papers/arxiv_2207_11331/MainTheorem.lean` | Section 1, Theorem 1.1, Table 1 | `HasTwoPillaiReps`, `pillai_ordered_n_le_317`, `pillai_table_complete`, `pillai_all_representations_eq_table`, `theorem_principal`, `theorem_principal_set` |

## Formalization Notes

Source: Pagdame Tiebekabe and Serge Adonsou, *On Pillai's problem involving two linear recurrent sequences: Padovan and Fibonacci*, `arXiv:2207.11331v2` (2022), `main.tex`.

Theorem 1.1 and Table 1 hold exactly as stated. The five entries below document intermediate inequalities and numerical deductions in Section 3 and Section 3.1 of `arXiv:2207.11331v2` (using the compiled sequential equation numbering of `main.tex`) that require correction along the proof path; each entry cites a formal counterexample and its repaired proof in this formalization.

### 1. Section 3, Equation (10b) (`main.tex` line 240)

- **Printed statement**:
  $$\delta^{n-1} \ge F_n > F_n - F_{n_1} = \mathcal{P}_m - \mathcal{P}_{m_1} = \mathcal{P}_{m-5} \ge \alpha^{m-7},$$
  writing an equality $\mathcal{P}_m - \mathcal{P}_{m_1} = \mathcal{P}_{m-5}$ instead of the inequality $\mathcal{P}_m - \mathcal{P}_{m_1} \ge \mathcal{P}_{m-5}$.
- **Counterexample**: For the genuine solution $(m, n) = (24, 15)$ and $(m_1, n_1) = (9, 4)$ satisfying $3 < m_1 < m$, $1 < n_1 < n$, and $\mathcal{P}_{24} - F_{15} = 6 = \mathcal{P}_9 - F_4$, one has $\mathcal{P}_{24} - \mathcal{P}_9 = 616 - 9 = 607 \ne 151 = \mathcal{P}_{19}$. Formalized in `Papers.arxiv_2207_11331.not_printed_min_n_eq_twentyFour_fifteen` (`MainTheorem.lean`).
- **Formalization**: Replace the equality by $\mathcal{P}_m - \mathcal{P}_{m_1} \ge \mathcal{P}_{m-5}$ (`Papers.arxiv_2207_11331.padovan_sub_ge_padovan_sub_five` in `PadovanFibonacci.lean`), yielding $\alpha^{m-7} < \delta^{n-1}$ (`Papers.arxiv_2207_11331.pillai_padovanAlpha_lt_goldenRatio` in `AnalyticBound.lean`).

### 2. Section 3, Equation (11) (`main.tex` line 245)

- **Printed statement**:
  $$1 + \left(\frac{\log \alpha}{\log \delta}\right)(m - 1) < n < \left(\frac{\log \alpha}{\log \delta}\right)(m - 7) + 4.$$
  Here $m - 1$ and $m - 7$ are transposed from Equations (10a)–(10b); since $6 \cdot \frac{\log \alpha}{\log \delta} > 3.5 > 3$, the printed lower bound strictly exceeds the printed upper bound for every $m$.
- **Counterexample**: The genuine solution $(m, n) = (24, 15)$, $(m_1, n_1) = (9, 4)$ satisfies all standing hypotheses while violating Equation (11). Formalized in `Papers.arxiv_2207_11331.not_printed_bound_n_twentyFour_fifteen` (`AnalyticBound.lean`).
- **Formalization**:
  $$1 + \left(\frac{\log \alpha}{\log \delta}\right)(m - 7) < n < \left(\frac{\log \alpha}{\log \delta}\right)(m - 1) + 4,$$
  proved in `Papers.arxiv_2207_11331.pillai_bound_n` (`AnalyticBound.lean`).

### 3. Section 3, Finite-Search Box Bound (`main.tex` line 248)

- **Printed statement**: "If $n < 300$, then $m \le 190$. We ran a computer program for $2 \le n_1 < n \le 300$ and $1 \le m_1 < m < 190$."
  This inverts the slope $\frac{\log \alpha}{\log \delta} \approx 0.5843$ when solving the lower bound of Equation (11) for $m$ in terms of $n$.
- **Counterexample to the deduction from Equation (11)**: The pair $(m, n) = (510, 299)$ satisfies $n < 300$ and both sides of the repaired logarithmic sandwich `pillai_bound_n`, yet $m = 510 > 190$. Formalized in `Papers.arxiv_2207_11331.not_m_le_190_from_bound_n_at_299` (`MainTheorem.lean`).
- **Formalization**: Using $\mathcal{P}_{m-5} \le \mathcal{P}_m - \mathcal{P}_{m_1} = F_n - F_{n_1} < F_n$, any ordered solution with $n \le 317$ satisfies $m \le 550$ (`Papers.arxiv_2207_11331.pillai_padovan_le_550_of_fib_le_317` in `FiniteSearch.lean`). The certified finite search `Papers.arxiv_2207_11331.pillai_finite_search_le_317` exhaustively checks the full range $n \le 317$, $m \le 550$ and confirms that all solutions satisfy $m \le 24$ and $n \le 15$.

### 4. Section 3.1, Equations (15) and (17b) (`main.tex` lines 359, 362, 369, 373, 433)

- **Printed statement**: In Case 1 of Step 2, substituting $(n - n_1)\log \delta < 8.45 \cdot 10^{13}(1 + \log 2n)$ into $\frac{1}{2}(n - n_1)\log \delta + \log \sqrt{5} + \frac{\log 23}{3} + \log 2$, the text rounds down $\frac{1}{2} \cdot 8.45 \cdot 10^{13} = 4.225 \cdot 10^{13}$ to $4.22 \cdot 10^{13}$ (line 359), sets $A_1 = 2.53 \cdot 10^{14}(1 + \log 2n)$ (line 362), and concludes $(m - m_1)\log \alpha < 2.96 \cdot 10^{27}(1 + \log 2n)^2$ (lines 373 and 433, Equation (17b)).
- **Counterexample to the downward rounding**: Even using the unrounded Step 1 Matveev constant $C_1 = M_0 \cdot 6 h(\sqrt{5} a) \approx 8.4466 \cdot 10^{13}$, where $M_0 = C(3, 6)(3\log\delta)(2\log\alpha) \approx 1.1684 \cdot 10^{13}$, one has $C_1 / 2 > 4.22 \cdot 10^{13}$, $3 C_1 > 2.53 \cdot 10^{14}$, and $M_0 \cdot (3 C_1) > 2.96 \cdot 10^{27}$. Formalized in `Papers.arxiv_2207_11331.not_printed_step2_rounding` (`MainTheorem.lean`).
- **Formalization**: Retaining the upper-rounded constant $A_1 = 2.536 \cdot 10^{14}(1 + \log 2n)$ gives $\max\{(n - n_1)\log \delta, (m - m_1)\log \alpha\} < 2.97 \cdot 10^{27}(1 + \log 2n)^2$ (`Papers.arxiv_2207_11331.pillai_step2_max_lt` in `AnalyticBound.lean`), which still satisfies the Step 3 parameter $A_1 = 1.78 \cdot 10^{28}(1 + \log 2n)^2$.

### 5. Section 3.1, Final Matveev Bound (`main.tex` lines 468–470)

- **Printed statement**: Combining Matveev's lower bound $\log |\Lambda_3| > -2.08 \cdot 10^{41}(1 + \log 2n)^3$ with Equation (18) ($|\Lambda_3| < 13.8 \, \delta^{4-n}$), the text writes
  $$(n - 4) < 2.08 \cdot 10^{41}(1 + \log 2n)^3,$$
  leading to $n < 2.83 \cdot 10^{47}$. This omits the factor $\log \delta \approx 0.4812 < 1$ multiplying $n - 4$ on the left-hand side.
- **Counterexample to the algebraic deduction step**: At $n = 4 \cdot 10^{47} \ge 300$, the true comparison $(n - 4)\log \delta - \log 13.8 < 2.081 \cdot 10^{41}(1 + \log 2n)^3$ holds, whereas both printed inequalities $n - 4 < 2.08 \cdot 10^{41}(1 + \log 2n)^3$ and $n < 2.83 \cdot 10^{47}$ fail. Formalized in `Papers.arxiv_2207_11331.not_printed_step3_bound_at_4e47` (`MainTheorem.lean`).
- **Formalization**: Retaining $\log \delta$ yields $(n - 4)\log \delta - \log 13.8 < 2.081 \cdot 10^{41}(1 + \log 2n)^3$ (`Papers.arxiv_2207_11331.pillai_step3_log_bound`) and hence $n < 7 \cdot 10^{47}$ (`Papers.arxiv_2207_11331.pillai_n_lt_of_ge_300` and `Papers.arxiv_2207_11331.pillai_analytic_bound` in `AnalyticBound.lean`). In Section 3.2, `ConvergentBounds.lean` and `BakerDavenportReduction.lean` apply the four-stage Baker–Davenport reduction with $M = 7 \cdot 10^{47}$ using the 118th continued-fraction convergent of $\log \delta / \log \alpha$ ($q_{118} > 6 M$), reducing directly to $n \le 317$.

## Source & Attribution

- **Title**: *On Pillai's problem involving two linear recurrent sequences : Padovan and Fibonacci*
- **Author(s)**: Pagdame Tiebekabe, Serge Adonsou
- **Copyright**: Copyright © 2022 Pagdame Tiebekabe, Serge Adonsou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.11331 (`arXiv:2207.11331v2`); DOI: https://doi.org/10.26637/mjm1003/003; Malaya J. Mat. 10(03)(2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
