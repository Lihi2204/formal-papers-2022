# CNF Encodings of Parity (`arXiv:2203.01082`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *CNF Encodings of Parity* by Gregory Emdin,
Alexander S. Kulikov, Ivan Mihajlin, and Nikita Slezkin (`arXiv:2203.01082`).
All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), building on the canonical `Cslib` and `CslibFrontier` propositional-logic,
parity, satisfiability coding lemma, and alternating-formula libraries.

## Source & Attribution

- **Title**: *CNF Encodings of Parity*
- **Author(s)**: Gregory Emdin, Alexander S. Kulikov, Ivan Mihajlin, Nikita Slezkin
- **Copyright**: Copyright (c) 2022 Gregory Emdin, Alexander S. Kulikov, Ivan Mikhajlin, Nikita Slezkin (`\Copyright{Gregory Emdin, Alexander~S. Kulikov, Ivan Mikhajlin, Nikita Slezkin}`)
- **Source**: https://arxiv.org/abs/2203.01082 (`arXiv:2203.01082v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Structure and Main Results

All declarations live in `namespace Papers.arxiv_2203_01082` and are exported through
`Papers/arxiv_2203_01082.lean`.

| Source Item (`parity_cnf_encodings.tex`) | Lean Declaration(s) | Summary |
| :--- | :--- | :--- |
| Section 1.1, Equation (1) (`eq:blocks`, L110--134) | `exists_parity_cnf_encoding_blocks`, `exists_parity_cnf_encoding_linear` | Block-partition upper bounds: $m \le 4(s+1) 2^{n/(s+1)}$, width $k \le 3 + n/(s+1)$, and $m \le 4n$ for $s = n - 1$. |
| Theorem 1 (`thm:main`, L142--158) | `thm_main`, `thm_main_unconditional`, `thm_main_asymptotic` | Combined lower bounds for CNF encodings of $\mathrm{PAR}_n$ (size vs. non-determinism, clause width, and linear clause count). |
| Equation (2) (`eq:sm`, L146--148, L523--615) | `parity_encoding_size_lower_of_le_log`, `parity_encoding_size_lower_of_le`, `parity_encoding_size_lower_unconditional`, `exists_parity_encoding_violating_unrestricted_sm` | Size--non-determinism trade-off $m \ge \frac{1}{8} \frac{s+1}{n} 2^{n/(s+1)}$ for $s \le n$ (and $s + 1 + 1/n \le n \ln 2$), unconditional bound $m \ge \frac{1}{8n} 2^{n/(s+1)}$ for all $s$, and counterexample for unrestricted $s$ (see Formalization Notes). |
| Equation (3) (`eq:sw`, L150--152, L624--630) | `parity_encoding_width_mul_le`, `parity_encoding_width_ge` | Width lower bound $k \ge n / (s + 1)$ (equivalently $n \le k (s + 1)$). |
| Equation (4) (`eq:m`, L154--156, L632--741) | `parity_encoding_size_linear_lower`, `parity_encoding_size_linear_lower_int` | Unlimited non-determinism lower bound $m \ge 3n - 9$ (equivalently $3n \le m + 9$). |
| Lemma 2 (`lemma:detparity`, L209--218) | `det_parity_cnf_lower`, `det_parity_cnf_upper`, `det_parity_cnf_min_size` | Minimum CNF size computing $\mathrm{PAR}_n$ ($n \ge 1$) is $2^{n-1}$ (lower bound recalled from `Cslib.Logic.PL.CNF.two_pow_le_length_of_eval_eq_parity`). |
| Example, Equation (6) (`eq:toyenc`, L233--238) | `toyEncodingPar4Literal`, `toyEncodingPar4Literal_not_encodes_parity`, `toyEncodingPar4`, `toyEncodingPar4_encodes` | Literal formula in Equation (6) (`eq:toyenc`) encodes $\neg \mathrm{PAR}_4$; repaired 10-clause, width-3 encoding of $\mathrm{PAR}_4$ (see Formalization Notes). |
| Lemma 3 (Section 2.5, L437--456) | `encoding_to_sigma3_formula`, `encoding_to_sigma3_circuit` | Expansion of a size-$m$, $s$-auxiliary CNF encoding into a $\Sigma_3(2^s, m \cdot 2^s)$-formula and a $\Sigma_3(2^s, m)$-circuit. |
| Lemma 4 (`lemma:circuit2encoding`, L467--480) | `sigma3_formula_to_encoding`, `sigma3_circuit_to_encoding` | Conversion of a $\Sigma_3(t, r)$-formula (resp. circuit) with $t \ge 1$ into a CNF encoding with $\lceil \log_2 t \rceil$ auxiliary variables and at most $r$ (resp. $rt \le 2rt$) clauses via prefix-free subcube partitions. |
| Section 2.5 corollaries (L484--490) | `sigma3_formula_parity_lower_via_encoding`, `sigma3_circuit_parity_lower_via_encoding` | Derived depth-3 parity lower bounds $\Omega(2^{\sqrt{n}}/n)$ for $\Sigma_3$-formulas and $\Omega(2^{\sqrt{n/2}}/n)$ for $\Sigma_3$-circuits. |
| Lemma 5 (`lemma:isolatedweight`, L518--521) | `card_isolated_weight_ge_le` | At most $2^{n-\mu}$ isolated solutions of weight at least $\mu$, recalled from `Cslib.Logic.PL.CNF.card_filter_le_sum_inv_critWidth_mul_two_rpow_le`. |
| Lemma 6 (`lemma:isolated`, L620--622) | `card_isolated_kcnf_le` | At most $2^{n - n/k}$ isolated solutions for a $k$-CNF, recalled from `Cslib.Logic.PL.CNF.card_isolatedInputs_mul_two_rpow_le`. |
| Non-vacuity witness | `thm_main_nonvacuity` | Joint satisfiability of the hypotheses of `thm_main` on $\mathrm{PAR}_4$ and for all $n \ge 4$, $s \le n$. |

### Modules

- `Papers/arxiv_2203_01082/Defs.lean`: `Encodes`, auxiliary restriction `restrictAux`,
  expansion `expandAux`, `Sigma3Formula` (bridged to `Cslib.Circuits.Boolean.AltFormula`),
  and `Sigma3Circuit`.
- `Papers/arxiv_2203_01082/DepthThree.lean`: deterministic parity CNF size (`lemma:detparity`),
  block-partition upper bounds (`eq:blocks`), the $\mathrm{PAR}_4$ example (`eq:toyenc`), and the
  CNF-encoding / $\Sigma_3$ conversions (`lemma:circuit2encoding`).
- `Papers/arxiv_2203_01082/CodingBounds.lean`: Paturi--Pudlák--Zane isolated-solution lemmas,
  the width lower bound (`eq:sw`), the size--non-determinism trade-off (`eq:sm`), the
  unrestricted-$s$ counterexample, and the depth-3 corollaries.
- `Papers/arxiv_2203_01082/CleanClauseSet.lean`: clean clause-set machinery, variable assignment,
  literal substitution, Davis--Putnam resolution elimination, and parity criticality.
- `Papers/arxiv_2203_01082/LinearLowerBound.lean`: strong-induction case analysis proving
  $m \ge 3n - 9$ (`eq:m`).
- `Papers/arxiv_2203_01082/Main.lean`: combined Theorem 1 statements and joint non-vacuity
  witnesses.

## Formalization Notes

### Sign of the final two clauses in Example, Equation (6) (`eq:toyenc`)

In `arXiv:2203.01082` (`parity_cnf_encodings.tex:231-238`), Equation (6) displays a 10-clause CNF
ending in $(\overline{x_4} \lor y_2) \land (x_4 \lor \overline{y_2})$ and states that it encodes
$\mathrm{PAR}_4$. Since the first eight clauses enforce $y_1 = x_1 \oplus x_2$ and
$y_2 = y_1 \oplus x_3$ while the final two clauses enforce $x_4 = y_2$, the displayed formula
encodes $\neg \mathrm{PAR}_4$ (even parity) rather than $\mathrm{PAR}_4$: the all-zero input
$(0, 0, 0, 0)$ satisfies it with $(y_1, y_2) = (0, 0)$ despite $\mathrm{PAR}_4(0, 0, 0, 0) = 0$.
We formalize the literal displayed formula (`toyEncodingPar4Literal`), prove
`Papers.arxiv_2203_01082.toyEncodingPar4Literal_not_encodes_parity` and
`toyEncodingPar4Literal_encodes_not_parity`, and prove `toyEncodingPar4_encodes` for the repaired
10-clause formula whose last two clauses are $(x_4 \lor y_2) \land (\overline{x_4} \lor \overline{y_2})$.

### Clarified scope of Equation (2) (`eq:sm`) for large $s$

In `arXiv:2203.01082` (`parity_cnf_encodings.tex:146-148`), Theorem 1(1) states the lower bound

$$m \ge \Omega\!\left(\frac{s+1}{n} \cdot 2^{n/(s+1)}\right)$$

without placing an upper bound on the number $s$ of non-deterministic variables, whereas the
abstract (`parity_cnf_encodings.tex:73`) and the large-$s$ branch of the proof
(`parity_cnf_encodings.tex:594-595`) state the bound $m \ge \Omega(2^{n/(s+1)} / n)$ without the
factor $s + 1$.

When $n \ge 1$ is fixed and $s \to \infty$, the quantity $\frac{s+1}{n} \cdot 2^{n/(s+1)}$ grows
without bound while $\mathrm{PAR}_n$ admits encodings with a fixed number of clauses independent
of $s$. The theorem
`Papers.arxiv_2203_01082.exists_parity_encoding_violating_unrestricted_sm` proves (under
standard Lean axioms) that for every $n \ge 1$ and every constant $c > 0$, there exist $s \ge 2$
and a clean, duplicate-free CNF encoding of $\mathrm{PAR}_n$ of size $2^{n-1} + 4$ in which every
auxiliary variable occurs at least twice positively and at least twice negatively, yet
$m < c \cdot \frac{s+1}{n} \cdot 2^{n/(s+1)}$.

We formalize both complementary true statements with explicit constant $1 / 8$:

1. **Limited non-determinism (repaired $(s+1)/n$ bound):**
   `Papers.arxiv_2203_01082.parity_encoding_size_lower_of_le` proves
   $m \ge \frac{1}{8} \cdot \frac{s+1}{n} \cdot 2^{n/(s+1)}$ for all $n \ge 1$ and $s \le n$
   (and `Papers.arxiv_2203_01082.parity_encoding_size_lower_of_le_log` proves it under the
   proof's regime $s + 1 + 1/n \le n \ln 2$).
2. **Unconditional bound for arbitrary $s$:**
   `Papers.arxiv_2203_01082.parity_encoding_size_lower_unconditional` proves
   $m \ge \frac{1}{8n} \cdot 2^{n/(s+1)}$ for all $n \ge 1$ and all $s \in \mathbb{N}$, which
   directly yields both depth-3 parity lower bounds in Section 2.5
   (`sigma3_formula_parity_lower_via_encoding` and `sigma3_circuit_parity_lower_via_encoding`).
