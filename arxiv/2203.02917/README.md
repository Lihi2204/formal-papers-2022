# Intertwining of Complementary Thue-Morse Factors (`arXiv:2203.02917v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper by Jeffrey Shallit, *"Intertwining of Complementary Thue-Morse Factors"*, `arXiv:2203.02917v1` (2022).

## Formalization Notes

1. **Second-branch inequality for $g(n)$ in Corollary 5 (`int-arxiv.tex`, lines 616–619, `arXiv:2203.02917v1`)**:
   - **Note**: For $n \ge 3$, the closed-form formula for $g(n)$ is printed as
     $$g(n) = \begin{cases} 2^{k-1}, & \text{if } 2^k + 1 < n \le 3 \cdot 2^{k-1} + 1; \\ n - 2^{k-1} - 1, & \text{if } 3 \cdot 2^{k-1} + 1 < n \le 2^k + 1. \end{cases}$$
     Because $2^k < 3 \cdot 2^{k-1}$ for every integer $k$, the second condition $3 \cdot 2^{k-1} + 1 < n \le 2^k + 1$ is unsatisfiable for all $(n, k)$. Consequently, every integer of the form $n = 2^m + 1$ with $m \ge 1$ (including $n = 3$, where the table on line 427 gives $g(3) = 1$) falls outside both printed intervals. In addition, the index $k$ ranges over integers $k \ge 1$ (for $k = 0$ and $n = 2$, the first branch of $f(n)$ would give $3 \cdot 2^{-2} < 2 \le 2^0 + 1$ with $2^0 = 1 \ne 2 = f(2)$).
   - **Lean counterexamples**:
     - `Papers.arxiv_2203_02917.not_printed_gCount_branch_two` in [`ClosedForms.lean`](Papers/arxiv_2203_02917/ClosedForms.lean) proves $\neg\bigl(3 \cdot 2^{k-1} + 1 < n \le 2^k + 1\bigr)$ over $\mathbb{Q}$ for all $n : \mathbb{N}$ and $k : \mathbb{Z}$.
     - `Papers.arxiv_2203_02917.printed_gCount_uncovered_two_pow_add_one` and `Papers.arxiv_2203_02917.printed_gCount_uncovered_three` prove that $n = 2^m + 1$ ($m \ge 1$) and $n = 3$ (with `gCount 3 = 1`) satisfy neither printed branch for any $k : \mathbb{Z}$.
     - `Papers.arxiv_2203_02917.fCount_branch_one_false_at_zero` verifies that $n = 2, k = 0$ satisfies the $f(n)$ first-branch inequality while `fCount 2 = 2 ≠ 2 ^ 0`.
   - **Formalization repair**: Replacing $2^{k-1}$ by $2^{k-2}$ in the lower bound of the second branch yields the sharp partition
     $$g(n) = \begin{cases} 2^{k-1}, & \text{if } 2^k + 1 < n \le 3 \cdot 2^{k-1} + 1, \\ n - 2^{k-1} - 1, & \text{if } 3 \cdot 2^{k-2} + 1 < n \le 2^k + 1, \end{cases}$$
     indexed by the unique integer $k \ge 1$ with $3 \cdot 2^{k-2} + 1 < n \le 3 \cdot 2^{k-1} + 1$, proved in `gCount_eq_two_pow`, `gCount_eq_sub_two_pow`, and `gCount_closed_form` in [`ClosedForms.lean`](Papers/arxiv_2203_02917/ClosedForms.lean).

2. **Introductory length-$5$ factor display (`int-arxiv.tex`, lines 128–135, `arXiv:2203.02917v1`)**:
   - **Note**: In Section 1, the text introduces the complementary pair `01101` and `10010`, displays the prefix of $\mathbf{t}$ with `01101` highlighted in red and `10110` (rather than the complement `10010`) highlighted in blue at indices $11$ and $19$, and states that $I(\mathtt{01101}) = (\mathtt{ABBA})^\omega$. In fact, $\overline{\mathtt{01101}} = \mathtt{10010} \ne \mathtt{10110}$, the occurrences of `01101` and `10010` in $\mathbf{t}[0..30]$ sit at indices $0$ (`01101`), $8$ (`10010`), $12$ (`01101`), $16$ (`10010`), and $24$ (`01101`), and dyadic scaling $(2 \cdot 0,\, 2 \cdot 2 + 1) \mapsto (0, 3)$ gives $I(\mathtt{01101}) = I(\mathtt{011}) = (\mathtt{AB})^\omega \ne (\mathtt{ABBA})^\omega$. By contrast, the length-$5$ factor $\mathbf{t}[4..8] = \mathtt{10011}$ reduces via $(2 \cdot 2,\, 2 \cdot 2 + 1) \mapsto (2, 3)$ to $\mathbf{t}[2..4] = \mathtt{101}$ and has $I(\mathtt{10011}) = (\mathtt{ABBA})^\omega$.
   - **Lean counterexample & witness**: `Papers.arxiv_2203_02917.word01101_bitCompl_ne_10110`, `Papers.arxiv_2203_02917.infSlice_thueMorse_11_5_and_19_5`, `Papers.arxiv_2203_02917.intertwiningSeq_word01101`, `Papers.arxiv_2203_02917.intertwiningSeq_word01101_ne_patABBA`, and `Papers.arxiv_2203_02917.intertwiningSeq_10011` in [`ClosedForms.lean`](Papers/arxiv_2203_02917/ClosedForms.lean).

## Source & Attribution

- **Title**: *Intertwining of Complementary Thue-Morse Factors*
- **Author(s)**: Jeffrey Shallit
- **Copyright**: Copyright © 2022 Jeffrey Shallit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.02917 (`arXiv:2203.02917v1`); arXiv cs.FL (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, first-order Walnut predicates, finite automata, linear representations, and theorems compiled in `int-arxiv.tex` (`arXiv:2203.02917v1`) are formalized in `Papers.arxiv_2203_02917`:

* **Statement discrepancies & repairs**:
  Two minor statement discrepancies in `arXiv:2203.02917v1`—the printed lower bound $3 \cdot 2^{k-1} + 1 < n \le 2^k + 1$ in the second branch of $g(n)$ (`int-arxiv.tex`, lines 616–619) and the introductory length-$5$ display pairing `01101` with `10110` (`int-arxiv.tex`, lines 128–135)—are formalized with compiling counterexamples and adjusted formulations in [`ClosedForms.lean`](Papers/arxiv_2203_02917/ClosedForms.lean) and documented in `## Formalization Notes`.

## Section-to-Module Map

| Paper section / item | Lean module (`Papers/arxiv-2203.02917/`) | Summary of formalized content |
|:--- |:--- |:--- |
| Section 1–2 (Theorem 1 carriers) | [`Defs.lean`](Papers/arxiv_2203_02917/Defs.lean) | `AreComplementary`, recurrence (`isRecurrent_thueMorse`) and complement-invariance (`isBitComplInvariant_thueMorse`) of `TauCeti.thueMorse`, `IntertwiningLetter`, `RepeatPattern`, the six canonical patterns (`thueMorseAB`, `thueMorseBA`, `patAB`, `patBA`, `patABBA`, `patBAAB`), `occPos`, `intertwiningSeq`, and order-preserving / doubling transport lemmas. |
| Section 2 (Walnut formulas) | [`FirstOrder.lean`](Papers/arxiv_2203_02917/FirstOrder.lean) | All seventeen first-order predicates (`feq`, `feqc`, `either`, `consec`, `ab`, `first`, `afirst`, `abpat`, `bapat`, `firstc`, `abfirst`, `abb`, `bba`, `baa`, `aab`, `abbapat`, `baabpat`) and inductive equivalences (`abpat_iff_intertwiningSeq_eq_patAB`, `bapat_iff_intertwiningSeq_eq_patBA`, `abbapat_iff_intertwiningSeq_eq_patABBA`, `baabpat_of_intertwiningSeq_eq_patBAAB`). |
| Section 1–2 (Lengths `1, 2, 3`, `alloccur`) | [`BaseCases.lean`](Papers/arxiv_2203_02917/BaseCases.lean) | Exact intertwining sequences for `0`, `1`, `01`/`10` (Spiegelhofer), `11`/`00` (Bernhardt), all six length-$3$ Thue-Morse factors (`011`, `100`, `110`, `001`, `101`, `010`), and the Walnut witness conjunction `alloccur`. |
| Section 2 (Theorem 1, `checkeach`, length-`2` dichotomy) | [`DyadicScaling.lean`](Papers/arxiv_2203_02917/DyadicScaling.lean) | Parity synchronization for factors of length $m \ge 4$ (`not_odd_occ_of_even_slice`), four-branch dyadic scaling law for $n \ge 2$ (`intertwiningSeq_infSlice_{even_even,even_odd,odd_even,odd_odd}`), main six-case classification (`intertwiningSeq_classification`), `baabpat_iff_intertwiningSeq_eq_patBAAB`, `checkeach`, and length-$2$ dichotomy. |
| Section 2 (Theorem 2, `checklen`) | [`DyadicScaling.lean`](Papers/arxiv_2203_02917/DyadicScaling.lean) | `checklen` and realization of all four periodic patterns for all $n \ge 3$ (`exists_factor_of_length_with_repeatPattern`). |
| Section 3 (Figures 1–4 & Remark 3) | [`Automata.lean`](Papers/arxiv_2203_02917/Automata.lean) | Parallel MSB-first binary decoding/encoding (`decodeBits`, `decodePair`, `encodeBits`, `encodePair`), the 30-state minimal DFAO (`combinedIntertwiningDFAO`, surjectivity, and `minimal_combinedIntertwiningDFAO`), and the four exact DFAs of Figures 1–4 (`abpatDFA`, `bapatDFA`, `abbapatDFA`, `baabpatDFA`) with full acceptance equivalences. |
| Section 4 (Factor counts, table & OEIS Theorem 4) | [`FactorCounts.lean`](Papers/arxiv_2203_02917/FactorCounts.lean) | `factorsWithPattern`, `fCount`, `gCount`, complement bijections (`factorsWithPatternComplEquiv`), subword complexity partition `2 * fCount n + 2 * gCount n`, `firstocc`/`mab`/`mabba` bridges, dyadic recurrences (`2 ≤ n`), Table (`1 ≤ n ≤ 15`), `oeisA006165`, `oeisA060973`, and `fCount (n + 1) = 2 * oeisA006165 n` (`1 ≤ n`), `gCount (n + 1) = oeisA060973 n` (`0 ≤ n`). |
| Section 4 (Linear representations) | [`MatrixRepresentations.lean`](Papers/arxiv_2203_02917/MatrixRepresentations.lean) | MSB-first base-$2$ digit API (`decodeFin2MSB`, `msbDigits`), the four linear representations `(v_1, \gamma_1, w_1)` through `(v_4, \gamma_4, w_4)` (`linRepF`, `linRepA006165`, `linRepG`, `linRepA060973`) on `TauCeti.LinearRepresentation`, and the minimized rank-$1$ (`-2 [n = 0]`) and rank-$0$ (`0`) difference representations. |
| Section 4 & Section 1 (Closed forms & formalization notes) | [`ClosedForms.lean`](Papers/arxiv_2203_02917/ClosedForms.lean) | Dyadic interval partitions, closed forms for `fCount n` (`n ≥ 2`) and repaired `gCount n` (`n ≥ 3`), piecewise subword complexity of `thueMorse` (`n ≥ 3`), and compiling counterexamples for the printed second-branch condition of `g(n)` and the Section 1 `01101` prose display. |
| Umbrella export | [`../arxiv-2203.02917.lean`](Papers/arxiv_2203_02917/) | Exports all submodules of `Papers.arxiv_2203_02917`. |
| Formalization notes | `## Formalization Notes` | Documents the two statement discrepancies in `arXiv:2203.02917v1` and their Lean counterexamples and repairs. |
