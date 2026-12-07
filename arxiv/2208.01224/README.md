# Sums of $k$-bonacci Numbers (`arXiv:2208.01224`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `0`-`sorry` Lean 4 (`v4.36.0`, `module` system) formalization in Lean with standard
axioms of:

> Harold R. Parks and Dean C. Wills, *Sums of $k$-bonacci Numbers*,
> `arXiv:2208.01224` (preprint `K-Nacci-2021-FQR3b-preprint.tex`, dated 2022-08-02;
> journal DOI [`10.1080/00150517.2023.12427409`](https://doi.org/10.1080/00150517.2023.12427409)).

## Formalization Notes

All theorem, proposition, and corollary statements in the compiled source
(`K-Nacci-2021-FQR3b-preprint.tex`, lines 1–678,
`arXiv:2208.01224`, dated 2022-08-02) hold verbatim as stated and are formalized without
modification. One typographical lower-limit discrepancy occurs inside an intermediate display in
the proof of Corollary :

### 1. Lower Summation Limit in the Proof Display of Corollary 

1. **Exact compiled source location**:
   `K-Nacci-2021-FQR3b-preprint.tex`, Section 3, lines 592–597
   (`arXiv:2208.01224`, preprint dated 2022-08-02), in the proof of Corollary :
   $$f_{n}^{(k)} = \sum_{i=0}^{n} f_i^{(k)} - \sum_{i=1}^{n-1} f_i^{(k)}.$$

2. **Explanation**:
   For $k \ge 1$ and $n \ge 1$, the first term of the sequence is $f_0^{(k)} = 1$, so omitting $i = 0$
   from the subtracted sum leaves
   $$\sum_{i=0}^{n} f_i^{(k)} - \sum_{i=1}^{n-1} f_i^{(k)} = f_n^{(k)} + f_0^{(k)} = f_n^{(k)} + 1 \neq f_n^{(k)}.$$
   This is purely a typographical index misprint in the intermediate display (immediately afterward,
   lines 631–632 substitute Equation `\eqref{eqn.comb2}` for the full partial sum starting at
   $i = 0$, and the corollary statement `\eqref{cor.eqn1}` itself is unaffected).

3. **Compiling Lean witness** (`Papers/arxiv_2208_01224/PartialSums.lean`):
   - `Papers.arxiv_2208_01224.sum_kbonacci_sub_Icc_one_ne`: proves for all $k \ge 1$ and $n \ge 1$
     that
     `((∑ i ∈ Finset.Icc 0 (n : ℤ), kbonacci k i : ℕ) : ℤ) - (∑ i ∈ Finset.Icc 1 ((n : ℤ) - 1), kbonacci k i : ℕ) ≠ kbonacci k (n : ℤ)`.

4. **Amended identity in Lean** (`Papers/arxiv_2208_01224/PartialSums.lean`):
   - `Papers.arxiv_2208_01224.kbonacci_eq_sum_sub_sum`: proves for all $k \in \mathbb{N}$ and $n \ge 1$ that
     `(kbonacci k (n : ℤ) : ℤ) = (∑ i ∈ Finset.Icc 0 (n : ℤ), kbonacci k i : ℕ) - (∑ i ∈ Finset.Icc 0 ((n : ℤ) - 1), kbonacci k i : ℕ)`,
     which underlies `Papers.arxiv_2208_01224.kbonacci_eq_sum_ratio`.

## Source & Attribution

- **Title**: *Sums of $k$-bonacci Numbers*
- **Authors / Creators**: Harold R. Parks, Dean C. Wills
- **Copyright**: Copyright © 2022 Harold R. Parks and Dean C. Wills (retained under CC BY 4.0)
- **Source**: [`https://arxiv.org/abs/2208.01224`](https://arxiv.org/abs/2208.01224) (`arXiv:2208.01224v1`;
  staged source `K-Nacci-2021-FQR3b-preprint.tex`, dated 2022-08-02;
  DOI [`10.1080/00150517.2023.12427409`](https://doi.org/10.1080/00150517.2023.12427409); note that
  no separate arXiv version-tag metadata file is present in the staged directory, so the source is
  identified by `arXiv:2208.01224`, date `2022-08-02`, and filename)
- **License**: **Creative Commons Attribution 4.0 International (CC BY 4.0)** —
  [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is licensed without warranties (see Section 5 of
  CC BY 4.0, [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2208_01224.lean` and
  `Papers/arxiv_2208_01224/*.lean`, together with `README.md`) is an AI-generated
  adaptation translating the mathematical definitions, constructions, theorems, corollaries, and
  proofs of the source preprint into Lean 4.
- **Non-Endorsement Notice**: No endorsement by the original authors or publisher is implied.

## Scope & Carriers

- **Compiled TeX coverage**: Covers all compiled mathematical content in Sections 1–3 of
  `K-Nacci-2021-FQR3b-preprint.tex` (lines 1–678, stopping at
  `\end{document}`; uncompiled draft notes after `\end{document}` and `%`-commented text are
  excluded).
- **Canonical carriers**: Built directly over PaperLib's `Nat.kBonacci`
  (`PaperLib.NumberTheory.KBonacci.Basic`) and Mathlib's `Composition`, `CompositionAsSet`,
  `Nat.fib`, `Finset.inclusion_exclusion_card_inf_compl`, and `Nat.choose`.
- **Formalization notes status**: All theorem and corollary statements hold verbatim. A minor typographical
  lower-limit misprint ($i = 1$ instead of $i = 0$) in an intermediate display inside the proof of
  Corollary  (line 595) is documented with a compiling Lean witness and repair in
  [Formalization Notes](#formalization-notes).

## Module Architecture

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_2208_01224.lean` | Re-export umbrella for the formalization. |
| `Papers/arxiv_2208_01224/KBonacciTilings.lean` | Integer-indexed shifted $k$-bonacci sequence `Papers.arxiv_2208_01224.kbonacci` (defined over `Nat.kBonacci`), $k = 1$ and $k = 2$ (Fibonacci) boundary specializations, $k$-bounded ruler tilings (`boundedTilings`, `rulerTilingCount`), combinatorial bijection with ruler tilings, and concrete witnesses for $f_4^{(2)} = 5$ and $f_4^{(4)} = 8$. |
| `Papers/arxiv_2208_01224/RulerHashMarks.lean` | Bounded-length tilings `boundedTilingsLe`, the hash-mark powerset bijection `rulerTilingHashEquiv`, long-tile sets `longTileSet` ($U_j$), complement-intersection representation `boundedTilingsLe_eq_inf_compl`, and spacing conditions on nonempty intersections (`nonempty_inf_longTileSet_conditions`). |
| `Papers/arxiv_2208_01224/LongTileShift.lean` | Dashed-mark coordinate-shift bijection (`shiftHashUp`, `shiftHashDown`, `sum_powersetCard_inf_longTileSet`) and the concrete $n = 11, k = 3, i = 2$ witness (`exists_fig_red_marks_witness`). |
| `Papers/arxiv_2208_01224/PartialSums.lean` | Main partial-sum formula via inclusion-exclusion (`sum_kbonacci_eq_two_pow_of_le`, `sum_kbonacci_eq`), extended upper summation limits over $\mathbb{Q}$ (`sum_kbonacci_eq_of_le_div`), closed form for $f_n^{(k)}$ (`kbonacci_eq_sum_ratio`), proof-step lower-limit witness and repair (`sum_kbonacci_sub_Icc_one_ne`, `kbonacci_eq_sum_sub_sum`), and concrete numerical benchmarks. |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2208_01224`.

| Source item (`K-Nacci-2021-FQR3b-preprint.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1, eq.  (lines 133–140): recurrence for $f_n^{(k)}$ | `KBonacciTilings.lean` | `Papers.arxiv_2208_01224.kbonacci`, `kbonacci_def`, `kbonacci_of_neg`, `kbonacci_nat`, `kbonacci_zero`, `kbonacci_nat_succ`, `kbonacci_of_pos`, `kbonacci_pos` |
| Section 1, Footnote 1 (lines 125–132): shift to standard $k$-bonacci (`Nat.kBonacci`), $f_n^{(1)} = 1$ ($n \ge 0$), and $f_n^{(2)} = F_{n+1}$ ($n \ge 0$) | `KBonacciTilings.lean` | `Papers.arxiv_2208_01224.kbonacci_sub_eq_nat_kBonacci`, `kbonacci_one_eq_one`, `kbonacci_two_eq_fib`, `kbonacci_two_sub_one_eq_fib` |
| Section 1, eq.  (lines 152–159): partial sums $\sum_{i=0}^n f_i^{(k)}$ | `PartialSums.lean` | `Papers.arxiv_2208_01224.sum_kbonacci_eq` |
| Section 2, Figure 1 (, lines 221–248): the $f_4^{(2)} = 5$ square-and-domino tilings of length $4$ | `KBonacciTilings.lean` | `Papers.arxiv_2208_01224.kbonacci_two_four`, `card_boundedTilings_two_four`, `exists_five_square_domino_tilings` |
| Section 2, Figure 2 (, lines 250–285): the $f_4^{(4)} = 8$ tilings of length $4$ | `KBonacciTilings.lean` | `Papers.arxiv_2208_01224.kbonacci_four_four`, `card_boundedTilings_four_four` |
| Section 2, Theorem (, lines 288–318): $f_n^{(k)}$ equals the number of length-$n$ ruler tilings with tiles in $\{1, \dots, k\}$ ($0$ for $n < 0$) | `KBonacciTilings.lean` | `Papers.arxiv_2208_01224.boundedTilings`, `rulerTilingCount`, `card_boundedTilings_succ`, `kbonacci_eq_rulerTilingCount`, `kbonacci_nat_eq_card_boundedTilings` |
| Section 2, Theorem (, lines 343–376): tilings of length $\le n$ and $\#(U) = 2^n$ via hash marks | `RulerHashMarks.lean` | `Papers.arxiv_2208_01224.boundedTilingsLe`, `card_boundedTilingsLe`, `boundedTilingsLe_eq_univ_of_le`, `hashMarks`, `rulerTilingHashEquiv`, `card_rulerTiling` |
| Section 2, proof of Theorem (, lines 377–382): $n \le k$ base case $\sum_{i=0}^n f_i^{(k)} = 2^n$ | `PartialSums.lean` | `Papers.arxiv_2208_01224.sum_kbonacci_eq_two_pow_of_le` |
| Section 2, proof (, lines 386–411): $U_j$ and inclusion-exclusion representation | `RulerHashMarks.lean` | `Papers.arxiv_2208_01224.longTileSet`, `mem_longTileSet_iff_hashMarks`, `boundedTilingsLe_eq_inf_compl` |
| Section 2,  (lines 414–431): nonemptiness spacing conditions on $\bigcap_{\ell=1}^i U_{j_\ell}$ | `RulerHashMarks.lean` | `Papers.arxiv_2208_01224.nonempty_inf_longTileSet_conditions` |
| Section 2,  and  (lines 434–454, 523–532): hash-mark shift bijection and $\sum_{|J|=i} \#(\bigcap_{j\in J} U_j) = \binom{n-ik}{i} 2^{n-i(k+1)}$ | `LongTileShift.lean` | `Papers.arxiv_2208_01224.shiftHashUp`, `shiftHashDown`, `strictMono_shiftHashUp`, `shiftHashDown_shiftHashUp`, `sum_powersetCard_inf_longTileSet` |
| Section 2, Figure 3 (, lines 465–521): concrete shift construction for $n = 11, k = 3, i = 2$ | `LongTileShift.lean` | `Papers.arxiv_2208_01224.exists_fig_red_marks_witness` |
| Section 2, Theorem (, lines 343–533): partial-sum closed form | `PartialSums.lean` | `Papers.arxiv_2208_01224.sum_kbonacci_eq`, `sum_kbonacci_three_eleven` |
| Section 3, Corollary (, lines 537–560): extended summation limit $\lfloor n/(k+1) \rfloor \le m \le \lfloor n/k \rfloor$ | `PartialSums.lean` | `Papers.arxiv_2208_01224.sum_kbonacci_eq_of_le_div`, `sum_kbonacci_one_two_extended` |
| Section 3, Corollary (, , lines 566–644): closed form for $f_n^{(k)}$ | `PartialSums.lean` | `Papers.arxiv_2208_01224.kbonacci_eq_sum_ratio`, `kbonacci_three_eleven` |
| Section 3, proof of Corollary  (line 595): partial-sum difference $f_n^{(k)} = \sum_{i=0}^n f_i^{(k)} - \sum_{i=0}^{n-1} f_i^{(k)}$ (typographical $i = 1$ in source) | `PartialSums.lean` | `Papers.arxiv_2208_01224.kbonacci_eq_sum_sub_sum`, `sum_kbonacci_sub_Icc_one_ne` |
