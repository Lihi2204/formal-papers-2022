# Formalization of "On disjoint sets" (`arXiv:2208.11357v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex`
(`arXiv:2208.11357v1`). Each substantive discrepancy is accompanied by a compiling Lean 4
counterexample on canonical `Set ℕ` carriers in `Papers/arxiv_2208_11357/Errata.lean`.

### 1. Subsequence extraction and normalization in Proposition 2

- **Source location**: Section 2, `Proposition 2` (`main.tex`, lines 322–326, `arXiv:2208.11357v1`).
- **Note**:
  1. Literally read, `Proposition 2` asserts that at least one of alternatives (i) or (ii) holds
     along the full given sequence `{x_n}`. In fact, the proof in Section 2 passes to a
     subsequence along which either `(A(x_n / 2) - A(x_n / 4)) / A(x_n / 2) → 0` or
     `(B(x_n / 2) - B(x_n / 4)) / B(x_n / 2) → 0` (via `t_A(n) t_B(n) → 0`). Without passing to a
     subsequence, neither alternative need hold globally along `{x_n}`.
  2. Parts (i) and (ii) write `A(z_n) - A(y_n) = o(x_n)` and `B(z_n) - B(y_n) = o(x_n)`, whereas
     the induction yields `o(A(x_n))` (resp. `o(B(x_n))`), which is stronger whenever
     `A(x_n) = o(x_n)` and is what the proof of `Theorem 1(i)` actually uses.
- **Lean counterexample**: `Papers.arxiv_2208_11357.errata_proposition2_counterexample`
  (`Papers/arxiv_2208_11357/Errata.lean`) constructs disjoint bit-slice sets `A = bitSet blockEven`
  and `B = bitSet (fun k ↦ !blockEven k)` along the strictly increasing positive sequence
  `x_n = 2^{blockStart (n + 2)} + 2^{blockStart (n + 1)} - 1`, proving
  `A.AreDisjointDiffSets B` and `A(x_n) B(x_n) / x_n → 2`, while showing that `A(x_n / 4) / A(x_n)`
  is bounded above by `3 / 8` along odd `n` and `B(x_n / 4) / B(x_n)` is bounded above by `3 / 8`
  along even `n`. Hence no `y_n = o(x_n)` can satisfy `A(y_n) / A(x_n) → 1 / 2` or
  `B(y_n) / B(x_n) → 1 / 2` along the full sequence `{x_n}` (even under the weaker `o(x_n)` middle
  bound).
- **Amended formalization**: `Papers.arxiv_2208_11357.proposition2_subseq`,
  `Papers.arxiv_2208_11357.exists_subseq_proposition2`,
  `Papers.arxiv_2208_11357.proposition2_of_left_quarter_flat`, and
  `Papers.arxiv_2208_11357.proposition2_of_right_quarter_flat`
  (`Papers/arxiv_2208_11357/Proposition2.lean`) establish the `o(A(x_n))` / `o(B(x_n))`
  decomposition along any quarter-flat subsequence. Using an arbitrary-subsequence contradiction
  (`eventually_of_quarter_flat_subseq`), `theorem1_i` and `theorem1_ii`
  (`Papers/arxiv_2208_11357/Theorem1.lean`) hold unconditionally along the full sequence `{x_n}`.

### 2. Counting inequality preceding the Corollary

- **Source location**: Section 1 (`main.tex`, line 297, `arXiv:2208.11357v1`).
- **Note**: Line 297 states that for disjoint sets `A` and `B`,
  `\binom{A(x)}{2} + \binom{B(x)}{2} \le x`, and deduces `IN ≤ 1`. Because differences within
  `A` are only required to be disjoint from differences within `B` (and not distinct within `A`
  itself), `A` can have density much larger than `√x` when `B` is sparse.
- **Lean counterexamples**:
  - `Papers.arxiv_2208_11357.errata_choose_two_counterexample_finite`
    (`Papers/arxiv_2208_11357/Errata.lean`): `A = {0, 1, 2}` and `B = {0}` have disjoint
    difference sets, yet `\binom{A(2)}{2} + \binom{B(2)}{2} = 3 > 2`.
  - `Papers.arxiv_2208_11357.errata_choose_two_counterexample_infinite`
    (`Papers/arxiv_2208_11357/Errata.lean`): infinite disjoint bit-slice sets `A` (supported on
    bits `k ≢ 0 mod 3`) and `B` (supported on bits `k ≡ 0 mod 3`) satisfy
    `x < \binom{A(x)}{2} + \binom{B(x)}{2}` for all sufficiently large `x` (since `A(x)` grows on
    the order of `x^{2/3}`).
- **Impact and repaired formalization**: The stated Corollary (`IN ≤ 2 \sqrt[3]{3} \sqrt[6]{2 - SP}`)
  nevertheless holds unconditionally! In `Papers/arxiv_2208_11357/Theorem3.lean`, `theorem3_tight`
  proves the sharper bound `IN^6 / (IN^2 + 2(√(1 + IN^4 / 16) + 1)) ≤ 64(2 - SP)`, and combining
  this with the unconditional inequality `IN ≤ √2` (`Set.AreDisjointDiffSets.erdosFreudIN_le_sqrt_two`
  in `PaperLib/Combinatorics/Additive/DisjointDiffSets.lean`) yields
  `IN^2 + 2(√(1 + IN^4 / 16) + 1) ≤ 7 ≤ 9`, giving `IN^6 ≤ 576(2 - SP)` and
  `corollary_IN_le`.

### 3. Minor typographical and citation notes

These local typos in `main.tex` do not affect mathematical
validity and are normalized directly in the Lean formalization:

- Lines 255 and 264/498 cite `\cite{Erdos2}` (Erdős–Graham 1980) for `Theorem A` and
  `Theorem B`, which appear in Erdős–Freud (1984, `\cite{Erdos1}`).
- Lines 258–260 (`Theorem A`, part `1.1`) state `A(x) B(x) ≥ 2x - H(x)` for infinitely many
  `(integer)` values of `x` whenever `limsup_{x → ∞} H(x) = ∞`. Evaluating at integer `x ∈ ℕ`
  corresponds to `H` diverging along `ℕ` (`theoremA_1_1`, `theoremA_1_1_limsup`, or
  `theoremA_1_1_tendsto` for `H(x) → ∞`), whereas allowing real `x` handles arbitrary real `H`
  with `limsup_{x ∈ ℝ, x → ∞} H(x) = ∞` (`theoremA_1_1_real`).
- Line 328 refers to `u_n` for `2x_n - y_n` (while line 330 omits a closing parenthesis in
  `A(x_n) - A(z_n)`), line 342 writes `]z_n, x_n - 2y_n]` for `(x_n - 2y_n, z_n]`, line 397 writes
  `2x_n / 2^{k+1}` for `2x_n / (2^{k+1} + 1)`, line 424 writes `(1 + ε')x_n` for `(1 + ε')B(x_n)`,
  line 438 writes `B_1 + B_3 + B_3 + B_4` for `B_1 + B_2 + B_3 + B_4`, and lines 418, 424, 429,
  and 455 refer to `Theorem 2` or `Theorem 3` where `Theorem 1` is intended.

## Source & Attribution

- **Title**: *On disjoint sets*
- **Author(s)**: Jin-Hui Fang, Csaba Sándor
- **Copyright**: Copyright © 2022 Jin-Hui Fang, Csaba Sándor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.11357 (`arXiv:2208.11357`, `v1`, 2022-08-24); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the results of Jin-Hui Fang and Csaba Sándor, *"On disjoint sets"*
(`arXiv:2208.11357v1`, `main.tex`), in Lean 4 using only the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Every formalizable theorem, proposition, corollary, and explicit construction** in the compiled
  preprint (`Theorem A` including `1.1` and `1.2`, `Theorem B`, `Theorem 1`, `Theorem 2`,
  `Theorem 3`, `Corollary`, `Proposition 1`, `Proposition 2` in subsequence-amended form,
  `Proposition 3`, and the base-`k` Cantor family) is formalized and proved without custom axioms.
- **Open Problem** (`main.tex`, Section 1, lines 308–310): the paper poses as an open question
  whether there exists a positive constant `C` such that `IN ≤ C √(2 - SP)` for all disjoint sets
  `A, B ⊆ ℕ`. Because this is an open question rather than a theorem or assumption used by later
  proofs, no conditional theorems depend on it; `corollary_IN_le` proves the exponent-`1/6` bound,
  while `cantorBaseK_sp_eq` and `cantorBaseK_in_eq` verify `2 - SP = 2 / (k + 2)` and
  `IN = 1 / √k` along the base-`k` Cantor family (`k ≥ 2`).
- **Statement discrepancies**: Two statement discrepancies in `arXiv:2208.11357v1` (the need to
  pass to a subsequence in `Proposition 2` with `o(A(x_n))` / `o(B(x_n))` middle error, and the
  line-297 binomial inequality) are documented in `## Formalization Notes` with
  verified Lean counterexamples in `Papers/arxiv_2208_11357/Errata.lean`.

## Module & Declaration Map

The root umbrella `Papers/arxiv_2208_11357.lean` (`Papers.arxiv_2208_11357`) exports all paper
modules, built on the reusable foundations in
`PaperLib/Combinatorics/Additive/DisjointDiffSets.lean`:

| Source item (`main.tex`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Disjoint sets, `SP`, `IN`, counting bounds, `SP ≤ 2` | `PaperLib.Combinatorics.Additive.DisjointDiffSets` | `Set.AreDisjointDiffSets`, `Set.erdosFreudSP`, `Set.erdosFreudIN`, `Set.AreDisjointDiffSets.erdosFreudSP_le_two`, `Set.AreDisjointDiffSets.erdosFreudIN_le_sqrt_two` |
| `Theorem A`, parts `1.1` & `1.2` (lines 255–263) | `Papers.arxiv_2208_11357.TheoremA` | `theoremA_1_1`, `theoremA_1_1_limsup`, `theoremA_1_1_real`, `theoremA_1_1_tendsto`, `theoremA_1_2`, `theoremA_1_2_nat`, `theorem_A` |
| `Proposition 1` (lines 318–319) & halving limits | `Papers.arxiv_2208_11357.Preliminaries` | `missingSumCount`, `proposition1`, `tendsto_missingSumCount_div`, `infinite_left`, `infinite_right`, `tendsto_half_div_left`, `tendsto_half_div_right`, `IsQuarterFlat` |
| `Proposition 2` (lines 322–417) | `Papers.arxiv_2208_11357.Proposition2` | `proposition2_subseq`, `exists_subseq_proposition2`, `proposition2_of_left_quarter_flat`, `proposition2_of_right_quarter_flat`, `tendsto_right_realCount_div_uniform_of_left_quarter_flat` |
| `Theorem 1` (i)–(iii) & sharpness (lines 269–282, 418–458) | `Papers.arxiv_2208_11357.Theorem1` | `theorem1_i`, `theorem1_i_seq`, `theorem1_ii`, `theorem1_ii_seq`, `theorem1_iii_eventually_le`, `theorem1_iii_limsup_le`, `theorem1_iii_sharp`, `theorem1_iii_sharp_limsup` |
| `Proposition 3` & `Theorem 2` (ii) (lines 289–290, 468–496) | `Papers.arxiv_2208_11357.Proposition3` | `proposition3`, `theorem2_ii`, `theorem2_ii_basic` |
| `Theorem 2` (i), characterization, `Theorem 1` bundle, non-vacuity (lines 269–290, 460–466) | `Papers.arxiv_2208_11357.Theorem2` | `theorem2_i`, `theorem2_iff`, `theorem1`, `nonvacuity_extremal_pair` |
| `Theorem 3`, `Theorem B`, `Corollary`, base-`k` Cantor family (lines 264–265, 294–307, 500–533) | `Papers.arxiv_2208_11357.Theorem3` | `theorem3_tight`, `theorem3`, `theorem_B`, `corollary_IN_le`, `cantorBaseK_disjoint`, `cantorBaseK_sp_eq`, `cantorBaseK_in_eq` |
| Source discrepancy counterexamples (lines 297, 322–326) | `Papers.arxiv_2208_11357.Errata` | `errata_proposition2_counterexample`, `errata_choose_two_counterexample_finite`, `errata_choose_two_counterexample_infinite` |
