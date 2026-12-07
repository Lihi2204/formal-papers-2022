# Formalization of *On the Paley graph of a quadratic character* (`arXiv:2212.02005v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Paley graph of a quadratic character*
- **Author(s)**: Ján Mináč, Lyle Muller, Tung T. Nguyen, Nguyễn Duy Tân
- **Copyright**: Copyright © 2022 Ján Mináč, Lyle Muller, Tung T. Nguyen, Nguyễn Duy Tân (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.02005 (`arXiv:2212.02005v2`, source file `paley_graph_v2.tex`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of Sections 2–5 of Ján Mináč, Lyle Muller, Tung T. Nguyen, and Nguyễn Duy Tân, *On the Paley graph of a quadratic character* (`arXiv:2212.02005v2`). Every formalizable definition, proposition, lemma, theorem, corollary, and mathematical remark from the compiled preprint is formalized without `sorry` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

Two minor boundary-case discrepancies in the compiled source preprint (Lemma 4.2 at $\Delta = 8$ and Corollary 5.4 at $\Delta = 5$) are explicitly witnessed by Lean counterexamples and proved in sharp amended form; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section | Main Formalized Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2212_02005.lean`](Papers/arxiv_2212_02005/) | Public umbrella | Re-exports all five section modules below |
| [`PaleyGraph.lean`](Papers/arxiv_2212_02005/PaleyGraph.lean) | Section 2: Quadratic characters & generalized Paley graphs | `existsUnique_squarefree_of_isPrimitive_of_isQuadratic` (Theorem 2.2), `paleyDigraph` / `paleyGraph` (Definition 2.3), `paleyGraph_eq_circulantGraph`, `isRegularOfDegree_paleyGraph` (Proposition 2.5), `paleyGraph_iso_cycleGraph_iff` (Corollary 2.6), concrete graphs $P_{12}$, $P_{21}$, $P_{-3}$ (Example 2.4) |
| [`Spectrum.lean`](Papers/arxiv_2212_02005/Spectrum.lean) | Section 3: The spectrum of $P_\Delta$ | `charpoly_rowCirculant_complex` / `roots_charpoly_rowCirculant_complex`, `sum_pow_units_isPrimitiveRoot` / `sum_pow_Icc_coprime_isPrimitiveRoot` (Lemma 3.2), `sum_kroneckerSym_pow_of_not_isPrimitiveRoot` / `sum_kroneckerSym_pow_exp_div` (Lemma 3.4), `roots_charpoly_adjMatrix_paleyDigraph_complex` / `spectrumMultiset_paleyGraph` (Theorem 3.5), `paleyGraph_connected`, `paleyGraph_isBipartite_iff_even` / `paleyGraph_colorable_two_iff_even` (Corollary 3.6) |
| [`Ramanujan.lean`](Papers/arxiv_2212_02005/Ramanujan.lean) | Section 4: Ramanujan Paley graphs | `isRamanujanGraph_paleyGraph_iff` / `isRamanujan_paleyGraph_iff_sq_le` (Definition 4.1), `isRamanujan_paleyGraph_of_prime`, `isRamanujan_paleyGraph_iff_of_not_prime_of_ne_eight` (amended Lemma 4.2), `isRamanujanGraph_paleyGraph_eight` ($\Delta = 8$ boundary witness), `IsRamanujanPaleyDiscriminant` / `isRamanujanGraph_paleyGraph_iff_classification` (Theorem 4.3), single-prime infinite families `infinite_ramanujan_paleyGraph_*` / `infinite_isRamanujanGraph_paleyGraph`, witnesses for all 7 families and non-Ramanujan $P_{120}$ |
| [`RamanujanFamilies.lean`](Papers/arxiv_2212_02005/RamanujanFamilies.lean) | Section 4, Remark 4.4: Infinite two-prime families | `infinite_prime_pairs_family4` / `infinite_ramanujan_paleyGraph_family4` (Family 4), `infinite_prime_pairs_family5` / `infinite_ramanujan_paleyGraph_family5` (Family 5), `infinite_prime_pairs_family7` / `infinite_ramanujan_paleyGraph_family7` (Family 7) |
| [`Cheeger.lean`](Papers/arxiv_2212_02005/Cheeger.lean) | Section 5: Cheeger number of generalized Paley graphs | Canonical `SimpleGraph.edgeIsoperimetric` bridges (`outCutArcCount_toDigraph_eq_edgeCutCount`, `edgeIsoperimetric_eq_of_isRegularOfDegree`), `halfIntervalVertices` / `edgeCutCount_halfIntervalVertices` (Proposition 5.1), `edgeIsoperimetric_paleyGraph_le_sum`, `cheegerAlphaBound` / `edgeIsoperimetric_paleyGraph_le_alpha` (Theorem 5.2), `cheegerAlphaBound_of_even` / `cheegerAlphaBound_of_odd` (Remark 5.3), `cheegerAlphaBound_le_totient_div_four` & `cheegerAlphaBound_lt_totient_div_four` (amended Corollary 5.4), `cheegerAlphaBound_five` / `cheegerAlphaBound_five_eq_totient_div_four` / `not_cheegerAlphaBound_lt_totient_div_four_five` ($\Delta = 5$ counterexample witnesses), `edgeIsoperimetric_cycleGraph` & `edgeIsoperimetric_paleyGraph_eq_alpha_of_mem_five_eight_twelve` (Remark 5.5) |

## Formalization Notes

The items below record mathematical boundary-case discrepancies in the compiled source `paley_graph_v2.tex` (`arXiv:2212.02005v2`), together with Lean 4 counterexample witnesses on genuine fundamental discriminants and sharp amended theorems.

### 1. Missing $D \neq 8$ hypothesis in Lemma 4.2

- **Source location**: `paley_graph_v2.tex`, Section 4, Lemma 4.2 (lines 466–479).
- **Note**: Lemma 4.2 states that whenever $D = |\Delta|$ is not a prime number, $P_\Delta$ is a Ramanujan graph if and only if
  $$\frac{\varphi(D)}{(p-1)^2} + \frac{16}{\varphi(D)} \leq 8$$
  where $p$ is the smallest odd prime divisor of $D$ (together with the lower bound on $\varphi(D)/D$). However, $\Delta = D = 8$ is a composite positive fundamental discriminant (`8` is not prime), yet $8 = 2^3$ has no odd prime divisor at all, and $P_8 \cong C_8$ is a $2$-regular Ramanujan graph. (In the proof of Theorem 4.3 on line 520, the authors explicitly separate the case $D = 8$ before applying Lemma 4.2.)
- **Lean counterexample & adjusted formulation** (in [`Ramanujan.lean`](Papers/arxiv_2212_02005/Ramanujan.lean)):
  - Counterexample witnesses at $\Delta = 8$: `isFundamentalDiscr_eight_ramanujan`, `not_prime_eight`, `no_odd_prime_dvd_eight`, and `isRamanujanGraph_paleyGraph_eight`.
  - Sharp repaired equivalence for all positive fundamental discriminants $1 < \Delta$ with $\neg D.\mathrm{Prime}$ and $D \neq 8$: `isRamanujan_paleyGraph_iff_of_not_prime_of_ne_eight`.

### 2. Boundary equality at $\Delta = 5$ in Corollary 5.4

- **Source location**: `paley_graph_v2.tex`, Section 5, Corollary 5.4 (lines 758–763).
- **Note**: Corollary 5.4 asserts the strict inequality $\alpha < \frac{\varphi(D)}{4}$ for all positive fundamental discriminants $\Delta > 1$, and line 763 states that this holds for $D = 5$. At $\Delta = D = 5$, $\lfloor D/2 \rfloor = 2$, $\varphi(5) = 4$, and the unique quadratic residue in $\{1, 2\}$ is $\alpha_1 = 1$, so
  $$\alpha = \frac{2 \sum_{\alpha_i \leq 2} \alpha_i}{\lfloor 5/2 \rfloor} = \frac{2 \cdot 1}{2} = 1 = \frac{\varphi(5)}{4},$$
  giving equality rather than strict inequality (consistent with Remark 5.5 on line 796, which records $\alpha = \frac{4}{D-1} = 1$ at $D = 5$). Strict inequality $\alpha < \frac{\varphi(D)}{4}$ holds for every positive fundamental discriminant $\Delta > 5$ (including $\Delta = 8, 12, 13$ and all $\Delta \geq 17$).
- **Lean counterexample & adjusted formulation** (in [`Cheeger.lean`](Papers/arxiv_2212_02005/Cheeger.lean)):
  - Counterexample witnesses at $\Delta = 5$: `cheegerAlphaBound_five` (`cheegerAlphaBound 5 ... = 1`), `cheegerAlphaBound_five_eq_totient_div_four` (`cheegerAlphaBound 5 ... = φ(5) / 4`), and `not_cheegerAlphaBound_lt_totient_div_four_five` (`¬ cheegerAlphaBound 5 ... < φ(5) / 4`).
  - Sharp amended bounds: non-strict inequality `cheegerAlphaBound_le_totient_div_four` for all $1 < \Delta$, and strict inequality `cheegerAlphaBound_lt_totient_div_four` for all $5 < \Delta$.
