# Underapproximation by Egyptian Fractions (`arXiv:2202.00191`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below refer strictly to the compiled text of Melvyn B. Nathanson,
*Underapproximation by Egyptian fractions* (`arXiv:2202.00191v2`,
`main.tex`, lines 1–1625, before `\end{document}`). None of the
main theorem statements (Theorems 1–7, Corollaries 1–3, Lemma 1, Lemma 3, or the Appendix
Theorem) fail; each item concerns a local formula, display identity, or intermediate proof step.
Items 1–4 record local discrepancies whose counterexamples and amended versions are verified in
Lean 4 in [`Errata.lean`](Papers/arxiv_2202_00191/Errata.lean) under standard Lean axioms; Item 5 records a minor
proof-structure detail in Theorem 5.

### 1. Off-by-one count in Lemma 2 (`Egyptian:lemma:calculate-2`, lines 1002–1009, 1035–1042)

- **Source text (`arXiv:2202.00191`)**: For `a₁ ≥ 2` and `a₁ + 1 ≤ x₁ ≤ 2a₁ - 1`, Lemma 2 and its
  proof state that there are
  `⌈a₁ x₁ / (x₁ - a₁)⌉ - 2a₁ + 2`
  integers `x₂` satisfying `2a₁ - 1 ≤ x₂ < a₁ x₁ / (x₁ - a₁)`.
- **Note**: For any real `R > M` (here `M = 2a₁ - 1`), the integers in `[M, R)` are
  `M, M + 1, ..., ⌈R⌉ - 1`, whose count is `⌈R⌉ - M = ⌈R⌉ - (2a₁ - 1) = ⌈R⌉ - 2a₁ + 1`, rather
  than `⌈R⌉ - 2a₁ + 2`. The nonemptiness conclusion (`≥ 1`) of Lemma 2 remains true because
  `⌈R⌉ > 2a₁ - 1` gives `⌈R⌉ - 2a₁ + 1 ≥ 1`.
- **Counterexample and formalization**:
  - `erratum_lemma2_count_counterexample` (`Errata.lean`): for `a₁ = 2` and `x₁ = 3` (which
    satisfies `2 ≤ a₁` and `a₁ + 1 ≤ x₁ ≤ 2a₁ - 1`), `a₁ x₁ / (x₁ - a₁) = 6` and `2a₁ - 1 = 3`, so
    the integer range is `Finset.Ico 3 6 = {3, 4, 5}` of cardinality `3`, whereas
    `Nat.ceil 6 - 2 * 2 + 2 = 4 ≠ 3`.
  - `erratum_lemma2_count_repaired_universal` (`Errata.lean`, wrapping `twoTerm_x2_card` in
    `TwoTerm.lean`): proves for all `a₁ ≥ 2` and `a₁ + 1 ≤ x₁ ≤ 2a₁ - 1` that the cardinality is
    `Nat.ceil R - 2 * a₁ + 1 ≥ 1` and strictly unequal to `Nat.ceil R - 2 * a₁ + 2`.

### 2. Strict inequality in the final induction step of Theorem 3 (`Egyptian:theorem:BestUnderapproximation`, lines 630–645, 656–659)

- **Source text (`arXiv:2202.00191`)**: In the inductive proof of Theorem 3 for `n ≥ 2` and
  `k ∈ {1, ..., n - 1}`, after choosing `c^{(y)} ∈ U_n^{(y)}(θ)` for each `y ∈ Y(k, n)`, the
  proof replaces the branch condition by `x_{k+1} < (n - k) c_{k+1}^{(y)}` (lines 634, 638, 644)
  and concludes at `k = n` that `U_n^{(n)}(θ) = { x ∈ U_n(θ) : x_i < x_i^* for i = 1, ..., n }`
  is nonempty and attains `u_n(θ)` (lines 656–661).
- **Note**: Because `sum_inv_le_of_prefix_eq` gives `∑ 1/x_i ≤ ∑ 1/c_i^{(y)}` for
  `x_{k+1} ≥ (n - k) c_{k+1}^{(y)}`, excluding `x_{k+1} ≥ (n - k) c_{k+1}^{(y)}` excludes `c^{(y)}`
  itself when `k = n - 1` (since `n - k = 1`). When `c^{(y)}` happens to minimize `c_n^{(y)}` on
  its branch, the strictly bounded branch and `U_n^{(n)}(θ)` become empty.
- **Counterexample and formalization**:
  - `erratum_thm3_strict_bound_counterexample` (`Errata.lean`): for `n = 2` and `θ = 1 ∈ (0, 1]`,
    taking valid choices `c₁ = ![2, 3]`, `c₂ = ![2, 3]`, and `c₃ = ![3, 3]` in `underapproxSet 2 1`
    gives `x₁^* = 4`, `x₂^* = 3`, empty strict branches on both `x₀ = 2` and `x₀ = 3`,
    `{x ∈ underapproxSet 2 1 | x 0 < 4 ∧ x 1 < 3} = ∅`, and a mismatch between the branch `sSup`
    values (`0 ≠ 5 / 6`).
  - `erratum_thm3_repaired_attainment` (`Errata.lean`) and `exists_bestUnderapproxSeq`
    (`BestUnderapprox.lean`): replacing `< (n - k) c_{k+1}^{(y)}` by `≤ (n - k) c_{k+1}^{(y)}`
    (equivalently `< (n - k) c_{k+1}^{(y)} + 1`) keeps `c^{(y)}` inside every branch and proves
    Theorem 3 cleanly.

### 3. Intermediate strict inequality in the Appendix induction step (`Egyptian:appendix`, lines 1504–1509)

- **Source text (`arXiv:2202.00191`)**: In the proof of the Appendix Theorem for `n ≥ 2`, after
  defining `t = min (u_{ℓ-1} / v_{ℓ-1}, v_ℓ / u_ℓ)` and `(u'_i)` so that either `v_{ℓ-1} = u'_{ℓ-1}`
  or `v_ℓ = u'_ℓ`, the proof invokes the `(n - 1)`-term induction hypothesis to conclude
  `∑_{i=1}^n v_i < ∑_{i=1}^n u'_i` (lines 1506–1509).
- **Note**: The `(n - 1)`-term induction hypothesis requires the reduced sequences to be
  distinct. When `n = 2` (or more generally when `u'` matches `v` in every remaining coordinate),
  `u' = v` holds identically, so `∑ v_i = ∑ u'_i` and the strict inequality `∑ v_i < ∑ u'_i`
  does not hold. The conclusion `∑ v_i < ∑ u_i` still follows because `∑ v_i ≤ ∑ u'_i < ∑ u_i`.
- **Counterexample and formalization**:
  - `erratum_appendix_intermediate_strict_counterexample` (`Errata.lean`): takes `n = 2`,
    `u = ![4, 1]`, `v = ![2, 2]` (satisfying `Antitone u`, `Antitone v`, positivity, `u ≠ v`, and
    all prefix-product bounds), computes `t = 2` and `u' = ![2, 2] = v`, proves
    `¬ (∑ i, v i < ∑ i, u' i)`, and confirms `∑ i, v i ≤ ∑ i, u' i < ∑ i, u i` and
    `∑ i, v i < ∑ i, u i` via `sum_lt_sum_of_antitone_prefixProd_le` (`Muirhead.lean`).

### 4. Harmonic-interval right-endpoint display typo (Section 6, lines 888–889)

- **Source text (`arXiv:2202.00191`)**: When writing `I(a₁)` as a union of `J(a₁, a₂)` for
  `a₂ ≥ a₁^2 - a₁ + 1`, lines 888–889 state the interval identity
  `(1 / a₁ + 1 / (a₁^2 - a₁ + 1), 1 / a₁ + 1 / (a₁^2 - a₁)] = (1 / a₁ + 1 / (a₁^2 - a₁ + 1), 1 / a₁ + 1 / (a₁ - 1)]`.
- **Note**: As already noted in line 866 (`1 / (a₁ - 1) = 1 / a₁ + 1 / (a₁^2 - a₁)`), the
  right endpoint on the right-hand side carries an extra `1 / a₁ +` and should be `1 / (a₁ - 1)`.
- **Counterexample and formalization**:
  - `erratum_sec6_interval_endpoint_counterexample` (`Errata.lean`): at `a₁ = 2`, `3 / 2` belongs
    to `(1 / 2 + 1 / 3, 1 / 2 + 1 / (2 - 1)]` but not to `(1 / 2 + 1 / 3, 1 / 2 + 1 / (2^2 - 2)]`.
  - `erratum_sec6_interval_endpoint_repaired` (`Errata.lean`, via `harmonicInterval_eq_add_inv` in
    `TwoTerm.lean`): proves `1 / a₁ + 1 / (a₁^2 - a₁) = 1 / (a₁ - 1)` and the corrected interval
    equality for all `a₁ ≥ 2`.

### 5. Handling `m = 0` in the inductive step of Theorem 5 (`Egyptian:theorem:pq-greedy`, lines 776–787)

- **Source text (`arXiv:2202.00191`)**: In the inductive proof of Theorem 5 for `n ≥ 2`, after
  choosing the largest `m ≤ n - 1` with `∏_{i=m+1}^n a_i ≤ ∏_{i=m+1}^n x_i` and applying
  Theorem 4 on `{m + 1, ..., n}` when the tails differ, line 776 states `1 ≤ m ≤ n - 1` and
  subsequently invokes the induction hypothesis on the `m`-term prefix `{1, ..., m}`.
- **Note**: Because `∏_{i=1}^n a_i ≤ ∏_{i=1}^n x_i`, the maximal index `m` lies in
  `{0, ..., n - 1}`. In the contradiction branch (where the tails differ), `m = 0` is ruled out
  directly because Theorem 4 on the full `n`-term sequences yields `∑ 1/x_i < ∑ 1/a_i`,
  contradicting `∑ 1/a_i ≤ ∑ 1/x_i`. Once equality on `{m + 1, ..., n}` is established, the case
  `m = 0` already gives `x_i = a_i` for all `i = 1, ..., n` without invoking the induction
  hypothesis on a nonempty prefix.
- **Formalization**: `pq_greedy_unique_best` (`GreedyBest.lean`) splits explicitly on `m = 0`
  versus `0 < m` in both steps.

## Source & Attribution

- **Title**: *Underapproximation by Egyptian fractions*
- **Author(s)**: Melvyn B. Nathanson
- **Copyright**: Copyright © 2022 Melvyn B. Nathanson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.00191 (`arXiv:2202.00191v2`, 2022-02-03); DOI: https://doi.org/10.1016/j.jnt.2022.07.005; Journal of Number Theory 242 (2023), 208–234
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all definitions, lemmas, theorems, corollaries, worked examples, and the
Appendix proof in the compiled source `main.tex` (lines 1–1625,
up to `\end{document}` of `arXiv:2202.00191`), strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external axiomatized theorems:

- **Formalized in full (Sections 1–7, Appendix, and Section 8 Problem 1 remarks)**:
  - All Egyptian and greedy underapproximation definitions, `G(θ) = ⌊1 / θ⌋ + 1`, convergence,
    Theorems 1–7, Corollaries 1–3, Lemmas 1–3, the Appendix majorization theorem, and the `a₁ = 5`,
    `(2, 30)`, `(3, 17)`, `(2, 3, 7, 43)`, and `(1, 7)` vs `(2, 4)` examples.
  - Four local discrepancies in the compiled text (Lemma 2's cardinality off-by-one, Theorem 3's
    final strict bound at `k = n - 1`, the Appendix intermediate strict inequality when `u' = v`,
    and the Section 6 harmonic-interval right-endpoint typo) are amended in the main proofs and
    documented with compiling counterexamples in [`Errata.lean`](Papers/arxiv_2202_00191/Errata.lean) and
    `## Formalization Notes`.
- **Explicitly not formalized**:
  - The open conjectures in Section 8 (Open Problems 1–5) remain open research problems in the
    paper and are not proved (the Problem 1 remarks on `p ∣ q + 1` and non-best greedy examples
    are formalized in `GreedyBest.lean`).
  - Uncompiled material after `\end{document}` in `main.tex` is
    outside the compiled paper.

All indexing uses 0-based Lean tuples `Fin n → ℕ` and sequences `ℕ → ℕ` (so the paper's $a_1$
corresponds to index `0`, and $a_k$ to index `k - 1`), placed strictly inside
`namespace Papers.arxiv_2202_00191`. Canonical shared predicates `Nat.IsSylvesterEgyptian`
(`PaperLib.NumberTheory.Diophantine.SylvesterEgyptian`) and `TauCeti.WeaklySubmajorizedBy`
(`PaperLib.Analysis.Convex.StrictMajorization`) are connected directly to Sylvester's sequence
and the Appendix majorization inequality.

## Module Map

| Module | Paper Section(s) | Main Declarations |
|:--- |:--- |:--- |
| [`../arxiv_2202_00191.lean`](Papers/arxiv_2202_00191/) | Root export | Re-exports all seven modules |
| [`Greedy.lean`](Papers/arxiv_2202_00191/Greedy.lean) | Sections 1–2 (Thms. 1–2, Cors. 1–3) | `IsEgyptianSeq`, `IsUnderapproxSeq`, `greedyDenom`, `greedySeq`, `sylvesterSeq`, `pq_greedySeq_*`, `greedy_criterion`, `converse_greedy_infinite` |
| [`Muirhead.lean`](Papers/arxiv_2202_00191/Muirhead.lean) | Appendix & Section 4 (Thm. 4) | `sum_lt_sum_of_antitone_prefixProd_le`, `muirhead_inv_sum_lt`, `exists_monotone_prefixProd_lt_sum_gt` |
| [`BestUnderapprox.lean`](Papers/arxiv_2202_00191/BestUnderapprox.lean) | Section 3 (Thm. 3) | `underapproxSet`, `bestUnderapprox`, `IsBestUnderapproxSeq`, `IsUniqueBestUnderapproxSeq`, `exists_bestUnderapproxSeq`, `bestUnderapprox_lt`, `bestUnderapprox_isRat` |
| [`GreedyBest.lean`](Papers/arxiv_2202_00191/GreedyBest.lean) | Sections 4–5 & Sec. 8 Problem 1 (Thm. 5) | `pq_greedy_unique_best`, `isUniqueBestUnderapproxSeq_one_sylvester`, `two_thirty_greedy_and_nonunique`, `three_seventeen_not_best_and_four_seven_best` |
| [`TwoTerm.lean`](Papers/arxiv_2202_00191/TwoTerm.lean) | Section 6 (Lems. 1–3, `a₁ = 5`) | `harmonicInterval`, `harmonicSubinterval`, `twoTerm_candidate_bounds`, `twoTermCandidateSet`, `twoTerm_x2_card`, `twoTermCandidateA2`, `five_examples` |
| [`SmallFirstTerm.lean`](Papers/arxiv_2202_00191/SmallFirstTerm.lean) | Section 7 (Thms. 6–7) | `best_twoTerm_a1_eq_two_greedy`, `best_twoTerm_a1_eq_two_J6`/`J12`/`J30`, `unique_best_twoTerm_a1_eq_two_of_not_mem`, `best_twoTerm_a1_eq_three_greedy_iff`, `best_twoTerm_a1_eq_three_nonunique_iff`, `best_twoTerm_a1_eq_three_exceptional_four_five`/`four_seven` |
| [`Errata.lean`](Papers/arxiv_2202_00191/Errata.lean) | Formalization notes | Counterexamples and amended statements for Items 1–4 in `## Formalization Notes` |

## Verification

Build the full formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with:

```bash
lake build
```
