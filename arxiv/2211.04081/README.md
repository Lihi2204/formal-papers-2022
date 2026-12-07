# A Note on Distinct Differences in $t$-Intersecting Families

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors:** Jagannath Bhanja and Sayan Goswami
- **Publication:** *Graphs and Combinatorics* **40** (2024), Paper No. 58, DOI: `10.1007/s00373-024-02799-0`
- **Formalized arXiv version:** `arXiv:2211.04081v1` (`main.tex`)
- **Lean umbrella module:** `Papers.arxiv_2211_04081` (`Papers/arxiv_2211_04081.lean`)

## Source & Attribution

- **Title**: *A note on distinct differences in $t$-intersecting families*
- **Author(s)**: Jagannath Bhanja, Sayan Goswami
- **Copyright**: Copyright © 2022 Jagannath Bhanja, Sayan Goswami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.04081 (`arXiv:2211.04081v1`); arXiv math.CO (2022); published in *Graphs and Combinatorics* **40** (2024), Paper No. 58, DOI `10.1007/s00373-024-02799-0`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes `arXiv:2211.04081v1` inside `namespace Papers.arxiv_2211_04081` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms, megatheorems, or conditional conjecture assumptions.

For a family $\mathcal{F} \subseteq \binom{[n]}{k}$ of $k$-element subsets of $[n]$, let $\mathcal{D}(\mathcal{F}) = \{F \setminus G : F, G \in \mathcal{F}\}$ (`ℱ \\ ℱ`) denote its family of setwise differences, partitioned into cardinality slices $\mathcal{D}^{(\ell)}(\mathcal{F}) = \mathcal{D}(\mathcal{F}) \cap \binom{[n]}{\ell}$ (`(ℱ \\ ℱ) # ℓ`). Extending Frankl's $t = 1$ bound, Bhanja and Goswami prove that whenever $\mathcal{F} \subseteq \binom{[n]}{k}$ is $t$-intersecting and
$$n \ge (k - t)(k + t + 3)\left\lfloor \left(\frac{k + t + 3}{k + t + 1}\right)^{t - 1} \right\rfloor,$$
the number of distinct setwise differences satisfies
$$|\mathcal{D}(\mathcal{F})| \le \sum_{\ell = 0}^{k - t} \binom{n - t}{\ell}.$$

All definitions, background theorems (Wilson's $t$-intersecting Erdős–Ko–Rado theorem and the Marica–Schönheim theorem), preliminary reductions, slice bounds, and main theorems in Sections 1–3 of `arXiv:2211.04081v1` are formalized, together with attainment witnesses and formalization notes in [Formalization Notes](#formalization-notes) addressing three auxiliary slice-inequality discrepancies in Sections 2 and 3.

## Module Layout and Source Mapping

| Source section / label (`arXiv:2211.04081v1`) | Lean module | Key declarations (`Papers.arxiv_2211_04081.*`) |
| :--- | :--- | :--- |
| Section 1, Theorem 1 | `Papers/arxiv_2211_04081/DifferenceSlices.lean` | `exists_threshold_card_le_choose_sub`, `card_le_choose_sub_of_sized_isTIntersecting_fin`, `forall_fin_card_le_choose_sub_iff` |
| Section 1, Theorem 2 | `Papers/arxiv_2211_04081/DifferenceSlices.lean` | `empty_mem_diffs_self_iff`, `card_le_card_diffs_fin` |
| Section 1, Theorem 3 | `Papers/arxiv_2211_04081/DistinctDifferences.lean` | `card_diffs_le_sum_choose_pred_of_sized_intersecting`, `card_diffs_le_sum_choose_sub_one_of_sized_intersecting` |
| Section 1, Theorem 4 | `Papers/arxiv_2211_04081/DistinctDifferences.lean` | `card_diffs_le_sum_choose_of_sized_isTIntersecting`, `card_diffs_le_sum_choose_of_sized_isTIntersecting_int_floor`, `card_diffs_le_sum_choose_of_distinctDiffThreshold_le`, `exists_sized_isTIntersecting_card_diffs_eq_sum_choose`, `exists_nontrivial_isTIntersecting_witness_main_theorem` |
| Section 2, difference slices & Eq. (2) | `Papers/arxiv_2211_04081/DifferenceSlices.lean` | `mem_diffs_slice_iff`, `card_diffs_eq_sum_slice_fin`, `card_diffs_eq_sum_slice_of_sized_isTIntersecting`, `card_diffs_slice_zero_le`, `card_diffs_slice_le_choose` |
| Section 2, Lemma 1 | `Papers/arxiv_2211_04081/DifferenceSlices.lean` | `isTriviallyTIntersecting_of_le_setMatchingNum_diffs_slice`, `isTriviallyTIntersecting_of_pairwiseDisjoint_diffs_slice`, `exists_pairwiseDisjoint_diffs_slice_witness` |
| Section 2, $t$-stars & Corollary 1 | `Papers/arxiv_2211_04081/DifferenceSlices.lean` | `card_diffs_le_sum_choose_of_isTriviallyTIntersecting`, `card_diffs_trivialIntersectingStar_eq_sum_choose_iff`, `exists_trivialIntersectingStar_card_diffs_lt_sum_choose`, `forall_card_diffs_le_sum_choose_iff`, `forall_card_diffs_le_sum_choose_iff_not_isTriviallyTIntersecting` |
| Section 3, uniform block matchings & threshold floors | `Papers/arxiv_2211_04081/BlockMatching.lean` | `finBlockArc`, `finBlockMatching`, `mul_card_le_mul_choose_of_sized_setMatchingNum_le`, `distinctDiffThreshold`, `natFloor_div_pow_eq_div_pow`, `distinctDiffThreshold_le_iff_int_floor_le` |
| Section 3, Eq. (4) & binomial tail helpers | `Papers/arxiv_2211_04081/BinomialTailBounds.lean` | `sum_choose_sub_le_mul_choose`, `mul_choose_sub_lt_choose`, `sum_choose_sub_lt_inv_mul_choose_real` |
| Section 3, arithmetic slice-combination bounds | `Papers/arxiv_2211_04081/SliceArithmetic.lean` | `mul_lt_mul_choose_sub_of_mul_le`, `add_sum_choose_le_sum_choose_sub_of_mul_le` |
| Section 3, Eqs. (1) & (3) | `Papers/arxiv_2211_04081/DistinctDifferences.lean` | `mul_card_diffs_slice_lt_mul_choose_sub_of_not_isTriviallyTIntersecting`, `card_diffs_slice_lt_one_sub_inv_mul_choose_real`, `exists_counterexample_top_slice_bound_of_setMatchingNum_lt`, `card_diffs_slice_le_choose_pred_add`, `card_diffs_slice_one_akFirstFamily`, `exists_counterexample_lower_slice_bound` |

## Formalization Notes

**Paper:** Jagannath Bhanja and Sayan Goswami, *A note on distinct differences in $t$-intersecting families*, *Graphs and Combinatorics* **40** (2024), Paper No. 58 (`arXiv:2211.04081v1`, `main.tex`).

All main theorems, lemmas, and corollaries of `arXiv:2211.04081v1` (Theorems 1–4, Lemma 1, and Corollary 1) hold as stated. Below we record three statement discrepancies in auxiliary remarks and intermediate slice inequalities in Sections 2 and 3 of `arXiv:2211.04081v1`, together with compiling Lean counterexamples under standard Lean axioms satisfying the paper's standing assumptions and the corresponding repaired statements.

---

### 1. Full $t$-Star Difference Bound and Equality Criterion (Section 2, lines 137–138)

- **Source location (`arXiv:2211.04081v1`):** `main.tex`, Section 2, lines 137–138 (paragraph preceding Corollary 1, ):
  > *"If $\mathcal{F} \subset \binom{[n]}{k}$ is a $t$-star with $X \subset F$ for all $F \in \mathcal{F}$, then $\mathcal{D}^{(\ell)}(\mathcal{F}) \subset \binom{[n]\setminus X}{\ell}$ for all $0 \leq \ell \leq k-t$. Thus, for $t$-stars $|\mathcal{D}(\mathcal{F})| \leq \sum_{\ell=0}^{k-t} |\mathcal{D}^{(\ell)}(\mathcal{F})|$. The equality holds when $\mathcal{F}$ is the full $t$-star."*

- **Discrepancy:**
  1. In the displayed inequality, the summand $|\mathcal{D}^{(\ell)}(\mathcal{F})|$ is a typographical slip for $\binom{n - t}{\ell}$ (since $|\mathcal{D}(\mathcal{F})| = \sum_{\ell=0}^{k-t} |\mathcal{D}^{(\ell)}(\mathcal{F})|$ already holds with equality for every $k$-uniform $t$-intersecting family).
  2. Under the paper's standing assumptions ($t \ge 1$ and $0 \le k \le n$, Section 1, lines 73–75), the full $t$-star $\mathcal{F} = \{F \in \binom{[n]}{k} : X \subseteq F\}$ (`#X = t`) attains $|\mathcal{D}(\mathcal{F})| = \sum_{\ell=0}^{k-t} \binom{n - t}{\ell}$ if and only if $2k - t \le n$. When $t < k \le n < 2k - t$, no two $(k - t)$-subsets of $[n] \setminus X$ are disjoint, so $\mathcal{D}^{(k-t)}(\mathcal{F}) = \emptyset$ and $|\mathcal{D}(\mathcal{F})| < \sum_{\ell=0}^{k-t} \binom{n - t}{\ell}$. (In the regime of Theorem 4 with $t < k$ and $n \ge f(k, t)$, the inequality $2k - t \le n$ automatically holds.)

- **Counterexample (`Papers/arxiv_2211_04081/DifferenceSlices.lean`):**
  `Papers.arxiv_2211_04081.exists_trivialIntersectingStar_card_diffs_lt_sum_choose` exhibits the full $1$-star `trivialIntersectingStar {0} 3` on `Fin 4` at $(n, k, t) = (4, 3, 1)$ ($1 \le t$, $0 \le k \le n$, $2k - t = 5 > 4$), for which $|\mathcal{D}(\mathcal{F})| = 4 < 7 = \sum_{\ell=0}^{2} \binom{3}{\ell}$.

- **Repaired statements (`Papers/arxiv_2211_04081/DifferenceSlices.lean`):**
  - `Papers.arxiv_2211_04081.card_diffs_le_sum_choose_of_isTriviallyTIntersecting`: every $k$-uniform $t$-star $\mathcal{F}$ satisfies $|\mathcal{D}(\mathcal{F})| \le \sum_{\ell=0}^{k-t} \binom{n - t}{\ell}$.
  - `Papers.arxiv_2211_04081.card_diffs_trivialIntersectingStar_eq_sum_choose_iff`: for $\#X = t$ and $t \le k \le n$, the full $t$-star `trivialIntersectingStar X k` attains equality if and only if $2k - t \le n$.

---

### 2. Top Difference-Slice Estimate in Equation (1) (Section 3, lines 151–167, )

- **Source location (`arXiv:2211.04081v1`):** `main.tex`, Section 3, lines 151–167. Assuming via Corollary 1 only that $\mathcal{D}^{(k-t)}(\mathcal{F})$ does not contain $k + t + 2$ pairwise disjoint members and $n \ge f(k, t) = (k - t)(k + t + 3) \lfloor (\frac{k + t + 3}{k + t + 1})^{t - 1} \rfloor$, the proof passes from
  $$(k + t + 3)\left\lfloor \left(\frac{k + t + 3}{k + t + 1}\right)^{t - 1} \right\rfloor \frac{|\mathcal{D}^{(k-t)}(\mathcal{F})|}{\binom{n}{k - t}} \le k + t + 1$$
  to $|\mathcal{D}^{(k-t)}(\mathcal{F})| \le (\frac{k + t + 1}{k + t + 3})^t \binom{n}{k - t}$ and asserts $\frac{f(k,t)}{f(k,t) - k + 1} \le \frac{k + t + 2}{k + t + 1}$ to conclude Equation (1):
  $$|\mathcal{D}^{(k-t)}(\mathcal{F})| < \left(1 - \frac{1}{k + t + 3}\right) \binom{n - t}{k - t}.$$

- **Discrepancy:**
  First, $\lfloor x \rfloor \le x$ reverses direction upon dividing by $\lfloor (\frac{k + t + 3}{k + t + 1})^{t - 1} \rfloor$ when the ratio is non-integral, and at $(k, t) = (3, 2)$ one has $f(3, 2) = 8$ so $\frac{f(3,2)}{f(3,2) - 2} = \frac{4}{3} > \frac{7}{6} = \frac{k + t + 2}{k + t + 1}$. Second, assuming only $\nu(\mathcal{D}^{(k-t)}(\mathcal{F})) < k + t + 2$ does not exclude full $t$-stars when $\binom{n - t}{k - t} < k + t + 2$: at $(n, k, t) = (8, 3, 2)$, the full $2$-star on `Fin 8` satisfies $n = 8 \ge f(3, 2) = 8$ and $\nu(\mathcal{D}^{(1)}(\mathcal{F})) = 6 < 7 = k + t + 2$, yet $|\mathcal{D}^{(1)}(\mathcal{F})| = 6 > \frac{21}{4} = (1 - \frac{1}{8}) \binom{6}{1}$.

  Because all $t$-stars already satisfy Theorem 4 directly (`Papers.arxiv_2211_04081.card_diffs_le_sum_choose_of_isTriviallyTIntersecting`), reducing instead to non-$t$-star families and strengthening Lemma 1's pairwise-disjoint threshold from $k + t + 2$ to $k + 3$ (`Papers.arxiv_2211_04081.isTriviallyTIntersecting_of_le_setMatchingNum_diffs_slice`, giving $\nu(\mathcal{D}^{(k-t)}(\mathcal{F})) \le k + 2$) establishes Equation (1) cleanly for all $1 \le t < k$ and $n \ge f(k, t)$.

- **Counterexample (`Papers/arxiv_2211_04081/DistinctDifferences.lean`):**
  `Papers.arxiv_2211_04081.exists_counterexample_top_slice_bound_of_setMatchingNum_lt` exhibits `trivialIntersectingStar {0, 1} 3` on `Fin 8` at $(n, k, t) = (8, 3, 2)$, satisfying `Sized 3`, `IsTIntersecting 2`, `distinctDiffThreshold 3 2 ≤ 8`, and `setMatchingNum ((ℱ \\ ℱ) # 1) < 7`, while `(1 - 1 / 8 : ℝ) * (8 - 2).choose 1 < #((ℱ \\ ℱ) # 1)`.

- **Repaired statements (`Papers/arxiv_2211_04081/DistinctDifferences.lean`):**
  `Papers.arxiv_2211_04081.mul_card_diffs_slice_lt_mul_choose_sub_of_not_isTriviallyTIntersecting` and `Papers.arxiv_2211_04081.card_diffs_slice_lt_one_sub_inv_mul_choose_real` prove Equation (1) for every non-$t$-star $k$-uniform $t$-intersecting family on `Fin n` with $1 \le t < k$ and $n \ge f(k, t)$.

---

### 3. Lower Difference-Slice Estimate in Equation (3) (Section 3, lines 174–178, )

- **Source location (`arXiv:2211.04081v1`):** `main.tex`, Section 3, lines 174–178:
  > *"For all other values of $\ell = 0, 1, \ldots, k - t - 1$, as $\mathcal{F} \subset \binom{[n]}{k}$ is $t$-intersecting, we have ... $|\mathcal{D}^{(\ell)}(\mathcal{F})| \le \binom{n - t + 1}{\ell} = \binom{n - t}{\ell} + \binom{n - t}{\ell - 1}$ for $\ell = 1, \ldots, k - t - 1$."*

- **Discrepancy:**
  At $t = 1$, $\binom{n - t + 1}{\ell} = \binom{n}{\ell}$ is the universal bound $\mathcal{D}^{(\ell)}(\mathcal{F}) \subseteq \binom{[n]}{\ell}$. For $t \ge 2$ and $1 \le \ell \le k - t - 1$, however, a non-$t$-star $k$-uniform $t$-intersecting family can realize every $\ell$-subset of $[n]$ as a setwise difference, giving $|\mathcal{D}^{(\ell)}(\mathcal{F})| = \binom{n}{\ell} > \binom{n - t + 1}{\ell}$.

- **Counterexample (`Papers/arxiv_2211_04081/DistinctDifferences.lean`):**
  `Papers.arxiv_2211_04081.exists_counterexample_lower_slice_bound` exhibits the Ahlswede–Khachatrian family `akFirstFamily (finBlockArc 18 4 0) 2 4` on `Fin 18` at $(n, k, t, \ell) = (18, 4, 2, 1)$, satisfying `Sized 4`, `IsTIntersecting 2`, `¬ IsTriviallyTIntersecting 2`, `distinctDiffThreshold 4 2 ≤ 18`, and `setMatchingNum ((ℱ \\ ℱ) # 2) < 8`, while `#((ℱ \\ ℱ) # 1) = 18 > 17 = (18 - 2 + 1).choose 1`.

- **Repaired statements and main theorem (`Papers/arxiv_2211_04081/DistinctDifferences.lean`, `Papers/arxiv_2211_04081/SliceArithmetic.lean`):**
  - At $t = 1$, `Papers.arxiv_2211_04081.card_diffs_slice_le_choose_pred_add` proves `#((ℱ \\ ℱ) # ℓ) ≤ (n - 1).choose ℓ + (n - 1).choose (ℓ - 1)`.
  - For general $t \ge 1$, the sharp universal lower-slice bound is `#((ℱ \\ ℱ) # ℓ) ≤ n.choose ℓ` (`Papers.arxiv_2211_04081.card_diffs_slice_le_choose`, attained at $\ell = 1$ by `Papers.arxiv_2211_04081.card_diffs_slice_one_akFirstFamily`). Combining `#((ℱ \\ ℱ) # ℓ) ≤ n.choose ℓ` with the $\nu(\mathcal{D}^{(k-t)}(\mathcal{F})) \le k + 2$ matching bound (`Papers.arxiv_2211_04081.add_sum_choose_le_sum_choose_sub_of_mul_le`) proves Theorem 4 (`Papers.arxiv_2211_04081.card_diffs_le_sum_choose_of_sized_isTIntersecting`) as stated for all parameters.
