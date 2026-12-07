# The Arithmetical Combinatorics of $k,l$-Regular Partitions (`arXiv:2207.12366`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`namespace Papers.arxiv_2207_12366`) of Isaac Konan, *The arithmetical combinatorics of $k,l$-regular partitions*, `arXiv:2207.12366`, compiled from `main.tex`.

## Formalization Notes

Notes on statement discrepancies encountered when formalizing Isaac Konan, *The arithmetical combinatorics of $k,l$-regular partitions* (`arXiv:2207.12366`, DOI: `10.1016/j.disc.2022.113278`, *Discrete Mathematics*), from `main.tex`.

Because the local source staging directory contains `main.tex` and `NOTICE` (`arXiv ID: 2207.12366`) without a separate arXiv API version record, all line references below refer directly to `main.tex`.

### 1. Remark 4.5 (`lines 385–392`, also `line 340`): Factor-Count Optimality of the Prime-$\gcd$ Decomposition

- **Source statement**: Section 4.2 (`lines 340–341`) requires factorizations $k = k_1 \cdots k_r$ and $l = l_1 \cdots l_s$ such that for all $1 \le u \le r$ and $1 \le v \le s$, either $k_u = l_v$ or $\gcd(k_u, l_v) = 1$, and Remark 4.5 (`lines 385–392`) states that writing $k = \prod_i p_i^{a_i}$ and $l = \prod_i p_i^{b_i}$ and grouping shared prime powers into blocks $p_i^{\gcd(a_i, b_i)}$ repeated $a_i / \gcd(a_i, b_i)$ (resp. $b_i / \gcd(a_i, b_i)$) times alongside the unshared product gives "the optimal decomposition" without factors equal to $1$ in terms of number of factors.
- **Note**: While Konan's prime-$\gcd$ factorization (`konanGcdDecompLeft k l`, `konanGcdDecompRight k l`) is indeed a valid compatible decomposition into factors $> 1$ for all $k, l \ge 1$ (`isCompatibleDecomp_konanGcdDecomp`), and minimizes the factor count among *prime-power* compatible factorizations, it does not minimize the total number of factors among all compatible factorizations without factor $1$. Whenever $\gcd(k, l)$ has more than one distinct prime factor (most directly, whenever $k = l$ is composite), keeping composite shared blocks uses strictly fewer factors.
- **Counterexample (`(k, l) = (6, 6)`)**:
  - Konan's prime-$\gcd$ decomposition produces `konanGcdDecompLeft 6 6 = [2, 3]` and `konanGcdDecompRight 6 6 = [2, 3]`, using $2 + 2 = 4$ factors.
  - The trivial shared decomposition `ks = [6]`, `ls = [6]` is a valid compatible decomposition (`IsCompatibleDecomp [6] [6] 6 6`) into factors $> 1$, using only $1 + 1 = 2 < 4$ factors.
- **Lean verification**: [`GeneralBijection.lean`](Papers/arxiv_2207_12366/GeneralBijection.lean) proves validity for all positive $k, l$ (`isCompatibleDecomp_konanGcdDecomp`) and the explicit counterexample (`konanGcdDecomp_not_optimal_six_six`).

### 2. Theorem 5.3 (`\label{theo:AAB}`, `lines 424–437`): Lower Bound and Pairwise Gap on $\nu$

- **Source statement**: Theorem 5.3 (`lines 424–437`, derived from Theorem 6 of Alladi–Andrews–Berkovich) states that $(5, 2)$-regular partitions of $n$ are equinumerous with pairs $(\mu, \nu)$ where $\mu$ is an overpartition satisfying the five congruence-indexed sliding-window inequalities (`lines 428–434`) and $\nu$ is a partition into multiples of $5$ that are at least
  $$20 + 10\Bigl(\sum_{i \ge 1} (f_i + f_{\overline{i}})\Bigr) - \chi(1 \text{ is a part of } \mu).$$
- **Discrepancies**:
  1. **Lower bound on $\nu$**: Under the verbatim lower bound $20 + 10 L(\mu) - \chi(1 \in \mu)$ (`IsAABPairVerbatim`), at weight $n = 10$ we have $L(\mu) \ge 0$ and $\chi(1 \in \mu) \le 1$, so every $\nu$ with $\nu \neq \emptyset$ has parts $\ge 19 > 10$, forcing $\nu = \emptyset$. Thus at $n = 10$ only $6$ admissible pairs exist, whereas there are $7$ $(5, 2)$-regular partitions of $10$ (`(∅, [10])` is missing). The transformation $q, a, b, c, d \mapsto q^5, q^{-4}, q^{-3}, q^{-2}, q^{-1}$ yields the lower bound $10 + 10 L(\mu) - 5 \chi(1 \in \mu)$ (i.e., $5(2 + 2 L(\mu) - \chi(1 \in \mu))$).
  2. **Distinctness and gap $\ge 20$ on $\nu$**: The $\nu$ component originates from the $q^{5\binom{2s}{2}}$ quadratic factor $\prod (1 - \dots)^{-1}$ / $(q^{20}; q^{20})_\infty^{-1}$ after the $(q^5)$ dilation, so parts of $\nu$ must be distinct and have adjacent gap at least $20$ (for all parts $a < b$ of $\nu$, $a + 20 \le b$). Without this pairwise gap, even with the amended lower bound (`IsAABPairNoGap`), at $n = 20$ the pair $(\emptyset, [10, 10])$ would also be admitted, creating a mismatch.
- **Counterexamples & amended statement**:
  - [`AlladiAndrewsBerkovichDefs.lean`](Papers/arxiv_2207_12366/AlladiAndrewsBerkovichDefs.lean) formalizes the verbatim predicate (`IsAABPairVerbatim`, `aabPairsVerbatim`) and proves `aab_verbatim_false_at_ten`: `(regularPartitions 10 5 2).card ≠ (aabPairsVerbatim 10).card` (`7 ≠ 6`).
  - [`AlladiAndrewsBerkovich.lean`](Papers/arxiv_2207_12366/AlladiAndrewsBerkovich.lean) formalizes the no-gap variant (`IsAABPairNoGap`, `aabPairsNoGap`) and proves `aab_no_gap_false_at_twenty`: `(regularPartitions 20 5 2).card ≠ (aabPairsNoGap 20).card` (witnessed by `((∅, ∅), [10, 10])`).
  - With the repaired predicate `IsAABPair` (requiring $\nu$ to have distinct parts with adjacent gap $\ge 20$ and parts $\ge 10 + 10 L(\mu) - 5 \chi(1 \in \mu)$), `card_regularPartitions_five_two_eq_aab` proves `(regularPartitions n 5 2).card = (aabPairs n).card` for all $n \in \mathbb{N}$.

### 3. Theorem 5.4 (`lines 441–456`): Head-Triggering of Difference Inequalities

- **Source statement**: Theorem 5.4 (`lines 441–456`, companion to Theorem 5.3 derived from Konan's *Beyond Göllnitz' theorem I*, Theorem 1.6) characterizes overpartitions equinumerous with $(5, 2)$-regular partitions via `f_{\overline{1}} = f_{\overline{2}} = 0`, six sliding-window inequalities (`lines 446–451`), and three upper-bound-`2` triple inequalities (`lines 452–454`).
- **Discrepancy (un-gated sliding windows on `lines 446–451`)**: As written, `lines 446–451` quantify universally over all $i \ge 1$ in each congruence class regardless of whether the leading part ($i$ in `lines 446–448`, or $\overline{i}$ in `lines 449–451`) actually occurs in the overpartition. Without head-triggering ($f_i \ge 1$ for `lines 446–448`, and $f_{\overline{i}} \ge 1$ for `lines 449–451`), `lines 446–451` collapse to the exact same conditions as the $\mu$-predicate of Theorem 5.3 (`isKonanFiveTwoVerbatim_iff_isAABMuOverpartition`), making `lines 452–454` redundant and ruling out valid configurations such as $\overline{3} + \overline{7}$ at $n = 10$ (rejected by the $i = 3$ instance of `line 446` even though $f_3 = 0$). Once `lines 446–448` are head-triggered (`1 \le f_i`), distinctness `f_i + f_{\overline{i}} \le 1` for all $i \ge 1$ follows immediately from the overpartition property `f_{\overline{i}} \in \{0, 1\}` (`line 408`).
- **Counterexamples & amended statement**:
  - [`KonanFiveTwoDefs.lean`](Papers/arxiv_2207_12366/KonanFiveTwoDefs.lean) formalizes the verbatim frequency predicate `IsKonanFiveTwoVerbatim`, proves `isKonanFiveTwoVerbatim_iff_isAABMuOverpartition`, and proves `konan_five_two_verbatim_false_at_ten`: `(regularPartitions 10 5 2).card ≠ (konanFiveTwoVerbatimOverpartitions 10).card` (`7 ≠ 6`).
  - The repaired predicate `IsKonanFiveTwoOverpartition` triggers each window in `lines 446–448` on `1 ≤ unbarredFreq x i` and each window in `lines 449–451` on `1 ≤ barredFreq x i` (alongside the implied distinctness bound `unbarredFreq x i + barredFreq x i ≤ 1`).
  - `konan_five_two_repaired_ten_count_and_counterexample` verifies `(konanFiveTwoOverpartitions 10).card = 7` and exhibits `μ37 = \overline{3} + \overline{7}`, showing `IsKonanFiveTwoOverpartition μ37` and `¬ IsKonanFiveTwoVerbatim μ37`.
  - [`KonanFiveTwo.lean`](Papers/arxiv_2207_12366/KonanFiveTwo.lean) proves `card_regularPartitions_five_two_eq_konan`: `(regularPartitions n 5 2).card = (konanFiveTwoOverpartitions n).card` for all $n \in \mathbb{N}$ via the cut-insertion bijection `aabEquivKonanFiveTwo`.

## Source & Attribution

- **Title**: *The arithmetical combinatorics of k,l-regular partitions*
- **Author(s)**: Isaac Konan
- **Copyright**: Copyright © 2023 Isaac Konan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.12366 (`arXiv:2207.12366v1`); DOI: https://doi.org/10.1016/j.disc.2022.113278; Discrete Mathematics (Rank #107)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Unconditional verification**: Every definition, equivalence, generating-series theorem, analytic recurrence, and worked example across Sections 1–5 of `main.tex` is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry`.
- **Source staging metadata**: The source archive contains `main.tex` and `NOTICE` (`arXiv ID: 2207.12366`) without a separate versioned arXiv API snapshot, so references cite `arXiv:2207.12366` and exact line numbers of `main.tex`.
- **Statement discrepancies**: Three statements in the compiled source admit counterexamples as printed (Remark 4.5 factor-count optimality, Theorem 5.3 lower bound and pairwise gap on $\nu$, and Theorem 5.4 un-gated sliding windows). For Theorem 5.3 and Theorem 5.4, the formalization proves explicit disproofs of the verbatim statements alongside full proofs of the amended identities; for Remark 4.5, it proves both the validity of Konan's prime-$\gcd$ compatible decomposition and the `(6, 6)` counterexample to minimality of total factor count. See `## Formalization Notes` for full details.

## Canonical Carriers & Upstream Dependencies

All theorems are stated directly on canonical upstream types:

- **`Nat.Partition n`**, **`Nat.Partition.distincts n`**, **`Nat.Partition.restricted`**, **`Nat.Partition.odds`**, **`Nat.Partition.countRestricted`**: Mathlib integer partition carriers (`Mathlib.Combinatorics.Enumerative.Partition.Basic`, `Mathlib.Combinatorics.Enumerative.Partition.Glaisher`).
- **`Nat.Partition.overpartitions n`**, **`Nat.Partition.IsOverpartition`**: canonical overpartition carrier (`PaperLib.Combinatorics.Overpartition.Basic`).
- **`QAnalogue.qPochhammer`**: finite $q$-Pochhammer product (`PaperLib.RingTheory.HabiroRing.QAnalogue`).
- **`PowerSeries`**, **`PowerSeries.pentagonalSeries`**, **`PowerSeries.expand`**: Mathlib and `TauCeti` formal power series (`Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries`, `TauCeti.RingTheory.PowerSeries.Rescale`).
- **`Relation.ReflTransGen`**: Mathlib reflexive-transitive closure for the forward and inverse Glaisher rewriting systems (`Mathlib.Logic.Relation`).

## Module Architecture & Source Correspondence

Root umbrella: [`Papers/arxiv_2207_12366.lean`](Papers/arxiv_2207_12366/).

| Section / Source Item (`main.tex` lines) | Module(s) | Key Lean Declarations |
|:--- |:--- |:--- |
| Section 1: $(k,l)$-regular partitions, Glaisher theorem (`\label{theo:glaisher}`, lines 107–124) | [`Basic.lean`](Papers/arxiv_2207_12366/Basic.lean) | `IsRegularPartition`, `regularPartitions`, `regularPartitionsSeries`, `glaisher_partition_card_eq`, `restrictedSeries_eq_countRestrictedSeries`, `restrictedSeries_eq_tprod_div`, `countRestrictedSeries_eq_tprod_div` |
| Section 1: Little Glaisher theorem (`\label{theo:main}`, lines 126–132) | [`Basic.lean`](Papers/arxiv_2207_12366/Basic.lean) | `hasProd_regularPartitionsSeries`, `little_glaisher_series`, `little_glaisher`, `regularPartitionsSeries_eq_tprod_div`, `little_glaisher_witness_four` |
| Overpartition frequency & distinct-list bridge (lines 202–278, 408–456) | [`OverpartitionBridge.lean`](Papers/arxiv_2207_12366/OverpartitionBridge.lean) | `ofNatList`, `ofOverpartList`, `unbarredFreq`, `barredFreq`, `distinctsEquivList`, `IsDistinctOverpartition`, `distinctOverpartEquivList`, `card_distincts_filter_eq_countP`, `card_overpartitions_filter_eq_countP` |
| Section 2: Glaisher bijection & base-$k$ dissection (`\label{sec:Glaisherbijection}`, lines 139–200) | [`GlaisherBijection.lean`](Papers/arxiv_2207_12366/GlaisherBijection.lean) | `factorBasePow`, `glaisherBasisSum`, `glaisherBijection`, `count_glaisherBijection_apply`, `count_glaisherBijection_symm_of_not_dvd`, `PhiStep`, `PhiSteps`, `PhiInvStep`, `PhiInvSteps`, `exists_phiSteps_terminating`, `phiStep_confluent`, `exists_phiInvSteps_terminating`, `phiInvStep_confluent` |
| Section 3: Case $k = 2$ bijection, examples, table, remark (`\label{sec:k2}`, lines 202–278) | [`CaseKTwo.lean`](Papers/arxiv_2207_12366/CaseKTwo.lean) | `oddPartTwo`, `twoValExp`, `example_l_five_six_eight`, `stepOneEquiv`, `stepTwoEquiv`, `stepThreeEquiv`, `caseKTwoBijection`, `card_regularPartitions_two_eq`, `example_caseKTwo_32_6`, `example_table_ten_six`, `remark_oddPartTwo_eq_one` |
| Section 4.1 & Lemma 4.2: Coprime bijection & mixed-radix / coset decompositions (`\label{sec:coprime}`, lines 285–338) | [`MixedRadixDecomp.lean`](Papers/arxiv_2207_12366/MixedRadixDecomp.lean) | `glaisherRestrictedCoprimeEquiv`, `card_regularPartitions_eq_card_restricted_not_dvd`, `coprimeBijection`, `sameBaseBijection`, `prefixProd`, `mixedRadixEquiv`, `intNotDvdEquiv`, `existsUnique_int_mul_prefixProd`, `int_compl_multiples_eq_iUnion`, `pairwise_disjoint_int_nonmultiples`, `natNotDvdEquiv`, `existsUnique_nat_mul_prefixProd` |
| Section 4.2: Compatible decompositions, $\Psi_{k,l}$, main bijection, Remark 4.5 (lines 340–392) | [`GeneralBijection.lean`](Papers/arxiv_2207_12366/GeneralBijection.lean) | `IsCompatibleDecomp`, `psiBijection`, `psiBijection_weight`, `cellBijection`, `littleGlaisherBijection`, `littleGlaisherEquiv`, `little_glaisher_bijective`, `count_littleGlaisherBijection_two_dyadic`, `count_littleGlaisherBijection_two_top`, `isCompatibleDecomp_konanGcdDecomp`, `konanGcdDecomp_not_optimal_six_six` |
| Bivariate $(q,z)$-series & shifted-difference tools (Section 5 support) | [`BivariateSeries.lean`](Papers/arxiv_2207_12366/BivariateSeries.lean) | `tri`, `qVar`, `zVar`, `evalTri`, `limProd`, `shiftedFinset` |
| Section 5: Theorem 5.1 (Schur reformulated, lines 398–406) | [`SchurTheorem.lean`](Papers/arxiv_2207_12366/SchurTheorem.lean) | `IsSchurPartition`, `schurPartitions`, `schurPartitionsSeries`, `card_regularPartitions_three_two_eq_schur`, `regularPartitionsSeries_three_two_eq_schurPartitionsSeries`, `schur_witness_four_six` |
| Section 5: Theorem 5.2 (Alladi reformulated, lines 410–420) | [`AlladiTheorem.lean`](Papers/arxiv_2207_12366/AlladiTheorem.lean) | `IsAlladiOverpartition`, `alladiOverpartitions`, `alladiOverpartitionsSeries`, `card_regularPartitions_four_two_eq_alladi`, `regularPartitionsSeries_four_two_eq_alladiOverpartitionsSeries`, `alladi_witness_four_six` |
| Section 5: Theorem 5.3 (Alladi–Andrews–Berkovich reformulated, lines 422–437) | [`AlladiAndrewsBerkovichDefs.lean`](Papers/arxiv_2207_12366/AlladiAndrewsBerkovichDefs.lean), [`AlladiAndrewsBerkovichAnalytic.lean`](Papers/arxiv_2207_12366/AlladiAndrewsBerkovichAnalytic.lean), [`AlladiAndrewsBerkovichCode.lean`](Papers/arxiv_2207_12366/AlladiAndrewsBerkovichCode.lean), [`AlladiAndrewsBerkovich.lean`](Papers/arxiv_2207_12366/AlladiAndrewsBerkovich.lean) | `IsAABMuOverpartition`, `IsAABPairVerbatim`, `aab_verbatim_false_at_ten`, `IsAABPair`, `aabPairs`, `IsAABPairNoGap`, `aab_no_gap_false_at_twenty`, `coeff_regularPartitionsSeries_five_two_eq_aabG_sum`, `IsAABCode`, `aabCodeEquivPair`, `card_regularPartitions_five_two_eq_aab`, `regularPartitionsSeries_five_two_eq_aabPairsSeries`, `aab_witness_ten` |
| Section 5: Theorem 5.4 (Konan companion identity, lines 439–456) | [`KonanFiveTwoDefs.lean`](Papers/arxiv_2207_12366/KonanFiveTwoDefs.lean), [`KonanFiveTwoPeel.lean`](Papers/arxiv_2207_12366/KonanFiveTwoPeel.lean), [`KonanFiveTwoForward.lean`](Papers/arxiv_2207_12366/KonanFiveTwoForward.lean), [`KonanFiveTwoTriples.lean`](Papers/arxiv_2207_12366/KonanFiveTwoTriples.lean), [`KonanFiveTwo.lean`](Papers/arxiv_2207_12366/KonanFiveTwo.lean) | `IsKonanFiveTwoVerbatim`, `konan_five_two_verbatim_false_at_ten`, `IsKonanFiveTwoOverpartition`, `konanFiveTwoOverpartitions`, `konan_five_two_repaired_ten_count_and_counterexample`, `mergeTier`, `peelZeroBlocks`, `codeEquivKonan`, `aabEquivKonanFiveTwo`, `card_regularPartitions_five_two_eq_konan`, `regularPartitionsSeries_five_two_eq_konanFiveTwoSeries`, `konan_five_two_witness_fifteen` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2207_12366'
lake exe axioms --module 'Papers.arxiv_2207_12366'
```
