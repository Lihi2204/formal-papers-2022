# Formalization of `arXiv:2210.08614` — *Prime Counting Function Identity*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Suyash Garg, *Prime Counting Function Identity* ([arXiv:2210.08614](https://arxiv.org/abs/2210.08614))
- **Source**: `conference_101719.tex`
- **Root umbrella**: `Papers/arxiv_2210_08614.lean` (`Papers.arxiv_2210_08614`)
- **Axiom & Scope Status**: Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization covering every definition, lemma, corollary, theorem, note, and numerical example in the compiled paper, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero unproved external assumptions (the cited classical semiprime counting formula is proved directly as well).

## Source & Attribution

- **Title**: *Prime Counting Function Identity* (source TeX title: *Prime Counting Function identity*)
- **Author(s)**: Suyash Garg
- **Source**: [https://arxiv.org/abs/2210.08614](https://arxiv.org/abs/2210.08614) (`arXiv:2210.08614v1`, publication date `2022-10-16` per `SOURCE_LICENSE.txt`; no separate version suffix `vN` is recorded in the offline staged bundle)
- **Copyright**: Copyright © 2022 Suyash Garg (retained by the original author under CC BY 4.0)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2210_08614.lean` and `Papers/arxiv_2210_08614/*.lean`) and accompanying [Formalization Notes](#formalization-notes) files are a modified, adapted work generated autonomously by AI from the source preprint: informal mathematical definitions, lemmas, corollaries, theorems, and examples were translated into Lean 4 declarations with machine-checked proofs (and localized source discrepancies recorded in [Formalization Notes](#formalization-notes)). Nothing in this formalization implies endorsement by, or affiliation with, the original author or copyright holder.

## Mathematical Overview

All declarations live in `namespace Papers.arxiv_2210_08614`:

1. **Semiprimes, Distinct-Factor Semiprimes, and Real Cutoffs (`Defs.lean`)**:
   - Connects Mathlib's `Nat.IsSemiprime` (`Nat.IsAlmostPrime 2`) to unordered prime products `n = p * q`, unique ordered factorizations `p ≤ q`, compositeness bounds (`4 ≤ n` and `¬ n.Prime`), and squarefree distinct-factor semiprimes (`IsDistinctSemiprime`, OEIS A006881).
   - Defines `semiprimesLE`, `semiprimeCounting` ($\pi^{(2)}(N)$), `distinctSemiprimesLE`, `distinctSemiprimeCounting`, `primePairsLE`, and real-cutoff extensions `realPrimeCounting` and `realSemiprimeCounting` with exact floor/sqrt bridges (`real_floor_sqrt_eq_nat_sqrt`, `primeCounting_sqrt_le_primeCounting_div_two`, `le_primeCounting_div_of_le_primeCounting_sqrt`).
   - Certifies the initial OEIS A001358 (`semiprimesLE_22`, `semiprimesLE_25`) and A006881 (`distinctSemiprimesLE_26`) sets.

2. **Semiprime Counting Formulas (`SemiprimeCounting.lean`)**:
   - Proves the classical semiprime counting formula $\pi^{(2)}(N) = \sum_{k=1}^{\pi(\sqrt{N})} (\pi(N / p_k) - k + 1)$ directly over `ℕ`, `ℤ`, and `ℝ` (`semiprimeCounting_eq_sum_Icc`, `semiprimeCounting_cast_eq_sum_Icc_int`, `realSemiprimeCounting_eq_sum_Icc`, `realSemiprimeCounting_cast_eq_sum_Icc`).
   - Proves Lemma 1 (`card_filter_exists_two_mul_prime`, `ncard_exists_two_mul_prime`, `real_ncard_exists_two_mul_prime`), repaired Corollary 1 (`card_filter_exists_mul_prime`, `ncard_exists_mul_prime`, `real_ncard_exists_mul_prime`) with the `N = 6, p = 2, q = 3` counterexample and universal negation for the literal $\pi(N/q)$ typo (`erratum1_corollary1_counterexample`, `erratum1_corollary1_not_forall`), Lemma 2 (`card_primePairsLE_eq_sum_Icc`, `ncard_primePairs_eq_sum_Icc`, `real_ncard_primePairs_eq_sum_Icc`) including the intermediate truncation at $\pi(N/2)$ (`sum_Icc_primeCounting_div_full_eq`), the off-diagonal symmetry note, Lemma 3 (`card_filter_prime_sq_le`, `ncard_prime_sq_le`, `real_ncard_prime_sq_le`), Theorem 1 (`semiprimeCounting_eq_add_div_two`, `semiprimeCounting_cast_eq_add_div_two`, `realSemiprimeCounting_cast_eq_add_div_two`), and Example 1 (`example1_eq1_25`, `example1_eq3_25`, `real_example1_values_25`, `real_example1_decimal_values_25`).

3. **Prime Counting Function Identity (`Identity.lean`)**:
   - Derives Theorem 2 by equating Equations (1) and (3) over `ℕ`, `ℤ`, and `ℝ` (`sum_Icc_primeCounting_div_eq_add_sq`, `sum_Icc_primeCounting_div_sub_eq_sq`, `sum_Icc_primeCounting_div_sub_eq_sq_int`, `sum_range_primeCounting_div_sub_eq_sq_int`, `sum_Icc_primeCounting_div_sub_eq_sq_real`, `real_sum_Icc_primeCounting_div_sub_eq_sq`, `real_sum_Icc_primeCounting_div_sub_eq_sq_nat`).
   - Formalizes the repaired intermediate rational simplification (`repaired_proof_step_eq`) alongside the general, `N = 25`, and universal counterexamples (`erratum2_proof_step_ne_of_pos`, `erratum2_proof_step_counterexample`, `erratum2_proof_step_not_forall`) for the sign slip on line 122.
   - Verifies Example 2 at `N = 25` (`example2_identity_25`, `real_example2_identity_25`) and provides an additional nontrivial witness at `N = 10` (`identity_witness_ten`).

## Source-to-Lean Correspondence

| Paper Item (`conference_101719.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2210_08614.*`) |
| :--- | :--- | :--- |
| Abstract & §1 Semiprimes, OEIS A001358 & A006881 (lines 29, 37–38) | `Defs.lean` | `isSemiprime_iff_exists_prime_mul`, `IsDistinctSemiprime`, `semiprimeCounting`, `semiprimesLE_22`, `semiprimesLE_25`, `distinctSemiprimesLE_26` |
| §1 Eq. (1) Classical semiprime formula (lines 39–42) | `SemiprimeCounting.lean` | `semiprimeCounting_eq_sum_range`, `semiprimeCounting_eq_sum_Icc`, `semiprimeCounting_cast_eq_sum_Icc_int`, `realSemiprimeCounting_eq_sum_Icc`, `realSemiprimeCounting_cast_eq_sum_Icc` |
| §2 Lemma 1: numbers $2p \le N$ (lines 46–49) | `SemiprimeCounting.lean` | `card_filter_exists_two_mul_prime`, `ncard_exists_two_mul_prime`, `real_ncard_exists_two_mul_prime` |
| §2 Corollary 1: numbers $pq \le N$ (lines 51–55) | `SemiprimeCounting.lean` | `card_filter_exists_mul_prime`, `ncard_exists_mul_prime`, `real_ncard_exists_mul_prime`, `erratum1_corollary1_counterexample`, `erratum1_corollary1_not_forall` |
| §2 Lemma 2 & Eq. (2): pairs $(p, q)$ with $pq \le N$ (lines 57–64) | `SemiprimeCounting.lean` | `sum_Icc_primeCounting_div_full_eq`, `card_primePairsLE_eq_sum_range`, `card_primePairsLE_eq_sum_Icc`, `ncard_primePairs_eq_sum_Icc`, `real_ncard_primePairs_eq_sum_Icc` |
| §2 Note: unordered pair multiplicity (line 66) | `SemiprimeCounting.lean` | `card_primePairsLE_lt_eq_distinctSemiprimeCounting`, `card_primePairsLE_gt_eq_lt`, `card_primePairsLE_eq_two_mul_distinct_add_diag`, `semiprimeCounting_eq_distinct_add_diag` |
| §2 Lemma 3: primes $p^2 \le N$ (lines 68–72) | `SemiprimeCounting.lean` | `card_filter_prime_sq_le`, `ncard_prime_sq_le`, `card_primePairsLE_diag`, `real_ncard_prime_sq_le` |
| §2 Theorem 1 & Eqs. (3)–(4): additive $\pi^{(2)}(N)$ formula (lines 74–84) | `SemiprimeCounting.lean` | `two_mul_semiprimeCounting_eq_sum_Icc`, `semiprimeCounting_eq_add_div_two`, `semiprimeCounting_eq_sum_range_add_div_two`, `semiprimeCounting_cast_eq_add_div_two`, `realSemiprimeCounting_eq_add_div_two`, `realSemiprimeCounting_cast_eq_add_div_two` |
| §3 Example 1 & Eqs. (5)–(7): $N = 25$ (lines 88–109) | `Defs.lean`, `SemiprimeCounting.lean` | `semiprimesLE_25`, `semiprimeCounting_25`, `example1_eq1_25`, `example1_eq3_25`, `real_example1_values_25`, `real_example1_decimal_values_25` |
| Identity Theorem 2 (lines 111–135) | `Identity.lean` | `sum_Icc_primeCounting_div_eq_add_sq`, `sum_Icc_primeCounting_div_sub_eq_sq`, `sum_Icc_primeCounting_div_sub_eq_sq_int`, `sum_range_primeCounting_div_sub_eq_sq_int`, `sum_Icc_primeCounting_div_sub_eq_sq_real`, `real_sum_Icc_primeCounting_div_sub_eq_sq`, `repaired_proof_step_eq`, `erratum2_proof_step_counterexample` |
| Identity Example 2 & $N = 10$ witness (lines 136–145) | `Identity.lean` | `example2_lhs_first_25`, `example2_lhs_second_25`, `example2_rhs_25`, `example2_identity_25`, `real_example2_identity_25`, `identity_witness_ten` |

## Formalization Notes

Two minor localized discrepancies in `conference_101719.tex` (Corollary 1 line 52 and Theorem 2 proof line 122) are documented with machine-checked counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

Source: `conference_101719.tex` (*"Prime Counting Function identity"*, Suyash Garg, `arXiv:2210.08614`, dated `2022-10-16` in `SOURCE_LICENSE.txt`).

Theorem 1, Theorem 2, Lemma 1, Lemma 2, Lemma 3, Equation (1), and Examples 1–2 hold as stated. Two localized statement/proof-step discrepancies in the compiled LaTeX source are documented below with machine-checked counterexamples and repaired theorems in Lean 4.

---

### 1. Section II, Corollary 1 (line 52): Bound Variable Swap $\pi(N/q)$ vs. $\pi(N/p)$

1. **Source location**: `conference_101719.tex` (`arXiv:2210.08614`), Section II, Corollary 1 (lines 51–55):
   > **Corollary 1.** The number of numbers of the form $pq$ not exceeding a given number $N$, is $\pi(N/q)$, where $p$ is a given constant prime number, $q$ can be any prime number, and $\pi(x)$ is the prime counting.
2. **Discrepancy**: The text fixes $p$ as the given constant prime and varies $q$ over all primes, so the count of products $pq \le N$ is $\pi(N/p)$ rather than $\pi(N/q)$ (as reflected by the proof on line 55, which replaces $2$ by $p$ in Lemma 1, and by Lemma 2 on line 64, which counts pairs $(p_k, q)$ as $\pi(N/p_k)$). Literally evaluating $\pi(N/q)$ for $N = 6$, fixed $p = 2$, and prime $q = 3$ yields $\pi(6/3) = \pi(2) = 1$, whereas there are $2 = \pi(6/2) = \pi(3)$ prime multiples $2q' \le 6$ (namely $4$ and $6$).
3. **Compiling Lean counterexamples** (`Papers/arxiv_2210_08614/SemiprimeCounting.lean`):
   - `Papers.arxiv_2210_08614.erratum1_corollary1_counterexample`
   - `Papers.arxiv_2210_08614.erratum1_corollary1_not_forall`
4. **Repaired Lean theorems** (`Papers/arxiv_2210_08614/SemiprimeCounting.lean`):
   - `Papers.arxiv_2210_08614.card_filter_exists_mul_prime`
   - `Papers.arxiv_2210_08614.ncard_exists_mul_prime`
   - `Papers.arxiv_2210_08614.real_ncard_exists_mul_prime`

---

### 2. Identity Section, Proof of Theorem 2 (line 122): Sign Slip in Intermediate Algebraic Step

1. **Source location**: `conference_101719.tex` (`arXiv:2210.08614`), Identity section, proof of Theorem 2 (lines 120–123):
   > $$=\sum_{k=1}^{\pi(\sqrt{N})}[\pi(N/p_k)]-(\pi(\sqrt{N})(\pi(\sqrt{N})+1))/2+\pi(\sqrt{N})$$
   > $$=\sum_{k=1}^{\pi(\sqrt{N})}[\pi(N/p_k)]-((\pi(\sqrt{N}))^2-\pi(\sqrt{N})+2\pi(\sqrt{N}))/2$$
   > $$=(2(\sum_{k=1}^{\pi(\sqrt{N})}[\pi(N/p_k)])-(\pi(\sqrt{N}))^2+\pi(\sqrt{N}))/2$$
2. **Discrepancy**: Putting $-m(m + 1)/2 + m$ (where $m = \pi(\sqrt{N})$) over a common denominator with a leading minus sign produces $-(m^2 + m - 2m)/2 = -(m^2 - m)/2 = (-m^2 + m)/2$. Line 122 writes $-(m^2 - m + 2m)/2 = -(m^2 + m)/2$, flipping the signs of both linear terms inside the negated numerator. This differs from the true value $\pi^{(2)}(N)$ by $-\pi(\sqrt{N})$ whenever $\pi(\sqrt{N}) > 0$; at $N = 25$ ($m = 3$), line 122 evaluates to $12 - (9 - 3 + 6)/2 = 6 \ne 9 = \pi^{(2)}(25)$. Line 123 immediately restores the correct sign pattern $(2\sum_{k=1}^m \pi(N/p_k) - m^2 + m)/2$, so Theorem 2 and lines 123–135 are unaffected.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2210_08614/Identity.lean`):
   - `Papers.arxiv_2210_08614.erratum2_proof_step_eq_sub`
   - `Papers.arxiv_2210_08614.erratum2_proof_step_ne_of_pos`
   - `Papers.arxiv_2210_08614.erratum2_proof_step_25_eq`
   - `Papers.arxiv_2210_08614.erratum2_proof_step_counterexample`
   - `Papers.arxiv_2210_08614.erratum2_proof_step_not_forall`
4. **Repaired Lean theorem** (`Papers/arxiv_2210_08614/Identity.lean`):
   - `Papers.arxiv_2210_08614.repaired_proof_step_eq`

---

### Minor Notation Notes

- **Case sensitivity on parameter $N$** (line 89 `n = 25` in Example 1; line 113 `(\pi(\sqrt{n}))^2` on the right-hand side of Theorem 2): lowercase $n$ stands for $N$ (written $N$ on lines 118, 129, 131, 134, 135).
- **Truncated decimals in Examples 1 and 2** (lines 96, 103, 142): $8.33$, $3.57$, and $2.27$ represent $25/3$, $25/7$, and $25/11$, respectively; because $\pi(x) = \pi(\lfloor x \rfloor_+)$, both the exact fractions and these decimal truncations give the same prime-counting values ($4$, $2$, and $1$).
- **One-based prime indexing**: the source indexes primes as $p_1 = 2, p_2 = 3, \dots$, which is expressed via `Nat.nth Nat.Prime (k - 1)` over `Finset.Icc 1 ...` alongside zero-based `Finset.range` / `Finset.Ico` counterparts (`Nat.nth Nat.Prime k`).

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `Papers/arxiv_2210_08614.lean` | 100 |
| `Papers/arxiv_2210_08614/Defs.lean` | 706 |
| `Papers/arxiv_2210_08614/SemiprimeCounting.lean` | 791 |
| `Papers/arxiv_2210_08614/Identity.lean` | 486 |
