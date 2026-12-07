# Formalization of `arxiv-2212.07821`: *Stability through non-shadows*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

`sorry`-free Lean 4 formalization under standard Lean axioms of:

> Jun Gao, Hong Liu, and Zixiang Xu, *Stability through non-shadows*, *Combinatorica* **43**
> (2023), 1125–1137 (`arXiv:2212.07821`, DOI: `10.1007/s00493-023-00053-4`).

---

## Formalization Notes

The notes below record the three statement discrepancies identified in
`main.tex` (Jun Gao, Hong Liu, and Zixiang Xu, *Stability through
non-shadows*, *Combinatorica* 43 (2023), 1125–1137; `arXiv:2212.07821`).

---

### Note 1: Missing upper bound $\max L < k$ in the Ray-Chaudhuri–Wilson theorem

1. **Source location**: `main.tex`, lines 118–120
   (Theorem 1.1). The paper states:
   > Let $L = \{\ell_1, \ell_2, \ldots, \ell_s\}$ be a set of $s$ non-negative integers and $k$ be
   > a positive integer. Let $\mathcal{F}$ be a $k$-uniform $L$-intersecting family, then
   > $|\mathcal{F}| \le \binom{n}{s}$.
2. **Mathematical counterexample**: The statement omits the standard Ray-Chaudhuri–Wilson
   hypothesis $\ell < k$ for every $\ell \in L$ (which the paper includes immediately afterward in
   Snevily's Conjecture (Conjecture 1.2) at line 126 via $\max \ell_i < \min k_j$). Without
   $\max L < k$, one can append arbitrary dummy values $\ge k$ to $L$ to inflate $s = |L|$ above
   $n / 2$, shrinking $\binom{n}{s}$ below $|\mathcal{F}|$: on $n = 4$ with $k = 2 > 0$,
   $L = \{0, 1, 5\}$ ($s = |L| = 3$), and $\mathcal{F} = \binom{[4]}{2}$, every pair of distinct
   $2$-sets meets in $0$ or $1 \in L$, yet $|\mathcal{F}| = \binom{4}{2} = 6 > 4 = \binom{4}{3}$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2212_07821.exists_counterexample_rcw_missing_upper_bound` in
   `Papers/arxiv-2212.07821/RestrictedIntersections.lean` exhibits `k = 2 > 0`,
   `L = ({0, 1, 5} : Finset ℕ)`, and `ℱ = powersetCard 2 (univ : Finset (Fin 4))` satisfying
   `(ℱ : Set (Finset (Fin 4))).Sized 2`, `Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset (Fin 4)))`,
   and `(Fintype.card (Fin 4)).choose #L < #ℱ`.
4. **Sharp amended theorem**:
   `Finset.card_le_choose_of_sized_isIntersectingOf` in
   `PaperLib/Combinatorics/SetFamily/LinearAlgebra.lean` (re-applied in
   `Finset.snevilyConjectureAt_of_card_le_one` in `PaperLib/Combinatorics/SetFamily/Snevily.lean`)
   proves `#ℱ ≤ (Fintype.card α).choose #L` for any $k$-uniform $L$-intersecting family under the
   sharp hypothesis `∀ l ∈ L, l < k` (for all `k : ℕ`, including `k = 0` where `L = ∅`).

---

### Note 2: Missing ground-set threshold $n \ge 2k + 2$ in the Kleitman odd-ball refinement of Theorem 1.8

1. **Source location**: `main.tex`, lines 181–184
   (Theorem 1.8) and proof lines 346–350. After establishing that either
   $|\mathcal{F}| \le 2\sum_{i=0}^k \binom{n}{i} - 2\binom{n-5k-1}{k}$ or $\mathcal{F}$ lies in a
   translate of $\mathcal{K}(n, k+1)$, the theorem asserts unconditionally:
   > Furthermore, if $\mathcal{F}$ is contained in some translate of $\mathcal{K}(n, k+1)$, then
   > either $\mathcal{F}$ is contained in some translate of $\mathcal{K}_y(n, k)$, or
   > $|\mathcal{F}| \le 2\sum_{i=0}^k \binom{n-1}{i} - \binom{n-k-2}{k} + 1$.
2. **Mathematical counterexample**: In lines 346–350, the proof applies the Hilton–Milner theorem
   (Theorem 2.1, lines 234–239) to the $(k+1)$-uniform slice
   $\mathcal{H} = \{H \in \mathcal{F} : |H| = k + 1\}$, which requires $n > 2(k + 1)$, i.e.
   $n \ge 2k + 3$ (and at $n = 2k + 2$, complementary pairing of $(k+1)$-sets still yields
   $|\mathcal{H}| \le \frac{1}{2}\binom{2k+2}{k+1} = \binom{2k+1}{k}$, saving the bound down to
   $n = 2k + 2$). For $k \ge 2$ and $n = 2k + 1$, however, *every* pair of $(k+1)$-subsets of
   $[2k + 1]$ intersects and satisfies $|A \triangle B| \le 2k + 1$. Concretely, at $n = 5$ and
   $k = 2$, $\mathcal{F} = \mathcal{K}(5, 3)$ on `Fin 5` satisfies $|A \triangle B| \le 5 = 2k + 1$
   for all $A, B \in \mathcal{F}$ and is contained in the trivial translate
   $\mathcal{K}(5, 3) \triangle \emptyset$, yet $|\mathcal{F}| = 1 + 5 + 10 + 10 = 26$, whereas
   every translate of $\mathcal{K}_y(5, 2)$ has size $2(1 + 4 + 6) = 22 < 26$ and the stated bound
   is $2\sum_{i=0}^2 \binom{4}{i} - \binom{1}{2} + 1 = 22 - 0 + 1 = 23 < 26$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2212_07821.exists_counterexample_symmetricStability_fin_five` in
   `Papers/arxiv-2212.07821/SymmetricStability.lean` constructs `ℱ = powersetCardLe 3 univ` on
   `Fin 5` (`k = 2`), verifying pairwise symmetric differences `≤ 2 * 2 + 1`, containment in a
   translate of `powersetCardLe (2 + 1) univ`, non-containment in every translate
   `symmDiffFamily S (kleitmanOddBallFamily y 2)`, and strict violation of the stated upper bound
   (`26 > 23`).
4. **Sharp amended theorems & unconditional cases**:
   - **Unconditional first clause** (`Papers.arxiv_2212_07821.card_le_or_exists_subset_symmDiffFamily_powersetCardLe_succ`
     in `Papers/arxiv-2212.07821/SymmetricStability.lean`): holds for **all** finite ground types
     `α` and all `k : ℕ` without any lower bound on `Fintype.card α`.
   - **Sharp repaired refinement** (`Papers.arxiv_2212_07821.exists_subset_kleitmanOddBallFamily_or_card_le`
     and `Papers.arxiv_2212_07821.card_le_or_exists_subset_kleitmanOddBallFamily` in
     `Papers/arxiv-2212.07821/SymmetricStability.lean`): proved under the sharp threshold
     `2 * k + 2 ≤ Fintype.card α` (handling both `n ≥ 2k + 3` via Hilton–Milner and the boundary
     `n = 2k + 2` via complementary slice pairing).
   - **Unconditional low-radius case**
     (`Papers.arxiv_2212_07821.exists_subset_kleitmanOddBallFamily_or_card_le_of_le_one` and
     `Papers.arxiv_2212_07821.card_le_or_exists_subset_kleitmanOddBallFamily_of_le_one` in
     `Papers/arxiv-2212.07821/SymmetricStability.lean`): when `k ≤ 1`, the refinement holds
     unconditionally for every finite ground type `α`.

---

### Note 3: Complement-layer and $k = 0$ counterexamples to equality rigidity in Corollary 1.10

1. **Source location**: `main.tex`, lines 203–205
   (Corollary 1.10) and proof lines 397–416. The corollary asserts:
   > Given integer $k$ and Sperner family $\mathcal{F} \subseteq 2^{[n]}$ with $|A \setminus B| \le k$
   > for any $A, B \in \mathcal{F}$, if $n$ is sufficiently large, then $|\mathcal{F}| \le \binom{n}{k}$,
   > with equality holds if and only if $\mathcal{F} = \binom{[n]}{k}$.
2. **Mathematical counterexamples**:
   - **Complement-layer family ($k \ge 1$, every $n > 2k$)**: For any $k \ge 1$ and arbitrarily
     large $n > 2k$, the $(n - k)$-uniform family $\mathcal{F} = \binom{[n]}{n - k}$ is Sperner
     (uniform), satisfies $|A \setminus B| \le |[n] \setminus B| = k$ for all $A, B \in \mathcal{F}$,
     and has cardinality $|\mathcal{F}| = \binom{n}{n - k} = \binom{n}{k}$, yet
     $\binom{[n]}{n - k} \ne \binom{[n]}{k}$ since $n - k > k$. In lines 399–400, the authors
     handle rank $t > \frac{k + n}{2}$ by replacing $\mathcal{F}$ with its elementwise complement
     family $\mathcal{F}' = \{F^c : F \in \mathcal{F}\}$ and concluding $\mathcal{F}' = \binom{[n]}{k}$
     in line 415 without pulling back complementation, which maps $\mathcal{F}' = \binom{[n]}{k}$ to
     $\mathcal{F} = \binom{[n]}{n - k}$.
   - **Arbitrary singletons ($k = 0$, every $n \ge 1$)**: When $k = 0$, $|A \setminus B| \le 0$
     holds iff all elements of $\mathcal{F}$ are pairwise comparable and equal, i.e. $|\mathcal{F}| \le 1 = \binom{n}{0}$.
     Every singleton family $\{S\}$ (for instance $\{\,[n]\,\}$) is Sperner, satisfies
     $|A \setminus B| = 0$ on $\mathcal{F}$, and attains $|\mathcal{F}| = 1 = \binom{n}{0}$, whereas
     $\binom{[n]}{0} = \{\emptyset\} \ne \{\,[n]\,\}$ whenever $n \ge 1$.
3. **Compiling Lean counterexamples** (in `Papers/arxiv-2212.07821/DifferenceStability.lean`):
   - `Papers.arxiv_2212_07821.forall_gt_two_mul_exists_counterexample_sdiff_sperner_eq`: for
     **every** `k ≥ 1` and **every** finite type `α` (`[Fintype α] [DecidableEq α]`) with
     `2 * k < Fintype.card α`, `ℱ = powersetCard (Fintype.card α - k) univ` is a Sperner family with
     pairwise set-differences `≤ k` attaining `#ℱ = (Fintype.card α).choose k` with
     `ℱ ≠ powersetCard k univ`.
   - `Papers.arxiv_2212_07821.exists_counterexample_sdiff_sperner_eq_compl`: for every `k ≥ 1` and
     every candidate threshold `n₀ : ℕ`, constructs `n ≥ n₀` (`n = max n₀ (2 * k + 1)`) and a
     Sperner family `ℱ` on `Fin n` with pairwise set-differences `≤ k` and `#ℱ = n.choose k` while
     `ℱ ≠ powersetCard k univ`, giving a counterexample to any eventual threshold formulation of unique `k`-layer
     rigidity.
   - `Papers.arxiv_2212_07821.exists_counterexample_sdiff_sperner_zero`: on every nonempty finite
     type `α` (`[Fintype α] [DecidableEq α] [Nonempty α]`), `ℱ = {univ}` is a Sperner family with
     pairwise set-differences `≤ 0` attaining `#ℱ = (Fintype.card α).choose 0 = 1` with
     `ℱ ≠ powersetCard 0 univ`.
4. **Sharp amended theorems** (in `Papers/arxiv-2212.07821/DifferenceStability.lean`):
   - **Unconditional eventual upper bound**
     (`Papers.arxiv_2212_07821.exists_card_le_choose_of_isAntichain_forall_card_sdiff_le`): for
     every `k : ℕ` (including `k = 0`), there exists `n₀` such that every Sperner family `ℱ` on
     `Fintype.card α ≥ n₀` with `∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A \ B) ≤ k` satisfies
     `#ℱ ≤ (Fintype.card α).choose k`.
   - **Exact two-layer equality characterization for $k \ge 1$**
     (`Papers.arxiv_2212_07821.exists_card_eq_choose_iff_of_isAntichain_forall_card_sdiff_le`): for
     every `k ≥ 1`, there exists `n₀` such that for all `Fintype.card α ≥ n₀` and Sperner `ℱ` with
     pairwise set-differences `≤ k`,
     `#ℱ = (Fintype.card α).choose k ↔ ℱ = powersetCard k univ ∨ ℱ = powersetCard (Fintype.card α - k) univ`.
   - **Exact single-layer equality characterization under the rank orientation $2t \le k + n$**
     (`Papers.arxiv_2212_07821.exists_card_eq_choose_iff_of_two_mul_sup_card_le`): for every
     `k ≥ 1`, under the before-complementation orientation `2 * ℱ.sup card ≤ k + Fintype.card α`,
     equality holds eventually iff `ℱ = powersetCard k univ`.
   - **Exact $k = 0$ equality characterization**
     (`Papers.arxiv_2212_07821.card_eq_one_iff_exists_singleton_of_forall_card_sdiff_eq_zero`): for
     all finite `α` and `ℱ` with `∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A \ B) ≤ 0`,
     `#ℱ = (Fintype.card α).choose 0 ↔ ∃ S : Finset α, ℱ = {S}`.

## Source & Attribution

- **Title**: *Stability Through Non-Shadows*
- **Author(s)**: Jun Gao, Hong Liu, Zixiang Xu
- **Copyright**: Copyright © 2023 Jun Gao, Hong Liu, Zixiang Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.07821v2 (`arXiv:2212.07821v2`); DOI: https://doi.org/10.1007/s00493-023-00053-4; Combinatorica
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Architecture & Module Overview

Reusable extremal set-family infrastructure, open conjectures, and polynomial-space dimension
principles live in `PaperLib`, while paper-specific non-shadow polynomials, stability theorems,
Sperner restricted-intersection bounds, and formalization notes counterexamples live in
`Papers/arxiv-2212.07821/`, re-exported via `Papers/arxiv-2212.07821.lean`:

- **Shared Foundations (`PaperLib/Combinatorics/SetFamily/Snevily.lean`)**:
  - Triangular linear independence (`Function.linearIndependent_of_triangular_lt`,
    `Function.linearIndependent_of_triangular_gt`), multilinear intersection and set-difference
    polynomials, and single/two-block polynomial dimension bounds
    (`Finset.card_le_sum_choose_of_linearIndependent_mem`,
    `Finset.card_add_card_le_sum_choose_of_linearIndependent_mem`).
  - Symmetric-difference family translations (`Finset.symmDiffFamily`) and Kleitman odd-diameter
    balls (`Finset.kleitmanOddBallFamily`) with `@[simp]` / `IsLowerSet` / cardinality APIs.
  - Canonical `Prop` formulations of Snevily's 1995 conjecture (`Finset.SnevilyConjectureAt`,
    `Finset.SnevilyConjecture`) and Gao–Liu–Xu's Sperner $L$-intersecting conjecture
    (`Finset.SpernerLIntersectingConjectureAt`, `Finset.SpernerLIntersectingConjecture`), together
    with unconditional cases under standard Lean axioms (`n < 2s - 1` via LYM, `#K ≤ 1` via
    Ray-Chaudhuri–Wilson, `L = range s` with equality rigidity) and implication lemmas.
- **`Papers/arxiv-2212.07821/FranklStability.lean`**:
  - Cube-to-set-family indicator/support bridges between
    `PaperLib/Combinatorics/SetFamily/KleitmanDiameter.lean` (`Finset.hammingBall`,
    `Finset.kleitmanOddBall`) and `Finset.symmDiffFamily` translates of `Finset.powersetCardLe`
    and `Finset.kleitmanOddBallFamily`, specializing Kleitman's 1966 isodiametric theorem (`d = 2k`
    and `d = 2k + 1`), Frankl's 2017 symmetric-difference diameter stability theorem
    (Theorem 1.7), and `[Nontrivial]` attainment witnesses on `Fin 4` and `Fin 5`
    from `KleitmanDiameter.lean`.
- **`Papers/arxiv-2212.07821/SymmetricStability.lean`**:
  - Section 3.1 non-shadow multilinear stability for pairwise symmetric differences `≤ 2k + 1`
    (Claims 3.1–3.3, Theorem 1.8),
    boundary counterexample on `Fin 5` at `k = 2` and sharp repaired Kleitman odd-ball refinement
    under `2 * k + 2 ≤ Fintype.card α` (plus unconditional `k ≤ 1`), comparison with Frankl's odd
    bound for `10 * k ^ 2 ≤ n`, and even-diameter `Option α` reduction.
- **`Papers/arxiv-2212.07821/DifferenceStability.lean`**:
  - Frankl's 1985 restricted set-difference bound and Section 3.2 non-shadow stability for bounded
    set-wise differences (Claims 3.4–3.6, Theorem 1.9),
    asymptotic `(1 - c)` saving, complement-duality remark, and
    Sperner consequences (Corollary 1.10) including counterexamples to unique `powersetCard k univ`
    rigidity and sharp two-layer / rank-oriented / `k = 0` equality characterizations.
- **`Papers/arxiv-2212.07821/RestrictedIntersections.lean`**:
  - Ray-Chaudhuri–Wilson missing-hypothesis counterexample (Theorem 1.1), Hilton–Milner in
    empty-total-intersection form (Theorem 2.1), non-shadow multilinear proof of
    Katona's shadow bound (Theorem 2.4, Claim 2.5), Sperner $L$-intersecting
    bounds and `0 ∈ L` equality rigidity (Theorem 1.4), bounded-rank positive $L$-intersecting
    dichotomy (Theorem 1.5), and eventual resolution of Snevily's conjecture
    (Corollary 1.6).

---

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Module | Lean Declaration(s) |
|:--- |:--- |:--- |
| Theorem 1.1 (ll. 118–120) | `LinearAlgebra.lean`, `RestrictedIntersections.lean` | `Finset.card_le_choose_of_sized_isIntersectingOf`, `Papers.arxiv_2212_07821.exists_counterexample_rcw_missing_upper_bound` |
| Conjecture 1.2 & known cases (ll. 125–133) | `Snevily.lean`, `LinearAlgebra.lean` | `Finset.SnevilyConjectureAt`, `Finset.SnevilyConjecture`, `Finset.snevilyConjectureAt_of_card_le_one`, `Finset.card_le_sum_choose_of_isIntersectingOf`, `Finset.snevilyConjectureAt_range`, `Finset.snevilyConjectureAt_of_le_two_mul_add_one` |
| Conjecture 1.3 & implication (ll. 135–139) | `Snevily.lean` | `Finset.SpernerLIntersectingConjectureAt`, `Finset.SpernerLIntersectingConjecture`, `Finset.snevilyConjectureAt_of_spernerLIntersectingConjectureAt`, `Finset.snevilyConjecture_of_spernerLIntersectingConjecture` |
| Theorem 1.4 & sharpness (ll. 141–144, 420–445) | `RestrictedIntersections.lean` | `Papers.arxiv_2212_07821.card_le_sum_choose_pred_of_isAntichain_isIntersectingOf`, `Papers.arxiv_2212_07821.card_singletons_eq_sum_choose_pred`, `Papers.arxiv_2212_07821.card_le_choose_of_zero_mem_isAntichain_isIntersectingOf`, `Papers.arxiv_2212_07821.card_eq_choose_iff_of_zero_mem_isAntichain_isIntersectingOf` |
| Theorem 1.5 (ll. 147–149, 446–456) | `RestrictedIntersections.lean` | `Papers.arxiv_2212_07821.isTriviallyTIntersecting_or_card_le_of_pos_isAntichain`, `Papers.arxiv_2212_07821.isTriviallyTIntersecting_or_card_le_of_sup_card_eq`, `Papers.arxiv_2212_07821.exists_pos_sum_choose_sub_two_le_choose_sub`, `Papers.arxiv_2212_07821.exists_pos_nontrivial_branch_le_mul_pow` |
| Corollary 1.6 (ll. 153–155) | `RestrictedIntersections.lean` | `Papers.arxiv_2212_07821.eventually_snevilyConjectureAt`, `Papers.arxiv_2212_07821.exists_card_le_choose_of_forall_card_mem_isIntersectingOf` |
| Kleitman's theorem (ll. 158–166) | `KleitmanDiameter.lean`, `FranklStability.lean`, `Snevily.lean` | `Finset.card_le_kleitmanBallBound_of_card_symmDiff_le`, `Papers.arxiv_2212_07821.card_le_sum_choose_of_forall_card_symmDiff_le_two_mul`, `Papers.arxiv_2212_07821.card_le_two_mul_sum_choose_pred_of_forall_card_symmDiff_le_odd`, `Finset.kleitmanOddBallFamily`, `Finset.card_kleitmanOddBallFamily` |
| Theorem 1.7 (ll. 169–175) | `KleitmanDiameter.lean`, `FranklStability.lean` | `Finset.card_le_kleitmanStability_even_of_card_symmDiff_le`, `Finset.card_le_kleitmanStability_odd_of_card_symmDiff_le`, `Papers.arxiv_2212_07821.card_le_frankl_even_of_forall_card_symmDiff_le`, `Papers.arxiv_2212_07821.card_le_frankl_odd_of_forall_card_symmDiff_le` |
| Theorem 1.8 & remarks (ll. 181–186, 300–350) | `SymmetricStability.lean` | `Papers.arxiv_2212_07821.card_le_or_exists_subset_symmDiffFamily_powersetCardLe_succ`, `Papers.arxiv_2212_07821.exists_counterexample_symmetricStability_fin_five`, `Papers.arxiv_2212_07821.exists_subset_kleitmanOddBallFamily_or_card_le`, `Papers.arxiv_2212_07821.card_le_or_exists_subset_kleitmanOddBallFamily`, `Papers.arxiv_2212_07821.exists_subset_kleitmanOddBallFamily_or_card_le_of_le_one`, `Papers.arxiv_2212_07821.two_mul_sum_choose_sub_le_frankl_odd_of_ten_mul_sq_le`, `Papers.arxiv_2212_07821.card_le_sum_choose_succ_sub_of_forall_card_symmDiff_le_two_mul` |
| Frankl difference bound (ll. 193–195) | `DifferenceStability.lean` | `Papers.arxiv_2212_07821.card_le_sum_choose_of_forall_card_sdiff_mem` |
| Theorem 1.9 & remark (ll. 197–200, 357–395) | `DifferenceStability.lean` | `Papers.arxiv_2212_07821.isTriviallyTIntersecting_or_card_le_of_forall_card_sdiff_le`, `Papers.arxiv_2212_07821.exists_pos_one_sub_mul_choose_of_not_isTriviallyTIntersecting`, `Papers.arxiv_2212_07821.compls_forall_card_sdiff_le_and_sup_card_le` |
| Corollary 1.10 (ll. 203–205, 397–416) | `DifferenceStability.lean` | `Papers.arxiv_2212_07821.exists_card_le_choose_of_isAntichain_forall_card_sdiff_le`, `Papers.arxiv_2212_07821.forall_gt_two_mul_exists_counterexample_sdiff_sperner_eq`, `Papers.arxiv_2212_07821.exists_counterexample_sdiff_sperner_eq_compl`, `Papers.arxiv_2212_07821.exists_counterexample_sdiff_sperner_zero`, `Papers.arxiv_2212_07821.exists_card_eq_choose_iff_of_isAntichain_forall_card_sdiff_le`, `Papers.arxiv_2212_07821.exists_card_eq_choose_iff_of_two_mul_sup_card_le`, `Papers.arxiv_2212_07821.card_eq_one_iff_exists_singleton_of_forall_card_sdiff_eq_zero` |
| Theorem 2.1 (ll. 234–239) | `HiltonMilner.lean`, `RestrictedIntersections.lean` | `Finset.card_le_hiltonMilner_of_sized_intersecting_not_isStarFamily`, `Papers.arxiv_2212_07821.card_le_hiltonMilner_of_sized_intersecting_biInter_empty` |
| Theorem 2.2 (ll. 242–247) | `Mathlib.Combinatorics.SetFamily.LYM` | `Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose` |
| Proposition 2.3 (ll. 251–253) | `Snevily.lean` | `Function.linearIndependent_of_triangular_gt`, `Function.linearIndependent_of_triangular_lt` |
| Theorem 2.4 & Claim 2.5 (ll. 257–278) | `RestrictedIntersections.lean` | `Papers.arxiv_2212_07821.katonaNonShadowForms`, `Papers.arxiv_2212_07821.linearIndependent_katonaNonShadowForms`, `Papers.arxiv_2212_07821.card_le_card_shadow_of_sized_intersecting` |
| Claims 3.1, 3.2, 3.3 (ll. 308–344) | `SymmetricStability.lean` | `Papers.arxiv_2212_07821.evenSymmDiffForm`, `Papers.arxiv_2212_07821.linearIndependent_evenSymmDiffNonShadowForms`, `Papers.arxiv_2212_07821.card_sdiff_eq_and_card_eq_of_even_card_symmDiff_le`, `Papers.arxiv_2212_07821.exists_forall_card_symmDiff_le_succ_of_card_nonShadow_lt` |
| Claims 3.4, 3.5, 3.6 (ll. 368–389) | `DifferenceStability.lean` | `Papers.arxiv_2212_07821.sdiffForm`, `Papers.arxiv_2212_07821.linearIndependent_sdiffNonShadowForms`, `Papers.arxiv_2212_07821.card_eq_and_card_sdiff_eq_of_forall_card_sdiff_le`, `Papers.arxiv_2212_07821.inter_eq_of_card_sdiff_eq_of_card_nonShadow_lt` |

---
