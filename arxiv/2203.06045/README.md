# Integer Sets of Large Harmonic Sum Which Avoid Long Arithmetic Progressions

Formalization in Lean 4 of Alexander Walker, *Integer Sets of Large Harmonic Sum Which Avoid Long Arithmetic Progressions* (`arXiv:2203.06045v2`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Remark 1.3: Non-`3`-Freeness of $\mathcal{K}(\{0, 2, 5\}, 7)$

- **Source location**: `kfree_harmonic_sums_2025.tex`, Section 1, Remark 1.3 (`arXiv:2203.06045v2`; identical in `arXiv:2203.06045v1`).
- **Note**: Remark 1.3 states that there exist `k`-free Kempner sets $\mathcal{K}(S, b)$ for which $S$ is not `k`-free modulo `b`, and offers $\mathcal{K}(\{0, 2, 5\}, 7)$ as an example of a `3`-free Kempner set whose digit set $\{0, 2, 5\}$ is not `3`-free modulo `7`. While $\{0, 2, 5\}$ is indeed not `3`-free modulo `7` (for example, $5, 7, 9 \equiv 5, 0, 2 \pmod 7$), the Kempner set $\mathcal{K}(\{0, 2, 5\}, 7)$ is **not** `3`-free: it contains the `3`-term arithmetic progression $\{19, 133, 247\}$ with common difference $114$, since
  $$19 = 2 \cdot 7 + 5, \qquad 133 = 2 \cdot 7^2 + 5 \cdot 7 + 0, \qquad 247 = 5 \cdot 7^2 + 0 \cdot 7 + 2$$
  all have base-`7` digits exclusively in $\{0, 2, 5\}$.
- **Formal counterexample**: `Papers.arxiv_2203_06045.not_isAPFree_kempnerSet_zero_two_five_seven` (in `Papers/arxiv_2203_06045/ModularAP.lean`), which proves `¬ IsAPFree 3 (kempnerSet ({0, 2, 5} : Set ℕ) 7)` directly on `Set ℕ` using `a = 19` and `d = 114`.
- **Formalized statement**: The existential claim of Remark 1.3 — that there exist $k$, $b \ge 3$, and $0 \in S \subsetneq [0, b - 1]$ such that $\mathcal{K}(S, b)$ is `k`-free while $S$ is not `k`-free modulo `b` — holds and is proved in `Papers.arxiv_2203_06045.exists_isAPFree_kempnerSet_not_isAPModFree` (via `Papers.arxiv_2203_06045.isAPFree_kempnerSet_zero_three_six` and `Papers.arxiv_2203_06045.not_isAPModFree_zero_three_six`), using the `3`-free Kempner set $\mathcal{K}(\{0, 3\}, 6)$ in base `6`.

## Source & Attribution

- **Title**: *Integer Sets of Large Harmonic Sum Which Avoid Long Arithmetic Progressions*
- **Author(s)**: Alexander Walker
- **Copyright**: Copyright © 2025 Alexander Walker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.06045v2 (`arXiv:2203.06045v2`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every numbered definition, proposition, theorem, lemma, and record construction in the compiled `arXiv:2203.06045v2` manuscript `kfree_harmonic_sums_2025.tex` (together with additional explicit constructions retained from the earlier `arXiv:2203.06045v1` preprint `kfree_harmonic_sums_minimal.tex`) is formalized in `namespace Papers.arxiv_2203_06045` under standard Lean axioms:

1. **Definitions & Framework (`Papers/arxiv_2203_06045/Defs.lean`)**:
   - `IsAPFree`, `posAPFreeCollection` ($\mathcal{S}_k$), `IsAPModFree`, `kempnerSet` ($\mathcal{K}(S, b)$), `shiftSet` ($S + c$), `harmonicSum` ($\mathcal{H}(S)$), `maxAPFreeHarmonicSum` ($M_k = \sup_{T \in \mathcal{S}_k} \mathcal{H}(T)$), `kempnerApproxHarmonicSum` (the single-digit heuristic approximation $h_1 / (1 - \#S / b)$ in Section 3 of `arXiv:2203.06045v2`), `branchExtensions`, and `kempnerLogDensity` ($\delta(\mathcal{K}(S, b)) = \log \#S / \log b$, retained from `arXiv:2203.06045v1`).
2. **Modular Arithmetic Progressions & Kempner Sets (`Papers/arxiv_2203_06045/ModularAP.lean`)**:
   - **Proposition 1.1 (`prop:kfree_extension`)**: `isAPModFree_of_isAPFree_of_two_mul_lt` — any `k`-free subset $S \subseteq [0, M]$ is `k`-free modulo `b` for all $b > 2M$.
   - **Theorem 1.2 (`prop:kfree_mod_p_to_kempner`)**: `isAPFree_kempnerSet` (and `isAPFree_kempnerSet_of_subset`) — for $b \ge 3$, $0 \in S \subsetneq [0, b - 1]$, if `S` is `k`-free modulo `b`, then $\mathcal{K}(S, b)$ is `k`-free.
   - **Remark 1.3 (converse failure)**: `exists_isAPFree_kempnerSet_not_isAPModFree` proved via $\mathcal{K}(\{0, 3\}, 6)$ (`isAPFree_kempnerSet_zero_three_six`, `not_isAPModFree_zero_three_six`), together with a formal disproof (`not_isAPFree_kempnerSet_zero_two_five_seven`) of the paper's illustrative example $\mathcal{K}(\{0, 2, 5\}, 7)$ (see `## Formalization Notes`).
   - **Section 3 search invariant**: `isAPModFree_insert_of_mem_branchExtensions`.
3. **Harmonic Sums & Approximation Theorems (`Papers/arxiv_2203_06045/HarmonicSums.lean`)**:
   - **Kempner series convergence**: `summable_harmonic_shiftOne_kempnerSet`.
   - **Theorem 2.1 (`thm:kempner_approximation`)**: `exists_kempnerSet_harmonicSum_gt` — for any $k \ge 2$, any `k`-free set $S$ of positive integers with convergent harmonic series, and any $\varepsilon > 0$, there exists a `k`-free Kempner set $\mathcal{K}$ such that $\mathcal{H}(\mathcal{K} + 1) > \mathcal{H}(S) - \varepsilon$.
   - **Lemma 2.2 (`shift_harmonic`)**: `harmonicSum_shiftSet_eq` — $\sum_{s \in S} \frac{1}{s + n} = \sum_{s \in S} \frac{1}{s} + \sum_{s \notin S,\, s > 0} \frac{n}{s(s + n)} - H_n$ (using `harmonic_eq_tsum_one_div_mul_add`).
4. **Certified Tail Bounds & Concrete Examples (`Papers/arxiv_2203_06045/KempnerBounds.lean`, `Papers/arxiv_2203_06045/KempnerExamples.lean`)**:
   - **Certified geometric block-tail lower bound**: `kempner_harmonic_prefix_plus_tail_le` provides a rigorous lower bound on $\mathcal{H}(\mathcal{K}(S, b) + 1)$ from any finite base-`b` prefix and top-length digit block.
   - **Section 4 (`arXiv:2203.06045v2`, `3`-free Kempner sets)**: `isAPFree_greedy3` ($G_3 = \mathcal{K}(\{0, 1\}, 3) + 1$), `three_lt_harmonicSum_greedy3` ($\mathcal{H}(G_3) > 3$), and `three_lt_maxAPFreeHarmonicSum` ($M_3 > 3$).
   - **Section 5 (`arXiv:2203.06045v2`, Table 1 / `tab:4_free`)**: `isAPFree_S11` ($S_{11}$ in base `11`), `four_point_zero_eight_lt_harmonicSum_S11` ($\mathcal{H}(\mathcal{K}(S_{11}, 11) + 1) > 4.08$), `isAPFree_S55` (the `21`-digit base-`55` record set $S_{55}$), `four_point_three_two_lt_harmonicSum_S55` ($\mathcal{H}(\mathcal{K}(S_{55}, 55) + 1) > 4.32$), and `four_point_three_two_lt_maxAPFreeHarmonicSum_four` ($M_4 > 4.32 > 4.3$, surpassing the Gerver–Ramsey heuristic bound). (Full multi-digit decimal approximations of $\mathcal{H}(\mathcal{K}(S, b) + 1)$ computed via the Baillie–Schmelzer Mathematica implementation are certified here up to the rigorous lower bounds above.)
   - **Introduction & Section 6 (`arXiv:2203.06045v2`, `10`-free record construction)**: `isAPFree_S77` (`55`-digit base-`77` record set $S_{77}$ yielding a `10`-free shifted Kempner set $\mathcal{K}(S_{77}, 77) + 1 \in \mathcal{S}_{10}$).
   - **Additional constructions retained from `arXiv:2203.06045v1` (`kfree_harmonic_sums_minimal.tex`)**: `isAPFree_S82` (base-`82` `16`-digit `3`-free set from `v1` `tab:3_free`), `isAPFree_S61` (`44`-digit base-`61` `10`-free set from `v1` Section 6), `isAPFree_S37` (`10`-digit base-`37` `3`-free set from `v1` `tab:density`), and `kempnerLogDensity_greedy3_lt_S37` ($\delta(\mathcal{K}(\{0, 1\}, 3)) = \log 2 / \log 3 < 7/11 < \log 10 / \log 37 = \delta(\mathcal{K}(S_{37}, 37))$).
