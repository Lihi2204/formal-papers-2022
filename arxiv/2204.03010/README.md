# Poset Ramsey Number $R(P, Q_n)$. I. Complete Multipartite Posets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author:** Christian Winter
- **Title:** *Poset Ramsey number $R(P, Q_n)$. I. Complete multipartite posets*
- **Source:** `arXiv:2204.03010v1` (published in *Order* **41** (2024), 401–409,
  DOI `10.1007/s11083-023-09636-8`)

## Source & Attribution

- **Title**: *Poset Ramsey number $R(P,Q_n)$. I. Complete multipartite posets*
- **Author(s)**: Christian Winter
- **Copyright**: Copyright © 2022 Christian Winter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.03010 (`arXiv:2204.03010v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Overview

This package provides a Lean 4 formalization of every theorem, lemma, corollary, and poset
construction in `arXiv:2204.03010v1`, strictly isolated inside `namespace Papers.arxiv_2204_03010`
and built directly on canonical `PaperLib` carriers (`Order.FanPoset`, `Order.CoFanPoset`,
`Order.DiamondPoset`, `Order.AntichainPoset`, `Order.OrdinalSum`, and `Order.posetRamsey₂`).

For a finite poset $P$ and the $n$-dimensional Boolean lattice $Q_n = \mathrm{Finset}\,(\mathrm{Fin}\,n)$
ordered by subset inclusion, the off-diagonal poset Ramsey number $R(P, Q_n)$ is modeled by
`Order.posetRamsey₂ P (Finset (Fin n))`, the smallest dimension $N \in \mathbb{N}$ such that every
blue/red coloring $\chi : \mathrm{Finset}\,(\mathrm{Fin}\,N) \to \mathrm{Bool}$ admits either a
blue (`false`) induced copy $P \hookrightarrow_o Q_N$ or a red (`true`) induced copy
$Q_n \hookrightarrow_o Q_N$.

The main mathematical results formalized here are:

1. **Main complete multipartite upper bound (Theorem 1, ):**
   For $\ell_n \ge 1$ with $\ell_n = o(\log_2 n)$ and layer sizes $t_{n, 1}, \dots, t_{n, \ell_n} \ge 1$
   with $\max_i t_{n, i} = n^{o(1)}$, there exist sequences $\varepsilon_1(n), \varepsilon_2(n) \to 0$
   such that for all $n \ge 2$,
   $$R(K_{t_{n, 1}, \dots, t_{n, \ell_n}}, Q_n)
     \le n \left(1 + \frac{2 + \varepsilon_1(n)}{\log_2 n}\right)^{\ell_n}
     \le n + \frac{(2 + \varepsilon_2(n))\, \ell_n\, n}{\log_2 n}$$
   (`Papers.arxiv_2204_03010.posetRamsey₂_completeMultipartitePoset_le`, together with the
   unrestricted `ℕ`-parameter `n^{o(1)}` form
   `Papers.arxiv_2204_03010.posetRamsey₂_completeMultipartitePoset_le_of_rpow`, the eventual
   fixed-$\varepsilon$ form
   `Papers.arxiv_2204_03010.posetRamsey₂_completeMultipartitePoset_eventually_le`, the $n + o(n)$
   corollary `Papers.arxiv_2204_03010.posetRamsey₂_completeMultipartitePoset_sub_isLittleO`,
   fixed-poset $O(n / \log_2 n)$ corollaries
   `Papers.arxiv_2204_03010.posetRamsey₂_completeMultipartitePoset_const_le` and
   `Papers.arxiv_2204_03010.posetRamsey₂_completeMultipartitePoset_const_sub_isBigO`, and the
   recovery of the Grósz–Methuku–Tompkins upper bound for $Q_2 \simeq_o K_{1, 2, 1}$ in
   `Papers.arxiv_2204_03010.posetRamsey₂_finset_fin_two_le`).
2. **Spindle, diamond, and fork upper bounds (Theorem 2, , and Corollary 3,
   , ):**
   Via the red-$Q_n$ versus blue-prefix-chain dichotomy, two pigeonhole arguments over all $k!$
   linear orderings of a $k$-element ground set, and Dilworth's chain-partition theorem, if
   $2 \le s$, $r + t \le k$, and $2^{(r + t)(n + k)} (s - 1)^{k + 1} < k!$, then
   $R(S_{r, s, t}, Q_n) \le n + k$
   (`Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_le_add_of_lt_factorial`).
   For $1 \le r_n + t_n$, $r_n + t_n = o(\sqrt{\log_2 n})$, and $1 \le s_n = n^{o(1)}$, this yields
   $$R(S_{r_n, s_n, t_n}, Q_n) \le n + \frac{(1 + o(1))(r_n + t_n) n}{\log_2 n}$$
   (`Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_le` and
   `Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_le_of_rpow`), and for unrestricted
   $r_n, t_n \ge 0$ (including the antichain boundary case $r_n + t_n = 0$; see
   `## Formalization Notes` below) it yields
   `Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_le_general`. Specializing to
   $(1, s, 1)$ (`Order.DiamondPoset`) and $(1, s, 0)$ (`Order.CoFanPoset`) gives the $s$-diamond
   and $s$-fork bounds
   $$R(D_s, Q_n) \le n + \frac{(2 + o(1)) n}{\log_2 n}, \qquad
     R(V_s, Q_n) \le n + \frac{(1 + o(1)) n}{\log_2 n}$$
   (`Papers.arxiv_2204_03010.posetRamsey₂_diamondPoset_and_coFanPoset_le`).
3. **Prefix-chain dichotomy and poset gluing (Lemma 4, , Lemma 5,
   , and Corollary 6, ):**
   Product decomposition $\mathcal{I}_{\le}(X \cup Y) \simeq_o \mathcal{I}_{\le}(X) \times
   \mathcal{I}_{\le}(Y)$, the red-$Q_n$ versus blue-prefix-chain dichotomy
   (`Papers.arxiv_2204_03010.exists_red_cube_or_blue_prefixChainEmbedding`), amalgamation of posets
   $P_1 \between P_2$ with a unique maximal element in $P_1$ and a unique minimal element in $P_2$
   (`Papers.arxiv_2204_03010.GluedUniqueExtremalPoset`), and the recursive and submultiplicative
   gluing bounds
   $$R(P_1 \between P_2, Q_n) \le R(P_1, Q_{R(P_2, Q_n)}), \qquad
     R(P_1 \between P_2, Q_n) \le f_1(n) f_2(n) n$$
   (`Papers.arxiv_2204_03010.posetRamsey₂_gluedUniqueExtremalPoset_le` and
   `Papers.arxiv_2204_03010.posetRamsey₂_gluedUniqueExtremalPoset_le_mul`).
4. **Trivial versus non-trivial multipartite posets, duality, and Section 4 remarks:**
   Exact chain evaluation $R(K_{1, \dots, 1}, Q_n) = n + \ell - 1$
   (`Papers.arxiv_2204_03010.posetRamsey₂_completeMultipartitePoset_ones`), antichain bounds
   $n \le R(K_t, Q_n) \le n + \alpha(t)$ via Sperner's central-binomial threshold
   (`Papers.arxiv_2204_03010.posetRamsey₂_completeMultipartitePoset_singleton_bounds`), induced
   $K_{1, 2}$ or $K_{2, 1}$ containment, $n + \frac{n}{15 \log_2 n}$ lower bound, and exact
   $n + \Theta(n / \log_2 n)$ asymptotics for fixed non-trivial multipartite posets
   (`Papers.arxiv_2204_03010.le_posetRamsey₂_of_isNontrivial`,
   `Papers.arxiv_2204_03010.add_div_logb_le_posetRamsey₂_of_isNontrivial`,
   `Papers.arxiv_2204_03010.posetRamsey₂_completeMultipartitePoset_const_sub_isTheta`),
   Boolean-complement duality $R(K_{1, s}, Q_n) = R(K_{s, 1}, Q_n)$
   (`Papers.arxiv_2204_03010.posetRamsey₂_completeMultipartitePoset_pair_comm`), the disjoint
   partition of $Q_3$ into induced copies of $K_{1, 3}$ and $K_{3, 1}$
   (`Papers.arxiv_2204_03010.disjoint_range_finsetFinThreeLower_upper`,
   `Papers.arxiv_2204_03010.range_finsetFinThreeLower_union_upper`), and
   $R(K_{1, 3}, Q_n) = R(K_{3, 1}, Q_n) = n + \Theta(n / \log_2 n)$
   (`Papers.arxiv_2204_03010.posetRamsey₂_one_three_and_three_one_le`,
   `Papers.arxiv_2204_03010.posetRamsey₂_one_three_and_three_one_sub_isTheta`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Contents |
| :--- | :--- | :--- |
| Umbrella | `Papers/arxiv_2204_03010.lean` | Public re-export of all paper modules |
| Sections 1 & 4 (complete multipartite posets) | `Papers/arxiv_2204_03010/Defs.lean` | $K_{t_1, \dots, t_\ell}$ (`CompleteMultipartitePoset`), lexicographic chain blow-up, non-triviality ($K_{1,2}$/$K_{2,1}$), and canonical isomorphisms with chains, antichains, `Order.FanPoset`, `Order.CoFanPoset`, `Order.DiamondPoset`, and $Q_2$ |
| Sections 1 & 3 (spindles) | `Papers/arxiv_2204_03010/SpindleDefs.lean` | $(r, s, t)$-spindles $S_{r, s, t}$ (`SpindlePoset`), constructor calculus, embedding characterization, and specializations to chains, antichains, diamonds, and `Order.CoFanPoset` |
| Section 3 (alternating auxiliary posets) | `Papers/arxiv_2204_03010/AltMultipartite.lean` | Alternating $(2\ell + 1)$-partite posets $K_{1, T, \dots, 1, T, 1}$ (`AltMultipartitePoset`), odd-layer embeddings, and glued ordinal-sum recursion |
| Sections 1, 2 & 4 (duality & trivial/non-trivial bounds) | `Papers/arxiv_2204_03010/Duality.lean` | Boolean complementation duality, reversal invariance, chain and Sperner $\alpha(t)$ antichain bounds, non-trivial $K_{1, 2}$ / $K_{2, 1}$ reduction, and $Q_3 = K_{1, 3} \sqcup K_{3, 1}$ partition |
| Section 2 (prefix chains & poset gluing) | `Papers/arxiv_2204_03010/Preliminaries.lean` | Lemma 4, unique-extremal poset gluing $P_1 \between P_2$ (`GluedUniqueExtremalPoset`), Lemma 5, Corollary 6, and non-vacuity witnesses |
| Sections 1 & 3 (combinatorial spindle bounds) | `Papers/arxiv_2204_03010/SpindleCombinatorial.lean` | Pigeonhole–Dilworth spindle bound, factorial estimate $(k / e)^k < k!$, quantitative threshold, and uniform antitone diamond multiplier |
| Sections 1 & 3 (asymptotic spindle, diamond & fork bounds) | `Papers/arxiv_2204_03010/Spindle.lean` | $S_{0, 2, 0}$ boundary counterexample, Theorem 2, Corollary 3, and $S_{2, 5, 3}$ / growing-spindle witnesses |
| Sections 1, 3 & 4 (complete multipartite bounds) | `Papers/arxiv_2204_03010/Multipartite.lean` | Inductive poset gluing on $K_{1, T, \dots, 1, T, 1}$, Theorem 1, $n + o(n)$ and fixed-poset corollaries, $Q_2$ and $K_{1, 3}$ / $K_{3, 1}$ specializations, and $K_{3, 4, 2}$ / growing-multipartite witnesses |

## Formalization Notes

### Boundary Case $r = t = 0$ and Proof Scaling in Theorem 2

- **Source location (`arXiv:2204.03010v1`):** `Ramsey_multipartite-preprint.tex:224-239` (Section 1,
  definition of $S_{r, s, t}$ and Theorem 2 ) and
  `Ramsey_multipartite-preprint.tex:383-403` (Section 3, proof of Theorem 2).
- **Observation:** Theorem 2 permits all non-negative integers $r, t \ge 0$ with
  $r + t = o(\sqrt{\log_2 n})$ and $1 \le s = n^{o(1)}$, and states
  $$R(S_{r, s, t}, Q_n) \le n + \frac{(1 + o(1))(r + t) n}{\log_2 n}.$$
  When both chain lengths vanish ($r = t = 0$), the spindle $S_{0, s, 0}$ is an $s$-element
  antichain and the second summand vanishes identically for every error sequence
  $\varepsilon : \mathbb{N} \to \mathbb{R}$, reducing the right-hand side to $n$. For the
  $2$-element antichain $S_{0, 2, 0}$ (which satisfies $1 \le s$, $r + t = o(\sqrt{\log_2 n})$,
  and $\log_2 s = o(\log_2 n)$), every $n \in \mathbb{N}$ satisfies $R(S_{0, 2, 0}, Q_n) = n + 2 > n$.
  In addition, inside the factorial claim in Section 3 (`Ramsey_multipartite-preprint.tex:385, 399`),
  the auxiliary excess $\delta = \frac{2(r + 1)}{\log_2 n}(\log_2 \log_2 n + r + t)$ scales by
  $r + 1$ rather than $r + t + 1$; when $r = 0$ and $t \to \infty$ with $t = o(\sqrt{\log_2 n})$,
  the subtracted term $\frac{c n}{\log_2 n}(\log_2 \log_2 n + r + t + \log_2 e)$ exceeds $\delta n$
  once $t > 2$. Replacing $r + 1$ by $r + t + 1$ in $\delta$ makes the estimate hold uniformly for
  all $r, t$ with $1 \le r + t$ and $r + t = o(\sqrt{\log_2 n})$.
- **Formalized counterexample (standard Lean axioms):**
  - `Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_zero_two_zero`
    (`Papers/arxiv_2204_03010/SpindleCombinatorial.lean`) proves
    `posetRamsey₂ (SpindlePoset 0 2 0) (Finset (Fin n)) = n + 2` for every `n : ℕ`.
  - `Papers.arxiv_2204_03010.spindlePoset_zero_two_zero_counterexample`
    (`Papers/arxiv_2204_03010/Spindle.lean`) verifies that $(r_n, s_n, t_n) = (0, 2, 0)$ satisfies
    all standing hypotheses of Theorem 2 while refuting the multiplicative bound both pointwise for
    every $\varepsilon : \mathbb{N} \to \mathbb{R}$ and $n \in \mathbb{N}$ and eventually as
    $n \to \infty$.
- **Sharp formalized statements (`Papers/arxiv_2204_03010/Spindle.lean`):**
  1. Under the sharp non-degenerate condition $1 \le r_n + t_n$,
     `Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_le`,
     `Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_le_of_rpow`, and
     `Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_eventually_le` prove the exact
     multiplicative bound $R(S_{r_n, s_n, t_n}, Q_n) \le n + \frac{(1 + \varepsilon_n)(r_n + t_n) n}{\log_2 n}$
     with $\varepsilon_n \to 0$. All downstream results in the paper — Corollary 3 ($D_s = S_{1, s, 1}$,
     $V_s = S_{1, s, 0}$) and Theorem 1 (which applies Theorem 2 only to $K_{1, t, 1} = D_t$) — have
     $r + t \ge 1$ and hold verbatim without modification.
  2. For unrestricted $r_n, t_n \ge 0$ (including $r_n + t_n = 0$),
     `Papers.arxiv_2204_03010.posetRamsey₂_spindlePoset_le_general` establishes
     $$R(S_{r_n, s_n, t_n}, Q_n) \le
       n + \frac{\bigl((1 + \varepsilon_1(n))(r_n + t_n) + \varepsilon_2(n)\bigr) n}{\log_2 n}$$
     with $\varepsilon_1(n), \varepsilon_2(n) \to 0$, combining the $r_n + t_n \ge 1$ bound with the
     antichain estimate $R(S_{0, s, 0}, Q_n) \le n + 2 \lceil \log_2 s \rceil$ at $r_n + t_n = 0$.
