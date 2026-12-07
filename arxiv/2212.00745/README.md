# Multithreshold Multipartite Graphs with Small Parts (`arXiv:2212.00745`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Teeradej Kittipassorn** and **Thanaporn Sumalroj**, *Multithreshold multipartite graphs with small parts*, `arXiv:2212.00745` (*Discrete Mathematics*, DOI: `10.1016/j.disc.2024.113979`).

## Scope

Every definition, construction, lemma, proposition, theorem, and corollary in `main.tex` is formalized in `namespace Papers.arxiv_2212_00745` on canonical `Mathlib` and `PaperLib` carriers (`SimpleGraph.completeEquipartiteGraph`, `SimpleGraph.completeMultipartiteGraph`, `SimpleGraph.IsKThresholdRep`, `SimpleGraph.IsKThresholdGraph`, `SimpleGraph.thresholdNumber`, and `LinearIndependent ℚ`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture hypotheses.

## Shared `PaperLib` Modules Used

- `PaperLib.Combinatorics.SimpleGraph.Multithreshold`: `k`-threshold representations (`SimpleGraph.IsKThresholdRep`), `k`-threshold graphs (`SimpleGraph.IsKThresholdGraph`), threshold number (`SimpleGraph.thresholdNumber`), Jamison–Sprague finiteness bound `Θ(G) ≤ (|V|.choose 2)`, equivalence `Θ(G) ≤ 1 ↔ G.IsThresholdGraph`, and the Jamison–Sprague complement dichotomy `{Θ(G), Θ(Gᶜ)} ⊆ {2k, 2k + 1}`.
- `PaperLib.LinearAlgebra.LinearIndependent.RealInterval`: existence of `ℚ`-linearly independent real tuples and strictly increasing sequences inside any nonempty open interval `(a, b) ⊂ ℝ` (`Real.exists_linearIndependent_mem_Ioo_fin`, `Real.exists_strictMono_linearIndependent_mem_Ioo`).

## Module Map (`Papers/arxiv_2212_00745/`)

| Module | Contents |
|:--- |:--- |
| `Basic.lean` | Complement dichotomy (`complement_dichotomy`), threshold pair colors (`pairThresholdColor`), triangle color multisets (`triColorMultiset`), rainbow uniqueness (`noTwoSameColor_compl`, `noTwoSameColor_completeEquipartite`), and double-color `{i, j, j}` / `{i, l, l}` impossibility (`keyLowerBound_compl`, `keyLowerBound_completeEquipartite`). |
| `ChenHao.lean` | Multipartite upper bound `Θ(K_{m_1,...,m_n}) ≤ 2n`, Chen–Hao's theorem (`chenHao`: `Θ(K_{m_1,...,m_n}) = 2n - 2` and `Θ(K_{m_1,...,m_n}ᶜ) = 2n - 1` for `n ≥ 2` and `m_i ≥ n + 1`), unconditional resolution of the Jamison–Sprague conjecture (`jamisonSprague_of_chenHao`), `Θ(K_{n×1}) = 1`, and `Θ(K_{n×2}) ≤ 3`. |
| `IntervalSeparation.lean` | Ordered and unordered pairwise-disjoint closed-interval criteria for `(2m)`-, `(2m - 1)`-, and complementary `(2m)`-threshold representations (`isKThresholdGraph_even_of_disjoint_Icc`, `isKThresholdGraph_odd_of_disjoint_Icc`, `isKThresholdGraph_compl_even_of_disjoint_Icc`). |
| `K3Bounds.lean` | Palette counting bounds, `maxOfN_compl` and `maxOfN_completeEquipartite` for `nK_3` and `K_{n×3}`, Puleo's cubic bound `n ≤ Θ(nK_3) ^ 3` (`puleo_compl_three_cube_bound`), and extreme-color uniqueness (`nocolorK3_compl`, `nocolorK3_completeEquipartite_first`, `nocolorK3_completeEquipartite_last`). |
| `K3Assign.lean` | Triangle rank inversion (`triangleRanksOfSums`), `{a_1, ..., a_m}`-assignments (`IsThreeSetAssignment`, `exists_threeSetAssignment_of_le`), and edge/nonedge rank-sum separation (`enotNE_compl`, `enotNE_completeEquipartite`). |
| `K3Theorem.lean` | Threshold jump sequences `p_m = m + m.choose 3 + 2` and `q_m = m + m.choose 3 + 1`, exact threshold numbers of `K_{n×3}` (`mainTheoremK3_i`, `thresholdNumber_three_eq`) and `nK_3` (`mainTheoremK3_ii`, `thresholdNumber_compl_three_eq`), concrete evaluations `n ∈ {1..6}`, `jamisonSprague_of_k3`, and sharpness `not_jamisonSprague_of_k3_three`. |
| `K4Bounds.lean` | `k4Bound m = m + (m / 2).choose 3 + ((m + 1) / 2).choose 3`, lower/upper rainbow-triangle dichotomy (`exists_triangle_mem_lower_or_upper`), `lemK4_compl` and `lemK4_completeEquipartite`, and extreme-color uniqueness (`nocolorK4_compl`, `nocolorK4_completeEquipartite_first`, `nocolorK4_completeEquipartite_last`). |
| `K4Matchings.lean` | Matching-sum assignments on `K_4` and `E_4` (`k4RanksOfMatchings`, `assign_tfae`, `assign_iff`), orientation symmetries and flip non-isomorphism (`k4RanksOfMatchings_flip_perm_iff`), and the rational linear independence sum-parity lemma (`sum_int_coeff_even_of_linearIndependent_pairSum`). |
| `K4Assign.lean` | Canonical `(A, B)` and `(A, B, ε)` rank assignments (`abSize`, `abEpsSize`, `abRanks`, `abEpsRanks`), Types I–IV block partition, cross-sum parity (`abEpsTypeII_cross_sum`), and vertex-rank / intra-block pair-sum classification. |
| `K4Lifting.lean` | Monotone block-lifting embeddings `abLift` and `abEpsLift` adjoining extreme Type I blocks (`abLastIa`, `abLastIb`, `abEpsLastIa`, `abEpsLastIb`). |
| `K4ZeroShift.lean` | Basis distinctness (`a_inj`, `b_inj`, `a_ne_b`, `mem_range_ab_ne_half_N`) and zero-shift (`ε = 0`) cross-block rank-sum avoidance across all ten pairs of block types I–IV (`abEpsRanks_cross_notMem_zero`). |
| `K4Separation.lean` | Full `0 < ε < 1` interval separation (`exists_abEpsRanks_separated`) and rank-sum separation for `(A, B)` and `(A, B, ε)` assignments on `nK_4` and `K_{n×4}` (`enotNEK4_i`–`enotNEK4_iv`). |
| `K4Constructions.lean` | All six upper-bound threshold representations for `nK_4` (`isKThresholdGraph_compl_four_even_of_le`, `isKThresholdGraph_compl_four_odd`) and `K_{n×4}` (`isKThresholdGraph_completeEquipartite_four_even`). |
| `K4Theorem.lean` | Threshold jump sequences `s_m = k4Bound m + 2` and `t_m = k4Bound m + 1`, exact threshold numbers of `K_{n×4}` (`mainTheoremK4_i`, `thresholdNumber_four_eq`) and `nK_4` (`mainTheoremK4_ii`, `thresholdNumber_compl_four_eq`), concrete evaluations `n ∈ {1..7}`, `jamisonSprague_of_k4`, and combined `{3, 4}`-part resolution `jamisonSprague_of_k3_and_k4`. |

## Source & Attribution

- **Title**: *Multithreshold multipartite graphs with small parts*
- **Author(s)**: Teeradej Kittipassorn, Thanaporn Sumalroj
- **Copyright**: Copyright © 2024 Teeradej Kittipassorn, Thanaporn Sumalroj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.00745 (`arXiv:2212.00745v1`); DOI: https://doi.org/10.1016/j.disc.2024.113979; Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
