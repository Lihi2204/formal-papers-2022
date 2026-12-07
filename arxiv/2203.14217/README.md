# Realization of Zero-Divisor Graphs of Finite Commutative Rings as Threshold Graphs (`arXiv:2203.14217v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Rameez Raja and Samir Ahmad Wagay, *Realization of zero-divisor graphs of finite commutative rings as threshold graphs* (`arXiv:2203.14217v2`, submitted `2022-03-27`, compiled TeX source `Realization__Revised_.tex`).

## Source & Attribution

- **Title**: *Realization of zero-divisor graphs of finite commutative rings as threshold graphs*
- **Author(s)**: Rameez Raja, Samir Ahmad Wagay
- **Copyright**: Copyright © 2022 Rameez Raja, Samir Ahmad Wagay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.14217 (`arXiv:2203.14217v2`, submitted `2022-03-27`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled definitions, examples, figures, intermediate lemmas, propositions, theorems, and corollaries in `Realization__Revised_.tex` are formalized faithfully in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` types (`SimpleGraph`, `SimpleGraph.beckZeroDivisorGraph`, `SimpleGraph.IsThresholdGraph`, `SimpleGraph.subst`, `Matrix.IsEquitablePartition`, `Polynomial` / `MvPolynomial` ideal quotients, `ZMod`, `IsLocalRing`, `IsArtinianRing`), with the three boundary and ring-coefficient discrepancies in the source text documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).
- **Note on source proof indexing**: In the informal proof of Theorem 8 (`Realization__Revised_.tex:783`), the orbit index bounds write `(p - 1)/2` and `(p + 1)/2` as though `p` were odd, whereas the theorem statement holds for every prime `p` including `p = 2` (for which $\Gamma(\mathbb{Z}_2[x]/(x^2)) \cong K_{1, 3}$); `thm8_part1_isThresholdGraph` proves the result uniformly for every prime `p`.

## Module Map

### Supporting Reusable `PaperLib` Modules

- `PaperLib/Combinatorics/SimpleGraph/AlternatingThreshold.lean`: Alternating 4-cycles (`SimpleGraph.IsAlternatingFourCycle`, `SimpleGraph.HasAlternatingFourCycle`), equivalence with induced embeddings of `pathGraph 4`, `cycleGraph 4`, and `twoK2Graph`, the Chvátal–Hammer / Mahadev–Peled characterization (`SimpleGraph.isThresholdGraph_iff_not_hasAlternatingFourCycle`), binary creation sequences (`SimpleGraph.creationGraph`, `SimpleGraph.isThresholdGraph_iff_exists_iso_creationGraph`), and thresholdness of star graphs (`SimpleGraph.isThresholdGraph_starGraph`).
- `PaperLib/Combinatorics/SimpleGraph/BeckZeroDivisor.lean`: Beck's zero-divisor graph (`SimpleGraph.beckZeroDivisorGraph`), Anderson–Livingston embedding (`SimpleGraph.zeroDivisorGraphEmbeddingBeck`), functoriality under `MulEquiv`, `RingEquiv`, and injective `RingHom`, universal `0`, connectivity, radius `1`, diameter dichotomy (`1` vs. `2`), and star/threshold structure under `NoZeroDivisors`.

### Paper Modules (`Papers/arxiv_2203_14217/`)

Root import umbrella: `Papers/arxiv_2203_14217.lean`.

1. **`Preliminaries.lean`** (Sections 1 & 2.1):
   - Beck zero-divisor graph properties (`zero_isUniversal_beckZDG`, `beckZDG_connected`, `beckZDG_radius_eq_one`, `beckZDG_one_le_eccent`, `beckZDG_eccent_le_two`, `beckZDG_ediam_le_two`, `beckZDG_diam_le_two`) and finite-field star threshold theorem (`beckZDG_iso_completeBipartite_of_finiteField`, `beckZDG_isThreshold_of_finiteField`).
   - General equitable partition matrix `equitablePartitionMatrix` (Eq. `(1)`) and Figure 1 threshold graph `fig1Graph` (`0^4 1^3 0^2 1`, `fig1Quotient`, `fig1_isEquitablePartition`, `fig1Quotient_charpoly`, `fig1Graph_charpoly`, `fig1Graph_charpoly_roots_count_zero`, `fig1Graph_charpoly_roots_count_neg_one`).
   - Generalized join API (`generalizedJoin_adj_*`, `generalizedJoinIso`, `generalizedJoin_modularPartition_iso`) and proper-divisor quotient graph `upsilonGraph` (`upsilonGraphEmbeddingZeroDivisor`, `upsilonGraphEmbeddingBeck`, `upsilonPrimePowerIso`).
2. **`PrimePowerOrbits.lean`** (Section 2.2):
   - Congruence strata `primePowStratum p α i` in `ZMod (p ^ α)`, disjointness, cardinalities `(p ^ (α - i)).totient`, and total sum `p ^ α`.
   - Adjacency characterization (`lemma2_adj_iff_le_add`, `lemma2_adj_iff_le_add_all`), induced subgraph dichotomy (`lemma3_induce_eq_top_or_bot`), `(2, 1)` counterexample (`lemma3_counterexample_two_one`), and sharp repair (`lemma3_iff_repaired`, `lemma3_iff_repaired_k`).
   - Modular generalized-join decomposition (`obs2_1_generalizedJoin_iso`) and concrete `ZMod 27` example (`ex4_card_strata`, `ex4_strata_induce`, `ex4_zmod27_generalizedJoin_iso`).
   - Automorphism group orbits (`graphAutSubgroup`), `(2, 1)` and `(2, 2)` counterexamples (`orbit_counterexample_two_one`, `orbit_counterexample_two_two`), and repaired characterization (`aut_stabilizes_primePowStratum`, `aut_transitive_on_primePowStratum`, `aut_orbits_primePow_iff`, `orbit_graphAutSubgroup_eq_primePowStratum`).
3. **`LocalRingExamples.lean`** (Section 3, Figures 3–4):
   - Threshold isomorphism class (`R_z8_x2_2x`, `R_z4_x3_repaired`, `R_z2_xy`) with local-ring proofs (`isLocalRing_*`), graph isomorphisms (`iso_z8_z4_x3_repaired`, `iso_z8_z2_xy`), thresholdness (`isThresholdGraph_*`), and order-8 counterexample `not_iso_z2_x3_z8_x2_2x`.
   - Non-threshold isomorphism class (`R_z4_x2`, `R_z2_x2_y2`, `R_z4_xy_2`) with graph isomorphisms (`iso_z4_x2_z2_x2_y2`, `iso_z4_x2_z4_xy_2`), explicit `twoK2Graph` embedding (`twoK2_embedding_z4_x2`), and non-thresholdness (`not_isThresholdGraph_*`).
4. **`LocalRings.lean`** (Section 3, Theorems 7, 8, Corollary 9):
   - Exact ideal membership, ring cardinality, local-ring proofs, and connected threshold theorems for `ℤ_{p^α}[x] / (x², p x)` (`thm7_*`), `ℤ_p[x] / (x^p)` (`thm8_part1_*`), `ℤ_p[x, y] / (x³, x y, y²)` (`thm8_part2_*`), `ℤ_{p²}[x] / (p x, x² - p)` (`thm8_part3_*`, combined in `thm8_isThresholdGraph`), and `ℤ_{p^α}` (`cor9_zmod_prime_pow_isLocalRing`, `cor9_zmod_prime_pow_isThresholdGraph`).
5. **`ReducedAndMixed.lean`** (Section 3, Theorems 5, 6, Lemma 10, Theorem 11):
   - Mahadev–Peled criterion (`thm5_isThresholdGraph_iff_not_hasAlternatingFourCycle`, `thm5_isThresholdGraph_iff_isEmpty_forbidden`).
   - Reduced finite commutative ring classification (`thm6_prod_fields_iff`, `thm6_pi_fields_iff`, `thm6_reduced_ring_iff`, `thm6_reduced_ring_iff_zmod`).
   - Products of `r ≥ 2` non-field local rings (`lem10_prod_local_not_threshold`, `lem10_prod_two_local_not_threshold`), mixed Artinian rings (`thm11_mixed_not_threshold`), full finite Artinian classification (`nonLocal_finite_commRing_isThresholdGraph_iff`, `finite_commRing_not_isThresholdGraph_iff`, `finite_commRing_isThresholdGraph_iff`), and non-vacuity witnesses (`witness_*`).

## Formalization Notes

Three claims in `Realization__Revised_.tex` admit finite counterexamples under the paper's stated hypotheses; each is disproved and sharply repaired in Lean:

1. **Automorphism orbits of `Γ(ℤ_{p^α})`** (`Realization__Revised_.tex:179, 204, 254`): fails at `(p, α) = (2, 1)` (`orbit_counterexample_two_one`) and `(2, 2)` (`orbit_counterexample_two_two`); repaired under `(p, α) ≠ (2, 1), (2, 2)` (`aut_orbits_primePow_iff`, `orbit_graphAutSubgroup_eq_primePowStratum`).
2. **Induced stratum completeness biconditional** (`Realization__Revised_.tex:280–282`): fails at `(p, α, k, i) = (2, 1, 1, 0)` (`lemma3_counterexample_two_one`); repaired under `(p, α) ≠ (2, 1)` (`lemma3_iff_repaired`, `lemma3_iff_repaired_k`).
3. **Order-8 ring `ℤ₂[x] / (x³, 2x², 2x)`** (`Realization__Revised_.tex:418`): has cardinality `8 ≠ 16` (`card_z2_x3`, `not_iso_z2_x3_z8_x2_2x`); repaired over `ℤ₄` as `ℤ₄[x] / (x³, 2x², 2x)` (`iso_z8_z4_x3_repaired`).

See [Formalization Notes](#formalization-notes) for mathematical details.

### Formalization Errata: `arXiv:2203.14217v2`

This document records the statement discrepancies encountered while formalizing Rameez Raja and Samir Ahmad Wagay, *Realization of zero-divisor graphs of finite commutative rings as threshold graphs* (`arXiv:2203.14217v2`, initial submission `2022-03-27`, compiled source `Realization__Revised_.tex`). Each entry below is supported by a compiling disproof under the paper's standing assumptions and a proved sharp repair under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Automorphism Orbits of $\Gamma(\mathbb{Z}_{p^\alpha})$ (`Realization__Revised_.tex:179, 204, 254`)

- **Compiled claim**: For any prime $p$ and integer $\alpha \ge 1$, the prime-power congruence strata $\mathcal{O}_{\alpha, p^i} = \{p^i b \bmod p^\alpha \mid b \in \mathbb{Z},\; \gcd(b, p) = 1\}$ ($0 \le i \le \alpha$) are the exact orbits of the automorphism-group action $\mathrm{Aut}(\Gamma(\mathbb{Z}_{p^\alpha})) \times \mathbb{Z}_{p^\alpha} \to \mathbb{Z}_{p^\alpha}$.
- **Discrepancy**: The claim fails at $(p, \alpha) = (2, 1)$ and $(p, \alpha) = (2, 2)$ because of vertex degree degeneracies in $\Gamma(\mathbb{Z}_2)$ and $\Gamma(\mathbb{Z}_4)$:
  - In $\Gamma(\mathbb{Z}_2) \cong K_2$, the vertices $0 \in \mathcal{O}_{1, 2}$ and $1 \in \mathcal{O}_{1, 1}$ are both of degree $1$ and are swapped by a graph automorphism, merging $\mathcal{O}_{1, 1}$ and $\mathcal{O}_{1, 2}$ into a single orbit $\{0, 1\}$.
  - In $\Gamma(\mathbb{Z}_4) \cong K_{1, 3}$ (star centered at $0$, since $2 \cdot 1 \ne 0$, $2 \cdot 3 \ne 0$, and $2 \cdot 2 = 0$ is a self-product that produces no loop), the vertices $1 \in \mathcal{O}_{2, 1}$ and $2 \in \mathcal{O}_{2, 2}$ are both leaves of degree $1$ and are swapped by a graph automorphism, merging $\mathcal{O}_{2, 1} = \{1, 3\}$ and $\mathcal{O}_{2, 2} = \{2\}$ into a single orbit $\{1, 2, 3\}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2203_14217.orbit_counterexample_two_one` (`Papers/arxiv_2203_14217/PrimePowerOrbits.lean`)
  - `Papers.arxiv_2203_14217.orbit_counterexample_two_two` (`Papers/arxiv_2203_14217/PrimePowerOrbits.lean`)
- **Sharp repair**: Excluding $(p, \alpha) = (2, 1)$ and $(p, \alpha) = (2, 2)$, the vertex degrees on distinct strata are strictly increasing in $i$, so every graph automorphism preserves each stratum and acts transitively on it. Proved in `Papers.arxiv_2203_14217.aut_stabilizes_primePowStratum`, `Papers.arxiv_2203_14217.aut_transitive_on_primePowStratum`, `Papers.arxiv_2203_14217.aut_orbits_primePow_iff`, and `Papers.arxiv_2203_14217.orbit_graphAutSubgroup_eq_primePowStratum`.

---

### 2. Induced Subgraph Completeness Biconditional in Lemma 3 (`Realization__Revised_.tex:280–282`)

- **Compiled claim**: For a prime $p$, integer $\alpha \ge 1$ written as $\alpha = 2k$ or $\alpha = 2k - 1$, and $i \in \{0, \dots, \alpha - 1\}$, the induced subgraph $\Gamma(\mathcal{O}_{\alpha, p^i})$ is the complete graph $K_{\phi(p^\alpha / p^i)}$ if and only if $i \ge k$.
- **Discrepancy**: At $(p, \alpha) = (2, 1)$, taking $k = 1$ gives $\alpha = 2k - 1 = 1$ and $i = 0 < k$, yet $\phi(2^{1 - 0}) = 1$, so $|\mathcal{O}_{1, 1}| = 1$ and $\Gamma(\mathcal{O}_{1, 1}) = K_1 = \overline{K}_1$ is complete (trivial 1-vertex graph) even though $i \not\ge k$.
- **Lean counterexample**: `Papers.arxiv_2203_14217.lemma3_counterexample_two_one` (`Papers/arxiv_2203_14217/PrimePowerOrbits.lean`).
- **Sharp repair**: For all primes $p$, $\alpha \ge 1$, and $i < \alpha$, the induced subgraph $\Gamma(\mathcal{O}_{\alpha, p^i})$ is unconditionally isomorphic to either $K_{\phi(p^{\alpha - i})}$ or $\overline{K}_{\phi(p^{\alpha - i})}$ (`Papers.arxiv_2203_14217.lemma3_induce_eq_top_or_bot`), and excluding $(p, \alpha) = (2, 1)$ yields the sharp biconditional $\Gamma(\mathcal{O}_{\alpha, p^i}) = \top \iff \alpha \le 2i \iff i \ge k$ (`Papers.arxiv_2203_14217.lemma3_iff_repaired`, `Papers.arxiv_2203_14217.lemma3_iff_repaired_k`).

---

### 3. Ring Order in the Local-Ring Isomorphism Class (`Realization__Revised_.tex:418`)

- **Compiled claim**: Section 3 states that relabeling vertices of $\Gamma(\mathbb{Z}_8[x] / (x^2, 2x))$ by elements of $\mathbb{Z}_2[x] / (x^3, 2x^2, 2x)$ gives isomorphic copies of the same zero-divisor graph.
- **Discrepancy**: Over $\mathbb{Z}_2$, the scalar $2$ vanishes identically, so the ideal $(x^3, 2x^2, 2x)$ simplifies to $(x^3)$ and the quotient ring $\mathbb{Z}_2[x] / (x^3, 2x^2, 2x) \cong \mathbb{Z}_2[x] / (x^3)$ has order $2^3 = 8$, whereas $\mathbb{Z}_8[x] / (x^2, 2x)$ has order $8 \cdot 2 = 16$. Consequently, their zero-divisor graphs have unequal numbers of vertices and cannot be isomorphic.
- **Lean counterexample**:
  - `Papers.arxiv_2203_14217.card_z2_x3` (`Nat.card R_z2_x3 = 8`)
  - `Papers.arxiv_2203_14217.card_z8_x2_2x` (`Nat.card R_z8_x2_2x = 16`)
  - `Papers.arxiv_2203_14217.not_iso_z2_x3_z8_x2_2x` (`IsEmpty (beckZeroDivisorGraph R_z2_x3 ≃g beckZeroDivisorGraph R_z8_x2_2x)`)
- **Sharp repair**: Replacing $\mathbb{Z}_2$ with $\mathbb{Z}_4$ gives the order-16 local ring $\mathbb{Z}_4[x] / (x^3, 2x^2, 2x)$ (`Papers.arxiv_2203_14217.R_z4_x3_repaired`), whose Beck zero-divisor graph is explicitly isomorphic to $\Gamma(\mathbb{Z}_8[x] / (x^2, 2x))$ (`Papers.arxiv_2203_14217.iso_z8_z4_x3_repaired`) and therefore threshold (`Papers.arxiv_2203_14217.isThresholdGraph_z4_x3_repaired`), matching the third ring $\mathbb{Z}_2[x, y] / (x^3, xy, y^2)$ (`Papers.arxiv_2203_14217.iso_z8_z2_xy`).
