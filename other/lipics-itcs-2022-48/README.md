# Larger Corner-Free Sets from Combinatorial Degenerations

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2022.48`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 (`v4.36.0`) formalization of Matthias Christandl, Omar Fawzi, Hoang Ta, and Jeroen Zuiddam, *"Larger Corner-Free Sets from Combinatorial Degenerations"* (`lipics-itcs-2022-48`, LIPIcs ITCS 2022). All definitions and theorems are formalized inside `namespace Papers.lipics_itcs_2022_48` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `admit`, zero `native_decide`, and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Larger Corner-Free Sets from Combinatorial Degenerations*
- **Author(s)**: Matthias Christandl, Omar Fawzi, Hoang Ta, and Jeroen Zuiddam
- **Copyright**: Copyright © Matthias Christandl, Omar Fawzi, Hoang Ta, and Jeroen Zuiddam (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2022-48`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48; LIPIcs ITCS 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

The formalization is organized into eight cohesive modules re-exported by `Papers/lipics_itcs_2022_48.lean`:

- `Papers/lipics_itcs_2022_48/Hypergraph.lean`: Directed `k`-uniform hypergraphs (`DirectedUniformHypergraph`), diagonal-augmented support `Φ_H`, adjacency tensor `A_H`, strong product `G ⊠ H`, strong power `H^{⊠ n}`, independent sets, independence number `α(H)`, Shannon capacity `Θ(H)`, supermultiplicativity, Fekete convergence (`tendsto_shannonCapacity`), and `Θ(H^{⊠ d}) = Θ(H)^d`.
- `Papers/lipics_itcs_2022_48/CombinatorialDegeneration.lean`: Combinatorial degenerations `IsCombDegen`, the parameter `β(H)`, Remark 27 bound `α(H^{⊠ n}) ≥ |S|^n / (n + 1)^{|S|}`, the combinatorial degeneration method (`Θ(H) ≥ β(H)`), integer linear programming equivalence (`exists_ilpMaxVal_eq_betaParam`), the acyclic set method (`assocDigraph`, `IsAcyclicSet`), and the full-capacity characterization for finite directed graphs (`shannonCapacity_eq_card_iff_combDegen`).
- `Papers/lipics_itcs_2022_48/Corner.lean`: Corner-free sets (connected to Mathlib's `CornerFree` and `ThreeAPFree`), `k`-corner hypergraphs `kCornerHypergraph`, corner coloring numbers `c_∠(G)` and `c_{k,∠}(G)`, `(k + 1)`-player Number-on-Forehead (NOF) communication protocols for `Eval` (reusing `Cslib.Communication.NOF.*`), Proposition 16, Lemma 17, Lemma 18, and Remark 20.
- `Papers/lipics_itcs_2022_48/CornerBounds.lean`: Probabilistic lower bounds for `r_{k,∠}(G^n)`, `Θ(H_{cor, G})`, and `D_{k+1}(Eval_{G^n})` (Proposition 19, Theorems 6 and 7), explicit acyclic set on `𝔽_2`, explicit combinatorial degenerations over `𝔽_3` (Theorem 25, Theorem 4) and `𝔽_2^2`, `𝔽_2^3` (Theorem 26, Theorem 3), and formalization note counterexample witnesses.
- `Papers/lipics_itcs_2022_48/Tensor.lean`: `k`-tensors over a field `K` (bridged to `Cslib.Tensor` for `k = 3`), restriction order `f' ≤ f`, subrank `Q(f)`, tensor rank `R(f)`, asymptotic subrank `Q̃(f)` with Fekete convergence, slice rank `SR(f)` and Tao's upper bound `Q(f) ≤ SR(f)` / `Q̃(f) ≤ SR̃(f)`, and Example 32.
- `Papers/lipics_itcs_2022_48/InducedMatching.lean`: Matchings, induced matchings `IsInducedMatching`, induced matching number `Q_IM(Φ)`, asymptotic induced matching number `Q̃_IM(Φ)` with Fekete convergence, Lemma 33 (`Θ(H) ≤ Q̃_IM(Φ_H) ≤ Q̃(A_H)`), and Strassen's tightness predicate `IsTight` (Definition 34).
- `Papers/lipics_itcs_2022_48/StrassenTypes.lean`: Entropy inequalities (reusing `CslibFrontier.Probability.Entropy`), Strassen's upper bound (`strassen_upper_bound`), multinomial type-class bounds, empirical distribution rounding, and permutation fiber helpers.
- `Papers/lipics_itcs_2022_48/Strassen.lean`: Full proof of Strassen's theorem on tight 3-tensors (`strassen_asympInducedMatchingNum_tight`, Theorem 35), tightness of `Φ_{H_{cor, G}}` (Theorem 36), `Q̃_IM(H_{cor, G}) = |G|^2` (Corollary 37), and explicit large induced matchings in `H_{cor, G}^{⊠ n}` (Theorem 8).

## Theorem & Definition Mapping

| Paper Item | Lean Declaration (`Papers.lipics_itcs_2022_48.*`) | Module |
| :--- | :--- | :--- |
| Definitions 9–12 (`H`, `⊠`, `α`, `Θ`) | `DirectedUniformHypergraph`, `strongProd`, `strongPow`, `IsIndepSet`, `indepNum`, `shannonCapacity` | `Hypergraph` |
| Proposition 13 (`s^{1/n} ≤ Θ(H) ≤ |V|`) | `rpow_le_shannonCapacity_and_le_card` | `Hypergraph` |
| Lemma 14 (`r_∠(G^n) = α(H_{cor, G}^{⊠ n})`) | `cornerHypergraphPowIso`, `cornerFreeNum_pow_eq_indepNum_strongPow` | `Corner` |
| Example 15 (`H_{cor, 𝔽_2}`) | `example15Hypergraph`, `example15_iso` | `Corner` |
| Proposition 16 (`c_∠(G^n)` bounds) | `cornerColorNum_bounds` | `Corner` |
| Lemma 17 (`D_3(Eval_H)` vs `log₂ c_∠(H)`) | `lemma17_eval_bounds`, `logb_kCornerColorNum_le_nof_kEval`, `nof_kEval_le_clog_kCornerColorNum` | `Corner` |
| Lemma 18 (`p^n r_3(𝔽_p^n) ≤ r_∠(𝔽_p^n)`) | `card_mul_threeAPFreeNum_le_cornerFreeNum`, `lemma18_threeAP_le_cornerFree`, `threeAPFreeNum_zmod3_pow_eq_indepNum_cap` | `Corner` |
| Proposition 19 (`Θ(H_{cor, G}) ≥ |G|^{3/2}`) | `shannonCapacity_cornerHypergraph_ge` | `CornerBounds` |
| Remark 20 & Theorem 7 (`k`-corners & `Eval`) | `kCornerFreeNum_pow_eq_indepNum_strongPow`, `kCornerColorNum_bounds`, `remark20_kCornerFreeNum_ge`, `shannonCapacity_kCornerHypergraph_ge`, `theorem7_nof_kEval_upper` | `Corner`, `CornerBounds` |
| Theorem 6 (`3`-player probabilistic bounds) | `theorem6_probabilistic_corner_and_eval` | `CornerBounds` |
| Definition 21 & Example 22 (`Ψ ⊵ Φ`) | `IsCombDegen`, `example22_combDegen` | `CombinatorialDegeneration` |
| Theorems 5 & 23, Remark 27 (`Θ(H) ≥ |S|`) | `DirectedUniformHypergraph.card_pow_div_le_indepNum_strongPow`, `DirectedUniformHypergraph.card_le_shannonCapacity_of_combDegen` | `CombinatorialDegeneration` |
| Definition 24 & ILP (1) (`β(H)`) | `DirectedUniformHypergraph.betaParam`, `DirectedUniformHypergraph.betaParam_le_shannonCapacity`, `DirectedUniformHypergraph.exists_ilpMaxVal_eq_betaParam` | `CombinatorialDegeneration` |
| Theorem 25 & Theorem 4 (`G = 𝔽_3`) | `theorem25_beta_zmod3`, `theorem4_zmod3_bounds` | `CornerBounds` |
| Theorem 26 & Theorem 3 (`G = 𝔽_2`) | `theorem26_beta_zmod2_sq`, `theorem26_beta_zmod2_cube`, `theorem3_zmod2_bounds` | `CornerBounds` |
| Definitions 28, Lemma 30, Theorem 29 (acyclic sets) | `DirectedUniformHypergraph.assocDigraph`, `DirectedUniformHypergraph.induce`, `DirectedUniformHypergraph.IsAcyclicSet`, `DirectedUniformHypergraph.isCombDegenSubset_of_isAcyclicSet`, `DirectedUniformHypergraph.card_le_shannonCapacity_of_isAcyclicSet`, `example15_acyclicSet`, `shannonCapacity_cornerHypergraph_zmod2_ge_three` | `CombinatorialDegeneration`, `CornerBounds` |
| Theorem 31 (`Θ(G) = |V| ↔ E ∪ Δ_V ⊵ Δ_V`) | `DirectedUniformHypergraph.shannonCapacity_eq_card_iff_combDegen` | `CombinatorialDegeneration` |
| Section 3.1 & Example 32 (subrank & slice rank) | `KTensor.IsRestriction`, `KTensor.subrank`, `KTensor.asympSubrank`, `KTensor.sliceRank`, `KTensor.asympSliceRank`, `KTensor.subrank_le_sliceRank`, `KTensor.asympSubrank_le_asympSliceRank`, `KTensor.example32_restriction` | `Tensor` |
| Section 3.2 & Lemma 33 (`Θ ≤ Q̃_IM ≤ Q̃`) | `IsMatching`, `IsInducedMatching`, `inducedMatchingNum`, `asympInducedMatchingNum`, `lemma33_shannonCapacity_le_asympInducedMatchingNum_le_asympSubrank` | `InducedMatching` |
| Definition 34 & Theorem 35 (tightness & Strassen) | `IsTight`, `strassen_asympInducedMatchingNum_tight` | `InducedMatching`, `Strassen` |
| Theorem 36, Corollary 37, Theorem 8 (induced matching barrier) | `cornerHypergraph_support_isTight`, `corollary37_corner_asympInducedMatchingNum`, `theorem8_corner_inducedMatching_rate` | `Strassen` |

## Formalization Notes

During formalization, six minor boundary conditions and typographic omissions in the source text were noted and handled explicitly:

1. **Nontriviality and `n ≥ 1` in Proposition 16**: The upper bound `c_∠(G^n) ≤ c · n |G|^{2n} log |G| / r_∠(G^n)` in Proposition 16 omits the tacit hypotheses `|G| ≥ 2` and `n ≥ 1`. When `G` is the trivial group (`|G| = 1`, so `log₂ |G| = 0`), the printed right-hand side vanishes for every constant `c : ℝ` while `c_∠(G^n) = 1`; this is witnessed by `Papers.lipics_itcs_2022_48.prop16_trivial_group_counterexample`. The repaired formal statement `Papers.lipics_itcs_2022_48.cornerColorNum_bounds` adds `[Nontrivial G]` and `1 ≤ n` with explicit constant `c = 4`.
2. **Missing ceiling in Lemma 17**: Lemma 17 states `D_3(Eval_{G^n}) ≤ 2 + log₂(c_∠(G^n))` without taking the ceiling of `log₂(c_∠(G^n))`. Because protocol bit-length is an integer, the formalization `Papers.lipics_itcs_2022_48.lemma17_eval_bounds` proves the exact repaired chain `log₂(c_∠(H)) ≤ D_3(Eval_H) ≤ ⌈log₂(c_∠(H))⌉ + 2 ≤ 3 + log₂(c_∠(H))`.
3. **Missing exponent `k` in Remark 20**: The displayed inequality in Remark 20 writes `|G|^{k n} / r_{k,∠}(G^n) ≤ c_{k,∠}(G^n) ≤ n k |G|^n log |G| / r_{k,∠}(G^n)` with `|G|^n` instead of `|G|^{k n}` in the upper bound. Already at `k = 2`, `n = 2`, `G = ZMod 3`, the lower bound numerator `3^4 = 81` strictly exceeds `2 · 2 · 3^2 · log₂ 3`, as verified by `Papers.lipics_itcs_2022_48.remark20_missing_k_exponent_counterexample`. The repaired theorem `Papers.lipics_itcs_2022_48.kCornerColorNum_bounds` carries the intended `|G|^{k n}` factor.
4. **Additive constants in the `Eval` NOF protocol (Remark 20 & Theorem 7)**: The informal protocol description in Remark 20 writes `k + c_{k,∠}(G^n)` bits instead of `⌈log₂ c_{k,∠}(G^n)⌉ + k` bits, and Theorem 7 omits additive rounding / `-log₂ k` constants. Our protocol formalization `Papers.lipics_itcs_2022_48.nof_kEval_le_clog_kCornerColorNum` and `Papers.lipics_itcs_2022_48.nof_kEval_toNat_le_add_logb` proves the sharp bound `D_{k+1}(Eval_H) ≤ ⌈log₂ c_{k,∠}(H)⌉ + k ≤ k + 1 + log₂ c_{k,∠}(H)`, and `Papers.lipics_itcs_2022_48.theorem7_nof_kEval_upper` gives the explicit `+ k + 2` bound for general `k ≥ 1, n ≥ 1`.
5. **3-AP progressions in characteristic `2` in Lemma 18**: Lemma 18 informally describes a 3-AP in `G` as a three-element set `{x, x + λ, x + 2λ}` (`λ ≠ 0`). Over `𝔽_2` (`2λ = 0`), every `{x, x + λ, x + 2λ}` has cardinality at most `2`, so literal avoidance of three-element progressions fails to imply `|𝔽_2| · r_3(𝔽_2) ≤ r_∠(𝔽_2)` (`2 · 2 = 4 > 2`), witnessed by `Papers.lipics_itcs_2022_48.lemma18_distinct_three_elem_counterexample_zmod2`. Formalizing 3-AP-freeness via Mathlib's `ThreeAPFree` (`a + c = 2b → a = c`) agrees with avoiding three-element progressions in every odd-order abelian group (`Papers.lipics_itcs_2022_48.threeAPFree_iff_no_three_step`) and makes `Papers.lipics_itcs_2022_48.lemma18_threeAP_le_cornerFree` true for every `p ≥ 1`.
6. **Uniformity `k ≥ 2` in Lemma 33**: For `k = 1`, `Q̃_IM(Φ_H) ≤ Q̃(A_H)` requires at least two tensor legs so that `Q(⟨r⟩) = r`; accordingly `Papers.lipics_itcs_2022_48.lemma33_shannonCapacity_le_asympInducedMatchingNum_le_asympSubrank` states `Θ(H) ≤ Q̃_IM(Φ_H) ≤ Q̃(A_H)` under `2 ≤ k` (all corner hypergraphs have `k = 3`).
