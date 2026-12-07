# Robust Sylvester–Gallai Type Theorem for Quadratic Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shir Peleg and Amir Shpilka, *"Robust Sylvester-Gallai type theorem for
quadratic polynomials"* (`arXiv:2202.04932`, 2022), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Robust Sylvester-Gallai type theorem for quadratic polynomials*
- **Author(s)**: Shir Peleg, Amir Shpilka
- **Copyright**: Copyright © 2022 Shir Peleg, Amir Shpilka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.04932 (`arXiv:2202.04932v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

The root entry point is [`Papers/arxiv_2202_04932.lean`](Papers/arxiv_2202_04932/), re-exporting
16 self-contained modules under `namespace Papers.arxiv_2202_04932`:

| Module | Paper Section / Contents | Key Declarations |
| :--- | :--- | :--- |
| `DesignMatrix.lean` | Complex isotropic position & DSW `(q, k, t)`-design matrix rank bound | `exists_complex_isotropic_weights_ge`, `IsDesignMatrix`, `designMatrix_nullity_le` |
| `RobustSG.lean` | §1 / §3 Linear robust Sylvester–Gallai: Definition 1.1 (`def:delta-SGConf`), Theorem 1.2 (`thm:DSW`) | `PairwiseLinIndep`, `IsDeltaSGVectors`, `IsDeltaSGConfig`, `dsw_robust_sg_vectors`, `dsw_robust_sg` |
| `RobustSGLinear.lean` | §3 Linear subspace & bipartite SG: Theorem 3.1 (`thm:lin-rob-space`), Claim 3.2 (`cla:case-1-cut`), Claim 2.16 (`cla:linear-spaces-intersaction`), Lemma 5.28 (`lem:3-are-V`) | `robust_sg_mod_subspace`, `bipartite_robust_sg_vectors`, `bipartite_robust_sg_affine`, `finrank_inf_or_sup_two_dim_subspaces`, `sup_three_subspaces_eq_of_finrank_le_four` |
| `LinearForms.lean` | §2.1 Homogeneous linear/quadratic forms, `idealOf`, `polySubalg`, `quadInSubspace`, `perpSpace`, `restrictPerp`, Definition 2.2 (`def:mod-form`), Observation 2.3 (`fact:ufd`) | `LinearForms`, `QuadForms`, `idealOf`, `polySubalg`, `quadInSubspace`, `restrictPerp`, `isPrime_idealOf`, `ufd_mod_linear` |
| `QuadraticRank.lean` | §2.2 Quadratic rank `rank_s` (Definition 2.4 `def:rank-s`), minimal linear space `Lin(Q)` (Claim 2.5 `cla:irr-quad-span`, Definition 2.6 `def:MS`), irreducibility equivalence | `sRank`, `minSpace`, `minSpaceSet`, `sRank_eq_rank_quadMatrix`, `minimal_rep_span_eq_minSpace`, `finrank_quadInSubspace_le`, `irreducible_iff_two_le_sRank` |
| `QuadraticClaims.lean` | §2.2 Claims 2.8–2.9, Corollary 2.10, Claims 2.11, 2.13–2.15 (`cla:rank-mod-space`, `cla:ind-rank`, `cla:intersection`, `cla:rank-2-in-V`, `cla:lin-rank-r-U`, `cla:lin-rank-r`, `cla:case-rk1-gen`) | `sRank_restrictPerp_ge`, `sRank_add_mul_disjoint`, `span_inter_pos_of_mul_add_mul_eq_mul`, `intersection_counterexample_zero`, `span_inter_ne_bot_of_minSpace_mul_sub_mul_le`, `rank_two_in_V_counterexample_dep`, `exists_subspace_minSpace_le_of_sRank_le_add_quad`, `exists_subspace_minSpace_le_of_sRank_le`, `case_rk1_gen` |
| `ProjectionMap.lean` | §2.3 Projection map `T_{α, V}` (`def:proj`), measure-zero zero sets, Claim 2.20 (`cla:z-map-rank`) | `zVar`, `unitCube`, `projMap`, `volume_aeval_eq_zero`, `sRank_projMap_ge`, `exists_linIndep_unitCube_avoiding` |
| `ProjectionMapBounds.lean` | §2.3 Claims 2.18, 2.19, 2.21 (`cla:res-z-ampping`, `cla:still-indep`, `cla:z-map-dimension`) | `projMap_common_factor_mem_z`, `projMap_linearIndependent_ae`, `finrank_minSpaceSet_le_of_projMap`, `finrank_minSpaceSet_le_of_projMap_zero` |
| `StructureTheorem.lean` | §1.1 & Appendix: Shpilka's structure theorem, Theorem 1.13 (`thm:structure`) | `StructureCaseI`, `StructureCaseII`, `StructureCaseIII`, `shpilka_structure_theorem` |
| `StructureStrong.lean` | §4 Claim 4.1 (`cla:case3-strong`), Claim 4.2, and Claim 4.3 (`cla:ideal-V`) | `mem_ideal_of_mem_radical_pair_of_mem_polySubalg`, `structure_case_iii_strong` |
| `StructureUnique.lean` | §4 Corollary 4.4 (`cor:unique-T`) and Corollary 4.10 (`cor:case-3-strong`) | `unique_radical_third_of_subspace`, `unique_radical_third`, `shpilka_structure_theorem_strong`, `case_3_strong_counterexample_reducible` |
| `PartitionQ2.lean` | §1 / §5 PSG configs (Definition 1.3 `def:PSG-condition`, Definition 1.8 `def:delta-PSG-condition`), `obs:graph`, Claim 5.5 (`cla:edge-removal`), Claim 5.6 (`cla:Q_2-dim`), Claims 5.21–5.24 (`cla:case_rk1-dim`, `cla:sizeI`, `cla:b_2b3`, `cla:IfarV`) | `SatisfiesPSG`, `IsPSGConfig`, `IsDeltaPSGConfig`, `card_psgNeighborsI_sdiff_le`, `exists_case_rk1_cover`, `case_rk1_dim_counterexample_small`, `exists_partQ2_cover` |
| `PartitionBounds.lean` | §5.2–5.3 (`rem:4-2-dim`, Claim 5.7 `cla:VforP3`, Claim 5.8 `cla:Iexists`, Claim 5.25 `cla:case2-ideal`, Claim 5.27 `cla:3-case3`, Claim 5.29 `cla:2nd-proc`) | `structureCaseIII_minSpace_bounds`, `exists_case2_ideal_cover`, `exists_partQ3_ideal`, `exists_subspace_and_high_rank_basis` |
| `Section5Cut.lean` | §5.4 Four-way partition (`eq:Q_v`–`eq:J_ideal`), `obs:cut-case-1`, Claims 5.14–5.16 (`cla:C-unique`, `cla:J-unique`, `cla:C,J-large`), projection linearization | `LRV`, `LRIdealV`, `HRV`, `HRIdealV`, `obs_cut_case_1_part1`, `obs_cut_case_1_part2`, `claim_C_unique_part1`, `claim_C_unique_part2`, `claim_J_unique`, `claim_CJ_large` |
| `DecreaseCIdeal.lean` | §5.4 Claims 5.17–5.18 (`cla:decreaseCideal`, `cla:B2`) | `bipartite_extract_B1`, `claim_decrease_C_ideal` |
| `MainTheorem.lean` | §5.4 Claims 5.19–5.20 (`cla:decreaseJideal`), Theorem 1.9 (`thm:psg-robust`), and non-vacuity witness | `claim_decrease_J_ideal`, `robust_psg_quadratic`, `robust_psg_quadratic_nonvacuous` |

## Main Result

`Papers.arxiv_2202_04932.robust_psg_quadratic` establishes Theorem 1.9 (`thm:psg-robust`)
unconditionally under standard Lean axioms: there exists a universal constant `C > 0` such that for
every `n : ℕ`, every `δ ∈ (0, 1]`, and every finite `δ`-PSG configuration `𝒬` of pairwise linearly
independent irreducible homogeneous quadratic polynomials over `ℂ`,
$$\dim_{\mathbb{C}}(\mathrm{span}_{\mathbb{C}}(\mathcal{Q})) \le \frac{C}{\delta^{16}}$$
(in fact proved with `O(1 / δ¹²)` growth bounded above by `10²⁵ / δ¹⁶` for `0 < δ ≤ 1`).
`Papers.arxiv_2202_04932.robust_psg_quadratic_nonvacuous` constructs an unconditional
non-degenerate witness inhabiting all hypotheses of `robust_psg_quadratic` on four pairwise linearly
independent irreducible quadratic polynomials in `ℂ[x₀, x₁, x₂]`.

## Formalization Notes

During formalization of `arXiv:2202.04932v1` (`main-amir.tex`), four intermediate helper claims
required minor sharpened side conditions to hold literally as stated; in each case a compiling
counterexample to the unguarded statement is included under standard Lean axioms, the repaired
helper claim is proved in full, and every downstream result (including `robust_psg_quadratic`,
Theorem 1.9 / `thm:psg-robust`) holds unconditionally:

1. **Nonzero linear factors in Corollary 2.10 (`cla:intersection`)**:
   Corollary 2.10 states that if linear forms `a, b, c, d, e, f` satisfy `a * b + c * d = e * f`,
   then `dim(span {a, b} ∩ span {c, d}) > 0`. When `c = 0` (or `d = 0`), the product `c * d`
   vanishes identically so `a * b + c * d = a * b` already factors as a product of two linear forms
   even when `span {a, b} ∩ span {c, d} = {0}`.
   `Papers.arxiv_2202_04932.intersection_counterexample_zero` exhibits a concrete counterexample
   with `c = 0`, and `Papers.arxiv_2202_04932.span_inter_pos_of_mul_add_mul_eq_mul` proves the
   repaired corollary under the nondegeneracy condition `c ≠ 0 ∧ d ≠ 0`.

2. **Linear independence in Claim 2.11 (`cla:rank-2-in-V`)**:
   Claim 2.11 states that if linear forms `a, b, c, d` and a subspace `V` of linear forms satisfy
   `a * b - c * d ≠ 0` and `Lin(a * b - c * d) ⊆ V`, then `span {a, b} ∩ V ≠ {0}`. When `a` and
   `b` are linearly dependent, this fails: taking `V = span {x₀}`, `a = b = x₁`, `c = x₁ + x₀`,
   and `d = x₁ - x₀` yields `x₁² - (x₁ + x₀)(x₁ - x₀) = x₀² ≠ 0` with
   `Lin(x₀²) = span {x₀} ⊆ V`, yet `span {x₁} ∩ span {x₀} = {0}`.
   `Papers.arxiv_2202_04932.rank_two_in_V_counterexample_dep` verifies this counterexample, and
   `Papers.arxiv_2202_04932.span_inter_ne_bot_of_minSpace_mul_sub_mul_le` proves the repaired claim
   under `LinearIndependent ℂ ![a, b]`.

3. **Irreducibility and scalar factors in Corollary 4.10 (`cor:case-3-strong`)**:
   Corollary 4.10 omits the irreducibility hypothesis on `B` (and nonzero rescaling scalars on
   `B, C`) present in Claim 4.1 (`cla:case3-strong`). Without irreducibility of `B`,
   `A = x₀ x₂ + x₁ x₃` (irreducible, `dim Lin(A) = 4`), `B = x₀ x₁` (reducible), and
   `C = x₀ x₂` satisfy `C² ∈ ⟨A, B⟩`, fail Cases (i) and (ii) and `Lin(A) ⊆ Lin(B)`, yet
   `cA • A ≠ ℓ₁ a + ℓ₂²` for any linear forms `ℓ₁, ℓ₂, a` and `cA ≠ 0` by comparing minimal-space
   dimension (`4 > 3`). This is verified in
   `Papers.arxiv_2202_04932.case_3_strong_counterexample_reducible`, and
   `Papers.arxiv_2202_04932.shpilka_structure_theorem_strong` proves the repaired corollary for
   irreducible `A, B`.

4. **Threshold `1 < δ * |ℬ|` in Claim 5.21 (`cla:case_rk1-dim`)**:
   In the proof of Claim 5.21, the bucket-counting step uses `δ |ℬ| - 1 > (δ / 2) |ℬ|`, which
   requires `1 < δ * |ℬ|`. When `δ = 1` and `|ℬ| = 1`, taking `ℬ = {x₀ x₁ + x₂ x₃}` and
   `𝒜 = {x₀ x₁ + x₂ x₃ + x_{t+4}² | 0 ≤ t ≤ M}` gives pairwise linearly independent irreducible
   quadratics where every `Q ∈ 𝒜` satisfies Case (ii) with all of `ℬ` while
   `dim(span 𝒜) = M + 1` is arbitrarily large; this is proved in
   `Papers.arxiv_2202_04932.case_rk1_dim_counterexample_small`. Adding `1 < δ * |ℬ|` repairs
   `Papers.arxiv_2202_04932.exists_case_rk1_cover`, and the downstream Claim 5.6
   (`exists_partQ2_cover`, `cla:Q_2-dim`) and Theorem 1.9 (`robust_psg_quadratic`,
   `thm:psg-robust`) hold unconditionally because the complementary regime `(δ / 100) * |𝒬| ≤ 1`
   immediately gives `|𝒬| ≤ 100 / δ`.

Additionally, in Section 5.4 (Claims 5.17–5.18, `cla:decreaseCideal` and `cla:B2`), keeping the
initial high-rank pair `(V, 𝒥)` fixed while covering `ℬ₂ ∪ ℬ'₁` inside `quadInSubspace V'` (via
projecting `ℬ₂ ∪ ℬ'₁` jointly modulo `W₀ ⊔ span(ℓ(ℬ'₁))`) avoids both deleting potentially large
`ℬ₁`-neighborhoods from `ℬ₂` and the possibility of `HRIdealV` polynomials entering `idealOf V'`
upon enlarging `V`. The resulting dimension bound is `O(1 / δ¹²)`, which immediately implies the
headline `O(1 / δ¹⁶)` bound of Theorem 1.9 (`thm:psg-robust`) on `0 < δ ≤ 1`.
