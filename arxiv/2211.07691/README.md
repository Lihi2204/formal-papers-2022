# Low-Depth Arithmetic Circuit Lower Bounds via Shifted Partials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Low-depth arithmetic circuit lower bounds via shifted partials* (`arXiv:2211.07691v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem axioms. Every formalizable compiled mathematical claim in Sections 1–5 and Appendices A–E is formalized faithfully inside `namespace Papers.arxiv_2211_07691` using canonical `Mathlib` and `CslibFrontier` carriers (`SPFormula`, `SPCircuit`, `imm`, `wordPoly`, `wordPolyAllSinks`, `iteratedPDeriv`, `linearSubst`, `relRank`, `VP`, `VNP`).

## Source & Attribution

- **Title**: *Low-depth arithmetic circuit lower bounds via shifted partials*
- **Author(s)**: Prashanth Amireddy, Ankit Garg, Neeraj Kayal, Chandan Saha, Bhargav Thankey
- **Copyright**: Copyright © 2022 Prashanth Amireddy, Ankit Garg, Neeraj Kayal, Chandan Saha, Bhargav Thankey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.07691v1 (`arXiv:2211.07691v1`, submitted 2022-11-14)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Author**: Google DeepMind
- **Formalization License**: Apache-2.0
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results & Module Map

Exported from `Papers/arxiv_2211_07691.lean`:

| Module | Source section | Key declarations |
| :--- | :--- | :--- |
| `Defs.lean` | §2 (`sec_prelim.tex`) | `monomialCount`, `residue`, `pderivMultiset`, `shiftedPartialDim`, `affineProjPartialDim`, `skewedPartialDim`, `IsHomogeneousFormula`, `BinTree`, `IsUPTFormula`, `nwPoly`, `stitchedNWPoly` |
| `Prelims.lean` | §2 (`sec_prelim.tex`, `app_prelim.tex`) | `monomialCount_bounds`, `monomialCount_ratio_bounds`, `shiftedPartialDim_sum_le`, `affineProjPartialDim_sum_le`, `isIso_iff_canon_eq`, `exists_formula_wordPoly_of_imm`, `exists_formula_wordPolyAllSinks_of_imm_balanced`, `imm_proj_size_counterexample` (Lemma 2.13) |
| `AppVsSkewP.lean` | App. A.3 (`app_prelim.tex`) | `skewedPartialDim_prod_X_le_one`, `affineProjPartialDim_sum_pow_le`, `affineProjPartialDim_prod_X_eq`, `sum_pow_prod_X_size_lb` |
| `DerivativeStructure.lean` | §1, §3, App. B (`sec_der_structural.tex`, `app_der_structural.tex`) | `residue_linear_combination_bound`, `pderiv_prod_eq_sum_polyR`, `polyR_eq_polyU_sub_sum`, `span_pderivSet_prod_le`, `shiftedPartialDim_prod_le`, `affineProjPartialDim_prod_le` |
| `LowDepthDecomp.lean` | §4.1, App. C.1 (`sec_low_depth_lb.tex`, `app_low_depth_lb.tex`) | `HasManyLowDegFactors`, `low_depth_formula_decomp` (Lemma 4.1) |
| `LowDepthResidue.lean` | §4.2, §4.4, App. C.2–C.3 | `lowDepthAlpha_bounds`, `lowDepthK_bounds`, `low_depth_formula_high_residue` (Lemma 4.2), `high_residue_sp_size_lb` (Lemma 4.4), `high_residue_app_size_lb` (Lemma 4.5) |
| `HardWordPoly.lean` | §4.3 (`sec_low_depth_lb.tex`, `app_low_depth_lb.tex`) | `wordPoly_hard_sp_app` (Lemma 4.7) |
| `HardNW.lean` | §4.4 (`sec_low_depth_lb.tex`, `app_low_depth_lb.tex`) | `nw_param_bounds`, `nwPoly_hard_sp` (Lemma 4.8) |
| `HardNSM.lean` | App. D (`app_nsm.tex`) | `nsmPoly`, `isHomogeneous_nsmPoly`, `nsmPoly_hard_app` (Lemma 4.9) |
| `HomogSeries.lean` | §4.5 homogenization algebra | `truncLog`, `truncExp`, `homogeneousComponent_prod_one_add`, `homogeneousComponent_poly_of_sum_eq_posComps` |
| `Homogenization.lean` | §4.5 (LST Lemma 11) | `homogFactor`, `homogenizeSPFormula`, `homogenizeSPCircuit` |
| `LowDepthBounds.lean` | §1, §4.5 (`sec_intro.tex`, `sec_low_depth_lb.tex`) | `intro_theorem_shifted_partials_ub`, `intro_theorem_shifted_partials_hard_nw` (Theorem 1.3), `low_depth_homog_formula_imm_lb`, `low_depth_homog_formula_imm_lb_log_deg` (Theorem 4.10), `low_depth_homog_formula_nw_lb_depth_one`, `low_depth_homog_formula_nw_lb` (Theorem 4.11), `nw_depth_one_counterexample_small_q` |
| `LowDepthCircuitBounds.lean` | §4.5, App. C.5 (`sec_low_depth_lb.tex`, `app_low_depth_lb.tex`) | `low_depth_circuit_imm_lb`, `low_depth_circuit_imm_lb_log_deg` (Corollary 4.13), `low_depth_circuit_nw_lb`, `low_depth_circuit_stitchedNW_lb` (Corollary 4.14), `nw_cor413_delta_mismatch_witness`, `monomialCount_log_concave`, `shifted_partials_barrier`, `exists_homog_formula_imm_witness`, `nw_depth_one_nonvacuity_witness` |
| `UPTDecomp.lean` | §5.1–5.2, App. D (`sec_upt_lb.tex`, `app_upt_lb.tex`) | `degseq`, `degseq_spec` (Lemma 5.1), `upt_log_product_decomp` (Lemma 5.2), `uptAlpha`, `uptK`, `uptK_bounds`, `upt_residue_lb` (Lemma 5.3) |
| `UPTBounds.lean` | §1, §5.3 (`sec_intro.tex`, `sec_upt_lb.tex`) | `upt_formula_imm_lb`, `upt_formula_imm_lb_log_deg` (Theorem 5.6), `intro_theorem_upt_imm_lb` (Theorem 1.5), `upt_formula_stitchedNW_lb` (Theorem 5.8), `exists_upt_formula_imm_witness` |
| `LargeDegreeSML.lean` | App. E (`app_sml.tex`) | `smlNegSize_spec`, `smlHardPoly`, `relRank_smlHardPoly_ge`, `relRank_le_of_productDepth_two_sml`, `sml_depth_two_lb`, `sml_depth_two_lb_diag`, `exists_sml_depth_two_witness` |
| `LargeDegreeSMLBinary.lean` | App. E (`app_sml.tex`) | `ripple_adder_spec`, `exists_ripple_adder`, `smlVNPWitnessFun`, `synth_smlVNPWitnessFun`, `totalDegree_smlVNPWitnessPoly_le` |
| `LargeDegreeSMLVNP.lean` | App. E (`app_sml.tex`) | `smlHardFamily`, `smlHardFamily_mem_VNP`, `smlHardDiagFamily`, `smlHardDiagFamily_mem_VNP` |

## Formalization Notes

Three edge-case parameter discrepancies in the compiled source (`arXiv:2211.07691v1`) were encountered during formalization and resolved with compiling witnesses and sharp repaired statements under standard Lean axioms:

1. **Projection size bound when `∑ w_i ≠ 0` (`sec_prelim.tex:302-308`, Lemma 2.13 / `lem:imm-proj`):**
   When `w` is an `h`-unbiased word whose entries do not sum to `0`, `wordPolyAllSinks K w` sums over all sink coordinates and does not admit an unrestricted size-preserving projection `size(C') ≤ size(C)` from a formula `C` computing `IMM_{n, d}` (a footnote at `sec_prelim.tex:307` notes the extra summation). `Papers.arxiv_2211_07691.imm_proj_size_counterexample` demonstrates this at `d = 1, h = 1, w = ![1], n = 2`, where `IMM_{2, 1}` has a homogeneous UPT formula of `nodeCount = 1`, while any `SPFormula` computing `wordPolyAllSinks K ![1]` has `nodeCount ≥ 3`. The exact size-preserving projection holds for zero-sum words (`Papers.arxiv_2211_07691.exists_formula_wordPolyAllSinks_of_imm_balanced`) and for single-sink `wordPoly` (`Papers.arxiv_2211_07691.exists_formula_wordPoly_of_imm`), while the general sink-summed case incurs at most a factor of `2 ^ h` (`Papers.arxiv_2211_07691.exists_formula_wordPolyAllSinks_of_imm`).

2. **Lower bound `q ≥ d` for depth-`1` Nisan–Wigderson formulas (`sec_low_depth_lb.tex:295`, Theorem 4.11 / `thm:final-lb-nw`, `Δ = 1`):**
   In the `Δ = 1` case of Theorem 4.11, `NW_{q, d, k}` is evaluated over `d` points of `ZMod q`. If `q < d`, distinct polynomials of degree `< k` can agree as functions `ZMod q → ZMod q`, collapsing the number of distinct monomials to at most `q ^ q`. `Papers.arxiv_2211_07691.nw_depth_one_small_q_formula` constructs a homogeneous product-depth-`1` formula of `nodeCount = (d + 1) * q ^ q + 1`, and `Papers.arxiv_2211_07691.nw_depth_one_counterexample_small_q` instantiates `q = 2, d = 20, k = 9` to obtain `nodeCount = 85 < 512 = 2 ^ 9`. Under the sharp condition `d ≤ q` (matching Lagrange interpolation uniqueness), `Papers.arxiv_2211_07691.low_depth_homog_formula_nw_lb_depth_one` proves the exact `q ^ k * d.choose k` size lower bound (with unconditional witness `Papers.arxiv_2211_07691.nw_depth_one_nonvacuity_witness`), and `Papers.arxiv_2211_07691.low_depth_homog_formula_nw_lb` proves the general `Δ ≥ 2` bound.

3. **Depth parameter `2 * Δ` after homogenization in Corollary 4.14 (`sec_low_depth_lb.tex:327-344`, Corollary 4.14):**
   Homogenizing a general product-depth-`Δ` circuit increases its product-depth to `2 * Δ` (`Papers.arxiv_2211_07691.homogenizeSPFormula`). Because the hard derivative order `k` in Theorem 4.11 depends on the homogeneous product-depth `2 * Δ` rather than `Δ`, choosing `k` using `Δ` alone does not guarantee large residue at homogenized product-depth `2 * Δ`. `Papers.arxiv_2211_07691.nw_cor413_delta_mismatch_witness` exhibits this at `Δ = 1, d = 4 * m + 1` (`m ≥ 1`), where `k = (d - 1) / 2` gives a degree sequence `(2, …, 2, 1)` of residue `< 1 / 2`. Parameterizing `k = lowDepthK (2 * Δ) d` (and likewise selecting the `2 * Δ` slice of `stitchedNWPoly`) yields the unconditional general-circuit lower bounds `Papers.arxiv_2211_07691.low_depth_circuit_nw_lb` and `Papers.arxiv_2211_07691.low_depth_circuit_stitchedNW_lb`.

4. **Qualitative geometric remarks (`app_geometric.tex`, Appendix F):**
   Appendix F presents informal heuristic geometric interpretations (explicitly labelled "(Informal)" in `app_geometric.tex` without rigorous proofs or quantitative theorem statements) and is therefore not formalized as formal Lean theorems.
