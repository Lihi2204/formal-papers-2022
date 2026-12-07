# Minimal Absent Words on Run-Length Encoded Strings (`arXiv:2202.13591`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of every example, observation, lemma, algorithm, and theorem in
Tooru Akagi, Kouta Okabe, Takuya Mieno, Yuto Nakashima, and Shunsuke Inenaga,
*Minimal Absent Words on Run-Length Encoded Strings* (`arXiv:2202.13591`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib` and
`Cslib.WordRAM` / `CslibFrontier.Computability.WordRAM`. Three minor source-statement nuances
(Example 1, Observation 4, and Lemma 18) are documented in `## Formalization Notes` below, each
backed by compiling standard-Lean-axioms witness theorems and sharp repaired statements used across
all downstream proofs.

## Source & Attribution

- **Title**: *Minimal Absent Words on Run-Length Encoded Strings*
- **Author(s)**: Tooru Akagi, Kouta Okabe, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga
- **Copyright**: Copyright © 2022 Tooru Akagi, Kouta Okabe, Takuya Mieno, Yuto Nakashima, Shunsuke Inenaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.13591 (`arXiv:2202.13591`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2202_13591` and are exported via
[`Papers/arxiv_2202_13591.lean`](Papers/arxiv_2202_13591/). Algorithmic space and time bounds
(Lemma 13, Lemmas 14–19, Algorithm 1, and Theorem 1) are proved directly on the `Cslib.WordRAM`
machine model (`CslibFrontier.Computability.WordRAM.ListOutput` and `.Notation`).

| Module | Contents |
| :--- | :--- |
| [`RLE.lean`](Papers/arxiv_2202_13591/RLE.lean) | Run-length encoding `rle`, `expandRLE`, `IsValidRLE`, `rleSize`, and exact RLE substring characterizations |
| [`Defs.lean`](Papers/arxiv_2202_13591/Defs.lean) | Bridges `IsBridge`, sentinelized string `sentinelize` (`$S$`), `shrinkBridgeOnce`, `IsMAW`, and the 5-way partition `M1`–`M5` |
| [`UpperBoundsSimple.lean`](Papers/arxiv_2202_13591/UpperBoundsSimple.lean) | Example 1 and upper bounds for `ℳ₁`, `ℳ₂`, `ℳ₃`, `ℳ₅` (Lemmas 1–4) |
| [`UpperBoundM4.lean`](Papers/arxiv_2202_13591/UpperBoundM4.lean) | Section 3.2 `O(m²)` upper bound on `|ℳ₄(S)|` (Observations 1–3, Lemmas 5–9) |
| [`LowerBounds.lean`](Papers/arxiv_2202_13591/LowerBounds.lean) | Section 4 tight lower bounds for `ℳ₂`, `ℳ₄`, `ℳ₅` (Lemmas 10–12) |
| [`Quadruple.lean`](Papers/arxiv_2202_13591/Quadruple.lean) | `O(1)`-space quadruple representation `MawQuad` and `O(R(w))`-time RLE retrieval on `Cslib.WordRAM` (Lemma 13) |
| [`WordRAMUtil.lean`](Papers/arxiv_2202_13591/WordRAMUtil.lean) | Shared `Fin 20` Word-RAM calling convention, explicit-list emitter, standalone driver, and `RepresentsMawSet` |
| [`RepM1M5.lean`](Papers/arxiv_2202_13591/RepM1M5.lean) | `O(m)`-space Word-RAM representations for `ℳ₁` (Lemma 14) and `ℳ₅` (Lemma 19) |
| [`RepM2.lean`](Papers/arxiv_2202_13591/RepM2.lean) | `O(m)`-space Word-RAM representation for `ℳ₂` (Lemma 15) |
| [`RepM3Math.lean`](Papers/arxiv_2202_13591/RepM3Math.lean) | Observation 4 (with counterexample and sharp repair) and `O(m)` compact tables for `ℳ₃` |
| [`RepM3.lean`](Papers/arxiv_2202_13591/RepM3.lean) | `O(m)`-space Word-RAM representation and enumeration for `ℳ₃` (Lemma 16) |
| [`RepM4Graph.lean`](Papers/arxiv_2202_13591/RepM4Graph.lean) | Bipartite graph `G_w = (V_L ∪ V_R, E)` and Lemma 18 (with sentinel counterexample and sharp repair) |
| [`RepM4Math.lean`](Papers/arxiv_2202_13591/RepM4Math.lean) | Sorted non-sentinel vertex tables, `d4Payload` (`≤ 66 m + 2` words), `d4ScrWords`, and faithfulness of `d4Quads` |
| [`RepM4List.lean`](Papers/arxiv_2202_13591/RepM4List.lean) | Singly-linked cursor list invariant `HoldsSList`, `rowKeep`/`rowEmit`, and Algorithm 1 elementary subroutines |
| [`RepM4Row.lean`](Papers/arxiv_2202_13591/RepM4Row.lean) | Algorithm 1 inner row-scan loop `d4RowLoopCode` and amortized Word-RAM time bound `d4RowLoopCode_exec` |
| [`RepM4.lean`](Papers/arxiv_2202_13591/RepM4.lean) | Algorithm 1 outer loops and `O(m)`-space Word-RAM representation for `ℳ₄` (Lemma 17) |
| [`MainTheorem.lean`](Papers/arxiv_2202_13591/MainTheorem.lean) | Combined `O(m)`-space representation of `MAW(S)` (Theorem 1) and concrete non-vacuity witness on Example 1 |

## Formalized Results

Every compiled claim in `main.tex` (`arXiv:2202.13591`) is formalized in
`namespace Papers.arxiv_2202_13591`:

| Source Item (`main.tex`) | Lean Declaration(s) | Module | Summary |
| :--- | :--- | :--- | :--- |
| Example 1 (`main.tex:305-312`) | `example1String`, `example1_M1`–`example1_M5`, `example1_ab_mem_M2`, `example1_aac_mem_M5`, `example1_cbb_mem_M5` | `UpperBoundsSimple.lean` | Exact 5-type MAW partition of `bbacccbaa` (see Formalization Notes) |
| Lemma 1 (`M1_number`, `main.tex:324-338`) | `card_M1_eq` | `UpperBoundsSimple.lean` | `|ℳ₁(S)| = σ` |
| Lemma 2 (`M2_number`, `main.tex:341-350`) | `card_M2_le`, `card_M2_le_sq` | `UpperBoundsSimple.lean` | `|ℳ₂(S)| ≤ min(σ', m)²` |
| Lemma 3 (`M3_number`, `main.tex:353-362`) | `card_M3_unbounded_exact`, `card_M3_unbounded` | `UpperBoundsSimple.lean` | `|ℳ₃(S)|` is unbounded as a function of `m` (`m = 3`, `|ℳ₃| = N`) |
| Lemma 4 (`M5_number`, `main.tex:365-384`) | `card_M5_le` | `UpperBoundsSimple.lean` | `|ℳ₅(S)| ≤ 2 m` |
| Lemma 5 (`M4_number`, `main.tex:397-402`) | `card_M4_le_XVal_sq`, `card_M4_le_sentinelize`, `card_M4_le` | `UpperBoundM4.lean` | `|ℳ₄(S)| ≤ 𝒳²`, `|ℳ₄(S)| ≤ (2(m' - 1 + (m' - 2)))²`, `|ℳ₄(S)| ≤ 36 m² ∈ O(m²)` |
| Observation 1 (`obs:M4_count`, `main.tex:424-431`) | `obs_M4_count` | `UpperBoundM4.lean` | Every `z ∈ ℳ₄(S)` has `|K(shrink(z))| ≥ 2` |
| Lemma 6 (`lem:M4toBridges`, `main.tex:434-447`) | `card_M4_fiber_le` | `UpperBoundM4.lean` | `|{z ∈ ℳ₄(S) | shrink(z) = w}| ≤ |K(w)|²` |
| Lemma 7 (`lem:boundByX`, `main.tex:483-498`) | `XVal_eq_sum`, `card_M4_le_XVal_sq` | `UpperBoundM4.lean` | `|ℳ₄(S)| ≤ 𝒳²` and tree decomposition of `𝒳` |
| Observation 2 (`occur_kwsize`, `main.tex:504-510`) | `card_K1_eq_sub`, `card_K1_le_occur_KPlus` | `UpperBoundM4.lean` | `|K(w)| = #w - ∑_{z ∈ K(w)} (#z - 1) ≤ #w + |K₊(w)| - ∑_{z ∈ K₊(w)} #z` |
| Lemma 8 (`m4_savespace2`, `main.tex:514-543`) | `m4_savespace2` | `UpperBoundM4.lean` | Induction bound on `|K(w)| + ∑_{i=1}^t ∑_{z ∈ K₊^{(i)}(w)} |K(z)|` |
| Observation 3 (`m4_block`, `main.tex:549-553`) | `m4_block` | `UpperBoundM4.lean` | `∑_{i=1}^t |K₊^{(i)}(w)| ≤ #w` |
| Lemma 9 (`M4_upper`, `main.tex:555-580`) | `XVal_le_sentinelize`, `XVal_le` | `UpperBoundM4.lean` | `𝒳 ≤ 4 m + 2 ∈ O(m)` |
| Lemma 10 (`M2_lowerbound`, `main.tex:586-605`) | `M2_lowerbound`, `M2_lowerbound_int`, `M2_lowerbound_generalized` | `LowerBounds.lean` | Tight `Ω(min(σ, m)²)` lower bound for `|ℳ₂|` (`σ² - 2σ + 1`) |
| Lemma 11 (`M4_lowerbound`, `main.tex:608-629`) | `M4_lowerbound_exact`, `M4_lowerbound` | `LowerBounds.lean` | Tight `Ω(m²)` lower bound for `|ℳ₄|` |
| Lemma 12 (`M5_lowerbound`, `main.tex:631-647`) | `M5_lowerbound_exact`, `M5_lowerbound` | `LowerBounds.lean` | Tight `Ω(m)` lower bound for `|ℳ₅|` |
| Theorem 1 (`theo:representation`, `main.tex:651-653`) | `theo_representation`, `theo_representation_unconditional`, `theo_representation_nonvacuity_example1` | `MainTheorem.lean` | `O(m)`-space representation of `MAW(S)` (`≤ 90 m + 14` words, `≤ 6 m + 2` scratch), `O(|MAW(S)|)` (`≤ 865 |MAW(S)|`) enumeration, and `O(R(w))` decoding on `Cslib.WordRAM` |
| Lemma 13 (`lem:maw_in_constant_space`, `main.tex:659-676`) | `MawQuad`, `exists_mawQuad`, `retrieveRLEProgram`, `retrieveRLE_executesList` | `Quadruple.lean` | `O(1)`-space quadruple encoding and `≤ 20 R(w) + 60`-step Word-RAM RLE retrieval |
| Lemma 14 (`M1_expression`, `main.tex:682-699`) | `d1Payload`, `d1Program`, `M1_expression` | `RepM1M5.lean` | `≤ 2 m + 2` words, `≤ 26 |ℳ₁| + 25` Word-RAM steps |
| Lemma 15 (`M2_expression`, `main.tex:702-756`) | `d2Payload`, `d2Program`, `M2_expression` | `RepM2.lean` | `≤ 4 m + 2` words, `≤ 170 |ℳ₂| + 33` Word-RAM steps |
| Observation 4 (`obs:type-3`, `main.tex:766-770`) | `obs_type3_literal_counterexample`, `obs_type3_repaired` | `RepM3Math.lean` | Exact characterization of `ℳ₃` via `ℬ𝒮_{acb}` and `𝒞ℬ_c` (see Formalization Notes) |
| Lemma 16 (`M3_expression`, `main.tex:820-854`) | `d3Payload`, `d3Program`, `M3_expression` | `RepM3.lean` | `≤ 10 m + 2` words, `≤ 125 |ℳ₃| + 33` Word-RAM steps |
| Lemma 17 (`lem:M4_expression_sub`, `main.tex:858-986`) | `d4Payload`, `d4ScrWords`, `d4Program`, `M4_expression` | `RepM4Math.lean`, `RepM4List.lean`, `RepM4Row.lean`, `RepM4.lean` | `≤ 66 m + 2` words (`≤ 6 m + 1` scratch), `≤ 748 |ℳ₄| + 28` Word-RAM steps |
| Lemma 18 (`M4_mawequal`, `main.tex:913-924`) | `m4_mawequal`, `m4_mawequal_sentinel_counterexample` | `RepM4Graph.lean` | Exact bipartite-graph characterization of `ℳ₄` (see Formalization Notes) |
| Algorithm 1 (`alg_M4_enumerate`, `main.tex:967-985`) | `d4InitListCode`, `d4RowLoopCode`, `d4Code`, `d4Code_exec` | `RepM4List.lean`, `RepM4Row.lean`, `RepM4.lean` | Amortized linear-time linked-list enumeration of `ℳ₄` on `Cslib.WordRAM` |
| Lemma 19 (`M5_expression`, `main.tex:990-1006`) | `d5Payload`, `d5Program`, `M5_expression` | `RepM1M5.lean` | `≤ 8 m + 1` words, `≤ 28 |ℳ₅| + 23` Word-RAM steps |

## Formalization Notes

Three minor technical points in `arXiv:2202.13591` required explicit clarification when formalized
in full rigor; in each case a compiling witness under standard Lean axioms is included alongside
the sharp repaired statement, and all downstream results hold unconditionally:

1. **Example 1 (`main.tex:305-312`, `arXiv:2202.13591`)**: For `T = $bbacccbaa$` over `{a, b, c}`,
   the text lists `ℳ₂ = {ca, bc}` and `ℳ₅ = {bbaa}`. The complete minimal absent word sets also
   contain `ab ∈ ℳ₂` (both `a` and `b` occur in `T`, while `ab` does not) and `aac, cbb ∈ ℳ₅`
   (their proper prefix/suffix factors `aa, ac, cb, bb` all occur in `T`, while `aac` and `cbb` do
   not). Exact memberships are proved in `Papers.arxiv_2202_13591.example1_M1`–`example1_M5` with
   individual witnesses `example1_ab_mem_M2`, `example1_aac_mem_M5`, and `example1_cbb_mem_M5`.

2. **Observation 4 (`obs:type-3`, `main.tex:766-770`, `arXiv:2202.13591`)**: The literal wording
   characterizes `ac^k b ∈ ℳ₃(S)` as the disjunction of (i) `ac^k b ∉ ℬ𝒮_c(S)` and (ii)
   `∃ k' ≥ k, ac^{k'} b ∈ 𝒞ℬ_c(S)`. On `S = ac³bac⁵dec⁵b` over `Fin 5`, `ac³b` occurs in `S`
   (so `ac³b ∉ ℳ₃(S)`) even though `ac⁵b ∈ 𝒞ℬ_c(S)` with `5 ≥ 3`, while `ac¹⁰b ∉ ℬ𝒮_{acb}(S)` yet
   `ac¹⁰b ∉ ℳ₃(S)` (witnessed in `Papers.arxiv_2202_13591.obs_type3_literal_counterexample`). The
   sharp characterization `Papers.arxiv_2202_13591.obs_type3_repaired` requires both
   `k ∉ ℬ𝒮_{acb}(S)` and that either some `ℓ > k` lies in `ℬ𝒮_{acb}(S)` or some `k' ≥ k` realizes
   a combined bridge in `𝒞ℬ_c(S)` (allowing `$` endpoints in `$S$`), which directly supports the
   Section 5.3 construction and Lemma 16 (`M3_expression`).

3. **Lemma 18 (`M4_mawequal`, `main.tex:913-924`, `arXiv:2202.13591`)**: Because the bipartite
   graph `G_w` is built from bridges `K(w)` of the sentinelized string `$S$`, vertices whose outer
   character is the sentinel `$` can satisfy all three conditions of `main.tex:919-923` while
   corresponding to strings outside `Σ*`; conversely, `$`-edges cannot simply be dropped from
   `E(G_w)` when computing `E^{LR}_max` and `E^{RL}_max`, because genuine type-4 MAWs adjacent to
   the boundaries of `S` depend on those edges. On `S = ab²cdab²e` with `w = ab`,
   `Papers.arxiv_2202_13591.m4_mawequal_sentinel_counterexample` proves both that the sentinel
   pair `(($, 1), (2, e))` satisfies all three conditions yet yields `$ab²e ∉ Σ*`, and that
   `dab²c ∈ ℳ₄(S)` relies exclusively on the sentinel edge `(($, 1), (2, c)) ∈ E(G_{ab})`. The
   sharp statement `Papers.arxiv_2202_13591.m4_mawequal` keeps all edges of `G_w` (including
   sentinel edges) for `m4MaxER`/`m4MaxEL` while quantifying over non-sentinel vertices
   `(some a, e_L) ∈ V_L` and `(e_R, some b) ∈ V_R`, which matches Algorithm 1 and Lemma 17.
