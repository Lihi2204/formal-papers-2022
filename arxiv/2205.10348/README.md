# General Ramified Recurrence and Polynomial-Time Completeness (`arXiv:2205.10348`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Norman Danner and James S. Royer, *General Ramified
Recurrence and Polynomial-time Completeness* (`arXiv:2205.10348`), verified unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom
axioms, and zero megatheorems.

## Source & Attribution

- **Title**: *General Ramified Recurrence and Polynomial-time Completeness*
- **Author(s)**: Norman Danner, James S. Royer
- **Copyright**: Copyright © 2022 Norman Danner, James S. Royer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.10348 (`arXiv:2205.10348v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Danner and Royer study structural recursion over general inductive algebraic data types (`S₁⁻`),
comparing top-down (`TD`) and dynamic-programming (`DP`) evaluation costs over value term graphs
(VTGs), and develop ramified structural recursion formalisms (`RS₁⁻` and `RS₁.₁⁻ = RS₁⁻ + {cs_δ}`):

1. **Types, VTGs, and Cost Semantics (Section 3)**: Polynomial functors (`PolyF`), inductive
   ground types (`NormTy`), sequential / hereditarily sequential / branching classification,
   value term graphs (`Heap`, `Vtg`), bisimilarity, tree size (`ts`) and compressed size (`cs`),
   maximal-sharing DAG compression, and `TD` vs `DP` operational semantics and cost inequalities.
2. **Ramified Structural Recursion and Soundness (Section 4 & Appendix A)**: Normal/safe ramified
   types (`RTy`), typing systems `RS₁⁻`, `RS₁.₁⁻`, and `K = RS₁⁻ + {exp}`, normal/safe spans,
   residual sizes, polynomial size and DP-cost bounds (`theorem_sizebnd`, `theorem_dp_cost_RS1`,
   `theorem_rsmi_sound_1`, `theorem_K_elementary_bound`), and normal-invariance / noninterference
   (`lemma_patch`, `theorem_norminvar`).
3. **Completeness over Hereditarily Sequential Types (Section 5)**: `RS₁⁻`-computability of tree
   size (`lemma_hssize`), polynomial bound on tree size (`corollary_ts_bnd`), top-down CEK abstract
   machine simulation in `RS₁⁻`, clocked simulation (`lemma_hs_mod`), and completeness of `RS₁⁻`
   for TD-poly-cost functions over hereditarily sequential domains (`theorem_hs`).
4. **Serialization, Compression, and Factorization (Section 6)**: Hereditarily sequential VTG
   encoding (`tyVtg`), quadratic representation size bound (`lemma_rep_size_bnd`), TD-poly-cost
   deserialization (`lemma_deser`), DP-poly-cost hash-consing serialization (`lemma_compress`),
   DP-poly-cost computability of compressed size (`corollary_cs`), and the DP-CEK factorization
   theorem (`theorem_dp_byhand`).
5. **Completing `RS₁⁻` via `RS₁.₁⁻` (Section 7)**: `RS₁⁻`-computability of deserialization and
   the factorization core (`lemma_two_thirds_a`, `lemma_two_thirds_b`), polynomial-time soundness
   of `RS₁.₁⁻` (`theorem_rsmii_sound`), `RS₁.₁⁻`-computability of `serialize_γ`
   (`theorem_ser_RSmii`), and polynomial-time completeness of `RS₁.₁⁻` for all DP-poly-cost
   `S₁⁻`-functions (`theorem_rsii_comp`).
6. **Non-Vacuity Witnesses**: Concrete non-degenerate joint-hypothesis witnesses on the
   non-sequential branching binary tree type `tyBinTree = μt.(1 + t × t)`
   (`tyBinTree_inhabited_and_nonHSeq`, `nonvacuity_binTree_mirror`, `binTreeMirrorVal_nontrivial`).

## Main Results Map (`ms.tex`)

All declarations live in `namespace Papers.arxiv_2205_10348` and are re-exported by
`Papers/arxiv_2205_10348.lean`.

| Source Item (`ms.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Def. `d:sequential` (L806–824) | `NormTy.isSequential`, `NormTy.isHSeq`, `NormTy.isBranching`, `NormTy.isSequential_of_isHSeq` | `Types.lean` |
| Def. `d:bisim` (L1272–1291) | `Vtg.Bisim`, `Vtg.Bisim.refl`, `.symm`, `.trans`, `vtg_bisim_iff` | `Vtg.lean` |
| Def. `d:size` (L1299–1305) | `Heap.size`, `Vtg.size` | `Vtg.lean` |
| Lemma `l:size:bnd` (L1310–1317) | `vtg_vertex_count_bound` | `Vtg.lean` |
| Def. `d:sizes` (L1320–1331) | `Vtg.ts`, `Vtg.cs`, `vtg_ts_isGreatest`, `vtg_compress_spec`, `vtg_cs_isLeast` | `Vtg.lean`, `VtgCompress.lean` |
| Def. `d:cost` (L1350–1369) | `EvalTD`, `EvalDP`, `IsPolyCostTD`, `IsPolyCostDP` | `Semantics.lean` |
| Lemma `l:costs` (L1371–1389) | `lemma_costs_a_TD`, `lemma_costs_a_DP`, `lemma_costs_b`, `lemma_costs_c` | `EvalCosts.lean` |
| Theorem `t:rsmi:sound:1` (L1736–1739) | `theorem_rsmi_sound_1` | `Soundness.lean` |
| Theorem `t:hs` (L1825–1832) | `theorem_hs` | `CekSim.lean` |
| Lemma `l:hssize` (L1839–1842) | `lemma_hssize` | `TreeSize.lean` |
| Corollary `cor:ts:bnd` (L1896–1900) | `corollary_ts_bnd`, `corollary_ts_bnd_vtg` | `TreeSize.lean` |
| Def. `d:val:rep` (L2378–2411) | `VtgRepresents`, `VtgCompressedRep`, `IsCompressedRepOf` | `VtgRep.lean`, `Serialization.lean` |
| Lemma `l:rep:size:bnd` (L2413–2417) | `lemma_rep_size_bnd` | `VtgRep.lean` |
| Lemma `l:deser` (L2437–2444) | `lemma_deser` | `Deserialization.lean` |
| Lemma `l:compress` (L2489–2496) | `lemma_compress` | `Serialization.lean` |
| Corollary `c:cs` (L2583–2585) | `corollary_cs` | `Serialization.lean` |
| Theorem `t:dp:byhand` (L2596–2604) | `theorem_dp_byhand` | `Factorization.lean` |
| Lemma `l:2/3` (L2645–2655) | `lemma_two_thirds_a`, `lemma_two_thirds_b` | `Completeness.lean` |
| Def. `RS₁.₁⁻` (L2695–2701) | `HasTypeRS11`, `primCS` | `Syntax.lean` |
| Theorem `t:rsmii:sound` (L2703–2706) | `theorem_rsmii_sound`, `theorem_rsmii_sound_direct` | `Completeness.lean`, `Soundness.lean` |
| Theorem `t:ser:RSmii` (L2717–2719) | `theorem_ser_RSmii` | `Completeness.lean` |
| Lemma `l:hs:mod` (L2724–2733) | `lemma_hs_mod` | `CekSim.lean` |
| Theorem `t:rsii:comp` (L2808–2811) | `theorem_rsii_comp` | `Completeness.lean` |
| Def. `d:spans` (L2889–2926) | `Heap.normSpanVerts`, `Heap.safeSpanVerts`, `Heap.cNormSpan`, `Heap.cSafeSpan` | `Spans.lean` |
| Def. `d:resSize` (L2955–2995) | `safeSpanEnv`, `varResEnv`, `resVerts` | `ResidualSize.lean` |
| Lemma `l:res` (L3068–3081) | `lemma_res` | `ResidualSize.lean` |
| Theorem `t:sizebnd` (L3110–3120) | `theorem_sizebnd`, `theorem_sizebnd_ext` | `Soundness.lean` |
| Lemma `l:setids` (L3129–3138) | `finset_union_sdiff_subset`, `set_union_sdiff_subset`, `set_sdiff_sdiff_union` | `Spans.lean` |
| Lemma `l:ugh` (L3168–3552) | `lemma_ugh` | `ResidualSize.lean` |
| Scholium (L3570–3610) | `theorem_sizebnd_ext`, `theorem_rsmii_sound_direct`, `theorem_K_elementary_bound` | `Soundness.lean` |
| Theorem (Cost bound, L3615–3626) | `theorem_dp_cost_RS1`, `theorem_dp_cost_ext` | `Soundness.lean` |
| Def. `d:norm:inv` (L3723–3778) | `SpanIso`, `MultiSpanIso`, normal-invariance predicates | `Spans.lean`, `Noninterference.lean`, `NormalInvariance.lean` |
| Theorem `t:norminvar` (L3789–3791) | `theorem_norminvar`, `theorem_norminvar_ext` | `NormInvarMain.lean` |
| Lemma `l:patch` (L3793–4074) | `lemma_patch` | `NormInvarMain.lean` |

## Module Structure

| Module | Role |
| :--- | :--- |
| `Types.lean` | Polynomial functors (`PolyF`), `NormTy`, `RTy`, sequential/branching predicates, bit encodings |
| `Vtg.lean` | Value trees (`ValTree`), acyclic VTG heaps (`Heap`, `Vtg`), bisimilarity, vertex bounds |
| `VtgCompress.lean` | Tree unfolding, `ts`/`cs` extremality, maximal-sharing DAG compression |
| `Syntax.lean` | `S₁⁻`, `RS₁⁻`, `RS₁.₁⁻`, and `K` syntax, free variables, typing rules, erasure |
| `Semantics.lean` | Top-down (`EvalTD`) and dynamic-programming (`EvalDP`) semantics, totality, cost definitions |
| `PolyHeap.lean`, `EvalHom.lean`, `EvalCosts.lean` | Functorial heap action, evaluation homomorphisms, and `TD`/`DP` cost inequalities (`l:costs`) |
| `Spans.lean`, `ResidualSize.lean`, `Soundness.lean` | Normal/safe spans, residual sizes, `BTerm`, polynomial size/cost bounds, soundness (`t:rsmi:sound:1`, `t:sizebnd`, `t:rsmii:sound`) |
| `Noninterference.lean`, `NormalInvariance.lean`, `PatchingHelpers.lean`, `PatchingFold.lean`, `Patching.lean`, `NormInvarMain.lean` | Multi-span isomorphisms, fold/heap patching (`l:patch`), and normal-invariance (`t:norminvar`) |
| `EvalVal.lean`, `TreeSize.lean` | Value-tree denotational bridge, `RS₁⁻` tree-size computation (`l:hssize`, `cor:ts:bnd`) |
| `CekMachine.lean`, `CekUniverse.lean`, `CekGadgets.lean`, `CekStep.lean`, `CekSim.lean` | Top-down `S₁⁻`-CEK abstract machine, `RS₁⁻` step compiler, `lemma_hs_mod`, and `theorem_hs` |
| `SeqBridge.lean`, `ListGadgets.lean`, `VtgGadgets.lean`, `VtgOps.lean`, `VtgCompressPure.lean`, `VtgCompressAlg.lean`, `VtgRep.lean` | Hereditarily sequential list/VTG `RS₁⁻` combinators, hash-consing compression in `RS₁⁻`, and `lemma_rep_size_bnd` |
| `Deserialization.lean`, `VtgBuild.lean`, `Serialization.lean` | `RS₁⁻`/`S₁⁻` deserialization (`l:deser`), VTG construction gadgets, serialization (`l:compress`), and `corollary_cs` |
| `DpCekMachine.lean`, `DpCekFoldSim.lean`, `DpCekSim.lean`, `DpCekEnc.lean`, `DpCekStepNonVal.lean`, `DpCekStepValL.lean`, `DpCekCompile.lean`, `Factorization.lean` | Memoized DP-CEK machine, soundness/simulation, `RS₁⁻` compilation, and factorization (`t:dp:byhand`) |
| `Completeness.lean` | Lemma `l:2/3`, `theorem_rsmii_sound`, `theorem_ser_RSmii`, `theorem_rsii_comp`, and non-sequential binary-tree non-vacuity witnesses |
