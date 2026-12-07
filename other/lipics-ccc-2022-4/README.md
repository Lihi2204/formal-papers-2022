# Linear Branching Programs and Directional Affine Extractors

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.CCC.2022.4`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Svyatoslav Gryaznov, Pavel Pudlák, and Navid Talebanfard, *"Linear Branching Programs and Directional Affine Extractors"*, LIPIcs CCC 2022, Vol. 234, pp. 4:1–4:16.

## Source & Attribution

- **Title**: *Linear Branching Programs and Directional Affine Extractors*
- **Author(s)**: Svyatoslav Gryaznov, Pavel Pudlák, Navid Talebanfard
- **Copyright**: Copyright © Svyatoslav Gryaznov, Pavel Pudlák, Navid Talebanfard (retained under CC BY 4.0).
- **Source**: `lipics-ccc-2022-4`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.4 (https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2022.4); LIPIcs CCC 2022, Vol. 234, pp. 4:1–4:16
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live strictly inside `namespace Papers.lipics_ccc_2022_4` across the standalone modules in [`Papers/lipics_ccc_2022_4/`](Papers/lipics_ccc_2022_4/):

- [`Defs.lean`](Papers/lipics_ccc_2022_4/Defs.lean) — Core definitions for linear branching programs (`LinearBP`, `BoolLinearBP`), paths (`LinearBP.PathFrom`), `Pre`/`Post`/`PostEff` query spaces, read-once variants (`IsWeaklyReadOnce`, `IsStronglyReadOnce`, `IsEffectivelyStronglyReadOnce`, `IsFull`), canonical affine subspaces and representatives (`IsCanonicalRep`, `IsEffCanonicalRep`), `ResXorDAG` and regularity (`ResXorDAG.IsRegular`) reusing `PaperLib.Computability.ProofComplexity.LinearResolution`, parity decision trees (`ParityDecisionTree`), affine/directional extractors, dispersers, bent functions, and `d`-mixed / `d`-affine mixed functions.
- [`TraceAndExtractors.lean`](Papers/lipics_ccc_2022_4/TraceAndExtractors.lean) — Trace duality over finite fields of characteristic `p` and `2` (Propositions 5–6), discrete Fourier analysis on `𝔽₂ⁿ` (`fourier_inversion`, `fourierCoeff_parseval`), bent-to-affine-extractor conversion (Lemma 13), bilinear trace bent functions (Lemma 14), and trilinear trace directional affine extractors/dispersers (Theorem 15).
- [`FullPrograms.lean`](Papers/lipics_ccc_2022_4/FullPrograms.lean) — Multipath insertion converting weakly and strongly read-once linear branching programs to full programs with antichains bounded by `2s` (Lemma 16), together with the explicit 9-node counterexample (`counterexample_lemma16_multipath_stronglyReadOnce`) and sharp `IsEffectivelyStronglyReadOnce` repair (`lemma_16_stronglyReadOnce_effective`).
- [`ParityTrees.lean`](Papers/lipics_ccc_2022_4/ParityTrees.lean) — Conversion of parity decision trees into strongly read-once parity decision trees without size increase (Lemma 4).
- [`MixednessAndTrees.lean`](Papers/lipics_ccc_2022_4/MixednessAndTrees.lean) — Path linear independence, canonical subspaces, standard read-once BP embedding, equivalence of `IsMixed` with shift characterization (Lemma 9), and exponential complete-binary-tree lower bounds for standard and strongly read-once linear BPs (Theorems 8 and 11).
- [`AverageCaseBound.lean`](Papers/lipics_ccc_2022_4/AverageCaseBound.lean) — Coset counting lower bound (Claim 18), average-case lower bound for strongly read-once linear BPs against directional affine extractors (Theorem 17), quantitative and asymptotic explicit hard-function bounds via the trilinear trace function (Corollary 19), and a concrete non-vacuity witness on `𝔽₂²¹`.
- [`RegularResXor.lean`](Papers/lipics_ccc_2022_4/RegularResXor.lean) — Size-preserving translation of `Res[⊕]` (and regular `Res[⊕]`) refutations into (weakly read-once) linear BPs solving the CNF search problem, and the converse `O(ns)` translation from weakly read-once linear BPs to regular `Res[⊕]` refutations (Theorem 20), plus a concrete non-vacuity witness.

## Paper-to-Lean Index

| Paper Item | Source Location | Lean Declaration(s) |
|---|---|---|
| Definition 1 (Linear BP, weakly/strongly read-once) | `main.tex:21–35` | `LinearBP`, `LinearBP.IsWeaklyReadOnce`, `LinearBP.IsStronglyReadOnce`, `LinearBP.IsEffectivelyStronglyReadOnce` (`Defs.lean`) |
| Definition 2 (Regular `Res[⊕]`) | `main.tex:41–49` | `ResXorDAG`, `ResXorDAG.IsRegular` (`Defs.lean`) |
| Definition 3 (Canonical affine subspaces & full BPs) | `main.tex:53–57`, `main.tex:163` | `LinearBP.IsCanonicalRep`, `LinearBP.IsEffCanonicalRep`, `LinearBP.IsFull` (`Defs.lean`) |
| Lemma 4 (Parity decision trees → strongly read-once) | `main.tex:61–67` | `parityDecisionTree_to_stronglyReadOnce`, `lemma_4` (`ParityTrees.lean`) |
| Proposition 5 (Trace duality over `𝔽_p`) | `main.tex:75–77` | `trace_eq_sum_frobenius`, `proposition_5` (`TraceAndExtractors.lean`) |
| Proposition 6 (Linear forms via `Tr(μ · φ(x))`) | `main.tex:81–83` | `proposition_6` (`TraceAndExtractors.lean`) |
| Affine dispersers & extractors (Section 2.2) | `main.tex:85–87` | `IsAffineDisperser`, `IsAffineExtractor` (`Defs.lean`), `IsAffineExtractor.isAffineDisperser` (`TraceAndExtractors.lean`) |
| Definition 7 (`d`-mixed) | `main.tex:91–93` | `IsMixed` (`Defs.lean`) |
| Theorem 8 (`d`-mixed → `2^(n-d)-1` standard read-once BP lower bound) | `main.tex:95–97` | `readOnceBP_size_ge_of_isMixed`, `theorem_8` (`MixednessAndTrees.lean`) |
| Lemma 9 (`d`-mixed characterization) | `main.tex:99–105` | `isMixed_iff_shift`, `lemma_9` (`MixednessAndTrees.lean`) |
| Definition 10 (`d`-affine mixed) | `main.tex:107–109` | `IsAffineMixed` (`Defs.lean`) |
| Theorem 11 (`d`-affine mixed → `2^(n-d)-1` strongly read-once BP lower bound) | `main.tex:113–119` | `effStronglyReadOnce_size_ge_of_isAffineMixed`, `stronglyReadOnce_size_ge_of_isAffineMixed`, `theorem_11` (`MixednessAndTrees.lean`) |
| Definition 12 (Directional affine dispersers & extractors) | `main.tex:125–127` | `IsDirectionalAffineDisperser`, `IsDirectionalAffineExtractor` (`Defs.lean`) |
| Lemma 13 (Bent functions are affine extractors) | `main.tex:133–135` | `lemma_13_extractor`, `lemma_13_disperser` (`TraceAndExtractors.lean`) |
| Lemma 14 (Bilinear trace function is bent) | `main.tex:137–147` | `traceBilinear`, `lemma_14_bent`, `lemma_14_extractor`, `lemma_14_disperser` (`TraceAndExtractors.lean`) |
| Theorem 15 (Trilinear trace directional affine extractor) | `main.tex:149–159` | `traceTrilinear`, `theorem_15_extractor`, `theorem_15_disperser`, `exists_traceTrilinear_directionalAffineExtractor` (`TraceAndExtractors.lean`) |
| Lemma 16 (Conversion to full BPs with antichains `≤ 2s`) | `main.tex:163–171` | `lemma_16_weaklyReadOnce`, `lemma_16_weaklyReadOnce_of_pos`, `lemma_16_stronglyReadOnce_effective`, `lemma_16_stronglyReadOnce_effective_of_pos` (`FullPrograms.lean`) |
| Theorem 17 (Average-case lower bound for strongly read-once BPs) | `main.tex:175–180` | `theorem_17` (`AverageCaseBound.lean`) |
| Claim 18 (Coset error lower bound at depth `n - d`) | `main.tex:182–195` | `claim_18_cosets`, `claim_18` (`AverageCaseBound.lean`) |
| Corollary 19 (Explicit `1/2 - 2^{-o(n)}` bound for `traceTrilinear`) | `main.tex:197–199` | `corollary_19`, `corollary_19_rpow`, `corollary_19_asymptotic` (`AverageCaseBound.lean`) |
| Theorem 20 (Equivalence of weakly read-once BPs and regular `Res[⊕]`) | `main.tex:203–214` | `theorem_20_part1`, `theorem_20_part2` (`RegularResXor.lean`) |
| Non-vacuity witnesses | — | `isAffineMixed_and2`, `isMixed_and2`, `exists_stronglyReadOnce_and2` (`MixednessAndTrees.lean`); `exists_theorem_17_nonvacuous` (`AverageCaseBound.lean`); `theorem_20_nonvacuity` (`RegularResXor.lean`) |

## Formalization Notes

1. **Lemma 16 (`main.tex:165–171`) — strongly read-once multipath insertion**:
   - The weakly read-once statement holds verbatim as `lemma_16_weaklyReadOnce` (`size ≤ s + 2ns`, antichains `≤ 2s`, and `≤ 3ns` for `n ≥ 1` in `lemma_16_weaklyReadOnce_of_pos`; the `1 ≤ n` guard rules out the degenerate `n = 0`, `s ≥ 1` case where `3ns = 0 < P'.size`).
   - For strongly read-once linear branching programs (`IsStronglyReadOnce`), the paper's multipath-insertion proof (`main.tex:169–171`) inserts dummy multipath nodes with identical children (`c0 = c1`), which does not preserve literal `Pre(v) ⊓ Post(v) = ⊥` because `Post(v)` includes the inserted query `q ∈ Pre(v)` at the dummy multipath node itself. This is witnessed by the explicit 9-node counterexample `Papers.lipics_ccc_2022_4.counterexampleProg` and `Papers.lipics_ccc_2022_4.counterexample_lemma16_multipath_stronglyReadOnce` in `FullPrograms.lean`.
   - The sharp repair `LinearBP.IsEffectivelyStronglyReadOnce` (requiring `Pre(v) ⊓ PostEff(v) = ⊥`, where `PostEff(v)` spans only effective branching nodes `c0 ≠ c1` reachable from `v`) **is** preserved by multipath insertion (`lemma_16_stronglyReadOnce_effective` and `lemma_16_stronglyReadOnce_effective_of_pos`), and suffices to prove all downstream results (`theorem_11`, `claim_18`, `theorem_17`, `corollary_19`) under their literal `IsStronglyReadOnce` hypotheses.
2. **Size convention in Theorem 17 (`main.tex:175–180`)**:
   - `LinearBP.size` counts the total number of nodes (including the source `P.source : Fin P.size`), so `P.size ≥ 1`, ruling out degenerate `0`-node programs at `ε = 0`.
