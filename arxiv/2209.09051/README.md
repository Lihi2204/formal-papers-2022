# Formalization of `arXiv:2209.09051v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bin Zhang and Qin Huang (manuscript header lists Qin Huang and Bin Zhang),
*Derivative Descendants and Ascendants of Binary Cyclic Codes, and Derivative Decoding* (manuscript
title: *Derivative Descendants of Cyclic Codes and Derivative Decoding*), `arXiv:2209.09051v2`
(`manuscript_v0.tex`).

## Formalization Notes

Claims that do not hold as stated verified in `manuscript_v0.tex`
(`arXiv:2209.09051v2`), together with genuine-carrier counterexamples and adjusted formulations formalized
in `Papers/arxiv-2209.09051/Errata.lean` (`namespace Papers.arxiv_2209_09051`).

1. **Section 5.1, Example 3 (`manuscript_v0.tex`, lines 744–745)**:
   For the codeword $\bm{a} = [1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0]$
   (`vecOfExtMask 15 0x745`) in the $(16, 7)$ extended cyclic code `ex1Code` over $\mathrm{GF}(16)$
   and its $1$-cyclic shift $\bm{a}^{(1)}$ (`vecOfExtMask 15 0x3a3`), line 745 states that the
   derivative of $\bm{a}$ in direction $\alpha^0 = 1$ is
   $[0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0]$ (`vecOfExtMask 15 0x47ac`) and describes it
   as a cyclic shift of $\Delta_\alpha(\bm{a}) = [0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1]$
   (`vecOfExtMask 15 0x8f58`).
   - **Counterexample & Adjusted formulation (`erratum1_ex3_deriv_shift`)**:
     In fact, $\Delta_1(\bm{a}) = [1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0]$
     (`vecOfExtMask 15 0xa6f`), which differs from `0x47ac` at the $\infty$-coordinate (`1 ≠ 0`) and
     is not any left or right extended cyclic shift of $\Delta_\alpha(\bm{a})$ (all extended cyclic
     shifts fix the $\infty$-coordinate). Rather, the vector `[0, 0, 1, 1, ..., 1, 0]` (`0x47ac`) is
     $\Delta_1(\bm{a}^{(1)})$, which is indeed the $1$-cyclic shift of $\Delta_\alpha(\bm{a})$ in
     accordance with Corollary 1 (`extCyclicShift_symm_pow_directionalDeriv_one`).

2. **Section 5.3 (`manuscript_v0.tex`, line 916)**:
   Applying Remark 4 (`remark4`) to an $(n_{\mathcal{C}}, k_{\mathcal{C}})$ extended cyclic code
   whose minimal derivative descendant $\mathcal{D}_\beta(\mathcal{C})$ has dimension
   $k_{\mathcal{D}_1}$ and BCH bound $d_{\mathcal{D},\mathbf{BCH}}$, line 916 states that one can
   decode its minimal DD as an $(n_{\mathcal{C}}/2, k_{\mathcal{D}_1}/2)$ code with minimum Hamming
   distance $d_{\mathcal{D},\mathbf{BCH}}/2$.
   - **Counterexample & Adjusted formulation (`erratum2_halfSpaceRestrict_general`, `erratum2_witness_ex3`, `erratum2_witness_ebch256_79`)**:
     The half-space projection `halfSpaceRestrict hcard hα T` removes duplicate antipodal-pair
     coordinates (using $f(z + \beta) = f(z)$ for $f \in \mathcal{D}_\beta(\mathcal{C})$) and is
     therefore **injective** on $\mathcal{D}_\beta(\mathcal{C})$
     (`halfSpaceRestrict_injOn_minimalDerivativeDescendant`). Consequently, it yields an
     $(n_{\mathcal{C}}/2, k_{\mathcal{D}_1}, d(\mathcal{D}_\beta)/2)$ code: the dimension remains
     $k_{\mathcal{D}_1}$ and is never halved whenever $\mathcal{D}_\beta(\mathcal{C}) \ne \bot$.
     Concretely, Example 3 projects from $(16, 3, 8)$ to $(8, 3, 4)$ ($3 \ne 3/2$), and Table 1's
     $(256, 79)$ eBCH code projects from $k_{\mathcal{D}_1} = 31$ (which is odd, $\neg 2 \mid 31$)
     to $(128, 31, \ge 32)$ rather than $(128, 31/2)$.

3. **Section 5.3 (`manuscript_v0.tex`, lines 924–927)**:
   Line 925 states that one iteration of $\mathrm{DD}(|B|)$-$\mathrm{OSD}(1)$ consumes
   $|B|5n + |B|(n_{\mathcal{D}}\log_2(n_{\mathcal{D}}) + k_{\mathcal{D}_1}(n_{\mathcal{D}} - k_{\mathcal{D}_1}))$
   floating-point operations. Evaluating this for the $(256, 79)$ eBCH code ($k_{\mathcal{D}_1} = 31$),
   line 927 writes
   $1.02 \cdot 255 \cdot 1280 + 1.02 \cdot (255 \cdot 8 + 255 \cdot 176 \cdot 79) = 3{,}951{,}439$
   for $\mathrm{DD}(255)$-$\mathrm{OSD}(1)$ and
   $1.03 \cdot 32 \cdot 1280 + 1.03 \cdot (32 \cdot 8 + 32 \cdot 176 \cdot 79) = 500{,}728$ for
   $\mathrm{DD}(32)$-$\mathrm{OSD}(1)$.
   - **Verification & Adjusted formulation (`erratum3_sec53_osd1_flops`)**:
     Line 927 omits the $n_{\mathcal{D}}$ factor in $n_{\mathcal{D}}\log_2(n_{\mathcal{D}})$ and
     substitutes $(k_{\mathcal{C}}, 255 - k_{\mathcal{C}}) = (79, 176)$ instead of
     $(k_{\mathcal{D}_1}, n_{\mathcal{D}} - k_{\mathcal{D}_1})$ with $k_{\mathcal{D}_1} = 31$.
     Evaluating line 925's exact formula `ddOsd1IterationFlops` at $k_{\mathcal{D}_1} = 31$ yields
     `2,679,810.3` / `339,586.88` flops (at $n_{\mathcal{D}} = 256$) or `1,348,098.3` /
     `170,831.68` flops (at $n_{\mathcal{D}} = 128$).

## Source & Attribution

- **Title**: *Derivative Descendants and Ascendants of Binary Cyclic Codes, and Derivative Decoding*
- **Author(s)**: Bin Zhang, Qin Huang
- **Copyright**: Copyright © 2022 Bin Zhang, Qin Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.09051 (`arXiv:2209.09051v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All formalized definitions, theorems, propositions, lemmas, corollaries, algebraic constructions,
worked examples, Table 1 extended BCH parameters, complexity formulas, and formalization notes counterexamples
live strictly inside `namespace Papers.arxiv_2209_09051`, built on shared `Mathlib`, `TauCeti`,
and `PaperLib` carriers, and are proved unconditionally **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

Empirical AWGN Monte-Carlo BER/FER simulation plots (`fig:DD-OSD eBCH`, Figs. 2–5) and measured
average decoding iteration counts are experimental simulation artifacts and are outside the scope
of formal proof, though the exact closed-form floating-point operation counts of Section 4.3,
Proposition 6, and Section 5.3 are formally verified.

## Module Map

- `Papers/arxiv-2209.09051.lean` — Top-level umbrella exporting all formalization modules.
- `Papers/arxiv-2209.09051/Defs.lean` — Field/coordinate bijection `coordEquiv`
  (`Option (Fin n) ≃ K`), extended cyclic shifts (`extCyclicShiftPerm`, `extCyclicShift`),
  `IsExtendedCyclicCode`, `extendedCode`, `extendedMinimalCode`, `Nat.bitSupport`,
  `properCoveredSet` ($P(s)$), `exponentDeg`, `directionalDeriv`, `cyclicClosure`, and
  Definitions 1–3 (`cyclicDerivativeDescendant`, `cyclicDerivativeAscendant`,
  `minimalDerivativeDescendant`).
- `Papers/arxiv-2209.09051/CyclicDescendants.lean` — Mattson–Solomon derivative formula
  (Lemma 1), cyclic derivative descendant exponent set `cyclicDescendantExponentSet` (Theorem 1),
  exponent-degree, dimension, and minimum-distance bounds for cyclic descendants (Propositions 1–2)
  and cyclic ascendants (Propositions 3–5, including Appendix A).
- `Papers/arxiv-2209.09051/MinimalDescendants.lean` — Cyclic shift equivariance of directional
  derivatives (Corollary 1), permutation equivalence of nonzero minimal DDs (Theorem 2), cyclic DD
  as the span of minimal DDs and BCH distance preservation (Proposition 7), half-space projection
  `halfSpaceRestrict` preserving dimension $k_{\mathcal{D}_1}$ and halving length and minimum
  distance (Remark 4 and Section 5.3).
- `Papers/arxiv-2209.09051/ReedMullerDescendants.lean` — Mattson–Solomon exponent-set character-
  ization of `TauCeti.reedMullerCode (ZMod 2) r m` (Appendix C), exact DD/DA closure and parameter
  identities for `RM(r, m)`, and permutation equivalence of the half-space-projected minimal DD
  with `RM(r - 1, m - 1)` (Section 4.4).
- `Papers/arxiv-2209.09051/DecodingAndComplexity.lean` — BMS LLR formulas (Equation (4)),
  `derivativeLLR`, `getVote`, `Remark 1` ($L_\infty = 0$), Algorithms 1 and 2 (`ddAlg`, `mddAlg`)
  and their shift equivalence (`mddAlg_eq_ddAlg`), Proposition 6 flop counts (`ddIterationFlops`),
  and Section 4.3 / Section 5.3 OSD(1) flop evaluations (`ddOsd1IterationFlops`).
- `Papers/arxiv-2209.09051/CodeExamples.lean` — Primitive splitting fields `GF(16)`, `GF(64)`,
  `GF(128)`, `GF(256)` (`AdjoinRoot`) and kernel-verified sparse `GF(2)[X]`, cyclotomic-coset,
  BCH zero-set, and linear-independence certificates.
- `Papers/arxiv-2209.09051/DerivCertBridge.lean` — Kernel-verified `Option (Fin n)` bitmask bridge
  (`extCoordEquiv`, `vecOfExtMask`), `GF(2^m)` translation-table and directional-derivative
  certificates, and rank/kernel dimension certification for minimal DDs.
- `Papers/arxiv-2209.09051/WorkedExamples.lean` — Euclidean Geometry exponent sets `egExponentSet`,
  Examples 1–3 over `GF(16)` (including equivalence of `D(ex1Code)` to `TauCeti.reedMullerCode 1 4`,
  explicit generator/derivative matrices, and `(16, 3, 8)` minimal DD), Section 4.3 `(64, 24)`
  and `(64, 45)` eBCH/EG codes, and Section 4.5 `(256, 175)` EG and `DA(256, 191)` ascendant.
- `Papers/arxiv-2209.09051/TableExamples.lean` — Table 1 (`tb: eBCH codes`, Section 5.3): full
  parameter and BCH/minimal-DD verification for `(128, 36)`, `(256, 37)`, and `(256, 79)` eBCH
  codes and their cyclic and minimal derivative descendants.
- `Papers/arxiv-2209.09051/Errata.lean` — Genuine-carrier counterexamples and adjusted formulations for
  the formalization notes recorded in `## Formalization Notes`.
