# Quantum Jumbled Pattern Matching (`arXiv:2203.00164v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Quantum jumbled pattern matching*
- **Author(s)**: Julio Juárez-Xochitemol, Edgar Chávez
- **Copyright**: Copyright © 2022 Julio Juárez-Xochitemol, Edgar Chávez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00164v1 (`arXiv:2203.00164v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of *Quantum jumbled pattern matching* by Julio
Juárez-Xochitemol and Edgar Chávez (`arXiv:2203.00164v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside
`namespace Papers.arxiv_2203_00164` and reuse canonical `Mathlib`, `TauCeti`, and
`CslibFrontier` libraries (`hammingDist`, `Nat.nth Nat.Prime`, `perm_of_prod_eq_prod`,
`Cslib.Quantum.ket`, `Cslib.Quantum.grover`, `Cslib.Quantum.randomGrover_search`, and
`Cslib.Quantum.orSearch_spec`).

## Modules

- `Papers/arxiv_2203_00164.lean` — Top-level re-export umbrella.
- `Papers/arxiv_2203_00164/Parikh.lean` — Jumbled matching, discrete jumbled semi-metric,
  Parikh vectors, sliding windows, JPM occurrences, window Parikh-vector alphabet bound,
  prime alphabet encoding, and Theorem 1 (`main.tex:327–333`).
- `Papers/arxiv_2203_00164/PatternMatching.lean` — Definitions 1–3 (Hamming distance,
  `k`-differences pattern matching, closest pattern matching — Definition 3),
  Mateus–Omar initial state Eq. (1), symbol oracle Eq. (2)–Eq. (3),
  Grover diffusion `D_N`, and sliding-window subspace reflection (`main.tex:178–260`).
- `Papers/arxiv_2203_00164/QuantumJPM.lean` — First-approach reversible translation `U_p`,
  second-approach literal product operator `Q_Π` (Definition 4, `main.tex:337–343`),
  literal superposition Eq. (9) (`main.tex:347–351`), reversible unitary ancilla
  realizations and compute–phase–uncompute oracle identity, JPM query function Eq. (10),
  and `O(√N)` online quantum JPM search and decision bounds (`main.tex:276–369`).

## Main Definitions and Results

| Source (`main.tex`, `arXiv:2203.00164v1`) | Lean declaration(s) in `Papers.arxiv_2203_00164` |
| :--- | :--- |
| Jumbled match & semi-metric (§1, L41, L45) | `JumbleMatch`, `jumbledDist`, `jumbledDist_triangle`, `exists_ne_jumbledDist_eq_zero` |
| Parikh vector & JPM (§2, L54–58) | `parikhVector`, `parikhVector_eq_card_positions`, `parikhVector_eq_iff_perm`, `jpmMatches`, `jpmMatchesOfParikh` |
| Sliding-window update (§3, L60) | `windowVec`, `parikhVector_windowVec_succ` |
| Definition 1: Hamming Distance (§4, L185–187) | `hammingDistance` (reusing `Mathlib`'s `hammingDist`) |
| Definition 2: Pattern Matching with at most `k` differences (§4, L188–190) | `kDifferencesMatches`, `kDifferencesMatches_mono`, `mem_kDifferencesMatches_zero_iff` |
| Definition 3: Closest Pattern Matching (§4, L191–194) | `minHammingDist`, `IsClosestPatternMatch`, `isClosestPatternMatch_iff_min_kDifferences` |
| Mateus–Omar preparation Eq. (1)–Eq. (3) & diffusion (§4.1, L196–260) | `mateusInitialState`, `norm_mateusInitialState`, `finrank_windowSubspace`, `windowEmbed`, `letterQueryFn`, `letterPhaseOracle`, `letterPhaseOracle_ket`, `groverDiffusion`, `windowDiffusion_windowEmbed` |
| First approach `|Σ'| ≤ N - M + 1` & `U_p` (§6.1, L277–306) | `windowParikhAlphabet`, `card_windowParikhAlphabet_le`, `parikhCode`, `reversibleParikhOperator` |
| Prime alphabet encoding (§6.2, L308–320) | `primeEncode`, `firstPrimes`, `primeWordProd`, `primeVecProd` |
| Theorem 1: `P(α) = P(β) ↔ ∏ αᵢ = ∏ βᵢ` (§6.2, L327–333) | `parikhVector_eq_iff_prod_eq_of_mem_firstPrimes`, `parikhVector_eq_iff_primeWordProd_eq`, `parikhVector_ofFn_eq_iff_primeVecProd_eq` |
| Definition 4: Product operator `Q_Π` & Eq. (9) (§6.2, L337–352) | `productOperator`, `productOperator_ket`, `literalParikhSuperposition`, `reversibleProductOperator`, `reversibleProductOperatorOnWindows`, `reversibleParikhSuperposition`, `compute_phase_uncompute_jpm` |
| JPM query function `f_p` Eq. (10) (§6.2, L356–365) | `jpmQueryFn`, `primeJpmQueryFn`, `primeJpmQueryFn_eq_jpmQueryFn` |
| Multi-occurrence Grover / BBHT `O(√N)` query complexity (§6.2–§7, L355–369) | `jpm_grover_matchProb`, `jpm_unique_match_grover_success`, `quantumJpmSearch_spec`, `quantumJpmDecision_spec`, `quantumJpmSearch_queries_isBigO_sqrt`, `quantumJpmDecision_queries_isBigO_sqrt`, `quantumJpm_nonvacuity` |

## Formalization Notes

All references below are to the compiled LaTeX source (`main.tex`) of `arXiv:2203.00164v1`:

1. **Reversibility of `U_p` (`main.tex:285–287`) and `Q_Π` (`main.tex:337–343`), and normalization of Eq. (9) (`main.tex:347–352`)**:
   In Section 6.1, the paper writes the translation operator as `U_p |k, ..., k+M-1⟩ = |P_k⟩`
   (Eq. (6), `main.tex:285–287`), and in Section 6.2 it defines
   `Q_Π |α_k, ..., α_{k+M-1}⟩ = |α_k · … · α_{k+M-1}⟩` (Definition 4, `main.tex:337–343`) and
   `|ψ₁⟩ = (1 / √(N - M + 1)) ∑_k |P_k⟩` (Eq. (9), `main.tex:347–352`), explicitly noting that
   distinct windows can share the same Parikh vector (`main.tex:352`). As an unindexed linear
   map without an ancilla register, `productOperator` is non-injective and annihilates a unit
   vector whenever `|Σ| ≥ 2` and `M ≥ 2` (`Papers.arxiv_2203_00164.productOperator_not_injective_of_two_le`,
   `Papers.arxiv_2203_00164.productOperator_exists_unit_ker_of_two_le`), and the unindexed
   superposition `literalParikhSuperposition` has unit norm if and only if all `N - M + 1`
   windows have pairwise distinct Parikh vectors
   (`Papers.arxiv_2203_00164.norm_literalParikhSuperposition_eq_one_iff`; for `T = ![0, 1, 0]`
   and `M = 2`, its squared norm is `2 ≠ 1`,
   `Papers.arxiv_2203_00164.exists_text_norm_literalParikhSuperposition_ne_one`). Using the
   standard reversible ancilla construction (consistent with the reversible gates described in
   Figure 3, `main.tex:298–303`), `reversibleParikhOperator`, `reversibleProductOperator`, and
   `reversibleProductOperatorOnWindows` are unitary operators (`LinearIsometryEquiv`),
   `reversibleParikhSuperposition` unconditionally has unit norm `1`
   (`Papers.arxiv_2203_00164.norm_reversibleParikhSuperposition`), and conjugating the
   target-register phase check yields the exact JPM phase oracle with a clean ancilla
   (`Papers.arxiv_2203_00164.compute_phase_uncompute_jpm`).
2. **Sliding-window diffusion operator (`main.tex:230`)**:
   In the summary of Mateus and Omar's preparation, `main.tex:230` writes the diffusion operator
   as `D_N ⊗ I^{M-1}` (`firstRegisterDiffusion`). Because the `M` registers of `|ψ₀⟩` are
   entangled across consecutive positions, `D_N ⊗ I^{M-1}` does not preserve the
   `(N - M + 1)`-dimensional sliding-window subspace when `M ≥ 2`
   (`Papers.arxiv_2203_00164.not_mem_windowSubspace_firstRegisterDiffusion_mateusInitialState`
   at `N = 3, M = 2`). Diffusing about `|ψ₀⟩` on the sliding-window subspace (`windowDiffusion`)
   intertwines exactly with `groverDiffusion (N - M + 1)`
   (`Papers.arxiv_2203_00164.windowDiffusion_windowEmbed`), matching the `(N - M + 1)`-state
   Grover/BBHT search model used in `QuantumJPM.lean`.
3. **Parikh-vector alphabet `Σ'` (`main.tex:281` vs. `main.tex:352`)**:
   Section 6.1 (`main.tex:281`) defines `Σ'` as the alphabet of occurring Parikh vectors and
   states `|Σ'| ≤ N - M + 1` (`Papers.arxiv_2203_00164.card_windowParikhAlphabet_le`), while
   Section 6.2 (`main.tex:352`) writes `Σ' = {0, 1, ..., |p|}`. The set `{0, 1, ..., |p|}` is
   the range of each individual coordinate of a length-`|p|` Parikh vector
   (`parikhVector_le_length`), whereas the set of distinct occurring Parikh vectors can exceed
   `|p| + 1` (`Papers.arxiv_2203_00164.exists_text_card_windowParikhAlphabet_gt_patternLength_succ`
   exhibits `6 > 3` distinct Parikh vectors for `|Σ| = 3`, `M = 2`, `N = 7`).
4. **Search and decision scope for `O(√N)` query complexity (`main.tex:41, 278, 355–369`)**:
   The abstract (`main.tex:41`) states JPM as determining all jumbled-matching substrings, while
   Section 6 (`main.tex:278, 355`) and Section 7 (`main.tex:368`) describe detecting a jumbled
   match position using Grover's iterator for multiple occurrences (Boyer–Brassard–Høyer–Tapp)
   in `O(√N)` queries. The formalized complexity theorems (`quantumJpmSearch_spec`,
   `quantumJpmDecision_spec`, `quantumJpmSearch_queries_isBigO_sqrt`,
   `quantumJpmDecision_queries_isBigO_sqrt`) establish this `O(√N)` query bound for finding a
   jumbled match position (for any unknown positive multiplicity) and for deciding existence
   with error at most `1 / 3` (and zero false positives).
