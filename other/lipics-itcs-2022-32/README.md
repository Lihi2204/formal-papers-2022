# Small Hazard-Free Transducers (`lipics-itcs-2022-32`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2022.32`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Small Hazard-Free Transducers*
- **Author(s)**: Johannes Bund, Christoph Lenzen, and Moti Medina
- **Copyright**: Copyright © Johannes Bund, Christoph Lenzen, and Moti Medina (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2022-32`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.32; LIPIcs ITCS 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of *"Small Hazard-Free Transducers"* (LIPIcs ITCS 2022), proved unconditionally under standard Lean axioms using the Boolean circuit framework from `Cslib.Circuits` and Kleene three-valued logic from `Cslib.Logic.Kleene`.

The central result (**Theorem 27**) shows that for any finite-state transducer (Mealy machine) `T : MealyMachine S (B^ℓ) (B^m)` and parameters `k : ℕ`, `ℓ, m, n ≥ 1`, there exists a `k`-bit hazard-free De Morgan circuit computing the length-`n` transcription function `τ_{T, n} : B^(n*ℓ) → B^(n*m)` of size

$$O\!\left(\left(\kappa^3 + \frac{2^\ell}{\ell}\kappa^2 + 2^\ell \kappa \lambda\right) n\right)$$

and depth $O(\log_2 \kappa \cdot \log_2 n + \ell)$, where $\kappa = |P_{2^k}(S)| = \sum_{i=0}^{\min(|S|, 2^k)} \binom{|S|}{i}$ and $\lambda = \min\!\left(m, 2^{|S| \cdot 2^\ell}\right)$. When every output preimage satisfies $|A_{\sigma, j}| \le 2^k$, the size bound tightens to $O\!\left(\left(\kappa^3 + \frac{2^\ell}{\ell}\kappa^2 + 2^\ell \lambda\right) n\right)$. Specializing to full hazard-freeness yields **Corollary 8** (size $O((2^{3|S|} + 2^{2|S|+\ell}/\ell + 2^\ell \lambda) n)$, depth $O(|S| \log_2 n + \ell)$), and when $2^k < |S|$, bounding $\kappa \le 2 |S|^{2^k}$ yields **Corollary 9** (size $O((|S|^{3 \cdot 2^k} + (2^\ell/\ell) |S|^{2 \cdot 2^k} + 2^\ell |S|^{2^k} \lambda) n)$, depth $O(2^k \log_2 |S| \log_2 n + \ell)$).

All asymptotic bounds are established with explicit universal constants (`48` for Theorems 19 and 27 and Corollary 8; `384` for size and `96` for depth in Corollary 9).

## Module Structure & Formalized Results

All public declarations live in `namespace Papers.lipics_itcs_2022_32` and are re-exported by `Papers/lipics_itcs_2022_32.lean`.

| Module | Paper Items | Key Lean Declarations |
| :--- | :--- | :--- |
| `Kleene.lean` | Table 1; Defs. 1, 2, 4, 5; Obs. 3 | `kleeneInterpretation`, `superpose`, `superposeFamily`, `res`, `unknownCount`, `observation_3`, `hazardFreeExt`, `Implements`, `HasHazard`, `IsKBitHazardFree`, `IsHazardFree`, `monotone_circuit_isHazardFree` |
| `Circuits.lean` | Defs. 12, 17; Cors. 13, 14; Obs. 15; Lem. 18 | `orTreeCircuit`, `mux1Circuit`, `mux1BitCircuit`, `muxCircuit`, `corollary_13`, `boolMatMul`, `kleeneMatMul`, `observation_15`, `matMulCircuit`, `corollary_14`, `monotoneRes`, `lemma_18` |
| `Prefix.lean` | Ladner–Fischer prefix; Cor. 22 | `leftPrefixProd`, `parallelPrefixCircuit`, `prefixMatProd`, `prefixMatMulCircuit`, `corollary_22` |
| `Jukna.lean` | Thm. 19 | `univHazardFreeDag`, `juknaSplitCircuit`, `juknaCircuit`, `theorem_19_nat`, `theorem_19`, `juknaMultiCircuit`, `juknaMultiCircuit_spec` |
| `UniversalEncoding.lean` | Defs. 6, 7, 10; Lem. 16; Thm. 11; Cors. 20, 21 | `MealyMachine`, `MealyMachine.stateAt`, `MealyMachine.transcription`, `MealyMachine.transcriptionBits`, `BoundedPowerset`, `card_boundedPowerset`, `universalMatrix`, `stateVec`, `lemma_16`, `theorem_11`, `corollary_20_literal_false`, `corollary_20_repaired`, `corollary_21`, `prefixMatProdGen_mul_stateVec` |
| `OutputReadout.lean` | Defs. 23, 25; Lems. 24, 26; Steps 1–4 pipeline | `outputPreimage`, `lemma_24`, `preimageCover`, `lemma_26`, `constVecCircuit`, `matVecConstCircuit`, `orCoverCircuit`, `step4BitCircuit`, `step4BitCircuitSmall`, `transducerCircuitOne`, `statesCircuit`, `step4SingleCircuit`, `step4SingleCircuitSmall`, `assembleTransducer` |
| `Main.lean` | Thm. 27; Cors. 8, 9; Sec. 3 examples | `theorem_27`, `theorem_27_small_preimage`, `corollary_8`, `corollary_9`, `shiftTransducer`, `shiftTransducer_witness`, `mod3Transducer_corollary_9_witness` |

## Formalization Notes

1. **Corollary 20 (column cardinality condition)**: The paper states Corollary 20 as an unrestricted matrix identity `(M_{E(·)})_u(x) = (M_{E_{n-1}})_u(x_{n-1}) ·_u ... ·_u (M_{E_0})_u(x_0)` for inputs `x` with at most `k` unstable bits. However, the inductive application of Theorem 11 at column `A ∈ P_{2^k}(S)` requires `|res(x)| · |A| ≤ 2^k` so that the union `⋃_{y ∈ res(x)} f_y(A)` fits inside `P_{2^k}(S)`. Without this restriction on `|A|`, the literal equality fails even for `k = 1`, `|S| = 3`, `n = 2`, `ℓ = 1`, `x = (u, 0)` (`unknownCount = 1 ≤ k`), `A = {0, 1}`, and `C = {0}`, where the right-hand side evaluates to `1` while the left-hand side does not (since no subset of size `≤ 2` contains `{0, 1, 2}`). This is formally witnessed by `Papers.lipics_itcs_2022_32.corollary_20_literal_false`, and the sharp repaired statement under `2 ^ unknownCount x * A.val.card ≤ 2 ^ k` is proved as `Papers.lipics_itcs_2022_32.corollary_20_repaired`. Importantly, Theorem 27 and Corollaries 8–9 are completely unaffected: Steps 1–3 only evaluate the prefix product on the state vector `e^(s₀)` (column `{()}` of size `1`), proved directly via associativity and Corollary 21 in `Papers.lipics_itcs_2022_32.prefixMatProdGen_mul_stateVec`.
2. **Corollary 21 (sharper cardinality bound)**: The paper states the cardinality condition in Corollary 21 as `|J| · |S'| ≤ k` (a typographical slip for `2^k`). In fact, applying Theorem 11 with the singleton column `{()}` of size `1` shows that only `|S'| ≤ 2^k` is required, with no upper bound needed on `|J|`. We formalize this stronger statement in `Papers.lipics_itcs_2022_32.corollary_21`.
3. **Explicit nonemptiness and positivity hypotheses**: Since superposition `*` (Definition 1) is defined over nonempty families, `theorem_11`, `corollary_21`, `lemma_24`, and `lemma_26` take explicit `Nonempty` hypotheses on their index finsets. Likewise, `theorem_27`, `theorem_27_small_preimage`, `corollary_8`, and `corollary_9` take explicit positivity assumptions `1 ≤ ℓ`, `1 ≤ m`, `1 ≤ n` (ensuring `2^ℓ / ℓ` and `log₂ n` are well-behaved without relying on Lean division-by-zero or `log 0 = 0` conventions), while dropping the paper's unused assumption `k ≤ n` in Theorem 27.
4. **Joint non-vacuity witnesses**: `Papers.lipics_itcs_2022_32.shiftTransducer_witness` instantiates `corollary_8` on the 2-state right-shift transducer from Section 3 (`n = 4`) and proves that its Kleene evaluation sends `0u10` to `00u1`. `Papers.lipics_itcs_2022_32.mod3Transducer_corollary_9_witness` instantiates `corollary_9` (and hence `theorem_27`) on a 3-state modulo-3 counter transducer with `k = 1` (`2^1 < 3`), verifying all hypotheses and explicit real-valued size and depth bounds simultaneously.
