# Delay Encryption by Cubing (`arXiv:2205.05594`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Ivo Maffei and A. W. Roscoe,
*Delay Encryption by Cubing* (`arXiv:2205.05594`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems.

## Source & Attribution

- **Title**: *Delay Encryption by Cubing*
- **Author(s)**: Ivo Maffei, A. W. Roscoe
- **Copyright**: Copyright © 2022 Ivo Maffei, A. W. Roscoe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.05594 (`arXiv:2205.05594v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Open conjectures modeled as `Prop` definitions (not kernel axioms):**
  - `Papers.arxiv_2205_05594.SequentialityConjecture` — Section 2 Conjecture 1 (`main.tex:115-119`), formulated as a `Prop` predicate over multiplication DAG depth vs. sequential modular squaring.

## Formalized Results

All public declarations live in `namespace Papers.arxiv_2205_05594` and are re-exported by
`Papers/arxiv_2205_05594.lean`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Conjecture 1 (Sec. 2, lines 115–119) & DAG depth bound | `MulDag`, `mulDag_depth_ge_log`, `SequentialityConjecture` | `SafePrime.lean` |
| Cubing encryption / decryption (Sec. 2.1–2.2, lines 138–166) | `IsSafePrime`, `encryptCube`, `decryptCube`, `cubing_decrypt_eq`, `cubing_bijective`, `pow_three_injective`, `not_cubing_injective_seven` | `SafePrime.lean` |
| Theorem 1 (Sec. 2.3, lines 218–239) — safe-prime minimality | `theorem_safe_prime_minimal`, `easyCount_safePrime_eq_two`, `two_le_easyCount`, `three_inv_mod_formula`, `counterexample_safe_prime_prime`, `counterexample_safe_prime_composite`, `theorem_safe_prime_minimal_nonvacuous` | `SafePrime.lean` |
| Order distribution & padding checks (Sec. 2.3, lines 244–270) | `card_order_q_eq_order_two_q`, `padding_order_check_iff`, `randomised_padding_bound_iff` | `SafePrime.lean` |
| Chained delays & GCD attack on swapping neighbors (Sec. 3.1, lines 280–330) | `chainedDelay_bijective`, `exists_poly_eval_eq`, `gcd_injective_poly_X_pow_sub_X`, `swapping_neighbors_two_round_poly`, `swapping_neighbors_gcd_attack` | `Chaining.lean` |
| Small-domain FPE constructions (Sec. 3.2, Figures 4–8, lines 341–462) | `bonehPerm`, `cycleWalk_bijective`, `bothEndsPerm_bijective`, `thorpRound_bijective`, `swapOrNotRound_involutive`, `swapOrNotRound_bijective`, `mixAndCut_bijective` | `Chaining.lean` |
| Sliding-window exponentiation, Barrett & Montgomery reduction, delayed reduction, Toom–Cook (Sec. 4.1–4.3, lines 522–711) | `slidingWindowExp_eq_pow`, `barrettRaw_spec`, `barrettReduce_eq_mod`, `barrett_strict_gt_counterexample`, `montgomeryRedc_spec`, `montgomery_square_modEq`, `delayedReductionCost_min_at_one`, `toomCook_eval_eq_mul` | `Algorithms.lean` |
| Post-quantum / discrete-log oracle analysis (Sec. 5, lines 914–1060) | `dlog_oracle_recovers_plaintext`, `sum_dlogBitsizeProb_eq_one`, `dlog_expected_bitsize_eq`, `dlog_saving_prob_eq`, `binary_tree_pow_eq` | `Algorithms.lean` |
| Proposition 1 (Sec. 4.5, lines 788–790): `n`-bit addition circuit | `exactAddCircuit`, `prop_addition_circuit` | `CircuitArithmetic.lean` |
| Proposition 2 (Sec. 4.5, lines 791–793): `k`-operand iterated addition circuit | `csaTree`, `iteratedAddCircuit`, `prop_iterated_addition_circuit` | `CircuitArithmetic.lean` |
| Proposition 3 (Sec. 4.5, lines 794–796): `n`-bit multiplication circuit | `exactMulCircuit`, `prop_multiplication_circuit` | `CircuitArithmetic.lean` |
| Theorem 2 (Sec. 4.5, lines 800–802, Figure 16): Beame et al. iterated multiplication circuit | `beameIteratedMulCircuit`, `bsVal_eval_beameIteratedMulCircuit`, `theorem_beame_iterated_mul` | `BeameCRT.lean` |
| Okabe fixed-exponent powering & CRT/Newton/Barrett circuits (Figure 15, lines 829–851) | `barrettReduceCircuit`, `newtonRecipCircuit`, `crtReconstructCircuit`, `okabePowCircuit` | `BarrettCircuit.lean`, `NewtonRecipCircuit.lean`, `CRTReconCircuit.lean`, `BeameCRT.lean` |
| Theorem 3 (Sec. 4.5, lines 803–805, Figure 14): Hamano et al. modular exponentiation circuit | `hamanoBlockCircuit`, `hamanoRoundsCircuit`, `modMulTreeCircuit`, `hamanoCoreCircuit`, `theorem_hamano_mod_pow`, `theorem_hamano_mod_pow_nonvacuous` | `HamanoBlocks.lean`, `HamanoCircuit.lean` |

## Module Overview

- `Papers/arxiv_2205_05594.lean`: umbrella module re-exporting all 11 submodules.
- `Papers/arxiv_2205_05594/SafePrime.lean`: multiplication DAG lower bound, `SequentialityConjecture`, `IsSafePrime`, cubing encryption/decryption, Theorem 1, counterexamples, and padding analyses.
- `Papers/arxiv_2205_05594/Chaining.lean`: chained delay bijections, polynomial GCD attack on swapping neighbors, and small-domain FPE permutations.
- `Papers/arxiv_2205_05594/Algorithms.lean`: sliding-window exponentiation, Barrett and Montgomery modular reduction, delayed-reduction optimality, Toom–Cook multiplication identity, and Section 5 discrete-logarithm analyses.
- `Papers/arxiv_2205_05594/CircuitCombinators.lean`: fan-in-2 Boolean circuit combinators (bit-string valuation, slicing, zero-extension, shifting, subtractor/comparator, conditional subtraction, decoder, lookup tables) built on `Cslib` and `CslibFrontier`.
- `Papers/arxiv_2205_05594/CircuitArithmetic.lean`: carry-lookahead exact addition, 4-to-2 CSA tree iterated addition, and exact multiplication (Section 4.5 Propositions 1–3).
- `Papers/arxiv_2205_05594/BarrettCircuit.lean`: variable-modulus and constant-modulus Barrett reduction circuits and MSB normalization / one-hot right-shift circuits.
- `Papers/arxiv_2205_05594/NewtonRecipCircuit.lean`: exact pure-`ℕ` Newton reciprocal circuit `m ↦ ⌊2^(L+1)/m⌋` in depth `O((log(n + L))^2)`.
- `Papers/arxiv_2205_05594/CRTReconCircuit.lean`: unconditional Chebyshev prime cutoff (`Mathlib.NumberTheory.Chebyshev`), pure-`ℕ` CRT reconstruction circuit, and small-prime modular reduction.
- `Papers/arxiv_2205_05594/BeameCRT.lean`: Beame et al. iterated multiplication (Theorem 2) via `CslibFrontier`'s primitive-root discrete logarithms (`ZMod.generatorLogSum_spec`) and Okabe fixed-exponent powering circuit.
- `Papers/arxiv_2205_05594/HamanoBlocks.lean`: parallel Okabe–Barrett blocks, `R`-round sequential table builder, reciprocal slicing, and balanced binary-tree modular product circuit.
- `Papers/arxiv_2205_05594/HamanoCircuit.lean`: full Hamano et al. modular exponentiation circuit (Theorem 3) with asymptotic depth/size analysis and non-vacuity witness.

## Formalization Notes

During formalization of `arXiv:2205.05594` (`main.tex`), the
following mathematical boundary conditions and pseudocode details were clarified and formally
witnessed under standard Lean axioms:

1. **Competing-modulus hypothesis in Theorem 1 (`main.tex:218-239`, `arXiv:2205.05594`)**:
   The proof at `main.tex:232` establishes the universal lower bound $K^\varepsilon_{m'} \ge 2$
   for every competing modulus $m'$ satisfying $\varepsilon < H_{m'}$. The theorem statement at
   `main.tex:219` states the restriction $3 \le \varepsilon < H_m$ only on the safe prime $m$,
   omitting $\varepsilon < H_{m'}$ on competing moduli $m'$ (even among moduli of the same
   bitsize). Without $\varepsilon < H_{m'}$, a competing modulus can satisfy $H_{m'} \le \varepsilon$
   and achieve $K^\varepsilon_{m'} = 1 < 2 = K^\varepsilon_m$:
   - `Papers.arxiv_2205_05594.counterexample_safe_prime_prime`: for 6-bit moduli, the safe prime
     $m = 59$ has $H_{59} = 6$ and $K^5_{59} = 2$, while the 6-bit prime $m' = 41$ has $H_{41} \le 5$
     and $K^5_{41} = 1 < 2$.
   - `Papers.arxiv_2205_05594.counterexample_safe_prime_composite`: for 5-bit moduli, the safe
     prime $m = 23$ has $H_{23} = 4$ and $K^3_{23} = 2$, while $m' = 16$ has $H_{16} \le 3$ and
     $K^3_{16} = 1 < 2$.
   - `Papers.arxiv_2205_05594.theorem_safe_prime_minimal` proves the exact repaired minimality
     theorem under the proof's intended hypothesis $\varepsilon < H_{m'}$, paired with the
     non-vacuity witness `Papers.arxiv_2205_05594.theorem_safe_prime_minimal_nonvacuous`.

2. **Safe-prime cubing invertibility at $p = 7$ (`main.tex:140` vs. `main.tex:234,243`, `arXiv:2205.05594`)**:
   Section 2 (`main.tex:140`) remarks that cubing is invertible in $\mathbb{Z}_p$ for any safe
   prime $p$, whereas Section 2.3 (`main.tex:234,243`) correctly adds $p > 7$. For the safe prime
   $p = 7 = 2 \cdot 3 + 1$, $3 \mid (p - 1)$ and $1^3 \equiv 2^3 \pmod 7$, so cubing is not
   injective (`Papers.arxiv_2205_05594.not_cubing_injective_seven`). Cubing is bijective for
   $p = 5$ and all safe primes $p > 7$ (`Papers.arxiv_2205_05594.cubing_bijective`).

3. **Pseudocode boundary clarifications (`arXiv:2205.05594`)**:
   - *Cycle Walking (`Figure 4`, `main.tex:347`)*: the loop line writes $c \gets E_k(m)$ rather than
     iterating $c \gets E_k(c)$; `Papers.arxiv_2205_05594.cycleWalk` implements the standard
     iteration and proves bijectivity (`cycleWalk_bijective`).
   - *Barrett reduction (`Figure 11`, `main.tex:625`)*: the final conditional writes `if r > b`
     rather than `if r ≥ b`; at $m = 2, a = 3, b = 3$ the pre-subtraction remainder is $r = 3 = b$,
     witnessed by `Papers.arxiv_2205_05594.barrett_strict_gt_counterexample`. Using $r \ge b$
     gives exact $a \bmod b$ (`barrettReduce_eq_mod`).
   - *Montgomery `REDC` (`Figure 12`, `main.tex:636,639`)*: the precomputed constant requires
     $b' \equiv -b^{-1} \pmod R$ (i.e. $R \mid b \cdot b' + 1$) rather than $b^{-1} \bmod R$, and
     the final subtraction uses $t \ge b$ (`montgomeryRedc_spec`).

## Upstream Libraries Reused

- **Mathlib**: `ZMod`, `Polynomial`, `Lagrange`, `Chebyshev` (`Chebyshev.theta_ge`,
  `Chebyshev.pi_le_log4_mul_div`), `IsPrimitiveRoot`, `Real.logb`, `Real.rpow`.
- **Cslib**: `Cslib.Computability.Circuit.Boolean.Basic` (`Circuit`, `signature`,
  `interpretation`, `FanInAtMost`, `size`, `depth`).
- **CslibFrontier**: `BitString`, `carryLookahead`, `muxCircuit`, `wordConstCircuit`,
  `Modular.multiply`, `Circuit.balanced`, `ZMod.primitiveRoots_nonempty`,
  `ZMod.generatorLogSum_spec`.
