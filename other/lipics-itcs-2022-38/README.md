# Formalization of *Smaller ACC0 Circuits for Symmetric Functions* (`lipics-itcs-2022-38`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2022.38`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Brynmor Chapman and R. Ryan Williams's
ITCS 2022 paper *Smaller ACC0 Circuits for Symmetric Functions* (LIPIcs ITCS 2022, DOI
`10.4230/LIPIcs.ITCS.2022.38`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Smaller ACC0 Circuits for Symmetric Functions*
- **Author(s)**: Brynmor Chapman and R. Ryan Williams
- **Copyright**: Copyright © Brynmor Chapman and R. Ryan Williams (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2022-38`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.38; LIPIcs ITCS 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  `Papers.lipics_itcs_2022_38.SymAndHypothesis` (Hypothesis 7 — the `SYM ∘ AND` Hypothesis
  for bounded-depth linear-size, linear-fan-in `TC⁰` circuits, explicitly assumed as a hypothesis
  in Theorem 8, `Papers.lipics_itcs_2022_38.theorem8_near_optimality`).

## Formalized Results

All 22 numbered statements in the source paper (Theorems 1–4, 8, 11, 15, 16, 19, 22;
Corollaries 5, 6, 18; Propositions 9, 10, 17; Lemmas 12, 13, 14, 20, 21; and Hypothesis 7)
are formalized in `namespace Papers.lipics_itcs_2022_38` across the modules under
`Papers/lipics_itcs_2022_38/`:

| Paper Item | Lean Declaration | Module |
| :--- | :--- | :--- |
| Theorem 1 | `theorem1_depth3_cc0_small_exp`, `theorem1_all_pos_eps` | `CC0Symmetric.lean` |
| Theorem 2 | `theorem2_depth_d_cc0_symmetric` | `CC0Symmetric.lean` |
| Theorem 3 | `theorem3_cc0_multiplicative_tradeoff` | `AllenderKoucky.lean` |
| Theorem 4 | `theorem4_ac0_good_modulus_symmetric`, `theorem4_ac0_good_modulus_symmetric_orRoot` | `ACC0Symmetric.lean` |
| Corollary 5 | `corollary5_ac0_ltf` | `LtfAndTC0.lean` |
| Corollary 6 | `corollary6_tc0_bounded_fanin_simulation` | `LtfAndTC0.lean` |
| Hypothesis 7 | `SymAndHypothesis` | `LinearizedSymAnd.lean` |
| Theorem 8 | `theorem8_near_optimality` | `LinearizedSymAnd.lean` |
| Proposition 9 | `proposition9_mod_mul_simulation`, `proposition9_modZero_mul_simulation` | `ModCircuits.lean` |
| Proposition 10 | `proposition10_linearization_dvd`, `proposition10_linearization_not_dvd`, `proposition10_and_of_mod_circuit` | `ModCircuits.lean` |
| Theorem 11 | `theorem11_lucas_prime_pow` | `ModCircuits.lean` |
| Lemma 12 | `lemma12_esymm_prime_pow` | `ModCircuits.lean` |
| Lemma 13 | `lemma13_esymm_arithmetic_circuit` | `ArithmeticCircuits.lean` |
| Lemma 14 | `lemma14_randomized_coin_problem` | `CoinProblem.lean` |
| Theorem 15 | `theorem15_depth3_cc0_symmetric` | `CC0Depth3.lean` |
| Theorem 16 | `theorem16_emaj_mod6_poly` | `ModProgramOps.lean` |
| Proposition 17 | `proposition17_prime_pow_mod_poly`, `proposition17_mod2`, `proposition17_mod3` | `ModProgramOps.lean` |
| Corollary 18 | `corollary18_depth3_cc0_mod6` | `CC0Depth3.lean` |
| Theorem 19 | `theorem19_ac0_42_symmetric` | `ACC0Symmetric.lean` |
| Lemma 20 | `lemma20_arithmetic_to_ac0mod`, `lemma20_arithmetic_to_ac0mod_scaled` | `ArithmeticToACC0.lean` |
| Lemma 21 | `lemma21_arithmetic_to_ac0mod_rad`, `lemma21_arithmetic_to_ac0mod_rad_scaled` | `ArithmeticToACC0Rad.lean` |
| Theorem 22 | `theorem22_ac0_42_mod_m` | `Mod42Circuit.lean` |

## Module Structure

- `ModCircuits.lean`: `MOD_m` / `MOD_m^c` circuit foundations (`modSignature`, `extGateCost`),
  Propositions 9–10, Lucas's prime-power theorem (Theorem 11), and elementary symmetric
  polynomial modulo-prime-power identities (Lemma 12).
- `LinearizedSymAnd.lean`: Generalized linearized `SYM ∘ AND` collapse for modular polynomial
  towers (replacing Beigel–Tarui's quadratic fan-in blowup with linear fan-in growth),
  Hypothesis 7 (`SymAndHypothesis`), and Theorem 8 (`theorem8_near_optimality`).
- `ModProgramOps.lean`: Modular program composition, polynomial-to-`MOD_6` layer compilation,
  Proposition 17, and Theorem 16.
- `CC0Depth3.lean`: Depth-3 `MOD_m` symmetric circuits (Theorem 15) and depth-3 `MOD_6`
  circuits (Corollary 18).
- `CC0Symmetric.lean`: Prime-product choice, Theorem 1 (`theorem1_depth3_cc0_small_exp`,
  `theorem1_all_pos_eps`), the boundary witness `theorem1_boundary_counterexample`, and
  Theorem 2 (`theorem2_depth_d_cc0_symmetric`).
- `SymCircuits.lean` & `AllenderKoucky.lean`: Symmetric-gate circuit model, base-`B`
  carry-save reduction (Allender–Koucký), and Theorem 3 (`theorem3_cc0_multiplicative_tradeoff`).
- `ExtProgramOps.lean` & `RestrictExt.lean`: Unbounded-fan-in `AC⁰[m]` (`Unbounded.extSignature`)
  program composition, input restriction, root-gate merging, and chained-negation collapse
  (`collapseNotCircuit`).
- `ArithmeticCircuits.lean`: Alternating depth-`2h` `+`/`×` arithmetic circuits over `ℤ/pℤ`,
  Lemma 13 (`lemma13_esymm_arithmetic_circuit`), and `lemma13_depth2_mul_counterexample`.
- `ArithmeticToACC0.lean`, `ArithmeticToACC0Rad.lean`, & `Mod42Circuit.lean`: Conversion of
  alternating arithmetic circuits over `ℤ/pℤ` to `AC⁰[m]` circuits via discrete-logarithm
  encoding (Lemma 20), radical-modulus reduction (Lemma 21), and `AC⁰[42]` modular divisibility
  circuits (Theorem 22, `theorem22_ac0_42_mod_m`).
- `CoinTreeBase.lean` & `CoinProblem.lean`: Randomized `AC⁰` coin-problem trees
  (Amano's construction), Lemma 14 (`lemma14_randomized_coin_problem`), the deterministic depth-2
  witness `lemma14_depth2_deterministic_lower_bound`, and combined symmetric circuit synthesis.
- `ACC0Symmetric.lean`: Good-modulus predicate (`IsGoodModulus`), Theorem 19
  (`theorem19_ac0_42_symmetric`), and Theorem 4 (`theorem4_ac0_good_modulus_symmetric`).
- `MurogaLtf.lean` & `LtfAndTC0.lean`: Muroga's integer-weight theorem for LTFs
  (`exists_int_weights_of_ltfEval`), base-`R` carry-lookahead addition (`baseR_carry_lookahead`),
  Corollary 5 (`corollary5_ac0_ltf`), and Corollary 6 (`corollary6_tc0_bounded_fanin_simulation`).

## Formalization Notes

1. **Theorem 1 boundary case (`ε > 0`, modulus bound `(1/ε)^(2/ε)` vs `max 30 ((1/ε)^(2/ε))`):**
   In the source statement of Theorem 1, for every `ε > 0` there exists a modulus `m ≤ (1/ε)^(2/ε)`
   such that every symmetric function on `n` bits has depth-3 `MOD_m` circuits of size
   `exp(O(n ^ ε))`. For `0 < ε ≤ 1/3`, `theorem1_depth3_cc0_small_exp` proves the exact literal
   bound `m ≤ (1/ε)^(2/ε)`. However, at the large-`ε` boundary (`ε = 1/2` and `ε = 1`),
   `(1/ε)^(2/ε)` evaluates to `< 30` (in fact `16 < 30`) and `1 < 6`, respectively, which is too
   small for the two-prime modulus construction; the formalization records this literal failure
   via the compiling witness `Papers.lipics_itcs_2022_38.theorem1_boundary_counterexample`.
   Accordingly, `theorem1_all_pos_eps` proves the theorem for all `ε > 0` with the same
   depth-3 `MOD_{p₁} ∘ MOD_{m/p₁} ∘ MOD_{p₁}` and lifted uniform `MOD_m` circuit certification
   and the relaxed modulus bound `m ≤ max 30 ((1/ε)^(2/ε))`.

2. **Lemma 13 alternating layer convention (`Σ ∘ Π` vs `Π ∘ Σ` at depth `2h`):**
   Lemma 13 constructs an alternating depth-`2h` arithmetic circuit over `ℤ/pℤ` computing the
   elementary symmetric polynomial `e_k` of size `O(n ^ (C · k ^ (1/h)))`. When `h = 1`
   (depth 2), a `Σ ∘ Π` (sum of products) circuit computes `e_k` directly, whereas a `Π ∘ Σ`
   (product of linear forms) circuit cannot represent `e_2(x_1, x_2, x_3)` at all because
   `e_2` is irreducible over `ℤ/pℤ`. The formalization uses `Σ`-top alternating circuits
   (`AltArithCircuit`), matching the inductive proof of Lemma 13, and records the irreducibility
   obstruction for `Π`-top depth-2 circuits in the compiling witness
   `Papers.lipics_itcs_2022_38.lemma13_depth2_mul_counterexample`.

3. **Lemma 14 randomized vs deterministic depth-2 coin problem:**
   Lemma 14 (`lemma14_randomized_coin_problem`) constructs an explicit finite distribution of
   `AND`-rooted depth-`d` `AC⁰` circuits solving the weight-separation problem `D_{i, j}` on `n`
   bits with gap `Δ = |i - j|` (and amplified error bounds `≤ 1/(4n)` and `≤ exp(-7n)`) of size
   `exp(C * (((n / Δ) * log(n + 2))^(1/(d - 1)) + log(n + 2)))`, ready for union-bound
   derandomization in Theorems 4 and 19. In contrast, for `d = 2`, a *deterministic* CNF on `4m`
   variables separating Hamming weight `3m` from Hamming weight `m` requires at least `(4/3)^m`
   clauses, illustrating why randomization is essential in Lemma 14. This lower bound is verified
   by the compiling witness `Papers.lipics_itcs_2022_38.lemma14_depth2_deterministic_lower_bound`.

4. **Padding modulus and top gate in Theorems 4 and 19:**
   To combine the modular weight-congruence circuits (Theorem 22 / Lemma 21) with the
   approximate weight-window circuits (Lemma 14), the formalization pads inputs so that the
   modular period `M` strictly separates distinct residues inside each `±M/4` window,
   producing an `OR`-rooted `AC⁰[m]` circuit (`theorem4_ac0_good_modulus_symmetric_orRoot`)
   of depth `d` and size `exp(O(n ^ (α / d) · log n))` that immediately yields
   `theorem4_ac0_good_modulus_symmetric` and `theorem19_ac0_42_symmetric`.

5. **Gate basis in Corollary 6 (`TC⁰` simulation by `AC⁰[m]`):**
   In Corollary 6, each bounded-fan-in threshold (symmetric) gate of a depth-`d'` `TC⁰` circuit
   is replaced by an `AC⁰[m]` circuit from Theorem 4 (`theorem4_ac0_good_modulus_symmetric`).
   The resulting circuit uses `AND`, `OR`, `NOT`, and `MOD_m` gates
   (`Unbounded.extInterpretation (modGate m)`), rather than `MOD_m`-only gates, matching the
   proof in the paper and formalized in `corollary6_tc0_bounded_fanin_simulation`.
