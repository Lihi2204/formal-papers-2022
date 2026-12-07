# Formalization of `lipics-mfcs-2022-57`

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.MFCS.2022.57`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Gaps, Ambiguity, and Establishing Complexity-Class Containments via Iterative Constant-Setting*
- **Author(s)**: Lane A. Hemaspaandra, Mandar Juvekar, Arian Nadjimzadah, and Patrick A. Phillips
- **Copyright**: Copyright © Lane A. Hemaspaandra, Mandar Juvekar, Arian Nadjimzadah, and Patrick A. Phillips (retained under CC BY 4.0).
- **Source**: `lipics-mfcs-2022-57`; DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.57; LIPIcs MFCS 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This repository formalizes the complexity-theoretic definitions, ambiguity / one-way function characterizations, iterative constant-setting containment meta-theorems, and arithmetic-gap applications of Hemaspaandra, Juvekar, Nadjimzadah, and Phillips, *"Gaps, Ambiguity, and Establishing Complexity-Class Containments via Iterative Constant-Setting"* (LIPIcs MFCS 2022) in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms.

Every result is proved on genuine multi-tape Turing-machine complexity carriers (`Cslib.Complexity.InP`, `Cslib.Complexity.NP`, `Cslib.Complexity.UP`, `Cslib.Complexity.SharpP`, `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.ComputableInPolyTime`) and Lean's `Mathlib` real/asymptotic analysis and number theory libraries (including `Nat.exists_prime_lt_and_le_two_mul` for Bertrand's postulate). Conditional results on Mersenne primes explicitly carry the hypothesis `LenstraPomeranceWagstaffConjecture` as a Prop hypothesis matching the paper.

## Module Structure

- `Papers/lipics_mfcs_2022_57.lean`: Umbrella module re-exporting all seven submodules.
- [`Papers/lipics_mfcs_2022_57/Defs.lean`](Papers/lipics_mfcs_2022_57/Defs.lean): Complexity classes `UPle`, `UPleReal`, `UPleClass`, `UPleConst`, `UPleBigOConst`, `FewP`, `RC`; iterated logarithms `log2p`, `logStarReal`, `logDoubleStar`, `logDoubleStarNat`; `PPrintable`, gap notions `IsNongappyValue`, `IsNongappy`, `IsAddConstNongappy`, `IsLinearNongappy`, `IsNLogNNongappy`, `IsPolyLogExpNongappy`; `PRIMES`, `MersennePRIMES`, `mersenneCounting`, and `LenstraPomeranceWagstaffConjecture`; plus basic inclusions (`RC_pos_eq_NP`, `RC_singleton_one_eq_UP`, `UPleConst_eq_RC`, `UPleBigOConst_eq_iUnion`, `FewP_eq_UPle_poly`, `NP_subset_RC_composites`) and `logDoubleStar_le_logStar` / `logStar_sub_le_logDoubleStar`.
- [`Papers/lipics_mfcs_2022_57/OneWay.lean`](Papers/lipics_mfcs_2022_57/OneWay.lean): Partial `f(n)`-to-one one-way functions (`IsPartialOneWayFunction`) and Proposition 2.1 equivalence characterizations for `P ≠ UP_{≤ f(n)}`, `P ≠ UP_{≤ O(1)}`, `P ≠ UP_{≤ O(log n)}`, and `P ≠ FewP`.
- [`Papers/lipics_mfcs_2022_57/Counting.lean`](Papers/lipics_mfcs_2022_57/Counting.lean): Uniform `#P` closure under bounded summation (`sharpP_sum_range_mem`) and binomial coefficient selection (`sharpP_choose_mem`).
- [`Papers/lipics_mfcs_2022_57/ConstantSetting.lean`](Papers/lipics_mfcs_2022_57/ConstantSetting.lean): The iterative constant-setting construction (`iterConstTriple`), core containment (`RC_of_iterated_size_bound`), unconditional constant-ambiguity inclusion (`UPleConst_subset_RC`, `UPleBigOConst_subset_RC`, `UPleBigOConst_subset_RC_primes`), and the superlinear/subhomogeneous general frameworks (`theorem_4_7`, `theorem_4_12`, `theorem_4_12_of_real_scaling`, together with the counterexample `theorem_4_12_integer_scaling_does_not_imply_superadditive`).
- [`Papers/lipics_mfcs_2022_57/Applications.lean`](Papers/lipics_mfcs_2022_57/Applications.lean): Applications including Bertrand-based `PRIMES` nongappiness (`bertrand_primes_addConstNongappy`), `Theorem 4.1` / `Corollary 4.2` (`FewP ⊆ RC_T`), `Theorem 4.10` / `Corollary 4.11` (`UP_{≤ O(log n)} ⊆ RC_T`), `Theorem 4.13` (`UP_{≤ O(1) + log log n / (2 log k)} ⊆ RC_T`), P-printability of Mersenne primes via the Lucas–Lehmer test (`mersennePRIMES_pPrintable`), `Theorem 4.14`, and `Corollary 4.15` (under `LenstraPomeranceWagstaffConjecture`).
- [`Papers/lipics_mfcs_2022_57/IteratedLogApps.lean`](Papers/lipics_mfcs_2022_57/IteratedLogApps.lean): `Theorem 4.19` Parts 1–4 (`O(n log n)`, `n^(log n)`, `n^((log n)^O(1))`, and `2^n`-nongappy sets) and `Corollary 4.20` Parts 1–4 for `PRIMES`.
- [`Papers/lipics_mfcs_2022_57/Witnesses.lean`](Papers/lipics_mfcs_2022_57/Witnesses.lean): Joint non-vacuity witnesses (`witness_powers_of_two`, `witness_mersennePRIMES_pPrintable`, `witness_PRIMES_addConstNongappy`) on concrete infinite sets in `ℕ⁺`.

## Formalized Results Index

| Paper Item | Lean Declaration (`Papers.lipics_mfcs_2022_57.*`) | Notes |
| :--- | :--- | :--- |
| Basic equivalences (`RC_{ℕ⁺} = NP`, `RC_{1} = UP`, `UP_{≤ O(1)}`) | `RC_pos_eq_NP`, `RC_singleton_one_eq_UP`, `UPleConst_eq_RC`, `UPleBigOConst_eq_iUnion`, `FewP_eq_UPle_poly` | `Defs.lean` |
| `NP ⊆ RC_{COMPOSITES}` | `NP_subset_RC_composites` | `Defs.lean` |
| `log⊛` vs `log*` comparison | `logDoubleStar_le_logStar`, `logStar_sub_le_logDoubleStar` | `Defs.lean` |
| Proposition 2.1 (general / `O(1)` / `O(log n)` / `FewP`) | `exists_owf_of_P_ne_UPle`, `P_ne_UPle_of_exists_owf`, `P_ne_UPle_iff_exists_owf`, `P_ne_UPleBigOConst_iff_exists_owf`, `P_ne_UPleLog_iff_exists_owf`, `P_ne_FewP_iff_exists_owf` | `OneWay.lean` (see Formalization Notes) |
| Section 3 / Theorem 3.1 (`UP_{≤ k} ⊆ RC_T`, `UP_{≤ O(1)} ⊆ RC_T`, `RC_{PRIMES}`) | `UPleConst_subset_RC`, `UPleBigOConst_subset_RC`, `UPleBigOConst_subset_RC_primes` | `ConstantSetting.lean` |
| Theorem 4.1 & Corollary 4.2 (`FewP ⊆ RC_T`, `FewP ⊆ RC_{PRIMES}`) | `theorem_4_1`, `corollary_4_2` | `Applications.lean` |
| Theorem 4.7 (`f(n + c) ≤ f(n) + f(c)` regime) | `theorem_4_7` | `ConstantSetting.lean` |
| Theorem 4.10 & Corollary 4.11 (`UP_{≤ O(log n)} ⊆ RC_T`) | `theorem_4_10`, `corollary_4_11` | `Applications.lean` |
| Theorem 4.12 (`f(a) + f(b) ≤ f(a + b)` & real-scaling regimes) | `theorem_4_12`, `theorem_4_12_of_real_scaling` | `ConstantSetting.lean` (see Formalization Notes) |
| Theorem 4.13 (`n^k`-nongappiness) | `theorem_4_13` | `Applications.lean` |
| Mersenne P-printability | `mersennePRIMES_pPrintable` | `Applications.lean` |
| Theorem 4.14 & Corollary 4.15 (conditional on LPW conjecture) | `theorem_4_14`, `corollary_4_15` | `Applications.lean` |
| Theorem 4.19 (1)–(4) & Corollary 4.20 (1)–(4) | `theorem_4_19_part1`–`part4`, `corollary_4_20_part1`–`part4` | `IteratedLogApps.lean` |

## Upstream Libraries Reused

- `Cslib.Complexity`: `InP`, `NP`, `UP`, `SharpP`, `acceptCount`, `encBits`, `encBool`, `encNat`, `encUnary`, `encPair`, `encList`.
- `CslibFrontier.Computability.Complexity.Classes.SharpP.*`: `SharpP.sum_bits_mem`, `SharpP.ite_mem`, `SharpP.comp_mem`, `SharpP.zero_mem`, `mem_SharpP`.
- `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.*`: `ComputableInPolyTime`, binary/unary arithmetic, bounded integer logarithms, binary square root, iteration (`ComputableInPolyTime.iterate`), and list filter/map/range combinators.
- `Mathlib`: `Nat.exists_prime_lt_and_le_two_mul` (Bertrand's postulate), `Nat.lucasLehmer`, `Filter.Tendsto`, `Real.logb`, and `isLittleO_log_rpow_atTop`.

## Formalization Notes

1. **Monotonicity hypothesis in the reverse direction of Proposition 2.1 (`OneWay.lean`)**:
   In Proposition 2.1, showing `∃` an `f(n)`-to-one partial one-way function implies `P ≠ UP_{≤ f(n)}` evaluates an ambiguity bound at the input length `|⟨y, pref⟩|` while verifying witnesses of length bounded in terms of `|y|`. When `f` is nondecreasing (`Monotone f`), `f(|y|) ≤ f(|⟨y, pref⟩|)`, so any `f(|y|)`-to-one partial one-way function gives a language in `UP_{≤ f(n)} \ P`. In the formalization, `P_ne_UPle_of_exists_owf` and the general equivalence `P_ne_UPle_iff_exists_owf` explicitly carry `(hf_mono : Monotone f)`, which holds automatically in every instantiated corollary (`P_ne_UPleBigOConst_iff_exists_owf`, `P_ne_UPleLog_iff_exists_owf`, and `P_ne_FewP_iff_exists_owf`). Note also that `exists_owf_of_P_ne_UPle` requires no monotonicity hypothesis.

2. **Superadditivity vs. integer scaling in Theorem 4.12 (`ConstantSetting.lean`)**:
   Theorem 4.12 of the source paper asks for `∀ c ∈ ℕ⁺, ∀ t ≥ n₀, c * f(t) ≤ f(c * t)`, `f(t) ≥ t + 2`, and monotonicity on `t ≥ n₀`, and steps from `f(a) + f(b)` up to `f(a + b)` inside the iterative bound. As recorded in the compiling counterexample `Papers.lipics_mfcs_2022_57.theorem_4_12_integer_scaling_does_not_imply_superadditive`, monotonicity together with integer scaling and `f(t) ≥ t + 2` for `t ≥ 1000` does not by itself imply superadditivity `f(a) + f(b) ≤ f(a + b)` (e.g. `f(t) = max(t + 2⌊t / 1000⌋, 20000 ⌊t / 1500⌋)` satisfies all three hypotheses for `n₀ = 1000`, yet `f(1500) + f(1499) = 21501 > 20000 = f(2999)`).
   Correspondingly, `ConstantSetting.lean` provides two faithful versions:
   - `Papers.lipics_mfcs_2022_57.theorem_4_12`: assumes superadditivity `∀ a b ≥ n₀, F a + F b ≤ F (a + b)` (which yields integer scaling as a special case and matches the recursive bound directly).
   - `Papers.lipics_mfcs_2022_57.theorem_4_12_of_real_scaling`: derives superadditivity from the real-valued scaling condition `∀ t ≥ n₀, ∀ c ≥ 1, c * F t ≤ F (c * t)`, which holds directly for all applications in Sections 4.3–4.4 (`t^k`, `t^(log t)`, `t^((log t)^d)`, `2^t`).

3. **Unconditional vs. conditional scope (`Applications.lean`)**:
   `mersennePRIMES_pPrintable` and `theorem_4_1` / `theorem_4_10` / `theorem_4_13` / `theorem_4_19_part1`–`part4` are unconditional (no open conjectures). `theorem_4_14` and `corollary_4_15` take `(hlpw : LenstraPomeranceWagstaffConjecture)` explicitly as a `Prop` hypothesis, faithfully reflecting the paper's conditional statement.
