# Formalization of *Evaluation of Computational Approaches of Short Weierstrass Elliptic Curves for Cryptography* (`arXiv:2208.01634`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes the mathematical definitions, cryptographic selection criteria, quadratic-twist theory, and Atkin–Morain complex multiplication (CM) existence theorem from Kunal Abhishek and E. George Dharma Prakash Raj, *"Evaluation of Computational Approaches of Short Weierstrass Elliptic Curves for Cryptography"* (`arXiv:2208.01634v1`, DOI: `10.2478/cait-2021-0045`).

All formalized results live under `namespace Papers.arxiv_2208_01634` (re-exported by [`Papers/arxiv_2208_01634.lean`](Papers/arxiv_2208_01634/)) and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Sections 3 (Tables 1–2), 4.1.2–4.2, and 5–7 of the paper are largely descriptive surveys of ECC standards, empirical benchmarks, and historical timelines; every formal mathematical definition, equation, criterion, and theorem in Sections 2, 3 (Table 3), and 4.1.1 (Equations (1)–(5), Definitions 1–6, Conditions C1–C3, Theorems 1–2, and Algorithm 1 Step 10) is formalized alongside concrete intended-domain witnesses (including a cryptographic-scale `L = 160` prime-field witness).

## Source & Attribution

- **Title**: *Evaluation of Computational Approaches of Short Weierstrass Elliptic Curves for Cryptography*
- **Author(s)**: Kunal Abhishek, E. George Dharma Prakash Raj
- **Copyright**: Copyright © 2022 Kunal Abhishek, E. George Dharma Prakash Raj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.01634 (`arXiv:2208.01634v1`); DOI: https://doi.org/10.2478/cait-2021-0045
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2208_01634.lean` | Public package entrypoint re-exporting all submodules |
| `Papers/arxiv_2208_01634/Defs.lean` | Short Weierstrass curves (Eq. (1)), Algorithm 1 Step 10 `j`-invariant model, Definitions 1–4, Conditions C1–C3 |
| `Papers/arxiv_2208_01634/CriteriaAndTwists.lean` | Condition C3 subgroup uniqueness, Definition 6 & Theorem 1 (twists, Eqs. (3)–(4)), Table 3 claims, Definition 2 trace-square equivalence, counterexamples |
| `Papers/arxiv_2208_01634/ComplexCM.lean` | Complex CM curve existence for `t² < 4p` and finite-automorphism-orbit algebraicity |
| `Papers/arxiv_2208_01634/EndomorphismRational.lean` | Rational-function decomposition of short Weierstrass endomorphisms, CM degree `deg φ = p`, translated isogenies |
| `Papers/arxiv_2208_01634/CMDescent.lean` | Algebraicity of CM `j`-invariants and descent of CM curves and endomorphisms to number fields |
| `Papers/arxiv_2208_01634/CMIntegrality.lean` | Integrality of CM `j`-invariants over `ℤ` via primes inert in the CM order |
| `Papers/arxiv_2208_01634/EndomorphismReductionHelpers.lean` | Function-field base-change and place-valuation lemmas for good reduction |
| `Papers/arxiv_2208_01634/EndomorphismReduction.lean` | Good reduction of CM endomorphisms modulo primes of residue characteristic `p` |
| `Papers/arxiv_2208_01634/PrimeFieldDescent.lean` | Descent of reduced CM curves to short Weierstrass curves over `𝔽_p` with Frobenius trace `t` |
| `Papers/arxiv_2208_01634/CryptoPrimeWitness.lean` | Kernel-checked Proth and Pocklington primality proofs for `n = 93 · 2^170 + 1` and `p = 6n + 1` |
| `Papers/arxiv_2208_01634/AtkinMorain.lean` | Theorem 2 (Atkin–Morain, Eq. (5)) for general and short Weierstrass forms, Definition 5 (class number & faithful lift degree), edge-case counterexamples, intended-domain witnesses |

## Statement-to-Declaration Correspondence

All Lean identifiers below live in `namespace Papers.arxiv_2208_01634`.

| Source Item | Lean Declaration(s) | Summary |
| :--- | :--- | :--- |
| §2.1, Eq. (1) | `shortWeierstrass`, `shortWeierstrass_equation_iff`, `shortWeierstrass_Δ`, `isElliptic_shortWeierstrass_iff`, `exists_shortWeierstrass_pointCount_eq` | Short Weierstrass model `y² = x³ + ax + b`, discriminant `-16(4a³ + 27b²)`, non-singularity over `char ≠ 2, 3`, and short-form equivalence |
| §2.2, Def. 1 & Eq. (2) | `IsDiscreteLog`, `existsUnique_discreteLog`, `existsUnique_discreteLog_of_finite` | ECDLP relation `Q = I • P` with `I < addOrderOf P` and uniqueness/existence on `⟨P⟩` |
| §2.2, Def. 2 | `isSupersingular_iff_dvd_frobeniusTrace`, `isSupersingular_of_frobeniusTrace_sq_mem`, `isSupersingular_zmod_iff_frobeniusTrace_eq_zero`, `isSupersingular_iff_frobeniusTrace_sq_mem` | Supersingularity via `p ∣ t`, prime-field `t = 0` (`p ≥ 5`), and `t² ∈ {0, q, 2q, 3q, 4q}` (`char > 3`) |
| §2.2, Def. 3 | `IsEmbeddingDegree`, `embeddingDegree`, `isEmbeddingDegree_embeddingDegree`, `isEmbeddingDegree_unique`, `dvd_pow_sub_one_iff_embeddingDegree_dvd` | Smallest `k ≥ 1` with `n ∣ q^k - 1`, existence for `Nat.Coprime q n`, uniqueness, and divisibility characterization |
| §2.2, Def. 4 | `IsPrimeFieldAnomalous`, `isPrimeFieldAnomalous_iff_frobeniusTrace_eq_one`, `isOrdinary_of_isPrimeFieldAnomalous` | Prime-field anomalous curve `#E(𝔽_p) = p` iff trace `t = 1`, and implication that anomalous curves are ordinary |
| §2.2, Def. 5 | `cmFieldClassNumber`, `cmFieldClassNumber_pos`, `HasFaithfulLiftOver`, `minFaithfulLiftDegree` | Number-field class number `NumberField.classNumber K`, faithful CM lifts over number fields, and minimum lift degree |
| §3, Table 3 (modular square root) | `sqrt_mod_three_mod_four` | For prime `p ≡ 3 (mod 4)` and square `c ∈ 𝔽_p`, `(c ^ ((p + 1) / 4))² = c` |
| §3, Table 3 (`y = 0`) | `exists_y_eq_zero_iff_even_card`, `no_y_eq_zero_of_odd_prime_card`, `no_y_eq_zero_of_prime_card_of_seven_le` | Affine point `(x, 0)` exists iff `2 ∣ #E(F)`; excluded for odd prime order (and any prime order when `#F ≥ 7`) |
| §4, Conditions C1–C3 | `SatisfiesC1`, `SatisfiesC2`, `SatisfiesC3`, `two_pow_le_card_of_satisfiesC2`, `hasse_upper_bound`, `not_sq_dvd_card_of_satisfiesC3`, `unique_subgroup_of_C3` | Cryptographic security criteria C1 (`n > 2^L`, `L ≥ 160`), C2 (`L ≤ ⌊log₂ q⌋`, `#E ≠ q`), C3 (`n > 4√q`), Hasse upper bound, `n² ∤ #E`, and unique order-`n` subgroup |
| §4.1.1, Def. 6 & Eq. (3) | `twist`, `twist_shortWeierstrass` | Quadratic twist `y² = x³ + a c² x + b c³` (recalled from `CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.QuadraticTwist`) |
| §4.1.1, Theorem 1 & Eq. (4) | `theorem_1_twist_order`, `theorem_1_twist_order_finField` | Order of `twist W c` is `q + 1 - t` if `c ≠ 0` is a square and `q + 1 + t` if `c` is a non-square |
| §4.1.1, Theorem 2 & Eq. (5) | `theorem_2_atkin_morain`, `theorem_2_atkin_morain_shortWeierstrass` | For odd prime `p` and `D > 0` with `4p = t² + D s²`, existence of `E / 𝔽_p` with `#E(𝔽_p) = p + 1 - t` (and in short Weierstrass form for `p ≥ 5`) |
| §4.1.1, Algorithm 1 Step 10 | `curveOfJInvariant`, `isElliptic_and_j_curveOfJInvariant` | Given `j₀ ∈ F` (`char ≠ 2, 3`), short Weierstrass curve with `j`-invariant `j₀` via `k = j₀ / (1728 - j₀)` (plus `j₀ = 0, 1728` branches) |

### Intended-Domain Non-Vacuity Witnesses

- `witness_discreteLog`: on `y² = x³ + x + 1` over `𝔽_5` (`#E = 9`), `P = (0, 1)` has order `9` and `3 • P` has unique discrete logarithm `3`.
- `witness_supersingular_and_embeddingDegree`: on `y² = x³ + x` over `𝔽_7` (`#E = 8`, `t = 0`), verifies supersingularity and `embeddingDegree 7 8 = 2`.
- `witness_anomalous`: on `y² = x³ + 3x + 3` over `𝔽_5` (`#E = 5`, `t = 1`), verifies `IsPrimeFieldAnomalous` and ordinariness.
- `witness_classNumber_and_faithfulLift`: on `y² = x³ + x` over `𝔽_5` (`#E = 4`, `t = 2`), verifies `cmFieldClassNumber ℚ(√-1) = 1`, `HasFaithfulLiftOver E ℚ`, and `minFaithfulLiftDegree E = 1`.
- `witness_C1_C2_C3_cryptographic`: at full cryptographic parameter size `L = 160`, for the kernel-certified primes `n = 93 · 2^170 + 1` (177 bits) and `p = 6n + 1` (180 bits), constructs via `theorem_2_atkin_morain_shortWeierstrass` a short Weierstrass curve over `𝔽_p` of order `6n` jointly satisfying `SatisfiesC1 W n 160`, `SatisfiesC2 W 160`, and `SatisfiesC3 W n` with a unique order-`n` subgroup.

## Formalization Notes

During formalization of `arXiv:2208.01634`, several statements required clarifying missing side conditions or correcting typographical omissions in the printed formulas. In each case, a compiling counterexample to the literal printed form is proved under standard Lean axioms alongside the sharpened theorem.

1. **Definition 6, Eq. (3) (§4.1.1, `arXiv:2208.01634`)**: Equation (3) prints the twist curve as `y² = x³ + ax + b`, omitting the twist factors `c²` and `c³` in the standard quadratic twist `y² = x³ + a c² x + b c³`. Over `𝔽_5`, `eq3_literal_counterexample` exhibits `W : y² = x³ + x + 1` (`#W(𝔽_5) = 9`, `t = -3`) and non-square `c = 2`, where `W` retains `9 ≠ 5 + 1 + (-3) = 3` points while `twist W 2` has `3` points. The formalization defines `twist` via `CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.QuadraticTwist` (`twist_shortWeierstrass`).
2. **Theorem 1, Eq. (4) (§4.1.1, `arXiv:2208.01634`)**: Equation (4) separates cases by whether `c` is a square or non-square in `𝔽_p`, leaving implicit that `c ≠ 0` (the notation `𝔽_p*` appears on the left-hand side of the equation). Since `0 = 0²` is a square in `𝔽_p` yet `twist W 0` has discriminant `0`, `eq4_zero_c_counterexample` shows `c = 0` produces a singular curve. Both `theorem_1_twist_order` and `theorem_1_twist_order_finField` assume `c ≠ 0`.
3. **Table 3, Modular Square Root (§3, `arXiv:2208.01634`)**: For primes `p ≡ 3 (mod 4)`, Table 3 prints `c(p+1)/2` rather than the standard exponent `c^{(p+1)/4}`. For `p = 7` and square `c = 2 ∈ 𝔽_7`, `table3_sqrt_typo_counterexample` proves `(c * ((p + 1) / 2))² ≠ c` whereas `(c ^ ((p + 1) / 4))² = c`. The general corrected statement is proved in `sqrt_mod_three_mod_four`.
4. **Table 3, Prime Order and `y = 0` (§3, `arXiv:2208.01634`)**: Table 3 states that prime-order curves have no points with `y = 0`. For the even prime order `N = 2`, `table3_prime_order_two_counterexample` verifies that `y² = x³ + 2x` over `𝔽_5` is elliptic of prime order `2` and contains `(0, 0)`. The formalization proves the exact equivalence `exists_y_eq_zero_iff_even_card`, the odd-prime version `no_y_eq_zero_of_odd_prime_card`, and `no_y_eq_zero_of_prime_card_of_seven_le` showing that `#F ≥ 7` automatically excludes order `2`.
5. **Theorem 2, Positivity of `D` (§4.1.1, Eq. (5), `arXiv:2208.01634`)**: Equation (5) writes `4p = t² + D s²` without explicitly stating `D > 0` in the theorem statement. Without `D > 0`, taking `D = -1`, `t = p + 1`, and `s = p - 1` solves `4p = t² + D s²` for every prime `p`, yet no elliptic curve over `𝔽_p` has `p + 1 - t = 0` points (`theorem_2_nonpos_D_counterexample`). Both `theorem_2_atkin_morain` and `theorem_2_atkin_morain_shortWeierstrass` include `0 < D`.
6. **Theorem 2 in Short Weierstrass Form at `p = 3` (§4.1.1, Eq. (5), `arXiv:2208.01634`)**: Theorem 2 applies to any odd prime `p`, while Section 2.1 restricts short Weierstrass models `y² = x³ + ax + b` to fields of characteristic `> 3`. At `p = 3`, `4 · 3 = 2² + 8 · 1²` (`D = 8 > 0`, `t = 2`, `s = 1`), yet `theorem_2_p3_shortWeierstrass_counterexample` proves no elliptic short Weierstrass curve over `𝔽_3` has `3 + 1 - 2 = 2` points. Accordingly, `theorem_2_atkin_morain` establishes Theorem 2 for all odd primes `p ≥ 3` over general Weierstrass curves (using explicit `𝔽_3` models for `p = 3`), and `theorem_2_atkin_morain_shortWeierstrass` establishes short Weierstrass form for all primes `p ≥ 5`.

## Upstream Libraries Reused

- **Mathlib**: `WeierstrassCurve` / `NormalForms` / `Reduction`, `NumberField.classNumber`, `IsDedekindDomain.HeightOneSpectrum`, `Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain`, `ZMod`, `IsAlgClosed`.
- **TauCeti**: `HasseBound`, `Isogeny` (`Hom`, `Frobenius.Charpoly`, `Frobenius.Supersingular`, `RelativeFrobenius.Factorisation`, `Dual`, `VariableChange`, `BaseChange`, `MulByInt`), `NormalForms`, `Aut`, `MinimalModel` (`Basic`, `PotentialGoodReduction`), `IntegralModel`, `Affine.Point` (`GoodReduction`, `Place`, `TorsionReduction`), `LocalField` (`AlgebraicExtension`, `FiniteExtension`, `NormalizedValuation`), `QuadraticAlgebra.classNumber_eq_one_of_natAbs_le_two`.
- **CslibFrontier**: `CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.QuadraticTwist` (`quadraticTwist`, `isElliptic_quadraticTwist`, `natCard_point_quadraticTwist_of_isSquare`, `natCard_point_quadraticTwist_eq_of_eq_sub`, `quadraticTwist_Δ`) and `CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Decidable`.

## Verification

```bash
lake build
lake exe module-system Papers.arxiv_2208_01634
lake exe axioms --module Papers.arxiv_2208_01634
lake exe runLinter --no-build
```
