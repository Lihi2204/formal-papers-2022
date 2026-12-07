# Formalization of `arXiv:2201.00310v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kalyan Chakraborty and Richa Sharma, *"On a family of elliptic curves of rank at least $2$"* (`arXiv:2201.00310v1`).

## Formalization Notes

All stated definitions, propositions, lemmas, and theorems in `arXiv:2201.00310v1` (`main.tex`) are mathematically true as stated and are proved unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

During formalization, four intermediate proof-step and displayed-equation discrepancies were identified in the compiled proofs of Lemma 3.2, Lemma 3.3, Lemma 3.4, and Lemma 5.1. Each discrepancy is verified by compiling genuine-carrier counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2201_00310/ErrataCounterexamples.lean) and is bypassed by a sound proof of the lemma in [`TorsionOrders.lean`](Papers/arxiv_2201_00310/TorsionOrders.lean) or [`DescentLemmas.lean`](Papers/arxiv_2201_00310/DescentLemmas.lean).

### 1. Lemma 3.2: Modulo-12 Reduction of (3.6) (`main.tex:298-306`, `352-370`)

- **Compiled text (`arXiv:2201.00310v1`, `main.tex:298-306`)**: In the case `x = 4k` with `m = 2 + 64 k₁`, reducing `(2 + 64 k₁)^4 + 96 k^2 (2 + 64 k₁)^2 - 768 k^4 - 48 p^2 q^2 k = 0` ((3.6)) modulo `12` is claimed to yield `2 + 64 k₁ ≡ 0 (mod 12)`, hence `2 k₁ ≡ 5 (mod 6)`.
- **Note**: Reducing (3.6) modulo `12` yields only `(2 + 64 k₁)^4 ≡ 0 (mod 12)`. Because `12 = 2^2 · 3` is not squarefree, `12 ∣ N^4` implies only `6 ∣ N` rather than `12 ∣ N`. In addition, lines `352-370` split `x(x^3 + p^2 q^2) = 3 n^2` into only positive-sign cases (`x = α^2` or `x = 3 α^2`), omitting the possibility `x < 0`, `x^3 + p^2 q^2 < 0`.
- **Counterexample (`erratum_l3_mod12_counterexample` in `ErrataCounterexamples.lean`)**: Take `(m, p, q) = (66, 5, 7)` (which appears in Table 1 and satisfies all standing hypotheses: `m > 0`, `m ≢ 0 (mod 4)`, `m ≡ 2 (mod 64)`, distinct odd primes `p, q ∤ m`) with `k₁ = 1` and `k = 1`. Both (3.6) and `(2 + 64 k₁)^4 = 66^4` are divisible by `12`, yet `2 + 64 k₁ = 66 ≢ 0 (mod 12)` and `2 k₁ = 2 ≢ 5 (mod 6)`.
- **Amended proof (`no_point_order_three`, `no_point_order_three_of_mod_64` in `TorsionOrders.lean`)**: Under `m % 4 = 2` and odd primes `p, q ∤ m`, (3.3) forces `4 ∣ x`; combining `(m₀^2 + 12 k^2)^2 = 3 k (64 k^3 + p^2 q^2)` with the curve identity `3 k y^2 = (m₀^2 - 12 k^2)^2` rules out `k < 0`, gives `k ≡ 3 (mod 4)`, and yields a contradiction modulo `8` via 3-adic valuation analysis and factorization of `(β - pq)(β + pq) = 2^6 · 3^(12a - 3) r₀^6`.

### 2. Lemma 3.3: Even-`x` Modulo-4 Reduction of (3.13) (`main.tex:434`)

- **Compiled text (`arXiv:2201.00310v1`, `main.tex:434`)**: "If `x` is even and we read (3.13) modulo `4`, that would give `m ≡ 0 (mod 4)`."
- **Note**: In (3.13), every term other than `(x^4 + m^4 + 2 m^2 x^2 - 8 p^2 q^2 x)^4` carries a factor divisible by `16` (after clearing the `(4 y^2)^2` denominator on the right-hand side). When `x` is even and `m ≡ 2 (mod 4)`, `x^4 + m^4 + 2 m^2 x^2 - 8 p^2 q^2 x` is even, so its fourth power is divisible by `16`, and (3.13) (mod 4) reduces identically to `0 ≡ 0 (mod 4)` without forcing `m ≡ 0 (mod 4)`.
- **Counterexample (`erratum_l5_even_x_mod4_counterexample` in `ErrataCounterexamples.lean`)**: Take `(m, p, q) = (2, 3, 5)` and `P = A₂ = (0, 15)` on `familyCurveRat 2 3 5`. All standing hypotheses hold, `x = 0` is even, the cleared-denominator form of (3.13) satisfies `LHS ≡ RHS (mod 4)`, and `m = 2 ≢ 0 (mod 4)`.
- **Amended proof (`no_point_order_five`, `no_point_order_five_of_mod_64` in `TorsionOrders.lean`)**: For any torsion point of odd order `≥ 3` when `2 ∣ m`, integrality of `x(2P)` forces `2 ∣ x`, and the 5-division polynomial satisfies `(familyCurve m p q).preΨ' 5 (2k) ≡ 256 (mod 512)`, ruling out order `5`.

### 3. Lemma 3.4: `x'''`, (3.14), (3.15), and Modulo-8 Inversion (`main.tex:450`, `464-483`, `513-526`)

- **Compiled text (`arXiv:2201.00310v1`, `main.tex:450`, `464-483`, `513-526`)**:
  1. Line `450` writes the `x`-coordinate of `6P = 2P + 4P` as `(y'' - y')^2 / (x'' - x)^2 - x' - x''` instead of `(y'' - y')^2 / (x'' - x')^2 - x' - x''`.
  2. Equation (3.14) (`main.tex:464-471`) writes `4 x y'^2` inside `(M - 4 x y'^2)^2` instead of `4 x' y'^2`, and (3.15), (3.16) (`main.tex:474, 505-510`) drop `4 x y'^2` and `8 p^2 q^2 x'` modulo `4` and `8` without establishing integrality of `x', y'`.
  3. Case I (`main.tex:478-483`, `x` even) claims (3.15) modulo `4` yields `m ≡ 0 (mod 4)`.
  4. Case II (`main.tex:513-526`, `x` odd) inverts `4 y^2`, `16 y^4`, `8 y^3`, `64 y^6` modulo `8` and writes `y' = -(3 - m^2)(m^4 + 6 m^2 - 4x - 3) / (8 y^3) (mod 8)`.
- **Discrepancy & Counterexamples (`ErrataCounterexamples.lean`)**:
  1. `erratum_l7_six_mul_x_formula_counterexample`: At `P = A₂ = (0, 15)` on `familyCurveRat 2 3 5`, `(6 • P).xCoord` agrees with `(y'' - y')^2 / (x'' - x')^2 - x' - x''` and differs from `(y'' - y')^2 / (x'' - 0)^2 - x' - x''`.
  2. `erratum_l7_equ_counterexample_mod_thirteen`: On `familyCurveMod 2 3 5 13`, the order-7 point `P = (0, 2)` fails (3.14) (`7 ≠ 0` in `ZMod 13`), whereas replacing `4 x y'^2` by `4 x' y'^2` gives `0 = 0`.
  3. `erratum_l7_eq4_mod4_counterexample`: At `(m, p, q) = (2, 3, 5)` and `P = (0, 15)`, (3.15) is divisible by `4` (both in `ℤ_{(2)}` at `2P` and in `ℤ` for all even `x'₀`) while `m = 2 ≢ 0 (mod 4)`.
  4. `erratum_l7_odd_x_y_even_noninvertible_mod_eight` and `erratum_l7_odd_x_y_even_witness`: Whenever `x` is odd and `m ≡ 2 (mod 4)` on `C_m` with odd primes `p, q` (e.g., `(7, 54)` on `familyCurveRat 2 3 17`), `y` is necessarily even, so `16 ∣ 4 y^2` and `4 y^2 ≡ 0 (mod 8)` is non-invertible modulo `8`.
- **Amended proof (`no_point_order_seven`, `no_point_order_seven_of_mod_64` in `TorsionOrders.lean`)**: As in Lemma 3.3, `2 ∣ x` and the 7-division polynomial satisfies `(familyCurve m p q).preΨ' 7 (2k) ≡ 65536 (mod 131072)`, ruling out order `7`.

### 4. Lemma 5.1: Displayed Doubling Identity (`main.tex:643`)

- **Compiled text (`arXiv:2201.00310v1`, `main.tex:643`)**: `(x^2 + m^2)^2 = 4 [ x' x^3 - m^2 x + 25 p^2 + 50 p^2 x ]`.
- **Note**: The right-hand side omits the factor `x'` on `-m^2 x + p^2 q^2` and specializes `q = 5`. The exact identity derived from (3.2) is `(x^2 + m^2)^2 = 4 (x' (x^3 - m^2 x + p^2 q^2) + 2 p^2 q^2 x)`.
- **Counterexample (`erratum_le1_doubling_identity_counterexample` in `ErrataCounterexamples.lean`)**: Take `(m, p, q) = (66, 7, 23)` and `B = (6, 1)` on `familyCurveRat 66 7 23`. All standing hypotheses of Theorem 3.1 hold and `2 B` has integer `x`-coordinate `x' = 4511364 ∈ ℤ` (satisfying all hypotheses of Lemma 5.1), yet `(6^2 + 66^2)^2 = 19289664 ≠ 3897777652`, while the corrected identity holds.
- **Amended proof (`double_eq_some_int_mem_int_and_mod_two` in `DescentLemmas.lean`)**: Uses the exact doubling identity to prove `2 ∣ x^2 + m^2` and hence `x ≡ m [ZMOD 2]`.

## Source & Attribution

- **Title**: *On a family of elliptic curves of rank at least $2$*
- **Author(s)**: Kalyan Chakraborty, Richa Sharma
- **Copyright**: Copyright © 2022 Kalyan Chakraborty, Richa Sharma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.00310 (`arXiv:2201.00310v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, proposition, and definition in the compiled source (`main.tex`) is formalized strictly inside `namespace Papers.arxiv_2201_00310` on canonical `Mathlib` and `TauCeti` elliptic-curve carriers (`WeierstrassCurve`, `WeierstrassCurve.Affine.Point`, `AddCommGroup.torsion`, `Module.finrank ℤ`) and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Torsion triviality (Theorem 3.1, Sections 3–4)**: For distinct primes `p ≠ q` neither dividing `m` with `¬ (4 : ℤ) ∣ m` and `m % 64 = 2`, `C_m(ℚ)` has no points of orders `2`, `3`, `5`, or `7` (`TorsionOrders.lean`), and reduction modulo `5`, `7`, `17`, and `19` forces `AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point = ⊥` (`ModCounts.lean`, `MainTheorems.lean`). In the `p = 5, q = 7` branch (Case `(II)(b')`), pairing the paper's reduction modulo `17` with good reduction modulo `19` rules out torsion order `19` directly under standard Lean axioms without invoking Mazur's torsion theorem.
- **Mordell–Weil rank `≥ 2` (Theorem 3.1, Section 5)**: The canonical rational points `A_m = (0, pq)` and `B_m = (m, pq)` generate an order-4 subgroup `{0, [A_m], [B_m], [A_m] + [B_m]}` in `C_m(ℚ) / 2 C_m(ℚ)` (`DescentLemmas.lean`) and are `ℤ`-linearly independent, giving `2 ≤ Module.finrank ℤ (familyCurveRat m p q).toAffine.Point` both via Cremona's quotient theorem (`ReductionRank.lean`) and directly from linear independence (`MainTheorems.lean`).
- **Numerical table (`Table 1`)**: Table 1 reports SAGE rank computations (`2` through `5`) for concrete parameters `[m, pq]`. The formalization verifies joint hypothesis satisfiability, ellipticity, trivial torsion, linear independence of `A_m, B_m`, and `2 ≤ Module.finrank` for representative entries `(2, 21)`, `(2, 15)`, and `(66, 35)` (`MainTheorems.lean`), while exact rank values `3, 4, 5` in Table 1 are computational observations not proved as theorems in the source paper.
- **Proof-step notes**: Four intermediate proof-step discrepancies in the preprint's proofs of Lemma 3.2, Lemma 3.3, Lemma 3.4, and Lemma 5.1 do not affect the truth of any stated theorem or lemma; compiling genuine-carrier counterexamples and repaired proofs are documented in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2201_00310.lean`](Papers/arxiv_2201_00310/): Root module re-exporting all submodules below.
- [`Curve.lean`](Papers/arxiv_2201_00310/Curve.lean): Short Weierstrass preliminaries, `familyCurve`, `familyCurveRat`, `familyCurveMod`, 3-adic discriminant non-vanishing, doubling formulas ((3.2)), and the rational points `pointA`, `pointB`, `pointA + pointB`.
- [`ReductionRank.lean`](Papers/arxiv_2201_00310/ReductionRank.lean): Mordell–Weil finite generation over number fields (Proposition 2.1), Husemöller's torsion-reduction theorem (Theorem 3.2), and Cremona's `E(ℚ) / 2 E(ℚ)` theorem (Theorem 5.1).
- [`TorsionOrders.lean`](Papers/arxiv_2201_00310/TorsionOrders.lean): Absence of rational points of orders `2`, `3`, `5`, and `7` (Lemma 3.1, Lemma 3.2, Lemma 3.3, Lemma 3.4).
- [`ModCounts.lean`](Papers/arxiv_2201_00310/ModCounts.lean): Good reduction criteria and exact finite-field point counts modulo `5`, `7`, `17`, and `19` (Section 4).
- [`DescentLemmas.lean`](Papers/arxiv_2201_00310/DescentLemmas.lean): 2-descent parity lemmas (Lemma 5.1, Lemma 5.2, Lemma 5.3, Lemma 5.4) and the order-4 subgroup in `C_m(ℚ) / 2 C_m(ℚ)` (Section 5).
- [`MainTheorems.lean`](Papers/arxiv_2201_00310/MainTheorems.lean): Torsion triviality, linear independence of `A_m` and `B_m`, rank `≥ 2`, Theorem 3.1 (both `ℤ` and `ℕ` forms), and Table 1 intended-domain witnesses.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2201_00310/ErrataCounterexamples.lean): Compiling counterexamples on `familyCurveRat`, `familyCurveMod`, and `ℤ` for the four proof-step discrepancies documented in `## Formalization Notes`.
