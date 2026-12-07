# On a Conjecture on Shifted Primes with Large Prime Factors

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Yuchen Ding
- **Source**: `arXiv:2208.11316v2` (*Archiv der Mathematik*, 2023, DOI `10.1007/s00013-022-01820-3`)
- **Lean Modules**: [`Papers/arxiv_2208_11316/`](Papers/arxiv_2208_11316/)

## Source & Attribution

- **Title**: *On a conjecture on shifted primes with large prime factors*
- **Author(s)**: Yuchen Ding
- **Copyright**: Copyright © 2022 Yuchen Ding (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.11316v2 (`arXiv:2208.11316v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the definitions, conjectures, lemmas, main theorem, and Section 3
conditional remarks of Yuchen Ding's note *On a conjecture on shifted primes with large prime
factors* (`arXiv:2208.11316v2`). All paper-specific declarations live inside
`namespace Papers.arxiv_2208_11316` and are stated on the canonical `Mathlib` and `PaperLib`
carriers:
- $T_c(x) = \#\{p \le x : p \text{ prime},\; P^+(p - 1) \ge p^c\}$ via
  `Nat.shiftedPrimeLargeFactorCount x c` (`PaperLib.NumberTheory.Sieve.ShiftedPrimeFactors`),
  where $P^+(n)$ is `Nat.maxPrimeFac` ($P^+(1) = 1$),
- $\sum_{p \le x,\, P^+(p - 1) \le x^c} 1$ via `(Nat.smoothShiftedPrimesUpTo 1 x (x ^ c)).card`
  (`PaperLib.NumberTheory.SmoothNumbers.ShiftedPrimes`),
- Pomerance's 1980 conjecture via `Nat.PomeranceShiftedPrimeSmoothConjecture`
  (`PaperLib.NumberTheory.SmoothNumbers.PomeranceConjecture`),
- Dickman's function $\rho(u)$ via `dickmanRho` (`PaperLib.NumberTheory.SmoothNumbers.Dickman`),
  and prime progression counts $\pi(x; m, a)$ via `Nat.primeCountingMod`
  (`PaperLib.NumberTheory.Sieve.BrunTitchmarsh`).

Ding proves that there exists an absolute constant $c < 1$ such that
$$\limsup_{x \to \infty} \frac{T_c(x)}{\pi(\lfloor x \rfloor_+)} < \frac{1}{2},$$
refuting the $k = 1$ case of a conjecture of F.-J. Chen and Y.-G. Chen (2017).

## Conditional Hypotheses & External Megatheorem Dependencies

- **External `PaperLib` megatheorem:** Lemma 2.4
  (`Papers.arxiv_2208_11316.exists_mikawa_band_functions_of_mem_Ioo`,
  `Papers.arxiv_2208_11316.exists_mikawa_band_functions`), Theorem 1.1, and the unconditional
  refutation of Conjecture 1.1 (`Papers.arxiv_2208_11316.not_chenChenShiftedPrimeConjectureAt_one`,
  `Papers.arxiv_2208_11316.not_chenChenShiftedPrimeConjecture`) depend on the `PaperLib`
  `@[megatheorem]` declaration
  `PaperLib.NumberTheory.Sieve.bakerHarman_mikawa_brunTitchmarsh_on_average`
  (`PaperLib.NumberTheory.Sieve.MikawaEquidistribution`, via
  `PaperLib.NumberTheory.Sieve.mikawa_progression_equidistribution_congrOne` and
  `PaperLib.NumberTheory.Sieve.exists_mikawa_dyadic_lower_bound_congrOne`). Lemmas 2.1–2.3, the
  $\varepsilon \ge 1$ counterexample for Lemma 2.4, Dickman uniqueness, the dyadic von Mangoldt /
  totient bounds, and all Section 3 conditional results depend only on Lean's standard foundational
  axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Explicit conjecture hypotheses (not kernel axioms):** Section 3 conditional results
  (`Papers.arxiv_2208_11316.tendsto_shiftedPrimeUniformLargeFactorCount_div_primeCounting_of_pomerance`,
  `Papers.arxiv_2208_11316.tendsto_shiftedPrimeLargeFactorCount_div_primeCounting_of_pomerance`,
  `Papers.arxiv_2208_11316.exists_delta_tendsto_shiftedPrimeLargeFactorCount_div_primeCounting_lt_of_pomerance`,
  `Papers.arxiv_2208_11316.not_chenChenShiftedPrimeConjectureAt_one_of_pomerance`) take
  `Nat.PomeranceShiftedPrimeSmoothConjecture`
  (`PaperLib.NumberTheory.SmoothNumbers.PomeranceConjecture`) as an explicit `Prop` hypothesis.
  Theorem 1.1 and the unconditional refutation of Conjecture 1.1 do not depend on any open
  conjecture.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1: $T_c(x)$ & Conjecture 1.1 | [`ShiftedPrimeCounts.lean`](Papers/arxiv_2208_11316/ShiftedPrimeCounts.lean) | `Nat.shiftedPrimeLargeFactorCount` (reused from `PaperLib`), `Papers.arxiv_2208_11316.ChenChenShiftedPrimeConjectureAt`, `Papers.arxiv_2208_11316.ChenChenShiftedPrimeConjecture` |
| Section 1: Dickman delay-differential equation (lines 121–128) | [`DickmanRemarks.lean`](Papers/arxiv_2208_11316/DickmanRemarks.lean) | `Papers.arxiv_2208_11316.eqOn_dickmanRho_Ici_zero_iff` |
| Section 1: Theorem 1.1 & disproof of Conjecture 1.1 | [`MainTheorem.lean`](Papers/arxiv_2208_11316/MainTheorem.lean) | `Papers.arxiv_2208_11316.exists_lt_one_limsup_shiftedPrimeLargeFactorCount_div_primeCounting_lt_half`, `Papers.arxiv_2208_11316.exists_mem_Ioo_limsup_shiftedPrimeLargeFactorCount_div_primeCounting_lt_half`, `Papers.arxiv_2208_11316.exists_mem_Ico_four_fifths_limsup_shiftedPrimeLargeFactorCount_div_primeCounting_lt_half`, `Papers.arxiv_2208_11316.not_chenChenShiftedPrimeConjectureAt_one`, `Papers.arxiv_2208_11316.not_chenChenShiftedPrimeConjecture` |
| Section 2: $L(x; u, v)$, Lemma 2.1, Lemma 2.2, `(2.2)`, `(2.7)`–`(2.8)` | [`GoldfeldSums.lean`](Papers/arxiv_2208_11316/GoldfeldSums.lean) | `Papers.arxiv_2208_11316.goldfeldSum`, `Papers.arxiv_2208_11316.goldfeldSum_one_self`, `Papers.arxiv_2208_11316.exists_abs_goldfeldSum_one_self_sub_le`, `Papers.arxiv_2208_11316.exists_abs_goldfeldSum_one_rpow_half_sub_le`, `Papers.arxiv_2208_11316.exists_goldfeldSum_rpow_self_le`, `Papers.arxiv_2208_11316.exists_abs_sum_primesLE_primeCountingMod_mul_log_sub_goldfeldSum_le` |
| Section 2: $T'_c(x)$, Lemma 2.3, Lemma 2.4, `(2.1)` | [`ShiftedPrimeCounts.lean`](Papers/arxiv_2208_11316/ShiftedPrimeCounts.lean) | `Papers.arxiv_2208_11316.shiftedPrimeUniformLargeFactorCount`, `Papers.arxiv_2208_11316.exists_abs_shiftedPrimeLargeFactorCount_sub_uniform_le`, `Papers.arxiv_2208_11316.exists_shiftedPrimeLargeFactorCount_le_inv_mul_log_sum_add`, `Papers.arxiv_2208_11316.exists_mikawa_band_functions`, `Papers.arxiv_2208_11316.exists_mikawa_band_functions_of_mem_Ioo`, `Papers.arxiv_2208_11316.not_exists_mikawa_band_functions_of_one_le` |
| Section 2: Dyadic Mikawa lower bound `(2.3)`–`(2.6)` & `(2.9)` | [`MainTheorem.lean`](Papers/arxiv_2208_11316/MainTheorem.lean) | `Papers.arxiv_2208_11316.exists_one_fifth_le_sum_dyadicModuli_sdiff_vonMangoldt_div_totient`, `Papers.arxiv_2208_11316.exists_pos_mul_le_goldfeldSum_rpow_half_thirtyThreeSixtyFourths`, `Papers.arxiv_2208_11316.exists_goldfeldSum_rpow_self_le_half_sub`, `Papers.arxiv_2208_11316.exists_sum_primesLE_primeCountingMod_mul_log_le_half_sub`, `Papers.arxiv_2208_11316.exists_shiftedPrimeLargeFactorCount_le_inv_mul_half_sub` |
| Section 3: Pomerance's conjecture & conditional limit as $c \to 1^-$ | [`DickmanRemarks.lean`](Papers/arxiv_2208_11316/DickmanRemarks.lean) | `Nat.smoothShiftedPrimesUpTo` & `Nat.PomeranceShiftedPrimeSmoothConjecture` (reused from `PaperLib`), `Papers.arxiv_2208_11316.tendsto_shiftedPrimeLargeFactorCount_div_primeCounting_of_pomerance`, `Papers.arxiv_2208_11316.tendsto_one_sub_dickmanRho_inv_nhdsWithin_one`, `Papers.arxiv_2208_11316.not_chenChenShiftedPrimeConjectureAt_one_of_pomerance` |

## Formalization Notes

### 1. Upper Bound $\varepsilon < 1$ in the $\varepsilon$-Parameterized Clause of Lemma 2.4

- **Source location**: `arXiv:2208.11316v2`, Section 2, Lemma 2.4 (lines 165–171, adapting J. Wu,
  *Arch. Math. (Basel)* **112** (2019), Lemma 2.2).
- **Observation**: The first sentence of Lemma 2.4 asserts the existence of functions
  $K_2(\theta) > K_1(\theta) > 0$ defined on $(0, 17 / 32)$ governing the two-sided progression
  bound on $(Q, 2Q]$, which holds as stated
  (`Papers.arxiv_2208_11316.exists_mikawa_band_functions`). The second sentence adds: *"Moreover,
  for any fixed $\varepsilon > 0$, these functions can be chosen to satisfy ... $K_1(1 / 2) = 1 -
  \varepsilon$ and $K_2(1 / 2) = 1 + \varepsilon$."* Because $1 / 2 \in (0, 17 / 32)$, the
  positivity condition $K_1(\theta) > 0$ on $(0, 17 / 32)$ requires $1 - \varepsilon = K_1(1 / 2) >
  0$, i.e., $\varepsilon \in (0, 1)$ (treated tacitly as small $\varepsilon > 0$ in the analytic
  number theory literature).
- **Counterexample for $\varepsilon \ge 1$**: For every $\varepsilon \ge 1$, evaluating at
  $\theta = 1 / 2 \in (0, 17 / 32)$ gives $K_1(1 / 2) = 1 - \varepsilon \le 0$, contradicting
  $0 < K_1(1 / 2)$. This is formalized under standard Lean axioms on the canonical progression
  carriers (`PaperLib.NumberTheory.Sieve.progressionBandExceptions`, `Nat.primeCountingMod`,
  `Nat.primeCounting`) as `Papers.arxiv_2208_11316.not_exists_mikawa_band_functions_of_one_le` in
  [`ShiftedPrimeCounts.lean`](Papers/arxiv_2208_11316/ShiftedPrimeCounts.lean).
- **Repaired statement**: Adding `ε < 1` (`0 < ε` and `ε < 1`),
  `Papers.arxiv_2208_11316.exists_mikawa_band_functions_of_mem_Ioo` in
  [`ShiftedPrimeCounts.lean`](Papers/arxiv_2208_11316/ShiftedPrimeCounts.lean) establishes the full
  statement (with strict monotonicity `StrictAntiOn K₁ (Set.Ioo 0 (17 / 32))` and
  `StrictMonoOn K₂ (Set.Ioo 0 (17 / 32))` and both compact-subinterval uniform and pointwise
  $Q = x^\theta$ exceptional-set bounds). Note that the proof of Theorem 1.1 only invokes
  $K_1(33 / 64) > 0$ and is unaffected.
