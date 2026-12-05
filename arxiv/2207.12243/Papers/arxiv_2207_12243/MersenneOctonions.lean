module

/- Source paper attribution (adapted work):
   Adapted from: Munesh Kumari, Kalika Prasad, Hrishikesh Mahato,
   "On k-Mersenne and k-Mersenne-Lucas Octonions", arXiv:2207.12243 (2022-07-25),
   https://arxiv.org/abs/2207.12243. Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization; no endorsement by the original authors
   is implied.
-/

public import Papers.arxiv_2207_12243.KMersenneLucasOctonions
public import Papers.arxiv_2207_12243.KMersenneOctonions

/-!
# Mersenne and Mersenne-Lucas Octonions

This module formalizes Section 4 of Kumari, Prasad, and Mahato,
*On $k$-Mersenne and $k$-Mersenne-Lucas Octonions* (`arXiv:2207.12243`, staged 2022-07-25),
specializing the $k$-Mersenne and $k$-Mersenne-Lucas octonions on `TauCeti.DivisionOctonionReal`
to `k = 1` and proving the resulting norm formulas, Binet closed forms, Catalan, Cassini,
d'Ocagne, and Vajda identities, ordinary and exponential generating functions (together with formal
coordinate power series identities), and finite sum formulas.

## Main declarations

* `Papers.«arxiv-2207.12243».mersenneSeq`, `Papers.«arxiv-2207.12243».mersenneSeq_def`,
  `Papers.«arxiv-2207.12243».mersenneSeq_eq`: classical Mersenne sequence `M_n = 2 ^ n - 1`
  (`k = 1`).
* `Papers.«arxiv-2207.12243».mersenneLucasSeq`, `Papers.«arxiv-2207.12243».mersenneLucasSeq_def`,
  `Papers.«arxiv-2207.12243».mersenneLucasSeq_eq`: classical Mersenne-Lucas sequence
  `m_n = 2 ^ n + 1`.
* `Papers.«arxiv-2207.12243».mersenneOctonion`, `Papers.«arxiv-2207.12243».mersenneOctonion_def`,
  `Papers.«arxiv-2207.12243».octCoord_mersenneOctonion`,
  `Papers.«arxiv-2207.12243».mersenneOctonion_add_two`: the `n`-th Mersenne octonion, its
  coordinate API, and second-order recurrence.
* `Papers.«arxiv-2207.12243».mersenneLucasOctonion`,
  `Papers.«arxiv-2207.12243».mersenneLucasOctonion_def`,
  `Papers.«arxiv-2207.12243».octCoord_mersenneLucasOctonion`,
  `Papers.«arxiv-2207.12243».mersenneLucasOctonion_add_two`: the `n`-th Mersenne-Lucas octonion,
  its coordinate API, and second-order recurrence.
* `Papers.«arxiv-2207.12243».alphaOne`, `Papers.«arxiv-2207.12243».betaOne`,
  `Papers.«arxiv-2207.12243».octCoord_alphaOne`, `Papers.«arxiv-2207.12243».octCoord_betaOne`,
  `Papers.«arxiv-2207.12243».alphaOne_mul_betaOne_ne`: characteristic octonions at `k = 1` and
  their non-commutativity.
* `Papers.«arxiv-2207.12243».norm_sq_mersenneOctonion`,
  `Papers.«arxiv-2207.12243».norm_mersenneOctonion`,
  `Papers.«arxiv-2207.12243».norm_sq_mersenneLucasOctonion`,
  `Papers.«arxiv-2207.12243».norm_mersenneLucasOctonion`: squared-norm and norm formulas.
* `Papers.«arxiv-2207.12243».mersenneOctonion_eq_binet`,
  `Papers.«arxiv-2207.12243».mersenneLucasOctonion_eq_binet`: Binet closed-form formulas at
  `k = 1`.
* `Papers.«arxiv-2207.12243».mersenneOctonion_catalan_left`,
  `Papers.«arxiv-2207.12243».mersenneOctonion_catalan_right`,
  `Papers.«arxiv-2207.12243».mersenneLucasOctonion_catalan_left`,
  `Papers.«arxiv-2207.12243».mersenneLucasOctonion_catalan_right`: Catalan's identities.
* `Papers.«arxiv-2207.12243».mersenneOctonion_cassini_left`,
  `Papers.«arxiv-2207.12243».mersenneOctonion_cassini_right`,
  `Papers.«arxiv-2207.12243».mersenneLucasOctonion_cassini_left`,
  `Papers.«arxiv-2207.12243».mersenneLucasOctonion_cassini_right`,
  `Papers.«arxiv-2207.12243».mersenneLucasOctonion_cassini_left_one_ne`,
  `Papers.«arxiv-2207.12243».mersenneLucasOctonion_cassini_right_one_ne`: Cassini's identities and
  `n = 1` witnesses for the repaired `2 ^ (n - 1)` prefactor.
* `Papers.«arxiv-2207.12243».mersenneOctonion_dOcagne`,
  `Papers.«arxiv-2207.12243».mersenneLucasOctonion_dOcagne`: d'Ocagne's identities.
* `Papers.«arxiv-2207.12243».mersenneOctonion_vajda`,
  `Papers.«arxiv-2207.12243».mersenneLucasOctonion_vajda`: Vajda's identities at `k = 1`.
* `Papers.«arxiv-2207.12243».hasSum_mersenneOctonion_ogf`,
  `Papers.«arxiv-2207.12243».tsum_mersenneOctonion_ogf`,
  `Papers.«arxiv-2207.12243».hasSum_mersenneLucasOctonion_ogf`,
  `Papers.«arxiv-2207.12243».tsum_mersenneLucasOctonion_ogf`,
  `Papers.«arxiv-2207.12243».powerSeries_mersenne_ogf`,
  `Papers.«arxiv-2207.12243».powerSeries_mersenneLucas_ogf`,
  `Papers.«arxiv-2207.12243».hasSum_mersenneOctonion_egf`,
  `Papers.«arxiv-2207.12243».tsum_mersenneOctonion_egf`,
  `Papers.«arxiv-2207.12243».hasSum_mersenneLucasOctonion_egf`,
  `Papers.«arxiv-2207.12243».tsum_mersenneLucasOctonion_egf`: ordinary, formal coordinate power
  series, and exponential generating functions.
* `Papers.«arxiv-2207.12243».sum_mersenneOctonion`,
  `Papers.«arxiv-2207.12243».sum_mersenneLucasOctonion`: finite sum formulas at `k = 1`.

## Source correspondence

* `main.tex` (`arXiv:2207.12243`, staged 2022-07-25):
  * Section 1, `\eqref{mersene}` and `\eqref{merlucas}` (lines 109–119), and Section 4 (line 469):
    `Papers.«arxiv-2207.12243».mersenneSeq`, `Papers.«arxiv-2207.12243».mersenneSeq_eq`,
    `Papers.«arxiv-2207.12243».mersenneLucasSeq`, `Papers.«arxiv-2207.12243».mersenneLucasSeq_eq`.
  * Section 2, `\eqref{octMerrecursive}` (lines 156–159), and Section 4 (line 469):
    `Papers.«arxiv-2207.12243».mersenneOctonion`,
    `Papers.«arxiv-2207.12243».mersenneOctonion_add_two`.
  * Section 3, `\eqref{lucasoctrecursive}` (lines 317–320), and Section 4 (line 469):
    `Papers.«arxiv-2207.12243».mersenneLucasOctonion`,
    `Papers.«arxiv-2207.12243».mersenneLucasOctonion_add_two`.
  * Section 4, Theorem 4.1 (Norms, lines 471–477):
    `Papers.«arxiv-2207.12243».norm_sq_mersenneOctonion`,
    `Papers.«arxiv-2207.12243».norm_mersenneOctonion`,
    `Papers.«arxiv-2207.12243».norm_sq_mersenneLucasOctonion`,
    `Papers.«arxiv-2207.12243».norm_mersenneLucasOctonion`.
  * Section 4, Theorem 4.2 (Binet formulae, lines 478–484):
    `Papers.«arxiv-2207.12243».mersenneOctonion_eq_binet`,
    `Papers.«arxiv-2207.12243».mersenneLucasOctonion_eq_binet`.
  * Section 4, Theorem 4.3 (Catalan's Identities, lines 485–499):
    `Papers.«arxiv-2207.12243».mersenneOctonion_catalan_left`,
    `Papers.«arxiv-2207.12243».mersenneOctonion_catalan_right`,
    `Papers.«arxiv-2207.12243».mersenneLucasOctonion_catalan_left`,
    `Papers.«arxiv-2207.12243».mersenneLucasOctonion_catalan_right`.
  * Section 4, Theorem 4.4 (Cassini's Identities, lines 500–512, parts (3)–(4) repaired):
    `Papers.«arxiv-2207.12243».mersenneOctonion_cassini_left`,
    `Papers.«arxiv-2207.12243».mersenneOctonion_cassini_right`,
    `Papers.«arxiv-2207.12243».mersenneLucasOctonion_cassini_left`,
    `Papers.«arxiv-2207.12243».mersenneLucasOctonion_cassini_right`,
    `Papers.«arxiv-2207.12243».mersenneLucasOctonion_cassini_left_one_ne`,
    `Papers.«arxiv-2207.12243».mersenneLucasOctonion_cassini_right_one_ne`.
  * Section 4, Theorem 4.5 (d'Ocagne's Identities, lines 513–521):
    `Papers.«arxiv-2207.12243».mersenneOctonion_dOcagne`,
    `Papers.«arxiv-2207.12243».mersenneLucasOctonion_dOcagne`.
  * Section 4, Theorem 4.6 (Vajda's Identity at `k = 1`, lines 522–528):
    `Papers.«arxiv-2207.12243».mersenneOctonion_vajda`,
    `Papers.«arxiv-2207.12243».mersenneLucasOctonion_vajda`.
  * Section 4, Theorem 4.7 (Generating functions, lines 529–538):
    `Papers.«arxiv-2207.12243».hasSum_mersenneOctonion_ogf`,
    `Papers.«arxiv-2207.12243».tsum_mersenneOctonion_ogf`,
    `Papers.«arxiv-2207.12243».hasSum_mersenneLucasOctonion_ogf`,
    `Papers.«arxiv-2207.12243».tsum_mersenneLucasOctonion_ogf`,
    `Papers.«arxiv-2207.12243».powerSeries_mersenne_ogf`,
    `Papers.«arxiv-2207.12243».powerSeries_mersenneLucas_ogf`,
    `Papers.«arxiv-2207.12243».hasSum_mersenneOctonion_egf`,
    `Papers.«arxiv-2207.12243».tsum_mersenneOctonion_egf`,
    `Papers.«arxiv-2207.12243».hasSum_mersenneLucasOctonion_egf`,
    `Papers.«arxiv-2207.12243».tsum_mersenneLucasOctonion_egf`.
  * Section 4, Theorem 4.8 (Finite sum formulae, lines 539–545):
    `Papers.«arxiv-2207.12243».sum_mersenneOctonion`,
    `Papers.«arxiv-2207.12243».sum_mersenneLucasOctonion`.
-/

@[expose] public section

namespace Papers.arxiv_2207_12243

open scoped PowerSeries

/-! ### Classical Mersenne and Mersenne-Lucas sequences and octonions (`k = 1`) -/

/-- The classical Mersenne sequence `M_n = kMersenne 1 n = 2 ^ n - 1`. -/
def mersenneSeq (n : ℕ) : ℝ :=
  kMersenne 1 n

/-- Definitional identification of `mersenneSeq` with `kMersenne 1`. -/
theorem mersenneSeq_def (n : ℕ) : mersenneSeq n = kMersenne 1 n :=
  rfl

/-- Closed-form formula for the Mersenne sequence: `mersenneSeq n = (2 : ℝ) ^ n - 1`. -/
theorem mersenneSeq_eq (n : ℕ) : mersenneSeq n = (2 : ℝ) ^ n - 1 :=
  kMersenne_one_eq n

/-- Initial value `mersenneSeq 0 = 0`. -/
@[simp, grind =]
theorem mersenneSeq_zero : mersenneSeq 0 = 0 :=
  kMersenne_zero 1

/-- Initial value `mersenneSeq 1 = 1`. -/
@[simp, grind =]
theorem mersenneSeq_one : mersenneSeq 1 = 1 :=
  kMersenne_one 1

/-- Second-order recurrence `mersenneSeq (n + 2) = 3 * mersenneSeq (n + 1) - 2 * mersenneSeq n`.
-/
@[simp, grind =]
theorem mersenneSeq_add_two (n : ℕ) :
    mersenneSeq (n + 2) = 3 * mersenneSeq (n + 1) - 2 * mersenneSeq n := by
  simpa only [mersenneSeq_def, one_mul, mul_one] using kMersenne_add_two 1 n

/-- The classical Mersenne-Lucas sequence `m_n = kMersenneLucas 1 n = 2 ^ n + 1`. -/
def mersenneLucasSeq (n : ℕ) : ℝ :=
  kMersenneLucas 1 n

/-- Definitional identification of `mersenneLucasSeq` with `kMersenneLucas 1`. -/
theorem mersenneLucasSeq_def (n : ℕ) : mersenneLucasSeq n = kMersenneLucas 1 n :=
  rfl

/-- Closed-form formula for the Mersenne-Lucas sequence: `mersenneLucasSeq n = (2 : ℝ) ^ n + 1`.
-/
theorem mersenneLucasSeq_eq (n : ℕ) : mersenneLucasSeq n = (2 : ℝ) ^ n + 1 :=
  kMersenneLucas_one_eq n

/-- Initial value `mersenneLucasSeq 0 = 2`. -/
@[simp, grind =]
theorem mersenneLucasSeq_zero : mersenneLucasSeq 0 = 2 :=
  kMersenneLucas_zero 1

/-- Initial value `mersenneLucasSeq 1 = 3`. -/
@[simp, grind =]
theorem mersenneLucasSeq_one : mersenneLucasSeq 1 = 3 := by
  simpa only [mersenneLucasSeq_def, mul_one] using kMersenneLucas_one 1

/-- Second-order recurrence
`mersenneLucasSeq (n + 2) = 3 * mersenneLucasSeq (n + 1) - 2 * mersenneLucasSeq n`. -/
@[simp, grind =]
theorem mersenneLucasSeq_add_two (n : ℕ) :
    mersenneLucasSeq (n + 2) = 3 * mersenneLucasSeq (n + 1) - 2 * mersenneLucasSeq n := by
  simpa only [mersenneLucasSeq_def, mul_one] using kMersenneLucas_add_two 1 n

/-- The `n`-th Mersenne octonion `M𝕆_n = kMersenneOctonion 1 n` in
`TauCeti.DivisionOctonionReal`. -/
def mersenneOctonion (n : ℕ) : TauCeti.DivisionOctonionReal :=
  kMersenneOctonion 1 n

/-- Definitional identification of `mersenneOctonion` with `kMersenneOctonion 1`. -/
theorem mersenneOctonion_def (n : ℕ) : mersenneOctonion n = kMersenneOctonion 1 n :=
  rfl

/-- The `r`-th octonion coordinate of `mersenneOctonion n` is `mersenneSeq (n + r)`. -/
@[simp, grind =]
theorem octCoord_mersenneOctonion (n : ℕ) (r : Fin 8) :
    octCoord (mersenneOctonion n) r = mersenneSeq (n + (r : ℕ)) := by
  rw [mersenneOctonion_def, octCoord_kMersenneOctonion, mersenneSeq_def]

/-- Second-order recurrence for Mersenne octonions:
`M𝕆_{n + 2} = 3 • M𝕆_{n + 1} - 2 • M𝕆_n`. -/
theorem mersenneOctonion_add_two (n : ℕ) :
    mersenneOctonion (n + 2) =
      (3 : ℝ) • mersenneOctonion (n + 1) - (2 : ℝ) • mersenneOctonion n := by
  simp only [mersenneOctonion_def]
  exact kMersenneOctonion_one_add_two n

/-- The `n`-th Mersenne-Lucas octonion `m𝕆_n = kMersenneLucasOctonion 1 n` in
`TauCeti.DivisionOctonionReal`. -/
noncomputable def mersenneLucasOctonion (n : ℕ) : TauCeti.DivisionOctonionReal :=
  kMersenneLucasOctonion 1 n

/-- Definitional identification of `mersenneLucasOctonion` with `kMersenneLucasOctonion 1`. -/
theorem mersenneLucasOctonion_def (n : ℕ) :
    mersenneLucasOctonion n = kMersenneLucasOctonion 1 n :=
  rfl

/-- The `r`-th octonion coordinate of `mersenneLucasOctonion n` is `mersenneLucasSeq (n + r)`. -/
@[simp, grind =]
theorem octCoord_mersenneLucasOctonion (n : ℕ) (r : Fin 8) :
    octCoord (mersenneLucasOctonion n) r = mersenneLucasSeq (n + (r : ℕ)) := by
  rw [mersenneLucasOctonion_def, octCoord_kMersenneLucasOctonion, mersenneLucasSeq_def]

/-- Second-order recurrence for Mersenne-Lucas octonions:
`m𝕆_{n + 2} = 3 • m𝕆_{n + 1} - 2 • m𝕆_n`. -/
theorem mersenneLucasOctonion_add_two (n : ℕ) :
    mersenneLucasOctonion (n + 2) =
      (3 : ℝ) • mersenneLucasOctonion (n + 1) - (2 : ℝ) • mersenneLucasOctonion n := by
  simp only [mersenneLucasOctonion_def]
  exact kMersenneLucasOctonion_one_add_two n

/-- The characteristic octonion `α = alpha 1 = ∑ r : Fin 8, 2 ^ r • e_r`. -/
noncomputable def alphaOne : TauCeti.DivisionOctonionReal :=
  alpha 1

/-- The characteristic octonion `β = beta 1 = ∑ r : Fin 8, e_r`. -/
noncomputable def betaOne : TauCeti.DivisionOctonionReal :=
  beta 1

/-- Definitional identification of `alphaOne` with `alpha 1`. -/
theorem alphaOne_def : alphaOne = alpha 1 :=
  rfl

/-- Definitional identification of `betaOne` with `beta 1`. -/
theorem betaOne_def : betaOne = beta 1 :=
  rfl

/-- The `r`-th octonion coordinate of `alphaOne` is `2 ^ r`. -/
@[simp, grind =]
theorem octCoord_alphaOne (r : Fin 8) : octCoord alphaOne r = (2 : ℝ) ^ (r : ℕ) := by
  rw [alphaOne_def, octCoord_alpha, lambda1_one]

/-- The `r`-th octonion coordinate of `betaOne` is `1`. -/
@[simp, grind =]
theorem octCoord_betaOne (r : Fin 8) : octCoord betaOne r = 1 := by
  rw [betaOne_def, octCoord_beta, lambda2_one, one_pow]

/-- Basis expansion `alphaOne = ∑ r : Fin 8, 2 ^ r • e_r`. -/
theorem alphaOne_eq_sum_octBasis : alphaOne = ∑ r : Fin 8, (2 : ℝ) ^ (r : ℕ) • octBasis r := by
  rw [alphaOne_def, alpha_one]

/-- Basis expansion `betaOne = ∑ r : Fin 8, e_r`. -/
theorem betaOne_eq_sum_octBasis : betaOne = ∑ r : Fin 8, octBasis r := by
  rw [betaOne_def, beta_one]

/-- Non-commutativity of the characteristic octonions at `k = 1`:
`alphaOne * betaOne ≠ betaOne * alphaOne`. -/
theorem alphaOne_mul_betaOne_ne : alphaOne * betaOne ≠ betaOne * alphaOne := by
  rw [alphaOne_def, betaOne_def]
  exact alpha_mul_beta_ne_beta_mul_alpha (k := 1) (by norm_num)

/-! ### Norms and Binet formulae -/

private lemma sum_two_pow_two_mul_fin_eight :
    (∑ r : Fin 8, (2 : ℝ) ^ (2 * (r : ℕ))) = 21845 := by
  rw [sum_pow_two_mul_fin_eight]
  norm_num

private lemma sum_one_pow_two_mul_fin_eight :
    (∑ r : Fin 8, (1 : ℝ) ^ (2 * (r : ℕ))) = 8 := by
  rw [sum_pow_two_mul_fin_eight]
  norm_num

/-- Squared norm of the `n`-th Mersenne octonion:
`‖mersenneOctonion n‖ ^ 2 = 21845 * 2 ^ (2 * n) - 510 * 2 ^ n + 8`. -/
theorem norm_sq_mersenneOctonion (n : ℕ) :
    ‖mersenneOctonion n‖ ^ 2 = 21845 * (2 : ℝ) ^ (2 * n) - 510 * (2 : ℝ) ^ n + 8 := by
  have h := norm_sq_kMersenneOctonion (k := 1) (by norm_num) n
  rw [← mersenneOctonion_def, lambda1_one, lambda2_one, sum_two_pow_two_mul_fin_eight,
    sum_one_pow_two_mul_fin_eight, one_pow, one_mul, pow_succ (2 : ℝ) n] at h
  have hden : 9 * (1 : ℝ) ^ 2 - 8 = 1 := by norm_num
  rw [hden, div_one] at h
  rw [h]
  ring

/-- Euclidean norm of the `n`-th Mersenne octonion:
`‖mersenneOctonion n‖ = √(21845 * 2 ^ (2 * n) - 510 * 2 ^ n + 8)`. -/
theorem norm_mersenneOctonion (n : ℕ) :
    ‖mersenneOctonion n‖ =
      Real.sqrt (21845 * (2 : ℝ) ^ (2 * n) - 510 * (2 : ℝ) ^ n + 8) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_mersenneOctonion]

/-- Squared norm of the `n`-th Mersenne-Lucas octonion:
`‖mersenneLucasOctonion n‖ ^ 2 = 21845 * 2 ^ (2 * n) + 510 * 2 ^ n + 8`. -/
theorem norm_sq_mersenneLucasOctonion (n : ℕ) :
    ‖mersenneLucasOctonion n‖ ^ 2 = 21845 * (2 : ℝ) ^ (2 * n) + 510 * (2 : ℝ) ^ n + 8 := by
  have h := norm_sq_kMersenneLucasOctonion (k := 1) (by norm_num) n
  rw [← mersenneLucasOctonion_def, lambda1_one, lambda2_one, sum_two_pow_two_mul_fin_eight,
    sum_one_pow_two_mul_fin_eight, one_pow, one_mul, pow_succ (2 : ℝ) n] at h
  rw [h]
  ring

/-- Euclidean norm of the `n`-th Mersenne-Lucas octonion:
`‖mersenneLucasOctonion n‖ = √(21845 * 2 ^ (2 * n) + 510 * 2 ^ n + 8)`. -/
theorem norm_mersenneLucasOctonion (n : ℕ) :
    ‖mersenneLucasOctonion n‖ =
      Real.sqrt (21845 * (2 : ℝ) ^ (2 * n) + 510 * (2 : ℝ) ^ n + 8) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_mersenneLucasOctonion]

/-- Binet closed-form formula for the `n`-th Mersenne octonion:
`mersenneOctonion n = (2 : ℝ) ^ n • alphaOne - betaOne`. -/
theorem mersenneOctonion_eq_binet (n : ℕ) :
    mersenneOctonion n = (2 : ℝ) ^ n • alphaOne - betaOne := by
  have h := kMersenneOctonion_eq_binet (k := 1) (by norm_num) n
  have hsq : Real.sqrt (9 * (1 : ℝ) ^ 2 - 8) = 1 := by norm_num
  rw [hsq, inv_one, one_smul, ← mersenneOctonion_def, ← alphaOne_def, ← betaOne_def,
    lambda1_one, lambda2_one, one_pow, one_smul] at h
  exact h

/-- Binet closed-form formula for the `n`-th Mersenne-Lucas octonion:
`mersenneLucasOctonion n = (2 : ℝ) ^ n • alphaOne + betaOne`. -/
theorem mersenneLucasOctonion_eq_binet (n : ℕ) :
    mersenneLucasOctonion n = (2 : ℝ) ^ n • alphaOne + betaOne := by
  have h := kMersenneLucasOctonion_eq_binet (k := 1) (by norm_num) n
  rwa [← mersenneLucasOctonion_def, ← alphaOne_def, ← betaOne_def, lambda1_one, lambda2_one,
    one_pow, one_smul] at h

/-! ### Catalan's and Cassini's identities -/

private lemma two_pow_sub_mul_sub_two_mul {n r : ℕ} (hrn : r ≤ n) :
    (2 : ℝ) ^ (n - r) * ((2 : ℝ) ^ r - (2 : ℝ) ^ (2 * r)) =
      (2 : ℝ) ^ n * (1 - (2 : ℝ) ^ r) := by
  have hnr : (2 : ℝ) ^ (n - r) * (2 : ℝ) ^ r = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hrn]
  calc
    (2 : ℝ) ^ (n - r) * ((2 : ℝ) ^ r - (2 : ℝ) ^ (2 * r))
      = (2 : ℝ) ^ (n - r) * (2 : ℝ) ^ r * (1 - (2 : ℝ) ^ r) := by
        rw [two_mul, pow_add]; ring
    _ = (2 : ℝ) ^ n * (1 - (2 : ℝ) ^ r) := by rw [hnr]

private lemma two_pow_sub_mul_sub_one {n r : ℕ} (hrn : r ≤ n) :
    (2 : ℝ) ^ (n - r) * ((2 : ℝ) ^ r - 1) =
      (2 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-(r : ℤ))) := by
  have hnr : (2 : ℝ) ^ (n - r) * (2 : ℝ) ^ r = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hrn]
  have hz : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(r : ℤ)) = (2 : ℝ) ^ (n - r) := by
    rw [← zpow_natCast (2 : ℝ) n, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← sub_eq_add_neg,
      ← Int.ofNat_sub hrn, zpow_natCast]
  calc
    (2 : ℝ) ^ (n - r) * ((2 : ℝ) ^ r - 1)
      = (2 : ℝ) ^ (n - r) * (2 : ℝ) ^ r - (2 : ℝ) ^ (n - r) := by ring
    _ = (2 : ℝ) ^ n - (2 : ℝ) ^ n * (2 : ℝ) ^ (-(r : ℤ)) := by rw [hnr, hz]
    _ = (2 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-(r : ℤ))) := by ring

/-- Left Catalan identity for Mersenne octonions when `r ≤ n`. -/
theorem mersenneOctonion_catalan_left {n r : ℕ} (hrn : r ≤ n) :
    mersenneOctonion (n + r) * mersenneOctonion (n - r) -
        mersenneOctonion n * mersenneOctonion n =
      (2 : ℝ) ^ n •
        ((1 - (2 : ℝ) ^ r) • (alphaOne * betaOne) +
          (1 - (2 : ℝ) ^ (-(r : ℤ))) • (betaOne * alphaOne)) := by
  have h := kMersenneOctonion_catalan_left (k := 1) (by norm_num) hrn
  have hden : 9 * (1 : ℝ) ^ 2 - 8 = 1 := by norm_num
  rw [hden, div_one] at h
  simp only [← mersenneOctonion_def, ← alphaOne_def, ← betaOne_def, lambda1_one, lambda2_one,
    one_pow, smul_add, smul_smul] at h
  rw [two_pow_sub_mul_sub_two_mul hrn, two_pow_sub_mul_sub_one hrn] at h
  simpa only [smul_add, smul_smul] using h

/-- Right Catalan identity for Mersenne octonions when `r ≤ n`. -/
theorem mersenneOctonion_catalan_right {n r : ℕ} (hrn : r ≤ n) :
    mersenneOctonion (n - r) * mersenneOctonion (n + r) -
        mersenneOctonion n * mersenneOctonion n =
      (2 : ℝ) ^ n •
        ((1 - (2 : ℝ) ^ (-(r : ℤ))) • (alphaOne * betaOne) +
          (1 - (2 : ℝ) ^ r) • (betaOne * alphaOne)) := by
  have h := kMersenneOctonion_catalan_right (k := 1) (by norm_num) hrn
  have hden : 9 * (1 : ℝ) ^ 2 - 8 = 1 := by norm_num
  rw [hden, div_one] at h
  simp only [← mersenneOctonion_def, ← alphaOne_def, ← betaOne_def, lambda1_one, lambda2_one,
    one_pow, smul_add, smul_smul] at h
  rw [two_pow_sub_mul_sub_one hrn, two_pow_sub_mul_sub_two_mul hrn] at h
  simpa only [smul_add, smul_smul] using h

/-- Left Catalan identity for Mersenne-Lucas octonions when `r ≤ n`. -/
theorem mersenneLucasOctonion_catalan_left {n r : ℕ} (hrn : r ≤ n) :
    mersenneLucasOctonion (n + r) * mersenneLucasOctonion (n - r) -
        mersenneLucasOctonion n * mersenneLucasOctonion n =
      (2 : ℝ) ^ n •
        (((2 : ℝ) ^ r - 1) • (alphaOne * betaOne) +
          ((2 : ℝ) ^ (-(r : ℤ)) - 1) • (betaOne * alphaOne)) := by
  have h := kMersenneLucasOctonion_catalan_left (k := 1) (by norm_num) hrn
  simp only [← mersenneLucasOctonion_def, ← alphaOne_def, ← betaOne_def, lambda1_one, lambda2_one,
    one_pow] at h
  have hc1 : (2 : ℝ) ^ (n - r) * ((2 : ℝ) ^ (2 * r) - (2 : ℝ) ^ r) =
      (2 : ℝ) ^ n * ((2 : ℝ) ^ r - 1) := by
    linear_combination -(two_pow_sub_mul_sub_two_mul hrn)
  have hc2 : (2 : ℝ) ^ (n - r) * (1 - (2 : ℝ) ^ r) =
      (2 : ℝ) ^ n * ((2 : ℝ) ^ (-(r : ℤ)) - 1) := by
    linear_combination -(two_pow_sub_mul_sub_one hrn)
  rw [smul_add, smul_smul, smul_smul, hc1, hc2] at h
  simpa only [smul_add, smul_smul] using h

/-- Right Catalan identity for Mersenne-Lucas octonions when `r ≤ n`. -/
theorem mersenneLucasOctonion_catalan_right {n r : ℕ} (hrn : r ≤ n) :
    mersenneLucasOctonion (n - r) * mersenneLucasOctonion (n + r) -
        mersenneLucasOctonion n * mersenneLucasOctonion n =
      (2 : ℝ) ^ n •
        (((2 : ℝ) ^ (-(r : ℤ)) - 1) • (alphaOne * betaOne) +
          ((2 : ℝ) ^ r - 1) • (betaOne * alphaOne)) := by
  have h := kMersenneLucasOctonion_catalan_right (k := 1) (by norm_num) hrn
  simp only [← mersenneLucasOctonion_def, ← alphaOne_def, ← betaOne_def, lambda1_one, lambda2_one,
    one_pow] at h
  have hc1 : (2 : ℝ) ^ (n - r) * (1 - (2 : ℝ) ^ r) =
      (2 : ℝ) ^ n * ((2 : ℝ) ^ (-(r : ℤ)) - 1) := by
    linear_combination -(two_pow_sub_mul_sub_one hrn)
  have hc2 : (2 : ℝ) ^ (n - r) * ((2 : ℝ) ^ (2 * r) - (2 : ℝ) ^ r) =
      (2 : ℝ) ^ n * ((2 : ℝ) ^ r - 1) := by
    linear_combination -(two_pow_sub_mul_sub_two_mul hrn)
  rw [smul_add, smul_smul, smul_smul, hc1, hc2] at h
  simpa only [smul_add, smul_smul] using h

/-- Left Cassini identity for Mersenne octonions when `1 ≤ n`. -/
theorem mersenneOctonion_cassini_left {n : ℕ} (hn : 1 ≤ n) :
    mersenneOctonion (n + 1) * mersenneOctonion (n - 1) -
        mersenneOctonion n * mersenneOctonion n =
      (2 : ℝ) ^ (n - 1) • (betaOne * alphaOne - (2 : ℝ) • (alphaOne * betaOne)) := by
  have h := kMersenneOctonion_cassini_left (k := 1) (by norm_num) hn
  simp only [← mersenneOctonion_def, ← alphaOne_def, ← betaOne_def, lambda1_one, lambda2_one] at h
  have hden : (9 * (1 : ℝ) ^ 2 - 8) = 1 := by norm_num
  have hc1 : (2 : ℝ) - (2 : ℝ) ^ 2 = -2 := by norm_num
  have hc2 : (2 : ℝ) - (1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hden, div_one, hc1, hc2, one_smul] at h
  rw [h]
  congr 1
  module

/-- Right Cassini identity for Mersenne octonions when `1 ≤ n`. -/
theorem mersenneOctonion_cassini_right {n : ℕ} (hn : 1 ≤ n) :
    mersenneOctonion (n - 1) * mersenneOctonion (n + 1) -
        mersenneOctonion n * mersenneOctonion n =
      (2 : ℝ) ^ (n - 1) • (alphaOne * betaOne - (2 : ℝ) • (betaOne * alphaOne)) := by
  have h := kMersenneOctonion_cassini_right (k := 1) (by norm_num) hn
  simp only [← mersenneOctonion_def, ← alphaOne_def, ← betaOne_def, lambda1_one, lambda2_one] at h
  have hden : (9 * (1 : ℝ) ^ 2 - 8) = 1 := by norm_num
  have hc1 : (2 : ℝ) - (1 : ℝ) ^ 2 = 1 := by norm_num
  have hc2 : (2 : ℝ) - (2 : ℝ) ^ 2 = -2 := by norm_num
  rw [hden, div_one, hc1, hc2, one_smul] at h
  rw [h]
  congr 1
  module

/-- Left Cassini identity for Mersenne-Lucas octonions when `1 ≤ n`
(with the corrected `2 ^ (n - 1)` prefactor). -/
theorem mersenneLucasOctonion_cassini_left {n : ℕ} (hn : 1 ≤ n) :
    mersenneLucasOctonion (n + 1) * mersenneLucasOctonion (n - 1) -
        mersenneLucasOctonion n * mersenneLucasOctonion n =
      (2 : ℝ) ^ (n - 1) • ((2 : ℝ) • (alphaOne * betaOne) - betaOne * alphaOne) := by
  have h := kMersenneLucasOctonion_cassini_left (k := 1) (by norm_num) hn
  simp only [← mersenneLucasOctonion_def, ← alphaOne_def, ← betaOne_def, lambda1_one,
    lambda2_one] at h
  have hc1 : (2 : ℝ) ^ 2 - 2 = 2 := by norm_num
  have hc2 : (1 : ℝ) ^ 2 - 2 = -1 := by norm_num
  rw [hc1, hc2] at h
  rw [h]
  congr 1
  module

/-- Right Cassini identity for Mersenne-Lucas octonions when `1 ≤ n`
(with the corrected `2 ^ (n - 1)` prefactor). -/
theorem mersenneLucasOctonion_cassini_right {n : ℕ} (hn : 1 ≤ n) :
    mersenneLucasOctonion (n - 1) * mersenneLucasOctonion (n + 1) -
        mersenneLucasOctonion n * mersenneLucasOctonion n =
      (2 : ℝ) ^ (n - 1) • ((2 : ℝ) • (betaOne * alphaOne) - alphaOne * betaOne) := by
  have h := kMersenneLucasOctonion_cassini_right (k := 1) (by norm_num) hn
  simp only [← mersenneLucasOctonion_def, ← alphaOne_def, ← betaOne_def, lambda1_one,
    lambda2_one] at h
  have hc1 : (1 : ℝ) ^ 2 - 2 = -1 := by norm_num
  have hc2 : (2 : ℝ) ^ 2 - 2 = 2 := by norm_num
  rw [hc1, hc2] at h
  rw [h]
  congr 1
  module

private lemma octCoord_alphaOne_mul_betaOne_zero :
    octCoord (alphaOne * betaOne) 0 = -253 := by
  rw [octCoord_def, alphaOne_eq_sum_octBasis, betaOne_eq_sum_octBasis]
  simp only [Fin.sum_univ_eight, Fin.isValue, octBasis_def,
    TauCeti.DivisionOctonionReal.linearIsometryEquivTuple_apply]
  norm_num

private lemma octCoord_betaOne_mul_alphaOne_zero :
    octCoord (betaOne * alphaOne) 0 = -253 := by
  rw [octCoord_def, alphaOne_eq_sum_octBasis, betaOne_eq_sum_octBasis]
  simp only [Fin.sum_univ_eight, Fin.isValue, octBasis_def,
    TauCeti.DivisionOctonionReal.linearIsometryEquivTuple_apply]
  norm_num

/-- Discrepancy witness at `n = 1` for the `2 ^ n` prefactor printed in the source for the
Mersenne-Lucas left Cassini identity. -/
theorem mersenneLucasOctonion_cassini_left_one_ne :
    mersenneLucasOctonion 2 * mersenneLucasOctonion 0 -
        mersenneLucasOctonion 1 * mersenneLucasOctonion 1 ≠
      (2 : ℝ) ^ 1 • ((2 : ℝ) • (alphaOne * betaOne) - betaOne * alphaOne) := by
  rw [mersenneLucasOctonion_cassini_left (n := 1) le_rfl]
  intro h
  have h0 := congrArg (fun z ↦ octCoord z 0) h
  simp only [Nat.sub_self, pow_zero, one_smul, pow_one, octCoord_smul, octCoord_sub,
    octCoord_alphaOne_mul_betaOne_zero, octCoord_betaOne_mul_alphaOne_zero] at h0
  norm_num at h0

/-- Discrepancy witness at `n = 1` for the `2 ^ n` prefactor printed in the source for the
Mersenne-Lucas right Cassini identity. -/
theorem mersenneLucasOctonion_cassini_right_one_ne :
    mersenneLucasOctonion 0 * mersenneLucasOctonion 2 -
        mersenneLucasOctonion 1 * mersenneLucasOctonion 1 ≠
      (2 : ℝ) ^ 1 • ((2 : ℝ) • (betaOne * alphaOne) - alphaOne * betaOne) := by
  rw [mersenneLucasOctonion_cassini_right (n := 1) le_rfl]
  intro h
  have h0 := congrArg (fun z ↦ octCoord z 0) h
  simp only [Nat.sub_self, pow_zero, one_smul, pow_one, octCoord_smul, octCoord_sub,
    octCoord_alphaOne_mul_betaOne_zero, octCoord_betaOne_mul_alphaOne_zero] at h0
  norm_num at h0

/-! ### d'Ocagne's and Vajda's identities -/

/-- d'Ocagne's identity for Mersenne octonions. -/
theorem mersenneOctonion_dOcagne (n r : ℕ) :
    mersenneOctonion r * mersenneOctonion (n + 1) -
        mersenneOctonion (r + 1) * mersenneOctonion n =
      (2 : ℝ) ^ r • (alphaOne * betaOne) - (2 : ℝ) ^ n • (betaOne * alphaOne) := by
  have h := kMersenneOctonion_dOcagne (k := 1) (by norm_num) n r
  have hsq : Real.sqrt (9 * (1 : ℝ) ^ 2 - 8) = 1 := by norm_num
  rw [hsq, inv_one, one_smul] at h
  simpa only [← mersenneOctonion_def, ← alphaOne_def, ← betaOne_def, lambda1_one, lambda2_one,
    one_pow, mul_one] using h

/-- d'Ocagne's identity for Mersenne-Lucas octonions. -/
theorem mersenneLucasOctonion_dOcagne (n r : ℕ) :
    mersenneLucasOctonion r * mersenneLucasOctonion (n + 1) -
        mersenneLucasOctonion (r + 1) * mersenneLucasOctonion n =
      (2 : ℝ) ^ n • (betaOne * alphaOne) - (2 : ℝ) ^ r • (alphaOne * betaOne) := by
  have h := kMersenneLucasOctonion_dOcagne (k := 1) (by norm_num) n r
  have hsq : Real.sqrt (9 * (1 : ℝ) ^ 2 - 8) = 1 := by norm_num
  rw [hsq, one_smul] at h
  simpa only [← mersenneLucasOctonion_def, ← alphaOne_def, ← betaOne_def, lambda1_one, lambda2_one,
    one_pow, mul_one] using h

/-- Vajda's identity for Mersenne octonions at `k = 1`. -/
theorem mersenneOctonion_vajda (n i j : ℕ) :
    mersenneOctonion (n + i) * mersenneOctonion (n + j) -
        mersenneOctonion n * mersenneOctonion (n + i + j) =
      ((2 : ℝ) ^ n * mersenneSeq i) •
        ((2 : ℝ) ^ j • (betaOne * alphaOne) - alphaOne * betaOne) := by
  have h := kMersenneOctonion_vajda (k := 1) (by norm_num) n i j
  have hsq : Real.sqrt (9 * (1 : ℝ) ^ 2 - 8) = 1 := by norm_num
  rw [hsq, div_one] at h
  simpa only [← mersenneOctonion_def, ← mersenneSeq_def, ← alphaOne_def, ← betaOne_def,
    lambda1_one, lambda2_one, one_pow, one_smul] using h

/-- Vajda's identity for Mersenne-Lucas octonions at `k = 1`. -/
theorem mersenneLucasOctonion_vajda (n i j : ℕ) :
    mersenneLucasOctonion (n + i) * mersenneLucasOctonion (n + j) -
        mersenneLucasOctonion n * mersenneLucasOctonion (n + i + j) =
      ((2 : ℝ) ^ n * mersenneSeq i) •
        (alphaOne * betaOne - (2 : ℝ) ^ j • (betaOne * alphaOne)) := by
  have h := kMersenneLucasOctonion_vajda (k := 1) (by norm_num) n i j
  have hsq : Real.sqrt (9 * (1 : ℝ) ^ 2 - 8) = 1 := by norm_num
  rw [hsq, mul_one] at h
  simpa only [← mersenneLucasOctonion_def, ← mersenneSeq_def, ← alphaOne_def, ← betaOne_def,
    lambda1_one, lambda2_one, one_pow, one_smul] using h

/-! ### Ordinary, formal power series, and exponential generating functions -/

private lemma abs_lambda1_one_mul_lt {x : ℝ} (hx : |x| < 1 / 2) : |lambda1 1 * x| < 1 := by
  rw [lambda1_one, abs_mul, abs_of_pos two_pos]
  linarith

private lemma abs_lambda2_one_mul_lt {x : ℝ} (hx : |x| < 1 / 2) : |lambda2 1 * x| < 1 := by
  rw [lambda2_one, one_mul]
  linarith

/-- Ordinary generating function (`HasSum` form) for Mersenne octonions when `|x| < 1 / 2`. -/
theorem hasSum_mersenneOctonion_ogf {x : ℝ} (hx : |x| < 1 / 2) :
    HasSum (fun n : ℕ ↦ x ^ n • mersenneOctonion n)
      ((1 - 3 * x + 2 * x ^ 2)⁻¹ •
        (mersenneOctonion 0 + x • (mersenneOctonion 1 - (3 : ℝ) • mersenneOctonion 0))) := by
  have h := hasSum_kMersenneOctonion_ogf (k := 1) (by norm_num)
    (abs_lambda1_one_mul_lt hx) (abs_lambda2_one_mul_lt hx)
  simpa only [← mersenneOctonion_def, mul_one] using h

/-- Ordinary generating function (`tsum` form) for Mersenne octonions when `|x| < 1 / 2`. -/
theorem tsum_mersenneOctonion_ogf {x : ℝ} (hx : |x| < 1 / 2) :
    (∑' n : ℕ, x ^ n • mersenneOctonion n) =
      (1 - 3 * x + 2 * x ^ 2)⁻¹ •
        (mersenneOctonion 0 + x • (mersenneOctonion 1 - (3 : ℝ) • mersenneOctonion 0)) :=
  (hasSum_mersenneOctonion_ogf hx).tsum_eq

/-- Ordinary generating function (`HasSum` form) for Mersenne-Lucas octonions when
`|x| < 1 / 2`. -/
theorem hasSum_mersenneLucasOctonion_ogf {x : ℝ} (hx : |x| < 1 / 2) :
    HasSum (fun n : ℕ ↦ x ^ n • mersenneLucasOctonion n)
      ((1 - 3 * x + 2 * x ^ 2)⁻¹ •
        (mersenneLucasOctonion 0 +
          x • (mersenneLucasOctonion 1 - (3 : ℝ) • mersenneLucasOctonion 0))) := by
  have h := hasSum_kMersenneLucasOctonion_ogf (k := 1) (by norm_num)
    (abs_lambda1_one_mul_lt hx) (abs_lambda2_one_mul_lt hx)
  simpa only [← mersenneLucasOctonion_def, mul_one] using h

/-- Ordinary generating function (`tsum` form) for Mersenne-Lucas octonions when
`|x| < 1 / 2`. -/
theorem tsum_mersenneLucasOctonion_ogf {x : ℝ} (hx : |x| < 1 / 2) :
    (∑' n : ℕ, x ^ n • mersenneLucasOctonion n) =
      (1 - 3 * x + 2 * x ^ 2)⁻¹ •
        (mersenneLucasOctonion 0 +
          x • (mersenneLucasOctonion 1 - (3 : ℝ) • mersenneLucasOctonion 0)) :=
  (hasSum_mersenneLucasOctonion_ogf hx).tsum_eq

/-- Formal coordinate ordinary generating function for Mersenne octonions in `ℝ⟦X⟧`. -/
theorem powerSeries_mersenne_ogf (r : Fin 8) :
    PowerSeries.mk (fun n : ℕ ↦ octCoord (mersenneOctonion n) r) =
      (PowerSeries.C (octCoord (mersenneOctonion 0) r) +
          PowerSeries.C
              (octCoord (mersenneOctonion 1) r - 3 * octCoord (mersenneOctonion 0) r) *
            PowerSeries.X) *
        (1 - PowerSeries.C (3 : ℝ) * PowerSeries.X +
          PowerSeries.C (2 : ℝ) * PowerSeries.X ^ 2)⁻¹ := by
  have h := powerSeries_kMersenne_ogf 1 r
  simp only [← mersenneOctonion_def, mul_one] at h
  have hc0 : PowerSeries.constantCoeff
      (1 - PowerSeries.C (3 : ℝ) * PowerSeries.X +
        PowerSeries.C (2 : ℝ) * PowerSeries.X ^ 2) ≠ 0 := by
    simp
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hc0, mul_comm]
  exact h

/-- Formal coordinate ordinary generating function for Mersenne-Lucas octonions in `ℝ⟦X⟧`. -/
theorem powerSeries_mersenneLucas_ogf (r : Fin 8) :
    PowerSeries.mk (fun n : ℕ ↦ octCoord (mersenneLucasOctonion n) r) =
      (PowerSeries.C (octCoord (mersenneLucasOctonion 0) r) +
          PowerSeries.C
              (octCoord (mersenneLucasOctonion 1) r -
                3 * octCoord (mersenneLucasOctonion 0) r) *
            PowerSeries.X) *
        (1 - PowerSeries.C (3 : ℝ) * PowerSeries.X +
          PowerSeries.C (2 : ℝ) * PowerSeries.X ^ 2)⁻¹ := by
  simpa only [← mersenneLucasOctonion_def, mul_one] using
    powerSeries_octCoord_kMersenneLucasOctonion_ogf 1 r

/-- Exponential generating function (`HasSum` form) for Mersenne octonions. -/
theorem hasSum_mersenneOctonion_egf (x : ℝ) :
    HasSum (fun n : ℕ ↦ (x ^ n / (n.factorial : ℝ)) • mersenneOctonion n)
      (Real.exp (2 * x) • alphaOne - Real.exp x • betaOne) := by
  have h := hasSum_kMersenneOctonion_egf (k := 1) (by norm_num) x
  simp only [← mersenneOctonion_def, ← alphaOne_def, ← betaOne_def, lambda1_one, lambda2_one,
    one_mul] at h
  have hsq : Real.sqrt (9 * (1 : ℝ) ^ 2 - 8) = 1 := by norm_num
  rwa [hsq, inv_one, one_smul] at h

/-- Exponential generating function (`tsum` form) for Mersenne octonions. -/
theorem tsum_mersenneOctonion_egf (x : ℝ) :
    (∑' n : ℕ, (x ^ n / (n.factorial : ℝ)) • mersenneOctonion n) =
      Real.exp (2 * x) • alphaOne - Real.exp x • betaOne :=
  (hasSum_mersenneOctonion_egf x).tsum_eq

/-- Exponential generating function (`HasSum` form) for Mersenne-Lucas octonions. -/
theorem hasSum_mersenneLucasOctonion_egf (x : ℝ) :
    HasSum (fun n : ℕ ↦ (x ^ n / (n.factorial : ℝ)) • mersenneLucasOctonion n)
      (Real.exp (2 * x) • alphaOne + Real.exp x • betaOne) := by
  have h := hasSum_kMersenneLucasOctonion_egf (k := 1) (by norm_num) x
  simpa only [← mersenneLucasOctonion_def, ← alphaOne_def, ← betaOne_def, lambda1_one, lambda2_one,
    one_mul] using h

/-- Exponential generating function (`tsum` form) for Mersenne-Lucas octonions. -/
theorem tsum_mersenneLucasOctonion_egf (x : ℝ) :
    (∑' n : ℕ, (x ^ n / (n.factorial : ℝ)) • mersenneLucasOctonion n) =
      Real.exp (2 * x) • alphaOne + Real.exp x • betaOne :=
  (hasSum_mersenneLucasOctonion_egf x).tsum_eq

/-! ### Finite sum formulae -/

/-- Finite sum formula for Mersenne octonions (`k = 1`). -/
theorem sum_mersenneOctonion (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), mersenneOctonion j =
      mersenneOctonion (n + 1) - (alphaOne + (n : ℝ) • betaOne) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, mersenneOctonion_eq_binet,
      pow_zero, one_smul, pow_one, Nat.cast_zero, zero_smul, add_zero]
    module
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [mersenneOctonion_eq_binet]
    have hpow : (2 : ℝ) ^ (n + 1 + 1) = 2 * (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ']
    have hnat : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hpow, hnat]
    module

/-- Finite sum formula for Mersenne-Lucas octonions (`k = 1`). -/
theorem sum_mersenneLucasOctonion (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), mersenneLucasOctonion j =
      mersenneLucasOctonion (n + 1) - (alphaOne - (n : ℝ) • betaOne) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, mersenneLucasOctonion_eq_binet,
      pow_zero, one_smul, pow_one, Nat.cast_zero, zero_smul, sub_zero]
    module
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [mersenneLucasOctonion_eq_binet]
    have hpow : (2 : ℝ) ^ (n + 1 + 1) = 2 * (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ']
    have hnat : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hpow, hnat]
    module

end Papers.arxiv_2207_12243
