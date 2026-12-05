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
# Source Discrepancy Counterexamples and Non-Vacuity Witness

This module provides compiling Lean counterexamples on `TauCeti.DivisionOctonionReal` satisfying
all standing assumptions for four statement discrepancies in Kumari, Prasad, and Mahato,
*On $k$-Mersenne and $k$-Mersenne-Lucas Octonions* (`arXiv:2207.12243`, staged 2022-07-25),
together with a joint intended-domain non-vacuity witness.

## Main declarations

* `Papers.«arxiv-2207.12243».erratum_kMersenneOctonion_conjugate_one_one`: counterexample at
  `k = 1`, `n = 1` for the Section 2 conjugate display.
* `Papers.«arxiv-2207.12243».erratum_kMersenneOctonion_ogf_two`: counterexample at `k = 2`,
  `x = 1 / 10` for the Section 2 ordinary generating function denominator.
* `Papers.«arxiv-2207.12243».erratum_kMersenneLucasOctonion_conjugate_one_one`: counterexample at
  `k = 1`, `n = 1` for the Section 3 conjugate display.
* `Papers.«arxiv-2207.12243».erratum_mersenneLucasOctonion_cassini_left_one`,
  `Papers.«arxiv-2207.12243».erratum_mersenneLucasOctonion_cassini_right_one`: counterexamples at
  `k = 1`, `n = 1` for the Section 4 Mersenne-Lucas Cassini identities.
* `Papers.«arxiv-2207.12243».joint_domain_nonvacuity_witness`: joint intended-domain witness at
  `k = 2`, `n = 5`, `r = 2`, `x = 1 / 10`.

## Source correspondence

* `main.tex` (`arXiv:2207.12243`, staged 2022-07-25):
  * Section 2, unnumbered conjugate display (line 154):
    `Papers.«arxiv-2207.12243».erratum_kMersenneOctonion_conjugate_one_one` (repaired in
    `Papers.«arxiv-2207.12243».star_kMersenneOctonion`).
  * Section 2, ordinary generating function theorem, part (1) (line 264):
    `Papers.«arxiv-2207.12243».erratum_kMersenneOctonion_ogf_two` (repaired in
    `Papers.«arxiv-2207.12243».tsum_kMersenneOctonion_ogf`).
  * Section 3, unnumbered conjugate display (line 323):
    `Papers.«arxiv-2207.12243».erratum_kMersenneLucasOctonion_conjugate_one_one` (repaired in
    `Papers.«arxiv-2207.12243».star_kMersenneLucasOctonion`).
  * Section 4, Cassini's identities for Mersenne-Lucas octonions, parts (3)–(4) (lines 506–510):
    `Papers.«arxiv-2207.12243».erratum_mersenneLucasOctonion_cassini_left_one`,
    `Papers.«arxiv-2207.12243».erratum_mersenneLucasOctonion_cassini_right_one` (repaired for
    general `k` in `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_cassini_left` and
    `Papers.«arxiv-2207.12243».kMersenneLucasOctonion_cassini_right`).
  * Standing assumptions across Sections 1–4:
    `Papers.«arxiv-2207.12243».joint_domain_nonvacuity_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2207_12243

private lemma octCoord_sum_succ_zero (f : Fin 7 → ℝ) :
    octCoord (∑ r : Fin 7, f r • octBasis r.succ) 0 = 0 := by
  rw [octCoord_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [octCoord_smul, octCoord_octBasis, ite_eq_right fun h ↦ Fin.succ_ne_zero r h.symm, mul_zero]

private lemma lambda1_two_bounds : 0 < lambda1 2 ∧ lambda1 2 < 6 := by
  have h28 : 9 * (2 : ℝ) ^ 2 - 8 = 28 := by norm_num
  have hsqrt_nonneg : 0 ≤ Real.sqrt 28 := Real.sqrt_nonneg 28
  have hsqrt_lt : Real.sqrt 28 < 6 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [lambda1_def, h28]
  constructor <;> linarith

private lemma lambda2_two_bounds : 0 < lambda2 2 ∧ lambda2 2 ≤ 3 := by
  have h28 : 9 * (2 : ℝ) ^ 2 - 8 = 28 := by norm_num
  have hsqrt_nonneg : 0 ≤ Real.sqrt 28 := Real.sqrt_nonneg 28
  have hsqrt_lt : Real.sqrt 28 < 6 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [lambda2_def, h28]
  constructor <;> linarith

private lemma abs_lambda1_two_mul_tenth_lt_one : |lambda1 2 * (1 / 10)| < 1 := by
  obtain ⟨hpos, hlt⟩ := lambda1_two_bounds
  rw [abs_of_pos (by positivity)]
  linarith

private lemma abs_lambda2_two_mul_tenth_lt_one : |lambda2 2 * (1 / 10)| < 1 := by
  obtain ⟨hpos, hle⟩ := lambda2_two_bounds
  rw [abs_of_pos (by positivity)]
  linarith

private lemma octCoord_octBasis_mul_zero (i j : Fin 8) :
    octCoord (octBasis i * octBasis j) 0 =
      if i = 0 then (if j = 0 then 1 else 0) else if i = j then -1 else 0 := by
  rw [octBasis_mul, octMulTable_def]
  fin_cases i <;> fin_cases j <;> simp

private lemma octCoord_mul_zero (x y : TauCeti.DivisionOctonionReal) :
    octCoord (x * y) 0 =
      octCoord x 0 * octCoord y 0 - ∑ r : Fin 7, octCoord x r.succ * octCoord y r.succ := by
  conv_lhs => rw [octonion_eq_sum_octBasis x, octonion_eq_sum_octBasis y]
  rw [Finset.sum_mul, octCoord_sum]
  simp_rw [Finset.mul_sum, smul_mul_smul, octCoord_sum, octCoord_smul, octCoord_octBasis_mul_zero]
  rw [Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero, sub_eq_add_neg]

private lemma octCoord_alpha_one_mul_beta_one_zero :
    octCoord (alpha 1 * beta 1) 0 = -253 := by
  rw [octCoord_mul_zero]
  simp only [octCoord_alpha, octCoord_beta, lambda1_one, lambda2_one, pow_zero,
    one_pow, mul_one, Fin.sum_univ_seven, Fin.val_succ, Fin.val_zero]
  norm_num

private lemma octCoord_beta_one_mul_alpha_one_zero :
    octCoord (beta 1 * alpha 1) 0 = -253 := by
  rw [octCoord_mul_zero]
  simp only [octCoord_alpha, octCoord_beta, lambda1_one, lambda2_one, pow_zero, one_mul,
    one_pow, Fin.sum_univ_seven, Fin.val_succ, Fin.val_zero]
  norm_num

/-- Counterexample witnessing that replacing the scalar coefficient `M_{k,n}` by `M_{k,0}` in
the conjugation formula for `kMersenneOctonion k n` fails even under `8 < 9 * k ^ 2`: at
`k = 1` and `n = 1`, `8 < 9 * (1 : ℝ) ^ 2` holds while the scalar coordinate of
`star (kMersenneOctonion 1 1)` is `1 ≠ 0`. -/
theorem erratum_kMersenneOctonion_conjugate_one_one :
    (8 < 9 * (1 : ℝ) ^ 2) ∧
      star (kMersenneOctonion 1 1) ≠
        kMersenne 1 0 • (1 : TauCeti.DivisionOctonionReal) -
          ∑ r : Fin 7, kMersenne 1 (1 + (r.succ : ℕ)) • octBasis r.succ := by
  refine ⟨by norm_num, fun h ↦ ?_⟩
  have h0 := congrArg (fun z ↦ octCoord z 0) h
  rw [star_kMersenneOctonion] at h0
  simp only [octCoord_sub, octCoord_smul, octCoord_one, ite_true, mul_one,
    octCoord_sum_succ_zero, sub_zero, kMersenne_one, kMersenne_zero] at h0
  norm_num at h0

/-- Counterexample witnessing that the denominator `1 - 3 * x + 2 * x ^ 2` differs from the
ordinary generating function denominator `1 - 3 * k * x + 2 * x ^ 2` of `kMersenneOctonion`:
at `k = 2` and `x = 1 / 10`, `8 < 9 * 2 ^ 2`, both geometric convergence bounds
`|lambda1 2 * (1 / 10)| < 1` and `|lambda2 2 * (1 / 10)| < 1` hold, the denominator
`1 - 3 * (1 / 10) + 2 * (1 / 10) ^ 2` is nonzero, and the scalar coordinates yield
`5 / 21 ≠ 5 / 36`. -/
theorem erratum_kMersenneOctonion_ogf_two :
    (8 < 9 * (2 : ℝ) ^ 2) ∧
      (|lambda1 2 * (1 / 10)| < 1) ∧
      (|lambda2 2 * (1 / 10)| < 1) ∧
      (1 - 3 * (1 / 10 : ℝ) + 2 * (1 / 10 : ℝ) ^ 2 ≠ 0) ∧
      (∑' n : ℕ, (1 / 10 : ℝ) ^ n • kMersenneOctonion 2 n) ≠
        (1 - 3 * (1 / 10 : ℝ) + 2 * (1 / 10 : ℝ) ^ 2)⁻¹ •
          (kMersenneOctonion 2 0 +
            (1 / 10 : ℝ) • (kMersenneOctonion 2 1 - (3 * 2 : ℝ) • kMersenneOctonion 2 0)) := by
  have hk : 8 < 9 * (2 : ℝ) ^ 2 := by norm_num
  have hx1 : |lambda1 2 * (1 / 10)| < 1 := abs_lambda1_two_mul_tenth_lt_one
  have hx2 : |lambda2 2 * (1 / 10)| < 1 := abs_lambda2_two_mul_tenth_lt_one
  refine ⟨hk, hx1, hx2, by norm_num, fun heq ↦ ?_⟩
  rw [tsum_kMersenneOctonion_ogf hk hx1 hx2] at heq
  have h0 := congrArg (fun z ↦ octCoord z 0) heq
  simp only [octCoord_smul, octCoord_add, octCoord_sub, octCoord_kMersenneOctonion,
    Fin.val_zero, add_zero, kMersenne_zero, kMersenne_one] at h0
  norm_num at h0

/-- Counterexample witnessing that replacing the scalar coefficient `m_{k,n}` by `m_{k,0}` in
the conjugation formula for `kMersenneLucasOctonion k n` fails under `8 < 9 * k ^ 2`: at
`k = 1` and `n = 1`, `8 < 9 * (1 : ℝ) ^ 2` holds while the scalar coordinate of
`star (kMersenneLucasOctonion 1 1)` is `3 ≠ 2`. -/
theorem erratum_kMersenneLucasOctonion_conjugate_one_one :
    (8 < 9 * (1 : ℝ) ^ 2) ∧
      star (kMersenneLucasOctonion 1 1) ≠
        kMersenneLucas 1 0 • (1 : TauCeti.DivisionOctonionReal) -
          ∑ r : Fin 7, kMersenneLucas 1 (1 + (r.succ : ℕ)) • octBasis r.succ :=
  ⟨by norm_num, star_kMersenneLucasOctonion_one_one_ne⟩

/-- Counterexample at `k = 1`, `n = 1` witnessing that the left-shifted Mersenne-Lucas octonion
Cassini identity carries prefactor `2 ^ (n - 1)` rather than `2 ^ n`: comparing scalar
coordinates via `kMersenneLucasOctonion_cassini_left` yields `-253 ≠ -506`. -/
theorem erratum_mersenneLucasOctonion_cassini_left_one :
    kMersenneLucasOctonion 1 (1 + 1) * kMersenneLucasOctonion 1 (1 - 1) -
        kMersenneLucasOctonion 1 1 * kMersenneLucasOctonion 1 1 ≠
      (2 : ℝ) ^ (1 : ℕ) • ((2 : ℝ) • (alpha 1 * beta 1) - beta 1 * alpha 1) := by
  intro h
  have hk : 8 ≤ 9 * (1 : ℝ) ^ 2 := by norm_num
  rw [kMersenneLucasOctonion_cassini_left hk (le_refl 1)] at h
  have h0 := congrArg (fun z ↦ octCoord z 0) h
  simp only [Nat.sub_self, pow_zero, one_smul, lambda1_one, lambda2_one, octCoord_add,
    octCoord_sub, octCoord_smul, octCoord_alpha_one_mul_beta_one_zero,
    octCoord_beta_one_mul_alpha_one_zero] at h0
  norm_num at h0

/-- Counterexample at `k = 1`, `n = 1` witnessing that the right-shifted Mersenne-Lucas octonion
Cassini identity carries prefactor `2 ^ (n - 1)` rather than `2 ^ n`: comparing scalar
coordinates via `kMersenneLucasOctonion_cassini_right` yields `-253 ≠ -506`. -/
theorem erratum_mersenneLucasOctonion_cassini_right_one :
    kMersenneLucasOctonion 1 (1 - 1) * kMersenneLucasOctonion 1 (1 + 1) -
        kMersenneLucasOctonion 1 1 * kMersenneLucasOctonion 1 1 ≠
      (2 : ℝ) ^ (1 : ℕ) • ((2 : ℝ) • (beta 1 * alpha 1) - alpha 1 * beta 1) := by
  intro h
  have hk : 8 ≤ 9 * (1 : ℝ) ^ 2 := by norm_num
  rw [kMersenneLucasOctonion_cassini_right hk (le_refl 1)] at h
  have h0 := congrArg (fun z ↦ octCoord z 0) h
  simp only [Nat.sub_self, pow_zero, one_smul, lambda1_one, lambda2_one, octCoord_add,
    octCoord_sub, octCoord_smul, octCoord_alpha_one_mul_beta_one_zero,
    octCoord_beta_one_mul_alpha_one_zero] at h0
  norm_num at h0

/-- Joint intended-domain non-vacuity witness at `k = 2`, `n = 5`, `r = 2`, and `x = 1 / 10`,
simultaneously inhabiting the standing discriminant inequality `8 < 9 * k ^ 2`, the finite-sum
condition `k ≠ 1`, the Catalan/Cassini index bounds `r ≤ n` and `1 ≤ n`, the generating-function
convergence radii `|lambda1 k * x| < 1` and `|lambda2 k * x| < 1`, non-commutativity of
`alpha k` and `beta k`, and non-associativity on `TauCeti.DivisionOctonionReal`. -/
theorem joint_domain_nonvacuity_witness :
    let k : ℝ := 2
    let n : ℕ := 5
    let r : ℕ := 2
    let x : ℝ := 1 / 10
    (8 < 9 * k ^ 2) ∧ (k ≠ 1) ∧ (r ≤ n) ∧ (1 ≤ n) ∧
      (|lambda1 k * x| < 1) ∧ (|lambda2 k * x| < 1) ∧
      (alpha k * beta k ≠ beta k * alpha k) ∧
      ((octBasis 1 * octBasis 2) * octBasis 4 ≠ octBasis 1 * (octBasis 2 * octBasis 4)) := by
  intro k n r x
  have hk : 8 < 9 * k ^ 2 := by norm_num [k]
  refine ⟨hk, by norm_num [k], by omega, by omega, abs_lambda1_two_mul_tenth_lt_one,
    abs_lambda2_two_mul_tenth_lt_one, alpha_mul_beta_ne_beta_mul_alpha hk, ?_⟩
  intro hassoc
  have h7 := congrArg (fun z ↦ octCoord z 7) hassoc
  simp only [octBasis_mul, octMulTable_def, octCoord_neg, octCoord_octBasis] at h7
  norm_num at h7

end Papers.arxiv_2207_12243
