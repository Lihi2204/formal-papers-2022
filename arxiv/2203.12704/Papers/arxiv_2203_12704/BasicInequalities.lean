module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramadan Elsharif, Mark L. Lewis, "The
   Average of Some Irreducible Character Degrees", arXiv:2203.12704 (v1),
   https://arxiv.org/abs/2203.12704. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rational Degree-Average Inequalities and Interval Extrema

This module develops the real and rational inequalities underlying bounds on the average of
`k`-valued irreducible character degrees of finite groups of odd order. It defines the Frobenius
character-degree average function `frobeniusDegAvg`, proves exact minimum values on closed
intervals via algebraic factorizations, establishes strict monotonicity and minimum values of the
associated exponential rational bounds on `[1, ∞)`, and provides reusable monotonicity and
comparison lemmas for odd prime powers.

## Main declarations

* `Papers.arxiv_2203_12704.frobeniusDegAvg`: the rational function
  `x * (l + q - 1) / (l * x + q - 1)` giving the average degree of `k`-valued irreducible
  characters of a Frobenius group with kernel size `q`, complement size `x`, and `l` linear
  `k`-valued characters, together with `frobeniusDegAvg_def`, `frobeniusDegAvg_apply`,
  `frobeniusDegAvg_self`, and `frobeniusDegAvg_one_left`.
* `Papers.arxiv_2203_12704.isLeast_quad_deg_ratio_Icc_three_half`,
  `Papers.arxiv_2203_12704.isLeast_quad_deg_ratio_Icc_five_half`,
  `Papers.arxiv_2203_12704.isLeast_quad_deg_ratio_Icc_five_quarter`,
  `Papers.arxiv_2203_12704.isLeast_lin_deg_ratio_Icc_three_half`,
  `Papers.arxiv_2203_12704.isLeast_lin_deg_ratio_Icc_five_half`, and
  `Papers.arxiv_2203_12704.isLeast_deg_ratios_on_Icc`: exact `IsLeast` interval minima on closed
  subintervals of `[3, (p ^ a - 1) / 2]` for odd prime powers `p ^ a`.
* `Papers.arxiv_2203_12704.strictMonoOn_three_mul_rpow_add_two_div`,
  `Papers.arxiv_2203_12704.monotoneOn_three_mul_rpow_add_two_div`,
  `Papers.arxiv_2203_12704.isLeast_three_mul_rpow_add_two_div_Ici`,
  `Papers.arxiv_2203_12704.strictMonoOn_three_mul_rpow_div_add_two`,
  `Papers.arxiv_2203_12704.monotoneOn_three_mul_rpow_div_add_two`,
  `Papers.arxiv_2203_12704.isLeast_three_mul_rpow_div_add_two_Ici`,
  `Papers.arxiv_2203_12704.strictMonoOn_three_mul_rpow_sub_one_div`,
  `Papers.arxiv_2203_12704.monotoneOn_three_mul_rpow_sub_one_div`,
  `Papers.arxiv_2203_12704.isLeast_three_mul_rpow_sub_one_div_Ici`, and
  `Papers.arxiv_2203_12704.strictMonoOn_and_isLeast_rpow_deg_bounds`: strict monotonicity,
  monotonicity, and `IsLeast` minima on `[1, ∞)` for `3 * (p ^ x + 2) / (p ^ x + 8)`,
  `3 * p ^ x / (p ^ x + 2)`, and `3 * (p ^ x - 1) / (p ^ x + 3)`.
* `Papers.arxiv_2203_12704.three_mul_pow_add_two_div_mono`,
  `Papers.arxiv_2203_12704.three_mul_pow_div_add_two_mono`,
  `Papers.arxiv_2203_12704.three_mul_pow_sub_one_div_mono`,
  `Papers.arxiv_2203_12704.three_mul_add_two_div_le_pow`,
  `Papers.arxiv_2203_12704.three_mul_sq_add_two_div_le_pow`,
  `Papers.arxiv_2203_12704.three_mul_cube_add_two_div_le_pow`,
  `Papers.arxiv_2203_12704.three_mul_div_add_two_le_pow`,
  `Papers.arxiv_2203_12704.three_mul_sq_div_add_two_le_pow`,
  `Papers.arxiv_2203_12704.three_mul_cube_div_add_two_le_pow`,
  `Papers.arxiv_2203_12704.three_mul_sub_one_div_le_pow`,
  `Papers.arxiv_2203_12704.three_mul_sq_sub_one_div_le_pow`, and
  `Papers.arxiv_2203_12704.three_mul_cube_sub_one_div_le_pow`: natural-exponent monotonicity
  corollaries for prime powers.
* `Papers.arxiv_2203_12704.strictMonoOn_frobeniusDegAvg_Ici`,
  `Papers.arxiv_2203_12704.monotoneOn_frobeniusDegAvg_Ici`,
  `Papers.arxiv_2203_12704.frobeniusDegAvg_le_frobeniusDegAvg_of_le`,
  `Papers.arxiv_2203_12704.three_mul_add_two_div_le_frobeniusDegAvg_self`,
  `Papers.arxiv_2203_12704.three_mul_sub_one_div_le_frobeniusDegAvg_self`,
  `Papers.arxiv_2203_12704.five_mul_add_four_div_le_frobeniusDegAvg_self`,
  `Papers.arxiv_2203_12704.five_mul_div_add_four_le_of_le`,
  `Papers.arxiv_2203_12704.five_mul_add_four_div_add_twenty_four_le_of_le`,
  `Papers.arxiv_2203_12704.seven_mul_div_add_six_le_of_le`,
  `Papers.arxiv_2203_12704.three_mul_add_two_div_le_five_mul_div`,
  `Papers.arxiv_2203_12704.three_mul_add_two_div_lt_three_mul_div`,
  `Papers.arxiv_2203_12704.three_mul_sq_add_two_div_le_five_mul_div`,
  `Papers.arxiv_2203_12704.three_mul_sq_add_two_div_lt_five_mul_add_four_div`,
  `Papers.arxiv_2203_12704.three_mul_div_lt_five_mul_add_four_div`,
  `Papers.arxiv_2203_12704.three_mul_sq_div_lt_five_mul_add_four_div`,
  `Papers.arxiv_2203_12704.three_mul_sq_div_lt_five_mul_sq_add_four_div`,
  `Papers.arxiv_2203_12704.three_mul_sq_add_two_div_lt_five_mul_sq_add_four_div`,
  `Papers.arxiv_2203_12704.three_mul_sub_one_div_lt_three_mul_sq_add_two_div`,
  `Papers.arxiv_2203_12704.three_mul_sub_one_div_lt_three_mul_sq_div`,
  `Papers.arxiv_2203_12704.three_mul_add_two_div_lt_three`,
  `Papers.arxiv_2203_12704.three_mul_div_add_two_lt_three`, and
  `Papers.arxiv_2203_12704.three_mul_sub_one_div_lt_three`: monotonicity and rational comparison
  inequalities used in the abelian-complement and main inductive arguments.

## Source correspondence

* Lemma 2.1 (`\label{lem2.1}` in `arXiv:2203.12704`):
  * Clause (1): `isLeast_quad_deg_ratio_Icc_three_half`
  * Clause (2): `isLeast_quad_deg_ratio_Icc_five_half`
  * Clause (3): `isLeast_quad_deg_ratio_Icc_five_quarter`
  * Clause (4): `isLeast_lin_deg_ratio_Icc_three_half`
  * Clause (5): `isLeast_lin_deg_ratio_Icc_five_half`
  * Combined: `isLeast_deg_ratios_on_Icc`
* Lemma 2.2 (`\label{lem2.2}` in `arXiv:2203.12704`): `strictMonoOn_and_isLeast_rpow_deg_bounds`
  (with component lemmas `strictMonoOn_three_mul_rpow_add_two_div`,
  `isLeast_three_mul_rpow_add_two_div_Ici`, `strictMonoOn_three_mul_rpow_div_add_two`,
  `isLeast_three_mul_rpow_div_add_two_Ici`, `strictMonoOn_three_mul_rpow_sub_one_div`, and
  `isLeast_three_mul_rpow_sub_one_div_Ici`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_12704

/-! ### Private algebraic helpers -/

private lemma odd_prime_ge_three {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    (3 : ℝ) ≤ (p : ℝ) := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr hp_odd even_two
  exact_mod_cast Nat.lt_of_le_of_ne hp.two_le hp2.symm

private lemma odd_prime_pow_ge_three {p a : ℕ} (hp : p.Prime) (hp_odd : Odd p) (ha : 0 < a) :
    (3 : ℝ) ≤ (p : ℝ) ^ a := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr hp_odd even_two
  have hp3 : 3 ≤ p := Nat.lt_of_le_of_ne hp.two_le hp2.symm
  exact_mod_cast le_trans hp3 (Nat.le_self_pow ha.ne' p)

private lemma mobius_lt_of_lt {a b d u v : ℝ} (hu : 0 < u + d) (hv : 0 < v + d)
    (hdet : 0 < a * d - b) (huv : u < v) :
    (a * u + b) / (u + d) < (a * v + b) / (v + d) := by
  rw [div_lt_div_iff₀ hu hv]
  have hdiff : (a * v + b) * (u + d) - (a * u + b) * (v + d) = (a * d - b) * (v - u) := by ring
  have hpos : 0 < (a * d - b) * (v - u) := mul_pos hdet (sub_pos.mpr huv)
  linarith

private lemma mobius_le_of_le {a b d u v : ℝ} (hu : 0 < u + d) (hv : 0 < v + d)
    (hdet : 0 ≤ a * d - b) (huv : u ≤ v) :
    (a * u + b) / (u + d) ≤ (a * v + b) / (v + d) := by
  rw [div_le_div_iff₀ hu hv]
  have hdiff : (a * v + b) * (u + d) - (a * u + b) * (v + d) = (a * d - b) * (v - u) := by ring
  have hnonneg : 0 ≤ (a * d - b) * (v - u) := mul_nonneg hdet (sub_nonneg.mpr huv)
  linarith

private lemma isLeast_image_Ici_of_strictMonoOn {φ : ℝ → ℝ} {c m : ℝ}
    (hmono : StrictMonoOn φ (Set.Ici c)) (hm : φ c = m) :
    IsLeast (φ '' Set.Ici c) m := by
  have hc : c ∈ Set.Ici c := le_rfl
  refine ⟨⟨c, hc, hm⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← hm]
  exact hmono.monotoneOn hc hx hx

private lemma strictMonoOn_mobius_rpow {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {a b d : ℝ} (hd : 0 ≤ d) (hdet : 0 < a * d - b) :
    StrictMonoOn (fun x : ℝ ↦ (a * (p : ℝ) ^ x + b) / ((p : ℝ) ^ x + d)) (Set.Ici (1 : ℝ)) := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := odd_prime_ge_three hp hp_odd
  have hp1 : (1 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by norm_num) hp3
  have hp0 : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by norm_num) hp3
  intro x _ y _ hxy
  have hux : 0 < (p : ℝ) ^ x := Real.rpow_pos_of_pos hp0 x
  have huy : 0 < (p : ℝ) ^ y := Real.rpow_pos_of_pos hp0 y
  have huv : (p : ℝ) ^ x < (p : ℝ) ^ y := Real.rpow_lt_rpow_of_exponent_lt hp1 hxy
  exact mobius_lt_of_lt (by linarith) (by linarith) hdet huv

private lemma mobius_pow_mono {p b a : ℕ} (hp : p.Prime) (hba : b ≤ a)
    {c k d : ℝ} (hd : 0 < d) (hdet : 0 ≤ c * d - k) :
    (c * (p : ℝ) ^ b + k) / ((p : ℝ) ^ b + d) ≤
      (c * (p : ℝ) ^ a + k) / ((p : ℝ) ^ a + d) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hpow : (p : ℝ) ^ b ≤ (p : ℝ) ^ a := pow_le_pow_right₀ hp1 hba
  have hb_pos : (0 : ℝ) ≤ (p : ℝ) ^ b := pow_nonneg (by linarith) b
  have ha_pos : (0 : ℝ) ≤ (p : ℝ) ^ a := pow_nonneg (by linarith) a
  exact mobius_le_of_le (by linarith) (by linarith) hdet hpow

private lemma quad_deg_ratio_ge_three_half {q x : ℝ} (hq3 : 3 ≤ q)
    (hx : x ∈ Set.Icc 3 ((q - 1) / 2)) :
    3 * (q + 2) / (q + 8) ≤ x * (x + q - 1) / (x ^ 2 + q - 1) := by
  rcases hx with ⟨hx_lo, hx_hi⟩
  have hden1 : 0 < q + 8 := by linarith only [hq3]
  have hden2 : 0 < x ^ 2 + q - 1 := by nlinarith
  rw [div_le_div_iff₀ hden1 hden2]
  have hfact :
      x * (x + q - 1) * (q + 8) - 3 * (q + 2) * (x ^ 2 + q - 1) =
        (q - 1) * (x - 3) * (q + 2 - 2 * x) := by ring
  have hnonneg : 0 ≤ (q - 1) * (x - 3) * (q + 2 - 2 * x) :=
    mul_nonneg (mul_nonneg (by linarith only [hq3]) (by linarith only [hx_lo]))
      (by linarith only [hx_hi])
  linarith

private lemma quad_deg_ratio_ge_five_half {q x : ℝ} (hq3 : 3 ≤ q) (hq11 : 11 ≤ q)
    (hx : x ∈ Set.Icc 5 ((q - 1) / 2)) :
    3 * (q - 1) / (q + 3) ≤ x * (x + q - 1) / (x ^ 2 + q - 1) := by
  rcases hx with ⟨hx_lo, hx_hi⟩
  have hden1 : 0 < q + 3 := by linarith only [hq3]
  have hden2 : 0 < x ^ 2 + q - 1 := by nlinarith
  rw [div_le_div_iff₀ hden1 hden2]
  have hfact :
      x * (x + q - 1) * (q + 3) - 3 * (q - 1) * (x ^ 2 + q - 1) =
        (q - 1 - 2 * x) * ((q - 3) * (x - 5) + (2 * q - 12)) := by ring
  have hfac2 : 0 ≤ (q - 3) * (x - 5) + (2 * q - 12) :=
    add_nonneg (mul_nonneg (by linarith only [hq3]) (by linarith only [hx_lo]))
      (by linarith only [hq11])
  have hnonneg : 0 ≤ (q - 1 - 2 * x) * ((q - 3) * (x - 5) + (2 * q - 12)) :=
    mul_nonneg (by linarith only [hx_hi]) hfac2
  linarith

private lemma quad_deg_ratio_ge_five_quarter {q x : ℝ} (hq3 : 3 ≤ q)
    (hx : x ∈ Set.Icc 5 ((q - 1) / 4)) :
    5 * (q + 4) / (q + 24) ≤ x * (x + q - 1) / (x ^ 2 + q - 1) := by
  rcases hx with ⟨hx_lo, hx_hi⟩
  have hden1 : 0 < q + 24 := by linarith only [hq3]
  have hden2 : 0 < x ^ 2 + q - 1 := by nlinarith
  rw [div_le_div_iff₀ hden1 hden2]
  have hfact :
      x * (x + q - 1) * (q + 24) - 5 * (q + 4) * (x ^ 2 + q - 1) =
        (q - 1) * (x - 5) * (q + 4 - 4 * x) := by ring
  have hnonneg : 0 ≤ (q - 1) * (x - 5) * (q + 4 - 4 * x) :=
    mul_nonneg (mul_nonneg (by linarith only [hq3]) (by linarith only [hx_lo]))
      (by linarith only [hx_hi])
  linarith

private lemma lin_deg_ratio_ge_at_left {q c x : ℝ} (hq3 : 3 ≤ q) (hc : 0 ≤ c) (hcx : c ≤ x) :
    c * q / (c + q - 1) ≤ x * q / (x + q - 1) := by
  have hden1 : 0 < c + q - 1 := by linarith
  have hden2 : 0 < x + q - 1 := by linarith
  rw [div_le_div_iff₀ hden1 hden2]
  have hfact : x * q * (c + q - 1) - c * q * (x + q - 1) = q * (q - 1) * (x - c) := by ring
  have hnonneg : 0 ≤ q * (q - 1) * (x - c) :=
    mul_nonneg (mul_nonneg (by linarith only [hq3]) (by linarith only [hq3])) (sub_nonneg.mpr hcx)
  linarith

/-! ### Frobenius degree-average rational function -/

/-- The rational function `x * (l + q - 1) / (l * x + q - 1)` expressing the average degree of
`k`-valued irreducible characters of a Frobenius group with kernel of order `q`, complement of
order `x`, and `l` linear `k`-valued characters. -/
noncomputable def frobeniusDegAvg (q l x : ℝ) : ℝ :=
  x * (l + q - 1) / (l * x + q - 1)

/-- Explicit formula for `frobeniusDegAvg`. -/
theorem frobeniusDegAvg_def (q l x : ℝ) :
    frobeniusDegAvg q l x = x * (l + q - 1) / (l * x + q - 1) := by
  rfl

@[simp, grind =]
theorem frobeniusDegAvg_apply (q l x : ℝ) :
    frobeniusDegAvg q l x = x * (l + q - 1) / (l * x + q - 1) := by
  rfl

/-- Specialization of `frobeniusDegAvg` along the diagonal `l = x`. -/
theorem frobeniusDegAvg_self (q x : ℝ) :
    frobeniusDegAvg q x x = x * (x + q - 1) / (x ^ 2 + q - 1) := by
  rw [frobeniusDegAvg_apply, sq]

/-- Specialization of `frobeniusDegAvg` at `l = 1`. -/
theorem frobeniusDegAvg_one_left (q x : ℝ) :
    frobeniusDegAvg q 1 x = x * q / (x + q - 1) := by
  rw [frobeniusDegAvg_apply]
  ring

/-! ### Closed-interval minima for odd prime powers -/

/-- For an odd prime `p` and positive integer `a` with `7 ≤ p ^ a`, the minimum value of
`x ↦ x * (x + p ^ a - 1) / (x ^ 2 + p ^ a - 1)` on `[3, (p ^ a - 1) / 2]` is
`3 * (p ^ a + 2) / (p ^ a + 8)`. -/
theorem isLeast_quad_deg_ratio_Icc_three_half
    {p a : ℕ} (hp : p.Prime) (hp_odd : Odd p) (ha : 0 < a) (hpa : 7 ≤ p ^ a) :
    IsLeast
      ((fun x : ℝ ↦ x * (x + (p : ℝ) ^ a - 1) / (x ^ 2 + (p : ℝ) ^ a - 1)) ''
        Set.Icc 3 (((p : ℝ) ^ a - 1) / 2))
      (3 * ((p : ℝ) ^ a + 2) / ((p : ℝ) ^ a + 8)) := by
  have hq3 : (3 : ℝ) ≤ (p : ℝ) ^ a := odd_prime_pow_ge_three hp hp_odd ha
  have hq7 : (7 : ℝ) ≤ (p : ℝ) ^ a := by exact_mod_cast hpa
  refine ⟨⟨3, ⟨le_rfl, by linarith only [hq7]⟩, by ring⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact quad_deg_ratio_ge_three_half hq3 hx

/-- For an odd prime `p` and positive integer `a` with `11 ≤ p ^ a`, the minimum value of
`x ↦ x * (x + p ^ a - 1) / (x ^ 2 + p ^ a - 1)` on `[5, (p ^ a - 1) / 2]` is
`3 * (p ^ a - 1) / (p ^ a + 3)`. -/
theorem isLeast_quad_deg_ratio_Icc_five_half
    {p a : ℕ} (hp : p.Prime) (hp_odd : Odd p) (ha : 0 < a) (hpa : 11 ≤ p ^ a) :
    IsLeast
      ((fun x : ℝ ↦ x * (x + (p : ℝ) ^ a - 1) / (x ^ 2 + (p : ℝ) ^ a - 1)) ''
        Set.Icc 5 (((p : ℝ) ^ a - 1) / 2))
      (3 * ((p : ℝ) ^ a - 1) / ((p : ℝ) ^ a + 3)) := by
  have hq3 : (3 : ℝ) ≤ (p : ℝ) ^ a := odd_prime_pow_ge_three hp hp_odd ha
  have hq11 : (11 : ℝ) ≤ (p : ℝ) ^ a := by exact_mod_cast hpa
  refine ⟨⟨((p : ℝ) ^ a - 1) / 2, ⟨by linarith only [hq11], le_rfl⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [div_eq_div_iff (by nlinarith) (by linarith only [hq3])]
    ring
  · rintro _ ⟨x, hx, rfl⟩
    exact quad_deg_ratio_ge_five_half hq3 hq11 hx

/-- For an odd prime `p` and positive integer `a` with `29 ≤ p ^ a`, the minimum value of
`x ↦ x * (x + p ^ a - 1) / (x ^ 2 + p ^ a - 1)` on `[5, (p ^ a - 1) / 4]` is
`5 * (p ^ a + 4) / (p ^ a + 24)`. -/
theorem isLeast_quad_deg_ratio_Icc_five_quarter
    {p a : ℕ} (hp : p.Prime) (hp_odd : Odd p) (ha : 0 < a) (hpa : 29 ≤ p ^ a) :
    IsLeast
      ((fun x : ℝ ↦ x * (x + (p : ℝ) ^ a - 1) / (x ^ 2 + (p : ℝ) ^ a - 1)) ''
        Set.Icc 5 (((p : ℝ) ^ a - 1) / 4))
      (5 * ((p : ℝ) ^ a + 4) / ((p : ℝ) ^ a + 24)) := by
  have hq3 : (3 : ℝ) ≤ (p : ℝ) ^ a := odd_prime_pow_ge_three hp hp_odd ha
  have hq29 : (29 : ℝ) ≤ (p : ℝ) ^ a := by exact_mod_cast hpa
  refine ⟨⟨5, ⟨le_rfl, by linarith only [hq29]⟩, by ring⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact quad_deg_ratio_ge_five_quarter hq3 hx

/-- For an odd prime `p` and positive integer `a` with `11 ≤ p ^ a`, the minimum value of
`x ↦ x * p ^ a / (x + p ^ a - 1)` on `[3, (p ^ a - 1) / 2]` is `3 * p ^ a / (p ^ a + 2)`. -/
theorem isLeast_lin_deg_ratio_Icc_three_half
    {p a : ℕ} (hp : p.Prime) (hp_odd : Odd p) (ha : 0 < a) (hpa : 11 ≤ p ^ a) :
    IsLeast
      ((fun x : ℝ ↦ x * (p : ℝ) ^ a / (x + (p : ℝ) ^ a - 1)) ''
        Set.Icc 3 (((p : ℝ) ^ a - 1) / 2))
      (3 * (p : ℝ) ^ a / ((p : ℝ) ^ a + 2)) := by
  have hq3 : (3 : ℝ) ≤ (p : ℝ) ^ a := odd_prime_pow_ge_three hp hp_odd ha
  have hq11 : (11 : ℝ) ≤ (p : ℝ) ^ a := by exact_mod_cast hpa
  refine ⟨⟨3, ⟨le_rfl, by linarith only [hq11]⟩, by ring⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa [show (3 : ℝ) + (p : ℝ) ^ a - 1 = (p : ℝ) ^ a + 2 by ring] using
    lin_deg_ratio_ge_at_left hq3 (by norm_num : (0 : ℝ) ≤ 3) hx.1

/-- For an odd prime `p` and positive integer `a` with `11 ≤ p ^ a`, the minimum value of
`x ↦ x * p ^ a / (x + p ^ a - 1)` on `[5, (p ^ a - 1) / 2]` is `5 * p ^ a / (p ^ a + 4)`. -/
theorem isLeast_lin_deg_ratio_Icc_five_half
    {p a : ℕ} (hp : p.Prime) (hp_odd : Odd p) (ha : 0 < a) (hpa : 11 ≤ p ^ a) :
    IsLeast
      ((fun x : ℝ ↦ x * (p : ℝ) ^ a / (x + (p : ℝ) ^ a - 1)) ''
        Set.Icc 5 (((p : ℝ) ^ a - 1) / 2))
      (5 * (p : ℝ) ^ a / ((p : ℝ) ^ a + 4)) := by
  have hq3 : (3 : ℝ) ≤ (p : ℝ) ^ a := odd_prime_pow_ge_three hp hp_odd ha
  have hq11 : (11 : ℝ) ≤ (p : ℝ) ^ a := by exact_mod_cast hpa
  refine ⟨⟨5, ⟨le_rfl, by linarith only [hq11]⟩, by ring⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa [show (5 : ℝ) + (p : ℝ) ^ a - 1 = (p : ℝ) ^ a + 4 by ring] using
    lin_deg_ratio_ge_at_left hq3 (by norm_num : (0 : ℝ) ≤ 5) hx.1

/-- Combined closed-interval minimum values for `x ↦ x * (x + p ^ a - 1) / (x ^ 2 + p ^ a - 1)`
and `x ↦ x * p ^ a / (x + p ^ a - 1)` for an odd prime `p` and positive integer `a`. -/
theorem isLeast_deg_ratios_on_Icc {p a : ℕ} (hp : p.Prime) (hp_odd : Odd p) (ha : 0 < a) :
    (7 ≤ p ^ a →
      IsLeast
        ((fun x : ℝ ↦ x * (x + (p : ℝ) ^ a - 1) / (x ^ 2 + (p : ℝ) ^ a - 1)) ''
          Set.Icc 3 (((p : ℝ) ^ a - 1) / 2))
        (3 * ((p : ℝ) ^ a + 2) / ((p : ℝ) ^ a + 8))) ∧
    (11 ≤ p ^ a →
      IsLeast
        ((fun x : ℝ ↦ x * (x + (p : ℝ) ^ a - 1) / (x ^ 2 + (p : ℝ) ^ a - 1)) ''
          Set.Icc 5 (((p : ℝ) ^ a - 1) / 2))
        (3 * ((p : ℝ) ^ a - 1) / ((p : ℝ) ^ a + 3))) ∧
    (29 ≤ p ^ a →
      IsLeast
        ((fun x : ℝ ↦ x * (x + (p : ℝ) ^ a - 1) / (x ^ 2 + (p : ℝ) ^ a - 1)) ''
          Set.Icc 5 (((p : ℝ) ^ a - 1) / 4))
        (5 * ((p : ℝ) ^ a + 4) / ((p : ℝ) ^ a + 24))) ∧
    (11 ≤ p ^ a →
      IsLeast
        ((fun x : ℝ ↦ x * (p : ℝ) ^ a / (x + (p : ℝ) ^ a - 1)) ''
          Set.Icc 3 (((p : ℝ) ^ a - 1) / 2))
        (3 * (p : ℝ) ^ a / ((p : ℝ) ^ a + 2))) ∧
    (11 ≤ p ^ a →
      IsLeast
        ((fun x : ℝ ↦ x * (p : ℝ) ^ a / (x + (p : ℝ) ^ a - 1)) ''
          Set.Icc 5 (((p : ℝ) ^ a - 1) / 2))
        (5 * (p : ℝ) ^ a / ((p : ℝ) ^ a + 4))) :=
  ⟨isLeast_quad_deg_ratio_Icc_three_half hp hp_odd ha,
    isLeast_quad_deg_ratio_Icc_five_half hp hp_odd ha,
    isLeast_quad_deg_ratio_Icc_five_quarter hp hp_odd ha,
    isLeast_lin_deg_ratio_Icc_three_half hp hp_odd ha,
    isLeast_lin_deg_ratio_Icc_five_half hp hp_odd ha⟩

/-! ### Exponential rational bounds on `[1, ∞)` and natural-exponent corollaries -/

/-- For an odd prime `p`, the function `x ↦ 3 * (p ^ x + 2) / (p ^ x + 8)` is strictly increasing
on `[1, ∞)`. -/
theorem strictMonoOn_three_mul_rpow_add_two_div {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    StrictMonoOn (fun x : ℝ ↦ 3 * ((p : ℝ) ^ x + 2) / ((p : ℝ) ^ x + 8)) (Set.Ici (1 : ℝ)) := by
  have hfn : (fun x : ℝ ↦ 3 * ((p : ℝ) ^ x + 2) / ((p : ℝ) ^ x + 8)) =
      fun x : ℝ ↦ (3 * (p : ℝ) ^ x + 6) / ((p : ℝ) ^ x + 8) := by
    ext x; ring
  rw [hfn]
  exact strictMonoOn_mobius_rpow hp hp_odd (by norm_num) (by norm_num)

/-- For an odd prime `p`, the function `x ↦ 3 * (p ^ x + 2) / (p ^ x + 8)` is monotone on
`[1, ∞)`. -/
theorem monotoneOn_three_mul_rpow_add_two_div {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    MonotoneOn (fun x : ℝ ↦ 3 * ((p : ℝ) ^ x + 2) / ((p : ℝ) ^ x + 8)) (Set.Ici (1 : ℝ)) :=
  (strictMonoOn_three_mul_rpow_add_two_div hp hp_odd).monotoneOn

/-- For an odd prime `p`, the minimum value of `x ↦ 3 * (p ^ x + 2) / (p ^ x + 8)` on `[1, ∞)` is
`3 * (p + 2) / (p + 8)`. -/
theorem isLeast_three_mul_rpow_add_two_div_Ici {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    IsLeast
      ((fun x : ℝ ↦ 3 * ((p : ℝ) ^ x + 2) / ((p : ℝ) ^ x + 8)) '' Set.Ici (1 : ℝ))
      (3 * ((p : ℝ) + 2) / ((p : ℝ) + 8)) :=
  isLeast_image_Ici_of_strictMonoOn (strictMonoOn_three_mul_rpow_add_two_div hp hp_odd)
    (by simp [Real.rpow_one])

/-- For an odd prime `p`, the function `x ↦ 3 * p ^ x / (p ^ x + 2)` is strictly increasing on
`[1, ∞)`. -/
theorem strictMonoOn_three_mul_rpow_div_add_two {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    StrictMonoOn (fun x : ℝ ↦ 3 * (p : ℝ) ^ x / ((p : ℝ) ^ x + 2)) (Set.Ici (1 : ℝ)) := by
  have hfn : (fun x : ℝ ↦ 3 * (p : ℝ) ^ x / ((p : ℝ) ^ x + 2)) =
      fun x : ℝ ↦ (3 * (p : ℝ) ^ x + 0) / ((p : ℝ) ^ x + 2) := by
    ext x; ring
  rw [hfn]
  exact strictMonoOn_mobius_rpow hp hp_odd (by norm_num) (by norm_num)

/-- For an odd prime `p`, the function `x ↦ 3 * p ^ x / (p ^ x + 2)` is monotone on `[1, ∞)`. -/
theorem monotoneOn_three_mul_rpow_div_add_two {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    MonotoneOn (fun x : ℝ ↦ 3 * (p : ℝ) ^ x / ((p : ℝ) ^ x + 2)) (Set.Ici (1 : ℝ)) :=
  (strictMonoOn_three_mul_rpow_div_add_two hp hp_odd).monotoneOn

/-- For an odd prime `p`, the minimum value of `x ↦ 3 * p ^ x / (p ^ x + 2)` on `[1, ∞)` is
`3 * p / (p + 2)`. -/
theorem isLeast_three_mul_rpow_div_add_two_Ici {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    IsLeast
      ((fun x : ℝ ↦ 3 * (p : ℝ) ^ x / ((p : ℝ) ^ x + 2)) '' Set.Ici (1 : ℝ))
      (3 * (p : ℝ) / ((p : ℝ) + 2)) :=
  isLeast_image_Ici_of_strictMonoOn (strictMonoOn_three_mul_rpow_div_add_two hp hp_odd)
    (by simp [Real.rpow_one])

/-- For an odd prime `p`, the function `x ↦ 3 * (p ^ x - 1) / (p ^ x + 3)` is strictly increasing
on `[1, ∞)`. -/
theorem strictMonoOn_three_mul_rpow_sub_one_div {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    StrictMonoOn (fun x : ℝ ↦ 3 * ((p : ℝ) ^ x - 1) / ((p : ℝ) ^ x + 3)) (Set.Ici (1 : ℝ)) := by
  have hfn : (fun x : ℝ ↦ 3 * ((p : ℝ) ^ x - 1) / ((p : ℝ) ^ x + 3)) =
      fun x : ℝ ↦ (3 * (p : ℝ) ^ x + -3) / ((p : ℝ) ^ x + 3) := by
    ext x; ring
  rw [hfn]
  exact strictMonoOn_mobius_rpow hp hp_odd (by norm_num) (by norm_num)

/-- For an odd prime `p`, the function `x ↦ 3 * (p ^ x - 1) / (p ^ x + 3)` is monotone on
`[1, ∞)`. -/
theorem monotoneOn_three_mul_rpow_sub_one_div {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    MonotoneOn (fun x : ℝ ↦ 3 * ((p : ℝ) ^ x - 1) / ((p : ℝ) ^ x + 3)) (Set.Ici (1 : ℝ)) :=
  (strictMonoOn_three_mul_rpow_sub_one_div hp hp_odd).monotoneOn

/-- For an odd prime `p`, the minimum value of `x ↦ 3 * (p ^ x - 1) / (p ^ x + 3)` on `[1, ∞)` is
`3 * (p - 1) / (p + 3)`. -/
theorem isLeast_three_mul_rpow_sub_one_div_Ici {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    IsLeast
      ((fun x : ℝ ↦ 3 * ((p : ℝ) ^ x - 1) / ((p : ℝ) ^ x + 3)) '' Set.Ici (1 : ℝ))
      (3 * ((p : ℝ) - 1) / ((p : ℝ) + 3)) :=
  isLeast_image_Ici_of_strictMonoOn (strictMonoOn_three_mul_rpow_sub_one_div hp hp_odd)
    (by simp [Real.rpow_one])

/-- For an odd prime `p`, the three functions `x ↦ 3 * (p ^ x + 2) / (p ^ x + 8)`,
`x ↦ 3 * p ^ x / (p ^ x + 2)`, and `x ↦ 3 * (p ^ x - 1) / (p ^ x + 3)` are strictly increasing on
`[1, ∞)` and attain their minimum values on `[1, ∞)` at `x = 1`. -/
theorem strictMonoOn_and_isLeast_rpow_deg_bounds {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    (StrictMonoOn (fun x : ℝ ↦ 3 * ((p : ℝ) ^ x + 2) / ((p : ℝ) ^ x + 8)) (Set.Ici (1 : ℝ)) ∧
      IsLeast
        ((fun x : ℝ ↦ 3 * ((p : ℝ) ^ x + 2) / ((p : ℝ) ^ x + 8)) '' Set.Ici (1 : ℝ))
        (3 * ((p : ℝ) + 2) / ((p : ℝ) + 8))) ∧
    (StrictMonoOn (fun x : ℝ ↦ 3 * (p : ℝ) ^ x / ((p : ℝ) ^ x + 2)) (Set.Ici (1 : ℝ)) ∧
      IsLeast
        ((fun x : ℝ ↦ 3 * (p : ℝ) ^ x / ((p : ℝ) ^ x + 2)) '' Set.Ici (1 : ℝ))
        (3 * (p : ℝ) / ((p : ℝ) + 2))) ∧
    (StrictMonoOn (fun x : ℝ ↦ 3 * ((p : ℝ) ^ x - 1) / ((p : ℝ) ^ x + 3)) (Set.Ici (1 : ℝ)) ∧
      IsLeast
        ((fun x : ℝ ↦ 3 * ((p : ℝ) ^ x - 1) / ((p : ℝ) ^ x + 3)) '' Set.Ici (1 : ℝ))
        (3 * ((p : ℝ) - 1) / ((p : ℝ) + 3))) :=
  ⟨⟨strictMonoOn_three_mul_rpow_add_two_div hp hp_odd,
      isLeast_three_mul_rpow_add_two_div_Ici hp hp_odd⟩,
    ⟨strictMonoOn_three_mul_rpow_div_add_two hp hp_odd,
      isLeast_three_mul_rpow_div_add_two_Ici hp hp_odd⟩,
    ⟨strictMonoOn_three_mul_rpow_sub_one_div hp hp_odd,
      isLeast_three_mul_rpow_sub_one_div_Ici hp hp_odd⟩⟩

/-- Natural-exponent monotonicity of `a ↦ 3 * (p ^ a + 2) / (p ^ a + 8)` for a prime `p`. -/
theorem three_mul_pow_add_two_div_mono {p b a : ℕ} (hp : p.Prime) (hba : b ≤ a) :
    3 * ((p : ℝ) ^ b + 2) / ((p : ℝ) ^ b + 8) ≤ 3 * ((p : ℝ) ^ a + 2) / ((p : ℝ) ^ a + 8) := by
  have hle := mobius_pow_mono hp hba (c := 3) (k := 6) (d := 8) (by norm_num) (by norm_num)
  convert hle using 2 <;> ring

/-- Natural-exponent monotonicity of `a ↦ 3 * p ^ a / (p ^ a + 2)` for a prime `p`. -/
theorem three_mul_pow_div_add_two_mono {p b a : ℕ} (hp : p.Prime) (hba : b ≤ a) :
    3 * (p : ℝ) ^ b / ((p : ℝ) ^ b + 2) ≤ 3 * (p : ℝ) ^ a / ((p : ℝ) ^ a + 2) := by
  have hle := mobius_pow_mono hp hba (c := 3) (k := 0) (d := 2) (by norm_num) (by norm_num)
  convert hle using 2 <;> ring

/-- Natural-exponent monotonicity of `a ↦ 3 * (p ^ a - 1) / (p ^ a + 3)` for a prime `p`. -/
theorem three_mul_pow_sub_one_div_mono {p b a : ℕ} (hp : p.Prime) (hba : b ≤ a) :
    3 * ((p : ℝ) ^ b - 1) / ((p : ℝ) ^ b + 3) ≤ 3 * ((p : ℝ) ^ a - 1) / ((p : ℝ) ^ a + 3) := by
  have hle := mobius_pow_mono hp hba (c := 3) (k := -3) (d := 3) (by norm_num) (by norm_num)
  convert hle using 2 <;> ring

/-- For a prime `p` and `1 ≤ a`, `3 * (p + 2) / (p + 8) ≤ 3 * (p ^ a + 2) / (p ^ a + 8)`. -/
theorem three_mul_add_two_div_le_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    3 * ((p : ℝ) + 2) / ((p : ℝ) + 8) ≤ 3 * ((p : ℝ) ^ a + 2) / ((p : ℝ) ^ a + 8) := by
  simpa only [pow_one] using three_mul_pow_add_two_div_mono hp ha

/-- For a prime `p` and `2 ≤ a`,
`3 * (p ^ 2 + 2) / (p ^ 2 + 8) ≤ 3 * (p ^ a + 2) / (p ^ a + 8)`. -/
theorem three_mul_sq_add_two_div_le_pow {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    3 * ((p : ℝ) ^ 2 + 2) / ((p : ℝ) ^ 2 + 8) ≤ 3 * ((p : ℝ) ^ a + 2) / ((p : ℝ) ^ a + 8) :=
  three_mul_pow_add_two_div_mono hp ha

/-- For a prime `p` and `3 ≤ a`,
`3 * (p ^ 3 + 2) / (p ^ 3 + 8) ≤ 3 * (p ^ a + 2) / (p ^ a + 8)`. -/
theorem three_mul_cube_add_two_div_le_pow {p a : ℕ} (hp : p.Prime) (ha : 3 ≤ a) :
    3 * ((p : ℝ) ^ 3 + 2) / ((p : ℝ) ^ 3 + 8) ≤ 3 * ((p : ℝ) ^ a + 2) / ((p : ℝ) ^ a + 8) :=
  three_mul_pow_add_two_div_mono hp ha

/-- For a prime `p` and `1 ≤ a`, `3 * p / (p + 2) ≤ 3 * p ^ a / (p ^ a + 2)`. -/
theorem three_mul_div_add_two_le_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    3 * (p : ℝ) / ((p : ℝ) + 2) ≤ 3 * (p : ℝ) ^ a / ((p : ℝ) ^ a + 2) := by
  simpa only [pow_one] using three_mul_pow_div_add_two_mono hp ha

/-- For a prime `p` and `2 ≤ a`, `3 * p ^ 2 / (p ^ 2 + 2) ≤ 3 * p ^ a / (p ^ a + 2)`. -/
theorem three_mul_sq_div_add_two_le_pow {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    3 * (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 + 2) ≤ 3 * (p : ℝ) ^ a / ((p : ℝ) ^ a + 2) :=
  three_mul_pow_div_add_two_mono hp ha

/-- For a prime `p` and `3 ≤ a`, `3 * p ^ 3 / (p ^ 3 + 2) ≤ 3 * p ^ a / (p ^ a + 2)`. -/
theorem three_mul_cube_div_add_two_le_pow {p a : ℕ} (hp : p.Prime) (ha : 3 ≤ a) :
    3 * (p : ℝ) ^ 3 / ((p : ℝ) ^ 3 + 2) ≤ 3 * (p : ℝ) ^ a / ((p : ℝ) ^ a + 2) :=
  three_mul_pow_div_add_two_mono hp ha

/-- For a prime `p` and `1 ≤ a`, `3 * (p - 1) / (p + 3) ≤ 3 * (p ^ a - 1) / (p ^ a + 3)`. -/
theorem three_mul_sub_one_div_le_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    3 * ((p : ℝ) - 1) / ((p : ℝ) + 3) ≤ 3 * ((p : ℝ) ^ a - 1) / ((p : ℝ) ^ a + 3) := by
  simpa only [pow_one] using three_mul_pow_sub_one_div_mono hp ha

/-- For a prime `p` and `2 ≤ a`,
`3 * (p ^ 2 - 1) / (p ^ 2 + 3) ≤ 3 * (p ^ a - 1) / (p ^ a + 3)`. -/
theorem three_mul_sq_sub_one_div_le_pow {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    3 * ((p : ℝ) ^ 2 - 1) / ((p : ℝ) ^ 2 + 3) ≤ 3 * ((p : ℝ) ^ a - 1) / ((p : ℝ) ^ a + 3) :=
  three_mul_pow_sub_one_div_mono hp ha

/-- For a prime `p` and `3 ≤ a`,
`3 * (p ^ 3 - 1) / (p ^ 3 + 3) ≤ 3 * (p ^ a - 1) / (p ^ a + 3)`. -/
theorem three_mul_cube_sub_one_div_le_pow {p a : ℕ} (hp : p.Prime) (ha : 3 ≤ a) :
    3 * ((p : ℝ) ^ 3 - 1) / ((p : ℝ) ^ 3 + 3) ≤ 3 * ((p : ℝ) ^ a - 1) / ((p : ℝ) ^ a + 3) :=
  three_mul_pow_sub_one_div_mono hp ha

/-! ### Monotonicity and rational comparison lemmas for Frobenius degree averages -/

/-- For fixed `q > 1` and `l ≥ 1`, `x ↦ frobeniusDegAvg q l x` is strictly increasing on `[0, ∞)`.
-/
theorem strictMonoOn_frobeniusDegAvg_Ici {q l : ℝ} (hq : 1 < q) (hl : 1 ≤ l) :
    StrictMonoOn (frobeniusDegAvg q l) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [frobeniusDegAvg_apply, frobeniusDegAvg_apply]
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hden1 : 0 < l * x + q - 1 := by
    have hmul : 0 ≤ l * x := mul_nonneg (by linarith) hx0
    linarith
  have hden2 : 0 < l * y + q - 1 := by
    have hmul : 0 ≤ l * y := mul_nonneg (by linarith) hy0
    linarith
  rw [div_lt_div_iff₀ hden1 hden2]
  have hfact :
      y * (l + q - 1) * (l * x + q - 1) - x * (l + q - 1) * (l * y + q - 1) =
        (l + q - 1) * (q - 1) * (y - x) := by ring
  have hpos : 0 < (l + q - 1) * (q - 1) * (y - x) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (sub_pos.mpr hxy)
  linarith

/-- For fixed `q > 1` and `l ≥ 1`, `x ↦ frobeniusDegAvg q l x` is monotone on `[0, ∞)`. -/
theorem monotoneOn_frobeniusDegAvg_Ici {q l : ℝ} (hq : 1 < q) (hl : 1 ≤ l) :
    MonotoneOn (frobeniusDegAvg q l) (Set.Ici 0) :=
  (strictMonoOn_frobeniusDegAvg_Ici hq hl).monotoneOn

/-- Pointwise monotonicity of `frobeniusDegAvg` in its third argument on `[0, ∞)` when
`1 < q` and `1 ≤ l`. -/
theorem frobeniusDegAvg_le_frobeniusDegAvg_of_le {q l x y : ℝ} (hq : 1 < q) (hl : 1 ≤ l)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    frobeniusDegAvg q l x ≤ frobeniusDegAvg q l y :=
  monotoneOn_frobeniusDegAvg_Ici hq hl hx (le_trans hx hxy) hxy

/-- Pointwise lower bound on `frobeniusDegAvg q x x` for `7 ≤ q` and `x ∈ [3, (q - 1) / 2]`. -/
theorem three_mul_add_two_div_le_frobeniusDegAvg_self {q x : ℝ} (hq : 7 ≤ q)
    (hx : x ∈ Set.Icc 3 ((q - 1) / 2)) :
    3 * (q + 2) / (q + 8) ≤ frobeniusDegAvg q x x := by
  rw [frobeniusDegAvg_self]
  exact quad_deg_ratio_ge_three_half (by linarith) hx

/-- Pointwise lower bound on `frobeniusDegAvg q x x` for `11 ≤ q` and `x ∈ [5, (q - 1) / 2]`. -/
theorem three_mul_sub_one_div_le_frobeniusDegAvg_self {q x : ℝ} (hq : 11 ≤ q)
    (hx : x ∈ Set.Icc 5 ((q - 1) / 2)) :
    3 * (q - 1) / (q + 3) ≤ frobeniusDegAvg q x x := by
  rw [frobeniusDegAvg_self]
  exact quad_deg_ratio_ge_five_half (by linarith) hq hx

/-- Pointwise lower bound on `frobeniusDegAvg q x x` for `21 ≤ q` and `x ∈ [5, (q - 1) / 4]`. -/
theorem five_mul_add_four_div_le_frobeniusDegAvg_self {q x : ℝ} (hq : 21 ≤ q)
    (hx : x ∈ Set.Icc 5 ((q - 1) / 4)) :
    5 * (q + 4) / (q + 24) ≤ frobeniusDegAvg q x x := by
  rw [frobeniusDegAvg_self]
  exact quad_deg_ratio_ge_five_quarter (by linarith) hx

/-- Monotonicity of `q ↦ 5 * q / (q + 4)` for `0 < q ≤ r`. -/
theorem five_mul_div_add_four_le_of_le {q r : ℝ} (hq : 0 < q) (hqr : q ≤ r) :
    5 * q / (q + 4) ≤ 5 * r / (r + 4) := by
  simpa only [add_zero] using
    mobius_le_of_le (a := 5) (b := 0) (d := 4) (by linarith) (by linarith) (by norm_num) hqr

/-- Monotonicity of `q ↦ 5 * (q + 4) / (q + 24)` for `0 < q ≤ r`. -/
theorem five_mul_add_four_div_add_twenty_four_le_of_le {q r : ℝ} (hq : 0 < q) (hqr : q ≤ r) :
    5 * (q + 4) / (q + 24) ≤ 5 * (r + 4) / (r + 24) := by
  have hle :=
    mobius_le_of_le (a := 5) (b := 20) (d := 24) (by linarith) (by linarith) (by norm_num) hqr
  convert hle using 2 <;> ring

/-- Monotonicity of `q ↦ 7 * q / (q + 6)` for `0 < q ≤ r`. -/
theorem seven_mul_div_add_six_le_of_le {q r : ℝ} (hq : 0 < q) (hqr : q ≤ r) :
    7 * q / (q + 6) ≤ 7 * r / (r + 6) := by
  simpa only [add_zero] using
    mobius_le_of_le (a := 7) (b := 0) (d := 6) (by linarith) (by linarith) (by norm_num) hqr

/-- For `1 ≤ q`, `3 * (q + 2) / (q + 8) ≤ 5 * q / (q + 4)`. -/
theorem three_mul_add_two_div_le_five_mul_div {q : ℝ} (hq : 1 ≤ q) :
    3 * (q + 2) / (q + 8) ≤ 5 * q / (q + 4) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- For `1 < q`, `3 * (q + 2) / (q + 8) < 3 * q / (q + 2)`. -/
theorem three_mul_add_two_div_lt_three_mul_div {q : ℝ} (hq : 1 < q) :
    3 * (q + 2) / (q + 8) < 3 * q / (q + 2) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- For `1 ≤ p`, `3 * (p ^ 2 + 2) / (p ^ 2 + 8) ≤ 5 * p / (p + 4)` (in particular for `5 ≤ p`). -/
theorem three_mul_sq_add_two_div_le_five_mul_div {p : ℝ} (hp : 1 ≤ p) :
    3 * (p ^ 2 + 2) / (p ^ 2 + 8) ≤ 5 * p / (p + 4) := by
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  have hfact :
      5 * p * (p ^ 2 + 8) - 3 * (p ^ 2 + 2) * (p + 4) =
        2 * (p - 1) * ((p - 5 / 2) ^ 2 + 23 / 4) := by ring
  have hpos : 0 ≤ 2 * (p - 1) * ((p - 5 / 2) ^ 2 + 23 / 4) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

/-- For `26 ≤ p` (in particular for `27 ≤ p`),
`3 * (p ^ 2 + 2) / (p ^ 2 + 8) < 5 * (p + 4) / (p + 24)`. -/
theorem three_mul_sq_add_two_div_lt_five_mul_add_four_div {p : ℝ} (hp : 26 ≤ p) :
    3 * (p ^ 2 + 2) / (p ^ 2 + 8) < 5 * (p + 4) / (p + 24) := by
  rw [div_lt_div_iff₀ (by positivity) (by linarith)]
  have hfact :
      5 * (p + 4) * (p ^ 2 + 8) - 3 * (p ^ 2 + 2) * (p + 24) =
        2 * (p ^ 2 * (p - 26) + 17 * p + 8) := by ring
  have hnn : 0 ≤ p ^ 2 * (p - 26) := mul_nonneg (sq_nonneg p) (by linarith)
  linarith

/-- For `20 < p` (in particular for `27 ≤ p`), `3 * p / (p + 2) < 5 * (p + 4) / (p + 24)`. -/
theorem three_mul_div_lt_five_mul_add_four_div {p : ℝ} (hp : 20 < p) :
    3 * p / (p + 2) < 5 * (p + 4) / (p + 24) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- For `26 ≤ p` (in particular for `27 ≤ p`),
`3 * p ^ 2 / (p ^ 2 + 2) < 5 * (p + 4) / (p + 24)`. -/
theorem three_mul_sq_div_lt_five_mul_add_four_div {p : ℝ} (hp : 26 ≤ p) :
    3 * p ^ 2 / (p ^ 2 + 2) < 5 * (p + 4) / (p + 24) := by
  rw [div_lt_div_iff₀ (by positivity) (by linarith)]
  have hfact :
      5 * (p + 4) * (p ^ 2 + 2) - 3 * p ^ 2 * (p + 24) =
        2 * (p ^ 2 * (p - 26) + 5 * p + 20) := by ring
  have hnn : 0 ≤ p ^ 2 * (p - 26) := mul_nonneg (sq_nonneg p) (by linarith)
  linarith

/-- For `5 ≤ p` (in particular for `6 ≤ p`),
`3 * p ^ 2 / (p ^ 2 + 2) < 5 * (p ^ 2 + 4) / (p ^ 2 + 24)`. -/
theorem three_mul_sq_div_lt_five_mul_sq_add_four_div {p : ℝ} (hp : 5 ≤ p) :
    3 * p ^ 2 / (p ^ 2 + 2) < 5 * (p ^ 2 + 4) / (p ^ 2 + 24) := by
  have hp2 : 20 < p ^ 2 := by nlinarith
  exact three_mul_div_lt_five_mul_add_four_div hp2

/-- For `3 ≤ p`, `3 * (p ^ 2 + 2) / (p ^ 2 + 8) < 5 * (p ^ 2 + 4) / (p ^ 2 + 24)`. -/
theorem three_mul_sq_add_two_div_lt_five_mul_sq_add_four_div {p : ℝ} (hp : 3 ≤ p) :
    3 * (p ^ 2 + 2) / (p ^ 2 + 8) < 5 * (p ^ 2 + 4) / (p ^ 2 + 24) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hfact :
      5 * (p ^ 2 + 4) * (p ^ 2 + 8) - 3 * (p ^ 2 + 2) * (p ^ 2 + 24) =
        2 * (p ^ 2 - 1) * (p ^ 2 - 8) := by ring
  have hpos : 0 < 2 * (p ^ 2 - 1) * (p ^ 2 - 8) :=
    mul_pos (by nlinarith) (by nlinarith)
  linarith

/-- For `0 ≤ p` (in particular for `2 ≤ p`),
`3 * (p - 1) / (p + 3) < 3 * (p ^ 2 + 2) / (p ^ 2 + 8)`. -/
theorem three_mul_sub_one_div_lt_three_mul_sq_add_two_div {p : ℝ} (hp : 0 ≤ p) :
    3 * (p - 1) / (p + 3) < 3 * (p ^ 2 + 2) / (p ^ 2 + 8) := by
  rw [div_lt_div_iff₀ (by linarith) (by positivity)]
  have hfact :
      3 * (p ^ 2 + 2) * (p + 3) - 3 * (p - 1) * (p ^ 2 + 8) =
        6 * (2 * (p - 3 / 4) ^ 2 + 47 / 8) := by ring
  have hpos : 0 < 6 * (2 * (p - 3 / 4) ^ 2 + 47 / 8) := by positivity
  linarith

/-- For `0 ≤ p` (in particular for `2 ≤ p`), `3 * (p - 1) / (p + 3) < 3 * p ^ 2 / (p ^ 2 + 2)`. -/
theorem three_mul_sub_one_div_lt_three_mul_sq_div {p : ℝ} (hp : 0 ≤ p) :
    3 * (p - 1) / (p + 3) < 3 * p ^ 2 / (p ^ 2 + 2) := by
  rw [div_lt_div_iff₀ (by linarith) (by positivity)]
  have hfact :
      3 * p ^ 2 * (p + 3) - 3 * (p - 1) * (p ^ 2 + 2) =
        6 * (2 * (p - 1 / 4) ^ 2 + 7 / 8) := by ring
  have hpos : 0 < 6 * (2 * (p - 1 / 4) ^ 2 + 7 / 8) := by positivity
  linarith

/-- For `0 ≤ q`, `3 * (q + 2) / (q + 8) < 3`. -/
theorem three_mul_add_two_div_lt_three {q : ℝ} (hq : 0 ≤ q) :
    3 * (q + 2) / (q + 8) < 3 := by
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- For `0 ≤ q`, `3 * q / (q + 2) < 3`. -/
theorem three_mul_div_add_two_lt_three {q : ℝ} (hq : 0 ≤ q) :
    3 * q / (q + 2) < 3 := by
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- For `0 ≤ q`, `3 * (q - 1) / (q + 3) < 3`. -/
theorem three_mul_sub_one_div_lt_three {q : ℝ} (hq : 0 ≤ q) :
    3 * (q - 1) / (q + 3) < 3 := by
  rw [div_lt_iff₀ (by linarith)]
  linarith

end Papers.arxiv_2203_12704

end
