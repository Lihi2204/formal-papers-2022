module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manuj Verma, Amit Priyadarshi, and
Saurabh Verma, "Fractal dimension for a class of complex-valued fractal interpolation
functions", arXiv:2204.03622 (v1), https://arxiv.org/abs/2204.03622. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Lacunary Half-Hölder Triangle-Wave Series

This module constructs elementary `1/2`-Hölder lacunary triangle-wave series on `ℝ` with base
`65536 = 2 ^ 16`. These series provide concrete non-degenerate functions satisfying both global
`1/2`-Hölder bounds and Falconer's uniform lower oscillation condition on `[0, 1]`, together with
an alternating multiscale pair whose real and imaginary components satisfy every componentwise
assumption of the `α`-fractal box-dimension theorem in `arXiv:2204.03622v1` while exhibiting
coherent behavior on even scale blocks and independent separation on odd scale blocks.

## Main declarations

- `Real.triWave`: the `1`-periodic unit triangle wave `u ↦ min (Int.fract u) (1 - Int.fract u)`,
  characterized as `|u - (⌊u + 1 / 2⌋ : ℝ)|`, `1`-Lipschitz, and oscillating by at least `1 / 4` on
  every unit interval `[u, u + 1]` and `[u - 1, u]`.
- `Real.lacBase`: symbolic base `65536 = 2 ^ 16` satisfying `(lacBase : ℝ) ^ (1 / 2 : ℝ) = 256`.
- `Real.lacunaryGen`: parameterized base-`65536` lacunary triangle-wave series, proved continuous,
  vanishing at `0` and `1`, globally `1/2`-Hölder continuous, and uniformly lower-oscillating on
  `[0, 1]` under bounded-coefficient, exponent-parity, active-gap, and bounded-skip hypotheses.
- `Real.lacunaryHalfHolder`: canonical specialization with unit coefficients and even exponents
  `2 * k + 2`, proved strictly positive at `1 / (2 * (lacBase : ℝ) ^ 2)` and distinct on `[0, 1]`
  from `t ↦ t * (1 - t)`.
- `Real.altBound`, `Real.blockIndex`, `Real.altCoeffTwo`, `Real.altExpTwo`,
  `Real.altLacunaryOne`, `Real.altLacunaryTwo`: alternating multiscale lacunary pair satisfying
  `Real.exists_coherent_block_approx` on even blocks and `Real.exists_independent_block_sep` on odd
  blocks.

## Source correspondence

- Supports intended-domain inhabitation and componentwise regularity/oscillation hypotheses for
  the `α`-fractal Hölder and box-dimension results of Section 3 in `arXiv:2204.03622v1`.

## Formalization Notes

- Supplies the multiscale analytic pair underlying the statement discrepancy in the final complex
  box-dimension assertion of the main theorem in `arXiv:2204.03622v1`: two
  `1/2`-Hölder real component functions on `[0, 1]` can each satisfy the uniform lower
  oscillation hypothesis (hence each component graph has box dimension `3 / 2`) while the combined
  complex graph fails to have equal lower and upper box dimensions.
-/

public section

open scoped NNReal

namespace Papers.arxiv_2204_03622

namespace Real

open _root_.Real

/-! ### 1. The `1`-periodic unit triangle wave `Real.triWave` -/

/-- The `1`-periodic unit triangle wave `u ↦ min (Int.fract u) (1 - Int.fract u)`, measuring the
distance from `u : ℝ` to the nearest integer. -/
@[expose] noncomputable def triWave (u : ℝ) : ℝ := min (Int.fract u) (1 - Int.fract u)

/-- Unfolding identity for `Real.triWave`. -/
theorem triWave_def (u : ℝ) : triWave u = min (Int.fract u) (1 - Int.fract u) := rfl

/-- Nearest-integer rounding characterization `triWave u = |u - (⌊u + 1 / 2⌋ : ℝ)|`. -/
theorem triWave_eq_abs_sub_floor_add_half (u : ℝ) :
    triWave u = |u - (⌊u + 1 / 2⌋ : ℝ)| := by
  rw [triWave_def]
  have hf₀ := Int.fract_nonneg u; have hf₁ := Int.fract_lt_one u; have hu := Int.fract_add_floor u
  rcases lt_or_ge (Int.fract u) (1 / 2) with hlt | hge
  · have hfl : ⌊u + 1 / 2⌋ = ⌊u⌋ := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [hfl, min_eq_left (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have hfl : ⌊u + 1 / 2⌋ = ⌊u⌋ + 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hfl, Int.cast_add, Int.cast_one, min_eq_right (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- For every integer `n`, `triWave u` is bounded above by `|u - n|`. -/
theorem triWave_le_abs_sub_int (u : ℝ) (n : ℤ) : triWave u ≤ |u - (n : ℝ)| := by
  rw [triWave_def]; have hu := Int.fract_add_floor u
  rcases le_or_gt n ⌊u⌋ with hle | hgt
  · have hcast : (n : ℝ) ≤ (⌊u⌋ : ℝ) := Int.cast_le.mpr hle
    rw [abs_of_nonneg (by linarith [Int.fract_nonneg u])]
    exact (min_le_left _ _).trans (by linarith)
  · have hcast : (⌊u⌋ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show ⌊u⌋ + 1 ≤ n from hgt)
    rw [abs_of_nonpos (by linarith [Int.fract_lt_one u])]
    exact (min_le_right _ _).trans (by linarith)

/-- Every real number `u` attains `triWave u = |u - n|` at some integer `n`. -/
theorem exists_int_triWave_eq_abs_sub (u : ℝ) : ∃ n : ℤ, triWave u = |u - (n : ℝ)| :=
  ⟨⌊u + 1 / 2⌋, triWave_eq_abs_sub_floor_add_half u⟩

/-- `Real.triWave` is everywhere nonnegative. -/
theorem triWave_nonneg (u : ℝ) : 0 ≤ triWave u :=
  le_min (Int.fract_nonneg u) (by linarith [Int.fract_lt_one u])

/-- `Real.triWave` is bounded above by `1 / 2`. -/
theorem triWave_le_half (u : ℝ) : triWave u ≤ 1 / 2 := by
  rw [triWave_def]
  linarith [min_le_left (Int.fract u) (1 - Int.fract u),
    min_le_right (Int.fract u) (1 - Int.fract u)]

@[simp, grind =] theorem triWave_zero : triWave 0 = 0 := by simp [triWave_def]
@[simp, grind =] theorem triWave_one : triWave 1 = 0 := by simp [triWave_def]
@[simp, grind =] theorem triWave_intCast (n : ℤ) : triWave (n : ℝ) = 0 := by simp [triWave_def]
@[simp, grind =] theorem triWave_natCast (n : ℕ) : triWave (n : ℝ) = 0 := by
  simpa using triWave_intCast n
@[simp, grind =] theorem triWave_add_intCast (u : ℝ) (n : ℤ) :
    triWave (u + (n : ℝ)) = triWave u := by simp [triWave_def]
@[simp, grind =] theorem triWave_add_natCast (u : ℝ) (n : ℕ) :
    triWave (u + (n : ℝ)) = triWave u := by simp [triWave_def]
@[simp, grind =] theorem triWave_add_one (u : ℝ) : triWave (u + 1) = triWave u := by
  simpa using triWave_add_intCast u 1
@[simp, grind =] theorem triWave_sub_one (u : ℝ) : triWave (u - 1) = triWave u := by
  simpa [sub_eq_add_neg] using triWave_add_intCast u (-1)

@[simp, grind =]
theorem triWave_neg (u : ℝ) : triWave (-u) = triWave u := by
  refine le_antisymm ?_ ?_
  · obtain ⟨n, hn⟩ := exists_int_triWave_eq_abs_sub u
    exact (triWave_le_abs_sub_int (-u) (-n)).trans_eq
      (by rw [Int.cast_neg, ← abs_neg, (by ring : -(-u - -(n : ℝ)) = u - n), hn])
  · obtain ⟨n, hn⟩ := exists_int_triWave_eq_abs_sub (-u)
    exact (triWave_le_abs_sub_int u (-n)).trans_eq
      (by rw [Int.cast_neg, ← abs_neg, (by ring : -(u - -(n : ℝ)) = -u - n), hn])

/-- On `[0, 1 / 2]`, `Real.triWave` coincides with the identity map. -/
theorem triWave_eq_self_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (1 / 2)) : triWave u = u := by
  rw [triWave_def, Int.fract_eq_self.mpr ⟨hu.1, by linarith [hu.2]⟩,
    min_eq_left (by linarith [hu.2])]

@[grind =] theorem triWave_half : triWave (1 / 2) = 1 / 2 :=
  triWave_eq_self_of_mem_Icc ⟨by norm_num, le_rfl⟩

@[simp, grind =] theorem triWave_inv_two : triWave 2⁻¹ = 2⁻¹ := by
  simpa only [one_div] using triWave_half

/-- At every half-integer `(n : ℝ) + 1 / 2`, `Real.triWave` attains its maximum `1 / 2`. -/
theorem triWave_add_half_of_int (n : ℤ) : triWave ((n : ℝ) + 1 / 2) = 1 / 2 := by
  rw [add_comm, triWave_add_intCast, triWave_half]

/-- `Real.triWave` is `1`-Lipschitz in absolute-value form. -/
theorem abs_triWave_sub_le (u v : ℝ) : |triWave u - triWave v| ≤ |u - v| := by
  rw [abs_sub_le_iff]; refine ⟨?_, ?_⟩
  · obtain ⟨n, hn⟩ := exists_int_triWave_eq_abs_sub v
    linarith [triWave_le_abs_sub_int u n, abs_sub_le u v (n : ℝ)]
  · obtain ⟨n, hn⟩ := exists_int_triWave_eq_abs_sub u
    have htri := abs_sub_le v u (n : ℝ); rw [abs_sub_comm v u] at htri
    linarith [triWave_le_abs_sub_int v n]

/-- `Real.triWave` is globally `1`-Lipschitz. -/
theorem lipschitzWith_triWave : LipschitzWith 1 triWave :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by simpa [Real.dist_eq] using abs_triWave_sub_le u v

/-- `Real.triWave` is continuous on `ℝ`. -/
theorem continuous_triWave : Continuous triWave := lipschitzWith_triWave.continuous

/-- Every unit interval `[u, u + 1]` contains a point `v` where `triWave` differs from `triWave u`
by at least `1 / 4`. -/
theorem exists_mem_Icc_add_one_quarter_le_abs_triWave_sub (u : ℝ) :
    ∃ v ∈ Set.Icc u (u + 1), 1 / 4 ≤ |triWave u - triWave v| := by
  rcases le_or_gt (triWave u) (1 / 4) with hle | hgt
  · refine ⟨(⌈u - 1 / 2⌉ : ℝ) + 1 / 2, ⟨by linarith [Int.le_ceil (u - 1 / 2)],
      by linarith [Int.ceil_lt_add_one (u - 1 / 2)]⟩, ?_⟩
    rw [triWave_add_half_of_int, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · refine ⟨(⌈u⌉ : ℝ), ⟨Int.le_ceil u, (Int.ceil_lt_add_one u).le⟩, ?_⟩
    rw [triWave_intCast, sub_zero, abs_of_nonneg (triWave_nonneg u)]; exact hgt.le

/-- Every backward unit interval `[u - 1, u]` contains a point `v` where `triWave` differs from
`triWave u` by at least `1 / 4`. -/
theorem exists_mem_Icc_sub_one_quarter_le_abs_triWave_sub (u : ℝ) :
    ∃ v ∈ Set.Icc (u - 1) u, 1 / 4 ≤ |triWave u - triWave v| := by
  obtain ⟨v, hv, hosc⟩ := exists_mem_Icc_add_one_quarter_le_abs_triWave_sub (u - 1)
  exact ⟨v, ⟨hv.1, by linarith [hv.2]⟩, by simpa [triWave_sub_one] using hosc⟩

private lemma exists_mem_Icc_unit_scaled_oscillation {a t₁ : ℝ} (ha : 2 ≤ a)
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t₂ ∈ Set.Icc (0 : ℝ) 1, |t₁ - t₂| ≤ a⁻¹ ∧ 1 / 4 ≤ |triWave (a * t₁) - triWave (a * t₂)| := by
  have hapos : 0 < a := by linarith
  have hainv_le : a⁻¹ ≤ 1 / 2 := (inv_le_comm₀ hapos (by norm_num)).mpr (by linarith)
  have ha_inv : a⁻¹ * a = 1 := inv_mul_cancel₀ hapos.ne'
  rcases le_or_gt t₁ (1 / 2) with ht_left | ht_right
  · obtain ⟨v, hv, hosc⟩ := exists_mem_Icc_add_one_quarter_le_abs_triWave_sub (a * t₁)
    have hlow : t₁ ≤ v / a := (le_div_iff₀ hapos).mpr (by linarith [hv.1])
    have hhigh : v / a ≤ t₁ + a⁻¹ := (div_le_iff₀ hapos).mpr (by linarith [hv.2])
    refine ⟨v / a, ⟨ht₁.1.trans hlow, by linarith⟩, ?_,
      by simpa [mul_div_cancel₀ v hapos.ne'] using hosc⟩
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · obtain ⟨v, hv, hosc⟩ := exists_mem_Icc_sub_one_quarter_le_abs_triWave_sub (a * t₁)
    have hlow : t₁ - a⁻¹ ≤ v / a := (le_div_iff₀ hapos).mpr (by linarith [hv.1])
    have hhigh : v / a ≤ t₁ := (div_le_iff₀ hapos).mpr (by linarith [hv.2])
    refine ⟨v / a, ⟨by linarith, hhigh.trans ht₁.2⟩, ?_,
      by simpa [mul_div_cancel₀ v hapos.ne'] using hosc⟩
    rw [abs_of_nonneg (by linarith)]; linarith

/-! ### 2. General base-`65536` lacunary `1/2`-Hölder series and `Real.lacunaryHalfHolder` -/

/-- Symbolic base `65536 = 2 ^ 16` for lacunary triangle-wave series, chosen so
`(lacBase : ℝ) ^ (1 / 2 : ℝ) = 256`. -/
@[expose] def lacBase : ℕ := 65536

/-- Unfolding identity for `Real.lacBase`. -/
theorem lacBase_def : lacBase = 65536 := rfl

/-- `Real.lacBase` equals `2 ^ 16`. -/
theorem lacBase_eq_pow : lacBase = 2 ^ 16 := by norm_num [lacBase]

private lemma lacBase_pos : (0 : ℝ) < lacBase := by norm_num [lacBase]
private lemma lacBase_inv_pos : (0 : ℝ) < (lacBase : ℝ)⁻¹ := inv_pos.mpr lacBase_pos
private lemma lacBase_inv_nonneg : (0 : ℝ) ≤ (lacBase : ℝ)⁻¹ := lacBase_inv_pos.le
private lemma lacBase_inv_lt_one : (lacBase : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by norm_num [lacBase])

private lemma lacBase_pow_mul_inv_pow (a b : ℕ) :
    (lacBase : ℝ) ^ a * ((lacBase : ℝ)⁻¹) ^ (a + b) = ((lacBase : ℝ)⁻¹) ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ lacBase_pos.ne', one_pow, one_mul]

private lemma lacBase_inv_pow_mul_pow (a b : ℕ) :
    ((lacBase : ℝ)⁻¹) ^ a * (lacBase : ℝ) ^ (a + b) = (lacBase : ℝ) ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ lacBase_pos.ne', one_pow, one_mul]

/-- Exact square-root identity `(lacBase : ℝ) ^ (1 / 2 : ℝ) = 256`. -/
theorem rpow_half_lacBase : (lacBase : ℝ) ^ (1 / 2 : ℝ) = 256 := by
  rw [(by norm_num [lacBase] : (lacBase : ℝ) = (256 : ℝ) ^ (2 : ℕ)),
    ← Real.rpow_natCast 256 2, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma rpow_half_lacBase_inv_two_mul (m : ℕ) :
    (((lacBase : ℝ)⁻¹) ^ (2 * m)) ^ (1 / 2 : ℝ) = ((lacBase : ℝ)⁻¹) ^ m := by
  rw [← Real.rpow_natCast ((lacBase : ℝ)⁻¹) (2 * m), ← Real.rpow_mul lacBase_inv_nonneg,
    (by push_cast; ring : ((2 * m : ℕ) : ℝ) * (1 / 2 : ℝ) = (m : ℝ)), Real.rpow_natCast]

private lemma sum_range_lacBase_pow_succ (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (lacBase : ℝ) ^ i ≤ 2 * (lacBase : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [show (2 : ℝ) ≤ lacBase by norm_num [lacBase],
      show (0 : ℝ) ≤ (lacBase : ℝ) ^ m by positivity]

private lemma sum_range_lacBase_pow_succ_le (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (lacBase : ℝ) ^ (k + 1) ≤ 2 * (lacBase : ℝ) ^ (m + 1) := by
  simp_rw [pow_succ _ _]; rw [← Finset.sum_mul]
  nlinarith [sum_range_lacBase_pow_succ m, lacBase_pos]

private lemma summable_lacBase_inv_succ :
    Summable (fun k : ℕ ↦ ((lacBase : ℝ)⁻¹) ^ (k + 1)) := by
  simpa [pow_succ] using
    (summable_geometric_of_lt_one lacBase_inv_nonneg lacBase_inv_lt_one).mul_right (lacBase : ℝ)⁻¹

private lemma tsum_lacBase_inv_succ_eq :
    (∑' k : ℕ, ((lacBase : ℝ)⁻¹) ^ (k + 1)) = (lacBase - 1 : ℝ)⁻¹ := by
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one lacBase_inv_nonneg lacBase_inv_lt_one]
  norm_num [lacBase]

private lemma abs_tsum_le_mul_lacBase_pred_inv {f : ℕ → ℝ} {A : ℝ}
    (hf : ∀ j : ℕ, |f j| ≤ A * ((lacBase : ℝ)⁻¹) ^ (j + 1)) :
    |∑' j : ℕ, f j| ≤ A * (lacBase - 1 : ℝ)⁻¹ := by
  have hb := tsum_of_norm_bounded (f := f) (summable_lacBase_inv_succ.mul_left A).hasSum
    fun j ↦ by rw [Real.norm_eq_abs]; exact hf j
  rwa [Real.norm_eq_abs, tsum_mul_left, tsum_lacBase_inv_succ_eq] at hb

private noncomputable def lacTerm (c : ℕ → ℝ) (e : ℕ → ℕ) (k : ℕ) (t : ℝ) : ℝ :=
  c k * ((lacBase : ℝ)⁻¹) ^ (k + 1) * triWave ((lacBase : ℝ) ^ e k * t)

/-- General base-`65536` lacunary triangle-wave series
`t ↦ ∑' k : ℕ, c k * (lacBase : ℝ)⁻¹ ^ (k + 1) * triWave ((lacBase : ℝ) ^ e k * t)`. -/
@[expose] noncomputable def lacunaryGen (c : ℕ → ℝ) (e : ℕ → ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, c k * ((lacBase : ℝ)⁻¹) ^ (k + 1) * triWave ((lacBase : ℝ) ^ e k * t)

/-- Unfolding identity for `Real.lacunaryGen`. -/
theorem lacunaryGen_def (c : ℕ → ℝ) (e : ℕ → ℕ) (t : ℝ) :
    lacunaryGen c e t =
      ∑' k : ℕ, c k * ((lacBase : ℝ)⁻¹) ^ (k + 1) * triWave ((lacBase : ℝ) ^ e k * t) := rfl

private lemma lacunaryGen_eq_tsum (c : ℕ → ℝ) (e : ℕ → ℕ) (t : ℝ) :
    lacunaryGen c e t = ∑' k : ℕ, lacTerm c e k t := rfl

private lemma lacTerm_nonneg {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k ∧ c k ≤ 1) (e : ℕ → ℕ) (k : ℕ)
    (t : ℝ) : 0 ≤ lacTerm c e k t :=
  mul_nonneg (mul_nonneg (hc k).1 (pow_nonneg lacBase_inv_nonneg _)) (triWave_nonneg _)

private lemma lacTerm_le_half_pow {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k ∧ c k ≤ 1) (e : ℕ → ℕ) (k : ℕ)
    (t : ℝ) : lacTerm c e k t ≤ (1 / 2 : ℝ) * ((lacBase : ℝ)⁻¹) ^ (k + 1) :=
  (mul_le_mul (mul_le_mul_of_nonneg_right (hc k).2 (pow_nonneg lacBase_inv_nonneg _))
    (triWave_le_half _) (triWave_nonneg _) (by positivity)).trans_eq (by ring)

private lemma norm_lacTerm_le {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k ∧ c k ≤ 1) (e : ℕ → ℕ) (k : ℕ)
    (t : ℝ) : ‖lacTerm c e k t‖ ≤ ((lacBase : ℝ)⁻¹) ^ (k + 1) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (lacTerm_nonneg hc e k t)]
  linarith [lacTerm_le_half_pow hc e k t, pow_nonneg lacBase_inv_nonneg (k + 1)]

private lemma summable_lacTerm {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k ∧ c k ≤ 1) (e : ℕ → ℕ) (t : ℝ) :
    Summable (fun k ↦ lacTerm c e k t) :=
  Summable.of_norm_bounded summable_lacBase_inv_succ fun k ↦ norm_lacTerm_le hc e k t

private lemma abs_lacTerm_sub_le_half_pow {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k ∧ c k ≤ 1) (e : ℕ → ℕ)
    (k : ℕ) (t₁ t₂ : ℝ) :
    |lacTerm c e k t₁ - lacTerm c e k t₂| ≤ (1 / 2 : ℝ) * ((lacBase : ℝ)⁻¹) ^ (k + 1) :=
  abs_le.mpr ⟨by linarith [lacTerm_nonneg hc e k t₁, lacTerm_le_half_pow hc e k t₂],
    by linarith [lacTerm_nonneg hc e k t₂, lacTerm_le_half_pow hc e k t₁]⟩

private lemma abs_lacTerm_sub_le_lip {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k ∧ c k ≤ 1) (e : ℕ → ℕ)
    (k : ℕ) (t₁ t₂ : ℝ) :
    |lacTerm c e k t₁ - lacTerm c e k t₂| ≤
      ((lacBase : ℝ)⁻¹) ^ (k + 1) * (lacBase : ℝ) ^ e k * |t₁ - t₂| := by
  have hp := pow_nonneg lacBase_inv_nonneg (k + 1)
  have hBp : 0 ≤ (lacBase : ℝ) ^ e k := by positivity
  have htri := (abs_triWave_sub_le ((lacBase : ℝ) ^ e k * t₁) ((lacBase : ℝ) ^ e k * t₂)).trans_eq
    (by rw [← mul_sub, abs_mul, abs_of_nonneg hBp])
  rw [(by simp only [lacTerm]; ring : lacTerm c e k t₁ - lacTerm c e k t₂ =
    c k * ((lacBase : ℝ)⁻¹) ^ (k + 1) *
      (triWave ((lacBase : ℝ) ^ e k * t₁) - triWave ((lacBase : ℝ) ^ e k * t₂))),
    abs_mul, abs_of_nonneg (mul_nonneg (hc k).1 hp)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (hc k).2 hp) htri (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

private lemma lacBase_inv_pow_mul_pow_le {k ek : ℕ} (he : ek ≤ 2 * k + 2) :
    ((lacBase : ℝ)⁻¹) ^ (k + 1) * (lacBase : ℝ) ^ ek ≤ (lacBase : ℝ) ^ (k + 1) := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num [lacBase]) he)
    (pow_nonneg lacBase_inv_nonneg _)).trans_eq ?_
  rw [(by omega : 2 * k + 2 = (k + 1) + (k + 1)), lacBase_inv_pow_mul_pow]

private lemma sum_range_abs_lacTerm_sub_le {c : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    {e : ℕ → ℕ} (he : ∀ i, e i ≤ 2 * i + 2) (m : ℕ) (t₁ t₂ : ℝ) :
    ∑ i ∈ Finset.range (m + 1), |lacTerm c e i t₁ - lacTerm c e i t₂| ≤
      2 * (lacBase : ℝ) ^ (m + 1) * |t₁ - t₂| := by
  refine (Finset.sum_le_sum fun i _ ↦ (abs_lacTerm_sub_le_lip hc e i t₁ t₂).trans
    (mul_le_mul_of_nonneg_right (lacBase_inv_pow_mul_pow_le (he i)) (abs_nonneg _))).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_range_lacBase_pow_succ_le m) (abs_nonneg _)

/-- Pointwise summability of the series defining `Real.lacunaryGen c e t` when `0 ≤ c k ≤ 1`. -/
theorem summable_lacunaryGen_term {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k ∧ c k ≤ 1) (e : ℕ → ℕ)
    (t : ℝ) :
    Summable (fun k : ℕ ↦ c k * ((lacBase : ℝ)⁻¹) ^ (k + 1) * triWave ((lacBase : ℝ) ^ e k * t)) :=
  summable_lacTerm hc e t

/-- Continuity of `Real.lacunaryGen c e` for any `[0, 1]`-valued coefficient sequence `c`. -/
theorem continuous_lacunaryGen {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k ∧ c k ≤ 1) (e : ℕ → ℕ) :
    Continuous (lacunaryGen c e) :=
  continuous_tsum
    (fun _ ↦ continuous_const.mul (continuous_triWave.comp (continuous_const.mul continuous_id)))
    summable_lacBase_inv_succ (fun k t ↦ norm_lacTerm_le hc e k t)

@[simp, grind =] theorem lacunaryGen_zero (c : ℕ → ℝ) (e : ℕ → ℕ) : lacunaryGen c e 0 = 0 := by
  simp [lacunaryGen_def]

@[simp, grind =] theorem lacunaryGen_one (c : ℕ → ℝ) (e : ℕ → ℕ) : lacunaryGen c e 1 = 0 := by
  rw [lacunaryGen_def]; simp_rw [mul_one, ← Nat.cast_pow, triWave_natCast, mul_zero, tsum_zero]

/-- `Real.lacunaryGen c e` is nonnegative everywhere when `0 ≤ c k ≤ 1`. -/
theorem lacunaryGen_nonneg {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k ∧ c k ≤ 1) (e : ℕ → ℕ) (t : ℝ) :
    0 ≤ lacunaryGen c e t :=
  tsum_nonneg fun k ↦ lacTerm_nonneg hc e k t

private lemma abs_lacTerm_sub_head_sub_tail_le {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k ∧ c k ≤ 1)
    (e : ℕ → ℕ) (m : ℕ) (t₁ t₂ : ℝ) :
    |lacTerm c e m t₁ - lacTerm c e m t₂| -
      (∑ i ∈ Finset.range m, |lacTerm c e i t₁ - lacTerm c e i t₂|) -
      ((lacBase : ℝ)⁻¹) ^ (m + 2) ≤
      |lacunaryGen c e t₁ - lacunaryGen c e t₂| := by
  have hs1 := summable_lacTerm hc e t₁; have hs2 := summable_lacTerm hc e t₂
  let Δ : ℕ → ℝ := fun k ↦ lacTerm c e k t₁ - lacTerm c e k t₂
  have hdecomp : lacunaryGen c e t₁ - lacunaryGen c e t₂ =
      (∑ i ∈ Finset.range m, Δ i) + Δ m + ∑' j : ℕ, Δ (j + (m + 1)) := by
    rw [lacunaryGen_eq_tsum, lacunaryGen_eq_tsum, ← hs1.tsum_sub hs2,
      ← (hs1.sub hs2).sum_add_tsum_nat_add (m + 1), Finset.sum_range_succ]
  have htail : |∑' j : ℕ, Δ (j + (m + 1))| ≤ ((lacBase : ℝ)⁻¹) ^ (m + 2) := by
    have hb := abs_tsum_le_mul_lacBase_pred_inv (f := fun j ↦ Δ (j + (m + 1))) fun j ↦ by
      have h := abs_lacTerm_sub_le_half_pow hc e (j + (m + 1)) t₁ t₂
      rwa [(by omega : j + (m + 1) + 1 = (m + 1) + (j + 1)), pow_add, ← mul_assoc] at h
    have hpred : (1 / 2 : ℝ) * (lacBase - 1 : ℝ)⁻¹ ≤ (lacBase : ℝ)⁻¹ := by norm_num [lacBase]
    exact (by linarith : |∑' j : ℕ, Δ (j + (m + 1))| ≤
      ((lacBase : ℝ)⁻¹) ^ (m + 1) * ((1 / 2 : ℝ) * (lacBase - 1 : ℝ)⁻¹)).trans
      ((mul_le_mul_of_nonneg_left hpred (pow_nonneg lacBase_inv_nonneg _)).trans_eq
        (pow_succ _ _).symm)
  have heq : Δ m = (lacunaryGen c e t₁ - lacunaryGen c e t₂) -
      (∑ i ∈ Finset.range m, Δ i) - ∑' j : ℕ, Δ (j + (m + 1)) := by linarith [hdecomp]
  have hrev1 := abs_sub (lacunaryGen c e t₁ - lacunaryGen c e t₂ - ∑ i ∈ Finset.range m, Δ i)
    (∑' j : ℕ, Δ (j + (m + 1)))
  rw [← heq] at hrev1
  linarith [Finset.abs_sum_le_sum_abs Δ (Finset.range m),
    abs_sub (lacunaryGen c e t₁ - lacunaryGen c e t₂) (∑ i ∈ Finset.range m, Δ i)]

private lemma exists_pow_two_mul_bracket {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) :
    ∃ m : ℕ, ((lacBase : ℝ)⁻¹) ^ (2 * m + 2) ≤ d ∧ d < ((lacBase : ℝ)⁻¹) ^ (2 * m) := by
  classical
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (pow_nonneg lacBase_inv_nonneg 2) (by norm_num [lacBase] : ((lacBase : ℝ)⁻¹) ^ 2 < 1)
  have hex : ∃ N : ℕ, ((lacBase : ℝ)⁻¹) ^ (2 * N) ≤ d := by
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop'.mp hlim (Set.Iio d) (Iio_mem_nhds hd₀)
    exact ⟨N, by simpa [pow_mul] using (hN N le_rfl).le⟩
  set N := Nat.find hex
  have hN_spec : ((lacBase : ℝ)⁻¹) ^ (2 * N) ≤ d := Nat.find_spec hex
  have hN_pos : 1 ≤ N := by
    by_contra h0; rw [(by omega : N = 0)] at hN_spec; norm_num at hN_spec; linarith
  exact ⟨N - 1, by simpa [(by omega : 2 * (N - 1) + 2 = 2 * N)] using hN_spec,
    lt_of_not_ge (Nat.find_min hex (by omega))⟩

/-- Global `1/2`-Hölder bound for `Real.lacunaryGen c e` with explicit constant
`2 * (lacBase : ℝ) + 1`. -/
theorem abs_lacunaryGen_sub_le_rpow_half {c : ℕ → ℝ} {e : ℕ → ℕ}
    (hc : ∀ k, 0 ≤ c k ∧ c k ≤ 1) (he : ∀ k, e k = 2 * k + 1 ∨ e k = 2 * k + 2) (t₁ t₂ : ℝ) :
    |lacunaryGen c e t₁ - lacunaryGen c e t₂| ≤
      (2 * (lacBase : ℝ) + 1) * |t₁ - t₂| ^ (1 / 2 : ℝ) := by
  rcases eq_or_ne t₁ t₂ with rfl | hne
  · simp
  set d := |t₁ - t₂|
  have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hs1 := summable_lacTerm hc e t₁; have hs2 := summable_lacTerm hc e t₂
  have hdiff_eq : lacunaryGen c e t₁ - lacunaryGen c e t₂ =
      ∑' k : ℕ, (lacTerm c e k t₁ - lacTerm c e k t₂) := by
    rw [lacunaryGen_eq_tsum, lacunaryGen_eq_tsum, ← hs1.tsum_sub hs2]
  have he_up : ∀ i, e i ≤ 2 * i + 2 := fun i ↦ by rcases he i with h | h <;> omega
  rcases le_or_gt 1 d with hd_ge_one | hd_lt_one
  · rw [hdiff_eq]
    have hb := abs_tsum_le_mul_lacBase_pred_inv fun k ↦ abs_lacTerm_sub_le_half_pow hc e k t₁ t₂
    have hle1 : (1 / 2 : ℝ) * (lacBase - 1 : ℝ)⁻¹ ≤ 1 := by norm_num [lacBase]
    nlinarith [Real.one_le_rpow hd_ge_one (by norm_num : (0 : ℝ) ≤ 1 / 2), lacBase_pos]
  · obtain ⟨m, hm_low, hm_high⟩ := exists_pow_two_mul_bracket hd_pos hd_lt_one
    have h_sqrt_low : ((lacBase : ℝ)⁻¹) ^ (m + 1) ≤ d ^ (1 / 2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (pow_nonneg lacBase_inv_nonneg _) hm_low
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [(by omega : 2 * m + 2 = 2 * (m + 1)), rpow_half_lacBase_inv_two_mul] at h1
    have h_sqrt_high : d ^ (1 / 2 : ℝ) ≤ ((lacBase : ℝ)⁻¹) ^ m := by
      have h1 := Real.rpow_le_rpow hd_pos.le hm_high.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [rpow_half_lacBase_inv_two_mul] at h1
    have hd_le_mul : d ≤ ((lacBase : ℝ)⁻¹) ^ m * d ^ (1 / 2 : ℝ) := by
      have hd_sq : d ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ) = d := by
        rw [← Real.rpow_add hd_pos]; norm_num
      nlinarith [Real.rpow_nonneg hd_pos.le (1 / 2 : ℝ)]
    rw [hdiff_eq, ← (hs1.sub hs2).sum_add_tsum_nat_add (m + 1)]
    have hhead : |∑ k ∈ Finset.range (m + 1), (lacTerm c e k t₁ - lacTerm c e k t₂)| ≤
        2 * (lacBase : ℝ) * d ^ (1 / 2 : ℝ) := by
      refine (((Finset.abs_sum_le_sum_abs _ _).trans
        (sum_range_abs_lacTerm_sub_le hc he_up m t₁ t₂)).trans
        (mul_le_mul_of_nonneg_left hd_le_mul (by positivity))).trans_eq ?_
      rw [pow_succ (lacBase : ℝ) m,
        (by ring : 2 * ((lacBase : ℝ) ^ m * lacBase) * (((lacBase : ℝ)⁻¹) ^ m * d ^ (1 / 2 : ℝ)) =
          2 * lacBase * ((lacBase : ℝ) ^ m * ((lacBase : ℝ)⁻¹) ^ (m + 0)) * d ^ (1 / 2 : ℝ)),
        lacBase_pow_mul_inv_pow, pow_zero, mul_one]
    have htail : |∑' j : ℕ, (lacTerm c e (j + (m + 1)) t₁ - lacTerm c e (j + (m + 1)) t₂)| ≤
        d ^ (1 / 2 : ℝ) := by
      have hb := abs_tsum_le_mul_lacBase_pred_inv
        (f := fun j ↦ lacTerm c e (j + (m + 1)) t₁ - lacTerm c e (j + (m + 1)) t₂) fun j ↦ by
          have h := abs_lacTerm_sub_le_half_pow hc e (j + (m + 1)) t₁ t₂
          rwa [(by omega : j + (m + 1) + 1 = (m + 1) + (j + 1)), pow_add, ← mul_assoc] at h
      have hpred : (1 / 2 : ℝ) * (lacBase - 1 : ℝ)⁻¹ ≤ 1 := by norm_num [lacBase]
      nlinarith [pow_nonneg lacBase_inv_nonneg (m + 1)]
    linarith [abs_add_le (∑ k ∈ Finset.range (m + 1), (lacTerm c e k t₁ - lacTerm c e k t₂))
      (∑' j : ℕ, (lacTerm c e (j + (m + 1)) t₁ - lacTerm c e (j + (m + 1)) t₂))]

/-- `Real.lacunaryGen c e` satisfies `HolderWith (2 * lacBase + 1) (1 / 2)` on all of `ℝ`. -/
theorem holderWith_lacunaryGen {c : ℕ → ℝ} {e : ℕ → ℕ}
    (hc : ∀ k, 0 ≤ c k ∧ c k ≤ 1) (he : ∀ k, e k = 2 * k + 1 ∨ e k = 2 * k + 2) :
    HolderWith (2 * (lacBase : ℝ≥0) + 1) (1 / 2 : ℝ≥0) (lacunaryGen c e) := fun t₁ t₂ ↦ by
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
    (by push_cast; rfl : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ)),
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by
    simpa [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat] using
      abs_lacunaryGen_sub_le_rpow_half hc he t₁ t₂)

/-- Existential global `1/2`-Hölder continuity for `Real.lacunaryGen c e`. -/
theorem exists_holder_lacunaryGen {c : ℕ → ℝ} {e : ℕ → ℕ}
    (hc : ∀ k, 0 ≤ c k ∧ c k ≤ 1) (he : ∀ k, e k = 2 * k + 1 ∨ e k = 2 * k + 2) :
    ∃ L > 0, ∀ t₁ t₂ : ℝ,
      |lacunaryGen c e t₁ - lacunaryGen c e t₂| ≤ L * |t₁ - t₂| ^ (1 / 2 : ℝ) :=
  ⟨2 * (lacBase : ℝ) + 1, by linarith [lacBase_pos], abs_lacunaryGen_sub_le_rpow_half hc he⟩

/-- Falconer's uniform lower `1/2`-oscillation bound on `[0, 1]` for `Real.lacunaryGen c e` under
bounded coefficients, exponent parity, active exponent gap `e i + 2 ≤ e j`, and bounded skips. -/
theorem exists_lower_oscillation_lacunaryGen {c : ℕ → ℝ} {e : ℕ → ℕ}
    (hc : ∀ k, 0 ≤ c k ∧ c k ≤ 1) (he : ∀ k, e k = 2 * k + 1 ∨ e k = 2 * k + 2)
    (hgap : ∀ i j, i < j → c i ≠ 0 → c j ≠ 0 → e i + 2 ≤ e j)
    (hskip : ∀ k, c k = 1 ∨ c (k + 1) = 1) :
    ∃ c₀ > 0, ∃ δ₀ > 0, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ t₂ ∈ Set.Icc (0 : ℝ) 1,
        |t₁ - t₂| ≤ δ ∧ c₀ * δ ^ (1 / 2 : ℝ) ≤ |lacunaryGen c e t₁ - lacunaryGen c e t₂| := by
  refine ⟨(1 / 5 : ℝ) * ((lacBase : ℝ)⁻¹) ^ 3, mul_pos (by norm_num) (pow_pos lacBase_inv_pos 3),
    ((lacBase : ℝ)⁻¹) ^ 2, pow_pos lacBase_inv_pos 2, fun t₁ ht₁ δ hδ₀ hδ_top ↦ ?_⟩
  obtain ⟨k₀, hk₀_low, hk₀_high⟩ :=
    exists_pow_two_mul_bracket hδ₀ (hδ_top.trans (by norm_num [lacBase]))
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra h0; rw [(by omega : k₀ = 0)] at hk₀_low
    norm_num [lacBase] at hk₀_low hδ_top; linarith
  obtain ⟨m, hm_range, hcm⟩ : ∃ m : ℕ, (m = k₀ + 1 ∨ m = k₀ + 2) ∧ c m = 1 :=
    (hskip (k₀ + 1)).elim (fun h ↦ ⟨k₀ + 1, Or.inl rfl, h⟩) (fun h ↦ ⟨k₀ + 2, Or.inr rfl, h⟩)
  have hm_ge : k₀ + 1 ≤ m := by rcases hm_range with rfl | rfl <;> omega
  have hm_le : m ≤ k₀ + 2 := by rcases hm_range with rfl | rfl <;> omega
  have hem_low : 2 * m + 1 ≤ e m := by rcases he m with h | h <;> omega
  have ha_ge_two : (2 : ℝ) ≤ (lacBase : ℝ) ^ e m :=
    (by norm_num [lacBase] : (2 : ℝ) ≤ (lacBase : ℝ) ^ 1).trans
      (pow_le_pow_right₀ (by norm_num [lacBase]) (by omega))
  obtain ⟨t₂, ht₂, hdist, hosc⟩ := exists_mem_Icc_unit_scaled_oscillation ha_ge_two ht₁
  rw [← inv_pow] at hdist
  refine ⟨t₂, ht₂, hdist.trans
    ((pow_le_pow_of_le_one lacBase_inv_nonneg lacBase_inv_lt_one.le (by omega)).trans hk₀_low), ?_⟩
  have hΔm : (1 / 4 : ℝ) * ((lacBase : ℝ)⁻¹) ^ (m + 1) ≤ |lacTerm c e m t₁ - lacTerm c e m t₂| := by
    rw [(by simp only [lacTerm, hcm, one_mul]; ring : lacTerm c e m t₁ - lacTerm c e m t₂ =
      ((lacBase : ℝ)⁻¹) ^ (m + 1) *
        (triWave ((lacBase : ℝ) ^ e m * t₁) - triWave ((lacBase : ℝ) ^ e m * t₂))),
      abs_mul, abs_of_nonneg (pow_nonneg lacBase_inv_nonneg _), mul_comm (1 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left hosc (pow_nonneg lacBase_inv_nonneg _)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  have he_up : ∀ i, e i ≤ 2 * i + 2 := fun i ↦ by rcases he i with h | h <;> omega
  have hhead : ∑ i ∈ Finset.range (m' + 1), |lacTerm c e i t₁ - lacTerm c e i t₂| ≤
      3 * ((lacBase : ℝ)⁻¹) ^ (m' + 3) := by
    rw [Finset.sum_range_succ]
    have hp1 : ∑ i ∈ Finset.range m', |lacTerm c e i t₁ - lacTerm c e i t₂| ≤
        2 * ((lacBase : ℝ)⁻¹) ^ (m' + 3) := by
      rcases Nat.eq_zero_or_pos m' with rfl | hm'_pos
      · simp only [Finset.range_zero, Finset.sum_empty]
        exact mul_nonneg (by norm_num) (pow_nonneg lacBase_inv_nonneg _)
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm'_pos
        refine ((sum_range_abs_lacTerm_sub_le hc he_up r t₁ t₂).trans (mul_le_mul_of_nonneg_left
          (hdist.trans (pow_le_pow_of_le_one lacBase_inv_nonneg lacBase_inv_lt_one.le hem_low))
          (by positivity))).trans_eq ?_
        rw [mul_assoc, (by omega : 2 * (r + 1 + 1) + 1 = (r + 1) + (r + 1 + 3)),
          lacBase_pow_mul_inv_pow]
    have hp2 : |lacTerm c e m' t₁ - lacTerm c e m' t₂| ≤ ((lacBase : ℝ)⁻¹) ^ (m' + 3) := by
      rcases eq_or_ne (c m') 0 with hc0 | hc_ne
      · simp only [lacTerm, hc0, zero_mul, sub_self, abs_zero]
        exact pow_nonneg lacBase_inv_nonneg _
      · have hgm := hgap m' (m' + 1) (lt_add_one m') hc_ne (by linarith)
        refine ((abs_lacTerm_sub_le_lip hc e m' t₁ t₂).trans (mul_le_mul_of_nonneg_left
          (hdist.trans (pow_le_pow_of_le_one lacBase_inv_nonneg lacBase_inv_lt_one.le hgm))
          (by positivity))).trans_eq ?_
        rw [mul_assoc, lacBase_pow_mul_inv_pow, ← pow_add, (by omega : m' + 1 + 2 = m' + 3)]
    linarith
  have hrev := abs_lacTerm_sub_head_sub_tail_le hc e (m' + 1) t₁ t₂
  have hp_m3 : ((lacBase : ℝ)⁻¹) ^ (m' + 3) = (lacBase : ℝ)⁻¹ * ((lacBase : ℝ)⁻¹) ^ (m' + 2) := by
    rw [pow_succ]; ring
  have hfive : (1 / 5 : ℝ) ≤ 1 / 4 - 4 * (lacBase : ℝ)⁻¹ := by norm_num [lacBase]
  have hmain_pow : (1 / 5 : ℝ) * ((lacBase : ℝ)⁻¹) ^ (m' + 2) ≤
      |lacunaryGen c e t₁ - lacunaryGen c e t₂| := by
    nlinarith [pow_nonneg lacBase_inv_nonneg (m' + 2)]
  have hδ_sqrt : δ ^ (1 / 2 : ℝ) ≤ ((lacBase : ℝ)⁻¹) ^ k₀ := by
    have h1 := Real.rpow_le_rpow hδ₀.le hk₀_high.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [rpow_half_lacBase_inv_two_mul] at h1
  refine (mul_le_mul_of_nonneg_left hδ_sqrt (by positivity)).trans ?_
  rw [mul_assoc, ← pow_add]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one lacBase_inv_nonneg lacBase_inv_lt_one.le (by omega))
    (by norm_num)).trans hmain_pow

/-- Canonical base-`65536` lacunary `1/2`-Hölder triangle-wave series
`lacunaryGen (fun _ ↦ 1) (fun k ↦ 2 * k + 2)`. -/
@[expose] noncomputable def lacunaryHalfHolder : ℝ → ℝ :=
  lacunaryGen (fun _ ↦ 1) (fun k ↦ 2 * k + 2)

/-- Unfolding identity for `Real.lacunaryHalfHolder`. -/
theorem lacunaryHalfHolder_def :
    lacunaryHalfHolder = lacunaryGen (fun _ ↦ 1) (fun k ↦ 2 * k + 2) := rfl

/-- Pointwise series expansion of `Real.lacunaryHalfHolder`. -/
theorem lacunaryHalfHolder_apply (t : ℝ) :
    lacunaryHalfHolder t =
      ∑' k : ℕ, ((lacBase : ℝ)⁻¹) ^ (k + 1) * triWave ((lacBase : ℝ) ^ (2 * k + 2) * t) := by
  simp [lacunaryHalfHolder_def, lacunaryGen_def]

/-- `Real.lacunaryHalfHolder` is continuous on `ℝ`. -/
theorem continuous_lacunaryHalfHolder : Continuous lacunaryHalfHolder :=
  continuous_lacunaryGen (fun _ ↦ ⟨zero_le_one, le_rfl⟩) _

@[simp, grind =] theorem lacunaryHalfHolder_zero : lacunaryHalfHolder 0 = 0 := lacunaryGen_zero _ _
@[simp, grind =] theorem lacunaryHalfHolder_one : lacunaryHalfHolder 1 = 0 := lacunaryGen_one _ _

/-- `Real.lacunaryHalfHolder` satisfies `HolderWith (2 * lacBase + 1) (1 / 2)` on `ℝ`. -/
theorem holderWith_lacunaryHalfHolder :
    HolderWith (2 * (lacBase : ℝ≥0) + 1) (1 / 2 : ℝ≥0) lacunaryHalfHolder :=
  holderWith_lacunaryGen (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ ↦ Or.inr rfl)

/-- Global `1/2`-Hölder continuity of `Real.lacunaryHalfHolder`. -/
theorem exists_holder_lacunaryHalfHolder :
    ∃ L > 0, ∀ t₁ t₂ : ℝ,
      |lacunaryHalfHolder t₁ - lacunaryHalfHolder t₂| ≤ L * |t₁ - t₂| ^ (1 / 2 : ℝ) :=
  exists_holder_lacunaryGen (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ ↦ Or.inr rfl)

/-- Falconer's uniform lower `1/2`-oscillation bound on `[0, 1]` for `Real.lacunaryHalfHolder`. -/
theorem exists_lower_oscillation_lacunaryHalfHolder :
    ∃ c₀ > 0, ∃ δ₀ > 0, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ t₂ ∈ Set.Icc (0 : ℝ) 1,
        |t₁ - t₂| ≤ δ ∧ c₀ * δ ^ (1 / 2 : ℝ) ≤ |lacunaryHalfHolder t₁ - lacunaryHalfHolder t₂| :=
  exists_lower_oscillation_lacunaryGen (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ ↦ Or.inr rfl)
    (fun _ _ hij _ _ ↦ by omega) (fun _ ↦ Or.inl rfl)

private lemma half_lacBase_inv_le_lacunaryHalfHolder_at_inv_two_sq :
    (1 / 2 : ℝ) * (lacBase : ℝ)⁻¹ ≤ lacunaryHalfHolder (1 / (2 * (lacBase : ℝ) ^ 2)) := by
  let t₀ : ℝ := 1 / (2 * (lacBase : ℝ) ^ 2)
  have hle : (1 : ℝ) * ((lacBase : ℝ)⁻¹) ^ (0 + 1) *
      triWave ((lacBase : ℝ) ^ (2 * 0 + 2) * t₀) ≤ lacunaryHalfHolder t₀ := by
    rw [lacunaryHalfHolder_def, lacunaryGen_def]
    exact Summable.le_tsum
      (summable_lacunaryGen_term (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (fun k ↦ 2 * k + 2) t₀) 0
      fun k _ ↦ lacTerm_nonneg (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (fun j ↦ 2 * j + 2) k t₀
  have harg : (lacBase : ℝ) ^ (2 * 0 + 2) * t₀ = 1 / 2 := by
    simp only [t₀, mul_zero, zero_add]; have := lacBase_pos.ne'; field_simp
  rw [harg, triWave_half] at hle; linarith

/-- Strict positivity of `Real.lacunaryHalfHolder` at `1 / (2 * (lacBase : ℝ) ^ 2)`. -/
theorem lacunaryHalfHolder_pos_at_inv_two_mul_sq :
    0 < lacunaryHalfHolder (1 / (2 * (lacBase : ℝ) ^ 2)) :=
  lt_of_lt_of_le (mul_pos (by norm_num) lacBase_inv_pos)
    half_lacBase_inv_le_lacunaryHalfHolder_at_inv_two_sq

/-- `Real.lacunaryHalfHolder` differs on `[0, 1]` from the quadratic base profile
`t ↦ t * (1 - t)`. -/
theorem exists_mem_Icc_lacunaryHalfHolder_ne_mul_one_sub :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, lacunaryHalfHolder t ≠ t * (1 - t) := by
  let t₀ : ℝ := 1 / (2 * (lacBase : ℝ) ^ 2)
  refine ⟨t₀, ⟨by norm_num [t₀, lacBase], by norm_num [t₀, lacBase]⟩, ?_⟩
  have hquad : t₀ * (1 - t₀) < (1 / 2 : ℝ) * (lacBase : ℝ)⁻¹ := by norm_num [t₀, lacBase]
  exact ne_of_gt (hquad.trans_le half_lacBase_inv_le_lacunaryHalfHolder_at_inv_two_sq)

/-! ### 3. Alternating multiscale pair `(Real.altLacunaryOne, Real.altLacunaryTwo)` -/

/-- Rapidly growing multiscale block boundaries: `altBound 0 = 0` and
`altBound (m + 1) = (m + 3) * (altBound m + 6)`. -/
@[expose] def altBound : ℕ → ℕ
  | 0 => 0
  | m + 1 => (m + 3) * (altBound m + 6)

@[simp, grind =] theorem altBound_zero : altBound 0 = 0 := rfl
@[simp, grind =]
theorem altBound_succ (m : ℕ) : altBound (m + 1) = (m + 3) * (altBound m + 6) := rfl

/-- Consecutive multiscale block boundaries are separated by at least `6`. -/
theorem altBound_add_six_le_succ (m : ℕ) : altBound m + 6 ≤ altBound (m + 1) :=
  Nat.le_mul_of_pos_left _ (by omega)

/-- `Real.altBound` is strictly increasing. -/
theorem altBound_strictMono : StrictMono altBound :=
  strictMono_nat_of_lt_succ fun m ↦ by have := altBound_add_six_le_succ m; omega

private lemma six_mul_le_altBound (m : ℕ) : 6 * m ≤ altBound m := by
  induction m with | zero => simp | succ m _ => have := altBound_add_six_le_succ m; omega

/-- Unique multiscale block index `m` satisfying `altBound m ≤ k` and `k < altBound (m + 1)`. -/
def blockIndex (k : ℕ) : ℕ :=
  Nat.find (⟨k, by have := six_mul_le_altBound (k + 1); omega⟩ : ∃ m : ℕ, k < altBound (m + 1))

/-- Lower block boundary `altBound (blockIndex k) ≤ k`. -/
theorem altBound_blockIndex_le (k : ℕ) : altBound (blockIndex k) ≤ k := by
  unfold blockIndex
  set hex : ∃ m : ℕ, k < altBound (m + 1) := ⟨k, by have := six_mul_le_altBound (k + 1); omega⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hm0 | hmp
  · rw [hm0, altBound_zero]; exact Nat.zero_le k
  · obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' hmp
    rw [hm']; exact not_lt.mp (Nat.find_min hex (by omega))

/-- Upper block boundary `k < altBound (blockIndex k + 1)`. -/
theorem lt_altBound_blockIndex_succ (k : ℕ) : k < altBound (blockIndex k + 1) :=
  Nat.find_spec (⟨k, by have := six_mul_le_altBound (k + 1); omega⟩ : ∃ m : ℕ, k < altBound (m + 1))

@[simp]
theorem blockIndex_eq_iff {k m : ℕ} :
    blockIndex k = m ↔ altBound m ≤ k ∧ k < altBound (m + 1) := by
  refine ⟨fun h ↦ h ▸ ⟨altBound_blockIndex_le k, lt_altBound_blockIndex_succ k⟩, fun ⟨hl, hh⟩ ↦ ?_⟩
  have hm1 := altBound_strictMono.lt_iff_lt.mp ((altBound_blockIndex_le k).trans_lt hh)
  have hm2 := altBound_strictMono.lt_iff_lt.mp (hl.trans_lt (lt_altBound_blockIndex_succ k))
  omega

@[simp, grind =] theorem blockIndex_altBound (m : ℕ) : blockIndex (altBound m) = m :=
  blockIndex_eq_iff.mpr ⟨le_rfl, altBound_strictMono (lt_add_one m)⟩

private lemma blockIndex_mono : Monotone blockIndex := fun i j hij ↦ by
  have := altBound_strictMono.lt_iff_lt.mp
    ((altBound_blockIndex_le i).trans_lt (hij.trans_lt (lt_altBound_blockIndex_succ j)))
  omega

/-- Decidability of whether `k` is a positive multiscale block boundary `altBound m` (`1 ≤ m`). -/
instance instDecidableExistsPosAltBound (k : ℕ) :
    Decidable (∃ m : ℕ, 1 ≤ m ∧ k = altBound m) :=
  decidable_of_iff (1 ≤ blockIndex k ∧ k = altBound (blockIndex k))
    ⟨fun ⟨h1, hk⟩ ↦ ⟨blockIndex k, h1, hk⟩,
     fun ⟨m, hm1, hk⟩ ↦ by subst hk; rw [blockIndex_altBound]; exact ⟨hm1, rfl⟩⟩

/-- Coefficient sequence for `Real.altLacunaryTwo`, vanishing strictly at positive block boundaries
`altBound m` (`m ≥ 1`) and equal to `1` everywhere else. -/
@[expose] def altCoeffTwo (k : ℕ) : ℝ := if ∃ m : ℕ, 1 ≤ m ∧ k = altBound m then 0 else 1

/-- Unfolding identity for `Real.altCoeffTwo`. -/
theorem altCoeffTwo_def (k : ℕ) :
    altCoeffTwo k = if ∃ m : ℕ, 1 ≤ m ∧ k = altBound m then 0 else 1 := rfl

/-- Every value of `Real.altCoeffTwo` lies in `[0, 1]`. -/
theorem altCoeffTwo_bounds (k : ℕ) : 0 ≤ altCoeffTwo k ∧ altCoeffTwo k ≤ 1 := by
  rw [altCoeffTwo_def]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩

/-- Bounded-skip property for `Real.altCoeffTwo`: at least one of any two consecutive indices has
unit coefficient. -/
theorem altCoeffTwo_skip (k : ℕ) : altCoeffTwo k = 1 ∨ altCoeffTwo (k + 1) = 1 := by
  rw [altCoeffTwo_def, altCoeffTwo_def]; split_ifs with h1 h2
  · obtain ⟨m₁, _, rfl⟩ := h1; obtain ⟨m₂, _, hk2⟩ := h2
    have hm : m₁ + 1 ≤ m₂ := altBound_strictMono.lt_iff_lt.mp (by omega)
    have := (altBound_add_six_le_succ m₁).trans (altBound_strictMono.monotone hm); omega
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- Alternating exponent sequence for `Real.altLacunaryTwo`: `2 * k + 2` on even blocks and
`2 * k + 1` on odd blocks. -/
@[expose] def altExpTwo (k : ℕ) : ℕ := if Even (blockIndex k) then 2 * k + 2 else 2 * k + 1

/-- Unfolding identity for `Real.altExpTwo`. -/
theorem altExpTwo_def (k : ℕ) :
    altExpTwo k = if Even (blockIndex k) then 2 * k + 2 else 2 * k + 1 := rfl

/-- Every exponent `altExpTwo k` is either `2 * k + 1` or `2 * k + 2`. -/
theorem altExpTwo_choice (k : ℕ) : altExpTwo k = 2 * k + 1 ∨ altExpTwo k = 2 * k + 2 := by
  rw [altExpTwo_def]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- Active-gap condition for `(altCoeffTwo, altExpTwo)`: any indices `i < j` with `j` active
satisfy `altExpTwo i + 2 ≤ altExpTwo j`. -/
theorem altExpTwo_active_gap {i j : ℕ} (hij : i < j) (hcj : altCoeffTwo j ≠ 0) :
    altExpTwo i + 2 ≤ altExpTwo j := by
  rcases eq_or_ne (blockIndex i) (blockIndex j) with hsame | hdiff
  · rw [altExpTwo_def, altExpTwo_def, hsame]; split_ifs <;> omega
  · have hbi_lt : blockIndex i < blockIndex j := lt_of_le_of_ne (blockIndex_mono hij.le) hdiff
    set m := blockIndex i + 1
    have hi_lt : i < altBound m := lt_altBound_blockIndex_succ i
    have hm_le_j : altBound m ≤ j :=
      (altBound_strictMono.monotone hbi_lt).trans (altBound_blockIndex_le j)
    have hnot : j ≠ altBound m := fun hjeq ↦ by
      have hex : ∃ m' : ℕ, 1 ≤ m' ∧ j = altBound m' := ⟨m, by omega, hjeq⟩
      rw [altCoeffTwo_def] at hcj; split_ifs at hcj; exact hcj rfl
    have hei_up : altExpTwo i ≤ 2 * i + 2 := by rcases altExpTwo_choice i with h | h <;> omega
    have hej_low : 2 * j + 1 ≤ altExpTwo j := by rcases altExpTwo_choice j with h | h <;> omega
    omega

/-- First component of the alternating multiscale lacunary pair (`Real.lacunaryHalfHolder`). -/
@[expose] noncomputable def altLacunaryOne : ℝ → ℝ := lacunaryHalfHolder

/-- Unfolding identity for `Real.altLacunaryOne`. -/
theorem altLacunaryOne_def : altLacunaryOne = lacunaryHalfHolder := rfl

/-- `Real.altLacunaryOne` is continuous on `ℝ`. -/
theorem continuous_altLacunaryOne : Continuous altLacunaryOne := continuous_lacunaryHalfHolder

@[simp, grind =] theorem altLacunaryOne_zero : altLacunaryOne 0 = 0 := lacunaryHalfHolder_zero
@[simp, grind =] theorem altLacunaryOne_one : altLacunaryOne 1 = 0 := lacunaryHalfHolder_one

/-- `Real.altLacunaryOne` satisfies `HolderWith (2 * lacBase + 1) (1 / 2)` on `ℝ`. -/
theorem holderWith_altLacunaryOne :
    HolderWith (2 * (lacBase : ℝ≥0) + 1) (1 / 2 : ℝ≥0) altLacunaryOne :=
  holderWith_lacunaryHalfHolder

/-- Global `1/2`-Hölder continuity of `Real.altLacunaryOne`. -/
theorem exists_holder_altLacunaryOne :
    ∃ L > 0, ∀ t₁ t₂ : ℝ,
      |altLacunaryOne t₁ - altLacunaryOne t₂| ≤ L * |t₁ - t₂| ^ (1 / 2 : ℝ) :=
  exists_holder_lacunaryHalfHolder

/-- Falconer's uniform lower `1/2`-oscillation bound on `[0, 1]` for `Real.altLacunaryOne`. -/
theorem exists_lower_oscillation_altLacunaryOne :
    ∃ c₀ > 0, ∃ δ₀ > 0, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ t₂ ∈ Set.Icc (0 : ℝ) 1,
        |t₁ - t₂| ≤ δ ∧ c₀ * δ ^ (1 / 2 : ℝ) ≤ |altLacunaryOne t₁ - altLacunaryOne t₂| :=
  exists_lower_oscillation_lacunaryHalfHolder

/-- Second component of the alternating multiscale lacunary pair (`lacunaryGen altCoeffTwo
altExpTwo`). -/
@[expose] noncomputable def altLacunaryTwo : ℝ → ℝ := lacunaryGen altCoeffTwo altExpTwo

/-- Unfolding identity for `Real.altLacunaryTwo`. -/
theorem altLacunaryTwo_def : altLacunaryTwo = lacunaryGen altCoeffTwo altExpTwo := rfl

/-- `Real.altLacunaryTwo` is continuous on `ℝ`. -/
theorem continuous_altLacunaryTwo : Continuous altLacunaryTwo :=
  continuous_lacunaryGen altCoeffTwo_bounds altExpTwo

@[simp, grind =] theorem altLacunaryTwo_zero : altLacunaryTwo 0 = 0 := lacunaryGen_zero _ _
@[simp, grind =] theorem altLacunaryTwo_one : altLacunaryTwo 1 = 0 := lacunaryGen_one _ _

/-- `Real.altLacunaryTwo` satisfies `HolderWith (2 * lacBase + 1) (1 / 2)` on `ℝ`. -/
theorem holderWith_altLacunaryTwo :
    HolderWith (2 * (lacBase : ℝ≥0) + 1) (1 / 2 : ℝ≥0) altLacunaryTwo :=
  holderWith_lacunaryGen altCoeffTwo_bounds altExpTwo_choice

/-- Global `1/2`-Hölder continuity of `Real.altLacunaryTwo`. -/
theorem exists_holder_altLacunaryTwo :
    ∃ L > 0, ∀ t₁ t₂ : ℝ,
      |altLacunaryTwo t₁ - altLacunaryTwo t₂| ≤ L * |t₁ - t₂| ^ (1 / 2 : ℝ) :=
  exists_holder_lacunaryGen altCoeffTwo_bounds altExpTwo_choice

/-- Falconer's uniform lower `1/2`-oscillation bound on `[0, 1]` for `Real.altLacunaryTwo`. -/
theorem exists_lower_oscillation_altLacunaryTwo :
    ∃ c₀ > 0, ∃ δ₀ > 0, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ t₂ ∈ Set.Icc (0 : ℝ) 1,
        |t₁ - t₂| ≤ δ ∧ c₀ * δ ^ (1 / 2 : ℝ) ≤ |altLacunaryTwo t₁ - altLacunaryTwo t₂| :=
  exists_lower_oscillation_lacunaryGen altCoeffTwo_bounds altExpTwo_choice
    (fun _ _ hij _ hcj ↦ altExpTwo_active_gap hij hcj) altCoeffTwo_skip

/-! #### Coherent block approximation on even blocks -/

private lemma exists_coherent_block_approx_of_even {m N₀ N₁ : ℕ} (hm : Even m)
    (hN₀ : N₀ = altBound m) (hN₁ : N₁ = altBound (m + 1)) :
    ∃ g_low r_high : ℝ → ℝ,
      Continuous g_low ∧ Continuous r_high ∧
      LipschitzWith (4 * (lacBase : ℝ≥0) ^ (N₀ + 1)) g_low ∧
      (∀ t₁ t₂ : ℝ, |g_low t₁ - g_low t₂| ≤ 4 * (lacBase : ℝ) ^ (N₀ + 1) * |t₁ - t₂|) ∧
      (∀ t : ℝ, ‖r_high t‖ ≤ ((lacBase : ℝ)⁻¹) ^ N₁) ∧
      (∀ t : ℝ, altLacunaryOne t - altLacunaryTwo t = g_low t + r_high t) := by
  have hc1 : ∀ j : ℕ, 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 := fun _ ↦ ⟨zero_le_one, le_rfl⟩
  let d : ℕ → ℝ → ℝ := fun k t ↦
    lacTerm (fun _ ↦ 1) (fun j ↦ 2 * j + 2) k t - lacTerm altCoeffTwo altExpTwo k t
  let g_low : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range (N₀ + 1), d k t
  let r_high : ℝ → ℝ := fun t ↦ ∑' j : ℕ, d (j + N₁) t
  have hnorm_d : ∀ k t, ‖d k t‖ ≤ ((lacBase : ℝ)⁻¹) ^ (k + 1) := fun k t ↦ by
    have hp := pow_nonneg lacBase_inv_nonneg (k + 1)
    rw [Real.norm_eq_abs, abs_le]; dsimp only [d]
    exact ⟨by linarith [lacTerm_nonneg hc1 (fun j ↦ 2 * j + 2) k t,
        lacTerm_le_half_pow altCoeffTwo_bounds altExpTwo k t],
      by linarith [lacTerm_le_half_pow hc1 (fun j ↦ 2 * j + 2) k t,
        lacTerm_nonneg altCoeffTwo_bounds altExpTwo k t]⟩
  have hcont_r : Continuous r_high := by
    refine continuous_tsum (fun _ ↦ ?_)
      (summable_lacBase_inv_succ.mul_left (((lacBase : ℝ)⁻¹) ^ N₁)) fun j t ↦ ?_
    · have hc_t : ∀ (c : ℕ → ℝ) (e : ℕ → ℕ) (k : ℕ), Continuous (lacTerm c e k) := fun _ _ _ ↦
        continuous_const.mul (continuous_triWave.comp (continuous_const.mul continuous_id))
      exact (hc_t _ _ _).sub (hc_t _ _ _)
    · simpa [(by omega : j + N₁ + 1 = N₁ + (j + 1)), pow_add] using hnorm_d (j + N₁) t
  have he2_up : ∀ i, altExpTwo i ≤ 2 * i + 2 := fun i ↦ by
    rcases altExpTwo_choice i with h | h <;> omega
  have hlip_real : ∀ t₁ t₂ : ℝ,
      |g_low t₁ - g_low t₂| ≤ 4 * (lacBase : ℝ) ^ (N₀ + 1) * |t₁ - t₂| := fun t₁ t₂ ↦ by
    rw [show g_low t₁ - g_low t₂ = ∑ k ∈ Finset.range (N₀ + 1), (d k t₁ - d k t₂) by
      simp only [g_low, ← Finset.sum_sub_distrib]]
    have h1 := sum_range_abs_lacTerm_sub_le hc1 (e := fun j ↦ 2 * j + 2) (fun _ ↦ le_rfl) N₀ t₁ t₂
    have h2 := sum_range_abs_lacTerm_sub_le altCoeffTwo_bounds he2_up N₀ t₁ t₂
    have hsum_split : ∑ k ∈ Finset.range (N₀ + 1), |d k t₁ - d k t₂| ≤
        (∑ k ∈ Finset.range (N₀ + 1), |lacTerm (fun _ ↦ 1) (fun j ↦ 2 * j + 2) k t₁ -
          lacTerm (fun _ ↦ 1) (fun j ↦ 2 * j + 2) k t₂|) +
        (∑ k ∈ Finset.range (N₀ + 1), |lacTerm altCoeffTwo altExpTwo k t₁ -
          lacTerm altCoeffTwo altExpTwo k t₂|) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ (abs_sub _ _).trans_eq' (by simp only [d]; ring_nf)
    linarith [Finset.abs_sum_le_sum_abs (fun k ↦ d k t₁ - d k t₂) (Finset.range (N₀ + 1))]
  have hlip_nn : LipschitzWith (4 * (lacBase : ℝ≥0) ^ (N₀ + 1)) g_low :=
    LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq]; push_cast; exact hlip_real t₁ t₂
  have hr_bound : ∀ t : ℝ, ‖r_high t‖ ≤ ((lacBase : ℝ)⁻¹) ^ N₁ := fun t ↦ by
    rw [Real.norm_eq_abs]
    have hb := abs_tsum_le_mul_lacBase_pred_inv (f := fun j ↦ d (j + N₁) t) fun j ↦ by
      have h := hnorm_d (j + N₁) t
      rwa [Real.norm_eq_abs, (by omega : j + N₁ + 1 = N₁ + (j + 1)), pow_add] at h
    nlinarith [pow_nonneg lacBase_inv_nonneg N₁, show (lacBase - 1 : ℝ)⁻¹ ≤ 1 by norm_num [lacBase]]
  have hsplit : ∀ t : ℝ, altLacunaryOne t - altLacunaryTwo t = g_low t + r_high t := fun t ↦ by
    have hs1 := summable_lacTerm hc1 (fun j ↦ 2 * j + 2) t
    have hs2 := summable_lacTerm altCoeffTwo_bounds altExpTwo t
    rw [altLacunaryOne_def, lacunaryHalfHolder_def, altLacunaryTwo_def,
      lacunaryGen_eq_tsum, lacunaryGen_eq_tsum, ← hs1.tsum_sub hs2,
      ← (hs1.sub hs2).sum_add_tsum_nat_add N₁]
    congr 1
    have hsub : Finset.range (N₀ + 1) ⊆ Finset.range N₁ := fun x hx ↦ Finset.mem_range.mpr
      (by have := Finset.mem_range.mp hx; have := altBound_add_six_le_succ m; omega)
    refine (Finset.sum_subset hsub fun k hk_N₁ hk_not ↦ ?_).symm
    have hk_low : N₀ < k := by simp only [Finset.mem_range, not_lt] at hk_not; omega
    have hbi : blockIndex k = m :=
      blockIndex_eq_iff.mpr ⟨hN₀ ▸ hk_low.le, hN₁ ▸ Finset.mem_range.mp hk_N₁⟩
    have hc2 : altCoeffTwo k = 1 := by
      rw [altCoeffTwo_def]; split_ifs with hex
      · obtain ⟨m', _, hkm'⟩ := hex
        have hm'_eq : m' = m := by rw [hkm', blockIndex_altBound] at hbi; exact hbi
        rw [hkm', hm'_eq, ← hN₀] at hk_low; omega
      · rfl
    have he2 : altExpTwo k = 2 * k + 2 := by rw [altExpTwo_def, hbi]; split_ifs; rfl
    simp [lacTerm, hc2, he2]
  exact ⟨g_low, r_high, hlip_nn.continuous, hcont_r, hlip_nn, hlip_real, hr_bound, hsplit⟩

/-- Coherent block approximation on the even block `m = 2 * (r + 1)` with boundaries
`N₀ = altBound (2 * (r + 1))` and `N₁ = altBound (2 * (r + 1) + 1)`. -/
theorem exists_coherent_block_approx (r : ℕ) :
    ∃ g_low r_high : ℝ → ℝ,
      Continuous g_low ∧ Continuous r_high ∧
      LipschitzWith (4 * (lacBase : ℝ≥0) ^ (altBound (2 * (r + 1)) + 1)) g_low ∧
      (∀ t₁ t₂ : ℝ, |g_low t₁ - g_low t₂| ≤
        4 * (lacBase : ℝ) ^ (altBound (2 * (r + 1)) + 1) * |t₁ - t₂|) ∧
      (∀ t : ℝ, ‖r_high t‖ ≤ ((lacBase : ℝ)⁻¹) ^ altBound (2 * (r + 1) + 1)) ∧
      (∀ t : ℝ, altLacunaryOne t - altLacunaryTwo t = g_low t + r_high t) :=
  exists_coherent_block_approx_of_even ⟨r + 1, by omega⟩ rfl rfl

/-! #### Independent block separation on odd blocks -/

/-- Intermediate scale parameter `K = 2 * (altBound (2 * r + 1) + 2)` inside the odd multiscale
block `m = 2 * r + 1`. -/
@[expose] def altSepScale (r : ℕ) : ℕ := 2 * (altBound (2 * r + 1) + 2)

/-- Unfolding identity for `Real.altSepScale`. -/
theorem altSepScale_def (r : ℕ) : altSepScale r = 2 * (altBound (2 * r + 1) + 2) := rfl

/-- Lower block containment `altBound (2 * r + 1) < altSepScale r`. -/
theorem altBound_odd_lt_altSepScale (r : ℕ) : altBound (2 * r + 1) < altSepScale r := by
  rw [altSepScale_def]; omega

/-- Upper block containment `2 * altSepScale r < altBound (2 * r + 2)`. -/
theorem two_mul_altSepScale_lt_altBound_succ (r : ℕ) :
    2 * altSepScale r < altBound (2 * r + 2) := by
  rw [altSepScale_def, (by omega : 2 * r + 2 = (2 * r + 1) + 1), altBound_succ (2 * r + 1)]
  have := Nat.mul_le_mul_right (altBound (2 * r + 1) + 6) (by omega : 4 ≤ 2 * r + 1 + 3); omega

private abbrev sepParamType (K : ℕ) : Type :=
  (Fin (2 * K) → Fin 32768) × (Fin K → Fin 4096) × (Fin K → Fin 4096)

private def sepDigit (K : ℕ) (x : sepParamType K) (n : ℕ) : ℕ :=
  if h1 : 1 ≤ n ∧ n ≤ 2 * K then 2 * (x.1 ⟨n - 1, by omega⟩).val
  else if h2 : 2 * K + 2 ≤ n ∧ n ≤ 4 * K + 1 then
    let j : Fin K := ⟨(n - (2 * K + 2)) / 2, by omega⟩
    if n % 2 = 0 then 8 * (x.2.2 j).val else 8 * (x.2.1 j).val
  else 0

private lemma sepDigit_zero (K : ℕ) (x : sepParamType K) : sepDigit K x 0 = 0 := by simp [sepDigit]
private lemma sepDigit_gap (K : ℕ) (x : sepParamType K) : sepDigit K x (2 * K + 1) = 0 := by
  unfold sepDigit; split_ifs <;> omega

private lemma sepDigit_prefix {K : ℕ} (x : sepParamType K) (i : Fin (2 * K)) :
    sepDigit K x (i.val + 1) = 2 * (x.1 i).val := by
  have := i.isLt; unfold sepDigit; split_ifs with h1; · congr 2
  all_goals omega

private lemma sepDigit_even {K : ℕ} (x : sepParamType K) (j : Fin K) :
    sepDigit K x (2 * (K + j.val) + 2) = 8 * (x.2.2 j).val := by
  have := j.isLt; unfold sepDigit; split_ifs with h1 h2 hmod
  · omega
  · exact congrArg (fun z ↦ 8 * (x.2.2 z).val) (Fin.ext (by dsimp only; omega))
  all_goals omega

private lemma sepDigit_odd {K : ℕ} (x : sepParamType K) (j : Fin K) :
    sepDigit K x (2 * (K + j.val) + 3) = 8 * (x.2.1 j).val := by
  have := j.isLt; unfold sepDigit; split_ifs with h1 h2 hmod
  · omega
  · omega
  · exact congrArg (fun z ↦ 8 * (x.2.1 z).val) (Fin.ext (by dsimp only; omega))
  · omega

private lemma sepDigit_le_pred (K : ℕ) (x : sepParamType K) (n : ℕ) :
    sepDigit K x n ≤ lacBase - 1 := by
  simp only [sepDigit, lacBase]; split_ifs with h1 h2 hmod
  · have := (x.1 ⟨n - 1, by omega⟩).isLt; omega
  · have := (x.2.2 ⟨(n - (2 * K + 2)) / 2, by omega⟩).isLt; omega
  · have := (x.2.1 ⟨(n - (2 * K + 2)) / 2, by omega⟩).isLt; omega
  · omega

private lemma sepDigit_inner_le {K : ℕ} (x : sepParamType K) {n : ℕ} (hn : 2 * K + 1 ≤ n) :
    sepDigit K x n ≤ 32760 := by
  simp only [sepDigit]; split_ifs with h1 h2 hmod
  · omega
  · have := (x.2.2 ⟨(n - (2 * K + 2)) / 2, by omega⟩).isLt; omega
  · have := (x.2.1 ⟨(n - (2 * K + 2)) / 2, by omega⟩).isLt; omega
  · omega

private lemma nat_abs_sub_ge (d : ℕ) {a b : ℕ} (h : d ≤ a - b ∧ b ≤ a ∨ d ≤ b - a ∧ a ≤ b) :
    (d : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases h with ⟨hd, hle⟩ | ⟨hd, hle⟩
  · have hc : (d : ℝ) ≤ (a : ℝ) - (b : ℝ) := by exact_mod_cast hd
    rwa [abs_of_nonneg (by linarith [Nat.cast_le (α := ℝ).mpr hle])]
  · have hc : (d : ℝ) ≤ (b : ℝ) - (a : ℝ) := by exact_mod_cast hd
    rwa [abs_sub_comm, abs_of_nonneg (by linarith [Nat.cast_le (α := ℝ).mpr hle])]

private lemma sepDigit_diff_ge_two {K : ℕ} {x y : sepParamType K} {n : ℕ}
    (hne : sepDigit K x n ≠ sepDigit K y n) :
    (2 : ℝ) ≤ |(sepDigit K x n : ℝ) - (sepDigit K y n : ℝ)| := by
  have hx : sepDigit K x n % 2 = 0 := by simp only [sepDigit]; split_ifs <;> omega
  have hy : sepDigit K y n % 2 = 0 := by simp only [sepDigit]; split_ifs <;> omega
  simpa using nat_abs_sub_ge 2 (a := sepDigit K x n) (b := sepDigit K y n) (by omega)

private lemma sepDigit_inner_diff_ge_eight {K : ℕ} {x y : sepParamType K} {n : ℕ}
    (hn : 2 * K + 2 ≤ n) (hne : sepDigit K x n ≠ sepDigit K y n) :
    (8 : ℝ) ≤ |(sepDigit K x n : ℝ) - (sepDigit K y n : ℝ)| := by
  have hx : sepDigit K x n % 8 = 0 := by simp only [sepDigit]; split_ifs <;> omega
  have hy : sepDigit K y n % 8 = 0 := by simp only [sepDigit]; split_ifs <;> omega
  simpa using nat_abs_sub_ge 8 (a := sepDigit K x n) (b := sepDigit K y n) (by omega)

private lemma eq_of_sepDigit_eq {K : ℕ} {x y : sepParamType K}
    (h : ∀ n ∈ Finset.range (4 * K + 2), sepDigit K x n = sepDigit K y n) : x = y := by
  rcases x with ⟨px, ux, vx⟩; rcases y with ⟨py, uy, vy⟩
  have hp : px = py := funext fun i ↦ Fin.ext <| by
    have hi := h (i.val + 1) (Finset.mem_range.mpr (by omega))
    rw [sepDigit_prefix (px, ux, vx) i, sepDigit_prefix (py, uy, vy) i] at hi
    dsimp only at hi; omega
  have hu : ux = uy := funext fun j ↦ Fin.ext <| by
    have hj := h (2 * (K + j.val) + 3) (Finset.mem_range.mpr (by omega))
    rw [sepDigit_odd (px, ux, vx) j, sepDigit_odd (py, uy, vy) j] at hj; dsimp only at hj; omega
  have hv : vx = vy := funext fun j ↦ Fin.ext <| by
    have hj := h (2 * (K + j.val) + 2) (Finset.mem_range.mpr (by omega))
    rw [sepDigit_even (px, ux, vx) j, sepDigit_even (py, uy, vy) j] at hj; dsimp only at hj; omega
  subst hp hu hv; rfl

private noncomputable def sepEval (K : ℕ) (x : sepParamType K) : ℝ :=
  ∑ n ∈ Finset.range (4 * K + 2), (sepDigit K x n : ℝ) * ((lacBase : ℝ)⁻¹) ^ n

private lemma sum_Ico_lacBase_inv_eq (s d : ℕ) :
    (lacBase - 1 : ℝ) * (∑ n ∈ Finset.Ico (s + 1) (s + d + 1), ((lacBase : ℝ)⁻¹) ^ n) =
      ((lacBase : ℝ)⁻¹) ^ s - ((lacBase : ℝ)⁻¹) ^ (s + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [(by omega : s + (d + 1) + 1 = (s + d + 1) + 1), Finset.sum_Ico_succ_top (by omega),
      mul_add, ih, (by omega : s + d + 1 = (s + d) + 1), (by omega : s + (d + 1) = (s + d) + 1),
      pow_succ ((lacBase : ℝ)⁻¹) (s + d)]
    have h1 : (lacBase - 1 : ℝ) * (lacBase : ℝ)⁻¹ = 1 - (lacBase : ℝ)⁻¹ := by norm_num [lacBase]
    nlinarith [pow_nonneg lacBase_inv_nonneg (s + d)]

private lemma sum_Ico_lacBase_inv_mul_pred_lt (s N : ℕ) :
    (lacBase - 1 : ℝ) * (∑ n ∈ Finset.Ico (s + 1) (N + 1), ((lacBase : ℝ)⁻¹) ^ n) <
      ((lacBase : ℝ)⁻¹) ^ s := by
  rcases lt_or_ge N s with hlt | hge
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero]; exact pow_pos lacBase_inv_pos s
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [sum_Ico_lacBase_inv_eq s d]; linarith [pow_pos lacBase_inv_pos (s + d)]

private lemma abs_sum_Ico_lacBase_inv_le (a : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) (s N : ℕ)
    (ha : ∀ n ∈ Finset.Ico (s + 1) (N + 1), |a n| ≤ M) :
    |∑ n ∈ Finset.Ico (s + 1) (N + 1), a n * ((lacBase : ℝ)⁻¹) ^ n| ≤
      (M / (lacBase - 1 : ℝ)) * ((lacBase : ℝ)⁻¹) ^ s := by
  have hB1 : (0 : ℝ) < (lacBase - 1 : ℝ) := by norm_num [lacBase]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun n ↦ M * ((lacBase : ℝ)⁻¹) ^ n) fun n hn ↦ ?_)).trans ?_
  · rw [abs_mul, abs_of_nonneg (pow_nonneg lacBase_inv_nonneg n)]
    exact mul_le_mul_of_nonneg_right (ha n hn) (pow_nonneg lacBase_inv_nonneg n)
  · rw [← Finset.mul_sum, div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((le_inv_mul_iff₀ hB1).mpr (sum_Ico_lacBase_inv_mul_pred_lt s N).le) hM

private lemma sum_Ico_digit_lacBase_inv_lt (K : ℕ) (x : sepParamType K) (s : ℕ) :
    (∑ n ∈ Finset.Ico (s + 1) (4 * K + 2), (sepDigit K x n : ℝ) * ((lacBase : ℝ)⁻¹) ^ n) <
      ((lacBase : ℝ)⁻¹) ^ s := by
  refine lt_of_le_of_lt ?_ (sum_Ico_lacBase_inv_mul_pred_lt s (4 * K + 1))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right ?_ (pow_nonneg lacBase_inv_nonneg n)
  have : 1 ≤ lacBase := by norm_num [lacBase]
  exact_mod_cast sepDigit_le_pred K x n

private lemma sepEval_mem_Icc (K : ℕ) (x : sepParamType K) : sepEval K x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun n _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg lacBase_inv_nonneg n), ?_⟩
  have hsplit : Finset.range (4 * K + 2) = insert 0 (Finset.Ico 1 (4 * K + 2)) := by
    ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [sepEval, hsplit, Finset.sum_insert (by simp), sepDigit_zero, Nat.cast_zero, zero_mul,
    zero_add]
  exact (sum_Ico_digit_lacBase_inv_lt K x 0).le.trans (by simp)

private lemma exists_first_sepDigit_diff {K : ℕ} {x y : sepParamType K} (hxy : x ≠ y) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ 4 * K + 1 ∧
      (∀ n < s, sepDigit K x n = sepDigit K y n) ∧ sepDigit K x s ≠ sepDigit K y s := by
  classical
  have hex : ∃ s : ℕ, s ≤ 4 * K + 1 ∧ sepDigit K x s ≠ sepDigit K y s := by
    by_contra hall; push Not at hall
    exact hxy (eq_of_sepDigit_eq fun n hn ↦ hall n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
  set s := Nat.find hex
  have hspec : s ≤ 4 * K + 1 ∧ sepDigit K x s ≠ sepDigit K y s := Nat.find_spec hex
  have hs_pos : 1 ≤ s := by
    by_contra h0; exact hspec.2 (by rw [(by omega : s = 0), sepDigit_zero, sepDigit_zero])
  refine ⟨s, hs_pos, hspec.1, fun n hn ↦ ?_, hspec.2⟩
  have hnot := Nat.find_min hex hn; push Not at hnot; exact hnot (hn.le.trans hspec.1)

private lemma sepEval_sub_eq_sum_Ico {K : ℕ} {x y : sepParamType K} {s : ℕ}
    (hs_le : s ≤ 4 * K + 2) (heq : ∀ n < s, sepDigit K x n = sepDigit K y n) :
    sepEval K x - sepEval K y =
      ∑ n ∈ Finset.Ico s (4 * K + 2),
        ((sepDigit K x n : ℝ) - (sepDigit K y n : ℝ)) * ((lacBase : ℝ)⁻¹) ^ n := by
  rw [(by simp only [sepEval, ← Finset.sum_sub_distrib, sub_mul] :
      sepEval K x - sepEval K y = ∑ n ∈ Finset.range (4 * K + 2),
        ((sepDigit K x n : ℝ) - (sepDigit K y n : ℝ)) * ((lacBase : ℝ)⁻¹) ^ n),
    ← Finset.sum_range_add_sum_Ico _ hs_le,
    Finset.sum_eq_zero (fun n hn ↦ by rw [heq n (Finset.mem_range.mp hn), sub_self, zero_mul]),
    zero_add]

private lemma pow_le_abs_sepEval_sub_of_first_diff {K : ℕ} {x y : sepParamType K} {s : ℕ}
    (hs_le : s ≤ 4 * K + 1) (heq : ∀ n < s, sepDigit K x n = sepDigit K y n)
    (hne : sepDigit K x s ≠ sepDigit K y s) :
    ((lacBase : ℝ)⁻¹) ^ s ≤ |sepEval K x - sepEval K y| := by
  rw [sepEval_sub_eq_sum_Ico (by omega) heq, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have hlead : 2 * ((lacBase : ℝ)⁻¹) ^ s ≤
      |((sepDigit K x s : ℝ) - (sepDigit K y s : ℝ)) * ((lacBase : ℝ)⁻¹) ^ s| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg lacBase_inv_nonneg s)]
    exact mul_le_mul_of_nonneg_right (sepDigit_diff_ge_two hne) (pow_nonneg lacBase_inv_nonneg s)
  have htail : |∑ n ∈ Finset.Ico (s + 1) (4 * K + 2),
      ((sepDigit K x n : ℝ) - (sepDigit K y n : ℝ)) * ((lacBase : ℝ)⁻¹) ^ n| ≤
      ((lacBase : ℝ)⁻¹) ^ s := by
    have hb := abs_sum_Ico_lacBase_inv_le (fun n ↦ (sepDigit K x n : ℝ) - (sepDigit K y n : ℝ))
      (by norm_num [lacBase] : (0 : ℝ) ≤ lacBase - 1) s (4 * K + 1) fun n _ ↦ by
        have : 1 ≤ lacBase := by norm_num [lacBase]
        have hxr : (sepDigit K x n : ℝ) ≤ (lacBase - 1 : ℝ) := by
          exact_mod_cast sepDigit_le_pred K x n
        have hyr : (sepDigit K y n : ℝ) ≤ (lacBase - 1 : ℝ) := by
          exact_mod_cast sepDigit_le_pred K y n
        exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (sepDigit K x n)],
          by linarith [Nat.cast_nonneg (α := ℝ) (sepDigit K y n)]⟩
    simpa [(by norm_num [lacBase] : (lacBase - 1 : ℝ) / (lacBase - 1 : ℝ) = 1)] using hb
  have hrev := abs_sub_abs_le_abs_sub
    (((sepDigit K x s : ℝ) - (sepDigit K y s : ℝ)) * ((lacBase : ℝ)⁻¹) ^ s)
    (-(∑ n ∈ Finset.Ico (s + 1) (4 * K + 2),
      ((sepDigit K x n : ℝ) - (sepDigit K y n : ℝ)) * ((lacBase : ℝ)⁻¹) ^ n))
  simp only [abs_neg, sub_neg_eq_add] at hrev; linarith

private lemma sepEval_injective (K : ℕ) : Function.Injective (sepEval K) := fun x y hxy_eq ↦ by
  by_contra hne
  obtain ⟨s, _, hs_le, heq, hs_ne⟩ := exists_first_sepDigit_diff hne
  have hle := pow_le_abs_sepEval_sub_of_first_diff hs_le heq hs_ne
  rw [hxy_eq, sub_self, abs_zero] at hle; linarith [pow_pos lacBase_inv_pos s]

private lemma abs_sepEval_sub_le_half_pow_pred {K : ℕ} {x y : sepParamType K} {s : ℕ}
    (hs_inner : 2 * K + 2 ≤ s) (hs_le : s ≤ 4 * K + 1)
    (heq : ∀ n < s, sepDigit K x n = sepDigit K y n) :
    |sepEval K x - sepEval K y| ≤ (1 / 2 : ℝ) * ((lacBase : ℝ)⁻¹) ^ (s - 1) := by
  rw [sepEval_sub_eq_sum_Ico (by omega) heq, (by omega : s = (s - 1) + 1)]
  refine (abs_sum_Ico_lacBase_inv_le (fun n ↦ (sepDigit K x n : ℝ) - (sepDigit K y n : ℝ))
    (by norm_num : (0 : ℝ) ≤ 32760) (s - 1) (4 * K + 1) fun n hn ↦ ?_).trans
    (mul_le_mul_of_nonneg_right (by norm_num [lacBase]) (pow_nonneg lacBase_inv_nonneg _))
  have hn_ge : 2 * K + 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
  have hxr : (sepDigit K x n : ℝ) ≤ 32760 := by exact_mod_cast sepDigit_inner_le x hn_ge
  have hyr : (sepDigit K y n : ℝ) ≤ 32760 := by exact_mod_cast sepDigit_inner_le y hn_ge
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (sepDigit K x n)],
    by linarith [Nat.cast_nonneg (α := ℝ) (sepDigit K y n)]⟩

private lemma triWave_pow_mul_sepEval_inner {K : ℕ} (x : sepParamType K) {s : ℕ}
    (hs_inner : 2 * K + 2 ≤ s) (hs_le : s ≤ 4 * K + 1) :
    ∃ η : ℝ, 0 ≤ η ∧ η < (lacBase : ℝ)⁻¹ ∧
      triWave ((lacBase : ℝ) ^ (s - 1) * sepEval K x) =
        (sepDigit K x s : ℝ) * (lacBase : ℝ)⁻¹ + η := by
  let M : ℕ := ∑ n ∈ Finset.range s, sepDigit K x n * lacBase ^ (s - 1 - n)
  let η : ℝ := (lacBase : ℝ) ^ (s - 1) *
    ∑ n ∈ Finset.Ico (s + 1) (4 * K + 2), (sepDigit K x n : ℝ) * ((lacBase : ℝ)⁻¹) ^ n
  have hBs : (lacBase : ℝ) ^ (s - 1) * ((lacBase : ℝ)⁻¹) ^ s = (lacBase : ℝ)⁻¹ := by
    have h := lacBase_pow_mul_inv_pow (s - 1) 1
    rwa [(by omega : s - 1 + 1 = s), pow_one] at h
  have hη₀ : 0 ≤ η := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg lacBase_inv_nonneg _))
  have hη₁ : η < (lacBase : ℝ)⁻¹ :=
    (mul_lt_mul_of_pos_left (sum_Ico_digit_lacBase_inv_lt K x s)
      (pow_pos lacBase_pos _)).trans_eq hBs
  refine ⟨η, hη₀, hη₁, ?_⟩
  have hexpand : (lacBase : ℝ) ^ (s - 1) * sepEval K x =
      ((sepDigit K x s : ℝ) * (lacBase : ℝ)⁻¹ + η) + (M : ℝ) := by
    rw [sepEval, ← Finset.sum_range_add_sum_Ico _ (by omega : s ≤ 4 * K + 2),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : s < 4 * K + 2), mul_add, mul_add]
    have hM_eq : (lacBase : ℝ) ^ (s - 1) *
        (∑ n ∈ Finset.range s, (sepDigit K x n : ℝ) * ((lacBase : ℝ)⁻¹) ^ n) = (M : ℝ) := by
      rw [Finset.mul_sum]; simp only [M, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_lt := Finset.mem_range.mp hn
      rw [mul_left_comm _ (sepDigit K x n : ℝ), ← lacBase_inv_pow_mul_pow n (s - 1 - n),
        (by omega : n + (s - 1 - n) = s - 1)]; ring
    have hs_term : (lacBase : ℝ) ^ (s - 1) * ((sepDigit K x s : ℝ) * ((lacBase : ℝ)⁻¹) ^ s) =
        (sepDigit K x s : ℝ) * (lacBase : ℝ)⁻¹ := by rw [mul_left_comm, hBs]
    rw [hM_eq, hs_term]; ring
  rw [hexpand, triWave_add_natCast]
  apply triWave_eq_self_of_mem_Icc
  have hd_le : (sepDigit K x s : ℝ) ≤ 32760 := by exact_mod_cast sepDigit_inner_le x (by omega)
  have hmul := mul_le_mul_of_nonneg_right hd_le lacBase_inv_nonneg
  have hhalf : (32760 : ℝ) * (lacBase : ℝ)⁻¹ + (lacBase : ℝ)⁻¹ ≤ 1 / 2 := by norm_num [lacBase]
  exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (sepDigit K x s)) lacBase_inv_nonneg],
    by linarith⟩

private lemma seven_mul_inv_le_abs_triWave_sub_inner {K : ℕ} {x y : sepParamType K} {s : ℕ}
    (hs_inner : 2 * K + 2 ≤ s) (hs_le : s ≤ 4 * K + 1)
    (hne : sepDigit K x s ≠ sepDigit K y s) :
    7 * (lacBase : ℝ)⁻¹ ≤
      |triWave ((lacBase : ℝ) ^ (s - 1) * sepEval K x) -
        triWave ((lacBase : ℝ) ^ (s - 1) * sepEval K y)| := by
  obtain ⟨ηx, hηx₀, hηx₁, hx_eq⟩ := triWave_pow_mul_sepEval_inner x hs_inner hs_le
  obtain ⟨ηy, hηy₀, hηy₁, hy_eq⟩ := triWave_pow_mul_sepEval_inner y hs_inner hs_le
  rw [hx_eq, hy_eq, (by ring : ((sepDigit K x s : ℝ) * (lacBase : ℝ)⁻¹ + ηx) -
    ((sepDigit K y s : ℝ) * (lacBase : ℝ)⁻¹ + ηy) =
    ((sepDigit K x s : ℝ) - (sepDigit K y s : ℝ)) * (lacBase : ℝ)⁻¹ + (ηx - ηy))]
  have hlead : 8 * (lacBase : ℝ)⁻¹ ≤
      |((sepDigit K x s : ℝ) - (sepDigit K y s : ℝ)) * (lacBase : ℝ)⁻¹| := by
    rw [abs_mul, abs_of_nonneg lacBase_inv_nonneg]
    exact mul_le_mul_of_nonneg_right (sepDigit_inner_diff_ge_eight hs_inner hne) lacBase_inv_nonneg
  have htail : |ηx - ηy| ≤ (lacBase : ℝ)⁻¹ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrev := abs_sub_abs_le_abs_sub
    (((sepDigit K x s : ℝ) - (sepDigit K y s : ℝ)) * (lacBase : ℝ)⁻¹) (-(ηx - ηy))
  simp only [abs_neg, sub_neg_eq_add] at hrev; linarith

private lemma lacunaryGen_sep_at_index {c : ℕ → ℝ} {e : ℕ → ℕ}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) {k : ℕ} (hck : c k = 1) {t t' : ℝ}
    (hosc : 7 * (lacBase : ℝ)⁻¹ ≤ |triWave ((lacBase : ℝ) ^ e k * t) -
      triWave ((lacBase : ℝ) ^ e k * t')|)
    (hhead : ∑ i ∈ Finset.range k, |lacTerm c e i t - lacTerm c e i t'| ≤
      (3 / 2 : ℝ) * ((lacBase : ℝ)⁻¹) ^ (k + 2)) :
    4 * ((lacBase : ℝ)⁻¹) ^ (k + 2) ≤ |lacunaryGen c e t - lacunaryGen c e t'| := by
  have hΔk : 7 * ((lacBase : ℝ)⁻¹) ^ (k + 2) ≤ |lacTerm c e k t - lacTerm c e k t'| := by
    rw [(by simp only [lacTerm, hck, one_mul]; ring : lacTerm c e k t - lacTerm c e k t' =
      ((lacBase : ℝ)⁻¹) ^ (k + 1) *
        (triWave ((lacBase : ℝ) ^ e k * t) - triWave ((lacBase : ℝ) ^ e k * t'))),
      abs_mul, abs_of_nonneg (pow_nonneg lacBase_inv_nonneg _),
      pow_succ ((lacBase : ℝ)⁻¹) (k + 1)]
    nlinarith [pow_nonneg lacBase_inv_nonneg (k + 1)]
  linarith [abs_lacTerm_sub_head_sub_tail_le hc e k t t', pow_nonneg lacBase_inv_nonneg (k + 2)]

private lemma odd_block_exp_and_coeff {r i : ℕ} (hlow : altBound (2 * r + 1) ≤ i)
    (hhigh : i < altBound (2 * r + 1 + 1)) :
    altExpTwo i = 2 * i + 1 ∧ (altBound (2 * r + 1) < i → altCoeffTwo i = 1) := by
  have hbi : blockIndex i = 2 * r + 1 := blockIndex_eq_iff.mpr ⟨hlow, hhigh⟩
  refine ⟨?_, fun hlt ↦ ?_⟩
  · rw [altExpTwo_def, hbi]; split_ifs with hev
    · rcases hev with ⟨_, hm⟩; omega
    · rfl
  · rw [altCoeffTwo_def]; split_ifs with hex
    · obtain ⟨m', _, him'⟩ := hex
      have hm'_eq : m' = 2 * r + 1 := by rw [him', blockIndex_altBound] at hbi; exact hbi
      rw [him', hm'_eq] at hlt; exact absurd hlt (lt_irrefl _)
    · rfl

private lemma altSep_even_inner {r K : ℕ} (hK : K = altSepScale r) {x y : sepParamType K} {q : ℕ}
    (hs_inner : 2 * K + 2 ≤ 2 * q) (hs_le : 2 * q ≤ 4 * K + 1)
    (heq : ∀ n < 2 * q, sepDigit K x n = sepDigit K y n)
    (hs_ne : sepDigit K x (2 * q) ≠ sepDigit K y (2 * q)) :
    4 * ((lacBase : ℝ)⁻¹) ^ (2 * K + 1) ≤
      |altLacunaryTwo (sepEval K x) - altLacunaryTwo (sepEval K y)| := by
  let k := q - 1
  have hk_ge : K ≤ k := by omega
  have hk_lt : k < 2 * K := by omega
  have hs_pred : 2 * q - 1 = 2 * k + 1 := by omega
  set N₀ := altBound (2 * r + 1)
  have hN₀_pos : 1 ≤ N₀ := by have := six_mul_le_altBound (2 * r + 1); omega
  have hN₀_lt_K : N₀ < K := hK ▸ altBound_odd_lt_altSepScale r
  have h2K_lt_N₁ : 2 * K < altBound (2 * r + 1 + 1) := by
    simpa [hK] using two_mul_altSepScale_lt_altBound_succ r
  obtain ⟨hek, hck_fn⟩ :=
    odd_block_exp_and_coeff (hN₀_lt_K.trans_le hk_ge).le (hk_lt.trans h2K_lt_N₁)
  have hosc : 7 * (lacBase : ℝ)⁻¹ ≤
      |triWave ((lacBase : ℝ) ^ altExpTwo k * sepEval K x) -
        triWave ((lacBase : ℝ) ^ altExpTwo k * sepEval K y)| := by
    rw [hek, ← hs_pred]; exact seven_mul_inv_le_abs_triWave_sub_inner hs_inner hs_le hs_ne
  have hdist : |sepEval K x - sepEval K y| ≤ (1 / 2 : ℝ) * ((lacBase : ℝ)⁻¹) ^ (2 * k + 1) := by
    rw [← hs_pred]; exact abs_sepEval_sub_le_half_pow_pred hs_inner hs_le heq
  have hhead : ∑ i ∈ Finset.range k,
      |lacTerm altCoeffTwo altExpTwo i (sepEval K x) -
        lacTerm altCoeffTwo altExpTwo i (sepEval K y)| ≤
      (3 / 2 : ℝ) * ((lacBase : ℝ)⁻¹) ^ (k + 2) := by
    rw [← Finset.sum_range_add_sum_Ico _ (hN₀_lt_K.trans_le hk_ge).le]
    obtain ⟨n₀, hn₀⟩ := Nat.exists_eq_add_of_le' hN₀_pos
    have he2_up : ∀ i, altExpTwo i ≤ 2 * i + 2 := fun i ↦ by
      rcases altExpTwo_choice i with h | h <;> omega
    have hlow_part : ∑ i ∈ Finset.range N₀,
        |lacTerm altCoeffTwo altExpTwo i (sepEval K x) -
          lacTerm altCoeffTwo altExpTwo i (sepEval K y)| ≤
        (lacBase : ℝ) ^ (k - 1) * |sepEval K x - sepEval K y| := by
      have hb1 : ∑ i ∈ Finset.range N₀,
          |lacTerm altCoeffTwo altExpTwo i (sepEval K x) -
            lacTerm altCoeffTwo altExpTwo i (sepEval K y)| ≤
          2 * (lacBase : ℝ) ^ N₀ * |sepEval K x - sepEval K y| := by
        rw [hn₀]; exact sum_range_abs_lacTerm_sub_le altCoeffTwo_bounds he2_up n₀ _ _
      have hb2 : 2 * (lacBase : ℝ) ^ N₀ ≤ (lacBase : ℝ) ^ (k - 1) := by
        have hstep : 2 * (lacBase : ℝ) ^ N₀ ≤ (lacBase : ℝ) ^ (N₀ + 1) := by
          rw [pow_succ]; nlinarith [show (2 : ℝ) ≤ lacBase by norm_num [lacBase],
            show (0 : ℝ) ≤ (lacBase : ℝ) ^ N₀ by positivity]
        exact hstep.trans (pow_le_pow_right₀ (by norm_num [lacBase])
          (by have := altSepScale_def r; omega))
      exact hb1.trans (mul_le_mul_of_nonneg_right hb2 (abs_nonneg _))
    have hmid_part : ∑ i ∈ Finset.Ico N₀ k,
        |lacTerm altCoeffTwo altExpTwo i (sepEval K x) -
          lacTerm altCoeffTwo altExpTwo i (sepEval K y)| ≤
        2 * (lacBase : ℝ) ^ (k - 1) * |sepEval K x - sepEval K y| := by
      obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
      refine (Finset.sum_le_sum
        (g := fun i ↦ (lacBase : ℝ) ^ i * |sepEval K x - sepEval K y|) fun i hi ↦ ?_).trans ?_
      · obtain ⟨hi_low, hi_lt⟩ := Finset.mem_Ico.mp hi
        have hei := (odd_block_exp_and_coeff hi_low (hi_lt.trans (hk_lt.trans h2K_lt_N₁))).1
        exact (abs_lacTerm_sub_le_lip altCoeffTwo_bounds altExpTwo i _ _).trans_eq
          (by rw [hei, (by omega : 2 * i + 1 = (i + 1) + i), lacBase_inv_pow_mul_pow])
      · refine (Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
          (fun _ _ _ ↦ by positivity)).trans ?_
        rw [← Finset.sum_mul, hk', Nat.add_sub_cancel]
        exact mul_le_mul_of_nonneg_right (sum_range_lacBase_pow_succ k') (abs_nonneg _)
    refine ((by linarith : _ ≤ 3 * (lacBase : ℝ) ^ (k - 1) * |sepEval K x - sepEval K y|).trans
      (mul_le_mul_of_nonneg_left hdist (by positivity))).trans_eq ?_
    rw [(by omega : 2 * k + 1 = (k - 1) + (k + 2)),
      (by ring : 3 * (lacBase : ℝ) ^ (k - 1) *
          ((1 / 2 : ℝ) * ((lacBase : ℝ)⁻¹) ^ ((k - 1) + (k + 2))) =
        (3 / 2 : ℝ) * ((lacBase : ℝ) ^ (k - 1) * ((lacBase : ℝ)⁻¹) ^ ((k - 1) + (k + 2)))),
      lacBase_pow_mul_inv_pow]
  have hsep := lacunaryGen_sep_at_index altCoeffTwo_bounds (hck_fn (hN₀_lt_K.trans_le hk_ge))
    hosc hhead
  rw [← altLacunaryTwo_def] at hsep
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one lacBase_inv_nonneg lacBase_inv_lt_one.le (by omega))
    (by norm_num)).trans hsep

private lemma altSep_odd_inner {r K : ℕ} (hK : K = altSepScale r) {x y : sepParamType K} {q : ℕ}
    (hs_inner : 2 * K + 2 ≤ 2 * q + 1) (hs_le : 2 * q + 1 ≤ 4 * K + 1)
    (heq : ∀ n < 2 * q + 1, sepDigit K x n = sepDigit K y n)
    (hs_ne : sepDigit K x (2 * q + 1) ≠ sepDigit K y (2 * q + 1)) :
    4 * ((lacBase : ℝ)⁻¹) ^ (2 * K + 1) ≤
      |altLacunaryOne (sepEval K x) - altLacunaryOne (sepEval K y)| := by
  let k := q - 1
  have hk_ge : K ≤ k := by omega
  have hk_lt : k < 2 * K := by omega
  have hs_pred : 2 * q + 1 - 1 = 2 * k + 2 := by omega
  have hK_pos : 1 ≤ K := by rw [hK, altSepScale_def]; omega
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' (hK_pos.trans hk_ge)
  have hosc : 7 * (lacBase : ℝ)⁻¹ ≤
      |triWave ((lacBase : ℝ) ^ (2 * k + 2) * sepEval K x) -
        triWave ((lacBase : ℝ) ^ (2 * k + 2) * sepEval K y)| := by
    rw [← hs_pred]; exact seven_mul_inv_le_abs_triWave_sub_inner hs_inner hs_le hs_ne
  have hdist : |sepEval K x - sepEval K y| ≤ (1 / 2 : ℝ) * ((lacBase : ℝ)⁻¹) ^ (2 * k + 2) := by
    rw [← hs_pred]; exact abs_sepEval_sub_le_half_pow_pred hs_inner hs_le heq
  have hhead : ∑ i ∈ Finset.range k,
      |lacTerm (fun _ ↦ 1) (fun j ↦ 2 * j + 2) i (sepEval K x) -
        lacTerm (fun _ ↦ 1) (fun j ↦ 2 * j + 2) i (sepEval K y)| ≤
      (3 / 2 : ℝ) * ((lacBase : ℝ)⁻¹) ^ (k + 2) := by
    have hb1 : ∑ i ∈ Finset.range k,
        |lacTerm (fun _ ↦ 1) (fun j ↦ 2 * j + 2) i (sepEval K x) -
          lacTerm (fun _ ↦ 1) (fun j ↦ 2 * j + 2) i (sepEval K y)| ≤
        2 * (lacBase : ℝ) ^ k * |sepEval K x - sepEval K y| := by
      rw [hk']
      exact sum_range_abs_lacTerm_sub_le (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ ↦ le_rfl) k' _ _
    have hb2 : 2 * (lacBase : ℝ) ^ k * ((1 / 2 : ℝ) * ((lacBase : ℝ)⁻¹) ^ (2 * k + 2)) =
        ((lacBase : ℝ)⁻¹) ^ (k + 2) := by
      rw [(by omega : 2 * k + 2 = k + (k + 2)),
        (by ring : 2 * (lacBase : ℝ) ^ k * ((1 / 2 : ℝ) * ((lacBase : ℝ)⁻¹) ^ (k + (k + 2))) =
          (lacBase : ℝ) ^ k * ((lacBase : ℝ)⁻¹) ^ (k + (k + 2))),
        lacBase_pow_mul_inv_pow]
    exact (hb1.trans (mul_le_mul_of_nonneg_left hdist (by positivity))).trans
      (by linarith [pow_nonneg lacBase_inv_nonneg (k + 2)])
  have hsep := lacunaryGen_sep_at_index (c := fun _ ↦ 1) (e := fun j ↦ 2 * j + 2)
    (fun _ ↦ ⟨zero_le_one, le_rfl⟩) rfl hosc hhead
  rw [← lacunaryHalfHolder_def, ← altLacunaryOne_def] at hsep
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one lacBase_inv_nonneg lacBase_inv_lt_one.le (by omega)) (by norm_num)).trans
    hsep

private lemma sep_card_eq_pow_two (M : ℕ) :
    32768 ^ (2 * M) * 4096 ^ M * 4096 ^ M = 2 ^ (54 * M) := by
  rw [(by norm_num : (32768 : ℕ) = 2 ^ 15), (by norm_num : (4096 : ℕ) = 2 ^ 12),
    ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
  congr 1; omega

/-- Independent odd-block separation lemma for `(altLacunaryOne, altLacunaryTwo)`: at odd block
`m = 2 * r + 1` and scale `K = altSepScale r = 2 * (altBound (2 * r + 1) + 2)`, there exists a
finite subset `S ⊆ [0, 1]` of cardinality `32768 ^ (2 * K) * 4096 ^ K * 4096 ^ K = 2 ^ (54 * K)`
whose distinct points are pairwise separated by at least `(1 / 16384) * ((lacBase : ℝ)⁻¹) ^ (2 * K)`
in `ℓ^∞` on `(t, altLacunaryOne t, altLacunaryTwo t)`. -/
theorem exists_independent_block_sep (r : ℕ) :
    ∃ S : Finset ℝ,
      (∀ t ∈ S, t ∈ Set.Icc (0 : ℝ) 1) ∧
      S.card = 32768 ^ (2 * altSepScale r) * 4096 ^ altSepScale r * 4096 ^ altSepScale r ∧
      S.card = 2 ^ (54 * altSepScale r) ∧
      ∀ t ∈ S, ∀ t' ∈ S, t ≠ t' →
        (1 / 16384 : ℝ) * ((lacBase : ℝ)⁻¹) ^ (2 * altSepScale r) ≤
          max |t - t'| (max |altLacunaryOne t - altLacunaryOne t'|
            |altLacunaryTwo t - altLacunaryTwo t'|) := by
  let K := altSepScale r
  let S : Finset ℝ := Finset.univ.image (sepEval K)
  have hcard_mul : S.card = 32768 ^ (2 * K) * 4096 ^ K * 4096 ^ K := by
    rw [Finset.card_image_of_injective _ (sepEval_injective K), Finset.card_univ]
    simp only [sepParamType, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_assoc]
  refine ⟨S, fun t ht ↦ ?_, hcard_mul, hcard_mul.trans (sep_card_eq_pow_two K),
    fun t ht t' ht' hne ↦ ?_⟩
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht; exact sepEval_mem_Icc K x
  · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht'
    obtain ⟨s, _, hs_le, heq, hs_ne⟩ :=
      exists_first_sepDigit_diff (fun h ↦ hne (congrArg (sepEval K) h))
    rcases le_or_gt s (2 * K) with hs_pre | hs_post
    · exact ((mul_le_of_le_one_left (pow_nonneg lacBase_inv_nonneg _) (by norm_num)).trans <|
        (pow_le_pow_of_le_one lacBase_inv_nonneg lacBase_inv_lt_one.le hs_pre).trans
          (pow_le_abs_sepEval_sub_of_first_diff hs_le heq hs_ne)).trans (le_max_left _ _)
    · have hs_ne_gap : s ≠ 2 * K + 1 := fun hg ↦ hs_ne (by rw [hg, sepDigit_gap, sepDigit_gap])
      have hs_inner : 2 * K + 2 ≤ s := by omega
      rw [show (1 / 16384 : ℝ) * ((lacBase : ℝ)⁻¹) ^ (2 * K) =
          4 * ((lacBase : ℝ)⁻¹) ^ (2 * K + 1) by
        rw [pow_succ, (by norm_num [lacBase] : (1 / 16384 : ℝ) = 4 * (lacBase : ℝ)⁻¹)]; ring]
      rcases Nat.even_or_odd' s with ⟨q, rfl | rfl⟩
      · exact (altSep_even_inner rfl hs_inner hs_le heq hs_ne).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      · exact (altSep_odd_inner rfl hs_inner hs_le heq hs_ne).trans
          ((le_max_left _ _).trans (le_max_right _ _))

end Real

end Papers.arxiv_2204_03622
