module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Dmitriev, "Feynman Checkers with
   Absorption", arXiv:2204.07861 (v1), https://arxiv.org/abs/2204.07861. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_07861.CatalanRecurrence
public import Papers.arxiv_2204_07861.CatalanSeries
public import Papers.arxiv_2204_07861.PathBijections

/-!
# Total Absorption Probabilities at `x₀ ∈ {0, -1, 3}`

This module combines the Catalan return-amplitude formulas (`CatalanRecurrence`), the Wallis
evaluation of the squared Catalan series (`CatalanSeries`), and the path-bijection identities
(`PathBijections`) to prove the infinite-series total absorption probabilities for one-dimensional
Feynman checkers:
* Ambainis et al.'s total return probability `∑_{t=1}^∞ P(0, t bypass 0) = 2 / π`;
* the shifted-line identities `∑_{t=1}^∞ P(-1, t bypass -1) = 4 / π - 1` and
  `∑_{t=1}^∞ P(3, t bypass 3) = 2 ∑_{t=1}^∞ P(-1, t bypass -1) = 8 / π - 2`.

## Main declarations

* `Papers.arxiv_2204_07861.hasSum_bypassProb_zero_nat_succ`,
  `Papers.arxiv_2204_07861.summable_bypassProb_zero_nat_succ`,
  `Papers.arxiv_2204_07861.tsum_bypassProb_zero_nat_succ`,
  `Papers.arxiv_2204_07861.tsum_bypassProb_zero_int`: total absorption probability `2 / π` at
  the origin `x₀ = 0`.
* `Papers.arxiv_2204_07861.hasSum_bypassProb_neg_one_nat_succ`,
  `Papers.arxiv_2204_07861.tsum_bypassProb_neg_one_nat_succ`: total absorption probability
  `4 / π - 1` at `x₀ = -1`.
* `Papers.arxiv_2204_07861.hasSum_bypassProb_three_nat_succ`,
  `Papers.arxiv_2204_07861.tsum_bypassProb_three_nat_succ`: total absorption probability
  `8 / π - 2` at `x₀ = 3`.
* `Papers.arxiv_2204_07861.main_return_absorption_prob_eq`,
  `Papers.arxiv_2204_07861.main_return_absorption_prob_int_eq`,
  `Papers.arxiv_2204_07861.main_return_absorption_prob_hasSum`: the paper's main double
  equality `∑_{t=1}^∞ P(3, t bypass 3) = 2 ∑_{t=1}^∞ P(-1, t bypass -1) = 8 / π - 2`.
* `Papers.arxiv_2204_07861.ambainis_theorem`: full combined statement of Theorem
  (piecewise formula for `a(0, t bypass 0)` together with `∑_{t=1}^∞ P(0, t bypass 0) = 2 / π`).

## Source correspondence

* `article.tex` (`arXiv:2204.07861v1`),  second
  part (L157, L362) and  (L176–179, proof at L292–293).

## Formalization notes

None (see `Papers/arxiv_2204_07861/README.md` and `Papers/arxiv_2204_07861/Errata.lean` for a
proof-step index bound note in ).
-/

public section

namespace Papers.arxiv_2204_07861

/-! ### Total absorption probability at `x₀ = 0` (Theorem 1 part 2) -/

/-- Exact `HasSum` evaluation `∑_{n=0}^∞ P(0, n + 1 bypass 0) = 2 / π`. -/
theorem hasSum_bypassProb_zero_nat_succ :
    HasSum (fun n : ℕ ↦ bypassProb 0 ((n : ℤ) + 1) 0) (2 / Real.pi) := by
  refine hasSum_two_div_pi_of_catalan_support ?_ ?_ ?_
  · simpa using bypassProb_zero_two
  · intro k
    have hk_cast : ((4 * k + 3 : ℕ) : ℤ) + 1 = 4 * (k : ℤ) + 4 := by
      push_cast
      ring
    rw [hk_cast]
    exact bypassProb_zero_four_mul_add_four k
  · intro n hn1 hn4
    refine bypassProb_zero_eq_zero_of_ne ((n : ℤ) + 1) (by omega) (by omega) ?_
    rintro ⟨k, hk⟩
    have hk_nonneg : 0 ≤ k := by omega
    exact hn4 k.toNat (by omega)

/-- Summability of `n ↦ P(0, n + 1 bypass 0)`. -/
theorem summable_bypassProb_zero_nat_succ :
    Summable (fun n : ℕ ↦ bypassProb 0 ((n : ℤ) + 1) 0) :=
  hasSum_bypassProb_zero_nat_succ.summable

/-- Total return absorption probability `∑_{n=0}^∞ P(0, n + 1 bypass 0) = 2 / π`. -/
theorem tsum_bypassProb_zero_nat_succ :
    (∑' n : ℕ, bypassProb 0 ((n : ℤ) + 1) 0) = 2 / Real.pi :=
  hasSum_bypassProb_zero_nat_succ.tsum_eq

/-- Total return absorption probability indexed over `t : ℕ` (`P(0, 0 bypass 0) = 0`). -/
theorem hasSum_bypassProb_zero_nat :
    HasSum (fun t : ℕ ↦ bypassProb 0 (t : ℤ) 0) (2 / Real.pi) :=
  (hasSum_bypassProb_nat_iff 0 0 (2 / Real.pi)).mpr hasSum_bypassProb_zero_nat_succ

/-- `tsum` form over `t : ℕ`: `∑_{t=0}^∞ P(0, t bypass 0) = 2 / π`. -/
theorem tsum_bypassProb_zero_nat :
    (∑' t : ℕ, bypassProb 0 (t : ℤ) 0) = 2 / Real.pi :=
  hasSum_bypassProb_zero_nat.tsum_eq

/-- Total return absorption probability indexed over `t : ℤ`. -/
theorem hasSum_bypassProb_zero_int :
    HasSum (fun t : ℤ ↦ bypassProb 0 t 0) (2 / Real.pi) :=
  (hasSum_bypassProb_int_iff 0 0 (2 / Real.pi)).mpr hasSum_bypassProb_zero_nat_succ

/-- `tsum` form over `t : ℤ`: `∑_{t ∈ ℤ} P(0, t bypass 0) = 2 / π`. -/
theorem tsum_bypassProb_zero_int :
    (∑' t : ℤ, bypassProb 0 t 0) = 2 / Real.pi :=
  hasSum_bypassProb_zero_int.tsum_eq

/-! ### Total absorption probability at `x₀ = -1` -/

private theorem bypassProb_neg_one_eq_two_mul (t : ℤ) (ht : 2 < t) :
    bypassProb (-1) t (-1) = 2 * bypassProb 0 (t + 1) 0 := by
  rw [bypassProb_def, bypassAmplitude_neg_one t ht, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
    Real.sq_sqrt zero_le_two, bypassProb_def]

/-- Exact `HasSum` evaluation `∑_{n=0}^∞ P(-1, n + 1 bypass -1) = 4 / π - 1`. -/
theorem hasSum_bypassProb_neg_one_nat_succ :
    HasSum (fun n : ℕ ↦ bypassProb (-1) ((n : ℤ) + 1) (-1)) (4 / Real.pi - 1) := by
  rw [← hasSum_bypassProb_neg_one_shift_two_iff]
  have hshift :
      HasSum (fun n : ℕ ↦ bypassProb 0 ((n : ℤ) + 4) 0) (2 / Real.pi - 1 / 2) :=
    (hasSum_bypassProb_zero_shift_three_iff (2 / Real.pi)).mpr hasSum_bypassProb_zero_nat_succ
  have hscaled :
      HasSum (fun n : ℕ ↦ 2 * bypassProb 0 ((n : ℤ) + 4) 0) (4 / Real.pi - 1) := by
    have h := hshift.mul_left 2
    have hval : 2 * (2 / Real.pi - 1 / 2) = 4 / Real.pi - 1 := by ring
    rwa [hval] at h
  refine hscaled.congr_fun fun n ↦ ?_
  have hterm := bypassProb_neg_one_eq_two_mul ((n : ℤ) + 3) (by omega)
  have hadd : ((n : ℤ) + 3) + 1 = (n : ℤ) + 4 := by omega
  rw [hadd] at hterm
  exact hterm

/-- Summability of `n ↦ P(-1, n + 1 bypass -1)`. -/
theorem summable_bypassProb_neg_one_nat_succ :
    Summable (fun n : ℕ ↦ bypassProb (-1) ((n : ℤ) + 1) (-1)) :=
  hasSum_bypassProb_neg_one_nat_succ.summable

/-- Total absorption probability `∑_{n=0}^∞ P(-1, n + 1 bypass -1) = 4 / π - 1`. -/
theorem tsum_bypassProb_neg_one_nat_succ :
    (∑' n : ℕ, bypassProb (-1) ((n : ℤ) + 1) (-1)) = 4 / Real.pi - 1 :=
  hasSum_bypassProb_neg_one_nat_succ.tsum_eq

/-- Total absorption probability at `x₀ = -1` indexed over `t : ℤ`. -/
theorem hasSum_bypassProb_neg_one_int :
    HasSum (fun t : ℤ ↦ bypassProb (-1) t (-1)) (4 / Real.pi - 1) :=
  (hasSum_bypassProb_int_iff (-1) (-1) (4 / Real.pi - 1)).mpr hasSum_bypassProb_neg_one_nat_succ

/-- `tsum` form at `x₀ = -1` indexed over `t : ℤ`. -/
theorem tsum_bypassProb_neg_one_int :
    (∑' t : ℤ, bypassProb (-1) t (-1)) = 4 / Real.pi - 1 :=
  hasSum_bypassProb_neg_one_int.tsum_eq

/-! ### Total absorption probability at `x₀ = 3` and Main Theorem -/

private theorem bypassProb_three_eq_sum_of_gt_three (t : ℤ) (ht : 3 < t) :
    bypassProb 3 t 3 =
      2 * bypassProb 0 (t + 1) 0 + 2 * bypassProb 0 (t - 1) 0 := by
  have hprop := bypassAmplitude_three_eq t ht
  have hnorm_factor : ‖Complex.I * (Real.sqrt 2 : ℂ)‖ ^ 2 = 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two]
  rcases Int.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm_eq : t = 2 * m := by omega
    have hodd1 : ¬ Even (0 + (t + 1)) := by
      rw [zero_add, hm_eq]
      exact Int.not_even_two_mul_add_one m
    have hodd2 : ¬ Even (0 + (t - 1)) := by
      rw [zero_add, show t - 1 = 2 * (m - 1) + 1 by omega]
      exact Int.not_even_two_mul_add_one (m - 1)
    have ha1 := bypassAmplitude_eq_zero_of_not_even (x₀ := 0) hodd1
    have ha2 := bypassAmplitude_eq_zero_of_not_even (x₀ := 0) hodd2
    simp [bypassProb_def, hprop, ha1, ha2]
  · have hm_eq : t = 2 * m + 1 := by omega
    rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have ht_mod : t = 4 * k + 1 := by omega
      have hk_pos : 0 < k := by omega
      have hvan : bypassAmplitude 0 (t + 1) 0 = 0 := by
        rw [show t + 1 = 4 * (k.toNat : ℤ) + 2 by omega]
        exact bypassAmplitude_zero_four_mul_add_two k.toNat (by omega)
      rw [hvan, mul_zero, zero_sub] at hprop
      rw [bypassProb_def, hprop, norm_neg, norm_mul, mul_pow, hnorm_factor,
        bypassProb_def, bypassProb_def, hvan, norm_zero, zero_pow two_ne_zero,
        mul_zero, zero_add]
    · have ht_mod : t = 4 * k + 3 := by omega
      have hk_pos : 0 < k := by omega
      have hvan : bypassAmplitude 0 (t - 1) 0 = 0 := by
        rw [show t - 1 = 4 * (k.toNat : ℤ) + 2 by omega]
        exact bypassAmplitude_zero_four_mul_add_two k.toNat (by omega)
      rw [hvan, mul_zero, sub_zero] at hprop
      rw [bypassProb_def, hprop, norm_mul, mul_pow, neg_mul, norm_neg, hnorm_factor,
        bypassProb_def, bypassProb_def, hvan, norm_zero, zero_pow two_ne_zero,
        mul_zero, add_zero]

/-- Exact `HasSum` evaluation `∑_{n=0}^∞ P(3, n + 1 bypass 3) = 8 / π - 2`. -/
theorem hasSum_bypassProb_three_nat_succ :
    HasSum (fun n : ℕ ↦ bypassProb 3 ((n : ℤ) + 1) 3) (8 / Real.pi - 2) := by
  rw [← hasSum_bypassProb_three_shift_three_iff]
  have hshift4 :
      HasSum (fun n : ℕ ↦ bypassProb 0 ((n : ℤ) + 5) 0) (2 / Real.pi - 1 / 2 - 1 / 8) :=
    (hasSum_bypassProb_zero_shift_four_iff (2 / Real.pi)).mpr hasSum_bypassProb_zero_nat_succ
  have hshift3 :
      HasSum (fun n : ℕ ↦ bypassProb 0 ((n : ℤ) + 4) 0) (2 / Real.pi - 1 / 2) :=
    (hasSum_bypassProb_zero_shift_three_iff (2 / Real.pi)).mpr hasSum_bypassProb_zero_nat_succ
  have hshift3_prev :
      HasSum (fun n : ℕ ↦ bypassProb 0 ((n : ℤ) + 3) 0) (2 / Real.pi - 1 / 2) := by
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ bypassProb 0 ((n : ℤ) + 3) 0)
      (g := 2 / Real.pi - 1 / 2) 1).mp
    have hfun : (fun n : ℕ ↦ bypassProb 0 (↑(n + 1) + 3) 0) =
        fun n : ℕ ↦ bypassProb 0 ((n : ℤ) + 4) 0 := by
      ext n
      push_cast
      ring_nf
    have hpref : ∑ i ∈ Finset.range 1, bypassProb 0 ((i : ℤ) + 3) 0 = 0 := by
      simp [bypassProb_zero_three]
    rw [hfun, hpref, sub_zero] at h
    exact h hshift3
  have h1 :
      HasSum (fun n : ℕ ↦ 2 * bypassProb 0 ((n : ℤ) + 5) 0) (4 / Real.pi - 5 / 4) := by
    have h := hshift4.mul_left 2
    have hval : 2 * (2 / Real.pi - 1 / 2 - 1 / 8) = 4 / Real.pi - 5 / 4 := by ring
    rwa [hval] at h
  have h2 :
      HasSum (fun n : ℕ ↦ 2 * bypassProb 0 ((n : ℤ) + 3) 0) (4 / Real.pi - 1) := by
    have h := hshift3_prev.mul_left 2
    have hval : 2 * (2 / Real.pi - 1 / 2) = 4 / Real.pi - 1 := by ring
    rwa [hval] at h
  have hsum :
      HasSum (fun n : ℕ ↦ 2 * bypassProb 0 ((n : ℤ) + 5) 0 + 2 * bypassProb 0 ((n : ℤ) + 3) 0)
        (8 / Real.pi - 2 - 1 / 4) := by
    have h := h1.add h2
    have hval : (4 / Real.pi - 5 / 4) + (4 / Real.pi - 1) = 8 / Real.pi - 2 - 1 / 4 := by ring
    rwa [hval] at h
  refine hsum.congr_fun fun n ↦ ?_
  have hterm := bypassProb_three_eq_sum_of_gt_three ((n : ℤ) + 4) (by omega)
  have hp1 : ((n : ℤ) + 4) + 1 = (n : ℤ) + 5 := by omega
  have hm1 : ((n : ℤ) + 4) - 1 = (n : ℤ) + 3 := by omega
  rw [hp1, hm1] at hterm
  exact hterm

/-- Summability of `n ↦ P(3, n + 1 bypass 3)`. -/
theorem summable_bypassProb_three_nat_succ :
    Summable (fun n : ℕ ↦ bypassProb 3 ((n : ℤ) + 1) 3) :=
  hasSum_bypassProb_three_nat_succ.summable

/-- Total absorption probability `∑_{n=0}^∞ P(3, n + 1 bypass 3) = 8 / π - 2`. -/
theorem tsum_bypassProb_three_nat_succ :
    (∑' n : ℕ, bypassProb 3 ((n : ℤ) + 1) 3) = 8 / Real.pi - 2 :=
  hasSum_bypassProb_three_nat_succ.tsum_eq

/-- Total absorption probability at `x₀ = 3` indexed over `t : ℤ`. -/
theorem hasSum_bypassProb_three_int :
    HasSum (fun t : ℤ ↦ bypassProb 3 t 3) (8 / Real.pi - 2) :=
  (hasSum_bypassProb_int_iff 3 3 (8 / Real.pi - 2)).mpr hasSum_bypassProb_three_nat_succ

/-- `tsum` form at `x₀ = 3` indexed over `t : ℤ`. -/
theorem tsum_bypassProb_three_int :
    (∑' t : ℤ, bypassProb 3 t 3) = 8 / Real.pi - 2 :=
  hasSum_bypassProb_three_int.tsum_eq

/-- Main Theorem: for Feynman checkers with absorption,
`∑_{t=1}^∞ P(3, t bypass 3) = 2 ∑_{t=1}^∞ P(-1, t bypass -1) = 8 / π - 2`. -/
theorem main_return_absorption_prob_eq :
    (∑' n : ℕ, bypassProb 3 ((n : ℤ) + 1) 3) =
        2 * ∑' n : ℕ, bypassProb (-1) ((n : ℤ) + 1) (-1) ∧
      2 * ∑' n : ℕ, bypassProb (-1) ((n : ℤ) + 1) (-1) = 8 / Real.pi - 2 := by
  rw [tsum_bypassProb_three_nat_succ, tsum_bypassProb_neg_one_nat_succ]
  constructor <;> ring

/-- Main Theorem indexed over `t : ℤ`:
`∑_{t ∈ ℤ} P(3, t bypass 3) = 2 ∑_{t ∈ ℤ} P(-1, t bypass -1) = 8 / π - 2`. -/
theorem main_return_absorption_prob_int_eq :
    (∑' t : ℤ, bypassProb 3 t 3) = 2 * ∑' t : ℤ, bypassProb (-1) t (-1) ∧
      2 * ∑' t : ℤ, bypassProb (-1) t (-1) = 8 / Real.pi - 2 := by
  rw [tsum_bypassProb_three_int, tsum_bypassProb_neg_one_int]
  constructor <;> ring

/-- Joint `HasSum` witness for the paper's main result: both absorption probability
series converge unconditionally to `8 / π - 2` and `4 / π - 1` respectively. -/
theorem main_return_absorption_prob_hasSum :
    HasSum (fun n : ℕ ↦ bypassProb 3 ((n : ℤ) + 1) 3) (8 / Real.pi - 2) ∧
      HasSum (fun n : ℕ ↦ 2 * bypassProb (-1) ((n : ℤ) + 1) (-1)) (8 / Real.pi - 2) := by
  refine ⟨hasSum_bypassProb_three_nat_succ, ?_⟩
  have h := hasSum_bypassProb_neg_one_nat_succ.mul_left 2
  have hval : 2 * (4 / Real.pi - 1) = 8 / Real.pi - 2 := by ring
  rwa [hval] at h

/-- Complete statement of Theorem  (Ambainis et al., `article.tex:148–160`):
exact piecewise closed form for `a(0, t bypass 0)` (`t > 0`) together with the total return
absorption probability `∑_{t=1}^∞ P(0, t bypass 0) = 2 / π`. -/
theorem ambainis_theorem :
    (bypassAmplitude 0 2 0 = 1 / (Real.sqrt 2 : ℂ) ∧
      (∀ k : ℕ, bypassAmplitude 0 (4 * (k : ℤ) + 4) 0 =
        ((-1 : ℂ) ^ k * ((2 * k).choose k : ℂ)) /
          (((k : ℂ) + 1) * (((2 : ℝ) ^ (2 * (k : ℝ) + 3 / 2) : ℝ) : ℂ))) ∧
      (∀ t : ℤ, 0 < t → t ≠ 2 → (¬ ∃ k : ℤ, t = 4 * k + 4) →
        bypassAmplitude 0 t 0 = 0)) ∧
      (HasSum (fun n : ℕ ↦ bypassProb 0 ((n : ℤ) + 1) 0) (2 / Real.pi) ∧
        (∑' n : ℕ, bypassProb 0 ((n : ℤ) + 1) 0) = 2 / Real.pi) :=
  ⟨⟨bypassAmplitude_zero_two, bypassAmplitude_zero_four_mul_add_four,
      fun t ht h2 h4 ↦ bypassAmplitude_zero_eq_zero_of_ne t ht h2 h4⟩,
    ⟨hasSum_bypassProb_zero_nat_succ, tsum_bypassProb_zero_nat_succ⟩⟩

end Papers.arxiv_2204_07861
