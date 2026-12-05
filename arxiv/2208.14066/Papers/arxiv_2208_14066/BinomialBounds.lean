module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stefano Della Fiore, Marco Dalai, Ugo Vaccaro, "Achievable Rates and Algorithms for Group Testing
with Runlength Constraints", arXiv:2208.14066 (v1), https://arxiv.org/abs/2208.14066. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2208_14066.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Binomial Ratio Bounds and Minimum-Length Lower Bounds

This module formalizes the binomial-coefficient ratio upper bounds (Lemma 2.4 and Corollary 2.5),
minimum-length lower bounds for `(k, n, d)`-superimposed codes (Remark 2.12), and auxiliary
combinatorial and analytic inequalities from Section II of Della Fiore, Dalai, and Vaccaro,
*Achievable Rates and Algorithms for Group Testing with Runlength Constraints*
(`arXiv:2208.14066v1`).

## Main declarations

- `Papers.arxiv_2208_14066.div_mul_sub_div_sub_le_sq`,
  `Papers.arxiv_2208_14066.choose_div_choose_le_pow`, and
  `Papers.arxiv_2208_14066.choose_div_choose_lt_pow`: two-factor ratio inequality and
  binomial-coefficient ratio upper bounds (Lemma 2.4 and Corollary 2.5).
- `Papers.arxiv_2208_14066.min_le_length_of_isRunlengthSuperimposedCode`,
  `Papers.arxiv_2208_14066.cols_le_length_of_isRunlengthSuperimposedCode`,
  `Papers.arxiv_2208_14066.exp_one_mul_le_one_add_sub_one_mul_add_one`,
  `Papers.arxiv_2208_14066.exp_one_mul_le_one_add_sub_one_mul_add_one_of_three_le`,
  `Papers.arxiv_2208_14066.exp_one_mul_le_one_add_sub_one_mul_add_one_of_four_le`, and
  `Papers.arxiv_2208_14066.one_add_sub_one_mul_add_one_lt_exp_one_mul_two`: minimum-length lower
  bound `min n (1 + (k - 1) * (d + 1)) ≤ t` for any `(k, n, d)`-superimposed code of length `t`
  and linear comparison with `e * k` (Remark 2.12).
- `Papers.arxiv_2208_14066.choose_le_mul_exp_div_pow`,
  `Papers.arxiv_2208_14066.mul_choose_sub_one_le_mul_exp_div_pow`, and
  `Papers.arxiv_2208_14066.rpow_inv_nat_le_inv_log_two`: combinatorial and analytic bounds
  `n.choose k ≤ (e * n / k) ^ k`, `n * (n - 1).choose (k - 1) ≤ k * (e * n / k) ^ k`, and
  `k ^ (1 / k) ≤ 1 / ln 2` for `k ≥ 1`.

## Source correspondence

- Section II, Lemma 2.4 (`\label{lem:firstBoundBinomial}`, lines 120–128):
  `Papers.arxiv_2208_14066.div_mul_sub_div_sub_le_sq`.
- Section II, Corollary 2.5 (`\label{cor:boundBinomial}`, lines 130–150):
  `Papers.arxiv_2208_14066.choose_div_choose_le_pow`,
  `Papers.arxiv_2208_14066.choose_div_choose_lt_pow`.
- Section II, Remark 2.12 (`\label{rem:NonExistence}`, lines 274–282):
  `Papers.arxiv_2208_14066.min_le_length_of_isRunlengthSuperimposedCode`,
  `Papers.arxiv_2208_14066.cols_le_length_of_isRunlengthSuperimposedCode`,
  `Papers.arxiv_2208_14066.exp_one_mul_le_one_add_sub_one_mul_add_one`,
  `Papers.arxiv_2208_14066.exp_one_mul_le_one_add_sub_one_mul_add_one_of_three_le`,
  `Papers.arxiv_2208_14066.exp_one_mul_le_one_add_sub_one_mul_add_one_of_four_le`,
  `Papers.arxiv_2208_14066.one_add_sub_one_mul_add_one_lt_exp_one_mul_two`.
-/

@[expose] public section

namespace Papers.arxiv_2208_14066

/-! ### Binomial ratio bounds (Lemma 2.4 and Corollary 2.5) -/

private lemma real_div_mul_sub_div_sub_le_sq {a b c : ℝ}
    (hc : 0 ≤ c) (hca : c ≤ a) (hab : a ≤ b) (hbc : c < b) :
    (a / b) * ((a - c) / (b - c)) ≤ ((a - c / 2) / (b - c / 2)) ^ 2 := by
  have hb : 0 < b := lt_of_le_of_lt hc hbc
  have hbc_pos : 0 < b - c := sub_pos.mpr hbc
  have hbc2_pos : 0 < b - c / 2 := by linarith
  rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (mul_pos hb hbc_pos) (sq_pos_of_pos hbc2_pos)]
  have hdiff :
      (a - c / 2) ^ 2 * (b * (b - c)) - a * (a - c) * (b - c / 2) ^ 2 =
        c ^ 2 / 4 * ((b - a) * (b + a - c)) := by
    ring
  have hge : 0 ≤ c ^ 2 / 4 * ((b - a) * (b + a - c)) := by
    refine mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hab) (by linarith))
  linarith

private lemma real_div_mul_sub_div_sub_lt_sq {a b c : ℝ}
    (hc : 0 < c) (hca : c ≤ a) (hab : a < b) :
    (a / b) * ((a - c) / (b - c)) < ((a - c / 2) / (b - c / 2)) ^ 2 := by
  have hbc : c < b := lt_of_le_of_lt hca hab
  have hb : 0 < b := lt_of_lt_of_le hc (le_of_lt hbc)
  have hbc_pos : 0 < b - c := sub_pos.mpr hbc
  have hbc2_pos : 0 < b - c / 2 := by linarith
  rw [div_mul_div_comm, div_pow, div_lt_div_iff₀ (mul_pos hb hbc_pos) (sq_pos_of_pos hbc2_pos)]
  have hdiff :
      (a - c / 2) ^ 2 * (b * (b - c)) - a * (a - c) * (b - c / 2) ^ 2 =
        c ^ 2 / 4 * ((b - a) * (b + a - c)) := by
    ring
  have hgt : 0 < c ^ 2 / 4 * ((b - a) * (b + a - c)) := by
    refine mul_pos (by positivity) (mul_pos (sub_pos.mpr hab) (by linarith))
  linarith

/-- For natural numbers `a, b, c` with `c ≤ a ≤ b`,
`(a / b) * ((a - c) / (b - c)) ≤ ((a - c / 2) / (b - c / 2)) ^ 2`. -/
theorem div_mul_sub_div_sub_le_sq {a b c : ℕ}
    (hca : c ≤ a) (hab : a ≤ b) :
    ((a : ℝ) / (b : ℝ)) * (((a : ℝ) - (c : ℝ)) / ((b : ℝ) - (c : ℝ))) ≤
      (((a : ℝ) - (c : ℝ) / 2) / ((b : ℝ) - (c : ℝ) / 2)) ^ 2 := by
  have hca_r : (c : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hca
  have hab_r : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
  rcases eq_or_lt_of_le (hca.trans hab) with hEq | hlt
  · have hac_eq : (a : ℝ) = (c : ℝ) := by
      have : a = c := le_antisymm (hEq ▸ hab) hca
      exact congrArg Nat.cast this
    have hbc_eq : (b : ℝ) = (c : ℝ) := congrArg Nat.cast hEq.symm
    rw [hac_eq, hbc_eq, sub_self, zero_div, mul_zero]
    positivity
  · exact real_div_mul_sub_div_sub_le_sq (Nat.cast_nonneg c) hca_r hab_r (Nat.cast_lt.mpr hlt)

private lemma choose_succ_succ_mul_eq (n c : ℕ) :
    (n.choose (c + 2) : ℝ) * (((c : ℝ) + 2) * ((c : ℝ) + 1)) =
      (n : ℝ) * ((n : ℝ) - ((c : ℝ) + 1)) * ((n - 1).choose c : ℝ) := by
  rcases n with _ | n
  · simp
  · have h1 : (n + 1).choose (c + 2) * (c + 2) = (n + 1) * n.choose (c + 1) := by
      simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq n (c + 1)).symm
    have h2 : n.choose (c + 1) * (c + 1) = n.choose c * (n - c) :=
      Nat.choose_succ_right_eq n c
    have h1_r : ((n + 1).choose (c + 2) : ℝ) * ((c : ℝ) + 2) =
        ((n : ℝ) + 1) * (n.choose (c + 1) : ℝ) := by
      exact_mod_cast h1
    rcases le_or_gt c n with hcn | hnc
    · have h2_r : (n.choose (c + 1) : ℝ) * ((c : ℝ) + 1) =
          (n.choose c : ℝ) * ((n : ℝ) - (c : ℝ)) := by
        have hcast : ((n - c : ℕ) : ℝ) = (n : ℝ) - (c : ℝ) := Nat.cast_sub hcn
        simpa [hcast] using (by exact_mod_cast h2 :
          (n.choose (c + 1) : ℝ) * ((c : ℝ) + 1) = (n.choose c : ℝ) * ((n - c : ℕ) : ℝ))
      calc
        ((n + 1).choose (c + 2) : ℝ) * (((c : ℝ) + 2) * ((c : ℝ) + 1))
            = (((n + 1).choose (c + 2) : ℝ) * ((c : ℝ) + 2)) * ((c : ℝ) + 1) := by ring
        _ = ((n : ℝ) + 1) * ((n.choose (c + 1) : ℝ) * ((c : ℝ) + 1)) := by
            rw [h1_r]; ring
        _ = ((n : ℝ) + 1) * ((n.choose c : ℝ) * ((n : ℝ) - (c : ℝ))) := by rw [h2_r]
        _ = ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - ((c : ℝ) + 1)) * (n.choose c : ℝ) := by
            push_cast; ring
    · have hchoose1 : (n + 1).choose (c + 2) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      have hchoose2 : n.choose c = 0 := Nat.choose_eq_zero_of_lt hnc
      simp [hchoose1, hchoose2]

private lemma choose_div_choose_le_pow_aux :
    ∀ (c a b : ℕ), c ≤ a → a ≤ b →
      (a.choose c : ℝ) / (b.choose c : ℝ) ≤
        (((a : ℝ) - ((c : ℝ) - 1) / 2) / ((b : ℝ) - ((c : ℝ) - 1) / 2)) ^ c
  | 0, a, b, _, _ => by simp
  | 1, a, b, _, _ => by simp
  | c + 2, a, b, hca, hab => by
    have ha1 : 1 ≤ a := le_trans (by omega) hca
    have hb1 : 1 ≤ b := le_trans ha1 hab
    have hca' : c ≤ a - 1 := by omega
    have hab' : a - 1 ≤ b - 1 := Nat.sub_le_sub_right hab 1
    have ih := choose_div_choose_le_pow_aux c (a - 1) (b - 1) hca' hab'
    have hcast_a : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub ha1, Nat.cast_one]
    have hcast_b : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      rw [Nat.cast_sub hb1, Nat.cast_one]
    have h_inner_eq :
        (((a - 1 : ℕ) : ℝ) - ((c : ℝ) - 1) / 2) / (((b - 1 : ℕ) : ℝ) - ((c : ℝ) - 1) / 2) =
          ((a : ℝ) - ((c : ℝ) + 1) / 2) / ((b : ℝ) - ((c : ℝ) + 1) / 2) := by
      rw [hcast_a, hcast_b]
      congr 1 <;> ring
    rw [h_inner_eq] at ih
    have hc1_le_a : (c : ℝ) + 1 ≤ (a : ℝ) := by
      have : c + 1 ≤ a := by omega
      exact_mod_cast this
    have hc1_lt_b : (c : ℝ) + 1 < (b : ℝ) := by
      have : c + 1 < b := by omega
      exact_mod_cast this
    have hab_r : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    have h_outer :=
      real_div_mul_sub_div_sub_le_sq (by positivity) hc1_le_a hab_r hc1_lt_b
    have h_fact :
        (a.choose (c + 2) : ℝ) / (b.choose (c + 2) : ℝ) =
          (((a : ℝ) / (b : ℝ)) * (((a : ℝ) - ((c : ℝ) + 1)) / ((b : ℝ) - ((c : ℝ) + 1)))) *
            (((a - 1).choose c : ℝ) / ((b - 1).choose c : ℝ)) := by
      have hfactor_pos : (0 : ℝ) < ((c : ℝ) + 2) * ((c : ℝ) + 1) := by positivity
      have hnum := choose_succ_succ_mul_eq a c
      have hden := choose_succ_succ_mul_eq b c
      rw [← mul_div_mul_right (a.choose (c + 2) : ℝ) (b.choose (c + 2) : ℝ)
        (ne_of_gt hfactor_pos), hnum, hden]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    have h_outer_nonneg :
        0 ≤ ((a : ℝ) / (b : ℝ)) * (((a : ℝ) - ((c : ℝ) + 1)) / ((b : ℝ) - ((c : ℝ) + 1))) := by
      have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
      have hbc_pos : (0 : ℝ) < (b : ℝ) - ((c : ℝ) + 1) := sub_pos.mpr hc1_lt_b
      have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := by positivity
      have hac_nonneg : (0 : ℝ) ≤ (a : ℝ) - ((c : ℝ) + 1) := sub_nonneg.mpr hc1_le_a
      positivity
    have h_inner_nonneg : 0 ≤ ((a - 1).choose c : ℝ) / ((b - 1).choose c : ℝ) := by
      positivity
    have h_mul :=
      mul_le_mul h_outer ih h_inner_nonneg (by positivity)
    rw [h_fact]
    refine le_trans h_mul (le_of_eq ?_)
    rw [← pow_add, Nat.add_comm 2 c]
    congr 2 <;> push_cast <;> ring

/-- For natural numbers `a, b, c` with `c ≤ a ≤ b`,
`(a.choose c : ℝ) / (b.choose c : ℝ) ≤
  (((a : ℝ) - ((c : ℝ) - 1) / 2) / ((b : ℝ) - ((c : ℝ) - 1) / 2)) ^ c`. -/
theorem choose_div_choose_le_pow {a b c : ℕ}
    (hca : c ≤ a) (hab : a ≤ b) :
    (a.choose c : ℝ) / (b.choose c : ℝ) ≤
      (((a : ℝ) - ((c : ℝ) - 1) / 2) / ((b : ℝ) - ((c : ℝ) - 1) / 2)) ^ c :=
  choose_div_choose_le_pow_aux c a b hca hab

/-- Strict binomial-ratio inequality: for natural numbers `a, b, c` with `2 ≤ c ≤ a < b`,
`(a.choose c : ℝ) / (b.choose c : ℝ) <
  (((a : ℝ) - ((c : ℝ) - 1) / 2) / ((b : ℝ) - ((c : ℝ) - 1) / 2)) ^ c`. -/
theorem choose_div_choose_lt_pow {a b c : ℕ}
    (hc : 2 ≤ c) (hca : c ≤ a) (hab : a < b) :
    (a.choose c : ℝ) / (b.choose c : ℝ) <
      (((a : ℝ) - ((c : ℝ) - 1) / 2) / ((b : ℝ) - ((c : ℝ) - 1) / 2)) ^ c := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hca' : c' ≤ a - 1 := by omega
  have hab' : a - 1 ≤ b - 1 := by omega
  have ih := choose_div_choose_le_pow_aux c' (a - 1) (b - 1) hca' hab'
  have hcast_a : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub ha1, Nat.cast_one]
  have hcast_b : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
    rw [Nat.cast_sub hb1, Nat.cast_one]
  have h_inner_eq :
      (((a - 1 : ℕ) : ℝ) - ((c' : ℝ) - 1) / 2) / (((b - 1 : ℕ) : ℝ) - ((c' : ℝ) - 1) / 2) =
        ((a : ℝ) - ((c' : ℝ) + 1) / 2) / ((b : ℝ) - ((c' : ℝ) + 1) / 2) := by
    rw [hcast_a, hcast_b]
    congr 1 <;> ring
  rw [h_inner_eq] at ih
  have hc1_le_a : (c' : ℝ) + 1 ≤ (a : ℝ) := by
    have : c' + 1 ≤ a := by omega
    exact_mod_cast this
  have hab_r : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  have h_outer :=
    real_div_mul_sub_div_sub_lt_sq (by positivity) hc1_le_a hab_r
  have h_fact :
      (a.choose (c' + 2) : ℝ) / (b.choose (c' + 2) : ℝ) =
        (((a : ℝ) / (b : ℝ)) * (((a : ℝ) - ((c' : ℝ) + 1)) / ((b : ℝ) - ((c' : ℝ) + 1)))) *
          (((a - 1).choose c' : ℝ) / ((b - 1).choose c' : ℝ)) := by
    have hfactor_pos : (0 : ℝ) < ((c' : ℝ) + 2) * ((c' : ℝ) + 1) := by positivity
    have hnum := choose_succ_succ_mul_eq a c'
    have hden := choose_succ_succ_mul_eq b c'
    rw [← mul_div_mul_right (a.choose (c' + 2) : ℝ) (b.choose (c' + 2) : ℝ)
      (ne_of_gt hfactor_pos), hnum, hden]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have h_inner_pos : 0 < ((a - 1).choose c' : ℝ) / ((b - 1).choose c' : ℝ) :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos hca'))
      (Nat.cast_pos.mpr (Nat.choose_pos (hca'.trans hab')))
  have h_mul :
      (((a : ℝ) / (b : ℝ)) * (((a : ℝ) - ((c' : ℝ) + 1)) / ((b : ℝ) - ((c' : ℝ) + 1)))) *
          (((a - 1).choose c' : ℝ) / ((b - 1).choose c' : ℝ)) <
        (((a : ℝ) - ((c' : ℝ) + 1) / 2) / ((b : ℝ) - ((c' : ℝ) + 1) / 2)) ^ 2 *
          (((a : ℝ) - ((c' : ℝ) + 1) / 2) / ((b : ℝ) - ((c' : ℝ) + 1) / 2)) ^ c' :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right h_outer h_inner_pos)
      (mul_le_mul_of_nonneg_left ih (by positivity))
  rw [h_fact]
  refine lt_of_lt_of_eq h_mul ?_
  rw [← pow_add, Nat.add_comm 2 c']
  congr 2 <;> push_cast <;> ring

/-! ### Minimum-length lower bounds (Remark 2.12) -/

/-- Every `(k, n, d)`-superimposed code `M : Matrix (Fin t) (Fin n) Bool` with `1 ≤ k ≤ n` has
length `t ≥ min n (1 + (k - 1) * (d + 1))`. -/
theorem min_le_length_of_isRunlengthSuperimposedCode {k d t n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) {M : Matrix (Fin t) (Fin n) Bool}
    (hM : IsRunlengthSuperimposedCode k d M) :
    min n (1 + (k - 1) * (d + 1)) ≤ t := by
  by_cases hheavy : ∃ j : Fin n, k ≤ hammingWeight (colVec M j)
  · rcases hheavy with ⟨j, hj⟩
    have hw_pos : 1 ≤ hammingWeight (colVec M j) := le_trans hk hj
    have hlen := length_ge_of_isRunlengthVector (hM.1 j) hw_pos
    have hmono :
        (k - 1) * d + k ≤ (hammingWeight (colVec M j) - 1) * d + hammingWeight (colVec M j) :=
      Nat.add_le_add (Nat.mul_le_mul_right d (Nat.sub_le_sub_right hj 1)) hj
    have hEq : 1 + (k - 1) * (d + 1) = (k - 1) * d + k := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact le_trans (Nat.min_le_right n _) (by omega)
  · push Not at hheavy
    have hpriv :
        ∀ j : Fin n, ∃ i : Fin t, M i j = true ∧ ∀ j' : Fin n, j' ≠ j → M i j' = false := by
      intro j
      by_contra hno
      push Not at hno
      have hex : ∀ i ∈ supportFinset (colVec M j), ∃ j' : Fin n, j' ≠ j ∧ M i j' = true := by
        intro i hi
        have h1 : M i j = true := by simpa using mem_supportFinset.mp hi
        rcases hno i h1 with ⟨j', hj'ne, hj'val⟩
        exact ⟨j', hj'ne, Bool.eq_true_of_not_eq_false hj'val⟩
      classical
      let g : Fin t → Fin n := fun i ↦
        if hi : i ∈ supportFinset (colVec M j) then (hex i hi).choose else j
      let S₀ : Finset (Fin n) := insert j ((supportFinset (colVec M j)).image g)
      have hS₀_card : S₀.card ≤ k := by
        have h1 : S₀.card ≤ ((supportFinset (colVec M j)).image g).card + 1 :=
          Finset.card_insert_le j _
        have h2 :
            ((supportFinset (colVec M j)).image g).card ≤ (supportFinset (colVec M j)).card :=
          Finset.card_image_le
        have h3 : (supportFinset (colVec M j)).card < k := hheavy j
        omega
      have hkn_card : k ≤ Fintype.card (Fin n) := by
        simpa using hkn
      rcases Finset.exists_superset_card_eq hS₀_card hkn_card with ⟨S, hS₀S, hScard⟩
      have hjS : j ∈ S := hS₀S (Finset.mem_insert_self j _)
      rcases hM.2 S hScard j hjS with ⟨i, hij_true, hiso⟩
      have hi_supp : i ∈ supportFinset (colVec M j) := by
        simpa using hij_true
      have hgi_spec : g i ≠ j ∧ M i (g i) = true := by
        simp only [g, hi_supp, ↓reduceDIte]
        exact (hex i hi_supp).choose_spec
      have hgi_mem : g i ∈ S :=
        hS₀S (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hi_supp))
      have hgi_false : M i (g i) = false := hiso (g i) hgi_mem hgi_spec.1
      rw [hgi_spec.2] at hgi_false
      exact Bool.noConfusion hgi_false
    choose p hp using hpriv
    have hp_inj : Function.Injective p := by
      intro j₁ j₂ hEq
      by_contra hne
      have h1 : M (p j₁) j₁ = true := (hp j₁).1
      have h2 : M (p j₂) j₁ = false := (hp j₂).2 j₁ hne
      rw [hEq, h2] at h1
      exact Bool.noConfusion h1
    have hnt : n ≤ t := by
      simpa using Fintype.card_le_of_injective p hp_inj
    exact le_trans (Nat.min_le_left n _) hnt

/-- If `((n : ℝ) - 1) / ((d : ℝ) + 1) + 1 ≤ (k : ℝ)` and `1 ≤ k ≤ n`, then every
`(k, n, d)`-superimposed code of length `t` satisfies `n ≤ t`. -/
theorem cols_le_length_of_isRunlengthSuperimposedCode {k d t n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n)
    (hk_bound : ((n : ℝ) - 1) / ((d : ℝ) + 1) + 1 ≤ (k : ℝ))
    {M : Matrix (Fin t) (Fin n) Bool}
    (hM : IsRunlengthSuperimposedCode k d M) :
    n ≤ t := by
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have h1 : (n : ℝ) - 1 ≤ ((k : ℝ) - 1) * ((d : ℝ) + 1) := by
    have hsub : ((n : ℝ) - 1) / ((d : ℝ) + 1) ≤ (k : ℝ) - 1 := by linarith
    exact (div_le_iff₀ hd_pos).mp hsub
  have h2 : (n : ℝ) ≤ 1 + ((k : ℝ) - 1) * ((d : ℝ) + 1) := by linarith
  have h2_nat : n ≤ 1 + (k - 1) * (d + 1) := by
    have hcast : ((1 + (k - 1) * (d + 1) : ℕ) : ℝ) = 1 + ((k : ℝ) - 1) * ((d : ℝ) + 1) := by
      push_cast
      rw [Nat.cast_sub hk, Nat.cast_one]
    exact Nat.cast_le.mp (hcast ▸ h2)
  have hmin := min_le_length_of_isRunlengthSuperimposedCode hk hkn hM
  rwa [min_eq_left h2_nat] at hmin

private lemma exp_one_le_272 : Real.exp 1 ≤ (272 / 100 : ℝ) := by
  have h := Real.exp_one_lt_d9; norm_num at h; linarith

/-- For integers `k ≥ 8` and `d ≥ 2`, `e * k ≤ 1 + (k - 1) * (d + 1)`. -/
theorem exp_one_mul_le_one_add_sub_one_mul_add_one {k d : ℕ}
    (hk : 8 ≤ k) (hd : 2 ≤ d) :
    Real.exp 1 * (k : ℝ) ≤ 1 + ((k : ℝ) - 1) * ((d : ℝ) + 1) := by
  have hk_r : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 := mul_le_mul_of_nonneg_right exp_one_le_272 (by linarith : (0 : ℝ) ≤ (k : ℝ))
  have h2 := mul_le_mul_of_nonneg_left (by linarith : (3 : ℝ) ≤ (d : ℝ) + 1)
    (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1)
  linarith

/-- For integers `k ≥ 3` and `d ≥ 3`, `e * k ≤ 1 + (k - 1) * (d + 1)`. -/
theorem exp_one_mul_le_one_add_sub_one_mul_add_one_of_three_le {k d : ℕ}
    (hk : 3 ≤ k) (hd : 3 ≤ d) :
    Real.exp 1 * (k : ℝ) ≤ 1 + ((k : ℝ) - 1) * ((d : ℝ) + 1) := by
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 := mul_le_mul_of_nonneg_right exp_one_le_272 (by linarith : (0 : ℝ) ≤ (k : ℝ))
  have h2 := mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ (d : ℝ) + 1)
    (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1)
  linarith

/-- For integers `k ≥ 2` and `d ≥ 4`, `e * k ≤ 1 + (k - 1) * (d + 1)`. -/
theorem exp_one_mul_le_one_add_sub_one_mul_add_one_of_four_le {k d : ℕ}
    (hk : 2 ≤ k) (hd : 4 ≤ d) :
    Real.exp 1 * (k : ℝ) ≤ 1 + ((k : ℝ) - 1) * ((d : ℝ) + 1) := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd_r : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 := mul_le_mul_of_nonneg_right exp_one_le_272 (by linarith : (0 : ℝ) ≤ (k : ℝ))
  have h2 := mul_le_mul_of_nonneg_left (by linarith : (5 : ℝ) ≤ (d : ℝ) + 1)
    (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1)
  linarith

/-- For all integers `k ≥ 1` and `d ≥ 2`, `e * (k - 1) ≤ 1 + (k - 1) * (d + 1)`. -/
theorem exp_one_mul_sub_one_le_one_add_sub_one_mul_add_one {k d : ℕ}
    (hk : 1 ≤ k) (hd : 2 ≤ d) :
    Real.exp 1 * ((k : ℝ) - 1) ≤ 1 + ((k : ℝ) - 1) * ((d : ℝ) + 1) := by
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 := mul_le_mul_of_nonneg_right exp_one_le_272 (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1)
  have h2 := mul_le_mul_of_nonneg_left (by linarith : (3 : ℝ) ≤ (d : ℝ) + 1)
    (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1)
  linarith

/-- At `k = 2, d = 2`, `1 + (k - 1) * (d + 1) = 4 < 2 * e`. -/
theorem one_add_sub_one_mul_add_one_lt_exp_one_mul_two :
    1 + ((2 : ℝ) - 1) * ((2 : ℝ) + 1) < Real.exp 1 * 2 := by
  have hexp : (271 / 100 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    norm_num at h
    linarith
  linarith

/-! ### Auxiliary combinatorial and analytic bounds -/

/-- For every `n : ℕ` and `1 ≤ k`, `(n.choose k : ℝ) ≤ (Real.exp 1 * n / k) ^ k`. -/
theorem choose_le_mul_exp_div_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ ((Real.exp 1 * (n : ℝ)) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc : (k.factorial : ℝ) * (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k ▸ Nat.descFactorial_le_pow n k)
  have hterm_le_sum :
      (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hsum_le_exp := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ k) (k + 1)
  have hexp_eq : Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
  have hk_pow_le : (k : ℝ) ^ k ≤ Real.exp 1 ^ k * (k.factorial : ℝ) :=
    (div_le_iff₀ hfact_pos).mp (hterm_le_sum.trans (hsum_le_exp.trans_eq hexp_eq))
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hk_pos k)]
  refine le_of_mul_le_mul_right ?_ hfact_pos
  calc
    (n.choose k : ℝ) * (k : ℝ) ^ k * (k.factorial : ℝ)
        = (n.choose k : ℝ) * ((k : ℝ) ^ k * (k.factorial : ℝ)) := by ring
    _ ≤ (n.choose k : ℝ) * (Real.exp 1 ^ k * (k.factorial : ℝ) * (k.factorial : ℝ)) := by gcongr
    _ = Real.exp 1 ^ k * ((k.factorial : ℝ) * (n.choose k : ℝ)) * (k.factorial : ℝ) := by ring
    _ ≤ Real.exp 1 ^ k * (n : ℝ) ^ k * (k.factorial : ℝ) := by gcongr

/-- For `n, k : ℕ` with `1 ≤ k`,
`(n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (k : ℝ) * (n.choose k : ℝ)`. -/
theorem mul_choose_sub_one_eq_mul_choose (n k : ℕ) (hk : 1 ≤ k) :
    (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (k : ℝ) * (n.choose k : ℝ) := by
  rcases n with _ | m
  · simp [Nat.choose_eq_zero_of_lt hk]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact_mod_cast (by simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq m j :
      (m + 1) * m.choose j = (j + 1) * (m + 1).choose (j + 1))

/-- For `n, k : ℕ` with `1 ≤ k`,
`(n : ℝ) * ((n - 1).choose (k - 1) : ℝ) ≤ (k : ℝ) * ((Real.exp 1 * n) / k) ^ k`. -/
theorem mul_choose_sub_one_le_mul_exp_div_pow (n k : ℕ) (hk : 1 ≤ k) :
    (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) ≤
      (k : ℝ) * ((Real.exp 1 * (n : ℝ)) / (k : ℝ)) ^ k := by
  rw [mul_choose_sub_one_eq_mul_choose n k hk]
  exact mul_le_mul_of_nonneg_left (choose_le_mul_exp_div_pow n k hk) (Nat.cast_nonneg k)

private lemma inv_log_two_ge : (100000 / 69315 : ℝ) ≤ 1 / Real.log 2 := by
  have hlog_lt : Real.log 2 ≤ 69315 / 100000 := by
    have h := Real.log_two_lt_d9; norm_num at h; linarith
  linarith [one_div_le_one_div_of_le (Real.log_pos one_lt_two) hlog_lt]

private lemma natCast_le_inv_log_two_pow :
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (1 / Real.log 2) ^ k
  | 0, hk => absurd hk (by decide)
  | 1, _ => by simpa using le_trans (by norm_num : (1 : ℝ) ≤ 100000 / 69315) inv_log_two_ge
  | 2, _ => le_trans (by norm_num : ((2 : ℕ) : ℝ) ≤ (100000 / 69315 : ℝ) ^ 2)
      (pow_le_pow_left₀ (by norm_num) inv_log_two_ge 2)
  | 3, _ => le_trans (by norm_num : ((3 : ℕ) : ℝ) ≤ (100000 / 69315 : ℝ) ^ 3)
      (pow_le_pow_left₀ (by norm_num) inv_log_two_ge 3)
  | k + 4, _ => by
    have ih := natCast_le_inv_log_two_pow (k + 3) (by omega)
    have hinv : (4 / 3 : ℝ) ≤ 1 / Real.log 2 :=
      le_trans (by norm_num : (4 / 3 : ℝ) ≤ 100000 / 69315) inv_log_two_ge
    have hk3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + 3)
    calc
      ((k + 4 : ℕ) : ℝ) = ((k + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
      _ ≤ (4 / 3 : ℝ) * ((k + 3 : ℕ) : ℝ) := by linarith
      _ ≤ (1 / Real.log 2) * (1 / Real.log 2) ^ (k + 3) :=
          mul_le_mul hinv ih (by positivity) (by positivity)
      _ = (1 / Real.log 2) ^ (k + 4) := by rw [← pow_succ']

/-- For every integer `k ≥ 1`, `(k : ℝ) ^ (1 / (k : ℝ)) ≤ 1 / Real.log 2` (`main.tex` line 250). -/
theorem rpow_inv_nat_le_inv_log_two (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) ^ (1 / (k : ℝ)) ≤ 1 / Real.log 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg k) (natCast_le_inv_log_two_pow k hk)
    (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  have hcancel : ((1 / Real.log 2) ^ k) ^ (1 / (k : ℝ)) = 1 / Real.log 2 := by
    rw [← Real.rpow_natCast (1 / Real.log 2) k,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / Real.log 2),
      mul_one_div_cancel hk_pos.ne', Real.rpow_one]
  rwa [hcancel] at hrpow

end Papers.arxiv_2208_14066

end
