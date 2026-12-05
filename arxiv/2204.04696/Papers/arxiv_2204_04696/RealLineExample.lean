module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Mondal, Sukila Khatun, "Rough
   convergence of sequences in a S-metric space", arXiv:2204.04696v2,
   https://arxiv.org/abs/2204.04696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04696.Defs

/-!
# Real-Line Examples, Non-Uniqueness of Rough Limits, and Example 3.1

This module formalizes the two real-line examples equipped with the Euclidean metric-sum
$S$-metric `realS x y z = |x - z| + |y - z|` from Section 3 of Rahul Mondal and Sukila Khatun,
*Rough convergence of sequences in a $S$-metric space* (`arXiv:2204.04696v2`,
`main.tex`, lines 117–125):

1. **Alternating geometric sequence (`x_n = (-1)^n / 2^n`, lines 117–120)**:
   - Infinitely many violations of `realS (altHalfSeq n) (altHalfSeq n) p < ε` for `ε < 2 * p`
     when `p > 0` and `ε < 2 * (-p)` when `p < 0`, together with the `p ≥ 1` and `p ≤ -1`
     thresholds, establishing that `altHalfSeq` does not `0`-converge to any `p ≠ 0`.
   - Counterexamples in `(0, 1 / 8)` (`p = 1 / 10`, `ε = 1 / 4`) and `(-1 / 4, 0)` (`p = -1 / 10`,
     `ε = 1 / 2`) to the `ε < 2 * |1 / 4 - p|` (`p > 0`) and `ε < 2 * |-1 / 2 - p|` (`p < 0`)
     non-convergence thresholds stated on line 118.
   - Explicit roughness bounds `(2 * |-1 / 2 - p| + 1)` for `p > 0` (and `p ≥ 1`) and
     `(2 * |1 / 4 - p| + 1)` for `p < 0` (and `p ≤ -1`), witnessing non-uniqueness of $r$-limit
     points (`1, -1 ∈ roughLimitSet realS 4 altHalfSeq`).
2. **Example 3.1 (`x_n = (-1)^n`, lines 124–125)**:
   - Dichotomy `realS ((-1 : ℝ) ^ n) ((-1 : ℝ) ^ n) p ∈ {2 * |1 + p|, 2 * |1 - p|}`,
     non-convergence for `ε < min (2 * |1 + p|) (2 * |1 - p|)` and for `r = 0` at every
     `p : ℝ`, and `max (2 * |1 + p|) (2 * |1 - p|)`-convergence to every `p : ℝ`.
-/

public section

namespace Papers.arxiv_2204_04696

open PaperLib

/-! ### Alternating Geometric Sequence -/

/-- The alternating geometric sequence `n ↦ (-1)^n / 2^n` on `ℝ`. -/
@[expose] noncomputable def altHalfSeq (n : ℕ) : ℝ := (-1 : ℝ) ^ n / (2 : ℝ) ^ n

/-- Definitional unfolding of `altHalfSeq`. -/
lemma altHalfSeq_def (n : ℕ) : altHalfSeq n = (-1 : ℝ) ^ n / (2 : ℝ) ^ n := rfl

/-- Pointwise evaluation of `altHalfSeq`. -/
@[simp] lemma altHalfSeq_apply (n : ℕ) : altHalfSeq n = (-1 : ℝ) ^ n / (2 : ℝ) ^ n := rfl

/-! ### Private Term Bounds -/

private lemma altHalfSeq_zero : altHalfSeq 0 = 1 := by
  simp

private lemma abs_altHalfSeq_eq (n : ℕ) : |altHalfSeq n| = 1 / (2 : ℝ) ^ n := by
  rw [altHalfSeq_apply, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity)]

private lemma altHalfSeq_two_mul (m : ℕ) : altHalfSeq (2 * m) = 1 / (2 : ℝ) ^ (2 * m) := by
  simp [pow_mul]

private lemma altHalfSeq_two_mul_add_one (m : ℕ) :
    altHalfSeq (2 * m + 1) = -(1 / (2 : ℝ) ^ (2 * m + 1)) := by
  simp [pow_add, pow_mul, neg_div]

private lemma altHalfSeq_even_bounds {m : ℕ} (hm : 1 ≤ m) :
    0 < altHalfSeq (2 * m) ∧ altHalfSeq (2 * m) ≤ 1 / 4 := by
  rw [altHalfSeq_two_mul]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
  refine ⟨div_pos zero_lt_one hpos, ?_⟩
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
    have h2 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * m) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  rw [div_le_div_iff₀ hpos (by norm_num)]
  linarith

private lemma altHalfSeq_odd_bounds (m : ℕ) :
    -1 / 2 ≤ altHalfSeq (2 * m + 1) ∧ altHalfSeq (2 * m + 1) < 0 := by
  rw [altHalfSeq_two_mul_add_one]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * m + 1) := by positivity
  refine ⟨?_, neg_lt_zero.mpr (div_pos zero_lt_one hpos)⟩
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 1) := by
    have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (2 * m + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hdiv : 1 / (2 : ℝ) ^ (2 * m + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith
  linarith

private lemma altHalfSeq_bounds_of_pos {n : ℕ} (hn : 1 ≤ n) :
    -1 / 2 ≤ altHalfSeq n ∧ altHalfSeq n ≤ 1 / 4 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [← two_mul]
    obtain ⟨h0, h14⟩ := altHalfSeq_even_bounds hm
    exact ⟨by linarith [show (-1 : ℝ) / 2 ≤ 0 by norm_num], h14⟩
  · obtain ⟨hm12, h0⟩ := altHalfSeq_odd_bounds m
    exact ⟨hm12, by linarith [show (0 : ℝ) ≤ 1 / 4 by norm_num]⟩

/-! ### Infinitely Many Violations and Failure of Classical Convergence -/

/-- For `p > 0` and `ε < 2 * p`, the bound `realS (altHalfSeq n) (altHalfSeq n) p < ε` fails
for infinitely many `n`. -/
theorem altHalfSeq_not_eventually_lt_of_pos (p : ℝ) (hp : 0 < p) {ε : ℝ} (hε : ε < 2 * p) :
    ∀ k : ℕ, ∃ n ≥ k, ¬ realS (altHalfSeq n) (altHalfSeq n) p < ε := by
  intro k
  refine ⟨2 * k + 1, by omega, ?_⟩
  obtain ⟨_, hneg⟩ := altHalfSeq_odd_bounds k
  have habs : |altHalfSeq (2 * k + 1) - p| = p - altHalfSeq (2 * k + 1) := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [realS_self_eq, habs]
  linarith

/-- For `p < 0` and `ε < 2 * (-p)`, the bound `realS (altHalfSeq n) (altHalfSeq n) p < ε` fails
for infinitely many `n`. -/
theorem altHalfSeq_not_eventually_lt_of_neg (p : ℝ) (hp : p < 0) {ε : ℝ} (hε : ε < 2 * (-p)) :
    ∀ k : ℕ, ∃ n ≥ k, ¬ realS (altHalfSeq n) (altHalfSeq n) p < ε := by
  intro k
  refine ⟨2 * (k + 1), by omega, ?_⟩
  obtain ⟨hpos, _⟩ := altHalfSeq_even_bounds (m := k + 1) (by omega)
  have habs : |altHalfSeq (2 * (k + 1)) - p| = altHalfSeq (2 * (k + 1)) - p :=
    abs_of_nonneg (by linarith)
  rw [realS_self_eq, habs]
  linarith

/-- The alternating geometric sequence does not `0`-converge with respect to `realS` to any
`p ≠ 0`. -/
theorem not_roughConvergesTo_zero_altHalfSeq_of_ne_zero {p : ℝ} (hp : p ≠ 0) :
    ¬ RoughConvergesTo realS 0 altHalfSeq p := by
  intro hconv
  rcases hp.lt_or_gt with hp_neg | hp_pos
  · obtain ⟨k, hk⟩ := hconv (-p) (neg_pos.mpr hp_neg)
    obtain ⟨n, hnk, hnot⟩ :=
      altHalfSeq_not_eventually_lt_of_neg p hp_neg (ε := -p) (by linarith) k
    exact hnot (by simpa using hk n hnk)
  · obtain ⟨k, hk⟩ := hconv p hp_pos
    obtain ⟨n, hnk, hnot⟩ :=
      altHalfSeq_not_eventually_lt_of_pos p hp_pos (ε := p) (by linarith) k
    exact hnot (by simpa using hk n hnk)

/-- For `p ≥ 1` and `ε < 2 * |1 / 4 - p|`, the bound `realS (altHalfSeq n) (altHalfSeq n) p < ε`
fails for infinitely many `n`. -/
theorem altHalfSeq_not_eventually_lt_of_ge_one (p : ℝ) (hp : 1 ≤ p) {ε : ℝ}
    (hε : ε < 2 * |1 / 4 - p|) :
    ∀ k : ℕ, ∃ n ≥ k, ¬ realS (altHalfSeq n) (altHalfSeq n) p < ε := by
  intro k
  refine ⟨2 * (k + 1), by omega, ?_⟩
  obtain ⟨_, h14⟩ := altHalfSeq_even_bounds (m := k + 1) (by omega)
  have h14_le : (1 : ℝ) / 4 ≤ 1 := by norm_num
  have habs1 : |altHalfSeq (2 * (k + 1)) - p| = p - altHalfSeq (2 * (k + 1)) := by
    rw [abs_of_nonpos (by linarith)]
    ring
  have habs2 : |1 / 4 - p| = p - 1 / 4 := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [realS_self_eq, habs1]
  rw [habs2] at hε
  linarith

/-- For `p ≤ -1` and `ε < 2 * |-1 / 2 - p|`, the bound `realS (altHalfSeq n) (altHalfSeq n) p < ε`
fails for infinitely many `n`. -/
theorem altHalfSeq_not_eventually_lt_of_le_neg_one (p : ℝ) (hp : p ≤ -1) {ε : ℝ}
    (hε : ε < 2 * |-1 / 2 - p|) :
    ∀ k : ℕ, ∃ n ≥ k, ¬ realS (altHalfSeq n) (altHalfSeq n) p < ε := by
  intro k
  refine ⟨2 * k + 1, by omega, ?_⟩
  obtain ⟨hm12, _⟩ := altHalfSeq_odd_bounds k
  have hm1_le : (-1 : ℝ) ≤ -1 / 2 := by norm_num
  have habs1 : |altHalfSeq (2 * k + 1) - p| = altHalfSeq (2 * k + 1) - p :=
    abs_of_nonneg (by linarith)
  have habs2 : |-1 / 2 - p| = -1 / 2 - p := abs_of_nonneg (by linarith)
  rw [realS_self_eq, habs1]
  rw [habs2] at hε
  linarith

/-- The alternating geometric sequence does not `0`-converge with respect to `realS` to any
`p ≥ 1`. -/
theorem not_roughConvergesTo_zero_altHalfSeq_of_ge_one (p : ℝ) (hp : 1 ≤ p) :
    ¬ RoughConvergesTo realS 0 altHalfSeq p := by
  intro hconv
  have hpos : 0 < |1 / 4 - p| := abs_pos.mpr (by linarith [show (1 : ℝ) / 4 < 1 by norm_num])
  obtain ⟨k, hk⟩ := hconv |1 / 4 - p| hpos
  obtain ⟨n, hnk, hnot⟩ :=
    altHalfSeq_not_eventually_lt_of_ge_one p hp (ε := |1 / 4 - p|) (by linarith) k
  exact hnot (by simpa using hk n hnk)

/-- The alternating geometric sequence does not `0`-converge with respect to `realS` to any
`p ≤ -1`. -/
theorem not_roughConvergesTo_zero_altHalfSeq_of_le_neg_one (p : ℝ) (hp : p ≤ -1) :
    ¬ RoughConvergesTo realS 0 altHalfSeq p := by
  intro hconv
  have hpos : 0 < |-1 / 2 - p| := abs_pos.mpr (by linarith [show (-1 : ℝ) < -1 / 2 by norm_num])
  obtain ⟨k, hk⟩ := hconv |-1 / 2 - p| hpos
  obtain ⟨n, hnk, hnot⟩ :=
    altHalfSeq_not_eventually_lt_of_le_neg_one p hp (ε := |-1 / 2 - p|) (by linarith) k
  exact hnot (by simpa using hk n hnk)

/-! ### Explicit Roughness Bounds for `p > 0` and `p < 0` -/

/-- For `p > 0` and `ε > 0`, every term `altHalfSeq n` satisfies
`realS (altHalfSeq n) (altHalfSeq n) p < (2 * |-1 / 2 - p| + 1) + ε`. -/
theorem realS_altHalfSeq_lt_of_pos (p : ℝ) (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    realS (altHalfSeq n) (altHalfSeq n) p < (2 * |-1 / 2 - p| + 1) + ε := by
  have habs2 : |-1 / 2 - p| = p + 1 / 2 := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [realS_self_eq, habs2]
  have hle : |altHalfSeq n - p| ≤ p + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [altHalfSeq_zero]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · obtain ⟨hm12, h14⟩ := altHalfSeq_bounds_of_pos hn
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- For `p > 0`, the alternating geometric sequence is `(2 * |-1 / 2 - p| + 1)`-convergent to `p`
with respect to `realS`. -/
theorem roughConvergesTo_altHalfSeq_of_pos (p : ℝ) (hp : 0 < p) :
    RoughConvergesTo realS (2 * |-1 / 2 - p| + 1) altHalfSeq p :=
  fun _ hε ↦ ⟨0, fun n _ ↦ realS_altHalfSeq_lt_of_pos p hp hε n⟩

/-- For `p < 0`, `ε > 0`, and `n ≥ 1`, every term `altHalfSeq n` satisfies
`realS (altHalfSeq n) (altHalfSeq n) p < (2 * |1 / 4 - p| + 1) + ε`. -/
theorem realS_altHalfSeq_lt_of_neg (p : ℝ) (hp : p < 0) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 1 ≤ n) :
    realS (altHalfSeq n) (altHalfSeq n) p < (2 * |1 / 4 - p| + 1) + ε := by
  obtain ⟨hm12, h14⟩ := altHalfSeq_bounds_of_pos hn
  have habs2 : |1 / 4 - p| = 1 / 4 - p := abs_of_nonneg (by linarith)
  rw [realS_self_eq, habs2]
  have hle : |altHalfSeq n - p| ≤ 3 / 4 - p := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- For `p < 0`, the alternating geometric sequence is `(2 * |1 / 4 - p| + 1)`-convergent to `p`
with respect to `realS`. -/
theorem roughConvergesTo_altHalfSeq_of_neg (p : ℝ) (hp : p < 0) :
    RoughConvergesTo realS (2 * |1 / 4 - p| + 1) altHalfSeq p :=
  fun _ hε ↦ ⟨1, fun _ hn ↦ realS_altHalfSeq_lt_of_neg p hp hε hn⟩

/-- For `p ≥ 1` and `ε > 0`, every term `altHalfSeq n` satisfies
`realS (altHalfSeq n) (altHalfSeq n) p < (2 * |-1 / 2 - p| + 1) + ε`. -/
theorem realS_altHalfSeq_lt_of_ge_one (p : ℝ) (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    realS (altHalfSeq n) (altHalfSeq n) p < (2 * |-1 / 2 - p| + 1) + ε :=
  realS_altHalfSeq_lt_of_pos p (by linarith) hε n

/-- For `p ≥ 1`, the alternating geometric sequence is `(2 * |-1 / 2 - p| + 1)`-convergent to `p`
with respect to `realS`. -/
theorem roughConvergesTo_altHalfSeq_of_ge_one (p : ℝ) (hp : 1 ≤ p) :
    RoughConvergesTo realS (2 * |-1 / 2 - p| + 1) altHalfSeq p :=
  roughConvergesTo_altHalfSeq_of_pos p (by linarith)

/-- For `p ≤ -1`, `ε > 0`, and `n ≥ 1`, every term `altHalfSeq n` satisfies
`realS (altHalfSeq n) (altHalfSeq n) p < (2 * |1 / 4 - p| + 1) + ε`. -/
theorem realS_altHalfSeq_lt_of_le_neg_one (p : ℝ) (hp : p ≤ -1) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 1 ≤ n) :
    realS (altHalfSeq n) (altHalfSeq n) p < (2 * |1 / 4 - p| + 1) + ε :=
  realS_altHalfSeq_lt_of_neg p (by linarith) hε hn

/-- For `p ≤ -1`, the alternating geometric sequence is `(2 * |1 / 4 - p| + 1)`-convergent to `p`
with respect to `realS`. -/
theorem roughConvergesTo_altHalfSeq_of_le_neg_one (p : ℝ) (hp : p ≤ -1) :
    RoughConvergesTo realS (2 * |1 / 4 - p| + 1) altHalfSeq p :=
  roughConvergesTo_altHalfSeq_of_neg p (by linarith)

/-! ### Counterexamples to the Non-Convergence Thresholds in `(0, 1/8)` and `(-1/4, 0)` -/

/-- At `p = 1 / 10` and `ε = 1 / 4`, `0 < p`, `0 < ε < 2 * |1 / 4 - p|`, and
`realS (altHalfSeq n) (altHalfSeq n) (1 / 10) < 1 / 4` holds for every `n ≥ 6`. -/
theorem altHalfSeq_eventually_lt_at_one_tenth :
    (0 : ℝ) < 1 / 10 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 2 * |1 / 4 - (1 / 10 : ℝ)| ∧
      ∀ n ≥ 6, realS (altHalfSeq n) (altHalfSeq n) (1 / 10) < 1 / 4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun n hn ↦ ?_⟩
  rw [realS_self_eq]
  have habs_le : |altHalfSeq n| ≤ 1 / 64 := by
    rw [abs_altHalfSeq_eq]
    have hpow : (64 : ℝ) ≤ (2 : ℝ) ^ n := by
      have h2 : (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      linarith
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith
  have htri : |altHalfSeq n - 1 / 10| ≤ |altHalfSeq n| + |(1 : ℝ) / 10| :=
    abs_sub (altHalfSeq n) (1 / 10)
  have h10 : |(1 : ℝ) / 10| = 1 / 10 := by norm_num
  rw [h10] at htri
  linarith

/-- Refutation of the universal positive-`p` threshold claim that `ε < 2 * |1 / 4 - p|` forces
infinitely many violations `¬ realS (altHalfSeq n) (altHalfSeq n) p < ε`. -/
theorem not_forall_altHalfSeq_not_eventually_lt_pos :
    ¬ (∀ p : ℝ, 0 < p → ∀ ε : ℝ, 0 < ε → ε < 2 * |1 / 4 - p| →
      ∀ k : ℕ, ∃ n ≥ k, ¬ realS (altHalfSeq n) (altHalfSeq n) p < ε) := by
  intro h
  obtain ⟨hp, hεpos, hεlt, hbound⟩ := altHalfSeq_eventually_lt_at_one_tenth
  obtain ⟨n, hn, hnot⟩ := h (1 / 10) hp (1 / 4) hεpos hεlt 6
  exact hnot (hbound n hn)

/-- At `p = -1 / 10` and `ε = 1 / 2`, `p < 0`, `0 < ε < 2 * |-1 / 2 - p|`, and
`realS (altHalfSeq n) (altHalfSeq n) (-1 / 10) < 1 / 2` holds for every `n ≥ 3`. -/
theorem altHalfSeq_eventually_lt_at_neg_one_tenth :
    (-1 / 10 : ℝ) < 0 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 2 * |-1 / 2 - (-1 / 10 : ℝ)| ∧
      ∀ n ≥ 3, realS (altHalfSeq n) (altHalfSeq n) (-1 / 10) < 1 / 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun n hn ↦ ?_⟩
  rw [realS_self_eq]
  have habs_le : |altHalfSeq n| ≤ 1 / 8 := by
    rw [abs_altHalfSeq_eq]
    have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ n := by
      have h2 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      linarith
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith
  have htri : |altHalfSeq n - (-1 / 10)| ≤ |altHalfSeq n| + |(-1 : ℝ) / 10| :=
    abs_sub (altHalfSeq n) (-1 / 10)
  have h10 : |(-1 : ℝ) / 10| = 1 / 10 := by norm_num
  rw [h10] at htri
  linarith

/-- Refutation of the universal negative-`p` threshold claim that `ε < 2 * |-1 / 2 - p|` forces
infinitely many violations `¬ realS (altHalfSeq n) (altHalfSeq n) p < ε`. -/
theorem not_forall_altHalfSeq_not_eventually_lt_neg :
    ¬ (∀ p : ℝ, p < 0 → ∀ ε : ℝ, 0 < ε → ε < 2 * |-1 / 2 - p| →
      ∀ k : ℕ, ∃ n ≥ k, ¬ realS (altHalfSeq n) (altHalfSeq n) p < ε) := by
  intro h
  obtain ⟨hp, hεpos, hεlt, hbound⟩ := altHalfSeq_eventually_lt_at_neg_one_tenth
  obtain ⟨n, hn, hnot⟩ := h (-1 / 10) hp (1 / 2) hεpos hεlt 3
  exact hnot (hbound n hn)

/-! ### Non-Uniqueness of Rough Limit Points -/

/-- Both `1` and `-1` belong to the `4`-limit set of `altHalfSeq` under `realS`, demonstrating
non-uniqueness of $r$-limit points in an $S$-metric space. -/
theorem altHalfSeq_non_uniqueness :
    (1 : ℝ) ∈ roughLimitSet realS 4 altHalfSeq ∧
      (-1 : ℝ) ∈ roughLimitSet realS 4 altHalfSeq ∧ (1 : ℝ) ≠ -1 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [mem_roughLimitSet_iff]
    have h1 : RoughConvergesTo realS (2 * |-1 / 2 - (1 : ℝ)| + 1) altHalfSeq 1 :=
      roughConvergesTo_altHalfSeq_of_ge_one 1 le_rfl
    have hr : (2 * |-1 / 2 - (1 : ℝ)| + 1) ≤ 4 := by norm_num
    exact h1.mono hr
  · rw [mem_roughLimitSet_iff]
    have hm1 : RoughConvergesTo realS (2 * |1 / 4 - (-1 : ℝ)| + 1) altHalfSeq (-1) :=
      roughConvergesTo_altHalfSeq_of_le_neg_one (-1) le_rfl
    have hr : (2 * |1 / 4 - (-1 : ℝ)| + 1) ≤ 4 := by norm_num
    exact hm1.mono hr

/-- Existence of an $S$-metric space, roughness degree `r`, sequence, and two distinct $r$-limit
points. -/
theorem exists_roughConvergesTo_ne :
    ∃ (S : ℝ → ℝ → ℝ → ℝ) (r : ℝ) (xseq : ℕ → ℝ) (p₁ p₂ : ℝ),
      SMetric.IsSMetric S ∧
        RoughConvergesTo S r xseq p₁ ∧ RoughConvergesTo S r xseq p₂ ∧ p₁ ≠ p₂ :=
  ⟨realS, 4, altHalfSeq, 1, -1, isSMetric_realS,
    altHalfSeq_non_uniqueness.1, altHalfSeq_non_uniqueness.2.1, altHalfSeq_non_uniqueness.2.2⟩

/-! ### Example 3.1: `x_n = (-1)^n` -/

/-- For every `n : ℕ` and `p : ℝ`, `realS ((-1 : ℝ) ^ n) ((-1 : ℝ) ^ n) p` equals either
`2 * |1 + p|` or `2 * |1 - p|`. -/
theorem realS_negOnePow_eq_two_mul_or (n : ℕ) (p : ℝ) :
    realS ((-1 : ℝ) ^ n) ((-1 : ℝ) ^ n) p = 2 * |1 + p| ∨
      realS ((-1 : ℝ) ^ n) ((-1 : ℝ) ^ n) p = 2 * |1 - p| := by
  rw [realS_self_eq]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · right
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  · left
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one,
      show (-1 : ℝ) - p = -(1 + p) by ring, abs_neg]

/-- For `ε < min (2 * |1 + p|) (2 * |1 - p|)`, the inequality
`realS ((-1 : ℝ) ^ n) ((-1 : ℝ) ^ n) p < ε` fails for infinitely many `n`. -/
theorem negOnePow_not_eventually_lt_of_lt_min (p : ℝ) {ε : ℝ}
    (hε : ε < min (2 * |1 + p|) (2 * |1 - p|)) :
    ∀ k : ℕ, ∃ n ≥ k, ¬ realS ((-1 : ℝ) ^ n) ((-1 : ℝ) ^ n) p < ε := by
  intro k
  refine ⟨k, le_rfl, ?_⟩
  rcases realS_negOnePow_eq_two_mul_or k p with h | h
  · rw [h]; linarith [min_le_left (2 * |1 + p|) (2 * |1 - p|)]
  · rw [h]; linarith [min_le_right (2 * |1 + p|) (2 * |1 - p|)]

/-- The sequence `n ↦ (-1 : ℝ) ^ n` does not `0`-converge with respect to `realS` to any
`p : ℝ`. -/
theorem not_roughConvergesTo_zero_negOnePow (p : ℝ) :
    ¬ RoughConvergesTo realS 0 (fun n : ℕ ↦ (-1 : ℝ) ^ n) p := by
  intro hconv
  obtain ⟨k, hk⟩ := hconv 1 one_pos
  rcases le_or_gt 0 p with hp | hp
  · have hlt := hk (2 * k + 1) (by omega)
    have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    dsimp only at hlt
    rw [realS_self_eq, hpow, show (-1 : ℝ) - p = -(1 + p) by ring, abs_neg,
      abs_of_nonneg (by linarith)] at hlt
    linarith
  · have hlt := hk (2 * k) (by omega)
    have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by
      rw [pow_mul, neg_one_sq, one_pow]
    dsimp only at hlt
    rw [realS_self_eq, hpow, abs_of_nonneg (by linarith)] at hlt
    linarith

/-- For any `p : ℝ` and `ε > 0`, every `n : ℕ` satisfies
`realS ((-1 : ℝ) ^ n) ((-1 : ℝ) ^ n) p < max (2 * |1 + p|) (2 * |1 - p|) + ε`. -/
theorem realS_negOnePow_lt_max_add (p : ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    realS ((-1 : ℝ) ^ n) ((-1 : ℝ) ^ n) p < max (2 * |1 + p|) (2 * |1 - p|) + ε := by
  rcases realS_negOnePow_eq_two_mul_or n p with h | h
  · rw [h]; linarith [le_max_left (2 * |1 + p|) (2 * |1 - p|)]
  · rw [h]; linarith [le_max_right (2 * |1 + p|) (2 * |1 - p|)]

/-- For every `p : ℝ`, the sequence `n ↦ (-1 : ℝ) ^ n` is
`max (2 * |1 + p|) (2 * |1 - p|)`-convergent to `p` with respect to `realS`. -/
theorem roughConvergesTo_negOnePow (p : ℝ) :
    RoughConvergesTo realS (max (2 * |1 + p|) (2 * |1 - p|)) (fun n : ℕ ↦ (-1 : ℝ) ^ n) p :=
  fun _ hε ↦ ⟨0, fun n _ ↦ realS_negOnePow_lt_max_add p hε n⟩

/-- For every `p : ℝ`, the sequence `n ↦ (-1 : ℝ) ^ n` is
`max (2 * |1 + p|) (2 * |1 - p|)`-convergent with respect to `realS`. -/
theorem isRoughConvergent_negOnePow (p : ℝ) :
    IsRoughConvergent realS (max (2 * |1 + p|) (2 * |1 - p|)) (fun n : ℕ ↦ (-1 : ℝ) ^ n) :=
  ⟨p, roughConvergesTo_negOnePow p⟩

end Papers.arxiv_2204_04696
