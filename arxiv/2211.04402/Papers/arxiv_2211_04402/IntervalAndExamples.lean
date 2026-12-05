module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Skala, "Summation Problem Revisited
   -- More Robust Computation", arXiv:2211.04402, https://arxiv.org/abs/2211.04402. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.SetLike.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Interval Arithmetic, Rump's Cancellation Example, and Benchmark Summation Identities

Formalizes Sections 2 (Eqs. (1)–(7)), 3.1 (closed interval arithmetic), and 6 (Eqs. (13)–(21))
of Vaclav Skala, *Summation Problem Revisited -- More Robust Computation* (`arXiv:2211.04402`).

## Main definitions

- `Papers.«arxiv-2211.04402».RealInterval`: Closed bounded real intervals `[lo, hi]` with
  addition, subtraction, multiplication, and zero-avoiding division.
- `Papers.«arxiv-2211.04402».rumpPoly`: Rump's benchmark polynomial (Eq. (6)).
- `Papers.«arxiv-2211.04402».extendedRosenbrock`: Extended Rosenbrock test function (Eq. (20)).

## Main results

- Soundness and tightness of interval addition, subtraction, multiplication, and division
  (`add_mem_add`, `sub_mem_sub`, `mul_mem_mul`, `div_mem_div`), together with the counterexample
  `interval_div_zero_in_denom_counterexample` showing that `0 ∉ [c, d]` (not merely `y ≠ 0`) is
  required for interval division (`paper.md:210-212`).
- Exact evaluation of Rump's polynomial (`rumpPoly_eval`, `rumpPoly_mem_forty_digit_interval`,
  Eqs. (6)–(7)) and reversal invariance of exact harmonic sums (`harmonic_sum_reverse`,
  Eqs. (4)–(5)).
- Exact closed forms and limits for all Section 6 test summations (Eqs. (13)–(21)).
-/

public section

namespace Papers.arxiv_2211_04402

open Finset Filter Topology

/-! ### Section 3.1: Closed Real Interval Arithmetic -/

/-- A closed bounded real interval `[lo, hi]` with `lo ≤ hi`, representing rounding uncertainty
in Section 3.1 (`paper.md:202-214`). -/
@[ext]
structure RealInterval where
  /-- Lower endpoint of the interval. -/
  lo : ℝ
  /-- Upper endpoint of the interval. -/
  hi : ℝ
  /-- Ordering invariant `lo ≤ hi`. -/
  le : lo ≤ hi

namespace RealInterval

instance : SetLike RealInterval ℝ where
  coe I := Set.Icc I.lo I.hi
  coe_injective I J h := by
    dsimp only at h
    have hlo : I.lo = J.lo := by
      have h1 : I.lo ∈ Set.Icc J.lo J.hi := h ▸ Set.left_mem_Icc.mpr I.le
      have h2 : J.lo ∈ Set.Icc I.lo I.hi := h.symm ▸ Set.left_mem_Icc.mpr J.le
      exact le_antisymm h2.1 h1.1
    have hhi : I.hi = J.hi := by
      have h1 : I.hi ∈ Set.Icc J.lo J.hi := h ▸ Set.right_mem_Icc.mpr I.le
      have h2 : J.hi ∈ Set.Icc I.lo I.hi := h.symm ▸ Set.right_mem_Icc.mpr J.le
      exact le_antisymm h1.2 h2.2
    exact RealInterval.ext hlo hhi

/-- Membership characterization for `RealInterval`. -/
theorem mem_iff {I : RealInterval} {x : ℝ} : x ∈ I ↔ I.lo ≤ x ∧ x ≤ I.hi := by rfl

/-- The lower endpoint belongs to the interval. -/
theorem lo_mem (I : RealInterval) : I.lo ∈ I := ⟨le_rfl, I.le⟩

/-- The upper endpoint belongs to the interval. -/
theorem hi_mem (I : RealInterval) : I.hi ∈ I := ⟨I.le, le_rfl⟩

/-- If `0 ∉ I`, then either `0 < I.lo` or `I.hi < 0`. -/
theorem zero_not_mem_iff {I : RealInterval} : (0 : ℝ) ∉ I ↔ 0 < I.lo ∨ I.hi < 0 := by
  constructor
  · intro h0
    by_contra h
    push Not at h
    exact h0 ⟨h.1, h.2⟩
  · rintro (hpos | hneg) ⟨hlo, hhi⟩ <;> linarith

/-- Every element of a zero-avoiding interval is nonzero. -/
theorem ne_zero_of_mem {I : RealInterval} (h0 : (0 : ℝ) ∉ I) {x : ℝ} (hx : x ∈ I) : x ≠ 0 := by
  rintro rfl
  exact h0 hx

/-- Interval addition `[a, b] + [c, d] = [a + c, b + d]` (`paper.md:204`). -/
noncomputable def add (I J : RealInterval) : RealInterval where
  lo := I.lo + J.lo
  hi := I.hi + J.hi
  le := add_le_add I.le J.le

/-- Lower endpoint of interval addition. -/
@[simp] theorem add_lo (I J : RealInterval) : (I.add J).lo = I.lo + J.lo := by rfl

/-- Upper endpoint of interval addition. -/
@[simp] theorem add_hi (I J : RealInterval) : (I.add J).hi = I.hi + J.hi := by rfl

/-- Interval subtraction `[a, b] - [c, d] = [a - d, b - c]` (`paper.md:205`). -/
noncomputable def sub (I J : RealInterval) : RealInterval where
  lo := I.lo - J.hi
  hi := I.hi - J.lo
  le := sub_le_sub I.le J.le

/-- Lower endpoint of interval subtraction. -/
@[simp] theorem sub_lo (I J : RealInterval) : (I.sub J).lo = I.lo - J.hi := by rfl

/-- Upper endpoint of interval subtraction. -/
@[simp] theorem sub_hi (I J : RealInterval) : (I.sub J).hi = I.hi - J.lo := by rfl

private lemma min4_le_max4 (u₁ u₂ u₃ u₄ : ℝ) :
    min (min u₁ u₂) (min u₃ u₄) ≤ max (max u₁ u₂) (max u₃ u₄) :=
  le_trans (le_trans (min_le_left _ _) (min_le_left _ _))
    (le_trans (le_max_left _ _) (le_max_left _ _))

/-- Interval multiplication `[a, b] × [c, d]` using the four corner products
(`paper.md:206-209`). -/
noncomputable def mul (I J : RealInterval) : RealInterval where
  lo := min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))
  hi := max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))
  le := min4_le_max4 _ _ _ _

/-- Lower endpoint of interval multiplication. -/
@[simp] theorem mul_lo (I J : RealInterval) :
    (I.mul J).lo = min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) := by
  rfl

/-- Upper endpoint of interval multiplication. -/
@[simp] theorem mul_hi (I J : RealInterval) :
    (I.mul J).hi = max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) := by
  rfl

/-- Interval division `[a, b] / [c, d]` for a denominator interval avoiding zero
(`paper.md:210-213`, with the required hypothesis `0 ∉ J`). -/
noncomputable def div (I J : RealInterval) : RealInterval where
  lo := min (min (I.lo / J.lo) (I.lo / J.hi)) (min (I.hi / J.lo) (I.hi / J.hi))
  hi := max (max (I.lo / J.lo) (I.lo / J.hi)) (max (I.hi / J.lo) (I.hi / J.hi))
  le := min4_le_max4 _ _ _ _

/-- Lower endpoint of interval division. -/
@[simp] theorem div_lo (I J : RealInterval) :
    (I.div J).lo = min (min (I.lo / J.lo) (I.lo / J.hi)) (min (I.hi / J.lo) (I.hi / J.hi)) := by
  rfl

/-- Upper endpoint of interval division. -/
@[simp] theorem div_hi (I J : RealInterval) :
    (I.div J).hi = max (max (I.lo / J.lo) (I.lo / J.hi)) (max (I.hi / J.lo) (I.hi / J.hi)) := by
  rfl

/-- Soundness of interval addition (`paper.md:204`). -/
theorem add_mem_add {I J : RealInterval} {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) :
    x + y ∈ I.add J :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

/-- Soundness of interval subtraction (`paper.md:205`). -/
theorem sub_mem_sub {I J : RealInterval} {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) :
    x - y ∈ I.sub J :=
  ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

private lemma mul_between_endpoints {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hx1 : min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
    rcases le_total 0 y with hy0 | hy0
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx.1 hy0),
        le_trans (mul_le_mul_of_nonneg_right hx.2 hy0) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx.2 hy0),
        le_trans (mul_le_mul_of_nonpos_right hx.1 hy0) (le_max_left _ _)⟩
  have ha : min (a * c) (a * d) ≤ a * y ∧ a * y ≤ max (a * c) (a * d) := by
    rcases le_total 0 a with ha0 | ha0
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 ha0),
        le_trans (mul_le_mul_of_nonneg_left hy.2 ha0) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 ha0),
        le_trans (mul_le_mul_of_nonpos_left hy.1 ha0) (le_max_left _ _)⟩
  have hb : min (b * c) (b * d) ≤ b * y ∧ b * y ≤ max (b * c) (b * d) := by
    rcases le_total 0 b with hb0 | hb0
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 hb0),
        le_trans (mul_le_mul_of_nonneg_left hy.2 hb0) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 hb0),
        le_trans (mul_le_mul_of_nonpos_left hy.1 hb0) (le_max_left _ _)⟩
  constructor
  · exact le_trans (min_le_min ha.1 hb.1) hx1.1
  · exact le_trans hx1.2 (max_le_max ha.2 hb.2)

/-- Soundness of interval multiplication (`paper.md:206-209`). -/
theorem mul_mem_mul {I J : RealInterval} {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) :
    x * y ∈ I.mul J :=
  mul_between_endpoints hx hy

/-- Soundness of interval division when `0 ∉ J` (repaired form of `paper.md:210-213`). -/
theorem div_mem_div {I J : RealInterval} (h0 : (0 : ℝ) ∉ J) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ J) : x / y ∈ I.div J := by
  have hinv : J.hi⁻¹ ≤ y⁻¹ ∧ y⁻¹ ≤ J.lo⁻¹ := by
    rcases zero_not_mem_iff.mp h0 with hpos | hneg
    · have hy_pos : 0 < y := lt_of_lt_of_le hpos hy.1
      have hd_pos : 0 < J.hi := lt_of_lt_of_le hpos J.le
      exact ⟨(inv_le_inv₀ hd_pos hy_pos).mpr hy.2, (inv_le_inv₀ hy_pos hpos).mpr hy.1⟩
    · have hy_neg : y < 0 := lt_of_le_of_lt hy.2 hneg
      have hc_neg : J.lo < 0 := lt_of_le_of_lt J.le hneg
      exact ⟨(inv_le_inv_of_neg hneg hy_neg).mpr hy.2, (inv_le_inv_of_neg hy_neg hc_neg).mpr hy.1⟩
  have hmul := mul_between_endpoints hx hinv
  rw [mem_iff, div_lo, div_hi]
  simpa only [div_eq_mul_inv, min_comm (I.lo * J.hi⁻¹), min_comm (I.hi * J.hi⁻¹),
    max_comm (I.lo * J.hi⁻¹), max_comm (I.hi * J.hi⁻¹)] using hmul

/-- Tightness of the lower bound of interval multiplication. -/
theorem exists_mul_eq_lo (I J : RealInterval) :
    ∃ x ∈ I, ∃ y ∈ J, x * y = (I.mul J).lo := by
  simp only [mul_lo]
  rcases min_choice (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) with
    h | h <;> rw [h]
  · rcases min_choice (I.lo * J.lo) (I.lo * J.hi) with h' | h' <;> rw [h']
    · exact ⟨I.lo, I.lo_mem, J.lo, J.lo_mem, rfl⟩
    · exact ⟨I.lo, I.lo_mem, J.hi, J.hi_mem, rfl⟩
  · rcases min_choice (I.hi * J.lo) (I.hi * J.hi) with h' | h' <;> rw [h']
    · exact ⟨I.hi, I.hi_mem, J.lo, J.lo_mem, rfl⟩
    · exact ⟨I.hi, I.hi_mem, J.hi, J.hi_mem, rfl⟩

/-- Tightness of the upper bound of interval multiplication. -/
theorem exists_mul_eq_hi (I J : RealInterval) :
    ∃ x ∈ I, ∃ y ∈ J, x * y = (I.mul J).hi := by
  simp only [mul_hi]
  rcases max_choice (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) with
    h | h <;> rw [h]
  · rcases max_choice (I.lo * J.lo) (I.lo * J.hi) with h' | h' <;> rw [h']
    · exact ⟨I.lo, I.lo_mem, J.lo, J.lo_mem, rfl⟩
    · exact ⟨I.lo, I.lo_mem, J.hi, J.hi_mem, rfl⟩
  · rcases max_choice (I.hi * J.lo) (I.hi * J.hi) with h' | h' <;> rw [h']
    · exact ⟨I.hi, I.hi_mem, J.lo, J.lo_mem, rfl⟩
    · exact ⟨I.hi, I.hi_mem, J.hi, J.hi_mem, rfl⟩

/-- Tightness of the lower bound of interval division. -/
theorem exists_div_eq_lo (I J : RealInterval) :
    ∃ x ∈ I, ∃ y ∈ J, x / y = (I.div J).lo := by
  simp only [div_lo]
  rcases min_choice (min (I.lo / J.lo) (I.lo / J.hi)) (min (I.hi / J.lo) (I.hi / J.hi)) with
    h | h <;> rw [h]
  · rcases min_choice (I.lo / J.lo) (I.lo / J.hi) with h' | h' <;> rw [h']
    · exact ⟨I.lo, I.lo_mem, J.lo, J.lo_mem, rfl⟩
    · exact ⟨I.lo, I.lo_mem, J.hi, J.hi_mem, rfl⟩
  · rcases min_choice (I.hi / J.lo) (I.hi / J.hi) with h' | h' <;> rw [h']
    · exact ⟨I.hi, I.hi_mem, J.lo, J.lo_mem, rfl⟩
    · exact ⟨I.hi, I.hi_mem, J.hi, J.hi_mem, rfl⟩

/-- Tightness of the upper bound of interval division. -/
theorem exists_div_eq_hi (I J : RealInterval) :
    ∃ x ∈ I, ∃ y ∈ J, x / y = (I.div J).hi := by
  simp only [div_hi]
  rcases max_choice (max (I.lo / J.lo) (I.lo / J.hi)) (max (I.hi / J.lo) (I.hi / J.hi)) with
    h | h <;> rw [h]
  · rcases max_choice (I.lo / J.lo) (I.lo / J.hi) with h' | h' <;> rw [h']
    · exact ⟨I.lo, I.lo_mem, J.lo, J.lo_mem, rfl⟩
    · exact ⟨I.lo, I.lo_mem, J.hi, J.hi_mem, rfl⟩
  · rcases max_choice (I.hi / J.lo) (I.hi / J.hi) with h' | h' <;> rw [h']
    · exact ⟨I.hi, I.hi_mem, J.lo, J.lo_mem, rfl⟩
    · exact ⟨I.hi, I.hi_mem, J.hi, J.hi_mem, rfl⟩

end RealInterval

/-- Counterexample showing that Section 3.1's literal condition `y ≠ 0` (`paper.md:210-213`)
is insufficient for the interval division enclosure when `0 ∈ [c, d]`: taking `I = [1, 1]`,
`J = [-1, 1]`, `x = 1 ∈ I`, and `y = 1 / 2 ∈ J` gives `y ≠ 0` yet `x / y = 2 ∉ I.div J`. -/
theorem interval_div_zero_in_denom_counterexample :
    ∃ (I J : RealInterval) (x y : ℝ),
      x ∈ I ∧ y ∈ J ∧ y ≠ 0 ∧ x / y ∉ I.div J := by
  refine ⟨⟨1, 1, by norm_num⟩, ⟨-1, 1, by norm_num⟩, 1, 1 / 2, ?_, ?_, ?_, ?_⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · norm_num
  · intro hmem
    have hhi : (1 : ℝ) / (1 / 2) ≤ (RealInterval.div ⟨1, 1, by norm_num⟩
        ⟨-1, 1, by norm_num⟩).hi := hmem.2
    simp only [RealInterval.div_hi] at hhi
    norm_num at hhi

/-- Non-degenerate joint-hypothesis witness for `RealInterval.div_mem_div`. -/
theorem realInterval_div_nonvacuity :
    ∃ (I J : RealInterval) (x y : ℝ),
      I.lo < I.hi ∧ J.lo < J.hi ∧ (0 : ℝ) ∉ J ∧ x ∈ I ∧ y ∈ J ∧ x / y ∈ I.div J := by
  let I : RealInterval := ⟨2, 5, by norm_num⟩
  let J : RealInterval := ⟨1, 4, by norm_num⟩
  have h0 : (0 : ℝ) ∉ J := RealInterval.zero_not_mem_iff.mpr (Or.inl (by norm_num))
  have hx : (3 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hy : (2 : ℝ) ∈ J := ⟨by norm_num, by norm_num⟩
  exact ⟨I, J, 3, 2, by norm_num, by norm_num, h0, hx, hy,
    RealInterval.div_mem_div h0 hx hy⟩

/-! ### Section 2: Summation Examples and Rump's Polynomial (Eqs. (2)–(7)) -/

/-- Exact real value of summing `n` copies of `1 / n` for `n ≠ 0` (generalizing Eqs. (2)–(3)). -/
theorem sum_Icc_const_inv {n : ℕ} (hn : n ≠ 0) :
    ∑ _i ∈ Icc 1 n, ((n : ℝ))⁻¹ = 1 := by
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  exact mul_inv_cancel₀ hn'

/-- Exact evaluation of Eq. (2) (`paper.md:68`): `∑_{i=1}^{10^3} 10^{-3} = 1`. -/
theorem sum_eq2_exact : ∑ _i ∈ Icc 1 (10 ^ 3), ((10 : ℝ) ^ (3 : ℕ))⁻¹ = 1 := by
  have h := sum_Icc_const_inv (n := 10 ^ 3) (by positivity)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- Exact evaluation of Eq. (3) (`paper.md:74`): `∑_{i=1}^{10^4} 10^{-4} = 1`. -/
theorem sum_eq3_exact : ∑ _i ∈ Icc 1 (10 ^ 4), ((10 : ℝ) ^ (4 : ℕ))⁻¹ = 1 := by
  have h := sum_Icc_const_inv (n := 10 ^ 4) (by positivity)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- Exact reversal invariance of the harmonic sum (Eqs. (4)–(5), `paper.md:80-87`):
forward and reverse summation coincide in exact real arithmetic. -/
theorem harmonic_sum_reverse (n : ℕ) :
    ∑ i ∈ Icc 1 n, (i : ℝ)⁻¹ = ∑ i ∈ Icc 1 n, ((n + 1 - i : ℕ) : ℝ)⁻¹ := by
  refine Finset.sum_nbij (fun i ↦ n + 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_Icc] at hi ⊢
    omega
  · intro i hi j hj hij
    dsimp only at hij
    have hi' : 1 ≤ i ∧ i ≤ n := Finset.mem_Icc.mp hi
    have hj' : 1 ≤ j ∧ j ≤ n := Finset.mem_Icc.mp hj
    omega
  · intro j hj
    have hj' : 1 ≤ j ∧ j ≤ n := Finset.mem_Icc.mp hj
    refine ⟨n + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    dsimp only
    omega
  · intro i hi
    have hi' : 1 ≤ i ∧ i ≤ n := Finset.mem_Icc.mp hi
    congr 2
    omega

/-- Rump's benchmark polynomial from Eq. (6) (`paper.md:99-103`):
`f(x, y) = 333.75 y^6 + x^2 (11 x^2 y^2 - y^6 - 121 y^4 - 2) + 5.5 y^8 + x / (2 y)`. -/
noncomputable def rumpPoly (x y : ℝ) : ℝ :=
  (33375 / 100 : ℝ) * y ^ 6 +
    x ^ 2 * (11 * x ^ 2 * y ^ 2 - y ^ 6 - 121 * y ^ 4 - 2) +
    (55 / 10 : ℝ) * y ^ 8 + x / (2 * y)

/-- Exact evaluation of Rump's polynomial at `(77617, 33096)` (Eq. (7), `paper.md:135`):
`f(77617, 33096) = -2 + 77617 / (2 * 33096) = -54767 / 66192`. -/
theorem rumpPoly_eval :
    rumpPoly 77617 33096 = -2 + (77617 : ℝ) / (2 * 33096) ∧
      rumpPoly 77617 33096 = -(54767 : ℝ) / 66192 := by
  unfold rumpPoly
  constructor <;> norm_num

/-- Verification that the exact value of `rumpPoly 77617 33096` lies in the 40-digit enclosure
interval stated in Section 2 (`paper.md:118-121`). -/
theorem rumpPoly_mem_forty_digit_interval :
    rumpPoly 77617 33096 ∈
      Set.Icc (-(827396059946821368141165095479816292005 : ℝ) / 10 ^ 39)
        (-(827396059946821368141165095479816291986 : ℝ) / 10 ^ 39) := by
  rw [rumpPoly_eval.2]
  constructor <;> norm_num

/-! ### Section 6: Experimental Test Summation Identities (Eqs. (13)–(21)) -/

/-- Closed form of the arithmetic sum `∑_{i=1}^n i = n(n+1)/2` (Eq. (13), `paper.md:498`). -/
theorem sum_Icc_id_real (n : ℕ) :
    ∑ i ∈ Icc 1 n, (i : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
      ext x; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp)]
    rw [ih]
    push_cast
    ring

/-- Closed form of the sum of cubes `∑_{i=1}^n i^3 = n^2(n+1)^2/4` (Eq. (14), `paper.md:499`). -/
theorem sum_Icc_cube_real (n : ℕ) :
    ∑ i ∈ Icc 1 n, (i : ℝ) ^ 3 = (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 / 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
      ext x; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp)]
    rw [ih]
    push_cast
    ring

/-- Closed form of the sum of squares `∑_{i=1}^n i^2 = n(n+1)(2n+1)/6`, used for Eq. (19). -/
theorem sum_Icc_sq_real (n : ℕ) :
    ∑ i ∈ Icc 1 n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
      ext x; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp)]
    rw [ih]
    push_cast
    ring

/-- Exponential series identity `∑_{k=0}^∞ 1 / k! = e` (Eqs. (15) and (18), `paper.md:500,516`). -/
theorem hasSum_inv_factorial_one :
    HasSum (fun k : ℕ ↦ ((k.factorial : ℝ))⁻¹) (Real.exp 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (1 : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa only [one_pow, one_div] using h

/-- Logarithmic telescoping sum `∑_{i=1}^n (ln(i+2) - ln(i+1)) = ln(n+2) - ln(2)`
(Eq. (16), `paper.md:508-509`). -/
theorem sum_Icc_log_telescope (n : ℕ) :
    ∑ i ∈ Icc 1 n, (Real.log ((i : ℝ) + 2) - Real.log ((i : ℝ) + 1)) =
      Real.log ((n : ℝ) + 2) - Real.log 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
      ext x; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp), ih]
    have h1 : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    rw [h1]
    ring

/-- Partial-fraction telescoping sum `∑_{i=1}^n 1 / (i (i + 1)) = 1 - 1 / (n + 1)`
(Eq. (17), `paper.md:510-512`). -/
theorem sum_Icc_inv_mul_succ (n : ℕ) :
    ∑ i ∈ Icc 1 n, ((i : ℝ) * ((i : ℝ) + 1))⁻¹ =
      ∑ i ∈ Icc 1 n, ((i : ℝ)⁻¹ - ((i : ℝ) + 1)⁻¹) ∧
      ∑ i ∈ Icc 1 n, ((i : ℝ)⁻¹ - ((i : ℝ) + 1)⁻¹) = 1 - ((n : ℝ) + 1)⁻¹ := by
  constructor
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [mem_Icc] at hi; omega)
    have hi1 : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  · induction n with
    | zero => simp
    | succ k ih =>
      rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
        ext x; simp only [mem_Icc, mem_insert]; omega]
      rw [sum_insert (by simp), ih]
      push_cast
      ring

/-- Exact Riemann-sum identity from Eq. (19) (`paper.md:517-518`):
`∑_{i=1}^n 3 (1 + i / n)^2 / n = (3 / n) ∑_{i=1}^n (1 + 2 i / n + i^2 / n^2)`
`= 6 + 3 / n + 1 + 3 / (2 n) + 3 / (6 n^2)` for `n ≥ 1`. -/
theorem sum_Icc_riemann_sq {n : ℕ} (hn : n ≠ 0) :
    ∑ i ∈ Icc 1 n, (3 : ℝ) * (1 + (i : ℝ) / (n : ℝ)) ^ 2 * ((n : ℝ))⁻¹ =
      ((3 : ℝ) / (n : ℝ)) *
        ∑ i ∈ Icc 1 n, (1 + 2 * (i : ℝ) / (n : ℝ) + (i : ℝ) ^ 2 / (n : ℝ) ^ 2) ∧
    ((3 : ℝ) / (n : ℝ)) *
        ∑ i ∈ Icc 1 n, (1 + 2 * (i : ℝ) / (n : ℝ) + (i : ℝ) ^ 2 / (n : ℝ) ^ 2) =
      6 + 3 / (n : ℝ) + 1 + 3 / (2 * (n : ℝ)) + 3 / (6 * (n : ℝ) ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp
    ring
  · have hsplit :
        ∑ i ∈ Icc 1 n, (1 + 2 * (i : ℝ) / (n : ℝ) + (i : ℝ) ^ 2 / (n : ℝ) ^ 2) =
          (∑ _i ∈ Icc 1 n, (1 : ℝ)) +
            (2 / (n : ℝ)) * (∑ i ∈ Icc 1 n, (i : ℝ)) +
            (1 / (n : ℝ) ^ 2) * (∑ i ∈ Icc 1 n, (i : ℝ) ^ 2) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    rw [hsplit, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
      sum_Icc_id_real, sum_Icc_sq_real]
    field_simp
    ring

/-- The Riemann sum of Eq. (19) converges to `∫_1^2 3 x^2 dx = 7` as `n → ∞`. -/
theorem tendsto_sum_Icc_riemann_sq :
    Tendsto
      (fun n : ℕ ↦ ∑ i ∈ Icc 1 n, (3 : ℝ) * (1 + (i : ℝ) / (n : ℝ)) ^ 2 * ((n : ℝ))⁻¹)
      atTop (𝓝 7) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have htarget : Tendsto
      (fun n : ℕ ↦ (7 : ℝ) + (9 / 2 : ℝ) * ((1 : ℝ) / (n : ℝ)) +
        (1 / 2 : ℝ) * (((1 : ℝ) / (n : ℝ)) * ((1 : ℝ) / (n : ℝ))))
      atTop (𝓝 7) := by
    have ha : Tendsto (fun n : ℕ ↦ (7 : ℝ) + (9 / 2 : ℝ) * ((1 : ℝ) / (n : ℝ))) atTop (𝓝 7) := by
      simpa using (tendsto_const_nhds (x := (7 : ℝ))).add (tendsto_const_nhds.mul h1)
    have hb : Tendsto
        (fun n : ℕ ↦ (1 / 2 : ℝ) * (((1 : ℝ) / (n : ℝ)) * ((1 : ℝ) / (n : ℝ))))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (h1.mul h1)
    simpa using ha.add hb
  refine htarget.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  have h := sum_Icc_riemann_sq hn0
  rw [h.1, h.2]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  field_simp
  ring

/-- Extended Rosenbrock test function from Eq. (20) (`paper.md:519-524`), indexed on
`Fin (2 * m)` where `2 * i` corresponds to 1-based `2i - 1` and `2 * i + 1` corresponds to
1-based `2i`: `F(x) = ∑_{i=0}^{m-1} (100 (x_{2i+1} - x_{2i}^2)^2 + (1 - x_{2i+1})^2)`. -/
noncomputable def extendedRosenbrock {m : ℕ} (x : Fin (2 * m) → ℝ) : ℝ :=
  ∑ i : Fin m,
    (100 * (x ⟨2 * i.val + 1, by omega⟩ - (x ⟨2 * i.val, by omega⟩) ^ 2) ^ 2 +
      (1 - x ⟨2 * i.val + 1, by omega⟩) ^ 2)

/-- The extended Rosenbrock function is everywhere nonnegative. -/
theorem extendedRosenbrock_nonneg {m : ℕ} (x : Fin (2 * m) → ℝ) :
    0 ≤ extendedRosenbrock x := by
  unfold extendedRosenbrock
  exact Finset.sum_nonneg fun i _ ↦ by positivity

/-- The extended Rosenbrock function vanishes at the all-ones vector. -/
theorem extendedRosenbrock_ones (m : ℕ) :
    extendedRosenbrock (fun _ : Fin (2 * m) ↦ (1 : ℝ)) = 0 := by
  unfold extendedRosenbrock
  simp

/-- Exact zero-locus characterization of the extended Rosenbrock function (Eq. (20)):
`F(x) = 0` iff every even-indexed entry equals `1` and every odd-indexed entry equals `±1`. -/
theorem extendedRosenbrock_eq_zero_iff {m : ℕ} (x : Fin (2 * m) → ℝ) :
    extendedRosenbrock x = 0 ↔
      ∀ i : Fin m,
        x ⟨2 * i.val + 1, by omega⟩ = 1 ∧
          (x ⟨2 * i.val, by omega⟩ = 1 ∨ x ⟨2 * i.val, by omega⟩ = -1) := by
  unfold extendedRosenbrock
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ by positivity)]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    have h1 : (1 - x ⟨2 * i.val + 1, by omega⟩) ^ 2 = 0 := by nlinarith
    have h2 : (x ⟨2 * i.val + 1, by omega⟩ - (x ⟨2 * i.val, by omega⟩) ^ 2) ^ 2 = 0 := by
      nlinarith
    have hx1 : x ⟨2 * i.val + 1, by omega⟩ = 1 := by nlinarith
    have hx0sq : (x ⟨2 * i.val, by omega⟩) ^ 2 = 1 := by nlinarith
    have hx0 : x ⟨2 * i.val, by omega⟩ = 1 ∨ x ⟨2 * i.val, by omega⟩ = -1 := by
      have hfac : (x ⟨2 * i.val, by omega⟩ - 1) * (x ⟨2 * i.val, by omega⟩ + 1) = 0 := by
        nlinarith
      rcases mul_eq_zero.mp hfac with hm | hp
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    exact ⟨hx1, hx0⟩
  · intro h i _
    rcases h i with ⟨hx1, hx0 | hx0⟩ <;> rw [hx1, hx0] <;> norm_num

/-- Exact partial sum `∑_{i=1}^n 1 / ((2i - 1)(2i + 1)) = n / (2n + 1)` (for Eq. (21),
`paper.md:527`). -/
theorem sum_Icc_inv_odd_prod (n : ℕ) :
    ∑ i ∈ Icc 1 n, (((2 * (i : ℝ) - 1) * (2 * (i : ℝ) + 1)))⁻¹ =
      (n : ℝ) / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
      ext x; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp), ih]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (2 * ((k : ℝ) + 1) - 1) ≠ 0 := by linarith
    have h2 : (2 * ((k : ℝ) + 1) + 1) ≠ 0 := by linarith
    have h3 : (2 * (k : ℝ) + 1) ≠ 0 := by linarith
    push_cast
    field_simp
    ring

/-- Limit evaluation of Eq. (21) (`paper.md:527`):
`lim_{n → ∞} ∑_{i=1}^n 1 / ((2i - 1)(2i + 1)) = 1 / 2`. -/
theorem tendsto_sum_Icc_inv_odd_prod :
    Tendsto
      (fun n : ℕ ↦ ∑ i ∈ Icc 1 n, (((2 * (i : ℝ) - 1) * (2 * (i : ℝ) + 1)))⁻¹)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  simp_rw [sum_Icc_inv_odd_prod]
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hden : Tendsto (fun n : ℕ ↦ (2 : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add h1
  have hquot : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 + (1 : ℝ) / (n : ℝ))) atTop (𝓝 (1 / 2)) :=
    tendsto_const_nhds.div hden (by norm_num)
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

end Papers.arxiv_2211_04402
