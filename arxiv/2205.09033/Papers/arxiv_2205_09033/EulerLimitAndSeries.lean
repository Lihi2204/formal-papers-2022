module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Chakraborty, "A visual tour via the
   Definite Integration $\int_{a}^{b}\frac{1}{x}dx$", arXiv:2205.09033 (v3),
   https://arxiv.org/abs/2205.09033v3. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09033.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Generalizations of Euler's Limit and Visual Geometric Series

This module formalizes Section 2 (`Tour-1`) and Section 3 (`Tour-2`) of Bikash Chakraborty,
*"A visual tour via the Definite Integration $\int_{a}^{b}\frac{1}{x}dx$"* (`arXiv:2205.09033v3`).
In Section 2, the midpoint-tangent lower bound and secant-trapezoid upper bound from `Basic.lean`
are applied on `[A n, A (n + 1)]` and `[1, 1 + a n]` to obtain R. Farhadian's generalization of
Euler's limit (*The American Mathematical Monthly*, Vol. 129, 2022, No. 4, p. 384) and the
standard `(1 + a n) ^ (1 / a n) → exp 1` limit via the squeeze theorem, along with the classical
Euler limit specializations `((n + 1) / n) ^ n → exp 1` and `(1 + 1 / (n + 1)) ^ (n + 1) → exp 1`.
In Section 3, the equality `∫ t in 1..r, 1 / t = ∫ t in (1 / r)..1, 1 / t` and a 2D Tonelli area
decomposition of Figure 5 relate the complementary rectangles `[0, 1] × [1 / r, 1]` and
`[1, r] × [0, 1 / r]`, whose horizontal strip decomposition yields the geometric series sum
`∑' n, (1 / r) ^ n = r / (r - 1)` for `1 < r`.

## Main declarations

- `Papers.arxiv_2205_09033.midpoint_lt_log_rpow_ratio` and
  `Papers.arxiv_2205_09033.log_rpow_ratio_lt_trapezoid`: intermediate logarithmic sandwich
  `2 / (1 + A (n + 1) / A n) < log ((A (n + 1) / A n) ^ (A n / (A (n + 1) - A n)))` and
  `log ((A (n + 1) / A n) ^ (A n / (A (n + 1) - A n))) < (1 / 2) * (1 + A n / A (n + 1))`.
- `Papers.arxiv_2205_09033.farhadian_euler_limit_of_tendsto_div`: ratio-limit form of Theorem 1
  of `Tour-1`, showing `(A (n + 1) / A n) ^ (A n / (A (n + 1) - A n)) → exp 1` when
  `A (n + 1) / A n → 1`.
- `Papers.arxiv_2205_09033.farhadian_euler_limit`: Theorem 1 of `Tour-1` stated with
  `Asymptotics.IsEquivalent`, showing `(A (n + 1) / A n) ^ (A n / (A (n + 1) - A n)) → exp 1`
  for a strictly increasing positive sequence `A` with `(fun n ↦ A (n + 1)) ~[atTop] A`.
- `Papers.arxiv_2205_09033.tendsto_succ_div_rpow_self`: specialization of Theorem 1 to
  `A n = n + 1`, recovering `((n + 1) / n) ^ n → exp 1`.
- `Papers.arxiv_2205_09033.midpoint_lt_log_one_add`,
  `Papers.arxiv_2205_09033.log_one_add_lt_trapezoid`,
  `Papers.arxiv_2205_09033.tendsto_one_add_rpow_inv`, and
  `Papers.arxiv_2205_09033.tendsto_one_add_inv_rpow_self`: Remark 1 of `Tour-1`, proving the area
  sandwich on `[1, 1 + a n]`, `(1 + a n) ^ (1 / a n) → exp 1` as `a n → 0⁺`, and the
  specialization `(1 + 1 / (n + 1)) ^ (n + 1) → exp 1`.
- `Papers.arxiv_2205_09033.integral_one_div_one_to_r_eq_inv_r_to_one`,
  `Papers.arxiv_2205_09033.rect_upper_left_area_eq_lower_right`,
  `Papers.arxiv_2205_09033.hasSum_geometric_strip_area`,
  `Papers.arxiv_2205_09033.tsum_geometric_strip_area_eq`,
  `Papers.arxiv_2205_09033.hasSum_one_div_pow`, and
  `Papers.arxiv_2205_09033.tsum_one_div_pow_eq`: Section 3 (`Tour-2`), proving the equal area
  integrals, the complementary rectangle area equality via 2D Tonelli decomposition, the strip
  decomposition of `[1, r] × [0, 1 / r]`, and `∑' n, (1 / r) ^ n = r / (r - 1)` for `1 < r`.

## Source correspondence

- `Visual_tour_via_integration.tex`, Section 2 (`Tour-1`, lines 57–82): Euler's limit
  specialization (line 58), Theorem 1 (lines 59–62, 71), intermediate sandwich inequalities
  (lines 69–70), and Remark 1 with specialization (lines 72–82).
- `Visual_tour_via_integration.tex`, Section 3 (`Tour-2`, lines 84–95): equal area integrals
  (line 88), Figure 5 rectangle area equality (line 91), strip decomposition (lines 92–93), and
  geometric series sum (line 95).

## Formalization Notes

None for the results formalized in this file.
-/

public section

namespace Papers.arxiv_2205_09033

open Filter Topology
open scoped Asymptotics ENNReal

/-! ### Section 2 (`Tour-1`): Generalization of Euler's Limit -/

/-- Helper rewriting `Real.log ((y / x) ^ (x / (y - x)))` as `(x / (y - x)) * (log y - log x)`
for `0 < x < y`. -/
private lemma log_rpow_ratio_eq {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Real.log ((y / x) ^ (x / (y - x))) = (x / (y - x)) * (Real.log y - Real.log x) := by
  have hy : 0 < y := lt_trans hx hxy
  rw [Real.log_rpow (div_pos hy hx), Real.log_div (ne_of_gt hy) (ne_of_gt hx)]

/-- Lower bound in the intermediate sandwich inequality of Section 2 (`Tour-1`, lines 69–70):
for `0 < A n` and `A n < A (n + 1)`,
`2 / (1 + A (n + 1) / A n) < Real.log ((A (n + 1) / A n) ^ (A n / (A (n + 1) - A n)))`. -/
theorem midpoint_lt_log_rpow_ratio {A : ℕ → ℝ} {n : ℕ} (hA0 : 0 < A n)
    (hA01 : A n < A (n + 1)) :
    2 / (1 + A (n + 1) / A n) <
      Real.log ((A (n + 1) / A n) ^ (A n / (A (n + 1) - A n))) := by
  have hA1 : 0 < A (n + 1) := lt_trans hA0 hA01
  have hd : 0 < A (n + 1) - A n := sub_pos.mpr hA01
  have hsum : 0 < A n + A (n + 1) := add_pos hA0 hA1
  have hmid := midpoint_lt_log_sub_log hA0 hA01
  rw [log_rpow_ratio_eq hA0 hA01]
  have hmul :
      (A n / (A (n + 1) - A n)) * (2 / (A n + A (n + 1)) * (A (n + 1) - A n)) <
        (A n / (A (n + 1) - A n)) * (Real.log (A (n + 1)) - Real.log (A n)) :=
    mul_lt_mul_of_pos_left hmid (div_pos hA0 hd)
  have hid :
      (A n / (A (n + 1) - A n)) * (2 / (A n + A (n + 1)) * (A (n + 1) - A n)) =
        2 / (1 + A (n + 1) / A n) := by
    field_simp [ne_of_gt hA0, ne_of_gt hd, ne_of_gt hsum]
  rwa [hid] at hmul

/-- Upper bound in the intermediate sandwich inequality of Section 2 (`Tour-1`, lines 69–70):
for `0 < A n` and `A n < A (n + 1)`,
`Real.log ((A (n + 1) / A n) ^ (A n / (A (n + 1) - A n))) < (1 / 2) * (1 + A n / A (n + 1))`. -/
theorem log_rpow_ratio_lt_trapezoid {A : ℕ → ℝ} {n : ℕ} (hA0 : 0 < A n)
    (hA01 : A n < A (n + 1)) :
    Real.log ((A (n + 1) / A n) ^ (A n / (A (n + 1) - A n))) <
      (1 / 2) * (1 + A n / A (n + 1)) := by
  have hA1 : 0 < A (n + 1) := lt_trans hA0 hA01
  have hd : 0 < A (n + 1) - A n := sub_pos.mpr hA01
  have htrap := log_sub_log_lt_trapezoid hA0 hA01
  rw [log_rpow_ratio_eq hA0 hA01]
  have hmul :
      (A n / (A (n + 1) - A n)) * (Real.log (A (n + 1)) - Real.log (A n)) <
        (A n / (A (n + 1) - A n)) *
          ((1 / 2) * (1 / A n + 1 / A (n + 1)) * (A (n + 1) - A n)) :=
    mul_lt_mul_of_pos_left htrap (div_pos hA0 hd)
  have hid :
      (A n / (A (n + 1) - A n)) *
          ((1 / 2) * (1 / A n + 1 / A (n + 1)) * (A (n + 1) - A n)) =
        (1 / 2) * (1 + A n / A (n + 1)) := by
    field_simp [ne_of_gt hA0, ne_of_gt hA1, ne_of_gt hd]
  rwa [hid] at hmul

/-- Ratio-limit version of **Theorem 1** of `Tour-1` (R. Farhadian, *Amer. Math. Monthly* 129
(2022), no. 4, p. 384; `Visual_tour_via_integration.tex`, lines 59–62): if `A : ℕ → ℝ` is a
strictly increasing sequence of positive real numbers satisfying `A (n + 1) / A n → 1` as
`n → ∞`, then `(A (n + 1) / A n) ^ (A n / (A (n + 1) - A n)) → Real.exp 1`. -/
theorem farhadian_euler_limit_of_tendsto_div {A : ℕ → ℝ} (hpos : ∀ n, 0 < A n)
    (hmono : StrictMono A)
    (hasymp : Tendsto (fun n ↦ A (n + 1) / A n) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (A (n + 1) / A n) ^ (A n / (A (n + 1) - A n)))
      atTop (𝓝 (Real.exp 1)) := by
  have hlow : Tendsto (fun n ↦ 2 / (1 + A (n + 1) / A n)) atTop (𝓝 1) := by
    have hden : Tendsto (fun n ↦ 1 + A (n + 1) / A n) atTop (𝓝 (1 + 1)) :=
      tendsto_const_nhds.add hasymp
    have hdiv : Tendsto (fun n ↦ 2 / (1 + A (n + 1) / A n)) atTop (𝓝 (2 / (1 + 1))) :=
      tendsto_const_nhds.div hden (by norm_num)
    simpa [show (2 : ℝ) / (1 + 1) = 1 by norm_num] using hdiv
  have hinv_seq : (fun n ↦ A n / A (n + 1)) = fun n ↦ (A (n + 1) / A n)⁻¹ := by
    ext n
    rw [inv_div]
  have hhigh : Tendsto (fun n ↦ (1 / 2) * (1 + A n / A (n + 1))) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n ↦ A n / A (n + 1)) atTop (𝓝 (1⁻¹)) := by
      rw [hinv_seq]
      exact hasymp.inv₀ one_ne_zero
    have hsum : Tendsto (fun n ↦ 1 + A n / A (n + 1)) atTop (𝓝 (1 + 1⁻¹)) :=
      tendsto_const_nhds.add hinv
    have hmul := tendsto_const_nhds (x := (1 / 2 : ℝ)).mul hsum
    rwa [show (1 / 2 : ℝ) * (1 + 1⁻¹) = 1 by norm_num] at hmul
  have hlog :
      Tendsto (fun n ↦ Real.log ((A (n + 1) / A n) ^ (A n / (A (n + 1) - A n))))
        atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
      (fun n ↦ le_of_lt (midpoint_lt_log_rpow_ratio (hpos n) (hmono (Nat.lt_succ_self n))))
      (fun n ↦ le_of_lt (log_rpow_ratio_lt_trapezoid (hpos n) (hmono (Nat.lt_succ_self n))))
  have hexp :
      Tendsto (fun n ↦ Real.exp (Real.log ((A (n + 1) / A n) ^ (A n / (A (n + 1) - A n)))))
        atTop (𝓝 (Real.exp 1)) :=
    (Real.continuous_exp.tendsto 1).comp hlog
  refine hexp.congr fun n ↦ ?_
  exact Real.exp_log (Real.rpow_pos_of_pos (div_pos (hpos (n + 1)) (hpos n)) _)

/-- **Theorem 1** of `Tour-1` (R. Farhadian, *Amer. Math. Monthly* 129 (2022), no. 4, p. 384;
`Visual_tour_via_integration.tex`, lines 59–62): if `A : ℕ → ℝ` is a strictly increasing sequence
of positive real numbers satisfying `(fun n ↦ A (n + 1)) ~[atTop] A`, then
`(A (n + 1) / A n) ^ (A n / (A (n + 1) - A n)) → Real.exp 1`. -/
theorem farhadian_euler_limit {A : ℕ → ℝ} (hpos : ∀ n, 0 < A n) (hmono : StrictMono A)
    (hasymp : (fun n ↦ A (n + 1)) ~[atTop] A) :
    Tendsto (fun n ↦ (A (n + 1) / A n) ^ (A n / (A (n + 1) - A n)))
      atTop (𝓝 (Real.exp 1)) := by
  refine farhadian_euler_limit_of_tendsto_div hpos hmono ?_
  exact (Asymptotics.isEquivalent_iff_tendsto_one
    (Eventually.of_forall fun n ↦ ne_of_gt (hpos n))).mp hasymp

/-- Specialization of Theorem 1 (`Tour-1`, line 58) to `A n = (n : ℝ) + 1`, recovering Euler's
classical limit `((n + 1) / n) ^ n → Real.exp 1`. -/
theorem tendsto_succ_div_rpow_self :
    Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / (n : ℝ)) ^ (n : ℝ)) atTop (𝓝 (Real.exp 1)) := by
  let A : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hpos : ∀ n, 0 < A n := fun n ↦ by positivity
  have hmono : StrictMono A := fun m n hmn ↦ by dsimp only [A]; gcongr
  have hdiv : Tendsto (fun n ↦ A (n + 1) / A n) atTop (𝓝 1) := by
    have hid : (fun n : ℕ ↦ A (n + 1) / A n) = fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1) := by
      ext n
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [A]
      push_cast
      field_simp [hne]
    rw [hid]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hasymp : (fun n ↦ A (n + 1)) ~[atTop] A :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun n ↦ ne_of_gt (hpos n))).mpr hdiv
  have hlim := farhadian_euler_limit hpos hmono hasymp
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  refine hlim.congr fun n ↦ ?_
  dsimp only [A]
  push_cast
  rw [show (n : ℝ) + 1 + 1 - ((n : ℝ) + 1) = 1 by ring, div_one]

/-- Lower midpoint-tangent area inequality on `[1, 1 + a n]` in Remark 1 (`Tour-1`, line 80):
for `0 < a n`, `2 / (2 + a n) * a n < Real.log (1 + a n) - Real.log 1`. -/
theorem midpoint_lt_log_one_add {a : ℕ → ℝ} {n : ℕ} (ha : 0 < a n) :
    2 / (2 + a n) * a n < Real.log (1 + a n) - Real.log 1 := by
  have hmid := midpoint_lt_log_sub_log zero_lt_one (lt_add_of_pos_right 1 ha)
  have hid : 2 / (1 + (1 + a n)) * (1 + a n - 1) = 2 / (2 + a n) * a n := by
    ring
  rwa [hid] at hmid

/-- Upper secant-trapezoid area inequality on `[1, 1 + a n]` in Remark 1 (`Tour-1`, line 80):
for `0 < a n`, `Real.log (1 + a n) - Real.log 1 < (1 / 2) * (1 + 1 / (1 + a n)) * a n`. -/
theorem log_one_add_lt_trapezoid {a : ℕ → ℝ} {n : ℕ} (ha : 0 < a n) :
    Real.log (1 + a n) - Real.log 1 < (1 / 2) * (1 + 1 / (1 + a n)) * a n := by
  have htrap := log_sub_log_lt_trapezoid zero_lt_one (lt_add_of_pos_right 1 ha)
  have hid :
      (1 / 2) * (1 / 1 + 1 / (1 + a n)) * (1 + a n - 1) =
        (1 / 2) * (1 + 1 / (1 + a n)) * a n := by
    ring
  rwa [hid] at htrap

/-- **Remark 1** of `Tour-1` (`Visual_tour_via_integration.tex`, lines 72–82): if `a : ℕ → ℝ`
satisfies `0 < a n` for all `n` and `a n → 0` as `n → ∞`, then
`(1 + a n) ^ (1 / a n) → Real.exp 1`. -/
theorem tendsto_one_add_rpow_inv {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n)
    (htend : Tendsto a atTop (nhds 0)) :
    Tendsto (fun n ↦ (1 + a n) ^ (1 / a n)) atTop (nhds (Real.exp 1)) := by
  have hlow : Tendsto (fun n ↦ 2 / (2 + a n)) atTop (nhds 1) := by
    have hden : Tendsto (fun n ↦ 2 + a n) atTop (nhds (2 + 0)) :=
      tendsto_const_nhds.add htend
    have hdiv : Tendsto (fun n ↦ 2 / (2 + a n)) atTop (nhds (2 / (2 + 0))) :=
      tendsto_const_nhds.div hden (by norm_num)
    simpa [show (2 : ℝ) / (2 + 0) = 1 by norm_num] using hdiv
  have hhigh : Tendsto (fun n ↦ (1 / 2) * (1 + 1 / (1 + a n))) atTop (nhds 1) := by
    have hden : Tendsto (fun n ↦ 1 + a n) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add htend
    have hrec : Tendsto (fun n ↦ 1 / (1 + a n)) atTop (nhds (1 / (1 + 0))) :=
      tendsto_const_nhds.div hden (by norm_num)
    have hsum : Tendsto (fun n ↦ 1 + 1 / (1 + a n)) atTop (nhds (1 + 1 / (1 + 0))) :=
      tendsto_const_nhds.add hrec
    have hmul := tendsto_const_nhds (x := (1 / 2 : ℝ)).mul hsum
    rwa [show (1 / 2 : ℝ) * (1 + 1 / (1 + 0)) = 1 by norm_num] at hmul
  have hlog_le_low : ∀ n, 2 / (2 + a n) ≤ Real.log ((1 + a n) ^ (1 / a n)) := by
    intro n
    have ha := hpos n
    have h1a : 0 < 1 + a n := by linarith
    have hmid := midpoint_lt_log_one_add ha
    rw [Real.log_one, sub_zero] at hmid
    rw [Real.log_rpow h1a]
    have hmul : (1 / a n) * (2 / (2 + a n) * a n) < (1 / a n) * Real.log (1 + a n) :=
      mul_lt_mul_of_pos_left hmid (one_div_pos.mpr ha)
    have hid : (1 / a n) * (2 / (2 + a n) * a n) = 2 / (2 + a n) := by
      field_simp [ne_of_gt ha]
    rw [hid] at hmul
    exact le_of_lt hmul
  have hlog_le_high : ∀ n, Real.log ((1 + a n) ^ (1 / a n)) ≤ (1 / 2) * (1 + 1 / (1 + a n)) := by
    intro n
    have ha := hpos n
    have h1a : 0 < 1 + a n := by linarith
    have htrap := log_one_add_lt_trapezoid ha
    rw [Real.log_one, sub_zero] at htrap
    rw [Real.log_rpow h1a]
    have hmul :
        (1 / a n) * Real.log (1 + a n) <
          (1 / a n) * ((1 / 2) * (1 + 1 / (1 + a n)) * a n) :=
      mul_lt_mul_of_pos_left htrap (one_div_pos.mpr ha)
    have hid :
        (1 / a n) * ((1 / 2) * (1 + 1 / (1 + a n)) * a n) =
          (1 / 2) * (1 + 1 / (1 + a n)) := by
      field_simp [ne_of_gt ha]
    rw [hid] at hmul
    exact le_of_lt hmul
  have hlog : Tendsto (fun n ↦ Real.log ((1 + a n) ^ (1 / a n))) atTop (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh hlog_le_low hlog_le_high
  have hexp :
      Tendsto (fun n ↦ Real.exp (Real.log ((1 + a n) ^ (1 / a n)))) atTop (nhds (Real.exp 1)) :=
    (Real.continuous_exp.tendsto 1).comp hlog
  refine hexp.congr fun n ↦ ?_
  exact Real.exp_log (Real.rpow_pos_of_pos (by linarith [hpos n]) _)

/-- Specialization of Remark 1 (`Tour-1`, lines 72–82) to `a n = 1 / ((n : ℝ) + 1)`, yielding
`(1 + 1 / (n + 1)) ^ (n + 1) → Real.exp 1`. -/
theorem tendsto_one_add_inv_rpow_self :
    Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) ^ ((n : ℝ) + 1)) atTop (𝓝 (Real.exp 1)) := by
  have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n ↦ by positivity
  have hlim := tendsto_one_add_rpow_inv hpos tendsto_one_div_add_atTop_nhds_zero_nat
  refine hlim.congr fun n ↦ ?_
  rw [one_div_one_div]

/-! ### Section 3 (`Tour-2`): Visual Description of a Geometric Series -/

/-- Equal area integrals under `y = 1 / t` on `[1, r]` and `[1 / r, 1]` (`Tour-2`, line 88):
for `1 < r`, `(∫ t in (1 : ℝ)..r, 1 / t) = ∫ t in (1 / r)..1, 1 / t`. -/
theorem integral_one_div_one_to_r_eq_inv_r_to_one {r : ℝ} (hr : 1 < r) :
    (∫ t in (1 : ℝ)..r, 1 / t) = ∫ t in (1 / r)..1, 1 / t := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hinv0 : 0 < 1 / r := one_div_pos.mpr hr0
  rw [integral_one_div_eq_log_sub zero_lt_one hr0,
    integral_one_div_eq_log_sub hinv0 zero_lt_one, Real.log_one, Real.log_div one_ne_zero
      (ne_of_gt hr0), Real.log_one]
  ring

/-- Equality of the two complementary rectangle areas `(1 - 1 / r) * 1 = (r - 1) * (1 / r)`
deduced from `integral_one_div_one_to_r_eq_inv_r_to_one` via the 2D region decomposition of
Figure 5 (`Tour-2`, lines 87–91). -/
theorem rect_upper_left_area_eq_lower_right {r : ℝ} (hr : 1 < r) :
    (1 - 1 / r) * 1 = (r - 1) * (1 / r) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hinv0 : 0 < 1 / r := one_div_pos.mpr hr0
  have hinv_lt : 1 / r < 1 := (div_lt_one hr0).mpr hr
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < r ∧ 1 / r < p.2 ∧ p.2 < 1 / p.1}
  have hB_eq :
      B = ({p : ℝ × ℝ | 1 < p.1} ∩ {p : ℝ × ℝ | p.1 < r}) ∩
        ({p : ℝ × ℝ | 1 / r < p.2} ∩ {p : ℝ × ℝ | p.2 < 1 / p.1}) := by
    ext p
    simp [B, and_assoc]
  have hB_meas : MeasurableSet B := by
    rw [hB_eq]
    exact ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_const.div measurable_fst)))
  have hf_aemeas :
      AEMeasurable (B.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞)))
        ((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod MeasureTheory.volume) :=
    (measurable_const.indicator hB_meas).aemeasurable
  have htonelli :
      (∫⁻ x : ℝ, ∫⁻ y : ℝ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
        ∫⁻ y : ℝ, ∫⁻ x : ℝ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) := by
    rw [← MeasureTheory.lintegral_prod _ hf_aemeas,
      MeasureTheory.lintegral_prod_symm _ hf_aemeas]
  have hvert_inner :
      (fun x : ℝ ↦ ∫⁻ y : ℝ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
        (Set.Ioo (1 : ℝ) r).indicator (fun t ↦ ENNReal.ofReal (1 / t - 1 / r)) := by
    ext x
    by_cases hx : x ∈ Set.Ioo (1 : ℝ) r
    · have hind :
          (fun y : ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
            (Set.Ioo (1 / r) (1 / x)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext y
        simp only [Set.indicator_apply, Set.mem_Ioo, B, Set.mem_ofPred_eq, hx.1, hx.2, true_and]
      rw [hind, MeasureTheory.lintegral_indicator_const measurableSet_Ioo 1, one_mul,
        Real.volume_Ioo, Set.indicator_of_mem hx]
    · have hzero : ∀ y : ℝ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) = 0 := by
        intro y
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨hx1, hxr, -, -⟩
        exact hx ⟨hx1, hxr⟩
      simp_rw [hzero]
      rw [MeasureTheory.lintegral_zero, Set.indicator_of_notMem hx]
  have hhoriz_inner :
      (fun y : ℝ ↦ ∫⁻ x : ℝ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
        (Set.Ioo (1 / r) 1).indicator (fun t ↦ ENNReal.ofReal (1 / t - 1)) := by
    ext y
    by_cases hy : y ∈ Set.Ioo (1 / r) 1
    · have hy0 : 0 < y := lt_trans hinv0 hy.1
      have hyr : 1 / y < r := by
        rw [div_lt_iff₀ hy0]
        have h1 : 1 / r * r < y * r := mul_lt_mul_of_pos_right hy.1 hr0
        rwa [one_div_mul_cancel (ne_of_gt hr0), mul_comm] at h1
      have hind :
          (fun x : ℝ ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
            (Set.Ioo (1 : ℝ) (1 / y)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext x
        simp only [Set.indicator_apply, Set.mem_Ioo, B, Set.mem_ofPred_eq]
        by_cases hx1 : 1 < x
        · have hx0 : 0 < x := lt_trans zero_lt_one hx1
          have hiff : x < r ∧ 1 / r < y ∧ y < 1 / x ↔ x < 1 / y := by
            constructor
            · rintro ⟨-, -, hyx⟩
              have hmul : y * x < 1 := (lt_div_iff₀ hx0).mp hyx
              rw [mul_comm] at hmul
              exact (lt_div_iff₀ hy0).mpr hmul
            · intro hxy
              refine ⟨lt_trans hxy hyr, hy.1, ?_⟩
              have hmul : x * y < 1 := (lt_div_iff₀ hy0).mp hxy
              rw [mul_comm] at hmul
              exact (lt_div_iff₀ hx0).mpr hmul
          simp only [hx1, true_and, hiff]
        · simp [hx1]
      rw [hind, MeasureTheory.lintegral_indicator_const measurableSet_Ioo 1, one_mul,
        Real.volume_Ioo, Set.indicator_of_mem hy]
    · have hzero : ∀ x : ℝ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) = 0 := by
        intro x
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨hx1, -, hy1, hyx⟩
        have hx0 : 0 < x := lt_trans zero_lt_one hx1
        have h1x : 1 / x < 1 := (div_lt_one hx0).mpr hx1
        exact hy ⟨hy1, lt_trans hyx h1x⟩
      simp_rw [hzero]
      rw [MeasureTheory.lintegral_zero, Set.indicator_of_notMem hy]
  have hf1_ii : IntervalIntegrable (fun x : ℝ ↦ 1 / x - 1 / r) MeasureTheory.volume 1 r :=
    (intervalIntegrable_one_div zero_lt_one hr0).sub intervalIntegrable_const
  have hf1_int :
      MeasureTheory.IntegrableOn (fun x : ℝ ↦ 1 / x - 1 / r) (Set.Ioc 1 r)
        MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hr)).mp hf1_ii
  have hf1_nn :
      0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (1 : ℝ) r)] (fun x : ℝ ↦ 1 / x - 1 / r) := by
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    have hx0 : 0 < x := lt_trans zero_lt_one hx.1
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hx0 hx.2)
  have hf2_ii : IntervalIntegrable (fun y : ℝ ↦ 1 / y - 1) MeasureTheory.volume (1 / r) 1 :=
    (intervalIntegrable_one_div hinv0 zero_lt_one).sub intervalIntegrable_const
  have hf2_int :
      MeasureTheory.IntegrableOn (fun y : ℝ ↦ 1 / y - 1) (Set.Ioc (1 / r) 1)
        MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hinv_lt)).mp hf2_ii
  have hf2_nn :
      0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (1 / r) 1)] (fun y : ℝ ↦ 1 / y - 1) := by
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
    have hy0 : 0 < y := lt_trans hinv0 hy.1
    have hle : (1 : ℝ) ≤ 1 / y := (one_le_div hy0).mpr hy.2
    exact sub_nonneg.mpr hle
  have hlhs_eq :
      (∫⁻ x : ℝ, ∫⁻ y : ℝ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
        ENNReal.ofReal ((∫ x in (1 : ℝ)..r, 1 / x) - (r - 1) * (1 / r)) := by
    rw [hvert_inner, MeasureTheory.lintegral_indicator measurableSet_Ioo,
      MeasureTheory.setLIntegral_congr MeasureTheory.Ioo_ae_eq_Ioc,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf1_int hf1_nn,
      ← intervalIntegral.integral_of_le (le_of_lt hr),
      intervalIntegral.integral_sub (intervalIntegrable_one_div zero_lt_one hr0)
        intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  have hrhs_eq :
      (∫⁻ y : ℝ, ∫⁻ x : ℝ, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
        ENNReal.ofReal ((∫ y in (1 / r)..1, 1 / y) - (1 - 1 / r) * 1) := by
    rw [hhoriz_inner, MeasureTheory.lintegral_indicator measurableSet_Ioo,
      MeasureTheory.setLIntegral_congr MeasureTheory.Ioo_ae_eq_Ioc,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf2_int hf2_nn,
      ← intervalIntegral.integral_of_le (le_of_lt hinv_lt),
      intervalIntegral.integral_sub (intervalIntegrable_one_div hinv0 zero_lt_one)
        intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
  have hlhs_nn : 0 ≤ (∫ x in (1 : ℝ)..r, 1 / x) - (r - 1) * (1 / r) := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const,
      ← intervalIntegral.integral_sub (intervalIntegrable_one_div zero_lt_one hr0)
        intervalIntegrable_const,
      intervalIntegral.integral_of_le (le_of_lt hr)]
    exact MeasureTheory.integral_nonneg_of_ae hf1_nn
  have hrhs_nn : 0 ≤ (∫ y in (1 / r)..1, 1 / y) - (1 - 1 / r) * 1 := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const,
      ← intervalIntegral.integral_sub (intervalIntegrable_one_div hinv0 zero_lt_one)
        intervalIntegrable_const,
      intervalIntegral.integral_of_le (le_of_lt hinv_lt)]
    exact MeasureTheory.integral_nonneg_of_ae hf2_nn
  have hofReal :
      ENNReal.ofReal ((∫ x in (1 : ℝ)..r, 1 / x) - (r - 1) * (1 / r)) =
        ENNReal.ofReal ((∫ y in (1 / r)..1, 1 / y) - (1 - 1 / r) * 1) := by
    rw [← hlhs_eq, ← hrhs_eq, htonelli]
  have hdiff :
      (∫ x in (1 : ℝ)..r, 1 / x) - (r - 1) * (1 / r) =
        (∫ y in (1 / r)..1, 1 / y) - (1 - 1 / r) * 1 :=
    (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp hofReal
  rw [integral_one_div_one_to_r_eq_inv_r_to_one hr] at hdiff
  linarith

/-- Strip-by-strip algebraic identity for the horizontal partition of `[1, r] × [0, 1 / r]`
(`Tour-2`, lines 92–93): for `r ≠ 0` and `n : ℕ`,
`(1 / r ^ (n + 1) - 1 / r ^ (n + 2)) * (r - 1) = ((r - 1) ^ 2 / r ^ 2) * (1 / r) ^ n`. -/
private lemma geometric_strip_term_eq {r : ℝ} (hr : r ≠ 0) (n : ℕ) :
    (1 / r ^ (n + 1) - 1 / r ^ (n + 2)) * (r - 1) =
      ((r - 1) ^ 2 / r ^ 2) * (1 / r) ^ n := by
  rw [one_div_pow, pow_add, pow_add]
  field_simp [hr, pow_ne_zero n hr]

/-- Rectangular strip decomposition of `[1, r] × [0, 1 / r]` (`Tour-2`, line 92): for `1 < r`,
the areas of the horizontal strips `[1, r] × [1 / r ^ (n + 2), 1 / r ^ (n + 1)]` sum to
`(1 - 1 / r) * 1` via the area of `[1, r] × [0, 1 / r]`. -/
theorem hasSum_geometric_strip_area {r : ℝ} (hr : 1 < r) :
    HasSum (fun n : ℕ ↦ (1 / r ^ (n + 1) - 1 / r ^ (n + 2)) * (r - 1)) ((1 - 1 / r) * 1) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hnonneg : ∀ n : ℕ, 0 ≤ (1 / r ^ (n + 1) - 1 / r ^ (n + 2)) * (r - 1) := by
    intro n
    have hpow : r ^ (n + 1) ≤ r ^ (n + 2) :=
      pow_le_pow_right₀ (le_of_lt hr) (Nat.le_succ (n + 1))
    have hsub : 0 ≤ 1 / r ^ (n + 1) - 1 / r ^ (n + 2) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hr0 (n + 1)) hpow)
    exact mul_nonneg hsub (sub_nonneg.mpr (le_of_lt hr))
  have hpartial :
      ∀ N : ℕ,
        ∑ n ∈ Finset.range N, (1 / r ^ (n + 1) - 1 / r ^ (n + 2)) * (r - 1) =
          (1 / r - 1 / r ^ (N + 1)) * (r - 1) := by
    intro N
    rw [← Finset.sum_mul, Finset.sum_range_sub' (fun n ↦ 1 / r ^ (n + 1)) N]
    simp
  have hinv_lt : 1 / r < 1 := (div_lt_one hr0).mpr hr
  have hpow_zero : Tendsto (fun N : ℕ ↦ 1 / r ^ (N + 1)) atTop (𝓝 0) := by
    have hseq : (fun N : ℕ ↦ 1 / r ^ (N + 1)) = fun N : ℕ ↦ (1 / r) ^ (N + 1) := by
      ext N
      rw [one_div_pow]
    rw [hseq]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (one_div_nonneg.mpr (le_of_lt hr0)) hinv_lt).comp
      (tendsto_add_atTop_nat 1)
  have hrect :
      HasSum (fun n : ℕ ↦ (1 / r ^ (n + 1) - 1 / r ^ (n + 2)) * (r - 1))
        ((r - 1) * (1 / r)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
    simp_rw [hpartial]
    have hlim :
        Tendsto (fun N : ℕ ↦ (1 / r - 1 / r ^ (N + 1)) * (r - 1))
          atTop (𝓝 ((1 / r - 0) * (r - 1))) :=
      (tendsto_const_nhds.sub hpow_zero).mul tendsto_const_nhds
    rwa [sub_zero, mul_comm] at hlim
  rwa [← rect_upper_left_area_eq_lower_right hr] at hrect

/-- Factoring the rectangular strip sum (`Tour-2`, line 93): for `1 < r`,
`∑' n, (1 / r ^ (n + 1) - 1 / r ^ (n + 2)) * (r - 1)` equals
`((r - 1) ^ 2 / r ^ 2) * ∑' n, (1 / r) ^ n`. -/
theorem tsum_geometric_strip_area_eq {r : ℝ} (hr : 1 < r) :
    (∑' n : ℕ, (1 / r ^ (n + 1) - 1 / r ^ (n + 2)) * (r - 1)) =
      ((r - 1) ^ 2 / r ^ 2) * ∑' n : ℕ, (1 / r) ^ n := by
  have hrne : r ≠ 0 := ne_of_gt (lt_trans zero_lt_one hr)
  simp_rw [geometric_strip_term_eq hrne]
  exact tsum_mul_left

/-- Geometric series `HasSum` deduced from the rectangular strip decomposition (`Tour-2`, line 95):
for `1 < r`, `HasSum (fun n : ℕ ↦ (1 / r) ^ n) (r / (r - 1))`. -/
theorem hasSum_one_div_pow {r : ℝ} (hr : 1 < r) :
    HasSum (fun n : ℕ ↦ (1 / r) ^ n) (r / (r - 1)) := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hrne : r ≠ 0 := ne_of_gt hr0
  have hr1ne : r - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hr)
  have hstrip := hasSum_geometric_strip_area hr
  have hstrip' :
      HasSum (fun n : ℕ ↦ ((r - 1) ^ 2 / r ^ 2) * (1 / r) ^ n) ((1 - 1 / r) * 1) :=
    hstrip.congr_fun fun n ↦ (geometric_strip_term_eq hrne n).symm
  have hscaled := hstrip'.mul_left (r ^ 2 / (r - 1) ^ 2)
  have hlhs :
      (fun n : ℕ ↦ (r ^ 2 / (r - 1) ^ 2) * (((r - 1) ^ 2 / r ^ 2) * (1 / r) ^ n)) =
        fun n : ℕ ↦ (1 / r) ^ n := by
    ext n
    field_simp [hrne, hr1ne]
  have hrhs : (r ^ 2 / (r - 1) ^ 2) * ((1 - 1 / r) * 1) = r / (r - 1) := by
    field_simp [hrne, hr1ne]
  rw [hlhs, hrhs] at hscaled
  exact hscaled

/-- Geometric series sum (`Tour-2`, lines 85, 95): for `1 < r`,
`∑' n : ℕ, (1 / r) ^ n = r / (r - 1)`. -/
theorem tsum_one_div_pow_eq {r : ℝ} (hr : 1 < r) :
    ∑' n : ℕ, (1 / r) ^ n = r / (r - 1) :=
  (hasSum_one_div_pow hr).tsum_eq

end Papers.arxiv_2205_09033

end
