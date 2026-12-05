module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Ergodicity of a generalized probabilistic cellular automaton with
   parity-based neighbourhoods", arXiv:2212.01753, https://arxiv.org/abs/2212.01753. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2212_01753.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polynomial Thresholds and Parameter-Region Inequalities

Exact real-root analysis of the polynomials defining the ergodicity threshold `p₀ ≈ 0.215` and
auxiliary upper cutoff `p₁ ≈ 0.555` for `q = 0`, positivity of the five polynomial coefficients in
the `w₅` weight-function inequality on `(p₀, p₁)`, and positivity of the three polynomial
coefficients in the `w₁` weight-function inequality on the positive-`q` ergodicity region.

## Main declarations

- `Papers.arxiv_2212_01753.p0Poly`, `Papers.arxiv_2212_01753.p0`: the quintic polynomial
  `X⁵ - 5X⁴ + 9X³ - 8X² + 6X - 1` and its unique real root `p₀ ∈ (0.215, 0.216)`.
- `Papers.arxiv_2212_01753.p1Poly`, `Papers.arxiv_2212_01753.p1`: the cubic polynomial
  `X³ - 2X² - X + 1` and its unique root `p₁ ∈ (0.554, 0.555)` in `[0, 1]` (its second-largest
  real root).
- `Papers.arxiv_2212_01753.part1_coeff1_pos`–`Papers.arxiv_2212_01753.part1_coeff5_pos`:
  strict positivity of all five coefficients in `coeff_poly` on `(p₀, p₁)`.
- `Papers.arxiv_2212_01753.part2Bound`, `Papers.arxiv_2212_01753.part2_coeff00_pos`,
  `Papers.arxiv_2212_01753.part2_coeff1S_pos`,
  `Papers.arxiv_2212_01753.part2_coeffSS_pos`: quadratic boundary and strict positivity of all
  three coefficients in the positive-`q` regime.

## Source correspondence

- `mainTCS.tex` (`arXiv:2212.01753`, Theorem 1.1, Theorem 2.3,
  Remarks 2.4–2.5, and Section 4.1):
  - `p₀` and `p₁`: `p0Poly`, `p0`, `p1Poly`, `p1`.
  - `\ref{coeff_poly}` positivity: `part1_coeff1_pos`–`part1_coeff5_pos`.
  - Positive-`q` threshold: `part2Bound`, `part2_coeff00_pos`, `part2_coeff1S_pos`,
    `part2_coeffSS_pos`.

## Formalization Notes

None.
-/

public section

open Polynomial Set

namespace Papers.arxiv_2212_01753

/-! ### Quintic Threshold `p₀` and Cubic Cutoff `p₁` for `q = 0` -/

section ZeroQPolynomials

/-- Quintic polynomial `X⁵ - 5 X⁴ + 9 X³ - 8 X² + 6 X - 1` whose unique real root is `p₀`. -/
noncomputable def p0Poly : Polynomial ℝ :=
  X ^ 5 - 5 * X ^ 4 + 9 * X ^ 3 - 8 * X ^ 2 + 6 * X - 1

theorem p0Poly_def :
    p0Poly = X ^ 5 - 5 * X ^ 4 + 9 * X ^ 3 - 8 * X ^ 2 + 6 * X - 1 := by
  rfl

@[simp]
theorem p0Poly_eval (x : ℝ) :
    p0Poly.eval x = x ^ 5 - 5 * x ^ 4 + 9 * x ^ 3 - 8 * x ^ 2 + 6 * x - 1 := by
  rw [p0Poly_def]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]

private lemma derivative_p0Poly_eval (x : ℝ) :
    p0Poly.derivative.eval x = 5 * x ^ 4 - 20 * x ^ 3 + 27 * x ^ 2 - 16 * x + 6 := by
  rw [p0Poly_def]
  simp only [derivative_sub, derivative_add, derivative_mul, zero_mul, zero_add,
    derivative_ofNat, derivative_pow, derivative_X, mul_one, derivative_one, sub_zero, eval_sub,
    eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_C]
  ring

private lemma derivative_p0Poly_eval_pos (x : ℝ) : 0 < p0Poly.derivative.eval x := by
  rw [derivative_p0Poly_eval]
  have h1 : 0 ≤ (x ^ 2 - 2 * x + 3 / 5) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (x - 2) ^ 2 := sq_nonneg _
  nlinarith

/-- The polynomial function `x ↦ p0Poly.eval x` is strictly increasing on `ℝ`. -/
theorem strictMono_p0Poly_eval : StrictMono (fun x : ℝ ↦ p0Poly.eval x) :=
  strictMono_of_hasDerivAt_pos (fun x ↦ p0Poly.hasDerivAt x) derivative_p0Poly_eval_pos

/-- `p0Poly` has a unique real root. -/
theorem existsUnique_root_p0Poly : ∃! x : ℝ, p0Poly.eval x = 0 := by
  have h0 : p0Poly.eval 0 ≤ 0 := by rw [p0Poly_eval]; norm_num
  have h1 : 0 ≤ p0Poly.eval 1 := by rw [p0Poly_eval]; norm_num
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    p0Poly.differentiable.continuous.continuousOn ⟨h0, h1⟩
  exact ⟨r, hr, fun y hy ↦ strictMono_p0Poly_eval.injective (hy.trans hr.symm)⟩

/-- Unique real root `p₀ ≈ 0.215` of `X⁵ - 5 X⁴ + 9 X³ - 8 X² + 6 X - 1`. -/
noncomputable def p0 : ℝ :=
  Classical.choose existsUnique_root_p0Poly.exists

/-- `p₀` is a root of `p0Poly`. -/
theorem p0Poly_eval_p0 : p0Poly.eval p0 = 0 :=
  Classical.choose_spec existsUnique_root_p0Poly.exists

theorem eq_p0_of_p0Poly_eval_eq_zero {x : ℝ} (hx : p0Poly.eval x = 0) : x = p0 :=
  existsUnique_root_p0Poly.unique hx p0Poly_eval_p0

theorem p0Poly_eval_pos_iff {x : ℝ} : 0 < p0Poly.eval x ↔ p0 < x := by
  simpa only [p0Poly_eval_p0] using strictMono_p0Poly_eval.lt_iff_lt (a := p0) (b := x)

theorem p0Poly_eval_neg_iff {x : ℝ} : p0Poly.eval x < 0 ↔ x < p0 := by
  simpa only [p0Poly_eval_p0] using strictMono_p0Poly_eval.lt_iff_lt (a := x) (b := p0)

/-- Rational enclosure `0.215 < p₀ < 0.216`. -/
theorem p0_approx : (215 / 1000 : ℝ) < p0 ∧ p0 < 216 / 1000 := by
  refine ⟨?_, ?_⟩
  · rw [← p0Poly_eval_neg_iff, p0Poly_eval]; norm_num
  · rw [← p0Poly_eval_pos_iff, p0Poly_eval]; norm_num

theorem p0_pos : 0 < p0 := lt_trans (by norm_num) p0_approx.1

theorem p0_lt_one : p0 < 1 := lt_trans p0_approx.2 (by norm_num)

/-- Cubic polynomial `X³ - 2 X² - X + 1` whose second-largest real root is `p₁ ≈ 0.555`. -/
noncomputable def p1Poly : Polynomial ℝ :=
  X ^ 3 - 2 * X ^ 2 - X + 1

theorem p1Poly_def : p1Poly = X ^ 3 - 2 * X ^ 2 - X + 1 := by
  rfl

@[simp]
theorem p1Poly_eval (x : ℝ) : p1Poly.eval x = x ^ 3 - 2 * x ^ 2 - x + 1 := by
  rw [p1Poly_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]

private lemma derivative_p1Poly_eval (x : ℝ) :
    p1Poly.derivative.eval x = 3 * x ^ 2 - 4 * x - 1 := by
  rw [p1Poly_def]
  simp only [derivative_add, derivative_sub, derivative_mul, zero_mul, zero_add,
    derivative_ofNat, derivative_pow, derivative_X, mul_one, derivative_one, add_zero, eval_sub,
    eval_mul, eval_pow, eval_X, eval_ofNat, eval_one, eval_C]
  ring

/-- `p1Poly.eval` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_p1Poly_Icc :
    StrictAntiOn (fun x : ℝ ↦ p1Poly.eval x) (Set.Icc (0 : ℝ) 1) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc (0 : ℝ) 1)
    p1Poly.differentiable.continuous.continuousOn
    (fun x _ ↦ (p1Poly.hasDerivAt x).hasDerivWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [derivative_p1Poly_eval]
  nlinarith [hx.1, hx.2]

/-- `p1Poly` has a unique real root in `[0, 1]`. -/
theorem existsUnique_root_p1Poly_Icc : ∃! x ∈ Set.Icc (0 : ℝ) 1, p1Poly.eval x = 0 := by
  have h0 : 0 ≤ p1Poly.eval 0 := by rw [p1Poly_eval]; norm_num
  have h1 : p1Poly.eval 1 ≤ 0 := by rw [p1Poly_eval]; norm_num
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
    p1Poly.differentiable.continuous.continuousOn ⟨h1, h0⟩
  exact ⟨r, ⟨hr_mem, hr_eq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦
    strictAntiOn_p1Poly_Icc.injOn hy_mem hr_mem (hy_eq.trans hr_eq.symm)⟩

/-- Unique root `p₁ ≈ 0.555` of `X³ - 2 X² - X + 1` in `[0, 1]`. -/
noncomputable def p1 : ℝ :=
  Classical.choose existsUnique_root_p1Poly_Icc.exists

theorem p1_mem_Icc : p1 ∈ Set.Icc (0 : ℝ) 1 :=
  (Classical.choose_spec existsUnique_root_p1Poly_Icc.exists).1

/-- `p₁` is a root of `p1Poly`. -/
theorem p1Poly_eval_p1 : p1Poly.eval p1 = 0 :=
  (Classical.choose_spec existsUnique_root_p1Poly_Icc.exists).2

/-- Rational enclosure `0.554 < p₁ < 0.555`. -/
theorem p1_approx : (554 / 1000 : ℝ) < p1 ∧ p1 < 555 / 1000 := by
  have h554 : 0 < p1Poly.eval (554 / 1000 : ℝ) := by rw [p1Poly_eval]; norm_num
  have h555 : p1Poly.eval (555 / 1000 : ℝ) < 0 := by rw [p1Poly_eval]; norm_num
  have hm554 : (554 / 1000 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hm555 : (555 / 1000 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [← p1Poly_eval_p1] at h554
    exact (strictAntiOn_p1Poly_Icc.lt_iff_gt p1_mem_Icc hm554).1 h554
  · rw [← p1Poly_eval_p1] at h555
    exact (strictAntiOn_p1Poly_Icc.lt_iff_gt hm555 p1_mem_Icc).1 h555

theorem half_lt_p1 : (1 / 2 : ℝ) < p1 := lt_trans (by norm_num) p1_approx.1

theorem p0_lt_p1 : p0 < p1 :=
  lt_trans p0_approx.2 (lt_trans (by norm_num) half_lt_p1)

theorem p1Poly_eval_pos_of_Ico {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < p1) : 0 < p1Poly.eval x := by
  have hmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hx1.le.trans p1_mem_Icc.2⟩
  rw [← p1Poly_eval_p1]
  exact strictAntiOn_p1Poly_Icc hmem p1_mem_Icc hx1

/-- `p1Poly` has three real roots `r₀ < p₁ < r₂`, so `p₁` is its second-largest real root. -/
theorem p1Poly_three_real_roots :
    ∃ r₀ r₂ : ℝ, r₀ < 0 ∧ 1 < r₂ ∧ r₀ < p1 ∧ p1 < r₂ ∧
      p1Poly.eval r₀ = 0 ∧ p1Poly.eval r₂ = 0 ∧
      ∀ r : ℝ, p1Poly.eval r = 0 → r = r₀ ∨ r = p1 ∨ r = r₂ := by
  have h_neg1 : p1Poly.eval (-1) ≤ 0 := by rw [p1Poly_eval]; norm_num
  have h_zero : 0 ≤ p1Poly.eval 0 := by rw [p1Poly_eval]; norm_num
  have h_one : p1Poly.eval 1 ≤ 0 := by rw [p1Poly_eval]; norm_num
  have h_three : 0 ≤ p1Poly.eval 3 := by rw [p1Poly_eval]; norm_num
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0)
    p1Poly.differentiable.continuous.continuousOn ⟨h_neg1, h_zero⟩
  obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 3)
    p1Poly.differentiable.continuous.continuousOn ⟨h_one, h_three⟩
  have hr₀_lt0 : r₀ < 0 := lt_of_le_of_ne hr₀_mem.2 fun h ↦ by
    have h0 : p1Poly.eval 0 = 0 := h ▸ hr₀_eq
    rw [p1Poly_eval] at h0; norm_num at h0
  have h1_lt_r₂ : 1 < r₂ := lt_of_le_of_ne hr₂_mem.1 fun h ↦ by
    have h1 : p1Poly.eval 1 = 0 := h.symm ▸ hr₂_eq
    rw [p1Poly_eval] at h1; norm_num at h1
  have hr₀_lt_p1 : r₀ < p1 := lt_of_lt_of_le hr₀_lt0 p1_mem_Icc.1
  have hp1_lt_r₂ : p1 < r₂ := lt_of_le_of_lt p1_mem_Icc.2 h1_lt_r₂
  refine ⟨r₀, r₂, hr₀_lt0, h1_lt_r₂, hr₀_lt_p1, hp1_lt_r₂, hr₀_eq, hr₂_eq, fun r hr ↦ ?_⟩
  have hne : p1Poly ≠ 0 := by
    intro h0
    have := congrArg (eval 0) h0
    simp only [p1Poly_eval, eval_zero] at this
    norm_num at this
  have hdeg : p1Poly.natDegree ≤ 3 := by
    rw [p1Poly_def]
    compute_degree!
  let S : Finset ℝ := insert r₀ (insert p1 {r₂})
  have hsub : S ⊆ p1Poly.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot]
    simp only [Finset.mem_insert, Finset.mem_singleton, S] at hx
    rcases hx with rfl | rfl | rfl
    · exact hr₀_eq
    · exact p1Poly_eval_p1
    · exact hr₂_eq
  have hcard3 : S.card = 3 := by
    have h12 : p1 ∉ ({r₂} : Finset ℝ) := by simp [hp1_lt_r₂.ne]
    have h012 : r₀ ∉ (insert p1 ({r₂} : Finset ℝ)) := by
      simp [hr₀_lt_p1.ne, (hr₀_lt_p1.trans hp1_lt_r₂).ne]
    simp only [S, Finset.card_insert_of_notMem h012, Finset.card_insert_of_notMem h12,
      Finset.card_singleton]
  have hcard_le : p1Poly.roots.toFinset.card ≤ 3 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p1Poly).trans hdeg)
  have heq : S = p1Poly.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (hcard3.symm ▸ hcard_le)
  have hrmem : r ∈ S := by
    rw [heq, Multiset.mem_toFinset, mem_roots hne, IsRoot]
    exact hr
  simpa [S] using hrmem

end ZeroQPolynomials

/-! ### Positivity of the Five `w₅` Coefficients on `(p₀, p₁)` -/

section Part1Coefficients

/-- First polynomial coefficient in `coeff_poly` is strictly positive on `(p₀, p₁)`. -/
theorem part1_coeff1_pos {p : ℝ} (hp0 : p0 < p) (hp1 : p < p1) :
    0 < p ^ 2 * (1 - p) ^ 2 * (p ^ 3 - 2 * p ^ 2 - p + 1) := by
  have hp_pos : 0 < p := lt_trans p0_pos hp0
  have hp_lt_one : p < 1 := lt_of_lt_of_le hp1 p1_mem_Icc.2
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have hq : 0 < p ^ 3 - 2 * p ^ 2 - p + 1 := by
    simpa only [p1Poly_eval] using p1Poly_eval_pos_of_Ico hp_pos.le hp1
  exact mul_pos (mul_pos (pow_pos hp_pos 2) (pow_pos h1p_pos 2)) hq

/-- Second polynomial coefficient in `coeff_poly` is strictly positive for `p ∈ (0, 1]`. -/
theorem part1_coeff2_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < p ^ 4 * (p - 2) ^ 2 := by
  have hne : p - 2 ≠ 0 := by linarith
  exact mul_pos (pow_pos hp0 4) (sq_pos_of_ne_zero hne)

/-- Third polynomial coefficient `1 - 4 p + 6 p² - 2 p³` is strictly positive on `[0, 1]`. -/
theorem part1_coeff3_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < 1 - 4 * p + 6 * p ^ 2 - 2 * p ^ 3 := by
  have hsq : 0 ≤ (1 - 2 * p) ^ 2 := sq_nonneg _
  have hcu : 0 ≤ 2 * p ^ 2 * (1 - p) := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg p))
    (by linarith)
  by_cases hhalf : p = 1 / 2
  · subst hhalf; norm_num
  · have hstrict : 0 < (1 - 2 * p) ^ 2 := sq_pos_of_ne_zero (by intro h; apply hhalf; linarith)
    linarith

/-- Fourth polynomial coefficient `p (p⁴ - 5 p³ + 8 p² - 4 p + 1)` is positive for `p > 0`. -/
theorem part1_coeff4_pos {p : ℝ} (hp0 : 0 < p) :
    0 < p * (p ^ 4 - 5 * p ^ 3 + 8 * p ^ 2 - 4 * p + 1) := by
  have h1 : 0 ≤ (p ^ 2 - 5 / 2 * p + 3 / 4) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg _
  have hpoly : 0 < p ^ 4 - 5 * p ^ 3 + 8 * p ^ 2 - 4 * p + 1 := by nlinarith
  exact mul_pos hp0 hpoly

/-- Fifth polynomial coefficient `p⁵ - 5 p⁴ + 9 p³ - 8 p² + 6 p - 1` is positive for `p > p₀`. -/
theorem part1_coeff5_pos {p : ℝ} (hp0 : p0 < p) :
    0 < p ^ 5 - 5 * p ^ 4 + 9 * p ^ 3 - 8 * p ^ 2 + 6 * p - 1 := by
  simpa only [p0Poly_eval] using p0Poly_eval_pos_iff.2 hp0

end Part1Coefficients

/-! ### Positive-`q` Quadratic Threshold and Coefficient Positivity -/

section Part2Region

/-- Lower bound `max ((-√(p² + 2) - p + 2) / 2, 0)` for `q` in the positive-`q` regime. -/
noncomputable def part2Bound (p : ℝ) : ℝ :=
  max ((-Real.sqrt (p ^ 2 + 2) - p + 2) / 2) 0

theorem part2Bound_def (p : ℝ) :
    part2Bound p = max ((-Real.sqrt (p ^ 2 + 2) - p + 2) / 2) 0 := by
  rfl

theorem part2Bound_nonneg (p : ℝ) : 0 ≤ part2Bound p := by
  rw [part2Bound_def]; exact le_max_right _ _

theorem pos_of_part2Bound_lt {p q : ℝ} (h : part2Bound p < q) : 0 < q :=
  lt_of_le_of_lt (part2Bound_nonneg p) h

@[simp]
theorem part2Bound_zero : part2Bound 0 = (2 - Real.sqrt 2) / 2 := by
  rw [part2Bound_def]
  have hle : (0 : ℝ) ≤ (2 - Real.sqrt 2) / 2 := by
    have hsq : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith
  have heq : (-Real.sqrt ((0 : ℝ) ^ 2 + 2) - 0 + 2) / 2 = (2 - Real.sqrt 2) / 2 := by
    norm_num; ring
  rw [heq, max_eq_left hle]

/-- Numerical bounds `0.2928 < (2 - √2) / 2 < 0.2929`. -/
theorem part2Bound_zero_approx_four :
    (2928 / 10000 : ℝ) < (2 - Real.sqrt 2) / 2 ∧ (2 - Real.sqrt 2) / 2 < 2929 / 10000 := by
  have hs1 : (14142 / 10000 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hs2 : Real.sqrt 2 < 14143 / 10000 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor <;> linarith

/-- Numerical bounds `0.292 < (2 - √2) / 2 < 0.293`. -/
theorem part2Bound_zero_approx :
    (292 / 1000 : ℝ) < (2 - Real.sqrt 2) / 2 ∧ (2 - Real.sqrt 2) / 2 < 293 / 1000 := by
  exact ⟨lt_trans (by norm_num) part2Bound_zero_approx_four.1,
    lt_trans part2Bound_zero_approx_four.2 (by norm_num)⟩

/-- Coefficient `2 p² + 2 p q - 2 p + 1` of `μ(00 ⋆⋆)_0` is strictly positive for `p, q ≥ 0`. -/
theorem part2_coeff00_pos {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 < 2 * p ^ 2 + 2 * p * q - 2 * p + 1 := by
  have hsq1 : 0 ≤ (p - 1 / 2) ^ 2 := sq_nonneg _
  have hpq : 0 ≤ p * q := mul_nonneg hp hq
  nlinarith

/-- Coefficient `p² - q² + 2 q` of `μ(⋆⋆ ⋆⋆)_0` is strictly positive for `0 < q ≤ 1`. -/
theorem part2_coeffSS_pos {p q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    0 < p ^ 2 - q ^ 2 + 2 * q := by
  have h1 : 0 ≤ p ^ 2 := sq_nonneg p
  have h2 : 0 < q * (2 - q) := mul_pos hq (by linarith)
  linarith

/-- Coefficient `-2 q² + 2 q (2 - p) + 2 p - 1` of `μ(1⋆ ⋆⋆)_0` is strictly positive in the
positive-`q` ergodicity region. -/
theorem part2_coeff1S_pos {p q : ℝ} (hp : 0 ≤ p) (hpq : p + q ≤ 1)
    (hq : part2Bound p < q) :
    0 < -2 * q ^ 2 + 2 * q * (2 - p) + 2 * p - 1 := by
  have hs_pos : 0 < Real.sqrt (p ^ 2 + 2) := Real.sqrt_pos.2 (by positivity)
  have hs_sq : Real.sqrt (p ^ 2 + 2) ^ 2 = p ^ 2 + 2 := Real.sq_sqrt (by positivity)
  have hlow_le : (-Real.sqrt (p ^ 2 + 2) - p + 2) / 2 ≤ part2Bound p := le_max_left _ _
  have hlow : (-Real.sqrt (p ^ 2 + 2) - p + 2) / 2 < q := lt_of_le_of_lt hlow_le hq
  have hf1 : 0 < q - (2 - p - Real.sqrt (p ^ 2 + 2)) / 2 := by linarith
  have hf2 : 0 < (2 - p + Real.sqrt (p ^ 2 + 2)) / 2 - q := by linarith
  have hfact : -2 * q ^ 2 + 2 * q * (2 - p) + 2 * p - 1 =
      2 * (q - (2 - p - Real.sqrt (p ^ 2 + 2)) / 2) *
        ((2 - p + Real.sqrt (p ^ 2 + 2)) / 2 - q) := by
    calc -2 * q ^ 2 + 2 * q * (2 - p) + 2 * p - 1
        = (p ^ 2 + 2) / 2 - 2 * (q - (2 - p) / 2) ^ 2 := by ring
      _ = Real.sqrt (p ^ 2 + 2) ^ 2 / 2 - 2 * (q - (2 - p) / 2) ^ 2 := by rw [hs_sq]
      _ = 2 * (q - (2 - p - Real.sqrt (p ^ 2 + 2)) / 2) *
            ((2 - p + Real.sqrt (p ^ 2 + 2)) / 2 - q) := by ring
  rw [hfact]
  exact mul_pos (mul_pos (by norm_num) hf1) hf2

end Part2Region

end Papers.arxiv_2212_01753
