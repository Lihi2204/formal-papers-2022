module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "An
   Elementary Proof of a Theorem of Hardy and Ramanujan", arXiv:2207.09410,
   https://arxiv.org/abs/2207.09410, DOI: https://doi.org/10.1007/s11139-023-00808-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Elementary Calculus, Exponential, and Series Inequalities (`arXiv:2207.09410`)

Elementary real-analytic identities and inequalities underlying Asaf Cohen Antonir and Asaf
Shapira, *An Elementary Proof of a Theorem of Hardy and Ramanujan*
(`main.tex`).

## Main declarations

- **The function $\sqrt{x / \log x}$ and its derivatives**:
  `sqrtDivLog`, `sqrtDivLogDeriv`, `sqrtDivLogDeriv2`,
  `sqrtDivLog_def`, `sqrtDivLogDeriv_def`, `sqrtDivLogDeriv2_def`,
  `sqrtDivLog_nonneg`, `sqrtDivLogDeriv2_eq_sub_div`,
  `hasDerivAt_sqrtDivLog`, `deriv_sqrtDivLog`,
  `hasDerivAt_sqrtDivLogDeriv`, `deriv_sqrtDivLogDeriv`,
  `deriv_deriv_sqrtDivLog`, `sqrtDivLog_pos`, `sqrtDivLogDeriv_pos`,
  `sqrtDivLog_strictMonoOn`, `sqrtDivLogDeriv2_neg`,
  `sqrtDivLogDeriv_strictAntiOn`, `tendsto_sqrtDivLogDeriv_atTop`.
- **First- and second-order Taylor bounds for $\sqrt{x / \log x}$**:
  `sqrtDivLog_sub_le`, `sqrtDivLog_sub_ge`.
- **Exponential rational bounds**:
  `exp_div_exp_sub_one_sq_eq`, `exp_neg_div_one_sub_exp_neg_sq_eq`,
  `inv_sq_sub_one_div_twelve_le_exp_div_exp_sub_one_sq`,
  `exp_div_exp_sub_one_sq_le_inv_sq`,
  `exp_neg_div_one_sub_exp_neg_sq_le_inv_sq`,
  `abs_exp_div_exp_sub_one_sq_sub_inv_sq_le`,
  `one_le_exp_add_one_mul_sub_div`,
  `exp_add_one_mul_sub_div_le_one_add_sq`,
  `inv_sq_sub_one_div_twelve_le_exp_cubic_quot`,
  `exp_cubic_quot_le_inv_sq_add_one`,
  `abs_exp_cubic_quot_sub_inv_sq_le_one`,
  `exp_neg_div_one_sub_exp_neg_pow_four_eq`,
  `exp_three_mul_div_exp_sub_one_pow_four_le`,
  `exp_neg_div_one_sub_exp_neg_pow_four_le`.
- **Arithmetico-geometric series, harmonic tails, and floor-logarithm bounds**:
  `summable_nat_mul_pow`, `tsum_nat_mul_pow_eq`, `tsum_succ_mul_pow_eq`,
  `summable_Ici_mul_pow`, `tsum_Ici_mul_pow_eq`, `tsum_Ici_mul_pow_le_mul`,
  `not_tsum_Ici_mul_pow_le_without_factor`,
  `summable_nat_cube_mul_pow`, `tsum_nat_cube_mul_pow_eq`,
  `tsum_nat_cube_mul_pow_le`, `sub_sq_sq_lt_one_sub_exp_neg_sq`,
  `summable_inv_sq_from`, `tsum_inv_sq_from_le`,
  `log_natFloor_ge_log_sub_two_div`.

## Source correspondence

Corresponds to Appendix A and the elementary analytic estimates in Sections 2–4 of
`main.tex`:
- `\label{lem:Taylor_series}`, `\label{eq:secondderivative}`
  (lines 272–275, 374–378, 498–529): `sqrtDivLog`, `sqrtDivLogDeriv`,
  `sqrtDivLogDeriv2`, `sqrtDivLog_sub_le`, `sqrtDivLog_sub_ge`.
- `\label{lem:estimations}`,
  `\label{eq4}` (lines 306, 326–329, 424, 531–599): `exp_div_exp_sub_one_sq_eq` through
  `exp_neg_div_one_sub_exp_neg_pow_four_le`.
- Section 2 series and tail bounds (lines 305–308): `tsum_succ_mul_pow_eq`,
  `exp_neg_div_one_sub_exp_neg_sq_le_inv_sq`, `tsum_inv_sq_from_le`.
- Section 4 floor, series, and exponential bounds (lines 387, 415–425):
  `log_natFloor_ge_log_sub_two_div`, `tsum_Ici_mul_pow_eq`,
  `tsum_Ici_mul_pow_le_mul`, `sub_sq_sq_lt_one_sub_exp_neg_sq`,
  `tsum_nat_cube_mul_pow_le`.

## Formalization Notes

In Section 4 (`main.tex`, line 417), the prose justification for bounding $S_2$ writes
$\sum_{k=M}^{\infty} k x^k \le x^M / (1 - x)^2$ for $M > 0$ and $0 < x < 1$, omitting a factor of
$M$ in the numerator. At $M = 2$ and $x = 1 / 2$ the series equals $3 / 2$ whereas
$x^M / (1 - x)^2 = 1$ (`not_tsum_Ici_mul_pow_le_without_factor`). The exact closed form is
$\sum_{k=M}^{\infty} k x^k = ((M - (M - 1) x) x^M) / (1 - x)^2 \le M x^M / (1 - x)^2$
(`tsum_Ici_mul_pow_eq`, `tsum_Ici_mul_pow_le_mul`), and the extra polynomial factor
$M = \lceil (\log n)^{3/4} \rceil$ is absorbed by the stretched-exponential decay
$e^{-\alpha f'(m) (\log n)^{3/4}}$ so the bound $S_2 \le \frac{1}{4} \varepsilon \log n$ holds
unchanged for sufficiently large $n$.
-/

public section

namespace Papers.arxiv_2207_09410

open Real

/-! ### 1. The function $\sqrt{x / \log x}$ and its derivatives -/

/-- The auxiliary function $f(x) = \sqrt{x / \log x}$ governing the Hardy–Ramanujan main term. -/
noncomputable def sqrtDivLog (x : ℝ) : ℝ :=
  Real.sqrt (x / Real.log x)

/-- The first derivative formula $f'(x) = \frac{1 - 1 / \log x}{2 \sqrt{x \log x}}$ of
`sqrtDivLog` on $(1, \infty)$. -/
noncomputable def sqrtDivLogDeriv (x : ℝ) : ℝ :=
  (1 - 1 / Real.log x) / (2 * Real.sqrt (x * Real.log x))

/-- The second derivative formula $f''(x) = \frac{-1 + 3 / (\log x)^2}{4 x \sqrt{x \log x}}$ of
`sqrtDivLog` on $(1, \infty)$. -/
noncomputable def sqrtDivLogDeriv2 (x : ℝ) : ℝ :=
  (-1 + 3 / Real.log x ^ 2) / (4 * x * Real.sqrt (x * Real.log x))

/-- Explicit formula for `sqrtDivLog`. -/
theorem sqrtDivLog_def (x : ℝ) : sqrtDivLog x = Real.sqrt (x / Real.log x) := by rfl

/-- Explicit formula for `sqrtDivLogDeriv`. -/
theorem sqrtDivLogDeriv_def (x : ℝ) :
    sqrtDivLogDeriv x = (1 - 1 / Real.log x) / (2 * Real.sqrt (x * Real.log x)) := by rfl

/-- Explicit formula for `sqrtDivLogDeriv2`. -/
theorem sqrtDivLogDeriv2_def (x : ℝ) :
    sqrtDivLogDeriv2 x = (-1 + 3 / Real.log x ^ 2) / (4 * x * Real.sqrt (x * Real.log x)) := by
  rfl

@[simp, grind =]
theorem sqrtDivLog_zero : sqrtDivLog 0 = 0 := by
  simp [sqrtDivLog]

@[simp, grind =]
theorem sqrtDivLog_one : sqrtDivLog 1 = 0 := by
  simp [sqrtDivLog]

@[simp, grind =]
theorem sqrtDivLog_exp_one : sqrtDivLog (Real.exp 1) = Real.sqrt (Real.exp 1) := by
  simp [sqrtDivLog]

@[simp, grind =]
theorem sqrtDivLogDeriv_zero : sqrtDivLogDeriv 0 = 0 := by
  simp [sqrtDivLogDeriv]

@[simp, grind =]
theorem sqrtDivLogDeriv_one : sqrtDivLogDeriv 1 = 0 := by
  simp [sqrtDivLogDeriv]

@[simp, grind =]
theorem sqrtDivLogDeriv_exp_one : sqrtDivLogDeriv (Real.exp 1) = 0 := by
  simp [sqrtDivLogDeriv]

@[simp, grind =]
theorem sqrtDivLogDeriv2_zero : sqrtDivLogDeriv2 0 = 0 := by
  simp [sqrtDivLogDeriv2]

@[simp, grind =]
theorem sqrtDivLogDeriv2_one : sqrtDivLogDeriv2 1 = 0 := by
  simp [sqrtDivLogDeriv2]

/-- `sqrtDivLog` is nonnegative for every real input. -/
theorem sqrtDivLog_nonneg (x : ℝ) : 0 ≤ sqrtDivLog x :=
  Real.sqrt_nonneg _

/-- Fractional-power representation of `sqrtDivLogDeriv2` for $x > 1$:
$f''(x) = \frac{3 - (\log x)^2}{4 x^{3/2} (\log x)^{5/2}}$. -/
theorem sqrtDivLogDeriv2_eq_sub_div {x : ℝ} (hx : 1 < x) :
    sqrtDivLogDeriv2 x =
      (3 - Real.log x ^ 2) / (4 * x ^ (3 / 2 : ℝ) * Real.log x ^ (5 / 2 : ℝ)) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL : 0 < Real.log x := Real.log_pos hx
  have hx_rpow : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hL_rpow : Real.log x ^ (5 / 2 : ℝ) = Real.log x ^ 2 * Real.sqrt (Real.log x) := by
    rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hL, Real.rpow_natCast,
      Real.sqrt_eq_rpow]
  rw [sqrtDivLogDeriv2_def, hx_rpow, hL_rpow, Real.sqrt_mul hx0.le]
  have hsqrt_x : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsqrt_L : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hL
  field_simp
  ring

/-- For $x > 1$, `sqrtDivLog` has derivative `sqrtDivLogDeriv x` at $x$. -/
theorem hasDerivAt_sqrtDivLog {x : ℝ} (hx : 1 < x) :
    HasDerivAt sqrtDivLog (sqrtDivLogDeriv x) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL : 0 < Real.log x := Real.log_pos hx
  have hquot : HasDerivAt (fun y ↦ y / Real.log y)
      ((1 * Real.log x - x * x⁻¹) / Real.log x ^ 2) x :=
    (hasDerivAt_id x).fun_div (Real.hasDerivAt_log hx0.ne') hL.ne'
  have hcomp : HasDerivAt sqrtDivLog
      (((1 * Real.log x - x * x⁻¹) / Real.log x ^ 2) / (2 * Real.sqrt (x / Real.log x))) x :=
    hquot.sqrt (div_pos hx0 hL).ne'
  refine hcomp.congr_deriv ?_
  rw [sqrtDivLogDeriv_def, Real.sqrt_div hx0.le, Real.sqrt_mul hx0.le]
  have hsqrt_x : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsqrt_L : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr hL
  field_simp
  rw [Real.sq_sqrt hL.le]
  ring

/-- For $x > 1$, `deriv sqrtDivLog x = sqrtDivLogDeriv x`. -/
theorem deriv_sqrtDivLog {x : ℝ} (hx : 1 < x) :
    deriv sqrtDivLog x = sqrtDivLogDeriv x :=
  (hasDerivAt_sqrtDivLog hx).deriv

/-- For $x > 1$, `sqrtDivLogDeriv` has derivative `sqrtDivLogDeriv2 x` at $x$. -/
theorem hasDerivAt_sqrtDivLogDeriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt sqrtDivLogDeriv (sqrtDivLogDeriv2 x) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL : 0 < Real.log x := Real.log_pos hx
  have hinv : HasDerivAt (fun y ↦ 1 / Real.log y) (-x⁻¹ / Real.log x ^ 2) x :=
    ((Real.hasDerivAt_log hx0.ne').fun_inv hL.ne').congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ one_div (Real.log y))
  have hnum : HasDerivAt (fun y ↦ 1 - 1 / Real.log y) (0 - (-x⁻¹ / Real.log x ^ 2)) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_sub hinv
  have hprod : HasDerivAt (fun y ↦ y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).fun_mul (Real.hasDerivAt_log hx0.ne')
  have hden : HasDerivAt (fun y ↦ 2 * Real.sqrt (y * Real.log y))
      (2 * ((1 * Real.log x + x * x⁻¹) / (2 * Real.sqrt (x * Real.log x)))) x :=
    (hprod.sqrt (mul_pos hx0 hL).ne').const_mul 2
  have hden_pos : 0 < 2 * Real.sqrt (x * Real.log x) := by positivity
  have hquot := hnum.fun_div hden hden_pos.ne'
  refine hquot.congr_deriv ?_
  rw [sqrtDivLogDeriv2_def]
  have hsqrt_pos : 0 < Real.sqrt (x * Real.log x) := Real.sqrt_pos.mpr (mul_pos hx0 hL)
  field_simp
  rw [Real.sq_sqrt (mul_pos hx0 hL).le]
  ring

/-- For $x > 1$, `deriv sqrtDivLogDeriv x = sqrtDivLogDeriv2 x`. -/
theorem deriv_sqrtDivLogDeriv {x : ℝ} (hx : 1 < x) :
    deriv sqrtDivLogDeriv x = sqrtDivLogDeriv2 x :=
  (hasDerivAt_sqrtDivLogDeriv hx).deriv

/-- For $x > 1$, the iterated Mathlib derivative `deriv (deriv sqrtDivLog) x` equals
`sqrtDivLogDeriv2 x`. -/
theorem deriv_deriv_sqrtDivLog {x : ℝ} (hx : 1 < x) :
    deriv (deriv sqrtDivLog) x = sqrtDivLogDeriv2 x := by
  have hev : deriv sqrtDivLog =ᶠ[nhds x] sqrtDivLogDeriv :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy ↦ deriv_sqrtDivLog hy
  rw [hev.deriv_eq, deriv_sqrtDivLogDeriv hx]

/-- `sqrtDivLog x` is strictly positive for $x > 1$. -/
theorem sqrtDivLog_pos {x : ℝ} (hx : 1 < x) : 0 < sqrtDivLog x :=
  Real.sqrt_pos.mpr (div_pos (zero_lt_one.trans hx) (Real.log_pos hx))

/-- `sqrtDivLogDeriv x` is strictly positive for $x > e$. -/
theorem sqrtDivLogDeriv_pos {x : ℝ} (hx : Real.exp 1 < x) : 0 < sqrtDivLogDeriv x := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hx1 : 1 < x := he1.trans hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hL1 : 1 < Real.log x := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hx
  have hL0 : 0 < Real.log x := zero_lt_one.trans hL1
  rw [sqrtDivLogDeriv_def]
  refine div_pos ?_ (by positivity)
  rw [sub_pos, div_lt_one hL0]
  exact hL1

/-- `sqrtDivLog` is strictly increasing on $[e, \infty)$. -/
theorem sqrtDivLog_strictMonoOn : StrictMonoOn sqrtDivLog (Set.Ici (Real.exp 1)) := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  refine strictMonoOn_of_deriv_pos (convex_Ici (Real.exp 1)) ?_ ?_
  · intro x hx
    exact (hasDerivAt_sqrtDivLog (he1.trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [deriv_sqrtDivLog (he1.trans hx)]
    exact sqrtDivLogDeriv_pos hx

/-- `sqrtDivLogDeriv2 x` is strictly negative for $x > e^{\sqrt{3}}$. -/
theorem sqrtDivLogDeriv2_neg {x : ℝ} (hx : Real.exp (Real.sqrt 3) < x) :
    sqrtDivLogDeriv2 x < 0 := by
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have he1 : 1 < Real.exp (Real.sqrt 3) := Real.one_lt_exp_iff.mpr hs3
  have hx1 : 1 < x := he1.trans hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hL : Real.sqrt 3 < Real.log x := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hx
  have hL0 : 0 < Real.log x := hs3.trans hL
  have hLsq : 3 < Real.log x ^ 2 := by
    have hsq := sq_lt_sq' (by linarith) hL
    rwa [Real.sq_sqrt (by norm_num)] at hsq
  rw [sqrtDivLogDeriv2_def]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have hdiv : 3 / Real.log x ^ 2 < 1 := (div_lt_one (by positivity)).mpr hLsq
  linarith

/-- `sqrtDivLogDeriv` is strictly decreasing on $[e^{\sqrt{3}}, \infty)$. -/
theorem sqrtDivLogDeriv_strictAntiOn :
    StrictAntiOn sqrtDivLogDeriv (Set.Ici (Real.exp (Real.sqrt 3))) := by
  have hs3 : 0 < Real.sqrt 3 := by positivity
  have he1 : 1 < Real.exp (Real.sqrt 3) := Real.one_lt_exp_iff.mpr hs3
  refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ ?_
  · intro x hx
    exact (hasDerivAt_sqrtDivLogDeriv (he1.trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [deriv_sqrtDivLogDeriv (he1.trans hx)]
    exact sqrtDivLogDeriv2_neg hx

/-- `sqrtDivLogDeriv x` tends to $0$ as $x \to +\infty$. -/
theorem tendsto_sqrtDivLogDeriv_atTop :
    Filter.Tendsto sqrtDivLogDeriv Filter.atTop (nhds 0) := by
  have hinv_log : Filter.Tendsto (fun x : ℝ ↦ 1 / Real.log x) Filter.atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).congr fun x ↦ (one_div (Real.log x)).symm
  have hnum : Filter.Tendsto (fun x : ℝ ↦ 1 - 1 / Real.log x) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hinv_log
  have hprod : Filter.Tendsto (fun x : ℝ ↦ x * Real.log x) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop
  have hsqrt : Filter.Tendsto (fun x : ℝ ↦ Real.sqrt (x * Real.log x))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hprod (max b 0 ^ 2)
    refine ⟨N, fun x hx ↦ ?_⟩
    calc
      b ≤ max b 0 := le_max_left _ _
      _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
      _ ≤ Real.sqrt (x * Real.log x) := Real.sqrt_le_sqrt (hN x hx)
  have hden : Filter.Tendsto (fun x : ℝ ↦ (2 * Real.sqrt (x * Real.log x))⁻¹)
      Filter.atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp (hsqrt.const_mul_atTop (by norm_num))).congr fun _ ↦ rfl
  have hm : Filter.Tendsto
      (fun x : ℝ ↦ (1 - 1 / Real.log x) * (2 * Real.sqrt (x * Real.log x))⁻¹)
      Filter.atTop (nhds ((1 - 0) * 0)) :=
    hnum.mul hden
  rw [sub_zero, one_mul] at hm
  exact hm.congr fun x ↦
    (div_eq_mul_inv (1 - 1 / Real.log x) (2 * Real.sqrt (x * Real.log x))).symm

/-! ### 2. First- and second-order Taylor inequalities for $\sqrt{x / \log x}$ -/

private lemma exp_sqrt_three_lt_ten : Real.exp (Real.sqrt 3) < 10 := by
  have hs3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have he2 : Real.exp 2 < 10 := by
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    calc
      Real.exp 2 = Real.exp (1 + 1) := by norm_num
      _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
      _ < 3 * 3 := mul_lt_mul'' he1 he1 hpos.le hpos.le
      _ < 10 := by norm_num
  exact (Real.exp_lt_exp.mpr hs3).trans he2

/-- First-order concave upper bound: for $m \ge 10$ and $0 \le x \le m - 10$,
$f(m - x) \le f(m) - x f'(m)$. -/
theorem sqrtDivLog_sub_le {m x : ℝ} (hm : 10 ≤ m) (hx0 : 0 ≤ x) (hxm : x ≤ m - 10) :
    sqrtDivLog (m - x) ≤ sqrtDivLog m - x * sqrtDivLogDeriv m := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp
  · have hlt : m - x < m := sub_lt_self m hx_pos
    have hmx10 : 10 ≤ m - x := by linarith
    have hcont : ContinuousOn sqrtDivLog (Set.Icc (m - x) m) := by
      intro z hz
      have hz1 : 1 < z := by linarith [hz.1]
      exact (hasDerivAt_sqrtDivLog hz1).continuousAt.continuousWithinAt
    have hderiv : ∀ z ∈ Set.Ioo (m - x) m, HasDerivAt sqrtDivLog (sqrtDivLogDeriv z) z := by
      intro z hz
      exact hasDerivAt_sqrtDivLog (by linarith [hz.1])
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope sqrtDivLog sqrtDivLogDeriv hlt hcont hderiv
    have he_lt_c : Real.exp (Real.sqrt 3) < c :=
      exp_sqrt_three_lt_ten.trans_le (hmx10.trans hc.1.le)
    have he_lt_m : Real.exp (Real.sqrt 3) < m :=
      exp_sqrt_three_lt_ten.trans_le hm
    have hanti : sqrtDivLogDeriv m < sqrtDivLogDeriv c :=
      sqrtDivLogDeriv_strictAntiOn he_lt_c.le he_lt_m.le hc.2
    have hslope' : sqrtDivLogDeriv c * x = sqrtDivLog m - sqrtDivLog (m - x) := by
      rw [hslope]
      have hsub : m - (m - x) = x := by ring
      rw [hsub, div_mul_cancel₀ _ hx_pos.ne']
    nlinarith

private noncomputable def auxPsi (u : ℝ) : ℝ :=
  3 * u ^ (-5 / 2 : ℝ) - u ^ (-1 / 2 : ℝ)

private lemma auxPsi_eq {u : ℝ} (hu : 0 < u) :
    (3 - u ^ 2) / u ^ (5 / 2 : ℝ) = auxPsi u := by
  rw [auxPsi, sub_div]
  have h1 : 3 / u ^ (5 / 2 : ℝ) = 3 * u ^ (-5 / 2 : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hu.le]
    ring_nf
  have h2 : u ^ 2 / u ^ (5 / 2 : ℝ) = u ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_sub hu]
    norm_num
  rw [h1, h2]

private lemma auxPsi_monotoneOn : MonotoneOn auxPsi (Set.Ici (Real.sqrt 15)) := by
  have hs15 : 0 < Real.sqrt 15 := by positivity
  have hderiv : ∀ u > 0, HasDerivAt auxPsi
      ((u ^ 2 - 15) / 2 * u ^ (-7 / 2 : ℝ)) u := by
    intro u hu
    have h1 : HasDerivAt (fun y : ℝ ↦ 3 * y ^ (-5 / 2 : ℝ))
        (3 * ((-5 / 2 : ℝ) * u ^ (-5 / 2 - 1 : ℝ))) u :=
      (Real.hasDerivAt_rpow_const (Or.inl hu.ne')).const_mul 3
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ (-1 / 2 : ℝ))
        ((-1 / 2 : ℝ) * u ^ (-1 / 2 - 1 : ℝ)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu.ne')
    refine (h1.fun_sub h2).congr_deriv ?_
    have hexp : u ^ (-1 / 2 - 1 : ℝ) = u ^ (-7 / 2 : ℝ) * u ^ 2 := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu]
      norm_num
    have hexp2 : u ^ (-5 / 2 - 1 : ℝ) = u ^ (-7 / 2 : ℝ) := by norm_num
    rw [hexp, hexp2]
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
  · intro u hu
    exact (hderiv u (hs15.trans_le hu)).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    exact (hderiv u (hs15.trans hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ici, Set.mem_Ioi] at hu
    rw [(hderiv u (hs15.trans hu)).deriv]
    have husq : 15 ≤ u ^ 2 := by
      have hsq : Real.sqrt 15 ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hs15.le hu.le 2
      rwa [Real.sq_sqrt (by norm_num)] at hsq
    have hrpos : 0 ≤ u ^ (-7 / 2 : ℝ) := Real.rpow_nonneg (hs15.trans hu).le _
    exact mul_nonneg (by linarith) hrpos

private lemma six_lt_log_nine_hundred : 6 < Real.log 900 := by
  have he6 : Real.exp 6 < 900 := by
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc
      Real.exp 6 = Real.exp ((6 : ℕ) * 1) := by norm_num
      _ = Real.exp 1 ^ 6 := Real.exp_nat_mul 1 6
      _ < 3 ^ 6 := pow_lt_pow_left₀ he1 hpos (by norm_num)
      _ < 900 := by norm_num
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 6) he6

private lemma psi_log_nine_tenth_ge {m : ℝ} (hm : (10 : ℝ) ^ 3 ≤ m) :
    -(11 / 10) / Real.sqrt (Real.log m) ≤
      (3 - Real.log (9 * m / 10) ^ 2) / Real.log (9 * m / 10) ^ (5 / 2 : ℝ) := by
  have hm900 : 900 ≤ 9 * m / 10 := by linarith
  have hL9 : 6 < Real.log (9 * m / 10) :=
    six_lt_log_nine_hundred.trans_le (Real.log_le_log (by norm_num) hm900)
  have hm_gt : 9 * m / 10 < m := by linarith
  have hLm : 6 < Real.log m :=
    hL9.trans (Real.log_lt_log (by linarith) hm_gt)
  have hL9_pos : 0 < Real.log (9 * m / 10) := by linarith
  have hLm_pos : 0 < Real.log m := by linarith
  have hlog_ten_ninths : Real.log (10 / 9 : ℝ) ≤ 1 / 9 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    calc
      (10 / 9 : ℝ) = 1 / 9 + 1 := by norm_num
      _ ≤ Real.exp (1 / 9) := Real.add_one_le_exp (1 / 9 : ℝ)
  have hdiff : Real.log m - Real.log (9 * m / 10) = Real.log (10 / 9 : ℝ) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    congr 1
    field_simp
  have hratio : Real.log m ≤ (11 / 10 : ℝ) ^ 2 * Real.log (9 * m / 10) := by
    nlinarith
  have hsqrt_le : Real.sqrt (Real.log m) ≤ 11 / 10 * Real.sqrt (Real.log (9 * m / 10)) := by
    calc
      Real.sqrt (Real.log m)
          ≤ Real.sqrt ((11 / 10 : ℝ) ^ 2 * Real.log (9 * m / 10)) := Real.sqrt_le_sqrt hratio
      _ = 11 / 10 * Real.sqrt (Real.log (9 * m / 10)) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hinv : 1 / Real.sqrt (Real.log (9 * m / 10)) ≤ 11 / 10 / Real.sqrt (Real.log m) := by
    have hs1 : 0 < Real.sqrt (Real.log (9 * m / 10)) := Real.sqrt_pos.mpr hL9_pos
    have hs2 : 0 < Real.sqrt (Real.log m) := Real.sqrt_pos.mpr hLm_pos
    rw [div_le_div_iff₀ hs1 hs2]
    linarith
  have hrpow : Real.log (9 * m / 10) ^ (5 / 2 : ℝ) =
      Real.log (9 * m / 10) ^ 2 * Real.sqrt (Real.log (9 * m / 10)) := by
    rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hL9_pos,
      Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hstep : -(1 / Real.sqrt (Real.log (9 * m / 10))) ≤
      (3 - Real.log (9 * m / 10) ^ 2) / Real.log (9 * m / 10) ^ (5 / 2 : ℝ) := by
    rw [← neg_div, hrpow]
    have hs1 : 0 < Real.sqrt (Real.log (9 * m / 10)) := Real.sqrt_pos.mpr hL9_pos
    rw [div_le_div_iff₀ hs1 (by positivity)]
    nlinarith
  rw [neg_div]
  linarith

private lemma psi_log_le {m : ℝ} (hm : (10 : ℝ) ^ 3 ≤ m) :
    (3 - Real.log m ^ 2) / Real.log m ^ (5 / 2 : ℝ) ≤
      -(9 / 10) / Real.sqrt (Real.log m) := by
  have hLm : 6 < Real.log m :=
    six_lt_log_nine_hundred.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hLm_pos : 0 < Real.log m := by linarith
  have hrpow : Real.log m ^ (5 / 2 : ℝ) = Real.log m ^ 2 * Real.sqrt (Real.log m) := by
    rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hLm_pos,
      Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hquad : (3 - Real.log m ^ 2) / Real.log m ^ 2 ≤ -(9 / 10 : ℝ) := by
    rw [div_le_iff₀ (sq_pos_of_pos hLm_pos)]
    nlinarith
  rw [hrpow, ← div_div]
  exact div_le_div_of_nonneg_right hquad (Real.sqrt_nonneg _)

private lemma sub_ge_second_deriv_nonneg {m t : ℝ} (hm : (10 : ℝ) ^ 3 ≤ m)
    (htm : t ≤ m / 10) :
    0 ≤ sqrtDivLogDeriv2 (m - t) - 2 * sqrtDivLogDeriv2 m := by
  have hm_pos : 0 < m := by linarith
  have hmt900 : 900 ≤ m - t := by linarith
  have hmt9 : 9 * m / 10 ≤ m - t := by linarith
  have hmt1 : 1 < m - t := by linarith
  have hm1 : 1 < m := by linarith
  rw [sqrtDivLogDeriv2_eq_sub_div hmt1, sqrtDivLogDeriv2_eq_sub_div hm1]
  set q : ℝ := (m - t) / m
  have hq_ge : 9 / 10 ≤ q := by
    change 9 / 10 ≤ (m - t) / m
    rw [le_div_iff₀ hm_pos]
    linarith
  have hq_pos : 0 < q := by linarith
  have hmt_eq : m - t = q * m := by
    dsimp [q]
    exact (div_mul_cancel₀ (m - t) hm_pos.ne').symm
  have hmt_rpow : (m - t) ^ (3 / 2 : ℝ) = q ^ (3 / 2 : ℝ) * m ^ (3 / 2 : ℝ) := by
    rw [hmt_eq, Real.mul_rpow hq_pos.le hm_pos.le]
  have hL9 : 6 < Real.log (9 * m / 10) :=
    six_lt_log_nine_hundred.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hs15_le : Real.sqrt 15 ≤ Real.log (9 * m / 10) := by
    have hs15 : Real.sqrt 15 < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hL_le : Real.log (9 * m / 10) ≤ Real.log (m - t) :=
    Real.log_le_log (by linarith) hmt9
  have hmono : (3 - Real.log (9 * m / 10) ^ 2) / Real.log (9 * m / 10) ^ (5 / 2 : ℝ) ≤
      (3 - Real.log (m - t) ^ 2) / Real.log (m - t) ^ (5 / 2 : ℝ) := by
    rw [auxPsi_eq (by linarith), auxPsi_eq (by linarith)]
    exact auxPsi_monotoneOn hs15_le (hs15_le.trans hL_le) hL_le
  have hlow := (psi_log_nine_tenth_ge hm).trans hmono
  have hhigh := psi_log_le hm
  have hq_rpow : 27 / 40 ≤ q ^ (3 / 2 : ℝ) := by
    have hsqrt_q : 3 / 4 ≤ Real.sqrt q := by
      rw [Real.le_sqrt (by norm_num) hq_pos.le]
      linarith
    have hq_split : q ^ (3 / 2 : ℝ) = q * Real.sqrt q := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hq_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [hq_split]
    nlinarith
  have hq_rpow_pos : 0 < q ^ (3 / 2 : ℝ) := by linarith
  have hm_rpow_pos : 0 < m ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hLm_pos : 0 < Real.log m := Real.log_pos hm1
  have hsLm_pos : 0 < Real.sqrt (Real.log m) := Real.sqrt_pos.mpr hLm_pos
  have hterm1 : -(11 / 10) / (q ^ (3 / 2 : ℝ) * Real.sqrt (Real.log m)) ≤
      (3 - Real.log (m - t) ^ 2) / (q ^ (3 / 2 : ℝ) * Real.log (m - t) ^ (5 / 2 : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right hlow hq_rpow_pos.le
    simpa [div_div, mul_comm] using hdiv
  have hnum_cmp : -(44 / 27) / Real.sqrt (Real.log m) ≤
      -(11 / 10) / (q ^ (3 / 2 : ℝ) * Real.sqrt (Real.log m)) := by
    rw [div_le_div_iff₀ hsLm_pos (mul_pos hq_rpow_pos hsLm_pos)]
    nlinarith
  have hcomb : 0 ≤ (3 - Real.log (m - t) ^ 2) /
        (q ^ (3 / 2 : ℝ) * Real.log (m - t) ^ (5 / 2 : ℝ)) -
      2 * ((3 - Real.log m ^ 2) / Real.log m ^ (5 / 2 : ℝ)) := by
    have h44 : -(9 / 5) / Real.sqrt (Real.log m) ≤ -(44 / 27) / Real.sqrt (Real.log m) :=
      div_le_div_of_nonneg_right (by norm_num) hsLm_pos.le
    have hhigh2 : 2 * ((3 - Real.log m ^ 2) / Real.log m ^ (5 / 2 : ℝ)) ≤
        -(9 / 5) / Real.sqrt (Real.log m) := by
      calc
        2 * ((3 - Real.log m ^ 2) / Real.log m ^ (5 / 2 : ℝ))
            ≤ 2 * (-(9 / 10) / Real.sqrt (Real.log m)) :=
          mul_le_mul_of_nonneg_left hhigh (by norm_num)
        _ = -(9 / 5) / Real.sqrt (Real.log m) := by ring
    linarith
  have hfactor :
      (3 - Real.log (m - t) ^ 2) / (4 * (m - t) ^ (3 / 2 : ℝ) * Real.log (m - t) ^ (5 / 2 : ℝ)) -
        2 * ((3 - Real.log m ^ 2) / (4 * m ^ (3 / 2 : ℝ) * Real.log m ^ (5 / 2 : ℝ))) =
      ((3 - Real.log (m - t) ^ 2) / (q ^ (3 / 2 : ℝ) * Real.log (m - t) ^ (5 / 2 : ℝ)) -
        2 * ((3 - Real.log m ^ 2) / Real.log m ^ (5 / 2 : ℝ))) / (4 * m ^ (3 / 2 : ℝ)) := by
    rw [hmt_rpow]
    ring
  rw [hfactor]
  exact div_nonneg hcomb (by positivity)

/-- Second-order Taylor lower bound: for $m \ge 10^3$ and $0 \le x \le m / 10$,
$f(m) - x f'(m) + x^2 f''(m) \le f(m - x)$. -/
theorem sqrtDivLog_sub_ge {m x : ℝ} (hm : (10 : ℝ) ^ 3 ≤ m) (hx0 : 0 ≤ x) (hxm : x ≤ m / 10) :
    sqrtDivLog m - x * sqrtDivLogDeriv m + x ^ 2 * sqrtDivLogDeriv2 m ≤ sqrtDivLog (m - x) := by
  let g : ℝ → ℝ := fun t ↦
    sqrtDivLog (m - t) - sqrtDivLog m + t * sqrtDivLogDeriv m - t ^ 2 * sqrtDivLogDeriv2 m
  let g1 : ℝ → ℝ := fun t ↦
    -sqrtDivLogDeriv (m - t) + sqrtDivLogDeriv m - 2 * t * sqrtDivLogDeriv2 m
  let g2 : ℝ → ℝ := fun t ↦ sqrtDivLogDeriv2 (m - t) - 2 * sqrtDivLogDeriv2 m
  have hg_deriv : ∀ t ≤ m / 10, HasDerivAt g (g1 t) t := by
    intro t ht
    have hmt1 : 1 < m - t := by linarith
    have hsub : HasDerivAt (fun y : ℝ ↦ m - y) (0 - 1) t :=
      (hasDerivAt_const t m).fun_sub (hasDerivAt_id t)
    have hf : HasDerivAt (fun y : ℝ ↦ sqrtDivLog (m - y))
        (((0 : ℝ) - 1) • sqrtDivLogDeriv (m - t)) t :=
      (hasDerivAt_sqrtDivLog hmt1).scomp t hsub
    have hlin : HasDerivAt (fun y : ℝ ↦ y * sqrtDivLogDeriv m) (1 * sqrtDivLogDeriv m) t :=
      (hasDerivAt_id t).mul_const (sqrtDivLogDeriv m)
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 * sqrtDivLogDeriv2 m)
        (((2 : ℕ) * t ^ (2 - 1)) * sqrtDivLogDeriv2 m) t :=
      (hasDerivAt_pow 2 t).mul_const (sqrtDivLogDeriv2 m)
    refine (((hf.fun_sub (hasDerivAt_const t (sqrtDivLog m))).fun_add hlin).fun_sub hsq).congr_deriv
      ?_
    simp only [g1, smul_eq_mul, Nat.cast_ofNat]
    ring
  have hg1_deriv : ∀ t ≤ m / 10, HasDerivAt g1 (g2 t) t := by
    intro t ht
    have hmt1 : 1 < m - t := by linarith
    have hsub : HasDerivAt (fun y : ℝ ↦ m - y) (0 - 1) t :=
      (hasDerivAt_const t m).fun_sub (hasDerivAt_id t)
    have hf1 : HasDerivAt (fun y : ℝ ↦ -sqrtDivLogDeriv (m - y))
        (-(((0 : ℝ) - 1) • sqrtDivLogDeriv2 (m - t))) t :=
      ((hasDerivAt_sqrtDivLogDeriv hmt1).scomp t hsub).fun_neg
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y * sqrtDivLogDeriv2 m)
        ((2 * 1) * sqrtDivLogDeriv2 m) t :=
      ((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const (sqrtDivLogDeriv2 m)
    refine ((hf1.fun_add (hasDerivAt_const t (sqrtDivLogDeriv m))).fun_sub hlin).congr_deriv ?_
    simp only [g2, smul_eq_mul]
    ring
  have hg1_mono : MonotoneOn g1 (Set.Icc 0 (m / 10)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (m / 10)) ?_ ?_ ?_
    · intro t ht
      exact (hg1_deriv t ht.2).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hg1_deriv t ht.2.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hg1_deriv t ht.2.le).deriv]
      exact sub_ge_second_deriv_nonneg hm ht.2.le
  have hg_mono : MonotoneOn g (Set.Icc 0 (m / 10)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (m / 10)) ?_ ?_ ?_
    · intro t ht
      exact (hg_deriv t ht.2).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hg_deriv t ht.2.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hg_deriv t ht.2.le).deriv]
      have hg1_zero : g1 0 = 0 := by norm_num [g1]
      rw [← hg1_zero]
      exact hg1_mono ⟨le_rfl, by positivity⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
  have hg_zero : g 0 = 0 := by norm_num [g]
  have hg_nonneg : 0 ≤ g x := by
    rw [← hg_zero]
    exact hg_mono ⟨le_rfl, by positivity⟩ ⟨hx0, hxm⟩ hx0
  dsimp [g] at hg_nonneg
  linarith

/-! ### 3. Exponential rational bounds -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hd : ∀ x ≥ 0, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ 0, 0 ≤ f' x) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ f z := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro x hx
      exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hd x hx.le).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hd x hx.le).deriv]
      exact hf' x hx.le
  exact hf0.trans (hmono (le_rfl : (0 : ℝ) ≤ 0) hz hz)

/-- Evenness of $\frac{e^z}{(e^z - 1)^2}$ under $z \mapsto -z$. -/
theorem exp_div_exp_sub_one_sq_eq (z : ℝ) :
    Real.exp z / (Real.exp z - 1) ^ 2 = Real.exp (-z) / (Real.exp (-z) - 1) ^ 2 := by
  by_cases hz : z = 0
  · subst hz
    simp
  · have hexp_pos : 0 < Real.exp z := Real.exp_pos z
    have hexp_ne1 : Real.exp z ≠ 1 := fun h ↦ hz (by simpa using congrArg Real.log h)
    have hexp_sub_ne : Real.exp z - 1 ≠ 0 := sub_ne_zero.mpr hexp_ne1
    have hsub : Real.exp (-z) - 1 = -(Real.exp z - 1) / Real.exp z := by
      rw [Real.exp_neg]
      field_simp
      ring
    rw [hsub, Real.exp_neg, div_pow, neg_sq]
    field_simp

/-- Identity $\frac{e^{-z}}{(1 - e^{-z})^2} = \frac{e^z}{(e^z - 1)^2}$ for all
$z \in \mathbb{R}$. -/
theorem exp_neg_div_one_sub_exp_neg_sq_eq (z : ℝ) :
    Real.exp (-z) / (1 - Real.exp (-z)) ^ 2 = Real.exp z / (Real.exp z - 1) ^ 2 := by
  rw [exp_div_exp_sub_one_sq_eq z]
  congr 1
  ring

/-- Lower bound $\frac{1}{z^2} - \frac{1}{12} \le \frac{e^z}{(e^z - 1)^2}$ for all $z > 0$. -/
theorem inv_sq_sub_one_div_twelve_le_exp_div_exp_sub_one_sq {z : ℝ} (hz : 0 < z) :
    1 / z ^ 2 - 1 / 12 ≤ Real.exp z / (Real.exp z - 1) ^ 2 := by
  let c : ℝ → ℝ := fun x ↦ Real.exp x + Real.exp (-x)
  let s : ℝ → ℝ := fun x ↦ Real.exp x - Real.exp (-x)
  have hc : ∀ x, HasDerivAt c (s x) x := fun x ↦ by
    refine ((Real.hasDerivAt_exp x).fun_add ((hasDerivAt_id x).fun_neg).exp).congr_deriv ?_
    dsimp [s]
    ring
  have hs : ∀ x, HasDerivAt s (c x) x := fun x ↦ by
    refine ((Real.hasDerivAt_exp x).fun_sub ((hasDerivAt_id x).fun_neg).exp).congr_deriv ?_
    dsimp [c]
    ring
  let g0 : ℝ → ℝ := fun x ↦ (x ^ 2 - 12) * c x + 10 * x ^ 2 + 24
  let g1 : ℝ → ℝ := fun x ↦ (x ^ 2 - 12) * s x + 2 * x * c x + 20 * x
  let g2 : ℝ → ℝ := fun x ↦ (x ^ 2 - 10) * c x + 4 * x * s x + 20
  let g3 : ℝ → ℝ := fun x ↦ (x ^ 2 - 6) * s x + 6 * x * c x
  let g4 : ℝ → ℝ := fun x ↦ x ^ 2 * c x + 8 * x * s x
  have hd0 : ∀ x ≥ 0, HasDerivAt g0 (g1 x) x := fun x _ ↦ by
    have hp1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 12) ((2 : ℕ) * x ^ (2 - 1)) x :=
      (hasDerivAt_pow 2 x).sub_const 12
    have hp2 : HasDerivAt (fun y : ℝ ↦ 10 * y ^ 2) (10 * ((2 : ℕ) * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_mul 10
    refine (((hp1.fun_mul (hc x)).fun_add hp2).add_const 24).congr_deriv ?_
    simp only [g1, Nat.cast_ofNat]
    ring
  have hd1 : ∀ x ≥ 0, HasDerivAt g1 (g2 x) x := fun x _ ↦ by
    have hp1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 12) ((2 : ℕ) * x ^ (2 - 1)) x :=
      (hasDerivAt_pow 2 x).sub_const 12
    have hp2 : HasDerivAt (fun y : ℝ ↦ 2 * y) (2 * 1) x := (hasDerivAt_id x).const_mul 2
    have hp3 : HasDerivAt (fun y : ℝ ↦ 20 * y) (20 * 1) x := (hasDerivAt_id x).const_mul 20
    refine (((hp1.fun_mul (hs x)).fun_add (hp2.fun_mul (hc x))).fun_add hp3).congr_deriv ?_
    simp only [g2, Nat.cast_ofNat]
    ring
  have hd2 : ∀ x ≥ 0, HasDerivAt g2 (g3 x) x := fun x _ ↦ by
    have hp1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 10) ((2 : ℕ) * x ^ (2 - 1)) x :=
      (hasDerivAt_pow 2 x).sub_const 10
    have hp2 : HasDerivAt (fun y : ℝ ↦ 4 * y) (4 * 1) x := (hasDerivAt_id x).const_mul 4
    refine (((hp1.fun_mul (hc x)).fun_add (hp2.fun_mul (hs x))).add_const 20).congr_deriv ?_
    simp only [g3, Nat.cast_ofNat]
    ring
  have hd3 : ∀ x ≥ 0, HasDerivAt g3 (g4 x) x := fun x _ ↦ by
    have hp1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 - 6) ((2 : ℕ) * x ^ (2 - 1)) x :=
      (hasDerivAt_pow 2 x).sub_const 6
    have hp2 : HasDerivAt (fun y : ℝ ↦ 6 * y) (6 * 1) x := (hasDerivAt_id x).const_mul 6
    refine ((hp1.fun_mul (hs x)).fun_add (hp2.fun_mul (hc x))).congr_deriv ?_
    simp only [g4, Nat.cast_ofNat]
    ring
  have hg4 : ∀ x ≥ 0, 0 ≤ g4 x := fun x hx ↦ by
    have hc_pos : 0 ≤ c x := by
      dsimp [c]
      positivity
    have hs_nonneg : 0 ≤ s x := by
      dsimp [s]
      linarith [Real.exp_le_exp.mpr (show -x ≤ x by linarith)]
    dsimp [g4]
    positivity
  have hg3 : ∀ x ≥ 0, 0 ≤ g3 x := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (by norm_num [g3, c, s]) hd3 hg4 hx
  have hg2 : ∀ x ≥ 0, 0 ≤ g2 x := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (by norm_num [g2, c, s]) hd2 hg3 hx
  have hg1 : ∀ x ≥ 0, 0 ≤ g1 x := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (by norm_num [g1, c, s]) hd1 hg2 hx
  have hg0 : 0 ≤ g0 z :=
    nonneg_of_hasDerivAt_nonneg (by norm_num [g0, c]) hd0 hg1 hz.le
  have hexp_gt : 1 < Real.exp z := Real.one_lt_exp_iff.mpr hz
  have hexp_sub_pos : 0 < (Real.exp z - 1) ^ 2 := by positivity
  have hprod : 0 ≤ Real.exp z * g0 z := mul_nonneg (Real.exp_pos z).le hg0
  have hid : Real.exp z * g0 z =
      12 * z ^ 2 * Real.exp z - (12 - z ^ 2) * (Real.exp z - 1) ^ 2 := by
    dsimp [g0, c]
    rw [Real.exp_neg]
    have hexp_ne : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
    field_simp
    ring
  rw [hid] at hprod
  rw [show 1 / z ^ 2 - 1 / 12 = (12 - z ^ 2) / (12 * z ^ 2) by field_simp]
  rw [div_le_div_iff₀ (by positivity) hexp_sub_pos]
  linarith

/-- Upper bound $\frac{e^z}{(e^z - 1)^2} \le \frac{1}{z^2}$ for all $z > 0$. -/
theorem exp_div_exp_sub_one_sq_le_inv_sq {z : ℝ} (hz : 0 < z) :
    Real.exp z / (Real.exp z - 1) ^ 2 ≤ 1 / z ^ 2 := by
  let f : ℝ → ℝ := fun w ↦ Real.exp w - Real.exp (-w) - 2 * w
  let f' : ℝ → ℝ := fun w ↦ Real.exp w + Real.exp (-w) - 2
  have hd : ∀ w ≥ 0, HasDerivAt f (f' w) w := fun w _ ↦ by
    have hneg := ((hasDerivAt_id w).fun_neg).exp
    have hlin := (hasDerivAt_id w).const_mul 2
    refine (((Real.hasDerivAt_exp w).fun_sub hneg).fun_sub hlin).congr_deriv ?_
    dsimp [f']
    ring
  have hf' : ∀ w ≥ 0, 0 ≤ f' w := fun w _ ↦ by
    dsimp [f']
    rw [Real.exp_neg]
    have hw_pos : 0 < Real.exp w := Real.exp_pos w
    have hsq : 0 ≤ (Real.exp w - 1) ^ 2 / Real.exp w := by positivity
    have hid : Real.exp w + (Real.exp w)⁻¹ - 2 = (Real.exp w - 1) ^ 2 / Real.exp w := by
      field_simp
      ring
    linarith
  have hf_half : 0 ≤ f (z / 2) :=
    nonneg_of_hasDerivAt_nonneg (by norm_num [f]) hd hf' (by positivity)
  have hsinh : z ≤ Real.exp (z / 2) - Real.exp (-(z / 2)) := by
    dsimp [f] at hf_half
    linarith
  have hsq : z ^ 2 ≤ (Real.exp (z / 2) - Real.exp (-(z / 2))) ^ 2 :=
    pow_le_pow_left₀ hz.le hsinh 2
  have hmul := mul_le_mul_of_nonneg_left hsq (Real.exp_pos z).le
  have hid : Real.exp z * (Real.exp (z / 2) - Real.exp (-(z / 2))) ^ 2 =
      (Real.exp z - 1) ^ 2 := by
    have hez : Real.exp z = Real.exp (z / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hez, Real.exp_neg]
    have hpos : Real.exp (z / 2) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  rw [hid, mul_comm] at hmul
  have hexp_gt : 1 < Real.exp z := Real.one_lt_exp_iff.mpr hz
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Upper bound $\frac{e^{-z}}{(1 - e^{-z})^2} \le \frac{1}{z^2}$ for all $z > 0$. -/
theorem exp_neg_div_one_sub_exp_neg_sq_le_inv_sq {z : ℝ} (hz : 0 < z) :
    Real.exp (-z) / (1 - Real.exp (-z)) ^ 2 ≤ 1 / z ^ 2 := by
  rw [exp_neg_div_one_sub_exp_neg_sq_eq]
  exact exp_div_exp_sub_one_sq_le_inv_sq hz

/-- Two-sided uniform approximation $\left|\frac{e^z}{(e^z - 1)^2} - \frac{1}{z^2}\right| \le
\frac{1}{12}$ for all $z > 0$. -/
theorem abs_exp_div_exp_sub_one_sq_sub_inv_sq_le {z : ℝ} (hz : 0 < z) :
    |Real.exp z / (Real.exp z - 1) ^ 2 - 1 / z ^ 2| ≤ 1 / 12 := by
  rw [abs_le]
  constructor
  · linarith [inv_sq_sub_one_div_twelve_le_exp_div_exp_sub_one_sq hz]
  · linarith [exp_div_exp_sub_one_sq_le_inv_sq hz]

/-- Lower bound $1 \le \frac{(e^z + 1) z - e^z + 1}{e^z - 1}$ for all $z > 0$. -/
theorem one_le_exp_add_one_mul_sub_div {z : ℝ} (hz : 0 < z) :
    1 ≤ ((Real.exp z + 1) * z - Real.exp z + 1) / (Real.exp z - 1) := by
  let p : ℝ → ℝ := fun x ↦ (Real.exp x + 1) * x - 2 * Real.exp x + 2
  let p1 : ℝ → ℝ := fun x ↦ x * Real.exp x - Real.exp x + 1
  let p2 : ℝ → ℝ := fun x ↦ x * Real.exp x
  have hd1 : ∀ x ≥ 0, HasDerivAt p (p1 x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp y + 1) (Real.exp x) x :=
      (Real.hasDerivAt_exp x).add_const 1
    refine (((h1.fun_mul (hasDerivAt_id x)).fun_sub
      ((Real.hasDerivAt_exp x).const_mul 2)).add_const 2).congr_deriv ?_
    dsimp [p1]
    ring
  have hd2 : ∀ x ≥ 0, HasDerivAt p1 (p2 x) x := fun x _ ↦ by
    refine ((((hasDerivAt_id x).fun_mul (Real.hasDerivAt_exp x)).fun_sub
      (Real.hasDerivAt_exp x)).add_const 1).congr_deriv ?_
    dsimp [p2]
    ring
  have hp1 : ∀ x ≥ 0, 0 ≤ p1 x := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (by norm_num [p1]) hd2
      (fun y hy ↦ mul_nonneg hy (Real.exp_pos y).le) hx
  have hp : 0 ≤ p z := nonneg_of_hasDerivAt_nonneg (by norm_num [p]) hd1 hp1 hz.le
  have hexp_gt : 1 < Real.exp z := Real.one_lt_exp_iff.mpr hz
  rw [one_le_div (by linarith)]
  dsimp [p] at hp
  linarith

/-- Upper bound $\frac{(e^z + 1) z - e^z + 1}{e^z - 1} \le 1 + z^2$ for all $z > 0$. -/
theorem exp_add_one_mul_sub_div_le_one_add_sq {z : ℝ} (hz : 0 < z) :
    ((Real.exp z + 1) * z - Real.exp z + 1) / (Real.exp z - 1) ≤ 1 + z ^ 2 := by
  let q : ℝ → ℝ := fun x ↦ (2 - x + x ^ 2) * Real.exp x - (2 + x + x ^ 2)
  let q' : ℝ → ℝ := fun x ↦ (1 + x + x ^ 2) * Real.exp x - (1 + 2 * x)
  have hd : ∀ x ≥ 0, HasDerivAt q (q' x) x := fun x _ ↦ by
    have hp1 : HasDerivAt (fun y : ℝ ↦ 2 - y + y ^ 2) (0 - 1 + (2 : ℕ) * x ^ (2 - 1)) x :=
      ((hasDerivAt_const x (2 : ℝ)).fun_sub (hasDerivAt_id x)).fun_add (hasDerivAt_pow 2 x)
    have hp2 : HasDerivAt (fun y : ℝ ↦ 2 + y + y ^ 2) (0 + 1 + (2 : ℕ) * x ^ (2 - 1)) x :=
      ((hasDerivAt_const x (2 : ℝ)).fun_add (hasDerivAt_id x)).fun_add (hasDerivAt_pow 2 x)
    refine ((hp1.fun_mul (Real.hasDerivAt_exp x)).fun_sub hp2).congr_deriv ?_
    simp only [q', Nat.cast_ofNat]
    ring
  have hq' : ∀ x ≥ 0, 0 ≤ q' x := fun x hx ↦ by
    have hexp_ge : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    have hmul : (1 + x + x ^ 2) * (x + 1) ≤ (1 + x + x ^ 2) * Real.exp x :=
      mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    dsimp [q']
    nlinarith
  have hq : 0 ≤ q z := nonneg_of_hasDerivAt_nonneg (by norm_num [q]) hd hq' hz.le
  have hexp_gt : 1 < Real.exp z := Real.one_lt_exp_iff.mpr hz
  rw [div_le_iff₀ (by linarith)]
  dsimp [q] at hq
  nlinarith

/-- Lower bound $\frac{1}{z^2} - \frac{1}{12} \le \frac{e^z ((e^z + 1) z - e^z + 1)}{(e^z - 1)^3}$
for all $z > 0$. -/
theorem inv_sq_sub_one_div_twelve_le_exp_cubic_quot {z : ℝ} (hz : 0 < z) :
    1 / z ^ 2 - 1 / 12 ≤
      Real.exp z * ((Real.exp z + 1) * z - Real.exp z + 1) / (Real.exp z - 1) ^ 3 := by
  have hexp_gt : 1 < Real.exp z := Real.one_lt_exp_iff.mpr hz
  have hsub : 0 < Real.exp z - 1 := by linarith
  have hpos : 0 ≤ Real.exp z / (Real.exp z - 1) ^ 2 := by positivity
  have hsplit :
      Real.exp z * ((Real.exp z + 1) * z - Real.exp z + 1) / (Real.exp z - 1) ^ 3 =
        (Real.exp z / (Real.exp z - 1) ^ 2) *
          (((Real.exp z + 1) * z - Real.exp z + 1) / (Real.exp z - 1)) := by
    field_simp
  rw [hsplit]
  calc
    1 / z ^ 2 - 1 / 12 ≤ Real.exp z / (Real.exp z - 1) ^ 2 :=
      inv_sq_sub_one_div_twelve_le_exp_div_exp_sub_one_sq hz
    _ = (Real.exp z / (Real.exp z - 1) ^ 2) * 1 := (mul_one _).symm
    _ ≤ (Real.exp z / (Real.exp z - 1) ^ 2) *
          (((Real.exp z + 1) * z - Real.exp z + 1) / (Real.exp z - 1)) :=
      mul_le_mul_of_nonneg_left (one_le_exp_add_one_mul_sub_div hz) hpos

/-- Upper bound $\frac{e^z ((e^z + 1) z - e^z + 1)}{(e^z - 1)^3} \le \frac{1}{z^2} + 1$ for all
$z > 0$. -/
theorem exp_cubic_quot_le_inv_sq_add_one {z : ℝ} (hz : 0 < z) :
    Real.exp z * ((Real.exp z + 1) * z - Real.exp z + 1) / (Real.exp z - 1) ^ 3 ≤
      1 / z ^ 2 + 1 := by
  have hexp_gt : 1 < Real.exp z := Real.one_lt_exp_iff.mpr hz
  have hsub : 0 < Real.exp z - 1 := by linarith
  have hpos2 : 0 ≤ ((Real.exp z + 1) * z - Real.exp z + 1) / (Real.exp z - 1) :=
    zero_le_one.trans (one_le_exp_add_one_mul_sub_div hz)
  have hsplit :
      Real.exp z * ((Real.exp z + 1) * z - Real.exp z + 1) / (Real.exp z - 1) ^ 3 =
        (Real.exp z / (Real.exp z - 1) ^ 2) *
          (((Real.exp z + 1) * z - Real.exp z + 1) / (Real.exp z - 1)) := by
    field_simp
  rw [hsplit]
  calc
    (Real.exp z / (Real.exp z - 1) ^ 2) *
          (((Real.exp z + 1) * z - Real.exp z + 1) / (Real.exp z - 1))
        ≤ (1 / z ^ 2) * (1 + z ^ 2) :=
      mul_le_mul (exp_div_exp_sub_one_sq_le_inv_sq hz)
        (exp_add_one_mul_sub_div_le_one_add_sq hz) hpos2 (by positivity)
    _ = 1 / z ^ 2 + 1 := by
      field_simp

/-- Two-sided uniform approximation
$\left|\frac{e^z ((e^z + 1) z - e^z + 1)}{(e^z - 1)^3} - \frac{1}{z^2}\right| \le 1$ for all
$z > 0$. -/
theorem abs_exp_cubic_quot_sub_inv_sq_le_one {z : ℝ} (hz : 0 < z) :
    |Real.exp z * ((Real.exp z + 1) * z - Real.exp z + 1) / (Real.exp z - 1) ^ 3 - 1 / z ^ 2| ≤
      1 := by
  rw [abs_le]
  constructor
  · linarith [inv_sq_sub_one_div_twelve_le_exp_cubic_quot hz]
  · linarith [exp_cubic_quot_le_inv_sq_add_one hz]

/-- Algebraic identity $\frac{e^{-z}}{(1 - e^{-z})^4} = \frac{e^{3z}}{(e^z - 1)^4}$ for all
$z \in \mathbb{R}$. -/
theorem exp_neg_div_one_sub_exp_neg_pow_four_eq (z : ℝ) :
    Real.exp (-z) / (1 - Real.exp (-z)) ^ 4 = Real.exp (3 * z) / (Real.exp z - 1) ^ 4 := by
  by_cases hz : z = 0
  · subst hz
    simp
  · have hexp_pos : 0 < Real.exp z := Real.exp_pos z
    have hexp_ne1 : Real.exp z ≠ 1 := fun h ↦ hz (by simpa using congrArg Real.log h)
    have hexp_ne : Real.exp z - 1 ≠ 0 := sub_ne_zero.mpr hexp_ne1
    have hsub : 1 - Real.exp (-z) = (Real.exp z - 1) / Real.exp z := by
      rw [Real.exp_neg]
      field_simp
    have he3 : Real.exp (3 * z) = Real.exp z ^ 3 := by
      rw [show (3 : ℝ) * z = (3 : ℕ) * z by norm_num, Real.exp_nat_mul]
    rw [hsub, Real.exp_neg, he3, div_pow]
    field_simp

/-- Upper bound $\frac{e^{3z}}{(e^z - 1)^4} \le \frac{3}{z^4}$ for $0 < z < 1$. -/
theorem exp_three_mul_div_exp_sub_one_pow_four_le {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    Real.exp (3 * z) / (Real.exp z - 1) ^ 4 ≤ 3 / z ^ 4 := by
  have hexp_gt : 1 < Real.exp z := Real.one_lt_exp_iff.mpr hz0
  have hsub : 0 < Real.exp z - 1 := by linarith
  have hbase : Real.exp z / (Real.exp z - 1) ^ 2 ≤ 1 / z ^ 2 :=
    exp_div_exp_sub_one_sq_le_inv_sq hz0
  have hbase_nonneg : 0 ≤ Real.exp z / (Real.exp z - 1) ^ 2 := by positivity
  have hsq : (Real.exp z / (Real.exp z - 1) ^ 2) ^ 2 ≤ (1 / z ^ 2) ^ 2 :=
    pow_le_pow_left₀ hbase_nonneg hbase 2
  have hexp_lt3 : Real.exp z < 3 :=
    (Real.exp_lt_exp.mpr hz1).trans Real.exp_one_lt_three
  have hfactor : Real.exp (3 * z) / (Real.exp z - 1) ^ 4 =
      Real.exp z * (Real.exp z / (Real.exp z - 1) ^ 2) ^ 2 := by
    have he3 : Real.exp (3 * z) = Real.exp z ^ 3 := by
      rw [show (3 : ℝ) * z = (3 : ℕ) * z by norm_num, Real.exp_nat_mul]
    rw [he3]
    field_simp
  rw [hfactor]
  calc
    Real.exp z * (Real.exp z / (Real.exp z - 1) ^ 2) ^ 2
        ≤ 3 * (1 / z ^ 2) ^ 2 :=
      mul_le_mul hexp_lt3.le hsq (by positivity) (by norm_num)
    _ = 3 / z ^ 4 := by ring

/-- Upper bound $\frac{e^{-z}}{(1 - e^{-z})^4} \le \frac{3}{z^4}$ for $0 < z < 1$. -/
theorem exp_neg_div_one_sub_exp_neg_pow_four_le {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    Real.exp (-z) / (1 - Real.exp (-z)) ^ 4 ≤ 3 / z ^ 4 := by
  rw [exp_neg_div_one_sub_exp_neg_pow_four_eq]
  exact exp_three_mul_div_exp_sub_one_pow_four_le hz0 hz1

/-! ### 4. Arithmetico-geometric series, harmonic tails, and floor-logarithm bounds -/

/-- Summability of the arithmetico-geometric series $\sum_{k=0}^{\infty} k t^k$ for
$0 \le t < 1$. -/
theorem summable_nat_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) * t ^ k) := by
  have hnorm : ‖t‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg ht0]
  exact (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable

/-- Closed form $\sum_{k=0}^{\infty} k t^k = \frac{t}{(1 - t)^2}$ for $0 \le t < 1$. -/
theorem tsum_nat_mul_pow_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∑' k : ℕ, (k : ℝ) * t ^ k) = t / (1 - t) ^ 2 := by
  have hnorm : ‖t‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg ht0]
  exact tsum_coe_mul_geometric_of_norm_lt_one hnorm

/-- Index-shifted closed form $\sum_{a=0}^{\infty} (a + 1) t^{a + 1} = \frac{t}{(1 - t)^2}$ for
$0 \le t < 1$. -/
theorem tsum_succ_mul_pow_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∑' a : ℕ, ((a + 1 : ℕ) : ℝ) * t ^ (a + 1)) = t / (1 - t) ^ 2 := by
  have hsum := (summable_nat_mul_pow ht0 ht1).tsum_eq_zero_add
  rw [tsum_nat_mul_pow_eq ht0 ht1] at hsum
  simpa using hsum.symm

/-- Summability of the tail series $\sum_{k=0}^{\infty} (k + M) x^{k + M}$ for $0 \le x < 1$. -/
theorem summable_Ici_mul_pow (M : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun k : ℕ ↦ ((k + M : ℕ) : ℝ) * x ^ (k + M)) :=
  (_root_.summable_nat_add_iff M).mpr (summable_nat_mul_pow hx0 hx1)

/-- Exact closed form for the arithmetico-geometric tail:
$\sum_{k=0}^{\infty} (k + M) x^{k + M} = \frac{(M - (M - 1) x) x^M}{(1 - x)^2}$ for
$0 \le x < 1$. -/
theorem tsum_Ici_mul_pow_eq (M : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (∑' k : ℕ, ((k + M : ℕ) : ℝ) * x ^ (k + M)) =
      ((M - ((M : ℝ) - 1) * x) * x ^ M) / (1 - x) ^ 2 := by
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hx0]
  have hs1 : HasSum (fun k : ℕ ↦ x ^ M * ((k : ℝ) * x ^ k)) (x ^ M * (x / (1 - x) ^ 2)) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (x ^ M)
  have hs2 : HasSum (fun k : ℕ ↦ ((M : ℝ) * x ^ M) * x ^ k) (((M : ℝ) * x ^ M) * (1 - x)⁻¹) :=
    (hasSum_geometric_of_lt_one hx0 hx1).mul_left ((M : ℝ) * x ^ M)
  have hcomb : HasSum (fun k : ℕ ↦ ((k + M : ℕ) : ℝ) * x ^ (k + M))
      (x ^ M * (x / (1 - x) ^ 2) + ((M : ℝ) * x ^ M) * (1 - x)⁻¹) := by
    refine (hs1.add hs2).congr_fun fun k ↦ ?_
    push_cast
    rw [pow_add]
    ring
  rw [hcomb.tsum_eq]
  have hne : 1 - x ≠ 0 := by linarith
  field_simp
  ring

/-- Sharp monomial upper bound on the arithmetico-geometric tail: for $M \ge 1$ and $0 \le x < 1$,
$\sum_{k=0}^{\infty} (k + M) x^{k + M} \le \frac{M x^M}{(1 - x)^2}$. -/
theorem tsum_Ici_mul_pow_le_mul {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (∑' k : ℕ, ((k + M : ℕ) : ℝ) * x ^ (k + M)) ≤ (M : ℝ) * x ^ M / (1 - x) ^ 2 := by
  rw [tsum_Ici_mul_pow_eq M hx0 hx1]
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hsub : (M : ℝ) - ((M : ℝ) - 1) * x ≤ (M : ℝ) := by nlinarith
  have hnum : ((M : ℝ) - ((M : ℝ) - 1) * x) * x ^ M ≤ (M : ℝ) * x ^ M :=
    mul_le_mul_of_nonneg_right hsub (pow_nonneg hx0 M)
  exact div_le_div_of_nonneg_right hnum (sq_nonneg (1 - x))

/-- Concrete counterexample showing that the factor $M$ cannot be omitted in
`tsum_Ici_mul_pow_le_mul`: at $M = 2$ and $x = 1 / 2$, the tail sum equals $3 / 2 > 1 =
x^M / (1 - x)^2$. -/
theorem not_tsum_Ici_mul_pow_le_without_factor :
    ¬ (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2)) ≤
      (1 / 2 : ℝ) ^ 2 / (1 - 1 / 2) ^ 2 := by
  rw [tsum_Ici_mul_pow_eq 2 (by norm_num) (by norm_num)]
  norm_num

/-- Universally quantified disproof of the unprefactored arithmetico-geometric tail bound
$\sum_{k=M}^{\infty} k x^k \le x^M / (1 - x)^2$ printed on line 417 of `main.tex` for
$M \ge 1$ and $0 < x < 1$. -/
theorem not_forall_tsum_Ici_mul_pow_le_without_factor :
    ¬ ∀ (M : ℕ) (x : ℝ), 1 ≤ M → 0 < x → x < 1 →
      (∑' k : ℕ, ((k + M : ℕ) : ℝ) * x ^ (k + M)) ≤ x ^ M / (1 - x) ^ 2 :=
  fun h ↦ not_tsum_Ici_mul_pow_le_without_factor
    (h 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num))

/-- Summability of the cubic power series $\sum_{k=0}^{\infty} k^3 z^k$ for $0 \le z < 1$. -/
theorem summable_nat_cube_mul_pow {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ 3 * z ^ k) := by
  have hnorm : ‖z‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hz0]
  exact summable_pow_mul_geometric_of_norm_lt_one 3 hnorm

/-- Exact Eulerian closed form $\sum_{k=0}^{\infty} k^3 z^k = \frac{z (1 + 4 z + z^2)}{(1 - z)^4}$
for $0 \le z < 1$. -/
theorem tsum_nat_cube_mul_pow_eq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (∑' k : ℕ, (k : ℝ) ^ 3 * z ^ k) = z * (1 + 4 * z + z ^ 2) / (1 - z) ^ 4 := by
  have hnorm : ‖z‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hz0]
  rw [tsum_pow_mul_geometric_of_norm_lt_one 3 hnorm]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have hs0 : Nat.stirlingSecond 3 0 = 0 := rfl
  have hs1 : Nat.stirlingSecond 3 1 = 1 := rfl
  have hs2 : Nat.stirlingSecond 3 2 = 3 := rfl
  have hs3 : Nat.stirlingSecond 3 3 = 1 := rfl
  rw [hs0, hs1, hs2, hs3]
  have hne : 1 - z ≠ 0 := by linarith
  norm_num [Nat.factorial]
  field_simp
  ring

/-- Upper bound $\sum_{k=0}^{\infty} k^3 z^k \le \frac{6 z}{(1 - z)^4}$ for $0 \le z < 1$. -/
theorem tsum_nat_cube_mul_pow_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (∑' k : ℕ, (k : ℝ) ^ 3 * z ^ k) ≤ 6 * z / (1 - z) ^ 4 := by
  rw [tsum_nat_cube_mul_pow_eq hz0 hz1]
  have hpoly : 1 + 4 * z + z ^ 2 ≤ 6 := by nlinarith
  have hnum : z * (1 + 4 * z + z ^ 2) ≤ 6 * z := by nlinarith
  exact div_le_div_of_nonneg_right hnum (by positivity)

/-- Strict inequality $(x - x^2)^2 < (1 - e^{-x})^2$ for $0 < x < 1$. -/
theorem sub_sq_sq_lt_one_sub_exp_neg_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (x - x ^ 2) ^ 2 < (1 - Real.exp (-x)) ^ 2 := by
  let f : ℝ → ℝ := fun y ↦ 1 - y + y ^ 2 - Real.exp (-y)
  let f' : ℝ → ℝ := fun y ↦ -1 + 2 * y + Real.exp (-y)
  have hd : ∀ y : ℝ, HasDerivAt f (f' y) y := fun y ↦ by
    have hp : HasDerivAt (fun w : ℝ ↦ 1 - w + w ^ 2) (0 - 1 + (2 : ℕ) * y ^ (2 - 1)) y :=
      ((hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)).fun_add (hasDerivAt_pow 2 y)
    have he := ((hasDerivAt_id y).fun_neg).exp
    refine (hp.fun_sub he).congr_deriv ?_
    simp only [f', id_eq, Nat.cast_ofNat]
    ring
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · intro y _
      exact (hd y).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici, Set.mem_Ioi] at hy
      rw [(hd y).deriv]
      have hexp : -y + 1 ≤ Real.exp (-y) := Real.add_one_le_exp (-y)
      dsimp [f']
      linarith
  have hf_pos : 0 < f x := by
    have hf0 : f 0 = 0 := by norm_num [f]
    rw [← hf0]
    exact hmono (le_rfl : (0 : ℝ) ≤ 0) hx0.le hx0
  have hlt : x - x ^ 2 < 1 - Real.exp (-x) := by
    dsimp [f] at hf_pos
    linarith
  have hsub_pos : 0 < x - x ^ 2 := by nlinarith
  exact pow_lt_pow_left₀ hlt hsub_pos.le (by norm_num)

private lemma sum_range_inv_sq_from_le {t : ℕ} (ht : 2 ≤ t) (N : ℕ) :
    (∑ s ∈ Finset.range N, 1 / ((s + t : ℕ) : ℝ) ^ 2) ≤ 1 / ((t : ℝ) - 1) := by
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  let a : ℕ → ℝ := fun s ↦ 1 / ((s : ℝ) + (t : ℝ) - 1)
  have hterm : ∀ s : ℕ, 1 / ((s + t : ℕ) : ℝ) ^ 2 ≤ a s - a (s + 1) := fun s ↦ by
    dsimp [a]
    push_cast
    have hd1 : 0 < (s : ℝ) + (t : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) s]
    have hd2 : 0 < (s : ℝ) + (t : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
    have hdiff : 1 / ((s : ℝ) + (t : ℝ) - 1) - 1 / ((s : ℝ) + 1 + (t : ℝ) - 1) =
        1 / (((s : ℝ) + (t : ℝ) - 1) * ((s : ℝ) + (t : ℝ))) := by
      have hsimpl : (s : ℝ) + 1 + (t : ℝ) - 1 = (s : ℝ) + (t : ℝ) := by ring
      rw [hsimpl]
      field_simp
      ring
    rw [hdiff]
    refine one_div_le_one_div_of_le (mul_pos hd1 hd2) ?_
    nlinarith
  calc
    (∑ s ∈ Finset.range N, 1 / ((s + t : ℕ) : ℝ) ^ 2)
        ≤ ∑ s ∈ Finset.range N, (a s - a (s + 1)) :=
      Finset.sum_le_sum fun s _ ↦ hterm s
    _ = a 0 - a N := Finset.sum_range_sub' a N
    _ ≤ a 0 := by
      have haN : 0 ≤ a N := by
        dsimp [a]
        have hd : 0 < (N : ℝ) + (t : ℝ) - 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
        positivity
      linarith
    _ = 1 / ((t : ℝ) - 1) := by simp [a]

/-- Summability of the shifted inverse-square series $\sum_{s=0}^{\infty} \frac{1}{(s + t)^2}$ for
every $t \in \mathbb{N}$. -/
theorem summable_inv_sq_from (t : ℕ) :
    Summable (fun s : ℕ ↦ 1 / ((s + t : ℕ) : ℝ) ^ 2) := by
  have h2 : Summable (fun s : ℕ ↦ 1 / ((s + 2 : ℕ) : ℝ) ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) (sum_range_inv_sq_from_le le_rfl)
  have hbase : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    (_root_.summable_nat_add_iff 2).mp h2
  exact (_root_.summable_nat_add_iff t).mpr hbase

/-- Tail upper bound $\sum_{s=0}^{\infty} \frac{1}{(s + t)^2} \le \frac{1}{t - 1}$ for every
integer $t \ge 2$. -/
theorem tsum_inv_sq_from_le {t : ℕ} (ht : 2 ≤ t) :
    (∑' s : ℕ, 1 / ((s + t : ℕ) : ℝ) ^ 2) ≤ 1 / ((t : ℝ) - 1) :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (sum_range_inv_sq_from_le ht)

/-- Lower bound $\log x - \frac{2}{x} \le \log \lfloor x \rfloor$ for all $x > 2$. -/
theorem log_natFloor_ge_log_sub_two_div {x : ℝ} (hx : 2 < x) :
    Real.log x - 2 / x ≤ Real.log (⌊x⌋₊ : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hfloor_gt : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hlog_mono : Real.log (x - 1) ≤ Real.log (⌊x⌋₊ : ℝ) :=
    Real.log_le_log hx1 hfloor_gt.le
  have hlog_quot : Real.log x - Real.log (x - 1) ≤ 2 / x := by
    rw [← Real.log_div hx0.ne' hx1.ne']
    have hsplit : x / (x - 1) = 1 / (x - 1) + 1 := by
      field_simp
      ring
    rw [hsplit, Real.log_le_iff_le_exp (by positivity)]
    refine (Real.add_one_le_exp (1 / (x - 1))).trans (Real.exp_le_exp.mpr ?_)
    rw [div_le_div_iff₀ hx1 hx0]
    linarith
  linarith

end Papers.arxiv_2207_09410
