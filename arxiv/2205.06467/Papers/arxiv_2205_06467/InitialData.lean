module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry E. Pelinovsky, Bjorn de Rijk,
   "Extinction of multiple shocks in the modular Burgers equation", arXiv:2205.06467 (2022-06-16),
   https://arxiv.org/abs/2205.06467, DOI: https://doi.org/10.1007/s11071-022-07873-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2205_06467.ModularBurgers
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2205_06467.OddInterfaceDynamics

/-!
# Odd Three-Interface Initial Data and Closed-Form Extinction-Time Upper Bound

This module formalizes the matched quartic-Gaussian odd initial data family $u_0(\alpha, x)$ and
the closed-form extinction-time upper bound $T(\alpha) = \int_0^\infty (1 - u_0(\alpha, x))\,dx$
for the modular Burgers' equation.

## Main declarations

- `Papers.arxiv_2205_06467.initCoeffA`, `Papers.arxiv_2205_06467.initCoeffB`,
  `Papers.arxiv_2205_06467.initCoeffC`, `Papers.arxiv_2205_06467.initQuarticAnsatz`,
  `Papers.arxiv_2205_06467.initGaussianTail`, `Papers.arxiv_2205_06467.init_quartic_coeffs_iff`:
  unique determination of the quartic coefficients $(a, b, c)$ from the interface conditions at
  $x = 0$ and $x = 1$.
- `Papers.arxiv_2205_06467.initialShockData`,
  `Papers.arxiv_2205_06467.contDiff_initialShockData`,
  `Papers.arxiv_2205_06467.initialShockData_eq_zero_iff`,
  `Papers.arxiv_2205_06467.initial_interface_vel_pos`,
  `Papers.arxiv_2205_06467.initial_interface_vel_neg`,
  `Papers.arxiv_2205_06467.initialShockData_interface_vel_of_limits`,
  `Papers.arxiv_2205_06467.initialShockData_interface_vel_of_ode`,
  `Papers.arxiv_2205_06467.initialShockData_interface_vel_of_ode_witness`: global $C^1$
  regularity, oddness, strict regional signs, exact three symmetric interfaces $\{-1, 0, 1\}$,
  one-sided second-derivative jump laws, initial interface velocity $2(\alpha - 1)$ derived from
  the PDE and moving-interface ODE, and an unconditional witness at $\alpha = 1$.
- `Papers.arxiv_2205_06467.extinctionTimeBound`,
  `Papers.arxiv_2205_06467.integrableOn_one_sub_initialShockData`,
  `Papers.arxiv_2205_06467.integral_one_sub_initialShockData_eq`,
  `Papers.arxiv_2205_06467.one_lt_extinctionTimeBound`: integrability and closed-form improper
  integral evaluation of $T(\alpha) = \frac{\sqrt{\pi} e^\alpha \mathrm{erfc}(\sqrt{\alpha})}
  {2\sqrt{\alpha}} + \frac{2\alpha^2}{21} + \frac{17\alpha}{70} + 1$.

## Source correspondence

`MBevaporation7.tex`:
- Subsection 3.2: `initCoeffA`, `initCoeffB`, `initCoeffC`,
  `init_quartic_coeffs_iff`, `initialShockData`, `contDiff_initialShockData`,
  `initialShockData_eq_zero_iff`, `initial_interface_vel_pos`, `initial_interface_vel_neg`,
  `initialShockData_interface_vel_of_limits`, `initialShockData_interface_vel_of_ode`,
  `initialShockData_interface_vel_of_ode_witness`.
- Subsection 3.3 (closed-form upper bound $T(\alpha)$): `extinctionTimeBound`,
  `integrableOn_one_sub_initialShockData`, `integral_one_sub_initialShockData_eq`,
  `one_lt_extinctionTimeBound`.

## Formalization notes

See `Papers/arxiv_2205_06467/README.md` (`## Formalization Notes`) for the sign discrepancy in
the displayed PDE for $z(t, x) = 1 - u(t, x)$ in Subsection 3.1 (`MBevaporation7.tex`, line 235)
of `arXiv:2205.06467` (updated 2022-06-16).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06467

open Filter MeasureTheory Set
open scoped Topology

/-! ### Odd three-interface initial data family and closed-form upper bound $T(\alpha)$ -/

/-- Leading quartic coefficient $a(\alpha) = \alpha (10 \alpha + 1) / 7$ on $(0, 1)$. -/
def initCoeffA (α : ℝ) : ℝ := α * (10 * α + 1) / 7
theorem initCoeffA_def (α : ℝ) : initCoeffA α = α * (10 * α + 1) / 7 := by rfl
@[simp, grind =] theorem initCoeffA_apply (α : ℝ) : initCoeffA α = α * (10 * α + 1) / 7 := by rfl

/-- Linear-quadratic coefficient $b(\alpha) = -3 \alpha (2 \alpha + 3) / 7$ on $(0, 1)$. -/
def initCoeffB (α : ℝ) : ℝ := -(3 * α * (2 * α + 3)) / 7
theorem initCoeffB_def (α : ℝ) : initCoeffB α = -(3 * α * (2 * α + 3)) / 7 := by rfl
@[simp, grind =] theorem initCoeffB_apply (α : ℝ) : initCoeffB α = -(3 * α * (2 * α + 3)) / 7 := by
  rfl

/-- Constant-factor coefficient $c(\alpha) = -2 \alpha (2 \alpha + 3) / 7$ on $(0, 1)$. -/
def initCoeffC (α : ℝ) : ℝ := -(2 * α * (2 * α + 3)) / 7
theorem initCoeffC_def (α : ℝ) : initCoeffC α = -(2 * α * (2 * α + 3)) / 7 := by rfl
@[simp, grind =] theorem initCoeffC_apply (α : ℝ) : initCoeffC α = -(2 * α * (2 * α + 3)) / 7 := by
  rfl

/-- Quartic polynomial ansatz $P(x) = x (1 - x) (a x^2 + b x + c)$ on $[0, 1]$. -/
def initQuarticAnsatz (a b c x : ℝ) : ℝ := x * (1 - x) * (a * x ^ 2 + b * x + c)
theorem initQuarticAnsatz_def (a b c x : ℝ) :
    initQuarticAnsatz a b c x = x * (1 - x) * (a * x ^ 2 + b * x + c) := by rfl
@[simp, grind =]
theorem initQuarticAnsatz_apply (a b c x : ℝ) :
    initQuarticAnsatz a b c x = x * (1 - x) * (a * x ^ 2 + b * x + c) := by rfl

/-- Gaussian far-field profile $G_\alpha(x) = 1 - \exp(-\alpha (x^2 - 1))$ on $[1, \infty)$. -/
def initGaussianTail (α x : ℝ) : ℝ := 1 - Real.exp (-α * (x ^ 2 - 1))
theorem initGaussianTail_def (α x : ℝ) :
    initGaussianTail α x = 1 - Real.exp (-α * (x ^ 2 - 1)) := by rfl
@[simp, grind =]
theorem initGaussianTail_apply (α x : ℝ) :
    initGaussianTail α x = 1 - Real.exp (-α * (x ^ 2 - 1)) := by rfl

private lemma hasDerivAt_initQuarticAnsatz (a b c x : ℝ) :
    HasDerivAt (initQuarticAnsatz a b c)
      (-4 * a * x ^ 3 + 3 * (a - b) * x ^ 2 + 2 * (b - c) * x + c) x := by
  have hfn : initQuarticAnsatz a b c =
      fun y ↦ -(a * y ^ 4) + (a - b) * y ^ 3 + (b - c) * y ^ 2 + c * y :=
    funext fun y ↦ by rw [initQuarticAnsatz_def]; ring
  exact hfn ▸ (((((hasDerivAt_pow 4 x).const_mul a).neg.add
    ((hasDerivAt_pow 3 x).const_mul (a - b))).add ((hasDerivAt_pow 2 x).const_mul (b - c))).add
      ((hasDerivAt_id x).const_mul c)).congr_deriv (by ring)

private lemma deriv_initQuarticAnsatz_eq (a b c x : ℝ) :
    deriv (initQuarticAnsatz a b c) x =
      -4 * a * x ^ 3 + 3 * (a - b) * x ^ 2 + 2 * (b - c) * x + c :=
  (hasDerivAt_initQuarticAnsatz a b c x).deriv

private lemma deriv_deriv_initQuarticAnsatz_eq (a b c x : ℝ) :
    deriv (deriv (initQuarticAnsatz a b c)) x =
      -12 * a * x ^ 2 + 6 * (a - b) * x + 2 * (b - c) := by
  rw [funext (deriv_initQuarticAnsatz_eq a b c)]
  exact (((((hasDerivAt_pow 3 x).const_mul (-4 * a)).add
    ((hasDerivAt_pow 2 x).const_mul (3 * (a - b)))).add
      ((hasDerivAt_id x).const_mul (2 * (b - c)))).add_const c).congr_deriv (by ring) |>.deriv

private lemma continuous_deriv_deriv_initQuarticAnsatz (a b c : ℝ) :
    Continuous (deriv (deriv (initQuarticAnsatz a b c))) := by
  rw [funext (deriv_deriv_initQuarticAnsatz_eq a b c)]; fun_prop

private lemma hasDerivAt_exp_neg_quad (α x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (-α * (y ^ 2 - 1)))
      (-2 * α * x * Real.exp (-α * (x ^ 2 - 1))) x :=
  ((((hasDerivAt_pow 2 x).sub_const 1).const_mul (-α)).exp).congr_deriv (by ring)

private lemma hasDerivAt_initGaussianTail (α x : ℝ) :
    HasDerivAt (initGaussianTail α) (2 * α * x * Real.exp (-α * (x ^ 2 - 1))) x :=
  (funext (initGaussianTail_def α)) ▸
    ((hasDerivAt_exp_neg_quad α x).const_sub 1).congr_deriv (by ring)

private lemma deriv_initGaussianTail_eq (α x : ℝ) :
    deriv (initGaussianTail α) x = 2 * α * x * Real.exp (-α * (x ^ 2 - 1)) :=
  (hasDerivAt_initGaussianTail α x).deriv

private lemma deriv_deriv_initGaussianTail_eq (α x : ℝ) :
    deriv (deriv (initGaussianTail α)) x =
      (2 * α - 4 * α ^ 2 * x ^ 2) * Real.exp (-α * (x ^ 2 - 1)) := by
  rw [funext (deriv_initGaussianTail_eq α)]
  exact (((hasDerivAt_id x).const_mul (2 * α)).mul
    (hasDerivAt_exp_neg_quad α x)).congr_deriv (by dsimp only [id]; ring) |>.deriv

/-- Origin interface condition $P''(0) = P'(0)$ holds iff $2 b = 3 c$. -/
theorem initQuarticAnsatz_origin_cond_iff (a b c : ℝ) :
    deriv (deriv (initQuarticAnsatz a b c)) 0 = deriv (initQuarticAnsatz a b c) 0 ↔
      2 * b = 3 * c := by
  rw [deriv_deriv_initQuarticAnsatz_eq, deriv_initQuarticAnsatz_eq]
  constructor <;> intro h <;> linarith

/-- Slope continuity condition $G_\alpha'(1) = P'(1)$ at $x = 1$ holds iff
$a + b + c = -2 \alpha$. -/
theorem initQuarticAnsatz_slope_cond_iff (α a b c : ℝ) :
    deriv (initGaussianTail α) 1 = deriv (initQuarticAnsatz a b c) 1 ↔
      a + b + c = -2 * α := by
  rw [deriv_initGaussianTail_eq, deriv_initQuarticAnsatz_eq]
  simp only [one_pow, sub_self, mul_zero, Real.exp_zero, mul_one]
  constructor <;> intro h <;> linarith

/-- Second-derivative jump condition $G_\alpha''(1) - P''(1) = -2 G_\alpha'(1)$ at $x = 1$, under
$a + b + c = -2 \alpha$, holds iff $2 a + b = 2 \alpha^2 - \alpha$. -/
theorem initQuarticAnsatz_jump_cond_iff {α a b c : ℝ} (hslope : a + b + c = -2 * α) :
    deriv (deriv (initGaussianTail α)) 1 - deriv (deriv (initQuarticAnsatz a b c)) 1 =
        -2 * deriv (initGaussianTail α) 1 ↔
      2 * a + b = 2 * α ^ 2 - α := by
  rw [deriv_deriv_initGaussianTail_eq, deriv_deriv_initQuarticAnsatz_eq, deriv_initGaussianTail_eq]
  simp only [one_pow, sub_self, mul_zero, Real.exp_zero, mul_one]
  constructor <;> intro h <;> linarith

/-- Unique determination of $(a, b, c)$ from the three interface conditions at $x = 0$ and
$x = 1$. -/
theorem init_quartic_coeffs_iff (α a b c : ℝ) :
    deriv (deriv (initQuarticAnsatz a b c)) 0 = deriv (initQuarticAnsatz a b c) 0 ∧
        deriv (initGaussianTail α) 1 = deriv (initQuarticAnsatz a b c) 1 ∧
        deriv (deriv (initGaussianTail α)) 1 - deriv (deriv (initQuarticAnsatz a b c)) 1 =
          -2 * deriv (initGaussianTail α) 1 ↔
      a = initCoeffA α ∧ b = initCoeffB α ∧ c = initCoeffC α := by
  rw [initQuarticAnsatz_origin_cond_iff, initQuarticAnsatz_slope_cond_iff,
    initCoeffA_def, initCoeffB_def, initCoeffC_def]
  constructor
  · rintro ⟨horig, hslope, hjump⟩
    have hjump' := (initQuarticAnsatz_jump_cond_iff hslope).mp hjump
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have hslope : α * (10 * α + 1) / 7 + -(3 * α * (2 * α + 3)) / 7 +
        -(2 * α * (2 * α + 3)) / 7 = -2 * α := by ring
    exact ⟨by ring, hslope, (initQuarticAnsatz_jump_cond_iff hslope).mpr (by ring)⟩

/-- Global odd three-interface initial profile $u_0(\alpha, x)$ on $\mathbb{R}$, concatenating the
matched quartic polynomial on $[0, 1]$ with $1 - \exp(-\alpha (x^2 - 1))$ on $(1, \infty)$ and
extending oddly to $(-\infty, 0)$. -/
def initialShockData (α x : ℝ) : ℝ :=
  if 1 < x then 1 - Real.exp (-α * (x ^ 2 - 1))
  else if x < -1 then -(1 - Real.exp (-α * (x ^ 2 - 1)))
  else if 0 ≤ x then
    x * (1 - x) * (initCoeffA α * x ^ 2 + initCoeffB α * x + initCoeffC α)
  else
    x * (1 + x) * (initCoeffA α * x ^ 2 - initCoeffB α * x + initCoeffC α)

theorem initialShockData_def (α x : ℝ) :
    initialShockData α x =
      if 1 < x then 1 - Real.exp (-α * (x ^ 2 - 1))
      else if x < -1 then -(1 - Real.exp (-α * (x ^ 2 - 1)))
      else if 0 ≤ x then
        x * (1 - x) * (initCoeffA α * x ^ 2 + initCoeffB α * x + initCoeffC α)
      else
        x * (1 + x) * (initCoeffA α * x ^ 2 - initCoeffB α * x + initCoeffC α) := by rfl

@[simp, grind =] theorem initialShockData_zero (α : ℝ) : initialShockData α 0 = 0 := by
  rw [initialShockData_def]; norm_num

@[simp, grind =] theorem initialShockData_one (α : ℝ) : initialShockData α 1 = 0 := by
  rw [initialShockData_def]; norm_num

@[simp, grind =]
theorem initialShockData_neg (α x : ℝ) : initialShockData α (-x) = -initialShockData α x := by
  rw [initialShockData_def α (-x), initialShockData_def α x]
  rcases lt_trichotomy 1 x with hx1 | rfl | hx1
  · simp [hx1, show ¬ (1 < -x) by linarith, show -x < -1 by linarith]
  · norm_num
  · rcases lt_trichotomy x (-1) with hxm1 | rfl | hxm1
    · simp [hxm1, show 1 < -x by linarith, show ¬ (1 < x) by linarith]
    · norm_num
    · simp only [show ¬ (1 < -x) by linarith, show ¬ (-x < -1) by linarith,
        show ¬ (1 < x) by linarith, show ¬ (x < -1) by linarith, ↓reduceIte]
      rcases lt_trichotomy x 0 with hx0 | rfl | hx0
      · simp only [show 0 ≤ -x by linarith, show ¬ (0 ≤ x) by linarith, ↓reduceIte]; ring
      · norm_num
      · simp only [show ¬ (0 ≤ -x) by linarith, hx0.le, ↓reduceIte]; ring

/-- Evaluation of `initialShockData` at the left symmetric interface $x = -1$. -/
theorem initialShockData_neg_one (α : ℝ) : initialShockData α (-1) = 0 := by simp

/-- Global oddness $u_0(\alpha, -x) = -u_0(\alpha, x)$ for all $\alpha \in \mathbb{R}$. -/
theorem odd_initialShockData (α : ℝ) : Function.Odd (initialShockData α) := initialShockData_neg α

/-- On $[0, 1]$, `initialShockData α` coincides with the matched quartic polynomial. -/
theorem initialShockData_of_nonneg_of_le_one {α x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    initialShockData α x =
      initQuarticAnsatz (initCoeffA α) (initCoeffB α) (initCoeffC α) x := by
  rw [initialShockData_def, initQuarticAnsatz_def]
  simp only [not_lt.mpr hx1, show ¬ (x < -1) by linarith, hx0, ↓reduceIte]

/-- On $[1, \infty)$, `initialShockData α` coincides with $1 - \exp(-\alpha (x^2 - 1))$. -/
theorem initialShockData_of_one_le {α x : ℝ} (hx : 1 ≤ x) :
    initialShockData α x = initGaussianTail α x := by
  rcases eq_or_lt_of_le hx with rfl | hgt
  · simp
  · rw [initialShockData_def, initGaussianTail_def]; simp only [hgt, ↓reduceIte]

/-- Strict negativity $u_0(\alpha, x) < 0$ on $(0, 1)$ for every $\alpha > 0$. -/
theorem initialShockData_neg_of_mem_Ioo {α x : ℝ} (hα : 0 < α) (hx : x ∈ Ioo 0 1) :
    initialShockData α x < 0 := by
  rw [initialShockData_of_nonneg_of_le_one hx.1.le hx.2.le, initQuarticAnsatz_def]
  have ha : 0 < initCoeffA α := by rw [initCoeffA_def]; positivity
  have hc : initCoeffC α < 0 := by
    rw [initCoeffC_def]; linarith [show (0 : ℝ) < 2 * α * (2 * α + 3) by positivity]
  have hq_id : initCoeffA α * x ^ 2 + initCoeffB α * x + initCoeffC α =
      (1 - x) * initCoeffC α + x * (-2 * α) - initCoeffA α * (x * (1 - x)) := by
    rw [initCoeffA_def, initCoeffB_def, initCoeffC_def]; ring
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hx_mul : 0 < x * (1 - x) := mul_pos hx.1 hx1
  exact mul_neg_of_pos_of_neg hx_mul (by
    rw [hq_id]
    linarith [mul_neg_of_pos_of_neg hx1 hc, mul_neg_of_pos_of_neg hx.1 (by linarith : -2 * α < 0),
      mul_pos ha hx_mul])

/-- Strict enclosure $0 < u_0(\alpha, x) < 1$ on $(1, \infty)$ for every $\alpha > 0$. -/
theorem initialShockData_pos_and_lt_one_of_mem_Ioi {α x : ℝ} (hα : 0 < α) (hx : x ∈ Ioi 1) :
    0 < initialShockData α x ∧ initialShockData α x < 1 := by
  rw [initialShockData_of_one_le (le_of_lt hx), initGaussianTail_def]
  have hsq : 0 < x ^ 2 - 1 := by nlinarith [mem_Ioi.mp hx]
  exact ⟨by linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -α * (x ^ 2 - 1) < 0)],
    by linarith [Real.exp_pos (-α * (x ^ 2 - 1))]⟩

/-- Strict positivity $0 < 1 - u_0(\alpha, x)$ on $[0, \infty)$ for every $\alpha > 0$. -/
theorem one_sub_initialShockData_pos_of_nonneg {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    0 < 1 - initialShockData α x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · linarith [initialShockData_neg_of_mem_Ioo hα ⟨hx_pos, hx1⟩]
    · simp
    · linarith [(initialShockData_pos_and_lt_one_of_mem_Ioi hα hx1).2]

/-- Nonnegativity $0 \le 1 - u_0(\alpha, x)$ on $[0, \infty)$ for every $\alpha > 0$. -/
theorem one_sub_initialShockData_nonneg_of_nonneg {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    0 ≤ 1 - initialShockData α x := (one_sub_initialShockData_pos_of_nonneg hα hx).le

/-- For every $\alpha > 0$, the zeros of `initialShockData α` on $\mathbb{R}$ are precisely the
three symmetric interfaces $x = -1$, $x = 0$, and $x = 1$. -/
theorem initialShockData_eq_zero_iff {α x : ℝ} (hα : 0 < α) :
    initialShockData α x = 0 ↔ x = -1 ∨ x = 0 ∨ x = 1 := by
  refine ⟨fun hz ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · rcases lt_trichotomy x (-1) with hxm1 | rfl | hxm1
    · have hgt : -x ∈ Ioi (1 : ℝ) := by simp; linarith
      have hpos := (initialShockData_pos_and_lt_one_of_mem_Ioi hα hgt).1
      rw [initialShockData_neg] at hpos; linarith
    · exact Or.inl rfl
    · have hneg := initialShockData_neg_of_mem_Ioo hα (x := -x) ⟨by linarith, by linarith⟩
      rw [initialShockData_neg] at hneg; linarith
  · exact Or.inr (Or.inl rfl)
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · exact False.elim ((initialShockData_neg_of_mem_Ioo hα ⟨hx0, hx1⟩).ne hz)
    · exact Or.inr (Or.inr rfl)
    · exact False.elim ((initialShockData_pos_and_lt_one_of_mem_Ioi hα hx1).1.ne' hz)

/-- Far-field limit $u_0(\alpha, x) \to 1$ as $x \to +\infty$ for $\alpha > 0$. -/
theorem tendsto_initialShockData_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (initialShockData α) atTop (𝓝 1) := by
  have hsq : Tendsto (fun x : ℝ ↦ x ^ 2 - 1) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-α * (x ^ 2 - 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop hα hsq)).congr fun x ↦ by simp only [Function.comp_apply]; ring)
  have hG : Tendsto (initGaussianTail α) atTop (𝓝 1) := by
    rw [funext (initGaussianTail_def α)]
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  refine hG.congr' ?_
  filter_upwards [Ici_mem_atTop (1 : ℝ)] with x hx
  exact (initialShockData_of_one_le hx).symm

/-- Far-field limit $u_0(\alpha, x) \to -1$ as $x \to -\infty$ for $\alpha > 0$. -/
theorem tendsto_initialShockData_atBot {α : ℝ} (hα : 0 < α) :
    Tendsto (initialShockData α) atBot (𝓝 (-1)) :=
  (((tendsto_initialShockData_atTop hα).comp tendsto_neg_atBot_atTop).neg).congr
    fun x ↦ by simp [Function.comp_apply]

private def shockDerivNonneg (α x : ℝ) : ℝ :=
  if 1 ≤ x then 2 * α * x * Real.exp (-α * (x ^ 2 - 1))
  else deriv (initQuarticAnsatz (initCoeffA α) (initCoeffB α) (initCoeffC α)) x

private def shockDerivAux (α x : ℝ) : ℝ :=
  if 0 ≤ x then shockDerivNonneg α x else shockDerivNonneg α (-x)

private lemma hasDerivAt_initialShockData_pos (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (initialShockData α) (shockDerivNonneg α x) x := by
  let P := initQuarticAnsatz (initCoeffA α) (initCoeffB α) (initCoeffC α)
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · have heq : initialShockData α =ᶠ[𝓝 x] P := by
      filter_upwards [Ioo_mem_nhds hx hx1] with y hy
      exact initialShockData_of_nonneg_of_le_one hy.1.le hy.2.le
    have hd : shockDerivNonneg α x = deriv P x := by simp [shockDerivNonneg, not_le.mpr hx1, P]
    rw [hd]
    exact ((hasDerivAt_initQuarticAnsatz _ _ _ x).congr_deriv
      (deriv_initQuarticAnsatz_eq _ _ _ x).symm).congr_of_eventuallyEq heq
  · have hd : shockDerivNonneg α 1 = 2 * α := by simp [shockDerivNonneg]
    rw [hd]
    have hP1 : HasDerivAt P (2 * α) 1 := (hasDerivAt_initQuarticAnsatz _ _ _ 1).congr_deriv
      (by rw [initCoeffA_def, initCoeffB_def, initCoeffC_def]; ring)
    have hG1 : HasDerivAt (initGaussianTail α) (2 * α) 1 :=
      (hasDerivAt_initGaussianTail α 1).congr_deriv (by simp)
    have hleft : HasDerivWithinAt (initialShockData α) (2 * α) (Iic 1) 1 := by
      refine hP1.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [P])
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds zero_lt_one one_lt_two),
        self_mem_nhdsWithin] with y hy1 hy2
      exact initialShockData_of_nonneg_of_le_one hy1.1.le hy2
    have hright : HasDerivWithinAt (initialShockData α) (2 * α) (Ici 1) 1 :=
      hG1.hasDerivWithinAt.congr (fun y hy ↦ initialShockData_of_one_le hy) (by simp)
    exact hasDerivWithinAt_univ.mp ((Iic_union_Ici (a := (1 : ℝ))) ▸ hleft.union hright)
  · have heq : initialShockData α =ᶠ[𝓝 x] initGaussianTail α := by
      filter_upwards [Ioi_mem_nhds hx1] with y (hy : 1 < y); exact initialShockData_of_one_le hy.le
    have hd : shockDerivNonneg α x = 2 * α * x * Real.exp (-α * (x ^ 2 - 1)) := by
      simp [shockDerivNonneg, hx1.le]
    rw [hd]
    exact (hasDerivAt_initGaussianTail α x).congr_of_eventuallyEq heq

private lemma hasDerivAt_initialShockData_aux (α x : ℝ) :
    HasDerivAt (initialShockData α) (shockDerivAux α x) x := by
  let P := initQuarticAnsatz (initCoeffA α) (initCoeffB α) (initCoeffC α)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hcomp1 : HasDerivAt (fun y ↦ initialShockData α (-y))
        (shockDerivNonneg α (-x) * -1) x := by
      simpa [Function.comp_def] using
        (hasDerivAt_initialShockData_pos α (neg_pos.mpr hx)).comp x (hasDerivAt_neg x)
    have hfn : initialShockData α = fun y ↦ -initialShockData α (-y) :=
      funext fun y ↦ by rw [initialShockData_neg, neg_neg]
    have hd : shockDerivAux α x = shockDerivNonneg α (-x) := by
      simp [shockDerivAux, not_le.mpr hx]
    rw [hfn, hd]
    exact hcomp1.neg.congr_deriv (by ring)
  · have hd : shockDerivAux α 0 = initCoeffC α := by
      simp [shockDerivAux, shockDerivNonneg, deriv_initQuarticAnsatz_eq]
    rw [hd]
    have hP0 : HasDerivAt P (initCoeffC α) 0 :=
      (hasDerivAt_initQuarticAnsatz _ _ _ 0).congr_deriv (by ring)
    have hright : HasDerivWithinAt (initialShockData α) (initCoeffC α) (Ici 0) 0 := by
      refine hP0.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [P])
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one),
        self_mem_nhdsWithin] with y hy1 hy2
      exact initialShockData_of_nonneg_of_le_one hy2 hy1.2.le
    have hP0' : HasDerivAt P (initCoeffC α) (-(0 : ℝ)) := by simpa using hP0
    have hPn0 : HasDerivAt (fun y : ℝ ↦ -P (-y)) (initCoeffC α) (0 : ℝ) :=
      ((by simpa [Function.comp_def] using hP0'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) :
        HasDerivAt (fun y : ℝ ↦ P (-y)) (initCoeffC α * -1) (0 : ℝ))).neg.congr_deriv (by ring)
    have hleft : HasDerivWithinAt (initialShockData α) (initCoeffC α) (Iic 0) 0 := by
      refine hPn0.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [P])
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one),
        self_mem_nhdsWithin] with y hy1 hy2
      calc initialShockData α y = -initialShockData α (-y) := by rw [initialShockData_neg, neg_neg]
        _ = -P (-y) := by
          rw [initialShockData_of_nonneg_of_le_one (neg_nonneg.mpr hy2) (by linarith [hy1.1])]
    exact hasDerivWithinAt_univ.mp ((Iic_union_Ici (a := (0 : ℝ))) ▸ hleft.union hright)
  · have hd : shockDerivAux α x = shockDerivNonneg α x := by simp [shockDerivAux, hx.le]
    rw [hd]
    exact hasDerivAt_initialShockData_pos α hx

private lemma continuous_shockDerivAux (α : ℝ) : Continuous (shockDerivAux α) := by
  have hP'_cont : Continuous
      (deriv (initQuarticAnsatz (initCoeffA α) (initCoeffB α) (initCoeffC α))) := by
    rw [funext (deriv_initQuarticAnsatz_eq _ _ _)]; fun_prop
  have hG'_cont : Continuous (fun x : ℝ ↦ 2 * α * x * Real.exp (-α * (x ^ 2 - 1))) := by
    fun_prop
  have hnonneg : Continuous (shockDerivNonneg α) := by
    refine Continuous.if (fun x hx ↦ ?_) hG'_cont hP'_cont
    rw [show {y : ℝ | 1 ≤ y} = Ici 1 from rfl, frontier_Ici, mem_singleton_iff] at hx
    rw [hx, deriv_initQuarticAnsatz_eq, initCoeffA_def, initCoeffB_def, initCoeffC_def]
    simp only [one_pow, sub_self, mul_zero, Real.exp_zero, mul_one]; ring
  refine Continuous.if (fun x hx ↦ ?_) hnonneg (hnonneg.comp continuous_neg)
  rw [show {y : ℝ | 0 ≤ y} = Ici 0 from rfl, frontier_Ici, mem_singleton_iff] at hx
  rw [hx, neg_zero]

/-- Global continuous differentiability `ContDiff ℝ 1 (initialShockData α)` on $\mathbb{R}$. -/
theorem contDiff_initialShockData (α : ℝ) : ContDiff ℝ 1 (initialShockData α) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_initialShockData_aux α x).differentiableAt, ?_⟩
  rw [funext fun x ↦ (hasDerivAt_initialShockData_aux α x).deriv]
  exact continuous_shockDerivAux α

/-- Origin slope $u_0'(0) = c(\alpha)$ of `initialShockData α`. -/
@[simp, grind =]
theorem deriv_initialShockData_zero (α : ℝ) :
    deriv (initialShockData α) 0 = initCoeffC α := by
  rw [(hasDerivAt_initialShockData_aux α 0).deriv]
  simp [shockDerivAux, shockDerivNonneg, deriv_initQuarticAnsatz_eq]

/-- Strict negativity $u_0'(0) < 0$ of the origin slope for $\alpha > 0$. -/
theorem deriv_initialShockData_zero_neg {α : ℝ} (hα : 0 < α) :
    deriv (initialShockData α) 0 < 0 := by
  rw [deriv_initialShockData_zero, initCoeffC_def]
  linarith [show (0 : ℝ) < 2 * α * (2 * α + 3) by positivity]

/-- Interface slope $u_0'(1) = 2 \alpha$ at $x = 1$. -/
@[simp, grind =]
theorem deriv_initialShockData_one (α : ℝ) :
    deriv (initialShockData α) 1 = 2 * α := by
  rw [(hasDerivAt_initialShockData_aux α 1).deriv]
  simp [shockDerivAux, shockDerivNonneg]

/-- Strict positivity $u_0'(1) > 0$ of the interface slope at $x = 1$ for $\alpha > 0$. -/
theorem deriv_initialShockData_one_pos {α : ℝ} (hα : 0 < α) :
    0 < deriv (initialShockData α) 1 := by
  rw [deriv_initialShockData_one]; linarith

/-- Smoothness `ContDiffOn ℝ ⊤` of `initialShockData α` on $(0, 1)$. -/
theorem contDiffOn_initialShockData_Ioo (α : ℝ) :
    ContDiffOn ℝ ⊤ (initialShockData α) (Ioo 0 1) :=
  (by rw [funext (initQuarticAnsatz_def _ _ _)]; fun_prop : ContDiff ℝ ⊤ _).contDiffOn.congr
    fun x hx ↦ initialShockData_of_nonneg_of_le_one hx.1.le hx.2.le

/-- Smoothness `ContDiffOn ℝ ⊤` of `initialShockData α` on $(1, \infty)$. -/
theorem contDiffOn_initialShockData_Ioi (α : ℝ) :
    ContDiffOn ℝ ⊤ (initialShockData α) (Ioi 1) :=
  (by rw [funext (initGaussianTail_def α)]; fun_prop : ContDiff ℝ ⊤ _).contDiffOn.congr
    fun x (hx : 1 < x) ↦ initialShockData_of_one_le hx.le

private lemma deriv_deriv_initialShockData_eq_on_Ioo (α : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    deriv (deriv (initialShockData α)) x =
      deriv (deriv (initQuarticAnsatz (initCoeffA α) (initCoeffB α) (initCoeffC α))) x :=
  EventuallyEq.deriv_eq (EventuallyEq.deriv (by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact initialShockData_of_nonneg_of_le_one hy.1.le hy.2.le))

private lemma deriv_deriv_initialShockData_eq_on_Ioi (α : ℝ) {x : ℝ} (hx : x ∈ Ioi 1) :
    deriv (deriv (initialShockData α)) x = deriv (deriv (initGaussianTail α)) x :=
  EventuallyEq.deriv_eq (EventuallyEq.deriv (by
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 1 < y); exact initialShockData_of_one_le hy.le))

/-- Right-hand second-derivative limit $u_0''(0^+) = u_0'(0) = c(\alpha)$ at $x = 0$. -/
theorem tendsto_deriv_deriv_initialShockData_nhdsGT_zero (α : ℝ) :
    Tendsto (deriv (deriv (initialShockData α))) (𝓝[>] 0)
      (𝓝 (deriv (initialShockData α) 0)) := by
  let P := initQuarticAnsatz (initCoeffA α) (initCoeffB α) (initCoeffC α)
  have hval : deriv (deriv P) 0 = deriv (initialShockData α) 0 := by
    rw [deriv_initialShockData_zero, deriv_deriv_initQuarticAnsatz_eq,
      initCoeffB_def, initCoeffC_def]; ring
  refine (hval ▸ ((continuous_deriv_deriv_initQuarticAnsatz _ _ _).tendsto 0).mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  exact (deriv_deriv_initialShockData_eq_on_Ioo α hx).symm

/-- Left-hand second-derivative limit $u_0''(1^-) = 6 \alpha - 4 \alpha^2$ at $x = 1$. -/
theorem tendsto_deriv_deriv_initialShockData_nhdsLT_one (α : ℝ) :
    Tendsto (deriv (deriv (initialShockData α))) (𝓝[<] 1) (𝓝 (6 * α - 4 * α ^ 2)) := by
  let P := initQuarticAnsatz (initCoeffA α) (initCoeffB α) (initCoeffC α)
  have hval : deriv (deriv P) 1 = 6 * α - 4 * α ^ 2 := by
    rw [deriv_deriv_initQuarticAnsatz_eq, initCoeffA_def, initCoeffB_def, initCoeffC_def]; ring
  refine (hval ▸ ((continuous_deriv_deriv_initQuarticAnsatz _ _ _).tendsto 1).mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  exact (deriv_deriv_initialShockData_eq_on_Ioo α hx).symm

/-- Right-hand second-derivative limit $u_0''(1^+) = 2 \alpha - 4 \alpha^2$ at $x = 1$. -/
theorem tendsto_deriv_deriv_initialShockData_nhdsGT_one (α : ℝ) :
    Tendsto (deriv (deriv (initialShockData α))) (𝓝[>] 1) (𝓝 (2 * α - 4 * α ^ 2)) := by
  have hG''_cont : Continuous (deriv (deriv (initGaussianTail α))) := by
    rw [funext (deriv_deriv_initGaussianTail_eq α)]; fun_prop
  have hval : deriv (deriv (initGaussianTail α)) 1 = 2 * α - 4 * α ^ 2 := by
    rw [deriv_deriv_initGaussianTail_eq]; simp
  refine (hval ▸ (hG''_cont.tendsto 1).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  exact (deriv_deriv_initialShockData_eq_on_Ioi α hx).symm

/-- Second-derivative jump $u_0''(1^+) - u_0''(1^-) = -2 u_0'(1)$ across $x = 1$. -/
theorem initialShockData_second_deriv_jump_one (α : ℝ) :
    (2 * α - 4 * α ^ 2) - (6 * α - 4 * α ^ 2) = -2 * deriv (initialShockData α) 1 := by
  rw [deriv_initialShockData_one]; ring

/-- Initial interface velocity from the right-hand limit at $x = 1$ equals $2 (\alpha - 1)$. -/
theorem initial_interface_vel_pos {α : ℝ} (hα : 0 < α) :
    -1 - (2 * α - 4 * α ^ 2) / deriv (initialShockData α) 1 = 2 * (α - 1) := by
  rw [deriv_initialShockData_one]; field_simp [hα.ne']; ring

/-- Initial interface velocity from the left-hand limit at $x = 1$ also equals $2 (\alpha - 1)$. -/
theorem initial_interface_vel_neg {α : ℝ} (hα : 0 < α) :
    1 - (6 * α - 4 * α ^ 2) / deriv (initialShockData α) 1 = 2 * (α - 1) := by
  rw [deriv_initialShockData_one]; field_simp [hα.ne']; ring

/-- Initial interface expansion criterion: $2 (\alpha - 1) > 0$ iff $1 < \alpha$, and
$2 (\alpha - 1) < 0$ iff $\alpha < 1$. -/
theorem initial_interface_vel_sign_iff {α : ℝ} (hα : 0 < α) :
    (0 < -1 - (2 * α - 4 * α ^ 2) / deriv (initialShockData α) 1 ↔ 1 < α) ∧
      (-1 - (2 * α - 4 * α ^ 2) / deriv (initialShockData α) 1 < 0 ↔ α < 1) := by
  rw [initial_interface_vel_pos hα]
  exact ⟨⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩

/-- Initial interface velocity $2 (\alpha - 1)$ expressed directly in terms of any one-sided
second-derivative limits $u_0''(1^+)$ and $u_0''(1^-)$ at $x = 1$. -/
theorem initialShockData_interface_vel_of_limits {α uxxPos uxxNeg : ℝ} (hα : 0 < α)
    (hPos : Tendsto (deriv (deriv (initialShockData α))) (𝓝[>] 1) (𝓝 uxxPos))
    (hNeg : Tendsto (deriv (deriv (initialShockData α))) (𝓝[<] 1) (𝓝 uxxNeg)) :
    -1 - uxxPos / deriv (initialShockData α) 1 = 2 * (α - 1) ∧
      1 - uxxNeg / deriv (initialShockData α) 1 = 2 * (α - 1) := by
  rw [tendsto_nhds_unique hPos (tendsto_deriv_deriv_initialShockData_nhdsGT_one α),
    tendsto_nhds_unique hNeg (tendsto_deriv_deriv_initialShockData_nhdsLT_one α)]
  exact ⟨initial_interface_vel_pos hα, initial_interface_vel_neg hα⟩

/-- Moving-interface velocity $\xi'(0) = 2 (\alpha - 1)$ and sign dichotomy
$\xi'(0) > 0 \iff \alpha > 1$, $\xi'(0) < 0 \iff \alpha < 1$ derived directly from the
modular Burgers' PDE near $x = 1$ and initial datum $u(0, \cdot) = u_0(\alpha, \cdot)$. -/
theorem initialShockData_interface_vel_of_ode {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {α ξ' : ℝ}
    (hα : 0 < α) (hu0 : u 0 = initialShockData α) (hξ0 : ξ 0 = 1)
    (hu_diff : DifferentiableAt ℝ (Function.uncurry u) (0, 1)) (hξ : HasDerivAt ξ ξ' 0)
    (hzero : ∀ᶠ t in 𝓝 (0 : ℝ), u t (ξ t) = 0)
    (hut_cont : ContinuousAt (fun y ↦ deriv (fun s ↦ u s y) 0) 1)
    (hpde_neg : ∀ᶠ y in 𝓝[<] (1 : ℝ), modularBurgersResidual u 0 y = 0)
    (hpde_pos : ∀ᶠ y in 𝓝[>] (1 : ℝ), modularBurgersResidual u 0 y = 0) :
    ξ' = 2 * (α - 1) ∧ (0 < ξ' ↔ 1 < α) ∧ (ξ' < 0 ↔ α < 1) := by
  have hsign_neg : ∀ᶠ y in 𝓝[<] (ξ 0), u 0 y < 0 := hu0 ▸ hξ0 ▸
    Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun _ hy ↦
      initialShockData_neg_of_mem_Ioo hα hy
  have hsign_pos : ∀ᶠ y in 𝓝[>] (ξ 0), 0 < u 0 y := hu0 ▸ hξ0 ▸
    Filter.Eventually.mono self_mem_nhdsWithin fun _ hy ↦
      (initialShockData_pos_and_lt_one_of_mem_Ioi hα hy).1
  have hvel := (interface_deriv_eq_of_odd_bvp (hξ0.symm ▸ hu_diff) hξ hzero
    (hu0 ▸ hξ0 ▸ (contDiff_one_iff_deriv.mp (contDiff_initialShockData α)).2.continuousAt)
    (hξ0.symm ▸ hut_cont) (hu0 ▸ hξ0 ▸ tendsto_deriv_deriv_initialShockData_nhdsGT_one α)
    (hu0 ▸ hξ0 ▸ tendsto_deriv_deriv_initialShockData_nhdsLT_one α) hsign_neg hsign_pos
    (hξ0.symm ▸ hpde_neg) (hξ0.symm ▸ hpde_pos)
    (hu0 ▸ hξ0 ▸ deriv_initialShockData_one_pos hα)).1
  rw [hu0, hξ0, initial_interface_vel_pos hα] at hvel
  exact ⟨hvel, by rw [hvel]; constructor <;> intro h <;> linarith,
    by rw [hvel]; constructor <;> intro h <;> linarith⟩

private lemma hasFDerivAt_fst_mul_snd_at_zero {g : ℝ → ℝ} {x₀ : ℝ}
    (hg_cont : ContinuousAt g x₀) (hg0 : g x₀ = 0) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * g p.2) (0 : ℝ × ℝ →L[ℝ] ℝ) (0, x₀) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have htend : Tendsto (fun h : ℝ × ℝ ↦ g (x₀ + h.2)) (𝓝 (0, 0)) (𝓝 0) := by
    simpa [Function.comp_def, hg0] using hg_cont.tendsto.comp
      (by simpa using (by fun_prop : Continuous fun h : ℝ × ℝ ↦ x₀ + h.2).tendsto (0, 0))
  filter_upwards [htend.eventually (Metric.closedBall_mem_nhds 0 hc)] with h hh
  rw [Real.dist_eq, sub_zero] at hh
  simp only [Prod.fst_add, zero_add, Prod.snd_add, zero_apply, zero_mul, sub_zero, Real.norm_eq_abs]
  rw [abs_mul]
  exact (mul_le_mul (norm_fst_le h) hh (abs_nonneg _) (norm_nonneg h)).trans_eq (mul_comm _ _)

/-- Unconditional non-vacuity witness for `initialShockData_interface_vel_of_ode` at
$\alpha = 1$. -/
theorem initialShockData_interface_vel_of_ode_witness :
    let ψ : ℝ → ℝ := fun x ↦
      if 1 ≤ x then
        deriv (initialShockData 1) x + (2 - 4 * x ^ 2) * Real.exp (-(x ^ 2 - 1))
      else
        -deriv (initialShockData 1) x +
          (-12 * initCoeffA 1 * x ^ 2 + 6 * (initCoeffA 1 - initCoeffB 1) * x +
            2 * (initCoeffB 1 - initCoeffC 1))
    let u : ℝ → ℝ → ℝ := fun t x ↦ initialShockData 1 x + t * ψ x
    let ξ : ℝ → ℝ := fun _ ↦ 1
    (0 : ℝ) < 1 ∧ u 0 = initialShockData 1 ∧ ξ 0 = 1 ∧
      DifferentiableAt ℝ (Function.uncurry u) (0, 1) ∧ HasDerivAt ξ 0 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), u t (ξ t) = 0) ∧
      ContinuousAt (fun y ↦ deriv (fun s ↦ u s y) 0) 1 ∧
      (∀ᶠ y in 𝓝[<] (1 : ℝ), modularBurgersResidual u 0 y = 0) ∧
      (∀ᶠ y in 𝓝[>] (1 : ℝ), modularBurgersResidual u 0 y = 0) ∧
      ((0 : ℝ) = 2 * ((1 : ℝ) - 1) ∧ ((0 : ℝ) < 0 ↔ (1 : ℝ) < 1) ∧
        ((0 : ℝ) < 0 ↔ (1 : ℝ) < 1)) := by
  intro ψ u ξ
  have hd_cont : Continuous (deriv (initialShockData 1)) :=
    (contDiff_one_iff_deriv.mp (contDiff_initialShockData 1)).2
  have hψ1 : ψ 1 = 0 := by simp [ψ]; ring
  have hψ_cont : Continuous ψ := by
    refine Continuous.if (fun x hx ↦ ?_) (hd_cont.add (by fun_prop)) (hd_cont.neg.add (by fun_prop))
    rw [show {y : ℝ | 1 ≤ y} = Ici 1 from rfl, frontier_Ici, mem_singleton_iff] at hx
    rw [hx, deriv_initialShockData_one, initCoeffA_def, initCoeffB_def, initCoeffC_def]
    simp only [one_pow, sub_self, neg_zero, Real.exp_zero, mul_one]; ring
  have hu0 : u 0 = initialShockData 1 := by ext x; simp [u]
  have hξ : HasDerivAt ξ 0 0 := hasDerivAt_const 0 1
  have hzero : ∀ᶠ t in 𝓝 (0 : ℝ), u t (ξ t) = 0 :=
    Eventually.of_forall fun t ↦ by simp [u, ξ, hψ1]
  have hut_eq : (fun y ↦ deriv (fun s ↦ u s y) 0) = ψ := funext fun y ↦
    ((((hasDerivAt_id (0 : ℝ)).mul_const (ψ y)).const_add
      (initialShockData 1 y)).congr_deriv (by ring)).deriv
  have hut_cont : ContinuousAt (fun y ↦ deriv (fun s ↦ u s y) 0) 1 := hut_eq ▸ hψ_cont.continuousAt
  have h1 : DifferentiableAt ℝ ((initialShockData 1) ∘ Prod.snd) ((0 : ℝ), (1 : ℝ)) :=
    ((contDiff_initialShockData 1).differentiable one_ne_zero 1).comp ((0 : ℝ), (1 : ℝ))
      (differentiableAt_snd (𝕜 := ℝ))
  have hu_diff : DifferentiableAt ℝ (Function.uncurry u) (0, 1) :=
    h1.add (hasFDerivAt_fst_mul_snd_at_zero hψ_cont.continuousAt hψ1).differentiableAt
  have hpde_neg : ∀ᶠ y in 𝓝[<] (1 : ℝ), modularBurgersResidual u 0 y = 0 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
    rw [modularBurgersResidual_eq_zero_iff_of_eventually_neg
      (Filter.Eventually.mono (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦
        hu0 ▸ initialShockData_neg_of_mem_Ioo zero_lt_one hz)]
    have heq : u 0 =ᶠ[𝓝 y] initQuarticAnsatz (initCoeffA 1) (initCoeffB 1) (initCoeffC 1) :=
      Filter.Eventually.mono (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦
        hu0 ▸ initialShockData_of_nonneg_of_le_one hz.1.le hz.2.le
    rw [congr_fun hut_eq y, show ψ y = -deriv (initialShockData 1) y +
      (-12 * initCoeffA 1 * y ^ 2 + 6 * (initCoeffA 1 - initCoeffB 1) * y +
        2 * (initCoeffB 1 - initCoeffC 1)) by simp [ψ, not_le.mpr hy.2],
      ← hu0, heq.deriv_eq, heq.deriv.deriv_eq, deriv_deriv_initQuarticAnsatz_eq]
  have hpde_pos : ∀ᶠ y in 𝓝[>] (1 : ℝ), modularBurgersResidual u 0 y = 0 := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 1 < y)
    rw [modularBurgersResidual_eq_zero_iff_of_eventually_pos
      (Filter.Eventually.mono (Ioi_mem_nhds hy) fun z hz ↦
        hu0 ▸ (initialShockData_pos_and_lt_one_of_mem_Ioi zero_lt_one hz).1)]
    have heq : u 0 =ᶠ[𝓝 y] initGaussianTail 1 :=
      Filter.Eventually.mono (Ioi_mem_nhds hy) fun z (hz : 1 < z) ↦
        hu0 ▸ initialShockData_of_one_le hz.le
    rw [congr_fun hut_eq y, show ψ y = deriv (initialShockData 1) y +
      (2 - 4 * y ^ 2) * Real.exp (-(y ^ 2 - 1)) by simp [ψ, hy.le],
      ← hu0, heq.deriv_eq, heq.deriv.deriv_eq,
      deriv_initGaussianTail_eq, deriv_deriv_initGaussianTail_eq]
    ring_nf
  exact ⟨zero_lt_one, hu0, rfl, hu_diff, hξ, hzero, hut_cont, hpde_neg, hpde_pos,
    initialShockData_interface_vel_of_ode zero_lt_one hu0 rfl hu_diff hξ hzero hut_cont
      hpde_neg hpde_pos⟩

/-- Closed-form extinction-time upper bound
$T(\alpha) = \frac{\sqrt{\pi} e^\alpha \mathrm{erfc}(\sqrt{\alpha})}{2 \sqrt{\alpha}}
+ \frac{2 \alpha^2}{21} + \frac{17 \alpha}{70} + 1$. -/
def extinctionTimeBound (α : ℝ) : ℝ :=
  Real.sqrt Real.pi * Real.exp α * TauCeti.Real.erfc (Real.sqrt α) / (2 * Real.sqrt α) +
    2 * α ^ 2 / 21 + 17 * α / 70 + 1
theorem extinctionTimeBound_def (α : ℝ) :
    extinctionTimeBound α =
      Real.sqrt Real.pi * Real.exp α * TauCeti.Real.erfc (Real.sqrt α) / (2 * Real.sqrt α) +
        2 * α ^ 2 / 21 + 17 * α / 70 + 1 := by rfl
@[simp, grind =]
theorem extinctionTimeBound_apply (α : ℝ) :
    extinctionTimeBound α =
      Real.sqrt Real.pi * Real.exp α * TauCeti.Real.erfc (Real.sqrt α) / (2 * Real.sqrt α) +
        2 * α ^ 2 / 21 + 17 * α / 70 + 1 := by rfl

private lemma integrableOn_exp_tail {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-α * (x ^ 2 - 1))) (Ioi 1) :=
  ((integrable_exp_neg_mul_sq hα).const_mul (Real.exp α)).integrableOn.congr_fun
    (fun x _ ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring) measurableSet_Ioi

/-- Integrability of $x \mapsto 1 - u_0(\alpha, x)$ on $(0, \infty)$ for every $\alpha > 0$. -/
theorem integrableOn_one_sub_initialShockData {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun x ↦ 1 - initialShockData α x) (Ioi 0) :=
  (Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)) ▸ IntegrableOn.union
    (continuous_const.sub (contDiff_initialShockData α).continuous).integrableOn_Ioc
    ((integrableOn_exp_tail hα).congr_fun
      (fun x (hx : 1 < x) ↦ by rw [initialShockData_of_one_le hx.le, initGaussianTail_def]; ring)
      measurableSet_Ioi)

/-- Closed-form improper integral identity
$\int_0^\infty (1 - u_0(\alpha, x))\,dx = T(\alpha)$ for every $\alpha > 0$. -/
theorem integral_one_sub_initialShockData_eq {α : ℝ} (hα : 0 < α) :
    (∫ x in Ioi 0, (1 - initialShockData α x)) = extinctionTimeBound α := by
  have hint_left : IntegrableOn (fun x ↦ 1 - initialShockData α x) (Ioc 0 1) :=
    (continuous_const.sub (contDiff_initialShockData α).continuous).integrableOn_Ioc
  have hint_right : IntegrableOn (fun x ↦ 1 - initialShockData α x) (Ioi 1) :=
    (integrableOn_exp_tail hα).congr_fun
      (fun x (hx : 1 < x) ↦ by rw [initialShockData_of_one_le hx.le, initGaussianTail_def]; ring)
      measurableSet_Ioi
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    disjoint_iff_inf_le.mpr fun x hx ↦ hx.2.not_ge hx.1.2
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union hdisj measurableSet_Ioi hint_left hint_right]
  have hleft_val : (∫ x in Ioc (0 : ℝ) 1, (1 - initialShockData α x)) =
      2 * α ^ 2 / 21 + 17 * α / 70 + 1 := by
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    let a := initCoeffA α; let b := initCoeffB α; let c := initCoeffC α
    let F : ℝ → ℝ := fun x ↦
      x + a * x ^ 5 / 5 - (a - b) * x ^ 4 / 4 - (b - c) * x ^ 3 / 3 - c * x ^ 2 / 2
    have hcongr : (∫ x in (0 : ℝ)..1, (1 - initialShockData α x)) =
        ∫ x in (0 : ℝ)..1, (1 - initQuarticAnsatz a b c x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
        rw [initialShockData_of_nonneg_of_le_one hx.1 hx.2]
    rw [hcongr]
    have hF_deriv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (1 - initQuarticAnsatz a b c x) x :=
      fun x _ ↦ ((((((hasDerivAt_id x).add (((hasDerivAt_pow 5 x).const_mul a).div_const 5)).sub
        (((hasDerivAt_pow 4 x).const_mul (a - b)).div_const 4)).sub
          (((hasDerivAt_pow 3 x).const_mul (b - c)).div_const 3)).sub
            (((hasDerivAt_pow 2 x).const_mul c).div_const 2))).congr_deriv
        (by rw [initQuarticAnsatz_def]; ring)
    have hint_poly : IntervalIntegrable (fun x ↦ 1 - initQuarticAnsatz a b c x) volume 0 1 := by
      have hfn : (fun x ↦ 1 - initQuarticAnsatz a b c x) =
          fun x ↦ 1 - x * (1 - x) * (a * x ^ 2 + b * x + c) :=
        funext fun x ↦ by rw [initQuarticAnsatz_def]
      exact (by rw [hfn]; fun_prop : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_poly]
    dsimp [F, a, b, c]; rw [initCoeffA_def, initCoeffB_def, initCoeffC_def]; ring
  have hright_val : (∫ x in Ioi (1 : ℝ), (1 - initialShockData α x)) =
      Real.sqrt Real.pi * Real.exp α * TauCeti.Real.erfc (Real.sqrt α) / (2 * Real.sqrt α) := by
    have hcongr : (∫ x in Ioi (1 : ℝ), (1 - initialShockData α x)) =
        ∫ x in Ioi (1 : ℝ), Real.exp (-α * (x ^ 2 - 1)) :=
      setIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) ↦ by
        rw [initialShockData_of_one_le hx.le, initGaussianTail_def]; ring
    rw [hcongr]
    have hsqrt_pos := Real.sqrt_pos.mpr hα
    have hpi_pos := Real.sqrt_pos.mpr Real.pi_pos
    let G : ℝ → ℝ := fun x ↦
      -(Real.sqrt Real.pi * Real.exp α / (2 * Real.sqrt α)) *
        TauCeti.Real.erfc (Real.sqrt α * x)
    have hG_deriv : ∀ x ∈ Ici (1 : ℝ), HasDerivAt G (Real.exp (-α * (x ^ 2 - 1))) x := fun x _ ↦ by
      have herfc := (TauCeti.Real.hasDerivAt_erfc (Real.sqrt α * x)).comp x
        ((hasDerivAt_id x).const_mul (Real.sqrt α))
      refine (herfc.const_mul (-(Real.sqrt Real.pi * Real.exp α / (2 * Real.sqrt α)))).congr_deriv
        ?_
      have hsq_eq : -(Real.sqrt α * x) ^ 2 = -α * x ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hα.le]; ring
      calc -(Real.sqrt Real.pi * Real.exp α / (2 * Real.sqrt α)) *
            (-(2 / Real.sqrt Real.pi * Real.exp (-(Real.sqrt α * x) ^ 2)) * (Real.sqrt α * 1))
          = Real.exp α * Real.exp (-(Real.sqrt α * x) ^ 2) := by
            field_simp [hsqrt_pos.ne', hpi_pos.ne']
        _ = Real.exp (-α * (x ^ 2 - 1)) := by rw [hsq_eq, ← Real.exp_add]; congr 1; ring
    have hG_top : Tendsto G atTop (𝓝 0) := by
      simpa [G] using (TauCeti.Real.tendsto_erfc_atTop.comp
        (tendsto_id.const_mul_atTop' hsqrt_pos)).const_mul
        (-(Real.sqrt Real.pi * Real.exp α / (2 * Real.sqrt α)))
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv
      (integrableOn_exp_tail hα) hG_top]
    dsimp [G]; rw [mul_one]; ring
  rw [hleft_val, hright_val, extinctionTimeBound_def]; ring

/-- Strict lower bound $1 < T(\alpha)$ on the extinction-time upper bound for every $\alpha > 0$. -/
theorem one_lt_extinctionTimeBound {α : ℝ} (hα : 0 < α) :
    1 < extinctionTimeBound α := by
  rw [extinctionTimeBound_def]
  have herfc := TauCeti.Real.erfc_pos (Real.sqrt α)
  have hsqrt := Real.sqrt_pos.mpr hα
  have hpi := Real.sqrt_pos.mpr Real.pi_pos
  linarith [show 0 < Real.sqrt Real.pi * Real.exp α * TauCeti.Real.erfc (Real.sqrt α) /
    (2 * Real.sqrt α) by positivity, show 0 < 2 * α ^ 2 / 21 + 17 * α / 70 by positivity]

end Papers.arxiv_2205_06467
