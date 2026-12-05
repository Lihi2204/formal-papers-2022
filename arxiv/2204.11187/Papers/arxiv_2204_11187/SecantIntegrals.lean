module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Jennings, David Ni, Wai Yan Pong,
   Serban Raianu, "The Integral of Secant and Stereographic Projections of Conic Sections",
   arXiv:2204.11187 (v1), https://arxiv.org/abs/2204.11187. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2204_11187.Defs

import Mathlib.Algebra.Polynomial.PartialFractions

/-!
# Mercator's Map and the Four Substitutions for Integrating Secant

Formalization of Sections 1 and 2 of *The Integral of Secant and Stereographic Projections of
Conic Sections* (`arXiv:2204.11187v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_11187.mercatorY`, `Papers.arxiv_2204_11187.mercator_conformal_ode`
* `Papers.arxiv_2204_11187.hasDerivAt_log_abs_sec_add_tan`,
  `Papers.arxiv_2204_11187.integral_sec_eq_log_abs_sec_add_tan`,
  `Papers.arxiv_2204_11187.turnbull_gregory_integral`
* `Papers.arxiv_2204_11187.integral_sec_barrow`,
  `Papers.arxiv_2204_11187.inv_one_sub_sq_avoid_pf`,
  `Papers.arxiv_2204_11187.integral_inv_one_sub_sq`,
  `Papers.arxiv_2204_11187.polynomial_partial_fraction_one_sub_sq`
* `Papers.arxiv_2204_11187.integral_sec_weierstrass`,
  `Papers.arxiv_2204_11187.integral_sec_modified_weierstrass`,
  `Papers.arxiv_2204_11187.integral_sec_four_methods_agree`

## Source correspondence

* `secant-arxiv.tex` Section 1 (lines 34–44): `mercatorY`, `mercatorY_hasDerivAt`,
  `mercator_conformal_ode`.
* `secant-arxiv.tex` Section 2 (lines 47–75): `hasDerivAt_sec_add_tan`,
  `integral_sec_eq_log_abs_sec_add_tan`, `turnbull_gregory_integral`, `integral_sec_barrow`,
  `inv_one_sub_sq_avoid_pf`, `hasDerivAt_half_log_avoid_pf`, `integral_inv_one_sub_sq`,
  `polynomial_partial_fraction_one_sub_sq`, `integral_sec_weierstrass`,
  `integral_sec_modified_weierstrass`.

## Formalization Notes

* None in this module.
-/

public section

namespace Papers.arxiv_2204_11187

open Real Set MeasureTheory Polynomial
open scoped Topology Polynomial

/-! ### Private interval helpers -/

private theorem uIcc_zero_subset_Ioo {L : ℝ} (hL : L ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    Set.uIcc (0 : ℝ) L ⊆ Set.Ioo (-(π / 2)) (π / 2) :=
  Set.ordConnected_Ioo.uIcc_subset ⟨neg_lt_zero.mpr (by positivity), by positivity⟩ hL

private theorem sin_mem_Ioo_of_cos_ne_zero {x : ℝ} (hx : Real.cos x ≠ 0) :
    Real.sin x ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h1 : 1 - Real.sin x ≠ 0 := one_sub_sin_ne_zero_of_cos_ne_zero hx
  have h2 : 1 + Real.sin x ≠ 0 := one_add_sin_ne_zero_of_cos_ne_zero hx
  exact ⟨lt_of_le_of_ne (Real.neg_one_le_sin x) (fun h => h2 (by linarith)),
    lt_of_le_of_ne (Real.sin_le_one x) (fun h => h1 (by linarith))⟩

/-! ### Section 1: Mercator's map projection -/

/-- Vertical coordinate on Mercator's map at latitude `L`, defined as `∫ φ in 0..L, sec φ`. -/
noncomputable def mercatorY (L : ℝ) : ℝ := ∫ φ in (0 : ℝ)..L, sec φ

/-- Definitional expansion of `mercatorY`. -/
theorem mercatorY_def (L : ℝ) : mercatorY L = ∫ φ in (0 : ℝ)..L, sec φ := (rfl)

@[simp]
theorem mercatorY_zero : mercatorY 0 = 0 := by
  rw [mercatorY_def, intervalIntegral.integral_same]

/-- Reformulation `f(L) = ∫_0^{f(L)} 1 dy = ∫_0^L sec φ dφ` from Section 1. -/
theorem mercatorY_eq_integral_one (L : ℝ) :
    mercatorY L = ∫ _ in (0 : ℝ)..(mercatorY L), (1 : ℝ) := by
  simp [intervalIntegral.integral_const]

/-- Derivative of `mercatorY` at latitude `L` when `cos` does not vanish on `[[0, L]]`. -/
theorem mercatorY_hasDerivAt {L : ℝ} (hL : ∀ φ ∈ Set.uIcc (0 : ℝ) L, Real.cos φ ≠ 0) :
    HasDerivAt mercatorY (sec L) L := by
  have hLcos : Real.cos L ≠ 0 := hL L Set.right_mem_uIcc
  have hopen : IsOpen {x : ℝ | Real.cos x ≠ 0} := Real.continuous_cos.isOpen_preimage _ isOpen_ne
  simpa only [← mercatorY_def] using intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_sec hL) (continuousOn_sec.stronglyMeasurableAtFilter hopen L hLcos)
    (continuousOn_sec.continuousAt (hopen.mem_nhds hLcos))

/-- Derivative of `mercatorY` on `(-π / 2, π / 2)`. -/
theorem mercatorY_hasDerivAt_of_mem_Ioo {L : ℝ} (hL : L ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt mercatorY (sec L) L :=
  mercatorY_hasDerivAt fun _ hφ =>
    (Real.cos_pos_of_mem_Ioo (uIcc_zero_subset_Ioo hL hφ)).ne'

/-- Infinitesimal conformality characterization for Mercator's map: for Earth radius `r > 0` and
`y` differentiable at `φ` with `HasDerivAt y y' φ` and `cos φ ≠ 0`, equating `dx = dθ` and
`dy = y' * dφ` on every infinitesimal square `r * cos φ * dθ = r * dφ` holds if and only if
`y` satisfies the ODE `HasDerivAt y (sec φ) φ`. -/
theorem mercator_conformal_ode {r φ y' : ℝ} {y : ℝ → ℝ} (hr : 0 < r) (hcos : Real.cos φ ≠ 0)
    (hy : HasDerivAt y y' φ) :
    (∀ dθ dφ : ℝ, r * Real.cos φ * dθ = r * dφ → dθ = y' * dφ) ↔
      HasDerivAt y (sec φ) φ := by
  constructor
  · intro hconf
    have h1 : (1 : ℝ) = y' * Real.cos φ := hconf 1 (Real.cos φ) (by ring)
    have hy' : y' = sec φ := by
      rw [sec_def]
      exact eq_inv_of_mul_eq_one_left (by linarith)
    simpa [hy'] using hy
  · intro hysec dθ dφ hds
    have hy' : y' = sec φ := hy.unique hysec
    have hcos_eq : Real.cos φ * dθ = dφ := mul_left_cancel₀ hr.ne' (by linarith)
    rw [hy', sec_def, ← hcos_eq, inv_mul_cancel_left₀ hcos]

/-- `mercatorY` satisfies the infinitesimal conformality condition on any latitude interval
`[[0, L]]` where `cos` does not vanish. -/
theorem mercatorY_satisfies_conformal_ode {r L : ℝ} (hr : 0 < r)
    (hL : ∀ φ ∈ Set.uIcc (0 : ℝ) L, Real.cos φ ≠ 0) :
    ∀ dθ dφ : ℝ, r * Real.cos L * dθ = r * dφ → dθ = deriv mercatorY L * dφ := by
  have hderiv : HasDerivAt mercatorY (sec L) L := mercatorY_hasDerivAt hL
  rw [hderiv.deriv]
  exact (mercator_conformal_ode hr (hL L Set.right_mem_uIcc) hderiv).mpr hderiv

/-! ### Section 2, Method 1: Gregory substitution & Turnbull's integral -/

/-- Derivative `(tan x)' = sec x ^ 2` when `cos x ≠ 0`. -/
theorem hasDerivAt_tan_eq_sec_sq {x : ℝ} (hx : Real.cos x ≠ 0) :
    HasDerivAt Real.tan (sec x ^ 2) x := by
  convert Real.hasDerivAt_tan hx using 1
  rw [sec_eq_one_div, one_div, inv_pow, one_div]

/-- Derivative `(sec x + tan x)' = sec x * (sec x + tan x)` when `cos x ≠ 0`. -/
theorem hasDerivAt_sec_add_tan {x : ℝ} (hx : Real.cos x ≠ 0) :
    HasDerivAt (fun t => sec t + Real.tan t) (sec x * (sec x + Real.tan x)) x := by
  convert (hasDerivAt_sec hx).add (hasDerivAt_tan_eq_sec_sq hx) using 1
  ring

/-- Derivative `(log |sec x + tan x|)' = sec x` when `cos x ≠ 0`. -/
theorem hasDerivAt_log_abs_sec_add_tan {x : ℝ} (hx : Real.cos x ≠ 0) :
    HasDerivAt (fun t => Real.log |sec t + Real.tan t|) (sec x) x := by
  have hfun : (fun t => Real.log |sec t + Real.tan t|) = fun t => Real.log (sec t + Real.tan t) :=
    funext fun t => Real.log_abs _
  rw [hfun]
  convert (hasDerivAt_sec_add_tan hx).log (sec_add_tan_ne_zero hx) using 1
  exact (mul_div_cancel_right₀ (sec x) (sec_add_tan_ne_zero hx)).symm

/-- Fundamental integral formula `∫ x in a..b, sec x = log |sec b + tan b| - log |sec a + tan a|`
when `cos` does not vanish on `[[a, b]]`. -/
theorem integral_sec_eq_log_abs_sec_add_tan {a b : ℝ}
    (h : ∀ x ∈ Set.uIcc a b, Real.cos x ≠ 0) :
    ∫ x in a..b, sec x = Real.log |sec b + Real.tan b| - Real.log |sec a + Real.tan a| :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hx => hasDerivAt_log_abs_sec_add_tan (h _ hx)) (intervalIntegrable_sec h)

/-- First equality in Turnbull's geometric account of Gregory's integral:
`∫ θ in 0..α, sec θ = ∫ u in (1 / √2)..((sec α + tan α) / √2), u⁻¹`. -/
theorem turnbull_gregory_integral_eq {α : ℝ} (hα : α ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    ∫ θ in (0 : ℝ)..α, sec θ =
      ∫ u in (1 / √2)..((sec α + Real.tan α) / √2), u⁻¹ := by
  have hsub : Set.uIcc (0 : ℝ) α ⊆ Set.Ioo (-(π / 2)) (π / 2) := uIcc_zero_subset_Ioo hα
  have hcos : ∀ θ ∈ Set.uIcc (0 : ℝ) α, Real.cos θ ≠ 0 := fun _ hθ =>
    (Real.cos_pos_of_mem_Ioo (hsub hθ)).ne'
  let f : ℝ → ℝ := fun θ => (sec θ + Real.tan θ) / √2
  let f' : ℝ → ℝ := fun θ => sec θ * (sec θ + Real.tan θ) / √2
  have hf_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) α, HasDerivAt f (f' θ) θ := fun θ hθ =>
    (hasDerivAt_sec_add_tan (hcos θ hθ)).div_const √2
  have hf'_cont : ContinuousOn f' (Set.uIcc (0 : ℝ) α) :=
    ((continuousOn_sec.mono hcos).mul
      ((continuousOn_sec.mono hcos).add (Real.continuousOn_tan.mono hcos))).div_const √2
  have hg_cont : ContinuousOn Inv.inv (f '' Set.uIcc (0 : ℝ) α) := by
    refine continuousOn_inv₀.mono ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact (div_pos (sec_add_tan_pos_of_mem_Ioo (hsub hθ)) (Real.sqrt_pos.mpr (by norm_num))).ne'
  have hcomp := intervalIntegral.integral_comp_mul_deriv' hf_deriv hf'_cont hg_cont
  have hf0 : f 0 = 1 / √2 := by simp [f]
  have hfa : f α = (sec α + Real.tan α) / √2 := rfl
  rw [hf0, hfa] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  have hne : sec θ + Real.tan θ ≠ 0 := sec_add_tan_ne_zero (hcos θ hθ)
  have hsq : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  change sec θ = (f θ)⁻¹ * f' θ
  dsimp [f, f']
  field_simp [hne, hsq]

/-- Second equality in Turnbull's geometric account of Gregory's integral:
`∫ u in (1 / √2)..((sec α + tan α) / √2), u⁻¹ = log (sec α + tan α)`. -/
theorem turnbull_gregory_inv_integral_eq {α : ℝ} (hα : α ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    ∫ u in (1 / √2)..((sec α + Real.tan α) / √2), u⁻¹ = Real.log (sec α + Real.tan α) := by
  have ha : 0 < 1 / √2 := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  have hb : 0 < (sec α + Real.tan α) / √2 :=
    div_pos (sec_add_tan_pos_of_mem_Ioo hα) (Real.sqrt_pos.mpr (by norm_num))
  have hsq : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [integral_inv_of_pos ha hb]
  congr 1
  field_simp [hsq]

/-- Turnbull's geometric account of Gregory's definite integral on `(-π / 2, π / 2)`. -/
theorem turnbull_gregory_integral {α : ℝ} (hα : α ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    (∫ θ in (0 : ℝ)..α, sec θ) =
      (∫ u in (1 / √2)..((sec α + Real.tan α) / √2), u⁻¹) ∧
    (∫ u in (1 / √2)..((sec α + Real.tan α) / √2), u⁻¹) =
      Real.log (sec α + Real.tan α) :=
  ⟨turnbull_gregory_integral_eq hα, turnbull_gregory_inv_integral_eq hα⟩

/-! ### Section 2, Method 2: Barrow substitution & partial-fraction avoidance -/

/-- Algebraic rewrite `sec x = cos x / (1 - sin x ^ 2)` when `cos x ≠ 0`. -/
theorem sec_eq_cos_div_one_sub_sin_sq {x : ℝ} (hx : Real.cos x ≠ 0) :
    sec x = Real.cos x / (1 - Real.sin x ^ 2) := by
  have hsq : 1 - Real.sin x ^ 2 = Real.cos x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  rw [hsq, sec_eq_one_div]
  field_simp [hx]

/-- Barrow's substitution `u = sin x`:
`∫ x in a..b, sec x = ∫ u in sin a..sin b, (1 - u ^ 2)⁻¹`. -/
theorem integral_sec_barrow {a b : ℝ} (h : ∀ x ∈ Set.uIcc a b, Real.cos x ≠ 0) :
    ∫ x in a..b, sec x = ∫ u in (Real.sin a)..(Real.sin b), (1 - u ^ 2)⁻¹ := by
  have hg : ContinuousOn (fun u : ℝ => (1 - u ^ 2)⁻¹) (Real.sin '' Set.uIcc a b) := by
    refine (continuous_const.sub (continuous_pow 2)).continuousOn.inv₀ ?_
    rintro _ ⟨x, hx, rfl⟩
    change 1 - Real.sin x ^ 2 ≠ 0
    have hsq : 1 - Real.sin x ^ 2 = Real.cos x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
    rw [hsq]
    exact pow_ne_zero 2 (h x hx)
  rw [← intervalIntegral.integral_comp_mul_deriv' (fun x _ => Real.hasDerivAt_sin x)
    Real.continuous_cos.continuousOn hg]
  refine intervalIntegral.integral_congr fun x hx => ?_
  dsimp only [Function.comp_def]
  rw [sec_eq_cos_div_one_sub_sin_sq (h x hx), div_eq_inv_mul, mul_comm]

private lemma one_sub_sq_ne_zero_parts {u : ℝ} (hu1 : u ≠ 1) (hum1 : u ≠ -1) :
    1 + u ≠ 0 ∧ 1 - u ≠ 0 ∧ 1 - u ^ 2 ≠ 0 := by
  have hp : 1 + u ≠ 0 := fun h0 => hum1 (by linarith)
  have hm : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  have hsq : 1 - u ^ 2 ≠ 0 := by
    rw [show 1 - u ^ 2 = (1 + u) * (1 - u) by ring]
    exact mul_ne_zero hp hm
  exact ⟨hp, hm, hsq⟩

/-- Partial-fraction avoidance identity from Section 2:
`1 / (1 - u ^ 2) = (1 - u + u) / ((1 + u) * (1 - u))`
`= (1 / 2) * (2 / (1 + u) - (-2 * u) / (1 - u ^ 2)) = (1 / 2) * (1 / (1 + u) + 1 / (1 - u))`
for `u ≠ ±1`. -/
theorem inv_one_sub_sq_avoid_pf {u : ℝ} (hu1 : u ≠ 1) (hum1 : u ≠ -1) :
    1 / (1 - u ^ 2) = (1 - u + u) / ((1 + u) * (1 - u)) ∧
    (1 - u + u) / ((1 + u) * (1 - u)) =
      (1 / 2 : ℝ) * (2 / (1 + u) - (-2 * u) / (1 - u ^ 2)) ∧
    (1 / 2 : ℝ) * (2 / (1 + u) - (-2 * u) / (1 - u ^ 2)) =
      (1 / 2 : ℝ) * (1 / (1 + u) + 1 / (1 - u)) := by
  obtain ⟨hp, hm, hsq⟩ := one_sub_sq_ne_zero_parts hu1 hum1
  refine ⟨?_, ?_, ?_⟩ <;> · field_simp [hp, hm, hsq]; ring

/-- Alternative algebraic partial-fraction splitting from Section 2 (line 72): rewriting `1` as
`(1 / 2 + u / 2) + (1 / 2 - u / 2)` directly separates `1 / (1 - u ^ 2)` into
`(1 / 2) / (1 - u) + (1 / 2) / (1 + u)` for `u ≠ ±1`. -/
theorem inv_one_sub_sq_split_half {u : ℝ} (hu1 : u ≠ 1) (hum1 : u ≠ -1) :
    1 / (1 - u ^ 2) = ((1 / 2 + u / 2) + (1 / 2 - u / 2)) / ((1 + u) * (1 - u)) ∧
    ((1 / 2 + u / 2) + (1 / 2 - u / 2)) / ((1 + u) * (1 - u)) =
      (1 / 2 : ℝ) / (1 - u) + (1 / 2 : ℝ) / (1 + u) := by
  obtain ⟨hp, hm, hsq⟩ := one_sub_sq_ne_zero_parts hu1 hum1
  constructor
  · field_simp [hp, hm, hsq]; ring
  · field_simp [hp, hm, hsq]

/-- Antiderivative for the partial-fraction avoidance formula and equivalence with
`(1 / 2) * log |(1 + u) / (1 - u)|`. -/
theorem hasDerivAt_half_log_avoid_pf {u : ℝ} (hu1 : u ≠ 1) (hum1 : u ≠ -1) :
    HasDerivAt (fun t => (1 / 2 : ℝ) * (2 * Real.log |1 + t| - Real.log |1 - t ^ 2|))
      (1 - u ^ 2)⁻¹ u ∧
    (1 / 2 : ℝ) * (2 * Real.log |1 + u| - Real.log |1 - u ^ 2|) =
      (1 / 2 : ℝ) * Real.log |(1 + u) / (1 - u)| := by
  obtain ⟨hp, hm, hsq⟩ := one_sub_sq_ne_zero_parts hu1 hum1
  constructor
  · have hfn : (fun t => (1 / 2 : ℝ) * (2 * Real.log |1 + t| - Real.log |1 - t ^ 2|)) =
        fun t => (1 / 2 : ℝ) * (2 * Real.log (1 + t) - Real.log (1 - t ^ 2)) :=
      funext fun t => by rw [Real.log_abs, Real.log_abs]
    rw [hfn]
    have hd1 : HasDerivAt (fun t : ℝ => 1 + t) 1 u := by
      simpa using (hasDerivAt_id' u).const_add (1 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_sub (1 : ℝ)
    convert (((hd1.log hp).const_mul 2).sub (hd2.log hsq)).const_mul (1 / 2 : ℝ) using 1
    have hpf := inv_one_sub_sq_avoid_pf hu1 hum1
    rw [← one_div, hpf.1, hpf.2.1]
    ring
  · rw [Real.log_abs, Real.log_abs, Real.log_abs,
      show 1 - u ^ 2 = (1 + u) * (1 - u) by ring, Real.log_mul hp hm, Real.log_div hp hm]
    ring

/-- Definite integral of `(1 - u ^ 2)⁻¹` on any interval avoiding `±1`:
`∫ u in u₀..u₁, (1 - u ^ 2)⁻¹ = (1 / 2) * log |(1 + u₁) / (1 - u₁)| -`
`(1 / 2) * log |(1 + u₀) / (1 - u₀)|`. -/
theorem integral_inv_one_sub_sq {u₀ u₁ : ℝ}
    (h1 : (1 : ℝ) ∉ Set.uIcc u₀ u₁) (hm1 : (-1 : ℝ) ∉ Set.uIcc u₀ u₁) :
    ∫ u in u₀..u₁, (1 - u ^ 2)⁻¹ =
      (1 / 2 : ℝ) * Real.log |(1 + u₁) / (1 - u₁)| -
        (1 / 2 : ℝ) * Real.log |(1 + u₀) / (1 - u₀)| := by
  have hu : ∀ u ∈ Set.uIcc u₀ u₁, u ≠ 1 ∧ u ≠ -1 := fun u hu =>
    ⟨fun heq => h1 (heq ▸ hu), fun heq => hm1 (heq ▸ hu)⟩
  have hderiv : ∀ u ∈ Set.uIcc u₀ u₁,
      HasDerivAt (fun t => (1 / 2 : ℝ) * (2 * Real.log |1 + t| - Real.log |1 - t ^ 2|))
        (1 - u ^ 2)⁻¹ u :=
    fun u hmem => (hasDerivAt_half_log_avoid_pf (hu u hmem).1 (hu u hmem).2).1
  have hcont : ContinuousOn (fun u : ℝ => (1 - u ^ 2)⁻¹) (Set.uIcc u₀ u₁) := by
    refine (continuous_const.sub (continuous_pow 2)).continuousOn.inv₀ ?_
    intro u hmem h0
    change 1 - u ^ 2 = 0 at h0
    rcases mul_eq_zero.mp (show (1 + u) * (1 - u) = 0 by linarith) with hp | hm
    · exact (hu u hmem).2 (by linarith)
    · exact (hu u hmem).1 (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    (hasDerivAt_half_log_avoid_pf
      (hu u₀ Set.left_mem_uIcc).1 (hu u₀ Set.left_mem_uIcc).2).2,
    (hasDerivAt_half_log_avoid_pf
      (hu u₁ Set.right_mem_uIcc).1 (hu u₁ Set.right_mem_uIcc).2).2]

/-- Equivalence between Barrow's logarithmic expression and Gregory's `log |sec x + tan x|`. -/
theorem half_log_sin_eq_log_sec_add_tan {x : ℝ} (hx : Real.cos x ≠ 0) :
    (1 / 2 : ℝ) * Real.log |(1 + Real.sin x) / (1 - Real.sin x)| =
      Real.log |sec x + Real.tan x| := by
  have hadd : 1 + Real.sin x ≠ 0 := one_add_sin_ne_zero_of_cos_ne_zero hx
  have hsub : 1 - Real.sin x ≠ 0 := one_sub_sin_ne_zero_of_cos_ne_zero hx
  have hsq_eq : (1 + Real.sin x) / (1 - Real.sin x) = (sec x + Real.tan x) ^ 2 := by
    rw [sec_add_tan_eq_div, div_pow, show Real.cos x ^ 2 = (1 + Real.sin x) * (1 - Real.sin x)
      by linarith [Real.sin_sq_add_cos_sq x]]
    field_simp [hx, hadd, hsub]
  rw [Real.log_abs, Real.log_abs, hsq_eq, Real.log_pow]
  simp only [Nat.cast_ofNat]
  ring

/-- Complete evaluation of Barrow's integral `∫ u in sin a..sin b, (1 - u ^ 2)⁻¹` when
`cos` does not vanish on `[[a, b]]`. -/
theorem integral_sec_barrow_eval {a b : ℝ} (h : ∀ x ∈ Set.uIcc a b, Real.cos x ≠ 0) :
    ∫ u in (Real.sin a)..(Real.sin b), (1 - u ^ 2)⁻¹ =
      Real.log |sec b + Real.tan b| - Real.log |sec a + Real.tan a| := by
  have hsub : Set.uIcc (Real.sin a) (Real.sin b) ⊆ Set.Ioo (-1 : ℝ) 1 :=
    Set.ordConnected_Ioo.uIcc_subset (sin_mem_Ioo_of_cos_ne_zero (h a Set.left_mem_uIcc))
      (sin_mem_Ioo_of_cos_ne_zero (h b Set.right_mem_uIcc))
  rw [integral_inv_one_sub_sq (fun hm => lt_irrefl (1 : ℝ) (hsub hm).2)
      (fun hm => lt_irrefl (-1 : ℝ) (hsub hm).1),
    half_log_sin_eq_log_sec_add_tan (h b Set.right_mem_uIcc),
    half_log_sin_eq_log_sec_add_tan (h a Set.left_mem_uIcc)]

/-- Polynomial partial-fraction decomposition of `1 / (1 - X ^ 2)` in `RatFunc ℝ`,
derived via `Polynomial.div_eq_quo_add_rem_div_add_rem_div` and uniqueness. -/
theorem polynomial_partial_fraction_one_sub_sq :
    (1 : RatFunc ℝ) / (1 - RatFunc.X ^ 2) =
      (1 / 2 : RatFunc ℝ) / (1 + RatFunc.X) + (1 / 2 : RatFunc ℝ) / (1 - RatFunc.X) := by
  let g₁ : ℝ[X] := Polynomial.X + Polynomial.C 1
  let g₂ : ℝ[X] := Polynomial.X - Polynomial.C 1
  have hg₁ : g₁.Monic := Polynomial.monic_X_add_C 1
  have hg₂ : g₂.Monic := Polynomial.monic_X_sub_C 1
  have hcop : IsCoprime g₁ g₂ := ⟨Polynomial.C (1 / 2 : ℝ), Polynomial.C (-(1 / 2 : ℝ)), by
    calc Polynomial.C (1 / 2 : ℝ) * g₁ + Polynomial.C (-(1 / 2 : ℝ)) * g₂
        = (Polynomial.C (1 / 2 : ℝ) + Polynomial.C (-(1 / 2 : ℝ))) * Polynomial.X +
            (Polynomial.C (1 / 2 : ℝ) - Polynomial.C (-(1 / 2 : ℝ))) * Polynomial.C 1 := by
          dsimp [g₁, g₂]; ring
      _ = 1 := by rw [← Polynomial.C_add, ← Polynomial.C_sub]; norm_num⟩
  obtain ⟨q, r₁, r₂, hr₁, hr₂, hpf⟩ :=
    Polynomial.div_eq_quo_add_rem_div_add_rem_div (RatFunc ℝ) (-1 : ℝ[X]) hg₁ hg₂ hcop
  have hrc1 : (Polynomial.C (1 / 2 : ℝ)).degree < g₁.degree := by
    dsimp [g₁]; rw [Polynomial.degree_X_add_C]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hrc2 : (Polynomial.C (-(1 / 2 : ℝ))).degree < g₂.degree := by
    dsimp [g₂]; rw [Polynomial.degree_X_sub_C]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hg1_eq : algebraMap ℝ[X] (RatFunc ℝ) g₁ = RatFunc.X + 1 := by simp [g₁]
  have hg2_eq : algebraMap ℝ[X] (RatFunc ℝ) g₂ = RatFunc.X - 1 := by simp [g₂]
  have hg1_ne : (RatFunc.X + 1 : RatFunc ℝ) ≠ 0 := by
    rw [← hg1_eq]; exact RatFunc.algebraMap_ne_zero hg₁.ne_zero
  have hg2_ne : (RatFunc.X - 1 : RatFunc ℝ) ≠ 0 := by
    rw [← hg2_eq]; exact RatFunc.algebraMap_ne_zero hg₂.ne_zero
  have hcanon :
      (algebraMap ℝ[X] (RatFunc ℝ) (-1) /
          (algebraMap ℝ[X] (RatFunc ℝ) g₁ * algebraMap ℝ[X] (RatFunc ℝ) g₂)) =
        algebraMap ℝ[X] (RatFunc ℝ) 0 +
          algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C (1 / 2 : ℝ)) /
            algebraMap ℝ[X] (RatFunc ℝ) g₁ +
          algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C (-(1 / 2 : ℝ))) /
            algebraMap ℝ[X] (RatFunc ℝ) g₂ := by
    rw [hg1_eq, hg2_eq]
    simp only [map_neg, map_one, map_zero, RatFunc.algebraMap_C, map_div₀, map_ofNat]
    field_simp [hg1_ne, hg2_ne]; ring
  rcases Polynomial.quo_add_rem_div_add_rem_div_unique (RatFunc ℝ) hg₁ hg₂ hcop
      hr₁ hrc1 hr₂ hrc2 (hpf.symm.trans hcanon) with ⟨rfl, rfl, rfl⟩
  simp only [Algebra.cast] at hpf
  rw [hg1_eq, hg2_eq] at hpf
  simp only [map_neg, map_one, map_zero, RatFunc.algebraMap_C, map_div₀, map_ofNat] at hpf
  have hsub1 : (1 + RatFunc.X : RatFunc ℝ) ≠ 0 := fun h0 => hg1_ne (by linear_combination h0)
  have hsub2 : (1 - RatFunc.X : RatFunc ℝ) ≠ 0 := fun h0 => hg2_ne (by linear_combination -h0)
  rw [show (1 - RatFunc.X ^ 2 : RatFunc ℝ) = -((RatFunc.X + 1) * (RatFunc.X - 1)) by ring,
    div_neg, ← neg_div, hpf]
  field_simp [hg1_ne, hg2_ne, hsub1, hsub2]; ring

/-! ### Section 2, Methods 3 & 4: Weierstrass and modified Weierstrass substitutions -/

/-- Weierstrass substitution `t = tan (x / 2)`:
`∫ x in a..b, sec x = ∫ t in tan (a / 2)..tan (b / 2), 2 / (1 - t ^ 2)`. -/
theorem integral_sec_weierstrass {a b : ℝ}
    (h : ∀ x ∈ Set.uIcc a b, Real.cos x ≠ 0 ∧ Real.cos (x / 2) ≠ 0) :
    ∫ x in a..b, sec x =
      ∫ t in (Real.tan (a / 2))..(Real.tan (b / 2)), 2 / (1 - t ^ 2) := by
  let f : ℝ → ℝ := fun x => Real.tan (x / 2)
  let f' : ℝ → ℝ := fun x => (1 / Real.cos (x / 2) ^ 2) * (1 / 2)
  have hf : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x := fun x hx => by
    dsimp only [f, f']
    exact (Real.hasDerivAt_tan (h x hx).2).comp x ((hasDerivAt_id' x).div_const 2)
  have hf' : ContinuousOn f' (Set.uIcc a b) :=
    (continuousOn_const.div ((Real.continuous_cos.comp
      (continuous_id.div_const 2)).continuousOn.pow 2)
      fun x hx => pow_ne_zero 2 (h x hx).2).mul continuousOn_const
  have hg : ContinuousOn (fun t : ℝ => 2 / (1 - t ^ 2)) (f '' Set.uIcc a b) := by
    refine continuousOn_const.div (continuous_const.sub (continuous_pow 2)).continuousOn ?_
    rintro _ ⟨x, hx, rfl⟩ h0
    change 1 - Real.tan (x / 2) ^ 2 = 0 at h0
    have hcos := cos_eq_one_sub_tan_half_sq_div (h x hx).2
    rw [h0, zero_div] at hcos
    exact (h x hx).1 hcos
  rw [← intervalIntegral.integral_comp_mul_deriv' hf hf' hg]
  refine intervalIntegral.integral_congr fun x hx => ?_
  have hc0 : Real.cos (x / 2) ≠ 0 := (h x hx).2
  have h1t : 1 + Real.tan (x / 2) ^ 2 = (Real.cos (x / 2) ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hc0),
      Real.cos_sq_add_sin_sq, one_div]
  have h1m : 1 - Real.tan (x / 2) ^ 2 ≠ 0 := fun h0 => (h x hx).1 <| by
    have hcos := cos_eq_one_sub_tan_half_sq_div hc0
    rwa [h0, zero_div] at hcos
  rw [sec_eq_one_div, cos_eq_one_sub_tan_half_sq_div hc0]
  change 1 / ((1 - Real.tan (x / 2) ^ 2) / (1 + Real.tan (x / 2) ^ 2)) =
    2 / (1 - Real.tan (x / 2) ^ 2) * ((1 / Real.cos (x / 2) ^ 2) * (1 / 2))
  rw [h1t]
  have hden : (Real.cos (x / 2) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hc0)
  field_simp [hc0, h1m, hden]

/-- Equivalence between Weierstrass's logarithmic antiderivative and `log |sec x + tan x|`. -/
theorem log_weierstrass_eq_log_sec_add_tan {x : ℝ} (hx : Real.cos x ≠ 0)
    (hx2 : Real.cos (x / 2) ≠ 0) :
    Real.log |(1 + Real.tan (x / 2)) / (1 - Real.tan (x / 2))| =
      Real.log |sec x + Real.tan x| := by
  rw [← tan_shifted_eq_one_add_tan_half_div hx hx2, tan_shifted_eq_sec_add_tan hx]

/-- Complete evaluation of the Weierstrass integral
`∫ t in tan (a / 2)..tan (b / 2), 2 / (1 - t ^ 2)`. -/
theorem integral_sec_weierstrass_eval {a b : ℝ}
    (h : ∀ x ∈ Set.uIcc a b, Real.cos x ≠ 0 ∧ Real.cos (x / 2) ≠ 0) :
    ∫ t in (Real.tan (a / 2))..(Real.tan (b / 2)), 2 / (1 - t ^ 2) =
      Real.log |sec b + Real.tan b| - Real.log |sec a + Real.tan a| := by
  let f : ℝ → ℝ := fun x => Real.tan (x / 2)
  have hf_cont : ContinuousOn f (Set.uIcc a b) :=
    Real.continuousOn_tan.comp (continuous_id.div_const 2).continuousOn fun x hx => (h x hx).2
  have him : Set.uIcc (f a) (f b) ⊆ f '' Set.uIcc a b := intermediate_value_uIcc hf_cont
  have hno_pm1 : ∀ t ∈ f '' Set.uIcc a b, t ≠ 1 ∧ t ≠ -1 := by
    rintro _ ⟨x, hx, rfl⟩
    have h1m : 1 - Real.tan (x / 2) ^ 2 ≠ 0 := fun h0 => (h x hx).1 <| by
      have hcos := cos_eq_one_sub_tan_half_sq_div (h x hx).2
      rwa [h0, zero_div] at hcos
    exact ⟨fun h1 => h1m (by dsimp only [f] at h1; rw [h1]; ring),
      fun hm1 => h1m (by dsimp only [f] at hm1; rw [hm1]; ring)⟩
  have hmul : ∫ t in (Real.tan (a / 2))..(Real.tan (b / 2)), 2 / (1 - t ^ 2) =
      2 * ∫ t in (Real.tan (a / 2))..(Real.tan (b / 2)), (1 - t ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [div_eq_mul_inv]
  rw [hmul, integral_inv_one_sub_sq
      (fun hm => (hno_pm1 1 (him hm)).1 rfl) (fun hm => (hno_pm1 (-1) (him hm)).2 rfl)]
  dsimp only [f]
  rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_one_div_cancel (by norm_num), one_mul, one_mul,
    log_weierstrass_eq_log_sec_add_tan (h b Set.right_mem_uIcc).1 (h b Set.right_mem_uIcc).2,
    log_weierstrass_eq_log_sec_add_tan (h a Set.left_mem_uIcc).1 (h a Set.left_mem_uIcc).2]

/-- First equality for the modified Weierstrass substitution `s = tan (x / 2 + π / 4)`:
`∫ x in a..b, sec x = ∫ s in tan (a / 2 + π / 4)..tan (b / 2 + π / 4), s⁻¹`. -/
theorem integral_sec_modified_weierstrass_eq {a b : ℝ}
    (h : ∀ x ∈ Set.uIcc a b, Real.cos x ≠ 0) :
    ∫ x in a..b, sec x =
      ∫ s in (Real.tan (a / 2 + π / 4))..(Real.tan (b / 2 + π / 4)), s⁻¹ := by
  let f : ℝ → ℝ := fun x => Real.tan (x / 2 + π / 4)
  let f' : ℝ → ℝ := fun x => (1 / Real.cos (x / 2 + π / 4) ^ 2) * (1 / 2)
  have hc : ∀ x ∈ Set.uIcc a b, Real.cos (x / 2 + π / 4) ≠ 0 := fun x hx =>
    cos_shifted_ne_zero_of_cos_ne_zero (h x hx)
  have hf : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x := fun x hx => by
    dsimp only [f, f']
    exact (Real.hasDerivAt_tan (hc x hx)).comp x
      (((hasDerivAt_id' x).div_const 2).add_const (π / 4))
  have hf' : ContinuousOn f' (Set.uIcc a b) :=
    (continuousOn_const.div ((Real.continuous_cos.comp
      ((continuous_id.div_const 2).add continuous_const)).continuousOn.pow 2)
      fun x hx => pow_ne_zero 2 (hc x hx)).mul continuousOn_const
  have hg : ContinuousOn Inv.inv (f '' Set.uIcc a b) := by
    refine continuousOn_inv₀.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact tan_shifted_ne_zero_of_cos_ne_zero (h x hx)
  rw [← intervalIntegral.integral_comp_mul_deriv' hf hf' hg]
  refine intervalIntegral.integral_congr fun x hx => ?_
  change sec x = (f x)⁻¹ * f' x
  rw [sec_eq_one_div, cos_eq_two_mul_sin_cos_shifted]
  dsimp [f, f']
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc x hx, sin_shifted_ne_zero_of_cos_ne_zero (h x hx)]

/-- Second equality for the modified Weierstrass substitution:
`∫ s in tan (a / 2 + π / 4)..tan (b / 2 + π / 4), s⁻¹ =`
`log |tan (b / 2 + π / 4)| - log |tan (a / 2 + π / 4)|`. -/
theorem integral_sec_modified_weierstrass_inv_eq {a b : ℝ}
    (h : ∀ x ∈ Set.uIcc a b, Real.cos x ≠ 0) :
    ∫ s in (Real.tan (a / 2 + π / 4))..(Real.tan (b / 2 + π / 4)), s⁻¹ =
      Real.log |Real.tan (b / 2 + π / 4)| - Real.log |Real.tan (a / 2 + π / 4)| := by
  let f : ℝ → ℝ := fun x => Real.tan (x / 2 + π / 4)
  have hf_cont : ContinuousOn f (Set.uIcc a b) :=
    Real.continuousOn_tan.comp ((continuous_id.div_const 2).add continuous_const).continuousOn
      fun x hx => cos_shifted_ne_zero_of_cos_ne_zero (h x hx)
  have him : Set.uIcc (f a) (f b) ⊆ f '' Set.uIcc a b := intermediate_value_uIcc hf_cont
  have hzero : (0 : ℝ) ∉ Set.uIcc (f a) (f b) := by
    intro h0
    rcases him h0 with ⟨x, hx, hfx⟩
    exact tan_shifted_ne_zero_of_cos_ne_zero (h x hx) hfx
  rw [integral_inv hzero,
    Real.log_div (tan_shifted_ne_zero_of_cos_ne_zero (h b Set.right_mem_uIcc))
      (tan_shifted_ne_zero_of_cos_ne_zero (h a Set.left_mem_uIcc)),
    Real.log_abs, Real.log_abs]

/-- Modified Weierstrass substitution `s = tan (x / 2 + π / 4)` from Section 2. -/
theorem integral_sec_modified_weierstrass {a b : ℝ}
    (h : ∀ x ∈ Set.uIcc a b, Real.cos x ≠ 0) :
    (∫ x in a..b, sec x) =
      (∫ s in (Real.tan (a / 2 + π / 4))..(Real.tan (b / 2 + π / 4)), s⁻¹) ∧
    (∫ s in (Real.tan (a / 2 + π / 4))..(Real.tan (b / 2 + π / 4)), s⁻¹) =
      Real.log |Real.tan (b / 2 + π / 4)| - Real.log |Real.tan (a / 2 + π / 4)| :=
  ⟨integral_sec_modified_weierstrass_eq h, integral_sec_modified_weierstrass_inv_eq h⟩

/-- Agreement of all four Section 2 evaluation methods on any interval `[[a, b]]` where
`cos x ≠ 0` and `cos (x / 2) ≠ 0`. -/
theorem integral_sec_four_methods_agree {a b : ℝ}
    (h : ∀ x ∈ Set.uIcc a b, Real.cos x ≠ 0 ∧ Real.cos (x / 2) ≠ 0) :
    let val := Real.log |sec b + Real.tan b| - Real.log |sec a + Real.tan a|
    (∫ x in a..b, sec x) = val ∧
    (∫ u in (Real.sin a)..(Real.sin b), (1 - u ^ 2)⁻¹) = val ∧
    (∫ t in (Real.tan (a / 2))..(Real.tan (b / 2)), 2 / (1 - t ^ 2)) = val ∧
    (∫ s in (Real.tan (a / 2 + π / 4))..(Real.tan (b / 2 + π / 4)), s⁻¹) = val := by
  have hcos : ∀ x ∈ Set.uIcc a b, Real.cos x ≠ 0 := fun x hx => (h x hx).1
  refine ⟨integral_sec_eq_log_abs_sec_add_tan hcos, integral_sec_barrow_eval hcos,
    integral_sec_weierstrass_eval h, ?_⟩
  rw [integral_sec_modified_weierstrass_inv_eq hcos,
    tan_shifted_eq_sec_add_tan (hcos b Set.right_mem_uIcc),
    tan_shifted_eq_sec_add_tan (hcos a Set.left_mem_uIcc)]

end Papers.arxiv_2204_11187
