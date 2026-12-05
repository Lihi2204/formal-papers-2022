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

public import Papers.arxiv_2204_11187.Defs
public import Papers.arxiv_2204_11187.SecantIntegrals

/-!
# Buildups to Gregory's Substitution and the Differential Equation Approach

This module formalizes Section 3 (*Connections Between the Four Substitutions and Other Ideas*) of
*The Integral of Secant and Stereographic Projections of Conic Sections* (`arXiv:2204.11187v1`)
under standard Lean axioms.

Liouville's theorem on integration in finite terms is cited in the paper strictly as historical
motivation for trying the logarithmic derivative ansatz `sec x = u'(x) / u(x)`. The resulting
ordinary differential equation `u'(x) * cos x = u(x)`, the algebraic identities `(one)` and
`(two)`, and the direct integration of `sec` are completely unconditional calculus arguments.

## Main declarations

* `Papers.arxiv_2204_11187.logDeriv_eq_sec_iff_ode`: equivalence between
  `HasDerivAt (fun y => Real.log |u y|) (sec x) x`, `u' / u x = sec x`, and
  `u' * Real.cos x = u x`.
* `Papers.arxiv_2204_11187.auxiliary_h_deriv`,
  `Papers.arxiv_2204_11187.ode_quotient_hasDerivAt_zero`: differentiation of
  `h(x) = u(x) * cos x` and vanishing of the derivative of `h(x) / (1 + sin x)`.
* `Papers.arxiv_2204_11187.ode_general_solution_on_interval`,
  `Papers.arxiv_2204_11187.gregory_ansatz_solves_ode`: characterization of solutions on a
  convex interval avoiding zeros of `cos`, and verification that `sec x + tan x` solves the ODE.
* `Papers.arxiv_2204_11187.identity_one`,
  `Papers.arxiv_2204_11187.integral_sec_via_identity_one`,
  `Papers.arxiv_2204_11187.integral_sec_eq_log_abs_of_identity_one`: algebraic decomposition
  `(one)` and direct evaluation of `∫ x in a..b, sec x`.
* `Papers.arxiv_2204_11187.identity_one_to_gregory`,
  `Papers.arxiv_2204_11187.identity_two`: the second buildup to Gregory's substitution and
  algebraic identity `(two)`.

## Source correspondence

* `secant-arxiv.tex` Section 3, lines 76–123 (`arXiv:2204.11187v1`): ODE derivation,
  identity `(one)` and its integral, the second Gregory buildup, and identity `(two)`.

## Formalization Notes

* None in Section 3.
-/

public section

namespace Papers.arxiv_2204_11187

open Real Set MeasureTheory
open scoped Topology

/-! ### Logarithmic derivative ansatz and ODE equivalence -/

private theorem hasDerivAt_log_abs {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hx : f x ≠ 0) :
    HasDerivAt (fun y => Real.log |f y|) (f' / f x) x := by
  have hfn : (fun y => Real.log (f y)) = fun y => Real.log |f y| :=
    funext fun y => (Real.log_abs (f y)).symm
  rw [← hfn]
  exact hf.log hx

/-- Algebraic equivalence `u' / u_x = sec x ↔ u' * cos x = u_x` when `cos x ≠ 0` and
`u_x ≠ 0`. -/
theorem div_eq_sec_iff_ode {u_x u' x : ℝ} (hx : Real.cos x ≠ 0) (hu : u_x ≠ 0) :
    u' / u_x = sec x ↔ u' * Real.cos x = u_x := by
  rw [sec_eq_one_div, div_eq_div_iff hu hx, one_mul]

/-- Algebraic equivalence `u' = u_x * sec x ↔ u' * cos x = u_x` when `cos x ≠ 0`. -/
theorem mul_sec_eq_iff_mul_cos_eq {u_x u' x : ℝ} (hx : Real.cos x ≠ 0) :
    u' = u_x * sec x ↔ u' * Real.cos x = u_x := by
  constructor
  · intro h
    rw [h, mul_assoc, sec_mul_cos hx, mul_one]
  · intro h
    calc u' = (u' * Real.cos x) * sec x := by rw [mul_assoc, cos_mul_sec hx, mul_one]
      _ = u_x * sec x := by rw [h]

/-- Equivalence between `d/dx log |u x| = sec x` and `u'(x) / u(x) = sec x` when `u x ≠ 0`. -/
theorem logDeriv_eq_sec_iff_div {u : ℝ → ℝ} {u' x : ℝ} (hu : HasDerivAt u u' x)
    (hux : u x ≠ 0) :
    HasDerivAt (fun y => Real.log |u y|) (sec x) x ↔ u' / u x = sec x := by
  have hlog := hasDerivAt_log_abs hu hux
  constructor
  · intro hsec
    exact hlog.unique hsec
  · intro heq
    rwa [← heq]

/-- Equivalence between the logarithmic derivative ansatz `d/dx log |u x| = sec x` and the
ordinary differential equation `u'(x) * cos x = u(x)` whenever `cos x ≠ 0` and `u x ≠ 0`. -/
theorem logDeriv_eq_sec_iff_ode {u : ℝ → ℝ} {u' x : ℝ} (hu : HasDerivAt u u' x)
    (hx : Real.cos x ≠ 0) (hux : u x ≠ 0) :
    HasDerivAt (fun y => Real.log |u y|) (sec x) x ↔ u' * Real.cos x = u x :=
  (logDeriv_eq_sec_iff_div hu hux).trans (div_eq_sec_iff_ode hx hux)

/-! ### Auxiliary function `h(x) = u(x) * cos x` and the quotient derivative -/

/-- Product-rule derivative of `h(y) = u(y) * cos y`:
`h'(x) = -u(x) * sin x + u'(x) * cos x`. -/
theorem auxiliary_h_deriv_raw {u : ℝ → ℝ} {u' x : ℝ} (hu : HasDerivAt u u' x) :
    HasDerivAt (fun y => u y * Real.cos y) (-u x * Real.sin x + u' * Real.cos x) x := by
  have h := hu.mul (Real.hasDerivAt_cos x)
  convert h using 1
  ring

/-- Along a solution of `u'(x) * cos x = u(x)`, the auxiliary function `h(y) = u(y) * cos y`
satisfies `h'(x) = h(x) * ((1 - sin x) / cos x)`. -/
theorem auxiliary_h_deriv {u : ℝ → ℝ} {u' x : ℝ} (hu : HasDerivAt u u' x)
    (hx : Real.cos x ≠ 0) (hode : u' * Real.cos x = u x) :
    HasDerivAt (fun y => u y * Real.cos y)
      ((u x * Real.cos x) * ((1 - Real.sin x) / Real.cos x)) x := by
  have h := auxiliary_h_deriv_raw hu
  convert h using 1
  rw [hode]
  field_simp [hx]
  ring

/-- Rewriting `auxiliary_h_deriv` via `(1 - sin x) / cos x = cos x / (1 + sin x)` gives
`h'(x) = h(x) * (cos x / (1 + sin x))`. -/
theorem auxiliary_h_deriv_cos_div {u : ℝ → ℝ} {u' x : ℝ} (hu : HasDerivAt u u' x)
    (hx : Real.cos x ≠ 0) (hode : u' * Real.cos x = u x) :
    HasDerivAt (fun y => u y * Real.cos y)
      ((u x * Real.cos x) * (Real.cos x / (1 + Real.sin x))) x := by
  rw [← one_sub_sin_div_cos_eq hx]
  exact auxiliary_h_deriv hu hx hode

/-- Quotient form of the ODE `u'(x) * cos x = u(x)`: the derivative of
`u(y) * cos y / (1 + sin y)` vanishes at any point where `cos x ≠ 0`. -/
theorem ode_quotient_hasDerivAt_zero {u : ℝ → ℝ} {u' x : ℝ} (hu : HasDerivAt u u' x)
    (hx : Real.cos x ≠ 0) (hode : u' * Real.cos x = u x) :
    HasDerivAt (fun y => u y * Real.cos y / (1 + Real.sin y)) 0 x := by
  have hnum := auxiliary_h_deriv_cos_div hu hx hode
  have hden : HasDerivAt (fun y => 1 + Real.sin y) (Real.cos x) x := by
    simpa using (Real.hasDerivAt_sin x).const_add 1
  have hp : 1 + Real.sin x ≠ 0 := one_add_sin_ne_zero_of_cos_ne_zero hx
  have hq := hnum.div hden hp
  convert hq using 1
  field_simp [hp]
  ring

/-- Logarithmic form of the auxiliary ODE: when `u(x) ≠ 0` and `cos x ≠ 0`,
`log |u(y) * cos y| - log (1 + sin y)` has derivative `0` at `x`. -/
theorem ode_log_quotient_hasDerivAt_zero {u : ℝ → ℝ} {u' x : ℝ} (hu : HasDerivAt u u' x)
    (hx : Real.cos x ≠ 0) (hux : u x ≠ 0) (hode : u' * Real.cos x = u x) :
    HasDerivAt (fun y => Real.log |u y * Real.cos y| - Real.log (1 + Real.sin y)) 0 x := by
  have hnum := hasDerivAt_log_abs (auxiliary_h_deriv_cos_div hu hx hode) (mul_ne_zero hux hx)
  have hp : 1 + Real.sin x ≠ 0 := one_add_sin_ne_zero_of_cos_ne_zero hx
  have hden : HasDerivAt (fun y => Real.log (1 + Real.sin y)) (Real.cos x / (1 + Real.sin x)) x :=
    ((Real.hasDerivAt_sin x).const_add 1).log hp
  have hsub := hnum.sub hden
  convert hsub using 1
  field_simp [mul_ne_zero hux hx, hp]
  ring

/-- Identity connecting `log |u(x) * cos x| - log (1 + sin x)` to
`log |u(x)| - log |sec x + tan x|` whenever `cos x ≠ 0` and `u x ≠ 0`. -/
theorem log_abs_h_sub_log_one_add_sin_eq {u_x x : ℝ} (hx : Real.cos x ≠ 0) (hux : u_x ≠ 0) :
    Real.log |u_x * Real.cos x| - Real.log (1 + Real.sin x) =
      Real.log |u_x| - Real.log |sec x + Real.tan x| := by
  have hp : 1 + Real.sin x ≠ 0 := one_add_sin_ne_zero_of_cos_ne_zero hx
  rw [Real.log_abs, Real.log_abs, Real.log_abs, Real.log_mul hux hx,
    sec_add_tan_eq_div, Real.log_div hp hx]
  ring

/-! ### General solution on an interval and Gregory's ansatz -/

/-- A function with derivative `0` at every point of a convex set `I ⊆ ℝ` is constant on `I`. -/
theorem exists_const_of_convex_hasDerivAt_zero {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : ∀ x ∈ I, HasDerivAt f 0 x) :
    ∃ C : ℝ, ∀ x ∈ I, f x = C := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun _ h => by simp at h⟩
  · refine ⟨f x₀, fun x hx => ?_⟩
    have hsub : Set.uIcc x₀ x ⊆ I := hI.ordConnected.uIcc_subset hx₀ hx
    have hderiv : ∀ y ∈ Set.uIcc x₀ x, HasDerivAt f 0 y := fun y hy => hf y (hsub hy)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hint
    linarith

/-- General solution on a convex set `I ⊆ ℝ` avoiding zeros of `cos`: any solution of
`u'(x) * cos x = u(x)` on `I` has the form `u(x) = C * (sec x + tan x)`. -/
theorem ode_general_solution_of_mul_cos_eq {I : Set ℝ} (hI : Convex ℝ I) {u u' : ℝ → ℝ}
    (hcos : ∀ x ∈ I, Real.cos x ≠ 0) (hu : ∀ x ∈ I, HasDerivAt u (u' x) x)
    (hode : ∀ x ∈ I, u' x * Real.cos x = u x) :
    ∃ C : ℝ, ∀ x ∈ I, u x = C * (sec x + Real.tan x) := by
  have hzero : ∀ x ∈ I, HasDerivAt (fun y => u y * Real.cos y / (1 + Real.sin y)) 0 x :=
    fun x hx => ode_quotient_hasDerivAt_zero (hu x hx) (hcos x hx) (hode x hx)
  obtain ⟨C, hC⟩ := exists_const_of_convex_hasDerivAt_zero hI hzero
  refine ⟨C, fun x hx => ?_⟩
  have hcx : Real.cos x ≠ 0 := hcos x hx
  have hp : 1 + Real.sin x ≠ 0 := one_add_sin_ne_zero_of_cos_ne_zero hcx
  have hCx : u x * Real.cos x / (1 + Real.sin x) = C := hC x hx
  rw [sec_add_tan_eq_div]
  field_simp [hcx, hp] at hCx ⊢
  linarith

/-- General solution on a convex set `I ⊆ ℝ` avoiding zeros of `cos`: if
`u'(x) = u(x) * sec x` on `I`, then `u(x) = C * (sec x + tan x)` for some constant `C : ℝ`. -/
theorem ode_general_solution_on_interval {I : Set ℝ} (hI : Convex ℝ I) {u : ℝ → ℝ}
    (hcos : ∀ x ∈ I, Real.cos x ≠ 0) (hu : ∀ x ∈ I, HasDerivAt u (u x * sec x) x) :
    ∃ C : ℝ, ∀ x ∈ I, u x = C * (sec x + Real.tan x) :=
  ode_general_solution_of_mul_cos_eq hI hcos hu fun x hx => by
    rw [mul_assoc, sec_mul_cos (hcos x hx), mul_one]

/-- Specialization of `ode_general_solution_on_interval` to an open interval `Set.Ioo a b`. -/
theorem ode_general_solution_on_Ioo {a b : ℝ} {u : ℝ → ℝ}
    (hcos : ∀ x ∈ Set.Ioo a b, Real.cos x ≠ 0)
    (hu : ∀ x ∈ Set.Ioo a b, HasDerivAt u (u x * sec x) x) :
    ∃ C : ℝ, ∀ x ∈ Set.Ioo a b, u x = C * (sec x + Real.tan x) :=
  ode_general_solution_on_interval (convex_Ioo a b) hcos hu

/-- ODE form of the derivative of Gregory's ansatz `sec x + tan x`:
`(sec x + tan x)' = (sec x + tan x) * sec x`. -/
theorem hasDerivAt_sec_add_tan_ode {x : ℝ} (hx : Real.cos x ≠ 0) :
    HasDerivAt (fun y => sec y + Real.tan y) ((sec x + Real.tan x) * sec x) x := by
  have h := (hasDerivAt_sec hx).add (Real.hasDerivAt_tan hx)
  convert h using 1
  rw [sec_eq_one_div]
  ring

/-- Every constant multiple `C * (sec x + tan x)` satisfies `u'(x) = u(x) * sec x` at every
point where `cos x ≠ 0`. -/
theorem const_mul_sec_add_tan_hasDerivAt (C : ℝ) {x : ℝ} (hx : Real.cos x ≠ 0) :
    HasDerivAt (fun y => C * (sec y + Real.tan y))
      ((C * (sec x + Real.tan x)) * sec x) x := by
  simpa [mul_assoc] using (hasDerivAt_sec_add_tan_ode hx).const_mul C

/-- Necessary and sufficient characterization of solutions to `u'(x) = u(x) * sec x` on an open
convex set `I ⊆ ℝ` on which `cos` does not vanish. -/
theorem ode_solution_iff_of_isOpen {I : Set ℝ} (hopen : IsOpen I) (hI : Convex ℝ I)
    {u : ℝ → ℝ} (hcos : ∀ x ∈ I, Real.cos x ≠ 0) :
    (∀ x ∈ I, HasDerivAt u (u x * sec x) x) ↔
      ∃ C : ℝ, ∀ x ∈ I, u x = C * (sec x + Real.tan x) := by
  constructor
  · exact ode_general_solution_on_interval hI hcos
  · rintro ⟨C, hC⟩ x hx
    have hderiv := const_mul_sec_add_tan_hasDerivAt C (hcos x hx)
    have hev : u =ᶠ[𝓝 x] fun y => C * (sec y + Real.tan y) :=
      Filter.Eventually.mono (hopen.mem_nhds hx) fun y hy => hC y hy
    rw [hC x hx]
    exact hderiv.congr_of_eventuallyEq hev

/-- Re-derivation via the ODE equivalence `logDeriv_eq_sec_iff_ode`: the derivative of
`log |sec x + tan x|` is `sec x` wherever `cos x ≠ 0`. -/
theorem hasDerivAt_log_abs_sec_add_tan_of_ode {x : ℝ} (hx : Real.cos x ≠ 0) :
    HasDerivAt (fun y => Real.log |sec y + Real.tan y|) (sec x) x :=
  (logDeriv_eq_sec_iff_ode (hasDerivAt_sec_add_tan_ode hx) hx (sec_add_tan_ne_zero hx)).mpr (by
    rw [mul_assoc, sec_mul_cos hx, mul_one])

/-- Gregory's ansatz `u(x) = sec x + tan x` satisfies `u'(x) * cos x = u(x)` and
`d/dx log |sec x + tan x| = sec x` whenever `cos x ≠ 0`. -/
theorem gregory_ansatz_solves_ode {x : ℝ} (hx : Real.cos x ≠ 0) :
    HasDerivAt (fun y => sec y + Real.tan y) ((sec x + Real.tan x) * sec x) x ∧
      ((sec x + Real.tan x) * sec x) * Real.cos x = sec x + Real.tan x ∧
      HasDerivAt (fun y => Real.log |sec y + Real.tan y|) (sec x) x :=
  ⟨hasDerivAt_sec_add_tan_ode hx,
    by rw [mul_assoc, sec_mul_cos hx, mul_one],
    hasDerivAt_log_abs_sec_add_tan_of_ode hx⟩

/-! ### Algebraic identity `(one)` and direct integration -/

/-- First step of identity `(one)`: `sec x = sin x / cos x + (1 - sin x) / cos x`. -/
theorem sec_eq_sin_div_cos_add_one_sub_sin_div_cos (x : ℝ) :
    sec x = Real.sin x / Real.cos x + (1 - Real.sin x) / Real.cos x := by
  rw [sec_eq_one_div, ← add_div]
  congr 1
  ring

/-- Algebraic identity `(one)` from Section 3:
`sec x = sin x / cos x + (1 - sin x) / cos x = sin x / cos x + cos x / (1 + sin x)`. -/
theorem identity_one {x : ℝ} (hx : Real.cos x ≠ 0) :
    sec x = Real.sin x / Real.cos x + (1 - Real.sin x) / Real.cos x ∧
      Real.sin x / Real.cos x + (1 - Real.sin x) / Real.cos x =
        Real.sin x / Real.cos x + Real.cos x / (1 + Real.sin x) :=
  ⟨sec_eq_sin_div_cos_add_one_sub_sin_div_cos x, by rw [one_sub_sin_div_cos_eq hx]⟩

/-- Direct form of identity `(one)`: `sec x = sin x / cos x + cos x / (1 + sin x)`. -/
theorem sec_eq_sin_div_cos_add_cos_div_one_add_sin {x : ℝ} (hx : Real.cos x ≠ 0) :
    sec x = Real.sin x / Real.cos x + Real.cos x / (1 + Real.sin x) :=
  (identity_one hx).1.trans (identity_one hx).2

/-- Derivative `d/dx (-log |cos x|) = sin x / cos x` when `cos x ≠ 0`. -/
theorem hasDerivAt_neg_log_abs_cos {x : ℝ} (hx : Real.cos x ≠ 0) :
    HasDerivAt (fun y => -Real.log |Real.cos y|) (Real.sin x / Real.cos x) x := by
  have h := (hasDerivAt_log_abs (Real.hasDerivAt_cos x) hx).neg
  convert h using 1
  ring

/-- Derivative `d/dx log (1 + sin x) = cos x / (1 + sin x)` when `cos x ≠ 0`. -/
theorem hasDerivAt_log_one_add_sin {x : ℝ} (hx : Real.cos x ≠ 0) :
    HasDerivAt (fun y => Real.log (1 + Real.sin y)) (Real.cos x / (1 + Real.sin x)) x := by
  have hden : HasDerivAt (fun y => 1 + Real.sin y) (Real.cos x) x := by
    simpa using (Real.hasDerivAt_sin x).const_add 1
  exact hden.log (one_add_sin_ne_zero_of_cos_ne_zero hx)

/-- Interval integrability of `sin x / cos x` when `cos` does not vanish on `[[a, b]]`. -/
theorem intervalIntegrable_sin_div_cos {a b : ℝ} (h : ∀ x ∈ Set.uIcc a b, Real.cos x ≠ 0) :
    IntervalIntegrable (fun x => Real.sin x / Real.cos x) volume a b :=
  (Real.continuous_sin.continuousOn.div Real.continuous_cos.continuousOn h).intervalIntegrable

/-- Interval integrability of `cos x / (1 + sin x)` when `cos` does not vanish on `[[a, b]]`. -/
theorem intervalIntegrable_cos_div_one_add_sin {a b : ℝ}
    (h : ∀ x ∈ Set.uIcc a b, Real.cos x ≠ 0) :
    IntervalIntegrable (fun x => Real.cos x / (1 + Real.sin x)) volume a b :=
  (Real.continuous_cos.continuousOn.div
    (continuous_const.add Real.continuous_sin).continuousOn
    fun x hx => one_add_sin_ne_zero_of_cos_ne_zero (h x hx)).intervalIntegrable

/-- Evaluation of `∫ x in a..b, sin x / cos x` via `-log |cos x|`. -/
theorem integral_sin_div_cos {a b : ℝ} (h : ∀ x ∈ Set.uIcc a b, Real.cos x ≠ 0) :
    ∫ x in a..b, Real.sin x / Real.cos x = -Real.log |Real.cos b| + Real.log |Real.cos a| := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y => -Real.log |Real.cos y|) (Real.sin x / Real.cos x) x :=
    fun x hx => hasDerivAt_neg_log_abs_cos (h x hx)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_sin_div_cos h)]
  ring

/-- Evaluation of `∫ x in a..b, cos x / (1 + sin x)` via `log (1 + sin x)`. -/
theorem integral_cos_div_one_add_sin {a b : ℝ} (h : ∀ x ∈ Set.uIcc a b, Real.cos x ≠ 0) :
    ∫ x in a..b, Real.cos x / (1 + Real.sin x) =
      Real.log (1 + Real.sin b) - Real.log (1 + Real.sin a) := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y => Real.log (1 + Real.sin y)) (Real.cos x / (1 + Real.sin x)) x :=
    fun x hx => hasDerivAt_log_one_add_sin (h x hx)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_cos_div_one_add_sin h)

/-- Logarithm identity `-log |cos x| + log (1 + sin x) = log |sec x + tan x|` for `cos x ≠ 0`. -/
theorem neg_log_abs_cos_add_log_one_add_sin {x : ℝ} (hx : Real.cos x ≠ 0) :
    -Real.log |Real.cos x| + Real.log (1 + Real.sin x) = Real.log |sec x + Real.tan x| := by
  have hp : 1 + Real.sin x ≠ 0 := one_add_sin_ne_zero_of_cos_ne_zero hx
  rw [Real.log_abs, Real.log_abs, sec_add_tan_eq_div, Real.log_div hp hx]
  ring

/-- Direct integration of `sec` via identity `(one)`, yielding both the split integral and the
Gregory antiderivative `log |sec x + tan x|`. -/
theorem integral_sec_via_identity_one {a b : ℝ} (h : ∀ x ∈ Set.uIcc a b, Real.cos x ≠ 0) :
    (∫ x in a..b, sec x =
      (∫ x in a..b, Real.sin x / Real.cos x) +
        (∫ x in a..b, Real.cos x / (1 + Real.sin x))) ∧
    ((∫ x in a..b, Real.sin x / Real.cos x) +
        (∫ x in a..b, Real.cos x / (1 + Real.sin x)) =
      (-Real.log |Real.cos b| + Real.log |Real.cos a|) +
        (Real.log (1 + Real.sin b) - Real.log (1 + Real.sin a))) ∧
    ((-Real.log |Real.cos b| + Real.log |Real.cos a|) +
        (Real.log (1 + Real.sin b) - Real.log (1 + Real.sin a)) =
      Real.log |sec b + Real.tan b| - Real.log |sec a + Real.tan a|) := by
  have hsplit : ∫ x in a..b, sec x =
      (∫ x in a..b, Real.sin x / Real.cos x) +
        (∫ x in a..b, Real.cos x / (1 + Real.sin x)) := by
    have hcongr : ∫ x in a..b, sec x =
        ∫ x in a..b, (Real.sin x / Real.cos x + Real.cos x / (1 + Real.sin x)) :=
      intervalIntegral.integral_congr fun x hx =>
        sec_eq_sin_div_cos_add_cos_div_one_add_sin (h x hx)
    rw [hcongr, intervalIntegral.integral_add (intervalIntegrable_sin_div_cos h)
      (intervalIntegrable_cos_div_one_add_sin h)]
  have ha : Real.cos a ≠ 0 := h a Set.left_mem_uIcc
  have hb : Real.cos b ≠ 0 := h b Set.right_mem_uIcc
  refine ⟨hsplit, ?_, ?_⟩
  · rw [integral_sin_div_cos h, integral_cos_div_one_add_sin h]
  · rw [← neg_log_abs_cos_add_log_one_add_sin ha, ← neg_log_abs_cos_add_log_one_add_sin hb]
    ring

/-- Re-derivation via identity `(one)`: definite integral `∫ x in a..b, sec x` equals
`log |sec b + tan b| - log |sec a + tan a|` when `cos` does not vanish on `[[a, b]]`. -/
theorem integral_sec_eq_log_abs_of_identity_one {a b : ℝ}
    (h : ∀ x ∈ Set.uIcc a b, Real.cos x ≠ 0) :
    ∫ x in a..b, sec x = Real.log |sec b + Real.tan b| - Real.log |sec a + Real.tan a| := by
  obtain ⟨h1, h2, h3⟩ := integral_sec_via_identity_one h
  exact h1.trans (h2.trans h3)

/-- Definite integral from `0` to `α ∈ (-π / 2, π / 2)` recovers
`∫ x in 0..α, sec x = log (sec α + tan α)`. -/
theorem integral_sec_zero_eq_log_of_mem_Ioo {α : ℝ}
    (hα : α ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    ∫ x in (0 : ℝ)..α, sec x = Real.log (sec α + Real.tan α) := by
  have hcos : ∀ x ∈ Set.uIcc (0 : ℝ) α, Real.cos x ≠ 0 := by
    intro x hx
    have hmem : x ∈ Set.Ioo (-(π / 2)) (π / 2) :=
      (convex_Ioo (-(π / 2)) (π / 2)).ordConnected.uIcc_subset
        (by constructor <;> linarith [Real.pi_pos]) hα hx
    exact (Real.cos_pos_of_mem_Ioo hmem).ne'
  rw [integral_sec_eq_log_abs_of_identity_one hcos, sec_zero, Real.tan_zero, add_zero, abs_one,
    Real.log_one, sub_zero, abs_of_pos (sec_add_tan_pos_of_mem_Ioo hα)]

/-! ### Second Gregory buildup and algebraic identity `(two)` -/

/-- Reciprocal relation `cos x / (1 + sin x) = (sec x + tan x)⁻¹`. -/
theorem cos_div_one_add_sin_eq_inv_sec_add_tan (x : ℝ) :
    Real.cos x / (1 + Real.sin x) = (sec x + Real.tan x)⁻¹ := by
  rw [sec_add_tan_eq_div, inv_div]

/-- Difference identity `sec x - tan x = (sec x + tan x)⁻¹` whenever `cos x ≠ 0`. -/
theorem sec_sub_tan_eq_inv_sec_add_tan {x : ℝ} (hx : Real.cos x ≠ 0) :
    sec x - Real.tan x = (sec x + Real.tan x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (sec_add_tan_mul_sec_sub_tan hx)

/-- Second algebraic buildup from identity `(one)` to Gregory's multiplying factor:
`sec x = tan x + (sec x + tan x)⁻¹ = (tan x * (sec x + tan x) + (sec x ^ 2 - tan x ^ 2)) /
(sec x + tan x) = ((sec x + tan x) * sec x) / (sec x + tan x)`. -/
theorem identity_one_to_gregory {x : ℝ} (hx : Real.cos x ≠ 0) :
    sec x = Real.tan x + (sec x + Real.tan x)⁻¹ ∧
      Real.tan x + (sec x + Real.tan x)⁻¹ =
        (Real.tan x * (sec x + Real.tan x) + (sec x ^ 2 - Real.tan x ^ 2)) /
          (sec x + Real.tan x) ∧
      (Real.tan x * (sec x + Real.tan x) + (sec x ^ 2 - Real.tan x ^ 2)) /
          (sec x + Real.tan x) =
        ((sec x + Real.tan x) * sec x) / (sec x + Real.tan x) := by
  have hne : sec x + Real.tan x ≠ 0 := sec_add_tan_ne_zero hx
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs =>
      rw [sec_eq_sin_div_cos_add_cos_div_one_add_sin hx, ← Real.tan_eq_sin_div_cos,
        cos_div_one_add_sin_eq_inv_sec_add_tan]
  · rw [sec_sq_sub_tan_sq hx, add_div, mul_div_cancel_right₀ _ hne, one_div]
  · congr 1
    ring

/-- Algebraic identity `(two)` from Section 3:
`sec x = tan x + sec x - tan x = tan x + (sec x + tan x)⁻¹ =
sin x / cos x + cos x / (1 + sin x)`. -/
theorem identity_two {x : ℝ} (hx : Real.cos x ≠ 0) :
    sec x = Real.tan x + sec x - Real.tan x ∧
      Real.tan x + sec x - Real.tan x = Real.tan x + (sec x + Real.tan x)⁻¹ ∧
      Real.tan x + (sec x + Real.tan x)⁻¹ =
        Real.sin x / Real.cos x + Real.cos x / (1 + Real.sin x) := by
  refine ⟨by ring, ?_, ?_⟩
  · rw [add_sub_assoc, sec_sub_tan_eq_inv_sec_add_tan hx]
  · rw [← cos_div_one_add_sin_eq_inv_sec_add_tan, Real.tan_eq_sin_div_cos]

end Papers.arxiv_2204_11187
