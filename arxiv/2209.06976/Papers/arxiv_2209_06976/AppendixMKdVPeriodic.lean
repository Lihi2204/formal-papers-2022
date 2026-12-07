module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Nonlocal
   Superposed Solutions II: Coupled Nonlinear Equations", arXiv:2209.06976 (v1),
   https://arxiv.org/abs/2209.06976. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06976.Defs
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.QuarterPeriod

import Papers.arxiv_2209_06976.EllipticCalculus
import Papers.arxiv_2209_06976.HyperbolicCalculus
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic and Hyperbolic Uncoupled Nonlocal mKdV Solutions (Appendix B, Solutions I–X)

This module formalizes the proportionality reduction (`(4.3)`–`(4.4)`), shared traveling-wave
calculus helpers, and Solutions I–X (Eqs. `(4.5)`–`(4.25)`) of Appendix B ("Solutions of a
Coupled Nonlocal mKdV Model When `v(x,t) ∝ u(x,t)`") of Khare–Saxena (`arXiv:2209.06976v1`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_06976.appendixB_proportional_lift`,
  `Papers.arxiv_2209_06976.appendixB_proportional_lift_traveling_wave`:
  proportionality reductions lifting `IsUncoupledNonlocalMKdV` to `IsCoupledNonlocalMKdV`.
* `Papers.arxiv_2209_06976.isUncoupledNonlocalMKdV_of_traveling_wave`,
  `Papers.arxiv_2209_06976.isUncoupledNonlocalMKdV_of_linComb_traveling_wave`,
  `Papers.arxiv_2209_06976.isUncoupledNonlocalMKdV_of_scaled_traveling_wave`,
  `Papers.arxiv_2209_06976.jacobiShiftParam_legendreK_div_two`:
  traveling-wave ODE reductions and shift parameter formula for `AppendixMKdVSuperposed`.
* `Papers.arxiv_2209_06976.appendixBSolutionI_isUncoupledNonlocalMKdV` through
  `Papers.arxiv_2209_06976.appendixBSolutionX_isUncoupledNonlocalMKdV`, with coupled
  proportional lifts `appendixBSolutionI_isCoupledNonlocalMKdV` through
  `appendixBSolutionX_isCoupledNonlocalMKdV`, hyperbolic limits (`k → 1⁻`)
  `appendixBSolutions_I_II_III_tendsto_IV` and `appendixBSolutionV_tendsto_VI`, quarter-period
  rewrite `appendixBSolutionX_quarterPeriod`, and explicit parameter non-vacuity witnesses.

## Source correspondence

* `main.tex` (v1), Appendix B (with `m = k²`):
  - Eqs. `(4.3)`–`(4.4)`: `appendixB_proportional_lift`.
  - Eqs. `(4.5)`–`(4.25)`: Solutions I–X.

## Formalization Notes

* Eqs. `(4.8)` and `(4.12)` print `g > 1` instead of `g > 0`, and Eqs. `(4.12)` and `(4.25)`
  print `v` for the wave speed `c`.
* Eq. `(4.24)` includes an extraneous `e^{i ω t}` factor for a real mKdV field.
-/

public section

namespace Papers.arxiv_2209_06976

open Real TauCeti.Real Filter
open scoped Topology

/-! ### Proportionality lift and shared traveling-wave calculus lemmas -/

/-- Proportionality reduction (Appendix B, Eqs. `(4.3)`–`(4.4)`): when `v(x,t) = α u(x,t)` and
`g₁₁ + α² g₁₂ = g₂₁ + α² g₂₂`, any smooth solution `u` of `IsUncoupledNonlocalMKdV` lifts to a
solution `(u, α u)` of `IsCoupledNonlocalMKdV`. -/
theorem appendixB_proportional_lift {g₁₁ g₁₂ g₂₁ g₂₂ α : ℝ} {u : ℝ → ℝ → ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂)
    (hu_t : ∀ x : ℝ, Differentiable ℝ (u x))
    (hu_x : ∀ t : ℝ, Differentiable ℝ (fun ξ ↦ u ξ t))
    (hu_xx : ∀ t : ℝ, Differentiable ℝ (deriv (fun ξ ↦ u ξ t)))
    (hu_xxx : ∀ t : ℝ, Differentiable ℝ (deriv (deriv (fun ξ ↦ u ξ t))))
    (hunc : IsUncoupledNonlocalMKdV (g₁₁ + α ^ 2 * g₁₂) u) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂ u (fun x t ↦ α * u x t) :=
  isCoupledNonlocalMKdV_proportional hcompat hu_t hu_x hu_xx hu_xxx hunc

private lemma deriv_const_fn (c : ℝ) : deriv (fun _ : ℝ ↦ c) = fun _ ↦ (0 : ℝ) :=
  funext fun x ↦ deriv_const x c

/-- Traveling-wave differentiability helper: if `F` is three-times differentiable on `ℝ`, then
`u(x,t) = F(β (x - c t))` satisfies the time and spatial differentiability hypotheses of
`appendixB_proportional_lift`. -/
theorem appendixB_proportional_lift_traveling_wave {g₁₁ g₁₂ g₂₁ g₂₂ α β c : ℝ} {F : ℝ → ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂)
    (hF0 : Differentiable ℝ F) (hF1 : Differentiable ℝ (deriv F))
    (hF2 : Differentiable ℝ (deriv (deriv F)))
    (hunc : IsUncoupledNonlocalMKdV (g₁₁ + α ^ 2 * g₁₂)
      (fun x t ↦ F (β * (x - c * t)))) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ F (β * (x - c * t))) (fun x t ↦ α * F (β * (x - c * t))) := by
  have hdx : ∀ t : ℝ, deriv (fun ξ ↦ F (β * (ξ - c * t))) =
      fun ξ ↦ β * deriv F (β * (ξ - c * t)) := fun t ↦ funext fun ξ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ β * (y - c * t)) (β * 1) ξ :=
      ((hasDerivAt_id ξ).sub_const (c * t)).const_mul β
    simpa [Function.comp_def, mul_comm] using ((hF0 _).hasDerivAt.comp ξ hlin).deriv
  have hdxx : ∀ t : ℝ, deriv (deriv (fun ξ ↦ F (β * (ξ - c * t)))) =
      fun ξ ↦ β ^ 2 * deriv (deriv F) (β * (ξ - c * t)) := fun t ↦ by
    rw [hdx t]; refine funext fun ξ ↦ ?_
    have hlin : HasDerivAt (fun y : ℝ ↦ β * (y - c * t)) (β * 1) ξ :=
      ((hasDerivAt_id ξ).sub_const (c * t)).const_mul β
    have hd := (((hF1 _).hasDerivAt.comp ξ hlin).const_mul β).deriv
    simpa [Function.comp_def, sq, mul_assoc, mul_left_comm, mul_comm] using hd
  refine appendixB_proportional_lift hcompat
    (fun x τ ↦ (hF0 _).comp τ (((differentiableAt_const x).sub
      (differentiableAt_id.const_mul c)).const_mul β))
    (fun t ξ ↦ (hF0 _).comp ξ ((differentiableAt_id.sub_const (c * t)).const_mul β))
    (fun t ↦ by
      rw [hdx t]
      exact fun ξ ↦ ((hF1 _).comp ξ
        ((differentiableAt_id.sub_const (c * t)).const_mul β)).const_mul β)
    (fun t ↦ by
      rw [hdxx t]
      exact fun ξ ↦ ((hF2 _).comp ξ
        ((differentiableAt_id.sub_const (c * t)).const_mul β)).const_mul (β ^ 2))
    hunc

/-- Traveling-wave parity reduction for `IsUncoupledNonlocalMKdV`: if `F` is three-times
differentiable, satisfies `F (-ξ) = ε * F ξ`, and solves the traveling-wave ODE, then
`F (β (x - c t))` solves `IsUncoupledNonlocalMKdV g`. -/
theorem isUncoupledNonlocalMKdV_of_traveling_wave {g β c ε : ℝ} {F : ℝ → ℝ}
    (hF0 : Differentiable ℝ F) (hF1 : Differentiable ℝ (deriv F))
    (hF2 : Differentiable ℝ (deriv (deriv F)))
    (hF_par : ∀ ξ : ℝ, F (-ξ) = ε * F ξ)
    (hode : ∀ ξ : ℝ,
      -c * deriv F ξ + β ^ 2 * deriv (deriv (deriv F)) ξ +
        6 * g * ε * F ξ ^ 2 * deriv F ξ = 0) :
    IsUncoupledNonlocalMKdV g (fun x t ↦ F (β * (x - c * t))) := by
  have h := isCoupledNonlocalMKdV_of_traveling_wave (g₁₁ := g) (g₁₂ := 0) (g₂₁ := 0) (g₂₂ := 0)
    (β := β) (c := c) (F := F) (H := fun _ ↦ (0 : ℝ)) (ε₁ := ε) (ε₂ := 1) hF0 hF1 hF2
    (differentiable_const (0 : ℝ)) (by rw [deriv_const_fn]; exact differentiable_const 0)
    (by rw [deriv_const_fn, deriv_const_fn]; exact differentiable_const 0)
    hF_par (fun _ ↦ by ring) (fun ξ ↦ ⟨by linarith [hode ξ], by simp [deriv_const]⟩)
  exact ⟨h.u_diff_t, h.u_diff_x, h.u_diff_xx, h.u_diff_xxx, fun x t ↦ by linarith [(h.pde x t).1]⟩

/-- Linear-combination traveling-wave ODE reduction for `IsUncoupledNonlocalMKdV`. -/
theorem isUncoupledNonlocalMKdV_of_linComb_traveling_wave
    {g a b β c ε : ℝ} {F₁ F₂ : ℝ → ℝ}
    (h1_0 : Differentiable ℝ F₁) (h1_1 : Differentiable ℝ (deriv F₁))
    (h1_2 : Differentiable ℝ (deriv (deriv F₁)))
    (h2_0 : Differentiable ℝ F₂) (h2_1 : Differentiable ℝ (deriv F₂))
    (h2_2 : Differentiable ℝ (deriv (deriv F₂)))
    (hpar₁ : ∀ ξ : ℝ, F₁ (-ξ) = ε * F₁ ξ) (hpar₂ : ∀ ξ : ℝ, F₂ (-ξ) = ε * F₂ ξ)
    (hode : ∀ ξ : ℝ,
      -c * (a * deriv F₁ ξ + b * deriv F₂ ξ) +
        β ^ 2 * (a * deriv (deriv (deriv F₁)) ξ + b * deriv (deriv (deriv F₂)) ξ) +
        6 * g * ε * (a * F₁ ξ + b * F₂ ξ) ^ 2 * (a * deriv F₁ ξ + b * deriv F₂ ξ) = 0) :
    IsUncoupledNonlocalMKdV g
      (fun x t ↦ a * F₁ (β * (x - c * t)) + b * F₂ (β * (x - c * t))) := by
  have hd : ∀ {G₁ G₂ : ℝ → ℝ}, Differentiable ℝ G₁ → Differentiable ℝ G₂ →
      deriv (fun y ↦ a * G₁ y + b * G₂ y) = fun y ↦ a * deriv G₁ y + b * deriv G₂ y :=
    fun hG₁ hG₂ ↦ funext fun y ↦ by
      rw [deriv_fun_add ((hG₁ y).const_mul a) ((hG₂ y).const_mul b),
        deriv_const_mul a (hG₁ y), deriv_const_mul b (hG₂ y)]
  have hd1 := hd h1_0 h2_0
  have hd2 : deriv (deriv (fun y ↦ a * F₁ y + b * F₂ y)) =
      fun y ↦ a * deriv (deriv F₁) y + b * deriv (deriv F₂) y := by rw [hd1]; exact hd h1_1 h2_1
  have hd3 : deriv (deriv (deriv (fun y ↦ a * F₁ y + b * F₂ y))) =
      fun y ↦ a * deriv (deriv (deriv F₁)) y + b * deriv (deriv (deriv F₂)) y := by
    rw [hd2]; exact hd h1_2 h2_2
  refine isUncoupledNonlocalMKdV_of_traveling_wave (F := fun y ↦ a * F₁ y + b * F₂ y) (ε := ε)
    (fun y ↦ ((h1_0 y).const_mul a).fun_add ((h2_0 y).const_mul b))
    (by rw [hd1]; exact fun y ↦ ((h1_1 y).const_mul a).fun_add ((h2_1 y).const_mul b))
    (by rw [hd2]; exact fun y ↦ ((h1_2 y).const_mul a).fun_add ((h2_2 y).const_mul b))
    (fun ξ ↦ by rw [hpar₁ ξ, hpar₂ ξ]; ring)
    (fun ξ ↦ by rw [congrFun hd1 ξ, congrFun hd3 ξ]; exact hode ξ)

/-- Scaled traveling-wave ODE reduction for `IsUncoupledNonlocalMKdV`. -/
theorem isUncoupledNonlocalMKdV_of_scaled_traveling_wave {g A β c ε : ℝ} {G : ℝ → ℝ}
    (hG0 : Differentiable ℝ G) (hG1 : Differentiable ℝ (deriv G))
    (hG2 : Differentiable ℝ (deriv (deriv G)))
    (hG_par : ∀ ξ : ℝ, G (-ξ) = ε * G ξ)
    (hode : ∀ ξ : ℝ,
      -c * (A * deriv G ξ) + β ^ 2 * (A * deriv (deriv (deriv G)) ξ) +
        6 * g * ε * (A * G ξ) ^ 2 * (A * deriv G ξ) = 0) :
    IsUncoupledNonlocalMKdV g (fun x t ↦ A * G (β * (x - c * t))) := by
  simpa using isUncoupledNonlocalMKdV_of_linComb_traveling_wave (a := A) (b := 0)
    (F₁ := G) (F₂ := fun _ ↦ (0 : ℝ)) (ε := ε) hG0 hG1 hG2
    (differentiable_const 0) (by rw [deriv_const_fn]; exact differentiable_const 0)
    (by rw [deriv_const_fn, deriv_const_fn]; exact differentiable_const 0) hG_par
    (fun _ ↦ by ring) (fun ξ ↦ by simpa [deriv_const_fn] using hode ξ)

private lemma differentiable_of_hasDerivAt' {F F' : ℝ → ℝ}
    (hF : ∀ ξ : ℝ, HasDerivAt F (F' ξ) ξ) : Differentiable ℝ F :=
  fun ξ ↦ (hF ξ).differentiableAt

private lemma deriv_eq_of_hasDerivAt' {F F' : ℝ → ℝ}
    (hF : ∀ ξ : ℝ, HasDerivAt F (F' ξ) ξ) : deriv F = F' :=
  funext fun ξ ↦ (hF ξ).deriv

private lemma jacobiSn_sq_eq' (k ξ : ℝ) : jacobiSn k ξ ^ 2 = 1 - jacobiCn k ξ ^ 2 := by
  linear_combination jacobiSn_sq_add_jacobiCn_sq k ξ

private lemma jacobiDn_sq_eq' {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    jacobiDn k ξ ^ 2 = 1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2 := by
  linear_combination jacobiDn_sq hk.le ξ - k ^ 2 * jacobiSn_sq_eq' k ξ

private lemma sinh_sq_eq' (ξ : ℝ) : sinh ξ ^ 2 = cosh ξ ^ 2 - 1 := by
  linarith [cosh_sq_sub_sinh_sq ξ]

private lemma hasDerivAt_inv_cosh (ξ : ℝ) :
    HasDerivAt (fun x ↦ 1 / cosh x) (-sinh ξ / cosh ξ ^ 2) ξ := by
  simp only [one_div]; convert (hasDerivAt_cosh ξ).inv (cosh_pos ξ).ne' using 1

private lemma hasDerivAt_inv_cosh' (ξ : ℝ) :
    HasDerivAt (fun x ↦ -sinh x / cosh x ^ 2) ((cosh ξ ^ 2 - 2) / cosh ξ ^ 3) ξ := by
  have hc : cosh ξ ≠ 0 := (cosh_pos ξ).ne'
  convert ((hasDerivAt_sinh ξ).neg).div ((hasDerivAt_cosh ξ).pow 2) (pow_ne_zero 2 hc) using 1
  simp only [Pi.neg_apply, Pi.pow_apply, Nat.add_one_sub_one, pow_one]
  field_simp [hc]; rw [sinh_sq_eq']; ring

private lemma hasDerivAt_inv_cosh'' (ξ : ℝ) :
    HasDerivAt (fun x ↦ (cosh x ^ 2 - 2) / cosh x ^ 3)
      (sinh ξ * (6 - cosh ξ ^ 2) / cosh ξ ^ 4) ξ := by
  have hc : cosh ξ ≠ 0 := (cosh_pos ξ).ne'
  have hnum : HasDerivAt (fun x ↦ cosh x ^ 2 - 2) (2 * cosh ξ * sinh ξ) ξ := by
    convert ((hasDerivAt_cosh ξ).pow 2).sub_const 2 using 1; ring
  convert hnum.div ((hasDerivAt_cosh ξ).pow 3) (pow_ne_zero 3 hc) using 1
  simp only [Pi.pow_apply]; field_simp [hc]; ring

/-- Half-quarter-period shift ratio `B(k, K(k)/2) = (1 - √(1 - k²)) / √(1 - k²)`. -/
theorem jacobiShiftParam_legendreK_div_two {k : ℝ} (hk1 : k ^ 2 < 1) :
    Real.jacobiShiftParam k (legendreK k / 2) = (1 - √(1 - k ^ 2)) / √(1 - k ^ 2) := by
  have hr_pos : 0 < √(1 - k ^ 2) := sqrt_pos.mpr (sub_pos.mpr hk1)
  have hr_sq : √(1 - k ^ 2) ^ 2 = 1 - k ^ 2 := sq_sqrt (sub_nonneg.mpr hk1.le)
  rw [Real.jacobiShiftParam_def, Real.jacobiSn_legendreK_div_two_sq hk1,
    Real.jacobiDn_legendreK_div_two hk1, sq_sqrt hr_pos.le]
  generalize hr_eq : √(1 - k ^ 2) = r at hr_pos hr_sq ⊢
  have h1r : 1 + r ≠ 0 := by positivity
  field_simp [h1r, hr_pos.ne']; linarith

private lemma hasDerivAt_tanh' (ξ : ℝ) :
    HasDerivAt (fun x ↦ 1 / cosh x ^ 2) (-2 * sinh ξ / cosh ξ ^ 3) ξ := by
  have hc : cosh ξ ≠ 0 := (cosh_pos ξ).ne'
  simp only [one_div]; convert ((hasDerivAt_cosh ξ).pow 2).inv (pow_ne_zero 2 hc) using 1
  simp only [Pi.pow_apply, Nat.add_one_sub_one, pow_one]; field_simp [hc]; ring

private lemma hasDerivAt_tanh'' (ξ : ℝ) :
    HasDerivAt (fun x ↦ -2 * sinh x / cosh x ^ 3) ((4 * cosh ξ ^ 2 - 6) / cosh ξ ^ 4) ξ := by
  have hc : cosh ξ ≠ 0 := (cosh_pos ξ).ne'
  convert ((hasDerivAt_sinh ξ).const_mul (-2)).div ((hasDerivAt_cosh ξ).pow 3)
    (pow_ne_zero 3 hc) using 1
  simp only [Pi.pow_apply]; field_simp [hc]; rw [sinh_sq_eq']; ring

private lemma scaled_differentiable3 {A : ℝ} {G : ℝ → ℝ}
    (hG0 : Differentiable ℝ G) (hG1 : Differentiable ℝ (deriv G))
    (hG2 : Differentiable ℝ (deriv (deriv G))) :
    Differentiable ℝ (fun ξ ↦ A * G ξ) ∧
      Differentiable ℝ (deriv (fun ξ ↦ A * G ξ)) ∧
      Differentiable ℝ (deriv (deriv (fun ξ ↦ A * G ξ))) := by
  have hd1 : deriv (fun ξ ↦ A * G ξ) = fun ξ ↦ A * deriv G ξ :=
    funext fun ξ ↦ deriv_const_mul A (hG0 ξ)
  have hd2 : deriv (deriv (fun ξ ↦ A * G ξ)) = fun ξ ↦ A * deriv (deriv G) ξ := by
    rw [hd1]; exact funext fun ξ ↦ deriv_const_mul A (hG1 ξ)
  refine ⟨hG0.const_mul A, ?_, ?_⟩
  · rw [hd1]; exact hG1.const_mul A
  · rw [hd2]; exact hG2.const_mul A

private lemma linComb_differentiable3 {a b : ℝ} {F₁ F₂ : ℝ → ℝ}
    (h1_0 : Differentiable ℝ F₁) (h1_1 : Differentiable ℝ (deriv F₁))
    (h1_2 : Differentiable ℝ (deriv (deriv F₁)))
    (h2_0 : Differentiable ℝ F₂) (h2_1 : Differentiable ℝ (deriv F₂))
    (h2_2 : Differentiable ℝ (deriv (deriv F₂))) :
    Differentiable ℝ (fun ξ ↦ a * F₁ ξ + b * F₂ ξ) ∧
      Differentiable ℝ (deriv (fun ξ ↦ a * F₁ ξ + b * F₂ ξ)) ∧
      Differentiable ℝ (deriv (deriv (fun ξ ↦ a * F₁ ξ + b * F₂ ξ))) := by
  have hd : ∀ {G₁ G₂ : ℝ → ℝ}, Differentiable ℝ G₁ → Differentiable ℝ G₂ →
      deriv (fun y ↦ a * G₁ y + b * G₂ y) = fun y ↦ a * deriv G₁ y + b * deriv G₂ y :=
    fun hG₁ hG₂ ↦ funext fun y ↦ by
      rw [deriv_fun_add ((hG₁ y).const_mul a) ((hG₂ y).const_mul b),
        deriv_const_mul a (hG₁ y), deriv_const_mul b (hG₂ y)]
  have hd1 := hd h1_0 h2_0
  have hd2 : deriv (deriv (fun y ↦ a * F₁ y + b * F₂ y)) =
      fun y ↦ a * deriv (deriv F₁) y + b * deriv (deriv F₂) y := by rw [hd1]; exact hd h1_1 h2_1
  refine ⟨fun y ↦ ((h1_0 y).const_mul a).fun_add ((h2_0 y).const_mul b), ?_, ?_⟩
  · rw [hd1]; exact fun y ↦ ((h1_1 y).const_mul a).fun_add ((h2_1 y).const_mul b)
  · rw [hd2]; exact fun y ↦ ((h1_2 y).const_mul a).fun_add ((h2_2 y).const_mul b)

/-! ### Solutions I–X (`(4.5)`–`(4.25)`) -/

/-- **Appendix B, Solution I** (Eqs. `(4.5)`–`(4.6)`):
`u(x,t) = A dn(β(x - c t), k)` solves `IsUncoupledNonlocalMKdV g u` when `g A² = β²`
and `c = (2 - k²) β²` (with `g > 0` for real `A ≠ 0`). -/
theorem appendixBSolutionI_isUncoupledNonlocalMKdV {k g A β c : ℝ}
    (hk : k ^ 2 < 1) (hgA : g * A ^ 2 = β ^ 2) (hc : c = (2 - k ^ 2) * β ^ 2) :
    IsUncoupledNonlocalMKdV g (fun x t ↦ A * jacobiDn k (β * (x - c * t))) := by
  refine isUncoupledNonlocalMKdV_of_scaled_traveling_wave (ε := 1)
    (differentiable_jacobiDn hk) (differentiable_deriv_jacobiDn hk)
    (differentiable_deriv2_jacobiDn hk) (fun ξ ↦ by simp [jacobiDn_neg]) fun ξ ↦ ?_
  rw [deriv3_jacobiDn hk ξ, (hasDerivAt_jacobiDn hk ξ).deriv, hc, ← hgA, mul_pow,
    jacobiDn_sq_eq' hk ξ]; ring

/-- Proportional lift of **Appendix B, Solution I** to `IsCoupledNonlocalMKdV`. -/
theorem appendixBSolutionI_isCoupledNonlocalMKdV {g₁₁ g₁₂ g₂₁ g₂₂ α k A β c : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂) (hk : k ^ 2 < 1)
    (hgA : (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = β ^ 2) (hc : c = (2 - k ^ 2) * β ^ 2) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ A * jacobiDn k (β * (x - c * t)))
      (fun x t ↦ α * (A * jacobiDn k (β * (x - c * t)))) := by
  obtain ⟨h0, h1, h2⟩ := scaled_differentiable3 (A := A) (differentiable_jacobiDn hk)
    (differentiable_deriv_jacobiDn hk) (differentiable_deriv2_jacobiDn hk)
  exact appendixB_proportional_lift_traveling_wave hcompat h0 h1 h2
    (appendixBSolutionI_isUncoupledNonlocalMKdV hk hgA hc)

/-- Non-vacuity witness for **Appendix B, Solution I** at `k = 1/2, g = 1, A = 1, β = 1`. -/
theorem appendixBSolutionI_exists :
    ∃ k g A β c : ℝ, 0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < g ∧ β ≠ 0 ∧ A ≠ 0 ∧
      IsUncoupledNonlocalMKdV g (fun x t ↦ A * jacobiDn k (β * (x - c * t))) :=
  ⟨1 / 2, 1, 1, 1, 7 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    appendixBSolutionI_isUncoupledNonlocalMKdV (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Appendix B, Solution II** (Eqs. `(4.7)`–`(4.8)`, with corrected domain `g > 0`):
`u(x,t) = A k cn(β(x - c t), k)` solves `IsUncoupledNonlocalMKdV g u` when `g A² = β²`
and `c = (2 k² - 1) β²`. -/
theorem appendixBSolutionII_isUncoupledNonlocalMKdV {k g A β c : ℝ}
    (hk : k ^ 2 < 1) (hgA : g * A ^ 2 = β ^ 2) (hc : c = (2 * k ^ 2 - 1) * β ^ 2) :
    IsUncoupledNonlocalMKdV g (fun x t ↦ A * k * jacobiCn k (β * (x - c * t))) := by
  rw [show (fun x t ↦ A * k * jacobiCn k (β * (x - c * t))) =
    fun x t ↦ (A * k) * jacobiCn k (β * (x - c * t)) by ext x t; ring]
  refine isUncoupledNonlocalMKdV_of_scaled_traveling_wave (ε := 1)
    (differentiable_jacobiCn hk) (differentiable_deriv_jacobiCn hk)
    (differentiable_deriv2_jacobiCn hk) (fun ξ ↦ by simp [jacobiCn_neg]) fun ξ ↦ ?_
  rw [deriv3_jacobiCn hk ξ, (hasDerivAt_jacobiCn hk ξ).deriv, hc, ← hgA]; ring

/-- Proportional lift of **Appendix B, Solution II** to `IsCoupledNonlocalMKdV`. -/
theorem appendixBSolutionII_isCoupledNonlocalMKdV {g₁₁ g₁₂ g₂₁ g₂₂ α k A β c : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂) (hk : k ^ 2 < 1)
    (hgA : (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = β ^ 2) (hc : c = (2 * k ^ 2 - 1) * β ^ 2) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ A * k * jacobiCn k (β * (x - c * t)))
      (fun x t ↦ α * (A * k * jacobiCn k (β * (x - c * t)))) := by
  obtain ⟨h0, h1, h2⟩ := scaled_differentiable3 (A := A * k) (differentiable_jacobiCn hk)
    (differentiable_deriv_jacobiCn hk) (differentiable_deriv2_jacobiCn hk)
  simpa only [mul_assoc] using appendixB_proportional_lift_traveling_wave hcompat h0 h1 h2
    (by simpa only [mul_assoc] using appendixBSolutionII_isUncoupledNonlocalMKdV hk hgA hc)

/-- Non-vacuity witness for **Appendix B, Solution II** at `k = 1/2, g = 1, A = 1, β = 1`. -/
theorem appendixBSolutionII_exists :
    ∃ k g A β c : ℝ, 0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < g ∧ β ≠ 0 ∧ A ≠ 0 ∧
      IsUncoupledNonlocalMKdV g (fun x t ↦ A * k * jacobiCn k (β * (x - c * t))) :=
  ⟨1 / 2, 1, 1, 1, -1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    appendixBSolutionII_isUncoupledNonlocalMKdV (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Appendix B, Solution III** (Eqs. `(4.9)`–`(4.10)`):
linear superposition `u(x,t) = A dn(β(x - c t), k) + B k cn(β(x - c t), k)` solves
`IsUncoupledNonlocalMKdV g u` when `4 g A² = β²`, `B = ±A`, and `c = (1 + k²) β² / 2`. -/
theorem appendixBSolutionIII_isUncoupledNonlocalMKdV {k g A B β c : ℝ}
    (hk : k ^ 2 < 1) (hgA : 4 * g * A ^ 2 = β ^ 2)
    (hB : B = A ∨ B = -A) (hc : c = (1 + k ^ 2) / 2 * β ^ 2) :
    IsUncoupledNonlocalMKdV g
      (fun x t ↦ A * jacobiDn k (β * (x - c * t)) + B * k * jacobiCn k (β * (x - c * t))) := by
  rw [show (fun x t ↦ A * jacobiDn k (β * (x - c * t)) + B * k * jacobiCn k (β * (x - c * t))) =
    fun x t ↦ A * jacobiDn k (β * (x - c * t)) + (B * k) * jacobiCn k (β * (x - c * t)) by
    ext x t; ring]
  refine isUncoupledNonlocalMKdV_of_linComb_traveling_wave (ε := 1)
    (differentiable_jacobiDn hk) (differentiable_deriv_jacobiDn hk)
    (differentiable_deriv2_jacobiDn hk) (differentiable_jacobiCn hk)
    (differentiable_deriv_jacobiCn hk) (differentiable_deriv2_jacobiCn hk)
    (fun ξ ↦ by simp [jacobiDn_neg]) (fun ξ ↦ by simp [jacobiCn_neg]) fun ξ ↦ ?_
  rw [(hasDerivAt_jacobiDn hk ξ).deriv, (hasDerivAt_jacobiCn hk ξ).deriv,
    deriv3_jacobiDn hk ξ, deriv3_jacobiCn hk ξ]
  rcases hB with rfl | rfl <;>
    (rw [hc, ← hgA]; ring_nf; rw [show jacobiDn k ξ ^ 3 = jacobiDn k ξ * jacobiDn k ξ ^ 2 by ring,
      jacobiDn_sq_eq' hk ξ]; ring)

/-- Proportional lift of **Appendix B, Solution III** to `IsCoupledNonlocalMKdV`. -/
theorem appendixBSolutionIII_isCoupledNonlocalMKdV {g₁₁ g₁₂ g₂₁ g₂₂ α k A B β c : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂) (hk : k ^ 2 < 1)
    (hgA : 4 * (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = β ^ 2) (hB : B = A ∨ B = -A)
    (hc : c = (1 + k ^ 2) / 2 * β ^ 2) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ A * jacobiDn k (β * (x - c * t)) + B * k * jacobiCn k (β * (x - c * t)))
      (fun x t ↦ α * (A * jacobiDn k (β * (x - c * t)) +
        B * k * jacobiCn k (β * (x - c * t)))) := by
  obtain ⟨h0, h1, h2⟩ := linComb_differentiable3 (a := A) (b := B * k)
    (differentiable_jacobiDn hk) (differentiable_deriv_jacobiDn hk)
    (differentiable_deriv2_jacobiDn hk) (differentiable_jacobiCn hk)
    (differentiable_deriv_jacobiCn hk) (differentiable_deriv2_jacobiCn hk)
  simpa only [mul_assoc] using appendixB_proportional_lift_traveling_wave hcompat h0 h1 h2
    (by simpa only [mul_assoc] using appendixBSolutionIII_isUncoupledNonlocalMKdV hk hgA hB hc)

/-- Non-vacuity witness for **Appendix B, Solution III** at
`k = 1/2, g = 1, A = 1, B = 1, β = 2`. -/
theorem appendixBSolutionIII_exists :
    ∃ k g A B β c : ℝ, 0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < g ∧ β ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧
      IsUncoupledNonlocalMKdV g
        (fun x t ↦ A * jacobiDn k (β * (x - c * t)) + B * k * jacobiCn k (β * (x - c * t))) :=
  ⟨1 / 2, 1, 1, 1, 2, 5 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, appendixBSolutionIII_isUncoupledNonlocalMKdV (by norm_num) (by norm_num)
      (Or.inl rfl) (by norm_num)⟩

private lemma inv_cosh_differentiable3 :
    Differentiable ℝ (fun ξ : ℝ ↦ 1 / cosh ξ) ∧
      Differentiable ℝ (deriv (fun ξ : ℝ ↦ 1 / cosh ξ)) ∧
      Differentiable ℝ (deriv (deriv (fun ξ : ℝ ↦ 1 / cosh ξ))) :=
  ⟨differentiable_of_hasDerivAt' hasDerivAt_inv_cosh,
    by rw [deriv_eq_of_hasDerivAt' hasDerivAt_inv_cosh]
       exact differentiable_of_hasDerivAt' hasDerivAt_inv_cosh',
    by rw [deriv_eq_of_hasDerivAt' hasDerivAt_inv_cosh,
         deriv_eq_of_hasDerivAt' hasDerivAt_inv_cosh']
       exact differentiable_of_hasDerivAt' hasDerivAt_inv_cosh''⟩

/-- **Appendix B, Solution IV** (Eqs. `(4.11)`–`(4.12)`, with corrected `g > 0` and `c = β²`):
hyperbolic pulse `u(x,t) = A sech(β(x - c t))` solves `IsUncoupledNonlocalMKdV g u` when
`g A² = β²` and `c = β²`. -/
theorem appendixBSolutionIV_isUncoupledNonlocalMKdV {g A β c : ℝ}
    (hgA : g * A ^ 2 = β ^ 2) (hc : c = β ^ 2) :
    IsUncoupledNonlocalMKdV g (fun x t ↦ A * (1 / cosh (β * (x - c * t)))) := by
  obtain ⟨h0, h1, h2⟩ := inv_cosh_differentiable3
  refine isUncoupledNonlocalMKdV_of_scaled_traveling_wave (ε := 1) h0 h1 h2
    (fun ξ ↦ by simp [cosh_neg]) fun ξ ↦ ?_
  rw [(hasDerivAt_inv_cosh ξ).deriv, deriv_eq_of_hasDerivAt' hasDerivAt_inv_cosh,
    deriv_eq_of_hasDerivAt' hasDerivAt_inv_cosh', (hasDerivAt_inv_cosh'' ξ).deriv]
  have hch : cosh ξ ≠ 0 := (cosh_pos ξ).ne'
  field_simp [hch]; rw [hc, ← hgA]; ring

/-- Proportional lift of **Appendix B, Solution IV** to `IsCoupledNonlocalMKdV`. -/
theorem appendixBSolutionIV_isCoupledNonlocalMKdV {g₁₁ g₁₂ g₂₁ g₂₂ α A β c : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂)
    (hgA : (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = β ^ 2) (hc : c = β ^ 2) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ A * (1 / cosh (β * (x - c * t))))
      (fun x t ↦ α * (A * (1 / cosh (β * (x - c * t))))) := by
  obtain ⟨h0, h1, h2⟩ := inv_cosh_differentiable3
  obtain ⟨s0, s1, s2⟩ := scaled_differentiable3 (A := A) h0 h1 h2
  exact appendixB_proportional_lift_traveling_wave hcompat s0 s1 s2
    (appendixBSolutionIV_isUncoupledNonlocalMKdV hgA hc)

/-- Hyperbolic degeneration (`k → 1⁻`) of Solutions I, II, and III (`B = ±A`) to Solution IV
(and to the vacuum solution `0` when `B = -A`). -/
theorem appendixBSolutions_I_II_III_tendsto_IV (A B β c x t : ℝ) :
    Tendsto (fun k ↦ A * jacobiDn k (β * (x - c * t))) (𝓝[<] 1)
      (𝓝 (A * (1 / cosh (β * (x - c * t))))) ∧
    Tendsto (fun k ↦ A * k * jacobiCn k (β * (x - c * t))) (𝓝[<] 1)
      (𝓝 (A * (1 / cosh (β * (x - c * t))))) ∧
    Tendsto (fun k ↦ A * jacobiDn k (β * (x - c * t)) + B * k * jacobiCn k (β * (x - c * t)))
      (𝓝[<] 1) (𝓝 ((A + B) * (1 / cosh (β * (x - c * t))))) := by
  set ξ := β * (x - c * t)
  have hid : Tendsto (fun k : ℝ ↦ k) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine ⟨(tendsto_jacobiDn_nhdsLT_one ξ).const_mul A,
    by simpa using (hid.const_mul A).mul (tendsto_jacobiCn_nhdsLT_one ξ), ?_⟩
  convert ((tendsto_jacobiDn_nhdsLT_one ξ).const_mul A).add
    ((hid.const_mul B).mul (tendsto_jacobiCn_nhdsLT_one ξ)) using 1; ring

/-- Non-vacuity witness for **Appendix B, Solution IV** at `g = 1, A = 1, β = 1, c = 1`. -/
theorem appendixBSolutionIV_exists :
    ∃ g A β c : ℝ, 0 < g ∧ β ≠ 0 ∧ A ≠ 0 ∧
      IsUncoupledNonlocalMKdV g (fun x t ↦ A * (1 / cosh (β * (x - c * t)))) :=
  ⟨1, 1, 1, 1, by norm_num, by norm_num, by norm_num,
    appendixBSolutionIV_isUncoupledNonlocalMKdV (by norm_num) (by norm_num)⟩

/-- **Appendix B, Solution V** (Eqs. `(4.13)`–`(4.14)`):
odd elliptic wave `u(x,t) = A k sn(β(x - c t), k)` solves `IsUncoupledNonlocalMKdV g u` when
`g A² = β²` and `c = -(1 + k²) β²`. -/
theorem appendixBSolutionV_isUncoupledNonlocalMKdV {k g A β c : ℝ}
    (hk : k ^ 2 < 1) (hgA : g * A ^ 2 = β ^ 2) (hc : c = -(1 + k ^ 2) * β ^ 2) :
    IsUncoupledNonlocalMKdV g (fun x t ↦ A * k * jacobiSn k (β * (x - c * t))) := by
  rw [show (fun x t ↦ A * k * jacobiSn k (β * (x - c * t))) =
    fun x t ↦ (A * k) * jacobiSn k (β * (x - c * t)) by ext x t; ring]
  refine isUncoupledNonlocalMKdV_of_scaled_traveling_wave (ε := -1)
    (differentiable_jacobiSn hk) (differentiable_deriv_jacobiSn hk)
    (differentiable_deriv2_jacobiSn hk) (fun ξ ↦ by simp [jacobiSn_neg]) fun ξ ↦ ?_
  rw [deriv3_jacobiSn hk ξ, (hasDerivAt_jacobiSn hk ξ).deriv, hc, ← hgA, mul_pow,
    jacobiSn_sq_eq' k ξ]; ring

/-- Proportional lift of **Appendix B, Solution V** to `IsCoupledNonlocalMKdV`. -/
theorem appendixBSolutionV_isCoupledNonlocalMKdV {g₁₁ g₁₂ g₂₁ g₂₂ α k A β c : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂) (hk : k ^ 2 < 1)
    (hgA : (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = β ^ 2) (hc : c = -(1 + k ^ 2) * β ^ 2) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ A * k * jacobiSn k (β * (x - c * t)))
      (fun x t ↦ α * (A * k * jacobiSn k (β * (x - c * t)))) := by
  obtain ⟨h0, h1, h2⟩ := scaled_differentiable3 (A := A * k) (differentiable_jacobiSn hk)
    (differentiable_deriv_jacobiSn hk) (differentiable_deriv2_jacobiSn hk)
  simpa only [mul_assoc] using appendixB_proportional_lift_traveling_wave hcompat h0 h1 h2
    (by simpa only [mul_assoc] using appendixBSolutionV_isUncoupledNonlocalMKdV hk hgA hc)

/-- Non-vacuity witness for **Appendix B, Solution V** at `k = 1/2, g = 1, A = 1, β = 1`. -/
theorem appendixBSolutionV_exists :
    ∃ k g A β c : ℝ, 0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < g ∧ β ≠ 0 ∧ A ≠ 0 ∧
      IsUncoupledNonlocalMKdV g (fun x t ↦ A * k * jacobiSn k (β * (x - c * t))) :=
  ⟨1 / 2, 1, 1, 1, -5 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    appendixBSolutionV_isUncoupledNonlocalMKdV (by norm_num) (by norm_num) (by norm_num)⟩

private lemma tanh_differentiable3 :
    Differentiable ℝ tanh ∧ Differentiable ℝ (deriv tanh) ∧
      Differentiable ℝ (deriv (deriv tanh)) :=
  ⟨differentiable_of_hasDerivAt' hasDerivAt_tanh,
    by rw [deriv_eq_of_hasDerivAt' hasDerivAt_tanh]
       exact differentiable_of_hasDerivAt' hasDerivAt_tanh',
    by rw [deriv_eq_of_hasDerivAt' hasDerivAt_tanh, deriv_eq_of_hasDerivAt' hasDerivAt_tanh']
       exact differentiable_of_hasDerivAt' hasDerivAt_tanh''⟩

/-- **Appendix B, Solution VI** (Eqs. `(4.15)`–`(4.16)`):
hyperbolic kink `u(x,t) = A tanh(β(x - c t))` solves `IsUncoupledNonlocalMKdV g u` when
`g A² = β²` and `c = -2 β²`. -/
theorem appendixBSolutionVI_isUncoupledNonlocalMKdV {g A β c : ℝ}
    (hgA : g * A ^ 2 = β ^ 2) (hc : c = -2 * β ^ 2) :
    IsUncoupledNonlocalMKdV g (fun x t ↦ A * tanh (β * (x - c * t))) := by
  obtain ⟨h0, h1, h2⟩ := tanh_differentiable3
  refine isUncoupledNonlocalMKdV_of_scaled_traveling_wave (ε := -1) h0 h1 h2
    (fun ξ ↦ by simp [tanh_neg]) fun ξ ↦ ?_
  rw [(hasDerivAt_tanh ξ).deriv, deriv_eq_of_hasDerivAt' hasDerivAt_tanh,
    deriv_eq_of_hasDerivAt' hasDerivAt_tanh', (hasDerivAt_tanh'' ξ).deriv, tanh_eq_sinh_div_cosh]
  have hch : cosh ξ ≠ 0 := (cosh_pos ξ).ne'
  field_simp [hch]; rw [hc, ← hgA, sinh_sq_eq' ξ]; ring

/-- Proportional lift of **Appendix B, Solution VI** to `IsCoupledNonlocalMKdV`. -/
theorem appendixBSolutionVI_isCoupledNonlocalMKdV {g₁₁ g₁₂ g₂₁ g₂₂ α A β c : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂)
    (hgA : (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = β ^ 2) (hc : c = -2 * β ^ 2) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ A * tanh (β * (x - c * t)))
      (fun x t ↦ α * (A * tanh (β * (x - c * t)))) := by
  obtain ⟨h0, h1, h2⟩ := tanh_differentiable3
  obtain ⟨s0, s1, s2⟩ := scaled_differentiable3 (A := A) h0 h1 h2
  exact appendixB_proportional_lift_traveling_wave hcompat s0 s1 s2
    (appendixBSolutionVI_isUncoupledNonlocalMKdV hgA hc)

/-- Hyperbolic degeneration (`k → 1⁻`) of Solution V to Solution VI. -/
theorem appendixBSolutionV_tendsto_VI (A β c x t : ℝ) :
    Tendsto (fun k ↦ A * k * jacobiSn k (β * (x - c * t))) (𝓝[<] 1)
      (𝓝 (A * tanh (β * (x - c * t)))) := by
  have hid : Tendsto (fun k : ℝ ↦ k) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using (hid.const_mul A).mul (tendsto_jacobiSn_nhdsLT_one (β * (x - c * t)))

/-- Non-vacuity witness for **Appendix B, Solution VI** at `g = 1, A = 1, β = 1, c = -2`. -/
theorem appendixBSolutionVI_exists :
    ∃ g A β c : ℝ, 0 < g ∧ β ≠ 0 ∧ A ≠ 0 ∧
      IsUncoupledNonlocalMKdV g (fun x t ↦ A * tanh (β * (x - c * t))) :=
  ⟨1, 1, 1, -2, by norm_num, by norm_num, by norm_num,
    appendixBSolutionVI_isUncoupledNonlocalMKdV (by norm_num) (by norm_num)⟩

/-- **Appendix B, Solution VII** (Eqs. `(4.18)`–`(4.19)`):
reciprocal elliptic profile `u(x,t) = A / dn(β(x - c t), k)` solves
`IsUncoupledNonlocalMKdV g u` when `g A² = (1 - k²) β²` and `c = (2 - k²) β²`. -/
theorem appendixBSolutionVII_isUncoupledNonlocalMKdV {k g A β c : ℝ}
    (hk : k ^ 2 < 1) (hgA : g * A ^ 2 = (1 - k ^ 2) * β ^ 2) (hc : c = (2 - k ^ 2) * β ^ 2) :
    IsUncoupledNonlocalMKdV g (fun x t ↦ A / jacobiDn k (β * (x - c * t))) := by
  rw [show (fun x t ↦ A / jacobiDn k (β * (x - c * t))) =
    fun x t ↦ A * (1 / jacobiDn k (β * (x - c * t))) by ext x t; ring]
  refine isUncoupledNonlocalMKdV_of_scaled_traveling_wave (ε := 1)
    (differentiable_inv_jacobiDn hk) (differentiable_deriv_inv_jacobiDn hk)
    (differentiable_deriv2_inv_jacobiDn hk) (fun ξ ↦ by simp [jacobiDn_neg]) fun ξ ↦ ?_
  have hd : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk ξ).ne'
  have hd1 : deriv (fun y ↦ 1 / jacobiDn k y) ξ =
      k ^ 2 * jacobiSn k ξ * jacobiCn k ξ / jacobiDn k ξ ^ 2 := by
    simp only [one_div]; convert ((hasDerivAt_jacobiDn hk ξ).inv hd).deriv using 1; ring
  rw [hd1, deriv3_inv_jacobiDn hk ξ]; field_simp [hd]
  rw [hc, show jacobiDn k ξ ^ 4 = (jacobiDn k ξ ^ 2) ^ 2 by ring, jacobiDn_sq_eq' hk ξ]
  linear_combination 6 * A * k ^ 2 * jacobiSn k ξ * jacobiCn k ξ * hgA

/-- Proportional lift of **Appendix B, Solution VII** to `IsCoupledNonlocalMKdV`. -/
theorem appendixBSolutionVII_isCoupledNonlocalMKdV {g₁₁ g₁₂ g₂₁ g₂₂ α k A β c : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂) (hk : k ^ 2 < 1)
    (hgA : (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = (1 - k ^ 2) * β ^ 2)
    (hc : c = (2 - k ^ 2) * β ^ 2) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ A / jacobiDn k (β * (x - c * t)))
      (fun x t ↦ α * (A / jacobiDn k (β * (x - c * t)))) := by
  obtain ⟨h0, h1, h2⟩ := scaled_differentiable3 (A := A) (differentiable_inv_jacobiDn hk)
    (differentiable_deriv_inv_jacobiDn hk) (differentiable_deriv2_inv_jacobiDn hk)
  simpa only [mul_one_div] using appendixB_proportional_lift_traveling_wave hcompat h0 h1 h2
    (by simpa only [mul_one_div] using appendixBSolutionVII_isUncoupledNonlocalMKdV hk hgA hc)

/-- Non-vacuity witness for **Appendix B, Solution VII** at `k = 1/2, g = 1, A = √3/2, β = 1`. -/
theorem appendixBSolutionVII_exists :
    ∃ k g A β c : ℝ, 0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < g ∧ β ≠ 0 ∧ A ≠ 0 ∧
      IsUncoupledNonlocalMKdV g (fun x t ↦ A / jacobiDn k (β * (x - c * t))) :=
  ⟨1 / 2, 1, √3 / 2, 1, 7 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
    div_ne_zero (sqrt_ne_zero'.mpr (by norm_num)) (by norm_num),
    appendixBSolutionVII_isUncoupledNonlocalMKdV (by norm_num)
      (by rw [div_pow, sq_sqrt (by norm_num)]; norm_num) (by norm_num)⟩

/-- **Appendix B, Solution VIII** (Eqs. `(4.20)`–`(4.21)`):
`u(x,t) = A k sn(β(x - c t), k) / dn(β(x - c t), k)` solves `IsUncoupledNonlocalMKdV g u` when
`g < 0`, `|g| A² = (1 - k²) β²`, and `c = (2 k² - 1) β²`. -/
theorem appendixBSolutionVIII_isUncoupledNonlocalMKdV {k g A β c : ℝ}
    (hk : k ^ 2 < 1) (hg : g < 0) (hgA : |g| * A ^ 2 = (1 - k ^ 2) * β ^ 2)
    (hc : c = (2 * k ^ 2 - 1) * β ^ 2) :
    IsUncoupledNonlocalMKdV g
      (fun x t ↦ A * k * jacobiSn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t))) := by
  rw [abs_of_neg hg] at hgA
  rw [show (fun x t ↦ A * k * jacobiSn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t))) =
    fun x t ↦ (A * k) * (jacobiSn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t))) by
    ext x t; ring]
  refine isUncoupledNonlocalMKdV_of_scaled_traveling_wave (ε := -1)
    (differentiable_jacobiSn_div_jacobiDn hk) (differentiable_deriv_jacobiSn_div_jacobiDn hk)
    (differentiable_deriv2_jacobiSn_div_jacobiDn hk)
    (fun ξ ↦ by simp [jacobiSn_neg, jacobiDn_neg, neg_div]) fun ξ ↦ ?_
  have hd : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk ξ).ne'
  have hd1 : deriv (fun y ↦ jacobiSn k y / jacobiDn k y) ξ = jacobiCn k ξ / jacobiDn k ξ ^ 2 := by
    convert ((hasDerivAt_jacobiSn hk ξ).div (hasDerivAt_jacobiDn hk ξ) hd).deriv using 1
    field_simp [hd]; rw [jacobiDn_sq hk.le ξ]; ring
  rw [hd1, deriv3_jacobiSn_div_jacobiDn hk ξ]; field_simp [hd]
  rw [hc, show jacobiDn k ξ ^ 4 = (jacobiDn k ξ ^ 2) ^ 2 by ring, jacobiDn_sq_eq' hk ξ,
    jacobiSn_sq_eq' k ξ]
  linear_combination 6 * A * k ^ 3 * jacobiCn k ξ * (1 - jacobiCn k ξ ^ 2) * hgA

/-- Proportional lift of **Appendix B, Solution VIII** to `IsCoupledNonlocalMKdV`. -/
theorem appendixBSolutionVIII_isCoupledNonlocalMKdV {g₁₁ g₁₂ g₂₁ g₂₂ α k A β c : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂) (hk : k ^ 2 < 1)
    (hg : g₁₁ + α ^ 2 * g₁₂ < 0)
    (hgA : |g₁₁ + α ^ 2 * g₁₂| * A ^ 2 = (1 - k ^ 2) * β ^ 2)
    (hc : c = (2 * k ^ 2 - 1) * β ^ 2) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ A * k * jacobiSn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t)))
      (fun x t ↦ α * (A * k * jacobiSn k (β * (x - c * t)) /
        jacobiDn k (β * (x - c * t)))) := by
  obtain ⟨h0, h1, h2⟩ := scaled_differentiable3 (A := A * k)
    (differentiable_jacobiSn_div_jacobiDn hk) (differentiable_deriv_jacobiSn_div_jacobiDn hk)
    (differentiable_deriv2_jacobiSn_div_jacobiDn hk)
  simpa only [mul_div_assoc] using appendixB_proportional_lift_traveling_wave hcompat h0 h1 h2
    (by simpa only [mul_div_assoc] using appendixBSolutionVIII_isUncoupledNonlocalMKdV hk hg hgA hc)

/-- Non-vacuity witness for **Appendix B, Solution VIII** at `k = 1/2, g = -1, A = √3/2, β = 1`. -/
theorem appendixBSolutionVIII_exists :
    ∃ k g A β c : ℝ, 0 < k ^ 2 ∧ k ^ 2 < 1 ∧ g < 0 ∧ β ≠ 0 ∧ A ≠ 0 ∧
      IsUncoupledNonlocalMKdV g
        (fun x t ↦ A * k * jacobiSn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t))) :=
  ⟨1 / 2, -1, √3 / 2, 1, -1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    div_ne_zero (sqrt_ne_zero'.mpr (by norm_num)) (by norm_num),
    appendixBSolutionVIII_isUncoupledNonlocalMKdV (by norm_num) (by norm_num)
      (by rw [abs_of_neg (by norm_num : (-1 : ℝ) < 0), div_pow, sq_sqrt (by norm_num)]; norm_num)
      (by norm_num)⟩

/-- **Appendix B, Solution IX** (Eqs. `(4.22)`–`(4.23)`):
`u(x,t) = A k cn(β(x - c t), k) / dn(β(x - c t), k)` solves `IsUncoupledNonlocalMKdV g u` when
`g < 0`, `|g| A² = β²`, `c = -(1 + k²) β²`, and `k² < 1`. -/
theorem appendixBSolutionIX_isUncoupledNonlocalMKdV {k g A β c : ℝ}
    (hk : k ^ 2 < 1) (hg : g < 0) (hgA : |g| * A ^ 2 = β ^ 2) (hc : c = -(1 + k ^ 2) * β ^ 2) :
    IsUncoupledNonlocalMKdV g
      (fun x t ↦ A * k * jacobiCn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t))) := by
  rw [abs_of_neg hg] at hgA
  rw [show (fun x t ↦ A * k * jacobiCn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t))) =
    fun x t ↦ (A * k) * (jacobiCn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t))) by
    ext x t; ring]
  refine isUncoupledNonlocalMKdV_of_scaled_traveling_wave (ε := 1)
    (differentiable_jacobiCn_div_jacobiDn hk) (differentiable_deriv_jacobiCn_div_jacobiDn hk)
    (differentiable_deriv2_jacobiCn_div_jacobiDn hk)
    (fun ξ ↦ by simp [jacobiCn_neg, jacobiDn_neg]) fun ξ ↦ ?_
  have hd : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk ξ).ne'
  have hd1 : deriv (fun y ↦ jacobiCn k y / jacobiDn k y) ξ =
      (k - 1) * (k + 1) * jacobiSn k ξ / jacobiDn k ξ ^ 2 := by
    convert ((hasDerivAt_jacobiCn hk ξ).div (hasDerivAt_jacobiDn hk ξ) hd).deriv using 1
    field_simp [hd]; rw [jacobiDn_sq hk.le ξ, jacobiSn_sq_eq' k ξ]; ring
  rw [hd1, deriv3_jacobiCn_div_jacobiDn hk ξ]; field_simp [hd]
  rw [hc, show jacobiDn k ξ ^ 4 = (jacobiDn k ξ ^ 2) ^ 2 by ring, jacobiDn_sq_eq' hk ξ]
  linear_combination -6 * A * k ^ 3 * (k - 1) * (k + 1) * jacobiSn k ξ * jacobiCn k ξ ^ 2 * hgA

/-- Proportional lift of **Appendix B, Solution IX** to `IsCoupledNonlocalMKdV`. -/
theorem appendixBSolutionIX_isCoupledNonlocalMKdV {g₁₁ g₁₂ g₂₁ g₂₂ α k A β c : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂) (hk : k ^ 2 < 1)
    (hg : g₁₁ + α ^ 2 * g₁₂ < 0)
    (hgA : |g₁₁ + α ^ 2 * g₁₂| * A ^ 2 = β ^ 2) (hc : c = -(1 + k ^ 2) * β ^ 2) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ A * k * jacobiCn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t)))
      (fun x t ↦ α * (A * k * jacobiCn k (β * (x - c * t)) /
        jacobiDn k (β * (x - c * t)))) := by
  obtain ⟨h0, h1, h2⟩ := scaled_differentiable3 (A := A * k)
    (differentiable_jacobiCn_div_jacobiDn hk) (differentiable_deriv_jacobiCn_div_jacobiDn hk)
    (differentiable_deriv2_jacobiCn_div_jacobiDn hk)
  simpa only [mul_div_assoc] using appendixB_proportional_lift_traveling_wave hcompat h0 h1 h2
    (by simpa only [mul_div_assoc] using appendixBSolutionIX_isUncoupledNonlocalMKdV hk hg hgA hc)

/-- Non-vacuity witness for **Appendix B, Solution IX** at `k = 1/2, g = -1, A = 1, β = 1`. -/
theorem appendixBSolutionIX_exists :
    ∃ k g A β c : ℝ, 0 < k ^ 2 ∧ k ^ 2 < 1 ∧ g < 0 ∧ β ≠ 0 ∧ A ≠ 0 ∧
      IsUncoupledNonlocalMKdV g
        (fun x t ↦ A * k * jacobiCn k (β * (x - c * t)) / jacobiDn k (β * (x - c * t))) :=
  ⟨1 / 2, -1, 1, 1, -5 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    appendixBSolutionIX_isUncoupledNonlocalMKdV (by norm_num) (by norm_num)
      (by rw [abs_of_neg (by norm_num : (-1 : ℝ) < 0)]; norm_num) (by norm_num)⟩

/-- **Appendix B, Solution X** (Eqs. `(4.24)`–`(4.25)`, real field without extraneous `e^{i ω t}`):
superposition `u(x,t) = A dn(ξ, k) + B √(1 - k²) / dn(ξ, k)` (`ξ = β(x - c t)`) solves
`IsUncoupledNonlocalMKdV g u` when `g A² = β²`, `B = ±A`, and
`c = (2 - k² ± 6 √(1 - k²)) β²` with correlated signs. -/
theorem appendixBSolutionX_isUncoupledNonlocalMKdV {k g A B β c : ℝ}
    (hk : k ^ 2 < 1) (hgA : g * A ^ 2 = β ^ 2)
    (hBc : (B = A ∧ c = (2 - k ^ 2 + 6 * √(1 - k ^ 2)) * β ^ 2) ∨
      (B = -A ∧ c = (2 - k ^ 2 - 6 * √(1 - k ^ 2)) * β ^ 2)) :
    IsUncoupledNonlocalMKdV g
      (fun x t ↦ A * jacobiDn k (β * (x - c * t)) +
        B * √(1 - k ^ 2) / jacobiDn k (β * (x - c * t))) := by
  have hr2 : √(1 - k ^ 2) ^ 2 = 1 - k ^ 2 := sq_sqrt (sub_nonneg.mpr hk.le)
  generalize hr_eq : √(1 - k ^ 2) = r at hr2 hBc ⊢
  rw [show (fun x t ↦ A * jacobiDn k (β * (x - c * t)) + B * r / jacobiDn k (β * (x - c * t))) =
    fun x t ↦ A * jacobiDn k (β * (x - c * t)) + (B * r) * (1 / jacobiDn k (β * (x - c * t))) by
    ext x t; ring]
  refine isUncoupledNonlocalMKdV_of_linComb_traveling_wave (ε := 1)
    (differentiable_jacobiDn hk) (differentiable_deriv_jacobiDn hk)
    (differentiable_deriv2_jacobiDn hk) (differentiable_inv_jacobiDn hk)
    (differentiable_deriv_inv_jacobiDn hk) (differentiable_deriv2_inv_jacobiDn hk)
    (fun ξ ↦ by simp [jacobiDn_neg]) (fun ξ ↦ by simp [jacobiDn_neg]) fun ξ ↦ ?_
  have hd : jacobiDn k ξ ≠ 0 := (jacobiDn_pos hk ξ).ne'
  have hd_inv : deriv (fun y ↦ 1 / jacobiDn k y) ξ =
      k ^ 2 * jacobiSn k ξ * jacobiCn k ξ / jacobiDn k ξ ^ 2 := by
    simp only [one_div]; convert ((hasDerivAt_jacobiDn hk ξ).inv hd).deriv using 1; ring
  have hdn2 : jacobiDn k ξ ^ 2 = 1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2 := jacobiDn_sq_eq' hk ξ
  rw [(hasDerivAt_jacobiDn hk ξ).deriv, hd_inv, deriv3_jacobiDn hk ξ, deriv3_inv_jacobiDn hk ξ]
  field_simp [hd]
  rcases hBc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [← hgA, show jacobiDn k ξ ^ 4 = (jacobiDn k ξ ^ 2) ^ 2 by ring, hdn2]; ring_nf
    linear_combination 6 * k ^ 2 * jacobiSn k ξ * jacobiCn k ξ * r * g * B ^ 3 * hr2
  · rw [← hgA, show jacobiDn k ξ ^ 4 = (jacobiDn k ξ ^ 2) ^ 2 by ring, hdn2]; ring_nf
    linear_combination -6 * k ^ 2 * jacobiSn k ξ * jacobiCn k ξ * r * g * A ^ 3 * hr2

/-- Proportional lift of **Appendix B, Solution X** to `IsCoupledNonlocalMKdV`. -/
theorem appendixBSolutionX_isCoupledNonlocalMKdV {g₁₁ g₁₂ g₂₁ g₂₂ α k A B β c : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂) (hk : k ^ 2 < 1)
    (hgA : (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = β ^ 2)
    (hBc : (B = A ∧ c = (2 - k ^ 2 + 6 * √(1 - k ^ 2)) * β ^ 2) ∨
      (B = -A ∧ c = (2 - k ^ 2 - 6 * √(1 - k ^ 2)) * β ^ 2)) :
    IsCoupledNonlocalMKdV g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ A * jacobiDn k (β * (x - c * t)) +
        B * √(1 - k ^ 2) / jacobiDn k (β * (x - c * t)))
      (fun x t ↦ α * (A * jacobiDn k (β * (x - c * t)) +
        B * √(1 - k ^ 2) / jacobiDn k (β * (x - c * t)))) := by
  obtain ⟨h0, h1, h2⟩ := linComb_differentiable3 (a := A) (b := B * √(1 - k ^ 2))
    (differentiable_jacobiDn hk) (differentiable_deriv_jacobiDn hk)
    (differentiable_deriv2_jacobiDn hk) (differentiable_inv_jacobiDn hk)
    (differentiable_deriv_inv_jacobiDn hk) (differentiable_deriv2_inv_jacobiDn hk)
  simpa only [mul_one_div] using appendixB_proportional_lift_traveling_wave hcompat h0 h1 h2
    (by simpa only [mul_one_div] using appendixBSolutionX_isUncoupledNonlocalMKdV hk hgA hBc)

/-- Quarter-period superposition rewrite for **Appendix B, Solution X** (using Eq. `(4.17)`):
`A dn(ξ, k) + B √(1 - k²) / dn(ξ, k) = A dn(ξ, k) + B dn(ξ + K(k), k)`. -/
theorem appendixBSolutionX_quarterPeriod {k A B β c x t : ℝ} (hk : k ^ 2 < 1) :
    A * jacobiDn k (β * (x - c * t)) +
        B * √(1 - k ^ 2) / jacobiDn k (β * (x - c * t)) =
      A * jacobiDn k (β * (x - c * t)) +
        B * jacobiDn k (β * (x - c * t) + legendreK k) := by
  rw [jacobiDn_add_legendreK' hk]; ring

/-- Non-vacuity witness for **Appendix B, Solution X** at `k = √3/2, g = 1, A = 1, B = 1, β = 1`. -/
theorem appendixBSolutionX_exists :
    ∃ k g A B β c : ℝ, 0 < k ^ 2 ∧ k ^ 2 < 1 ∧ 0 < g ∧ β ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧
      IsUncoupledNonlocalMKdV g
        (fun x t ↦ A * jacobiDn k (β * (x - c * t)) +
          B * √(1 - k ^ 2) / jacobiDn k (β * (x - c * t))) := by
  have hk3 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  refine ⟨√3 / 2, 1, 1, 1, 1, 17 / 4, by rw [hk3]; norm_num, by rw [hk3]; norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    appendixBSolutionX_isUncoupledNonlocalMKdV (by rw [hk3]; norm_num)
      (by norm_num) (Or.inl ⟨rfl, ?_⟩)⟩
  have h1 : 1 - (√3 / 2) ^ 2 = (1 / 2) ^ 2 := by rw [hk3]; norm_num
  rw [h1, sqrt_sq (by norm_num), hk3]; norm_num

end Papers.arxiv_2209_06976
