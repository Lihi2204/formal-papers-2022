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
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Papers.arxiv_2209_06976.AppendixMKdVPeriodic
import Papers.arxiv_2209_06976.EllipticCalculus
import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.QuarterPeriod
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Bion, Periodic Bion, and Rational Nonlocal mKdV Solutions (Appendix B, Solutions XI–XVI)

This module formalizes Solutions XI–XVI (Eqs. `(4.27)`–`(4.38)`) of Appendix B of Khare–Saxena
(`arXiv:2209.06976v1`) for `IsUncoupledNonlocalMKdV` under standard Lean axioms, building on the
traveling-wave reductions in `AppendixMKdVPeriodic`.

## Main declarations

* `Papers.arxiv_2209_06976.appendixBSolutionXI_isUncoupledNonlocalMKdV` through
  `Papers.arxiv_2209_06976.appendixBSolutionXVI_isUncoupledNonlocalMKdV`:
  bion, periodic bion, rational, and inverse-trigonometric/hyperbolic product solutions XI–XVI
  (`(4.27)`–`(4.38)`), together with the degeneration limit `appendixBSolutionXII_tendsto_XI`
  (`k₁ → 0`, `k₂ → 1⁻`) and non-vacuity parameter witnesses.

## Source correspondence

* `main.tex` (v1), Appendix B (with `m = k²`):
  - Eqs. `(4.26)`–`(4.38)`: Solutions XI–XVI.

## Formalization Notes

* Eq. `(4.31)` prints `4 c (x - 6 c² t)² + 1` in the denominator instead of
  `4 c² (x - 6 c² t)² + 1`.
* Eq. `(4.33)` prints `α² = -c / a` instead of `α² = c² / a²`; Eq. `(4.34)` prints
  `tan⁻¹` instead of `tanh⁻¹` (`Real.artanh`), under which Eq. `(4.35)` (`g > 0`,
  `k₁² a⁴ = k₂² c⁴`, `α² = √(k₁² k₂²)`, `b`, `d`) holds verbatim globally on `ℝ²`;
  Eq. `(4.38)` prints `α² = km / ((1 - k)(1 - m))` instead of
  `α² = c² k₂² / (a² (1 - k₁²)) = |k₁ k₂| / √((1 - k₁²)(1 - k₂²))`.
-/

public section

namespace Papers.arxiv_2209_06976

open Real TauCeti.Real Filter Set
open scoped Topology

private lemma jacobiSn_sq_eq' (k ξ : ℝ) : jacobiSn k ξ ^ 2 = 1 - jacobiCn k ξ ^ 2 := by
  linear_combination jacobiSn_sq_add_jacobiCn_sq k ξ

private lemma jacobiDn_sq_eq' {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    jacobiDn k ξ ^ 2 = 1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2 := by
  linear_combination jacobiDn_sq hk.le ξ - k ^ 2 * jacobiSn_sq_eq' k ξ

private lemma hasDerivAt_inv_cosh (ξ : ℝ) :
    HasDerivAt (fun x ↦ 1 / cosh x) (-sinh ξ / cosh ξ ^ 2) ξ := by
  simp only [one_div]; convert (hasDerivAt_cosh ξ).inv (cosh_pos ξ).ne' using 1

/-! ### Solutions XI–XVI (`(4.27)`–`(4.38)`): Bion, Periodic Bion, and Rational Solutions -/

private lemma hasDerivAt_jacobiSn_poly {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ jacobiCn k x * jacobiDn k x)
      (-(1 + k ^ 2) * jacobiSn k ξ + 2 * k ^ 2 * jacobiSn k ξ ^ 3) ξ ∧
    HasDerivAt (fun x ↦ -(1 + k ^ 2) * jacobiSn k x + 2 * k ^ 2 * jacobiSn k x ^ 3)
      (jacobiCn k ξ * jacobiDn k ξ * (-(1 + k ^ 2) + 6 * k ^ 2 * jacobiSn k ξ ^ 2)) ξ ∧
    (jacobiCn k ξ * jacobiDn k ξ) ^ 2 =
      1 - (1 + k ^ 2) * jacobiSn k ξ ^ 2 + k ^ 2 * jacobiSn k ξ ^ 4 := by
  refine ⟨?_, ?_, ?_⟩
  · convert (hasDerivAt_jacobiCn hk ξ).mul (hasDerivAt_jacobiDn hk ξ) using 1
    ring_nf; rw [jacobiDn_sq_eq' hk ξ,
      show jacobiSn k ξ ^ 3 = jacobiSn k ξ * jacobiSn k ξ ^ 2 by ring, jacobiSn_sq_eq' k ξ]
    ring
  · convert ((hasDerivAt_jacobiSn hk ξ).const_mul (-(1 + k ^ 2))).add
      (((hasDerivAt_jacobiSn hk ξ).pow 3).const_mul (2 * k ^ 2)) using 1; ring
  · rw [mul_pow, show jacobiSn k ξ ^ 4 = (jacobiSn k ξ ^ 2) ^ 2 by ring,
      jacobiSn_sq_eq' k ξ, jacobiDn_sq_eq' hk ξ]; ring

private lemma hasDerivAt_jacobiCn_poly {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ -jacobiSn k x * jacobiDn k x)
      ((2 * k ^ 2 - 1) * jacobiCn k ξ - 2 * k ^ 2 * jacobiCn k ξ ^ 3) ξ ∧
    HasDerivAt (fun x ↦ (2 * k ^ 2 - 1) * jacobiCn k x - 2 * k ^ 2 * jacobiCn k x ^ 3)
      (-jacobiSn k ξ * jacobiDn k ξ * ((2 * k ^ 2 - 1) - 6 * k ^ 2 * jacobiCn k ξ ^ 2)) ξ ∧
    (-jacobiSn k ξ * jacobiDn k ξ) ^ 2 =
      (1 - k ^ 2) + (2 * k ^ 2 - 1) * jacobiCn k ξ ^ 2 - k ^ 2 * jacobiCn k ξ ^ 4 := by
  refine ⟨?_, ?_, ?_⟩
  · convert ((hasDerivAt_jacobiSn hk ξ).neg).mul (hasDerivAt_jacobiDn hk ξ) using 1
    simp only [Pi.neg_apply]; ring_nf; rw [jacobiDn_sq_eq' hk ξ, jacobiSn_sq_eq' k ξ]; ring
  · convert ((hasDerivAt_jacobiCn hk ξ).const_mul (2 * k ^ 2 - 1)).sub
      (((hasDerivAt_jacobiCn hk ξ).pow 3).const_mul (2 * k ^ 2)) using 1; ring
  · rw [mul_pow, neg_sq, jacobiSn_sq_eq' k ξ, jacobiDn_sq_eq' hk ξ]; ring

private lemma hasDerivAt_jacobiDn_poly {k : ℝ} (hk : k ^ 2 < 1) (ξ : ℝ) :
    HasDerivAt (fun x ↦ -k ^ 2 * jacobiSn k x * jacobiCn k x)
      ((2 - k ^ 2) * jacobiDn k ξ - 2 * jacobiDn k ξ ^ 3) ξ ∧
    HasDerivAt (fun x ↦ (2 - k ^ 2) * jacobiDn k x - 2 * jacobiDn k x ^ 3)
      (-k ^ 2 * jacobiSn k ξ * jacobiCn k ξ * ((2 - k ^ 2) - 6 * jacobiDn k ξ ^ 2)) ξ ∧
    (-k ^ 2 * jacobiSn k ξ * jacobiCn k ξ) ^ 2 =
      -(1 - k ^ 2) + (2 - k ^ 2) * jacobiDn k ξ ^ 2 - jacobiDn k ξ ^ 4 := by
  refine ⟨?_, ?_, ?_⟩
  · convert (((hasDerivAt_jacobiSn hk ξ).const_mul (-k ^ 2)).mul (hasDerivAt_jacobiCn hk ξ))
      using 1
    ring_nf; rw [show jacobiDn k ξ ^ 3 = jacobiDn k ξ * jacobiDn k ξ ^ 2 by ring,
      jacobiSn_sq_eq' k ξ, jacobiDn_sq_eq' hk ξ]; ring
  · convert ((hasDerivAt_jacobiDn hk ξ).const_mul (2 - k ^ 2)).sub
      (((hasDerivAt_jacobiDn hk ξ).pow 3).const_mul 2) using 1; ring
  · rw [mul_pow, mul_pow, show jacobiDn k ξ ^ 4 = (jacobiDn k ξ ^ 2) ^ 2 by ring,
      jacobiDn_sq_eq' hk ξ, jacobiSn_sq_eq' k ξ]; ring

private lemma differentiableAt_Wxxx {S : ℝ → Prop} (hS_open : ∀ ξ : ℝ, S ξ → ∀ᶠ y in 𝓝 ξ, S y)
    {f f' f'' f''' h h' h'' h''' : ℝ → ℝ} {P₂ P₄ Q₂ Q₄ α a b c d x t : ℝ}
    (hf1 : ∀ ξ : ℝ, S ξ → HasDerivAt f (f' ξ) ξ)
    (hf2 : ∀ ξ : ℝ, S ξ → HasDerivAt f' (f'' ξ) ξ)
    (hh1 : ∀ η : ℝ, HasDerivAt h (h' η) η) (hh2 : ∀ η : ℝ, HasDerivAt h' (h'' η) η)
    (hh3 : ∀ η : ℝ, HasDerivAt h'' (h''' η) η)
    (hf_d2 : ∀ ξ : ℝ, S ξ → f'' ξ = P₂ * f ξ + 2 * P₄ * f ξ ^ 3)
    (hf_d3 : ∀ ξ : ℝ, S ξ → f''' ξ = f' ξ * (P₂ + 6 * P₄ * f ξ ^ 2))
    (hh_d3 : ∀ η : ℝ, h''' η = h' η * (Q₂ + 6 * Q₄ * h η ^ 2))
    (hS : S (a * x + b * t)) :
    DifferentiableAt ℝ (fun y ↦
      α * (a ^ 3 * f''' (a * y + b * t) * h (c * y + d * t) +
        3 * a ^ 2 * c * f'' (a * y + b * t) * h' (c * y + d * t) +
        3 * a * c ^ 2 * f' (a * y + b * t) * h'' (c * y + d * t) +
        c ^ 3 * f (a * y + b * t) * h''' (c * y + d * t))) x := by
  have hSx_ev : ∀ᶠ y in 𝓝 x, S (a * y + b * t) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt.eventually
      (hS_open _ hS)
  have hl1 : DifferentiableAt ℝ (fun y ↦ a * y + b * t) x :=
    (differentiableAt_id.const_mul a).add_const (b * t)
  have hl2 : DifferentiableAt ℝ (fun y ↦ c * y + d * t) x :=
    (differentiableAt_id.const_mul c).add_const (d * t)
  have hf0 := (hf1 _ hS).differentiableAt.comp x hl1
  have hf1_d := (hf2 _ hS).differentiableAt.comp x hl1
  have hh0 := (hh1 _).differentiableAt.comp x hl2
  have hh1_d := (hh2 _).differentiableAt.comp x hl2
  have hh2_d := (hh3 _).differentiableAt.comp x hl2
  have hh3_d : DifferentiableAt ℝ (fun y ↦ h''' (c * y + d * t)) x :=
    (hh1_d.fun_mul ((differentiableAt_const Q₂).fun_add
      ((hh0.fun_pow 2).const_mul (6 * Q₄)))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ hh_d3 _)
  have hf3_d : DifferentiableAt ℝ (fun y ↦ f''' (a * y + b * t)) x :=
    (hf1_d.fun_mul ((differentiableAt_const P₂).fun_add
      ((hf0.fun_pow 2).const_mul (6 * P₄)))).congr_of_eventuallyEq
      (by filter_upwards [hSx_ev] with y hy; exact hf_d3 _ hy)
  have hf2_d : DifferentiableAt ℝ (fun y ↦ f'' (a * y + b * t)) x :=
    ((hf0.const_mul P₂).fun_add ((hf0.fun_pow 3).const_mul (2 * P₄))).congr_of_eventuallyEq
      (by filter_upwards [hSx_ev] with y hy; exact hf_d2 _ hy)
  exact (((((hf3_d.const_mul (a ^ 3)).fun_mul hh0).fun_add
      ((hf2_d.const_mul (3 * a ^ 2 * c)).fun_mul hh1_d)).fun_add
      ((hf1_d.const_mul (3 * a * c ^ 2)).fun_mul hh2_d)).fun_add
      ((hf0.const_mul (c ^ 3)).fun_mul hh3_d)).const_mul α

private lemma isUncoupledNonlocalMKdV_inv_trig_prod
    {S : ℝ → Prop} (hS_open : ∀ ξ : ℝ, S ξ → ∀ᶠ y in 𝓝 ξ, S y)
    (hS_neg : ∀ ξ : ℝ, S ξ → S (-ξ))
    {F : ℝ → ℝ} {f f' f'' f''' h h' h'' h''' : ℝ → ℝ}
    {P₀ P₂ P₄ Q₀ Q₂ Q₄ σ₁ σ₂ ε α a b c d g : ℝ}
    (hε : ε ^ 2 = 1)
    (hD_ne : ∀ y τ, S (a * y + b * τ) →
      1 + ε * (α * f (a * y + b * τ) * h (c * y + d * τ)) ^ 2 ≠ 0)
    (hF : ∀ y τ, S (a * y + b * τ) →
      HasDerivAt F (1 / (1 + ε * (α * f (a * y + b * τ) * h (c * y + d * τ)) ^ 2))
        (α * f (a * y + b * τ) * h (c * y + d * τ)))
    (hf1 : ∀ ξ : ℝ, S ξ → HasDerivAt f (f' ξ) ξ)
    (hf2 : ∀ ξ : ℝ, S ξ → HasDerivAt f' (f'' ξ) ξ)
    (hf3 : ∀ ξ : ℝ, S ξ → HasDerivAt f'' (f''' ξ) ξ)
    (hh1 : ∀ η : ℝ, HasDerivAt h (h' η) η) (hh2 : ∀ η : ℝ, HasDerivAt h' (h'' η) η)
    (hh3 : ∀ η : ℝ, HasDerivAt h'' (h''' η) η)
    (hf_sq : ∀ ξ : ℝ, S ξ → f' ξ ^ 2 = P₀ + P₂ * f ξ ^ 2 + P₄ * f ξ ^ 4)
    (hf_d2 : ∀ ξ : ℝ, S ξ → f'' ξ = P₂ * f ξ + 2 * P₄ * f ξ ^ 3)
    (hf_d3 : ∀ ξ : ℝ, S ξ → f''' ξ = f' ξ * (P₂ + 6 * P₄ * f ξ ^ 2))
    (hh_sq : ∀ η : ℝ, h' η ^ 2 = Q₀ + Q₂ * h η ^ 2 + Q₄ * h η ^ 4)
    (hh_d2 : ∀ η : ℝ, h'' η = Q₂ * h η + 2 * Q₄ * h η ^ 3)
    (hh_d3 : ∀ η : ℝ, h''' η = h' η * (Q₂ + 6 * Q₄ * h η ^ 2))
    (hf_par : ∀ ξ : ℝ, f (-ξ) = σ₁ * f ξ) (hh_par : ∀ η : ℝ, h (-η) = σ₂ * h η)
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (hg : 0 < g * (-(σ₁ * σ₂)) * ε)
    (hb : b = -a * (a ^ 2 * P₂ + 3 * c ^ 2 * Q₂))
    (hd : d = -c * (3 * a ^ 2 * P₂ + c ^ 2 * Q₂))
    (hα₁ : ε * α ^ 2 * a ^ 2 * P₀ = -c ^ 2 * Q₄)
    (hα₂ : ε * α ^ 2 * c ^ 2 * Q₀ = -a ^ 2 * P₄)
    {x t : ℝ} (hS : S (a * x + b * t)) :
    let κ := -(2 / √(g * (-(σ₁ * σ₂)) * ε))
    let u := fun y τ ↦
      κ * deriv (fun z ↦ F (α * f (a * z + b * τ) * h (c * z + d * τ))) y
    deriv (fun τ ↦ u x τ) t + deriv (deriv (deriv (fun z ↦ u z t))) x +
      6 * g * u x t * u (-x) (-t) * deriv (fun z ↦ u z t) x = 0 := by
  intro κ u
  set W : ℝ → ℝ → ℝ := fun y τ ↦ α * f (a * y + b * τ) * h (c * y + d * τ)
  set Wx : ℝ → ℝ → ℝ := fun y τ ↦
    α * (a * f' (a * y + b * τ) * h (c * y + d * τ) +
      c * f (a * y + b * τ) * h' (c * y + d * τ))
  set Wt : ℝ → ℝ → ℝ := fun y τ ↦
    α * (b * f' (a * y + b * τ) * h (c * y + d * τ) +
      d * f (a * y + b * τ) * h' (c * y + d * τ))
  set Wxx : ℝ → ℝ → ℝ := fun y τ ↦
    α * (a ^ 2 * f'' (a * y + b * τ) * h (c * y + d * τ) +
      2 * a * c * f' (a * y + b * τ) * h' (c * y + d * τ) +
      c ^ 2 * f (a * y + b * τ) * h'' (c * y + d * τ))
  set Wxt : ℝ → ℝ → ℝ := fun y τ ↦
    α * (a * b * f'' (a * y + b * τ) * h (c * y + d * τ) +
      (a * d + b * c) * f' (a * y + b * τ) * h' (c * y + d * τ) +
      c * d * f (a * y + b * τ) * h'' (c * y + d * τ))
  set Wxxx : ℝ → ℝ → ℝ := fun y τ ↦
    α * (a ^ 3 * f''' (a * y + b * τ) * h (c * y + d * τ) +
      3 * a ^ 2 * c * f'' (a * y + b * τ) * h' (c * y + d * τ) +
      3 * a * c ^ 2 * f' (a * y + b * τ) * h'' (c * y + d * τ) +
      c ^ 3 * f (a * y + b * τ) * h''' (c * y + d * τ))
  have hxl1 : ∀ y τ, HasDerivAt (fun z ↦ a * z + b * τ) a y := fun y τ ↦ by
    simpa using ((hasDerivAt_id' y).const_mul a).add_const (b * τ)
  have hxl2 : ∀ y τ, HasDerivAt (fun z ↦ c * z + d * τ) c y := fun y τ ↦ by
    simpa using ((hasDerivAt_id' y).const_mul c).add_const (d * τ)
  have htl1 : ∀ y τ, HasDerivAt (fun s ↦ a * y + b * s) b τ := fun y τ ↦ by
    simpa using ((hasDerivAt_id' τ).const_mul b).const_add (a * y)
  have htl2 : ∀ y τ, HasDerivAt (fun s ↦ c * y + d * s) d τ := fun y τ ↦ by
    simpa using ((hasDerivAt_id' τ).const_mul d).const_add (c * y)
  have hWx_at : ∀ y τ, S (a * y + b * τ) →
      HasDerivAt (fun z ↦ W z τ) (Wx y τ) y := fun y τ hyτ ↦ by
    convert (((hf1 _ hyτ).comp y (hxl1 y τ)).const_mul α).fun_mul
      ((hh1 _).comp y (hxl2 y τ)) using 1
    exacts [rfl, by dsimp only [Function.comp_def, Wx]; ring]
  have hWt_at : ∀ y τ, S (a * y + b * τ) →
      HasDerivAt (fun s ↦ W y s) (Wt y τ) τ := fun y τ hyτ ↦ by
    convert (((hf1 _ hyτ).comp τ (htl1 y τ)).const_mul α).fun_mul
      ((hh1 _).comp τ (htl2 y τ)) using 1
    exacts [rfl, by dsimp only [Function.comp_def, Wt]; ring]
  have hWxx_at : ∀ y τ, S (a * y + b * τ) →
      HasDerivAt (fun z ↦ Wx z τ) (Wxx y τ) y := fun y τ hyτ ↦ by
    convert ((((hf2 _ hyτ).comp y (hxl1 y τ)).const_mul a).fun_mul
      ((hh1 _).comp y (hxl2 y τ)) |>.fun_add
      ((((hf1 _ hyτ).comp y (hxl1 y τ)).const_mul c).fun_mul
      ((hh2 _).comp y (hxl2 y τ)))).const_mul α using 1
    exacts [rfl, by dsimp only [Function.comp_def, Wxx]; ring]
  have hWxt_t : HasDerivAt (fun s ↦ Wx x s) (Wxt x t) t := by
    convert ((((hf2 _ hS).comp t (htl1 x t)).const_mul a).fun_mul
      ((hh1 _).comp t (htl2 x t)) |>.fun_add
      ((((hf1 _ hS).comp t (htl1 x t)).const_mul c).fun_mul
      ((hh2 _).comp t (htl2 x t)))).const_mul α using 1
    exacts [rfl, by dsimp only [Function.comp_def, Wxt]; ring]
  have hWxt_x : HasDerivAt (fun y ↦ Wt y t) (Wxt x t) x := by
    convert ((((hf2 _ hS).comp x (hxl1 x t)).const_mul b).fun_mul
      ((hh1 _).comp x (hxl2 x t)) |>.fun_add
      ((((hf1 _ hS).comp x (hxl1 x t)).const_mul d).fun_mul
      ((hh2 _).comp x (hxl2 x t)))).const_mul α using 1
    exacts [rfl, by dsimp only [Function.comp_def, Wxt]; ring]
  have hWxxx_at : ∀ y τ, S (a * y + b * τ) →
      HasDerivAt (fun z ↦ Wxx z τ) (Wxxx y τ) y := fun y τ hyτ ↦ by
    convert (((((hf3 _ hyτ).comp y (hxl1 y τ)).const_mul (a ^ 2)).fun_mul
      ((hh1 _).comp y (hxl2 y τ)) |>.fun_add
      ((((hf2 _ hyτ).comp y (hxl1 y τ)).const_mul (2 * a * c)).fun_mul
      ((hh2 _).comp y (hxl2 y τ)))).fun_add
      ((((hf1 _ hyτ).comp y (hxl1 y τ)).const_mul (c ^ 2)).fun_mul
      ((hh3 _).comp y (hxl2 y τ)))).const_mul α using 1
    exacts [rfl, by dsimp only [Function.comp_def, Wxxx]; ring]
  have hF_x : ∀ y τ, S (a * y + b * τ) →
      HasDerivAt (fun z ↦ F (α * f (a * z + b * τ) * h (c * z + d * τ)))
        (Wx y τ / (1 + ε * W y τ ^ 2)) y := fun y τ hyτ ↦ by
    convert (hF y τ hyτ).comp y (hWx_at y τ hyτ) using 1
    exacts [rfl, by dsimp only [W]; ring]
  set Φ₁ : ℝ → ℝ := fun y ↦ Wx y t / (1 + ε * W y t ^ 2)
  set Φ₂ : ℝ → ℝ := fun y ↦
    (Wxx y t * (1 + ε * W y t ^ 2) - 2 * ε * W y t * Wx y t ^ 2) / (1 + ε * W y t ^ 2) ^ 2
  set Φ₃ : ℝ → ℝ := fun y ↦
    (Wxxx y t * (1 + ε * W y t ^ 2) ^ 2 - 6 * ε * W y t * Wx y t * Wxx y t * (1 + ε * W y t ^ 2) -
      2 * ε * Wx y t ^ 3 * (1 - 3 * ε * W y t ^ 2)) / (1 + ε * W y t ^ 2) ^ 3
  have hD_ne' : ∀ y τ, S (a * y + b * τ) → 1 + ε * W y τ ^ 2 ≠ 0 := hD_ne
  have hΦ₁_at : ∀ y, S (a * y + b * t) → HasDerivAt Φ₁ (Φ₂ y) y := fun y hy ↦ by
    have hden : HasDerivAt (fun z ↦ 1 + ε * W z t ^ 2) (2 * ε * W y t * Wx y t) y := by
      convert ((((hWx_at y t hy).pow 2).const_mul ε).const_add 1) using 1; ring
    convert (hWxx_at y t hy).div hden (hD_ne' y t hy) using 1
    dsimp only [Φ₂]; field_simp [hD_ne' y t hy]
  have hΦ₂_at : ∀ y, S (a * y + b * t) → HasDerivAt Φ₂ (Φ₃ y) y := fun y hy ↦ by
    have hW1 := hWx_at y t hy
    have hD1 : HasDerivAt (fun z ↦ 1 + ε * W z t ^ 2) (2 * ε * W y t * Wx y t) y := by
      convert (((hW1.pow 2).const_mul ε).const_add 1) using 1; ring
    have hnum : HasDerivAt (fun z ↦ Wxx z t * (1 + ε * W z t ^ 2) - 2 * ε * W z t * Wx z t ^ 2)
        (Wxxx y t * (1 + ε * W y t ^ 2) + Wxx y t * (2 * ε * W y t * Wx y t) -
          (2 * ε * Wx y t * Wx y t ^ 2 + 2 * ε * W y t * (2 * Wx y t * Wxx y t))) y := by
      convert ((hWxxx_at y t hy).mul hD1).sub
        ((hW1.const_mul (2 * ε)).mul ((hWxx_at y t hy).pow 2)) using 1
      simp only [Pi.pow_apply]; ring
    convert hnum.div (hD1.pow 2) (pow_ne_zero 2 (hD_ne' y t hy)) using 1
    dsimp only [Φ₃]; simp only [Pi.pow_apply]; field_simp [hD_ne' y t hy]; ring
  have hSx_ev : ∀ z, S (a * z + b * t) → ∀ᶠ y in 𝓝 z, S (a * y + b * t) := fun z hz ↦
    ((continuous_const.mul continuous_id).add continuous_const).continuousAt.eventually
      (hS_open _ hz)
  have hSt_ev : ∀ᶠ s in 𝓝 t, S (a * x + b * s) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually
      (hS_open _ hS)
  have hu_t : deriv (fun τ ↦ u x τ) t =
      κ * ((Wxt x t * (1 + ε * W x t ^ 2) - 2 * ε * W x t * Wx x t * Wt x t) /
        (1 + ε * W x t ^ 2) ^ 2) := by
    have hev : (fun τ ↦ u x τ) =ᶠ[𝓝 t] fun τ ↦ κ * (Wx x τ / (1 + ε * W x τ ^ 2)) := by
      filter_upwards [hSt_ev] with τ hτ; dsimp only [u]; rw [(hF_x x τ hτ).deriv]
    rw [hev.deriv_eq]
    have hD1 : HasDerivAt (fun s ↦ 1 + ε * W x s ^ 2) (2 * ε * W x t * Wt x t) t := by
      convert ((((hWt_at x t hS).pow 2).const_mul ε).const_add 1) using 1; ring
    convert ((hWxt_t.div hD1 (hD_ne' x t hS)).const_mul κ).deriv using 1; field_simp [hD_ne' x t hS]
  have hu_x : deriv (fun z ↦ u z t) x = κ * Φ₂ x := by
    have hev : (fun z ↦ u z t) =ᶠ[𝓝 x] fun z ↦ κ * Φ₁ z := by
      filter_upwards [hSx_ev x hS] with z hz; dsimp only [u, Φ₁]; rw [(hF_x z t hz).deriv]
    rw [hev.deriv_eq, ((hΦ₁_at x hS).const_mul κ).deriv]
  have hΦ₃_diff : DifferentiableAt ℝ Φ₃ x := by
    have hW1 := (hWx_at x t hS).differentiableAt
    have hW2 := (hWxx_at x t hS).differentiableAt
    have hW3 := (hWxxx_at x t hS).differentiableAt
    have hW4 := differentiableAt_Wxxx (α := α) (c := c) (d := d)
      hS_open hf1 hf2 hh1 hh2 hh3 hf_d2 hf_d3 hh_d3 hS
    have hden_d : DifferentiableAt ℝ (fun y ↦ 1 + ε * W y t ^ 2) x :=
      (differentiableAt_const (1 : ℝ)).fun_add ((hW1.fun_pow 2).const_mul ε)
    exact (((hW4.fun_mul (hden_d.fun_pow 2)).fun_sub
        (((((differentiableAt_const (6 * ε : ℝ)).fun_mul hW1).fun_mul hW2).fun_mul hW3).fun_mul
          hden_d)).fun_sub
        (((differentiableAt_const (2 * ε : ℝ)).fun_mul (hW2.fun_pow 3)).fun_mul
          ((differentiableAt_const (1 : ℝ)).fun_sub ((hW1.fun_pow 2).const_mul (3 * ε))))).div
      (hden_d.fun_pow 3) (pow_ne_zero 3 (hD_ne' x t hS))
  have hu_xxx : deriv (deriv (deriv (fun z ↦ u z t))) x = κ * deriv Φ₃ x := by
    have hev1 : deriv (fun z ↦ u z t) =ᶠ[𝓝 x] fun z ↦ κ * Φ₂ z := by
      filter_upwards [hSx_ev x hS] with z hz
      have hev0 : (fun y ↦ u y t) =ᶠ[𝓝 z] fun y ↦ κ * Φ₁ y := by
        filter_upwards [hSx_ev z hz] with y hy; dsimp only [u, Φ₁]; rw [(hF_x y t hy).deriv]
      rw [hev0.deriv_eq, ((hΦ₁_at z hz).const_mul κ).deriv]
    have hev2 : deriv (deriv (fun z ↦ u z t)) =ᶠ[𝓝 x] fun z ↦ κ * Φ₃ z := by
      filter_upwards [hSx_ev x hS, hev1.eventuallyEq_nhds] with z hz h1z
      rw [h1z.deriv_eq, ((hΦ₂_at z hz).const_mul κ).deriv]
    rw [hev2.deriv_eq, deriv_const_mul κ hΦ₃_diff]
  have hΨ_zero : ∀ y, S (a * y + b * t) →
      Wt y t / (1 + ε * W y t ^ 2) + Φ₃ y + 8 * ε * Φ₁ y ^ 3 = 0 := by
    intro y hy; dsimp only [Φ₁, Φ₃, W, Wx, Wt, Wxx, Wxxx]
    set ξ := a * y + b * t; set η := c * y + d * t
    set D := 1 + ε * (α * f ξ * h η) ^ 2
    have hD_pos : D ≠ 0 := hD_ne y t hy
    have hfsq3 : f' ξ ^ 3 = f' ξ * (P₀ + P₂ * f ξ ^ 2 + P₄ * f ξ ^ 4) := by
      rw [show f' ξ ^ 3 = f' ξ * f' ξ ^ 2 by ring, hf_sq ξ hy]
    have hhsq3 : h' η ^ 3 = h' η * (Q₀ + Q₂ * h η ^ 2 + Q₄ * h η ^ 4) := by
      rw [show h' η ^ 3 = h' η * h' η ^ 2 by ring, hh_sq η]
    field_simp [hD_pos]; dsimp only [D]
    rw [hf_d2 ξ hy, hf_d3 ξ hy, hh_d2 η, hh_d3 η, hb, hd]
    ring_nf; simp only [hf_sq ξ hy, hh_sq η, hfsq3, hhsq3]; ring_nf
    linear_combination
      (6 * α * (a * f' ξ * h η ^ 3 + c * f ξ * h' η * h η ^ 2) *
        (1 + ε * α ^ 2 * f ξ ^ 2 * h η ^ 2)) * hα₁ +
      (6 * α * (c * f ξ ^ 3 * h' η + a * f' ξ * h η * f ξ ^ 2) *
        (1 + ε * α ^ 2 * f ξ ^ 2 * h η ^ 2)) * hα₂
  have hΨ_deriv :
      (Wxt x t * (1 + ε * W x t ^ 2) - 2 * ε * W x t * Wx x t * Wt x t) /
          (1 + ε * W x t ^ 2) ^ 2 +
        deriv Φ₃ x + 24 * ε * Φ₁ x ^ 2 * Φ₂ x = 0 := by
    have hD1 : HasDerivAt (fun y ↦ 1 + ε * W y t ^ 2) (2 * ε * W x t * Wx x t) x := by
      convert ((((hWx_at x t hS).pow 2).const_mul ε).const_add 1) using 1; ring
    have ht_term : HasDerivAt (fun y ↦ Wt y t / (1 + ε * W y t ^ 2))
        ((Wxt x t * (1 + ε * W x t ^ 2) - 2 * ε * W x t * Wx x t * Wt x t) /
          (1 + ε * W x t ^ 2) ^ 2) x := by
      convert hWxt_x.div hD1 (hD_ne' x t hS) using 1; field_simp [hD_ne' x t hS]
    have hc_term : HasDerivAt (fun y ↦ 8 * ε * Φ₁ y ^ 3) (24 * ε * Φ₁ x ^ 2 * Φ₂ x) x := by
      convert (((hΦ₁_at x hS).pow 3).const_mul (8 * ε)) using 1; ring
    have hev0 : (fun y ↦ Wt y t / (1 + ε * W y t ^ 2) + Φ₃ y + 8 * ε * Φ₁ y ^ 3) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hSx_ev x hS] with y hy; exact hΨ_zero y hy
    exact ((ht_term.add hΦ₃_diff.hasDerivAt).add hc_term).unique
      (hasDerivAt_const x (0 : ℝ) |>.congr_of_eventuallyEq hev0)
  have hu_here : u x t = κ * Φ₁ x := by dsimp only [u, Φ₁]; rw [(hF_x x t hS).deriv]
  have hu_neg : u (-x) (-t) = -(σ₁ * σ₂) * u x t := by
    have hSneg : S (a * -x + b * -t) := by
      rw [show a * -x + b * -t = -(a * x + b * t) by ring]; exact hS_neg _ hS
    have hu_there : u (-x) (-t) = κ * (Wx (-x) (-t) / (1 + ε * W (-x) (-t) ^ 2)) := by
      dsimp only [u]; rw [(hF_x (-x) (-t) hSneg).deriv]
    have hf'_neg : f' (-(a * x + b * t)) = -σ₁ * f' (a * x + b * t) := by
      have hd_lhs : HasDerivAt (fun ξ ↦ f (-ξ)) (-f' (-(a * x + b * t))) (a * x + b * t) :=
        ((hf1 _ (hS_neg _ hS)).comp (a * x + b * t) (hasDerivAt_neg _)).congr_deriv (by ring)
      rw [show (fun ξ ↦ f (-ξ)) = fun ξ ↦ σ₁ * f ξ from funext hf_par] at hd_lhs
      linarith [hd_lhs.unique ((hf1 _ hS).const_mul σ₁)]
    have hh'_neg : h' (-(c * x + d * t)) = -σ₂ * h' (c * x + d * t) := by
      have hd_lhs : HasDerivAt (fun η ↦ h (-η)) (-h' (-(c * x + d * t))) (c * x + d * t) :=
        ((hh1 _).comp (c * x + d * t) (hasDerivAt_neg _)).congr_deriv (by ring)
      rw [show (fun η ↦ h (-η)) = fun η ↦ σ₂ * h η from funext hh_par] at hd_lhs
      linarith [hd_lhs.unique ((hh1 _).const_mul σ₂)]
    have hW_neg : W (-x) (-t) = (σ₁ * σ₂) * W x t := by
      dsimp only [W]; rw [show a * -x + b * -t = -(a * x + b * t) by ring,
        show c * -x + d * -t = -(c * x + d * t) by ring, hf_par, hh_par]; ring
    have hWx_neg : Wx (-x) (-t) = -(σ₁ * σ₂) * Wx x t := by
      dsimp only [Wx]; rw [show a * -x + b * -t = -(a * x + b * t) by ring,
        show c * -x + d * -t = -(c * x + d * t) by ring, hf_par, hh_par, hf'_neg, hh'_neg]; ring
    have hsq : ((σ₁ * σ₂) * W x t) ^ 2 = W x t ^ 2 := by rw [mul_pow, mul_pow, hσ₁, hσ₂]; ring
    rw [hu_here, hu_there, hW_neg, hWx_neg, hsq]; ring
  have hκ_sq : g * (-(σ₁ * σ₂)) * κ ^ 2 = 4 * ε := by
    have hg0 : g ≠ 0 := fun h0 ↦ by simp [h0] at hg
    have hσ₁0 : σ₁ ≠ 0 := fun h0 ↦ by simp [h0] at hσ₁
    have hσ₂0 : σ₂ ≠ 0 := fun h0 ↦ by simp [h0] at hσ₂
    have hε0 : ε ≠ 0 := fun h0 ↦ by simp [h0] at hε
    dsimp only [κ]; rw [neg_sq, div_pow, sq_sqrt hg.le]
    field_simp [hg0, hσ₁0, hσ₂0, hε0]; linear_combination -4 * hε
  rw [hu_t, hu_xxx, hu_x, hu_neg, hu_here]
  linear_combination κ * hΨ_deriv + 6 * Φ₁ x ^ 2 * Φ₂ x * κ * hκ_sq

private lemma isUncoupledNonlocalMKdV_inv_trig_prod_entire
    {F : ℝ → ℝ} {f f' f'' f''' h h' h'' h''' : ℝ → ℝ}
    {P₀ P₂ P₄ Q₀ Q₂ Q₄ σ₁ σ₂ ε α a b c d g : ℝ}
    (hε : ε ^ 2 = 1)
    (hD_ne : ∀ y τ, 1 + ε * (α * f (a * y + b * τ) * h (c * y + d * τ)) ^ 2 ≠ 0)
    (hF : ∀ y τ,
      HasDerivAt F (1 / (1 + ε * (α * f (a * y + b * τ) * h (c * y + d * τ)) ^ 2))
        (α * f (a * y + b * τ) * h (c * y + d * τ)))
    (hf1 : ∀ ξ : ℝ, HasDerivAt f (f' ξ) ξ)
    (hf2 : ∀ ξ : ℝ, HasDerivAt f' (f'' ξ) ξ)
    (hf3 : ∀ ξ : ℝ, HasDerivAt f'' (f''' ξ) ξ)
    (hh1 : ∀ η : ℝ, HasDerivAt h (h' η) η) (hh2 : ∀ η : ℝ, HasDerivAt h' (h'' η) η)
    (hh3 : ∀ η : ℝ, HasDerivAt h'' (h''' η) η)
    (hf_sq : ∀ ξ : ℝ, f' ξ ^ 2 = P₀ + P₂ * f ξ ^ 2 + P₄ * f ξ ^ 4)
    (hf_d2 : ∀ ξ : ℝ, f'' ξ = P₂ * f ξ + 2 * P₄ * f ξ ^ 3)
    (hf_d3 : ∀ ξ : ℝ, f''' ξ = f' ξ * (P₂ + 6 * P₄ * f ξ ^ 2))
    (hh_sq : ∀ η : ℝ, h' η ^ 2 = Q₀ + Q₂ * h η ^ 2 + Q₄ * h η ^ 4)
    (hh_d2 : ∀ η : ℝ, h'' η = Q₂ * h η + 2 * Q₄ * h η ^ 3)
    (hh_d3 : ∀ η : ℝ, h''' η = h' η * (Q₂ + 6 * Q₄ * h η ^ 2))
    (hf_par : ∀ ξ : ℝ, f (-ξ) = σ₁ * f ξ) (hh_par : ∀ η : ℝ, h (-η) = σ₂ * h η)
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (hg : 0 < g * (-(σ₁ * σ₂)) * ε)
    (hb : b = -a * (a ^ 2 * P₂ + 3 * c ^ 2 * Q₂))
    (hd : d = -c * (3 * a ^ 2 * P₂ + c ^ 2 * Q₂))
    (hα₁ : ε * α ^ 2 * a ^ 2 * P₀ = -c ^ 2 * Q₄)
    (hα₂ : ε * α ^ 2 * c ^ 2 * Q₀ = -a ^ 2 * P₄) :
    IsUncoupledNonlocalMKdV g (fun x t ↦ -(2 / √(g * (-(σ₁ * σ₂)) * ε)) *
      deriv (fun y ↦ F (α * f (a * y + b * t) * h (c * y + d * t))) x) := by
  set κ : ℝ := -(2 / √(g * (-(σ₁ * σ₂)) * ε))
  set W : ℝ → ℝ → ℝ := fun y τ ↦ α * f (a * y + b * τ) * h (c * y + d * τ)
  set Wx : ℝ → ℝ → ℝ := fun y τ ↦
    α * (a * f' (a * y + b * τ) * h (c * y + d * τ) +
      c * f (a * y + b * τ) * h' (c * y + d * τ))
  set Wt : ℝ → ℝ → ℝ := fun y τ ↦
    α * (b * f' (a * y + b * τ) * h (c * y + d * τ) +
      d * f (a * y + b * τ) * h' (c * y + d * τ))
  set Wxx : ℝ → ℝ → ℝ := fun y τ ↦
    α * (a ^ 2 * f'' (a * y + b * τ) * h (c * y + d * τ) +
      2 * a * c * f' (a * y + b * τ) * h' (c * y + d * τ) +
      c ^ 2 * f (a * y + b * τ) * h'' (c * y + d * τ))
  set Wxt : ℝ → ℝ → ℝ := fun y τ ↦
    α * (a * b * f'' (a * y + b * τ) * h (c * y + d * τ) +
      (a * d + b * c) * f' (a * y + b * τ) * h' (c * y + d * τ) +
      c * d * f (a * y + b * τ) * h'' (c * y + d * τ))
  set Wxxx : ℝ → ℝ → ℝ := fun y τ ↦
    α * (a ^ 3 * f''' (a * y + b * τ) * h (c * y + d * τ) +
      3 * a ^ 2 * c * f'' (a * y + b * τ) * h' (c * y + d * τ) +
      3 * a * c ^ 2 * f' (a * y + b * τ) * h'' (c * y + d * τ) +
      c ^ 3 * f (a * y + b * τ) * h''' (c * y + d * τ))
  have hxl1 : ∀ y τ, HasDerivAt (fun z ↦ a * z + b * τ) a y := fun y τ ↦ by
    simpa using ((hasDerivAt_id' y).const_mul a).add_const (b * τ)
  have hxl2 : ∀ y τ, HasDerivAt (fun z ↦ c * z + d * τ) c y := fun y τ ↦ by
    simpa using ((hasDerivAt_id' y).const_mul c).add_const (d * τ)
  have htl1 : ∀ y τ, HasDerivAt (fun s ↦ a * y + b * s) b τ := fun y τ ↦ by
    simpa using ((hasDerivAt_id' τ).const_mul b).const_add (a * y)
  have htl2 : ∀ y τ, HasDerivAt (fun s ↦ c * y + d * s) d τ := fun y τ ↦ by
    simpa using ((hasDerivAt_id' τ).const_mul d).const_add (c * y)
  have hWx_at : ∀ y τ, HasDerivAt (fun z ↦ W z τ) (Wx y τ) y := fun y τ ↦ by
    convert (((hf1 _).comp y (hxl1 y τ)).const_mul α).fun_mul
      ((hh1 _).comp y (hxl2 y τ)) using 1
    exacts [rfl, by dsimp only [Function.comp_def, Wx]; ring]
  have hWt_at : ∀ y τ, HasDerivAt (fun s ↦ W y s) (Wt y τ) τ := fun y τ ↦ by
    convert (((hf1 _).comp τ (htl1 y τ)).const_mul α).fun_mul
      ((hh1 _).comp τ (htl2 y τ)) using 1
    exacts [rfl, by dsimp only [Function.comp_def, Wt]; ring]
  have hWxx_at : ∀ y τ, HasDerivAt (fun z ↦ Wx z τ) (Wxx y τ) y := fun y τ ↦ by
    convert ((((hf2 _).comp y (hxl1 y τ)).const_mul a).fun_mul
      ((hh1 _).comp y (hxl2 y τ)) |>.fun_add
      ((((hf1 _).comp y (hxl1 y τ)).const_mul c).fun_mul
      ((hh2 _).comp y (hxl2 y τ)))).const_mul α using 1
    exacts [rfl, by dsimp only [Function.comp_def, Wxx]; ring]
  have hWxt_t : ∀ y τ, HasDerivAt (fun s ↦ Wx y s) (Wxt y τ) τ := fun y τ ↦ by
    convert ((((hf2 _).comp τ (htl1 y τ)).const_mul a).fun_mul
      ((hh1 _).comp τ (htl2 y τ)) |>.fun_add
      ((((hf1 _).comp τ (htl1 y τ)).const_mul c).fun_mul
      ((hh2 _).comp τ (htl2 y τ)))).const_mul α using 1
    exacts [rfl, by dsimp only [Function.comp_def, Wxt]; ring]
  have hWxxx_at : ∀ y τ, HasDerivAt (fun z ↦ Wxx z τ) (Wxxx y τ) y := fun y τ ↦ by
    convert (((((hf3 _).comp y (hxl1 y τ)).const_mul (a ^ 2)).fun_mul
      ((hh1 _).comp y (hxl2 y τ)) |>.fun_add
      ((((hf2 _).comp y (hxl1 y τ)).const_mul (2 * a * c)).fun_mul
      ((hh2 _).comp y (hxl2 y τ)))).fun_add
      ((((hf1 _).comp y (hxl1 y τ)).const_mul (c ^ 2)).fun_mul
      ((hh3 _).comp y (hxl2 y τ)))).const_mul α using 1
    exacts [rfl, by dsimp only [Function.comp_def, Wxxx]; ring]
  have hF_x : ∀ y τ,
      HasDerivAt (fun z ↦ F (α * f (a * z + b * τ) * h (c * z + d * τ)))
        (Wx y τ / (1 + ε * W y τ ^ 2)) y := fun y τ ↦ by
    convert (hF y τ).comp y (hWx_at y τ) using 1
    exacts [rfl, by dsimp only [W]; ring]
  let Φ₁ : ℝ → ℝ → ℝ := fun y τ ↦ Wx y τ / (1 + ε * W y τ ^ 2)
  let Φ₂ : ℝ → ℝ → ℝ := fun y τ ↦
    (Wxx y τ * (1 + ε * W y τ ^ 2) - 2 * ε * W y τ * Wx y τ ^ 2) / (1 + ε * W y τ ^ 2) ^ 2
  let Φ₃ : ℝ → ℝ → ℝ := fun y τ ↦
    (Wxxx y τ * (1 + ε * W y τ ^ 2) ^ 2 -
      6 * ε * W y τ * Wx y τ * Wxx y τ * (1 + ε * W y τ ^ 2) -
      2 * ε * Wx y τ ^ 3 * (1 - 3 * ε * W y τ ^ 2)) / (1 + ε * W y τ ^ 2) ^ 3
  have hD_ne' : ∀ y τ, 1 + ε * W y τ ^ 2 ≠ 0 := hD_ne
  have hΦ₁_x : ∀ y τ, HasDerivAt (fun z ↦ Φ₁ z τ) (Φ₂ y τ) y := fun y τ ↦ by
    have hden : HasDerivAt (fun z ↦ 1 + ε * W z τ ^ 2) (2 * ε * W y τ * Wx y τ) y := by
      convert ((((hWx_at y τ).pow 2).const_mul ε).const_add 1) using 1; ring
    convert (hWxx_at y τ).div hden (hD_ne' y τ) using 1
    dsimp only [Φ₂]; field_simp [hD_ne' y τ]
  have hΦ₂_x : ∀ y τ, HasDerivAt (fun z ↦ Φ₂ z τ) (Φ₃ y τ) y := fun y τ ↦ by
    have hW1 := hWx_at y τ
    have hD1 : HasDerivAt (fun z ↦ 1 + ε * W z τ ^ 2) (2 * ε * W y τ * Wx y τ) y := by
      convert (((hW1.pow 2).const_mul ε).const_add 1) using 1; ring
    have hnum : HasDerivAt (fun z ↦ Wxx z τ * (1 + ε * W z τ ^ 2) - 2 * ε * W z τ * Wx z τ ^ 2)
        (Wxxx y τ * (1 + ε * W y τ ^ 2) + Wxx y τ * (2 * ε * W y τ * Wx y τ) -
          (2 * ε * Wx y τ * Wx y τ ^ 2 + 2 * ε * W y τ * (2 * Wx y τ * Wxx y τ))) y := by
      convert ((hWxxx_at y τ).mul hD1).sub
        ((hW1.const_mul (2 * ε)).mul ((hWxx_at y τ).pow 2)) using 1
      simp only [Pi.pow_apply]; ring
    convert hnum.div (hD1.pow 2) (pow_ne_zero 2 (hD_ne' y τ)) using 1
    dsimp only [Φ₃]; simp only [Pi.pow_apply]; field_simp [hD_ne' y τ]; ring
  have hu_eq : ∀ y τ, κ * deriv (fun z ↦ F (α * f (a * z + b * τ) * h (c * z + d * τ))) y =
      κ * Φ₁ y τ := fun y τ ↦ by
    dsimp only [Φ₁]; rw [(hF_x y τ).deriv]
  have hu_x_eq : ∀ τ : ℝ,
      deriv (fun y ↦ κ * deriv (fun z ↦ F (α * f (a * z + b * τ) * h (c * z + d * τ))) y) =
        fun y ↦ κ * Φ₂ y τ := fun τ ↦ by
    ext y
    rw [show (fun z ↦ κ * deriv (fun w ↦ F (α * f (a * w + b * τ) * h (c * w + d * τ))) z) =
        fun z ↦ κ * Φ₁ z τ from funext fun z ↦ hu_eq z τ]
    exact ((hΦ₁_x y τ).const_mul κ).deriv
  have hu_xx_eq : ∀ τ : ℝ,
      deriv (deriv (fun y ↦ κ *
        deriv (fun z ↦ F (α * f (a * z + b * τ) * h (c * z + d * τ))) y)) =
        fun y ↦ κ * Φ₃ y τ := fun τ ↦ by
    ext y; rw [hu_x_eq τ]; exact ((hΦ₂_x y τ).const_mul κ).deriv
  refine ⟨fun x τ ↦ ?_, fun τ y ↦ ?_, fun τ y ↦ ?_, fun τ y ↦ ?_, fun x t ↦ ?_⟩
  · rw [show (fun s ↦ κ * deriv (fun z ↦ F (α * f (a * z + b * s) * h (c * z + d * s))) x) =
        fun s ↦ κ * Φ₁ x s from funext fun s ↦ hu_eq x s]
    have hD1 : HasDerivAt (fun s ↦ 1 + ε * W x s ^ 2) (2 * ε * W x τ * Wt x τ) τ := by
      convert ((((hWt_at x τ).pow 2).const_mul ε).const_add 1) using 1; ring
    exact (((hWxt_t x τ).div hD1 (hD_ne x τ)).const_mul κ).differentiableAt
  · rw [show (fun z ↦ κ * deriv (fun w ↦ F (α * f (a * w + b * τ) * h (c * w + d * τ))) z) =
        fun z ↦ κ * Φ₁ z τ from funext fun z ↦ hu_eq z τ]
    exact ((hΦ₁_x y τ).const_mul κ).differentiableAt
  · rw [hu_x_eq τ]; exact ((hΦ₂_x y τ).const_mul κ).differentiableAt
  · rw [hu_xx_eq τ]
    have hW1 := (hWx_at y τ).differentiableAt
    have hW2 := (hWxx_at y τ).differentiableAt
    have hW3 := (hWxxx_at y τ).differentiableAt
    have hW4 : DifferentiableAt ℝ (fun z ↦ Wxxx z τ) y :=
      differentiableAt_Wxxx (S := fun _ ↦ True) (fun _ _ ↦ Eventually.of_forall fun _ ↦ trivial)
        (fun ξ _ ↦ hf1 ξ) (fun ξ _ ↦ hf2 ξ) hh1 hh2 hh3
        (fun ξ _ ↦ hf_d2 ξ) (fun ξ _ ↦ hf_d3 ξ) hh_d3 trivial
    have hden_d : DifferentiableAt ℝ (fun z ↦ 1 + ε * W z τ ^ 2) y :=
      (differentiableAt_const (1 : ℝ)).fun_add ((hW1.fun_pow 2).const_mul ε)
    exact ((((hW4.fun_mul (hden_d.fun_pow 2)).fun_sub
        (((((differentiableAt_const (6 * ε : ℝ)).fun_mul hW1).fun_mul hW2).fun_mul hW3).fun_mul
          hden_d)).fun_sub
        (((differentiableAt_const (2 * ε : ℝ)).fun_mul (hW2.fun_pow 3)).fun_mul
          ((differentiableAt_const (1 : ℝ)).fun_sub ((hW1.fun_pow 2).const_mul (3 * ε))))).div
      (hden_d.fun_pow 3) (pow_ne_zero 3 (hD_ne y τ))).const_mul κ
  · exact isUncoupledNonlocalMKdV_inv_trig_prod (S := fun _ ↦ True)
      (fun _ _ ↦ Eventually.of_forall fun _ ↦ trivial) (fun _ _ ↦ trivial)
      hε (fun y τ _ ↦ hD_ne y τ) (fun y τ _ ↦ hF y τ)
      (fun ξ _ ↦ hf1 ξ) (fun ξ _ ↦ hf2 ξ) (fun ξ _ ↦ hf3 ξ) hh1 hh2 hh3
      (fun ξ _ ↦ hf_sq ξ) (fun ξ _ ↦ hf_d2 ξ) (fun ξ _ ↦ hf_d3 ξ) hh_sq hh_d2 hh_d3
      hf_par hh_par hσ₁ hσ₂ hg hb hd hα₁ hα₂ trivial

private lemma isUncoupledNonlocalMKdV_arctan_prod_entire
    {f f' f'' f''' h h' h'' h''' : ℝ → ℝ}
    {P₀ P₂ P₄ Q₀ Q₂ Q₄ σ₁ σ₂ α a b c d g : ℝ}
    (hf1 : ∀ ξ : ℝ, HasDerivAt f (f' ξ) ξ) (hf2 : ∀ ξ : ℝ, HasDerivAt f' (f'' ξ) ξ)
    (hf3 : ∀ ξ : ℝ, HasDerivAt f'' (f''' ξ) ξ) (hh1 : ∀ η : ℝ, HasDerivAt h (h' η) η)
    (hh2 : ∀ η : ℝ, HasDerivAt h' (h'' η) η) (hh3 : ∀ η : ℝ, HasDerivAt h'' (h''' η) η)
    (hf_sq : ∀ ξ : ℝ, f' ξ ^ 2 = P₀ + P₂ * f ξ ^ 2 + P₄ * f ξ ^ 4)
    (hf_d2 : ∀ ξ : ℝ, f'' ξ = P₂ * f ξ + 2 * P₄ * f ξ ^ 3)
    (hf_d3 : ∀ ξ : ℝ, f''' ξ = f' ξ * (P₂ + 6 * P₄ * f ξ ^ 2))
    (hh_sq : ∀ η : ℝ, h' η ^ 2 = Q₀ + Q₂ * h η ^ 2 + Q₄ * h η ^ 4)
    (hh_d2 : ∀ η : ℝ, h'' η = Q₂ * h η + 2 * Q₄ * h η ^ 3)
    (hh_d3 : ∀ η : ℝ, h''' η = h' η * (Q₂ + 6 * Q₄ * h η ^ 2))
    (hf_par : ∀ ξ : ℝ, f (-ξ) = σ₁ * f ξ) (hh_par : ∀ η : ℝ, h (-η) = σ₂ * h η)
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (hg : 0 < g * (-(σ₁ * σ₂)))
    (hb : b = -a * (a ^ 2 * P₂ + 3 * c ^ 2 * Q₂))
    (hd : d = -c * (3 * a ^ 2 * P₂ + c ^ 2 * Q₂))
    (hα₁ : α ^ 2 * a ^ 2 * P₀ = -c ^ 2 * Q₄) (hα₂ : α ^ 2 * c ^ 2 * Q₀ = -a ^ 2 * P₄) :
    IsUncoupledNonlocalMKdV g (fun x t ↦ -(2 / √(g * (-(σ₁ * σ₂)))) *
      deriv (fun y ↦ Real.arctan (α * f (a * y + b * t) * h (c * y + d * t))) x) := by
  simpa only [mul_one, one_mul] using isUncoupledNonlocalMKdV_inv_trig_prod_entire
    (F := Real.arctan) (ε := 1) (by norm_num) (fun _ _ ↦ by positivity)
    (fun _ _ ↦ by convert Real.hasDerivAt_arctan _ using 1; ring)
    hf1 hf2 hf3 hh1 hh2 hh3 hf_sq hf_d2 hf_d3 hh_sq hh_d2 hh_d3
    hf_par hh_par hσ₁ hσ₂ (by linarith) hb hd (by linarith) (by linarith)

/-- **Appendix B, Solution XI** (The Bion Solution, Eqs. `(4.27)`–`(4.28)` with `a₀ = c₀ = 0`):
`u(x,t) = -(2 / √g) ∂_x arctan(c sin(a x + b t) / (a cosh(c x + d t)))` solves
`IsUncoupledNonlocalMKdV g u` when `g > 0`, `a ≠ 0`, `b = a(a² - 3 c²)`, and `d = c(3 a² - c²)`. -/
theorem appendixBSolutionXI_isUncoupledNonlocalMKdV {g a b c d : ℝ}
    (hg : 0 < g) (ha : a ≠ 0) (hb : b = a * (a ^ 2 - 3 * c ^ 2))
    (hd : d = c * (3 * a ^ 2 - c ^ 2)) :
    IsUncoupledNonlocalMKdV g
      (fun x t ↦ -(2 / √g) *
        deriv (fun y ↦ Real.arctan (c * sin (a * y + b * t) / (a * cosh (c * y + d * t)))) x) := by
  rw [show (fun y τ ↦ -(2 / √g) *
      deriv (fun z ↦ Real.arctan (c * sin (a * z + b * τ) / (a * cosh (c * z + d * τ)))) y) =
    fun y τ ↦ -(2 / √(g * -((-1) * 1))) *
      deriv (fun z ↦ Real.arctan ((c / a) * sin (a * z + b * τ) *
        (1 / cosh (c * z + d * τ)))) y by
    ext y τ; rw [show g * -((-1 : ℝ) * 1) = g by ring]; congr 2; ext z; congr 1; ring]
  exact isUncoupledNonlocalMKdV_arctan_prod_entire
    (f := sin) (f' := cos) (f'' := fun ξ ↦ -sin ξ) (f''' := fun ξ ↦ -cos ξ)
    (h := fun η ↦ 1 / cosh η) (h' := fun η ↦ -sinh η / cosh η ^ 2)
    (h'' := fun η ↦ (cosh η ^ 2 - 2) / cosh η ^ 3)
    (h''' := fun η ↦ sinh η * (6 - cosh η ^ 2) / cosh η ^ 4)
    (P₀ := 1) (P₂ := -1) (P₄ := 0) (Q₀ := 0) (Q₂ := 1) (Q₄ := -1) (σ₁ := -1) (σ₂ := 1)
    (α := c / a) hasDerivAt_sin hasDerivAt_cos (fun ξ ↦ by convert (hasDerivAt_sin ξ).neg using 1)
    hasDerivAt_inv_cosh
    (fun η ↦ by
      have hc : cosh η ≠ 0 := (cosh_pos η).ne'
      convert ((hasDerivAt_sinh η).neg).div ((hasDerivAt_cosh η).pow 2) (pow_ne_zero 2 hc) using 1
      simp only [Pi.neg_apply, Pi.pow_apply, Nat.add_one_sub_one, pow_one]
      field_simp [hc]; rw [show sinh η ^ 2 = cosh η ^ 2 - 1 by linarith [cosh_sq_sub_sinh_sq η]]
      ring)
    (fun η ↦ by
      have hc : cosh η ≠ 0 := (cosh_pos η).ne'
      have hnum : HasDerivAt (fun x ↦ cosh x ^ 2 - 2) (2 * cosh η * sinh η) η := by
        convert ((hasDerivAt_cosh η).pow 2).sub_const 2 using 1; ring
      convert hnum.div ((hasDerivAt_cosh η).pow 3) (pow_ne_zero 3 hc) using 1
      simp only [Pi.pow_apply]; field_simp [hc]; ring)
    (fun ξ ↦ by linear_combination sin_sq_add_cos_sq ξ) (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun η ↦ by
      have hch : cosh η ≠ 0 := (cosh_pos η).ne'; field_simp [hch]
      rw [show sinh η ^ 2 = cosh η ^ 2 - 1 by linarith [cosh_sq_sub_sinh_sq η]]; ring)
    (fun η ↦ by have hch : cosh η ≠ 0 := (cosh_pos η).ne'; field_simp [hch]; ring)
    (fun η ↦ by have hch : cosh η ≠ 0 := (cosh_pos η).ne'; field_simp [hch]; ring)
    (fun ξ ↦ by simp [sin_neg]) (fun η ↦ by simp [cosh_neg])
    (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by field_simp [ha]) (by ring)

/-- Non-vacuity witness for **Appendix B, Solution XI** at `g = 1, a = 1, c = 1, b = -2, d = 2`. -/
theorem appendixBSolutionXI_exists :
    ∃ g a b c d : ℝ, 0 < g ∧ a ≠ 0 ∧ c ≠ 0 ∧
      IsUncoupledNonlocalMKdV g
        (fun x t ↦ -(2 / √g) *
          deriv (fun y ↦ Real.arctan (c * sin (a * y + b * t) / (a * cosh (c * y + d * t)))) x) :=
  ⟨1, 1, -2, 1, 2, by norm_num, by norm_num, by norm_num,
    appendixBSolutionXI_isUncoupledNonlocalMKdV (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩

/-- **Appendix B, Solution XII** (Periodic Generalization of the Bion Solution,
Eqs. `(4.29)`–`(4.30)` with `a₀ = c₀ = 0`):
`u(x,t) = -(2 / √g) ∂_x arctan(α sn(a x + b t, k₁) dn(c x + d t, k₂))` solves
`IsUncoupledNonlocalMKdV g u` when `g > 0`, `a ≠ 0`, `a⁴ k₁² = c⁴ (1 - k₂²)`, `α = c / a`,
`b = a [a² (1 + k₁²) - 3 c² (2 - k₂²)]`, and `d = c [3 a² (1 + k₁²) - (2 - k₂²) c²]`. -/
theorem appendixBSolutionXII_isUncoupledNonlocalMKdV {k₁ k₂ g α a b c d : ℝ}
    (hk₁ : k₁ ^ 2 < 1) (hk₂ : k₂ ^ 2 < 1) (hg : 0 < g) (ha : a ≠ 0)
    (hcouple : a ^ 4 * k₁ ^ 2 = c ^ 4 * (1 - k₂ ^ 2)) (hα : α = c / a)
    (hb : b = a * (a ^ 2 * (1 + k₁ ^ 2) - 3 * c ^ 2 * (2 - k₂ ^ 2)))
    (hd : d = c * (3 * a ^ 2 * (1 + k₁ ^ 2) - (2 - k₂ ^ 2) * c ^ 2)) :
    IsUncoupledNonlocalMKdV g
      (fun x t ↦ -(2 / √g) *
        deriv (fun y ↦
          Real.arctan (α * jacobiSn k₁ (a * y + b * t) * jacobiDn k₂ (c * y + d * t))) x) := by
  rw [show √g = √(g * -((-1 : ℝ) * 1)) by ring_nf]
  exact isUncoupledNonlocalMKdV_arctan_prod_entire
    (f := jacobiSn k₁) (f' := fun ξ ↦ jacobiCn k₁ ξ * jacobiDn k₁ ξ)
    (f'' := fun ξ ↦ -(1 + k₁ ^ 2) * jacobiSn k₁ ξ + 2 * k₁ ^ 2 * jacobiSn k₁ ξ ^ 3)
    (f''' := fun ξ ↦
      jacobiCn k₁ ξ * jacobiDn k₁ ξ * (-(1 + k₁ ^ 2) + 6 * k₁ ^ 2 * jacobiSn k₁ ξ ^ 2))
    (h := jacobiDn k₂) (h' := fun η ↦ -k₂ ^ 2 * jacobiSn k₂ η * jacobiCn k₂ η)
    (h'' := fun η ↦ (2 - k₂ ^ 2) * jacobiDn k₂ η - 2 * jacobiDn k₂ η ^ 3)
    (h''' := fun η ↦
      -k₂ ^ 2 * jacobiSn k₂ η * jacobiCn k₂ η * ((2 - k₂ ^ 2) - 6 * jacobiDn k₂ η ^ 2))
    (P₀ := 1) (P₂ := -(1 + k₁ ^ 2)) (P₄ := k₁ ^ 2)
    (Q₀ := -(1 - k₂ ^ 2)) (Q₂ := 2 - k₂ ^ 2) (Q₄ := -1) (σ₁ := -1) (σ₂ := 1) (α := α)
    (hasDerivAt_jacobiSn hk₁) (fun ξ ↦ (hasDerivAt_jacobiSn_poly hk₁ ξ).1)
    (fun ξ ↦ (hasDerivAt_jacobiSn_poly hk₁ ξ).2.1)
    (hasDerivAt_jacobiDn hk₂) (fun η ↦ (hasDerivAt_jacobiDn_poly hk₂ η).1)
    (fun η ↦ (hasDerivAt_jacobiDn_poly hk₂ η).2.1)
    (fun ξ ↦ by have := (hasDerivAt_jacobiSn_poly hk₁ ξ).2.2; linarith)
    (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun η ↦ by have := (hasDerivAt_jacobiDn_poly hk₂ η).2.2; linarith)
    (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun ξ ↦ by simp [jacobiSn_neg]) (fun η ↦ by simp [jacobiDn_neg])
    (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by rw [hα]; field_simp [ha]) (by rw [hα]; field_simp [ha]; linarith [hcouple])

private lemma tendsto_jacobiAm_nhds_zero (u : ℝ) :
    Tendsto (fun k ↦ jacobiAm k u) (𝓝 0) (𝓝 u) := by
  have hmem : ∀ᶠ k : ℝ in 𝓝 (0 : ℝ), k ∈ Ioo (-1 / 2 : ℝ) (1 / 2) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hF : Tendsto (fun k ↦ legendreF u k) (𝓝 0) (𝓝 u) := by
    have hlim : Tendsto (fun k : ℝ ↦ ∫ θ in (0 : ℝ)..u,
        (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ)) (𝓝 0)
        (𝓝 (∫ θ in (0 : ℝ)..u, (1 - (0 : ℝ) ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ (2 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [hmem] with k hk
        have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
        exact (intervalIntegrable_legendreF_integrand hk2 0 u).aestronglyMeasurable_restrict_uIoc
      · filter_upwards [hmem] with k hk
        refine Eventually.of_forall fun θ _ ↦ ?_
        have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
        have hpos : 0 < 1 - k ^ 2 * sin θ ^ 2 := by have := sin_sq_le_one θ; nlinarith
        have hnonneg : 0 ≤ (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) := rpow_nonneg hpos.le _
        have hquarter : (1 / 4 : ℝ) ≤ 1 - k ^ 2 * sin θ ^ 2 := by
          have hk4 : k ^ 2 ≤ 1 / 4 := by nlinarith [hk.1, hk.2]
          nlinarith [sin_sq_le_one θ]
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        refine (rpow_le_rpow_of_nonpos (by norm_num) hquarter (by norm_num)).trans_eq ?_
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, rpow_neg (by norm_num), ← sqrt_eq_rpow]
        norm_num [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
      · exact Eventually.of_forall fun θ _ ↦
          ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
    simpa only [← legendreF_def, legendreF_zero_modulus u] using hlim
  have herr : Tendsto (fun k ↦ dist u (legendreF u k)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := u)).dist hF
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' ?_ ?_ herr)
  · exact Eventually.of_forall fun _ ↦ dist_nonneg
  · filter_upwards [hmem] with k hk
    have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
    simpa only [NNReal.coe_one, one_mul, jacobiAm_legendreF hk2] using
      (lipschitzWith_jacobiAm k).dist_le_mul u (legendreF u k)

private lemma tendsto_jacobiAm_comp {α : Type*} {l : Filter α} {l_k : Filter ℝ}
    {k f : α → ℝ} {u₀ L : ℝ} (hk : Tendsto k l l_k) (hf : Tendsto f l (𝓝 u₀))
    (hL : Tendsto (fun x ↦ jacobiAm x u₀) l_k (𝓝 L)) :
    Tendsto (fun x ↦ jacobiAm (k x) (f x)) l (𝓝 L) := by
  have herr : Tendsto (fun x ↦ dist (f x) u₀ + dist (jacobiAm (k x) u₀) L) l (𝓝 0) := by
    simpa using (hf.dist (tendsto_const_nhds (x := u₀))).add
      ((hL.comp hk).dist (tendsto_const_nhds (x := L)))
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero'
    (Eventually.of_forall fun _ ↦ dist_nonneg) (Eventually.of_forall fun x ↦ ?_) herr)
  refine (dist_triangle (jacobiAm (k x) (f x)) (jacobiAm (k x) u₀) L).trans ?_
  exact add_le_add_left (by simpa only [NNReal.coe_one, one_mul] using
    (lipschitzWith_jacobiAm (k x)).dist_le_mul (f x) u₀) _

/-- Trigonometric limit `sn(ξ, k) → sin ξ` as the modulus `k → 0`. -/
theorem tendsto_jacobiSn_nhds_zero (ξ : ℝ) :
    Tendsto (fun k : ℝ ↦ jacobiSn k ξ) (𝓝 0) (𝓝 (sin ξ)) := by
  simp_rw [jacobiSn_def]
  exact continuous_sin.continuousAt.tendsto.comp (tendsto_jacobiAm_nhds_zero ξ)

/-- Trigonometric-hyperbolic degeneration (`k₁ → 0`, `k₂ → 1⁻`) of **Appendix B, Solution XII**
(Eqs. `(4.29)`–`(4.30)`) to **Solution XI** (Eqs. `(4.27)`–`(4.28)`): the dispersion parameters
`b → a (a² - 3 c²)` and `d → c (3 a² - c²)`, the elliptic factors `sn(ξ, k₁) → sin ξ` and
`dn(η, k₂) → 1 / cosh η`, and the full Solution XII field converges pointwise to Solution XI. -/
theorem appendixBSolutionXII_tendsto_XI (g a c x t : ℝ) (hg : 0 < g) (ha : a ≠ 0) :
    let bFn := fun k₁ k₂ : ℝ ↦ a * (a ^ 2 * (1 + k₁ ^ 2) - 3 * c ^ 2 * (2 - k₂ ^ 2))
    let dFn := fun k₁ k₂ : ℝ ↦ c * (3 * a ^ 2 * (1 + k₁ ^ 2) - (2 - k₂ ^ 2) * c ^ 2)
    let b₀ := a * (a ^ 2 - 3 * c ^ 2)
    let d₀ := c * (3 * a ^ 2 - c ^ 2)
    Tendsto (fun p : ℝ × ℝ ↦ bFn p.1 p.2) (𝓝 0 ×ˢ 𝓝[<] 1) (𝓝 b₀) ∧
    Tendsto (fun p : ℝ × ℝ ↦ dFn p.1 p.2) (𝓝 0 ×ˢ 𝓝[<] 1) (𝓝 d₀) ∧
    Tendsto (fun p : ℝ × ℝ ↦ jacobiSn p.1 (a * x + bFn p.1 p.2 * t))
      (𝓝 0 ×ˢ 𝓝[<] 1) (𝓝 (sin (a * x + b₀ * t))) ∧
    Tendsto (fun p : ℝ × ℝ ↦ jacobiDn p.2 (c * x + dFn p.1 p.2 * t))
      (𝓝 0 ×ˢ 𝓝[<] 1) (𝓝 (1 / cosh (c * x + d₀ * t))) ∧
    Tendsto (fun p : ℝ × ℝ ↦ -(2 / √g) *
      deriv (fun y ↦ Real.arctan ((c / a) *
        jacobiSn p.1 (a * y + bFn p.1 p.2 * t) *
        jacobiDn p.2 (c * y + dFn p.1 p.2 * t))) x)
      (𝓝 0 ×ˢ 𝓝[<] 1)
      (𝓝 (-(2 / √g) *
        deriv (fun y ↦ Real.arctan (c * sin (a * y + b₀ * t) /
          (a * cosh (c * y + d₀ * t)))) x)) := by
  intro bFn dFn b₀ d₀
  have hk₁ : Tendsto (fun p : ℝ × ℝ ↦ p.1) (𝓝 0 ×ˢ 𝓝[<] 1) (𝓝 0) := tendsto_fst
  have hk₂ : Tendsto (fun p : ℝ × ℝ ↦ p.2) (𝓝 0 ×ˢ 𝓝[<] 1) (𝓝[<] 1) := tendsto_snd
  have hk₂_1 := hk₂.mono_right nhdsWithin_le_nhds
  have hb : Tendsto (fun p : ℝ × ℝ ↦ bFn p.1 p.2) (𝓝 0 ×ˢ 𝓝[<] 1) (𝓝 b₀) := by
    have hcb : Continuous (fun p : ℝ × ℝ ↦ bFn p.1 p.2) := by dsimp only [bFn]; fun_prop
    rw [show b₀ = bFn 0 1 by dsimp only [bFn, b₀]; ring]
    exact hcb.continuousAt.tendsto.comp (hk₁.prodMk_nhds hk₂_1)
  have hd : Tendsto (fun p : ℝ × ℝ ↦ dFn p.1 p.2) (𝓝 0 ×ˢ 𝓝[<] 1) (𝓝 d₀) := by
    have hcd : Continuous (fun p : ℝ × ℝ ↦ dFn p.1 p.2) := by dsimp only [dFn]; fun_prop
    rw [show d₀ = dFn 0 1 by dsimp only [dFn, d₀]; ring]
    exact hcd.continuousAt.tendsto.comp (hk₁.prodMk_nhds hk₂_1)
  have hξ_lim : Tendsto (fun p : ℝ × ℝ ↦ a * x + bFn p.1 p.2 * t)
      (𝓝 0 ×ˢ 𝓝[<] 1) (𝓝 (a * x + b₀ * t)) := tendsto_const_nhds.add (hb.mul_const t)
  have hη_lim : Tendsto (fun p : ℝ × ℝ ↦ c * x + dFn p.1 p.2 * t)
      (𝓝 0 ×ˢ 𝓝[<] 1) (𝓝 (c * x + d₀ * t)) := tendsto_const_nhds.add (hd.mul_const t)
  have ham₁ := tendsto_jacobiAm_comp hk₁ hξ_lim (tendsto_jacobiAm_nhds_zero _)
  have ham₂ := tendsto_jacobiAm_comp hk₂ hη_lim (tendsto_jacobiAm_nhdsLT_one _)
  have hsn₁ : Tendsto (fun p : ℝ × ℝ ↦ jacobiSn p.1 (a * x + bFn p.1 p.2 * t))
      (𝓝 0 ×ˢ 𝓝[<] 1) (𝓝 (sin (a * x + b₀ * t))) :=
    (continuous_sin.continuousAt.tendsto.comp ham₁).congr fun p ↦ (jacobiSn_def p.1 _).symm
  have hcn₁ : Tendsto (fun p : ℝ × ℝ ↦ jacobiCn p.1 (a * x + bFn p.1 p.2 * t))
      (𝓝 0 ×ˢ 𝓝[<] 1) (𝓝 (cos (a * x + b₀ * t))) :=
    (continuous_cos.continuousAt.tendsto.comp ham₁).congr fun p ↦ (jacobiCn_def p.1 _).symm
  have hdn₁ : Tendsto (fun p : ℝ × ℝ ↦ jacobiDn p.1 (a * x + bFn p.1 p.2 * t))
      (𝓝 0 ×ˢ 𝓝[<] 1) (𝓝 1) := by
    simp_rw [jacobiDn_def]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ((hk₁.pow 2).mul (hsn₁.pow 2))).sqrt
  have hsn₂ : Tendsto (fun p : ℝ × ℝ ↦ jacobiSn p.2 (c * x + dFn p.1 p.2 * t))
      (𝓝 0 ×ˢ 𝓝[<] 1) (𝓝 (tanh (c * x + d₀ * t))) := by
    simp_rw [jacobiSn_def]; simpa only [Function.comp_def, sin_arcsin (neg_one_lt_tanh _).le
      (tanh_lt_one _).le] using continuous_sin.continuousAt.tendsto.comp ham₂
  have hcn₂ : Tendsto (fun p : ℝ × ℝ ↦ jacobiCn p.2 (c * x + dFn p.1 p.2 * t))
      (𝓝 0 ×ˢ 𝓝[<] 1) (𝓝 (1 / cosh (c * x + d₀ * t))) := by
    simp_rw [jacobiCn_def]; simpa only [Function.comp_def, cos_arcsin, sqrt_one_sub_tanh_sq,
      one_div] using continuous_cos.continuousAt.tendsto.comp ham₂
  have hdn₂ : Tendsto (fun p : ℝ × ℝ ↦ jacobiDn p.2 (c * x + dFn p.1 p.2 * t))
      (𝓝 0 ×ˢ 𝓝[<] 1) (𝓝 (1 / cosh (c * x + d₀ * t))) := by
    simp_rw [jacobiDn_def]; simpa only [one_pow, one_mul, sqrt_one_sub_tanh_sq, one_div] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((hk₂_1.pow 2).mul (hsn₂.pow 2))).sqrt
  refine ⟨hb, hd, hsn₁, hdn₂, ?_⟩
  have hg_ne : √g ≠ 0 := (sqrt_pos.mpr hg).ne'
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 0 ×ˢ 𝓝[<] 1,
      -(2 / √g) * deriv (fun y ↦ Real.arctan ((c / a) *
        jacobiSn p.1 (a * y + bFn p.1 p.2 * t) *
        jacobiDn p.2 (c * y + dFn p.1 p.2 * t))) x =
      (-2 * ((c / a) * (a * jacobiCn p.1 (a * x + bFn p.1 p.2 * t) *
          jacobiDn p.1 (a * x + bFn p.1 p.2 * t) * jacobiDn p.2 (c * x + dFn p.1 p.2 * t) +
        c * jacobiSn p.1 (a * x + bFn p.1 p.2 * t) *
          (-p.2 ^ 2 * jacobiSn p.2 (c * x + dFn p.1 p.2 * t) *
            jacobiCn p.2 (c * x + dFn p.1 p.2 * t))))) /
        (√g * (1 + ((c / a) * jacobiSn p.1 (a * x + bFn p.1 p.2 * t) *
          jacobiDn p.2 (c * x + dFn p.1 p.2 * t)) ^ 2)) := by
    have hp₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 0 ×ˢ 𝓝[<] 1, p.1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) :=
      mem_prod_iff.mpr ⟨_, Ioo_mem_nhds (by norm_num) (by norm_num), _, univ_mem, fun _ hp ↦ hp.1⟩
    have hp₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 0 ×ˢ 𝓝[<] 1, p.2 ∈ Ioo (0 : ℝ) 1 :=
      mem_prod_iff.mpr ⟨_, univ_mem, _, Ioo_mem_nhdsLT one_pos, fun _ hp ↦ hp.2⟩
    filter_upwards [hp₁, hp₂] with p h1 h2
    have hk1' : p.1 ^ 2 < 1 := by nlinarith [h1.1, h1.2]
    have hk2' : p.2 ^ 2 < 1 := by nlinarith [h2.1, h2.2]
    have hl1 : HasDerivAt (fun y : ℝ ↦ a * y + bFn p.1 p.2 * t) a x := by
      simpa using ((hasDerivAt_id' x).const_mul a).add_const (bFn p.1 p.2 * t)
    have hl2 : HasDerivAt (fun y : ℝ ↦ c * y + dFn p.1 p.2 * t) c x := by
      simpa using ((hasDerivAt_id' x).const_mul c).add_const (dFn p.1 p.2 * t)
    have hprod := (((hasDerivAt_jacobiSn hk1' _).comp x hl1).const_mul (c / a) |>.fun_mul
      ((hasDerivAt_jacobiDn hk2' _).comp x hl2)).arctan
    dsimp only [Function.comp_apply] at hprod; rw [hprod.deriv]; field_simp [hg_ne]
  have hrhs : -(2 / √g) * deriv (fun y ↦ Real.arctan (c * sin (a * y + b₀ * t) /
      (a * cosh (c * y + d₀ * t)))) x =
      (-2 * ((c / a) * (a * cos (a * x + b₀ * t) * 1 * (1 / cosh (c * x + d₀ * t)) +
        c * sin (a * x + b₀ * t) *
          (-1 ^ 2 * tanh (c * x + d₀ * t) * (1 / cosh (c * x + d₀ * t)))))) /
      (√g * (1 + ((c / a) * sin (a * x + b₀ * t) * (1 / cosh (c * x + d₀ * t))) ^ 2)) := by
    have hl1 : HasDerivAt (fun y : ℝ ↦ a * y + b₀ * t) a x := by
      simpa using ((hasDerivAt_id' x).const_mul a).add_const (b₀ * t)
    have hl2 : HasDerivAt (fun y : ℝ ↦ c * y + d₀ * t) c x := by
      simpa using ((hasDerivAt_id' x).const_mul c).add_const (d₀ * t)
    have hfn : (fun y ↦ Real.arctan (c * sin (a * y + b₀ * t) / (a * cosh (c * y + d₀ * t)))) =
        fun y ↦ Real.arctan ((c / a) * sin (a * y + b₀ * t) * (1 / cosh (c * y + d₀ * t))) := by
      ext y; congr 1; ring
    have hprod := ((((hasDerivAt_sin _).comp x hl1).const_mul (c / a)).fun_mul
      ((hasDerivAt_inv_cosh _).comp x hl2)).arctan
    dsimp only [Function.comp_apply] at hprod; rw [hfn, hprod.deriv, tanh_eq_sinh_div_cosh]
    have hch : cosh (c * x + d₀ * t) ≠ 0 := (cosh_pos _).ne'
    have hden : 1 + ((c / a) * sin (a * x + b₀ * t) * (1 / cosh (c * x + d₀ * t))) ^ 2 ≠ 0 := by
      positivity
    field_simp [hg_ne, ha, hch, hden]
  rw [hrhs]; refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hden_lim : 1 + ((c / a) * sin (a * x + b₀ * t) * (1 / cosh (c * x + d₀ * t))) ^ 2 ≠ 0 := by
    positivity
  refine Tendsto.div ?_ ?_ (mul_ne_zero hg_ne hden_lim)
  · refine tendsto_const_nhds.mul (tendsto_const_nhds.mul
      ((((tendsto_const_nhds.mul hcn₁).mul hdn₁).mul hdn₂).add
        ((tendsto_const_nhds.mul hsn₁).mul (((hk₂_1.pow 2).neg.mul hsn₂).mul hcn₂))))
  · exact tendsto_const_nhds.mul
      (tendsto_const_nhds.add (((tendsto_const_nhds.mul hsn₁).mul hdn₂).pow 2))

/-- Non-vacuity witness for **Appendix B, Solution XII** at `k₁ = 1/2, k₂ = √3/2, g = 1, α = 1,
a = 1, b = -5/2, c = 1, d = 5/2`. -/
theorem appendixBSolutionXII_exists :
    ∃ k₁ k₂ g α a b c d : ℝ, 0 < k₁ ^ 2 ∧ k₁ ^ 2 < 1 ∧ 0 < k₂ ^ 2 ∧ k₂ ^ 2 < 1 ∧ 0 < g ∧
      a ≠ 0 ∧ c ≠ 0 ∧ α ≠ 0 ∧
      IsUncoupledNonlocalMKdV g
        (fun x t ↦ -(2 / √g) *
          deriv (fun y ↦
            Real.arctan (α * jacobiSn k₁ (a * y + b * t) * jacobiDn k₂ (c * y + d * t))) x) := by
  have hk₂ : (√3 / 2 : ℝ) ^ 2 = 3 / 4 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  refine ⟨1 / 2, √3 / 2, 1, 1, 1, -5 / 2, 1, 5 / 2, by norm_num, by norm_num,
    by rw [hk₂]; norm_num, by rw [hk₂]; norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, appendixBSolutionXII_isUncoupledNonlocalMKdV (by norm_num)
      (by rw [hk₂]; norm_num) (by norm_num) (by norm_num) (by rw [hk₂]; norm_num)
      (by norm_num) (by rw [hk₂]; norm_num) (by rw [hk₂]; norm_num)⟩

/-- **Appendix B, Solution XIII** (Rational Solution, Eq. `(4.31)` with corrected denominator
`4 c² (x - 6 c² t)² + 1`):
`√g u(x,t) = c - 4 c / (4 c² (x - 6 c² t)² + 1)` solves `IsUncoupledNonlocalMKdV g u` for
all `g > 0` and `c : ℝ`. -/
theorem appendixBSolutionXIII_isUncoupledNonlocalMKdV {g c : ℝ} (hg : 0 < g) :
    IsUncoupledNonlocalMKdV g
      (fun x t ↦ (1 / √g) * (c - 4 * c / (4 * c ^ 2 * (x - 6 * c ^ 2 * t) ^ 2 + 1))) := by
  rw [show (fun x t ↦ (1 / √g) * (c - 4 * c / (4 * c ^ 2 * (x - 6 * c ^ 2 * t) ^ 2 + 1))) =
    fun x t ↦ (1 / √g) * (c - 4 * c / (4 * c ^ 2 * (1 * (x - (6 * c ^ 2) * t)) ^ 2 + 1)) by
    ext x t; ring_nf]
  set G : ℝ → ℝ := fun ξ ↦ c - 4 * c / (4 * c ^ 2 * ξ ^ 2 + 1)
  have hD_pos : ∀ ξ : ℝ, 4 * c ^ 2 * ξ ^ 2 + 1 ≠ 0 := fun ξ ↦ by positivity
  have hb : ∀ ξ : ℝ, HasDerivAt (fun y ↦ 4 * c ^ 2 * y ^ 2 + 1) (8 * c ^ 2 * ξ) ξ := fun ξ ↦ by
    convert (((hasDerivAt_id' ξ).pow 2).const_mul (4 * c ^ 2)).add_const 1 using 1; ring
  have hG' : ∀ ξ : ℝ, HasDerivAt G (32 * c ^ 3 * ξ / (4 * c ^ 2 * ξ ^ 2 + 1) ^ 2) ξ := fun ξ ↦ by
    convert ((hasDerivAt_const ξ (4 * c)).div (hb ξ) (hD_pos ξ)).const_sub c using 1
    field_simp [hD_pos ξ]; ring
  have hG'' : ∀ ξ : ℝ, HasDerivAt (fun y ↦ 32 * c ^ 3 * y / (4 * c ^ 2 * y ^ 2 + 1) ^ 2)
      (32 * c ^ 3 * (1 - 12 * c ^ 2 * ξ ^ 2) / (4 * c ^ 2 * ξ ^ 2 + 1) ^ 3) ξ := fun ξ ↦ by
    convert ((hasDerivAt_id' ξ).const_mul (32 * c ^ 3)).div ((hb ξ).pow 2)
      (pow_ne_zero 2 (hD_pos ξ)) using 1
    simp only [Pi.pow_apply]; field_simp [hD_pos ξ]; ring
  have hG''' : ∀ ξ : ℝ, HasDerivAt
      (fun y ↦ 32 * c ^ 3 * (1 - 12 * c ^ 2 * y ^ 2) / (4 * c ^ 2 * y ^ 2 + 1) ^ 3)
      (1536 * c ^ 5 * ξ * (4 * c ^ 2 * ξ ^ 2 - 1) / (4 * c ^ 2 * ξ ^ 2 + 1) ^ 4) ξ :=
    fun ξ ↦ by
      have hnum : HasDerivAt (fun y ↦ 32 * c ^ 3 * (1 - 12 * c ^ 2 * y ^ 2))
          (-768 * c ^ 5 * ξ) ξ := by
        convert ((((hasDerivAt_id' ξ).pow 2).const_mul (12 * c ^ 2)).const_sub 1).const_mul
          (32 * c ^ 3) using 1
        ring
      convert hnum.div ((hb ξ).pow 3) (pow_ne_zero 3 (hD_pos ξ)) using 1
      simp only [Pi.pow_apply]; field_simp [hD_pos ξ]; ring
  have hGd1 : deriv G = fun ξ ↦ 32 * c ^ 3 * ξ / (4 * c ^ 2 * ξ ^ 2 + 1) ^ 2 :=
    funext fun ξ ↦ (hG' ξ).deriv
  have hGd2 : deriv (deriv G) =
      fun ξ ↦ 32 * c ^ 3 * (1 - 12 * c ^ 2 * ξ ^ 2) / (4 * c ^ 2 * ξ ^ 2 + 1) ^ 3 := by
    rw [hGd1]; exact funext fun ξ ↦ (hG'' ξ).deriv
  refine isUncoupledNonlocalMKdV_of_scaled_traveling_wave (ε := 1)
    (fun ξ ↦ (hG' ξ).differentiableAt)
    (by rw [hGd1]; exact fun ξ ↦ (hG'' ξ).differentiableAt)
    (by rw [hGd2]; exact fun ξ ↦ (hG''' ξ).differentiableAt)
    (fun ξ ↦ by dsimp only [G]; ring) fun ξ ↦ ?_
  rw [(hG' ξ).deriv, hGd2, (hG''' ξ).deriv]
  dsimp only [G]; have hsqg : √g ^ 2 = g := sq_sqrt hg.le
  field_simp [hD_pos ξ, (sqrt_pos.mpr hg).ne']; rw [hsqg]; ring

/-- Non-vacuity witness for **Appendix B, Solution XIII** at `g = 1, c = 1`. -/
theorem appendixBSolutionXIII_exists :
    ∃ g c : ℝ, 0 < g ∧ c ≠ 0 ∧
      IsUncoupledNonlocalMKdV g
        (fun x t ↦ (1 / √g) * (c - 4 * c / (4 * c ^ 2 * (x - 6 * c ^ 2 * t) ^ 2 + 1))) :=
  ⟨1, 1, by norm_num, by norm_num, appendixBSolutionXIII_isUncoupledNonlocalMKdV (by norm_num)⟩

/-- **Appendix B, Solution XIV** (Eqs. `(4.32)`–`(4.33)` with corrected coupling `α² = c² / a²`):
`u(x,t) = -(2 / √g) ∂_x arctan(α (sn(a x + b t, k₁) / cn(a x + b t, k₁)) dn(c x + d t, k₂))`
solves the uncoupled nonlocal mKdV equation on `{ (x, t) | cn(a x + b t, k₁) ≠ 0 }` when
`g > 0`, `a ≠ 0`, `(1 - k₁²) a⁴ = (1 - k₂²) c⁴`, `α² = c² / a²`,
`b = -a [a² (2 - k₁²) + 3 c² (2 - k₂²)]`, and `d = -c [3 a² (2 - k₁²) + (2 - k₂²) c²]`. -/
theorem appendixBSolutionXIV_isUncoupledNonlocalMKdV {k₁ k₂ g α a b c d : ℝ}
    (hk₁ : k₁ ^ 2 < 1) (hk₂ : k₂ ^ 2 < 1) (hg : 0 < g) (ha : a ≠ 0)
    (hcouple : (1 - k₁ ^ 2) * a ^ 4 = (1 - k₂ ^ 2) * c ^ 4) (hα : α ^ 2 = c ^ 2 / a ^ 2)
    (hb : b = -a * (a ^ 2 * (2 - k₁ ^ 2) + 3 * c ^ 2 * (2 - k₂ ^ 2)))
    (hd : d = -c * (3 * a ^ 2 * (2 - k₁ ^ 2) + (2 - k₂ ^ 2) * c ^ 2))
    {x t : ℝ} (hcn : jacobiCn k₁ (a * x + b * t) ≠ 0) :
    let u := fun y τ ↦ -(2 / √g) *
      deriv (fun z ↦ Real.arctan (α * (jacobiSn k₁ (a * z + b * τ) / jacobiCn k₁ (a * z + b * τ)) *
        jacobiDn k₂ (c * z + d * τ))) y
    deriv (fun τ ↦ u x τ) t + deriv (deriv (deriv (fun z ↦ u z t))) x +
      6 * g * u x t * u (-x) (-t) * deriv (fun z ↦ u z t) x = 0 := by
  dsimp only; rw [show √g = √(g * -((-1 : ℝ) * 1) * 1) by ring_nf]
  exact isUncoupledNonlocalMKdV_inv_trig_prod (F := Real.arctan) (ε := 1)
    (S := fun ξ ↦ jacobiCn k₁ ξ ≠ 0)
    (fun ξ hξ ↦ (isOpen_ne.preimage (differentiable_jacobiCn hk₁).continuous).mem_nhds hξ)
    (fun ξ hξ ↦ by rwa [jacobiCn_neg]) (by norm_num)
    (fun _ _ _ ↦ by positivity)
    (fun _ _ _ ↦ by convert Real.hasDerivAt_arctan _ using 1; ring)
    (f := fun ξ ↦ jacobiSn k₁ ξ / jacobiCn k₁ ξ)
    (f' := fun ξ ↦ jacobiDn k₁ ξ / jacobiCn k₁ ξ ^ 2)
    (f'' := fun ξ ↦ (2 - k₁ ^ 2) * (jacobiSn k₁ ξ / jacobiCn k₁ ξ) +
      2 * (1 - k₁ ^ 2) * (jacobiSn k₁ ξ / jacobiCn k₁ ξ) ^ 3)
    (f''' := fun ξ ↦ (jacobiDn k₁ ξ / jacobiCn k₁ ξ ^ 2) *
      ((2 - k₁ ^ 2) + 6 * (1 - k₁ ^ 2) * (jacobiSn k₁ ξ / jacobiCn k₁ ξ) ^ 2))
    (h := jacobiDn k₂) (h' := fun η ↦ -k₂ ^ 2 * jacobiSn k₂ η * jacobiCn k₂ η)
    (h'' := fun η ↦ (2 - k₂ ^ 2) * jacobiDn k₂ η - 2 * jacobiDn k₂ η ^ 3)
    (h''' := fun η ↦
      -k₂ ^ 2 * jacobiSn k₂ η * jacobiCn k₂ η * ((2 - k₂ ^ 2) - 6 * jacobiDn k₂ η ^ 2))
    (P₀ := 1) (P₂ := 2 - k₁ ^ 2) (P₄ := 1 - k₁ ^ 2)
    (Q₀ := -(1 - k₂ ^ 2)) (Q₂ := 2 - k₂ ^ 2) (Q₄ := -1) (σ₁ := -1) (σ₂ := 1) (α := α)
    (fun ξ hξ ↦ by
      convert (hasDerivAt_jacobiSn hk₁ ξ).div (hasDerivAt_jacobiCn hk₁ ξ) hξ using 1
      field_simp [hξ]; rw [jacobiSn_sq_eq' k₁ ξ]; ring)
    (fun ξ hξ ↦ by
      have hden : HasDerivAt (fun y ↦ jacobiCn k₁ y ^ 2)
          (-2 * jacobiSn k₁ ξ * jacobiCn k₁ ξ * jacobiDn k₁ ξ) ξ := by
        convert (hasDerivAt_jacobiCn hk₁ ξ).pow 2 using 1; ring
      convert (hasDerivAt_jacobiDn hk₁ ξ).div hden (pow_ne_zero 2 hξ) using 1
      field_simp [hξ]; rw [jacobiDn_sq_eq' hk₁ ξ, jacobiSn_sq_eq' k₁ ξ]; ring)
    (fun ξ hξ ↦ by
      have hsc : HasDerivAt (fun y ↦ jacobiSn k₁ y / jacobiCn k₁ y)
          (jacobiDn k₁ ξ / jacobiCn k₁ ξ ^ 2) ξ := by
        convert (hasDerivAt_jacobiSn hk₁ ξ).div (hasDerivAt_jacobiCn hk₁ ξ) hξ using 1
        field_simp [hξ]; rw [jacobiSn_sq_eq' k₁ ξ]; ring
      convert (hsc.const_mul (2 - k₁ ^ 2)).add ((hsc.pow 3).const_mul (2 * (1 - k₁ ^ 2))) using 1
      ring)
    (hasDerivAt_jacobiDn hk₂) (fun η ↦ (hasDerivAt_jacobiDn_poly hk₂ η).1)
    (fun η ↦ (hasDerivAt_jacobiDn_poly hk₂ η).2.1)
    (fun ξ hξ ↦ by
      field_simp [hξ]
      rw [show jacobiSn k₁ ξ ^ 4 = (jacobiSn k₁ ξ ^ 2) ^ 2 by ring,
        jacobiDn_sq_eq' hk₁ ξ, jacobiSn_sq_eq' k₁ ξ]; ring)
    (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)
    (fun η ↦ by have := (hasDerivAt_jacobiDn_poly hk₂ η).2.2; linarith)
    (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun ξ ↦ by simp [jacobiSn_neg, jacobiCn_neg, neg_div]) (fun η ↦ by simp [jacobiDn_neg])
    (by norm_num) (by norm_num) (by linarith) hb (by linarith)
    (by rw [hα]; field_simp [ha]) (by rw [hα]; field_simp [ha]; linarith [hcouple]) hcn

/-- Non-vacuity witness for **Appendix B, Solution XIV** at `k₁ = 1/2, k₂ = 1/2, g = 1, a = 1,
c = 1`, showing both non-singularity at `(0, 0)` (`cn(0, 1/2) = 1 ≠ 0`) and pointwise PDE
satisfaction on `{ (x, t) | cn(a x + b t, k₁) ≠ 0 }`. -/
theorem appendixBSolutionXIV_exists :
    ∃ k₁ k₂ g α a b c d : ℝ, 0 < k₁ ^ 2 ∧ k₁ ^ 2 < 1 ∧ 0 < k₂ ^ 2 ∧ k₂ ^ 2 < 1 ∧ 0 < g ∧
      a ≠ 0 ∧ c ≠ 0 ∧ α ≠ 0 ∧ jacobiCn k₁ (a * 0 + b * 0) ≠ 0 ∧
      ∀ x t : ℝ, jacobiCn k₁ (a * x + b * t) ≠ 0 →
        let u := fun y τ ↦ -(2 / √g) *
          deriv (fun z ↦ Real.arctan
            (α * (jacobiSn k₁ (a * z + b * τ) / jacobiCn k₁ (a * z + b * τ)) *
              jacobiDn k₂ (c * z + d * τ))) y
        deriv (fun τ ↦ u x τ) t + deriv (deriv (deriv (fun z ↦ u z t))) x +
          6 * g * u x t * u (-x) (-t) * deriv (fun z ↦ u z t) x = 0 :=
  ⟨1 / 2, 1 / 2, 1, 1, 1, -7, 1, -7, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by simp, fun _ _ hcn ↦
      appendixBSolutionXIV_isUncoupledNonlocalMKdV (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hcn⟩

/-- **Appendix B, Solution XV** (Eqs. `(4.34)`–`(4.35)`, with `tan⁻¹` in `(4.34)` repaired to
`tanh⁻¹` = `Real.artanh` and Eq. `(4.35)` verbatim):
`u(x,t) = -(2 / √g) ∂_x artanh(α sn(a x + b t, k₁) sn(c x + d t, k₂))` solves
`IsUncoupledNonlocalMKdV g u` globally on `ℝ²` when `k₁² < 1`, `k₂² < 1`, `g > 0`,
`k₁² a⁴ = k₂² c⁴`, `α² = √(k₁² k₂²)`, `b = a [a² (1 + k₁²) + 3 c² (1 + k₂²)]`, and
`d = c [3 a² (1 + k₁²) + (1 + k₂²) c²]`. -/
theorem appendixBSolutionXV_isUncoupledNonlocalMKdV {k₁ k₂ g α a b c d : ℝ}
    (hk₁ : k₁ ^ 2 < 1) (hk₂ : k₂ ^ 2 < 1) (hg : 0 < g)
    (hcouple : k₁ ^ 2 * a ^ 4 = k₂ ^ 2 * c ^ 4) (hα : α ^ 2 = √(k₁ ^ 2 * k₂ ^ 2))
    (hb : b = a * (a ^ 2 * (1 + k₁ ^ 2) + 3 * c ^ 2 * (1 + k₂ ^ 2)))
    (hd : d = c * (3 * a ^ 2 * (1 + k₁ ^ 2) + (1 + k₂ ^ 2) * c ^ 2)) :
    IsUncoupledNonlocalMKdV g
      (fun x t ↦ -(2 / √g) *
        deriv (fun y ↦
          Real.artanh (α * jacobiSn k₁ (a * y + b * t) * jacobiSn k₂ (c * y + d * t))) x) := by
  have hα_abs : α ^ 2 = |k₁| * |k₂| := by
    rw [hα, sqrt_mul (sq_nonneg k₁), sqrt_sq_eq_abs, sqrt_sq_eq_abs]
  have hα_lt : α ^ 2 < 1 := by
    rw [hα, sqrt_lt' one_pos]; nlinarith [sq_nonneg k₁, sq_nonneg k₂]
  have h_ka : |k₁| * a ^ 2 = |k₂| * c ^ 2 := by
    have hsq : (|k₁| * a ^ 2) ^ 2 = (|k₂| * c ^ 2) ^ 2 := by
      simp only [mul_pow, sq_abs]; linear_combination hcouple
    nlinarith [sq_nonneg (|k₁| * a ^ 2 - |k₂| * c ^ 2),
      mul_nonneg (abs_nonneg k₁) (sq_nonneg a), mul_nonneg (abs_nonneg k₂) (sq_nonneg c)]
  have hα₁ : (-1 : ℝ) * α ^ 2 * a ^ 2 * 1 = -c ^ 2 * k₂ ^ 2 := by
    have h1 : α ^ 2 * a ^ 2 = c ^ 2 * k₂ ^ 2 := by
      calc α ^ 2 * a ^ 2 = |k₂| * (|k₁| * a ^ 2) := by rw [hα_abs]; ring
        _ = |k₂| * (|k₂| * c ^ 2) := by rw [h_ka]
        _ = c ^ 2 * k₂ ^ 2 := by rw [← mul_assoc, ← sq, sq_abs]; ring
    linarith
  have hα₂ : (-1 : ℝ) * α ^ 2 * c ^ 2 * 1 = -a ^ 2 * k₁ ^ 2 := by
    have h2 : α ^ 2 * c ^ 2 = a ^ 2 * k₁ ^ 2 := by
      calc α ^ 2 * c ^ 2 = |k₁| * (|k₂| * c ^ 2) := by rw [hα_abs]; ring
        _ = |k₁| * (|k₁| * a ^ 2) := by rw [← h_ka]
        _ = a ^ 2 * k₁ ^ 2 := by rw [← mul_assoc, ← sq, sq_abs]; ring
    linarith
  have hW_lt : ∀ y τ : ℝ,
      (α * jacobiSn k₁ (a * y + b * τ) * jacobiSn k₂ (c * y + d * τ)) ^ 2 < 1 := fun y τ ↦ by
    have hs1 : jacobiSn k₁ (a * y + b * τ) ^ 2 ≤ 1 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k₁ (a * y + b * τ),
        sq_nonneg (jacobiCn k₁ (a * y + b * τ))]
    have hs2 : jacobiSn k₂ (c * y + d * τ) ^ 2 ≤ 1 := by
      linarith [jacobiSn_sq_add_jacobiCn_sq k₂ (c * y + d * τ),
        sq_nonneg (jacobiCn k₂ (c * y + d * τ))]
    have hprod : jacobiSn k₁ (a * y + b * τ) ^ 2 * jacobiSn k₂ (c * y + d * τ) ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (jacobiSn k₁ (a * y + b * τ)), sq_nonneg (jacobiSn k₂ (c * y + d * τ))]
    rw [mul_pow, mul_pow]
    nlinarith [sq_nonneg α, mul_nonneg (sq_nonneg (jacobiSn k₁ (a * y + b * τ)))
      (sq_nonneg (jacobiSn k₂ (c * y + d * τ)))]
  rw [show √g = √(g * -((-1 : ℝ) * (-1)) * (-1)) by ring_nf]
  exact isUncoupledNonlocalMKdV_inv_trig_prod_entire (F := Real.artanh) (ε := -1)
    (by norm_num) (fun y τ ↦ by have := hW_lt y τ; linarith)
    (fun y τ ↦ by
      have hw := hW_lt y τ
      convert Real.hasDerivAt_artanh
        (x := α * jacobiSn k₁ (a * y + b * τ) * jacobiSn k₂ (c * y + d * τ))
        ⟨by nlinarith, by nlinarith⟩ using 1; ring)
    (f := jacobiSn k₁) (f' := fun ξ ↦ jacobiCn k₁ ξ * jacobiDn k₁ ξ)
    (f'' := fun ξ ↦ -(1 + k₁ ^ 2) * jacobiSn k₁ ξ + 2 * k₁ ^ 2 * jacobiSn k₁ ξ ^ 3)
    (f''' := fun ξ ↦
      jacobiCn k₁ ξ * jacobiDn k₁ ξ * (-(1 + k₁ ^ 2) + 6 * k₁ ^ 2 * jacobiSn k₁ ξ ^ 2))
    (h := jacobiSn k₂) (h' := fun η ↦ jacobiCn k₂ η * jacobiDn k₂ η)
    (h'' := fun η ↦ -(1 + k₂ ^ 2) * jacobiSn k₂ η + 2 * k₂ ^ 2 * jacobiSn k₂ η ^ 3)
    (h''' := fun η ↦
      jacobiCn k₂ η * jacobiDn k₂ η * (-(1 + k₂ ^ 2) + 6 * k₂ ^ 2 * jacobiSn k₂ η ^ 2))
    (P₀ := 1) (P₂ := -(1 + k₁ ^ 2)) (P₄ := k₁ ^ 2)
    (Q₀ := 1) (Q₂ := -(1 + k₂ ^ 2)) (Q₄ := k₂ ^ 2) (σ₁ := -1) (σ₂ := -1) (α := α)
    (hasDerivAt_jacobiSn hk₁) (fun ξ ↦ (hasDerivAt_jacobiSn_poly hk₁ ξ).1)
    (fun ξ ↦ (hasDerivAt_jacobiSn_poly hk₁ ξ).2.1)
    (hasDerivAt_jacobiSn hk₂) (fun η ↦ (hasDerivAt_jacobiSn_poly hk₂ η).1)
    (fun η ↦ (hasDerivAt_jacobiSn_poly hk₂ η).2.1)
    (fun ξ ↦ by have := (hasDerivAt_jacobiSn_poly hk₁ ξ).2.2; linarith)
    (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun η ↦ by have := (hasDerivAt_jacobiSn_poly hk₂ η).2.2; linarith)
    (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun ξ ↦ by simp [jacobiSn_neg]) (fun η ↦ by simp [jacobiSn_neg])
    (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) hα₁ hα₂

/-- Non-vacuity witness for **Appendix B, Solution XV** at
`k₁ = 1/2, k₂ = 1/2, g = 1, α = 1/2, a = 1, b = 5, c = 1, d = 5`, including non-vanishing
`u(K(1/2)/2, 0) ≠ 0`. -/
theorem appendixBSolutionXV_exists :
    ∃ k₁ k₂ g α a b c d : ℝ, 0 < k₁ ^ 2 ∧ k₁ ^ 2 < 1 ∧ 0 < k₂ ^ 2 ∧ k₂ ^ 2 < 1 ∧ 0 < g ∧
      a ≠ 0 ∧ c ≠ 0 ∧ α ≠ 0 ∧
      let u := fun x t ↦ -(2 / √g) *
        deriv (fun y ↦
          Real.artanh (α * jacobiSn k₁ (a * y + b * t) * jacobiSn k₂ (c * y + d * t))) x
      IsUncoupledNonlocalMKdV g u ∧ ∃ x t : ℝ, u x t ≠ 0 := by
  have hk : (1 / 2 : ℝ) ^ 2 < 1 := by norm_num
  have hα : (1 / 2 : ℝ) ^ 2 = √((1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2) := by
    rw [← sq, sqrt_sq (by norm_num)]
  refine ⟨1 / 2, 1 / 2, 1, 1 / 2, 1, 5, 1, 5, by norm_num, hk, by norm_num, hk, by norm_num,
    by norm_num, by norm_num, by norm_num,
    appendixBSolutionXV_isUncoupledNonlocalMKdV hk hk (by norm_num) (by norm_num) hα
      (by norm_num) (by norm_num),
    legendreK (1 / 2) / 2, 0, ?_⟩
  set x₀ := legendreK (1 / 2) / 2
  have hs_pos : 0 < jacobiSn (1 / 2) x₀ := by
    rw [Real.jacobiSn_legendreK_div_two hk]; positivity
  have hc_pos : 0 < jacobiCn (1 / 2) x₀ := by
    rw [Real.jacobiCn_legendreK_div_two hk]; positivity
  have hd_pos : 0 < jacobiDn (1 / 2) x₀ := jacobiDn_pos hk x₀
  have hs_le : jacobiSn (1 / 2) x₀ ^ 2 ≤ 1 := by
    linarith [jacobiSn_sq_add_jacobiCn_sq (1 / 2) x₀, sq_nonneg (jacobiCn (1 / 2) x₀)]
  have hw_mem : (1 / 2 : ℝ) * jacobiSn (1 / 2) (1 * x₀ + 5 * 0) *
      jacobiSn (1 / 2) (1 * x₀ + 5 * 0) ∈ Ioo (-1 : ℝ) 1 := by
    simp only [one_mul, mul_zero, add_zero]
    exact ⟨by nlinarith [sq_nonneg (jacobiSn (1 / 2) x₀)],
      by nlinarith [sq_nonneg (jacobiSn (1 / 2) x₀)]⟩
  have hinner : HasDerivAt
      (fun y : ℝ ↦ (1 / 2 : ℝ) * jacobiSn (1 / 2) (1 * y + 5 * 0) *
        jacobiSn (1 / 2) (1 * y + 5 * 0))
      (jacobiSn (1 / 2) x₀ * jacobiCn (1 / 2) x₀ * jacobiDn (1 / 2) x₀) x₀ := by
    have hsn : HasDerivAt (fun y : ℝ ↦ jacobiSn (1 / 2) (1 * y + 5 * 0))
        (jacobiCn (1 / 2) x₀ * jacobiDn (1 / 2) x₀) x₀ := by
      have hl : HasDerivAt (fun y : ℝ ↦ (1 : ℝ) * y + 5 * 0) 1 x₀ := by
        simpa using ((hasDerivAt_id' x₀).const_mul (1 : ℝ)).add_const (5 * (0 : ℝ))
      convert (hasDerivAt_jacobiSn hk (1 * x₀ + 5 * 0)).comp x₀ hl using 1
      · simp only [Function.comp_def]
      · simp only [one_mul, mul_zero, add_zero, mul_one]
    convert (hsn.const_mul (1 / 2 : ℝ)).fun_mul hsn using 1
    simp only [one_mul, mul_zero, add_zero]; ring
  dsimp only
  rw [(hinner.artanh hw_mem).deriv]
  have hden_pos : 0 < 1 - ((1 / 2 : ℝ) * jacobiSn (1 / 2) (1 * x₀ + 5 * 0) *
      jacobiSn (1 / 2) (1 * x₀ + 5 * 0)) ^ 2 := by
    have := hw_mem.1; have := hw_mem.2; nlinarith
  have hneg : -(2 / √1) * ((1 - ((1 / 2 : ℝ) * jacobiSn (1 / 2) (1 * x₀ + 5 * 0) *
      jacobiSn (1 / 2) (1 * x₀ + 5 * 0)) ^ 2)⁻¹ *
      (jacobiSn (1 / 2) x₀ * jacobiCn (1 / 2) x₀ * jacobiDn (1 / 2) x₀)) < 0 := by
    have hpos : 0 < (2 / √1) * ((1 - ((1 / 2 : ℝ) * jacobiSn (1 / 2) (1 * x₀ + 5 * 0) *
        jacobiSn (1 / 2) (1 * x₀ + 5 * 0)) ^ 2)⁻¹ *
        (jacobiSn (1 / 2) x₀ * jacobiCn (1 / 2) x₀ * jacobiDn (1 / 2) x₀)) := by positivity
    linarith
  exact hneg.ne

/-- **Appendix B, Solution XVI** (Eqs. `(4.37)`–`(4.38)` with corrected coupling
`α² a² (1 - k₁²) = c² k₂²`):
`u(x,t) = -(2 / √|g|) ∂_x arctan(α cn(a x + b t, k₁) cn(c x + d t, k₂))` solves
`IsUncoupledNonlocalMKdV g u` when `g < 0`, `a ≠ 0`, `k₁² (1 - k₁²) a⁴ = k₂² (1 - k₂²) c⁴`,
`α² a² (1 - k₁²) = c² k₂²`, `b = a [a² (1 - 2 k₁²) + 3 c² (1 - 2 k₂²)]`, and
`d = c [3 a² (1 - 2 k₁²) + (1 - 2 k₂²) c²]`. -/
theorem appendixBSolutionXVI_isUncoupledNonlocalMKdV {k₁ k₂ g α a b c d : ℝ}
    (hk₁ : k₁ ^ 2 < 1) (hk₂ : k₂ ^ 2 < 1) (hg : g < 0) (ha : a ≠ 0)
    (hcouple : k₁ ^ 2 * (1 - k₁ ^ 2) * a ^ 4 = k₂ ^ 2 * (1 - k₂ ^ 2) * c ^ 4)
    (hα : α ^ 2 * a ^ 2 * (1 - k₁ ^ 2) = c ^ 2 * k₂ ^ 2)
    (hb : b = a * (a ^ 2 * (1 - 2 * k₁ ^ 2) + 3 * c ^ 2 * (1 - 2 * k₂ ^ 2)))
    (hd : d = c * (3 * a ^ 2 * (1 - 2 * k₁ ^ 2) + (1 - 2 * k₂ ^ 2) * c ^ 2)) :
    IsUncoupledNonlocalMKdV g
      (fun x t ↦ -(2 / √|g|) *
        deriv (fun y ↦
          Real.arctan (α * jacobiCn k₁ (a * y + b * t) * jacobiCn k₂ (c * y + d * t))) x) := by
  rw [show √|g| = √(g * -(1 * (1 : ℝ))) by rw [abs_of_neg hg]; ring_nf]
  have hα2 : α ^ 2 * c ^ 2 * (1 - k₂ ^ 2) = -a ^ 2 * (-k₁ ^ 2) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha) (sub_pos.mpr hk₁).ne')
    linear_combination c ^ 2 * (1 - k₂ ^ 2) * hα - hcouple
  exact isUncoupledNonlocalMKdV_arctan_prod_entire
    (f := jacobiCn k₁) (f' := fun ξ ↦ -jacobiSn k₁ ξ * jacobiDn k₁ ξ)
    (f'' := fun ξ ↦ (2 * k₁ ^ 2 - 1) * jacobiCn k₁ ξ - 2 * k₁ ^ 2 * jacobiCn k₁ ξ ^ 3)
    (f''' := fun ξ ↦ -jacobiSn k₁ ξ * jacobiDn k₁ ξ *
      ((2 * k₁ ^ 2 - 1) - 6 * k₁ ^ 2 * jacobiCn k₁ ξ ^ 2))
    (h := jacobiCn k₂) (h' := fun η ↦ -jacobiSn k₂ η * jacobiDn k₂ η)
    (h'' := fun η ↦ (2 * k₂ ^ 2 - 1) * jacobiCn k₂ η - 2 * k₂ ^ 2 * jacobiCn k₂ η ^ 3)
    (h''' := fun η ↦ -jacobiSn k₂ η * jacobiDn k₂ η *
      ((2 * k₂ ^ 2 - 1) - 6 * k₂ ^ 2 * jacobiCn k₂ η ^ 2))
    (P₀ := 1 - k₁ ^ 2) (P₂ := 2 * k₁ ^ 2 - 1) (P₄ := -k₁ ^ 2)
    (Q₀ := 1 - k₂ ^ 2) (Q₂ := 2 * k₂ ^ 2 - 1) (Q₄ := -k₂ ^ 2) (σ₁ := 1) (σ₂ := 1) (α := α)
    (hasDerivAt_jacobiCn hk₁) (fun ξ ↦ (hasDerivAt_jacobiCn_poly hk₁ ξ).1)
    (fun ξ ↦ (hasDerivAt_jacobiCn_poly hk₁ ξ).2.1)
    (hasDerivAt_jacobiCn hk₂) (fun η ↦ (hasDerivAt_jacobiCn_poly hk₂ η).1)
    (fun η ↦ (hasDerivAt_jacobiCn_poly hk₂ η).2.1)
    (fun ξ ↦ by have := (hasDerivAt_jacobiCn_poly hk₁ ξ).2.2; linarith)
    (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun η ↦ by have := (hasDerivAt_jacobiCn_poly hk₂ η).2.2; linarith)
    (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun ξ ↦ by simp [jacobiCn_neg]) (fun η ↦ by simp [jacobiCn_neg])
    (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) hα2

/-- Non-vacuity witness for **Appendix B, Solution XVI** at
`k₁ = 1/2, k₂ = 1/2, g = -1, a = 1, c = 1, α = 1 / √3`. -/
theorem appendixBSolutionXVI_exists :
    ∃ k₁ k₂ g α a b c d : ℝ, 0 < k₁ ^ 2 ∧ k₁ ^ 2 < 1 ∧ 0 < k₂ ^ 2 ∧ k₂ ^ 2 < 1 ∧
      g < 0 ∧ a ≠ 0 ∧ α ≠ 0 ∧
      IsUncoupledNonlocalMKdV g
        (fun x t ↦ -(2 / √|g|) *
          deriv (fun y ↦
            Real.arctan (α * jacobiCn k₁ (a * y + b * t) * jacobiCn k₂ (c * y + d * t))) x) :=
  ⟨1 / 2, 1 / 2, -1, 1 / √3, 1, 2, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, one_div_ne_zero (sqrt_ne_zero'.mpr (by norm_num)),
    appendixBSolutionXVI_isUncoupledNonlocalMKdV (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (by rw [div_pow (1 : ℝ) (√3) 2, one_pow, sq_sqrt (by norm_num)]; norm_num)
      (by norm_num) (by norm_num)⟩

end Papers.arxiv_2209_06976
