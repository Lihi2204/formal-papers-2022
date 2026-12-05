module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicoleta Bîlă, "On a Side Condition for
   Wronskian-Involving Differential Equations", arXiv:2206.05673 (v2),
   https://arxiv.org/abs/2206.05673. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05673.OrderReduction
public import Papers.arxiv_2206_05673.TzitzeicaExamples

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order-Reduction Tzitzeica Curve Example and Joint Non-Vacuity (Section 3.2)

Formalization of Section 3.2 Example 4, equation `\ref{neweqn}`, and Figure 1
of `arXiv:2206.05673v2`, together with the simultaneous intended-domain non-vacuity witness across
all Section 3.2 curves and surfaces, verified under standard Lean axioms.

## Main declarations

* `ex4Gamma`, `ex4Base`, `ex4Base_recoveredGamma_general`, `ex4Base_recoveredGamma`,
  `ex4Base_solves_ode`, `ex4_reducedODE_div_iff`: recovery of
  `γ₀(t; δ) = (8 δ t^3 - 105) / (12 t^2)` from `x₀(t) = t^(-3/2)`, specialization to
  `δ = -27 / 8` (`γ(t) = -(9 t^3 + 35) / (4 t^2)`), and equivalence with the normalized reduced
  second-order ODE `w'' - (9 / (2 t)) w' + (-9 t / 4 + 5 / (2 t^2)) w = 0`.
* `ex4W₁`, `ex4W₁_def`, `ex4W₂`, `ex4W₂_def`, `ex4W₁_solves_reducedODE`,
  `ex4W₂_solves_reducedODE`, `ex4W_wronskian`, `ex4Triple`, `ex4Triple_integral_eq`,
  `ex4Triple_solves_ode`, `wronskian3_ex4Triple`:
  fundamental solutions `(w₁, w₂)`, integral representation, constant Wronskian `27 / 4`, and
  order-reduction solution triple `(t^(-3/2), (1 - 2 t^(-3/2)) exp(t^(3/2)),
  (1 + 2 t^(-3/2)) exp(-t^(3/2)))`.
* `example4_isTzitzeicaCurve`, `example4_isTzitzeicaCurve_Ioi_one`, `example4_on_surface_M`,
  `example4_figure1_curve`, `example4_not_asymptotic_on_M`,
  `example4_secondFundForm_nonzero_on_M`, `example4_secondFundForm_nonzero_Ioi_two`:
  Tzitzeica curve verification (`α = 1 / 2`) on `t > 1` and `[1.001, 8]`, containment on the
  one-sheeted hyperboloid `M : y z = 1 - 4 x^2`, and proof that the curve is not asymptotic on `M`.
* `section32_joint_nonvacuity`: simultaneous intended-domain non-vacuity witness across Examples
  1–4 and surfaces `S̃` and `M`.

## Source correspondence

* `NBila_v2.tex` (`arXiv:2206.05673v2`, Section 3.2, Example 4,
  `\ref{neweqn}`, and Figure 1 , lines 381–414): `ex4Gamma`, `ex4Base`,
  `ex4Base_recoveredGamma_general`, `ex4Base_recoveredGamma`, `ex4_reducedODE_div_iff`, `ex4W₁`,
  `ex4W₂`, `ex4Triple`, `ex4Triple_integral_eq`, `ex4Triple_solves_ode`, `wronskian3_ex4Triple`,
  `example4_isTzitzeicaCurve`, `example4_isTzitzeicaCurve_Ioi_one`, `example4_on_surface_M`,
  `example4_figure1_curve`, `example4_not_asymptotic_on_M`,
  `example4_secondFundForm_nonzero_on_M`, `example4_secondFundForm_nonzero_Ioi_two`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2206_05673

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Order-Reduction Tzitzeica Curve and Hyperboloid `M` -/

section Example4

/-- Order-reduction ODE coefficient `γ(t) = -(9 t^3 + 35) / (4 t^2)`. -/
noncomputable def ex4Gamma (t : ℝ) : ℝ :=
  -(9 * t ^ 3 + 35) / (4 * t ^ 2)

theorem ex4Gamma_def (t : ℝ) :
    ex4Gamma t = -(9 * t ^ 3 + 35) / (4 * t ^ 2) := rfl

@[simp, grind =] theorem ex4Gamma_apply (t : ℝ) :
    ex4Gamma t = -(9 * t ^ 3 + 35) / (4 * t ^ 2) := rfl

/-- Known base solution `x₀(t) = t^(-3/2)` for the order-reduction construction. -/
noncomputable def ex4Base (t : ℝ) : ℝ :=
  t ^ (-3 / 2 : ℝ)

theorem ex4Base_def (t : ℝ) :
    ex4Base t = t ^ (-3 / 2 : ℝ) := rfl

@[simp, grind =] theorem ex4Base_apply (t : ℝ) :
    ex4Base t = t ^ (-3 / 2 : ℝ) := rfl

private lemma ex4Base_derivs :
    ContDiffOn ℝ 3 ex4Base (Set.Ioi 0) ∧
    (∀ t ∈ Set.Ioi (0 : ℝ), deriv ex4Base t = (-3 / 2 : ℝ) * t ^ (-5 / 2 : ℝ)) ∧
    (∀ t ∈ Set.Ioi (0 : ℝ), iteratedDeriv 2 ex4Base t = (15 / 4 : ℝ) * t ^ (-7 / 2 : ℝ)) ∧
    (∀ t ∈ Set.Ioi (0 : ℝ), iteratedDeriv 3 ex4Base t = (-105 / 8 : ℝ) * t ^ (-9 / 2 : ℝ)) := by
  have h1 : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt ex4Base ((-3 / 2 : ℝ) * t ^ (-5 / 2 : ℝ)) t :=
    fun t ht ↦ by
      convert (Real.hasDerivAt_rpow_const (p := (-3 / 2 : ℝ))
        (Or.inl (ne_of_gt ht))).const_mul (1 : ℝ) using 1
      · funext s; simp only [ex4Base_def, one_mul]
      · norm_num
  have h2 : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ (-3 / 2 : ℝ) * s ^ (-5 / 2 : ℝ))
        ((15 / 4 : ℝ) * t ^ (-7 / 2 : ℝ)) t := fun t ht ↦ by
    convert (Real.hasDerivAt_rpow_const (p := (-5 / 2 : ℝ))
      (Or.inl (ne_of_gt ht))).const_mul (-3 / 2 : ℝ) using 1
    norm_num
    ring
  have h3 : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ (15 / 4 : ℝ) * s ^ (-7 / 2 : ℝ))
        ((-105 / 8 : ℝ) * t ^ (-9 / 2 : ℝ)) t := fun t ht ↦ by
    convert (Real.hasDerivAt_rpow_const (p := (-7 / 2 : ℝ))
      (Or.inl (ne_of_gt ht))).const_mul (15 / 4 : ℝ) using 1
    norm_num
    ring
  have hc3 : ContinuousOn (fun s : ℝ ↦ (-105 / 8 : ℝ) * s ^ (-9 / 2 : ℝ)) (Set.Ioi 0) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht))
  exact ⟨contDiffOn_three_Ioi h1 h2 h3 hc3,
    deriv_eq_on_Ioi h1, iteratedDeriv2_eq_on_Ioi h1 h2, iteratedDeriv3_eq_on_Ioi h1 h2 h3⟩

/-- For any `δ : ℝ` and `t > 0`, the recovered coefficient from `x₀(t) = t^(-3/2)` is
`γ₀(t; δ) = (8 δ t^3 - 105) / (12 t^2)`. -/
theorem ex4Base_recoveredGamma_general (δ : ℝ) :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      recoveredGamma ex4Base δ t = (8 * δ * t ^ 3 - 105) / (12 * t ^ 2) := by
  intro t ht
  obtain ⟨_, hd1, _, hd3⟩ := ex4Base_derivs
  rw [recoveredGamma_def, ex4Base_def, hd1 t ht, hd3 t ht]
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h1 : t ^ (-9 / 2 : ℝ) = (Real.sqrt t) ^ (-9 : ℤ) := by
    simpa [show ((-9 : ℤ) : ℝ) / 2 = -9 / 2 by norm_num] using rpow_half_intCast ht (-9)
  have h2 : t ^ (-3 / 2 : ℝ) = (Real.sqrt t) ^ (-3 : ℤ) := by
    simpa [show ((-3 : ℤ) : ℝ) / 2 = -3 / 2 by norm_num] using rpow_half_intCast ht (-3)
  have h3 : t ^ (-5 / 2 : ℝ) = (Real.sqrt t) ^ (-5 : ℤ) := by
    simpa [show ((-5 : ℤ) : ℝ) / 2 = -5 / 2 by norm_num] using rpow_half_intCast ht (-5)
  have ht_sq : t = (Real.sqrt t) ^ 2 := (Real.sq_sqrt ht.le).symm
  rw [h1, h2, h3]
  simp only [zpow_neg]
  set s := Real.sqrt t
  rw [ht_sq]
  field_simp [hs]
  ring

/-- For `δ = -27 / 8` and `t > 0`, the recovered coefficient from `x₀(t) = t^(-3/2)` is
`γ(t) = -(9 t^3 + 35) / (4 t^2)`. -/
theorem ex4Base_recoveredGamma :
    ∀ t ∈ Set.Ioi (0 : ℝ), recoveredGamma ex4Base (-27 / 8) t = ex4Gamma t := by
  intro t ht
  rw [ex4Base_recoveredGamma_general (-27 / 8) t ht, ex4Gamma_def]
  have ht0 : t ≠ 0 := ne_of_gt ht
  field_simp [ht0]
  ring

/-- `ex4Base` solves the trace-free third-order ODE `u''' + ex4Gamma(t) u' - (27/8) u = 0` on
`Set.Ioi 0`. -/
theorem ex4Base_solves_ode :
    SolvesTraceFreeThirdOrderODE ex4Gamma (-27 / 8) ex4Base (Set.Ioi 0) := by
  intro t ht
  rw [← ex4Base_recoveredGamma t ht]
  refine recoveredGamma_spec (fun s hs ↦ ?_) t ht
  rw [ex4Base_derivs.2.1 s hs]
  exact mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos hs _).ne'

/-- On `t > 0`, dividing the order-reduction second-order ODE for `x₀(t) = t^(-3/2)` and
`γ(t) = -(9 t^3 + 35) / (4 t^2)` by `x₀(t)` yields the monic equation
`w'' - (9 / (2 t)) w' + (-9 t / 4 + 5 / (2 t^2)) w = 0`. -/
theorem ex4_reducedODE_div_iff {w : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    (ex4Base t * iteratedDeriv 2 w t + 3 * deriv ex4Base t * deriv w t +
      (3 * iteratedDeriv 2 ex4Base t + ex4Gamma t * ex4Base t) * w t = 0) ↔
    (iteratedDeriv 2 w t - (9 / (2 * t)) * deriv w t +
      (-9 * t / 4 + 5 / (2 * t ^ 2)) * w t = 0) := by
  obtain ⟨_, hd1, hd2, _⟩ := ex4Base_derivs
  rw [ex4Base_def, hd1 t ht, hd2 t ht, ex4Gamma_def]
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hm32 : t ^ (-3 / 2 : ℝ) = (Real.sqrt t) ^ (-3 : ℤ) := by
    simpa [show ((-3 : ℤ) : ℝ) / 2 = -3 / 2 by norm_num] using rpow_half_intCast ht (-3)
  have hm52 : t ^ (-5 / 2 : ℝ) = (Real.sqrt t) ^ (-5 : ℤ) := by
    simpa [show ((-5 : ℤ) : ℝ) / 2 = -5 / 2 by norm_num] using rpow_half_intCast ht (-5)
  have hm72 : t ^ (-7 / 2 : ℝ) = (Real.sqrt t) ^ (-7 : ℤ) := by
    simpa [show ((-7 : ℤ) : ℝ) / 2 = -7 / 2 by norm_num] using rpow_half_intCast ht (-7)
  have ht_sq : t = (Real.sqrt t) ^ 2 := (Real.sq_sqrt ht.le).symm
  rw [hm32, hm52, hm72]
  simp only [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, show (5 : ℤ) = (5 : ℕ) from rfl,
    show (7 : ℤ) = (7 : ℕ) from rfl, zpow_natCast]
  set s := Real.sqrt t
  rw [ht_sq]
  have hfac : (s ^ 3)⁻¹ * iteratedDeriv 2 w (s ^ 2) +
      3 * (-3 / 2 * (s ^ 5)⁻¹) * deriv w (s ^ 2) +
      (3 * (15 / 4 * (s ^ 7)⁻¹) + -(9 * (s ^ 2) ^ 3 + 35) / (4 * (s ^ 2) ^ 2) * (s ^ 3)⁻¹) *
        w (s ^ 2) =
      (s ^ 3)⁻¹ * (iteratedDeriv 2 w (s ^ 2) - 9 / (2 * s ^ 2) * deriv w (s ^ 2) +
        (-9 * s ^ 2 / 4 + 5 / (2 * (s ^ 2) ^ 2)) * w (s ^ 2)) := by
    field_simp [hs]
    ring
  rw [hfac, mul_eq_zero, or_iff_right (inv_ne_zero (pow_ne_zero 3 hs))]

/-- First reduced fundamental solution `w₁(t) = (3 / 2) (t^2 - √t) exp(t^(3/2))`. -/
noncomputable def ex4W₁ (t : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (t ^ 2 - Real.sqrt t) * Real.exp (t ^ (3 / 2 : ℝ))

theorem ex4W₁_def (t : ℝ) :
    ex4W₁ t = (3 / 2 : ℝ) * (t ^ 2 - Real.sqrt t) * Real.exp (t ^ (3 / 2 : ℝ)) := rfl

@[simp, grind =] theorem ex4W₁_apply (t : ℝ) :
    ex4W₁ t = (3 / 2 : ℝ) * (t ^ 2 - Real.sqrt t) * Real.exp (t ^ (3 / 2 : ℝ)) := rfl

/-- Second reduced fundamental solution `w₂(t) = -(3 / 2) (t^2 + √t) exp(-t^(3/2))`. -/
noncomputable def ex4W₂ (t : ℝ) : ℝ :=
  -(3 / 2 : ℝ) * (t ^ 2 + Real.sqrt t) * Real.exp (-(t ^ (3 / 2 : ℝ)))

theorem ex4W₂_def (t : ℝ) :
    ex4W₂ t = -(3 / 2 : ℝ) * (t ^ 2 + Real.sqrt t) * Real.exp (-(t ^ (3 / 2 : ℝ))) := rfl

@[simp, grind =] theorem ex4W₂_apply (t : ℝ) :
    ex4W₂ t = -(3 / 2 : ℝ) * (t ^ 2 + Real.sqrt t) * Real.exp (-(t ^ (3 / 2 : ℝ))) := rfl

private lemma ex4W_derivs_general (a b σ : ℝ) (hσ : σ ^ 2 = 1) :
    let w : ℝ → ℝ := fun s ↦ (a * s ^ (2 : ℝ) + b * s ^ (1 / 2 : ℝ) + 0 * s ^ (0 : ℝ)) *
      Real.exp (σ * s ^ (3 / 2 : ℝ))
    let w₁ : ℝ → ℝ := fun s ↦
      ((3 / 2 : ℝ) * σ * a * s ^ (5 / 2 : ℝ) + (2 * a + 3 / 2 * σ * b) * s ^ (1 : ℝ) +
        (1 / 2 : ℝ) * b * s ^ (-1 / 2 : ℝ)) * Real.exp (σ * s ^ (3 / 2 : ℝ))
    let w₂ : ℝ → ℝ := fun s ↦
      ((9 / 4 : ℝ) * a * s ^ (3 : ℝ) + ((27 / 4 : ℝ) * σ * a + (9 / 4 : ℝ) * b) * s ^ (3 / 2 : ℝ) +
        (2 * a + (9 / 4 : ℝ) * σ * b) * s ^ (0 : ℝ)) * Real.exp (σ * s ^ (3 / 2 : ℝ)) -
      ((1 / 4 : ℝ) * b * s ^ (-3 / 2 : ℝ)) * Real.exp (σ * s ^ (3 / 2 : ℝ))
    ContDiffOn ℝ 2 w (Set.Ioi 0) ∧
    (∀ t ∈ Set.Ioi (0 : ℝ), deriv w t = w₁ t) ∧
    (∀ t ∈ Set.Ioi (0 : ℝ), iteratedDeriv 2 w t = w₂ t) := by
  intro w w₁ w₂
  have h1 : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt w (w₁ t) t := fun t ht ↦ by
    have hd := hasDerivAt_rpow_exp_combo a b 0 2 (1 / 2) 0 σ ht
    convert hd using 1
    have h52 : t ^ (2 : ℝ) * t ^ (1 / 2 : ℝ) = t ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_add ht]; norm_num
    have h11 : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t ^ (1 : ℝ) := by
      rw [← Real.rpow_add ht]; norm_num
    simp only [w₁, show (2 : ℝ) - 1 = 1 by norm_num, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num,
      zero_mul, add_zero]
    linear_combination (3 / 2 * σ * a * Real.exp (σ * t ^ (3 / 2 : ℝ))) * h52.symm +
      (3 / 2 * σ * b * Real.exp (σ * t ^ (3 / 2 : ℝ))) * h11.symm
  have h2 : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt w₁ (w₂ t) t := fun t ht ↦ by
    have hd := hasDerivAt_rpow_exp_combo
      ((3 / 2 : ℝ) * σ * a) (2 * a + 3 / 2 * σ * b) ((1 / 2 : ℝ) * b) (5 / 2) 1 (-1 / 2) σ ht
    convert hd using 1
    have h30 : t ^ (5 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t ^ (3 : ℝ) := by
      rw [← Real.rpow_add ht]; norm_num
    have h32 : t ^ (1 : ℝ) * t ^ (1 / 2 : ℝ) = t ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add ht]; norm_num
    have h00 : t ^ (-1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t ^ (0 : ℝ) := by
      rw [← Real.rpow_add ht]; norm_num
    simp only [w₂, show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num,
      show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num]
    rcases sq_eq_one_iff.mp hσ with rfl | rfl
    · linear_combination (9 / 4 * a * Real.exp (1 * t ^ (3 / 2 : ℝ))) * h30.symm +
        ((3 * 1 * a + 9 / 4 * b) * Real.exp (1 * t ^ (3 / 2 : ℝ))) * h32.symm +
        (3 / 4 * 1 * b * Real.exp (1 * t ^ (3 / 2 : ℝ))) * h00.symm
    · linear_combination (9 / 4 * a * Real.exp (-1 * t ^ (3 / 2 : ℝ))) * h30.symm +
        ((3 * (-1) * a + 9 / 4 * b) * Real.exp (-1 * t ^ (3 / 2 : ℝ))) * h32.symm +
        (3 / 4 * (-1) * b * Real.exp (-1 * t ^ (3 / 2 : ℝ))) * h00.symm
  have hc2 : ContinuousOn w₂ (Set.Ioi 0) :=
    (continuousOn_rpow_exp_combo ((9 / 4 : ℝ) * a) ((27 / 4 : ℝ) * σ * a + (9 / 4 : ℝ) * b)
      (2 * a + (9 / 4 : ℝ) * σ * b) 3 (3 / 2) 0 σ).sub
      ((continuousOn_const.mul (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht))).mul
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht)))))
  exact ⟨contDiffOn_two_Ioi h1 h2 hc2, deriv_eq_on_Ioi h1, iteratedDeriv2_eq_on_Ioi h1 h2⟩

private lemma ex4W₁_eq_combo :
    ex4W₁ = fun s : ℝ ↦
      ((3 / 2 : ℝ) * s ^ (2 : ℝ) + (-3 / 2 : ℝ) * s ^ (1 / 2 : ℝ) + 0 * s ^ (0 : ℝ)) *
        Real.exp ((1 : ℝ) * s ^ (3 / 2 : ℝ)) := by
  funext s
  rw [ex4W₁_def, Real.sqrt_eq_rpow, Real.rpow_two, one_mul]
  simp only [Real.rpow_zero]
  ring

private lemma ex4W₂_eq_combo :
    ex4W₂ = fun s : ℝ ↦
      ((-3 / 2 : ℝ) * s ^ (2 : ℝ) + (-3 / 2 : ℝ) * s ^ (1 / 2 : ℝ) + 0 * s ^ (0 : ℝ)) *
        Real.exp ((-1 : ℝ) * s ^ (3 / 2 : ℝ)) := by
  funext s
  rw [ex4W₂_def, Real.sqrt_eq_rpow, Real.rpow_two, neg_one_mul]
  simp only [Real.rpow_zero]
  ring

private lemma ex4W_derivs_Ioi :
    ContDiffOn ℝ 2 ex4W₁ (Set.Ioi 0) ∧
    ContDiffOn ℝ 2 ex4W₂ (Set.Ioi 0) ∧
    (∀ t ∈ Set.Ioi (0 : ℝ), deriv ex4W₁ t =
      ((9 / 4 : ℝ) * t ^ (5 / 2 : ℝ) + (3 / 4 : ℝ) * t ^ (1 : ℝ) -
        (3 / 4 : ℝ) * t ^ (-1 / 2 : ℝ)) * Real.exp (t ^ (3 / 2 : ℝ))) ∧
    (∀ t ∈ Set.Ioi (0 : ℝ), iteratedDeriv 2 ex4W₁ t =
      ((27 / 8 : ℝ) * t ^ (3 : ℝ) + (27 / 4 : ℝ) * t ^ (3 / 2 : ℝ) - (3 / 8 : ℝ) +
        (3 / 8 : ℝ) * t ^ (-3 / 2 : ℝ)) * Real.exp (t ^ (3 / 2 : ℝ))) ∧
    (∀ t ∈ Set.Ioi (0 : ℝ), deriv ex4W₂ t =
      ((9 / 4 : ℝ) * t ^ (5 / 2 : ℝ) - (3 / 4 : ℝ) * t ^ (1 : ℝ) -
        (3 / 4 : ℝ) * t ^ (-1 / 2 : ℝ)) * Real.exp (-(t ^ (3 / 2 : ℝ)))) ∧
    (∀ t ∈ Set.Ioi (0 : ℝ), iteratedDeriv 2 ex4W₂ t =
      (-(27 / 8 : ℝ) * t ^ (3 : ℝ) + (27 / 4 : ℝ) * t ^ (3 / 2 : ℝ) + (3 / 8 : ℝ) +
        (3 / 8 : ℝ) * t ^ (-3 / 2 : ℝ)) * Real.exp (-(t ^ (3 / 2 : ℝ)))) := by
  obtain ⟨hc1, hd1, hdd1⟩ := ex4W_derivs_general (3 / 2) (-3 / 2) 1 (by norm_num)
  obtain ⟨hc2, hd2, hdd2⟩ := ex4W_derivs_general (-3 / 2) (-3 / 2) (-1) (by norm_num)
  rw [← ex4W₁_eq_combo] at hc1 hd1 hdd1
  rw [← ex4W₂_eq_combo] at hc2 hd2 hdd2
  refine ⟨hc1, hc2, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hd1 t ht]; norm_num; ring
  · rw [hdd1 t ht]; simp only [Real.rpow_zero]; norm_num; ring
  · rw [hd2 t ht]; norm_num; ring
  · rw [hdd2 t ht]; simp only [Real.rpow_zero]; norm_num; ring

private lemma ex4W_param_solves_reducedODE (σ : ℝ) (hσ : σ ^ 2 = 1) :
    let w : ℝ → ℝ := fun s ↦
      ((3 / 2 : ℝ) * σ * s ^ (2 : ℝ) + (-3 / 2 : ℝ) * s ^ (1 / 2 : ℝ) + 0 * s ^ (0 : ℝ)) *
        Real.exp (σ * s ^ (3 / 2 : ℝ))
    ∀ t ∈ Set.Ioi (0 : ℝ),
      ex4Base t * iteratedDeriv 2 w t + 3 * deriv ex4Base t * deriv w t +
        (3 * iteratedDeriv 2 ex4Base t + ex4Gamma t * ex4Base t) * w t = 0 := by
  intro w t ht
  obtain ⟨_, hd1, hdd1⟩ := ex4W_derivs_general ((3 / 2 : ℝ) * σ) (-3 / 2) σ hσ
  obtain ⟨_, hb1, hb2, _⟩ := ex4Base_derivs
  rw [ex4Base_def, hb1 t ht, hb2 t ht, ex4Gamma_def, hd1 t ht, hdd1 t ht]
  dsimp only [w]
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hm32 : t ^ (-3 / 2 : ℝ) = (Real.sqrt t) ^ (-3 : ℤ) := by
    simpa [show ((-3 : ℤ) : ℝ) / 2 = -3 / 2 by norm_num] using rpow_half_intCast ht (-3)
  have hm52 : t ^ (-5 / 2 : ℝ) = (Real.sqrt t) ^ (-5 : ℤ) := by
    simpa [show ((-5 : ℤ) : ℝ) / 2 = -5 / 2 by norm_num] using rpow_half_intCast ht (-5)
  have hm72 : t ^ (-7 / 2 : ℝ) = (Real.sqrt t) ^ (-7 : ℤ) := by
    simpa [show ((-7 : ℤ) : ℝ) / 2 = -7 / 2 by norm_num] using rpow_half_intCast ht (-7)
  have h52 : t ^ (5 / 2 : ℝ) = (Real.sqrt t) ^ (5 : ℤ) := by
    simpa [show ((5 : ℤ) : ℝ) / 2 = 5 / 2 by norm_num] using rpow_half_intCast ht 5
  have h2 : t ^ (2 : ℝ) = (Real.sqrt t) ^ (4 : ℤ) := by
    rw [show (2 : ℝ) = ((4 : ℤ) : ℝ) / 2 by norm_num]
    exact rpow_half_intCast ht 4
  have h1 : t ^ (1 : ℝ) = (Real.sqrt t) ^ (2 : ℤ) := by
    rw [Real.rpow_one]
    norm_num
    exact (Real.sq_sqrt ht.le).symm
  have h12 : t ^ (1 / 2 : ℝ) = (Real.sqrt t) ^ (1 : ℤ) := by
    simpa [show ((1 : ℤ) : ℝ) / 2 = 1 / 2 by norm_num] using rpow_half_intCast ht 1
  have hm12 : t ^ (-1 / 2 : ℝ) = (Real.sqrt t) ^ (-1 : ℤ) := by
    simpa [show ((-1 : ℤ) : ℝ) / 2 = -1 / 2 by norm_num] using rpow_half_intCast ht (-1)
  have h3 : t ^ (3 : ℝ) = (Real.sqrt t) ^ (6 : ℤ) := by
    rw [show (3 : ℝ) = ((6 : ℤ) : ℝ) / 2 by norm_num]
    exact rpow_half_intCast ht 6
  have h32 : t ^ (3 / 2 : ℝ) = (Real.sqrt t) ^ (3 : ℤ) := by
    simpa [show ((3 : ℤ) : ℝ) / 2 = 3 / 2 by norm_num] using rpow_half_intCast ht 3
  have ht_sq : t = (Real.sqrt t) ^ 2 := (Real.sq_sqrt ht.le).symm
  rw [hm32, hm52, hm72, h52, h2, h1, h12, hm12, h3, h32, Real.rpow_zero]
  simp only [zpow_neg, zpow_one]
  set s := Real.sqrt t
  rw [ht_sq]
  rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> · field_simp [hs]; ring

/-- `ex4W₁` solves the reduced second-order ODE `x₀ w'' + 3 x₀' w' + (3 x₀'' + γ x₀) w = 0` on
`Set.Ioi 0`. -/
theorem ex4W₁_solves_reducedODE :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      ex4Base t * iteratedDeriv 2 ex4W₁ t + 3 * deriv ex4Base t * deriv ex4W₁ t +
        (3 * iteratedDeriv 2 ex4Base t + ex4Gamma t * ex4Base t) * ex4W₁ t = 0 := by
  intro t ht
  have hw1 : ex4W₁ = fun s : ℝ ↦
      ((3 / 2 : ℝ) * 1 * s ^ (2 : ℝ) + (-3 / 2 : ℝ) * s ^ (1 / 2 : ℝ) + 0 * s ^ (0 : ℝ)) *
        Real.exp ((1 : ℝ) * s ^ (3 / 2 : ℝ)) := by
    rw [ex4W₁_eq_combo]
    simp only [mul_one]
  rw [hw1]
  exact ex4W_param_solves_reducedODE 1 (by norm_num) t ht

/-- `ex4W₂` solves the reduced second-order ODE `x₀ w'' + 3 x₀' w' + (3 x₀'' + γ x₀) w = 0` on
`Set.Ioi 0`. -/
theorem ex4W₂_solves_reducedODE :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      ex4Base t * iteratedDeriv 2 ex4W₂ t + 3 * deriv ex4Base t * deriv ex4W₂ t +
        (3 * iteratedDeriv 2 ex4Base t + ex4Gamma t * ex4Base t) * ex4W₂ t = 0 := by
  intro t ht
  have hw2 : ex4W₂ = fun s : ℝ ↦
      ((3 / 2 : ℝ) * (-1) * s ^ (2 : ℝ) + (-3 / 2 : ℝ) * s ^ (1 / 2 : ℝ) + 0 * s ^ (0 : ℝ)) *
        Real.exp ((-1 : ℝ) * s ^ (3 / 2 : ℝ)) := by
    rw [ex4W₂_eq_combo]
    ring_nf
  rw [hw2]
  exact ex4W_param_solves_reducedODE (-1) (by norm_num) t ht

/-- `2 × 2` Wronskian of `(ex4W₁, ex4W₂)` on `Set.Ioi 0`:
`w₁(t) w₂'(t) - w₁'(t) w₂(t) = (27 / 4) t^(9/2)`. -/
theorem ex4W_wronskian :
    ∀ t ∈ Set.Ioi (0 : ℝ),
      ex4W₁ t * deriv ex4W₂ t - deriv ex4W₁ t * ex4W₂ t = (27 / 4 : ℝ) * t ^ (9 / 2 : ℝ) := by
  intro t ht
  obtain ⟨_, _, hd1, _, hd2, _⟩ := ex4W_derivs_Ioi
  rw [ex4W₁_def, ex4W₂_def, hd1 t ht, hd2 t ht]
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hexp : Real.exp (t ^ (3 / 2 : ℝ)) * Real.exp (-(t ^ (3 / 2 : ℝ))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h52 : t ^ (5 / 2 : ℝ) = (Real.sqrt t) ^ (5 : ℤ) := by
    simpa [show ((5 : ℤ) : ℝ) / 2 = 5 / 2 by norm_num] using rpow_half_intCast ht 5
  have h1 : t ^ (1 : ℝ) = (Real.sqrt t) ^ (2 : ℤ) := by
    rw [Real.rpow_one]
    norm_num
    exact (Real.sq_sqrt ht.le).symm
  have hm12 : t ^ (-1 / 2 : ℝ) = (Real.sqrt t) ^ (-1 : ℤ) := by
    simpa [show ((-1 : ℤ) : ℝ) / 2 = -1 / 2 by norm_num] using rpow_half_intCast ht (-1)
  have h92 : t ^ (9 / 2 : ℝ) = (Real.sqrt t) ^ (9 : ℤ) := by
    simpa [show ((9 : ℤ) : ℝ) / 2 = 9 / 2 by norm_num] using rpow_half_intCast ht 9
  have ht_sq : t = (Real.sqrt t) ^ 2 := (Real.sq_sqrt ht.le).symm
  have hmul_id :
      ((3 / 2 : ℝ) * (t ^ 2 - Real.sqrt t) * Real.exp (t ^ (3 / 2 : ℝ))) *
          (((9 / 4 : ℝ) * t ^ (5 / 2 : ℝ) - (3 / 4 : ℝ) * t ^ (1 : ℝ) -
            (3 / 4 : ℝ) * t ^ (-1 / 2 : ℝ)) * Real.exp (-(t ^ (3 / 2 : ℝ)))) -
        (((9 / 4 : ℝ) * t ^ (5 / 2 : ℝ) + (3 / 4 : ℝ) * t ^ (1 : ℝ) -
            (3 / 4 : ℝ) * t ^ (-1 / 2 : ℝ)) * Real.exp (t ^ (3 / 2 : ℝ))) *
          (-(3 / 2 : ℝ) * (t ^ 2 + Real.sqrt t) * Real.exp (-(t ^ (3 / 2 : ℝ)))) =
      (Real.exp (t ^ (3 / 2 : ℝ)) * Real.exp (-(t ^ (3 / 2 : ℝ)))) *
        ((3 / 2 : ℝ) * (t ^ 2 - Real.sqrt t) *
            ((9 / 4 : ℝ) * t ^ (5 / 2 : ℝ) - (3 / 4 : ℝ) * t ^ (1 : ℝ) -
              (3 / 4 : ℝ) * t ^ (-1 / 2 : ℝ)) +
          (3 / 2 : ℝ) * (t ^ 2 + Real.sqrt t) *
            ((9 / 4 : ℝ) * t ^ (5 / 2 : ℝ) + (3 / 4 : ℝ) * t ^ (1 : ℝ) -
              (3 / 4 : ℝ) * t ^ (-1 / 2 : ℝ))) := by
    ring
  rw [hmul_id, hexp, one_mul, h52, h1, hm12, h92]
  simp only [zpow_neg]
  set s := Real.sqrt t
  rw [ht_sq]
  field_simp [hs]
  ring

/-- Solution triple for the order-reduction construction:
`x(t) = t^(-3/2)`, `y(t) = (1 - 2 t^(-3/2)) exp(t^(3/2))`,
`z(t) = (1 + 2 t^(-3/2)) exp(-t^(3/2))`. -/
noncomputable def ex4Triple : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun t ↦ t ^ (-3 / 2 : ℝ),
   fun t ↦ (1 - 2 * t ^ (-3 / 2 : ℝ)) * Real.exp (t ^ (3 / 2 : ℝ)),
   fun t ↦ (1 + 2 * t ^ (-3 / 2 : ℝ)) * Real.exp (-(t ^ (3 / 2 : ℝ))))

theorem ex4Triple_def :
    ex4Triple =
      (fun t ↦ t ^ (-3 / 2 : ℝ),
       fun t ↦ (1 - 2 * t ^ (-3 / 2 : ℝ)) * Real.exp (t ^ (3 / 2 : ℝ)),
       fun t ↦ (1 + 2 * t ^ (-3 / 2 : ℝ)) * Real.exp (-(t ^ (3 / 2 : ℝ)))) := rfl

private noncomputable def ex4Y₁ (t : ℝ) : ℝ :=
  (t ^ (3 / 2 : ℝ) - 2) * Real.exp (t ^ (3 / 2 : ℝ))

private noncomputable def ex4Y₂ (t : ℝ) : ℝ :=
  (t ^ (3 / 2 : ℝ) + 2) * Real.exp (-(t ^ (3 / 2 : ℝ)))

private lemma ex4Y_hasDerivAt :
    (∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt ex4Y₁ (ex4W₁ t) t) ∧
    (∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt ex4Y₂ (ex4W₂ t) t) := by
  constructor
  · intro t ht
    have hd := hasDerivAt_rpow_exp_combo 1 0 (-2) (3 / 2) 0 0 1 ht
    convert hd using 1
    · funext s; simp [ex4Y₁]; ring
    · rw [ex4W₁_def, Real.sqrt_eq_rpow]
      have h2 : t ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t ^ 2 := by
        rw [← Real.rpow_add ht]
        norm_num
      simp only [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.rpow_zero, mul_zero, zero_mul,
        add_zero, mul_one, one_mul]
      linear_combination -(3 / 2 * Real.exp (t ^ (3 / 2 : ℝ))) * h2
  · intro t ht
    have hd := hasDerivAt_rpow_exp_combo 1 0 2 (3 / 2) 0 0 (-1) ht
    convert hd using 1
    · funext s; simp [ex4Y₂]
    · rw [ex4W₂_def, Real.sqrt_eq_rpow]
      have h2 : t ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t ^ 2 := by
        rw [← Real.rpow_add ht]
        norm_num
      simp only [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.rpow_zero, mul_zero, zero_mul,
        add_zero, mul_one, one_mul, neg_one_mul]
      linear_combination (3 / 2 * Real.exp (-(t ^ (3 / 2 : ℝ)))) * h2

private lemma ex4Triple_eqOn_orderReduction :
    let (x, y, z) := ex4Triple
    let (x₀, y₀, z₀) := orderReductionTriple ex4Base ex4Y₁ ex4Y₂
    Set.EqOn x x₀ (Set.Ioi 0) ∧
    Set.EqOn y y₀ (Set.Ioi 0) ∧
    Set.EqOn z z₀ (Set.Ioi 0) := by
  rw [ex4Triple_def, orderReductionTriple_def]
  refine ⟨fun _ _ ↦ rfl, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only [ex4Base, ex4Y₁]
    have hprod : t ^ (-3 / 2 : ℝ) * t ^ (3 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add ht, show (-3 / 2 : ℝ) + 3 / 2 = 0 by norm_num, Real.rpow_zero]
    linear_combination Real.exp (t ^ (3 / 2 : ℝ)) * hprod.symm
  · dsimp only [ex4Base, ex4Y₂]
    have hprod : t ^ (-3 / 2 : ℝ) * t ^ (3 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add ht, show (-3 / 2 : ℝ) + 3 / 2 = 0 by norm_num, Real.rpow_zero]
    linear_combination Real.exp (-(t ^ (3 / 2 : ℝ))) * hprod.symm

private lemma ex4Triple_eventuallyEq_orderReduction {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    (fun s ↦ (1 - 2 * s ^ (-3 / 2 : ℝ)) * Real.exp (s ^ (3 / 2 : ℝ))) =ᶠ[𝓝 t]
      (fun s ↦ ex4Base s * ex4Y₁ s) ∧
    (fun s ↦ (1 + 2 * s ^ (-3 / 2 : ℝ)) * Real.exp (-(s ^ (3 / 2 : ℝ)))) =ᶠ[𝓝 t]
      (fun s ↦ ex4Base s * ex4Y₂ s) := by
  obtain ⟨_, hy_eq, hz_eq⟩ := ex4Triple_eqOn_orderReduction
  exact ⟨eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds ht, hy_eq⟩,
    eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds ht, hz_eq⟩⟩

/-- Integral representation of `ex4Triple` from basepoint `t₀ = 1`:
`y(t) = x₀(t) (-e + ∫ s in 1..t, w₁(s))` and
`z(t) = x₀(t) (3 e⁻¹ + ∫ s in 1..t, w₂(s))` for all `t > 0`. -/
theorem ex4Triple_integral_eq :
    let (_, y, z) := ex4Triple
    ∀ t ∈ Set.Ioi (0 : ℝ),
      y t = ex4Base t * (-Real.exp 1 + ∫ s in (1 : ℝ)..t, ex4W₁ s) ∧
      z t = ex4Base t * (3 * Real.exp (-1) + ∫ s in (1 : ℝ)..t, ex4W₂ s) := by
  rw [ex4Triple_def]
  dsimp only
  intro t ht
  obtain ⟨hc1, hc2, _, _, _, _⟩ := ex4W_derivs_Ioi
  have hsub : Set.uIcc (1 : ℝ) t ⊆ Set.Ioi 0 :=
    convex_Ioi (0 : ℝ) |>.ordConnected.uIcc_subset (by norm_num) ht
  have hint1 : ∫ s in (1 : ℝ)..t, ex4W₁ s = ex4Y₁ t - ex4Y₁ 1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ ex4Y_hasDerivAt.1 s (hsub hs)) (hc1.continuousOn.mono hsub).intervalIntegrable
  have hint2 : ∫ s in (1 : ℝ)..t, ex4W₂ s = ex4Y₂ t - ex4Y₂ 1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ ex4Y_hasDerivAt.2 s (hsub hs)) (hc2.continuousOn.mono hsub).intervalIntegrable
  have hY1_1 : ex4Y₁ 1 = -Real.exp 1 := by
    simp [ex4Y₁]
    ring
  have hY2_1 : ex4Y₂ 1 = 3 * Real.exp (-1) := by
    simp [ex4Y₂]
    ring
  rw [hint1, hint2, hY1_1, hY2_1]
  have hy_eq : (1 - 2 * t ^ (-3 / 2 : ℝ)) * Real.exp (t ^ (3 / 2 : ℝ)) = ex4Base t * ex4Y₁ t :=
    ex4Triple_eqOn_orderReduction.2.1 ht
  have hz_eq : (1 + 2 * t ^ (-3 / 2 : ℝ)) * Real.exp (-(t ^ (3 / 2 : ℝ))) = ex4Base t * ex4Y₂ t :=
    ex4Triple_eqOn_orderReduction.2.2 ht
  refine ⟨?_, ?_⟩
  · rw [hy_eq]; ring
  · rw [hz_eq]; ring

/-- `ex4Triple` solves `u''' + ex4Gamma(t) u' - (27/8) u = 0` on `Set.Ioi 0` and satisfies
`SatisfiesWronskianNonvanishing` on `Set.Ioi 0`. -/
theorem ex4Triple_solves_ode :
    let (x, y, z) := ex4Triple
    SolvesTraceFreeThirdOrderODE ex4Gamma (-27 / 8) x (Set.Ioi 0) ∧
    SolvesTraceFreeThirdOrderODE ex4Gamma (-27 / 8) y (Set.Ioi 0) ∧
    SolvesTraceFreeThirdOrderODE ex4Gamma (-27 / 8) z (Set.Ioi 0) ∧
    SatisfiesWronskianNonvanishing x y z (Set.Ioi 0) := by
  rw [ex4Triple_def]
  dsimp only
  obtain ⟨hc1, hc2, _, _, _, _⟩ := ex4W_derivs_Ioi
  obtain ⟨hx₀_cd, _, _, _⟩ := ex4Base_derivs
  have hred := orderReduction_fundamentalTriple_of_solves isOpen_Ioi (δ := (-27 / 8 : ℝ))
    (by norm_num) hx₀_cd hc1 hc2 ex4Y_hasDerivAt.1 ex4Y_hasDerivAt.2 ex4Base_solves_ode
    (fun t ht ↦ (Real.rpow_pos_of_pos ht _).ne')
    (fun t ht ↦ by
      rw [ex4W_wronskian t ht]
      exact mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos ht _).ne')
    ex4W₁_solves_reducedODE ex4W₂_solves_reducedODE
  rw [orderReductionTriple_def] at hred
  dsimp only at hred
  obtain ⟨_, hy_eq, hz_eq⟩ := ex4Triple_eqOn_orderReduction
  refine ⟨hred.1, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hevy, _⟩ := ex4Triple_eventuallyEq_orderReduction ht
    rw [hevy.deriv_eq, hevy.iteratedDeriv_eq 3, hy_eq ht]
    exact hred.2.1 t ht
  · obtain ⟨_, hevz⟩ := ex4Triple_eventuallyEq_orderReduction ht
    rw [hevz.deriv_eq, hevz.iteratedDeriv_eq 3, hz_eq ht]
    exact hred.2.2.1 t ht
  · obtain ⟨hevy, hevz⟩ := ex4Triple_eventuallyEq_orderReduction ht
    have hw_eq : wronskian3 ex4Base
        (fun s ↦ (1 - 2 * s ^ (-3 / 2 : ℝ)) * Real.exp (s ^ (3 / 2 : ℝ)))
        (fun s ↦ (1 + 2 * s ^ (-3 / 2 : ℝ)) * Real.exp (-(s ^ (3 / 2 : ℝ)))) t =
        wronskian3 ex4Base (fun s ↦ ex4Base s * ex4Y₁ s) (fun s ↦ ex4Base s * ex4Y₂ s) t := by
      simp only [wronskian3_eq, hevy.deriv_eq, hevz.deriv_eq,
        hevy.iteratedDeriv_eq 2, hevz.iteratedDeriv_eq 2, hy_eq ht, hz_eq ht]
    have hwd_eq : wronskian3Deriv ex4Base
        (fun s ↦ (1 - 2 * s ^ (-3 / 2 : ℝ)) * Real.exp (s ^ (3 / 2 : ℝ)))
        (fun s ↦ (1 + 2 * s ^ (-3 / 2 : ℝ)) * Real.exp (-(s ^ (3 / 2 : ℝ)))) t =
        wronskian3Deriv ex4Base (fun s ↦ ex4Base s * ex4Y₁ s)
          (fun s ↦ ex4Base s * ex4Y₂ s) t := by
      simp only [wronskian3Deriv_eq, hevy.deriv_eq, hevz.deriv_eq,
        hevy.iteratedDeriv_eq 2, hevz.iteratedDeriv_eq 2,
        hevy.iteratedDeriv_eq 3, hevz.iteratedDeriv_eq 3]
    have hx_eq : (fun t : ℝ ↦ t ^ (-3 / 2 : ℝ)) = ex4Base := rfl
    rw [hx_eq, hw_eq, hwd_eq]
    exact hred.2.2.2 t ht

/-- Constant Wronskian `W(x, y, z)(t) = 27 / 4` of `ex4Triple` for all `t > 0`. -/
theorem wronskian3_ex4Triple :
    let (x, y, z) := ex4Triple
    ∀ t ∈ Set.Ioi (0 : ℝ), wronskian3 x y z t = 27 / 4 := by
  rw [ex4Triple_def]
  dsimp only
  intro t ht
  obtain ⟨hc1, hc2, _, _, _, _⟩ := ex4W_derivs_Ioi
  obtain ⟨hx₀_cd, _, _, _⟩ := ex4Base_derivs
  obtain ⟨_, hy_eq, hz_eq⟩ := ex4Triple_eqOn_orderReduction
  obtain ⟨hevy, hevz⟩ := ex4Triple_eventuallyEq_orderReduction ht
  have hw_eq : wronskian3 ex4Base
      (fun s ↦ (1 - 2 * s ^ (-3 / 2 : ℝ)) * Real.exp (s ^ (3 / 2 : ℝ)))
      (fun s ↦ (1 + 2 * s ^ (-3 / 2 : ℝ)) * Real.exp (-(s ^ (3 / 2 : ℝ)))) t =
      wronskian3 ex4Base (fun s ↦ ex4Base s * ex4Y₁ s) (fun s ↦ ex4Base s * ex4Y₂ s) t := by
    simp only [wronskian3_eq, hevy.deriv_eq, hevz.deriv_eq,
      hevy.iteratedDeriv_eq 2, hevz.iteratedDeriv_eq 2, hy_eq ht, hz_eq ht]
  change wronskian3 ex4Base
    (fun s ↦ (1 - 2 * s ^ (-3 / 2 : ℝ)) * Real.exp (s ^ (3 / 2 : ℝ)))
    (fun s ↦ (1 + 2 * s ^ (-3 / 2 : ℝ)) * Real.exp (-(s ^ (3 / 2 : ℝ)))) t = 27 / 4
  rw [hw_eq, wronskian3_orderReduction isOpen_Ioi (hx₀_cd.of_le (by norm_num))
    (hc1.of_le (by norm_num)) (hc2.of_le (by norm_num))
    ex4Y_hasDerivAt.1 ex4Y_hasDerivAt.2 ht, ex4W_wronskian t ht, ex4Base_def]
  have hprod : (t ^ (-3 / 2 : ℝ)) ^ 3 * t ^ (9 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    norm_num
  linear_combination (27 / 4 : ℝ) * hprod

private lemma ex4Triple_contDiffOn_Ioi :
    let (x, y, z) := ex4Triple
    ContDiffOn ℝ 3 x (Set.Ioi 0) ∧
    ContDiffOn ℝ 3 y (Set.Ioi 0) ∧
    ContDiffOn ℝ 3 z (Set.Ioi 0) := by
  rw [ex4Triple_def]
  dsimp only
  obtain ⟨hc1, hc2, _, _, _, _⟩ := ex4W_derivs_Ioi
  obtain ⟨hx₀_cd, _, _, _⟩ := ex4Base_derivs
  obtain ⟨_, hy_eq, hz_eq⟩ := ex4Triple_eqOn_orderReduction
  have hY1_cd : ContDiffOn ℝ 3 ex4Y₁ (Set.Ioi 0) :=
    (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
      ⟨fun t ht ↦ (ex4Y_hasDerivAt.1 t ht).differentiableAt.differentiableWithinAt,
       fun h ↦ absurd h (by decide), hc1.congr (deriv_eq_on_Ioi ex4Y_hasDerivAt.1)⟩
  have hY2_cd : ContDiffOn ℝ 3 ex4Y₂ (Set.Ioi 0) :=
    (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
      ⟨fun t ht ↦ (ex4Y_hasDerivAt.2 t ht).differentiableAt.differentiableWithinAt,
       fun h ↦ absurd h (by decide), hc2.congr (deriv_eq_on_Ioi ex4Y_hasDerivAt.2)⟩
  exact ⟨hx₀_cd, (hx₀_cd.mul hY1_cd).congr hy_eq, (hx₀_cd.mul hY2_cd).congr hz_eq⟩

/-- On any nonempty connected open `I ⊆ Set.Ioi 0`, `ex4Triple` parametrizes a Tzitzeica curve on
`I` with curve constant `α = 1 / 2`. -/
theorem example4_isTzitzeicaCurve {I : Set ℝ}
    (hI_sub : I ⊆ Set.Ioi (0 : ℝ)) (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty) :
    let (x, y, z) := ex4Triple
    IsTzitzeicaCurveOn (spaceCurve x y z) I (1 / 2) := by
  rw [ex4Triple_def]
  dsimp only
  obtain ⟨t₀, ht₀⟩ := hI_ne
  obtain ⟨hcd1, hcd2, hcd3⟩ := ex4Triple_contDiffOn_Ioi
  obtain ⟨hsol1, hsol2, hsol3, hnv⟩ := ex4Triple_solves_ode
  obtain ⟨α, _, hα_eq, _, htz⟩ := sideCondition_isTzitzeicaCurve hI_open hI_conn ⟨t₀, ht₀⟩
    (hcd1.mono hI_sub) (hcd2.mono hI_sub) (hcd3.mono hI_sub)
    (fun t ht ↦ hsol1 t (hI_sub ht)) (fun t ht ↦ hsol2 t (hI_sub ht))
    (fun t ht ↦ hsol3 t (hI_sub ht))
    (fun t ht ↦ hnv t (hI_sub ht))
  have hW := wronskian3_ex4Triple
  have hα_val : α = 1 / 2 := by
    rw [hα_eq t₀ ht₀, hW t₀ (hI_sub ht₀)]
    norm_num
  rwa [hα_val] at htz

/-- On `I = Set.Ioi 1`, `ex4Triple` parametrizes a Tzitzeica curve with curve constant
`α = 1 / 2`. -/
theorem example4_isTzitzeicaCurve_Ioi_one :
    let (x, y, z) := ex4Triple
    IsTzitzeicaCurveOn (spaceCurve x y z) (Set.Ioi 1) (1 / 2) :=
  example4_isTzitzeicaCurve (fun _ ht ↦ lt_trans zero_lt_one ht)
    isOpen_Ioi isPreconnected_Ioi ⟨2, by norm_num⟩

/-- The curve `ex4Triple` lies on the one-sheeted hyperboloid `M : y z = 1 - 4 x^2` for all
`t > 0`. -/
theorem example4_on_surface_M :
    let (x, y, z) := ex4Triple
    ∀ t ∈ Set.Ioi (0 : ℝ), y t * z t = 1 - 4 * x t ^ 2 := by
  rw [ex4Triple_def]
  dsimp only
  intro t _
  have hexp : Real.exp (t ^ (3 / 2 : ℝ)) * Real.exp (-(t ^ (3 / 2 : ℝ))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc ((1 - 2 * t ^ (-3 / 2 : ℝ)) * Real.exp (t ^ (3 / 2 : ℝ))) *
        ((1 + 2 * t ^ (-3 / 2 : ℝ)) * Real.exp (-(t ^ (3 / 2 : ℝ))))
    _ = (1 - 4 * (t ^ (-3 / 2 : ℝ)) ^ 2) *
          (Real.exp (t ^ (3 / 2 : ℝ)) * Real.exp (-(t ^ (3 / 2 : ℝ)))) := by ring
    _ = 1 - 4 * (t ^ (-3 / 2 : ℝ)) ^ 2 := by rw [hexp, mul_one]

/-- On the open interval `Set.Ioo 1 9` containing the compact segment `[1.001, 8]`, `ex4Triple`
is a Tzitzeica curve with `α = 1 / 2` lying on both `M : y z = 1 - 4 x^2` and the unit
one-sheeted hyperboloid `X^2 + Y^2 - Z^2 = 1` under `hyperboloidEquiv`. -/
theorem example4_figure1_curve :
    let (x, y, z) := ex4Triple
    Set.Icc (1.001 : ℝ) 8 ⊆ Set.Ioo 1 9 ∧
    IsTzitzeicaCurveOn (spaceCurve x y z) (Set.Ioo 1 9) (1 / 2) ∧
    (∀ t ∈ Set.Icc (1.001 : ℝ) 8,
      y t * z t = 1 - 4 * x t ^ 2 ∧
      (hyperboloidEquiv (spaceCurve x y z t)) 0 ^ 2 +
        (hyperboloidEquiv (spaceCurve x y z t)) 1 ^ 2 -
        (hyperboloidEquiv (spaceCurve x y z t)) 2 ^ 2 = 1) := by
  have hsub : Set.Icc (1.001 : ℝ) 8 ⊆ Set.Ioo 1 9 := fun t ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
  have htz : let (x, y, z) := ex4Triple
      IsTzitzeicaCurveOn (spaceCurve x y z) (Set.Ioo 1 9) (1 / 2) :=
    example4_isTzitzeicaCurve (fun t ⟨h1, _⟩ ↦ lt_trans zero_lt_one h1)
      isOpen_Ioo isPreconnected_Ioo ⟨2, by norm_num, by norm_num⟩
  rw [ex4Triple_def] at htz ⊢
  dsimp only at htz ⊢
  refine ⟨hsub, htz, fun t ht ↦ ?_⟩
  have ht0 : t ∈ Set.Ioi (0 : ℝ) := lt_trans zero_lt_one (hsub ht).1
  have hMt := example4_on_surface_M t ht0
  refine ⟨hMt, ?_⟩
  rw [hyperboloidEquiv_surface_iff]
  simpa [spaceCurve_apply] using hMt

private lemma iteratedDeriv2_mul_add_four_sq {x y z : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hy : ContDiffAt ℝ 2 y t) (hz : ContDiffAt ℝ 2 z t) :
    iteratedDeriv 2 (fun s ↦ y s * z s + 4 * (x s * x s)) t =
      iteratedDeriv 2 y t * z t + 2 * deriv y t * deriv z t + y t * iteratedDeriv 2 z t +
        8 * (deriv x t ^ 2 + x t * iteratedDeriv 2 x t) := by
  have hx1 : DifferentiableAt ℝ x t := hx.differentiableAt (by norm_num)
  have hy1 : DifferentiableAt ℝ y t := hy.differentiableAt (by norm_num)
  have hz1 : DifferentiableAt ℝ z t := hz.differentiableAt (by norm_num)
  have hx2 : DifferentiableAt ℝ (deriv x) t :=
    ((hx.of_le (by norm_num) : ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) x t).derivWithin
      (m := (1 : ℕ)) (by norm_cast)).differentiableAt one_ne_zero
  have hy2 : DifferentiableAt ℝ (deriv y) t :=
    ((hy.of_le (by norm_num) : ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) y t).derivWithin
      (m := (1 : ℕ)) (by norm_cast)).differentiableAt one_ne_zero
  have hz2 : DifferentiableAt ℝ (deriv z) t :=
    ((hz.of_le (by norm_num) : ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) z t).derivWithin
      (m := (1 : ℕ)) (by norm_cast)).differentiableAt one_ne_zero
  have hev : deriv (fun s ↦ y s * z s + 4 * (x s * x s)) =ᶠ[𝓝 t]
      fun s ↦ deriv y s * z s + y s * deriv z s + 8 * (x s * deriv x s) := by
    have hx_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ x s :=
      (hx.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by norm_num)
    have hy_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ y s :=
      (hy.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by norm_num)
    have hz_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ z s :=
      (hz.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by norm_num)
    filter_upwards [hx_ev, hy_ev, hz_ev] with s hxs hys hzs
    have hd1 : HasDerivAt (fun τ ↦ y τ * z τ + 4 * (x τ * x τ))
        ((deriv y s * z s + y s * deriv z s) +
          4 * (deriv x s * x s + x s * deriv x s)) s :=
      (hys.hasDerivAt.mul hzs.hasDerivAt).add
        ((hxs.hasDerivAt.mul hxs.hasDerivAt).const_mul 4)
    rw [hd1.deriv]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  have hd2 : HasDerivAt (fun s ↦ deriv y s * z s + y s * deriv z s + 8 * (x s * deriv x s))
      ((iteratedDeriv 2 y t * z t + deriv y t * deriv z t) +
        (deriv y t * deriv z t + y t * iteratedDeriv 2 z t) +
        8 * (deriv x t * deriv x t + x t * iteratedDeriv 2 x t)) t := by
    have hyz1 := hy2.hasDerivAt.mul hz1.hasDerivAt
    have hyz2 := hy1.hasDerivAt.mul hz2.hasDerivAt
    have hxx := (hx1.hasDerivAt.mul hx2.hasDerivAt).const_mul 8
    refine ((hyz1.add hyz2).add hxx).congr_deriv ?_
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one]
  rw [hd2.deriv]
  ring

private lemma ex4Triple_firstDerivs {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    let (x, y, z) := ex4Triple
    deriv x t = (-3 / 2 : ℝ) * t ^ (-5 / 2 : ℝ) ∧
    deriv y t = ((3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) - 3 * t ^ (-1 : ℝ) +
      3 * t ^ (-5 / 2 : ℝ)) * Real.exp (t ^ (3 / 2 : ℝ)) ∧
    deriv z t = ((-3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) - 3 * t ^ (-1 : ℝ) -
      3 * t ^ (-5 / 2 : ℝ)) * Real.exp (-(t ^ (3 / 2 : ℝ))) := by
  rw [ex4Triple_def]
  dsimp only
  refine ⟨ex4Base_derivs.2.1 t ht, ?_, ?_⟩
  · have hy_eq : (fun s : ℝ ↦ (1 - 2 * s ^ (-3 / 2 : ℝ)) * Real.exp (s ^ (3 / 2 : ℝ))) =
        fun s ↦ (1 * s ^ (0 : ℝ) + (-2) * s ^ (-3 / 2 : ℝ) + 0 * s ^ (0 : ℝ)) *
          Real.exp (1 * s ^ (3 / 2 : ℝ)) := by
      funext s; simp; ring
    have hd := hasDerivAt_rpow_exp_combo 1 (-2) 0 0 (-3 / 2) 0 1 ht
    rw [← hy_eq] at hd
    rw [hd.deriv]
    have hm1 : t ^ (-3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t ^ (-1 : ℝ) := by
      rw [← Real.rpow_add ht]; norm_num
    have hexp_pos : Real.exp ((1 : ℝ) * t ^ (3 / 2 : ℝ)) = Real.exp (t ^ (3 / 2 : ℝ)) := by
      ring_nf
    rw [hexp_pos]
    simp only [show (0 : ℝ) - 1 = -1 by norm_num, show (-3 / 2 : ℝ) - 1 = -5 / 2 by norm_num,
      Real.rpow_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    linear_combination -(3 * Real.exp (t ^ (3 / 2 : ℝ))) * hm1
  · have hz_eq : (fun s : ℝ ↦ (1 + 2 * s ^ (-3 / 2 : ℝ)) * Real.exp (-(s ^ (3 / 2 : ℝ)))) =
        fun s ↦ (1 * s ^ (0 : ℝ) + 2 * s ^ (-3 / 2 : ℝ) + 0 * s ^ (0 : ℝ)) *
          Real.exp ((-1) * s ^ (3 / 2 : ℝ)) := by
      funext s; simp
    have hd := hasDerivAt_rpow_exp_combo 1 2 0 0 (-3 / 2) 0 (-1) ht
    rw [← hz_eq] at hd
    rw [hd.deriv]
    have hm1 : t ^ (-3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t ^ (-1 : ℝ) := by
      rw [← Real.rpow_add ht]; norm_num
    have hexp_neg : Real.exp ((-1 : ℝ) * t ^ (3 / 2 : ℝ)) = Real.exp (-(t ^ (3 / 2 : ℝ))) := by
      ring_nf
    rw [hexp_neg]
    simp only [show (0 : ℝ) - 1 = -1 by norm_num, show (-3 / 2 : ℝ) - 1 = -5 / 2 by norm_num,
      Real.rpow_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    linear_combination -(3 * Real.exp (-(t ^ (3 / 2 : ℝ)))) * hm1

private lemma ex4Triple_secondDeriv_pairing :
    let (x, y, z) := ex4Triple
    ∀ t ∈ Set.Ioi (0 : ℝ),
      ⟪deriv (deriv (spaceCurve x y z)) t, WithLp.toLp 2 ![8 * x t, z t, y t]⟫ = 9 / 2 * t := by
  rw [ex4Triple_def]
  dsimp only
  intro t ht
  set x : ℝ → ℝ := fun s ↦ s ^ (-3 / 2 : ℝ)
  set y : ℝ → ℝ := fun s ↦ (1 - 2 * s ^ (-3 / 2 : ℝ)) * Real.exp (s ^ (3 / 2 : ℝ))
  set z : ℝ → ℝ := fun s ↦ (1 + 2 * s ^ (-3 / 2 : ℝ)) * Real.exp (-(s ^ (3 / 2 : ℝ)))
  obtain ⟨hcd1, hcd2, hcd3⟩ := ex4Triple_contDiffOn_Ioi
  have hxt : ContDiffAt ℝ 2 x t := (hcd1.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by decide)
  have hyt : ContDiffAt ℝ 2 y t := (hcd2.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by decide)
  have hzt : ContDiffAt ℝ 2 z t := (hcd3.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by decide)
  have hr2 : deriv (deriv (spaceCurve x y z)) t =
      WithLp.toLp 2 ![iteratedDeriv 2 x t, iteratedDeriv 2 y t, iteratedDeriv 2 z t] := by
    have h := iteratedDeriv_two_spaceCurve hxt hyt hzt
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    exact h
  have hev_const : (fun s ↦ y s * z s + 4 * (x s * x s)) =ᶠ[𝓝 t] fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have hMs : y s * z s = 1 - 4 * x s ^ 2 := example4_on_surface_M s hs
    linear_combination hMs
  have hid2 : iteratedDeriv 2 (fun s ↦ y s * z s + 4 * (x s * x s)) t = 0 := by
    rw [hev_const.iteratedDeriv_eq 2, iteratedDeriv_const]
    norm_num
  have hleib := iteratedDeriv2_mul_add_four_sq hxt hyt hzt
  have hpair_eq : 8 * iteratedDeriv 2 x t * x t + iteratedDeriv 2 y t * z t +
      iteratedDeriv 2 z t * y t = -2 * (4 * deriv x t ^ 2 + deriv y t * deriv z t) := by
    linarith
  obtain ⟨hdx, hdy, hdz⟩ := ex4Triple_firstDerivs ht
  rw [hr2, inner_toLp3]
  have hinner : iteratedDeriv 2 x t * (8 * x t) + iteratedDeriv 2 y t * z t +
      iteratedDeriv 2 z t * y t =
      8 * iteratedDeriv 2 x t * x t + iteratedDeriv 2 y t * z t + iteratedDeriv 2 z t * y t := by
    ring
  rw [hinner, hpair_eq, hdx, hdy, hdz]
  have hexp : Real.exp (t ^ (3 / 2 : ℝ)) * Real.exp (-(t ^ (3 / 2 : ℝ))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hm52 : t ^ (-5 / 2 : ℝ) = (Real.sqrt t) ^ (-5 : ℤ) := by
    simpa [show ((-5 : ℤ) : ℝ) / 2 = -5 / 2 by norm_num] using rpow_half_intCast ht (-5)
  have hm1 : t ^ (-1 : ℝ) = (Real.sqrt t) ^ (-2 : ℤ) := by
    simpa [show ((-2 : ℤ) : ℝ) / 2 = -1 by norm_num] using rpow_half_intCast ht (-2)
  have h12 : t ^ (1 / 2 : ℝ) = (Real.sqrt t) ^ (1 : ℤ) := by
    simpa [show ((1 : ℤ) : ℝ) / 2 = 1 / 2 by norm_num] using rpow_half_intCast ht 1
  have ht_sq : t = (Real.sqrt t) ^ 2 := (Real.sq_sqrt ht.le).symm
  have hmul_id :
      -2 * (4 * ((-3 / 2 : ℝ) * t ^ (-5 / 2 : ℝ)) ^ 2 +
          (((3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) - 3 * t ^ (-1 : ℝ) +
              3 * t ^ (-5 / 2 : ℝ)) * Real.exp (t ^ (3 / 2 : ℝ))) *
            (((-3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) - 3 * t ^ (-1 : ℝ) -
              3 * t ^ (-5 / 2 : ℝ)) * Real.exp (-(t ^ (3 / 2 : ℝ))))) =
      -2 * (4 * ((-3 / 2 : ℝ) * t ^ (-5 / 2 : ℝ)) ^ 2 +
          ((3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) - 3 * t ^ (-1 : ℝ) + 3 * t ^ (-5 / 2 : ℝ)) *
            ((-3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) - 3 * t ^ (-1 : ℝ) - 3 * t ^ (-5 / 2 : ℝ)) *
            (Real.exp (t ^ (3 / 2 : ℝ)) * Real.exp (-(t ^ (3 / 2 : ℝ))))) := by
    ring
  rw [hmul_id, hexp, mul_one, hm52, hm1, h12]
  simp only [zpow_neg, zpow_one]
  set s := Real.sqrt t
  rw [ht_sq]
  field_simp [hs]
  ring

/-- The curve `ex4Triple` is **not** an asymptotic curve on `M : y z = 1 - 4 x^2`: at every
`t > 0`, `⟪r''(t), (8 x(t), z(t), y(t))⟫ = 9 / 2 * t ≠ 0`, and hence
`¬ IsAsymptoticCurveOnLevelSurface ... (Set.Ioi 1)`. -/
theorem example4_not_asymptotic_on_M :
    let (x, y, z) := ex4Triple
    (∀ t ∈ Set.Ioi (0 : ℝ),
      ⟪deriv (deriv (spaceCurve x y z)) t, WithLp.toLp 2 ![8 * x t, z t, y t]⟫ =
        9 / 2 * t) ∧
    ¬ IsAsymptoticCurveOnLevelSurface
        (fun p : ℝ³ ↦ p 1 * p 2 + 4 * p 0 ^ 2 - 1)
        (spaceCurve x y z) (Set.Ioi 1) := by
  have hp := ex4Triple_secondDeriv_pairing
  rw [ex4Triple_def] at hp ⊢
  dsimp only at hp ⊢
  refine ⟨hp, fun hasym ↦ ?_⟩
  have h2 : (2 : ℝ) ∈ Set.Ioi (1 : ℝ) := by norm_num
  obtain ⟨g₀, hg₀_grad, _, hpair⟩ := (hasym.2 2 h2).2.2
  have htrue := hasGradientAt_surfaceMLevel
    (spaceCurve (fun t ↦ t ^ (-3 / 2 : ℝ))
      (fun t ↦ (1 - 2 * t ^ (-3 / 2 : ℝ)) * Real.exp (t ^ (3 / 2 : ℝ)))
      (fun t ↦ (1 + 2 * t ^ (-3 / 2 : ℝ)) * Real.exp (-(t ^ (3 / 2 : ℝ)))) 2)
  have hg₀_eq := hg₀_grad.unique htrue
  rw [hg₀_eq] at hpair
  simp only [spaceCurve_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, WithLp.ofLp_toLp] at hpair
  rw [hp 2 (by norm_num)] at hpair
  norm_num at hpair

/-- Extrinsic second fundamental form non-vanishing on `surfaceMParam`: for every `t > 0`
with `y(t) ≠ 0`, the velocity vector `vel = ![x'(t), y'(t)]` satisfies
`vel ⬝ᵥ (secondFundFormMat surfaceMParam p *ᵥ vel) ≠ 0`. -/
theorem example4_secondFundForm_nonzero_on_M {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ))
    (hy : ex4Triple.2.1 t ≠ 0) :
    let (x, y, _) := ex4Triple
    let p : ℝ² := WithLp.toLp 2 ![x t, y t]
    let vel : Fin 2 → ℝ := ![deriv x t, deriv y t]
    vel ⬝ᵥ (ParametricSurface.secondFundFormMat surfaceMParam p *ᵥ vel) ≠ 0 := by
  rw [ex4Triple_def] at hy ⊢
  dsimp only at hy ⊢
  set x : ℝ → ℝ := fun s ↦ s ^ (-3 / 2 : ℝ)
  set y : ℝ → ℝ := fun s ↦ (1 - 2 * s ^ (-3 / 2 : ℝ)) * Real.exp (s ^ (3 / 2 : ℝ))
  set z : ℝ → ℝ := fun s ↦ (1 + 2 * s ^ (-3 / 2 : ℝ)) * Real.exp (-(s ^ (3 / 2 : ℝ)))
  let g : ℝ × ℝ → ℝ := fun q ↦ (1 - 4 * q.1 ^ 2) / q.2
  obtain ⟨hcd1, hcd2, _⟩ := ex4Triple_contDiffOn_Ioi
  have hxt : ContDiffAt ℝ 2 x t := (hcd1.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by decide)
  have hyt : ContDiffAt ℝ 2 y t := (hcd2.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by decide)
  have hg : ContDiffAt ℝ 2 g (x t, y t) :=
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_fst.pow 2))).div contDiffAt_snd hy
  have hgx : fderiv ℝ g (x t, y t) (1, 0) = -8 * x t / y t := by
    have h1 : HasDerivAt (fun u ↦ g (u, y t)) (-8 * x t / y t) (x t) := by
      refine (((hasDerivAt_const (x t) (1 : ℝ)).sub
        ((hasDerivAt_pow 2 (x t)).const_mul 4)).div_const (y t)).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun u ↦ g (u, y t)) (fderiv ℝ g (x t, y t) (1, 0)) (x t) := by
      have hprod := (hasDerivAt_id (x t)).hasFDerivAt.prodMk
        (hasDerivAt_const (x t) (y t)).hasFDerivAt
      have hcomp := ((hg.differentiableAt (by norm_num)).hasFDerivAt.comp (x t) hprod).hasDerivAt
      simpa [Function.comp_def] using hcomp
    exact h2.unique h1
  have hgy : fderiv ℝ g (x t, y t) (0, 1) = -(1 - 4 * x t ^ 2) / y t ^ 2 := by
    have h1 : HasDerivAt (fun v ↦ g (x t, v)) (-(1 - 4 * x t ^ 2) / y t ^ 2) (y t) := by
      refine ((hasDerivAt_const (y t) (1 - 4 * x t ^ 2)).div
        (hasDerivAt_id (y t)) hy).congr_deriv ?_
      dsimp
      ring
    have h2 : HasDerivAt (fun v ↦ g (x t, v)) (fderiv ℝ g (x t, y t) (0, 1)) (y t) := by
      have hprod := (hasDerivAt_const (y t) (x t)).hasFDerivAt.prodMk
        (hasDerivAt_id (y t)).hasFDerivAt
      have hcomp := ((hg.differentiableAt (by norm_num)).hasFDerivAt.comp (y t) hprod).hasDerivAt
      simpa [Function.comp_def] using hcomp
    exact h2.unique h1
  have hy_ev : ∀ᶠ s in 𝓝 t, y s ≠ 0 := hyt.continuousAt.eventually_ne hy
  have hr_ev : (fun s ↦ WithLp.toLp 2 ![x s, y s, g (x s, y s)]) =ᶠ[𝓝 t] spaceCurve x y z := by
    filter_upwards [isOpen_Ioi.mem_nhds ht, hy_ev] with s hs hys
    have hMs : y s * z s = 1 - 4 * x s ^ 2 := example4_on_surface_M s hs
    have hzs : g (x s, y s) = z s := by
      dsimp only [g]
      rw [← hMs]
      field_simp [hys]
    rw [hzs, spaceCurve_apply]
  have hderiv2_eq :
      deriv (deriv (fun s ↦ WithLp.toLp 2 ![x s, y s, g (x s, y s)])) t =
        deriv (deriv (spaceCurve x y z)) t :=
    hr_ev.deriv.deriv.eq_of_nhds
  have hvec : (WithLp.toLp 2 ![-fderiv ℝ g (x t, y t) (1, 0),
      -fderiv ℝ g (x t, y t) (0, 1), 1] : ℝ³) =
      (y t)⁻¹ • WithLp.toLp 2 ![8 * x t, z t, y t] := by
    have hMt : y t * z t = 1 - 4 * x t ^ 2 := example4_on_surface_M t ht
    rw [hgx, hgy]
    ext i
    fin_cases i <;> dsimp
    · field_simp [hy]
    · have hnum : 1 - 4 * x t ^ 2 = y t * z t := hMt.symm
      rw [hnum]
      field_simp [hy]
    · exact (inv_mul_cancel₀ hy).symm
  have hpair_ne : ⟪deriv (deriv (fun s ↦ WithLp.toLp 2 ![x s, y s, g (x s, y s)])) t,
      WithLp.toLp 2 ![-fderiv ℝ g (x t, y t) (1, 0),
        -fderiv ℝ g (x t, y t) (0, 1), 1]⟫ ≠ 0 := by
    rw [hderiv2_eq, hvec, real_inner_smul_right]
    have hp := ex4Triple_secondDeriv_pairing
    rw [ex4Triple_def] at hp
    dsimp only at hp
    rw [hp t ht]
    exact mul_ne_zero (inv_ne_zero hy) (mul_ne_zero (by norm_num) ht.ne')
  change ![deriv x t, deriv y t] ⬝ᵥ (ParametricSurface.secondFundFormMat
    (fun q : ℝ² ↦ WithLp.toLp 2 ![q 0, q 1, g (q 0, q 1)])
    (WithLp.toLp 2 ![x t, y t]) *ᵥ ![deriv x t, deriv y t]) ≠ 0
  have hiff := secondFundFormMat_mongeGraph_quadForm_eq_zero_iff hg hxt hyt
  dsimp only at hiff
  exact mt hiff.mpr hpair_ne

/-- For every `t > 2`, `y(t) > 0` on `ex4Triple`, so `example4_secondFundForm_nonzero_on_M`
holds unconditionally on `Set.Ioi 2`. -/
theorem example4_secondFundForm_nonzero_Ioi_two {t : ℝ} (ht : t ∈ Set.Ioi (2 : ℝ)) :
    let (x, y, _) := ex4Triple
    let p : ℝ² := WithLp.toLp 2 ![x t, y t]
    let vel : Fin 2 → ℝ := ![deriv x t, deriv y t]
    vel ⬝ᵥ (ParametricSurface.secondFundFormMat surfaceMParam p *ᵥ vel) ≠ 0 := by
  have ht0 : t ∈ Set.Ioi (0 : ℝ) := lt_trans (by norm_num) ht
  refine example4_secondFundForm_nonzero_on_M ht0 ?_
  rw [ex4Triple_def]
  dsimp only
  have hgt : (2 : ℝ) < t ^ (3 / 2 : ℝ) := by
    have ht2 : (2 : ℝ) < t := ht
    have hcube : (4 : ℝ) < t ^ 3 := by
      calc (4 : ℝ) < 2 ^ 3 := by norm_num
        _ < t ^ 3 := by gcongr
    have hpow : (2 : ℝ) ^ (2 : ℕ) < (t ^ (3 / 2 : ℝ)) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast (t ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul ht0.le]
      norm_num
      linarith
    nlinarith [Real.rpow_nonneg ht0.le (3 / 2 : ℝ)]
  have hinv : t ^ (-3 / 2 : ℝ) < 1 / 2 := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg ht0.le, one_div]
    exact inv_strictAnti₀ (by norm_num) hgt
  exact mul_ne_zero (by linarith) (Real.exp_pos _).ne'

end Example4

/-! ### 2. Joint Intended-Domain Non-Vacuity -/

section JointNonVacuity

/-- Joint intended-domain non-vacuity witness simultaneously exhibiting concrete, non-degenerate
Tzitzeica curves (`expTrigTriple`, `distinctRootsTriple`, `doubleRootTriple`, `complexRootsTriple`,
`airyIntegralTriple`, `ex4Triple`) together with the Tzitzeica surfaces `S̃` (`c = -4 / 27`) and
`M` (`c = -1`), distinct curve constants, asymptoticity on `S̃`, and non-asymptoticity on `M`. -/
theorem section32_joint_nonvacuity :
    IsTzitzeicaSurfaceOn surfaceStildeParam {p : ℝ² | p 0 ^ 2 + p 1 ^ 2 ≠ 0} (-4 / 27) ∧
    IsTzitzeicaSurfaceOn surfaceMParam {p : ℝ² | p 1 ≠ 0} (-1) ∧
    (let (x₁, y₁, z₁) := expTrigTriple 1;
      IsTzitzeicaCurveOn (spaceCurve x₁ y₁ z₁) Set.univ (-2 * Real.sqrt 3 / 9) ∧
      IsAsymptoticCurveOnLevelSurface
        (fun p : ℝ³ ↦ p 2 * (p 0 ^ 2 + p 1 ^ 2) - 1)
        (example1AffineMap ∘ spaceCurve x₁ y₁ z₁) Set.univ) ∧
    (let (x₂a, y₂a, z₂a) := distinctRootsTriple 1 2;
      IsTzitzeicaCurveOn (spaceCurve x₂a y₂a z₂a) Set.univ (-3 / 10)) ∧
    (let (x₂b, y₂b, z₂b) := doubleRootTriple 1;
      IsTzitzeicaCurveOn (spaceCurve x₂b y₂b z₂b) Set.univ (-2 / 9)) ∧
    (let (x₂c, y₂c, z₂c) := complexRootsTriple 1 1;
      IsTzitzeicaCurveOn (spaceCurve x₂c y₂c z₂c) Set.univ (-2 / 5)) ∧
    (let (x₃, y₃, z₃) := airyIntegralTriple 1;
      IsTzitzeicaCurveOn (spaceCurve x₃ y₃ z₃) Set.univ Real.pi) ∧
    (let (x₄, y₄, z₄) := ex4Triple;
      IsTzitzeicaCurveOn (spaceCurve x₄ y₄ z₄) (Set.Ioi 1) (1 / 2) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), wronskian3 x₄ y₄ z₄ t = 27 / 4) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), y₄ t * z₄ t = 1 - 4 * x₄ t ^ 2) ∧
      ¬ IsAsymptoticCurveOnLevelSurface
          (fun p : ℝ³ ↦ p 1 * p 2 + 4 * p 0 ^ 2 - 1)
          (spaceCurve x₄ y₄ z₄) (Set.Ioi 1)) := by
  refine ⟨isTzitzeicaSurfaceOn_surfaceStildeParam, isTzitzeicaSurfaceOn_surfaceMParam,
    ⟨example1_isTzitzeicaCurve (δ := 1) one_ne_zero isOpen_univ isPreconnected_univ
      ⟨0, mem_univ 0⟩, example1_transformed_isAsymptotic one_ne_zero⟩,
    example2a_witness, example2b_witness, example2c_witness, ?_,
    example4_isTzitzeicaCurve_Ioi_one, wronskian3_ex4Triple, example4_on_surface_M,
    example4_not_asymptotic_on_M.2⟩
  have h3 := example3_airy_isTzitzeicaCurve (δ := 1) one_ne_zero isOpen_univ isPreconnected_univ
    ⟨0, mem_univ 0⟩
  simpa [Real.signedCbrt_one] using h3

end JointNonVacuity

end Papers.arxiv_2206_05673
