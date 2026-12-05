module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobo Ayensa-Jiménez, Mohamed H. Doweidar,
   Manuel Doblaré, Eamonn A. Gaffney, "Cell dynamics in microfluidic devices under heterogeneous
   chemotaxis and growth conditions: a mathematical study", arXiv:2210.14217,
   https://arxiv.org/abs/2210.14217v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2210_14217.Model
public import Papers.arxiv_2210_14217.Characteristics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Oscillatory Asymptotics for Homogeneous Growth (Appendix A)

Formalization with standard Lean axioms of Appendix A of Ayensa-Jiménez, Doweidar, Doblaré, and
Gaffney (`arXiv:2210.14217`, `template_v1.2.tex`, L1039–1221):
1. `IsOscillatoryCharODE`, `oscExactSol`, uniqueness via `IsReciprocalCharODE`, error integral.
2. Appendix A.1 (`ω ≪ 1`): `oscSlowWKB`, WKB `O(1)`/`O(ω)` hierarchy, `oscSlowApprox`, `O(|ω|)`.
3. Appendix A.2 (`ω ≫ 1`): `oscFastLead`, period-`2π` averaging, `oscFastCorr`, `oscFastApprox`,
   and `O(1 / ω^2)` / `O(1 / ω)` bounds as `ω → atTop` via integration by parts.
4. Appendix A.3 (`a ≫ β`): `oscDomChemoApprox`, residual, `O(|β|)` and `O(|β / a|)` bounds.
5. Appendix A.4 (`a ≪ β`): `oscDomGrowthCorr`, repaired `oscDomGrowthApprox`, `O(a^2)` / `O(|a|)`.

## Formalization notes

Line 1220 prints `1 + ((r^* - 1) γ² ω - A [(γ² r^* - γ + ω² e^{β t}) sin(ω t) + ...]) / ...`
with `- A` (for `+ a`) and `γ² r^* - γ` (missing square on `γ` for `γ² (r^* - 1)`). Combining
`r₀ + (a / β) r₁` from lines 1208 and 1216 gives `oscDomGrowthApprox`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2210_14217

/-! ### 1. Exact oscillatory ODE and integrating-factor error lemma (`eq:a_ini`) -/

section ExactOscillatoryODE

/-- Oscillatory homogeneous-growth ODE (`eq:a_ini`):
`r'(t) + (β - a cos(ω t)) r(t) = β`, `r(0) = r_star`. -/
def IsOscillatoryCharODE (β a ω r_star : ℝ) (I : Set ℝ) (r : ℝ → ℝ) : Prop :=
  0 ∈ I ∧ r 0 = r_star ∧ ∀ t ∈ I, HasDerivWithinAt r (β - (β - a * Real.cos (ω * t)) * r t) I t

/-- Characterization of `IsOscillatoryCharODE`. -/
@[simp, grind =] theorem isOscillatoryCharODE_iff (β a ω r_star : ℝ) (I : Set ℝ) (r : ℝ → ℝ) :
    IsOscillatoryCharODE β a ω r_star I r ↔
      0 ∈ I ∧ r 0 = r_star ∧
        ∀ t ∈ I, HasDerivWithinAt r (β - (β - a * Real.cos (ω * t)) * r t) I t := by rfl

/-- When `r_star = u₀⁻¹`, `IsOscillatoryCharODE` is an instance of `IsReciprocalCharODE`. -/
theorem isOscillatoryCharODE_iff_isReciprocalCharODE (β a ω u₀ : ℝ) (I : Set ℝ) (r : ℝ → ℝ) :
    IsOscillatoryCharODE β a ω u₀⁻¹ I r ↔
      IsReciprocalCharODE (fun t ↦ β - a * Real.cos (ω * t)) (fun _ ↦ β) u₀ I r := by
  rw [isOscillatoryCharODE_iff, isReciprocalCharODE_iff]

/-- Explicit integrating-factor solution to `eq:a_ini` (`ω ≠ 0`). -/
noncomputable def oscExactSol (β a ω r_star t : ℝ) : ℝ :=
  Real.exp (-β * t + (a / ω) * Real.sin (ω * t)) *
    (r_star + ∫ η in (0 : ℝ)..t, β * Real.exp (β * η - (a / ω) * Real.sin (ω * η)))

/-- Defining equation for `oscExactSol`. -/
theorem oscExactSol_def (β a ω r_star : ℝ) :
    oscExactSol β a ω r_star = fun t ↦ Real.exp (-β * t + (a / ω) * Real.sin (ω * t)) *
      (r_star + ∫ η in (0 : ℝ)..t, β * Real.exp (β * η - (a / ω) * Real.sin (ω * η))) := by rfl

/-- Pointwise evaluation of `oscExactSol`. -/
@[simp, grind =] theorem oscExactSol_apply (β a ω r_star t : ℝ) :
    oscExactSol β a ω r_star t = Real.exp (-β * t + (a / ω) * Real.sin (ω * t)) *
      (r_star + ∫ η in (0 : ℝ)..t, β * Real.exp (β * η - (a / ω) * Real.sin (ω * η))) := by rfl

/-- Initial value `oscExactSol β a ω r_star 0 = r_star`. -/
theorem oscExactSol_zero (β a ω r_star : ℝ) : oscExactSol β a ω r_star 0 = r_star := by simp

private lemma hasDerivAt_sin_mul (ω t : ℝ) :
    HasDerivAt (fun x ↦ Real.sin (ω * x)) (Real.cos (ω * t) * ω) t := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id' t).const_mul ω)

private lemma hasDerivAt_cos_mul (ω t : ℝ) :
    HasDerivAt (fun x ↦ Real.cos (ω * x)) (-Real.sin (ω * t) * ω) t := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id' t).const_mul ω)

private lemma hasDerivAt_linear_sin (β a ω η : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (fun x ↦ β * x - (a / ω) * Real.sin (ω * x)) (β - a * Real.cos (ω * η)) η := by
  have hlin : HasDerivAt (fun x ↦ β * x) β η := by simpa using (hasDerivAt_id' η).const_mul β
  refine (hlin.fun_sub ((hasDerivAt_sin_mul ω η).const_mul (a / ω))).congr_deriv ?_
  field_simp [hω]

private lemma integral_sub_cos_mul {β a ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    ∫ η in (0 : ℝ)..t, (β - a * Real.cos (ω * η)) = β * t - (a / ω) * Real.sin (ω * t) := by
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun η _ ↦ hasDerivAt_linear_sin β a ω η hω)
    ((by fun_prop : Continuous fun η ↦ β - a * Real.cos (ω * η)).intervalIntegrable 0 t)

/-- For `ω ≠ 0`, `oscExactSol` coincides with `reciprocalCharSol` at `u₀⁻¹`. -/
theorem oscExactSol_eq_reciprocalCharSol {β a ω : ℝ} (hω : ω ≠ 0) (u₀ t : ℝ) :
    oscExactSol β a ω u₀⁻¹ t =
      reciprocalCharSol (fun s ↦ β - a * Real.cos (ω * s)) (fun _ ↦ β) u₀ t := by
  simp only [oscExactSol_apply, reciprocalCharSol_apply]
  rw [show -∫ η in (0 : ℝ)..t, (β - a * Real.cos (ω * η)) =
      -β * t + (a / ω) * Real.sin (ω * t) by rw [integral_sub_cos_mul hω t]; ring]
  congr 2; exact intervalIntegral.integral_congr fun η _ ↦ by rw [integral_sub_cos_mul hω η]

/-- Global derivative of `oscExactSol` when `ω ≠ 0`. -/
theorem hasDerivAt_oscExactSol (β a : ℝ) {ω : ℝ} (hω : ω ≠ 0) (r_star t : ℝ) :
    HasDerivAt (oscExactSol β a ω r_star)
      (β - (β - a * Real.cos (ω * t)) * oscExactSol β a ω r_star t) t := by
  have hsol := (isReciprocalCharODE_iff _ _ _ _ _).mp <| reciprocalCharSol_solves
    (p := fun s ↦ β - a * Real.cos (ω * s)) (q := fun _ ↦ β) (u₀ := r_star⁻¹) (I := univ)
    convex_univ.ordConnected (mem_univ 0)
    (by fun_prop : Continuous fun s ↦ β - a * Real.cos (ω * s)).continuousOn continuousOn_const
  have heq : reciprocalCharSol (fun s ↦ β - a * Real.cos (ω * s)) (fun _ ↦ β) r_star⁻¹ =
      oscExactSol β a ω r_star := by
    ext s; rw [← oscExactSol_eq_reciprocalCharSol hω r_star⁻¹ s, inv_inv]
  have hder := (hsol.2.2 t (mem_univ t)).hasDerivAt univ_mem; rwa [heq] at hder

/-- For `ω ≠ 0` and `0 ∈ I`, `oscExactSol` solves `IsOscillatoryCharODE`. -/
theorem oscExactSol_solves {β a ω : ℝ} (hω : ω ≠ 0) (r_star : ℝ) {I : Set ℝ} (h0 : 0 ∈ I) :
    IsOscillatoryCharODE β a ω r_star I (oscExactSol β a ω r_star) :=
  ⟨h0, oscExactSol_zero β a ω r_star,
    fun t _ ↦ (hasDerivAt_oscExactSol β a hω r_star t).hasDerivWithinAt⟩

/-- Global uniqueness of `IsOscillatoryCharODE` on any order-connected set `I` containing `0`. -/
theorem eq_oscExactSol_of_sol {β a ω r_star : ℝ} (hω : ω ≠ 0) {I : Set ℝ} (hIc : I.OrdConnected)
    {r : ℝ → ℝ} (hr : IsOscillatoryCharODE β a ω r_star I r) :
    ∀ t ∈ I, r t = oscExactSol β a ω r_star t := fun t ht ↦ by
  have hr' : IsReciprocalCharODE (fun s ↦ β - a * Real.cos (ω * s)) (fun _ ↦ β) r_star⁻¹ I r := by
    rwa [← isOscillatoryCharODE_iff_isReciprocalCharODE, inv_inv]
  rw [eq_reciprocalCharSol_of_sol hIc
    (by fun_prop : Continuous fun s ↦ β - a * Real.cos (ω * s)).continuousOn
    continuousOn_const hr' t ht, ← oscExactSol_eq_reciprocalCharSol hω r_star⁻¹ t, inv_inv]

/-- **General integrating-factor error representation**: if `r_approx 0 = r_star` and `r_approx`
has derivative `dr` with ODE residual `δ(η) = dr(η) + (β - a cos(ω η)) r_approx(η) - β`, then
`r_approx t - oscExactSol β a ω r_star t` is the integrating-factor integral of `δ`. -/
theorem sub_oscExactSol_eq_exp_mul_integral {β a ω r_star t : ℝ} (hω : ω ≠ 0)
    {r_approx dr δ : ℝ → ℝ} (hr0 : r_approx 0 = r_star)
    (hdr : ∀ η ∈ uIcc (0 : ℝ) t, HasDerivAt r_approx (dr η) η)
    (hres : ∀ η ∈ uIcc (0 : ℝ) t, dr η + (β - a * Real.cos (ω * η)) * r_approx η - β = δ η)
    (hδ : IntervalIntegrable δ volume 0 t) :
    r_approx t - oscExactSol β a ω r_star t =
      Real.exp (-β * t + (a / ω) * Real.sin (ω * t)) *
        ∫ η in (0 : ℝ)..t, δ η * Real.exp (β * η - (a / ω) * Real.sin (ω * η)) := by
  let E : ℝ → ℝ := fun η ↦ Real.exp (β * η - (a / ω) * Real.sin (ω * η))
  have hE : ∀ η : ℝ, HasDerivAt E ((β - a * Real.cos (ω * η)) * E η) η := fun η ↦ by
    simpa [E, mul_comm] using (hasDerivAt_linear_sin β a ω η hω).exp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun η hη ↦ (((hdr η hη).fun_sub (hasDerivAt_oscExactSol β a hω r_star η)).fun_mul
      (hE η)).congr_deriv (by rw [← hres η hη]; ring))
    (hδ.mul_continuousOn (by fun_prop : Continuous E).continuousOn)
  rw [show (r_approx 0 - oscExactSol β a ω r_star 0) * E 0 = 0 by simp [hr0], sub_zero] at hftc
  rw [hftc]; dsimp only [E]
  rw [mul_left_comm, ← Real.exp_add, show (-β * t + (a / ω) * Real.sin (ω * t)) +
    (β * t - (a / ω) * Real.sin (ω * t)) = 0 by ring, Real.exp_zero, mul_one]

private lemma abs_le_abs_of_mem_uIcc {η t : ℝ} (hη : η ∈ uIcc (0 : ℝ) t) : |η| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at hη; rw [abs_of_nonneg hη.1, abs_of_nonneg ht]; exact hη.2
  · rw [uIcc_of_ge ht] at hη; rw [abs_of_nonpos hη.2, abs_of_nonpos ht]; exact neg_le_neg hη.1

private lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  have hbd : ∀ y ∈ uIcc (0 : ℝ) x, ‖Real.exp y‖ ≤ Real.exp |x| := fun y hy ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact (le_abs_self y).trans (abs_le_abs_of_mem_uIcc hy)
  simpa [Real.norm_eq_abs, mul_comm] using
    (convex_uIcc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt) hbd left_mem_uIcc right_mem_uIcc

private lemma exp_mul_le_exp_abs_of_mem_uIcc {c η t : ℝ} (hη : η ∈ uIcc (0 : ℝ) t) :
    Real.exp (c * η) ≤ Real.exp (|c| * |t|) :=
  Real.exp_le_exp.mpr <| (le_abs_self _).trans <|
    (abs_mul c η).trans_le (mul_le_mul_of_nonneg_left (abs_le_abs_of_mem_uIcc hη) (abs_nonneg _))

private lemma abs_div_mul_sin_le {a ω η : ℝ} (hω : ω ≠ 0) :
    |(a / ω) * Real.sin (ω * η)| ≤ |a| * |η| := by
  rw [abs_mul, abs_div]
  calc (|a| / |ω|) * |Real.sin (ω * η)| ≤ (|a| / |ω|) * |ω * η| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
    _ = |a| * |η| := by rw [abs_mul]; field_simp [abs_ne_zero.mpr hω]

private lemma abs_div_mul_sin_le_abs (a ω s : ℝ) : |(a / ω) * Real.sin s| ≤ |a / ω| := by
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one s)

private lemma linear_add_div_sin_le (β a ω t : ℝ) :
    -β * t + (a / ω) * Real.sin (ω * t) ≤ |β| * |t| + |a / ω| :=
  add_le_add ((le_abs_self (-β * t)).trans_eq (by rw [abs_mul, abs_neg]))
    ((le_abs_self _).trans (abs_div_mul_sin_le_abs a ω (ω * t)))

private lemma linear_sub_div_sin_le_of_mem_uIcc {β a ω η t : ℝ} (hη : η ∈ uIcc (0 : ℝ) t) :
    β * η - (a / ω) * Real.sin (ω * η) ≤ |β| * |t| + |a / ω| :=
  ((le_abs_self _).trans (abs_sub _ _)).trans (add_le_add ((abs_mul β η).trans_le
    (mul_le_mul_of_nonneg_left (abs_le_abs_of_mem_uIcc hη) (abs_nonneg _)))
    (abs_div_mul_sin_le_abs a ω (ω * η)))

private lemma abs_sub_oscExactSol_le_of_residual_bound {β a ω r_star t M B₁ B₂ : ℝ} (hω : ω ≠ 0)
    {r_approx dr δ : ℝ → ℝ} (hr0 : r_approx 0 = r_star)
    (hdr : ∀ η ∈ uIcc (0 : ℝ) t, HasDerivAt r_approx (dr η) η)
    (hres : ∀ η ∈ uIcc (0 : ℝ) t, dr η + (β - a * Real.cos (ω * η)) * r_approx η - β = δ η)
    (hδ : IntervalIntegrable δ volume 0 t)
    (hB₁ : -β * t + (a / ω) * Real.sin (ω * t) ≤ B₁)
    (hB₂ : ∀ η ∈ uIcc (0 : ℝ) t, β * η - (a / ω) * Real.sin (ω * η) ≤ B₂)
    (hM : ∀ η ∈ uIcc (0 : ℝ) t, |δ η| ≤ M) :
    |oscExactSol β a ω r_star t - r_approx t| ≤ |t| * M * Real.exp (B₁ + B₂) := by
  rw [abs_sub_comm, sub_oscExactSol_eq_exp_mul_integral hω hr0 hdr hres hδ, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (f := fun η ↦ δ η * Real.exp (β * η - (a / ω) * Real.sin (ω * η))) (C := M * Real.exp B₂)
    fun η hη ↦ by
      have hη' := uIoc_subset_uIcc hη; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hM η hη') (Real.exp_le_exp.mpr (hB₂ η hη')) (Real.exp_pos _).le
        ((abs_nonneg _).trans (hM η hη'))
  rw [Real.norm_eq_abs, sub_zero] at hint
  exact (mul_le_mul (Real.exp_le_exp.mpr hB₁) hint (abs_nonneg _)
    (Real.exp_pos _).le).trans_eq (by rw [Real.exp_add]; ring)

end ExactOscillatoryODE

/-! ### 2. Appendix A.1: Slow variations of the gradients (`ω ≪ 1`) -/

section SlowVariations

/-- Homogeneous WKB decaying mode `y(t) = (r_star - β / (β - a)) exp(-β t + (a/ω) sin(ω t))`. -/
noncomputable def oscSlowWKB (β a ω r_star t : ℝ) : ℝ :=
  (r_star - β / (β - a)) * Real.exp (-β * t + (a / ω) * Real.sin (ω * t))

/-- Defining equation for `oscSlowWKB`. -/
theorem oscSlowWKB_def (β a ω r_star : ℝ) :
    oscSlowWKB β a ω r_star = fun t ↦
      (r_star - β / (β - a)) * Real.exp (-β * t + (a / ω) * Real.sin (ω * t)) := by rfl

/-- Pointwise evaluation of `oscSlowWKB`. -/
@[simp, grind =] theorem oscSlowWKB_apply (β a ω r_star t : ℝ) :
    oscSlowWKB β a ω r_star t =
      (r_star - β / (β - a)) * Real.exp (-β * t + (a / ω) * Real.sin (ω * t)) := by rfl

/-- Initial value `oscSlowWKB β a ω r_star 0 = r_star - β / (β - a)`. -/
theorem oscSlowWKB_zero (β a ω r_star : ℝ) :
    oscSlowWKB β a ω r_star 0 = r_star - β / (β - a) := by simp

/-- Composite slow-variation approximation (`ω ≪ 1`, Appendix A.1). -/
noncomputable def oscSlowApprox (β a ω r_star t : ℝ) : ℝ :=
  β / (β - a * Real.cos (ω * t)) +
    (r_star - β / (β - a)) * Real.exp (-β * t + (a / ω) * Real.sin (ω * t))

/-- Defining equation for `oscSlowApprox`. -/
theorem oscSlowApprox_def (β a ω r_star : ℝ) :
    oscSlowApprox β a ω r_star = fun t ↦ β / (β - a * Real.cos (ω * t)) +
      (r_star - β / (β - a)) * Real.exp (-β * t + (a / ω) * Real.sin (ω * t)) := by rfl

/-- Pointwise evaluation of `oscSlowApprox`. -/
@[simp, grind =] theorem oscSlowApprox_apply (β a ω r_star t : ℝ) :
    oscSlowApprox β a ω r_star t = β / (β - a * Real.cos (ω * t)) +
      (r_star - β / (β - a)) * Real.exp (-β * t + (a / ω) * Real.sin (ω * t)) := by rfl

/-- Decomposition `oscSlowApprox = β / (β - a cos(ω t)) + oscSlowWKB`. -/
theorem oscSlowApprox_eq_add_oscSlowWKB (β a ω r_star t : ℝ) :
    oscSlowApprox β a ω r_star t =
      β / (β - a * Real.cos (ω * t)) + oscSlowWKB β a ω r_star t := by simp

/-- Initial value `oscSlowApprox β a ω r_star 0 = r_star`. -/
theorem oscSlowApprox_zero (β a ω r_star : ℝ) : oscSlowApprox β a ω r_star 0 = r_star := by
  simp only [oscSlowApprox_apply, mul_zero, Real.cos_zero, mul_one, Real.sin_zero, add_zero,
    Real.exp_zero]; ring

private lemma hasDerivAt_neg_linear_sin (β a ω t : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (fun x ↦ -β * x + (a / ω) * Real.sin (ω * x)) (-(β - a * Real.cos (ω * t))) t :=
  (hasDerivAt_linear_sin β a ω t hω).neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by simp [Pi.neg_apply]; ring)

/-- `oscSlowWKB` solves the homogeneous ODE `y' + (β - a cos(ω t)) y = 0`. -/
theorem hasDerivAt_oscSlowWKB (β a : ℝ) {ω : ℝ} (hω : ω ≠ 0) (r_star t : ℝ) :
    HasDerivAt (oscSlowWKB β a ω r_star)
      (-(β - a * Real.cos (ω * t)) * oscSlowWKB β a ω r_star t) t :=
  (((hasDerivAt_neg_linear_sin β a ω t hω).exp).const_mul (r_star - β / (β - a))).congr_deriv
    (by simp only [oscSlowWKB_apply]; ring)

/-- WKB ansatz substitution into `ω y'(T) + (β - a cos T) y(T)` (`L1081–1105`). -/
theorem wkb_ansatz_ode_ident {p ω β a T : ℝ} (hω : ω ≠ 0) {φ J₀ J₁ φ' J₀' J₁' : ℝ → ℝ}
    (hφ : HasDerivAt φ (φ' T) T) (hJ₀ : HasDerivAt J₀ (J₀' T) T) (hJ₁ : HasDerivAt J₁ (J₁' T) T) :
    HasDerivAt (fun S ↦ p * Real.exp (φ S / ω) * (J₀ S + ω * J₁ S))
      (p * Real.exp (φ T / ω) * (φ' T / ω * (J₀ T + ω * J₁ T) + (J₀' T + ω * J₁' T))) T ∧
    ω * (p * Real.exp (φ T / ω) * (φ' T / ω * (J₀ T + ω * J₁ T) + (J₀' T + ω * J₁' T))) +
        (β - a * Real.cos T) * (p * Real.exp (φ T / ω) * (J₀ T + ω * J₁ T)) =
      p * Real.exp (φ T / ω) * (J₀ T * (φ' T + (β - a * Real.cos T)) +
        ω * (J₁ T * (φ' T + (β - a * Real.cos T)) + J₀' T) + ω ^ 2 * J₁' T) := by
  refine ⟨((((hφ.div_const ω).exp).const_mul p).fun_mul
    (hJ₀.fun_add (hJ₁.const_mul ω))).congr_deriv (by ring), ?_⟩
  field_simp [hω]; ring

/-- `O(1)` WKB eikonal phase `φ(T) = φ_star - β T + a sin T` solves `φ' + (β - a cos T) = 0`. -/
theorem wkb_order_one_phase (φ_star β a T : ℝ) :
    HasDerivAt (fun S ↦ φ_star - β * S + a * Real.sin S) (-(β - a * Real.cos T)) T ∧
      deriv (fun S ↦ φ_star - β * S + a * Real.sin S) T + (β - a * Real.cos T) = 0 := by
  have hd : HasDerivAt (fun S ↦ φ_star - β * S + a * Real.sin S) (-(β - a * Real.cos T)) T :=
    (((hasDerivAt_const T φ_star).fun_sub ((hasDerivAt_id' T).const_mul β)).fun_add
      ((Real.hasDerivAt_sin T).const_mul a)).congr_deriv (by simp; ring)
  exact ⟨hd, by rw [hd.deriv]; ring⟩

/-- `O(ω)` WKB transport equation forces `J₀` to be constant when `φ' + β - a cos T = 0`. -/
theorem wkb_order_omega_const {β a : ℝ} {φ J₀ J₁ J₀' : ℝ → ℝ}
    (hJ₀ : ∀ T : ℝ, HasDerivAt J₀ (J₀' T) T)
    (heik : ∀ T : ℝ, deriv φ T + (β - a * Real.cos T) = 0)
    (hord : ∀ T : ℝ, J₁ T * (deriv φ T + (β - a * Real.cos T)) + J₀' T = 0) :
    ∀ T : ℝ, J₀ T = J₀ 0 := fun T ↦ by
  have h0 : ∀ S, deriv J₀ S = 0 := fun S ↦ by
    have hS := hord S; rw [heik S, mul_zero, zero_add] at hS; rw [(hJ₀ S).deriv, hS]
  exact is_const_of_deriv_eq_zero (fun S ↦ (hJ₀ S).differentiableAt) h0 T 0

/-- Exact slow-variation decomposition: adding `y' + (β - a cos(ω t)) y = 0` and
`ω z_T'(ω t) + (β - a cos(ω t)) z_T(ω t) = β` gives a solution to `IsOscillatoryCharODE`. -/
theorem oscSlow_decomp_solves {β a ω r_star : ℝ} {I : Set ℝ} {y z_T : ℝ → ℝ}
    (h0 : 0 ∈ I) (hy0 : y 0 = r_star - z_T 0)
    (hy : ∀ t ∈ I, HasDerivWithinAt y (-(β - a * Real.cos (ω * t)) * y t) I t)
    (hz : ∀ t ∈ I,
      HasDerivWithinAt (fun s ↦ z_T (ω * s)) (β - (β - a * Real.cos (ω * t)) * z_T (ω * t)) I t) :
    IsOscillatoryCharODE β a ω r_star I (fun t ↦ y t + z_T (ω * t)) :=
  ⟨h0, by simp [hy0], fun t ht ↦ ((hy t ht).fun_add (hz t ht)).congr_deriv (by ring)⟩

/-- Derivative of `oscSlowApprox` when `ω ≠ 0` and `β - a cos(ω t) ≠ 0`. -/
theorem hasDerivAt_oscSlowApprox (β a : ℝ) {ω : ℝ} (hω : ω ≠ 0) (r_star : ℝ) {t : ℝ}
    (hden : β - a * Real.cos (ω * t) ≠ 0) :
    HasDerivAt (oscSlowApprox β a ω r_star)
      (β - (β - a * Real.cos (ω * t)) * oscSlowApprox β a ω r_star t -
        ω * (a * β * Real.sin (ω * t)) / (β - a * Real.cos (ω * t)) ^ 2) t := by
  have hcos : HasDerivAt (fun x ↦ β - a * Real.cos (ω * x)) (a * ω * Real.sin (ω * t)) t :=
    ((hasDerivAt_const t β).fun_sub ((hasDerivAt_cos_mul ω t).const_mul a)).congr_deriv (by ring)
  have hz : HasDerivAt (fun x ↦ β / (β - a * Real.cos (ω * x)))
      (-(ω * (a * β * Real.sin (ω * t)) / (β - a * Real.cos (ω * t)) ^ 2)) t := by
    refine ((hasDerivAt_const t β).fun_div hcos hden).congr_deriv ?_; field_simp [hden]; ring
  refine (hz.fun_add (hasDerivAt_oscSlowWKB β a hω r_star t)).congr_deriv ?_
  simp only [oscSlowApprox_apply, oscSlowWKB_apply]; field_simp [hden]; ring

/-- Exact ODE residual of `oscSlowApprox` in `eq:a_ini`:
`r'(t) + (β - a cos(ω t)) r(t) - β = - ω (a β sin(ω t)) / (β - a cos(ω t))^2`. -/
theorem oscSlowApprox_residual (β a : ℝ) {ω : ℝ} (hω : ω ≠ 0) (r_star : ℝ) {t : ℝ}
    (hden : β - a * Real.cos (ω * t) ≠ 0) :
    deriv (oscSlowApprox β a ω r_star) t +
        (β - a * Real.cos (ω * t)) * oscSlowApprox β a ω r_star t - β =
      -(ω * (a * β * Real.sin (ω * t)) / (β - a * Real.cos (ω * t)) ^ 2) := by
  rw [(hasDerivAt_oscSlowApprox β a hω r_star hden).deriv]; ring

private lemma abs_sub_mul_cos_ge (β a s : ℝ) : |β| - |a| ≤ |β - a * Real.cos s| :=
  (sub_le_sub_left ((abs_mul a (Real.cos s)).trans_le
    (mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one s))) |β|).trans
    (abs_sub_abs_le_abs_sub β (a * Real.cos s))

/-- Uniform trajectory error bound for `oscSlowApprox` when `|a| < |β|` and `ω ≠ 0`. -/
theorem abs_oscExactSol_sub_oscSlowApprox_le {β a ω : ℝ} (hβa : |a| < |β|) (hω : ω ≠ 0)
    (r_star t : ℝ) :
    |oscExactSol β a ω r_star t - oscSlowApprox β a ω r_star t| ≤
      (|t| * |a * β| / (|β| - |a|) ^ 2 * Real.exp (2 * (|β| + |a|) * |t|)) * |ω| := by
  have hgap : 0 < |β| - |a| := sub_pos.mpr hβa
  have hden : ∀ η, β - a * Real.cos (ω * η) ≠ 0 :=
    fun η ↦ abs_pos.mp (hgap.trans_le (abs_sub_mul_cos_ge β a (ω * η)))
  let δ : ℝ → ℝ := fun η ↦ -(ω * (a * β * Real.sin (ω * η)) / (β - a * Real.cos (ω * η)) ^ 2)
  have hB₁ : -β * t + (a / ω) * Real.sin (ω * t) ≤ (|β| + |a|) * |t| :=
    (add_le_add ((le_abs_self (-β * t)).trans_eq (by rw [abs_mul, abs_neg]))
      ((le_abs_self _).trans (abs_div_mul_sin_le hω))).trans_eq (by ring)
  have hB₂ : ∀ η ∈ uIcc (0 : ℝ) t, β * η - (a / ω) * Real.sin (ω * η) ≤ (|β| + |a|) * |t| :=
    fun η hη ↦ (((le_abs_self _).trans (abs_sub _ _)).trans (add_le_add
      ((abs_mul β η).trans_le (mul_le_mul_of_nonneg_left (abs_le_abs_of_mem_uIcc hη)
        (abs_nonneg _)))
      ((abs_div_mul_sin_le hω).trans (mul_le_mul_of_nonneg_left
        (abs_le_abs_of_mem_uIcc hη) (abs_nonneg _))))).trans_eq (by ring)
  have hM : ∀ η ∈ uIcc (0 : ℝ) t, |δ η| ≤ |ω| * |a * β| / (|β| - |a|) ^ 2 := fun η _ ↦ by
    dsimp only [δ]; rw [abs_neg, abs_div, abs_pow, abs_mul, abs_mul]
    refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) (abs_nonneg _))
      (sq_pos_of_pos hgap) (pow_le_pow_left₀ hgap.le (abs_sub_mul_cos_ge β a (ω * η)) 2)).trans_eq
      (by ring)
  refine (abs_sub_oscExactSol_le_of_residual_bound hω (oscSlowApprox_zero β a ω r_star) (δ := δ)
    (fun η _ ↦ hasDerivAt_oscSlowApprox β a hω r_star (hden η))
    (fun η _ ↦ by dsimp only [δ]; ring)
    ((Continuous.div (by fun_prop) (by fun_prop)
      fun η ↦ pow_ne_zero 2 (hden η)).neg.intervalIntegrable 0 t) hB₁ hB₂ hM).trans_eq ?_
  rw [← two_mul]; ring

/-- Slow-variation asymptotic error `oscExactSol - oscSlowApprox = O(ω)` as `ω → 0` (`𝓝[≠] 0`). -/
theorem oscExactSol_sub_oscSlowApprox_isBigO {β a : ℝ} (hβa : |a| < |β|) (r_star t : ℝ) :
    (fun ω : ℝ ↦ oscExactSol β a ω r_star t - oscSlowApprox β a ω r_star t) =O[𝓝[≠] 0] id := by
  refine Asymptotics.IsBigO.of_bound
    (|t| * |a * β| / (|β| - |a|) ^ 2 * Real.exp (2 * (|β| + |a|) * |t|)) ?_
  rw [eventually_nhdsWithin_iff]; filter_upwards with ω hω
  simpa [Real.norm_eq_abs] using abs_oscExactSol_sub_oscSlowApprox_le hβa hω r_star t

end SlowVariations

/-! ### 3. Appendix A.2: Fast variations of the gradients (`ω ≫ 1`) -/

section FastVariations

/-- Leading-order fast-variation profile `r₀(t) = r_star exp(-β t) + (1 - exp(-β t))`. -/
noncomputable def oscFastLead (β r_star t : ℝ) : ℝ :=
  r_star * Real.exp (-β * t) + (1 - Real.exp (-β * t))

/-- Defining equation for `oscFastLead`. -/
theorem oscFastLead_def (β r_star : ℝ) :
    oscFastLead β r_star = fun t ↦ r_star * Real.exp (-β * t) + (1 - Real.exp (-β * t)) := by rfl

/-- Pointwise evaluation of `oscFastLead`. -/
@[simp, grind =] theorem oscFastLead_apply (β r_star t : ℝ) :
    oscFastLead β r_star t = r_star * Real.exp (-β * t) + (1 - Real.exp (-β * t)) := by rfl

/-- Initial value `oscFastLead β r_star 0 = r_star`. -/
theorem oscFastLead_zero (β r_star : ℝ) : oscFastLead β r_star 0 = r_star := by simp

/-- Multiple-scales first-order correction `r₁(T₁, T₂) = a sin(T₂) r₀(T₁)` (`eq:v1_sol`). -/
noncomputable def oscFastCorr (β a r_star T₁ T₂ : ℝ) : ℝ :=
  a * Real.sin T₂ * oscFastLead β r_star T₁

/-- Defining equation for `oscFastCorr`. -/
theorem oscFastCorr_def (β a r_star : ℝ) :
    oscFastCorr β a r_star = fun T₁ T₂ ↦ a * Real.sin T₂ * oscFastLead β r_star T₁ := by rfl

/-- Pointwise evaluation of `oscFastCorr`. -/
@[simp, grind =] theorem oscFastCorr_apply (β a r_star T₁ T₂ : ℝ) :
    oscFastCorr β a r_star T₁ T₂ = a * Real.sin T₂ * oscFastLead β r_star T₁ := by rfl

/-- Fast-variation first-order approximation (`ω ≫ 1`, Appendix A.2). -/
noncomputable def oscFastApprox (β a ω r_star t : ℝ) : ℝ :=
  oscFastLead β r_star t * (1 + (a / ω) * Real.sin (ω * t))

/-- Defining equation for `oscFastApprox`. -/
theorem oscFastApprox_def (β a ω r_star : ℝ) :
    oscFastApprox β a ω r_star = fun t ↦
      oscFastLead β r_star t * (1 + (a / ω) * Real.sin (ω * t)) := by rfl

/-- Pointwise evaluation of `oscFastApprox`. -/
@[simp, grind =] theorem oscFastApprox_apply (β a ω r_star t : ℝ) :
    oscFastApprox β a ω r_star t =
      oscFastLead β r_star t * (1 + (a / ω) * Real.sin (ω * t)) := by rfl

/-- Initial value `oscFastApprox β a ω r_star 0 = r_star`. -/
theorem oscFastApprox_zero (β a ω r_star : ℝ) : oscFastApprox β a ω r_star 0 = r_star := by simp

/-- `oscFastLead` satisfies `r₀' + β r₀ = β`. -/
theorem hasDerivAt_oscFastLead (β r_star t : ℝ) :
    HasDerivAt (oscFastLead β r_star) (β - β * oscFastLead β r_star t) t := by
  have hE : HasDerivAt (fun s ↦ Real.exp (-β * s)) (Real.exp (-β * t) * (-β)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-β)).exp
  refine ((hE.const_mul r_star).fun_add ((hasDerivAt_const t (1 : ℝ)).fun_sub hE)).congr_deriv ?_
  simp only [oscFastLead_apply]; ring

/-- Period-`2π` averaging of `eq:condition_1`: periodicity of `r₁(T₁, ·)` yields
`2π r₀'(T₁) + 2π β r₀(T₁) = 2π β` (`eq:integral`), hence `r₀'(T₁) + β r₀(T₁) = β`. -/
theorem oscFastLead_period_averaging {r₀ r₀' β a : ℝ} {r₁ dr₁ : ℝ → ℝ}
    (hr₁ : ∀ T₂ ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt r₁ (dr₁ T₂) T₂)
    (hr₁_per : r₁ (2 * Real.pi) = r₁ 0) (hdr₁_int : IntervalIntegrable dr₁ volume 0 (2 * Real.pi))
    (hcond : ∀ T₂ ∈ uIcc (0 : ℝ) (2 * Real.pi), r₀' + dr₁ T₂ + (β - a * Real.cos T₂) * r₀ = β) :
    2 * Real.pi * r₀' + 2 * Real.pi * β * r₀ = 2 * Real.pi * β ∧ r₀' + β * r₀ = β := by
  have hcos : ∫ T₂ in (0 : ℝ)..(2 * Real.pi), Real.cos T₂ = 0 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_sin x)
      (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi))
  have hdr₁ : ∫ T₂ in (0 : ℝ)..(2 * Real.pi), dr₁ T₂ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hr₁ hdr₁_int, hr₁_per, sub_self]
  have hcm := (Real.continuous_cos.const_mul (a * r₀)).intervalIntegrable (μ := volume) 0
    (2 * Real.pi)
  have h2pi : 2 * Real.pi * r₀' + 2 * Real.pi * β * r₀ = 2 * Real.pi * β := calc
    2 * Real.pi * r₀' + 2 * Real.pi * β * r₀
        = ∫ T₂ in (0 : ℝ)..(2 * Real.pi),
            ((r₀' + β * r₀) + (dr₁ T₂ - (a * r₀) * Real.cos T₂)) := by
          rw [intervalIntegral.integral_add intervalIntegrable_const (hdr₁_int.sub hcm),
            intervalIntegral.integral_sub hdr₁_int hcm, intervalIntegral.integral_const_mul,
            hcos, hdr₁]
          simp only [sub_zero, mul_zero, intervalIntegral.integral_const, smul_eq_mul]; ring
      _ = ∫ T₂ in (0 : ℝ)..(2 * Real.pi), (r₀' + dr₁ T₂ + (β - a * Real.cos T₂) * r₀) :=
          intervalIntegral.integral_congr fun _ _ ↦ by ring
      _ = 2 * Real.pi * β := by
          rw [intervalIntegral.integral_congr fun T₂ hT₂ ↦ hcond T₂ hT₂]; simp
  exact ⟨h2pi, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)⟩

/-- Fast-scale derivative `∂_{T₂} r₁ = a cos(T₂) r₀(T₁)` and `r₁(T₁, 0) = 0` (`eq:oeps`). -/
theorem hasDerivAt_oscFastCorr (β a r_star T₁ T₂ : ℝ) :
    HasDerivAt (oscFastCorr β a r_star T₁) (a * Real.cos T₂ * oscFastLead β r_star T₁) T₂ ∧
      oscFastCorr β a r_star T₁ 0 = 0 ∧
      deriv (oscFastLead β r_star) T₁ + a * Real.cos T₂ * oscFastLead β r_star T₁ +
        (β - a * Real.cos T₂) * oscFastLead β r_star T₁ = β := by
  refine ⟨(((Real.hasDerivAt_sin T₂).const_mul a).mul_const
    (oscFastLead β r_star T₁)).congr_deriv rfl, by simp, ?_⟩
  rw [(hasDerivAt_oscFastLead β r_star T₁).deriv]; ring

/-- Derivative of `oscFastApprox` for `ω ≠ 0`. -/
theorem hasDerivAt_oscFastApprox (β a : ℝ) {ω : ℝ} (hω : ω ≠ 0) (r_star t : ℝ) :
    HasDerivAt (oscFastApprox β a ω r_star)
      (β - (β - a * Real.cos (ω * t)) * oscFastApprox β a ω r_star t +
        (a / ω) * Real.sin (ω * t) * (β - a * Real.cos (ω * t) * oscFastLead β r_star t)) t := by
  have hsin : HasDerivAt (fun x ↦ 1 + (a / ω) * Real.sin (ω * x)) (a * Real.cos (ω * t)) t := by
    refine ((hasDerivAt_const t (1 : ℝ)).fun_add
      ((hasDerivAt_sin_mul ω t).const_mul (a / ω))).congr_deriv ?_; field_simp [hω]; ring
  refine ((hasDerivAt_oscFastLead β r_star t).fun_mul hsin).congr_deriv ?_
  simp only [oscFastApprox_apply]; ring

/-- Exact ODE residual of `oscFastApprox` in `eq:a_ini`:
`r'(t) + (β - a cos(ω t)) r(t) - β = (a / ω) sin(ω t) (β - a cos(ω t) r₀(t))`. -/
theorem oscFastApprox_residual (β a : ℝ) {ω : ℝ} (hω : ω ≠ 0) (r_star t : ℝ) :
    deriv (oscFastApprox β a ω r_star) t +
        (β - a * Real.cos (ω * t)) * oscFastApprox β a ω r_star t - β =
      (a / ω) * Real.sin (ω * t) * (β - a * Real.cos (ω * t) * oscFastLead β r_star t) := by
  rw [(hasDerivAt_oscFastApprox β a hω r_star t).deriv]; ring

private lemma abs_integral_mul_ibp_le {t M_u M_u' M_v : ℝ} {u u' v v' : ℝ → ℝ}
    (hu : ∀ η ∈ uIcc (0 : ℝ) t, HasDerivAt u (u' η) η)
    (hv : ∀ η ∈ uIcc (0 : ℝ) t, HasDerivAt v (v' η) η)
    (hu'_c : Continuous u') (hv'_c : Continuous v')
    (hM_u : ∀ η ∈ uIcc (0 : ℝ) t, |u η| ≤ M_u) (hM_u' : ∀ η ∈ uIcc (0 : ℝ) t, |u' η| ≤ M_u')
    (hM_v : ∀ η : ℝ, |v η| ≤ M_v) :
    |∫ η in (0 : ℝ)..t, u η * v' η| ≤ (2 * M_u + |t| * M_u') * M_v := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'_c.intervalIntegrable 0 t) (hv'_c.intervalIntegrable 0 t)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (f := fun η ↦ u' η * v η) (C := M_u' * M_v) fun η hη ↦ by
      have hη' := uIoc_subset_uIcc hη; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM_u' η hη') (hM_v η) (abs_nonneg _) ((abs_nonneg _).trans (hM_u' η hη'))
  rw [Real.norm_eq_abs, sub_zero] at hint
  have hb : ∀ η ∈ uIcc (0 : ℝ) t, |u η * v η| ≤ M_u * M_v := fun η hη ↦ by
    rw [abs_mul]; exact mul_le_mul (hM_u η hη) (hM_v η) (abs_nonneg _)
      ((abs_nonneg _).trans (hM_u η hη))
  exact ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
    ((add_le_add (add_le_add (hb t right_mem_uIcc) (hb 0 left_mem_uIcc)) hint).trans_eq (by ring))

private lemma abs_oscFastLead_le_of_mem_uIcc {β r_star η t : ℝ} (hη : η ∈ uIcc (0 : ℝ) t) :
    |oscFastLead β r_star η| ≤ (|r_star| + 1) * Real.exp (|β| * |t|) + 1 := by
  have he : Real.exp (-β * η) ≤ Real.exp (|β| * |t|) :=
    (exp_mul_le_exp_abs_of_mem_uIcc (c := -β) hη).trans_eq (by rw [abs_neg])
  refine (abs_add_le _ _).trans ((add_le_add (by rw [abs_mul, abs_of_pos (Real.exp_pos _)])
    ((abs_sub _ _).trans_eq (by rw [abs_one, abs_of_pos (Real.exp_pos _)]))).trans ?_)
  nlinarith [abs_nonneg r_star]

/-- Uniform `O(1 / ω^2)` trajectory error bound for `oscFastApprox` for `1 ≤ ω`. -/
theorem abs_oscExactSol_sub_oscFastApprox_le (β a r_star t : ℝ) :
    ∃ C ≥ 0, ∀ ω : ℝ, 1 ≤ ω →
      |oscExactSol β a ω r_star t - oscFastApprox β a ω r_star t| ≤ C / ω ^ 2 := by
  let E_b := Real.exp (|β| * |t|)
  let M_lead := (|r_star| + 1) * E_b + 1
  let C₁ := 2 * (|β| * E_b) + |t| * (β ^ 2 * E_b)
  let C₂ := (2 * (|r_star| + E_b + 1) + |t| * (|β| * E_b)) / 2
  let C_g := |t| * E_b * (|a| * (|β| + |a| * M_lead)) * (|a| * Real.exp |a|)
  refine ⟨Real.exp (|β| * |t| + |a|) * (|a| * C₁ + a ^ 2 * C₂ + C_g),
    by positivity, fun ω hω ↦ ?_⟩
  have hω_pos : 0 < ω := lt_of_lt_of_le one_pos hω
  let δ : ℝ → ℝ := fun η ↦
    (a / ω) * Real.sin (ω * η) * (β - a * Real.cos (ω * η) * oscFastLead β r_star η)
  have hδ_cont : Continuous δ := by dsimp only [δ]; simp only [oscFastLead_def]; fun_prop
  have hdiff := sub_oscExactSol_eq_exp_mul_integral (β := β) (a := a) hω_pos.ne'
    (oscFastApprox_zero β a ω r_star) (fun η _ ↦ hasDerivAt_oscFastApprox β a hω_pos.ne' r_star η)
    (fun η _ ↦ by dsimp only [δ]; ring) (hδ_cont.intervalIntegrable 0 t)
  rw [abs_sub_comm, hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hE_out : Real.exp (-β * t + (a / ω) * Real.sin (ω * t)) ≤ Real.exp (|β| * |t| + |a|) :=
    Real.exp_le_exp.mpr ((linear_add_div_sin_le β a ω t).trans (add_le_add le_rfl (by
      rw [abs_div, abs_of_pos hω_pos]; exact div_le_self (abs_nonneg a) hω)))
  let u₁ := fun η ↦ β * Real.exp (β * η)
  let u₂ := fun η ↦ r_star + Real.exp (β * η) - 1
  let v₁ := fun η ↦ -(Real.cos (ω * η) / ω)
  let v₂ := fun η ↦ -(Real.cos (ω * η) * Real.cos (ω * η) / (2 * ω))
  let φ := fun η ↦ Real.exp (-(a / ω) * Real.sin (ω * η)) - 1
  have hu₁ : ∀ η : ℝ, HasDerivAt u₁ (β ^ 2 * Real.exp (β * η)) η := fun η ↦ by
    simpa [u₁, sq] using (((hasDerivAt_id' η).const_mul β).exp.const_mul β).congr_deriv (by ring)
  have hu₂ : ∀ η : ℝ, HasDerivAt u₂ (β * Real.exp (β * η)) η := fun η ↦
    (((hasDerivAt_const η r_star).fun_add ((hasDerivAt_id' η).const_mul β).exp).fun_sub
      (hasDerivAt_const η (1 : ℝ))).congr_deriv (by simp; ring)
  have hv₁ : ∀ η : ℝ, HasDerivAt v₁ (Real.sin (ω * η)) η := fun η ↦ by
    refine ((hasDerivAt_cos_mul ω η).div_const ω).neg.congr_deriv ?_; field_simp [hω_pos.ne']
  have hv₂ : ∀ η : ℝ, HasDerivAt v₂ (Real.sin (ω * η) * Real.cos (ω * η)) η := fun η ↦ by
    have hc := hasDerivAt_cos_mul ω η
    refine ((hc.fun_mul hc).div_const (2 * ω)).neg.congr_deriv ?_; field_simp [hω_pos.ne']; ring
  have hcongr : ∀ η : ℝ, δ η * Real.exp (β * η - (a / ω) * Real.sin (ω * η)) =
      (a / ω) * (u₁ η * Real.sin (ω * η)) -
        (a ^ 2 / ω) * (u₂ η * (Real.sin (ω * η) * Real.cos (ω * η))) +
        δ η * Real.exp (β * η) * φ η := fun η ↦ by
    dsimp only [δ, u₁, u₂, φ]; simp only [oscFastLead_apply]
    rw [show β * η - (a / ω) * Real.sin (ω * η) = β * η + (-(a / ω) * Real.sin (ω * η)) by ring,
      Real.exp_add]
    have hc : Real.exp (-β * η) * Real.exp (β * η) = 1 := by
      rw [← Real.exp_add, show -β * η + β * η = 0 by ring, Real.exp_zero]
    linear_combination -(a ^ 2 / ω) * Real.sin (ω * η) * Real.cos (ω * η) * (r_star - 1) * hc
  have hi₁ : IntervalIntegrable (fun η ↦ (a / ω) * (u₁ η * Real.sin (ω * η))) volume 0 t :=
    Continuous.intervalIntegrable (by dsimp only [u₁]; fun_prop) 0 t
  have hi₂ : IntervalIntegrable
      (fun η ↦ (a ^ 2 / ω) * (u₂ η * (Real.sin (ω * η) * Real.cos (ω * η)))) volume 0 t :=
    Continuous.intervalIntegrable (by dsimp only [u₂]; fun_prop) 0 t
  have hi₃ : IntervalIntegrable (fun η ↦ δ η * Real.exp (β * η) * φ η) volume 0 t :=
    Continuous.intervalIntegrable
      (by dsimp only [φ]; exact (hδ_cont.mul (by fun_prop)).mul (by fun_prop)) 0 t
  have hsplit : ∫ η in (0 : ℝ)..t, δ η * Real.exp (β * η - (a / ω) * Real.sin (ω * η)) =
      (a / ω) * (∫ η in (0 : ℝ)..t, u₁ η * Real.sin (ω * η)) -
        (a ^ 2 / ω) * (∫ η in (0 : ℝ)..t, u₂ η * (Real.sin (ω * η) * Real.cos (ω * η))) +
        (∫ η in (0 : ℝ)..t, δ η * Real.exp (β * η) * φ η) := by
    rw [intervalIntegral.integral_congr fun η _ ↦ hcongr η,
      intervalIntegral.integral_add (hi₁.sub hi₂) hi₃, intervalIntegral.integral_sub hi₁ hi₂,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have he_bd : ∀ η ∈ uIcc (0 : ℝ) t, Real.exp (β * η) ≤ E_b :=
    fun η hη ↦ exp_mul_le_exp_abs_of_mem_uIcc hη
  have hbd_e : ∀ c, ∀ η ∈ uIcc (0 : ℝ) t, |c * Real.exp (β * η)| ≤ |c| * E_b := fun c η hη ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (he_bd η hη) (abs_nonneg _)
  have hI₁ : |∫ η in (0 : ℝ)..t, u₁ η * Real.sin (ω * η)| ≤ C₁ * (1 / ω) :=
    abs_integral_mul_ibp_le (M_u := |β| * E_b) (M_u' := β ^ 2 * E_b) (M_v := 1 / ω)
      (fun η _ ↦ hu₁ η) (fun η _ ↦ hv₁ η) (by fun_prop) (by fun_prop)
      (fun η hη ↦ hbd_e β η hη)
      (fun η hη ↦ (hbd_e (β ^ 2) η hη).trans_eq (by rw [abs_pow, sq_abs])) fun η ↦ by
        dsimp only [v₁]; rw [abs_neg, abs_div, abs_of_pos hω_pos]
        exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hω_pos.le
  have hI₂ : |∫ η in (0 : ℝ)..t, u₂ η * (Real.sin (ω * η) * Real.cos (ω * η))| ≤
      C₂ * (1 / ω) :=
    (abs_integral_mul_ibp_le (M_u := |r_star| + E_b + 1) (M_u' := |β| * E_b)
      (M_v := 1 / (2 * ω)) (fun η _ ↦ hu₂ η) (fun η _ ↦ hv₂ η) (by fun_prop) (by fun_prop)
      (fun η hη ↦ by
        dsimp only [u₂]
        exact (abs_sub _ 1).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl
          ((abs_of_pos (Real.exp_pos _)).le.trans (he_bd η hη)))) (by rw [abs_one])))
      (fun η hη ↦ hbd_e β η hη) fun η ↦ by
        dsimp only [v₂]; rw [abs_neg, abs_div, abs_mul, abs_of_pos (mul_pos two_pos hω_pos)]
        exact div_le_div_of_nonneg_right ((mul_le_mul (Real.abs_cos_le_one _)
          (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (mul_one _))
          (mul_pos two_pos hω_pos).le).trans_eq (by dsimp only [C₂]; ring)
  have hIg : |∫ η in (0 : ℝ)..t, δ η * Real.exp (β * η) * φ η| ≤ C_g / ω ^ 2 := by
    have hbd : ∀ η ∈ uIoc (0 : ℝ) t, ‖δ η * Real.exp (β * η) * φ η‖ ≤
        E_b * (|a| * (|β| + |a| * M_lead)) * (|a| * Real.exp |a|) / ω ^ 2 := fun η hη ↦ by
      have hη' := uIoc_subset_uIcc hη
      have hsin : |(a / ω) * Real.sin (ω * η)| ≤ |a| / ω := by
        rw [abs_mul, abs_div, abs_of_pos hω_pos]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
      have h_d : |δ η| ≤ (|a| / ω) * (|β| + |a| * M_lead) := by
        dsimp only [δ]; rw [abs_mul]
        refine mul_le_mul hsin ((abs_sub _ _).trans (add_le_add le_rfl ?_))
          (abs_nonneg _) (by positivity)
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
          (abs_oscFastLead_le_of_mem_uIcc hη') (abs_nonneg _) (abs_nonneg _)
      have h_φ : |φ η| ≤ (|a| * Real.exp |a|) / ω := (abs_exp_sub_one_le _).trans <| by
        have hx : |-(a / ω) * Real.sin (ω * η)| ≤ |a| / ω := by rw [neg_mul, abs_neg]; exact hsin
        exact (mul_le_mul hx (Real.exp_le_exp.mpr (hx.trans (div_le_self (abs_nonneg a) hω)))
          (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (mul_le_mul h_d (he_bd η hη') (Real.exp_pos _).le (by positivity))
        h_φ (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hIg_raw := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, sub_zero] at hIg_raw; exact hIg_raw.trans_eq (by dsimp only [C_g]; ring)
  have h1 : |(a / ω) * ∫ η in (0 : ℝ)..t, u₁ η * Real.sin (ω * η)| ≤ |a| * C₁ / ω ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos hω_pos]
    exact (mul_le_mul_of_nonneg_left hI₁ (by positivity)).trans_eq (by ring)
  have h2 : |(a ^ 2 / ω) * ∫ η in (0 : ℝ)..t, u₂ η * (Real.sin (ω * η) * Real.cos (ω * η))| ≤
      a ^ 2 * C₂ / ω ^ 2 := by
    rw [abs_mul, abs_div, abs_pow, sq_abs, abs_of_pos hω_pos]
    exact (mul_le_mul_of_nonneg_left hI₂ (by positivity)).trans_eq (by ring)
  have htot : |∫ η in (0 : ℝ)..t, δ η * Real.exp (β * η - (a / ω) * Real.sin (ω * η))| ≤
      (|a| * C₁ + a ^ 2 * C₂ + C_g) / ω ^ 2 := by
    rw [hsplit]
    exact ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
      ((add_le_add (add_le_add h1 h2) hIg).trans_eq (by ring))
  exact (mul_le_mul hE_out htot (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)

/-- Fast-variation `O(1 / ω^2)` trajectory error for `oscFastApprox` as `ω → atTop`. -/
theorem oscExactSol_sub_oscFastApprox_isBigO_inv_sq (β a r_star t : ℝ) :
    (fun ω : ℝ ↦ oscExactSol β a ω r_star t - oscFastApprox β a ω r_star t) =O[atTop]
      (fun ω : ℝ ↦ 1 / ω ^ 2) := by
  obtain ⟨C, _, hC⟩ := abs_oscExactSol_sub_oscFastApprox_le β a r_star t
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ω hω
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / ω ^ 2)]
  exact (hC ω hω).trans_eq (by ring)

/-- Fast-variation `O(1 / ω)` trajectory error for `oscFastApprox` as `ω → atTop`. -/
theorem oscExactSol_sub_oscFastApprox_isBigO (β a r_star t : ℝ) :
    (fun ω : ℝ ↦ oscExactSol β a ω r_star t - oscFastApprox β a ω r_star t) =O[atTop]
      (fun ω : ℝ ↦ 1 / ω) :=
  (oscExactSol_sub_oscFastApprox_isBigO_inv_sq β a r_star t).trans <|
    Asymptotics.IsBigO.of_bound 1 (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with ω hω
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (lt_of_lt_of_le one_pos hω) (by nlinarith))

/-- Leading-order fast-variation `O(1 / ω)` trajectory error for `oscFastLead` as `ω → atTop`. -/
theorem oscExactSol_sub_oscFastLead_isBigO (β a r_star t : ℝ) :
    (fun ω : ℝ ↦ oscExactSol β a ω r_star t - oscFastLead β r_star t) =O[atTop]
      (fun ω : ℝ ↦ 1 / ω) := by
  have hcorr : (fun ω : ℝ ↦ oscFastApprox β a ω r_star t - oscFastLead β r_star t) =O[atTop]
      (fun ω : ℝ ↦ 1 / ω) := Asymptotics.IsBigO.of_bound (|oscFastLead β r_star t * a|) (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with ω hω
    have hω_pos : 0 < ω := lt_of_lt_of_le one_pos hω
    rw [show oscFastApprox β a ω r_star t - oscFastLead β r_star t =
        (oscFastLead β r_star t * a) * Real.sin (ω * t) * (1 / ω) by
        simp only [oscFastApprox_apply]; ring, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_mul, abs_of_nonneg (div_nonneg zero_le_one hω_pos.le)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
      (div_nonneg zero_le_one hω_pos.le))
  exact ((oscExactSol_sub_oscFastApprox_isBigO β a r_star t).add hcorr).congr'
    (Filter.Eventually.of_forall fun ω ↦ by ring) (Filter.Eventually.of_forall fun _ ↦ rfl)

end FastVariations

/-! ### 4. Appendix A.3: Dominant chemotaxis (`a ≫ β`, `ε = β / a ≪ 1`) -/

section DominantChemotaxis

/-- Dominant-chemotaxis leading approximation `r₀(t) = r_star exp((a / ω) sin(ω t))` (`L1191`). -/
noncomputable def oscDomChemoApprox (a ω r_star t : ℝ) : ℝ :=
  r_star * Real.exp ((a / ω) * Real.sin (ω * t))

/-- Defining equation for `oscDomChemoApprox`. -/
theorem oscDomChemoApprox_def (a ω r_star : ℝ) :
    oscDomChemoApprox a ω r_star = fun t ↦
      r_star * Real.exp ((a / ω) * Real.sin (ω * t)) := by rfl

/-- Pointwise evaluation of `oscDomChemoApprox`. -/
@[simp, grind =] theorem oscDomChemoApprox_apply (a ω r_star t : ℝ) :
    oscDomChemoApprox a ω r_star t = r_star * Real.exp ((a / ω) * Real.sin (ω * t)) := by rfl

/-- Initial value `oscDomChemoApprox a ω r_star 0 = r_star`. -/
theorem oscDomChemoApprox_zero (a ω r_star : ℝ) :
    oscDomChemoApprox a ω r_star 0 = r_star := by simp

/-- Derivative of `oscDomChemoApprox`: `r₀'(t) = a cos(ω t) r₀(t)` (`L1186`). -/
theorem hasDerivAt_oscDomChemoApprox (a : ℝ) {ω : ℝ} (hω : ω ≠ 0) (r_star t : ℝ) :
    HasDerivAt (oscDomChemoApprox a ω r_star)
      (a * Real.cos (ω * t) * oscDomChemoApprox a ω r_star t) t := by
  have hsin : HasDerivAt (fun x ↦ (a / ω) * Real.sin (ω * x)) (a * Real.cos (ω * t)) t := by
    refine ((hasDerivAt_sin_mul ω t).const_mul (a / ω)).congr_deriv ?_; field_simp [hω]
  refine (hsin.exp.const_mul r_star).congr_deriv ?_; simp only [oscDomChemoApprox_apply]; ring

/-- Homogeneous ODE `r₀' - a cos(ω t) r₀ = 0` (`L1186`). -/
theorem oscDomChemoApprox_solves_hom {a ω : ℝ} (hω : ω ≠ 0) (r_star t : ℝ) :
    deriv (oscDomChemoApprox a ω r_star) t -
        a * Real.cos (ω * t) * oscDomChemoApprox a ω r_star t = 0 := by
  rw [(hasDerivAt_oscDomChemoApprox a hω r_star t).deriv, sub_self]

/-- Exact ODE residual of `oscDomChemoApprox` in `eq:a_ini`:
`r₀'(t) + (β - a cos(ω t)) r₀(t) - β = β * (r₀(t) - 1)`. -/
theorem oscDomChemoApprox_residual {a ω : ℝ} (hω : ω ≠ 0) (β r_star t : ℝ) :
    deriv (oscDomChemoApprox a ω r_star) t +
        (β - a * Real.cos (ω * t)) * oscDomChemoApprox a ω r_star t - β =
      β * (oscDomChemoApprox a ω r_star t - 1) := by
  rw [(hasDerivAt_oscDomChemoApprox a hω r_star t).deriv]; ring

/-- Quantitative trajectory error bound for `oscDomChemoApprox` valid for all `β, t : ℝ`. -/
theorem abs_oscExactSol_sub_oscDomChemoApprox_le {a ω : ℝ} (hω : ω ≠ 0) (β r_star t : ℝ) :
    |oscExactSol β a ω r_star t - oscDomChemoApprox a ω r_star t| ≤
      (|t| * (|r_star| * Real.exp |a / ω| + 1) * Real.exp (2 * |a / ω|) *
        Real.exp (2 * |β| * |t|)) * |β| := by
  let δ : ℝ → ℝ := fun η ↦ β * (oscDomChemoApprox a ω r_star η - 1)
  have hM : ∀ η ∈ uIcc (0 : ℝ) t, |δ η| ≤ |β| * (|r_star| * Real.exp |a / ω| + 1) := fun η _ ↦ by
    dsimp only [δ]; simp only [oscDomChemoApprox_apply]; rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (((abs_sub _ _).trans_eq
      (by rw [abs_mul, abs_one, abs_of_pos (Real.exp_pos _)])).trans ?_) (abs_nonneg _)
    gcongr; exact (le_abs_self _).trans (abs_div_mul_sin_le_abs a ω (ω * η))
  refine (abs_sub_oscExactSol_le_of_residual_bound hω (oscDomChemoApprox_zero a ω r_star)
    (δ := δ) (fun η _ ↦ hasDerivAt_oscDomChemoApprox a hω r_star η)
    (fun η _ ↦ by dsimp only [δ]; ring)
    ((by simp only [δ, oscDomChemoApprox_def]; fun_prop : Continuous δ).intervalIntegrable 0 t)
    (linear_add_div_sin_le β a ω t) (fun _ hη ↦ linear_sub_div_sin_le_of_mem_uIcc hη)
    hM).trans_eq ?_
  rw [show (|β| * |t| + |a / ω|) + (|β| * |t| + |a / ω|) =
    2 * |a / ω| + 2 * |β| * |t| by ring, Real.exp_add]; ring

/-- Constant-`C * |β|` error bound for `oscDomChemoApprox` when `|β| ≤ B`. -/
theorem abs_oscExactSol_sub_oscDomChemoApprox_le_of_abs_le {a ω B : ℝ} (hω : ω ≠ 0) {β : ℝ}
    (hβ : |β| ≤ B) (r_star t : ℝ) :
    |oscExactSol β a ω r_star t - oscDomChemoApprox a ω r_star t| ≤
      (|t| * (|r_star| * Real.exp |a / ω| + 1) * Real.exp (2 * |a / ω|) *
        Real.exp (2 * B * |t|)) * |β| :=
  (abs_oscExactSol_sub_oscDomChemoApprox_le hω β r_star t).trans (by gcongr)

/-- Dominant-chemotaxis asymptotic error `O(|β|)` as `β → 0`. -/
theorem oscExactSol_sub_oscDomChemoApprox_isBigO {a ω : ℝ} (hω : ω ≠ 0) (r_star t : ℝ) :
    (fun β : ℝ ↦ oscExactSol β a ω r_star t - oscDomChemoApprox a ω r_star t) =O[𝓝 0] id := by
  refine Asymptotics.IsBigO.of_bound
    (|t| * (|r_star| * Real.exp |a / ω| + 1) * Real.exp (2 * |a / ω|) * Real.exp (2 * |t|)) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with β hβ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id]
  exact (abs_oscExactSol_sub_oscDomChemoApprox_le_of_abs_le (a := a) hω
    (by simpa [Real.dist_eq] using hβ) r_star t).trans_eq (by ring)

/-- Dominant-chemotaxis asymptotic error `O(|ε|)` in `ε = β / a` as `ε → 0`. -/
theorem oscExactSol_sub_oscDomChemoApprox_isBigO_ratio {a ω : ℝ} (hω : ω ≠ 0) (r_star t : ℝ) :
    (fun ε : ℝ ↦ oscExactSol (a * ε) a ω r_star t - oscDomChemoApprox a ω r_star t) =O[𝓝 0] id :=
  ((oscExactSol_sub_oscDomChemoApprox_isBigO (a := a) hω r_star t).comp_tendsto (by
    simpa using (continuous_const_mul a).tendsto (0 : ℝ))).trans
    (Asymptotics.IsBigO.of_bound |a| (Filter.Eventually.of_forall fun ε ↦ by
      simp [Real.norm_eq_abs]))

end DominantChemotaxis

/-! ### 5. Appendix A.4: Dominant cell proliferation (`a ≪ β`, `ε = a / β ≪ 1`) -/

section DominantGrowth

/-- First-order dominant-growth correction `r₁(t)` (`L1216`, with `γ² = β² + ω²`). -/
noncomputable def oscDomGrowthCorr (β ω r_star t : ℝ) : ℝ :=
  β * ((r_star - 1) * (β ^ 2 + ω ^ 2) * Real.sin (ω * t) + ω ^ 2 * Real.exp (β * t) *
    Real.sin (ω * t) + ω * β * Real.exp (β * t) * Real.cos (ω * t)) /
    (ω * (β ^ 2 + ω ^ 2) * Real.exp (β * t)) - β ^ 2 / (β ^ 2 + ω ^ 2) * Real.exp (-β * t)

/-- Defining equation for `oscDomGrowthCorr`. -/
theorem oscDomGrowthCorr_def (β ω r_star : ℝ) :
    oscDomGrowthCorr β ω r_star = fun t ↦
      β * ((r_star - 1) * (β ^ 2 + ω ^ 2) * Real.sin (ω * t) + ω ^ 2 * Real.exp (β * t) *
        Real.sin (ω * t) + ω * β * Real.exp (β * t) * Real.cos (ω * t)) /
        (ω * (β ^ 2 + ω ^ 2) * Real.exp (β * t)) -
        β ^ 2 / (β ^ 2 + ω ^ 2) * Real.exp (-β * t) := by rfl

/-- Pointwise evaluation of `oscDomGrowthCorr`. -/
@[simp, grind =] theorem oscDomGrowthCorr_apply (β ω r_star t : ℝ) :
    oscDomGrowthCorr β ω r_star t =
      β * ((r_star - 1) * (β ^ 2 + ω ^ 2) * Real.sin (ω * t) + ω ^ 2 * Real.exp (β * t) *
        Real.sin (ω * t) + ω * β * Real.exp (β * t) * Real.cos (ω * t)) /
        (ω * (β ^ 2 + ω ^ 2) * Real.exp (β * t)) -
        β ^ 2 / (β ^ 2 + ω ^ 2) * Real.exp (-β * t) := by rfl

/-- Initial value `oscDomGrowthCorr β ω r_star 0 = 0` when `ω ≠ 0`. -/
theorem oscDomGrowthCorr_zero {β ω : ℝ} (hω : ω ≠ 0) (r_star : ℝ) :
    oscDomGrowthCorr β ω r_star 0 = 0 := by
  have hγ : β ^ 2 + ω ^ 2 ≠ 0 := by positivity
  simp; field_simp [hω, hγ]; ring

/-- Repaired dominant-proliferation first-order approximation (`L1220` corrected). -/
noncomputable def oscDomGrowthApprox (β a ω r_star t : ℝ) : ℝ :=
  1 + ((r_star - 1) * (β ^ 2 + ω ^ 2) * ω + a * (((β ^ 2 + ω ^ 2) * (r_star - 1) +
    ω ^ 2 * Real.exp (β * t)) * Real.sin (ω * t) + ω * β * Real.exp (β * t) *
    Real.cos (ω * t) - β * ω)) / (ω * (β ^ 2 + ω ^ 2) * Real.exp (β * t))

/-- Defining equation for `oscDomGrowthApprox`. -/
theorem oscDomGrowthApprox_def (β a ω r_star : ℝ) :
    oscDomGrowthApprox β a ω r_star = fun t ↦
      1 + ((r_star - 1) * (β ^ 2 + ω ^ 2) * ω + a * (((β ^ 2 + ω ^ 2) * (r_star - 1) +
        ω ^ 2 * Real.exp (β * t)) * Real.sin (ω * t) + ω * β * Real.exp (β * t) *
        Real.cos (ω * t) - β * ω)) / (ω * (β ^ 2 + ω ^ 2) * Real.exp (β * t)) := by rfl

/-- Pointwise evaluation of `oscDomGrowthApprox`. -/
@[simp, grind =] theorem oscDomGrowthApprox_apply (β a ω r_star t : ℝ) :
    oscDomGrowthApprox β a ω r_star t =
      1 + ((r_star - 1) * (β ^ 2 + ω ^ 2) * ω + a * (((β ^ 2 + ω ^ 2) * (r_star - 1) +
        ω ^ 2 * Real.exp (β * t)) * Real.sin (ω * t) + ω * β * Real.exp (β * t) *
        Real.cos (ω * t) - β * ω)) / (ω * (β ^ 2 + ω ^ 2) * Real.exp (β * t)) := by rfl

/-- Initial value `oscDomGrowthApprox β a ω r_star 0 = r_star` when `ω ≠ 0`. -/
theorem oscDomGrowthApprox_zero {β a ω : ℝ} (hω : ω ≠ 0) (r_star : ℝ) :
    oscDomGrowthApprox β a ω r_star 0 = r_star := by
  have hγ : β ^ 2 + ω ^ 2 ≠ 0 := by positivity
  simp; field_simp [hω, hγ]; ring

private lemma exp_neg_mul_eq_inv (β x : ℝ) : Real.exp (-β * x) = (Real.exp (β * x))⁻¹ := by
  rw [show -β * x = -(β * x) by ring, Real.exp_neg]

/-- `oscDomGrowthCorr` solves the first-order ODE `r₁' + β r₁ = β cos(ω t) r₀(t)` (`L1212`). -/
theorem hasDerivAt_oscDomGrowthCorr (β : ℝ) {ω : ℝ} (hω : ω ≠ 0) (r_star t : ℝ) :
    HasDerivAt (oscDomGrowthCorr β ω r_star)
      (β * Real.cos (ω * t) * oscFastLead β r_star t - β * oscDomGrowthCorr β ω r_star t) t := by
  have hγ : β ^ 2 + ω ^ 2 ≠ 0 := by positivity
  let γ := β ^ 2 + ω ^ 2
  let g : ℝ → ℝ := fun x ↦ (β / (ω * γ)) * ((r_star - 1) * γ * Real.sin (ω * x) +
    ω ^ 2 * Real.exp (β * x) * Real.sin (ω * x) +
    ω * β * Real.exp (β * x) * Real.cos (ω * x) - β * ω)
  have hfact : ∀ x : ℝ, oscDomGrowthCorr β ω r_star x = Real.exp (-β * x) * g x := fun x ↦ by
    dsimp only [g, γ]; simp only [oscDomGrowthCorr_apply, exp_neg_mul_eq_inv]
    field_simp [hω, hγ, (Real.exp_pos (β * x)).ne']
  have hexp : HasDerivAt (fun x ↦ Real.exp (β * x)) (Real.exp (β * t) * β) t := by
    simpa using ((hasDerivAt_id' t).const_mul β).exp
  have hexp_neg : HasDerivAt (fun x ↦ Real.exp (-β * x)) (Real.exp (-β * t) * (-β)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-β)).exp
  have hg : HasDerivAt g _ t :=
    (((((hasDerivAt_sin_mul ω t).const_mul ((r_star - 1) * γ)).fun_add
      ((hexp.fun_mul (hasDerivAt_sin_mul ω t)).const_mul (ω ^ 2))).fun_add
      ((hexp.fun_mul (hasDerivAt_cos_mul ω t)).const_mul (ω * β))).fun_sub
      (hasDerivAt_const t (β * ω)) |>.const_mul (β / (ω * γ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp only [g]; ring)
  refine ((hexp_neg.fun_mul hg).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hfact)).congr_deriv ?_
  rw [hfact t]; dsimp only [g, γ]; simp only [oscFastLead_apply, exp_neg_mul_eq_inv]
  field_simp [hω, hγ, (Real.exp_pos (β * t)).ne']; ring

private lemma continuous_oscDomGrowthCorr {β ω : ℝ} (hω : ω ≠ 0) (r_star : ℝ) :
    Continuous (oscDomGrowthCorr β ω r_star) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_oscDomGrowthCorr β hω r_star x).continuousAt

/-- Algebraic expansion `r₀(t) + (a / β) r₁(t) = oscDomGrowthApprox β a ω r_star t`
(`L1220` repaired). -/
theorem oscFastLead_add_mul_oscDomGrowthCorr {β a ω : ℝ} (hβ : β ≠ 0) (hω : ω ≠ 0)
    (r_star t : ℝ) :
    oscFastLead β r_star t + (a / β) * oscDomGrowthCorr β ω r_star t =
      oscDomGrowthApprox β a ω r_star t := by
  have hγ : β ^ 2 + ω ^ 2 ≠ 0 := by positivity
  simp only [oscFastLead_apply, oscDomGrowthCorr_apply, oscDomGrowthApprox_apply,
    exp_neg_mul_eq_inv]
  field_simp [hβ, hω, hγ, (Real.exp_pos (β * t)).ne']; ring

/-- Derivative of `oscDomGrowthApprox` when `β ≠ 0` and `ω ≠ 0`. -/
theorem hasDerivAt_oscDomGrowthApprox (β a : ℝ) {ω : ℝ} (hβ : β ≠ 0) (hω : ω ≠ 0)
    (r_star t : ℝ) :
    HasDerivAt (oscDomGrowthApprox β a ω r_star)
      (β - (β - a * Real.cos (ω * t)) * oscDomGrowthApprox β a ω r_star t -
        a ^ 2 / β * Real.cos (ω * t) * oscDomGrowthCorr β ω r_star t) t := by
  refine (((hasDerivAt_oscFastLead β r_star t).fun_add
    ((hasDerivAt_oscDomGrowthCorr β hω r_star t).const_mul (a / β))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦
      (oscFastLead_add_mul_oscDomGrowthCorr hβ hω r_star x).symm)).congr_deriv ?_
  rw [← oscFastLead_add_mul_oscDomGrowthCorr hβ hω r_star t]; field_simp [hβ]; ring

/-- Exact ODE residual of `oscDomGrowthApprox` in `eq:a_ini`:
`r'(t) + (β - a cos(ω t)) r(t) - β = -(a² / β) cos(ω t) r₁(t)`. -/
theorem oscDomGrowthApprox_residual {β a ω : ℝ} (hβ : β ≠ 0) (hω : ω ≠ 0) (r_star t : ℝ) :
    deriv (oscDomGrowthApprox β a ω r_star) t +
        (β - a * Real.cos (ω * t)) * oscDomGrowthApprox β a ω r_star t - β =
      -(a ^ 2 / β) * Real.cos (ω * t) * oscDomGrowthCorr β ω r_star t := by
  rw [(hasDerivAt_oscDomGrowthApprox β a hβ hω r_star t).deriv]; ring

/-- Explicit `O(a²)` trajectory error bound for `oscDomGrowthApprox` when `|a| ≤ A` and
`|oscDomGrowthCorr β ω r_star η| ≤ M` on `uIcc 0 t`. -/
theorem abs_oscExactSol_sub_oscDomGrowthApprox_le {β a ω A M : ℝ} (hβ : β ≠ 0) (hω : ω ≠ 0)
    (ha : |a| ≤ A) {r_star t : ℝ}
    (hM : ∀ η ∈ uIcc (0 : ℝ) t, |oscDomGrowthCorr β ω r_star η| ≤ M) :
    |oscExactSol β a ω r_star t - oscDomGrowthApprox β a ω r_star t| ≤
      (|t| * (M / |β|) * Real.exp (2 * (|β| * |t| + A / |ω|))) * a ^ 2 := by
  let δ : ℝ → ℝ := fun η ↦ -(a ^ 2 / β) * Real.cos (ω * η) * oscDomGrowthCorr β ω r_star η
  have haω : |a / ω| ≤ A / |ω| := (abs_div a ω).trans_le (by gcongr)
  have hδ_bd : ∀ η ∈ uIcc (0 : ℝ) t, |δ η| ≤ (M / |β|) * a ^ 2 := fun η hη ↦ by
    dsimp only [δ]; rw [abs_mul, abs_mul, abs_neg, abs_div, abs_pow, sq_abs]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
      (hM η hη) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine (abs_sub_oscExactSol_le_of_residual_bound hω (oscDomGrowthApprox_zero hω r_star)
    (δ := δ) (fun η _ ↦ hasDerivAt_oscDomGrowthApprox β a hβ hω r_star η)
    (fun η _ ↦ by dsimp only [δ]; ring) ((Continuous.mul (by fun_prop)
      (continuous_oscDomGrowthCorr hω r_star)).intervalIntegrable 0 t)
    ((linear_add_div_sin_le β a ω t).trans (add_le_add le_rfl haω))
    (fun _ hη ↦ (linear_sub_div_sin_le_of_mem_uIcc hη).trans (add_le_add le_rfl haω))
    hδ_bd).trans_eq ?_
  rw [← two_mul]; ring

/-- Dominant-proliferation `O(a²)` trajectory error for `oscDomGrowthApprox` as `a → 0`. -/
theorem oscExactSol_sub_oscDomGrowthApprox_isBigO {β ω : ℝ} (hβ : β ≠ 0) (hω : ω ≠ 0)
    (r_star t : ℝ) :
    (fun a : ℝ ↦ oscExactSol β a ω r_star t - oscDomGrowthApprox β a ω r_star t) =O[𝓝 0]
      (fun a : ℝ ↦ a ^ 2) := by
  obtain ⟨M, hM_raw⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (s := uIcc (0 : ℝ) t) (continuous_oscDomGrowthCorr hω r_star).continuousOn
  refine Asymptotics.IsBigO.of_bound (|t| * (M / |β|) * Real.exp (2 * (|β| * |t| + 1 / |ω|))) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with a ha
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs]
  exact abs_oscExactSol_sub_oscDomGrowthApprox_le hβ hω (by simpa [Real.dist_eq] using ha)
    fun η hη ↦ by simpa [Real.norm_eq_abs] using hM_raw η hη

/-- Leading-order dominant-proliferation `O(|a|)` error for `oscFastLead` as `a → 0`. -/
theorem oscExactSol_sub_oscFastLead_isBigO_a {β ω : ℝ} (hβ : β ≠ 0) (hω : ω ≠ 0) (r_star t : ℝ) :
    (fun a : ℝ ↦ oscExactSol β a ω r_star t - oscFastLead β r_star t) =O[𝓝 0] id := by
  have hsq : (fun a : ℝ ↦ a ^ 2) =O[𝓝 0] id := Asymptotics.IsBigO.of_bound 1 (by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with a ha
    have ha1 : |a| ≤ 1 := by simpa [Real.dist_eq] using ha
    simp only [Real.norm_eq_abs, id, one_mul, abs_pow]; nlinarith [abs_nonneg a])
  have h2 : (fun a : ℝ ↦ oscDomGrowthApprox β a ω r_star t - oscFastLead β r_star t) =O[𝓝 0] id :=
    Asymptotics.IsBigO.of_bound (|oscDomGrowthCorr β ω r_star t| / |β|)
      (Filter.Eventually.of_forall fun a ↦ by
        rw [show oscDomGrowthApprox β a ω r_star t - oscFastLead β r_star t =
            (a / β) * oscDomGrowthCorr β ω r_star t by
          rw [← oscFastLead_add_mul_oscDomGrowthCorr hβ hω r_star t]; ring,
          Real.norm_eq_abs, Real.norm_eq_abs, id, abs_mul, abs_div]
        exact le_of_eq (by ring))
  exact (((oscExactSol_sub_oscDomGrowthApprox_isBigO hβ hω r_star t).trans hsq).add h2).congr'
    (Filter.Eventually.of_forall fun a ↦ by ring) (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Dominant-proliferation `O(ε²)` error in `ε = a / β` as `ε → 0`. -/
theorem oscExactSol_sub_oscDomGrowthApprox_isBigO_ratio {β ω : ℝ} (hβ : β ≠ 0) (hω : ω ≠ 0)
    (r_star t : ℝ) :
    (fun ε : ℝ ↦ oscExactSol β (β * ε) ω r_star t - oscDomGrowthApprox β (β * ε) ω r_star t)
      =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) :=
  ((oscExactSol_sub_oscDomGrowthApprox_isBigO hβ hω r_star t).comp_tendsto (by
    simpa using (continuous_const_mul β).tendsto (0 : ℝ))).trans
    (Asymptotics.IsBigO.of_bound (β ^ 2) (Filter.Eventually.of_forall fun ε ↦ by
      simp only [Function.comp_apply, Real.norm_eq_abs, mul_pow, abs_mul, abs_pow, sq_abs]
      rfl))

end DominantGrowth

end Papers.arxiv_2210_14217
