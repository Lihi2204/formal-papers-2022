module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farbod Hassani, Julian Adamek, Martin Kunz,
   Pan Shi, Peter Wittwer, "A new instability in clustering dark energy?", arXiv:2204.13098
   (v1), https://arxiv.org/abs/2204.13098v1, DOI: https://doi.org/10.1088/1361-6382/ace148.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.OrderClosed

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Curvature Blow-Up ODE at Scalar Field Extrema

This module formalizes Section 4.2 (Equations 556–592) of Hassani, Adamek, Kunz, Shi, and
Wittwer (`arXiv:2204.13098v1`), analyzing the closed autonomous ordinary differential equation
satisfied by the scalar field curvature $\kappa(\tau) = \nabla^2 \pi(\tau, x_s)$ at a
stationary extremum $x_s$ in the $c_s^2 = 0$ planar limit:
$$\kappa''(\tau) = 2 \kappa(\tau)^2, \qquad \kappa(0) = 0, \qquad \kappa'(0) = \mu.$$

## Main results

* `Papers.arxiv_2204_13098.SolvesCurvatureODEOn` and
  `Papers.arxiv_2204_13098.curvatureODE_first_integral`: first-order ODE system formulation and
  conservation of the first integral $(\kappa')^2 = \mu^2 + \frac{4}{3} \kappa^3$.
* `Papers.arxiv_2204_13098.blowupConst`, `Papers.arxiv_2204_13098.blowupTime`,
  `Papers.arxiv_2204_13098.integral_inv_sqrt_one_add_cube_eq`,
  `Papers.arxiv_2204_13098.integral_inv_sqrt_scaled_eq_blowupTime`, and
  `Papers.arxiv_2204_13098.blowupTime_one_bounds`: exact Beta/Gamma blow-up time formula
  $\tau_b(c) = \frac{2\Gamma(1/3)\Gamma(7/6)}{\sqrt{\pi}} (3 / (4c))^{1/3}$ and rigorous
  numerical bracket $2.54 < \tau_b(1) < 2.56$ around $2.5479\dots$.
* `Papers.arxiv_2204_13098.universalCurvature`: smooth desingularized universal solution
  $U(s) = -\kappa_0 + v(s)^2$ on $(-\frac{3}{2}\tau_b(c), \frac{3}{2}\tau_b(c))$ solving
  $U'' = 2U^2$ across the turning point $U(0) = -\kappa_0$.
* `Papers.arxiv_2204_13098.curvatureODE_min_exists_blowup` and
  `Papers.arxiv_2204_13098.curvatureODE_min_unique_and_maxTime`: existence, uniqueness, and
  sharp finite blow-up time $\tau_b(c)$ for minima ($\mu = c > 0$).
* `Papers.arxiv_2204_13098.curvatureODE_max_exists_blowup` and
  `Papers.arxiv_2204_13098.curvatureODE_max_unique_and_maxTime`: existence, uniqueness,
  flattening at $\tau_b(c)/2$, sign-switch at $\tau_b(c)$, and finite blow-up time $2\tau_b(c)$
  for maxima ($\mu = -c < 0$).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_13098

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### Section 1: Curvature ODE Predicate and First Integral -/

/-- A pair `(κ, κ')` solves the curvature blow-up ODE `κ'' = 2 κ^2` on `[0, T)` with initial
data `κ(0) = 0` and `κ'(0) = μ` if both functions are continuous on `[0, T)`, satisfy the right
derivative conditions at `0`, and satisfy `κ' = dκ/dτ` and `(κ')' = 2 κ^2` on `(0, T)`. -/
def SolvesCurvatureODEOn (κ κ' : ℝ → ℝ) (T μ : ℝ) : Prop :=
  0 < T ∧ κ 0 = 0 ∧ κ' 0 = μ ∧
    ContinuousOn κ (Set.Ico 0 T) ∧ ContinuousOn κ' (Set.Ico 0 T) ∧
    HasDerivWithinAt κ (κ' 0) (Set.Ici 0) 0 ∧
    HasDerivWithinAt κ' (2 * κ 0 ^ 2) (Set.Ici 0) 0 ∧
    ∀ τ ∈ Set.Ioo 0 T, HasDerivAt κ (κ' τ) τ ∧ HasDerivAt κ' (2 * κ τ ^ 2) τ

/-- Unfolding characterization of `SolvesCurvatureODEOn`. -/
@[simp]
theorem solvesCurvatureODEOn_iff (κ κ' : ℝ → ℝ) (T μ : ℝ) :
    SolvesCurvatureODEOn κ κ' T μ ↔
      0 < T ∧ κ 0 = 0 ∧ κ' 0 = μ ∧
        ContinuousOn κ (Set.Ico 0 T) ∧ ContinuousOn κ' (Set.Ico 0 T) ∧
        HasDerivWithinAt κ (κ' 0) (Set.Ici 0) 0 ∧
        HasDerivWithinAt κ' (2 * κ 0 ^ 2) (Set.Ici 0) 0 ∧
        ∀ τ ∈ Set.Ioo 0 T, HasDerivAt κ (κ' τ) τ ∧ HasDerivAt κ' (2 * κ τ ^ 2) τ :=
  Iff.rfl

/-- **First integral of the curvature ODE**: any solution of `κ'' = 2 κ^2` on `[0, T)` with
`κ(0) = 0` and `κ'(0) = μ` satisfies `κ'(τ)^2 = μ^2 + (4 / 3) * κ(τ)^3` on `[0, T)`. -/
theorem curvatureODE_first_integral {κ κ' : ℝ → ℝ} {T μ : ℝ}
    (h : SolvesCurvatureODEOn κ κ' T μ) :
    ∀ τ ∈ Set.Ico 0 T, κ' τ ^ 2 = μ ^ 2 + (4 / 3 : ℝ) * κ τ ^ 3 := by
  rcases h with ⟨_, hκ0, hκ'0, hκc, hκ'c, _, _, hd⟩
  intro τ hτ
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · simp [hκ0, hκ'0]
  · let F : ℝ → ℝ := fun s ↦ κ' s ^ 2 - (4 / 3 : ℝ) * κ s ^ 3
    have hsub : Set.Icc 0 τ ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hτ.2⟩
    have hFc : ContinuousOn F (Set.Icc 0 τ) :=
      (hκ'c.mono hsub).pow 2 |>.sub (continuousOn_const.mul ((hκc.mono hsub).pow 3))
    have hFd : ∀ s ∈ Set.Ioo 0 τ, HasDerivAt F 0 s := fun s hs ↦ by
      obtain ⟨h1, h2⟩ := hd s ⟨hs.1, hs.2.trans hτ.2⟩
      have hd1 : HasDerivAt (fun u ↦ κ' u ^ 2) (2 * κ' s * (2 * κ s ^ 2)) s := by
        simpa using h2.fun_pow 2
      have hd2 : HasDerivAt (fun u ↦ (4 / 3 : ℝ) * κ u ^ 3)
          ((4 / 3 : ℝ) * (3 * κ s ^ 2 * κ' s)) s := by
        simpa using (h1.fun_pow 3).const_mul (4 / 3 : ℝ)
      convert hd1.sub hd2 using 1
      ring
    rcases exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hτ_pos hFc hFd with ⟨ξ, _, hξ⟩
    symm at hξ
    rw [div_eq_zero_iff] at hξ
    rcases hξ with hF0 | hne
    · have hFτ : F τ = F 0 := sub_eq_zero.mp hF0
      dsimp only [F] at hFτ
      rw [hκ0, hκ'0] at hFτ
      linarith
    · exact absurd (sub_eq_zero.mp hne) hτ_pos.ne'

/-! ### Section 2: Exact Beta/Gamma Blow-Up Time Formula and Numerical Bracket -/

/-- Dimensionless Beta/Gamma blow-up constant `2 Γ(1/3) Γ(7/6) / √π`. -/
def blowupConst : ℝ :=
  2 * Real.Gamma (1 / 3) * Real.Gamma (7 / 6) / √Real.pi

/-- Definitional unfolding of `blowupConst`. -/
theorem blowupConst_def :
    blowupConst = 2 * Real.Gamma (1 / 3) * Real.Gamma (7 / 6) / √Real.pi := by
  rfl

/-- Exact finite blow-up time `τ_b(c) = blowupConst * (3 / (4 c))^(1/3)` for initial curvature
slope `c = α ∇²Ψ(x_s) > 0`. -/
def blowupTime (c : ℝ) : ℝ :=
  blowupConst * (3 / (4 * c)) ^ ((1 : ℝ) / 3)

/-- Definitional unfolding of `blowupTime`. -/
theorem blowupTime_def (c : ℝ) :
    blowupTime c = blowupConst * (3 / (4 * c)) ^ ((1 : ℝ) / 3) := by
  rfl

/-- The dimensionless blow-up constant is strictly positive. -/
theorem blowupConst_pos : 0 < blowupConst := by
  rw [blowupConst_def]
  have h1 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have h2 : 0 < Real.Gamma (7 / 6) := Real.Gamma_pos_of_pos (by norm_num)
  have h3 : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  positivity

/-- The blow-up time `blowupTime c` is strictly positive for `c > 0`. -/
theorem blowupTime_pos {c : ℝ} (hc : 0 < c) : 0 < blowupTime c := by
  rw [blowupTime_def]
  exact mul_pos blowupConst_pos (Real.rpow_pos_of_pos (by positivity) _)

private lemma cube_image_Ioi : (fun s : ℝ ↦ s ^ 3) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext x
  simp only [Set.mem_image, Set.mem_Ioi]
  constructor
  · rintro ⟨s, hs, rfl⟩
    positivity
  · intro hx
    refine ⟨x ^ ((1 : ℝ) / 3), Real.rpow_pos_of_pos hx _, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num

private lemma cube_injOn_Ioi : Set.InjOn (fun s : ℝ ↦ s ^ 3) (Set.Ioi (0 : ℝ)) := by
  intro s₁ hs₁ s₂ hs₂ h
  exact (pow_left_inj₀ hs₁.le hs₂.le (by norm_num)).mp h

private lemma cube_beta_subst_eq {s : ℝ} (hs : 0 < s) :
    |3 * s ^ 2| •
        ((s ^ 3) ^ ((1 / 3 : ℝ) - 1) * (1 + s ^ 3) ^ (-((1 / 3 : ℝ) + (1 / 6 : ℝ)))) =
      3 * (1 + s ^ 3) ^ (-(1 / 2 : ℝ)) := by
  rw [smul_eq_mul, abs_of_nonneg (by positivity)]
  have hpow : (s ^ 3) ^ ((1 / 3 : ℝ) - 1) = (s ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast s 3, ← Real.rpow_mul hs.le]
    have hexp : ((3 : ℕ) : ℝ) * ((1 / 3 : ℝ) - 1) = -((2 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hs.le, Real.rpow_natCast]
  have hexp2 : -((1 / 3 : ℝ) + (1 / 6 : ℝ)) = -(1 / 2 : ℝ) := by norm_num
  rw [hpow, hexp2]
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
  calc
    3 * s ^ 2 * ((s ^ 2)⁻¹ * (1 + s ^ 3) ^ (-(1 / 2 : ℝ))) =
        3 * (s ^ 2 * (s ^ 2)⁻¹) * (1 + s ^ 3) ^ (-(1 / 2 : ℝ)) := by ring
    _ = 3 * (1 + s ^ 3) ^ (-(1 / 2 : ℝ)) := by rw [mul_inv_cancel₀ hs2, mul_one]

/-- Integrability of `(1 + s^3)^(-1/2)` on `(0, ∞)`. -/
theorem integrableOn_inv_sqrt_one_add_cube :
    IntegrableOn (fun s : ℝ ↦ (1 + s ^ 3) ^ (-(1 / 2 : ℝ))) (Set.Ioi 0) := by
  have hbeta := TauCeti.integrableOn_rpow_mul_one_add_rpow
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1 / 6)
  rw [← cube_image_Ioi,
    MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul (f' := fun s : ℝ ↦ 3 * s ^ 2)
      measurableSet_Ioi (fun s _ ↦ ((hasDerivAt_pow 3 s).congr_deriv (by ring)).hasDerivWithinAt)
      cube_injOn_Ioi] at hbeta
  have h3 : IntegrableOn (fun s : ℝ ↦ 3 * (1 + s ^ 3) ^ (-(1 / 2 : ℝ))) (Set.Ioi 0) :=
    hbeta.congr_fun (fun s hs ↦ cube_beta_subst_eq hs) measurableSet_Ioi
  simpa [IntegrableOn] using h3.const_mul (3 : ℝ)⁻¹

private lemma beta_eq_gamma_div_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ProbabilityTheory.beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  rw [← TauCeti.integral_rpow_mul_one_sub_rpow ha hb,
    intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    Real.betaIntegral_eq_gamma_div ha hb]

/-- **Exact Beta/Gamma evaluation of `∫_0^∞ (1 + s^3)^(-1/2) ds`** (`main.tex` Eq. 578). -/
theorem integral_inv_sqrt_one_add_cube_eq :
    ∫ s in Set.Ioi (0 : ℝ), (1 + s ^ 3) ^ (-(1 / 2 : ℝ)) = blowupConst := by
  have hbeta := TauCeti.integral_rpow_mul_one_add_rpow
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 1 / 6)
  rw [← cube_image_Ioi,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f' := fun s : ℝ ↦ 3 * s ^ 2)
      measurableSet_Ioi (fun s _ ↦ ((hasDerivAt_pow 3 s).congr_deriv (by ring)).hasDerivWithinAt)
      cube_injOn_Ioi,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ cube_beta_subst_eq hs),
    MeasureTheory.integral_const_mul,
    beta_eq_gamma_div_of_pos (by norm_num) (by norm_num)] at hbeta
  have h12 : (1 / 3 : ℝ) + (1 / 6 : ℝ) = 1 / 2 := by norm_num
  have h76 : Real.Gamma (1 / 6) = 6 * Real.Gamma (7 / 6) := by
    have hg := Real.Gamma_add_one (by norm_num : (1 / 6 : ℝ) ≠ 0)
    rw [show (1 / 6 : ℝ) + 1 = 7 / 6 by norm_num] at hg
    linarith
  rw [h12, Real.Gamma_one_half_eq, h76] at hbeta
  rw [blowupConst_def]
  calc
    ∫ s in Set.Ioi (0 : ℝ), (1 + s ^ 3) ^ (-(1 / 2 : ℝ)) =
        (3 * ∫ s in Set.Ioi (0 : ℝ), (1 + s ^ 3) ^ (-(1 / 2 : ℝ))) / 3 := by ring
    _ = (Real.Gamma (1 / 3) * (6 * Real.Gamma (7 / 6)) / √Real.pi) / 3 := by rw [hbeta]
    _ = 2 * Real.Gamma (1 / 3) * Real.Gamma (7 / 6) / √Real.pi := by ring

private lemma rpow_neg_half_sq {u : ℝ} (hu : 0 < u) :
    (u ^ (-(1 / 2 : ℝ))) ^ 2 = u⁻¹ := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu.le,
    show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]

private lemma scale_cube_eq {c : ℝ} (hc : 0 < c) :
    ((3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 3 * c ^ 2 / 4 := by
  have h0 : 0 ≤ 3 * c ^ 2 / 4 := by positivity
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul h0,
    show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

private lemma scale_div_eq_rpow {c : ℝ} (hc : 0 < c) :
    (3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3) * c⁻¹ = (3 / (4 * c)) ^ ((1 : ℝ) / 3) := by
  have h1 : 0 < (3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3) * c⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (inv_pos.mpr hc)
  have h2 : 0 < (3 / (4 * c)) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
  have h0 : 0 ≤ 3 / (4 * c) := by positivity
  have h3 : ((3 / (4 * c)) ^ ((1 : ℝ) / 3)) ^ 3 = 3 / (4 * c) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul h0,
      show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  refine (pow_left_inj₀ h1.le h2.le (n := 3) (by norm_num)).mp ?_
  rw [mul_pow, inv_pow, scale_cube_eq hc, h3]
  field_simp [hc.ne']

private lemma scaled_integrand_eq {c : ℝ} (hc : 0 < c) :
    EqOn (fun s : ℝ ↦
        (c ^ 2 + (4 / 3 : ℝ) * ((3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3) * s) ^ 3) ^ (-(1 / 2 : ℝ)))
      (fun s : ℝ ↦ c⁻¹ * (1 + s ^ 3) ^ (-(1 / 2 : ℝ))) (Set.Ioi 0) := by
  intro s hs
  have hs0 : 0 < s := hs
  have hmul : c ^ 2 + (4 / 3 : ℝ) * ((3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3) * s) ^ 3 =
      c ^ 2 * (1 + s ^ 3) := by
    calc
      c ^ 2 + (4 / 3 : ℝ) * ((3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3) * s) ^ 3
          = c ^ 2 + ((4 / 3 : ℝ) * ((3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3) * s ^ 3 := by ring
      _ = c ^ 2 * (1 + s ^ 3) := by rw [scale_cube_eq hc]; ring
  dsimp only
  rw [hmul, Real.mul_rpow (sq_nonneg c) (by positivity), ← Real.rpow_natCast c 2,
    ← Real.rpow_mul hc.le, show ((2 : ℕ) : ℝ) * (-(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]

/-- Integrability of `(c^2 + (4/3) u^3)^(-1/2)` on `(0, ∞)` for `c > 0`. -/
theorem integrableOn_inv_sqrt_scaled {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ (c ^ 2 + (4 / 3 : ℝ) * u ^ 3) ^ (-(1 / 2 : ℝ))) (Set.Ioi 0) := by
  let α : ℝ := (3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3)
  have hα : 0 < α := Real.rpow_pos_of_pos (by positivity) _
  have hcomp : IntegrableOn
      (fun s : ℝ ↦ (c ^ 2 + (4 / 3 : ℝ) * (α * s) ^ 3) ^ (-(1 / 2 : ℝ))) (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      (by simpa [IntegrableOn] using integrableOn_inv_sqrt_one_add_cube.const_mul c⁻¹)
      (scaled_integrand_eq hc).symm measurableSet_Ioi
  have hsmul := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    (g := fun u : ℝ ↦ (c ^ 2 + (4 / 3 : ℝ) * u ^ 3) ^ (-(1 / 2 : ℝ)))
    (f' := fun _ : ℝ ↦ α) measurableSet_Ioi
    (fun s _ ↦ (by simpa using (hasDerivAt_id s).const_mul α : HasDerivAt (fun x ↦ α * x) α s)
      |>.hasDerivWithinAt)
    ((mul_right_injective₀ hα.ne').injOn)).mpr (by
      simpa [IntegrableOn, abs_of_pos hα] using hcomp.const_mul α)
  have himg : (fun s : ℝ ↦ α * s) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨s, hs, hs_eq⟩ ↦ hs_eq ▸ by positivity,
      fun hu ↦ ⟨u / α, div_pos hu hα, mul_div_cancel₀ u hα.ne'⟩⟩
  rwa [himg] at hsmul

/-- **Scaled blow-up time integral** (`main.tex` Eqs. 572, 578):
`∫_0^∞ (c^2 + (4/3) u^3)^(-1/2) du = blowupTime c` for `c > 0`. -/
theorem integral_inv_sqrt_scaled_eq_blowupTime {c : ℝ} (hc : 0 < c) :
    ∫ u in Set.Ioi (0 : ℝ), (c ^ 2 + (4 / 3 : ℝ) * u ^ 3) ^ (-(1 / 2 : ℝ)) = blowupTime c := by
  let α : ℝ := (3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3)
  have hα : 0 < α := Real.rpow_pos_of_pos (by positivity) _
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ (c ^ 2 + (4 / 3 : ℝ) * u ^ 3) ^ (-(1 / 2 : ℝ))) 0 hα
  rw [mul_zero, smul_eq_mul, MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    (scaled_integrand_eq hc), MeasureTheory.integral_const_mul,
    integral_inv_sqrt_one_add_cube_eq] at hcomp
  have hmul_eq : ∫ u in Set.Ioi (0 : ℝ), (c ^ 2 + (4 / 3 : ℝ) * u ^ 3) ^ (-(1 / 2 : ℝ)) =
      (α * c⁻¹) * blowupConst := by
    calc
      ∫ u in Set.Ioi (0 : ℝ), (c ^ 2 + (4 / 3 : ℝ) * u ^ 3) ^ (-(1 / 2 : ℝ)) =
          α * (α⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
            (c ^ 2 + (4 / 3 : ℝ) * u ^ 3) ^ (-(1 / 2 : ℝ))) := by
        rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
      _ = (α * c⁻¹) * blowupConst := by rw [← hcomp]; ring
  rw [hmul_eq, scale_div_eq_rpow hc, blowupTime_def]
  ring

/-- **Complementary Beta integral on `[0, 1]`**:
`∫_0^1 (1 - t^3)^(-1/2) dt = blowupConst / 2`. -/
theorem integral_inv_sqrt_one_sub_cube_eq_half :
    ∫ t in (0 : ℝ)..1, (1 - t ^ 3) ^ (-(1 / 2 : ℝ)) = blowupConst / 2 := by
  have hb := TauCeti.integral_one_sub_rpow_rpow (p := (3 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)
  have hcongr : (∫ t in (0 : ℝ)..1, (1 - t ^ (3 : ℝ)) ^ ((1 / 2 : ℝ) - 1)) =
      ∫ t in (0 : ℝ)..1, (1 - t ^ 3) ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← Real.rpow_natCast t 3]
    norm_num
  rw [hcongr, show (3 : ℝ)⁻¹ = (1 / 3 : ℝ) by norm_num,
    beta_eq_gamma_div_of_pos (by norm_num) (by norm_num),
    show (1 / 3 : ℝ) + (1 / 2 : ℝ) = 5 / 6 by norm_num,
    Real.Gamma_one_half_eq] at hb
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 6 : ℝ)
  rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num,
    show Real.pi * (1 / 6 : ℝ) = Real.pi / 6 by ring,
    Real.sin_pi_div_six] at hrefl
  have h76 : Real.Gamma (1 / 6) = 6 * Real.Gamma (7 / 6) := by
    have hg := Real.Gamma_add_one (by norm_num : (1 / 6 : ℝ) ≠ 0)
    rw [show (1 / 6 : ℝ) + 1 = 7 / 6 by norm_num] at hg
    linarith
  have hprod : 3 * Real.Gamma (5 / 6) * Real.Gamma (7 / 6) = √Real.pi * √Real.pi := by
    rw [Real.mul_self_sqrt Real.pi_pos.le]
    rw [h76] at hrefl
    linarith
  have h56 : Real.Gamma (5 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h76_ne : Real.Gamma (7 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hb, blowupConst_def]
  calc
    Real.Gamma (1 / 3) * √Real.pi / Real.Gamma (5 / 6) / 3 =
        Real.Gamma (1 / 3) * √Real.pi * Real.Gamma (7 / 6) /
          (3 * Real.Gamma (5 / 6) * Real.Gamma (7 / 6)) := by field_simp [h56, h76_ne]
    _ = Real.Gamma (1 / 3) * √Real.pi * Real.Gamma (7 / 6) / (√Real.pi * √Real.pi) := by
      rw [hprod]
    _ = 2 * Real.Gamma (1 / 3) * Real.Gamma (7 / 6) / √Real.pi / 2 := by field_simp [hpi]

private def negSqrtPoly6 (x : ℝ) : ℝ :=
  1 - 1 / 2 * x + 3 / 8 * x ^ 2 - 5 / 16 * x ^ 3 +
    35 / 128 * x ^ 4 - 63 / 256 * x ^ 5 + 231 / 1024 * x ^ 6

private def negSqrtPoly7 (x : ℝ) : ℝ :=
  negSqrtPoly6 x - 429 / 2048 * x ^ 7

private lemma negSqrtPoly7_pos {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 < negSqrtPoly7 x := by
  have heq : negSqrtPoly7 x =
      (1 - 1 / 2 * x) + x ^ 2 * (3 / 8 - 5 / 16 * x) +
        x ^ 4 * (35 / 128 - 63 / 256 * x) + x ^ 6 * (231 / 1024 - 429 / 2048 * x) := by
    dsimp only [negSqrtPoly7, negSqrtPoly6]
    ring
  rw [heq]
  have h1 : 0 < 1 - 1 / 2 * x := by linarith
  have h2 : 0 ≤ 3 / 8 - 5 / 16 * x := by linarith
  have h3 : 0 ≤ 35 / 128 - 63 / 256 * x := by linarith
  have h4 : 0 ≤ 231 / 1024 - 429 / 2048 * x := by linarith
  positivity

private lemma negSqrtPoly_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    negSqrtPoly7 x ≤ (1 + x) ^ (-(1 / 2 : ℝ)) ∧ (1 + x) ^ (-(1 / 2 : ℝ)) ≤ negSqrtPoly6 x := by
  have h7pos : 0 < negSqrtPoly7 x := negSqrtPoly7_pos hx0 hx1
  have h6pos : 0 < negSqrtPoly6 x := by
    dsimp only [negSqrtPoly7] at h7pos
    have : 0 ≤ 429 / 2048 * x ^ 7 := by positivity
    linarith
  have h1x : 0 < 1 + x := by linarith
  set y : ℝ := (1 + x) ^ (-(1 / 2 : ℝ))
  have hy_pos : 0 < y := Real.rpow_pos_of_pos h1x _
  have hy_sq : y ^ 2 * (1 + x) = 1 := by
    have hy2 : y ^ 2 = (1 + x)⁻¹ := by
      dsimp only [y]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1x.le,
        show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [hy2, inv_mul_cancel₀ h1x.ne']
  have h_low_id : 1 - negSqrtPoly7 x ^ 2 * (1 + x) =
      x ^ 8 * ((6435 - 2860 * x) / 16384 + x ^ 2 * ((3861 - 2925 * x) / 32768) +
        x ^ 4 * ((75075 - 62370 * x) / 1048576) +
        x ^ 6 * ((212355 - 184041 * x) / 4194304)) := by
    dsimp only [negSqrtPoly7, negSqrtPoly6]
    ring
  have h_low_nonneg : 0 ≤ 1 - negSqrtPoly7 x ^ 2 * (1 + x) := by
    rw [h_low_id]
    have a1 : 0 ≤ (6435 - 2860 * x) / 16384 := by linarith
    have a2 : 0 ≤ (3861 - 2925 * x) / 32768 := by linarith
    have a3 : 0 ≤ (75075 - 62370 * x) / 1048576 := by linarith
    have a4 : 0 ≤ (212355 - 184041 * x) / 4194304 := by linarith
    positivity
  have h_high_id : negSqrtPoly6 x ^ 2 * (1 + x) - 1 =
      x ^ 7 * ((6864 - 3003 * x) / 16384 + x ^ 2 * ((4004 - 3003 * x) / 32768) +
        x ^ 4 * ((76440 - 63063 * x) / 1048576) + x ^ 6 * (53361 / 1048576)) := by
    dsimp only [negSqrtPoly6]
    ring
  have h_high_nonneg : 0 ≤ negSqrtPoly6 x ^ 2 * (1 + x) - 1 := by
    rw [h_high_id]
    have b1 : 0 ≤ (6864 - 3003 * x) / 16384 := by linarith
    have b2 : 0 ≤ (4004 - 3003 * x) / 32768 := by linarith
    have b3 : 0 ≤ (76440 - 63063 * x) / 1048576 := by linarith
    positivity
  constructor
  · have hsq : negSqrtPoly7 x ^ 2 ≤ y ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ h7pos.le hy_pos.le (by norm_num)).mp hsq
  · have hsq : y ^ 2 ≤ negSqrtPoly6 x ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ hy_pos.le h6pos.le (by norm_num)).mp hsq

private lemma integral_Ioi_one_inv_sqrt_cube :
    ∫ u in Set.Ioi (1 : ℝ), (1 + u ^ 3) ^ (-(1 / 2 : ℝ)) =
      ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 + t ^ 3) ^ (-(1 / 2 : ℝ)) := by
  have himg : (fun t : ℝ ↦ t⁻¹) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (1 : ℝ) := by
    simpa using inv_Ioo_0_left (zero_lt_one' ℝ)
  have hsub : EqOn
      (fun t : ℝ ↦ |-(t ^ 2)⁻¹| • (1 + (t⁻¹) ^ 3) ^ (-(1 / 2 : ℝ)))
      (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * (1 + t ^ 3) ^ (-(1 / 2 : ℝ)))
      (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    dsimp only
    have ht0 : 0 < t := ht.1
    rw [smul_eq_mul, abs_neg, abs_of_nonneg (by positivity)]
    have h1 : 1 + (t⁻¹) ^ 3 = (t ^ 3)⁻¹ * (1 + t ^ 3) := by
      have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht0.ne'
      field_simp [ht3]
      ring
    rw [h1, Real.mul_rpow (by positivity) (by positivity)]
    have h2 : ((t ^ 3)⁻¹) ^ (-(1 / 2 : ℝ)) = t ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast t 3, ← Real.rpow_neg ht0.le, ← Real.rpow_mul ht0.le]
      norm_num
    have h3 : (t ^ 2)⁻¹ = t ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_neg ht0.le]
      norm_num
    rw [h2, h3, ← mul_assoc, ← Real.rpow_add ht0]
    norm_num
  rw [← himg,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f' := fun t : ℝ ↦ -(t ^ 2)⁻¹)
      measurableSet_Ioo (fun t ht ↦ (hasDerivAt_inv ht.1.ne').hasDerivWithinAt)
      inv_injective.injOn,
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hsub,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma integral_rpow_half_mul_pow (k : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * t ^ k = ((k : ℝ) + 1 / 2)⁻¹ := by
  have hk_ne : (k : ℝ) - 1 / 2 ≠ 0 := by
    intro h
    have h2 : 2 * k = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) = 1)
    omega
  have hk_gt : -1 < (k : ℝ) - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk_add_ne : (k : ℝ) - 1 / 2 + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have heq : (∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * t ^ k) =
      ∫ t in (0 : ℝ)..1, t ^ ((k : ℝ) - 1 / 2) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [Real.zero_rpow (by norm_num), zero_mul, Real.zero_rpow hk_ne]
    · rw [← Real.rpow_natCast t k, ← Real.rpow_add ht0]
      ring_nf
  rw [heq, integral_rpow (Or.inl hk_gt), Real.one_rpow, Real.zero_rpow hk_add_ne,
    show (k : ℝ) - 1 / 2 + 1 = (k : ℝ) + 1 / 2 by ring, sub_zero, one_div]

private lemma intervalIntegrable_half_mul_pow (k : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * t ^ k) volume 0 1 := by
  have hk_gt : -1 < (k : ℝ) - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  refine (intervalIntegral.intervalIntegrable_rpow' hk_gt).congr fun t ht ↦ ?_
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [← Real.rpow_natCast t k, ← Real.rpow_add ht.1]
  ring_nf

private lemma intervalIntegrable_half_negSqrtPoly6 :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * negSqrtPoly6 (t ^ 3)) volume 0 1 := by
  have h := intervalIntegrable_half_mul_pow
  have hsimp : (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * negSqrtPoly6 (t ^ 3)) =
      fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * t ^ 0 - 1 / 2 * (t ^ (-(1 / 2 : ℝ)) * t ^ 3) +
        3 / 8 * (t ^ (-(1 / 2 : ℝ)) * t ^ 6) - 5 / 16 * (t ^ (-(1 / 2 : ℝ)) * t ^ 9) +
        35 / 128 * (t ^ (-(1 / 2 : ℝ)) * t ^ 12) - 63 / 256 * (t ^ (-(1 / 2 : ℝ)) * t ^ 15) +
        231 / 1024 * (t ^ (-(1 / 2 : ℝ)) * t ^ 18) := by
    ext t; dsimp only [negSqrtPoly6]; ring
  rw [hsimp]
  exact ((((((h 0).sub ((h 3).const_mul _)).add ((h 6).const_mul _)).sub
    ((h 9).const_mul _)).add ((h 12).const_mul _)).sub ((h 15).const_mul _)).add
    ((h 18).const_mul _)

private lemma integral_negSqrtPoly6_cube :
    ∫ s in (0 : ℝ)..1, negSqrtPoly6 (s ^ 3) = 6478933 / 7081984 := by
  have hpow (k : ℕ) : ∫ s in (0 : ℝ)..1, s ^ k = ((k : ℝ) + 1)⁻¹ := by
    rw [integral_pow]; norm_num
  have hsimp : (fun s : ℝ ↦ negSqrtPoly6 (s ^ 3)) =
      fun s : ℝ ↦ 1 - 1 / 2 * s ^ 3 + 3 / 8 * s ^ 6 - 5 / 16 * s ^ 9 +
        35 / 128 * s ^ 12 - 63 / 256 * s ^ 15 + 231 / 1024 * s ^ 18 := by
    ext s; dsimp only [negSqrtPoly6]; ring
  rw [hsimp]
  have hint (k : ℕ) : IntervalIntegrable (fun s : ℝ ↦ s ^ k) volume 0 1 :=
    (continuous_pow k).intervalIntegrable 0 1
  have i1 := intervalIntegrable_const (c := (1 : ℝ)) (μ := volume) (a := (0 : ℝ)) (b := 1)
  have i2 := i1.sub ((hint 3).const_mul (1 / 2))
  have i3 := i2.add ((hint 6).const_mul (3 / 8))
  have i4 := i3.sub ((hint 9).const_mul (5 / 16))
  have i5 := i4.add ((hint 12).const_mul (35 / 128))
  have i6 := i5.sub ((hint 15).const_mul (63 / 256))
  rw [intervalIntegral.integral_add i6 ((hint 18).const_mul _),
    intervalIntegral.integral_sub i5 ((hint 15).const_mul _),
    intervalIntegral.integral_add i4 ((hint 12).const_mul _),
    intervalIntegral.integral_sub i3 ((hint 9).const_mul _),
    intervalIntegral.integral_add i2 ((hint 6).const_mul _),
    intervalIntegral.integral_sub i1 ((hint 3).const_mul _)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    hpow]
  norm_num

private lemma integral_negSqrtPoly7_cube :
    ∫ s in (0 : ℝ)..1, negSqrtPoly7 (s ^ 3) = 3205751 / 3540992 := by
  have hpow (k : ℕ) : ∫ s in (0 : ℝ)..1, s ^ k = ((k : ℝ) + 1)⁻¹ := by
    rw [integral_pow]; norm_num
  have hcont6 : Continuous (fun s : ℝ ↦ negSqrtPoly6 (s ^ 3)) := by
    unfold negSqrtPoly6; fun_prop
  have hsimp : (fun s : ℝ ↦ negSqrtPoly7 (s ^ 3)) =
      fun s : ℝ ↦ negSqrtPoly6 (s ^ 3) - 429 / 2048 * s ^ 21 := by
    ext s; dsimp only [negSqrtPoly7]; ring
  rw [hsimp, intervalIntegral.integral_sub (hcont6.intervalIntegrable 0 1)
    (((continuous_pow 21).intervalIntegrable 0 1).const_mul _),
    integral_negSqrtPoly6_cube, intervalIntegral.integral_const_mul, hpow]
  norm_num

private lemma integral_half_negSqrtPoly6_cube :
    ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * negSqrtPoly6 (t ^ 3) =
      9646776233 / 5076897280 := by
  have h := intervalIntegrable_half_mul_pow
  have hsimp : (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * negSqrtPoly6 (t ^ 3)) =
      fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * t ^ 0 - 1 / 2 * (t ^ (-(1 / 2 : ℝ)) * t ^ 3) +
        3 / 8 * (t ^ (-(1 / 2 : ℝ)) * t ^ 6) - 5 / 16 * (t ^ (-(1 / 2 : ℝ)) * t ^ 9) +
        35 / 128 * (t ^ (-(1 / 2 : ℝ)) * t ^ 12) - 63 / 256 * (t ^ (-(1 / 2 : ℝ)) * t ^ 15) +
        231 / 1024 * (t ^ (-(1 / 2 : ℝ)) * t ^ 18) := by
    ext t; dsimp only [negSqrtPoly6]; ring
  rw [hsimp]
  have i2 := (h 0).sub ((h 3).const_mul (1 / 2))
  have i3 := i2.add ((h 6).const_mul (3 / 8))
  have i4 := i3.sub ((h 9).const_mul (5 / 16))
  have i5 := i4.add ((h 12).const_mul (35 / 128))
  have i6 := i5.sub ((h 15).const_mul (63 / 256))
  rw [intervalIntegral.integral_add i6 ((h 18).const_mul _),
    intervalIntegral.integral_sub i5 ((h 15).const_mul _),
    intervalIntegral.integral_add i4 ((h 12).const_mul _),
    intervalIntegral.integral_sub i3 ((h 9).const_mul _),
    intervalIntegral.integral_add i2 ((h 6).const_mul _),
    intervalIntegral.integral_sub (h 0) ((h 3).const_mul _)]
  simp only [intervalIntegral.integral_const_mul, integral_rpow_half_mul_pow]
  norm_num

private lemma integral_half_negSqrtPoly7_cube :
    ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * negSqrtPoly7 (t ^ 3) =
      825368871403 / 436613166080 := by
  have h := intervalIntegrable_half_mul_pow
  have hsimp : (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * negSqrtPoly7 (t ^ 3)) =
      fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * negSqrtPoly6 (t ^ 3) -
        429 / 2048 * (t ^ (-(1 / 2 : ℝ)) * t ^ 21) := by
    ext t; dsimp only [negSqrtPoly7]; ring
  rw [hsimp, intervalIntegral.integral_sub intervalIntegrable_half_negSqrtPoly6
    ((h 21).const_mul _), integral_half_negSqrtPoly6_cube,
    intervalIntegral.integral_const_mul, integral_rpow_half_mul_pow]
  norm_num

/-- **Rigorous numerical bracket for `blowupTime 1`** (`main.tex` Eq. 584: `2.5479...`):
`2.54 < blowupTime 1 ∧ blowupTime 1 < 2.56`. -/
theorem blowupTime_one_bounds : 2.54 < blowupTime 1 ∧ blowupTime 1 < 2.56 := by
  have hsplit : blowupConst =
      (∫ s in (0 : ℝ)..1, (1 + s ^ 3) ^ (-(1 / 2 : ℝ))) +
        ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 + t ^ 3) ^ (-(1 / 2 : ℝ)) := by
    rw [← integral_inv_sqrt_one_add_cube_eq,
      ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (integrableOn_inv_sqrt_one_add_cube.mono_set Set.Ioc_subset_Ioi_self)
        (integrableOn_inv_sqrt_one_add_cube.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      ← intervalIntegral.integral_of_le zero_le_one, integral_Ioi_one_inv_sqrt_cube]
  have hint_cube : IntervalIntegrable (fun s : ℝ ↦ (1 + s ^ 3) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hpos : 0 < 1 + s ^ 3 := by linarith [pow_nonneg hs.1 3]
    exact ((continuous_const.add (continuous_pow 3)).continuousAt.rpow_const
      (Or.inl hpos.ne')).continuousWithinAt
  have hint_half : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * (1 + t ^ 3) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    refine (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)).mono_fun'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 < t := ht.1
    have h1t : 1 ≤ 1 + t ^ 3 := by linarith [pow_pos ht0 3]
    have hle1 : (1 + t ^ 3) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1t (by norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) hle1
  have hcont6 : Continuous (fun s : ℝ ↦ negSqrtPoly6 (s ^ 3)) := by unfold negSqrtPoly6; fun_prop
  have hcont7 : Continuous (fun s : ℝ ↦ negSqrtPoly7 (s ^ 3)) := by
    unfold negSqrtPoly7 negSqrtPoly6; fun_prop
  have h1_lo : ∫ s in (0 : ℝ)..1, negSqrtPoly7 (s ^ 3) ≤
      ∫ s in (0 : ℝ)..1, (1 + s ^ 3) ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_mono_on zero_le_one (hcont7.intervalIntegrable 0 1)
      hint_cube fun s hs ↦ ?_
    exact (negSqrtPoly_bounds (pow_nonneg hs.1 3) (pow_le_one₀ hs.1 hs.2)).1
  have h1_hi : ∫ s in (0 : ℝ)..1, (1 + s ^ 3) ^ (-(1 / 2 : ℝ)) ≤
      ∫ s in (0 : ℝ)..1, negSqrtPoly6 (s ^ 3) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_cube
      (hcont6.intervalIntegrable 0 1) fun s hs ↦ ?_
    exact (negSqrtPoly_bounds (pow_nonneg hs.1 3) (pow_le_one₀ hs.1 hs.2)).2
  have hint_half7 : IntervalIntegrable
      (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * negSqrtPoly7 (t ^ 3)) volume 0 1 := by
    have hsimp : (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * negSqrtPoly7 (t ^ 3)) =
        fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * negSqrtPoly6 (t ^ 3) -
          429 / 2048 * (t ^ (-(1 / 2 : ℝ)) * t ^ 21) := by
      ext t; dsimp only [negSqrtPoly7]; ring
    rw [hsimp]
    exact intervalIntegrable_half_negSqrtPoly6.sub
      ((intervalIntegrable_half_mul_pow 21).const_mul _)
  have h2_lo : ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * negSqrtPoly7 (t ^ 3) ≤
      ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 + t ^ 3) ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_half7 hint_half fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (negSqrtPoly_bounds (pow_nonneg ht.1 3) (pow_le_one₀ ht.1 ht.2)).1
      (Real.rpow_nonneg ht.1 _)
  have h2_hi : ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * (1 + t ^ 3) ^ (-(1 / 2 : ℝ)) ≤
      ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) * negSqrtPoly6 (t ^ 3) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_half
      intervalIntegrable_half_negSqrtPoly6 fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (negSqrtPoly_bounds (pow_nonneg ht.1 3) (pow_le_one₀ ht.1 ht.2)).2
      (Real.rpow_nonneg ht.1 _)
  rw [integral_negSqrtPoly7_cube] at h1_lo
  rw [integral_negSqrtPoly6_cube] at h1_hi
  rw [integral_half_negSqrtPoly7_cube] at h2_lo
  rw [integral_half_negSqrtPoly6_cube] at h2_hi
  have hconst_lo : (2.7957 : ℝ) < blowupConst := by
    have : (2.7957 : ℝ) < 3205751 / 3540992 + 825368871403 / 436613166080 := by norm_num
    linarith
  have hconst_hi : blowupConst < (2.8150 : ℝ) := by
    have : (6478933 : ℝ) / 7081984 + 9646776233 / 5076897280 < 2.8150 := by norm_num
    linarith
  set r : ℝ := (3 / (4 * (1 : ℝ))) ^ ((1 : ℝ) / 3)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr_cube : r ^ 3 = 3 / 4 := by
    dsimp only [r]
    have h0 : 0 ≤ 3 / (4 * (1 : ℝ)) := by norm_num
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul h0,
      show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    norm_num
  have hr_lo : (0.90855 : ℝ) < r := by
    refine (pow_lt_pow_iff_left₀ (n := 3) (by norm_num) hr_pos.le (by norm_num)).mp ?_
    rw [hr_cube]; norm_num
  have hr_hi : r < (0.9086 : ℝ) := by
    refine (pow_lt_pow_iff_left₀ (n := 3) hr_pos.le (by norm_num) (by norm_num)).mp ?_
    rw [hr_cube]; norm_num
  rw [blowupTime_def]
  change 2.54 < blowupConst * r ∧ blowupConst * r < 2.56
  constructor <;> nlinarith

/-! ### Section 3: Uniqueness and Maximal Interval of Existence -/

/-- **Uniqueness for the curvature ODE**: any two solutions of `κ'' = 2 κ^2` on `[0, T₁)` and
`[0, T₂)` with the same initial data `κ(0) = 0`, `κ'(0) = μ` agree on `[0, min T₁ T₂)`. -/
theorem curvatureODE_unique_on {κ₁ κ₁' κ₂ κ₂' : ℝ → ℝ} {T₁ T₂ μ : ℝ}
    (h₁ : SolvesCurvatureODEOn κ₁ κ₁' T₁ μ) (h₂ : SolvesCurvatureODEOn κ₂ κ₂' T₂ μ) :
    ∀ τ ∈ Set.Ico 0 (min T₁ T₂), κ₁ τ = κ₂ τ ∧ κ₁' τ = κ₂' τ := by
  intro τ hτ
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · exact ⟨h₁.2.1.trans h₂.2.1.symm, h₁.2.2.1.trans h₂.2.2.1.symm⟩
  · rcases h₁ with ⟨_, hκ₁0, hκ₁'0, hκ₁c, hκ₁'c, _, _, hd₁⟩
    rcases h₂ with ⟨_, hκ₂0, hκ₂'0, hκ₂c, hκ₂'c, _, _, hd₂⟩
    let E : ℝ → ℝ := fun t ↦ (κ₁ t - κ₂ t) ^ 2 + (κ₁' t - κ₂' t) ^ 2
    have hsub₁ : Set.Icc 0 τ ⊆ Set.Ico 0 T₁ :=
      fun t ht ↦ ⟨ht.1, ht.2.trans_lt (lt_of_lt_of_le hτ.2 (min_le_left _ _))⟩
    have hsub₂ : Set.Icc 0 τ ⊆ Set.Ico 0 T₂ :=
      fun t ht ↦ ⟨ht.1, ht.2.trans_lt (lt_of_lt_of_le hτ.2 (min_le_right _ _))⟩
    have hEc : ContinuousOn E (Set.Icc 0 τ) := ((hκ₁c.mono hsub₁).sub (hκ₂c.mono hsub₂)).pow 2
      |>.add (((hκ₁'c.mono hsub₁).sub (hκ₂'c.mono hsub₂)).pow 2)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_const.add
      (continuousOn_const.mul ((hκ₁c.mono hsub₁).add (hκ₂c.mono hsub₂))) :
        ContinuousOn (fun t ↦ 2 + 4 * (κ₁ t + κ₂ t)) (Set.Icc 0 τ))
    have hdE : ∀ t ∈ Set.Ioo 0 τ, HasDerivAt E
        ((κ₁ t - κ₂ t) * (κ₁' t - κ₂' t) * (2 + 4 * (κ₁ t + κ₂ t))) t := fun t ht ↦ by
      obtain ⟨d1, d1'⟩ := hd₁ t ⟨ht.1, ht.2.trans (lt_of_lt_of_le hτ.2 (min_le_left _ _))⟩
      obtain ⟨d2, d2'⟩ := hd₂ t ⟨ht.1, ht.2.trans (lt_of_lt_of_le hτ.2 (min_le_right _ _))⟩
      convert ((d1.sub d2).fun_pow 2).add ((d1'.sub d2').fun_pow 2) using 1
      simp only [Pi.sub_apply]; ring
    have hE' : ∀ t ∈ Set.Ioo 0 τ, deriv E t ≤ M * E t := fun t ht ↦ by
      have hbd : |2 + 4 * (κ₁ t + κ₂ t)| ≤ M := by
        simpa only [Real.norm_eq_abs, Pi.add_apply] using hM t ⟨ht.1.le, ht.2.le⟩
      have hab : |κ₁ t - κ₂ t| * |κ₁' t - κ₂' t| ≤ E t := by
        dsimp only [E]
        nlinarith [sq_nonneg (|κ₁ t - κ₂ t| - |κ₁' t - κ₂' t|), sq_abs (κ₁ t - κ₂ t),
          sq_abs (κ₁' t - κ₂' t)]
      rw [(hdE t ht).deriv]
      calc
        (κ₁ t - κ₂ t) * (κ₁' t - κ₂' t) * (2 + 4 * (κ₁ t + κ₂ t))
            ≤ (|κ₁ t - κ₂ t| * |κ₁' t - κ₂' t|) * |2 + 4 * (κ₁ t + κ₂ t)| := by
          rw [← abs_mul, ← abs_mul]; exact le_abs_self _
        _ ≤ M * E t := by rw [mul_comm M]; exact mul_le_mul hab hbd (by positivity) (by positivity)
    have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hEc
      (fun t ht ↦ (hdE t ht).differentiableAt) (by simp [E, hκ₁0, hκ₂0, hκ₁'0, hκ₂'0])
      (fun t _ ↦ by dsimp only [E]; positivity) hE' (Set.right_mem_Icc.mpr hτ.1)
    dsimp only [E] at hzero
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (κ₁' τ - κ₂' τ)])),
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (κ₁ τ - κ₂ τ)]))⟩

/-- **Maximality under finite-time blow-up**: if a solution `κ` on `[0, T₀)` diverges to `+∞` as
`τ → T₀⁻`, no solution with the same initial data exists on any strictly larger `[0, T)`. -/
theorem curvatureODE_no_extension_of_tendsto_atTop {κ κ' : ℝ → ℝ} {T₀ μ : ℝ}
    (h : SolvesCurvatureODEOn κ κ' T₀ μ) (hblow : Tendsto κ (𝓝[<] T₀) atTop) :
    ¬∃ (κ₂ κ₂' : ℝ → ℝ) (T : ℝ), T₀ < T ∧ SolvesCurvatureODEOn κ₂ κ₂' T μ := by
  rintro ⟨κ₂, κ₂', T, hT, h₂⟩
  have hagree : κ₂ =ᶠ[𝓝[<] T₀] κ := by
    filter_upwards [Ico_mem_nhdsLT h.1] with τ hτ
    exact (curvatureODE_unique_on h h₂ τ ⟨hτ.1, lt_min hτ.2 (hτ.2.trans hT)⟩).1.symm
  have hcont : ContinuousAt κ₂ T₀ := h₂.2.2.2.1.continuousAt (Ico_mem_nhds h.1 hT)
  exact not_tendsto_atTop_of_tendsto_nhds (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (hblow.congr' hagree.symm)

/-! ### Section 4: Desingularized Universal Solution -/

private def turnCurv (c : ℝ) : ℝ :=
  (3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3)

private lemma turnCurv_pos {c : ℝ} (hc : 0 < c) : 0 < turnCurv c :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma turnCurv_cube {c : ℝ} (hc : 0 < c) : turnCurv c ^ 3 = 3 * c ^ 2 / 4 :=
  scale_cube_eq hc

private lemma turnCurv_sqrt_scale {c : ℝ} (hc : 0 < c) :
    √3 / (2 * √(turnCurv c)) = (3 / (4 * c)) ^ ((1 : ℝ) / 3) := by
  have hκ0 : 0 < turnCurv c := turnCurv_pos hc
  refine (pow_left_inj₀ (by positivity) (Real.rpow_pos_of_pos (by positivity) _).le
    (n := 6) (by norm_num)).mp ?_
  have hlhs : (√3 / (2 * √(turnCurv c))) ^ 6 = 9 / (16 * c ^ 2) := by
    rw [show (√3 / (2 * √(turnCurv c))) ^ 6 = (((√3) ^ 2) / (4 * (√(turnCurv c)) ^ 2)) ^ 3
        by ring, Real.sq_sqrt (by norm_num), Real.sq_sqrt hκ0.le,
      show (3 / (4 * turnCurv c)) ^ 3 = 27 / (64 * turnCurv c ^ 3) by ring, turnCurv_cube hc]
    field_simp [hc.ne']; ring
  have hrhs : ((3 / (4 * c)) ^ ((1 : ℝ) / 3)) ^ 6 = 9 / (16 * c ^ 2) := by
    rw [show ((3 / (4 * c)) ^ ((1 : ℝ) / 3)) ^ 6 = (((3 / (4 * c)) ^ ((1 : ℝ) / 3)) ^ 3) ^ 2
        by ring, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
      show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    ring
  rw [hlhs, hrhs]

private def desingPoly (c w : ℝ) : ℝ :=
  (w ^ 4 - 3 * turnCurv c * w ^ 2 + 3 * turnCurv c ^ 2) / 3

private lemma desingPoly_pos {c : ℝ} (hc : 0 < c) (w : ℝ) : 0 < desingPoly c w := by
  have hκ0 : 0 < turnCurv c := turnCurv_pos hc
  have hid : desingPoly c w = (w ^ 2 - 3 / 2 * turnCurv c) ^ 2 / 3 + turnCurv c ^ 2 / 4 := by
    dsimp only [desingPoly]; ring
  rw [hid]; positivity

private lemma desingPoly_contDiff (c : ℝ) : ContDiff ℝ 2 (desingPoly c) := by
  change ContDiff ℝ 2 fun w ↦ (w ^ 4 - 3 * turnCurv c * w ^ 2 + 3 * turnCurv c ^ 2) / 3
  fun_prop

private lemma hasDerivAt_desingPoly (c w : ℝ) :
    HasDerivAt (desingPoly c) (4 / 3 * w ^ 3 - 2 * turnCurv c * w) w := by
  have hd : HasDerivAt (fun x ↦ (x ^ 4 - 3 * turnCurv c * x ^ 2 + 3 * turnCurv c ^ 2) / 3)
      ((4 * w ^ 3 - 3 * turnCurv c * (2 * w)) / 3) w := by
    simpa using (((hasDerivAt_pow 4 w).sub ((hasDerivAt_pow 2 w).const_mul _)).add_const _
      |>.div_const 3)
  exact hd.congr_deriv (by ring)

private def desingSpeed (c w : ℝ) : ℝ :=
  √(desingPoly c w)

private lemma desingSpeed_pos {c : ℝ} (hc : 0 < c) (w : ℝ) : 0 < desingSpeed c w :=
  Real.sqrt_pos.mpr (desingPoly_pos hc w)

private lemma desingSpeed_sq {c : ℝ} (hc : 0 < c) (w : ℝ) :
    desingSpeed c w ^ 2 = desingPoly c w :=
  Real.sq_sqrt (desingPoly_pos hc w).le

private lemma desingSpeed_neg (c w : ℝ) : desingSpeed c (-w) = desingSpeed c w := by
  dsimp only [desingSpeed, desingPoly]; ring_nf

private lemma desingSpeed_continuous (c : ℝ) : Continuous (desingSpeed c) :=
  (desingPoly_contDiff c).continuous.sqrt

private lemma desingSpeed_contDiff {c : ℝ} (hc : 0 < c) : ContDiff ℝ 2 (desingSpeed c) :=
  (desingPoly_contDiff c).sqrt (fun w ↦ (desingPoly_pos hc w).ne')

private lemma hasDerivAt_desingSpeed {c : ℝ} (hc : 0 < c) (w : ℝ) :
    HasDerivAt (desingSpeed c) ((2 / 3 * w ^ 3 - turnCurv c * w) / desingSpeed c w) w := by
  refine ((hasDerivAt_desingPoly c w).sqrt (desingPoly_pos hc w).ne').congr_deriv ?_
  change (4 / 3 * w ^ 3 - 2 * turnCurv c * w) / (2 * desingSpeed c w) = _
  ring

private lemma desingSpeed_turn {c : ℝ} (hc : 0 < c) :
    2 * √(turnCurv c) * desingSpeed c (√(turnCurv c)) = c := by
  have hκ0 : 0 < turnCurv c := turnCurv_pos hc
  refine (pow_left_inj₀ (mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr hκ0))
    (desingSpeed_pos hc _)).le hc.le (n := 2) (by norm_num)).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hκ0.le, desingSpeed_sq hc]
  dsimp only [desingPoly]
  rw [show (√(turnCurv c)) ^ 4 = ((√(turnCurv c)) ^ 2) ^ 2 by ring, Real.sq_sqrt hκ0.le]
  trans 4 / 3 * turnCurv c ^ 3; · ring
  rw [turnCurv_cube hc]; ring

private lemma first_integral_desing {c : ℝ} (hc : 0 < c) (w : ℝ) :
    c ^ 2 + (4 / 3 : ℝ) * (w ^ 2 - turnCurv c) ^ 3 = 4 * w ^ 2 * desingSpeed c w ^ 2 := by
  have hc2 : c ^ 2 = (4 / 3 : ℝ) * turnCurv c ^ 3 := by linarith [turnCurv_cube hc]
  rw [desingSpeed_sq hc w, hc2]; dsimp only [desingPoly]; ring

private lemma second_deriv_desing {c : ℝ} (hc : 0 < c) (w : ℝ) :
    2 * desingSpeed c w ^ 2 + 2 * w * ((2 / 3 : ℝ) * w ^ 3 - turnCurv c * w) =
      2 * (-turnCurv c + w ^ 2) ^ 2 := by
  rw [desingSpeed_sq hc w]; dsimp only [desingPoly]; ring

private lemma complementary_desing {c : ℝ} (hc : 0 < c) (w : ℝ) :
    1 - (1 - w ^ 2 / turnCurv c) ^ 3 = 3 * w ^ 2 * desingSpeed c w ^ 2 / turnCurv c ^ 3 := by
  have hκ0 : turnCurv c ≠ 0 := (turnCurv_pos hc).ne'
  rw [desingSpeed_sq hc w]; dsimp only [desingPoly]; field_simp [hκ0]; ring

/-- Desingularized inverse-time map `s(v) = ∫_0^v (q(w))⁻¹ dw` sending `v ∈ ℝ` onto
`(-(3/2) τ_b(c), (3/2) τ_b(c))`. -/
def timeMap (c v : ℝ) : ℝ :=
  ∫ w in (0 : ℝ)..v, (desingSpeed c w)⁻¹

/-- Definitional unfolding of `timeMap`. -/
theorem timeMap_def (c v : ℝ) :
    timeMap c v = ∫ w in (0 : ℝ)..v,
      (√((w ^ 4 - 3 * ((3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3)) * w ^ 2 +
        3 * ((3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2) / 3))⁻¹ := by
  rfl

/-- `timeMap c 0 = 0`. -/
@[simp]
theorem timeMap_zero (c : ℝ) : timeMap c 0 = 0 := by
  rw [timeMap]; exact intervalIntegral.integral_same

/-- `timeMap c` is odd: `timeMap c (-v) = -timeMap c v`. -/
theorem timeMap_neg (c v : ℝ) : timeMap c (-v) = -timeMap c v := by
  have hcongr : (∫ w in (0 : ℝ)..v, (desingSpeed c w)⁻¹) =
      ∫ w in (0 : ℝ)..v, (desingSpeed c (-w))⁻¹ :=
    intervalIntegral.integral_congr fun w _ ↦ by rw [desingSpeed_neg]
  rw [timeMap, timeMap, hcongr, intervalIntegral.integral_comp_neg (fun w ↦ (desingSpeed c w)⁻¹),
    neg_zero, intervalIntegral.integral_symm 0 (-v)]
  ring

private lemma hasDerivAt_timeMap {c : ℝ} (hc : 0 < c) (v : ℝ) :
    HasDerivAt (timeMap c) (desingSpeed c v)⁻¹ v := by
  have hcont : Continuous fun w ↦ (desingSpeed c w)⁻¹ :=
    (desingSpeed_continuous c).inv₀ fun w ↦ (desingSpeed_pos hc w).ne'
  change HasDerivAt (fun u ↦ ∫ w in (0 : ℝ)..u, (desingSpeed c w)⁻¹) (desingSpeed c v)⁻¹ v
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 v)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 v)) hcont.continuousAt

/-- `timeMap c` is `C^2` for `c > 0`. -/
theorem contDiff_timeMap {c : ℝ} (hc : 0 < c) : ContDiff ℝ 2 (timeMap c) := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun v ↦ (hasDerivAt_timeMap hc v).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
  rw [show deriv (timeMap c) = fun v ↦ (desingSpeed c v)⁻¹ from
    funext fun v ↦ (hasDerivAt_timeMap hc v).deriv]
  exact ((desingSpeed_contDiff hc).inv fun w ↦ (desingSpeed_pos hc w).ne').of_le (by norm_num)

/-- `timeMap c` is continuous for `c > 0`. -/
theorem continuous_timeMap {c : ℝ} (hc : 0 < c) : Continuous (timeMap c) :=
  continuous_iff_continuousAt.mpr fun v ↦ (hasDerivAt_timeMap hc v).continuousAt

/-- `timeMap c` is strictly increasing for `c > 0`. -/
theorem strictMono_timeMap {c : ℝ} (hc : 0 < c) : StrictMono (timeMap c) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_timeMap hc) fun v ↦ inv_pos.mpr (desingSpeed_pos hc v)

/-- `timeMap c` maps `√κ₀` to `blowupTime c / 2`. -/
theorem timeMap_turn {c : ℝ} (hc : 0 < c) :
    timeMap c (√((3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3))) = blowupTime c / 2 := by
  change timeMap c (√(turnCurv c)) = blowupTime c / 2
  have hκ0 : 0 < turnCurv c := turnCurv_pos hc
  let φ : ℝ → ℝ := fun w ↦ 1 - w ^ 2 / turnCurv c
  have himg : φ '' Set.Ioo 0 (√(turnCurv c)) = Set.Ioo (0 : ℝ) 1 := by
    ext t; simp only [Set.mem_image, Set.mem_Ioo, φ]; constructor
    · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
      have hw2 : w ^ 2 < turnCurv c := by nlinarith [Real.sq_sqrt hκ0.le]
      exact ⟨sub_pos.mpr ((div_lt_one hκ0).mpr hw2),
        sub_lt_self 1 (div_pos (sq_pos_of_pos hw0) hκ0)⟩
    · rintro ⟨ht0, ht1⟩
      refine ⟨√(turnCurv c * (1 - t)), ⟨Real.sqrt_pos.mpr (mul_pos hκ0 (sub_pos.mpr ht1)),
        Real.sqrt_lt_sqrt (mul_nonneg hκ0.le (sub_nonneg.mpr ht1.le)) (by nlinarith)⟩, ?_⟩
      rw [Real.sq_sqrt (mul_nonneg hκ0.le (sub_nonneg.mpr ht1.le))]; field_simp [hκ0.ne']; ring
  have hinj : Set.InjOn φ (Set.Ioo 0 (√(turnCurv c))) := fun w₁ hw₁ w₂ hw₂ heq ↦
    (pow_left_inj₀ hw₁.1.le hw₂.1.le (n := 2) (by norm_num)).mp
      ((div_left_inj₀ hκ0.ne').mp (by dsimp only [φ] at heq; linarith))
  have hderiv : ∀ w ∈ Set.Ioo 0 (√(turnCurv c)),
      HasDerivWithinAt φ (-2 * w / turnCurv c) (Set.Ioo 0 (√(turnCurv c))) w := fun w _ ↦
    (((hasDerivAt_pow 2 w).div_const (turnCurv c)).const_sub 1
      |>.congr_deriv (by ring)).hasDerivWithinAt
  have hsub : EqOn (fun w : ℝ ↦ |-2 * w / turnCurv c| • (1 - φ w ^ 3) ^ (-(1 / 2 : ℝ)))
      (fun w : ℝ ↦ (2 * √(turnCurv c) / √3) * (desingSpeed c w)⁻¹)
      (Set.Ioo 0 (√(turnCurv c))) := fun w hw ↦ by
    dsimp only
    have hw0 : 0 < w := hw.1
    have hds_pos : 0 < desingSpeed c w := desingSpeed_pos hc w
    have hφ : φ w ∈ Set.Ioo (0 : ℝ) 1 := himg ▸ Set.mem_image_of_mem φ hw
    have hu_pos : 0 < 1 - φ w ^ 3 := sub_pos.mpr (pow_lt_one₀ hφ.1.le hφ.2 (by norm_num))
    have hab : (1 - φ w ^ 3) ^ (-(1 / 2 : ℝ)) =
        turnCurv c * √(turnCurv c) / (√3 * w * desingSpeed c w) := by
      refine (pow_left_inj₀ (Real.rpow_pos_of_pos hu_pos _).le (by positivity)
        (n := 2) (by norm_num)).mp ?_
      rw [rpow_neg_half_sq hu_pos]; dsimp only [φ]
      rw [complementary_desing hc w, inv_div, div_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt hκ0.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    have habs : |-2 * w / turnCurv c| = 2 * w / turnCurv c := by
      rw [show -2 * w / turnCurv c = -(2 * w / turnCurv c) by ring, abs_neg,
        abs_of_pos (div_pos (mul_pos two_pos hw0) hκ0)]
    rw [smul_eq_mul, habs, hab]
    have hs3 : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hκ0.ne', hw0.ne', hds_pos.ne', hs3]
  have hI : blowupConst / 2 = (2 * √(turnCurv c) / √3) * timeMap c (√(turnCurv c)) := by
    rw [← integral_inv_sqrt_one_sub_cube_eq_half, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← himg,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hsub, MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (Real.sqrt_nonneg _), timeMap]
  have hmul : timeMap c (√(turnCurv c)) = (√3 / (2 * √(turnCurv c))) * (blowupConst / 2) := by
    field_simp [(Real.sqrt_pos.mpr hκ0).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
      at hI ⊢; linarith
  rw [hmul, turnCurv_sqrt_scale hc, blowupTime_def]; ring

/-- As `v → +∞`, `timeMap c v → (3 / 2) * blowupTime c`. -/
theorem tendsto_timeMap_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (timeMap c) atTop (𝓝 (3 / 2 * blowupTime c)) := by
  have hκ0 : 0 < turnCurv c := turnCurv_pos hc
  let ψ : ℝ → ℝ := fun w ↦ w ^ 2 - turnCurv c
  have himg : ψ '' Set.Ioi (√(turnCurv c)) = Set.Ioi (0 : ℝ) := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi, ψ]; constructor
    · rintro ⟨w, hw, rfl⟩; nlinarith [Real.sq_sqrt hκ0.le, Real.sqrt_nonneg (turnCurv c)]
    · intro hu; refine ⟨√(u + turnCurv c), Real.sqrt_lt_sqrt hκ0.le (by linarith), ?_⟩
      rw [Real.sq_sqrt (by linarith)]; ring
  have hinj : Set.InjOn ψ (Set.Ioi (√(turnCurv c))) := fun w₁ hw₁ w₂ hw₂ heq ↦
    (pow_left_inj₀ (lt_trans (Real.sqrt_pos.mpr hκ0) hw₁).le
      (lt_trans (Real.sqrt_pos.mpr hκ0) hw₂).le (n := 2) (by norm_num)).mp
      (by dsimp only [ψ] at heq; linarith)
  have hderiv : ∀ w ∈ Set.Ioi (√(turnCurv c)),
      HasDerivWithinAt ψ (2 * w) (Set.Ioi (√(turnCurv c))) w := fun w _ ↦
    (((hasDerivAt_pow 2 w).sub_const (turnCurv c)).congr_deriv (by ring)).hasDerivWithinAt
  have hsub : EqOn (fun w : ℝ ↦ |2 * w| • (c ^ 2 + (4 / 3 : ℝ) * ψ w ^ 3) ^ (-(1 / 2 : ℝ)))
      (fun w : ℝ ↦ (desingSpeed c w)⁻¹) (Set.Ioi (√(turnCurv c))) := fun w hw ↦ by
    dsimp only
    have hw0 : 0 < w := lt_trans (Real.sqrt_pos.mpr hκ0) hw
    have hds_pos : 0 < desingSpeed c w := desingSpeed_pos hc w
    have hψ_pos : 0 < ψ w := by rw [← Set.mem_Ioi, ← himg]; exact Set.mem_image_of_mem ψ hw
    have hu_pos : 0 < c ^ 2 + (4 / 3 : ℝ) * ψ w ^ 3 := by positivity
    have hab : (c ^ 2 + (4 / 3 : ℝ) * ψ w ^ 3) ^ (-(1 / 2 : ℝ)) =
        (2 * w * desingSpeed c w)⁻¹ := by
      refine (pow_left_inj₀ (Real.rpow_pos_of_pos hu_pos _).le (by positivity)
        (n := 2) (by norm_num)).mp ?_
      rw [rpow_neg_half_sq hu_pos, inv_pow, show (2 * w * desingSpeed c w) ^ 2 =
        4 * w ^ 2 * desingSpeed c w ^ 2 by ring, first_integral_desing hc w]
    rw [smul_eq_mul, abs_of_pos (mul_pos two_pos hw0), hab]
    field_simp [hw0.ne', hds_pos.ne']
  have hint_tail : IntegrableOn (fun w : ℝ ↦ (desingSpeed c w)⁻¹) (Set.Ioi (√(turnCurv c))) := by
    have hsc := integrableOn_inv_sqrt_scaled hc
    rw [← himg, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hderiv hinj] at hsc
    exact hsc.congr_fun hsub measurableSet_Ioi
  have hval_tail : ∫ w in Set.Ioi (√(turnCurv c)), (desingSpeed c w)⁻¹ = blowupTime c := by
    have hsc := integral_inv_sqrt_scaled_eq_blowupTime hc
    rwa [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hderiv hinj, MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hsub] at hsc
  have hcont : Continuous fun w : ℝ ↦ (desingSpeed c w)⁻¹ :=
    (desingSpeed_continuous c).inv₀ fun w ↦ (desingSpeed_pos hc w).ne'
  have hadd : ∀ v : ℝ, timeMap c v =
      timeMap c (√(turnCurv c)) + ∫ w in √(turnCurv c)..v, (desingSpeed c w)⁻¹ := fun v ↦ by
    rw [timeMap, timeMap, intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hturn : timeMap c (√(turnCurv c)) = blowupTime c / 2 := timeMap_turn hc
  rw [show 3 / 2 * blowupTime c = timeMap c (√(turnCurv c)) + blowupTime c by rw [hturn]; ring]
  refine Tendsto.congr (fun v ↦ (hadd v).symm) (tendsto_const_nhds.add ?_)
  rw [← hval_tail]
  exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (√(turnCurv c)) hint_tail tendsto_id

/-- As `v → -∞`, `timeMap c v → -(3 / 2 * blowupTime c)`. -/
theorem tendsto_timeMap_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (timeMap c) atBot (𝓝 (-(3 / 2 * blowupTime c))) :=
  (((tendsto_timeMap_atTop hc).comp tendsto_neg_atBot_atTop).neg).congr
    fun v ↦ by dsimp only [Function.comp_def]; rw [timeMap_neg, neg_neg]

/-- The image of `timeMap c` is the open interval `(-(3/2) τ_b(c), (3/2) τ_b(c))`. -/
theorem range_timeMap {c : ℝ} (hc : 0 < c) :
    Set.range (timeMap c) = Set.Ioo (-(3 / 2 * blowupTime c)) (3 / 2 * blowupTime c) := by
  have hmono := strictMono_timeMap hc
  have htop := tendsto_timeMap_atTop hc
  have hlt_top : ∀ v : ℝ, timeMap c v < 3 / 2 * blowupTime c := fun v ↦ by
    by_contra! hge
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      (htop.eventually (Iio_mem_nhds (lt_of_le_of_lt hge (hmono (lt_add_one v)))))
    exact (hM (max M (v + 1)) (le_max_left _ _)).not_ge (hmono.monotone (le_max_right _ _))
  ext s; simp only [Set.mem_range, Set.mem_Ioo]; constructor
  · rintro ⟨v, rfl⟩; refine ⟨?_, hlt_top v⟩
    have h := hlt_top (-v); rw [timeMap_neg] at h; linarith
  · rintro ⟨hs_lo, hs_hi⟩
    obtain ⟨A, hA⟩ := Filter.eventually_atBot.mp
      ((tendsto_timeMap_atBot hc).eventually (Iio_mem_nhds hs_lo))
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (htop.eventually (Ioi_mem_nhds hs_hi))
    obtain ⟨v, _, hv⟩ := intermediate_value_Icc (le_trans (min_le_left A B) (le_max_left A B))
      (continuous_timeMap hc).continuousOn
      ⟨(hA _ (min_le_left _ _)).le, (hB _ (le_max_right _ _)).le⟩
    exact ⟨v, hv⟩

/-- Desingularized coordinate `v(s)` defined on `(-(3/2) τ_b(c), (3/2) τ_b(c))` as the order
inverse of `timeMap c` (extended by `0` outside the domain or for `c ≤ 0`). -/
def universalV (c s : ℝ) : ℝ :=
  let _ := Classical.propDecidable (s ∈ Set.range (timeMap c))
  if h : 0 < c then
    if hs : s ∈ Set.range (timeMap c) then
      ((strictMono_timeMap h).orderIso (timeMap c)).symm ⟨s, hs⟩
    else 0
  else 0

/-- Right-inverse property of `universalV c` on `(-(3/2) τ_b(c), (3/2) τ_b(c))`. -/
theorem timeMap_universalV {c s : ℝ} (hc : 0 < c)
    (hs : s ∈ Set.Ioo (-(3 / 2 * blowupTime c)) (3 / 2 * blowupTime c)) :
    timeMap c (universalV c s) = s := by
  have hmem : s ∈ Set.range (timeMap c) := (range_timeMap hc).symm ▸ hs
  dsimp only [universalV]; split_ifs
  exact congrArg Subtype.val
    (((strictMono_timeMap hc).orderIso (timeMap c)).apply_symm_apply ⟨s, hmem⟩)

/-- Left-inverse property of `universalV c` on `ℝ`. -/
theorem universalV_timeMap {c v : ℝ} (hc : 0 < c) : universalV c (timeMap c v) = v := by
  have hmem : timeMap c v ∈ Set.range (timeMap c) := ⟨v, rfl⟩
  dsimp only [universalV]; split_ifs
  exact ((strictMono_timeMap hc).orderIso (timeMap c)).symm_apply_apply v

/-- `universalV c 0 = 0` for `c > 0`. -/
@[simp]
theorem universalV_zero {c : ℝ} (hc : 0 < c) : universalV c 0 = 0 := by
  simpa [timeMap_zero] using universalV_timeMap hc (v := 0)

/-- `universalV c` is odd on `(-(3/2) τ_b(c), (3/2) τ_b(c))`. -/
theorem universalV_neg {c s : ℝ} (hc : 0 < c)
    (hs : s ∈ Set.Ioo (-(3 / 2 * blowupTime c)) (3 / 2 * blowupTime c)) :
    universalV c (-s) = -universalV c s := by
  have hneg : timeMap c (-universalV c s) = -s := by rw [timeMap_neg, timeMap_universalV hc hs]
  rw [← hneg, universalV_timeMap hc]

/-- `universalV c` is strictly increasing on `(-(3/2) τ_b(c), (3/2) τ_b(c))`. -/
theorem strictMonoOn_universalV {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (universalV c) (Set.Ioo (-(3 / 2 * blowupTime c)) (3 / 2 * blowupTime c)) := by
  intro s₁ hs₁ s₂ hs₂ hlt; by_contra! hle
  have htm := (strictMono_timeMap hc).monotone hle
  rw [timeMap_universalV hc hs₁, timeMap_universalV hc hs₂] at htm; exact hlt.not_ge htm

/-- `universalV c (blowupTime c / 2) = √((3 * c^2 / 4)^(1/3))` for `c > 0`. -/
theorem universalV_half_blowupTime {c : ℝ} (hc : 0 < c) :
    universalV c (blowupTime c / 2) = √((3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3)) := by
  rw [← timeMap_turn hc, universalV_timeMap hc]

/-- `universalV c (-(blowupTime c / 2)) = -√((3 * c^2 / 4)^(1/3))` for `c > 0`. -/
theorem universalV_neg_half_blowupTime {c : ℝ} (hc : 0 < c) :
    universalV c (-(blowupTime c / 2)) = -√((3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3)) := by
  have hτ : 0 < blowupTime c := blowupTime_pos hc
  rw [universalV_neg hc ⟨by linarith, by linarith⟩, universalV_half_blowupTime hc]

private lemma continuousAt_universalV {c s : ℝ} (hc : 0 < c)
    (hs : s ∈ Set.Ioo (-(3 / 2 * blowupTime c)) (3 / 2 * blowupTime c)) :
    ContinuousAt (universalV c) s := by
  rw [Metric.continuousAt_iff]; intro ε hε
  set v := universalV c s
  have hmono := strictMono_timeMap hc
  have htv : timeMap c v = s := timeMap_universalV hc hs
  have ha_mem := (range_timeMap hc).subset ⟨v - ε, rfl⟩
  have hb_mem := (range_timeMap hc).subset ⟨v + ε, rfl⟩
  refine ⟨min (s - timeMap c (v - ε)) (timeMap c (v + ε) - s),
    lt_min (by linarith [htv ▸ hmono (by linarith : v - ε < v)])
      (by linarith [htv ▸ hmono (by linarith : v < v + ε)]), fun {t} ht ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢
  have hlo : timeMap c (v - ε) < t := by
    linarith [(abs_lt.mp ht).1, min_le_left (s - timeMap c (v - ε)) (timeMap c (v + ε) - s)]
  have hhi : t < timeMap c (v + ε) := by
    linarith [(abs_lt.mp ht).2, min_le_right (s - timeMap c (v - ε)) (timeMap c (v + ε) - s)]
  have htt := timeMap_universalV hc ⟨lt_trans ha_mem.1 hlo, lt_trans hhi hb_mem.2⟩
  rw [← htt] at hlo hhi
  exact abs_lt.mpr ⟨by linarith [hmono.lt_iff_lt.mp hlo], by linarith [hmono.lt_iff_lt.mp hhi]⟩

private lemma hasDerivAt_universalV {c s : ℝ} (hc : 0 < c)
    (hs : s ∈ Set.Ioo (-(3 / 2 * blowupTime c)) (3 / 2 * blowupTime c)) :
    HasDerivAt (universalV c) (desingSpeed c (universalV c s)) s := by
  have hev : ∀ᶠ t in 𝓝 s, timeMap c (universalV c t) = t :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦ timeMap_universalV hc ht
  have hd := (hasDerivAt_timeMap hc (universalV c s)).of_local_left_inverse
    (continuousAt_universalV hc hs) (inv_ne_zero (desingSpeed_pos hc _).ne') hev
  rwa [inv_inv] at hd

/-- As `s → (3/2 * blowupTime c)⁻`, `universalV c s → +∞`. -/
theorem tendsto_universalV_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (universalV c) (𝓝[<] (3 / 2 * blowupTime c)) atTop := by
  rw [tendsto_atTop]
  intro M
  have hM_mem := (range_timeMap hc).subset ⟨M, rfl⟩
  filter_upwards [Ioo_mem_nhdsLT hM_mem.2] with s hs
  have hle : timeMap c M ≤ timeMap c (universalV c s) := by
    rw [timeMap_universalV hc ⟨lt_trans hM_mem.1 hs.1, hs.2⟩]; exact hs.1.le
  exact (strictMono_timeMap hc).le_iff_le.mp hle

/-- **Universal desingularized curvature solution** `U(s) = -κ₀ + v(s)^2` on
`(-(3/2) τ_b(c), (3/2) τ_b(c))`, solving `U'' = 2 U^2` smoothly across the turning point
`U(0) = -κ₀`. -/
def universalCurvature (c s : ℝ) : ℝ :=
  -((3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3)) + universalV c s ^ 2

/-- Definitional unfolding of `universalCurvature`. -/
theorem universalCurvature_def (c s : ℝ) :
    universalCurvature c s =
      -((3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3)) + universalV c s ^ 2 := by
  rfl

/-- `universalCurvature c` is even on `(-(3/2) τ_b(c), (3/2) τ_b(c))`. -/
theorem universalCurvature_neg {c s : ℝ} (hc : 0 < c)
    (hs : s ∈ Set.Ioo (-(3 / 2 * blowupTime c)) (3 / 2 * blowupTime c)) :
    universalCurvature c (-s) = universalCurvature c s := by
  simp only [universalCurvature_def, universalV_neg hc hs, neg_sq]

/-- At the turning point `s = 0`, `universalCurvature c 0 = -((3 * c^2 / 4)^(1/3))`. -/
theorem universalCurvature_zero {c : ℝ} (hc : 0 < c) :
    universalCurvature c 0 = -((3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3)) := by
  simp [universalCurvature_def, universalV_zero hc]

/-- `universalCurvature c (blowupTime c / 2) = 0` for `c > 0`. -/
theorem universalCurvature_half_blowupTime {c : ℝ} (hc : 0 < c) :
    universalCurvature c (blowupTime c / 2) = 0 := by
  rw [universalCurvature_def, universalV_half_blowupTime hc,
    Real.sq_sqrt (Real.rpow_nonneg (by positivity) _), neg_add_cancel]

/-- `universalCurvature c (-(blowupTime c / 2)) = 0` for `c > 0`. -/
theorem universalCurvature_neg_half_blowupTime {c : ℝ} (hc : 0 < c) :
    universalCurvature c (-(blowupTime c / 2)) = 0 := by
  have hτ : 0 < blowupTime c := blowupTime_pos hc
  rw [universalCurvature_neg hc ⟨by linarith, by linarith⟩, universalCurvature_half_blowupTime hc]

private lemma hasDerivAt_universalCurvature_explicit {c s : ℝ} (hc : 0 < c)
    (hs : s ∈ Set.Ioo (-(3 / 2 * blowupTime c)) (3 / 2 * blowupTime c)) :
    HasDerivAt (universalCurvature c)
      (2 * universalV c s * desingSpeed c (universalV c s)) s := by
  change HasDerivAt (fun t ↦ -turnCurv c + universalV c t ^ 2) _ s
  exact (((hasDerivAt_universalV hc hs).fun_pow 2).const_add (-turnCurv c)).congr_deriv (by ring)

private lemma deriv_universalCurvature_eq {c s : ℝ} (hc : 0 < c)
    (hs : s ∈ Set.Ioo (-(3 / 2 * blowupTime c)) (3 / 2 * blowupTime c)) :
    deriv (universalCurvature c) s = 2 * universalV c s * desingSpeed c (universalV c s) :=
  (hasDerivAt_universalCurvature_explicit hc hs).deriv

/-- `universalCurvature c` is differentiable on `(-(3/2) τ_b(c), (3/2) τ_b(c))`. -/
theorem hasDerivAt_universalCurvature {c s : ℝ} (hc : 0 < c)
    (hs : s ∈ Set.Ioo (-(3 / 2 * blowupTime c)) (3 / 2 * blowupTime c)) :
    HasDerivAt (universalCurvature c) (deriv (universalCurvature c) s) s :=
  (hasDerivAt_universalCurvature_explicit hc hs).differentiableAt.hasDerivAt

/-- **Second-order ODE on the desingularized domain**: `U''(s) = 2 U(s)^2` for all
`s ∈ (-(3/2) τ_b(c), (3/2) τ_b(c))`. -/
theorem hasDerivAt_deriv_universalCurvature {c s : ℝ} (hc : 0 < c)
    (hs : s ∈ Set.Ioo (-(3 / 2 * blowupTime c)) (3 / 2 * blowupTime c)) :
    HasDerivAt (deriv (universalCurvature c)) (2 * universalCurvature c s ^ 2) s := by
  let g : ℝ → ℝ := fun t ↦ 2 * universalV c t * desingSpeed c (universalV c t)
  have hv := hasDerivAt_universalV hc hs
  have hds : HasDerivAt (fun t ↦ desingSpeed c (universalV c t))
      (2 / 3 * universalV c s ^ 3 - turnCurv c * universalV c s) s :=
    ((hasDerivAt_desingSpeed hc (universalV c s)).comp s hv).congr_deriv
      (div_mul_cancel₀ _ (desingSpeed_pos hc (universalV c s)).ne')
  have hg : HasDerivAt g (2 * universalCurvature c s ^ 2) s := by
    refine ((hv.const_mul 2).mul hds).congr_deriv ?_
    rw [universalCurvature_def]
    change _ = 2 * (-turnCurv c + universalV c s ^ 2) ^ 2
    rw [← second_deriv_desing hc (universalV c s)]; ring
  exact hg.congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun t ht ↦ deriv_universalCurvature_eq hc ht)

/-- At the turning point `s = 0`, `U'(0) = 0`. -/
theorem deriv_universalCurvature_zero {c : ℝ} (hc : 0 < c) :
    deriv (universalCurvature c) 0 = 0 := by
  have hτ : 0 < blowupTime c := blowupTime_pos hc
  rw [deriv_universalCurvature_eq hc ⟨by linarith, by linarith⟩, universalV_zero hc]; ring

/-- At `s = blowupTime c / 2`, `U'(blowupTime c / 2) = c`. -/
theorem deriv_universalCurvature_half_blowupTime {c : ℝ} (hc : 0 < c) :
    deriv (universalCurvature c) (blowupTime c / 2) = c := by
  have hτ : 0 < blowupTime c := blowupTime_pos hc
  have hv : universalV c (blowupTime c / 2) = √(turnCurv c) := universalV_half_blowupTime hc
  rw [deriv_universalCurvature_eq hc ⟨by linarith, by linarith⟩, hv]
  exact desingSpeed_turn hc

/-- At `s = -(blowupTime c / 2)`, `U'(-(blowupTime c / 2)) = -c`. -/
theorem deriv_universalCurvature_neg_half_blowupTime {c : ℝ} (hc : 0 < c) :
    deriv (universalCurvature c) (-(blowupTime c / 2)) = -c := by
  have hτ : 0 < blowupTime c := blowupTime_pos hc
  have hv : universalV c (-(blowupTime c / 2)) = -√(turnCurv c) :=
    universalV_neg_half_blowupTime hc
  rw [deriv_universalCurvature_eq hc ⟨by linarith, by linarith⟩, hv, desingSpeed_neg]
  linarith [desingSpeed_turn hc]

/-- As `s → (3/2 * blowupTime c)⁻`, `universalCurvature c s → +∞`. -/
theorem tendsto_universalCurvature_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (universalCurvature c) (𝓝[<] (3 / 2 * blowupTime c)) atTop := by
  have hsq : Tendsto (fun s ↦ universalV c s ^ 2) (𝓝[<] (3 / 2 * blowupTime c)) atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_universalV_atTop hc)
  have hadd := tendsto_const_nhds (x := -((3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3))).add_atTop hsq
  exact hadd.congr fun s ↦ (universalCurvature_def c s).symm

/-! ### Section 5: Existence, Uniqueness, and Sharp Blow-Up Times for Minima and Maxima -/

private lemma universalCurvature_shift_solves {c shift T μ : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hlo : -(3 / 2 * blowupTime c) < shift) (hhi : T + shift ≤ 3 / 2 * blowupTime c)
    (hκ0 : universalCurvature c shift = 0) (hκ'0 : deriv (universalCurvature c) shift = μ) :
    SolvesCurvatureODEOn (fun τ ↦ universalCurvature c (τ + shift))
      (fun τ ↦ deriv (universalCurvature c) (τ + shift)) T μ := by
  have hmem : ∀ τ ∈ Set.Ico 0 T,
      τ + shift ∈ Set.Ioo (-(3 / 2 * blowupTime c)) (3 / 2 * blowupTime c) := fun τ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hdiff : ∀ τ ∈ Set.Ico 0 T,
      HasDerivAt (fun t ↦ universalCurvature c (t + shift))
        (deriv (universalCurvature c) (τ + shift)) τ := fun τ hτ ↦ by
    convert! (hasDerivAt_universalCurvature hc (hmem τ hτ)).comp τ
      ((hasDerivAt_id τ).add_const shift) using 1
    simp
  have hdiff' : ∀ τ ∈ Set.Ico 0 T,
      HasDerivAt (fun t ↦ deriv (universalCurvature c) (t + shift))
        (2 * universalCurvature c (τ + shift) ^ 2) τ := fun τ hτ ↦ by
    convert! (hasDerivAt_deriv_universalCurvature hc (hmem τ hτ)).comp τ
      ((hasDerivAt_id τ).add_const shift) using 1
    simp
  refine ⟨hT, by simpa using hκ0, by simpa using hκ'0,
    fun τ hτ ↦ (hdiff τ hτ).continuousAt.continuousWithinAt,
    fun τ hτ ↦ (hdiff' τ hτ).continuousAt.continuousWithinAt,
    by simpa using (hdiff 0 ⟨le_rfl, hT⟩).hasDerivWithinAt,
    by simpa using (hdiff' 0 ⟨le_rfl, hT⟩).hasDerivWithinAt,
    fun τ hτ ↦ ⟨hdiff τ ⟨hτ.1.le, hτ.2⟩, hdiff' τ ⟨hτ.1.le, hτ.2⟩⟩⟩

private lemma universalCurvature_shift_blowup {c shift Tmax : ℝ} (hc : 0 < c)
    (hhi : Tmax + shift = 3 / 2 * blowupTime c) :
    Tendsto (fun τ : ℝ ↦ universalCurvature c (τ + shift)) (𝓝[<] Tmax) atTop := by
  refine (tendsto_universalCurvature_atTop hc).comp ?_
  rw [← hhi]
  refine tendsto_nhdsWithin_iff.mpr
    ⟨((continuous_id.add continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun τ (hτ : τ < Tmax) ↦
        (show τ + shift < Tmax + shift from by linarith)⟩

private lemma universalCurvature_shift_unique {c shift Tmax μ : ℝ} (hc : 0 < c)
    (hTmax : 0 < Tmax) (hlo : -(3 / 2 * blowupTime c) < shift)
    (hhi : Tmax + shift = 3 / 2 * blowupTime c)
    (hκ0 : universalCurvature c shift = 0) (hκ'0 : deriv (universalCurvature c) shift = μ)
    {κ κ' : ℝ → ℝ} {T : ℝ} (h : SolvesCurvatureODEOn κ κ' T μ) :
    T ≤ Tmax ∧
      (∀ τ ∈ Set.Ico 0 T,
        κ τ = universalCurvature c (τ + shift) ∧
          κ' τ = deriv (universalCurvature c) (τ + shift)) ∧
      (T = Tmax → Tendsto κ (𝓝[<] Tmax) atTop) := by
  let κ₀ : ℝ → ℝ := fun τ ↦ universalCurvature c (τ + shift)
  let κ₀' : ℝ → ℝ := fun τ ↦ deriv (universalCurvature c) (τ + shift)
  have hsol := universalCurvature_shift_solves hc hTmax hlo hhi.le hκ0 hκ'0
  have hblow : Tendsto κ₀ (𝓝[<] Tmax) atTop := universalCurvature_shift_blowup hc hhi
  have hle : T ≤ Tmax := by
    by_contra! hgt
    exact curvatureODE_no_extension_of_tendsto_atTop hsol hblow ⟨κ, κ', T, hgt, h⟩
  have hagree : ∀ τ ∈ Set.Ico 0 T, κ τ = κ₀ τ ∧ κ' τ = κ₀' τ := fun τ hτ ↦
    curvatureODE_unique_on h hsol τ ⟨hτ.1, lt_min hτ.2 (hτ.2.trans_le hle)⟩
  refine ⟨hle, hagree, fun hT ↦ ?_⟩
  subst hT
  exact hblow.congr' (eventually_of_mem (Ico_mem_nhdsLT hTmax) fun τ hτ ↦ (hagree τ hτ).1.symm)

private lemma universalCurvature_nonneg_of_ge {c s : ℝ} (hc : 0 < c)
    (hs : s ∈ Set.Ioo (-(3 / 2 * blowupTime c)) (3 / 2 * blowupTime c))
    (hge : blowupTime c / 2 ≤ s) :
    0 ≤ universalCurvature c s ∧ 0 < deriv (universalCurvature c) s := by
  have hτb : 0 < blowupTime c := blowupTime_pos hc
  have hv_half : universalV c (blowupTime c / 2) = √(turnCurv c) := universalV_half_blowupTime hc
  have hv_ge : √(turnCurv c) ≤ universalV c s := by
    rw [← hv_half]
    exact (strictMonoOn_universalV hc).monotoneOn ⟨by linarith, by linarith⟩ hs hge
  have hv_pos : 0 < universalV c s := lt_of_lt_of_le (Real.sqrt_pos.mpr (turnCurv_pos hc)) hv_ge
  refine ⟨?_, ?_⟩
  · have hsq : turnCurv c ≤ universalV c s ^ 2 := by
      simpa [Real.sq_sqrt (turnCurv_pos hc).le] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hv_ge 2
    change 0 ≤ -turnCurv c + universalV c s ^ 2; linarith
  · rw [deriv_universalCurvature_eq hc hs]
    exact mul_pos (mul_pos two_pos hv_pos) (desingSpeed_pos hc _)

/-- **Existence and blow-up at minima (`μ = c > 0`)**: there exists a solution `(κ, κ')` on
`[0, blowupTime c)` with `κ ≥ 0`, `κ' > 0`, and `κ(τ) → +∞` as `τ → blowupTime c⁻`. -/
theorem curvatureODE_min_exists_blowup {c : ℝ} (hc : 0 < c) :
    ∃ κ κ' : ℝ → ℝ, SolvesCurvatureODEOn κ κ' (blowupTime c) c ∧
      (∀ τ ∈ Set.Ico 0 (blowupTime c), 0 ≤ κ τ ∧ 0 < κ' τ) ∧
      Tendsto κ (𝓝[<] blowupTime c) atTop :=
  ⟨fun τ ↦ universalCurvature c (τ + blowupTime c / 2),
    fun τ ↦ deriv (universalCurvature c) (τ + blowupTime c / 2),
    universalCurvature_shift_solves hc (blowupTime_pos hc)
      (by linarith [blowupTime_pos hc]) (by linarith)
      (universalCurvature_half_blowupTime hc) (deriv_universalCurvature_half_blowupTime hc),
    fun τ hτ ↦ universalCurvature_nonneg_of_ge hc
      ⟨by linarith [hτ.1, blowupTime_pos hc], by linarith [hτ.2]⟩ (by linarith [hτ.1]),
    universalCurvature_shift_blowup hc (by ring)⟩

/-- **Uniqueness and sharp maximal interval at minima (`μ = c > 0`)**: every solution on `[0, T)`
with `κ'(0) = c` satisfies `T ≤ blowupTime c`, agrees with the minimum solution on `[0, T)`, and
if `T = blowupTime c` blows up at `blowupTime c`. -/
theorem curvatureODE_min_unique_and_maxTime {c : ℝ} (hc : 0 < c) {κ κ' : ℝ → ℝ} {T : ℝ}
    (h : SolvesCurvatureODEOn κ κ' T c) :
    T ≤ blowupTime c ∧
      (∀ τ ∈ Set.Ico 0 T,
        κ τ = universalCurvature c (τ + blowupTime c / 2) ∧
          κ' τ = deriv (universalCurvature c) (τ + blowupTime c / 2)) ∧
      (T = blowupTime c → Tendsto κ (𝓝[<] blowupTime c) atTop) :=
  universalCurvature_shift_unique hc (blowupTime_pos hc) (by linarith [blowupTime_pos hc])
    (by ring) (universalCurvature_half_blowupTime hc)
    (deriv_universalCurvature_half_blowupTime hc) h

/-- **Existence, flattening, sign-switch, and blow-up at maxima (`μ = -c < 0`)**: there exists a
solution `(κ, κ')` on `[0, 2 * blowupTime c)` that decreases on `[0, blowupTime c / 2]` to the
flat turning point `-((3 * c^2 / 4)^(1/3))` with `κ'(τ_b/2) = 0`, recovers with positive slope on
`(τ_b/2, τ_b)` back to `κ(τ_b) = 0` with sign-switched slope `κ'(τ_b) = c`, remains nonnegative on
`[τ_b, 2 τ_b)`, and blows up at `2 * blowupTime c`. -/
theorem curvatureODE_max_exists_blowup {c : ℝ} (hc : 0 < c) :
    ∃ κ κ' : ℝ → ℝ, SolvesCurvatureODEOn κ κ' (2 * blowupTime c) (-c) ∧
      StrictAntiOn κ (Set.Icc 0 (blowupTime c / 2)) ∧
      (∀ τ ∈ Set.Ico 0 (blowupTime c / 2), κ' τ < 0) ∧
      κ (blowupTime c / 2) = -((3 * c ^ 2 / 4 : ℝ) ^ ((1 : ℝ) / 3)) ∧
      κ' (blowupTime c / 2) = 0 ∧
      (∀ τ ∈ Set.Ioo (blowupTime c / 2) (blowupTime c), 0 < κ' τ ∧ κ τ < 0) ∧
      κ (blowupTime c) = 0 ∧
      κ' (blowupTime c) = c ∧
      (∀ τ ∈ Set.Ico (blowupTime c) (2 * blowupTime c), 0 ≤ κ τ ∧ 0 < κ' τ) ∧
      Tendsto κ (𝓝[<] (2 * blowupTime c)) atTop := by
  have hτb : 0 < blowupTime c := blowupTime_pos hc
  have h0 : (0 : ℝ) ∈ Set.Ioo (-(3 / 2 * blowupTime c)) (3 / 2 * blowupTime c) :=
    ⟨by linarith, by linarith⟩
  have hh : blowupTime c / 2 ∈ Set.Ioo (-(3 / 2 * blowupTime c)) (3 / 2 * blowupTime c) :=
    ⟨by linarith, by linarith⟩
  let κ : ℝ → ℝ := fun τ ↦ universalCurvature c (τ - blowupTime c / 2)
  let κ' : ℝ → ℝ := fun τ ↦ deriv (universalCurvature c) (τ - blowupTime c / 2)
  have hsol : SolvesCurvatureODEOn κ κ' (2 * blowupTime c) (-c) := by
    simpa [κ, κ', sub_eq_add_neg] using universalCurvature_shift_solves hc (T := 2 * blowupTime c)
      (by linarith) (by linarith) (by linarith) (universalCurvature_neg_half_blowupTime hc)
      (deriv_universalCurvature_neg_half_blowupTime hc)
  have hphase1 : ∀ τ ∈ Set.Ico 0 (blowupTime c / 2), κ' τ < 0 := fun τ hτ ↦ by
    have hs : τ - blowupTime c / 2 ∈
        Set.Ioo (-(3 / 2 * blowupTime c)) (3 / 2 * blowupTime c) :=
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hv_lt : universalV c (τ - blowupTime c / 2) < 0 := by
      simpa [universalV_zero hc] using (strictMonoOn_universalV hc) hs h0 (by linarith [hτ.2])
    dsimp only [κ']; rw [deriv_universalCurvature_eq hc hs]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hv_lt) (desingSpeed_pos hc _)
  have hanti : StrictAntiOn κ (Set.Icc 0 (blowupTime c / 2)) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := κ') (convex_Icc _ _)
      (hsol.2.2.2.1.mono fun τ hτ ↦ ⟨hτ.1, by linarith [hτ.2]⟩)
      (fun τ hτ ↦ (hsol.2.2.2.2.2.2.2 τ
        ⟨(interior_Icc.subset hτ).1, by linarith [(interior_Icc.subset hτ).2]⟩).1.hasDerivWithinAt)
      (fun τ hτ ↦ hphase1 τ
        ⟨(interior_Icc.subset hτ).1.le, (interior_Icc.subset hτ).2⟩)
  have hphase2 : ∀ τ ∈ Set.Ioo (blowupTime c / 2) (blowupTime c), 0 < κ' τ ∧ κ τ < 0 :=
    fun τ hτ ↦ by
      have hs : τ - blowupTime c / 2 ∈
          Set.Ioo (-(3 / 2 * blowupTime c)) (3 / 2 * blowupTime c) :=
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hv_pos : 0 < universalV c (τ - blowupTime c / 2) := by
        simpa [universalV_zero hc] using (strictMonoOn_universalV hc) h0 hs (by linarith [hτ.1])
      have hv_half : universalV c (blowupTime c / 2) = √(turnCurv c) :=
        universalV_half_blowupTime hc
      have hv_lt : universalV c (τ - blowupTime c / 2) < √(turnCurv c) := by
        rw [← hv_half]; exact (strictMonoOn_universalV hc) hs hh (by linarith [hτ.2])
      refine ⟨?_, ?_⟩
      · dsimp only [κ']; rw [deriv_universalCurvature_eq hc hs]
        exact mul_pos (mul_pos two_pos hv_pos) (desingSpeed_pos hc _)
      · have hsq : universalV c (τ - blowupTime c / 2) ^ 2 < turnCurv c := by
          simpa [Real.sq_sqrt (turnCurv_pos hc).le] using
            pow_lt_pow_left₀ hv_lt hv_pos.le (n := 2) (by norm_num)
        change -turnCurv c + universalV c (τ - blowupTime c / 2) ^ 2 < 0; linarith
  refine ⟨κ, κ', hsol, hanti, hphase1, by dsimp [κ]; rw [sub_self, universalCurvature_zero hc],
    by dsimp [κ']; rw [sub_self, deriv_universalCurvature_zero hc], hphase2,
    by dsimp [κ]; rw [show blowupTime c - blowupTime c / 2 = blowupTime c / 2 by ring,
      universalCurvature_half_blowupTime hc],
    by dsimp [κ']; rw [show blowupTime c - blowupTime c / 2 = blowupTime c / 2 by ring,
      deriv_universalCurvature_half_blowupTime hc],
    fun τ hτ ↦ universalCurvature_nonneg_of_ge hc ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      (by linarith [hτ.1]), ?_⟩
  simpa [κ, sub_eq_add_neg] using
    universalCurvature_shift_blowup (Tmax := 2 * blowupTime c) (shift := -(blowupTime c / 2))
      hc (by ring)

/-- **Uniqueness and sharp maximal interval at maxima (`μ = -c < 0`)**: every solution on `[0, T)`
with `κ'(0) = -c` satisfies `T ≤ 2 * blowupTime c`, agrees with the maximum solution on `[0, T)`,
and if `T = 2 * blowupTime c` blows up at `2 * blowupTime c`. -/
theorem curvatureODE_max_unique_and_maxTime {c : ℝ} (hc : 0 < c) {κ κ' : ℝ → ℝ} {T : ℝ}
    (h : SolvesCurvatureODEOn κ κ' T (-c)) :
    T ≤ 2 * blowupTime c ∧
      (∀ τ ∈ Set.Ico 0 T,
        κ τ = universalCurvature c (τ - blowupTime c / 2) ∧
          κ' τ = deriv (universalCurvature c) (τ - blowupTime c / 2)) ∧
      (T = 2 * blowupTime c → Tendsto κ (𝓝[<] (2 * blowupTime c)) atTop) := by
  have hτb : 0 < blowupTime c := blowupTime_pos hc
  simpa [sub_eq_add_neg] using universalCurvature_shift_unique hc (Tmax := 2 * blowupTime c)
    (shift := -(blowupTime c / 2)) (by linarith) (by linarith) (by ring)
    (universalCurvature_neg_half_blowupTime hc)
    (deriv_universalCurvature_neg_half_blowupTime hc) h

end Papers.arxiv_2204_13098
