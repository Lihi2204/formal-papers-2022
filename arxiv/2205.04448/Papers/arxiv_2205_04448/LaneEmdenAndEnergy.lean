/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Zhang, Yulong Xing, Eirik Endeve,
   "Energy conserving and well-balanced discontinuous Galerkin methods for the Euler-Poisson
   equations in spherical symmetry", arXiv:2205.04448 (staged 2022-05-09 snapshot;
   arxiv_metadata.json absent), https://arxiv.org/abs/2205.04448, DOI:
   https://doi.org/10.1093/mnras/stac1257. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2205_04448.ContinuousModel

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Lane–Emden Solutions, Continuous Energy Laws, and Benchmarks

This module formalizes §3.4.1, §2.3, §4.2(ii), and the §4.5 hybrid equation of state from Weijie
Zhang, Yulong Xing, and Eirik Endeve, *Energy conserving and well-balanced discontinuous Galerkin
methods for the Euler–Poisson equations in spherical symmetry*, `arXiv:2205.04448` (staged
2022-05-09 snapshot; `mnras_body.tex`), building on
`Papers.arxiv_2205_04448.ContinuousModel`:
1. **Analytical Lane–Emden solutions & first-order ODE system (§3.4.1)**: closed-form solutions
   `n = 0, 1, 5` and reduction of the Lane–Emden ODE to a first-order system.
2. **Continuous total energy conservation (§2.3)**: local conservation law and integral /
   time-derivative total energy conservation laws.
3. **Manufactured forced benchmark (§4.2(ii)) & hybrid core-collapse EoS (§4.5)**: verification
   of the forced radial Euler–Poisson solution and continuity/equivalence of the hybrid EoS.

## Main declarations

All declarations reside in the `Papers.arxiv_2205_04448` namespace:
* **Exact analytical Lane–Emden solutions and first-order system**: `laneEmdenTheta0`,
  `laneEmdenTheta1`, `laneEmdenTheta5`, `laneEmdenRHS`, `laneEmdenFirstOrderState`,
  `satisfiesLaneEmden_iff_deriv_laneEmdenRHS`.
* **Continuous local and integral total energy conservation**: `gravEnergyFlux`,
  `totalEnergyRadialFlux`, `local_total_energy_conservation`,
  `integral_total_energy_conservation`, `deriv_integral_total_energy_conservation`.
* **Manufactured forced Euler–Poisson benchmark and hybrid core-collapse EoS**:
  `manufacturedDensity`, `manufacturedVelocity`, `manufacturedPressure`, `manufacturedEnergy`,
  `manufacturedState`, `manufacturedPotential`, `manufacturedForcing`,
  `deriv_manufacturedPotential`, `deriv_manufacturedPotential_half`, `manufacturedPotential_half`,
  `satisfiesSphericalPoisson_manufactured`, `manufactured_forced_euler_poisson`,
  `manufactured_forced_euler_poisson_deriv`, `coreCollapsePolyPressure`,
  `coreCollapsePolyInternalEnergy`, `coreCollapseThermalPressure`, `coreCollapseCombinedPressure`,
  `coreCollapseExplicitPressure`, `continuousOn_coreCollapsePolyPressure`,
  `continuousOn_coreCollapsePolyInternalEnergy`, `coreCollapseCombinedPressure_eq_explicit`.

## Source correspondence

* Section 3.4.1 (`eq:lane_emden1`, `eq:lane_emden2`, `eq:lane_emden3`, `added1`, ll. 321–361):
  `laneEmdenTheta0`, `laneEmdenTheta1`, `laneEmdenTheta5`, `laneEmdenRHS`,
  `satisfiesLaneEmden_iff_deriv_laneEmdenRHS`.
* Section 2.3 (`eq:total-energy-continuous`, `eq:consrve_energy_flux`, `eq:total-energy`):
  `gravEnergyFlux`, `local_total_energy_conservation`, `integral_total_energy_conservation`,
  `deriv_integral_total_energy_conservation`.
* Section 4.2(ii) (`eq:change`) and Section 4.5 (hybrid core-collapse equation of state):
  `manufacturedDensity`, `manufacturedPotential`, `manufacturedForcing`,
  `manufactured_forced_euler_poisson`, `coreCollapsePolyPressure`,
  `coreCollapsePolyInternalEnergy`, `coreCollapseCombinedPressure_eq_explicit`.

## Formalization Notes

* In `eq:change` and the displayed forcing formula immediately below it (Section 4.2(ii)), the
  additional source vector is written `\boldsymbol{w}(r)` on the left-hand side although its
  explicit formula depends on both `(r, t)`; we formalize it as `manufacturedForcing (r t : ℝ)`.
* In Section 3.4.1 (just before `added1`), mixed derivative notation `\partial\theta/\mathrm{d}\xi`
  is written for the univariate derivative in `\xi`.
-/

@[expose] public section

namespace Papers.arxiv_2205_04448

open Filter MeasureTheory Set
open scoped Topology ContDiff Interval

/-! ### Private analytic helpers -/

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma deriv_zero_of_even {f : ℝ → ℝ} (heven : ∀ x : ℝ, f (-x) = f x)
    (hdf : DifferentiableAt ℝ f 0) : deriv f 0 = 0 := by
  have h1 : HasDerivAt f (deriv f 0) 0 := hdf.hasDerivAt
  have h1' : HasDerivAt f (deriv f 0) (-(0 : ℝ)) := by simpa using h1
  have h2 : HasDerivAt (fun x : ℝ ↦ f (-x)) (deriv f 0 * (-1)) 0 :=
    h1'.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).fun_neg
  have h3 : HasDerivAt f (-(deriv f 0)) 0 := by simpa [heven] using h2
  linarith [h1.unique h3]

private lemma continuousOn_ite_lt {f g : ℝ → ℝ} {a : ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hfg : f a = g a) :
    ContinuousOn (fun x ↦ if x < a then f x else g x) s := by
  intro x hx
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · refine (hf x hx).congr_of_eventuallyEq ?_ (by simp [hlt])
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with y (hy : y < a)
    simp [hy]
  · rw [ContinuousWithinAt]
    simp only [lt_irrefl, ↓reduceIte]
    have hft : Tendsto f (𝓝[s] x) (𝓝 (g x)) := hfg ▸ (hf x hx).tendsto
    have hgt' : Tendsto g (𝓝[s] x) (𝓝 (g x)) := (hg x hx).tendsto
    rw [tendsto_nhds] at hft hgt' ⊢
    intro U hU hga
    filter_upwards [hft U hU hga, hgt' U hU hga] with y hyf hyg
    by_cases hya : y < x <;> simpa [hya]
  · refine (hg x hx).congr_of_eventuallyEq ?_ (by simp [not_lt_of_gt hgt])
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)] with y (hy : a < y)
    simp [not_lt_of_gt hy]

private lemma contDiffAt_parametric_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ → ℝ} {g : E → ℝ} {x₀ : E} {m n : ℕ∞ω}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (x₀, g x₀))
    (hg : ContDiffAt ℝ m g x₀) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun x ↦ deriv (f x) (g x)) x₀ := by
  have h1 : ContDiffAt ℝ m (fun x ↦ fderiv ℝ (f x) (g x)) x₀ := ContDiffAt.fderiv hf hg hmn
  have h2 : ContDiff ℝ m (fun L : ℝ →L[ℝ] ℝ ↦ L 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff
  exact h2.contDiffAt.comp x₀ h1

private lemma deriv_deriv_comm_of_contDiffAt {f : ℝ → ℝ → ℝ} {r t : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (r, t)) :
    deriv (fun s ↦ deriv (fun τ ↦ f s τ) t) r =
      deriv (fun τ ↦ deriv (fun s ↦ f s τ) r) t := by
  let F : ℝ × ℝ → ℝ := Function.uncurry f
  have hf_ev : ∀ᶠ p in 𝓝 (r, t), ContDiffAt ℝ 2 F p := hf.eventually (by simp)
  have hcongr_s :
      (fun s ↦ deriv (fun τ ↦ f s τ) t) =ᶠ[𝓝 r] fun s ↦ fderiv ℝ F (s, t) (0, 1) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hf_ev] with s hs
    exact ((hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv
  have hcongr_t :
      (fun τ ↦ deriv (fun s ↦ f s τ) r) =ᶠ[𝓝 t] fun τ ↦ fderiv ℝ F (r, τ) (1, 0) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hf_ev] with τ hτ
    exact ((hτ.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r τ))).deriv
  have hDf : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (r, t)) (r, t) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h1 : HasDerivAt (fun s ↦ fderiv ℝ F (s, t) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (r, t) (1, 0) (0, 1)) r :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt r
      (hDf.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r t)))
  have h2 : HasDerivAt (fun τ ↦ fderiv ℝ F (r, τ) (1, 0))
      (fderiv ℝ (fderiv ℝ F) (r, t) (0, 1) (1, 0)) t :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
      (hDf.comp_hasDerivAt t ((hasDerivAt_const t r).prodMk (hasDerivAt_id t)))
  rw [hcongr_s.deriv_eq, hcongr_t.deriv_eq, h1.deriv, h2.deriv]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

/-! ### §3.4.1 Analytical Lane–Emden solutions (`n = 0, 1, 5`) and first-order ODE reduction -/

/-- Exact Lane–Emden solution $\theta_0(\xi) = 1 - \xi^2 / 6$ for $n = 0$. -/
noncomputable def laneEmdenTheta0 (ξ : ℝ) : ℝ := 1 - ξ ^ 2 / 6
lemma laneEmdenTheta0_def (ξ : ℝ) : laneEmdenTheta0 ξ = 1 - ξ ^ 2 / 6 := rfl
@[simp, grind =] lemma laneEmdenTheta0_zero : laneEmdenTheta0 0 = 1 := by simp [laneEmdenTheta0]

/-- Smoothness (`C^∞`) of $\theta_0(\xi) = 1 - \xi^2 / 6$ on $\mathbb{R}$. -/
theorem contDiff_laneEmdenTheta0 : ContDiff ℝ ∞ laneEmdenTheta0 := by
  rw [show laneEmdenTheta0 = fun ξ : ℝ ↦ 1 - ξ ^ 2 / 6 from rfl]; fun_prop

/-- Central initial conditions $\theta_0(0) = 1$ and $\theta_0'(0) = 0$. -/
theorem satisfiesLaneEmdenIC_laneEmdenTheta0 : SatisfiesLaneEmdenIC laneEmdenTheta0 :=
  ⟨laneEmdenTheta0_zero, deriv_zero_of_even (fun ξ ↦ by simp [laneEmdenTheta0])
    (contDiff_laneEmdenTheta0.differentiable (by simp) 0)⟩

/-- For all $\xi > 0$, $\theta_0(\xi) = 1 - \xi^2 / 6$ solves `SatisfiesLaneEmdenNat 0`. -/
theorem satisfiesLaneEmdenNat_laneEmdenTheta0 {ξ : ℝ} (hξ : 0 < ξ) :
    SatisfiesLaneEmdenNat 0 laneEmdenTheta0 ξ := by
  rw [satisfiesLaneEmdenNat_iff]
  have hfun : (fun s : ℝ ↦ s ^ 2 * deriv laneEmdenTheta0 s) = fun s ↦ -(s ^ 3 / 3) :=
    funext fun s ↦ by
      have hd1 : HasDerivAt laneEmdenTheta0 (0 - (2 : ℝ) * s ^ (2 - 1) / 6) s :=
        (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 s).div_const 6)
      rw [hd1.deriv]; ring
  have hd2 : HasDerivAt (fun s : ℝ ↦ -(s ^ 3 / 3)) (-((3 : ℝ) * ξ ^ (3 - 1) / 3)) ξ :=
    (((hasDerivAt_pow 3 ξ).div_const 3).fun_neg)
  rw [hfun, hd2.deriv]
  have hξ0 : ξ ≠ 0 := hξ.ne'; field_simp

/-- Real-exponent Lane–Emden ODE for $\theta_0$ at index $n = 0$. -/
theorem satisfiesLaneEmden_laneEmdenTheta0 {ξ : ℝ} (hξ : 0 < ξ) :
    SatisfiesLaneEmden 0 laneEmdenTheta0 ξ := by
  simpa using (satisfiesLaneEmden_natCast_iff 0 laneEmdenTheta0 ξ).mpr
    (satisfiesLaneEmdenNat_laneEmdenTheta0 hξ)

/-- Strict positivity of $\theta_0(\xi) = 1 - \xi^2 / 6$ on $[0, \sqrt{6})$. -/
theorem laneEmdenTheta0_pos {ξ : ℝ} (hξ : ξ ∈ Ico 0 (Real.sqrt 6)) :
    0 < laneEmdenTheta0 ξ := by
  have hsq : ξ ^ 2 < (Real.sqrt 6) ^ 2 := pow_lt_pow_left₀ hξ.2 hξ.1 (by norm_num)
  rw [Real.sq_sqrt (by positivity), laneEmdenTheta0_def] at *; linarith

/-- Exact analytical Lane–Emden solution $\theta_1(\xi) = \mathrm{sinc}(\xi)$ for $n = 1$. -/
noncomputable def laneEmdenTheta1 (ξ : ℝ) : ℝ := Real.sinc ξ
lemma laneEmdenTheta1_def (ξ : ℝ) : laneEmdenTheta1 ξ = Real.sinc ξ := rfl
@[simp, grind =] lemma laneEmdenTheta1_zero : laneEmdenTheta1 0 = 1 := by simp [laneEmdenTheta1]

/-- Away from the origin, $\theta_1(\xi) = \sin(\xi) / \xi$. -/
theorem laneEmdenTheta1_of_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) :
    laneEmdenTheta1 ξ = Real.sin ξ / ξ := Real.sinc_of_ne_zero hξ

/-- Global smoothness (`C^∞`) of $\theta_1 = \mathrm{sinc}$ across $\xi = 0$. -/
theorem contDiff_laneEmdenTheta1 : ContDiff ℝ ∞ laneEmdenTheta1 := by
  have han : AnalyticOnNhd ℝ laneEmdenTheta1 univ := by
    rw [show laneEmdenTheta1 = Real.sinc from rfl, Real.sinc_eq_dslope]
    exact Real.analyticOnNhd_sin.dslope 0
  exact han.contDiff

/-- Central initial conditions $\theta_1(0) = 1$ and $\theta_1'(0) = 0$. -/
theorem satisfiesLaneEmdenIC_laneEmdenTheta1 : SatisfiesLaneEmdenIC laneEmdenTheta1 :=
  ⟨laneEmdenTheta1_zero, deriv_zero_of_even (fun ξ ↦ by simp [laneEmdenTheta1])
    (contDiff_laneEmdenTheta1.differentiable (by simp) 0)⟩

/-- For all $\xi > 0$, $\theta_1(\xi) = \mathrm{sinc}(\xi)$ solves the Lane–Emden ODE ($n = 1$). -/
theorem satisfiesLaneEmdenNat_laneEmdenTheta1 {ξ : ℝ} (hξ : 0 < ξ) :
    SatisfiesLaneEmdenNat 1 laneEmdenTheta1 ξ := by
  rw [satisfiesLaneEmdenNat_iff]
  have hcongr1 : (fun s : ℝ ↦ s ^ 2 * deriv laneEmdenTheta1 s) =ᶠ[𝓝 ξ]
      fun s ↦ s * Real.cos s - Real.sin s := by
    filter_upwards [Ioi_mem_nhds hξ] with s (hs : 0 < s)
    have heq_s : laneEmdenTheta1 =ᶠ[𝓝 s] fun q ↦ Real.sin q / q := by
      filter_upwards [Ioi_mem_nhds hs] with q (hq : 0 < q)
      exact laneEmdenTheta1_of_ne_zero hq.ne'
    have hq1 : HasDerivAt (fun q ↦ Real.sin q / q)
        ((Real.cos s * s - Real.sin s * 1) / s ^ 2) s :=
      (Real.hasDerivAt_sin s).fun_div (hasDerivAt_id s) hs.ne'
    rw [heq_s.deriv_eq, hq1.deriv]
    have hs0 : s ≠ 0 := hs.ne'; field_simp
  have hd2 : HasDerivAt (fun s ↦ s * Real.cos s - Real.sin s)
      (1 * Real.cos ξ + ξ * (-Real.sin ξ) - Real.cos ξ) ξ :=
    ((hasDerivAt_id ξ).fun_mul (Real.hasDerivAt_cos ξ)).fun_sub (Real.hasDerivAt_sin ξ)
  rw [hcongr1.deriv_eq, hd2.deriv, pow_one, laneEmdenTheta1_of_ne_zero hξ.ne']
  have hξ0 : ξ ≠ 0 := hξ.ne'; field_simp; ring

/-- Real-exponent Lane–Emden ODE for $\theta_1$ at index $n = 1$. -/
theorem satisfiesLaneEmden_laneEmdenTheta1 {ξ : ℝ} (hξ : 0 < ξ) :
    SatisfiesLaneEmden 1 laneEmdenTheta1 ξ := by
  simpa using (satisfiesLaneEmden_natCast_iff 1 laneEmdenTheta1 ξ).mpr
    (satisfiesLaneEmdenNat_laneEmdenTheta1 hξ)

/-- Strict positivity of $\theta_1(\xi) = \mathrm{sinc}(\xi)$ on $[0, \pi)$. -/
theorem laneEmdenTheta1_pos {ξ : ℝ} (hξ : ξ ∈ Ico 0 Real.pi) : 0 < laneEmdenTheta1 ξ :=
  Real.sinc_pos (by rw [abs_of_nonneg hξ.1]; exact hξ.2)

/-- Exact Schuster–Emden solution $\theta_5(\xi) = 1 / \sqrt{1 + \xi^2 / 3}$ for $n = 5$. -/
noncomputable def laneEmdenTheta5 (ξ : ℝ) : ℝ := 1 / Real.sqrt (1 + ξ ^ 2 / 3)
lemma laneEmdenTheta5_def (ξ : ℝ) : laneEmdenTheta5 ξ = 1 / Real.sqrt (1 + ξ ^ 2 / 3) := rfl
@[simp, grind =] lemma laneEmdenTheta5_zero : laneEmdenTheta5 0 = 1 := by simp [laneEmdenTheta5]

/-- Strict positivity of $\theta_5(\xi) = 1 / \sqrt{1 + \xi^2 / 3}$ for all $\xi \in \mathbb{R}$. -/
theorem laneEmdenTheta5_pos (ξ : ℝ) : 0 < laneEmdenTheta5 ξ :=
  div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity))

/-- Global smoothness (`C^∞`) of $\theta_5(\xi) = 1 / \sqrt{1 + \xi^2 / 3}$ on $\mathbb{R}$. -/
theorem contDiff_laneEmdenTheta5 : ContDiff ℝ ∞ laneEmdenTheta5 := by
  rw [show laneEmdenTheta5 = fun ξ : ℝ ↦ 1 / Real.sqrt (1 + ξ ^ 2 / 3) from rfl]
  exact contDiff_const.div (ContDiff.sqrt (by fun_prop) fun _ ↦ by positivity)
    fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Central initial conditions $\theta_5(0) = 1$ and $\theta_5'(0) = 0$. -/
theorem satisfiesLaneEmdenIC_laneEmdenTheta5 : SatisfiesLaneEmdenIC laneEmdenTheta5 :=
  ⟨laneEmdenTheta5_zero, deriv_zero_of_even (fun ξ ↦ by simp [laneEmdenTheta5])
    (contDiff_laneEmdenTheta5.differentiable (by simp) 0)⟩

/-- For all $\xi > 0$, $\theta_5(\xi) = 1 / \sqrt{1 + \xi^2 / 3}$ solves the $n = 5$ ODE. -/
theorem satisfiesLaneEmdenNat_laneEmdenTheta5 {ξ : ℝ} (hξ : 0 < ξ) :
    SatisfiesLaneEmdenNat 5 laneEmdenTheta5 ξ := by
  rw [satisfiesLaneEmdenNat_iff]
  let u : ℝ → ℝ := fun s ↦ 1 + s ^ 2 / 3
  have hu_pos : ∀ s : ℝ, 0 < u s := fun s ↦ by dsimp [u]; positivity
  have hsqrt_pos : ∀ s : ℝ, 0 < Real.sqrt (u s) := fun s ↦ Real.sqrt_pos.mpr (hu_pos s)
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (2 * s / 3) s := fun s ↦ by
    convert ((hasDerivAt_pow 2 s).div_const 3).const_add (1 : ℝ) using 1; ring
  have hsqrt_deriv : ∀ s : ℝ,
      HasDerivAt (fun q ↦ Real.sqrt (u q)) ((2 * s / 3) / (2 * Real.sqrt (u s))) s :=
    fun s ↦ (hu_deriv s).sqrt (hu_pos s).ne'
  have hθ5_deriv : ∀ s : ℝ, deriv laneEmdenTheta5 s = -s / (3 * u s * Real.sqrt (u s)) := fun s ↦ by
    rw [show laneEmdenTheta5 = fun q ↦ (Real.sqrt (u q))⁻¹ from
      funext fun q ↦ by simp [laneEmdenTheta5_def, u, one_div],
      ((hsqrt_deriv s).fun_inv (hsqrt_pos s).ne').deriv, Real.sq_sqrt (hu_pos s).le]
    have h1 : Real.sqrt (u s) ≠ 0 := (hsqrt_pos s).ne'
    have h2 : u s ≠ 0 := (hu_pos s).ne'; field_simp
  let D : ℝ → ℝ := fun s ↦ 3 * u s * Real.sqrt (u s)
  have hflux : (fun s : ℝ ↦ s ^ 2 * deriv laneEmdenTheta5 s) = fun s ↦ -s ^ 3 / D s := by
    ext s; rw [hθ5_deriv s]; dsimp [D]; ring
  have hD_ne : D ξ ≠ 0 := by dsimp [D]; positivity
  have hnum_deriv : HasDerivAt (fun s : ℝ ↦ -s ^ 3) (-(3 * ξ ^ 2)) ξ := by
    convert (hasDerivAt_pow 3 ξ).fun_neg using 1
  rw [hflux, (hnum_deriv.fun_div (((hu_deriv ξ).const_mul 3).fun_mul (hsqrt_deriv ξ)) hD_ne).deriv,
    laneEmdenTheta5_def]
  have hsq_ξ : (Real.sqrt (u ξ)) ^ 2 = u ξ := Real.sq_sqrt (hu_pos ξ).le
  have hpow5 : (Real.sqrt (u ξ)) ^ 5 = (u ξ) ^ 2 * Real.sqrt (u ξ) := by
    rw [show (Real.sqrt (u ξ)) ^ 5 = ((Real.sqrt (u ξ)) ^ 2) ^ 2 * Real.sqrt (u ξ) by ring, hsq_ξ]
  have h3u : 3 * u ξ - ξ ^ 2 = 3 := by dsimp [u]; ring
  have hξ_ne : ξ ≠ 0 := hξ.ne'; have huξ_ne : u ξ ≠ 0 := (hu_pos ξ).ne'
  have hsqrtξ_ne : Real.sqrt (u ξ) ≠ 0 := (hsqrt_pos ξ).ne'
  rw [show 1 + ξ ^ 2 / 3 = u ξ from rfl, div_pow, one_pow, hpow5]
  have hD_sq : (3 * u ξ * Real.sqrt (u ξ)) ^ 2 = 9 * (u ξ) ^ 3 := by
    rw [show (3 * u ξ * Real.sqrt (u ξ)) ^ 2 = 9 * (u ξ) ^ 2 * (Real.sqrt (u ξ)) ^ 2 by ring,
      hsq_ξ]; ring
  have hcomb : 3 * (2 * ξ / 3) * Real.sqrt (u ξ) +
      3 * u ξ * ((2 * ξ / 3) / (2 * Real.sqrt (u ξ))) = 3 * ξ * u ξ / Real.sqrt (u ξ) := by
    field_simp; rw [hsq_ξ]; ring
  rw [hD_sq, hcomb, show -(3 * ξ ^ 2) * (3 * u ξ * Real.sqrt (u ξ)) -
      -ξ ^ 3 * (3 * ξ * u ξ / Real.sqrt (u ξ)) = -9 * ξ ^ 2 * u ξ / Real.sqrt (u ξ) by
    field_simp; rw [hsq_ξ]; linear_combination -3 * ξ ^ 2 * u ξ * h3u]
  field_simp

/-- Real-exponent Lane–Emden ODE for $\theta_5$ at index $n = 5$. -/
theorem satisfiesLaneEmden_laneEmdenTheta5 {ξ : ℝ} (hξ : 0 < ξ) :
    SatisfiesLaneEmden 5 laneEmdenTheta5 ξ :=
  (satisfiesLaneEmden_natCast_iff 5 laneEmdenTheta5 ξ).mpr
    (satisfiesLaneEmdenNat_laneEmdenTheta5 hξ)

/-- Right-hand side $\boldsymbol{F}(\xi, \boldsymbol{y})$ of the first-order Lane–Emden ODE system
$\boldsymbol{y}' = (-\varphi / \xi^2, \theta^n \xi^2)^T$, extended to $0$ at $\xi = 0$. -/
noncomputable def laneEmdenRHS (n : ℝ) (ξ : ℝ) (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if ξ = 0 then 0 else ![-(y 1) / ξ ^ 2, (y 0) ^ n * ξ ^ 2]
lemma laneEmdenRHS_def (n : ℝ) (ξ : ℝ) (y : Fin 2 → ℝ) :
    laneEmdenRHS n ξ y = if ξ = 0 then 0 else ![-(y 1) / ξ ^ 2, (y 0) ^ n * ξ ^ 2] := rfl
@[simp, grind =] lemma laneEmdenRHS_zero (n : ℝ) (y : Fin 2 → ℝ) : laneEmdenRHS n 0 y = 0 := by
  simp [laneEmdenRHS]
lemma laneEmdenRHS_of_ne_zero (n : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (y : Fin 2 → ℝ) :
    laneEmdenRHS n ξ y = ![-(y 1) / ξ ^ 2, (y 0) ^ n * ξ ^ 2] := by simp [laneEmdenRHS, hξ]

/-- State map $\boldsymbol{y}(\xi) = (\theta(\xi), -\xi^2 \theta'(\xi))^T$ reducing the
second-order Lane–Emden equation to a first-order system. -/
noncomputable def laneEmdenFirstOrderState (θ : ℝ → ℝ) (ξ : ℝ) : Fin 2 → ℝ :=
  ![θ ξ, -ξ ^ 2 * deriv θ ξ]
lemma laneEmdenFirstOrderState_def (θ : ℝ → ℝ) (ξ : ℝ) :
    laneEmdenFirstOrderState θ ξ = ![θ ξ, -ξ ^ 2 * deriv θ ξ] := rfl
@[simp, grind =] lemma laneEmdenFirstOrderState_apply_zero (θ : ℝ → ℝ) (ξ : ℝ) :
    laneEmdenFirstOrderState θ ξ 0 = θ ξ := rfl
@[simp, grind =] lemma laneEmdenFirstOrderState_apply_one (θ : ℝ → ℝ) (ξ : ℝ) :
    laneEmdenFirstOrderState θ ξ 1 = -ξ ^ 2 * deriv θ ξ := rfl

/-- Equivalence between `SatisfiesLaneEmden` at $\xi > 0$ and $\boldsymbol{y}' = \boldsymbol{F}$. -/
theorem satisfiesLaneEmden_iff_deriv_laneEmdenRHS {n : ℝ} {θ : ℝ → ℝ} {ξ : ℝ} (hξ : 0 < ξ)
    (hθ : DifferentiableAt ℝ θ ξ) (hφ : DifferentiableAt ℝ (fun s ↦ s ^ 2 * deriv θ s) ξ) :
    SatisfiesLaneEmden n θ ξ ↔ deriv (laneEmdenFirstOrderState θ) ξ =
        laneEmdenRHS n ξ (laneEmdenFirstOrderState θ ξ) := by
  have hy1 : HasDerivAt (fun s ↦ laneEmdenFirstOrderState θ s 1)
      (-deriv (fun s ↦ s ^ 2 * deriv θ s) ξ) ξ := by
    simpa [laneEmdenFirstOrderState] using hφ.hasDerivAt.fun_neg
  have hy : HasDerivAt (laneEmdenFirstOrderState θ)
      ![deriv θ ξ, -deriv (fun s ↦ s ^ 2 * deriv θ s) ξ] ξ := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa using hθ.hasDerivAt
    · simpa using hy1
  have hξ_ne : ξ ≠ 0 := hξ.ne'
  rw [hy.deriv, laneEmdenRHS_of_ne_zero n hξ_ne, satisfiesLaneEmden_iff]
  constructor
  · intro hle; ext i; fin_cases i
    · change deriv θ ξ = -(-ξ ^ 2 * deriv θ ξ) / ξ ^ 2; field_simp
    · change -deriv (fun s ↦ s ^ 2 * deriv θ s) ξ = (θ ξ) ^ n * ξ ^ 2
      rw [show deriv (fun s ↦ s ^ 2 * deriv θ s) ξ =
        ξ ^ 2 * ((1 / ξ ^ 2) * deriv (fun s ↦ s ^ 2 * deriv θ s) ξ) by field_simp, hle]; ring
  · intro hvec
    have h1 : -deriv (fun s ↦ s ^ 2 * deriv θ s) ξ = (θ ξ) ^ n * ξ ^ 2 := congr_fun hvec 1
    rw [show deriv (fun s ↦ s ^ 2 * deriv θ s) ξ = -(θ ξ) ^ n * ξ ^ 2 by linarith]; field_simp

/-! ### §2.3 Continuous local and integral total energy conservation -/

/-- Gravitational energy flux
$F_g = \frac{1}{8\pi G}(\Phi\,\partial_t\partial_r \Phi - \partial_t \Phi\,\partial_r \Phi)
+ \rho u \Phi$ appearing in the spherical total energy conservation law. -/
noncomputable def gravEnergyFlux (G ρ u Φ dΦdt dΦdr d2Φdrdt : ℝ) : ℝ :=
  (1 / (8 * Real.pi * G)) * (Φ * d2Φdrdt - dΦdt * dΦdr) + ρ * u * Φ
lemma gravEnergyFlux_def (G ρ u Φ dΦdt dΦdr d2Φdrdt : ℝ) :
    gravEnergyFlux G ρ u Φ dΦdt dΦdr d2Φdrdt =
      (1 / (8 * Real.pi * G)) * (Φ * d2Φdrdt - dΦdt * dΦdr) + ρ * u * Φ := rfl
@[simp, grind =] lemma gravEnergyFlux_zero_potential (G ρ u : ℝ) :
    gravEnergyFlux G ρ u 0 0 0 0 = 0 := by simp [gravEnergyFlux]

/-- Spherical-shell total energy radial flux $r^2((E + p)u + F_g)$ at $(r, t)$. -/
noncomputable def totalEnergyRadialFlux (G : ℝ) (ρ u p E Φ : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  r ^ 2 * ((E r t + p r t) * u r t + gravEnergyFlux G (ρ r t) (u r t) (Φ r t)
    (deriv (fun τ ↦ Φ r τ) t) (deriv (fun q ↦ Φ q t) r)
    (deriv (fun τ ↦ deriv (fun q ↦ Φ q τ) r) t))
lemma totalEnergyRadialFlux_def (G : ℝ) (ρ u p E Φ : ℝ → ℝ → ℝ) (r t : ℝ) :
    totalEnergyRadialFlux G ρ u p E Φ r t =
      r ^ 2 * ((E r t + p r t) * u r t + gravEnergyFlux G (ρ r t) (u r t) (Φ r t)
        (deriv (fun τ ↦ Φ r τ) t) (deriv (fun q ↦ Φ q t) r)
        (deriv (fun τ ↦ deriv (fun q ↦ Φ q τ) r) t)) := rfl
@[simp, grind =] lemma totalEnergyRadialFlux_zero_radius (G : ℝ) (ρ u p E Φ : ℝ → ℝ → ℝ) (t : ℝ) :
    totalEnergyRadialFlux G ρ u p E Φ 0 t = 0 := by simp [totalEnergyRadialFlux]

private lemma deriv_rSq_dPhi_t_of_poisson {G : ℝ} {ρ Φ : ℝ → ℝ → ℝ} {r t : ℝ}
    (hdΦdr : ContDiffAt ℝ 2 (Function.uncurry (fun s τ ↦ deriv (fun q ↦ Φ q τ) s)) (r, t))
    (hpois : ∀ᶠ τ in 𝓝 t, SatisfiesSphericalPoisson G (fun s ↦ ρ s τ) (fun s ↦ Φ s τ) r) :
    (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * deriv (fun τ ↦ deriv (fun q ↦ Φ q τ) s) t) r =
      4 * Real.pi * G * deriv (fun τ ↦ ρ r τ) t := by
  have hg : ContDiffAt ℝ 2
      (Function.uncurry (fun s τ ↦ s ^ 2 * deriv (fun q ↦ Φ q τ) s)) (r, t) :=
    (contDiff_fst.pow 2).contDiffAt.mul hdΦdr
  have hcomm := deriv_deriv_comm_of_contDiffAt hg
  have hswap : (fun s ↦ s ^ 2 * deriv (fun τ ↦ deriv (fun q ↦ Φ q τ) s) t) =
      fun s ↦ deriv (fun τ ↦ s ^ 2 * deriv (fun q ↦ Φ q τ) s) t :=
    funext fun s ↦ (deriv_const_mul_field (s ^ 2)).symm
  have hcongr : (fun τ ↦ (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * deriv (fun q ↦ Φ q τ) s) r) =ᶠ[𝓝 t]
      fun τ ↦ 4 * Real.pi * G * ρ r τ := by
    filter_upwards [hpois] with τ hτ; simpa [satisfiesSphericalPoisson_iff] using hτ
  rw [hswap, hcomm, ← deriv_const_mul_field (1 / r ^ 2), hcongr.deriv_eq, deriv_const_mul_field]

/-- Pointwise total energy conservation law
$\partial_t(E + \frac{1}{2}\rho\Phi) + r^{-2}\partial_r(r^2((E + p)u + F_g)) = 0$ at $(r, t)$
with $r > 0$ and $G \neq 0$, for $C^1$ fields $(\rho, u, p, E)$ and $C^3$ potential $\Phi$ near
$(r, t)$ satisfying the mass and energy equations at $(r, t)$ and the spherical Poisson equation
on a time neighborhood of $t$. -/
theorem local_total_energy_conservation {G : ℝ} {ρ u p E Φ : ℝ → ℝ → ℝ} {r t : ℝ}
    (hr : 0 < r) (hG : G ≠ 0)
    (hρ : ContDiffAt ℝ 1 (Function.uncurry ρ) (r, t))
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) (r, t))
    (hp : ContDiffAt ℝ 1 (Function.uncurry p) (r, t))
    (hE : ContDiffAt ℝ 1 (Function.uncurry E) (r, t))
    (hΦ : ContDiffAt ℝ 3 (Function.uncurry Φ) (r, t))
    (hmass : SatisfiesMassPDE ρ u r t) (henergy : SatisfiesEnergyPDE ρ u p E Φ r t)
    (hpois : ∀ᶠ τ in 𝓝 t, SatisfiesSphericalPoisson G (fun s ↦ ρ s τ) (fun s ↦ Φ s τ) r) :
    deriv (fun τ ↦ E r τ + (1 / 2 : ℝ) * ρ r τ * Φ r τ) t +
      (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * ((E s t + p s t) * u s t +
        gravEnergyFlux G (ρ s t) (u s t) (Φ s t)
          (deriv (fun τ ↦ Φ s τ) t) (deriv (fun q ↦ Φ q t) s)
          (deriv (fun τ ↦ deriv (fun q ↦ Φ q τ) s) t))) r = 0 := by
  have hr_ne : r ≠ 0 := hr.ne'
  have diff_t : ∀ {f : ℝ → ℝ → ℝ}, ContDiffAt ℝ 1 (Function.uncurry f) (r, t) →
      DifferentiableAt ℝ (fun τ ↦ f r τ) t := fun {f} hf ↦
    DifferentiableAt.comp (g := Function.uncurry f) t (hf.differentiableAt one_ne_zero)
      ((differentiableAt_const r).prodMk (differentiableAt_id (𝕜 := ℝ)))
  have diff_r : ∀ {f : ℝ → ℝ → ℝ}, ContDiffAt ℝ 1 (Function.uncurry f) (r, t) →
      DifferentiableAt ℝ (fun s ↦ f s t) r := fun {f} hf ↦
    DifferentiableAt.comp (g := Function.uncurry f) r (hf.differentiableAt one_ne_zero)
      ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const t))
  have hΦ1 : ContDiffAt ℝ 1 (Function.uncurry Φ) (r, t) := hΦ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)
  have hEt := diff_t hE; have hρt := diff_t hρ; have hΦt := diff_t hΦ1
  have hρr := diff_r hρ; have hur := diff_r hu; have hpr := diff_r hp
  have hEr := diff_r hE; have hΦr := diff_r hΦ1
  have hdΦdt_r : DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ Φ s τ) t) r :=
    (contDiffAt_parametric_deriv (m := 1) hΦ contDiffAt_const
      (by norm_num)).differentiableAt one_ne_zero
  have hdΦdr_uncurry : ContDiffAt ℝ 2
      (Function.uncurry (fun s τ ↦ deriv (fun q ↦ Φ q τ) s)) (r, t) :=
    contDiffAt_parametric_deriv (f := fun (p : ℝ × ℝ) q ↦ Φ q p.2) (g := Prod.fst)
      (hΦ.comp ((r, t), r) (by fun_prop :
        ContDiff ℝ 3 fun x : (ℝ × ℝ) × ℝ ↦ (x.2, x.1.2)).contDiffAt) contDiffAt_fst (by norm_num)
  have hdΦdr_r := diff_r (hdΦdr_uncurry.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
  have hd2Φ_r : DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ deriv (fun q ↦ Φ q τ) s) t) r :=
    (contDiffAt_parametric_deriv (m := 1) hdΦdr_uncurry contDiffAt_const
      (by norm_num)).differentiableAt one_ne_zero
  have htime : deriv (fun τ ↦ E r τ + (1 / 2 : ℝ) * ρ r τ * Φ r τ) t =
      deriv (fun τ ↦ E r τ) t +
        (1 / 2 : ℝ) * (deriv (fun τ ↦ ρ r τ) t * Φ r t + ρ r t * deriv (fun τ ↦ Φ r τ) t) := by
    rw [show (fun τ ↦ E r τ + (1 / 2 : ℝ) * ρ r τ * Φ r τ) =
      fun τ ↦ E r τ + (1 / 2 : ℝ) * (ρ r τ * Φ r τ) from funext fun _ ↦ by ring,
      (hEt.hasDerivAt.fun_add
        ((hρt.hasDerivAt.fun_mul hΦt.hasDerivAt).const_mul (1 / 2 : ℝ))).deriv]
  let dΦdt : ℝ → ℝ := fun s ↦ deriv (fun τ ↦ Φ s τ) t
  let dΦdr : ℝ → ℝ := fun s ↦ deriv (fun q ↦ Φ q t) s
  let d2Φ : ℝ → ℝ := fun s ↦ deriv (fun τ ↦ deriv (fun q ↦ Φ q τ) s) t
  have hsq : DifferentiableAt ℝ (fun s : ℝ ↦ s ^ 2) r := (differentiableAt_id (𝕜 := ℝ)).pow 2
  have hA : DifferentiableAt ℝ (fun s ↦ s ^ 2 * (E s t + p s t) * u s t) r :=
    (hsq.mul (hEr.add hpr)).mul hur
  have hB0 : DifferentiableAt ℝ (fun s ↦ s ^ 2 * ρ s t * u s t) r := (hsq.mul hρr).mul hur
  have hC0 : DifferentiableAt ℝ (fun s ↦ s ^ 2 * d2Φ s) r := hsq.mul hd2Φ_r
  have hD0 : DifferentiableAt ℝ (fun s ↦ s ^ 2 * dΦdr s) r := hsq.mul hdΦdr_r
  have htot := hA.hasDerivAt.fun_add ((((hΦr.hasDerivAt.fun_mul hC0.hasDerivAt).fun_sub
    (hdΦdt_r.hasDerivAt.fun_mul hD0.hasDerivAt)).const_mul (1 / (8 * Real.pi * G))).fun_add
    (hB0.hasDerivAt.fun_mul hΦr.hasDerivAt))
  have hfun_eq : (fun s ↦ s ^ 2 * ((E s t + p s t) * u s t +
        gravEnergyFlux G (ρ s t) (u s t) (Φ s t) (dΦdt s) (dΦdr s) (d2Φ s))) =
      fun s ↦ s ^ 2 * (E s t + p s t) * u s t +
        ((1 / (8 * Real.pi * G)) * (Φ s t * (s ^ 2 * d2Φ s) - dΦdt s * (s ^ 2 * dΦdr s)) +
          (s ^ 2 * ρ s t * u s t) * Φ s t) := by ext s; simp only [gravEnergyFlux_def]; ring
  rw [hfun_eq, htot.deriv, htime]
  rw [satisfiesMassPDE_iff] at hmass; rw [satisfiesEnergyPDE_iff] at henergy
  have hpois_t := hpois.self_of_nhds; rw [satisfiesSphericalPoisson_iff] at hpois_t
  have hdiv : ∀ x y : ℝ, (1 / r ^ 2) * x = y → x = r ^ 2 * y := fun x y h ↦ by
    rw [← h]; field_simp
  have hm' := hdiv _ _ (eq_neg_of_add_eq_zero_right hmass)
  have he' : deriv (fun s ↦ s ^ 2 * (E s t + p s t) * u s t) r =
      r ^ 2 * (-ρ r t * u r t * dΦdr r - deriv (fun τ ↦ E r τ) t) :=
    hdiv _ _ (by dsimp [dΦdr]; linarith)
  have hp' := hdiv _ _ hpois_t
  have hdp' := hdiv _ _ (deriv_rSq_dPhi_t_of_poisson hdΦdr_uncurry hpois)
  have hmix' : deriv dΦdt r = d2Φ r :=
    deriv_deriv_comm_of_contDiffAt (hΦ.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [hm', he', hp', hdp', hmix']; dsimp [dΦdt, dΦdr, d2Φ]; field_simp; ring

/-- Integral total energy conservation over $[0, R]$ ($R \ge 0$): when the pointwise total energy
conservation PDE holds on $(0, R)$ and the outer total energy flux vanishes at $r = R$, the
integrated rate $\int_0^R \partial_t(E + \frac{1}{2}\rho\Phi)\,r^2\,\mathrm{d}r$ vanishes. -/
theorem integral_total_energy_conservation {G : ℝ} {ρ u p E Φ : ℝ → ℝ → ℝ} {R t : ℝ}
    (hR : 0 ≤ R)
    (hEt_int : IntervalIntegrable
      (fun r ↦ deriv (fun τ ↦ E r τ + (1 / 2 : ℝ) * ρ r τ * Φ r τ) t * r ^ 2) volume 0 R)
    (hF_cont : ContinuousOn (fun s ↦ totalEnergyRadialFlux G ρ u p E Φ s t) (Icc 0 R))
    (hF_diff : ∀ r ∈ Ioo 0 R,
      DifferentiableAt ℝ (fun s ↦ totalEnergyRadialFlux G ρ u p E Φ s t) r)
    (hloc : ∀ r ∈ Ioo 0 R,
      deriv (fun τ ↦ E r τ + (1 / 2 : ℝ) * ρ r τ * Φ r τ) t +
        (1 / r ^ 2) * deriv (fun s ↦ totalEnergyRadialFlux G ρ u p E Φ s t) r = 0)
    (hbc : totalEnergyRadialFlux G ρ u p E Φ R t = 0) :
    ∫ r in (0 : ℝ)..R, deriv (fun τ ↦ E r τ + (1 / 2 : ℝ) * ρ r τ * Φ r τ) t * r ^ 2 = 0 := by
  let F : ℝ → ℝ := fun s ↦ totalEnergyRadialFlux G ρ u p E Φ s t
  let g : ℝ → ℝ := fun r ↦ deriv (fun τ ↦ E r τ + (1 / 2 : ℝ) * ρ r τ * Φ r τ) t * r ^ 2
  have hderiv : ∀ r ∈ Ioo 0 R, HasDerivAt F (-g r) r := fun r hr ↦ by
    have hr0 : r ≠ 0 := hr.1.ne'
    have hdf : deriv F r = -g r := by
      calc deriv F r = r ^ 2 * ((1 / r ^ 2) * deriv F r) := by field_simp
        _ = -g r := by rw [eq_neg_of_add_eq_zero_right (hloc r hr)]; dsimp [g]; ring
    rw [← hdf]; exact (hF_diff r hr).hasDerivAt
  have hftc : ∫ r in (0 : ℝ)..R, (-g r) = F R - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hF_cont hderiv hEt_int.neg
  have hFR : F R = 0 := hbc
  have hF0 : F 0 = 0 := totalEnergyRadialFlux_zero_radius G ρ u p E Φ t
  rw [intervalIntegral.integral_neg, hFR, hF0, sub_zero, neg_eq_zero] at hftc
  exact hftc

/-- Time-derivative form of total energy conservation
$\frac{\mathrm{d}}{\mathrm{d}t}\int_0^R (E + \frac{1}{2}\rho\Phi)\,r^2\,\mathrm{d}r = 0$ when the
total energy density is $C^1$ on $W \times [0, R]$ for an open neighborhood $W$ of $t$. -/
theorem deriv_integral_total_energy_conservation {G : ℝ} {ρ u p E Φ : ℝ → ℝ → ℝ}
    {R t : ℝ} {W : Set ℝ} (hR : 0 ≤ R) (hW_open : IsOpen W) (htW : t ∈ W)
    (hreg : ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ E q.2 q.1 + (1 / 2 : ℝ) * ρ q.2 q.1 * Φ q.2 q.1) (W ×ˢ Icc 0 R))
    (hF_cont : ContinuousOn (fun s ↦ totalEnergyRadialFlux G ρ u p E Φ s t) (Icc 0 R))
    (hF_diff : ∀ r ∈ Ioo 0 R,
      DifferentiableAt ℝ (fun s ↦ totalEnergyRadialFlux G ρ u p E Φ s t) r)
    (hloc : ∀ r ∈ Ioo 0 R,
      deriv (fun τ ↦ E r τ + (1 / 2 : ℝ) * ρ r τ * Φ r τ) t +
        (1 / r ^ 2) * deriv (fun s ↦ totalEnergyRadialFlux G ρ u p E Φ s t) r = 0)
    (hbc : totalEnergyRadialFlux G ρ u p E Φ R t = 0) :
    deriv (fun τ ↦ ∫ r in (0 : ℝ)..R, (E r τ + (1 / 2 : ℝ) * ρ r τ * Φ r τ) * r ^ 2) t = 0 := by
  let H : ℝ → ℝ → ℝ := fun τ r ↦ (E r τ + (1 / 2 : ℝ) * ρ r τ * Φ r τ) * r ^ 2
  have huIcc : [[(0 : ℝ), R]] = Icc 0 R := uIcc_of_le hR
  have hH_reg : ContDiffOn ℝ 1 H.uncurry (W ×ˢ Icc 0 R) :=
    hreg.mul (contDiff_snd.pow 2).contDiffOn
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (hW_open.mem_nhds htW) (huIcc ▸ hH_reg)
  rw [hfd.hasDerivAt.deriv]
  have hcont_fd : ContinuousOn (fun r ↦ fderiv ℝ (fun τ ↦ H τ r) t) (Icc 0 R) :=
    (hH_reg.fderiv_left hW_open (n := 0)).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) fun r hr ↦ ⟨htW, hr⟩
  have hint_fd : IntervalIntegrable (fun r ↦ fderiv ℝ (fun τ ↦ H τ r) t) volume 0 R :=
    hcont_fd.intervalIntegrable_of_Icc hR
  have hcomm := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hint_fd
  change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (∫ r in (0 : ℝ)..R, fderiv ℝ (fun τ ↦ H τ r) t) = 0
  rw [← hcomm]
  have heq_integrand :
      (fun r ↦ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ (fun τ ↦ H τ r) t)) =
        fun r ↦ deriv (fun τ ↦ E r τ + (1 / 2 : ℝ) * ρ r τ * Φ r τ) t * r ^ 2 :=
    funext fun r ↦ deriv_mul_const_field (r ^ 2)
  have hint_real : IntervalIntegrable
      (fun r ↦ deriv (fun τ ↦ E r τ + (1 / 2 : ℝ) * ρ r τ * Φ r τ) t * r ^ 2) volume 0 R := by
    rw [← heq_integrand]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn
      hcont_fd).intervalIntegrable_of_Icc hR
  rw [heq_integrand]
  exact integral_total_energy_conservation hR hint_real hF_cont hF_diff hloc hbc

/-! ### §4.2(ii) Manufactured forced Euler–Poisson benchmark away from equilibrium -/

/-- Manufactured exact density $\rho(r, t) = \exp(t - r) / r^2$. -/
noncomputable def manufacturedDensity (r t : ℝ) : ℝ := Real.exp (t - r) / r ^ 2
lemma manufacturedDensity_def (r t : ℝ) :
    manufacturedDensity r t = Real.exp (t - r) / r ^ 2 := rfl

/-- Manufactured exact fluid velocity $u(r, t) = 1$. -/
def manufacturedVelocity (_ _ : ℝ) : ℝ := 1
lemma manufacturedVelocity_def (r t : ℝ) : manufacturedVelocity r t = 1 := rfl
@[simp, grind =] lemma manufacturedVelocity_apply (r t : ℝ) : manufacturedVelocity r t = 1 := rfl

/-- Manufactured exact pressure $p(r, t) = 1 / r^2$. -/
noncomputable def manufacturedPressure (r _ : ℝ) : ℝ := 1 / r ^ 2
lemma manufacturedPressure_def (r t : ℝ) : manufacturedPressure r t = 1 / r ^ 2 := rfl

/-- Manufactured energy density $E = p + \frac{1}{2}\rho$ ($\gamma = 2, u = 1$). -/
noncomputable def manufacturedEnergy (r t : ℝ) : ℝ :=
  manufacturedPressure r t + (1 / 2 : ℝ) * manufacturedDensity r t
lemma manufacturedEnergy_def (r t : ℝ) :
    manufacturedEnergy r t = manufacturedPressure r t + (1 / 2 : ℝ) * manufacturedDensity r t := rfl

/-- Conservative state vector $\boldsymbol{u}(r, t)$ of the manufactured test ($\gamma = 2$). -/
noncomputable def manufacturedState (r t : ℝ) : Fin 3 → ℝ :=
  eulerState (manufacturedDensity r t) (manufacturedDensity r t * manufacturedVelocity r t)
    (manufacturedEnergy r t)
lemma manufacturedState_def (r t : ℝ) :
    manufacturedState r t = eulerState (manufacturedDensity r t)
      (manufacturedDensity r t * manufacturedVelocity r t) (manufacturedEnergy r t) := rfl

/-- Exact gravitational potential $\Phi(r, t) = \int_{0.5}^r (-\exp(t - s) / s^2)\,\mathrm{d}s$. -/
noncomputable def manufacturedPotential (r t : ℝ) : ℝ :=
  ∫ s in (0.5 : ℝ)..r, -Real.exp (t - s) / s ^ 2
lemma manufacturedPotential_def (r t : ℝ) :
    manufacturedPotential r t = ∫ s in (0.5 : ℝ)..r, -Real.exp (t - s) / s ^ 2 := rfl

/-- Additional forcing source vector
$\boldsymbol{w}(r, t) = (0, -(\exp(2(t - r)) + 2r)/r^4, -\exp(2(t - r))/r^4)^T$. -/
noncomputable def manufacturedForcing (r t : ℝ) : Fin 3 → ℝ :=
  ![0, -(Real.exp (2 * (t - r)) + 2 * r) / r ^ 4, -Real.exp (2 * (t - r)) / r ^ 4]
lemma manufacturedForcing_def (r t : ℝ) :
    manufacturedForcing r t =
      ![0, -(Real.exp (2 * (t - r)) + 2 * r) / r ^ 4, -Real.exp (2 * (t - r)) / r ^ 4] := rfl

/-- Boundary condition $\Phi(0.5, t) = 0$ at $r = 0.5$. -/
@[simp, grind =] theorem manufacturedPotential_half (t : ℝ) : manufacturedPotential 0.5 t = 0 := by
  simp [manufacturedPotential]

/-- Radial derivative $\partial_r \Phi(r, t) = -\exp(t - r) / r^2$ for all $r > 0$. -/
theorem deriv_manufacturedPotential {r : ℝ} (hr : 0 < r) (t : ℝ) :
    deriv (fun s ↦ manufacturedPotential s t) r = -Real.exp (t - r) / r ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ -Real.exp (t - s) / s ^ 2
  have hg_contOn : ContinuousOn g (Ioi 0) :=
    ((Real.continuous_exp.comp (continuous_const.sub continuous_id)).neg.continuousOn).div
      (continuousOn_id.pow 2) fun s (hs : 0 < s) ↦ pow_ne_zero 2 hs.ne'
  have hsub : [[(0.5 : ℝ), r]] ⊆ Ioi 0 := fun s hs ↦ by
    rw [mem_uIcc] at hs
    rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> change 0 < s <;> linarith [hr]
  exact intervalIntegral.deriv_integral_right ((hg_contOn.mono hsub).intervalIntegrable)
    (hg_contOn.stronglyMeasurableAtFilter isOpen_Ioi r hr)
    (hg_contOn.continuousAt (Ioi_mem_nhds hr))

/-- Boundary derivative condition $\partial_r \Phi(0.5, t) = -4\exp(t - 0.5)$ at $r = 0.5$. -/
theorem deriv_manufacturedPotential_half (t : ℝ) :
    deriv (fun s ↦ manufacturedPotential s t) 0.5 = -4 * Real.exp (t - 0.5) := by
  rw [deriv_manufacturedPotential (by norm_num : (0 : ℝ) < 0.5) t]; ring

/-- For all $r > 0$ and $t \in \mathbb{R}$, `(manufacturedDensity, manufacturedPotential)` solves
the spherical Poisson equation with $G = 1 / (4\pi)$. -/
theorem satisfiesSphericalPoisson_manufactured {r : ℝ} (hr : 0 < r) (t : ℝ) :
    SatisfiesSphericalPoisson (1 / (4 * Real.pi))
      (fun s ↦ manufacturedDensity s t) (fun s ↦ manufacturedPotential s t) r := by
  rw [satisfiesSphericalPoisson_iff, manufacturedDensity_def]
  have hcongr : (fun s : ℝ ↦ s ^ 2 * deriv (fun q ↦ manufacturedPotential q t) s) =ᶠ[𝓝 r]
      fun s ↦ -Real.exp (t - s) := by
    filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
    rw [deriv_manufacturedPotential hs t]; have hs0 : s ≠ 0 := hs.ne'; field_simp
  have hsub : HasDerivAt (fun s : ℝ ↦ t - s) (-1) r := by
    simpa using (hasDerivAt_const r t).fun_sub (hasDerivAt_id r)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (t - s)) (Real.exp (t - r) * (-1)) r :=
    (Real.hasDerivAt_exp (t - r)).comp r hsub
  rw [hcongr.deriv_eq, hexp.fun_neg.deriv]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Componentwise forced spherical Euler–Poisson identity for the manufactured solution on
$r > 0$, $t \in \mathbb{R}$ with $\gamma = 2$ and $G = 1 / (4\pi)$. -/
theorem manufactured_forced_euler_poisson {r : ℝ} (hr : 0 < r) (t : ℝ) (i : Fin 3) :
    deriv (fun τ ↦ manufacturedState r τ i) t +
        (1 / r ^ 2) * deriv (fun s ↦ s ^ 2 * eulerFlux 2 (manufacturedState s t) i) r =
      eulerSource 2 (manufacturedState r t) r
          (deriv (fun s ↦ manufacturedPotential s t) r) i +
        manufacturedForcing r t i := by
  have hr0 : r ≠ 0 := hr.ne'
  have hE_form : ∀ s, manufacturedEnergy s t = manufacturedPressure s t / (2 - 1) +
      (1 / 2 : ℝ) * manufacturedDensity s t * (manufacturedVelocity s t) ^ 2 := fun s ↦ by
    simp only [manufacturedEnergy_def, manufacturedVelocity_apply]; ring
  have hflux_eq : ∀ {s : ℝ}, 0 < s → eulerFlux 2 (manufacturedState s t) =
      ![Real.exp (t - s) / s ^ 2, (Real.exp (t - s) + 1) / s ^ 2,
        (2 + (1 / 2 : ℝ) * Real.exp (t - s)) / s ^ 2] := fun {s} hs ↦ by
    have hs0 : s ≠ 0 := hs.ne'
    have hρs : manufacturedDensity s t ≠ 0 := div_ne_zero (Real.exp_pos _).ne' (pow_ne_zero 2 hs0)
    rw [manufacturedState_def, hE_form s, eulerFlux_eulerState hρs (by norm_num)]
    ext j; fin_cases j
    · change manufacturedDensity s t * manufacturedVelocity s t = Real.exp (t - s) / s ^ 2
      simp [manufacturedDensity_def]
    · change manufacturedDensity s t * (manufacturedVelocity s t) ^ 2 +
          manufacturedPressure s t = (Real.exp (t - s) + 1) / s ^ 2
      rw [manufacturedDensity_def, manufacturedVelocity_apply, manufacturedPressure_def]
      field_simp
    · change (manufacturedPressure s t / (2 - 1) +
          1 / 2 * manufacturedDensity s t * (manufacturedVelocity s t) ^ 2 +
          manufacturedPressure s t) * manufacturedVelocity s t =
          (2 + 1 / 2 * Real.exp (t - s)) / s ^ 2
      rw [manufacturedDensity_def, manufacturedVelocity_apply, manufacturedPressure_def]
      field_simp; ring
  have hpr : statePressure 2 (manufacturedState r t) = 1 / r ^ 2 := by
    have hρr : manufacturedDensity r t ≠ 0 := div_ne_zero (Real.exp_pos _).ne' (pow_ne_zero 2 hr0)
    rw [manufacturedState_def, hE_form r]
    exact (eulerState_primitive (u := manufacturedVelocity r t)
      (p := manufacturedPressure r t) hρr (by norm_num)).2.2.2.2.1
  have hexp_t : HasDerivAt (fun τ : ℝ ↦ Real.exp (τ - r)) (Real.exp (t - r) * 1) t := by
    simpa only [Function.comp_def, id_eq] using
      (Real.hasDerivAt_exp (t - r)).comp t ((hasDerivAt_id t).sub_const r)
  have hexp_r : HasDerivAt (fun s : ℝ ↦ Real.exp (t - s)) (Real.exp (t - r) * (-1)) r := by
    have hsub : HasDerivAt (fun s : ℝ ↦ t - s) (-1) r := by
      simpa using (hasDerivAt_const r t).fun_sub (hasDerivAt_id r)
    exact (Real.hasDerivAt_exp (t - r)).comp r hsub
  rw [deriv_manufacturedPotential hr t]
  revert i; rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩
  · have ht0 : HasDerivAt (fun τ ↦ manufacturedState r τ 0) (Real.exp (t - r) * 1 / r ^ 2) t :=
      hexp_t.div_const (r ^ 2)
    have hcongr0 : (fun s ↦ s ^ 2 * eulerFlux 2 (manufacturedState s t) 0) =ᶠ[𝓝 r]
        fun s ↦ Real.exp (t - s) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      rw [hflux_eq hs, Matrix.cons_val_zero]; have hs0 : s ≠ 0 := hs.ne'; field_simp
    rw [ht0.deriv, hcongr0.deriv_eq, hexp_r.deriv]
    change Real.exp (t - r) * 1 / r ^ 2 + 1 / r ^ 2 * (Real.exp (t - r) * -1) = 0 + 0; ring
  · have ht1 : HasDerivAt (fun τ ↦ manufacturedState r τ 1) (Real.exp (t - r) * 1 / r ^ 2) t := by
      simpa [manufacturedState_def, manufacturedDensity_def] using hexp_t.div_const (r ^ 2)
    have hcongr1 : (fun s ↦ s ^ 2 * eulerFlux 2 (manufacturedState s t) 1) =ᶠ[𝓝 r]
        fun s ↦ Real.exp (t - s) + 1 := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      rw [hflux_eq hs, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hs0 : s ≠ 0 := hs.ne'; field_simp
    rw [ht1.deriv, hcongr1.deriv_eq, (hexp_r.add_const 1).deriv]
    change Real.exp (t - r) * 1 / r ^ 2 + 1 / r ^ 2 * (Real.exp (t - r) * -1) =
      (2 * statePressure 2 (manufacturedState r t) / r -
          manufacturedDensity r t * (-Real.exp (t - r) / r ^ 2)) +
        -(Real.exp (2 * (t - r)) + 2 * r) / r ^ 4
    rw [hpr, manufacturedDensity_def, show 2 * (t - r) = (t - r) + (t - r) by ring, Real.exp_add]
    field_simp; ring
  · have ht2 : HasDerivAt (fun τ ↦ manufacturedState r τ 2)
        ((1 / 2 : ℝ) * (Real.exp (t - r) * 1 / r ^ 2)) t := by
      simpa [manufacturedState_def, manufacturedEnergy_def, manufacturedPressure_def,
        manufacturedDensity_def] using
        ((hexp_t.div_const (r ^ 2)).const_mul (1 / 2 : ℝ)).const_add (1 / r ^ 2)
    have hcongr2 : (fun s ↦ s ^ 2 * eulerFlux 2 (manufacturedState s t) 2) =ᶠ[𝓝 r]
        fun s ↦ 2 + (1 / 2 : ℝ) * Real.exp (t - s) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      rw [hflux_eq hs]; have hs0 : s ≠ 0 := hs.ne'
      change s ^ 2 * ((2 + 1 / 2 * Real.exp (t - s)) / s ^ 2) = _; field_simp
    rw [ht2.deriv, hcongr2.deriv_eq, ((hexp_r.const_mul (1 / 2 : ℝ)).const_add 2).deriv]
    change 1 / 2 * (Real.exp (t - r) * 1 / r ^ 2) +
        1 / r ^ 2 * (1 / 2 * (Real.exp (t - r) * -1)) =
      -(manufacturedDensity r t * manufacturedVelocity r t) * (-Real.exp (t - r) / r ^ 2) +
        -Real.exp (2 * (t - r)) / r ^ 4
    rw [manufacturedDensity_def, manufacturedVelocity_apply,
      show 2 * (t - r) = (t - r) + (t - r) by ring, Real.exp_add]
    field_simp; ring

/-- Vector `Fin 3 → ℝ` derivative form of the forced Euler–Poisson identity for the manufactured
solution on all $r > 0$ and $t \in \mathbb{R}$. -/
theorem manufactured_forced_euler_poisson_deriv {r : ℝ} (hr : 0 < r) (t : ℝ) :
    deriv (fun τ ↦ manufacturedState r τ) t +
        (1 / r ^ 2) • deriv (fun s ↦ s ^ 2 • eulerFlux 2 (manufacturedState s t)) r =
      eulerSource 2 (manufacturedState r t) r
          (deriv (fun s ↦ manufacturedPotential s t) r) +
        manufacturedForcing r t := by
  have hsq : DifferentiableAt ℝ (fun s : ℝ ↦ s ^ 2) r := (differentiableAt_id (𝕜 := ℝ)).pow 2
  have hUt : DifferentiableAt ℝ (fun τ ↦ manufacturedState r τ) t := by
    rw [differentiableAt_pi]; intro i; fin_cases i
    · change DifferentiableAt ℝ (fun τ ↦ Real.exp (τ - r) / r ^ 2) t; fun_prop
    · change DifferentiableAt ℝ (fun τ ↦ Real.exp (τ - r) / r ^ 2 * 1) t; fun_prop
    · change DifferentiableAt ℝ (fun τ ↦ 1 / r ^ 2 + (1 / 2 : ℝ) * (Real.exp (τ - r) / r ^ 2)) t
      fun_prop
  have hFr : DifferentiableAt ℝ (fun s ↦ s ^ 2 • eulerFlux 2 (manufacturedState s t)) r := by
    have h0 : DifferentiableAt ℝ (fun s ↦ manufacturedState s t 0) r :=
      (((Real.differentiable_exp.comp ((differentiable_const t).sub differentiable_id)) r).div
        hsq (pow_ne_zero 2 hr.ne') : DifferentiableAt ℝ (fun s ↦ Real.exp (t - s) / s ^ 2) r)
    have h1 : DifferentiableAt ℝ (fun s ↦ manufacturedState s t 1) r := by
      simpa [manufacturedState_def, manufacturedVelocity_apply] using h0
    have h2 : DifferentiableAt ℝ (fun s ↦ manufacturedState s t 2) r :=
      (((differentiableAt_const (1 : ℝ)).div hsq (pow_ne_zero 2 hr.ne')).add
        (h0.const_mul (1 / 2 : ℝ)) :
        DifferentiableAt ℝ (fun s ↦ 1 / s ^ 2 + (1 / 2 : ℝ) * manufacturedState s t 0) r)
    have hU0_ne : manufacturedState r t 0 ≠ 0 :=
      div_ne_zero (Real.exp_pos _).ne' (pow_ne_zero 2 hr.ne')
    have hpres : DifferentiableAt ℝ (fun s ↦ statePressure 2 (manufacturedState s t)) r :=
      ((h2.sub ((h1.pow 2).div (h0.const_mul 2)
        (mul_ne_zero two_ne_zero hU0_ne))).const_mul (2 - 1 : ℝ))
    rw [differentiableAt_pi]; intro i; fin_cases i
    · exact hsq.mul h1
    · exact hsq.mul (((h1.pow 2).div h0 hU0_ne).add hpres)
    · exact hsq.mul ((h2.add hpres).mul (h1.div h0 hU0_ne))
  ext i
  have hti := ((hasDerivAt_pi.mp hUt.hasDerivAt) i).deriv.symm
  have hri := ((hasDerivAt_pi.mp hFr.hasDerivAt) i).deriv.symm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hti, hri]
  exact manufactured_forced_euler_poisson hr t i

/-! ### §4.5 Core-collapse supernova hybrid polytropic + thermal equation of state -/

/-- Piecewise polytropic pressure $p_{\mathrm{p}}(\rho)$ stiffening across $\rho_{\mathrm{nuc}}$. -/
noncomputable def coreCollapsePolyPressure (κ γ₁ γ₂ ρ_nuc ρ : ℝ) : ℝ :=
  if ρ < ρ_nuc then κ * ρ ^ γ₁
  else ((γ₂ - 1) * ((κ / (γ₂ - 1)) * ρ_nuc ^ (γ₁ - γ₂))) * ρ ^ γ₂
lemma coreCollapsePolyPressure_def (κ γ₁ γ₂ ρ_nuc ρ : ℝ) :
    coreCollapsePolyPressure κ γ₁ γ₂ ρ_nuc ρ =
      if ρ < ρ_nuc then κ * ρ ^ γ₁
      else ((γ₂ - 1) * ((κ / (γ₂ - 1)) * ρ_nuc ^ (γ₁ - γ₂))) * ρ ^ γ₂ := rfl

/-- Piecewise polytropic internal energy density $(\rho e)_{\mathrm{p}}(\rho)$ across
$\rho_{\mathrm{nuc}}$. -/
noncomputable def coreCollapsePolyInternalEnergy (κ γ₁ γ₂ ρ_nuc ρ : ℝ) : ℝ :=
  if ρ < ρ_nuc then (κ / (γ₁ - 1)) * ρ ^ γ₁
  else (κ / (γ₂ - 1)) * ρ_nuc ^ (γ₁ - γ₂) * ρ ^ γ₂ +
    ((γ₂ - γ₁) / (γ₂ - 1)) * (κ / (γ₁ - 1)) * ρ_nuc ^ (γ₁ - 1) * ρ
lemma coreCollapsePolyInternalEnergy_def (κ γ₁ γ₂ ρ_nuc ρ : ℝ) :
    coreCollapsePolyInternalEnergy κ γ₁ γ₂ ρ_nuc ρ =
      if ρ < ρ_nuc then (κ / (γ₁ - 1)) * ρ ^ γ₁
      else (κ / (γ₂ - 1)) * ρ_nuc ^ (γ₁ - γ₂) * ρ ^ γ₂ +
        ((γ₂ - γ₁) / (γ₂ - 1)) * (κ / (γ₁ - 1)) * ρ_nuc ^ (γ₁ - 1) * ρ := rfl

/-- Thermal pressure component
$p_{\mathrm{th}} = (\gamma_{\mathrm{th}} - 1)(\rho e - (\rho e)_{\mathrm{p}})$. -/
noncomputable def coreCollapseThermalPressure (κ γ₁ γ₂ γ_th ρ_nuc ρ e : ℝ) : ℝ :=
  (γ_th - 1) * (ρ * e - coreCollapsePolyInternalEnergy κ γ₁ γ₂ ρ_nuc ρ)
lemma coreCollapseThermalPressure_def (κ γ₁ γ₂ γ_th ρ_nuc ρ e : ℝ) :
    coreCollapseThermalPressure κ γ₁ γ₂ γ_th ρ_nuc ρ e =
      (γ_th - 1) * (ρ * e - coreCollapsePolyInternalEnergy κ γ₁ γ₂ ρ_nuc ρ) := rfl

/-- Combined hybrid core-collapse pressure $p = p_{\mathrm{p}}(\rho) + p_{\mathrm{th}}(\rho, e)$. -/
noncomputable def coreCollapseCombinedPressure (κ γ₁ γ₂ γ_th ρ_nuc ρ e : ℝ) : ℝ :=
  coreCollapsePolyPressure κ γ₁ γ₂ ρ_nuc ρ + coreCollapseThermalPressure κ γ₁ γ₂ γ_th ρ_nuc ρ e
lemma coreCollapseCombinedPressure_def (κ γ₁ γ₂ γ_th ρ_nuc ρ e : ℝ) :
    coreCollapseCombinedPressure κ γ₁ γ₂ γ_th ρ_nuc ρ e =
      coreCollapsePolyPressure κ γ₁ γ₂ ρ_nuc ρ +
        coreCollapseThermalPressure κ γ₁ γ₂ γ_th ρ_nuc ρ e := rfl

/-- Explicit piecewise formula for the complete hybrid core-collapse pressure $p(\rho, e)$. -/
noncomputable def coreCollapseExplicitPressure (κ γ₁ γ₂ γ_th ρ_nuc ρ e : ℝ) : ℝ :=
  if ρ < ρ_nuc then (γ_th - 1) * ρ * e + ((γ₁ - γ_th) / (γ₁ - 1)) * κ * ρ ^ γ₁
  else (γ_th - 1) * ρ * e + ((γ₂ - γ_th) / (γ₂ - 1)) * κ * ρ_nuc ^ (γ₁ - γ₂) * ρ ^ γ₂ -
    ((γ_th - 1) * (γ₂ - γ₁) / ((γ₂ - 1) * (γ₁ - 1))) * κ * ρ_nuc ^ (γ₁ - 1) * ρ
lemma coreCollapseExplicitPressure_def (κ γ₁ γ₂ γ_th ρ_nuc ρ e : ℝ) :
    coreCollapseExplicitPressure κ γ₁ γ₂ γ_th ρ_nuc ρ e =
      if ρ < ρ_nuc then (γ_th - 1) * ρ * e + ((γ₁ - γ_th) / (γ₁ - 1)) * κ * ρ ^ γ₁
      else (γ_th - 1) * ρ * e + ((γ₂ - γ_th) / (γ₂ - 1)) * κ * ρ_nuc ^ (γ₁ - γ₂) * ρ ^ γ₂ -
        ((γ_th - 1) * (γ₂ - γ₁) / ((γ₂ - 1) * (γ₁ - 1))) * κ * ρ_nuc ^ (γ₁ - 1) * ρ := rfl

/-- Continuity of the piecewise polytropic pressure $p_{\mathrm{p}}(\rho)$ across
$\rho_{\mathrm{nuc}}$ on $(0, \infty)$ for $\gamma_2 > 1$ and $\rho_{\mathrm{nuc}} > 0$. -/
theorem continuousOn_coreCollapsePolyPressure (κ γ₁ : ℝ) {γ₂ ρ_nuc : ℝ}
    (hγ₂ : 1 < γ₂) (hρ_nuc : 0 < ρ_nuc) :
    ContinuousOn (coreCollapsePolyPressure κ γ₁ γ₂ ρ_nuc) (Ioi 0) := by
  refine continuousOn_ite_lt
    (continuousOn_const.mul (continuousOn_id.rpow_const fun x (hx : 0 < x) ↦ Or.inl hx.ne'))
    (continuousOn_const.mul (continuousOn_id.rpow_const fun x (hx : 0 < x) ↦ Or.inl hx.ne')) ?_
  have hγ₂' : γ₂ - 1 ≠ 0 := by linarith
  rw [← show ρ_nuc ^ (γ₁ - γ₂) * ρ_nuc ^ γ₂ = ρ_nuc ^ γ₁ by
    rw [← Real.rpow_add hρ_nuc]; congr 1; ring]; field_simp

/-- Continuity of $(\rho e)_{\mathrm{p}}(\rho)$ across $\rho_{\mathrm{nuc}}$ on $(0, \infty)$ for
$\gamma_1 > 1$, $\gamma_2 > 1$, and $\rho_{\mathrm{nuc}} > 0$. -/
theorem continuousOn_coreCollapsePolyInternalEnergy (κ : ℝ) {γ₁ γ₂ ρ_nuc : ℝ}
    (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hρ_nuc : 0 < ρ_nuc) :
    ContinuousOn (coreCollapsePolyInternalEnergy κ γ₁ γ₂ ρ_nuc) (Ioi 0) := by
  refine continuousOn_ite_lt
    (continuousOn_const.mul (continuousOn_id.rpow_const fun x (hx : 0 < x) ↦ Or.inl hx.ne'))
    ((continuousOn_const.mul (continuousOn_id.rpow_const fun x (hx : 0 < x) ↦ Or.inl hx.ne')).add
      (continuousOn_const.mul continuousOn_id)) ?_
  have hγ₁' : γ₁ - 1 ≠ 0 := by linarith
  have hγ₂' : γ₂ - 1 ≠ 0 := by linarith
  have hrpow1 : ρ_nuc ^ (γ₁ - γ₂) * ρ_nuc ^ γ₂ = ρ_nuc ^ γ₁ := by
    rw [← Real.rpow_add hρ_nuc]; congr 1; ring
  have hrpow2 : ρ_nuc ^ (γ₁ - 1) * ρ_nuc = ρ_nuc ^ γ₁ := by
    have h := Real.rpow_add hρ_nuc (γ₁ - 1) 1
    rw [Real.rpow_one] at h; simpa [sub_add_cancel] using h.symm
  calc (κ / (γ₁ - 1)) * ρ_nuc ^ γ₁
      = (κ / (γ₂ - 1)) * (ρ_nuc ^ (γ₁ - γ₂) * ρ_nuc ^ γ₂) +
          ((γ₂ - γ₁) / (γ₂ - 1)) * (κ / (γ₁ - 1)) * (ρ_nuc ^ (γ₁ - 1) * ρ_nuc) := by
          rw [hrpow1, hrpow2]; field_simp; ring
    _ = _ := by ring

/-- Exact equivalence between the decomposed pressure $p_{\mathrm{p}} + p_{\mathrm{th}}$ and the
explicit piecewise core-collapse EoS formula whenever $\gamma_1 \neq 1$ and $\gamma_2 \neq 1$. -/
theorem coreCollapseCombinedPressure_eq_explicit (κ : ℝ) {γ₁ γ₂ : ℝ} (γ_th ρ_nuc ρ e : ℝ)
    (hγ₁ : γ₁ ≠ 1) (hγ₂ : γ₂ ≠ 1) :
    coreCollapseCombinedPressure κ γ₁ γ₂ γ_th ρ_nuc ρ e =
      coreCollapseExplicitPressure κ γ₁ γ₂ γ_th ρ_nuc ρ e := by
  have hγ₁' : γ₁ - 1 ≠ 0 := sub_ne_zero.mpr hγ₁; have hγ₂' : γ₂ - 1 ≠ 0 := sub_ne_zero.mpr hγ₂
  rw [coreCollapseCombinedPressure_def, coreCollapsePolyPressure_def,
    coreCollapseThermalPressure_def, coreCollapsePolyInternalEnergy_def,
    coreCollapseExplicitPressure_def]
  by_cases hlt : ρ < ρ_nuc <;> simp only [hlt, ↓reduceIte] <;> field_simp <;> ring


end Papers.arxiv_2205_04448
