module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John. D. Gibbon, Kolluru Venkata Kiran,
   Nadia Bihari Padhan, Rahul Pandit, "An analytical and computational study of the
   incompressible Toner-Tu Equations", arXiv:2206.00414v2, https://arxiv.org/abs/2206.00414,
   DOI: https://doi.org/10.1016/j.physd.2022.133594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2206_00414.Defs
public import Papers.arxiv_2206_00414.ExactSolutions
public import Papers.arxiv_2206_00414.Scaling

import PaperLib.Analysis.Sobolev.PeriodicLogConvexity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Kinetic Energy Balance, Logistic Differential Inequality, and Basin Dynamics

This module formalizes the pointwise-in-time energy and enstrophy identities and differential
inequalities of Section 4 of `arXiv:2206.00414v2`:

1. Homogeneous unit-box Sobolev energies `H_n(u)` and two- and three-dimensional solenoidal
   enstrophy–vorticity identities (`H_1 = \int_{V_d} |\omega|^2 \, dx`).
2. Exact kinetic energy balance and Leray-type kinetic energy inequality.
3. Unit-box `L^4` Cauchy–Schwarz lower bound `H_0(u)^2 \le \int_{V_d} |u|^4 \, dx` and closed
   logistic inequality `\frac{1}{2} \dot{H}_0 \le \alpha_0 H_0 - \mathrm{Re}_\beta H_0^2`.
4. Initial-data basin dynamics: strict decay `\dot{H}_0 < 0` and Bernoulli–logistic upper bound
   when `H_0(0) > \mathcal{A}_0`, forward invariance of `\{H_0 \le \mathcal{A}_0\}`, unconditional
   asymptotic bound `\limsup_{t \to \infty} H_0(t) \le \mathcal{A}_0`, and concrete periodic ITT
   solutions witnessing both `\dot{H}_0(0) > 0` and `\dot{H}_0(0) < 0` in the sub-activity regime
   `0 < H_0(0) < \mathcal{A}_0`.

## Main declarations

* `Papers.arxiv_2206_00414.sobolevH`,
  `Papers.arxiv_2206_00414.sobolevH_one_two_eq`,
  `Papers.arxiv_2206_00414.sobolevH_one_three_eq`.
* `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.hasDerivAt_sobolevH_zero`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.sobolevH_zero_energy_identity`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.leray_energy_inequality`.
* `Papers.arxiv_2206_00414.sobolevH_zero_sq_le_integral_norm_pow_four`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.logistic_energy_deriv_inequality`.
* `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.deriv_sobolevH_zero_neg_of_gt_activityParam`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.sobolevH_zero_le_bernoulli_bound`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.sobolevH_zero_le_activityParam_of_le`,
  `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.limsup_sobolevH_zero_le`.
* `Papers.arxiv_2206_00414.uniformBernoulliVelocity_initial_energy_lt_and_deriv_pos`,
  `Papers.arxiv_2206_00414.decayingHelicalVelocity_initial_energy_lt_and_deriv_neg`.

## Source correspondence

* `arxiv-2.tex` (`arXiv:2206.00414v2`):
  * `\label{sec:energy}`, `\label{ee2b}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00414

open Filter InnerProductSpace MeasureTheory PeriodicBox Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Pointwise Real

/-! ### 1. Homogeneous Periodic Sobolev Energies and Enstrophy Identities -/

/-- Homogeneous `L^2(V_d)` Sobolev energy `H_n(u) = \int_{V_d} |\nabla^n u|^2 \, dx` on the unit
periodic box `V_d = [0, 1]^d`. -/
@[expose]
def sobolevH {d : ℕ} (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  unitSobolevEnergy n u

theorem sobolevH_def {d : ℕ} (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    sobolevH n u = unitSobolevEnergy n u := by rfl

@[simp, grind =]
theorem sobolevH_apply {d : ℕ} (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    sobolevH n u = unitSobolevEnergy n u := by rfl

/-- Nonnegativity of `sobolevH n u`. -/
theorem sobolevH_nonneg {d : ℕ} (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ sobolevH n u :=
  unitSobolevEnergy_nonneg n u

theorem sobolevH_zero {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    sobolevH 0 u = ∫ x in unitPeriodicBox d, ‖u x‖ ^ 2 := by
  rw [sobolevH_apply, unitSobolevEnergy_zero]

/-- Two-dimensional solenoidal enstrophy identity `H_1(u) = \int_{V_2} \omega^2 \, dx`. -/
theorem sobolevH_one_two_eq
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ 2 u)
    (hdiv : ∀ x, TauCeti.PDE.pointwiseDiv u x = 0) :
    sobolevH 1 u = ∫ x in unitPeriodicBox 2, planarVorticity u x ^ 2 := by
  rw [sobolevH_apply, ← periodicSobolevEnergy_one,
    periodicSobolevEnergy_one_two_eq zero_lt_one hu_per hu_cd hdiv, periodicBox_one]

/-- Three-dimensional solenoidal enstrophy identity `H_1(u) = \int_{V_3} |\omega|^2 \, dx`. -/
theorem sobolevH_one_three_eq
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu_per : IsSpatiallyPeriodic 1 u) (hu_cd : ContDiff ℝ 2 u)
    (hdiv : ∀ x, TauCeti.PDE.pointwiseDiv u x = 0) :
    sobolevH 1 u = ∫ x in unitPeriodicBox 3, ‖vorticity3D u x‖ ^ 2 := by
  rw [sobolevH_apply, ← periodicSobolevEnergy_one,
    periodicSobolevEnergy_one_three_eq zero_lt_one hu_per hu_cd hdiv, periodicBox_one]

/-! ### 2. Exact Kinetic Energy Balance and Leray Energy Inequality -/

/-- Exact time derivative of kinetic energy `H_0(u(t))` along a smooth periodic dimensionless ITT
solution on open `U`. -/
theorem IsPeriodicITTSolutionOn.hasDerivAt_sobolevH_zero {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun τ ↦ sobolevH 0 (u τ))
      (2 * (P.α₀ * sobolevH 0 (u t) - P.Re_ν⁻¹ * sobolevH 1 (u t) -
        P.Re_β * ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ))) t := by
  have hd0 := hsol.hasDerivAt_unitSobolevEnergy hU ht 0
  rw [Fintype.sum_unique] at hd0
  simp only [sobolevH_def]
  refine hd0.congr_deriv ?_
  congr 1
  have hu_cd1 : ContDiff ℝ 1 (u t) := (hsol.u_spatial_smooth t ht).of_le (by norm_num)
  have hp_cd1 : ContDiff ℝ 1 (p t) := (hsol.p_spatial_smooth t ht).of_le (by norm_num)
  have hu_cd2 : ContDiff ℝ 2 (u t) := (hsol.u_spatial_smooth t ht).of_le (by norm_num)
  have hconv : ∫ x in unitPeriodicBox d,
      ⟪u t x, TauCeti.PDE.directionalConvection (u t) (u t) x⟫_ℝ = 0 := by
    have h0 := setIntegral_inner_convective_periodicBox_eq_zero zero_lt_one
      (hsol.u_periodic t ht) (hsol.u_periodic t ht) hu_cd1 hu_cd1 (hsol.div_free t ht)
    rw [periodicBox_one] at h0
    refine (setIntegral_congr_fun (measurableSet_unitPeriodicBox d) fun x _ ↦ ?_).trans h0
    rw [real_inner_comm]
  have hgrad : ∫ x in unitPeriodicBox d, ⟪u t x, ∇ (p t) x⟫_ℝ = 0 := by
    simpa [periodicBox_one] using setIntegral_inner_gradient_periodicBox_eq_zero zero_lt_one
      (hsol.p_periodic t ht) (hsol.u_periodic t ht) hp_cd1 hu_cd1 (hsol.div_free t ht)
  have hlap : ∫ x in unitPeriodicBox d, ⟪u t x, Δ (u t) x⟫_ℝ = -unitSobolevEnergy 1 (u t) := by
    have h := setIntegral_inner_laplacian_periodicBox zero_lt_one (hsol.u_periodic t ht) hu_cd2
    rw [periodicBox_one, periodicSobolevEnergy_one] at h
    linarith
  have hpt : ∀ x, ⟪u t x, timeDerivVec u t x⟫_ℝ =
      P.α₀ * ‖u t x‖ ^ 2 + P.Re_ν⁻¹ * ⟪u t x, Δ (u t) x⟫_ℝ -
        P.Re_β * ‖u t x‖ ^ (4 : ℝ) -
        ⟪u t x, TauCeti.PDE.directionalConvection (u t) (u t) x⟫_ℝ -
        ⟪u t x, ∇ (p t) x⟫_ℝ := by
    intro x
    have hpde := hsol.pde t ht x
    have hdt : timeDerivVec u t x =
        P.α₀ • u t x + P.Re_ν⁻¹ • Δ (u t) x - P.Re_β • (‖u t x‖ ^ 2 • u t x) -
          TauCeti.PDE.directionalConvection (u t) (u t) x - ∇ (p t) x := by
      calc timeDerivVec u t x
          = (timeDerivVec u t x + TauCeti.PDE.directionalConvection (u t) (u t) x + ∇ (p t) x) -
              TauCeti.PDE.directionalConvection (u t) (u t) x - ∇ (p t) x := by abel
        _ = (P.α₀ • u t x + P.Re_ν⁻¹ • Δ (u t) x - P.Re_β • (‖u t x‖ ^ 2 • u t x)) -
              TauCeti.PDE.directionalConvection (u t) (u t) x - ∇ (p t) x := by rw [hpde]
    rw [hdt, inner_sub_right, inner_sub_right, inner_sub_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    have h4 : ‖u t x‖ ^ 2 * ‖u t x‖ ^ 2 = ‖u t x‖ ^ (4 : ℝ) := by
      have : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      rw [this, Real.rpow_natCast]
      ring
    rw [h4]
  have hcont_u : Continuous (u t) := (hsol.u_spatial_smooth t ht).continuous
  have hint1 : IntegrableOn (fun x ↦ P.α₀ * ‖u t x‖ ^ 2) (unitPeriodicBox d) volume :=
    ((hcont_u.norm.pow 2).const_mul P.α₀).continuousOn.integrableOn_compact
      (isCompact_unitPeriodicBox d)
  have hint2 : IntegrableOn (fun x ↦ P.Re_ν⁻¹ * ⟪u t x, Δ (u t) x⟫_ℝ)
      (unitPeriodicBox d) volume := by
    have hlap_cont : Continuous (Δ (u t)) := by
      have hfun : Δ (u t) = fun x ↦ ∑ j : Fin d, coordPartial j (coordPartial j (u t)) x :=
        funext fun x ↦ laplacian_eq_sum_coordPartial hu_cd2 x
      rw [hfun]
      have hterm : ∀ j : Fin d, Continuous (coordPartial j (coordPartial j (u t))) := fun j ↦
        ((hu_cd2.coordPartial (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2) j).coordPartial
          (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1) j).continuous
      have hsum : ∀ s : Finset (Fin d),
          Continuous (fun x ↦ ∑ j ∈ s, coordPartial j (coordPartial j (u t)) x) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hterm a).add ih
      exact hsum Finset.univ
    exact ((hcont_u.inner hlap_cont).const_mul P.Re_ν⁻¹).continuousOn.integrableOn_compact
      (isCompact_unitPeriodicBox d)
  have hint3 : IntegrableOn (fun x ↦ P.Re_β * ‖u t x‖ ^ (4 : ℝ)) (unitPeriodicBox d) volume :=
    ((hcont_u.norm.rpow_const fun _ ↦ Or.inr (by norm_num)).const_mul
      P.Re_β).continuousOn.integrableOn_compact (isCompact_unitPeriodicBox d)
  have hint4 : IntegrableOn (fun x ↦ ⟪u t x, TauCeti.PDE.directionalConvection (u t) (u t) x⟫_ℝ)
      (unitPeriodicBox d) volume := by
    have hc_conv : Continuous (TauCeti.PDE.directionalConvection (u t) (u t)) := by
      have hfd : Continuous (fderiv ℝ (u t)) :=
        ((hsol.u_spatial_smooth t ht).fderiv_right (m := 1) (by norm_num)).continuous
      have hfun : TauCeti.PDE.directionalConvection (u t) (u t) =
          fun x ↦ fderiv ℝ (u t) x (u t x) :=
        funext fun x ↦ TauCeti.PDE.directionalConvection_apply _ _ x
      rw [hfun]
      exact hfd.clm_apply hcont_u
    exact (hcont_u.inner hc_conv).continuousOn.integrableOn_compact (isCompact_unitPeriodicBox d)
  have hint5 : IntegrableOn (fun x ↦ ⟪u t x, ∇ (p t) x⟫_ℝ) (unitPeriodicBox d) volume := by
    have hc_grad : Continuous (∇ (p t)) := by
      have hfd : Continuous (fderiv ℝ (p t)) :=
        ((hsol.p_spatial_smooth t ht).fderiv_right (m := 1) (by norm_num)).continuous
      have hfun : ∇ (p t) =
          fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
            (fderiv ℝ (p t) x) :=
        funext fun x ↦ by simp [gradient]
      rw [hfun]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp hfd
    exact (hcont_u.inner hc_grad).continuousOn.integrableOn_compact (isCompact_unitPeriodicBox d)
  have hint_eq : ∫ x in unitPeriodicBox d,
      ⟪multiPartialDeriv (default : Fin 0 → Fin d) (u t) x,
        multiPartialDeriv (default : Fin 0 → Fin d) (timeDerivVec u t) x⟫_ℝ =
      ∫ x in unitPeriodicBox d, ⟪u t x, timeDerivVec u t x⟫_ℝ := by
    refine setIntegral_congr_fun (measurableSet_unitPeriodicBox d) fun x _ ↦ ?_
    simp [multiPartialDeriv_zero]
  rw [hint_eq]
  simp_rw [hpt]
  have hs5 := integral_sub (((hint1.add hint2).sub hint3).sub hint4) hint5
  have hs4 := integral_sub ((hint1.add hint2).sub hint3) hint4
  have hs3 := integral_sub (hint1.add hint2) hint3
  have ha12 := integral_add hint1 hint2
  dsimp only [Pi.sub_apply, Pi.add_apply] at hs5 hs4 hs3 ha12
  rw [hs5, hs4, hs3, ha12,
    integral_const_mul, integral_const_mul, integral_const_mul,
    hconv, hgrad, hlap, ← unitSobolevEnergy_zero, ← sobolevH_apply]
  ring

/-- Exact kinetic energy balance along a smooth periodic dimensionless ITT solution. -/
theorem IsPeriodicITTSolutionOn.sobolevH_zero_energy_identity {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {t : ℝ} (ht : t ∈ U) :
    (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH 0 (u τ)) t +
        P.Re_ν⁻¹ * sobolevH 1 (u t) +
        P.Re_β * ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ) =
      P.α₀ * sobolevH 0 (u t) := by
  rw [(hsol.hasDerivAt_sobolevH_zero hU ht).deriv]
  ring

/-- Leray-type kinetic energy inequality along a smooth periodic dimensionless ITT solution. -/
theorem IsPeriodicITTSolutionOn.leray_energy_inequality {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {t : ℝ} (ht : t ∈ U) :
    (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH 0 (u τ)) t +
        P.Re_ν⁻¹ * sobolevH 1 (u t) +
        P.Re_β * ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ) ≤
      P.α₀ * sobolevH 0 (u t) :=
  (hsol.sobolevH_zero_energy_identity hU ht).le

/-! ### 3. Unit-Box `L^4` Lower Bound and Logistic Energy Differential Inequality -/

/-- Unit-box Cauchy–Schwarz / Jensen lower bound `H_0(u)^2 \le \int_{V_d} |u|^4 \, dx` on
`V_d = [0, 1]^d`. -/
theorem sobolevH_zero_sq_le_integral_norm_pow_four {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : Continuous u) :
    sobolevH 0 u ^ 2 ≤ ∫ x in unitPeriodicBox d, ‖u x‖ ^ (4 : ℝ) := by
  have h24 := unitLpNorm_le_of_continuous (d := d) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≤ 4) hu
  have hpow : unitLpNorm 2 u ^ (4 : ℝ) ≤ unitLpNorm 4 u ^ (4 : ℝ) :=
    Real.rpow_le_rpow (unitLpNorm_nonneg 2 u) h24 (by norm_num)
  have hlhs : unitLpNorm 2 u ^ (4 : ℝ) = sobolevH 0 u ^ 2 := by
    have h2 := unitLpNorm_rpow (d := d) zero_lt_two u
    rw [sobolevH_zero]
    have h4eq : (4 : ℝ) = 2 * ((2 : ℕ) : ℝ) := by norm_num
    rw [h4eq, Real.rpow_mul (unitLpNorm_nonneg 2 u), Real.rpow_natCast, h2]
    congr 1
    exact setIntegral_congr_fun (measurableSet_unitPeriodicBox d) fun x _ ↦ Real.rpow_two _
  rw [hlhs, unitLpNorm_rpow (d := d) (by norm_num : (0 : ℝ) < 4)] at hpow
  exact hpow

/-- Closed logistic differential inequality
`\frac{1}{2} \dot{H}_0 \le \alpha_0 H_0 - \mathrm{Re}_\beta H_0^2`. -/
theorem IsPeriodicITTSolutionOn.logistic_energy_deriv_inequality {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {t : ℝ} (ht : t ∈ U) :
    (1 / 2 : ℝ) * deriv (fun τ ↦ sobolevH 0 (u τ)) t ≤
      P.α₀ * sobolevH 0 (u t) - P.Re_β * sobolevH 0 (u t) ^ 2 := by
  have hid := hsol.sobolevH_zero_energy_identity hU ht
  have h1_nn : 0 ≤ P.Re_ν⁻¹ * sobolevH 1 (u t) :=
    mul_nonneg (inv_nonneg.mpr P.Re_ν_pos.le) (sobolevH_nonneg 1 (u t))
  have hl4 : P.Re_β * sobolevH 0 (u t) ^ 2 ≤
      P.Re_β * ∫ x in unitPeriodicBox d, ‖u t x‖ ^ (4 : ℝ) :=
    mul_le_mul_of_nonneg_left
      (sobolevH_zero_sq_le_integral_norm_pow_four (hsol.u_spatial_smooth t ht).continuous)
      P.Re_β_pos.le
  linarith

/-! ### 4. Initial-Data Dynamics and Invariant Energy Region `{H_0 \le \mathcal{A}_0}` -/

/-- Strict kinetic-energy decay `\dot{H}_0(t) < 0` whenever `H_0(u(t)) > \mathcal{A}_0`. -/
theorem IsPeriodicITTSolutionOn.deriv_sobolevH_zero_neg_of_gt_activityParam {d : ℕ}
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {t : ℝ} (ht : t ∈ U)
    (hgt : P.activityParam < sobolevH 0 (u t)) :
    deriv (fun τ ↦ sobolevH 0 (u τ)) t < 0 := by
  have hlog := hsol.logistic_energy_deriv_inequality hU ht
  have hE0 : 0 < sobolevH 0 (u t) := P.activityParam_pos.trans hgt
  have hsub : 0 < sobolevH 0 (u t) - P.activityParam := sub_pos.mpr hgt
  have hneg : P.α₀ * sobolevH 0 (u t) - P.Re_β * sobolevH 0 (u t) ^ 2 < 0 := by
    have hA : P.α₀ = P.Re_β * P.activityParam := P.reBeta_mul_activityParam.symm
    rw [hA]
    have hfac : P.Re_β * P.activityParam * sobolevH 0 (u t) - P.Re_β * sobolevH 0 (u t) ^ 2 =
        -(P.Re_β * sobolevH 0 (u t) * (sobolevH 0 (u t) - P.activityParam)) := by ring
    rw [hfac]
    exact neg_lt_zero.mpr (mul_pos (mul_pos P.Re_β_pos hE0) hsub)
  linarith

private lemma hasDerivAt_max_sub_sq {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun τ ↦ max (f τ - g τ) 0 ^ 2) (2 * max (f t - g t) 0 * (f' - g')) t := by
  have hdiff : HasDerivAt (fun τ ↦ f τ - g τ) (f' - g') t := hf.sub hg
  rcases lt_trichotomy (f t - g t) 0 with hlt | heq | hgt
  · have hev : (fun τ ↦ max (f τ - g τ) 0 ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hdiff.continuousAt.eventually (Iio_mem_nhds hlt)] with τ hτ
      simp [le_of_lt hτ]
    rw [max_eq_right hlt.le, mul_zero, zero_mul]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [heq, max_self, mul_zero, zero_mul, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : max (f t - g t) 0 ^ 2 = 0 := by simp [heq]
    simp_rw [h0, sub_zero, smul_eq_mul]
    have h1 : Tendsto (fun s : ℝ ↦ s⁻¹ * ((f (t + s) - g (t + s)) - (f t - g t)))
        (𝓝[≠] 0) (𝓝 (f' - g')) := by
      simpa [smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp hdiff)
    have h2 : Tendsto (fun s : ℝ ↦ (f (t + s) - g (t + s)) - (f t - g t))
        (𝓝[≠] 0) (𝓝 0) := by
      have hc := hdiff.continuousAt.tendsto
      have hadd0 : Tendsto (fun s : ℝ ↦ t + s) (𝓝 0) (𝓝 (t + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at hadd0
      have hadd : Tendsto (fun s : ℝ ↦ t + s) (𝓝[≠] 0) (𝓝 t) :=
        tendsto_nhdsWithin_of_tendsto_nhds hadd0
      simpa using (hc.comp hadd).sub_const (f t - g t)
    have hprod_abs : Tendsto (fun s : ℝ ↦ |s⁻¹| *
        ((f (t + s) - g (t + s)) - (f t - g t)) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have hprod := h1.abs.mul h2.abs
      rw [abs_zero, mul_zero] at hprod
      refine hprod.congr fun s ↦ ?_
      rw [abs_mul, mul_assoc, ← sq, sq_abs]
    refine squeeze_zero_norm (fun s ↦ ?_) hprod_abs
    rw [Real.norm_eq_abs, abs_mul, abs_sq]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hle : max (f (t + s) - g (t + s)) 0 ≤ |(f (t + s) - g (t + s)) - (f t - g t)| := by
      rw [heq, sub_zero]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hsq := mul_self_le_mul_self (le_max_right _ _) hle
    simpa [sq, sq_abs] using hsq
  · have hev : (fun τ ↦ max (f τ - g τ) 0 ^ 2) =ᶠ[𝓝 t] fun τ ↦ (f τ - g τ) ^ 2 := by
      filter_upwards [hdiff.continuousAt.eventually (Ioi_mem_nhds hgt)] with τ hτ
      simp [le_of_lt hτ]
    rw [max_eq_left hgt.le]
    have hsq := hdiff.pow 2
    refine (hsq.congr_deriv (by ring)).congr_of_eventuallyEq hev

/-- Bernoulli–logistic upper comparison for super-activity initial data `H_0(0) > \mathcal{A}_0`:
`H_0(t) \le \mathcal{A}_0 / (1 + (\mathcal{A}_0 / H_0(0) - 1) e^{-2\alpha_0 t})`. -/
theorem IsPeriodicITTSolutionOn.sobolevH_zero_le_bernoulli_bound {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {t : ℝ} (ht : 0 ≤ t)
    (hsub : Set.Icc 0 t ⊆ U) (hgt : P.activityParam < sobolevH 0 (u 0)) :
    sobolevH 0 (u t) ≤ P.activityParam / bernoulliDenom P (sobolevH 0 (u 0)) t := by
  let E₀ : ℝ := sobolevH 0 (u 0)
  have hE₀ : P.activityParam < E₀ := hgt
  have hE₀_pos : 0 < E₀ := P.activityParam_pos.trans hE₀
  let B : ℝ → ℝ := fun τ ↦ P.activityParam / bernoulliDenom P E₀ τ
  have hB_pos : ∀ τ ∈ Set.Icc 0 t, P.activityParam < B τ := by
    intro τ hτ
    have hden_pos : 0 < bernoulliDenom P E₀ τ :=
      mem_bernoulliDomain_iff.mp (Ici_subset_bernoulliDomain hE₀_pos hτ.1)
    have hq_lt : P.activityParam / E₀ < 1 := (div_lt_one hE₀_pos).mpr hE₀
    have hexp_pos : 0 < Real.exp (-2 * P.α₀ * τ) := Real.exp_pos _
    have hden_lt : bernoulliDenom P E₀ τ < 1 := by
      rw [bernoulliDenom_apply]
      nlinarith
    dsimp only [B]
    exact (lt_div_iff₀ hden_pos).mpr (by nlinarith [P.activityParam_pos])
  have hB_deriv : ∀ τ ∈ Set.Icc 0 t,
      HasDerivAt B (2 * (P.α₀ * B τ - P.Re_β * B τ ^ 2)) τ := by
    intro τ hτ
    have hden_pos : 0 < bernoulliDenom P E₀ τ :=
      mem_bernoulliDomain_iff.mp (Ici_subset_bernoulliDomain hE₀_pos hτ.1)
    have h1 : HasDerivAt (fun s : ℝ ↦ -2 * P.α₀ * s) (-2 * P.α₀) τ := by
      simpa using (hasDerivAt_id' τ).const_mul (-2 * P.α₀)
    have h2 := ((Real.hasDerivAt_exp (-2 * P.α₀ * τ)).scomp τ h1).const_mul
      (P.activityParam / E₀ - 1)
    have hden_d : HasDerivAt (bernoulliDenom P E₀)
        ((P.activityParam / E₀ - 1) * (-2 * P.α₀ * Real.exp (-2 * P.α₀ * τ))) τ := by
      have hadd := (h2.const_add (1 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ bernoulliDenom_apply P E₀ s)
      exact hadd.congr_deriv (by simp only [smul_eq_mul])
    have hq := (hasDerivAt_const τ P.activityParam).div hden_d hden_pos.ne'
    refine hq.congr_deriv ?_
    dsimp only [B]
    have hnum : -(P.activityParam * ((P.activityParam / E₀ - 1) *
        (-2 * P.α₀ * Real.exp (-2 * P.α₀ * τ)))) =
        2 * P.α₀ * P.activityParam * (bernoulliDenom P E₀ τ - 1) := by
      rw [bernoulliDenom_apply]
      ring
    have hden_ne := hden_pos.ne'
    have hA : P.α₀ = P.Re_β * P.activityParam := P.reBeta_mul_activityParam.symm
    change (0 * bernoulliDenom P E₀ τ - P.activityParam * ((P.activityParam / E₀ - 1) *
        (-2 * P.α₀ * Real.exp (-2 * P.α₀ * τ)))) / bernoulliDenom P E₀ τ ^ 2 = _
    rw [zero_mul, zero_sub, hnum]
    calc 2 * P.α₀ * P.activityParam * (bernoulliDenom P E₀ τ - 1) / bernoulliDenom P E₀ τ ^ 2
        = 2 * (P.α₀ * (P.activityParam / bernoulliDenom P E₀ τ) -
            (P.Re_β * P.activityParam) * P.activityParam / bernoulliDenom P E₀ τ ^ 2) := by
          rw [← hA]
          field_simp
      _ = 2 * (P.α₀ * (P.activityParam / bernoulliDenom P E₀ τ) -
            P.Re_β * (P.activityParam / bernoulliDenom P E₀ τ) ^ 2) := by ring
  let Φ : ℝ → ℝ := fun τ ↦ max (sobolevH 0 (u τ) - B τ) 0 ^ 2
  have hΦ_deriv : ∀ τ ∈ Set.Icc 0 t,
      HasDerivWithinAt Φ
        (2 * max (sobolevH 0 (u τ) - B τ) 0 *
          (deriv (fun s ↦ sobolevH 0 (u s)) τ - 2 * (P.α₀ * B τ - P.Re_β * B τ ^ 2)))
        (Set.Icc 0 t) τ := by
    intro τ hτ
    have hEd := hsol.hasDerivAt_sobolevH_zero hU (hsub hτ)
    have hEd' : HasDerivAt (fun s ↦ sobolevH 0 (u s))
        (deriv (fun s ↦ sobolevH 0 (u s)) τ) τ := by
      rw [hEd.deriv]
      exact hEd
    exact (hasDerivAt_max_sub_sq hEd' (hB_deriv τ hτ)).hasDerivWithinAt
  have hΦ_nonpos : ∀ τ ∈ Set.Icc 0 t,
      2 * max (sobolevH 0 (u τ) - B τ) 0 *
        (deriv (fun s ↦ sobolevH 0 (u s)) τ - 2 * (P.α₀ * B τ - P.Re_β * B τ ^ 2)) ≤ 0 := by
    intro τ hτ
    rcases le_or_gt (sobolevH 0 (u τ)) (B τ) with hle | hgtτ
    · rw [max_eq_right (sub_nonpos.mpr hle)]
      simp
    · rw [max_eq_left (sub_nonneg.mpr hgtτ.le)]
      have hlog := hsol.logistic_energy_deriv_inequality hU (hsub hτ)
      have hA : P.α₀ = P.Re_β * P.activityParam := P.reBeta_mul_activityParam.symm
      have hBgt := hB_pos τ hτ
      have hsub_pos : 0 < sobolevH 0 (u τ) - B τ := sub_pos.mpr hgtτ
      have hd_le : deriv (fun s ↦ sobolevH 0 (u s)) τ -
          2 * (P.α₀ * B τ - P.Re_β * B τ ^ 2) ≤ 0 := by
        have h1 : deriv (fun s ↦ sobolevH 0 (u s)) τ -
            2 * (P.α₀ * B τ - P.Re_β * B τ ^ 2) ≤
            2 * ((P.α₀ * sobolevH 0 (u τ) - P.Re_β * sobolevH 0 (u τ) ^ 2) -
              (P.α₀ * B τ - P.Re_β * B τ ^ 2)) := by linarith
        have h2 : (P.α₀ * sobolevH 0 (u τ) - P.Re_β * sobolevH 0 (u τ) ^ 2) -
            (P.α₀ * B τ - P.Re_β * B τ ^ 2) =
            -(P.Re_β * (sobolevH 0 (u τ) - B τ) *
              (sobolevH 0 (u τ) + B τ - P.activityParam)) := by
          rw [hA]
          ring
        have hneg2 : -(P.Re_β * (sobolevH 0 (u τ) - B τ) *
            (sobolevH 0 (u τ) + B τ - P.activityParam)) ≤ 0 :=
          neg_nonpos.mpr (mul_nonneg (mul_nonneg P.Re_β_pos.le hsub_pos.le)
            (by linarith [P.activityParam_pos]))
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hsub_pos.le) hd_le
  have hanti : AntitoneOn Φ (Set.Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun τ hτ ↦ (hΦ_deriv τ hτ).continuousWithinAt)
      (fun τ hτ ↦ (hΦ_deriv τ (interior_subset hτ)).mono interior_subset)
      (fun τ hτ ↦ hΦ_nonpos τ (interior_subset hτ))
  have hΦt := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hΦ0 : Φ 0 = 0 := by
    dsimp only [Φ, B, E₀]
    rw [bernoulliDenom_apply]
    have hden0 : 1 + (P.activityParam / sobolevH 0 (u 0) - 1) * Real.exp (-2 * P.α₀ * 0) =
        P.activityParam / sobolevH 0 (u 0) := by simp
    rw [hden0, div_div_cancel₀ P.activityParam_pos.ne', sub_self, max_self, sq, mul_zero]
  rw [hΦ0] at hΦt
  have hmax_zero : max (sobolevH 0 (u t) - B t) 0 = 0 := by
    nlinarith [le_max_right (sobolevH 0 (u t) - B t) 0]
  have hsub_le : sobolevH 0 (u t) - B t ≤ 0 := by
    have := le_max_left (sobolevH 0 (u t) - B t) 0
    linarith
  linarith

/-- Forward invariance of `\{H_0 \le \mathcal{A}_0\}`: if `H_0(0) \le \mathcal{A}_0`, then
`H_0(t) \le \mathcal{A}_0` for all `t \ge 0` in `U`. -/
theorem IsPeriodicITTSolutionOn.sobolevH_zero_le_activityParam_of_le {d : ℕ}
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {t : ℝ} (ht : 0 ≤ t)
    (hsub : Set.Icc 0 t ⊆ U) (hle0 : sobolevH 0 (u 0) ≤ P.activityParam) :
    sobolevH 0 (u t) ≤ P.activityParam := by
  let Φ : ℝ → ℝ := fun τ ↦ max (sobolevH 0 (u τ) - P.activityParam) 0 ^ 2
  have hΦ_deriv : ∀ τ ∈ Set.Icc 0 t,
      HasDerivWithinAt Φ
        (2 * max (sobolevH 0 (u τ) - P.activityParam) 0 *
          (deriv (fun s ↦ sobolevH 0 (u s)) τ - 0))
        (Set.Icc 0 t) τ := by
    intro τ hτ
    have hEd := hsol.hasDerivAt_sobolevH_zero hU (hsub hτ)
    have hEd' : HasDerivAt (fun s ↦ sobolevH 0 (u s))
        (deriv (fun s ↦ sobolevH 0 (u s)) τ) τ := by
      rw [hEd.deriv]
      exact hEd
    exact (hasDerivAt_max_sub_sq hEd' (hasDerivAt_const τ P.activityParam)).hasDerivWithinAt
  have hΦ_nonpos : ∀ τ ∈ Set.Icc 0 t,
      2 * max (sobolevH 0 (u τ) - P.activityParam) 0 *
        (deriv (fun s ↦ sobolevH 0 (u s)) τ - 0) ≤ 0 := by
    intro τ hτ
    rcases le_or_gt (sobolevH 0 (u τ)) P.activityParam with hle | hgtτ
    · rw [max_eq_right (sub_nonpos.mpr hle)]
      simp
    · rw [max_eq_left (sub_nonneg.mpr hgtτ.le), sub_zero]
      have hd_neg := hsol.deriv_sobolevH_zero_neg_of_gt_activityParam hU (hsub hτ) hgtτ
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg zero_le_two (sub_nonneg.mpr hgtτ.le)) hd_neg.le
  have hanti : AntitoneOn Φ (Set.Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun τ hτ ↦ (hΦ_deriv τ hτ).continuousWithinAt)
      (fun τ hτ ↦ (hΦ_deriv τ (interior_subset hτ)).mono interior_subset)
      (fun τ hτ ↦ hΦ_nonpos τ (interior_subset hτ))
  have hΦt := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hΦ0 : Φ 0 = 0 := by
    dsimp only [Φ]
    rw [max_eq_right (sub_nonpos.mpr hle0), sq, mul_zero]
  rw [hΦ0] at hΦt
  have hmax_zero : max (sobolevH 0 (u t) - P.activityParam) 0 = 0 := by
    nlinarith [le_max_right (sobolevH 0 (u t) - P.activityParam) 0]
  have hsub_le : sobolevH 0 (u t) - P.activityParam ≤ 0 := by
    have := le_max_left (sobolevH 0 (u t) - P.activityParam) 0
    linarith
  linarith

/-- Unconditional asymptotic kinetic energy bound
`\limsup_{t \to \infty} H_0(u(t)) \le \mathcal{A}_0` for every smooth periodic dimensionless ITT
solution on `U \supseteq [0, \infty)`. -/
theorem IsPeriodicITTSolutionOn.limsup_sobolevH_zero_le {d : ℕ} {P : DimensionlessITT}
    {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsPeriodicITTSolutionOn d P U u p) (hsub : Set.Ici (0 : ℝ) ⊆ U) :
    Filter.limsup (fun t ↦ sobolevH 0 (u t)) Filter.atTop ≤ P.activityParam := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun t ↦ sobolevH 0 (u t)) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Eventually.of_forall fun t ↦ sobolevH_nonneg 0 (u t))
  rcases le_or_gt (sobolevH 0 (u 0)) P.activityParam with hle0 | hgt0
  · refine Filter.limsup_le_of_le hcob ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hsol.sobolevH_zero_le_activityParam_of_le hU ht
      (fun _ hτ ↦ hsub hτ.1) hle0
  · let E₀ : ℝ := sobolevH 0 (u 0)
    let B : ℝ → ℝ := fun t ↦ P.activityParam / bernoulliDenom P E₀ t
    have hlim : Tendsto B Filter.atTop (𝓝 P.activityParam) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * P.α₀ * t)) Filter.atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by linarith [P.α₀_pos]))
      have hden : Tendsto (bernoulliDenom P E₀) Filter.atTop (𝓝 1) := by
        have hadd : Tendsto (fun t : ℝ ↦ 1 + (P.activityParam / E₀ - 1) *
            Real.exp (-2 * P.α₀ * t)) Filter.atTop (𝓝 (1 + (P.activityParam / E₀ - 1) * 0)) :=
          tendsto_const_nhds.add (hexp.const_mul (P.activityParam / E₀ - 1))
        rw [mul_zero, add_zero] at hadd
        exact hadd.congr fun t ↦ (bernoulliDenom_apply P E₀ t).symm
      have hdiv := (tendsto_const_nhds (x := P.activityParam)).div hden one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    calc Filter.limsup (fun t ↦ sobolevH 0 (u t)) Filter.atTop
        ≤ Filter.limsup B Filter.atTop := by
          refine Filter.limsup_le_limsup ?_ hcob hlim.isBoundedUnder_le
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact hsol.sobolevH_zero_le_bernoulli_bound hU ht (fun _ hτ ↦ hsub hτ.1) hgt0
      _ = P.activityParam := hlim.limsup_eq

/-- Sub-activity growing branch (`0 < H_0(0) < \mathcal{A}_0` and `\dot{H}_0(0) > 0`) witnessed by
`uniformBernoulliVelocity`. -/
theorem uniformBernoulliVelocity_initial_energy_lt_and_deriv_pos {d : ℕ} (P : DimensionlessITT)
    {E₀ : ℝ} (hE₀_pos : 0 < E₀) (hE₀_lt : E₀ < P.activityParam)
    {e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1) :
    0 < sobolevH 0 (uniformBernoulliVelocity d P E₀ e₀ 0) ∧
      sobolevH 0 (uniformBernoulliVelocity d P E₀ e₀ 0) < P.activityParam ∧
      0 < deriv (fun t ↦ sobolevH 0 (uniformBernoulliVelocity d P E₀ e₀ t)) 0 := by
  have h0_mem : (0 : ℝ) ∈ bernoulliDomain P E₀ := Ici_subset_bernoulliDomain hE₀_pos le_rfl
  have hH0 : sobolevH 0 (uniformBernoulliVelocity d P E₀ e₀ 0) = E₀ := by
    rw [sobolevH_apply, unitSobolevEnergy_zero_uniformBernoulliVelocity P he₀ h0_mem,
      bernoulliDenom_apply]
    simp [div_div_cancel₀ P.activityParam_pos.ne']
  have hsol := isPeriodicITTSolutionOn_uniformBernoulliVelocity (d := d) P (E₀ := E₀) he₀
  have hid := hsol.sobolevH_zero_energy_identity (isOpen_bernoulliDomain P E₀) h0_mem
  have h1 : sobolevH 1 (uniformBernoulliVelocity d P E₀ e₀ 0) = 0 := by
    have hfun : uniformBernoulliVelocity d P E₀ e₀ 0 =
        fun _ : EuclideanSpace ℝ (Fin d) ↦ bernoulliAmplitude P E₀ 0 • e₀ :=
      funext fun x ↦ uniformBernoulliVelocity_apply d P E₀ e₀ 0 x
    rw [sobolevH_apply, hfun, unitSobolevEnergy_def, periodicSobolevEnergy_def]
    have hpt : ∀ x, iteratedGradHSNormSq 1
        (fun _ : EuclideanSpace ℝ (Fin d) ↦ bernoulliAmplitude P E₀ 0 • e₀) x = 0 := fun x ↦ by
      rw [iteratedGradHSNormSq_one]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [coordPartial_apply]
    simp_rw [hpt]
    simp
  have hl4 : ∫ x in unitPeriodicBox d, ‖uniformBernoulliVelocity d P E₀ e₀ 0 x‖ ^ (4 : ℝ) =
      E₀ ^ 2 := by
    have hpt : ∀ x, ‖uniformBernoulliVelocity d P E₀ e₀ 0 x‖ ^ (4 : ℝ) = E₀ ^ 2 := fun x ↦ by
      have h2 : ‖uniformBernoulliVelocity d P E₀ e₀ 0 x‖ ^ 2 = E₀ := by
        have := hH0
        rw [sobolevH_zero] at this
        have hconst : ∀ y, ‖uniformBernoulliVelocity d P E₀ e₀ 0 y‖ ^ 2 =
            ‖uniformBernoulliVelocity d P E₀ e₀ 0 x‖ ^ 2 := fun y ↦ by
          rw [uniformBernoulliVelocity_apply, uniformBernoulliVelocity_apply]
        simp_rw [hconst, setIntegral_const, Measure.real, volume_unitPeriodicBox_eq d,
          ENNReal.toReal_one, one_smul] at this
        exact this
      have h4 : (4 : ℝ) = 2 * 2 := by norm_num
      rw [h4, Real.rpow_mul (norm_nonneg _)]
      have h2nat : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [h2nat, Real.rpow_natCast, Real.rpow_natCast, h2]
    simp only [hpt, setIntegral_const, Measure.real, volume_unitPeriodicBox_eq d,
      ENNReal.toReal_one, one_smul]
  rw [hH0, h1, hl4, mul_zero, add_zero] at hid
  have hpos_rhs : 0 < P.α₀ * E₀ - P.Re_β * E₀ ^ 2 := by
    have hA : P.α₀ = P.Re_β * P.activityParam := P.reBeta_mul_activityParam.symm
    rw [hA]
    have hfac : P.Re_β * P.activityParam * E₀ - P.Re_β * E₀ ^ 2 =
        P.Re_β * E₀ * (P.activityParam - E₀) := by ring
    rw [hfac]
    exact mul_pos (mul_pos P.Re_β_pos hE₀_pos) (sub_pos.mpr hE₀_lt)
  exact ⟨by rwa [hH0], by rwa [hH0], by linarith⟩

/-- Sub-activity decaying branch (`0 < H_0(0) < \mathcal{A}_0` and `\dot{H}_0(0) < 0`) witnessed by
`decayingHelicalVelocity` in dimension `d = 3`. -/
theorem decayingHelicalVelocity_initial_energy_lt_and_deriv_neg (P : DimensionlessITT) (k : ℤ)
    {a₀ : ℝ} (hk : P.α₀ < (2 * Real.pi * (k : ℝ)) ^ 2 / P.Re_ν)
    (ha₀_pos : 0 < a₀) (ha₀_sq_lt : a₀ ^ 2 < P.activityParam) :
    0 < sobolevH 0 (decayingHelicalVelocity P k a₀ 0) ∧
      sobolevH 0 (decayingHelicalVelocity P k a₀ 0) < P.activityParam ∧
      deriv (fun t ↦ sobolevH 0 (decayingHelicalVelocity P k a₀ t)) 0 < 0 := by
  have h0_mem : (0 : ℝ) ∈ decayingHelicalDomain P k a₀ :=
    Ici_subset_decayingHelicalDomain hk ha₀_pos le_rfl
  have hH0 : sobolevH 0 (decayingHelicalVelocity P k a₀ 0) = a₀ ^ 2 := by
    rw [sobolevH_apply, unitSobolevEnergy_zero_decayingHelicalVelocity,
      decayingHelicalAmplitude_apply, decayingHelicalDenom_apply]
    simp only [mul_zero, Real.exp_zero, sub_self, mul_zero, add_zero]
    rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul (div_nonneg zero_le_one (sq_nonneg a₀))]
    norm_num
    rw [Real.rpow_neg_one, inv_inv]
  have hsol := isPeriodicITTSolutionOn_decayingHelicalVelocity P k hk ha₀_pos
  have hid := hsol.sobolevH_zero_energy_identity (isOpen_decayingHelicalDomain P k a₀) h0_mem
  have h1 : sobolevH 1 (decayingHelicalVelocity P k a₀ 0) =
      a₀ ^ 2 * (2 * Real.pi * (k : ℝ)) ^ 2 := by
    rw [sobolevH_apply, unitSobolevEnergy_one_decayingHelicalVelocity]
    have hamp2 : decayingHelicalAmplitude P k a₀ 0 ^ 2 = a₀ ^ 2 := by
      have := hH0
      rwa [sobolevH_apply, unitSobolevEnergy_zero_decayingHelicalVelocity] at this
    rw [hamp2]
  have hl4_nn : 0 ≤ P.Re_β * ∫ x in unitPeriodicBox 3,
      ‖decayingHelicalVelocity P k a₀ 0 x‖ ^ (4 : ℝ) :=
    mul_nonneg P.Re_β_pos.le (setIntegral_nonneg (measurableSet_unitPeriodicBox 3)
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  rw [hH0, h1] at hid
  have hneg_rhs : P.α₀ * a₀ ^ 2 - P.Re_ν⁻¹ * (a₀ ^ 2 * (2 * Real.pi * (k : ℝ)) ^ 2) < 0 := by
    have hk' : P.α₀ * P.Re_ν < (2 * Real.pi * (k : ℝ)) ^ 2 := (lt_div_iff₀ P.Re_ν_pos).mp hk
    have hmul : P.α₀ * a₀ ^ 2 * P.Re_ν < a₀ ^ 2 * (2 * Real.pi * (k : ℝ)) ^ 2 := by
      nlinarith [sq_pos_of_pos ha₀_pos]
    have hdiv : P.α₀ * a₀ ^ 2 < P.Re_ν⁻¹ * (a₀ ^ 2 * (2 * Real.pi * (k : ℝ)) ^ 2) := by
      rw [inv_mul_eq_div, lt_div_iff₀ P.Re_ν_pos]
      linarith
    linarith
  exact ⟨hH0 ▸ sq_pos_of_pos ha₀_pos, hH0 ▸ ha₀_sq_lt, by linarith⟩

end Papers.arxiv_2206_00414

end
